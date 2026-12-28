#!/usr/bin/env python3
"""Check the State table of Protocols/LEDGER.md against the Lean sources and the Lake pins.

Usage, from the repository root:

    rg -n -g '*.lean' 'sorry|axiom|native_decide|set_option' \
        Protocols Protocols.lean ProtocolsTest ProtocolsTest.lean > admissions.log
    python3 scripts/ledger-check.py admissions.log

Exits 0 iff the admission counts and the Lean, Mathlib, VCVio, Aeneas, EllipticCurve and
curve25519-dalek pins of the State table match the `rg` listing, the Lean files under
`rust/Libsignal/`, `lean-toolchain` and `lake-manifest.json`, and the two tables of hand models name
every hand model.

The count of `sorry` and `sorryAx` under `rust/Libsignal/` does not come from the `rg` listing: the
script reads every Lean file under `rust/Libsignal/` itself, with the same comment scanner. A hand
model is a `def` with a `rust_fun` attribute in a hand-maintained file,
`rust/Libsignal/Translated/*/FunsExternal.lean` or `rust/Libsignal/Translated/Shared/*.lean`; its full
Lean name, with the namespaces open at the definition, must appear in backticks in the Item column of
a row of the section "Hand models of Rust's standard library and `subtle`" or "Other hand models of
library functions" of the ledger.

The script does not check axiom closures. The `#guard_msgs` checks on `#print axioms` in the spec
summaries of `rust/Libsignal/Specs/` and in the axiom checks and fixtures of `ProtocolsTest/` do,
and so do the `guard_axioms` checks, which compare a closure with a named set of
`ProtocolsTest/AxiomSets.lean`. `lake build` runs them all.

The `rg` pattern only selects candidate lines. A listed line counts as an admission when its
executable text, what is left of it once `code_lines` blanks the comments of its file, contains
`sorry` or `sorryAx` as a word, `axiom` as the declaration keyword at the start of the line (after
optional attributes and modifiers), or `native_decide` or `set_option` as a word. An explicit
`sorryAx` term therefore counts, while the `sorryAx` in an axiom list recorded as the expected
output of `#guard_msgs`, which is a doc comment, does not, and `#print axioms` is no declaration.
`python3 scripts/ledger-check.py --self-test` checks the comment scanner on fixed cases.
"""
import json
import re
import sys
from pathlib import Path
from typing import Callable


SORRY = re.compile(r'\bsorry(?:Ax)?\b')
TRUST = re.compile(r'^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*'
                   r'(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*'
                   r'axiom\b|\bnative_decide\b|\bset_option\b')
COMMENT_MARK = re.compile(r'/-|-/')
RAW = re.compile(r'r(#*)"')
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")


def ident_char(c: str) -> bool:
    """Whether `c` can end a Lean identifier, so that a `'` or `r` after it belongs to the name."""
    return c.isalnum() or c in "_'!?"


def code_lines(src: str) -> list[str]:
    """The lines of the Lean source `src` with every comment blanked.

    Line comments and nested block comments, which include docstrings and the expected output of
    `#guard_msgs`, become spaces, and line breaks stay, so line numbers do not move. String, raw
    string and character literals and quoted identifiers `«…»` are kept: a comment marker inside
    one opens no comment, and a token inside one still counts, which errs towards counting. As in
    Lean, a quoted identifier runs to the next `»`.
    """
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c, prev = src[i], (src[i - 1] if i else ' ')
        keep = True
        if depth:
            keep = False
            mark = COMMENT_MARK.search(src, i)
            if mark is None:
                j = n
            elif mark.start() > i:
                j = mark.start()
            else:
                depth += 1 if c == '/' else -1
                j = i + 2
        elif src.startswith('/-', i):
            depth, j, keep = 1, i + 2, False
        elif src.startswith('--', i):
            j, keep = src.find('\n', i), False
            if j < 0:
                j = n
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            j = min(j + 1, n)
        elif c == '«':
            j = src.find('»', i + 1)
            j = n if j < 0 else j + 1
        else:
            raw = RAW.match(src, i) if c == 'r' and not ident_char(prev) else None
            char = CHAR.match(src, i) if c == "'" and not ident_char(prev) else None
            if raw is not None:
                end = src.find('"' + raw.group(1), raw.end())
                j = n if end < 0 else end + 1 + len(raw.group(1))
            elif char is not None:
                j = char.end()
            else:
                j = i + 1
        out.append(src[i:j] if keep else re.sub(r'[^\n]', ' ', src[i:j]))
        i = j
    return ''.join(out).split('\n')


# Regression cases for `code_lines`, one per line. Lines 7, 9, 11, 13, 15 and 16 hold an admission
# that a comment marker inside a literal or a quoted identifier must not hide. Line 17 is a comment
# that a quote inside the identifier of line 16 must not turn into code. Lines 19 and 20 hold
# `axiom` declarations. Every other line names the tokens only in a comment or a command.
SELF_TEST = r"""/-- info: 'X' depends on axioms: [propext, sorryAx, Classical.choice] -/
#guard_msgs in
#print axioms X
-- a line comment naming sorry, sorryAx, native_decide and set_option
/- outer /- nested sorryAx -/ still inside: sorry
axiom inside_block : False -/
theorem unchecked : False := sorryAx False false
def s : String := "/-"
theorem after_string : False := sorryAx False false
def r1 : String := r#"/- -- "#
theorem after_raw : False := sorryAx False false
def c : Char := '"'
theorem after_char : False := sorry -- trailing comment with sorryAx
def «/-» : Nat := 0
theorem after_quoted : False := sorryAx False false
def «"' --» : Nat := sorry
-- a comment after the quoted identifier: sorry
theorem h' : True := trivial -- after a primed name: sorry
private axiom hidden : False
@[simp, aesop safe [foo]] noncomputable axiom attributed : Nat
/-! module doc mentioning axiom foo : False and native_decide -/
"""
SELF_TEST_SORRY = {7, 9, 11, 13, 15, 16}
SELF_TEST_TRUST = {19, 20}


# Hand models in a fixed source: three definitions with a `rust_fun` attribute (one inside a
# namespace, one with the attribute split over two lines and a second attribute, one with
# `rust_fun` after another attribute of the same list), an axiom with the attribute, a definition
# without it, and a commented-out definition.
SELF_TEST_MODELS_SRC = r"""namespace uuid.Uuid
@[rust_fun "uuid::{uuid::Uuid}::as_bytes"]
def as_bytes (self : uuid.Uuid) : Result (Array Std.U8 16#usize) := ok self.bytes
end uuid.Uuid
@[rust_fun
  "core::slice::{[@T]}::first_chunk"]
@[simp] def core.slice.Slice.first_chunk : Nat := 0
@[rust_fun "core::str::{str}::trim"]
axiom core.str.Str.trim : Nat
def helper : Nat := 0
-- @[rust_fun "x"] def commented : Nat := 0
@[trait_default, rust_fun "rand_core#1::TryRngCore::unwrap_err"]
def rand_core_1.TryRngCore.unwrap_err.default : Nat := 0
"""
SELF_TEST_MODELS = {'uuid.Uuid.as_bytes', 'core.slice.Slice.first_chunk',
                    'rand_core_1.TryRngCore.unwrap_err.default'}


def hand_models(src: str) -> set[str]:
    """The full names of the `def`s with a `rust_fun` attribute in the Lean source `src`."""
    text = '\n'.join(code_lines(src))
    names: set[str] = set()
    spaces: list[str] = []
    for m in re.finditer(r'^namespace\s+(\S+)|^end\s+(\S+)|'
                         r'@\[(?:[^\]"]|"[^"]*")*?\brust_fun\s+"[^"]*"(?:[^\]"]|"[^"]*")*\]\s*'
                         r'(?:@\[[^\]]*\]\s*)*'
                         r'(?:noncomputable\s+)?(def|axiom|opaque|abbrev|theorem)\s+(\S+)', text, re.M):
        if m.group(1):
            spaces.append(m.group(1))
        elif m.group(2):
            if spaces and spaces[-1] == m.group(2):
                spaces.pop()
        elif m.group(3) == 'def':
            names.add('.'.join(spaces + [m.group(4)]))
    return names


def self_test() -> bool:
    """Check `code_lines`, `SORRY`, `TRUST` and `hand_models` on fixed cases, and print any mismatch."""
    lines = code_lines(SELF_TEST)
    sorry = {i for i, l in enumerate(lines, 1) if SORRY.search(l)}
    trust = {i for i, l in enumerate(lines, 1) if TRUST.search(l)}
    models = hand_models(SELF_TEST_MODELS_SRC)
    if sorry != SELF_TEST_SORRY or trust != SELF_TEST_TRUST or models != SELF_TEST_MODELS:
        print(f'SELF-TEST FAILED: sorry lines {sorted(sorry)}, axiom lines {sorted(trust)}, '
              f'hand models {sorted(models)}')
        return False
    print('SELF-TEST OK')
    return True


if sys.argv[1:] == ['--self-test']:
    sys.exit(0 if self_test() else 1)

root = Path(__file__).resolve().parent.parent
code_of: dict[str, list[str]] = {}


def code(entry: str) -> tuple[str, str]:
    """The file of an `rg -n` line `file:line:text` and the executable text of that line."""
    file, line, _ = entry.split(':', 2)
    if file not in code_of:
        code_of[file] = code_lines((root / file).read_text())
    return file, code_of[file][int(line) - 1]


def count(lines: list[str], pred: Callable[[str, str], bool]) -> int:
    """Count the listed lines whose file and executable text satisfy `pred`."""
    return sum(1 for l in lines if pred(*code(l)))


if len(sys.argv) != 2:
    sys.exit('usage: ledger-check.py ADMISSIONS_LOG | --self-test')
admissions = [l for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()]
ledger = (root / 'Protocols/LEDGER.md').read_text()
ok = True

print('== State table ==')
pkgs = {p['name']: p for p in json.loads((root / 'lake-manifest.json').read_text())['packages']}
toolchain = (root / 'lean-toolchain').read_text().strip()
state = dict(re.findall(r'^\| (.+?) \| (.+?) \|$', ledger, re.M))
observed = {
    '`sorry` or `sorryAx` under `Protocols/`':
        count(admissions, lambda f, t: f.startswith('Protocols/') and SORRY.search(t) is not None),
    '`sorry` or `sorryAx` under `ProtocolsTest/`':
        count(admissions, lambda f, t: f.startswith('ProtocolsTest/') and SORRY.search(t) is not None),
    '`sorry` or `sorryAx` under `rust/Libsignal/`':
        sum(1 for f in sorted((root / 'rust/Libsignal').rglob('*.lean'))
            for l in code_lines(f.read_text()) if SORRY.search(l)),
    '`axiom`, `native_decide`, `set_option` under `Protocols/` and `ProtocolsTest/`':
        count(admissions, lambda f, t: TRUST.search(t) is not None),
    'Lean': toolchain.split(':')[1],
    'Mathlib': f"{pkgs['mathlib']['rev'][:8]} ({pkgs['mathlib']['inputRev']})",
    'VCVio': pkgs['VCVio']['rev'][:8],
    'Aeneas': pkgs['aeneas']['inputRev'],
    'EllipticCurve': pkgs['EllipticCurve']['rev'][:8],
    'curve25519-dalek': pkgs['«curve25519-dalek»']['rev'][:8],
}
for key, value in observed.items():
    same = str(value) == state.get(key)
    ok &= same
    print(f"{'MATCH' if same else 'DIFF '} {key}: ledger={state.get(key)!r} observed={str(value)!r}")

print('== Hand models ==')
sections = re.findall(r"^## (?:Hand models of Rust's standard library and `subtle`|"
                      r"Other hand models of library functions)\n(.*?)(?=^## )", ledger, re.M | re.S)
# A hand model counts as listed when its name is in the Item column (the first cell) of a row.
named = {n for row in re.findall(r'^\| ([^|\n]*) \|', ''.join(sections), re.M)
         for n in re.findall(r'`([^`]+)`', row)}
model_files = sorted((root / 'rust/Libsignal/Translated').glob('*/FunsExternal.lean')) + \
    sorted((root / 'rust/Libsignal/Translated/Shared').glob('*.lean'))
for f in model_files:
    for name in sorted(hand_models(f.read_text())):
        listed = name in named
        ok &= listed
        print(f"{'MATCH' if listed else 'MISSING'} {name} ({f.relative_to(root)})")
if len(sections) != 2:
    ok = False
    print(f'DIFF  expected the two sections of hand models in the ledger, found {len(sections)}')

print('RESULT:', 'IDENTICAL' if ok else 'DIFFERS')
sys.exit(0 if ok else 1)
