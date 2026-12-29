/**
 * Tests of the LLBC reader on real Charon output in both `fun_decls` formats, and on the shapes it
 * must reject. Run with `npm test`.
 *
 * The two samples in scripts/tests/llbc/ are Charon's complete output, gzipped, for the same slice
 * of libsignal-core (rooted at `curve::PublicKey::deserialize`): `vector.llbc.json.gz` from Charon
 * 0.1.332 (`c15e066`), `item-map.llbc.json.gz` from Charon 0.1.343 (`bea3fcc`), which writes the
 * new formats. scripts/tests/llbc/README.md gives the commands.
 */
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";
import { readFunctions, rootBodies } from "./llbc.js";

const dir = path.join(path.dirname(fileURLToPath(import.meta.url)), "..", "tests", "llbc");
const sample = (name: string): Record<string, unknown> =>
  JSON.parse(gunzipSync(fs.readFileSync(path.join(dir, name))).toString("utf8")) as Record<string, unknown>;

/** A copy of `llbc` with `fun_decls` replaced. */
function withEntries(llbc: Record<string, unknown>, entries: unknown): Record<string, unknown> {
  const translated = { ...(llbc.translated as Record<string, unknown>), fun_decls: entries };
  return { ...llbc, translated };
}

const vector = sample("vector.llbc.json.gz");
const itemMap = sample("item-map.llbc.json.gz");
const entriesOf = (llbc: Record<string, unknown>): unknown[] =>
  (llbc.translated as { fun_decls: unknown[] }).fun_decls;

test("reads the vector format, with its null entries", () => {
  const result = readFunctions(vector);
  assert.equal(result.format, "vector");
  const entries = entriesOf(vector);
  assert.ok(entries.some((entry) => entry === null), "the sample has a null entry");
  assert.equal(result.untranslated, entries.filter((entry) => entry === null).length);
  assert.equal(result.declarations.length + result.untranslated, entries.length);
});

test("reads the item-map format, with its Err entries", () => {
  const result = readFunctions(itemMap);
  assert.equal(result.format, "item-map");
  const entries = entriesOf(itemMap) as Record<string, unknown>[];
  assert.ok(entries.some((entry) => "Err" in entry), "the sample has an Err entry");
  assert.equal(result.untranslated, entries.filter((entry) => "Err" in entry).length);
  assert.equal(result.declarations.length + result.untranslated, entries.length);
});

test("the item-map sample writes names as hash-consed nodes, the vector sample as arrays", () => {
  const firstName = (llbc: Record<string, unknown>): unknown => {
    const entry = entriesOf(llbc).find((e) => e !== null && !(e as Record<string, unknown>).Err) as Record<string, unknown>;
    const declaration = (entry.Ok ?? entry) as { item_meta: { name: unknown } };
    return declaration.item_meta.name;
  };
  assert.ok(Array.isArray(firstName(vector)));
  assert.ok(!Array.isArray(firstName(itemMap)));
  for (const declaration of readFunctions(itemMap).declarations) {
    assert.ok(Array.isArray(declaration.item_meta.name));
  }
});

test("both formats give the same root bodies for the same crate slice", () => {
  const fromVector = rootBodies(vector);
  const fromItemMap = rootBodies(itemMap);
  assert.deepEqual(fromItemMap, fromVector);
  const root = fromVector.find((body) => body.name === "libsignal_core::curve::deserialize");
  assert.ok(root, "deserialize is a root");
  assert.equal(root.opacity, "Transparent");
  assert.ok(root.body.includes("Structured"));
});

test("a unit body named Structured is not a structured body", () => {
  const declaration = entriesOf(vector).find((entry) => entry !== null) as Record<string, unknown>;
  const meta = { ...(declaration.item_meta as Record<string, unknown>), is_local: true, started_from: true };
  const [root] = rootBodies(withEntries(vector, [{ ...declaration, item_meta: meta, body: "Structured" }]));
  assert.deepEqual(root.body, ["unit:Structured"]);
});

test("reads a long fun_decls array with hash-consed names", () => {
  // An entry whose name refers to a node defined elsewhere makes the reader walk the whole file.
  const entries = entriesOf(itemMap) as Record<string, unknown>[];
  const ok = entries.find((entry) =>
    "Ok" in entry && JSON.stringify((entry.Ok as { item_meta: { name: unknown } }).item_meta.name).includes("Deduplicated"));
  const err = entries.find((entry) => "Err" in entry);
  assert.ok(ok && err, "the sample has both kinds of entry");
  const long = [ok, ...new Array(149_999).fill(err)];
  const result = readFunctions(withEntries(itemMap, long));
  assert.equal(result.untranslated, 149_999);
  assert.equal(result.declarations.length, 1);
});

test("rejects unknown shapes", () => {
  const declaration = entriesOf(vector).find((entry) => entry !== null);
  const cases: [string, unknown, RegExp][] = [
    ["fun_decls as an object", { 0: declaration }, /must be an array/],
    ["an empty fun_decls", [], /is empty/],
    ["a number entry", [declaration, 3], /fun_decls\[1\]: unknown fun_decls entry: number/],
    ["an object without item_meta", [{ def_id: 0 }], /unknown fun_decls entry: an object/],
    ["an Ok and an Err in one entry", [{ Ok: declaration, Err: {} }], /unknown fun_decls entry/],
    ["mixed formats", [declaration, { Ok: declaration }], /mixes the vector and item-map formats/],
    ["a null in the item-map format", [{ Ok: declaration }, null], /mixes the item-map and vector formats/],
    ["an Err without a reason", [{ Err: { name: [] } }], /expected \{name, reason\}/],
    ["an Ok without a declaration", [{ Ok: null }], /expected a function declaration, found null/],
    ["is_local missing", [{ ...(declaration as object),
      item_meta: { ...((declaration as Record<string, unknown>).item_meta as object), is_local: undefined } }],
      /is_local and item_meta.started_from must be booleans/],
    ["a body that is neither a string nor an object", [{ ...(declaration as object), body: 1 }],
      /body must be a unit variant or an object with one variant/],
    ["a body with two variants", [{ ...(declaration as object), body: { Structured: null, Opaque: null } }],
      /body must be a unit variant or an object with one variant/],
    ["a body variant without payload", [{ ...(declaration as object), body: { Structured: null } }],
      /body must be a unit variant or an object with one variant/],
    ["a Structured payload that is false", [{ ...(declaration as object), body: { Structured: false } }],
      /a Structured body must be a record with locals, span and body/],
    ["a Structured payload that is an array", [{ ...(declaration as object), body: { Structured: [] } }],
      /a Structured body must be a record with locals, span and body/],
    ["an empty Structured record", [{ ...(declaration as object), body: { Structured: {} } }],
      /a Structured body must be a record with locals, span and body/],
  ];
  for (const [label, entries, message] of cases) {
    assert.throws(() => readFunctions(withEntries(vector, entries)), message, label);
  }
  assert.throws(() => readFunctions({ translated: null }), /expected an object with a `translated` object/);
  const named = (name: unknown): unknown[] =>
    [{ ...(declaration as Record<string, unknown>),
      item_meta: { ...((declaration as Record<string, unknown>).item_meta as object), name } }];
  assert.throws(() => readFunctions(withEntries(vector, named({ Deduplicated: 123456 }))),
    /refers to an unknown name node 123456/);
  assert.throws(() => readFunctions(withEntries(vector, named("curve"))),
    /must be a list of path elements or a name node, found string/);
  assert.throws(() => readFunctions(withEntries(vector,
    named({ Value: [1, { parent: { Value: [2, { parent: null, elem: 5 }] }, elem: { Ident: ["x", 0] } }] }))),
    /must be a list of path elements/);
});
