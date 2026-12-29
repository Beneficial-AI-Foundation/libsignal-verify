/**
 * Read the function declarations of a Charon LLBC file.
 *
 * Charon has written `translated.fun_decls` in two formats:
 *
 * - "vector": an array whose entries are a function declaration or `null` (an item that was not
 *   translated). Charon writes this format up to at least 0.1.332 (commit `c15e066`).
 * - "item-map": an array whose entries are `{"Ok": <declaration>}` or
 *   `{"Err": {"name": ..., "reason": ...}}` for an item that was not translated, with no `null`s.
 *   Charon writes this format from 0.1.343 (commit `bea3fcc`) on, at the latest.
 *
 * The name of a declaration (`item_meta.name`) also has two forms: an array of path elements, or,
 * in the later versions, a hash-consed list of nodes `{"parent": <name or null>, "elem": <path
 * element>}`, where a node is written `{"Value": [id, node]}` the first time and
 * `{"Deduplicated": id}` after that, anywhere in the file. Both are read into the array form.
 *
 * Every other shape is rejected with an error that names the entry, so that a future format change
 * stops the extraction instead of silently dropping declarations.
 */

export type LlbcFormat = "vector" | "item-map";

export interface LlbcFunction {
  item_meta: {
    is_local: boolean; started_from: boolean; opacity: string;
    name: { Ident?: [string, number] }[];
  };
  body: string | Record<string, unknown>;
}

export interface LlbcFunctions {
  format: LlbcFormat;
  /** The translated declarations, in file order. */
  declarations: LlbcFunction[];
  /** Number of entries for items that were not translated (`null` or `Err`). */
  untranslated: number;
}

/** A root function of the crate: its path, its opacity and the variant names of its body. */
export interface RootBody { name: string; opacity: string; body: string[] }

function isObject(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function describe(value: unknown): string {
  if (value === null) return "null";
  if (Array.isArray(value)) return "an array";
  if (isObject(value)) return `an object with keys [${Object.keys(value).join(", ")}]`;
  return typeof value;
}

/** Check the fields the extraction reads; reject anything else. */
function checkDeclaration(value: unknown, where: string): LlbcFunction {
  if (!isObject(value)) throw new Error(`${where}: expected a function declaration, found ${describe(value)}`);
  const meta = value.item_meta;
  if (!isObject(meta)) throw new Error(`${where}: missing item_meta object`);
  if (typeof meta.is_local !== "boolean" || typeof meta.started_from !== "boolean") {
    throw new Error(`${where}: item_meta.is_local and item_meta.started_from must be booleans`);
  }
  if (typeof meta.opacity !== "string") throw new Error(`${where}: item_meta.opacity must be a string`);
  if (!Array.isArray(meta.name) || !meta.name.every(isObject)) {
    throw new Error(`${where}: item_meta.name must be a list of path elements`);
  }
  for (const part of meta.name as Record<string, unknown>[]) {
    const ident = part.Ident;
    if (ident !== undefined &&
        !(Array.isArray(ident) && ident.length === 2 && typeof ident[0] === "string" && typeof ident[1] === "number")) {
      throw new Error(`${where}: unexpected Ident path element ${JSON.stringify(ident)}`);
    }
  }
  // A body is a unit variant (a string, such as "Opaque") or an object with exactly one variant
  // whose payload is not null (such as {"Structured": …}).
  const body = value.body;
  const oneVariant = isObject(body) && Object.keys(body).length === 1 &&
    Object.values(body)[0] !== null && Object.values(body)[0] !== undefined;
  if (!("body" in value) || !(typeof body === "string" || oneVariant)) {
    throw new Error(`${where}: body must be a unit variant or an object with one variant, found ${describe(body)}`);
  }
  // A structured body is Charon's expression-body record; check the fields that every version has.
  if (isObject(body) && "Structured" in body) {
    const record = body.Structured;
    if (!isObject(record) || !isObject(record.locals) || !("body" in record) || !("span" in record)) {
      throw new Error(`${where}: a Structured body must be a record with locals, span and body, found ${describe(record)}`);
    }
  }
  return value as unknown as LlbcFunction;
}

type NameNode = { parent: unknown; elem: unknown };

/** The hash-consed name nodes of the file, by id: every `{"Value": [id, {parent, elem}]}`. */
function nameNodes(llbc: unknown): Map<number, NameNode> {
  const nodes = new Map<number, NameNode>();
  const pending: unknown[] = [llbc];
  while (pending.length) {
    const value = pending.pop();
    if (Array.isArray(value)) {
      for (const item of value) pending.push(item);
    } else if (isObject(value)) {
      const wrapped = value.Value;
      if (Object.keys(value).length === 1 && Array.isArray(wrapped) && wrapped.length === 2 &&
          typeof wrapped[0] === "number" && isObject(wrapped[1]) &&
          Object.keys(wrapped[1]).sort().join() === "elem,parent") {
        const node = wrapped[1] as NameNode;
        const seen = nodes.get(wrapped[0]);
        if (seen !== undefined && JSON.stringify(seen) !== JSON.stringify(node)) {
          throw new Error(`LLBC: two different name nodes with id ${wrapped[0]}`);
        }
        nodes.set(wrapped[0], node);
      }
      for (const item of Object.values(value)) pending.push(item);
    }
  }
  return nodes;
}

/** Read a name in either form into the array of its path elements, from the root. */
function decodeName(name: unknown, nodes: () => Map<number, NameNode>, where: string): unknown {
  if (Array.isArray(name)) return name;
  const path: unknown[] = [];
  let current = name;
  for (let depth = 0; current !== null; depth++) {
    if (depth > 10_000) throw new Error(`${where}: item_meta.name does not end`);
    let node: NameNode | undefined;
    if (isObject(current) && Object.keys(current).length === 1 && "Deduplicated" in current) {
      node = nodes().get(current.Deduplicated as number);
      if (node === undefined) {
        throw new Error(`${where}: item_meta.name refers to an unknown name node ${String(current.Deduplicated)}`);
      }
    } else if (isObject(current) && Object.keys(current).length === 1 && Array.isArray(current.Value) &&
        current.Value.length === 2 && isObject(current.Value[1]) &&
        Object.keys(current.Value[1]).sort().join() === "elem,parent") {
      node = current.Value[1] as NameNode;
    } else {
      throw new Error(`${where}: item_meta.name must be a list of path elements or a name node, found ${describe(current)}`);
    }
    path.unshift(node.elem);
    current = node.parent;
  }
  return path;
}

/** A copy of the declaration with its name in the array form. */
function withDecodedName(value: unknown, nodes: () => Map<number, NameNode>, where: string): unknown {
  if (!isObject(value) || !isObject(value.item_meta)) return value;
  const name = decodeName(value.item_meta.name, nodes, where);
  return { ...value, item_meta: { ...value.item_meta, name } };
}

/** Classify one `fun_decls` entry. */
function entryFormat(entry: unknown): LlbcFormat | "null" {
  if (entry === null) return "null";
  if (isObject(entry)) {
    const keys = Object.keys(entry);
    if (keys.length === 1 && (keys[0] === "Ok" || keys[0] === "Err")) return "item-map";
    if ("item_meta" in entry) return "vector";
  }
  throw new Error(`unknown fun_decls entry: ${describe(entry)}`);
}

/** Read `translated.fun_decls` in either format. Throws on an unknown or mixed shape. */
export function readFunctions(llbc: unknown): LlbcFunctions {
  if (!isObject(llbc) || !isObject(llbc.translated)) {
    throw new Error("LLBC: expected an object with a `translated` object");
  }
  const entries = llbc.translated.fun_decls;
  if (!Array.isArray(entries)) {
    throw new Error(`LLBC: translated.fun_decls must be an array, found ${describe(entries)}`);
  }
  let table: Map<number, NameNode> | undefined;
  const nodes = (): Map<number, NameNode> => (table ??= nameNodes(llbc));
  let format: LlbcFormat | undefined;
  let untranslated = 0;
  const declarations: LlbcFunction[] = [];
  entries.forEach((entry, index) => {
    const where = `LLBC fun_decls[${index}]`;
    let kind: LlbcFormat | "null";
    try {
      kind = entryFormat(entry);
    } catch (err) {
      throw new Error(`${where}: ${(err as Error).message}`);
    }
    // `null` belongs to the vector format only.
    const entryKind: LlbcFormat = kind === "null" ? "vector" : kind;
    if (format !== undefined && format !== entryKind) {
      throw new Error(`${where}: mixes the ${format} and ${entryKind} formats of fun_decls`);
    }
    format = entryKind;
    if (kind === "null") {
      untranslated++;
    } else if (kind === "vector") {
      declarations.push(checkDeclaration(withDecodedName(entry, nodes, where), where));
    } else {
      const wrapper = entry as Record<string, unknown>;
      if ("Ok" in wrapper) {
        declarations.push(checkDeclaration(withDecodedName(wrapper.Ok, nodes, `${where}.Ok`), `${where}.Ok`));
      } else {
        const error = wrapper.Err;
        if (!isObject(error) || !("name" in error) || typeof error.reason !== "string") {
          throw new Error(`${where}.Err: expected {name, reason}, found ${describe(error)}`);
        }
        untranslated++;
      }
    }
  });
  if (format === undefined) throw new Error("LLBC: translated.fun_decls is empty");
  return { format, declarations, untranslated };
}

/** The local functions Charon started from, with their bodies' variant names. */
export function rootBodies(llbc: unknown): RootBody[] {
  return readFunctions(llbc).declarations
    .filter(({ item_meta }) => item_meta.is_local && item_meta.started_from)
    .map(({ item_meta, body }) => ({
      name: item_meta.name.flatMap((part) => part.Ident ? [part.Ident[0]] : []).join("::"),
      opacity: item_meta.opacity,
      // A unit variant is not a body with code: it is reported with a prefix, so that a string
      // "Structured" does not count as a structured body.
      body: typeof body === "object" && body !== null ? Object.keys(body) : [`unit:${body}`],
    }));
}
