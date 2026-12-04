/** Docstrings and comments (where a file describes itself), and the code without them.
 * @param {string} src
 */
export function splitLean(src) {
  let code = "";
  let docs = "";
  let i = 0;
  while (i < src.length) {
    if (src.startsWith("/-", i)) {
      // block comment or docstring, nested like Lean's
      let depth = 1;
      let j = i + 2;
      while (j < src.length && depth > 0) {
        if (src.startsWith("/-", j)) { depth++; j += 2; }
        else if (src.startsWith("-/", j)) { depth--; j += 2; }
        else j++;
      }
      docs += src.slice(i, j) + "\n";
      code += " ";
      i = j;
    } else if (src.startsWith("--", i)) {
      const j = src.indexOf("\n", i);
      const end = j < 0 ? src.length : j;
      docs += src.slice(i, end) + "\n";
      i = end;
    } else if (src[i] === '"') {
      // a string literal is neither code nor documentation
      let j = i + 1;
      while (j < src.length && src[j] !== '"') j += src[j] === "\\" ? 2 : 1;
      code += '""';
      i = j + 1;
    } else {
      code += src[i];
      i++;
    }
  }
  return { code, docs };
}

const ident = "[\\p{L}_][\\p{L}\\p{N}_']*";
const nat = "(?:ℕ|Nat)";
const list = "\\[\\s*\\d+(?:\\s*,\\s*\\d+)*\\s*\\]";
const index = "(?:\\[\\s*" + ident + "\\s*\\](?:\\?\\s*\\.getD\\s+\\d+|!)|\\.getD\\s+" + ident + "\\s+\\d+)";
const lookupDef = new RegExp("^[ \\t]*(?:def|abbrev)\\s+(" + ident + ")\\s*\\(\\s*(" + ident +
  ")\\s*:\\s*" + nat + "\\s*\\)\\s*:\\s*" + nat + "\\s*:=\\s*(" + list + "\\s*" + index +
  ")\\s+(?=theorem\\s+main\\b)", "mu");
const quantifiedEquality = new RegExp("^theorem\\s+main\\s*:\\s*∀\\s+(" + ident + ")\\s*:\\s*" + nat +
  "\\s*,\\s*([^:=]+?)\\s*=\\s*([^:=]+?)\\s*:=\\s*(?:by\\s+)?sorry\\b", "u");

/** @param {string} text */
function tokens(text) {
  return text.match(/[\p{L}_][\p{L}\p{N}_']*|\d+|[^\s]/gu) ?? [];
}

/**
 * A source-review hint for the literal-table case of the restatement check in PR #118631.
 * Require the definition and the entire equality together. Token equality allows whitespace and
 * a renamed index, while keeping operators, delimiters, list entries and default values intact.
 * @param {string} source Complete merged Lean file, before the catalogue extracts theorem main.
 * @returns {string | undefined} The repeated definition's name.
 */
export function copiedLiteralLookup(source) {
  const { code } = splitLean(source);
  const def = lookupDef.exec(code);
  if (!def) return;
  const main = quantifiedEquality.exec(code.slice(def.index + def[0].length));
  if (!main) return;
  const [, name, parameter, body] = def;
  const [, variable, left, right] = main;
  if (name === variable) return;
  const definition = tokens(body);
  const afterList = definition.indexOf("]") + 1;
  const indexAt = afterList + (definition[afterList] === "[" ? 1 : 2);
  if (definition[indexAt] !== parameter) return;
  definition[indexAt] = variable;
  for (const [call, value] of [[left, right], [right, left]]) {
    const application = tokens(call);
    const lookup = tokens(value);
    if (application.length === 2 && application[0] === name && application[1] === variable &&
        lookup.length === definition.length && lookup.every((t, i) => t === definition[i])) return name;
  }
}
