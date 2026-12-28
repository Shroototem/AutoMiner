// Block lists, as they're written in the settings: "mod:block", "#mod:group", "*_ore" and "!mod:block" (all but this one).
// The same rules as compile() in lib/config.js.

// An entry can also be { names: [...], y: [lowest, highest] }.
export const names = (list) => (list || []).flatMap((e) => (typeof e === "string" ? [e] : (e && e.names) || []));

// { exact, except: names, wide: [{ src, group } or { src, re }] }
export function parseList(list) {
  const exact = new Set(), except = new Set(), wide = [];
  for (const e of names(list)) {
    if (e.startsWith("!")) except.add(e.slice(1));
    else if (e.startsWith("#")) wide.push({ src: e, group: e.slice(1) });
    else if (e.includes("*")) wide.push({ src: e, re: new RegExp("^" + e.replace(/[.+?^${}()|[\]\\]/g, "\\$&").replace(/\*/g, ".*") + "$") });
    else exact.add(e);
  }
  return { exact, except, wide };
}
