/** Route Pi's coding tools to the benchmark's Docker workspace, not the host. */
import { execFile } from "node:child_process";
import { accessSync, constants } from "node:fs";
import { posix as path } from "node:path";
import type { ExtensionAPI } from "@earendil-works/pi-coding-agent";
import {
  createBashToolDefinition, createEditToolDefinition, createFindToolDefinition,
  createGrepToolDefinition, createLsToolDefinition, createReadToolDefinition,
  createWriteToolDefinition, truncateHead,
} from "@earendil-works/pi-coding-agent";

const WORK = "/work";
const LIMIT = 1024 * 1024;
const quote = (arg: string) => `'${arg.replaceAll("'", "'\\''")}'`;
const command = (args: string[]) => args.map(quote).join(" ");
const within = (root: string, file: string) => file === root || file.startsWith(`${root}/`);
const count = (value: number | undefined, fallback: number, max = 1000) =>
  Math.max(1, Math.min(Math.floor(value ?? fallback), max));

function guest(raw: string, write = false): string {
  const file = path.resolve(WORK, raw.replace(/^@/, ""));
  if (within(WORK, file) || (!write && ["/deps", "/lean"].some((root) => within(root, file)))) return file;
  throw new Error(write ? "Write paths must be inside /work." : "Read paths must be inside /work, /deps or /lean.");
}

export default function (pi: ExtensionAPI) {
  const bridge = process.env.PROOF_HARNESS_SHELL;
  if (!bridge || !path.isAbsolute(bridge)) throw new Error("Missing proof-harness Docker shell");
  accessSync(bridge, constants.X_OK);

  const run = (script: string, signal?: AbortSignal, input?: string): Promise<Buffer> =>
    new Promise((resolve, reject) => {
      const child = execFile(bridge, ["-c", script], {
        encoding: "buffer", maxBuffer: 2 * LIMIT, timeout: 50_000, signal,
      }, (err, out, stderr) => {
        if (err) reject(new Error(stderr.toString("utf8").trim().slice(0, 2000) || err.message));
        else resolve(out);
      });
      child.stdin?.on("error", () => {}); // A failed command can close stdin before the write finishes.
      child.stdin?.end(input);
    });

  async function exists(file: string) {
    return (await run(`if test -e ${quote(guest(file))}; then printf yes; fi`)).length > 0;
  }
  async function readFile(file: string) {
    const p = quote(guest(file));
    const bytes = await run(`test -f ${p} && head -c ${LIMIT + 1} -- ${p}`);
    if (bytes.length > LIMIT) throw new Error("File exceeds the workspace tool's 1 MiB read limit.");
    return bytes;
  }
  async function writeFile(file: string, text: string) {
    if (Buffer.byteLength(text) > LIMIT) throw new Error("File exceeds the workspace tool's 1 MiB write limit.");
    const p = quote(guest(file, true));
    await run(`if test -e ${p}; then test -f ${p} || exit 1; fi; cat > ${p}`, undefined, text);
  }
  function checkFile(file: string, write = false) {
    const p = quote(guest(file, write));
    return run(`test -f ${p} && test -r ${p}${write ? ` && test -w ${p}` : ""}`).then(() => {});
  }

  // Use native Pi schemas, patch handling, limits and renderers. Pass only validated
  // guest paths to the definitions, and do not give their executors Pi's host cwd.
  const read = createReadToolDefinition(WORK, { operations: { readFile, access: checkFile } });
  const edit = createEditToolDefinition(WORK, { operations: { readFile, writeFile, access: (p) => checkFile(p, true) } });
  const write = createWriteToolDefinition(WORK, { operations: {
    writeFile,
    mkdir: (p) => run(command(["mkdir", "-p", "--", guest(p, true)])).then(() => {}),
  } });
  pi.registerTool({ ...read, execute: (id, args, signal, update) =>
    read.execute(id, { ...args, path: guest(args.path) }, signal, update) });
  pi.registerTool({ ...edit, execute: (id, args, signal, update) =>
    edit.execute(id, { ...args, path: guest(args.path, true) }, signal, update) });
  pi.registerTool({ ...write, execute: (id, args, signal, update) =>
    write.execute(id, { ...args, path: guest(args.path, true) }, signal, update) });
  pi.registerTool(createBashToolDefinition(process.cwd(), { shellPath: bridge, exposeSessionEnvironment: false }));

  const find = createFindToolDefinition(WORK, { operations: {
    exists,
    async glob(pattern, cwd, { limit }) {
      const root = guest(cwd);
      const glob = pattern.replace(/^\.\//, "");
      const max = count(limit, 1001, 1001);
      const fd = ["fd", "--hidden", "--glob", "--absolute-path", "--print0", "--max-results", String(max),
        "--exclude", ".git", "--exclude", "node_modules", ...(glob.includes("/") ? ["--full-path"] : []), "--", glob, root];
      const patternArgs = glob.includes("/") ? ["-path", `${root}/${glob}`] : ["-name", glob];
      const fallback = ["find", root, "-type", "d", "(", "-name", ".git", "-o", "-name", "node_modules", ")", "-prune",
        "-o", ...patternArgs, "-print0"];
      const out = await run(`if command -v fd >/dev/null; then ${command(fd)}; else ${command(fallback)} | head -z -n ${max}; fi`);
      return out.toString("utf8").split("\0").filter(Boolean);
    },
  } });
  pi.registerTool({ ...find, execute: (id, args, signal, update) =>
    find.execute(id, { ...args, path: guest(args.path ?? WORK), limit: count(args.limit, 1000) }, signal, update) });

  const ls = createLsToolDefinition(WORK);
  pi.registerTool({ ...ls, async execute(_id, args, signal) {
    const dir = guest(args.path ?? WORK);
    const max = count(args.limit, 500);
    const script = `test -d ${quote(dir)} && { ${command(["ls", "-A1p", "--color=never", "--", dir])} | head -n ${max + 1}; ` +
      'rc=${PIPESTATUS[0]}; test "$rc" = 0 || test "$rc" = 141; }';
    const text = (await run(script, signal)).toString("utf8");
    const items = text.trimEnd().split("\n");
    const truncation = truncateHead(items.slice(0, max).join("\n"));
    return { content: [{ type: "text", text: (truncation.content || "(empty directory)") +
      (items.length > max || truncation.truncated ? "\n[More entries omitted]" : "") }], details: undefined };
  } });

  const grep = createGrepToolDefinition(WORK);
  pi.registerTool({ ...grep,
    description: "Search within the Lean workspace and library. Returns file paths and line numbers; output is bounded.",
    async execute(_id, args, signal) {
      const root = guest(args.path ?? WORK);
      const max = count(args.limit, 100);
      const context = args.context ? count(args.context, 1, 10) : 0;
      const common = ["--line-number", "--with-filename", "--color=never", "--max-count", String(max),
        ...(args.ignoreCase ? ["--ignore-case"] : []),
        ...(args.literal ? ["--fixed-strings"] : []), "--context", String(context)];
      const rg = command(["rg", "--no-config", "--no-heading", "--hidden", ...common,
        ...(args.glob ? ["--glob", args.glob] : []), "--", args.pattern, root]);
      const gnu = command(["grep", "-r", ...(args.literal ? [] : ["-E"]), "--binary-files=without-match", ...common,
        "--exclude-dir=.git", "--exclude-dir=node_modules", ...(args.glob ? ["--include", args.glob] : []),
        "--", args.pattern, root]);
      const script = `if command -v rg >/dev/null; then ${rg}; else ${gnu}; fi | head -n ${max + 1}; ` +
        'rc=${PIPESTATUS[0]}; test "$rc" = 0 || test "$rc" = 1 || test "$rc" = 141';
      const text = (await run(script, signal)).toString("utf8");
      const lines = text.trimEnd().split("\n");
      const truncation = truncateHead(lines.slice(0, max).join("\n"));
      return { content: [{ type: "text", text: (truncation.content || "No matches found") +
        (lines.length > max || truncation.truncated ? "\n[More matches omitted]" : "") }], details: undefined };
    },
  });
}
