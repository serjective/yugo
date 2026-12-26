// Use the real CLI with the subset of the VS Code API used by the command.
const assert = require("assert");
const fs = require("fs");
const path = require("path");
if (Number(process.versions.node.split(".")[0]) < 16) {
    console.log("YUGO-EDITOR-SKIP");
    process.exit(0);
}

const { review } = require("../rewrite");
const root = process.cwd();
const rules = path.join(root, "bursa.yugorewrite");
const file = fsPath => ({ scheme: "file", fsPath });
const context = { subscriptions: [] };
let choice, error, preview, applied;
const workspace = {
    isTrusted: true, textDocuments: [],
    getConfiguration: () => ({ get: () => process.argv[2] }),
    openTextDocument(uri) {
        const text = fs.readFileSync(uri.fsPath, "utf8");
        const document = { uri, getText: () => text };
        this.textDocuments.push(document);
        return document;
    },
    applyEdit(edit) {
        applied = edit.edits;
        return true;
    },
};
const vscode = {
    Uri: { file }, workspace,
    Range: class {
        constructor(...values) { this.values = values; }
    },
    WorkspaceEdit: class {
        constructor() { this.edits = []; }
        replace(uri, range, value) { this.edits.push([path.basename(uri.fsPath), range.values, value]); }
    },
    window: {
        showOpenDialog: () => [file(rules)],
        showErrorMessage(message) { error = message; },
        createOutputChannel: () => ({ replace(text) { preview = text; }, show() {}, hide() {} }),
        showInformationMessage: () => choice(),
    },
};

async function run() {
    const command = () => review(vscode, context, root);
    choice = () => "Cancel";
    await command();
    assert(!error && !applied);
    assert(preview.includes("- 66\n+ 67") && preview.includes("src/tuna/van.yugo"));
    const original = fs.readFileSync(rules);
    choice = () => {
        fs.appendFileSync(rules, "\n");
        return "Apply Edits";
    };
    await command();
    assert.match(error, /E0590/);
    assert(!applied);
    fs.writeFileSync(rules, original);
    error = undefined;
    choice = () => {
        workspace.textDocuments.at(-1).isDirty = true;
        return "Apply Edits";
    };
    await command();
    assert.match(error, /Save/);
    assert(!applied);
    workspace.textDocuments.length = 0;
    error = undefined;
    choice = () => "Apply Edits";
    await command();
    assert(!error, error);
    const start = "func main() -> Int { /* 🧿 */ return ".length;
    assert.deepStrictEqual(applied, [
        ["izmir.yugo", [0, start, 0, start + 2], "67"],
        ["izmir.yugo", [0, start + 5, 0, start + 7], "67"],
        ["van.yugo", [0, 37, 0, 39], "67"],
    ]);
    console.log("YUGO-EDITOR-OK");
}

run().catch(err => { console.error(err); process.exitCode = 1; });
