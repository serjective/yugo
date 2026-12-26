const { execFile } = require("child_process");
const { createHash } = require("crypto");
const fs = require("fs");
const path = require("path");
const { promisify } = require("util");

let output;
let reviewing = false;

function saved(workspace, root, rules) {
    for (const doc of workspace.textDocuments) {
        if (!doc.isDirty || doc.uri.scheme !== "file") continue;
        const file = doc.uri.fsPath;
        if (file === rules || file === path.join(root, "yugo.toml") ||
            file === path.join(root, "yugo.lock") || file.startsWith(path.join(root, "src") + path.sep)) {
            throw new Error("Save " + file + " before reviewing a rewrite.");
        }
    }
}

async function preview(tool, root, rules, digest) {
    const args = ["--package", root, "--rules", rules, "--workspace-edit"];
    if (digest) args.push("--expect-preview", digest);
    let result;
    try {
        result = await promisify(execFile)(tool, args, {
            cwd: root, timeout: 60000, maxBuffer: 32 << 20, windowsHide: true,
        });
    } catch (err) {
        let problem;
        try { problem = JSON.parse(err.stderr).diagnostics[0]; } catch {}
        if (!problem) throw err;
        const at = problem.range;
        const location = at?.file ? at.file + ":" + at.line + ":" + at.column + " " : "";
        throw new Error(location + problem.code + " " + problem.message);
    }
    const plan = JSON.parse(result.stdout);
    if (plan.schemaVersion !== 1 || plan.positionEncoding !== "utf-16" ||
        !/^sha256:[0-9a-f]{64}$/.test(plan.previewDigest) || (digest && digest !== plan.previewDigest)) {
        throw new Error("Invalid or stale rewrite preview. Run Rewrite Project again.");
    }
    return plan;
}

function diff(root, documents) {
    const lines = [];
    for (const doc of documents) {
        lines.push("--- " + path.relative(root, doc.file));
        for (const edit of doc.edits) {
            const start = edit.range.start;
            lines.push("@@ " + (start.line + 1) + ":" + (start.character + 1) + " @@",
                "- " + edit.original.replace(/\r?\n/g, "\n- "),
                "+ " + edit.newText.replace(/\r?\n/g, "\n+ "));
        }
    }
    return lines.join("\n");
}

async function review(vscode, context, project) {
    const { workspace, window } = vscode;
    if (reviewing) return window.showWarningMessage("Finish the current rewrite review first.");
    if (!project || !workspace.isTrusted) {
        return window.showWarningMessage("Open a trusted local Yugo project to review rewrites.");
    }
    reviewing = true;
    try {
        const root = fs.realpathSync(project);
        const selected = await window.showOpenDialog({
            title: "Choose a Yugo rewrite rule file", defaultUri: vscode.Uri.file(root),
            canSelectMany: false, canSelectFolders: false, canSelectFiles: true,
        });
        if (!selected?.length) return;
        if (selected[0].scheme !== "file") throw new Error("Choose a local rewrite rule file.");
        const rules = selected[0].fsPath;
        const tool = workspace.getConfiguration("yugo").get("rewrite.path") || "yugo-rewrite";
        saved(workspace, root, rules);
        const plan = await preview(tool, root, rules);
        if (!plan.documents.length) return window.showInformationMessage("No rewrite matches.");
        if (!output) {
            output = window.createOutputChannel("Yugo Rewrite", "diff");
            context.subscriptions.push(output);
        }
        output.replace(diff(root, plan.documents));
        output.show(true);
        const count = plan.documents.reduce((n, doc) => n + doc.edits.length, 0);
        const answer = await window.showInformationMessage(
            "Review " + count + " edits in Yugo Rewrite. Apply to unsaved buffers?", "Apply Edits", "Cancel");
        if (answer !== "Apply Edits") return;

        // Load everything first. No await between validating the last snapshot
        // and submitting one text-only WorkspaceEdit for the entire project.
        const opened = [];
        for (const doc of plan.documents) {
            if (!doc.file.startsWith(path.join(root, "src") + path.sep) ||
                fs.realpathSync(doc.file) !== doc.file || !doc.file.endsWith(".yugo")) {
                throw new Error("Unexpected rewrite path " + doc.file);
            }
            opened.push(await workspace.openTextDocument(vscode.Uri.file(doc.file)));
        }
        await preview(tool, root, rules, plan.previewDigest);
        saved(workspace, root, rules);
        const changes = new vscode.WorkspaceEdit();
        for (const [index, doc] of plan.documents.entries()) {
            const buffer = opened[index];
            if (buffer.isClosed || buffer.isDirty ||
                createHash("sha256").update(buffer.getText()).digest("hex") !== doc.sha256) {
                throw new Error(doc.file + " changed. Review the rewrite again.");
            }
            for (const edit of doc.edits) {
                const { start, end } = edit.range;
                const range = new vscode.Range(start.line, start.character, end.line, end.character);
                changes.replace(buffer.uri, range, edit.newText);
            }
        }
        if (!await workspace.applyEdit(changes)) {
            throw new Error("VS Code rejected the edits. Review the project again.");
        }
        output.hide();
        window.showInformationMessage("Applied Yugo edits. Review and save the modified files.");
    } catch (error) {
        window.showErrorMessage(error.message);
    } finally {
        reviewing = false;
    }
}

module.exports = { review };
