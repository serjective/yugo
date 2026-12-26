const vscode = require("vscode");
const fs = require("fs");
const path = require("path");

// The project of the active editor, else the first workspace folder with a yugo.toml.
function projectRoot() {
    const editor = vscode.window.activeTextEditor;
    if (editor && editor.document.uri.scheme === "file") {
        let directory = path.dirname(editor.document.uri.fsPath);
        while (true) {
            if (fs.existsSync(path.join(directory, "yugo.toml"))) {
                return directory;
            }
            const parent = path.dirname(directory);
            if (parent === directory) {
                break;
            }
            directory = parent;
        }
    }
    for (const folder of vscode.workspace.workspaceFolders || []) {
        if (fs.existsSync(path.join(folder.uri.fsPath, "yugo.toml"))) {
            return folder.uri.fsPath;
        }
    }
    return undefined;
}

function runProjectCommand(args) {
    const root = projectRoot();
    if (!root) {
        vscode.window.showWarningMessage("No yugo.toml above this file; create a project with `yugoc init`.");
        return;
    }
    const compiler = vscode.workspace.getConfiguration("yugo").get("compiler.path") || "yugoc";
    const terminal = vscode.window.createTerminal({ name: "Yugo", cwd: root, shellPath: compiler, shellArgs: args });
    terminal.show();
}

function activate(context) {
    const factory = {
        createDebugAdapterDescriptor(session) {
            const configured = vscode.workspace.getConfiguration("yugo").get("debugger.path");
            const args = ["--dap"];
            for (const root of session.configuration.modulePaths || []) {
                args.push("-I", root);
            }
            for (const root of session.configuration.packageRoots || []) {
                args.push("--package-root", root);
            }
            return new vscode.DebugAdapterExecutable(configured || "yugodbg", args);
        },
    };
    context.subscriptions.push(vscode.debug.registerDebugAdapterDescriptorFactory("yugo", factory));
    context.subscriptions.push(vscode.commands.registerCommand("yugo.rewrite", () =>
        require("./rewrite").review(vscode, context, projectRoot())));
    const commands = {
        "yugo.build": ["build"],
        "yugo.run": ["run"],
        "yugo.test": ["test"],
        "yugo.fetch": ["fetch"],
        "yugo.update": ["update"],
    };
    for (const [name, args] of Object.entries(commands)) {
        context.subscriptions.push(vscode.commands.registerCommand(name, () => runProjectCommand(args)));
    }
}

function deactivate() {}

module.exports = { activate, deactivate };
