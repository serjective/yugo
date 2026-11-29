def embedded_tables(directory, tables):
    accessors = []
    assets = {}
    for name, content in tables.items():
        relative = f"assets/{name}.bin"
        accessors.append(f'func {name}() -> StaticBytes {{ return #embed_bytes("{relative}") }}')
        assets[directory / relative] = content
    return accessors, assets


def write_outputs(outputs, *, check):
    for path, content in outputs.items():
        if isinstance(content, str):
            content = content.encode("utf-8")
        if check:
            if not path.is_file() or path.read_bytes() != content:
                raise SystemExit(f"Generated output differs: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
