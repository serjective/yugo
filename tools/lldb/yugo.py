"""LLDB data formatters for Yugo programs (debug-info encoding version 3 (also reads version 2)).

Load with:  (lldb) command script import /path/to/yugolang/tools/lldb/yugo.py

The compiler describes Yugo values in C-compatible DWARF:
enums are `{tag, payload}` records whose tag enumeration is named `<Enum>.Case`,
text is `{data, count}`, and owners are pointers to runtime control blocks named
`yugo::<Family>Control<T>`. These formatters present them as Yugo values. Every
formatter bounds the elements and bytes it reads.
"""

import lldb

MAX_ELEMENTS = 256
MAX_TEXT_BYTES = 4096
CATEGORY = "yugo"


def _unsigned(value, name):
    child = value.GetChildMemberWithName(name)
    return child.GetValueAsUnsigned(0) if child.IsValid() else 0


def _signed(value, name):
    child = value.GetChildMemberWithName(name)
    return child.GetValueAsSigned(0) if child.IsValid() else 0


def _read(process, address, size):
    if not process or not process.IsValid() or size == 0 or address == 0:
        return None
    error = lldb.SBError()
    data = process.ReadMemory(address, size, error)
    return data if error.Success() else None


def _quote(text):
    escaped = []
    for character in text:
        code = ord(character)
        if character in '"\\':
            escaped.append("\\" + character)
        elif character == "\n":
            escaped.append("\\n")
        elif character == "\t":
            escaped.append("\\t")
        elif code < 0x20 or code == 0x7F:
            escaped.append("\\u{%x}" % code)
        else:
            escaped.append(character)
    return '"' + "".join(escaped) + '"'


def text_summary(valobj, internal_dict):
    """StaticString, StaticBytes and other {data, count} text descriptors."""
    value = valobj.GetNonSyntheticValue()
    count = _unsigned(value, "count")
    address = _unsigned(value, "data")
    shown = min(count, MAX_TEXT_BYTES)
    raw = _read(valobj.GetProcess(), address, shown) if shown else b""
    if raw is None:
        return "<unreadable %d bytes>" % count
    if valobj.GetTypeName().endswith("Bytes"):
        body = "b" + _quote(raw.decode("latin-1"))
    else:
        body = _quote(raw.decode("utf-8", "replace"))
    return body + ("..." if count > shown else "")


def _niche(sbtype):
    """A niche enum: a union of `tag` (an artificial `<Enum>.Niche { value }`) and the cases."""
    canonical = sbtype.GetCanonicalType()
    if canonical.GetTypeClass() != lldb.eTypeClassUnion or canonical.GetNumberOfFields() < 2:
        return False
    tag = canonical.GetFieldAtIndex(0)
    return tag.GetName() == "tag" and tag.GetType().GetName().endswith(".Niche")


def _niche_parts(value):
    # The niche word names the empty case (the enumeration's one enumerator) when it is 0;
    # otherwise the value is the other case's payload.
    word = value.GetChildMemberWithName("tag").GetChildMemberWithName("value")
    enumerators = word.GetType().GetCanonicalType().GetEnumMembers()
    empty = enumerators.GetTypeEnumMemberAtIndex(0).GetName() if enumerators.GetSize() else None
    if word.GetValueAsUnsigned(1) == 0:
        name = empty
    else:
        names = [value.GetType().GetCanonicalType().GetFieldAtIndex(i).GetName()
                 for i in range(1, value.GetType().GetCanonicalType().GetNumberOfFields())]
        others = [n for n in names if n != empty]
        name = others[0] if others else None
    case = value.GetChildMemberWithName(name) if name else None
    if case is not None and not case.IsValid():
        case = None
    return name, case


def _enum_parts(valobj):
    value = valobj.GetNonSyntheticValue()
    if _niche(value.GetType()):
        return _niche_parts(value)
    tag = value.GetChildMemberWithName("tag")
    name = tag.GetValue() if tag.IsValid() else None
    payload = value.GetChildMemberWithName("payload")
    case = payload.GetChildMemberWithName(name) if name and payload.IsValid() else None
    if case is not None and not case.IsValid():
        case = None
    return name, case


def is_enum(sbtype, internal_dict):
    """Recognizes the C encodings of Yugo enums with payloads (tagged and niche)."""
    if _niche(sbtype):
        return True
    canonical = sbtype.GetCanonicalType()
    if canonical.GetTypeClass() != lldb.eTypeClassStruct:
        return False
    if canonical.GetNumberOfFields() != 2:
        return False
    tag, payload = canonical.GetFieldAtIndex(0), canonical.GetFieldAtIndex(1)
    return (
        tag.GetName() == "tag"
        and payload.GetName() == "payload"
        and tag.GetType().GetCanonicalType().GetTypeClass() == lldb.eTypeClassEnumeration
        and tag.GetType().GetName().endswith(".Case")
    )


def _element_summary(value):
    summary = value.GetSummary()
    if summary:
        return summary
    if value.GetValue() is not None:
        return value.GetValue()
    return value.GetTypeName()


def enum_summary(valobj, internal_dict):
    name, case = _enum_parts(valobj)
    if name is None or name.isdigit():
        return "<invalid tag %s>" % name
    if case is None or case.GetNumChildren() == 0:
        return "." + name
    parts = [_element_summary(case.GetChildAtIndex(i)) for i in range(case.GetNumChildren())]
    return ".%s(%s)" % (name, ", ".join(parts))


class EnumProvider:
    """Shows only the active case's payload elements."""

    def __init__(self, valobj, internal_dict):
        self.valobj = valobj
        self.case = None

    def update(self):
        _, self.case = _enum_parts(self.valobj)
        return False

    def num_children(self):
        return self.case.GetNumChildren() if self.case else 0

    def get_child_index(self, name):
        return int(name.lstrip("[_").rstrip("]")) if name.lstrip("[_").rstrip("]").isdigit() else -1

    def get_child_at_index(self, index):
        if not self.case or index >= self.case.GetNumChildren():
            return None
        child = self.case.GetChildAtIndex(index)
        return child.Clone("[%d]" % index)

    def has_children(self):
        return self.num_children() > 0


class SpanProvider:
    """ReadSpan<T> and WriteSpan<T>: `count` elements at `data`."""

    def __init__(self, valobj, internal_dict):
        self.valobj = valobj
        self.count = 0

    def update(self):
        value = self.valobj.GetNonSyntheticValue()
        self.data = value.GetChildMemberWithName("data")
        self.count = min(_unsigned(value, "count"), MAX_ELEMENTS)
        self.element = self.data.GetType().GetPointeeType()
        return False

    def num_children(self):
        return self.count

    def get_child_index(self, name):
        return int(name.strip("[]")) if name.strip("[]").isdigit() else -1

    def get_child_at_index(self, index):
        if index >= self.count or not self.element.IsValid():
            return None
        size = self.element.GetByteSize()
        return self.data.CreateChildAtOffset("[%d]" % index, index * size, self.element)

    def has_children(self):
        return True


def span_summary(valobj, internal_dict):
    return "count=%d" % _unsigned(valobj.GetNonSyntheticValue(), "count")


def _control(valobj):
    """The control block behind an owner handle (a pointer typedef)."""
    pointer = valobj.GetNonSyntheticValue()
    if pointer.GetValueAsUnsigned(0) == 0:
        return None
    control = pointer.Dereference()
    return control if control.IsValid() else None


def shared_summary(valobj, internal_dict):
    control = _control(valobj)
    if control is None:
        return "null"
    strong, weak = _unsigned(control, "strong"), _unsigned(control, "weak")
    if valobj.GetTypeName().startswith(("Weak<", "sync.Weak<")) and strong == 0:
        return "expired (weak=%d)" % weak
    return "strong=%d weak=%d" % (strong, weak)


class OwnerProvider:
    """Shared/Weak/Unique/Kutu/Mutex handles: counts and the payload value."""

    def __init__(self, valobj, internal_dict):
        self.valobj = valobj
        self.children = []

    def update(self):
        self.children = []
        control = _control(self.valobj)
        if control is None:
            return False
        for name in ("strong", "weak", "borrows"):
            child = control.GetChildMemberWithName(name)
            if child.IsValid():
                self.children.append(child)
        expired = self.valobj.GetTypeName().startswith(("Weak<", "sync.Weak<")) and _unsigned(control, "strong") == 0
        # A Shared or Unique payload is the block's `value` member (it follows the header);
        # Kutu and Mutex controls point at theirs (`data`).
        value = control.GetChildMemberWithName("value")
        data = control.GetChildMemberWithName("data")
        if expired:
            pass
        elif value.IsValid():
            self.children.append(value.Clone("value"))
        elif data.IsValid() and data.GetValueAsUnsigned(0):
            self.children.append(data.Dereference().Clone("value"))
        return False

    def num_children(self):
        return len(self.children)

    def get_child_index(self, name):
        for index, child in enumerate(self.children):
            if child.GetName() == name:
                return index
        return -1

    def get_child_at_index(self, index):
        return self.children[index] if index < len(self.children) else None

    def has_children(self):
        return True


def kutu_summary(valobj, internal_dict):
    control = _control(valobj)
    if control is None:
        return "null"
    borrows = _signed(control, "borrows")
    if borrows < 0:
        return "writing"
    return "readers=%d" % borrows if borrows else "unborrowed"


class StorageProvider:
    """Storage<T> (the backing of Buffer<T>/Array<T>): the live element range."""

    def __init__(self, valobj, internal_dict):
        self.valobj = valobj
        self.count = 0

    def update(self):
        self.count = 0
        control = _control(self.valobj)
        if control is None:
            return False
        control_type = control.GetType().GetCanonicalType()
        tail = next((control_type.GetFieldAtIndex(i)
                     for i in range(control_type.GetNumberOfFields())
                     if control_type.GetFieldAtIndex(i).GetName() == "elements"), None)
        if tail is not None:
            self.element = tail.GetType().GetArrayElementType()
            self.stride = self.element.GetByteSize()
            self.data_address = control.GetLoadAddress() + tail.GetOffsetInBytes()
        else:
            # Version 2 stored its data pointer and stride in the control block.
            data = control.GetChildMemberWithName("data")
            self.element = data.GetType().GetPointeeType()
            self.stride = _unsigned(control, "stride")
            self.data_address = data.GetValueAsUnsigned(0)
        self.begin = _unsigned(control, "begin")
        self.count = min(_unsigned(control, "count"), MAX_ELEMENTS)
        return False

    def num_children(self):
        return self.count

    def get_child_index(self, name):
        return int(name.strip("[]")) if name.strip("[]").isdigit() else -1

    def get_child_at_index(self, index):
        if index >= self.count or not self.element.IsValid():
            return None
        offset = (self.begin + index) * self.stride
        address = self.data_address + offset
        return self.valobj.CreateValueFromAddress("[%d]" % index, address, self.element)

    def has_children(self):
        return True


def storage_summary(valobj, internal_dict):
    control = _control(valobj)
    if control is None:
        return "null"
    return "count=%d capacity=%d" % (_unsigned(control, "count"), _unsigned(control, "capacity"))


def break_on_traps(debugger, command, result, internal_dict):
    """yugo-traps: stop before any Yugo runtime trap reports and exits."""
    target = debugger.GetSelectedTarget()
    if not target or not target.IsValid():
        result.SetError("no target selected")
        return
    for symbol in ("_yugo_rt_trap", "_yugo_rt_trap_string", "_yugo_sys_debug_break"):
        target.BreakpointCreateByName(symbol)
    result.AppendMessage("stopping at Yugo runtime traps and debug breaks")


def __lldb_init_module(debugger, internal_dict):
    module = __name__
    commands = [
        'type summary add --category {c} -F {m}.text_summary "StaticString" "StaticBytes"',
        "type summary add --category {c} -F {m}.enum_summary --recognizer-function {m}.is_enum",
        "type synthetic add --category {c} -l {m}.EnumProvider --recognizer-function {m}.is_enum",
        'type summary add --category {c} -F {m}.span_summary -x "^(Read|Write)Span<.+>$"',
        'type synthetic add --category {c} -l {m}.SpanProvider -x "^(Read|Write)Span<.+>$"',
        'type summary add --category {c} -F {m}.shared_summary -x "^(sync\\.)?(Shared|Weak)<.+>$"',
        'type synthetic add --category {c} -l {m}.OwnerProvider -x "^((sync\\.)?(Shared|Weak)|Unique|Kutu|Mutex)<.+>$"',
        'type summary add --category {c} -F {m}.kutu_summary -x "^Kutu<.+>$"',
        'type summary add --category {c} -F {m}.storage_summary -x "^Storage<.+>$"',
        'type synthetic add --category {c} -l {m}.StorageProvider -x "^Storage<.+>$"',
        "command script add -f {m}.break_on_traps yugo-traps",
        "type category enable {c}",
    ]
    for command in commands:
        debugger.HandleCommand(command.format(c=CATEGORY, m=module))
