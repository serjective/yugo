# Hash linked code once at compiler build time. The running compiler carries this
# immutable namespace even if its executable is replaced while it is compiling.
set(digests "yugo-codegen-cache-2\nLLVM_SHARED=${LLVM_SHARED}\n")
foreach(input IN LISTS INPUTS)
    file(SHA256 "${input}" digest)
    string(APPEND digests "${digest}\n")
endforeach()
string(SHA256 identity "${digests}")
file(WRITE "${OUTPUT}.tmp" "#define YUGO_CODEGEN_IDENTITY \"${identity}\"\n")
configure_file("${OUTPUT}.tmp" "${OUTPUT}" COPYONLY)
file(REMOVE "${OUTPUT}.tmp")
