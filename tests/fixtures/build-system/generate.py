import pathlib
import sys
pathlib.Path(sys.argv[1]).write_text("#define IZMIR_GENERATED 67\n")
