#!/bin/bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
build="$root/build/ottoman_saturn"
mkdir -p "$build"

compiler=${YUGOC:-}
if [[ -z "$compiler" ]]; then
    compiler=$(command -v yugoc || true)
    if [[ -z "$compiler" ]]; then
        # Pick the newest native compiler from the checkout's standard or nested builds.
        for path in "$root"/build/{release,debug}/yugoc "$root"/build/*/native/yugoc; do
            if [[ -x "$path" && ( -z "$compiler" || "$path" -nt "$compiler" ) ]]; then
                compiler=$path
            fi
        done
    fi
fi
if [[ -z "$compiler" ]]; then
    echo "Set YUGOC to a Yugo compiler with standalone shader support." >&2
    exit 1
fi

flags=(--target=arm64-macos --gpu-target=metal3.1 --profile=release)
"$compiler" "${flags[@]}" --emit-msl "$here/ottoman_saturn.yugo" -o "$build/ottoman_saturn.metal"
"$compiler" "${flags[@]}" --emit-gpu-header "$here/ottoman_saturn.yugo" -o "$build/ottoman_saturn.h"
xcrun clang++ -std=c++17 -O2 -fobjc-arc -mmacosx-version-min=14.0 -Wall -Wextra \
    -Wno-unused-parameter -I "$build" "$here/viewer.mm" -framework Metal -framework MetalKit \
    -framework QuartzCore -framework AppKit -o "$build/viewer"
exec "$build/viewer" "$build/ottoman_saturn.metal" "$@"
