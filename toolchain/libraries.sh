#!/bin/bash
# Builds a second compiler, in ./libraries, which is the usual one with libraries.patch. It optimizes libraries too, where
# the usual one leaves `-O3` out, makes faster code, and does the last steps on several cores. On a Mac, its programs also free the stacks of threads that have
# ended. `rattle.py build` and `rattle.py capi` use it if it is there. Proofs are always checked with the usual one. Run
# bootstrap.sh first.
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-4}
[ -x rattle/build/rattle ] || { echo "run toolchain/bootstrap.sh first" >&2; exit 1; }
copy_tree() {
  cp -cR "$@" 2>/dev/null || cp -R "$@"
}
rm -rf libraries
mkdir -p libraries/build
copy_tree rattle/rattle rattle/antt libraries/
copy_tree rattle/build/stage4 libraries/build/stage5
for it in logic-cache macos-facade-dylib cargo-macos-facade libantt_facade.dylib rattle; do
  copy_tree "rattle/build/$it" libraries/build/
done
cd libraries
patch -p1 --batch --forward --fuzz=0 < ../libraries.patch
# Drop cached artifacts for all crates modified by libraries.patch (and the final binary).
rm -f build/stage5/rattle build/stage5/{rattle,cli,arm64_macos}.{interface,mir,rtc}
cd rattle
python3 -B bootstrap/macos/build_rattle.py build-rattle ../build/rattle ../build/stage5 -j "$jobs" --skip-existing --dylib ../build/libantt_facade.dylib
