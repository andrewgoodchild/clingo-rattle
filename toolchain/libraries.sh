#!/bin/bash
# Builds a second compiler, in ./libraries, that optimizes libraries too: the usual one leaves `-O3` out for these. It is
# the usual one with libraries.patch, and only `rattle.py capi` uses it. Run bootstrap.sh first.
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-4}
[ -x rattle/build/rattle ] || { echo "run toolchain/bootstrap.sh first" >&2; exit 1; }
rm -rf libraries
mkdir -p libraries/build
cp -cR rattle/rattle rattle/antt libraries/
cp -cR rattle/build/stage4 libraries/build/stage5
for it in logic-cache macos-facade-dylib cargo-macos-facade libantt_facade.dylib rattle; do
  cp -cR "rattle/build/$it" libraries/build/
done
cd libraries
patch -p1 < ../libraries.patch
# All but the last crate stays as it was compiled for the usual one.
rm -f build/stage5/rattle build/stage5/rattle.{interface,mir,rtc}
cd rattle
python3 -B bootstrap/macos/build_rattle.py build-rattle ../build/rattle ../build/stage5 -j "$jobs" --skip-existing --dylib ../build/libantt_facade.dylib
