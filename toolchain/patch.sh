#!/bin/bash
# Writes rattle.patch, which has all that our fork of Rattle changes, from its branch `clingo`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/base.sh"
[ -z "$(git -C "$fork" status --porcelain)" ] || { echo "commit the changes in $fork first" >&2; exit 1; }
git -C "$fork" diff --binary "$base" clingo > "$here/rattle.patch"
