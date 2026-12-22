#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
modules=$(awk '/^import / { print "+"$2 }' lean/Integration.lean)
test -n "$modules"
lake build $modules
lake env lean -DwarningAsError=true lean/Integration.lean
