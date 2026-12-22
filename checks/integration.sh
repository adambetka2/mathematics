#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
modules=$(awk '/^import / { print "+"$2 }' checks/Integration.lean)
test -n "$modules"
lake build $modules
lake env lean -DwarningAsError=true checks/Integration.lean
