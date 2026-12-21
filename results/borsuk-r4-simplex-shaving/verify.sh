#!/bin/sh
exec "$(dirname "$0")/../../checks/run.sh" borsuk_r4.proof results/borsuk-r4-simplex-shaving/lean/borsuk_r4 none
