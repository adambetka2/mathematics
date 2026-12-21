#!/bin/sh
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
exec "$(dirname "$0")/../../../checks/run.sh" haldane_full results/partial/haldane-full-conjecture/lean/haldane_full none
