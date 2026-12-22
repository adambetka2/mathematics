#!/bin/sh
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
exec "$(dirname "$0")/../../../scripts/run.sh" HaldaneFull conjectures/partial/haldane-full-conjecture/lean/HaldaneFull none
