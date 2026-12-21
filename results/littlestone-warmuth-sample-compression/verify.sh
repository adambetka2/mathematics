#!/bin/sh
exec "$(dirname "$0")/../../checks/run.sh" sample_compression.proof results/littlestone-warmuth-sample-compression/lean/sample_compression none
