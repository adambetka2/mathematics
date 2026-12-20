#!/bin/sh
exec "$(dirname "$0")/../../checks/run.sh" homotopy_classes.proof results/de-leo-formal-homotopy-classes/lean/homotopy_classes none
