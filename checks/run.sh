#!/bin/sh
# Compatibility with earlier versions. All calculations are in Supplement.py.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec "${PYTHON:-python3}" -B "$here/Supplement.py" "$@"
