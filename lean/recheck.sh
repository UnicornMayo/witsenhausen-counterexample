#!/bin/sh
# Run the primary proofs by default. --full includes every independent check.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tools=${APPENDIX_TOOLS:-"$HOME/Documents/Codex/2026-12-02/wo/work"}
export LEAN_PACKAGES=${LEAN_PACKAGES:-"$tools/ot-selector-audit/.lake/packages"}
export PATH=${LEAN_BIN:-"$tools/lean-4.34.0-rc1-darwin_aarch64/bin"}:"$PATH"
mode=core
if [ "${1-}" = "--full" ]; then mode=full; shift; fi
if [ "$#" -gt 1 ]; then echo "usage: sh recheck.sh [--full] [empty-directory]" >&2; exit 2; fi
dest=${1:-"$(mktemp -d)"}
mkdir -p "$dest"
dest=$(CDPATH= cd -- "$dest" && pwd)
if [ -n "$(ls -A "$dest")" ]; then echo "Please choose an empty directory for the clean build" >&2; exit 2; fi
if [ -n "${BASELINE_BUILD-}" ]; then
  export BASELINE_BUILD=$(CDPATH= cd -- "$BASELINE_BUILD" && pwd)
fi
cd "$root"
printf 'Verification for %s in %s\n' "$mode" "$dest"
shasum -a 256 -c SHA256SUMS >"$dest/Manifest.log"
python3 -B build.py "$dest" --jobs "${JOBS:-4}"
for stage in kernel audit interfaces; do
  python3 -B verify.py "$dest" "$stage"
done
python3 -B compare.py "$dest"
if [ "$mode" = full ]; then
  python3 -B optional.py "$dest"
  python3 -B compare.py "$dest" --full
  python3 -B consumers.py "$dest" --full
else
  python3 -B consumers.py "$dest"
fi
printf 'PASS %s clean build, kernel replay and comparisons\n' "$mode"
