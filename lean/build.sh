#!/bin/sh
# Serial build with Lean 4.19.0. Set LEAN to the command that starts it if
# the default `lean` on the search path is a different version, for example
# LEAN=/path/to/lean-4.19.0/bin/lean sh build.sh
set -eu
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
# LEAN may contain a wrapper and its arguments, so it is expanded unquoted.
case "$($LEAN --version)" in
  *"version 4.19.0"*) ;;
  *) echo "Lean 4.19.0 is required"; exit 1 ;;
esac
export LEAN_PATH="$PWD/build"
space_check() {
  [ "$(df -k . | awk 'END {print $4}')" -gt 3145728 ] || { echo "Low disk, stopping"; exit 1; }
}
space_check
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by' ./*.lean; then
  echo "Forbidden word found"; exit 1
fi
mkdir -p build
# Each file must import exactly its predecessor. Check this chain before
# replacing internal imports by one import per compilation unit.
part=Std
unit=Std
while read -r name parts; do
  space_check
  echo "$name"
  {
    echo "import $unit"
    for file in $parts; do
      test "$(grep '^import ' "$file.lean")" = "import $part" || {
        echo "Unexpected import in $file" >&2; exit 1
      }
      echo "-- $file.lean"
      sed '1{/^import /d;}' "$file.lean"
      part=$file
    done
  } > "build/$name.lean"
  (
    cd build
    start=$(date +%s)
    $LEAN -j1 -o "$name.olean" "$name.lean"
    [ "${MEASURE:-0}" != 1 ] || echo "  $(($(date +%s) - start)) s"
  ) </dev/null
  unit=$name
done < modules.txt
test "$unit" = Audit
echo "All modules checked."
