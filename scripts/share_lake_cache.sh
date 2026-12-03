#!/usr/bin/env bash
set -euo pipefail

MAIN_REPO="/home/jhanschoo/src/aixi-disjunctive-lean"
TARGET="${1:-$(pwd)}"

if [ ! -d "$TARGET" ]; then
  echo "ERROR: target directory does not exist: $TARGET" >&2
  exit 1
fi

TARGET_REAL="$(cd "$TARGET" && pwd)"
MAIN_REAL="$(cd "$MAIN_REPO" && pwd)"

if [ "$TARGET_REAL" = "$MAIN_REAL" ]; then
  echo "Target is already the main repo; cache is already local."
  exit 0
fi

mkdir -p "$TARGET_REAL/.lake"

if [ ! -e "$TARGET_REAL/.lake/packages" ]; then
  ln -s "$MAIN_REAL/.lake/packages" "$TARGET_REAL/.lake/packages"
  echo "Linked .lake/packages -> $MAIN_REAL/.lake/packages"
fi

if [ ! -e "$TARGET_REAL/.lake/build" ] && [ -d "$MAIN_REAL/.lake/build" ]; then
  cp -al "$MAIN_REAL/.lake/build" "$TARGET_REAL/.lake/build"
  echo "Hardlinked .lake/build from $MAIN_REAL/.lake/build"
fi

echo "Cache ready in $TARGET_REAL"
