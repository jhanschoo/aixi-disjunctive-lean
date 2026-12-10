#!/usr/bin/env bash
set -euo pipefail

TARGET="${1:-$(pwd)}"

if [ ! -d "$TARGET" ]; then
  echo "ERROR: target directory does not exist: $TARGET" >&2
  exit 1
fi

TARGET_REAL="$(cd "$TARGET" && pwd)"

if [ -n "${AIXI_MAIN_REPO:-}" ]; then
  MAIN_REAL="$(cd "$AIXI_MAIN_REPO" && pwd)"
elif git -C "$TARGET_REAL" rev-parse --git-common-dir >/dev/null 2>&1; then
  COMMON_GIT_DIR="$(cd "$TARGET_REAL" && cd "$(git rev-parse --git-common-dir)" && pwd)"
  MAIN_REAL="$(dirname "$COMMON_GIT_DIR")"
else
  SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
  MAIN_REAL="$(cd "$SCRIPT_DIR/.." && pwd)"
fi

if [ "$TARGET_REAL" = "$MAIN_REAL" ]; then
  echo "Target is already the main repo ($MAIN_REAL); cache is already local."
  exit 0
fi

mkdir -p "$TARGET_REAL/.lake"

if [ ! -e "$TARGET_REAL/.lake/packages" ] && [ -d "$MAIN_REAL/.lake/packages" ]; then
  ln -s "$MAIN_REAL/.lake/packages" "$TARGET_REAL/.lake/packages"
  echo "Linked .lake/packages -> $MAIN_REAL/.lake/packages"
fi

if [ ! -e "$TARGET_REAL/.lake/build" ] && [ -d "$MAIN_REAL/.lake/build" ]; then
  cp -al "$MAIN_REAL/.lake/build" "$TARGET_REAL/.lake/build"
  echo "Hardlinked .lake/build from $MAIN_REAL/.lake/build"
fi

echo "Cache ready in $TARGET_REAL"
