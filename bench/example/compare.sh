#!/usr/bin/env bash
# Count-based comparison; PARI intervals are not checked. See compare.py --help.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
exec python3 "$HERE/compare.py" "$@"
