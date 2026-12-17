#!/bin/sh
# Run on Linux from a fresh source snapshot with the pinned toolchain.
# Comparator uses bubblewrap. Cached dependencies are optional.
set -eu
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null || { echo "Linux with bubblewrap required" >&2; exit 1; }
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$(lean --print-prefix)" "$config" <<'PY'
from pathlib import Path
import json
import sys

config = json.loads(Path("comparator.json").read_text())
bin_dir = Path(sys.argv[1]) / "bin"
config["external_kernels"] = {
    "con-ron": [str(bin_dir / "con-ron")],
    "nanoda": [str(bin_dir / "nanoda_bin")],
}
Path(sys.argv[2]).write_text(json.dumps(config))
PY
lake comparator --config "$config"
