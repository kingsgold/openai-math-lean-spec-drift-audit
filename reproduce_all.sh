#!/bin/sh
set -eu
DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$DIR"
PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 python3 verify_all.py
