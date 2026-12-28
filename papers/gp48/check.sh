#!/bin/sh
# Run in a new build directory. With no argument, use a temporary directory.
set -eu
exec python3 "$(dirname "$0")/native.py" "$@"
