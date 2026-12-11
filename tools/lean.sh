#!/bin/sh
set -e
cd "$(dirname "$0")/.."
R="${ATAZAN_REMOTE:-atazan}"
rsync -az --delete --exclude .lake --exclude .git --exclude data/raw --exclude site --exclude build.log ./ "loon:$R/"
ssh loon "cd $R && export PATH=\$HOME/.elan/bin:\$PATH && ${*:-lake build}"
