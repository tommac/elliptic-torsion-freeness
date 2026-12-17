#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
lake env lean Audit.lean
for module in PairAlgebra PairGrade PairOdd PairLift Separation; do
  printf 'Kernel replay of %s\n' "$module"
  lake env leanchecker -v "$module"
done
echo "Build, axiom report and kernel replay completed."
