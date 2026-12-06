set -eu
cd "${1:?pass the Formal Conjectures checkout path}"
src=${2:?pass the absolute path to this repository}
build=$(mktemp -d)
cleanup() {
  local obj
  for obj in "$build"/*.olean(N); do unlink "$obj"; done
  rmdir "$build"
}
trap cleanup EXIT
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean --version
for mod in Cubic1044Core Higher1044 QuarticModel1044 ModelPetal1044 QuarticPetalEstimate1044 ConnectedDegree1044 QuarticRepeated1044 QuarticTriple1044 QuarticCrossCover1044 QuarticFixed1044; do
  lean --root="$src" -o "$build/$mod.olean" "$src/$mod.lean"
done
