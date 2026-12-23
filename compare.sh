set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export GIT_OPTIONAL_LOCKS=0
mkdir -p .work
case ${1-} in
  '')
    modules=(Challenge Solution)
    mapfile -t names < <(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"], sep="\n")')
    solution=Solution
    ;;
  --audit)
    modules=(Solution)
    mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
    solution=Audit
    ;;
  *) exit 2 ;;
esac
test "${#names[@]}" -gt 0
targets=(Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for module in "${modules[@]}"; do
  lake build "$module"
  dest=$module
  if [[ $module == Solution ]]; then dest=$solution; fi
  lake env leanexport "$module" -- "${targets[@]}" > ".work/$dest.ndjson"
done
lake env leanchecker --silent --from-export ".work/$solution.ndjson"
echo 'Lean kernel accepted the solution export.'
lake env con-ron ".work/$solution.ndjson"
if [[ $solution == Audit ]]; then exit 0; fi
lake comparator --challenge-from-export .work/Challenge.ndjson --solution-from-export .work/Solution.ndjson
