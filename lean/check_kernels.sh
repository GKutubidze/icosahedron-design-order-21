#!/bin/bash
# Re-check the results with two proof checkers that are independent of Lean's own kernel
# (nanoda, written in Rust, and con-leche in its verified mode; both come with the Lean toolchain).
# About 70 seconds; each may use at most 5 GB. Run `lake build` first.
set -eu
cd "$(dirname "$0")"
T=$(lean --print-prefix)/bin
D=$(mktemp -d); trap 'rm -r "$D"' EXIT
names=(k21_no_icosahedron_decomposition k16_decomposes card_H formula_wf rings_count apexes_count
       subcases_count cls_values symN_eq symOfNat_mem)
lake env "$T/leanexport" K21 -- "${names[@]/#/K21.}" > "$D/export.ndjson"
cat > "$D/nanoda.json" <<J
{"export_file_path": "$D/export.ndjson", "use_stdin": false, "num_threads": 3, "stack_size_bytes": 1073741824,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "print_success_message": true}
J
cap=(systemd-run --user --scope --collect -q -p MemoryMax=5G -p MemorySwapMax=0)
"${cap[@]}" "$T/nanoda_bin" "$D/nanoda.json" > "$D/nanoda.out" 2>&1 & a=$!
"${cap[@]}" "$T/con-leche" --jobs=3 "$D/export.ndjson" > "$D/conleche.out" 2>&1 & b=$!
ok=0
wait $a && echo "nanoda: $(grep -o 'Checked .* no typechecker errors' "$D/nanoda.out")" || { ok=1; cat "$D/nanoda.out"; }
wait $b && echo "con-leche: $(grep -o 'accepted .*' "$D/conleche.out")" || { ok=1; cat "$D/conleche.out"; }
exit $ok
