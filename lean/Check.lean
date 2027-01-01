import K21

/-!
Run with `lake env lean Check.lean`: the exact statements of the main results, and the axioms they
rest on.
-/

open K21

#check @k21_no_icosahedron_decomposition
#print axioms k21_no_icosahedron_decomposition
#print axioms k16_decomposes
#print axioms card_H
#print axioms tableB0
#print axioms tableB1
#check @rings_count
#check @apexes_count
#check @subcases_count
#print axioms rings_count
#print axioms apexes_count
#print axioms subcases_count
#print axioms reduction
#print axioms sat_formula
#check @formula_wf
#print axioms formula_wf
#check @card_H
#check @k16_decomposes
