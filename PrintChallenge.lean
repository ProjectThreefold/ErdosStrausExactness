module

public import Challenge

/-! Prints the five advertised statements with `pp.all`, to compare the Challenge and Solution
elaborations (a check branch only; not part of the Palomar submission). -/

set_option pp.all true

#check @ErdosStrausExactness.exact_shifts_type_ii
#check @ErdosStrausExactness.exact_shifts_type_i
#check @ErdosStrausExactness.exact_pairs_type_ii
#check @ErdosStrausExactness.exact_pairs_type_i
#check @ErdosStrausExactness.complete_moduli
