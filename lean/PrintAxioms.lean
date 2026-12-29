-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases

/-!
Type checks and axiom printouts for all compared paper theorems and concrete non-vacuous witnesses.
Each depends only on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.
-/

#check @CubicBluePhases.Paper.theorem1_a_helicity_parseval
#print axioms CubicBluePhases.Paper.theorem1_a_helicity_parseval
#check @CubicBluePhases.Paper.theorem1_a_m2_dominance
#print axioms CubicBluePhases.Paper.theorem1_a_m2_dominance
#check @CubicBluePhases.Paper.theorem1_a_boundary_and_crossing
#print axioms CubicBluePhases.Paper.theorem1_a_boundary_and_crossing
#check @CubicBluePhases.Paper.theorem1_b_global_lower_bound_and_isotropic
#print axioms CubicBluePhases.Paper.theorem1_b_global_lower_bound_and_isotropic
#check @CubicBluePhases.Paper.theorem2_a_cubic_trace_and_1D_bound
#print axioms CubicBluePhases.Paper.theorem2_a_cubic_trace_and_1D_bound
#check @CubicBluePhases.Paper.theorem2_b_cubic_blue_phases
#print axioms CubicBluePhases.Paper.theorem2_b_cubic_blue_phases
#check @CubicBluePhases.Witness.witness_BP_beats_helix1D
#print axioms CubicBluePhases.Witness.witness_BP_beats_helix1D
#check @CubicBluePhases.Witness.witness_isotropic_minimality
#print axioms CubicBluePhases.Witness.witness_isotropic_minimality
