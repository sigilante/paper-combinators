/-
T2, Lean proofs and evaluations outside the modules: Section 7.3; omega omega without the fork rule.
Run with `lake env lean T2ForkFree.lean` from a built lean-ski at c3bae4c.  Not part of lean-ski.
-/
import Ski.SFTreeThresholds
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFTreeThresholds
set_option autoImplicit false
abbrev n1 : TreeTerm := Δ ▲ Δ
abbrev n2 : TreeTerm := Δ ▲ n1
abbrev n3 : TreeTerm := Δ ▲ n2
abbrev n4 : TreeTerm := Δ ▲ n3
abbrev n5 : TreeTerm := Δ ▲ n4
example : ls12_c = Δ ▲ n1 ▲ (Δ ▲ n1 ▲ Δ) ▲ n4 := rfl
example : sf12 = n5 ▲ n2 ▲ n2 := rfl
theorem ls_step1 : StepLS ls12_c (Δ ▲ n1 ▲ Δ ▲ n4 ▲ n5) := .stem Δ (Δ ▲ n1 ▲ Δ) n4
theorem ls_step2 : StepLS (Δ ▲ n1 ▲ Δ ▲ n4 ▲ n5) (n5 ▲ n5 ▲ n5) := .appL n5 (.stem Δ Δ n4)
example : H_ls = Δ ▲ n2 ▲ n5 := rfl
example (x : TreeTerm) : F_ls x = Δ ▲ n2 ▲ (n1 ▲ x) := rfl
example : base_ls = n1 ▲ (Δ ▲ n2 ▲ H_ls) := rfl
#eval ("sizes H base F(base) H(F base)", treeSize H_ls, treeSize base_ls, treeSize (F_ls base_ls), treeSize (H_ls ▲ F_lsIter 1 base_ls), treeSize (n5 ▲ n5 ▲ n5))
#eval ("devLS sizes", (List.range 13).map fun i => treeSize (devLSN i ls12_c))
#eval ("devLS spine", (List.range 13).map fun i => spineLen (devLSN i ls12_c))
#eval ("contains", (List.range 13).map fun i => containsTerm (H_ls ▲ F_lsIter 1 base_ls) (devLSN i ls12_c))
#eval ("branches dev12", (splitSpineAux (devLSN 12 ls12_c) []).map treeSize, (splitSpineAux (devLSN 12 ls12_c) []).map (containsTerm (H_ls ▲ F_lsIter 1 base_ls)), (splitSpineAux (devLSN 12 ls12_c) []).map (· == H_ls ▲ F_lsIter 1 base_ls))
#eval ("fuel LS", [omega11_a, omega11_b, omega11_c, omega11_d].map fun t => (List.range 16).find? fun k => snFuelLS k t)
theorem ls12_not_SN : ¬ TreeSN ls12_c := fun h => ls12_c_not_LS_SN (treeSN_to_stepLSSN h)
#print axioms ls_step1
#print axioms ls_step2
#print axioms ls12_not_SN
#print axioms treeSN_to_stepLSSN
#print axioms snFuelLS_sound
#print axioms omega11_a_LS_SN
#print axioms omega11_b_LS_SN
#print axioms omega11_c_LS_SN
#print axioms omega11_d_LS_SN
#print axioms all_sz11_div_strict_triple_cooperation
#print axioms stepLS_le_11_SN
#print axioms F_lsIter_peel
#print axioms H_ls_F_step
#print axioms base_ls_step
#print axioms H_ls_F_iter_step_plus
#print axioms H_ls_F_not_LS_SN
#print axioms ls12_c_reaches_tower
#print axioms stepsLS_devLSN
#print axioms stepLSSN_of_contains
#print axioms ls12_c_not_LS_SN
#print axioms stepLS_divergence_threshold_12
#print axioms tree_three_rule_phase_table
