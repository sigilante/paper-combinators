/-
T2, Lean proofs and evaluations outside the modules: the four trees, last arguments, the 14- and 27-node trees, stages from s.
Run with `lake env lean T2Main.lean` from a built lean-ski at 4f1559d.  Not part of lean-ski.
-/
import Ski.TreeAtlas2
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2
set_option autoImplicit false

/-! The four eleven-node trees, last arguments, the 14- and 27-node trees, stages from s. -/

abbrev n0 : TreeTerm := Δ
abbrev n1 : TreeTerm := Δ ▲ Δ
abbrev n2 : TreeTerm := Δ ▲ n1
abbrev n3 : TreeTerm := Δ ▲ n2
abbrev n4 : TreeTerm := Δ ▲ n3
abbrev n6 : TreeTerm := Δ ▲ (Δ ▲ n4)
def E (x : TreeTerm) : TreeTerm := Δ ▲ n1 ▲ x

-- the four trees, in chain notation
example : omega11_a = Δ ▲ n1 ▲ (Δ ▲ n1 ▲ n0) ▲ n3 := rfl
example : omega11_b = Δ ▲ n1 ▲ n0 ▲ n3 ▲ n2 := rfl
example : omega11_c = Δ ▲ n1 ▲ n2 ▲ n4 := rfl
example : omega11_d = Δ ▲ n1 ▲ n0 ▲ n1 ▲ n4 := rfl
theorem four_distinct : [omega11_a, omega11_b, omega11_c, omega11_d].Nodup := by decide
theorem four_sizes : [omega11_a, omega11_b, omega11_c, omega11_d].map treeSize = [11,11,11,11] := rfl

-- the duplicating step and the chain forms
theorem dup (z : TreeTerm) : TreeStep (Δ ▲ n1 ▲ Δ ▲ z) ((Δ ▲ z) ▲ (Δ ▲ z)) := .stem Δ Δ z
theorem a_step1 : TreeStep omega11_a (Δ ▲ n1 ▲ n0 ▲ n3 ▲ n4) := .stem Δ (Δ ▲ n1 ▲ n0) n3
theorem a_step2 : TreeStep (Δ ▲ n1 ▲ n0 ▲ n3 ▲ n4) (n4 ▲ n4 ▲ n4) := .appL n4 (dup n3)
theorem b_step : TreeStep omega11_b (n4 ▲ n4 ▲ n2) := .appL n2 (dup n3)
theorem c_eq : omega11_c = n2 ▲ n2 ▲ n4 := rfl
theorem d_step : TreeStep omega11_d (n2 ▲ n2 ▲ n4) := .appL n4 (dup n1)
example : treeSize (n4 ▲ n4 ▲ n4) = 15 ∧ treeSize (n4 ▲ n4 ▲ n2) = 13 ∧ treeSize (n2 ▲ n2 ▲ n4) = 11 := ⟨rfl, rfl, rfl⟩

-- counts (list lengths; not theorems of the modules)
#eval (List.range 12).map fun n => (enumTrees n).length
#eval ((List.range 10).map fun n => (enumTrees (n+1)).length).foldl (·+·) 0
#eval ((List.range 11).map fun n => (enumTrees (n+1)).length).foldl (·+·) 0

-- the head cycles: sizes and numbers of arguments
#eval ("heads", treeSize headA, treeSize headB, treeSize headC, spineLen headA, spineLen headB, spineLen headC)
#eval ("init args a b c", initArgsA.length, argsB.length, argsC.length)
#eval ("extra per period a b c", extraA.length, (splitSpine 3 (treedevN 18 headB)).2.length, (splitSpine 3 (treedevN 12 headC)).2.length)
#eval ("pref lengths", prefA.length, prefB.length, prefC.length)
#eval ("last sizes", treeSize lastA, treeSize lastB, treeSize lastC)
example : headA = Δ ▲ n1 ▲ n4 ▲ E (E n4) := by decide
example : headC = Δ ▲ n1 ▲ n2 ▲ (Δ ▲ (Δ ▲ (n1 ▲ (Δ ▲ n1 ▲ n2)))) := by decide
theorem lastA_val : lastA = E (E (E n4)) := by decide
theorem lastB_val : lastB = Δ ▲ E (E n2) := by decide
theorem lastC_val : lastC = Δ ▲ n3 ▲ (Δ ▲ n2 ▲ (Δ ▲ n1 ▲ n6)) := by decide
#eval ("size of dev at entry", treeSize (treedevN 5 omega11_a), treeSize (treedevN 23 omega11_b), treeSize (treedevN 76 omega11_c))
#eval ("spine at entry", spineLen (treedevN 5 omega11_a), spineLen (treedevN 23 omega11_b), spineLen (treedevN 76 omega11_c))

-- remaining pairs
theorem ad : ¬ TreeConv omega11_a omega11_d := fun h => not_treeConv_omega11_ac (h.trans treeConv_omega11_dc)
theorem bd : ¬ TreeConv omega11_b omega11_d := fun h => not_treeConv_omega11_bc (h.trans treeConv_omega11_dc)

-- Jay's omega omega
def om : TreeTerm := Δ ▲ (Δ ▲ I_t) ▲ I_t
example : omega24 = om ▲ om := rfl
example : M_cycle = om := rfl
example : I_t = Δ ▲ n1 ▲ n1 := rfl
#eval ("om sizes", treeSize om, treeSize (om ▲ om), (List.range 4).map fun i => treeSize (treedevN i omega24))
theorem omega24_reduct_ge3 {u : TreeTerm} (h : TreeSteps omega24 u) : spineLen u ≥ 3 :=
  treedev_head_cycle_steps_ge3 (h := omega24) (P := 3) (extra := []) (args := []) (by omega)
    omega24_treedev3 (allSpineGe3_sound (by decide +kernel)) h
theorem omega24_SF_SN : StepSFSN omega24 := snPerpSF_sound 50 omega24 (by decide +kernel)

-- the 14-node tree and Jay's 27-node term of p.68
theorem w14 : treeSize (Δ ▲ Δ ▲ Δ ▲ omega11_a) = 14 ∧ TreeWN (Δ ▲ Δ ▲ Δ ▲ omega11_a) ∧ ¬ TreeSN (Δ ▲ Δ ▲ Δ ▲ omega11_a) :=
  ⟨rfl, ⟨Δ, .single (.leaf Δ omega11_a), .leaf⟩, fun h => omega11_a_not_SN (treeSN_appR h)⟩
theorem jay27 : treeSize (Δ ▲ Δ ▲ Δ ▲ omega24) = 27 ∧ TreeWN (Δ ▲ Δ ▲ Δ ▲ omega24) ∧ ¬ TreeSN (Δ ▲ Δ ▲ Δ ▲ omega24) :=
  ⟨rfl, ⟨Δ, .single (.leaf Δ omega24), .leaf⟩, fun h => omega24_not_SN (treeSN_appR h)⟩

-- counterexample to the short form of the kernel lemma: K om om om -> om om
theorem om_prog : TreeNorm om := isTreeNormB_sound om (by decide)
theorem short_form_fails :
    TreeStep (Δ ▲ Δ ▲ om ▲ om ▲ om) (om ▲ om) ∧ TreeSN om ∧ ¬ TreeSN (Δ ▲ Δ ▲ om ▲ om ▲ om) :=
  ⟨.appL om (.leaf om om),
   Acc.intro om (fun u hu => False.elim ((treeNorm_iff_normal om).mp om_prog u hu)),
   fun h => omega24_not_SN (h.inv (.appL om (.leaf om om)))⟩
#eval ("counterexample size", treeSize (Δ ▲ Δ ▲ om ▲ om ▲ om))

-- generators
example : delta3 = Δ ▲ Δ ▲ Δ := rfl
example : delta2 = Δ ▲ Δ := rfl

-- identity census: the nine trees
#eval ((enumTrees 1).length + (enumTrees 2).length + (enumTrees 3).length + (enumTrees 4).length)
#eval [1,2,3,4].map fun n => (enumTrees n).map fun t =>
  ((evalLo? 10 (t ▲ Δ)).map (fun m => m == Δ), (evalLo? 10 (t ▲ (Δ ▲ Δ))).map (fun m => m == Δ ▲ Δ))
#eval (enumTrees 3).map fun t => (t == Δ ▲ Δ ▲ Δ, t == Δ ▲ (Δ ▲ Δ))

-- kernel-free calculus
example : sf12 = Δ ▲ n4 ▲ n2 ▲ n2 := rfl
example : sfCoreA = Δ ▲ n2 ▲ n2 := rfl
example : sfCoreB = Δ ▲ sfCoreA := rfl
example : sfCoreC = Δ ▲ (n1 ▲ (Δ ▲ sfCoreB)) := rfl
example : s22 = Δ ▲ sfCoreB ▲ Δ ▲ sfCoreC := rfl
example : c13 ▲ s22 = Δ ▲ sfCoreC ▲ s22 := rfl
#eval ("s22 parts", treeSize sfCoreA, treeSize sfCoreB, treeSize sfCoreC, treeSize c13, treeSize s22, treeSize (c13 ▲ s22))
#eval ("s22 run sizes", (List.range 6).map fun k => (loStepSFN k s22).map treeSize)
example : treedevSFN 1 sf12 = n2 ▲ n2 ▲ (n3 ▲ n2) := by decide
example : n3 ▲ n2 = sfCoreA := rfl
example : treedevSFN 2 sf12 = Δ ▲ n1 ▲ sfCoreA ▲ (Δ ▲ sfCoreA) := by decide
example : treedevSFN 3 sf12 = sfCoreA ▲ sfCoreB ▲ (Δ ▲ sfCoreB) := by decide
#eval ("sf12 dev sizes", (List.range 17).map fun i => treeSize (treedevSFN i sf12))
#eval ("sf12 dev root branches", (List.range 17).map fun i => spineLen (treedevSFN i sf12))
#eval ("contains s22", (List.range 17).map fun i => containsTerm s22 (treedevSFN i sf12))
#eval ("head dead", (List.range 17).map fun i => headDeadSF (treedevSFN i sf12))
#eval ("branches of dev16", (splitSpineAux (treedevSFN 16 sf12) []).map treeSize, (splitSpineAux (treedevSFN 16 sf12) []).map (· == s22))
example : (splitSpineAux (treedevSFN 16 sf12) []).head? = some Δ := by decide
def tower : Nat → TreeTerm | 0 => s22 | n+1 => c13 ▲ tower n
theorem tower_step (n : Nat) : StepsSFPlus (tower n) (tower (n+1)) := by
  induction n with
  | zero => exact s22_self_embed_SF
  | succ n ih =>
    have lift : ∀ {t u : TreeTerm}, StepsSFPlus t u → StepsSFPlus (c13 ▲ t) (c13 ▲ u) := by
      intro t u h
      induction h with
      | single h => exact .single (.appR _ h)
      | step h _ ih => exact .step (.appR _ h) ih
    exact lift ih
theorem sf12_not_SN : ¬ TreeSN sf12 := fun h => sf12_not_SF_SN (treeSN_to_stepSFSN h)
theorem s22_not_SN : ¬ TreeSN s22 := fun h => s22_not_SF_SN (treeSN_to_stepSFSN h)
-- the stuck kernel redex
#eval ("NNNN", (loStepSF? (Δ ▲ Δ ▲ Δ ▲ Δ)).isNone, headDeadSF (Δ ▲ Δ ▲ Δ ▲ Δ))
-- fuel that suffices for the four trees (least k with snPerpSF k = true), and for omega omega
#eval [omega11_a, omega11_b, omega11_c, omega11_d, omega24].map fun t => ((List.range 60).find? fun k => snPerpSF k t)

#print axioms four_distinct
#print axioms a_step1
#print axioms a_step2
#print axioms b_step
#print axioms d_step
#print axioms lastA_val
#print axioms lastB_val
#print axioms lastC_val
#print axioms ad
#print axioms bd
#print axioms omega24_reduct_ge3
#print axioms omega24_SF_SN
#print axioms w14
#print axioms jay27
#print axioms short_form_fails
#print axioms tower_step
#print axioms sf12_not_SN
#print axioms s22_not_SN

-- module theorems cited in the paper
#print axioms treeSN_headCtx_leaf
#print axioms treeSN_headCtx_stem
#print axioms treeSN_headCtx_fork
#print axioms snPerp_sound
#print axioms tree_le_10_SN
#print axioms tree_divergence_threshold_11_SN
#print axioms tree_sz11_other_SN
#print axioms tree_sz11_exact_SN_dichotomy
#print axioms tree_sz11_exact_WN_dichotomy
#print axioms omega11_b_not_WN
#print axioms omega11_c_not_WN
#print axioms omega11_d_not_WN
#print axioms omega11_d_step_c
#print axioms omega11_b_cycle_eq
#print axioms omega11_b_cycle_ge3
#print axioms omega11_c_cycle_eq
#print axioms omega11_c_cycle_ge3
#print axioms tree_le_11_wn_iff_sn
#print axioms wn_not_sn_sz14
#print axioms delta3_step_delta
#print axioms delta3_is_basis
#print axioms delta2_not_basis
#print axioms min_nonatom_gen_size_3
#print axioms not_stepSFSN_of_self_embed
#print axioms s22_five_steps_SF
#print axioms s22_self_embed_SF
#print axioms s22_not_SF_SN
#print axioms stepSF_not_SN
#print axioms treePars_preserves_spineLen_le_two
#print axioms treedev_head_cycle_all_ge3
#print axioms treedev_head_cycle_steps_ge3
#print axioms steps_app_of_ge3_norm
#print axioms treedev_head_cycle_not_conv
#print axioms not_treeConv_omega11_ab
#print axioms not_treeConv_omega11_ac
#print axioms not_treeConv_omega11_bc
#print axioms treeConv_omega11_dc
#print axioms tree_sz11_div_exact_three_classes
#print axioms omega24_pure_cycle
#print axioms omega24_not_SN
#print axioms omega24_treedev3
#print axioms omega24_not_WN
#print axioms no_identity_le_4
#print axioms min_identity_size_5
#print axioms treeSN_to_stepSFSN
#print axioms headDeadSF_preserves
#print axioms snPerpSF_sound
#print axioms omega11_a_SF_SN
#print axioms omega11_b_SF_SN
#print axioms omega11_c_SF_SN
#print axioms omega11_d_SF_SN
#print axioms stepSF_le_11_SN
#print axioms sf12_reaches_s22
#print axioms stepsSF_treedevSFN
#print axioms stepSFSN_of_contains
#print axioms sf12_not_SF_SN
#print axioms stepSF_divergence_threshold_12
#print axioms omega11_a_div_needs_leaf
#print axioms mem_enumTrees
#print axioms treeSN_imp_WN
#print axioms stepLF_SN
#print axioms treedev_head_cycle_not_WN
