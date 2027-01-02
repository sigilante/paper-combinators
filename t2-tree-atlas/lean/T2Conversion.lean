/-
T2, Lean proofs and evaluations outside the modules: Remark 9 and reducts of omega omega.
Run with `lake env lean T2Conversion.lean` from a built lean-ski at 840b9ab.  Not part of lean-ski.
-/
import Ski.TreeAtlas2
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2
set_option autoImplicit false
def itLS : Nat → TreeTerm → TreeTerm
  | 0, t => t
  | n+1, t => itLS n (devLS t)
-- fork-free runs of named trees: least n ≤ 80 with devLS fixed
#eval [omega11_a, omega11_b, omega11_c, omega11_d, omega24].map fun t =>
  ((List.range 80).find? fun n => itLS (n+1) t == itLS n t).map fun n => (n, treeSize (itLS n t), spineLen (itLS n t), isTreeNormB (itLS n t))
#eval [omega11_a, omega11_b, omega11_c, omega11_d].map fun t => (List.range 30).map fun n => (spineLen (itLS n t))
#eval (itLS 3 omega24 == omega24)
#eval (containsTerm s22 (treedevSFN 16 sf12), match treedevSFN 16 sf12 with | .app (.app (.app _ x) _) _ => x == s22 | _ => false)
#eval (splitSpine 0 (treedevSFN 16 sf12)).2.map treeSize
#eval (splitSpine 0 (treedevSFN 16 sf12)).2.map (fun x => x == s22)

/-- Lean form of Jay's `omega_omega_doesn't_halt` (Rewriting_theorems.v). -/
theorem omega24_reduct_ge3 {u : TreeTerm} (h : TreeSteps omega24 u) : spineLen u ≥ 3 :=
  treedev_head_cycle_steps_ge3 (h := omega24) (P := 3) (extra := []) (args := []) (by omega)
    omega24_treedev3 (allSpineGe3_sound (by decide +kernel)) h

/-- general steps inversion without normality of the argument -/
theorem steps_app_ge3 {f a u : TreeTerm} (hge3 : ∀ f', TreeSteps f f' → spineLen f' ≥ 3)
    (hu : TreeSteps (f ▲ a) u) : ∃ f' a', TreeSteps f f' ∧ TreeSteps a a' ∧ u = f' ▲ a' := by
  generalize heq : f ▲ a = s at hu
  induction hu generalizing f a with
  | refl => subst heq; exact ⟨f, a, .refl f, .refl a, rfl⟩
  | step h1 _ ih =>
    subst heq
    have hf3 : spineLen f ≥ 3 := hge3 f (.refl f)
    cases h1 with
    | leaf _ _ => simp [spineLen] at hf3
    | stem _ _ _ => simp [spineLen] at hf3
    | fork _ _ _ _ => simp [spineLen] at hf3
    | appR _ ha' =>
      obtain ⟨f', a', h1, h2, h3⟩ := ih hge3 rfl
      exact ⟨f', a', h1, .step ha' h2, h3⟩
    | appL _ hf' =>
      obtain ⟨f'', a', h1, h2, h3⟩ := ih (fun f'' hf'' => hge3 f'' (.step hf' hf'')) rfl
      exact ⟨f'', a', .step hf' h1, h2, h3⟩

theorem conv_app_iff {f₁ f₂ a₁ a₂ : TreeTerm}
    (h1 : ∀ f', TreeSteps f₁ f' → spineLen f' ≥ 3) (h2 : ∀ f', TreeSteps f₂ f' → spineLen f' ≥ 3) :
    TreeConv (f₁ ▲ a₁) (f₂ ▲ a₂) ↔ TreeConv f₁ f₂ ∧ TreeConv a₁ a₂ := by
  constructor
  · intro h
    obtain ⟨w, hw1, hw2⟩ := treeConv_iff_join.mp h
    obtain ⟨f', a', r1, r2, e1⟩ := steps_app_ge3 h1 hw1
    obtain ⟨f'', a'', r3, r4, e2⟩ := steps_app_ge3 h2 hw2
    rw [e1] at e2; injection e2 with e3 e4; subst e3; subst e4
    exact ⟨treeConv_iff_join.mpr ⟨_, r1, r3⟩, treeConv_iff_join.mpr ⟨_, r2, r4⟩⟩
  · rintro ⟨h, h'⟩; exact TreeConv.app h h'

/-- instance on Jay's own tree -/
theorem ww_args {a b : TreeTerm} : TreeConv (omega24 ▲ a) (omega24 ▲ b) ↔ TreeConv a b :=
  (conv_app_iff (fun _ h => omega24_reduct_ge3 h) (fun _ h => omega24_reduct_ge3 h)).trans
    ⟨fun h => h.2, fun h => ⟨.refl _, h⟩⟩

theorem ad : ¬ TreeConv omega11_a omega11_d := fun h => not_treeConv_omega11_ac (h.trans treeConv_omega11_dc)
theorem bd : ¬ TreeConv omega11_b omega11_d := fun h => not_treeConv_omega11_bc (h.trans treeConv_omega11_dc)

/-- any tree that returns to itself is not SN, so has ≥ 11 nodes -/
theorem cycle_ge_11 {t : TreeTerm} (h : TreeStepsPlus t t) : 11 ≤ treeSize t := by
  refine Nat.lt_of_not_le fun hle => ?_
  have hplus := treeSN_to_accPlus (tree_le_10_SN (t := t) (by omega))
  have haux : ∀ t, Acc (fun u t => TreeStepsPlus t u) t → ¬ TreeStepsPlus t t := by
    intro t ht
    induction ht with
    | intro t _ ih => intro hcyc; exact ih t hcyc hcyc
  exact haux t hplus h

theorem omega24_SF_SN : StepSFSN omega24 := snPerpSF_sound 50 omega24 (by decide +kernel)
theorem sf12_not_SN : ¬ TreeSN sf12 := fun h => sf12_not_SF_SN (treeSN_to_stepSFSN h)

/-- no tree of ≤4 nodes even fixes the two programs D and DD -/
theorem two_args (t : TreeTerm) (hs : treeSize t ≤ 4) :
    ¬ (TreeConv (t ▲ Δ) Δ ∧ TreeConv (t ▲ (Δ ▲ Δ)) (Δ ▲ Δ)) := by
  rintro ⟨h1, h2⟩
  have key : ∀ t, failsIdB t = true → TreeConv (t ▲ Δ) Δ → TreeConv (t ▲ (Δ ▲ Δ)) (Δ ▲ Δ) → False := by
    intro t h h1 h2
    unfold failsIdB at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · cases he : evalLo? 10 (t ▲ Δ) with
      | none => rw [he] at h; cases h
      | some m =>
        rw [he] at h; obtain ⟨hs, hm⟩ := evalLo?_sound 10 he
        have : m = Δ := treeConv_normal_eq hm .leaf (.trans (.symm (treeConv_of_steps hs)) h1)
        subst this; simp at h
    · cases he : evalLo? 10 (t ▲ (Δ ▲ Δ)) with
      | none => rw [he] at h; cases h
      | some m =>
        rw [he] at h; obtain ⟨hs, hm⟩ := evalLo?_sound 10 he
        have : m = Δ ▲ Δ := treeConv_normal_eq hm (.stem .leaf) (.trans (.symm (treeConv_of_steps hs)) h2)
        subst this; simp at h
  have hpos := treeSize_pos t
  have hc : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 := by omega
  rcases hc with h | h | h | h
  · exact key t (List.all_eq_true.mp sz1_failsId t (mem_enumTrees 1 t h)) h1 h2
  · exact key t (List.all_eq_true.mp sz2_failsId t (mem_enumTrees 2 t h)) h1 h2
  · exact key t (List.all_eq_true.mp sz3_failsId t (mem_enumTrees 3 t h)) h1 h2
  · exact key t (List.all_eq_true.mp sz4_failsId t (mem_enumTrees 4 t h)) h1 h2

#print axioms omega24_reduct_ge3
#print axioms conv_app_iff
#print axioms ww_args
#print axioms ad
#print axioms bd
#print axioms cycle_ge_11
#print axioms omega24_SF_SN
#print axioms sf12_not_SN
#print axioms two_args
#print axioms treedev_head_cycle_not_conv
#print axioms treedev_head_cycle_steps_ge3
#print axioms tree_sz11_div_exact_three_classes
#print axioms omega24_pure_cycle
#print axioms omega24_treedev3
#print axioms omega24_not_SN
#print axioms omega24_not_WN
#print axioms no_identity_le_4
#print axioms min_identity_size_5
#print axioms treeSN_to_stepSFSN
#print axioms snPerpSF_sound
#print axioms stepSF_le_11_SN
#print axioms sf12_not_SF_SN
#print axioms stepSF_divergence_threshold_12
#print axioms omega11_a_div_needs_leaf
#print axioms treeAtlas2_summary
