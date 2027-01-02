/-
T2, Lean proofs outside the modules: Section 8, the fourth row of the least-sizes remark with the law on programs only; Section 4.2, the 19-node tree A X that returns to itself (its five steps and their rules, that each of the five trees has one step only, and strong normalization without the kernel rule and without the fork rule).
Run with `lake env lean T2SelfApply.lean` from a built lean-ski at c3bae4c.  Not part of lean-ski.
-/
import Ski.TreeMinSizes2
import Ski.SFTreeThresholds
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 TreeMinSizes TreeMinSizes2
set_option autoImplicit false

namespace T2SelfApply

/-! ## The trees -/

/-- the module's 12-node tree is Jay's ω = d{I} I, the `M_cycle` of `Ski/TreeAtlas2.lean` -/
example : M_12 = M_cycle := rfl
example : M_12 = Δ ▲ (Δ ▲ I_t) ▲ I_t := rfl
/-- the head of the 19-node tree is the tree A of Section 7.2, and its argument is X = Δ (K (K A)) -/
example : omega19Head = sfCoreA := rfl
example : omega19Arg = Δ ▲ (K_t ▲ (K_t ▲ sfCoreA)) := rfl
example : omega19 = sfCoreA ▲ (Δ ▲ (K_t ▲ (K_t ▲ sfCoreA))) := rfl

/-! ## A X returns to itself in five steps: stem, stem, fork, fork, kernel -/

def c1 : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ omega19Arg ▲ (K_t ▲ omega19Arg)
def c2 : TreeTerm := omega19Arg ▲ (K_t ▲ omega19Arg) ▲ (Δ ▲ (K_t ▲ omega19Arg))
def c3 : TreeTerm := Δ ▲ (K_t ▲ omega19Arg) ▲ Δ ▲ (K_t ▲ sfCoreA)
def c4 : TreeTerm := K_t ▲ sfCoreA ▲ Δ ▲ omega19Arg

theorem step1 : TreeStep omega19 c1 := .stem (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)) omega19Arg
theorem step2 : TreeStep c1 c2 := .stem Δ omega19Arg ((Δ ▲ Δ) ▲ omega19Arg)
theorem step3 : TreeStep c2 c3 :=
  .fork Δ (Δ ▲ Δ ▲ omega19Head) ((Δ ▲ Δ) ▲ omega19Arg) (Δ ▲ ((Δ ▲ Δ) ▲ omega19Arg))
theorem step4 : TreeStep c3 c4 := .fork Δ omega19Arg Δ (Δ ▲ Δ ▲ omega19Head)
theorem step5 : TreeStep c4 omega19 := .appL omega19Arg (.leaf omega19Head Δ)

theorem sizes : [omega19, c1, c2, c3, c4].map treeSize = [19, 29, 41, 25, 22] := rfl
example : omega19Orbit = [omega19, c1, c2, c3, c4] := rfl

/-! each of the five trees has exactly one step -/
theorem uniq0 {u : TreeTerm} (h : TreeStep omega19 u) : u = c1 := by
  unfold omega19 omega19Head omega19Arg omega19Head at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem uniq1 {u : TreeTerm} (h : TreeStep c1 u) : u = c2 := by
  unfold c1 omega19Arg omega19Head K_t at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem uniq2 {u : TreeTerm} (h : TreeStep c2 u) : u = c3 := by
  unfold c2 omega19Arg omega19Head K_t at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem uniq3 {u : TreeTerm} (h : TreeStep c3 u) : u = c4 := by
  unfold c3 omega19Arg omega19Head K_t sfCoreA at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem uniq4 {u : TreeTerm} (h : TreeStep c4 u) : u = omega19 := by
  unfold c4 omega19Arg omega19Head K_t sfCoreA at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))

/-- every reduct of A X is one of the five trees -/
theorem reducts {u : TreeTerm} (h : TreeSteps omega19 u) :
    u = omega19 ∨ u = c1 ∨ u = c2 ∨ u = c3 ∨ u = c4 := by
  have key : ∀ {t u : TreeTerm}, TreeSteps t u →
      (t = omega19 ∨ t = c1 ∨ t = c2 ∨ t = c3 ∨ t = c4) →
      (u = omega19 ∨ u = c1 ∨ u = c2 ∨ u = c3 ∨ u = c4) := by
    intro t u h
    induction h with
    | refl => exact id
    | step s _ ih =>
      intro ht
      apply ih
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inl (uniq0 s))
      · exact .inr (.inr (.inl (uniq1 s)))
      · exact .inr (.inr (.inr (.inl (uniq2 s))))
      · exact .inr (.inr (.inr (.inr (uniq3 s))))
      · exact .inl (uniq4 s)
  exact key h (.inl rfl)

/-! ## A X is strongly normalizing without the kernel rule and without the fork rule -/
theorem sfTree {t u : TreeTerm} (h : StepSF t u) : TreeStep t u := by
  induction h with
  | stem x y z => exact .stem x y z
  | fork w x y z => exact .fork w x y z
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih
theorem lsTree {t u : TreeTerm} (h : StepLS t u) : TreeStep t u := by
  induction h with
  | leaf y z => exact .leaf y z
  | stem x y z => exact .stem x y z
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih
theorem c4_dead {u : TreeTerm} (h : StepSF c4 u) : False := by
  unfold c4 omega19Arg omega19Head K_t sfCoreA at h
  repeat' (first | cases h | (rename_i h; cases h))
theorem c2_dead {u : TreeTerm} (h : StepLS c2 u) : False := by
  unfold c2 omega19Arg omega19Head K_t at h
  repeat' (first | cases h | (rename_i h; cases h))
theorem AX_SF_SN : StepSFSN omega19 :=
  .intro _ fun _ h => by
    cases uniq0 (sfTree h)
    exact .intro _ fun _ h => by
      cases uniq1 (sfTree h)
      exact .intro _ fun _ h => by
        cases uniq2 (sfTree h)
        exact .intro _ fun _ h => by
          cases uniq3 (sfTree h)
          exact .intro _ fun _ h => (c4_dead h).elim
theorem AX_LS_SN : SFTreeThresholds.StepLSSN omega19 :=
  .intro _ fun _ h => by
    cases uniq0 (lsTree h)
    exact .intro _ fun _ h => by
      cases uniq1 (lsTree h)
      exact .intro _ fun _ h => (c2_dead h).elim

/-! the self-application law on programs only -/
def SelfP (t : TreeTerm) : Prop := ∀ x, TreeNorm x → TreeConv (t ▲ x) (x ▲ x)
theorem selfP3 {fuel : Nat} {t : TreeTerm} (h : failsM3B fuel t = true) : ¬ SelfP t := by
  intro hM
  unfold failsM3B at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · cases he : evalLo? fuel (t ▲ Δ) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h; exact h) (hM _ .leaf)
  · cases he : evalLo? fuel (t ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.fork .leaf (.stem .leaf)) (by simp at h; exact h) (hM _ (.stem .leaf))
  · cases he : evalLo? fuel (t ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.fork (.stem .leaf) (.stem (.stem .leaf))) (by simp at h; exact h) (hM _ (.stem (.stem .leaf)))
theorem selfP9 {t : TreeTerm} (h : failsMB t = true) : ¬ SelfP t := by
  intro hM
  unfold failsMB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · cases he : evalLo? 20 (t ▲ Δ) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h; exact h) (hM _ .leaf)
  · cases he : evalLo? 20 (t ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.fork .leaf (.stem .leaf)) (by simp at h; exact h) (hM _ (.stem .leaf))
theorem selfP4 {fuel : Nat} {t : TreeTerm} (h : failsMOrFour fuel t = true) : ¬ SelfP t := by
  intro hM
  unfold failsMOrFour at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | hfail
  · exact omega11_a_app_not_WN Δ ⟨_, treeConv_to_normal (.stem .leaf) (hM Δ .leaf), .stem .leaf⟩
  · exact omega11_b_app_not_WN Δ ⟨_, treeConv_to_normal (.stem .leaf) (hM Δ .leaf), .stem .leaf⟩
  · exact omega11_c_app_not_WN Δ ⟨_, treeConv_to_normal (.stem .leaf) (hM Δ .leaf), .stem .leaf⟩
  · exact omega11_d_app_not_WN Δ ⟨_, treeConv_to_normal (.stem .leaf) (hM Δ .leaf), .stem .leaf⟩
  · exact selfP3 hfail hM
theorem selfP_sz10 {t : TreeTerm} (hsz : treeSize t = 10) :
    ¬ SelfP t := by
  cases t with
  | node => simp [treeSize] at hsz
  | app f a =>
    have hf1 := treeSize_pos f
    have ha1 := treeSize_pos a
    simp only [treeSize] at hsz
    have hcases : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
        treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨ treeSize f = 9 := by
      omega
    rcases hcases with hf | hf | hf | hf | hf | hf | hf | hf | hf
    · exact selfP3 (allPairs_sound sz10_1_9_failsM (mem_enumTrees 1 f hf) (mem_enumTrees 9 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_2_8_failsM (mem_enumTrees 2 f hf) (mem_enumTrees 8 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_3_7_failsM (mem_enumTrees 3 f hf) (mem_enumTrees 7 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_4_6_failsM (mem_enumTrees 4 f hf) (mem_enumTrees 6 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_5_5_failsM (mem_enumTrees 5 f hf) (mem_enumTrees 5 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_6_4_failsM (mem_enumTrees 6 f hf) (mem_enumTrees 4 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_7_3_failsM (mem_enumTrees 7 f hf) (mem_enumTrees 3 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_8_2_failsM (mem_enumTrees 8 f hf) (mem_enumTrees 2 a (by omega)))
    · exact selfP3 (allPairs_sound sz10_9_1_failsM (mem_enumTrees 9 f hf) (mem_enumTrees 1 a (by omega)))
theorem selfP_sz11 {t : TreeTerm} (hsz : treeSize t = 11) :
    ¬ SelfP t := by
  cases t with
  | node => simp [treeSize] at hsz
  | app f a =>
    have hf1 := treeSize_pos f
    have ha1 := treeSize_pos a
    simp only [treeSize] at hsz
    have hcases : treeSize f = 1 ∨ treeSize f = 2 ∨ treeSize f = 3 ∨ treeSize f = 4 ∨
        treeSize f = 5 ∨ treeSize f = 6 ∨ treeSize f = 7 ∨ treeSize f = 8 ∨
        treeSize f = 9 ∨ treeSize f = 10 := by omega
    rcases hcases with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
    · have hfΔ : f = Δ := by
        cases f with
        | node => rfl
        | app x y => have := treeSize_pos x; have := treeSize_pos y; simp [treeSize] at hf; omega
      subst hfΔ
      cases a with
      | node => simp [treeSize] at hsz
      | app a1 a2 =>
        have ha1p := treeSize_pos a1; have ha2p := treeSize_pos a2
        simp only [treeSize] at hsz
        have hsub : treeSize a1 = 1 ∨ treeSize a1 = 2 ∨ treeSize a1 = 3 ∨ treeSize a1 = 4 ∨
            treeSize a1 = 5 ∨ treeSize a1 = 6 ∨ treeSize a1 = 7 ∨ treeSize a1 = 8 ∨
            treeSize a1 = 9 := by omega
        rcases hsub with hs | hs | hs | hs | hs | hs | hs | hs | hs
        · exact selfP3 (allPairs_sound sz11_1_10_a_failsM (mem_enumTrees 1 a1 hs) (mem_enumTrees 9 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_b_failsM (mem_enumTrees 2 a1 hs) (mem_enumTrees 8 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_c_failsM (mem_enumTrees 3 a1 hs) (mem_enumTrees 7 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_d_failsM (mem_enumTrees 4 a1 hs) (mem_enumTrees 6 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_e_failsM (mem_enumTrees 5 a1 hs) (mem_enumTrees 5 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_f_failsM (mem_enumTrees 6 a1 hs) (mem_enumTrees 4 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_g_failsM (mem_enumTrees 7 a1 hs) (mem_enumTrees 3 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_h_failsM (mem_enumTrees 8 a1 hs) (mem_enumTrees 2 a2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_1_10_i_failsM (mem_enumTrees 9 a1 hs) (mem_enumTrees 1 a2 (by omega)))
    · exact selfP3 (allPairs_sound sz11_2_9_failsM (mem_enumTrees 2 f hf) (mem_enumTrees 9 a (by omega)))
    · exact selfP3 (allPairs_sound sz11_3_8_failsM (mem_enumTrees 3 f hf) (mem_enumTrees 8 a (by omega)))
    · exact selfP3 (allPairs_sound sz11_4_7_failsM (mem_enumTrees 4 f hf) (mem_enumTrees 7 a (by omega)))
    · exact selfP3 (allPairs_sound sz11_5_6_failsM (mem_enumTrees 5 f hf) (mem_enumTrees 6 a (by omega)))
    · exact selfP4 (allPairs_sound sz11_6_5_failsM (mem_enumTrees 6 f hf) (mem_enumTrees 5 a (by omega)))
    · exact selfP4 (allPairs_sound sz11_7_4_failsM (mem_enumTrees 7 f hf) (mem_enumTrees 4 a (by omega)))
    · exact selfP4 (allPairs_sound sz11_8_3_failsM (mem_enumTrees 8 f hf) (mem_enumTrees 3 a (by omega)))
    · exact selfP3 (allPairs_sound sz11_9_2_failsM (mem_enumTrees 9 f hf) (mem_enumTrees 2 a (by omega)))
    · have haΔ : a = Δ := by
        cases a with
        | node => rfl
        | app x y => have := treeSize_pos x; have := treeSize_pos y; simp [treeSize] at hsz; omega
      subst haΔ
      cases f with
      | node => simp [treeSize] at hf
      | app f1 f2 =>
        have hf1p := treeSize_pos f1; have hf2p := treeSize_pos f2
        simp only [treeSize] at hf
        have hsub : treeSize f1 = 1 ∨ treeSize f1 = 2 ∨ treeSize f1 = 3 ∨ treeSize f1 = 4 ∨
            treeSize f1 = 5 ∨ treeSize f1 = 6 ∨ treeSize f1 = 7 ∨ treeSize f1 = 8 ∨
            treeSize f1 = 9 := by omega
        rcases hsub with hs | hs | hs | hs | hs | hs | hs | hs | hs
        · exact selfP3 (allPairs_sound sz11_10_1_a_failsM (mem_enumTrees 1 f1 hs) (mem_enumTrees 9 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_b_failsM (mem_enumTrees 2 f1 hs) (mem_enumTrees 8 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_c_failsM (mem_enumTrees 3 f1 hs) (mem_enumTrees 7 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_d_failsM (mem_enumTrees 4 f1 hs) (mem_enumTrees 6 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_e_failsM (mem_enumTrees 5 f1 hs) (mem_enumTrees 5 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_f_failsM (mem_enumTrees 6 f1 hs) (mem_enumTrees 4 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_g_failsM (mem_enumTrees 7 f1 hs) (mem_enumTrees 3 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_h_failsM (mem_enumTrees 8 f1 hs) (mem_enumTrees 2 f2 (by omega)))
        · exact selfP3 (allPairs_sound sz11_10_1_i_failsM (mem_enumTrees 9 f1 hs) (mem_enumTrees 1 f2 (by omega)))
theorem selfP_le_11 {t : TreeTerm} (hsz : treeSize t ≤ 11) : ¬ SelfP t := by
  have hcases : treeSize t ≤ 9 ∨ treeSize t = 10 ∨ treeSize t = 11 := by omega
  rcases hcases with h | h | h
  · exact selfP9 (allTreesLe9_sound le9_failsM h)
  · exact selfP_sz10 h
  · exact selfP_sz11 h
end T2SelfApply

open T2SelfApply
#print axioms T2SelfApply.sizes
#print axioms step1
#print axioms step5
#print axioms uniq0
#print axioms uniq1
#print axioms uniq2
#print axioms uniq3
#print axioms uniq4
#print axioms reducts
#print axioms AX_SF_SN
#print axioms AX_LS_SN
#print axioms selfP_le_11
