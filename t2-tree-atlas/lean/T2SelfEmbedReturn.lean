/-
T2, Lean proofs outside the modules: Section 7.2 (the 19-node tree A C reduces to s, and so embeds itself, without the kernel rule) and Section 4.2 (no tree with at most eleven nodes reduces to itself in one or more steps).
Run with `lake env lean T2SelfEmbedReturn.lean` from a built lean-ski at c3bae4c.  Not part of lean-ski.
-/
import Ski.SFTreeThresholds
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2
set_option autoImplicit false

namespace T2SelfEmbedReturn

/-! ## A C, with 19 nodes, reduces to s and embeds itself, by kernel-free steps -/

/-- X Y = Δ (K Y); the tree C of Section 7.2 is X (Δ B) -/
def X (Y : TreeTerm) : TreeTerm := Δ ▲ (K_t ▲ Y)
example : sfCoreC = X (Δ ▲ sfCoreB) := rfl
example : sfCoreA = Δ ▲ (Δ ▲ (Δ ▲ Δ)) ▲ (Δ ▲ (Δ ▲ Δ)) := rfl

/-- four kernel-free steps (stem, stem, fork, fork): A (X Y) → … → Y Δ (X Y) -/
theorem four (Y : TreeTerm) {v : TreeTerm} (h : StepsSFPlus (Y ▲ Δ ▲ X Y) v) :
    StepsSFPlus (sfCoreA ▲ X Y) v :=
  .step (.stem (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)) (X Y))
   (.step (.stem Δ (X Y) ((Δ ▲ Δ) ▲ X Y))
    (.step (.fork Δ Y ((Δ ▲ Δ) ▲ X Y) (Δ ▲ ((Δ ▲ Δ) ▲ X Y)))
     (.step (.fork Δ (X Y) Δ Y) h)))

theorem AC_size : treeSize (sfCoreA ▲ sfCoreC) = 19 := rfl

/-- the tree reached after the four steps is s: Δ B Δ C = s22 -/
theorem s_eq : (Δ ▲ sfCoreB ▲ Δ ▲ sfCoreC) = s22 := rfl

/-- s → Δ C (A C), one stem step -/
theorem s_step : StepSF s22 (Δ ▲ sfCoreC ▲ (sfCoreA ▲ sfCoreC)) := .stem sfCoreA Δ sfCoreC

/-- A C reduces to s in four kernel-free steps -/
theorem AC_to_s : StepsSFPlus (sfCoreA ▲ sfCoreC) s22 :=
  .step (.stem (Δ ▲ Δ) (Δ ▲ (Δ ▲ Δ)) sfCoreC)
   (.step (.stem Δ sfCoreC ((Δ ▲ Δ) ▲ sfCoreC))
    (.step (.fork Δ (Δ ▲ sfCoreB) ((Δ ▲ Δ) ▲ sfCoreC) (Δ ▲ ((Δ ▲ Δ) ▲ sfCoreC)))
     (.single (.fork Δ sfCoreC Δ (Δ ▲ sfCoreB)))))

/-- A C reduces, in five kernel-free steps, to Δ C (A C) -/
theorem AC_embed : StepsSFPlus (sfCoreA ▲ sfCoreC) (Δ ▲ sfCoreC ▲ (sfCoreA ▲ sfCoreC)) :=
  four (Δ ▲ sfCoreB) (.single (.stem sfCoreA Δ sfCoreC))

/-- the same two reductions as leftmost, outermost kernel-free runs: four steps to s, five to Δ C (A C) -/
theorem AC_four_steps : loStepSFN 4 (sfCoreA ▲ sfCoreC) = some s22 := by decide +kernel
theorem AC_five_steps : loStepSFN 5 (sfCoreA ▲ sfCoreC) = some (Δ ▲ sfCoreC ▲ (sfCoreA ▲ sfCoreC)) := by
  decide +kernel

theorem AC_not_SF_SN : ¬ StepSFSN (sfCoreA ▲ sfCoreC) := not_stepSFSN_of_self_embed AC_embed

/-! ## No tree with at most eleven nodes reduces to itself in one or more steps -/

theorem app_shape {f z u : TreeTerm} (hf : ∀ g, TreeSteps f g → spineLen g ≥ 3)
    (h : TreeSteps (f ▲ z) u) : ∃ g y, u = g ▲ y ∧ TreeSteps f g := by
  generalize hs : f ▲ z = s at h
  induction h generalizing f z with
  | refl => subst hs; exact ⟨f, z, rfl, .refl f⟩
  | step st _ ih =>
    subst hs
    have h3 := hf f (.refl f)
    cases st with
    | leaf => simp [spineLen] at h3
    | stem => simp [spineLen] at h3
    | fork => simp [spineLen] at h3
    | appL _ s1 =>
      obtain ⟨g, y, e, hg⟩ := ih (fun g hg => hf g (.step s1 hg)) rfl
      exact ⟨g, y, e, .step s1 hg⟩
    | appR _ s1 => exact ih hf rfl

theorem dev_mono {t u : TreeTerm} (h : TreeSteps t u) : TreeSteps (treedev t) (treedev u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (treeSteps_of_par (treePar_dev (treePar_dev (treePar_of_step s)))).trans ih

theorem devN_comm (n : Nat) (t : TreeTerm) : treedevN n (treedev t) = treedev (treedevN n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (treedev t)

/-- if the development of t reduces to t, so does every iterated development -/
theorem devN_return {t : TreeTerm} (h : TreeSteps (treedev t) t) (n : Nat) : TreeSteps (treedevN n t) t := by
  induction n with
  | zero => exact .refl t
  | succ n ih =>
    have : treedevN (n + 1) t = treedev (treedevN n t) := devN_comm n t
    rw [this]; exact (dev_mono ih).trans h

/-- a persistent tree followed by arguments keeps them all at the root -/
theorem persistent_args {f : TreeTerm} {n : Nat} (hf : ∀ g, TreeSteps f g → spineLen g ≥ n + 3) (zs : List TreeTerm) :
    ∀ g, TreeSteps (appList f zs) g → spineLen g ≥ n + 3 + zs.length := by
  induction zs generalizing f n with
  | nil => intro g hg; exact hf g hg
  | cons z zs ih =>
    intro g hg
    have := ih (f := f ▲ z) (n := n + 1) (by
      intro u hu
      obtain ⟨g, y, rfl, h⟩ := app_shape (fun g hg => by have := hf g hg; omega) hu
      have := hf g h; simp only [spineLen]; omega) g hg
    simp only [List.length_cons]; omega

theorem plus_steps {a b : TreeTerm} (h : TreeStepsPlus a b) : TreeSteps a b := by
  induction h with
  | single s => exact .single s
  | step s _ ih => exact .step s ih

/-- a tree whose only step leads to its development does not return to itself if, at the entry of a
head cycle, the head's three branches and its arguments together outnumber the branches of the tree -/
theorem no_return {t h : TreeTerm} {s P : Nat} {ia ex : List TreeTerm} (hP : P > 0)
    (hi : treedevN s t = appList h ia) (hc : treedevN P h = appList h ex)
    (hg : ∀ i, i < P → spineLen (treedevN i h) ≥ 3) (hlen : spineLen t < 3 + ia.length)
    (huniq : ∀ u, TreeStep t u → u = treedev t) : ¬ TreeStepsPlus t t := by
  intro hr
  have hdev : TreeSteps (treedev t) t := by
    cases hr with
    | single s => have := huniq _ s; rw [← this]; exact .refl _
    | step s r => have := huniq _ s; rw [← this]; exact plus_steps r
  have h1 := devN_return hdev s
  rw [hi] at h1
  have := persistent_args (n := 0) (fun g hgg => by
    have := treedev_head_cycle_steps_ge3 (args := []) hP hc hg hgg; omega) ia t h1
  omega

theorem ua : ∀ u, TreeStep omega11_a u → u = treedev omega11_a := by
  intro u h; unfold omega11_a at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem ub : ∀ u, TreeStep omega11_b u → u = treedev omega11_b := by
  intro u h; unfold omega11_b at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem uc : ∀ u, TreeStep omega11_c u → u = treedev omega11_c := by
  intro u h; unfold omega11_c at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))
theorem ud : ∀ u, TreeStep omega11_d u → u = treedev omega11_d := by
  intro u h; unfold omega11_d at h
  repeat' (first | rfl | cases h | (rename_i h; cases h))

theorem na : ¬ TreeStepsPlus omega11_a omega11_a :=
  no_return (by decide) omega11_a_init_eq omega11_a_cycle_eq (allSpineGe3_sound omega11_a_cycle_ge3) (by decide +kernel) ua
theorem nb : ¬ TreeStepsPlus omega11_b omega11_b :=
  no_return (by decide) omega11_b_init_eq omega11_b_cycle_eq (allSpineGe3_sound omega11_b_cycle_ge3) (by decide +kernel) ub
theorem nc : ¬ TreeStepsPlus omega11_c omega11_c :=
  no_return (by decide) omega11_c_init_eq omega11_c_cycle_eq (allSpineGe3_sound omega11_c_cycle_ge3) (by decide +kernel) uc
theorem devd : treedev omega11_d = omega11_c := rfl
theorem nd : ¬ TreeStepsPlus omega11_d omega11_d :=
  no_return (s := 77) (by decide) (show treedevN 76 (treedev omega11_d) = _ from by rw [devd]; exact omega11_c_init_eq)
    omega11_c_cycle_eq (allSpineGe3_sound omega11_c_cycle_ge3) (by decide +kernel) ud

theorem sn_no_return {t : TreeTerm} (h : TreeSN t) : ¬ TreeStepsPlus t t := by
  intro hcyc
  have hloop : ∀ u, Acc (fun a b => TreeStepsPlus b a) u → TreeStepsPlus u u → False := by
    intro u hu; induction hu with
    | intro x _ ih => intro hx; exact ih x hx hx
  exact hloop t (treeSN_to_accPlus h) hcyc

/-- no tree with at most eleven nodes reduces to itself in one or more steps -/
theorem no_return_le_11 {t : TreeTerm} (hsz : treeSize t ≤ 11) : ¬ TreeStepsPlus t t := by
  if h10 : treeSize t ≤ 10 then exact sn_no_return (tree_le_10_SN h10) else
  have h11 : treeSize t = 11 := by omega
  if ha : t = omega11_a then subst ha; exact na else
  if hb : t = omega11_b then subst hb; exact nb else
  if hc : t = omega11_c then subst hc; exact nc else
  if hd : t = omega11_d then subst hd; exact nd else
  exact sn_no_return (tree_sz11_other_SN h11 ⟨ha, hb, hc, hd⟩)

/-- Jay's ω ω does reduce to itself (the module's theorem), and has 24 nodes -/
example : treeSize omega24 = 24 := rfl

end T2SelfEmbedReturn

open T2SelfEmbedReturn
#print axioms AC_size
#print axioms AC_to_s
#print axioms AC_embed
#print axioms AC_four_steps
#print axioms AC_five_steps
#print axioms AC_not_SF_SN
#print axioms no_return_le_11
-- evaluated: branches at the root of the four trees
#eval ([omega11_a, omega11_b, omega11_c, omega11_d].map spineLen)
