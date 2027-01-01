/-
T2, Lean proofs and evaluations outside the modules: head contexts and Jay's head reduction; converses of Lemma 2.
Run with `lake env lean T2HeadReduction.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.TreeAtlas
open TreeCalc TreeIntensional TreeDynamics TreeAtlas
set_option autoImplicit false

/- Jay's one-step head reduction, p.87 (Coq hap1) -/
inductive Hap1 : TreeTerm → TreeTerm → Prop
  | k (y z) : Hap1 (Δ ▲ Δ ▲ y ▲ z) y
  | s (x y z) : Hap1 (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | f (w x y z) : Hap1 (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z ▲ w ▲ x)
  | app {m n} (p) : Hap1 m n → Hap1 (m ▲ p) (n ▲ p)
  | ready {m m'} (n p) : Hap1 m m' → Hap1 (Δ ▲ m ▲ n ▲ p) (Δ ▲ m' ▲ n ▲ p)

inductive RootRed : TreeTerm → TreeTerm → Prop
  | k (y z) : RootRed (Δ ▲ Δ ▲ y ▲ z) y
  | s (x y z) : RootRed (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | f (w x y z) : RootRed (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z ▲ w ▲ x)

/-- Jay's head step is exactly a root step in a HeadCtx. -/
theorem hap1_iff {t u : TreeTerm} : Hap1 t u ↔ ∃ C r r', RootRed r r' ∧ t = HeadCtx.plug C r ∧ u = HeadCtx.plug C r' := by
  constructor
  · intro h
    induction h with
    | k y z => exact ⟨.hole, _, _, .k y z, rfl, rfl⟩
    | s x y z => exact ⟨.hole, _, _, .s x y z, rfl, rfl⟩
    | f w x y z => exact ⟨.hole, _, _, .f w x y z, rfl, rfl⟩
    | app p _ ih => obtain ⟨C, r, r', h, rfl, rfl⟩ := ih; exact ⟨.appL C p, r, r', h, rfl, rfl⟩
    | ready n p _ ih => obtain ⟨C, r, r', h, rfl, rfl⟩ := ih; exact ⟨.arg0 C n p, r, r', h, rfl, rfl⟩
  · rintro ⟨C, r, r', h, rfl, rfl⟩
    induction C with
    | hole => cases h with
      | k => exact .k _ _
      | s => exact .s _ _ _
      | f => exact .f _ _ _ _
    | appL C a ih => exact .app a ih
    | arg0 C y z ih => exact .ready y z ih

/- converses of the perpetual lemmas -/
theorem sn_step {t u : TreeTerm} (h : TreeSN t) (s : TreeStep t u) : TreeSN u := h.inv s
theorem sn_appL {f a : TreeTerm} (h : TreeSN (f ▲ a)) : TreeSN f := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | intro t _ ih => subst heq; exact Acc.intro f fun f' hf => ih (f' ▲ a) (.appL a hf) rfl
theorem sn_plug {C : HeadCtx} {r : TreeTerm} (h : TreeSN (C.plug r)) : TreeSN r := by
  induction C with
  | hole => exact h
  | appL C a ih => exact ih (sn_appL h)
  | arg0 C y z ih => exact ih (treeSN_appR (sn_appL (sn_appL h)))
theorem leaf_iff {C : HeadCtx} {y z : TreeTerm} :
    TreeSN (C.plug (Δ ▲ Δ ▲ y ▲ z)) ↔ TreeSN (C.plug y) ∧ TreeSN z :=
  ⟨fun h => ⟨sn_step h (headCtx_plug_step (.leaf y z)), treeSN_appR (sn_plug h)⟩, fun h => treeSN_headCtx_leaf h.1 h.2⟩
theorem stem_iff {C : HeadCtx} {x y z : TreeTerm} :
    TreeSN (C.plug (Δ ▲ (Δ ▲ x) ▲ y ▲ z)) ↔ TreeSN (C.plug ((y ▲ z) ▲ (x ▲ z))) :=
  ⟨fun h => sn_step h (headCtx_plug_step (.stem x y z)), treeSN_headCtx_stem⟩
theorem fork_iff {C : HeadCtx} {w x y z : TreeTerm} :
    TreeSN (C.plug (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z)) ↔ TreeSN (C.plug (z ▲ w ▲ x)) ∧ TreeSN y :=
  ⟨fun h => ⟨sn_step h (headCtx_plug_step (.fork w x y z)), treeSN_appR (sn_appL (sn_plug h))⟩, fun h => treeSN_headCtx_fork h.1 h.2⟩

/- the basis by reduction, not only conversion -/
theorem delta3_red (t : TreeTerm) : ∃ e, TreeGen delta3 e ∧ TreeSteps e t := by
  induction t with
  | node => exact ⟨_, .app .gen .gen, .single delta3_step_delta⟩
  | app f a hf ha =>
    obtain ⟨e, h1, h2⟩ := hf; obtain ⟨e', h1', h2'⟩ := ha
    exact ⟨e ▲ e', .app h1 h1', (TreeSteps.appL e' h2).trans (TreeSteps.appR f h2')⟩

/- two stem steps: D 1 0 k m ->* (D k)(D k) m -/
theorem selfapp (z m : TreeTerm) :
    TreeSteps (Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ z ▲ m) ((Δ ▲ z) ▲ (Δ ▲ z) ▲ m) := .single (.appL m (.stem Δ Δ z))
def n2 := Δ ▲ (Δ ▲ Δ)
def n4 := Δ ▲ (Δ ▲ n2)
theorem a444 : TreeSteps omega11_a (n4 ▲ n4 ▲ n4) := .step (.stem _ _ _) (selfapp _ _)
theorem b442 : TreeSteps omega11_b (n4 ▲ n4 ▲ n2) := selfapp _ _
theorem c224 : omega11_c = n2 ▲ n2 ▲ n4 := rfl

/- full calculus: s22 reduces to the fork D C s22 -/
theorem sf_full {t u : TreeTerm} (h : StepSF t u) : TreeStep t u := by
  induction h with
  | stem x y z => exact .stem x y z
  | fork w x y z => exact .fork w x y z
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih
theorem sfp_full {t u : TreeTerm} (h : StepsSFPlus t u) : TreeSteps t u := by
  induction h with
  | single h => exact .single (sf_full h)
  | step h _ ih => exact .step (sf_full h) ih
theorem s22_fork : TreeSteps s22 (Δ ▲ sfCoreC ▲ s22) := sfp_full s22_self_embed_SF
theorem sn_to_sf {t : TreeTerm} (h : TreeSN t) : StepSFSN t := by
  induction h with
  | intro t _ ih => exact Acc.intro t fun u hu => ih u (sf_full hu)
theorem s22_not_full_SN : ¬ TreeSN s22 := fun h => s22_not_SF_SN (sn_to_sf h)
/- explicit infinite SF reduction from s22: f n ->+ f (n+1) -/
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
#print axioms hap1_iff
#print axioms leaf_iff
#print axioms fork_iff
#print axioms stem_iff
#print axioms delta3_red
#print axioms tower_step
#print axioms a444
#print axioms b442
#print axioms c224
/- Jay p.68: K D (self_apply self_apply), 27 nodes -/
def om : TreeTerm := Δ ▲ (Δ ▲ I_t) ▲ I_t
theorem oo_not_WN : ¬ TreeWN (om ▲ om) :=
  treedev_head_cycle_not_WN (s0 := 0) (P := 3) (h := om ▲ om) (initArgs := []) (extra := []) (by omega) rfl
    (by decide +kernel) (allSpineGe3_sound (by decide +kernel))
theorem jay27 : treeSize (K_t ▲ Δ ▲ (om ▲ om)) = 27 ∧ TreeWN (K_t ▲ Δ ▲ (om ▲ om)) ∧ ¬ TreeSN (K_t ▲ Δ ▲ (om ▲ om)) :=
  ⟨rfl, ⟨Δ, .single (.leaf _ _), .leaf⟩, fun h => oo_not_WN (treeSN_imp_WN (treeSN_appR h))⟩
#print axioms jay27
#print axioms s22_not_full_SN
#print axioms sn_to_sf
