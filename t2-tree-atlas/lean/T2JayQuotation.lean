/-
T2, a Lean proof outside the modules: Section 6, "No tree decides which", for Jay's quotation (book p. 68: the node to the node, M N to the fork of the quotations). Given any tree Q that takes each program to its quotation, as his `quote` does (Coq `quote_red`), no tree decides from quotations whether a tree has a normal form.
Run with `lake env lean T2JayQuotation.lean` from a built lean-ski at 840b9ab.  Not part of lean-ski.
-/
import Ski.IntensionalCodeDiagonal
set_option autoImplicit false
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeComputability SFTreeThresholds
/-- Jay's quotation, book p. 68: node to node, MN to the fork. -/
def jq : TreeTerm → TreeTerm
  | .node => Δ
  | .app a b => Δ ▲ jq a ▲ jq b
theorem jq_norm (M : TreeTerm) : TreeNorm (jq M) := by
  induction M with
  | node => exact .leaf
  | app a b iha ihb => exact .fork iha ihb
/-- From any `Q` with the property of Jay's `quote` (Coq `quote_red`), his diagonal works on quotations. -/
theorem variant_from_quote (Q : TreeTerm) (hQ : ∀ M, TreeNorm M → TreeSteps (Q ▲ M) (jq M)) :
    ¬ ∃ D : TreeTerm, ∀ t : TreeTerm,
      (TreeWN t → TreeConv (D ▲ jq t) trueT) ∧ (¬ TreeWN t → TreeConv (D ▲ jq t) falseT) := by
  rintro ⟨D, hD⟩
  let g := treeDiagFlip D omega11_a Δ
  let h := B_t ▲ g ▲ (S_t ▲ Δ ▲ Q)
  let t := h ▲ jq h
  have ht : TreeConv t (D ▲ jq t ▲ omega11_a ▲ Δ) :=
    (treeConv_of_steps (((B_t_steps g (S_t ▲ Δ ▲ Q) (jq h)).trans
      (TreeSteps.appR g (S_t_steps Δ Q (jq h)))).trans
      (TreeSteps.appR g (TreeSteps.appR (Δ ▲ jq h) (hQ _ (jq_norm h)))))).trans
      (treeConv_of_steps (treeDiagFlip_steps D omega11_a Δ (jq t)))
  have hn : ¬ TreeWN t := fun hw =>
    omega11_a_not_WN ((treeWN_conv_invariant ((ht.trans (TreeConv.app (TreeConv.app ((hD t).1 hw)
      (.refl _)) (.refl _))).trans (treeConv_of_steps (trueT_steps _ _)))).mp hw)
  exact hn ((treeWN_conv_invariant ((ht.trans (TreeConv.app (TreeConv.app ((hD t).2 hn)
      (.refl _)) (.refl _))).trans (treeConv_of_steps (falseT_steps _ _)))).mpr ⟨Δ, .refl Δ, .leaf⟩)
#print axioms variant_from_quote
