/-
T1, status (ii): the fork-free calculus (StepLS).  Separator forms of no_disc_SKS_SKK_in_LS, and
Jay's isLeaf (Tree_Calculus.v: query, isLeaf) on the leaf and on stems.
Run with `lake env lean ForkFree.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.TreeDynamics
open TreeCalc TreeIntensional TreeDynamics
set_option autoImplicit false
namespace T1ForkFree
def sepD (s p q : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ (K_t ▲ q)) ▲ (Δ ▲ (Δ ▲ (K_t ▲ p)) ▲ s)
theorem sepD_steps (s p q t : TreeTerm) : StepsLS (sepD s p q ▲ t) (s ▲ t ▲ p ▲ q) :=
  .step (.stem _ _ _) (StepsLS.app (.step (.stem _ _ _) (StepsLS.appR _ (.single (.leaf _ _)))) (.single (.leaf _ _)))
theorem no_sep : ¬ ∃ s, ∀ x y, StepsLS (s ▲ SKS_t ▲ x ▲ y) x ∧ StepsLS (s ▲ SKK_t ▲ x ▲ y) y := by
  rintro ⟨s, h⟩
  exact no_disc_SKS_SKK_in_LS ⟨sepD s trueT falseT, (sepD_steps _ _ _ _).trans (h _ _).1, (sepD_steps _ _ _ _).trans (h _ _).2⟩
theorem no_sep' : ¬ ∃ s, ∀ x y, StepsLS (s ▲ SKS_t ▲ x ▲ y) y ∧ StepsLS (s ▲ SKK_t ▲ x ▲ y) x := by
  rintro ⟨s, h⟩
  exact no_disc_SKS_SKK_in_LS ⟨sepD s falseT trueT, (sepD_steps _ _ _ _).trans (h _ _).1, (sepD_steps _ _ _ _).trans (h _ _).2⟩
theorem no_disc_swapped : ¬ ∃ D, StepsLS (D ▲ SKS_t) falseT ∧ StepsLS (D ▲ SKK_t) trueT := by
  rintro ⟨D, h1, h2⟩
  refine no_disc_SKS_SKK_in_LS ⟨sepD D falseT trueT, (sepD_steps _ _ _ _).trans ?_, (sepD_steps _ _ _ _).trans ?_⟩
  · exact (StepsLS.appL _ (StepsLS.appL _ h1)).trans ((StepsLS.appL _ (K_t_stepsLS _ _)).trans (I_t_stepsLS _))
  · exact (StepsLS.appL _ (StepsLS.appL _ h2)).trans (K_t_stepsLS _ _)
#print axioms no_sep
#print axioms no_sep'
#print axioms no_disc_swapped

/-! Jay's `query` and `isLeaf`, book p.36 -/
def d (x : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ x)
theorem dK_LS (a g x : TreeTerm) : StepsLS (d (K_t ▲ a) ▲ g ▲ x) (g ▲ x ▲ a) :=
  (StepsLS.single (.stem (K_t ▲ a) g x)).trans (StepsLS.appR _ (K_t_stepsLS a x))
/- Jay, Tree_Calculus.v:199 query, :206 isLeaf := query K (K@I) (K@I) -/
def query (i0 i1 i2 : TreeTerm) : TreeTerm :=
  d (K_t ▲ i1) ▲ (d (K_t ▲ falseT) ▲ (d (K_t ▲ (K_t ▲ (K_t ▲ (K_t ▲ (K_t ▲ i2))))) ▲
    (d (K_t ▲ (K_t ▲ (K_t ▲ i0))) ▲ Δ)))
def isLeaf := query trueT falseT falseT
theorem q_open (i0 i1 i2 x : TreeTerm) : StepsLS (query i0 i1 i2 ▲ x)
   (Δ ▲ x ▲ (K_t ▲ (K_t ▲ i0)) ▲ (K_t ▲ (K_t ▲ (K_t ▲ (K_t ▲ i2)))) ▲ falseT ▲ i1) :=
  (dK_LS _ _ x).trans (StepsLS.appL _ ((dK_LS _ _ x).trans (StepsLS.appL _ ((dK_LS _ _ x).trans
    (StepsLS.appL _ (dK_LS _ _ x))))))
theorem isLeaf_leaf : StepsLS (isLeaf ▲ Δ) trueT :=
  (q_open _ _ _ Δ).trans (.step (.appL _ (.appL _ (.leaf _ _))) (.step (.appL _ (.leaf _ _)) (.single (.leaf _ _))))
theorem isLeaf_stem (u : TreeTerm) : StepsLS (isLeaf ▲ (Δ ▲ u)) falseT :=
  (q_open _ _ _ (Δ ▲ u)).trans (.step (.appL _ (.appL _ (.stem _ _ _))) (.step (.appL _ (.appL _ (.appL _ (.leaf _ _))))
   (.step (.appL _ (.appL _ (.leaf _ _))) (.single (.leaf _ _)))))
#print axioms isLeaf_leaf
#print axioms isLeaf_stem
end T1ForkFree
