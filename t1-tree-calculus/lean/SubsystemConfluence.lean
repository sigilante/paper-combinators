/-
T1, status (ii): confluence of the stem-free (StepLF) and kernel-free (StepSF) calculi, by complete
development, and a tree with no kernel-free step that is not a program.
Run with `lake env lean SubsystemConfluence.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.TreeDynamics
set_option autoImplicit false
open TreeCalc TreeIntensional TreeDynamics
namespace T1Confluence
inductive Steps (R : TreeTerm → TreeTerm → Prop) : TreeTerm → TreeTerm → Prop
  | refl (t : TreeTerm) : Steps R t t
  | step {t u v : TreeTerm} : R t u → Steps R u v → Steps R t v
variable {R P : TreeTerm → TreeTerm → Prop}
theorem Steps.trans {t u v : TreeTerm} (h1 : Steps R t u) (h2 : Steps R u v) : Steps R t v := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)
theorem Steps.appR (hr : ∀ f a a', R a a' → R (f ▲ a) (f ▲ a')) (f : TreeTerm) {a a' : TreeTerm} (ha : Steps R a a') : Steps R (f ▲ a) (f ▲ a') := by
  induction ha with
  | refl => exact .refl _
  | step s _ ih => exact .step (hr _ _ _ s) ih
theorem Steps.app (hl : ∀ f f' a, R f f' → R (f ▲ a) (f' ▲ a)) (hr : ∀ f a a', R a a' → R (f ▲ a) (f ▲ a'))
    {f f' a a' : TreeTerm} (hf : Steps R f f') (ha : Steps R a a') : Steps R (f ▲ a) (f' ▲ a') := by
  have h1 : Steps R (f ▲ a) (f' ▲ a) := by
    induction hf with
    | refl => exact .refl _
    | step s _ ih => exact .step (hl _ _ _ s) ih
  exact h1.trans (Steps.appR hr f' ha)
theorem strip (dev : TreeTerm → TreeTerm) (tri : ∀ t u, P t u → P u (dev t)) {t u v : TreeTerm}
    (h1 : P t u) (h2 : Steps P t v) : ∃ w, Steps P u w ∧ Steps P v w := by
  induction h2 generalizing u with
  | refl => exact ⟨u, .refl u, .step h1 (.refl u)⟩
  | step s _ ih =>
    obtain ⟨w, hw1, hw2⟩ := ih (tri _ _ s)
    exact ⟨w, .step (tri _ _ h1) hw1, hw2⟩
theorem confl (dev : TreeTerm → TreeTerm) (tri : ∀ t u, P t u → P u (dev t))
    (h12 : ∀ t u, R t u → P t u) (h21 : ∀ t u, P t u → Steps R t u)
    {t u v : TreeTerm} (h1 : Steps R t u) (h2 : Steps R t v) : ∃ w, Steps R u w ∧ Steps R v w := by
  have up : ∀ {a b}, Steps R a b → Steps P a b := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | step s _ ih => exact .step (h12 _ _ s) ih
  have down : ∀ {a b}, Steps P a b → Steps R a b := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | step s _ ih => exact (h21 _ _ s).trans ih
  have hj : ∀ {a b c}, Steps P a b → Steps P a c → ∃ w, Steps P b w ∧ Steps P c w := by
    intro a b c hab hac
    induction hab generalizing c with
    | refl => exact ⟨c, hac, .refl c⟩
    | step s _ ih =>
      obtain ⟨w1, hw1, hw2⟩ := strip dev tri s hac
      obtain ⟨w, hwb, hwc⟩ := ih hw1
      exact ⟨w, hwb, hw2.trans hwc⟩
  obtain ⟨w, a, b⟩ := hj (up h1) (up h2)
  exact ⟨w, down a, down b⟩

/-- {kernel, fork} -/
inductive PLF : TreeTerm → TreeTerm → Prop
  | node : PLF Δ Δ
  | app {f f' a a' : TreeTerm} : PLF f f' → PLF a a' → PLF (f ▲ a) (f' ▲ a')
  | redLeaf {y y' : TreeTerm} (z : TreeTerm) : PLF y y' → PLF (Δ ▲ Δ ▲ y ▲ z) y'
  | redFork {w w' x x' z z' : TreeTerm} (y : TreeTerm) :
      PLF w w' → PLF x x' → PLF z z' → PLF (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z' ▲ w' ▲ x')
theorem PLF.refl (t : TreeTerm) : PLF t t := by
  induction t with
  | node => exact .node
  | app _ _ a b => exact .app a b
def dLF : TreeTerm → TreeTerm
  | .app (.app (.app .node .node) y) _ => dLF y
  | .app (.app (.app .node (.app (.app .node w) x)) _) z => dLF z ▲ dLF w ▲ dLF x
  | .app f a => dLF f ▲ dLF a
  | .node => .node
theorem tLF : ∀ {t u : TreeTerm}, PLF t u → PLF u (dLF t)
  | .node, _, .node => .node
  | .app (.app (.app .node .node) y) _, _, .redLeaf _ hy => @tLF y _ hy
  | .app (.app (.app .node (.app (.app .node _) _)) _) _, _, .redFork _ hw hx hz =>
    .app (.app (tLF hz) (tLF hw)) (tLF hx)
  | .app (.app (.app .node .node) y) _, _, .app (.app (.app .node .node) hy) _ => .redLeaf _ (@tLF y _ hy)
  | .app (.app (.app .node (.app (.app .node _) _)) _) _, _,
      .app (.app (.app .node (.app (.app .node hw) hx)) _) hz => .redFork _ (tLF hw) (tLF hx) (tLF hz)
  | .app .node _, _, .app .node ha => .app .node (tLF ha)
  | .app (.app .node _) _, _, .app (.app .node hx) hy => .app (.app .node (tLF hx)) (tLF hy)
  | .app (.app (.app .node (.app .node _)) _) _, _, .app hf hz => .app (tLF hf) (tLF hz)
  | .app (.app (.app .node (.app (.app (.app _ _) _) _)) _) _, _, .app hf hz => .app (tLF hf) (tLF hz)
  | .app (.app (.app (.app _ _) _) _) _, _, .app hf hz => .app (tLF hf) (tLF hz)
theorem stepLF_confluent {t u v : TreeTerm} (h1 : Steps StepLF t u) (h2 : Steps StepLF t v) :
    ∃ w, Steps StepLF u w ∧ Steps StepLF v w := by
  refine confl (P := PLF) dLF (fun _ _ h => tLF h) ?_ ?_ h1 h2
  · intro t u h
    induction h with
    | leaf y z => exact .redLeaf z (.refl y)
    | fork w x y z => exact .redFork y (.refl w) (.refl x) (.refl z)
    | appL a _ ih => exact .app ih (.refl a)
    | appR f _ ih => exact .app (.refl f) ih
  · have A := @Steps.app StepLF (fun _ _ a h => .appL a h) (fun f _ _ h => .appR f h)
    intro t u h
    induction h with
    | node => exact .refl _
    | app _ _ a b => exact A a b
    | redLeaf z _ ih => exact .step (.leaf _ z) ih
    | redFork y _ _ _ a b c => exact .step (.fork _ _ y _) (A (A c a) b)

/-- {stem, fork} -/
inductive PSF : TreeTerm → TreeTerm → Prop
  | node : PSF Δ Δ
  | app {f f' a a' : TreeTerm} : PSF f f' → PSF a a' → PSF (f ▲ a) (f' ▲ a')
  | redStem {x x' y y' z z' : TreeTerm} :
      PSF x x' → PSF y y' → PSF z z' → PSF (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y' ▲ z') ▲ (x' ▲ z'))
  | redFork {w w' x x' z z' : TreeTerm} (y : TreeTerm) :
      PSF w w' → PSF x x' → PSF z z' → PSF (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z' ▲ w' ▲ x')
theorem PSF.refl (t : TreeTerm) : PSF t t := by
  induction t with
  | node => exact .node
  | app _ _ a b => exact .app a b
def dSF : TreeTerm → TreeTerm
  | .app (.app (.app .node (.app .node x)) y) z => (dSF y ▲ dSF z) ▲ (dSF x ▲ dSF z)
  | .app (.app (.app .node (.app (.app .node w) x)) _) z => dSF z ▲ dSF w ▲ dSF x
  | .app f a => dSF f ▲ dSF a
  | .node => .node
theorem tSF : ∀ {t u : TreeTerm}, PSF t u → PSF u (dSF t)
  | .node, _, .node => .node
  | .app (.app (.app .node (.app .node _)) _) _, _, .redStem hx hy hz =>
    .app (.app (tSF hy) (tSF hz)) (.app (tSF hx) (tSF hz))
  | .app (.app (.app .node (.app (.app .node _) _)) _) _, _, .redFork _ hw hx hz =>
    .app (.app (tSF hz) (tSF hw)) (tSF hx)
  | .app (.app (.app .node (.app .node _)) _) _, _, .app (.app (.app .node (.app .node hx)) hy) hz =>
    .redStem (tSF hx) (tSF hy) (tSF hz)
  | .app (.app (.app .node (.app (.app .node _) _)) _) _, _,
      .app (.app (.app .node (.app (.app .node hw) hx)) _) hz => .redFork _ (tSF hw) (tSF hx) (tSF hz)
  | .app .node _, _, .app .node ha => .app .node (tSF ha)
  | .app (.app .node _) _, _, .app (.app .node hx) hy => .app (.app .node (tSF hx)) (tSF hy)
  | .app (.app (.app .node .node) _) _, _, .app hf hz => .app (tSF hf) (tSF hz)
  | .app (.app (.app .node (.app (.app (.app _ _) _) _)) _) _, _, .app hf hz => .app (tSF hf) (tSF hz)
  | .app (.app (.app (.app _ _) _) _) _, _, .app hf hz => .app (tSF hf) (tSF hz)
theorem stepSF_confluent {t u v : TreeTerm} (h1 : Steps StepSF t u) (h2 : Steps StepSF t v) :
    ∃ w, Steps StepSF u w ∧ Steps StepSF v w := by
  refine confl (P := PSF) dSF (fun _ _ h => tSF h) ?_ ?_ h1 h2
  · intro t u h
    induction h with
    | stem x y z => exact .redStem (.refl x) (.refl y) (.refl z)
    | fork w x y z => exact .redFork y (.refl w) (.refl x) (.refl z)
    | appL a _ ih => exact .app ih (.refl a)
    | appR f _ ih => exact .app (.refl f) ih
  · have A := @Steps.app StepSF (fun _ _ a h => .appL a h) (fun f _ _ h => .appR f h)
    intro t u h
    induction h with
    | node => exact .refl _
    | app _ _ a b => exact A a b
    | redStem _ _ _ a b c => exact .step (.stem _ _ _) (A (A b c) (A a c))
    | redFork y _ _ _ a b c => exact .step (.fork _ _ y _) (A (A c a) b)
#print axioms stepLF_confluent
#print axioms stepSF_confluent

/-- ΔΔΔΔ has no step in the kernel-free calculus and is not a program. -/
theorem stuck : (∀ u, ¬ StepSF (Δ ▲ Δ ▲ Δ ▲ Δ) u) ∧ ¬ TreeNorm (Δ ▲ Δ ▲ Δ ▲ Δ) := by
  constructor
  · intro u h
    cases h with
    | appL _ h => cases h with
      | appL _ h => cases h with
        | appL _ h => cases h
        | appR _ h => cases h
      | appR _ h => cases h
    | appR _ h => cases h
  · intro h; cases h
#print axioms stuck
end T1Confluence
