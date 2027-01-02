/-
T2, Lean proofs and evaluations outside the modules: Remark 14.
Run with `lake env lean T2KernelFreeIrreducible.lean` from a built lean-ski at 4a2b9a9.  Not part of lean-ski.
-/
import Ski.SFTreeThresholds
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFTreeThresholds
set_option autoImplicit false
def devSF : TreeTerm → TreeTerm
  | .app (.app (.app .node (.app .node x)) y) z => (devSF y ▲ devSF z) ▲ (devSF x ▲ devSF z)
  | .app (.app (.app .node (.app (.app .node w) x)) _) z => devSF z ▲ devSF w ▲ devSF x
  | .app f a => devSF f ▲ devSF a
  | .node => .node
def itSF : Nat → TreeTerm → TreeTerm | 0, t => t | n+1, t => itSF n (devSF t)
inductive ParSF : TreeTerm → TreeTerm → Prop
  | node : ParSF Δ Δ
  | app {f f' a a' : TreeTerm} : ParSF f f' → ParSF a a' → ParSF (f ▲ a) (f' ▲ a')
  | redStem {x x' y y' z z' : TreeTerm} : ParSF x x' → ParSF y y' → ParSF z z' →
      ParSF (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y' ▲ z') ▲ (x' ▲ z'))
  | redFork {w w' x x' z z' : TreeTerm} (y : TreeTerm) : ParSF w w' → ParSF x x' → ParSF z z' →
      ParSF (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z' ▲ w' ▲ x')
theorem parSF_dev : ∀ {t u : TreeTerm}, ParSF t u → ParSF u (devSF t)
  | .node, _, .node => .node
  | .app (.app (.app .node (.app .node x)) y) z, _, .redStem hx hy hz =>
    .app (.app (@parSF_dev y _ hy) (@parSF_dev z _ hz)) (.app (@parSF_dev x _ hx) (@parSF_dev z _ hz))
  | .app (.app (.app .node (.app (.app .node w) x)) _) z, _, .redFork _ hw hx hz =>
    .app (.app (@parSF_dev z _ hz) (@parSF_dev w _ hw)) (@parSF_dev x _ hx)
  | .app (.app (.app .node (.app .node x)) y) z, _, .app (.app (.app .node (.app .node hx)) hy) hz =>
    .redStem (@parSF_dev x _ hx) (@parSF_dev y _ hy) (@parSF_dev z _ hz)
  | .app (.app (.app .node (.app (.app .node w) x)) _) z, _, .app (.app (.app .node (.app (.app .node hw) hx)) _) hz =>
    .redFork _ (@parSF_dev w _ hw) (@parSF_dev x _ hx) (@parSF_dev z _ hz)
  | .app .node a, _, .app .node ha => .app .node (@parSF_dev a _ ha)
  | .app (.app .node x) y, _, .app hf hy => .app (@parSF_dev _ _ hf) (@parSF_dev y _ hy)
  | .app (.app (.app .node .node) _) z, _, .app hf hz => .app (@parSF_dev _ _ hf) (@parSF_dev z _ hz)
  | .app (.app (.app .node (.app (.app (.app _ _) _) _)) _) z, _, .app hf hz =>
    .app (@parSF_dev _ _ hf) (@parSF_dev z _ hz)
  | .app (.app (.app (.app _ _) _) _) z, _, .app hf hz => .app (@parSF_dev _ _ hf) (@parSF_dev z _ hz)
#print axioms parSF_dev
theorem ParSF.rfl' (t : TreeTerm) : ParSF t t := by
  induction t with
  | node => exact .node
  | app f a hf ha => exact .app hf ha
theorem par_of_step {t u : TreeTerm} (h : StepSF t u) : ParSF t u := by
  induction h with
  | stem x y z => exact .redStem (.rfl' _) (.rfl' _) (.rfl' _)
  | fork w x y z => exact .redFork _ (.rfl' _) (.rfl' _) (.rfl' _)
  | appL a _ ih => exact .app ih (.rfl' _)
  | appR f _ ih => exact .app (.rfl' _) ih
def Irr (t : TreeTerm) : Prop := ∀ u, ¬ StepSF t u
theorem steps_of_par {t u : TreeTerm} (h : ParSF t u) : StepsSF t u := by
  induction h with
  | node => exact .refl _
  | app _ _ h1 h2 => exact stepsSF_app h1 h2
  | redStem _ _ _ hx hy hz =>
    exact stepsSF_trans (stepsSF_app (stepsSF_app (stepsSF_appR Δ (stepsSF_appR Δ hx)) hy) hz) (.step (.stem _ _ _) (.refl _))
  | redFork y _ _ _ hw hx hz =>
    exact stepsSF_trans (stepsSF_app (stepsSF_appL y (stepsSF_appR Δ (stepsSF_app (stepsSF_appR Δ hw) hx))) hz) (.step (.fork _ _ _ _) (.refl _))
theorem irr_eq {M u : TreeTerm} (hM : Irr M) (h : StepsSF M u) : u = M := by
  cases h with
  | refl => rfl
  | step h _ => exact absurd h (hM _)
/-- if t reaches irreducible M, so does every reduct of t -/
theorem parstrip2 {t M : TreeTerm} (hM : Irr M) (h : StepsSF t M) : ∀ {u}, ParSF t u → StepsSF u M := by
  induction h with
  | refl => intro u hp; have := irr_eq hM (steps_of_par hp); subst this; exact .refl _
  | step h1 _ ih =>
    intro u hp
    exact stepsSF_trans (steps_of_par (parSF_dev hp)) (ih hM (parSF_dev (par_of_step h1)))
theorem strip {t M u : TreeTerm} (hM : Irr M) (h : StepsSF t M) (hu : StepsSF t u) : StepsSF u M := by
  induction hu with
  | refl => exact h
  | step h1 _ ih => exact ih (parstrip2 hM h (par_of_step h1))
theorem dead_inv {f a u : TreeTerm} (hd : headDeadSF f = true) (h : StepsSF (f ▲ a) u) :
    ∃ f' a', u = f' ▲ a' ∧ StepsSF f f' ∧ StepsSF a a' := by
  generalize heq : f ▲ a = t at h
  induction h generalizing f a with
  | refl => subst heq; exact ⟨f, a, rfl, .refl _, .refl _⟩
  | step h1 _ ih =>
    subst heq
    have hsp := headDeadSF_spineLen_ge3 f hd
    cases h1 with
    | stem _ _ _ => simp [spineLen] at hsp
    | fork _ _ _ _ => simp [spineLen] at hsp
    | appL _ h => obtain ⟨f', a', e, h2, h3⟩ := ih (headDeadSF_preserves hd h) rfl; exact ⟨f', a', e, .step h h2, h3⟩
    | appR _ h => obtain ⟨f', a', e, h2, h3⟩ := ih hd rfl; exact ⟨f', a', e, h2, .step h h3⟩
theorem irrL {f a : TreeTerm} (h : Irr (f ▲ a)) : Irr f := fun _ hu => h _ (.appL a hu)
theorem irrR {f a : TreeTerm} (h : Irr (f ▲ a)) : Irr a := fun _ hu => h _ (.appR f hu)
theorem plus_steps {t u : TreeTerm} (h : StepsSFPlus t u) : StepsSF t u := by
  induction h with
  | single h => exact .step h (.refl _)
  | step h _ ih => exact .step h ih
theorem C_norm : TreeNorm sfCoreC := isTreeNormB_sound _ (by decide)
theorem s22_no_irr : ¬ ∃ M, StepsSF s22 M ∧ Irr M := by
  rintro ⟨M, h, hM⟩
  have h1 : StepsSF (c13 ▲ s22) M := strip hM h (plus_steps s22_self_embed_SF)
  have h2 : StepsSF (c13 ▲ s22) (c13 ▲ M) := stepsSF_appR c13 h
  have h3 : StepsSF (c13 ▲ M) M := strip hM h1 h2
  have hi : Irr (c13 ▲ M) := by
    intro u hu
    cases hu with
    | appR _ h => exact hM _ h
    | appL _ h => cases h with
      | appL _ h => cases h
      | appR _ h => exact (treeNorm_iff_normal _).mp C_norm _ (stepSF_to_treeStep h)
  have := congrArg treeSize (irr_eq hi h3)
  have hp := treeSize_pos c13
  simp only [treeSize] at this; omega
def b (i : Nat) : TreeTerm := (splitSpineAux (treedevSFN 16 sf12) []).getD i Δ

theorem d16' : ∃ f p q, headDeadSF f = true ∧ treedevSFN 16 sf12 = f ▲ s22 ▲ p ▲ q := by
  refine ⟨((splitSpine 3 (treedevSFN 16 sf12)).1 |> fun f => match f with | .app .node x => .app .node x | x => x), b 4, b 5, ?_⟩
  decide +kernel
/-- the 12-node tree reaches no irreducible tree in the kernel-free calculus -/
theorem sf12_no_irr : ¬ ∃ M, StepsSF sf12 M ∧ Irr M := by
  rintro ⟨M, h, hM⟩
  have h16 := strip hM h (stepsSF_treedevSFN 16 sf12)
  obtain ⟨f, p, q, hd, e⟩ := d16'
  rw [e] at h16
  have d1 : headDeadSF (f ▲ s22) = true := by rw [headDeadSF_app_of_ge3 (headDeadSF_spineLen_ge3 _ hd)]; exact hd
  have d2 : headDeadSF (f ▲ s22 ▲ p) = true := by rw [headDeadSF_app_of_ge3 (headDeadSF_spineLen_ge3 _ d1)]; exact d1
  obtain ⟨g1, a1, e1, r1, _⟩ := dead_inv d2 h16
  obtain ⟨g2, a2, e2, r2, _⟩ := dead_inv d1 r1
  obtain ⟨g3, a3, e3, _, r3⟩ := dead_inv hd r2
  subst e1 e2 e3
  exact s22_no_irr ⟨a3, r3, irrR (irrL (irrL hM))⟩
#print axioms s22_no_irr
#print axioms sf12_no_irr
