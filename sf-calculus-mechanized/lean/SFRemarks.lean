/-
The SF-calculus, mechanized: Lean proofs outside the modules (status (ii)) and evaluations
(status (iii)) for the remarks of the section "The calculus and its normal terms".
Run with `lake env lean SFRemarks.lean` from a built lean-ski at 55ff814.  Not part of lean-ski.
-/
import Ski.SFNonEmbed
open Term Lam Conv SFReify SFConfluence SFBasis SFNonEmbed
set_option autoImplicit false
namespace SFRemarks

/-! ## After Proposition 5': `Θ quote` is not normal -/

theorem theta_quote_not_normal : ¬ SFNorm (Theta_sf ⋆ quoteSF) := by intro h; cases h

/-! ## After Proposition 6: `I` and `S K K` are not convertible, and have the same translation -/

theorem I_normal : ∀ u, ¬ WStep Term.I u := by intro u h; cases h
theorem SKK_normal : ∀ u, ¬ WStep (Term.S ⬝ .K ⬝ .K) u := by
  intro u h
  cases h with
  | left _ h => cases h with
    | left _ h => cases h
    | right _ h => cases h
  | right _ h => cases h
theorem SKS_normal : ∀ u, ¬ WStep (Term.S ⬝ .K ⬝ .S) u := by
  intro u h
  cases h with
  | left _ h => cases h with
    | left _ h => cases h
    | right _ h => cases h
  | right _ h => cases h
theorem I_not_conv_SKK : ¬ Convertible Term.I (Term.S ⬝ .K ⬝ .K) := by
  intro h
  obtain ⟨w, h1, h2⟩ := conv_iff_join.1 h
  have e1 : w = Term.I := by cases h1 with | refl => rfl | step s _ => exact absurd s (I_normal _)
  have e2 : w = Term.S ⬝ .K ⬝ .K := by
    cases h2 with | refl => rfl | step s _ => exact absurd s (SKK_normal _)
  rw [e1] at e2; cases e2
theorem trSKI_I_eq : trSKI Term.I = trSKI (Term.S ⬝ .K ⬝ .K) := rfl

/-! ## After Theorem 7 -/

/-- `S K S` and `S K K` are not convertible over `S`, `K`, `I`: the condition on `r₁`, `r₂` in
part (1) cannot be dropped, since `D = I` sends the two terms to themselves. -/
theorem SKS_not_conv_SKK : ¬ Convertible (Term.S ⬝ .K ⬝ .S) (Term.S ⬝ .K ⬝ .K) := by
  intro h
  obtain ⟨w, h1, h2⟩ := conv_iff_join.1 h
  have e1 : w = Term.S ⬝ .K ⬝ .S := by
    cases h1 with | refl => rfl | step s _ => exact absurd s (SKS_normal _)
  have e2 : w = Term.S ⬝ .K ⬝ .K := by
    cases h2 with | refl => rfl | step s _ => exact absurd s (SKK_normal _)
  rw [e1] at e2; cases e2

/-- The results `K`, `K I` are a case of part (1). -/
theorem trKI_steps : LSteps (tr (Term.K ⬝ .I)) (lam (lam (var 0))) :=
  .single (LStep.beta (lam (var 1)) trI)
theorem trKI_normal : LNormal (lam (lam (var 0))) := by
  intro u h
  cases h with
  | lam h => cases h with
    | lam h => cases h
theorem K_KI_case : ¬ ∃ D : Term, Convertible (D ⬝ (.S ⬝ .K ⬝ .S)) .K ∧
    Convertible (D ⬝ (.S ⬝ .K ⬝ .K)) (.K ⬝ .I) :=
  no_disc_SKS_SKK_in_SKI (.refl _) tr_K_normal trKI_steps trKI_normal (by decide)


/-! ## The quotation has a normal form

Every quotation `astSF M` reduces to a normal term of one of three shapes:
`S (K K) K`, `K K`, or `K (K (S (S I (K q)) (K r)))` with `q`, `r` of these shapes. -/

def nq : SFTerm → SFTerm
  | .S => .S ⋆ (K_sf ⋆ K_sf) ⋆ K_sf
  | .F => K_sf ⋆ K_sf
  | .app f a => K_sf ⋆ (K_sf ⋆ (.S ⋆ (.S ⋆ I_sf ⋆ (K_sf ⋆ nq f)) ⋆ (K_sf ⋆ nq a)))
theorem K_norm : SFNorm K_sf := .F1 .F
theorem I_norm : SFNorm I_sf := .S2 K_norm K_norm
theorem nq_norm : ∀ M, SFNorm (nq M)
  | .S => .S2 (.F2 .F K_norm) K_norm
  | .F => .F2 .F K_norm
  | .app f a =>
      .F2 .F (.F2 .F (.S2 (.S2 I_norm (.F2 .F (nq_norm f))) (.F2 .F (nq_norm a))))
theorem C_nf (x y : SFTerm) : SFSteps (C_sf ⋆ x ⋆ y) (.S ⋆ x ⋆ (K_sf ⋆ y)) := by
  have h1 : SFSteps (C_sf ⋆ x) (B_sf ⋆ B_sf ⋆ .S ⋆ x ⋆ (K_sf ⋆ K_sf ⋆ x)) := .single (.S _ _ _)
  have h2 : SFSteps (B_sf ⋆ B_sf ⋆ .S ⋆ x) (B_sf ⋆ (.S ⋆ x)) := B_sf_steps _ _ _
  have h3 : SFSteps (K_sf ⋆ K_sf ⋆ x) K_sf := K_sf_steps _ _
  have h4 := (SFSteps.appL y (h1.trans (SFSteps.app h2 h3)))
  exact h4.trans (B_sf_steps _ _ _)
theorem nq_steps : ∀ M, SFSteps (astSF M) (nq M)
  | .S => by
      have a : SFSteps (B_sf ⋆ K_sf) ((K_sf ⋆ .S ⋆ K_sf) ⋆ (K_sf ⋆ K_sf)) := .single (.S _ _ _)
      exact SFSteps.appL K_sf (a.trans (SFSteps.appL _ (K_sf_steps _ _)))
  | .F => .refl _
  | .app f a => by
      refine SFSteps.appR _ (SFSteps.appR _ ((C_nf _ _).trans ?_))
      refine SFSteps.app (SFSteps.appR _ ((C_nf _ _).trans ?_)) (SFSteps.appR _ (nq_steps a))
      exact SFSteps.appR _ (SFSteps.appR _ (nq_steps f))
/-- The unquoter also acts on the normal form of a quotation. -/
theorem evalSF_nq (M : SFTerm) : SFConv (evalSF ⋆ nq M) M :=
  .trans (.symm (sfconv_of_sfsteps (SFSteps.appR _ (nq_steps M)))) (sfconv_of_sfsteps (evalSF_spec M))
#print axioms nq_norm
#print axioms nq_steps
#print axioms evalSF_nq
#print axioms _root_.sf_no_quote_all
#check @_root_.sf_no_quote_all

#print axioms theta_quote_not_normal
#print axioms I_not_conv_SKK
#print axioms trSKI_I_eq
#print axioms SKS_not_conv_SKK
#print axioms K_KI_case

/-! ## Evaluations (status (iii)): numbers of leaves -/

-- the terms of Proposition 2'(1) that reduce to F and to S; those of part (2) that reduce to S and to F
#eval (sfSize eF2, sfSize eS2, sfSize eS3, sfSize eF3)
-- size, case, eval, and the quotation of the eight-fold application of S
#eval (sfSize sizeSF, sfSize caseSF, sfSize evalSF,
       sfSize (astSF (.S ⋆ .S ⋆ .S ⋆ .S ⋆ .S ⋆ .S ⋆ .S ⋆ .S)))
-- |S K S| and |S K K| with K = F F
#eval (sfSize (.S ⋆ K_sf ⋆ .S), sfSize (.S ⋆ K_sf ⋆ K_sf))

end SFRemarks
