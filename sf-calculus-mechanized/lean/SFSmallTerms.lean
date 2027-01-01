/-
The SF-calculus, mechanized: Lean proofs outside the modules (status (ii)) and evaluations
(status (iii)) for the section "Small terms without a normal form".
Run with `lake env lean SFSmallTerms.lean` from a built lean-ski at 55ff814.  Not part of lean-ski.
-/
import Ski.SFExactPhase
import Ski.SmallestDivergent
open SFReify SFConfluence SFBasis SFTreeThresholds SFAtlas7 SFExactPhase
set_option autoImplicit false
namespace SFSmallTerms

/-! ## The two seven-leaf terms -/

/-- The two terms of Theorem 8(2) are different, so exactly two terms with seven leaves are
not strongly normalizing. -/
theorem sf7_ne_sf7_b : sf7 ≠ sf7_b := by decide

/-- The embedding of pure-S terms sends the two terms, and the parts `A`, `B` of the head
normal form of the first, to the terms of `Ski/SmallestDivergent.lean`. -/
theorem sf7_image : sfToSki sf7 = SmallestDivergent.W := rfl
theorem sf7A_image : sfToSki sf7A = SmallestDivergent.A := rfl
theorem sf7B_image : sfToSki sf7B = SmallestDivergent.B := rfl
theorem sf7_b_image :
    sfToSki sf7_b = Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S ⬝ Term.S ⬝ Term.S ⬝ Term.S := rfl

-- Through seven leaves, strong normalization under the S rule alone is strong normalization.
theorem sOnlySN_iff_SN_le_7 {t : SFTerm} (h : sfSize t ≤ 7) : SOnlySN t ↔ SFSN t :=
  ⟨fun hs => (sf_le_7_wn_iff_sn h).1 (min_f_essential_div_8.1 t h hs), sfSN_to_sOnlySN⟩

/-! ## The eight-leaf term `D = S (S S F) F (S S S)` and its run -/

/-- `g = F (S S S)`. -/
def g : SFTerm := .F ⋆ (.S ⋆ .S ⋆ .S)
def ss : SFTerm := .S ⋆ .S

def D0 : SFTerm := fDiv8
def D1 : SFTerm := .S ⋆ .S ⋆ .F ⋆ (.S ⋆ .S ⋆ .S) ⋆ g
def D2 : SFTerm := .S ⋆ (.S ⋆ .S ⋆ .S) ⋆ g ⋆ g
def D3 : SFTerm := .S ⋆ .S ⋆ .S ⋆ g ⋆ (g ⋆ g)
def D4 : SFTerm := .S ⋆ g ⋆ (.S ⋆ g) ⋆ (g ⋆ g)
def D5 : SFTerm := g ⋆ (g ⋆ g) ⋆ (.S ⋆ g ⋆ (g ⋆ g))
def D6 : SFTerm := .S ⋆ g ⋆ (g ⋆ g) ⋆ ss ⋆ .S
def D7 : SFTerm := g ⋆ ss ⋆ (g ⋆ g ⋆ ss) ⋆ .S
def D8 : SFTerm := g ⋆ g ⋆ ss ⋆ ss ⋆ .S ⋆ .S
def D9 : SFTerm := fDiv8_pureS9

-- The terms `D0, …, D9` are the leftmost-outermost run of the module (`fDiv8_lo9`).
theorem run_is_lo : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map (fun n => loStepSFCalcN n fDiv8) =
    [D0, D1, D2, D3, D4, D5, D6, D7, D8, D9].map some := by decide +kernel

-- Six steps use the S rule.
theorem step1 : StepSOnly D0 D1 := .S _ _ _
theorem step2 : StepSOnly D1 D2 := .appL _ (.S _ _ _)
theorem step3 : StepSOnly D2 D3 := .S _ _ _
theorem step4 : StepSOnly D3 D4 := .appL _ (.S _ _ _)
theorem step5 : StepSOnly D4 D5 := .S _ _ _
theorem step7 : StepSOnly D6 D7 := .appL _ (.S _ _ _)

-- Three steps use the F rule on the compound `S S S`, with parts `S S` and `S`.
theorem step6 : StepFOnly D5 D6 := .F_comp _ _ (.S2 _ _)
theorem step8 : StepFOnly D7 D8 := .appL _ (.F_comp _ _ (.S2 _ _))
theorem step9 : StepFOnly D8 D9 := .appL _ (.appL _ (.appL _ (.F_comp _ _ (.S2 _ _))))

-- The last term contains no `F`, and its image reduces to no term `S`, `S a`, `S a b`.
theorem D9_pureS : PureS_SF D9 := fDiv8_pureS9_pureS
theorem D9_image : sfToSki D9 =
    Term.S ⬝ Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S ⬝ (Term.S ⬝ Term.S) ⬝ Term.S ⬝ Term.S := rfl
theorem D9_no_hnf : ¬ HnfS.HasHnf (sfToSki D9) :=
  HnfS.no_hnf_of_bot (pureS_SF_to_pureS D9_pureS) fDiv8_pureS9_fold_36

/-- `D` under the S rule alone: it stops after the five S steps above, at `D5`, which has no
step of the S rule. -/
theorem D5_sOnly_normal : allStepsSOnly D5 = [] := by decide +kernel
theorem D5_no_S_step : ∀ u, ¬ StepSOnly D5 u := by
  intro u h
  have hm := allStepsSOnly_complete h
  rw [D5_sOnly_normal] at hm; cases hm

/-! ## Another eight-leaf term in which `F` occurs and which has no normal form: `F W`

Unlike `D`, it is not strongly normalizing under the S rule alone. -/

theorem FW_size : sfSize (.F ⋆ sf7) = 8 := rfl
theorem FW_not_pureS : ¬ PureS_SF (.F ⋆ sf7) := fun h => h.1
theorem FW_not_WN : ¬ SFWN (.F ⋆ sf7) := by
  have key : ∀ t M, SFSteps t M → ∀ a, t = .F ⋆ a → ∃ b, M = .F ⋆ b ∧ SFSteps a b := by
    intro t M h
    induction h with
    | refl => intro a e; exact ⟨a, e, .refl a⟩
    | step h1 _ ih =>
      intro a e; subst e
      cases h1 with
      | appL _ h2 => cases h2
      | appR _ h2 => obtain ⟨b, e, hb⟩ := ih _ rfl; exact ⟨b, e, .step h2 hb⟩
  rintro ⟨M, hM, hn⟩
  obtain ⟨b, rfl, hb⟩ := key _ _ hM _ rfl
  cases hn with
  | F1 hx => exact sf7_not_SFWN ⟨b, hb, hx⟩
theorem sOnlySN_appR {f a : SFTerm} (h : SOnlySN (f ⋆ a)) : SOnlySN a := by
  generalize heq : f ⋆ a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Acc.intro a fun a' ha' => ih (f ⋆ a') (.appR f ha') rfl
theorem FW_not_SOnlySN : ¬ SOnlySN (.F ⋆ sf7) := fun h => sf7_not_SOnlySN (sOnlySN_appR h)

/-! ## Jay and Given-Wilson's Ω -/

-- `omegaSF22` is `(S I I)(S I I)` with `K = F F` and `I = S K K`.
theorem omega_is_SII_SII : omegaSF22 = (.S ⋆ I_sf ⋆ I_sf) ⋆ (.S ⋆ I_sf ⋆ I_sf) := rfl
theorem I_is_SKK : I_sf = .S ⋆ K_sf ⋆ K_sf := rfl
theorem K_is_FF : K_sf = .F ⋆ .F := rfl

/-! ## The hypothesis of the head-position lemma is on the whole term

`K M S M` with `M = S I I`: the head redex `K M S` has contractum `M` and erased argument `S`,
both strongly normalizing, and the whole term reduces to `M M = Ω`. -/

theorem M_SN : SFSN SFAtlas7.M_sf := snPerpSFCalc_sound 6 _ (by decide +kernel)
theorem KMSM_step : SFStep (K_sf ⋆ SFAtlas7.M_sf ⋆ .S ⋆ SFAtlas7.M_sf) omegaSF22 := .appL _ (.F_atom _ _ .F)
theorem KMSM_not_SN : ¬ SFSN (K_sf ⋆ SFAtlas7.M_sf ⋆ .S ⋆ SFAtlas7.M_sf) :=
  fun h => omegaSF22_not_SFSN (h.inv KMSM_step)

/-! ## A ten-leaf term with a normal form that is not strongly normalizing -/

theorem KSW_size : sfSize (K_sf ⋆ .S ⋆ sf7) = 10 := rfl
theorem KSW_WN : SFWN (K_sf ⋆ .S ⋆ sf7) := ⟨.S, .single (.F_atom .S sf7 .F), .S⟩
theorem KSW_not_SN : ¬ SFSN (K_sf ⋆ .S ⋆ sf7) := fun h => sf7_not_SFSN (sfSN_appR h)

#print axioms sf7_ne_sf7_b
#print axioms sf7_image
#print axioms sf7A_image
#print axioms sf7B_image
#print axioms sf7_b_image
#print axioms sOnlySN_iff_SN_le_7
#print axioms run_is_lo
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step7
#print axioms step6
#print axioms step8
#print axioms step9
#print axioms D9_pureS
#print axioms D9_image
#print axioms D9_no_hnf
#print axioms D5_sOnly_normal
#print axioms D5_no_S_step
#print axioms FW_size
#print axioms FW_not_pureS
#print axioms FW_not_WN
#print axioms FW_not_SOnlySN
#print axioms omega_is_SII_SII
#print axioms I_is_SKK
#print axioms K_is_FF
#print axioms M_SN
#print axioms KMSM_step
#print axioms KMSM_not_SN
#print axioms KSW_size
#print axioms KSW_WN
#print axioms KSW_not_SN

/-! ## Evaluations (status (iii)) -/

-- Lengths of the lists `enumSF n`, n = 1..8.
#eval (List.range 9).tail.map fun n => (enumSF n).length
-- Sums through six and through seven leaves.
#eval (((List.range 7).tail.map fun n => (enumSF n).length).foldl (· + ·) 0,
       ((List.range 8).tail.map fun n => (enumSF n).length).foldl (· + ·) 0)
-- Leaves of the ten terms of the run of `D`.
#eval [D0, D1, D2, D3, D4, D5, D6, D7, D8, D9].map sfSize
-- Leaves of Ω, of `M = S I I`, of `I`.
#eval (sfSize omegaSF22, sfSize SFAtlas7.M_sf, sfSize I_sf)
-- Leaves of the head normal form `S A B` of the first seven-leaf term, of `A` and of `B`.
#eval (sfSize (.S ⋆ sf7A ⋆ sf7B), sfSize sf7A, sfSize sf7B)

end SFSmallTerms
