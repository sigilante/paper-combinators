/-
T2, Lean proofs and evaluations outside the modules: the chains 4 4 4 and 5 5 5 without the fork rule.
Run with `lake env lean T2Chains555.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.SFTreeThresholds
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFTreeThresholds
set_option autoImplicit false
abbrev n5 : TreeTerm := Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))))
abbrev n4 : TreeTerm := Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ)))
example : devLSN 2 ls12_c = n5 ▲ n5 ▲ n5 := by decide
theorem t555 : ¬ StepLSSN (n5 ▲ n5 ▲ n5) := by
  intro h
  have h10 := stepLSSN_of_stepsLS h (stepsLS_devLSN 10 (n5 ▲ n5 ▲ n5))
  exact H_ls_F_not_LS_SN 0 (stepLSSN_of_contains h10 (by decide +kernel))
theorem t444 : StepLSSN (n4 ▲ n4 ▲ n4) := by
  have h := omega11_a_LS_SN
  have s1 : StepLS omega11_a (Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))) ▲ n4) := .stem Δ _ _
  have s2 : StepLS (Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ (Δ ▲ (Δ ▲ (Δ ▲ Δ))) ▲ n4) (n4 ▲ n4 ▲ n4) := .appL n4 (.stem Δ Δ _)
  exact (h.inv s1).inv s2
-- Jay's omega omega returns to itself by stem and kernel steps only
theorem ww_LS : StepsLSPlus omega24 omega24 :=
  .step (.stem I_t I_t M_cycle)
  (.step (.appL (I_t ▲ M_cycle) (.stem Δ (Δ ▲ Δ) M_cycle))
  (.step (.appL (I_t ▲ M_cycle) (.leaf M_cycle (Δ ▲ M_cycle)))
  (.step (.appR M_cycle (.stem Δ (Δ ▲ Δ) M_cycle))
  (.single (.appR M_cycle (.leaf M_cycle (Δ ▲ M_cycle)))))))
theorem ww_not_LS_SN : ¬ StepLSSN omega24 := by
  intro h
  have hp : ∀ t, StepLSSN t → Acc (fun u t => StepsLSPlus t u) t := by
    intro t h
    induction h with
    | intro t _ ih =>
      refine Acc.intro t fun u hu => ?_
      cases hu with
      | single h1 => exact ih u h1
      | step h1 hr => exact (ih _ h1).inv hr
  have haux : ∀ t, Acc (fun u t => StepsLSPlus t u) t → ¬ StepsLSPlus t t := by
    intro t ht; induction ht with
    | intro t _ ih => intro hc; exact ih t hc hc
  exact haux _ (hp _ h) ww_LS
#print axioms t555
#print axioms t444
#print axioms ww_not_LS_SN
