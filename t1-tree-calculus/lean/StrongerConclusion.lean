/-
T1, status (ii): under the hypotheses of the head-cycle criterion every reduct of t has at least
three branches at the root; in particular every reduct of T11 = omega11_a.
Run with `lake env lean StrongerConclusion.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.TreeDynamics
open TreeCalc TreeIntensional TreeDynamics
set_option autoImplicit false
namespace T1Stronger
theorem step_small {t u : TreeTerm} (h : TreeStep t u) : spineLen t ≤ 2 → spineLen u = spineLen t := by
  induction h with
  | leaf => intro h; simp [spineLen] at h
  | stem => intro h; simp [spineLen] at h
  | fork => intro h; simp [spineLen] at h
  | appL a _ ih => intro h; simp only [spineLen] at h ⊢; rw [ih (by omega)]
  | appR f _ _ => intro _; rfl
theorem steps_small {t u : TreeTerm} (h : TreeSteps t u) : spineLen t ≤ 2 → spineLen u ≤ 2 := by
  induction h with
  | refl => exact id
  | step s _ ih => intro h; exact ih (by rw [step_small s h]; exact h)
theorem steps_devN (k : Nat) (t : TreeTerm) : TreeSteps t (treedevN k t) := by
  induction k generalizing t with
  | zero => exact .refl _
  | succ k ih => exact (treeSteps_of_par (treePar_dev (.refl t))).trans (ih _)
theorem head_cycle_strong {t h : TreeTerm} {s0 P : Nat} {initArgs extra : List TreeTerm}
    (hP : P ≥ 1) (hinit : treedevN s0 t = appList h initArgs)
    (hcyc : treedevN P h = appList h extra)
    (hge3 : ∀ i, i < P → spineLen (treedevN i h) ≥ 3) {u : TreeTerm} (hu : TreeSteps t u) :
    spineLen u ≥ 3 := by
  have hiter : ∀ q : Nat, ∀ args : List TreeTerm,
      ∃ args' : List TreeTerm, treedevN (P * q) (appList h args) = appList h args' := by
    intro q
    induction q with
    | zero => intro args; exact ⟨args, by simp [treedevN]⟩
    | succ q ih =>
      intro args
      rw [Nat.mul_succ, treedevN_add]
      obtain ⟨args1, h1⟩ := ih args
      rw [h1, treedevN_appList_of_ge3 P h hge3 args1, hcyc, ← appList_append]
      exact ⟨extra ++ args1.map (treedevN P), rfl⟩
  have hge3_all : ∀ n : Nat, spineLen (treedevN n (appList h initArgs)) ≥ 3 := by
    intro n
    have hdiv : P * (n / P) + n % P = n := Nat.div_add_mod n P
    rw [← hdiv, treedevN_add]
    obtain ⟨args', hq⟩ := hiter (n / P) initArgs
    rw [hq]
    have hmod : n % P < P := Nat.mod_lt n (by omega)
    rw [treedevN_appList_of_ge3 (n % P) h (fun i hi => hge3 i (Nat.lt_trans hi hmod)) args', spineLen_appList]
    have hr := hge3 (n % P) hmod
    omega
  obtain ⟨n, hn⟩ := treePars_to_treedevN (treePars_of_steps hu)
  have h1 : TreeSteps u (treedevN s0 (treedevN n t)) := (treeSteps_of_pars hn).trans (steps_devN s0 _)
  rw [← treedevN_add, Nat.add_comm, treedevN_add, hinit] at h1
  have h3 := hge3_all n
  cases Nat.lt_or_ge (spineLen u) 3 with
  | inr h => exact h
  | inl h => have := steps_small h1 (by omega); omega
theorem T11_no_factorable_reduct {u : TreeTerm} (hu : TreeSteps omega11_a u) : spineLen u ≥ 3 :=
  head_cycle_strong (by omega) omega11_a_init_eq omega11_a_cycle_eq (allSpineGe3_sound omega11_a_cycle_ge3) hu
#print axioms T11_no_factorable_reduct

#print axioms head_cycle_strong
end T1Stronger
