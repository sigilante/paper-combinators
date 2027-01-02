/-
T2, Lean proofs outside the modules: Section 6, the paragraph on numerical functions. The converse of `compileMu_sound` fails, and a compiled tree need not be a program.
Run with `lake env lean T2MuRecConverse.lean` from a built lean-ski at 4a2b9a9.  Not part of lean-ski.
-/
import Ski.TreeRepresentability
set_option autoImplicit false
open TreeCalc TreeIntensional TreeDynamics TreeRepresentability

namespace T2MuRecConverse

/-- minimization of the successor has no value at any arguments -/
theorem mu_succ_undef (xs : List Nat) : ¬ ∃ v, MuEval (.mu .succ) xs v := by
  rintro ⟨v, h⟩; cases h with | mu _ h0 => cases h0

/-- the composition of zero with it has no value at [0] -/
theorem comp_undef : ¬ ∃ v, MuEval (.comp .zero [.mu .succ]) [0] v := by
  rintro ⟨v, h⟩
  cases h with
  | comp hgs _ => cases hgs with | cons hg _ => exact mu_succ_undef [0] ⟨_, hg⟩

/-- yet its compiled tree, applied to the list of the numeral 0, reduces to the numeral 0 -/
theorem comp_tree :
    TreeSteps (compileMu (.comp .zero [.mu .succ]) ▲ listT ([0].map scottT)) (scottT 0) := by
  have h : compileMu (.comp .zero [.mu .succ]) = B_t ▲ (K_t ▲ Δ) ▲ compileMuList [.mu .succ] := by
    simp [compileMu]
  rw [h]
  exact (B_t_steps _ _ _).trans (K_t_steps _ _)

/-- the compiled tree of the successor has a step, so it is not a program -/
theorem succ_tree_not_program : ¬ TreeNorm (compileMu .succ) := by
  intro hn
  have hs : ∃ u, loStep? (compileMu .succ) = some u := by
    cases h : loStep? (compileMu .succ) with
    | some u => exact ⟨u, rfl⟩
    | none => exact absurd h (by decide)
  obtain ⟨u, hu⟩ := hs
  exact treeNorm_normal hn u (loStep?_sound hu)

/-- the numerals are the chains: n ↦ Δ^n Δ -/
example : scottT 0 = Δ ∧ scottT 1 = Δ ▲ Δ ∧ scottT 2 = Δ ▲ (Δ ▲ Δ) := ⟨rfl, rfl, rfl⟩

end T2MuRecConverse

#print axioms T2MuRecConverse.comp_undef
#print axioms T2MuRecConverse.comp_tree
#print axioms T2MuRecConverse.succ_tree_not_program
