/-
T2, Lean proofs outside the modules: Section 6, the paragraph on numerical functions. The converse of `compileMu_sound` fails, and a compiled tree need not be a program.
Run with `lake env lean T2MuRecConverse.lean` from a built lean-ski at c3bae4c.  Not part of lean-ski.
-/
import Ski.TreeRepresentability
set_option autoImplicit false
open TreeCalc TreeIntensional TreeDynamics TreeRepresentability

namespace T2MuRecConverse

/-- g = mu z. succ (proj 0 (z, xs)): the minimization of a function that is never 0 has no value -/
def g : MuRec := .mu (.comp .succ [.proj 0])

theorem g_undef (xs : List Nat) : ¬ ∃ v, MuEval g xs v := by
  rintro ⟨v, h⟩; cases h with | mu _ h0 => cases h0 with | comp _ hs => cases hs

/-- so the composition of zero with g has no value at [0] -/
theorem comp_undef : ¬ ∃ v, MuEval (.comp .zero [g]) [0] v := by
  rintro ⟨v, h⟩
  cases h with
  | comp hgs _ => cases hgs with | cons hg _ => exact g_undef [0] ⟨_, hg⟩

/-- yet its compiled tree, applied to any list of numerals, reduces to the numeral 0 -/
theorem comp_tree (xs : List Nat) :
    TreeSteps (compileMu (.comp .zero [g]) ▲ listT (xs.map scottT)) (scottT 0) := by
  have h : compileMu (.comp .zero [g]) = B_t ▲ (K_t ▲ Δ) ▲ compileMuList [g] := by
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
