/-
T3, Lean proofs outside the modules, and the evaluations.
  Section 3: the term zero-after-a-search has no value; its strict tree has no normal form and its tree in the
             compiler of T2 reduces to the numeral 0; compileMuStrict_iff with reduction in place of conversion;
             the fixed-point tree and wait unfolded; the tree reached where there is no value is omega24 of T2;
             the bracket abstraction unfolded.
  Section 4: the decoder program on the numeral of every number; the number 4.
  Section 5: the test for programs has a value at every number (not cited in the paper).
  Evaluations (#eval): the numbers, sizes, program tests and counts of mu quoted in the paper.
Run with `lake env lean T3Main.lean` from a built lean-ski at the commit cited in the paper.  Not part of lean-ski.
-/
import Ski.TreeProgramsNumbers
import Ski.TreeAtlas2
set_option autoImplicit false
open TreeCalc TreeIntensional TreeDynamics TreeRepresentability TreeTheorem77 TreeReductionMuRec
open TreeProgramsNumbers

namespace T3Main

/-! ### Section 3: strict and non-strict composition -/

/-- g = the least j with j + 1 = 0: a search that never ends -/
def g : MuRec := .mu (.comp .succ [.proj 0])

/-- zero after g -/
def zg : MuRec := .comp .zero [g]

theorem g_undef (xs : List Nat) : ¬ ∃ v, MuEval g xs v := by
  rintro ⟨v, h⟩; cases h with | mu _ h0 => cases h0 with | comp _ hs => cases hs

/-- zero after g has no value at any list -/
theorem zg_undef (xs : List Nat) : ¬ ∃ v, MuEval zg xs v := by
  rintro ⟨v, h⟩
  cases h with
  | comp hgs _ => cases hgs with | cons hg _ => exact g_undef xs ⟨_, hg⟩

/-- the strict tree of zero-after-g is a program and has no normal form on any list of numerals -/
theorem zg_strict (xs : List Nat) :
    TreeNorm (compileMuStrict zg) ∧ ¬ TreeWN (compileMuStrict zg ▲ listT (xs.map scottT)) :=
  ⟨compileMuStrict_norm zg, fun h => zg_undef xs ((wn_iff_defined zg xs).mp h)⟩

/-- the non-strict tree of zero-after-g reduces to the numeral 0 on every list of numerals -/
theorem zg_lazy (xs : List Nat) :
    TreeSteps (compileMu zg ▲ listT (xs.map scottT)) (scottT 0) := by
  have h : compileMu zg = B_t ▲ (K_t ▲ Δ) ▲ compileMuList [g] := by
    simp [zg, compileMu]
  rw [h]
  exact (B_t_steps _ _ _).trans (K_t_steps _ _)

/-- compileMuStrict_iff with reduction in place of conversion -/
theorem strict_iff_steps (f : MuRec) (xs : List Nat) (v : Nat) :
    TreeSteps (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v) ↔ MuEval f xs v :=
  ⟨fun h => (compileMuStrict_iff f xs v).mp (treeConv_of_steps h), compileMuStrict_sound⟩

/-- the strict tree reduces to at most one numeral -/
theorem strict_unique (f : MuRec) (xs : List Nat) (v w : Nat)
    (hv : TreeSteps (compileMuStrict f ▲ listT (xs.map scottT)) (scottT v))
    (hw : TreeSteps (compileMuStrict f ▲ listT (xs.map scottT)) (scottT w)) : v = w :=
  muEval_det ((strict_iff_steps f xs v).mp hv) ((strict_iff_steps f xs w).mp hw)

/-! ### Section 4: the recoding programs -/

/-- the decoder takes the numeral 4 to the tree numbered 4, which is not a program, and on to the leaf -/
theorem four : TreeSteps (natToProgP ▲ scottT 4) (Δ ▲ Δ ▲ Δ ▲ Δ) ∧
    TreeSteps (natToProgP ▲ scottT 4) Δ ∧ encTree Δ = 0 := by
  have h : TreeSteps (natToProgP ▲ scottT 4) (Δ ▲ Δ ▲ Δ ▲ Δ) :=
    (prog_steps evalNatT (scottT 4)).trans (evalNatT_spec (Δ ▲ Δ ▲ Δ ▲ Δ))
  exact ⟨h, h.trans (.single (.leaf Δ Δ)), rfl⟩

/-- so no program is sent to the numeral 4 by the encoder, and the decoder's value at 4 is sent back to 0 -/
theorem four_back : TreeSteps (progToNatP ▲ Δ) (scottT 0) := p125.2.2.1 Δ .leaf

/-- the decoder takes the numeral of n to the tree numbered n, for every n; so the numeral of the number of
any tree t, program or not, to t -/
theorem decoder_all (n : Nat) : TreeSteps (natToProgP ▲ scottT n) (decTree n) :=
  (prog_steps evalNatT (scottT n)).trans (evalNatT_dec n)

theorem decoder_all_tree (t : TreeTerm) : TreeSteps (natToProgP ▲ scottT (encTree t)) t :=
  (prog_steps evalNatT (scottT (encTree t))).trans (evalNatT_spec t)

/-- prog t is Jay's d{I} applied to the abstraction of t: △ (△ I) ([z]t) -/
theorem prog_unfold (t : TreeTerm) : prog t = Δ ▲ (Δ ▲ I_t) ▲ thunk t := rfl

/-- the clauses of thunk: [z]△ = K △ and [z](f a) = △ (△ [z]a) [z]f -/
theorem thunk_unfold (f a : TreeTerm) :
    thunk Δ = K_t ▲ Δ ∧ thunk (f ▲ a) = Δ ▲ (Δ ▲ thunk a) ▲ thunk f := ⟨rfl, rfl⟩

/-- wait2 f g is Jay's wait{f, g} = d{I}(d{K g}(K f)) -/
theorem wait2_unfold (f g : TreeTerm) :
    wait2 f g = Δ ▲ (Δ ▲ I_t) ▲ (Δ ▲ (Δ ▲ (K_t ▲ g)) ▲ (K_t ▲ f)) := rfl

/-- the fixed-point tree is wait{u, u} with u = d{m}(K step) -/
theorem Y2_unfold (step : TreeTerm) :
    Y2_norm step = wait2 (Δ ▲ (Δ ▲ mkWait2Self) ▲ (K_t ▲ step)) (Δ ▲ (Δ ▲ mkWait2Self) ▲ (K_t ▲ step)) := rfl

/-- the tree that never stops, inside the strict compiler, is Jay's self_apply applied to itself -/
theorem omegaSelf_unfold : omegaSelf = Δ ▲ (Δ ▲ I_t) ▲ I_t ∧ I_t = Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ) := ⟨rfl, rfl⟩

/-- and that tree is the omega24 of the second paper -/
theorem omegaSelf_is_omega24 : omegaSelf ▲ omegaSelf = TreeAtlas2.omega24 := rfl

/-! ### Section 5 -/

/-- the numbers of programs: isNormMu has the value 0 or 1 at every number -/
theorem isNorm_total (n : Nat) : MuEval isNormMu [n] 0 ∨ MuEval isNormMu [n] 1 := by
  have h := isNormMu_spec (decTree n) []
  rw [encTree_decTree] at h
  cases hb : isNormB (decTree n) <;> simp [hb] at h
  · exact .inr h
  · exact .inl h

/-- every numeral is a program whose number is not that of a fork: numerals are leaves and stems -/
theorem numeral_numbers : encTree (scottT 0) = 0 ∧ encTree (scottT 1) = 1 ∧ encTree (scottT 2) = 3 ∧
    encTree (scottT 3) = 7 := ⟨rfl, rfl, rfl, rfl⟩

/-! ### Evaluations -/

/-- numbers of small trees -/
theorem small_numbers :
    encTree Δ = 0 ∧ encTree (Δ ▲ Δ) = 1 ∧ encTree (Δ ▲ Δ ▲ Δ) = 2 ∧ encTree (Δ ▲ (Δ ▲ Δ)) = 3 ∧
    encTree (Δ ▲ Δ ▲ Δ ▲ Δ) = 4 ∧ encTree (Δ ▲ (Δ ▲ Δ) ▲ Δ) = 8 ∧ encTree I_t = 24 := by decide

end T3Main

open T3Main
#print axioms g_undef
#print axioms zg_undef
#print axioms zg_strict
#print axioms zg_lazy
#print axioms strict_iff_steps
#print axioms strict_unique
#print axioms four
#print axioms four_back
#print axioms prog_unfold
#print axioms thunk_unfold
#print axioms wait2_unfold
#print axioms Y2_unfold
#print axioms omegaSelf_unfold
#print axioms decoder_all
#print axioms decoder_all_tree
#print axioms omegaSelf_is_omega24
#print axioms isNorm_total
#print axioms numeral_numbers
#print axioms small_numbers

-- sizes (numbers of nodes), evaluated
#eval treeSize forceChain
#eval treeSize (compileMuStrict .succ)
#eval treeSize (compileUnary .succ)
#eval treeSize (curProg 1 .succ)
#eval treeSize (curProg 2 .succ)
#eval treeSize (compileMuStrict zg)
#eval treeSize (compileMu zg)
#eval treeSize astToNatP
#eval treeSize natToAstP
#eval treeSize progToNatP
#eval treeSize natToProgP
#eval treeSize lenP
#eval treeSize pBad
#eval treeSize (astTree I_t)
#eval treeSize I_t
#eval encTree (astTree (Δ ▲ Δ))
-- is it a program?  (the Boolean test isNormB, which holds exactly of the programs: isNormB_iff)
#eval isNormB astToNatT
#eval isNormB natToAstT
#eval isNormB (compileMu zg)
#eval isNormB (compileMuStrict zg)
-- occurrences of mu
#eval mus (simTree Δ 2)
#eval mus (univ 2)
#eval mus (decompileTree Δ 2)
