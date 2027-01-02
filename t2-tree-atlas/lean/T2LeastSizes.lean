/-
T2, Lean proofs and evaluations outside the modules: the unnumbered remark on least sizes in Section 8 (Jay's trees, the first three laws on programs only, Jay's trees of 12, 22, 28 and 28 nodes), and the 24-node tree of Remark 18.
Run with `lake env lean T2LeastSizes.lean` from a built lean-ski at c3bae4c.  Not part of lean-ski.
-/
import Ski.TreeMinSizes
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFAtlas7 SFExactPhase TreeMinSizes
set_option autoImplicit false

namespace T2LeastSizes

/-! Jay's trees, as he defines them on pp. 29, 30, 32, 46 and 86 of his book. -/

def K : TreeTerm := Δ ▲ Δ                               -- p. 29
def I : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ)               -- p. 29
def D : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ (Δ ▲ Δ ▲ Δ)           -- p. 29
def d (x : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ x)          -- d{x}, p. 29
def S : TreeTerm := d (K ▲ D) ▲ (d K ▲ (K ▲ D))         -- (3.1), p. 30
def omega : TreeTerm := Δ ▲ (Δ ▲ I) ▲ I                 -- p. 86; self_apply = d{I}I, p. 46

-- the modules' names denote these trees, by definition
example : I = I_t := rfl
example : K ▲ I = falseT := rfl                         -- false = K I, p. 32
example : d I = W_min := rfl
example : omega = d I ▲ I := rfl
example : omega = M_cycle := rfl
example : S = S_t := rfl

theorem sizes : [I, K ▲ I, d I, omega, S].map treeSize = [5, 7, 7, 12, 22] := rfl

/-! The laws of d{x} and D (his equations, p. 29), and of omega and S, for all trees. -/

theorem d_law (x y z : TreeTerm) : TreeSteps (d x ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z)) := .single (.stem x y z)
theorem D_law (x : TreeTerm) : TreeSteps (D ▲ x) (d x) :=
  .step (.stem Δ (Δ ▲ Δ ▲ Δ) x) (TreeSteps.appL _ (.single (.leaf Δ x)))
theorem dI_law (x y : TreeTerm) : TreeSteps (d I ▲ x ▲ y) (x ▲ y ▲ y) := W_min_steps x y
theorem omega_law (x : TreeTerm) : TreeSteps (omega ▲ x) (x ▲ x) := M_cycle_dup x
theorem S_law (x y z : TreeTerm) : TreeSteps (S ▲ x ▲ y ▲ z) ((x ▲ z) ▲ (y ▲ z)) := S_t_steps x y z

/-! Two trees of 28 nodes from Jay's constructions, for x y z ↦ x z y and x y z ↦ x (y z).
`swapComb` is his `swap_comb` (Coq, Rewriting_partI.v), the star abstraction over f of his
swap{f} = d{K f}M (p. 47); `compStar` is his star abstraction (p. 43) of g (f x) over x, f, g.
Both expansions of the star abstraction are by hand; the laws below do not depend on them. -/

def M : TreeTerm := d (d K ▲ (K ▲ Δ)) ▲ (K ▲ Δ)
def swap (f : TreeTerm) : TreeTerm := d (K ▲ f) ▲ M     -- swap{f}, p. 47
def swapComb : TreeTerm := d (K ▲ M) ▲ M
def compStar : TreeTerm := d (K ▲ D) ▲ (d (d (d K ▲ (K ▲ K)) ▲ (K ▲ Δ)) ▲ (K ▲ Δ))

example : D = d Δ ▲ (K ▲ Δ) := rfl                      -- D arises as d{Δ}(KΔ)
theorem sizes28 : [M, swapComb, compStar].map treeSize = [12, 28, 28] := rfl

theorem M_law (x : TreeTerm) : TreeSteps (M ▲ x) (d (K ▲ x)) :=
  (d_law _ (K ▲ Δ) x).trans (TreeSteps.app (K_t_steps Δ x)
    ((d_law K (K ▲ Δ) x).trans (TreeSteps.appL _ (K_t_steps Δ x))))

theorem swap_law (f x y : TreeTerm) : TreeSteps (swap f ▲ x ▲ y) (f ▲ y ▲ x) :=
  (TreeSteps.appL y ((d_law (K ▲ f) M x).trans (TreeSteps.app (M_law x) (K_t_steps f x)))).trans
    ((d_law (K ▲ x) f y).trans (TreeSteps.appR _ (K_t_steps x y)))

theorem swapComb_swap (f : TreeTerm) : TreeSteps (swapComb ▲ f) (swap f) :=
  (d_law (K ▲ M) M f).trans (TreeSteps.app (M_law f) (K_t_steps M f))

theorem swapComb_law (x y z : TreeTerm) : TreeSteps (swapComb ▲ x ▲ y ▲ z) (x ▲ z ▲ y) :=
  (TreeSteps.appL z (TreeSteps.appL y (swapComb_swap x))).trans (swap_law x y z)

theorem compStar_law (x y z : TreeTerm) : TreeSteps (compStar ▲ x ▲ y ▲ z) (x ▲ (y ▲ z)) := by
  have h0 : TreeSteps (d (d (d K ▲ (K ▲ K)) ▲ (K ▲ Δ)) ▲ (K ▲ Δ) ▲ x) (d (K ▲ (K ▲ x))) :=
    (d_law _ (K ▲ Δ) x).trans (TreeSteps.app (K_t_steps Δ x)
      ((d_law _ (K ▲ Δ) x).trans (TreeSteps.app (K_t_steps Δ x)
        ((d_law K (K ▲ K) x).trans (TreeSteps.appL _ (K_t_steps K x))))))
  have h1 : TreeSteps (compStar ▲ x) (d (K ▲ (K ▲ x)) ▲ D) :=
    (d_law (K ▲ D) _ x).trans (TreeSteps.app h0 (K_t_steps D x))
  have h2 : TreeSteps (d (K ▲ (K ▲ x)) ▲ D ▲ y) (d y ▲ (K ▲ x)) :=
    (d_law _ D y).trans (TreeSteps.app (D_law y) (K_t_steps (K ▲ x) y))
  exact (TreeSteps.appL z ((TreeSteps.appL y h1).trans h2)).trans
    ((d_law y (K ▲ x) z).trans (TreeSteps.appL _ (K_t_steps x z)))

/-! The three laws assumed for program arguments only: the same bounds and the same uniqueness. -/

def IdP (t : TreeTerm) : Prop := ∀ x, TreeNorm x → TreeConv (t ▲ x) x
def SndP (t : TreeTerm) : Prop := ∀ x y, TreeNorm x → TreeNorm y → TreeConv (t ▲ x ▲ y) y
def DupP (t : TreeTerm) : Prop := ∀ x y, TreeNorm x → TreeNorm y → TreeConv (t ▲ x ▲ y) (x ▲ y ▲ y)

theorem failsId_prog {t : TreeTerm} (h : failsIdB t = true) : ¬ IdP t := by
  intro hI
  simp only [failsIdB, Bool.or_eq_true] at h
  rcases h with h | h
  · cases he : evalLo? 10 (t ▲ Δ) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he .leaf (by simp at h; exact h) (hI _ .leaf)
  · cases he : evalLo? 10 (t ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h; exact h) (hI _ (.stem .leaf))

theorem failsKI_prog {t : TreeTerm} (h : failsKIB t = true) : ¬ SndP t := by
  intro hK
  simp only [failsKIB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · cases he : evalLo? 15 (t ▲ Δ ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.stem .leaf) (by simp at h; exact h) (hK _ _ .leaf (.stem .leaf))
  · cases he : evalLo? 15 (t ▲ (Δ ▲ Δ) ▲ Δ) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he .leaf (by simp at h; exact h) (hK _ _ (.stem .leaf) .leaf)
  · cases he : evalLo? 15 (t ▲ Δ ▲ (Δ ▲ (Δ ▲ Δ))) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.stem (.stem .leaf)) (by simp at h; exact h) (hK _ _ .leaf (.stem (.stem .leaf)))

theorem failsW_prog {t : TreeTerm} (h : failsWB t = true) : ¬ DupP t := by
  intro hW
  simp only [failsWB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · cases he : evalLo? 15 (t ▲ Δ ▲ Δ) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.fork .leaf .leaf) (by simp at h; exact h) (hW _ _ .leaf .leaf)
  · cases he : evalLo? 15 (t ▲ Δ ▲ (Δ ▲ Δ)) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he (.fork (.stem .leaf) (.stem .leaf)) (by simp at h; exact h) (hW _ _ .leaf (.stem .leaf))
  · cases he : evalLo? 15 (t ▲ (Δ ▲ Δ) ▲ Δ) with
    | none => rw [he] at h; cases h
    | some m => rw [he] at h; exact not_treeConv_of_evalLo he .leaf (by simp at h; exact h)
                  ((hW _ _ (.stem .leaf) .leaf).trans (treeConv_of_steps (.single (.leaf Δ Δ))))

/-- identity on programs: none with at most 4 nodes, and only `I` with 5 -/
theorem id_prog_least {t : TreeTerm} (hs : treeSize t ≤ 4) : ¬ IdP t := by
  have hpos := treeSize_pos t
  have hc : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 := by omega
  rcases hc with h | h | h | h
  · exact failsId_prog (List.all_eq_true.mp sz1_failsId t (mem_enumTrees 1 t h))
  · exact failsId_prog (List.all_eq_true.mp sz2_failsId t (mem_enumTrees 2 t h))
  · exact failsId_prog (List.all_eq_true.mp sz3_failsId t (mem_enumTrees 3 t h))
  · exact failsId_prog (List.all_eq_true.mp sz4_failsId t (mem_enumTrees 4 t h))
theorem id_prog_unique {t : TreeTerm} (hs : treeSize t = 5) (hI : IdP t) : t = I := by
  have := List.all_eq_true.mp sz5_non_It_failsId t (mem_enumTrees 5 t hs)
  simp only [isItOrFailsIdB, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h | h
  · exact h
  · exact absurd hI (failsId_prog h)

/-- second argument on programs: none with at most 6 nodes, and only `K I` with 7 -/
theorem snd_prog_least {t : TreeTerm} (hs : treeSize t ≤ 6) : ¬ SndP t := by
  have hpos := treeSize_pos t
  have hc : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 ∨ treeSize t = 5 ∨
      treeSize t = 6 := by omega
  rcases hc with h | h | h | h | h | h
  · exact failsKI_prog (List.all_eq_true.mp sz1_failsKI t (mem_enumTrees 1 t h))
  · exact failsKI_prog (List.all_eq_true.mp sz2_failsKI t (mem_enumTrees 2 t h))
  · exact failsKI_prog (List.all_eq_true.mp sz3_failsKI t (mem_enumTrees 3 t h))
  · exact failsKI_prog (List.all_eq_true.mp sz4_failsKI t (mem_enumTrees 4 t h))
  · exact failsKI_prog (List.all_eq_true.mp sz5_failsKI t (mem_enumTrees 5 t h))
  · exact failsKI_prog (List.all_eq_true.mp sz6_failsKI t (mem_enumTrees 6 t h))
theorem snd_prog_unique {t : TreeTerm} (hs : treeSize t = 7) (hK : SndP t) : t = K ▲ I := by
  have := List.all_eq_true.mp sz7_non_false_failsKI t (mem_enumTrees 7 t hs)
  simp only [isFalseOrFailsKIB, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h | h
  · exact h
  · exact absurd hK (failsKI_prog h)

/-- duplication on programs: none with at most 6 nodes, and only `d{I}` with 7 -/
theorem dup_prog_least {t : TreeTerm} (hs : treeSize t ≤ 6) : ¬ DupP t := by
  have hpos := treeSize_pos t
  have hc : treeSize t = 1 ∨ treeSize t = 2 ∨ treeSize t = 3 ∨ treeSize t = 4 ∨ treeSize t = 5 ∨
      treeSize t = 6 := by omega
  rcases hc with h | h | h | h | h | h
  · exact failsW_prog (List.all_eq_true.mp sz1_failsW t (mem_enumTrees 1 t h))
  · exact failsW_prog (List.all_eq_true.mp sz2_failsW t (mem_enumTrees 2 t h))
  · exact failsW_prog (List.all_eq_true.mp sz3_failsW t (mem_enumTrees 3 t h))
  · exact failsW_prog (List.all_eq_true.mp sz4_failsW t (mem_enumTrees 4 t h))
  · exact failsW_prog (List.all_eq_true.mp sz5_failsW t (mem_enumTrees 5 t h))
  · exact failsW_prog (List.all_eq_true.mp sz6_failsW t (mem_enumTrees 6 t h))
theorem dup_prog_unique {t : TreeTerm} (hs : treeSize t = 7) (hW : DupP t) : t = d I := by
  have := List.all_eq_true.mp sz7_non_Wmin_failsW t (mem_enumTrees 7 t hs)
  simp only [isWMinOrFailsWB, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h | h
  · exact h
  · exact absurd hW (failsW_prog h)

/-! Remark 18: the combination of eight copies of X = Δ(ΔΔ) that reduces to Δ. -/

def X : TreeTerm := Δ ▲ (Δ ▲ Δ)
example : X = delta3_r := rfl
example : delta3_r_expr = X ▲ X ▲ X ▲ (X ▲ (X ▲ (X ▲ X ▲ X))) := rfl
example : treeSize delta3_r_expr = 24 := rfl

end T2LeastSizes

open T2LeastSizes
#print axioms T2LeastSizes.sizes
#print axioms d_law
#print axioms D_law
#print axioms dI_law
#print axioms omega_law
#print axioms S_law
#print axioms sizes28
#print axioms swap_law
#print axioms swapComb_law
#print axioms compStar_law
#print axioms id_prog_least
#print axioms id_prog_unique
#print axioms snd_prog_least
#print axioms snd_prog_unique
#print axioms dup_prog_least
#print axioms dup_prog_unique

-- evaluated: leftmost, outermost steps from the 24-node combination to Δ (55 do not suffice, 56 do)
#eval ((evalLo? 55 delta3_r_expr).isSome, decide (evalLo? 56 delta3_r_expr = some Δ))
-- evaluated: sizes of the modules' terms B_t, C_t, M_t and of their normal forms; the normal form of M_t is omega
#eval ([B_t, C_t, M_t].map treeSize, [B_t, C_t, M_t].map (fun t => (evalLo? 500 t).map treeSize), decide (evalLo? 500 M_t = some omega))
-- evaluated: the lengths of enumTrees 1..9
#eval (List.range 9).map (fun i => (enumTrees (i+1)).length)
