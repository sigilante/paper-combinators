/-
T1, status (ii) and (iii): the eleven-node tree T11 = omega11_a, its head cycle, and omega omega.
Run with `lake env lean Eleven.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.TreeDynamics
set_option autoImplicit false
set_option maxRecDepth 100000
open TreeCalc TreeIntensional TreeDynamics
namespace T1Eleven

def z : TreeTerm := Δ ▲ (Δ ▲ (Δ ▲ Δ))
def c : TreeTerm := Δ ▲ z
def E (x : TreeTerm) : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ x
def V : TreeTerm := E (E c)
def h : TreeTerm := Δ ▲ (Δ ▲ Δ) ▲ c ▲ V
def a1 : TreeTerm := E V
def b1 : TreeTerm := Δ ▲ (Δ ▲ (Δ ▲ V))
def b2 : TreeTerm := E (Δ ▲ (Δ ▲ V ▲ b1))
def b3 : TreeTerm := E (Δ ▲ V)

/-- (ii) Two stem steps take T11 to c c c. -/
theorem two_steps : ∃ m, TreeStep omega11_a m ∧ TreeStep m (c ▲ c ▲ c) :=
  ⟨(Δ ▲ (Δ ▲ Δ) ▲ Δ ▲ z) ▲ (Δ ▲ z), .stem Δ (Δ ▲ (Δ ▲ Δ) ▲ Δ) z, .appL _ (.stem Δ Δ z)⟩

/-- (ii) The module's head and lists are h, [a1], [b1, b2, b3]. -/
theorem head_and_lists : headA = h ∧ initArgsA = [a1] ∧ extraA = [b1, b2, b3] := by decide +kernel

/-- (ii) The rows n = 40 and n = 75 of the head-cycle figure. -/
theorem row40 : treedevN 40 omega11_a = appList h [b1, b2, b3, a1] := by decide +kernel
theorem row75 : treedevN 75 omega11_a = appList h [b1, b2, b3, b1, b2, b3, a1] := by decide +kernel

/-- (ii) a1, b1, b2, b3 are programs. -/
theorem args_programs : TreeNorm a1 ∧ TreeNorm b1 ∧ TreeNorm b2 ∧ TreeNorm b3 :=
  ⟨loStep?_none_norm (by decide +kernel), loStep?_none_norm (by decide +kernel),
   loStep?_none_norm (by decide +kernel), loStep?_none_norm (by decide +kernel)⟩

#print axioms two_steps
#print axioms head_and_lists
#print axioms row40
#print axioms row75
#print axioms args_programs

-- (iii) sizes: T11, c, c c c; then h, a1, b1, b2, b3
#eval [treeSize omega11_a, treeSize c, treeSize (c ▲ c ▲ c)]
#eval [h, a1, b1, b2, b3].map treeSize
-- (iii) (branches at the root, nodes) of dev^n(T11) for n = 5, 40, 75
#eval [5, 40, 75].map fun n => (spineLen (treedevN n omega11_a), treeSize (treedevN n omega11_a))
-- (iii) over one period of h: (max nodes, min nodes, max root branches, min root branches)
#eval let l := (List.range 36).map fun i => treedevN i headA
  ((l.map treeSize).foldl max 0, (l.map treeSize).foldl min 9999, (l.map spineLen).foldl max 0, (l.map spineLen).foldl min 99)

/-! omega omega, with omega = Δ(ΔI)I -/
def om : TreeTerm := Δ ▲ (Δ ▲ I_t) ▲ I_t

/-- (ii) The criterion applies to omega omega with s0 = 0, P = 3 and empty lists. -/
theorem omega_omega_not_WN : ¬ TreeWN (om ▲ om) :=
  treedev_head_cycle_not_WN (s0 := 0) (P := 3) (h := om ▲ om) (initArgs := []) (extra := [])
    (by omega) rfl (by decide +kernel) (allSpineGe3_sound (by decide +kernel))
/-- (ii) dev^3(omega omega) = omega omega. -/
theorem omega_omega_period : treedevN 3 (om ▲ om) = om ▲ om := by decide +kernel
#print axioms omega_omega_not_WN
#print axioms omega_omega_period
-- (iii) nodes of I, omega, omega omega
#eval [treeSize I_t, treeSize om, treeSize (om ▲ om)]

-- (iii) the census lists: lengths for sizes 1..11, and the sums through 9 and through 10
#eval (List.range 11).map fun n => (enumTrees (n+1)).length
#eval ((List.range 9).map fun n => (enumTrees (n+1)).length).foldl (·+·) 0
#eval ((List.range 10).map fun n => (enumTrees (n+1)).length).foldl (·+·) 0

end T1Eleven
