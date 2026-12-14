import Ski.Token
open Term Token Token.Pins
open Token.Ad Token.Sym

/-! Check for Figure 1 of the paper: the whole token run of `T3 = S (S S) S K K`, state by state, unfolded by
hand and checked by `decide` against the definitions of `Ski/Token.lean`.  Not part of the library.
Run from a checkout of lean-ski (branch pure-s-launch, commit 7b72654 (= release v1.37.0)): `lake env lean <path>/route_check.lean`.
Nodes by root-first path: A = ffff, B = fffrf, C = fffrr, D = ffr (the four S leaves), K1 = fr, K2 = r. -/

namespace Route
abbrev A := ps [f,f,f,f]
abbrev B := ps [f,f,f,r,f]
abbrev C := ps [f,f,f,r,r]
abbrev D := ps [f,f,r]
abbrev n1 := ps [f]
abbrev n2 := ps [f,f]
abbrev n3 := ps [f,f,f]
abbrev n4 := ps [f,f,f,r]
abbrev K1 := ps [f,r]
abbrev K2 := ps [r]
abbrev zc : Ad := Z1 B (X C)
abbrev ya : Ad := Y A zc
abbrev z2 : Ad := Z2 A zc (X D)

/-- the run, as a list of states: entry `k` is the state after `k` transitions -/
def route : List St := [
  ⟨[], true, [], []⟩,
  ⟨n1, true, [p], []⟩,
  ⟨n2, true, [p,p], []⟩,
  ⟨n3, true, [p,p,p], []⟩,
  ⟨A, true, [p,p,p,p], []⟩,
  ⟨A, false, [l (X A),p,p,p], []⟩,
  ⟨n4, true, [p,p,p], [X A]⟩,
  ⟨B, true, [p,p,p,p], [X A]⟩,
  ⟨B, false, [l (X B),p,p,p], [X A]⟩,
  ⟨C, true, [p,p,p], [X B, X A]⟩,
  ⟨C, false, [l (X C),p,p], [X B, X A]⟩,
  ⟨B, true, [l (X B), l (X C),p,p], [X A]⟩,
  ⟨B, false, [p,p,l zc,p,p], [X A]⟩,
  ⟨n4, false, [p,l zc,p,p], [X A]⟩,
  ⟨A, true, [l (X A),p,l zc,p,p], []⟩,
  ⟨A, false, [p,l ya,p,p,p], []⟩,
  ⟨n3, false, [l ya,p,p,p], []⟩,
  ⟨D, true, [p,p,p], [ya]⟩,
  ⟨D, false, [l (X D),p,p], [ya]⟩,
  ⟨n3, true, [l ya,l (X D),p,p], []⟩,
  ⟨A, true, [p,l ya,l (X D),p,p], []⟩,
  ⟨A, false, [p,p,l z2,p,p], []⟩,
  ⟨n3, false, [p,l z2,p,p], []⟩,
  ⟨n2, false, [l z2,p,p], []⟩,
  ⟨K1, true, [p,p], [z2]⟩]

theorem route_len : route.length = 25 := by decide

/-- every entry of `route` is the state after that many transitions -/
theorem route_ok : (List.range 25).map (fun k => stepN T3 k init) = route.map some := by decide

/-- the last state is final -/
theorem route_final : step T3 ⟨K1, true, [p,p], [z2]⟩ = none := by decide

/-- so it is the state of `tok3` -/
theorem route_run : run T3 1000 init = ⟨K1, true, [p,p], [z2]⟩ := by decide

/-- the token is never at the other `K` -/
theorem never_K2 : route.all (fun s => decide (s.pos ≠ K2)) = true := by decide

/-- the nodes of `T3` -/
theorem nodes : node T3 A = some S ∧ node T3 B = some S ∧ node T3 C = some S ∧ node T3 D = some S ∧
    node T3 K1 = some K ∧ node T3 K2 = some K := by decide

/-- the leaves at which the token is, in order (consecutive repeats removed: the turn at an S leaf) -/
theorem leaf_visits : ((route.map (·.pos)).filter (fun q => decide (q ∈ [A, B, C, D, K1, K2]))).eraseDups
      = [A, B, C, D, K1] ∧
    (route.filter (fun s => s.down && decide (s.pos ∈ [A, B, C, D, K1, K2]))).map (·.pos)
      = [A, B, C, B, A, D, A, K1] := by decide

end Route

#print axioms Route.route_ok
#print axioms Route.route_run
#print axioms Route.never_K2
#print axioms Route.leaf_visits
