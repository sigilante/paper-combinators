/-
T2, Lean proofs and evaluations outside the modules: Remark 17 from Jay's Theorem 38 as a hypothesis; the four stems.
Run with `lake env lean T2Theorem38.lean` from a built lean-ski at 51e4154.  Not part of lean-ski.
-/
import Ski.SFTreeThresholds
open TreeCalc TreeIntensional TreeDynamics TreeAtlas TreeAtlas2 SFTreeThresholds
set_option autoImplicit false
inductive Hap : TreeTerm → TreeTerm → Prop
  | k (y z) : Hap (Δ ▲ Δ ▲ y ▲ z) y
  | s (x y z) : Hap (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | f (w x y z) : Hap (Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z) (z ▲ w ▲ x)
  | app {m n} (p) : Hap m n → Hap (m ▲ p) (n ▲ p)
  | rdy {m n} (y z) : Hap m n → Hap (Δ ▲ m ▲ y ▲ z) (Δ ▲ n ▲ y ▲ z)
/-- head steps at the root spine by kernel and stem only -/
inductive HK : TreeTerm → TreeTerm → Prop
  | k (y z) : HK (Δ ▲ Δ ▲ y ▲ z) y
  | s (x y z) : HK (Δ ▲ (Δ ▲ x) ▲ y ▲ z) ((y ▲ z) ▲ (x ▲ z))
  | app {m n} (p) : HK m n → HK (m ▲ p) (n ▲ p)
inductive Pl (R : TreeTerm → TreeTerm → Prop) : TreeTerm → TreeTerm → Prop
  | one {a b} : R a b → Pl R a b
  | more {a b c} : R a b → Pl R b c → Pl R a c
inductive St (R : TreeTerm → TreeTerm → Prop) : TreeTerm → TreeTerm → Prop
  | refl (a) : St R a a
  | more {a b c} : R a b → St R b c → St R a c
theorem HK.hap {a b} (h : HK a b) : Hap a b := by
  induction h with | k => exact .k _ _ | s => exact .s _ _ _ | app p _ ih => exact .app p ih
theorem HK.ls {a b} (h : HK a b) : StepLS a b := by
  induction h with | k => exact .leaf _ _ | s => exact .stem _ _ _ | app p _ ih => exact .appL p ih
theorem Pl.app {a b} (p : TreeTerm) (h : Pl HK a b) : Pl HK (a ▲ p) (b ▲ p) := by
  induction h with | one h => exact .one (.app p h) | more h _ ih => exact .more (.app p h) ih
theorem Pl.trans {R} {a b c : TreeTerm} (h : Pl R a b) (g : Pl R b c) : Pl R a c := by
  induction h with | one h => exact .more h g | more h _ ih => exact .more h (ih g)
theorem Pl.ls {a b} (h : Pl HK a b) : StepsLS a b := by
  induction h with | one h => exact .step h.ls (.refl _) | more h _ ih => exact .step h.ls ih
theorem peel1 (z a c : TreeTerm) : Pl HK (F_ls z ▲ a ▲ c) (z ▲ (d1 ▲ a) ▲ c) :=
  .more (.app c (.s _ _ _)) (.one (.app c (.app _ (.k _ _))))
theorem base1 (a c : TreeTerm) : Pl HK (base_ls ▲ a ▲ c) (H_ls ▲ c ▲ (d1 ▲ c)) :=
  .more (.app c (.k _ _)) (.one (.s _ _ _))
theorem H1 (x : TreeTerm) : Pl HK (H_ls ▲ F_ls x) (x ▲ (d1 ▲ (d1 ▲ F_ls x)) ▲ F_ls (F_ls x)) :=
  .more (.s _ _ _) (.more (.s _ _ _) (peel1 x _ _))
theorem peelB : ∀ (n : Nat) (a c : TreeTerm), Pl HK (F_lsIter n base_ls ▲ a ▲ c) (H_ls ▲ c ▲ (d1 ▲ c))
  | 0, a, c => base1 a c
  | n+1, a, c => (peel1 (F_lsIter n base_ls) a c).trans (peelB n _ c)
def T (n : Nat) : TreeTerm := H_ls ▲ F_lsIter (n+1) base_ls
theorem tower (n : Nat) : Pl HK (T n) (T (n+1) ▲ (d1 ▲ F_lsIter (n+2) base_ls)) :=
  (H1 _).trans (peelB n _ _)
inductive TA (n : Nat) : Nat → TreeTerm → Prop
  | base : TA n 0 (T n)
  | app {m t} (a) : TA n m t → TA n (m+1) (t ▲ a)
theorem TA.next {n m t} (h : TA n m t) : ∃ t', Pl HK t t' ∧ TA (n+1) (m+1) t' := by
  induction h with
  | base => exact ⟨_, tower n, .app _ .base⟩
  | app a _ ih => obtain ⟨t', h1, h2⟩ := ih; exact ⟨_, h1.app a, .app a h2⟩
theorem hap3 {a b} (h : Hap a b) : 3 ≤ spineLen a := by
  induction h with
  | app p _ ih => simp only [spineLen]; omega
  | _ => simp [spineLen]
theorem hapfun {a b} (h : Hap a b) : ∀ {c}, Hap a c → b = c := by
  induction h with
  | k y z => intro c g; cases g with | k => rfl | app _ g => have := hap3 g; simp [spineLen] at this | rdy _ _ g => cases g
  | s x y z => intro c g; cases g with | s => rfl | app _ g => have := hap3 g; simp [spineLen] at this | rdy _ _ g => have := hap3 g; simp [spineLen] at this
  | f w x y z => intro c g; cases g with | f => rfl | app _ g => have := hap3 g; simp [spineLen] at this | rdy _ _ g => have := hap3 g; simp [spineLen] at this
  | app p h ih => 
    intro c g
    cases g with
    | app _ g => rw [ih g]
    | _ => have := hap3 h; simp [spineLen] at this
  | rdy y z h ih =>
    intro c g
    cases g with
    | rdy _ _ g => rw [ih g]
    | k => cases h
    | s => have := hap3 h; simp [spineLen] at this
    | f => have := hap3 h; simp [spineLen] at this
    | app _ g => have := hap3 g; simp [spineLen] at this
def X (t : TreeTerm) : Prop := ∃ n m u, TA n m u ∧ St Hap t u
theorem Pl.split {a b} (h : Pl HK a b) : ∃ c, Hap a c ∧ St Hap c b := by
  have st : ∀ {a b}, Pl HK a b → St Hap a b := by
    intro a b h; induction h with | one h => exact .more h.hap (.refl _) | more h _ ih => exact .more h.hap ih
  cases h with | one h => exact ⟨_, h.hap, .refl _⟩ | more h g => exact ⟨_, h.hap, st g⟩
theorem X.has {t} (h : X t) : ∃ t', Hap t t' ∧ X t' := by
  obtain ⟨n, m, u, h1, h2⟩ := h
  cases h2 with
  | refl => obtain ⟨t', p, q⟩ := h1.next; obtain ⟨c, r, s⟩ := p.split; exact ⟨c, r, _, _, _, q, s⟩
  | more a b => exact ⟨_, a, _, _, _, h1, b⟩
theorem X.st {t q} (h : X t) (s : St Hap t q) : X q := by
  induction s with
  | refl => exact h
  | more a _ ih => obtain ⟨c, r, x⟩ := h.has; rw [hapfun a r] at ih; exact ih x
/-- Jay's Theorem 38, as a hypothesis -/
def Thm38 : Prop := ∀ M N, TreeSteps M N → spineLen N ≤ 2 → ∃ Q, St Hap M Q ∧ spineLen Q ≤ 2 ∧ TreeSteps Q N
theorem X.pers (J : Thm38) {t u} (h : X t) (s : TreeSteps t u) : 3 ≤ spineLen u := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨Q, a, b, _⟩ := J t u s hle
  obtain ⟨c, r, _⟩ := (h.st a).has
  have := hap3 r; omega
theorem fac1 {a b} (s : TreeStep a b) (h : spineLen a ≤ 2) : spineLen b ≤ 2 := by
  cases s with
  | appL a s => cases s with
    | appL b s => cases s with
      | appL c s => simp only [spineLen] at h; omega
      | _ => simp only [spineLen] at h ⊢; omega
    | _ => simp only [spineLen] at h ⊢; omega
  | _ => simp only [spineLen] at h ⊢; omega
theorem facs {a b} (s : TreeSteps a b) (h : spineLen a ≤ 2) : spineLen b ≤ 2 := by
  induction s with | refl => exact h | step a _ ih => exact ih (fac1 a h)
theorem dev12 : ∃ a b c d, devLSN 12 ls12_c = T 0 ▲ a ▲ b ▲ c ▲ d := by
  have g : ∀ t : TreeTerm, (match t with | .app (.app (.app (.app t _) _) _) _ => t == T 0 | _ => false) = true →
      ∃ a b c d, t = T 0 ▲ a ▲ b ▲ c ▲ d := by
    intro t h; split at h
    · rw [beq_iff_eq] at h; subst h; exact ⟨_,_,_,_,rfl⟩
    · cases h
  exact g _ (by decide +kernel)
theorem lsfull {a b} (h : StepsLS a b) : TreeSteps a b := by
  induction h with | refl => exact .refl _ | step s _ ih => exact .step (stepLS_to_treeStep s) ih
theorem TA0 : TA 0 4 (devLSN 12 ls12_c) := by
  obtain ⟨a,b,c,d,e⟩ := dev12; rw [e]; exact .app _ (.app _ (.app _ (.app _ .base)))
/-- the remark: no reduct of the 12-node tree is factorable -/
theorem no_factorable_reduct_ls12 (J : Thm38) {u} (s : TreeSteps ls12_c u) : 3 ≤ spineLen u := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨w, p, q⟩ := treeSteps_confluent s (lsfull (stepsLS_devLSN 12 ls12_c))
  have := X.pers J ⟨_,_,_,TA0,.refl _⟩ q
  have := facs p (by omega); omega
theorem steps_app_ge3 {f a u : TreeTerm} {k : Nat} (hk : 3 ≤ k) (H : ∀ f', TreeSteps f f' → k ≤ spineLen f')
    (hu : TreeSteps (f ▲ a) u) : k + 1 ≤ spineLen u := by
  generalize heq : f ▲ a = s at hu
  induction hu generalizing f a with
  | refl => subst heq; have := H f (.refl f); simp only [spineLen]; omega
  | step h1 _ ih =>
    subst heq
    have hf3 := H f (.refl f)
    cases h1 with
    | leaf _ _ => simp only [spineLen] at hf3; omega
    | stem _ _ _ => simp only [spineLen] at hf3; omega
    | fork _ _ _ _ => simp only [spineLen] at hf3; omega
    | appR _ _ => exact ih H rfl
    | appL _ hf' => exact ih (fun f'' hf'' => H f'' (.step hf' hf'')) rfl
theorem TA.wide (J : Thm38) {n m t} (h : TA n m t) : ∀ u, TreeSteps t u → m + 3 ≤ spineLen u := by
  induction h with
  | base => intro u s; have := X.pers J ⟨_,_,_,TA.base,.refl _⟩ s; omega
  | app a _ ih => intro u s; have := steps_app_ge3 (by omega) ih s; omega
/-- No irreducible reduct in the fork-free calculus. -/
theorem ls12_no_LS_irr (J : Thm38) : ¬ ∃ N, StepsLS ls12_c N ∧ ∀ u, ¬ StepLS N u := by
  rintro ⟨N, h, i⟩
  have irr : ∀ {w}, StepsLS N w → w = N := by
    intro w s; cases s with | refl => rfl | step a _ => exact absurd a (i _)
  have key : ∀ k, ∃ n m t, k ≤ m ∧ TA n m t ∧ StepsLS (devLSN 12 ls12_c) t := by
    intro k; induction k with
    | zero => exact ⟨_,_,_,Nat.zero_le _,TA0,.refl _⟩
    | succ k ih => 
      obtain ⟨n,m,t,a,b,c⟩ := ih; obtain ⟨t',p,q⟩ := b.next
      exact ⟨_,_,t',by omega,q,StepsLS.trans c p.ls⟩
  obtain ⟨n,m,t,a,b,c⟩ := key (spineLen N)
  obtain ⟨w,p,q⟩ := stepsLS_confluent h (StepsLS.trans (stepsLS_devLSN 12 ls12_c) c)
  rw [irr p] at q
  have := b.wide J N (lsfull q); omega
/-- twelve-node stems over the four -/
theorem stem_notWN {t} (h : ¬ TreeWN t) : ¬ TreeWN (Δ ▲ t) := by
  rintro ⟨M, s, n⟩
  have key : ∀ {a M}, TreeSteps a M → ∀ {t}, a = Δ ▲ t → ∃ t', M = Δ ▲ t' ∧ TreeSteps t t' := by
    intro a M s; induction s with
    | refl => intro t e; exact ⟨t, e, .refl _⟩
    | step s _ ih => 
      intro t e; subst e; cases s with
      | appL _ s => cases s
      | appR _ s => obtain ⟨t', e, r⟩ := ih rfl; exact ⟨t', e, .step s r⟩
  obtain ⟨t', e, r⟩ := key s rfl
  subst e
  refine h ⟨t', r, (treeNorm_iff_normal _).mpr fun u hu => (treeNorm_iff_normal _).mp n _ (.appR Δ hu)⟩
theorem four_stems : ¬ TreeWN (Δ ▲ omega11_a) ∧ ¬ TreeWN (Δ ▲ omega11_b) ∧
    ¬ TreeWN (Δ ▲ omega11_c) ∧ ¬ TreeWN (Δ ▲ omega11_d) :=
  ⟨stem_notWN omega11_a_not_WN, stem_notWN omega11_b_not_WN,
   stem_notWN omega11_c_not_WN, stem_notWN omega11_d_not_WN⟩
example : treeSize (Δ ▲ omega11_a) = 12 := rfl
#print axioms four_stems
#print axioms tower
#print axioms no_factorable_reduct_ls12
#print axioms ls12_no_LS_irr
#print axioms stem_notWN
-- K w w w
def om : TreeTerm := Δ ▲ (Δ ▲ I_t) ▲ I_t
example : Hap (Δ ▲ Δ ▲ om ▲ om ▲ om) (om ▲ om) := .app _ (.k _ _)
example : isTreeNormB om = true := by decide
-- named 12-node kernel-free tree in the full calculus
#eval (List.range 14).map fun i => (treeSize (treedevN i sf12), spineLen (treedevN i sf12), isTreeNormB (treedevN i sf12))
