import Conjectures.ArxivProblems.BayesSecurity.Reduction

/- Adapted for Goldbach from Open Math Agents PR 35515 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace BayesSearch

-- Step H4 of reduction R3: Quantile Multiplicative-Weight Search Engine
-- Formalizing Section 3 of Shiva Kintali, SecurityGames-short.pdf (Nov 24, 2026).

/-!
# Quantile Multiplicative-Weight Search Engine (`R3.H4`)

Given any target predicate `Good : GameInput → EquilibriumOutput → Prop` and polynomial-time
oracles `lp`, `eta`, `patLP`, `decode`, `grid`, `sweep` satisfying the fixed-witness blocker
contract of Kintali (Section 3), we construct a polynomial-time solver `solve : GameInput →
EquilibriumOutput` satisfying `∀ g, g.Valid → Good g (solve g)`.

## Architecture
1. **Core `FinTM2` combinators & binary arithmetic**: sequential composition, pairing,
   space-bounded unary iteration (`isPolyTime_iter`), 4-stack primitives, binary `ℕ`
   addition/subtraction/multiplication/division.
2. **Generic list primitives & exact LP feasibility checker**: zero-overhead `listCons`,
   1-step `listUncons`, `listAppend`, `listRev`, `listToUnary`, `listLen`, `listReplicate`,
   `listMap`, `zipMapD`, and unreduced-fraction `checkLP`.
3. **Run-length quantile table & MWU loop**: run-length weight segments `(len, wt)`,
   quantile selection `tableQuantiles`, interval doubling `doubleRuns` / `updateTable`,
   and the `R = 4 * (k + m + 1) * (bitEncode G).length` round MWU loop.
4. **Elementary integer termination proof**: discrete quantile avoidance bound
   `J * wtInterval ≤ M`, binomial bound `(J + 1)^J ≤ 3 * J^J`, and pigeonhole over
   the sparse witness `W` (`|W| ≤ k + m`).
-/

open Turing Computability ComplexityTheory StateTransition BitstringEncoding
open Arxiv.BayesGames

namespace OMA.Helpers

/- ## Section 1: Generic `FinTM2` Helpers and Combinators -/

section IterUtils

variable {α : Type*}

theorem iter_none (f : α → Option α) : ∀ n, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f n

theorem iter_step {f : α → Option α} {c : α} (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (f c) := rfl

theorem iter_succ_of {f : α → Option α} {c d : α} (h : f c = some d) (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some d) := by
  rw [iter_step, h]

theorem iter_trans {f : α → Option α} {x y z : Option α} {a b : ℕ}
    (h1 : (flip bind f)^[a] x = y) (h2 : (flip bind f)^[b] y = z) :
    (flip bind f)^[b + a] x = z := by
  rw [Function.iterate_add_apply, h1, h2]

end IterUtils

section StmtGrowth

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem len_stepAux [DecidableEq K] (k : K) (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q with
  | push k' f q ih =>
    intro v S
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · rw [Function.update_of_ne hk]; omega
    simp only [TM2.stepAux, pushes]
    omega
  | peek k' f q ih =>
    intro v S; simp only [TM2.stepAux, pushes]; exact ih _ _
  | pop k' f q ih =>
    intro v S
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · rw [Function.update_of_ne hk]
    simp only [TM2.stepAux, pushes]
    omega
  | load a q ih =>
    intro v S; simp only [TM2.stepAux, pushes]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    have h1 := ih₁ v S
    have h2 := ih₂ v S
    simp only [TM2.stepAux, pushes]
    cases f v
    · simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_true]; omega
  | goto f => intro v S; simp [TM2.stepAux, pushes]
  | halt => intro v S; simp [TM2.stepAux, pushes]

theorem len_step [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (B : ℕ)
    (hB : ∀ l, pushes (M l) ≤ B) (k : K) {c d : TM2.Cfg Γ Λ σ}
    (h : TM2.step M c = some d) :
    (d.stk k).length ≤ (c.stk k).length + B := by
  rcases c with ⟨_ | l, v, S⟩
  · simp at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    have h1 := len_stepAux k (M l) v S
    have h2 := hB l
    simp only at h1 ⊢
    omega

theorem len_run [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (B : ℕ)
    (hB : ∀ l, pushes (M l) ≤ B) (k : K) :
    ∀ (n : ℕ) (c d : TM2.Cfg Γ Λ σ),
    (flip bind (TM2.step M))^[n] (some c) = some d →
    (d.stk k).length ≤ (c.stk k).length + B * n
  | 0, c, d, h => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | n + 1, c, d, h => by
    cases hc : TM2.step M c with
    | none =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind (TM2.step M))^[n] (TM2.step M c) = some d at h
      rw [hc, iter_none] at h; cases h
    | some c' =>
      rw [iter_succ_of hc] at h
      have h1 := len_run M B hB k n c' d h
      have h2 := len_step M B hB k hc
      rw [Nat.mul_succ]; omega

end StmtGrowth

theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

section InitHaltHelpers

variable (tm : FinTM2)

theorem halt_k1 (X : List (tm.Γ tm.k₁)) : (haltList tm X).stk tm.k₁ = X := by
  simp [haltList]

theorem halt_ne (X : List (tm.Γ tm.k₁)) (k : tm.K) (h : k ≠ tm.k₁) :
    (haltList tm X).stk k = [] := by
  simp [haltList, h]

theorem halt_upd [DecidableEq tm.K] (X : List (tm.Γ tm.k₁)) :
    Function.update (haltList tm X).stk tm.k₁ [] = fun k => ([] : List (tm.Γ k)) := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltList, h]

theorem init_k0 (X : List (tm.Γ tm.k₀)) : (initList tm X).stk tm.k₀ = X := by
  simp [initList]

theorem init_ne (X : List (tm.Γ tm.k₀)) (k : tm.K) (h : k ≠ tm.k₀) :
    (initList tm X).stk k = [] := by
  simp [initList, h]

theorem init_upd [DecidableEq tm.K] (X : List (tm.Γ tm.k₀)) :
    Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ X = (initList tm X).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · rw [Function.update_of_ne h]; simp [initList, h]

theorem init_len (X : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm X).stk k).length ≤ X.length := by
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

end InitHaltHelpers

theorem delim_map {Γ : Type} (g : Bool → Γ) (O : List Bool) : ∀ I : List Bool,
    I.flatMap (fun b => [g true, g b]) ++ g false :: O.map g =
      (BitstringEncoding.delimit I ++ O).map g
  | [] => rfl
  | b :: I => by
    show g true :: g b :: (I.flatMap (fun b => [g true, g b]) ++ g false :: O.map g) =
      g true :: g b :: (BitstringEncoding.delimit I ++ O).map g
    rw [delim_map g O I]

/- ### Sequential Composition (`isPolyTime_seq`) and Pairing (`isPolyTime_pair`) -/

inductive Aux2
  | main
  | tmp
  | tmp2
  | save
  deriving DecidableEq

instance : Fintype Aux2 :=
  ⟨{Aux2.main, Aux2.tmp, Aux2.tmp2, Aux2.save}, by intro x; cases x <;> simp⟩

inductive Ph2
  | copy
  | feed
  | unload
  | load
  | out_sep
  | out_delim
  deriving DecidableEq

instance : Fintype Ph2 :=
  ⟨{Ph2.copy, Ph2.feed, Ph2.unload, Ph2.load, Ph2.out_sep, Ph2.out_delim}, by
    intro x; cases x <;> simp⟩

section PairSeqMachine

variable (Mf Mg : FinTM2)

abbrev KK2 : Type := Aux2 ⊕ (Mf.K ⊕ Mg.K)

abbrev G2 : KK2 Mf Mg → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool)
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' Mf.Γ Mg.Γ)

abbrev Lab2 : Type := (Mf.Λ ⊕ Mg.Λ) ⊕ Ph2

abbrev Var2 : Type := Mf.σ × Mg.σ × Option Bool

def emb2 (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (Sg : ∀ k, List (Mg.Γ k)) :
    ∀ k, List (G2 Mf Mg k)
  | Sum.inl Aux2.main => a
  | Sum.inl Aux2.tmp => b
  | Sum.inl Aux2.tmp2 => c
  | Sum.inl Aux2.save => d
  | Sum.inr (Sum.inl k) => Sf k
  | Sum.inr (Sum.inr k) => Sg k

@[simp] theorem emb2_main (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) : emb2 Mf Mg a b c d Sf Sg (Sum.inl Aux2.main) = a := rfl
@[simp] theorem emb2_tmp (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) : emb2 Mf Mg a b c d Sf Sg (Sum.inl Aux2.tmp) = b := rfl
@[simp] theorem emb2_tmp2 (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) : emb2 Mf Mg a b c d Sf Sg (Sum.inl Aux2.tmp2) = c := rfl
@[simp] theorem emb2_save (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) : emb2 Mf Mg a b c d Sf Sg (Sum.inl Aux2.save) = d := rfl
@[simp] theorem emb2_f (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) (k : Mf.K) :
    emb2 Mf Mg a b c d Sf Sg (Sum.inr (Sum.inl k)) = Sf k := rfl
@[simp] theorem emb2_g (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) (k : Mg.K) :
    emb2 Mf Mg a b c d Sf Sg (Sum.inr (Sum.inr k)) = Sg k := rfl

section Upd2
variable [DecidableEq (KK2 Mf Mg)]

theorem upd2_main (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (Sg : ∀ k, List (Mg.Γ k))
    (l : List (G2 Mf Mg (Sum.inl Aux2.main))) :
    Function.update (emb2 Mf Mg a b c d Sf Sg) (Sum.inl Aux2.main) l =
      emb2 Mf Mg l b c d Sf Sg := by
  funext k; match k with
  | Sum.inl Aux2.main => simp
  | Sum.inl Aux2.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp2 => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.save => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inl k) => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inr k) => rw [Function.update_of_ne (by simp)]; rfl

theorem upd2_tmp (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (Sg : ∀ k, List (Mg.Γ k))
    (l : List (G2 Mf Mg (Sum.inl Aux2.tmp))) :
    Function.update (emb2 Mf Mg a b c d Sf Sg) (Sum.inl Aux2.tmp) l =
      emb2 Mf Mg a l c d Sf Sg := by
  funext k; match k with
  | Sum.inl Aux2.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp => simp
  | Sum.inl Aux2.tmp2 => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.save => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inl k) => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inr k) => rw [Function.update_of_ne (by simp)]; rfl

theorem upd2_tmp2 (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (Sg : ∀ k, List (Mg.Γ k))
    (l : List (G2 Mf Mg (Sum.inl Aux2.tmp2))) :
    Function.update (emb2 Mf Mg a b c d Sf Sg) (Sum.inl Aux2.tmp2) l =
      emb2 Mf Mg a b l d Sf Sg := by
  funext k; match k with
  | Sum.inl Aux2.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp2 => simp
  | Sum.inl Aux2.save => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inl k) => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inr k) => rw [Function.update_of_ne (by simp)]; rfl

theorem upd2_save (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (Sg : ∀ k, List (Mg.Γ k))
    (l : List (G2 Mf Mg (Sum.inl Aux2.save))) :
    Function.update (emb2 Mf Mg a b c d Sf Sg) (Sum.inl Aux2.save) l =
      emb2 Mf Mg a b c l Sf Sg := by
  funext k; match k with
  | Sum.inl Aux2.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp2 => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.save => simp
  | Sum.inr (Sum.inl k) => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inr k) => rw [Function.update_of_ne (by simp)]; rfl

theorem upd2_f [DecidableEq Mf.K] (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) (k : Mf.K) (l : List (Mf.Γ k)) :
    Function.update (emb2 Mf Mg a b c d Sf Sg) (Sum.inr (Sum.inl k)) l =
      emb2 Mf Mg a b c d (Function.update Sf k l) Sg := by
  funext j; match j with
  | Sum.inl Aux2.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp2 => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.save => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inl j) =>
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne (by simpa using h)]
      show Sf j = Function.update Sf k l j
      rw [Function.update_of_ne h]
  | Sum.inr (Sum.inr j) => rw [Function.update_of_ne (by simp)]; rfl

theorem upd2_g [DecidableEq Mg.K] (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) (k : Mg.K) (l : List (Mg.Γ k)) :
    Function.update (emb2 Mf Mg a b c d Sf Sg) (Sum.inr (Sum.inr k)) l =
      emb2 Mf Mg a b c d Sf (Function.update Sg k l) := by
  funext j; match j with
  | Sum.inl Aux2.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.tmp2 => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl Aux2.save => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inl j) => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr (Sum.inr j) =>
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne (by simpa using h)]
      show Sg j = Function.update Sg k l j
      rw [Function.update_of_ne h]

end Upd2

def liftF2 : TM2.Stmt Mf.Γ Mf.Λ Mf.σ → TM2.Stmt (G2 Mf Mg) (Lab2 Mf Mg) (Var2 Mf Mg)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.1) (liftF2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (liftF2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (liftF2 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftF2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftF2 q₁) (liftF2 q₂)
  | .goto f => .goto (fun v => Sum.inl (Sum.inl (f v.1)))
  | .halt => .goto (fun _ => Sum.inr Ph2.unload)

def liftG2 (pair : Bool) :
    TM2.Stmt Mg.Γ Mg.Λ Mg.σ → TM2.Stmt (G2 Mf Mg) (Lab2 Mf Mg) (Var2 Mf Mg)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.1) (liftG2 pair q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftG2 pair q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftG2 pair q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftG2 pair q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftG2 pair q₁) (liftG2 pair q₂)
  | .goto f => .goto (fun v => Sum.inl (Sum.inr (f v.2.1)))
  | .halt => if pair then .goto (fun _ => Sum.inr Ph2.out_sep) else .halt

def liftCfgF2 (sg : Mg.σ) (o : Option Bool) (a b c d : List Bool) (Sg : ∀ k, List (Mg.Γ k))
    (cf : TM2.Cfg Mf.Γ Mf.Λ Mf.σ) : TM2.Cfg (G2 Mf Mg) (Lab2 Mf Mg) (Var2 Mf Mg) :=
  ⟨some (cf.l.elim (Sum.inr Ph2.unload) fun l => Sum.inl (Sum.inl l)), (cf.var, sg, o),
    emb2 Mf Mg a b c d cf.stk Sg⟩

def liftCfgG2 (pair : Bool) (sf : Mf.σ) (o : Option Bool) (a b c d : List Bool)
    (Sf : ∀ k, List (Mf.Γ k)) (cg : TM2.Cfg Mg.Γ Mg.Λ Mg.σ) :
    TM2.Cfg (G2 Mf Mg) (Lab2 Mf Mg) (Var2 Mf Mg) :=
  ⟨if pair then some (cg.l.elim (Sum.inr Ph2.out_sep) fun l => Sum.inl (Sum.inr l))
   else cg.l.map fun l => Sum.inl (Sum.inr l),
    (sf, cg.var, o), emb2 Mf Mg a b c d Sf cg.stk⟩

theorem stepAux_liftF2 [DecidableEq (KK2 Mf Mg)] [DecidableEq Mf.K] (sg : Mg.σ)
    (o : Option Bool) (a b c d : List Bool) (Sg : ∀ k, List (Mg.Γ k))
    (q : TM2.Stmt Mf.Γ Mf.Λ Mf.σ) :
    ∀ (v : Mf.σ) (S : ∀ k, List (Mf.Γ k)),
    TM2.stepAux (liftF2 Mf Mg q) (v, sg, o) (emb2 Mf Mg a b c d S Sg) =
      liftCfgF2 Mf Mg sg o a b c d Sg (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S; simp only [liftF2, TM2.stepAux]
    rw [show emb2 Mf Mg a b c d S Sg (Sum.inr (Sum.inl k)) = S k from rfl, upd2_f]; exact ih _ _
  | peek k f q ih => intro v S; simp only [liftF2, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    intro v S; simp only [liftF2, TM2.stepAux]
    rw [show emb2 Mf Mg a b c d S Sg (Sum.inr (Sum.inl k)) = S k from rfl, upd2_f]; exact ih _ _
  | load f q ih => intro v S; simp only [liftF2, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftF2, TM2.stepAux]; cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

theorem stepAux_liftG2 [DecidableEq (KK2 Mf Mg)] [DecidableEq Mg.K] (pair : Bool)
    (sf : Mf.σ) (o : Option Bool) (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k))
    (q : TM2.Stmt Mg.Γ Mg.Λ Mg.σ) :
    ∀ (v : Mg.σ) (S : ∀ k, List (Mg.Γ k)),
    TM2.stepAux (liftG2 Mf Mg pair q) (sf, v, o) (emb2 Mf Mg a b c d Sf S) =
      liftCfgG2 Mf Mg pair sf o a b c d Sf (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S; simp only [liftG2, TM2.stepAux]
    rw [show emb2 Mf Mg a b c d Sf S (Sum.inr (Sum.inr k)) = S k from rfl, upd2_g]; exact ih _ _
  | peek k f q ih => intro v S; simp only [liftG2, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    intro v S; simp only [liftG2, TM2.stepAux]
    rw [show emb2 Mf Mg a b c d Sf S (Sum.inr (Sum.inr k)) = S k from rfl, upd2_g]; exact ih _ _
  | load f q ih => intro v S; simp only [liftG2, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftG2, TM2.stepAux]; cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; cases pair <;> rfl
  | halt => intro v S; cases pair <;> rfl

variable (ef : Mf.Γ Mf.k₀ ≃ Bool) (of : Mf.Γ Mf.k₁ ≃ Bool)
  (eg : Mg.Γ Mg.k₀ ≃ Bool) (og : Mg.Γ Mg.k₁ ≃ Bool)

/-- Unified program for sequential composition (`pair = false`: `g ∘ f`) and pairing
(`pair = true`: `x ↦ (f x, g x)`). -/
def prog2 (pair : Bool) : Lab2 Mf Mg → TM2.Stmt (G2 Mf Mg) (Lab2 Mf Mg) (Var2 Mf Mg)
  | Sum.inl (Sum.inl l) => liftF2 Mf Mg (Mf.m l)
  | Sum.inl (Sum.inr l) => liftG2 Mf Mg pair (Mg.m l)
  | Sum.inr Ph2.copy =>
    .pop (Sum.inl Aux2.main) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl Aux2.tmp) (fun v => v.2.2.getD false) <|
          .push (Sum.inl Aux2.tmp2) (fun v => v.2.2.getD false) (.goto fun _ => Sum.inr Ph2.copy))
        (.goto fun _ => Sum.inr Ph2.feed)
  | Sum.inr Ph2.feed =>
    .pop (Sum.inl Aux2.tmp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl Mf.k₀)) (fun v => ef.symm (v.2.2.getD false))
          (.goto fun _ => Sum.inr Ph2.feed))
        (.goto fun _ => Sum.inl (Sum.inl Mf.main))
  | Sum.inr Ph2.unload =>
    .pop (Sum.inr (Sum.inl Mf.k₁)) (fun v o => (v.1, v.2.1, o.map of)) <|
      .branch (fun v => v.2.2.isSome)
        (if pair then
          .push (Sum.inl Aux2.save) (fun v => v.2.2.getD false) (.goto fun _ => Sum.inr Ph2.unload)
        else
          .push (Sum.inl Aux2.tmp) (fun v => v.2.2.getD false) (.goto fun _ => Sum.inr Ph2.unload))
        (.goto fun _ => Sum.inr Ph2.load)
  | Sum.inr Ph2.load =>
    if pair then
      .pop (Sum.inl Aux2.tmp2) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2.isSome)
          (.push (Sum.inr (Sum.inr Mg.k₀)) (fun v => eg.symm (v.2.2.getD false))
            (.goto fun _ => Sum.inr Ph2.load))
          (.goto fun _ => Sum.inl (Sum.inr Mg.main))
    else
      .pop (Sum.inl Aux2.tmp) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.2.isSome)
          (.push (Sum.inr (Sum.inr Mg.k₀)) (fun v => eg.symm (v.2.2.getD false))
            (.goto fun _ => Sum.inr Ph2.load))
          (.goto fun _ => Sum.inl (Sum.inr Mg.main))
  | Sum.inr Ph2.out_sep =>
    .push (Sum.inr (Sum.inr Mg.k₁)) (fun _ => og.symm false)
      (.goto fun _ => Sum.inr Ph2.out_delim)
  | Sum.inr Ph2.out_delim =>
    .pop (Sum.inl Aux2.save) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr Mg.k₁)) (fun v => og.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr Mg.k₁)) (fun _ => og.symm true)
            (.goto fun _ => Sum.inr Ph2.out_delim))
        .halt

def NSeq : FinTM2 :=
  letI := Mf.kFin; letI := Mg.kFin; letI := Mf.ΛFin; letI := Mg.ΛFin
  letI := Mf.σFin; letI := Mg.σFin
  { K := KK2 Mf Mg, k₀ := Sum.inr (Sum.inl Mf.k₀), k₁ := Sum.inr (Sum.inr Mg.k₁),
    Γ := G2 Mf Mg, Λ := Lab2 Mf Mg, main := Sum.inl (Sum.inl Mf.main),
    σ := Var2 Mf Mg, initialState := (Mf.initialState, Mg.initialState, none),
    Γk₀Fin := Mf.Γk₀Fin, m := prog2 Mf Mg ef of eg og false }

def NPair : FinTM2 :=
  letI := Mf.kFin; letI := Mg.kFin; letI := Mf.ΛFin; letI := Mg.ΛFin
  letI := Mf.σFin; letI := Mg.σFin
  { K := KK2 Mf Mg, k₀ := Sum.inl Aux2.main, k₁ := Sum.inr (Sum.inr Mg.k₁),
    Γ := G2 Mf Mg, Λ := Lab2 Mf Mg, main := Sum.inr Ph2.copy,
    σ := Var2 Mf Mg, initialState := (Mf.initialState, Mg.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prog2 Mf Mg ef of eg og true }

section Runs2
variable [DecidableEq (KK2 Mf Mg)]

theorem copy2_run (pair : Bool) (sf : Mf.σ) (sg : Mg.σ) (Sf : ∀ k, List (Mf.Γ k))
    (Sg : ∀ k, List (Mg.Γ k)) :
    ∀ (l t t2 sv : List Bool) (o : Option Bool),
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og pair)))^[l.length + 1]
      (some ⟨some (Sum.inr Ph2.copy), (sf, sg, o), emb2 Mf Mg l t t2 sv Sf Sg⟩) =
    some ⟨some (Sum.inr Ph2.feed), (sf, sg, none),
      emb2 Mf Mg [] (l.reverse ++ t) (l.reverse ++ t2) sv Sf Sg⟩
  | [], t, t2, sv, o => by
    rw [List.length_nil, iter_step]; simp [prog2, upd2_main]
  | x :: l, t, t2, sv, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, upd2_main, upd2_tmp, upd2_tmp2]); rw [copy2_run pair sf sg Sf Sg l (x :: t) (x :: t2) sv (some x)]
    simp

theorem feed2_run [DecidableEq Mf.K] (pair : Bool) (sf : Mf.σ) (sg : Mg.σ)
    (Sg : ∀ k, List (Mg.Γ k)) :
    ∀ (t m t2 sv : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (o : Option Bool),
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og pair)))^[t.length + 1]
      (some ⟨some (Sum.inr Ph2.feed), (sf, sg, o), emb2 Mf Mg m t t2 sv Sf Sg⟩) =
    some ⟨some (Sum.inl (Sum.inl Mf.main)), (sf, sg, none),
      emb2 Mf Mg m [] t2 sv (Function.update Sf Mf.k₀ (t.reverse.map ef.symm ++ Sf Mf.k₀)) Sg⟩
  | [], m, t2, sv, Sf, o => by
    rw [List.length_nil, iter_step]; simp [prog2, upd2_tmp]
  | y :: t, m, t2, sv, Sf, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, upd2_tmp, upd2_f]); rw [feed2_run pair sf sg Sg t m t2 sv _ (some y)]
    simp [Function.update_idem]

theorem unload2_run_false [DecidableEq Mf.K] (sf : Mf.σ) (sg : Mg.σ)
    (Sg : ∀ k, List (Mg.Γ k)) :
    ∀ (L : List (Mf.Γ Mf.k₁)) (m t t2 sv : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (o : Option Bool),
    Sf Mf.k₁ = L →
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og false)))^[L.length + 1]
      (some ⟨some (Sum.inr Ph2.unload), (sf, sg, o), emb2 Mf Mg m t t2 sv Sf Sg⟩) =
    some ⟨some (Sum.inr Ph2.load), (sf, sg, none),
      emb2 Mf Mg m (L.reverse.map of ++ t) t2 sv (Function.update Sf Mf.k₁ []) Sg⟩
  | [], m, t, t2, sv, Sf, o, hS => by
    rw [List.length_nil, iter_step]; simp [prog2, hS, upd2_f]
  | y :: L, m, t, t2, sv, Sf, o, hS => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, hS, upd2_tmp, upd2_f]); rw [unload2_run_false sf sg Sg L m (of y :: t) t2 sv _ (some (of y)) (by simp)]
    simp [Function.update_idem]

theorem unload2_run_true [DecidableEq Mf.K] (sf : Mf.σ) (sg : Mg.σ)
    (Sg : ∀ k, List (Mg.Γ k)) :
    ∀ (L : List (Mf.Γ Mf.k₁)) (m t t2 sv : List Bool) (Sf : ∀ k, List (Mf.Γ k)) (o : Option Bool),
    Sf Mf.k₁ = L →
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og true)))^[L.length + 1]
      (some ⟨some (Sum.inr Ph2.unload), (sf, sg, o), emb2 Mf Mg m t t2 sv Sf Sg⟩) =
    some ⟨some (Sum.inr Ph2.load), (sf, sg, none),
      emb2 Mf Mg m t t2 (L.reverse.map of ++ sv) (Function.update Sf Mf.k₁ []) Sg⟩
  | [], m, t, t2, sv, Sf, o, hS => by
    rw [List.length_nil, iter_step]; simp [prog2, hS, upd2_f]
  | y :: L, m, t, t2, sv, Sf, o, hS => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, hS, upd2_save, upd2_f]); rw [unload2_run_true sf sg Sg L m t t2 (of y :: sv) _ (some (of y)) (by simp)]
    simp [Function.update_idem]

theorem load2_run_false [DecidableEq Mg.K] (sf : Mf.σ) (sg : Mg.σ)
    (Sf : ∀ k, List (Mf.Γ k)) :
    ∀ (t m t2 sv : List Bool) (Sg : ∀ k, List (Mg.Γ k)) (o : Option Bool),
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og false)))^[t.length + 1]
      (some ⟨some (Sum.inr Ph2.load), (sf, sg, o), emb2 Mf Mg m t t2 sv Sf Sg⟩) =
    some ⟨some (Sum.inl (Sum.inr Mg.main)), (sf, sg, none),
      emb2 Mf Mg m [] t2 sv Sf (Function.update Sg Mg.k₀ (t.reverse.map eg.symm ++ Sg Mg.k₀))⟩
  | [], m, t2, sv, Sg, o => by
    rw [List.length_nil, iter_step]; simp [prog2, upd2_tmp]
  | y :: t, m, t2, sv, Sg, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, upd2_tmp, upd2_g]); rw [load2_run_false sf sg Sf t m t2 sv _ (some y)]
    simp [Function.update_idem]

theorem load2_run_true [DecidableEq Mg.K] (sf : Mf.σ) (sg : Mg.σ)
    (Sf : ∀ k, List (Mf.Γ k)) :
    ∀ (t2 m t sv : List Bool) (Sg : ∀ k, List (Mg.Γ k)) (o : Option Bool),
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og true)))^[t2.length + 1]
      (some ⟨some (Sum.inr Ph2.load), (sf, sg, o), emb2 Mf Mg m t t2 sv Sf Sg⟩) =
    some ⟨some (Sum.inl (Sum.inr Mg.main)), (sf, sg, none),
      emb2 Mf Mg m t [] sv Sf (Function.update Sg Mg.k₀ (t2.reverse.map eg.symm ++ Sg Mg.k₀))⟩
  | [], m, t, sv, Sg, o => by
    rw [List.length_nil, iter_step]; simp [prog2, upd2_tmp2]
  | y :: t2, m, t, sv, Sg, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, upd2_tmp2, upd2_g]); rw [load2_run_true sf sg Sf t2 m t sv _ (some y)]
    simp [Function.update_idem]

theorem out_delim2_run [DecidableEq Mg.K] (pair : Bool) (sf : Mf.σ) (sg : Mg.σ)
    (Sf : ∀ k, List (Mf.Γ k)) :
    ∀ (sv m t t2 : List Bool) (Sg : ∀ k, List (Mg.Γ k)) (o : Option Bool),
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og pair)))^[sv.length + 1]
      (some ⟨some (Sum.inr Ph2.out_delim), (sf, sg, o), emb2 Mf Mg m t t2 sv Sf Sg⟩) =
    some ⟨none, (sf, sg, none),
      emb2 Mf Mg m t t2 [] Sf
        (Function.update Sg Mg.k₁
          (sv.reverse.flatMap (fun b => [og.symm true, og.symm b]) ++ Sg Mg.k₁))⟩
  | [], m, t, t2, Sg, o => by
    rw [List.length_nil, iter_step]; simp [prog2, upd2_save]
  | y :: sv, m, t, t2, Sg, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog2, upd2_save, upd2_g]); rw [out_delim2_run pair sf sg Sf sv m t t2 _ (some y)]
    simp [Function.update_idem]

theorem lift_stepF2 [DecidableEq Mf.K] (pair : Bool) (sg : Mg.σ) (o : Option Bool)
    (a b c d : List Bool) (Sg : ∀ k, List (Mg.Γ k)) {cf df : TM2.Cfg Mf.Γ Mf.Λ Mf.σ}
    (h : TM2.step Mf.m cf = some df) :
    TM2.step (prog2 Mf Mg ef of eg og pair) (liftCfgF2 Mf Mg sg o a b c d Sg cf) =
      some (liftCfgF2 Mf Mg sg o a b c d Sg df) := by
  rcases cf with ⟨_ | l, v, S⟩
  · simp at h
  · simp only [TM2.step] at h; cases h
    show some (TM2.stepAux (liftF2 Mf Mg (Mf.m l)) (v, sg, o) (emb2 Mf Mg a b c d S Sg)) = _
    rw [stepAux_liftF2]

theorem lift_runF2 [DecidableEq Mf.K] (pair : Bool) (sg : Mg.σ) (o : Option Bool)
    (a b c d : List Bool) (Sg : ∀ k, List (Mg.Γ k)) :
    ∀ (n : ℕ) (cf df : TM2.Cfg Mf.Γ Mf.Λ Mf.σ),
    (flip bind (TM2.step Mf.m))^[n] (some cf) = some df →
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og pair)))^[n]
        (some (liftCfgF2 Mf Mg sg o a b c d Sg cf)) =
      some (liftCfgF2 Mf Mg sg o a b c d Sg df)
  | 0, cf, df, h => by simp only [Function.iterate_zero, id, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, cf, df, h => by
    cases hc : TM2.step Mf.m cf with
    | none =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind (TM2.step Mf.m))^[n] (TM2.step Mf.m cf) = some df at h
      rw [hc, iter_none] at h; cases h
    | some cf' =>
      rw [iter_succ_of hc] at h
      rw [iter_succ_of (lift_stepF2 Mf Mg ef of eg og pair sg o a b c d Sg hc)]
      exact lift_runF2 pair sg o a b c d Sg n cf' df h

theorem lift_stepG2 [DecidableEq Mg.K] (pair : Bool) (sf : Mf.σ) (o : Option Bool)
    (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) {cg dg : TM2.Cfg Mg.Γ Mg.Λ Mg.σ}
    (h : TM2.step Mg.m cg = some dg) :
    TM2.step (prog2 Mf Mg ef of eg og pair) (liftCfgG2 Mf Mg pair sf o a b c d Sf cg) =
      some (liftCfgG2 Mf Mg pair sf o a b c d Sf dg) := by
  rcases cg with ⟨_ | l, v, S⟩
  · simp at h
  · simp only [TM2.step] at h; cases h
    have hstep : TM2.step (prog2 Mf Mg ef of eg og pair)
        (liftCfgG2 Mf Mg pair sf o a b c d Sf ⟨some l, v, S⟩) =
        some (TM2.stepAux (liftG2 Mf Mg pair (Mg.m l)) (sf, v, o) (emb2 Mf Mg a b c d Sf S)) := by
      cases pair <;> rfl
    rw [hstep, stepAux_liftG2]

theorem lift_runG2 [DecidableEq Mg.K] (pair : Bool) (sf : Mf.σ) (o : Option Bool)
    (a b c d : List Bool) (Sf : ∀ k, List (Mf.Γ k)) :
    ∀ (n : ℕ) (cg dg : TM2.Cfg Mg.Γ Mg.Λ Mg.σ),
    (flip bind (TM2.step Mg.m))^[n] (some cg) = some dg →
    (flip bind (TM2.step (prog2 Mf Mg ef of eg og pair)))^[n]
        (some (liftCfgG2 Mf Mg pair sf o a b c d Sf cg)) =
      some (liftCfgG2 Mf Mg pair sf o a b c d Sf dg)
  | 0, cg, dg, h => by simp only [Function.iterate_zero, id, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, cg, dg, h => by
    cases hc : TM2.step Mg.m cg with
    | none =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind (TM2.step Mg.m))^[n] (TM2.step Mg.m cg) = some dg at h
      rw [hc, iter_none] at h; cases h
    | some cg' =>
      rw [iter_succ_of hc] at h
      rw [iter_succ_of (lift_stepG2 Mf Mg ef of eg og pair sf o a b c d Sf hc)]
      exact lift_runG2 pair sf o a b c d Sf n cg' dg h

end Runs2

theorem init_NSeq2 (X : List (Mf.Γ Mf.k₀)) :
    initList (NSeq Mf Mg ef of eg og) X =
      liftCfgF2 Mf Mg Mg.initialState none [] [] [] [] (fun k => ([] : List (Mg.Γ k)))
        (initList Mf X) := by
  have hstk : (initList (NSeq Mf Mg ef of eg og) X).stk =
      emb2 Mf Mg [] [] [] [] (initList Mf X).stk (fun k => ([] : List (Mg.Γ k))) := by
    funext k; match k with
    | Sum.inl Aux2.main => exact init_ne (NSeq Mf Mg ef of eg og) X _ (by intro h; cases h)
    | Sum.inl Aux2.tmp => exact init_ne (NSeq Mf Mg ef of eg og) X _ (by intro h; cases h)
    | Sum.inl Aux2.tmp2 => exact init_ne (NSeq Mf Mg ef of eg og) X _ (by intro h; cases h)
    | Sum.inl Aux2.save => exact init_ne (NSeq Mf Mg ef of eg og) X _ (by intro h; cases h)
    | Sum.inr (Sum.inl k) =>
      by_cases hk : k = Mf.k₀
      · subst hk; rw [emb2_f, init_k0]; exact init_k0 (NSeq Mf Mg ef of eg og) X
      · rw [emb2_f, init_ne Mf X k hk]
        exact init_ne (NSeq Mf Mg ef of eg og) X _ (fun h => hk (Sum.inl.inj (Sum.inr.inj h)))
    | Sum.inr (Sum.inr k) => exact init_ne (NSeq Mf Mg ef of eg og) X _ (by intro h; cases h)
  show TM2.Cfg.mk _ _ (initList (NSeq Mf Mg ef of eg og) X).stk = _
  rw [hstk]; rfl

theorem halt_NSeq2 (R : List (Mg.Γ Mg.k₁)) :
    haltList (NSeq Mf Mg ef of eg og) R =
      TM2.Cfg.mk none (Mf.initialState, Mg.initialState, none)
        (emb2 Mf Mg [] [] [] [] (fun k => ([] : List (Mf.Γ k))) (haltList Mg R).stk) := by
  have hstk : (haltList (NSeq Mf Mg ef of eg og) R).stk =
      emb2 Mf Mg [] [] [] [] (fun k => ([] : List (Mf.Γ k))) (haltList Mg R).stk := by
    funext k; match k with
    | Sum.inl Aux2.main => exact halt_ne (NSeq Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inl Aux2.tmp => exact halt_ne (NSeq Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inl Aux2.tmp2 => exact halt_ne (NSeq Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inl Aux2.save => exact halt_ne (NSeq Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inr (Sum.inl k) => exact halt_ne (NSeq Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inr (Sum.inr k) =>
      by_cases hk : k = Mg.k₁
      · subst hk; rw [emb2_g, halt_k1]; exact halt_k1 (NSeq Mf Mg ef of eg og) R
      · rw [emb2_g, halt_ne Mg R k hk]
        exact halt_ne (NSeq Mf Mg ef of eg og) R _ (fun h => hk (Sum.inr.inj (Sum.inr.inj h)))
  rw [← hstk]; rfl

theorem init_NPair2 (I : List Bool) :
    initList (NPair Mf Mg ef of eg og) I =
      TM2.Cfg.mk (some (Sum.inr Ph2.copy)) (Mf.initialState, Mg.initialState, none)
        (emb2 Mf Mg I [] [] [] (fun k => ([] : List (Mf.Γ k))) (fun k => ([] : List (Mg.Γ k)))) := by
  unfold initList; congr 1; funext k
  match k with
  | Sum.inl Aux2.main => rfl
  | Sum.inl Aux2.tmp => rfl
  | Sum.inl Aux2.tmp2 => rfl
  | Sum.inl Aux2.save => rfl
  | Sum.inr (Sum.inl k) => rfl
  | Sum.inr (Sum.inr k) => rfl

theorem halt_NPair2 (R : List (Mg.Γ Mg.k₁)) :
    haltList (NPair Mf Mg ef of eg og) R =
      TM2.Cfg.mk none (Mf.initialState, Mg.initialState, none)
        (emb2 Mf Mg [] [] [] [] (fun k => ([] : List (Mf.Γ k))) (haltList Mg R).stk) := by
  have hstk : (haltList (NPair Mf Mg ef of eg og) R).stk =
      emb2 Mf Mg [] [] [] [] (fun k => ([] : List (Mf.Γ k))) (haltList Mg R).stk := by
    funext k; match k with
    | Sum.inl Aux2.main => exact halt_ne (NPair Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inl Aux2.tmp => exact halt_ne (NPair Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inl Aux2.tmp2 => exact halt_ne (NPair Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inl Aux2.save => exact halt_ne (NPair Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inr (Sum.inl k) => exact halt_ne (NPair Mf Mg ef of eg og) R _ (by intro h; cases h)
    | Sum.inr (Sum.inr k) =>
      by_cases hk : k = Mg.k₁
      · subst hk; rw [emb2_g, halt_k1]; exact halt_k1 (NPair Mf Mg ef of eg og) R
      · rw [emb2_g, halt_ne Mg R k hk]
        exact halt_ne (NPair Mf Mg ef of eg og) R _ (fun h => hk (Sum.inr.inj (Sum.inr.inj h)))
  rw [← hstk]; rfl

end PairSeqMachine

/-- Polynomial time is closed under sequential composition `x ↦ g (f x)`. -/
theorem isPolyTime_seq {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨Tf⟩ := hf
  obtain ⟨Tg⟩ := hg
  obtain ⟨B, hB⟩ : ∃ B, ∀ l, pushes (Tf.tm.m l) ≤ B := by
    let _ := Tf.tm.ΛFin
    exact ⟨∑ l, pushes (Tf.tm.m l), fun l =>
      Finset.single_le_sum (f := fun l => pushes (Tf.tm.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)⟩
  refine ⟨{ tm := NSeq Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet
            inputAlphabet := Tf.inputAlphabet
            outputAlphabet := Tg.outputAlphabet
            time := 2 * (Polynomial.X + (B : Polynomial ℕ) * Tf.time + 1) + Tf.time +
              Tg.time.comp (Polynomial.X + (B : Polynomial ℕ) * Tf.time)
            outputsFun := fun x => ?_ }⟩
  obtain ⟨⟨tf, htf⟩, htfle⟩ := Tf.outputsFun x
  obtain ⟨⟨tg, htg⟩, htgle⟩ := Tg.outputsFun (f x)
  have hf' : (flip bind (TM2.step Tf.tm.m))^[tf]
      (some (initList Tf.tm (List.map Tf.inputAlphabet.symm (bitEncode x)))) =
      some (haltList Tf.tm (List.map Tf.outputAlphabet.symm (bitEncode (f x)))) := htf
  have hg' : (flip bind (TM2.step Tg.tm.m))^[tg]
      (some (initList Tg.tm (List.map Tg.inputAlphabet.symm (bitEncode (f x))))) =
      some (haltList Tg.tm (List.map Tg.outputAlphabet.invFun (bitEncode (g (f x))))) := htg
  have htfle' : tf ≤ Tf.time.eval (bitEncode x).length := htfle
  have htgle' : tg ≤ Tg.time.eval (bitEncode (f x)).length := htgle
  clear htfle htgle htf htg
  change TM2OutputsInTime (NSeq Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet) (List.map Tf.inputAlphabet.invFun (bitEncode x))
    (some (List.map Tg.outputAlphabet.invFun (bitEncode (g (f x)))))
    (Polynomial.eval (bitEncode x).length _)
  generalize bitEncode x = I at hf' htfle' ⊢
  generalize bitEncode (f x) = O at hf' hg' htgle'
  refine ⟨⟨tg + ((O.length + 1) + ((O.length + 1) + tf)), ?_⟩, ?_⟩
  · have h1 := lift_runF2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet false Tg.tm.initialState none [] [] [] [] (fun k => ([] : List (Tg.tm.Γ k)))
      tf _ _ hf'
    have h2 := unload2_run_false Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tg.tm.Γ k)))
      (O.map Tf.outputAlphabet.symm) [] [] [] [] (haltList Tf.tm (O.map Tf.outputAlphabet.symm)).stk
      none (halt_k1 Tf.tm _)
    rw [halt_upd] at h2
    simp only [List.length_map, List.append_nil, List.map_reverse, List.map_map,
      Equiv.self_comp_symm, List.map_id] at h2
    have h3 := load2_run_false Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tf.tm.Γ k)))
      O.reverse [] [] [] (fun k => ([] : List (Tg.tm.Γ k))) none
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
    rw [init_upd] at h3
    have h4 := lift_runG2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet false Tf.tm.initialState none [] [] [] [] (fun k => ([] : List (Tf.tm.Γ k)))
      tg _ _ hg'
    have hrun := iter_trans (iter_trans (iter_trans h1 h2) h3) h4
    exact (congrArg (fun c => (flip bind (TM2.step (prog2 Tf.tm Tg.tm Tf.inputAlphabet
        Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet false)))^[tg + ((O.length + 1) +
        ((O.length + 1) + tf))] (some c))
      (init_NSeq2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
        Tg.outputAlphabet (List.map Tf.inputAlphabet.symm I))).trans
      (hrun.trans (congrArg some (halt_NSeq2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet
        Tg.inputAlphabet Tg.outputAlphabet _).symm))
  · have hO : O.length ≤ I.length + B * tf := by
      have h1 := len_run Tf.tm.m B hB Tf.tm.k₁ tf _ _ hf'
      rw [halt_k1, List.length_map] at h1
      have h2 := init_len Tf.tm (I.map Tf.inputAlphabet.symm) Tf.tm.k₁
      rw [List.length_map] at h2; omega
    have hBt : B * tf ≤ B * Tf.time.eval I.length := Nat.mul_le_mul_left B htfle'
    have hmono := poly_mono Tg.time (show O.length ≤ I.length + B * Tf.time.eval I.length by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast, Polynomial.eval_comp, Polynomial.eval_ofNat, Nat.cast_id]
    omega

/-- Polynomial time is closed under pairing `x ↦ (f x, g x)`. -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  obtain ⟨Tf⟩ := hf
  obtain ⟨Tg⟩ := hg
  obtain ⟨B, hB⟩ : ∃ B, ∀ l, pushes (Tf.tm.m l) ≤ B := by
    let _ := Tf.tm.ΛFin
    exact ⟨∑ l, pushes (Tf.tm.m l), fun l =>
      Finset.single_le_sum (f := fun l => pushes (Tf.tm.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)⟩
  refine ⟨{ tm := NPair Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Tg.outputAlphabet
            time := 3 * (Polynomial.X + 1) + 2 * (Polynomial.X + (B : Polynomial ℕ) * Tf.time + 1) +
              1 + Tf.time + Tg.time
            outputsFun := fun x => ?_ }⟩
  obtain ⟨⟨tf, htf⟩, htfle⟩ := Tf.outputsFun x
  obtain ⟨⟨tg, htg⟩, htgle⟩ := Tg.outputsFun x
  have hf' : (flip bind (TM2.step Tf.tm.m))^[tf]
      (some (initList Tf.tm (List.map Tf.inputAlphabet.symm (bitEncode x)))) =
      some (haltList Tf.tm (List.map Tf.outputAlphabet.symm (bitEncode (f x)))) := htf
  have hg' : (flip bind (TM2.step Tg.tm.m))^[tg]
      (some (initList Tg.tm (List.map Tg.inputAlphabet.symm (bitEncode x)))) =
      some (haltList Tg.tm (List.map Tg.outputAlphabet.symm (bitEncode (g x)))) := htg
  have htfle' : tf ≤ Tf.time.eval (bitEncode x).length := htfle
  have htgle' : tg ≤ Tg.time.eval (bitEncode x).length := htgle
  clear htfle htgle htf htg
  have hpair_enc : bitEncode (f x, g x) = delimit (bitEncode (f x)) ++ bitEncode (g x) := rfl
  change TM2OutputsInTime (NPair Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet) (List.map (@Equiv.invFun ((NPair Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet).Γ (NPair Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet).k₀) Bool (Equiv.refl Bool)) (bitEncode x))
    (some (List.map Tg.outputAlphabet.invFun (bitEncode (f x, g x))))
    (Polynomial.eval (bitEncode x).length _)
  rw [hpair_enc]
  generalize bitEncode x = I at hf' hg' htfle' htgle' ⊢
  generalize bitEncode (f x) = O at hf' ⊢
  generalize bitEncode (g x) = R at hg' ⊢
  refine ⟨⟨(O.length + 1) + (1 + (tg + ((I.length + 1) + ((O.length + 1) +
      (tf + ((I.length + 1) + (I.length + 1))))))), ?_⟩, ?_⟩
  · have h1 := copy2_run Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet true Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tf.tm.Γ k)))
      (fun k => ([] : List (Tg.tm.Γ k))) I [] [] [] none
    simp only [List.append_nil] at h1
    have h2 := feed2_run Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet true Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tg.tm.Γ k)))
      I.reverse [] I.reverse [] (fun k => ([] : List (Tf.tm.Γ k))) none
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
    rw [init_upd] at h2
    have h3 := lift_runF2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet true Tg.tm.initialState none [] [] I.reverse []
      (fun k => ([] : List (Tg.tm.Γ k))) tf _ _ hf'
    have h4 := unload2_run_true Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tg.tm.Γ k)))
      (O.map Tf.outputAlphabet.symm) [] [] I.reverse []
      (haltList Tf.tm (O.map Tf.outputAlphabet.symm)).stk none (halt_k1 Tf.tm _)
    rw [halt_upd] at h4
    simp only [List.length_map, List.append_nil, List.map_reverse, List.map_map,
      Equiv.self_comp_symm, List.map_id] at h4
    have h5 := load2_run_true Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tf.tm.Γ k)))
      I.reverse [] [] O.reverse (fun k => ([] : List (Tg.tm.Γ k))) none
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h5
    rw [init_upd] at h5
    have h6 := lift_runG2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet true Tf.tm.initialState none [] [] [] O.reverse
      (fun k => ([] : List (Tf.tm.Γ k))) tg _ _ hg'
    have h7 : (flip bind (TM2.step (prog2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet
        Tg.inputAlphabet Tg.outputAlphabet true)))^[1]
        (some (liftCfgG2 Tf.tm Tg.tm true Tf.tm.initialState none [] [] [] O.reverse
          (fun k => ([] : List (Tf.tm.Γ k))) (haltList Tg.tm (R.map Tg.outputAlphabet.symm)))) =
        some ⟨some (Sum.inr Ph2.out_delim), (Tf.tm.initialState, Tg.tm.initialState, none),
          emb2 Tf.tm Tg.tm [] [] [] O.reverse (fun k => ([] : List (Tf.tm.Γ k)))
            (Function.update (haltList Tg.tm (R.map Tg.outputAlphabet.symm)).stk Tg.tm.k₁
              (Tg.outputAlphabet.symm false :: R.map Tg.outputAlphabet.symm))⟩ := by
      rw [iter_succ_of]
      · rfl
      · simp [liftCfgG2, prog2, haltList, upd2_g]
    have h8 := out_delim2_run Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
      Tg.outputAlphabet true Tf.tm.initialState Tg.tm.initialState (fun k => ([] : List (Tf.tm.Γ k)))
      O.reverse [] [] []
      (Function.update (haltList Tg.tm (R.map Tg.outputAlphabet.symm)).stk Tg.tm.k₁
        (Tg.outputAlphabet.symm false :: R.map Tg.outputAlphabet.symm)) none
    simp only [List.length_reverse, List.reverse_reverse, Function.update_idem,
      Function.update_self] at h8
    rw [delim_map] at h8
    have hupd_eq : Function.update (haltList Tg.tm (R.map Tg.outputAlphabet.symm)).stk Tg.tm.k₁
        ((delimit O ++ R).map Tg.outputAlphabet.symm) =
        (haltList Tg.tm ((delimit O ++ R).map Tg.outputAlphabet.symm)).stk := by
      funext k
      by_cases hk : k = Tg.tm.k₁
      · subst hk; simp [haltList]
      · rw [Function.update_of_ne hk]; simp [haltList, hk]
    rw [hupd_eq] at h8
    have hrun := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans
      (iter_trans h1 h2) h3) h4) h5) h6) h7) h8
    have hmapI : List.map (@Equiv.invFun ((NPair Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet).Γ (NPair Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet).k₀) Bool (Equiv.refl Bool)) I = I := List.map_id I
    rw [hmapI]
    exact (congrArg (fun c => (flip bind (TM2.step (prog2 Tf.tm Tg.tm Tf.inputAlphabet
        Tf.outputAlphabet Tg.inputAlphabet Tg.outputAlphabet true)))^[_] (some c))
      (init_NPair2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet Tg.inputAlphabet
        Tg.outputAlphabet I)).trans
      (hrun.trans (congrArg some (halt_NPair2 Tf.tm Tg.tm Tf.inputAlphabet Tf.outputAlphabet
        Tg.inputAlphabet Tg.outputAlphabet _).symm))
  · have hO : O.length ≤ I.length + B * tf := by
      have h1 := len_run Tf.tm.m B hB Tf.tm.k₁ tf _ _ hf'
      rw [halt_k1, List.length_map] at h1
      have h2 := init_len Tf.tm (I.map Tf.inputAlphabet.symm) Tf.tm.k₁
      rw [List.length_map] at h2; omega
    have hBt : B * tf ≤ B * Tf.time.eval I.length := Nat.mul_le_mul_left B htfle'
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast, Polynomial.eval_ofNat, Nat.cast_id]
    omega

/- ### Bounded-Space Unary Iteration (`isPolyTime_iter`) -/

inductive AuxIt
  | main
  | cnt
  | tmp
  deriving DecidableEq

instance : Fintype AuxIt :=
  ⟨{AuxIt.main, AuxIt.cnt, AuxIt.tmp}, by intro x; cases x <;> simp⟩

inductive PhIt
  | undelim
  | copyInit
  | loadInit
  | loopChk
  | unloadM
  | reloadM
  | finUnload
  | finOut
  deriving DecidableEq

instance : Fintype PhIt :=
  ⟨{PhIt.undelim, PhIt.copyInit, PhIt.loadInit, PhIt.loopChk, PhIt.unloadM, PhIt.reloadM,
    PhIt.finUnload, PhIt.finOut}, by intro x; cases x <;> simp⟩

section IterMachine

variable (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

abbrev KKIt : Type := AuxIt ⊕ M.K

abbrev GIt : KKIt M → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev LabIt : Type := M.Λ ⊕ PhIt

abbrev VarIt : Type := M.σ × Option Bool

def embIt (a b c : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k, List (GIt M k)
  | Sum.inl AuxIt.main => a
  | Sum.inl AuxIt.cnt => b
  | Sum.inl AuxIt.tmp => c
  | Sum.inr k => S k

@[simp] theorem embIt_main (a b c : List Bool) (S : ∀ k, List (M.Γ k)) :
    embIt M a b c S (Sum.inl AuxIt.main) = a := rfl
@[simp] theorem embIt_cnt (a b c : List Bool) (S : ∀ k, List (M.Γ k)) :
    embIt M a b c S (Sum.inl AuxIt.cnt) = b := rfl
@[simp] theorem embIt_tmp (a b c : List Bool) (S : ∀ k, List (M.Γ k)) :
    embIt M a b c S (Sum.inl AuxIt.tmp) = c := rfl
@[simp] theorem embIt_m (a b c : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K) :
    embIt M a b c S (Sum.inr k) = S k := rfl

section UpdIt
variable [DecidableEq (KKIt M)]

theorem updIt_main (a b c : List Bool) (S : ∀ k, List (M.Γ k)) (l : List Bool) :
    Function.update (embIt M a b c S) (Sum.inl AuxIt.main) l = embIt M l b c S := by
  funext k; match k with
  | Sum.inl AuxIt.main => simp
  | Sum.inl AuxIt.cnt => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl AuxIt.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr k => rw [Function.update_of_ne (by simp)]; rfl

theorem updIt_cnt (a b c : List Bool) (S : ∀ k, List (M.Γ k)) (l : List Bool) :
    Function.update (embIt M a b c S) (Sum.inl AuxIt.cnt) l = embIt M a l c S := by
  funext k; match k with
  | Sum.inl AuxIt.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl AuxIt.cnt => simp
  | Sum.inl AuxIt.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr k => rw [Function.update_of_ne (by simp)]; rfl

theorem updIt_tmp (a b c : List Bool) (S : ∀ k, List (M.Γ k)) (l : List Bool) :
    Function.update (embIt M a b c S) (Sum.inl AuxIt.tmp) l = embIt M a b l S := by
  funext k; match k with
  | Sum.inl AuxIt.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl AuxIt.cnt => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl AuxIt.tmp => simp
  | Sum.inr k => rw [Function.update_of_ne (by simp)]; rfl

theorem updIt_m [DecidableEq M.K] (a b c : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (embIt M a b c S) (Sum.inr k) l = embIt M a b c (Function.update S k l) := by
  funext j; match j with
  | Sum.inl AuxIt.main => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl AuxIt.cnt => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inl AuxIt.tmp => rw [Function.update_of_ne (by simp)]; rfl
  | Sum.inr j =>
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k l j
      rw [Function.update_of_ne h]

end UpdIt

def liftMIt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GIt M) (LabIt M) (VarIt M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftMIt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftMIt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftMIt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftMIt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftMIt q₁) (liftMIt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr PhIt.unloadM)

def liftCfgIt (o : Option Bool) (a b c : List Bool) (cm : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (GIt M) (LabIt M) (VarIt M) :=
  ⟨some (cm.l.elim (Sum.inr PhIt.unloadM) Sum.inl), (cm.var, o), embIt M a b c cm.stk⟩

theorem stepAux_liftMIt [DecidableEq (KKIt M)] [DecidableEq M.K] (o : Option Bool)
    (a b c : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (S : ∀ k, List (M.Γ k)),
    TM2.stepAux (liftMIt M q) (v, o) (embIt M a b c S) =
      liftCfgIt M o a b c (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S; simp only [liftMIt, TM2.stepAux]
    rw [show embIt M a b c S (Sum.inr k) = S k from rfl, updIt_m]; exact ih _ _
  | peek k f q ih => intro v S; simp only [liftMIt, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    intro v S; simp only [liftMIt, TM2.stepAux]
    rw [show embIt M a b c S (Sum.inr k) = S k from rfl, updIt_m]; exact ih _ _
  | load f q ih => intro v S; simp only [liftMIt, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftMIt, TM2.stepAux]; cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

/-- Program for iterating `M` `u.length` times on `(u : List Bool, x : α)`.
Since `bitEncode (u : List Bool)` consists of `u.length` blocks of 3 bits (`[true, b, false]`),
`loopChk` pops 3 bits from `cnt` per iteration. -/
def progIt : LabIt M → TM2.Stmt (GIt M) (LabIt M) (VarIt M)
  | Sum.inl l => liftMIt M (M.m l)
  | Sum.inr PhIt.undelim =>
    .pop (Sum.inl AuxIt.main) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (Sum.inl AuxIt.main) (fun v o => (v.1, o)) <|
          .push (Sum.inl AuxIt.cnt) (fun v => v.2.getD false)
            (.goto fun _ => Sum.inr PhIt.undelim))
        (.load (fun v => (v.1, none)) (.goto fun _ => Sum.inr PhIt.copyInit))
  | Sum.inr PhIt.copyInit =>
    .pop (Sum.inl AuxIt.main) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl AuxIt.tmp) (fun v => v.2.getD false)
          (.goto fun _ => Sum.inr PhIt.copyInit))
        (.goto fun _ => Sum.inr PhIt.loadInit)
  | Sum.inr PhIt.loadInit =>
    .pop (Sum.inl AuxIt.tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => ei.symm (v.2.getD false))
          (.goto fun _ => Sum.inr PhIt.loadInit))
        (.goto fun _ => Sum.inr PhIt.loopChk)
  | Sum.inr PhIt.loopChk =>
    .pop (Sum.inl AuxIt.cnt) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (Sum.inl AuxIt.cnt) (fun v _ => (v.1, none)) <|
          .pop (Sum.inl AuxIt.cnt) (fun v _ => (v.1, none))
            (.goto fun _ => Sum.inl M.main))
        (.goto fun _ => Sum.inr PhIt.finUnload)
  | Sum.inr PhIt.unloadM =>
    .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl AuxIt.tmp) (fun v => v.2.getD false)
          (.goto fun _ => Sum.inr PhIt.unloadM))
        (.goto fun _ => Sum.inr PhIt.reloadM)
  | Sum.inr PhIt.reloadM =>
    .pop (Sum.inl AuxIt.tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => ei.symm (v.2.getD false))
          (.goto fun _ => Sum.inr PhIt.reloadM))
        (.goto fun _ => Sum.inr PhIt.loopChk)
  | Sum.inr PhIt.finUnload =>
    .pop (Sum.inr M.k₀) (fun v o => (v.1, o.map ei)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl AuxIt.tmp) (fun v => v.2.getD false)
          (.goto fun _ => Sum.inr PhIt.finUnload))
        (.goto fun _ => Sum.inr PhIt.finOut)
  | Sum.inr PhIt.finOut =>
    .pop (Sum.inl AuxIt.tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl AuxIt.main) (fun v => v.2.getD false)
          (.goto fun _ => Sum.inr PhIt.finOut))
        .halt

def NIter : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := KKIt M, k₀ := Sum.inl AuxIt.main, k₁ := Sum.inl AuxIt.main,
    Γ := GIt M, Λ := LabIt M, main := Sum.inr PhIt.undelim,
    σ := VarIt M, initialState := (M.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := progIt M ei eo }

section RunsIt
variable [DecidableEq (KKIt M)]

theorem undelimIt_run (s : M.σ) (S : ∀ k, List (M.Γ k)) :
    ∀ (u rest c t : List Bool) (o : Option Bool),
    (flip bind (TM2.step (progIt M ei eo)))^[u.length + 1]
      (some ⟨some (Sum.inr PhIt.undelim), (s, o), embIt M (delimit u ++ rest) c t S⟩) =
    some ⟨some (Sum.inr PhIt.copyInit), (s, none), embIt M rest (u.reverse ++ c) t S⟩
  | [], rest, c, t, o => by
    rw [List.length_nil, iter_step]; simp [delimit, progIt, updIt_main]
  | b :: u, rest, c, t, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [delimit, progIt, updIt_main, updIt_cnt]); rw [undelimIt_run s S u rest (b :: c) t (some b)]
    simp

theorem copyInitIt_run (s : M.σ) (S : ∀ k, List (M.Γ k)) :
    ∀ (l c t : List Bool) (o : Option Bool),
    (flip bind (TM2.step (progIt M ei eo)))^[l.length + 1]
      (some ⟨some (Sum.inr PhIt.copyInit), (s, o), embIt M l c t S⟩) =
    some ⟨some (Sum.inr PhIt.loadInit), (s, none), embIt M [] c (l.reverse ++ t) S⟩
  | [], c, t, o => by
    rw [List.length_nil, iter_step]; simp [progIt, updIt_main]
  | b :: l, c, t, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [progIt, updIt_main, updIt_tmp]); rw [copyInitIt_run s S l c (b :: t) (some b)]
    simp

theorem loadInitIt_run [DecidableEq M.K] (s : M.σ) :
    ∀ (t m c : List Bool) (S : ∀ k, List (M.Γ k)) (o : Option Bool),
    (flip bind (TM2.step (progIt M ei eo)))^[t.length + 1]
      (some ⟨some (Sum.inr PhIt.loadInit), (s, o), embIt M m c t S⟩) =
    some ⟨some (Sum.inr PhIt.loopChk), (s, none),
      embIt M m c [] (Function.update S M.k₀ (t.reverse.map ei.symm ++ S M.k₀))⟩
  | [], m, c, S, o => by
    rw [List.length_nil, iter_step]; simp [progIt, updIt_tmp]
  | b :: t, m, c, S, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [progIt, updIt_tmp, updIt_m]); rw [loadInitIt_run s t m c _ (some b)]
    simp [Function.update_idem]

theorem unloadMIt_run [DecidableEq M.K] (s : M.σ) :
    ∀ (L : List (M.Γ M.k₁)) (m c t : List Bool) (S : ∀ k, List (M.Γ k)) (o : Option Bool),
    S M.k₁ = L →
    (flip bind (TM2.step (progIt M ei eo)))^[L.length + 1]
      (some ⟨some (Sum.inr PhIt.unloadM), (s, o), embIt M m c t S⟩) =
    some ⟨some (Sum.inr PhIt.reloadM), (s, none),
      embIt M m c (L.reverse.map eo ++ t) (Function.update S M.k₁ [])⟩
  | [], m, c, t, S, o, hS => by
    rw [List.length_nil, iter_step]; simp [progIt, hS, updIt_m]
  | y :: L, m, c, t, S, o, hS => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [progIt, hS, updIt_tmp, updIt_m]); rw [unloadMIt_run s L m c (eo y :: t) _ (some (eo y)) (by simp)]
    simp [Function.update_idem]

theorem reloadMIt_run [DecidableEq M.K] (s : M.σ) :
    ∀ (t m c : List Bool) (S : ∀ k, List (M.Γ k)) (o : Option Bool),
    (flip bind (TM2.step (progIt M ei eo)))^[t.length + 1]
      (some ⟨some (Sum.inr PhIt.reloadM), (s, o), embIt M m c t S⟩) =
    some ⟨some (Sum.inr PhIt.loopChk), (s, none),
      embIt M m c [] (Function.update S M.k₀ (t.reverse.map ei.symm ++ S M.k₀))⟩
  | [], m, c, S, o => by
    rw [List.length_nil, iter_step]; simp [progIt, updIt_tmp]
  | b :: t, m, c, S, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [progIt, updIt_tmp, updIt_m]); rw [reloadMIt_run s t m c _ (some b)]
    simp [Function.update_idem]

theorem finUnloadIt_run [DecidableEq M.K] (s : M.σ) :
    ∀ (L : List (M.Γ M.k₀)) (m c t : List Bool) (S : ∀ k, List (M.Γ k)) (o : Option Bool),
    S M.k₀ = L →
    (flip bind (TM2.step (progIt M ei eo)))^[L.length + 1]
      (some ⟨some (Sum.inr PhIt.finUnload), (s, o), embIt M m c t S⟩) =
    some ⟨some (Sum.inr PhIt.finOut), (s, none),
      embIt M m c (L.reverse.map ei ++ t) (Function.update S M.k₀ [])⟩
  | [], m, c, t, S, o, hS => by
    rw [List.length_nil, iter_step]; simp [progIt, hS, updIt_m]
  | y :: L, m, c, t, S, o, hS => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [progIt, hS, updIt_tmp, updIt_m]); rw [finUnloadIt_run s L m c (ei y :: t) _ (some (ei y)) (by simp)]
    simp [Function.update_idem]

theorem finOutIt_run (s : M.σ) (S : ∀ k, List (M.Γ k)) :
    ∀ (t m c : List Bool) (o : Option Bool),
    (flip bind (TM2.step (progIt M ei eo)))^[t.length + 1]
      (some ⟨some (Sum.inr PhIt.finOut), (s, o), embIt M m c t S⟩) =
    some ⟨none, (s, none), embIt M (t.reverse ++ m) c [] S⟩
  | [], m, c, o => by
    rw [List.length_nil, iter_step]; simp [progIt, updIt_tmp]
  | b :: t, m, c, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [progIt, updIt_tmp, updIt_main]); rw [finOutIt_run s S t (b :: m) c (some b)]
    simp

theorem lift_stepMIt [DecidableEq M.K] (o : Option Bool) (a b c : List Bool)
    {cm dm : TM2.Cfg M.Γ M.Λ M.σ} (h : TM2.step M.m cm = some dm) :
    TM2.step (progIt M ei eo) (liftCfgIt M o a b c cm) = some (liftCfgIt M o a b c dm) := by
  rcases cm with ⟨_ | l, v, S⟩
  · simp at h
  · simp only [TM2.step] at h; cases h
    show some (TM2.stepAux (liftMIt M (M.m l)) (v, o) (embIt M a b c S)) = _
    rw [stepAux_liftMIt]

theorem lift_runMIt [DecidableEq M.K] (o : Option Bool) (a b c : List Bool) :
    ∀ (n : ℕ) (cm dm : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind (TM2.step M.m))^[n] (some cm) = some dm →
    (flip bind (TM2.step (progIt M ei eo)))^[n] (some (liftCfgIt M o a b c cm)) =
      some (liftCfgIt M o a b c dm)
  | 0, cm, dm, h => by simp only [Function.iterate_zero, id, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, cm, dm, h => by
    cases hc : TM2.step M.m cm with
    | none =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind (TM2.step M.m))^[n] (TM2.step M.m cm) = some dm at h
      rw [hc, iter_none] at h; cases h
    | some cm' =>
      rw [iter_succ_of hc] at h
      rw [iter_succ_of (lift_stepMIt M ei eo o a b c hc)]
      exact lift_runMIt o a b c n cm' dm h

end RunsIt

theorem init_NIter (I : List Bool) :
    initList (NIter M ei eo) I =
      TM2.Cfg.mk (some (Sum.inr PhIt.undelim)) (M.initialState, none)
        (embIt M I [] [] (fun k => ([] : List (M.Γ k)))) := by
  unfold initList; congr 1; funext k
  match k with
  | Sum.inl AuxIt.main => rfl
  | Sum.inl AuxIt.cnt => rfl
  | Sum.inl AuxIt.tmp => rfl
  | Sum.inr k => rfl

theorem halt_NIter (O : List Bool) :
    haltList (NIter M ei eo) O =
      TM2.Cfg.mk none (M.initialState, none)
        (embIt M O [] [] (fun k => ([] : List (M.Γ k)))) := by
  unfold haltList; congr 1; funext k
  match k with
  | Sum.inl AuxIt.main => rfl
  | Sum.inl AuxIt.cnt => rfl
  | Sum.inl AuxIt.tmp => rfl
  | Sum.inr k => rfl

end IterMachine

theorem bitEncode_listBool_length (u : List Bool) :
    (bitEncode u).length = 3 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (delimit [b] ++ bitEncode u).length = 3 * (u.length + 1)
    rw [List.length_append, length_delimit, List.length_singleton, ih]; omega

theorem bitEncode_listBool_cons (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

/-- Bounded-space polynomial-time iteration: if `step : α → α` is `IsPolyTime` and every
intermediate iterate `step^[k] x` (`k ≤ u.length`) has bit-length bounded by `S.eval |(u, x)|`,
then `(u, x) ↦ step^[u.length] x` is `IsPolyTime`. -/
theorem isPolyTime_iter {α : Type} [BitstringEncoding α]
    (step : α → α) (hstep : IsPolyTime step) (S : Polynomial ℕ)
    (hbound : ∀ (u : List Bool) (x : α) (k : ℕ), k ≤ u.length →
      (bitEncode (step^[k] x)).length ≤ S.eval (bitEncode (u, x)).length) :
    IsPolyTime (fun p : List Bool × α => step^[p.1.length] p.2) := by
  obtain ⟨Tm⟩ := hstep
  refine ⟨{ tm := NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 4 * Polynomial.X + 4 +
              Polynomial.X * (Tm.time.comp S + 2 * S + 4) + (2 * S + 4)
            outputsFun := fun ⟨u, x⟩ => ?_ }⟩
  change TM2OutputsInTime (NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet)
    (List.map (@Equiv.invFun ((NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).Γ
      (NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).k₀) Bool (Equiv.refl Bool)) (bitEncode (u, x)))
    (some (List.map (@Equiv.invFun ((NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).Γ
      (NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).k₁) Bool (Equiv.refl Bool))
      (bitEncode (step^[u.length] x)))) _
  have hmi1 : List.map (@Equiv.invFun ((NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).Γ
      (NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).k₀) Bool (Equiv.refl Bool))
      (bitEncode (u, x)) = bitEncode (u, x) := List.map_id _
  have hmi2 : List.map (@Equiv.invFun ((NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).Γ
      (NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet).k₁) Bool (Equiv.refl Bool))
      (bitEncode (step^[u.length] x)) = bitEncode (step^[u.length] x) := List.map_id _
  rw [hmi1, hmi2]
  let L := (bitEncode (u, x)).length
  have henc : bitEncode (u, x) = delimit (bitEncode u) ++ bitEncode x := rfl
  have hL_eq : L = 2 * (bitEncode u).length + 1 + (bitEncode x).length := by
    change (delimit (bitEncode u) ++ bitEncode x).length = _
    rw [List.length_append, length_delimit]
  have hu_le : u.length ≤ L := by
    have := bitEncode_listBool_length u; omega
  have hbu_le : (bitEncode u).length ≤ L := by omega
  have hbx_le : (bitEncode x).length ≤ L := by omega
  -- Helper: run `k` loop iterations on a suffix of `cnt` of length `3 * k`.
  have hloop : ∀ (k : ℕ) (c : List Bool) (y : α),
      c.length = 3 * k →
      (∀ j ≤ k, (bitEncode (step^[j] y)).length ≤ S.eval L) →
      ∃ t ≤ k * (Tm.time.eval (S.eval L) + 2 * S.eval L + 3),
        (flip bind (TM2.step (progIt Tm.tm Tm.inputAlphabet Tm.outputAlphabet)))^[t]
          (some ⟨some (Sum.inr PhIt.loopChk), (Tm.tm.initialState, none),
            embIt Tm.tm [] c [] (initList Tm.tm ((bitEncode y).map Tm.inputAlphabet.symm)).stk⟩) =
        some ⟨some (Sum.inr PhIt.loopChk), (Tm.tm.initialState, none),
          embIt Tm.tm [] [] []
            (initList Tm.tm ((bitEncode (step^[k] y)).map Tm.inputAlphabet.symm)).stk⟩ := by
    intro k
    induction k with
    | zero =>
      intro c y hc _
      cases c with
      | nil => exact ⟨0, by simp, rfl⟩
      | cons _ _ => simp at hc
    | succ k ih =>
      intro c y hc hbd
      cases c with
      | nil => simp at hc
      | cons b1 c1 =>
      cases c1 with
      | nil => simp at hc; omega
      | cons b2 c2 =>
      cases c2 with
      | nil => simp at hc; omega
      | cons b3 c' =>
      have hc' : c'.length = 3 * k := by simp at hc; omega
      obtain ⟨⟨ts, hts⟩, htsle⟩ := Tm.outputsFun y
      have hs' : (flip bind (TM2.step Tm.tm.m))^[ts]
          (some (initList Tm.tm ((bitEncode y).map Tm.inputAlphabet.symm))) =
          some (haltList Tm.tm ((bitEncode (step y)).map Tm.outputAlphabet.symm)) := hts
      have hts_le_S : ts ≤ Tm.time.eval (S.eval L) :=
        le_trans htsle (poly_mono Tm.time (hbd 0 (Nat.zero_le _)))
      have hnext_le : (bitEncode (step y)).length ≤ S.eval L := by
        simpa using hbd 1 (by omega)
      -- 1 step of loopChk popping 3 bits
      have hchk : (flip bind (TM2.step (progIt Tm.tm Tm.inputAlphabet Tm.outputAlphabet)))^[1]
          (some ⟨some (Sum.inr PhIt.loopChk), (Tm.tm.initialState, none),
            embIt Tm.tm [] (b1 :: b2 :: b3 :: c') []
              (initList Tm.tm ((bitEncode y).map Tm.inputAlphabet.symm)).stk⟩) =
          some (liftCfgIt Tm.tm none [] c' []
            (initList Tm.tm ((bitEncode y).map Tm.inputAlphabet.symm))) := by
        rw [iter_succ_of]
        · rfl
        · simp [progIt, updIt_cnt, liftCfgIt, initList]
      -- ts steps of Tm
      have hrunM := lift_runMIt Tm.tm Tm.inputAlphabet Tm.outputAlphabet none [] c' [] ts _ _ hs'
      -- unloadM + reloadM
      have hunl := unloadMIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
        ((bitEncode (step y)).map Tm.outputAlphabet.symm) [] c' []
        (haltList Tm.tm ((bitEncode (step y)).map Tm.outputAlphabet.symm)).stk none (halt_k1 Tm.tm _)
      rw [halt_upd] at hunl
      simp only [List.length_map, List.append_nil, List.map_reverse, List.map_map,
        Equiv.self_comp_symm, List.map_id] at hunl
      have hrel := reloadMIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
        (bitEncode (step y)).reverse [] c' (fun k => ([] : List (Tm.tm.Γ k))) none
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrel
      rw [init_upd] at hrel
      have hone := iter_trans (iter_trans (iter_trans hchk hrunM) hunl) hrel
      -- inductive call on step y
      have hbd' : ∀ j ≤ k, (bitEncode (step^[j] (step y))).length ≤ S.eval L := by
        intro j hj
        have hEq : step^[j] (step y) = step^[j + 1] y := by
          rw [Function.iterate_succ_apply]
        rw [hEq]
        exact hbd (j + 1) (by omega)
      obtain ⟨trest, htrest_le, htrest⟩ := ih c' (step y) hc' hbd'
      have hiter_eq : step^[k] (step y) = step^[k + 1] y := by
        rw [Function.iterate_succ_apply]
      rw [hiter_eq] at htrest
      refine ⟨trest + (((bitEncode (step y)).length + 1) +
        (((bitEncode (step y)).length + 1) + (ts + 1))), ?_, iter_trans hone htrest⟩
      rw [Nat.succ_mul]; omega
  -- Assemble full run: undelim -> copyInit -> loadInit -> loop -> finChk -> finUnload -> finOut
  have h1 := undelimIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
    (fun k => ([] : List (Tm.tm.Γ k))) (bitEncode u) (bitEncode x) [] [] none
  simp only [List.append_nil] at h1
  have h2 := copyInitIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
    (fun k => ([] : List (Tm.tm.Γ k))) (bitEncode x) (bitEncode u).reverse [] none
  simp only [List.append_nil] at h2
  have h3 := loadInitIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
    (bitEncode x).reverse [] (bitEncode u).reverse (fun k => ([] : List (Tm.tm.Γ k))) none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
  rw [init_upd] at h3
  have hloop_ex := hloop u.length (bitEncode u).reverse x
    (by rw [List.length_reverse, bitEncode_listBool_length]) (fun j hj => hbound u x j hj)
  let tloop := Classical.choose hloop_ex
  have htloop_le : tloop ≤ u.length * (Tm.time.eval (S.eval L) + 2 * S.eval L + 3) :=
    (Classical.choose_spec hloop_ex).1
  have h4 := (Classical.choose_spec hloop_ex).2
  have h5 : (flip bind (TM2.step (progIt Tm.tm Tm.inputAlphabet Tm.outputAlphabet)))^[1]
      (some ⟨some (Sum.inr PhIt.loopChk), (Tm.tm.initialState, none),
        embIt Tm.tm [] [] []
          (initList Tm.tm ((bitEncode (step^[u.length] x)).map Tm.inputAlphabet.symm)).stk⟩) =
      some ⟨some (Sum.inr PhIt.finUnload), (Tm.tm.initialState, none),
        embIt Tm.tm [] [] []
          (initList Tm.tm ((bitEncode (step^[u.length] x)).map Tm.inputAlphabet.symm)).stk⟩ := by
    rw [iter_succ_of]; · rfl
    · simp [progIt, updIt_cnt]
  have h6 := finUnloadIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
    ((bitEncode (step^[u.length] x)).map Tm.inputAlphabet.symm) [] [] []
    (initList Tm.tm ((bitEncode (step^[u.length] x)).map Tm.inputAlphabet.symm)).stk
    none (init_k0 Tm.tm _)
  have hinit_clear : Function.update
      (initList Tm.tm ((bitEncode (step^[u.length] x)).map Tm.inputAlphabet.symm)).stk Tm.tm.k₀ [] =
      fun k => ([] : List (Tm.tm.Γ k)) := by
    funext k; by_cases hk : k = Tm.tm.k₀
    · subst hk; simp
    · rw [Function.update_of_ne hk]; simp [initList, hk]
  rw [hinit_clear] at h6
  simp only [List.length_map, List.append_nil, List.map_reverse, List.map_map,
    Equiv.self_comp_symm, List.map_id] at h6
  have h7 := finOutIt_run Tm.tm Tm.inputAlphabet Tm.outputAlphabet Tm.tm.initialState
    (fun k => ([] : List (Tm.tm.Γ k))) (bitEncode (step^[u.length] x)).reverse [] [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h7
  have hfull := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans
    h1 h2) h3) h4) h5) h6) h7
  have hfin_le : (bitEncode (step^[u.length] x)).length ≤ S.eval L := hbound u x u.length le_rfl
  refine ⟨⟨(bitEncode (step^[u.length] x)).length + 1 +
      ((bitEncode (step^[u.length] x)).length + 1 +
        (1 + (tloop + ((bitEncode x).length + 1 +
          ((bitEncode x).length + 1 + ((bitEncode u).length + 1)))))), ?_⟩, ?_⟩
  · rw [henc]
    exact (congrArg (fun c => (flip bind (TM2.step (progIt Tm.tm Tm.inputAlphabet
        Tm.outputAlphabet)))^[(bitEncode (step^[u.length] x)).length + 1 +
      ((bitEncode (step^[u.length] x)).length + 1 +
        (1 + (tloop + ((bitEncode x).length + 1 +
          ((bitEncode x).length + 1 + ((bitEncode u).length + 1))))))] (some c))
      (init_NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet (delimit (bitEncode u) ++ bitEncode x))).trans
      (hfull.trans (congrArg some (halt_NIter Tm.tm Tm.inputAlphabet Tm.outputAlphabet _).symm))
  · have hmul_le : u.length * (Tm.time.eval (S.eval L) + 2 * S.eval L + 3) ≤
        L * (Tm.time.eval (S.eval L) + 2 * S.eval L + 4) :=
      Nat.mul_le_mul hu_le (by omega)
    change _ ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_ofNat]
    change _ ≤ 4 * L + 4 + L * (Tm.time.eval (S.eval L) + 2 * S.eval L + 4) + (2 * S.eval L + 4)
    omega

/- ## Section 2: Shared 4-Stack Boolean `FinTM2` Toolkit and Primitives -/

inductive Stk4
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq

instance : Fintype Stk4 :=
  ⟨{Stk4.s0, Stk4.s1, Stk4.s2, Stk4.s3}, by intro x; cases x <;> simp⟩

def mk4 (a b c d : List Bool) : Stk4 → List Bool
  | Stk4.s0 => a
  | Stk4.s1 => b
  | Stk4.s2 => c
  | Stk4.s3 => d

@[simp] theorem mk4_s0 (a b c d : List Bool) : mk4 a b c d Stk4.s0 = a := rfl
@[simp] theorem mk4_s1 (a b c d : List Bool) : mk4 a b c d Stk4.s1 = b := rfl
@[simp] theorem mk4_s2 (a b c d : List Bool) : mk4 a b c d Stk4.s2 = c := rfl
@[simp] theorem mk4_s3 (a b c d : List Bool) : mk4 a b c d Stk4.s3 = d := rfl

@[simp] theorem upd4_s0 (a b c d l : List Bool) :
    Function.update (mk4 a b c d) Stk4.s0 l = mk4 l b c d := by
  funext k; cases k <;> simp [mk4]

@[simp] theorem upd4_s1 (a b c d l : List Bool) :
    Function.update (mk4 a b c d) Stk4.s1 l = mk4 a l c d := by
  funext k; cases k <;> simp [mk4]

@[simp] theorem upd4_s2 (a b c d l : List Bool) :
    Function.update (mk4 a b c d) Stk4.s2 l = mk4 a b l d := by
  funext k; cases k <;> simp [mk4]

@[simp] theorem upd4_s3 (a b c d l : List Bool) :
    Function.update (mk4 a b c d) Stk4.s3 l = mk4 a b c l := by
  funext k; cases k <;> simp [mk4]

def mkFinTM2_4 {Λ σ : Type} [Fintype Λ] [Fintype σ]
    (main : Λ) (init : σ) (m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ σ) : FinTM2 where
  K := Stk4
  k₀ := Stk4.s0
  k₁ := Stk4.s0
  Γ _ := Bool
  Λ := Λ
  main := main
  σ := σ
  initialState := init
  m := m

theorem init_mk4 {Λ σ : Type} [Fintype Λ] [Fintype σ]
    (main : Λ) (init : σ) (m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ σ) (I : List Bool) :
    initList (mkFinTM2_4 main init m) I = ⟨some main, init, mk4 I [] [] []⟩ := by
  unfold initList mkFinTM2_4; congr 1; funext k; cases k <;> rfl

theorem halt_mk4 {Λ σ : Type} [Fintype Λ] [Fintype σ]
    (main : Λ) (init : σ) (m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ σ) (O : List Bool) :
    haltList (mkFinTM2_4 main init m) O = ⟨none, init, mk4 O [] [] []⟩ := by
  unfold haltList mkFinTM2_4; congr 1; funext k; cases k <;> rfl

theorem mkBoolPolyTime {α β Λ σ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Fintype Λ] [Fintype σ] (f : α → β)
    (main : Λ) (init : σ) (m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ σ)
    (time : Polynomial ℕ)
    (hrun : ∀ x : α, ∃ t ≤ time.eval (bitEncode x).length,
      (flip bind (TM2.step m))^[t] (some ⟨some main, init, mk4 (bitEncode x) [] [] []⟩) =
        some ⟨none, init, mk4 (bitEncode (f x)) [] [] []⟩) :
    IsPolyTime f := by
  refine ⟨{ tm := mkFinTM2_4 main init m
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := time
            outputsFun := fun x => ?_ }⟩
  refine ⟨⟨Classical.choose (hrun x), ?_⟩, (Classical.choose_spec (hrun x)).1⟩
  change (flip bind (TM2.step m))^[Classical.choose (hrun x)]
    (some (initList (mkFinTM2_4 main init m)
      (List.map (@Equiv.invFun ((mkFinTM2_4 main init m).Γ (mkFinTM2_4 main init m).k₀)
        Bool (Equiv.refl Bool)) (bitEncode x)))) =
    some (haltList (mkFinTM2_4 main init m)
      (List.map (@Equiv.invFun ((mkFinTM2_4 main init m).Γ (mkFinTM2_4 main init m).k₁)
        Bool (Equiv.refl Bool)) (bitEncode (f x))))
  have hmi1 : List.map (@Equiv.invFun ((mkFinTM2_4 main init m).Γ (mkFinTM2_4 main init m).k₀)
      Bool (Equiv.refl Bool)) (bitEncode x) = bitEncode x := List.map_id _
  have hmi2 : List.map (@Equiv.invFun ((mkFinTM2_4 main init m).Γ (mkFinTM2_4 main init m).k₁)
      Bool (Equiv.refl Bool)) (bitEncode (f x)) = bitEncode (f x) := List.map_id _
  rw [hmi1, hmi2]
  rw [init_mk4, halt_mk4]
  exact (Classical.choose_spec (hrun x)).2

/- ### Reusable `Stk4` Sub-Routines -/

section SubRoutines

theorem rev_s1_s0_halt {Λ : Type} {m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ (Option Bool)}
    {lRev : Λ}
    (hm : m lRev = (.pop Stk4.s1 (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push Stk4.s0 (fun v => v.getD false) (.goto fun _ => lRev))
        .halt)) :
    ∀ (b a c d : List Bool) (o : Option Bool),
    (flip bind (TM2.step m))^[b.length + 1]
      (some ⟨some lRev, o, mk4 a b c d⟩) =
    some ⟨none, none, mk4 (b.reverse ++ a) [] c d⟩
  | [], a, c, d, o => by
    rw [List.length_nil, iter_step]; simp [hm]
  | x :: b, a, c, d, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [hm]); rw [rev_s1_s0_halt hm b (x :: a) c d (some x)]
    simp

theorem rev_s1_s2_goto {Λ : Type} {m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ (Option Bool)}
    {lRev lNext : Λ}
    (hm : m lRev = (.pop Stk4.s1 (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push Stk4.s2 (fun v => v.getD false) (.goto fun _ => lRev))
        (.goto fun _ => lNext))) :
    ∀ (b a c d : List Bool) (o : Option Bool),
    (flip bind (TM2.step m))^[b.length + 1]
      (some ⟨some lRev, o, mk4 a b c d⟩) =
    some ⟨some lNext, none, mk4 a [] (b.reverse ++ c) d⟩
  | [], a, c, d, o => by
    rw [List.length_nil, iter_step]; simp [hm]
  | x :: b, a, c, d, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [hm]); rw [rev_s1_s2_goto hm b a (x :: c) d (some x)]
    simp

theorem drain_s0_goto {Λ : Type} {m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ (Option Bool)}
    {lDrain lNext : Λ}
    (hm : m lDrain = (.pop Stk4.s0 (fun _ o => o) <|
      .branch (fun v => v.isSome) (.goto fun _ => lDrain) (.goto fun _ => lNext))) :
    ∀ (a b c d : List Bool) (o : Option Bool),
    (flip bind (TM2.step m))^[a.length + 1]
      (some ⟨some lDrain, o, mk4 a b c d⟩) =
    some ⟨some lNext, none, mk4 [] b c d⟩
  | [], b, c, d, o => by
    rw [List.length_nil, iter_step]; simp [hm]
  | _ :: a, b, c, d, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [hm])
    exact drain_s0_goto hm a b c d _

theorem undelim_s0_s1_goto {Λ : Type}
    {m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ (Option Bool)} {lUnd lNext : Λ}
    (hm : m lUnd = (.pop Stk4.s0 (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop Stk4.s0 (fun _ o => o) <|
          .push Stk4.s1 (fun v => v.getD false) (.goto fun _ => lUnd))
        (.load (fun _ => none) (.goto fun _ => lNext)))) :
    ∀ (u rest b c d : List Bool) (o : Option Bool),
    (flip bind (TM2.step m))^[u.length + 1]
      (some ⟨some lUnd, o, mk4 (delimit u ++ rest) b c d⟩) =
    some ⟨some lNext, none, mk4 rest (u.reverse ++ b) c d⟩
  | [], rest, b, c, d, o => by
    rw [List.length_nil, iter_step]; simp [delimit, hm]
  | x :: u, rest, b, c, d, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [delimit, hm]); rw [undelim_s0_s1_goto hm u rest (x :: b) c d (some x)]
    simp

theorem skipDelim_s0_goto {Λ : Type}
    {m : Λ → TM2.Stmt (fun _ : Stk4 => Bool) Λ (Option Bool)} {lSkip lNext : Λ}
    (hm : m lSkip = (.pop Stk4.s0 (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop Stk4.s0 (fun _ _ => none) (.goto fun _ => lSkip))
        (.load (fun _ => none) (.goto fun _ => lNext)))) :
    ∀ (u rest b c d : List Bool) (o : Option Bool),
    (flip bind (TM2.step m))^[u.length + 1]
      (some ⟨some lSkip, o, mk4 (delimit u ++ rest) b c d⟩) =
    some ⟨some lNext, none, mk4 rest b c d⟩
  | [], rest, b, c, d, o => by
    rw [List.length_nil, iter_step]; simp [delimit, hm]
  | _ :: u, rest, b, c, d, o => by
    rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [delimit, hm])
    exact skipDelim_s0_goto hm u rest b c d none

end SubRoutines

/- ### Basic Combinator Primitives: `fst`, `snd`, `const`, `select`, `ite` -/

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 3) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop Stk4.s0 (fun _ o => o) <|
            .push Stk4.s1 (fun v => v.getD false) (.goto fun _ => 0))
          (.load (fun _ => none) (.goto fun _ => 1))
    | ⟨1, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome) (.goto fun _ => 1) (.goto fun _ => 2)
    | ⟨2, _⟩ => .pop Stk4.s1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push Stk4.s0 (fun v => v.getD false) (.goto fun _ => 2))
          .halt
  refine mkBoolPolyTime Prod.fst 0 none prog (2 * Polynomial.X + 3) (fun ⟨a, b⟩ => ?_)
  have h1 := undelim_s0_s1_goto (m := prog) (lUnd := 0) (lNext := 1) rfl
    (bitEncode a) (bitEncode b) [] [] [] none
  have h2 := drain_s0_goto (m := prog) (lDrain := 1) (lNext := 2) rfl
    (bitEncode b) (bitEncode a).reverse [] [] none
  have h3 := rev_s1_s0_halt (m := prog) (lRev := 2) rfl
    (bitEncode a).reverse [] [] [] none
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at h1 h2 h3
  refine ⟨_, ?_, iter_trans (iter_trans h1 h2) h3⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ 2 * (delimit (bitEncode a) ++ bitEncode b).length + 3
  rw [List.length_append, length_delimit]; omega

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let prog : Fin 2 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 2) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop Stk4.s0 (fun _ _ => none) (.goto fun _ => 0))
          (.load (fun _ => none) (.goto fun _ => 1))
    | ⟨1, _⟩ => .halt
  refine mkBoolPolyTime Prod.snd 0 none prog (Polynomial.X + 2) (fun ⟨a, b⟩ => ?_)
  have h1 := skipDelim_s0_goto (m := prog) (lSkip := 0) (lNext := 1) rfl
    (bitEncode a) (bitEncode b) [] [] [] none
  have h2 : (flip bind (TM2.step prog))^[1]
      (some ⟨some 1, none, mk4 (bitEncode b) [] [] []⟩) =
      some ⟨none, none, mk4 (bitEncode b) [] [] []⟩ := rfl
  refine ⟨_, ?_, iter_trans h1 h2⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ (delimit (bitEncode a) ++ bitEncode b).length + 2
  rw [List.length_append, length_delimit]; omega

def pushListStmt {Λ σ : Type} (l : List Bool) (next : TM2.Stmt (fun _ : Stk4 => Bool) Λ σ) :
    TM2.Stmt (fun _ : Stk4 => Bool) Λ σ :=
  l.foldr (fun b q => .push Stk4.s0 (fun _ => b) q) next

theorem stepAux_pushListStmt {Λ σ : Type} (l : List Bool)
    (next : TM2.Stmt (fun _ : Stk4 => Bool) Λ σ) (v : σ) (a b c d : List Bool) :
    TM2.stepAux (pushListStmt l next) v (mk4 a b c d) =
      TM2.stepAux next v (mk4 (l.reverse ++ a) b c d) := by
  induction l generalizing a with
  | nil => simp [pushListStmt]
  | cons x l ih =>
    simp only [pushListStmt, List.foldr_cons, TM2.stepAux, upd4_s0, mk4_s0]
    change TM2.stepAux (pushListStmt l next) v (mk4 (x :: a) b c d) = _
    rw [ih (x :: a)]; simp

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (c : β) : IsPolyTime (fun _ : α => c) := by
  let prog : Fin 2 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 2) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome) (.goto fun _ => 0) (.goto fun _ => 1)
    | ⟨1, _⟩ => pushListStmt (bitEncode c).reverse .halt
  refine mkBoolPolyTime (fun _ => c) 0 none prog (Polynomial.X + 2) (fun x => ?_)
  have h1 := drain_s0_goto (m := prog) (lDrain := 0) (lNext := 1) rfl
    (bitEncode x) [] [] [] none
  have h2 : (flip bind (TM2.step prog))^[1]
      (some ⟨some 1, none, mk4 [] [] [] []⟩) =
      some ⟨none, none, mk4 (bitEncode c) [] [] []⟩ := by
    rw [iter_succ_of]
    · rfl
    · simp only [TM2.step, prog, stepAux_pushListStmt, List.reverse_reverse, List.append_nil,
        TM2.stepAux]
  refine ⟨_, ?_, iter_trans h1 h2⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]; omega

theorem isPolyTime_select {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 5) (Option Bool)
    | ⟨0, _⟩ =>
        .pop Stk4.s0 (fun _ _ => none) <|
        .pop Stk4.s0 (fun _ o => o) <|
        .pop Stk4.s0 (fun v _ => v) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) (.goto fun _ => 1))
          (.load (fun _ => none) (.goto fun _ => 4))
    | ⟨1, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop Stk4.s0 (fun _ o => o) <|
            .push Stk4.s1 (fun v => v.getD false) (.goto fun _ => 1))
          (.load (fun _ => none) (.goto fun _ => 2))
    | ⟨2, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome) (.goto fun _ => 2) (.goto fun _ => 3)
    | ⟨3, _⟩ => .pop Stk4.s1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push Stk4.s0 (fun v => v.getD false) (.goto fun _ => 3))
          .halt
    | ⟨4, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop Stk4.s0 (fun _ _ => none) (.goto fun _ => 4))
          (.load (fun _ => none) .halt)
  refine mkBoolPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2)
    0 none prog (2 * Polynomial.X + 5) (fun ⟨b, x, y⟩ => ?_)
  have henc : bitEncode (b, (x, y)) =
      true :: b :: false :: (delimit (bitEncode x) ++ bitEncode y) := rfl
  cases b with
  | true =>
    have h0 : (flip bind (TM2.step prog))^[1]
        (some ⟨some 0, none, mk4 (bitEncode (true, (x, y))) [] [] []⟩) =
        some ⟨some 1, none, mk4 (delimit (bitEncode x) ++ bitEncode y) [] [] []⟩ := by
      rw [henc, iter_step]; simp [prog]
    have h1 := undelim_s0_s1_goto (m := prog) (lUnd := 1) (lNext := 2) rfl
      (bitEncode x) (bitEncode y) [] [] [] none
    have h2 := drain_s0_goto (m := prog) (lDrain := 2) (lNext := 3) rfl
      (bitEncode y) (bitEncode x).reverse [] [] none
    have h3 := rev_s1_s0_halt (m := prog) (lRev := 3) rfl
      (bitEncode x).reverse [] [] [] none
    simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at h1 h2 h3
    refine ⟨_, ?_, iter_trans (iter_trans (iter_trans h0 h1) h2) h3⟩
    rw [henc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      List.length_cons, List.length_append, length_delimit]
    omega
  | false =>
    have h0 : (flip bind (TM2.step prog))^[1]
        (some ⟨some 0, none, mk4 (bitEncode (false, (x, y))) [] [] []⟩) =
        some ⟨some 4, none, mk4 (delimit (bitEncode x) ++ bitEncode y) [] [] []⟩ := by
      rw [henc, iter_step]; simp [prog]
    have hskip : ∀ (u rest : List Bool) (o : Option Bool),
        (flip bind (TM2.step prog))^[u.length + 1]
          (some ⟨some 4, o, mk4 (delimit u ++ rest) [] [] []⟩) =
        some ⟨none, none, mk4 rest [] [] []⟩ := by
      intro u
      induction u with
      | nil =>
        intro rest o
        rw [List.length_nil, iter_step]; simp [delimit, prog]
      | cons z u ih =>
        intro rest o
        rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [delimit, prog])
        exact ih rest none
    refine ⟨_, ?_, iter_trans h0 (hskip (bitEncode x) (bitEncode y) none)⟩
    rw [henc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      List.length_cons, List.length_append, length_delimit]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_seq (isPolyTime_pair hc (isPolyTime_pair hf hg)) isPolyTime_select

/- ### Unary List-Length and Unary Addition -/

theorem isPolyTime_unaryLen {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate (bitEncode x).length false) := by
  let prog : Fin 2 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 2) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push Stk4.s1 (fun _ => true) <|
            .push Stk4.s1 (fun _ => false) <|
            .push Stk4.s1 (fun _ => false) (.goto fun _ => 0))
          (.goto fun _ => 1)
    | ⟨1, _⟩ => .pop Stk4.s1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push Stk4.s0 (fun v => v.getD false) (.goto fun _ => 1))
          .halt
  refine mkBoolPolyTime (fun x : α => List.replicate (bitEncode x).length false)
    0 none prog (4 * Polynomial.X + 2) (fun x => ?_)
  have h1 : ∀ (l acc : List Bool) (o : Option Bool),
      (flip bind (TM2.step prog))^[l.length + 1]
        (some ⟨some 0, o, mk4 l acc [] []⟩) =
      some ⟨some 1, none,
        mk4 [] ((bitEncode (List.replicate l.length false)).reverse ++ acc) [] []⟩ := by
    intro l
    induction l with
    | nil =>
      intro acc o
      rw [List.length_nil, iter_step]; simp [prog]; rfl
    | cons _ l ih =>
      intro acc o
      rw [List.length_cons, iter_step]; (conv_lhs => arg 3; simp [prog]); rw [ih (false :: false :: true :: acc) _]
      have hrep : bitEncode (List.replicate (l.length + 1) false) =
          true :: false :: false :: bitEncode (List.replicate l.length false) := rfl
      rw [hrep]
      simp [List.reverse_cons]
  have hp1 := h1 (bitEncode x) [] none
  simp only [List.append_nil] at hp1
  have hp2 := rev_s1_s0_halt (m := prog) (lRev := 1) rfl
    (bitEncode (List.replicate (bitEncode x).length false)).reverse [] [] [] none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hp2
  refine ⟨_, ?_, iter_trans hp1 hp2⟩
  rw [bitEncode_listBool_length, List.length_replicate]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (u v : List α) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  change (((u ++ v).map bitEncode).map delimit).flatten =
    ((u.map bitEncode).map delimit).flatten ++ ((v.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

theorem isPolyTime_listAppend {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  let prog : Fin 2 → TM2.Stmt (fun _ : Stk4 => Bool) (Fin 2) (Option Bool)
    | ⟨0, _⟩ => .pop Stk4.s0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop Stk4.s0 (fun _ o => o) <|
            .push Stk4.s1 (fun v => v.getD false) (.goto fun _ => 0))
          (.load (fun _ => none) (.goto fun _ => 1))
    | ⟨1, _⟩ => .pop Stk4.s1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push Stk4.s0 (fun v => v.getD false) (.goto fun _ => 1))
          .halt
  refine mkBoolPolyTime (fun p : List α × List α => p.1 ++ p.2)
    0 none prog (2 * Polynomial.X + 2) (fun ⟨u, v⟩ => ?_)
  have h1 := undelim_s0_s1_goto (m := prog) (lUnd := 0) (lNext := 1) rfl
    (bitEncode u) (bitEncode v) [] [] [] none
  have h2 := rev_s1_s0_halt (m := prog) (lRev := 1) rfl
    (bitEncode u).reverse (bitEncode v) [] [] none
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at h1 h2
  rw [bitEncode_list_append]
  refine ⟨_, ?_, iter_trans h1 h2⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]; change _ ≤ 2 * (delimit (bitEncode u) ++ bitEncode v).length + 2
  rw [List.length_append, length_delimit]; omega

end OMA.Helpers

end BayesSearch
