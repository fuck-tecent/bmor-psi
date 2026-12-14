import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial
namespace TwinPoly
noncomputable section
def P (n : ℕ) : Polynomial ℤ := X^2+X+C (n:ℤ)

lemma pd (n : ℕ) : (P n).natDegree = 2 := by
  unfold P
  rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  · simp
  · rw [natDegree_add_eq_left_of_natDegree_lt (by simp : (X:Polynomial ℤ).natDegree < (X^2:Polynomial ℤ).natDegree)]
    simp

lemma pc (n : ℕ) (hn : n.Prime) (i : ℕ) (hi : i ≤ 2) : 1 ≤ (P n).coeff i := by
  have := hn.two_le
  interval_cases i <;> norm_num [P, coeff_X_pow,coeff_X,coeff_C] <;> omega

lemma irr (n : ℕ) (hn : n.Prime) : Irreducible (P n) := by
  have hm : (P n).Monic := by
    rw [Monic,leadingCoeff,pd]
    norm_num [P,coeff_X_pow,coeff_X,coeff_C]
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [pd]) (by rw [pd];decide),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro x h
  simp [IsRoot,P] at h
  have hh : (2:ℤ) ≤ (n:ℤ) := by exact_mod_cast hn.two_le
  nlinarith [sq_nonneg (2*x+1)]

lemma v0 (n : ℕ) : ((P n).eval 0).natAbs = n := by simp [P]
lemma v1 (n : ℕ) : ((P n).eval 1).natAbs = n+2 := by
  simp [P]
  omega

lemma delta (g : Polynomial ℤ) (hd : g.natDegree = 2)
    (hp : ∀ i ≤ 2, 1 ≤ g.coeff i) : 2 + g.eval 0 ≤ g.eval 1 ∧ 1 ≤ g.eval 0 := by
  rw [eval_eq_sum_range,eval_eq_sum_range,hd]
  norm_num [Finset.sum_range_succ]
  constructor <;> linarith [hp 0 (by decide),hp 1 (by decide),hp 2 (by decide)]
end
end TwinPoly
open TwinPoly

theorem Conjectures.Goldbach.AgfPolyDualEvalBoundaryTwinPrimeGoldbachEquiv : (by
  classical
  exact ∀ m : ℕ, 3 ≤ m →
    ((∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = 2 * m) ↔
      (∃ g h : Polynomial ℤ,
        g.natDegree = 2 ∧ h.natDegree = 2 ∧
        (∀ k : ℕ, k ≤ 2 → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
        Irreducible g ∧ Irreducible h ∧
        (Polynomial.eval 0 g).natAbs.Prime ∧ (Polynomial.eval 0 h).natAbs.Prime ∧
        (Polynomial.eval 1 g).natAbs.Prime ∧ (Polynomial.eval 1 h).natAbs.Prime ∧
        g + h = Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * (m : ℤ))))) := by
  intro m _
  constructor
  · rintro ⟨p,q,hp,hp',hq,hq',he⟩
    refine ⟨P p,P q,pd p,pd q,fun k h => ⟨pc p hp k h,pc q hq k h⟩,irr p hp,irr q hq,?_,?_,?_,?_,?_⟩
    · rwa [v0]
    · rwa [v0]
    · rwa [v1]
    · rwa [v1]
    · have h : (p:ℤ)+q = 2*m := by exact_mod_cast he
      unfold P
      rw [← h,map_add]
      norm_num
      ring
  · rintro ⟨g,h,dg,dh,hp,_,_,hg,hh,hg',hh',he⟩
    have h0 := congrArg (Polynomial.eval (0:ℤ)) he
    have h1 := congrArg (Polynomial.eval (1:ℤ)) he
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow] at h0 h1
    norm_num at h0 h1
    obtain ⟨ga,gb⟩ := delta g dg (fun i hi => (hp i hi).1)
    obtain ⟨ha,hb⟩ := delta h dh (fun i hi => (hp i hi).2)
    refine ⟨(g.eval 0).natAbs,(h.eval 0).natAbs,hg,?_,hh,?_,?_⟩
    · rwa [show (g.eval 0).natAbs+2 = (g.eval 1).natAbs by omega]
    · rwa [show (h.eval 0).natAbs+2 = (h.eval 1).natAbs by omega]
    · omega
