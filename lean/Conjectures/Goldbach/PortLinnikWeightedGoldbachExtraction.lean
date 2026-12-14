import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat

/- Independent implementation. Mathematical source
   https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1+1/OnePlusOne/ShortInterval/FejerReduction.lean -/

theorem Conjectures.Goldbach.PortLinnikWeightedGoldbachExtraction : (by
  classical
  exact
    let goldbach : ℕ → Prop := fun N =>
        Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
    let indicator : ℕ → ℝ := fun N =>
      @ite ℝ (goldbach N) (Classical.propDecidable (goldbach N)) 1 0
    show Prop from
      ∀ (X H : ℝ), 4 ≤ X → 0 ≤ H →
      ∀ W : ℕ → ℝ, (∀ N, 0 ≤ W N) →
        0 < ∑ N ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + H)), W N * indicator N →
        ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + H ∧ goldbach N) := by
  classical
  intro goldbach indicator
  refine fun X H hx hh W _ h => ?_
  obtain ⟨n,hn,hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  have hg : goldbach n := by
    by_contra hfalse
    have hi : indicator n = 0 := by unfold indicator; exact ite_eq_right hfalse
    exact hpos (by rw [hi,mul_zero])
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
  have h0 : 0 ≤ X+H := add_nonneg ((by norm_num : (0:ℝ)≤4).trans hx) hh
  exact ⟨n,(Nat.ceil_le.mp ha), (Nat.le_floor_iff h0).mp hb, hg⟩
