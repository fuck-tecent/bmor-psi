import Conjectures.Goldbach.Anon13Eventual.ApIndexLocal
import Conjectures.Goldbach.Anon13Eventual.ApJumpLocal
import Conjectures.Goldbach.Anon13Eventual.ApJumps

noncomputable section
namespace AP.Q
open Polynomial Finset Filter
open scoped Topology

private theorem ciAt_swap (p q : ℝ[X]) (x : ℝ) :
    ciAt p q x + ciAt q p x =
      sg ((restAt p x * restAt q x).eval x) -
        (-1) ^ (p.rootMultiplicity x + q.rootMultiplicity x) *
          sg ((restAt p x * restAt q x).eval x) := by
  rw [eval_mul]
  rcases lt_trichotomy (p.rootMultiplicity x) (q.rootMultiplicity x) with h | h | h
  · simp only [ciAt, h, h.not_gt, ite_true, ite_false, zero_add,
      mul_comm ((restAt q x).eval x), add_comm (q.rootMultiplicity x)]
  · have he : (-1 : ℤ) ^ (q.rootMultiplicity x + q.rootMultiplicity x) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp [ciAt, h, he]
  · simp [ciAt, h, h.not_gt]

private theorem ci_ambient (p q : ℝ[X]) {S : Finset ℝ} (hs : p.roots.toFinset ⊆ S) :
    ci p q = ∑ x ∈ S, ciAt p q x := by
  refine sum_subset hs ?_
  intro x _ hx
  have ht : ¬q.rootMultiplicity x < p.rootMultiplicity x := by
    intro h
    obtain ⟨hp, hr⟩ := rootMultiplicity_pos'.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    exact hx (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr))
  exact ite_eq_right ht

/-- Swapping the numerator and denominator leaves exactly the sign change at infinity. -/
theorem ci_swap (p q : ℝ[X]) :
    ci p q + ci q p = infSign (p*q) true - infSign (p*q) false := by
  by_cases hp : p = 0
  · simp [hp, ci_zero_left, ci_zero_right, infSign]
  by_cases hq : q = 0
  · simp [hq, ci_zero_left, ci_zero_right, infSign]
  have hpq := mul_ne_zero hp hq
  have hu : (p*q).roots.toFinset = p.roots.toFinset ∪ q.roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
  have he (x : ℝ) :
      (X - C x) ^ (p.rootMultiplicity x + q.rootMultiplicity x) *
        (restAt p x * restAt q x) = p*q := by
    rw [pow_add, mul_mul_mul_comm, restAt_factor, restAt_factor]
  have hn (x : ℝ) : (restAt p x * restAt q x).eval x ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (restAt_ne hp x) (restAt_ne hq x)
  rw [ci_ambient p q (S := (p*q).roots.toFinset) (by rw [hu]; exact subset_union_left),
    ci_ambient q p (S := (p*q).roots.toFinset) (by rw [hu]; exact subset_union_right),
    ← sum_add_distrib]
  simp_rw [ciAt_swap]
  refine sum_jumps (p*q) hpq (fun x => sg ((restAt p x * restAt q x).eval x))
    (fun x => (-1) ^ (p.rootMultiplicity x + q.rootMultiplicity x) *
      sg ((restAt p x * restAt q x).eval x)) ?_ ?_
  · intro x
    have hr := sign_pow_right x (p.rootMultiplicity x + q.rootMultiplicity x) _ (hn x)
    rw [he x] at hr
    exact hr
  · intro x
    have hl := sign_pow_left x (p.rootMultiplicity x + q.rootMultiplicity x) _ (hn x)
    rw [he x] at hl
    exact hl

end AP.Q
