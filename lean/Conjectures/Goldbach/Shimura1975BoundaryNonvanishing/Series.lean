import Mathlib
open Filter Topology
namespace ShimBoundary

noncomputable def d (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n+2 => a * d a (n+1) - d a n

lemma invD (a : ℝ) (n : ℕ) :
    d a n ^ 2 + d a (n+1) ^ 2 - a * d a n * d a (n+1) = 1 := by
  induction n with
  | zero => simp [d, sq]
  | succ n ih =>
    rw [show n.succ + 1 = n+2 by rfl, d]
    convert ih using 1
    ring

lemma recD (a : ℝ) (n : ℕ) :
    d a (n+2)^2 - (a^2-2) * d a (n+1)^2 + d a n ^ 2 = 2 := by
  rw [d]
  linear_combination 2 * invD a n

lemma boundD (a : ℝ) (n : ℕ) : |d a n| ≤ (|a|+1)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [d]
  | one => simp [d]
  | more n ih ik =>
    rw [d]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have h := pow_le_pow_right₀ (show 1 ≤ |a|+1 by simp) (Nat.le_succ n)
    calc
      _ ≤ |a| * (|a|+1)^(n+1) + (|a|+1)^(n+1) := by gcongr; exact ih.trans h
      _ = _ := by rw [pow_succ _ (n+1)]; ring

noncomputable def ds (a u : ℝ) := ∑' n : ℕ, d a n ^ 2 * u^n

lemma dsSum (a u : ℝ) (hu : 0 < u) (ha : (|a|+1)^2 * u < 1) :
    HasSum (fun n : ℕ => d a n ^ 2 * u^n) (ds a u) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (summable_geometric_of_lt_one (by positivity) ha)
  intro n
  rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, ← sq_abs (d a n)]
  gcongr
  exact boundD a n

lemma dsPos (a u : ℝ) (hu : 0 < u) (ha : (|a|+1)^2 * u < 1) :
    1 ≤ ds a u := by
  simpa [d, ds] using (dsSum a u hu ha).summable.le_tsum 0 (fun _ _ => by positivity)

lemma dsId (a u : ℝ) (hu : 0 < u) (hu' : u < 1) (ha : (|a|+1)^2 * u < 1) :
    (1-u)^2 * (1 - (a^2-2)*u + u^2) * ds a u = 1-u^2 := by
  let v := fun n : ℕ => d a n ^ 2 * u^n
  have h : HasSum v (ds a u) := dsSum a u hu ha
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  have e := (h2.sub (h1.mul_left ((a^2-2)*u))).add (h.mul_left (u^2))
  have q := (hasSum_geometric_of_lt_one hu.le hu').mul_left (2*u^2)
  have r := e.unique (q.congr_fun (by
    intro n
    dsimp [v]
    rw [pow_add u n 2, pow_succ u n]
    linear_combination u^n * u^2 * recD a n))
  simp [v, Finset.sum_range_succ, d] at r
  have hn : 1-u ≠ 0 := by linarith
  field_simp at r
  linear_combination (1-u) * r

end ShimBoundary
