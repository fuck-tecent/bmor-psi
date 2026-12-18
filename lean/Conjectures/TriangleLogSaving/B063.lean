import Mathlib

open Real

theorem Conjectures.TriangleLogSaving.B063 : (∀ (C0 D k0 : ℝ) (T : ℕ → ℝ) (N1 N2 : ℝ → ℝ),
  0 ≤ C0 → 0 ≤ D →
  Monotone N1 → Monotone N2 →
  (∀ j : ℕ, 1 ≤ j → (j : ℝ) < T j ∧ T j < (j : ℝ) + 1) →
  (∀ t : ℝ, 0 ≤ t → N2 (t + 2) - N2 t ≤ C0 * Real.log (2 + t)) →
  (∀ j : ℕ, 1 ≤ j → |2 * N1 (T j) - 2 * N2 (T j) + k0| ≤ D * Real.log (2 + (j : ℝ))) →
  ∀ t : ℝ, 2 ≤ t →
    |N1 t - N2 t| ≤ (D + C0 + |k0| + 1) * Real.log (2 + t)) := by

  intro C D k T A B hc hd ha hb ht hC hD t h
  let i := ⌊t⌋₊ - 1
  let j := ⌊t⌋₊ + 1
  have f : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using h)
  have hi : 1 ≤ i := by unfold i; omega
  have hj : 1 ≤ j := by unfold j; omega
  have fi : (i:ℝ) = (⌊t⌋₊:ℝ) - 1 := by unfold i; rw [Nat.cast_sub (by omega),Nat.cast_one]
  have fj : (j:ℝ) = (⌊t⌋₊:ℝ) + 1 := by unfold j; simp
  have h1 := Nat.floor_le (by linarith : 0 ≤ t)
  have h2 := Nat.lt_floor_add_one t
  have L : 1 ≤ log (2+t) := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have G (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ x+2) (hxy : x ≤ t) :
      B y - B x ≤ C * log (2+t) := by
    have p := mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < 2+x)
      (by linarith : 2+x ≤ 2+t)) hc
    linarith [hb hy,hC x hx]
  have E (n : ℕ) (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ t+1) :
      |2 * A (T n) - 2 * B (T n) + k| ≤ 2 * D * log (2+t) := by
    apply (hD n hn).trans
    have ll := log_le_log (by positivity : 0 < 2+(n:ℝ))
      (by nlinarith : 2+(n:ℝ) ≤ (2+t)*(2+t))
    rw [log_mul (by linarith) (by linarith)] at ll
    linarith [mul_le_mul_of_nonneg_left ll hd]
  have li := ht i hi
  have lj := ht j hj
  have l : T i ≤ t := by linarith [li.2]
  have u : t ≤ T j := by linarith [lj.1]
  have sk := mul_le_mul_of_nonneg_left L (abs_nonneg k)
  apply abs_le.mpr
  constructor
  · have e := (abs_le.mp (E i hi (by linarith))).1
    have b := G (T i) t (by linarith [li.1]) (by linarith [li.1]) l
    linarith only [e,b,sk,le_abs_self k,ha l,L,abs_nonneg k]
  · have e := (abs_le.mp (E j hj (by linarith))).2
    have b := G t (T j) (by linarith) (by linarith [lj.2]) le_rfl
    linarith only [e,b,sk,neg_le_abs k,ha u,L,abs_nonneg k]