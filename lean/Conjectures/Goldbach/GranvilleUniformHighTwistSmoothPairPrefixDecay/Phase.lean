import Mathlib

namespace GranTwist

noncomputable section

def smoothMask (N θ : ℝ) (b : Bool) (n : ℕ) : ℂ :=
  if b then if n ∈ Nat.smoothNumbers (⌊N ^ θ⌋₊ + 1) then 1 else 0 else 1

def g (N θ T : ℝ) (b : Bool) (n : ℕ) : ℂ :=
  if n = 0 then 0 else smoothMask N θ b n *
    Complex.exp (((T * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

theorem g_zero (N θ T : ℝ) (b : Bool) : g N θ T b 0 = 0 := by
  simp [g]

theorem norm_g_le (N θ T : ℝ) (b : Bool) (n : ℕ) : ‖g N θ T b n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, g_zero]
  rw [g, ite_eq_right hn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold smoothMask
  split_ifs <;> simp

private theorem smoothMask_mul (N θ : ℝ) (b : Bool) (m n : ℕ) :
    smoothMask N θ b (m * n) = smoothMask N θ b m * smoothMask N θ b n := by
  have hm (k : ℕ) : m * n ∈ Nat.smoothNumbers k ↔
      m ∈ Nat.smoothNumbers k ∧ n ∈ Nat.smoothNumbers k :=
    ⟨fun h => ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right _ _),
        Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left _ _)⟩,
      fun h => Nat.mul_mem_smoothNumbers h.1 h.2⟩
  unfold smoothMask
  simp only [hm]
  split_ifs <;> simp_all

theorem g_mul (N θ T : ℝ) (b : Bool) (m n : ℕ) :
    g N θ T b (m * n) = g N θ T b m * g N θ T b n := by
  by_cases hm : m = 0
  · simp [hm, g_zero]
  by_cases hn : n = 0
  · simp [hn, g_zero]
  simp only [g, ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn),
    smoothMask_mul, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn),
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem g_of_le {N θ : ℝ} (T : ℝ) (b : Bool) {n : ℕ} (hn : 0 < n) (hs : (n:ℝ) ≤ N ^ θ) :
    g N θ T b n = Complex.exp (((T * Real.log n : ℝ) : ℂ) * Complex.I) := by
  have hs' := Nat.mem_smoothNumbers_of_lt hn (Nat.lt_succ_of_le (Nat.le_floor hs))
  simp [g, hn.ne', smoothMask, hs']

theorem g_prime {N θ : ℝ} (T : ℝ) (b : Bool) {p : ℕ} (hp : p.Prime) (hs : (p:ℝ) ≤ N ^ θ) :
    g N θ T b p = Complex.exp (((T * Real.log p : ℝ) : ℂ) * Complex.I) :=
  g_of_le T b hp.pos hs

theorem g_cancel_small {N θ : ℝ} (T : ℝ) (u v : Bool) {p : ℕ} (hp : 0 < p) (hs : (p:ℝ) ≤ N ^ θ) :
    g N θ (-T) u p * g N θ T v p = 1 := by
  rw [g_of_le (-T) u hp hs, g_of_le T v hp hs, ← Complex.exp_add, neg_mul,
    Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]

theorem g_cancel {N θ : ℝ} (T : ℝ) (u v : Bool) {p : ℕ} (hp : p.Prime) (hs : (p:ℝ) ≤ N ^ θ) :
    g N θ (-T) u p * g N θ T v p = 1 :=
  g_cancel_small T u v hp.pos hs

theorem pair_eq (N θ T : ℝ) (u v : Bool) (h : ℕ) {n : ℕ} (hn : 0 < n) :
    smoothMask N θ u n * smoothMask N θ v (n + h) *
      Complex.exp (((T * Real.log (((n+h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
    g N θ (-T) u n * g N θ T v (n+h) := by
  have hnh : 0 < n+h := by omega
  rw [g, ite_eq_right hn.ne', g, ite_eq_right hnh.ne', mul_mul_mul_comm _ _ (smoothMask N θ v (n+h)),
    ← Complex.exp_add, Real.log_div (Nat.cast_ne_zero.mpr hnh.ne') (Nat.cast_ne_zero.mpr hn.ne')]
  push_cast
  ring_nf

theorem sum_eq (N Y θ T : ℝ) (u v : Bool) (h : ℕ) :
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, smoothMask N θ u n * smoothMask N θ v (n+h) *
      Complex.exp (((T * Real.log (((n+h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) =
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, g N θ (-T) u n * g N θ T v (n+h) :=
  Finset.sum_congr rfl fun _ hn => pair_eq N θ T u v h (Finset.mem_Icc.mp hn).1

end
end GranTwist
