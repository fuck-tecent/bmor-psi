import Mathlib

open Finset

namespace DyadicTransfer

-- Prefixes at adjacent scales differ by at most one complete block.
private lemma block (P y j : ℕ) (hy : y ≤ P)
    (a : ℕ → ℕ → ℂ) (ha : ∀ l r : ℕ, P ≤ l → l ≤ r → a P l + a l r = a P r) :
    ((a P (P+y/2^j*2^j)).re - (a P (P+y/2^(j+1)*2^(j+1))).re)^2 ≤
      ∑ t ∈ range (P/2^j + 1), ‖a (P+t*2^j) (min (2*P) (P+(t+1)*2^j))‖^2 := by
  let t := y / 2^j / 2 * 2
  have he : y/2^(j+1)*2^(j+1) = t*2^j := by
    unfold t
    rw [Nat.div_div_eq_div_mul, pow_succ]
    ring
  have hb : y / 2^j = t ∨ y / 2^j = t+1 := by unfold t; omega
  have ht : t ∈ range (P/2^j + 1) := by
    have : y / 2^j ≤ P / 2^j := Nat.div_le_div_right hy
    rw [mem_range]
    omega
  rw [he]
  rcases hb with h|h
  · rw [h, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · have hb := Nat.div_mul_le_self y (2^j)
    rw [h] at hb
    have hm : P + (t+1)*2^j ≤ 2*P := by omega
    have hs := ha (P+t*2^j) (P+(t+1)*2^j) (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) _)
    rw [h, ← hs, Complex.add_re, add_sub_cancel_left]
    refine le_trans ?_ (single_le_sum
      (f := fun u => ‖a (P+u*2^j) (min (2*P) (P+(u+1)*2^j))‖^2)
      (fun _ _ => sq_nonneg _) ht)
    rw [min_eq_right hm, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

private lemma levels {P : ℕ} (hp : 3 ≤ P) :
    ((Nat.log 2 P + 1 : ℕ):ℝ) ≤ 4 * Real.log P := by
  have hl : 1/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have h₁ : (1:ℝ) ≤ Nat.log 2 P := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ P by omega)
  have h₂ : (2:ℝ) ^ Nat.log 2 P ≤ P := by
    exact_mod_cast Nat.pow_log_le_self 2 (show P ≠ 0 by omega)
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at h₃
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α := ℝ) (Nat.log 2 P))]

end DyadicTransfer

set_option maxHeartbeats 1000000 in
theorem Conjectures.QuadraticPrimes.PrimeRootDyadicMaximalTransfer : (by
  classical
  exact
    let roots := fun p : ℕ => (Finset.range p).filter fun r => p ∣ r^2+1
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    let z := fun p h : ℕ => (Real.log p:ℂ) * ∑ r ∈ roots p, e ((h:ℝ)*r/p)

    ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ P : ℕ, 3 ≤ P →
      let H := Nat.sqrt (Nat.sqrt (2*P))
      let A := fun l r h : ℕ => ∑ p ∈ (Finset.Ioc l r).filter Nat.Prime, z p h
      let B := fun j t h : ℕ => A (P+t*2^j) (min (2*P) (P+(t+1)*2^j)) h
      (∀ j : ℕ, 2^j ≤ P →
        (∑ t ∈ Finset.range (P / 2^j + 1), ∑ h ∈ Finset.Icc 1 H, ‖B j t h‖^2)
          ≤ C * (P:ℝ)^(7/4:ℝ) / Real.log P^4) →
        ∀ Y : ℕ → ℕ, (∀ h ∈ Finset.Icc 1 H, P ≤ Y h ∧ Y h ≤ 2*P) →
          (∑ h ∈ Finset.Icc 1 H, (A P (Y h) h).re^2) ≤
            D * (P:ℝ)^(7/4:ℝ) / Real.log P^2) := by
  intro roots e z C hC
  refine ⟨16*C, by positivity, ?_⟩
  intro P hP H A B hB Y hY
  have ha (h l r : ℕ) (hl : P ≤ l) (hr : l ≤ r) :
      A P l h + A l r h = A P r h := by
    unfold A
    simp only [sum_filter]
    exact sum_Ioc_consecutive _ hl hr
  let N := Nat.log 2 P + 1
  let f := fun h j : ℕ => (A P (P+(Y h-P)/2^j*2^j) h).re
  have step (h : ℕ) (hh : h ∈ Icc 1 H) :
      (A P (Y h) h).re^2 ≤ (N:ℝ) *
        ∑ j ∈ range N, (f h j - f h (j+1))^2 := by
    have hh' := hY h hh
    have hlt : Y h - P < 2^N := lt_of_le_of_lt (by omega : Y h - P ≤ P)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    have h₀ : f h 0 = (A P (Y h) h).re := by
      simp [f,Nat.add_sub_of_le hh'.1]
    have hN : f h N = 0 := by simp [f,Nat.div_eq_of_lt hlt,A]
    have hs := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
      (fun j => f h j - f h (j+1))
    simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
      sum_range_sub', h₀, hN, sub_zero] using hs
  let U := C*(P:ℝ)^(7/4:ℝ) / Real.log P^4
  have scale (j : ℕ) (hj : j ∈ range N) :
      (∑ h ∈ Icc 1 H, (f h j - f h (j+1))^2) ≤ U := by
    have hj' : j ≤ Nat.log 2 P := Nat.le_of_lt_succ (mem_range.mp hj)
    have hb : 2^j ≤ P := (Nat.pow_le_pow_right (by decide : 0 < 2) hj').trans
      (Nat.pow_log_le_self _ (by omega))
    have ht := hB j hb
    rw [sum_comm] at ht
    refine le_trans (sum_le_sum ?_) ht
    intro h hh
    have hy := hY h hh
    exact DyadicTransfer.block P (Y h-P) j (by omega)
      (fun l r => A l r h) (ha h)
  have hp : (1:ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlog := Real.log_pos hp
  have hu : 0 ≤ U := by unfold U; positivity
  calc
    _ ≤ ∑ h ∈ Icc 1 H, (N:ℝ) * ∑ j ∈ range N, (f h j - f h (j+1))^2 :=
      sum_le_sum step
    _ = (N:ℝ) * ∑ j ∈ range N, ∑ h ∈ Icc 1 H, (f h j - f h (j+1))^2 := by
      rw [← mul_sum,sum_comm]
    _ ≤ (N:ℝ) * ∑ _j ∈ range N, U :=
      mul_le_mul_of_nonneg_left (sum_le_sum scale) (Nat.cast_nonneg _)
    _ = (N:ℝ)^2 * U := by rw [sum_const,card_range,nsmul_eq_mul,pow_two,mul_assoc]
    _ ≤ (4 * Real.log P)^2 * U :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (DyadicTransfer.levels hP) _) hu
    _ = _ := by
      unfold U
      field_simp
      ring

