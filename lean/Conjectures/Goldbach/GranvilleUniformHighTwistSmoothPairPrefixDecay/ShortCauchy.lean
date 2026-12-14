import Mathlib

/-! Passage from the even-length second moment to a first moment at any length. -/

namespace GranTwist

open Finset

private noncomputable def waveTerm (f : ℕ → ℂ) (α : ℝ) (n : ℕ) : ℂ :=
  f n * Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ) * α : ℝ))

private theorem abs_shift (f : ℕ → ℂ) (α : ℝ) (v D : ℕ) :
    ‖∑ m ∈ Icc 1 D, f (v + m) *
      Complex.exp (((2 * Real.pi * α * (m:ℝ) : ℝ) : ℂ) * Complex.I)‖ =
    ‖∑ n ∈ Ioc v (v + D), waveTerm f α n‖ := by
  let z := Complex.exp (((2 * Real.pi * α * (v:ℝ) : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [← mul_one ‖_‖, ← hz, ← norm_mul, Finset.sum_mul]
  apply congrArg (fun w : ℂ => ‖w‖)
  refine Finset.sum_bij (fun m _ => v + m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_Icc, mem_Ioc] at hm ⊢
    omega
  · intro m _ m' _ he
    omega
  · intro n hn
    rw [mem_Ioc] at hn
    exact ⟨n - v, mem_Icc.mpr (by omega), by omega⟩
  · intro m _
    unfold waveTerm z
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    apply congrArg (fun w : ℂ => f (v+m) * Complex.exp w)
    ring

private theorem remove_odd_end {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (α : ℝ) (v D : ℕ) :
    ‖∑ n ∈ Ioc v (v+D), waveTerm f α n‖ ≤
      ‖∑ n ∈ Ioc v (v + 2 * (D/2)), waveTerm f α n‖ + 1 := by
  rcases (show v + D = v + 2 * (D/2) ∨ v + D = v + 2 * (D/2) + 1 by omega) with h | h
  · rw [h]; linarith
  · rw [h, Finset.sum_Ioc_succ_top (by omega)]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    unfold waveTerm
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, Real.exp_zero, mul_one]
    exact hf _

private theorem decay_change {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D)
    (h : L ^ (9/10:ℝ) ≤ Real.log (D/2)) :
    Real.log (D/2) ^ (-3/4:ℝ) ≤ (L ^ (-(31/100):ℝ)) ^ 2 ∧
      1 ≤ D * L ^ (-(31/100):ℝ) := by
  have hL0 : 0 < L := by linarith
  constructor
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num : (-3/4:ℝ) ≤ 0)).trans ?_
    rw [← Real.rpow_mul hL0.le, ← Real.rpow_mul_natCast hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    refine (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (31/100:ℝ) ≤ 9/10)).trans ?_
    exact h.trans ((Real.log_le_self (by positivity)).trans (by linarith))

theorem short_cauchy {C X L : ℝ} {D : ℕ} {f : ℕ → ℂ} (α : ℝ)
    (hC : 0 < C) (hX : 1 ≤ X) (hL : 1 ≤ L)
    (hD : L ^ (9/10:ℝ) ≤ Real.log ((D:ℝ)/2)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : (∑ v ∈ range (⌊X⌋₊ + 1), ‖∑ n ∈ Ioc v (v + 2 * (D / 2)),
      f n * Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ) * α : ℝ))‖ ^ 2)
      ≤ C * Real.log ((D:ℝ)/2) ^ (-3/4:ℝ) * ((D:ℝ)/2)^2 * X) :
    (∑ v ∈ Icc 1 ⌊X⌋₊, ‖∑ m ∈ Icc 1 D, f (v + m) *
      Complex.exp (((2 * Real.pi * α * (m:ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤
      (C+2) * X * (D:ℝ) * L ^ (-(31/100):ℝ) := by
  let u (v : ℕ) := ‖∑ n ∈ Ioc v (v + 2 * (D/2)), waveTerm f α n‖
  let b := L ^ (-(31/100):ℝ)
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hsq, hone⟩ := decay_change hL (Nat.cast_nonneg D) hD
  have hcnt : ((Icc 1 ⌊X⌋₊).card:ℝ) ≤ X := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le hX0.le
  have hm : (∑ v ∈ Icc 1 ⌊X⌋₊, u v ^ 2) ≤ (C+1)^2 * b^2 * (D:ℝ)^2 * X := by
    calc
      _ ≤ ∑ v ∈ range (⌊X⌋₊+1), u v ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro v hv
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hv).2)
      _ ≤ C * Real.log ((D:ℝ)/2) ^ (-3/4:ℝ) * ((D:ℝ)/2)^2 * X := hs
      _ ≤ _ := by
        have hc : C ≤ (C+1)^2 := by nlinarith
        have hd : (D:ℝ)/2 ≤ (D:ℝ) := by linarith
        have hh : 0 ≤ Real.log ((D:ℝ)/2) := (by positivity : 0 ≤ L ^ (9/10:ℝ)).trans hD
        gcongr
  have hu : ∑ v ∈ Icc 1 ⌊X⌋₊, u v ≤ (C+1) * X * (D:ℝ) * b := by
    have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 ⌊X⌋₊) (fun _ => (1:ℝ)) u
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
    apply (sq_le_sq₀ (by unfold u; positivity) (by positivity)).mp
    calc
      _ ≤ _ := hc
      _ ≤ X * ((C+1)^2 * b^2 * (D:ℝ)^2 * X) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ Icc 1 ⌊X⌋₊, (u v + 1) := by
      refine sum_le_sum fun v _ => ?_
      rw [abs_shift]
      exact remove_odd_end hf α v D
    _ = (∑ v ∈ Icc 1 ⌊X⌋₊, u v) + ((Icc 1 ⌊X⌋₊).card:ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (C+1) * X * (D:ℝ) * b + X * (D * b) :=
      by exact add_le_add hu (hcnt.trans (le_mul_of_one_le_right hX0.le hone))
    _ = _ := by unfold b; ring

end GranTwist
