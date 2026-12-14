import Mathlib


open Finset
open scoped BigOperators

namespace PintzRuzsaMeasure

private def prJ : Finset ℤ := Finset.Icc (-8 : ℤ) 8

private noncomputable def prChar (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I)

/- The two inverse branches of doubling on the unit interval. -/
private noncomputable def prTransfer (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (f (x / 2) + f ((x + 1) / 2)) / 2

private noncomputable def prKernel (w : ℤ → ℝ) (θ x : ℝ) : ℂ :=
  ∑ d ∈ prJ, (w d : ℂ) * prChar d (x - θ)

private noncomputable def prStep (w : ℤ → ℝ) (θ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  prTransfer (fun y => prKernel w θ y * f y) x

private theorem prChar_norm (k : ℤ) (x : ℝ) : ‖prChar k x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem prChar_zero (x : ℝ) : prChar 0 x = 1 := by
  simp [prChar]

private theorem prChar_add_freq (k l : ℤ) (x : ℝ) :
    prChar (k + l) x = prChar k x * prChar l x := by
  unfold prChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem prChar_add_arg (k : ℤ) (x y : ℝ) :
    prChar k (x + y) = prChar k x * prChar k y := by
  unfold prChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem prChar_halve (k : ℤ) (x : ℝ) :
    prChar (2 * k) (x / 2) = prChar k x := by
  unfold prChar
  congr 1
  push_cast
  ring

private theorem prChar_one (k : ℤ) : prChar k 1 = 1 := by
  have h : ((↑(2 * Real.pi * (k : ℝ) * 1) : ℂ) * Complex.I) =
      k * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [prChar, h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem prChar_periodic (k : ℤ) : Function.Periodic (prChar k) 1 := by
  intro x
  rw [prChar_add_arg, prChar_one, mul_one]

private theorem prChar_half : prChar 1 (1 / 2) = -1 := by
  have h : ((↑(2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2)) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [prChar, h, Complex.exp_pi_mul_I]

private theorem prTransfer_char_even (i : ℤ) (x : ℝ) :
    prTransfer (prChar (2 * i)) x = prChar i x := by
  rw [prTransfer, prChar_halve, prChar_halve, prChar_periodic]
  ring

private theorem prTransfer_char_odd (i : ℤ) (x : ℝ) :
    prTransfer (prChar (2 * i + 1)) x = 0 := by
  rw [prTransfer, show (x + 1) / 2 = x / 2 + 1 / 2 by ring,
    prChar_add_arg, prChar_add_freq _ _ (1 / 2), prChar_halve, prChar_one, prChar_half]
  ring

private theorem prTransfer_char_sum (k : ℤ) (hk : -16 ≤ k ∧ k ≤ 16) (x : ℝ) :
    prTransfer (prChar k) x = ∑ i ∈ prJ, if k = 2 * i then prChar i x else 0 := by
  by_cases h : k = 2 * (k / 2)
  · have hi : k / 2 ∈ prJ := by
      rcases hk with ⟨hl, hu⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single_of_mem (k / 2) hi]
    · rw [ite_eq_left h]
      conv_lhs => rw [h]
      apply prTransfer_char_even
    · intro i _ hi'
      rw [ite_eq_right (by omega)]
  · have ho : k = 2 * (k / 2) + 1 := by omega
    calc
      prTransfer (prChar k) x = 0 := by
        conv_lhs => rw [ho]
        apply prTransfer_char_odd
      _ = _ := by
        symm
        apply Finset.sum_eq_zero
        intro i _
        exact ite_eq_right (by omega)

private theorem prTransfer_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ) :
    prTransfer (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, prTransfer (f i) x := by
  simp only [prTransfer, ← Finset.sum_add_distrib, Finset.sum_div]

private theorem prTransfer_mul_const (a : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    prTransfer (fun y => a * f y) x = a * prTransfer f x := by
  simp only [prTransfer]
  rw [← mul_add, ← mul_div_assoc]

private noncomputable def prPoly (u : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ prJ, u j * prChar j x

private noncomputable def prCoeff (w : ℤ → ℝ) (θ : ℝ) (u : ℤ → ℂ) (i : ℤ) : ℂ :=
  ∑ j ∈ prJ, (w (2 * i - j) : ℂ) * prChar (2 * i - j) (-θ) * u j

/- A Fourier term survives the averaging precisely when its frequency is even.
In the output coefficient at i, input j therefore uses kernel frequency 2i minus j. -/
private theorem prStep_poly (w : ℤ → ℝ) (θ : ℝ) (u : ℤ → ℂ)
    (hw : ∀ d ∉ prJ, w d = 0) (x : ℝ) :
    prStep w θ (prPoly u) x = prPoly (prCoeff w θ u) x := by
  unfold prStep
  have hprod (y : ℝ) :
      prKernel w θ y * prPoly u y =
        ∑ j ∈ prJ, ∑ d ∈ prJ,
          ((w d : ℂ) * prChar d (-θ) * u j) * prChar (d + j) y := by
    rw [prKernel, prPoly, Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    rw [prChar_add_freq, sub_eq_add_neg, prChar_add_arg]
    ring
  simp_rw [hprod]
  simp only [prTransfer_sum, prTransfer_mul_const]
  calc
    _ = ∑ j ∈ prJ, ∑ d ∈ prJ, ∑ i ∈ prJ,
        if d + j = 2 * i then
          ((w d : ℂ) * prChar d (-θ) * u j) * prChar i x else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro d hd
      have hj' := Finset.mem_Icc.mp hj
      have hd' := Finset.mem_Icc.mp hd
      rw [prTransfer_char_sum _ (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = ∑ i ∈ prJ, ∑ j ∈ prJ, ∑ d ∈ prJ,
        if d + j = 2 * i then
          ((w d : ℂ) * prChar d (-θ) * u j) * prChar i x else 0 := by
      calc
        _ = ∑ j ∈ prJ, ∑ i ∈ prJ, ∑ d ∈ prJ,
            if d + j = 2 * i then
              ((w d : ℂ) * prChar d (-θ) * u j) * prChar i x else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      unfold prPoly prCoeff
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hd : 2 * i - j ∈ prJ
      · rw [Finset.sum_eq_single_of_mem (2 * i - j) hd]
        · rw [ite_eq_left (by ring)]
        · intro d _ hd'
          rw [ite_eq_right (by omega)]
      · rw [hw _ hd]
        simp only [Complex.ofReal_zero, zero_mul]
        apply Finset.sum_eq_zero
        intro d hd'
        exact ite_eq_right fun he => hd (by rwa [show 2 * i - j = d by omega])

/- Dominate complex coefficient magnitudes by an iterate of the nonnegative matrix. -/
private theorem prFourier_bound (w b : ℤ → ℝ) (ρ B : ℝ)
    (hw : ∀ d ∈ prJ, 0 ≤ w d) (hw0 : ∀ d ∉ prJ, w d = 0)
    (hb : ∀ i ∈ prJ, 0 ≤ b i) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (h0 : 1 ≤ B * b 0)
    (hstep : ∀ i ∈ prJ, ∑ j ∈ prJ, w (2 * i - j) * b j ≤ ρ * b i)
    (θ : ℝ) (L : ℕ) (x : ℝ) :
    ‖(prStep w θ)^[L] (fun _ => 1) x‖ ≤ (B * ∑ j ∈ prJ, b j) * ρ ^ L := by
  classical
  have hnonneg (d : ℤ) : 0 ≤ w d := by
    by_cases hd : d ∈ prJ
    · exact hw d hd
    · rw [hw0 d hd]
  have hiterate (n : ℕ) :
      ∃ u : ℤ → ℂ, (prStep w θ)^[n] (fun _ => 1) = prPoly u ∧
        ∀ i ∈ prJ, ‖u i‖ ≤ (B * ρ ^ n) * b i := by
    induction n with
    | zero =>
        have hz : (0 : ℤ) ∈ prJ := Finset.mem_Icc.mpr (by norm_num)
        refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
        · funext y
          change (1 : ℂ) = prPoly _ y
          rw [prPoly, Finset.sum_eq_single_of_mem 0 hz]
          · simp [prChar_zero]
          · intro i _ hi
            simp [hi]
        · intro i hi
          by_cases hi0 : i = 0
          · simpa [hi0] using h0
          · simpa [hi0] using mul_nonneg hB (hb i hi)
    | succ n ih =>
        obtain ⟨u, hu, hbu⟩ := ih
        refine ⟨prCoeff w θ u, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hu]
          funext y
          exact prStep_poly w θ u hw0 y
        · intro i hi
          have hs : 0 ≤ B * ρ ^ n := mul_nonneg hB (pow_nonneg hρ _)
          calc
            ‖prCoeff w θ u i‖ ≤ ∑ j ∈ prJ, w (2 * i - j) * ‖u j‖ := by
              unfold prCoeff
              apply (norm_sum_le _ _).trans_eq
              simp only [norm_mul, prChar_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hnonneg _), mul_one]
            _ ≤ ∑ j ∈ prJ, w (2 * i - j) * ((B * ρ ^ n) * b j) :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hbu j hj) (hnonneg _)
            _ = (B * ρ ^ n) * ∑ j ∈ prJ, w (2 * i - j) * b j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ ≤ (B * ρ ^ n) * (ρ * b i) := mul_le_mul_of_nonneg_left (hstep i hi) hs
            _ = (B * ρ ^ (n + 1)) * b i := by rw [pow_succ]; ring
  obtain ⟨u, hu, hbu⟩ := hiterate L
  rw [hu, prPoly]
  calc
    _ ≤ ∑ i ∈ prJ, ‖u i‖ := by
      apply (norm_sum_le _ _).trans_eq
      simp [prChar_norm]
    _ ≤ ∑ i ∈ prJ, (B * ρ ^ L) * b i := Finset.sum_le_sum hbu
    _ = _ := by rw [← Finset.mul_sum]; ring

end PintzRuzsaMeasure


namespace PintzRuzsaMeasure
open Finset

/- Laurent coefficients of the squared Taylor polynomial on the unit circle,
with an added constant of one millionth for the exponential remainder. -/
private def prWeightRat (d : ℤ) : ℚ :=
  match d.natAbs with
  | 0 => 171793181461473321933083 / 110592000000000000000000
  | 1 => 45367909448405375447 / 51200000000000000000
  | 2 => 119252492142414976807 / 414720000000000000000
  | 3 => 16517691605684563 / 256000000000000000
  | 4 => 508057655276381 / 46080000000000000
  | 5 => 5249834637649 / 3456000000000000
  | 6 => 6727287469 / 38400000000000
  | 7 => 33294667 / 1920000000000
  | 8 => 823543 / 576000000000
  | _ => 0

private theorem prWeight_nonneg (d : ℤ) : 0 ≤ prWeightRat d := by
  unfold prWeightRat
  split <;> norm_num

private noncomputable def prTaylor (z : ℂ) : ℂ :=
  ∑ j ∈ range 9, ((7 / 10 : ℂ) * z) ^ j / j.factorial

private theorem prTaylor_conj (z : ℂ) :
    starRingEnd ℂ (prTaylor z) = prTaylor (starRingEnd ℂ z) := by
  simp [prTaylor, map_ofNat]

private theorem prTaylor_formula (z : ℂ) :
    prTaylor z =
      1 + 7 / 10 * z + 49 / 200 * z ^ 2 + 343 / 6000 * z ^ 3 +
      2401 / 240000 * z ^ 4 + 16807 / 12000000 * z ^ 5 +
      117649 / 720000000 * z ^ 6 + 117649 / 7200000000 * z ^ 7 +
      823543 / 576000000000 * z ^ 8 := by
  norm_num [prTaylor, sum_range_succ, Nat.factorial]
  ring

set_option maxHeartbeats 4000000 in
private theorem prTaylor_fourier (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ d ∈ Icc (-8 : ℤ) 8, (prWeightRat d : ℂ) * z ^ d) =
      ((‖prTaylor z‖ ^ 2 + 1 / 1000000 : ℝ) : ℂ) := by
  have hsq : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq, hz]
  have hc : (starRingEnd ℂ) z = z⁻¹ := by simp [Complex.inv_def, hsq]
  have hn : z ≠ 0 := by
    intro h
    simp [h] at hz
  rw [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    prTaylor_conj, hc, prTaylor_formula z, prTaylor_formula z⁻¹]
  push_cast
  have hs : Icc (-8 : ℤ) 8 =
    {-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hs]
  norm_num [prWeightRat, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    zpow_neg, zpow_ofNat, Int.natAbs_neg]
  field_simp [hn]
  ring

private theorem prTaylor_norm_le (z : ℂ) (hz : ‖z‖ = 1) :
    ‖prTaylor z‖ ≤ 5 / 2 := by
  unfold prTaylor
  refine (norm_sum_le _ _).trans ?_
  have hnorm : ‖(7 / 10 : ℂ) * z‖ = 7 / 10 := by
    rw [norm_mul, hz, mul_one, norm_div]
    norm_num
  simp_rw [norm_div, norm_pow, hnorm, Complex.norm_natCast]
  norm_num [sum_range_succ, Nat.factorial]

private theorem prTaylor_error (z : ℂ) (hz : ‖z‖ = 1) :
    ‖Complex.exp ((7 / 10 : ℂ) * z) - prTaylor z‖ ≤ 1 / 8000000 := by
  have hnorm : ‖(7 / 10 : ℂ) * z‖ = 7 / 10 := by
    rw [norm_mul, hz, mul_one, norm_div]
    norm_num
  refine (Complex.exp_bound (n := 9) (by rw [hnorm]; norm_num) (by decide)).trans ?_
  norm_num [hnorm, hz, Nat.factorial]

private theorem prMajorant (z : ℂ) (hz : ‖z‖ = 1) :
    Real.exp ((7 / 5 : ℝ) * z.re) ≤
      (∑ d ∈ Icc (-8 : ℤ) 8, (prWeightRat d : ℂ) * z ^ d).re := by
  rw [prTaylor_fourier z hz, Complex.ofReal_re]
  have hnorm : ((7 / 10 : ℂ) * z).re = 7 / 10 * z.re := by
    norm_num [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hexp : Real.exp ((7 / 5 : ℝ) * z.re) =
      ‖Complex.exp ((7 / 10 : ℂ) * z)‖ ^ 2 := by
    rw [Complex.norm_exp, hnorm, ← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hexp]
  have hp := prTaylor_norm_le z hz
  have he : ‖Complex.exp ((7 / 10 : ℂ) * z)‖ ≤ ‖prTaylor z‖ + 1 / 8000000 := by
    linarith [(norm_sub_norm_le _ _).trans (prTaylor_error z hz)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  nlinarith

end PintzRuzsaMeasure


namespace PintzRuzsaMeasure

open Finset MeasureTheory
open scoped Interval

private noncomputable def prRealTransfer (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x / 2) + f ((x + 1) / 2)) / 2

private noncomputable def prRealStep (w f : ℝ → ℝ) : ℝ → ℝ :=
  prRealTransfer (fun x => w x * f x)

private lemma prRealStep_cont {w f : ℝ → ℝ} (hw : Continuous w)
    (hf : Continuous f) : Continuous (prRealStep w f) := by
  unfold prRealStep prRealTransfer
  fun_prop

private noncomputable def prOrbit (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, w ((2 : ℝ) ^ i * x)

private lemma prOrbit_cont {w : ℝ → ℝ} (hw : Continuous w) (n : ℕ) :
    Continuous (prOrbit w n) := by
  unfold prOrbit
  exact continuous_finsetProd _ fun _ _ => hw.comp (by fun_prop)

private lemma prOrbit_periodic {w : ℝ → ℝ} (hw : Function.Periodic w 1) (n : ℕ) :
    Function.Periodic (prOrbit w n) 1 := by
  intro x
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_add, mul_one]
  simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one] using
    (hw.nsmul ((2 : ℕ) ^ i)) ((2 : ℝ) ^ i * x)

private lemma prOrbit_succ (w : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    prOrbit w (n + 1) x = prOrbit w n (2 * x) * w x := by
  unfold prOrbit
  rw [Finset.prod_range_succ']
  simp only [pow_zero, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ, mul_assoc]

/- Change variables on the two half intervals to move doubling to the other factor. -/
private lemma prDual {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgp : Function.Periodic g 1) :
    (∫ x in (0 : ℝ)..1, g x * prRealTransfer f x) =
      ∫ x in (0 : ℝ)..1, g (2 * x) * f x := by
  let F : ℝ → ℝ := fun x => g (2 * x) * f x
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hleft (x : ℝ) : g x * f (x / 2) = F (x / 2) := by
    dsimp [F]
    rw [show 2 * (x / 2) = x by ring]
  have hright (x : ℝ) : g x * f ((x + 1) / 2) = F (x / 2 + 1 / 2) := by
    dsimp [F]
    rw [show x / 2 + 1 / 2 = (x + 1) / 2 by ring,
      show 2 * ((x + 1) / 2) = x + 1 by ring, hgp x]
  unfold prRealTransfer
  simp_rw [mul_div_assoc', mul_add, hleft, hright]
  have hLc : Continuous (fun x : ℝ => F (x / 2)) := hF.comp (by fun_prop)
  have hRc : Continuous (fun x : ℝ => F (x / 2 + 1 / 2)) := hF.comp (by fun_prop)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hLc.intervalIntegrable _ _) (hRc.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_div _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hb := intervalIntegral.integral_comp_div (fun x => F (x + 1 / 2))
    (a := (0 : ℝ)) (b := 1) (by norm_num : (2 : ℝ) ≠ 0)
  rw [show (∫ x in (0 : ℝ)..1, F (x / 2 + 1 / 2)) = _ from hb]
  rw [intervalIntegral.integral_comp_add_right]
  norm_num only [zero_div, zero_add, one_div, smul_eq_mul]
  rw [← mul_add, mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num),
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 (1 / 2)) (hF.intervalIntegrable (1 / 2) 1)]

private lemma prDual_iter {w : ℝ → ℝ} (hw : Continuous w)
    (hwp : Function.Periodic w 1) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, prOrbit w n x * f x) =
      ∫ x in (0 : ℝ)..1, ((prRealStep w)^[n] f) x := by
  induction n generalizing f with
  | zero => simp [prOrbit]
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      rw [← ih (prRealStep_cont hw hf)]
      unfold prRealStep
      rw [prDual (f := fun x => w x * f x) (hw.mul hf) (prOrbit_cont hw n) (prOrbit_periodic hwp n)]
      simp_rw [prOrbit_succ, mul_assoc]

private lemma prOrbit_double {w : ℝ → ℝ} (hw : Continuous w)
    (hwp : Function.Periodic w 1) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, prOrbit w n (2 * x)) = ∫ x in (0 : ℝ)..1, prOrbit w n x := by
  simpa [prRealTransfer] using
    (prDual (f := fun _ => (1 : ℝ)) continuous_const (prOrbit_cont hw n)
      (prOrbit_periodic hwp n)).symm

end PintzRuzsaMeasure


namespace PintzRuzsaMeasure

open Finset MeasureTheory
open scoped Interval

/- An integer vector bounding the growth of the absolute Fourier coefficients.
The net and the final exponent comparison use the growth bound 20639 over 10000. -/
private def prVector (i : ℤ) : ℕ :=
  match i.natAbs with
  | 0 => 10000000000000
  | 1 => 2824288862506
  | 2 => 169137778815
  | 3 => 3986752401
  | 4 => 48215767
  | 5 => 154889
  | 6 => 35
  | _ => 1

set_option maxRecDepth 4096 in
private lemma prCertificateRat :
    ∀ i : Fin 17, (∑ j ∈ prJ, prWeightRat (2 * ((i.val : ℤ) - 8) - j) *
      (prVector j : ℚ)) ≤ (20639 / 10000 : ℚ) * (prVector ((i.val : ℤ) - 8) : ℚ) := by
  decide +kernel

private lemma prCertificate (i : ℤ) (hi : i ∈ prJ) :
    (∑ j ∈ prJ, ((prWeightRat (2 * i - j) : ℚ) : ℝ) * (prVector j : ℝ)) ≤
      (20639 / 10000 : ℝ) * (prVector i : ℝ) := by
  have hd : -8 ≤ i ∧ i ≤ 8 := Finset.mem_Icc.mp hi
  let k : Fin 17 := ⟨(i + 8).toNat, by omega⟩
  have hk : (k.val : ℤ) - 8 = i := by dsimp [k]; omega
  have hr := prCertificateRat k
  rw [hk] at hr
  have hc := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast [Rat.cast_sum] at hc
  exact hc

private lemma prWeight_zero (i : ℤ) (hi : i ∉ prJ) : prWeightRat i = 0 := by
  have hn : ¬ (-8 ≤ i ∧ i ≤ 8) := by simpa [prJ] using hi
  have h8 : 8 < i.natAbs := by
    by_cases h : 0 ≤ i
    · have hh := Int.natAbs_of_nonneg h
      omega
    · have hh := Int.natAbs_of_nonneg (a := -i) (by omega)
      rw [Int.natAbs_neg] at hh
      omega
  unfold prWeightRat
  split <;> first | rfl | omega

private lemma prChar_power (k : ℤ) (x : ℝ) : prChar 1 x ^ k = prChar k x := by
  unfold prChar
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private noncomputable def prW (θ x : ℝ) : ℝ :=
  Real.exp ((7 / 5 : ℝ) * (prChar 1 (x - θ)).re)

private noncomputable def prWeights (i : ℤ) : ℝ := prWeightRat i

private lemma prKernel_isReal (θ x : ℝ) : (prKernel prWeights θ x).im = 0 := by
  have h := prTaylor_fourier (prChar 1 (x - θ)) (prChar_norm 1 (x - θ))
  simp_rw [prChar_power] at h
  have h' : prKernel prWeights θ x = ((‖prTaylor (prChar 1 (x - θ))‖ ^ 2 + 1 / 1000000 : ℝ) : ℂ) := by
    simpa only [prKernel, prJ, prWeights, Complex.ofReal_ratCast] using h
  rw [h', Complex.ofReal_im]

private lemma prW_le_kernel (θ x : ℝ) : prW θ x ≤ (prKernel prWeights θ x).re := by
  have h := prMajorant (prChar 1 (x - θ)) (prChar_norm 1 (x - θ))
  simpa only [prChar_power, prKernel, prJ, prWeights, Complex.ofReal_ratCast, prW] using h

private lemma prW_cont (θ : ℝ) : Continuous (prW θ) := by
  unfold prW prChar
  fun_prop

private lemma prW_periodic (θ : ℝ) : Function.Periodic (prW θ) 1 := by
  intro x
  unfold prW
  rw [show x + 1 - θ = x - θ + 1 by ring, prChar_periodic]

private lemma prRealStep_nonneg {w f : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ prRealStep w f x := by
  exact div_nonneg (add_nonneg (mul_nonneg (hw _) (hf _)) (mul_nonneg (hw _) (hf _)))
    (by norm_num)

private lemma prRealIter_nonneg (θ : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ (prRealStep (prW θ))^[n] (fun _ => 1) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact prRealStep_nonneg (fun _ => (Real.exp_pos _).le) ih x

private lemma prStep_re (θ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    (prStep prWeights θ f x).re =
      prRealStep (fun y => (prKernel prWeights θ y).re) (fun y => (f y).re) x := by
  simp [prStep, prTransfer, prRealStep, prRealTransfer, Complex.mul_re, prKernel_isReal]

private lemma prIter_le (θ : ℝ) (n : ℕ) (x : ℝ) :
    (prRealStep (prW θ))^[n] (fun _ => 1) x ≤ ((prStep prWeights θ)^[n] (fun _ => 1) x).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', prStep_re]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      all_goals
        exact (mul_le_mul_of_nonneg_right (prW_le_kernel θ _) (prRealIter_nonneg θ n _)).trans
          (mul_le_mul_of_nonneg_left (ih _)
            ((Real.exp_pos _).le.trans (prW_le_kernel θ _)))

private noncomputable def prA : ℝ := ∑ j ∈ prJ, (prVector j : ℝ)

private lemma prA_pos : 0 < prA := by
  unfold prA
  refine Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨0, Finset.mem_Icc.mpr (by norm_num), ?_⟩
  norm_num [prVector]

private lemma prTransfer_bound (θ : ℝ) (L : ℕ) (x : ℝ) :
    (prRealStep (prW θ))^[L] (fun _ => 1) x ≤ prA * (20639 / 10000 : ℝ) ^ L := by
  refine ((prIter_le θ L x).trans (Complex.re_le_norm _)).trans ?_
  simpa only [one_mul, prA] using
    (prFourier_bound prWeights (fun j => (prVector j : ℝ)) (20639 / 10000) 1
      (fun i _ => by
        change 0 ≤ (prWeightRat i : ℝ)
        exact_mod_cast prWeight_nonneg i)
      (fun i hi => by simp [prWeights, prWeight_zero i hi])
      (fun _ _ => Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num [prVector])
      prCertificate θ L x)

private noncomputable def prG (L : ℕ) (x : ℝ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 L,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (x : ℂ))

private lemma prG_cont (L : ℕ) : Continuous (prG L) := by
  unfold prG
  exact continuous_finsetSum _ fun _ _ => by fun_prop

private lemma prOrbit_exp (θ x : ℝ) (L : ℕ) :
    prOrbit (prW θ) L (2 * x) =
      Real.exp ((7 / 5 : ℝ) *
        ((Complex.exp (((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) * prG L x).re) := by
  unfold prOrbit prW prG
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro i _ j _ h
    omega
  · intro j hj
    have h := Finset.mem_Icc.mp hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    congr 1
    apply congrArg Complex.re
    unfold prChar
    rw [← Complex.exp_add]
    congr 1
    push_cast
    rw [pow_succ]
    ring

private lemma prRealIter_cont (θ : ℝ) (n : ℕ) :
    Continuous ((prRealStep (prW θ))^[n] (fun _ => 1)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact prRealStep_cont (prW_cont θ) ih

private lemma prMoment (L : ℕ) (θ : ℝ) :
    (∫ x in (0 : ℝ)..1,
      Real.exp ((7 / 5 : ℝ) *
        ((Complex.exp (((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) * prG L x).re)) ≤
      prA * (20639 / 10000 : ℝ) ^ L := by
  simp_rw [← prOrbit_exp]
  rw [prOrbit_double (prW_cont θ) (prW_periodic θ)]
  have h := prDual_iter (prW_cont θ) (prW_periodic θ) L
    (f := fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [h]
  apply le_trans (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((prRealIter_cont θ L).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun x _ => prTransfer_bound θ L x))
  simp

end PintzRuzsaMeasure



namespace PintzRuzsaMeasure

open MeasureTheory Set

private noncomputable def prRotate (θ : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)

/- Round the argument to the nearest grid point. The endpoints represent the same direction. -/
private theorem pr_angle_net (z : ℂ) :
    ∃ j ∈ Finset.Icc (-128 : ℤ) 128,
      (9999 / 10000 : ℝ) * ‖z‖ ≤ (prRotate ((j : ℝ) / 256) * z).re := by
  let u : ℝ := z.arg * 256 / (2 * Real.pi)
  let j : ℤ := ⌊u + 1 / 2⌋
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hl : -128 ≤ u := by
    apply (le_div_iff₀ hpi).2
    nlinarith only [Complex.neg_pi_lt_arg z]
  have hr : u ≤ 128 := by
    apply (div_le_iff₀ hpi).2
    nlinarith only [Complex.arg_le_pi z]
  have hjl : (-128 : ℤ) ≤ j := Int.le_floor.mpr (by push_cast; linarith)
  have hjr : j < (129 : ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
  refine ⟨j, Finset.mem_Icc.mpr ⟨hjl, by omega⟩, ?_⟩
  have hf₁ := Int.floor_le (u + 1 / 2)
  have hf₂ := Int.lt_floor_add_one (u + 1 / 2)
  have hu : |u - (j : ℝ)| ≤ 1 / 2 := by
    change (j : ℝ) ≤ u + 1 / 2 at hf₁
    change u + 1 / 2 < (j : ℝ) + 1 at hf₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let δ : ℝ := z.arg - 2 * Real.pi * ((j : ℝ) / 256)
  have hδeq : δ = (2 * Real.pi / 256) * (u - (j : ℝ)) := by
    dsimp only [δ, u]
    field_simp [hpi.ne', Real.pi_ne_zero]
  have hδ : |δ| ≤ 1 / 80 := by
    rw [hδeq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / 256)]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by linarith [Real.pi_lt_d2])
  have hcos : (9999 / 10000 : ℝ) ≤ Real.cos δ := by
    have hs := sq_le_sq' (abs_le.mp hδ).1 (abs_le.mp hδ).2
    linarith only [Real.one_sub_sq_div_two_le_cos (x := δ), hs]
  have hre : (prRotate ((j : ℝ) / 256) * z).re = ‖z‖ * Real.cos δ := by
    calc
      _ = (prRotate ((j : ℝ) / 256) *
          ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I))).re := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖z‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)).re := by
        unfold prRotate
        rw [mul_left_comm, ← Complex.exp_add]
        have hh : (((-2 * Real.pi * ((j : ℝ) / 256) : ℝ) : ℂ) * Complex.I) +
            (z.arg : ℂ) * Complex.I = (δ : ℂ) * Complex.I := by
          dsimp only [δ]
          push_cast
          ring
        rw [hh]
      _ = _ := by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre, mul_comm (9999 / 10000 : ℝ)]
  exact mul_le_mul_of_nonneg_left hcos (norm_nonneg z)

private theorem pr_numerical_rate (L : ℕ) :
    (20639 / 10000 : ℝ)^L *
      Real.exp (-(7 / 5 : ℝ) * ((9999 / 10000 : ℝ) * ((961917 / 1000000 : ℝ) * L))) ≤
      (2 : ℝ)^(-(113 / 126 : ℝ) * (L : ℝ)) := by
  let s : ℝ := 453 / 625
  have hs : (20639 / 10000 : ℝ) ≤ Real.exp s := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := s) (by norm_num [s]) 8)
    norm_num [s, Finset.sum_range_succ, Nat.factorial]
  have he := pow_le_pow_left₀ (by norm_num : 0 ≤ (20639 / 10000 : ℝ)) hs L
  calc
    _ ≤ Real.exp s ^ L *
        Real.exp (-(7 / 5 : ℝ) * ((9999 / 10000 : ℝ) * ((961917 / 1000000 : ℝ) * L))) := by
          exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hbase : s + (-(7 / 5 : ℝ) * ((9999 / 10000 : ℝ) * (961917 / 1000000 : ℝ))) ≤
          Real.log 2 * (-(113 / 126 : ℝ)) := by
        linarith only [Real.log_two_lt_d9, show s = 453 / 625 from rfl]
      calc
        _ = (s + (-(7 / 5 : ℝ) * ((9999 / 10000 : ℝ) * (961917 / 1000000 : ℝ)))) * L := by ring
        _ ≤ (Real.log 2 * (-(113 / 126 : ℝ))) * L :=
          mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg L)
        _ = _ := by ring

private theorem prMeasure (g : ℝ → ℂ) (L : ℕ) (A : ℝ) (hA : 0 ≤ A) (hg : Continuous g)
    (hm : ∀ θ : ℝ, (∫ x in (0 : ℝ)..1,
      Real.exp ((7 / 5 : ℝ) * (prRotate θ * g x).re)) ≤ A * (20639 / 10000 : ℝ)^L) :
    volume.real {x | 0 ≤ x ∧ x ≤ 1 ∧ (961917 / 1000000 : ℝ) * (L : ℝ) ≤ ‖g x‖} ≤
      (257 * A) * (2 : ℝ)^(-(113 / 126 : ℝ) * (L : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let d : ℝ := (961917 / 1000000 : ℝ) * (L : ℝ)
  let c : ℝ := (9999 / 10000 : ℝ) * d
  let b : ℝ := (2 : ℝ)^(-(113 / 126 : ℝ) * (L : ℝ))
  let E : Set ℝ := {x | d ≤ ‖g x‖}
  let s := Finset.Icc (-128 : ℤ) 128
  let p (j : ℤ) (x : ℝ) := (prRotate ((j : ℝ) / 256) * g x).re
  let E' (j : ℤ) : Set ℝ := {x | c ≤ p j x}
  let hfinite : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hE : MeasurableSet E := measurableSet_le measurable_const hg.norm.measurable
  have hcover : E ⊆ ⋃ j ∈ s, E' j := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := pr_angle_net (g x)
    exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj,
      (mul_le_mul_of_nonneg_left hx (by norm_num : 0 ≤ (9999 / 10000 : ℝ))).trans hjx⟩⟩
  have hind (j : ℤ) : μ.real (E' j) ≤ A * b := by
    let F (x : ℝ) := Real.exp ((7 / 5 : ℝ) * p j x)
    let e := Real.exp ((7 / 5 : ℝ) * c)
    have hF : Continuous F := by unfold F p; fun_prop
    have hFI : Integrable F μ := hF.integrableOn_Icc
    have hset : {x | e ≤ F x} = E' j := by
      ext x
      simp only [e, F, E', mem_ofPred_eq, Real.exp_le_exp]
      exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 7 / 5)
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos ((7 / 5 : ℝ) * p j x)).le)) hFI e
    rw [hset] at hmark
    have hmoment : (∫ x, F x ∂μ) ≤ A * (20639 / 10000 : ℝ)^L := by
      unfold μ
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hm ((j : ℝ) / 256)
    calc
      μ.real (E' j) ≤ (A * (20639 / 10000 : ℝ)^L) / e :=
        (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hmark.trans hmoment)
      _ = A * ((20639 / 10000 : ℝ)^L * Real.exp (-(7 / 5 : ℝ) * c)) := by
        rw [div_eq_mul_inv, ← mul_assoc, neg_mul, Real.exp_neg]
      _ ≤ A * b := mul_le_mul_of_nonneg_left (pr_numerical_rate L) hA
  have heq : volume.real {x | 0 ≤ x ∧ x ≤ 1 ∧ d ≤ ‖g x‖} = μ.real E := by
    unfold μ
    rw [measureReal_restrict_apply hE]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.2.2, hx.1, hx.2.1⟩, fun hx => ⟨hx.2.1, hx.2.2, hx.1⟩⟩
  rw [heq]
  have hcard : s.card = 257 := by norm_num [s, Int.card_Icc]
  calc
    μ.real E ≤ μ.real (⋃ j ∈ s, E' j) := measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ j ∈ s, μ.real (E' j) := measureReal_biUnion_finset_le s E'
    _ ≤ ∑ j ∈ s, A * b := Finset.sum_le_sum (fun j _ => hind j)
    _ = (257 * A) * b := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]; rfl

end PintzRuzsaMeasure

open PintzRuzsaMeasure

theorem Conjectures.Goldbach.PintzRuzsa2003LacunaryMeasureExponent113over126 : (letI := Classical.propDecidable;
∃ (C : ℝ), 0 < C ∧
  ∀ (L : ℕ), 2 ≤ L →
    let G : ℝ → ℂ := fun α =>
      ∑ v ∈ Finset.Icc 1 L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ));
    MeasureTheory.volume.real
      {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ ((961917 : ℝ) / 1000000) * (L : ℝ) ≤ ‖G α‖} ≤
      C * ((2 : ℝ) ^ (-((113 : ℝ) / 126) * (L : ℝ)))) := by
  refine ⟨257 * prA, mul_pos (by norm_num) prA_pos, ?_⟩
  intro L _
  exact prMeasure (prG L) L prA prA_pos.le (prG_cont L) (prMoment L)

