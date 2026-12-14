import Mathlib

/-!
Formal refutation of L-goldbach-perelli-pintz-1993-short-interval-major-arc-l2.

The frozen statement defines S(alpha) = sum_{1 <= n <= X} Lambda(n) e(n alpha) with upper
cutoff X, yet requires the major-arc integral of S(alpha)^2 e(-k alpha) to match k * sing(k)
in L^2 over all even k in (X, X + H] with H allowed up to X. Taking H = X and testing against
a fourth-power Fejer kernel supported on even k in (2X - 8L, 2X] with X = 100000 * L:
- the claimed main term sum is at least 1.5 * L * X (since sing(k) >= 1 and k >= 1.5 * X),
- the full-circle integral is at most (psi(X) - psi(X - 8L))^2 <= 0.1 * L * X by an elementary
  binomial Chebyshev upper bound on primes in (X - 8L, X] and Mathlib Chebyshev psi - theta,
- the complement [0, 1] \ majorArcs avoids the q <= 2 arcs around 0, 1/2, 1, where the
  fourth-power Fejer kernel decays as O(1 / (L^3 * dist^4)), giving total tail <= 0.1 * L * X
  once Q >= 10^7, using Mathlib Chebyshev.psi_le_const_mul_self.
Cauchy-Schwarz then forces log X <= 100000 * C, contradicting arbitrarily large L.
-/

namespace RefutePPMajorArcL2

open MeasureTheory Finset Real Complex
open scoped BigOperators

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma e_zero : e 0 = 1 := by
  simp only [e, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma conj_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma continuous_e_mul (c : ℝ) : Continuous (fun α : ℝ => e (c * α)) := by
  unfold e
  fun_prop

private lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma integral_e_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, e ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, e_zero, intervalIntegral.integral_const, sub_zero,
      one_smul]
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    let F : ℝ → ℂ := fun α => e ((m : ℝ) * α) / c
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (e ((m : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (α : ℂ)) * c) α := h1.cexp
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (α : ℂ)) * c / c) α := h2.div_const c
      have hfun : (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) = F := by
        ext t
        dsimp only [F, e, c]
        congr 2; push_cast; ring
      rw [hfun] at h3
      convert h3 using 1
      rw [mul_div_cancel_right₀ _ hc]
      dsimp only [e, c]
      congr 1; push_cast; ring
    have hint : IntervalIntegrable (fun α : ℝ => e ((m : ℝ) * α)) volume 0 1 :=
      (continuous_e_mul (m : ℝ)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    rw [mul_one, mul_zero, e_int m, e_zero, sub_self]

private lemma continuous_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun α : ℝ => ∑ i ∈ s, f i α) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun α : ℝ => ∑ i ∈ insert a t, f i α) =
        fun α : ℝ => f a α + ∑ i ∈ t, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private noncomputable def geomSum (L : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ Finset.range L, e (2 * (r : ℝ) * α)

private lemma continuous_geomSum (L : ℕ) : Continuous (geomSum L) := by
  unfold geomSum
  exact continuous_sum_complex _ _ fun r _ => continuous_e_mul (2 * (r : ℝ))

private lemma geomSum_mul_sub (L : ℕ) (α : ℝ) :
    (e (2 * α) - 1) * geomSum L α = e (2 * (L : ℝ) * α) - 1 := by
  induction L with
  | zero =>
    simp only [geomSum, Finset.sum_range_zero, mul_zero, Nat.cast_zero, zero_mul, e_zero, sub_self]
  | succ n ih =>
    unfold geomSum at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    have hmul : e (2 * α) * e (2 * (n : ℝ) * α) = e (2 * ((n + 1 : ℕ) : ℝ) * α) := by
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc e (2 * (n : ℝ) * α) - 1 + (e (2 * α) - 1) * e (2 * (n : ℝ) * α)
        = e (2 * α) * e (2 * (n : ℝ) * α) - 1 := by ring
      _ = e (2 * ((n + 1 : ℕ) : ℝ) * α) - 1 := by rw [hmul]

private lemma norm_e_two_sub_one (α : ℝ) :
    ‖e (2 * α) - 1‖ = 2 * |Real.sin (2 * Real.pi * α)| := by
  have hfac : e (2 * α) - 1 = e α * (e α - e (-α)) := by
    rw [mul_sub, ← e_add, ← e_add]
    have h1 : α + α = 2 * α := by ring
    have h2 : α + -α = 0 := by ring
    rw [h1, h2, e_zero]
  have hsin : e α - e (-α) = 2 * Complex.I * ((Real.sin (2 * Real.pi * α) : ℝ) : ℂ) := by
    unfold e
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-α : ℝ) : ℂ) = -(((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2I]
    rw [Complex.I_sq]
    ring
  rw [hfac, hsin, norm_mul, norm_e, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_geomSum_le (L : ℕ) (α : ℝ) (hsin : Real.sin (2 * Real.pi * α) ≠ 0) :
    ‖geomSum L α‖ ≤ 1 / |Real.sin (2 * Real.pi * α)| := by
  have hpos : 0 < |Real.sin (2 * Real.pi * α)| := abs_pos.mpr hsin
  have hmul := congrArg (fun z : ℂ => ‖z‖) (geomSum_mul_sub L α)
  rw [norm_mul, norm_e_two_sub_one] at hmul
  have hle2 : ‖e (2 * (L : ℝ) * α) - 1‖ ≤ 2 := by
    calc ‖e (2 * (L : ℝ) * α) - 1‖
        ≤ ‖e (2 * (L : ℝ) * α)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_e, norm_one]
      _ = 2 := by norm_num
  have hle : 2 * |Real.sin (2 * Real.pi * α)| * ‖geomSum L α‖ ≤ 2 := by linarith
  rw [le_div_iff₀ hpos]
  linarith

private lemma sin_two_pi_ge_four_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    4 * u ≤ Real.sin (2 * Real.pi * u) := by
  have h1 : 0 ≤ 2 * Real.pi * u := by positivity
  have h2 : 2 * Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin h1 h2
  have heq : 2 / Real.pi * (2 * Real.pi * u) = 4 * u := by
    field_simp [Real.pi_ne_zero]
    ring
  linarith

private noncomputable def kernelK (L : ℕ) (α : ℝ) : ℝ :=
  ‖geomSum L α‖ ^ 4 / (L : ℝ) ^ 3

private lemma kernelK_nonneg (L : ℕ) (α : ℝ) : 0 ≤ kernelK L α := by
  unfold kernelK
  positivity

private lemma continuous_kernelK (L : ℕ) : Continuous (kernelK L) := by
  unfold kernelK
  exact (((continuous_geomSum L).norm).pow 4).div_const _

private lemma kernelK_le_of_sin_ge {L : ℕ} (hL : 0 < L) {α d : ℝ} (hd : 0 < d)
    (hsin : 4 * d ≤ |Real.sin (2 * Real.pi * α)|) :
    kernelK L α ≤ (1 / (256 * (L : ℝ) ^ 3)) * (d ^ 4)⁻¹ := by
  have hsin_pos : 0 < |Real.sin (2 * Real.pi * α)| := by linarith
  have hsin_ne : Real.sin (2 * Real.pi * α) ≠ 0 := abs_pos.mp hsin_pos
  have hG := norm_geomSum_le L α hsin_ne
  have hG' : ‖geomSum L α‖ ≤ 1 / (4 * d) :=
    hG.trans (one_div_le_one_div_of_le (by positivity) hsin)
  have hpow : ‖geomSum L α‖ ^ 4 ≤ (1 / (4 * d)) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hG' 4
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  unfold kernelK
  calc ‖geomSum L α‖ ^ 4 / (L : ℝ) ^ 3
      ≤ (1 / (4 * d)) ^ 4 / (L : ℝ) ^ 3 := div_le_div_of_nonneg_right hpow hLpos.le
    _ = (1 / (256 * (L : ℝ) ^ 3)) * (d ^ 4)⁻¹ := by
        have hd_ne : d ≠ 0 := hd.ne'
        have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
        field_simp [hd_ne, hL_ne]
        ring

private lemma integral_inv_pow_four {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ ≤ 1 / (3 * δ ^ 3) := by
  let F : ℝ → ℝ := fun u => -(3 * u ^ 3)⁻¹
  have hderiv : ∀ u ∈ Set.uIcc δ (1 / 4 : ℝ), HasDerivAt F (u ^ 4)⁻¹ u := by
    intro u hu
    rw [Set.uIcc_of_le hδ1] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu.1
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have h1 : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (9 * u ^ 2) u := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) ((3 : ℕ) * u ^ 2) u := hasDerivAt_pow 3 u
      convert hp.const_mul (3 : ℝ) using 1
      push_cast; ring
    have h3_ne : 3 * u ^ 3 ≠ 0 := by positivity
    have h2 : HasDerivAt (fun t : ℝ => (3 * t ^ 3)⁻¹) (-(9 * u ^ 2) / (3 * u ^ 3) ^ 2) u :=
      h1.inv h3_ne
    have h3 : HasDerivAt F (-(-(9 * u ^ 2) / (3 * u ^ 3) ^ 2)) u := h2.neg
    convert h3 using 1
    field_simp [hu_ne]
    ring
  have hcont : ContinuousOn (fun u : ℝ => (u ^ 4)⁻¹) (Set.uIcc δ (1 / 4 : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le hδ1] at hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le hδ0 hu.1).ne'
    exact ((continuousAt_id.pow 4).inv₀ (pow_ne_zero 4 hu_ne)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp only [F]
  have hneg : -(3 * (1 / 4 : ℝ) ^ 3)⁻¹ ≤ 0 := by norm_num
  have hpos : (3 * δ ^ 3)⁻¹ = 1 / (3 * δ ^ 3) := (one_div _).symm
  linarith

private lemma integral_kernelK_four_pieces {L : ℕ} (hL : 0 < L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    (∫ α in Set.Icc δ (1 / 4 : ℝ), kernelK L α) +
    (∫ α in Set.Icc (1 / 4 : ℝ) (1 / 2 - δ), kernelK L α) +
    (∫ α in Set.Icc (1 / 2 + δ) (3 / 4 : ℝ), kernelK L α) +
    (∫ α in Set.Icc (3 / 4 : ℝ) (1 - δ), kernelK L α) ≤
      1 / (192 * (L : ℝ) ^ 3 * δ ^ 3) := by
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hI1 : ∫ α in Set.Icc δ (1 / 4 : ℝ), kernelK L α ≤
      1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ1]
    have hdom : ∀ α ∈ Set.Icc δ (1 / 4 : ℝ),
        kernelK L α ≤ (1 / (256 * (L : ℝ) ^ 3)) * (α ^ 4)⁻¹ := by
      intro α hα
      have hαpos : 0 < α := lt_of_lt_of_le hδ0 hα.1
      have hs := sin_two_pi_ge_four_mul hαpos.le hα.2
      have habs : 4 * α ≤ |Real.sin (2 * Real.pi * α)| := hs.trans (le_abs_self _)
      exact kernelK_le_of_sin_ge hL hαpos habs
    have hint1 : IntervalIntegrable (kernelK L) volume δ (1 / 4 : ℝ) :=
      (continuous_kernelK L).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun α : ℝ => (1 / (256 * (L : ℝ) ^ 3)) * (α ^ 4)⁻¹)
        volume δ (1 / 4 : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hδ1] at hu
      have hu_ne : u ≠ 0 := (lt_of_lt_of_le hδ0 hu.1).ne'
      exact (continuousAt_const.mul ((continuousAt_id.pow 4).inv₀ (pow_ne_zero 4 hu_ne))).continuousWithinAt
    calc ∫ α in δ..(1 / 4 : ℝ), kernelK L α
        ≤ ∫ α in δ..(1 / 4 : ℝ), (1 / (256 * (L : ℝ) ^ 3)) * (α ^ 4)⁻¹ :=
          intervalIntegral.integral_mono_on hδ1 hint1 hint2 hdom
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ α in δ..(1 / 4 : ℝ), (α ^ 4)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / (256 * (L : ℝ) ^ 3)) * (1 / (3 * δ ^ 3)) :=
          mul_le_mul_of_nonneg_left (integral_inv_pow_four hδ0 hδ1) (by positivity)
      _ = 1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by ring
  have hI2 : ∫ α in Set.Icc (1 / 4 : ℝ) (1 / 2 - δ), kernelK L α ≤
      1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by
    have hle : (1 / 4 : ℝ) ≤ 1 / 2 - δ := by linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hdom : ∀ α ∈ Set.Icc (1 / 4 : ℝ) (1 / 2 - δ),
        kernelK L α ≤ (1 / (256 * (L : ℝ) ^ 3)) * ((1 / 2 - α) ^ 4)⁻¹ := by
      intro α hα
      have hd0 : 0 < 1 / 2 - α := by linarith [hα.2]
      have hd1 : 1 / 2 - α ≤ 1 / 4 := by linarith [hα.1]
      have hs := sin_two_pi_ge_four_mul hd0.le hd1
      have hseq : Real.sin (2 * Real.pi * (1 / 2 - α)) = Real.sin (2 * Real.pi * α) := by
        have harg : 2 * Real.pi * (1 / 2 - α) = Real.pi - 2 * Real.pi * α := by ring
        rw [harg, Real.sin_pi_sub]
      rw [hseq] at hs
      exact kernelK_le_of_sin_ge hL hd0 (hs.trans (le_abs_self _))
    have hint1 : IntervalIntegrable (kernelK L) volume (1 / 4 : ℝ) (1 / 2 - δ) :=
      (continuous_kernelK L).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun α : ℝ => (1 / (256 * (L : ℝ) ^ 3)) * ((1 / 2 - α) ^ 4)⁻¹)
        volume (1 / 4 : ℝ) (1 / 2 - δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_ne : 1 / 2 - u ≠ 0 := by linarith [hu.2]
      exact (continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).pow 4).inv₀ (pow_ne_zero 4 hu_ne))).continuousWithinAt
    have hsub : ∫ α in (1 / 4 : ℝ)..(1 / 2 - δ), ((1 / 2 - α) ^ 4)⁻¹ =
        ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ => (u ^ 4)⁻¹) (1 / 2 : ℝ)
        (a := (1 / 4 : ℝ)) (b := 1 / 2 - δ)
      have h1 : (1 / 2 : ℝ) - (1 / 2 - δ) = δ := by ring
      have h2 : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by ring
      rw [h1, h2] at hc
      exact hc
    calc ∫ α in (1 / 4 : ℝ)..(1 / 2 - δ), kernelK L α
        ≤ ∫ α in (1 / 4 : ℝ)..(1 / 2 - δ), (1 / (256 * (L : ℝ) ^ 3)) * ((1 / 2 - α) ^ 4)⁻¹ :=
          intervalIntegral.integral_mono_on hle hint1 hint2 hdom
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ α in (1 / 4 : ℝ)..(1 / 2 - δ), ((1 / 2 - α) ^ 4)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ := by rw [hsub]
      _ ≤ (1 / (256 * (L : ℝ) ^ 3)) * (1 / (3 * δ ^ 3)) :=
          mul_le_mul_of_nonneg_left (integral_inv_pow_four hδ0 hδ1) (by positivity)
      _ = 1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by ring
  have hI3 : ∫ α in Set.Icc (1 / 2 + δ) (3 / 4 : ℝ), kernelK L α ≤
      1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by
    have hle : 1 / 2 + δ ≤ (3 / 4 : ℝ) := by linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hdom : ∀ α ∈ Set.Icc (1 / 2 + δ) (3 / 4 : ℝ),
        kernelK L α ≤ (1 / (256 * (L : ℝ) ^ 3)) * ((α - 1 / 2) ^ 4)⁻¹ := by
      intro α hα
      have hd0 : 0 < α - 1 / 2 := by linarith [hα.1]
      have hd1 : α - 1 / 2 ≤ 1 / 4 := by linarith [hα.2]
      have hs := sin_two_pi_ge_four_mul hd0.le hd1
      have hseq : |Real.sin (2 * Real.pi * α)| = |Real.sin (2 * Real.pi * (α - 1 / 2))| := by
        have harg : 2 * Real.pi * α = 2 * Real.pi * (α - 1 / 2) + Real.pi := by ring
        rw [harg, Real.sin_add_pi, abs_neg]
      have habs : 4 * (α - 1 / 2) ≤ |Real.sin (2 * Real.pi * α)| := by
        rw [hseq]; exact hs.trans (le_abs_self _)
      exact kernelK_le_of_sin_ge hL hd0 habs
    have hint1 : IntervalIntegrable (kernelK L) volume (1 / 2 + δ) (3 / 4 : ℝ) :=
      (continuous_kernelK L).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun α : ℝ => (1 / (256 * (L : ℝ) ^ 3)) * ((α - 1 / 2) ^ 4)⁻¹)
        volume (1 / 2 + δ) (3 / 4 : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_ne : u - 1 / 2 ≠ 0 := by linarith [hu.1]
      exact (continuousAt_const.mul
        (((continuousAt_id.sub continuousAt_const).pow 4).inv₀ (pow_ne_zero 4 hu_ne))).continuousWithinAt
    have hsub : ∫ α in (1 / 2 + δ)..(3 / 4 : ℝ), ((α - 1 / 2) ^ 4)⁻¹ =
        ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ := by
      have hc := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (u ^ 4)⁻¹) (1 / 2 : ℝ)
        (a := 1 / 2 + δ) (b := (3 / 4 : ℝ))
      have h1 : 1 / 2 + δ - 1 / 2 = δ := by ring
      have h2 : (3 / 4 : ℝ) - 1 / 2 = 1 / 4 := by ring
      rw [h1, h2] at hc
      exact hc
    calc ∫ α in (1 / 2 + δ)..(3 / 4 : ℝ), kernelK L α
        ≤ ∫ α in (1 / 2 + δ)..(3 / 4 : ℝ), (1 / (256 * (L : ℝ) ^ 3)) * ((α - 1 / 2) ^ 4)⁻¹ :=
          intervalIntegral.integral_mono_on hle hint1 hint2 hdom
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ α in (1 / 2 + δ)..(3 / 4 : ℝ), ((α - 1 / 2) ^ 4)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ := by rw [hsub]
      _ ≤ (1 / (256 * (L : ℝ) ^ 3)) * (1 / (3 * δ ^ 3)) :=
          mul_le_mul_of_nonneg_left (integral_inv_pow_four hδ0 hδ1) (by positivity)
      _ = 1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by ring
  have hI4 : ∫ α in Set.Icc (3 / 4 : ℝ) (1 - δ), kernelK L α ≤
      1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by
    have hle : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hdom : ∀ α ∈ Set.Icc (3 / 4 : ℝ) (1 - δ),
        kernelK L α ≤ (1 / (256 * (L : ℝ) ^ 3)) * ((1 - α) ^ 4)⁻¹ := by
      intro α hα
      have hd0 : 0 < 1 - α := by linarith [hα.2]
      have hd1 : 1 - α ≤ 1 / 4 := by linarith [hα.1]
      have hs := sin_two_pi_ge_four_mul hd0.le hd1
      have hseq : |Real.sin (2 * Real.pi * α)| = |Real.sin (2 * Real.pi * (1 - α))| := by
        have harg : 2 * Real.pi * (1 - α) = 2 * Real.pi - 2 * Real.pi * α := by ring
        rw [harg, Real.sin_two_pi_sub, abs_neg]
      have habs : 4 * (1 - α) ≤ |Real.sin (2 * Real.pi * α)| := by
        rw [hseq]; exact hs.trans (le_abs_self _)
      exact kernelK_le_of_sin_ge hL hd0 habs
    have hint1 : IntervalIntegrable (kernelK L) volume (3 / 4 : ℝ) (1 - δ) :=
      (continuous_kernelK L).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun α : ℝ => (1 / (256 * (L : ℝ) ^ 3)) * ((1 - α) ^ 4)⁻¹)
        volume (3 / 4 : ℝ) (1 - δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_ne : 1 - u ≠ 0 := by linarith [hu.2]
      exact (continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).pow 4).inv₀ (pow_ne_zero 4 hu_ne))).continuousWithinAt
    have hsub : ∫ α in (3 / 4 : ℝ)..(1 - δ), ((1 - α) ^ 4)⁻¹ =
        ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ => (u ^ 4)⁻¹) (1 : ℝ)
        (a := (3 / 4 : ℝ)) (b := 1 - δ)
      have h1 : (1 : ℝ) - (1 - δ) = δ := by ring
      have h2 : (1 : ℝ) - 3 / 4 = 1 / 4 := by ring
      rw [h1, h2] at hc
      exact hc
    calc ∫ α in (3 / 4 : ℝ)..(1 - δ), kernelK L α
        ≤ ∫ α in (3 / 4 : ℝ)..(1 - δ), (1 / (256 * (L : ℝ) ^ 3)) * ((1 - α) ^ 4)⁻¹ :=
          intervalIntegral.integral_mono_on hle hint1 hint2 hdom
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ α in (3 / 4 : ℝ)..(1 - δ), ((1 - α) ^ 4)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / (256 * (L : ℝ) ^ 3)) * ∫ u in δ..(1 / 4 : ℝ), (u ^ 4)⁻¹ := by rw [hsub]
      _ ≤ (1 / (256 * (L : ℝ) ^ 3)) * (1 / (3 * δ ^ 3)) :=
          mul_le_mul_of_nonneg_left (integral_inv_pow_four hδ0 hδ1) (by positivity)
      _ = 1 / (768 * (L : ℝ) ^ 3 * δ ^ 3) := by ring
  have hsum : 4 * (1 / (768 * (L : ℝ) ^ 3 * δ ^ 3)) = 1 / (192 * (L : ℝ) ^ 3 * δ ^ 3) := by ring
  linarith

private def evenSet (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun k : ℕ => 2 ∣ k)

private def quadBox (L : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L

private def quadFreq (X L : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 * X - 4 * L + 2 * q.2.2.1 + 2 * q.2.2.2 - (2 * q.1 + 2 * q.2.1)

private noncomputable def weightW (X L k : ℕ) : ℝ :=
  (((quadBox L).filter (fun q => quadFreq X L q = k)).card : ℝ) / (L : ℝ) ^ 3

private lemma quadFreq_mem_evenSet {L : ℕ} (hL : 1000 ≤ L) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : q ∈ quadBox L) : quadFreq (100000 * L) L q ∈ evenSet (100000 * L) := by
  simp only [quadBox, Finset.mem_product, Finset.mem_range] at hq
  rcases hq with ⟨h1, h2, h3, h4⟩
  simp only [evenSet, Finset.mem_filter, Finset.mem_Ioc, quadFreq]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  refine ⟨100000 * L - 2 * L + q.2.2.1 + q.2.2.2 - (q.1 + q.2.1), by omega⟩

private lemma quadFreq_gt {L : ℕ} (hL : 1000 ≤ L) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : q ∈ quadBox L) : 2 * (100000 * L) - 8 * L < quadFreq (100000 * L) L q := by
  simp only [quadBox, Finset.mem_product, Finset.mem_range] at hq
  rcases hq with ⟨h1, h2, h3, h4⟩
  dsimp only [quadFreq]
  omega

private lemma quadFreq_int_eq {L : ℕ} (hL : 1000 ≤ L) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : q ∈ quadBox L) :
    ((quadFreq (100000 * L) L q : ℕ) : ℝ) =
      ((2 * (100000 * L) - 4 * L : ℕ) : ℝ) +
        2 * (q.2.2.1 : ℝ) + 2 * (q.2.2.2 : ℝ) - 2 * (q.1 : ℝ) - 2 * (q.2.1 : ℝ) := by
  simp only [quadBox, Finset.mem_product, Finset.mem_range] at hq
  rcases hq with ⟨h1, h2, h3, h4⟩
  have hle1 : 2 * q.1 + 2 * q.2.1 ≤ 2 * (100000 * L) - 4 * L + 2 * q.2.2.1 + 2 * q.2.2.2 := by
    omega
  dsimp only [quadFreq]
  rw [Nat.cast_sub hle1]
  push_cast
  ring

private lemma weightW_nonneg (X L k : ℕ) : 0 ≤ weightW X L k := by
  unfold weightW
  positivity

private lemma weightW_le_one {L : ℕ} (hL : 1000 ≤ L) (k : ℕ) :
    weightW (100000 * L) L k ≤ 1 := by
  unfold weightW
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  rw [div_le_one hLpos]
  let S := (quadBox L).filter (fun q => quadFreq (100000 * L) L q = k)
  let proj : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun q => (q.1, q.2.1, q.2.2.1)
  have hinj : Set.InjOn proj (S : Set (ℕ × ℕ × ℕ × ℕ)) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    simp only [quadBox, Finset.mem_product, Finset.mem_range] at ha' hb'
    have h1 : a.1 = b.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hab
    have h2 : a.2.1 = b.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hab
    have h3 : a.2.2.1 = b.2.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hab
    have h4 : a.2.2.2 = b.2.2.2 := by
      have hfa := ha'.2
      have hfb := hb'.2
      dsimp only [quadFreq] at hfa hfb
      omega
    rcases a with ⟨a1, a2, a3, a4⟩
    rcases b with ⟨b1, b2, b3, b4⟩
    dsimp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl
  have hsub : S.image proj ⊆ Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hq' := (Finset.mem_filter.mp hq).1
    simp only [quadBox, Finset.mem_product, Finset.mem_range] at hq' ⊢
    exact ⟨hq'.1, hq'.2.1, hq'.2.2.1⟩
  have hcard : S.card ≤ L ^ 3 := by
    have hc1 : S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
    have hc2 : (S.image proj).card ≤ (Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).card :=
      Finset.card_le_card hsub
    simp only [Finset.card_product, Finset.card_range] at hc2
    have hpow : L * (L * L) = L ^ 3 := by ring
    omega
  exact_mod_cast hcard

private lemma weightW_eq_zero_of_le {L : ℕ} (hL : 1000 ≤ L) {k : ℕ}
    (hk : k ≤ 2 * (100000 * L) - 8 * L) : weightW (100000 * L) L k = 0 := by
  unfold weightW
  have hemp : (quadBox L).filter (fun q => quadFreq (100000 * L) L q = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hq heq
    have hgt := quadFreq_gt hL q hq
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma sum_weightW {L : ℕ} (hL : 1000 ≤ L) :
    ∑ k ∈ evenSet (100000 * L), weightW (100000 * L) L k = (L : ℝ) := by
  unfold weightW
  rw [← Finset.sum_div]
  have hsum_nat :
      ∑ k ∈ evenSet (100000 * L),
        ((quadBox L).filter (fun q => quadFreq (100000 * L) L q = k)).card =
      (quadBox L).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem (fun q hq => quadFreq_mem_evenSet hL q hq)]
  have hcard : (quadBox L).card = L ^ 4 := by
    simp only [quadBox, Finset.card_product, Finset.card_range]
    ring
  have hcast :
      ∑ k ∈ evenSet (100000 * L),
        (((quadBox L).filter (fun q => quadFreq (100000 * L) L q = k)).card : ℝ) =
      (L : ℝ) ^ 4 := by
    rw [← Nat.cast_sum, hsum_nat, hcard, Nat.cast_pow]
  rw [hcast]
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  field_simp [hL_ne]

private lemma sum_weightW_sq_le {L : ℕ} (hL : 1000 ≤ L) :
    ∑ k ∈ evenSet (100000 * L), (weightW (100000 * L) L k) ^ 2 ≤ (L : ℝ) := by
  calc ∑ k ∈ evenSet (100000 * L), (weightW (100000 * L) L k) ^ 2
      ≤ ∑ k ∈ evenSet (100000 * L), weightW (100000 * L) L k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h0 := weightW_nonneg (100000 * L) L k
        have h1 := weightW_le_one hL k
        nlinarith
    _ = (L : ℝ) := sum_weightW hL

private lemma kernel_expansion {L : ℕ} (hL : 1000 ≤ L) (α : ℝ) :
    e (-((2 * (100000 * L) - 4 * L : ℕ) : ℝ) * α) * ((kernelK L α : ℝ) : ℂ) =
      ∑ k ∈ evenSet (100000 * L),
        ((weightW (100000 * L) L k : ℝ) : ℂ) * e (-(k : ℝ) * α) := by
  let k₀ : ℕ := 2 * (100000 * L) - 4 * L
  have hnorm4 : ((‖geomSum L α‖ ^ 4 : ℝ) : ℂ) =
      geomSum L α * geomSum L α * star (geomSum L α) * star (geomSum L α) := by
    have hsq : ((‖geomSum L α‖ ^ 2 : ℝ) : ℂ) = geomSum L α * star (geomSum L α) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    calc ((‖geomSum L α‖ ^ 4 : ℝ) : ℂ)
        = (((‖geomSum L α‖ ^ 2 : ℝ) : ℂ)) * (((‖geomSum L α‖ ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
      _ = (geomSum L α * star (geomSum L α)) * (geomSum L α * star (geomSum L α)) := by
          rw [hsq]
      _ = geomSum L α * geomSum L α * star (geomSum L α) * star (geomSum L α) := by ring
  have hstar_geom : star (geomSum L α) = ∑ r ∈ Finset.range L, e (-(2 * (r : ℝ) * α)) := by
    unfold geomSum
    rw [star_sum]
    refine Finset.sum_congr rfl fun r _ => conj_e _
  have hprod :
      e (-(k₀ : ℝ) * α) * (geomSum L α * geomSum L α * star (geomSum L α) * star (geomSum L α)) =
        ∑ q ∈ quadBox L, e (-((quadFreq (100000 * L) L q : ℕ) : ℝ) * α) := by
    rw [hstar_geom]
    unfold geomSum quadBox
    simp only [Finset.sum_product]
    have hassoc :
        e (-(k₀ : ℝ) * α) *
          ((∑ r ∈ Finset.range L, e (2 * (r : ℝ) * α)) *
           (∑ r ∈ Finset.range L, e (2 * (r : ℝ) * α)) *
           (∑ r ∈ Finset.range L, e (-(2 * (r : ℝ) * α))) *
           (∑ r ∈ Finset.range L, e (-(2 * (r : ℝ) * α)))) =
        e (-(k₀ : ℝ) * α) *
          ((∑ r ∈ Finset.range L, e (2 * (r : ℝ) * α)) *
           ((∑ r ∈ Finset.range L, e (2 * (r : ℝ) * α)) *
            ((∑ r ∈ Finset.range L, e (-(2 * (r : ℝ) * α))) *
             (∑ r ∈ Finset.range L, e (-(2 * (r : ℝ) * α)))))) := by ring
    rw [hassoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r1 hr1 => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r2 hr2 => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r3 hr3 => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r4 hr4 => ?_
    have hq : (r1, r2, r3, r4) ∈ quadBox L := by
      simp only [quadBox, Finset.mem_product]
      exact ⟨hr1, hr2, hr3, hr4⟩
    have hfq := quadFreq_int_eq hL (r1, r2, r3, r4) hq
    rw [← e_add, ← e_add, ← e_add, ← e_add]
    congr 1
    dsimp only [k₀] at hfq ⊢
    rw [hfq]
    ring
  have hfib :
      ∑ q ∈ quadBox L, e (-((quadFreq (100000 * L) L q : ℕ) : ℝ) * α) =
        ∑ k ∈ evenSet (100000 * L),
          (((quadBox L).filter (fun q => quadFreq (100000 * L) L q = k)).card : ℂ) *
            e (-(k : ℝ) * α) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to
      (s := quadBox L) (t := evenSet (100000 * L))
      (g := quadFreq (100000 * L) L)
      (fun q hq => quadFreq_mem_evenSet hL q hq)
      (fun q => e (-((quadFreq (100000 * L) L q : ℕ) : ℝ) * α))).symm
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr :
        ∑ q ∈ (quadBox L).filter (fun q => quadFreq (100000 * L) L q = k),
          e (-((quadFreq (100000 * L) L q : ℕ) : ℝ) * α) =
        ∑ _q ∈ (quadBox L).filter (fun q => quadFreq (100000 * L) L q = k),
          e (-(k : ℝ) * α) :=
      Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  unfold kernelK weightW
  rw [Complex.ofReal_div, hnorm4, Complex.ofReal_pow, ← mul_div_assoc, hprod, hfib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

private lemma bernoulli_prod_sub (s : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a t)
    have iht := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    calc 1 - (f a + ∑ i ∈ t, f i)
        ≤ (1 - f a) * (1 - ∑ i ∈ t, f i) := by nlinarith
      _ ≤ (1 - f a) * ∏ i ∈ t, (1 - f i) :=
          mul_le_mul_of_nonneg_left iht (by linarith)

private lemma sum_inv_sq_Icc_four (P : ℕ) :
    ∑ m ∈ Finset.Icc 4 P, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 3 := by
  by_cases hP : P < 4
  · have hemp : Finset.Icc 4 P = ∅ := Finset.Icc_eq_empty_of_lt hP
    rw [hemp, Finset.sum_empty]
    norm_num
  · push Not at hP
    have hmain : ∀ n : ℕ, 4 ≤ n →
        ∑ m ∈ Finset.Icc 4 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 3 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 4 (k + 1) = insert (k + 1) (Finset.Icc 4 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 4 k := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot]
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          have hdiff : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hk0.ne', hk1.ne']
            ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have h1 := hmain P hP
    have hpos : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
    linarith

private lemma one_le_prod_real (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a t)
    have iht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma sing_ge_one (P k : ℕ) :
    (1 : ℝ) ≤
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  have hprod2 : (1 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine one_le_prod_real _ _ fun p hp => ?_
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    rw [one_le_div hden]
    linarith
  have hprod1 : (1 / 2 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    by_cases hP3 : P < 3
    · have hemp : (Finset.Icc 3 P).filter Nat.Prime = ∅ := by
        rw [Finset.Icc_eq_empty_of_lt hP3, Finset.filter_empty]
      rw [hemp, Finset.prod_empty]
      norm_num
    · push Not at hP3
      let S3 := (Finset.Icc 3 P).filter Nat.Prime
      let S5 := (Finset.Icc 5 P).filter Nat.Prime
      have hsplit : S3 = insert 3 S5 := by
        ext p
        simp only [S3, S5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hp3 : p = 3
          · exact Or.inl hp3
          · have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
            exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨le_rfl, hP3⟩, Nat.prime_three⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      have h3not : 3 ∉ S5 := by simp only [S5, Finset.mem_filter, Finset.mem_Icc]; omega
      change (1 / 2 : ℝ) ≤ ∏ p ∈ S3, (1 - 1 / (((p : ℝ) - 1) ^ 2))
      rw [hsplit, Finset.prod_insert h3not]
      have h3val : (1 : ℝ) - 1 / (((3 : ℕ) : ℝ) - 1) ^ 2 = 3 / 4 := by norm_num
      rw [h3val]
      have hS5_ge : (2 / 3 : ℝ) ≤ ∏ p ∈ S5, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
        have hbern := bernoulli_prod_sub S5 (fun p => 1 / (((p : ℝ) - 1) ^ 2))
          (fun p _ => by positivity)
          (fun p hp => by
            have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            rw [div_le_one (by nlinarith)]
            nlinarith)
        have hsum_le : ∑ p ∈ S5, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 1 / 3 := by
          have hinj : Set.InjOn (fun p : ℕ => p - 1) (S5 : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha5 : 5 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
            have hb5 : 5 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
            omega
          have hsub : S5.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 4 P := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
            have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hrew : ∑ p ∈ S5, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
              ∑ p ∈ S5, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          rw [hrew, ← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) hinj]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (sum_inv_sq_Icc_four P)
        linarith
      nlinarith
  nlinarith

private lemma choose_le_exp_div_pow (X D : ℕ) (hX : 0 < X) (hD : 0 < D) (hDX : D ≤ X) :
    (Nat.choose X D : ℝ) ≤ (Real.exp 1 * (X : ℝ) / (D : ℝ)) ^ D := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let x : ℝ := (D : ℝ) / (X : ℝ)
  have hxpos : 0 < x := div_pos hDpos hXpos
  have hterm : (Nat.choose X D : ℝ) * x ^ D ≤ (x + 1) ^ X := by
    rw [add_pow]
    have hmem : D ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum
      (f := fun m => x ^ m * (1 : ℝ) ^ (X - m) * (Nat.choose X m : ℝ))
      (fun m _ => by positivity) hmem
    simp only [one_pow, mul_one] at h1 ⊢
    linarith
  have hexp : (x + 1) ^ X ≤ (Real.exp 1) ^ D := by
    have hle : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have hp : (x + 1) ^ X ≤ (Real.exp x) ^ X := pow_le_pow_left₀ (by positivity) hle X
    rw [← Real.exp_nat_mul] at hp
    have heq : (X : ℝ) * x = (D : ℝ) := by
      dsimp only [x]
      field_simp [hXpos.ne']
    rw [heq] at hp
    simpa [Real.exp_nat_mul, mul_one] using hp
  have hle2 : (Nat.choose X D : ℝ) * x ^ D ≤ (Real.exp 1) ^ D := hterm.trans hexp
  have hxDpos : 0 < x ^ D := pow_pos hxpos D
  rw [← le_div_iff₀ hxDpos] at hle2
  refine hle2.trans_eq ?_
  rw [← div_pow]
  congr 1
  dsimp only [x]
  field_simp [hXpos.ne', hDpos.ne']

private lemma prod_primes_Ioc_dvd_choose (X D : ℕ) (hDX : 2 * D < X) :
    (∏ p ∈ (Finset.Ioc (X - D) X).filter Nat.Prime, p) ∣ Nat.choose X D := by
  refine Finset.prod_primes_dvd (Nat.choose X D)
    (fun p hp => (Finset.mem_filter.mp hp).2.prime) (fun p hp => ?_)
  have hp_mem := Finset.mem_filter.mp hp
  have hpI := Finset.mem_Ioc.mp hp_mem.1
  have hp_prime := hp_mem.2
  have hdesc : Nat.descFactorial X D = D.factorial * Nat.choose X D :=
    Nat.descFactorial_eq_factorial_mul_choose X D
  have hprod_desc : Nat.descFactorial X D = ∏ i ∈ Finset.range D, (X - i) :=
    Nat.descFactorial_eq_prod_range X D
  have hdvd_prod : p ∣ Nat.descFactorial X D := by
    rw [hprod_desc]
    have hi_mem : X - p ∈ Finset.range D := Finset.mem_range.mpr (by omega)
    have hsub : X - (X - p) = p := by omega
    rw [← hsub]
    exact Finset.dvd_prod_of_mem (fun i => X - i) hi_mem
  rw [hdesc] at hdvd_prod
  have hcop : Nat.Coprime p D.factorial := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hdvd
    have hle := hp_prime.dvd_factorial.mp hdvd
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

private lemma theta_Ioc_le {L : ℕ} (hL : 1000 ≤ L) :
    ∑ p ∈ (Finset.Ioc (100000 * L - 8 * L) (100000 * L)).filter Nat.Prime,
      Real.log (p : ℝ) ≤ 88 * (L : ℝ) := by
  let X : ℕ := 100000 * L
  let D : ℕ := 8 * L
  let S := (Finset.Ioc (X - D) X).filter Nat.Prime
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose X D := prod_primes_Ioc_dvd_choose X D (by omega)
  have hchoose_pos : 0 < Nat.choose X D := Nat.choose_pos (by omega)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact_mod_cast hpos
  have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (Nat.choose X D : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hchoose_pos hdvd
  have hch_le := choose_le_exp_div_pow X D (by omega) (by omega) (by omega)
  have hratio : Real.exp 1 * (X : ℝ) / (D : ℝ) = Real.exp 1 * 12500 := by
    dsimp only [X, D]
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    push_cast
    field_simp [hL_ne]
    ring
  rw [hratio] at hch_le
  have hexp_lt : Real.exp 1 * 12500 ≤ Real.exp 11 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hp11 : (2.7 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hpow_eq : (Real.exp 1) ^ 11 = Real.exp 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow_eq] at hp11
    have hnum : (37500 : ℝ) < (2.7 : ℝ) ^ 11 := by norm_num
    nlinarith
  have hpow_le : (Real.exp 1 * 12500) ^ D ≤ (Real.exp 11) ^ D :=
    pow_le_pow_left₀ (by positivity) hexp_lt D
  have hlog_prod : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [← hlog_prod]
  have hle_exp : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.exp (11 * (D : ℝ)) := by
    have h1 := hprod_le.trans (hch_le.trans hpow_le)
    rw [← Real.exp_nat_mul, mul_comm (D : ℝ) 11] at h1
    exact h1
  have hlog_le := Real.log_le_log hprod_pos hle_exp
  rw [Real.log_exp] at hlog_le
  refine hlog_le.trans_eq ?_
  dsimp only [D]
  push_cast
  ring

private lemma psi_Ioc_le {L : ℕ} (hL : 1000 ≤ L) :
    ∑ n ∈ Finset.Ioc (100000 * L - 8 * L) (100000 * L), ArithmeticFunction.vonMangoldt n ≤
      88 * (L : ℝ) + 2 * Real.sqrt ((100000 * L : ℕ) : ℝ) * Real.log ((100000 * L : ℕ) : ℝ) := by
  let X : ℕ := 100000 * L
  let Y : ℕ := 100000 * L - 8 * L
  have hYX : Y ≤ X := by omega
  have hpsi_diff :
      ∑ n ∈ Finset.Ioc Y X, ArithmeticFunction.vonMangoldt n =
        Chebyshev.psi (X : ℝ) - Chebyshev.psi (Y : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsub : Finset.Ioc 0 Y ⊆ Finset.Ioc 0 X := Finset.Ioc_subset_Ioc_right hYX
    have hsdiff : Finset.Ioc 0 X \ Finset.Ioc 0 Y = Finset.Ioc Y X := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have htheta_diff :
      ∑ p ∈ (Finset.Ioc Y X).filter Nat.Prime, Real.log (p : ℝ) =
        Chebyshev.theta (X : ℝ) - Chebyshev.theta (Y : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsub : (Finset.Ioc 0 Y).filter Nat.Prime ⊆ (Finset.Ioc 0 X).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hYX)
    have hsdiff :
        (Finset.Ioc 0 X).filter Nat.Prime \ (Finset.Ioc 0 Y).filter Nat.Prime =
          (Finset.Ioc Y X).filter Nat.Prime := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
        refine ⟨⟨?_, h2⟩, hp⟩
        by_contra hle
        exact hnot ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun h => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hsub_th := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hX1)
  have hth_le := Chebyshev.theta_le_psi (Y : ℝ)
  have hth_Ioc := theta_Ioc_le hL
  rw [hpsi_diff]
  linarith

private lemma psi_le_six_mul (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤ 6 * (X : ℝ) := by
  have hIcc : Finset.Icc 1 X = Finset.Ioc 0 X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc]
  have hpsi : ∑ n ∈ Finset.Ioc 0 X, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (X : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
  rw [hpsi]
  have hbound := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      exact hsq
    have h := Real.log_le_log (by norm_num) h4
    rwa [Real.log_exp] at h
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  nlinarith

private lemma majorArcs_measurable (X Q : ℕ) :
    MeasurableSet
      {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)} := by
  have heq :
      {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)} =
      ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
        (Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)}) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc,
      Finset.mem_Icc, Finset.mem_filter, Nat.zero_le, true_and]
    constructor
    · rintro ⟨h0, h1, q, a, hq1, hqQ, haq, hcop, hdist⟩
      exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, ⟨h0, h1⟩, hdist⟩
    · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, ⟨h0, h1⟩, hdist⟩
      exact ⟨h0, h1, q, a, hq1, hqQ, haq, hcop, hdist⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => ?_
  refine measurableSet_Icc.inter ?_
  exact isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    |>.measurableSet

private lemma Icc_diff_majorArcs_subset {X Q : ℕ} (hQ : 2 ≤ Q) :
    Set.Icc (0 : ℝ) 1 \
      {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)} ⊆
      ((Set.Icc ((Q : ℝ) / (X : ℝ)) (1 / 4 : ℝ) ∪
        Set.Icc (1 / 4 : ℝ) (1 / 2 - (Q : ℝ) / (X : ℝ))) ∪
        Set.Icc (1 / 2 + (Q : ℝ) / (X : ℝ)) (3 / 4 : ℝ)) ∪
        Set.Icc (3 / 4 : ℝ) (1 - (Q : ℝ) / (X : ℝ)) := by
  intro α hα
  rcases hα with ⟨⟨h0, h1⟩, hnot⟩
  have hgt0 : (Q : ℝ) / (X : ℝ) < α := by
    by_contra hle
    push Not at hle
    refine hnot ⟨h0, h1, 1, 0, le_rfl, by omega, by omega, by decide, ?_⟩
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, abs_of_nonneg h0]
    exact hle
  have hlt1 : α < 1 - (Q : ℝ) / (X : ℝ) := by
    by_contra hge
    push Not at hge
    refine hnot ⟨h0, h1, 1, 1, le_rfl, by omega, le_rfl, by decide, ?_⟩
    simp only [Nat.cast_one, div_one]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hmid : (Q : ℝ) / (X : ℝ) < |α - 1 / 2| := by
    by_contra hle
    push Not at hle
    refine hnot ⟨h0, h1, 2, 1, by omega, hQ, by omega, by decide, ?_⟩
    norm_num at hle ⊢
    exact hle
  rcases le_or_gt α (1 / 4 : ℝ) with h_a | h_a
  · exact Or.inl (Or.inl (Or.inl ⟨hgt0.le, h_a⟩))
  · rcases le_or_gt α (1 / 2 : ℝ) with h_b | h_b
    · rw [abs_of_nonpos (by linarith)] at hmid
      exact Or.inl (Or.inl (Or.inr ⟨h_a.le, by linarith⟩))
    · rw [abs_of_pos (by linarith)] at hmid
      rcases le_or_gt α (3 / 4 : ℝ) with h_c | h_c
      · exact Or.inl (Or.inr ⟨by linarith, h_c⟩)
      · exact Or.inr ⟨h_c.le, hlt1.le⟩

private noncomputable def expSumS (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))

private lemma continuous_expSumS (X : ℕ) : Continuous (expSumS X) := by
  unfold expSumS
  refine continuous_sum_complex _ _ fun n _ => ?_
  have heq :
      (fun α : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) =
      fun α : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * α) := by
    ext α; unfold e; congr 2; push_cast; ring
  rw [heq]
  exact continuous_const.mul (continuous_e_mul (n : ℝ))

private lemma norm_expSumS_le (X : ℕ) (α : ℝ) : ‖expSumS X α‖ ≤ 6 * (X : ℝ) := by
  unfold expSumS
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 X,
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ ≤
      ArithmeticFunction.vonMangoldt n := by
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ) =
        ((2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (Finset.sum_le_sum hterm).trans (psi_le_six_mul X)

private lemma full_circle_norm_le {L : ℕ} (hL : 1000 ≤ L)
    (hsqrt : 2 * Real.sqrt ((100000 * L : ℕ) : ℝ) * Real.log ((100000 * L : ℕ) : ℝ) ≤ (L : ℝ)) :
    ‖∫ α in Set.Icc (0 : ℝ) 1,
        (expSumS (100000 * L) α) ^ 2 *
          e (-((2 * (100000 * L) - 4 * L : ℕ) : ℝ) * α) *
          ((kernelK L α : ℝ) : ℂ)‖ ≤
      (1 / 10 : ℝ) * (L : ℝ) * ((100000 * L : ℕ) : ℝ) := by
  let X : ℕ := 100000 * L
  let k₀ : ℕ := 2 * X - 4 * L
  let E := evenSet X
  let F : ℝ → ℂ := fun α => (expSumS X α) ^ 2 * e (-(k₀ : ℝ) * α) * ((kernelK L α : ℝ) : ℂ)
  have hfull_eq_sum :
      ∫ α in Set.Icc (0 : ℝ) 1, F α =
        ((∑ k ∈ E, weightW X L k *
            ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
              if m + n = k then
                ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
              else 0 : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hF_rw : ∀ α : ℝ, F α =
        ∑ k ∈ E, ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
          ((weightW X L k *
            (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) *
            e (((((m : ℤ) + (n : ℤ) - (k : ℤ) : ℤ) : ℝ)) * α) := by
      intro α
      dsimp only [F]
      have hrw : (expSumS X α) ^ 2 * e (-(k₀ : ℝ) * α) * ((kernelK L α : ℝ) : ℂ) =
          (expSumS X α) ^ 2 * (e (-(k₀ : ℝ) * α) * ((kernelK L α : ℝ) : ℂ)) := by ring
      rw [hrw, kernel_expansion hL α, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold expSumS
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hm : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) = e ((m : ℝ) * α) := by
        unfold e; congr 1; push_cast; ring
      have hn : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) = e ((n : ℝ) * α) := by
        unfold e; congr 1; push_cast; ring
      rw [hm, hn]
      have heprod : e ((m : ℝ) * α) * e ((n : ℝ) * α) * e (-(k : ℝ) * α) =
          e (((((m : ℤ) + (n : ℤ) - (k : ℤ) : ℤ) : ℝ)) * α) := by
        rw [← e_add, ← e_add]
        congr 1; push_cast; ring
      calc ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * e ((m : ℝ) * α) *
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * α)) *
              (((weightW X L k : ℝ) : ℂ) * e (-(k : ℝ) * α))
          = ((weightW X L k * (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) *
              (e ((m : ℝ) * α) * e ((n : ℝ) * α) * e (-(k : ℝ) * α)) := by
            push_cast; ring
        _ = _ := by rw [heprod]
    have hfun : F = fun α : ℝ =>
        ∑ k ∈ E, ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
          ((weightW X L k *
            (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) *
            e (((((m : ℤ) + (n : ℤ) - (k : ℤ) : ℤ) : ℝ)) * α) := funext hF_rw
    rw [hfun]
    have hint_n : ∀ (k m n : ℕ),
        IntegrableOn
          (fun α : ℝ =>
            ((weightW X L k *
              (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) *
              e (((((m : ℤ) + (n : ℤ) - (k : ℤ) : ℤ) : ℝ)) * α))
          (Set.Ioc (0 : ℝ) 1) volume := fun k m n =>
      (continuous_const.mul (continuous_e_mul _)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_m : ∀ (k m : ℕ),
        IntegrableOn
          (fun α : ℝ => ∑ n ∈ Finset.Icc 1 X,
            ((weightW X L k *
              (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) *
              e (((((m : ℤ) + (n : ℤ) - (k : ℤ) : ℤ) : ℝ)) * α))
          (Set.Ioc (0 : ℝ) 1) volume := fun k m =>
      (continuous_sum_complex _ _ fun n _ =>
        continuous_const.mul (continuous_e_mul _)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_k : ∀ (k : ℕ),
        IntegrableOn
          (fun α : ℝ => ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
            ((weightW X L k *
              (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) *
              e (((((m : ℤ) + (n : ℤ) - (k : ℤ) : ℤ) : ℝ)) * α))
          (Set.Ioc (0 : ℝ) 1) volume := fun k =>
      (continuous_sum_complex _ _ fun m _ =>
        continuous_sum_complex _ _ fun n _ =>
          continuous_const.mul (continuous_e_mul _)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [MeasureTheory.integral_finsetSum E (fun k _ => hint_k k), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 X) (fun m _ => hint_m k m),
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 X) (fun n _ => hint_n k m n),
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_e_int]
    have hiff : ((m : ℤ) + (n : ℤ) - (k : ℤ) = 0) ↔ (m + n = k) := by omega
    by_cases hmn : m + n = k
    · have hmn' : (m : ℤ) + (n : ℤ) - (k : ℤ) = 0 := hiff.mpr hmn
      simp only [hmn, hmn', ↓reduceIte, mul_one, Complex.ofReal_mul]
    · have hmn' : (m : ℤ) + (n : ℤ) - (k : ℤ) ≠ 0 := fun h => hmn (hiff.mp h)
      simp only [hmn, hmn', ↓reduceIte, mul_zero, Complex.ofReal_zero]
  change ‖∫ α in Set.Icc (0 : ℝ) 1, F α‖ ≤ (1 / 10 : ℝ) * (L : ℝ) * (X : ℝ)
  rw [hfull_eq_sum, Complex.norm_real]
  let sum_real : ℝ :=
    ∑ k ∈ E, weightW X L k *
      ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
        if m + n = k then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
        else 0
  have hnn : 0 ≤ sum_real := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg (weightW_nonneg X L k) ?_
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
    split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  rw [Real.norm_of_nonneg hnn]
  let J := Finset.Ioc (X - 8 * L) X
  have hle_sq : sum_real ≤ (∑ m ∈ J, ArithmeticFunction.vonMangoldt m) ^ 2 := by
    have h1 : sum_real ≤
        ∑ k ∈ E, ∑ m ∈ J, ∑ n ∈ J,
          if m + n = k then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
          else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k ≤ 2 * X - 8 * L
      · rw [weightW_eq_zero_of_le hL hk, zero_mul]
        refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
        split_ifs
        · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      · push Not at hk
        have hw1 := weightW_le_one hL k
        have hinner_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
            if m + n = k then
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
            else 0 := by
          refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
          split_ifs
          · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
          · exact le_rfl
        have hle1 : weightW X L k * (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
            if m + n = k then
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
            else 0) ≤
            ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
              if m + n = k then
                ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
              else 0 := by nlinarith
        refine hle1.trans (le_of_eq ?_)
        have hJsub : J ⊆ Finset.Icc 1 X := fun m hm => by
          have hm' := Finset.mem_Ioc.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega, hm'.2⟩
        rw [← Finset.sum_subset hJsub]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hmJ' := Finset.mem_Ioc.mp hm
          rw [← Finset.sum_subset hJsub]
          intro n hn hnJ
          split_ifs with hmn
          · exfalso
            have hn' := Finset.mem_Icc.mp hn
            exact hnJ (Finset.mem_Ioc.mpr ⟨by omega, hn'.2⟩)
          · rfl
        · intro m hm hmJ
          refine Finset.sum_eq_zero fun n hn => ?_
          split_ifs with hmn
          · exfalso
            have hm' := Finset.mem_Icc.mp hm
            have hn' := Finset.mem_Icc.mp hn
            exact hmJ (Finset.mem_Ioc.mpr ⟨by omega, hm'.2⟩)
          · rfl
    refine h1.trans ?_
    rw [Finset.sum_comm]
    have hswap :
        (∑ m ∈ J, ∑ k ∈ E, ∑ n ∈ J,
          if m + n = k then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
          else 0) =
        ∑ m ∈ J, ∑ n ∈ J, ∑ k ∈ E,
          if m + n = k then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
          else 0 :=
      Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hswap]
    have h2 :
        (∑ m ∈ J, ∑ n ∈ J, ∑ k ∈ E,
          if m + n = k then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
          else 0) ≤
        ∑ m ∈ J, ∑ n ∈ J,
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    refine h2.trans_eq ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  have hpsiJ : ∑ m ∈ J, ArithmeticFunction.vonMangoldt m ≤ 89 * (L : ℝ) := by
    have h1 := psi_Ioc_le hL
    linarith
  have hpsiJ_nn : 0 ≤ ∑ m ∈ J, ArithmeticFunction.vonMangoldt m :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsq_le : (∑ m ∈ J, ArithmeticFunction.vonMangoldt m) ^ 2 ≤ (89 * (L : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hpsiJ_nn hpsiJ 2
  have hXL : (X : ℝ) = 100000 * (L : ℝ) := by dsimp only [X]; push_cast; ring
  have hnum : (89 * (L : ℝ)) ^ 2 ≤ (1 / 10 : ℝ) * (L : ℝ) * (X : ℝ) := by
    rw [hXL]; nlinarith
  exact hle_sq.trans (hsq_le.trans hnum)

private lemma setIntegral_union_le_of_nonneg {f : ℝ → ℝ} {A B : Set ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA : IntegrableOn f A volume) (hB : IntegrableOn f B volume) :
    ∫ x in A ∪ B, f x ≤ (∫ x in A, f x) + (∫ x in B, f x) := by
  have hunion : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  rw [hunion, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
    (hB_meas.diff hA_meas) hA (hB.mono_set Set.sdiff_subset)]
  have hle : ∫ x in B \ A, f x ≤ ∫ x in B, f x :=
    MeasureTheory.setIntegral_mono_set hB
      (Filter.Eventually.of_forall hf_nn)
      (Filter.Eventually.of_forall Set.sdiff_subset)
  linarith

private lemma diff_majorArcs_norm_le {L Q : ℕ} (hL : 1000 ≤ L)
    (hQ_ge : (10 ^ 7 : ℝ) ≤ (Q : ℝ))
    (hQ_div_X : (Q : ℝ) / ((100000 * L : ℕ) : ℝ) ≤ 1 / 4) :
    let X : ℕ := 100000 * L
    let majorArcs : Set ℝ :=
      {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)}
    let F : ℝ → ℂ := fun α =>
      (expSumS X α) ^ 2 * e (-((2 * X - 4 * L : ℕ) : ℝ) * α) * ((kernelK L α : ℝ) : ℂ)
    ‖(∫ α in majorArcs, F α) - (∫ α in Set.Icc (0 : ℝ) 1, F α)‖ ≤
      (1 / 10 : ℝ) * (L : ℝ) * (X : ℝ) := by
  intro X majorArcs F
  have hLpos : 0 < L := by omega
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQ2 : 2 ≤ Q := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQposR : (0 : ℝ) < (Q : ℝ) := by linarith
  have hM_meas : MeasurableSet majorArcs := majorArcs_measurable X Q
  have hM_sub : majorArcs ⊆ Set.Icc (0 : ℝ) 1 := fun α hα => ⟨hα.1, hα.2.1⟩
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact (((continuous_expSumS X).pow 2).mul (continuous_e_mul _)).mul
      (Complex.continuous_ofReal.comp (continuous_kernelK L))
  have hIcc_int : IntegrableOn F (Set.Icc (0 : ℝ) 1) volume :=
    hF_cont.continuousOn.integrableOn_Icc
  have hM_int : IntegrableOn F majorArcs volume := hIcc_int.mono_set hM_sub
  have hsplit :
      (∫ α in Set.Icc (0 : ℝ) 1, F α) =
        (∫ α in majorArcs, F α) + (∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, F α) := by
    have hunion : majorArcs ∪ (Set.Icc (0 : ℝ) 1 \ majorArcs) = Set.Icc (0 : ℝ) 1 :=
      Set.union_sdiff_cancel hM_sub
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Icc.diff hM_meas) hM_int (hIcc_int.mono_set Set.sdiff_subset)
  have hsub_eq :
      (∫ α in majorArcs, F α) - (∫ α in Set.Icc (0 : ℝ) 1, F α) =
        -(∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, F α) := by
    rw [hsplit]; ring
  rw [hsub_eq, norm_neg]
  have hF_bd : ∀ α : ℝ, ‖F α‖ ≤ 36 * (X : ℝ) ^ 2 * kernelK L α := by
    intro α
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (kernelK_nonneg L α)]
    have hS2 : ‖expSumS X α‖ ^ 2 ≤ (6 * (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_expSumS_le X α) 2
    have h36 : (6 * (X : ℝ)) ^ 2 = 36 * (X : ℝ) ^ 2 := by ring
    rw [h36] at hS2
    exact mul_le_mul_of_nonneg_right hS2 (kernelK_nonneg L α)
  have hK_Icc : IntegrableOn (kernelK L) (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_kernelK L).continuousOn.integrableOn_Icc
  have hnorm1 : ‖∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, F α‖ ≤
      ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, 36 * (X : ℝ) ^ 2 * kernelK L α := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on
      ((hIcc_int.mono_set Set.sdiff_subset).norm)
      ((hK_Icc.mono_set Set.sdiff_subset).const_mul (36 * (X : ℝ) ^ 2))
      (measurableSet_Icc.diff hM_meas) (fun α _ => hF_bd α)
  rw [MeasureTheory.integral_const_mul] at hnorm1
  let δ : ℝ := (Q : ℝ) / (X : ℝ)
  have hδ0 : 0 < δ := div_pos hQposR hXposR
  have hδ1 : δ ≤ 1 / 4 := hQ_div_X
  let U1 := Set.Icc δ (1 / 4 : ℝ)
  let U2 := Set.Icc (1 / 4 : ℝ) (1 / 2 - δ)
  let U3 := Set.Icc (1 / 2 + δ) (3 / 4 : ℝ)
  let U4 := Set.Icc (3 / 4 : ℝ) (1 - δ)
  have hUsub : Set.Icc (0 : ℝ) 1 \ majorArcs ⊆ ((U1 ∪ U2) ∪ U3) ∪ U4 :=
    Icc_diff_majorArcs_subset hQ2
  have hU1 : IntegrableOn (kernelK L) U1 volume := (continuous_kernelK L).continuousOn.integrableOn_Icc
  have hU2 : IntegrableOn (kernelK L) U2 volume := (continuous_kernelK L).continuousOn.integrableOn_Icc
  have hU3 : IntegrableOn (kernelK L) U3 volume := (continuous_kernelK L).continuousOn.integrableOn_Icc
  have hU4 : IntegrableOn (kernelK L) U4 volume := (continuous_kernelK L).continuousOn.integrableOn_Icc
  have hU12 : IntegrableOn (kernelK L) (U1 ∪ U2) volume := hU1.union hU2
  have hU123 : IntegrableOn (kernelK L) ((U1 ∪ U2) ∪ U3) volume := hU12.union hU3
  have hUall : IntegrableOn (kernelK L) (((U1 ∪ U2) ∪ U3) ∪ U4) volume := hU123.union hU4
  have hmU1 : MeasurableSet U1 := measurableSet_Icc
  have hmU2 : MeasurableSet U2 := measurableSet_Icc
  have hmU3 : MeasurableSet U3 := measurableSet_Icc
  have hmU4 : MeasurableSet U4 := measurableSet_Icc
  have hK_mono :
      ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, kernelK L α ≤
        (∫ α in U1, kernelK L α) + (∫ α in U2, kernelK L α) +
        (∫ α in U3, kernelK L α) + (∫ α in U4, kernelK L α) := by
    have h0 : ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, kernelK L α ≤
        ∫ α in ((U1 ∪ U2) ∪ U3) ∪ U4, kernelK L α :=
      MeasureTheory.setIntegral_mono_set hUall
        (Filter.Eventually.of_forall (fun α => kernelK_nonneg L α))
        (Filter.Eventually.of_forall hUsub)
    have h1 : ∫ α in ((U1 ∪ U2) ∪ U3) ∪ U4, kernelK L α ≤
        (∫ α in (U1 ∪ U2) ∪ U3, kernelK L α) + (∫ α in U4, kernelK L α) :=
      setIntegral_union_le_of_nonneg (kernelK_nonneg L) ((hmU1.union hmU2).union hmU3) hmU4 hU123 hU4
    have h2 : ∫ α in (U1 ∪ U2) ∪ U3, kernelK L α ≤
        (∫ α in U1 ∪ U2, kernelK L α) + (∫ α in U3, kernelK L α) :=
      setIntegral_union_le_of_nonneg (kernelK_nonneg L) (hmU1.union hmU2) hmU3 hU12 hU3
    have h3 : ∫ α in U1 ∪ U2, kernelK L α ≤
        (∫ α in U1, kernelK L α) + (∫ α in U2, kernelK L α) :=
      setIntegral_union_le_of_nonneg (kernelK_nonneg L) hmU1 hmU2 hU1 hU2
    linarith
  have h4p := integral_kernelK_four_pieces hLpos hδ0 hδ1
  have hK_le : ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs, kernelK L α ≤
      1 / (192 * (L : ℝ) ^ 3 * δ ^ 3) := hK_mono.trans h4p
  have hcomb : 36 * (X : ℝ) ^ 2 * (1 / (192 * (L : ℝ) ^ 3 * δ ^ 3)) ≤
      (1 / 10 : ℝ) * (L : ℝ) * (X : ℝ) := by
    have heq : 36 * (X : ℝ) ^ 2 * (1 / (192 * (L : ℝ) ^ 3 * δ ^ 3)) =
        (3 * (X : ℝ) ^ 4 / (16 * (L : ℝ) ^ 4 * (Q : ℝ) ^ 3)) * ((L : ℝ) * (X : ℝ)) := by
      dsimp only [δ]
      have hL_ne : (L : ℝ) ≠ 0 := hLposR.ne'
      have hX_ne : (X : ℝ) ≠ 0 := hXposR.ne'
      have hQ_ne : (Q : ℝ) ≠ 0 := hQposR.ne'
      field_simp [hL_ne, hX_ne, hQ_ne]
      ring
    rw [heq]
    have hXL : (X : ℝ) = 100000 * (L : ℝ) := by dsimp only [X]; push_cast; ring
    have hcoeff : 3 * (X : ℝ) ^ 4 / (16 * (L : ℝ) ^ 4 * (Q : ℝ) ^ 3) ≤ 1 / 10 := by
      rw [hXL]
      have hQ3 : (10 ^ 21 : ℝ) ≤ (Q : ℝ) ^ 3 := by
        calc (10 ^ 21 : ℝ) = (10 ^ 7 : ℝ) ^ 3 := by norm_num
          _ ≤ (Q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hQ_ge 3
      have hden_pos : 0 < 16 * (L : ℝ) ^ 4 * (Q : ℝ) ^ 3 := by positivity
      rw [div_le_iff₀ hden_pos]
      have hL4_pos : 0 < (L : ℝ) ^ 4 := by positivity
      have hnum : (3 : ℝ) * 100000 ^ 4 ≤ (1 / 10 : ℝ) * (16 * 10 ^ 21) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_left hQ3 hL4_pos.le]
    have hLX_nn : 0 ≤ (L : ℝ) * (X : ℝ) := by positivity
    nlinarith
  exact hnorm1.trans ((mul_le_mul_of_nonneg_left hK_le (by positivity)).trans hcomb)

private lemma refute_core {L Q P : ℕ} {C : ℝ}
    (hL1000 : 1000 ≤ L)
    (hQ_ge : (10 ^ 7 : ℝ) ≤ (Q : ℝ))
    (hQ_div_X : (Q : ℝ) / ((100000 * L : ℕ) : ℝ) ≤ 1 / 4)
    (hsqrt_log_le_L :
      2 * Real.sqrt ((100000 * L : ℕ) : ℝ) * Real.log ((100000 * L : ℕ) : ℝ) ≤ (L : ℝ))
    (hlogX_gt_C : 100000 * C < Real.log ((100000 * L : ℕ) : ℝ))
    (hinst :
      let X : ℕ := 100000 * L
      let majorArcs : Set ℝ :=
        {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
          ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
            |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)}
      let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)))
      ∑ k ∈ evenSet X,
        ‖(∫ α in majorArcs,
            (expSumS X α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
          (((k : ℝ) * sing k : ℝ) : ℂ)‖ ^ 2 ≤
        C * (X : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-(1 : ℝ)))) :
    False := by
  let X : ℕ := 100000 * L
  let E := evenSet X
  let majorArcs : Set ℝ :=
    {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)}
  let sing : ℕ → ℝ := fun k =>
    2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)))
  let k₀ : ℕ := 2 * X - 4 * L
  let I_M : ℕ → ℂ := fun k =>
    ∫ α in majorArcs,
      (expSumS X α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  let F : ℝ → ℂ := fun α => (expSumS X α) ^ 2 * e (-(k₀ : ℝ) * α) * ((kernelK L α : ℝ) : ℂ)
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmain_lower : (3 / 2 : ℝ) * (L : ℝ) * (X : ℝ) ≤
      ∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) := by
    have hterm : ∀ k ∈ E,
        (3 / 2 : ℝ) * (X : ℝ) * weightW X L k ≤ weightW X L k * ((k : ℝ) * sing k) := by
      intro k _
      by_cases hk : k ≤ 2 * X - 8 * L
      · have hw0 : weightW X L k = 0 := weightW_eq_zero_of_le hL1000 hk
        rw [hw0]; simp
      · push Not at hk
        have hks : (3 / 2 : ℝ) * (X : ℝ) ≤ (k : ℝ) := by
          have h1 : 3 * X ≤ 2 * k := by dsimp only [X] at hk ⊢; omega
          have h2 : (3 : ℝ) * (X : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h1
          linarith
        have hsing : (1 : ℝ) ≤ sing k := sing_ge_one P k
        have hw0 := weightW_nonneg X L k
        have hks2 : (3 / 2 : ℝ) * (X : ℝ) ≤ (k : ℝ) * sing k := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        calc (3 / 2 : ℝ) * (X : ℝ) * weightW X L k
            = weightW X L k * ((3 / 2 : ℝ) * (X : ℝ)) := by ring
          _ ≤ weightW X L k * ((k : ℝ) * sing k) := mul_le_mul_of_nonneg_left hks2 hw0
    calc (3 / 2 : ℝ) * (L : ℝ) * (X : ℝ)
        = (3 / 2 : ℝ) * (X : ℝ) * ∑ k ∈ E, weightW X L k := by
          rw [sum_weightW hL1000]; ring
      _ = ∑ k ∈ E, (3 / 2 : ℝ) * (X : ℝ) * weightW X L k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) := Finset.sum_le_sum hterm
  have hM_meas : MeasurableSet majorArcs := majorArcs_measurable X Q
  have hM_sub : majorArcs ⊆ Set.Icc (0 : ℝ) 1 := fun α hα => ⟨hα.1, hα.2.1⟩
  have hM_int : ∀ f : ℝ → ℂ, Continuous f → IntegrableOn f majorArcs volume :=
    fun f hf => hf.continuousOn.integrableOn_Icc.mono_set hM_sub
  have hweighted_I_M :
      ∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * I_M k = ∫ α in majorArcs, F α := by
    have h1 :
        ∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * I_M k =
          ∑ k ∈ E, ∫ α in majorArcs,
            ((weightW X L k : ℝ) : ℂ) *
              ((expSumS X α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [I_M]
      rw [← MeasureTheory.integral_const_mul]
    rw [h1, ← MeasureTheory.integral_finsetSum]
    · refine MeasureTheory.setIntegral_congr_fun hM_meas fun α _ => ?_
      dsimp only [F]
      have hexp := kernel_expansion hL1000 α
      have hrw :
          (expSumS X α) ^ 2 * e (-(k₀ : ℝ) * α) * ((kernelK L α : ℝ) : ℂ) =
            (expSumS X α) ^ 2 * (e (-(k₀ : ℝ) * α) * ((kernelK L α : ℝ) : ℂ)) := by ring
      rw [hrw, hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hek : e (-(k : ℝ) * α) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) := by
        unfold e
        congr 1; push_cast; ring
      rw [hek]
      ring
    · intro k _
      refine hM_int _ ?_
      have heq :
          (fun α : ℝ => ((weightW X L k : ℝ) : ℂ) *
            ((expSumS X α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))) =
          fun α : ℝ => ((weightW X L k : ℝ) : ℂ) * ((expSumS X α) ^ 2 * e (-(k : ℝ) * α)) := by
        ext α; unfold e; congr 3; push_cast; ring
      rw [heq]
      exact continuous_const.mul (((continuous_expSumS X).pow 2).mul (continuous_e_mul (-(k : ℝ))))
  have hfull_norm_le : ‖∫ α in Set.Icc (0 : ℝ) 1, F α‖ ≤ (1 / 10 : ℝ) * (L : ℝ) * (X : ℝ) :=
    full_circle_norm_le hL1000 hsqrt_log_le_L
  have hdiff_norm_le :
      ‖(∫ α in majorArcs, F α) - (∫ α in Set.Icc (0 : ℝ) 1, F α)‖ ≤
        (1 / 10 : ℝ) * (L : ℝ) * (X : ℝ) :=
    diff_majorArcs_norm_le hL1000 hQ_ge hQ_div_X
  have hIM_sum_le : ‖∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * I_M k‖ ≤
      (2 / 10 : ℝ) * (L : ℝ) * (X : ℝ) := by
    rw [hweighted_I_M]
    have htri : ‖∫ α in majorArcs, F α‖ ≤
        ‖(∫ α in majorArcs, F α) - (∫ α in Set.Icc (0 : ℝ) 1, F α)‖ +
          ‖∫ α in Set.Icc (0 : ℝ) 1, F α‖ := by
      have heq : (∫ α in majorArcs, F α) =
          ((∫ α in majorArcs, F α) - (∫ α in Set.Icc (0 : ℝ) 1, F α)) +
            (∫ α in Set.Icc (0 : ℝ) 1, F α) := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith
  have hdiff_sum_ge : (L : ℝ) * (X : ℝ) ≤
      ∑ k ∈ E, weightW X L k * ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖ := by
    have h1 :
        (∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k)) -
          ‖∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * I_M k‖ ≤
        ‖∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * (I_M k - (((k : ℝ) * sing k : ℝ) : ℂ))‖ := by
      have hmain_nn : 0 ≤ ∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) := by
        refine Finset.sum_nonneg fun k _ => mul_nonneg (weightW_nonneg X L k) ?_
        have hsing : (1 : ℝ) ≤ sing k := sing_ge_one P k
        positivity
      have hnorm_main :
          ‖((∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) : ℝ) : ℂ)‖ =
            ∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hmain_nn]
      have hdiff_eq :
          (∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * (I_M k - (((k : ℝ) * sing k : ℝ) : ℂ))) =
            (∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * I_M k) -
              ((∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hdiff_eq]
      conv_lhs => rw [← hnorm_main]
      have hrev := norm_sub_norm_le
        ((∑ k ∈ E, weightW X L k * ((k : ℝ) * sing k) : ℝ) : ℂ)
        (∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * I_M k)
      rw [norm_sub_rev] at hrev
      exact hrev
    have h2 :
        ‖∑ k ∈ E, ((weightW X L k : ℝ) : ℂ) * (I_M k - (((k : ℝ) * sing k : ℝ) : ℂ))‖ ≤
          ∑ k ∈ E, weightW X L k * ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightW_nonneg X L k)]
    have hLX_pos : 0 < (L : ℝ) * (X : ℝ) := mul_pos hLposR hXposR
    linarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq E
    (fun k => weightW X L k)
    (fun k => ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖)
  have hsq_lo : ((L : ℝ) * (X : ℝ)) ^ 2 ≤
      (∑ k ∈ E, weightW X L k * ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff_sum_ge 2
  have hw2_le : ∑ k ∈ E, (weightW X L k) ^ 2 ≤ (L : ℝ) := sum_weightW_sq_le hL1000
  have hL2_nn : 0 ≤ ∑ k ∈ E, ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrpow_neg : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = (Real.log (X : ℝ))⁻¹ := by
    rw [Real.rpow_neg hlogX_pos.le, Real.rpow_one]
  have hinst' :
      ∑ k ∈ E, ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖ ^ 2 ≤
        C * (X : ℝ) * ((X : ℝ) ^ 2) * (Real.log (X : ℝ))⁻¹ := by
    rw [← hrpow_neg]
    exact hinst
  have hcomb_cs : ((L : ℝ) * (X : ℝ)) ^ 2 ≤
      (L : ℝ) * (C * (X : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ))⁻¹) := by
    calc ((L : ℝ) * (X : ℝ)) ^ 2
        ≤ (∑ k ∈ E, weightW X L k * ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖) ^ 2 := hsq_lo
      _ ≤ (∑ k ∈ E, (weightW X L k) ^ 2) *
            (∑ k ∈ E, ‖I_M k - (((k : ℝ) * sing k : ℝ) : ℂ)‖ ^ 2) := hCS
      _ ≤ (L : ℝ) * (C * (X : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ))⁻¹) :=
          mul_le_mul hw2_le hinst' hL2_nn hLposR.le
  have hfinal : Real.log (X : ℝ) ≤ 100000 * C := by
    have hmul := mul_le_mul_of_nonneg_right hcomb_cs hlogX_pos.le
    have hrhs : (L : ℝ) * (C * (X : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ))⁻¹) * Real.log (X : ℝ) =
        (L : ℝ) * C * (X : ℝ) ^ 3 := by
      field_simp [hlogX_pos.ne']
    rw [hrhs] at hmul
    have hXL : (X : ℝ) = 100000 * (L : ℝ) := by dsimp only [X]; push_cast; ring
    have hpos_fac : 0 < (L : ℝ) ^ 2 * (X : ℝ) ^ 2 := by positivity
    have hrew : (L : ℝ) * C * (X : ℝ) ^ 3 = (100000 * C) * ((L : ℝ) ^ 2 * (X : ℝ) ^ 2) := by
      rw [hXL]; ring
    have hlhs : ((L : ℝ) * (X : ℝ)) ^ 2 * Real.log (X : ℝ) =
        Real.log (X : ℝ) * ((L : ℝ) ^ 2 * (X : ℝ) ^ 2) := by ring
    rw [hlhs, hrew] at hmul
    exact le_of_mul_le_mul_right hmul hpos_fac
  linarith

end RefutePPMajorArcL2

theorem Conjectures.Cuts.Refute1bf8a4f1274bbab3801f0bee : ¬ (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ),
      4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
      let Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B);
      let P : ℕ := max 3 Q;
      let majorArcs : Set ℝ :=
        {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
          ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
            |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
      let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
      let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        ‖MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume majorArcs)
          (fun α : ℝ =>
            (S α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
          (((k : ℝ) * sing k : ℝ) : ℂ)‖ ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  open MeasureTheory Finset Real Complex RefutePPMajorArcL2 in
  intro hmain
  obtain ⟨B, C, hB, hC, hbound⟩ := hmain 1 (1 / 3 : ℝ) zero_lt_one (by norm_num)
  -- Choose L large enough so all quantitative thresholds hold simultaneously
  let X₁ : ℝ := Real.exp ((10 ^ 7 : ℝ) ^ (1 / B))
  let X₂ : ℝ := Real.exp (100000 * C + 1)
  let X₃ : ℝ := (4 * (2 * B) ^ B + 1) ^ 2
  let X₄ : ℝ := (800000 : ℝ) ^ 4
  let L : ℕ := max 1000 (Nat.ceil (max (max X₁ X₂) (max X₃ X₄)))
  have hL1000 : 1000 ≤ L := le_max_left _ _
  have hLpos : 0 < L := by omega
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  let X : ℕ := 100000 * L
  have hX4 : 4 ≤ X := by omega
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge_L : (L : ℝ) ≤ (X : ℝ) := by
    dsimp only [X]; push_cast; linarith
  have hL_ge_max : max (max X₁ X₂) (max X₃ X₄) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1000 _))
  have hX_ge_X1 : X₁ ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans (hL_ge_max.trans hX_ge_L)
  have hX_ge_X2 : X₂ ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans (hL_ge_max.trans hX_ge_L)
  have hX_ge_X3 : X₃ ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (hL_ge_max.trans hX_ge_L)
  have hX_ge_X4 : X₄ ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans (hL_ge_max.trans hX_ge_L)
  -- Instantiate hbound with H = X
  have hH_lo : (X : ℝ) ^ (((1 : ℝ) / 3) + (1 / 3 : ℝ)) ≤ (X : ℝ) := by
    calc (X : ℝ) ^ (((1 : ℝ) / 3) + (1 / 3 : ℝ))
        ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hinst := hbound X X hX4 hH_lo le_rfl
  dsimp only at hinst
  set Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B)
  set P : ℕ := max 3 Q
  set majorArcs : Set ℝ :=
    {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)}
  set S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
  set sing : ℕ → ℝ := fun k =>
    2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)))
  -- Quantitative consequences of the choice of L
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_gt_C : 100000 * C < Real.log (X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hX_ge_X2
    rw [Real.log_exp] at h
    linarith
  have hQ_ge : (10 ^ 7 : ℝ) ≤ (Q : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hX_ge_X1
    rw [Real.log_exp] at h1
    have h2 : ((10 ^ 7 : ℝ) ^ (1 / B)) ^ B ≤ (Real.log (X : ℝ)) ^ B :=
      Real.rpow_le_rpow (by positivity) h1 hB.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hB.ne', Real.rpow_one] at h2
    have hnat : 10 ^ 7 ≤ Q := Nat.le_floor (by norm_num at h2 ⊢; exact h2)
    exact_mod_cast hnat
  have hQ2 : 2 ≤ Q := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQposR : (0 : ℝ) < (Q : ℝ) := by linarith
  have hQ_div_X : (Q : ℝ) / (X : ℝ) ≤ 1 / 4 := by
    have hQle : (Q : ℝ) ≤ (Real.log (X : ℝ)) ^ B := Nat.floor_le (by positivity)
    have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 / (2 * B)) / (1 / (2 * B)) :=
      Real.log_le_rpow_div hXposR.le (by positivity)
    have hlog_le' : Real.log (X : ℝ) ≤ (2 * B) * (X : ℝ) ^ (1 / (2 * B)) := by
      refine hlog_le.trans_eq ?_
      field_simp [hB.ne']
    have hrpow : (Real.log (X : ℝ)) ^ B ≤ (2 * B) ^ B * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.log (X : ℝ)) ^ B
          ≤ ((2 * B) * (X : ℝ) ^ (1 / (2 * B))) ^ B :=
            Real.rpow_le_rpow hlogX_pos.le hlog_le' hB.le
        _ = (2 * B) ^ B * ((X : ℝ) ^ (1 / (2 * B))) ^ B :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 * B) ^ B * (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hXposR.le]
            congr 2
            field_simp [hB.ne']
    have hsqrt_ge : 4 * (2 * B) ^ B ≤ Real.sqrt (X : ℝ) := by
      have h0 : 0 ≤ 4 * (2 * B) ^ B + 1 := by positivity
      have hsq : Real.sqrt X₃ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hX_ge_X3
      rw [Real.sqrt_sq h0] at hsq
      linarith
    have h4Q : 4 * (Q : ℝ) ≤ (X : ℝ) := by
      have hsqrt_eq : (X : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow (X : ℝ)).symm
      rw [hsqrt_eq] at hrpow
      have hmul : 4 * (2 * B) ^ B * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hXposR.le] at hmul
      linarith
    rw [div_le_iff₀ hXposR]
    linarith
  have hsqrt_log_le_L : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (L : ℝ) := by
    have hlog := Real.log_le_rpow_div hXposR.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have hlog' : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hq4 : (800000 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (800000 : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) := by
        simpa [X₄] using hX_ge_X4
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hmul : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ 8 * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hsq : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h1 : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
          2 * Real.sqrt (X : ℝ) * (4 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      refine h1.trans_eq ?_
      rw [hsq]
      have hadd : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hXposR]; norm_num
      linarith
    have h34 : 800000 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hq4 (Real.rpow_nonneg hXposR.le (3 / 4 : ℝ))
      have hadd : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXposR]; norm_num
      linarith
    have hXL : (X : ℝ) = 100000 * (L : ℝ) := by dsimp only [X]; push_cast; ring
    linarith
  -- Finish via refute_core with parameters L, Q, P
  refine refute_core (L := L) (Q := Q) (P := P) (C := C)
    hL1000 hQ_ge hQ_div_X hsqrt_log_le_L hlogX_gt_C ?_
  refine (le_of_eq ?_).trans hinst
  refine Finset.sum_congr ?_ fun k _ => ?_
  · ext k
    simp only [evenSet, Finset.mem_filter, Finset.mem_Ioc]
    omega
  · have hsing_eq :
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
        2 * (∏ p ∈ @Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 3 P),
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p ∣ k) (fun _ => Classical.propDecidable _) (Finset.Icc 3 P),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      congr 1
      · congr 1
        exact Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl)
      · exact Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) (fun _ _ => rfl)
    dsimp only [expSumS]
    rw [hsing_eq]
