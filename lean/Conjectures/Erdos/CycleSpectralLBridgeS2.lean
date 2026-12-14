import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Function
open scoped Topology

private theorem summable_complex_reciprocal_fourths (z : ℂ) :
    Summable fun k : ℤ => 1 / (z + (k : ℂ)) ^ 4 := by
  simpa using EisensteinSeries.linear_right_summable z 1 (k := 4) (by decide)

private theorem summable_real_reciprocal_fourths (x : ℝ) :
    Summable fun k : ℤ => 1 / (x + (k : ℝ)) ^ 4 := by
  apply Complex.summable_ofReal.mp
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_intCast] using summable_complex_reciprocal_fourths (x : ℂ)

-- Differentiate the cotangent once and the resulting reciprocal square twice.
private theorem complex_reciprocal_fourth_sum {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (∑' k : ℤ, 1 / (z + (k : ℂ)) ^ 4) =
      (Real.pi : ℂ) ^ 4 / Complex.sin ((Real.pi : ℂ) * z) ^ 4 -
        (2 / 3 : ℂ) * (Real.pi : ℂ) ^ 4 / Complex.sin ((Real.pi : ℂ) * z) ^ 2 := by
  let p : ℂ := Real.pi
  let s := UpperHalfPlane.upperHalfPlaneSet
  let sin (w : ℂ) := Complex.sin (p * w)
  let cos (w : ℂ) := Complex.cos (p * w)
  let cot (w : ℂ) := p * Complex.cot (p * w)
  have hs : IsOpen s := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hnonzero (w : ℂ) (hw : w ∈ s) : sin w ≠ 0 :=
    sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement ⟨w, hw⟩)
  have htrig (w : ℂ) : sin w ^ 2 + cos w ^ 2 = 1 := Complex.sin_sq_add_cos_sq (p * w)
  have hsin (w : ℂ) : HasDerivAt sin (cos w * p) w :=
    (Complex.hasDerivAt_sin (p * w)).comp w (hasDerivAt_const_mul p)
  have hcos (w : ℂ) : HasDerivAt cos (-sin w * p) w :=
    (Complex.hasDerivAt_cos (p * w)).comp w (hasDerivAt_const_mul p)
  have hfirst (w : ℂ) (hw : w ∈ s) :
      iteratedDerivWithin 1 cot s w = -(p ^ 2 / sin w ^ 2) := by
    have h : HasDerivAt cot (-(p ^ 2 / sin w ^ 2)) w := by
      refine (((hcos w).fun_div (hsin w) (hnonzero w hw)).const_mul p).congr_deriv ?_
      calc
        _ = p * ((-p * (sin w ^ 2 + cos w ^ 2)) / sin w ^ 2) := by ring
        _ = _ := by
          rw [htrig w]
          ring
    rw [iteratedDerivWithin_one]
    exact h.hasDerivWithinAt.derivWithin (hs.uniqueDiffWithinAt hw)
  have hsecond (w : ℂ) (hw : w ∈ s) :
      iteratedDerivWithin 2 cot s w = 2 * p ^ 3 * cos w / sin w ^ 3 := by
    have h : HasDerivAt (fun u => -(p ^ 2 / sin u ^ 2)) (2 * p ^ 3 * cos w / sin w ^ 3) w := by
      refine ((hasDerivAt_const w (p ^ 2)).fun_div ((hsin w).fun_pow 2)
        (pow_ne_zero 2 (hnonzero w hw))).neg.congr_deriv ?_
      field_simp [hnonzero w hw]
      ring
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ,
      derivWithin_congr hfirst (hfirst w hw)]
    exact h.hasDerivWithinAt.derivWithin (hs.uniqueDiffWithinAt hw)
  have hthird : iteratedDerivWithin 3 cot s z =
      -(2 * p ^ 4 * sin z ^ 2 + 6 * p ^ 4 * cos z ^ 2) / sin z ^ 4 := by
    have h : HasDerivAt (fun w => 2 * p ^ 3 * cos w / sin w ^ 3)
        (-(2 * p ^ 4 * sin z ^ 2 + 6 * p ^ 4 * cos z ^ 2) / sin z ^ 4) z := by
      refine (((hcos z).const_mul (2 * p ^ 3)).fun_div ((hsin z).fun_pow 3)
        (pow_ne_zero 3 (hnonzero z hz))).congr_deriv ?_
      field_simp [hnonzero z hz]
      ring
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDerivWithin_succ,
      derivWithin_congr hsecond (hsecond z hz)]
    exact h.hasDerivWithinAt.derivWithin (hs.uniqueDiffWithinAt hz)
  have hseries := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 3) (by decide) hz
  change iteratedDerivWithin 3 cot s z = _ at hseries
  rw [hthird] at hseries
  norm_num [Nat.factorial] at hseries
  have hcosSq : cos z ^ 2 = 1 - sin z ^ 2 := by
    linear_combination htrig z
  calc
    (∑' k : ℤ, 1 / (z + (k : ℂ)) ^ 4) =
        (2 * p ^ 4 * sin z ^ 2 + 6 * p ^ 4 * cos z ^ 2) / sin z ^ 4 / 6 := by
      simp only [one_div]
      linear_combination (1 / 6 : ℂ) * hseries
    _ = _ := by
      change _ = p ^ 4 / sin z ^ 4 - (2 / 3 : ℂ) * p ^ 4 / sin z ^ 2
      rw [hcosSq]
      field_simp [hnonzero z hz]
      ring

private theorem sin_pi_mul_pos_of_unit_interval {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx₀)
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx₁ Real.pi_pos)

-- Use the vertical limit argument from CycleSpectralLBridgeS1 at fourth powers.
private theorem real_reciprocal_fourth_sum {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    (∑' k : ℤ, 1 / (x + (k : ℝ)) ^ 4) =
      Real.pi ^ 4 / Real.sin (Real.pi * x) ^ 4 -
        (2 / 3 : ℝ) * Real.pi ^ 4 / Real.sin (Real.pi * x) ^ 2 := by
  let z (t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  have hz : Tendsto z (𝓝[Set.Ioi 0] 0) (𝓝 (x : ℂ)) := by
    have hz₀ : ContinuousAt z 0 := by fun_prop
    simpa only [z, Complex.ofReal_zero, zero_mul, add_zero] using
      (hz₀.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hnonzero (k : ℤ) : (x : ℂ) + (k : ℂ) ≠ 0 := by
    intro hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.ofReal_re, Complex.intCast_re, Complex.zero_re] at hre
    have hleft : (-1 : ℝ) < (k : ℝ) := by linarith
    have hright : (k : ℝ) < 0 := by linarith
    have hleft' : (-1 : ℤ) < k := by exact_mod_cast hleft
    have hright' : k < 0 := by exact_mod_cast hright
    omega
  have hsin : Complex.sin ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact (sin_pi_mul_pos_of_unit_interval hx₀ hx₁).ne'
  have hsumLimit : Tendsto (fun t : ℝ => ∑' k : ℤ, 1 / (z t + (k : ℂ)) ^ 4)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∑' k : ℤ, 1 / ((x : ℂ) + (k : ℂ)) ^ 4)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_complex_reciprocal_fourths (x : ℂ)).norm
      (fun k => ?_) (Eventually.of_forall fun t k => ?_)
    · have hc : ContinuousAt (fun w : ℂ => 1 / (w + (k : ℂ)) ^ 4) (x : ℂ) := by
        fun_prop (disch := exact pow_ne_zero 4 (hnonzero k))
      exact hc.tendsto.comp hz
    · simp only [norm_div, norm_one, norm_pow]
      apply one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr (hnonzero k)) 4)
      gcongr
      simpa [z, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.norm_real] using
        Complex.abs_re_le_norm (z t + (k : ℂ))
  let g (w : ℂ) : ℂ :=
    (Real.pi : ℂ) ^ 4 / Complex.sin ((Real.pi : ℂ) * w) ^ 4 -
      (2 / 3 : ℂ) * (Real.pi : ℂ) ^ 4 / Complex.sin ((Real.pi : ℂ) * w) ^ 2
  have hg : ContinuousAt g (x : ℂ) := by
    dsimp only [g]
    fun_prop (disch := exact pow_ne_zero _ hsin)
  have hcomplex := tendsto_nhds_unique_of_eventuallyEq hsumLimit (hg.tendsto.comp hz) (by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact complex_reciprocal_fourth_sum (by simpa [z, UpperHalfPlane.upperHalfPlaneSet] using ht))
  apply Complex.ofReal_injective
  simpa only [g, Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_intCast,
    Complex.ofReal_sin, Complex.ofReal_mul] using hcomplex

theorem Conjectures.Erdos.CycleSpectralLBridgeS2 : (∀ q : ℕ, 2 ≤ q → ∀ χ : ℤ → ℝ, χ 0 = 0 → (∀ n : ℤ, χ (n + (q : ℤ)) = χ n) → (∀ n : ℤ, χ (-n) = χ n) → Finset.sum (Finset.Ico 1 q) (fun j => χ (j : ℤ) / ((4 * (Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) ^ 2) ^ 2)) = ((q : ℝ) ^ 4 / (8 * Real.pi ^ 4)) * (∑' n : ℕ, χ ((n : ℤ) + 1) / (((n : ℝ) + 1) ^ 4)) + (1 / 6 : ℝ) * Finset.sum (Finset.Ico 1 q) (fun j => χ (j : ℤ) / (4 * (Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) ^ 2))) := by
  intro q hq χ hzero hperiod heven
  have hqNat : 0 < q := by omega
  have hqReal : 0 < (q : ℝ) := by exact_mod_cast hqNat
  have : NeZero q := ⟨hqNat.ne'⟩
  have hper : Periodic χ (q : ℤ) := hperiod
  let f (n : ℤ) : ℝ := χ n / (n : ℝ) ^ 4
  let residueTerm (j : ℕ) (k : ℤ) : ℝ := f (k * (q : ℤ) + (j : ℤ))
  have hterm (j : ℕ) (k : ℤ) :
      residueTerm j k = (χ (j : ℤ) / (q : ℝ) ^ 4) * (1 / ((j : ℝ) / (q : ℝ) + (k : ℝ)) ^ 4) := by
    have hshift : χ (k * (q : ℤ) + (j : ℤ)) = χ (j : ℤ) := by
      simpa only [Int.cast_id, add_comm] using hper.int_mul k (j : ℤ)
    have hscale : (q : ℝ) * ((j : ℝ) / (q : ℝ) + (k : ℝ)) = (k : ℝ) * (q : ℝ) + (j : ℝ) := by
      rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hqReal.ne']
      ring
    simp only [residueTerm, f, hshift, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [div_mul_div_comm, mul_one, ← mul_pow, hscale]
  have hsummable (j : ℕ) : Summable (residueTerm j) := by
    exact ((summable_real_reciprocal_fourths ((j : ℝ) / (q : ℝ))).mul_left
      (χ (j : ℤ) / (q : ℝ) ^ 4)).congr fun k => (hterm j k).symm
  -- Group the absolutely convergent integer sum by quotient and remainder.
  let e : Fin q × ℤ ≃ ℤ := (Equiv.prodComm (Fin q) ℤ).trans (Int.divModEquiv q).symm
  have hprod : Summable (fun p => f (e p)) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨?_, Summable.of_finite⟩
    exact fun j => (hsummable (j : ℕ)).norm
  have hf : Summable f := e.summable_iff.mp hprod
  have hresidueZero : (∑' k : ℤ, residueTerm 0 k) = 0 := by
    simp [hterm, hzero]
  have hresidues : (∑' n : ℤ, f n) = ∑ j ∈ Finset.Ico 1 q, ∑' k : ℤ, residueTerm j k := by
    rw [← e.tsum_eq f, hprod.tsum_prod, tsum_fintype]
    change (∑ j : Fin q, ∑' k : ℤ, residueTerm (j : ℕ) k) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑' k : ℤ, residueTerm j k) q,
      Finset.sum_range_eq_add_Ico _ hqNat, hresidueZero, zero_add]
  have hfEven : f.Even := by
    intro n
    simp only [f, heven, Int.cast_neg, (by decide : Even (4 : ℕ)).neg_pow]
  have htwo : (∑' n : ℤ, f n) =
      2 * (∑' n : ℕ, χ ((n : ℤ) + 1) / (((n : ℝ) + 1) ^ 4)) := by
    have hh := tsum_int_eq_zero_add_two_mul_tsum_pnat hfEven hf
    change (∑' n : ℤ, f n) = f 0 + 2 • ∑' n : ℕ+, f ((n : ℕ) : ℤ) at hh
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ))] at hh
    simpa only [f, hzero, zero_div, zero_add, two_nsmul, two_mul, Nat.cast_add, Nat.cast_one,
      Int.cast_natCast, Int.cast_add, Int.cast_one] using hh
  have hscaled :
      (∑ j ∈ Finset.Ico 1 q, χ (j : ℤ) / ((4 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)) ^ 2) ^ 2)) -
        (1 / 6 : ℝ) * (∑ j ∈ Finset.Ico 1 q, χ (j : ℤ) / (4 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)) ^ 2)) =
      ((q : ℝ) ^ 4 / (16 * Real.pi ^ 4)) * (∑ j ∈ Finset.Ico 1 q, ∑' k : ℤ, residueTerm j k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hjq : (j : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hx₀ : 0 < (j : ℝ) / (q : ℝ) := div_pos hj₀ hqReal
    have hx₁ : (j : ℝ) / (q : ℝ) < 1 := (div_lt_one hqReal).2 hjq
    have hsin := (sin_pi_mul_pos_of_unit_interval hx₀ hx₁).ne'
    simp_rw [hterm, tsum_mul_left, real_reciprocal_fourth_sum hx₀ hx₁, mul_div_assoc]
    field_simp [hqReal.ne', Real.pi_ne_zero, hsin]
    ring
  rw [← hresidues, htwo] at hscaled
  linear_combination hscaled
