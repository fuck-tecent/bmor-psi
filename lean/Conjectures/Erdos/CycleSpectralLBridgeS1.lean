import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Function
open scoped Topology

private theorem summable_complex_reciprocal_squares (z : ℂ) :
    Summable fun k : ℤ => 1 / (z + (k : ℂ)) ^ 2 := by
  simpa using EisensteinSeries.linear_right_summable z 1 (by decide : (2 : ℤ) ≤ 2)

private theorem summable_real_reciprocal_squares (x : ℝ) :
    Summable fun k : ℤ => 1 / (x + (k : ℝ)) ^ 2 := by
  apply Complex.summable_ofReal.mp
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_intCast] using summable_complex_reciprocal_squares (x : ℂ)

private theorem complex_reciprocal_square_sum {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (∑' k : ℤ, 1 / (z + (k : ℂ)) ^ 2) =
      (Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * z) ^ 2 := by
  let p : ℂ := Real.pi
  have hsin : Complex.sin (p * z) ≠ 0 :=
    sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement ⟨z, hz⟩)
  have hlinear : HasDerivAt (fun w : ℂ => p * w) p z := hasDerivAt_const_mul p
  have hcosDeriv := (Complex.hasDerivAt_cos (p * z)).comp z hlinear
  have hsinDeriv := (Complex.hasDerivAt_sin (p * z)).comp z hlinear
  have hderiv : HasDerivAt (fun w : ℂ => p * Complex.cot (p * w))
      (-(p ^ 2 / Complex.sin (p * z) ^ 2)) z := by
    convert (hcosDeriv.div hsinDeriv hsin).const_mul p using 1
    · rfl
    · calc
        -(p ^ 2 / Complex.sin (p * z) ^ 2) =
            p * ((-p * (Complex.sin (p * z) ^ 2 + Complex.cos (p * z) ^ 2)) /
              Complex.sin (p * z) ^ 2) := by
          rw [Complex.sin_sq_add_cos_sq]
          ring
        _ = _ := by
          simp only [Function.comp_apply]
          ring
  have hseries := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) (by decide) hz
  rw [iteratedDerivWithin_one,
    hderiv.hasDerivWithinAt.derivWithin (UpperHalfPlane.isOpen_upperHalfPlaneSet.uniqueDiffWithinAt hz)]
    at hseries
  norm_num at hseries
  simpa only [one_div] using hseries.symm

-- Approach the real point vertically and dominate each term by its value on the real axis.
private theorem real_reciprocal_square_sum {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    (∑' k : ℤ, 1 / (x + (k : ℝ)) ^ 2) = Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 := by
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
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx₀)
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx₁ Real.pi_pos)).ne'
  have hsumLimit : Tendsto (fun t : ℝ => ∑' k : ℤ, 1 / (z t + (k : ℂ)) ^ 2)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∑' k : ℤ, 1 / ((x : ℂ) + (k : ℂ)) ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_complex_reciprocal_squares (x : ℂ)).norm
      (fun k => ?_) (Eventually.of_forall fun t k => ?_)
    · have hc : ContinuousAt (fun w : ℂ => 1 / (w + (k : ℂ)) ^ 2) (x : ℂ) := by
        fun_prop (disch := exact pow_ne_zero 2 (hnonzero k))
      exact hc.tendsto.comp hz
    · simp only [norm_div, norm_one, norm_pow]
      apply one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr (hnonzero k)) 2)
      gcongr
      simpa [z, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.norm_real] using
        Complex.abs_re_le_norm (z t + (k : ℂ))
  have hsinLimit : Tendsto (fun t : ℝ => (Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * z t) ^ 2)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * (x : ℂ)) ^ 2)) := by
    have hc : ContinuousAt (fun w : ℂ => (Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * w) ^ 2)
        (x : ℂ) := by
      fun_prop (disch := exact pow_ne_zero 2 hsin)
    exact hc.tendsto.comp hz
  have hcomplex := tendsto_nhds_unique_of_eventuallyEq hsumLimit hsinLimit (by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact complex_reciprocal_square_sum (by simpa [z, UpperHalfPlane.upperHalfPlaneSet] using ht))
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_sin, Complex.ofReal_mul] using hcomplex

theorem Conjectures.Erdos.CycleSpectralLBridgeS1 : (∀ q : ℕ, 2 ≤ q → ∀ χ : ℤ → ℝ, χ 0 = 0 → (∀ n : ℤ, χ (n + (q : ℤ)) = χ n) → (∀ n : ℤ, χ (-n) = χ n) → Finset.sum (Finset.Ico 1 q) (fun j => χ (j : ℤ) / (4 * (Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) ^ 2)) = ((q : ℝ) ^ 2 / (2 * Real.pi ^ 2)) * (∑' n : ℕ, χ ((n : ℤ) + 1) / (((n : ℝ) + 1) ^ 2))) := by
  intro q hq χ hzero hperiod heven
  have hqNat : 0 < q := by omega
  have hqReal : 0 < (q : ℝ) := by exact_mod_cast hqNat
  have : NeZero q := ⟨hqNat.ne'⟩
  have hper : Periodic χ (q : ℤ) := hperiod
  let f (n : ℤ) : ℝ := χ n / (n : ℝ) ^ 2
  let residueTerm (j : ℕ) (k : ℤ) : ℝ := f (k * (q : ℤ) + (j : ℤ))
  have hterm (j : ℕ) (k : ℤ) :
      residueTerm j k = (χ (j : ℤ) / (q : ℝ) ^ 2) * (1 / ((j : ℝ) / (q : ℝ) + (k : ℝ)) ^ 2) := by
    have hshift : χ (k * (q : ℤ) + (j : ℤ)) = χ (j : ℤ) := by
      simpa only [Int.cast_id, add_comm] using hper.int_mul k (j : ℤ)
    have hscale : (q : ℝ) * ((j : ℝ) / (q : ℝ) + (k : ℝ)) = (k : ℝ) * (q : ℝ) + (j : ℝ) := by
      rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hqReal.ne']
      ring
    simp only [residueTerm, f, hshift, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [div_mul_div_comm, mul_one, ← mul_pow, hscale]
  have hsummable (j : ℕ) : Summable (residueTerm j) := by
    exact ((summable_real_reciprocal_squares ((j : ℝ) / (q : ℝ))).mul_left
      (χ (j : ℤ) / (q : ℝ) ^ 2)).congr fun k => (hterm j k).symm
  -- Use integer division to group the absolutely convergent series by residue class.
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
  -- Evenness pairs each positive index with its negative counterpart.
  have hfEven : f.Even := by
    intro n
    simp only [f, heven, Int.cast_neg, neg_sq]
  have htwo : (∑' n : ℤ, f n) =
      2 * (∑' n : ℕ, χ ((n : ℤ) + 1) / (((n : ℝ) + 1) ^ 2)) := by
    have hh := tsum_int_eq_zero_add_two_mul_tsum_pnat hfEven hf
    change (∑' n : ℤ, f n) = f 0 + 2 • ∑' n : ℕ+, f ((n : ℕ) : ℤ) at hh
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ))] at hh
    simpa only [f, hzero, zero_div, zero_add, two_nsmul, two_mul, Nat.cast_add, Nat.cast_one,
      Int.cast_natCast, Int.cast_add, Int.cast_one] using hh
  calc
    _ = ((q : ℝ) ^ 2 / (4 * Real.pi ^ 2)) * (∑ j ∈ Finset.Ico 1 q, ∑' k : ℤ, residueTerm j k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have hjq : (j : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
      simp_rw [hterm, tsum_mul_left,
        real_reciprocal_square_sum (div_pos hj₀ hqReal) ((div_lt_one hqReal).2 hjq), mul_div_assoc]
      field_simp [hqReal.ne', Real.pi_ne_zero]
    _ = _ := by rw [← hresidues, htwo]; ring
