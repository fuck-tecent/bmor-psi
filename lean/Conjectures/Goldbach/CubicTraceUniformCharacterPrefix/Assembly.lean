import Mathlib
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix.ExplicitContour
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix.HeckeChar
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix.GrowthBound
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis
import Conjectures.Goldbach.AlpogeDetectiveCubicTraceMajorEnergy.Nonvanishing
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.Assembly

/-!
# Final Assembly for `Conjectures.Goldbach.CubicTraceUniformCharacterPrefix`

Combines:
1. `explicit_contour_sharp_bound` applied to `FK_entire` (`HeckeChar` + `GrowthBound`), giving
   `‖∑_{n ≤ y} cK n * χ n - principalFlag χ * y‖ ≤ C_K * √y * (log (2 q y)) ^ 2`.
2. `Goldbach.uniform_smoothed_dirichlet_estimate` + `GoldbachSmoothing.norm_twisted_smoothing_error`
   from `GrhProgressionError` (with `Goldbach.GRH` deduced directly from `AlpogeExtendedRiemannHypothesis`),
   giving `‖∑_{n ≤ y} Λ n * χ n - principalFlag χ * y‖ ≤ C_Q * √y * (log (2 q y)) ^ 2`.
3. Cancellation of `principalFlag χ * y`, stripping higher prime powers (`k ≥ 2`) and `p = 229`,
   and noting `χ p = 0` for `p ∣ q`.
-/

namespace CubicTracePrefix

open NumberField Complex Filter Set
open AlpogeCubic229
open scoped BigOperators Classical NumberField Topology

noncomputable section

/-- **ERH for `FK_entire q χ`**: every zero of `FK_entire q χ` in `0 < s.re` lies on `s.re = 1/2`. -/
theorem FK_entire_erh (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) (h0 : FK_entire q χ s = 0) : s.re = 1 / 2 := by
  let : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  obtain ⟨Z, hZ_diff, hZ_eq, hZ_zero⟩ :=
    Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis (CyclotomicField q K229)
  let S_bad := (AlpogeCubic229.finite_primes_not_coprime (CyclotomicField q K229) q).toFinset
  let G : ℂ → ℂ := fun w => Z w * ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))
  have hG_diff : Differentiable ℂ G :=
    hZ_diff.mul (AlpogeCubic229.differentiable_finset_prod S_bad _ fun v _ => by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := AlpogeCubic229.two_le_absNorm_heightOne (CyclotomicField q K229) v; omega)
      exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl hne)))
  have hProd_diff : Differentiable ℂ (fun w => ∏ ψ : DirichletCharacter ℂ q, FK_entire q ψ w) :=
    AlpogeCubic229.differentiable_finset_prod Finset.univ _ fun ψ _ => differentiable_FK_entire q ψ
  have hEq_gt1 : ∀ w : ℂ, 1 < w.re → (∏ ψ : DirichletCharacter ℂ q, FK_entire q ψ w) = G w := by
    intro w hw
    have hprod_cyc : HasProd
        (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q K229)) =>
          (1 - (1 : DirichletCharacter ℂ q) (Ideal.absNorm v.asIdeal) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))⁻¹)
        (NumberField.dedekindZeta (CyclotomicField q K229) w *
          ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) := by
      have h1 := AlpogeCubic229.hasProd_dedekindZeta (CyclotomicField q K229) hw
      have hfin : HasProd
          (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q K229)) =>
            if v ∈ S_bad then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) else 1)
          (∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) := by
        have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _)
          (s := S_bad) (f := fun v => if v ∈ S_bad then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) else 1)
          (fun v hv => if_neg hv)
        simpa only [Finset.prod_ite_mem, Finset.inter_self] using h
      convert h1.mul hfin using 1
      funext v
      by_cases hv : v ∈ S_bad
      · rw [if_pos hv]
        have hnotcop : ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q := by simpa [S_bad] using hv
        have hnotunit : ¬ IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod q) := by
          rwa [ZMod.isUnit_iff_coprime]
        rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hnotunit, zero_mul, sub_zero, inv_one]
        have hne : (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w) ≠ 0 := by
          have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
            exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne (CyclotomicField q K229) v
          have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-w)‖ < 1 := by
            rw [← Complex.ofReal_natCast, AlpogeCubic229.norm_ofReal_cpow_of_pos (by linarith),
              Complex.neg_re]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
          intro heq
          have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-w)‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
          linarith
        exact (inv_mul_cancel₀ hne).symm
      · rw [if_neg hv, mul_one]
        have hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) q := by simpa [S_bad] using hv
        rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), one_mul]
    have hχ := CubicUncond.cyclotomic_euler_product K229 q (AlpogeCubic229.irreducible_cyclotomic_K229 q) w
      (fun ψ => LSeries (AlpogeCubic229.aK_chi q ψ) w) _
      (fun ψ => AlpogeCubic229.hasProd_LSeries_aK_chi ψ hw) hprod_cyc
    have hp : (∏ ψ : DirichletCharacter ℂ q, if ψ = 1 then w - 1 else 1) = w - 1 :=
      Fintype.prod_ite_eq' (1 : DirichletCharacter ℂ q) (fun _ => w - 1)
    dsimp only [G]
    rw [Finset.prod_congr rfl (fun ψ (_ : ψ ∈ Finset.univ) => FK_entire_eq_LSeries q ψ hw),
      Finset.prod_mul_distrib, hp, hχ, hZ_eq w hw, mul_assoc]
  have hEv : (fun w => ∏ ψ : DirichletCharacter ℂ q, FK_entire q ψ w) =ᶠ[𝓝 (2 : ℂ)] G := by
    have hmem : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), (1 : ℝ) < w.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hmem] with w hw using hEq_gt1 w hw
  have hAllEq : (fun w => ∏ ψ : DirichletCharacter ℂ q, FK_entire q ψ w) = G :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => hProd_diff.analyticAt w)
      (fun w _ => hG_diff.analyticAt w) hEv
  have hGs : G s = 0 := by
    rw [← congrFun hAllEq s]
    exact Finset.prod_eq_zero (Finset.mem_univ χ) h0
  have hBad_ne : (∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne (CyclotomicField q K229) v
    have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, AlpogeCubic229.norm_ofReal_cpow_of_pos (by linarith),
        Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    intro heq
    have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
    linarith
  have hZs : Z s = 0 := (mul_eq_zero.mp hGs).resolve_right hBad_ne
  exact hZ_zero s hs hZs

/-- Deduce Dirichlet `Goldbach.GRH` directly from `Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis`
applied to `CyclotomicField q ℚ`. -/
theorem dirichlet_grh_of_erh : Goldbach.GRH := by
  intro q _ χ s hs0 hs1 hL0
  let : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  obtain ⟨Z, hZ_diff, hZ_eq, hZ_zero⟩ :=
    Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis (CyclotomicField q ℚ)
  let S_bad := (AlpogeCubic229.finite_primes_not_coprime (CyclotomicField q ℚ) q).toFinset
  let G : ℂ → ℂ := fun w => Z w * ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))
  have hG_diff : Differentiable ℂ G :=
    hZ_diff.mul (AlpogeCubic229.differentiable_finset_prod S_bad _ fun v _ => by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := AlpogeCubic229.two_le_absNorm_heightOne (CyclotomicField q ℚ) v; omega)
      exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl hne)))
  have hProd_diff : Differentiable ℂ (fun w => ∏ ψ : DirichletCharacter ℂ q, Goldbach.regularizedL ψ w) :=
    AlpogeCubic229.differentiable_finset_prod Finset.univ _ fun ψ _ =>
      fun w => (Goldbach.analytic_regularizedL ψ w (Set.mem_univ w)).differentiableAt
  have hReg_eq : ∀ (ψ : DirichletCharacter ℂ q) (w : ℂ), 1 < w.re →
      Goldbach.regularizedL ψ w =
        (if ψ = 1 then w - 1 else 1) * LSeries (AlpogeCubic229.aRat_chi q ψ) w := by
    intro ψ w hw
    have hL_eq : LSeries (AlpogeCubic229.aRat_chi q ψ) w = ψ.LFunction w := by
      rw [DirichletCharacter.LFunction_eq_LSeries ψ hw]
      unfold LSeries
      refine tsum_congr fun n => ?_
      cases n with
      | zero => simp [LSeries.term]
      | succ k => simp [LSeries.term, AlpogeCubic229.aRat_chi]
    rw [hL_eq]
    unfold Goldbach.regularizedL
    split_ifs with hψ
    · subst hψ
      have hw1 : w ≠ 1 := by rintro rfl; simp at hw
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw1]
    · rw [one_mul]
  have hEq_gt1 : ∀ w : ℂ, 1 < w.re →
      (∏ ψ : DirichletCharacter ℂ q, Goldbach.regularizedL ψ w) = G w := by
    intro w hw
    have hprod_cyc : HasProd
        (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q ℚ)) =>
          (1 - (1 : DirichletCharacter ℂ q) (Ideal.absNorm v.asIdeal) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))⁻¹)
        (NumberField.dedekindZeta (CyclotomicField q ℚ) w *
          ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) := by
      have h1 := AlpogeCubic229.hasProd_dedekindZeta (CyclotomicField q ℚ) hw
      have hfin : HasProd
          (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q ℚ)) =>
            if v ∈ S_bad then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) else 1)
          (∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) := by
        have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _)
          (s := S_bad) (f := fun v => if v ∈ S_bad then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) else 1)
          (fun v hv => if_neg hv)
        simpa only [Finset.prod_ite_mem, Finset.inter_self] using h
      convert h1.mul hfin using 1
      funext v
      by_cases hv : v ∈ S_bad
      · rw [if_pos hv]
        have hnotcop : ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q := by simpa [S_bad] using hv
        have hnotunit : ¬ IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod q) := by
          rwa [ZMod.isUnit_iff_coprime]
        rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hnotunit, zero_mul, sub_zero, inv_one]
        have hne : (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w) ≠ 0 := by
          have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
            exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne (CyclotomicField q ℚ) v
          have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-w)‖ < 1 := by
            rw [← Complex.ofReal_natCast, AlpogeCubic229.norm_ofReal_cpow_of_pos (by linarith),
              Complex.neg_re]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
          intro heq
          have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-w)‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
          linarith
        exact (inv_mul_cancel₀ hne).symm
      · rw [if_neg hv, mul_one]
        have hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) q := by simpa [S_bad] using hv
        rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), one_mul]
    have hχ := CubicUncond.cyclotomic_euler_product ℚ q (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q)) w
      (fun ψ => LSeries (AlpogeCubic229.aRat_chi q ψ) w) _
      (fun ψ => AlpogeCubic229.hasProd_LSeries_aRat_chi ψ hw) hprod_cyc
    have hp : (∏ ψ : DirichletCharacter ℂ q, if ψ = 1 then w - 1 else 1) = w - 1 :=
      Fintype.prod_ite_eq' (1 : DirichletCharacter ℂ q) (fun _ => w - 1)
    dsimp only [G]
    rw [Finset.prod_congr rfl (fun ψ (_ : ψ ∈ Finset.univ) => hReg_eq ψ w hw),
      Finset.prod_mul_distrib, hp, hχ, hZ_eq w hw, mul_assoc]
  have hEv : (fun w => ∏ ψ : DirichletCharacter ℂ q, Goldbach.regularizedL ψ w) =ᶠ[𝓝 (2 : ℂ)] G := by
    have hmem : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), (1 : ℝ) < w.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hmem] with w hw using hEq_gt1 w hw
  have hAllEq : (fun w => ∏ ψ : DirichletCharacter ℂ q, Goldbach.regularizedL ψ w) = G :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => hProd_diff.analyticAt w)
      (fun w _ => hG_diff.analyticAt w) hEv
  have hReg_s0 : Goldbach.regularizedL χ s = 0 := by
    unfold Goldbach.regularizedL
    split_ifs with hχ
    · subst hχ
      have hs_ne1 : s ≠ 1 := by rintro rfl; simp at hs1
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1]
      change (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s = 0
      rw [hL0, mul_zero]
    · exact hL0
  have hGs : G s = 0 := by
    rw [← congrFun hAllEq s]
    exact Finset.prod_eq_zero (Finset.mem_univ χ) hReg_s0
  have hBad_ne : (∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne (CyclotomicField q ℚ) v
    have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, AlpogeCubic229.norm_ofReal_cpow_of_pos (by linarith),
        Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    intro heq
    have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
    linarith
  have hZs : Z s = 0 := (mul_eq_zero.mp hGs).resolve_right hBad_ne
  exact hZ_zero s hs0 hZs

/-- Sharp bound for `∑_{n ∈ Icc 1 y} cK n * χ n - principalFlag χ * y`. -/
theorem cubic_cK_twist_sharp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℕ), 2 ≤ y →
      ‖(∑ n ∈ Finset.Icc 1 y, (AlpogeCubic229.cK n : ℂ) * χ (n : ZMod q)) -
        Goldbach.principalFlag χ * (y : ℂ)‖ ≤
        C * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 := by
  obtain ⟨A, hA, hGrowth⟩ := FK_entire_growth
  obtain ⟨b, hb, hAnchor⟩ := FK_entire_anchor
  exact explicit_contour_sharp_bound (c := AlpogeCubic229.cK) (M := 3) (A := A) (b := b)
    (d1 := 8) (d2 := 7) (by norm_num) hA hb
    AlpogeCubic229.cK_nonneg AlpogeCubic229.cK_le_three_vonMangoldt
    FK_entire
    (fun q _ χ => (differentiable_FK_entire q χ).differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ _))
    hGrowth hAnchor
    (fun q _ χ z hz h0 => FK_entire_erh q χ hz h0)
    (fun q _ χ s hs => FK_entire_logDeriv q χ hs)

/-- Sharp bound for `∑_{n ∈ Icc 1 y} Λ n * χ n - principalFlag χ * y` from `GrhProgressionError`. -/
theorem rat_vonMangoldt_twist_sharp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℕ), 2 ≤ y →
      ‖(∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        Goldbach.principalFlag χ * (y : ℂ)‖ ≤
        C * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hSmooth⟩ := Goldbach.uniform_smoothed_dirichlet_estimate dirichlet_grh_of_erh
  refine ⟨D + 2, by linarith, fun q _ χ y hy => ?_⟩
  let h := Real.sqrt (y : ℝ)
  let L := Real.log (2 * (q : ℝ) * (y : ℝ))
  have hyR : 2 ≤ (y : ℝ) := by exact_mod_cast hy
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (y : ℝ) ≤ 2 * (q : ℝ) * (y : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) ((by linarith : (4 : ℝ) ≤ 2 * (y : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hSumEq : (∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ Finset.range (y + 1), GoldbachSmoothing.twistedCoefficient χ n := by
    rw [show Finset.range (y + 1) = insert 0 (Finset.Icc 1 y) by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), GoldbachSmoothing.twistedCoefficient_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [GoldbachSmoothing.twistedCoefficient, mul_comm]
  rw [hSumEq]
  let A_sm : ℂ := ∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff (y : ℝ) h n
  let M_sm : ℂ := Goldbach.principalFlag χ * GoldbachSmoothing.kernel (y : ℝ) h 1
  have h1 : ‖(∑ n ∈ Finset.range (y + 1), GoldbachSmoothing.twistedCoefficient χ n) - A_sm‖ ≤
      h * L ^ 2 := by
    rw [norm_sub_rev]
    calc
      _ ≤ h * Real.log (2 * (y : ℝ)) := GoldbachSmoothing.norm_twisted_smoothing_error χ y hy
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have h2 : ‖A_sm - M_sm‖ ≤ D * h * L ^ 2 := hSmooth q χ y hy
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : GoldbachSmoothing.kernel (y : ℝ) h 1 - (y : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [GoldbachSmoothing.kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have h3 : ‖M_sm - Goldbach.principalFlag χ * (y : ℂ)‖ ≤ h * L ^ 2 := by
    dsimp [M_sm]
    rw [← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hh.le (by norm_num))]
    calc
      ‖Goldbach.principalFlag χ‖ * (h / 2) ≤ 1 * (h / 2) :=
        mul_le_mul_of_nonneg_right hFlag (by positivity)
      _ ≤ h * 1 := by linarith
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  calc
    ‖(∑ n ∈ Finset.range (y + 1), GoldbachSmoothing.twistedCoefficient χ n) -
        Goldbach.principalFlag χ * (y : ℂ)‖
        ≤ ‖(∑ n ∈ Finset.range (y + 1), GoldbachSmoothing.twistedCoefficient χ n) - A_sm‖ +
          (‖A_sm - M_sm‖ + ‖M_sm - Goldbach.principalFlag χ * (y : ℂ)‖) := by
            calc
              _ ≤ ‖(∑ n ∈ Finset.range (y + 1), GoldbachSmoothing.twistedCoefficient χ n) - A_sm‖ +
                  ‖A_sm - Goldbach.principalFlag χ * (y : ℂ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ _ := add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = (D + 2) * h * L ^ 2 := by ring

/-- **Main Assembled Theorem**: proves the exact frozen statement of
`Conjectures.Goldbach.CubicTraceUniformCharacterPrefix` (in fact uniformly for all `q ≥ 1`
and all `2 ≤ y ≤ X`, with `X₀ = 2`). -/
theorem main_cubic_trace_uniform_character_prefix :
    let t := fun p : ℕ =>
      (((Finset.range p).filter fun x => (x ^ 3 + 1) % p = (4 * x) % p).card : ℂ) - 1
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, [NeZero q] → (q : ℝ) ≤ (Real.log X) ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ y : ℕ, 2 ≤ y → y ≤ X →
      ‖∑ p ∈ (Finset.Icc 2 y).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 229 * q),
        t p * χ p * (Real.log p : ℂ)‖ ≤ C * Real.sqrt X * Real.log (229 * (q : ℝ) * X) ^ 2 := by
  intro t
  obtain ⟨C_K, hC_K, hK⟩ := cubic_cK_twist_sharp_bound
  obtain ⟨C_Q, hC_Q, hQ⟩ := rat_vonMangoldt_twist_sharp_bound
  intro A _
  refine ⟨C_K + C_Q + 20, by positivity, 2, fun X _ q _ _ χ y hy2 hyX => ?_⟩
  let S_pr := (Finset.Icc 2 y).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 229 * q)
  let S_pr229 := (Finset.Icc 2 y).filter (fun p => p.Prime ∧ p ≠ 229)
  -- Step 1: On primes p ∣ q, χ p = 0, so summing over S_pr equals summing over S_pr229!
  have hS_eq : (∑ p ∈ S_pr, t p * χ p * (Real.log p : ℂ)) =
      ∑ p ∈ S_pr229, AlpogeCubic229.dCoeff q χ p := by
    have hsub : S_pr ⊆ S_pr229 := by
      intro p hp
      obtain ⟨hIcc, hpr, hndvd⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hIcc, hpr, ?_⟩
      rintro rfl
      exact hndvd (dvd_mul_right 229 q)
    have hzero : ∀ p ∈ S_pr229, p ∉ S_pr → t p * χ p * (Real.log p : ℂ) = 0 := by
      intro p hp hnot
      obtain ⟨hIcc, hpr, hne229⟩ := Finset.mem_filter.mp hp
      have hdvd229q : p ∣ 229 * q := by
        by_contra hndvd
        exact hnot (Finset.mem_filter.mpr ⟨hIcc, hpr, hndvd⟩)
      have hdvdq : p ∣ q := by
        rcases hpr.dvd_mul.mp hdvd229q with h229 | hq
        · have h229p : Nat.Prime 229 := by norm_num
          exact absurd ((Nat.prime_dvd_prime_iff_eq hpr h229p).mp h229) hne229
        · exact hq
      have hnotcop : ¬ Nat.Coprime p q := fun hcop => by
        have := Nat.dvd_gcd (dvd_refl p) hdvdq
        rw [hcop.gcd_eq_one] at this
        exact hpr.not_dvd_one this
      have hnotunit : ¬ IsUnit (p : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit χ hnotunit, mul_zero, zero_mul]
    rw [Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
    dsimp only [t, AlpogeCubic229.dCoeff]
    rw [AlpogeCubic229.cK_prime hpr, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    unfold AlpogeCubic229.rootCount229
    push_cast
    ring
  rw [hS_eq]
  -- Step 2: Combine ∑_{n ∈ Icc 1 y} dCoeff q χ n = (∑ cK * χ - δ * y) - (∑ Λ * χ - δ * y)
  have hd_sum : (∑ n ∈ Finset.Icc 1 y, AlpogeCubic229.dCoeff q χ n) =
      ((∑ n ∈ Finset.Icc 1 y, (AlpogeCubic229.cK n : ℂ) * χ (n : ZMod q)) - Goldbach.principalFlag χ * (y : ℂ)) -
      ((∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) - Goldbach.principalFlag χ * (y : ℂ)) := by
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [AlpogeCubic229.dCoeff, sub_mul]
  have hd_bd : ‖∑ n ∈ Finset.Icc 1 y, AlpogeCubic229.dCoeff q χ n‖ ≤
      (C_K + C_Q) * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 := by
    rw [hd_sum]
    calc
      _ ≤ ‖(∑ n ∈ Finset.Icc 1 y, (AlpogeCubic229.cK n : ℂ) * χ (n : ZMod q)) - Goldbach.principalFlag χ * (y : ℂ)‖ +
          ‖(∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) - Goldbach.principalFlag χ * (y : ℂ)‖ :=
        norm_sub_le _ _
      _ ≤ C_K * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 +
          C_Q * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 :=
        (add_le_add (hK q χ y hy2) (hQ q χ y hy2))
      _ = _ := by ring
  -- Step 3: Strip n = 229 and higher prime powers p^k (k ≥ 2) in Icc 1 y
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hy_ge2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hlog_ge1 : 1 ≤ Real.log (2 * (q : ℝ) * (y : ℝ)) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (y : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (q : ℝ) * (y : ℝ)) := Real.log_le_log (Real.exp_pos 1) h4
  have hlog_y_le : Real.log (y : ℝ) ≤ Real.log (2 * (q : ℝ) * (y : ℝ)) :=
    Real.log_le_log hy_pos (by nlinarith)
  have hS229_sub : S_pr229 ⊆ Finset.Icc 1 y := fun p hp =>
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  have hrem_bd : ‖∑ n ∈ (Finset.Icc 1 y) \ S_pr229, AlpogeCubic229.dCoeff q χ n‖ ≤
      20 * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 := by
    let S_hp := (Finset.Icc 1 y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hsupp : ∀ n ∈ (Finset.Icc 1 y) \ S_pr229,
        AlpogeCubic229.dCoeff q χ n ≠ 0 → n ∈ insert 229 S_hp := by
      intro n hn hne0
      obtain ⟨hn_Icc, hn_not_pr⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn_Icc
      by_cases h229 : n = 229
      · exact Finset.mem_insert.mpr (Or.inl h229)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hn_Icc, ?_, ?_⟩)
        · by_contra hnot_pp
          apply hne0
          have hv0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp
          have hc0 : AlpogeCubic229.cK n = 0 := by
            linarith [AlpogeCubic229.cK_le_three_vonMangoldt n, AlpogeCubic229.cK_nonneg n]
          simp [AlpogeCubic229.dCoeff, hv0, hc0]
        · intro hp
          exact hn_not_pr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hny⟩, hp, h229⟩)
    have hsum_eq : (∑ n ∈ (Finset.Icc 1 y) \ S_pr229, AlpogeCubic229.dCoeff q χ n) =
        ∑ n ∈ ((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp, AlpogeCubic229.dCoeff q χ n := by
      refine (Finset.sum_subset Finset.inter_subset_left fun n hn hnot => ?_).symm
      by_contra hne0
      exact hnot (Finset.mem_inter.mpr ⟨hn, hsupp n hn hne0⟩)
    rw [hsum_eq]
    have hterm_bd : ∀ n ∈ ((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp,
        ‖AlpogeCubic229.dCoeff q χ n‖ ≤ 4 * Real.log (2 * (q : ℝ) * (y : ℝ)) := by
      intro n hn
      obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).1
      unfold AlpogeCubic229.dCoeff
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |AlpogeCubic229.cK n - ArithmeticFunction.vonMangoldt n| ≤
          4 * ArithmeticFunction.vonMangoldt n := by
        rw [abs_le]
        constructor <;> linarith [AlpogeCubic229.cK_nonneg n, AlpogeCubic229.cK_le_three_vonMangoldt n,
          ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      have hlogn : Real.log (n : ℝ) ≤ Real.log (y : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hny)
      calc
        _ ≤ (4 * ArithmeticFunction.vonMangoldt n) * 1 :=
          mul_le_mul h1 (χ.norm_le_one _) (norm_nonneg _) (by positivity)
        _ ≤ 4 * Real.log (2 * (q : ℝ) * (y : ℝ)) := by
          linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
    have hcard_le : (((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp).card ≤
        1 + Nat.sqrt y * (Nat.log 2 y + 1) := by
      calc
        _ ≤ (insert 229 S_hp).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ S_hp.card + 1 := Finset.card_insert_le _ _
        _ ≤ 1 + Nat.sqrt y * (Nat.log 2 y + 1) := by
          linarith [AlpogeCubic229.card_higher_prime_powers_le y hy2]
    have hsqrt_le : (Nat.sqrt y : ℝ) ≤ Real.sqrt (y : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hy_pos.le, sq]
      exact_mod_cast Nat.sqrt_le y
    have hlog2_le : ((Nat.log 2 y : ℕ) : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) * (y : ℝ)) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 y) ≤ (y : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : y ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 y)]
    have hsqrt_ge1 : 1 ≤ Real.sqrt (y : ℝ) := by
      rw [Real.one_le_sqrt]; linarith
    have hcard_real : ((((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp).card : ℝ) ≤
        5 * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) := by
      have h1 : ((((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp).card : ℝ) ≤
          1 + (Nat.sqrt y : ℝ) * (((Nat.log 2 y : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
      have hprod : (Nat.sqrt y : ℝ) * (((Nat.log 2 y : ℕ) : ℝ) + 1) ≤
          Real.sqrt (y : ℝ) * (3 * Real.log (2 * (q : ℝ) * (y : ℝ))) :=
        mul_le_mul hsqrt_le (by linarith) (by positivity) (by positivity)
      nlinarith
    calc
      ‖∑ n ∈ ((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp, AlpogeCubic229.dCoeff q χ n‖
          ≤ ∑ n ∈ ((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp, ‖AlpogeCubic229.dCoeff q χ n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ ((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp, (4 * Real.log (2 * (q : ℝ) * (y : ℝ))) :=
        Finset.sum_le_sum hterm_bd
      _ = ((((Finset.Icc 1 y) \ S_pr229) ∩ insert 229 S_hp).card : ℝ) * (4 * Real.log (2 * (q : ℝ) * (y : ℝ))) := by
        simp
      _ ≤ (5 * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ))) * (4 * Real.log (2 * (q : ℝ) * (y : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = 20 * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 := by ring
  -- Step 4: Combine and use monotonicity y ≤ X and 2 ≤ 229!
  have hsplit : (∑ p ∈ S_pr229, AlpogeCubic229.dCoeff q χ p) =
      (∑ n ∈ Finset.Icc 1 y, AlpogeCubic229.dCoeff q χ n) -
      (∑ n ∈ (Finset.Icc 1 y) \ S_pr229, AlpogeCubic229.dCoeff q χ n) := by
    have h := Finset.sum_sdiff hS229_sub (f := AlpogeCubic229.dCoeff q χ)
    exact eq_sub_of_add_eq' h
  have hsqrt_mono : Real.sqrt (y : ℝ) ≤ Real.sqrt (X : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hyX)
  have hlog_mono : Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 ≤ Real.log (229 * (q : ℝ) * (X : ℝ)) ^ 2 := by
    have hle : Real.log (2 * (q : ℝ) * (y : ℝ)) ≤ Real.log (229 * (q : ℝ) * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by
        have hyXR : (y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hyX
        nlinarith [hy_pos, hq1])
    exact pow_le_pow_left₀ (by linarith) hle 2
  rw [hsplit]
  calc
    ‖(∑ n ∈ Finset.Icc 1 y, AlpogeCubic229.dCoeff q χ n) -
        ∑ n ∈ (Finset.Icc 1 y) \ S_pr229, AlpogeCubic229.dCoeff q χ n‖
        ≤ ‖∑ n ∈ Finset.Icc 1 y, AlpogeCubic229.dCoeff q χ n‖ +
          ‖∑ n ∈ (Finset.Icc 1 y) \ S_pr229, AlpogeCubic229.dCoeff q χ n‖ := norm_sub_le _ _
    _ ≤ (C_K + C_Q) * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 +
        20 * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 :=
      (add_le_add hd_bd hrem_bd)
    _ = (C_K + C_Q + 20) * (Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2) := by ring
    _ ≤ (C_K + C_Q + 20) * (Real.sqrt (X : ℝ) * Real.log (229 * (q : ℝ) * (X : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hsqrt_mono hlog_mono (by positivity) (Real.sqrt_nonneg _)) (by positivity)
    _ = (C_K + C_Q + 20) * Real.sqrt (X : ℝ) * Real.log (229 * (q : ℝ) * (X : ℝ)) ^ 2 := by ring

end

end CubicTracePrefix
