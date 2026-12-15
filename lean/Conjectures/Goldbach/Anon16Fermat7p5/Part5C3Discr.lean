import Conjectures.Goldbach.Anon16Fermat7p5.Part4Descent
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Count

/- Blichfeldt packing argument from kkkkkkyle, Anon16Fermat5p17.EGeometry
(85e9027b8), adapted to degree fifteen. The small-generator criterion
comes from A043 there, after bangbangcow, Anon16Fermat5p11.Part012. -/
namespace Fermat75.C3.Packing
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]

theorem principal_of_small_element {I : Ideal (𝓞 K)} (a : 𝓞 K) (ha : a ∈ I)
    (hpos : 0 < (Algebra.norm ℤ a).natAbs)
    (hsmall : (Algebra.norm ℤ a).natAbs ≤ I.absNorm) : Submodule.IsPrincipal I := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have heq : (Algebra.norm ℤ a).natAbs = I.absNorm * J.absNorm := by
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul]
  have hi : 0 < I.absNorm := lt_of_lt_of_le hpos hsmall
  have hj : 0 < J.absNorm := Nat.pos_of_ne_zero (by
    intro h
    rw [heq, h, mul_zero] at hpos
    exact (lt_irrefl _ hpos))
  have hup : J.absNorm ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hi
    rw [← heq,mul_one]
    exact hsmall
  have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [htop, ← Ideal.one_eq_top, mul_one] at hJ
  exact ⟨a,hJ.symm⟩

end Fermat75.C3.Packing
section
noncomputable section
namespace Fermat75.C3.Packing
open MeasureTheory MeasureTheory.Measure Real Module
open scoped Classical

theorem radialPoly {r : ℝ} (hr : 0 < r) :
    (∫ y in Set.Ioi (0 : ℝ), y^14 * max 0 (r^2 - y^2)) =
      2 * r^17 / (15*17) := by
  calc
    _ = ∫ y in Set.Iic r, y^14 * max 0 (r^2 - y^2) ∂volume.restrict (Set.Ioi 0) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have h := not_le.mp (show ¬ y ≤ r from hy)
      rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h.le _)), mul_zero]
    _ = ∫ y in (0 : ℝ)..r, r^2 * y^14 - y^16 := by
      rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
        intervalIntegral.integral_of_le hr.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      rw [max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ hy.1.le hy.2 _))]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      norm_num
      ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

theorem radialBall (ν : Measure F) [ν.IsAddHaarMeasure] (hd : finrank ℝ F = 15)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, max 0 (r^2 - ‖x‖^2) ∂ν) =
      (∫ x, exp (-‖x‖^2) ∂ν) / Gamma (17/2) * (2*r^17/17) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hd]; decide)
  have hb := measure_unitBall_eq_integral_div_gamma ν (p := 2) zero_lt_two
  rw [hd, show ((15:ℕ):ℝ)/2+1=17/2 by norm_num] at hb
  simp_rw [Real.rpow_two] at hb
  rw [integral_fun_norm_addHaar ν (fun t => max 0 (r^2 - t^2)), hd, measureReal_def,
    hb, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ => exp_nonneg _)
      (Gamma_pos_of_pos (by norm_num)).le), nsmul_eq_mul, smul_eq_mul]
  simp only [show 15-1=14 by rfl,smul_eq_mul,radialPoly hr]
  norm_num
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E]

theorem changeBall (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] F)
    (hd : finrank ℝ E = 15) {r : ℝ} (hr : 0 < r) :
    (∫ x, max 0 (r^2 - ‖e x‖^2) ∂μ) =
      (∫ x, exp (-‖e x‖^2) ∂μ) / Gamma (17/2) * (2*r^17/17) := by
  let ψ := e.toHomeomorph.toMeasurableEquiv
  have hm : (μ.map ψ).IsAddHaarMeasure := by
    exact Measure.isAddHaarMeasure_map μ e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective e.toHomeomorph.map_cocompact.le
  have hd' : finrank ℝ F = 15 := e.toLinearEquiv.finrank_eq.symm.trans hd
  have hh := radialBall (μ.map ψ) hd' hr
  rw [integral_map_equiv,integral_map_equiv] at hh
  exact hh
end Fermat75.C3.Packing
end
end

section
noncomputable section
namespace Fermat75.C3.Packing
open MeasureTheory MeasureTheory.Measure Module Finset
open scoped RealInnerProductSpace Classical

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}

theorem pairSum (f : ι → F) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, ‖f i - f j‖ ^ 2 ≤
      2 * (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  nlinarith only [sq_nonneg ‖∑ i ∈ s, f i‖]

theorem weightedPacking (f : ι → F) (s : Finset ι) (r : ℝ)
    (h : ∀ i j, i ≠ j → 2*r^2 ≤ ‖f i - f j‖ ^ 2) :
    ∑ i ∈ s, max 0 (r^2 - ‖f i‖^2) ≤ r^2 := by
  let t := s.filter fun i => 0 < r^2 - ‖f i‖^2
  have hs : ∑ i ∈ s, max 0 (r^2 - ‖f i‖^2) = ∑ i ∈ t, (r^2 - ‖f i‖^2) := by
    unfold t
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp_all only [max_eq_right, le_of_lt, not_lt, max_eq_left]
  rw [hs, sum_sub_distrib, sum_const, nsmul_eq_mul]
  by_cases ht : t = ∅
  · simp [ht,sq_nonneg]
  have hp : 0 < (t.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr ht))
  have hlow : ∑ _i ∈ t, ((t.card:ℝ)*(2*r^2) - 2*r^2) ≤
      ∑ i ∈ t, ∑ j ∈ t, ‖f i-f j‖^2 := by
    apply sum_le_sum
    intro i hi
    calc
      _ = ∑ j ∈ t, (2*r^2 - if i = j then 2*r^2 else 0) := by
        simp [sum_sub_distrib,hi]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        split
        · rw [sub_self]; exact sq_nonneg _
        · rw [sub_zero]; exact h _ _ (by assumption)
  rw [sum_const, nsmul_eq_mul] at hlow
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hlow.trans (pairSum f t)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {L : AddSubgroup E} [Countable L] {s : Set E}

theorem packingIntegral (hfund : IsAddFundamentalDomain L s μ) (hs : μ s ≠ ⊤)
    (e : E ≃L[ℝ] F) (r : ℝ) (h : ∀ x : L, x ≠ 0 → 2*r^2 ≤ ‖e x‖^2) :
    (∫ x, max 0 (r^2 - ‖e x‖^2) ∂μ) ≤ r^2 * μ.real s := by
  let f (x : E) := max 0 (r^2 - ‖e x‖^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hu : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (r^2) * μ s := by
    rw [hfund.lintegral_eq_tsum'', ← setLIntegral_const]
    rw [← lintegral_tsum]
    · apply lintegral_mono
      intro x
      dsimp only
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun t => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ f (i +ᵥ x) from le_max_left ..)]
      apply ENNReal.ofReal_le_ofReal
      apply weightedPacking (fun i : L => e ((i:E) + x))
      intro i j hij
      rw [← map_sub, add_sub_add_right_eq_sub]
      exact h (i-j) (sub_ne_zero.mpr hij)
    · exact fun i => (hf.measurable.comp (measurable_const_vadd i)).ennreal_ofReal.aemeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => show 0 ≤ f x from le_max_left _ _)
    hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r), measureReal_def]
    using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) hu

end Fermat75.C3.Packing
end
end

section
noncomputable section
namespace Fermat75.C3.Packing
open NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding hiding norm_smul
open MeasureTheory MeasureTheory.Measure Real Module
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

abbrev weightedSpace := WithLp 2 (EuclideanSpace ℝ {w : InfinitePlace K // IsReal w} ×
    EuclideanSpace ℂ {w : InfinitePlace K // IsComplex w})

def weightedMap : mixedSpace K ≃L[ℝ] weightedSpace K :=
  let e₁ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : {w : InfinitePlace K // IsReal w} => ℝ)).symm
  let e₂ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : {w : InfinitePlace K // IsComplex w} => ℂ)).symm
  let t := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℂ {w : InfinitePlace K // IsComplex w})
    (√2) (by positivity)).toContinuousLinearEquiv
  (e₁.prodCongr (e₂.trans t)).trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

theorem weighted_sq (x : mixedSpace K) :
    ‖weightedMap K x‖ ^ 2 = ∑ w, ‖x.1 w‖^2 + 2 * ∑ w, ‖x.2 w‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖WithLp.toLp 2 x.1‖^2 + ‖√2 • WithLp.toLp 2 x.2‖^2 = _
  rw [norm_smul,mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

theorem weighted_gaussian :
    (∫ x : mixedSpace K, exp (-‖weightedMap K x‖^2)) =
      (√π) ^ nrRealPlaces K * (π/2) ^ nrComplexPlaces K := by
  calc
    _ = (∫ x : {w : InfinitePlace K // IsReal w} → ℝ, ∏ w, exp (-‖x w‖^2)) *
            (∫ x : {w : InfinitePlace K // IsComplex w} → ℂ, ∏ w, exp (-2 * ‖x w‖^2)) := by
      simp_rw [weighted_sq, neg_add, ← neg_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib, exp_add, exp_sum, ← integral_prod_mul, volume_eq_prod]
    _ = (∫ x : ℝ, exp (-1 * x^2)) ^ nrRealPlaces K *
            (∫ x : ℂ, Real.exp (-2 * ‖x‖^(2:ℝ))) ^ nrComplexPlaces K := by
      rw [integral_fintype_prod_volume_eq_pow (fun x => exp (-‖x‖^2)),
        integral_fintype_prod_volume_eq_pow (fun x => exp (-2 * ‖x‖^2))]
      simp_rw [Real.norm_eq_abs, sq_abs, neg_one_mul, Real.rpow_two]
    _ = _ := by
      rw [integral_gaussian,div_one,Complex.integral_exp_neg_mul_rpow (by norm_num) zero_lt_two,
        show (-2 : ℝ)/2 = -1 by norm_num, Real.rpow_neg_one,
        show (2:ℝ)/2+1=2 by norm_num,Gamma_two,mul_one,← div_eq_mul_inv]

theorem weighted_product (x : K) :
    ‖weightedMap K (mixedEmbedding K x)‖^2 =
      ∑ w : InfinitePlace K, (mult w:ℝ) * (w x)^2 := by
  rw [weighted_sq]
  simp_rw [← normAtPlace_apply, sum_eq_sum_add_sum, mult_isReal, mult_isComplex,
    Nat.cast_one, one_mul, Nat.cast_ofNat, normAtPlace_apply_of_isReal (Subtype.prop _),
    normAtPlace_apply_of_isComplex (Subtype.prop _), Finset.mul_sum]

end Fermat75.C3.Packing
end
end

section
noncomputable section
namespace Fermat75.C3.Packing
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory MeasureTheory.Measure Real Module
open scoped Classical nonZeroDivisors

theorem gammaVal : Gamma (17/2) = (2027025/256) * √π := by
  rw [show (17:ℝ)/2=15/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (15:ℝ)/2=13/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (13:ℝ)/2=11/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (11:ℝ)/2=9/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (9:ℝ)/2=7/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (7:ℝ)/2=5/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (5:ℝ)/2=3/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [show (3:ℝ)/2=1/2+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [Gamma_one_half_eq]
  ring

variable {K : Type*} [Field K] [NumberField K]

theorem mass (hd : Module.finrank ℚ K = 15) {r : ℝ} (hr : 0 < r) :
    (∫ x : mixedSpace K, max 0 (r^2 - ‖weightedMap K x‖^2)) =
      (2:ℝ)⁻¹ ^ nrComplexPlaces K * (π^7 / (2027025/256)) * (2*r^17/17) := by
  rw [changeBall volume (weightedMap K) ((mixedEmbedding.finrank K).trans hd) hr,
    weighted_gaussian, gammaVal]
  have hc := (card_add_two_mul_card_eq_rank K).trans hd
  have he : (√π) ^ nrRealPlaces K * (π/2) ^ nrComplexPlaces K =
      (2:ℝ)⁻¹ ^ nrComplexPlaces K * (π^7 * √π) := by
    have eq1 : (√π) ^ 15 = π^7 * √π := by
      rw [show 15=2*7+1 by rfl, pow_succ, pow_mul, Real.sq_sqrt pi_pos.le]
    rw [← eq1, ← hc, pow_add, pow_mul, Real.sq_sqrt pi_pos.le, div_eq_mul_inv, mul_pow]
    ring
  rw [he]
  have hp : √π ≠ 0 := by positivity
  field_simp

theorem normBound (hd : Module.finrank ℚ K = 15) {a : K} {u : ℝ} (hu : 0 < u)
    (h : ‖weightedMap K (mixedEmbedding K a)‖^2 < 2*(u*√(15/2))^2) :
    (↑|Algebra.norm ℚ a| : ℝ) ≤ u^15 := by
  have hw : ∑ w : InfinitePlace K, (mult w : ℝ) = (↑(15:ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_mult_eq, hd]
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun w : InfinitePlace K => (mult w : ℝ))
    (fun w => (w a)^2) (fun _ _ => Nat.cast_nonneg _) (by rw [hw]; norm_num) (fun _ _ => sq_nonneg _)
  rw [hw, ← weighted_product] at hg
  have hn : ‖weightedMap K (mixedEmbedding K a)‖^2 / (↑(15:ℕ):ℝ) ≤ u^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at h
    norm_num
    linarith
  simp_rw [Real.rpow_natCast, ← pow_mul, mul_comm 2, pow_mul, Finset.prod_pow,
    prod_eq_abs_norm] at hg
  have hc := pow_le_pow_left₀ (by positivity) (hg.trans hn) 15
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide), ← pow_mul, show 2*15=15*2 by rfl,
    pow_mul] at hc
  exact le_of_sq_le_sq hc (pow_nonneg hu.le _)

theorem compareConst (hD : |discr K| ≤ 35309406125000000000000) :
    √|(discr K : ℝ)| < π^7 / (2027025/256) * (2/17) * 1145500 * (√(15/2))^15 := by
  have hs : √|(discr K : ℝ)| ≤ 187907972490 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    have hh : |(discr K : ℝ)| ≤ 35309406125000000000000 := by exact_mod_cast hD
    exact hh.trans (by norm_num)
  have ht : 2.738612 ≤ √(15/2) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine lt_of_le_of_lt hs (lt_of_lt_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 7) (by norm_num)) (by norm_num))
        (by norm_num)) (pow_le_pow_left₀ (by norm_num) ht 15) (by norm_num) (by positivity)))
  norm_num
end Fermat75.C3.Packing
end
end

section
/- The Blichfeldt weight replaces the convex-body bound. The passage
from fractional ideals to ideal classes follows Mathlib's NumberField.ClassNumber. -/
noncomputable section
namespace Fermat75.C3.Packing
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory MeasureTheory.Measure Real Module ZSpan
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem mass_gt (hd : Module.finrank ℚ K = 15) (hD : |discr K| ≤ 35309406125000000000000)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {u : ℝ} (hu : 0 < u) (he : u^15 = (FractionalIdeal.absNorm I.val : ℝ) * 1145500) :
    (u*√(15/2))^2 * volume.real (fundamentalDomain (fractionalIdealLatticeBasis K I)) <
      ∫ x : mixedSpace K, max 0 ((u*√(15/2))^2 - ‖weightedMap K x‖^2) := by
  have heq := covolume_idealLattice K I
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I)] at heq
  rw [mass hd (by positivity),heq]
  have hn : 0 < (FractionalIdeal.absNorm I.val : ℝ) := by
    have hp := pow_pos hu 15
    rw [he] at hp
    linarith
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (compareConst hD)
    (by positivity : 0 < (FractionalIdeal.absNorm I.val : ℝ) * 2⁻¹ ^ nrComplexPlaces K))
      (by positivity : 0 < (u * √(15/2))^2)) ?_
  rw [show 17=15+2 by rfl,pow_add, mul_pow u _ 15,he]
  ring

theorem smallElement (hd : Module.finrank ℚ K = 15) (hD : |discr K| ≤ 35309406125000000000000)
    (J : (Ideal (𝓞 K))⁰) :
    ∃ a ∈ ((FractionalIdeal.mk0 K J).val : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧
      (↑|Algebra.norm ℚ a| : ℝ) ≤ (FractionalIdeal.absNorm (FractionalIdeal.mk0 K J).val : ℝ) * 1145500 := by
  let I := FractionalIdeal.mk0 K J
  have hn : 0 < (FractionalIdeal.absNorm I.val : ℝ) * 1145500 := by
    apply mul_pos _ (by norm_num)
    unfold I
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]
    exact Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  let u := ((FractionalIdeal.absNorm I.val : ℝ) * 1145500)^((↑(15:ℕ) : ℝ)⁻¹)
  have hu : 0 < u := Real.rpow_pos_of_pos hn _
  have he : u^15 = (FractionalIdeal.absNorm I.val : ℝ) * 1145500 :=
    Real.rpow_inv_natCast_pow hn.le (by decide)
  let b := fractionalIdealLatticeBasis K I
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  by_contra! hc
  apply (mass_gt hd hD I hu he).not_ge
  apply packingIntegral (L := L) (ZSpan.isAddFundamentalDomain' b volume)
    (fundamentalDomain_isBounded b).measure_lt_top.ne (weightedMap K)
  rintro ⟨x,hx⟩ hne
  change x ∈ (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I))) at hx
  rw [mem_span_fractionalIdealLatticeBasis] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  have ha0 : a ≠ 0 := by
    intro h
    apply hne
    apply Subtype.ext
    exact (congrArg (mixedEmbedding K) h).trans (map_zero _)
  by_contra! h
  exact (hc a ha ha0).not_ge ((normBound hd hu h).trans_eq he)

open Ideal Nat

theorem smallIdeal (hd : Module.finrank ℚ K = 15) (hD : |discr K| ≤ 35309406125000000000000)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) ≤ 1145500 := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨_, ⟨a, ha, rfl⟩, h_nz, h_nm⟩ := smallElement hd hD J
  obtain ⟨I₀, hI⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem J).mpr (by exact ha))
  have : I₀ ≠ 0 := by
    contrapose h_nz
    rw [h_nz, mul_zero, zero_eq_bot, span_singleton_eq_bot] at hI
    rw [Algebra.linearMap_apply, hI, map_zero]
  let I := (⟨I₀, mem_nonZeroDivisors_iff_ne_zero.mpr this⟩ : (Ideal (𝓞 K))⁰)
  refine ⟨I, ?_, ?_⟩
  · suffices ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ by rw [this, hJ, inv_inv]
    exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a, Subtype.coe_ne_coe.1 h_nz, by rw [mul_comm, hI]⟩
  · rw [← FractionalIdeal.absNorm_span_singleton (𝓞 K), Algebra.linearMap_apply,
      ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_absNorm, hI, map_mul,
      cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] at h_nm
    have hi : (absNorm I₀ : ℝ) ≤ 1145500 :=
      le_of_mul_le_mul_of_pos_left h_nm (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))
    exact_mod_cast hi

theorem class_one_of_certificates (hd : Module.finrank ℚ K = 15) (hD : |discr K| ≤ 35309406125000000000000)
    (h : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P.absNorm ≤ 1145500 →
      ∃ a ∈ P, 0 < (Algebra.norm ℤ a).natAbs ∧ (Algebra.norm ℤ a).natAbs ≤ P.absNorm) :
    NumberField.classNumber K = 1 := by
  rw [classNumber, Fintype.card_eq_one_iff]
  refine ⟨1, fun C => ?_⟩
  obtain ⟨I, rfl, hI⟩ := smallIdeal hd hD C
  rw [ClassGroup.mk0_eq_one_iff, ← mem_isPrincipalSubmonoid_iff,
    ← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
  refine Submonoid.multiset_prod_mem _ _ (fun J hJ ↦ mem_isPrincipalSubmonoid_iff.mp ?_)
  by_cases hJ0 : J = 0
  · simpa [hJ0] using! bot_isPrincipal
  have hJ' : J.absNorm ≤ 1145500 :=
    (Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors I) <|
      absNorm_dvd_absNorm_of_le <| Ideal.le_of_dvd <|
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hJ).trans hI
  obtain ⟨a,ha,hpos,hsmall⟩ := h J hJ0
    (((mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ).1) hJ'
  exact principal_of_small_element a ha hpos hsmall

end Fermat75.C3.Packing
end
end

/- Adaptation of the local Part7Ideals discriminant argument,
following the 7p11 draft and bangbangcow, Anon16Fermat5p11.Part086. -/
noncomputable section
namespace Fermat75.C3
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3

open Polynomial

theorem discr_base_le : (NumberField.discr K).natAbs ≤ 49 := by
  let E := CyclotomicField 7 ℚ
  have hL := CyclotomicField.isCyclotomicExtension 7 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 7 ℚ)
    (DivisionRing.toRatAlgebra (R := CyclotomicField 7 ℚ))] at hL
  let z := IsCyclotomicExtension.zeta 7 ℚ E
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : IsPrimitiveRoot z 7 := IsCyclotomicExtension.zeta_spec 7 ℚ E
  have hφ := IsPrimitiveRoot.isRoot_cyclotomic (by decide : 0 < 7) hz
  rw [cyclotomic_prime, IsRoot.def] at hφ
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval_add,eval_pow,
    eval_X,eval_one,zero_add,pow_zero] at hφ
  have hr : f.eval₂ (algebraMap ℚ E) (2-(z+z⁻¹)) = 0 := by
    rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_pow,eval₂_ofNat]
    have hn := hz.ne_zero (by decide)
    field_simp
    linear_combination -hφ
  let : Algebra K E := (AdjoinRoot.lift (algebraMap ℚ E) _ hr).toAlgebra
  have hdim := Module.finrank_mul_finrank ℚ K E
  rw [Fermat75.degree,IsCyclotomicExtension.finrank (n := 7) E
    (cyclotomic.irreducible_rat (by norm_num)),Nat.totient_prime (by decide : Nat.Prime 7)] at hdim
  have h2 : Module.finrank K E = 2 := by omega
  have hd := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)
  rw [IsCyclotomicExtension.Rat.discr_prime 7 E,h2] at hd
  have hdv : (NumberField.discr K).natAbs ^ 2 ∣ 7^5 := ⟨_, by rw [mul_comm]; exact hd⟩
  obtain ⟨n,hn,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hdv)
  rw [h] at hdv ⊢
  interval_cases n <;> first | decide | exact absurd hdv (by decide)


def eta : 𝓞 K := ⟨-uC, (((t_int.pow 2).add ((isIntegral_natCast 3).mul t_int)).add
  (isIntegral_natCast 2)).neg⟩

theorem eta_unit : IsUnit eta := by
  let z : 𝓞 K := ⟨-(-2*t^2+t+2), ((((isIntegral_natCast 2).neg.mul
    (t_int.pow 2)).add t_int).add (isIntegral_natCast 2)).neg⟩
  apply IsUnit.of_mul_eq_one z
  apply RingOfIntegers.ext
  change -uC * -(-2*t^2+t+2) = (1:K)
  rw [neg_mul_neg,invC]

abbrev betaO := Dyadic.rO

theorem betaO_pow : betaO^5 = algebraMap (𝓞 K) O (2*eta^3) := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,map_pow,
    RingOfIntegers.coe_eq_algebraMap,← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K L,map_mul,map_ofNat,map_pow,map_mul,map_ofNat,map_pow]
  change Dyadic.r^5 = 2 * algebraMap K L (-uC)^3
  rw [Dyadic.r_fifth,map_neg]
  unfold Dyadic.i
  ring

theorem primitive_generator : Algebra.adjoin K {algebraMap O L betaO} = ⊤ := by
  let S := Algebra.adjoin K {Dyadic.r}
  have hα : Dyadic.r ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hS : s ∈ S := Dyadic.s_eq.symm ▸
    S.mul_mem (S.algebraMap_mem (-(1/uC))) (S.pow_mem hα 2)
  have hr : AdjoinRoot.root c3 = algebraMap K L ((-c3.leadingCoeff)⁻¹) * s^4 := by
    rw [map_inv₀,← s_pow]
    rw [← show s⁻¹ = AdjoinRoot.root c3 by simp [s]]
    have hs := s_ne
    field_simp
  apply top_unique
  apply le_trans (AdjoinRoot.adjoinRoot_eq_top (f := c3)).ge
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff.mp hx,hr]
  exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hS 4)

theorem different_mem : 5*betaO^4 ∈ differentIdeal (𝓞 K) O := by
  let g : (𝓞 K)[X] := X^5-C (2*eta^3)
  have hg : aeval betaO g = 0 := by
    unfold g
    rw [map_sub,map_pow,aeval_X,aeval_C,betaO_pow,sub_self]
  have hd : aeval betaO (derivative g) ∈ differentIdeal (𝓞 K) O := by
    have h := aeval_derivative_mem_differentIdeal (𝓞 K) K L betaO primitive_generator
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral betaO) hg
    rw [hq,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
    exact Ideal.mul_mem_right _ _ h
  unfold g at hd
  rw [map_sub,derivative_X_pow,derivative_C,map_sub,map_zero,sub_zero,map_mul,aeval_C,
    map_natCast,map_pow,aeval_X] at hd
  exact hd

theorem norm_generator : (Algebra.norm ℤ betaO).natAbs = 2^3 := by
  have hu := (eta_unit.pow 3).map (algebraMap (𝓞 K) O)
  have he : Ideal.absNorm (Ideal.span {betaO}^5) = 2^15 := by
    rw [Ideal.span_singleton_pow,betaO_pow,map_mul,map_ofNat,
      ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hu,Ideal.mul_top]
    simpa [RingOfIntegers.rank,absolute_degree] using (Ideal.absNorm_span_natCast (S := O) 2)
  rw [map_pow,Ideal.absNorm_span_singleton] at he
  exact Nat.pow_left_injective (by decide : 5 ≠ 0) (he.trans (by decide))

theorem discriminant_bound : (NumberField.discr L).natAbs ≤ 5^15*2^12*7^10 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different_mem)
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,
    norm_generator, show (5:O) = ((5:ℕ):O) by norm_num,Algebra.norm_natCast,
    RingOfIntegers.rank,absolute_degree,Int.natAbs_pow,Int.natAbs_natCast] at h
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L O,relative_degree]
  exact (Nat.mul_le_mul (Nat.le_of_dvd (by decide) h)
    (Nat.pow_le_pow_left discr_base_le 5)).trans (by decide)


def SmallPrimes : Prop :=
  ∀ P : Ideal O, P ≠ ⊥ → P.IsPrime → P.absNorm ≤ 1145500 →
    ∃ a ∈ P, 0 < (Algebra.norm ℤ a).natAbs ∧ (Algebra.norm ℤ a).natAbs ≤ P.absNorm

theorem class_one_of_small (h : SmallPrimes) : NumberField.classNumber L = 1 := by
  apply Packing.class_one_of_certificates absolute_degree _ h
  rw [← Int.natCast_natAbs]
  exact_mod_cast discriminant_bound

theorem bound_of_small (h : SmallPrimes) : TwoClasses c3 := by
  have hh := class_one_of_small h
  have he : Nat.card (ClassGroup O) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact hh
  apply two_of_card
  let _ : Subsingleton (ClassGroup O) := (Nat.card_eq_one_iff_unique.mp he).1
  let _ : Nonempty (ClTwo L) := ⟨⟨1,one_pow _⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end Fermat75.C3
end
