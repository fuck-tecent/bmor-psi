import Conjectures.Goldbach.Anon16Fermat5p17.A043
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

section
noncomputable section
namespace Fermat517.Field
open MeasureTheory MeasureTheory.Measure Real Module
open scoped Classical

theorem radialPoly {r : ℝ} (hr : 0 < r) :
    (∫ y in Set.Ioi (0 : ℝ), y^16 * max 0 (r^2 - y^2)) =
      2 * r^19 / (17*19) := by
  calc
    _ = ∫ y in Set.Iic r, y^16 * max 0 (r^2 - y^2) ∂volume.restrict (Set.Ioi 0) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have h := not_le.mp (show ¬ y ≤ r from hy)
      rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h.le _)), mul_zero]
    _ = ∫ y in (0 : ℝ)..r, r^2 * y^16 - y^18 := by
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

theorem radialBall (ν : Measure F) [ν.IsAddHaarMeasure] (hd : finrank ℝ F = 17)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, max 0 (r^2 - ‖x‖^2) ∂ν) =
      (∫ x, exp (-‖x‖^2) ∂ν) / Gamma (19/2) * (2*r^19/19) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hd]; decide)
  have hb := measure_unitBall_eq_integral_div_gamma ν (p := 2) zero_lt_two
  rw [hd, show ((17:ℕ):ℝ)/2+1=19/2 by norm_num] at hb
  simp_rw [Real.rpow_two] at hb
  rw [integral_fun_norm_addHaar ν (fun t => max 0 (r^2 - t^2)), hd, measureReal_def,
    hb, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ => exp_nonneg _)
      (Gamma_pos_of_pos (by norm_num)).le), nsmul_eq_mul, smul_eq_mul]
  simp only [show 17-1=16 by rfl,smul_eq_mul,radialPoly hr]
  norm_num
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E]

theorem changeBall (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] F)
    (hd : finrank ℝ E = 17) {r : ℝ} (hr : 0 < r) :
    (∫ x, max 0 (r^2 - ‖e x‖^2) ∂μ) =
      (∫ x, exp (-‖e x‖^2) ∂μ) / Gamma (19/2) * (2*r^19/19) := by
  let ψ := e.toHomeomorph.toMeasurableEquiv
  have hm : (μ.map ψ).IsAddHaarMeasure := by
    exact Measure.isAddHaarMeasure_map μ e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective e.toHomeomorph.map_cocompact.le
  have hd' : finrank ℝ F = 17 := e.toLinearEquiv.finrank_eq.symm.trans hd
  have hh := radialBall (μ.map ψ) hd' hr
  rw [integral_map_equiv,integral_map_equiv] at hh
  exact hh
end Fermat517.Field
end
end

section
noncomputable section
namespace Fermat517.Field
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

end Fermat517.Field
end
end

section
noncomputable section
namespace Fermat517.Field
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

end Fermat517.Field
end
end

section
noncomputable section
namespace Fermat517.Field
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory MeasureTheory.Measure Real Module
open scoped Classical nonZeroDivisors

theorem gammaVal : Gamma (19/2) = (34459425/512) * √π := by
  rw [show (19:ℝ)/2=17/2+1 by norm_num,Gamma_add_one (by norm_num)]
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

theorem mass (hd : Module.finrank ℚ K = 17) {r : ℝ} (hr : 0 < r) :
    (∫ x : mixedSpace K, max 0 (r^2 - ‖weightedMap K x‖^2)) =
      (2:ℝ)⁻¹ ^ nrComplexPlaces K * (π^8 / (34459425/512)) * (2*r^19/19) := by
  rw [changeBall volume (weightedMap K) ((mixedEmbedding.finrank K).trans hd) hr,
    weighted_gaussian, gammaVal]
  have hc := (card_add_two_mul_card_eq_rank K).trans hd
  have he : (√π) ^ nrRealPlaces K * (π/2) ^ nrComplexPlaces K =
      (2:ℝ)⁻¹ ^ nrComplexPlaces K * (π^8 * √π) := by
    have eq1 : (√π) ^ 17 = π^8 * √π := by
      rw [show 17=2*8+1 by rfl, pow_succ, pow_mul, Real.sq_sqrt pi_pos.le]
    rw [← eq1, ← hc, pow_add, pow_mul, Real.sq_sqrt pi_pos.le, div_eq_mul_inv, mul_pow]
    ring
  rw [he]
  have hp : √π ≠ 0 := by positivity
  field_simp

theorem normBound (hd : Module.finrank ℚ K = 17) {a : K} {u : ℝ} (hu : 0 < u)
    (h : ‖weightedMap K (mixedEmbedding K a)‖^2 < 2*(u*√(17/2))^2) :
    (↑|Algebra.norm ℚ a| : ℝ) ≤ u^17 := by
  have hw : ∑ w : InfinitePlace K, (mult w : ℝ) = (↑(17:ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_mult_eq, hd]
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun w : InfinitePlace K => (mult w : ℝ))
    (fun w => (w a)^2) (fun _ _ => Nat.cast_nonneg _) (by rw [hw]; norm_num) (fun _ _ => sq_nonneg _)
  rw [hw, ← weighted_product] at hg
  have hn : ‖weightedMap K (mixedEmbedding K a)‖^2 / (↑(17:ℕ):ℝ) ≤ u^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at h
    norm_num
    linarith
  simp_rw [Real.rpow_natCast, ← pow_mul, mul_comm 2, pow_mul, Finset.prod_pow,
    prod_eq_abs_norm] at hg
  have hc := pow_le_pow_left₀ (by positivity) (hg.trans hn) 17
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide), ← pow_mul, show 2*17=17*2 by rfl,
    pow_mul] at hc
  exact le_of_sq_le_sq hc (pow_nonneg hu.le _)

theorem compareConst (hD : |discr K| ≤ 17^17 * 2^16) :
    √|(discr K : ℝ)| < π^8 / (34459425/512) * (2/19) * 6250000 * (√(17/2))^17 := by
  have hs : √|(discr K : ℝ)| ≤ 7363016895471 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    have hh : |(discr K : ℝ)| ≤ 17^17 * 2^16 := by exact_mod_cast hD
    exact hh.trans (by norm_num)
  have ht : 2.91547 ≤ √(17/2) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine lt_of_le_of_lt hs (lt_of_lt_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 8) (by norm_num)) (by norm_num))
        (by norm_num)) (pow_le_pow_left₀ (by norm_num) ht 17) (by norm_num) (by positivity)))
  norm_num
end Fermat517.Field
end
end

section
/- The Blichfeldt weight replaces the convex-body bound. The passage
from fractional ideals to ideal classes follows Mathlib's NumberField.ClassNumber. -/
noncomputable section
namespace Fermat517.Field
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory MeasureTheory.Measure Real Module ZSpan
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem mass_gt (hd : Module.finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {u : ℝ} (hu : 0 < u) (he : u^17 = (FractionalIdeal.absNorm I.val : ℝ) * 6250000) :
    (u*√(17/2))^2 * volume.real (fundamentalDomain (fractionalIdealLatticeBasis K I)) <
      ∫ x : mixedSpace K, max 0 ((u*√(17/2))^2 - ‖weightedMap K x‖^2) := by
  have heq := covolume_idealLattice K I
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I)] at heq
  rw [mass hd (by positivity),heq]
  have hn : 0 < (FractionalIdeal.absNorm I.val : ℝ) := by
    have hp := pow_pos hu 17
    rw [he] at hp
    linarith
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (compareConst hD)
    (by positivity : 0 < (FractionalIdeal.absNorm I.val : ℝ) * 2⁻¹ ^ nrComplexPlaces K))
      (by positivity : 0 < (u * √(17/2))^2)) ?_
  rw [show 19=17+2 by rfl,pow_add, mul_pow u _ 17,he]
  ring

theorem smallElement (hd : Module.finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (J : (Ideal (𝓞 K))⁰) :
    ∃ a ∈ ((FractionalIdeal.mk0 K J).val : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧
      (↑|Algebra.norm ℚ a| : ℝ) ≤ (FractionalIdeal.absNorm (FractionalIdeal.mk0 K J).val : ℝ) * 6250000 := by
  let I := FractionalIdeal.mk0 K J
  have hn : 0 < (FractionalIdeal.absNorm I.val : ℝ) * 6250000 := by
    apply mul_pos _ (by norm_num)
    unfold I
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]
    exact Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  let u := ((FractionalIdeal.absNorm I.val : ℝ) * 6250000)^((↑(17:ℕ) : ℝ)⁻¹)
  have hu : 0 < u := Real.rpow_pos_of_pos hn _
  have he : u^17 = (FractionalIdeal.absNorm I.val : ℝ) * 6250000 :=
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

theorem smallIdeal (hd : Module.finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) ≤ 6250000 := by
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
    have hi : (absNorm I₀ : ℝ) ≤ 6250000 :=
      le_of_mul_le_mul_of_pos_left h_nm (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))
    exact_mod_cast hi

theorem class_one_of_certificates (hd : Module.finrank ℚ K = 17) (hD : |discr K| ≤ 17^17 * 2^16)
    (h : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P.absNorm ≤ 6250000 →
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
  have hJ' : J.absNorm ≤ 6250000 :=
    (Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors I) <|
      absNorm_dvd_absNorm_of_le <| Ideal.le_of_dvd <|
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hJ).trans hI
  obtain ⟨a,ha,hpos,hsmall⟩ := h J hJ0
    (((mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ).1) hJ'
  exact principal_of_small_element a ha hpos hsmall

end Fermat517.Field
end
end
