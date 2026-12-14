import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumApprox
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumReference
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumGate

open Filter Finset Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame}

theorem spec_double_power (d : ℕ → specFrame) (ρ : Measure specSpace) [IsFiniteMeasure ρ]
    (z : specSpace) (T : specSpace → specSpace) (hT : Continuous T)
    (he : ∀ t c, specCoord c (T t) = specCoord c z * specCoord c t)
    (R C : ℝ) (S : Finset (specGroup d))
    (h : ∀ u, Continuous u → (∀ᵐ t ∂ρ, ‖u t‖ ≤ R) →
      (∑ i ∈ S, ‖specTest d ρ u i‖ ^ (5/2:ℝ)) ≤ C)
    (u : specSpace → ℂ) (hu : Continuous u) (hb : ∀ᵐ t ∂(ρ + ρ.map T), ‖u t‖ ≤ R) :
    (∑ i ∈ S, ‖specTest d (ρ + ρ.map T) u i‖ ^ (5/2:ℝ)) ≤ 32*(C+C) := by
  obtain ⟨h₁,h₂⟩ := ae_add_measure_iff.mp hb
  have h₃ := (ae_map_iff hT.measurable.aemeasurable
    (isClosed_le hu.norm (continuous_const (y := R))).measurableSet).mp h₂
  have hv := h (u ∘ T) (hu.comp hT) h₃
  have hi (μ : Measure specSpace) [IsFiniteMeasure μ] (i : specGroup d) :
      Integrable (fun t => u t * specCoord (specRep d i) t) μ :=
    (hu.mul (specCoord_continuous _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht (i : specGroup d) :
      specTest d (ρ + ρ.map T) u i = specTest d ρ u i +
        specCoord (specRep d i) z * specTest d ρ (u ∘ T) i := by
    unfold specTest
    rw [integral_add_measure (hi _ _) (hi _ _),
      integral_map (f := fun t => u t * specCoord (specRep d i) t) hT.measurable.aemeasurable
        (hu.mul (specCoord_continuous (specRep d i))).aestronglyMeasurable, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [Function.comp_apply]
    rw [he,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (h u hu h₁) hv)
    (by norm_num : (0:ℝ) ≤ 32))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ht]
  simpa only [sub_neg_eq_add,sub_zero,mul_zero,add_zero,norm_zero,
    Real.zero_rpow (by norm_num : (5/2:ℝ) ≠ 0),norm_neg,norm_mul,norm_specCoord,one_mul]
    using spec_power_split (specTest d ρ u i)
      (-(specCoord (specRep d i) z * specTest d ρ (u ∘ T) i)) 0 0

end BilateralAnchor

open Filter

namespace BilateralAnchor

noncomputable def specHalf (z : specSpace) : ℝ := max 0 (-(specCoord specOne z).re)

theorem specHalf_continuous : Continuous specHalf :=
  continuous_const.max (Complex.continuous_re.comp (specCoord_continuous specOne)).neg

theorem specHalf_bounds (z : specSpace) : 0 ≤ specHalf z ∧ specHalf z ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (norm_specCoord _ _))

namespace specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

noncomputable def halfShift (z : specSpace) := e.point (1/2) 0 0 * z

theorem halfShift_continuous : Continuous e.halfShift :=
  continuous_const.mul continuous_id

theorem coord_halfShift (z : specSpace) (c : specCode) :
    specCoord c (e.halfShift z) = specCoord c (e.point (1/2) 0 0) * specCoord c z := by
  rw [halfShift, specCoord, Pi.mul_apply, Circle.coe_mul]
  rfl

theorem coord_one (t : ℝ) (r : specResidueGroup) (y : ℕ → Solo) :
    specCoord specOne (e.point t r y) = (AddCircle.toCircle (t : Tone) : ℂ) := by
  have hc : specClass d specOne = specClass d ((1 : ℤ) • specOne + specRat 0 1) :=
    (specClass_eq d _ _).mpr (Eventually.of_forall fun _ => by simp)
  rw [e.coord_eq t r y hc, e.coord_base _ _ _ _ _ _ Nat.one_pos]
  simp only [Int.cast_one, mul_one, Nat.cast_zero, zero_div, AddCircle.coe_zero, map_zero, add_zero]

theorem coord_one_re (t : ℝ) (r : specResidueGroup) (y : ℕ → Solo) :
    (specCoord specOne (e.point t r y)).re = Real.cos (2 * Real.pi * t) := by
  rw [e.coord_one, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]

theorem coord_one_halfShift (z : specSpace) :
    specCoord specOne (e.halfShift z) = -specCoord specOne z := by
  rw [e.coord_halfShift, e.coord_one, AddCircle.toCircle_apply_mk, div_one,
    show 2 * Real.pi * (1/2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]

theorem specHalf_shift (x : specBaseAxis) (y : ℕ → Solo) :
    specHalf (e.halfShift (e.liftPoint (x,y))) = 0 := by
  rw [specHalf, e.coord_one_halfShift, Complex.neg_re, neg_neg]
  change max 0 (specCoord specOne (e.point x.1 x.2 y)).re = 0
  rw [e.coord_one_re]
  apply max_eq_left
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · linarith [mul_le_mul_of_nonneg_left x.1.property.1 Real.pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left x.1.property.2 Real.pi_pos.le]

theorem specHalf_pos (x : specBaseAxis) (y : ℕ → Solo)
    (hx : (x.1 : ℝ) ∈ Set.Ioo (1/4) (3/4)) :
    0 < specHalf (e.liftPoint (x,y)) := by
  change 0 < max 0 (-(specCoord specOne (e.point x.1 x.2 y)).re)
  rw [e.coord_one_re]
  apply lt_max_of_lt_right
  apply neg_pos.mpr
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · linarith [mul_lt_mul_of_pos_left hx.1 Real.pi_pos]
  · linarith [mul_lt_mul_of_pos_left hx.2 Real.pi_pos]

end specEmbedding

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo))

/-- Both halves of the model, with the second obtained by a half-period translation. -/
noncomputable def full : Measure specSpace :=
  e.reference ρ α + (e.reference ρ α).map e.halfShift

instance full_finite [IsFiniteMeasure ρ] [IsFiniteMeasure α] :
    IsFiniteMeasure (e.full ρ α) := by
  unfold full
  infer_instance

theorem full_char : specCharMeasure (e.full ρ α) := by
  apply (e.reference_char ρ α).add
  unfold specCharMeasure
  refine (ae_map_iff e.halfShift_continuous.measurable.aemeasurable ?_).mpr ?_
  · rw [Set.ofPred_and]
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => ?_
      exact (isClosed_eq (specCoord_continuous _) ((specCoord_continuous c).mul
        (specCoord_continuous c'))).measurableSet
    · exact (isClosed_eq (specCoord_continuous _) continuous_const).measurableSet
  · filter_upwards [e.reference_char ρ α] with z hz
    constructor
    · intro c c'
      rw [e.coord_halfShift, e.coord_add, hz.1, e.coord_halfShift, e.coord_halfShift,
        mul_mul_mul_comm]
    · rw [e.coord_halfShift, e.coord_zero, hz.2, one_mul]

theorem full_moment [IsFiniteMeasure ρ] [IsFiniteMeasure α] (c : specCode) :
    specMoment (e.full ρ α) c =
      (1 + specCoord c (e.point (1/2) 0 0)) * specMoment (e.reference ρ α) c := by
  have he : specMoment ((e.reference ρ α).map e.halfShift) c =
      specCoord c (e.point (1/2) 0 0) * specMoment (e.reference ρ α) c := by
    unfold specMoment
    rw [integral_map e.halfShift_continuous.measurable.aemeasurable
      (specCoord_continuous c).aestronglyMeasurable]
    simp only [e.coord_halfShift, integral_const_mul]
  rw [full, specMoment_add, he, add_mul, one_mul]

theorem full_away [IsFiniteMeasure ρ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (c : specCode) (hc : specClass d c ∉ specBase d hd) :
    specMoment (e.full ρ α) c = 0 := by
  rw [e.full_moment, e.reference_away ρ α c hc, mul_zero]

theorem specHalf_shift_ae :
    ∀ᵐ t ∂(e.reference ρ α).map e.halfShift, specHalf t = 0 := by
  rw [reference, Measure.map_map e.halfShift_continuous.measurable
    e.liftPoint_continuous.measurable]
  refine (ae_map_iff (e.halfShift_continuous.comp e.liftPoint_continuous).measurable.aemeasurable
    (isClosed_eq specHalf_continuous (continuous_const (y := (0 : ℝ)))).measurableSet).mpr ?_
  exact Eventually.of_forall fun z => e.specHalf_shift z.1 z.2

/-- Multiplying by the cutoff removes the second component of the full measure. -/
theorem full_density_eq (g : specSpace → ℝ) :
    (e.full ρ α).withDensity (fun z => ENNReal.ofReal (specHalf z * g z)) =
      (e.reference ρ α).withDensity (fun z => ENNReal.ofReal (specHalf z * g z)) := by
  have hz : (fun z => ENNReal.ofReal (specHalf z * g z)) =ᵐ[(e.reference ρ α).map e.halfShift] 0 := by
    filter_upwards [e.specHalf_shift_ae ρ α] with z hz
    rw [hz, zero_mul, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [full, withDensity_add_measure, withDensity_congr_ae hz, withDensity_zero, add_zero]

theorem full_density_le (g : specSpace → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (e.full ρ α).withDensity (fun z => ENNReal.ofReal (specHalf z * g z)) ≤
      (e.reference ρ α).withDensity (fun z => ENNReal.ofReal (g z)) := by
  rw [e.full_density_eq]
  exact withDensity_mono (Eventually.of_forall fun z =>
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg z) (specHalf_bounds z).2))

end BilateralAnchor.specEmbedding

open Filter Finset Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {j : Bool}

theorem specEmbedding.full_power (e : specEmbedding d hd) (hs : specStable d)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (h : ∀ c, specClass d c ∈ specBase d hd →
      Tendsto (fun k => (d k).coeff (.inl j) c) atTop
        (𝓝 (specMoment (e.reference ρ α) c)))
    (u : specSpace → ℂ) (hu : Continuous u) (R : ℝ) (hR : 0 < R)
    (hb : ∀ᵐ t ∂e.full ρ α, ‖u t‖ ≤ R) (S : Finset (specGroup d)) :
    (∑ i ∈ S, ‖specTest d (e.full ρ α) u i‖ ^ (5/2:ℝ)) ≤
      32 * (R ^ (5/2:ℝ) * (128 * specRestriction) + R ^ (5/2:ℝ) * (128 * specRestriction)) :=
  spec_double_power d _ _ _ e.halfShift_continuous e.coord_halfShift R _ S
    (fun v hv hv' => e.reference_power hs ρ α μ hw h v hv R hR hv' S) u hu hb

theorem specEmbedding.full_poly (e : specEmbedding d hd) (hs : specStable d)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (h : ∀ c, specClass d c ∈ specBase d hd →
      Tendsto (fun k => (d k).coeff (.inl j) c) atTop
        (𝓝 (specMoment (e.reference ρ α) c)))
    (g : specSpace → ℝ) (hg : Measurable g) (m : ℝ) (hm : 0 ≤ m) (hb : ∀ t, 0 ≤ g t ∧ g t ≤ m) :
    ∃ (S : ℕ → Finset specCode) (b : ℕ → specCode → ℂ),
      (∀ n, ∀ᵐ t ∂e.full ρ α, ‖specPolynomial (S n) (b n) t‖ ≤ 2 * (m + 1)) ∧
      Tendsto (fun n => ∫ t, ‖specPolynomial (S n) (b n) t - (g t:ℂ)‖ ∂e.full ρ α)
        atTop (𝓝 0) ∧
      specApprox3 (fun n => specTest d (e.full ρ α) (specPolynomial (S n) (b n)))
        (specTransform d ((e.full ρ α).withDensity (fun t => ENNReal.ofReal (g t)))) := by
  obtain ⟨S,b,hsb,ht⟩ := spec_poly_scale _ (e.full_char ρ α) g hg m hm hb
  refine ⟨S,b,hsb,ht,?_⟩
  refine spec_approx3 _ _
    (fun n => e.full_power hs ρ α μ hw h _ (specPolynomial_continuous (S n) (b n))
      _ (by positivity) (hsb n)) _ (fun n => integral_nonneg fun _ => norm_nonneg _) ht ?_
  exact fun n i => spec_test_bound d _ _ (specPolynomial_continuous _ _) g hg m hb i

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}

/-- Use a continuous interior weight and a second translated copy of the
window. This removes all nonconstant integral harmonics of the reference. -/
theorem spec_full_pair {A : specData d} (ha : specRepresents d A) (hs : specStable d)
    (e : specEmbedding d hd)
    (ρ : Bool → Measure specBaseAxis) (α : Measure (ℕ → Solo))
    [∀ j, IsFiniteMeasure (ρ j)] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Bool → Measure specSpace) [∀ j, IsFiniteMeasure (μ j)]
    (hw : ∀ j, specWeak d j (μ j)) (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hin : ∀ j, ∃ u v, specSieveInput d hd j (e.reference (ρ j) α) m l u v) :
    ∃ (g : Bool → specSpace → ℝ) (S : Bool → ℕ → Finset specCode)
      (b : Bool → ℕ → specCode → ℂ),
      (∀ j, Measurable (g j) ∧ ∀ t, 0 ≤ g j t ∧ g j t ≤ m) ∧
      (∀ j, ∀ᵐ x ∂ρ j, 1-l ≤ ∫ y, g j (e.liftPoint (x,y)) ∂α) ∧
      (∀ j n, ∀ᵐ t ∂e.full (ρ j) α, ‖specPolynomial (S j n) (b j n) t‖ ≤ 2 * (m + 1)) ∧
      (∀ j, Tendsto (fun n => ∫ t, ‖specPolynomial (S j n) (b j n) t - ((specHalf t * g j t:ℝ):ℂ)‖
          ∂e.full (ρ j) α) atTop (𝓝 0)) ∧
      ∀ j, ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 0) ∧
        ∀ P, Tendsto (fun n =>
          let F := fun i => specTest d (e.full (ρ i) α) (specPolynomial (S i n) (b i n))
          specSeries (F j) (F j) (F (!j)) (A (.inr P))) atTop (𝓝 (z P)) := by
  obtain ⟨ν,g,hn,hg,he,hf,_,_⟩ := spec_pair_fibres ha hs e ρ α μ hw m l hm hl hin
  let r (j : Bool) (t : specSpace) := specHalf t * g j t
  have hr (j) : Measurable (r j) := specHalf_continuous.measurable.mul (hg j).1
  have hb (j t) : 0 ≤ r j t ∧ r j t ≤ m :=
    ⟨mul_nonneg (specHalf_bounds t).1 ((hg j).2 t).1,
      (mul_le_of_le_one_left ((hg j).2 t).1 (specHalf_bounds t).2).trans ((hg j).2 t).2⟩
  let ξ (j : Bool) := (e.full (ρ j) α).withDensity (fun t => ENNReal.ofReal (r j t))
  have hξ (j : Bool) : ξ j ≤ μ j := by
    apply le_trans _ (hn j)
    rw [he j]
    exact e.full_density_le (ρ j) α (g j) (fun t => ((hg j).2 t).1)
  have : ∀ j, IsFiniteMeasure (ξ j) := fun j => isFiniteMeasure_of_le (μ j) (hξ j)
  have hv := specWeak.compare ha hd hs μ ξ hw hξ
  choose u v huv using hin
  choose S b hsb ht hc using fun j => e.full_poly hs (ρ j) α (μ j) (hw j)
    (huv j).primes (r j) (hr j) m hm (hb j)
  refine ⟨g,S,b,hg,hf,hsb,ht,fun j => ⟨_,hv j,?_⟩⟩
  intro P
  exact spec_series_continuous hs (hc j) (hc j) (hc (!j))
    (spec_gate_sum_limits hs hd P (A := A (.inr P)) (ha (.inr P))).1

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

/-- Lebesgue measure on the real coordinate of the base. -/
noncomputable def specArchLaw : Measure (Set.Icc (1/4 : ℝ) (3/4 : ℝ)) :=
  Measure.comap Subtype.val volume

theorem specArchLaw_map :
    specArchLaw.map Subtype.val = volume.restrict (Set.Icc (1/4 : ℝ) (3/4 : ℝ)) :=
  map_comap_subtype_coe measurableSet_Icc volume

instance specArchLaw_finite : IsFiniteMeasure specArchLaw := by
  have : IsFiniteMeasure (specArchLaw.map Subtype.val) := by
    rw [specArchLaw_map]
    infer_instance
  exact Measure.isFiniteMeasure_of_map measurable_subtype_coe.aemeasurable

theorem specArchLaw_integral (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t, f (t : ℝ) ∂specArchLaw) = ∫ t in (1/4 : ℝ)..3/4, f t := by
  rw [← integral_map (μ := specArchLaw) measurable_subtype_coe.aemeasurable
    hf.aestronglyMeasurable, specArchLaw_map, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (1/4 : ℝ) ≤ 3/4)]

/-- Translation by half a period completes the unit interval. The endpoint
terms of the exponential integral then cancel at every nonzero integer. -/
theorem specArchLaw_wave (m : ℤ) :
    (1 + specWave ((1/2 : ℝ) * m)) * (∫ t, specWave ((t : ℝ) * m) ∂specArchLaw) =
      if m = 0 then 1 else 0 := by
  rw [specArchLaw_integral (fun t => specWave (t * m))
    (specWave_continuous.comp (continuous_id.mul continuous_const))]
  by_cases hm : m = 0
  · subst m
    norm_num [specWave, intervalIntegral.integral_const, Complex.real_smul]
  rw [ite_eq_right hm]
  let z : ℂ := 2 * Real.pi * Complex.I * m
  have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)) Complex.I_ne_zero)
    (Int.cast_ne_zero.mpr hm)
  have he (t : ℝ) : specWave (t * m) = Complex.exp (z * t) := by
    rw [specWave, Complex.ofReal_mul, Complex.ofReal_intCast]
    unfold z
    congr 1
    ring
  have hs : specWave ((1/2 : ℝ) * m) ^ 2 = 1 := by
    rw [sq, ← specWave_add, show (1/2 : ℝ) * m + 1/2 * m = (m : ℝ) by ring,
      specWave_intCast]
  rw [show (fun t : ℝ => specWave (t * m)) = (fun t : ℝ => Complex.exp (z * t)) from
    funext he, integral_exp_mul_complex hz, ← he, ← he,
    show (3/4 : ℝ) * m = 1/2 * m + 1/4 * m by ring, specWave_add, ← mul_div_assoc]
  apply div_eq_zero_iff.mpr
  left
  linear_combination specWave ((1/4 : ℝ) * m) * hs

theorem spec_arch_interior (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 140) :
    1/4 + t/1000 ∈ Set.Ioo (1/4 : ℝ) (3/4 : ℝ) := by
  constructor <;> linarith [ht.1, ht.2]

theorem spec_arch_absolute :
    (volume.restrict (Set.Ioo (0 : ℝ) 140)).map (fun t => 1/4 + t/1000) ≪
      volume.restrict (Set.Icc (1/4 : ℝ) (3/4 : ℝ)) := by
  let f (t : ℝ) := 1/4 + t/1000
  have hf : Measurable f := by unfold f; fun_prop
  have hq : QuasiMeasurePreserving f volume volume := by
    have hs := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (by norm_num : (1000 : ℝ)⁻¹ ≠ 0)
    have ha := (measurePreserving_add_left volume (1/4 : ℝ)).quasiMeasurePreserving
    simpa only [f, Function.comp_def, smul_eq_mul, div_eq_inv_mul] using ha.comp hs
  have ht := hq.absolutelyContinuous.restrict (Set.Icc (1/4 : ℝ) (3/4 : ℝ))
  rw [Measure.restrict_map hf measurableSet_Icc] at ht
  refine Measure.AbsolutelyContinuous.trans
    ((Measure.restrict_mono_set volume ?_).absolutelyContinuous.map hf) ht
  intro t h
  exact Set.Ioo_subset_Icc_self (spec_arch_interior t h)

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

theorem spec_toCircle_wave (t : ℝ) :
    (AddCircle.toCircle (t : Tone) : ℂ) = specWave t := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, specWave]
  congr 1
  push_cast
  ring

namespace specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (ρ : Measure specResidueGroup) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
  [IsProbabilityMeasure α]

/-- On a base frequency the reference moment splits into its real and residue factors. -/
theorem reference_wave (c : specCode) (m : ℤ) (a q : ℕ) (hq : 0 < q)
    (hc : specClass d c = specClass d (m • specOne + specRat a q)) :
    specMoment (e.reference (specArchLaw.prod ρ) α) c =
      (∫ t, specWave ((t : ℝ) * m) ∂specArchLaw) *
      (∫ r, (AddCircle.toCircle (specResidueHom r
        (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) ∂ρ) := by
  have hi : Integrable (fun z => specCoord c (e.liftPoint z)) ((specArchLaw.prod ρ).prod α) :=
    ((specCoord_continuous c).comp e.liftPoint_continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [specMoment, reference, integral_map e.liftPoint_continuous.measurable.aemeasurable
    (specCoord_continuous c).aestronglyMeasurable, integral_prod _ hi, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∫ y, specCoord c (e.point z.1 z.2 y) ∂α) = _
  rw [e.integral_coord_base_of_eq α _ _ c m a q hq hc, AddCircle.toCircle_add,
    Circle.coe_mul, spec_toCircle_wave]

/-- Restoring the half-shift annihilates all nonzero integer frequencies. -/
theorem whole_moment (c : specCode) (m : ℤ) (a q : ℕ) (hq : 0 < q)
    (hc : specClass d c = specClass d (m • specOne + specRat a q)) :
    specMoment (e.full (specArchLaw.prod ρ) α) c =
      if m = 0 then
        (∫ r, (AddCircle.toCircle (specResidueHom r
          (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) ∂ρ)
      else 0 := by
  have ht : specCoord c (e.point (1/2) 0 0) = specWave ((1/2 : ℝ) * m) := by
    rw [e.coord_eq _ _ _ hc, e.coord_base _ _ _ m a q hq]
    simp only [specResidueHom_apply, AddSubgroup.coe_zero, Pi.zero_apply, add_zero,
      spec_toCircle_wave]
  rw [e.full_moment, e.reference_wave ρ α c m a q hq hc, ht, ← mul_assoc, specArchLaw_wave]
  split <;> simp

theorem whole_moment_ne_zero [α.IsAddHaarMeasure] (c : specCode)
    (h : specMoment (e.full (specArchLaw.prod ρ) α) c ≠ 0) :
    ∃ a q : ℕ, 0 < q ∧ specClass d c = specClass d (specRat a q) := by
  have hb : specClass d c ∈ specBase d hd := by
    by_contra hc
    exact h (e.full_away _ _ c hc)
  obtain ⟨m, a, q, hq, hc⟩ := mem_specBase.mp hb
  rw [e.whole_moment ρ α c m a q hq hc] at h
  have hm : m = 0 := by
    by_contra hne
    exact h (ite_eq_right hne)
  exact ⟨a, q, hq, by simpa only [hm, zero_smul, zero_add] using hc⟩

end specEmbedding
end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

/-- Pull a full-measure property from the base interval back to the grid
parameter on the real line. -/
theorem spec_arch_ae (P : ℝ → Prop)
    (h : ∀ᵐ x : Set.Icc (1/4 : ℝ) (3/4 : ℝ) ∂specArchLaw, P (x : ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (0 : ℝ) 140 → P (1/4 + t/1000) := by
  have h₁ : ∀ᵐ x ∂volume.restrict (Set.Icc (1/4 : ℝ) (3/4 : ℝ)), P x :=
    (ae_restrict_iff_subtype measurableSet_Icc).mpr h
  have hf : Measurable (fun t : ℝ => 1/4 + t/1000) := by fun_prop
  exact (ae_restrict_iff' measurableSet_Ioo).mp
    (ae_of_ae_map hf.aemeasurable (spec_arch_absolute.ae_le h₁))

variable {d : ℕ → specFrame} {hd : specSeq d}

theorem spec_arch_integrable (e : specEmbedding d hd) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure α] (g : specSpace → ℝ) (hg : Measurable g)
    (m : ℝ) (hb : ∀ t, 0 ≤ g t ∧ g t ≤ m) (t : ℝ) (r : specResidueGroup) :
    Integrable (fun y => g (e.point t r y)) α := by
  have hc : Continuous (fun y => e.point t r y) :=
    e.point_continuous.comp (f := fun y : ℕ → Solo => (t, r, y)) (by fun_prop)
  exact Integrable.of_mem_Icc 0 m (hg.comp hc.measurable).aemeasurable
    (ae_of_all α fun _ => hb _)

/-- Disintegrate the base mass bound in the residue coordinate and then
rescale the real coordinate for the grid. -/
theorem spec_arch_mass (e : specEmbedding d hd) (ρ : Measure specResidueGroup)
    [IsFiniteMeasure ρ] (α : Measure (ℕ → Solo)) (g : specSpace → ℝ) (l : ℝ)
    (h : ∀ᵐ x ∂(specArchLaw.prod ρ), 1-l ≤ ∫ y, g (e.liftPoint (x,y)) ∂α) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (0 : ℝ) 140 →
      ∀ᵐ r ∂ρ, 1-l ≤ ∫ y, g (e.point (1/4 + t/1000) r y) ∂α :=
  spec_arch_ae (fun s => ∀ᵐ r ∂ρ, 1-l ≤ ∫ y, g (e.point s r y) ∂α)
    (Measure.ae_ae_of_ae_prod h)

end BilateralAnchor
