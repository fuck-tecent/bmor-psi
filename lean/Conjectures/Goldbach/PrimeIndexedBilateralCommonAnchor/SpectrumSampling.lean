import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumRational
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumReference
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumApprox

namespace BilateralAnchor

variable (Q : ℕ) [NeZero Q]

private theorem specMod_exists (r : specResidueGroup) :
    ∃ u : ZMod Q, ZMod.toAddCircle u =
      specResidueHom r (((1 : ℚ) / Q : ℚ) : AddCircle (1 : ℚ)) := by
  let a : AddCircle (1 : ℚ) := (((1 : ℚ) / Q : ℚ) : AddCircle (1 : ℚ))
  have ha : Q • a = 0 := by
    unfold a
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne Q)), AddCircle.coe_period]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : Tone) = specResidueHom r a := QuotientAddGroup.mk_surjective _
  have hz : Q • (t : Tone) = 0 := by rw [ht, ← map_nsmul, ha, map_zero]
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨n, hn⟩ := hz
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
  refine ⟨n, ?_⟩
  rw [ZMod.toAddCircle_intCast, hn, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne Q))]
  exact ht

/-- Read off the residue class determined by evaluation at the rational frequency 1/Q. -/
noncomputable def specMod : specResidueGroup →+ ZMod Q :=
  AddMonoidHom.mk' (fun r => (specMod_exists Q r).choose) (by
    intro r s
    apply ZMod.toAddCircle_injective Q
    rw [(specMod_exists Q (r+s)).choose_spec, map_add,
      (specMod_exists Q r).choose_spec, (specMod_exists Q s).choose_spec]
    rfl)

theorem specMod_eval (r : specResidueGroup) :
    ZMod.toAddCircle (specMod Q r) =
      specResidueHom r (((1 : ℚ) / Q : ℚ) : AddCircle (1 : ℚ)) :=
  (specMod_exists Q r).choose_spec

@[simp] theorem specMod_integer (n : ℤ) : specMod Q (specInteger n) = n := by
  apply ZMod.toAddCircle_injective Q
  rw [specMod_eval, specInteger_apply, specRatTone_coe, ← AddCircle.coe_zsmul,
    zsmul_eq_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, ← mul_div_assoc,
    mul_one, ZMod.toAddCircle_intCast]

theorem specMod_surjective : Function.Surjective (specMod Q) := by
  intro u
  exact ⟨specInteger u.val, by rw [specMod_integer, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

theorem specMod_continuous : Continuous (specMod Q) := by
  have hc : Continuous (ZMod.toAddCircle : ZMod Q → Tone) := continuous_of_discreteTopology
  apply (hc.isClosedEmbedding (ZMod.toAddCircle_injective Q)).isInducing.continuous_iff.mpr
  simp only [Function.comp_def, specMod_eval]
  exact specResidueHom_continuous _

theorem specMod_eval_nat (r : specResidueGroup) (a : ℕ) :
    specResidueHom r (((a : ℚ) / Q : ℚ) : AddCircle (1 : ℚ)) =
      ZMod.toAddCircle (specMod Q r * (a : ZMod Q)) := by
  have ha : (((a : ℚ) / Q : ℚ) : AddCircle (1 : ℚ)) =
      a • (((1 : ℚ) / Q : ℚ) : AddCircle (1 : ℚ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [ha, map_nsmul, ← specMod_eval, ← map_nsmul, nsmul_eq_mul, mul_comm]

theorem specMod_char_nat (r : specResidueGroup) (a : ℕ) :
    (AddCircle.toCircle (specResidueHom r
      (((a : ℚ) / Q : ℚ) : AddCircle (1 : ℚ))) : ℂ) =
      ZMod.stdAddChar (specMod Q r * (a : ZMod Q)) := by
  rw [specMod_eval_nat]
  rfl

theorem specMod_char {Q : ℕ} [NeZero Q] (r : specResidueGroup) (a : ZMod Q) :
    (AddCircle.toCircle (specResidueHom r
      (((a.val : ℚ) / Q : ℚ) : AddCircle (1 : ℚ))) : ℂ) =
      ZMod.stdAddChar (specMod Q r * a) := by
  rw [specMod_char_nat, ZMod.natCast_zmod_val]

end BilateralAnchor

open Filter Topology

namespace BilateralAnchor

theorem specMod_compatible {Q R : ℕ} [NeZero Q] [NeZero R] (h : Q ∣ R)
    {x y : specResidueGroup} (he : specMod R x = specMod R y) :
    specMod Q x = specMod Q y := by
  have hr : (1 : ℚ) / Q = ((R / Q : ℕ) : ℚ) / R := by
    have hc : ((R / Q : ℕ) : ℚ) * Q = (R : ℚ) := by exact_mod_cast Nat.div_mul_cancel h
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne Q)) (Nat.cast_ne_zero.mpr (NeZero.ne R)),
      one_mul, hc]
  apply ZMod.toAddCircle_injective Q
  rw [specMod_eval, specMod_eval, hr, specMod_eval_nat, specMod_eval_nat, he]

theorem specMod_cast {Q R : ℕ} [NeZero Q] [NeZero R] (h : Q ∣ R)
    (r : specResidueGroup) : ZMod.castHom h (ZMod Q) (specMod R r) = specMod Q r := by
  let n : ℤ := (specMod R r).val
  have he : specMod R (specInteger n) = specMod R r := by
    rw [specMod_integer, show n = ((specMod R r).val : ℤ) from rfl,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← he, specMod_integer, map_intCast, ← specMod_integer Q n]
  exact specMod_compatible h he

theorem specMod_ext {x y : specResidueGroup}
    (h : ∀ (Q : ℕ) [NeZero Q], specMod Q x = specMod Q y) : x = y := by
  apply Subtype.ext
  funext u
  change specResidueHom x u = specResidueHom y u
  obtain ⟨a, q, hq, rfl⟩ := spec_rat_repr u
  let : NeZero q := ⟨hq.ne'⟩
  rw [specMod_eval_nat, specMod_eval_nat, h q]

instance specFactorial_neZero (k : ℕ) : NeZero k.factorial := ⟨k.factorial_pos.ne'⟩

theorem specInteger_eventually_mod (r : specResidueGroup) (Q : ℕ) [NeZero Q] :
    ∀ᶠ k : ℕ in atTop, specMod Q (specInteger ((specMod k.factorial r).val : ℤ)) =
      specMod Q r := by
  filter_upwards [eventually_ge_atTop Q] with k hk
  apply specMod_compatible (Nat.dvd_factorial (NeZero.pos Q) hk)
  rw [specMod_integer, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem specInteger_tendsto (r : specResidueGroup) :
    Tendsto (fun k : ℕ => specInteger ((specMod k.factorial r).val : ℤ)) atTop (𝓝 r) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro u
  obtain ⟨a, q, hq, rfl⟩ := spec_rat_repr u
  let : NeZero q := ⟨hq.ne'⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [specInteger_eventually_mod r q] with k hk
  change specResidueHom r (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) =
    specResidueHom (specInteger ((specMod k.factorial r).val : ℤ))
      (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ))
  rw [specMod_eval_nat, specMod_eval_nat, hk]

theorem specInteger_dense : DenseRange specInteger := by
  intro r
  exact mem_closure_of_tendsto (specInteger_tendsto r)
    (Eventually.of_forall fun _ => Set.mem_range_self _)

end BilateralAnchor

open Finset MeasureTheory

namespace BilateralAnchor

noncomputable def specMarginal (ρ : Measure specResidueGroup) (Q : ℕ) [NeZero Q]
    (x : ZMod Q) : ℝ := Q * ρ.real {r | specMod Q r = x}

theorem spec_marginal_nonneg (ρ : Measure specResidueGroup) (Q : ℕ) [NeZero Q]
    (x : ZMod Q) : 0 ≤ specMarginal ρ Q x :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem spec_marginal_average (ρ : Measure specResidueGroup) [IsFiniteMeasure ρ] (Q : ℕ)
    [NeZero Q] (f : ZMod Q → ℂ) :
    (∫ r, f (specMod Q r) ∂ρ) =
      (∑ x : ZMod Q, (specMarginal ρ Q x:ℂ) * f x) / (Q : ℂ) := by
  let E (x : ZMod Q) := {r | specMod Q r = x}
  have he (x : ZMod Q) : MeasurableSet (E x) :=
    isClosed_eq (specMod_continuous Q) continuous_const |>.measurableSet
  have hh (r : specResidueGroup) :
      f (specMod Q r) = ∑ x, (E x).indicator (fun _ => f x) r := by
    simp only [Set.indicator_apply,E,Set.mem_ofPred_eq,sum_ite_eq,mem_univ,ite_true]
  simp_rw [hh]
  rw [integral_finsetSum, Finset.sum_div]
  · refine sum_congr rfl fun x _ => ?_
    rw [integral_indicator (he x),setIntegral_const,Complex.real_smul]
    unfold E specMarginal
    rw [Complex.ofReal_mul,Complex.ofReal_natCast]
    have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
    field_simp
  · exact fun x _ => (integrable_const _).indicator (he x)

theorem spec_marginal_match (ρ : Measure specResidueGroup) [IsFiniteMeasure ρ]
    (Q : ℕ) [NeZero Q] : specResidueMatch ρ (specMarginal ρ Q) := by
  intro a
  simp only [specMod_char]
  exact spec_marginal_average ρ Q (fun x => ZMod.stdAddChar (x*a))

end BilateralAnchor

open Finset MeasureTheory
namespace BilateralAnchor

variable {Q : ℕ} [NeZero Q] (f h : ZMod Q → ℝ) (P : ℕ)

/-- The finite sampling measure on residue pairs, with the same normalization as specSample. -/
noncomputable def specSampleMeasure : Measure (specResidueGroup × specResidueGroup) :=
  ∑ r : ZMod Q, ∑ s : ZMod Q,
    ENNReal.ofReal (f (r-6*s) * f (r+6*s) * h r * specRough P s / (Q:ℝ)^2) •
      Measure.dirac (specInteger r.val, specInteger s.val)

instance specSampleMeasure_finite : IsFiniteMeasure (specSampleMeasure f h P) := by
  have : ∀ r s : ZMod Q, IsFiniteMeasure
      (ENNReal.ofReal (f (r-6*s) * f (r+6*s) * h r * specRough P s / (Q:ℝ)^2) •
        Measure.dirac (specInteger r.val, specInteger s.val)) :=
    fun r s => (Measure.dirac _).smul_finite ENNReal.ofReal_ne_top
  have : ∀ r : ZMod Q, IsFiniteMeasure (∑ s : ZMod Q,
      ENNReal.ofReal (f (r-6*s) * f (r+6*s) * h r * specRough P s / (Q:ℝ)^2) •
        Measure.dirac (specInteger r.val, specInteger s.val)) := by
    intro r
    infer_instance
  unfold specSampleMeasure
  infer_instance

omit [NeZero Q] in
theorem specRough_nonneg (P : ℕ) (s : ZMod Q) : 0 ≤ specRough P s := by
  have hn : 0 ≤ atomNorm (atomPrimes P) :=
    zero_le_one.trans (atomNorm_one _ fun _ hp => (mem_atomPrimes.mp hp).1)
  have he : scaleM P = atomNorm (atomPrimes P) := by
    rw [atomPrimes_eq_primesTo, Nat.floor_natCast]
    rfl
  unfold specRough roughWeight
  split
  · exact he.symm ▸ hn
  · exact le_rfl

local instance samplePairSingleton : MeasurableSingletonClass (specResidueGroup × specResidueGroup) := by
  have : BorelSpace specResidueGroup := by infer_instance
  have : MeasurableSingletonClass specResidueGroup := by infer_instance
  infer_instance

theorem specSampleMeasure_integrable (B : specResidueGroup → specResidueGroup → ℂ) :
    Integrable (fun p => B p.1 p.2) (specSampleMeasure f h P) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

variable (hf : ∀ n, 0 ≤ f n) (hh : ∀ n, 0 ≤ h n)
include hf hh

omit [NeZero Q] in
private theorem specSample_weight_nonneg (r s : ZMod Q) :
    0 ≤ f (r-6*s) * f (r+6*s) * h r * specRough P s / (Q:ℝ)^2 :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf _) (hf _)) (hh _))
    (specRough_nonneg _ _)) (sq_nonneg _)

theorem specSampleMeasure_integral (B : specResidueGroup → specResidueGroup → ℂ) :
    (∫ p, B p.1 p.2 ∂specSampleMeasure f h P) = specSample f h P B := by
  rw [specSampleMeasure, specSample, integral_finsetSum_measure (fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), Finset.sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (specSample_weight_nonneg f h P hf hh r s), Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, div_mul_eq_mul_div]
  simp only [Complex.ofReal_mul]

theorem specSampleMeasure_mass :
    (specSampleMeasure f h P).real Set.univ =
      (∑ r : ZMod Q, ∑ s : ZMod Q, f (r-6*s) * f (r+6*s) * h r * specRough P s) /
        (Q:ℝ)^2 := by
  simp only [measureReal_def, specSampleMeasure, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr
    fun _ _ => ENNReal.ofReal_ne_top), Finset.sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), Finset.sum_div]
  exact sum_congr rfl fun s _ =>
    ENNReal.toReal_ofReal (specSample_weight_nonneg f h P hf hh r s)

end BilateralAnchor

open MeasureTheory
namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

theorem coord_scale_point (n : ℕ) (t : ℝ) (r : specResidueGroup) (x : ℕ → Solo) (c : specCode) :
    specCoord c (e.point (n • t) (n • r) (n • x)) = specCoord (n • c) (e.point t r x) := by
  induction n with
  | zero => simp only [zero_smul, e.coord_point_solo, map_zero, AddCircle.toCircle_zero,
      Circle.coe_one, e.coord_zero]
  | succ n ih =>
    simp only [succ_nsmul, e.coord_point_add, e.coord_add, ih]

theorem coord_neg_point (t : ℝ) (r : specResidueGroup) (x : ℕ → Solo) (c : specCode) :
    specCoord c (e.point (-t) (-r) (-x)) = specCoord (-c) (e.point t r x) := by
  apply mul_left_cancel₀ (show specCoord c (e.point t r x) ≠ 0 from norm_pos_iff.mp (by simp))
  rw [← e.coord_point_add, ← e.coord_add, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_neg_cancel,
    e.coord_zero, e.coord_point_solo, map_zero, AddCircle.toCircle_zero,
    Circle.coe_one]

/-- Split the three node characters into separate centre and step characters. -/
theorem node_product (t v : ℝ) (r s : specResidueGroup) (x y : ℕ → Solo)
    (a b c : specCode) :
    specCoord a (e.point (t-6*v) (r-(6:ℕ) • s) (x-(6:ℕ) • y)) *
      specCoord b (e.point (t+6*v) (r+(6:ℕ) • s) (x+(6:ℕ) • y)) *
      specCoord c (e.point t r x) =
    specCoord (a+b+c) (e.point t r x) * specCoord ((6:ℕ) • (b-a)) (e.point v s y) := by
  rw [show 6 * v = (6 : ℕ) • v by rw [nsmul_eq_mul, Nat.cast_ofNat],
    sub_eq_add_neg t, sub_eq_add_neg r, sub_eq_add_neg x, e.coord_point_add,
    e.coord_point_add, e.coord_neg_point, e.coord_scale_point, e.coord_scale_point,
    sub_eq_add_neg b, smul_add, e.coord_add, e.coord_add, e.coord_add]
  ring

theorem coord_solo_continuous (t : ℝ) (r : specResidueGroup) (c : specCode) :
    Continuous (fun y : ℕ → Solo => specCoord c (e.point t r y)) :=
  (specCoord_continuous c).comp
    (e.point_continuous.comp (f := fun y : ℕ → Solo => (t,r,y)) (by fun_prop))

variable (α : Measure (ℕ → Solo)) [IsFiniteMeasure α] (t v : ℝ) (r s : specResidueGroup)
  (a b c : specCode)

theorem node_product_integrable :
    Integrable (fun z : (ℕ → Solo) × (ℕ → Solo) =>
      specCoord a (e.point (t-6*v) (r-(6:ℕ) • s) (z.1-(6:ℕ) • z.2)) *
      specCoord b (e.point (t+6*v) (r+(6:ℕ) • s) (z.1+(6:ℕ) • z.2)) *
      specCoord c (e.point t r z.1)) (α.prod α) := by
  simp only [e.node_product]
  have hi (u : ℝ) (p : specResidueGroup) (w : specCode) :
      Integrable (fun x => specCoord w (e.point u p x)) α :=
    (e.coord_solo_continuous u p w).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (hi t r (a+b+c)).mul_prod (hi v s ((6:ℕ) • (b-a)))

theorem integral_node_product :
    (∫ z, specCoord a (e.point (t-6*v) (r-(6:ℕ) • s) (z.1-(6:ℕ) • z.2)) *
      specCoord b (e.point (t+6*v) (r+(6:ℕ) • s) (z.1+(6:ℕ) • z.2)) *
      specCoord c (e.point t r z.1) ∂α.prod α) =
    (∫ x, specCoord (a+b+c) (e.point t r x) ∂α) *
      (∫ y, specCoord ((6:ℕ) • (b-a)) (e.point v s y) ∂α) := by
  simp only [e.node_product]
  exact integral_prod_mul (fun x => specCoord (a+b+c) (e.point t r x))
    (fun y => specCoord ((6:ℕ) • (b-a)) (e.point v s y))

end BilateralAnchor.specEmbedding

open MeasureTheory

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

noncomputable def nodeValue (r s : specResidueGroup) (u v w : specSpace → ℂ)
    (t z : ℝ) (p : (ℕ → Solo) × (ℕ → Solo)) : ℂ :=
  u (e.point (t-6*z) (r-(6:ℕ) • s) (p.1-(6:ℕ) • p.2)) *
    v (e.point (t+6*z) (r+(6:ℕ) • s) (p.1+(6:ℕ) • p.2)) *
    w (e.point t r p.1)

noncomputable def nodeIntegral (α : Measure (ℕ → Solo)) (r s : specResidueGroup)
    (u v w : specSpace → ℂ) : ℂ :=
  ∫ t : ℝ in (1/4 : ℝ)..5/4, ∫ z : ℝ in (0 : ℝ)..1,
    (specTri z : ℂ) * (∫ p, e.nodeValue r s u v w t z p ∂α.prod α)

variable (α : Measure (ℕ → Solo)) [IsFiniteMeasure α] (r s : specResidueGroup)

theorem nodeIntegral_coord (a b c : specCode) :
    e.nodeIntegral α r s (specCoord a) (specCoord b) (specCoord c) =
      e.centerInt α r (a+b+c) * e.stepInt α s ((6:ℕ) • (b-a)) := by
  unfold nodeIntegral nodeValue centerInt stepInt
  simp_rw [e.integral_node_product α _ _ r s a b c,
    mul_left_comm (specTri _ : ℂ), intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]

variable {u v w : specSpace → ℂ}

theorem nodeValue_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun q : (ℝ × ℝ) × ((ℕ → Solo) × (ℕ → Solo)) =>
      e.nodeValue r s u v w q.1.1 q.1.2 q.2) := by
  let Y := (ℝ × ℝ) × ((ℕ → Solo) × (ℕ → Solo))
  have h₁ := e.point_continuous.comp (f := fun q : Y =>
    (q.1.1-6*q.1.2, r-(6:ℕ) • s, q.2.1-(6:ℕ) • q.2.2)) (by fun_prop)
  have h₂ := e.point_continuous.comp (f := fun q : Y =>
    (q.1.1+6*q.1.2, r+(6:ℕ) • s, q.2.1+(6:ℕ) • q.2.2)) (by fun_prop)
  have h₃ := e.point_continuous.comp (f := fun q : Y => (q.1.1, r, q.2.1)) (by fun_prop)
  exact ((hu.comp h₁).mul (hv.comp h₂)).mul (hw.comp h₃)

private theorem nodePairBorel : BorelSpace ((ℕ → Solo) × (ℕ → Solo)) := by
  have : BorelSpace (ℕ → Solo) := by infer_instance
  have : SecondCountableTopology (ℕ → Solo) := by infer_instance
  infer_instance

theorem nodeValue_integrable (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (t z : ℝ) : Integrable (e.nodeValue r s u v w t z) (α.prod α) := by
  have := nodePairBorel
  have hc : Continuous (e.nodeValue r s u v w t z) :=
    Continuous.uncurry_left (f := fun q : ℝ × ℝ => e.nodeValue r s u v w q.1 q.2)
      (t,z) (e.nodeValue_continuous r s hu hv hw)
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem node_inner_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun q : ℝ × ℝ => ∫ p, e.nodeValue r s u v w q.1 q.2 p ∂α.prod α) := by
  have := nodePairBorel
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := α.prod α)
      (f := fun q : ℝ × ℝ => e.nodeValue r s u v w q.1 q.2)
      (e.nodeValue_continuous r s hu hv hw) isCompact_univ)

theorem node_weighted_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun q : ℝ × ℝ => (specTri q.2 : ℂ) *
      (∫ p, e.nodeValue r s u v w q.1 q.2 p ∂α.prod α)) :=
  (Complex.continuous_ofReal.comp (specTri_continuous.comp continuous_snd)).mul
    (e.node_inner_continuous α r s hu hv hw)

theorem node_middle_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t : ℝ => ∫ z : ℝ in (0 : ℝ)..1,
      (specTri z : ℂ) * (∫ p, e.nodeValue r s u v w t z p ∂α.prod α)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t z : ℝ => (specTri z : ℂ) * (∫ p, e.nodeValue r s u v w t z p ∂α.prod α))
    (e.node_weighted_continuous α r s hu hv hw) 0 1

end BilateralAnchor.specEmbedding

open MeasureTheory

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (α : Measure (ℕ → Solo)) [IsFiniteMeasure α] {u v w : specSpace → ℂ}

/-- The three node functions averaged only over the two solenoid variables. -/
noncomputable def nodeTriple (u v w : specSpace → ℂ) (q : ℝ × ℝ)
    (r : specResidueGroup × specResidueGroup) : ℂ :=
  ∫ p, e.nodeValue r.1 r.2 u v w q.1 q.2 p ∂α.prod α

theorem nodeValue_joint (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p : ((ℝ × ℝ) × (specResidueGroup × specResidueGroup)) ×
        ((ℕ → Solo) × (ℕ → Solo)) =>
      e.nodeValue p.1.2.1 p.1.2.2 u v w p.1.1.1 p.1.1.2 p.2) := by
  let Y := ((ℝ × ℝ) × (specResidueGroup × specResidueGroup)) × ((ℕ → Solo) × (ℕ → Solo))
  have h₁ := e.point_continuous.comp (f := fun p : Y =>
    (p.1.1.1 - 6 * p.1.1.2, p.1.2.1 - (6:ℕ) • p.1.2.2, p.2.1 - (6:ℕ) • p.2.2))
      (by fun_prop)
  have h₂ := e.point_continuous.comp (f := fun p : Y =>
    (p.1.1.1 + 6 * p.1.1.2, p.1.2.1 + (6:ℕ) • p.1.2.2, p.2.1 + (6:ℕ) • p.2.2))
      (by fun_prop)
  have h₃ := e.point_continuous.comp (f := fun p : Y => (p.1.1.1, p.1.2.1, p.2.1))
    (by fun_prop)
  exact ((hu.comp h₁).mul (hv.comp h₂)).mul (hw.comp h₃)

theorem nodeTriple_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (e.nodeTriple α u v w).uncurry := by
  have : BorelSpace (ℕ → Solo) := by infer_instance
  have : SecondCountableTopology (ℕ → Solo) := by infer_instance
  have : BorelSpace ((ℕ → Solo) × (ℕ → Solo)) := by infer_instance
  have hc := continuous_parametric_integral_of_continuous (μ := α.prod α)
    (f := fun z : (ℝ × ℝ) × (specResidueGroup × specResidueGroup) =>
      e.nodeValue z.2.1 z.2.2 u v w z.1.1 z.1.2) (e.nodeValue_joint hu hv hw) isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

theorem nodeIntegral_continuous (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun z : specResidueGroup × specResidueGroup =>
      e.nodeIntegral α z.1 z.2 u v w) := by
  let Y := specResidueGroup × specResidueGroup
  let F (p : Y × ℝ) (s : ℝ) := (specTri s : ℂ) * e.nodeTriple α u v w (p.2, s) p.1
  have hf : Continuous F.uncurry :=
    (Complex.continuous_ofReal.comp (specTri_continuous.comp continuous_snd)).mul
      ((e.nodeTriple_continuous α hu hv hw).comp
        (f := fun p : (Y × ℝ) × ℝ => ((p.1.2, p.2), p.1.1)) (by fun_prop))
  have hi : Continuous (fun p : Y × ℝ => ∫ s : ℝ in (0 : ℝ)..1, F p s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z : Y => fun t : ℝ => ∫ s : ℝ in (0 : ℝ)..1, F (z,t) s) hi (1/4) (5/4)

end BilateralAnchor.specEmbedding

open MeasureTheory Finset

namespace BilateralAnchor.specEmbedding

private theorem node_interval_sum {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (x y : ℝ) (F : ι → ℝ → ℂ) (h : ∀ i, Continuous (F i)) :
    (∫ t in x..y, ∑ i ∈ I, a i * F i t) = ∑ i ∈ I, a i * (∫ t in x..y, F i t) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i t => a i * F i t)
    (fun i _ => (continuous_const.mul (h i)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (α : Measure (ℕ → Solo)) [IsFiniteMeasure α] (r s : specResidueGroup)

private theorem node_integral_sum {ι P : Type*} [MeasurableSpace P] (μ : Measure P)
    (I : Finset ι) (a : ι → ℂ) (F : ι → ℝ → ℝ → P → ℂ) (f : ℝ → ℝ → P → ℂ)
    (he : ∀ t z p, f t z p = ∑ i ∈ I, a i * F i t z p)
    (hF : ∀ i t z, Integrable (F i t z) μ)
    (hG : ∀ i t, Continuous (fun z => (specTri z : ℂ) * (∫ p, F i t z p ∂μ)))
    (hH : ∀ i, Continuous (fun t => ∫ z in (0 : ℝ)..1,
      (specTri z : ℂ) * (∫ p, F i t z p ∂μ))) :
    (∫ t in (1/4 : ℝ)..5/4, ∫ z in (0 : ℝ)..1, (specTri z : ℂ) * (∫ p, f t z p ∂μ)) =
      ∑ i ∈ I, a i * (∫ t in (1/4 : ℝ)..5/4, ∫ z in (0 : ℝ)..1,
        (specTri z : ℂ) * (∫ p, F i t z p ∂μ)) := by
  let G (i : ι) (t z : ℝ) := (specTri z : ℂ) * (∫ p, F i t z p ∂μ)
  let H (i : ι) (t : ℝ) := ∫ z in (0 : ℝ)..1, G i t z
  have h₁ (t z : ℝ) : (specTri z : ℂ) * (∫ p, f t z p ∂μ) =
      ∑ i ∈ I, a i * G i t z := by
    have h₀ : (∫ p, f t z p ∂μ) = ∑ i ∈ I, a i * (∫ p, F i t z p ∂μ) := by
      simp_rw [he]
      rw [integral_finsetSum I (f := fun i p => a i * F i t z p)
        (fun i _ => (hF i t z).const_mul _)]
      simp_rw [integral_const_mul]
    rw [h₀, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h₂ (t : ℝ) : (∫ z in (0 : ℝ)..1, (specTri z : ℂ) *
      (∫ p, f t z p ∂μ)) = ∑ i ∈ I, a i * H i t := by
    refine Eq.trans ?_ (node_interval_sum I a 0 1 (fun i => G i t) (fun i => hG i t))
    exact intervalIntegral.integral_congr (fun z _ => h₁ t z)
  refine Eq.trans ?_ (node_interval_sum I a (1/4) (5/4) H hH)
  exact intervalIntegral.integral_congr (fun t _ => h₂ t)

private theorem nodeIntegral_sum {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (u v w : ι → specSpace → ℂ) (hu : ∀ i, Continuous (u i))
    (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i))
    (U V W : specSpace → ℂ)
    (he : ∀ t z p, e.nodeValue r s U V W t z p =
      ∑ i ∈ I, a i * e.nodeValue r s (u i) (v i) (w i) t z p) :
    e.nodeIntegral α r s U V W =
      ∑ i ∈ I, a i * e.nodeIntegral α r s (u i) (v i) (w i) := by
  refine node_integral_sum (α.prod α) I a (fun i => e.nodeValue r s (u i) (v i) (w i))
    (e.nodeValue r s U V W) he ?_ ?_ ?_
  · exact fun i => e.nodeValue_integrable α r s (hu i) (hv i) (hw i)
  · intro i t
    exact Continuous.uncurry_left (f := fun t z => (specTri z : ℂ) *
      (∫ p, e.nodeValue r s (u i) (v i) (w i) t z p ∂α.prod α)) t
      (e.node_weighted_continuous α r s (hu i) (hv i) (hw i))
  · exact fun i => e.node_middle_continuous α r s (hu i) (hv i) (hw i)

/-- Expand all three finite spectra inside the iterated node integral. -/
theorem nodeIntegral_poly (S T U : Finset specCode) (b c f : specCode → ℂ) :
    e.nodeIntegral α r s (specPolynomial S b) (specPolynomial T c) (specPolynomial U f) =
      ∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ U, (b i * c j * f k) *
        e.nodeIntegral α r s (specCoord i) (specCoord j) (specCoord k) := by
  rw [e.nodeIntegral_sum α r s (S ×ˢ (T ×ˢ U)) (fun p => b p.1 * c p.2.1 * f p.2.2)
    (fun p => specCoord p.1) (fun p => specCoord p.2.1) (fun p => specCoord p.2.2)
    (fun _ => specCoord_continuous _) (fun _ => specCoord_continuous _)
    (fun _ => specCoord_continuous _) _ _ _ ?_]
  · simp only [sum_product]
  · intro t z p
    simp only [nodeValue, specPolynomial, sum_product]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring

end BilateralAnchor.specEmbedding

open Finset Filter Topology MeasureTheory

namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {A : specData d}

theorem specEmbedding.sample_limit (e : specEmbedding d hd) (hs : specStable d)
    (ha : specRepresents d A) (P : ℕ)
    (ρ ξ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (Q : ℕ → ℕ) [∀ n, NeZero (Q n)] (hQ : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop, q ∣ Q n)
    (f h : ∀ n, ZMod (Q n) → ℝ)
    (hf : ∀ᶠ n in atTop, specResidueMatch ρ (f n))
    (hh : ∀ᶠ n in atTop, specResidueMatch ξ (h n))
    (a b c : specCode)
    (h₁ : Summable fun i => ‖e.tone ρ α a i‖ ^ 3)
    (h₂ : Summable fun i => ‖e.tone ρ α b i‖ ^ 3)
    (h₃ : Summable fun i => ‖e.tone ξ α c i‖ ^ 3) :
    Tendsto (fun n => specSample (f n) (h n) P (fun r s =>
      e.nodeIntegral α r s (specCoord a) (specCoord b) (specCoord c))) atTop
      (𝓝 (specSeries (e.tone ρ α a) (e.tone ρ α b) (e.tone ξ α c) (A (.inr P)))) := by
  simp only [e.nodeIntegral_coord]
  refine (specChannel_limit e ρ ξ α hs ha P a b c h₁ h₂ h₃ Q hQ).congr' ?_
  exact (e.sample_exact α ρ ξ hs ha P a b c Q hQ f h hf hh).mono fun _ h' => h'.symm

variable {Q : ℕ} [NeZero Q] (f h : ZMod Q → ℝ) (P : ℕ)

theorem specSample_sum {ι : Type} (S : Finset ι) (B : ι → specResidueGroup → specResidueGroup → ℂ) :
    specSample f h P (fun r s => ∑ i ∈ S, B i r s) =
      ∑ i ∈ S, specSample f h P (B i) := by
  unfold specSample
  simp only [mul_sum]
  rw [← sum_div]
  apply congrArg (fun z : ℂ => z / (Q:ℂ)^2)
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => sum_comm

theorem specSample_mul (z : ℂ) (B : specResidueGroup → specResidueGroup → ℂ) :
    specSample f h P (fun r s => z * B r s) = z * specSample f h P B := by
  rw [specSample,specSample,← mul_div_assoc]
  simp only [mul_sum]
  apply congrArg (fun w : ℂ => w / (Q:ℂ)^2)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {A : specData d}

theorem specEmbedding.sample_polynomial (e : specEmbedding d hd) (hs : specStable d)
    (ha : specRepresents d A) (P : ℕ)
    (ρ ξ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (Q : ℕ → ℕ) [∀ n, NeZero (Q n)] (hQ : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop, q ∣ Q n)
    (f h : ∀ n, ZMod (Q n) → ℝ)
    (hf : ∀ᶠ n in atTop, specResidueMatch ρ (f n))
    (hh : ∀ᶠ n in atTop, specResidueMatch ξ (h n))
    (hρ : ∀ a, Summable fun i => ‖e.tone ρ α a i‖ ^ 3)
    (hξ : ∀ a, Summable fun i => ‖e.tone ξ α a i‖ ^ 3)
    (S T U : Finset specCode) (a b c : specCode → ℂ) :
    Tendsto (fun n => specSample (f n) (h n) P (fun r s =>
      e.nodeIntegral α r s (specPolynomial S a) (specPolynomial T b) (specPolynomial U c)))
      atTop (𝓝 (specSeries (specTest d (e.full (specArchLaw.prod ρ) α) (specPolynomial S a))
        (specTest d (e.full (specArchLaw.prod ρ) α) (specPolynomial T b))
        (specTest d (e.full (specArchLaw.prod ξ) α) (specPolynomial U c)) (A (.inr P)))) := by
  have hK := (spec_gate_sum_limits hs hd P (A := A (.inr P)) (ha (.inr P))).1
  rw [e.series_poly hs ρ ξ α _ hK hρ hξ S T U a b c]
  have he (n : ℕ) :
      specSample (f n) (h n) P (fun r s => e.nodeIntegral α r s
        (specPolynomial S a) (specPolynomial T b) (specPolynomial U c)) =
        ∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ U, (a i * b j * c k) *
          specSample (f n) (h n) P (fun r s =>
            e.nodeIntegral α r s (specCoord i) (specCoord j) (specCoord k)) := by
    simp only [e.nodeIntegral_poly]
    let V (i j k : specCode) (r s : specResidueGroup) :=
      (a i * b j * c k) * e.nodeIntegral α r s (specCoord i) (specCoord j) (specCoord k)
    rw [specSample_sum _ _ _ S (fun i r s => ∑ j ∈ T, ∑ k ∈ U, V i j k r s)]
    refine sum_congr rfl fun i _ => ?_
    rw [specSample_sum _ _ _ T (fun j r s => ∑ k ∈ U, V i j k r s)]
    refine sum_congr rfl fun j _ => ?_
    rw [specSample_sum _ _ _ U (V i j)]
    exact sum_congr rfl fun k _ => specSample_mul _ _ _ _ (fun r s =>
      e.nodeIntegral α r s (specCoord i) (specCoord j) (specCoord k))
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => (e.sample_limit hs ha P ρ ξ α Q hQ f h hf hh
      i j k (hρ i) (hρ j) (hξ k)).const_mul _

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

abbrev specPair := specResidueGroup × specResidueGroup

noncomputable def specJoint (ρ ξ : Measure specResidueGroup) (P n : ℕ) : Measure specPair :=
  specSampleMeasure (specMarginal ρ n.factorial) (specMarginal ξ n.factorial) P

instance specJoint_finite (ρ ξ : Measure specResidueGroup) (P n : ℕ) :
    IsFiniteMeasure (specJoint ρ ξ P n) := by unfold specJoint; infer_instance

def specCluster (ρ ξ : Measure specResidueGroup) (P : ℕ) (τ : Measure specPair) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ u : specPair → ℂ, Continuous u →
    Tendsto (fun n => ∫ r, u r ∂specJoint ρ ξ P (σ n)) atTop (𝓝 (∫ r, u r ∂τ))

theorem specCluster.exists_of_bound (ρ ξ : Measure specResidueGroup) (P : ℕ)
    (C : ℝ) (h : ∀ᶠ n : ℕ in atTop, (specJoint ρ ξ P n).real Set.univ ≤ C) :
    ∃ τ : Measure specPair, IsFiniteMeasure τ ∧ specCluster ρ ξ P τ := by
  obtain ⟨σ,τ,hσ,hτ,ht⟩ := spec_measure_seq (specJoint ρ ξ P) C h
  exact ⟨τ,hτ,σ,hσ,ht⟩

variable {d : ℕ → specFrame} {hd : specSeq d} {A : specData d}

/-- Every weak limit of the common finite residue model gives the same
trilinear form on polynomial tests. -/
theorem specEmbedding.polynomial_integral (e : specEmbedding d hd) (hs : specStable d)
    (ha : specRepresents d A) (P : ℕ)
    (ρ ξ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (τ : Measure specPair) (hτ : specCluster ρ ξ P τ)
    (hρ : ∀ a, Summable fun i => ‖e.tone ρ α a i‖ ^ 3)
    (hξ : ∀ a, Summable fun i => ‖e.tone ξ α a i‖ ^ 3)
    (S T U : Finset specCode) (a b c : specCode → ℂ) :
    (∫ p, e.nodeIntegral α p.1 p.2 (specPolynomial S a) (specPolynomial T b)
      (specPolynomial U c) ∂τ) =
      specSeries (specTest d (e.full (specArchLaw.prod ρ) α) (specPolynomial S a))
        (specTest d (e.full (specArchLaw.prod ρ) α) (specPolynomial T b))
        (specTest d (e.full (specArchLaw.prod ξ) α) (specPolynomial U c)) (A (.inr P)) := by
  obtain ⟨σ,hσ,ht⟩ := hτ
  have hQ (q : ℕ) (hq : 0 < q) : ∀ᶠ n : ℕ in atTop, q ∣ n.factorial :=
    (eventually_ge_atTop q).mono fun n hn => Nat.dvd_factorial hq hn
  have hu := e.sample_polynomial hs ha P ρ ξ α Nat.factorial hQ
    (fun n => specMarginal ρ n.factorial) (fun n => specMarginal ξ n.factorial)
    (Eventually.of_forall fun n => spec_marginal_match ρ _)
    (Eventually.of_forall fun n => spec_marginal_match ξ _) hρ hξ S T U a b c
  have hv := ht _ (e.nodeIntegral_continuous α (specPolynomial_continuous S a)
    (specPolynomial_continuous T b) (specPolynomial_continuous U c))
  refine tendsto_nhds_unique (hv.congr' ?_) (hu.comp hσ.tendsto_atTop)
  exact Eventually.of_forall fun n => specSampleMeasure_integral _ _ P
    (spec_marginal_nonneg ρ _) (spec_marginal_nonneg ξ _)
    (fun r s => e.nodeIntegral α r s (specPolynomial S a) (specPolynomial T b) (specPolynomial U c))

end BilateralAnchor
