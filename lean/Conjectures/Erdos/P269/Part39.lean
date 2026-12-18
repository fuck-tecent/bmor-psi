import Conjectures.Erdos.P269.Part38
noncomputable section
/- Inlined local module StepProduct. -/
section




/-! Products of one-sided step functions have finite exact jump packets. -/

namespace Erdos269Proof

noncomputable def strictStep (k t : ℝ) : ℝ :=
  if k < t then 1 else 0

theorem strictStep_mul (k u t : ℝ) : strictStep k t * strictStep u t = strictStep (max k u) t := by
  by_cases hk : k < t <;> by_cases hu : u < t <;> simp [strictStep, max_lt_iff, hk, hu]

noncomputable def stepPacketValue (jumps : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (jumps.map fun p => p.2 * strictStep p.1 t).sum

noncomputable def stepProductJumps : List (ℝ × ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (k, left, right) :: tail =>
    let base := (tail.map fun p => p.2.1).prod
    let prior := stepProductJumps tail
    (k, (right - left) * base) ::
      (prior.map (fun p => (p.1, left * p.2)) ++
        prior.map fun p => (max k p.1, (right - left) * p.2))

private theorem stepPacketValue_scaled (jumps : List (ℝ × ℝ)) (c t : ℝ) :
    stepPacketValue (jumps.map (fun p => (p.1, c * p.2))) t = c * stepPacketValue jumps t := by
  induction jumps with
  | nil => simp [stepPacketValue]
  | cons p jumps ih =>
    simp only [stepPacketValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem stepPacketValue_scaled_after (jumps : List (ℝ × ℝ)) (k c t : ℝ) :
    stepPacketValue (jumps.map (fun p => (max k p.1, c * p.2))) t =
      c * strictStep k t * stepPacketValue jumps t := by
  induction jumps with
  | nil => simp [stepPacketValue]
  | cons p jumps ih =>
    simp only [stepPacketValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← strictStep_mul]
    ring

theorem stepProduct_eq_packet (steps : List (ℝ × ℝ × ℝ)) (t : ℝ) :
    (steps.map (fun p => p.2.1 + (p.2.2 - p.2.1) * strictStep p.1 t)).prod =
      (steps.map (fun p => p.2.1)).prod + stepPacketValue (stepProductJumps steps) t := by
  induction steps with
  | nil => simp [stepPacketValue, stepProductJumps]
  | cons p steps ih =>
    obtain ⟨k, left, right⟩ := p
    simp only [List.map_cons, List.prod_cons, stepProductJumps]
    rw [ih]
    have happ (l r : List (ℝ × ℝ)) :
        stepPacketValue (l ++ r) t = stepPacketValue l t + stepPacketValue r t := by
      simp only [stepPacketValue, List.map_append, List.sum_append]
    have hcons (p : ℝ × ℝ) (l : List (ℝ × ℝ)) :
        stepPacketValue (p :: l) t = p.2 * strictStep p.1 t + stepPacketValue l t := rfl
    rw [hcons, happ, stepPacketValue_scaled, stepPacketValue_scaled_after]
    ring

private theorem stepPacketValue_eq_sum_after (jumps : List (ℝ × ℝ)) {t : ℝ}
    (h : ∀ p ∈ jumps, p.1 < t) : stepPacketValue jumps t = (jumps.map Prod.snd).sum := by
  unfold stepPacketValue
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [strictStep, h p hp]

theorem stepProductJumps_sum (steps : List (ℝ × ℝ × ℝ)) :
    ((stepProductJumps steps).map Prod.snd).sum =
      (steps.map (fun p => p.2.2)).prod - (steps.map (fun p => p.2.1)).prod := by
  have hbound (l : List ℝ) : ∃ t : ℝ, ∀ x ∈ l, x < t := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨max (a + 1) t, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (lt_add_of_pos_right x zero_lt_one).trans_le (le_max_left _ _)
      · exact (ht _ hx).trans_le (le_max_right _ _)
  let keys := steps.map Prod.fst ++ (stepProductJumps steps).map Prod.fst
  obtain ⟨t, ht⟩ := hbound keys
  have hstep (p : ℝ × ℝ × ℝ) (hp : p ∈ steps) : p.1 < t :=
    ht _ (by simp [keys, List.mem_map.mpr ⟨p, hp, rfl⟩])
  have hjump (p : ℝ × ℝ) (hp : p ∈ stepProductJumps steps) : p.1 < t :=
    ht _ (by simp [keys, List.mem_map.mpr ⟨p, hp, rfl⟩])
  have hmap : steps.map (fun p => p.2.1 + (p.2.2 - p.2.1) * strictStep p.1 t) =
      steps.map (fun p => p.2.2) := by
    apply List.map_congr_left
    intro p hp
    simp [strictStep, hstep p hp]
  have h := stepProduct_eq_packet steps t
  rw [hmap, stepPacketValue_eq_sum_after _ hjump] at h
  rw [h]
  ring

end Erdos269Proof

end

/- Inlined local module SignFiberDerivative. -/
section



/-! The directional derivative of a sign product, with its projected total jump. -/

namespace Erdos269Proof

open MeasureTheory Set

private theorem strictStep_mul_eq_indicator (g : ℝ → ℝ) (k : ℝ) :
    (fun t => strictStep k t * g t) = (Ioi k).indicator g := by
  funext t
  by_cases ht : k < t <;> simp [strictStep, ht]

private theorem stepPacketValue_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (jumps : List (ℝ × ℝ)) :
    Integrable (fun t => stepPacketValue jumps t * deriv f t) ∧
      (∫ t, stepPacketValue jumps t * deriv f t) = -(jumps.map fun p => p.2 * f p.1).sum := by
  have hD : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  induction jumps with
  | nil => simp [stepPacketValue]
  | cons p tail ih =>
    have hsplit (t : ℝ) : stepPacketValue (p :: tail) t * deriv f t =
        p.2 * (strictStep p.1 t * deriv f t) + stepPacketValue tail t * deriv f t := by
      simp only [stepPacketValue, List.map_cons, List.sum_cons, add_mul, mul_assoc]
    simp_rw [hsplit]
    have hI : Integrable (fun t => strictStep p.1 t * deriv f t) := by
      rw [strictStep_mul_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
      exact hD.integrableOn
    refine ⟨(hI.const_mul p.2).add ih.1, ?_⟩
    rw [integral_add (hI.const_mul p.2) ih.1, integral_const_mul,
      strictStep_mul_eq_indicator, integral_indicator measurableSet_Ioi,
      hc.integral_Ioi_deriv_eq hf, ih.2]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem integral_stepProduct_neg_deriv (steps : List (ℝ × ℝ × ℝ)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    -(∫ t, (steps.map (fun p => p.2.1 + (p.2.2 - p.2.1) * strictStep p.1 t)).prod * deriv f t) =
      ((stepProductJumps steps).map fun p => p.2 * f p.1).sum := by
  have hD : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hJ := stepPacketValue_deriv hf hc (stepProductJumps steps)
  simp_rw [stepProduct_eq_packet, add_mul]
  rw [integral_add (hD.const_mul _) hJ.1, integral_const_mul,
    integral_deriv_compact_support_eq_zero hf hc, mul_zero, zero_add, hJ.2, neg_neg]

noncomputable def affineSignStep (p a b : ℝ) : ℝ × ℝ × ℝ :=
  (-b / a, if a < 0 ∨ (a = 0 ∧ 0 < b) then p else 1,
    if 0 < a ∨ (a = 0 ∧ 0 < b) then p else 1)

theorem affineSignStep_eq (p a b t : ℝ) (h : a = 0 ∨ t ≠ -b / a) :
    (if 0 < a * t + b then p else 1) =
      (affineSignStep p a b).2.1 +
        ((affineSignStep p a b).2.2 - (affineSignStep p a b).2.1) * strictStep (-b / a) t := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hne : a ≠ 0 := ne_of_lt ha
    have ht := h.resolve_left hne
    have hid : a * (t - -b / a) = a * t + b := by field_simp; ring
    by_cases hlt : -b / a < t
    · have hval : ¬0 < a * t + b :=
        not_lt_of_ge ((hid ▸ mul_neg_of_neg_of_pos ha (sub_pos.mpr hlt)).le)
      simp [affineSignStep, strictStep, ha, hne, not_lt_of_ge ha.le, hlt, hval]
    · have hgt : t < -b / a := lt_of_le_of_ne (le_of_not_gt hlt) ht
      have hval : 0 < a * t + b := hid ▸ mul_pos_of_neg_of_neg ha (sub_neg.mpr hgt)
      simp [affineSignStep, strictStep, ha, hne, not_lt_of_ge ha.le, hlt, hval]
  · simp [affineSignStep]
  · have hne : a ≠ 0 := ne_of_gt ha
    have hid : a * (t - -b / a) = a * t + b := by field_simp; ring
    by_cases hlt : -b / a < t
    · have hval : 0 < a * t + b := hid ▸ mul_pos ha (sub_pos.mpr hlt)
      simp [affineSignStep, strictStep, ha, hne, not_lt_of_ge ha.le, hlt, hval]
    · have hval : ¬0 < a * t + b :=
        not_lt_of_ge (hid ▸ mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt hlt)))
      simp [affineSignStep, strictStep, ha, hne, not_lt_of_ge ha.le, hlt, hval]

noncomputable def affineSignJumps {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) :
    List (ℝ × ℝ) :=
  stepProductJumps (s.toList.map fun i => affineSignStep (p i) (a i) (b i))

theorem integral_affineSign_neg_deriv {ι : Type*} (s : Finset ι) (p a b : ι → ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    -(∫ t, (∏ i ∈ s, if 0 < a i * t + b i then p i else 1) * deriv f t) =
      ((affineSignJumps s p a b).map fun q => q.2 * f q.1).sum := by
  classical
  let knot : ι → ℝ := fun i => -b i / a i
  have havoid : ∀ᵐ t : ℝ ∂volume, t ∉ s.image knot := by
    rw [ae_iff]
    simp only [not_not]
    exact (s.image knot).finite_toSet.measure_zero volume
  have hprod : ∀ᵐ t : ℝ ∂volume,
      (∏ i ∈ s, if 0 < a i * t + b i then p i else 1) =
        ((s.toList.map (fun i => affineSignStep (p i) (a i) (b i))).map
          (fun q => q.2.1 + (q.2.2 - q.2.1) * strictStep q.1 t)).prod := by
    filter_upwards [havoid] with t ht
    simp only [List.map_map, Function.comp_def, Finset.prod_map_toList]
    apply Finset.prod_congr rfl
    intro i hi
    have hne : t ≠ knot i := fun he => ht (Finset.mem_image.mpr ⟨i, hi, he.symm⟩)
    exact affineSignStep_eq _ _ _ _ (Or.inr hne)
  rw [integral_congr_ae (hprod.mono fun t ht => congrArg (fun z => z * deriv f t) ht)]
  exact integral_stepProduct_neg_deriv _ hf hc

theorem affineSignJumps_sum {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) :
    ((affineSignJumps s p a b).map Prod.snd).sum =
      (∏ i ∈ s, if 0 < a i ∨ (a i = 0 ∧ 0 < b i) then p i else 1) -
      (∏ i ∈ s, if a i < 0 ∨ (a i = 0 ∧ 0 < b i) then p i else 1) := by
  rw [affineSignJumps, stepProductJumps_sum]
  simp only [List.map_map, Function.comp_def, Finset.prod_map_toList, affineSignStep]

end Erdos269Proof

end

/- Inlined local module SignFiberProjection. -/
section


/-! Exact sign-product wall jumps on transverse fibers and their projected sum. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem affineSignJumps_sum_factor {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) :
    ((affineSignJumps s p a b).map Prod.snd).sum =
      ((∏ i ∈ s, if 0 < a i then p i else 1) - (∏ i ∈ s, if a i < 0 then p i else 1)) *
      (∏ i ∈ s, if a i = 0 ∧ 0 < b i then p i else 1) := by
  rw [affineSignJumps_sum, sub_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro i hi
  · by_cases h : a i = 0 <;> by_cases ha : 0 < a i <;> simp [h, ha]
  · by_cases h : a i = 0 <;> by_cases ha : a i < 0 <;> simp [h, ha]

noncomputable def verticalSignProduct {ι E : Type*} (s : Finset ι)
    (prime slope : ι → ℝ) (intercept : E → ι → ℝ) (x : E × ℝ) : ℝ :=
  ∏ i ∈ s, if 0 < slope i * x.2 + intercept x.1 i then prime i else 1

theorem vertical_distribution_derivative_signProduct
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) {μ : Measure E} [SigmaFinite μ]
    (prime slope : ι → ℝ) (intercept : E → ι → ℝ)
    (hf : LocallyIntegrableOn (verticalSignProduct s prime slope intercept)
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
      (Distribution.ofFun ⊤ (verticalSignProduct s prime slope intercept) (μ.prod volume) ⊤) φ =
      ∫ y, ((affineSignJumps s prime slope (intercept y)).map fun q => q.2 * φ (y, q.1)).sum ∂μ := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ) :=
    TestFunction.lineDerivCLM ℝ ((0 : E), (1 : ℝ)) φ
  rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hf]
  change -(∫ x, ψ x • verticalSignProduct s prime slope intercept x ∂(μ.prod volume)) = _
  rw [integral_prod _ (ψ.integrable_smul hf), ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    have hC : ContDiff ℝ 1 (fun t : ℝ => φ (y, t)) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hψ (t : ℝ) : ψ (y, t) = deriv (fun u : ℝ => φ (y, u)) t :=
      vertical_test_directional_apply φ y t
    simpa only [verticalSignProduct, hψ, smul_eq_mul, mul_comm (deriv _ _)] using
      integral_affineSign_neg_deriv s prime slope (intercept y) hC (vertical_test_slice_support φ y)

theorem integral_projected_signFiberJumps {ι E : Type*} [MeasurableSpace E]
    (s : Finset ι) (μ : Measure E) (prime slope : ι → ℝ) (intercept : E → ι → ℝ)
    (φ : E → ℝ) :
    (∫ y, ((affineSignJumps s prime slope (intercept y)).map fun q => q.2 * φ y).sum ∂μ) =
      ((∏ i ∈ s, if 0 < slope i then prime i else 1) - (∏ i ∈ s, if slope i < 0 then prime i else 1)) *
        ∫ y, (∏ i ∈ s, if slope i = 0 ∧ 0 < intercept y i then prime i else 1) * φ y ∂μ := by
  have hsum (c : ℝ) (l : List (ℝ × ℝ)) : (l.map fun q => q.2 * c).sum = (l.map Prod.snd).sum * c := by
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
  simp_rw [hsum, affineSignJumps_sum_factor, mul_assoc, integral_const_mul]

end Erdos269Proof

end

/- Inlined local module SignDensityFiberCone. -/
section



/-! The ambient sign-density cone formula already determines the projected formula. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

private theorem stepProductJumps_abs_bound (steps : List (ℝ × ℝ × ℝ)) {B : ℝ}
    (hsteps : ∀ q ∈ steps, |q.1| ≤ B) :
    ∀ q ∈ stepProductJumps steps, |q.1| ≤ B := by
  induction steps with
  | nil => simp [stepProductJumps]
  | cons row steps ih =>
    obtain ⟨k, l, r⟩ := row
    have hk : |k| ≤ B := hsteps _ List.mem_cons_self
    have hrest := ih (fun p hp => hsteps p (List.mem_cons_of_mem _ hp))
    intro q hq
    simp only [stepProductJumps, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hk
    · exact hrest p hp
    · exact abs_le.mpr ⟨(abs_le.mp hk).1.trans (le_max_left _ _),
        max_le (abs_le.mp hk).2 (abs_le.mp (hrest p hp)).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affineSignJumps_bounded_on_compact {ι : Type*} (s : Finset ι)
    (prime slope : ι → ℝ) (intercept : ι → E →L[ℝ] ℝ)
    (K : Set E) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ y ∈ K, ∀ q ∈ affineSignJumps s prime slope (fun i => intercept i y), |q.1| ≤ B := by
  obtain ⟨R, hR, hNorm⟩ := hK.isBounded.exists_pos_norm_le
  let b (i : ι) := ‖intercept i‖ / |slope i|
  have hb (i : ι) : 0 ≤ b i := div_nonneg (norm_nonneg _) (abs_nonneg _)
  let B := R * ∑ i ∈ s, b i
  refine ⟨B, mul_nonneg hR.le (Finset.sum_nonneg fun i _ => hb i), fun y hy => ?_⟩
  unfold affineSignJumps
  apply stepProductJumps_abs_bound
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi' : i ∈ s := Finset.mem_toList.mp hi
  have hIy := (intercept i).le_opNorm y
  have hIR : ‖intercept i y‖ ≤ ‖intercept i‖ * R :=
    hIy.trans (mul_le_mul_of_nonneg_left (hNorm y hy) (norm_nonneg _))
  have hSum : b i ≤ ∑ j ∈ s, b j := Finset.single_le_sum (fun j _ => hb j) hi'
  change |-intercept i y / slope i| ≤ B
  rw [abs_div, abs_neg, ← Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right hIR (abs_nonneg _)).trans ?_
  rw [show ‖intercept i‖ * R / |slope i| = R * b i by
    unfold b
    ring]
  exact mul_le_mul_of_nonneg_left hSum hR.le

theorem projected_sign_density_cones_of_ambient
    {ι J : Type*} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [SigmaFinite μ]
    (prime slope : ι → ℝ) (intercept : ι → E →L[ℝ] ℝ)
    (hUpper : LocallyIntegrableOn
      (verticalSignProduct s prime slope (fun y i => intercept i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (hLower : LocallyIntegrableOn
      (fun y : E => ∏ i ∈ s, if slope i = 0 ∧ 0 < intercept i y then prime i else 1)
      (⊤ : TopologicalSpace.Opens E) μ)
    (cones : Finset J) (dim : J → ℕ)
    (ray : ∀ j, Fin (dim j) → E × ℝ) (weight : J → ℝ)
    (hLI : ∀ j ∈ cones, LinearIndependent ℝ (fun i => (ray j i).1))
    (hAmbient : Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
        (Distribution.ofFun ⊤
          (verticalSignProduct s prime slope (fun y i => intercept i y)) (μ.prod volume) ⊤) =
      ∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j)) :
    (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (fun i => (ray j i).1)) =
      ((∏ i ∈ s, if 0 < slope i then prime i else 1) -
        (∏ i ∈ s, if slope i < 0 then prime i else 1)) •
        Distribution.ofFun ⊤
          (fun y : E => ∏ i ∈ s, if slope i = 0 ∧ 0 < intercept i y then prime i else 1) μ ⊤ := by
  let p : (E × ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  let knots := fun y => affineSignJumps s prime slope (fun i => intercept i y)
  have hUpperPairing (ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
      (∑ j ∈ cones, weight j *
        ∫ z, ψ (simplicialConeParameter 0 (ray j) z) ∂positiveOrthantMeasure (dim j)) =
        ∫ y, ((knots y).map fun q => q.2 * ψ (y, q.1)).sum ∂μ := by
    calc
      _ = (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j)) ψ := by
        simp only [sum_apply, smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [simplicialConeDistribution_apply 0
          (LinearIndependent.of_comp p.toLinearMap (hLI j hj))]
      _ = _ := by
        rw [← hAmbient]
        exact vertical_distribution_derivative_signProduct s prime slope
          (fun y i => intercept i y) hUpper ψ
  change (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (p ∘ ray j)) = _
  apply projected_cone_sum_eq_of_test_integrals p cones dim ray weight hLI
  intro φ
  change (∑ j ∈ cones, weight j *
      ∫ z, φ (simplicialConeParameter 0 (ray j) z).1 ∂positiveOrthantMeasure (dim j)) = _
  rw [projected_cone_test_integrals_of_ambient_fibers μ cones dim ray weight hLI knots
    (affineSignJumps_bounded_on_compact s prime slope intercept) hUpperPairing,
    integral_projected_signFiberJumps s μ prime slope (fun y i => intercept i y),
    Distribution.ofFun_apply hLower]
  simp only [smul_eq_mul, mul_comm (φ _)]

end Erdos269Proof

end

/- Inlined local module SignDensityPrimeJump. -/
section




/-! Distinct prime factors make the two fiber-end limits differ. -/

namespace Erdos269Proof

theorem signDensity_prime_product_injective {ι : Type*} (p : ι → ℕ)
    (hprime : ∀ i, (p i).Prime) (hinjective : Function.Injective p) :
    Function.Injective (fun s : Finset ι => ∏ i ∈ s, p i) := by
  have subset_of_product_eq {s t : Finset ι}
      (heq : (∏ i ∈ s, p i) = ∏ i ∈ t, p i) : s ⊆ t := by
    intro j hj
    have hdvd := Finset.dvd_prod_of_mem p hj
    rw [heq] at hdvd
    obtain ⟨k, hk, hjk⟩ := ((hprime j).prime.dvd_finsetProd_iff p).mp hdvd
    have hEq : j = k := hinjective ((Nat.prime_dvd_prime_iff_eq (hprime j) (hprime k)).mp hjk)
    exact hEq ▸ hk
  intro s t heq
  exact Finset.Subset.antisymm (subset_of_product_eq heq) (subset_of_product_eq heq.symm)

theorem signDensity_prime_fiber_jump_ne_zero {ι : Type*}
    (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinjective : Function.Injective p)
    (s : Finset ι) (slope : ι → ℝ) (hnonzero : ∃ i ∈ s, slope i ≠ 0) :
    (∏ i ∈ s, if 0 < slope i then (p i : ℝ) else 1) -
      (∏ i ∈ s, if slope i < 0 then (p i : ℝ) else 1) ≠ 0 := by
  classical
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  intro hzero
  have hprod := sub_eq_zero.mp hzero
  have hprod' : (∏ i ∈ s.filter (fun i => 0 < slope i), p i) =
      ∏ i ∈ s.filter (fun i => slope i < 0), p i := by
    exact_mod_cast hprod
  have hsets := signDensity_prime_product_injective p hprime hinjective hprod'
  obtain ⟨i, hi, hsign⟩ := hnonzero
  rcases lt_or_gt_of_ne hsign with hneg | hpos
  · have hmem : i ∈ s.filter (fun i => 0 < slope i) := by
      rw [hsets]
      exact Finset.mem_filter.mpr ⟨hi, hneg⟩
    exact (not_lt_of_ge hneg.le) (Finset.mem_filter.mp hmem).2
  · have hmem : i ∈ s.filter (fun i => slope i < 0) := by
      rw [← hsets]
      exact Finset.mem_filter.mpr ⟨hi, hpos⟩
    exact (not_lt_of_ge hpos.le) (Finset.mem_filter.mp hmem).2

end Erdos269Proof

end

/- Inlined local module SignDensityConeRoster. -/
section


/-! All cone ray occurrences, with each cone's list removed on its own term. -/

namespace Erdos269Proof

open scoped Distributions

theorem coneRoster_ray_partition {J E : Type*} [DecidableEq J]
    (cones : Finset J) (dim : J → ℕ) (ray : ∀ j, Fin (dim j) → E) {c : J}
    (hc : c ∈ cones) :
    (cones.toList.flatMap (fun j => List.ofFn (ray j))).Perm
      (List.ofFn (ray c) ++ (cones.erase c).toList.flatMap (fun j => List.ofFn (ray j))) := by
  have hright : (c :: (cones.erase c).toList).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp, (cones.erase c).nodup_toList⟩
  have hlist : cones.toList.Perm (c :: (cones.erase c).toList) := by
    apply List.perm_of_nodup_nodup_toFinset_eq cones.nodup_toList hright
    simp [Finset.insert_erase hc]
  simpa only [List.flatMap_cons] using hlist.flatMap_right (fun j => List.ofFn (ray j))

theorem signDensity_resolution_from_projected_cones {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (p : E →L[ℝ] F) (cones : Finset J) (dim : J → ℕ)
    (ray : ∀ j, Fin (dim j) → E) (weight : J → ℝ)
    (hlinear : ∀ j ∈ cones, LinearIndependent ℝ (p ∘ ray j))
    (e : E) (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))
    (hAmbient : Distribution.lineDerivCLM e T =
      ∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j))
    {jump : ℝ} (hjump : jump ≠ 0) (T₀ : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ))
    (hProjected :
      (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (p ∘ ray j)) = jump • T₀)
    (hLower : HasNonzeroPointResolution T₀) :
    HasNonzeroPointResolution T := by
  classical
  let directions := cones.toList.flatMap (fun j => List.ofFn (ray j))
  let rest := fun c => (cones.erase c).toList.flatMap (fun j => List.ofFn (ray j))
  have hnz : ∀ v ∈ directions, p v ≠ 0 := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvc
    exact (hlinear c (Finset.mem_toList.mp hc)).ne_zero i
  exact signDensity_projection_step p cones dim ray weight directions rest
    (fun c hc => LinearIndependent.of_comp p.toLinearMap (hlinear c hc))
    hlinear (fun c hc => coneRoster_ray_partition cones dim ray hc) hnz
    e T hAmbient hjump T₀ hProjected hLower

end Erdos269Proof

end

/- Inlined local module SignDensityFiberResolution. -/
section




/-! The sign-density induction with a single ambient geometric cone decomposition. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Distributions

theorem prime_sign_density_resolution_of_ambient_cones
    {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [SigmaFinite μ]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (slope : ι → ℝ) (hSlope : ∃ i ∈ s, slope i ≠ 0)
    (intercept : ι → E →L[ℝ] ℝ)
    (hUpper : LocallyIntegrableOn
      (verticalSignProduct s (fun i => prime i) slope (fun y i => intercept i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (hLower : LocallyIntegrableOn
      (fun y : E => ∏ i ∈ s, if slope i = 0 ∧ 0 < intercept i y then (prime i : ℝ) else 1)
      (⊤ : TopologicalSpace.Opens E) μ)
    (cones : Finset J) (dim : J → ℕ)
    (ray : ∀ j, Fin (dim j) → E × ℝ) (weight : J → ℝ)
    (hLI : ∀ j ∈ cones, LinearIndependent ℝ (fun i => (ray j i).1))
    (hAmbient : Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
        (Distribution.ofFun ⊤
          (verticalSignProduct s (fun i => prime i) slope (fun y i => intercept i y))
          (μ.prod volume) ⊤) =
      ∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j))
    (hResolution : HasNonzeroPointResolution (Distribution.ofFun ⊤
      (fun y : E => ∏ i ∈ s, if slope i = 0 ∧ 0 < intercept i y then (prime i : ℝ) else 1)
      μ ⊤)) :
    HasNonzeroPointResolution (Distribution.ofFun ⊤
      (verticalSignProduct s (fun i => prime i) slope (fun y i => intercept i y))
      (μ.prod volume) ⊤) := by
  have hJump := signDensity_prime_fiber_jump_ne_zero prime hprime hinj s slope hSlope
  have hProjection := projected_sign_density_cones_of_ambient s μ (fun i => prime i)
    slope intercept hUpper hLower cones dim ray weight hLI hAmbient
  exact signDensity_resolution_from_projected_cones
    (ContinuousLinearMap.fst ℝ E ℝ) cones dim ray weight hLI ((0 : E), (1 : ℝ))
    _ hAmbient hJump _ hProjection hResolution

end Erdos269Proof

end

/- Inlined local module SignDensityIntegrable. -/
section


/-! Local integrability of the bounded finite sign densities. -/
namespace Erdos269Proof

open MeasureTheory
open scoped Distributions

theorem finite_signProduct_locallyIntegrableOn
    {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (s : Finset ι) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (weight : ι → ℝ) (positive : ι → E → Prop)
    [∀ i x, Decidable (positive i x)]
    (hpositive : ∀ i ∈ s, MeasurableSet {x | positive i x}) (U : Set E) :
    LocallyIntegrableOn (fun x => ∏ i ∈ s, if positive i x then weight i else 1) U μ := by
  classical
  have hmeas : Measurable (fun x => ∏ i ∈ s, if positive i x then weight i else 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      simp only [Finset.prod_insert hi]
      exact (Measurable.ite (hpositive i (Finset.mem_insert_self i t))
        measurable_const measurable_const).mul
        (ih fun j hj => hpositive j (Finset.mem_insert_of_mem hj))
  let bound : ℝ := ∏ i ∈ s, max (‖weight i‖) 1
  refine (locallyIntegrableOn_const (s := U) (μ := μ) bound).mono
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [norm_prod, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => le_max_of_le_right zero_le_one)]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
    by_cases hp : positive i x
    · simp [hp]
    · simp [hp]

theorem verticalSignProduct_locallyIntegrableOn
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (weight slope : ι → ℝ) (intercept : ι → E →L[ℝ] ℝ) (U : Set (E × ℝ)) :
    LocallyIntegrableOn (verticalSignProduct s weight slope (fun y i => intercept i y))
      U (μ.prod volume) := by
  classical
  unfold verticalSignProduct
  refine finite_signProduct_locallyIntegrableOn s (μ.prod volume) weight _ ?_ U
  intro i _
  exact measurableSet_lt measurable_const
    ((measurable_const.mul measurable_snd).add ((intercept i).continuous.measurable.comp measurable_fst))

theorem lowerSignProduct_locallyIntegrableOn
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (weight slope : ι → ℝ) (intercept : ι → E →L[ℝ] ℝ) (U : Set E) :
    LocallyIntegrableOn
      (fun y : E => ∏ i ∈ s, if slope i = 0 ∧ 0 < intercept i y then weight i else 1) U μ := by
  apply finite_signProduct_locallyIntegrableOn s μ weight _ _ U
  intro i _
  by_cases h : slope i = 0
  · simpa [h] using measurableSet_lt (measurable_const (a := (0 : ℝ)))
      (intercept i).continuous.measurable
  · simp [h]

end Erdos269Proof

end

/- Inlined local module SignDensitySplit. -/
section





/-! Split off one coordinate of a dual basis drawn from the sign forms. -/

namespace Erdos269Proof

theorem signDensity_choose_transverse_direction {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (form : ι → Module.Dual ℝ E)
    (hspan : Submodule.span ℝ (Set.range form) = ⊤) :
    ∃ (e : E) (normal : Module.Dual ℝ E), normal e = 1 ∧
      (∃ j, form j e ≠ 0) ∧
      Module.finrank ℝ normal.ker + 1 = Module.finrank ℝ E ∧
      Submodule.span ℝ
        (Set.range (fun j : {i : ι // form i e = 0} => (form j).comp normal.ker.subtype)) = ⊤ := by
  classical
  let b := Module.Basis.ofSpan hspan.ge
  let := FiniteDimensional.fintypeBasisIndex b
  have hdim := Module.finrank_eq_card_basis b
  rw [Subspace.dual_finrank_eq] at hdim
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hdim ▸ hpos)
  let normal : Module.Dual ℝ E := b i₀
  let e := (Module.evalEquiv ℝ E).symm (b.coord i₀)
  have hvalues (i : _) : b i e = if i = i₀ then 1 else 0 := by
    simp only [e, Module.apply_evalEquiv_symm_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
  have hnorm : normal e = 1 := by simp [normal, hvalues]
  have hsource (i : _) : ∃ j : ι, form j = b i :=
    Module.Basis.ofSpan_subset hspan.ge (Set.mem_range_self i)
  have hImage : Function.Surjective normal := by
    intro t
    refine ⟨t • e, ?_⟩
    simp [map_smul, hnorm]
  have hker := LinearMap.finrank_range_add_finrank_ker normal
  rw [LinearMap.range_eq_top.mpr hImage, finrank_top, Module.finrank_self] at hker
  refine ⟨e, normal, hnorm, ?_, (add_comm _ _).trans hker, ?_⟩
  · obtain ⟨j, hj⟩ := hsource i₀
    exact ⟨j, by
      rw [hj, show b i₀ e = 1 from hnorm]
      exact one_ne_zero⟩
  · apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    have hvanish (i : _) : b i (x : E) = 0 := by
      by_cases hi : i = i₀
      · subst i
        exact x.property
      · obtain ⟨j, hj⟩ := hsource i
        have hj₀ : form j e = 0 := by rw [hj, hvalues, ite_eq_right hi]
        exact hj ▸ h ((form j).comp normal.ker.subtype) ⟨⟨j, hj₀⟩, rfl⟩
    have hEq : Module.Dual.eval ℝ E (x : E) = Module.Dual.eval ℝ E 0 := by
      apply b.ext
      intro i
      change b i (x : E) = b i 0
      rw [map_zero]
      exact hvanish i
    exact hx (Subtype.ext (Module.eval_apply_injective ℝ hEq))

def signDensitySplitEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (normal : Module.Dual ℝ E) (e : E) (he : normal e = 1) :
    (normal.ker × ℝ) ≃ₗ[ℝ] E where
  toFun x := (x.1 : E) + x.2 • e
  invFun x := (⟨x - normal x • e, by simp [LinearMap.mem_ker, he]⟩, normal x)
  left_inv x := by
    have hx : normal (x.1 : E) = 0 := x.1.property
    have h : normal ((x.1 : E) + x.2 • e) = x.2 := by simp [hx, he]
    refine Prod.ext (Subtype.ext ?_) h
    change ((x.1 : E) + x.2 • e) - normal ((x.1 : E) + x.2 • e) • e = (x.1 : E)
    rw [h, add_sub_cancel_right]
  right_inv x := sub_add_cancel x _
  map_add' x y := by
    change (↑(x.1 + y.1) : E) + (x.2 + y.2) • e =
      ((x.1 : E) + x.2 • e) + ((y.1 : E) + y.2 • e)
    rw [Submodule.coe_add, add_smul]
    abel
  map_smul' r x := by
    change (↑(r • x.1) : E) + (r * x.2) • e = r • ((x.1 : E) + x.2 • e)
    rw [Submodule.coe_smul, smul_add, smul_smul]

end Erdos269Proof

end

/- Inlined local module SignDensityHaarSplit. -/
section



/-! Haar normalization for product coordinates with the usual measure on the line. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure

theorem signDensity_exists_product_haar
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : (E × ℝ) ≃L[ℝ] F) (ν : Measure F) [IsAddHaarMeasure ν] :
    ∃ μ : Measure E, IsAddHaarMeasure μ ∧ Measure.map e (μ.prod volume) = ν := by
  let base : Measure E := addHaar
  let pulled := Measure.map e.symm ν
  let _ : IsAddHaarMeasure pulled := e.symm.isAddHaarMeasure_map ν
  let c := addHaarScalarFactor pulled (base.prod volume)
  have hc : c ≠ 0 := (addHaarScalarFactor_pos_of_isAddHaarMeasure pulled (base.prod volume)).ne'
  have hprod : pulled = c • (base.prod volume) := isAddLeftInvariant_eq_smul _ _
  refine ⟨c • base, IsAddHaarMeasure.nnreal_smul base hc, ?_⟩
  rw [Measure.prod_smul_left, ← hprod]
  change Measure.map e (Measure.map e.symm ν) = ν
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
  simp [Function.comp_def]

end Erdos269Proof

end

/- Inlined local module SignDensityPointOperator. -/
section


/-! A nonzero point resolution detects every further nonzero point operator. -/

namespace Erdos269Proof

open Filter
open scoped Distributions Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem distributionDirections_commute_list (xs ys : List E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections xs (distributionDirections ys T) =
      distributionDirections ys (distributionDirections xs T) := by
  rw [← distributionDirections_append, ← distributionDirections_append]
  exact distributionDirections_perm List.perm_append_comm T

theorem pointDirectionExpressionOperator_commute_list (P : PointDirectionExpression E)
    (ds : List E) (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections ds (pointDirectionExpressionOperator P T) =
      pointDirectionExpressionOperator P (distributionDirections ds T) := by
  induction P with
  | nil => simp [pointDirectionExpressionOperator]
  | cons term rest ih =>
    simp only [pointDirectionExpressionOperator, List.map_cons, List.sum_cons, map_add, map_smul]
      at ih ⊢
    rw [ih, distributionDirections_commute_list ds term.2 T]

theorem pointDirectionExpressionOperator_point_eval (P Q : PointDirectionExpression E)
    (a : E →L[ℝ] ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] fun x => Real.exp (a x)) :
    pointDirectionExpressionOperator P (pointDirectionExpressionDistribution Q) φ =
      pointDirectionExpressionSymbol P a * pointDirectionExpressionSymbol Q a := by
  induction P with
  | nil => simp [pointDirectionExpressionOperator, pointDirectionExpressionSymbol]
  | cons term rest ih =>
    simp only [pointDirectionExpressionOperator, pointDirectionExpressionSymbol,
      List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul] at ih ⊢
    rw [ih, pointDirectionExpressionDistribution_family_derivative,
      pointDirectionExpressionDistribution_eval _ a φ hφ,
      pointDirectionExpressionSymbol_family_derivative]
    unfold pointDirectionExpressionSymbol
    ring

theorem nonzero_point_symbol_of_nonzero_point_operator [FiniteDimensional ℝ E]
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) (hT : HasNonzeroPointResolution T)
    (P Q : PointDirectionExpression E)
    (hP : ∃ a : E →L[ℝ] ℝ, pointDirectionExpressionSymbol P a ≠ 0)
    (hPQ : pointDirectionExpressionOperator P T = pointDirectionExpressionDistribution Q) :
    ∃ a : E →L[ℝ] ℝ, pointDirectionExpressionSymbol Q a ≠ 0 := by
  obtain ⟨ds, R, hR, hnz⟩ := hT
  obtain ⟨a, ha⟩ := pointDirectionExpressionSymbol_simultaneously_nonzero P R hP hnz
  obtain ⟨φ, hφ⟩ := exists_pointExponentialTest a
  have hEval :
      pointDirectionExpressionSymbol Q a * signedDirectionSymbol ds a =
        pointDirectionExpressionSymbol P a * pointDirectionExpressionSymbol R a := by
    calc
      _ = distributionDirections ds (pointDirectionExpressionDistribution Q) φ := by
        rw [pointDirectionExpressionDistribution_family_derivative,
          pointDirectionExpressionDistribution_eval _ a φ hφ,
          pointDirectionExpressionSymbol_family_derivative]
      _ = pointDirectionExpressionOperator P (pointDirectionExpressionDistribution R) φ := by
        rw [← hPQ, pointDirectionExpressionOperator_commute_list, hR]
      _ = _ := pointDirectionExpressionOperator_point_eval P R a φ hφ
  exact ⟨a, fun h => ha (by simpa only [h, zero_mul] using hEval.symm)⟩

theorem HasNonzeroPointResolution.nonzero {T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)}
    [FiniteDimensional ℝ E] (hT : HasNonzeroPointResolution T) : T ≠ 0 := by
  obtain ⟨ds, Q, hQ, a, ha⟩ := hT
  obtain ⟨φ, hφ⟩ := exists_pointExponentialTest a
  intro h
  have hz := pointDirectionExpressionDistribution_eval Q a φ hφ
  rw [← hQ, h, map_zero, zero_apply] at hz
  exact ha hz.symm

theorem HasNonzeroPointResolution.of_nonzero_delta {c : ℝ} (hc : c ≠ 0) :
    HasNonzeroPointResolution (c • (Distribution.delta (0 : E) : 𝓓'(⊤, ℝ))) := by
  refine ⟨[], [(c, [])], ?_, (0 : E →L[ℝ] ℝ), ?_⟩
  · simp [pointDirectionExpressionDistribution, pointDirectionExpressionOperator]
  · simpa [pointDirectionExpressionSymbol, signedDirectionSymbol] using hc

theorem signDensity_cone_residual_unsigned_nonzero
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {J : Type*} (cones : Finset J) {n : ℕ} (ray : J → Fin n → E) (weight : J → ℝ)
    (directions : List E) (rest : J → List E)
    (hlinear : ∀ j ∈ cones, LinearIndependent ℝ (ray j))
    (hperm : ∀ j ∈ cones, directions.Perm (List.ofFn (ray j) ++ rest j))
    (hdirs : ∀ v ∈ directions, v ≠ 0)
    (hResolution : HasNonzeroPointResolution
      (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j))) :
    ∃ a : E →L[ℝ] ℝ, (∑ j ∈ cones, weight j * ((rest j).map (fun v => a v)).prod) ≠ 0 := by
  let P : PointDirectionExpression E := [(1, directions)]
  let Q : PointDirectionExpression E := cones.toList.map (fun j => (weight j, rest j))
  obtain ⟨a, ha⟩ := exists_signedDirectionSymbol_ne_zero directions hdirs
    finite_dimensional_dual_separates
  have hP : ∃ a : E →L[ℝ] ℝ, pointDirectionExpressionSymbol P a ≠ 0 :=
    ⟨a, by simpa [P, pointDirectionExpressionSymbol] using ha⟩
  have hPQ : pointDirectionExpressionOperator P
      (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j)) =
      pointDirectionExpressionDistribution Q := by
    simp only [P, pointDirectionExpressionOperator, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, one_smul, Q, pointDirectionExpressionDistribution_of_finset]
    exact distributionDirections_cone_sum_to_points cones (fun _ => n)
      (fun _ => 0) ray weight directions rest hlinear hperm
  obtain ⟨b, hb⟩ := nonzero_point_symbol_of_nonzero_point_operator _ hResolution P Q hP hPQ
  have hLen (j : J) (hj : j ∈ cones) : (rest j).length = directions.length - n := by
    have h := (hperm j hj).length_eq
    rw [List.length_append, List.length_ofFn] at h
    omega
  have hEq :
      pointDirectionExpressionSymbol Q b =
        ((-1 : ℝ) ^ (directions.length - n)) *
          ∑ j ∈ cones, weight j * ((rest j).map (fun v => b v)).prod := by
    dsimp only [Q]
    rw [pointDirectionExpressionSymbol_of_finset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [signedDirectionSymbol_eq_unsigned, hLen j hj]
    ring
  refine ⟨b, fun he => hb ?_⟩
  rw [hEq, he, mul_zero]

end Erdos269Proof

end

/- Inlined local module SignDensityTransport. -/
section


/-! Point resolutions transport across a continuous linear coordinate change. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Distributions

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def signDensityTestPrecomp (e : E ≃L[ℝ] F)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ⟨fun x => φ (e x), φ.contDiff.comp e.contDiff,
    φ.hasCompactSupport.comp_homeomorph e.toHomeomorph, by simp⟩

theorem signDensityTestPrecomp_apply (e : E ≃L[ℝ] F)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) (x : E) :
    signDensityTestPrecomp e φ x = φ (e x) := rfl

theorem signDensityTestPrecomp_lineDeriv (e : E ≃L[ℝ] F) (v : E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    TestFunction.lineDerivCLM ℝ v (signDensityTestPrecomp e φ) =
      signDensityTestPrecomp e (TestFunction.lineDerivCLM ℝ (e v) φ) := by
  ext x
  rw [testFunction_directional_apply, signDensityTestPrecomp_apply,
    testFunction_directional_apply]
  have hφ : HasFDerivAt (φ : F → ℝ) (fderiv ℝ φ (e x)) (e x) :=
    (φ.contDiff.differentiable (by simp) (e x)).hasFDerivAt
  have hd := hφ.comp x (e.toContinuousLinearMap.hasFDerivAt (x := x))
  change fderiv ℝ ((φ : F → ℝ) ∘ (e : E → F)) x v = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  rfl

theorem distributionDirections_transport_test (e : E ≃L[ℝ] F)
    (ds : List E) {T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)}
    {U : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ)}
    (h : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ), U φ = T (signDensityTestPrecomp e φ))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    distributionDirections (ds.map e) U φ =
      distributionDirections ds T (signDensityTestPrecomp e φ) := by
  induction ds generalizing T U with
  | nil => exact h φ
  | cons v rest ih =>
    simp only [List.map_cons, distributionDirections_cons]
    apply ih
    intro ψ
    rw [Distribution.lineDerivCLM_apply, Distribution.lineDerivCLM_apply, h,
      signDensityTestPrecomp_lineDeriv]

theorem pointDirectionExpressionDistribution_transport_test (e : E ≃L[ℝ] F)
    (P : PointDirectionExpression E) (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    pointDirectionExpressionDistribution (P.map fun t => (t.1, t.2.map e)) φ =
      pointDirectionExpressionDistribution P (signDensityTestPrecomp e φ) := by
  induction P with
  | nil =>
    simp [pointDirectionExpressionDistribution, pointDirectionExpressionOperator]
  | cons term rest ih =>
    simp only [pointDirectionExpressionDistribution, pointDirectionExpressionOperator,
      List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul] at ih ⊢
    rw [ih]
    have hd (ψ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
        (Distribution.delta (0 : F) : 𝓓'(⊤, ℝ)) ψ =
          (Distribution.delta (0 : E) : 𝓓'(⊤, ℝ)) (signDensityTestPrecomp e ψ) := by
      simp [signDensityTestPrecomp_apply]
    rw [distributionDirections_transport_test e term.2 hd]

theorem HasNonzeroPointResolution.transport (e : E ≃L[ℝ] F)
    {T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)}
    {U : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ)}
    (h : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ), U φ = T (signDensityTestPrecomp e φ))
    (hT : HasNonzeroPointResolution T) :
    HasNonzeroPointResolution U := by
  obtain ⟨ds, Q, hQ, a, ha⟩ := hT
  refine ⟨ds.map e, Q.map (fun t => (t.1, t.2.map e)), ?_,
    a.comp e.symm.toContinuousLinearMap, ?_⟩
  · ext φ
    rw [distributionDirections_transport_test e ds h, hQ,
      pointDirectionExpressionDistribution_transport_test]
  · change pointDirectionExpressionSymbol
      (Q.map (fun t => (t.1, t.2.map e.toContinuousLinearMap)))
      (a.comp e.symm.toContinuousLinearMap) ≠ 0
    rw [pointDirectionExpressionSymbol_project Q e.toContinuousLinearMap]
    have he : (a.comp e.symm.toContinuousLinearMap).comp e.toContinuousLinearMap = a := by
      ext x
      simp
    rwa [he]

theorem signDensity_ofFun_transport_test
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (μ : Measure E) (ν : Measure F) (hμ : Measure.map e μ = ν)
    (f : E → ℝ) (g : F → ℝ) (hfg : ∀ x, g (e x) = f x)
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (hg : LocallyIntegrableOn g (⊤ : TopologicalSpace.Opens F) ν)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    Distribution.ofFun ⊤ g ν ⊤ φ =
      Distribution.ofFun ⊤ f μ ⊤ (signDensityTestPrecomp e φ) := by
  rw [Distribution.ofFun_apply hg, Distribution.ofFun_apply hf, ← hμ]
  change (∫ y, φ y • g y ∂Measure.map e.toHomeomorph μ) =
    ∫ x, signDensityTestPrecomp e φ x • f x ∂μ
  rw [e.toHomeomorph.isClosedEmbedding.integral_map]
  simp only [ContinuousLinearEquiv.coe_toHomeomorph,
    signDensityTestPrecomp_apply, hfg]

end Erdos269Proof

end

/- Inlined local module SignDensityInduction. -/
section


/-! Sign-density nonvanishing along a chain of transverse cone projections. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Distributions

theorem signDensity_zero_dimensional_base {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ)
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ) :
    Distribution.ofFun ⊤ f μ ⊤ =
      (μ.real Set.univ * f 0) • (Distribution.delta (0 : E) : 𝓓'(⊤, ℝ)) := by
  let : Unique E := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  ext φ
  rw [Distribution.ofFun_apply hf, integral_unique, smul_apply, Distribution.delta_apply]
  change μ.real Set.univ * (φ 0 * f 0) = (μ.real Set.univ * f 0) * φ 0
  ring

structure SignDensityProjectionData {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (upper : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))
    (lower : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ)) where
  projection : E →L[ℝ] F
  vertical : E
  coneCount : ℕ
  cones : Finset (Fin coneCount)
  dim : Fin coneCount → ℕ
  ray : ∀ j, Fin (dim j) → E
  weight : Fin coneCount → ℝ
  directions : List E
  rest : Fin coneCount → List E
  independent : ∀ j ∈ cones, LinearIndependent ℝ (ray j)
  projectedIndependent : ∀ j ∈ cones, LinearIndependent ℝ (projection ∘ ray j)
  partition : ∀ j ∈ cones, directions.Perm (List.ofFn (ray j) ++ rest j)
  transverse : ∀ v ∈ directions, projection v ≠ 0
  jump : ℝ
  jump_ne_zero : jump ≠ 0
  ambient :
    Distribution.lineDerivCLM vertical upper =
      ∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j)
  projected :
    (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (projection ∘ ray j)) = jump • lower

theorem SignDensityProjectionData.resolve {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {upper : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)}
    {lower : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ)}
    (step : SignDensityProjectionData upper lower)
    (hLower : HasNonzeroPointResolution lower) :
    HasNonzeroPointResolution upper :=
  signDensity_projection_step step.projection step.cones step.dim step.ray step.weight
    step.directions step.rest step.independent step.projectedIndependent step.partition
    step.transverse step.vertical upper step.ambient step.jump_ne_zero lower step.projected hLower

theorem signDensity_projection_induction
    (T : (n : ℕ) → 𝓓'((⊤ : TopologicalSpace.Opens (Fin n → ℝ)), ℝ))
    {c : ℝ} (hc : c ≠ 0)
    (hBase : T 0 = c • (Distribution.delta (0 : Fin 0 → ℝ) : 𝓓'(⊤, ℝ)))
    (n : ℕ)
    (steps : ∀ k < n, Nonempty (SignDensityProjectionData (T (k + 1)) (T k))) :
    HasNonzeroPointResolution (T n) := by
  induction n with
  | zero =>
    rw [hBase]
    exact HasNonzeroPointResolution.of_nonzero_delta hc
  | succ n ih =>
    obtain ⟨step⟩ := steps n (Nat.lt_succ_self n)
    exact step.resolve (ih (fun k hk => steps k (hk.trans (Nat.lt_succ_self n))))

end Erdos269Proof

end

/- Inlined local module SignDensityPrimeInduction. -/
section





/-! Nonvanishing of the finite spanning sign product from the ambient wall decomposition. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

noncomputable def primeSignProduct {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (prime : ι → ℕ) (form : ι → Module.Dual ℝ E) (x : E) : ℝ :=
  ∏ i ∈ s, if 0 < form i x then (prime i : ℝ) else 1

theorem primeSignProduct_locallyIntegrableOn {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s : Finset ι) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (prime : ι → ℕ) (form : ι → Module.Dual ℝ E) (U : Set E) :
    LocallyIntegrableOn (primeSignProduct s prime form) U μ := by
  unfold primeSignProduct
  apply finite_signProduct_locallyIntegrableOn s μ (fun i => prime i) _ _ U
  intro i _
  exact measurableSet_lt measurable_const (form i).continuous_of_finiteDimensional.measurable

structure SignDensityAmbientCones.{u, v, w} {ι : Type v} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) (weight slope : ι → ℝ) (intercept : ι → E →L[ℝ] ℝ) where
  Index : Type w
  cones : Finset Index
  dim : Index → ℕ
  ray : ∀ j, Fin (dim j) → E × ℝ
  coeff : Index → ℝ
  independent : ∀ j ∈ cones, LinearIndependent ℝ (fun i => (ray j i).1)
  ambient : Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
    (Distribution.ofFun ⊤ (verticalSignProduct s weight slope (fun y i => intercept i y))
      (μ.prod volume) ⊤) = ∑ j ∈ cones, coeff j • simplicialConeDistribution 0 (ray j)

theorem prime_sign_density_resolution.{u, v, w} {ι : Type v}
    (ambientCones : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (s : Finset ι) (μ : Measure E) [IsAddHaarMeasure μ]
      (weight slope : ι → ℝ) (intercept : ι → E →L[ℝ] ℝ),
      Nonempty (SignDensityAmbientCones.{u, v, w} s μ weight slope intercept))
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (ν : Measure E) [IsAddHaarMeasure ν] (form : ι → Module.Dual ℝ E)
    (hspan : Submodule.span ℝ (Set.range fun i : s => form i) = ⊤) :
    HasNonzeroPointResolution (Distribution.ofFun ⊤ (primeSignProduct s prime form) ν ⊤) := by
  classical
  suffices aux : ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (hn : Module.finrank ℝ F = n)
      (t : Finset ι) (ν' : Measure F) [IsAddHaarMeasure ν'] (form' : ι → Module.Dual ℝ F)
      (hspan' : Submodule.span ℝ (Set.range fun i : t => form' i) = ⊤),
      HasNonzeroPointResolution (Distribution.ofFun ⊤ (primeSignProduct t prime form') ν' ⊤) by
    exact aux _ rfl s ν form hspan
  intro n
  induction n with
  | zero =>
    intro F _ _ _ _ _ hn t ν' _ form' _
    let _ : Subsingleton F := Module.finrank_zero_iff.mp hn
    have hfun : primeSignProduct t prime form' 0 = 1 := by simp [primeSignProduct]
    have hcompact : IsCompact (Set.univ : Set F) := Set.finite_univ.isCompact
    have hmass : ν'.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨isOpen_univ.measure_ne_zero ν' Set.univ_nonempty, hcompact.measure_lt_top.ne⟩
    rw [signDensity_zero_dimensional_base ν' _
      (primeSignProduct_locallyIntegrableOn t ν' prime form' Set.univ), hfun, mul_one]
    exact HasNonzeroPointResolution.of_nonzero_delta hmass
  | succ n ih =>
    intro F _ _ _ _ _ hn t ν' _ form' hspan'
    let _ : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨e, normal, he, hslope, hrank, hspanKer⟩ :=
      signDensity_choose_transverse_direction (fun i : t => form' i) hspan'
    let slope (i : ι) : ℝ := form' i e
    let lowerForm (i : ι) : Module.Dual ℝ normal.ker := (form' i).comp normal.ker.subtype
    let intercept (i : ι) : normal.ker →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (lowerForm i)
    let split := (signDensitySplitEquiv normal e he).toContinuousLinearEquiv
    obtain ⟨μ, hμ, hmap⟩ := signDensity_exists_product_haar split ν'
    let _ : IsAddHaarMeasure μ := hμ
    let t₀ := t.filter fun i => slope i = 0
    have hspan₀ : Submodule.span ℝ (Set.range fun i : t₀ => lowerForm i) = ⊤ := by
      convert hspanKer using 2
      ext f
      constructor
      · rintro ⟨i, rfl⟩
        have hi := Finset.mem_filter.mp i.property
        exact ⟨⟨⟨i, hi.1⟩, hi.2⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.1, Finset.mem_filter.mpr ⟨i.1.property, i.property⟩⟩, rfl⟩
    have hdim₀ : Module.finrank ℝ normal.ker = n := Nat.succ.inj (hrank.trans hn)
    have hLower₀ := ih hdim₀ t₀ μ lowerForm hspan₀
    have hlower :
        (fun y : normal.ker => ∏ i ∈ t, if slope i = 0 ∧ 0 < intercept i y then
          (prime i : ℝ) else 1) = primeSignProduct t₀ prime lowerForm := by
      funext y
      unfold primeSignProduct
      simp only [t₀, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : slope i = 0 <;> simp [h, intercept]
    have hUpperInt := verticalSignProduct_locallyIntegrableOn t μ (fun i => prime i)
      slope intercept Set.univ
    have hLowerInt := lowerSignProduct_locallyIntegrableOn t μ (fun i => prime i)
      slope intercept Set.univ
    obtain ⟨cones⟩ := ambientCones t μ (fun i => prime i) slope intercept
    have hSlope : ∃ i ∈ t, slope i ≠ 0 := by
      obtain ⟨i, hi⟩ := hslope
      exact ⟨i, i.property, hi⟩
    have hResolved := prime_sign_density_resolution_of_ambient_cones t μ prime hprime hinj
      slope hSlope intercept hUpperInt hLowerInt cones.cones cones.dim cones.ray cones.coeff
      cones.independent cones.ambient (hlower.symm ▸ hLower₀)
    apply hResolved.transport split
    apply signDensity_ofFun_transport_test split (μ.prod volume) ν' hmap
    · intro x
      unfold primeSignProduct verticalSignProduct
      apply Finset.prod_congr rfl
      intro i _
      have hsplit : form' i (split x) = slope i * x.2 + intercept i x.1 := by
        change form' i ((x.1 : F) + x.2 • e) = form' i e * x.2 + form' i (x.1 : F)
        simp [map_add, map_smul, mul_comm, add_comm]
      rw [hsplit]
    · exact hUpperInt
    · exact primeSignProduct_locallyIntegrableOn t ν' prime form' Set.univ

end Erdos269Proof

end

/- Inlined local module SignDensityRealCones. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Finite generation of coordinate sign cones in real linear subspaces. -/
namespace Erdos269Proof

theorem real_coordinateSignSet_hull {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (sign : Fin r → ℝ)
    (hs : ∀ i, sign i ≠ 0) :
    ∃ n : ℕ, ∃ ray : Fin n → W,
      (∀ i, 0 < (coordinatePullingSection sign).comp W.subtype (ray i)) ∧
      coordinateSignSet W sign = (PointedCone.hull ℝ (Set.range ray) : Set W) := by
  classical
  let K := coordinateSignCone W sign
  let Active := {I : Finset (Fin r) // ∃ x ∈ K, x ≠ 0 ∧
    coordinateZeroSubspace W I = Submodule.span ℝ ({x} : Set _)}
  let _ : Fintype Active := Fintype.ofFinite Active
  let equiv := (Fintype.equivFin Active).symm
  let v (i : Fin (Fintype.card Active)) := Classical.choose (equiv i).property
  have hv (i : Fin (Fintype.card Active)) : v i ∈ K ∧ v i ≠ 0 ∧
      coordinateZeroSubspace W (equiv i).val = Submodule.span ℝ ({v i} : Set _) :=
    Classical.choose_spec (equiv i).property
  let ray (i : Fin (Fintype.card Active)) : W := ⟨v i, (hv i).1.1⟩
  refine ⟨_, ray, fun i => coordinatePullingSection_pos hs (hv i).1 (hv i).2.1, ?_⟩
  let T := PointedCone.hull ℝ (Set.range v)
  have hsub : K ⊆ (T : Set _) := by
    apply coordinateSignCone_subset_of_extreme_mem hs T.zero_mem
      (fun _ hx _ hy => T.add_mem hx hy) (fun a ha _ hx => PointedCone.smul_mem T (r := a) ha hx)
    intro x hx hx0 hext
    let I : Active := ⟨Finset.univ.filter (fun i => x i = 0), x, hx, hx0,
      coordinateSignCone_extreme_active_span hs hx hx0 hext⟩
    let j := equiv.symm I
    have hspan : Submodule.span ℝ ({v j} : Set _) = Submodule.span ℝ ({x} : Set _) := by
      rw [← (hv j).2.2, equiv.apply_symm_apply]
      exact coordinateSignCone_extreme_active_span hs hx hx0 hext
    have hxspan : x ∈ Submodule.span ℝ ({v j} : Set _) := by
      rw [hspan]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxspan
    have hprod : 0 < t * coordinatePullingSection sign (v j) := by
      rw [← smul_eq_mul, ← map_smul, ht]
      exact coordinatePullingSection_pos hs hx hx0
    have htpos := pos_of_mul_pos_left hprod (coordinatePullingSection_pos hs (hv j).1 (hv j).2.1).le
    rw [← ht]
    exact PointedCone.smul_mem T htpos.le (PointedCone.subset_hull (Set.mem_range_self j))
  let P : PointedCone ℝ (EuclideanSpace ℝ (Fin r)) := PointedCone.ofConeComb K
    ⟨0, W.zero_mem, by simp⟩ (by
      intro x hx y hy a ha b hb
      have hax := coordinateSignCone_smul hx ha
      have hby := coordinateSignCone_smul hy hb
      refine ⟨W.add_mem hax.1 hby.1, fun i => ?_⟩
      rw [PiLp.add_apply, mul_add]
      exact add_nonneg (hax.2 i) (hby.2 i))
  have hT : T ≤ P := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hv i).1)
  have hK : K = (T : Set _) := Set.Subset.antisymm hsub hT
  let f := W.subtype.restrictScalars (Nonneg ℝ)
  have hf : Submodule.map f (PointedCone.hull ℝ (Set.range ray)) = T := by
    unfold PointedCone.hull
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  ext x
  change ((x : W) : EuclideanSpace ℝ (Fin r)) ∈ K ↔ _
  rw [hK, SetLike.mem_coe, ← hf]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : y = x := Subtype.ext hxy
    exact heq ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Erdos269Proof

end

/- Inlined local module SignDensitySignCell. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Pulling cones and exact Haar weights for real sign cells in any coordinate chart. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

def signDensityClosedCell {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (sign : Fin r → ℝ) : Set E :=
  {x | ∀ i, 0 ≤ sign i * form i x}

def signDensityOpenCell {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (sign : Fin r → ℝ) : Set E :=
  {x | ∀ i, 0 < sign i * form i x}

theorem signDensityClosedCell_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (sign : Fin r → ℝ) (hs : ∀ i, sign i ≠ 0)
    (hsep : ∀ x : E, (∀ i, form i x = 0) → x = 0) :
    ∃ n : ℕ, ∃ ray : Fin n → E, ∃ ℓ : E →ₗ[ℝ] ℝ,
      (∀ i, 0 < ℓ (ray i)) ∧ signDensityClosedCell form sign =
        (PointedCone.hull ℝ (Set.range ray) : Set E) := by
  let eval : E →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap.comp (LinearMap.pi form)
  have heval : Function.Injective eval := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hsep x
    intro i
    exact congrArg (fun y : EuclideanSpace ℝ (Fin r) => y i) hx
  let W := LinearMap.range eval
  let e : E ≃ₗ[ℝ] W := LinearEquiv.ofInjective eval heval
  obtain ⟨n, v, hv, hK⟩ := real_coordinateSignSet_hull W sign hs
  let ray := e.symm ∘ v
  let ℓ := ((coordinatePullingSection sign).comp W.subtype).comp e.toLinearMap
  refine ⟨n, ray, ℓ, ?_, ?_⟩
  · intro i
    simpa only [ℓ, ray, Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using hv i
  let f := e.toLinearMap.restrictScalars (Nonneg ℝ)
  have hf : Submodule.map f (PointedCone.hull ℝ (Set.range ray)) =
      PointedCone.hull ℝ (Set.range v) := by
    unfold PointedCone.hull
    rw [Submodule.map_span, ← Set.range_comp]
    have hfv : f ∘ ray = v := by
      funext i
      exact e.apply_symm_apply _
    rw [hfv]
  ext x
  have hx : x ∈ signDensityClosedCell form sign ↔ e x ∈ coordinateSignSet W sign := by
    constructor
    · intro h
      exact ⟨(e x).property, h⟩
    · intro h
      exact h.2
  rw [hx, hK, SetLike.mem_coe, ← hf]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact e.injective hxy ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem signDensityClosedCell_ae_eq_openCell {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (sign : Fin r → ℝ) (hs : ∀ i, sign i ≠ 0)
    (hnz : ∀ i, form i ≠ 0) (μ : Measure E) [IsAddHaarMeasure μ] :
    signDensityClosedCell form sign =ᵐ[μ] signDensityOpenCell form sign := by
  have hker (i : Fin r) : (form i).ker ≠ ⊤ := fun ht =>
    hnz i (LinearMap.ker_eq_top.mp ht)
  have hbound : μ (⋃ i, ((form i).ker : Set E)) = 0 :=
    measure_iUnion_null (fun i => Measure.addHaar_submodule μ (form i).ker (hker i))
  have hAE : ∀ᵐ x ∂μ, x ∉ ⋃ i, ((form i).ker : Set E) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbound
  filter_upwards [hAE] with x hx

  constructor
  · intro h i
    have hn : form i x ≠ 0 := fun h0 => hx (Set.mem_iUnion.mpr ⟨i, h0⟩)
    exact lt_of_le_of_ne (h i) (Ne.symm (mul_ne_zero (hs i) hn))
  · exact fun h i => (h i).le

structure SignDensityCellCones {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (e : E →L[ℝ] F) (cell : Set E) where
  Index : Type
  [fintype : Fintype Index]
  dim : Index → ℕ
  ray : ∀ s, Fin (dim s) → E
  weight : Index → ℝ
  independent : ∀ s, LinearIndependent ℝ (ray s)
  integral : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ),
    (∫ x in cell, φ (e x) ∂μ) =
      ∑ s, weight s * simplicialConeDistribution 0 (e ∘ ray s) φ

theorem signDensityOpenCell_cones {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (sign : Fin r → ℝ) (hs : ∀ i, sign i ≠ 0)
    (hnz : ∀ i, form i ≠ 0) (hsep : ∀ x : E, (∀ i, form i x = 0) → x = 0)
    (μ : Measure E) [IsAddHaarMeasure μ] (e : E →L[ℝ] F) (he : Function.Injective e) :
    Nonempty (SignDensityCellCones μ e (signDensityOpenCell form sign)) := by
  obtain ⟨n, ray, ℓ, hℓ, hK⟩ := signDensityClosedCell_hull form sign hs hsep
  let d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  refine ⟨{
    Index := pullingTopFaces ray d
    fintype := inferInstance
    dim := fun S => S.val.card
    ray := fun S => pullingFaceRayList ray S.val
    weight := pullingTopFaceWeight ray b μ
    independent := fun S => pullingFaceRayList_linearIndependent ray (pullingTopFace_mem ray S)
    integral := ?_ }⟩
  intro φ
  rw [← Measure.restrict_congr_set (signDensityClosedCell_ae_eq_openCell form sign hs hnz μ), hK]
  exact pullingHaar_integral_eq_sum_cones e he ray ℓ hℓ b μ φ

end Erdos269Proof

end

/- Inlined local module SignDensityCellPartition. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The strict sign cells split Haar pairings of finite sign-dependent weights. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

def signDensityCellSign {r : ℕ} (ε : Fin r → Bool) (i : Fin r) : ℝ :=
  if ε i then 1 else -1

theorem signDensityCellSign_ne_zero {r : ℕ} (ε : Fin r → Bool) (i : Fin r) :
    signDensityCellSign ε i ≠ 0 := by
  cases h : ε i <;> simp [signDensityCellSign, h]

theorem signDensityOpenCell_measurableSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (sign : Fin r → ℝ) :
    MeasurableSet (signDensityOpenCell form sign) := by
  rw [show signDensityOpenCell form sign = ⋂ i, {x | 0 < sign i * form i x} by ext x; simp [signDensityOpenCell]]
  exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const
    (measurable_const.mul (form i).continuous_of_finiteDimensional.measurable))

theorem signDensityOpenCell_sign {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (ε : Fin r → Bool) {x : E}
    (hx : x ∈ signDensityOpenCell form (signDensityCellSign ε)) (i : Fin r) :
    (0 < form i x ↔ ε i = true) ∧ (form i x < 0 ↔ ε i = false) := by
  have h := hx i
  cases he : ε i <;> simp_all [signDensityCellSign, signDensityOpenCell] <;> linarith

theorem signDensityOpenCell_unique {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (x : E) (hx : ∀ i, form i x ≠ 0) :
    ∃! ε : Fin r → Bool, x ∈ signDensityOpenCell form (signDensityCellSign ε) := by
  let ε (i : Fin r) := decide (0 < form i x)
  refine ⟨ε, ?_, ?_⟩
  · intro i
    by_cases hi : 0 < form i x
    · simp [ε, signDensityCellSign, hi]
    · have h := lt_of_le_of_ne (le_of_not_gt hi) (hx i)
      simpa [ε, signDensityCellSign, hi] using h
  · intro η hη
    funext i
    have h := (signDensityOpenCell_sign form η hη i).1
    cases he : η i <;> simp_all [ε]

theorem signDensity_signCell_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {r : ℕ}
    (form : Fin r → E →ₗ[ℝ] ℝ) (hnz : ∀ i, form i ≠ 0)
    (μ : Measure E) [IsAddHaarMeasure μ] (e : E →L[ℝ] F) (he : Function.Injective e)
    (jump : E → ℝ)
    (hconst : ∀ (ε : Fin r → Bool) x y,
      x ∈ signDensityOpenCell form (signDensityCellSign ε) →
      y ∈ signDensityOpenCell form (signDensityCellSign ε) → jump x = jump y) :
    ∃ coeff : (Fin r → Bool) → ℝ, ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ),
      (∫ x, jump x * φ (e x) ∂μ) =
        ∑ ε, coeff ε * ∫ x in signDensityOpenCell form (signDensityCellSign ε), φ (e x) ∂μ := by
  classical
  let cell (ε : Fin r → Bool) := signDensityOpenCell form (signDensityCellSign ε)
  let coeff (ε : Fin r → Bool) :=
    if h : (cell ε).Nonempty then jump (Classical.choose h) else 0
  refine ⟨coeff, fun φ => ?_⟩
  let test (x : E) := φ (e x)
  have hEmb : MeasurableEmbedding e :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)).measurableEmbedding
  let _ : IsFiniteMeasureOnCompacts (Measure.map e μ) := by
    simpa only [Measure.restrict_univ] using pullingHaar_map_restrict_finiteOnCompacts e he μ Set.univ
  have htest : Integrable test μ := hEmb.integrable_map_iff.mp
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
  have hm (ε : Fin r → Bool) : MeasurableSet (cell ε) :=
    signDensityOpenCell_measurableSet form _
  have hAE : ∀ᵐ x ∂μ, x ∉ ⋃ i, ((form i).ker : Set E) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using (measure_iUnion_null (μ := μ)
      (fun i => Measure.addHaar_submodule μ (form i).ker (fun h => hnz i (LinearMap.ker_eq_top.mp h))))
  have hpoint : (fun x => jump x * test x) =ᵐ[μ]
      fun x => ∑ ε, (cell ε).indicator (fun y => coeff ε * test y) x := by
    filter_upwards [hAE] with x hx
    obtain ⟨ε, hε, huniq⟩ := signDensityOpenCell_unique form x
      (fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩))
    rw [Finset.sum_eq_single ε, Set.indicator_of_mem hε]
    · have hne : (cell ε).Nonempty := ⟨x, hε⟩
      rw [show coeff ε = jump (Classical.choose hne) from dite_eq_left hne]
      rw [hconst ε x _ hε (Classical.choose_spec hne)]
    · intro η _ hη
      exact Set.indicator_of_notMem (fun h => hη (huniq η h)) _
    · simp
  change (∫ x, jump x * test x ∂μ) = _
  rw [integral_congr_ae hpoint, integral_finsetSum _ (fun ε _ => (htest.const_mul _).indicator (hm ε))]
  apply Finset.sum_congr rfl
  intro ε _
  rw [integral_indicator (hm ε), integral_const_mul]

end Erdos269Proof

end

/- Inlined local module SignDensityGraphCones. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Finite pulling cones for graph integrals with sign-dependent weights. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

theorem signDensity_forms_refine {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (s : Finset ι) (form : ι → E →ₗ[ℝ] ℝ) :
    ∃ r : ℕ, ∃ refined : Fin r → E →ₗ[ℝ] ℝ,
      (∀ j, refined j ≠ 0) ∧ (∀ x, (∀ j, refined j x = 0) → x = 0) ∧
      (∀ i ∈ s, form i ≠ 0 → ∃ j, refined j = form i) := by
  classical
  let b := Module.finBasis ℝ E
  let base := Finset.univ.image b.coord
  let P := (s.image form ∪ base).filter (· ≠ 0)
  let equiv := P.equivFin.symm
  let refined (j : Fin P.card) : E →ₗ[ℝ] ℝ := equiv j
  have hrange (f : E →ₗ[ℝ] ℝ) (hf : f ∈ P) : ∃ j, refined j = f := by
    exact ⟨equiv.symm ⟨f, hf⟩, congrArg Subtype.val (equiv.apply_symm_apply ⟨f, hf⟩)⟩
  refine ⟨P.card, refined, fun j => (Finset.mem_filter.mp (equiv j).property).2, ?_, ?_⟩
  · intro x hx
    apply b.repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply]
    by_cases hj : b.coord j = 0
    · simp [hj]
    have hmem : b.coord j ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hj⟩
    obtain ⟨k, hk⟩ := hrange _ hmem
    rw [← hk]
    exact hx k
  · intro i hi hn
    exact hrange _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), hn⟩)

structure SignDensityWeightedGraphCones {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (e : E →L[ℝ] F) (jump : E → ℝ) where
  Index : Type
  [fintype : Fintype Index]
  dim : Index → ℕ
  ray : ∀ s, Fin (dim s) → E
  weight : Index → ℝ
  independent : ∀ s, LinearIndependent ℝ (ray s)
  integral : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ),
    (∫ x, jump x * φ (e x) ∂μ) =
      ∑ s, weight s * simplicialConeDistribution 0 (e ∘ ray s) φ

theorem signDensity_weightedGraph_cones {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [IsAddHaarMeasure μ] (e : E →L[ℝ] F) (he : Function.Injective e)
    (jump : E → ℝ) (s : Finset ι) (form : ι → E →ₗ[ℝ] ℝ)
    (hconst : ∀ x y : E, (∀ i ∈ s, (0 < form i x ↔ 0 < form i y) ∧
      (form i x < 0 ↔ form i y < 0)) → jump x = jump y) :
    Nonempty (SignDensityWeightedGraphCones μ e jump) := by
  classical
  obtain ⟨r, refined, hnz, hsep, hcontains⟩ := signDensity_forms_refine s form
  have hcellConst (ε : Fin r → Bool) (x y : E)
      (hx : x ∈ signDensityOpenCell refined (signDensityCellSign ε))
      (hy : y ∈ signDensityOpenCell refined (signDensityCellSign ε)) : jump x = jump y := by
    apply hconst x y
    intro i hi
    by_cases hf : form i = 0
    · simp [hf]
    obtain ⟨j, hj⟩ := hcontains i hi hf
    rw [← hj]
    exact ⟨((signDensityOpenCell_sign refined ε hx j).1).trans
        (signDensityOpenCell_sign refined ε hy j).1.symm,
      ((signDensityOpenCell_sign refined ε hx j).2).trans
        (signDensityOpenCell_sign refined ε hy j).2.symm⟩
  obtain ⟨coeff, hcoeff⟩ := signDensity_signCell_integral refined hnz μ e he jump hcellConst
  let roster (ε : Fin r → Bool) := Classical.choice
    (signDensityOpenCell_cones refined _ (signDensityCellSign_ne_zero ε) hnz hsep μ e he)
  let _ (ε : Fin r → Bool) : Fintype (roster ε).Index := (roster ε).fintype
  refine ⟨{
    Index := Σ ε, (roster ε).Index
    fintype := inferInstance
    dim := fun p => (roster p.1).dim p.2
    ray := fun p => (roster p.1).ray p.2
    weight := fun p => coeff p.1 * (roster p.1).weight p.2
    independent := fun p => (roster p.1).independent p.2
    integral := ?_ }⟩
  intro φ
  rw [hcoeff φ, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro ε _
  rw [(roster ε).integral φ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_assoc]

end Erdos269Proof

end

/- Inlined local module StepProductJumps. -/
section




/-! The grouped mass of a finite step packet at a knot. -/

namespace Erdos269Proof

open Filter Set
open scoped Topology

noncomputable def stepPacketJumpAt (jumps : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (jumps.map fun p => if p.1 = x then p.2 else 0).sum

theorem stepPacketValue_eventually (jumps : List (ℝ × ℝ)) (x : ℝ) :
    ∃ c : ℝ, ∀ᶠ t in 𝓝 x, stepPacketValue jumps t =
      c + stepPacketJumpAt jumps x * strictStep x t := by
  classical
  induction jumps with
  | nil => exact ⟨0, Eventually.of_forall fun t => by simp [stepPacketValue, stepPacketJumpAt]⟩
  | cons p tail ih =>
    obtain ⟨c, hc⟩ := ih
    rcases lt_trichotomy p.1 x with h | h | h
    · refine ⟨p.2 + c, ?_⟩
      filter_upwards [hc, eventually_gt_nhds h] with t ht hpt
      simp only [stepPacketValue, stepPacketJumpAt, List.map_cons, List.sum_cons] at ht ⊢
      rw [ht]
      simp [strictStep, hpt, h.ne, add_assoc]
    · refine ⟨c, ?_⟩
      filter_upwards [hc] with t ht
      simp only [stepPacketValue, stepPacketJumpAt, List.map_cons, List.sum_cons] at ht ⊢
      simp only [ht, h, ↓reduceIte]
      ring
    · refine ⟨c, ?_⟩
      filter_upwards [hc, eventually_lt_nhds h] with t ht htp
      simp only [stepPacketValue, stepPacketJumpAt, List.map_cons, List.sum_cons] at ht ⊢
      rw [ht]
      simp [strictStep, not_lt_of_ge htp.le, h.ne.symm]

noncomputable def stepLeftAt (p : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  if p.1 < x then p.2.2 else p.2.1

noncomputable def stepRightAt (p : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  if p.1 ≤ x then p.2.2 else p.2.1

private theorem step_factor_eventually (p : ℝ × ℝ × ℝ) (x : ℝ) :
    ∀ᶠ t in 𝓝 x, p.2.1 + (p.2.2 - p.2.1) * strictStep p.1 t =
      if x < t then stepRightAt p x else stepLeftAt p x := by
  rcases lt_trichotomy p.1 x with h | h | h
  · filter_upwards [eventually_gt_nhds h] with t ht
    simp [strictStep, stepRightAt, stepLeftAt, h, h.le, ht]
  · exact Eventually.of_forall fun t => by
      by_cases ht : x < t <;> simp [strictStep, stepRightAt, stepLeftAt, h, ht]
  · filter_upwards [eventually_lt_nhds h] with t ht
    simp [strictStep, stepRightAt, stepLeftAt, not_lt_of_ge ht.le, not_le_of_gt h, not_lt_of_ge h.le]

theorem stepProduct_eventually_side (steps : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    ∀ᶠ t in 𝓝 x, (steps.map fun p => p.2.1 + (p.2.2 - p.2.1) * strictStep p.1 t).prod =
      if x < t then (steps.map fun p => stepRightAt p x).prod
      else (steps.map fun p => stepLeftAt p x).prod := by
  induction steps with
  | nil => exact Eventually.of_forall fun _ => by simp
  | cons p tail ih =>
    filter_upwards [ih, step_factor_eventually p x] with t ht hp
    simp only [List.map_cons, List.prod_cons] at ht ⊢
    rw [hp, ht]
    split <;> simp_all only [↓reduceIte]

theorem stepProductJumps_jumpAt (steps : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    stepPacketJumpAt (stepProductJumps steps) x =
      (steps.map fun p => stepRightAt p x).prod - (steps.map fun p => stepLeftAt p x).prod := by
  obtain ⟨c, hc⟩ := stepPacketValue_eventually (stepProductJumps steps) x
  have h : ∀ᶠ t in 𝓝 x,
      (steps.map fun p => p.2.1).prod + c + stepPacketJumpAt (stepProductJumps steps) x * strictStep x t =
        if x < t then (steps.map fun p => stepRightAt p x).prod
        else (steps.map fun p => stepLeftAt p x).prod := by
    filter_upwards [hc, stepProduct_eventually_side steps x] with t ht hd
    simpa only [stepProduct_eq_packet, ht, add_assoc] using hd
  have hl := h.self_of_nhds
  simp only [strictStep, lt_irrefl, ↓reduceIte, mul_zero, add_zero] at hl
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hp : x < x + r / 2 := by linarith
  have hpdist : dist (x + r / 2) x < r := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp)]; linarith
  have hu := hball hpdist
  simp only [strictStep, hp, ↓reduceIte, mul_one] at hu
  linarith only [hu, hl]

end Erdos269Proof

end

/- Inlined local module StepProductGrouped. -/
section



/-! Group signed point masses of a product of steps by its distinct input knots. -/

namespace Erdos269Proof

open MeasureTheory

theorem stepPacket_sum_eq_sum_keys (jumps : List (ℝ × ℝ)) (s : Finset ℝ)
    (hs : ∀ q ∈ jumps, q.1 ∈ s) (f : ℝ → ℝ) :
    (jumps.map fun q => q.2 * f q.1).sum =
      ∑ x ∈ s, stepPacketJumpAt jumps x * f x := by
  classical
  induction jumps with
  | nil => simp [stepPacketJumpAt]
  | cons q l ih =>
    have hq : q.1 ∈ s := hs q (List.mem_cons_self ..)
    have hl : ∀ p ∈ l, p.1 ∈ s := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    have hsingle : (∑ x ∈ s, (if q.1 = x then q.2 else 0) * f x) = q.2 * f q.1 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hq, ↓reduceIte]
    simp only [stepPacketJumpAt, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [hsingle]
    congr 1
    exact ih hl

theorem stepProductJumps_jumpAt_eq_zero_outside {steps : List (ℝ × ℝ × ℝ)} {x : ℝ}
    (hx : x ∉ steps.map Prod.fst) : stepPacketJumpAt (stepProductJumps steps) x = 0 := by
  rw [stepProductJumps_jumpAt]
  apply sub_eq_zero.mpr
  congr 1
  apply List.map_congr_left
  intro p hp
  have hne : p.1 ≠ x := fun h => hx (List.mem_map.mpr ⟨p, hp, h⟩)
  simp only [stepRightAt, stepLeftAt, le_iff_lt_or_eq, hne, or_false]

theorem stepProductJumps_pairing_eq_grouped (steps : List (ℝ × ℝ × ℝ)) (f : ℝ → ℝ) :
    ((stepProductJumps steps).map fun q => q.2 * f q.1).sum =
      ∑ x ∈ (steps.map Prod.fst).toFinset,
        (((steps.map fun p => stepRightAt p x).prod) - (steps.map fun p => stepLeftAt p x).prod) * f x := by
  classical
  let s := (steps.map Prod.fst).toFinset ∪ ((stepProductJumps steps).map Prod.fst).toFinset
  have hs (q : ℝ × ℝ) (hq : q ∈ stepProductJumps steps) : q.1 ∈ s :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩))
  rw [stepPacket_sum_eq_sum_keys _ s hs]
  have hsum : (∑ x ∈ (steps.map Prod.fst).toFinset, stepPacketJumpAt (stepProductJumps steps) x * f x) =
      ∑ x ∈ s, stepPacketJumpAt (stepProductJumps steps) x * f x := by
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    rw [stepProductJumps_jumpAt_eq_zero_outside (fun h => hx (List.mem_toFinset.mpr h)), zero_mul]
  rw [← hsum]
  simp only [stepProductJumps_jumpAt]

end Erdos269Proof

end

/- Inlined local module SignFiberGrouped. -/
section


/-! Explicit jump of a sign-product fiber at a transverse root. -/

namespace Erdos269Proof

open MeasureTheory

theorem affineSignStep_sides (p a b x : ℝ) :
    stepRightAt (affineSignStep p a b) x =
      (if 0 < a * x + b ∨ (a * x + b = 0 ∧ 0 < a) then p else 1) ∧
    stepLeftAt (affineSignStep p a b) x =
      (if 0 < a * x + b ∨ (a * x + b = 0 ∧ a < 0) then p else 1) := by
  let k := -b / a
  by_cases ha : a = 0
  · subst a
    constructor <;> simp [affineSignStep, stepLeftAt, stepRightAt]
  have hline : a * (x - k) = a * x + b := by dsimp [k]; field_simp; ring
  have hzero : a * x + b = 0 ↔ x = k := by
    rw [← hline, mul_eq_zero, sub_eq_zero]
    simp [ha]
  rcases lt_or_gt_of_ne ha with hn | hp
  · have hpos : 0 < a * x + b ↔ x < k := by
      rw [← hline, mul_pos_iff]
      simp [hn, not_lt_of_ge hn.le, sub_neg]
    have hle : x < k ∨ x = k ↔ x ≤ k := le_iff_lt_or_eq.symm
    constructor
    · simp only [affineSignStep, stepRightAt, hpos, hn, ha, not_lt_of_ge hn.le,
        or_false, false_and, and_false, ↓reduceIte]
      change (if k ≤ x then 1 else p) = if x < k then p else 1
      by_cases hx : x < k
      · simp [hx, not_le_of_gt hx]
      · simp [hx, le_of_not_gt hx]
    · simp only [affineSignStep, stepLeftAt, hpos, hzero, hn, ha, not_lt_of_ge hn.le,
        or_false, and_true, false_and, ↓reduceIte, hle]
      change (if k < x then 1 else p) = if x ≤ k then p else 1
      by_cases hx : k < x
      · simp [hx, not_le_of_gt hx]
      · simp [hx, le_of_not_gt hx]
  · have hpos : 0 < a * x + b ↔ k < x := by
      rw [← hline, mul_pos_iff]
      simp [hp, not_lt_of_ge hp.le, sub_pos]
    have hle : k < x ∨ x = k ↔ k ≤ x := by rw [le_iff_lt_or_eq, eq_comm]
    constructor
    · simp [affineSignStep, stepRightAt, hpos, hzero, hp, ha, not_lt_of_ge hp.le, hle, k]
    · simp [affineSignStep, stepLeftAt, hpos, hp, ha, not_lt_of_ge hp.le, k]

noncomputable def affineSignJumpAt {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) (x : ℝ) : ℝ :=
  (∏ i ∈ s, if 0 < a i * x + b i ∨ (a i * x + b i = 0 ∧ 0 < a i) then p i else 1) -
  (∏ i ∈ s, if 0 < a i * x + b i ∨ (a i * x + b i = 0 ∧ a i < 0) then p i else 1)

noncomputable def affineSignTransverseRoots {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) : Finset ℝ := by
  classical
  exact (s.filter fun i => a i ≠ 0).image fun i => -b i / a i

theorem affineSignJumpAt_eq_zero_outside {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) {x : ℝ}
    (hx : x ∉ affineSignTransverseRoots s a b) : affineSignJumpAt s p a b x = 0 := by
  classical
  unfold affineSignJumpAt
  apply sub_eq_zero.mpr
  apply Finset.prod_congr rfl
  intro i hi
  by_cases ha : a i = 0
  · simp [ha]
  · have hz : a i * x + b i ≠ 0 := by
      intro h
      apply hx
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩, ?_⟩
      rw [div_eq_iff ha]
      linarith only [h]
    simp [hz]

theorem affineSignJumps_pairing_eq_grouped {ι : Type*} (s : Finset ι) (p a b : ι → ℝ)
    (f : ℝ → ℝ) :
    ((affineSignJumps s p a b).map fun q => q.2 * f q.1).sum =
      ∑ u ∈ affineSignTransverseRoots s a b, affineSignJumpAt s p a b u * f u := by
  classical
  rw [affineSignJumps, stepProductJumps_pairing_eq_grouped]
  have hkeys :
      ((s.toList.map fun i => affineSignStep (p i) (a i) (b i)).map Prod.fst).toFinset =
        s.image (fun i => -b i / a i) := by
    ext u
    simp only [List.map_map, Function.comp_def, List.mem_toFinset, List.mem_map,
      Finset.mem_toList, Finset.mem_image, affineSignStep]
  rw [hkeys]
  simp only [List.map_map, Function.comp_def, Finset.prod_map_toList, affineSignStep_sides,
    affineSignJumpAt]
  symm
  apply Finset.sum_subset (Finset.image_subset_image (Finset.filter_subset _ _))
  intro u _ hu
  rw [← affineSignJumpAt, affineSignJumpAt_eq_zero_outside s p a b hu, zero_mul]

end Erdos269Proof

end

/- Inlined local module SignFiberWallGraphs. -/
section




/-! The sign-product derivative is an exact sum over its transverse wall graphs. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def affineSignGraphMaps (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) :
    Finset (E →L[ℝ] ℝ) := by
  classical
  exact (s.filter fun i => a i ≠ 0).image fun i => (a i)⁻¹ • (-b i)

theorem affineSignGraphMaps_image_eq (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (y : E) :
    (affineSignGraphMaps s a b).image (fun g => g y) =
      affineSignTransverseRoots s a (fun i => b i y) := by
  classical
  simp only [affineSignGraphMaps, affineSignTransverseRoots, Finset.image_image,
    Function.comp_def, smul_apply, neg_apply, smul_eq_mul, div_eq_inv_mul]

theorem affineSignJumpAt_eq_of_wall_signs (s : Finset ι) (p a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ) (x y : E)
    (hpos : ∀ i ∈ s, 0 < wallPhaseMap a b g i x ↔ 0 < wallPhaseMap a b g i y)
    (hzero : ∀ i ∈ s, wallPhaseMap a b g i x = 0 ↔ wallPhaseMap a b g i y = 0) :
    affineSignJumpAt s p a (fun i => b i x) (g x) =
      affineSignJumpAt s p a (fun i => b i y) (g y) := by
  have hp (i : ι) (hi : i ∈ s) :
      0 < a i * g x + b i x ↔ 0 < a i * g y + b i y :=
    by simpa only [wallPhaseMap_apply] using hpos i hi
  have hz (i : ι) (hi : i ∈ s) :
      a i * g x + b i x = 0 ↔ a i * g y + b i y = 0 :=
    by simpa only [wallPhaseMap_apply] using hzero i hi
  unfold affineSignJumpAt
  congr 1 <;> apply Finset.prod_congr rfl <;> intro i hi <;>
    simp only [hp i hi, hz i hi]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem vertical_distribution_derivative_signProduct_wall_graphs
    (s : Finset ι) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (hf : LocallyIntegrableOn (verticalSignProduct s prime a (fun y i => b i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
      (Distribution.ofFun ⊤ (verticalSignProduct s prime a (fun y i => b i y)) (μ.prod volume) ⊤) φ =
      ∫ y, ∑ g ∈ affineSignGraphMaps s a b,
        affineSignJumpAt s prime a (fun i => b i y) (g y) * φ (y, g y) ∂μ := by
  rw [vertical_distribution_derivative_signProduct s prime a _ hf φ]
  apply integral_congr_ae
  filter_upwards [ae_evaluation_injOn_finset_clm μ (affineSignGraphMaps s a b)] with y hy
  rw [affineSignJumps_pairing_eq_grouped s prime a (fun i => b i y) (fun t => φ (y, t)),
    ← affineSignGraphMaps_image_eq s a b y]
  exact Finset.sum_image hy

end Erdos269Proof

end

/- Inlined local module SignDensityAmbientGeometry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual grouped transverse jumps have a finite ambient cone roster. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

theorem signDensityAmbientCones_of_wallGraph_pairing.{u, v} {ι : Type v} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [IsAddHaarMeasure μ]
    (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (hpairing : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ),
      Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
        (Distribution.ofFun ⊤ (verticalSignProduct s prime a (fun y i => b i y)) (μ.prod volume) ⊤) φ =
        ∑ g ∈ affineSignGraphMaps s a b,
          ∫ y, affineSignJumpAt s prime a (fun i => b i y) (g y) * φ (y, g y) ∂μ) :
    Nonempty (SignDensityAmbientCones.{u, v, u} s μ prime a b) := by
  classical
  let walls := affineSignGraphMaps s a b
  let embed (g : walls) : E →L[ℝ] (E × ℝ) := (ContinuousLinearMap.id ℝ E).prod g.val
  let jump (g : walls) (y : E) := affineSignJumpAt s prime a (fun i => b i y) (g.val y)
  have hinj (g : walls) : Function.Injective (embed g) := fun _ _ h => congrArg Prod.fst h
  have hconst (g : walls) (x y : E)
      (h : ∀ i ∈ s, (0 < wallPhaseMap a b g.val i x ↔ 0 < wallPhaseMap a b g.val i y) ∧
        (wallPhaseMap a b g.val i x < 0 ↔ wallPhaseMap a b g.val i y < 0)) :
      jump g x = jump g y := by
    apply affineSignJumpAt_eq_of_wall_signs s prime a b g.val x y (fun i hi => (h i hi).1)
    intro i hi
    rcases h i hi with ⟨hp, hn⟩
    constructor <;> intro hz
    · by_contra h0
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · exact (lt_irrefl (0 : ℝ)) (hz ▸ hn.mpr hneg)
      · exact (lt_irrefl (0 : ℝ)) (hz ▸ hp.mpr hpos)
    · by_contra h0
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · exact (lt_irrefl (0 : ℝ)) (hz ▸ hn.mp hneg)
      · exact (lt_irrefl (0 : ℝ)) (hz ▸ hp.mp hpos)
  let roster (g : walls) := Classical.choice (signDensity_weightedGraph_cones μ (embed g)
    (hinj g) (jump g) s (fun i => (wallPhaseMap a b g.val i).toLinearMap) (hconst g))
  let _ (g : walls) : Fintype (roster g).Index := (roster g).fintype
  let Index := Σ g : walls, (roster g).Index
  refine ⟨{
    Index := Index
    cones := Finset.univ
    dim := fun p => (roster p.1).dim p.2
    ray := fun p => embed p.1 ∘ (roster p.1).ray p.2
    coeff := fun p => (roster p.1).weight p.2
    independent := fun p _ => (roster p.1).independent p.2
    ambient := ?_ }⟩
  ext φ
  rw [hpairing φ]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Fintype.sum_sigma, ← Finset.sum_attach walls, Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro g _
  exact (roster g).integral φ

end Erdos269Proof

end

/- Inlined local module SignFiberWallIntegral. -/
section


/-! Each graph term in the sign-product derivative is integrable on the transverse base. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem signWallGraph_test_integrable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (g : E →L[ℝ] ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Integrable (fun y => φ (y, g y)) μ := by
  have hf : Continuous (fun y => φ (y, g y)) :=
    φ.contDiff.continuous.comp (continuous_id.prodMk g.continuous)
  have hcompact : IsCompact (Prod.fst '' tsupport φ) :=
    φ.hasCompactSupport.image continuous_fst
  apply hf.integrable_of_hasCompactSupport
  refine hcompact.of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ hcompact.isClosed
  intro y hy
  exact ⟨(y, g y), subset_closure hy, rfl⟩

private theorem signWallSide_test_integrable (s : Finset ι) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (side : ι → Prop) [∀ i, Decidable (side i)]
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Integrable (fun y =>
      (∏ i ∈ s, if 0 < a i * g y + b i y ∨ (a i * g y + b i y = 0 ∧ side i) then prime i else 1) *
        φ (y, g y)) μ := by
  let sign (i : ι) (y : E) :=
    if 0 < a i * g y + b i y ∨ (a i * g y + b i y = 0 ∧ side i) then prime i else 1
  have hm (i : ι) : Measurable (sign i) := by
    have hc : Measurable (fun y => a i * g y + b i y) :=
      (measurable_const.mul g.continuous.measurable).add (b i).continuous.measurable
    have hset : MeasurableSet {y : E | 0 < a i * g y + b i y ∨ (a i * g y + b i y = 0 ∧ side i)} := by
      by_cases hi : side i
      · simp only [hi, and_true]
        change MeasurableSet ({y : E | 0 < a i * g y + b i y} ∪ {y : E | a i * g y + b i y = 0})
        exact (measurableSet_lt measurable_const hc).union (measurableSet_eq_fun hc measurable_const)
      · simpa only [hi, and_false, or_false] using measurableSet_lt measurable_const hc
    exact Measurable.ite hset measurable_const measurable_const
  have hprod : Measurable (fun y => ∏ i ∈ s, sign i y) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hm i).mul ih
  refine (signWallGraph_test_integrable μ g φ).bdd_mul (c := ∏ i ∈ s, max 1 ‖prime i‖)
    hprod.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  show ‖∏ i ∈ s, sign i y‖ ≤ ∏ i ∈ s, max 1 ‖prime i‖
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i hi
  by_cases h : 0 < a i * g y + b i y ∨ (a i * g y + b i y = 0 ∧ side i)
  · simp [sign, h]
  · simp [sign, h]

theorem affineSignJumpAt_wall_test_integrable (s : Finset ι) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Integrable (fun y => affineSignJumpAt s prime a (fun i => b i y) (g y) * φ (y, g y)) μ := by
  simp_rw [affineSignJumpAt, sub_mul]
  exact (signWallSide_test_integrable s μ prime a b g (fun i => 0 < a i) φ).sub
    (signWallSide_test_integrable s μ prime a b g (fun i => a i < 0) φ)

theorem vertical_distribution_derivative_signProduct_wall_integrals
    [FiniteDimensional ℝ E]
    (s : Finset ι) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (hf : LocallyIntegrableOn (verticalSignProduct s prime a (fun y i => b i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Distribution.lineDerivCLM ((0 : E), (1 : ℝ))
      (Distribution.ofFun ⊤ (verticalSignProduct s prime a (fun y i => b i y)) (μ.prod volume) ⊤) φ =
      ∑ g ∈ affineSignGraphMaps s a b,
        ∫ y, affineSignJumpAt s prime a (fun i => b i y) (g y) * φ (y, g y) ∂μ := by
  rw [vertical_distribution_derivative_signProduct_wall_graphs s μ prime a b hf φ,
    integral_finsetSum _ (fun g _ => affineSignJumpAt_wall_test_integrable s μ prime a b g φ)]

end Erdos269Proof

end

/- Inlined local module SignDensityActualCones. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The geometric input to the sign-density induction follows from the actual wall jumps. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

theorem signDensityAmbientCones_exists.{u, v} {ι : Type v} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [IsAddHaarMeasure μ]
    (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) :
    Nonempty (SignDensityAmbientCones.{u, v, u} s μ prime a b) :=
  signDensityAmbientCones_of_wallGraph_pairing s μ prime a b
    (vertical_distribution_derivative_signProduct_wall_integrals s μ prime a b
      (verticalSignProduct_locallyIntegrableOn s μ prime a b Set.univ))

theorem prime_sign_density_resolution_of_spanning_forms {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (μ : Measure E) [IsAddHaarMeasure μ]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (form : ι → Module.Dual ℝ E)
    (hspan : Submodule.span ℝ (Set.range fun i : s => form i) = ⊤) :
    HasNonzeroPointResolution (Distribution.ofFun ⊤ (primeSignProduct s prime form) μ ⊤) :=
  prime_sign_density_resolution signDensityAmbientCones_exists prime hprime hinj s μ form hspan

end Erdos269Proof

end

/- Inlined local module OrdinaryWallJump. -/
section


/-! The linear jump of the weighted minimum at an adjacent exchange of clock labels. -/

namespace Erdos269Proof

private theorem clockDigitSum_append_for_wall (before after : List (ℝ × ℝ)) :
    clockDigitSum (before ++ after) =
      (after.map Prod.fst).prod * clockDigitSum before + clockDigitSum after := by
  induction before with
  | nil => simp [clockDigitSum]
  | cons a before ih =>
    simp only [List.cons_append, clockDigitSum, List.map_append, List.prod_append, ih]
    ring

theorem clockDigitSum_adjacent_swap {ι : Type*} (prime phase : ι → ℝ)
    (before after : List ι) (p q : ι) :
    clockDigitSum ((before ++ p :: q :: after).map (fun i => (prime i, phase i))) -
        clockDigitSum ((before ++ q :: p :: after).map (fun i => (prime i, phase i))) =
      (prime p - 1) * (prime q - 1) * (after.map prime).prod * (phase p - phase q) := by
  simp only [List.map_append, clockDigitSum_append_for_wall, List.map_cons, clockDigitSum,
    List.prod_cons, List.map_map, Function.comp_def]
  ring

section ContinuousLinear

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def clockOrderFunctional (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ) :
    List ι → V →L[ℝ] ℝ
  | [] => 0
  | i :: after =>
    ((prime i - 1) * (after.map prime).prod) • phase i + clockOrderFunctional prime phase after

theorem clockOrderFunctional_apply (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (order : List ι) (x : V) :
    clockOrderFunctional prime phase order x =
      clockDigitSum (order.map (fun i => (prime i, phase i x))) := by
  induction order with
  | nil => simp [clockOrderFunctional, clockDigitSum]
  | cons i tail ih =>
    simp only [clockOrderFunctional, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, ih, List.map_cons, clockDigitSum, List.map_map, Function.comp_def]
    ring

theorem clockOrderFunctional_eq_weightedMinimum [DecidableEq ι]
    (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ) (order : List ι) (x : V)
    (hn : order.Nodup) (hs : order.Pairwise fun i j => phase i x ≤ phase j x) :
    clockOrderFunctional prime phase order x =
      forcingWeightedMinimum prime (fun i => phase i x) order.toFinset := by
  rw [clockOrderFunctional_apply]
  exact chronological_clockDigitSum_eq_weightedMinimum prime _ order hn hs

/-- The jump oriented from the chamber p before q to the chamber q before p. -/
theorem clockOrderFunctional_adjacent_jump (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (before after : List ι) (p q : ι) :
    clockOrderFunctional prime phase (before ++ q :: p :: after) -
        clockOrderFunctional prime phase (before ++ p :: q :: after) =
      (-((prime p - 1) * (prime q - 1) * (after.map prime).prod)) • (phase p - phase q) := by
  ext x
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    clockOrderFunctional_apply]
  linear_combination -(clockDigitSum_adjacent_swap prime (fun i => phase i x) before after p q)

theorem clockOrderFunctional_adjacent_jump_norm (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (before after : List ι) (p q : ι) (hp : 1 ≤ prime p) (hq : 1 ≤ prime q)
    (ha : ∀ i ∈ after, 0 ≤ prime i) :
    ‖clockOrderFunctional prime phase (before ++ q :: p :: after) -
        clockOrderFunctional prime phase (before ++ p :: q :: after)‖ =
      ((prime p - 1) * (prime q - 1) * (after.map prime).prod) * ‖phase p - phase q‖ := by
  have hprod : 0 ≤ (after.map prime).prod := by
    apply List.prod_nonneg
    intro a ha'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha'
    exact ha i hi
  have hweight : 0 ≤ (prime p - 1) * (prime q - 1) * (after.map prime).prod :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)) hprod
  rw [clockOrderFunctional_adjacent_jump, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hweight]

end ContinuousLinear

/-- In a sorted word with a single tied pair, the labels after that pair are exactly those strictly
above its tied phase. -/
theorem clock_after_labels_eq_filter {ι : Type*} [DecidableEq ι]
    (phase : ι → ℝ) (before after : List ι) (p q : ι)
    (hn : (before ++ p :: q :: after).Nodup)
    (hs : (before ++ p :: q :: after).Pairwise fun i j => phase i ≤ phase j)
    (htie : phase p = phase q) (hother : ∀ i ∈ after, i ≠ p → i ≠ q → phase i ≠ phase p) :
    after.toFinset = (before ++ p :: q :: after).toFinset.filter (fun i => phase p < phase i) := by
  classical
  have hn' : (p :: q :: after).Nodup := (List.pairwise_append.mp hn).2.1
  have hstail := (List.pairwise_append.mp hs).2.1
  have hbefore := (List.pairwise_append.mp hs).2.2
  have hpout : p ∉ after := fun h => (List.nodup_cons.mp hn').1 (by simp [h])
  have hqout : q ∉ after := (List.nodup_cons.mp (List.nodup_cons.mp hn').2).1
  ext i
  simp only [List.mem_toFinset, Finset.mem_filter]
  constructor
  · intro hi
    have hp : phase p ≤ phase i := (List.pairwise_cons.mp hstail).1 _ (by simp [hi])
    have hne := hother i hi (fun h => hpout (h ▸ hi)) (fun h => hqout (h ▸ hi))
    exact ⟨by simp [hi], lt_of_le_of_ne hp (Ne.symm hne)⟩
  · rintro ⟨hi, hlt⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact (not_lt_of_ge (hbefore _ hi _ (by simp)) hlt).elim
    · simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · exact (lt_irrefl _ hlt).elim
      · exact ((lt_irrefl _) (by rwa [htie] at hlt)).elim
      · exact hi

/-- The coefficient uses the product of all primes with phase strictly above the tied pair. -/
theorem clock_after_product_eq_filter {ι : Type*} [DecidableEq ι]
    (prime phase : ι → ℝ) (before after : List ι) (p q : ι)
    (hn : (before ++ p :: q :: after).Nodup)
    (hs : (before ++ p :: q :: after).Pairwise fun i j => phase i ≤ phase j)
    (htie : phase p = phase q) (hother : ∀ i ∈ after, i ≠ p → i ≠ q → phase i ≠ phase p) :
    (after.map prime).prod =
      ∏ i ∈ (before ++ p :: q :: after).toFinset.filter (fun i => phase p < phase i), prime i := by
  have htail : (p :: q :: after).Nodup := (List.pairwise_append.mp hn).2.1
  have hafter := (List.nodup_cons.mp (List.nodup_cons.mp htail).2).2
  rw [← clock_after_labels_eq_filter phase before after p q hn hs htie hother]
  exact (List.prod_toFinset prime hafter).symm

end Erdos269Proof

end

/- Inlined local module OrdinaryWallSignSlice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The remaining coordinate forms and the prime sign density on an ordinary wall. -/

namespace Erdos269Proof

section LinearSlice

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

def zeroPairSlice (form : ι → V →ₗ[ℝ] ℝ) (p q : ι) : Submodule ℝ V :=
  (form p).ker ⊓ (form q).ker

def zeroPairSliceForm (form : ι → V →ₗ[ℝ] ℝ) (p q : ι) (k : ι) :
    zeroPairSlice form p q →ₗ[ℝ] ℝ :=
  (form k).comp (zeroPairSlice form p q).subtype

theorem zeroPairSliceForm_apply (form : ι → V →ₗ[ℝ] ℝ) (p q k : ι)
    (x : zeroPairSlice form p q) : zeroPairSliceForm form p q k x = form k x := rfl

/-- A label vanishes on the slice exactly when its coordinate covector belongs to the pair plane. -/
theorem zeroPairSliceForm_eq_zero_iff (form : ι → V →ₗ[ℝ] ℝ) (p q k : ι) :
    zeroPairSliceForm form p q k = 0 ↔
      form k ∈ Submodule.span ℝ ({form p, form q} : Set (V →ₗ[ℝ] ℝ)) := by
  constructor
  · intro hz
    let a : Fin 2 → V →ₗ[ℝ] ℝ := ![form p, form q]
    have hle : (⨅ i, (a i).ker) ≤ (form k).ker := by
      intro x hx
      have hx' := (Submodule.mem_iInf _).mp hx
      have hxS : x ∈ zeroPairSlice form p q :=
        ⟨by simpa [a] using hx' 0, by simpa [a] using hx' 1⟩
      exact LinearMap.congr_fun hz ⟨x, hxS⟩
    have hspan := mem_span_of_iInf_ker_le_ker hle
    have hran : Set.range a = ({form p, form q} : Set (V →ₗ[ℝ] ℝ)) := by
      ext f
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [a]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rwa [hran] at hspan
  · intro hk
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hk
    ext x
    change form k x = 0
    have hp : form p x = 0 := x.property.1
    have hq : form q x = 0 := x.property.2
    rw [← hab]
    simp [hp, hq]

/-- If the coordinate forms separate points, the labels outside the pair span the slice dual. -/
theorem zeroPairSliceForms_span [FiniteDimensional ℝ V]
    (form : ι → V →ₗ[ℝ] ℝ) (p q : ι)
    (hsep : ∀ x : V, (∀ j, form j x = 0) → x = 0) :
    Submodule.span ℝ
      (Set.range (fun k : {i : ι // i ≠ p ∧ i ≠ q} => zeroPairSliceForm form p q k)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  by_contra! h
  apply hx
  apply Subtype.ext
  apply hsep
  intro i
  by_cases hp : i = p
  · exact hp.symm ▸ x.property.1
  by_cases hq : i = q
  · exact hq.symm ▸ x.property.2
  exact h (zeroPairSliceForm form p q i) ⟨⟨i, hp, hq⟩, rfl⟩

end LinearSlice

section CoordinateFrame

open Matrix

noncomputable def clockCovectorDualMap (s : ℕ) :
    EuclideanSpace ℝ (Fin s) →ₗ[ℝ] ((Fin s → ℝ) →ₗ[ℝ] ℝ) where
  toFun q :=
    { toFun := fun z => clockCovectorEvaluation z q
      map_add' := by
        intro x y
        change (∑ k, q k * (x k + y k)) = (∑ k, q k * x k) + ∑ k, q k * y k
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        change (∑ k, q k * (c * x k)) = c * (∑ k, q k * x k)
        simp [mul_left_comm, Finset.mul_sum] }
  map_add' q q' := by
    apply LinearMap.ext
    intro z
    exact (clockCovectorEvaluation z).map_add q q'
  map_smul' c q := by
    apply LinearMap.ext
    intro z
    exact (clockCovectorEvaluation z).map_smul c q

theorem clockCovectorDualMap_apply {s : ℕ}
    (q : EuclideanSpace ℝ (Fin s)) (z : Fin s → ℝ) :
    clockCovectorDualMap s q z = clockCovectorEvaluation z q := rfl

theorem clockCovectorDualMap_injective (s : ℕ) :
    Function.Injective (clockCovectorDualMap s) := by
  intro x y h
  ext i
  classical
  have hh := LinearMap.congr_fun h (Pi.single (M := fun _ : Fin s => ℝ) i 1)
  change (∑ k, x k * (Pi.single (M := fun _ : Fin s => ℝ) i 1) k) =
    ∑ k, y k * (Pi.single (M := fun _ : Fin s => ℝ) i 1) k at hh
  simpa [Pi.single_apply, mul_ite] using hh

/-- In the integral clock chart, the other labels give nonzero forms spanning the slice dual. -/
theorem clock_ordinary_slice_forms {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (hA : Function.Injective A.mulVec) (p q : Fin r)
    (hordinary : ∀ k : Fin r, clockCoordinateCovector A k ∈ Submodule.span ℝ
      ({clockCoordinateCovector A p, clockCoordinateCovector A q} :
        Set (EuclideanSpace ℝ (Fin s))) → k = p ∨ k = q) :
    let forms := clockCovectorDualMap s ∘ clockCoordinateCovector A
    (∀ k, k ≠ p → k ≠ q → zeroPairSliceForm forms p q k ≠ 0) ∧
      Submodule.span ℝ
        (Set.range (fun k : {i : Fin r // i ≠ p ∧ i ≠ q} => zeroPairSliceForm forms p q k)) = ⊤ := by
  let f := clockCovectorDualMap s
  let b := clockCoordinateCovector A
  let forms := f ∘ b
  change (∀ k, k ≠ p → k ≠ q → zeroPairSliceForm forms p q k ≠ 0) ∧ _
  constructor
  · intro k hkp hkq hz
    have hmap : (Submodule.span ℝ ({b p, b q} : Set _)).map f =
        Submodule.span ℝ ({forms p, forms q} : Set _) := by
      rw [Submodule.map_span]
      simp [forms, Set.image_insert_eq]
    have hmem := (zeroPairSliceForm_eq_zero_iff forms p q k).mp hz
    rw [← hmap] at hmem
    obtain ⟨v, hv, heq⟩ := hmem
    have heq' : v = b k := clockCovectorDualMap_injective s heq
    rw [heq'] at hv
    rcases hordinary k hv with h | h
    · exact hkp h
    · exact hkq h
  · apply zeroPairSliceForms_span
    intro x hx
    have hreal : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0 := by
      ext i
      exact hx i
    exact integer_matrix_real_injective A hA (hreal.trans (Matrix.mulVec_zero _).symm)

end CoordinateFrame

open scoped Classical in
noncomputable def ordinaryWallSignDensity {ι : Type*}
    (prime sign : ι → ℝ) (labels : Finset ι) : ℝ :=
  ∏ i ∈ labels.filter (fun i => 0 < sign i), prime i

/-- On the zero-pair slice the after-label multiplier depends only on coordinate signs. -/
theorem clock_after_product_eq_sign_density {ι : Type*} [DecidableEq ι]
    (prime phase coordinate speed : ι → ℝ) (before after : List ι) (p q : ι)
    (hn : (before ++ p :: q :: after).Nodup)
    (hs : (before ++ p :: q :: after).Pairwise fun i j => phase i ≤ phase j)
    (htie : phase p = phase q) (hother : ∀ i ∈ after, i ≠ p → i ≠ q → phase i ≠ phase p)
    (hpos : ∀ i, 0 < speed i) (hphase : ∀ i, phase i - phase p = coordinate i / speed i) :
    (after.map prime).prod =
      ordinaryWallSignDensity prime coordinate (before ++ p :: q :: after).toFinset := by
  rw [clock_after_product_eq_filter prime phase before after p q hn hs htie hother,
    ordinaryWallSignDensity]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  rw [← sub_pos, hphase, div_pos_iff_of_pos_right (hpos i)]

/-- The positive-side order coefficient minus the negative-side order coefficient on the wall. -/
theorem ordinaryWall_order_jump_with_sign_density {ι V : Type*} [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (prime coordinate speed : ι → ℝ) (phase : ι → V →L[ℝ] ℝ) (x : V)
    (before after : List ι) (p q : ι)
    (hn : (before ++ p :: q :: after).Nodup)
    (hs : (before ++ p :: q :: after).Pairwise fun i j => phase i x ≤ phase j x)
    (htie : phase p x = phase q x)
    (hother : ∀ i ∈ after, i ≠ p → i ≠ q → phase i x ≠ phase p x)
    (hpos : ∀ i, 0 < speed i) (hphase : ∀ i, phase i x - phase p x = coordinate i / speed i) :
    clockOrderFunctional prime phase (before ++ q :: p :: after) -
        clockOrderFunctional prime phase (before ++ p :: q :: after) =
      (-((prime p - 1) * (prime q - 1) *
        ordinaryWallSignDensity prime coordinate (before ++ p :: q :: after).toFinset)) •
        (phase p - phase q) := by
  rw [clockOrderFunctional_adjacent_jump,
    clock_after_product_eq_sign_density prime (fun i => phase i x) coordinate speed
      before after p q hn hs htie hother hpos hphase]

end Erdos269Proof

end

/- Inlined local module OrdinaryWallHaarDensity. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A coordinate cell's prime factor multiplies every cone term by the same constant. -/

namespace Erdos269Proof

open Set MeasureTheory MeasureTheory.Measure
open scoped Distributions

/-- On a sign cone the prime-product density is Haar almost everywhere the constant product
of primes for the strictly positive active labels. -/
theorem ordinaryWallSignDensity_ae_const_on_signSet {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (sign prime : Fin r → ℝ)
    (hs : ∀ i, sign i ≠ 0) (I : Finset (Fin r))
    (hzero : ∀ i ∉ I, ∀ x : W, (x : EuclideanSpace ℝ (Fin r)) i = 0)
    (hnz : ∀ i ∈ I, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) i ≠ 0)
    (μ : Measure W) [IsAddHaarMeasure μ] :
    (fun x : W => ordinaryWallSignDensity prime
      (fun i => (x : EuclideanSpace ℝ (Fin r)) i) Finset.univ) =ᵐ[μ.restrict (coordinateSignSet W sign)]
    fun _ => ∏ i ∈ I.filter (fun i => 0 < sign i), prime i := by
  classical
  let C := {x : W | ∀ i ∈ I, 0 < sign i * (x : EuclideanSpace ℝ (Fin r)) i}
  have hm : MeasurableSet C := by
    have heq : C = ⋂ i : I, {x : W | 0 < sign i * (x : EuclideanSpace ℝ (Fin r)) i} := by
      ext x
      simp [C]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_lt measurable_const
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).continuous.comp continuous_subtype_val).measurable.const_mul _
  have hrestrict : μ.restrict (coordinateSignSet W sign) = μ.restrict C :=
    Measure.restrict_congr_set (coordinateSignSet_ae_eq_strict W sign hs I hzero hnz μ)
  have hAE : ∀ᵐ x ∂μ.restrict (coordinateSignSet W sign), x ∈ C := by
    rw [hrestrict]
    exact ae_restrict_mem hm
  filter_upwards [hAE] with x hx
  unfold ordinaryWallSignDensity
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    have hI : i ∈ I := by
      by_contra h
      exact hi.ne' (hzero i h x)
    refine ⟨hI, ?_⟩
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hi.le)) (hx i hI)
  · rintro ⟨hI, hi⟩
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hi.le h)) (hx i hI)

/-- Exact test pairing of the ordinary-wall sign density on one intrinsic coordinate cone. -/
theorem ordinaryWallSignDensity_integral_eq_sum_cones {r n d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {sign : Fin r → ℝ} (prime : Fin r → ℝ)
    (hs : ∀ i, sign i ≠ 0) (I : Finset (Fin r))
    (hzero : ∀ i ∉ I, ∀ x : W, (x : EuclideanSpace ℝ (Fin r)) i = 0)
    (hnz : ∀ i ∈ I, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) i ≠ 0)
    (ray : Fin n → W)
    (hℓ : ∀ i, 0 < (coordinatePullingSection sign).comp W.subtype (ray i))
    (hK : coordinateSignSet W sign = (PointedCone.hull ℝ (Set.range ray) : Set W))
    (b : Module.Basis (Fin d) ℝ W) (μ : Measure W) [IsAddHaarMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : W →L[ℝ] F) (he : Function.Injective e)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    (∫ x in coordinateSignSet W sign,
      ordinaryWallSignDensity prime (fun i => (x : EuclideanSpace ℝ (Fin r)) i) Finset.univ *
        φ (e x) ∂μ) =
      (∏ i ∈ I.filter (fun i => 0 < sign i), prime i) *
        ∑ S : pullingTopFaces ray d, pullingTopFaceWeight ray b μ S *
          simplicialConeDistribution 0 (e ∘ pullingFaceRayList ray S.val) φ := by
  have h := ordinaryWallSignDensity_ae_const_on_signSet W sign prime hs I hzero hnz μ
  calc
    _ = ∫ x in coordinateSignSet W sign,
        (∏ i ∈ I.filter (fun i => 0 < sign i), prime i) * φ (e x) ∂μ := by
      apply integral_congr_ae
      exact h.mul Filter.EventuallyEq.rfl
    _ = _ := by
      rw [integral_const_mul, hK]
      exact congrArg _ (pullingHaar_integral_eq_sum_cones e he ray _ hℓ b μ φ)

end Erdos269Proof

end

/- Inlined local module SignDensityIntrinsicWall. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The coordinate sign density on the actual intrinsic clock slice. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

noncomputable def wallCoordinateForm {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (i : Fin r) : Module.Dual ℝ W :=
  (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).comp W.subtype

theorem wallCoordinateForms_span {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s : Finset (Fin r))
    (hactive : wallCoordinateActive W ⊆ s) :
    Submodule.span ℝ (Set.range fun i : s => wallCoordinateForm W i) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  by_contra! h
  apply hx
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ wallCoordinateActive W
  · exact h (wallCoordinateForm W i) ⟨⟨i, hactive hi⟩, rfl⟩
  · exact wallCoordinateActive_zero W hi x

theorem prime_sign_density_resolution_of_coordinate_slice {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s : Finset (Fin r))
    (hactive : wallCoordinateActive W ⊆ s)
    (μ : Measure W) [IsAddHaarMeasure μ] (prime : Fin r → ℕ)
    (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime) :
    HasNonzeroPointResolution
      (Distribution.ofFun ⊤ (primeSignProduct s prime (wallCoordinateForm W)) μ ⊤) :=
  prime_sign_density_resolution_of_spanning_forms s μ prime hprime hinj
    (wallCoordinateForm W) (wallCoordinateForms_span W s hactive)

theorem primeSignProduct_eq_coordinateAbove {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s : Finset (Fin r))
    (prime : Fin r → ℕ) (x : W) :
    primeSignProduct s prime (wallCoordinateForm W) x =
      ∏ i ∈ forcingAboveBlock s (fun j => (x : EuclideanSpace ℝ (Fin r)) j) 0,
        (prime i : ℝ) := by
  classical
  simp only [primeSignProduct, wallCoordinateForm, forcingAboveBlock, Finset.prod_filter]
  rfl

theorem primeSignProduct_coordinate_slice_eq_pulling_sum {r d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s : Finset (Fin r))
    (prime : Fin r → ℕ) (μ : Measure W) [IsAddHaarMeasure μ]
    (basis : Module.Basis (Fin d) ℝ W)
    (n : (wallCoordinateActive W → Bool) → ℕ)
    (ray : (sign : wallCoordinateActive W → Bool) → Fin (n sign) → W)
    (hsection : ∀ sign i, 0 < (coordinatePullingSection (wallCoordinateSign sign)).comp
      W.subtype (ray sign i))
    (hhull : ∀ sign, coordinateSignSet W (wallCoordinateSign sign) =
      (PointedCone.hull ℝ (Set.range (ray sign)) : Set W)) :
    Distribution.ofFun ⊤ (primeSignProduct s prime (wallCoordinateForm W)) μ ⊤ =
      ∑ sign : wallCoordinateActive W → Bool, ∑ S : pullingTopFaces (ray sign) d,
        ((∏ i ∈ s.filter (fun i => i ∈ wallCoordinateActive W ∧ 0 < wallCoordinateSign sign i),
          (prime i : ℝ)) * pullingTopFaceWeight (ray sign) basis μ S) •
          simplicialConeDistribution 0 (pullingFaceRayList (ray sign) S.val) := by
  classical
  let f := primeSignProduct s prime (wallCoordinateForm W)
  have hf : LocallyIntegrableOn f Set.univ μ :=
    primeSignProduct_locallyIntegrableOn s μ prime (wallCoordinateForm W) Set.univ
  ext φ
  rw [Distribution.ofFun_apply hf]
  simp only [smul_eq_mul, sum_apply, smul_apply]
  change (∫ x, φ x * f x ∂μ) = _
  have hcomm : (fun x => φ x * f x) = fun x => f x * φ x :=
    funext (fun x => mul_comm (φ x) (f x))
  rw [hcomm]
  have hLocal : LocallyIntegrable f μ := locallyIntegrableOn_univ.mp hf
  have hInt : Integrable (fun x => f x * φ x) μ := by
    simpa only [smul_eq_mul] using hLocal.integrable_smul_right_of_hasCompactSupport
      φ.contDiff.continuous φ.hasCompactSupport
  rw [integral_wallCoordinateSigns W (wallCoordinateActive W) (fun _ => wallCoordinateActive_zero W)
      (fun _ => wallCoordinateActive_nonzero W) μ _ hInt]
  apply Finset.sum_congr rfl
  intro sign _
  let p := ∏ i ∈ s.filter (fun i => i ∈ wallCoordinateActive W ∧ 0 < wallCoordinateSign sign i),
    (prime i : ℝ)
  have hAE := wallCoordinate_prime_prod_ae_const W s (wallCoordinateActive W)
    (fun _ => wallCoordinateActive_zero W) (fun _ => wallCoordinateActive_nonzero W)
    μ (fun i => (prime i : ℝ)) sign
  calc
    _ = ∫ x in coordinateSignSet W (wallCoordinateSign sign), p * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hAE] with x hx
      rw [show f x = p from (primeSignProduct_eq_coordinateAbove W s prime x).trans hx]
    _ = _ := by
      rw [integral_const_mul, hhull sign]
      have h := pullingHaar_integral_eq_sum_cones (ContinuousLinearMap.id ℝ W)
        Function.injective_id (ray sign) _ (hsection sign) basis μ φ
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_id', Function.id_comp] at h
      rw [h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [mul_assoc]

end Erdos269Proof

end

/- Inlined local module OrdinaryWallLocal. -/
section


/-! The two affine order pieces in a neighborhood of a regular tied pair. -/

namespace Erdos269Proof

open Filter Topology

private theorem sorted_with_adjacent_pair {ι : Type*} (a : ι → ℝ)
    (before after : List ι) (p q : ι)
    (hb : before.Pairwise fun i j => a i ≤ a j)
    (ha : after.Pairwise fun i j => a i ≤ a j)
    (hfront : ∀ i ∈ before, a i ≤ a p ∧ a i ≤ a q)
    (hback : ∀ i ∈ after, a p ≤ a i ∧ a q ≤ a i)
    (hpq : a p ≤ a q) :
    (before ++ p :: q :: after).Pairwise fun i j => a i ≤ a j := by
  apply List.pairwise_append.mpr
  refine ⟨hb, ?_, ?_⟩
  · apply List.pairwise_cons.mpr
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hpq
      · exact (hback i hi).1
    · exact List.pairwise_cons.mpr ⟨fun i hi => (hback i hi).2, ha⟩
  · intro i hi j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · exact (hfront i hi).1
    · exact (hfront i hi).2
    · exact (hfront i hi).1.trans (hback j hj).1

/-- At a point with a single tied adjacent pair, all other order inequalities persist locally. -/
theorem ordinaryWall_weightedMinimum_near_tied_pair {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (before after : List ι) (p q : ι) (x₀ : V)
    (hn : (before ++ p :: q :: after).Nodup)
    (hbefore : before.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hafter : after.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hfront : ∀ i ∈ before, phase i x₀ < phase p x₀)
    (hback : ∀ i ∈ after, phase p x₀ < phase i x₀)
    (htie : phase p x₀ = phase q x₀) :
    ∀ᶠ x in 𝓝 x₀,
      let F := forcingWeightedMinimum prime (fun i => phase i x) (before ++ p :: q :: after).toFinset
      (phase p x ≤ phase q x →
        F = clockOrderFunctional prime phase (before ++ p :: q :: after) x) ∧
      (phase q x ≤ phase p x →
        F = clockOrderFunctional prime phase (before ++ q :: p :: after) x) := by
  have hstable : ∀ᶠ x in 𝓝 x₀, ∀ i j, phase i x₀ < phase j x₀ → phase i x < phase j x := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : phase i x₀ < phase j x₀
    · exact (((phase i).continuous.continuousAt).eventually_lt
        ((phase j).continuous.continuousAt) h).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hh => (h hh).elim)
  have hperm : (before ++ p :: q :: after).Perm (before ++ q :: p :: after) :=
    (List.Perm.swap q p after).append_left before
  have hset : (before ++ p :: q :: after).toFinset = (before ++ q :: p :: after).toFinset := by
    ext i
    simpa only [List.mem_toFinset] using hperm.mem_iff (a := i)
  filter_upwards [hstable] with x hx
  dsimp only
  have hbefore' : before.Pairwise fun i j => phase i x ≤ phase j x :=
    hbefore.imp (fun {i j} h => (hx i j h).le)
  have hafter' : after.Pairwise fun i j => phase i x ≤ phase j x :=
    hafter.imp (fun {i j} h => (hx i j h).le)
  have hfront' (i : ι) (hi : i ∈ before) : phase i x ≤ phase p x ∧ phase i x ≤ phase q x :=
    ⟨(hx i p (hfront i hi)).le, (hx i q (htie ▸ hfront i hi)).le⟩
  have hback' (i : ι) (hi : i ∈ after) : phase p x ≤ phase i x ∧ phase q x ≤ phase i x :=
    ⟨(hx p i (hback i hi)).le, (hx q i (htie ▸ hback i hi)).le⟩
  constructor
  · intro h
    exact (clockOrderFunctional_eq_weightedMinimum prime phase _ x hn
      (sorted_with_adjacent_pair _ before after p q hbefore' hafter' hfront' hback' h)).symm
  · intro h
    rw [hset]
    exact (clockOrderFunctional_eq_weightedMinimum prime phase _ x (hperm.nodup_iff.mp hn)
      (sorted_with_adjacent_pair _ before after q p hbefore' hafter'
        (fun i hi => (hfront' i hi).symm) (fun i hi => (hback' i hi).symm) h)).symm

end Erdos269Proof

end
