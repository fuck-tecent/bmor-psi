import Conjectures.Erdos.P710V2.Part02

section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem tendsto_zero_of_dense_span
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (B : ℕ → E →L[𝕜] F) (S : Set E) (C : ℝ)
    (hB : ∀ n, ‖B n‖ ≤ C)
    (hS : (Submodule.span 𝕜 S).topologicalClosure = ⊤)
    (hgen : ∀ x ∈ S, Tendsto (fun n => B n x) atTop (𝓝 0)) :
    ∀ x, Tendsto (fun n => B n x) atTop (𝓝 0) := by
  have hequi : Equicontinuous (fun n x => B n x) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun d => C * d)
      (by
        have hc : Continuous (fun d : ℝ => C * d) := continuous_const.mul continuous_id
        simpa using hc.tendsto (0 : ℝ))
    intro x y n
    calc
      dist (B n x) (B n y) = ‖B n (x - y)‖ := by rw [dist_eq_norm, map_sub]
      _ ≤ ‖B n‖ * ‖x - y‖ := (B n).le_opNorm _
      _ ≤ C * dist x y := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)
  let M : Submodule 𝕜 E :=
    Submodule.mk
      (AddSubmonoid.mk
        (AddSubsemigroup.mk {x | Tendsto (fun n => B n x) atTop (𝓝 0)}
          (by
            intro a b ha hb
            change Tendsto (fun n => B n (a + b)) atTop (𝓝 0)
            simpa only [map_add, add_zero] using ha.add hb))
        (by
          change Tendsto (fun n => B n 0) atTop (𝓝 0)
          simp))
      (by
        intro c x hx
        change Tendsto (fun n => B n (c • x)) atTop (𝓝 0)
        simpa only [map_smul, smul_zero] using hx.const_smul c)
  have hclosed : IsClosed (M : Set E) :=
    hequi.isClosed_setOfPred_tendsto continuous_const
  have hspan : Submodule.span 𝕜 S ≤ M := Submodule.span_le.mpr hgen
  have hh := (Submodule.span 𝕜 S).topologicalClosure_minimal hspan hclosed
  rw [hS] at hh
  intro x
  exact hh (Submodule.mem_top)
set_option maxHeartbeats 4000000 in
abbrev RotationCircle := AddCircle (1 : ℝ)
set_option maxHeartbeats 4000000 in
noncomputable def circleShift (a : RotationCircle) (i : ℕ) : C(RotationCircle, RotationCircle) :=
  ⟨fun x => x + i • a, continuous_id.add continuous_const⟩
set_option maxHeartbeats 4000000 in
noncomputable def circlePull (a : RotationCircle) (i : ℕ) :
    C(RotationCircle, ℂ) →L[ℂ] C(RotationCircle, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ (circleShift a i)
set_option maxHeartbeats 4000000 in
noncomputable def circleAverage (a : RotationCircle) (n : ℕ) :
    C(RotationCircle, ℂ) →L[ℂ] C(RotationCircle, ℂ) :=
  ((n + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (n + 1), circlePull a i
set_option maxHeartbeats 4000000 in
theorem circleAverage_apply (a : RotationCircle) (n : ℕ)
    (f : C(RotationCircle, ℂ)) (x : RotationCircle) :
    circleAverage a n f x = (n + 1 : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), f (x + i • a) := by
  simp [circleAverage, circlePull, circleShift]
set_option maxHeartbeats 4000000 in
theorem circleAverage_norm_le (a : RotationCircle) (n : ℕ) :
    ‖circleAverage a n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  rw [circleAverage_apply, norm_mul]
  calc
    _ ≤ ‖(n + 1 : ℂ)⁻¹‖ * ∑ i ∈ Finset.range (n + 1), ‖f (x + i • a)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(n + 1 : ℂ)⁻¹‖ * ((n + 1 : ℝ) * ‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (Finset.sum_le_sum (fun i _ => f.norm_coe_le_norm (x + i • a))).trans_eq (by simp)
    _ = ‖f‖ := by
      have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      rw [norm_inv, hn, inv_mul_cancel_left₀ (by positivity : (n + 1 : ℝ) ≠ 0)]
set_option maxHeartbeats 4000000 in
theorem circle_map_integrable (f : C(RotationCircle, ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
set_option maxHeartbeats 4000000 in
noncomputable def circleIntegral : C(RotationCircle, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂AddCircle.haarAddCircle
      map_add' := fun f g => integral_add (circle_map_integrable f) (circle_map_integrable g)
      map_smul' := fun c f => integral_smul c f }
    1 (fun f => by
      simpa using (norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle : Measure RotationCircle))
        (Filter.Eventually.of_forall (fun x => f.norm_coe_le_norm x))))
set_option maxHeartbeats 4000000 in
theorem circleIntegral_apply (f : C(RotationCircle, ℂ)) :
    circleIntegral f = ∫ x, f x ∂AddCircle.haarAddCircle := rfl
set_option maxHeartbeats 4000000 in
noncomputable def circleMean :
    C(RotationCircle, ℂ) →L[ℂ] C(RotationCircle, ℂ) :=
  (ContinuousLinearMap.const ℂ RotationCircle).comp circleIntegral
set_option maxHeartbeats 4000000 in
theorem circleMean_apply (f : C(RotationCircle, ℂ)) (x : RotationCircle) :
    circleMean f x = ∫ y, f y ∂AddCircle.haarAddCircle := rfl
set_option maxHeartbeats 4000000 in
theorem circleMean_norm_le : ‖circleMean‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  rw [circleMean_apply]
  simpa using (norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle : Measure RotationCircle))
    (Filter.Eventually.of_forall (fun y => f.norm_coe_le_norm y)))
set_option maxHeartbeats 4000000 in
noncomputable def circleError (a : RotationCircle) (n : ℕ) :
    C(RotationCircle, ℂ) →L[ℂ] C(RotationCircle, ℂ) :=
  circleAverage a n - circleMean
set_option maxHeartbeats 4000000 in
theorem circleError_norm_le (a : RotationCircle) (n : ℕ) :
    ‖circleError a n‖ ≤ 2 := by
  change ‖circleAverage a n - circleMean‖ ≤ 2
  have hh : ‖circleAverage a n - circleMean‖ ≤ ‖circleAverage a n‖ + ‖circleMean‖ :=
    norm_sub_le (circleAverage a n) circleMean
  linarith [circleAverage_norm_le a n, circleMean_norm_le]
set_option maxHeartbeats 4000000 in
theorem character_add (k : ℤ) (x y : RotationCircle) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
set_option maxHeartbeats 4000000 in
theorem character_nsmul (k : ℤ) (a : RotationCircle) (n : ℕ) :
    fourier k (n • a) = (fourier k a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, character_add, ih, pow_succ]
set_option maxHeartbeats 4000000 in
theorem circleAverage_character (a : RotationCircle) (n : ℕ) (k : ℤ) :
    circleAverage a n (fourier k) =
      ((n + 1 : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), (fourier k a) ^ i) • fourier k := by
  ext x
  rw [circleAverage_apply]
  simp only [character_add, character_nsmul, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring
set_option maxHeartbeats 4000000 in
theorem circleIntegral_character (k : ℤ) :
    circleIntegral (fourier k) = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  simpa [circleIntegral_apply, fourierCoeff, Pi.single_apply, eq_comm] using h
set_option maxHeartbeats 4000000 in
theorem circleMean_character (k : ℤ) :
    circleMean (fourier k) = if k = 0 then fourier 0 else 0 := by
  ext x
  simp only [circleMean_apply, ← circleIntegral_apply, circleIntegral_character]
  split_ifs <;> simp
set_option maxHeartbeats 4000000 in
private theorem complex_nat_succ_norm (n : ℕ) :
    ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
  rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
set_option maxHeartbeats 4000000 in
theorem geometric_average_tendsto {q : ℂ} (hq : q ≠ 1) (hqn : ‖q‖ = 1) :
    Tendsto (fun n : ℕ => (n + 1 : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), q ^ i)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖(n + 1 : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), q ^ i‖ ≤
        (n + 1 : ℝ)⁻¹ * (2 / ‖q - 1‖) := by
    rw [geom_sum_eq hq, norm_mul, norm_inv, norm_div, complex_nat_succ_norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖q ^ (n + 1) - 1‖ ≤ ‖q ^ (n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hqn]; norm_num
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) hbound
  have hn : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  simpa using (tendsto_inv_atTop_zero.comp hn).mul_const (2 / ‖q - 1‖)
set_option maxHeartbeats 4000000 in
theorem circleError_character_tendsto (a : RotationCircle)
    (ha : ∀ k : ℤ, k ≠ 0 → fourier k a ≠ 1) (k : ℤ) :
    Tendsto (fun n => circleError a n (fourier k)) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst k
    have hz (n : ℕ) : circleError a n (fourier 0) = 0 := by
      rw [circleError, sub_apply, circleAverage_character,
        circleMean_character]
      have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      simp [hn]
    simpa only [hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : C(RotationCircle, ℂ))) atTop (𝓝 0))
  · have hh := (geometric_average_tendsto (ha k hk)
        (by simp [fourier_apply] : ‖fourier k a‖ = 1)).smul_const (fourier (T := (1 : ℝ)) k)
    have hz : (0 : ℂ) • (fourier (T := (1 : ℝ)) k) = 0 := by
      ext x
      simp
    rw [hz] at hh
    simpa [circleError, sub_apply, circleAverage_character, circleMean_character, hk] using hh
set_option maxHeartbeats 4000000 in
theorem circleError_tendsto (a : RotationCircle)
    (ha : ∀ k : ℤ, k ≠ 0 → fourier k a ≠ 1) (f : C(RotationCircle, ℂ)) :
    Tendsto (fun n => circleError a n f) atTop (𝓝 0) := by
  apply tendsto_zero_of_dense_span (circleError a) (Set.range (fourier (T := (1 : ℝ)))) 2
    (circleError_norm_le a) (span_fourier_closure_eq_top (T := (1 : ℝ)))
  rintro g ⟨k, rfl⟩
  exact circleError_character_tendsto a ha k
set_option maxHeartbeats 4000000 in
theorem character_ne_one_of_irrational {α : ℝ} (hα : Irrational α)
    {k : ℤ} (hk : k ≠ 0) : fourier k (α : RotationCircle) ≠ 1 := by
  intro he
  have hz : k • (α : RotationCircle) = 0 := by
    apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
    apply Subtype.ext
    simpa [fourier_apply] using he
  have hf : IsOfFinAddOrder (α : RotationCircle) :=
    isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, hz⟩
  obtain ⟨r, hr⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp hf
  apply hα
  exact ⟨r, by simpa using hr⟩
set_option maxHeartbeats 4000000 in
theorem irrational_rotation_average {α : ℝ} (hα : Irrational α)
    (f : C(RotationCircle, ℂ)) :
    Tendsto (fun n => circleAverage (α : RotationCircle) n f - circleMean f)
      atTop (𝓝 0) :=
  circleError_tendsto _ (fun _ hk => character_ne_one_of_irrational hα hk) f
end OMA.E710
end

-- module OMA.E710.FractionalAverage
section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def realOrbitAverage (a : RotationCircle) (n : ℕ)
    (f : RotationCircle → ℝ) (x : RotationCircle) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x + i • a)
set_option maxHeartbeats 4000000 in
noncomputable def complexifyCircle (f : C(RotationCircle, ℝ)) : C(RotationCircle, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
set_option maxHeartbeats 4000000 in
theorem complexify_average_error (f : C(RotationCircle, ℝ)) (a : RotationCircle)
    (n : ℕ) (x : RotationCircle) :
    (circleAverage a n (complexifyCircle f) - circleMean (complexifyCircle f)) x =
      ((realOrbitAverage a n f x - ∫ y, f y ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
  simp [circleAverage_apply, circleMean_apply, complexifyCircle, realOrbitAverage,
    integral_complex_ofReal]
set_option maxHeartbeats 4000000 in
theorem real_continuous_rotation_uniform {α : ℝ} (hα : Irrational α)
    (f : C(RotationCircle, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : RotationCircle,
      |realOrbitAverage (α : RotationCircle) n f x -
        ∫ y, f y ∂AddCircle.haarAddCircle| < ε := by
  have h := irrational_rotation_average hα (complexifyCircle f)
  have hn : ∀ᶠ n in atTop, ‖circleAverage (α : RotationCircle) n (complexifyCircle f) -
      circleMean (complexifyCircle f)‖ < ε := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp h ε hε)
  filter_upwards [hn] with n hn
  intro x
  have hb := (circleAverage (α : RotationCircle) n (complexifyCircle f) -
    circleMean (complexifyCircle f)).norm_coe_le_norm x
  rw [complexify_average_error] at hb
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hb.trans_lt hn
set_option maxHeartbeats 4000000 in
theorem realOrbitAverage_mono (a : RotationCircle) (n : ℕ)
    {f g : RotationCircle → ℝ} (h : ∀ x, f x ≤ g x) (x : RotationCircle) :
    realOrbitAverage a n f x ≤ realOrbitAverage a n g x := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun i _ => h (x + i • a))
set_option maxHeartbeats 4000000 in
noncomputable def lowerTent (δ t : ℝ) : ℝ := min t ((1 - t) / δ)
set_option maxHeartbeats 4000000 in
noncomputable def upperTent (δ t : ℝ) : ℝ := 1 - lowerTent δ (1 - t)
set_option maxHeartbeats 4000000 in
theorem lowerTent_continuous (δ : ℝ) : Continuous (lowerTent δ) :=
  continuous_id.min ((continuous_const.sub continuous_id).div_const δ)
set_option maxHeartbeats 4000000 in
theorem upperTent_continuous (δ : ℝ) : Continuous (upperTent δ) :=
  continuous_const.sub ((lowerTent_continuous δ).comp (continuous_const.sub continuous_id))
set_option maxHeartbeats 4000000 in
theorem lowerTent_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ lowerTent δ t ∧ lowerTent δ t ≤ t := by
  exact ⟨le_min ht.1 (div_nonneg (by linarith [ht.2]) hδ.le), min_le_left _ _⟩
set_option maxHeartbeats 4000000 in
theorem upperTent_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (0 : ℝ) 1) :
    t ≤ upperTent δ t ∧ upperTent δ t ≤ 1 := by
  have h := lowerTent_bounds hδ (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  unfold upperTent
  constructor <;> linarith
set_option maxHeartbeats 4000000 in
theorem lowerTent_eq {δ t : ℝ} (hδ : 0 < δ)
    (h : t ≤ 1 - δ) : lowerTent δ t = t := by
  apply min_eq_left
  apply (le_div_iff₀ hδ).mpr
  nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) hδ.le]
set_option maxHeartbeats 4000000 in
theorem upperTent_eq {δ t : ℝ} (hδ : 0 < δ)
    (h : δ ≤ t) : upperTent δ t = t := by
  rw [upperTent, lowerTent_eq hδ (by linarith)]
  ring
set_option maxHeartbeats 4000000 in
theorem lowerTent_zero {δ : ℝ} (hδ : 0 < δ) : lowerTent δ 0 = 0 := by
  exact min_eq_left (by positivity)
set_option maxHeartbeats 4000000 in
theorem lowerTent_one (δ : ℝ) : lowerTent δ 1 = 0 := by simp [lowerTent]
set_option maxHeartbeats 4000000 in
noncomputable def lowerCircle (δ : ℝ) (hδ : 0 < δ) : C(RotationCircle, ℝ) :=
  ⟨AddCircle.liftIco 1 0 (lowerTent δ),
    AddCircle.liftIco_zero_continuous
      (by rw [lowerTent_zero hδ, lowerTent_one]) (lowerTent_continuous δ).continuousOn⟩
set_option maxHeartbeats 4000000 in
noncomputable def upperCircle (δ : ℝ) (hδ : 0 < δ) : C(RotationCircle, ℝ) :=
  ⟨AddCircle.liftIco 1 0 (upperTent δ),
    AddCircle.liftIco_zero_continuous
      (by simp [upperTent, lowerTent_zero hδ, lowerTent_one])
      (upperTent_continuous δ).continuousOn⟩
set_option maxHeartbeats 4000000 in
noncomputable def circleFraction (x : RotationCircle) : ℝ :=
  AddCircle.equivIco 1 0 x
set_option maxHeartbeats 4000000 in
theorem circleFraction_bounds (x : RotationCircle) :
    circleFraction x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(AddCircle.equivIco 1 0 x).property.1, ?_⟩
  simpa only [circleFraction, zero_add] using (AddCircle.equivIco 1 0 x).property.2.le
set_option maxHeartbeats 4000000 in
theorem circleFraction_sandwich {δ : ℝ} (hδ : 0 < δ) (x : RotationCircle) :
    lowerCircle δ hδ x ≤ circleFraction x ∧ circleFraction x ≤ upperCircle δ hδ x := by
  exact ⟨(lowerTent_bounds hδ (circleFraction_bounds x)).2,
    (upperTent_bounds hδ (circleFraction_bounds x)).1⟩
set_option maxHeartbeats 4000000 in
theorem integral_liftIco_unit (f : ℝ → ℝ) :
    (∫ x : RotationCircle, AddCircle.liftIco 1 0 f x ∂AddCircle.haarAddCircle) =
      ∫ t in (0 : ℝ)..1, f t := by
  have hv : (volume : Measure RotationCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  rw [← hv, ← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact AddCircle.liftIco_zero_coe_apply ⟨ht.1.le, ht.2⟩
set_option maxHeartbeats 4000000 in
theorem lowerTent_integral_ge {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / 2 - δ ≤ ∫ t in (0 : ℝ)..1, lowerTent δ t := by
  have hi₁ := (lowerTent_continuous δ).intervalIntegrable (μ := volume) (0 : ℝ) (1 - δ)
  have hi₂ := (lowerTent_continuous δ).intervalIntegrable (μ := volume) (1 - δ) (1 : ℝ)
  have hs := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have he : (∫ t in (0 : ℝ)..(1 - δ), lowerTent δ t) = (1 - δ) ^ 2 / 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..(1 - δ), t := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro t ht
        exact lowerTent_eq hδ ht.2.le
      _ = _ := by rw [integral_id]; norm_num
  have hn : 0 ≤ ∫ t in (1 - δ)..(1 : ℝ), lowerTent δ t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht =>
      (lowerTent_bounds hδ ⟨by linarith [ht.1], ht.2⟩).1)
  rw [he] at hs
  nlinarith [sq_nonneg δ]
set_option maxHeartbeats 4000000 in
theorem upperTent_integral_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ t in (0 : ℝ)..1, upperTent δ t) ≤ 1 / 2 + δ := by
  have hi₁ := (upperTent_continuous δ).intervalIntegrable (μ := volume) (0 : ℝ) δ
  have hi₂ := (upperTent_continuous δ).intervalIntegrable (μ := volume) δ (1 : ℝ)
  have hs := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have he : (∫ t in δ..(1 : ℝ), upperTent δ t) = (1 - δ ^ 2) / 2 := by
    calc
      _ = ∫ t in δ..(1 : ℝ), t := by
        apply intervalIntegral.integral_congr_Ioo_of_le hδ1
        intro t ht
        exact upperTent_eq hδ ht.1.le
      _ = _ := by rw [integral_id]; norm_num
  have hb : (∫ t in (0 : ℝ)..δ, upperTent δ t) ≤ δ := by
    have h := intervalIntegral.integral_mono_on hδ.le hi₁
      (continuous_const.intervalIntegrable (0 : ℝ) δ)
      (fun t ht => (upperTent_bounds hδ ⟨ht.1, ht.2.trans hδ1⟩).2)
    simpa using h
  rw [he] at hs
  nlinarith [sq_nonneg δ]
set_option maxHeartbeats 4000000 in
theorem lowerCircle_integral_ge {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / 2 - δ ≤ ∫ x, lowerCircle δ hδ x ∂AddCircle.haarAddCircle := by
  rw [show (fun x => lowerCircle δ hδ x) = AddCircle.liftIco 1 0 (lowerTent δ) from rfl,
    integral_liftIco_unit]
  exact lowerTent_integral_ge hδ hδ1
set_option maxHeartbeats 4000000 in
theorem upperCircle_integral_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ x, upperCircle δ hδ x ∂AddCircle.haarAddCircle) ≤ 1 / 2 + δ := by
  rw [show (fun x => upperCircle δ hδ x) = AddCircle.liftIco 1 0 (upperTent δ) from rfl,
    integral_liftIco_unit]
  exact upperTent_integral_le hδ hδ1
set_option maxHeartbeats 4000000 in
theorem circleFraction_average_uniform {α : ℝ} (hα : Irrational α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : RotationCircle,
      |realOrbitAverage (α : RotationCircle) n circleFraction x - 1 / 2| < ε := by
  let δ := min (ε / 4) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hl := real_continuous_rotation_uniform hα (lowerCircle δ hδ)
    (by positivity : 0 < ε / 4)
  have hu := real_continuous_rotation_uniform hα (upperCircle δ hδ)
    (by positivity : 0 < ε / 4)
  filter_upwards [hl, hu] with n hln hun
  intro x
  have hlx := (abs_lt.mp (hln x)).1
  have hux := (abs_lt.mp (hun x)).2
  have hli := lowerCircle_integral_ge hδ hδ1
  have hui := upperCircle_integral_le hδ hδ1
  have hlow := realOrbitAverage_mono (α : RotationCircle) n
    (fun z => (circleFraction_sandwich hδ z).1) x
  have hupp := realOrbitAverage_mono (α : RotationCircle) n
    (fun z => (circleFraction_sandwich hδ z).2) x
  apply abs_lt.mpr
  constructor <;> linarith
set_option maxHeartbeats 4000000 in
theorem circleFraction_coe (x : ℝ) : circleFraction (x : RotationCircle) = Int.fract x := by
  simpa only [circleFraction, div_one, mul_one] using
    (AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x)
set_option maxHeartbeats 4000000 in
theorem fractional_average_uniform {α : ℝ} (hα : Irrational α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ζ : ℝ,
      |(n + 1 : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), Int.fract (ζ + (i : ℝ) * α)) -
        1 / 2| < ε := by
  filter_upwards [circleFraction_average_uniform hα hε] with n hn
  intro ζ
  have h := hn (ζ : RotationCircle)
  simpa only [realOrbitAverage, ← AddCircle.coe_add, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, circleFraction_coe] using h
end OMA.E710
end

-- module OMA.E710.TwoPrimeCount
section
open Filter Set
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def latticeN (A u : ℝ) : ℕ := ⌊u / A⌋₊
set_option maxHeartbeats 4000000 in
noncomputable def latticeCount (A D u : ℝ) : ℕ :=
  (Finset.range (latticeN A u + 1)).sum (fun a : ℕ => ⌊(u - (a : ℝ) * A) / D⌋₊ + 1)
set_option maxHeartbeats 4000000 in
noncomputable def latticeFracMean (A D u : ℝ) : ℝ :=
  (latticeN A u + 1 : ℝ)⁻¹ *
    (Finset.range (latticeN A u + 1)).sum
      (fun a : ℕ => Int.fract (u / D + (a : ℝ) * (-A / D)))
set_option maxHeartbeats 4000000 in
noncomputable def latticeRemainder (A u : ℝ) : ℝ := u / A - latticeN A u
set_option maxHeartbeats 4000000 in
theorem sum_natCast_range_succ (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1), (a : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
set_option maxHeartbeats 4000000 in
theorem latticeRemainder_bounds {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    0 ≤ latticeRemainder A u ∧ latticeRemainder A u < 1 := by
  have h₁ := Nat.floor_le (div_nonneg hu hA.le)
  have h₂ := Nat.lt_floor_add_one (u / A)
  dsimp [latticeRemainder, latticeN]
  constructor <;> linarith
set_option maxHeartbeats 4000000 in
theorem lattice_summand_cast {A D u : ℝ} (hA : 0 < A) (hD : 0 < D) (hu : 0 ≤ u)
    {a : ℕ} (ha : a ∈ Finset.range (latticeN A u + 1)) :
    ((⌊(u - (a : ℝ) * A) / D⌋₊ + 1 : ℕ) : ℝ) =
      u / D + 1 - ((A / D) * a + Int.fract (u / D + (a : ℝ) * (-A / D))) := by
  have haN : a ≤ latticeN A u := by simpa only [Finset.mem_range, Nat.lt_add_one_iff] using ha
  have haU : (a : ℝ) ≤ u / A :=
    (Nat.cast_le.mpr haN).trans (Nat.floor_le (div_nonneg hu hA.le))
  have hnonneg : 0 ≤ (u - (a : ℝ) * A) / D := by
    apply div_nonneg _ hD.le
    have hh := (le_div_iff₀ hA).mp haU
    linarith
  rw [Nat.cast_add, Nat.cast_one, natCast_floor_eq_intCast_floor hnonneg, ← Int.self_sub_fract]
  have harg : (u - (a : ℝ) * A) / D = u / D + (a : ℝ) * (-A / D) := by ring
  rw [harg]
  ring
set_option maxHeartbeats 4000000 in
theorem latticeCount_cast {A D u : ℝ} (hA : 0 < A) (hD : 0 < D) (hu : 0 ≤ u) :
    (latticeCount A D u : ℝ) =
      (latticeN A u + 1 : ℝ) * (u / D + 1) -
        (A / D) * ((latticeN A u : ℝ) * (latticeN A u + 1) / 2) -
        (latticeN A u + 1 : ℝ) * latticeFracMean A D u := by
  unfold latticeCount
  rw [Nat.cast_sum (R := ℝ) (Finset.range (latticeN A u + 1))
    (fun a => ⌊(u - (a : ℝ) * A) / D⌋₊ + 1)]
  calc
    _ = ∑ a ∈ Finset.range (latticeN A u + 1),
        (u / D + 1 - ((A / D) * a + Int.fract (u / D + (a : ℝ) * (-A / D)))) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact lattice_summand_cast hA hD hu ha
    _ = (latticeN A u + 1 : ℝ) * (u / D + 1) -
        ((A / D) * (∑ a ∈ Finset.range (latticeN A u + 1), (a : ℝ)) +
          ∑ a ∈ Finset.range (latticeN A u + 1), Int.fract (u / D + (a : ℝ) * (-A / D))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    _ = _ := by
      rw [sum_natCast_range_succ]
      dsimp [latticeFracMean]
      have hN : (latticeN A u + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
set_option maxHeartbeats 4000000 in
theorem latticeCount_remainder_identity {A D u : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hu : 0 ≤ u) :
    (latticeCount A D u : ℝ) - u ^ 2 / (2 * A * D) - (A + D) * u / (2 * A * D) =
      A * (latticeRemainder A u - (latticeRemainder A u) ^ 2) / (2 * D) +
      (1 - latticeRemainder A u) / 2 +
      (latticeN A u + 1 : ℝ) * (1 / 2 - latticeFracMean A D u) := by
  rw [latticeCount_cast hA hD hu]
  dsimp [latticeRemainder]
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem latticeN_tendsto {A : ℝ} (hA : 0 < A) : Tendsto (latticeN A) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  simpa only [div_eq_mul_inv, mul_comm, id_eq] using
    (tendsto_id.const_mul_atTop (inv_pos.mpr hA))
set_option maxHeartbeats 4000000 in
theorem latticeFracMean_tendsto {A D : ℝ} (hA : 0 < A) (hAD : Irrational (A / D)) :
    Tendsto (latticeFracMean A D) atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (latticeN_tendsto hA).eventually (fractional_average_uniform hAD.neg hε)
  filter_upwards [h] with u hu
  have hh := hu (u / D)
  simpa only [latticeFracMean, neg_div, Real.dist_eq] using hh
set_option maxHeartbeats 4000000 in
theorem latticeN_ratio_identity {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    (latticeN A u + 1 : ℝ) / u = 1 / A + (1 - latticeRemainder A u) / u := by
  dsimp [latticeRemainder]
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem remainder_ratio_tendsto {A : ℝ} (hA : 0 < A) :
    Tendsto (fun u : ℝ => (1 - latticeRemainder A u) / u) atTop (𝓝 0) := by
  have hlo : ∀ᶠ u : ℝ in atTop, 0 ≤ (1 - latticeRemainder A u) / u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hr := latticeRemainder_bounds hA hu.le
    exact div_nonneg (by linarith [hr.2]) hu.le
  have hhi : ∀ᶠ u : ℝ in atTop, (1 - latticeRemainder A u) / u ≤ 1 / u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hr := latticeRemainder_bounds hA hu.le
    exact div_le_div_of_nonneg_right (by linarith [hr.1]) hu.le
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))
  exact squeeze_zero' hlo hhi (hi.congr (fun u => (one_div u).symm))
set_option maxHeartbeats 4000000 in
theorem latticeN_ratio_tendsto {A : ℝ} (hA : 0 < A) :
    Tendsto (fun u : ℝ => (latticeN A u + 1 : ℝ) / u) atTop (𝓝 (1 / A)) := by
  have hc : Tendsto (fun _ : ℝ => 1 / A) atTop (𝓝 (1 / A)) := tendsto_const_nhds
  have hh := hc.add (remainder_ratio_tendsto hA)
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (latticeN_ratio_identity hA hu).symm
set_option maxHeartbeats 4000000 in
noncomputable def boundedLatticeError (A D u : ℝ) : ℝ :=
  A * (latticeRemainder A u - (latticeRemainder A u) ^ 2) / (2 * D) +
    (1 - latticeRemainder A u) / 2
set_option maxHeartbeats 4000000 in
theorem boundedLatticeError_bounds {A D u : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hu : 0 ≤ u) : 0 ≤ boundedLatticeError A D u ∧
      boundedLatticeError A D u ≤ A / (2 * D) + 1 / 2 := by
  have hr := latticeRemainder_bounds hA hu
  have hrsq : 0 ≤ latticeRemainder A u - (latticeRemainder A u) ^ 2 := by
    nlinarith [mul_nonneg hr.1 (show 0 ≤ 1 - latticeRemainder A u by linarith [hr.2])]
  have hrupper : latticeRemainder A u - (latticeRemainder A u) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (latticeRemainder A u)]
  constructor
  · unfold boundedLatticeError
    exact add_nonneg (div_nonneg (mul_nonneg hA.le hrsq) (by positivity))
      (div_nonneg (by linarith [hr.2]) (by norm_num))
  · have ht₁ : A * (latticeRemainder A u - (latticeRemainder A u) ^ 2) / (2 * D) ≤
        A / (2 * D) := by
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have ht₂ : (1 - latticeRemainder A u) / 2 ≤ (1 : ℝ) / 2 := by linarith [hr.1]
    exact add_le_add ht₁ ht₂
set_option maxHeartbeats 4000000 in
theorem boundedLatticeError_ratio_tendsto {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    Tendsto (fun u : ℝ => boundedLatticeError A D u / u) atTop (𝓝 0) := by
  have hlo : ∀ᶠ u : ℝ in atTop, 0 ≤ boundedLatticeError A D u / u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_nonneg (boundedLatticeError_bounds hA hD hu.le).1 hu.le
  have hhi : ∀ᶠ u : ℝ in atTop,
      boundedLatticeError A D u / u ≤ (A / (2 * D) + 1 / 2) / u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_le_div_of_nonneg_right (boundedLatticeError_bounds hA hD hu.le).2 hu.le
  apply squeeze_zero' hlo hhi
  have hh := (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0)).const_mul
    (A / (2 * D) + 1 / 2)
  simp only [mul_zero] at hh
  exact hh.congr (fun u => (div_eq_mul_inv _ _).symm)
set_option maxHeartbeats 4000000 in
theorem latticeCount_asymptotic {A D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hAD : Irrational (A / D)) :
    Tendsto (fun u : ℝ => ((latticeCount A D u : ℝ) - u ^ 2 / (2 * A * D) -
      (A + D) * u / (2 * A * D)) / u) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := tendsto_const_nhds
  have hfrac := hc.sub (latticeFracMean_tendsto hA hAD)
  have hprod := (latticeN_ratio_tendsto hA).mul hfrac
  have htotal := (boundedLatticeError_ratio_tendsto hA hD).add hprod
  simp only [sub_self, mul_zero, add_zero] at htotal
  apply htotal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [latticeCount_remainder_identity hA hD hu.le]
  dsimp [boundedLatticeError]
  ring
set_option maxHeartbeats 4000000 in
theorem latticeCount_uniform_scaled_error {A D c₁ c₂ : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hAD : Irrational (A / D))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u ∈ Icc (c₁ * L) (c₂ * L),
      |(latticeCount A D u : ℝ) - u ^ 2 / (2 * A * D) -
        (A + D) * u / (2 * A * D)| ≤ ε * L := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have he := Metric.tendsto_nhds.mp (latticeCount_asymptotic hA hD hAD)
    (ε / c₂) (div_pos hε hc₂)
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) (R / c₁))] with L hL
  intro u hu
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  have hRL : R ≤ c₁ * L := by
    have h := (le_max_right (1 : ℝ) (R / c₁)).trans hL
    simpa only [mul_comm] using (div_le_iff₀ hc₁).mp h
  have hu0 : 0 < u := (mul_pos hc₁ hLpos).trans_le hu.1
  have hh := hR u (hRL.trans hu.1)
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hu0] at hh
  have hb := (div_lt_iff₀ hu0).mp hh
  have ht : (ε / c₂) * u ≤ ε * L := by
    calc
      _ ≤ (ε / c₂) * (c₂ * L) := mul_le_mul_of_nonneg_left hu.2 (by positivity)
      _ = _ := by field_simp
  exact hb.le.trans ht
end OMA.E710
end

-- module OMA.E710.SmoothCounting
section
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def latticeExponentPairs (A D u : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (latticeN A u + 1)).biUnion fun a =>
    (Finset.range (⌊(u - (a : ℝ) * A) / D⌋₊ + 1)).image fun b => (a, b)
set_option maxHeartbeats 4000000 in
theorem card_latticeExponentPairs (A D u : ℝ) :
    (latticeExponentPairs A D u).card = latticeCount A D u := by
  classical
  unfold latticeExponentPairs latticeCount
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro b c h
      exact congrArg Prod.snd h
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro z ha hb
    obtain ⟨a', _, hza⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, hzb⟩ := Finset.mem_image.mp hb
    exact hab (congrArg Prod.fst (hza.trans hzb.symm))
set_option maxHeartbeats 4000000 in
theorem mem_latticeExponentPairs {A D u : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hu : 0 ≤ u) (a b : ℕ) :
    (a, b) ∈ latticeExponentPairs A D u ↔ (a : ℝ) * A + (b : ℝ) * D ≤ u := by
  classical
  have hmem : (a, b) ∈ latticeExponentPairs A D u ↔
      a ≤ latticeN A u ∧ b ≤ ⌊(u - (a : ℝ) * A) / D⌋₊ := by
    simp [latticeExponentPairs, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
  rw [hmem]
  constructor
  · intro ⟨ha, hb⟩
    have haU : (a : ℝ) ≤ u / A :=
      (Nat.cast_le.mpr ha).trans (Nat.floor_le (div_nonneg hu hA.le))
    have hau : (a : ℝ) * A ≤ u := (le_div_iff₀ hA).mp haU
    have hnonneg : 0 ≤ (u - (a : ℝ) * A) / D := div_nonneg (by linarith) hD.le
    have hbU : (b : ℝ) ≤ (u - (a : ℝ) * A) / D :=
      (Nat.cast_le.mpr hb).trans (Nat.floor_le hnonneg)
    have hbu := (le_div_iff₀ hD).mp hbU
    linarith
  · intro h
    have hau : (a : ℝ) * A ≤ u := by
      have hb0 : 0 ≤ (b : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD.le
      linarith
    constructor
    · exact Nat.le_floor ((le_div_iff₀ hA).mpr hau)
    · exact Nat.le_floor ((le_div_iff₀ hD).mpr (by linarith))
set_option maxHeartbeats 4000000 in
theorem two_three_powers_injective :
    Function.Injective (fun ab : ℕ × ℕ => 2 ^ ab.1 * 3 ^ ab.2) := by
  intro ab cd h
  have htwo := congrArg (fun n : ℕ => n.factorization 2) h
  have hthree := congrArg (fun n : ℕ => n.factorization 3) h
  have hfac (a b : ℕ) : (2 ^ a * 3 ^ b).factorization =
      Finsupp.single 2 a + Finsupp.single 3 b := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp only [hfac, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by norm_num : (3 : ℕ) ≠ 2),
    Finsupp.single_eq_of_ne (by norm_num : (2 : ℕ) ≠ 3), add_zero, zero_add] at htwo hthree
  exact Prod.ext htwo hthree
set_option maxHeartbeats 4000000 in
noncomputable def smooth23Below (x : ℝ) : Finset ℕ :=
  if 1 ≤ x then
    (latticeExponentPairs (Real.log 2) (Real.log 3) (Real.log x)).image
      (fun ab : ℕ × ℕ => 2 ^ ab.1 * 3 ^ ab.2)
  else ∅
set_option maxHeartbeats 4000000 in
theorem card_smooth23Below {x : ℝ} (hx : 1 ≤ x) :
    (smooth23Below x).card = latticeCount (Real.log 2) (Real.log 3) (Real.log x) := by
  rw [smooth23Below, ite_eq_left hx, Finset.card_image_of_injective _ two_three_powers_injective,
    card_latticeExponentPairs]
set_option maxHeartbeats 4000000 in
theorem mem_smooth23Below {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    m ∈ smooth23Below x ↔ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b ∧ (m : ℝ) ≤ x := by
  classical
  rw [smooth23Below, ite_eq_left hx]
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hA : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbound (a b : ℕ) : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 ≤ Real.log x ↔
      ((2 ^ a * 3 ^ b : ℕ) : ℝ) ≤ x := by
    have hp : (0 : ℝ) < ((2 ^ a * 3 ^ b : ℕ) : ℝ) := by positivity
    rw [← Real.log_le_log_iff hp hx0]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · intro hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨a, b, rfl, (hbound a b).mp ((mem_latticeExponentPairs hA hD hlog a b).mp hab)⟩
  · rintro ⟨a, b, rfl, hab⟩
    apply Finset.mem_image.mpr
    exact ⟨(a, b), (mem_latticeExponentPairs hA hD hlog a b).mpr ((hbound a b).mpr hab), rfl⟩
set_option maxHeartbeats 4000000 in
noncomputable def smooth23CountLog (u : ℝ) : ℝ :=
  if 0 ≤ u then (latticeCount (Real.log 2) (Real.log 3) u : ℝ) else 0
set_option maxHeartbeats 4000000 in
theorem smooth23CountLog_eq_card (u : ℝ) :
    smooth23CountLog u = ((smooth23Below (Real.exp u)).card : ℝ) := by
  by_cases hu : 0 ≤ u
  · rw [smooth23CountLog, ite_eq_left hu, card_smooth23Below (Real.one_le_exp_iff.mpr hu),
      Real.log_exp]
  · simp [smooth23CountLog, hu, smooth23Below, Real.one_le_exp_iff]
end OMA.E710
end

-- module OMA.E710.IntegralCesaro
section
open Filter MeasureTheory Set
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem weighted_integral_average_tendsto {f w : ℝ → ℝ} {a c : ℝ}
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (hw : ∀ b, a ≤ b → IntervalIntegrable w volume a b)
    (hw0 : ∀ t, a ≤ t → 0 ≤ w t)
    (hdiv : Tendsto (fun b => ∫ t in a..b, w t) atTop atTop)
    (hlim : ∀ ε > 0, ∀ᶠ t : ℝ in atTop, |f t - c * w t| ≤ ε * w t) :
    Tendsto (fun b => (∫ t in a..b, f t) / (∫ t in a..b, w t)) atTop (𝓝 c) := by
  let e : ℝ → ℝ := fun t => f t - c * w t
  have he : ∀ b, a ≤ b → IntervalIntegrable e volume a b :=
    fun b hb => (hf b hb).sub ((hw b hb).const_mul c)
  have hz : Tendsto (fun b => (∫ t in a..b, e t) / (∫ t in a..b, w t))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim (ε / 2) (by positivity))
    let T := max a R
    have haT : a ≤ T := le_max_left _ _
    have hRT : R ≤ T := le_max_right _ _
    have hsmall : Tendsto
        (fun b => |∫ t in a..T, e t| / (∫ t in a..b, w t)) atTop (𝓝 0) := by
      have hi := tendsto_inv_atTop_zero.comp hdiv
      have hh := hi.const_mul |∫ t in a..T, e t|
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using hh
    have hsmall' := Metric.tendsto_nhds.mp hsmall (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop T, hdiv.eventually (eventually_gt_atTop 0),
      hsmall'] with b hTb hW hb
    have hab : a ≤ b := haT.trans hTb
    have heTb : IntervalIntegrable e volume T b := (he T haT).symm.trans (he b hab)
    have hwTb : IntervalIntegrable w volume T b := (hw T haT).symm.trans (hw b hab)
    have htail : |∫ t in T..b, e t| ≤ (ε / 2) * (∫ t in T..b, w t) := by
      calc
        _ ≤ ∫ t in T..b, |e t| := intervalIntegral.abs_integral_le_integral_abs hTb
        _ ≤ ∫ t in T..b, (ε / 2) * w t := by
          apply intervalIntegral.integral_mono_on hTb heTb.abs (hwTb.const_mul _)
          intro t ht
          exact hR t (hRT.trans ht.1)
        _ = _ := intervalIntegral.integral_const_mul _ _
    have hwinitial : 0 ≤ ∫ t in a..T, w t :=
      intervalIntegral.integral_nonneg haT (fun t ht => hw0 t ht.1)
    have hwle : (∫ t in T..b, w t) ≤ ∫ t in a..b, w t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hw T haT) hwTb]
      linarith
    have hnum : |∫ t in a..b, e t| ≤
        |∫ t in a..T, e t| + (ε / 2) * (∫ t in a..b, w t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (he T haT) heTb]
      exact (abs_add_le _ _).trans (add_le_add_right
        (htail.trans (mul_le_mul_of_nonneg_left hwle (by positivity))) _)
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hW]
    have hb' : |∫ t in a..T, e t| / (∫ t in a..b, w t) < ε / 2 := by
      simpa only [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (abs_nonneg _) hW.le)] using hb
    calc
      _ ≤ (|∫ t in a..T, e t| + (ε / 2) * (∫ t in a..b, w t)) /
          (∫ t in a..b, w t) := div_le_div_of_nonneg_right hnum hW.le
      _ = |∫ t in a..T, e t| / (∫ t in a..b, w t) + ε / 2 := by field_simp
      _ < ε := by linarith
  have hc : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hh := hz.add hc
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [hdiv.eventually (eventually_gt_atTop 0), eventually_ge_atTop a] with b hb hab
  dsimp only [e]
  rw [intervalIntegral.integral_sub (hf b hab) ((hw b hab).const_mul c),
    intervalIntegral.integral_const_mul]
  field_simp
  ring
end OMA.E710
end

-- module OMA.E710.PrimeMoments
section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def primeRootSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime,
    Real.log p * (p : ℝ) ^ (-(1 / 2 : ℝ))
set_option maxHeartbeats 4000000 in
theorem primeRootSum_abel {x : ℝ} (hx : 2 ≤ x) :
    primeRootSum x = Chebyshev.theta x * x ^ (-(1 / 2 : ℝ)) +
      (1 / 2 : ℝ) * ∫ t in 2..x, Chebyshev.theta t * t ^ (-(3 / 2 : ℝ)) := by
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n => Real.log n)
  have hdiff : ∀ t ∈ Icc (2 : ℝ) x,
      DifferentiableAt ℝ (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))) (Icc 2 x) := by
    rw [Real.deriv_rpow_const']
    refine ContinuousOn.integrableOn_Icc ?_
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact continuousAt_const.mul ((Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt)
  have hs : primeRootSum x =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) * a n := by
    unfold primeRootSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n.Prime <;> simp [a, hn, mul_comm]
  rw [hs, sum_mul_eq_sub_integral_mul₁ a (by simp [a]) (by simp [a]) x hdiff hint,
    ← intervalIntegral.integral_of_le hx]
  have ha : ∀ t : ℝ, (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n) = Chebyshev.theta t := by
    intro t
    simp only [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, a,
      Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [ha, Real.deriv_rpow_const]
  have hpow : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hpow]
  have hi : (∫ t in 2..x, -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * Chebyshev.theta t) =
      -(1 / 2 : ℝ) * ∫ t in 2..x, Chebyshev.theta t * t ^ (-(3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hi]
  ring
set_option maxHeartbeats 4000000 in
theorem rootKernel_integrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : t ≠ 0 := by linarith [ht.1]
  exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt
set_option maxHeartbeats 4000000 in
theorem thetaRootKernel_integrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.theta t * t ^ (-(3 / 2 : ℝ)))
      volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  let a : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
  have hg : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Icc 2 x) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt
  have hh := integrableOn_mul_sum_Icc a (m := 0) (by norm_num : (0 : ℝ) ≤ 2) hg
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  funext t
  simp [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, a, mul_comm]
set_option maxHeartbeats 4000000 in
theorem rootKernel_integral (x : ℝ) :
    (∫ t in (2 : ℝ)..x, t ^ (-(1 / 2 : ℝ))) =
      2 * (Real.sqrt x - Real.sqrt 2) := by
  have h := integral_rpow (a := (2 : ℝ)) (b := x) (r := -(1 / 2 : ℝ))
    (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))
  norm_num only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  rw [h, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring
set_option maxHeartbeats 4000000 in
theorem rootKernel_integral_tendsto :
    Tendsto (fun x : ℝ => ∫ t in (2 : ℝ)..x, t ^ (-(1 / 2 : ℝ))) atTop atTop := by
  have h := (tendsto_atTop_add_const_right atTop (-Real.sqrt 2)
    Real.tendsto_sqrt_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  simpa only [rootKernel_integral, sub_eq_add_neg] using h
set_option maxHeartbeats 4000000 in
theorem rootKernel_integral_ratio_tendsto :
    Tendsto (fun x : ℝ => (∫ t in (2 : ℝ)..x, t ^ (-(1 / 2 : ℝ))) / Real.sqrt x)
      atTop (𝓝 2) := by
  have hz := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul
    (2 * Real.sqrt 2)
  have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hh := hc.sub hz
  simp only [mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [rootKernel_integral]
  have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  field_simp
set_option maxHeartbeats 4000000 in
theorem thetaRootKernel_average_tendsto :
    Tendsto (fun x : ℝ =>
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t * t ^ (-(3 / 2 : ℝ))) /
        (∫ t in (2 : ℝ)..x, t ^ (-(1 / 2 : ℝ)))) atTop (𝓝 1) := by
  apply weighted_integral_average_tendsto
    (fun _ hx => thetaRootKernel_integrable hx)
    (fun _ hx => rootKernel_integrable hx)
    (fun t ht => Real.rpow_nonneg (by linarith) _)
    rootKernel_integral_tendsto
  intro ε hε
  have hh := Metric.tendsto_nhds.mp theta_ratio_tendsto ε hε
  filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [Real.dist_eq] at ht
  have hp : t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) / t := by
    convert Real.rpow_sub_one ht0.ne' (-(1 / 2 : ℝ)) using 1
    all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
    norm_num
  have he : Chebyshev.theta t * t ^ (-(3 / 2 : ℝ)) - 1 * t ^ (-(1 / 2 : ℝ)) =
      (Chebyshev.theta t / t - 1) * t ^ (-(1 / 2 : ℝ)) := by rw [hp]; ring
  rw [he, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
  exact mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg ht0.le _)
set_option maxHeartbeats 4000000 in
theorem thetaRootKernel_ratio_tendsto :
    Tendsto (fun x : ℝ =>
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t * t ^ (-(3 / 2 : ℝ))) / Real.sqrt x)
      atTop (𝓝 2) := by
  have hh := thetaRootKernel_average_tendsto.mul rootKernel_integral_ratio_tendsto
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [rootKernel_integral_tendsto.eventually (eventually_gt_atTop 0)] with x hx
  field_simp
set_option maxHeartbeats 4000000 in
theorem primeRootSum_ratio_tendsto :
    Tendsto (fun x : ℝ => primeRootSum x / Real.sqrt x) atTop (𝓝 2) := by
  have hh := theta_ratio_tendsto.add (thetaRootKernel_ratio_tendsto.const_mul (1 / 2 : ℝ))
  norm_num only at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [primeRootSum_abel hx]
  have hp : Chebyshev.theta x * x ^ (-(1 / 2 : ℝ)) / Real.sqrt x =
      Chebyshev.theta x / x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
    calc
      _ = Chebyshev.theta x / (Real.sqrt x * Real.sqrt x) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hx0.le]
  rw [add_div, hp]
  ring
end OMA.E710
end

-- module OMA.E710.PrimeWeights
section
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem factorWeight_lt_one {y : ℝ} (hy : 0 < y) {p : ℕ} (hp : 0 < p) :
    factorWeight y p < 1 := by
  have hs : 0 < Real.sqrt ((p : ℝ) / y) := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hp) hy)
  apply max_lt_iff.mpr
  refine ⟨zero_lt_one, ?_⟩
  unfold cofactorProfile
  apply (div_lt_iff₀ (by linarith : 0 < 1 + Real.sqrt ((p : ℝ) / y))).mpr
  linarith
set_option maxHeartbeats 4000000 in
theorem factorWeight_eq_profile {y : ℝ} (hy : 0 < y) {p : ℕ} (hp : (p : ℝ) ≤ y) :
    factorWeight y p = cofactorProfile (Real.sqrt ((p : ℝ) / y)) := by
  have hs : Real.sqrt ((p : ℝ) / y) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by simpa using (div_le_one hy).mpr hp)
  exact max_eq_right (cofactorProfile_nonneg (Real.sqrt_nonneg _) hs)
set_option maxHeartbeats 4000000 in
theorem factorWeight_eq_zero_of_ge {y : ℝ} (hy : 0 < y) {p : ℕ} (hp : y ≤ (p : ℝ)) :
    factorWeight y p = 0 := by
  have hs : 1 ≤ Real.sqrt ((p : ℝ) / y) := Real.le_sqrt_of_sq_le
    (by simpa using (le_div_iff₀ hy).mpr (by simpa using hp))
  apply max_eq_left
  unfold cofactorProfile
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
set_option maxHeartbeats 4000000 in
theorem one_sub_factorWeight {y : ℝ} (hy : 0 < y) {p : ℕ} (hp : (p : ℝ) ≤ y) :
    1 - factorWeight y p =
      2 * Real.sqrt ((p : ℝ) / y) / (1 + Real.sqrt ((p : ℝ) / y)) := by
  rw [factorWeight_eq_profile hy hp, cofactorProfile]
  have hs : 1 + Real.sqrt ((p : ℝ) / y) ≠ 0 := by positivity
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem factorWeight_odds {y : ℝ} (hy : 0 < y) {p : ℕ}
    (hp0 : 0 < p) (hpy : (p : ℝ) ≤ y) :
    factorWeight y p / (1 - factorWeight y p) = (Real.sqrt (y / (p : ℝ)) - 1) / 2 := by
  have hs : 0 < Real.sqrt ((p : ℝ) / y) :=
    Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hp0) hy)
  have hinv : Real.sqrt (y / (p : ℝ)) = (Real.sqrt ((p : ℝ) / y))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [one_sub_factorWeight hy hpy, factorWeight_eq_profile hy hpy, cofactorProfile, hinv]
  field_simp
end OMA.E710
end

-- module OMA.E710.PrimeWeightMean
section
open Filter
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def largePrimeRange (y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊y⌋₊).filter (fun p => 3 < p)
set_option maxHeartbeats 4000000 in
theorem mem_largePrimeRange {y : ℝ} {p : ℕ} :
    p ∈ largePrimeRange y ↔ p ≤ ⌊y⌋₊ ∧ p.Prime ∧ 3 < p := by
  simp only [largePrimeRange, Finset.mem_filter, Nat.mem_primesLE, and_assoc]
set_option maxHeartbeats 4000000 in
theorem sum_largePrimeRange (g : ℕ → ℝ) {y : ℝ} (hy : 3 ≤ y) :
    (∑ p ∈ largePrimeRange y, g p) = (∑ p ∈ Nat.primesLE ⌊y⌋₊, g p) - g 2 - g 3 := by
  classical
  have hp2 : 2 ∈ Nat.primesLE ⌊y⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (by norm_num only [Nat.cast_ofNat]; linarith), Nat.prime_two⟩
  have hp3 : 3 ∈ Nat.primesLE ⌊y⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor hy, Nat.prime_three⟩
  have hs : Nat.primesLE ⌊y⌋₊ = {2, 3} ∪ largePrimeRange y := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_largePrimeRange]
    constructor
    · intro hp
      have h := Nat.mem_primesLE.mp hp
      by_cases hp3 : 3 < p
      · exact Or.inr ⟨h.1, h.2, hp3⟩
      · have h2 := h.2.two_le
        omega
    · rintro ((rfl | rfl) | h)
      · exact hp2
      · exact hp3
      · exact Nat.mem_primesLE.mpr ⟨h.1, h.2.1⟩
  have hd : Disjoint ({2, 3} : Finset ℕ) (largePrimeRange y) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hh := (mem_largePrimeRange.mp hq).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  rw [hs, Finset.sum_union hd]
  simp only [Finset.sum_insert (by norm_num : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton]
  ring
set_option maxHeartbeats 4000000 in
noncomputable def primeLogMean (y : ℝ) : ℝ :=
  ∑ p ∈ largePrimeRange y,
    Real.log p * (factorWeight y p / (1 - factorWeight y p))
set_option maxHeartbeats 4000000 in
theorem primeLogMean_identity {y : ℝ} (hy : 3 ≤ y) :
    primeLogMean y = (Real.sqrt y / 2) *
      (primeRootSum y - Real.log 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) -
        Real.log 3 * (3 : ℝ) ^ (-(1 / 2 : ℝ))) -
      (1 / 2 : ℝ) * (Chebyshev.theta y - Real.log 2 - Real.log 3) := by
  have hy0 : 0 < y := by linarith
  have hs : primeLogMean y = ∑ p ∈ largePrimeRange y,
      ((Real.sqrt y / 2) * (Real.log p * (p : ℝ) ^ (-(1 / 2 : ℝ))) -
        (1 / 2 : ℝ) * Real.log p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have h := mem_largePrimeRange.mp hp
    have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr h.1).trans (Nat.floor_le hy0.le)
    rw [factorWeight_odds hy0 h.2.1.pos hpy, Real.sqrt_div hy0.le,
      Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow]
    ring
  rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_largePrimeRange _ hy, sum_largePrimeRange _ hy]
  rw [← Chebyshev.theta_eq_sum_primesLE]
  have hroot : (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log p * (p : ℝ) ^ (-(1 / 2 : ℝ))) =
      primeRootSum y := by simp only [primeRootSum, Nat.primesLE_eq_filter_Icc_zero]
  rw [hroot]
  norm_num only [Nat.cast_ofNat]
set_option maxHeartbeats 4000000 in
theorem primeLogMean_ratio_tendsto :
    Tendsto (fun y : ℝ => primeLogMean y / y) atTop (𝓝 (1 / 2)) := by
  let C := Real.log 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) +
    Real.log 3 * (3 : ℝ) ^ (-(1 / 2 : ℝ))
  let D := Real.log 2 + Real.log 3
  have hC := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (C / 2)
  have hD := (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0)).const_mul (D / 2)
  have hh := ((primeRootSum_ratio_tendsto.const_mul (1 / 2 : ℝ)).sub hC).sub
    (theta_ratio_tendsto.const_mul (1 / 2 : ℝ))
  have hh' := hh.add hD
  norm_num only [mul_zero, sub_zero, add_zero] at hh'
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with y hy
  simp only [Function.comp_apply]
  rw [primeLogMean_identity hy]
  have hy0 : 0 < y := by linarith
  have hs : Real.sqrt y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy0)
  have hsq := Real.mul_self_sqrt hy0.le
  dsimp [C, D]
  field_simp
  linear_combination -(primeRootSum y -
    (Real.log 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) +
      Real.log 3 * (3 : ℝ) ^ (-(1 / 2 : ℝ)))) * hsq
end OMA.E710
end

-- module OMA.E710.GeometricWeights
section
open MeasureTheory ProbabilityTheory
open scoped unitInterval
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem geometric_parameter_pos {p : unitInterval} (hp : p ≠ 0) : 0 < (p : ℝ) := by
  have hne : (p : ℝ) ≠ 0 := by
    intro h
    apply hp
    exact Subtype.ext h
  exact lt_of_le_of_ne p.property.1 hne.symm
set_option maxHeartbeats 4000000 in
theorem geometric_exp_hasSum {p : unitInterval} {s : ℝ}
    (hs : (1 - (p : ℝ)) * Real.exp s < 1) :
    HasSum (fun n : ℕ => ((1 - (p : ℝ)) ^ n * (p : ℝ)) * Real.exp (s * (n : ℝ)))
      ((p : ℝ) / (1 - (1 - (p : ℝ)) * Real.exp s)) := by
  have hnonneg : 0 ≤ (1 - (p : ℝ)) * Real.exp s :=
    mul_nonneg (by linarith [p.property.2]) (Real.exp_nonneg _)
  have hh := (hasSum_geometric_of_lt_one hnonneg hs).mul_left (p : ℝ)
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · funext n
    have he : Real.exp (s * (n : ℝ)) = (Real.exp s) ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [he, mul_pow]
    ring
  · rw [div_eq_mul_inv]
set_option maxHeartbeats 4000000 in
theorem geometric_exponential_moment {p : unitInterval} (hp : p ≠ 0) {s : ℝ}
    (hs : (1 - (p : ℝ)) * Real.exp s < 1) :
    (∫ n : ℕ, Real.exp (s * (n : ℝ)) ∂geometricMeasure p) =
      (p : ℝ) / (1 - (1 - (p : ℝ)) * Real.exp s) := by
  rw [integral_geometricMeasure hp]
  simpa only [smul_eq_mul] using (geometric_exp_hasSum hs).tsum_eq
end OMA.E710
end

-- module OMA.E710.ProductGeometric
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem geometric_exp_integrable {p : unitInterval} (hp : p ≠ 0) {s : ℝ}
    (hs : (1 - (p : ℝ)) * Real.exp s < 1) :
    Integrable (fun n : ℕ => Real.exp (s * (n : ℝ))) (geometricMeasure p) := by
  apply (integrable_geometricMeasure_iff hp).mpr
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (geometric_exp_hasSum hs).summable
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 4000000 in
noncomputable def geometricProduct (p : ι → unitInterval) : Measure (ι → ℕ) :=
  Measure.pi (fun i => geometricMeasure (p i))
set_option maxHeartbeats 4000000 in
instance geometricProduct_probability (p : ι → unitInterval) :
    IsProbabilityMeasure (geometricProduct p) := by
  unfold geometricProduct
  infer_instance
set_option maxHeartbeats 4000000 in
noncomputable def weightedExponent (v : ι → ℝ) (z : ι → ℕ) : ℝ :=
  ∑ i, v i * (z i : ℝ)
set_option maxHeartbeats 4000000 in
theorem exp_weightedExponent (v : ι → ℝ) (s : ℝ) (z : ι → ℕ) :
    Real.exp (s * weightedExponent v z) = ∏ i, Real.exp ((s * v i) * (z i : ℝ)) := by
  classical
  unfold weightedExponent
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc]
set_option maxHeartbeats 4000000 in
theorem geometricProduct_exp_integrable (p : ι → unitInterval) (hp : ∀ i, p i ≠ 0)
    (v : ι → ℝ) {s : ℝ} (hs : ∀ i, (1 - (p i : ℝ)) * Real.exp (s * v i) < 1) :
    Integrable (fun z => Real.exp (s * weightedExponent v z)) (geometricProduct p) := by
  simp_rw [exp_weightedExponent]
  rw [show geometricProduct p = Measure.pi (fun i => geometricMeasure (p i)) from rfl]
  exact Integrable.fintype_prod (𝕜 := ℝ) (E := ℕ) (μ := fun i => geometricMeasure (p i))
    (f := fun i (n : ℕ) => Real.exp ((s * v i) * (n : ℝ)))
    (fun i => geometric_exp_integrable (hp i) (hs i))
set_option maxHeartbeats 4000000 in
theorem geometricProduct_exponential_moment (p : ι → unitInterval) (hp : ∀ i, p i ≠ 0)
    (v : ι → ℝ) {s : ℝ} (hs : ∀ i, (1 - (p i : ℝ)) * Real.exp (s * v i) < 1) :
    (∫ z, Real.exp (s * weightedExponent v z) ∂geometricProduct p) =
      ∏ i, (p i : ℝ) / (1 - (1 - (p i : ℝ)) * Real.exp (s * v i)) := by
  simp_rw [exp_weightedExponent]
  rw [geometricProduct, integral_fintype_prod_eq_prod
    (fun i (n : ℕ) => Real.exp ((s * v i) * (n : ℝ)))]
  apply Finset.prod_congr rfl
  intro i _
  exact geometric_exponential_moment (hp i) (hs i)
set_option maxHeartbeats 4000000 in
theorem geometricProduct_exponential_tail (p : ι → unitInterval) (hp : ∀ i, p i ≠ 0)
    (v : ι → ℝ) {s : ℝ} (hs0 : 0 < s)
    (hs : ∀ i, (1 - (p i : ℝ)) * Real.exp (s * v i) < 1) (T : ℝ) :
    (geometricProduct p).real {z | T ≤ weightedExponent v z} ≤
      Real.exp (-(s * T)) *
        ∏ i, (p i : ℝ) / (1 - (1 - (p i : ℝ)) * Real.exp (s * v i)) := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := geometricProduct p) (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))
    (geometricProduct_exp_integrable p hp v hs) (Real.exp (s * T))
  have he : {z : ι → ℕ | Real.exp (s * T) ≤ Real.exp (s * weightedExponent v z)} =
      {z | T ≤ weightedExponent v z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ hs0]
  rw [he, geometricProduct_exponential_moment p hp v hs] at hm
  have h : (geometricProduct p).real {z | T ≤ weightedExponent v z} ≤
      (∏ i, (p i : ℝ) / (1 - (1 - (p i : ℝ)) * Real.exp (s * v i))) /
        Real.exp (s * T) := by
    apply (le_div_iff₀ (Real.exp_pos (s * T))).mpr
    rw [mul_comm]
    exact hm
  simpa only [div_eq_mul_inv, Real.exp_neg, mul_comm] using h
end OMA.E710
end

-- module OMA.E710.LocalLattice
section
open Filter Set
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem latticeCount_global_bound {A D u : ℝ} (hA : 0 < A) (hD : 0 < D) (hu : 0 ≤ u) :
    (latticeCount A D u : ℝ) ≤ (1 + u / A) * (1 + u / D) := by
  have hn : latticeCount A D u ≤ (latticeN A u + 1) * (⌊u / D⌋₊ + 1) := by
    unfold latticeCount
    calc
      _ ≤ ∑ _a ∈ Finset.range (latticeN A u + 1), (⌊u / D⌋₊ + 1) := by
        apply Finset.sum_le_sum
        intro a _
        apply Nat.add_le_add_right
        apply Nat.floor_mono
        apply div_le_div_of_nonneg_right _ hD.le
        have ha0 : 0 ≤ (a : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA.le
        linarith
      _ = _ := by simp
  have hcast : (latticeCount A D u : ℝ) ≤
      (latticeN A u + 1 : ℝ) * (⌊u / D⌋₊ + 1 : ℝ) := by exact_mod_cast hn
  have hN : (latticeN A u + 1 : ℝ) ≤ 1 + u / A := by
    have h := Nat.floor_le (div_nonneg hu hA.le)
    dsimp [latticeN]
    linarith
  have hM : (⌊u / D⌋₊ + 1 : ℝ) ≤ 1 + u / D := by
    have h := Nat.floor_le (div_nonneg hu hD.le)
    linarith
  exact hcast.trans (mul_le_mul hN hM (by positivity) (by positivity))
set_option maxHeartbeats 4000000 in
noncomputable def latticeError (A D u : ℝ) : ℝ :=
  (latticeCount A D u : ℝ) - u ^ 2 / (2 * A * D) - (A + D) * u / (2 * A * D)
set_option maxHeartbeats 4000000 in
theorem lattice_increment_identity (A D u v : ℝ) :
    (latticeCount A D (u + v) : ℝ) - (latticeCount A D u : ℝ) -
      u * v / (A * D) - (v ^ 2 + (A + D) * v) / (2 * A * D) =
        latticeError A D (u + v) - latticeError A D u := by
  unfold latticeError
  ring
set_option maxHeartbeats 4000000 in
theorem lattice_uniform_increment_error {A D c₁ c₂ : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hAD : Irrational (A / D))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u ∈ Icc (c₁ * L) (c₂ * L), ∀ v : ℝ,
      |v| ≤ (c₁ / 2) * L →
      |(latticeCount A D (u + v) : ℝ) - (latticeCount A D u : ℝ) -
        u * v / (A * D) - (v ^ 2 + (A + D) * v) / (2 * A * D)| ≤ ε * L := by
  have hc : c₁ / 2 ≤ c₂ + c₁ / 2 := by linarith
  have he := latticeCount_uniform_scaled_error hA hD hAD
    (show 0 < c₁ / 2 by linarith) hc (show 0 < ε / 2 by positivity)
  filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro u hu v hv
  have hv' := abs_le.mp hv
  have hu' : u ∈ Icc ((c₁ / 2) * L) ((c₂ + c₁ / 2) * L) := by
    constructor <;> nlinarith [hu.1, hu.2]
  have huv : u + v ∈ Icc ((c₁ / 2) * L) ((c₂ + c₁ / 2) * L) := by
    constructor <;> nlinarith [hu.1, hu.2, hv'.1, hv'.2]
  rw [lattice_increment_identity]
  exact (abs_sub _ _).trans (by
    have h₁ := hL u hu'
    have h₂ := hL (u + v) huv
    change |latticeError A D (u + v)| ≤ (ε / 2) * L at h₂
    change |latticeError A D u| ≤ (ε / 2) * L at h₁
    linarith)
end OMA.E710
end

-- module OMA.E710.ExponentialTail
section
open MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def tiltFactor (δ : ℝ) : ℝ := (1 + δ) / (1 - δ * (1 + δ))
set_option maxHeartbeats 4000000 in
theorem exp_sub_one_le_small {t δ : ℝ} (ht : 0 ≤ t) (htδ : t ≤ δ) (hδ : δ ≤ 1) :
    Real.exp t - 1 ≤ (1 + δ) * t := by
  have hn : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht]; exact htδ.trans hδ
  have h := Real.norm_exp_sub_one_sub_id_le hn
  simp only [Real.norm_eq_abs, abs_of_nonneg ht] at h
  have h' := (le_abs_self (Real.exp t - 1 - t)).trans h
  have ht2 : t ^ 2 ≤ δ * t := by nlinarith
  nlinarith
set_option maxHeartbeats 4000000 in
theorem geometric_small_exponent {b t δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (ht0 : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : δ * (1 + δ) < 1) (ht : t ≤ δ * (1 - b)) :
    b * Real.exp t < 1 ∧
      (1 - b) / (1 - b * Real.exp t) ≤
        Real.exp (tiltFactor δ * (b / (1 - b)) * t) := by
  have hh : 0 < 1 - b := sub_pos.mpr hb1
  have hq : 0 < 1 - δ * (1 + δ) := sub_pos.mpr hδ
  have htδ : t ≤ δ := ht.trans (by nlinarith)
  have he : Real.exp t - 1 ≤ (1 + δ) * t := exp_sub_one_le_small ht0 htδ hδ1
  have he0 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp_iff.mpr ht0]
  have hbe : b * (Real.exp t - 1) ≤ Real.exp t - 1 := by nlinarith
  have hd : (1 - b) * (1 - δ * (1 + δ)) ≤ 1 - b * Real.exp t := by
    calc
      _ = (1 - b) - (1 + δ) * (δ * (1 - b)) := by ring
      _ ≤ (1 - b) - (1 + δ) * t := by nlinarith
      _ ≤ (1 - b) - (Real.exp t - 1) := by linarith
      _ ≤ 1 - b * Real.exp t := by nlinarith
  have hd0 : 0 < 1 - b * Real.exp t := (mul_pos hh hq).trans_le hd
  refine ⟨by linarith, ?_⟩
  have hratio : 0 < (1 - b) / (1 - b * Real.exp t) := div_pos hh hd0
  have hlog : Real.log ((1 - b) / (1 - b * Real.exp t)) ≤
      tiltFactor δ * (b / (1 - b)) * t := by
    calc
      _ ≤ (1 - b) / (1 - b * Real.exp t) - 1 := Real.log_le_sub_one_of_pos hratio
      _ = b * (Real.exp t - 1) / (1 - b * Real.exp t) := by field_simp; ring
      _ ≤ b * ((1 + δ) * t) / (1 - b * Real.exp t) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hb0) hd0.le
      _ ≤ b * ((1 + δ) * t) / ((1 - b) * (1 - δ * (1 + δ))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hh hq) hd
      _ = _ := by unfold tiltFactor; field_simp
  simpa only [Real.exp_log hratio] using Real.exp_le_exp.mpr hlog
set_option maxHeartbeats 4000000 in
theorem exists_small_tilt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (1 + δ) < 1 ∧ tiltFactor δ ≤ 1 + ε := by
  let δ := min (1 / 4 : ℝ) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  have hδsq : δ ^ 2 ≤ δ / 4 := by nlinarith
  have hq : 0 < 1 - δ * (1 + δ) := by nlinarith
  refine ⟨δ, hδ0, by linarith, by linarith, ?_⟩
  unfold tiltFactor
  apply (div_le_iff₀ hq).mpr
  have hlow : (1 / 2 : ℝ) ≤ 1 - δ * (1 + δ) := by nlinarith
  have hprod : ε / 2 ≤ ε * (1 - δ * (1 + δ)) :=
    by nlinarith [mul_le_mul_of_nonneg_left hlow hε.le]
  nlinarith
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 4000000 in
theorem geometricProduct_small_tilt (p : ι → unitInterval) (hp : ∀ i, p i ≠ 0)
    (v : ι → ℝ) {s δ : ℝ} (hs0 : 0 < s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : δ * (1 + δ) < 1)
    (ht0 : ∀ i, 0 ≤ s * v i) (ht : ∀ i, s * v i ≤ δ * (p i : ℝ)) (T : ℝ) :
    (geometricProduct p).real {z | T ≤ weightedExponent v z} ≤
      Real.exp (-s * (T - tiltFactor δ *
        ∑ i, v i * ((1 - (p i : ℝ)) / (p i : ℝ)))) := by
  classical
  have hb (i : ι) := geometric_small_exponent
    (by linarith [(p i).property.2] : 0 ≤ 1 - (p i : ℝ))
    (by linarith [geometric_parameter_pos (hp i)] : 1 - (p i : ℝ) < 1)
    (ht0 i) hδ0 hδ1 hδ (by simpa using ht i)
  have hbound : (∏ i, (p i : ℝ) / (1 - (1 - (p i : ℝ)) * Real.exp (s * v i))) ≤
      Real.exp (s * tiltFactor δ * ∑ i, v i * ((1 - (p i : ℝ)) / (p i : ℝ))) := by
    calc
      _ ≤ ∏ i, Real.exp (tiltFactor δ * ((1 - (p i : ℝ)) / (p i : ℝ)) * (s * v i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact div_nonneg (p i).property.1 (by linarith [(hb i).1])
        · intro i _
          simpa only [sub_sub_cancel] using (hb i).2
      _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have htail := geometricProduct_exponential_tail p hp v hs0 (fun i => (hb i).1) T
  calc
    _ ≤ Real.exp (-(s * T)) *
        Real.exp (s * tiltFactor δ * ∑ i, v i * ((1 - (p i : ℝ)) / (p i : ℝ))) :=
      htail.trans (mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end OMA.E710
end

-- module OMA.E710.PrimeDistribution
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
abbrev PrimeIndex (y : ℝ) := ↥(largePrimeRange y)
set_option maxHeartbeats 4000000 in
noncomputable def primeParameter (y : ℝ) (p : ℕ) : unitInterval :=
  ⟨1 - factorWeight y p,
    ⟨sub_nonneg.mpr (factorWeight_le_one y p), by linarith [factorWeight_nonneg y p]⟩⟩
set_option maxHeartbeats 4000000 in
theorem primeParameter_ne_zero {y : ℝ} (hy : 0 < y) (p : PrimeIndex y) :
    primeParameter y p ≠ 0 := by
  have hp := (mem_largePrimeRange.mp p.property).2.1.pos
  have hh := factorWeight_lt_one hy hp
  intro he
  have hc := congrArg (fun q : unitInterval => (q : ℝ)) he
  change 1 - factorWeight y p = 0 at hc
  linarith
set_option maxHeartbeats 4000000 in
noncomputable def primeDistribution (y : ℝ) : Measure (PrimeIndex y → ℕ) :=
  geometricProduct (fun p => primeParameter y p)
set_option maxHeartbeats 4000000 in
noncomputable def primeLogValue (y : ℝ) : (PrimeIndex y → ℕ) → ℝ :=
  weightedExponent (fun p => Real.log (p : ℕ))
set_option maxHeartbeats 4000000 in
instance primeDistribution_probability (y : ℝ) : IsProbabilityMeasure (primeDistribution y) := by
  unfold primeDistribution
  infer_instance
set_option maxHeartbeats 4000000 in
theorem sqrt_ratio_le_primeParameter {y : ℝ} (hy : 0 < y) {p : ℕ} (hpy : (p : ℝ) ≤ y) :
    Real.sqrt ((p : ℝ) / y) ≤ (primeParameter y p : ℝ) := by
  change Real.sqrt ((p : ℝ) / y) ≤ 1 - factorWeight y p
  rw [one_sub_factorWeight hy hpy]
  have hs0 := Real.sqrt_nonneg ((p : ℝ) / y)
  have hs1 : Real.sqrt ((p : ℝ) / y) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by simpa using (div_le_one hy).mpr hpy)
  apply (le_div_iff₀ (by positivity : 0 < 1 + Real.sqrt ((p : ℝ) / y))).mpr
  nlinarith
set_option maxHeartbeats 4000000 in
theorem prime_tilt_exponent_bound {y δ : ℝ} (hy : 0 < y) (hδ : 0 ≤ δ) (p : PrimeIndex y) :
    0 ≤ (δ / (2 * Real.sqrt y)) * Real.log (p : ℕ) ∧
      (δ / (2 * Real.sqrt y)) * Real.log (p : ℕ) ≤ δ * (primeParameter y p : ℝ) := by
  have hm := mem_largePrimeRange.mp p.property
  have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr hm.1).trans (Nat.floor_le hy.le)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hm.2.1.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hm.2.1.one_le
  constructor
  · exact mul_nonneg (by positivity) (Real.log_nonneg hp1)
  · have hlog : Real.log (p : ℕ) ≤ 2 * Real.sqrt (p : ℕ) := by
      have h := Real.log_le_rpow_div (le_of_lt hp0) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h
      linarith
    calc
      _ ≤ (δ / (2 * Real.sqrt y)) * (2 * Real.sqrt (p : ℕ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = δ * Real.sqrt ((p : ℝ) / y) := by
        rw [Real.sqrt_div (le_of_lt hp0)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_ratio_le_primeParameter hy hpy) hδ
set_option maxHeartbeats 4000000 in
theorem primeDistribution_tilt_bound {y δ : ℝ} (hy : 0 < y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ * (1 + δ) < 1) (T : ℝ) :
    (primeDistribution y).real {z | T ≤ primeLogValue y z} ≤
      Real.exp (-(δ / (2 * Real.sqrt y)) * (T - tiltFactor δ * primeLogMean y)) := by
  have hh := geometricProduct_small_tilt (fun p : PrimeIndex y => primeParameter y p)
    (primeParameter_ne_zero hy) (fun p => Real.log (p : ℕ))
    (by positivity : 0 < δ / (2 * Real.sqrt y)) hδ0.le hδ1 hδ
    (fun p => (prime_tilt_exponent_bound hy hδ0.le p).1)
    (fun p => (prime_tilt_exponent_bound hy hδ0.le p).2) T
  have hsum : (∑ p : PrimeIndex y,
      Real.log (p : ℕ) * (factorWeight y p / (1 - factorWeight y p))) = primeLogMean y :=
    (largePrimeRange y).sum_coe_sort
      (fun p : ℕ => Real.log p * (factorWeight y p / (1 - factorWeight y p)))
  simpa only [primeDistribution, primeLogValue, primeParameter, sub_sub_cancel, hsum] using hh
set_option maxHeartbeats 4000000 in
theorem primeLogMean_scaled_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun L : ℝ => primeLogMean (β * L) / L) atTop (𝓝 (β / 2)) := by
  have hh := (primeLogMean_ratio_tendsto.comp (tendsto_id.const_mul_atTop hβ)).mul_const β
  have hlimit : (1 / 2 : ℝ) * β = β / 2 := by ring
  rw [hlimit] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only [Function.comp_apply, id_eq]
  field_simp
set_option maxHeartbeats 4000000 in
theorem primeDistribution_exponential_concentration {β θ : ℝ} (hβ : 0 < β)
    (hθ : β / 2 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      (primeDistribution (β * L)).real {z | θ * L ≤ primeLogValue (β * L) z} ≤
        Real.exp (-c * Real.sqrt L) := by
  let ε := (θ - β / 2) / β
  have hε : 0 < ε := div_pos (by linarith) hβ
  obtain ⟨δ, hδ0, hδ1, hδ, hK⟩ := exists_small_tilt hε
  have hK0 : 0 < tiltFactor δ := by
    unfold tiltFactor
    exact div_pos (by linarith) (by linarith)
  have hKθ : tiltFactor δ * (β / 2) < θ := by
    have hh := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ β / 2)
    dsimp [ε] at hh
    have hb0 : β ≠ 0 := hβ.ne'
    field_simp at hh
    nlinarith
  let α := (θ - tiltFactor δ * (β / 2)) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hlim : Tendsto (fun L : ℝ => θ - tiltFactor δ * (primeLogMean (β * L) / L))
      atTop (𝓝 (θ - tiltFactor δ * (β / 2))) :=
    tendsto_const_nhds.sub ((primeLogMean_scaled_tendsto hβ).const_mul (tiltFactor δ))
  have hg : ∀ᶠ L : ℝ in atTop, α < θ - tiltFactor δ * (primeLogMean (β * L) / L) :=
    hlim.eventually (eventually_gt_nhds (by dsimp [α]; linarith))
  let c := δ * α / (2 * Real.sqrt β)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [hg, eventually_gt_atTop (0 : ℝ)] with L hgap hL
  have hy : 0 < β * L := mul_pos hβ hL
  have hgap' : α * L ≤ θ * L - tiltFactor δ * primeLogMean (β * L) := by
    have hh := mul_le_mul_of_nonneg_right hgap.le hL.le
    rwa [sub_mul, mul_assoc, div_mul_cancel₀ _ hL.ne'] at hh
  calc
    _ ≤ Real.exp (-(δ / (2 * Real.sqrt (β * L))) *
        (θ * L - tiltFactor δ * primeLogMean (β * L))) :=
      primeDistribution_tilt_bound hy hδ0 hδ1 hδ (θ * L)
    _ ≤ Real.exp (-(δ / (2 * Real.sqrt (β * L))) * (α * L)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hgap'
        (neg_nonpos.mpr (by positivity : 0 ≤ δ / (2 * Real.sqrt (β * L))))
    _ = _ := by
      congr 1
      rw [Real.sqrt_mul hβ.le]
      dsimp [c]
      have hsβ : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
      have hsL : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
      have hsq := Real.mul_self_sqrt hL.le
      field_simp
      nlinarith [hsq]
end OMA.E710
end

-- module OMA.E710.PrimeArithmetic
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def rhoHom (y : ℝ) : ℕ →* ℝ where
  toFun := rho y
  map_one' := rho_one y
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, rho]
    by_cases hb : b = 0
    · simp [hb, rho]
    exact rho_mul y ha hb
set_option maxHeartbeats 4000000 in
theorem rho_prime {y : ℝ} {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    rho y p = factorWeight y p := by
  simp [rho, largeFactors, Nat.primeFactorsList_prime hp, hp3, hp.ne_zero]
set_option maxHeartbeats 4000000 in
noncomputable def primeInteger (y : ℝ) (z : PrimeIndex y → ℕ) : ℕ :=
  ∏ p : PrimeIndex y, (p : ℕ) ^ z p
set_option maxHeartbeats 4000000 in
theorem primeInteger_pos (y : ℝ) (z : PrimeIndex y → ℕ) : 0 < primeInteger y z := by
  classical
  unfold primeInteger
  apply Finset.prod_pos
  intro p _
  exact pow_pos (mem_largePrimeRange.mp p.property).2.1.pos _
set_option maxHeartbeats 4000000 in
theorem rho_primeInteger (y : ℝ) (z : PrimeIndex y → ℕ) :
    rho y (primeInteger y z) = ∏ p : PrimeIndex y, factorWeight y p ^ z p := by
  classical
  change rhoHom y (∏ p : PrimeIndex y, (p : ℕ) ^ z p) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro p _
  rw [map_pow]
  change rho y (p : ℕ) ^ z p = _
  rw [rho_prime (mem_largePrimeRange.mp p.property).2.1
    (mem_largePrimeRange.mp p.property).2.2]
set_option maxHeartbeats 4000000 in
theorem primeInteger_factorization (y : ℝ) (z : PrimeIndex y → ℕ) (q : PrimeIndex y) :
    (primeInteger y z).factorization q = z q := by
  classical
  unfold primeInteger
  rw [Nat.factorization_prod (fun p _ =>
    pow_ne_zero _ (mem_largePrimeRange.mp p.property).2.1.ne_zero)]
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single q]
  · rw [(mem_largePrimeRange.mp q.property).2.1.factorization_pow,
      Finsupp.single_eq_same]
  · intro p _ hpq
    rw [(mem_largePrimeRange.mp p.property).2.1.factorization_pow,
      Finsupp.single_eq_of_ne (fun h => hpq (Subtype.ext h.symm))]
  · simp
set_option maxHeartbeats 4000000 in
theorem primeInteger_injective (y : ℝ) : Function.Injective (primeInteger y) := by
  intro z w h
  funext p
  have hh := congrArg (fun n : ℕ => n.factorization p) h
  simpa only [primeInteger_factorization] using hh
set_option maxHeartbeats 4000000 in
theorem log_primeInteger (y : ℝ) (z : PrimeIndex y → ℕ) :
    Real.log (primeInteger y z : ℝ) = primeLogValue y z := by
  classical
  unfold primeInteger primeLogValue weightedExponent
  rw [Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
    ring
  · intro p _
    have hp := (mem_largePrimeRange.mp p.property).2.1.pos
    positivity
set_option maxHeartbeats 4000000 in
noncomputable def primeMassNormalizer (y : ℝ) : ℝ :=
  (∏ p : PrimeIndex y, (1 - factorWeight y p))⁻¹
set_option maxHeartbeats 4000000 in
theorem primeMassNormalizer_pos {y : ℝ} (hy : 0 < y) : 0 < primeMassNormalizer y := by
  classical
  unfold primeMassNormalizer
  apply inv_pos.mpr
  apply Finset.prod_pos
  intro p _
  exact sub_pos.mpr (factorWeight_lt_one hy (mem_largePrimeRange.mp p.property).2.1.pos)
set_option maxHeartbeats 4000000 in
theorem primeDistribution_singleton {y : ℝ} (hy : 0 < y) (z : PrimeIndex y → ℕ) :
    (primeDistribution y).real {z} = rho y (primeInteger y z) / primeMassNormalizer y := by
  classical
  change (Measure.pi (fun p : PrimeIndex y => geometricMeasure (primeParameter y p))).real {z} = _
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have he (p : PrimeIndex y) :
      (geometricMeasure (primeParameter y p) {z p}).toReal =
        factorWeight y p ^ z p * (1 - factorWeight y p) := by
    change (geometricMeasure (primeParameter y p)).real {z p} = _
    rw [geometricMeasure_real_singleton (primeParameter_ne_zero hy p)]
    simp only [primeParameter, sub_sub_cancel]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, rho_primeInteger]
  simp only [primeMassNormalizer, div_eq_mul_inv, inv_inv]
end OMA.E710
end

-- module OMA.E710.ProfileLosses
section
open Set Filter MeasureTheory
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def leftLogCoordinate (x : ℝ) : ℝ := -Real.log x + 1 - x
set_option maxHeartbeats 4000000 in
noncomputable def rightLogCoordinate (x : ℝ) : ℝ := -Real.log x - 1 + x
set_option maxHeartbeats 4000000 in
theorem leftParameter_map {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    leftParameter (leftParameterMap x) = x := by
  have ht : leftParameterMap x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have hh := leftParameterMap_strictMono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
      simpa [leftParameterMap] using hh
    · have hh := leftParameterMap_strictMono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
      simpa [leftParameterMap] using hh
  exact leftParameterMap_strictMono.injOn (leftParameter_spec ht).1 hx (leftParameter_spec ht).2
set_option maxHeartbeats 4000000 in
theorem rightParameter_map {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    rightParameter (rightParameterMap x) = x := by
  have ht : rightParameterMap x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have hh := rightParameterMap_strictMono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
      simpa [rightParameterMap] using hh
    · have hh := rightParameterMap_strictMono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
      simpa [rightParameterMap] using hh
  exact rightParameterMap_strictMono.injOn (rightParameter_spec ht).1 hx (rightParameter_spec ht).2
set_option maxHeartbeats 4000000 in
theorem exp_neg_leftLogCoordinate {x : ℝ} (hx : 0 < x) :
    Real.exp (-leftLogCoordinate x) = leftParameterMap x := by
  have he : -leftLogCoordinate x = Real.log x + (x - 1) := by unfold leftLogCoordinate; ring
  rw [he, Real.exp_add, Real.exp_log hx, leftParameterMap]
set_option maxHeartbeats 4000000 in
theorem exp_neg_rightLogCoordinate {x : ℝ} (hx : 0 < x) :
    Real.exp (-rightLogCoordinate x) = rightParameterMap x := by
  have he : -rightLogCoordinate x = Real.log x + (1 - x) := by unfold rightLogCoordinate; ring
  rw [he, Real.exp_add, Real.exp_log hx, rightParameterMap]
set_option maxHeartbeats 4000000 in
theorem leftLogCoordinate_nonneg {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ leftLogCoordinate x := by
  have hh := Real.log_nonpos hx.le hx1
  unfold leftLogCoordinate
  linarith
set_option maxHeartbeats 4000000 in
theorem rightLogCoordinate_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ rightLogCoordinate x := by
  have hh := Real.log_le_sub_one_of_pos hx
  unfold rightLogCoordinate
  linarith
set_option maxHeartbeats 4000000 in
theorem leftLogCoordinate_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt leftLogCoordinate (-x⁻¹ - 1) x := by
  convert ((Real.hasDerivAt_log hx).neg.add_const 1).sub (hasDerivAt_id x) using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  funext t
  rfl
set_option maxHeartbeats 4000000 in
theorem rightLogCoordinate_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt rightLogCoordinate (-x⁻¹ + 1) x := by
  convert ((Real.hasDerivAt_log hx).neg.sub_const 1).add (hasDerivAt_id x) using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  funext t
  rfl
set_option maxHeartbeats 4000000 in
theorem leftLoss_continuousOn :
    ContinuousOn (fun s : ℝ => leftParameter (Real.exp (-s))) (Ici 0) := by
  apply leftParameter_continuousOn.comp (Real.continuous_exp.comp continuous_neg).continuousOn
  intro s hs
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
set_option maxHeartbeats 4000000 in
theorem rightLoss_continuousOn :
    ContinuousOn (fun s : ℝ => rightParameter (Real.exp (-s))) (Ici 0) := by
  apply rightParameter_continuousOn.comp (Real.continuous_exp.comp continuous_neg).continuousOn
  intro s hs
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
set_option maxHeartbeats 4000000 in
theorem leftLoss_coordinate_integral {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (∫ s in 0..leftLogCoordinate x, leftParameter (Real.exp (-s))) =
      3 / 2 - x - x ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc x 1, HasDerivAt leftLogCoordinate (-t⁻¹ - 1) t := by
    rw [uIcc_of_le hx1]
    intro t ht
    exact leftLogCoordinate_deriv (ne_of_gt (hx.trans_le ht.1))
  have hc : ContinuousOn (fun t : ℝ => -t⁻¹ - 1) (uIcc x 1) := by
    rw [uIcc_of_le hx1]
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hx.trans_le ht.1)
    fun_prop
  have hg : ContinuousOn (fun s : ℝ => leftParameter (Real.exp (-s)))
      (leftLogCoordinate '' uIcc x 1) := by
    apply leftLoss_continuousOn.mono
    rintro s ⟨t, ht, rfl⟩
    rw [uIcc_of_le hx1] at ht
    exact leftLogCoordinate_nonneg (hx.trans_le ht.1) ht.2
  have hi := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  have hcoord1 : leftLogCoordinate 1 = 0 := by simp [leftLogCoordinate]
  rw [hcoord1, intervalIntegral.integral_symm (a := 0) (b := leftLogCoordinate x)] at hi
  have he : (∫ t in x..1,
      ((fun s : ℝ => leftParameter (Real.exp (-s))) ∘ leftLogCoordinate) t * (-t⁻¹ - 1)) =
        -(∫ t in x..1, (1 + t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx1] at ht
    have ht0 : 0 < t := hx.trans_le ht.1
    simp only [Function.comp_apply, exp_neg_leftLogCoordinate ht0, leftParameter_map ⟨ht0.le, ht.2⟩]
    field_simp
    ring
  rw [he] at hi
  have hf : (∫ t in x..1, (1 + t)) = 3 / 2 - x - x ^ 2 / 2 := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  linarith
set_option maxHeartbeats 4000000 in
theorem rightLoss_coordinate_integral {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (∫ s in 0..rightLogCoordinate x, rightParameter (Real.exp (-s))) =
      1 / 2 - x + x ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc x 1, HasDerivAt rightLogCoordinate (-t⁻¹ + 1) t := by
    rw [uIcc_of_le hx1]
    intro t ht
    exact rightLogCoordinate_deriv (ne_of_gt (hx.trans_le ht.1))
  have hc : ContinuousOn (fun t : ℝ => -t⁻¹ + 1) (uIcc x 1) := by
    rw [uIcc_of_le hx1]
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hx.trans_le ht.1)
    fun_prop
  have hg : ContinuousOn (fun s : ℝ => rightParameter (Real.exp (-s)))
      (rightLogCoordinate '' uIcc x 1) := by
    apply rightLoss_continuousOn.mono
    rintro s ⟨t, ht, rfl⟩
    rw [uIcc_of_le hx1] at ht
    exact rightLogCoordinate_nonneg (hx.trans_le ht.1)
  have hi := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  have hcoord1 : rightLogCoordinate 1 = 0 := by simp [rightLogCoordinate]
  rw [hcoord1, intervalIntegral.integral_symm (a := 0) (b := rightLogCoordinate x)] at hi
  have he : (∫ t in x..1,
      ((fun s : ℝ => rightParameter (Real.exp (-s))) ∘ rightLogCoordinate) t * (-t⁻¹ + 1)) =
        -(∫ t in x..1, (1 - t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx1] at ht
    have ht0 : 0 < t := hx.trans_le ht.1
    simp only [Function.comp_apply, exp_neg_rightLogCoordinate ht0, rightParameter_map ⟨ht0.le, ht.2⟩]
    field_simp
    ring
  rw [he] at hi
  have hf : (∫ t in x..1, (1 - t)) = 1 / 2 - x + x ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  linarith
set_option maxHeartbeats 4000000 in
theorem exp_neg_mem_unit {b : ℝ} (hb : 0 ≤ b) : Real.exp (-b) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)⟩
set_option maxHeartbeats 4000000 in
theorem leftLoss_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ s in 0..b, leftParameter (Real.exp (-s))) =
      3 / 2 - leftParameter (Real.exp (-b)) - (leftParameter (Real.exp (-b))) ^ 2 / 2 := by
  have hs := leftParameter_spec (exp_neg_mem_unit hb)
  have hp : 0 < leftParameter (Real.exp (-b)) := by
    have hv : 0 < leftParameterMap (leftParameter (Real.exp (-b))) := by
      rw [hs.2]
      exact Real.exp_pos _
    unfold leftParameterMap at hv
    exact pos_of_mul_pos_left hv (Real.exp_nonneg _)
  have hc : leftLogCoordinate (leftParameter (Real.exp (-b))) = b := by
    have he := (exp_neg_leftLogCoordinate hp).trans hs.2
    exact neg_inj.mp (Real.exp_injective he)
  simpa only [hc] using leftLoss_coordinate_integral hp hs.1.2
set_option maxHeartbeats 4000000 in
theorem rightLoss_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ s in 0..b, rightParameter (Real.exp (-s))) =
      1 / 2 - rightParameter (Real.exp (-b)) + (rightParameter (Real.exp (-b))) ^ 2 / 2 := by
  have hs := rightParameter_spec (exp_neg_mem_unit hb)
  have hp : 0 < rightParameter (Real.exp (-b)) := by
    have hv : 0 < rightParameterMap (rightParameter (Real.exp (-b))) := by
      rw [hs.2]
      exact Real.exp_pos _
    unfold rightParameterMap at hv
    exact pos_of_mul_pos_left hv (Real.exp_nonneg _)
  have hc : rightLogCoordinate (rightParameter (Real.exp (-b))) = b := by
    have he := (exp_neg_rightLogCoordinate hp).trans hs.2
    exact neg_inj.mp (Real.exp_injective he)
  simpa only [hc] using rightLoss_coordinate_integral hp hs.1.2
end OMA.E710
end

-- module OMA.E710.PrimeSupport
section
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem primeInteger_factorization_outside (y : ℝ) (z : PrimeIndex y → ℕ) {q : ℕ}
    (hq : q ∉ largePrimeRange y) : (primeInteger y z).factorization q = 0 := by
  classical
  unfold primeInteger
  rw [Nat.factorization_prod (fun p _ =>
    pow_ne_zero _ (mem_largePrimeRange.mp p.property).2.1.ne_zero), Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [(mem_largePrimeRange.mp p.property).2.1.factorization_pow]
  apply Finsupp.single_eq_of_ne
  intro he
  exact hq (he ▸ p.property)
set_option maxHeartbeats 4000000 in
theorem primeInteger_not_dvd_two (y : ℝ) (z : PrimeIndex y → ℕ) :
    ¬2 ∣ primeInteger y z := by
  rw [Nat.prime_two.dvd_iff_one_le_factorization (primeInteger_pos y z).ne',
    primeInteger_factorization_outside y z]
  · omega
  · intro h
    have hh := (mem_largePrimeRange.mp h).2.2
    omega
set_option maxHeartbeats 4000000 in
theorem primeInteger_not_dvd_three (y : ℝ) (z : PrimeIndex y → ℕ) :
    ¬3 ∣ primeInteger y z := by
  rw [Nat.prime_three.dvd_iff_one_le_factorization (primeInteger_pos y z).ne',
    primeInteger_factorization_outside y z]
  · omega
  · intro h
    have hh := (mem_largePrimeRange.mp h).2.2
    omega
set_option maxHeartbeats 4000000 in
theorem rho_eq_zero_of_large_prime_dvd {y : ℝ} (hy : 0 < y) {p m : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpy : y ≤ (p : ℝ)) (hpm : p ∣ m) :
    rho y m = 0 := by
  obtain ⟨k, rfl⟩ := hpm
  change rhoHom y (p * k) = 0
  rw [map_mul]
  change rho y p * rho y k = 0
  rw [rho_prime hp hp3, factorWeight_eq_zero_of_ge hy hpy, zero_mul]
set_option maxHeartbeats 4000000 in
noncomputable def primeExponents (y : ℝ) (m : ℕ) (p : PrimeIndex y) : ℕ :=
  m.factorization p
set_option maxHeartbeats 4000000 in
theorem primeInteger_of_support_subset {y : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hs : m.factorization.support ⊆ largePrimeRange y) :
    primeInteger y (primeExponents y m) = m := by
  classical
  unfold primeInteger primeExponents
  calc
    _ = ∏ p ∈ largePrimeRange y, p ^ m.factorization p :=
      (largePrimeRange y).prod_coe_sort (fun p : ℕ => p ^ m.factorization p)
    _ = ∏ p ∈ m.factorization.support, p ^ m.factorization p := by
      symm
      apply Finset.prod_subset hs
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    _ = m := Nat.prod_factorization_pow_eq_self hm
set_option maxHeartbeats 4000000 in
theorem prime_support_of_rho_ne_zero {y : ℝ} (hy : 0 < y) {m : ℕ}
    (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) (hr : rho y m ≠ 0) :
    m.factorization.support ⊆ largePrimeRange y := by
  intro p hp
  have hpf : p ∈ m.primeFactors := hp
  have hprime := Nat.prime_of_mem_primeFactors hpf
  have hpm := Nat.dvd_of_mem_primeFactors hpf
  have hp3 : 3 < p := by
    have hp2 := hprime.two_le
    have hne2 : p ≠ 2 := by rintro rfl; exact h2 hpm
    have hne3 : p ≠ 3 := by rintro rfl; exact h3 hpm
    omega
  have hpy : (p : ℝ) < y := by
    by_contra h
    exact hr (rho_eq_zero_of_large_prime_dvd hy hprime hp3 (le_of_not_gt h) hpm)
  exact mem_largePrimeRange.mpr ⟨Nat.le_floor hpy.le, hprime, hp3⟩
set_option maxHeartbeats 4000000 in
theorem primeInteger_reconstructs_nonzero_weight {y : ℝ} (hy : 0 < y) {m : ℕ}
    (hm : m ≠ 0) (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) (hr : rho y m ≠ 0) :
    primeInteger y (primeExponents y m) = m :=
  primeInteger_of_support_subset hm (prime_support_of_rho_ne_zero hy h2 h3 hr)
set_option maxHeartbeats 4000000 in
def core23 (m : ℕ) : ℕ := ordCompl[3] (ordCompl[2] m)
set_option maxHeartbeats 4000000 in
theorem core23_pos {m : ℕ} (hm : m ≠ 0) : 0 < core23 m :=
  Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 hm).ne'
set_option maxHeartbeats 4000000 in
theorem core23_not_dvd_two {m : ℕ} (hm : m ≠ 0) : ¬2 ∣ core23 m := by
  intro h
  exact Nat.not_dvd_ordCompl Nat.prime_two hm (h.trans (Nat.ordCompl_dvd _ 3))
set_option maxHeartbeats 4000000 in
theorem core23_not_dvd_three {m : ℕ} (hm : m ≠ 0) : ¬3 ∣ core23 m :=
  Nat.not_dvd_ordCompl Nat.prime_three (Nat.ordCompl_pos 2 hm).ne'
set_option maxHeartbeats 4000000 in
theorem core23_decomposition (m : ℕ) :
    (2 ^ m.factorization 2 * 3 ^ (ordCompl[2] m).factorization 3) * core23 m = m := by
  unfold core23
  rw [mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
set_option maxHeartbeats 4000000 in
theorem rho_core23 (y : ℝ) {m : ℕ} (hm : m ≠ 0) : rho y (core23 m) = rho y m := by
  have h := rho_small_prime_part y (m.factorization 2) ((ordCompl[2] m).factorization 3)
    (core23_pos hm).ne'
  rw [core23_decomposition] at h
  exact h.symm
set_option maxHeartbeats 4000000 in
theorem core23_le (m : ℕ) : core23 m ≤ m :=
  (Nat.ordCompl_le _ 3).trans (Nat.ordCompl_le _ 2)
end OMA.E710
end

-- module OMA.E710.PrimeMeasure
section
open MeasureTheory Set
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem primeInteger_measurable (y : ℝ) : Measurable (primeInteger y) :=
  measurable_of_countable _
set_option maxHeartbeats 4000000 in
noncomputable def arithmeticPrimeMeasure (y : ℝ) : Measure ℕ :=
  (primeDistribution y).map (primeInteger y)
set_option maxHeartbeats 4000000 in
instance arithmeticPrimeMeasure_probability (y : ℝ) :
    IsProbabilityMeasure (arithmeticPrimeMeasure y) := by
  unfold arithmeticPrimeMeasure
  first
  | infer_instance
  | exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  | exact Measure.isProbabilityMeasure_map (by unfold primeInteger; fun_prop : Measurable (primeInteger y)).aemeasurable
set_option maxHeartbeats 4000000 in
theorem arithmeticPrimeMeasure_singleton {y : ℝ} (hy : 0 < y) {m : ℕ}
    (hm : m ≠ 0) (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) :
    (arithmeticPrimeMeasure y).real {m} = rho y m / primeMassNormalizer y := by
  classical
  rw [arithmeticPrimeMeasure, measureReal_def,
    Measure.map_apply (primeInteger_measurable y) (measurableSet_singleton m)]
  by_cases hex : ∃ z, primeInteger y z = m
  · obtain ⟨z, rfl⟩ := hex
    have hp : (primeInteger y) ⁻¹' {primeInteger y z} = {z} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff]
      exact (primeInteger_injective y).eq_iff
    rw [hp]
    exact primeDistribution_singleton hy z
  · have hr : rho y m = 0 := by
      by_contra hr
      exact hex ⟨primeExponents y m, primeInteger_reconstructs_nonzero_weight hy hm h2 h3 hr⟩
    have hp : (primeInteger y) ⁻¹' {m} = ∅ := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hz
      exact hex ⟨z, hz⟩
    rw [hp, measure_empty, ENNReal.toReal_zero, hr, zero_div]
set_option maxHeartbeats 4000000 in
theorem arithmeticPrimeMeasure_small_factor_zero (y : ℝ) {m : ℕ}
    (h : 2 ∣ m ∨ 3 ∣ m) : (arithmeticPrimeMeasure y) {m} = 0 := by
  rw [arithmeticPrimeMeasure,
    Measure.map_apply (primeInteger_measurable y) (measurableSet_singleton m)]
  have hp : (primeInteger y) ⁻¹' {m} = ∅ := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro hz
    rcases h with h2 | h3
    · exact primeInteger_not_dvd_two y z (hz ▸ h2)
    · exact primeInteger_not_dvd_three y z (hz ▸ h3)
  rw [hp, measure_empty]
end OMA.E710
end

-- module OMA.E710.WeightedLattice
section
open MeasureTheory Set
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem mem_smooth23Below_iff (x : ℝ) (m : ℕ) :
    m ∈ smooth23Below x ↔ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b ∧ (m : ℝ) ≤ x := by
  by_cases hx : 1 ≤ x
  · exact mem_smooth23Below hx m
  · simp only [smooth23Below, ite_eq_right hx, Finset.notMem_empty, false_iff, not_exists,
      not_and]
    intro a b hm hab
    have hpos : 1 ≤ 2 ^ a * 3 ^ b := by
      have hp : 0 < 2 ^ a * 3 ^ b := by positivity
      omega
    have hp : (1 : ℝ) ≤ m := by exact_mod_cast (hm ▸ hpos)
    exact hx (hp.trans hab)
set_option maxHeartbeats 4000000 in
theorem smooth23CountLog_nonneg (u : ℝ) : 0 ≤ smooth23CountLog u := by
  rw [smooth23CountLog_eq_card]
  positivity
set_option maxHeartbeats 4000000 in
theorem smooth23CountLog_monotone : Monotone smooth23CountLog := by
  intro u v huv
  rw [smooth23CountLog_eq_card, smooth23CountLog_eq_card]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro m hm
  rw [mem_smooth23Below_iff] at hm ⊢
  obtain ⟨a, b, h, hx⟩ := hm
  exact ⟨a, b, h, hx.trans (Real.exp_le_exp.mpr huv)⟩
set_option maxHeartbeats 4000000 in
theorem smooth23CountLog_le {u L : ℝ} (hL : 0 ≤ L) (hu : u ≤ L) :
    smooth23CountLog u ≤ (1 + L / Real.log 2) * (1 + L / Real.log 3) := by
  apply (smooth23CountLog_monotone hu).trans
  rw [smooth23CountLog, ite_eq_left hL]
  exact latticeCount_global_bound (Real.log_pos (by norm_num))
    (Real.log_pos (by norm_num)) hL
set_option maxHeartbeats 4000000 in
theorem primeLogValue_nonneg (y : ℝ) (z : PrimeIndex y → ℕ) : 0 ≤ primeLogValue y z := by
  unfold primeLogValue weightedExponent
  apply Finset.sum_nonneg
  intro p _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  exact_mod_cast (mem_largePrimeRange.mp p.property).2.1.one_le
set_option maxHeartbeats 4000000 in
theorem weightedLattice_integrable (y x : ℝ) :
    Integrable (fun z => smooth23CountLog (x - primeLogValue y z)) (primeDistribution y) := by
  let B := (1 + max 0 x / Real.log 2) * (1 + max 0 x / Real.log 3)
  have hm : AEStronglyMeasurable (fun z => smooth23CountLog (x - primeLogValue y z))
      (primeDistribution y) := (measurable_of_countable _).aestronglyMeasurable
  apply Integrable.mono' (integrable_const B) hm
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (smooth23CountLog_nonneg _)]
  apply smooth23CountLog_le (le_max_left _ _)
  have hz := primeLogValue_nonneg y z
  linarith [le_max_right (0 : ℝ) x]
set_option maxHeartbeats 4000000 in
noncomputable def weightedLatticeCount (y x : ℝ) : ℝ :=
  ∫ z, smooth23CountLog (x - primeLogValue y z) ∂primeDistribution y
end OMA.E710
end

-- module OMA.E710.IntegralError
section
open MeasureTheory Set
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem integral_error_with_exception {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ} {S : Set α}
    (hf : Integrable f μ) (hg : Integrable g μ) (hS : MeasurableSet S)
    (c d : ℝ) (hbound : ∀ x, |f x - g x| ≤ c + d * S.indicator (fun _ => (1 : ℝ)) x) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ c + d * μ.real S := by
  have hb : Integrable (fun x => c + d * S.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const c).add (((integrable_const (1 : ℝ)).indicator hS).const_mul d)
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ x, |f x - g x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)
    _ ≤ ∫ x, c + d * S.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      integral_mono (hf.sub hg).abs hb hbound
    _ = _ := by
      rw [integral_add (integrable_const c) (((integrable_const (1 : ℝ)).indicator hS).const_mul d),
        integral_const_mul, integral_indicator_const (1 : ℝ) hS]
      simp
end OMA.E710
end

-- module OMA.E710.WeightedLocalCount
section
open MeasureTheory Set Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
def primeCore (y L θ : ℝ) : Set (PrimeIndex y → ℕ) :=
  {z | primeLogValue y z ≤ θ * L}
set_option maxHeartbeats 4000000 in
noncomputable def truncatedGap (y L θ : ℝ) (z : PrimeIndex y → ℕ) : ℝ :=
  (primeCore y L θ).indicator (fun z => L - primeLogValue y z) z
set_option maxHeartbeats 4000000 in
theorem primeCore_measurable (y L θ : ℝ) : MeasurableSet (primeCore y L θ) :=
  measurableSet_le (measurable_of_countable _) measurable_const
set_option maxHeartbeats 4000000 in
theorem truncatedGap_bounds (y : ℝ) {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ≤ 1)
    (z : PrimeIndex y → ℕ) : 0 ≤ truncatedGap y L θ z ∧ truncatedGap y L θ z ≤ L := by
  by_cases hz : z ∈ primeCore y L θ
  · rw [truncatedGap, indicator_of_mem hz]
    have hU : primeLogValue y z ≤ θ * L := hz
    have hU0 := primeLogValue_nonneg y z
    constructor <;> nlinarith
  · rw [truncatedGap, indicator_of_notMem hz]
    exact ⟨le_rfl, hL⟩
set_option maxHeartbeats 4000000 in
theorem truncatedGap_integrable (y : ℝ) {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ≤ 1) :
    Integrable (truncatedGap y L θ) (primeDistribution y) := by
  apply Integrable.mono' (integrable_const L) (measurable_of_countable _).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (truncatedGap_bounds y hL hθ z).1]
  exact (truncatedGap_bounds y hL hθ z).2
set_option maxHeartbeats 4000000 in
theorem truncatedGap_integral_bounds (y : ℝ) {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ≤ 1) :
    (1 - θ) * L * (primeDistribution y).real (primeCore y L θ) ≤
        (∫ z, truncatedGap y L θ z ∂primeDistribution y) ∧
      (∫ z, truncatedGap y L θ z ∂primeDistribution y) ≤ L := by
  have hi := truncatedGap_integrable y hL hθ
  constructor
  · have hj : Integrable (fun z => ((1 - θ) * L) *
        (primeCore y L θ).indicator (fun _ => (1 : ℝ)) z) (primeDistribution y) :=
      ((integrable_const (1 : ℝ)).indicator (primeCore_measurable y L θ)).const_mul _
    have hb : ∀ z, ((1 - θ) * L) * (primeCore y L θ).indicator (fun _ => (1 : ℝ)) z ≤
        truncatedGap y L θ z := by
      intro z
      by_cases hz : z ∈ primeCore y L θ
      · rw [truncatedGap, indicator_of_mem hz, indicator_of_mem hz]
        have hU : primeLogValue y z ≤ θ * L := hz
        nlinarith
      · rw [truncatedGap, indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    have hh := integral_mono hj hi hb
    simpa only [integral_const_mul, integral_indicator_const (1 : ℝ) (primeCore_measurable y L θ),
      smul_eq_mul, mul_one] using hh
  · have hh := integral_mono hi (integrable_const L)
      (fun z => (truncatedGap_bounds y hL hθ z).2)
    simpa using hh
set_option maxHeartbeats 4000000 in
theorem weightedLattice_local_error (y : ℝ) {L θ v ε : ℝ}
    (hL : 0 ≤ L) (hθ : θ < 1) (hε : 0 ≤ ε)
    (hv : |v| ≤ ((1 - θ) / 2) * L)
    (hlocal : ∀ u ∈ Icc ((1 - θ) * L) L,
      |(latticeCount (Real.log 2) (Real.log 3) (u + v) : ℝ) -
          (latticeCount (Real.log 2) (Real.log 3) u : ℝ) -
        u * v / (Real.log 2 * Real.log 3) -
        (v ^ 2 + (Real.log 2 + Real.log 3) * v) / (2 * Real.log 2 * Real.log 3)| ≤ ε * L) :
    |weightedLatticeCount y (L + v) - weightedLatticeCount y L -
        (v / (Real.log 2 * Real.log 3)) * (∫ z, truncatedGap y L θ z ∂primeDistribution y)| ≤
      ε * L + |(v ^ 2 + (Real.log 2 + Real.log 3) * v) / (2 * Real.log 2 * Real.log 3)| +
      (2 * ((1 + (L + |v|) / Real.log 2) * (1 + (L + |v|) / Real.log 3))) *
        (primeDistribution y).real (primeCore y L θ)ᶜ := by
  let P := (v ^ 2 + (Real.log 2 + Real.log 3) * v) / (2 * Real.log 2 * Real.log 3)
  let B := (1 + (L + |v|) / Real.log 2) * (1 + (L + |v|) / Real.log 3)
  let f := fun z => smooth23CountLog ((L + v) - primeLogValue y z) -
    smooth23CountLog (L - primeLogValue y z)
  let g := fun z => (v / (Real.log 2 * Real.log 3)) * truncatedGap y L θ z
  have hf : Integrable f (primeDistribution y) :=
    (weightedLattice_integrable y (L + v)).sub (weightedLattice_integrable y L)
  have hg : Integrable g (primeDistribution y) := (truncatedGap_integrable y hL hθ.le).const_mul _
  have hc : 0 ≤ ε * L + |P| := add_nonneg (mul_nonneg hε hL) (abs_nonneg _)
  have hb1 (z : PrimeIndex y → ℕ) : smooth23CountLog ((L + v) - primeLogValue y z) ≤ B := by
    apply smooth23CountLog_le (by positivity)
    linarith [primeLogValue_nonneg y z, le_abs_self v]
  have hb0 (z : PrimeIndex y → ℕ) : smooth23CountLog (L - primeLogValue y z) ≤ B := by
    apply smooth23CountLog_le (by positivity)
    linarith [primeLogValue_nonneg y z, abs_nonneg v]
  have he := integral_error_with_exception hf hg (primeCore_measurable y L θ).compl
    (ε * L + |P|) (2 * B) (by
      intro z
      by_cases hz : z ∈ primeCore y L θ
      · have hU : primeLogValue y z ≤ θ * L := hz
        have hU0 := primeLogValue_nonneg y z
        have hu : L - primeLogValue y z ∈ Icc ((1 - θ) * L) L := by
          constructor <;> nlinarith
        have hu0 : 0 ≤ L - primeLogValue y z := by nlinarith
        have huv0 : 0 ≤ (L - primeLogValue y z) + v := by
          have hv' := (abs_le.mp hv).1
          nlinarith
        have hrel : (L + v) - primeLogValue y z = (L - primeLogValue y z) + v := by ring
        have hh := hlocal (L - primeLogValue y z) hu
        have heq : f z - g z =
            ((latticeCount (Real.log 2) (Real.log 3) ((L - primeLogValue y z) + v) : ℝ) -
              (latticeCount (Real.log 2) (Real.log 3) (L - primeLogValue y z) : ℝ) -
              (L - primeLogValue y z) * v / (Real.log 2 * Real.log 3) - P) + P := by
          dsimp [f, g, truncatedGap]
          rw [indicator_of_mem hz, hrel, smooth23CountLog, smooth23CountLog,
            ite_eq_left huv0, ite_eq_left hu0]
          ring
        rw [indicator_of_notMem (show z ∉ (primeCore y L θ)ᶜ from fun h => h hz), mul_zero, add_zero, heq]
        exact (abs_add_le _ _).trans (add_le_add hh (le_refl _))
      · rw [indicator_of_mem (show z ∈ (primeCore y L θ)ᶜ from hz), mul_one]
        have hg0 : g z = 0 := by simp [g, truncatedGap, indicator_of_notMem hz]
        rw [hg0, sub_zero]
        have hh : |f z| ≤ 2 * B := by
          dsimp [f]
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg (smooth23CountLog_nonneg _), abs_of_nonneg (smooth23CountLog_nonneg _)]
            linarith [hb1 z, hb0 z])
        exact hh.trans (by linarith))
  simpa only [f, g, weightedLatticeCount, integral_sub (weightedLattice_integrable y (L + v))
      (weightedLattice_integrable y L), integral_const_mul, P, B] using he
end OMA.E710
end

-- module OMA.E710.ArithmeticConvolution
section
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def weightedSum (y X : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, rho y m
set_option maxHeartbeats 4000000 in
noncomputable def roughCores (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun r => ¬2 ∣ r ∧ ¬3 ∣ r)
set_option maxHeartbeats 4000000 in
noncomputable def coreFiber (X : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun m => core23 m = r)
set_option maxHeartbeats 4000000 in
theorem core23_mul_smooth (a b r : ℕ) (h2 : ¬2 ∣ r) (h3 : ¬3 ∣ r) :
    core23 ((2 ^ a * 3 ^ b) * r) = r := by
  have hnot : ¬2 ∣ 3 ^ b * r := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hp | hp
    · have hh := Nat.prime_two.dvd_of_dvd_pow hp
      norm_num at hh
    · exact h2 hp
  unfold core23
  rw [mul_assoc, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hnot,
    Nat.ordCompl_pow_mul_of_not_dvd b Nat.prime_three h3]
set_option maxHeartbeats 4000000 in
theorem coreFiber_eq_image {X : ℝ} (hX : 0 ≤ X) {r : ℕ}
    (hr : 0 < r) (h2 : ¬2 ∣ r) (h3 : ¬3 ∣ r) :
    coreFiber X r = (smooth23Below (X / r)).image (fun k => k * r) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  ext m
  constructor
  · intro hm
    obtain ⟨hm, hcore⟩ := Finset.mem_filter.mp hm
    have hmX : (m : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hX)
    let a := m.factorization 2
    let b := (ordCompl[2] m).factorization 3
    have he : (2 ^ a * 3 ^ b) * r = m := by
      simpa only [a, b, hcore] using core23_decomposition m
    apply Finset.mem_image.mpr
    refine ⟨2 ^ a * 3 ^ b, ?_, he⟩
    rw [mem_smooth23Below_iff]
    refine ⟨a, b, rfl, (le_div_iff₀ hrR).mpr ?_⟩
    rw [← Nat.cast_mul, he]
    exact hmX
  · intro hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨a, b, rfl, hk⟩ := (mem_smooth23Below_iff _ _).mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, core23_mul_smooth a b r h2 h3⟩
    · have hp : 0 < (2 ^ a * 3 ^ b) * r := by positivity
      omega
    · apply Nat.le_floor
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hrR).mp hk
set_option maxHeartbeats 4000000 in
theorem card_coreFiber {X : ℝ} (hX : 0 ≤ X) {r : ℕ}
    (hr : 0 < r) (h2 : ¬2 ∣ r) (h3 : ¬3 ∣ r) :
    (coreFiber X r).card = (smooth23Below (X / r)).card := by
  rw [coreFiber_eq_image hX hr h2 h3]
  apply Finset.card_image_of_injective
  intro a b h
  exact mul_right_cancel₀ hr.ne' h
set_option maxHeartbeats 4000000 in
theorem sum_coreFiber (y X : ℝ) (r : ℕ) :
    (∑ m ∈ coreFiber X r, rho y m) = rho y r * (coreFiber X r).card := by
  have hc : ∀ m ∈ coreFiber X r, rho y m = rho y r := by
    intro m hm
    obtain ⟨hm, hcore⟩ := Finset.mem_filter.mp hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [← rho_core23 y hm0, hcore]
  rw [Finset.sum_congr rfl hc]
  simp [mul_comm]
set_option maxHeartbeats 4000000 in
theorem weightedSum_convolution {X : ℝ} (hX : 0 ≤ X) (y : ℝ) :
    weightedSum y X = ∑ r ∈ roughCores X, rho y r * ((smooth23Below (X / r)).card : ℝ) := by
  classical
  have hmap : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊, core23 m ∈ roughCores X := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by have := core23_pos hm0; omega,
      (core23_le m).trans (Finset.mem_Icc.mp hm).2⟩,
      core23_not_dvd_two hm0, core23_not_dvd_three hm0⟩
  calc
    _ = ∑ r ∈ roughCores X, ∑ m ∈ coreFiber X r, rho y m :=
      (Finset.sum_fiberwise_of_maps_to hmap (rho y)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr, h2, h3⟩ := Finset.mem_filter.mp hr
      have hr0 : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [sum_coreFiber, card_coreFiber hX hr0 h2 h3]
end OMA.E710
end

-- module OMA.E710.ConvolutionIdentity
section
open MeasureTheory Set
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def arithLatticeCount (X : ℝ) (r : ℕ) : ℝ :=
  (smooth23Below (X / (r : ℝ))).card
set_option maxHeartbeats 4000000 in
theorem arithLatticeCount_log {X : ℝ} (hX : 0 < X) {r : ℕ} (hr : 0 < r) :
    arithLatticeCount X r = smooth23CountLog (Real.log X - Real.log (r : ℝ)) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [smooth23CountLog_eq_card, Real.exp_sub, Real.exp_log hX, Real.exp_log hrR]
  rfl
set_option maxHeartbeats 4000000 in
theorem arithLatticeCount_comp {X : ℝ} (hX : 0 < X) (y : ℝ) (z : PrimeIndex y → ℕ) :
    arithLatticeCount X (primeInteger y z) = smooth23CountLog (Real.log X - primeLogValue y z) := by
  rw [arithLatticeCount_log hX (primeInteger_pos y z), log_primeInteger]
set_option maxHeartbeats 4000000 in
theorem arithLatticeCount_off_interval (X : ℝ) {r : ℕ} (hr : r ∉ Finset.Icc 1 ⌊X⌋₊) :
    arithLatticeCount X r = 0 := by
  by_cases hr0 : r = 0
  · subst r
    simp [arithLatticeCount, smooth23Below]
  · have hrR : (0 : ℝ) < r := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
    have hn : ¬1 ≤ X / (r : ℝ) := by
      intro h
      have hle : (r : ℝ) ≤ X := by simpa using (le_div_iff₀ hrR).mp h
      exact hr (Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hle⟩)
    simp [arithLatticeCount, smooth23Below, hn]
set_option maxHeartbeats 4000000 in
theorem arithLatticeCount_integral_finite (y X : ℝ) :
    (∫ r, arithLatticeCount X r ∂arithmeticPrimeMeasure y) =
      ∑ r ∈ Finset.Icc 1 ⌊X⌋₊,
        (arithmeticPrimeMeasure y).real {r} * arithLatticeCount X r := by
  classical
  let S := Finset.Icc 1 ⌊X⌋₊
  have he : arithLatticeCount X = (S : Set ℕ).indicator (arithLatticeCount X) := by
    funext r
    by_cases hr : r ∈ S
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      exact arithLatticeCount_off_interval X hr
  calc
    _ = ∫ r, (S : Set ℕ).indicator (arithLatticeCount X) r ∂arithmeticPrimeMeasure y := by rw [← he]
    _ = ∫ r in (S : Set ℕ), arithLatticeCount X r ∂arithmeticPrimeMeasure y :=
      integral_indicator S.measurableSet
    _ = _ := by
      rw [setIntegral_finset S IntegrableOn.finset]
      simp only [smul_eq_mul, S]
set_option maxHeartbeats 4000000 in
theorem arithLatticeCount_integral_weights {y X : ℝ} (hy : 0 < y) (hX : 0 ≤ X) :
    (∫ r, arithLatticeCount X r ∂arithmeticPrimeMeasure y) = weightedSum y X / primeMassNormalizer y := by
  classical
  rw [arithLatticeCount_integral_finite]
  have hsub : roughCores X ⊆ Finset.Icc 1 ⌊X⌋₊ := Finset.filter_subset _ _
  calc
    _ = ∑ r ∈ roughCores X, (arithmeticPrimeMeasure y).real {r} * arithLatticeCount X r := by
      symm
      apply Finset.sum_subset hsub
      intro r hr hnot
      have hsmall : 2 ∣ r ∨ 3 ∣ r := by
        by_cases h2 : 2 ∣ r
        · exact Or.inl h2
        by_cases h3 : 3 ∣ r
        · exact Or.inr h3
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hr, h2, h3⟩))
      have hz := arithmeticPrimeMeasure_small_factor_zero y hsmall
      simp only [measureReal_def, hz, ENNReal.toReal_zero, zero_mul]
    _ = ∑ r ∈ roughCores X, (rho y r / primeMassNormalizer y) * arithLatticeCount X r := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr, h2, h3⟩ := Finset.mem_filter.mp hr
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [arithmeticPrimeMeasure_singleton hy hr0 h2 h3]
    _ = (∑ r ∈ roughCores X, rho y r * arithLatticeCount X r) / primeMassNormalizer y := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by rw [weightedSum_convolution hX]; rfl
set_option maxHeartbeats 4000000 in
theorem arithLatticeCount_integral_map {X : ℝ} (hX : 0 < X) (y : ℝ) :
    (∫ r, arithLatticeCount X r ∂arithmeticPrimeMeasure y) = weightedLatticeCount y (Real.log X) := by
  rw [arithmeticPrimeMeasure, integral_map_of_stronglyMeasurable (primeInteger_measurable y)
    (measurable_of_countable (arithLatticeCount X)).stronglyMeasurable]
  simp_rw [arithLatticeCount_comp hX]
  rfl
set_option maxHeartbeats 4000000 in
theorem weightedSum_eq_convolution {y X : ℝ} (hy : 0 < y) (hX : 0 < X) :
    weightedSum y X = primeMassNormalizer y * weightedLatticeCount y (Real.log X) := by
  have hh := (arithLatticeCount_integral_weights hy hX.le).symm.trans (arithLatticeCount_integral_map hX y)
  have hZ := (primeMassNormalizer_pos hy).ne'
  exact (div_eq_iff hZ).mp hh |>.trans (mul_comm _ _)
end OMA.E710
end

-- module OMA.E710.WindowAsymptotics
