import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part024

open MeasureTheory

namespace Port322
section Source184
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
universe uK
variable {P : Type*} {K : Type uK} [Field K] [ProofSystem P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.height_scale [Laws P] {g : P → V → ℝ} (hg : Good g)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) :
    height (fun v x => exp (E v) * g v x) x = height g x + mean E := by
  have h v : log (exp (E v) * g v x) = log (g v x) + E v := by
    rw [log_mul (exp_pos _).ne' (hg.pos v hx).ne', log_exp, add_comm]
  unfold height
  simp_rw [h]
  exact mean_add (hg.light_log x) hE
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.height_le_add [Laws P] {g : P → V → ℝ} {h : P → W → ℝ}
    (hg : Good g) (hh : Good h)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) {y : W}
    (hle : ∀ v, g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))
open Filter
variable [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem light_iff_eventually {f : Place K → ℝ} :
    letI := @placeSystem.{uK}
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 :=
  Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : letI := @placeSystem.{uK}; Light f) :
    Function.HasFiniteSupport f :=
  hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Light.hasSum {f : Place K → ℝ} (hf : letI := @placeSystem.{uK}; Light f) :
    letI := @placeSystem.{uK}
    HasSum (fun v => v.weight * f v) (mean f) :=
  letI := @placeSystem.{uK}
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem placeLaws : letI := @placeSystem.{uK}; Laws (Place K) := by
  let _ps := @placeSystem.{uK}
  exact {
    light_arch c := Place.finite_isInf.subset fun v hv =>
      of_not_not fun h => hv (arch_eq_zero h c)
    light_log x := Place.hasFiniteSupport_log x
    light_of_le {f g} hg h := light_iff_eventually.mpr
      ((light_iff_eventually.mp hg).mono fun v hv =>
        abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
    light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
    light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
    mean_arch c := by
      rw [mean_place]
      refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
      rw [finsum_mul]
      apply finsum_congr
      intro v
      by_cases h : v.base = none
      · rw [ite_eq_left h, arch_eq h]
      · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
    product_formula := Place.product_formula
    mean_mono hf hg h := hasSum_le
      (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
    mean_add hf hg := by
      simp only [mean_place, mul_add]
      exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
    mean_mul c {_} _ := by
      rw [mean_place, mean_place, mul_finsum]
      exact finsum_congr fun _ => mul_left_comm ..
  }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Light.eventually {f : Place K → ℝ} (hf : letI := @placeSystem.{uK}; Light f) :
    ∀ᶠ v in cofinite, f v = 0 :=
  hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    letI := @placeSystem.{uK}
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  let _ps := @placeSystem.{uK}
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => ite_eq_left hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : letI := @placeSystem.{uK}; ∀ v, IsGauge v (g v)) (hh : letI := @placeSystem.{uK}; Good h) (he : g =ᶠ[cofinite] h) :
    letI := @placeSystem.{uK}
    Good g := by
  let _ps := @placeSystem.{uK}
  exact {
    seminorm v := (hg v).toIsSeminorm
    upper x := by
      apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
        (fun _ => ⟨_, le_exp_log _⟩)
      obtain ⟨E, hE, hbound⟩ := hh.upper x
      filter_upwards [he, hE.eventually] with v he' hE'
      rw [he', ← hE']
      exact hbound _
    lower f := by
      apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
        (fun v => (hg v).bound_exp _)
      obtain ⟨E, hE, hbound⟩ := hh.lower f
      filter_upwards [he, hE.eventually] with v he' hE'
      rw [he', ← hE']
      exact hbound _
  }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : letI := @placeSystem.{uK}; Good g) (hh : letI := @placeSystem.{uK}; Good h) :
    g =ᶠ[cofinite] h := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)
variable {ι : Type*} {v : Place K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSeminorm_completion (v : Place K) :
    letI := @placeSystem.{uK}
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    IsSeminorm v (fun x : v.Completion => ‖x‖) := by
  let _ps := @placeSystem.{uK}
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  exact {
    nonneg := norm_nonneg
    , add_le := norm_add_le
    smul a x := by rw [Algebra.smul_def, norm_mul, Place.norm_algebraMap, abv_place]
    nonarch hv := by
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.isNonarchimedean_norm
  }
variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem denseRange_evalMatrix (b : Basis ι K V) (f : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ι → V →ₗ[K] v.Completion)
    (hd : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; (evalMatrix f b).det ≠ 0) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    DenseRange (evalMatrix (κ := ι) f) := by
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  have h₁ : Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_, Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂ : DenseRange (fun M : Matrix ι ι K => M.map (algebraMap K v.Completion)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h := h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M, rfl⟩
  obtain ⟨x, rfl⟩ := b.toMatrixEquiv.surjective M
  exact ⟨x, (evalMatrix_mul b f x).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_basis_evalMatrix (b : Basis ι K V) (f : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ι → V →ₗ[K] v.Completion)
    (hd : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; (evalMatrix f b).det ≠ 0) (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ a : Basis ι K V, exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j, ‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε) := by
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  let U : Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j, ‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm : (1 : Matrix ι ι v.Completion) ∈ U := by
    refine ⟨by simpa, fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, norm_one, ← exp_add, neg_add_cancel_left, one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij, norm_zero]
      positivity
  obtain ⟨x, hxdet, hx⟩ := (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1, hm⟩
  have hb : b.det x ≠ 0 := by
    intro h
    rw [← det_evalMatrix_mul b, h, map_zero, mul_zero, norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a, rfl⟩ := exists_basis_det b hb
  exact ⟨a, hxdet, fun i j => (hx i j).le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_logDet_weighted
    (b : Basis ι K V) (f : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ι → V →ₗ[K] v.Completion)
    (hd : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    letI := @placeSystem.{uK}
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    log ‖(evalMatrix f b).det‖ + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  letI := @placeSystem.{uK}
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  tests_le_logDet (α := NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsGauge.logDet_le_weighted (hg : letI := @placeSystem.{uK}; IsGauge v g)
    (b : Basis ι K V) (f : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ι → V →ₗ[K] v.Completion)
    (hd : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ t) :
    letI := @placeSystem.{uK}
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i, w i) := by
  let _ps := @placeSystem.{uK}
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / (1 + Fintype.card ι)
  have hδ : 0 < δ := by unfold δ; positivity
  have eδ : δ * (1 + Fintype.card ι) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a, ha, hf⟩ := exists_basis_evalMatrix b f hd w hδ
  have hdet := (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a, norm_mul, Place.norm_algebraMap, ← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu := hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isGauge_of_weighted (hg : letI := @placeSystem.{uK}; IsSeminorm v g)
    (b : Basis ι K V) (f : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ι → V →ₗ[K] v.Completion)
    (hd : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    letI := @placeSystem.{uK}
    IsGauge v g := by
  let _ps := @placeSystem.{uK}
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  let M := evalMatrix f b
  obtain ⟨c, hc⟩ := exists_exp_upper (fun ij : ι × ι => ‖M⁻¹ ij.1 ij.2‖ * exp (-w ij.2))
  refine isGauge_of_basis hg b (arch v (log (Fintype.card ι)) + c) (fun x i => ?_)
  have e : algebraMap K v.Completion (b.repr x i) = ∑ j, M⁻¹ i j * f j x := by
    have hmat := Matrix.nonsing_inv_mul_cancel_left M
      ((b.toMatrix (fun _ : Unit => x)).map (algebraMap K v.Completion))
      (isUnit_iff_ne_zero.mpr hd)
    unfold M at hmat
    rw [evalMatrix_mul] at hmat
    exact congrArg (fun N => N i ()) hmat.symm
  rw [abv_place, ← Place.norm_algebraMap, e, exp_add, mul_assoc]
  refine (isSeminorm_completion v).sum_bound' (mul_nonneg (exp_pos _).le (hg.nonneg _))
    (fun j => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h x j) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc (i,j)) (hg.nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsGauge.logDet_weighted (hg : letI := @placeSystem.{uK}; IsGauge v g)
    (b : Basis ι K V) (f : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ι → V →ₗ[K] v.Completion)
    (hd : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; (evalMatrix f b).det ≠ 0) (w : ι → ℝ) (c : ℝ)
    (hl : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x)
    (hu : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ exp c * t) :
    letI := @placeSystem.{uK}
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i, w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c) := by
  let _ps := @placeSystem.{uK}
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h := (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h
universe u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    letI := @placeSystem.{uK}
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let _ps := @placeSystem.{uK}
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩
omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    letI := @placeSystem.{uK}
    ∃ a : K, v.abv a = sup v x := by
  let _ps := @placeSystem.{uK}
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{uK}; Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{uK}; Good g) :
    ∃ E, Rounds g E := by
  let _ps := @placeSystem.{uK}
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end Source184
section Source193
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
open Filter NumberField
universe uK
variable {K : Type uK} [Field K] [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finrank_mul_mean {R : Place K → ℝ} (hR : letI := @placeSystem.{uK}; Light R) :
    letI := @placeSystem.{uK}
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  let _ps := @placeSystem.{uK}
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))
open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_small_scalar {R : Place K → ℝ} (hR : letI := @placeSystem.{uK}; Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : letI := @placeSystem.{uK}; |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  let _ps := @placeSystem.{uK}
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (Place.not_isInf_fin v))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w
variable (K) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) :
    ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_fin {R : Place K → ℝ} (hR : letI := @placeSystem.{uK}; Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  let _ps := @placeSystem.{uK}
  let _cnf := @Place.completionNormedField.{uK}
  let _ca := @Place.completionAlgebra.{uK}
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_many {R : Place K → ℝ} (hR : letI := @placeSystem.{uK}; Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : letI := @placeSystem.{uK}; t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := Place.not_isInf_fin w
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_ne {R : Place K → ℝ} (hR : letI := @placeSystem.{uK}; Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : letI := @placeSystem.{uK}; fieldLoss K - 50 ≤ mean R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    (y : K) :
    ∃ a : K, a ≠ y ∧ ∀ v, v.abv (a - c v) ≤ exp (R v) := by
  let _ps := @placeSystem.{uK}
  obtain ⟨s, hcard, hs⟩ := cover_many hR hf c hc le_rfl (by rwa [zero_add])
  rw [mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hcard
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z, hxz.symm, hs z hz⟩
  · exact ⟨x, h, hs x hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ScalarCover.assemblyStep : ScalarCover where
  cover hR hf hm c hc := cover_ne hR hf (by linarith) c
    ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv])) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_box {R : Place K → ℝ} (hR : letI := @placeSystem.{uK}; Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))
variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ball_mono :
    Monotone (ball g) :=
  letI := @placeSystem.{uK}
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Rounds.mean_nonneg (h : Rounds g E) :
    letI := @placeSystem.{uK}
    0 ≤ mean E :=
  letI := @placeSystem.{uK}
  letI := @placeLaws.{uK}
  hasMean_zero.le h.light.hasMean h.nonneg
variable [AddCommGroup V] [Module K V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.zero_mem_ball (hg : letI := @placeSystem.{uK}; Good g) (t) :
    (0 : V) ∈ ball g t :=
  letI := @placeSystem.{uK}
  fun v => (hg.map_zero v).trans_le (exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.height_le_of_mem (hg : letI := @placeSystem.{uK}; Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) :
    letI := @placeSystem.{uK}
    height g x ≤ t :=
  letI := @placeSystem.{uK}
  letI := @placeLaws.{uK}
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.finite [FiniteDimensional K V] (hg : letI := @placeSystem.{uK}; Good g) (t : ℝ) :
    (ball g t).Finite := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.card_pos [FiniteDimensional K V] (hg : letI := @placeSystem.{uK}; Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  letI := @placeSystem.{uK}
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def baseLoss (E : Place K → ℝ) :
    ℝ :=
  letI := @placeSystem.{uK}
  fieldLoss K + mean E - 40
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.cover_smul (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : letI := @placeSystem.{uK}; height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    letI := @placeSystem.{uK}
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.represent (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) (x : V) :
    letI := @placeSystem.{uK}
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  let _ps := @placeSystem.{uK}
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.discrete [FiniteDimensional K V] (hg : letI := @placeSystem.{uK}; Good g) :
    letI := @placeSystem.{uK}
    DiscreteCost K Set.univ (height g) := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  exact {
    span := Submodule.span_univ
    finite t := by
      obtain ⟨E, hE⟩ := hg.exists_rounds
      refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
      rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
      obtain ⟨a, ha, ha'⟩ := hg.represent hE x
      exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩
  }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : letI := @placeSystem.{uK}; IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  let _ps := @placeSystem.{uK}
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Rounds.quotient_line (hE : Rounds g E) (hg : letI := @placeSystem.{uK}; Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E := by
  let _ps := @placeSystem.{uK}
  exact {
    light := hE.light
    nonneg := hE.nonneg
    up v hv y := by
      obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      rw [← e]; exact hE.up v hv z
  }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.fiber_many (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : letI := @placeSystem.{uK}; height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    letI := @placeSystem.{uK}
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact ite_eq_left ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def logCount (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  log (ball g t).ncard / finrank ℚ K
variable [FiniteDimensional K V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.logCount_nonneg (hg : letI := @placeSystem.{uK}; Good g) (t : ℝ) :
    0 ≤ logCount g t :=
  letI := @placeSystem.{uK}
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.logCount_le_iff (hg : letI := @placeSystem.{uK}; Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  let _ps := @placeSystem.{uK}
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.le_logCount_iff (hg : letI := @placeSystem.{uK}; Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  let _ps := @placeSystem.{uK}
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.fiber_count (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : letI := @placeSystem.{uK}; height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    letI := @placeSystem.{uK}
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  let _ps := @placeSystem.{uK}
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.eventually_le_logCount (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    letI := @placeSystem.{uK}
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.finrank_ball (hg : letI := @placeSystem.{uK}; Good g) (t) :
    letI := @placeSystem.{uK}
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  let _ps := @placeSystem.{uK}
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)
omit [FiniteDimensional K V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.half (hg : letI := @placeSystem.{uK}; Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  let _ps := @placeSystem.{uK}
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => exact (Place.not_isInf_fin w hv).elim
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        , add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def profile (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.bound (hg : letI := @placeSystem.{uK}; Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  let _ps := @placeSystem.{uK}
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]
omit [FiniteDimensional K V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.logCount_le (hg : letI := @placeSystem.{uK}; Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  let _ps := @placeSystem.{uK}
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.le_logCount (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) (t : ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E) := by
  let _ps := @placeSystem.{uK}
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  have h (i : Fin (finrank K V)) : ∃ u : Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u, a • b i ∈ ball g (t + baseLoss E - 1) := by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0}, by simp, by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u, hu, hu'⟩ := hg.cover_smul hE (b.ne_zero i)
      (t := t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm, add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u, hu.le, fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff, profile, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add, exp_le_exp, ← arch_add, Fintype.card_fin]
  apply arch_mono
  have hlog : log (finrank K V) ≤ log (finrank K V + 1) := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.abs_logCount (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) (t : ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E := by
  let _ps := @placeSystem.{uK}
  have hL : 2 ≤ loss (finrank K V) E := by
    unfold loss
    linarith [fieldLoss_ge K, hE.mean_nonneg, log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t := t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.cost_le_sum_min (hg : letI := @placeSystem.{uK}; Good g) :
    letI := @placeSystem.{uK}
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  let _ps := @placeSystem.{uK}
  let _pl := @placeLaws.{uK}
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Good.sum_minHeight (hg : letI := @placeSystem.{uK}; Good g) (hE : Rounds g E) :
    letI := @placeSystem.{uK}
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  let _ps := @placeSystem.{uK}
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MinkowskiLaws.assemblyStep : MinkowskiLaws where
  finite := Good.finite
  height_le hg := hg.height_le_of_mem
  represent hg := hg.represent
  discrete := Good.discrete
  sum_minHeight hg := hg.sum_minHeight
  log_count hg := hg.abs_logCount
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end Source193
end Port322
namespace Port322
section Source040
section
noncomputable section
namespace OAI.NumberTheory.ABC.Assembly
open Decoder Transport Cost Filter Real
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker
namespace Network
variable {σ : Scale} {seed : Seed σ} {r : Plan seed} {q : ℕ}
    {P : PacketSys (G seed.s ℤ)} (net : Network r q P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def R (i : Fin σ.N) (j : Fin σ.n) :
  letI := @Network.fin
  Matrix net.D net.D ℤ :=
  letI := @Network.fin
  net.leg i j * net.via
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem det_ne (i j) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Network.dec
  letI := @Network.fin
  (net.R i j).det ≠ 0 :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Network.dec
  letI := @Network.fin
  by
    rw [R, Matrix.det_mul]
    exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small {T : ℕ} (f : Fits σ T q) (i j y x) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Network.fin
  |(net.R i j y x : ℝ)| ≤ exp (σ.zeta * (T * seed.H i) / (4 * σ.n)) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Network.fin
  (((net.leg_good i j).row.mul net.via_good.row).mono (r.height f i)).entry_le y x
end Network
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_of_composition {σ : Scale} {M D I : Type}
    [Monoid M] [Fintype D] [Finite I]
    {P : PacketSys M}
    {x y : D → M} {z : I → Fin σ.n → D → M}
    {via : Matrix D D ℤ} {leg : I → Fin σ.n → Matrix D D ℤ}
    {h : ℝ} {h' : I → Fin σ.n → ℝ}
    (via_good : Good P x y via h (exp (-σ.lam * σ.B)))
    (leg_good : ∀ i j, Good P y (z i j) (leg i j) (h' i j) (exp (-σ.kappa * σ.B))) :
  letI := @Packet.finV
  letI := @Packet.finB
  letI := @Packet.decV
  letI := @Packet.decB
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        HasSplit σ.lam σ.kappa σ.B
          (fun i j => discrepancy
            ((P p).F ∘ x)
            ((P p).F ∘ z i j)
            (red p (leg i j * via))) :=
  letI := @Packet.finV
  letI := @Packet.finB
  letI := @Packet.decV
  letI := @Packet.decB
  by
    filter_upwards [via_good.eventually_leaks, eventually_all.mpr fun i =>
      eventually_all.mpr fun j => (leg_good i j).eventually_leaks] with p hv hl
    intro inst j
    let mid := (P p).F ∘ y
    let δ := discrepancy ((P p).F ∘ x) mid (red p via)
    let δ' (i : I) := discrepancy mid
      ((P p).F ∘ z i j)
      (red p (leg i j))
    let L (i : I) := red p (leg i j) ⊗ₖ (1 : Matrix (P p).V (P p).V (ZMod p))
    refine ⟨(fun i => L i * δ),
      (fun i => δ' i * (red p via ⊗ₖ (1 : Matrix (P p).B (P p).B (ZMod p)))),
      ?_, ?_, ?_⟩
    · intro i
      simp only [red_mul]
      exact discrepancy_mul _ mid _ _ _
    · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
      change LowRank _ (vcat L * δ)
      exact LowRank.mul_left (@hv inst) _
    · intro i
      rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
      exact LowRank.mul_right (hl i j) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Network.split {σ : Scale} {seed : Seed σ} {r : Plan seed} {q : ℕ}
    {P : PacketSys (G seed.s ℤ)} (net : Network r q P) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Network.fin
  letI := @Packet.finB
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        HasSplit σ.lam σ.kappa σ.B
          (fun i j => discrepancy
            ((P p).F ∘ (fun x => (net.minus x).val))
            ((P p).F ∘ (fun x => (net.plus x).val * central seed.s (r.y i j)))
            (red p (net.R i j))) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Network.fin
  letI := @Packet.finB
  split_of_composition net.via_good net.leg_good
end OAI.NumberTheory.ABC.Assembly
end
end
end Source040
section Source041
section
namespace OAI.NumberTheory.ABC.Assembly
open Decoder Real Filter
variable {σ : Scale} {s T q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem radius (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (s : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (s : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem masked_decode (polar : Polar.PolarStatement) [NeZero s]
    (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q)
    {X : Type} [Fintype X] {A : Fin σ.n → X → ℤ}
    (mom : Polar.Moments A)
    (P : PacketSys (G s ℤ))
    (robust : ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
    {M : Type} (mask : M → G s ℤ) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Witt.W.ringData.{0}
  letI := @Packet.finV
  letI := @Scale.n_ne
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
        {L Alt Row Col : Type} [Fintype Row] [DecidableEq Col]
        (z : L → X → ℤ)
        {probe : L → Alt → Matrix Row Col (ZMod p)} {first : Alt},
        (∀ target, HasCert (fun i x => (z i x : Witt.W p s (ZMod p))) probe first target
            (σ.Cstar * T * (p : ℝ) ^ (s - 1)) (σ.rho * T * (p : ℝ) ^ (s - 1))) →
        HasDecode σ.beta probe first (P p).π
          (fun i j m => (P p).F (mask m * central s (∑ x, A j x * z i x))) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Witt.W.ringData.{0}
  letI := @Packet.finV
  letI := @Scale.n_ne
  by
    filter_upwards [polar mom (NeZero.pos s) f.two_le_q] with p hp
    intro inst _ _ _ _ _ _ _ _ _ cert target m
    obtain ⟨pol⟩ := @hp inst
    rw [Fintype.card_fin] at pol
    exact robust p pol cert (by positivity) (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
      σ.beta_pos.le
      (mul_le_mul_of_nonneg_right (radius hs f) (by positivity))
      target (mask ∘ m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_aspect [NeZero s] (hs : (s : ℝ) ≤ σ.S)
    {p : ℕ} [Fact p.Prime] {P : Packet (G s ℤ) p}
    (strong : P.Strong σ.a q) :
  letI := @Packet.finV
  letI := @Packet.finB
  letI := @Packet.inhV
  letI := @Packet.inhB
  log (Fintype.card P.V) ≤ σ.S^5 + log (Fintype.card P.B) :=
  letI := @Packet.finV
  letI := @Packet.finB
  letI := @Packet.inhV
  letI := @Packet.inhB
  by
    have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hS := σ.S_pos
    have ha := σ.a_pos
    have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
    have bound : log (8 * (s : ℝ)^2 / σ.a) ≤ σ.S^2 := by
      calc
        _ ≤ log (σ.S^10) := by
          apply log_le_log (by positivity)
          rw [div_eq_mul_one_div, σ.inv_a]
          calc
            _ ≤ 8 * σ.S^2 * σ.S^7 := by gcongr
            _ = 8 * σ.S^9 := by ring
            _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
        _ = 10 * log σ.S := by rw [log_pow]; norm_num
        _ ≤ 10 * σ.S^1 := by rw [pow_one]; linarith [log_le_sub_one_of_pos hS]
        _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
    apply le_trans (log_le_log hV strong.dim)
    rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
    gcongr
    calc
      _ ≤ (s : ℝ)^3 * σ.S^2 := by
        exact mul_le_mul_of_nonneg_left bound (by positivity)
      _ ≤ σ.S^3 * σ.S^2 := by gcongr
      _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_size {P : PacketSys (G s ℤ)} (strong : P.Strong σ.a q) :
  letI := @Packet.finV
  ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e :=
  letI := @Packet.finV
  by
    use (s + 1) * s^3
    filter_upwards [eventually_ge_atTop (4 * s^2 * q + 1)] with p hp
    intro inst
    apply (strong p).pop.trans
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_succ' p s]
    calc
      _ ≤ (4 * s^2 * q + 1) * p^s := by
        rw [add_mul, one_mul]
        gcongr
        exact one_le_pow₀ (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ hp
end OAI.NumberTheory.ABC.Assembly
end
end Source041
section Source042
noncomputable section
namespace OAI.NumberTheory.ABC.Assembly
open Filter Real NumberField Decoder Transport
variable {σ : Scale} {K : Type} [Field K] [NumberField K]
section Height
open Asymptotics
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1:ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tall (h₀ : ℝ) (u v : ℕ) :
  letI := @LooseProbeData.rowFin
  letI := @LooseProbeData.colFin
  letI := @LooseProbeData.rowNe
  letI := @LooseProbeData.colNe
  letI := @Cost.Data.finD
  letI := @Cost.Data.inhD
  ∀ᶠ T : ℕ in atTop, ∀ d : Cost.Data K σ,
        Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
        Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
        d.Tall h₀ :=
  letI := @LooseProbeData.rowFin
  letI := @LooseProbeData.colFin
  letI := @LooseProbeData.rowNe
  letI := @LooseProbeData.colNe
  letI := @Cost.Data.finD
  letI := @Cost.Data.inhD
  by
    filter_upwards [eventual_bound h₀ u v] with T hT
    intro d hr hc hD hh i
    apply le_trans _ (hT.trans (hh i))
    have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    gcongr
    · exact le_abs_self _
    · exact log_bound Fintype.card_pos hr
    · exact log_bound Fintype.card_pos hc
    · exact log_bound Fintype.card_pos hD
end Height
variable {seed : Seed σ} {r : Plan seed} {T q : ℕ} {P : PacketSys (G seed.s ℤ)}
section
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data (box : BoxTheorems) (net : Network r q P)
    (f : Fits σ T q) (d : ProbeData K σ) (hd : ∀ i, d.h i = T * seed.H i) :
  letI := @Box.enum
  letI := @Box.inh
  Cost.Data K σ :=
  letI := @Box.enum
  letI := @Box.inh
  {
    toLooseProbeData := d.toLooseProbeData
    D := net.D
    finD := net.fin
    decD := net.dec
    inhD := net.nonempty
    Minus := Box seed.s r.start
    Plus := Box seed.s r.hub
    minus := net.minus
    plus := net.plus
    even_minus := net.minus_even
    even_plus := net.plus_even
    size_minus := (box.log_card (by have := seed.s_lo; omega) r.threshold').trans r.budget_start
    size_plus := (box.log_card (by have := seed.s_lo; omega)
      (r.threshold'.trans r.start_le_hub)).trans r.budget_hub
    R := net.R
    det_ne := net.det_ne
    small i j y x := by
      rw [hd]
      exact net.small f i j y x }
variable (box : BoxTheorems) (net : Network r q P)
    (f : Fits σ T q) (d : ProbeData K σ) (hd : ∀ i, d.h i = T * seed.H i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem decodable (polar : Polar.PolarStatement)
    (strong : P.Strong σ.a q)
    (robust : letI := seed.s_ne; ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
      seed.Certified T d red) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @SeedCore.axisFin
  letI := @LooseProbeData.rowFin
  letI := @LooseProbeData.colDec
  (data box net f d hd).Decodable :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @SeedCore.axisFin
  letI := @LooseProbeData.rowFin
  letI := @LooseProbeData.colDec
  by
    obtain ⟨e, size⟩ := packet_size strong
    have decode := masked_decode polar seed.s_hi f r.moments P robust (Box.val (L := r.hub))
    refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
    rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
    letI := (P p).finV
    letI := (P p).finB
    letI := (P p).decV
    letI := (P p).decB
    letI := (P p).inhV
    letI := (P p).inhB
    let witness : (data box net f d hd).Residue p :=
      ⟨red, (P p).V, (P p).B,
        packet_aspect seed.s_hi (strong p), (P p).π,
        (fun m => (P p).F (Box.val m)),
        (fun i j m => (P p).F (Box.val m * central seed.s (r.y i j))),
        (fun _ => (P p).left_inv _),
        (fun _ _ _ => (P p).left_inv _), split, dec seed.z cert⟩
    exact ⟨inst, witness, sz⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemble
    (signs : Polar.SignsStatement) (polar : Polar.PolarStatement)
    (decoder : Decoder.Spec) (box : BoxTheorems) (networks : NetworksExist) :
  letI := @Seed.s_ne
  Spec :=
  letI := @Seed.s_ne
  by
    intro σ seed K _ _ probes h₀
    obtain ⟨r⟩ := plan_exists signs seed
    obtain ⟨v, nets⟩ := networks r
    have packets := (eventually_ge_atTop (seed.s ^ 3)).mono
      (decoder seed.s seed.two_le_s σ.a σ.a_pos σ.a_le)
    have joint := eventually_fit σ (packets.and nets)
    obtain ⟨u, probes⟩ := probes
    obtain ⟨T, ⟨d, hd, hr, hc, certs⟩, ⟨q, f, ⟨P, strong, robust⟩, make⟩, high⟩ :=
      (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2*v)))).exists
    obtain ⟨net, sz⟩ := make P strong
    let built := data box net f d hd
    refine ⟨built, d.wins, high built hr hc ?_ ?_, decodable box net f d hd polar strong robust certs⟩
    · rw [pow_mul]
      exact sz.trans (Nat.pow_le_pow_left f.q_le v)
    · intro i
      change (T : ℝ) ≤ d.h i
      rw [hd]
      exact le_mul_of_one_le_right (by positivity) (seed.one_le_H i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obstruct (assembly : Spec) (no_transport : Cost.NoTransport) :
    FiniteObstruction := by
  intro σ seed K _ _ probes
  obtain ⟨h₀,h⟩ := no_transport σ
  obtain ⟨d, wins, height, dec⟩ := assembly σ seed K probes h₀
  exact h K d wins height dec
end OAI.NumberTheory.ABC.Assembly
end
end Source042
section Source049
section
namespace OAI.NumberTheory.ABC.Assembly
open Decoder Transport Real Filter
variable {σ : Scale} {seed : Seed σ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Between (P : PacketSys (G seed.s ℤ)) (q : ℕ) (L L' : ℝ) (D : ℕ) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Box.enum
  Prop :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Box.enum
  Shuttle P (fun g : Box seed.s L => g.val) (fun g : Box seed.s L' => g.val)
    (q * L' * exp L) (exp (-L / (64 * seed.s))) D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem simultaneous (expansion : Expansion.Spec)
    {ι : Type} [Fintype ι] (L L' : ι → ℝ) (lo : ∀ i, (σ.S ^ 7) ^ 8 ≤ L i)
    (grid : ∀ i, ∃ t : ℕ, L' i = (1 + 1 / (8 * seed.s)) ^ t * L i) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Box.enum
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
        P.Strong σ.a q → ∃ D ≤ q ^ e, ∀ i, Between P q (L i) (L' i) D :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Box.enum
  by
    have hs : (seed.s : ℝ) ≤ σ.S ^ 7 :=
      seed.s_hi.trans (le_self_pow₀ σ.S_gt_one.le (by decide))
    choose t ht using grid
    choose e he using fun i => expansion seed.s_lo σ.a_pos σ.a_le
      hs σ.inv_a.le (lo i) (t i) (ht i)
    refine ⟨∑ i, e i, ?_⟩
    filter_upwards [eventually_all.mpr he] with q hq P hp
    choose d le sh using fun i => hq i P hp
    refine ⟨∏ i, d i, ?_, ?_⟩
    · rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => le i
    · intro i
      exact (sh i).enlarge (Finset.prod_pos fun j _ => (sh j).pos)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
section
variable (box : BoxTheorems) (r : Plan seed) {P : PacketSys (G seed.s ℤ)} {q D : ℕ}
include box
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem legShuttle (i : Fin σ.N) (j : Fin σ.n)
    (outward : Between P q r.hub (r.far i) D) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Box.enum
  letI := @Box.inh
  (let c := q * r.far i * exp r.hub;
      Shuttle P (fun g : Box seed.s r.hub => g.val)
        (fun g : Box seed.s r.hub => g.val * central seed.s (r.y i j))
        (c + 0 + c) (exp (-σ.kappa * σ.B)) D) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Box.enum
  letI := @Box.inh
  by
    have hs : 1000 ≤ seed.s := le_trans (by decide) seed.s_lo
    have hf := (r.threshold'.trans r.start_le_hub).trans (r.hub_le_far i)
    have hm := box.match_central hs hf (r.y i j) (r.y_small i j)
    have there := (Shuttle.of_match P hm).enlarge outward.pos outward.right
    have back := outward.symm.leftTranslate (central seed.s (r.y i j))
    intro c
    simp_rw [← central_comm]
    exact ((outward.trans_same there).trans_same back).mono le_rfl (r.leak_after i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem realize (first : Between P q r.start r.hub D)
    (far : ∀ i, Between P q r.hub (r.far i) D) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Box.enum
  letI := @Network.fin
  ∃ n : Network r q P, Fintype.card n.D = D :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Seed.s_ne
  letI := @Box.enum
  letI := @Network.fin
  by
    have : NeZero D := ⟨first.pos.ne'⟩
    have hd : D ∣ Fintype.card (Fin D) := by simp
    obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd)
    obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd)
    obtain ⟨via, hv⟩ := ((first.mono le_rfl r.leak_start).ride hd hm hp).forward
    choose leg hl using fun i j =>
      ((legShuttle box r i j (far i)).ride hd hp hp).forward
    exact ⟨{
        D := Fin D
        minus := minus
        plus := plus
        minus_even := hm
        plus_even := hp
        via := via
        leg := leg
        via_good := hv
        leg_good := hl }, Fintype.card_fin D⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem networksExist (box : BoxTheorems) (expansion : Expansion.Spec) :
    NetworksExist := by
  intro σ seed r
  let _fin := @Network.fin
  let L (i : Option (Fin σ.N)) := i.elim r.start fun _ => r.hub
  let L' (i : Option (Fin σ.N)) := i.elim r.hub r.far
  obtain ⟨e, he⟩ := simultaneous (seed := seed) expansion L L'
    (by
      rintro (_ | i)
      · exact r.threshold
      · exact r.threshold.trans r.start_le_hub)
    (by
      rintro (_ | i)
      · exact r.hub_grid
      · exact r.far_grid i)
  refine ⟨e, ?_⟩
  filter_upwards [he] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P hp
  obtain ⟨n, hn⟩ := realize box r (sh none) (fun i => sh (some i))
  exact ⟨n, hn.le.trans le⟩
end OAI.NumberTheory.ABC.Assembly
end
end Source049
section Source050
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] {A : I → J → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Moments.reindex (h : Moments A) (e : T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 4)).le.trans (h.fourth v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Moments.replicate (h : Moments A) : Moments (fun i : T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second, Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring
end OAI.NumberTheory.ABC.Polar
end
end Source050
section Source051
namespace OAI.NumberTheory.ABC.Polar
namespace Signs
open Fintype
section Criterion
variable {I J : Type*} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem criterion (a : I → J → ℝ) (ha : ∀ i j, a i j ^ 2 = 1)
    (hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, a i r * a i j * a i k * a i l = 0)
    (v : J → ℝ) (s : Finset J) :
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 2 = card I * ∑ j ∈ s, v j ^ 2 ∧
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j ∈ s, v j ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    let x i := ∑ j ∈ s, a i j * v j
    have nr {j} (hj : j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b : I → ℝ) (hb : ∀ j ∈ s, ∑ i, b i * a i j = 0) :
        ∑ i, b i * x i = 0 := by
      simp only [x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, hb j hj, zero_mul]
    have sum_zero : ∑ i, a i r * x i = 0 := by
      refine step _ (fun j hj ↦ ?_)
      rw [← hz r j j j (nr hj) (nr hj) (nr hj)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [mul_assoc (a i r * _), ← pow_two, ha, mul_one]
    have cube_zero : ∑ i, a i r * x i ^ 3 = 0 := by
      simp only [pow_succ, pow_zero, one_mul, ← mul_assoc]
      refine step _ (fun j hj ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ j)]
      refine step _ (fun k hk ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ k)]
      exact step _ (fun l hl ↦ hz r j k l (nr hj) (nr hk) (nr hl))
    simp only [Finset.sum_insert hr]
    obtain ⟨h2, h4⟩ := ih
    change (∑ i, x i ^ 2) = _ at h2
    change (∑ i, x i ^ 4) ≤ _ at h4
    change (∑ i, (a i r * v r + x i) ^ 2) = _ ∧
      (∑ i, (a i r * v r + x i) ^ 4) ≤ _
    constructor
    · have id (i : I) : (a i r * v r + x i) ^ 2 =
          v r ^ 2 + 2 * v r * (a i r * x i) + x i ^ 2 := by
        linear_combination (v r ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, h2]
      ring
    · have id (i : I) : (a i r * v r + x i) ^ 4 =
          v r ^ 4 +
          4 * v r ^ 3 * (a i r * x i) +
          6 * v r ^ 2 * x i ^ 2 +
          4 * v r * (a i r * x i ^ 3) +
          x i ^ 4 := by
        linear_combination ((a i r ^ 2 + 1) * v r ^ 4 + 4 * a i r * v r ^ 3 * x i +
          6 * v r ^ 2 * x i ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, cube_zero, h2]
      have hp : 0 ≤ 2 * (card I : ℝ) * v r ^ 4 := by positivity
      linear_combination h4 + hp
end Criterion
section BCH
variable {F : Type*} [Field F] [CharP F 2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sidon (a b c d : F) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d)
    (hs : a + b + c + d = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 0 := by
  have h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = (a + b) * (a + c) * (a + d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_char [Finite F] : ∃ χ : AddChar F ℤ, χ.IsPrimitive := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1 : ℤ) ^ 2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma bch [Fintype F] {J : Type*} [Fintype J] (x : J ↪ F) :
    ∃ A : F × F → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ, hχ⟩ := exists_char (F := F)
  let A (i : F × F) (j : J) := χ (i.1 * x j + i.2 * x j ^ 3)
  have hsq (i : F × F) (j : J) : A i j ^ 2 = 1 := by
    rw [pow_two]
    unfold A
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  refine ⟨A, fun i j ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
  have hcrit := criterion (fun i j ↦ (A i j : ℝ))
    (fun i j ↦ by exact_mod_cast hsq i j)
  suffices hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, (A i r : ℝ) * A i j * A i k * A i l = 0 from
    ⟨fun v ↦ (hcrit hz v Finset.univ).1, fun v ↦ (hcrit hz v Finset.univ).2⟩
  intro r j k l hj hk hl
  norm_cast
  let a := x r + x j + x k + x l
  let b := x r ^ 3 + x j ^ 3 + x k ^ 3 + x l ^ 3
  have hprod (i : F × F) : A i r * A i j * A i k * A i l = χ (i.1 * a) * χ (i.2 * b) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [a, b]
    ring
  simp_rw [hprod]
  rw [sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift a hχ, AddChar.sum_mulShift b hχ]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := sidon _ _ _ _ (x.injective.ne hj)
      (x.injective.ne hk) (x.injective.ne hl) ha
    simp [hb]
  · simp [ha]
end BCH
end Signs
open Fintype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signs : SignsStatement := by
  rintro Q hQ ⟨b, rfl⟩ J _ n hJ ⟨t, ht⟩
  let F := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite _
  have hF : card F = 2 ^ b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A, ha, hm⟩ := Signs.bch x
  let e : Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod, Fintype.card_fin, ht, hF]
    ring)
  exact ⟨fun i ↦ A (e i).2, fun _ _ ↦ ha _ _, hm.replicate.reindex e⟩
end OAI.NumberTheory.ABC.Polar
end Source051
end Port322

