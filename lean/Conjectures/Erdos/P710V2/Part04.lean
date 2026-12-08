import Conjectures.Erdos.P710V2.Part03

section
open Filter Asymptotics
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem log_div_id_tendsto_zero :
    Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
set_option maxHeartbeats 4000000 in
theorem log_sq_div_id_tendsto_zero :
    Tendsto (fun L : ℝ => (Real.log L) ^ 2 / L) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop (s := 1) 2 zero_lt_one).tendsto_div_nhds_zero
set_option maxHeartbeats 4000000 in
theorem sqrt_exponential_tail_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => L * Real.exp (-c * Real.sqrt L)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp Real.tendsto_sqrt_atTop
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply, Real.rpow_two, Real.sq_sqrt hL]
set_option maxHeartbeats 4000000 in
theorem eventually_le_mul_of_div_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun L => f L / L) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, f L ≤ ε * L := by
  have he := hf.eventually (eventually_lt_nhds hε)
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with L hh hL
  exact (div_le_iff₀ hL).mp hh.le
set_option maxHeartbeats 4000000 in
theorem logarithmic_window_small (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L ≤ a * L := by
  have hh := log_div_id_tendsto_zero.const_mul C
  simp only [mul_zero] at hh
  apply eventually_le_mul_of_div_tendsto_zero _ ha
  simpa only [mul_div_assoc] using hh
set_option maxHeartbeats 4000000 in
theorem lattice_polynomial_window_tendsto (C : ℝ) :
    Tendsto (fun L : ℝ =>
      (((C * Real.log L) ^ 2 + (Real.log 2 + Real.log 3) * (C * Real.log L)) /
        (2 * Real.log 2 * Real.log 3)) / L) atTop (𝓝 0) := by
  have h₁ := log_sq_div_id_tendsto_zero.const_mul (C ^ 2 / (2 * Real.log 2 * Real.log 3))
  have h₂ := log_div_id_tendsto_zero.const_mul
    ((Real.log 2 + Real.log 3) * C / (2 * Real.log 2 * Real.log 3))
  have hh := h₁.add h₂
  simp only [mul_zero, add_zero] at hh
  apply hh.congr
  intro L
  ring
set_option maxHeartbeats 4000000 in
theorem lattice_tail_window_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ =>
      (2 * ((1 + 2 / Real.log 2) * (1 + 2 / Real.log 3)) * L ^ 2 *
        Real.exp (-c * Real.sqrt L)) / L) atTop (𝓝 0) := by
  have hh := (sqrt_exponential_tail_tendsto hc).const_mul
    (2 * ((1 + 2 / Real.log 2) * (1 + 2 / Real.log 3)))
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  field_simp
end OMA.E710
end

-- module OMA.E710.WeightedAsymptotic
section
open Filter Set MeasureTheory
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def latticeMainWeight (y L θ : ℝ) : ℝ :=
  (∫ z, truncatedGap y L θ z ∂primeDistribution y) / (Real.log 2 * Real.log 3)
set_option maxHeartbeats 4000000 in
theorem lattice_window_global_bound {L v : ℝ} (hL : 1 ≤ L) (hv : |v| ≤ L) :
    (1 + (L + |v|) / Real.log 2) * (1 + (L + |v|) / Real.log 3) ≤
      ((1 + 2 / Real.log 2) * (1 + 2 / Real.log 3)) * L ^ 2 := by
  have hA : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha : 1 + (L + |v|) / Real.log 2 ≤ (1 + 2 / Real.log 2) * L := by
    have hh := div_le_div_of_nonneg_right (show L + |v| ≤ 2 * L by linarith) hA.le
    have he : (1 + 2 / Real.log 2) * L = L + (2 * L) / Real.log 2 := by ring
    rw [he]
    linarith
  have hd : 1 + (L + |v|) / Real.log 3 ≤ (1 + 2 / Real.log 3) * L := by
    have hh := div_le_div_of_nonneg_right (show L + |v| ≤ 2 * L by linarith) hD.le
    have he : (1 + 2 / Real.log 3) * L = L + (2 * L) / Real.log 3 := by ring
    rw [he]
    linarith
  calc
    _ ≤ ((1 + 2 / Real.log 2) * L) * ((1 + 2 / Real.log 3) * L) :=
      mul_le_mul ha hd (by positivity) (by positivity)
    _ = _ := by ring
set_option maxHeartbeats 4000000 in
theorem lattice_window_polynomial_bound {C L v : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hv : |v| ≤ C * Real.log L) :
    |(v ^ 2 + (Real.log 2 + Real.log 3) * v) / (2 * Real.log 2 * Real.log 3)| ≤
      ((C * Real.log L) ^ 2 + (Real.log 2 + Real.log 3) * (C * Real.log L)) /
        (2 * Real.log 2 * Real.log 3) := by
  have hA : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM : 0 ≤ C * Real.log L := mul_nonneg hC (Real.log_nonneg hL)
  have hv2 : v ^ 2 ≤ (C * Real.log L) ^ 2 := by
    have hh := abs_le.mp hv
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ C * Real.log L + v)]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log 2 * Real.log 3)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |v ^ 2| + |(Real.log 2 + Real.log 3) * v| := abs_add_le _ _
    _ = v ^ 2 + (Real.log 2 + Real.log 3) * |v| := by
      rw [abs_of_nonneg (sq_nonneg v), abs_mul, abs_of_pos (add_pos hA hD)]
    _ ≤ _ := add_le_add hv2 (mul_le_mul_of_nonneg_left hv (add_pos hA hD).le)
set_option maxHeartbeats 4000000 in
theorem primeCore_tail_bound {β θ : ℝ} (hβ : 0 < β) (hθ : β / 2 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      (primeDistribution (β * L)).real (primeCore (β * L) L θ)ᶜ ≤
        Real.exp (-c * Real.sqrt L) := by
  obtain ⟨c, hc, hh⟩ := primeDistribution_exponential_concentration hβ hθ
  refine ⟨c, hc, hh.mono (fun L hL => ?_)⟩
  apply (measureReal_mono (show (primeCore (β * L) L θ)ᶜ ⊆
    {z | θ * L ≤ primeLogValue (β * L) z} from ?_)).trans hL
  intro z hz
  change ¬primeLogValue (β * L) z ≤ θ * L at hz
  exact (le_of_lt (lt_of_not_ge hz))
set_option maxHeartbeats 4000000 in
theorem weightedLattice_uniform_error {β θ C : ℝ} (hβ : 0 < β)
    (hθlo : β / 2 < θ) (hθhi : θ < 1) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v : ℝ, |v| ≤ C * Real.log L →
      |weightedLatticeCount (β * L) (L + v) - weightedLatticeCount (β * L) L -
        v * latticeMainWeight (β * L) L θ| ≤ ε * L := by
  have hA : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ0 : 0 < θ := lt_trans (by positivity : 0 < β / 2) hθlo
  have h₁ : 0 < 1 - θ := sub_pos.mpr hθhi
  obtain ⟨c, hc, htail⟩ := primeCore_tail_bound hβ hθlo
  have hlocal := lattice_uniform_increment_error hA hD log_two_div_log_three_irrational
    h₁ (show 1 - θ ≤ (1 : ℝ) by linarith) (show 0 < ε / 3 by positivity)
  have hwindow := logarithmic_window_small C
    (lt_min (by norm_num : (0 : ℝ) < 1) (show 0 < (1 - θ) / 2 by linarith))
  have hp := eventually_le_mul_of_div_tendsto_zero (lattice_polynomial_window_tendsto C)
    (show 0 < ε / 3 by positivity)
  have ht := eventually_le_mul_of_div_tendsto_zero (lattice_tail_window_tendsto hc)
    (show 0 < ε / 3 by positivity)
  filter_upwards [hlocal, hwindow, hp, ht, htail, eventually_ge_atTop (1 : ℝ)]
    with L hlocalL hwindowL hpL htL htailL hL
  intro v hv
  have hL0 : 0 ≤ L := by linarith
  have hvL : |v| ≤ L := hv.trans (hwindowL.trans (by nlinarith [min_le_left (1 : ℝ) ((1 - θ) / 2)]))
  have hvs : |v| ≤ ((1 - θ) / 2) * L :=
    hv.trans (hwindowL.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0))
  have hh := weightedLattice_local_error (β * L) hL0 hθhi
    (show 0 ≤ ε / 3 by positivity) hvs (fun u hu => by
      exact hlocalL u (by simpa only [one_mul] using hu) v hvs)
  have hb := lattice_window_global_bound hL hvL
  have hbn : 0 ≤ 2 * ((1 + (L + |v|) / Real.log 2) * (1 + (L + |v|) / Real.log 3)) := by positivity
  have htail' :
      (2 * ((1 + (L + |v|) / Real.log 2) * (1 + (L + |v|) / Real.log 3))) *
          (primeDistribution (β * L)).real (primeCore (β * L) L θ)ᶜ ≤
        2 * ((1 + 2 / Real.log 2) * (1 + 2 / Real.log 3)) * L ^ 2 *
          Real.exp (-c * Real.sqrt L) := by
    calc
      _ ≤ (2 * ((1 + (L + |v|) / Real.log 2) * (1 + (L + |v|) / Real.log 3))) *
          Real.exp (-c * Real.sqrt L) := mul_le_mul_of_nonneg_left htailL hbn
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        nlinarith [hb]
  have hp' := lattice_window_polynomial_bound hC hL hv
  have hcoeff : v * latticeMainWeight (β * L) L θ =
      (v / (Real.log 2 * Real.log 3)) *
        (∫ z, truncatedGap (β * L) L θ z ∂primeDistribution (β * L)) := by
    unfold latticeMainWeight
    ring
  rw [hcoeff]
  exact hh.trans (by linarith)
set_option maxHeartbeats 4000000 in
theorem latticeMainWeight_bounds {β θ : ℝ} (hβ : 0 < β)
    (hθlo : β / 2 < θ) (hθhi : θ < 1) :
    ∀ᶠ L : ℝ in atTop,
      (1 - θ) / (2 * Real.log 2 * Real.log 3) * L ≤ latticeMainWeight (β * L) L θ ∧
      latticeMainWeight (β * L) L θ ≤ L / (Real.log 2 * Real.log 3) := by
  have hA : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨c, hc, htail⟩ := primeCore_tail_bound hβ hθlo
  have he : Tendsto (fun L : ℝ => Real.exp (-c * Real.sqrt L)) atTop (𝓝 0) := by
    have hh := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr Real.tendsto_sqrt_atTop
    simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp hh
  have he' := he.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [htail, he', eventually_ge_atTop (0 : ℝ)] with L ht heL hL
  have hm := probReal_add_probReal_compl (μ := primeDistribution (β * L))
    (primeCore_measurable (β * L) L θ)
  have hmass : (1 / 2 : ℝ) ≤ (primeDistribution (β * L)).real (primeCore (β * L) L θ) := by
    linarith
  have hg := truncatedGap_integral_bounds (β * L) hL hθhi.le
  have hlo : (1 - θ) * L / 2 ≤ ∫ z, truncatedGap (β * L) L θ z ∂primeDistribution (β * L) := by
    have hh := mul_le_mul_of_nonneg_left hmass (mul_nonneg (sub_pos.mpr hθhi).le hL)
    linarith [hg.1]
  constructor
  · unfold latticeMainWeight
    apply (le_div_iff₀ (mul_pos hA hD)).mpr
    convert hlo using 1
    all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
    field_simp
  · exact div_le_div_of_nonneg_right hg.2 (mul_pos hA hD).le
set_option maxHeartbeats 4000000 in
theorem weightedLattice_uniform_relative_error {β θ C : ℝ} (hβ : 0 < β)
    (hθlo : β / 2 < θ) (hθhi : θ < 1) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v : ℝ, |v| ≤ C * Real.log L →
      |weightedLatticeCount (β * L) (L + v) - weightedLatticeCount (β * L) L -
        v * latticeMainWeight (β * L) L θ| ≤ ε * latticeMainWeight (β * L) L θ := by
  let k := (1 - θ) / (2 * Real.log 2 * Real.log 3)
  have hk : 0 < k := by
    dsimp [k]
    exact div_pos (sub_pos.mpr hθhi) (mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
      (Real.log_pos (by norm_num)))
  have he := weightedLattice_uniform_error hβ hθlo hθhi hC (mul_pos hε hk)
  filter_upwards [he, latticeMainWeight_bounds hβ hθlo hθhi] with L hL hw
  intro v hv
  have hh := hL v hv
  have hh' := mul_le_mul_of_nonneg_left hw.1 hε.le
  dsimp [k] at hh
  exact hh.trans (by convert hh' using 1; ring)
end OMA.E710
end

-- module OMA.E710.WeightedCounting
section
open Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def arithmeticMainWeight (β θ L : ℝ) : ℝ :=
  primeMassNormalizer (β * L) * latticeMainWeight (β * L) L θ
set_option maxHeartbeats 4000000 in
theorem arithmeticMainWeight_bounds {β θ : ℝ} (hβ : 0 < β)
    (hθlo : β / 2 < θ) (hθhi : θ < 1) :
    ∀ᶠ L : ℝ in atTop,
      0 < arithmeticMainWeight β θ L ∧
      (1 - θ) / (2 * Real.log 2 * Real.log 3) * primeMassNormalizer (β * L) * L ≤
        arithmeticMainWeight β θ L ∧
      arithmeticMainWeight β θ L ≤ primeMassNormalizer (β * L) * L / (Real.log 2 * Real.log 3) := by
  filter_upwards [latticeMainWeight_bounds hβ hθlo hθhi, eventually_gt_atTop (0 : ℝ)]
    with L hW hL
  have hZ := primeMassNormalizer_pos (mul_pos hβ hL)
  have hk : 0 < (1 - θ) / (2 * Real.log 2 * Real.log 3) := by
    exact div_pos (sub_pos.mpr hθhi) (mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
      (Real.log_pos (by norm_num)))
  have hW0 : 0 < latticeMainWeight (β * L) L θ := (mul_pos hk hL).trans_le hW.1
  refine ⟨mul_pos hZ hW0, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hW.1 hZ.le
    simpa only [arithmeticMainWeight, mul_assoc, mul_left_comm, mul_comm] using hh
  · have hh := mul_le_mul_of_nonneg_left hW.2 hZ.le
    simpa only [arithmeticMainWeight, mul_div_assoc] using hh
set_option maxHeartbeats 4000000 in
theorem weightedSum_uniform_log_error {β θ C : ℝ} (hβ : 0 < β)
    (hθlo : β / 2 < θ) (hθhi : θ < 1) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v : ℝ, |v| ≤ C * Real.log L →
      |weightedSum (β * L) (Real.exp (L + v)) - weightedSum (β * L) (Real.exp L) -
        v * arithmeticMainWeight β θ L| ≤ ε * arithmeticMainWeight β θ L := by
  filter_upwards [weightedLattice_uniform_relative_error hβ hθlo hθhi hC hε,
    eventually_gt_atTop (0 : ℝ)] with L hL hL0
  intro v hv
  have hy := mul_pos hβ hL0
  have hZ := primeMassNormalizer_pos hy
  have hh := mul_le_mul_of_nonneg_left (hL v hv) hZ.le
  rw [weightedSum_eq_convolution hy (Real.exp_pos _),
    weightedSum_eq_convolution hy (Real.exp_pos _), Real.log_exp, Real.log_exp]
  have he : primeMassNormalizer (β * L) * weightedLatticeCount (β * L) (L + v) -
      primeMassNormalizer (β * L) * weightedLatticeCount (β * L) L -
      v * arithmeticMainWeight β θ L = primeMassNormalizer (β * L) *
        (weightedLatticeCount (β * L) (L + v) - weightedLatticeCount (β * L) L -
          v * latticeMainWeight (β * L) L θ) := by
    unfold arithmeticMainWeight
    ring
  rw [he, abs_mul, abs_of_pos hZ]
  simpa only [arithmeticMainWeight, mul_assoc, mul_left_comm, mul_comm] using hh
set_option maxHeartbeats 4000000 in
theorem weightedSum_uniform_integer_error {β θ C : ℝ} (hβ : 0 < β)
    (hθlo : β / 2 < θ) (hθhi : θ < 1) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ C * Real.log (Real.log n) →
      |weightedSum (β * Real.log n) ((n : ℝ) * Real.exp v) - weightedSum (β * Real.log n) n -
        v * arithmeticMainWeight β θ (Real.log n)| ≤ ε * arithmeticMainWeight β θ (Real.log n) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (weightedSum_uniform_log_error hβ hθlo hθhi hC hε),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  intro v hv
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hh := hn v hv
  simpa only [Real.exp_add, Real.exp_log hnR] using hh
end OMA.E710
end

-- module OMA.E710.LogProfiles
section
open Set MeasureTheory
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem leftParameter_strictMonoOn : StrictMonoOn leftParameter (Icc (0 : ℝ) 1) := by
  intro t ht u hu htu
  apply (leftParameterMap_strictMono.lt_iff_lt (leftParameter_spec ht).1 (leftParameter_spec hu).1).mp
  simpa only [(leftParameter_spec ht).2, (leftParameter_spec hu).2] using htu
set_option maxHeartbeats 4000000 in
theorem rightParameter_strictMonoOn : StrictMonoOn rightParameter (Icc (0 : ℝ) 1) := by
  intro t ht u hu htu
  apply (rightParameterMap_strictMono.lt_iff_lt (rightParameter_spec ht).1 (rightParameter_spec hu).1).mp
  simpa only [(rightParameter_spec ht).2, (rightParameter_spec hu).2] using htu
set_option maxHeartbeats 4000000 in
theorem Phi_strictAntiOn : StrictAntiOn Phi (Icc (0 : ℝ) 1) := by
  intro t ht u hu htu
  have hh := leftParameter_strictMonoOn ht hu htu
  dsimp [Phi]
  linarith
set_option maxHeartbeats 4000000 in
theorem H_strictMonoOn : StrictMonoOn H (Icc (0 : ℝ) 1) := by
  intro t ht u hu htu
  have hh := rightParameter_strictMonoOn ht hu htu
  dsimp [H]
  linarith
set_option maxHeartbeats 4000000 in
noncomputable def sourceLogProfile (b v : ℝ) : ℝ := Phi (Real.exp (-b - v))
set_option maxHeartbeats 4000000 in
noncomputable def targetLogProfile (a v : ℝ) : ℝ := H (Real.exp (v - a))
set_option maxHeartbeats 4000000 in
theorem sourceLogProfile_argument {b v : ℝ} (hv : -b ≤ v) :
    Real.exp (-b - v) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
set_option maxHeartbeats 4000000 in
theorem targetLogProfile_argument {a v : ℝ} (hv : v ≤ a) :
    Real.exp (v - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
set_option maxHeartbeats 4000000 in
theorem sourceLogProfile_continuousOn (b : ℝ) :
    ContinuousOn (sourceLogProfile b) (Icc (-b) 0) := by
  apply Phi_continuousOn.comp (by fun_prop)
  intro v hv
  exact sourceLogProfile_argument hv.1
set_option maxHeartbeats 4000000 in
theorem targetLogProfile_continuousOn (a : ℝ) :
    ContinuousOn (targetLogProfile a) (Icc 0 a) := by
  apply H_continuousOn.comp (by fun_prop)
  intro v hv
  exact targetLogProfile_argument hv.2
set_option maxHeartbeats 4000000 in
theorem sourceLogProfile_strictMonoOn (b : ℝ) :
    StrictMonoOn (sourceLogProfile b) (Icc (-b) 0) := by
  intro u hu v hv huv
  apply Phi_strictAntiOn (sourceLogProfile_argument hv.1) (sourceLogProfile_argument hu.1)
  exact Real.exp_lt_exp.mpr (by linarith)
set_option maxHeartbeats 4000000 in
theorem targetLogProfile_strictMonoOn (a : ℝ) :
    StrictMonoOn (targetLogProfile a) (Icc 0 a) := by
  intro u hu v hv huv
  apply H_strictMonoOn (targetLogProfile_argument hu.2) (targetLogProfile_argument hv.2)
  exact Real.exp_lt_exp.mpr (by linarith)
set_option maxHeartbeats 4000000 in
theorem sourceLogProfile_bounds {b v : ℝ} (hv : v ∈ Icc (-b) 0) :
    0 ≤ sourceLogProfile b v ∧ sourceLogProfile b v ≤ 1 :=
  Phi_bounds (sourceLogProfile_argument hv.1)
set_option maxHeartbeats 4000000 in
theorem targetLogProfile_bounds {a v : ℝ} (hv : v ∈ Icc 0 a) :
    0 ≤ targetLogProfile a v ∧ targetLogProfile a v ≤ 2 := by
  have hh := H_bounds (targetLogProfile_argument hv.2)
  change 0 ≤ H (Real.exp (v - a)) ∧ H (Real.exp (v - a)) ≤ 2
  exact ⟨by linarith [hh.1], hh.2⟩
set_option maxHeartbeats 4000000 in
theorem sourceLogProfile_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ v in (-b)..0, sourceLogProfile b v) =
      b - 3 / 2 + leftParameter (Real.exp (-b)) + (leftParameter (Real.exp (-b))) ^ 2 / 2 := by
  have harg (v : ℝ) : -b - v = -(b + v) := by ring
  simp_rw [sourceLogProfile, harg]
  rw [intervalIntegral.integral_comp_add_left (fun s => Phi (Real.exp (-s))) b]
  simp only [add_neg_cancel, add_zero]
  have hi : IntervalIntegrable (fun s : ℝ => leftParameter (Real.exp (-s))) volume 0 b :=
    (leftLoss_continuousOn.mono (by intro s hs; exact hs.1)).intervalIntegrable_of_Icc hb
  rw [show (fun s : ℝ => Phi (Real.exp (-s))) =
    (fun s : ℝ => 1 - leftParameter (Real.exp (-s))) from rfl,
    intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    leftLoss_integral hb]
  simp only [smul_eq_mul]
  ring
set_option maxHeartbeats 4000000 in
theorem targetLogProfile_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ v in 0..a, targetLogProfile a v) =
      a + 1 / 2 - rightParameter (Real.exp (-a)) + (rightParameter (Real.exp (-a))) ^ 2 / 2 := by
  have harg (v : ℝ) : v - a = -(a - v) := by ring
  simp_rw [targetLogProfile, harg]
  rw [intervalIntegral.integral_comp_sub_left (fun s => H (Real.exp (-s))) a]
  simp only [sub_self, sub_zero]
  have hi : IntervalIntegrable (fun s : ℝ => rightParameter (Real.exp (-s))) volume 0 a :=
    (rightLoss_continuousOn.mono (by intro s hs; exact hs.1)).intervalIntegrable_of_Icc ha
  rw [show (fun s : ℝ => H (Real.exp (-s))) =
    (fun s : ℝ => 1 + rightParameter (Real.exp (-s))) from rfl,
    intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    rightLoss_integral ha]
  simp only [smul_eq_mul]
  ring
end OMA.E710
end

-- module OMA.E710.MonotoneIntegration
section
open MeasureTheory Set Filter
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem integral_eq_bounded_layercake_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {M : ℝ} (hf : Integrable f μ)
    (hn : 0 ≤ᵐ[μ] f) (hb : f ≤ᵐ[μ] (fun _ => M)) :
    (∫ x, f x ∂μ) = ∫ t in Ioc 0 M, μ.real {x | t < f x} := by
  rw [hf.integral_eq_integral_Ioc_meas_le hn hb]
  apply integral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioc 0 M)) f] with t ht
  exact congrArg ENNReal.toReal ht
set_option maxHeartbeats 4000000 in
theorem monotone_superlevel_interval {φ : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hm : StrictMonoOn φ (Icc a b)) :
    ∃ c ∈ Icc a b, (Ioc a b ∩ {x | t < φ x}) = Ioc c b := by
  by_cases hta : t < φ a
  · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    ext x
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, ?_⟩
      exact hta.trans_le (hm.monotoneOn ⟨le_rfl, hab⟩ (Ioc_subset_Icc_self hx) hx.1.le)
  by_cases hbt : φ b ≤ t
  · refine ⟨b, ⟨hab, le_rfl⟩, ?_⟩
    rw [Ioc_self]
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxt⟩
    have hxφ := hm.monotoneOn (Ioc_subset_Icc_self hx) ⟨hab, le_rfl⟩ hx.2
    exact (not_lt_of_ge (hxφ.trans hbt)) hxt
  obtain ⟨c, hcI, hct⟩ := intermediate_value_Icc hab hc
    (show t ∈ Icc (φ a) (φ b) from ⟨le_of_not_gt hta, (lt_of_not_ge hbt).le⟩)
  refine ⟨c, hcI, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, htx⟩
    change t < φ x at htx
    have hcx : c < x := (hm.lt_iff_lt hcI (Ioc_subset_Icc_self hx)).mp (by simpa only [hct] using htx)
    exact ⟨hcx, hx.2⟩
  · intro hx
    have hax : a < x := hcI.1.trans_lt hx.1
    refine ⟨⟨hax, hx.2⟩, ?_⟩
    change t < φ x
    have hφ := hm hcI ⟨hax.le, hx.2⟩ hx.1
    simpa only [hct] using hφ
set_option maxHeartbeats 4000000 in
theorem monotone_profile_integral_error {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : ℝ → ℝ} {a b M δ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hc : ContinuousOn φ (Icc a b)) (hm : StrictMonoOn φ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, 0 ≤ φ x ∧ φ x ≤ M)
    (htail : ∀ c ∈ Icc a b, |μ.real (Ioc c b) - ν.real (Ioc c b)| ≤ δ) :
    |(∫ x in Ioc a b, φ x ∂μ) - (∫ x in Ioc a b, φ x ∂ν)| ≤ M * δ := by
  let μ' := μ.restrict (Ioc a b)
  let ν' := ν.restrict (Ioc a b)
  have hfi (ξ : Measure ℝ) [IsFiniteMeasure ξ] : Integrable φ (ξ.restrict (Ioc a b)) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hfn (ξ : Measure ℝ) : 0 ≤ᵐ[ξ.restrict (Ioc a b)] φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hφ x (Ioc_subset_Icc_self hx)).1
  have hfb (ξ : Measure ℝ) : φ ≤ᵐ[ξ.restrict (Ioc a b)] (fun _ => M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hφ x (Ioc_subset_Icc_self hx)).2
  have hanti (ξ : Measure ℝ) [IsFiniteMeasure ξ] :
      Antitone (fun t : ℝ => ξ.real {x | t < φ x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans_lt hx)
  have hiμ : IntervalIntegrable (fun t : ℝ => μ'.real {x | t < φ x}) volume 0 M :=
    (hanti μ').intervalIntegrable
  have hiν : IntervalIntegrable (fun t : ℝ => ν'.real {x | t < φ x}) volume 0 M :=
    (hanti ν').intervalIntegrable
  have hlev (t : ℝ) : |μ'.real {x | t < φ x} - ν'.real {x | t < φ x}| ≤ δ := by
    obtain ⟨c, hcI, hset⟩ := monotone_superlevel_interval (t := t) hab hc hm
    have he (ξ : Measure ℝ) : (ξ.restrict (Ioc a b)).real {x | t < φ x} = ξ.real (Ioc c b) := by
      simp only [measureReal_def, Measure.restrict_apply' measurableSet_Ioc, inter_comm,
        hset]
    change |(μ.restrict (Ioc a b)).real {x | t < φ x} -
      (ν.restrict (Ioc a b)).real {x | t < φ x}| ≤ δ
    rw [he μ, he ν]
    exact htail c hcI
  change |(∫ x, φ x ∂μ') - (∫ x, φ x ∂ν')| ≤ M * δ
  rw [integral_eq_bounded_layercake_lt (hfi μ) (hfn μ) (hfb μ),
    integral_eq_bounded_layercake_lt (hfi ν) (hfn ν) (hfb ν),
    ← intervalIntegral.integral_of_le hM, ← intervalIntegral.integral_of_le hM,
    ← intervalIntegral.integral_sub hiμ hiν]
  calc
    _ ≤ ∫ t in 0..M, |μ'.real {x | t < φ x} - ν'.real {x | t < φ x}| :=
      intervalIntegral.abs_integral_le_integral_abs hM
    _ ≤ ∫ _t in (0 : ℝ)..M, δ :=
      intervalIntegral.integral_mono_on hM (hiμ.sub hiν).abs intervalIntegrable_const
        (fun t _ => hlev t)
    _ = _ := by simp
end OMA.E710
end

-- module OMA.E710.CumulativeIntegration
section
open Set MeasureTheory
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem interval_measure_subtract (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    μ.real (Ioc c b) = μ.real (Ioc a b) - μ.real (Ioc a c) := by
  have hs : Ioc a b \ Ioc a c = Ioc c b := by
    ext x
    simp only [mem_sdiff, mem_Ioc]
    constructor
    · rintro ⟨⟨hax, hxb⟩, hn⟩
      exact ⟨lt_of_not_ge (fun hxc => hn ⟨hax, hxc⟩), hxb⟩
    · rintro ⟨hcx, hxb⟩
      exact ⟨⟨hac.trans_lt hcx, hxb⟩, fun h => (not_le_of_gt hcx) h.2⟩
  rw [← hs, measureReal_sdiff (Ioc_subset_Ioc_right hcb) measurableSet_Ioc]
set_option maxHeartbeats 4000000 in
theorem cumulative_error_tail {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b δ : ℝ} (hab : a ≤ b)
    (hcdf : ∀ x ∈ Icc a b, |μ.real (Ioc a x) - ν.real (Ioc a x)| ≤ δ) :
    ∀ c ∈ Icc a b, |μ.real (Ioc c b) - ν.real (Ioc c b)| ≤ 2 * δ := by
  intro c hc
  rw [interval_measure_subtract μ hc.1 hc.2, interval_measure_subtract ν hc.1 hc.2]
  calc
    _ = |(μ.real (Ioc a b) - ν.real (Ioc a b)) -
        (μ.real (Ioc a c) - ν.real (Ioc a c))| := by congr 1; ring
    _ ≤ |μ.real (Ioc a b) - ν.real (Ioc a b)| + |μ.real (Ioc a c) - ν.real (Ioc a c)| := abs_sub _ _
    _ ≤ δ + δ := add_le_add (hcdf b ⟨hab, le_rfl⟩) (hcdf c hc)
    _ = _ := by ring
set_option maxHeartbeats 4000000 in
theorem monotone_profile_cumulative_error {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : ℝ → ℝ} {a b M δ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hc : ContinuousOn φ (Icc a b)) (hm : StrictMonoOn φ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, 0 ≤ φ x ∧ φ x ≤ M)
    (hcdf : ∀ x ∈ Icc a b, |μ.real (Ioc a x) - ν.real (Ioc a x)| ≤ δ) :
    |(∫ x in Ioc a b, φ x ∂μ) - (∫ x in Ioc a b, φ x ∂ν)| ≤ 2 * M * δ := by
  have hh := monotone_profile_integral_error hab hM hc hm hφ (cumulative_error_tail hab hcdf)
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  ring
set_option maxHeartbeats 4000000 in
noncomputable def flatIntervalMeasure (W a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal W • volume.restrict (Ioc a b)
set_option maxHeartbeats 4000000 in
instance flatIntervalMeasure_finite (W a b : ℝ) : IsFiniteMeasure (flatIntervalMeasure W a b) := by
  constructor
  simp [flatIntervalMeasure, Measure.smul_apply]
  exact ENNReal.mul_lt_top (by simp) (by simp)
set_option maxHeartbeats 4000000 in
theorem flatIntervalMeasure_Ioc {W a b c d : ℝ} (hW : 0 ≤ W)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (flatIntervalMeasure W a b).real (Ioc c d) = W * (d - c) := by
  have hs : Ioc c d ⊆ Ioc a b := Ioc_subset_Ioc hac hdb
  simp only [flatIntervalMeasure, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hW, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hs, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
set_option maxHeartbeats 4000000 in
theorem flatIntervalMeasure_integral {W a b : ℝ} (hW : 0 ≤ W) (φ : ℝ → ℝ) :
    (∫ x in Ioc a b, φ x ∂flatIntervalMeasure W a b) = W * ∫ x in Ioc a b, φ x := by
  simp only [flatIntervalMeasure, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioc,
    inter_self, integral_smul_measure, ENNReal.toReal_ofReal hW, smul_eq_mul]
set_option maxHeartbeats 4000000 in
theorem profile_error_from_cumulative {μ : Measure ℝ} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {a b M W δ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hc : ContinuousOn φ (Icc a b)) (hm : StrictMonoOn φ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, 0 ≤ φ x ∧ φ x ≤ M)
    (hcdf : ∀ x ∈ Icc a b, |μ.real (Ioc a x) - W * (x - a)| ≤ δ) :
    |(∫ x in Ioc a b, φ x ∂μ) - W * (∫ x in a..b, φ x)| ≤ 2 * M * δ := by
  have hcf : ∀ x ∈ Icc a b, |μ.real (Ioc a x) -
      (flatIntervalMeasure W a b).real (Ioc a x)| ≤ δ := by
    intro x hx
    rw [flatIntervalMeasure_Ioc hW le_rfl hx.1 hx.2]
    exact hcdf x hx
  have hh := monotone_profile_cumulative_error hab hM hc hm hφ hcf
  rw [flatIntervalMeasure_integral hW] at hh
  simpa only [intervalIntegral.integral_of_le hab] using hh
end OMA.E710
end

-- module OMA.E710.EndpointAsymptotics
section
open Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def lowerEndpoint (κ : ℝ) (n : ℕ) : ℕ := ⌊κ * scale n⌋₊
set_option maxHeartbeats 4000000 in
noncomputable def upperWindow (κ : ℝ) (n : ℕ) : ℝ := Real.log ((lowerEndpoint κ n : ℝ) / n)
set_option maxHeartbeats 4000000 in
noncomputable def lowerWindow (β κ : ℝ) (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) * (β * Real.log n) / lowerEndpoint κ n)
set_option maxHeartbeats 4000000 in
theorem log_nat_tendsto_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
set_option maxHeartbeats 4000000 in
theorem sqrt_log_nat_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp log_nat_tendsto_atTop
set_option maxHeartbeats 4000000 in
theorem log_log_nat_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_tendsto_atTop
set_option maxHeartbeats 4000000 in
theorem scale_tendsto_atTop : Tendsto scale atTop atTop := by
  exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ sqrt_log_nat_tendsto_atTop
set_option maxHeartbeats 4000000 in
theorem lowerEndpoint_ratio_tendsto {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ => (lowerEndpoint κ n : ℝ) / scale n) atTop (𝓝 κ) := by
  simpa only [Function.comp_def, lowerEndpoint] using
    (tendsto_nat_floor_mul_div_atTop hκ).comp scale_tendsto_atTop
set_option maxHeartbeats 4000000 in
theorem lowerEndpoint_tendsto_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (lowerEndpoint κ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (scale_tendsto_atTop.const_mul_atTop hκ)
set_option maxHeartbeats 4000000 in
theorem lowerEndpoint_div_nat_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => (lowerEndpoint κ n : ℝ) / n) atTop atTop := by
  have hh := (lowerEndpoint_ratio_tendsto hκ.le).pos_mul_atTop hκ sqrt_log_nat_tendsto_atTop
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : Real.sqrt (Real.log n) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  dsimp [scale]
  field_simp
set_option maxHeartbeats 4000000 in
theorem lowerEndpoint_log_ratio_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => Real.log ((lowerEndpoint κ n : ℝ) / scale n)) atTop (𝓝 (Real.log κ)) :=
  (Real.continuousAt_log hκ.ne').tendsto.comp (lowerEndpoint_ratio_tendsto hκ.le)
set_option maxHeartbeats 4000000 in
theorem upperWindow_identity {κ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hT : 0 < lowerEndpoint κ n) :
    upperWindow κ n = Real.log ((lowerEndpoint κ n : ℝ) / scale n) + Real.log (Real.log n) / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hT0 : (0 : ℝ) < lowerEndpoint κ n := by exact_mod_cast hT
  have hs : Real.sqrt (Real.log n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
  have hr : 0 < (lowerEndpoint κ n : ℝ) / scale n := div_pos hT0 (scale_pos hn)
  have he : (lowerEndpoint κ n : ℝ) / n =
      ((lowerEndpoint κ n : ℝ) / scale n) * Real.sqrt (Real.log n) := by
    unfold scale
    field_simp
  rw [upperWindow, he, Real.log_mul hr.ne' hs, Real.log_sqrt hL.le]
set_option maxHeartbeats 4000000 in
theorem lowerWindow_identity {β κ : ℝ} (hβ : 0 < β) {n : ℕ}
    (hn : 2 ≤ n) (hT : 0 < lowerEndpoint κ n) :
    lowerWindow β κ n = Real.log β - Real.log ((lowerEndpoint κ n : ℝ) / scale n) +
      Real.log (Real.log n) / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hT0 : (0 : ℝ) < lowerEndpoint κ n := by exact_mod_cast hT
  have hs : Real.sqrt (Real.log n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
  have hr : (0 : ℝ) < (lowerEndpoint κ n : ℝ) / scale n := div_pos hT0 (scale_pos hn)
  have he : (n : ℝ) * (β * Real.log n) / lowerEndpoint κ n =
      (β / ((lowerEndpoint κ n : ℝ) / scale n)) * Real.sqrt (Real.log n) := by
    unfold scale
    have hsq := Real.sq_sqrt hL.le
    field_simp
    nlinarith [hsq]
  rw [lowerWindow, he, Real.log_mul (by positivity) hs, Real.log_div hβ.ne' hr.ne', Real.log_sqrt hL.le]
set_option maxHeartbeats 4000000 in
theorem window_difference_tendsto {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => lowerWindow β κ n - upperWindow κ n) atTop
      (𝓝 (Real.log (β / κ ^ 2))) := by
  have hc : Tendsto (fun _ : ℕ => Real.log β) atTop (𝓝 (Real.log β)) := tendsto_const_nhds
  have hh := hc.sub ((lowerEndpoint_log_ratio_tendsto hκ).const_mul 2)
  have he : Real.log β - 2 * Real.log κ = Real.log (β / κ ^ 2) := by
    rw [Real.log_div hβ.ne' (pow_ne_zero 2 hκ.ne'), Real.log_pow]
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), (lowerEndpoint_tendsto_atTop hκ).eventually (eventually_gt_atTop 0)]
    with n hn hT
  rw [lowerWindow_identity hβ hn hT, upperWindow_identity hn hT]
  ring
set_option maxHeartbeats 4000000 in
theorem upperWindow_ratio_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => upperWindow κ n / Real.log (Real.log n)) atTop (𝓝 (1 / 2)) := by
  have hz := (lowerEndpoint_log_ratio_tendsto hκ).div_atTop log_log_nat_tendsto_atTop
  have hc : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have hh := hz.add hc
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), (lowerEndpoint_tendsto_atTop hκ).eventually (eventually_gt_atTop 0),
    log_log_nat_tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hT hll
  rw [upperWindow_identity hn hT]
  field_simp
set_option maxHeartbeats 4000000 in
theorem lowerWindow_ratio_tendsto {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => lowerWindow β κ n / Real.log (Real.log n)) atTop (𝓝 (1 / 2)) := by
  have hc : Tendsto (fun _ : ℕ => Real.log β) atTop (𝓝 (Real.log β)) := tendsto_const_nhds
  have hz := (hc.sub (lowerEndpoint_log_ratio_tendsto hκ)).div_atTop log_log_nat_tendsto_atTop
  have hh := hz.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), (lowerEndpoint_tendsto_atTop hκ).eventually (eventually_gt_atTop 0),
    log_log_nat_tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hT hll
  rw [lowerWindow_identity hβ hn hT]
  field_simp
set_option maxHeartbeats 4000000 in
theorem log_window_bounds {g : ℕ → ℝ}
    (hg : Tendsto (fun n => g n / Real.log (Real.log n)) atTop (𝓝 (1 / 2))) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ g n ∧ g n ≤ Real.log (Real.log n) := by
  have hl := hg.eventually (eventually_gt_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  have hu := hg.eventually (eventually_lt_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4))
  filter_upwards [hl, hu, log_log_nat_tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hlow hupp hp
  have h₁ := (lt_div_iff₀ hp).mp hlow
  have h₂ := (div_lt_iff₀ hp).mp hupp
  constructor <;> nlinarith
set_option maxHeartbeats 4000000 in
theorem endpoint_window_bounds {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      (0 ≤ upperWindow κ n ∧ upperWindow κ n ≤ Real.log (Real.log n)) ∧
      (0 ≤ lowerWindow β κ n ∧ lowerWindow β κ n ≤ Real.log (Real.log n)) :=
  (log_window_bounds (upperWindow_ratio_tendsto hκ)).and
    (log_window_bounds (lowerWindow_ratio_tendsto hβ hκ))
set_option maxHeartbeats 4000000 in
theorem nat_ratio_scale_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) / scale n) atTop (𝓝 0) := by
  have hh := tendsto_inv_atTop_zero.comp sqrt_log_nat_tendsto_atTop
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : Real.sqrt (Real.log n) ≠ 0 := by
    apply ne_of_gt
    exact Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  simp only [Function.comp_apply, scale]
  field_simp
set_option maxHeartbeats 4000000 in
noncomputable def endpointLength (κ : ℝ) (n : ℕ) : ℕ := lowerEndpoint κ n - n + 1
set_option maxHeartbeats 4000000 in
theorem endpointLength_ratio_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => (endpointLength κ n : ℝ) / scale n) atTop (𝓝 κ) := by
  have hi := scale_tendsto_atTop.const_div_atTop (1 : ℝ)
  have hh := ((lowerEndpoint_ratio_tendsto hκ.le).sub nat_ratio_scale_tendsto_zero).add hi
  simp only [sub_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (lowerEndpoint_div_nat_tendsto hκ).eventually (eventually_ge_atTop (1 : ℝ))] with n hn hratio
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnT : n ≤ lowerEndpoint κ n := by
    exact_mod_cast (one_le_div hn0).mp hratio
  rw [endpointLength, Nat.cast_add, Nat.cast_sub hnT, Nat.cast_one]
  ring
end OMA.E710
end

-- module OMA.E710.FiniteLogMeasure
section
open MeasureTheory Set
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def weightedLogAtom (y : ℝ) (n m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (rho y m) • Measure.dirac (Real.log ((m : ℝ) / n))
set_option maxHeartbeats 4000000 in
instance weightedLogAtom_finite (y : ℝ) (n m : ℕ) : IsFiniteMeasure (weightedLogAtom y n m) :=
  (Measure.dirac _).smul_finite (by simp)
set_option maxHeartbeats 4000000 in
noncomputable def finiteLogMeasure (y : ℝ) (n N : ℕ) : Measure ℝ :=
  ∑ m ∈ Finset.Icc 1 N, weightedLogAtom y n m
set_option maxHeartbeats 4000000 in
instance finiteLogMeasure_finite (y : ℝ) (n N : ℕ) : IsFiniteMeasure (finiteLogMeasure y n N) := by
  unfold finiteLogMeasure
  infer_instance
set_option maxHeartbeats 4000000 in
theorem finiteLogMeasure_apply (y : ℝ) (n N : ℕ) (S : Set ℝ) :
    (finiteLogMeasure y n N).real S =
      (Finset.Icc 1 N).sum (fun m : ℕ =>
        if Real.log ((m : ℝ) / n) ∈ S then rho y m else 0) := by
  classical
  rw [finiteLogMeasure, measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun m _ => measure_ne_top (weightedLogAtom y n m) S)]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Real.log ((m : ℝ) / n) ∈ S <;>
    simp [weightedLogAtom, Measure.smul_apply, Measure.dirac_apply, Set.indicator, hm, rho_nonneg]
set_option maxHeartbeats 4000000 in
theorem finiteLogMeasure_integral (y : ℝ) (n N : ℕ) (f : ℝ → ℝ) :
    (∫ v, f v ∂finiteLogMeasure y n N) =
      ∑ m ∈ Finset.Icc 1 N, rho y m * f (Real.log ((m : ℝ) / n)) := by
  classical
  rw [finiteLogMeasure, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro m _
    rw [weightedLogAtom, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (rho_nonneg y m), smul_eq_mul]
  · intro m _
    exact (integrable_dirac (by finiteness)).smul_measure (by simp)
set_option maxHeartbeats 4000000 in
theorem finiteLogMeasure_setIntegral (y : ℝ) (n N : ℕ) (f : ℝ → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ v in S, f v ∂finiteLogMeasure y n N) =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Real.log ((m : ℝ) / n) ∈ S),
        rho y m * f (Real.log ((m : ℝ) / n)) := by
  classical
  rw [← integral_indicator hS, finiteLogMeasure_integral, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Real.log ((m : ℝ) / n) ∈ S <;> simp [Set.indicator, hm]
set_option maxHeartbeats 4000000 in
theorem log_ratio_mem_Ioc {n m a b : ℝ} (hn : 0 < n) (hm : 0 < m) :
    Real.log (m / n) ∈ Ioc a b ↔ n * Real.exp a < m ∧ m ≤ n * Real.exp b := by
  rw [mem_Ioc, ← Real.exp_lt_exp, ← Real.exp_le_exp, Real.exp_log (div_pos hm hn),
    lt_div_iff₀ hn, div_le_iff₀ hn]
  simp only [mul_comm]
set_option maxHeartbeats 4000000 in
theorem weighted_sum_interval {A B : ℝ} {N : ℕ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hBN : B ≤ (N : ℝ)) (y : ℝ) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ B), rho y m) =
      weightedSum y B - weightedSum y A := by
  have hB : 0 ≤ B := hA.trans hAB
  have hfloor : ⌊B⌋₊ ≤ N := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono hBN
  have hsets : (Finset.Icc 1 N).filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ B) =
      Finset.Icc 1 ⌊B⌋₊ \ Finset.Icc 1 ⌊A⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
    rw [← Nat.floor_lt hA, ← Nat.le_floor_iff hB]
    omega
  have hsub : Finset.Icc 1 ⌊A⌋₊ ⊆ Finset.Icc 1 ⌊B⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hAB)
  rw [hsets, Finset.sum_sdiff_eq_sub hsub]
  rfl
set_option maxHeartbeats 4000000 in
theorem finiteLogMeasure_Ioc (y : ℝ) {n N : ℕ} (hn : 0 < n) {a b : ℝ}
    (hab : a ≤ b) (hbN : (n : ℝ) * Real.exp b ≤ N) :
    (finiteLogMeasure y n N).real (Ioc a b) =
      weightedSum y ((n : ℝ) * Real.exp b) - weightedSum y ((n : ℝ) * Real.exp a) := by
  classical
  rw [finiteLogMeasure_apply]
  trans ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Real.log ((m : ℝ) / n) ∈ Ioc a b), rho y m
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : Real.log ((m : ℝ) / n) ∈ Ioc a b <;> simp [h]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (Finset.Icc 1 N).filter (fun m : ℕ => Real.log ((m : ℝ) / n) ∈ Ioc a b) =
      (Finset.Icc 1 N).filter (fun m : ℕ => (n : ℝ) * Real.exp a < m ∧ (m : ℝ) ≤ (n : ℝ) * Real.exp b) := by
    apply Finset.filter_congr
    intro m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm).1)
    exact log_ratio_mem_Ioc hnR hmR
  rw [hs]
  apply weighted_sum_interval (mul_nonneg hnR.le (Real.exp_nonneg _)) _ hbN
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hnR.le
end OMA.E710
end

-- module OMA.E710.WeightedProfiles
section
open MeasureTheory Set
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def lowerSourceTotal (y : ℝ) (T n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, lowerSourceWeight y T m
set_option maxHeartbeats 4000000 in
noncomputable def lowerTargetTotal (y : ℝ) (T n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioc n T, lowerTargetWeight y T m
set_option maxHeartbeats 4000000 in
theorem source_left_endpoint {y : ℝ} (hy : 0 < y) {T n : ℕ} (hT : 0 < T) (hn : 0 < n) :
    (n : ℝ) * Real.exp (-Real.log ((n : ℝ) * y / T)) = (T : ℝ) / y := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos hnR hy) hTR)]
  field_simp
set_option maxHeartbeats 4000000 in
theorem target_right_endpoint {T n : ℕ} (hT : 0 < T) (hn : 0 < n) :
    (n : ℝ) * Real.exp (Real.log ((T : ℝ) / n)) = T := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.exp_log (div_pos hTR hnR)]
  field_simp
set_option maxHeartbeats 4000000 in
theorem source_profile_at_log {y : ℝ} (hy : 0 < y) {T n m : ℕ}
    (hT : 0 < T) (hn : 0 < n) (hm : 0 < m) :
    sourceLogProfile (Real.log ((n : ℝ) * y / T)) (Real.log ((m : ℝ) / n)) =
      Phi ((T : ℝ) / (y * m)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  unfold sourceLogProfile
  congr 1
  rw [Real.exp_sub, Real.exp_neg, Real.exp_log (div_pos (mul_pos hnR hy) hTR),
    Real.exp_log (div_pos hmR hnR)]
  field_simp
set_option maxHeartbeats 4000000 in
theorem target_profile_at_log {T n m : ℕ} (hT : 0 < T) (hn : 0 < n) (hm : 0 < m) :
    targetLogProfile (Real.log ((T : ℝ) / n)) (Real.log ((m : ℝ) / n)) = H ((m : ℝ) / T) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  unfold targetLogProfile
  congr 1
  rw [Real.exp_sub, Real.exp_log (div_pos hTR hnR), Real.exp_log (div_pos hmR hnR)]
  field_simp
set_option maxHeartbeats 4000000 in
theorem source_profile_integral_eq_total {y : ℝ} (hy : 0 < y) {T n : ℕ}
    (hn : 0 < n) (hnT : n ≤ T) :
    (∫ v in Ioc (-Real.log ((n : ℝ) * y / T)) 0,
      sourceLogProfile (Real.log ((n : ℝ) * y / T)) v ∂finiteLogMeasure y n T) =
        lowerSourceTotal y T n := by
  classical
  have hT : 0 < T := hn.trans_le hnT
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [finiteLogMeasure_setIntegral _ _ _ _ measurableSet_Ioc]
  have hs : (Finset.Icc 1 T).filter (fun m : ℕ => Real.log ((m : ℝ) / n) ∈
      Ioc (-Real.log ((n : ℝ) * y / T)) 0) =
        (Finset.Icc 1 n).filter (fun m : ℕ => (T : ℝ) / y < m) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm, hlog⟩ := Finset.mem_filter.mp hm
      have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hbounds := (log_ratio_mem_Ioc hnR (show (0 : ℝ) < m by exact_mod_cast hm0)).mp hlog
      rw [source_left_endpoint hy hT hn, Real.exp_zero, mul_one] at hbounds
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by exact_mod_cast hbounds.2⟩, hbounds.1⟩
    · intro hm
      obtain ⟨hm, hcut⟩ := Finset.mem_filter.mp hm
      have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hnT⟩, ?_⟩
      apply (log_ratio_mem_Ioc hnR (show (0 : ℝ) < m by exact_mod_cast hm0)).mpr
      rw [source_left_endpoint hy hT hn, Real.exp_zero, mul_one]
      exact ⟨hcut, by exact_mod_cast (Finset.mem_Icc.mp hm).2⟩
  trans ∑ m ∈ (Finset.Icc 1 n).filter (fun m : ℕ => (T : ℝ) / y < m),
    rho y m * sourceLogProfile (Real.log ((n : ℝ) * y / T)) (Real.log ((m : ℝ) / n))
  · apply Finset.sum_congr
    · apply Finset.ext
      intro m
      have hh := Finset.ext_iff.mp hs m
      simpa only [Finset.mem_filter] using hh
    · intro m _
      rfl
  rw [Finset.sum_filter]
  unfold lowerSourceTotal
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [source_profile_at_log hy hT hn hm0]
  rfl
set_option maxHeartbeats 4000000 in
theorem target_profile_integral_eq_total {y : ℝ} {T n : ℕ}
    (hn : 0 < n) (hnT : n ≤ T) :
    (∫ v in Ioc 0 (Real.log ((T : ℝ) / n)), targetLogProfile (Real.log ((T : ℝ) / n)) v
      ∂finiteLogMeasure y n T) = lowerTargetTotal y T n := by
  classical
  have hT : 0 < T := hn.trans_le hnT
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [finiteLogMeasure_setIntegral _ _ _ _ measurableSet_Ioc]
  have hs : (Finset.Icc 1 T).filter (fun m : ℕ => Real.log ((m : ℝ) / n) ∈
      Ioc 0 (Real.log ((T : ℝ) / n))) = Finset.Ioc n T := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm, hlog⟩ := Finset.mem_filter.mp hm
      have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hbounds := (log_ratio_mem_Ioc hnR (show (0 : ℝ) < m by exact_mod_cast hm0)).mp hlog
      rw [Real.exp_zero, mul_one, target_right_endpoint hT hn] at hbounds
      exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩
    · intro hm
      have hbounds := Finset.mem_Ioc.mp hm
      have hm0 : 0 < m := hn.trans hbounds.1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, hbounds.2⟩, ?_⟩
      apply (log_ratio_mem_Ioc hnR (show (0 : ℝ) < m by exact_mod_cast hm0)).mpr
      rw [Real.exp_zero, mul_one, target_right_endpoint hT hn]
      exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩
  trans ∑ m ∈ Finset.Ioc n T,
    rho y m * targetLogProfile (Real.log ((T : ℝ) / n)) (Real.log ((m : ℝ) / n))
  · apply Finset.sum_congr
    · apply Finset.ext
      intro m
      have hh := Finset.ext_iff.mp hs m
      simpa only [Finset.mem_filter] using hh
    · intro m _
      rfl
  unfold lowerTargetTotal
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : 0 < m := hn.trans (Finset.mem_Ioc.mp hm).1
  rw [target_profile_at_log hT hn hm0]
  rfl
end OMA.E710
end

-- module OMA.E710.ProfileComparison
section
open MeasureTheory Set
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem profile_comparison_bounds {y W δ : ℝ} (hy : 0 < y) (hW : 0 < W)
    {n T : ℕ} (hn : 0 < n) (hnT : n ≤ T)
    (hb : 0 ≤ Real.log ((n : ℝ) * y / T))
    (hcount : ∀ v ∈ Icc (-Real.log ((n : ℝ) * y / T)) (Real.log ((T : ℝ) / n)),
      |weightedSum y ((n : ℝ) * Real.exp v) - weightedSum y n - W * v| ≤ δ * W) :
    W * (Real.log ((n : ℝ) * y / T) - 3 / 2) - 4 * δ * W ≤ lowerSourceTotal y T n ∧
      lowerTargetTotal y T n ≤ W * (Real.log ((T : ℝ) / n) + 1 / 2) + 4 * δ * W := by
  let a := Real.log ((T : ℝ) / n)
  let b := Real.log ((n : ℝ) * y / T)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < T := hn.trans_le hnT
  have ha : 0 ≤ a := by
    apply Real.log_nonneg
    exact (one_le_div hnR).mpr (by exact_mod_cast hnT)
  have hb0 : 0 ≤ b := hb
  have hab : -b ≤ a := by linarith
  let E := fun v : ℝ => weightedSum y ((n : ℝ) * Real.exp v) - weightedSum y n - W * v
  have hE : ∀ v ∈ Icc (-b) a, |E v| ≤ δ * W := hcount
  have hscdf : ∀ x ∈ Icc (-b) 0,
      |(finiteLogMeasure y n T).real (Ioc (-b) x) - W * (x - -b)| ≤ 2 * δ * W := by
    intro x hx
    have hNx : (n : ℝ) * Real.exp x ≤ T := by
      have hh : (n : ℝ) * Real.exp x ≤ n := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hx.2) hnR.le
      exact hh.trans (by exact_mod_cast hnT)
    rw [finiteLogMeasure_Ioc y hn hx.1 hNx]
    have heq : weightedSum y ((n : ℝ) * Real.exp x) - weightedSum y ((n : ℝ) * Real.exp (-b)) -
        W * (x - -b) = E x - E (-b) := by dsimp [E]; ring
    rw [heq]
    have h₁ := hE x ⟨hx.1, hx.2.trans ha⟩
    have h₂ := hE (-b) ⟨le_rfl, hab⟩
    exact (abs_sub _ _).trans (by linarith)
  have htcdf : ∀ x ∈ Icc 0 a,
      |(finiteLogMeasure y n T).real (Ioc 0 x) - W * (x - 0)| ≤ δ * W := by
    intro x hx
    have hNx : (n : ℝ) * Real.exp x ≤ T := by
      have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) hnR.le
      exact hh.trans_eq (target_right_endpoint hT hn)
    rw [finiteLogMeasure_Ioc y hn hx.1 hNx]
    simpa only [Real.exp_zero, mul_one, sub_zero] using hE x ⟨by linarith [hx.1], hx.2⟩
  have hs := profile_error_from_cumulative (by linarith : -b ≤ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) hW.le (sourceLogProfile_continuousOn b)
    (sourceLogProfile_strictMonoOn b) (fun _ hx => sourceLogProfile_bounds hx) hscdf
  have ht := profile_error_from_cumulative ha (by norm_num : (0 : ℝ) ≤ 2) hW.le
    (targetLogProfile_continuousOn a) (targetLogProfile_strictMonoOn a)
    (fun _ hx => targetLogProfile_bounds hx) htcdf
  change |(∫ v in Ioc (-Real.log ((n : ℝ) * y / T)) 0,
      sourceLogProfile (Real.log ((n : ℝ) * y / T)) v ∂finiteLogMeasure y n T) -
      W * ∫ v in (-b)..0, sourceLogProfile b v| ≤ 2 * 1 * (2 * δ * W) at hs
  rw [source_profile_integral_eq_total hy hn hnT] at hs
  change |(∫ v in Ioc 0 (Real.log ((T : ℝ) / n)),
      targetLogProfile (Real.log ((T : ℝ) / n)) v ∂finiteLogMeasure y n T) -
      W * ∫ v in 0..a, targetLogProfile a v| ≤ 2 * 2 * (δ * W) at ht
  rw [target_profile_integral_eq_total hn hnT] at ht
  have hsource : b - 3 / 2 ≤ ∫ v in (-b)..0, sourceLogProfile b v := by
    rw [sourceLogProfile_integral hb0]
    have hp := (leftParameter_spec (exp_neg_mem_unit hb0)).1.1
    nlinarith [sq_nonneg (leftParameter (Real.exp (-b)))]
  have htarget : (∫ v in 0..a, targetLogProfile a v) ≤ a + 1 / 2 := by
    rw [targetLogProfile_integral ha]
    have hp := (rightParameter_spec (exp_neg_mem_unit ha)).1
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  constructor
  · have hh := (abs_le.mp hs).1
    have hmul := mul_le_mul_of_nonneg_left hsource hW.le
    dsimp [b] at *
    linarith
  · have hh := (abs_le.mp ht).2
    have hmul := mul_le_mul_of_nonneg_left htarget hW.le
    dsimp [a] at *
    linarith
set_option maxHeartbeats 4000000 in
theorem source_total_gt_target_of_uniform_counts {y W δ : ℝ}
    (hy : 0 < y) (hW : 0 < W) {n T : ℕ} (hn : 0 < n) (hnT : n ≤ T)
    (hb : 0 ≤ Real.log ((n : ℝ) * y / T))
    (hgap : 2 + 8 * δ < Real.log ((n : ℝ) * y / T) - Real.log ((T : ℝ) / n))
    (hcount : ∀ v ∈ Icc (-Real.log ((n : ℝ) * y / T)) (Real.log ((T : ℝ) / n)),
      |weightedSum y ((n : ℝ) * Real.exp v) - weightedSum y n - W * v| ≤ δ * W) :
    lowerTargetTotal y T n < lowerSourceTotal y T n := by
  have hbds := profile_comparison_bounds hy hW hn hnT hb hcount
  have hh := mul_pos (sub_pos.mpr hgap) hW
  nlinarith [hbds.1, hbds.2]
end OMA.E710
end

-- module OMA.E710.LowerBound
section
open Filter Set
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem sum_fin_successors (g : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, g (i.val + 1)) = ∑ m ∈ Finset.Icc 1 n, g m := by
  calc
    _ = ∑ k ∈ Finset.range n, g (k + 1) := Fin.sum_univ_eq_sum_range (fun k => g (k + 1)) n
    _ = _ := by
      have hh := Finset.sum_Ico_eq_sum_range g 1 (n + 1)
      simpa only [Finset.Ico_add_one_right_eq_Icc, Nat.add_sub_cancel, Nat.add_comm] using hh.symm
set_option maxHeartbeats 4000000 in
theorem length_lt_f_of_total_gap {y : ℝ} (hy : 0 < y) {n T : ℕ} (hnT : n ≤ T)
    (hgap : lowerTargetTotal y T n < lowerSourceTotal y T n) : T - n + 1 < f n := by
  apply f_gt_of_lower_weight_gap n (T - n + 1) hy
  have he : n + (T - n + 1) - 1 = T := by omega
  have hi : Finset.Ioo n (n + (T - n + 1)) = Finset.Ioc n T := by
    ext m
    simp only [Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  rw [he, hi, sum_fin_successors]
  exact hgap
set_option maxHeartbeats 4000000 in
theorem exists_lower_parameters {κ : ℝ} (hκ : 0 < κ) (hk : κ < sharpConstant) :
    ∃ β θ δ : ℝ, 0 < β ∧ β / 2 < θ ∧ θ < 1 ∧ 0 < δ ∧
      2 + 8 * δ < Real.log (β / κ ^ 2) := by
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hks : κ * Real.exp 1 < Real.sqrt 2 := by
    exact (lt_div_iff₀ he).mp hk
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hD : κ ^ 2 * (Real.exp 1) ^ 2 < 2 := by
    nlinarith [mul_pos hκ he, Real.sqrt_nonneg (2 : ℝ)]
  let β := (κ ^ 2 * (Real.exp 1) ^ 2 + 2) / 2
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ2 : β < 2 := by dsimp [β]; linarith
  have hβD : κ ^ 2 * (Real.exp 1) ^ 2 < β := by dsimp [β]; linarith
  have hratio : Real.exp 2 < β / κ ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hκ)).mpr
    have hh : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hh]
    nlinarith [hβD]
  have hK : 2 < Real.log (β / κ ^ 2) := by
    rw [← Real.exp_lt_exp, Real.exp_log (div_pos hβ0 (sq_pos_of_pos hκ))]
    exact hratio
  refine ⟨β, (β / 2 + 1) / 2, (Real.log (β / κ ^ 2) - 2) / 16,
    hβ0, ?_, ?_, ?_, ?_⟩ <;> linarith
set_option maxHeartbeats 4000000 in
theorem endpointLength_lt_f {κ : ℝ} (hκ : 0 < κ) (hk : κ < sharpConstant) :
    ∀ᶠ n : ℕ in atTop, endpointLength κ n < f n := by
  obtain ⟨β, θ, δ, hβ, hθlo, hθhi, hδ, hδK⟩ := exists_lower_parameters hκ hk
  have hW := log_nat_tendsto_atTop.eventually (arithmeticMainWeight_bounds hβ hθlo hθhi)
  have hc := weightedSum_uniform_integer_error hβ hθlo hθhi (show (0 : ℝ) ≤ 1 by norm_num) hδ
  have hg := (window_difference_tendsto hβ hκ).eventually (eventually_gt_nhds hδK)
  have hwindows := endpoint_window_bounds hβ hκ
  have hTn := (lowerEndpoint_div_nat_tendsto hκ).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hW, hc, hg, hwindows, hTn, eventually_ge_atTop (2 : ℕ)]
    with n hWn hcn hgn hwin hTnn hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnT : n ≤ lowerEndpoint κ n := by exact_mod_cast (one_le_div hnR).mp hTnn
  have hy : 0 < β * Real.log n :=
    mul_pos hβ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hcount : ∀ v ∈ Icc (-lowerWindow β κ n) (upperWindow κ n),
      |weightedSum (β * Real.log n) ((n : ℝ) * Real.exp v) - weightedSum (β * Real.log n) n -
        arithmeticMainWeight β θ (Real.log n) * v| ≤ δ * arithmeticMainWeight β θ (Real.log n) := by
    intro v hv
    have hav : |v| ≤ Real.log (Real.log n) := by
      apply abs_le.mpr
      constructor <;> linarith [hv.1, hv.2, hwin.1.2, hwin.2.2]
    simpa only [one_mul, mul_comm] using hcn v (by simpa only [one_mul] using hav)
  have hgap := source_total_gt_target_of_uniform_counts hy hWn.1 hn0 hnT hwin.2.1 hgn hcount
  exact length_lt_f_of_total_gap hy hnT hgap
set_option maxHeartbeats 4000000 in
theorem lowerEstimate : LowerEstimate := by
  intro c hc
  by_cases hc0 : c ≤ 0
  · apply Filter.Eventually.of_forall
    intro n
    have hs : 0 ≤ scale n := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 hs).trans (Nat.cast_nonneg _)
  have hcpos : 0 < c := lt_of_not_ge hc0
  let κ := (c + sharpConstant) / 2
  have hκ : 0 < κ := by dsimp [κ]; linarith [sharpConstant_pos]
  have hk : κ < sharpConstant := by dsimp [κ]; linarith
  have hck : c < κ := by dsimp [κ]; linarith
  have hratio := (endpointLength_ratio_tendsto hκ).eventually (eventually_gt_nhds hck)
  filter_upwards [hratio, endpointLength_lt_f hκ hk, eventually_scale_pos] with n hr hn hs
  have hh : c * scale n < (endpointLength κ n : ℝ) := (lt_div_iff₀ hs).mp hr
  have hf : (endpointLength κ n : ℝ) < f n := by exact_mod_cast hn
  exact (hh.trans hf).le
end OMA.E710
end

-- module OMA.E710.ValuationWeights
section
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))
set_option maxHeartbeats 4000000 in
theorem log_factorization_sum {m : ℕ} (hm : m ≠ 0) :
    (∑ p ∈ m.factorization.support, (m.factorization p : ℝ) * Real.log (p : ℝ)) = Real.log (m : ℝ) := by
  classical
  have hprod := Nat.prod_factorization_pow_eq_self hm
  have hp (p : ℕ) (h : p ∈ m.factorization.support) : p.Prime := Nat.prime_of_mem_primeFactors h
  calc
    _ = Real.log (((∏ p ∈ m.factorization.support, p ^ m.factorization p) : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      · apply Finset.sum_congr rfl
        intro p _
        rw [Nat.cast_pow, Real.log_pow]
      · intro p h
        have hpos := (hp p h).pos
        positivity
    _ = _ := by simpa only [Finsupp.prod] using congrArg (fun n : ℕ => Real.log (n : ℝ)) hprod
set_option maxHeartbeats 4000000 in
theorem valuation_log_mass_le {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ) :
    (∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤ Real.log (m : ℝ) := by
  classical
  have he : (∑ p ∈ S ∩ m.factorization.support, (m.factorization p : ℝ) * Real.log (p : ℝ)) =
      ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hnot
    have hz : p ∉ m.factorization.support := by
      intro h
      exact hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
    rw [Finsupp.notMem_support_iff.mp hz, Nat.cast_zero, zero_mul]
  rw [← he, ← log_factorization_sum hm]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro p _ _
  exact mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p)
set_option maxHeartbeats 4000000 in
theorem factorization_mul_prime {m p q : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    (m * p).factorization q = m.factorization q + if q = p then 1 else 0 := by
  classical
  rw [Nat.factorization_mul hm hp.ne_zero, hp.factorization, Finsupp.add_apply]
  by_cases h : q = p <;> simp [h]
end OMA.E710
end

-- module OMA.E710.PrimeBins
section
open Filter
open scoped BigOperators Topology
open scoped Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def primeInterval (A B : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊B⌋₊).filter (fun p : ℕ => A < (p : ℝ))
set_option maxHeartbeats 4000000 in
theorem mem_primeInterval {A B : ℝ} (hB : 0 ≤ B) {p : ℕ} :
    p ∈ primeInterval A B ↔ p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B := by
  simp only [primeInterval, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hB]
  tauto
set_option maxHeartbeats 4000000 in
theorem primeInterval_eq_sdiff {A B : ℝ} (hA : 0 ≤ A) :
    primeInterval A B = Nat.primesLE ⌊B⌋₊ \ Nat.primesLE ⌊A⌋₊ := by
  ext p
  simp only [primeInterval, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE,
    Nat.le_floor_iff hA, not_and]
  constructor
  · rintro ⟨⟨hpB, hp⟩, hAp⟩
    exact ⟨⟨hpB, hp⟩, fun hpA _ => (not_le.mpr hAp) hpA⟩
  · rintro ⟨⟨hpB, hp⟩, hAp⟩
    exact ⟨⟨hpB, hp⟩, lt_of_not_ge (fun hpA => hAp hpA hp)⟩
set_option maxHeartbeats 4000000 in
theorem primeInterval_sum {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (g : ℕ → ℝ) :
    (∑ p ∈ primeInterval A B, g p) =
      (∑ p ∈ Nat.primesLE ⌊B⌋₊, g p) - ∑ p ∈ Nat.primesLE ⌊A⌋₊, g p := by
  rw [primeInterval_eq_sdiff hA]
  apply Finset.sum_sdiff_eq_sub
  intro p hp
  obtain ⟨hpA, hp⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hpA.trans (Nat.floor_mono hAB), hp⟩
set_option maxHeartbeats 4000000 in
theorem primeInterval_log_sum {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ primeInterval A B, Real.log (p : ℝ)) = Chebyshev.theta B - Chebyshev.theta A := by
  rw [primeInterval_sum hA hAB, Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
set_option maxHeartbeats 4000000 in
noncomputable def primeBinMass (L lo hi : ℝ) : ℝ :=
  ∑ p ∈ primeInterval (lo * L) (hi * L), Real.log (p : ℝ) / L
set_option maxHeartbeats 4000000 in
theorem primeBinMass_eq {L lo hi : ℝ} (hL : 0 < L) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) :
    primeBinMass L lo hi = (Chebyshev.theta (hi * L) - Chebyshev.theta (lo * L)) / L := by
  rw [primeBinMass, ← Finset.sum_div, primeInterval_log_sum (mul_nonneg hlo hL.le)
    (mul_le_mul_of_nonneg_right hhi hL.le)]
set_option maxHeartbeats 4000000 in
theorem primeBinMass_tendsto {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    Tendsto (fun L : ℝ => primeBinMass L lo hi) atTop (𝓝 (hi - lo)) := by
  apply (prime_bin_theta_tendsto hlo (hlo.trans_le hhi)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (primeBinMass_eq hL hlo.le hhi).symm
set_option maxHeartbeats 4000000 in
noncomputable def valuationBinMass (L lo hi : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ primeInterval (lo * L) (hi * L), (m.factorization p : ℝ) * (Real.log (p : ℝ) / L)
set_option maxHeartbeats 4000000 in
theorem valuationBinMass_nonneg {L lo hi : ℝ} (hL : 0 < L) (m : ℕ) :
    0 ≤ valuationBinMass L lo hi m := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nat_nonneg _) hL.le)
end OMA.E710
end

-- module OMA.E710.TransportCoefficients
section
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def transportDen (a m : ℝ) : ℝ := m + a * (1 + m)
set_option maxHeartbeats 4000000 in
noncomputable def transportC (a m : ℝ) : ℝ := a / transportDen a m
set_option maxHeartbeats 4000000 in
noncomputable def transportD (a m : ℝ) : ℝ := transportC a m * (1 + m)
set_option maxHeartbeats 4000000 in
theorem transportDen_pos {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) : 0 < transportDen a m := by
  unfold transportDen
  positivity
set_option maxHeartbeats 4000000 in
theorem transportDen_ge {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) : a ≤ transportDen a m := by
  unfold transportDen
  nlinarith
set_option maxHeartbeats 4000000 in
theorem transportC_bounds {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    0 < transportC a m ∧ transportC a m ≤ 1 := by
  constructor
  · exact div_pos ha (transportDen_pos ha hm)
  · exact (div_le_one (transportDen_pos ha hm)).mpr (transportDen_ge ha hm)
set_option maxHeartbeats 4000000 in
theorem transportD_identity {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    1 - transportD a m = m / transportDen a m := by
  have hd := (transportDen_pos ha hm).ne'
  unfold transportD transportC transportDen at *
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem transportD_bounds {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    0 < transportD a m ∧ transportD a m ≤ 1 := by
  constructor
  · exact mul_pos (transportC_bounds ha hm).1 (by linarith)
  · have hh := div_nonneg hm (transportDen_pos ha hm).le
    rw [← transportD_identity ha hm] at hh
    linarith
set_option maxHeartbeats 4000000 in
theorem transport_column_identity {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    m * transportC a m = a * (1 - transportD a m) := by
  rw [transportD_identity ha hm]
  unfold transportC
  ring
set_option maxHeartbeats 4000000 in
theorem transport_deficit_bound {a m : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hm : 0 ≤ m) :
    1 - transportD a m ≤ a⁻¹ * (m / (1 + 2 * m)) := by
  rw [transportD_identity ha hm]
  have hden : a * (1 + 2 * m) ≤ transportDen a m := by
    unfold transportDen
    nlinarith
  calc
    _ ≤ m / (a * (1 + 2 * m)) :=
      div_le_div_of_nonneg_left hm (by positivity) hden
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
set_option maxHeartbeats 4000000 in
theorem transportC_difference {a m n : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    transportC a m - transportC a n =
      a * (1 + a) * (n - m) / (transportDen a m * transportDen a n) := by
  have hdm := (transportDen_pos ha hm).ne'
  have hdn := (transportDen_pos ha hn).ne'
  unfold transportC
  field_simp
  unfold transportDen
  ring
set_option maxHeartbeats 4000000 in
theorem transportD_difference {a m n : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    transportD a m - transportD a n =
      a * (n - m) / (transportDen a m * transportDen a n) := by
  have hdm := (transportDen_pos ha hm).ne'
  have hdn := (transportDen_pos ha hn).ne'
  unfold transportD transportC
  field_simp
  unfold transportDen
  ring
set_option maxHeartbeats 4000000 in
theorem transport_inverse_product_bound {a m n : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    a / (transportDen a m * transportDen a n) ≤ 1 / a := by
  apply (div_le_div_iff₀ (mul_pos (transportDen_pos ha hm) (transportDen_pos ha hn)) ha).mpr
  have hp := mul_le_mul (transportDen_ge ha hm) (transportDen_ge ha hn) ha.le
    (transportDen_pos ha hm).le
  simpa only [one_mul] using hp
set_option maxHeartbeats 4000000 in
theorem transportC_lipschitz {a m n : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    |transportC a m - transportC a n| ≤ ((1 + a) / a) * |m - n| := by
  rw [transportC_difference ha hm hn, abs_div, abs_mul, abs_mul,
    abs_of_pos ha, abs_of_pos (by linarith : 0 < 1 + a),
    abs_of_pos (mul_pos (transportDen_pos ha hm) (transportDen_pos ha hn)), abs_sub_comm n m]
  have hh := mul_le_mul_of_nonneg_right (transport_inverse_product_bound ha hm hn)
    (mul_nonneg (by linarith : 0 ≤ 1 + a) (abs_nonneg (m - n)))
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  all_goals (ring)
set_option maxHeartbeats 4000000 in
theorem transportD_lipschitz {a m n : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    |transportD a m - transportD a n| ≤ a⁻¹ * |m - n| := by
  rw [transportD_difference ha hm hn, abs_div, abs_mul, abs_of_pos ha,
    abs_of_pos (mul_pos (transportDen_pos ha hm) (transportDen_pos ha hn)), abs_sub_comm n m]
  have hh := mul_le_mul_of_nonneg_right (transport_inverse_product_bound ha hm hn) (abs_nonneg (m - n))
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  all_goals (ring)
end OMA.E710
end

-- module OMA.E710.UpperPenalty
section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def upperPenalty (v : ℝ) : ℝ :=
  (max (Real.sqrt 2 - Real.sqrt v) 0) ^ 2 / (4 * v)
set_option maxHeartbeats 4000000 in
noncomputable def penaltyPrimitive (v : ℝ) : ℝ :=
  Real.log v / 2 - Real.sqrt 2 * Real.sqrt v + v / 4
set_option maxHeartbeats 4000000 in
theorem upperPenalty_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ upperPenalty v := by
  unfold upperPenalty
  positivity
set_option maxHeartbeats 4000000 in
theorem upperPenalty_continuousOn : ContinuousOn upperPenalty (Ioi 0) := by
  intro v hv
  have hne : (4 : ℝ) * v ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hv)
  exact (((continuous_const.sub Real.continuous_sqrt).max continuous_const).pow 2).continuousAt
    |>.div (continuous_const.mul continuous_id).continuousAt hne |>.continuousWithinAt
set_option maxHeartbeats 4000000 in
theorem upperPenalty_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable upperPenalty volume a b := by
  apply (upperPenalty_continuousOn.mono ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  intro v hv
  exact lt_of_lt_of_le ha hv.1
set_option maxHeartbeats 4000000 in
theorem upperPenalty_zero {v : ℝ} (hv : 2 ≤ v) : upperPenalty v = 0 := by
  unfold upperPenalty
  rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt hv))]
  simp
set_option maxHeartbeats 4000000 in
theorem upperPenalty_explicit {v : ℝ} (hv : 0 < v) (hv2 : v ≤ 2) :
    upperPenalty v = 1 / (2 * v) - Real.sqrt 2 / (2 * Real.sqrt v) + 1 / 4 := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hvv := Real.sq_sqrt hv.le
  have h22 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold upperPenalty
  rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt hv2))]
  field_simp
  nlinarith
set_option maxHeartbeats 4000000 in
theorem penaltyPrimitive_deriv {v : ℝ} (hv : 0 < v) (hv2 : v ≤ 2) :
    HasDerivAt penaltyPrimitive (upperPenalty v) v := by
  have hd := (((Real.hasDerivAt_log hv.ne').div_const 2).sub
    ((Real.hasDerivAt_sqrt hv.ne').const_mul (Real.sqrt 2))).add
      ((hasDerivAt_id v).div_const 4)
  convert hd using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · rfl
  · rw [upperPenalty_explicit hv hv2]
    simp only [one_div]
    ring
set_option maxHeartbeats 4000000 in
theorem upperPenalty_integral_to_two {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    (∫ v in a..2, upperPenalty v) =
      Real.log (2 / a) / 2 - 3 / 2 + Real.sqrt 2 * Real.sqrt a - a / 4 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => penaltyPrimitive_deriv
      (ha.trans_le ((uIcc_of_le ha2) ▸ hv).1) ((uIcc_of_le ha2) ▸ hv).2)
    (upperPenalty_integrable ha ha2)
  rw [he]
  unfold penaltyPrimitive
  rw [Real.log_div (by norm_num) ha.ne']
  have h22 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith
set_option maxHeartbeats 4000000 in
theorem upperPenalty_integral {a b : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hb : 2 ≤ b) :
    (∫ v in a..b, upperPenalty v) =
      Real.log (2 / a) / 2 - 3 / 2 + Real.sqrt 2 * Real.sqrt a - a / 4 := by
  have hz : (∫ v in (2 : ℝ)..b, upperPenalty v) = 0 := by
    calc
      _ = ∫ _ in (2 : ℝ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hb] at hv
        exact upperPenalty_zero hv.1
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (upperPenalty_integrable ha ha2)
    (upperPenalty_integrable (by norm_num) hb), hz, add_zero]
  exact upperPenalty_integral_to_two ha ha2
set_option maxHeartbeats 4000000 in
theorem constant_density_penalty {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hab : a ≤ b) :
    (m / (1 + 2 * m)) * Real.log (b / a) ≤
      (m / 2) * (b - a) + ∫ v in a..b, upperPenalty v := by
  have hf : IntervalIntegrable (fun v : ℝ => (m / (1 + 2 * m)) * (1 / v)) volume a b := by
    apply (ContinuousOn.mul continuousOn_const ?_).intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id (fun v hv => (ha.trans_le hv.1).ne')
  have hg : IntervalIntegrable (fun v : ℝ => m / 2 + upperPenalty v) volume a b :=
    intervalIntegrable_const.add (upperPenalty_integrable ha hab)
  have hh := intervalIntegral.integral_mono_on hab hf hg (fun v hv => by
    have hv0 := ha.trans_le hv.1
    simpa only [upperPenalty, div_mul_div_comm, mul_one] using envelope_pointwise_bound hm hv0)
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans_le hab),
    intervalIntegral.integral_add (f := fun _ : ℝ => m / 2) (g := upperPenalty)
      intervalIntegrable_const (upperPenalty_integrable ha hab),
    intervalIntegral.integral_const] at hh
  simpa only [smul_eq_mul, mul_comm (b - a) (m / 2)] using hh
end OMA.E710
end

-- module OMA.E710.TentKernel
section
open Set MeasureTheory
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def tentKernel (w t : ℝ) : ℝ := max (w - |t|) 0 / w ^ 2
set_option maxHeartbeats 4000000 in
theorem tentKernel_continuous (w : ℝ) : Continuous (tentKernel w) :=
  ((continuous_const.sub continuous_abs).max continuous_const).div_const _
set_option maxHeartbeats 4000000 in
theorem tentKernel_nonneg (w t : ℝ) : 0 ≤ tentKernel w t :=
  div_nonneg (le_max_right _ _) (sq_nonneg w)
set_option maxHeartbeats 4000000 in
theorem tentKernel_pos_iff {w t : ℝ} (hw : 0 < w) : 0 < tentKernel w t ↔ |t| < w := by
  unfold tentKernel
  rw [lt_div_iff₀ (sq_pos_of_pos hw)]
  simp only [zero_mul, lt_max_iff, lt_self_iff_false, or_false, sub_pos]
set_option maxHeartbeats 4000000 in
theorem tentKernel_bound {w : ℝ} (hw : 0 < w) (t : ℝ) : tentKernel w t ≤ 1 / w := by
  unfold tentKernel
  apply (div_le_iff₀ (sq_pos_of_pos hw)).mpr
  have hh : max (w - |t|) 0 ≤ w := max_le (by linarith [abs_nonneg t]) hw.le
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  field_simp
set_option maxHeartbeats 4000000 in
theorem tentKernel_lipschitz {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    |tentKernel w x - tentKernel w y| ≤ |x - y| / w ^ 2 := by
  unfold tentKernel
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hw)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg w)
  have hm := abs_max_sub_max_le_abs (w - |x|) (w - |y|) 0
  have he : |(w - |x|) - (w - |y|)| = abs (abs x - abs y) := by
    rw [show (w - |x|) - (w - |y|) = -( |x| - |y|) by ring, abs_neg]
  exact (hm.trans_eq he).trans (abs_abs_sub_abs_le_abs_sub x y)
set_option maxHeartbeats 4000000 in
theorem tentKernel_support {w : ℝ} (hw : 0 < w) : Function.support (tentKernel w) ⊆ Ioc (-w) w := by
  intro t ht
  have hp : 0 < tentKernel w t := lt_of_le_of_ne (tentKernel_nonneg w t) (Ne.symm ht)
  have hh := abs_lt.mp ((tentKernel_pos_iff hw).mp hp)
  exact ⟨hh.1, hh.2.le⟩
set_option maxHeartbeats 4000000 in
theorem tentKernel_hasCompactSupport {w : ℝ} (hw : 0 < w) : HasCompactSupport (tentKernel w) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((tentKernel_support hw).trans Ioc_subset_Icc_self)
set_option maxHeartbeats 4000000 in
theorem tentKernel_integrable {w : ℝ} (hw : 0 < w) : Integrable (tentKernel w) :=
  (tentKernel_continuous w).integrable_of_hasCompactSupport (tentKernel_hasCompactSupport hw)
set_option maxHeartbeats 4000000 in
theorem tentKernel_left_integral {w : ℝ} (hw : 0 < w) :
    (∫ t in (-w)..0, tentKernel w t) = 1 / 2 := by
  have he : (∫ t in (-w)..0, tentKernel w t) = ∫ t in (-w)..0, (w + t) / w ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -w ≤ (0 : ℝ))] at ht
    unfold tentKernel
    rw [abs_of_nonpos ht.2, sub_neg_eq_add, max_eq_left (by linarith [ht.1])]
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_add (f := fun _ : ℝ => w) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem tentKernel_right_integral {w : ℝ} (hw : 0 < w) :
    (∫ t in 0..w, tentKernel w t) = 1 / 2 := by
  have he : (∫ t in 0..w, tentKernel w t) = ∫ t in 0..w, (w - t) / w ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hw.le] at ht
    unfold tentKernel
    rw [abs_of_nonneg ht.1, max_eq_left (by linarith [ht.2])]
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f := fun _ : ℝ => w) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem tentKernel_integral {w : ℝ} (hw : 0 < w) : (∫ t, tentKernel w t) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (tentKernel_support hw),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((tentKernel_continuous w).intervalIntegrable (-w) 0)
      ((tentKernel_continuous w).intervalIntegrable 0 w),
    tentKernel_left_integral hw, tentKernel_right_integral hw]
  norm_num
set_option maxHeartbeats 4000000 in
theorem tentKernel_integral_cover {w a b : ℝ} (hw : 0 < w) (ha : a ≤ -w) (hb : w ≤ b) :
    (∫ t in a..b, tentKernel w t) = 1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    ((tentKernel_support hw).trans (Ioc_subset_Ioc ha hb)), tentKernel_integral hw]
set_option maxHeartbeats 4000000 in
theorem tentKernel_integral_le_one {w a b : ℝ} (hw : 0 < w) (hab : a ≤ b) :
    (∫ t in a..b, tentKernel w t) ≤ 1 := by
  rw [intervalIntegral.integral_of_le hab, ← tentKernel_integral hw]
  exact integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall (tentKernel_nonneg w)) (tentKernel_integrable hw)
end OMA.E710
end

-- module OMA.E710.AffineTransport
section
open MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem affine_kernel_integral (w lo hi d c : ℝ) :
    (∫ x in lo..hi, d * tentKernel w (d * x + c)) =
      ∫ t in (d * lo + c)..(d * hi + c), tentKernel w t := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul] using
    intervalIntegral.smul_integral_comp_mul_add (tentKernel w) (a := lo) (b := hi) d c
set_option maxHeartbeats 4000000 in
theorem affine_row_integral (w σ σ₀ S₀ S₁ d lo hi : ℝ)
    (hS : S₀ - S₁ = d * (hi - lo)) :
    (∫ x in lo..hi, d * tentKernel w (σ - σ₀ - S₀ + d * (x - lo))) =
      ∫ t in (σ - σ₀ - S₀)..(σ - σ₀ - S₁), tentKernel w t := by
  have hp (x : ℝ) : σ - σ₀ - S₀ + d * (x - lo) = d * x + (σ - σ₀ - S₀ - d * lo) := by ring
  simp_rw [hp]
  rw [affine_kernel_integral]
  congr 1 <;> linarith [hS]
set_option maxHeartbeats 4000000 in
theorem affine_column_integral (w θ σ₀ S₀ S₁ d a m c lo hi : ℝ)
    (hS : S₀ - S₁ = d * (hi - lo)) (hmc : m * c = a * (1 - d)) :
    (∫ x in lo..hi, (m * c) * tentKernel w (θ - x - σ₀ - S₀ + d * (x - lo))) =
      a * ∫ t in (θ - hi - σ₀ - S₁)..(θ - lo - σ₀ - S₀), tentKernel w t := by
  have hp (x : ℝ) : θ - x - σ₀ - S₀ + d * (x - lo) =
      (d - 1) * x + (θ - σ₀ - S₀ - d * lo) := by ring
  simp_rw [hp]
  have hmcf : m * c = -a * (d - 1) := by rw [hmc]; ring
  rw [hmcf]
  have he (x : ℝ) : (-a * (d - 1)) * tentKernel w ((d - 1) * x + (θ - σ₀ - S₀ - d * lo)) =
      -a * ((d - 1) * tentKernel w ((d - 1) * x + (θ - σ₀ - S₀ - d * lo))) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, affine_kernel_integral]
  have h₀ : (d - 1) * lo + (θ - σ₀ - S₀ - d * lo) = θ - lo - σ₀ - S₀ := by ring
  have h₁ : (d - 1) * hi + (θ - σ₀ - S₀ - d * lo) = θ - hi - σ₀ - S₁ := by linarith [hS]
  rw [h₀, h₁, intervalIntegral.integral_symm (a := θ - hi - σ₀ - S₁) (b := θ - lo - σ₀ - S₀)]
  ring
set_option maxHeartbeats 4000000 in
theorem reverse_integral_telescope (f : ℝ → ℝ) (hf : Continuous f) (p : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∫ x in p (i + 1)..p i, f x) = ∫ x in p N..p 0, f x := by
  calc
    _ = ∑ i ∈ Finset.range N, -(∫ x in p i..p (i + 1), f x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact intervalIntegral.integral_symm _ _
    _ = -(∑ i ∈ Finset.range N, ∫ x in p i..p (i + 1), f x) := Finset.sum_neg_distrib _
    _ = -(∫ x in p 0..p N, f x) := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf.intervalIntegrable _ _)]
    _ = _ := (intervalIntegral.integral_symm _ _).symm
end OMA.E710
end

-- module OMA.E710.FiniteTransportBudget
section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def transportPrefix (ω d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, d i * (ω (i + 1) - ω i)
set_option maxHeartbeats 4000000 in
noncomputable def transportTail (ω d : ℕ → ℝ) (N k : ℕ) : ℝ :=
  transportPrefix ω d N - transportPrefix ω d k
set_option maxHeartbeats 4000000 in
theorem transportTail_step (ω d : ℕ → ℝ) (N i : ℕ) :
    transportTail ω d N i - transportTail ω d N (i + 1) = d i * (ω (i + 1) - ω i) := by
  simp only [transportTail, transportPrefix, Finset.sum_range_succ]
  ring
set_option maxHeartbeats 4000000 in
theorem transportTail_last (ω d : ℕ → ℝ) (N : ℕ) : transportTail ω d N N = 0 := by
  simp [transportTail]
set_option maxHeartbeats 4000000 in
theorem transportTail_first (ω d : ℕ → ℝ) (N : ℕ) :
    transportTail ω d N 0 = ∑ i ∈ Finset.range N, d i * (ω (i + 1) - ω i) := by
  simp [transportTail, transportPrefix]
set_option maxHeartbeats 4000000 in
theorem finite_density_penalty (v m : ℕ → ℝ) (N : ℕ)
    (hv : ∀ i ≤ N, 0 < v i) (hstep : ∀ i < N, v i ≤ v (i + 1))
    (hm : ∀ i < N, 0 ≤ m i) :
    (∑ i ∈ Finset.range N, (m i / (1 + 2 * m i)) * Real.log (v (i + 1) / v i)) ≤
      (∑ i ∈ Finset.range N, m i * (v (i + 1) - v i)) / 2 +
        ∫ x in v 0..v N, upperPenalty x := by
  have hint (i : ℕ) (hi : i < N) := upperPenalty_integrable (hv i (by omega)) (hstep i hi)
  have ht := intervalIntegral.sum_integral_adjacent_intervals
    (fun i hi => hint i hi)
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((m i / 2) * (v (i + 1) - v i) +
        ∫ x in v i..v (i + 1), upperPenalty x) := by
      apply Finset.sum_le_sum
      intro i hi
      exact constant_density_penalty (hm i (Finset.mem_range.mp hi))
        (hv i (by have := Finset.mem_range.mp hi; omega)) (hstep i (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_add_distrib, ht, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
set_option maxHeartbeats 4000000 in
theorem finite_transport_deficit (a : ℝ) (v m : ℕ → ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hv : ∀ i ≤ N, 0 < v i) (hstep : ∀ i < N, v i ≤ v (i + 1))
    (hm : ∀ i < N, 0 ≤ m i) :
    (∑ i ∈ Finset.range N, (1 - transportD a (m i)) * Real.log (v (i + 1) / v i)) ≤
      a⁻¹ * ((∑ i ∈ Finset.range N, m i * (v (i + 1) - v i)) / 2 +
        ∫ x in v 0..v N, upperPenalty x) := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, a⁻¹ * ((m i / (1 + 2 * m i)) * Real.log (v (i + 1) / v i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN := Finset.mem_range.mp hi
      have hl : 0 ≤ Real.log (v (i + 1) / v i) :=
        Real.log_nonneg ((one_le_div (hv i (by omega))).mpr (hstep i hiN))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (transport_deficit_bound ha ha1 (hm i hiN)) hl
    _ = a⁻¹ * (∑ i ∈ Finset.range N, (m i / (1 + 2 * m i)) * Real.log (v (i + 1) / v i)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_density_penalty v m N hv hstep hm) (inv_nonneg.mpr ha.le)
set_option maxHeartbeats 4000000 in
theorem finite_transport_budget (a B : ℝ) (v m : ℕ → ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hv : ∀ i ≤ N, 0 < v i) (hstep : ∀ i < N, v i ≤ v (i + 1))
    (hm : ∀ i < N, 0 ≤ m i) (hlo : v 0 ≤ 2) (hhi : 2 ≤ v N)
    (hbudget : (∑ i ∈ Finset.range N, m i * (v (i + 1) - v i)) ≤ B) :
    (∑ i ∈ Finset.range N, (1 - transportD a (m i)) * Real.log (v (i + 1) / v i)) ≤
      a⁻¹ * (B / 2 + Real.log (2 / v 0) / 2 - 3 / 2 +
        Real.sqrt 2 * Real.sqrt (v 0) - v 0 / 4) := by
  have hh := finite_transport_deficit a v m N ha ha1 hv hstep hm
  rw [upperPenalty_integral (hv 0 (Nat.zero_le _)) hlo hhi] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
  linarith
end OMA.E710
end

-- module OMA.E710.LogTransport
section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def binKernel (w σ₀ S d c lo v σ : ℝ) : ℝ :=
  (c / v) * tentKernel w (σ - σ₀ - S + d * (Real.log v - Real.log lo))
set_option maxHeartbeats 4000000 in
theorem binKernel_nonneg {w σ₀ S d c lo v σ : ℝ} (hc : 0 ≤ c) (hv : 0 < v) :
    0 ≤ binKernel w σ₀ S d c lo v σ :=
  mul_nonneg (div_nonneg hc hv.le) (tentKernel_nonneg _ _)
set_option maxHeartbeats 4000000 in
theorem binKernel_continuousOn (w σ₀ S d c lo σ : ℝ) :
    ContinuousOn (fun v => binKernel w σ₀ S d c lo v σ) (Ioi 0) := by
  intro v hv
  have hl : ContinuousAt Real.log v := Real.continuousAt_log hv.ne'
  have hd : ContinuousAt (fun x : ℝ => c / x) v := continuousAt_const.div continuousAt_id hv.ne'
  apply (hd.mul ((tentKernel_continuous w).continuousAt.comp
    (continuousAt_const.add (continuousAt_const.mul (hl.sub continuousAt_const))))).continuousWithinAt
set_option maxHeartbeats 4000000 in
theorem log_substitution {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ v in lo..hi, F (Real.log v) / v) = ∫ x in Real.log lo..Real.log hi, F x := by
  have hd : ∀ v ∈ uIcc lo hi, HasDerivAt Real.log v⁻¹ v := by
    rw [uIcc_of_le hhi]
    intro v hv
    exact Real.hasDerivAt_log (hlo.trans_le hv.1).ne'
  have hc : ContinuousOn (fun v : ℝ => v⁻¹) (uIcc lo hi) := by
    rw [uIcc_of_le hhi]
    exact continuousOn_id.inv₀ (fun v hv => (hlo.trans_le hv.1).ne')
  simpa only [Function.comp_apply, div_eq_mul_inv] using
    intervalIntegral.integral_comp_mul_deriv hd hc hF
set_option maxHeartbeats 4000000 in
theorem binKernel_row_integral {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (w σ₀ S₀ S₁ d c m σ : ℝ) (hd : c * (1 + m) = d)
    (hS : S₀ - S₁ = d * (Real.log hi - Real.log lo)) :
    (∫ v in lo..hi, (1 + m) * binKernel w σ₀ S₀ d c lo v σ) =
      ∫ t in (σ - σ₀ - S₀)..(σ - σ₀ - S₁), tentKernel w t := by
  let F := fun x : ℝ => d * tentKernel w (σ - σ₀ - S₀ + d * (x - Real.log lo))
  have he : (∫ v in lo..hi, (1 + m) * binKernel w σ₀ S₀ d c lo v σ) =
      ∫ v in lo..hi, F (Real.log v) / v := by
    apply intervalIntegral.integral_congr
    intro v _
    dsimp [binKernel, F]
    rw [← hd]
    ring
  rw [he, log_substitution hlo hhi F (by have := tentKernel_continuous w; dsimp [F]; fun_prop)]
  exact affine_row_integral _ _ _ _ _ _ _ _ hS
set_option maxHeartbeats 4000000 in
theorem binKernel_column_integral {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (w σ₀ S₀ S₁ d c m a θ : ℝ) (hmc : m * c = a * (1 - d))
    (hS : S₀ - S₁ = d * (Real.log hi - Real.log lo)) :
    (∫ v in lo..hi, m * binKernel w σ₀ S₀ d c lo v (θ - Real.log v)) =
      a * ∫ t in (θ - Real.log hi - σ₀ - S₁)..(θ - Real.log lo - σ₀ - S₀), tentKernel w t := by
  let F := fun x : ℝ => (m * c) * tentKernel w (θ - x - σ₀ - S₀ + d * (x - Real.log lo))
  have he : (∫ v in lo..hi, m * binKernel w σ₀ S₀ d c lo v (θ - Real.log v)) =
      ∫ v in lo..hi, F (Real.log v) / v := by
    apply intervalIntegral.integral_congr
    intro v _
    dsimp [binKernel, F]
    ring
  rw [he, log_substitution hlo hhi F (by have := tentKernel_continuous w; dsimp [F]; fun_prop)]
  exact affine_column_integral _ _ _ _ _ _ _ _ _ _ _ hS hmc
end OMA.E710
end

-- module OMA.E710.BinQuadrature
section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem finite_weighted_oscillation {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (z ε : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (he : ∀ i ∈ S, |f i - z| ≤ ε) :
    |(∑ i ∈ S, w i * f i) - (∑ i ∈ S, w i) * z| ≤ ε * (∑ i ∈ S, w i) := by
  have hh : (∑ i ∈ S, w i * f i) - (∑ i ∈ S, w i) * z =
      ∑ i ∈ S, w i * (f i - z) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hh, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi), mul_comm ε]
  exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
set_option maxHeartbeats 4000000 in
theorem interval_oscillation {g : ℝ → ℝ} {lo hi ε : ℝ} (hh : lo ≤ hi)
    (hg : ContinuousOn g (Icc lo hi)) (he : ∀ x ∈ Icc lo hi, |g x - g lo| ≤ ε) :
    |(∫ x in lo..hi, g x) - (hi - lo) * g lo| ≤ ε * (hi - lo) := by
  have hgi : IntervalIntegrable g volume lo hi := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hh] using hg
  calc
    _ = |∫ x in lo..hi, g x - g lo| := by
      rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
    _ ≤ _ := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo) (b := hi)
        (f := fun x => g x - g lo) (C := ε) (fun x hx => by
          rw [uIoc_of_le hh] at hx
          simpa only [Real.norm_eq_abs] using he x ⟨hx.1.le, hx.2⟩)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hh)] using hb
set_option maxHeartbeats 4000000 in
theorem finite_bin_quadrature {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (g : ℝ → ℝ) (lo hi q ε : ℝ) (hh : lo ≤ hi) (hq : 0 ≤ q)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, x i ∈ Icc lo hi)
    (hg : ContinuousOn g (Icc lo hi)) (he : ∀ z ∈ Icc lo hi, |g z - g lo| ≤ ε) :
    |(∑ i ∈ S, w i * g (x i)) - q * ∫ z in lo..hi, g z| ≤
      ε * ((∑ i ∈ S, w i) + q * (hi - lo)) +
        |(∑ i ∈ S, w i) - q * (hi - lo)| * |g lo| := by
  let M := ∑ i ∈ S, w i
  let I := ∫ z in lo..hi, g z
  have hd := finite_weighted_oscillation S w (fun i => g (x i)) (g lo) ε hw
    (fun i hi => he _ (hx i hi))
  have hc := interval_oscillation hh hg he
  have heq : (∑ i ∈ S, w i * g (x i)) - q * I =
      ((∑ i ∈ S, w i * g (x i)) - M * g lo) +
      (M - q * (hi - lo)) * g lo - q * (I - (hi - lo) * g lo) := by ring
  change |(∑ i ∈ S, w i * g (x i)) - q * I| ≤ _
  rw [heq]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hq]
  have hc' := mul_le_mul_of_nonneg_left hc hq
  dsimp only [M, I] at *
  nlinarith
end OMA.E710
end

-- module OMA.E710.KernelOscillation
section
open Set
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem log_sub_bounds {l lo v : ℝ} (hl : 0 < l) (hlo : l ≤ lo) (hv : lo ≤ v) :
    0 ≤ Real.log v - Real.log lo ∧ Real.log v - Real.log lo ≤ (v - lo) / l := by
  have hlo0 := hl.trans_le hlo
  have hv0 := hlo0.trans_le hv
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hlo0 hv)
  · have hh := Real.log_le_sub_one_of_pos (div_pos hv0 hlo0)
    rw [Real.log_div hv0.ne' hlo0.ne'] at hh
    have he : v / lo - 1 = (v - lo) / lo := by field_simp
    rw [he] at hh
    exact hh.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hl hlo)
set_option maxHeartbeats 4000000 in
noncomputable def kernelOscillationConstant (l w : ℝ) : ℝ :=
  (1 / l) * (1 / l / w ^ 2) + (1 / l ^ 2) * (1 / w)
set_option maxHeartbeats 4000000 in
theorem kernelOscillationConstant_nonneg {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    0 ≤ kernelOscillationConstant l w := by unfold kernelOscillationConstant; positivity
set_option maxHeartbeats 4000000 in
theorem log_kernel_oscillation {l lo v w r c z : ℝ}
    (hl : 0 < l) (hlo : l ≤ lo) (hv : lo ≤ v) (hw : 0 < w)
    (hr : |r| ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    |(c / v) * tentKernel w (z + r * (Real.log v - Real.log lo)) -
      (c / lo) * tentKernel w z| ≤ kernelOscillationConstant l w * (v - lo) := by
  have hlo0 := hl.trans_le hlo
  have hv0 := hlo0.trans_le hv
  have hd : 0 ≤ v - lo := sub_nonneg.mpr hv
  have hcv : 0 ≤ c / v := div_nonneg hc hv0.le
  have hcl : c / v ≤ 1 / l := (div_le_div_iff₀ hv0 hl).mpr (by nlinarith)
  have hlog := log_sub_bounds hl hlo hv
  have harg : |(z + r * (Real.log v - Real.log lo)) - z| ≤ (v - lo) / l := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hlog.1]
    exact (mul_le_mul_of_nonneg_right hr hlog.1).trans (by simpa only [one_mul] using hlog.2)
  have hk : |tentKernel w (z + r * (Real.log v - Real.log lo)) - tentKernel w z| ≤
      (v - lo) / l / w ^ 2 :=
    (tentKernel_lipschitz hw _ _).trans (div_le_div_of_nonneg_right harg (sq_nonneg w))
  have hic : |c / v - c / lo| ≤ (v - lo) / l ^ 2 := by
    have horder : c / v ≤ c / lo := div_le_div_of_nonneg_left hc hlo0 hv
    rw [abs_of_nonpos (sub_nonpos.mpr horder)]
    have he : -(c / v - c / lo) = c * (v - lo) / (v * lo) := by field_simp; ring
    rw [he]
    apply (div_le_div_iff₀ (mul_pos hv0 hlo0) (sq_pos_of_pos hl)).mpr
    have hp : l ^ 2 ≤ v * lo := by nlinarith [mul_nonneg (sub_nonneg.mpr (hlo.trans hv)) (sub_nonneg.mpr hlo)]
    have hc' : c * (v - lo) ≤ v - lo := by nlinarith
    exact (mul_le_mul_of_nonneg_right hc' (sq_nonneg l)).trans
      (mul_le_mul_of_nonneg_left hp hd)
  calc
    _ ≤ |(c / v) * tentKernel w (z + r * (Real.log v - Real.log lo)) -
        (c / v) * tentKernel w z| + |(c / v) * tentKernel w z - (c / lo) * tentKernel w z| :=
      abs_sub_le _ _ _
    _ = (c / v) * |tentKernel w (z + r * (Real.log v - Real.log lo)) - tentKernel w z| +
        |c / v - c / lo| * tentKernel w z := by
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hcv,
        abs_of_nonneg (tentKernel_nonneg w z)]
    _ ≤ (1 / l) * ((v - lo) / l / w ^ 2) + ((v - lo) / l ^ 2) * (1 / w) := add_le_add (mul_le_mul hcl hk (abs_nonneg _) (by positivity))
        (mul_le_mul hic (tentKernel_bound hw z) (tentKernel_nonneg _ _) (by positivity))
    _ = _ := by unfold kernelOscillationConstant; ring
set_option maxHeartbeats 4000000 in
theorem binKernel_row_oscillation {l lo hi v w σ₀ S d c σ : ℝ}
    (hl : 0 < l) (hlo : l ≤ lo) (hv : v ∈ Icc lo hi) (hw : 0 < w)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    |binKernel w σ₀ S d c lo v σ - binKernel w σ₀ S d c lo lo σ| ≤
      kernelOscillationConstant l w * (hi - lo) := by
  have hh := log_kernel_oscillation hl hlo hv.1 hw (by rwa [abs_of_nonneg hd]) hc hc1
    (z := σ - σ₀ - S)
  simp only [binKernel, sub_self, mul_zero, add_zero] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (kernelOscillationConstant_nonneg hl hw))
set_option maxHeartbeats 4000000 in
theorem binKernel_column_oscillation {l lo hi v w σ₀ S d c θ : ℝ}
    (hl : 0 < l) (hlo : l ≤ lo) (hv : v ∈ Icc lo hi) (hw : 0 < w)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    |binKernel w σ₀ S d c lo v (θ - Real.log v) -
      binKernel w σ₀ S d c lo lo (θ - Real.log lo)| ≤
        kernelOscillationConstant l w * (hi - lo) := by
  have hr : |d - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := log_kernel_oscillation hl hlo hv.1 hw hr hc hc1 (z := θ - Real.log lo - σ₀ - S)
  have he : θ - Real.log lo - σ₀ - S + (d - 1) * (Real.log v - Real.log lo) =
      θ - Real.log v - σ₀ - S + d * (Real.log v - Real.log lo) := by ring
  rw [he] at hh
  simp only [binKernel, sub_self, mul_zero, add_zero] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (kernelOscillationConstant_nonneg hl hw))
end OMA.E710
end

-- module OMA.E710.HistogramTransport
section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def histogramTail (a : ℝ) (v m : ℕ → ℝ) (N i : ℕ) : ℝ :=
  transportTail (fun k => Real.log (v k)) (fun k => transportD a (m k)) N i
set_option maxHeartbeats 4000000 in
noncomputable def histogramKernel (w a σ₀ : ℝ) (v m : ℕ → ℝ) (N i : ℕ) (x σ : ℝ) : ℝ :=
  binKernel w σ₀ (histogramTail a v m N i) (transportD a (m i)) (transportC a (m i)) (v i) x σ
set_option maxHeartbeats 4000000 in
theorem histogramTail_step (a : ℝ) (v m : ℕ → ℝ) (N i : ℕ) :
    histogramTail a v m N i - histogramTail a v m N (i + 1) =
      transportD a (m i) * (Real.log (v (i + 1)) - Real.log (v i)) :=
  transportTail_step _ _ _ _
set_option maxHeartbeats 4000000 in
theorem histogramTail_last (a : ℝ) (v m : ℕ → ℝ) (N : ℕ) : histogramTail a v m N N = 0 :=
  transportTail_last _ _ _
set_option maxHeartbeats 4000000 in
theorem histogram_endpoint_monotone {a : ℝ} (ha : 0 < a) (v m : ℕ → ℝ) (N : ℕ)
    (hv : ∀ i, 0 < v i) (hvmono : Monotone v) (hm : ∀ i, 0 ≤ m i) :
    Monotone (fun i => Real.log (v i) + histogramTail a v m N i) := by
  apply monotone_nat_of_le_succ
  intro i
  have hS := histogramTail_step a v m N i
  have hd := (transportD_bounds ha (hm i)).2
  have hlog : 0 ≤ Real.log (v (i + 1)) - Real.log (v i) :=
    sub_nonneg.mpr (Real.log_le_log (hv i) (hvmono (by omega)))
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) hlog]
set_option maxHeartbeats 4000000 in
theorem histogramKernel_nonneg {w a σ₀ : ℝ} (ha : 0 < a) (v m : ℕ → ℝ)
    (N i : ℕ) {x : ℝ} (hx : 0 < x) (σ : ℝ) (hm : 0 ≤ m i) :
    0 ≤ histogramKernel w a σ₀ v m N i x σ :=
  binKernel_nonneg (transportC_bounds ha hm).1.le hx
set_option maxHeartbeats 4000000 in
theorem histogram_row_identity (w a σ₀ σ : ℝ) (v m : ℕ → ℝ)
    (N : ℕ) (hv : ∀ i, 0 < v i) (hvmono : Monotone v) :
    (∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
      (1 + m i) * histogramKernel w a σ₀ v m N i x σ) =
      ∫ t in (σ - σ₀ - histogramTail a v m N 0)..(σ - σ₀), tentKernel w t := by
  have he : (∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
      (1 + m i) * histogramKernel w a σ₀ v m N i x σ) =
      ∑ i ∈ Finset.range N, ∫ t in (σ - σ₀ - histogramTail a v m N i)..
        (σ - σ₀ - histogramTail a v m N (i + 1)), tentKernel w t := by
    apply Finset.sum_congr rfl
    intro i _
    exact binKernel_row_integral (hv i) (hvmono (by omega)) _ _ _ _ _ _ _ _ rfl
      (histogramTail_step a v m N i)
  rw [he, intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => (tentKernel_continuous w).intervalIntegrable _ _), histogramTail_last, sub_zero]
set_option maxHeartbeats 4000000 in
theorem histogram_row_capacity {w a : ℝ} (hw : 0 < w) (σ₀ σ : ℝ)
    (v m : ℕ → ℝ) (N : ℕ) (hv : ∀ i, 0 < v i) (hvmono : Monotone v)
    (hlo : σ₀ + w ≤ σ) (hhi : σ ≤ σ₀ + histogramTail a v m N 0 - w) :
    (∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
      (1 + m i) * histogramKernel w a σ₀ v m N i x σ) = 1 := by
  rw [histogram_row_identity w a σ₀ σ v m N hv hvmono]
  exact tentKernel_integral_cover hw (by linarith) (by linarith)
set_option maxHeartbeats 4000000 in
theorem histogram_column_identity (w a σ₀ θ : ℝ) (v m : ℕ → ℝ) (N : ℕ)
    (ha : 0 < a) (hv : ∀ i, 0 < v i) (hvmono : Monotone v) (hm : ∀ i, 0 ≤ m i) :
    (∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
      m i * histogramKernel w a σ₀ v m N i x (θ - Real.log x)) =
      a * ∫ t in (θ - Real.log (v N) - σ₀)..
        (θ - Real.log (v 0) - σ₀ - histogramTail a v m N 0), tentKernel w t := by
  have he : (∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
      m i * histogramKernel w a σ₀ v m N i x (θ - Real.log x)) =
      a * ∑ i ∈ Finset.range N, ∫ t in
        (θ - Real.log (v (i + 1)) - σ₀ - histogramTail a v m N (i + 1))..
        (θ - Real.log (v i) - σ₀ - histogramTail a v m N i), tentKernel w t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact binKernel_column_integral (hv i) (hvmono (by omega)) _ _ _ _ _ _ _ _ _
      (transport_column_identity ha (hm i)) (histogramTail_step a v m N i)
  rw [he]
  have ht := reverse_integral_telescope _ (tentKernel_continuous w)
    (fun i => θ - Real.log (v i) - σ₀ - histogramTail a v m N i) N
  rw [ht, histogramTail_last, sub_zero]
set_option maxHeartbeats 4000000 in
theorem histogram_column_capacity {w a : ℝ} (hw : 0 < w) (ha : 0 < a) (σ₀ θ : ℝ)
    (v m : ℕ → ℝ) (N : ℕ) (hv : ∀ i, 0 < v i) (hvmono : Monotone v) (hm : ∀ i, 0 ≤ m i) :
    (∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
      m i * histogramKernel w a σ₀ v m N i x (θ - Real.log x)) ≤ a := by
  rw [histogram_column_identity _ _ _ _ _ _ _ ha hv hvmono hm]
  have ht := histogram_endpoint_monotone ha v m N hv hvmono hm (Nat.zero_le N)
  dsimp only at ht
  rw [histogramTail_last, add_zero] at ht
  exact (mul_le_mul_of_nonneg_left (tentKernel_integral_le_one hw (by linarith)) ha.le).trans_eq (mul_one _)
set_option maxHeartbeats 4000000 in
theorem histogramKernel_support {w a : ℝ} (hw : 0 < w) (ha : 0 < a) (σ₀ : ℝ)
    (v m : ℕ → ℝ) (N i : ℕ) (hi : i < N)
    (hv : ∀ k, 0 < v k) (hvmono : Monotone v) (hm : ∀ k, 0 ≤ m k)
    {x σ : ℝ} (hx : x ∈ Icc (v i) (v (i + 1)))
    (hpos : histogramKernel w a σ₀ v m N i x σ ≠ 0) :
    σ₀ + Real.log (v 0) + histogramTail a v m N 0 - w < σ + Real.log x ∧
      σ + Real.log x < σ₀ + Real.log (v N) + w := by
  have hd := transportD_bounds ha (hm i)
  have hk : tentKernel w (σ - σ₀ - histogramTail a v m N i +
      transportD a (m i) * (Real.log x - Real.log (v i))) ≠ 0 := by
    intro he
    exact hpos (by simp [histogramKernel, binKernel, he])
  have hkp := lt_of_le_of_ne (tentKernel_nonneg _ _) (Ne.symm hk)
  have hh := abs_lt.mp ((tentKernel_pos_iff hw).mp hkp)
  have hxi := Real.log_le_log (hv i) hx.1
  have hxj := Real.log_le_log ((hv i).trans_le hx.1) hx.2
  have hmono := histogram_endpoint_monotone ha v m N hv hvmono hm
  have hlo := hmono (Nat.zero_le i)
  have hhi := hmono (show i + 1 ≤ N by omega)
  dsimp only at hlo hhi
  rw [histogramTail_last, add_zero] at hhi
  have hS := histogramTail_step a v m N i
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hxi)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hxj)]
end OMA.E710
end

-- module OMA.E710.ValuationHistogram
section
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def uniformGrid (lo step : ℝ) (i : ℕ) : ℝ := lo + step * i
set_option maxHeartbeats 4000000 in
theorem uniformGrid_pos {lo step : ℝ} (hlo : 0 < lo) (hs : 0 < step) (i : ℕ) :
    0 < uniformGrid lo step i := by unfold uniformGrid; positivity
set_option maxHeartbeats 4000000 in
theorem uniformGrid_mono {lo step : ℝ} (hs : 0 ≤ step) : Monotone (uniformGrid lo step) := by
  intro i j hij
  unfold uniformGrid
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hs)
set_option maxHeartbeats 4000000 in
theorem uniformGrid_step (lo step : ℝ) (i : ℕ) :
    uniformGrid lo step (i + 1) - uniformGrid lo step i = step := by
  simp only [uniformGrid, Nat.cast_add, Nat.cast_one]
  ring
set_option maxHeartbeats 4000000 in
noncomputable def valuationDensity (L lo step : ℝ) (m i : ℕ) : ℝ :=
  valuationBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) m / step
set_option maxHeartbeats 4000000 in
theorem valuationDensity_nonneg {L lo step : ℝ} (hL : 0 < L) (hs : 0 < step) (m i : ℕ) :
    0 ≤ valuationDensity L lo step m i :=
  div_nonneg (valuationBinMass_nonneg hL _) hs.le
set_option maxHeartbeats 4000000 in
theorem valuationDensity_mass {L lo step : ℝ} (hs : 0 < step) (m i : ℕ) :
    valuationDensity L lo step m i *
      (uniformGrid lo step (i + 1) - uniformGrid lo step i) =
      valuationBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) m := by
  rw [valuationDensity, uniformGrid_step, div_mul_cancel₀ _ hs.ne']
set_option maxHeartbeats 4000000 in
theorem valuation_histogram_sum {L : ℝ} (hL : 0 < L) (v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hvmono : Monotone v) (m N : ℕ) :
    (∑ i ∈ Finset.range N, valuationBinMass L (v i) (v (i + 1)) m) =
      (∑ p ∈ Nat.primesLE ⌊v N * L⌋₊, (m.factorization p : ℝ) * (Real.log (p : ℝ) / L)) -
        ∑ p ∈ Nat.primesLE ⌊v 0 * L⌋₊, (m.factorization p : ℝ) * (Real.log (p : ℝ) / L) := by
  have he (i : ℕ) : valuationBinMass L (v i) (v (i + 1)) m =
      (∑ p ∈ Nat.primesLE ⌊v (i + 1) * L⌋₊, (m.factorization p : ℝ) * (Real.log (p : ℝ) / L)) -
        ∑ p ∈ Nat.primesLE ⌊v i * L⌋₊, (m.factorization p : ℝ) * (Real.log (p : ℝ) / L) :=
    primeInterval_sum (mul_nonneg (hv i) hL.le)
      (mul_le_mul_of_nonneg_right (hvmono (by omega)) hL.le) _
  simp_rw [he]
  exact Finset.sum_range_sub (fun i : ℕ =>
    ∑ p ∈ Nat.primesLE ⌊v i * L⌋₊, (m.factorization p : ℝ) * (Real.log (p : ℝ) / L)) N
set_option maxHeartbeats 4000000 in
theorem valuation_histogram_mass_bound {L lo step : ℝ} (hL : 0 < L) (hlo : 0 < lo)
    (hs : 0 < step) {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    (∑ i ∈ Finset.range N, valuationDensity L lo step m i *
      (uniformGrid lo step (i + 1) - uniformGrid lo step i)) ≤ Real.log (m : ℝ) / L := by
  simp_rw [valuationDensity_mass hs]
  rw [valuation_histogram_sum hL _ (fun i => (uniformGrid_pos hlo hs i).le) (uniformGrid_mono hs.le)]
  have hnonneg : 0 ≤ ∑ p ∈ Nat.primesLE ⌊uniformGrid lo step 0 * L⌋₊,
      (m.factorization p : ℝ) * (Real.log (p : ℝ) / L) :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nat_nonneg _) hL.le))
  have ht := valuation_log_mass_le hm (Nat.primesLE ⌊uniformGrid lo step N * L⌋₊)
  have ht' := div_le_div_of_nonneg_right ht hL.le
  rw [Finset.sum_div] at ht'
  have he : (∑ p ∈ Nat.primesLE ⌊uniformGrid lo step N * L⌋₊,
      (m.factorization p : ℝ) * Real.log (p : ℝ) / L) =
      ∑ p ∈ Nat.primesLE ⌊uniformGrid lo step N * L⌋₊,
        (m.factorization p : ℝ) * (Real.log (p : ℝ) / L) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he] at ht'
  linarith
set_option maxHeartbeats 4000000 in
theorem valuationBinMass_mul_prime {L lo hi : ℝ} {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    valuationBinMass L lo hi (m * p) = valuationBinMass L lo hi m +
      if p ∈ primeInterval (lo * L) (hi * L) then Real.log (p : ℝ) / L else 0 := by
  unfold valuationBinMass
  have he (q : ℕ) : ((m * p).factorization q : ℝ) * (Real.log (q : ℝ) / L) =
      (m.factorization q : ℝ) * (Real.log (q : ℝ) / L) +
        if q = p then Real.log (q : ℝ) / L else 0 := by
    rw [factorization_mul_prime hm hp, Nat.cast_add]
    by_cases hq : q = p <;> simp [hq, add_mul]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
set_option maxHeartbeats 4000000 in
theorem valuationDensity_mul_prime_diff {L lo step : ℝ} (hL : 0 < L) (hs : 0 < step)
    {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (i : ℕ) :
    |valuationDensity L lo step (m * p) i - valuationDensity L lo step m i| ≤
      Real.log (p : ℝ) / L / step := by
  unfold valuationDensity
  rw [valuationBinMass_mul_prime hm hp]
  by_cases h : p ∈ primeInterval (uniformGrid lo step i * L) (uniformGrid lo step (i + 1) * L)
  · rw [ite_eq_left h]
    have he : (valuationBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) m +
        Real.log (p : ℝ) / L) / step -
        valuationBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) m / step =
        Real.log (p : ℝ) / L / step := by ring
    rw [he, abs_of_nonneg (div_nonneg (div_nonneg (log_nat_nonneg _) hL.le) hs.le)]
  · rw [ite_eq_right h, add_zero, sub_self, abs_zero]
    exact div_nonneg (div_nonneg (log_nat_nonneg _) hL.le) hs.le
end OMA.E710
end

-- module OMA.E710.TransportStability
section
open Set
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem transportPrefix_lipschitz {a δ R : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (ω m n : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (hdiff : ∀ i < N, |m i - n i| ≤ δ)
    (hω : ∀ i < N, |ω (i + 1) - ω i| ≤ R) :
    |transportPrefix ω (fun i => transportD a (m i)) k -
      transportPrefix ω (fun i => transportD a (n i)) k| ≤ (k : ℝ) * (δ / a * R) := by
  unfold transportPrefix
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range k, |transportD a (m i) * (ω (i + 1) - ω i) -
        transportD a (n i) * (ω (i + 1) - ω i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, δ / a * R := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
      rw [← sub_mul, abs_mul]
      have hd := (transportD_lipschitz ha (hm i) (hn i)).trans
        (mul_le_mul_of_nonneg_left (hdiff i hiN) (inv_nonneg.mpr ha.le))
      simpa only [div_eq_mul_inv, mul_comm δ] using
        mul_le_mul hd (hω i hiN) (abs_nonneg _) (by positivity : 0 ≤ a⁻¹ * δ)
    _ = _ := by simp
set_option maxHeartbeats 4000000 in
theorem transportTail_lipschitz {a δ R : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ω m n : ℕ → ℝ) (N i : ℕ) (hi : i ≤ N)
    (hm : ∀ j, 0 ≤ m j) (hn : ∀ j, 0 ≤ n j)
    (hdiff : ∀ j < N, |m j - n j| ≤ δ)
    (hω : ∀ j < N, |ω (j + 1) - ω j| ≤ R) :
    |transportTail ω (fun j => transportD a (m j)) N i -
      transportTail ω (fun j => transportD a (n j)) N i| ≤ 2 * (N : ℝ) * (δ / a * R) := by
  have hN := transportPrefix_lipschitz ha hδ ω m n N N le_rfl hm hn hdiff hω
  have hi' := transportPrefix_lipschitz ha hδ ω m n N i hi hm hn hdiff hω
  have hle : (i : ℝ) * (δ / a * R) ≤ (N : ℝ) * (δ / a * R) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  have he : transportTail ω (fun j => transportD a (m j)) N i -
      transportTail ω (fun j => transportD a (n j)) N i =
      (transportPrefix ω (fun j => transportD a (m j)) N -
        transportPrefix ω (fun j => transportD a (n j)) N) -
      (transportPrefix ω (fun j => transportD a (m j)) i -
        transportPrefix ω (fun j => transportD a (n j)) i) := by
    unfold transportTail
    ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith)
set_option maxHeartbeats 4000000 in
theorem binKernel_stability {w l x lo σ₀ σ S S' d d' c c' Dc Ds Dd R : ℝ}
    (hw : 0 < w) (hl : 0 < l) (hx : l ≤ x)
    (hc' : 0 ≤ c') (hc1' : c' ≤ 1)
    (hDc : 0 ≤ Dc) (hDd : 0 ≤ Dd)
    (hc : |c - c'| ≤ Dc) (hS : |S - S'| ≤ Ds) (hd : |d - d'| ≤ Dd)
    (hlog : |Real.log x - Real.log lo| ≤ R) :
    |binKernel w σ₀ S d c lo x σ - binKernel w σ₀ S' d' c' lo x σ| ≤
      (Dc / l) * (1 / w) + (1 / l) * ((Ds + Dd * R) / w ^ 2) := by
  have hx0 := hl.trans_le hx
  let u := σ - σ₀ - S + d * (Real.log x - Real.log lo)
  let u' := σ - σ₀ - S' + d' * (Real.log x - Real.log lo)
  have hu : |u - u'| ≤ Ds + Dd * R := by
    have he : u - u' = -(S - S') + (d - d') * (Real.log x - Real.log lo) := by dsimp [u, u']; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_mul]
    exact add_le_add hS (mul_le_mul hd hlog (abs_nonneg _) hDd)
  have hk := (tentKernel_lipschitz hw u u').trans
    (div_le_div_of_nonneg_right hu (sq_nonneg w))
  have hcx : |(c - c') / x| ≤ Dc / l := by
    rw [abs_div, abs_of_pos hx0]
    exact (div_le_div_of_nonneg_right hc hx0.le).trans (div_le_div_of_nonneg_left hDc hl hx)
  have hcx' : 0 ≤ c' / x := div_nonneg hc' hx0.le
  have hcx1 : c' / x ≤ 1 / l :=
    (div_le_div_iff₀ hx0 hl).mpr (by nlinarith)
  have he : binKernel w σ₀ S d c lo x σ - binKernel w σ₀ S' d' c' lo x σ =
      ((c - c') / x) * tentKernel w u + (c' / x) * (tentKernel w u - tentKernel w u') := by
    dsimp [binKernel, u, u']
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hcx', abs_of_nonneg (tentKernel_nonneg w u)]
  exact add_le_add
    (mul_le_mul hcx (tentKernel_bound hw u) (tentKernel_nonneg w u) (by positivity))
    (mul_le_mul hcx1 hk (abs_nonneg _) (by positivity))
end OMA.E710
end

-- module OMA.E710.HistogramQuadrature
