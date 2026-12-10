import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.Defs

-- BEGIN huxley_bound
namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology
open scoped BigOperators FourierTransform

private lemma hux_sum_inv_sq_le_two_sub (K : ℕ) (hK : 1 ≤ K) :
    Finset.sum (Finset.Icc 1 K) (fun k => ((k : ℝ) ^ 2)⁻¹) ≤ 2 - (K : ℝ)⁻¹ := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have hdiff : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      rw [hdiff]
      exact inv_anti₀ (mul_pos hm_pos hm1_pos) (by nlinarith)
    linarith

private lemma hux_sum_inv_sq_le_two (K : ℕ) :
    Finset.sum (Finset.Icc 1 K) (fun k => ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
  cases K with
  | zero => simp
  | succ m =>
    have h := hux_sum_inv_sq_le_two_sub (m + 1) (Nat.succ_pos m)
    have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma hux_summable_inv_sq_succ :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
    (add_left_injective 1)
  refine h.congr (fun k => ?_)
  simp [Function.comp]

private lemma hux_tsum_inv_sq_succ_le_two :
    (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have ht := (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mp
    hux_summable_inv_sq_succ.hasSum
  refine le_of_tendsto ht (Filter.Eventually.of_forall (fun K => ?_))
  have hrew : Finset.sum (Finset.range K) (fun k => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
      Finset.sum (Finset.Icc 1 K) (fun m => ((m : ℝ) ^ 2)⁻¹) := by
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x _ y _ hxy
      dsimp only at hxy
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _
      rfl
  rw [hrew]
  exact hux_sum_inv_sq_le_two K

private def hux_h (u : ℝ) : ℝ := gmBump u ^ 2
private def hux_h' : ℝ → ℝ := deriv hux_h
private def hux_h'' : ℝ → ℝ := deriv hux_h'

private lemma hux_h_nonneg (u : ℝ) : 0 ≤ hux_h u := sq_nonneg _

private lemma hux_h_le_one (u : ℝ) : hux_h u ≤ 1 := by
  unfold hux_h
  have h0 := gmBump_nonneg u
  have h1 := gmBump_le_one u
  nlinarith

private lemma hux_h_abs_le_one (u : ℝ) : |hux_h u| ≤ 1 := by
  rw [abs_of_nonneg (hux_h_nonneg u)]
  exact hux_h_le_one u

private lemma hux_h_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2)) :
    hux_h u = 0 := by
  unfold hux_h
  rw [gmBump_eq_zero_of_not_mem_Ioo hu]
  norm_num

private lemma hux_h_contDiff : ContDiff ℝ (⊤ : ℕ∞) hux_h := by
  have heq : hux_h = fun u => gmBump u * gmBump u := by
    ext u; unfold hux_h; ring
  rw [heq]
  exact gmBump_contDiff.mul gmBump_contDiff

private lemma hux_h_differentiable : Differentiable ℝ hux_h :=
  (contDiff_infty_iff_deriv.mp hux_h_contDiff).1

private lemma hux_h'_contDiff : ContDiff ℝ (⊤ : ℕ∞) hux_h' :=
  (contDiff_infty_iff_deriv.mp hux_h_contDiff).2

private lemma hux_h'_differentiable : Differentiable ℝ hux_h' :=
  (contDiff_infty_iff_deriv.mp hux_h'_contDiff).1

private lemma hux_h''_continuous : Continuous hux_h'' :=
  (contDiff_infty_iff_deriv.mp hux_h'_contDiff).2.continuous

private lemma hux_h_hasDerivAt (u : ℝ) : HasDerivAt hux_h (hux_h' u) u :=
  (hux_h_differentiable u).hasDerivAt

private lemma hux_h'_hasDerivAt (u : ℝ) : HasDerivAt hux_h' (hux_h'' u) u :=
  (hux_h'_differentiable u).hasDerivAt

private lemma hux_h_continuous : Continuous hux_h := hux_h_differentiable.continuous
private lemma hux_h'_continuous : Continuous hux_h' := hux_h'_differentiable.continuous

private lemma hux_h_zero_quarter : hux_h (1 / 4 : ℝ) = 0 :=
  hux_h_eq_zero_of_not_mem_Ioo (fun h => by linarith [h.1])

private lemma hux_h_zero_three : hux_h (3 : ℝ) = 0 :=
  hux_h_eq_zero_of_not_mem_Ioo (fun h => by linarith [h.2])

private lemma hux_h'_zero_quarter : hux_h' (1 / 4 : ℝ) = 0 := by
  have hev : hux_h =ᶠ[𝓝 (1 / 4 : ℝ)] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with u hu
    have hu' : u < 1 / 2 := Set.mem_Iio.mp hu
    exact hux_h_eq_zero_of_not_mem_Ioo (fun h => by linarith [h.1, hu'])
  have hd := hev.deriv_eq
  simpa [hux_h'] using hd

private lemma hux_h'_zero_three : hux_h' (3 : ℝ) = 0 := by
  have hev : hux_h =ᶠ[𝓝 (3 : ℝ)] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (5 / 2 : ℝ) < 3)] with u hu
    have hu' : 5 / 2 < u := Set.mem_Ioi.mp hu
    exact hux_h_eq_zero_of_not_mem_Ioo (fun h => by linarith [h.2, hu'])
  have hd := hev.deriv_eq
  simpa [hux_h'] using hd

private lemma hux_exists_B :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u ∈ Set.Icc (1 / 4 : ℝ) 3,
      |hux_h u| ≤ B ∧ |hux_h' u| ≤ B ∧ |hux_h'' u| ≤ B := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hux_h'_continuous.continuousOn (s := Set.Icc (1 / 4 : ℝ) 3))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hux_h''_continuous.continuousOn (s := Set.Icc (1 / 4 : ℝ) 3))
  refine ⟨max 1 (max B₁ B₂), le_max_left _ _, fun u hu => ?_⟩
  refine ⟨le_trans (hux_h_abs_le_one u) (le_max_left _ _), ?_, ?_⟩
  · have h1 : |hux_h' u| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ u hu
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h2 : |hux_h'' u| ≤ B₂ := by simpa [Real.norm_eq_abs] using hB₂ u hu
    exact le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _))

private def hux_B : ℝ := Classical.choose hux_exists_B

private lemma hux_B_ge_one : 1 ≤ hux_B := (Classical.choose_spec hux_exists_B).1

private lemma hux_B_pos : 0 < hux_B := lt_of_lt_of_le zero_lt_one hux_B_ge_one

private lemma hux_B_bound {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) 3) :
    |hux_h u| ≤ hux_B ∧ |hux_h' u| ≤ hux_B ∧ |hux_h'' u| ≤ hux_B :=
  (Classical.choose_spec hux_exists_B).2 u hu

private def hux_phi (τ ξ u : ℝ) : ℝ := τ * Real.log u - 2 * Real.pi * ξ * u
private def hux_phi' (τ ξ u : ℝ) : ℝ := τ / u - 2 * Real.pi * ξ
private def hux_phi'' (τ u : ℝ) : ℝ := -(τ / u ^ 2)
private def hux_phi''' (τ u : ℝ) : ℝ := 2 * τ / u ^ 3

private lemma hux_phi_hasDerivAt (τ ξ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (hux_phi τ ξ) (hux_phi' τ ξ u) u := by
  have h1 : HasDerivAt (fun x : ℝ => τ * Real.log x) (τ * u⁻¹) u :=
    (Real.hasDerivAt_log hu.ne').const_mul τ
  have h2 : HasDerivAt (fun x : ℝ => 2 * Real.pi * ξ * x) (2 * Real.pi * ξ) u := by
    simpa using (hasDerivAt_id' u).const_mul (2 * Real.pi * ξ)
  have hsub : HasDerivAt (fun x : ℝ => τ * Real.log x - 2 * Real.pi * ξ * x)
      (τ * u⁻¹ - 2 * Real.pi * ξ) u := h1.sub h2
  have heq : τ * u⁻¹ - 2 * Real.pi * ξ = hux_phi' τ ξ u := by
    unfold hux_phi'; rw [div_eq_mul_inv]
  rwa [heq] at hsub

private lemma hux_phi'_hasDerivAt (τ ξ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (hux_phi' τ ξ) (hux_phi'' τ u) u := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu.ne'
  have h2 : HasDerivAt (fun x : ℝ => τ / x) (τ * (-(u ^ 2)⁻¹)) u := by
    have hmul := h1.const_mul τ
    convert hmul using 1
    ext x; rw [div_eq_mul_inv]
  have hsub : HasDerivAt (fun x : ℝ => τ / x - 2 * Real.pi * ξ) (τ * (-(u ^ 2)⁻¹)) u :=
    h2.sub_const (2 * Real.pi * ξ)
  have heq : τ * (-(u ^ 2)⁻¹) = hux_phi'' τ u := by
    unfold hux_phi''; rw [div_eq_mul_inv]; ring
  rwa [heq] at hsub

private lemma hux_phi''_hasDerivAt (τ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (hux_phi'' τ) (hux_phi''' τ u) u := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u :=
    hpow.inv (pow_ne_zero 2 hu.ne')
  have hneg : HasDerivAt (fun x : ℝ => -(τ * (x ^ 2)⁻¹)) (-(τ * (-(2 * u) / (u ^ 2) ^ 2))) u :=
    (hinv.const_mul τ).neg
  convert hneg using 1
  · ext x; unfold hux_phi''; rw [div_eq_mul_inv]
  · unfold hux_phi'''
    field_simp [hu.ne']

private def hux_I (τ ξ : ℝ) : ℂ :=
  ∫ u in (1 / 4 : ℝ)..3,
    ((hux_h u : ℝ) : ℂ) * Complex.exp ((hux_phi τ ξ u : ℂ) * Complex.I)

private lemma hux_gmH_eq_zero_of_not_mem_Ioo (τ : ℝ) {u : ℝ}
    (hu : u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2)) : gmH τ u = 0 := by
  unfold gmH
  split_ifs with hpos
  · rw [gmBump_eq_zero_of_not_mem_Ioo hu]
    simp
  · rfl

private lemma hux_gmH_continuous (τ : ℝ) : Continuous (gmH τ) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_ge u (1 / 2 : ℝ) with hlt | hge
  · have hev : gmH τ =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      have hx' : x < 1 / 2 := Set.mem_Iio.mp hx
      exact hux_gmH_eq_zero_of_not_mem_Ioo τ (fun h => by linarith [h.1, hx'])
    exact continuousAt_const.congr hev.symm
  · have hu_pos : (1 / 4 : ℝ) < u := by linarith
    let g : ℝ → ℂ := fun x =>
      ((hux_h x : ℝ) : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log x : ℂ))
    have hev : gmH τ =ᶠ[𝓝 u] g := by
      filter_upwards [Ioi_mem_nhds hu_pos] with x hx
      have hx' : (1 / 4 : ℝ) < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      simp only [gmH, hux_h, g, hx0, ↓reduceIte]
    have hg_cont : ContinuousAt g u := by
      have hlog : ContinuousAt Real.log u := Real.continuousAt_log (by linarith)
      refine (Complex.continuous_ofReal.continuousAt.comp hux_h_continuous.continuousAt).mul ?_
      refine Complex.continuous_exp.continuousAt.comp ?_
      exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hlog)
    exact hg_cont.congr hev.symm

private lemma hux_gmHhat_eq_I (τ ξ : ℝ) : gmHhat τ ξ = hux_I τ ξ := by
  unfold gmHhat gmFourier hux_I
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hzero : ∀ u : ℝ, u ∉ Set.Ioc (1 / 4 : ℝ) 3 →
      Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) • gmH τ u = 0 := by
    intro u hu
    have hnot : u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
      intro hmem
      exact hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [hux_gmH_eq_zero_of_not_mem_Ioo τ hnot, smul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3)]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3)] at hu
  have hu_pos : 0 < u := by linarith [hu.1]
  simp only [gmH, hux_h, hu_pos, ↓reduceIte, smul_eq_mul]
  calc
    Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) *
        (((gmBump u ^ 2 : ℝ) : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)))
        = ((gmBump u ^ 2 : ℝ) : ℂ) *
            (Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ))) := by ring
    _ = ((gmBump u ^ 2 : ℝ) : ℂ) * Complex.exp ((hux_phi τ ξ u : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 2
          unfold hux_phi
          push_cast
          ring

private lemma hux_osc_ibp1 {τ ξ a b μ : ℝ}
    (ha : (1 / 4 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 3) (hτ : 0 < τ) (hμ : 0 < μ)
    (hphi' : ∀ u ∈ Set.Icc a b, μ ≤ |hux_phi' τ ξ u|) :
    ‖∫ u in a..b, ((hux_h u : ℝ) : ℂ) * Complex.exp ((hux_phi τ ξ u : ℂ) * Complex.I)‖ ≤
      (4 + 3 * hux_B) / μ := by
  have hphi'_ne : ∀ u ∈ Set.uIcc a b, hux_phi' τ ξ u ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact abs_pos.mp (lt_of_lt_of_le hμ (hphi' u hu))
  have hpos_u : ∀ u ∈ Set.uIcc a b, 0 < u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    linarith [hu.1]
  let q : ℝ → ℝ := fun u => hux_h u / hux_phi' τ ξ u
  let q' : ℝ → ℝ := fun u =>
    hux_h' u / hux_phi' τ ξ u - hux_h u * hux_phi'' τ u / (hux_phi' τ ξ u) ^ 2
  let E : ℝ → ℂ := fun u => Complex.exp ((hux_phi τ ξ u : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun u => (((q u : ℝ) : ℂ) / Complex.I) * E u
  have hq_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt q (q' u) u := by
    intro u hu
    have hd := (hux_h_hasDerivAt u).div (hux_phi'_hasDerivAt τ ξ (hpos_u u hu)) (hphi'_ne u hu)
    convert hd using 1
    simp only [q']
    field_simp [hphi'_ne u hu]
  have hE_deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt E (((hux_phi' τ ξ u : ℂ) * Complex.I) * E u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => (hux_phi τ ξ x : ℂ) * Complex.I)
        ((hux_phi' τ ξ u : ℂ) * Complex.I) u :=
      ((hux_phi_hasDerivAt τ ξ (hpos_u u hu)).ofReal_comp).mul_const Complex.I
    simpa [E, mul_comm] using h1.cexp
  have hF_deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt F ((((q' u : ℝ) : ℂ) / Complex.I) * E u + ((hux_h u : ℝ) : ℂ) * E u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => ((q x : ℝ) : ℂ) / Complex.I) (((q' u : ℝ) : ℂ) / Complex.I) u :=
      ((hq_deriv u hu).ofReal_comp).div_const Complex.I
    have hprod := h1.mul (hE_deriv u hu)
    convert hprod using 1
    have hneC : (hux_phi' τ ξ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hphi'_ne u hu)
    simp only [q]
    push_cast
    field_simp [hneC, Complex.I_ne_zero]
  have hphi_cont : ContinuousOn (hux_phi τ ξ) (Set.uIcc a b) := by
    intro u hu
    exact (hux_phi_hasDerivAt τ ξ (hpos_u u hu)).continuousAt.continuousWithinAt
  have hphi'_cont : ContinuousOn (hux_phi' τ ξ) (Set.uIcc a b) := by
    intro u hu
    exact (hux_phi'_hasDerivAt τ ξ (hpos_u u hu)).continuousAt.continuousWithinAt
  have hphi''_cont : ContinuousOn (hux_phi'' τ) (Set.uIcc a b) := by
    intro u hu
    exact (hux_phi''_hasDerivAt τ (hpos_u u hu)).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E (Set.uIcc a b) :=
    Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hphi_cont).mul continuousOn_const)
  have hq'_cont : ContinuousOn q' (Set.uIcc a b) := by
    refine (hux_h'_continuous.continuousOn.div hphi'_cont hphi'_ne).sub ?_
    exact (hux_h_continuous.continuousOn.mul hphi''_cont).div (hphi'_cont.pow 2)
      (fun u hu => pow_ne_zero 2 (hphi'_ne u hu))
  have hterm1_cont : ContinuousOn (fun u => (((q' u : ℝ) : ℂ) / Complex.I) * E u) (Set.uIcc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn hq'_cont).div_const Complex.I).mul hE_cont
  have hterm2_cont : ContinuousOn (fun u => ((hux_h u : ℝ) : ℂ) * E u) (Set.uIcc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hux_h_continuous.continuousOn).mul hE_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((hterm1_cont.add hterm2_cont).intervalIntegrable)
  rw [intervalIntegral.integral_add hterm1_cont.intervalIntegrable hterm2_cont.intervalIntegrable] at hftc
  have hibp :
      (∫ u in a..b, ((hux_h u : ℝ) : ℂ) * E u) =
        (F b - F a) - ∫ u in a..b, (((q' u : ℝ) : ℂ) / Complex.I) * E u := by
    linear_combination hftc
  have hnorm_E : ∀ u : ℝ, ‖E u‖ = 1 := by
    intro u
    simp only [E, Complex.norm_exp]
    have hre : ((hux_phi τ ξ u : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hF_le : ∀ u ∈ Set.Icc a b, ‖F u‖ ≤ 1 / μ := by
    intro u hu
    simp only [F, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, div_one,
      hnorm_E, mul_one, q]
    exact div_le_div₀ zero_le_one (hux_h_abs_le_one u) hμ (hphi' u hu)
  have hbd_le : ‖F b - F a‖ ≤ 2 / μ := by
    have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_refl b⟩
    have ha_mem : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
    calc
      ‖F b - F a‖ ≤ ‖F b‖ + ‖F a‖ := norm_sub_le _ _
      _ ≤ 1 / μ + 1 / μ := add_le_add (hF_le b hb_mem) (hF_le a ha_mem)
      _ = 2 / μ := by ring
  have hint_le :
      ‖∫ u in a..b, (((q' u : ℝ) : ℂ) / Complex.I) * E u‖ ≤ (3 * hux_B + 2) / μ := by
    have h1 : ‖∫ u in a..b, (((q' u : ℝ) : ℂ) / Complex.I) * E u‖ ≤
        ∫ u in a..b, ‖(((q' u : ℝ) : ℂ) / Complex.I) * E u‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hnorm_eq : Set.EqOn (fun u => ‖(((q' u : ℝ) : ℂ) / Complex.I) * E u‖)
        (fun u => |q' u|) (Set.uIcc a b) := by
      intro u _
      simp [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, hnorm_E]
    rw [intervalIntegral.integral_congr hnorm_eq] at h1
    let g_maj : ℝ → ℝ := fun u => hux_B / μ + (-hux_phi'' τ u) / (hux_phi' τ ξ u) ^ 2
    have hgmaj_cont : ContinuousOn g_maj (Set.uIcc a b) :=
      continuousOn_const.add (hphi''_cont.neg.div (hphi'_cont.pow 2)
        (fun u hu => pow_ne_zero 2 (hphi'_ne u hu)))
    have hpt : ∀ u ∈ Set.Icc a b, |q' u| ≤ g_maj u := by
      intro u hu
      have hu_big : u ∈ Set.Icc (1 / 4 : ℝ) 3 := ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
      have hu_pos : 0 < u := by linarith [hu_big.1]
      have hB := (hux_B_bound hu_big).2.1
      have hphi_ge := hphi' u hu
      have hphi''_nonpos : hux_phi'' τ u ≤ 0 := by
        unfold hux_phi''
        have : 0 ≤ τ / u ^ 2 := by positivity
        linarith
      have hpart1 : |hux_h' u / hux_phi' τ ξ u| ≤ hux_B / μ := by
        rw [abs_div]
        exact div_le_div₀ hux_B_pos.le hB hμ hphi_ge
      have hpart2 : |hux_h u * hux_phi'' τ u / (hux_phi' τ ξ u) ^ 2| ≤
          (-hux_phi'' τ u) / (hux_phi' τ ξ u) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (hux_phi' τ ξ u)), abs_of_nonpos hphi''_nonpos]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg (hux_phi' τ ξ u))
        have h1' := hux_h_abs_le_one u
        nlinarith [hphi''_nonpos]
      have htri : |q' u| ≤ |hux_h' u / hux_phi' τ ξ u| +
          |hux_h u * hux_phi'' τ u / (hux_phi' τ ξ u) ^ 2| := abs_sub _ _
      simp only [g_maj]
      linarith
    have h2 : (∫ u in a..b, |q' u|) ≤ ∫ u in a..b, g_maj u :=
      intervalIntegral.integral_mono_on hab (hq'_cont.abs.intervalIntegrable)
        hgmaj_cont.intervalIntegrable hpt
    have hgmaj_eval :
        (∫ u in a..b, g_maj u) =
          (b - a) * (hux_B / μ) + ((hux_phi' τ ξ b)⁻¹ - (hux_phi' τ ξ a)⁻¹) := by
      have hc1 : ContinuousOn (fun _ : ℝ => hux_B / μ) (Set.uIcc a b) := continuousOn_const
      have hc2 : ContinuousOn (fun u : ℝ => (-hux_phi'' τ u) / (hux_phi' τ ξ u) ^ 2) (Set.uIcc a b) :=
        hphi''_cont.neg.div (hphi'_cont.pow 2) (fun u hu => pow_ne_zero 2 (hphi'_ne u hu))
      have hsp : (∫ u in a..b, g_maj u) =
          (∫ _u in a..b, hux_B / μ) + ∫ u in a..b, (-hux_phi'' τ u) / (hux_phi' τ ξ u) ^ 2 :=
        intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable
      rw [hsp, intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      have hinv_d : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun x : ℝ => (hux_phi' τ ξ x)⁻¹)
            ((-hux_phi'' τ u) / (hux_phi' τ ξ u) ^ 2) u := by
        intro u hu
        exact (hux_phi'_hasDerivAt τ ξ (hpos_u u hu)).inv (hphi'_ne u hu)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hinv_d hc2.intervalIntegrable
    have hpart_a : (b - a) * (hux_B / μ) ≤ 3 * hux_B / μ := by
      have hlen : b - a ≤ 3 := by linarith
      have hpos : 0 ≤ hux_B / μ := div_nonneg hux_B_pos.le hμ.le
      have hmul := mul_le_mul_of_nonneg_right hlen hpos
      linarith [show 3 * (hux_B / μ) = 3 * hux_B / μ by ring]
    have hpart_b : (hux_phi' τ ξ b)⁻¹ - (hux_phi' τ ξ a)⁻¹ ≤ 2 / μ := by
      have hb_inv : |(hux_phi' τ ξ b)⁻¹| ≤ 1 / μ := by
        rw [abs_inv, one_div]
        exact inv_anti₀ hμ (hphi' b ⟨hab, le_refl b⟩)
      have ha_inv : |(hux_phi' τ ξ a)⁻¹| ≤ 1 / μ := by
        rw [abs_inv, one_div]
        exact inv_anti₀ hμ (hphi' a ⟨le_refl a, hab⟩)
      have h1' := (abs_le.mp hb_inv).2
      have h2' := (abs_le.mp ha_inv).1
      linarith [show (1 : ℝ) / μ + 1 / μ = 2 / μ by ring]
    have hcomb : (b - a) * (hux_B / μ) + ((hux_phi' τ ξ b)⁻¹ - (hux_phi' τ ξ a)⁻¹) ≤
        (3 * hux_B + 2) / μ := by
      have hEq : 3 * hux_B / μ + 2 / μ = (3 * hux_B + 2) / μ := by ring
      linarith
    exact le_trans h1 (le_trans h2 (by rw [hgmaj_eval]; exact hcomb))
  calc
    ‖∫ u in a..b, ((hux_h u : ℝ) : ℂ) * E u‖
        = ‖(F b - F a) - ∫ u in a..b, (((q' u : ℝ) : ℂ) / Complex.I) * E u‖ := by rw [hibp]
    _ ≤ ‖F b - F a‖ + ‖∫ u in a..b, (((q' u : ℝ) : ℂ) / Complex.I) * E u‖ := norm_sub_le _ _
    _ ≤ 2 / μ + (3 * hux_B + 2) / μ := add_le_add hbd_le hint_le
    _ = (4 + 3 * hux_B) / μ := by ring

private lemma hux_osc_vdc {τ ξ : ℝ} (hτ : 0 < τ)
    (hlo : τ / 6 < 2 * Real.pi * ξ) :
    ‖hux_I τ ξ‖ ≤ (2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ := by
  have h2piξ : 0 < 2 * Real.pi * ξ := by linarith
  set u₀ : ℝ := τ / (2 * Real.pi * ξ)
  have hu₀_pos : 0 < u₀ := div_pos hτ h2piξ
  have hu₀_le : u₀ ≤ 6 := by
    rw [div_le_iff₀ h2piξ]
    linarith
  set δ : ℝ := (Real.sqrt τ)⁻¹
  have hsqτ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hδ_pos : 0 < δ := inv_pos.mpr hsqτ_pos
  set p₁ : ℝ := max (1 / 4 : ℝ) (min 3 (u₀ - δ))
  set p₂ : ℝ := max (1 / 4 : ℝ) (min 3 (u₀ + δ))
  have hp1_ge : (1 / 4 : ℝ) ≤ p₁ := le_max_left _ _
  have hp2_le : p₂ ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  have hp1_le_p2 : p₁ ≤ p₂ :=
    max_le_max_left _ (min_le_min_left _ (by linarith))
  have hp1_le_3 : p₁ ≤ 3 := le_trans hp1_le_p2 hp2_le
  have hp2_ge : (1 / 4 : ℝ) ≤ p₂ := le_trans hp1_ge hp1_le_p2
  have hphi'_lb : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 3,
      τ * |u₀ - u| / 18 ≤ |hux_phi' τ ξ u| := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hfactor : hux_phi' τ ξ u = τ * (u₀ - u) / (u * u₀) := by
      unfold hux_phi'
      have h2pi_eq : 2 * Real.pi * ξ = τ / u₀ := by
        simp only [u₀]
        field_simp [h2piξ.ne', hτ.ne']
      rw [h2pi_eq]
      field_simp [hu_pos.ne', hu₀_pos.ne']
    rw [hfactor, abs_div, abs_mul, abs_of_pos hτ, abs_of_pos (mul_pos hu_pos hu₀_pos)]
    refine div_le_div_of_nonneg_left (mul_nonneg hτ.le (abs_nonneg _))
      (mul_pos hu_pos hu₀_pos) ?_
    nlinarith [hu.2, hu₀_le, hu₀_pos]
  let integrand : ℝ → ℂ := fun u =>
    ((hux_h u : ℝ) : ℂ) * Complex.exp ((hux_phi τ ξ u : ℂ) * Complex.I)
  have hint_cont : ContinuousOn integrand (Set.Icc (1 / 4 : ℝ) 3) := by
    refine (Complex.continuous_ofReal.comp_continuousOn hux_h_continuous.continuousOn).mul ?_
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
    intro u hu
    exact (hux_phi_hasDerivAt τ ξ (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hint_sub : ∀ c d : ℝ, (1 / 4 : ℝ) ≤ c → c ≤ d → d ≤ 3 →
      IntervalIntegrable integrand MeasureTheory.volume c d := by
    intro c d hc hcd hd
    refine (hint_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hcd]
    exact fun u hu => ⟨le_trans hc hu.1, le_trans hu.2 hd⟩
  have hsplit :
      hux_I τ ξ =
        (∫ u in (1 / 4 : ℝ)..p₁, integrand u) +
        (∫ u in p₁..p₂, integrand u) +
        (∫ u in p₂..3, integrand u) := by
    unfold hux_I
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (1 / 4) p₁ (le_refl _) hp1_ge hp1_le_3)
      (hint_sub p₁ p₂ hp1_ge hp1_le_p2 hp2_le)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (1 / 4) p₂ (le_refl _) hp2_ge hp2_le)
      (hint_sub p₂ 3 hp2_ge hp2_le (le_refl _))
    rw [← h2, ← h1]
  have hμ_pos : 0 < Real.sqrt τ / 18 := by positivity
  have hτδ : τ * δ / 18 = Real.sqrt τ / 18 := by
    simp only [δ]
    have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
    field_simp [hsqτ_pos.ne']
    linarith [hsq]
  have hleft : ‖∫ u in (1 / 4 : ℝ)..p₁, integrand u‖ ≤ 18 * (4 + 3 * hux_B) / Real.sqrt τ := by
    rcases eq_or_lt_of_le hp1_ge with heq | hlt
    · rw [← heq, intervalIntegral.integral_same, norm_zero]
      have : 0 ≤ hux_B := hux_B_pos.le
      positivity
    · have hp1_eq : p₁ = min 3 (u₀ - δ) := max_eq_right_of_lt (by
        by_contra hle
        push Not at hle
        have : p₁ = 1 / 4 := max_eq_left hle
        linarith)
      have hp1_le_u : p₁ ≤ u₀ - δ := by rw [hp1_eq]; exact min_le_right _ _
      have hbound := hux_osc_ibp1 (le_refl _) hp1_ge hp1_le_3 hτ hμ_pos (fun u hu => by
        have hdiff : δ ≤ u₀ - u := by linarith [hu.2, hp1_le_u]
        have habs : δ ≤ |u₀ - u| := le_trans hdiff (le_abs_self _)
        have hmul : τ * δ / 18 ≤ τ * |u₀ - u| / 18 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs hτ.le) (by norm_num)
        rw [hτδ] at hmul
        exact le_trans hmul (hphi'_lb u ⟨hu.1, le_trans hu.2 hp1_le_3⟩))
      have hrew : (4 + 3 * hux_B) / (Real.sqrt τ / 18) = 18 * (4 + 3 * hux_B) / Real.sqrt τ := by
        ring
      rwa [hrew] at hbound
  have hmid : ‖∫ u in p₁..p₂, integrand u‖ ≤ 2 / Real.sqrt τ := by
    have hlen : p₂ - p₁ ≤ 2 * δ := by
      rcases le_or_gt (u₀ + δ) (1 / 4 : ℝ) with h1 | h1
      · have hp2_eq : p₂ = 1 / 4 := max_eq_left (le_trans (min_le_right _ _) h1)
        have hp1_eq : p₁ = 1 / 4 := le_antisymm (le_trans hp1_le_p2 (le_of_eq hp2_eq)) hp1_ge
        linarith
      · have hp2_le_u : p₂ ≤ u₀ + δ := max_le h1.le (min_le_right _ _)
        rcases le_or_gt (u₀ - δ) 3 with h2 | h2
        · have hp1_ge_u : u₀ - δ ≤ p₁ := le_trans (le_min h2 (le_refl _)) (le_max_right _ _)
          linarith
        · have hp1_eq : p₁ = 3 := le_antisymm hp1_le_3
            (le_trans (le_min (le_refl _) h2.le) (le_max_right _ _))
          linarith
    have h1 : ‖∫ u in p₁..p₂, integrand u‖ ≤ ∫ u in p₁..p₂, ‖integrand u‖ :=
      intervalIntegral.norm_integral_le_integral_norm hp1_le_p2
    have h2 : (∫ u in p₁..p₂, ‖integrand u‖) ≤ ∫ _u in p₁..p₂, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hp1_le_p2
        ((hint_sub p₁ p₂ hp1_ge hp1_le_p2 hp2_le).norm)
        (continuous_const.intervalIntegrable _ _) (fun u _ => ?_)
      simp only [integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : ((hux_phi τ ξ u : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      exact hux_h_abs_le_one u
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
    have h2δ : 2 * δ = 2 / Real.sqrt τ := by simp only [δ]; ring
    linarith
  have hright : ‖∫ u in p₂..3, integrand u‖ ≤ 18 * (4 + 3 * hux_B) / Real.sqrt τ := by
    rcases eq_or_lt_of_le hp2_le with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]
      have : 0 ≤ hux_B := hux_B_pos.le
      positivity
    · have hmin_lt : min 3 (u₀ + δ) < 3 := by
        by_contra hge
        push Not at hge
        have : 3 ≤ p₂ := le_trans hge (le_max_right _ _)
        linarith
      have hu_lt : u₀ + δ < 3 := by
        by_contra hge
        push Not at hge
        have : min 3 (u₀ + δ) = 3 := min_eq_left hge
        linarith
      have hp2_ge_u : u₀ + δ ≤ p₂ := le_trans (le_min hu_lt.le (le_refl _)) (le_max_right _ _)
      have hbound := hux_osc_ibp1 hp2_ge hp2_le (le_refl _) hτ hμ_pos (fun u hu => by
        have hdiff : δ ≤ u - u₀ := by linarith [hu.1, hp2_ge_u]
        have habs : δ ≤ |u₀ - u| := by
          rw [abs_sub_comm]
          exact le_trans hdiff (le_abs_self _)
        have hmul : τ * δ / 18 ≤ τ * |u₀ - u| / 18 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs hτ.le) (by norm_num)
        rw [hτδ] at hmul
        exact le_trans hmul (hphi'_lb u ⟨le_trans hp2_ge hu.1, hu.2⟩))
      have hrew : (4 + 3 * hux_B) / (Real.sqrt τ / 18) = 18 * (4 + 3 * hux_B) / Real.sqrt τ := by
        ring
      rwa [hrew] at hbound
  rw [hsplit]
  have htri1 := norm_add_le
    ((∫ u in (1 / 4 : ℝ)..p₁, integrand u) + (∫ u in p₁..p₂, integrand u))
    (∫ u in p₂..3, integrand u)
  have htri2 := norm_add_le
    (∫ u in (1 / 4 : ℝ)..p₁, integrand u)
    (∫ u in p₁..p₂, integrand u)
  have hsum_eq :
      18 * (4 + 3 * hux_B) / Real.sqrt τ + 2 / Real.sqrt τ + 18 * (4 + 3 * hux_B) / Real.sqrt τ =
        (2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ := by ring
  linarith

private lemma hux_osc_ibp2 {τ ξ Λ : ℝ} (hτ : 0 < τ) (hΛ : 0 < Λ) (hτΛ : τ ≤ 6 * Λ)
    (hphi' : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 3, Λ ≤ |hux_phi' τ ξ u|) :
    ‖hux_I τ ξ‖ ≤ 90000 * hux_B / Λ ^ 2 := by
  have hBpos : 0 < hux_B := hux_B_pos
  have hab : (1 / 4 : ℝ) ≤ 3 := by norm_num
  have hphi'_ne : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3, hux_phi' τ ξ u ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact abs_pos.mp (lt_of_lt_of_le hΛ (hphi' u hu))
  have hpos_u : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3, 0 < u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    linarith [hu.1]
  let E : ℝ → ℂ := fun u => Complex.exp ((hux_phi τ ξ u : ℂ) * Complex.I)
  let q₁ : ℝ → ℝ := fun u => hux_h u / hux_phi' τ ξ u
  let q₁' : ℝ → ℝ := fun u =>
    hux_h' u / hux_phi' τ ξ u - hux_h u * hux_phi'' τ u / (hux_phi' τ ξ u) ^ 2
  let q₂ : ℝ → ℝ := fun u =>
    hux_h' u / (hux_phi' τ ξ u) ^ 2 - hux_h u * hux_phi'' τ u / (hux_phi' τ ξ u) ^ 3
  let q₂' : ℝ → ℝ := fun u =>
    hux_h'' u / (hux_phi' τ ξ u) ^ 2 -
      (3 * hux_h' u * hux_phi'' τ u + hux_h u * hux_phi''' τ u) / (hux_phi' τ ξ u) ^ 3 +
      3 * hux_h u * (hux_phi'' τ u) ^ 2 / (hux_phi' τ ξ u) ^ 4
  have hphi_cont : ContinuousOn (hux_phi τ ξ) (Set.uIcc (1 / 4 : ℝ) 3) :=
    fun u hu => (hux_phi_hasDerivAt τ ξ (hpos_u u hu)).continuousAt.continuousWithinAt
  have hphi'_cont : ContinuousOn (hux_phi' τ ξ) (Set.uIcc (1 / 4 : ℝ) 3) :=
    fun u hu => (hux_phi'_hasDerivAt τ ξ (hpos_u u hu)).continuousAt.continuousWithinAt
  have hphi''_cont : ContinuousOn (hux_phi'' τ) (Set.uIcc (1 / 4 : ℝ) 3) :=
    fun u hu => (hux_phi''_hasDerivAt τ (hpos_u u hu)).continuousAt.continuousWithinAt
  have hphi'''_cont : ContinuousOn (hux_phi''' τ) (Set.uIcc (1 / 4 : ℝ) 3) := by
    unfold hux_phi'''
    exact continuousOn_const.div (continuousOn_id.pow 3)
      (fun u hu => pow_ne_zero 3 (hpos_u u hu).ne')
  have hE_cont : ContinuousOn E (Set.uIcc (1 / 4 : ℝ) 3) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hphi_cont).mul continuousOn_const)
  have hE_deriv : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3,
      HasDerivAt E (((hux_phi' τ ξ u : ℂ) * Complex.I) * E u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => (hux_phi τ ξ x : ℂ) * Complex.I)
        ((hux_phi' τ ξ u : ℂ) * Complex.I) u :=
      ((hux_phi_hasDerivAt τ ξ (hpos_u u hu)).ofReal_comp).mul_const Complex.I
    simpa [E, mul_comm] using h1.cexp
  have hq₁_deriv : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3, HasDerivAt q₁ (q₁' u) u := by
    intro u hu
    have hd := (hux_h_hasDerivAt u).div (hux_phi'_hasDerivAt τ ξ (hpos_u u hu)) (hphi'_ne u hu)
    convert hd using 1
    simp only [q₁']
    field_simp [hphi'_ne u hu]
  have hq₂_deriv : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3, HasDerivAt q₂ (q₂' u) u := by
    intro u hu
    have hne := hphi'_ne u hu
    have hupos := hpos_u u hu
    have hd1 : HasDerivAt (fun x : ℝ => hux_h' x / (hux_phi' τ ξ x) ^ 2)
        ((hux_h'' u * (hux_phi' τ ξ u) ^ 2 -
          hux_h' u * (2 * hux_phi' τ ξ u * hux_phi'' τ u)) / ((hux_phi' τ ξ u) ^ 2) ^ 2) u := by
      have hd_base := hux_phi'_hasDerivAt τ ξ hupos
      have hp2 : HasDerivAt (fun x : ℝ => (hux_phi' τ ξ x) ^ 2)
          (2 * hux_phi' τ ξ u * hux_phi'' τ u) u := by
        have hm := hd_base.mul hd_base
        convert hm using 1
        · ext x; simp only [Pi.mul_apply]; ring
        · ring
      exact (hux_h'_hasDerivAt u).div hp2 (pow_ne_zero 2 hne)
    have hd2 : HasDerivAt (fun x : ℝ => hux_h x * hux_phi'' τ x / (hux_phi' τ ξ x) ^ 3)
        (((hux_h' u * hux_phi'' τ u + hux_h u * hux_phi''' τ u) * (hux_phi' τ ξ u) ^ 3 -
          hux_h u * hux_phi'' τ u * (3 * (hux_phi' τ ξ u) ^ 2 * hux_phi'' τ u)) /
          ((hux_phi' τ ξ u) ^ 3) ^ 2) u := by
      have hnum := (hux_h_hasDerivAt u).mul (hux_phi''_hasDerivAt τ hupos)
      have hd_base := hux_phi'_hasDerivAt τ ξ hupos
      have hp3 : HasDerivAt (fun x : ℝ => (hux_phi' τ ξ x) ^ 3)
          (3 * (hux_phi' τ ξ u) ^ 2 * hux_phi'' τ u) u := by
        have hm := (hd_base.mul hd_base).mul hd_base
        convert hm using 1
        · ext x; simp only [Pi.mul_apply]; ring
        · simp only [Pi.mul_apply]; ring
      exact hnum.div hp3 (pow_ne_zero 3 hne)
    have hsub := hd1.sub hd2
    convert hsub using 1
    simp only [q₂']
    field_simp [hne]
    ring
  have hq₁'_cont : ContinuousOn q₁' (Set.uIcc (1 / 4 : ℝ) 3) :=
    (hux_h'_continuous.continuousOn.div hphi'_cont hphi'_ne).sub
      ((hux_h_continuous.continuousOn.mul hphi''_cont).div (hphi'_cont.pow 2)
        (fun u hu => pow_ne_zero 2 (hphi'_ne u hu)))
  have hq₂'_cont : ContinuousOn q₂' (Set.uIcc (1 / 4 : ℝ) 3) := by
    refine ((hux_h''_continuous.continuousOn.div (hphi'_cont.pow 2)
      (fun u hu => pow_ne_zero 2 (hphi'_ne u hu))).sub ?_).add ?_
    · refine (((continuousOn_const.mul hux_h'_continuous.continuousOn).mul hphi''_cont).add
        (hux_h_continuous.continuousOn.mul hphi'''_cont)).div (hphi'_cont.pow 3)
        (fun u hu => pow_ne_zero 3 (hphi'_ne u hu))
    · exact ((continuousOn_const.mul hux_h_continuous.continuousOn).mul (hphi''_cont.pow 2)).div
        (hphi'_cont.pow 4) (fun u hu => pow_ne_zero 4 (hphi'_ne u hu))
  -- Step 1 IBP
  let F₁ : ℝ → ℂ := fun u => (((q₁ u : ℝ) : ℂ) / Complex.I) * E u
  have hF₁_deriv : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3,
      HasDerivAt F₁ ((((q₁' u : ℝ) : ℂ) / Complex.I) * E u + ((hux_h u : ℝ) : ℂ) * E u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => ((q₁ x : ℝ) : ℂ) / Complex.I)
        (((q₁' u : ℝ) : ℂ) / Complex.I) u :=
      ((hq₁_deriv u hu).ofReal_comp).div_const Complex.I
    have hprod := h1.mul (hE_deriv u hu)
    convert hprod using 1
    have hneC : (hux_phi' τ ξ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hphi'_ne u hu)
    simp only [q₁]
    push_cast
    field_simp [hneC, Complex.I_ne_zero]
  have hF₁_q : F₁ (1 / 4 : ℝ) = 0 := by
    simp only [F₁, q₁, hux_h_zero_quarter, zero_div, Complex.ofReal_zero, zero_mul]
  have hF₁_t : F₁ (3 : ℝ) = 0 := by
    simp only [F₁, q₁, hux_h_zero_three, zero_div, Complex.ofReal_zero, zero_mul]
  have ht1a : ContinuousOn (fun u => (((q₁' u : ℝ) : ℂ) / Complex.I) * E u) (Set.uIcc (1 / 4 : ℝ) 3) :=
    ((Complex.continuous_ofReal.comp_continuousOn hq₁'_cont).div_const Complex.I).mul hE_cont
  have ht1b : ContinuousOn (fun u => ((hux_h u : ℝ) : ℂ) * E u) (Set.uIcc (1 / 4 : ℝ) 3) :=
    (Complex.continuous_ofReal.comp_continuousOn hux_h_continuous.continuousOn).mul hE_cont
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁_deriv
    ((ht1a.add ht1b).intervalIntegrable)
  rw [hF₁_t, hF₁_q, sub_zero,
    intervalIntegral.integral_add ht1a.intervalIntegrable ht1b.intervalIntegrable] at hftc1
  have hibp1 : hux_I τ ξ = -(1 / Complex.I) * ∫ u in (1 / 4 : ℝ)..3, ((q₁' u : ℝ) : ℂ) * E u := by
    unfold hux_I
    have hconst : (∫ u in (1 / 4 : ℝ)..3, (((q₁' u : ℝ) : ℂ) / Complex.I) * E u) =
        (1 / Complex.I) * ∫ u in (1 / 4 : ℝ)..3, ((q₁' u : ℝ) : ℂ) * E u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      ring
    linear_combination hftc1 - hconst
  -- Step 2 IBP
  let F₂ : ℝ → ℂ := fun u => (((q₂ u : ℝ) : ℂ) / Complex.I) * E u
  have hF₂_deriv : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) 3,
      HasDerivAt F₂ ((((q₂' u : ℝ) : ℂ) / Complex.I) * E u + ((q₁' u : ℝ) : ℂ) * E u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => ((q₂ x : ℝ) : ℂ) / Complex.I)
        (((q₂' u : ℝ) : ℂ) / Complex.I) u :=
      ((hq₂_deriv u hu).ofReal_comp).div_const Complex.I
    have hprod := h1.mul (hE_deriv u hu)
    convert hprod using 1
    have hneC : (hux_phi' τ ξ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hphi'_ne u hu)
    simp only [q₂, q₁']
    push_cast
    field_simp [hneC, Complex.I_ne_zero]
  have hF₂_q : F₂ (1 / 4 : ℝ) = 0 := by
    simp only [F₂, q₂, hux_h_zero_quarter, hux_h'_zero_quarter, zero_div, zero_mul, sub_zero,
      Complex.ofReal_zero]
  have hF₂_t : F₂ (3 : ℝ) = 0 := by
    simp only [F₂, q₂, hux_h_zero_three, hux_h'_zero_three, zero_div, zero_mul, sub_zero,
      Complex.ofReal_zero]
  have ht2a : ContinuousOn (fun u => (((q₂' u : ℝ) : ℂ) / Complex.I) * E u) (Set.uIcc (1 / 4 : ℝ) 3) :=
    ((Complex.continuous_ofReal.comp_continuousOn hq₂'_cont).div_const Complex.I).mul hE_cont
  have ht2b : ContinuousOn (fun u => ((q₁' u : ℝ) : ℂ) * E u) (Set.uIcc (1 / 4 : ℝ) 3) :=
    (Complex.continuous_ofReal.comp_continuousOn hq₁'_cont).mul hE_cont
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_deriv
    ((ht2a.add ht2b).intervalIntegrable)
  rw [hF₂_t, hF₂_q, sub_zero,
    intervalIntegral.integral_add ht2a.intervalIntegrable ht2b.intervalIntegrable] at hftc2
  have hibp2 :
      (∫ u in (1 / 4 : ℝ)..3, ((q₁' u : ℝ) : ℂ) * E u) =
        -(∫ u in (1 / 4 : ℝ)..3, (((q₂' u : ℝ) : ℂ) / Complex.I) * E u) := by
    linear_combination hftc2
  have hnorm_E : ∀ u : ℝ, ‖E u‖ = 1 := by
    intro u
    simp only [E, Complex.norm_exp]
    have hre : ((hux_phi τ ξ u : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hnorm_I : ‖hux_I τ ξ‖ ≤ ∫ u in (1 / 4 : ℝ)..3, |q₂' u| := by
    rw [hibp1, hibp2, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_I, div_one, one_mul,
      norm_neg]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hab
      (f := fun u => (((q₂' u : ℝ) : ℂ) / Complex.I) * E u)
    have hcongr : Set.EqOn (fun u => ‖(((q₂' u : ℝ) : ℂ) / Complex.I) * E u‖)
        (fun u => |q₂' u|) (Set.uIcc (1 / 4 : ℝ) 3) := by
      intro u _
      simp [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, hnorm_E]
    rwa [intervalIntegral.integral_congr hcongr] at h1
  have hpt : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 3, |q₂' u| ≤ 30000 * hux_B / Λ ^ 2 := by
    intro u hu
    have hB := hux_B_bound hu
    have hphi_ge := hphi' u hu
    have hu_ge : (1 / 4 : ℝ) ≤ u := hu.1
    have hu_pos : 0 < u := by linarith
    have hu2_ge : (1 / 16 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3_ge : (1 / 64 : ℝ) ≤ u ^ 3 := by nlinarith
    have hphi''_le : |hux_phi'' τ u| ≤ 16 * τ := by
      unfold hux_phi''
      rw [abs_neg, abs_of_pos (div_pos hτ (sq_pos_of_pos hu_pos))]
      rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
      nlinarith
    have hphi'''_le : |hux_phi''' τ u| ≤ 128 * τ := by
      unfold hux_phi'''
      rw [abs_of_pos (div_pos (by positivity) (pow_pos hu_pos 3))]
      rw [div_le_iff₀ (pow_pos hu_pos 3)]
      nlinarith
    have hp2 : Λ ^ 2 ≤ |hux_phi' τ ξ u| ^ 2 := pow_le_pow_left₀ hΛ.le hphi_ge 2
    have hp3 : Λ ^ 3 ≤ |hux_phi' τ ξ u| ^ 3 := pow_le_pow_left₀ hΛ.le hphi_ge 3
    have hp4 : Λ ^ 4 ≤ |hux_phi' τ ξ u| ^ 4 := pow_le_pow_left₀ hΛ.le hphi_ge 4
    have ht1 : |hux_h'' u / (hux_phi' τ ξ u) ^ 2| ≤ hux_B / Λ ^ 2 := by
      rw [abs_div, abs_pow]
      exact div_le_div₀ hux_B_pos.le hB.2.2 (pow_pos hΛ 2) hp2
    have ht2 : |(3 * hux_h' u * hux_phi'' τ u + hux_h u * hux_phi''' τ u) /
        (hux_phi' τ ξ u) ^ 3| ≤ (176 * hux_B * τ) / Λ ^ 3 := by
      rw [abs_div, abs_pow]
      refine div_le_div₀ (by positivity) ?_ (pow_pos hΛ 3) hp3
      have ha1 : |3 * hux_h' u * hux_phi'' τ u| ≤ 48 * hux_B * τ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [hB.2.1, hphi''_le, abs_nonneg (hux_h' u), abs_nonneg (hux_phi'' τ u)]
      have ha2 : |hux_h u * hux_phi''' τ u| ≤ 128 * hux_B * τ := by
        rw [abs_mul]
        nlinarith [hB.1, hphi'''_le, abs_nonneg (hux_h u), abs_nonneg (hux_phi''' τ u)]
      have htri := abs_add_le (3 * hux_h' u * hux_phi'' τ u) (hux_h u * hux_phi''' τ u)
      linarith
    have ht3 : |3 * hux_h u * (hux_phi'' τ u) ^ 2 / (hux_phi' τ ξ u) ^ 4| ≤
        (768 * hux_B * τ ^ 2) / Λ ^ 4 := by
      rw [abs_div, abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      refine div_le_div₀ (by positivity) ?_ (pow_pos hΛ 4) hp4
      have hsq : |hux_phi'' τ u| ^ 2 ≤ (16 * τ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hphi''_le 2
      have hmul : 3 * |hux_h u| * |hux_phi'' τ u| ^ 2 ≤ 3 * hux_B * (16 * τ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB.1 (by norm_num)) hsq (sq_nonneg _) (by positivity)
      linarith [show 3 * hux_B * (16 * τ) ^ 2 = 768 * hux_B * τ ^ 2 by ring]
    have htri : |q₂' u| ≤
        |hux_h'' u / (hux_phi' τ ξ u) ^ 2| +
        |(3 * hux_h' u * hux_phi'' τ u + hux_h u * hux_phi''' τ u) / (hux_phi' τ ξ u) ^ 3| +
        |3 * hux_h u * (hux_phi'' τ u) ^ 2 / (hux_phi' τ ξ u) ^ 4| := by
      simp only [q₂']
      have h1 := abs_add_le
        (hux_h'' u / (hux_phi' τ ξ u) ^ 2 -
          (3 * hux_h' u * hux_phi'' τ u + hux_h u * hux_phi''' τ u) / (hux_phi' τ ξ u) ^ 3)
        (3 * hux_h u * (hux_phi'' τ u) ^ 2 / (hux_phi' τ ξ u) ^ 4)
      have h2 := abs_sub
        (hux_h'' u / (hux_phi' τ ξ u) ^ 2)
        ((3 * hux_h' u * hux_phi'' τ u + hux_h u * hux_phi''' τ u) / (hux_phi' τ ξ u) ^ 3)
      linarith
    have hr1 : (176 * hux_B * τ) / Λ ^ 3 ≤ (1056 * hux_B) / Λ ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hΛ 3) (pow_pos hΛ 2)]
      have h1 : 176 * hux_B * τ * Λ ^ 2 ≤ 176 * hux_B * (6 * Λ) * Λ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτΛ (by positivity)) (sq_nonneg Λ)
      linarith [show 176 * hux_B * (6 * Λ) * Λ ^ 2 = 1056 * hux_B * Λ ^ 3 by ring]
    have hr2 : (768 * hux_B * τ ^ 2) / Λ ^ 4 ≤ (27648 * hux_B) / Λ ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hΛ 4) (pow_pos hΛ 2)]
      have hτ2 : τ ^ 2 ≤ (6 * Λ) ^ 2 := pow_le_pow_left₀ hτ.le hτΛ 2
      have hmul : 768 * hux_B * τ ^ 2 * Λ ^ 2 ≤ 768 * hux_B * (6 * Λ) ^ 2 * Λ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2 (by positivity)) (sq_nonneg Λ)
      linarith [show 768 * hux_B * (6 * Λ) ^ 2 * Λ ^ 2 = 27648 * hux_B * Λ ^ 4 by ring]
    have hsum_le :
        hux_B / Λ ^ 2 + (1056 * hux_B) / Λ ^ 2 + (27648 * hux_B) / Λ ^ 2 ≤
          30000 * hux_B / Λ ^ 2 := by
      have hpos : 0 ≤ hux_B / Λ ^ 2 := by positivity
      linarith [show hux_B / Λ ^ 2 + (1056 * hux_B) / Λ ^ 2 + (27648 * hux_B) / Λ ^ 2 =
        28705 * (hux_B / Λ ^ 2) by ring,
        show 30000 * hux_B / Λ ^ 2 = 30000 * (hux_B / Λ ^ 2) by ring]
    linarith
  have hint_le : (∫ u in (1 / 4 : ℝ)..3, |q₂' u|) ≤ ∫ _u in (1 / 4 : ℝ)..3, (30000 * hux_B / Λ ^ 2) :=
    intervalIntegral.integral_mono_on hab (hq₂'_cont.abs.intervalIntegrable)
      (continuous_const.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hlen_le : ((3 : ℝ) - 1 / 4) * (30000 * hux_B / Λ ^ 2) ≤ 90000 * hux_B / Λ ^ 2 := by
    have hpos : 0 ≤ hux_B / Λ ^ 2 := by positivity
    linarith [show ((3 : ℝ) - 1 / 4) * (30000 * hux_B / Λ ^ 2) = 82500 * (hux_B / Λ ^ 2) by ring,
      show 90000 * hux_B / Λ ^ 2 = 90000 * (hux_B / Λ ^ 2) by ring]
  exact le_trans hnorm_I (le_trans hint_le hlen_le)

private lemma hux_gmSmoothW_neg (N : ℕ) (τ : ℝ) :
    ‖gmSmoothW N (-τ)‖ = ‖gmSmoothW N τ‖ := by
  have hconj : gmSmoothW N (-τ) = star (gmSmoothW N τ) := by
    unfold gmSmoothW
    rw [star_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [hconj, norm_star]

private lemma hux_gmSmoothW_triv (N : ℕ) (τ : ℝ) :
    ‖gmSmoothW N τ‖ ≤ 3 * (N : ℝ) := by
  unfold gmSmoothW
  refine le_trans (norm_sum_le _ _) ?_
  calc
    Finset.sum (Finset.Icc 1 (3 * N)) (fun n =>
        ‖((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖)
        ≤ Finset.sum (Finset.Icc 1 (3 * N)) (fun _ => (1 : ℝ)) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)).re = 0 := by
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.mul_im]
            ring
          rw [hre, Real.exp_zero, mul_one]
          exact hux_h_abs_le_one _
    _ = 3 * (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : 3 * N + 1 - 1 = 3 * N := by omega
          rw [this]
          push_cast
          ring

private lemma hux_poisson_fourier_eq (N : ℕ) (hN : 2 ≤ N) (τ : ℝ) (m : ℤ) :
    𝓕 (fun x : ℝ => gmH τ (x / (N : ℝ))) (m : ℝ) =
      (N : ℂ) * gmHhat τ ((m : ℝ) * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold gmHhat gmFourier
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let g : ℝ → ℂ := fun u =>
    Complex.exp (((-2 * Real.pi * u * ((m : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I) • gmH τ u
  have hcomp :
      (∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * (m : ℝ) : ℝ) : ℂ) * Complex.I) •
          gmH τ (x / (N : ℝ))) = ∫ x : ℝ, g (x / (N : ℝ)) := by
    congr 1
    ext x
    simp only [g]
    congr 2
    have hring : -2 * Real.pi * x * (m : ℝ) = -2 * Real.pi * (x / (N : ℝ)) * ((m : ℝ) * (N : ℝ)) := by
      field_simp [hNpos.ne']
    rw [hring]
  have hdiv := MeasureTheory.Measure.integral_comp_div g (N : ℝ)
  rw [hcomp, hdiv, abs_of_pos hNpos, Complex.real_smul, Complex.ofReal_natCast]

private lemma hux_poisson_lhs_norm (N : ℕ) (hN : 2 ≤ N) (τ : ℝ) :
    ‖gmSmoothW N τ‖ = ‖∑' n : ℤ, gmH τ ((n : ℝ) / (N : ℝ))‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let S_int : Finset ℤ := (Finset.Icc 1 (3 * N)).image (fun n : ℕ => (n : ℤ))
  have hsupp : ∀ z : ℤ, z ∉ S_int → gmH τ ((z : ℝ) / (N : ℝ)) = 0 := by
    intro z hz
    refine hux_gmH_eq_zero_of_not_mem_Ioo τ (fun hmem => hz ?_)
    have h1 : (N : ℝ) / 2 < (z : ℝ) := by
      have := (lt_div_iff₀ hNpos).mp hmem.1; linarith
    have h2 : (z : ℝ) < 5 * (N : ℝ) / 2 := by
      have := (div_lt_iff₀ hNpos).mp hmem.2; linarith
    have hz1 : 1 ≤ z := by
      have hz_posR : (0 : ℝ) < (z : ℝ) := by linarith
      have hz_pos : (0 : ℤ) < z := by exact_mod_cast hz_posR
      omega
    have hz2 : z ≤ (3 * N : ℤ) := by
      have hltR : (z : ℝ) < ((3 * N : ℤ) : ℝ) := by push_cast; linarith
      have hltZ : z < (3 * N : ℤ) := by exact_mod_cast hltR
      omega
    refine Finset.mem_image.mpr ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have htsum_fin : (∑' n : ℤ, gmH τ ((n : ℝ) / (N : ℝ))) =
      Finset.sum (Finset.Icc 1 (3 * N)) (fun n : ℕ => gmH τ ((n : ℝ) / (N : ℝ))) := by
    rw [tsum_eq_sum hsupp]
    have h := Finset.sum_image (f := fun z : ℤ => gmH τ ((z : ℝ) / (N : ℝ)))
      (s := Finset.Icc 1 (3 * N)) (g := fun n : ℕ => (n : ℤ))
      (fun a _ b _ hab => by dsimp only at hab; exact_mod_cast hab)
    simpa only [Int.cast_natCast] using h
  have hfac : gmSmoothW N τ =
      Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
        (∑' n : ℤ, gmH τ ((n : ℝ) / (N : ℝ))) := by
    rw [htsum_fin]
    unfold gmSmoothW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hdiv_pos : 0 < (n : ℝ) / (N : ℝ) := div_pos hn_pos hNpos
    have hgm : gmH τ ((n : ℝ) / (N : ℝ)) =
        ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((n : ℝ) / (N : ℝ)) : ℂ)) := by
      unfold gmH; simp only [hdiv_pos, ↓reduceIte]
    rw [hgm]
    have hlog : Real.log (n : ℝ) = Real.log (N : ℝ) + Real.log ((n : ℝ) / (N : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hNpos.ne']
      ring
    have hlogC :
        (Real.log (n : ℝ) : ℂ) =
          (Real.log (N : ℝ) : ℂ) + (Real.log ((n : ℝ) / (N : ℝ)) : ℂ) := by
      exact_mod_cast hlog
    calc
      ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
          = ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
              (Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
                Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((n : ℝ) / (N : ℝ)) : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2; rw [hlogC]; ring
      _ = Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            (((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
              Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((n : ℝ) / (N : ℝ)) : ℂ))) := by
            ring
  rw [hfac, norm_mul]
  have hnorm1 : ‖Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im]
      ring
    rw [hre, Real.exp_zero]
  rw [hnorm1, one_mul]

private lemma hux_gmHhat_bound_zero {τ : ℝ} (hτ : 0 < τ) :
    ‖gmHhat τ 0‖ ≤ 810000 * hux_B / τ ^ 2 := by
  rw [hux_gmHhat_eq_I]
  have h1 := hux_osc_ibp2 (ξ := 0) (Λ := τ / 3) hτ (by positivity) (by linarith) (fun u hu => by
    unfold hux_phi'
    simp only [mul_zero, sub_zero]
    rw [abs_of_pos (div_pos hτ (by linarith [hu.1]))]
    exact div_le_div_of_nonneg_left hτ.le (by linarith [hu.1]) hu.2)
  have hrew : 90000 * hux_B / (τ / 3) ^ 2 = 810000 * hux_B / τ ^ 2 := by ring
  rwa [hrew] at h1

private lemma hux_gmHhat_bound_neg {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ‖gmHhat τ (-(((k + 1 : ℕ) : ℝ) * (N : ℝ)))‖ ≤
      90000 * hux_B / ((N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hBpos : 0 < hux_B := hux_B_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by linarith
  rw [hux_gmHhat_eq_I]
  set kn : ℝ := ((k + 1 : ℕ) : ℝ) * (N : ℝ)
  have hkn_pos : 0 < kn := by positivity
  set Λ : ℝ := τ / 3 + 2 * Real.pi * kn
  have hΛ_pos : 0 < Λ := by positivity
  have h1 := hux_osc_ibp2 (ξ := -kn) (Λ := Λ) hτ hΛ_pos
    (by simp only [Λ]; nlinarith [hpi_gt, hkn_pos])
    (fun u hu => by
      unfold hux_phi'
      have hu_pos : 0 < u := by linarith [hu.1]
      have hpos : 0 < τ / u - 2 * Real.pi * (-kn) := by
        have : 0 < τ / u := div_pos hτ hu_pos
        have : 0 < 2 * Real.pi * kn := by positivity
        linarith
      rw [abs_of_pos hpos]
      have hdiv : τ / 3 ≤ τ / u := div_le_div_of_nonneg_left hτ.le hu_pos hu.2
      simp only [Λ]
      linarith)
  have hΛ_ge : kn ≤ Λ := by simp only [Λ]; nlinarith [hpi_gt, hkn_pos, hτ]
  have hsq : (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ Λ ^ 2 := by
    have h := pow_le_pow_left₀ hkn_pos.le hΛ_ge 2
    linarith [show kn ^ 2 = (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 by simp only [kn]; ring]
  exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)

private lemma hux_gmHhat_bound_lo {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (hm : m ≤ Nat.floor (τ / (12 * Real.pi * (N : ℝ)))) :
    ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖ ≤ 3240000 * hux_B / τ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [hux_gmHhat_eq_I]
  have hm_le : (m : ℝ) ≤ τ / (12 * Real.pi * (N : ℝ)) :=
    le_trans (by exact_mod_cast hm) (Nat.floor_le (by positivity))
  have h2pi_le : 2 * Real.pi * ((m : ℝ) * (N : ℝ)) ≤ τ / 6 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * Real.pi * (N : ℝ))).mp hm_le
    linarith
  have h1 := hux_osc_ibp2 (ξ := (m : ℝ) * (N : ℝ)) (Λ := τ / 6) hτ (by positivity)
    (by linarith) (fun u hu => by
      unfold hux_phi'
      have hu_pos : 0 < u := by linarith [hu.1]
      have hdiv : τ / 3 ≤ τ / u := div_le_div_of_nonneg_left hτ.le hu_pos hu.2
      have hge : τ / 6 ≤ τ / u - 2 * Real.pi * ((m : ℝ) * (N : ℝ)) := by linarith
      exact le_trans hge (le_abs_self _))
  have hrew : 90000 * hux_B / (τ / 6) ^ 2 = 3240000 * hux_B / τ ^ 2 := by ring
  rwa [hrew] at h1

private lemma hux_gmHhat_bound_mid {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (hm : Nat.floor (τ / (12 * Real.pi * (N : ℝ))) < m) :
    ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖ ≤ (2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [hux_gmHhat_eq_I]
  have hm_gt : τ / (12 * Real.pi * (N : ℝ)) < (m : ℝ) := by
    have h1 : (Nat.floor (τ / (12 * Real.pi * (N : ℝ))) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 := Nat.lt_floor_add_one (τ / (12 * Real.pi * (N : ℝ)))
    linarith
  have hlo : τ / 6 < 2 * Real.pi * ((m : ℝ) * (N : ℝ)) := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * Real.pi * (N : ℝ))).mp hm_gt
    linarith
  exact hux_osc_vdc hτ hlo

private lemma hux_gmHhat_bound_hi {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (hm : Nat.floor (4 * τ / (Real.pi * (N : ℝ))) < m) :
    ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖ ≤ 90000 * hux_B / ((N : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
  have hBpos : 0 < hux_B := hux_B_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by linarith
  rw [hux_gmHhat_eq_I]
  have hm_gt : 4 * τ / (Real.pi * (N : ℝ)) < (m : ℝ) := by
    have h1 : (Nat.floor (4 * τ / (Real.pi * (N : ℝ))) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 := Nat.lt_floor_add_one (4 * τ / (Real.pi * (N : ℝ)))
    linarith
  have h2pi_gt : 8 * τ < 2 * Real.pi * ((m : ℝ) * (N : ℝ)) := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.pi * (N : ℝ))).mp hm_gt
    linarith
  set mn : ℝ := (m : ℝ) * (N : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmn_pos : 0 < mn := by positivity
  set Λ : ℝ := Real.pi * mn
  have hΛ_pos : 0 < Λ := by positivity
  have hτΛ : τ ≤ 6 * Λ := by simp only [Λ, mn]; linarith
  have h1 := hux_osc_ibp2 (ξ := mn) (Λ := Λ) hτ hΛ_pos hτΛ (fun u hu => by
    unfold hux_phi'
    have hu_pos : 0 < u := by linarith [hu.1]
    have hdiv : τ / u ≤ 4 * τ := by
      rw [div_le_iff₀ hu_pos]
      nlinarith [hu.1]
    have hneg : τ / u - 2 * Real.pi * mn ≤ -Λ := by simp only [Λ, mn]; linarith
    have hle := neg_le_abs (τ / u - 2 * Real.pi * mn)
    linarith)
  have hΛ_ge : mn ≤ Λ := by simp only [Λ]; nlinarith [hpi_gt, hmn_pos]
  have hsq : (N : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ Λ ^ 2 := by
    have h := pow_le_pow_left₀ hmn_pos.le hΛ_ge 2
    linarith [show mn ^ 2 = (N : ℝ) ^ 2 * (m : ℝ) ^ 2 by simp only [mn]; ring]
  exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)

private lemma hux_gmSmoothW_poisson_bound (N : ℕ) (hN : 2 ≤ N) (τ : ℝ) (hτ : 1 ≤ τ) :
    ‖gmSmoothW N τ‖ ≤
      (1620000 * hux_B) * ((N : ℝ) / (1 + τ ^ 2)) +
        (3600000 * hux_B + 2 * (2 + 36 * (4 + 3 * hux_B))) * Real.sqrt τ := by
  have hBpos : 0 < hux_B := hux_B_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτpos : 0 < τ := by linarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by linarith
  let f : ℝ → ℂ := fun x => gmH τ (x / (N : ℝ))
  have hf_cont : Continuous f := (hux_gmH_continuous τ).comp (continuous_id.div_const (N : ℝ))
  have hf_zero : ∀ x : ℝ, x ∉ Set.Ioo ((N : ℝ) / 2) (5 * (N : ℝ) / 2) → f x = 0 := by
    intro x hx
    refine hux_gmH_eq_zero_of_not_mem_Ioo τ (fun hmem => hx ?_)
    constructor
    · have h1 := (lt_div_iff₀ hNpos).mp hmem.1; linarith
    · have h2 := (div_lt_iff₀ hNpos).mp hmem.2; linarith
  have hf_bigO : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have hcomp : IsCompact (Set.Icc (-(3 * (N : ℝ))) (3 * (N : ℝ))) := isCompact_Icc
    filter_upwards [Filter.mem_cocompact.mpr ⟨Set.Icc (-(3 * (N : ℝ))) (3 * (N : ℝ)), hcomp,
      Set.Subset.rfl⟩] with x hx
    have hnot : x ∉ Set.Ioo ((N : ℝ) / 2) (5 * (N : ℝ) / 2) := by
      intro hm; exact hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [hf_zero x hnot, norm_zero, zero_mul]
  have hFf_eq : ∀ m : ℤ, 𝓕 f (m : ℝ) = (N : ℂ) * gmHhat τ ((m : ℝ) * (N : ℝ)) :=
    hux_poisson_fourier_eq N hN τ
  have hbound_zero := hux_gmHhat_bound_zero hτpos
  have hbound_neg := hux_gmHhat_bound_neg hN hτpos
  set M_lo : ℕ := Nat.floor (τ / (12 * Real.pi * (N : ℝ)))
  set M_hi : ℕ := Nat.floor (4 * τ / (Real.pi * (N : ℝ)))
  have hbound_lo : ∀ m : ℕ, 1 ≤ m → m ≤ M_lo →
      ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖ ≤ 3240000 * hux_B / τ ^ 2 :=
    fun _ _ hm => hux_gmHhat_bound_lo hN hτpos hm
  have hbound_mid : ∀ m : ℕ, M_lo < m →
      ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖ ≤ (2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ :=
    fun _ hm => hux_gmHhat_bound_mid hN hτpos hm
  have hbound_hi : ∀ m : ℕ, M_hi < m →
      ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖ ≤ 90000 * hux_B / ((N : ℝ) ^ 2 * (m : ℝ) ^ 2) :=
    fun _ hm => hux_gmHhat_bound_hi hN hτpos hm
  have hsum_pos_norm : Summable (fun n : ℕ => ‖𝓕 f (n : ℝ)‖) := by
    have hdom : Summable (fun n : ℕ =>
        (90000 * hux_B / (N : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      hux_summable_inv_sq_succ.mul_left _
    have htail : Summable (fun k : ℕ => ‖𝓕 f ((k + (M_hi + 1) : ℕ) : ℝ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      have hgt : M_hi < k + (M_hi + 1) := by omega
      have hnorm : ‖𝓕 f ((k + (M_hi + 1) : ℕ) : ℝ)‖ =
          (N : ℝ) * ‖gmHhat τ (((k + (M_hi + 1) : ℕ) : ℝ) * (N : ℝ))‖ := by
        have := hFf_eq ((k + (M_hi + 1) : ℕ) : ℤ)
        simp only [Int.cast_natCast] at this
        rw [this, norm_mul, Complex.norm_natCast]
      rw [hnorm]
      have hb := hbound_hi (k + (M_hi + 1)) hgt
      have hmul := mul_le_mul_of_nonneg_left hb hNpos.le
      have hle_k : ((k + 1 : ℕ) : ℝ) ≤ ((k + (M_hi + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ k + (M_hi + 1))
      have hsq_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + (M_hi + 1) : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle_k 2
      have hstep :
          (N : ℝ) * (90000 * hux_B / ((N : ℝ) ^ 2 * ((k + (M_hi + 1) : ℕ) : ℝ) ^ 2)) ≤
            (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have h1 : (N : ℝ) * (90000 * hux_B / ((N : ℝ) ^ 2 * ((k + (M_hi + 1) : ℕ) : ℝ) ^ 2)) =
            (90000 * hux_B / (N : ℝ)) * (((k + (M_hi + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
          field_simp [hNpos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq_le) (by positivity)
      exact le_trans hmul hstep
    exact (summable_nat_add_iff (M_hi + 1)).mp htail
  have hsum_neg_norm : Summable (fun n : ℕ => ‖𝓕 f (-(n : ℤ) : ℝ)‖) := by
    have hdom : Summable (fun k : ℕ =>
        (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      hux_summable_inv_sq_succ.mul_left _
    have hshift : Summable (fun k : ℕ => ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      have hnorm : ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖ =
          (N : ℝ) * ‖gmHhat τ (-(((k + 1 : ℕ) : ℝ) * (N : ℝ)))‖ := by
        have := hFf_eq (-((k + 1 : ℕ) : ℤ))
        simp only [Int.cast_neg, Int.cast_natCast, neg_mul] at this ⊢
        rw [this, norm_mul, Complex.norm_natCast]
      rw [hnorm]
      have hb := hbound_neg k
      have hmul := mul_le_mul_of_nonneg_left hb hNpos.le
      have hEq : (N : ℝ) * (90000 * hux_B / ((N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) =
          (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        field_simp [hNpos.ne']
      rwa [hEq] at hmul
    exact (summable_nat_add_iff 1).mp (by simpa using hshift)
  have hsum_int_norm : Summable (fun m : ℤ => ‖𝓕 f (m : ℝ)‖) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_pos_norm, hsum_neg_norm⟩
  have hsum_int : Summable (fun m : ℤ => 𝓕 f (m : ℝ)) := Summable.of_norm hsum_int_norm
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont
    (by norm_num : (1 : ℝ) < 2) hf_bigO hsum_int 0
  have hfourier0 : ∀ n : ℤ, fourier n ((0 : ℝ) : UnitAddCircle) = 1 := by
    intro n
    simp [fourier_apply]
  simp_rw [zero_add, hfourier0, mul_one] at hpoisson
  have hmain_le : ‖gmSmoothW N τ‖ ≤ ∑' m : ℤ, ‖𝓕 f (m : ℝ)‖ := by
    rw [hux_poisson_lhs_norm N hN τ]
    change ‖∑' n : ℤ, f (n : ℝ)‖ ≤ _
    rw [hpoisson]
    exact norm_tsum_le_tsum_norm hsum_int_norm
  have hsplit_int :
      (∑' m : ℤ, ‖𝓕 f (m : ℝ)‖) =
        ‖𝓕 f 0‖ + (∑' k : ℕ, ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) +
          (∑' k : ℕ, ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖) := by
    have h := tsum_int_eq_zero_add_tsum_pnat hsum_int_norm
    have hp1 : (∑' n : ℕ+, ‖𝓕 f (((n : ℕ) : ℤ) : ℝ)‖) = ∑' k : ℕ, ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖ := by
      have ht := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => ‖𝓕 f ((k : ℤ) : ℝ)‖)
      simpa only [Int.cast_natCast] using ht
    have hp2 : (∑' n : ℕ+, ‖𝓕 f ((-((n : ℕ) : ℤ) : ℤ) : ℝ)‖) =
        ∑' k : ℕ, ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖ := by
      have ht := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => ‖𝓕 f ((-(k : ℤ) : ℤ) : ℝ)‖)
      exact ht
    rw [h, hp1, hp2, Int.cast_zero]
  -- Piece 1: m = 0
  have hpiece0 : ‖𝓕 f 0‖ ≤ (1620000 * hux_B) * ((N : ℝ) / (1 + τ ^ 2)) := by
    have heq := hFf_eq 0
    simp only [Int.cast_zero, zero_mul] at heq
    rw [heq, norm_mul, Complex.norm_natCast]
    have h1 := mul_le_mul_of_nonneg_left hbound_zero hNpos.le
    have h2 : 1 + τ ^ 2 ≤ 2 * τ ^ 2 := by nlinarith
    have h3 : 1 / τ ^ 2 ≤ 2 / (1 + τ ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hτpos) (by positivity)]
      linarith
    have hstep : (810000 * hux_B * (N : ℝ)) * (1 / τ ^ 2) ≤
        (810000 * hux_B * (N : ℝ)) * (2 / (1 + τ ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : (N : ℝ) * (810000 * hux_B / τ ^ 2) = (810000 * hux_B * (N : ℝ)) * (1 / τ ^ 2) := by
      ring
    have h5 : (1620000 * hux_B) * ((N : ℝ) / (1 + τ ^ 2)) =
        (810000 * hux_B * (N : ℝ)) * (2 / (1 + τ ^ 2)) := by ring
    linarith
  -- Piece 2: m < 0
  have hpiece_neg : (∑' k : ℕ, ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖) ≤
      180000 * hux_B * Real.sqrt τ := by
    have hdom : Summable (fun k : ℕ =>
        (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      hux_summable_inv_sq_succ.mul_left _
    have hsum_k : Summable (fun k : ℕ => ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖) := by
      have h := (summable_nat_add_iff 1).mpr hsum_neg_norm
      simpa using h
    have hle1 : (∑' k : ℕ, ‖𝓕 f (-((k + 1 : ℕ) : ℤ) : ℝ)‖) ≤
        ∑' k : ℕ, (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine hsum_k.tsum_le_tsum (fun k => ?_) hdom
      have heq := hFf_eq (-((k + 1 : ℕ) : ℤ))
      simp only [Int.cast_neg, Int.cast_natCast, neg_mul] at heq ⊢
      rw [heq, norm_mul, Complex.norm_natCast]
      have hb := hbound_neg k
      have hmul := mul_le_mul_of_nonneg_left hb hNpos.le
      have hrew : (N : ℝ) * (90000 * hux_B / ((N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) =
          (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        field_simp [hNpos.ne']
      rwa [hrew] at hmul
    rw [tsum_mul_left] at hle1
    have hle2 : (90000 * hux_B / (N : ℝ)) * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
        (90000 * hux_B / (N : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left hux_tsum_inv_sq_succ_le_two (by positivity)
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hsq_ge : (1 : ℝ) ≤ Real.sqrt τ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hτ
    have hle3 : (90000 * hux_B / (N : ℝ)) * 2 ≤ 180000 * hux_B * Real.sqrt τ := by
      have hdiv : 180000 * hux_B / (N : ℝ) ≤ 180000 * hux_B :=
        div_le_self (by positivity) hN_ge
      have hEq : (90000 * hux_B / (N : ℝ)) * 2 = 180000 * hux_B / (N : ℝ) := by ring
      nlinarith [hux_B_pos, hsq_ge, hEq]
    exact le_trans hle1 (le_trans hle2 hle3)
  -- Piece 3: m ≥ 1 split at M_hi
  have hsum_pos_shift : Summable (fun k : ℕ => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) :=
    (summable_nat_add_iff 1).mpr hsum_pos_norm
  have hsplit_pos :
      (∑' k : ℕ, ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) =
        Finset.sum (Finset.range M_hi) (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) +
          ∑' k : ℕ, ‖𝓕 f (((k + M_hi + 1 : ℕ) : ℝ))‖ :=
    (hsum_pos_shift.sum_add_tsum_nat_add M_hi).symm
  -- Piece 3a: tail m > M_hi
  have hpiece_hi : (∑' k : ℕ, ‖𝓕 f (((k + M_hi + 1 : ℕ) : ℝ))‖) ≤
      180000 * hux_B * Real.sqrt τ := by
    have hdom : Summable (fun k : ℕ =>
        (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      hux_summable_inv_sq_succ.mul_left _
    have hsum_tail : Summable (fun k : ℕ => ‖𝓕 f (((k + M_hi + 1 : ℕ) : ℝ))‖) :=
      (summable_nat_add_iff M_hi).mpr hsum_pos_shift
    have hle1 : (∑' k : ℕ, ‖𝓕 f (((k + M_hi + 1 : ℕ) : ℝ))‖) ≤
        ∑' k : ℕ, (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine hsum_tail.tsum_le_tsum (fun k => ?_) hdom
      have heq := hFf_eq ((k + M_hi + 1 : ℕ) : ℤ)
      simp only [Int.cast_natCast] at heq
      rw [heq, norm_mul, Complex.norm_natCast]
      have hb := hbound_hi (k + M_hi + 1) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hb hNpos.le
      have hle_k : ((k + 1 : ℕ) : ℝ) ≤ ((k + M_hi + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ k + M_hi + 1)
      have hsq_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + M_hi + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle_k 2
      have hstep :
          (N : ℝ) * (90000 * hux_B / ((N : ℝ) ^ 2 * ((k + M_hi + 1 : ℕ) : ℝ) ^ 2)) ≤
            (90000 * hux_B / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have h1 : (N : ℝ) * (90000 * hux_B / ((N : ℝ) ^ 2 * ((k + M_hi + 1 : ℕ) : ℝ) ^ 2)) =
            (90000 * hux_B / (N : ℝ)) * (((k + M_hi + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          field_simp [hNpos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq_le) (by positivity)
      exact le_trans hmul hstep
    rw [tsum_mul_left] at hle1
    have hle2 := mul_le_mul_of_nonneg_left hux_tsum_inv_sq_succ_le_two
      (by positivity : 0 ≤ 90000 * hux_B / (N : ℝ))
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hsq_ge : (1 : ℝ) ≤ Real.sqrt τ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ
    have hle3 : (90000 * hux_B / (N : ℝ)) * 2 ≤ 180000 * hux_B * Real.sqrt τ := by
      have hdiv : 180000 * hux_B / (N : ℝ) ≤ 180000 * hux_B :=
        div_le_self (by positivity) hN_ge
      have hEq : (90000 * hux_B / (N : ℝ)) * 2 = 180000 * hux_B / (N : ℝ) := by ring
      nlinarith [hux_B_pos, hsq_ge, hEq]
    exact le_trans hle1 (le_trans hle2 hle3)
  -- Piece 3b: finite sum 1 ≤ m ≤ M_hi, split at M_lo
  have hpiece_fin :
      Finset.sum (Finset.range M_hi) (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) ≤
        3240000 * hux_B * Real.sqrt τ + 2 * (2 + 36 * (4 + 3 * hux_B)) * Real.sqrt τ := by
    let Slo := (Finset.range M_hi).filter (fun k => k + 1 ≤ M_lo)
    let Smid := (Finset.range M_hi).filter (fun k => M_lo < k + 1)
    have hsp : Finset.range M_hi = Slo ∪ Smid := by
      ext k
      simp only [Slo, Smid, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hdj : Disjoint Slo Smid := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    rw [hsp, Finset.sum_union hdj]
    have hlo_sum :
        Finset.sum Slo (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) ≤ 3240000 * hux_B * Real.sqrt τ := by
      have hterm : ∀ k ∈ Slo,
          ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖ ≤ (N : ℝ) * (3240000 * hux_B / τ ^ 2) := by
        intro k hk
        have heq := hFf_eq ((k + 1 : ℕ) : ℤ)
        simp only [Int.cast_natCast] at heq
        rw [heq, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (hbound_lo (k + 1) (by omega) (Finset.mem_filter.mp hk).2) hNpos.le
      have hcard : (Slo.card : ℝ) ≤ τ / (N : ℝ) := by
        have hsub : Slo ⊆ Finset.range M_lo := by
          intro k hk
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hk).2
          omega
        have hc1 : (Slo.card : ℝ) ≤ (M_lo : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
        have hc2 : (M_lo : ℝ) ≤ τ / (12 * Real.pi * (N : ℝ)) := Nat.floor_le (by positivity)
        have hc3 : τ / (12 * Real.pi * (N : ℝ)) ≤ τ / (N : ℝ) :=
          div_le_div_of_nonneg_left hτpos.le hNpos (by nlinarith [hpi_gt, hNpos])
        exact le_trans hc1 (le_trans hc2 hc3)
      have h1 : Finset.sum Slo (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) ≤
          (Slo.card : ℝ) * ((N : ℝ) * (3240000 * hux_B / τ ^ 2)) := by
        calc
          Finset.sum Slo (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖)
              ≤ Finset.sum Slo (fun _ => (N : ℝ) * (3240000 * hux_B / τ ^ 2)) :=
                Finset.sum_le_sum hterm
          _ = (Slo.card : ℝ) * ((N : ℝ) * (3240000 * hux_B / τ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (Slo.card : ℝ) * ((N : ℝ) * (3240000 * hux_B / τ ^ 2)) ≤
          (τ / (N : ℝ)) * ((N : ℝ) * (3240000 * hux_B / τ ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have h3 : (τ / (N : ℝ)) * ((N : ℝ) * (3240000 * hux_B / τ ^ 2)) =
          3240000 * hux_B / τ := by
        field_simp [hNpos.ne', hτpos.ne']
      have hsq_ge : (1 : ℝ) ≤ Real.sqrt τ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ
      have h4 : 3240000 * hux_B / τ ≤ 3240000 * hux_B * Real.sqrt τ := by
        have hdiv : 3240000 * hux_B / τ ≤ 3240000 * hux_B := div_le_self (by positivity) hτ
        nlinarith [hux_B_pos, hsq_ge]
      linarith
    have hmid_sum :
        Finset.sum Smid (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) ≤
          2 * (2 + 36 * (4 + 3 * hux_B)) * Real.sqrt τ := by
      have hterm : ∀ k ∈ Smid,
          ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖ ≤
            (N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ) := by
        intro k hk
        have heq := hFf_eq ((k + 1 : ℕ) : ℤ)
        simp only [Int.cast_natCast] at heq
        rw [heq, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (hbound_mid (k + 1) (Finset.mem_filter.mp hk).2) hNpos.le
      have hcard : (Smid.card : ℝ) ≤ 2 * τ / (N : ℝ) := by
        have hc1 : (Smid.card : ℝ) ≤ (M_hi : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _))
            (by rw [Finset.card_range])
        have hc2 : (M_hi : ℝ) ≤ 4 * τ / (Real.pi * (N : ℝ)) := Nat.floor_le (by positivity)
        have hc3 : 4 * τ / (Real.pi * (N : ℝ)) ≤ 2 * τ / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNpos]
          have hτN : 0 < τ * (N : ℝ) := by positivity
          have hEq : 2 * τ * (Real.pi * (N : ℝ)) = 2 * Real.pi * (τ * (N : ℝ)) := by ring
          nlinarith [hpi_gt, hτN, hEq]
        exact le_trans hc1 (le_trans hc2 hc3)
      have hC_nn : 0 ≤ 2 + 36 * (4 + 3 * hux_B) := by linarith [hux_B_pos]
      have h1 : Finset.sum Smid (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖) ≤
          (Smid.card : ℝ) * ((N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ)) := by
        calc
          Finset.sum Smid (fun k => ‖𝓕 f (((k + 1 : ℕ) : ℝ))‖)
              ≤ Finset.sum Smid (fun _ => (N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ)) :=
                Finset.sum_le_sum hterm
          _ = (Smid.card : ℝ) * ((N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (Smid.card : ℝ) * ((N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ)) ≤
          (2 * τ / (N : ℝ)) * ((N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have h3 : (2 * τ / (N : ℝ)) * ((N : ℝ) * ((2 + 36 * (4 + 3 * hux_B)) / Real.sqrt τ)) =
          2 * (2 + 36 * (4 + 3 * hux_B)) * Real.sqrt τ := by
        have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτpos.le
        have hsq_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτpos).ne'
        field_simp [hNpos.ne', hsq_ne]
        nlinarith [hsq]
      linarith
    linarith
  linarith

private lemma hux_smoothW_bound :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ (N : ℕ) (τ : ℝ), 2 ≤ N →
      ‖gmSmoothW N τ‖ ≤ C_W * ((N : ℝ) / (1 + τ ^ 2) + Real.sqrt |τ|) := by
  let C_W : ℝ := 3600000 * hux_B + 2 * (2 + 36 * (4 + 3 * hux_B))
  have hCW_pos : 0 < C_W := by
    simp only [C_W]
    linarith [hux_B_pos]
  refine ⟨C_W, hCW_pos, fun N τ hN => ?_⟩
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      ‖gmSmoothW N t‖ ≤ C_W * ((N : ℝ) / (1 + t ^ 2) + Real.sqrt t) := by
    intro t ht
    rcases lt_or_ge t 1 with hlt | hge
    · have htriv := hux_gmSmoothW_triv N t
      have hden : 1 + t ^ 2 ≤ 2 := by nlinarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdiv : (N : ℝ) / 2 ≤ (N : ℝ) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_left hNpos.le (by positivity) hden
      have hCW6 : 6 ≤ C_W := by
        simp only [C_W]
        linarith [hux_B_ge_one]
      have hsq_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      nlinarith
    · have hpois := hux_gmSmoothW_poisson_bound N hN t hge
      have hNpos : (0 : ℝ) ≤ (N : ℝ) / (1 + t ^ 2) := by positivity
      have h1 : 1620000 * hux_B ≤ C_W := by
        simp only [C_W]
        linarith [hux_B_pos]
      nlinarith
  rcases le_or_gt 0 τ with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact hnonneg τ hpos
  · rw [abs_of_neg hneg, ← hux_gmSmoothW_neg N τ]
    have h := hnonneg (-τ) (by linarith)
    simpa [neg_sq] using h

private lemma hux_sum_inv_one_add_sq_le {R : ℕ} {t : Fin R → ℝ} (hS : IsSep 1 t)
    (S : Finset (Fin R)) (i : Fin R) :
    Finset.sum S (fun j => (1 + (t j - t i) ^ 2)⁻¹) ≤ 5 := by
  classical
  let S0 := S.filter (fun j => j = i)
  let Sgt := S.filter (fun j => t i < t j)
  let Slt := S.filter (fun j => t j < t i)
  have hpart : S = S0 ∪ (Sgt ∪ Slt) := by
    ext j
    simp only [S0, Sgt, Slt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      by_cases hji : j = i
      · exact Or.inl ⟨hj, hji⟩
      · have hsep := hS j i hji
        rcases lt_trichotomy (t j) (t i) with hlt | heq | hgt
        · exact Or.inr (Or.inr ⟨hj, hlt⟩)
        · rw [heq, sub_self, abs_zero] at hsep
          linarith
        · exact Or.inr (Or.inl ⟨hj, hgt⟩)
    · rintro (⟨hj, _⟩ | (⟨hj, _⟩ | ⟨hj, _⟩)) <;> exact hj
  have hdj1 : Disjoint S0 (Sgt ∪ Slt) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have hji := (Finset.mem_filter.mp h1).2
    subst hji
    rcases Finset.mem_union.mp h2 with h | h
    · exact lt_irrefl _ (Finset.mem_filter.mp h).2
    · exact lt_irrefl _ (Finset.mem_filter.mp h).2
  have hdj2 : Disjoint Sgt Slt := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  rw [hpart, Finset.sum_union hdj1, Finset.sum_union hdj2]
  have h0 : Finset.sum S0 (fun j => (1 + (t j - t i) ^ 2)⁻¹) ≤ 1 := by
    have hsub : S0 ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (1 + (t j - t i) ^ 2)⁻¹)
      hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_singleton] at h1
    norm_num at h1
    exact h1
  have hgt_le : Finset.sum Sgt (fun j => (1 + (t j - t i) ^ 2)⁻¹) ≤ 2 := by
    let f : Fin R → ℕ := fun j => Nat.floor (t j - t i)
    have hge1 : ∀ j ∈ Sgt, 1 ≤ t j - t i := by
      intro j hj
      have hgt := (Finset.mem_filter.mp hj).2
      have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hgt
      have hsep := hS j i hne
      rwa [abs_of_pos (sub_pos.mpr hgt)] at hsep
    have hinj : Set.InjOn f (↑Sgt : Set (Fin R)) := by
      intro x hx y hy hxy
      dsimp only [f] at hxy
      by_contra hne
      have hsep := hS x y hne
      have hx0 : 0 ≤ t x - t i := by linarith [hge1 x hx]
      have hy0 : 0 ≤ t y - t i := by linarith [hge1 y hy]
      have hfx1 : (f x : ℝ) ≤ t x - t i := Nat.floor_le hx0
      have hfx2 : t x - t i < (f x : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfy1 : (f y : ℝ) ≤ t y - t i := Nat.floor_le hy0
      have hfy2 : t y - t i < (f y : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfeq : (f x : ℝ) = (f y : ℝ) := by exact_mod_cast hxy
      have habs : |t x - t y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    let K : ℕ := (Sgt.image f).sup id
    have hsub : Sgt.image f ⊆ Finset.Icc 1 K := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have h1 : 1 ≤ f j := Nat.le_floor (by exact_mod_cast hge1 j hj)
      have h2 : f j ≤ K := Finset.le_sup (f := id) hk
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hterm : ∀ j ∈ Sgt, (1 + (t j - t i) ^ 2)⁻¹ ≤ ((f j : ℝ) ^ 2)⁻¹ := by
      intro j hj
      have h1 : 1 ≤ f j := Nat.le_floor (by exact_mod_cast hge1 j hj)
      have hfj_pos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast (by omega : 0 < f j)
      have hfl : (f j : ℝ) ≤ t j - t i := Nat.floor_le (by linarith [hge1 j hj])
      have hsq : (f j : ℝ) ^ 2 ≤ 1 + (t j - t i) ^ 2 := by nlinarith
      exact inv_anti₀ (sq_pos_of_pos hfj_pos) hsq
    calc
      Finset.sum Sgt (fun j => (1 + (t j - t i) ^ 2)⁻¹)
          ≤ Finset.sum Sgt (fun j => ((f j : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hterm
      _ = Finset.sum (Sgt.image f) (fun k => ((k : ℝ) ^ 2)⁻¹) :=
            (Finset.sum_image (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹)
              (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ Finset.sum (Finset.Icc 1 K) (fun k => ((k : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 := hux_sum_inv_sq_le_two K
  have hlt_le : Finset.sum Slt (fun j => (1 + (t j - t i) ^ 2)⁻¹) ≤ 2 := by
    let f : Fin R → ℕ := fun j => Nat.floor (t i - t j)
    have hge1 : ∀ j ∈ Slt, 1 ≤ t i - t j := by
      intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      have hsep := hS i j hne
      rwa [abs_of_pos (sub_pos.mpr hlt)] at hsep
    have hinj : Set.InjOn f (↑Slt : Set (Fin R)) := by
      intro x hx y hy hxy
      dsimp only [f] at hxy
      by_contra hne
      have hsep := hS x y hne
      have hx0 : 0 ≤ t i - t x := by linarith [hge1 x hx]
      have hy0 : 0 ≤ t i - t y := by linarith [hge1 y hy]
      have hfx1 : (f x : ℝ) ≤ t i - t x := Nat.floor_le hx0
      have hfx2 : t i - t x < (f x : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfy1 : (f y : ℝ) ≤ t i - t y := Nat.floor_le hy0
      have hfy2 : t i - t y < (f y : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfeq : (f x : ℝ) = (f y : ℝ) := by exact_mod_cast hxy
      have habs : |t x - t y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    let K : ℕ := (Slt.image f).sup id
    have hsub : Slt.image f ⊆ Finset.Icc 1 K := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have h1 : 1 ≤ f j := Nat.le_floor (by exact_mod_cast hge1 j hj)
      have h2 : f j ≤ K := Finset.le_sup (f := id) hk
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hterm : ∀ j ∈ Slt, (1 + (t j - t i) ^ 2)⁻¹ ≤ ((f j : ℝ) ^ 2)⁻¹ := by
      intro j hj
      have h1 : 1 ≤ f j := Nat.le_floor (by exact_mod_cast hge1 j hj)
      have hfj_pos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast (by omega : 0 < f j)
      have hfl : (f j : ℝ) ≤ t i - t j := Nat.floor_le (by linarith [hge1 j hj])
      have hsq : (f j : ℝ) ^ 2 ≤ 1 + (t j - t i) ^ 2 := by nlinarith
      exact inv_anti₀ (sq_pos_of_pos hfj_pos) hsq
    calc
      Finset.sum Slt (fun j => (1 + (t j - t i) ^ 2)⁻¹)
          ≤ Finset.sum Slt (fun j => ((f j : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hterm
      _ = Finset.sum (Slt.image f) (fun k => ((k : ℝ) ^ 2)⁻¹) :=
            (Finset.sum_image (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹)
              (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ Finset.sum (Finset.Icc 1 K) (fun k => ((k : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 := hux_sum_inv_sq_le_two K
  linarith

private lemma hux_one_le_log_sq {N : ℕ} {T : ℝ} (hN : 2 ≤ N) (hT : 2 ≤ T) :
    (1 : ℝ) ≤ (Real.log ((N : ℝ) * T)) ^ 2 := by
  have hNT : (4 : ℝ) ≤ (N : ℝ) * T := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog_ge : (1 : ℝ) ≤ Real.log ((N : ℝ) * T) := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans hexp.le hNT)
    rwa [Real.log_exp] at h
  nlinarith

theorem huxley_bound :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ (N R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
      2 ≤ N → 2 ≤ T → InIcc T t → IsSep 1 t →
      ∀ V : ℝ, 0 < V → (∀ i : Fin R, V ≤ ‖dirPoly N a (t i)‖) →
      (R : ℝ) ≤ C_H * ((N : ℝ) * dirEnergy N a / V ^ 2 +
        T * (N : ℝ) * (dirEnergy N a) ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6) := by
  obtain ⟨C_W, hCW_pos, hW⟩ := hux_smoothW_bound
  refine ⟨max (10 * C_W) (40 * C_W ^ 3), by positivity, ?_⟩
  intro N R T a t hN hT hI hS V hV hlarge
  set G : ℝ := dirEnergy N a
  have hG_nn : 0 ≤ G := dirEnergy_nonneg N a
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  by_cases hR0 : R = 0
  · rw [hR0, Nat.cast_zero]
    positivity
  · have hR_pos : 0 < R := Nat.pos_of_ne_zero hR0
    have hG_pos : 0 < G := by
      by_contra hle
      push Not at hle
      have hG0 : G = 0 := le_antisymm hle hG_nn
      have ha0 : ∀ n ∈ Finset.Icc (N + 1) (2 * N), a n = 0 := by
        intro n hn
        have hsum0 : Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun m => ‖a m‖ ^ 2) = 0 := hG0
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 n hn
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      let i0 : Fin R := ⟨0, hR_pos⟩
      have hD0 : dirPoly N a (t i0) = 0 := by
        unfold dirPoly
        refine Finset.sum_eq_zero (fun n hn => ?_)
        rw [ha0 n hn, zero_mul]
      have hV0 := hlarge i0
      rw [hD0, norm_zero] at hV0
      linarith
    set T₀ : ℝ := (V ^ 2 / (2 * C_W * G)) ^ 2
    have hT₀_pos : 0 < T₀ := by positivity
    have hsqrt_T₀ : Real.sqrt T₀ = V ^ 2 / (2 * C_W * G) :=
      Real.sqrt_sq (by positivity)
    -- Subinterval bound for any S with diameter ≤ T₀
    have hsub_card : ∀ S : Finset (Fin R),
        (∀ i ∈ S, ∀ j ∈ S, |t j - t i| ≤ T₀) →
        (S.card : ℝ) ≤ 10 * C_W * (N : ℝ) * G / V ^ 2 := by
      intro S hdiam
      by_cases hS0 : S.card = 0
      · rw [hS0, Nat.cast_zero]; positivity
      · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
        let a' : ℕ → ℂ := fun n => if n ∈ Finset.Icc (N + 1) (2 * N) then a n else 0
        let φ : Fin R → ℕ → ℂ := fun i n =>
          ((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (-(t i : ℂ) * Complex.I)
        have ha'_dir : ∀ i : Fin R,
            Finset.sum (Finset.Icc 1 (3 * N)) (fun n => a' n * φ i n) = dirPoly N a (t i) := by
          intro i
          have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (3 * N) := by
            intro n hn
            have hm := Finset.mem_Icc.mp hn
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_subset hsub (fun n _ hnot => by simp only [a', hnot, ↓reduceIte, zero_mul])]
          unfold dirPoly
          refine Finset.sum_congr rfl (fun n hn => ?_)
          have hm := Finset.mem_Icc.mp hn
          have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
            constructor
            · rw [le_div_iff₀ hNpos, one_mul]
              exact_mod_cast (by omega : N ≤ n)
            · rw [div_le_iff₀ hNpos]
              exact_mod_cast hm.2
          simp only [a', φ, hn, ↓reduceIte, gmBump_one_of_mem_Icc hmem, Complex.ofReal_one, one_mul]
        have ha'_energy : Finset.sum (Finset.Icc 1 (3 * N)) (fun n => ‖a' n‖ ^ 2) = G := by
          have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (3 * N) := by
            intro n hn
            have hm := Finset.mem_Icc.mp hn
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_subset hsub (fun n _ hnot => by simp only [a', hnot, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)])]
          unfold G dirEnergy
          refine Finset.sum_congr rfl (fun n hn => by simp only [a', hn, ↓reduceIte])
        have hgram_eq : ∀ i j : Fin R,
            Finset.sum (Finset.Icc 1 (3 * N)) (fun n => φ i n * star (φ j n)) =
              gmSmoothW N (t j - t i) := by
          intro i j
          unfold gmSmoothW
          refine Finset.sum_congr rfl (fun n hn => ?_)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
          have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          simp only [φ]
          rw [star_mul, Complex.star_def, Complex.conj_ofReal,
            Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
            ← Complex.exp_conj, ← Complex.ofReal_log hn_pos.le]
          have hconj_exp :
              (starRingEnd ℂ) ((Real.log (n : ℝ) : ℂ) * (-(t j : ℂ) * Complex.I)) =
                (Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I) := by
            rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
            ring
          rw [hconj_exp]
          have hmul_exp :
              Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(t i : ℂ) * Complex.I)) *
                  Complex.exp ((Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I)) =
                Complex.exp (((t j - t i : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc
            ((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(t i : ℂ) * Complex.I)) *
                (Complex.exp ((Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I)) *
                  ((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ))
                = (((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) ^ 2) *
                    (Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(t i : ℂ) * Complex.I)) *
                      Complex.exp ((Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I))) := by ring
            _ = ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
                  Complex.exp (((t j - t i : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
                  rw [hmul_exp]
                  push_cast
                  rfl
        have hhm := GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_large_values
          S (Finset.Icc 1 (3 * N)) a' φ hV.le (fun i _ => by rw [ha'_dir i]; exact hlarge i)
        rw [ha'_energy] at hhm
        have hgram_bound :
            Finset.sum S (fun i => Finset.sum S (fun j =>
              ‖Finset.sum (Finset.Icc 1 (3 * N)) (fun n => φ i n * star (φ j n))‖)) ≤
              C_W * (5 * (N : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 * Real.sqrt T₀) := by
          have h1 :
              Finset.sum S (fun i => Finset.sum S (fun j =>
                ‖Finset.sum (Finset.Icc 1 (3 * N)) (fun n => φ i n * star (φ j n))‖)) ≤
                Finset.sum S (fun i => Finset.sum S (fun j =>
                  C_W * ((N : ℝ) / (1 + (t j - t i) ^ 2) + Real.sqrt T₀))) := by
            refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
            rw [hgram_eq i j]
            refine le_trans (hW N (t j - t i) hN) ?_
            refine mul_le_mul_of_nonneg_left ?_ hCW_pos.le
            have hsq := Real.sqrt_le_sqrt (hdiam i hi j hj)
            linarith
          have h2 :
              Finset.sum S (fun i => Finset.sum S (fun j =>
                C_W * ((N : ℝ) / (1 + (t j - t i) ^ 2) + Real.sqrt T₀))) ≤
                C_W * (5 * (N : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 * Real.sqrt T₀) := by
            have hdirect :
                Finset.sum S (fun i => Finset.sum S (fun j =>
                  C_W * ((N : ℝ) / (1 + (t j - t i) ^ 2) + Real.sqrt T₀))) =
                  C_W * ((N : ℝ) * Finset.sum S (fun i => Finset.sum S (fun j => (1 + (t j - t i) ^ 2)⁻¹)) +
                    (S.card : ℝ) ^ 2 * Real.sqrt T₀) := by
              have hstep_a :
                  Finset.sum S (fun i => Finset.sum S (fun j =>
                    C_W * ((N : ℝ) / (1 + (t j - t i) ^ 2) + Real.sqrt T₀))) =
                    C_W * Finset.sum S (fun i => Finset.sum S (fun j =>
                      (N : ℝ) / (1 + (t j - t i) ^ 2) + Real.sqrt T₀)) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
              rw [hstep_a]
              congr 1
              have hstep_b :
                  Finset.sum S (fun i => Finset.sum S (fun j =>
                    (N : ℝ) / (1 + (t j - t i) ^ 2) + Real.sqrt T₀)) =
                    Finset.sum S (fun i =>
                      (N : ℝ) * Finset.sum S (fun j => (1 + (t j - t i) ^ 2)⁻¹) +
                        (S.card : ℝ) * Real.sqrt T₀) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
                congr 1
              rw [hstep_b, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              ring
            rw [hdirect]
            refine mul_le_mul_of_nonneg_left ?_ hCW_pos.le
            have hsum5 :
                Finset.sum S (fun i => Finset.sum S (fun j => (1 + (t j - t i) ^ 2)⁻¹)) ≤
                  5 * (S.card : ℝ) := by
              calc
                Finset.sum S (fun i => Finset.sum S (fun j => (1 + (t j - t i) ^ 2)⁻¹))
                    ≤ Finset.sum S (fun _ => (5 : ℝ)) :=
                      Finset.sum_le_sum (fun i _ => hux_sum_inv_one_add_sq_le hS S i)
                _ = 5 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            nlinarith [hNpos]
          exact le_trans h1 h2
        have hcomb :
            (S.card : ℝ) ^ 2 * V ^ 2 ≤
              G * (C_W * (5 * (N : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 * Real.sqrt T₀)) :=
          le_trans hhm (mul_le_mul_of_nonneg_left hgram_bound hG_nn)
        have hcancel : G * (C_W * Real.sqrt T₀) = V ^ 2 / 2 := by
          rw [hsqrt_T₀]
          field_simp [hCW_pos.ne', hG_pos.ne']
        have hlin : (S.card : ℝ) * ((S.card : ℝ) * (V ^ 2 / 2)) ≤
            (S.card : ℝ) * (5 * C_W * (N : ℝ) * G) := by
          nlinarith [hcomb, hcancel]
        have hdiv := le_of_mul_le_mul_left hlin hS_pos
        rw [le_div_iff₀ (sq_pos_of_pos hV)]
        linarith
    -- Tile [0, T] into M = floor (T / T₀) + 1 blocks of length T₀
    let M : ℕ := Nat.floor (T / T₀) + 1
    let blk : ℕ → Finset (Fin R) := fun k =>
      Finset.univ.filter (fun i : Fin R => (k : ℝ) * T₀ ≤ t i ∧ t i ≤ ((k : ℝ) + 1) * T₀)
    have hcover : (Finset.univ : Finset (Fin R)) ⊆ (Finset.range M).biUnion blk := by
      intro i _
      let k : ℕ := Nat.floor (t i / T₀)
      have hti0 : 0 ≤ t i / T₀ := div_nonneg (hI i).1 hT₀_pos.le
      have hk_lt : k < M := by
        have hle : t i / T₀ ≤ T / T₀ := div_le_div_of_nonneg_right (hI i).2 hT₀_pos.le
        have hfl : k ≤ Nat.floor (T / T₀) := Nat.floor_mono hle
        omega
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩⟩
      · exact (le_div_iff₀ hT₀_pos).mp (Nat.floor_le hti0)
      · exact (div_le_iff₀ hT₀_pos).mp (le_of_lt (Nat.lt_floor_add_one _))
    have hcard_R : (R : ℝ) ≤ (M : ℝ) * (10 * C_W * (N : ℝ) * G / V ^ 2) := by
      have hc1 : R ≤ Finset.sum (Finset.range M) (fun k => (blk k).card) := by
        have h := le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
        simpa only [Finset.card_univ, Fintype.card_fin] using h
      have hc2 : (R : ℝ) ≤ Finset.sum (Finset.range M) (fun k => ((blk k).card : ℝ)) := by
        exact_mod_cast hc1
      have hc3 : Finset.sum (Finset.range M) (fun k => ((blk k).card : ℝ)) ≤
          Finset.sum (Finset.range M) (fun _ => 10 * C_W * (N : ℝ) * G / V ^ 2) := by
        refine Finset.sum_le_sum (fun k _ => hsub_card (blk k) (fun i hi j hj => ?_))
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc3
      exact le_trans hc2 hc3
    have hM_le : (M : ℝ) ≤ T / T₀ + 1 := by
      have hfl : (Nat.floor (T / T₀) : ℝ) ≤ T / T₀ := Nat.floor_le (by positivity)
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith
    have hbound1 : (R : ℝ) ≤
        10 * C_W * ((N : ℝ) * G / V ^ 2) + 40 * C_W ^ 3 * (T * (N : ℝ) * G ^ 3 / V ^ 6) := by
      have hmul := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ 10 * C_W * (N : ℝ) * G / V ^ 2)
      have hEq : (T / T₀ + 1) * (10 * C_W * (N : ℝ) * G / V ^ 2) =
          10 * C_W * ((N : ℝ) * G / V ^ 2) + 40 * C_W ^ 3 * (T * (N : ℝ) * G ^ 3 / V ^ 6) := by
        simp only [T₀]
        field_simp [hV.ne', hCW_pos.ne', hG_pos.ne']
        ring
      linarith
    have hlog1 : (1 : ℝ) ≤ (Real.log ((N : ℝ) * T)) ^ 2 := hux_one_le_log_sq hN hT
    have hterm2_le :
        T * (N : ℝ) * G ^ 3 / V ^ 6 ≤
          T * (N : ℝ) * G ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6 := by
      have hnn : 0 ≤ T * (N : ℝ) * G ^ 3 / V ^ 6 := by positivity
      have h1 : T * (N : ℝ) * G ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6 =
          (T * (N : ℝ) * G ^ 3 / V ^ 6) * (Real.log ((N : ℝ) * T)) ^ 2 := by ring
      rw [h1]
      nlinarith
    have hC1 : 10 * C_W ≤ max (10 * C_W) (40 * C_W ^ 3) := le_max_left _ _
    have hC2 : 40 * C_W ^ 3 ≤ max (10 * C_W) (40 * C_W ^ 3) := le_max_right _ _
    have hA_nn : 0 ≤ (N : ℝ) * G / V ^ 2 := by positivity
    have hB_nn : 0 ≤ T * (N : ℝ) * G ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6 := by positivity
    have hfinal :
        10 * C_W * ((N : ℝ) * G / V ^ 2) + 40 * C_W ^ 3 * (T * (N : ℝ) * G ^ 3 / V ^ 6) ≤
          max (10 * C_W) (40 * C_W ^ 3) *
            ((N : ℝ) * G / V ^ 2 +
              T * (N : ℝ) * G ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6) := by
      nlinarith [mul_le_mul_of_nonneg_right hC1 hA_nn,
        mul_le_mul_of_nonneg_right hC2 hB_nn,
        mul_le_mul_of_nonneg_left hterm2_le (by positivity : 0 ≤ 40 * C_W ^ 3)]
    exact le_trans hbound1 hfinal

end
end GMProof
-- END huxley_bound
