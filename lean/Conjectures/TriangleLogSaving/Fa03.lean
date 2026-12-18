import Mathlib

namespace Fa03Aux

open Real Complex MeasureTheory Filter Topology

private lemma integrableOn_exp_neg_two_Ioi :
    IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
  simpa [mul_comm] using this

private lemma integral_Ioi_exp_neg_two_mul_cos (d : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos (d * t)) = 2 / (4 + d ^ 2) := by
  let a : ℂ := -(2 : ℂ) + Complex.I * (d : ℂ)
  have ha_ne : a ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [a] at hre
  let f : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ))
  let F : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ)) / a
  have hder : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t :=
      h1.cexp
    exact (h2.div_const a).congr_deriv (by simp [f, mul_div_cancel_right₀ _ ha_ne])
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine integrableOn_exp_neg_two_Ioi.mono' (by dsimp only [f]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [f]
    rw [Complex.norm_exp]
    have hre : (a * (t : ℂ)).re = -2 * t := by
      simp [a, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
  have hF_tendsto_top : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖F t‖) = fun t : ℝ => Real.exp (-2 * t) / ‖a‖ := by
      ext t
      dsimp only [F]
      rw [norm_div, Complex.norm_exp]
      have hre : (a * (t : ℂ)).re = -2 * t := by
        simp [a, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
    rw [hnorm]
    have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    simpa using hexp.div_const ‖a‖
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder hf_int hF_tendsto_top
  have hre_int : (∫ t in Set.Ioi (0 : ℝ), (f t).re) = (∫ t in Set.Ioi (0 : ℝ), f t).re :=
    Complex.reCLM.integral_comp_comm hf_int
  have hfre : ∀ t : ℝ, (f t).re = Real.exp (-2 * t) * Real.cos (d * t) := by
    intro t
    dsimp only [f, a]
    rw [show (-(2 : ℂ) + Complex.I * (d : ℂ)) * (t : ℂ) =
      ((-2 * t : ℝ) : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hF0 : (0 - F 0).re = 2 / (4 + d ^ 2) := by
    dsimp only [F, a]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, Complex.neg_re,
      one_div, Complex.inv_re]
    have hre : (-(2 : ℂ) + Complex.I * (d : ℂ)).re = -2 := by simp
    have him : (-(2 : ℂ) + Complex.I * (d : ℂ)).im = d := by simp
    have hns : Complex.normSq (-(2 : ℂ) + Complex.I * (d : ℂ)) = 4 + d ^ 2 := by
      rw [Complex.normSq_apply, hre, him]; ring
    rw [hre, hns]
    ring
  calc (∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos (d * t))
      = ∫ t in Set.Ioi (0 : ℝ), (f t).re := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro t _; exact (hfre t).symm
    _ = (∫ t in Set.Ioi (0 : ℝ), f t).re := hre_int
    _ = (0 - F 0).re := by rw [hint]
    _ = 2 / (4 + d ^ 2) := hF0

private lemma weighted_sum_cos_diff_nonneg (S : Finset ℝ) (m : ℝ → ℝ) (s : ℝ) :
    0 ≤ ∑ y ∈ S, ∑ z ∈ S, m y * m z * Real.cos (s * (y - z)) := by
  have heq : (∑ y ∈ S, ∑ z ∈ S, m y * m z * Real.cos (s * (y - z))) =
      (∑ y ∈ S, m y * Real.cos (s * y)) ^ 2 + (∑ y ∈ S, m y * Real.sin (s * y)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro z _
    rw [mul_sub, Real.cos_sub]
    ring
  rw [heq]
  positivity

private lemma finite_zeros_on_Icc (T : ℝ) :
    Set.Finite {y : ℝ | y ∈ Set.Icc (0 : ℝ) T ∧ riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0} := by
  let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let Z : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) T ∧ riemannZeta (ρ y) = 0}
  by_contra hinf
  have hZinf : Z.Infinite := hinf
  haveI : Infinite Z := hZinf.to_subtype
  let u : ℕ → ℝ := fun k => (Infinite.natEmbedding Z k : ℝ)
  have hu_inj : Function.Injective u := Subtype.val_injective.comp (Infinite.natEmbedding Z).injective
  have hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) T := fun k => (Infinite.natEmbedding Z k).2.1
  have hu_zero : ∀ k, riemannZeta (ρ (u k)) = 0 := fun k => (Infinite.natEmbedding Z k).2.2
  obtain ⟨y₀, hy₀_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hu_mem
  have hv_inj : Function.Injective (u ∘ φ) := hu_inj.comp hφ_mono.injective
  have hρ_inj : Function.Injective ρ := by
    intro y₁ y₂ h
    have him := congrArg Complex.im h
    simpa [ρ] using him
  have hρ_cont : Continuous ρ := by dsimp only [ρ]; fun_prop
  have hfreq : ∃ᶠ z in 𝓝[≠] (ρ y₀), riemannZeta z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, hVmem, hVU⟩ := hU
    have htend : Tendsto (fun k => ρ (u (φ k))) atTop (𝓝 (ρ y₀)) :=
      (hρ_cont.continuousAt.tendsto).comp hφ_tend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (hVopen.mem_nhds hVmem))
    have hne_exists : ∃ k ≥ N, u (φ k) ≠ y₀ := by
      by_cases h0 : u (φ N) = y₀
      · refine ⟨N + 1, Nat.le_succ N, ?_⟩
        intro h1
        have := hv_inj (h1.trans h0.symm)
        omega
      · exact ⟨N, le_rfl, h0⟩
    obtain ⟨k, hkN, hk_ne⟩ := hne_exists
    refine ⟨ρ (u (φ k)), hVU ⟨hN k hkN, ?_⟩, hu_zero (φ k)⟩
    intro heq
    exact hk_ne (hρ_inj heq)
  have hdiff : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have hanal : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ :=
    hdiff.analyticOnNhd isOpen_compl_singleton
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  have hρy₀_mem : ρ y₀ ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp [ρ] at hre
  have heq0 := hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hρy₀_mem hfreq
  have h2_mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have hz2 : riemannZeta 2 = 0 := heq0 h2_mem
  exact riemannZeta_ne_zero_of_one_lt_re (s := 2) (by norm_num) hz2

private lemma integral_fejer_cos (u : ℝ) :
    0 ≤ ∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (u * a) := by
  let g : ℝ → ℝ := fun a => (1 - |a|) * Real.cos (u * a)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hsplit : (∫ a in (-1 : ℝ)..1, g a) = (∫ a in (-1 : ℝ)..0, g a) + ∫ a in (0 : ℝ)..1, g a :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)).symm
  have hneg : (∫ a in (-1 : ℝ)..0, g a) = ∫ a in (0 : ℝ)..1, g a := by
    have h1 := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro a _
    dsimp only [g]
    rw [abs_neg, mul_neg, Real.cos_neg]
  have h01 : (∫ a in (0 : ℝ)..1, g a) = ∫ a in (0 : ℝ)..1, (1 - a) * Real.cos (u * a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le (by norm_num)] at ha
    dsimp only [g]
    rw [abs_of_nonneg ha.1]
  rw [hsplit, hneg, h01]
  have hnn : 0 ≤ ∫ a in (0 : ℝ)..1, (1 - a) * Real.cos (u * a) := by
    by_cases hu : u = 0
    · subst hu
      simp only [zero_mul, Real.cos_zero, mul_one]
      have hder : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - a) a := by
        intro a _
        have h1 := hasDerivAt_id a
        have h2 := (hasDerivAt_pow 2 a).div_const 2
        refine (h1.sub h2).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous fun a : ℝ => 1 - a).intervalIntegrable 0 1)]
      norm_num
    · let F : ℝ → ℝ := fun a => (1 - a) * Real.sin (u * a) / u - Real.cos (u * a) / u ^ 2
      have hder : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - a) * Real.cos (u * a)) a := by
        intro a _
        have hlin : HasDerivAt (fun t : ℝ => u * t) u a := by
          simpa using (hasDerivAt_id a).const_mul u
        have hsin : HasDerivAt (fun t : ℝ => Real.sin (u * t)) (Real.cos (u * a) * u) a :=
          (Real.hasDerivAt_sin (u * a)).comp a hlin
        have hcos : HasDerivAt (fun t : ℝ => Real.cos (u * t)) (-Real.sin (u * a) * u) a :=
          (Real.hasDerivAt_cos (u * a)).comp a hlin
        have h1ma : HasDerivAt (fun t : ℝ => 1 - t) (-1) a :=
          (hasDerivAt_id a).const_sub 1
        have h1 := (h1ma.mul hsin).div_const u
        have h2 := hcos.div_const (u ^ 2)
        refine (h1.sub h2).congr_deriv ?_
        field_simp [hu]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous fun a : ℝ => (1 - a) * Real.cos (u * a)).intervalIntegrable 0 1)]
      dsimp only [F]
      rw [sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero, Real.sin_zero, mul_zero,
        zero_div, Real.cos_zero, zero_sub, sub_neg_eq_add]
      have h1 : -(Real.cos u / u ^ 2) + 1 / u ^ 2 = (1 - Real.cos u) / u ^ 2 := by ring
      rw [h1]
      exact div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg u)
  linarith

private lemma integral_fejer_sin (u : ℝ) :
    (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.sin (u * a)) = 0 := by
  let g : ℝ → ℝ := fun a => (1 - |a|) * Real.sin (u * a)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hsplit : (∫ a in (-1 : ℝ)..1, g a) = (∫ a in (-1 : ℝ)..0, g a) + ∫ a in (0 : ℝ)..1, g a :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)).symm
  have hneg : (∫ a in (-1 : ℝ)..0, g a) = -(∫ a in (0 : ℝ)..1, g a) := by
    have h1 := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro a _
    dsimp only [g]
    rw [abs_neg, mul_neg, Real.sin_neg]
    ring
  rw [hsplit, hneg]
  ring

private lemma integral_Icc_fejer_eq (f : ℝ → ℝ) :
    (∫ a : ℝ, f a * max (0 : ℝ) (1 - |a|)) = ∫ a in (-1 : ℝ)..1, f a * (1 - |a|) := by
  have hsupp : Function.support (fun a : ℝ => f a * max (0 : ℝ) (1 - |a|)) ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro a ha
    rw [Function.mem_support] at ha
    have hmax : max (0 : ℝ) (1 - |a|) ≠ 0 := fun h => ha (by rw [h, mul_zero])
    have hlt : 0 < 1 - |a| := by
      by_contra hle
      push Not at hle
      exact hmax (max_eq_left hle)
    have habs : |a| < 1 := by linarith
    rw [abs_lt] at habs
    exact ⟨habs.1, habs.2.le⟩
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1 : ℝ) 1)
    (fun a ha => by
      by_contra hne
      exact ha (hsupp hne)),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le (by norm_num)] at ha
  have habs : |a| ≤ 1 := abs_le.mpr ha
  dsimp only
  rw [max_eq_right (by linarith)]

private lemma integral_mont_fejer_le (T : ℝ) (hT : 2 ≤ T) :
    (∫ α in (-1 : ℝ)..1, (Real.rpow T (-2 * |α|) * Real.log T + |α|) * (1 - |α|)) ≤ 4 / 3 := by
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  let L : ℝ := Real.log T
  let g : ℝ → ℝ := fun α => (Real.rpow T (-2 * |α|) * L + |α|) * (1 - |α|)
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact ((continuous_const.rpow (continuous_const.mul continuous_abs)
      (fun _ => Or.inl hTpos.ne')).mul continuous_const |>.add continuous_abs).mul
      (continuous_const.sub continuous_abs)
  have hsplit : (∫ α in (-1 : ℝ)..1, g α) = (∫ α in (-1 : ℝ)..0, g α) + ∫ α in (0 : ℝ)..1, g α :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)).symm
  have hneg : (∫ α in (-1 : ℝ)..0, g α) = ∫ α in (0 : ℝ)..1, g α := by
    have h1 := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro α _
    dsimp only [g]
    rw [abs_neg]
  have h01_le : (∫ α in (0 : ℝ)..1, g α) ≤ 2 / 3 := by
    have hle_pt : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        g α ≤ Real.exp (-2 * L * α) * L + (α - α ^ 2) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num)] at hα
      dsimp only [g]
      rw [abs_of_nonneg hα.1]
      have hrp : Real.rpow T (-2 * α) = Real.exp (-2 * L * α) := by
        change T ^ (-2 * α) = _
        rw [Real.rpow_def_of_pos hTpos]
        dsimp only [L]
        congr 1; ring
      rw [hrp]
      have hterm1 : Real.exp (-2 * L * α) * L * (1 - α) ≤ Real.exp (-2 * L * α) * L := by
        have hnn : 0 ≤ Real.exp (-2 * L * α) * L := mul_nonneg (Real.exp_nonneg _) hLpos.le
        nlinarith [hα.1]
      nlinarith
    have hrhs_cont : Continuous (fun α : ℝ => Real.exp (-2 * L * α) * L + (α - α ^ 2)) := by fun_prop
    have hmono : (∫ α in (0 : ℝ)..1, g α) ≤
        ∫ α in (0 : ℝ)..1, (Real.exp (-2 * L * α) * L + (α - α ^ 2)) :=
      intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable 0 1)
        (hrhs_cont.intervalIntegrable 0 1) (fun α hα => hle_pt α (by rw [Set.uIcc_of_le (by norm_num)]; exact hα))
    have hder : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -Real.exp (-2 * L * t) / 2 + t ^ 2 / 2 - t ^ 3 / 3)
          (Real.exp (-2 * L * α) * L + (α - α ^ 2)) α := by
      intro α _
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-2 * L * t))
          (Real.exp (-2 * L * α) * (-2 * L)) α := by
        have hl : HasDerivAt (fun t : ℝ => -2 * L * t) (-2 * L) α := by
          simpa using (hasDerivAt_id α).const_mul (-2 * L)
        exact hl.exp
      have h1 := (hexp.neg).div_const 2
      have h2 := (hasDerivAt_pow 2 α).div_const 2
      have h3 := (hasDerivAt_pow 3 α).div_const 3
      refine ((h1.add h2).sub h3).congr_deriv ?_
      ring
    have heval : (∫ α in (0 : ℝ)..1, (Real.exp (-2 * L * α) * L + (α - α ^ 2))) =
        2 / 3 - Real.exp (-2 * L) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hrhs_cont.intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]
      ring
    have hexp_nn : 0 ≤ Real.exp (-2 * L) / 2 := by positivity
    linarith
  change (∫ α in (-1 : ℝ)..1, g α) ≤ 4 / 3
  rw [hsplit, hneg]
  linarith

private lemma integral_fejer_one : (∫ α in (-1 : ℝ)..1, (1 - |α|)) = 1 := by
  have h1 := integral_fejer_cos 0
  have hcont : Continuous (fun α : ℝ => 1 - |α|) := by fun_prop
  have hsplit : (∫ α in (-1 : ℝ)..1, (1 - |α|)) =
      (∫ α in (-1 : ℝ)..0, (1 - |α|)) + ∫ α in (0 : ℝ)..1, (1 - |α|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
  have hneg : (∫ α in (-1 : ℝ)..0, (1 - |α|)) = ∫ α in (0 : ℝ)..1, (1 - |α|) := by
    have h := intervalIntegral.integral_comp_neg (fun α : ℝ => 1 - |α|) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro α _; dsimp only; rw [abs_neg]
  have h01 : (∫ α in (0 : ℝ)..1, (1 - |α|)) = 1 / 2 := by
    have hcongr : (∫ α in (0 : ℝ)..1, (1 - |α|)) = ∫ α in (0 : ℝ)..1, (1 - α) := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by norm_num)] at hα
      dsimp only
      rw [abs_of_nonneg hα.1]
    rw [hcongr]
    have hder : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - α) α := by
      intro α _
      refine ((hasDerivAt_id α).sub ((hasDerivAt_pow 2 α).div_const 2)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun α : ℝ => 1 - α).intervalIntegrable 0 1)]
    norm_num
  rw [hsplit, hneg, h01]
  norm_num

end Fa03Aux

theorem Conjectures.TriangleLogSaving.Fa03 : (RiemannHypothesis →
  let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let F : ℝ → ℝ → ℝ := fun T α =>
    (2 * Real.pi / (T * Real.log T)) *
      ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
        (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
          ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) *
            Real.cos ((y - z) * α * Real.log T) else 0)
        else 0
  (∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, ∀ T : ℝ, 2 ≤ T → T0 ≤ T →
      ∀ α : ℝ, |α| ≤ 1 →
        |F T α - (Real.rpow T (-2 * |α|) * Real.log T + |α|)| ≤ ε) →
  ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, ∀ T : ℝ, 2 ≤ T → T0 ≤ T → ∀ b : ℝ,
    (∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α - b|)) ≤ 4 / 3 + ε ∧
    (∫ α in (b - 1 / 2)..(b + 1 / 2), F T α) ≤ 8 / 3 + ε) := by
  intro _ ρ mult F hMont ε hε
  obtain ⟨T0, hT0⟩ := hMont (ε / 2) (by linarith)
  refine ⟨T0, fun T hT hTge b => ?_⟩
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hCpos : 0 < 2 * Real.pi / (T * Real.log T) := by positivity
  -- Finite support of zeros in (0, T]
  let Zfin : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) T ∧ riemannZeta (ρ y) = 0}
  have hZfin : Zfin.Finite := Fa03Aux.finite_zeros_on_Icc T
  let S : Finset ℝ := hZfin.toFinset.filter (fun y => 0 < y ∧ y ≤ T)
  have hmult_zero : ∀ y : ℝ, y ∉ S → (0 < y ∧ y ≤ T) → mult y = 0 := by
    intro y hy hrange
    have hnotZ : y ∉ Zfin := by
      intro hmem
      apply hy
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hmem, hrange⟩
    have hne : riemannZeta (ρ y) ≠ 0 := fun hz => hnotZ ⟨⟨hrange.1.le, hrange.2⟩, hz⟩
    have hρ_ne : ρ y ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp [ρ] at hre
    have hdiff : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    have hanal : AnalyticAt ℂ riemannZeta (ρ y) :=
      hdiff.analyticOnNhd isOpen_compl_singleton (ρ y) hρ_ne
    have hord : analyticOrderAt riemannZeta (ρ y) = 0 :=
      hanal.analyticOrderAt_eq_zero.mpr hne
    change (analyticOrderAt riemannZeta (ρ y)).toNat = 0
    rw [hord]
    rfl
  -- Express F T α as a finite double sum over S
  have hF_eq : ∀ α : ℝ, F T α = (2 * Real.pi / (T * Real.log T)) *
      ∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
        Real.cos ((y - z) * α * Real.log T) := by
    intro α
    dsimp only [F]
    congr 1
    have hinner : ∀ y : ℝ,
        (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
          ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) *
            Real.cos ((y - z) * α * Real.log T) else 0) =
        ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
          Real.cos ((y - z) * α * Real.log T) := by
      intro y
      rw [finsum_eq_sum_of_support_subset _ (s := S)]
      · apply Finset.sum_congr rfl; intro z hz
        have hzr : 0 < z ∧ z ≤ T := (Finset.mem_filter.mp hz).2
        simp only [hzr, and_self, ↓reduceIte, Nat.cast_mul]
        ring
      · intro z hz
        rw [Function.mem_support] at hz
        by_contra hnot
        apply hz
        split_ifs with hzr
        · rw [hmult_zero z hnot hzr]; simp
        · rfl
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · apply Finset.sum_congr rfl; intro y hy
      have hyr : 0 < y ∧ y ≤ T := (Finset.mem_filter.mp hy).2
      simp only [hyr, and_self, ↓reduceIte]
      exact hinner y
    · intro y hy
      rw [Function.mem_support] at hy
      by_contra hnot
      apply hy
      split_ifs with hyr
      · rw [hinner y]
        apply Finset.sum_eq_zero; intro z _
        rw [hmult_zero y hnot hyr]; simp
      · rfl
  -- Continuity of F T
  have hF_cont : Continuous (F T) := by
    have hfun : F T = fun α => (2 * Real.pi / (T * Real.log T)) *
        ∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
          Real.cos ((y - z) * α * Real.log T) := funext hF_eq
    rw [hfun]
    fun_prop
  -- Nonnegativity of F T α (same method as Fa01)
  have hF_nn : ∀ α : ℝ, 0 ≤ F T α := by
    intro α
    rw [hF_eq α]
    apply mul_nonneg hCpos.le
    let u : ℝ := α * Real.log T
    have hw_int : ∀ y z : ℝ,
        ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * α * Real.log T) =
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
              (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)))) := by
      intro y z
      have h1 : 4 / (4 + (y - z) ^ 2) = 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos ((y - z) * t) := by
        rw [Fa03Aux.integral_Ioi_exp_neg_two_mul_cos (y - z)]; ring
      rw [h1]
      have hpull : ((mult y : ℝ) * (mult z : ℝ)) * (2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos ((y - z) * t)) *
            Real.cos ((y - z) * α * Real.log T) =
          ((mult y : ℝ) * (mult z : ℝ) * 2 * Real.cos ((y - z) * α * Real.log T)) *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos ((y - z) * t) := by ring
      rw [hpull, ← MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro t _
      have htrig : 2 * Real.cos ((y - z) * t) * Real.cos ((y - z) * α * Real.log T) =
          Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)) := by
        have h1 : (t + u) * (y - z) = (y - z) * t + (y - z) * α * Real.log T := by dsimp only [u]; ring
        have h2 : (t - u) * (y - z) = (y - z) * t - (y - z) * α * Real.log T := by dsimp only [u]; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
      dsimp only
      calc ((mult y : ℝ) * (mult z : ℝ) * 2 * Real.cos ((y - z) * α * Real.log T)) *
              (Real.exp (-2 * t) * Real.cos ((y - z) * t))
          = Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
              (2 * Real.cos ((y - z) * t) * Real.cos ((y - z) * α * Real.log T))) := by ring
        _ = Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
              (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)))) := by rw [htrig]
    have hint_yz : ∀ y z : ℝ,
        MeasureTheory.IntegrableOn (fun t : ℝ =>
          Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
            (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z))))) (Set.Ioi 0) := by
      intro y z
      refine (Fa03Aux.integrableOn_exp_neg_two_Ioi.const_mul (2 * ((mult y : ℝ) * (mult z : ℝ)))).mono'
        (by fun_prop) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (mult y : ℝ) * (mult z : ℝ))]
      have hc1 := Real.abs_cos_le_one ((t + u) * (y - z))
      have hc2 := Real.abs_cos_le_one ((t - u) * (y - z))
      have htri : |Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z))| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hnn : 0 ≤ Real.exp (-2 * t) * ((mult y : ℝ) * (mult z : ℝ)) := by positivity
      calc Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
              |Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z))|)
          = (Real.exp (-2 * t) * ((mult y : ℝ) * (mult z : ℝ))) *
              |Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z))| := by ring
        _ ≤ (Real.exp (-2 * t) * ((mult y : ℝ) * (mult z : ℝ))) * 2 :=
              mul_le_mul_of_nonneg_left htri hnn
        _ = 2 * ((mult y : ℝ) * (mult z : ℝ)) * Real.exp (-2 * t) := by ring
    have hfinset_int_able : ∀ (A : Finset ℝ) (g : ℝ → ℝ → ℝ),
        (∀ k ∈ A, MeasureTheory.IntegrableOn (g k) (Set.Ioi 0)) →
        MeasureTheory.IntegrableOn (fun t => ∑ k ∈ A, g k t) (Set.Ioi 0) := by
      intro A g hg
      induction A using Finset.cons_induction with
      | empty => simp
      | cons a A ha ih =>
        have h1 : (fun t => ∑ k ∈ Finset.cons a A ha, g k t) = fun t => g a t + ∑ k ∈ A, g k t := by
          ext t; exact Finset.sum_cons ha
        rw [h1]
        exact (hg a (Finset.mem_cons_self a A)).add (ih (fun k hk => hg k (Finset.mem_cons_of_mem hk)))
    have hfinset_int : ∀ (A : Finset ℝ) (g : ℝ → ℝ → ℝ),
        (∀ k ∈ A, MeasureTheory.IntegrableOn (g k) (Set.Ioi 0)) →
        (∑ k ∈ A, ∫ t in Set.Ioi (0 : ℝ), g k t) = ∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ A, g k t := by
      intro A g hg
      induction A using Finset.cons_induction with
      | empty => simp
      | cons a A ha ih =>
        simp only [Finset.sum_cons]
        rw [ih (fun k hk => hg k (Finset.mem_cons_of_mem hk))]
        exact (MeasureTheory.integral_add (hg a (Finset.mem_cons_self a A))
          (hfinset_int_able A g (fun k hk => hg k (Finset.mem_cons_of_mem hk)))).symm
    have hsum_eq : (∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
        Real.cos ((y - z) * α * Real.log T)) =
        ∫ t in Set.Ioi (0 : ℝ), ∑ y ∈ S, ∑ z ∈ S,
          Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
            (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)))) := by
      calc (∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
              Real.cos ((y - z) * α * Real.log T))
          = ∑ y ∈ S, ∑ z ∈ S, ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
                (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)))) := by
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              exact hw_int y z
        _ = ∑ y ∈ S, ∫ t in Set.Ioi (0 : ℝ), ∑ z ∈ S,
              Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
                (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)))) := by
              apply Finset.sum_congr rfl; intro y _
              exact hfinset_int S _ (fun z _ => hint_yz y z)
        _ = ∫ t in Set.Ioi (0 : ℝ), ∑ y ∈ S, ∑ z ∈ S,
              Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
                (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z)))) := by
              exact hfinset_int S _ (fun y _ => hfinset_int_able S _ (fun z _ => hint_yz y z))
    rw [hsum_eq]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro t _
    have hfac : (∑ y ∈ S, ∑ z ∈ S,
        Real.exp (-2 * t) * (((mult y : ℝ) * (mult z : ℝ)) *
          (Real.cos ((t + u) * (y - z)) + Real.cos ((t - u) * (y - z))))) =
        Real.exp (-2 * t) * ((∑ y ∈ S, ∑ z ∈ S, (mult y : ℝ) * (mult z : ℝ) * Real.cos ((t + u) * (y - z))) +
          (∑ y ∈ S, ∑ z ∈ S, (mult y : ℝ) * (mult z : ℝ) * Real.cos ((t - u) * (y - z)))) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hfac]
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (Fa03Aux.weighted_sum_cos_diff_nonneg S (fun y => (mult y : ℝ)) (t + u))
        (Fa03Aux.weighted_sum_cos_diff_nonneg S (fun y => (mult y : ℝ)) (t - u)))
  -- Shift inequality for Fejer kernel
  have hshift_le : (∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α - b|)) ≤
      ∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α|) := by
    have hchg : (∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α - b|)) =
        ∫ a : ℝ, F T (a + b) * max (0 : ℝ) (1 - |a|) := by
      rw [← MeasureTheory.integral_add_right_eq_self (fun a => F T a * max (0 : ℝ) (1 - |a - b|)) b]
      apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      rw [add_sub_cancel_right]
    rw [hchg, Fa03Aux.integral_Icc_fejer_eq (fun a => F T (a + b)),
      Fa03Aux.integral_Icc_fejer_eq (fun a => F T a)]
    have hfin_cont : ∀ (A : Finset ℝ) (g : ℝ → ℝ → ℝ),
        (∀ k ∈ A, Continuous (g k)) → Continuous (fun a => ∑ k ∈ A, g k a) := by
      intro A g hg
      induction A using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons x A hx ih =>
        have h1 : (fun a => ∑ k ∈ Finset.cons x A hx, g k a) = fun a => g x a + ∑ k ∈ A, g k a := by
          ext a; exact Finset.sum_cons hx
        rw [h1]
        exact (hg x (Finset.mem_cons_self x A)).add (ih (fun k hk => hg k (Finset.mem_cons_of_mem hk)))
    have hfin_int : ∀ (A : Finset ℝ) (g : ℝ → ℝ → ℝ),
        (∀ k ∈ A, Continuous (g k)) →
        (∫ a in (-1 : ℝ)..1, ∑ k ∈ A, g k a) = ∑ k ∈ A, ∫ a in (-1 : ℝ)..1, g k a := by
      intro A g hg
      induction A using Finset.cons_induction with
      | empty => simp
      | cons x A hx ih =>
        have h1 : (fun a => ∑ k ∈ Finset.cons x A hx, g k a) = fun a => g x a + ∑ k ∈ A, g k a := by
          ext a; exact Finset.sum_cons hx
        rw [h1, Finset.sum_cons, intervalIntegral.integral_add
          ((hg x (Finset.mem_cons_self x A)).intervalIntegrable (-1) 1)
          ((hfin_cont A g (fun k hk => hg k (Finset.mem_cons_of_mem hk))).intervalIntegrable (-1) 1),
          ih (fun k hk => hg k (Finset.mem_cons_of_mem hk))]
    have hexpand : ∀ c : ℝ,
        (∫ a in (-1 : ℝ)..1, F T (a + c) * (1 - |a|)) =
        (2 * Real.pi / (T * Real.log T)) *
          ∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
            Real.cos ((y - z) * c * Real.log T) *
            (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a)) := by
      intro c
      have hpt : ∀ a : ℝ, F T (a + c) * (1 - |a|) =
          (2 * Real.pi / (T * Real.log T)) *
            ∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
              (Real.cos ((y - z) * (a + c) * Real.log T) * (1 - |a|)) := by
        intro a
        rw [hF_eq (a + c)]
        have h1 : (2 * Real.pi / (T * Real.log T)) *
            (∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
              Real.cos ((y - z) * (a + c) * Real.log T)) * (1 - |a|) =
            (2 * Real.pi / (T * Real.log T)) *
              ((∑ y ∈ S, ∑ z ∈ S, ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
                Real.cos ((y - z) * (a + c) * Real.log T)) * (1 - |a|)) := by ring
        rw [h1]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro z _
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [hfin_int S _ (fun y _ => hfin_cont S _ (fun z _ => by fun_prop))]
      apply Finset.sum_congr rfl; intro y _
      rw [hfin_int S _ (fun z _ => by fun_prop)]
      apply Finset.sum_congr rfl; intro z _
      rw [intervalIntegral.integral_const_mul]
      rw [mul_assoc (((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)))]
      congr 1
      let u : ℝ := (y - z) * Real.log T
      have hcos_exp : (fun a : ℝ => Real.cos ((y - z) * (a + c) * Real.log T) * (1 - |a|)) =
          fun a : ℝ => ((1 - |a|) * Real.cos (u * a)) * Real.cos ((y - z) * c * Real.log T) -
            ((1 - |a|) * Real.sin (u * a)) * Real.sin ((y - z) * c * Real.log T) := by
        ext a
        have harg : (y - z) * (a + c) * Real.log T = u * a + (y - z) * c * Real.log T := by
          dsimp only [u]; ring
        rw [harg, Real.cos_add]
        ring
      rw [hcos_exp, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun a : ℝ => ((1 - |a|) * Real.cos (u * a)) * Real.cos ((y - z) * c * Real.log T)).intervalIntegrable (-1) 1)
        ((by fun_prop : Continuous fun a : ℝ => ((1 - |a|) * Real.sin (u * a)) * Real.sin ((y - z) * c * Real.log T)).intervalIntegrable (-1) 1),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        Fa03Aux.integral_fejer_sin u]
      ring
    have h0eq : (∫ a in (-1 : ℝ)..1, F T a * (1 - |a|)) =
        ∫ a in (-1 : ℝ)..1, F T (a + 0) * (1 - |a|) := by simp
    rw [h0eq, hexpand b, hexpand 0]
    apply mul_le_mul_of_nonneg_left _ hCpos.le
    apply Finset.sum_le_sum; intro y _
    apply Finset.sum_le_sum; intro z _
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hcoef_nn : 0 ≤ ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) := by positivity
    have hfejer_nn : 0 ≤ ∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a) :=
      Fa03Aux.integral_fejer_cos _
    have hprod_nn : 0 ≤ ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
        (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a)) :=
      mul_nonneg hcoef_nn hfejer_nn
    calc ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
            Real.cos ((y - z) * b * Real.log T) *
            (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a))
        = (((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
            (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a))) *
            Real.cos ((y - z) * b * Real.log T) := by ring
      _ ≤ (((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
            (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a))) * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one _) hprod_nn
      _ = ((mult y : ℝ) * (mult z : ℝ)) * (4 / (4 + (y - z) ^ 2)) *
            (∫ a in (-1 : ℝ)..1, (1 - |a|) * Real.cos (((y - z) * Real.log T) * a)) := mul_one _
  -- Bound the origin Fejer integral using Montgomery
  have horigin_le : (∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α|)) ≤ 4 / 3 + ε / 2 := by
    rw [Fa03Aux.integral_Icc_fejer_eq (F T)]
    have hpt_le : ∀ α ∈ Set.Icc (-1 : ℝ) 1,
        F T α * (1 - |α|) ≤
          (Real.rpow T (-2 * |α|) * Real.log T + |α|) * (1 - |α|) + (ε / 2) * (1 - |α|) := by
      intro α hα
      have habs : |α| ≤ 1 := abs_le.mpr hα
      have hM := hT0 T hT hTge α habs
      have hF_up : F T α ≤ Real.rpow T (-2 * |α|) * Real.log T + |α| + ε / 2 := by
        linarith [(abs_le.mp hM).2]
      have h1ma_nn : 0 ≤ 1 - |α| := by linarith
      nlinarith
    have hcont1 : Continuous (fun α : ℝ => F T α * (1 - |α|)) := hF_cont.mul (by fun_prop)
    have hcont2 : Continuous (fun α : ℝ => (Real.rpow T (-2 * |α|) * Real.log T + |α|) * (1 - |α|)) :=
      ((continuous_const.rpow (continuous_const.mul continuous_abs)
        (fun _ => Or.inl hTpos.ne')).mul continuous_const |>.add continuous_abs).mul
        (continuous_const.sub continuous_abs)
    have hcont3 : Continuous (fun α : ℝ => (ε / 2) * (1 - |α|)) := by fun_prop
    have hmono : (∫ α in (-1 : ℝ)..1, F T α * (1 - |α|)) ≤
        ∫ α in (-1 : ℝ)..1,
          ((Real.rpow T (-2 * |α|) * Real.log T + |α|) * (1 - |α|) + (ε / 2) * (1 - |α|)) :=
      intervalIntegral.integral_mono_on (by norm_num) (hcont1.intervalIntegrable (-1) 1)
        ((hcont2.add hcont3).intervalIntegrable (-1) 1) hpt_le
    rw [intervalIntegral.integral_add (hcont2.intervalIntegrable (-1) 1) (hcont3.intervalIntegrable (-1) 1),
      intervalIntegral.integral_const_mul, Fa03Aux.integral_fejer_one, mul_one] at hmono
    linarith [Fa03Aux.integral_mont_fejer_le T hT]
  have hbound1 : (∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α - b|)) ≤ 4 / 3 + ε / 2 :=
    hshift_le.trans horigin_le
  refine ⟨by linarith, ?_⟩
  -- Second bound: interval integral over [b - 1/2, b + 1/2]
  have hint_full : MeasureTheory.Integrable (fun α : ℝ => F T α * max (0 : ℝ) (1 - |α - b|)) := by
    have hcont : Continuous (fun α : ℝ => F T α * max (0 : ℝ) (1 - |α - b|)) :=
      hF_cont.mul (continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))))
    have hsupp : HasCompactSupport (fun α : ℝ => F T α * max (0 : ℝ) (1 - |α - b|)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := b - 1) (b := b + 1)) ?_
      intro α hα
      rw [Function.mem_support] at hα
      have hmax : max (0 : ℝ) (1 - |α - b|) ≠ 0 := fun h => hα (by rw [h, mul_zero])
      have hlt : 0 < 1 - |α - b| := by
        by_contra hle
        push Not at hle
        exact hmax (max_eq_left hle)
      have habs : |α - b| < 1 := by linarith
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [intervalIntegral.integral_of_le (by linarith : b - 1 / 2 ≤ b + 1 / 2)]
  have hstep1 : (∫ α in Set.Ioc (b - 1 / 2) (b + 1 / 2), F T α) ≤
      2 * ∫ α in Set.Ioc (b - 1 / 2) (b + 1 / 2), F T α * max (0 : ℝ) (1 - |α - b|) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_mono_on hF_cont.integrableOn_Ioc
      (hint_full.integrableOn.const_mul 2) measurableSet_Ioc
    intro α hα
    have habs : |α - b| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hmax : (1 / 2 : ℝ) ≤ max (0 : ℝ) (1 - |α - b|) := le_trans (by linarith) (le_max_right 0 _)
    have hFnn := hF_nn α
    nlinarith
  have hstep2 : (∫ α in Set.Ioc (b - 1 / 2) (b + 1 / 2), F T α * max (0 : ℝ) (1 - |α - b|)) ≤
      ∫ α : ℝ, F T α * max (0 : ℝ) (1 - |α - b|) := by
    apply MeasureTheory.setIntegral_le_integral hint_full
    exact Filter.Eventually.of_forall fun α => mul_nonneg (hF_nn α) (le_max_left 0 _)
  linarith
