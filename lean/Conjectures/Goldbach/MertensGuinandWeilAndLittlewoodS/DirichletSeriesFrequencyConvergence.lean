import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesFrequencyCutoffs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Instances.EReal.Lemmas
-- Ported from AnalyticNumberTheory.DirichletSeries.FrequencyConvergence in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

private lemma norm_weight_le {s₀ z : ℂ} {C α u : ℝ}
    (h : ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u)) :
    ‖F.summatory a s₀ u * Complex.exp (-z*u)‖ ≤ C * Real.exp (-(z.re-α)*u) := by
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
  calc
    _ ≤ (C * Real.exp (α*u)) * Real.exp (-z.re*u) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_summatory_weight {s₀ z : ℂ} {C α : ℝ}
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) {v : ℝ} (hv : F 0 ≤ v) :
    IntegrableOn (fun u : ℝ => F.summatory a s₀ u * Complex.exp (-z*u)) (Ioi v) := by
  have hm : Measurable (fun u : ℝ => F.summatory a s₀ u * Complex.exp (-z*u)) :=
    (F.measurable_summatory a s₀).mul (by fun_prop)
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hz)) v).const_mul C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  exact F.norm_weight_le a (h u (hv.trans hu.le))

theorem tendsto_partialSum_integral {s₀ z : ℂ} {C α : ℝ}
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) :
    Tendsto (F.partialSum a (s₀+z)) atTop
      (𝓝 (z * ∫ u : ℝ in Ioi (F 0), F.summatory a s₀ u * Complex.exp (-z*u))) := by
  have hi := F.integrable_summatory_weight a h hz le_rfl
  have he : Tendsto (fun n => C * Real.exp (-(z.re-α) * F n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (F.tendsto_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (sub_pos.mpr hz)))).const_mul C
  have hb : Tendsto (fun n => F.partialSum a s₀ (n+1) * Complex.exp (-z*F n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) he
    simpa only [summatory, count_exponent] using
      F.norm_weight_le a (h (F n) (F.strictMono.monotone (Nat.zero_le n)))
  have hI := (intervalIntegral_tendsto_integral_Ioi (F 0) hi F.tendsto_atTop).const_mul z
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [← F.partialSum_eq_boundary_add_integral, zero_add] using hb.add hI

theorem norm_summatory_sub_sum_le {s₀ z : ℂ} {C α : ℝ}
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) {y : ℝ} (hy : F 0 ≤ y) :
    ‖F.summatory a (s₀+z) y - F.sum a (s₀+z)‖ ≤
      C * (1 + ‖z‖ / (z.re-α)) * Real.exp (-(z.re-α) * y) := by
  let d := z.re-α
  have hd : 0 < d := sub_pos.mpr hz
  have hI := F.tendsto_partialSum_integral a h hz
  have hsum := tendsto_nhds_unique (ConvergesAt.tendsto (show F.ConvergesAt a (s₀+z) from ⟨_,hI⟩)) hI
  have hi := F.integrable_summatory_weight a h hz hy
  have hsplit := intervalIntegral.integral_interval_add_Ioi (F.integrable_summatory_weight a h hz le_rfl) hi
  have hB := F.norm_weight_le a (h y hy) (z := z)
  have ht : ‖∫ u : ℝ in Ioi y, F.summatory a s₀ u * Complex.exp (-z*u)‖ ≤
      C * Real.exp (-d * y) / d := by
    calc
      _ ≤ ∫ u : ℝ in Ioi y, C * Real.exp (-d*u) := by
        apply norm_integral_le_of_norm_le (g := fun u : ℝ => C * Real.exp (-d*u))
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) _).const_mul C)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact F.norm_weight_le a (h u (hy.trans hu.le))
      _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hd), neg_div_neg_eq, mul_div_assoc]
  rw [F.summatory_eq_boundary_add_integral, hsum, ← hsplit, mul_add, show ∀ A B C : ℂ, A+B-(B+C) = A-C by intros; abel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ C * Real.exp (-d * y) + ‖z‖ * (C * Real.exp (-d * y) / d) := by
      rw [norm_mul z]
      exact add_le_add hB (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    _ = _ := by dsimp [d]; ring

theorem norm_partialSum_sub_sum_le {s₀ z : ℂ} {C α : ℝ}
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) (n : ℕ) :
    ‖F.partialSum a (s₀+z) (n+1) - F.sum a (s₀+z)‖ ≤
      C * (1 + ‖z‖ / (z.re-α)) * Real.exp (-(z.re-α) * F n) := by
  simpa only [summatory, count_exponent] using
    F.norm_summatory_sub_sum_le a h hz (F.strictMono.monotone (Nat.zero_le n))

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end

section


noncomputable section

open Complex Filter Set
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ}

theorem ConvergesAt.exists_bound {s₀ : ℂ} (h : F.ConvergesAt a s₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F.summatory a s₀ u‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.tendsto.norm.bddAbove_range
  exact ⟨max C 0, le_max_right _ _, fun u => (hC ⟨F.count u,rfl⟩).trans (le_max_left _ _)⟩

theorem ConvergesAt.of_re_lt {s₀ s : ℂ} (h : F.ConvergesAt a s₀) (hs : s₀.re < s.re) :
    F.ConvergesAt a s := by
  obtain ⟨C,_,hC⟩ := h.exists_bound
  have H := F.tendsto_partialSum_integral a (α := 0) (s₀ := s₀)
    (fun u _ => by simpa using hC u) (z := s-s₀) (by simpa using sub_pos.mpr hs)
  exact ⟨_, by simpa only [add_sub_cancel] using H⟩

theorem abscissa_le_re {s : ℂ} (h : F.ConvergesAt a s) : F.abscissa a ≤ (s.re : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun x hx => ?_
  have H : F.ConvergesAt a (x : ℂ) := h.of_re_lt (by simpa using EReal.coe_lt_coe_iff.mp hx)
  exact sInf_le ⟨x,H,rfl⟩

theorem exists_real_of_abscissa_lt {t : ℝ} (h : F.abscissa a < (t : EReal)) :
    ∃ σ : ℝ, F.ConvergesAt a σ ∧ σ < t := by
  rw [abscissa, sInf_lt_iff] at h
  obtain ⟨_,⟨σ,hσ,rfl⟩,hlt⟩ := h
  exact ⟨σ,hσ,EReal.coe_lt_coe_iff.mp hlt⟩

theorem convergesAt_of_abscissa_lt {s : ℂ} (h : F.abscissa a < (s.re : EReal)) :
    F.ConvergesAt a s := by
  obtain ⟨σ,hσ,hs⟩ := exists_real_of_abscissa_lt h
  exact hσ.of_re_lt hs

theorem tendstoUniformlyOn_of_summatory_bound {s₀ : ℂ} {α C δ H K : ℝ} {S : Set ℂ}
    (hC : 0 ≤ C) (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hδ : 0 < δ) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hS : ∀ s ∈ S, let d := (s-s₀).re-α
      δ ≤ d ∧ ‖s-s₀‖ ≤ K * d * Real.exp (H*d)) :
    TendstoUniformlyOn (fun N s => F.partialSum a s N) (F.sum a) atTop S := by
  have he : Tendsto (fun n => C*(1+K)*Real.exp (-δ * (F n-H))) atTop (𝓝 0) := by
    have hF : Tendsto (fun n => F n-H) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-H) F.tendsto_atTop
    simpa using (Real.tendsto_exp_atBot.comp (hF.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))).const_mul (C*(1+K))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((F.tendsto_atTop.eventually_ge_atTop H).and (he.eventually (gt_mem_nhds hε)))
  refine eventually_atTop.mpr ⟨N+1, ?_⟩
  rintro (_|n) hn s hs
  · omega
  have hn' : N ≤ n := by omega
  obtain ⟨hFn,hεn⟩ := hN n hn'
  let z := s-s₀
  let d := z.re-α
  obtain ⟨hd,hz⟩ := hS s hs
  have hd' : 0 < d := hδ.trans_le hd
  have hzdiv : ‖z‖/d ≤ K * Real.exp (H*d) := (div_le_iff₀ hd').mpr (by
    calc
      ‖z‖ ≤ K*d*Real.exp (H*d) := hz
      _ = _ := by ring)
  have h₁ : 1 ≤ Real.exp (H*d) := Real.one_le_exp (mul_nonneg hH hd'.le)
  have hbound := F.norm_partialSum_sub_sum_le a h (z := z) (sub_pos.mp hd') n
  have heq : s₀+z = s := add_sub_cancel _ _
  rw [dist_comm, dist_eq_norm, ← heq]
  apply hbound.trans_lt
  apply lt_of_le_of_lt _ hεn
  calc
    C * (1 + ‖z‖ / d) * Real.exp (-d * F n) ≤ C * ((1+K)*Real.exp (H*d)) * Real.exp (-d*F n) := by
      gcongr
      nlinarith only [h₁,hzdiv]
    _ = C*(1+K)*Real.exp (-d*(F n-H)) := by
      rw [← mul_assoc C, mul_assoc (C*(1+K)), ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by gcongr

private lemma isOpen_halfPlane (F : DirichletFrequency) (a : ℕ → ℂ) :
    IsOpen {s : ℂ | F.abscissa a < (s.re : EReal)} :=
  isOpen_lt continuous_const (continuous_coe_real_ereal.comp Complex.continuous_re)

theorem tendstoLocallyUniformlyOn_partialSum (F : DirichletFrequency) (a : ℕ → ℂ) :
    TendstoLocallyUniformlyOn (fun N s => F.partialSum a s N) (F.sum a) atTop
      {s : ℂ | F.abscissa a < (s.re : EReal)} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_halfPlane F a)]
  intro S hsub hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨σ,hσ,hlt⟩ := exists_real_of_abscissa_lt (hsub hp)
  obtain ⟨C,hC,hbound⟩ := hσ.exists_bound
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn
    ((continuous_id.sub continuous_const).continuousOn : ContinuousOn (fun s : ℂ => s-(σ : ℂ)) S)
  let δ := p.re-σ
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hM₀ := (norm_nonneg _).trans (hM p hp)
  apply tendstoUniformlyOn_of_summatory_bound (s₀ := (σ : ℂ)) (α := 0) hC
    (fun u _ => by simpa using hbound u) hδ (H := 0) le_rfl (K := M/δ) (div_nonneg hM₀ hδ.le)
  intro s hs
  simp only [sub_re, ofReal_re, sub_zero, zero_mul, Real.exp_zero, mul_one]
  have hds : δ ≤ s.re-σ := sub_le_sub_right (hmin hs) _
  refine ⟨hds,(hM s hs).trans ?_⟩
  calc
    M = (M/δ)*δ := (div_mul_cancel₀ M hδ.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hds (div_nonneg hM₀ hδ.le)

theorem analyticOnNhd_sum (F : DirichletFrequency) (a : ℕ → ℂ) :
    AnalyticOnNhd ℂ (F.sum a) {s : ℂ | F.abscissa a < (s.re : EReal)} := by
  have hd (N : ℕ) : Differentiable ℂ (fun s => F.partialSum a s N) := by
    unfold partialSum
    fun_prop
  exact ((F.tendstoLocallyUniformlyOn_partialSum a).differentiableOn
    (.of_forall fun N => (hd N).differentiableOn) (isOpen_halfPlane F a)).analyticOnNhd (isOpen_halfPlane F a)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end
