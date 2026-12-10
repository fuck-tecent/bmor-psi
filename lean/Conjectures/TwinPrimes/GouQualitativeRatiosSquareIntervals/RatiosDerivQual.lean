import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.RatiosDeriv

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.RiemannZeta

/-- `cauchyMixed` of `Yfn (a+u) (b+v) a b` equals `M1 δ τ`. -/
theorem cauchyMixed_Yfn_first_eq_M1 {δ τ : ℝ} (hδ : 0 < δ) :
    cauchyMixed (δ / 2) (fun u v ↦
      Yfn ((δ : ℂ) + (τ : ℂ) * I + u) ((δ : ℂ) + v) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)) =
      M1 δ τ := by
  set a : ℂ := (δ : ℂ) + (τ : ℂ) * I
  set b : ℂ := (δ : ℂ)
  set s : ℂ := 1 + a + b
  set r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : a.re = δ := by dsimp [a]; simp
  have hb : b.re = δ := Complex.ofReal_re δ
  have hs_re : s.re = 1 + 2 * δ := by dsimp [s, a, b]; simp; ring
  have hs_eq : s = ((1 + 2 * δ : ℝ) : ℂ) + (τ : ℂ) * I := by dsimp [s, a, b]; push_cast; ring
  have hden_ne (p : ℕ) (hp : p.Prime) {u v : ℂ}
      (hu : u ∈ Metric.closedBall (0 : ℂ) r) (hv : v ∈ Metric.closedBall (0 : ℂ) r) :
      1 - (p : ℂ) ^ (-s - u - v) ≠ 0 := by
    have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have hppos : 0 < p := hp.pos
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hre : (-s - u - v).re ≤ -1 := by
      have h1 := (Complex.abs_re_le_norm u).trans hu'
      have h2 := (Complex.abs_re_le_norm v).trans hv'
      simp [hs_re]; dsimp [r] at h1 h2; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    intro h0
    have hn := congrArg norm (sub_eq_zero.mp h0).symm
    rw [Complex.norm_natCast_cpow_of_pos hppos, norm_one] at hn
    have hlt : (p : ℝ) ^ (-s - u - v).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    linarith
  have hY_eq_tprod :
      cauchyMixed r (fun u v ↦ Yfn (a + u) (b + v) a b) =
      cauchyMixed r (fun u v ↦ ∏' p : ℕ, (1 + cTerm s p u v)) := by
    refine cauchyDeriv_congr hr fun u hu ↦ cauchyDeriv_congr hr fun v hv ↦ ?_
    have hu' : ‖u‖ ≤ 3 * δ / 4 := by
      have : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
      dsimp [r] at this; linarith
    have hv' : ‖v‖ ≤ 3 * δ / 4 := by
      have : ‖v‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
      dsimp [r] at this; linarith
    exact Yfn_first_eq_tprod hδ ha hb hu' hv'
  rw [hY_eq_tprod]
  let fac : ℕ → ℂ → ℂ → ℂ := fun p u v ↦ 1 + cTerm s p u v
  let dfac : ℕ → ℂ → ℂ := fun p u ↦
    if p.Prime then
      (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-u)) * Complex.log (p : ℂ) / (1 - (p : ℂ) ^ (-s - u))
    else 0
  have hfac_zero (p : ℕ) (u : ℂ) : fac p u 0 = 1 := by
    dsimp [fac, cTerm]; split_ifs <;> simp
  have hfac_diff_v (p : ℕ) (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) r) :
      DifferentiableOn ℂ (fun v ↦ fac p u v) (Metric.closedBall 0 r) := by
    dsimp [fac, cTerm]
    split_ifs with hp
    · intro v hv
      have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have hu' : u ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hu
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-w)) v :=
        ((hasDerivAt_id v).neg.const_cpow (Or.inl hpne)).differentiableAt
      have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-s - u - w)) v :=
        (((hasDerivAt_const v (-s - u)).fun_sub (hasDerivAt_id v)).const_cpow (Or.inl hpne)).differentiableAt
      have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-w))) v :=
        (differentiableAt_const _).mul ((differentiableAt_const 1).sub hd1)
      have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-s - u - w)) v :=
        (differentiableAt_const 1).sub hd2
      exact ((differentiableAt_const 1).add (hnum.div hden (hden_ne p hp hu' hv))).differentiableWithinAt
    · simp only [add_zero]; exact differentiableOn_const 1
  have hfac_deriv0 (p : ℕ) (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) r) :
      HasDerivAt (fun v ↦ fac p u v) (dfac p u) 0 := by
    dsimp [fac, dfac, cTerm]
    split_ifs with hp
    · have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have hu' : u ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hu
      have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall_self hr.le
      have hne0 : 1 - (p : ℂ) ^ (-s - u - 0) ≠ 0 := hden_ne p hp hu' h0mem
      have hd_v : HasDerivAt (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w)) (Complex.log (p : ℂ)) 0 := by
        have h1 := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hpne)
        have h2 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub h1
        simpa using h2
      have hd_den : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-s - u - w)) 0 :=
        (differentiableAt_const 1).sub
          ((((hasDerivAt_const (0 : ℂ) (-s - u)).fun_sub (hasDerivAt_id (0 : ℂ))).const_cpow (Or.inl hpne)).differentiableAt)
      have hd_inv : HasDerivAt (fun w : ℂ ↦ (1 - (p : ℂ) ^ (-s - u - w))⁻¹)
          (deriv (fun w : ℂ ↦ (1 - (p : ℂ) ^ (-s - u - w))⁻¹) 0) 0 :=
        (hd_den.inv hne0).hasDerivAt
      have hd_prod := (hd_v.const_mul ((p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-u)))).mul hd_inv
      have hd_add := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add hd_prod
      refine hd_add.congr_deriv ?_
      simp only [neg_zero, Complex.cpow_zero, sub_self, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero, div_eq_mul_inv]
    · simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  have hdfac_cont (p : ℕ) : ContinuousOn (dfac p) (Metric.sphere 0 r) := by
    dsimp [dfac]
    split_ifs with hp
    · have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have hc1 : Continuous (fun u : ℂ ↦ (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-u)) * Complex.log (p : ℂ)) :=
        (continuous_const.mul (continuous_const.sub
          (continuous_neg.const_cpow (Or.inl hpne)))).mul continuous_const
      have hc2 : Continuous (fun u : ℂ ↦ 1 - (p : ℂ) ^ (-s - u)) :=
        continuous_const.sub ((continuous_const.sub continuous_id).const_cpow (Or.inl hpne))
      refine hc1.continuousOn.div hc2.continuousOn fun u hu ↦ ?_
      have := hden_ne p hp (Metric.sphere_subset_closedBall hu) (Metric.mem_closedBall_self hr.le)
      simpa [sub_zero] using this
    · exact continuousOn_const
  let F : ℕ → ℂ → ℂ → ℂ := fun N u v ↦ ∏ p ∈ Finset.range N, fac p u v
  have hF_props (N : ℕ) :
      (∀ u ∈ Metric.sphere (0 : ℂ) r, DifferentiableOn ℂ (fun v ↦ F N u v) (Metric.closedBall 0 r)) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) r, F N u 0 = 1) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) r, HasDerivAt (fun v ↦ F N u v) (∑ p ∈ Finset.range N, dfac p u) 0) ∧
      cauchyMixed r (F N) = ∑ p ∈ Finset.range N, cauchyMixed r (fac p) := by
    induction N with
    | zero =>
      refine ⟨fun _ _ ↦ by simp [F],
        fun _ _ ↦ by simp [F],
        fun _ _ ↦ by simpa [F] using hasDerivAt_const (0 : ℂ) (1 : ℂ), ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty]
      have h1 : F 0 = fun _ _ ↦ (1 : ℂ) := by ext u v; simp [F]
      rw [h1]
      unfold cauchyMixed
      simp_rw [cauchyDeriv_const hr]
    | succ N ih =>
      rcases ih with ⟨ih_diff, ih_zero, ih_deriv, ih_cm⟩
      have hF_succ : ∀ u v, F (N + 1) u v = F N u v * fac N u v := by
        intro u v; simp [F, Finset.prod_range_succ]
      have hdiff_s : ∀ u ∈ Metric.sphere (0 : ℂ) r,
          DifferentiableOn ℂ (fun v ↦ F (N + 1) u v) (Metric.closedBall 0 r) := by
        intro u hu
        have heq : (fun v ↦ F (N + 1) u v) = fun v ↦ F N u v * fac N u v := by ext v; exact hF_succ u v
        rw [heq]
        exact (ih_diff u hu).mul (hfac_diff_v N u hu)
      have hzero_s : ∀ u ∈ Metric.sphere (0 : ℂ) r, F (N + 1) u 0 = 1 := by
        intro u hu; rw [hF_succ, ih_zero u hu, hfac_zero, mul_one]
      have hderiv_s : ∀ u ∈ Metric.sphere (0 : ℂ) r,
          HasDerivAt (fun v ↦ F (N + 1) u v) (∑ p ∈ Finset.range (N + 1), dfac p u) 0 := by
        intro u hu
        have heq : (fun v ↦ F (N + 1) u v) = fun v ↦ F N u v * fac N u v := by ext v; exact hF_succ u v
        rw [heq, Finset.sum_range_succ]
        have hm := (ih_deriv u hu).mul (hfac_deriv0 N u hu)
        refine hm.congr_deriv ?_
        rw [ih_zero u hu, hfac_zero, mul_one, one_mul]
      have hcm_s : cauchyMixed r (F (N + 1)) = ∑ p ∈ Finset.range (N + 1), cauchyMixed r (fac p) := by
        have heq : F (N + 1) = fun u v ↦ F N u v * fac N u v := by ext u v; exact hF_succ u v
        rw [heq, Finset.sum_range_succ, ← ih_cm]
        have hc1 : ContinuousOn (fun u ↦ deriv (fun v ↦ F N u v) 0) (Metric.sphere 0 r) := by
          have hsum_c : ∀ m : ℕ, ContinuousOn (fun u ↦ ∑ p ∈ Finset.range m, dfac p u) (Metric.sphere 0 r) := by
            intro m
            induction m with
            | zero => simp; exact continuousOn_const
            | succ k ihk => simp only [Finset.sum_range_succ]; exact ihk.add (hdfac_cont k)
          exact (hsum_c N).congr fun u hu ↦ (ih_deriv u hu).deriv
        have hc2 : ContinuousOn (fun u ↦ deriv (fun v ↦ fac N u v) 0) (Metric.sphere 0 r) :=
          (hdfac_cont N).congr fun u hu ↦ (hfac_deriv0 N u hu).deriv
        exact cauchyMixed_mul_of_eq_one_right hr ih_diff (hfac_diff_v N) hc1 hc2 ih_zero
          (fun u _ ↦ hfac_zero N u)
      exact ⟨hdiff_s, hzero_s, hderiv_s, hcm_s⟩
  set S : Set (ℂ × ℂ) := Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) r
  have hsum_u : Summable (fun p : ℕ ↦ 18 * (p : ℝ) ^ (-(1 + δ / 2))) :=
    (summable_rpow_neg (by linarith : 1 < 1 + δ / 2)).mul_left 18
  have hbound_c : ∀ p : ℕ, ∀ q ∈ S, ‖cTerm s p q.1 q.2‖ ≤ 18 * (p : ℝ) ^ (-(1 + δ / 2)) := by
    intro p q hq
    have h1 : ‖q.1‖ ≤ 3 * δ / 4 := by
      have : ‖q.1‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hq.1
      dsimp [r] at this; linarith
    have h2 : ‖q.2‖ ≤ 3 * δ / 4 := by
      have : ‖q.2‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hq.2
      dsimp [r] at this; linarith
    exact norm_cTerm_le hδ (by linarith) h1 h2 p
  have hunif_finset : TendstoUniformlyOn
      (fun t : Finset ℕ ↦ fun q : ℂ × ℂ ↦ ∏ p ∈ t, fac p q.1 q.2)
      (fun q : ℂ × ℂ ↦ ∏' p : ℕ, fac p q.1 q.2) atTop S :=
    (hasProdUniformlyOn_one_add_of_le (a := fun p (q : ℂ × ℂ) ↦ cTerm s p q.1 q.2) hsum_u hbound_c).tendstoUniformlyOn
  have hunif_range : TendstoUniformlyOn
      (fun N : ℕ ↦ fun q : ℂ × ℂ ↦ F N q.1 q.2)
      (fun q : ℂ × ℂ ↦ ∏' p : ℕ, fac p q.1 q.2) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_finset ⊢
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_finset ε hε)
    rw [Filter.eventually_atTop]
    refine ⟨s₀.sup id + 1, fun N hN q hq ↦ ?_⟩
    have hsub : s₀ ⊆ Finset.range N := fun p hp ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hp) (by omega))
    exact hs₀ (Finset.range N) hsub q hq
  have hfac_cont (p : ℕ) : ContinuousOn (fun q : ℂ × ℂ ↦ fac p q.1 q.2) S := by
    dsimp [fac, cTerm]
    split_ifs with hp
    · have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have hc_num : Continuous (fun q : ℂ × ℂ ↦ (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-q.1)) * (1 - (p : ℂ) ^ (-q.2))) :=
        (continuous_const.mul (continuous_const.sub (continuous_fst.neg.const_cpow (Or.inl hpne)))).mul
          (continuous_const.sub (continuous_snd.neg.const_cpow (Or.inl hpne)))
      have hc_den : Continuous (fun q : ℂ × ℂ ↦ 1 - (p : ℂ) ^ (-s - q.1 - q.2)) :=
        continuous_const.sub
          (((continuous_const.sub continuous_fst).sub continuous_snd).const_cpow (Or.inl hpne))
      exact continuousOn_const.add (hc_num.continuousOn.div hc_den.continuousOn fun q hq ↦
        hden_ne p hp (Metric.sphere_subset_closedBall hq.1) (Metric.sphere_subset_closedBall hq.2))
    · simp only [add_zero]; exact continuousOn_const
  have hFN_cont (N : ℕ) : ContinuousOn (fun q : ℂ × ℂ ↦ F N q.1 q.2) S := by
    induction N with
    | zero => simp [F]; exact continuousOn_const
    | succ k ihk => simp only [F, Finset.prod_range_succ]; exact ihk.mul (hfac_cont k)
  have hlim_cont : ContinuousOn (fun q : ℂ × ℂ ↦ ∏' p : ℕ, fac p q.1 q.2) S :=
    hunif_range.continuousOn (Eventually.of_forall hFN_cont).frequently
  have hlim1 : Tendsto (fun N : ℕ ↦ cauchyMixed r (F N)) atTop
      (𝓝 (cauchyMixed r (fun u v ↦ ∏' p : ℕ, fac p u v))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hεr : 0 < ε * r ^ 2 / 2 := by positivity
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_range _ hεr)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, ← cauchyMixed_sub hr (hFN_cont N) hlim_cont]
    have hpt : ∀ u ∈ Metric.sphere (0 : ℂ) r, ∀ v ∈ Metric.sphere (0 : ℂ) r,
        ‖F N u v - ∏' p : ℕ, fac p u v‖ ≤ ε * r ^ 2 / 2 := by
      intro u hu v hv
      have h := hN₀ N hN (u, v) ⟨hu, hv⟩
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
    calc ‖cauchyMixed r (fun u v ↦ F N u v - ∏' p : ℕ, fac p u v)‖
        ≤ (ε * r ^ 2 / 2) / r ^ 2 := norm_cauchyMixed_le hr hεr.le hpt
      _ = ε / 2 := by field_simp [hr.ne']
      _ < ε := half_lt_self hε
  have hsum_cm : Summable (fun p : ℕ ↦ cauchyMixed r (fac p)) := by
    refine Summable.of_norm ?_
    refine (hsum_u.div_const (r ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hsub1 : cauchyMixed r (fac p) = cauchyMixed r (fun u v ↦ cTerm s p u v) := by
      have h1 : cauchyMixed r (fun u v ↦ (1 : ℂ) + cTerm s p u v) =
          cauchyMixed r (fun _ _ ↦ (1 : ℂ)) + cauchyMixed r (fun u v ↦ cTerm s p u v) := by
        have hsub := cauchyMixed_sub (G := fun _ _ ↦ (1 : ℂ)) hr (hfac_cont p) continuousOn_const
        have hsub' : (fun u v ↦ fac p u v - 1) = fun u v ↦ cTerm s p u v := by ext u v; simp [fac]
        rw [hsub'] at hsub
        linear_combination -hsub
      have h0 : cauchyMixed r (fun _ _ ↦ (1 : ℂ)) = 0 := by
        unfold cauchyMixed; simp_rw [cauchyDeriv_const hr]
      dsimp [fac]; rw [h1, h0, zero_add]
    rw [hsub1]
    exact norm_cauchyMixed_le hr (by positivity) fun u hu v hv ↦ hbound_c p (u, v) ⟨hu, hv⟩
  have hlim2 : Tendsto (fun N : ℕ ↦ cauchyMixed r (F N)) atTop (𝓝 (M1 δ τ)) := by
    have hcongr : (fun N : ℕ ↦ cauchyMixed r (F N)) = fun N : ℕ ↦ ∑ p ∈ Finset.range N, cauchyMixed r (fac p) := by
      ext N; exact (hF_props N).2.2.2
    rw [hcongr]
    have htsum : (∑' p : ℕ, cauchyMixed r (fac p)) = M1 δ τ := by
      rw [← tsum_prime_log_sq_eq_M1 hδ]
      refine tsum_congr fun p ↦ ?_
      have := cauchyMixed_one_add_cTerm (s := s) hδ (by linarith) p
      simpa [fac, r, hs_eq] using this
    rw [← htsum]
    exact hsum_cm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim1 hlim2

/-- Fubini + Cauchy differentiation on the LHS integral of `QualRatiosHyp`. -/
theorem cauchyMixed_lhs_eq (hRH : RiemannHypothesis) {δ τ Q : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hQ : 0 ≤ Q) :
    let a : ℂ := (δ : ℂ) + (τ : ℂ) * I
    let b : ℂ := (δ : ℂ)
    cauchyMixed (δ / 2) (fun u v ↦
      ∫ x : ℝ in (0 : ℝ)..Q,
        Zfn (a + u) x * Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))) =
      ∫ x : ℝ in (0 : ℝ)..Q,
        negLogDerivZeta (1 / 2 + a + (x : ℂ) * I) *
        negLogDerivZeta (1 / 2 + b - (x : ℂ) * I) := by
  intro a b
  set r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ha_re : a.re = δ := by dsimp [a]; simp
  have hb_re : b.re = δ := Complex.ofReal_re δ
  have harg_ok (c : ℂ) (hc : c.re = δ) (w : ℂ) (hw : ‖w‖ ≤ r) (x : ℝ) :
      1 / 2 < (1 / 2 + (c + w) + (x : ℂ) * I).re ∧ 1 / 2 + (c + w) + (x : ℂ) * I ≠ 1 := by
    have hw_re := (Complex.abs_re_le_norm w).trans hw
    constructor
    · simp [hc]; dsimp [r] at hw_re; linarith [(abs_le.mp hw_re).1]
    · intro h; have := congrArg Complex.re h; simp [hc] at this
      dsimp [r] at hw_re; linarith [(abs_le.mp hw_re).2]
  have hZ_ne (c : ℂ) (hc : c.re = δ) (x : ℝ) : Zfn c x ≠ 0 := by
    unfold Zfn
    have hre : 1 / 2 < (1 / 2 + c + (x : ℂ) * I).re := by simp [hc]; linarith
    exact riemannZeta_ne_zero_of_RH hRH hre
  have hZ_cont (c : ℂ) (hc : c.re = δ) :
      ContinuousOn (fun p : ℂ × ℝ ↦ Zfn (c + p.1) p.2) (Metric.closedBall (0 : ℂ) r ×ˢ Set.univ) := by
    intro p hp
    have hw : ‖p.1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1
    have hne1 : 1 / 2 + (c + p.1) + (p.2 : ℂ) * I ≠ 1 := (harg_ok c hc p.1 hw p.2).2
    have hd : ContinuousAt riemannZeta (1 / 2 + (c + p.1) + (p.2 : ℂ) * I) :=
      (differentiableAt_riemannZeta hne1).continuousAt
    have hmap : Continuous (fun q : ℂ × ℝ ↦ 1 / 2 + (c + q.1) + (q.2 : ℂ) * I) :=
      (continuous_const.add (continuous_const.add continuous_fst)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun q : ℂ × ℝ ↦ 1 / 2 + (c + q.1) + (q.2 : ℂ) * I)
      hd (hmap.continuousAt (x := p))).continuousWithinAt
  have hZ0_cont (c : ℂ) (hc : c.re = δ) : Continuous (fun x : ℝ ↦ Zfn c x) := by
    apply continuous_iff_continuousAt.mpr; intro x
    have hne1 : 1 / 2 + c + (x : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hc] at this; linarith
    have hmap : Continuous (fun y : ℝ ↦ (1 / 2 : ℂ) + c + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ ↦ (1 / 2 : ℂ) + c + (y : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt (hmap.continuousAt (x := x))
  have hswap {H : ℝ → ℝ → ℂ} (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Q)) :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ x : ℝ in (0 : ℝ)..Q, H θ x) =
      ∫ x : ℝ in (0 : ℝ)..Q, ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), H θ x := by
    simp_rw [intervalIntegral.integral_of_le h2pi_pos.le, intervalIntegral.integral_of_le hQ]
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
    have hint : Integrable (Function.uncurry H)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 Q))) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry H)
          ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 Q))) := by
        rw [Measure.prod_restrict]
        exact (hH.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      refine (integrable_const M).mono' hmeas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    exact MeasureTheory.integral_integral_swap hint
  let φ₁ : ℂ → ℝ → ℂ := fun u x ↦ Zfn (a + u) x / Zfn a x
  let φ₂ : ℂ → ℝ → ℂ := fun v x ↦ Zfn (b + v) (-x) / Zfn b (-x)
  have hφ₁_cont : ContinuousOn (fun p : ℂ × ℝ ↦ φ₁ p.1 p.2) (Metric.closedBall (0 : ℂ) r ×ˢ Set.univ) :=
    (hZ_cont a ha_re).div ((hZ0_cont a ha_re).comp continuous_snd).continuousOn fun p _ ↦ hZ_ne a ha_re p.2
  have hφ₂_cont : ContinuousOn (fun p : ℂ × ℝ ↦ φ₂ p.1 p.2) (Metric.closedBall (0 : ℂ) r ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : ℂ × ℝ ↦ Zfn (b + p.1) (-p.2)) (Metric.closedBall (0 : ℂ) r ×ˢ Set.univ) := by
      intro p hp
      have hw : ‖p.1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1
      have hne1 : 1 / 2 + (b + p.1) + ((-p.2 : ℝ) : ℂ) * I ≠ 1 := (harg_ok b hb_re p.1 hw (-p.2)).2
      have hd : ContinuousAt riemannZeta (1 / 2 + (b + p.1) + ((-p.2 : ℝ) : ℂ) * I) :=
        (differentiableAt_riemannZeta hne1).continuousAt
      have hmap : Continuous (fun q : ℂ × ℝ ↦ 1 / 2 + (b + q.1) + ((-q.2 : ℝ) : ℂ) * I) :=
        (continuous_const.add (continuous_const.add continuous_fst)).add
          ((Complex.continuous_ofReal.comp continuous_snd.neg).mul continuous_const)
      exact (ContinuousAt.comp (g := riemannZeta) (f := fun q : ℂ × ℝ ↦ 1 / 2 + (b + q.1) + ((-q.2 : ℝ) : ℂ) * I)
        hd (hmap.continuousAt (x := p))).continuousWithinAt
    have h2 : Continuous (fun p : ℂ × ℝ ↦ Zfn b (-p.2)) := (hZ0_cont b hb_re).comp continuous_snd.neg
    exact h1.div h2.continuousOn fun p _ ↦ hZ_ne b hb_re (-p.2)
  have hcm_ne (θ : ℝ) : circleMap (0 : ℂ) r θ ≠ 0 := by
    simp [circleMap, hr.ne', Complex.exp_ne_zero]
  have hcm_mem (θ : ℝ) : circleMap (0 : ℂ) r θ ∈ Metric.closedBall (0 : ℂ) r := by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_circleMap_zero, abs_of_pos hr]
  have hinner_swap (θ₁ : ℝ) :
      cauchyDeriv r (fun v ↦ ∫ x : ℝ in (0 : ℝ)..Q,
        Zfn (a + circleMap 0 r θ₁) x * Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))) =
      ∫ x : ℝ in (0 : ℝ)..Q, φ₁ (circleMap 0 r θ₁) x * cauchyDeriv r (fun v ↦ φ₂ v x) := by
    unfold cauchyDeriv
    have hcongr1 : ∀ θ₂ : ℝ,
        (∫ x : ℝ in (0 : ℝ)..Q, Zfn (a + circleMap 0 r θ₁) x * Zfn (b + circleMap 0 r θ₂) (-x) /
          (Zfn a x * Zfn b (-x))) / circleMap 0 r θ₂ =
        ∫ x : ℝ in (0 : ℝ)..Q, φ₁ (circleMap 0 r θ₁) x * (φ₂ (circleMap 0 r θ₂) x / circleMap 0 r θ₂) := by
      intro θ₂
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [φ₁, φ₂]; ring
    simp_rw [hcongr1]
    have hHcont : ContinuousOn (Function.uncurry fun θ₂ x ↦
        φ₁ (circleMap 0 r θ₁) x * (φ₂ (circleMap 0 r θ₂) x / circleMap 0 r θ₂))
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Q) := by
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ₁ (circleMap 0 r θ₁) p.2)
          (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Q) :=
        ContinuousOn.comp (g := fun q : ℂ × ℝ ↦ φ₁ q.1 q.2) (f := fun p : ℝ × ℝ ↦ (circleMap 0 r θ₁, p.2))
          hφ₁_cont (continuousOn_const.prodMk continuousOn_snd) fun p _ ↦ ⟨hcm_mem θ₁, trivial⟩
      have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ φ₂ (circleMap 0 r p.1) p.2)
          (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Q) :=
        ContinuousOn.comp (g := fun q : ℂ × ℝ ↦ φ₂ q.1 q.2) (f := fun p : ℝ × ℝ ↦ (circleMap 0 r p.1, p.2))
          hφ₂_cont (((continuous_circleMap 0 r).comp continuous_fst).continuousOn.prodMk continuousOn_snd)
          fun p _ ↦ ⟨hcm_mem p.1, trivial⟩
      exact hc1.mul (hc2.div ((continuous_circleMap 0 r).comp continuous_fst).continuousOn fun p _ ↦ hcm_ne p.1)
    rw [hswap hHcont, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have diff_comp (g f : ℂ → ℂ) (w : ℂ) (hg : DifferentiableAt ℂ g (f w)) (hf : DifferentiableAt ℂ f w) :
      DifferentiableAt ℂ (fun z ↦ g (f z)) w := hg.comp w hf
  have hasDeriv_comp (g f : ℂ → ℂ) (g' f' w : ℂ) (hg : HasDerivAt g g' (f w)) (hf : HasDerivAt f f' w) :
      HasDerivAt (fun z ↦ g (f z)) (g' * f') w := hg.comp w hf
  have hderiv_φ₂ (x : ℝ) :
      cauchyDeriv r (fun v ↦ φ₂ v x) = -negLogDerivZeta (1 / 2 + b - (x : ℂ) * I) := by
    have hd_on : DifferentiableOn ℂ (fun v ↦ φ₂ v x) (Metric.closedBall 0 r) := by
      intro v hv
      have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have hne1 := (harg_ok b hb_re v hv' (-x)).2
      have h1 : DifferentiableAt ℂ riemannZeta (1 / 2 + (b + v) + ((-x : ℝ) : ℂ) * I) :=
        differentiableAt_riemannZeta hne1
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 / 2 + (b + w) + ((-x : ℝ) : ℂ) * I) v :=
        ((differentiableAt_const _).add ((differentiableAt_const b).add differentiableAt_id)).add
          (differentiableAt_const _)
      exact ((diff_comp riemannZeta (fun w : ℂ ↦ 1 / 2 + (b + w) + ((-x : ℝ) : ℂ) * I) v h1 h2).div_const
        (Zfn b (-x))).differentiableWithinAt
    rw [cauchyDeriv_eq_deriv_zero hr hd_on]
    have hne1 := (harg_ok b hb_re 0 (by simp [hr.le]) (-x)).2
    have h1 : HasDerivAt riemannZeta (deriv riemannZeta (1 / 2 + b - (x : ℂ) * I))
        (1 / 2 + (b + 0) + ((-x : ℝ) : ℂ) * I) := by
      have heq : (1 / 2 : ℂ) + (b + 0) + ((-x : ℝ) : ℂ) * I = 1 / 2 + b - (x : ℂ) * I := by push_cast; ring
      rw [heq]
      exact (differentiableAt_riemannZeta (heq ▸ hne1)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 / 2 + (b + w) + ((-x : ℝ) : ℂ) * I) 1 0 := by
      simpa using (((hasDerivAt_const (0 : ℂ) b).fun_add (hasDerivAt_id (0 : ℂ))).const_add (1 / 2 : ℂ)).add_const
        (((-x : ℝ) : ℂ) * I)
    have h3 : HasDerivAt (fun v ↦ φ₂ v x) (deriv riemannZeta (1 / 2 + b - (x : ℂ) * I) / Zfn b (-x)) 0 := by
      have hc := (hasDeriv_comp riemannZeta (fun w : ℂ ↦ 1 / 2 + (b + w) + ((-x : ℝ) : ℂ) * I)
        _ _ 0 h1 h2).div_const (Zfn b (-x))
      exact hc.congr_deriv (by simp)
    rw [h3.deriv]
    have hZeq : Zfn b (-x) = riemannZeta (1 / 2 + b - (x : ℂ) * I) := by
      unfold Zfn; congr 1; push_cast; ring
    rw [hZeq]
    unfold negLogDerivZeta
    ring
  have hderiv_φ₁ (x : ℝ) :
      cauchyDeriv r (fun u ↦ φ₁ u x) = -negLogDerivZeta (1 / 2 + a + (x : ℂ) * I) := by
    have hd_on : DifferentiableOn ℂ (fun u ↦ φ₁ u x) (Metric.closedBall 0 r) := by
      intro u hu
      have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hne1 := (harg_ok a ha_re u hu' x).2
      have h1 : DifferentiableAt ℂ riemannZeta (1 / 2 + (a + u) + (x : ℂ) * I) :=
        differentiableAt_riemannZeta hne1
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 / 2 + (a + w) + (x : ℂ) * I) u :=
        ((differentiableAt_const _).add ((differentiableAt_const a).add differentiableAt_id)).add
          (differentiableAt_const _)
      exact ((diff_comp riemannZeta (fun w : ℂ ↦ 1 / 2 + (a + w) + (x : ℂ) * I) u h1 h2).div_const
        (Zfn a x)).differentiableWithinAt
    rw [cauchyDeriv_eq_deriv_zero hr hd_on]
    have hne1 := (harg_ok a ha_re 0 (by simp [hr.le]) x).2
    have h1 : HasDerivAt riemannZeta (deriv riemannZeta (1 / 2 + a + (x : ℂ) * I))
        (1 / 2 + (a + 0) + (x : ℂ) * I) := by
      have heq : (1 / 2 : ℂ) + (a + 0) + (x : ℂ) * I = 1 / 2 + a + (x : ℂ) * I := by ring
      rw [heq]
      exact (differentiableAt_riemannZeta (heq ▸ hne1)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 / 2 + (a + w) + (x : ℂ) * I) 1 0 := by
      simpa using (((hasDerivAt_const (0 : ℂ) a).fun_add (hasDerivAt_id (0 : ℂ))).const_add (1 / 2 : ℂ)).add_const
        ((x : ℂ) * I)
    have h3 : HasDerivAt (fun u ↦ φ₁ u x) (deriv riemannZeta (1 / 2 + a + (x : ℂ) * I) / Zfn a x) 0 := by
      have hc := (hasDeriv_comp riemannZeta (fun w : ℂ ↦ 1 / 2 + (a + w) + (x : ℂ) * I)
        _ _ 0 h1 h2).div_const (Zfn a x)
      exact hc.congr_deriv (by simp)
    rw [h3.deriv]
    unfold negLogDerivZeta Zfn
    ring
  have hneg_cont : Continuous (fun x : ℝ ↦ -negLogDerivZeta (1 / 2 + b - (x : ℂ) * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hre : 1 / 2 < (1 / 2 + b - (x : ℂ) * I).re := by simp [hb_re]; linarith
    have hne1 : (1 / 2 : ℂ) + b - (x : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hb_re] at this; linarith
    have hd := (differentiableAt_negLogDerivZeta hRH hre hne1).neg
    have hline : Continuous (fun u : ℝ ↦ (1 / 2 : ℂ) + b - (u : ℂ) * I) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := fun s ↦ -negLogDerivZeta s)
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + b - (u : ℂ) * I) hd.continuousAt (hline.continuousAt (x := x))
  change (1 / (2 * Real.pi : ℂ)) * ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi),
    cauchyDeriv r (fun v ↦ ∫ x : ℝ in (0 : ℝ)..Q,
      Zfn (a + circleMap 0 r θ₁) x * Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))) / circleMap 0 r θ₁ = _
  have hcongr2 : ∀ θ₁ : ℝ,
      cauchyDeriv r (fun v ↦ ∫ x : ℝ in (0 : ℝ)..Q,
        Zfn (a + circleMap 0 r θ₁) x * Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))) / circleMap 0 r θ₁ =
      ∫ x : ℝ in (0 : ℝ)..Q,
        (φ₁ (circleMap 0 r θ₁) x / circleMap 0 r θ₁) * (-negLogDerivZeta (1 / 2 + b - (x : ℂ) * I)) := by
    intro θ₁
    rw [hinner_swap θ₁, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hderiv_φ₂ x]
    ring
  simp_rw [hcongr2]
  have hH2cont : ContinuousOn (Function.uncurry fun θ₁ x ↦
      (φ₁ (circleMap 0 r θ₁) x / circleMap 0 r θ₁) * (-negLogDerivZeta (1 / 2 + b - (x : ℂ) * I)))
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Q) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ₁ (circleMap 0 r p.1) p.2)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Q) :=
      ContinuousOn.comp (g := fun q : ℂ × ℝ ↦ φ₁ q.1 q.2) (f := fun p : ℝ × ℝ ↦ (circleMap 0 r p.1, p.2))
        hφ₁_cont (((continuous_circleMap 0 r).comp continuous_fst).continuousOn.prodMk continuousOn_snd)
        fun p _ ↦ ⟨hcm_mem p.1, trivial⟩
    exact (hc1.div ((continuous_circleMap 0 r).comp continuous_fst).continuousOn fun p _ ↦ hcm_ne p.1).mul
      (hneg_cont.comp continuous_snd).continuousOn
  rw [hswap hH2cont, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]
  have h1 := hderiv_φ₁ x
  unfold cauchyDeriv at h1
  calc (1 / (2 * Real.pi : ℂ)) *
        ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), φ₁ (circleMap 0 r θ) x / circleMap 0 r θ) *
          (-negLogDerivZeta (1 / 2 + b - (x : ℂ) * I)))
      = ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), φ₁ (circleMap 0 r θ) x / circleMap 0 r θ) *
          (-negLogDerivZeta (1 / 2 + b - (x : ℂ) * I)) := by ring
    _ = (-negLogDerivZeta (1 / 2 + a + (x : ℂ) * I)) * (-negLogDerivZeta (1 / 2 + b - (x : ℂ) * I)) := by
          rw [h1]
    _ = negLogDerivZeta (1 / 2 + a + (x : ℂ) * I) * negLogDerivZeta (1 / 2 + b - (x : ℂ) * I) := by ring

/-- Unified holomorphic dependence of the Euler product `Afn` on `ball 0 (1/50)`. -/
private theorem differentiableOn_Afn_gen {c₀ d₀ s w : ℂ}
    (hc₀ : 0 ≤ c₀.re) (hd₀ : 0 ≤ d₀.re) (hs : ‖s‖ ≤ 1) (hw : ‖w‖ ≤ 1 / 50) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p c₀) * (1 - Pfn p (d₀ + s * z) - Pfn p (d₀ + s * w) + Pfn p c₀)) /
          ((1 - Pfn p (d₀ + s * z)) * (1 - Pfn p (d₀ + s * w))) else 1) (Metric.ball 0 (1 / 50)) := by
  have h2half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hrt : (4 / 3 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
    calc (Real.sqrt 2)⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hrt
      _ = 3 / 4 := by norm_num
  let term : ℕ → ℂ → ℂ := fun p z ↦
    if Nat.Prime p then
      (Pfn p c₀ * Pfn p (d₀ + s * z) + Pfn p c₀ * Pfn p (d₀ + s * w) -
        Pfn p (d₀ + s * z) * Pfn p (d₀ + s * w) - Pfn p c₀ * Pfn p c₀) /
        ((1 - Pfn p (d₀ + s * z)) * (1 - Pfn p (d₀ + s * w)))
    else 0
  have hbound_P (p : ℕ) (hp : p.Prime) (u : ℂ) (hu : ‖u‖ ≤ 1 / 50) :
      ‖Pfn p (d₀ + s * u)‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)) ∧ ‖Pfn p (d₀ + s * u)‖ ≤ 3 / 4 := by
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hsu : ‖s * u‖ ≤ 1 / 50 := by
      rw [norm_mul]
      calc ‖s‖ * ‖u‖ ≤ 1 * (1 / 50) := mul_le_mul hs hu (norm_nonneg _) zero_le_one
        _ = 1 / 50 := one_mul _
    have hsu_re := (Complex.abs_re_le_norm (s * u)).trans hsu
    have h1 : ‖Pfn p (d₀ + s * u)‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)) := by
      rw [norm_Pfn_eq hp.pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [Complex.add_re]; linarith [(abs_le.mp hsu_re).1])
    have h2 : (p : ℝ) ^ (-(49 / 50 : ℝ)) ≤ 3 / 4 := by
      calc (p : ℝ) ^ (-(49 / 50 : ℝ))
          ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos two_pos hpR (by norm_num)
        _ ≤ 3 / 4 := h2half
    exact ⟨h1, h1.trans h2⟩
  have h1ne (p : ℕ) (hp : p.Prime) (u : ℂ) (hu : ‖u‖ ≤ 1 / 50) : 1 / 4 ≤ ‖1 - Pfn p (d₀ + s * u)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Pfn p (d₀ + s * u))
    rw [norm_one] at this
    linarith [(hbound_P p hp u hu).2]
  have hcongr_fun : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 50),
      (∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p c₀) * (1 - Pfn p (d₀ + s * z) - Pfn p (d₀ + s * w) + Pfn p c₀)) /
          ((1 - Pfn p (d₀ + s * z)) * (1 - Pfn p (d₀ + s * w))) else 1) =
      ∏' p : ℕ, (1 + term p z) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 50 := (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z‖ < 1 / 50).le
    refine tprod_congr fun p ↦ ?_
    dsimp [term]
    split_ifs with hp
    · have hne1 : 1 - Pfn p (d₀ + s * z) ≠ 0 := by intro h; have := h1ne p hp z hz'; rw [h, norm_zero] at this; linarith
      have hne2 : 1 - Pfn p (d₀ + s * w) ≠ 0 := by intro h; have := h1ne p hp w hw; rw [h, norm_zero] at this; linarith
      field_simp [hne1, hne2]; ring
    · ring
  refine (differentiableOn_tprod_one_add (a := term) Metric.isOpen_ball ?_ ?_).congr hcongr_fun
  · intro p
    dsimp [term]
    split_ifs with hp
    · intro z hz
      have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have hz' : ‖z‖ ≤ 1 / 50 := (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z‖ < 1 / 50).le
      have hdP : DifferentiableAt ℂ (fun u : ℂ ↦ Pfn p (d₀ + s * u)) z := by
        unfold Pfn
        have hlin : HasDerivAt (fun u : ℂ ↦ -1 - (d₀ + s * u)) (-s) z := by
          have h1 := ((hasDerivAt_const z d₀).fun_add ((hasDerivAt_id z).const_mul s))
          have h2 := (hasDerivAt_const z (-1 : ℂ)).fun_sub h1
          simpa using h2
        exact (hlin.const_cpow (Or.inl hpne)).differentiableAt
      have hne1 : 1 - Pfn p (d₀ + s * z) ≠ 0 := by intro h; have := h1ne p hp z hz'; rw [h, norm_zero] at this; linarith
      have hne2 : 1 - Pfn p (d₀ + s * w) ≠ 0 := by intro h; have := h1ne p hp w hw; rw [h, norm_zero] at this; linarith
      have hnum : DifferentiableAt ℂ (fun u : ℂ ↦
          Pfn p c₀ * Pfn p (d₀ + s * u) + Pfn p c₀ * Pfn p (d₀ + s * w) -
            Pfn p (d₀ + s * u) * Pfn p (d₀ + s * w) - Pfn p c₀ * Pfn p c₀) z :=
        ((((differentiableAt_const _).mul hdP).add (differentiableAt_const _)).sub
          (hdP.mul (differentiableAt_const _))).sub (differentiableAt_const _)
      have hden : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - Pfn p (d₀ + s * u)) * (1 - Pfn p (d₀ + s * w))) z :=
        ((differentiableAt_const 1).sub hdP).mul (differentiableAt_const _)
      exact (hnum.div hden (mul_ne_zero hne1 hne2)).differentiableWithinAt
    · exact differentiableOn_const 0
  · intro K hK _
    refine ⟨fun p : ℕ ↦ 64 * (p : ℝ) ^ (-(49 / 25 : ℝ)),
      (summable_rpow_neg (by norm_num : (1 : ℝ) < 49 / 25)).mul_left 64,
      Eventually.of_forall fun p z hz ↦ ?_⟩
    have hz' : ‖z‖ ≤ 1 / 50 := (by simpa [Metric.mem_ball, dist_eq_norm] using hK hz : ‖z‖ < 1 / 50).le
    dsimp [term]
    split_ifs with hp
    · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hX := (hbound_P p hp z hz').1
      have hYp := (hbound_P p hp w hw).1
      have hZp : ‖Pfn p c₀‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)) := by
        rw [norm_Pfn_eq hp.pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hsq : (p : ℝ) ^ (-(49 / 50 : ℝ)) * (p : ℝ) ^ (-(49 / 50 : ℝ)) = (p : ℝ) ^ (-(49 / 25 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      have hmul_le (x y : ℂ) (hx : ‖x‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)))
          (hy : ‖y‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ))) : ‖x * y‖ ≤ (p : ℝ) ^ (-(49 / 25 : ℝ)) := by
        rw [norm_mul, ← hsq]
        exact mul_le_mul hx hy (norm_nonneg _) (by positivity)
      have hnum : ‖Pfn p c₀ * Pfn p (d₀ + s * z) + Pfn p c₀ * Pfn p (d₀ + s * w) -
          Pfn p (d₀ + s * z) * Pfn p (d₀ + s * w) - Pfn p c₀ * Pfn p c₀‖ ≤ 4 * (p : ℝ) ^ (-(49 / 25 : ℝ)) := by
        have p1 := hmul_le _ _ hZp hX
        have p2 := hmul_le _ _ hZp hYp
        have p3 := hmul_le _ _ hX hYp
        have p4 := hmul_le _ _ hZp hZp
        have ht1 := norm_sub_le (Pfn p c₀ * Pfn p (d₀ + s * z) + Pfn p c₀ * Pfn p (d₀ + s * w) -
          Pfn p (d₀ + s * z) * Pfn p (d₀ + s * w)) (Pfn p c₀ * Pfn p c₀)
        have ht2 := norm_sub_le (Pfn p c₀ * Pfn p (d₀ + s * z) + Pfn p c₀ * Pfn p (d₀ + s * w))
          (Pfn p (d₀ + s * z) * Pfn p (d₀ + s * w))
        have ht3 := norm_add_le (Pfn p c₀ * Pfn p (d₀ + s * z)) (Pfn p c₀ * Pfn p (d₀ + s * w))
        linarith
      rw [norm_div, norm_mul]
      calc _ ≤ (4 * (p : ℝ) ^ (-(49 / 25 : ℝ))) / ((1 / 4) * (1 / 4)) :=
            div_le_div₀ (by positivity) hnum (by norm_num)
              (mul_le_mul (h1ne p hp z hz') (h1ne p hp w hw) (by norm_num) (norm_nonneg _))
        _ = 64 * (p : ℝ) ^ (-(49 / 25 : ℝ)) := by ring
    · simp only [norm_zero]; positivity

/-- Unified joint continuity of the Euler product `Afn` on `closedBall 0 (1/100)²`. -/
private theorem continuousOn_Afn_gen {c₀ d₀ s : ℂ}
    (hc₀ : 0 ≤ c₀.re) (hd₀ : 0 ≤ d₀.re) (hs : ‖s‖ ≤ 1) :
    ContinuousOn (fun q : ℂ × ℂ ↦
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p c₀) * (1 - Pfn p (d₀ + s * q.1) - Pfn p (d₀ + s * q.2) + Pfn p c₀)) /
          ((1 - Pfn p (d₀ + s * q.1)) * (1 - Pfn p (d₀ + s * q.2))) else 1)
      (Metric.closedBall (0 : ℂ) (1 / 100) ×ˢ Metric.closedBall (0 : ℂ) (1 / 100)) := by
  set S : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) (1 / 100) ×ˢ Metric.closedBall (0 : ℂ) (1 / 100)
  have h2half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hrt : (4 / 3 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
    calc (Real.sqrt 2)⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hrt
      _ = 3 / 4 := by norm_num
  let term : ℕ → ℂ × ℂ → ℂ := fun p q ↦
    if Nat.Prime p then
      (Pfn p c₀ * Pfn p (d₀ + s * q.1) + Pfn p c₀ * Pfn p (d₀ + s * q.2) -
        Pfn p (d₀ + s * q.1) * Pfn p (d₀ + s * q.2) - Pfn p c₀ * Pfn p c₀) /
        ((1 - Pfn p (d₀ + s * q.1)) * (1 - Pfn p (d₀ + s * q.2)))
    else 0
  have hbound_P (p : ℕ) (hp : p.Prime) (u : ℂ) (hu : ‖u‖ ≤ 1 / 100) :
      ‖Pfn p (d₀ + s * u)‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)) ∧ ‖Pfn p (d₀ + s * u)‖ ≤ 3 / 4 := by
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hsu : ‖s * u‖ ≤ 1 / 50 := by
      rw [norm_mul]
      calc ‖s‖ * ‖u‖ ≤ 1 * (1 / 100) := mul_le_mul hs hu (norm_nonneg _) zero_le_one
        _ ≤ 1 / 50 := by norm_num
    have hsu_re := (Complex.abs_re_le_norm (s * u)).trans hsu
    have h1 : ‖Pfn p (d₀ + s * u)‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)) := by
      rw [norm_Pfn_eq hp.pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [Complex.add_re]; linarith [(abs_le.mp hsu_re).1])
    have h2 : (p : ℝ) ^ (-(49 / 50 : ℝ)) ≤ 3 / 4 := by
      calc (p : ℝ) ^ (-(49 / 50 : ℝ))
          ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos two_pos hpR (by norm_num)
        _ ≤ 3 / 4 := h2half
    exact ⟨h1, h1.trans h2⟩
  have h1ne (p : ℕ) (hp : p.Prime) (u : ℂ) (hu : ‖u‖ ≤ 1 / 100) : 1 / 4 ≤ ‖1 - Pfn p (d₀ + s * u)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Pfn p (d₀ + s * u))
    rw [norm_one] at this
    linarith [(hbound_P p hp u hu).2]
  have hunif := hasProdUniformlyOn_one_add_of_le (a := term) (S := S)
    ((summable_rpow_neg (by norm_num : (1 : ℝ) < 49 / 25)).mul_left 64) fun p q hq ↦ by
      have h1 : ‖q.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.1
      have h2 : ‖q.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.2
      dsimp [term]
      split_ifs with hp
      · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hX := (hbound_P p hp q.1 h1).1
        have hYp := (hbound_P p hp q.2 h2).1
        have hZp : ‖Pfn p c₀‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)) := by
          rw [norm_Pfn_eq hp.pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hsq : (p : ℝ) ^ (-(49 / 50 : ℝ)) * (p : ℝ) ^ (-(49 / 50 : ℝ)) = (p : ℝ) ^ (-(49 / 25 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        have hml (x y : ℂ) (hx : ‖x‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ)))
            (hy : ‖y‖ ≤ (p : ℝ) ^ (-(49 / 50 : ℝ))) : ‖x * y‖ ≤ (p : ℝ) ^ (-(49 / 25 : ℝ)) := by
          rw [norm_mul, ← hsq]; exact mul_le_mul hx hy (norm_nonneg _) (by positivity)
        have hnum : ‖Pfn p c₀ * Pfn p (d₀ + s * q.1) + Pfn p c₀ * Pfn p (d₀ + s * q.2) -
            Pfn p (d₀ + s * q.1) * Pfn p (d₀ + s * q.2) - Pfn p c₀ * Pfn p c₀‖ ≤ 4 * (p : ℝ) ^ (-(49 / 25 : ℝ)) := by
          have p1 := hml _ _ hZp hX; have p2 := hml _ _ hZp hYp
          have p3 := hml _ _ hX hYp; have p4 := hml _ _ hZp hZp
          have ht1 := norm_sub_le (Pfn p c₀ * Pfn p (d₀ + s * q.1) + Pfn p c₀ * Pfn p (d₀ + s * q.2) -
            Pfn p (d₀ + s * q.1) * Pfn p (d₀ + s * q.2)) (Pfn p c₀ * Pfn p c₀)
          have ht2 := norm_sub_le (Pfn p c₀ * Pfn p (d₀ + s * q.1) + Pfn p c₀ * Pfn p (d₀ + s * q.2))
            (Pfn p (d₀ + s * q.1) * Pfn p (d₀ + s * q.2))
          have ht3 := norm_add_le (Pfn p c₀ * Pfn p (d₀ + s * q.1)) (Pfn p c₀ * Pfn p (d₀ + s * q.2))
          linarith
        rw [norm_div, norm_mul]
        calc _ ≤ (4 * (p : ℝ) ^ (-(49 / 25 : ℝ))) / ((1 / 4) * (1 / 4)) :=
              div_le_div₀ (by positivity) hnum (by norm_num)
                (mul_le_mul (h1ne p hp q.1 h1) (h1ne p hp q.2 h2) (by norm_num) (norm_nonneg _))
          _ = 64 * (p : ℝ) ^ (-(49 / 25 : ℝ)) := by ring
      · simp only [norm_zero]; positivity
  have htc (p : ℕ) : ContinuousOn (fun q : ℂ × ℂ ↦ 1 + term p q) S := by
    dsimp [term]
    split_ifs with hp
    · have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have hP1 : Continuous (fun q : ℂ × ℂ ↦ Pfn p (d₀ + s * q.1)) :=
        (continuous_const.sub (continuous_const.add (continuous_const.mul continuous_fst))).const_cpow (Or.inl hpne)
      have hP2 : Continuous (fun q : ℂ × ℂ ↦ Pfn p (d₀ + s * q.2)) :=
        (continuous_const.sub (continuous_const.add (continuous_const.mul continuous_snd))).const_cpow (Or.inl hpne)
      have hnum : Continuous (fun q : ℂ × ℂ ↦
          Pfn p c₀ * Pfn p (d₀ + s * q.1) + Pfn p c₀ * Pfn p (d₀ + s * q.2) -
            Pfn p (d₀ + s * q.1) * Pfn p (d₀ + s * q.2) - Pfn p c₀ * Pfn p c₀) :=
        (((continuous_const.mul hP1).add (continuous_const.mul hP2)).sub (hP1.mul hP2)).sub continuous_const
      have hden : Continuous (fun q : ℂ × ℂ ↦ (1 - Pfn p (d₀ + s * q.1)) * (1 - Pfn p (d₀ + s * q.2))) :=
        (continuous_const.sub hP1).mul (continuous_const.sub hP2)
      refine continuousOn_const.add (hnum.continuousOn.div hden.continuousOn fun q hq ↦ ?_)
      have h1 : ‖q.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.1
      have h2 : ‖q.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.2
      exact mul_ne_zero
        (by intro h; have := h1ne p hp q.1 h1; rw [h, norm_zero] at this; linarith)
        (by intro h; have := h1ne p hp q.2 h2; rw [h, norm_zero] at this; linarith)
    · simp only [add_zero]; exact continuousOn_const
  have hfin_tc (t : Finset ℕ) : ContinuousOn (fun q : ℂ × ℂ ↦ ∏ p ∈ t, (1 + term p q)) S := by
    classical
    induction t using Finset.induction_on with
    | empty => simp; exact continuousOn_const
    | @insert a t ha ih =>
      have hmul : (fun q : ℂ × ℂ ↦ ∏ p ∈ insert a t, (1 + term p q)) =
          fun q : ℂ × ℂ ↦ (1 + term a q) * ∏ p ∈ t, (1 + term p q) := by
        ext q; exact Finset.prod_insert ha
      rw [hmul]; exact (htc a).mul ih
  have hcprod := hunif.tendstoUniformlyOn.continuousOn (Eventually.of_forall hfin_tc).frequently
  refine hcprod.congr fun q hq ↦ ?_
  have h1 : ‖q.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.1
  have h2 : ‖q.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.2
  refine tprod_congr fun p ↦ ?_
  dsimp [term]
  split_ifs with hp
  · have hn1 : 1 - Pfn p (d₀ + s * q.1) ≠ 0 := by intro h; have := h1ne p hp q.1 h1; rw [h, norm_zero] at this; linarith
    have hn2 : 1 - Pfn p (d₀ + s * q.2) ≠ 0 := by intro h; have := h1ne p hp q.2 h2; rw [h, norm_zero] at this; linarith
    field_simp [hn1, hn2]; ring
  · ring

/-- `cauchyMixed` of the second main term in `rawFn` equals `M2 δ τ * (2π)^w Q^(1-w) / (1-w)`. -/
theorem cauchyMixed_Yfn_second_power_eq (hRH : RiemannHypothesis) {δ τ Q : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100) (hQ : 1 ≤ Q) :
    let a : ℂ := (δ : ℂ) + (τ : ℂ) * I
    let b : ℂ := (δ : ℂ)
    cauchyMixed (δ / 2) (fun u v ↦
      let w := a + b + u + v
      (2 * (Real.pi : ℂ)) ^ w * (Q : ℂ) ^ (1 - w) / (1 - w) *
        Yfn (-b - v) (-a - u) a b) =
    M2 δ τ * ((2 * (Real.pi : ℂ)) ^ (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I) *
      (Q : ℂ) ^ (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)) /
      (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I))) := by
  intro a b
  set r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have ha_re : a.re = δ := by dsimp [a]; simp
  have hb_re : b.re = δ := Complex.ofReal_re δ
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hQ_ne : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let f₁ : ℂ → ℂ := fun u ↦ riemannZetaInv (1 - u)
  let f₂ : ℂ → ℂ := fun v ↦ riemannZetaInv (1 - v)
  let Ppow : ℂ → ℂ → ℂ := fun u v ↦
    (2 * (Real.pi : ℂ)) ^ (a + b + u + v) * (Q : ℂ) ^ (1 - (a + b + u + v)) / (1 - (a + b + u + v))
  let H : ℂ → ℂ → ℂ := fun u v ↦
    Ppow u v * (riemannZeta (1 - a - b - u - v) * riemannZeta (1 + a + b) * Afn (-b - v) (-a - u) a b)
  have hfactor : (fun u v ↦
      let w := a + b + u + v
      (2 * (Real.pi : ℂ)) ^ w * (Q : ℂ) ^ (1 - w) / (1 - w) * Yfn (-b - v) (-a - u) a b) =
      fun u v ↦ f₁ u * f₂ v * H u v := by
    ext u v
    dsimp [Yfn, f₁, f₂, H, Ppow]
    have e1 : 1 + (-b - v) + (-a - u) = 1 - a - b - u - v := by ring
    have e2 : 1 + (-b - v) + b = 1 - v := by ring
    have e3 : 1 + (-a - u) + a = 1 - u := by ring
    rw [e1, e2, e3]
    ring
  rw [hfactor]
  have hf_diff : DifferentiableOn ℂ f₁ (Metric.closedBall 0 r) := by
    intro u hu
    have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu_re := (Complex.abs_re_le_norm u).trans hu'
    have hre : 1 / 2 < (1 - u).re := by simp; dsimp [r] at hu_re; linarith [(abs_le.mp hu_re).2]
    have hd : DifferentiableAt ℂ riemannZetaInv (1 - u) :=
      ((analyticOnNhd_riemannZetaInv_of_RH hRH) (1 - u) hre).differentiableAt
    exact (hd.comp u ((differentiableAt_const 1).sub differentiableAt_id)).differentiableWithinAt
  have h1mw_ne {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : 1 - (a + b + u + v) ≠ 0 := by
    have hu_re := (Complex.abs_re_le_norm u).trans hu
    have hv_re := (Complex.abs_re_le_norm v).trans hv
    intro h0; have := congrArg Complex.re h0; simp [ha_re, hb_re] at this
    dsimp [r] at hu_re hv_re; linarith [(abs_le.mp hu_re).2, (abs_le.mp hv_re).2]
  have hAfn_eq (u v : ℂ) :
      Afn (-b - v) (-a - u) a b =
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p (a + b)) * (1 - Pfn p (0 + (-1 : ℂ) * u) - Pfn p (0 + (-1 : ℂ) * v) + Pfn p (a + b))) /
          ((1 - Pfn p (0 + (-1 : ℂ) * u)) * (1 - Pfn p (0 + (-1 : ℂ) * v))) else 1 := by
    unfold Afn
    refine tprod_congr fun p ↦ ?_
    split_ifs with hp
    · have e1 : -a - u + a = 0 + (-1 : ℂ) * u := by ring
      have e2 : -b - v + b = 0 + (-1 : ℂ) * v := by ring
      rw [e1, e2]
    · rfl
  have hAfn_symm (u v : ℂ) :
      Afn (-b - v) (-a - u) a b =
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p (a + b)) * (1 - Pfn p (0 + (-1 : ℂ) * v) - Pfn p (0 + (-1 : ℂ) * u) + Pfn p (a + b))) /
          ((1 - Pfn p (0 + (-1 : ℂ) * v)) * (1 - Pfn p (0 + (-1 : ℂ) * u))) else 1 := by
    rw [hAfn_eq]
    refine tprod_congr fun p ↦ ?_
    split_ifs <;> ring
  have hHu : ∀ v ∈ Metric.closedBall (0 : ℂ) r, DifferentiableOn ℂ (fun u ↦ H u v) (Metric.closedBall 0 r) := by
    intro v hv
    have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have hv_re := (Complex.abs_re_le_norm v).trans hv'
    have hP_diff : DifferentiableOn ℂ (fun u ↦ Ppow u v) (Metric.closedBall 0 r) := by
      intro u hu
      have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hw_d : HasDerivAt (fun z : ℂ ↦ a + b + z + v) 1 u := by
        simpa using (((hasDerivAt_const u (a + b)).fun_add (hasDerivAt_id u)).add_const v)
      have h1_d : HasDerivAt (fun z : ℂ ↦ 1 - (a + b + z + v)) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℂ)).fun_sub hw_d
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (a + b + z + v) * (Q : ℂ) ^ (1 - (a + b + z + v))) u :=
        (hw_d.const_cpow (Or.inl h2pi_ne)).differentiableAt.mul (h1_d.const_cpow (Or.inl hQ_ne)).differentiableAt
      exact (hnum.div h1_d.differentiableAt (h1mw_ne hu' hv')).differentiableWithinAt
    have hz_diff : DifferentiableOn ℂ (fun u ↦ riemannZeta (1 - a - b - u - v)) (Metric.closedBall 0 r) := by
      intro u hu
      have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hu_re := (Complex.abs_re_le_norm u).trans hu'
      have hne1 : 1 - a - b - u - v ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp [ha_re, hb_re] at this
        dsimp [r] at hu_re hv_re; linarith [(abs_le.mp hu_re).1, (abs_le.mp hv_re).1]
      exact ((differentiableAt_riemannZeta hne1).comp u
        (((differentiableAt_const _).sub differentiableAt_id).sub (differentiableAt_const v))).differentiableWithinAt
    have hA_diff : DifferentiableOn ℂ (fun u ↦ Afn (-b - v) (-a - u) a b) (Metric.closedBall 0 r) := by
      have h0 := differentiableOn_Afn_gen (c₀ := a + b) (d₀ := 0) (s := -1) (w := v)
        (by simp [ha_re, hb_re]; linarith) (by simp) (by simp) (hv'.trans (by dsimp [r]; linarith))
      exact (h0.mono (Metric.closedBall_subset_ball (by dsimp [r]; linarith))).congr fun u _ ↦ hAfn_eq u v
    exact hP_diff.mul ((hz_diff.mul (differentiableOn_const _)).mul hA_diff)
  have hHv : ∀ u ∈ Metric.closedBall (0 : ℂ) r, DifferentiableOn ℂ (fun v ↦ H u v) (Metric.closedBall 0 r) := by
    intro u hu
    have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu_re := (Complex.abs_re_le_norm u).trans hu'
    have hP_diff : DifferentiableOn ℂ (fun v ↦ Ppow u v) (Metric.closedBall 0 r) := by
      intro v hv
      have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have hw_d : HasDerivAt (fun z : ℂ ↦ a + b + u + z) 1 v := by
        simpa using (hasDerivAt_const v (a + b + u)).fun_add (hasDerivAt_id v)
      have h1_d : HasDerivAt (fun z : ℂ ↦ 1 - (a + b + u + z)) (-1) v := by
        simpa using (hasDerivAt_const v (1 : ℂ)).fun_sub hw_d
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (a + b + u + z) * (Q : ℂ) ^ (1 - (a + b + u + z))) v :=
        (hw_d.const_cpow (Or.inl h2pi_ne)).differentiableAt.mul (h1_d.const_cpow (Or.inl hQ_ne)).differentiableAt
      exact (hnum.div h1_d.differentiableAt (h1mw_ne hu' hv')).differentiableWithinAt
    have hz_diff : DifferentiableOn ℂ (fun v ↦ riemannZeta (1 - a - b - u - v)) (Metric.closedBall 0 r) := by
      intro v hv
      have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have hv_re := (Complex.abs_re_le_norm v).trans hv'
      have hne1 : 1 - a - b - u - v ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp [ha_re, hb_re] at this
        dsimp [r] at hu_re hv_re; linarith [(abs_le.mp hu_re).1, (abs_le.mp hv_re).1]
      exact ((differentiableAt_riemannZeta hne1).comp v
        ((differentiableAt_const _).sub differentiableAt_id)).differentiableWithinAt
    have hA_diff : DifferentiableOn ℂ (fun v ↦ Afn (-b - v) (-a - u) a b) (Metric.closedBall 0 r) := by
      have h0 := differentiableOn_Afn_gen (c₀ := a + b) (d₀ := 0) (s := -1) (w := u)
        (by simp [ha_re, hb_re]; linarith) (by simp) (by simp) (hu'.trans (by dsimp [r]; linarith))
      exact (h0.mono (Metric.closedBall_subset_ball (by dsimp [r]; linarith))).congr fun v _ ↦ hAfn_symm u v
    exact hP_diff.mul ((hz_diff.mul (differentiableOn_const _)).mul hA_diff)
  have h10 : f₁ 0 = 0 := by simp [f₁, riemannZetaInv]
  have h20 : f₂ 0 = 0 := by simp [f₂, riemannZetaInv]
  rw [cauchyMixed_vanish_mul hr hf_diff hf_diff (hHu 0 (Metric.mem_closedBall_self hr.le))
    (fun u hu ↦ hHv u (Metric.sphere_subset_closedBall hu)) h10 h20]
  have hd1 : deriv f₁ 0 = -1 := hasDerivAt_riemannZetaInv_one_sub.deriv
  rw [hd1]
  have hH00 : H 0 0 =
      ((2 * (Real.pi : ℂ)) ^ (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I) *
        (Q : ℂ) ^ (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)) /
        (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I))) * M2 δ τ := by
    dsimp only [H, Ppow, M2, a, b]
    have hw0 : (δ : ℂ) + (τ : ℂ) * I + (δ : ℂ) + 0 + 0 = ((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I := by
      push_cast; ring
    have ez1 : 1 - ((δ : ℂ) + (τ : ℂ) * I) - (δ : ℂ) - 0 - 0 = 1 - 2 * (δ : ℂ) - (τ : ℂ) * I := by ring
    have ez2 : 1 + ((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ) = 1 + 2 * (δ : ℂ) + (τ : ℂ) * I := by ring
    have ea1 : -(δ : ℂ) - 0 = -(δ : ℂ) := by ring
    have ea2 : -((δ : ℂ) + (τ : ℂ) * I) - 0 = -(δ : ℂ) - (τ : ℂ) * I := by ring
    rw [hw0, ez1, ez2, ea1, ea2]
  rw [hH00]
  ring

/-- Fubini swap for `cauchyDeriv r₂` and `cauchyDeriv r₁` on jointly continuous functions. -/
theorem cauchyMixed2_swap {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {H : ℂ → ℂ → ℂ}
    (hH : ContinuousOn (fun p : ℂ × ℂ ↦ H p.1 p.2)
      (Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₂)) :
    cauchyDeriv r₂ (fun v ↦ cauchyDeriv r₁ fun u ↦ H u v) =
    cauchyDeriv r₁ (fun u ↦ cauchyDeriv r₂ fun v ↦ H u v) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hcm1_m (θ : ℝ) : circleMap (0 : ℂ) r₁ θ ∈ Metric.sphere (0 : ℂ) r₁ := by
    simp [norm_circleMap_zero, abs_of_pos hr₁]
  have hcm2_m (θ : ℝ) : circleMap (0 : ℂ) r₂ θ ∈ Metric.sphere (0 : ℂ) r₂ := by
    simp [norm_circleMap_zero, abs_of_pos hr₂]
  have hcm1_ne (θ : ℝ) : circleMap (0 : ℂ) r₁ θ ≠ 0 := by
    simp [circleMap, hr₁.ne', Complex.exp_ne_zero]
  have hcm2_ne (θ : ℝ) : circleMap (0 : ℂ) r₂ θ ≠ 0 := by
    simp [circleMap, hr₂.ne', Complex.exp_ne_zero]
  let K : ℝ → ℝ → ℂ := fun θ₂ θ₁ ↦
    H (circleMap 0 r₁ θ₁) (circleMap 0 r₂ θ₂) / (circleMap 0 r₁ θ₁ * circleMap 0 r₂ θ₂)
  have hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ H (circleMap 0 r₁ p.2) (circleMap 0 r₂ p.1))
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      hH.comp (((continuous_circleMap 0 r₁).comp continuous_snd).prodMk
        ((continuous_circleMap 0 r₂).comp continuous_fst)).continuousOn fun p _ ↦ ⟨hcm1_m p.2, hcm2_m p.1⟩
    have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ circleMap 0 r₁ p.2 * circleMap 0 r₂ p.1)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (((continuous_circleMap 0 r₁).comp continuous_snd).mul
        ((continuous_circleMap 0 r₂).comp continuous_fst)).continuousOn
    exact hc1.div hc2 fun p _ ↦ mul_ne_zero (hcm1_ne p.2) (hcm2_ne p.1)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have hint : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact (hK_cont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    refine (integrable_const M).mono' hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  have hswap := MeasureTheory.integral_integral_swap hint
  unfold cauchyDeriv
  have hlhs :
      (1 / (2 * Real.pi : ℂ)) * ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((1 / (2 * Real.pi : ℂ)) * ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi),
          H (circleMap 0 r₁ θ₁) (circleMap 0 r₂ θ₂) / circleMap 0 r₁ θ₁) / circleMap 0 r₂ θ₂ =
      (1 / (2 * Real.pi : ℂ)) ^ 2 *
        ∫ θ₂ : ℝ in Set.Ioc 0 (2 * Real.pi), ∫ θ₁ : ℝ in Set.Ioc 0 (2 * Real.pi), K θ₂ θ₁ := by
    have h1 : ∀ θ₂ : ℝ,
        ((1 / (2 * Real.pi : ℂ)) * ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi),
          H (circleMap 0 r₁ θ₁) (circleMap 0 r₂ θ₂) / circleMap 0 r₁ θ₁) / circleMap 0 r₂ θ₂ =
        (1 / (2 * Real.pi : ℂ)) * ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi), K θ₂ θ₁ := by
      intro θ₂
      rw [mul_div_assoc, ← intervalIntegral.integral_div]
      exact congrArg ((1 / (2 * Real.pi : ℂ)) * ·)
        (intervalIntegral.integral_congr fun θ₁ _ ↦ by dsimp [K]; rw [div_div])
    simp_rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h2pi_pos.le]
    ring
  have hrhs :
      (1 / (2 * Real.pi : ℂ)) * ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((1 / (2 * Real.pi : ℂ)) * ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi),
          H (circleMap 0 r₁ θ₁) (circleMap 0 r₂ θ₂) / circleMap 0 r₂ θ₂) / circleMap 0 r₁ θ₁ =
      (1 / (2 * Real.pi : ℂ)) ^ 2 *
        ∫ θ₁ : ℝ in Set.Ioc 0 (2 * Real.pi), ∫ θ₂ : ℝ in Set.Ioc 0 (2 * Real.pi), K θ₂ θ₁ := by
    have h1 : ∀ θ₁ : ℝ,
        ((1 / (2 * Real.pi : ℂ)) * ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi),
          H (circleMap 0 r₁ θ₁) (circleMap 0 r₂ θ₂) / circleMap 0 r₂ θ₂) / circleMap 0 r₁ θ₁ =
        (1 / (2 * Real.pi : ℂ)) * ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi), K θ₂ θ₁ := by
      intro θ₁
      rw [mul_div_assoc, ← intervalIntegral.integral_div]
      exact congrArg ((1 / (2 * Real.pi : ℂ)) * ·)
        (intervalIntegral.integral_congr fun θ₂ _ ↦ by dsimp [K]; rw [div_div, mul_comm (circleMap 0 r₂ θ₂)])
    simp_rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h2pi_pos.le]
    ring
  rw [hlhs, hrhs, hswap]

/-- Holomorphic dependence of `z ↦ ∫ x in 0..Q, riemannZeta (c + z + (sgn * x) * I) * ψ x` when `c.re + r < 1`. -/
private theorem differentiableOn_integral_zeta_mul {c : ℂ} {r sgn Q : ℝ} {ψ : ℝ → ℂ}
    (hc1 : c.re + r < 1) (hQ : 0 ≤ Q) (hψ : ContinuousOn ψ (Set.Icc 0 Q)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x : ℝ in (0 : ℝ)..Q, riemannZeta (c + z + ((sgn * x : ℝ) : ℂ) * I) * ψ x)
      (Metric.closedBall 0 r) := by
  let S : Set ℂ := {w : ℂ | w.re < 1}
  have hS_open : IsOpen S := isOpen_lt Complex.continuous_re continuous_const
  have hZ_diff : DifferentiableOn ℂ riemannZeta S := fun w hw ↦
    (differentiableAt_riemannZeta (by intro h; rw [h] at hw; simp [S] at hw)).differentiableWithinAt
  have hZ_an : AnalyticOnNhd ℂ riemannZeta S := hZ_diff.analyticOnNhd hS_open
  have hZ'_cont : ContinuousOn (deriv riemannZeta) S := fun w hw ↦
    (hZ_an w hw).deriv.continuousAt.continuousWithinAt
  set ρ : ℝ := (1 - (c.re + r)) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  intro z₀ hz₀
  have hz₀_norm : ‖z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₀
  have hmemS : ∀ z ∈ Metric.closedBall z₀ (ρ / 2), ∀ x : ℝ, c + z + ((sgn * x : ℝ) : ℂ) * I ∈ S := by
    intro z hz x
    have hdz : ‖z - z₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzn : ‖z‖ ≤ r + ρ / 2 := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ρ / 2 + r := add_le_add hdz hz₀_norm
        _ = r + ρ / 2 := by ring
    have hz_re := (Complex.abs_re_le_norm z).trans hzn
    dsimp [S, ρ] at *; simp; linarith [(abs_le.mp hz_re).2]
  let F : ℂ → ℝ → ℂ := fun z x ↦ riemannZeta (c + z + ((sgn * x : ℝ) : ℂ) * I) * ψ x
  let F' : ℂ → ℝ → ℂ := fun z x ↦ deriv riemannZeta (c + z + ((sgn * x : ℝ) : ℂ) * I) * ψ x
  have hF_cont (z : ℂ) (hz : z ∈ Metric.closedBall z₀ (ρ / 2)) : ContinuousOn (F z) (Set.uIcc 0 Q) := by
    rw [Set.uIcc_of_le hQ]
    have h1 : ContinuousOn (fun x : ℝ ↦ riemannZeta (c + z + ((sgn * x : ℝ) : ℂ) * I)) (Set.Icc 0 Q) :=
      hZ_diff.continuousOn.comp
        (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).continuousOn fun x _ ↦ hmemS z hz x
    exact h1.mul hψ
  have hF'_joint : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (Metric.closedBall z₀ (ρ / 2) ×ˢ Set.Icc 0 Q) := by
    have hmap : Continuous (fun p : ℂ × ℝ ↦ c + p.1 + ((sgn * p.2 : ℝ) : ℂ) * I) :=
      (continuous_const.add continuous_fst).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul continuous_const)
    have h1 : ContinuousOn (fun p : ℂ × ℝ ↦ deriv riemannZeta (c + p.1 + ((sgn * p.2 : ℝ) : ℂ) * I))
        (Metric.closedBall z₀ (ρ / 2) ×ˢ Set.Icc 0 Q) :=
      hZ'_cont.comp (hmap.continuousOn : ContinuousOn _ (Metric.closedBall z₀ (ρ / 2) ×ˢ Set.Icc 0 Q))
        fun p hp ↦ hmemS p.1 hp.1 p.2
    have h2 : ContinuousOn (fun p : ℂ × ℝ ↦ ψ p.2) (Metric.closedBall z₀ (ρ / 2) ×ˢ Set.Icc 0 Q) :=
      hψ.comp continuousOn_snd fun p hp ↦ hp.2
    exact h1.mul h2
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ (ρ / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hF'_joint
  have hF'_cont_z₀ : ContinuousOn (F' z₀) (Set.uIcc 0 Q) := by
    rw [Set.uIcc_of_le hQ]
    have h1 : ContinuousOn (fun x : ℝ ↦ deriv riemannZeta (c + z₀ + ((sgn * x : ℝ) : ℂ) * I)) (Set.Icc 0 Q) :=
      hZ'_cont.comp
        ((continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).continuousOn : ContinuousOn _ (Set.Icc 0 Q))
        fun x _ ↦ hmemS z₀ (Metric.mem_closedBall_self (by positivity)) x
    exact h1.mul hψ
  have hdiff_pt : ∀ x ∈ Set.uIoc 0 Q, ∀ z ∈ Metric.ball z₀ (ρ / 2), HasDerivAt (F · x) (F' z x) z := by
    intro x _ z hz
    have hS_pt := hmemS z (Metric.ball_subset_closedBall hz) x
    have hd1 : HasDerivAt riemannZeta (deriv riemannZeta (c + z + ((sgn * x : ℝ) : ℂ) * I))
        (c + z + ((sgn * x : ℝ) : ℂ) * I) :=
      (hZ_diff.differentiableAt (hS_open.mem_nhds hS_pt)).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ ↦ c + w + ((sgn * x : ℝ) : ℂ) * I) 1 z := by
      simpa using ((hasDerivAt_const z c).fun_add (hasDerivAt_id z)).add_const (((sgn * x : ℝ) : ℂ) * I)
    have comp_lin (g f : ℂ → ℂ) (g' f' : ℂ) (hg : HasDerivAt g g' (f z)) (hf : HasDerivAt f f' z) :
        HasDerivAt (fun w ↦ g (f w)) (g' * f') z := hg.comp z hf
    have hdc := (comp_lin riemannZeta (fun w : ℂ ↦ c + w + ((sgn * x : ℝ) : ℂ) * I) _ _ hd1 hd2).mul_const (ψ x)
    exact hdc.congr_deriv (by simp [F'])
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ (by positivity : 0 < ρ / 2))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ (by positivity : 0 < ρ / 2)) fun z hz ↦
      ((hF_cont z (Metric.ball_subset_closedBall hz)).aestronglyMeasurable measurableSet_uIcc).mono_set
        Set.uIoc_subset_uIcc)
    (hF_cont z₀ (Metric.mem_closedBall_self (by positivity))).intervalIntegrable
    ((hF'_cont_z₀.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
    (ae_of_all _ fun x hx z hz ↦ by
      rw [Set.uIoc_of_le hQ] at hx
      exact hM (z, x) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hx⟩)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun x hx z hz ↦ hdiff_pt x hx z hz)
  exact hdom.2.differentiableAt.differentiableWithinAt

/-- Differentiated qualitative Zeta Ratios asymptotic (uniform in `δ ∈ [1/log Q, 8/log Q]` and `|τ| ≤ A log Q`). -/
theorem qual_ratios_logDeriv_asymp (hRat : QualRatiosHyp) (hRH : RiemannHypothesis)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ Q₀ : ℝ, Real.exp 10000 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ δ τ : ℝ,
        1 / Real.log Q ≤ δ → δ ≤ 8 / Real.log Q → |τ| ≤ A * Real.log Q →
        ‖(∫ x : ℝ in (0 : ℝ)..Q,
            negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + ((x + τ : ℝ) : ℂ) * I) *
            negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (x : ℂ) * I)) -
          (Q : ℂ) * M1 δ τ -
          M2 δ τ * ((2 * (Real.pi : ℂ)) ^ (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I) *
            (Q : ℂ) ^ (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)) /
            (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)))‖ ≤ ε * Q := by
  classical
  set ε' : ℝ := ε / 1690000
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨Q₀₀, hQ₀₀, hR⟩ := hRat A ε' hA hε'
  refine ⟨max Q₀₀ (Real.exp 10000), le_max_right _ _, ?_⟩
  intro Q hQ δ τ hδ_lo hδ_hi hτ
  have hQ_ge₀ : Q₀₀ ≤ Q := (le_max_left _ _).trans hQ
  have hQ_exp : Real.exp 10000 ≤ Q := (le_max_right _ _).trans hQ
  have hlogQ_ge : (10000 : ℝ) ≤ Real.log Q := by
    calc (10000 : ℝ) = Real.log (Real.exp 10000) := (Real.log_exp _).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos _) hQ_exp
  have hlogQ_pos : 0 < Real.log Q := by linarith
  have hQ_ge1 : (1 : ℝ) ≤ Q := le_trans (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10000); linarith) hQ_exp
  have hQ_pos : 0 < Q := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ_small : δ ≤ 1 / 1250 := by
    calc δ ≤ 8 / Real.log Q := hδ_hi
      _ ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogQ_ge
      _ = 1 / 1250 := by norm_num
  set r₀ : ℝ := δ / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  set a : ℂ := (δ : ℂ) + (τ : ℂ) * I
  set b : ℂ := (δ : ℂ)
  have ha_re : a.re = δ := by dsimp [a]; simp
  have hb_re : b.re = δ := Complex.ofReal_re δ
  have ha_im : |a.im| ≤ A * Real.log Q := by simpa [a] using hτ
  have hb_im : |b.im| ≤ A * Real.log Q := by simp [b]; positivity
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hQ_ne : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
  -- Define F1 (LHS integral), F2 (first raw term), F3 (second raw term), H = F1 - rawFn, m, E = F1 - m
  let F1 : ℂ → ℂ → ℂ := fun u v ↦
    ∫ x : ℝ in (0 : ℝ)..Q, Zfn (a + u) x * Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))
  let F2 : ℂ → ℂ → ℂ := fun u v ↦ (Q : ℂ) * Yfn (a + u) (b + v) a b
  let F3 : ℂ → ℂ → ℂ := fun u v ↦
    let w := a + b + u + v
    (2 * (Real.pi : ℂ)) ^ w * (Q : ℂ) ^ (1 - w) / (1 - w) * Yfn (-b - v) (-a - u) a b
  let H : ℂ → ℂ → ℂ := fun u v ↦ F1 u v - rawFn Q a b u v
  let m : ℂ → ℂ → ℂ := fun u v ↦
    if h : ‖u‖ ≤ 1 / 100 ∧ ‖v‖ ≤ 1 / 100 then
      Classical.choose (hR Q hQ_ge₀ a b u v (by rwa [ha_re]) (by rwa [ha_re])
        (by rwa [hb_re]) (by rwa [hb_re]) ha_im hb_im h.1 h.2)
    else 0
  let E : ℂ → ℂ → ℂ := fun u v ↦ F1 u v - m u v
  have hm_spec {u v : ℂ} (hu : ‖u‖ ≤ 1 / 100) (hv : ‖v‖ ≤ 1 / 100) :
      (if a + b + u + v = 0 then Filter.Tendsto (fun z ↦ rawFn Q a b z v) (nhdsWithin u {u}ᶜ) (nhds (m u v))
        else m u v = rawFn Q a b u v) ∧
      ‖E u v‖ ≤ ε' * Q := by
    have hsp := Classical.choose_spec (hR Q hQ_ge₀ a b u v (by rwa [ha_re]) (by rwa [ha_re])
      (by rwa [hb_re]) (by rwa [hb_re]) ha_im hb_im hu hv)
    have hm_eq : m u v = Classical.choose (hR Q hQ_ge₀ a b u v (by rwa [ha_re]) (by rwa [ha_re])
      (by rwa [hb_re]) (by rwa [hb_re]) ha_im hb_im hu hv) := by
      dsimp [m]; simp only [hu, hv, and_self, ↓reduceDIte]
    exact ⟨by simpa only [hm_eq] using hsp.1, by simpa only [E, F1, hm_eq] using hsp.2.2⟩
  have hE_eq_H {u v : ℂ} (hu : ‖u‖ ≤ 1 / 100) (hv : ‖v‖ ≤ 1 / 100) (hne : a + b + u + v ≠ 0) :
      E u v = H u v := by
    have h1 := (hm_spec hu hv).1
    simp only [hne, ↓reduceIte] at h1
    dsimp [E, H]; rw [h1]
  -- Non-vanishing of denominators and Afn rewrites on closedBall 0 (1/50)
  have hZ0_ne (c : ℂ) (hc : c.re = δ) (x : ℝ) : Zfn c x ≠ 0 := by
    unfold Zfn; exact riemannZeta_ne_zero_of_RH hRH (by simp [hc]; linarith)
  have hZ0_cont (c : ℂ) (hc : c.re = δ) (sgn : ℝ) : Continuous (fun x : ℝ ↦ Zfn c (sgn * x)) := by
    apply continuous_iff_continuousAt.mpr; intro x
    have hne1 : 1 / 2 + c + ((sgn * x : ℝ) : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hc] at this; linarith
    have hmap : Continuous (fun y : ℝ ↦ (1 / 2 : ℂ) + c + ((sgn * y : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun y : ℝ ↦ (1 / 2 : ℂ) + c + ((sgn * y : ℝ) : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt (hmap.continuousAt (x := x))
  have h1mw_ne {u v : ℂ} (hu : ‖u‖ ≤ 1 / 50) (hv : ‖v‖ ≤ 1 / 50) : 1 - (a + b + u + v) ≠ 0 := by
    have hu_re := (Complex.abs_re_le_norm u).trans hu
    have hv_re := (Complex.abs_re_le_norm v).trans hv
    intro h0; have := congrArg Complex.re h0; simp [ha_re, hb_re] at this
    linarith [(abs_le.mp hu_re).2, (abs_le.mp hv_re).2]
  have hA1_eq (u v : ℂ) :
      Afn (a + u) (b + v) a b =
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p (a + b)) * (1 - Pfn p ((a + b) + (1 : ℂ) * u) - Pfn p ((a + b) + (1 : ℂ) * v) + Pfn p (a + b))) /
          ((1 - Pfn p ((a + b) + (1 : ℂ) * u)) * (1 - Pfn p ((a + b) + (1 : ℂ) * v))) else 1 := by
    unfold Afn
    refine tprod_congr fun p ↦ ?_
    split_ifs with hp
    · have e1 : b + v + a = (a + b) + (1 : ℂ) * v := by ring
      have e2 : a + u + b = (a + b) + (1 : ℂ) * u := by ring
      rw [e1, e2]; ring
    · rfl
  have hA1_symm (u v : ℂ) :
      Afn (a + u) (b + v) a b =
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p (a + b)) * (1 - Pfn p ((a + b) + (1 : ℂ) * v) - Pfn p ((a + b) + (1 : ℂ) * u) + Pfn p (a + b))) /
          ((1 - Pfn p ((a + b) + (1 : ℂ) * v)) * (1 - Pfn p ((a + b) + (1 : ℂ) * u))) else 1 := by
    rw [hA1_eq]; refine tprod_congr fun p ↦ ?_; split_ifs <;> ring
  have hA2_eq (u v : ℂ) :
      Afn (-b - v) (-a - u) a b =
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p (a + b)) * (1 - Pfn p (0 + (-1 : ℂ) * u) - Pfn p (0 + (-1 : ℂ) * v) + Pfn p (a + b))) /
          ((1 - Pfn p (0 + (-1 : ℂ) * u)) * (1 - Pfn p (0 + (-1 : ℂ) * v))) else 1 := by
    unfold Afn
    refine tprod_congr fun p ↦ ?_
    split_ifs with hp
    · have e1 : -a - u + a = 0 + (-1 : ℂ) * u := by ring
      have e2 : -b - v + b = 0 + (-1 : ℂ) * v := by ring
      rw [e1, e2]
    · rfl
  have hA2_symm (u v : ℂ) :
      Afn (-b - v) (-a - u) a b =
      ∏' p : ℕ, if Nat.Prime p then
        ((1 - Pfn p (a + b)) * (1 - Pfn p (0 + (-1 : ℂ) * v) - Pfn p (0 + (-1 : ℂ) * u) + Pfn p (a + b))) /
          ((1 - Pfn p (0 + (-1 : ℂ) * v)) * (1 - Pfn p (0 + (-1 : ℂ) * u))) else 1 := by
    rw [hA2_eq]; refine tprod_congr fun p ↦ ?_; split_ifs <;> ring
  -- Joint continuity of F1 on closedBall 0 (1/100)²
  set B100 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) (1 / 100) ×ˢ Metric.closedBall (0 : ℂ) (1 / 100)
  have hF1_cont_B : ContinuousOn (fun p : ℂ × ℂ ↦ F1 p.1 p.2) B100 := by
    let K1 : (ℂ × ℂ) × ℝ → ℂ := fun q ↦
      Zfn (a + q.1.1) q.2 * Zfn (b + q.1.2) (-q.2) / (Zfn a q.2 * Zfn b (-q.2))
    have hjoint : ContinuousOn K1 (B100 ×ˢ Set.Icc 0 Q) := by
      have hc1 : ContinuousOn (fun q : (ℂ × ℂ) × ℝ ↦ Zfn (a + q.1.1) q.2) (B100 ×ˢ Set.Icc 0 Q) := by
        intro q hq
        have hw : ‖q.1.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.1.1
        have hw_re := (Complex.abs_re_le_norm q.1.1).trans hw
        have hne1 : 1 / 2 + (a + q.1.1) + (q.2 : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp [ha_re] at this; linarith [(abs_le.mp hw_re).2]
        have hmap : Continuous (fun p : (ℂ × ℂ) × ℝ ↦ 1 / 2 + (a + p.1.1) + (p.2 : ℂ) * I) :=
          (continuous_const.add (continuous_const.add (continuous_fst.comp continuous_fst))).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
        exact (ContinuousAt.comp (g := riemannZeta)
          (f := fun p : (ℂ × ℂ) × ℝ ↦ 1 / 2 + (a + p.1.1) + (p.2 : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt
          (hmap.continuousAt (x := q))).continuousWithinAt
      have hc2 : ContinuousOn (fun q : (ℂ × ℂ) × ℝ ↦ Zfn (b + q.1.2) (-q.2)) (B100 ×ˢ Set.Icc 0 Q) := by
        intro q hq
        have hw : ‖q.1.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.1.2
        have hw_re := (Complex.abs_re_le_norm q.1.2).trans hw
        have hne1 : 1 / 2 + (b + q.1.2) + ((-q.2 : ℝ) : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp [hb_re] at this; linarith [(abs_le.mp hw_re).2]
        have hmap : Continuous (fun p : (ℂ × ℂ) × ℝ ↦ 1 / 2 + (b + p.1.2) + ((-p.2 : ℝ) : ℂ) * I) :=
          (continuous_const.add (continuous_const.add (continuous_snd.comp continuous_fst))).add
            ((Complex.continuous_ofReal.comp continuous_snd.neg).mul continuous_const)
        exact (ContinuousAt.comp (g := riemannZeta)
          (f := fun p : (ℂ × ℂ) × ℝ ↦ 1 / 2 + (b + p.1.2) + ((-p.2 : ℝ) : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt
          (hmap.continuousAt (x := q))).continuousWithinAt
      have hc3 : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ Zfn a q.2 * Zfn b (-q.2)) :=
        ((by simpa using hZ0_cont a ha_re 1 : Continuous fun x : ℝ ↦ Zfn a x).comp continuous_snd).mul
          ((by simpa using hZ0_cont b hb_re (-1) : Continuous fun x : ℝ ↦ Zfn b (-x)).comp continuous_snd)
      exact (hc1.mul hc2).div hc3.continuousOn fun q _ ↦ mul_ne_zero (hZ0_ne a ha_re q.2) (hZ0_ne b hb_re (-q.2))
    obtain ⟨M, hM⟩ := (((isCompact_closedBall (0 : ℂ) (1 / 100)).prod
      (isCompact_closedBall (0 : ℂ) (1 / 100))).prod isCompact_Icc).exists_bound_of_continuousOn hjoint
    have hcont_set : ContinuousOn (fun p : ℂ × ℂ ↦ ∫ x : ℝ in Set.Ioc 0 Q, K1 (p, x)) B100 := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
      · intro p hp
        have hcp : ContinuousOn (fun x : ℝ ↦ K1 (p, x)) (Set.Icc 0 Q) :=
          hjoint.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hp, hx⟩
        exact (hcp.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
      · intro p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM (p, x) ⟨hp, Set.Ioc_subset_Icc_self hx⟩
      · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hjoint.comp (continuousOn_id.prodMk continuousOn_const)
          fun p hp ↦ ⟨hp, Set.Ioc_subset_Icc_self hx⟩
    exact hcont_set.congr fun p _ ↦ intervalIntegral.integral_of_le hQ_pos.le
  -- Joint continuity of F2, F3 on any subset S ⊆ B100 where a + b + u + v ≠ 0
  have hF23_cont {S : Set (ℂ × ℂ)} (hSB : S ⊆ B100) (hSne : ∀ p ∈ S, a + b + p.1 + p.2 ≠ 0) :
      ContinuousOn (fun p : ℂ × ℂ ↦ F2 p.1 p.2) S ∧ ContinuousOn (fun p : ℂ × ℂ ↦ F3 p.1 p.2) S := by
    have hA1_c : ContinuousOn (fun p : ℂ × ℂ ↦ Afn (a + p.1) (b + p.2) a b) S :=
      ((continuousOn_Afn_gen (c₀ := a + b) (d₀ := a + b) (s := 1)
        (by simp [ha_re, hb_re]; linarith) (by simp [ha_re, hb_re]; linarith) (by simp)).mono hSB).congr
        fun p _ ↦ hA1_eq p.1 p.2
    have hA2_c : ContinuousOn (fun p : ℂ × ℂ ↦ Afn (-b - p.2) (-a - p.1) a b) S :=
      ((continuousOn_Afn_gen (c₀ := a + b) (d₀ := 0) (s := -1)
        (by simp [ha_re, hb_re]; linarith) (by simp) (by simp)).mono hSB).congr
        fun p _ ↦ hA2_eq p.1 p.2
    have hF2_c : ContinuousOn (fun p : ℂ × ℂ ↦ F2 p.1 p.2) S := by
      dsimp [F2, Yfn]
      have hz1 : ContinuousOn (fun p : ℂ × ℂ ↦ riemannZeta (1 + (a + p.1) + (b + p.2))) S := by
        intro p hp
        have hne1 : 1 + (a + p.1) + (b + p.2) ≠ 1 := by
          intro h; apply hSne p hp; linear_combination h
        have hmap : Continuous (fun q : ℂ × ℂ ↦ 1 + (a + q.1) + (b + q.2)) :=
          (continuous_const.add (continuous_const.add continuous_fst)).add (continuous_const.add continuous_snd)
        exact (ContinuousAt.comp (g := riemannZeta) (f := fun q : ℂ × ℂ ↦ 1 + (a + q.1) + (b + q.2))
          (differentiableAt_riemannZeta hne1).continuousAt (hmap.continuousAt (x := p))).continuousWithinAt
      have hiz1 : ContinuousOn (fun p : ℂ × ℂ ↦ riemannZetaInv (1 + (a + p.1) + b)) S := by
        intro p hp
        have h1 : ‖p.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hSB hp).1
        have hre : 1 / 2 < (1 + (a + p.1) + b).re := by
          have := (Complex.abs_re_le_norm p.1).trans h1
          simp [ha_re, hb_re]; linarith [(abs_le.mp this).1]
        have hmap : Continuous (fun q : ℂ × ℂ ↦ 1 + (a + q.1) + b) :=
          (continuous_const.add (continuous_const.add continuous_fst)).add continuous_const
        exact (ContinuousAt.comp (g := riemannZetaInv) (f := fun q : ℂ × ℂ ↦ 1 + (a + q.1) + b)
          ((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).continuousAt (hmap.continuousAt (x := p))).continuousWithinAt
      have hiz2 : ContinuousOn (fun p : ℂ × ℂ ↦ riemannZetaInv (1 + (b + p.2) + a)) S := by
        intro p hp
        have h2 : ‖p.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hSB hp).2
        have hre : 1 / 2 < (1 + (b + p.2) + a).re := by
          have := (Complex.abs_re_le_norm p.2).trans h2
          simp [ha_re, hb_re]; linarith [(abs_le.mp this).1]
        have hmap : Continuous (fun q : ℂ × ℂ ↦ 1 + (b + q.2) + a) :=
          (continuous_const.add (continuous_const.add continuous_snd)).add continuous_const
        exact (ContinuousAt.comp (g := riemannZetaInv) (f := fun q : ℂ × ℂ ↦ 1 + (b + q.2) + a)
          ((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).continuousAt (hmap.continuousAt (x := p))).continuousWithinAt
      exact continuousOn_const.mul ((((hz1.mul continuousOn_const).mul hiz1).mul hiz2).mul hA1_c)
    have hF3_c : ContinuousOn (fun p : ℂ × ℂ ↦ F3 p.1 p.2) S := by
      dsimp [F3, Yfn]
      have hw_c : Continuous (fun q : ℂ × ℂ ↦ a + b + q.1 + q.2) :=
        (continuous_const.add continuous_fst).add continuous_snd
      have hpow_c : ContinuousOn (fun p : ℂ × ℂ ↦
          (2 * (Real.pi : ℂ)) ^ (a + b + p.1 + p.2) * (Q : ℂ) ^ (1 - (a + b + p.1 + p.2)) /
            (1 - (a + b + p.1 + p.2))) S := by
        have hnum : Continuous (fun q : ℂ × ℂ ↦
            (2 * (Real.pi : ℂ)) ^ (a + b + q.1 + q.2) * (Q : ℂ) ^ (1 - (a + b + q.1 + q.2))) :=
          (hw_c.const_cpow (Or.inl h2pi_ne)).mul ((continuous_const.sub hw_c).const_cpow (Or.inl hQ_ne))
        refine hnum.continuousOn.div (continuous_const.sub hw_c).continuousOn fun p hp ↦ ?_
        have h1 : ‖p.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hSB hp).1
        have h2 : ‖p.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hSB hp).2
        exact h1mw_ne (h1.trans (by norm_num)) (h2.trans (by norm_num))
      have hz2 : ContinuousOn (fun p : ℂ × ℂ ↦ riemannZeta (1 + (-b - p.2) + (-a - p.1))) S := by
        intro p hp
        have hne1 : 1 + (-b - p.2) + (-a - p.1) ≠ 1 := by
          intro h; apply hSne p hp; linear_combination -h
        have hmap : Continuous (fun q : ℂ × ℂ ↦ 1 + (-b - q.2) + (-a - q.1)) :=
          (continuous_const.add (continuous_const.sub continuous_snd)).add (continuous_const.sub continuous_fst)
        exact (ContinuousAt.comp (g := riemannZeta) (f := fun q : ℂ × ℂ ↦ 1 + (-b - q.2) + (-a - q.1))
          (differentiableAt_riemannZeta hne1).continuousAt (hmap.continuousAt (x := p))).continuousWithinAt
      have hiz1 : ContinuousOn (fun p : ℂ × ℂ ↦ riemannZetaInv (1 + (-b - p.2) + b)) S := by
        intro p hp
        have h2 : ‖p.2‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hSB hp).2
        have hre : 1 / 2 < (1 + (-b - p.2) + b).re := by
          have := (Complex.abs_re_le_norm p.2).trans h2
          simp; linarith [(abs_le.mp this).2]
        have hmap : Continuous (fun q : ℂ × ℂ ↦ 1 + (-b - q.2) + b) :=
          (continuous_const.add (continuous_const.sub continuous_snd)).add continuous_const
        exact (ContinuousAt.comp (g := riemannZetaInv) (f := fun q : ℂ × ℂ ↦ 1 + (-b - q.2) + b)
          ((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).continuousAt (hmap.continuousAt (x := p))).continuousWithinAt
      have hiz2 : ContinuousOn (fun p : ℂ × ℂ ↦ riemannZetaInv (1 + (-a - p.1) + a)) S := by
        intro p hp
        have h1 : ‖p.1‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hSB hp).1
        have hre : 1 / 2 < (1 + (-a - p.1) + a).re := by
          have := (Complex.abs_re_le_norm p.1).trans h1
          simp; linarith [(abs_le.mp this).2]
        have hmap : Continuous (fun q : ℂ × ℂ ↦ 1 + (-a - q.1) + a) :=
          (continuous_const.add (continuous_const.sub continuous_fst)).add continuous_const
        exact (ContinuousAt.comp (g := riemannZetaInv) (f := fun q : ℂ × ℂ ↦ 1 + (-a - q.1) + a)
          ((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).continuousAt (hmap.continuousAt (x := p))).continuousWithinAt
      exact hpow_c.mul ((((hz2.mul continuousOn_const).mul hiz1).mul hiz2).mul hA2_c)
    exact ⟨hF2_c, hF3_c⟩
  -- Differentiability of F1 in u and in v on closedBall 0 (1/100)
  have hF1_diff_u (v : ℂ) (hv : ‖v‖ ≤ 1 / 100) :
      DifferentiableOn ℂ (fun u ↦ F1 u v) (Metric.closedBall 0 (1 / 100)) := by
    have hψ : ContinuousOn (fun x : ℝ ↦ Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))) (Set.Icc 0 Q) := by
      have hnum : ContinuousOn (fun x : ℝ ↦ Zfn (b + v) (-x)) (Set.Icc 0 Q) := by
        intro x _
        have hv_re := (Complex.abs_re_le_norm v).trans hv
        have hne1 : 1 / 2 + (b + v) + ((-x : ℝ) : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp [hb_re] at this; linarith [(abs_le.mp hv_re).2]
        have hmap : Continuous (fun y : ℝ ↦ 1 / 2 + (b + v) + ((-y : ℝ) : ℂ) * I) :=
          continuous_const.add ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const)
        exact (ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ ↦ 1 / 2 + (b + v) + ((-y : ℝ) : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt (hmap.continuousAt (x := x))).continuousWithinAt
      have hden : Continuous (fun x : ℝ ↦ Zfn a x * Zfn b (-x)) :=
        (by simpa using hZ0_cont a ha_re 1 : Continuous fun x : ℝ ↦ Zfn a x).mul
          (by simpa using hZ0_cont b hb_re (-1) : Continuous fun x : ℝ ↦ Zfn b (-x))
      exact hnum.div hden.continuousOn fun x _ ↦ mul_ne_zero (hZ0_ne a ha_re x) (hZ0_ne b hb_re (-x))
    have h0 := differentiableOn_integral_zeta_mul (c := 1 / 2 + a) (r := 1 / 100) (sgn := 1) (Q := Q)
      (by simp [ha_re]; linarith) hQ_pos.le hψ
    refine h0.congr fun u _ ↦ ?_
    dsimp [F1, Zfn]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have heq : (1 / 2 : ℂ) + (a + u) + (x : ℂ) * I = 1 / 2 + a + u + ((1 * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]; ring
  have hF1_diff_v (u : ℂ) (hu : ‖u‖ ≤ 1 / 100) :
      DifferentiableOn ℂ (fun v ↦ F1 u v) (Metric.closedBall 0 (1 / 100)) := by
    have hψ : ContinuousOn (fun x : ℝ ↦ Zfn (a + u) x / (Zfn a x * Zfn b (-x))) (Set.Icc 0 Q) := by
      have hnum : ContinuousOn (fun x : ℝ ↦ Zfn (a + u) x) (Set.Icc 0 Q) := by
        intro x _
        have hu_re := (Complex.abs_re_le_norm u).trans hu
        have hne1 : 1 / 2 + (a + u) + (x : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp [ha_re] at this; linarith [(abs_le.mp hu_re).2]
        have hmap : Continuous (fun y : ℝ ↦ 1 / 2 + (a + u) + (y : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ ↦ 1 / 2 + (a + u) + (y : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt (hmap.continuousAt (x := x))).continuousWithinAt
      have hden : Continuous (fun x : ℝ ↦ Zfn a x * Zfn b (-x)) :=
        (by simpa using hZ0_cont a ha_re 1 : Continuous fun x : ℝ ↦ Zfn a x).mul
          (by simpa using hZ0_cont b hb_re (-1) : Continuous fun x : ℝ ↦ Zfn b (-x))
      exact hnum.div hden.continuousOn fun x _ ↦ mul_ne_zero (hZ0_ne a ha_re x) (hZ0_ne b hb_re (-x))
    have h0 := differentiableOn_integral_zeta_mul (c := 1 / 2 + b) (r := 1 / 100) (sgn := -1) (Q := Q)
      (by simp [hb_re]; linarith) hQ_pos.le hψ
    refine h0.congr fun v _ ↦ ?_
    dsimp [F1, Zfn]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have heq : (1 / 2 : ℂ) + (b + v) + ((-x : ℝ) : ℂ) * I = 1 / 2 + b + v + ((-1 * x : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [heq]; ring
  -- Differentiability of rawFn in u (for fixed v) and in v (for fixed u) wherever a + b + u + v ≠ 0
  have diff_comp (g f : ℂ → ℂ) (w : ℂ) (hg : DifferentiableAt ℂ g (f w)) (hf : DifferentiableAt ℂ f w) :
      DifferentiableAt ℂ (fun z ↦ g (f z)) w := hg.comp w hf
  have hraw_diff_v {u : ℂ} (hu : ‖u‖ ≤ 1 / 100) {T : Set ℂ} (hT : T ⊆ Metric.closedBall 0 (1 / 100))
      (hne : ∀ v ∈ T, a + b + u + v ≠ 0) :
      DifferentiableOn ℂ (fun v ↦ rawFn Q a b u v) T := by
    have hA1_d : DifferentiableOn ℂ (fun v ↦ Afn (a + u) (b + v) a b) T :=
      ((differentiableOn_Afn_gen (c₀ := a + b) (d₀ := a + b) (s := 1) (w := u)
        (by simp [ha_re, hb_re]; linarith) (by simp [ha_re, hb_re]; linarith) (by simp)
        (hu.trans (by norm_num))).mono (hT.trans (Metric.closedBall_subset_ball (by norm_num)))).congr
        fun v _ ↦ hA1_symm u v
    have hA2_d : DifferentiableOn ℂ (fun v ↦ Afn (-b - v) (-a - u) a b) T :=
      ((differentiableOn_Afn_gen (c₀ := a + b) (d₀ := 0) (s := -1) (w := u)
        (by simp [ha_re, hb_re]; linarith) (by simp) (by simp)
        (hu.trans (by norm_num))).mono (hT.trans (Metric.closedBall_subset_ball (by norm_num)))).congr
        fun v _ ↦ hA2_symm u v
    have h1_d : DifferentiableOn ℂ (fun v ↦ F2 u v) T := by
      intro v hv
      have hv' : ‖v‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hT hv
      have hne1 : 1 + (a + u) + (b + v) ≠ 1 := by intro h; apply hne v hv; linear_combination h
      have hz : DifferentiableAt ℂ (fun z ↦ riemannZeta (1 + (a + u) + (b + z))) v :=
        diff_comp riemannZeta (fun z ↦ 1 + (a + u) + (b + z)) v (differentiableAt_riemannZeta hne1)
          ((differentiableAt_const _).add ((differentiableAt_const b).add differentiableAt_id))
      have hre : 1 / 2 < (1 + (b + v) + a).re := by
        have := (Complex.abs_re_le_norm v).trans hv'; simp [ha_re, hb_re]; linarith [(abs_le.mp this).1]
      have hiz : DifferentiableAt ℂ (fun z ↦ riemannZetaInv (1 + (b + z) + a)) v :=
        diff_comp riemannZetaInv (fun z ↦ 1 + (b + z) + a) v
          (((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).differentiableAt)
          (((differentiableAt_const 1).add ((differentiableAt_const b).add differentiableAt_id)).add
            (differentiableAt_const a))
      exact ((differentiableWithinAt_const _).mul
        ((((hz.differentiableWithinAt.mul (differentiableWithinAt_const _)).mul
          (differentiableWithinAt_const _)).mul hiz.differentiableWithinAt).mul (hA1_d v hv)))
    have h2_d : DifferentiableOn ℂ (fun v ↦ F3 u v) T := by
      intro v hv
      have hv' : ‖v‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hT hv
      have hw_d : HasDerivAt (fun z : ℂ ↦ a + b + u + z) 1 v := by
        simpa using (hasDerivAt_const v (a + b + u)).fun_add (hasDerivAt_id v)
      have h1mw_d : HasDerivAt (fun z : ℂ ↦ 1 - (a + b + u + z)) (-1) v := by
        simpa using (hasDerivAt_const v (1 : ℂ)).fun_sub hw_d
      have hpow : DifferentiableAt ℂ (fun z : ℂ ↦
          (2 * (Real.pi : ℂ)) ^ (a + b + u + z) * (Q : ℂ) ^ (1 - (a + b + u + z)) /
            (1 - (a + b + u + z))) v :=
        ((hw_d.const_cpow (Or.inl h2pi_ne)).differentiableAt.mul
          (h1mw_d.const_cpow (Or.inl hQ_ne)).differentiableAt).div
          h1mw_d.differentiableAt (h1mw_ne (hu.trans (by norm_num)) (hv'.trans (by norm_num)))
      have hne1 : 1 + (-b - v) + (-a - u) ≠ 1 := by intro h; apply hne v hv; linear_combination -h
      have hz : DifferentiableAt ℂ (fun z ↦ riemannZeta (1 + (-b - z) + (-a - u))) v :=
        diff_comp riemannZeta (fun z ↦ 1 + (-b - z) + (-a - u)) v (differentiableAt_riemannZeta hne1)
          (((differentiableAt_const 1).add ((differentiableAt_const (-b)).sub differentiableAt_id)).add
            (differentiableAt_const (-a - u)))
      have hre : 1 / 2 < (1 + (-b - v) + b).re := by
        have := (Complex.abs_re_le_norm v).trans hv'; simp; linarith [(abs_le.mp this).2]
      have hiz : DifferentiableAt ℂ (fun z ↦ riemannZetaInv (1 + (-b - z) + b)) v :=
        diff_comp riemannZetaInv (fun z ↦ 1 + (-b - z) + b) v
          (((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).differentiableAt)
          (((differentiableAt_const 1).add ((differentiableAt_const (-b)).sub differentiableAt_id)).add
            (differentiableAt_const b))
      exact hpow.differentiableWithinAt.mul
        ((((hz.differentiableWithinAt.mul (differentiableWithinAt_const _)).mul
          hiz.differentiableWithinAt).mul (differentiableWithinAt_const _)).mul (hA2_d v hv))
    exact h1_d.add h2_d
  have hraw_diff_u {v : ℂ} (hv : ‖v‖ ≤ 1 / 100) {T : Set ℂ} (hT : T ⊆ Metric.closedBall 0 (1 / 100))
      (hne : ∀ u ∈ T, a + b + u + v ≠ 0) :
      DifferentiableOn ℂ (fun u ↦ rawFn Q a b u v) T := by
    have hA1_d : DifferentiableOn ℂ (fun u ↦ Afn (a + u) (b + v) a b) T :=
      ((differentiableOn_Afn_gen (c₀ := a + b) (d₀ := a + b) (s := 1) (w := v)
        (by simp [ha_re, hb_re]; linarith) (by simp [ha_re, hb_re]; linarith) (by simp)
        (hv.trans (by norm_num))).mono (hT.trans (Metric.closedBall_subset_ball (by norm_num)))).congr
        fun u _ ↦ hA1_eq u v
    have hA2_d : DifferentiableOn ℂ (fun u ↦ Afn (-b - v) (-a - u) a b) T :=
      ((differentiableOn_Afn_gen (c₀ := a + b) (d₀ := 0) (s := -1) (w := v)
        (by simp [ha_re, hb_re]; linarith) (by simp) (by simp)
        (hv.trans (by norm_num))).mono (hT.trans (Metric.closedBall_subset_ball (by norm_num)))).congr
        fun u _ ↦ hA2_eq u v
    have h1_d : DifferentiableOn ℂ (fun u ↦ F2 u v) T := by
      intro u hu
      have hu' : ‖u‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hT hu
      have hne1 : 1 + (a + u) + (b + v) ≠ 1 := by intro h; apply hne u hu; linear_combination h
      have hz : DifferentiableAt ℂ (fun z ↦ riemannZeta (1 + (a + z) + (b + v))) u :=
        diff_comp riemannZeta (fun z ↦ 1 + (a + z) + (b + v)) u (differentiableAt_riemannZeta hne1)
          (((differentiableAt_const 1).add ((differentiableAt_const a).add differentiableAt_id)).add
            (differentiableAt_const (b + v)))
      have hre : 1 / 2 < (1 + (a + u) + b).re := by
        have := (Complex.abs_re_le_norm u).trans hu'; simp [ha_re, hb_re]; linarith [(abs_le.mp this).1]
      have hiz : DifferentiableAt ℂ (fun z ↦ riemannZetaInv (1 + (a + z) + b)) u :=
        diff_comp riemannZetaInv (fun z ↦ 1 + (a + z) + b) u
          (((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).differentiableAt)
          (((differentiableAt_const 1).add ((differentiableAt_const a).add differentiableAt_id)).add
            (differentiableAt_const b))
      exact ((differentiableWithinAt_const _).mul
        ((((hz.differentiableWithinAt.mul (differentiableWithinAt_const _)).mul
          hiz.differentiableWithinAt).mul (differentiableWithinAt_const _)).mul (hA1_d u hu)))
    have h2_d : DifferentiableOn ℂ (fun u ↦ F3 u v) T := by
      intro u hu
      have hu' : ‖u‖ ≤ 1 / 100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hT hu
      have hw_d : HasDerivAt (fun z : ℂ ↦ a + b + z + v) 1 u := by
        simpa using ((hasDerivAt_const u (a + b)).fun_add (hasDerivAt_id u)).add_const v
      have h1mw_d : HasDerivAt (fun z : ℂ ↦ 1 - (a + b + z + v)) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℂ)).fun_sub hw_d
      have hpow : DifferentiableAt ℂ (fun z : ℂ ↦
          (2 * (Real.pi : ℂ)) ^ (a + b + z + v) * (Q : ℂ) ^ (1 - (a + b + z + v)) /
            (1 - (a + b + z + v))) u :=
        ((hw_d.const_cpow (Or.inl h2pi_ne)).differentiableAt.mul
          (h1mw_d.const_cpow (Or.inl hQ_ne)).differentiableAt).div
          h1mw_d.differentiableAt (h1mw_ne (hu'.trans (by norm_num)) (hv.trans (by norm_num)))
      have hne1 : 1 + (-b - v) + (-a - u) ≠ 1 := by intro h; apply hne u hu; linear_combination -h
      have hz : DifferentiableAt ℂ (fun z ↦ riemannZeta (1 + (-b - v) + (-a - z))) u :=
        diff_comp riemannZeta (fun z ↦ 1 + (-b - v) + (-a - z)) u (differentiableAt_riemannZeta hne1)
          ((differentiableAt_const _).add ((differentiableAt_const (-a)).sub differentiableAt_id))
      have hre : 1 / 2 < (1 + (-a - u) + a).re := by
        have := (Complex.abs_re_le_norm u).trans hu'; simp; linarith [(abs_le.mp this).2]
      have hiz : DifferentiableAt ℂ (fun z ↦ riemannZetaInv (1 + (-a - z) + a)) u :=
        diff_comp riemannZetaInv (fun z ↦ 1 + (-a - z) + a) u
          (((analyticOnNhd_riemannZetaInv_of_RH hRH) _ hre).differentiableAt)
          (((differentiableAt_const 1).add ((differentiableAt_const (-a)).sub differentiableAt_id)).add
            (differentiableAt_const a))
      exact hpow.differentiableWithinAt.mul
        ((((hz.differentiableWithinAt.mul (differentiableWithinAt_const _)).mul
          (differentiableWithinAt_const _)).mul hiz.differentiableWithinAt).mul (hA2_d u hu))
    exact h1_d.add h2_d
  -- Core radius-shrinking engine: given (r₁, r₂) with no pole on sphere r₁ × closedBall r₂ and E holo in u on closedBall r₁
  have hshrink {r₁ r₂ : ℝ} (hr₁_gt : r₀ < r₁) (hr₂_gt : r₀ < r₂)
      (hr₁_le : r₁ ≤ 1 / 100) (hr₂_le : r₂ ≤ 1 / 100)
      (hr_prod : 1 / 1690000 ≤ r₁ * r₂)
      (hsep : ∀ u ∈ Metric.sphere (0 : ℂ) r₁, ∀ v ∈ Metric.closedBall (0 : ℂ) r₂, a + b + u + v ≠ 0)
      (hE_diff_u : ∀ v ∈ Metric.sphere (0 : ℂ) r₀, DifferentiableOn ℂ (fun u ↦ E u v) (Metric.closedBall 0 r₁)) :
      ‖cauchyMixed r₀ H‖ ≤ ε * Q := by
    have hr₁ : 0 < r₁ := lt_trans hr₀ hr₁_gt
    have hr₂ : 0 < r₂ := lt_trans hr₀ hr₂_gt
    -- Norm bound on cauchyMixed2 r₁ r₂ E
    have hE_bd : ‖cauchyMixed2 r₁ r₂ E‖ ≤ ε * Q := by
      have hpt : ∀ u ∈ Metric.sphere (0 : ℂ) r₁, ∀ v ∈ Metric.sphere (0 : ℂ) r₂, ‖E u v‖ ≤ ε' * Q := by
        intro u hu v hv
        have hu' : ‖u‖ ≤ 1 / 100 := (by simpa [Metric.mem_sphere, dist_eq_norm] using hu : ‖u‖ = r₁).le.trans hr₁_le
        have hv' : ‖v‖ ≤ 1 / 100 := (by simpa [Metric.mem_sphere, dist_eq_norm] using hv : ‖v‖ = r₂).le.trans hr₂_le
        exact (hm_spec hu' hv').2
      calc ‖cauchyMixed2 r₁ r₂ E‖
          ≤ (ε' * Q) / (r₁ * r₂) := norm_cauchyMixed2_le hr₁ hr₂ (by positivity) hpt
        _ ≤ (ε' * Q) / (1 / 1690000) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_prod
        _ = ε * Q := by dsimp [ε']; ring
    -- Show cauchyMixed2 r₁ r₂ E = cauchyMixed r₀ H via 3 Fubini swaps + 2 radius shrinks
    have hH_cont_12 : ContinuousOn (fun p : ℂ × ℂ ↦ H p.1 p.2)
        (Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₂) := by
      have hsub : Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₂ ⊆ B100 :=
        Set.prod_mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁_le))
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₂_le))
      have h23 := hF23_cont hsub fun p hp ↦ hsep p.1 hp.1 p.2 (Metric.sphere_subset_closedBall hp.2)
      exact (hF1_cont_B.mono hsub).sub (h23.1.add h23.2)
    have hH_cont_10 : ContinuousOn (fun p : ℂ × ℂ ↦ H p.1 p.2)
        (Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₀) := by
      have hsub : Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₀ ⊆ B100 :=
        Set.prod_mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁_le))
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hr₂_gt.le.trans hr₂_le)))
      have h23 := hF23_cont hsub fun p hp ↦ hsep p.1 hp.1 p.2
        ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₂_gt.le)) hp.2)
      exact (hF1_cont_B.mono hsub).sub (h23.1.add h23.2)
    have hsep_00 : ∀ u ∈ Metric.sphere (0 : ℂ) r₀, ∀ v ∈ Metric.sphere (0 : ℂ) r₀, a + b + u + v ≠ 0 := by
      intro u hu v hv h0
      have hu' : ‖u‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
      have hv' : ‖v‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
      have hu_re := (Complex.abs_re_le_norm u).trans hu'.le
      have hv_re := (Complex.abs_re_le_norm v).trans hv'.le
      have := congrArg Complex.re h0; simp [ha_re, hb_re] at this
      dsimp [r₀] at hu_re hv_re; linarith [(abs_le.mp hu_re).1, (abs_le.mp hv_re).1]
    have hH_cont_00 : ContinuousOn (fun p : ℂ × ℂ ↦ H p.1 p.2)
        (Metric.sphere (0 : ℂ) r₀ ×ˢ Metric.sphere (0 : ℂ) r₀) := by
      have hsub : Metric.sphere (0 : ℂ) r₀ ×ˢ Metric.sphere (0 : ℂ) r₀ ⊆ B100 :=
        Set.prod_mono
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hr₁_gt.le.trans hr₁_le)))
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hr₂_gt.le.trans hr₂_le)))
      have h23 := hF23_cont hsub fun p hp ↦ hsep_00 p.1 hp.1 p.2 hp.2
      exact (hF1_cont_B.mono hsub).sub (h23.1.add h23.2)
    have heq1 : cauchyMixed2 r₁ r₂ E = cauchyMixed2 r₁ r₂ H :=
      cauchyMixed2_congr hr₁ hr₂ fun u hu v hv ↦
        hE_eq_H ((by simpa [Metric.mem_sphere, dist_eq_norm] using hu : ‖u‖ = r₁).le.trans hr₁_le)
          ((by simpa [Metric.mem_sphere, dist_eq_norm] using hv : ‖v‖ = r₂).le.trans hr₂_le)
          (hsep u hu v (Metric.sphere_subset_closedBall hv))
    have heq2 : cauchyMixed2 r₁ r₂ H = cauchyDeriv r₁ (fun u ↦ cauchyDeriv r₂ fun v ↦ H u v) :=
      cauchyMixed2_swap hr₁ hr₂ hH_cont_12
    have heq3 : cauchyDeriv r₁ (fun u ↦ cauchyDeriv r₂ fun v ↦ H u v) =
        cauchyDeriv r₁ (fun u ↦ cauchyDeriv r₀ fun v ↦ H u v) := by
      refine cauchyDeriv_congr hr₁ fun u hu ↦ ?_
      have hu' : ‖u‖ ≤ 1 / 100 := (by simpa [Metric.mem_sphere, dist_eq_norm] using hu : ‖u‖ = r₁).le.trans hr₁_le
      have hH_dv : DifferentiableOn ℂ (fun v ↦ H u v) (Metric.closedBall 0 r₂) :=
        ((hF1_diff_v u hu').mono (Metric.closedBall_subset_closedBall hr₂_le)).sub
          (hraw_diff_v hu' (Metric.closedBall_subset_closedBall hr₂_le) (fun v hv ↦ hsep u hu v hv))
      rw [cauchyDeriv_eq_deriv_zero hr₂ hH_dv,
        cauchyDeriv_eq_deriv_zero hr₀ (hH_dv.mono (Metric.closedBall_subset_closedBall hr₂_gt.le))]
    have heq4 : cauchyDeriv r₁ (fun u ↦ cauchyDeriv r₀ fun v ↦ H u v) =
        cauchyDeriv r₀ (fun v ↦ cauchyDeriv r₁ fun u ↦ H u v) :=
      (cauchyMixed2_swap hr₁ hr₀ hH_cont_10).symm
    have heq5 : cauchyDeriv r₀ (fun v ↦ cauchyDeriv r₁ fun u ↦ H u v) =
        cauchyDeriv r₀ (fun v ↦ cauchyDeriv r₀ fun u ↦ H u v) := by
      refine cauchyDeriv_congr hr₀ fun v hv ↦ ?_
      have hv' : ‖v‖ ≤ 1 / 100 := (by simpa [Metric.mem_sphere, dist_eq_norm] using hv : ‖v‖ = r₀).le.trans
        (hr₂_gt.le.trans hr₂_le)
      have hc1 : cauchyDeriv r₁ (fun u ↦ H u v) = cauchyDeriv r₁ (fun u ↦ E u v) :=
        cauchyDeriv_congr hr₁ fun u hu ↦
          (hE_eq_H ((by simpa [Metric.mem_sphere, dist_eq_norm] using hu : ‖u‖ = r₁).le.trans hr₁_le) hv'
            (hsep u hu v ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₂_gt.le)) hv))).symm
      have hc2 : cauchyDeriv r₁ (fun u ↦ E u v) = cauchyDeriv r₀ (fun u ↦ E u v) := by
        have hd := hE_diff_u v hv
        rw [cauchyDeriv_eq_deriv_zero hr₁ hd,
          cauchyDeriv_eq_deriv_zero hr₀ (hd.mono (Metric.closedBall_subset_closedBall hr₁_gt.le))]
      have hc3 : cauchyDeriv r₀ (fun u ↦ E u v) = cauchyDeriv r₀ (fun u ↦ H u v) :=
        cauchyDeriv_congr hr₀ fun u hu ↦
          hE_eq_H ((by simpa [Metric.mem_sphere, dist_eq_norm] using hu : ‖u‖ = r₀).le.trans (hr₁_gt.le.trans hr₁_le))
            hv' (hsep_00 u hu v hv)
      rw [hc1, hc2, hc3]
    have heq6 : cauchyDeriv r₀ (fun v ↦ cauchyDeriv r₀ fun u ↦ H u v) = cauchyMixed r₀ H :=
      cauchyMixed2_swap hr₀ hr₀ hH_cont_00
    rw [heq1, heq2, heq3, heq4, heq5, heq6] at hE_bd
    exact hE_bd
  -- Apply hshrink in Case 1 (|τ| ≤ 1/600) and Case 2 (|τ| > 1/600)
  have hcm_H_bd : ‖cauchyMixed r₀ H‖ ≤ ε * Q := by
    by_cases hτ_sm : |τ| ≤ 1 / 600
    · -- Case 1: r₁ = 1/120, r₂ = 1/300
      have hab_norm : ‖a + b‖ ≤ 49 / 15000 := by
        have hab_eq : a + b = ((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I := by dsimp [a, b]; push_cast; ring
        rw [hab_eq]
        calc ‖((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I‖
            ≤ ‖((2 * δ : ℝ) : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
          _ = |2 * δ| + |τ| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ = 2 * δ + |τ| := by rw [abs_of_pos (by positivity)]
          _ ≤ 2 * (1 / 1250) + 1 / 600 := by linarith
          _ = 49 / 15000 := by norm_num
      refine hshrink (r₁ := 1 / 120) (r₂ := 1 / 300)
        (by dsimp [r₀]; linarith) (by dsimp [r₀]; linarith) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
      · intro u hu v hv h0
        have hu' : ‖u‖ = 1 / 120 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
        have hv' : ‖v‖ ≤ 1 / 300 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        have hu_eq : u = -(a + b) - v := by linear_combination h0
        have htri : ‖u‖ ≤ ‖a + b‖ + ‖v‖ := by
          rw [hu_eq]
          calc ‖-(a + b) - v‖ ≤ ‖-(a + b)‖ + ‖v‖ := norm_sub_le _ _
            _ = ‖a + b‖ + ‖v‖ := by rw [norm_neg]
        linarith
      · intro v hv
        have hv' : ‖v‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
        have hv100 : ‖v‖ ≤ 1 / 100 := by dsimp [r₀] at hv'; linarith
        set u₀ : ℂ := -(a + b + v)
        have hu₀_norm : ‖u₀‖ < 1 / 100 := by
          dsimp [u₀]; rw [norm_neg]
          calc ‖a + b + v‖ ≤ ‖a + b‖ + ‖v‖ := norm_add_le _ _
            _ ≤ 49 / 15000 + r₀ := add_le_add hab_norm hv'.le
            _ < 1 / 100 := by dsimp [r₀]; linarith
        have hu₀_mem : u₀ ∈ Metric.ball (0 : ℂ) (1 / 100) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hu₀_norm
        have hE_diff_punct : DifferentiableOn ℂ (fun u ↦ E u v) (Metric.ball (0 : ℂ) (1 / 100) \ {u₀}) := by
          have hsub : Metric.ball (0 : ℂ) (1 / 100) \ {u₀} ⊆ Metric.closedBall (0 : ℂ) (1 / 100) :=
            Set.sdiff_subset.trans Metric.ball_subset_closedBall
          have hne : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 100) \ {u₀}, a + b + u + v ≠ 0 := by
            intro u hu h0; apply hu.2; simp only [Set.mem_singleton_iff]; dsimp [u₀]; linear_combination h0
          have hH_d : DifferentiableOn ℂ (fun u ↦ H u v) (Metric.ball (0 : ℂ) (1 / 100) \ {u₀}) :=
            ((hF1_diff_u v hv100).mono hsub).sub (hraw_diff_u hv100 hsub hne)
          exact hH_d.congr fun u hu ↦
            hE_eq_H (by simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hu) hv100 (hne u hu)
        have hm_cont_u₀ : ContinuousAt (fun u ↦ m u v) u₀ := by
          have hm_t := (hm_spec hu₀_norm.le hv100).1
          have hzero : a + b + u₀ + v = 0 := by dsimp [u₀]; ring
          simp only [hzero, ↓reduceIte] at hm_t
          rw [Metric.continuousAt_iff]
          intro η hη
          obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hm_t η hη
          obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball u₀ hu₀_mem
          refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, fun z hz ↦ ?_⟩
          by_cases hzu : z = u₀
          · subst hzu; simpa using hη
          · have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / 100) := hρ₂ (lt_of_lt_of_le hz (min_le_right _ _))
            have hz100 : ‖z‖ ≤ 1 / 100 := (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball : ‖z‖ < 1 / 100).le
            have hne_z : a + b + z + v ≠ 0 := by intro h0; apply hzu; dsimp [u₀]; linear_combination h0
            have hmz : m z v = rawFn Q a b z v := by
              have h1 := (hm_spec hz100 hv100).1
              simp only [hne_z, ↓reduceIte] at h1; exact h1
            rw [hmz]
            exact hρ₁ hzu (lt_of_lt_of_le hz (min_le_left _ _))
        have hF1_cont_u₀ : ContinuousAt (fun u ↦ F1 u v) u₀ :=
          ((hF1_diff_u v hv100).differentiableAt (Metric.closedBall_mem_nhds_of_mem hu₀_mem)).continuousAt
        have hE_diff_ball : DifferentiableOn ℂ (fun u ↦ E u v) (Metric.ball (0 : ℂ) (1 / 100)) :=
          (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
            (Metric.isOpen_ball.mem_nhds hu₀_mem)).mp ⟨hE_diff_punct, hF1_cont_u₀.sub hm_cont_u₀⟩
        exact hE_diff_ball.mono (Metric.closedBall_subset_ball (by norm_num))
    · -- Case 2: |τ| > 1/600, r₁ = r₂ = 1/1300
      push Not at hτ_sm
      have him_sep {u v : ℂ} (hu : ‖u‖ ≤ 1 / 1300) (hv : ‖v‖ ≤ 1 / 1300) : a + b + u + v ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp [a, b] at him
        have hu_im := (Complex.abs_im_le_norm u).trans hu
        have hv_im := (Complex.abs_im_le_norm v).trans hv
        have htri : |τ| ≤ |u.im| + |v.im| := by
          have hτeq : τ = -(u.im + v.im) := by linarith
          rw [hτeq, abs_neg]
          exact abs_add_le _ _
        linarith
      refine hshrink (r₁ := 1 / 1300) (r₂ := 1 / 1300)
        (by dsimp [r₀]; linarith) (by dsimp [r₀]; linarith) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
      · intro u hu v hv
        exact him_sep (by simpa [Metric.mem_sphere, dist_eq_norm] using hu : ‖u‖ = 1 / 1300).le
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
      · intro v hv
        have hv' : ‖v‖ ≤ 1 / 1300 := by
          have : ‖v‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
          dsimp [r₀] at this; linarith
        have hsub : Metric.closedBall (0 : ℂ) (1 / 1300) ⊆ Metric.closedBall (0 : ℂ) (1 / 100) :=
          Metric.closedBall_subset_closedBall (by norm_num)
        have hH_d : DifferentiableOn ℂ (fun u ↦ H u v) (Metric.closedBall 0 (1 / 1300)) :=
          ((hF1_diff_u v (hv'.trans (by norm_num))).mono hsub).sub
            (hraw_diff_u (hv'.trans (by norm_num)) hsub fun u hu ↦
              him_sep (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hv')
        exact hH_d.congr fun u hu ↦
          hE_eq_H ((by simpa [Metric.mem_closedBall, dist_eq_norm] using hu : ‖u‖ ≤ 1 / 1300).trans (by norm_num))
            (hv'.trans (by norm_num)) (him_sep (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hv')
  -- Evaluate cauchyMixed r₀ H = ∫ negLogDerivZeta * negLogDerivZeta - Q * M1 - M2 * power
  set S₀ : Set (ℂ × ℂ) := Metric.sphere (0 : ℂ) r₀ ×ˢ Metric.sphere (0 : ℂ) r₀
  have hS₀_sub : S₀ ⊆ B100 :=
    Set.prod_mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by dsimp [r₀]; linarith)))
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by dsimp [r₀]; linarith)))
  have hS₀_ne : ∀ p ∈ S₀, a + b + p.1 + p.2 ≠ 0 := by
    intro p hp h0
    have h1 : ‖p.1‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hp.1
    have h2 : ‖p.2‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hp.2
    have h1_re := (Complex.abs_re_le_norm p.1).trans h1.le
    have h2_re := (Complex.abs_re_le_norm p.2).trans h2.le
    have := congrArg Complex.re h0; simp [ha_re, hb_re] at this
    dsimp [r₀] at h1_re h2_re; linarith [(abs_le.mp h1_re).1, (abs_le.mp h2_re).1]
  have hF1_c0 : ContinuousOn (fun p : ℂ × ℂ ↦ F1 p.1 p.2) S₀ := hF1_cont_B.mono hS₀_sub
  have ⟨hF2_c0, hF3_c0⟩ := hF23_cont hS₀_sub hS₀_ne
  have hH_split : cauchyMixed r₀ H = cauchyMixed r₀ F1 - cauchyMixed r₀ F2 - cauchyMixed r₀ F3 := by
    have h1 : H = fun u v ↦ (F1 u v - F2 u v) - F3 u v := by
      ext u v; dsimp [H, rawFn, F2, F3]; ring
    rw [h1, cauchyMixed_sub hr₀ (hF1_c0.sub hF2_c0) hF3_c0, cauchyMixed_sub hr₀ hF1_c0 hF2_c0]
  have h1 := cauchyMixed_lhs_eq hRH hδ0 (by linarith) hQ_pos.le (τ := τ) (Q := Q)
  have hF1_eq : cauchyMixed r₀ F1 =
      ∫ x : ℝ in (0 : ℝ)..Q,
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + ((x + τ : ℝ) : ℂ) * I) *
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (x : ℂ) * I) := by
    rw [show cauchyMixed r₀ F1 = _ from h1]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    refine congrArg₂ (· * ·) (by congr 1; push_cast; ring) (by congr 1; push_cast; ring)
  have hF2_eq : cauchyMixed r₀ F2 = (Q : ℂ) * M1 δ τ := by
    have hcm_mul : cauchyMixed r₀ F2 = (Q : ℂ) * cauchyMixed r₀ (fun u v ↦ Yfn (a + u) (b + v) a b) := by
      unfold cauchyMixed; dsimp [F2]; simp_rw [cauchyDeriv_const_mul]
    rw [hcm_mul, cauchyMixed_Yfn_first_eq_M1 hδ0]
  have hF3_eq := cauchyMixed_Yfn_second_power_eq hRH hδ0 (by linarith) hQ_ge1 (τ := τ)
  rw [hH_split, hF1_eq, hF2_eq, show cauchyMixed r₀ F3 = _ from hF3_eq] at hcm_H_bd
  exact hcm_H_bd

end GouQualitativeRatiosSquareIntervals
