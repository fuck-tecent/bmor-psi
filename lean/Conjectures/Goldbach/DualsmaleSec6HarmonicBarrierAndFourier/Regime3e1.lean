import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3d
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier7

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

/-- Any continuous path from `{‖z‖ ≤ ρ}` to `{‖z‖ ≥ 8 ρ}` crosses a closed smooth chain `Q`
    of winding number `1` around `0` supported inside `{ρ < ‖z‖ < 8 ρ}`. -/
lemma r3_chain_crosses {p₀ : ℂ} {Q : List SmoothSeg} {ρ : ℝ}
    (hρ : 0 < ρ) (hclosed : IsSmoothChain p₀ p₀ Q) (hwind : chainWind Q 0 = 1)
    (hsupp : ∀ z ∈ chainTrace Q, ρ < ‖z‖ ∧ ‖z‖ < 8 * ρ)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn γ (Set.Icc a b))
    (ha : ‖γ a‖ ≤ ρ) (hb : 8 * ρ ≤ ‖γ b‖) :
    ∃ t ∈ Set.Icc a b, γ t ∈ chainTrace Q := by
  by_contra hno
  push_neg at hno
  have hdisj_γ : γ '' Set.Icc a b ⊆ (chainTrace Q)ᶜ := by
    rintro z ⟨t, ht, rfl⟩; exact hno t ht
  have hdisj_ball : Metric.closedBall (0 : ℂ) ρ ⊆ (chainTrace Q)ᶜ := fun z hz hmem => by
    have h1 : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith [(hsupp z hmem).1]
  have hwin_a : chainWind Q (γ a) = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := Metric.mem_closedBall_self hρ.le
    have ha' : γ a ∈ Metric.closedBall (0 : ℂ) ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
    have heq := chainWind_eq_const_of_isPreconnected hclosed (convex_closedBall (0 : ℂ) ρ).isPreconnected
      hdisj_ball ha' h0
    rw [heq, hwind]
  have hwin_b : chainWind Q (γ b) = 0 :=
    chainWind_eq_zero_of_norm_ge hclosed (R_hi := 8 * ρ) (by positivity)
      (fun z hz => by rw [Metric.mem_ball, dist_zero_right]; exact (hsupp z hz).2) hb
  have heq := chainWind_eq_const_of_isPreconnected hclosed (isPreconnected_Icc.image γ hcont) hdisj_γ
    ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  rw [hwin_a, hwin_b] at heq
  exact one_ne_zero heq

/-- If `q ∈ closure ℬ ∩ B(0, R₀)` is a simple zero of `F_s`, it contradicts `hB_no_zero`. -/
lemma r3_no_zero_in_closure_basin {F_s : ℂ → ℂ} {ρ_in R₀ δ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 → deriv F_s q ≠ 0)
    (hB_no_zero : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ,
      ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧
        q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))
    {q : ℂ} (hq_cl : q ∈ closure (posPhaseBasin F_s ρ_in R₀ δ)) (hq_ball : q ∈ Metric.ball (0 : ℂ) R₀) :
    F_s q ≠ 0 := by
  intro hFq
  have hdq : deriv F_s q ≠ 0 := hzeros_simple q hq_ball hFq
  have hF_an : AnalyticAt ℂ F_s q := (hF_diff.analyticOnNhd Metric.isOpen_ball) q hq_ball
  set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s q) q hdq
  have hloc_an : AnalyticAt ℂ loc 0 := by
    have := hF_an.analyticAt_localInverse hdq; rwa [hFq] at this
  have hloc0 : loc 0 = q := by
    have := HasStrictFDerivAt.localInverse_apply_image (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hdq)
    simpa [loc, hFq] using this
  have hloc_right : ∀ᶠ w in 𝓝 (0 : ℂ), F_s (loc w) = w := by
    have := HasStrictFDerivAt.eventually_right_inverse (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hdq)
    simpa [loc, hFq] using this
  have hloc_left : ∀ᶠ s in 𝓝 q, loc (F_s s) = s := by
    simpa [loc] using HasStrictFDerivAt.eventually_left_inverse (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hdq)
  have hloc_in : ∀ᶠ w in 𝓝 (0 : ℂ), loc w ∈ Metric.ball (0 : ℂ) R₀ := by
    refine hloc_an.continuousAt.eventually ?_
    rw [hloc0]; exact Metric.isOpen_ball.mem_nhds hq_ball
  have hloc_dne : ∀ᶠ w in 𝓝 (0 : ℂ), deriv F_s (loc w) ≠ 0 := by
    have hd_cont : ContinuousAt (deriv F_s) q :=
      ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv q hq_ball).continuousAt
    exact hloc_an.continuousAt.eventually (p := fun z => deriv F_s z ≠ 0) (by rw [hloc0]; exact hd_cont.eventually_ne hdq)
  have hloc_cont : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt loc w := hloc_an.eventually_analyticAt.mono (fun _ h => h.continuousAt)
  have hall_w : ∀ᶠ w in 𝓝 (0 : ℂ), F_s (loc w) = w ∧ loc w ∈ Metric.ball (0 : ℂ) R₀ ∧
      deriv F_s (loc w) ≠ 0 ∧ ContinuousAt loc w :=
    hloc_right.and (hloc_in.and (hloc_dne.and hloc_cont))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff.mp hall_w
  have hs_ev : ∀ᶠ s in 𝓝 q, loc (F_s s) = s ∧ ‖F_s s‖ < ε := by
    have hFc : ContinuousAt F_s q := hF_an.continuousAt
    have hnorm_ev : ∀ᶠ s in 𝓝 q, ‖F_s s‖ < ε :=
      hFc.eventually (p := fun w => ‖w‖ < ε) (by
        rw [hFq]
        have h := Metric.ball_mem_nhds (0 : ℂ) hε
        filter_upwards [h] with w hw
        simpa [Metric.mem_ball, dist_zero_right] using hw)
    exact hloc_left.and hnorm_ev
  obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hs_ev
  obtain ⟨s, hsB, hs_ball⟩ := Metric.mem_closure_iff.mp hq_cl η hη
  have hs_props := hη_sub (by simpa [dist_comm] using hs_ball)
  let γ : ℝ → ℂ := fun t => loc (Complex.exp (-(t : ℂ)) * F_s s)
  have hγ_w : ∀ t : ℝ, 0 ≤ t → Complex.exp (-(t : ℂ)) * F_s s ∈ Metric.ball (0 : ℂ) ε := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) he1) hs_props.2
  have hγ_all : ∀ T > 0, IsAscLift F_s R₀ s T γ := by
    intro T hT
    refine ⟨hT, by dsimp [γ]; simp [hs_props.1], ?_, fun t ht => ?_⟩
    · intro t ht
      have hw_d : dist (Complex.exp (-(t : ℂ)) * F_s s) 0 < ε := Metric.mem_ball.mp (hγ_w t ht.1)
      have h1 : ContinuousAt loc (Complex.exp (-(t : ℂ)) * F_s s) := (hε_sub hw_d).2.2.2
      have h2 : ContinuousAt (fun u : ℝ => Complex.exp (-(u : ℂ)) * F_s s) t := by fun_prop
      exact (ContinuousAt.comp (g := loc) (f := fun u : ℝ => Complex.exp (-(u : ℂ)) * F_s s) h1 h2).continuousWithinAt
    · have hw_d : dist (Complex.exp (-(t : ℂ)) * F_s s) 0 < ε := Metric.mem_ball.mp (hγ_w t ht.1)
      have hw := hε_sub hw_d
      exact ⟨hw.2.1, hw.1, hw.2.2.1⟩
  have hγ_tend : Tendsto γ atTop (𝓝 q) := by
    have hzero : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ)) * F_s s) atTop (𝓝 (0 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro δ' hδ'
      by_cases hFs0 : F_s s = 0
      · refine ⟨0, fun t _ => by simp [hFs0, hδ']⟩
      · have hpos : 0 < ‖F_s s‖ := norm_pos_iff.mpr hFs0
        refine ⟨max 0 (Real.log (‖F_s s‖ / δ') + 1), fun t ht => ?_⟩
        rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        have ht1 : Real.log (‖F_s s‖ / δ') < t := by linarith [le_max_right (0 : ℝ) (Real.log (‖F_s s‖ / δ') + 1)]
        have hlt : ‖F_s s‖ / δ' < Real.exp t := by
          have := Real.exp_lt_exp.mpr ht1; rwa [Real.exp_log (div_pos hpos hδ')] at this
        rw [Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀ (Real.exp_pos t)]
        rw [div_lt_iff₀ hδ'] at hlt; linarith
    have h1 := hloc_an.continuousAt.tendsto.comp hzero
    rwa [hloc0] at h1
  exact hB_no_zero s hsB ⟨γ, q, hγ_all, hq_ball, hFq, hγ_tend⟩

/-- Connectedness uniqueness of continuous logarithms: if `exp(-f) = exp(-g)` on a
    preconnected set `K` and `f x₀ = g x₀`, then `f = g` everywhere on `K`. -/
lemma r3_eq_of_exp_eq_on_connected {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsPreconnected K) {f g : X → ℂ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hexp : ∀ x ∈ K, Complex.exp (-f x) = Complex.exp (-g x))
    {x₀ : X} (hx₀ : x₀ ∈ K) (h0 : f x₀ = g x₀) :
    ∀ x ∈ K, f x = g x := by
  intro x hx
  by_contra hne
  let h : X → ℂ := fun y => f y - g y
  have hh_cont : ContinuousOn h K := hf.sub hg
  have hh_disc : ∀ y ∈ K, h y = 0 ∨ 1 ≤ ‖h y‖ := by
    intro y hy
    have h1 : Complex.exp (h y) = 1 := by
      have hsub : h y = (-g y) - (-f y) := by dsimp [h]; ring
      rw [hsub, Complex.exp_sub, hexp y hy, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    by_cases hm0 : m = 0
    · left; rw [hm, hm0]; simp
    · right
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hnorm : ‖h y‖ = |(m : ℝ)| * (2 * Real.pi) := by
        rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      nlinarith [hnorm, hm1, Real.pi_gt_three]
  have himg : IsPreconnected (h '' K) := hK.image h hh_cont
  have hcov : h '' K ⊆ Metric.ball (0 : ℂ) (1 / 2) ∪ (Metric.closedBall (0 : ℂ) (1 / 2))ᶜ := by
    rintro z ⟨y, hy, rfl⟩
    rcases hh_disc y hy with hz0 | hz1
    · left; rw [hz0]; exact Metric.mem_ball_self (by norm_num)
    · right; intro hle; rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith
  have hdisj_pt : ∃ z ∈ h '' K, z ∈ Metric.ball (0 : ℂ) (1 / 2) ∧ z ∈ (Metric.closedBall (0 : ℂ) (1 / 2))ᶜ :=
    himg (Metric.ball 0 (1 / 2)) (Metric.closedBall 0 (1 / 2))ᶜ
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hcov
      ⟨h x₀, ⟨x₀, hx₀, rfl⟩, by dsimp [h]; rw [sub_eq_zero.mpr h0]; exact Metric.mem_ball_self (by norm_num)⟩
      ⟨h x, ⟨x, hx, rfl⟩, by
        have hx1 : 1 ≤ ‖h x‖ := (hh_disc x hx).resolve_left (sub_ne_zero.mpr hne)
        intro hle; rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith⟩
  rcases hdisj_pt with ⟨z, _, hz1, hz2⟩
  exact hz2 (Metric.ball_subset_closedBall hz1)

/-- Any point along an ascending lift reaching `Sig` lies in `posPhaseBasin`, so `w_B` advances linearly. -/
lemma r3_ascLift_stays_in_basin {F_s : ℂ → ℂ} {ρ_in R₀ δ : ℝ}
    {s₀ : ℂ} (hs₀_Fne : F_s s₀ ≠ 0) (hs₀_lt1 : ‖F_s s₀‖ < 1)
    {T t₁ : ℝ} {γ : ℝ → ℂ} (hγ : IsAscLift F_s R₀ s₀ T γ)
    (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ < T) (hγ_t1 : γ t₁ ∈ rightSector ρ_in R₀ δ) :
    ∀ t ∈ Set.Icc 0 t₁, γ t ∈ posPhaseBasin F_s ρ_in R₀ δ := by
  intro t ht
  have htT : t ∈ Set.Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁T⟩
  have hsp := hγ.2.2.2 t htT
  have hFt_ne : F_s (γ t) ≠ 0 := by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hs₀_Fne
  have hFt_lt1 : ‖F_s (γ t)‖ < 1 := by
    rw [hsp.2.1, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))) hs₀_lt1
  refine ⟨hsp.1, hFt_ne, hFt_lt1, ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact Or.inl hγ_t1
  · right
    refine ⟨t₁ - t, T - t, fun u => γ (t + u), sub_pos.mpr hlt, sub_lt_sub_right ht₁T t, ?_, by simpa using hγ_t1⟩
    refine ⟨sub_pos.mpr (lt_of_lt_of_le hlt ht₁T.le), by simp, ?_, fun u hu => ?_⟩
    · have hadd : ContinuousOn (fun u : ℝ => t + u) (Set.Ico 0 (T - t)) := by fun_prop
      exact hγ.2.2.1.comp hadd (fun u hu => ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩)
    · have htu : t + u ∈ Set.Ico 0 T := ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩
      have hspu := hγ.2.2.2 (t + u) htu
      refine ⟨hspu.1, ?_, hspu.2.2⟩
      rw [hspu.2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Sharp `(k / N) * (1 + log(N / k))² ≤ 10⁻³³` bound (without fractional powers) and the
    resulting `η_V ≤ 10⁻³ * (k / N)` budget for Lemma 6.5. -/
lemma r3_eta_budget {N k : ℕ} (hk_big : 10 ^ 15 < k)
    (hkN_le : (k : ℝ) / (N : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 40) (hN_pos : (0 : ℝ) < (N : ℝ)) :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (N : ℝ) / 200
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (k : ℝ) * (1 + Real.log ((N : ℝ) / (k : ℝ)))
    let C_small : ℝ := 48 * 1024 * ρ_in
    let C_large : ℝ := 2400 * Real.pi
    (40 * C_small ^ 2) / (Real.pi ^ 2 * 1000 * (N : ℝ) ^ 2) +
      (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) ≤
      (1 / 1000 : ℝ) * ((k : ℝ) / (N : ℝ)) := by
  intro R₀ ρ_in C_small C_large
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge : (10 : ℝ) ^ 15 ≤ (k : ℝ) := by exact_mod_cast hk_big.le
  set x : ℝ := (k : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hN_pos
  have hu_ge1 : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    rw [one_le_div hk_pos]
    have h1 : (k : ℝ) ≤ (2 * (10 : ℝ)⁻¹ ^ 40) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hkN_le
    have hc : 2 * (10 : ℝ)⁻¹ ^ 40 ≤ (1 : ℝ) := by norm_num
    nlinarith only [h1, hc, hN_pos]
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (k : ℝ)) := Real.log_nonneg hu_ge1
  -- `(1 + log u)^20 ≤ 20^20 * u` via `exp (log u / 20) ≥ 1 + log u / 20`:
  have hpow20 : (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 20 ≤ (20 : ℝ) ^ 20 * ((N : ℝ) / (k : ℝ)) := by
    set t : ℝ := Real.log ((N : ℝ) / (k : ℝ)) / 20
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have h1t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hpow := pow_le_pow_left₀ (by linarith only [ht_nn]) h1t 20
    have hexp20 : Real.exp t ^ 20 = (N : ℝ) / (k : ℝ) := by
      rw [← Real.exp_nat_mul]
      have harg : ((20 : ℕ) : ℝ) * t = Real.log ((N : ℝ) / (k : ℝ)) := by dsimp [t]; push_cast; ring
      rw [harg, Real.exp_log (by positivity)]
    rw [hexp20] at hpow
    have h20 : 1 + Real.log ((N : ℝ) / (k : ℝ)) ≤ 20 * (1 + t) := by dsimp [t]; linarith only [hlog_nn]
    calc (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 20
        ≤ (20 * (1 + t)) ^ 20 := pow_le_pow_left₀ (by linarith only [hlog_nn]) h20 20
      _ = (20 : ℝ) ^ 20 * (1 + t) ^ 20 := by rw [mul_pow]
      _ ≤ (20 : ℝ) ^ 20 * ((N : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hlog2_le : x * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2 ≤ (10 : ℝ)⁻¹ ^ 33 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
    have hlhs : (x * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2) ^ 10 =
        x ^ 10 * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 20 := by rw [mul_pow, ← pow_mul]
    rw [hlhs]
    have h1 : x ^ 10 * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 20 ≤
        x ^ 10 * ((20 : ℝ) ^ 20 * ((N : ℝ) / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow20 (by positivity)
    have h2 : x ^ 10 * ((20 : ℝ) ^ 20 * ((N : ℝ) / (k : ℝ))) = (20 : ℝ) ^ 20 * x ^ 9 := by
      dsimp [x]; field_simp [hk_pos.ne', hN_pos.ne']
    rw [h2] at h1
    have h3 : x ^ 9 ≤ (2 * (10 : ℝ)⁻¹ ^ 40) ^ 9 := pow_le_pow_left₀ hx_pos.le hkN_le 9
    have hc : (20 : ℝ) ^ 20 * (2 * (10 : ℝ)⁻¹ ^ 40) ^ 9 ≤ ((10 : ℝ)⁻¹ ^ 33) ^ 10 := by norm_num
    exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans hc)
  -- Term 1: `(40 * C_small^2) / (π^2 * 1000 * N^2) ≤ (1 / 2000) * x`:
  have ht1 : (40 * C_small ^ 2) / (Real.pi ^ 2 * 1000 * (N : ℝ) ^ 2) ≤ (1 / 2000 : ℝ) * x := by
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hrew : (40 * C_small ^ 2) / (Real.pi ^ 2 * 1000 * (N : ℝ) ^ 2) =
        (40 * (48 * 1024 * (10 : ℝ) ^ 10) ^ 2 / (Real.pi ^ 2 * 1000)) *
          x * (x * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2) := by
      dsimp [C_small, ρ_in, x]; field_simp [hN_pos.ne', Real.pi_pos.ne']
    rw [hrew]
    have hcoef_le : 40 * (48 * 1024 * (10 : ℝ) ^ 10) ^ 2 / (Real.pi ^ 2 * 1000) ≤ (10 : ℝ) ^ 28 := by
      rw [div_le_iff₀ (by positivity)]
      have hc : 40 * (48 * 1024 * (10 : ℝ) ^ 10) ^ 2 ≤ (10 : ℝ) ^ 28 * (9 * 1000) := by norm_num
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpi2 (by norm_num : (0 : ℝ) ≤ 1000)) (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 28)
      linarith only [hc, hm]
    calc (40 * (48 * 1024 * (10 : ℝ) ^ 10) ^ 2 / (Real.pi ^ 2 * 1000)) * x * (x * (1 + Real.log ((N : ℝ) / (k : ℝ))) ^ 2)
        ≤ ((10 : ℝ) ^ 28 * x) * ((10 : ℝ)⁻¹ ^ 33) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoef_le hx_pos.le) hlog2_le (by positivity) (by positivity)
      _ = ((10 : ℝ) ^ 28 * (10 : ℝ)⁻¹ ^ 33) * x := by ring
      _ ≤ (1 / 2000 : ℝ) * x := mul_le_mul_of_nonneg_right (by norm_num) hx_pos.le
  -- Term 2: `(2 * R₀ + 5) * C_large^2 / (4 * π^2 * N^2) ≤ (1 / 2000) * x`:
  have ht2 : (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) ≤ (1 / 2000 : ℝ) * x := by
    have hN_ge1 : (10 : ℝ) ^ 15 ≤ (N : ℝ) := by
      have h1 : (k : ℝ) ≤ (N : ℝ) := by
        have := (div_le_iff₀ hN_pos).mp hkN_le
        have hc : 2 * (10 : ℝ)⁻¹ ^ 40 ≤ (1 : ℝ) := by norm_num
        nlinarith only [this, hc, hN_pos]
      linarith only [hk_ge, h1]
    have h2R0 : 2 * R₀ + 5 ≤ (10 : ℝ)⁻¹ ^ 4 * (N : ℝ) := by
      dsimp [R₀]
      have h5 : (5 : ℝ) ≤ (9 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 4 * (10 : ℝ) ^ 15 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hN_ge1 (by positivity : (0 : ℝ) ≤ (9 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 4)
      have hc : (10 : ℝ)⁻¹ ^ 3 / 100 + (9 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 4 = (10 : ℝ)⁻¹ ^ 4 := by norm_num
      linarith only [h5, hm, hc, hN_pos]
    have hrew : (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) =
        (2 * R₀ + 5) * (1200 : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      dsimp [C_large]; field_simp [Real.pi_pos.ne', hN_pos.ne']; ring
    rw [hrew]
    calc (2 * R₀ + 5) * (1200 : ℝ) ^ 2 / (N : ℝ) ^ 2
        ≤ ((10 : ℝ)⁻¹ ^ 4 * (N : ℝ)) * (1200 : ℝ) ^ 2 / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2R0 (by norm_num)) (by positivity)
      _ = ((10 : ℝ)⁻¹ ^ 4 * (1200 : ℝ) ^ 2) / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ ((1 / 2000 : ℝ) * (10 : ℝ) ^ 15) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hN_pos.le
      _ ≤ ((1 / 2000 : ℝ) * (k : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ge (by norm_num)) hN_pos.le
      _ = (1 / 2000 : ℝ) * x := by dsimp [x]; ring
  linarith only [ht1, ht2]

set_option maxHeartbeats 6000000 in
/-- Full Section 6.2–6.3 Barrier & ACF Lower Bound for EVERY radius `R ∈ [R₁ / 2, R₁]`:
    produces continuous disjointly supported subharmonic phases `u₁, u₂` on `closedBall 0 R`
    with `u₁ ≤ max (-log ‖F_s‖) 0`, `u₂ = max (log ‖F_s‖) 0`, and
    `π R² (1 + 1.98 k / N) ≤ circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R`. -/
theorem r3_acf_lower_for_radius {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (D : Regime3Setup d c A_d u₀) :
    let F_s : ℂ → ℂ := fun s => D.F_poly.eval (D.zMap s)
    let R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)
    ∀ R : ℝ, R₁ / 2 ≤ R → R ≤ R₁ →
      ∃ u₁ u₂ : ℂ → ℝ,
        ContinuousOn u₁ (Metric.closedBall 0 R) ∧
        ContinuousOn u₂ (Metric.closedBall 0 R) ∧
        (∀ s : ℂ, 0 ≤ u₁ s) ∧
        (∀ s : ℂ, u₁ s * u₂ s = 0) ∧
        (∀ s : ℂ, u₁ s ≤ max (-Real.log ‖F_s s‖) 0) ∧
        (∀ s : ℂ, u₂ s = max (Real.log ‖F_s s‖) 0) ∧
        Real.pi * R ^ 2 * (1 + (198 / 100 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ))) ≤
          circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R := by
  intro F_s R₁ R hR_lo hR_hi
  have hN1 : 1 ≤ D.S.N := by have := D.S.hN_ge2; omega
  have hN_le_d : (D.S.N : ℝ) ≤ (d : ℝ) := by have := D.S.hNk; exact_mod_cast (show D.S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, _, hkN_le, hlog_ge1, _, _,
    hρin_pos, h1e7ρin_lt_R1h, _, _, hε_small, _⟩ :=
    r3_scale_arith D.S.hd_big D.hk_big D.S.hk_le D.S.hN_ge hN_le_d
  let h₀ : ℝ := (10 : ℝ)⁻¹ ^ 3
  let R₀ : ℝ := h₀ * (D.S.N : ℝ) / 200
  let ρ_in : ℝ := (10 : ℝ) ^ 10 * (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ)))
  let δ : ℝ := 1 / 100
  let ε₁ : ℝ := (10 : ℝ)⁻¹ ^ 7
  set ℬ : Set ℂ := posPhaseBasin F_s ρ_in R₀ δ
  set Sig : Set ℂ := rightSector ρ_in R₀ δ
  have hR1_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR0_pos : 0 < R₀ := by dsimp [R₀, h₀]; positivity
  have hR_pos : 0 < R := by linarith only [hR_lo, hR1_pos]
  have h64R1_lt_R0 : 64 * R₁ < R₀ := by
    dsimp [R₁, R₀, h₀]
    have hc : 64 * (10 : ℝ)⁻¹ ^ 9 < (10 : ℝ)⁻¹ ^ 3 / 200 := by norm_num
    have hm := mul_lt_mul_of_pos_right hc hN_pos; linarith only [hm]
  have h64R_lt_R0 : 64 * R < R₀ := by linarith only [hR_hi, h64R1_lt_R0]
  have h1e7_lt_R : (10 : ℝ) ^ 7 * ρ_in < R := lt_of_lt_of_le h1e7ρin_lt_R1h hR_lo
  have h2ρin_lt_R : 2 * ρ_in < R := by
    have hc : (2 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
    nlinarith only [hc, hρin_pos, h1e7_lt_R]
  have h16ρin_lt_R0 : 16 * ρ_in < R₀ := by linarith only [h2ρin_lt_R, h64R_lt_R0, hR_pos]
  have h2ρin_lt_R0 : 2 * ρ_in < R₀ := by linarith only [h16ρin_lt_R0, hρin_pos]
  have h2R0_lt_big : 2 * R₀ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₀, h₀]; linarith only [hN_pos]
  have hR0_le_2h0N : R₀ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by linarith only [h2R0_lt_big, hR0_pos]
  have hF_diff2 : DifferentiableOn ℂ F_s (Metric.ball 0 (2 * R₀)) := fun s hs =>
    (D.F_poly.differentiableAt.comp s
      (D.hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R0_lt_big hs)))).differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀) :=
    hF_diff2.mono (Metric.ball_subset_ball (by linarith only [hR0_pos]))
  have hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite := by
    let g_inv : ℂ → ℂ := fun r => if h : ∃ w ∈ Metric.ball (0 : ℂ) R₀, D.zMap w = r then h.choose else 0
    refine ((D.F_poly.roots.toFinset.finite_toSet).image g_inv).subset (fun s ⟨hs, h0⟩ => ⟨D.zMap s, ?_, ?_⟩)
    · dsimp [F_s] at h0; simp [Polynomial.mem_roots D.hF_ne, h0]
    · dsimp [g_inv]; split_ifs with hex
      · exact D.hzMap_inj (Metric.ball_subset_ball hR0_le_2h0N hex.choose_spec.1)
          (Metric.ball_subset_ball hR0_le_2h0N hs) hex.choose_spec.2
      · exact absurd ⟨s, hs, rfl⟩ hex
  have hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite := by
    have hP'_ne : D.F_poly.derivative ≠ 0 := by
      intro h0
      have h2ρ_mem : ((2 * ρ_in : ℝ) : ℂ) ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [hρin_pos]
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [h2ρin_lt_R0, hR0_pos]
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.ofReal_re]
          have hs1 : Real.sin (δ / 2) < 1 := lt_of_le_of_lt (Real.sin_le (by dsimp [δ]; norm_num)) (by dsimp [δ]; norm_num)
          nlinarith only [hs1, hρin_pos]
      have h1 := (D.hSig_ext _ h2ρ_mem).2
      have h2ρ_big : ((2 * ρ_in : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith only [h2ρin_lt_R0, hR0_le_2h0N]
      have hd : deriv F_s ((2 * ρ_in : ℝ) : ℂ) = 0 := by
        have hc := (D.F_poly.hasDerivAt (D.zMap ((2 * ρ_in : ℝ) : ℂ))).comp ((2 * ρ_in : ℝ) : ℂ)
          (D.hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h2ρ_big)).hasDerivAt
        have hc' : HasDerivAt F_s (D.F_poly.derivative.eval (D.zMap ((2 * ρ_in : ℝ) : ℂ)) * deriv D.zMap ((2 * ρ_in : ℝ) : ℂ)) ((2 * ρ_in : ℝ) : ℂ) :=
          by simpa [F_s, Function.comp_def] using hc
        rw [hc'.deriv, h0, Polynomial.eval_zero, zero_mul]
      rw [hd, neg_zero, zero_div, zero_sub, norm_neg, norm_one] at h1
      norm_num at h1
    let g_inv : ℂ → ℂ := fun r => if h : ∃ w ∈ Metric.ball (0 : ℂ) R₀, D.zMap w = r then h.choose else 0
    refine ((D.F_poly.derivative.roots.toFinset.finite_toSet).image g_inv).subset (fun s ⟨hs, hd0⟩ => ⟨D.zMap s, ?_, ?_⟩)
    · have hs_big : s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
        Metric.ball_subset_ball hR0_le_2h0N hs
      have hc : HasDerivAt F_s (D.F_poly.derivative.eval (D.zMap s) * deriv D.zMap s) s := by
        simpa [F_s, Function.comp_def] using
          (D.F_poly.hasDerivAt (D.zMap s)).comp s (D.hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs_big)).hasDerivAt
      rw [hc.deriv] at hd0
      have hP'0 : D.F_poly.derivative.eval (D.zMap s) = 0 := (mul_eq_zero.mp hd0).resolve_right (D.hzMap_dne s hs_big)
      simp [Polynomial.mem_roots hP'_ne, hP'0]
    · dsimp [g_inv]; split_ifs with hex
      · exact D.hzMap_inj (Metric.ball_subset_ball hR0_le_2h0N hex.choose_spec.1)
          (Metric.ball_subset_ball hR0_le_2h0N hs) hex.choose_spec.2
      · exact absurd ⟨s, hs, rfl⟩ hex
  -- Step 1: Blocking curves for EVERY `ρ ∈ [2 ρ_in, R₀ / 32)`:
  have hblocking : ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      (∀ (K : Set ℂ), IsPreconnected K →
        K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ ℬ} →
        ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ ρ → 8 * ρ ≤ ‖z_out‖ → False) ∧
      (∃ (p₀ : ℂ) (Q : List SmoothSeg),
        IsSmoothChain p₀ p₀ Q ∧ chainWind Q 0 = 1 ∧
        (∀ z ∈ chainTrace Q, ρ < ‖z‖ ∧ ‖z‖ < 8 * ρ) ∧
        (∀ z ∈ chainTrace Q, F_s z ≠ 0 → ‖F_s z‖ < 1 → z ∉ Sig →
          ∃ (t_e T' : ℝ) (γ' : ℝ → ℂ), 0 < t_e ∧ t_e < T' ∧ IsAscLift F_s R₀ z T' γ' ∧
            γ' t_e ∈ Sig ∧ 2 * ρ ≤ |(γ' t_e).im| ∧ ‖γ' t_e‖ ≤ 6 * ρ)) := by
    intro ρ hρ_lo h32ρ
    have hray_in : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc ρ (8 * ρ),
        ((t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2) := by
      intro sgn hsgn t ht
      have hρ_pos : 0 < ρ := by linarith only [hρ_lo, hρin_pos]
      have ht_pos : 0 < t := by linarith only [ht.1, hρ_pos]
      have hnorm : ‖(t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : ((t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)).re = t * Real.sin δ := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        rcases hsgn with rfl | rfl
        · simp [Real.cos_pi_div_two_sub]
        · simp only [neg_one_mul, Real.cos_neg, Real.cos_pi_div_two_sub]
      refine ⟨by rw [hnorm]; linarith only [ht.1, hρ_lo, hρin_pos],
              by rw [hnorm]; linarith only [ht.2, h32ρ, hR0_pos], ?_⟩
      rw [hnorm, hre]
      have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by dsimp [δ]; linarith [Real.pi_gt_three])
          (by dsimp [δ]; linarith [Real.pi_gt_three]) (by dsimp [δ]; norm_num)
      exact mul_lt_mul_of_pos_left hsin_lt ht_pos
    have hsin_lt_δ : Real.sin (δ / 2) < Real.sin δ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by dsimp [δ]; linarith [Real.pi_gt_three])
        (by dsimp [δ]; linarith [Real.pi_gt_three]) (by dsimp [δ]; norm_num)
    exact lemma_6_3_blocking_curve hρin_pos hρ_lo h32ρ rfl (by positivity)
      (by norm_num) one_pos hε_small D.F_poly D.hF_ne
      (D.hzMap_diff.mono (Metric.ball_subset_ball hR0_le_2h0N))
      (D.hzMap_inj.mono (Metric.ball_subset_ball hR0_le_2h0N))
      (fun s hs => D.hzMap_dne s (Metric.ball_subset_ball hR0_le_2h0N hs))
      (fun s hs hne => D.hL_upper_disc ρ (by linarith only [hρ_lo, hρin_pos])
        (by have h1 : 32 * ρ < (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 := h32ρ
            have h2 : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 := hR0_pos
            linarith only [h1, h2]) s
        (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hs)) hne)
      (D.hL_p_4rho ρ hρ_lo h32ρ).1 (D.hL_p_4rho ρ hρ_lo h32ρ).2
      (fun s hs => (D.hSig_ext s ⟨by linarith only [hs.1, hρin_pos],
        by have h1 : ‖s‖ < (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 := hs.2.1
           have h2 : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 := hR0_pos
           linarith only [h1, h2],
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsin_lt_δ.le (norm_nonneg s)) hs.2.2⟩).1)
      D.hSig_gpos
      (fun sgn hsgn t ht => (D.hSig_ext _ (hray_in sgn hsgn t ht)).1)
      (fun sgn hsgn t ht => (D.hSig_ext _ (hray_in sgn hsgn t ht)).2)
      (D.hstart_g ρ hρ_lo h32ρ)
  -- Step 2: Obtain `hB_no_zero` via a preliminary call to `lemma_6_4_univalent_log_on_basin`:
  have hB_no_zero : ∀ s ∈ ℬ, ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧
      q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q) := by
    set s0 : ℂ := ((2 * ρ_in : ℝ) : ℂ)
    have hs0_Sig : s0 ∈ Sig := by
      refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [hρin_pos],
              by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact h2ρin_lt_R0, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.ofReal_re]
      have hs1 : Real.sin δ < 1 := lt_of_le_of_lt (Real.sin_le (by dsimp [δ]; norm_num)) (by dsimp [δ]; norm_num)
      nlinarith only [hs1, hρin_pos]
    have hsin_lt_δ : Real.sin (δ / 2) < Real.sin δ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by dsimp [δ]; linarith [Real.pi_gt_three])
        (by dsimp [δ]; linarith [Real.pi_gt_three]) (by dsimp [δ]; norm_num)
    have hs0_Fne : F_s s0 ≠ 0 := (D.hSig_ext s0 ⟨by linarith only [hs0_Sig.1, hρin_pos],
      by have h1 : ‖s0‖ < (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 := hs0_Sig.2.1
         have h2 : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 := hR0_pos
         linarith only [h1, h2],
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsin_lt_δ.le (norm_nonneg s0)) hs0_Sig.2.2⟩).1
    have hs0_g : ‖F_s s0‖ < 1 := D.hSig_gpos s0 hs0_Sig
    have hexp0 : Complex.exp (-(((-Real.log ‖F_s s0‖ : ℝ) : ℂ) + (-(F_s s0).arg : ℝ) * Complex.I)) = F_s s0 := by
      have harg : -(((-Real.log ‖F_s s0‖ : ℝ) : ℂ) + (-(F_s s0).arg : ℝ) * Complex.I) = Complex.log (F_s s0) := by
        rw [Complex.log]; push_cast; ring
      rw [harg, Complex.exp_log hs0_Fne]
    exact (lemma_6_4_univalent_log_on_basin hρin_pos h2ρin_lt_R0 rfl hF_diff2
      (fun s hs => (D.hSig_ext s hs).1) (fun s hs => (D.hSig_ext s hs).2)
      s0 hs0_Sig hs0_g (-(F_s s0).arg) hexp0).1
  -- Step 3: Local chart `D.s_loc` maps all of `W_S` into `ℬ`:
  have hs_loc_inB0 : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ 1000 → D.s_loc w ∈ ℬ :=
    lemma_6_4_local_chart_in_basin hρin_pos h16ρin_lt_R0 (by linarith [Real.pi_lt_four])
      hF_diff hzeros_fin hcrits_fin D.hzeros_simple D.hcrits_g_lt1 hB_no_zero
      (by
        have hb := (hblocking (2 * ρ_in) le_rfl (by linarith only [h1e7_lt_R, h64R_lt_R0, hρin_pos])).1
        simpa [show 8 * (2 * ρ_in) = 16 * ρ_in by ring] using hb)
      D.hs_loc_cont D.hs_loc_inj D.hs_loc_spec
  -- Step 4: Follow ascending lift of `s₁ := D.s_loc 1` to obtain `s_anchor ∈ Sig ∩ ℬ` with `‖s_anchor‖ ≤ 32 ρ_in`
  --         and `F_s s_anchor = exp(-t_anc)` (strictly real positive), so `y_anc = 0`!
  have hex_anchor : ∃ (s_anchor : ℂ) (t_anc : ℝ),
      s_anchor ∈ Sig ∧ s_anchor ∈ ℬ ∧ ‖s_anchor‖ ≤ 32 * ρ_in ∧ 1 < t_anc ∧
      F_s s_anchor = Complex.exp (-(t_anc : ℂ)) ∧
      ∃ (γ_a : ℝ → ℂ) (T_a : ℝ), 0 < t_anc - 1 ∧ t_anc - 1 < T_a ∧
        IsAscLift F_s R₀ (D.s_loc 1) T_a γ_a ∧ γ_a (t_anc - 1) = s_anchor := by
    have hs1_B : D.s_loc 1 ∈ ℬ := hs_loc_inB0 1 (by simp) (by simp) (by simp)
    have hs1_sp := D.hs_loc_spec 1 (by simp) (by simp) (by simp)
    have hs1_F : F_s (D.s_loc 1) = Complex.exp (-1) := hs1_sp.2.1
    have hs1_notSig : D.s_loc 1 ∉ Sig := fun hS => by linarith only [hS.1, hs1_sp.1]
    rcases hs1_B.2.2.2 with hS | ⟨T_end, T, γ, hTend, hT, hγ, hγ_Sig⟩
    · exact absurd hS hs1_notSig
    · by_cases hall_small : ∀ t ∈ Set.Icc 0 T_end, ‖γ t‖ < 16 * ρ_in
      · refine ⟨γ T_end, T_end + 1, hγ_Sig, ?_, (hall_small T_end ⟨hTend.le, le_rfl⟩).le.trans (by linarith only [hρin_pos]),
          by linarith only [hTend], ?_, γ, T, by linarith only [hTend], by linarith only [hT], hγ, by simp⟩
        · exact r3_ascLift_stays_in_basin (by rw [hs1_F]; exact Complex.exp_ne_zero _)
            (by rw [hs1_F, Complex.norm_exp]; simp)
            hγ hTend.le hT hγ_Sig T_end ⟨hTend.le, le_rfl⟩
        · have h1 := (hγ.2.2.2 T_end ⟨hTend.le, hT⟩).2.1
          rw [h1, hs1_F, ← Complex.exp_add]; congr 1; push_cast; ring
      · push_neg at hall_small
        obtain ⟨t_big, ht_big, hγ_big⟩ := hall_small
        obtain ⟨p₀, Q, hQ_cl, hQ_w, hQ_supp, hQ_exit⟩ :=
          (hblocking (2 * ρ_in) le_rfl (by linarith only [h1e7_lt_R, h64R_lt_R0, hρin_pos])).2
        have hγ_cont : ContinuousOn γ (Set.Icc 0 t_big) :=
          hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt (ht.2.trans ht_big.2) hT⟩)
        obtain ⟨t_q, ht_q, hγ_q⟩ := r3_chain_crosses (by positivity : 0 < 2 * ρ_in) hQ_cl hQ_w hQ_supp
          ht_big.1 hγ_cont (by rw [hγ.2.1]; linarith only [hs1_sp.1, hρin_pos])
          (by linarith only [hγ_big])
        by_cases hq_Sig : γ t_q ∈ Sig
        · have ht_q_pos : 0 < t_q := lt_of_le_of_ne ht_q.1 (fun h0 => hs1_notSig (by rw [← hγ.2.1, h0]; exact hq_Sig))
          have hq_norm : ‖γ t_q‖ ≤ 16 * ρ_in := (hQ_supp _ hγ_q).2.le.trans (by linarith only [hρin_pos])
          refine ⟨γ t_q, t_q + 1, hq_Sig,
            r3_ascLift_stays_in_basin (by rw [hs1_F]; exact Complex.exp_ne_zero _)
              (by rw [hs1_F, Complex.norm_exp]; simp)
              hγ ht_q.1 (lt_of_le_of_lt (ht_q.2.trans ht_big.2) hT) hq_Sig t_q ⟨ht_q.1, le_rfl⟩,
            hq_norm.trans (by linarith only [hρin_pos]), by linarith only [ht_q_pos], ?_,
            γ, T, by linarith only [ht_q_pos], by linarith only [ht_q.2, ht_big.2, hT], hγ, by simp⟩
          have h1 := (hγ.2.2.2 t_q ⟨ht_q.1, lt_of_le_of_lt (ht_q.2.trans ht_big.2) hT⟩).2.1
          rw [h1, hs1_F, ← Complex.exp_add]; congr 1; push_cast; ring
        · have htq_T : t_q ∈ Set.Ico 0 T := ⟨ht_q.1, lt_of_le_of_lt (ht_q.2.trans ht_big.2) hT⟩
          have hsp_q := hγ.2.2.2 t_q htq_T
          have hFq_ne : F_s (γ t_q) ≠ 0 := by
            rw [hsp_q.2.1, hs1_F]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
          have hFq_lt1 : ‖F_s (γ t_q)‖ < 1 := by
            rw [hsp_q.2.1, hs1_F, ← Complex.exp_add, Complex.norm_exp]
            simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]
            exact Real.exp_lt_one_iff.mpr (by linarith only [ht_q.1])
          obtain ⟨t_e, T', γ', hte_pos, hte_T', hγ', hγ'_Sig, _, hγ'_norm⟩ :=
            hQ_exit (γ t_q) hγ_q hFq_ne hFq_lt1 hq_Sig
          -- Concatenate `γ` on `[0, t_q]` with `γ'` on `[0, T')`:
          let γ_cat : ℝ → ℂ := fun t => if t ≤ t_q then γ t else γ' (t - t_q)
          have hcat_lift : IsAscLift F_s R₀ (D.s_loc 1) (t_q + T') γ_cat := by
            refine ⟨by linarith only [ht_q.1, hγ'.1], by simp [γ_cat, ht_q.1, hγ.2.1], ?_, fun t ht => ?_⟩
            · have hc1 : ContinuousOn γ (Set.Icc 0 t_q) :=
                hγ.2.2.1.mono (fun t ht' => ⟨ht'.1, lt_of_le_of_lt (ht'.2.trans (ht_q.2.trans ht_big.2)) hT⟩)
              have hc2 : ContinuousOn (fun t : ℝ => γ' (t - t_q)) (Set.Ico t_q (t_q + T')) := by
                have hsub : ContinuousOn (fun t : ℝ => t - t_q) (Set.Ico t_q (t_q + T')) := by fun_prop
                exact hγ'.2.2.1.comp hsub (fun t ht' => ⟨sub_nonneg.mpr ht'.1, by linarith only [ht'.2]⟩)
              intro t ht'
              by_cases hlt : t < t_q
              · have hnh : Set.Icc 0 t_q ∈ 𝓝[Set.Ico 0 (t_q + T')] t := by
                  rw [mem_nhdsWithin]; exact ⟨Set.Iio t_q, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
                exact ((hc1 t ⟨ht'.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_cat, hv.2])) (by simp [γ_cat, hlt.le])
              · by_cases heq : t = t_q
                · rw [heq]; rw [Metric.continuousWithinAt_iff]; intro ε hε
                  obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_q ⟨ht_q.1, le_rfl⟩) ε hε
                  obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_q ⟨le_rfl, by linarith only [hγ'.1]⟩) ε hε
                  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
                  by_cases hvl : v ≤ t_q
                  · simp only [γ_cat, if_pos hvl, if_pos le_rfl]
                    exact hL ⟨hv.1, hvl⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                  · simp only [γ_cat, if_neg hvl, if_pos le_rfl]
                    have h1 := hR ⟨le_of_not_ge hvl, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                    simpa [sub_self, hγ'.2.1] using h1
                · have hgt : t_q < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                  have hnh : Set.Ico t_q (t_q + T') ∈ 𝓝[Set.Ico 0 (t_q + T')] t := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Ioi t_q, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                  have hnh2 : Set.Ioi t_q ∈ 𝓝[Set.Ico 0 (t_q + T')] t :=
                    mem_nhdsWithin.mpr ⟨Set.Ioi t_q, isOpen_Ioi, hgt, fun _ h => h.1⟩
                  exact ((hc2 t ⟨hgt.le, ht'.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh2 (fun v hv => by simp [γ_cat, not_le.mpr (Set.mem_Ioi.mp hv)]))
                    (by simp [γ_cat, not_le.mpr hgt])
            · by_cases hle : t ≤ t_q
              · simp only [γ_cat, if_pos hle]
                exact hγ.2.2.2 t ⟨ht.1, lt_of_le_of_lt (hle.trans (ht_q.2.trans ht_big.2)) hT⟩
              · simp only [γ_cat, if_neg hle]
                have hgt : t_q < t := not_le.mp hle
                have hsp' := hγ'.2.2.2 (t - t_q) ⟨sub_nonneg.mpr hgt.le, by linarith only [ht.2]⟩
                refine ⟨hsp'.1, ?_, hsp'.2.2⟩
                rw [hsp'.2.1, hsp_q.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          have hcat_at : γ_cat (t_q + t_e) = γ' t_e := by
            dsimp [γ_cat]; rw [if_neg (by linarith only [hte_pos])]; simp
          have hanc_B : γ' t_e ∈ ℬ := by
            rw [← hcat_at]
            exact r3_ascLift_stays_in_basin (by rw [hs1_F]; exact Complex.exp_ne_zero _)
              (by rw [hs1_F, Complex.norm_exp]; simp)
              hcat_lift (by linarith only [ht_q.1, hte_pos]) (by linarith only [hte_T'])
              (by rw [hcat_at]; exact hγ'_Sig) (t_q + t_e) ⟨by linarith only [ht_q.1, hte_pos], le_rfl⟩
          refine ⟨γ' t_e, t_q + t_e + 1, hγ'_Sig, hanc_B, hγ'_norm.trans (by linarith only [hρin_pos]),
            by linarith only [ht_q.1, hte_pos], ?_, γ_cat, t_q + T', by linarith only [ht_q.1, hte_pos],
            by linarith only [hte_T'], hcat_lift, by simpa [add_sub_cancel_right] using hcat_at⟩
          have h1 := (hcat_lift.2.2.2 (t_q + t_e) ⟨by linarith only [ht_q.1, hte_pos], by linarith only [hte_T']⟩).2.1
          rw [hcat_at, hs1_F, ← Complex.exp_add] at h1
          convert h1 using 2; push_cast; ring
  obtain ⟨s_anchor, t_anc, hs_anc_Sig, hs_anc_B, hs_anc_norm, ht_anc_gt1, hF_anc_eq,
    γ_a, T_a, hta_pos, hta_lt, hγ_a, hγ_a_end⟩ := hex_anchor
  -- Step 5: Construct univalent logarithm `w_B` on `ℬ` with `y_anc = 0`!
  have hanc_g : ‖F_s s_anchor‖ < 1 := D.hSig_gpos s_anchor hs_anc_Sig
  have hanc_exp : Complex.exp (-(((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) = F_s s_anchor := by
    rw [hF_anc_eq, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.log_exp]; simp
  obtain ⟨_, w_B, hwB_diff, hwB_inj, hwB_anc, hwB_props, hwB_Sig_var⟩ :=
    lemma_6_4_univalent_log_on_basin hρin_pos h2ρin_lt_R0 rfl hF_diff2
      (fun s hs => (D.hSig_ext s hs).1) (fun s hs => (D.hSig_ext s hs).2)
      s_anchor hs_anc_Sig hanc_g 0 hanc_exp
  have hwB_anc_val : w_B s_anchor = (t_anc : ℂ) := by
    rw [hwB_anc, hF_anc_eq, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.log_exp]; simp
  have hwB_anc_im : (w_B s_anchor).im = 0 := by rw [hwB_anc_val, Complex.ofReal_im]
  -- Check `w_B (D.s_loc 1) = 1` along `γ_a`, then `w_B (D.s_loc w) = w` on ALL of `W_S`!
  have hwB_s1 : w_B (D.s_loc 1) = 1 := by
    have hs1_sp := D.hs_loc_spec 1 (by simp) (by simp) (by simp)
    have hs1_F : F_s (D.s_loc 1) = Complex.exp (-1) := hs1_sp.2.1
    have hγ_inB : ∀ t ∈ Set.Icc 0 (t_anc - 1), γ_a t ∈ ℬ :=
      r3_ascLift_stays_in_basin (by rw [hs1_F]; exact Complex.exp_ne_zero _)
        (by rw [hs1_F, Complex.norm_exp]; simp)
        hγ_a hta_pos.le hta_lt (by rw [hγ_a_end]; exact hs_anc_Sig)
    have hcont_f : ContinuousOn (fun t : ℝ => w_B (γ_a t)) (Set.Icc 0 (t_anc - 1)) :=
      hwB_diff.continuousOn.comp (hγ_a.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hta_lt⟩)) hγ_inB
    have hcont_g : ContinuousOn (fun t : ℝ => (1 : ℂ) + (t : ℂ)) (Set.Icc 0 (t_anc - 1)) := by fun_prop
    have hexp_eq : ∀ t ∈ Set.Icc 0 (t_anc - 1), Complex.exp (-w_B (γ_a t)) = Complex.exp (-((1 : ℂ) + (t : ℂ))) := by
      intro t ht
      rw [(hwB_props (γ_a t) (hγ_inB t ht)).1, (hγ_a.2.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 hta_lt⟩).2.1, hs1_F,
        ← Complex.exp_add]; congr 1; ring
    have h0_eq : w_B (γ_a (t_anc - 1)) = (1 : ℂ) + ((t_anc - 1 : ℝ) : ℂ) := by
      rw [hγ_a_end, hwB_anc_val]; push_cast; ring
    have hall := r3_eq_of_exp_eq_on_connected isPreconnected_Icc hcont_f hcont_g hexp_eq
      ⟨hta_pos.le, le_rfl⟩ h0_eq 0 ⟨le_rfl, hta_pos.le⟩
    simpa [hγ_a.2.1] using hall
  have hs_loc_inB : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ 1000 → D.s_loc w ∈ ℬ ∧ w_B (D.s_loc w) = w := by
    set W_S : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ 1000}
    have hWS_cvx : Convex ℝ W_S := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      have hre : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp [Complex.real_smul]
      have him : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by simp [Complex.real_smul]
      refine ⟨?_, ?_, ?_⟩
      · rw [hre]
        rcases eq_or_lt_of_le ha with rfl | ha0
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hw₂.1]
        · nlinarith [hw₁.1, hw₂.1, hb]
      · rw [hre]; nlinarith [hw₁.2.1, hw₂.2.1, ha, hb, hab]
      · rw [him, abs_le]
        have h1 := abs_le.mp hw₁.2.2; have h2 := abs_le.mp hw₂.2.2
        exact ⟨by nlinarith [h1.1, h2.1, ha, hb, hab], by nlinarith [h1.2, h2.2, ha, hb, hab]⟩
    have hall_eq : ∀ w ∈ W_S, w_B (D.s_loc w) = w :=
      r3_eq_of_exp_eq_on_connected hWS_cvx.isPreconnected
        (hwB_diff.continuousOn.comp D.hs_loc_cont (fun w hw => hs_loc_inB0 w hw.1 hw.2.1 hw.2.2))
        continuousOn_id
        (fun w hw => by
          rw [(hwB_props _ (hs_loc_inB0 w hw.1 hw.2.1 hw.2.2)).1]
          exact (D.hs_loc_spec w hw.1 hw.2.1 hw.2.2).2.1)
        ⟨by simp, by simp, by simp⟩ hwB_s1
    intro w h1 h2 h3
    exact ⟨hs_loc_inB0 w h1 h2 h3, hall_eq w ⟨h1, h2, h3⟩⟩
  -- Step 6: `hSig_cl_enter`, `hSig_cl_inB`, and `hlarge_entry` for `lemma_6_5_a_boundary_labels`:
  have hSig_cl_enter : ∀ s ∈ closure Sig ∩ Metric.ball (0 : ℂ) R₀, 2 * ρ_in ≤ ‖s‖ →
      s ∈ ℬ ∧ ∀ δ' : ℝ, 0 < δ' → ∃ s_e ∈ Sig, s_e ∈ ℬ ∧ ‖s_e - s‖ < δ' ∧ (w_B s_e).im = (w_B s).im := by
    intro s ⟨hs_cl, hs_ball⟩ hs_2ρ
    have hs_norm_lt : ‖s‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hs_ball
    have hs_re_ge : ‖s‖ * Real.sin δ ≤ s.re := by
      have hclosed : IsClosed {z : ℂ | ‖z‖ * Real.sin δ ≤ z.re} :=
        isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re
      exact (closure_minimal (fun z (hz : z ∈ Sig) => hz.2.2.le) hclosed) hs_cl
    have hs_ext : s ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2) := by
      refine ⟨by linarith only [hs_2ρ, hρin_pos], by linarith only [hs_norm_lt, hR0_pos], ?_⟩
      have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by dsimp [δ]; linarith [Real.pi_gt_three])
          (by dsimp [δ]; linarith [Real.pi_gt_three]) (by dsimp [δ]; norm_num)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hsin_lt (by linarith only [hs_2ρ, hρin_pos])) hs_re_ge
    have hFs_ne : F_s s ≠ 0 := (D.hSig_ext s hs_ext).1
    have hw'_est : ‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100 := (D.hSig_ext s hs_ext).2
    have hFs_lt1 : ‖F_s s‖ < 1 := by
      set ρ' : ℝ := max (ρ_in / 2) (‖s‖ / 32)
      have hρ'_lo : ρ_in / 2 ≤ ρ' := le_max_left _ _
      have hρ'_hi : ρ' ≤ R₀ / 16 := max_le (by linarith only [h16ρin_lt_R0, hρin_pos]) (by linarith only [hs_norm_lt, hR0_pos])
      have hs_32 : ‖s‖ ≤ 32 * ρ' := by have := le_max_right (ρ_in / 2) (‖s‖ / 32); linarith only [this]
      have hup := D.hL_upper_disc ρ' hρ'_lo hρ'_hi s hs_32 hFs_ne
      have hρ'_le : ρ' ≤ ‖s‖ / 4 := max_le (by linarith only [hs_2ρ]) (by linarith only [hs_2ρ, hρin_pos])
      have hsin_lo : (1 / 200 : ℝ) ≤ Real.sin δ := by
        have h1 := Real.sin_gt_sub_cube (by dsimp [δ]; norm_num : (0 : ℝ) < δ)
        dsimp [δ] at h1 ⊢; linarith only [h1]
      have hlog_neg : Real.log ‖F_s s‖ < 0 := by
        have h1 : (10 : ℝ)⁻¹ ^ 7 * ρ' ≤ (10 : ℝ)⁻¹ ^ 7 * (‖s‖ / 4) := mul_le_mul_of_nonneg_left hρ'_le (by positivity)
        have h2 : (1 / 200 : ℝ) * ‖s‖ ≤ s.re := (mul_le_mul_of_nonneg_right hsin_lo (norm_nonneg s)).trans (by linarith only [hs_re_ge])
        have hpos_s : 0 < ‖s‖ := by linarith only [hs_2ρ, hρin_pos]
        have hc : (10 : ℝ)⁻¹ ^ 7 / 4 < (1 / 200 : ℝ) := by norm_num
        nlinarith only [hup, h1, h2, hpos_s, hc]
      rw [← Real.log_lt_log_iff (norm_pos_iff.mpr hFs_ne) one_pos, Real.log_one]; exact hlog_neg
    have hd_ne : deriv F_s s ≠ 0 := by
      intro hd0; rw [hd0, neg_zero, zero_div, zero_sub, norm_neg, norm_one] at hw'_est; dsimp [δ] at hw'_est; norm_num at hw'_est
    obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hs_ball hFs_ne hd_ne
    let γ : ℝ → ℂ := fun t => Φ (t : ℂ)
    have hγ_lift : IsAscLift F_s R₀ s (ε / 2) γ := by
      refine ⟨half_pos hε, by simp [γ, hΦ_0], ?_, fun t ht => ?_⟩
      · exact hΦ_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; linarith only [ht.2, hε])
      · have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; linarith only [ht.2, hε]
        have hp := hΦ_prop (t : ℂ) ht_ball
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hγ_d0 : HasDerivAt γ (-F_s s / deriv F_s s) 0 := by
      have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
      simpa [γ, Function.comp_def] using h1.comp_ofReal
    have hγ'_close : ‖(-F_s s / deriv F_s s) - 1‖ ≤ δ / 50 := by
      set w' : ℂ := -deriv F_s s / F_s s
      have hw'_ge : (1 / 2 : ℝ) ≤ ‖w'‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) w'
        rw [norm_one, norm_sub_rev] at h1; dsimp [w', δ] at hw'_est h1 ⊢; linarith only [h1, hw'_est]
      have heq : (-F_s s / deriv F_s s) - 1 = -(w' - 1) / w' := by
        dsimp [w']; field_simp [hFs_ne, hd_ne]; ring
      rw [heq, norm_div, norm_neg, div_le_iff₀ (by linarith only [hw'_ge])]
      nlinarith only [hw'_est, hw'_ge, show (0 : ℝ) < δ by dsimp [δ]; norm_num]
    have hs_ne0 : s ≠ 0 := norm_pos_iff.mp (by linarith only [hs_2ρ, hρin_pos])
    have hφ_d0 : HasDerivAt (fun t : ℝ => (γ t).re - ‖γ t‖ * Real.sin δ)
        ((-F_s s / deriv F_s s).re - ((s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im) / ‖s‖) * Real.sin δ) 0 := by
      have hre_d : HasDerivAt (fun t : ℝ => (γ t).re) (-F_s s / deriv F_s s).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_d0
      have hnorm_d : HasDerivAt (fun t : ℝ => ‖γ t‖) ((s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im) / ‖s‖) 0 := by
        have hsq : HasDerivAt (fun t : ℝ => (γ t).re ^ 2 + (γ t).im ^ 2)
            (2 * s.re * (-F_s s / deriv F_s s).re + 2 * s.im * (-F_s s / deriv F_s s).im) 0 := by
          have him_d : HasDerivAt (fun t : ℝ => (γ t).im) (-F_s s / deriv F_s s).im 0 :=
            Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_d0
          have h1 := (hre_d.pow 2).add (him_d.pow 2)
          have hγ0 : γ 0 = s := by simp [γ, hΦ_0]
          rw [hγ0] at h1; exact h1.congr_deriv (by ring)
        have hpos_sq : 0 < s.re ^ 2 + s.im ^ 2 := by
          have : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [← this]; positivity
        have hpos_sq' : (γ 0).re ^ 2 + (γ 0).im ^ 2 ≠ 0 := by
          have hγ0 : γ 0 = s := by simp [γ, hΦ_0]
          rw [hγ0]; exact hpos_sq.ne'
        have hsqrt := (Real.hasDerivAt_sqrt hpos_sq').comp 0 hsq
        have heq_f : (fun t : ℝ => ‖γ t‖) = fun t => Real.sqrt ((γ t).re ^ 2 + (γ t).im ^ 2) := by
          ext t; rw [← Real.sqrt_sq (norm_nonneg (γ t)), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
        have hsq_eq : Real.sqrt (s.re ^ 2 + s.im ^ 2) = ‖s‖ := by
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg s)]
        rw [heq_f]
        refine hsqrt.congr_deriv ?_
        have hγ0 : γ 0 = s := by simp [γ, hΦ_0]
        rw [hγ0, hsq_eq]; field_simp [(norm_pos_iff.mpr hs_ne0).ne']
      exact hre_d.sub (hnorm_d.mul_const (Real.sin δ))
    have hslope_pos : (0 : ℝ) < (-F_s s / deriv F_s s).re -
        ((s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im) / ‖s‖) * Real.sin δ := by
      have hre_v : (9 / 10 : ℝ) ≤ (-F_s s / deriv F_s s).re := by
        have h1 := Complex.abs_re_le_norm ((-F_s s / deriv F_s s) - 1)
        rw [Complex.sub_re, Complex.one_re] at h1
        dsimp [δ] at hγ'_close; linarith only [(abs_le.mp (h1.trans hγ'_close)).1]
      have hnorm_v : ‖-F_s s / deriv F_s s‖ ≤ 2 := by
        have htri : ‖-F_s s / deriv F_s s‖ ≤ 1 + ‖(-F_s s / deriv F_s s) - 1‖ := by
          have := norm_add_le (1 : ℂ) ((-F_s s / deriv F_s s) - 1); rw [norm_one] at this; simpa using this
        dsimp [δ] at hγ'_close; linarith only [htri, hγ'_close]
      have hcs : |s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im| / ‖s‖ ≤ 2 := by
        have h1 : (s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im) ^ 2 ≤
            (s.re ^ 2 + s.im ^ 2) * ((-F_s s / deriv F_s s).re ^ 2 + (-F_s s / deriv F_s s).im ^ 2) := by
          nlinarith [sq_nonneg (s.re * (-F_s s / deriv F_s s).im - s.im * (-F_s s / deriv F_s s).re)]
        have hsq1 : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hsq2 : (-F_s s / deriv F_s s).re ^ 2 + (-F_s s / deriv F_s s).im ^ 2 = ‖-F_s s / deriv F_s s‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hsq1, hsq2] at h1
        have h2 : |s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im| ≤ ‖s‖ * ‖-F_s s / deriv F_s s‖ := by
          rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]; exact h1
        rw [div_le_iff₀ (norm_pos_iff.mpr hs_ne0)]
        have h3 := h2.trans (mul_le_mul_of_nonneg_left hnorm_v (norm_nonneg s))
        linarith only [h3]
      have hsin_le : Real.sin δ ≤ 1 / 100 := Real.sin_le (by dsimp [δ]; norm_num)
      have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [δ]; norm_num) (by dsimp [δ]; linarith [Real.pi_gt_three])
      have hdot : (s.re * (-F_s s / deriv F_s s).re + s.im * (-F_s s / deriv F_s s).im) / ‖s‖ ≤ 2 :=
        (le_abs_self _).trans (by rw [abs_div, abs_of_pos (norm_pos_iff.mpr hs_ne0)]; exact hcs)
      nlinarith only [hre_v, hdot, hsin_le, hsin_nn]
    have hγ_cont : ContinuousAt γ 0 := hγ_d0.continuousAt
    have hev_norm : ∀ᶠ t in 𝓝 (0 : ℝ), ρ_in < ‖γ t‖ ∧ ‖γ t‖ < R₀ := by
      have hγ0_n : ‖γ 0‖ = ‖s‖ := by simp [γ, hΦ_0]
      exact (hγ_cont.norm.eventually (Ioi_mem_nhds (by change ρ_in < ‖γ 0‖; rw [hγ0_n]; linarith only [hs_2ρ, hρin_pos]))).and
        (hγ_cont.norm.eventually (Iio_mem_nhds (by change ‖γ 0‖ < R₀; rw [hγ0_n]; exact hs_norm_lt)))
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (γ 0).re - ‖γ 0‖ * Real.sin δ < (γ t).re - ‖γ t‖ * Real.sin δ := by
      have htend := hφ_d0.tendsto_slope_zero_right
      have hev := htend.eventually (Ioi_mem_nhds hslope_pos)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
      rw [zero_add, smul_eq_mul, inv_mul_eq_div, div_pos_iff_of_pos_right ht0] at ht
      linarith only [ht]
    have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε / 2 ∧ ρ_in < ‖γ t‖ ∧ ‖γ t‖ < R₀ ∧ ‖γ t‖ * Real.sin δ < (γ t).re := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hε)), nhdsWithin_le_nhds hev_norm, hev_pos] with t ht1 ht2 ht3
      have hγ0 : γ 0 = s := by simp [γ, hΦ_0]
      rw [hγ0] at ht3
      exact ⟨ht1, ht2.1, ht2.2, by linarith only [hs_re_ge, ht3]⟩
    have hs_inB : s ∈ ℬ := by
      obtain ⟨t₁, ⟨ht₁_lt, ht₁_lo, ht₁_hi, ht₁_re⟩, ht₁_pos⟩ := (hev_all.and self_mem_nhdsWithin).exists
      exact ⟨hs_ball, hFs_ne, hFs_lt1, Or.inr ⟨t₁, ε / 2, γ, ht₁_pos, ht₁_lt, hγ_lift, ⟨ht₁_lo, ht₁_hi, ht₁_re⟩⟩⟩
    refine ⟨hs_inB, fun δ' hδ' => ?_⟩
    have hev_close : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t - s‖ < δ' := by
      have hγ0 : γ 0 = s := by simp [γ, hΦ_0]
      have h := hγ_cont.eventually (by rw [hγ0]; exact Metric.ball_mem_nhds s hδ')
      exact h.mono (fun t ht => by simpa [Metric.mem_ball, dist_eq_norm] using ht)
    obtain ⟨t₁, ⟨⟨ht₁_lt, ht₁_lo, ht₁_hi, ht₁_re⟩, ht₁_close⟩, ht₁_pos⟩ :=
      ((hev_all.and (nhdsWithin_le_nhds hev_close)).and self_mem_nhdsWithin).exists
    have hγ_t1_Sig : γ t₁ ∈ Sig := ⟨ht₁_lo, ht₁_hi, ht₁_re⟩
    have hγ_inB : ∀ t ∈ Set.Icc 0 t₁, γ t ∈ ℬ :=
      r3_ascLift_stays_in_basin hFs_ne hFs_lt1 hγ_lift ht₁_pos.le ht₁_lt hγ_t1_Sig
    have hw_eq := r3_eq_of_exp_eq_on_connected isPreconnected_Icc
      (hwB_diff.continuousOn.comp (hγ_lift.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩)) hγ_inB)
      (by fun_prop : ContinuousOn (fun t : ℝ => w_B s + (t : ℂ)) (Set.Icc 0 t₁))
      (fun t ht => by
        dsimp only [Function.comp_apply]
        rw [(hwB_props (γ t) (hγ_inB t ht)).1, (hγ_lift.2.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩).2.1,
          ← (hwB_props s hs_inB).1, ← Complex.exp_add]; congr 1; ring)
      ⟨le_rfl, ht₁_pos.le⟩ (by simp [γ, hΦ_0]) t₁ ⟨ht₁_pos.le, le_rfl⟩
    refine ⟨γ t₁, hγ_t1_Sig, hγ_inB t₁ ⟨ht₁_pos.le, le_rfl⟩, ht₁_close, ?_⟩
    dsimp only [Function.comp_apply] at hw_eq
    rw [hw_eq, Complex.add_im, Complex.ofReal_im, add_zero]
  have hSig_cl_inB : ∀ s ∈ closure Sig ∩ Metric.ball (0 : ℂ) R₀, 2 * ρ_in ≤ ‖s‖ → s ∈ ℬ :=
    fun s hs h2 => (hSig_cl_enter s hs h2).1
  have hlarge_entry : ∀ s ∈ ℬ, s ∉ Sig → ((1024 : ℝ) / 2) * ρ_in ≤ ‖s‖ → ‖s‖ ≤ 2 * R →
      ∃ s_e ∈ Sig, s_e ∈ ℬ ∧ (w_B s_e).im = (w_B s).im ∧ (‖s‖ / 10) ≤ |s_e.im| ∧ ‖s_e‖ ≤ 8 * ‖s‖ := by
    intro s hs_B hs_notSig hs_lo hs_hi
    have hs_pos : 0 < ‖s‖ := by linarith only [hs_lo, hρin_pos]
    rcases hs_B.2.2.2 with hS | ⟨T_end, T_tot, γ, hTend, hTtot, hγ, hγ_Sig⟩
    · exact absurd hS hs_notSig
    · have hγ_inB : ∀ t ∈ Set.Icc 0 T_end, γ t ∈ ℬ :=
        r3_ascLift_stays_in_basin hs_B.2.1 hs_B.2.2.1 hγ hTend.le hTtot hγ_Sig
      have hγ_im : ∀ t ∈ Set.Icc 0 T_end, (w_B (γ t)).im = (w_B s).im := by
        have hall := r3_eq_of_exp_eq_on_connected isPreconnected_Icc
          (hwB_diff.continuousOn.comp (hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hTtot⟩)) hγ_inB)
          (by fun_prop : ContinuousOn (fun t : ℝ => w_B s + (t : ℂ)) (Set.Icc 0 T_end))
          (fun t ht => by
            dsimp only [Function.comp_apply]
            rw [(hwB_props (γ t) (hγ_inB t ht)).1, (hγ.2.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 hTtot⟩).2.1,
              ← (hwB_props s hs_B).1, ← Complex.exp_add]; congr 1; ring)
          ⟨le_rfl, hTend.le⟩ (by simp [hγ.2.1])
        intro t ht
        have h1 := hall t ht; dsimp only [Function.comp_apply] at h1
        rw [h1, Complex.add_im, Complex.ofReal_im, add_zero]
      -- First hit time `t₀ := sInf {t ∈ [0, T_end] | γ t ∈ closure Sig}`:
      set A : Set ℝ := Set.Icc 0 T_end ∩ γ ⁻¹' closure Sig
      have hγ_cont_Icc : ContinuousOn γ (Set.Icc 0 T_end) :=
        hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hTtot⟩)
      have hA_closed : IsClosed A := hγ_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
      have hA_ne : A.Nonempty := ⟨T_end, ⟨hTend.le, le_rfl⟩, subset_closure hγ_Sig⟩
      have hA_bdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
      set t₀ : ℝ := sInf A
      have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
      have ht₀_notSig : γ t₀ ∉ Sig := by
        intro hmem
        by_cases h0 : t₀ = 0
        · rw [h0, hγ.2.1] at hmem; exact hs_notSig hmem
        · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm h0)
          have hSig_open : IsOpen Sig :=
            (isOpen_lt continuous_const continuous_norm).inter
              ((isOpen_lt continuous_norm continuous_const).inter
                (isOpen_lt (continuous_norm.mul continuous_const) Complex.continuous_re))
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSig_open (γ t₀) hmem
          obtain ⟨δ_t, hδ_t, hcont_δ⟩ := Metric.continuousWithinAt_iff.mp (hγ_cont_Icc t₀ ht₀_mem.1) ε hε
          set t' : ℝ := max 0 (t₀ - δ_t / 2)
          have ht'_Icc : t' ∈ Set.Icc 0 T_end := ⟨le_max_left _ _, max_le hTend.le (by linarith only [ht₀_mem.1.2, hδ_t])⟩
          have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith only [hδ_t])
          have ht'_dist : dist t' t₀ < δ_t := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
            have : t₀ - δ_t / 2 ≤ t' := le_max_right _ _
            linarith only [this, hδ_t]
          have ht'_inA : t' ∈ A := ⟨ht'_Icc, subset_closure (hball (Metric.mem_ball.mpr (hcont_δ ht'_Icc ht'_dist)))⟩
          linarith only [csInf_le hA_bdd ht'_inA, ht'_lt]
      have hnotSig_le : ∀ t ∈ Set.Icc 0 t₀, γ t ∉ Sig := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact ht₀_notSig
        · intro hmem
          have hmemA : t ∈ A := ⟨⟨ht.1, ht.2.trans ht₀_mem.1.2⟩, subset_closure hmem⟩
          linarith only [csInf_le hA_bdd hmemA, hlt]
      -- Helper to conclude from hitting a blocking chain `Q` at scale `ρ`:
      have hfinish_Q : ∀ (ρ : ℝ), 2 * ρ_in ≤ ρ → 32 * ρ < R₀ → ‖s‖ / 10 ≤ 2 * ρ → 6 * ρ ≤ 8 * ‖s‖ →
          ∀ t_q ∈ Set.Icc 0 t₀, ∀ (p₀ : ℂ) (Q : List SmoothSeg),
            (∀ z ∈ chainTrace Q, F_s z ≠ 0 → ‖F_s z‖ < 1 → z ∉ Sig →
              ∃ (t_e T' : ℝ) (γ' : ℝ → ℂ), 0 < t_e ∧ t_e < T' ∧ IsAscLift F_s R₀ z T' γ' ∧
                γ' t_e ∈ Sig ∧ 2 * ρ ≤ |(γ' t_e).im| ∧ ‖γ' t_e‖ ≤ 6 * ρ) →
            γ t_q ∈ chainTrace Q →
            ∃ s_e ∈ Sig, s_e ∈ ℬ ∧ (w_B s_e).im = (w_B s).im ∧ (‖s‖ / 10) ≤ |s_e.im| ∧ ‖s_e‖ ≤ 8 * ‖s‖ := by
        intro ρ _ _ hlo_im hhi_norm t_q ht_q p₀ Q hQ_exit hγ_q
        have hq_Icc : t_q ∈ Set.Icc 0 T_end := ⟨ht_q.1, ht_q.2.trans ht₀_mem.1.2⟩
        have hq_B : γ t_q ∈ ℬ := hγ_inB t_q hq_Icc
        obtain ⟨t_e, T', γ', hte_pos, hte_lt, hγ', hγ'_Sig, hγ'_im, hγ'_norm⟩ :=
          hQ_exit (γ t_q) hγ_q hq_B.2.1 hq_B.2.2.1 (hnotSig_le t_q ht_q)
        have hγ'_inB : ∀ u ∈ Set.Icc 0 t_e, γ' u ∈ ℬ :=
          r3_ascLift_stays_in_basin hq_B.2.1 hq_B.2.2.1 hγ' hte_pos.le hte_lt hγ'_Sig
        have hw_eq' := r3_eq_of_exp_eq_on_connected isPreconnected_Icc
          (hwB_diff.continuousOn.comp (hγ'.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hte_lt⟩)) hγ'_inB)
          (by fun_prop : ContinuousOn (fun u : ℝ => w_B (γ t_q) + (u : ℂ)) (Set.Icc 0 t_e))
          (fun u hu => by
            dsimp only [Function.comp_apply]
            rw [(hwB_props (γ' u) (hγ'_inB u hu)).1, (hγ'.2.2.2 u ⟨hu.1, lt_of_le_of_lt hu.2 hte_lt⟩).2.1,
              ← (hwB_props (γ t_q) hq_B).1, ← Complex.exp_add]; congr 1; ring)
          ⟨le_rfl, hte_pos.le⟩ (by simp [hγ'.2.1]) t_e ⟨hte_pos.le, le_rfl⟩
        refine ⟨γ' t_e, hγ'_Sig, hγ'_inB t_e ⟨hte_pos.le, le_rfl⟩, ?_, hlo_im.trans hγ'_im, hγ'_norm.trans hhi_norm⟩
        dsimp only [Function.comp_apply] at hw_eq'
        rw [hw_eq', Complex.add_im, Complex.ofReal_im, add_zero, hγ_im t_q hq_Icc]
      by_cases hbig : 8 * ‖s‖ ≤ ‖γ t₀‖
      · obtain ⟨p₀, Q, hQ_cl, hQ_w, hQ_supp, hQ_exit⟩ :=
          (hblocking ‖s‖ (by linarith only [hs_lo, hρin_pos]) (by linarith only [hs_hi, h64R_lt_R0])).2
        obtain ⟨t_q, ht_q, hγ_q⟩ := r3_chain_crosses hs_pos hQ_cl hQ_w hQ_supp ht₀_mem.1.1
          (hγ_cont_Icc.mono (fun t ht => ⟨ht.1, ht.2.trans ht₀_mem.1.2⟩))
          (by rw [hγ.2.1]) hbig
        exact hfinish_Q ‖s‖ (by linarith only [hs_lo, hρin_pos]) (by linarith only [hs_hi, h64R_lt_R0])
          (by linarith only [hs_pos]) (by linarith only [hs_pos]) t_q ht_q p₀ Q hQ_exit hγ_q
      · push_neg at hbig
        by_cases hsmall : ‖γ t₀‖ ≤ ‖s‖ / 9
        · set ρ_lo : ℝ := ‖s‖ / 9
          have hρlo_lo : 2 * ρ_in ≤ ρ_lo := by dsimp [ρ_lo]; linarith only [hs_lo, hρin_pos]
          have hρlo_hi : 32 * ρ_lo < R₀ := by dsimp [ρ_lo]; linarith only [hs_hi, h64R_lt_R0, hR_pos]
          obtain ⟨p₀, Q, hQ_cl, hQ_w, hQ_supp, hQ_exit⟩ := (hblocking ρ_lo hρlo_lo hρlo_hi).2
          let γ_rev : ℝ → ℂ := fun u => γ (t₀ - u)
          have hγ_sub : ContinuousOn γ (Set.Icc 0 t₀) :=
            hγ_cont_Icc.mono (fun t ht => ⟨ht.1, ht.2.trans ht₀_mem.1.2⟩)
          have hγrev_cont : ContinuousOn γ_rev (Set.Icc 0 t₀) :=
            hγ_sub.comp (by fun_prop : ContinuousOn (fun u : ℝ => t₀ - u) (Set.Icc 0 t₀))
              (fun u hu => ⟨sub_nonneg.mpr hu.2, by linarith only [hu.1]⟩)
          obtain ⟨u_q, hu_q, hγrev_q⟩ := r3_chain_crosses (by dsimp [ρ_lo]; positivity) hQ_cl hQ_w hQ_supp
            ht₀_mem.1.1 hγrev_cont (by simpa [γ_rev] using hsmall)
            (by simp only [γ_rev, sub_self, hγ.2.1]; dsimp [ρ_lo]; linarith only [hs_pos])
          exact hfinish_Q ρ_lo hρlo_lo hρlo_hi (by dsimp [ρ_lo]; linarith only [hs_pos])
            (by dsimp [ρ_lo]; linarith only [hs_pos]) (t₀ - u_q)
            ⟨sub_nonneg.mpr hu_q.2, by linarith only [hu_q.1]⟩ p₀ Q hQ_exit hγrev_q
        · push_neg at hsmall
          -- `‖s‖ / 9 < ‖γ t₀‖ < 8 * ‖s‖` and `γ t₀ ∈ closure Sig \ Sig` → `(γ t₀).re = ‖γ t₀‖ sin δ`, so `|(γ t₀).im| = ‖γ t₀‖ cos δ > ‖s‖ / 10`!
          have ht₀_re_ge : ‖γ t₀‖ * Real.sin δ ≤ (γ t₀).re :=
            closure_minimal (fun z (hz : z ∈ Sig) => hz.2.2.le)
              (isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re) ht₀_mem.2
          have ht₀_lo : ρ_in < ‖γ t₀‖ := by linarith only [hsmall, hs_lo, hρin_pos]
          have ht₀_hi : ‖γ t₀‖ < R₀ := by linarith only [hbig, hs_hi, h64R_lt_R0, hR_pos]
          have ht₀_re_le : (γ t₀).re ≤ ‖γ t₀‖ * Real.sin δ := by
            by_contra hgt; push_neg at hgt
            exact ht₀_notSig ⟨ht₀_lo, ht₀_hi, hgt⟩
          have ht₀_re_eq : (γ t₀).re = ‖γ t₀‖ * Real.sin δ := le_antisymm ht₀_re_le ht₀_re_ge
          have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
            dsimp [δ] at h1 ⊢; linarith only [h1]
          have ht₀_im_gt : ‖s‖ / 10 < |(γ t₀).im| := by
            have hsq : |(γ t₀).im| ^ 2 = (‖γ t₀‖ * Real.cos δ) ^ 2 := by
              rw [sq_abs]
              have hn2 : (γ t₀).re ^ 2 + (γ t₀).im ^ 2 = ‖γ t₀‖ ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
              rw [ht₀_re_eq] at hn2
              nlinarith only [hn2, hsc]
            have him_eq : |(γ t₀).im| = ‖γ t₀‖ * Real.cos δ := by
              have h1 := congrArg Real.sqrt hsq
              rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (by linarith only [hcos_ge]))] at h1
              exact h1
            rw [him_eq]
            have h1 : (‖s‖ / 9) * (99 / 100 : ℝ) < ‖γ t₀‖ * Real.cos δ :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right hsmall (by norm_num : (0 : ℝ) < 99 / 100))
                (mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg _))
            linarith only [h1, hs_pos]
          set δ' : ℝ := min (|(γ t₀).im| - ‖s‖ / 10) (8 * ‖s‖ - ‖γ t₀‖)
          have hδ'_pos : 0 < δ' := lt_min (by linarith only [ht₀_im_gt]) (by linarith only [hbig])
          have ht₀_ball : γ t₀ ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; exact ht₀_hi
          obtain ⟨s_e, hse_Sig, hse_B, hse_close, hse_im⟩ :=
            (hSig_cl_enter (γ t₀) ⟨ht₀_mem.2, ht₀_ball⟩ (by linarith only [hsmall, hs_lo, hρin_pos])).2 δ' hδ'_pos
          refine ⟨s_e, hse_Sig, hse_B, by rw [hse_im, hγ_im t₀ ht₀_mem.1], ?_, ?_⟩
          · have h1 : |(s_e - γ t₀).im| ≤ ‖s_e - γ t₀‖ := Complex.abs_im_le_norm _
            rw [Complex.sub_im] at h1
            have h2 := abs_sub_abs_le_abs_sub (γ t₀).im s_e.im
            rw [abs_sub_comm] at h2
            have h3 : δ' ≤ |(γ t₀).im| - ‖s‖ / 10 := min_le_left _ _
            linarith only [h1, h2, h3, hse_close]
          · have htri : ‖s_e‖ ≤ ‖γ t₀‖ + ‖s_e - γ t₀‖ := by
              have := norm_add_le (γ t₀) (s_e - γ t₀); simpa using this
            have h3 : δ' ≤ 8 * ‖s‖ - ‖γ t₀‖ := min_le_right _ _
            linarith only [htri, h3, hse_close]
  -- Step 7: Apply Lemma 6.5(a), Lemma 6.5(b) tail bound, and Lemma 6.5(b) barrier ACF lower bound!
  have h65a := lemma_6_5_a_boundary_labels hN1 hρin_pos hR_pos h2ρin_lt_R.le h64R_lt_R0 rfl
    (by norm_num : (40 : ℝ) < 1000) (by norm_num : (1024 : ℝ) ≤ 1024)
    hF_diff hzeros_fin hcrits_fin D.hzeros_simple hB_no_zero
    (fun s hs => (D.hzMap_spec s (Metric.ball_subset_ball hR0_le_2h0N hs)).2.2.1)
    D.hcrit_F (fun ρ h1 h2 => (hblocking ρ h1 h2).1)
    (fun s hs => (hwB_props s hs).1) (fun s hs => (hwB_props s hs).2.1)
    (fun s hs => by simpa [hwB_anc_im] using (hwB_props s hs).2.2.2) hwB_inj
    D.hs_loc_cont hs_loc_inB hwB_Sig_var s_anchor hs_anc_Sig hs_anc_B hs_anc_norm hwB_anc_im
    hSig_cl_inB hlarge_entry
  set M_top : ℤ := Int.ceil (R₀ + 1)
  set ℳ : Finset ℤ := (Finset.Icc (-M_top) M_top).filter (fun m : ℤ => (50 : ℝ) ≤ |(m : ℝ)|)
  have hℳ_lo : ∀ m ∈ ℳ, (1000 : ℝ) / 20 ≤ |(m : ℝ)| := by
    intro m hm; have := (Finset.mem_filter.mp hm).2; linarith only [this]
  have hℳ_hi : ∀ m ∈ ℳ, |(m : ℝ)| ≤ R₀ + 2 := by
    intro m hm
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hM_le : (M_top : ℝ) < (R₀ + 1) + 1 := Int.ceil_lt_add_one (R₀ + 1)
    rw [abs_le]
    have hm1 : -(M_top : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1.1
    have hm2 : (m : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast h1.2
    exact ⟨by linarith only [hm1, hM_le], by linarith only [hm2, hM_le]⟩
  have hℳ_ne0 : ∀ m ∈ ℳ, m ≠ 0 := by
    intro m hm h0; subst h0; have := hℳ_lo 0 hm; norm_num at this
  set C_small : ℝ := 48 * 1024 * ρ_in
  set C_large : ℝ := 2400 * Real.pi
  let ρ_m : ℤ → ℝ := fun m => max (C_small / (D.S.N : ℝ)) (C_large * |(m : ℝ)| / (D.S.N : ℝ))
  have hρm_pos : ∀ m ∈ ℳ, 0 < ρ_m m := fun m _ => lt_of_lt_of_le (by dsimp [C_small]; positivity) (le_max_left _ _)
  have hρm_split : ∀ m ∈ ℳ, ρ_m m ≤ C_small / (D.S.N : ℝ) ∨ ρ_m m ≤ C_large * |(m : ℝ)| / (D.S.N : ℝ) := by
    intro m _; dsimp [ρ_m]
    rcases le_total (C_small / (D.S.N : ℝ)) (C_large * |(m : ℝ)| / (D.S.N : ℝ)) with h | h
    · right; rw [max_eq_right h]
    · left; rw [max_eq_left h]
  have hshield : ∀ s₀ ∈ frontier ℬ, ‖s₀‖ ≤ R → F_s s₀ ≠ 0 → ‖F_s s₀‖ < 1 →
      ∃ η > 0, ∀ s ∈ ℬ ∩ Metric.ball s₀ η,
        ∃ m ∈ ℳ, ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ ρ_m m := by
    intro s₀ hs₀_fr hs₀_R hFs₀_ne hFs₀_lt1
    obtain ⟨s_i, _, _, _, η, hη, hη_spec⟩ := h65a s₀ hs₀_fr hs₀_R hFs₀_ne hFs₀_lt1
    refine ⟨η, hη, fun s hs => ?_⟩
    obtain ⟨hw_close, hm_lo, hm_hi, hsm_b, hlg_b⟩ := hη_spec s hs
    set m : ℤ := round ((w_B s).im / (2 * Real.pi))
    have hm_in : m ∈ ℳ := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hM_ge : R₀ + 1 ≤ (M_top : ℝ) := Int.le_ceil (R₀ + 1)
      have habs := abs_le.mp (hm_hi.trans hM_ge)
      exact ⟨⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩, by linarith only [hm_lo]⟩
    refine ⟨m, hm_in, hw_close.trans ?_⟩
    by_cases hle : ‖s₀‖ ≤ 1024 * ρ_in
    · have h1 := hsm_b hle
      have h2 : (3 / 2 : ℝ) * ‖D.zMap s_i‖ ≤ C_small / (D.S.N : ℝ) := by
        dsimp [C_small]
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq (by ring)
      exact h2.trans (le_max_left _ _)
    · have h1 := hlg_b (le_of_not_ge hle)
      have h2 : (3 / 2 : ℝ) * ‖D.zMap s_i‖ ≤ C_large * |(m : ℝ)| / (D.S.N : ℝ) := by
        dsimp [C_large]
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq (by ring)
      exact h2.trans (le_max_right _ _)
  -- Bound `η_V ≤ 2 * 10⁻³ * (k / N)` using `lemma_6_5_eta_sum_bound` + `r3_eta_budget`:
  have hη_bound : (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
    have hsum1 := lemma_6_5_eta_sum_bound ℳ ρ_m hN1 (by norm_num : (40 : ℝ) < 1000)
      (by linarith only [hR0_pos] : 0 < R₀ + 1) (by dsimp [C_small]; positivity) (by dsimp [C_large]; positivity)
      hℳ_lo (fun m hm => by linarith only [hℳ_hi m hm]) (fun m hm => (hρm_pos m hm).le) hρm_split
    have hbud := r3_eta_budget D.hk_big hkN_le hN_pos
    have hbud' : (40 * C_small ^ 2) / (Real.pi ^ 2 * 1000 * (D.S.N : ℝ) ^ 2) +
        (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (D.S.N : ℝ) ^ 2) ≤
        (10 : ℝ)⁻¹ ^ 3 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
      have h1000 : (1 / 1000 : ℝ) = (10 : ℝ)⁻¹ ^ 3 := by norm_num
      rw [← h1000]; exact hbud
    have hextra : 2 * C_large ^ 2 / (4 * Real.pi ^ 2 * (D.S.N : ℝ) ^ 2) ≤ (10 : ℝ)⁻¹ ^ 3 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
      have hrew : 2 * C_large ^ 2 / (4 * Real.pi ^ 2 * (D.S.N : ℝ) ^ 2) = 2 * (1200 : ℝ) ^ 2 / (D.S.N : ℝ) ^ 2 := by
        dsimp [C_large]; field_simp [Real.pi_pos.ne', hN_pos.ne']; ring
      rw [hrew]
      have hk_ge : (10 : ℝ) ^ 15 ≤ (D.S.k : ℝ) := by exact_mod_cast D.hk_big.le
      have hN_ge1 : (10 : ℝ) ^ 15 ≤ (D.S.N : ℝ) := by
        have h1 : (D.S.k : ℝ) ≤ (D.S.N : ℝ) := by
          have := (div_le_iff₀ hN_pos).mp hkN_le
          have hc : 2 * (10 : ℝ)⁻¹ ^ 40 ≤ (1 : ℝ) := by norm_num
          nlinarith only [this, hc, hN_pos]
        linarith only [hk_ge, h1]
      calc 2 * (1200 : ℝ) ^ 2 / (D.S.N : ℝ) ^ 2
          ≤ ((10 : ℝ)⁻¹ ^ 3 * (10 : ℝ) ^ 15 * (10 : ℝ) ^ 15) / (D.S.N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ ((10 : ℝ)⁻¹ ^ 3 * (D.S.k : ℝ) * (D.S.N : ℝ)) / (D.S.N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hk_ge (by positivity)) hN_ge1 (by positivity) (by positivity))
              (by positivity)
        _ = (10 : ℝ)⁻¹ ^ 3 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by field_simp [hN_pos.ne']
    have hdiff_eq : (2 * (R₀ + 1) + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (D.S.N : ℝ) ^ 2) =
        (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (D.S.N : ℝ) ^ 2) +
        2 * C_large ^ 2 / (4 * Real.pi ^ 2 * (D.S.N : ℝ) ^ 2) := by ring
    linarith only [hsum1, hdiff_eq, hbud', hextra]
  have hη_lt_half : (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) < 1 / 2 := by
    have hc : 2 * (10 : ℝ)⁻¹ ^ 3 * (2 * (10 : ℝ)⁻¹ ^ 40) < 1 / 2 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hkN_le (show (0 : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 3 by norm_num)
    linarith only [hη_bound, h1, hc]
  have hno_zero_cl : ∀ s ∈ closure ℬ ∩ Metric.closedBall (0 : ℂ) R, F_s s ≠ 0 := by
    intro s ⟨hs_cl, hs_R⟩
    have hs_ball : s ∈ Metric.ball (0 : ℂ) R₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs_R
      linarith only [hle, h64R_lt_R0, hR_pos]
    exact r3_no_zero_in_closure_basin hF_diff D.hzeros_simple hB_no_zero hs_cl hs_ball
  have hδ₀_le_R : (1 / 20 : ℝ) ≤ R := by
    have hρ1 : (1 : ℝ) ≤ ρ_in := by
      have hk1 : (1 : ℝ) ≤ (D.S.k : ℝ) := by exact_mod_cast (show 1 ≤ D.S.k by have := D.hk_big; omega)
      have hc : (1 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
      dsimp [ρ_in]; nlinarith only [hk1, hlog_ge1, hc]
    linarith only [h2ρin_lt_R, hρ1]
  have hloc_B : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20), s ∈ ℬ ↔ 0 < (D.w₀ s).re := by
    intro s hs
    constructor
    · intro hsB
      rw [(D.hw₀_re s hs).1]
      exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hsB.2.1) hsB.2.2.1)
    · intro hre_pos
      obtain ⟨hsloc_eq, hre2, him1000⟩ := D.hw₀_sloc s hs hre_pos
      rw [← hsloc_eq]
      exact (hs_loc_inB (D.w₀ s) hre_pos hre2 him1000).1
  have hloc_eq : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20), s ∈ ℬ → w_B s = D.w₀ s := by
    intro s hs hsB
    have hre_pos : 0 < (D.w₀ s).re := (hloc_B s hs).mp hsB
    obtain ⟨hsloc_eq, hre2, him1000⟩ := D.hw₀_sloc s hs hre_pos
    have h2 := (hs_loc_inB (D.w₀ s) hre_pos hre2 him1000).2
    rwa [hsloc_eq] at h2
  have h65b := lemma_6_5_b_barrier_and_acf_lower hR_pos (by linarith only [h64R_lt_R0, hR_pos])
    (by norm_num : (0 : ℝ) < 1 / 20) hδ₀_le_R D.hZ_ne D.hσ_d0_ne hF_diff hwB_diff
    (fun s hs => (hwB_props s hs).2.1) (fun s hs => (hwB_props s hs).2.2.1)
    hno_zero_cl ℳ hℳ_ne0 ρ_m hρm_pos hshield
    D.hw₀_diff D.hw₀_0 D.hw₀_d0 D.hw₀_re hloc_B hloc_eq hη_lt_half
  obtain ⟨_, _, hu₁_cont, hu₂_cont, hdisj, hu₁_le, hacf_lo⟩ := h65b
  refine ⟨_, _, hu₁_cont, hu₂_cont,
    fun s => by dsimp only; split_ifs; exact le_max_right _ _; exact le_rfl,
    hdisj, hu₁_le, fun _ => rfl, ?_⟩
  -- Combine `1 - η_V ≥ 1 - 2 * 10⁻³ (k/N)` with `‖Z‖^2 / ‖σ'(0)‖^2 ≥ 1 + 1.99 (k/N)` → `≥ 1 + 1.98 (k/N)`!
  set η_V : ℝ := ∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
  set x : ℝ := (D.S.k : ℝ) / (D.S.N : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hN_pos
  have hprod_ge : 1 + (198 / 100 : ℝ) * x ≤ (1 - η_V) * (‖D.Z‖ ^ 2 / ‖deriv (sigmaCoord D.S.α) 0‖ ^ 2) := by
    have h1 : 1 - 2 * (10 : ℝ)⁻¹ ^ 3 * x ≤ 1 - η_V := by linarith only [hη_bound]
    have h2 : 1 + (199 / 100 : ℝ) * x ≤ ‖D.Z‖ ^ 2 / ‖deriv (sigmaCoord D.S.α) 0‖ ^ 2 := D.hZ_ratio_sq
    have h1_nn : 0 ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 3 * x := by
      have hc : 2 * (10 : ℝ)⁻¹ ^ 3 * (2 * (10 : ℝ)⁻¹ ^ 40) ≤ 1 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hkN_le (show (0 : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 3 by norm_num)
      linarith only [hm, hc]
    have hmul : (1 - 2 * (10 : ℝ)⁻¹ ^ 3 * x) * (1 + (199 / 100 : ℝ) * x) ≤
        (1 - η_V) * (‖D.Z‖ ^ 2 / ‖deriv (sigmaCoord D.S.α) 0‖ ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by linarith only [h1, h1_nn])
    have hx_le1 : x ≤ 1 := hkN_le.trans (by norm_num)
    have hquad : 1 + (198 / 100 : ℝ) * x ≤ (1 - 2 * (10 : ℝ)⁻¹ ^ 3 * x) * (1 + (199 / 100 : ℝ) * x) := by
      nlinarith only [hx_pos, hx_le1]
    exact hquad.trans hmul
  have hpiR2_nn : 0 ≤ Real.pi * R ^ 2 := by positivity
  calc Real.pi * R ^ 2 * (1 + (198 / 100 : ℝ) * x)
      ≤ Real.pi * R ^ 2 * ((1 - η_V) * (‖D.Z‖ ^ 2 / ‖deriv (sigmaCoord D.S.α) 0‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_ge hpiR2_nn
    _ = Real.pi * R ^ 2 * (1 - η_V) * (‖D.Z‖ ^ 2 / ‖deriv (sigmaCoord D.S.α) 0‖ ^ 2) := by ring
    _ ≤ _ := hacf_lo

end DualSmale.Sec6
end section

