import Mathlib
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges

open Complex Real Set Filter MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical

/-! ### Section 1: Reduction from GRH to RH and zero-set symmetry -/

lemma rh_from_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  intro s h0 h1 hz
  exact hGRH 1 (1 : DirichletCharacter ℂ 1) s h0 h1
    (by simpa [DirichletCharacter.LFunction_modOne_eq] using hz)

lemma hasDerivAt_conj_comp {g : ℂ → ℂ} {z d : ℂ}
    (hg : HasDerivAt g d ((starRingEnd ℂ) z)) :
    HasDerivAt (fun w : ℂ => (starRingEnd ℂ) (g ((starRingEnd ℂ) w))) ((starRingEnd ℂ) d) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hcont : ContinuousAt (starRingEnd ℂ) (0 : ℂ) := Complex.continuous_conj.continuousAt
  have hmaps : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (map_ne_zero (starRingEnd ℂ)).mpr ht
  have h1 : Tendsto (fun t : ℂ =>
      (starRingEnd ℂ) (((starRingEnd ℂ) t)⁻¹ •
        (g ((starRingEnd ℂ) z + (starRingEnd ℂ) t) - g ((starRingEnd ℂ) z))))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((starRingEnd ℂ) d)) :=
    (Complex.continuous_conj.continuousAt.tendsto).comp (hg.comp hmaps)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]

lemma analyticAt_conj_comp {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g ((starRingEnd ℂ) z)) :
    AnalyticAt ℂ (fun w : ℂ => (starRingEnd ℂ) (g ((starRingEnd ℂ) w))) z := by
  obtain ⟨r, hr, hdiff⟩ : ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ g (Metric.ball ((starRingEnd ℂ) z) r) := by
    have hmem : {w : ℂ | AnalyticAt ℂ g w} ∈ 𝓝 ((starRingEnd ℂ) z) := hg.eventually_analyticAt
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨r, hr, fun w hw => (hsub hw).differentiableAt.differentiableWithinAt⟩
  have hdiff' : DifferentiableOn ℂ (fun w : ℂ => (starRingEnd ℂ) (g ((starRingEnd ℂ) w)))
      (Metric.ball z r) := by
    intro w hw
    have hw' : (starRingEnd ℂ) w ∈ Metric.ball ((starRingEnd ℂ) z) r := by
      simpa [Metric.mem_ball, dist_eq_norm, ← map_sub] using hw
    have hda : DifferentiableAt ℂ g ((starRingEnd ℂ) w) :=
      (hdiff _ hw').differentiableAt (Metric.isOpen_ball.mem_nhds hw')
    exact (hasDerivAt_conj_comp hda.hasDerivAt).differentiableAt.differentiableWithinAt
  exact hdiff'.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

lemma analyticAt_riemannZeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma analyticOrderAt_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta ((starRingEnd ℂ) s) = analyticOrderAt riemannZeta s := by
  have hcs : (starRingEnd ℂ) s ≠ 1 := by
    intro h; apply hs; simpa using congrArg (starRingEnd ℂ) h
  have hAs := analyticAt_riemannZeta hs
  have hAcs := analyticAt_riemannZeta hcs
  have hmaps : Tendsto (starRingEnd ℂ) (𝓝 ((starRingEnd ℂ) s)) (𝓝 s) := by
    simpa [Complex.conj_conj] using
      (Complex.continuous_conj.continuousAt (x := (starRingEnd ℂ) s)).tendsto
  cases hord : analyticOrderAt riemannZeta s with
  | top =>
    rw [analyticOrderAt_eq_top] at hord ⊢
    filter_upwards [hmaps.eventually hord] with w hw
    have hzw : riemannZeta w = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) w)) := by
      rw [riemannZeta_conj, Complex.conj_conj]
    rw [hzw, hw, RingHom.map_zero]
  | coe n =>
    rw [hAs.analyticOrderAt_eq_natCast] at hord
    rw [hAcs.analyticOrderAt_eq_natCast]
    obtain ⟨g, hgA, hgnz, hgev⟩ := hord
    refine ⟨fun w => (starRingEnd ℂ) (g ((starRingEnd ℂ) w)), ?_, ?_, ?_⟩
    · exact analyticAt_conj_comp (by simpa using hgA)
    · simpa using (map_ne_zero (starRingEnd ℂ)).mpr hgnz
    · filter_upwards [hmaps.eventually hgev] with w hw
      have hzw : riemannZeta w = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) w)) := by
        rw [riemannZeta_conj, Complex.conj_conj]
      rw [hzw, hw]
      simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

lemma analyticOrderNatAt_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt riemannZeta ((starRingEnd ℂ) s) = analyticOrderNatAt riemannZeta s := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_riemannZeta_conj hs]

/-! ### Section 2: Zero finsets and counting bounds from ZetaZeroCountExplicit -/

noncomputable def Zfull (T : ℝ) : Finset ℂ :=
  if hT : 3 ≤ T then
    Classical.choose (Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 T (by norm_num) hT)
  else ∅

lemma mem_Zfull_iff {T : ℝ} (hT : 3 ≤ T) (s : ℂ) :
    s ∈ Zfull T ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0 := by
  unfold Zfull
  rw [dite_eq_left_of_eq_true (eq_true hT)]
  exact (Classical.choose_spec
    (Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 T (by norm_num) hT)).1 s

lemma explicit_psi1_bound {x T : ℝ} (hx : 2 ≤ x) (hT : 3 ≤ T) :
    ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * Λ n : ℝ) : ℂ) -
      (((x ^ 2 / 2 : ℝ) : ℂ) -
        ∑ ρ ∈ Zfull T, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤
      2 * x ^ 2 * (Real.log T + 5) / T + 4 * x := by
  obtain ⟨Z, hZ, hbd⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x T hx hT
  have hEq : Z = Zfull T := by
    ext s
    rw [hZ s, mem_Zfull_iff hT s]
  simpa only [hEq] using hbd

noncomputable def Zpos (T : ℝ) : Finset ℂ :=
  (Zfull T).filter (fun s => 0 < s.im)

lemma mem_Zpos_iff {T : ℝ} (hT : 3 ≤ T) (s : ℂ) :
    s ∈ Zpos T ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0 := by
  simp only [Zpos, Finset.mem_filter, mem_Zfull_iff hT]
  constructor
  · rintro ⟨⟨h0, h1, habs, hz⟩, him⟩
    exact ⟨h0, h1, him, (abs_of_pos him) ▸ habs, hz⟩
  · rintro ⟨h0, h1, him, hle, hz⟩
    exact ⟨⟨h0, h1, by rwa [abs_of_pos him], hz⟩, him⟩

noncomputable def zeroCount (T : ℝ) : ℝ :=
  ((∑ ρ ∈ Zpos T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)

lemma zeroCount_eq_sum (T : ℝ) :
    zeroCount T = ∑ ρ ∈ Zpos T, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  unfold zeroCount
  push_cast
  rfl

lemma zeroCount_approx {T : ℝ} (hT : 3 ≤ T) :
    |zeroCount T - ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
      0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZ, hbd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hEq : Z = Zpos T := by
    ext s
    rw [hZ s, mem_Zpos_iff hT s]
  simpa only [zeroCount, hEq] using hbd

lemma zeroCount_upper {T : ℝ} (hT : 3 ≤ T) :
    zeroCount T ≤ (1 / 4 : ℝ) * T * Real.log T + 6 := by
  have h := (abs_sub_le_iff.mp (zeroCount_approx hT)).1
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hdenom : (1 : ℝ) < 2 * Real.pi * Real.exp 1 := by nlinarith
  have hlog_le : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log T := by
    apply Real.log_le_log (by positivity)
    exact div_le_self (by linarith) hdenom.le
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hinv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div h2pi_pos (by norm_num)]
    linarith
  have hmain : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      (1 / 6 : ℝ) * T * Real.log T := by
    calc (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))
        ≤ (T / (2 * Real.pi)) * Real.log T :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (1 / (2 * Real.pi)) * (T * Real.log T) := by ring
      _ ≤ (1 / 6 : ℝ) * (T * Real.log T) :=
          mul_le_mul_of_nonneg_right hinv_pi (by positivity)
      _ = (1 / 6 : ℝ) * T * Real.log T := by ring
  have herr : 0.2 * Real.log T ≤ (1 / 12 : ℝ) * T * Real.log T := by
    have h1 : (0.2 : ℝ) ≤ (1 / 12 : ℝ) * T := by linarith
    calc 0.2 * Real.log T ≤ ((1 / 12 : ℝ) * T) * Real.log T :=
          mul_le_mul_of_nonneg_right h1 hlog_nn
      _ = (1 / 12 : ℝ) * T * Real.log T := by ring
  linarith

lemma zeroCount_three_le : zeroCount 3 ≤ 8 := by
  have h := zeroCount_upper (T := 3) (by norm_num)
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  linarith

lemma zeroCount_lower_sub_three {V : ℝ} (hV : 1000 ≤ V) :
    (1 / 20 : ℝ) * V * Real.log V ≤ zeroCount V - zeroCount 3 := by
  have hT : (3 : ℝ) ≤ V := by linarith
  have h := (abs_sub_le_iff.mp (zeroCount_approx hT)).2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h2pi_lt : 2 * Real.pi < 6.3 := by linarith
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2pie_lt : 2 * Real.pi * Real.exp 1 < 19 := by
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have he3_gt : (19 : ℝ) < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
  have hlog_const : Real.log (2 * Real.pi * Real.exp 1) < 3 := by
    calc Real.log (2 * Real.pi * Real.exp 1) < Real.log (Real.exp 3) :=
          Real.log_lt_log (by positivity) (h2pie_lt.trans he3_gt)
      _ = 3 := Real.log_exp 3
  have hlogV_ge : (6 : ℝ) ≤ Real.log V := by
    have he6 : Real.exp 6 ≤ 1000 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 6 = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h272 : (2.72 : ℝ) ^ 6 ≤ 1000 := by norm_num
      calc Real.exp 6 = (Real.exp 1) ^ 6 := hpow
        _ ≤ (2.72 : ℝ) ^ 6 := by gcongr
        _ ≤ 1000 := h272
    calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
      _ ≤ Real.log V := Real.log_le_log (Real.exp_pos _) (he6.trans hV)
  have hlog_div : Real.log (V / (2 * Real.pi * Real.exp 1)) ≥ (1 / 2 : ℝ) * Real.log V := by
    rw [Real.log_div (by linarith) (by positivity)]
    linarith
  have hinv_pi : (1 / 7 : ℝ) ≤ 1 / (2 * Real.pi) := by
    rw [one_div_le_one_div (by norm_num) (by positivity)]
    linarith
  have hmain : (1 / 14 : ℝ) * V * Real.log V ≤
      (V / (2 * Real.pi)) * Real.log (V / (2 * Real.pi * Real.exp 1)) := by
    calc (1 / 14 : ℝ) * V * Real.log V
        = (1 / 7 : ℝ) * V * ((1 / 2 : ℝ) * Real.log V) := by ring
      _ ≤ (1 / (2 * Real.pi)) * V * ((1 / 2 : ℝ) * Real.log V) := by gcongr
      _ ≤ (1 / (2 * Real.pi)) * V * Real.log (V / (2 * Real.pi * Real.exp 1)) := by gcongr
      _ = (V / (2 * Real.pi)) * Real.log (V / (2 * Real.pi * Real.exp 1)) := by ring
  have hsmall : 0.2 * Real.log V + 5 + zeroCount 3 ≤ (1 / 50 : ℝ) * V * Real.log V := by
    have h3 := zeroCount_three_le
    nlinarith
  have hVL : 0 ≤ V * Real.log V := by nlinarith
  linarith

lemma zeroCount_two_mul_le_three {R : ℝ} (hR : 3 ≤ R) :
    zeroCount (2 * R) ≤ 3 * R * Real.log (2 * R) := by
  have h := zeroCount_upper (T := 2 * R) (by linarith)
  have hlog : (1 : ℝ) ≤ Real.log (2 * R) := by
    have he : Real.exp 1 ≤ 2 * R := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R) := Real.log_le_log (Real.exp_pos 1) he
  nlinarith

lemma zeroCount_two_mul_le_three_fifths {R : ℝ} (hR : 1000 ≤ R) :
    zeroCount (2 * R) ≤ (3 / 5 : ℝ) * R * Real.log (2 * R) := by
  have h := zeroCount_upper (T := 2 * R) (by linarith)
  have hlog : (1 : ℝ) ≤ Real.log (2 * R) := by
    have he : Real.exp 1 ≤ 2 * R := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R) := Real.log_le_log (Real.exp_pos 1) he
  nlinarith

lemma card_Zpos_le_zeroCount {T : ℝ} (hT : 3 ≤ T) :
    ((Zpos T).card : ℝ) ≤ zeroCount T := by
  rw [zeroCount_eq_sum]
  have hcard : ((Zpos T).card : ℝ) = ∑ _ρ ∈ Zpos T, (1 : ℝ) := by simp
  rw [hcard]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hmem := (mem_Zpos_iff hT ρ).mp hρ
  have hne1 : ρ ≠ 1 := by
    intro heq; rw [heq] at hmem; norm_num at hmem
  have hA := analyticAt_riemannZeta hne1
  have hpos : 0 < analyticOrderNatAt riemannZeta ρ := by
    by_contra h0
    push Not at h0
    have h0' : analyticOrderNatAt riemannZeta ρ = 0 := Nat.eq_zero_of_le_zero h0
    unfold analyticOrderNatAt at h0'
    cases hord : analyticOrderAt riemannZeta ρ with
    | top =>
      have hev := (analyticOrderAt_eq_top (f := riemannZeta) (z₀ := ρ)).mp hord
      have hconn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
        (isConnected_compl_singleton_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
      have hAnOn : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := fun z hz =>
        analyticAt_riemannZeta hz
      have hEq0 := hAnOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hne1 hev
      have h2 : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
      exact riemannZeta_ne_zero_of_one_lt_re (s := 2) (by norm_num) (hEq0 h2)
    | coe n =>
      rw [hord] at h0'
      simp only [ENat.toNat_natCast] at h0'
      subst h0'
      have hne0 := (hA.analyticOrderAt_eq_zero).mp hord
      exact hne0 hmem.2.2.2.2
  exact_mod_cast hpos

/-! ### Section 3: Elementary dyadic summation bounds on zeta zeros -/

lemma geom_sum_inv_four_le (L : ℕ) :
    ∑ k ∈ Finset.range L, ((1 / 4 : ℝ) ^ k) ≤ 4 / 3 := by
  rw [geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) L]
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ L := by positivity
  rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]
  linarith

lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

lemma geom_sum_inv_two_le (L : ℕ) :
    ∑ k ∈ Finset.range L, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  linarith

lemma geom_sum_succ_inv_four_le (L : ℕ) :
    ∑ k ∈ Finset.range L, (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) ≤ 2 := by
  calc ∑ k ∈ Finset.range L, (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k)
      ≤ ∑ k ∈ Finset.range L, ((1 / 2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_succ_le_two_pow k
        calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k
            ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by gcongr
          _ = (2 * (1 / 4 : ℝ)) ^ k := (mul_pow _ _ _).symm
          _ = (1 / 2 : ℝ) ^ k := by norm_num
    _ ≤ 2 := geom_sum_inv_two_le L

lemma geom_sum_succ_inv_two_le (L : ℕ) :
    ∑ k ∈ Finset.range L, (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) ≤ 4 := by
  suffices h : ∑ k ∈ Finset.range L, (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) =
      4 - (2 * (L : ℝ) + 4) * (1 / 2 : ℝ) ^ L by
    rw [h]
    have hnn : 0 ≤ (2 * (L : ℝ) + 4) * (1 / 2 : ℝ) ^ L := by positivity
    linarith
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    ring

lemma dyadic_shell_sum_le {R0 T : ℝ} {p : ℕ} (hR0 : 3 ≤ R0) (hT : R0 ≤ T)
    (L : ℕ) (hL : T ≤ (2 : ℝ) ^ L * R0) :
    ∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ p ≤
      ∑ k ∈ Finset.range L, zeroCount ((2 : ℝ) ^ (k + 1) * R0) / ((2 : ℝ) ^ k * R0) ^ p := by
  let S := (Zpos T).filter (fun ρ => R0 < ρ.im)
  let shell (k : ℕ) : Finset ℂ :=
    S.filter (fun ρ => (2 : ℝ) ^ k * R0 < ρ.im ∧ ρ.im ≤ (2 : ℝ) ^ (k + 1) * R0)
  have hcover : S ⊆ (Finset.range L).biUnion shell := by
    intro ρ hρ
    rw [Finset.mem_biUnion]
    have hρS := Finset.mem_filter.mp hρ
    have hmem := (mem_Zpos_iff (hR0.trans hT) ρ).mp hρS.1
    have hgt : R0 < ρ.im := hρS.2
    have hle : ρ.im ≤ (2 : ℝ) ^ L * R0 := hmem.2.2.2.1.trans hL
    have hex : ∃ k : ℕ, k < L ∧ (2 : ℝ) ^ k * R0 < ρ.im ∧ ρ.im ≤ (2 : ℝ) ^ (k + 1) * R0 := by
      have hex' : ∃ m : ℕ, ρ.im ≤ (2 : ℝ) ^ m * R0 := ⟨L, hle⟩
      let m := Nat.find hex'
      have hm_le : ρ.im ≤ (2 : ℝ) ^ m * R0 := Nat.find_spec hex'
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0] at hm_le
        simp only [pow_zero, one_mul] at hm_le
        linarith
      have hm_lt : m - 1 < L := by
        have hm_le_L : m ≤ L := Nat.find_min' hex' hle
        omega
      have hprev : ¬ (ρ.im ≤ (2 : ℝ) ^ (m - 1) * R0) :=
        Nat.find_min hex' (by omega)
      refine ⟨m - 1, hm_lt, lt_of_not_ge hprev, ?_⟩
      rwa [show m - 1 + 1 = m by omega]
    obtain ⟨k, hkL, h1, h2⟩ := hex
    exact ⟨k, Finset.mem_range.mpr hkL, Finset.mem_filter.mpr ⟨hρ, h1, h2⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ) shell := by
    intro i _ j _ hij
    change Disjoint (shell i) (shell j)
    rw [Finset.disjoint_left]
    intro ρ hρi hρj
    have hi := (Finset.mem_filter.mp hρi).2
    have hj := (Finset.mem_filter.mp hρj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt
      nlinarith
  have hsub_all : (Finset.range L).biUnion shell ⊆ S := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxk).1
  calc ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ p
      ≤ ∑ ρ ∈ (Finset.range L).biUnion shell,
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hcover fun ρ hρ _ => ?_
        have him := (Finset.mem_filter.mp (hsub_all hρ)).2
        have him0 : 0 < ρ.im := by linarith
        positivity
    _ = ∑ k ∈ Finset.range L, ∑ ρ ∈ shell k,
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ p :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range L, zeroCount ((2 : ℝ) ^ (k + 1) * R0) / ((2 : ℝ) ^ k * R0) ^ p := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hRk : (3 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * R0 := by
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        have hsub : shell k ⊆ Zpos ((2 : ℝ) ^ (k + 1) * R0) := by
          intro ρ hρ
          have h1 := Finset.mem_filter.mp hρ
          have h2 := (mem_Zpos_iff (hR0.trans hT) ρ).mp (Finset.mem_filter.mp h1.1).1
          rw [mem_Zpos_iff hRk]
          exact ⟨h2.1, h2.2.1, h2.2.2.1, h1.2.2, h2.2.2.2.2⟩
        calc ∑ ρ ∈ shell k, (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ p
            ≤ ∑ ρ ∈ shell k,
                (analyticOrderNatAt riemannZeta ρ : ℝ) / ((2 : ℝ) ^ k * R0) ^ p := by
              refine Finset.sum_le_sum fun ρ hρ => ?_
              have h1 : (2 : ℝ) ^ k * R0 < ρ.im := (Finset.mem_filter.mp hρ).2.1
              have hpos : 0 < (2 : ℝ) ^ k * R0 := by positivity
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                (pow_pos hpos p) (pow_le_pow_left₀ hpos.le h1.le p)
          _ = (∑ ρ ∈ shell k, (analyticOrderNatAt riemannZeta ρ : ℝ)) /
                ((2 : ℝ) ^ k * R0) ^ p := (Finset.sum_div _ _ _).symm
          _ ≤ (∑ ρ ∈ Zpos ((2 : ℝ) ^ (k + 1) * R0),
                (analyticOrderNatAt riemannZeta ρ : ℝ)) / ((2 : ℝ) ^ k * R0) ^ p := by
              exact div_le_div_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
                (by positivity)
          _ = zeroCount ((2 : ℝ) ^ (k + 1) * R0) / ((2 : ℝ) ^ k * R0) ^ p := by
              rw [zeroCount_eq_sum]

lemma exists_pow_two_mul_ge {R0 T : ℝ} (hR0 : 0 < R0) :
    ∃ L : ℕ, T ≤ (2 : ℝ) ^ L * R0 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (T / R0)
  refine ⟨L, ?_⟩
  have h1 : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    have := nat_succ_le_two_pow L
    exact_mod_cast (by omega : L ≤ 2 ^ L)
  have h2 : T / R0 ≤ (2 : ℝ) ^ L := le_trans hL.le h1
  exact (div_le_iff₀ hR0).mp h2

lemma sum_inv_sq_le_twelve {T : ℝ} (hT : 3 ≤ T) :
    ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 2 ≤ 12 := by
  obtain ⟨L, hL⟩ := exists_pow_two_mul_ge (R0 := (3 : ℝ)) (T := T) (by norm_num)
  calc ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 2
      ≤ ∑ k ∈ Finset.range L, zeroCount ((2 : ℝ) ^ (k + 1) * 3) / ((2 : ℝ) ^ k * 3) ^ 2 :=
        dyadic_shell_sum_le (by norm_num) hT L hL
    _ ≤ ∑ k ∈ Finset.range L,
          (Real.log 6 * (1 / 2 : ℝ) ^ k + Real.log 2 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hRk : (3 : ℝ) ≤ (2 : ℝ) ^ k * 3 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        have hN := zeroCount_two_mul_le_three hRk
        rw [show 2 * ((2 : ℝ) ^ k * 3) = (2 : ℝ) ^ (k + 1) * 3 by rw [pow_succ]; ring] at hN
        have hlog : Real.log ((2 : ℝ) ^ (k + 1) * 3) =
            Real.log 6 + (k : ℝ) * Real.log 2 := by
          rw [show (2 : ℝ) ^ (k + 1) * 3 = 6 * (2 : ℝ) ^ k by rw [pow_succ]; ring]
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc zeroCount ((2 : ℝ) ^ (k + 1) * 3) / ((2 : ℝ) ^ k * 3) ^ 2
            ≤ (3 * ((2 : ℝ) ^ k * 3) * Real.log ((2 : ℝ) ^ (k + 1) * 3)) /
                ((2 : ℝ) ^ k * 3) ^ 2 := by gcongr
          _ = Real.log ((2 : ℝ) ^ (k + 1) * 3) * (1 / 2 : ℝ) ^ k := by
              rw [one_div, inv_pow]; field_simp
          _ = Real.log 6 * (1 / 2 : ℝ) ^ k + Real.log 2 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
              rw [hlog]; ring
          _ ≤ Real.log 6 * (1 / 2 : ℝ) ^ k +
                Real.log 2 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
              have h1 : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
                gcongr; linarith
              gcongr
    _ = Real.log 6 * (∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k) +
          Real.log 2 * (∑ k ∈ Finset.range L, (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ Real.log 6 * 2 + Real.log 2 * 4 := by
        have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        gcongr
        · exact geom_sum_inv_two_le L
        · exact geom_sum_succ_inv_two_le L
    _ ≤ 12 := by
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog6 : Real.log 6 ≤ 2 := by
          have he2 : (6 : ℝ) ≤ Real.exp 2 := by
            have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [h2]; nlinarith
          calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) he2
            _ = 2 := Real.log_exp 2
        linarith

lemma sum_inv_cube_tail_le {R0 T : ℝ} (hR0 : 1000 ≤ R0) (hT : R0 ≤ T) :
    ∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 3 ≤
      2 * Real.log R0 / R0 ^ 2 := by
  obtain ⟨L, hL⟩ := exists_pow_two_mul_ge (R0 := R0) (T := T) (by linarith)
  have hlogR0_ge : (2 : ℝ) * Real.log 2 ≤ Real.log R0 := by
    have h2 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h2]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlogR0_nn : 0 ≤ Real.log R0 := Real.log_nonneg (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 3
      ≤ ∑ k ∈ Finset.range L, zeroCount ((2 : ℝ) ^ (k + 1) * R0) / ((2 : ℝ) ^ k * R0) ^ 3 :=
        dyadic_shell_sum_le (by linarith) hT L hL
    _ ≤ ∑ k ∈ Finset.range L,
          ((3 / 5 : ℝ) / R0 ^ 2) *
            (Real.log R0 * (1 / 4 : ℝ) ^ k + Real.log 2 * (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hRk : (1000 : ℝ) ≤ (2 : ℝ) ^ k * R0 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        have hN := zeroCount_two_mul_le_three_fifths hRk
        rw [show 2 * ((2 : ℝ) ^ k * R0) = (2 : ℝ) ^ (k + 1) * R0 by rw [pow_succ]; ring] at hN
        have hlog : Real.log ((2 : ℝ) ^ (k + 1) * R0) =
            Real.log R0 + ((k : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
          push_cast; ring
        have h4eq : (1 / 4 : ℝ) ^ k = 1 / ((2 : ℝ) ^ k) ^ 2 := by
          rw [one_div, one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
            mul_comm, pow_mul]
        calc zeroCount ((2 : ℝ) ^ (k + 1) * R0) / ((2 : ℝ) ^ k * R0) ^ 3
            ≤ ((3 / 5 : ℝ) * ((2 : ℝ) ^ k * R0) * Real.log ((2 : ℝ) ^ (k + 1) * R0)) /
                ((2 : ℝ) ^ k * R0) ^ 3 := by gcongr
          _ = ((3 / 5 : ℝ) / R0 ^ 2) * (Real.log ((2 : ℝ) ^ (k + 1) * R0) * (1 / 4 : ℝ) ^ k) := by
              rw [h4eq]; field_simp
          _ = ((3 / 5 : ℝ) / R0 ^ 2) *
                (Real.log R0 * (1 / 4 : ℝ) ^ k +
                  Real.log 2 * (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k)) := by
              rw [hlog]; ring
    _ = ((3 / 5 : ℝ) / R0 ^ 2) *
          (Real.log R0 * (∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k) +
            Real.log 2 * (∑ k ∈ Finset.range L, (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((3 / 5 : ℝ) / R0 ^ 2) * (Real.log R0 * (4 / 3) + Real.log 2 * 2) := by
        gcongr
        · exact geom_sum_inv_four_le L
        · exact geom_sum_succ_inv_four_le L
    _ ≤ 2 * Real.log R0 / R0 ^ 2 := by
        have hbr : Real.log R0 * (4 / 3) + Real.log 2 * 2 ≤ (7 / 3 : ℝ) * Real.log R0 := by
          linarith
        have hpos : 0 ≤ (3 / 5 : ℝ) / R0 ^ 2 := by positivity
        calc ((3 / 5 : ℝ) / R0 ^ 2) * (Real.log R0 * (4 / 3) + Real.log 2 * 2)
            ≤ ((3 / 5 : ℝ) / R0 ^ 2) * ((7 / 3 : ℝ) * Real.log R0) :=
              mul_le_mul_of_nonneg_left hbr hpos
          _ = (7 / 5 : ℝ) * Real.log R0 / R0 ^ 2 := by ring
          _ ≤ 2 * Real.log R0 / R0 ^ 2 := by gcongr; norm_num

lemma sum_inv_mid_le {R0 : ℝ} (hR0 : 1000 ≤ R0) :
    ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ≤
      12 * (Real.log R0) ^ 2 := by
  let L : ℕ := Nat.ceil (Real.log R0 / Real.log 2) + 1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogR0_nn : 0 ≤ Real.log R0 := Real.log_nonneg (by linarith)
  have hdiv_nn : 0 ≤ Real.log R0 / Real.log 2 := div_nonneg hlogR0_nn hlog2_pos.le
  have hL_ge : R0 ≤ (2 : ℝ) ^ L * 3 := by
    have hceil : Real.log R0 / Real.log 2 ≤ (L : ℝ) := by
      dsimp [L]
      push_cast
      linarith [Nat.le_ceil (Real.log R0 / Real.log 2)]
    have hmul : Real.log R0 ≤ (L : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hceil
    have hpow : R0 ≤ (2 : ℝ) ^ L := by
      calc R0 = Real.exp (Real.log R0) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((L : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
        _ = (2 : ℝ) ^ L := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    linarith
  have hL_le : (L : ℝ) ≤ 2 * Real.log R0 := by
    have hceil : (Nat.ceil (Real.log R0 / Real.log 2) : ℝ) ≤ Real.log R0 / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one hdiv_nn).le
    have hlogR0_ge : (6 : ℝ) ≤ Real.log R0 := by
      have he6 : Real.exp 6 ≤ 1000 := by
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have hpow : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        have h272 : (2.72 : ℝ) ^ 6 ≤ 1000 := by norm_num
        calc Real.exp 6 = (Real.exp 1) ^ 6 := hpow
          _ ≤ (2.72 : ℝ) ^ 6 := by gcongr
          _ ≤ 1000 := h272
      calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
        _ ≤ Real.log R0 := Real.log_le_log (Real.exp_pos 6) (he6.trans hR0)
    have hdiv : Real.log R0 / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log R0 := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    dsimp [L]
    push_cast
    linarith
  have hL_pow_le : (2 : ℝ) ^ L * 3 ≤ 12 * R0 := by
    have hceil : (Nat.ceil (Real.log R0 / Real.log 2) : ℝ) < Real.log R0 / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hdiv_nn
    have hL_lt : (L : ℝ) < Real.log R0 / Real.log 2 + 2 := by
      dsimp [L]; push_cast; linarith
    have hmul : (L : ℝ) * Real.log 2 ≤ Real.log R0 + 2 * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hL_lt.le hlog2_pos.le
      rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at this
      exact this
    have hpow : (2 : ℝ) ^ L ≤ 4 * R0 := by
      calc (2 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 2) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp (Real.log R0 + 2 * Real.log 2) := Real.exp_le_exp.mpr hmul
        _ = Real.exp (Real.log R0) * Real.exp (2 * Real.log 2) := Real.exp_add _ _
        _ = R0 * (2 : ℝ) ^ 2 := by
            rw [Real.exp_log (by linarith), show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by
              rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
        _ = 4 * R0 := by ring
    linarith
  have hlog12_le : Real.log (12 * R0) ≤ 2 * Real.log R0 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h12 : Real.log 12 ≤ Real.log R0 := Real.log_le_log (by norm_num) (by linarith)
    linarith
  calc ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im
      = ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 1 := by simp
    _ ≤ ∑ k ∈ Finset.range L, zeroCount ((2 : ℝ) ^ (k + 1) * 3) / ((2 : ℝ) ^ k * 3) ^ 1 :=
        dyadic_shell_sum_le (by norm_num) (by linarith) L hL_ge
    _ ≤ ∑ _k ∈ Finset.range L, (6 * Real.log R0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkL : k + 1 ≤ L := Finset.mem_range.mp hk
        have hRk : (3 : ℝ) ≤ (2 : ℝ) ^ k * 3 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        have hN := zeroCount_two_mul_le_three hRk
        rw [show 2 * ((2 : ℝ) ^ k * 3) = (2 : ℝ) ^ (k + 1) * 3 by rw [pow_succ]; ring] at hN
        have hle12 : (2 : ℝ) ^ (k + 1) * 3 ≤ 12 * R0 := by
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ L :=
            pow_le_pow_right₀ (by norm_num) hkL
          linarith
        have hlog_le : Real.log ((2 : ℝ) ^ (k + 1) * 3) ≤ 2 * Real.log R0 :=
          (Real.log_le_log (by positivity) hle12).trans hlog12_le
        rw [pow_one]
        calc zeroCount ((2 : ℝ) ^ (k + 1) * 3) / ((2 : ℝ) ^ k * 3)
            ≤ (3 * ((2 : ℝ) ^ k * 3) * Real.log ((2 : ℝ) ^ (k + 1) * 3)) /
                ((2 : ℝ) ^ k * 3) := by gcongr
          _ = 3 * Real.log ((2 : ℝ) ^ (k + 1) * 3) := by field_simp
          _ ≤ 3 * (2 * Real.log R0) := by gcongr
          _ = 6 * Real.log R0 := by ring
    _ = (L : ℝ) * (6 * Real.log R0) := by simp
    _ ≤ (2 * Real.log R0) * (6 * Real.log R0) := by gcongr
    _ = 12 * (Real.log R0) ^ 2 := by ring

/-! ### Section 4: Triangular hat kernel, Fourier transform, and sine lower bounds -/

noncomputable def hatFT (ξ : ℝ) : ℝ :=
  if ξ = 0 then 1 else 2 * (1 - Real.cos ξ) / ξ ^ 2

lemma hatFT_zero : hatFT 0 = 1 := by simp [hatFT]

lemma hatFT_neg (ξ : ℝ) : hatFT (-ξ) = hatFT ξ := by
  by_cases h : ξ = 0
  · simp [h]
  · simp [hatFT, h, Real.cos_neg]

lemma hatFT_nonneg (ξ : ℝ) : 0 ≤ hatFT ξ := by
  by_cases h : ξ = 0
  · simp [hatFT, h]
  · unfold hatFT
    rw [ite_eq_right h]
    have hcos : Real.cos ξ ≤ 1 := Real.cos_le_one ξ
    positivity

lemma hatFT_le_one (ξ : ℝ) : hatFT ξ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [hatFT, h]
  · unfold hatFT
    rw [ite_eq_right h]
    have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero h
    rw [div_le_one hsq]
    have hsin : 2 * (1 - Real.cos ξ) = 4 * (Real.sin (ξ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (ξ / 2)
      rw [show 2 * (ξ / 2) = ξ by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (ξ / 2)
      linarith
    rw [hsin]
    have habs : |Real.sin (ξ / 2)| ≤ |ξ / 2| := Real.abs_sin_le_abs
    have hsq' : (Real.sin (ξ / 2)) ^ 2 ≤ (ξ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (ξ / 2)), ← sq_abs (ξ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith

lemma hatFT_le_four_div_sq {ξ : ℝ} (hξ : ξ ≠ 0) : hatFT ξ ≤ 4 / ξ ^ 2 := by
  unfold hatFT
  rw [ite_eq_right hξ]
  have hcos : -1 ≤ Real.cos ξ := Real.neg_one_le_cos ξ
  have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  exact div_le_div_of_nonneg_right (by linarith) hsq.le

lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hcos : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let g (y : ℝ) : ℝ := Real.cos y - (1 - y ^ 2 / 2)
    have hgd : ∀ y : ℝ, HasDerivAt g (y - Real.sin y) y := by
      intro y
      have h1 := Real.hasDerivAt_cos y
      have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-y) y := by
        have hp : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1
          norm_num
        simpa using hp.const_sub (1 : ℝ)
      convert h1.sub h2 using 1
      ring
    have hmono : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun y => (hgd y).continuousAt).continuousOn
      · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hgd y).deriv]
        rw [interior_Ici] at hy
        linarith [Real.sin_le (le_of_lt hy)]
    have hg0 : g 0 = 0 := by simp [g]
    have := hmono (by simp : (0 : ℝ) ∈ Ici 0) (by simpa using hx) hx
    dsimp [g] at this hg0
    linarith
  let f (y : ℝ) : ℝ := Real.sin y - (y - y ^ 3 / 6)
  have hfd : ∀ y : ℝ, HasDerivAt f (Real.cos y - (1 - y ^ 2 / 2)) y := by
    intro y
    have h1 := Real.hasDerivAt_sin y
    have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - y ^ 2 / 2) y := by
      have hp : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 6 using 1
        norm_num; ring
      exact (hasDerivAt_id y).sub hp
    exact h1.sub h2
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun y => (hfd y).continuousAt).continuousOn
    · exact fun y _ => (hfd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hfd y).deriv]
      rw [interior_Ici] at hy
      linarith [hcos y (le_of_lt hy)]
  have hf0 : f 0 = 0 := by simp [f]
  have := hmono (by simp : (0 : ℝ) ∈ Ici 0) (by simpa using ht) ht
  dsimp [f] at this hf0
  linarith

lemma half_mul_le_sin {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.sin t := by
  have h := sin_ge_sub_cube ht0
  have hcube : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
  linarith

lemma half_le_hatFT {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    (1 / 2 : ℝ) ≤ hatFT ξ := by
  by_cases hξ : ξ = 0
  · simp [hatFT, hξ]; norm_num
  · unfold hatFT
    rw [ite_eq_right hξ]
    have hsin : 2 * (1 - Real.cos ξ) = 4 * (Real.sin (ξ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (ξ / 2)
      rw [show 2 * (ξ / 2) = ξ by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (ξ / 2)
      linarith
    rw [hsin]
    have hs := sin_ge_sub_cube (t := ξ / 2) (by linarith)
    have hcube : (ξ / 2) ^ 3 ≤ (1 / 4 : ℝ) * (ξ / 2) := by
      nlinarith [sq_nonneg (ξ / 2)]
    have hs' : (4 / 5 : ℝ) * (ξ / 2) ≤ Real.sin (ξ / 2) := by linarith
    have hsq : ((4 / 5 : ℝ) * (ξ / 2)) ^ 2 ≤ (Real.sin (ξ / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs' 2
    have hξsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
    rw [le_div_iff₀ hξsq]
    nlinarith

lemma hatFT_integral (ξ : ℝ) :
    (∫ s in (-1 : ℝ)..0, ((1 + s : ℝ) : ℂ) * Complex.exp ((s * ξ : ℝ) * I)) +
      (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * Complex.exp ((s * ξ : ℝ) * I)) =
    (hatFT ξ : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, hatFT_zero,
      Complex.ofReal_one]
    have h1 : (∫ s in (-1 : ℝ)..0, ((1 + s : ℝ) : ℂ)) =
        ((∫ s in (-1 : ℝ)..0, (1 + s : ℝ) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    have h2 : (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ)) =
        ((∫ s in (0 : ℝ)..1, (1 - s : ℝ) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [h1, h2]
    have i1 : ∫ s in (-1 : ℝ)..0, (1 + s : ℝ) = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (-1 : ℝ) 0, HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + s) s := by
        intro s _
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1; norm_num
        exact (hasDerivAt_id s).add hp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add continuous_id).intervalIntegrable _ _)]
      norm_num
    have i2 : ∫ s in (0 : ℝ)..1, (1 - s : ℝ) = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - s) s := by
        intro s _
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1; norm_num
        exact (hasDerivAt_id s).sub hp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      norm_num
    rw [i1, i2]
    push_cast
    ring
  · let z : ℂ := (ξ : ℂ) * I
    have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ) Complex.I_ne_zero
    have hexp_eq : ∀ s : ℝ, Complex.exp ((s * ξ : ℝ) * I) = Complex.exp ((s : ℂ) * z) := by
      intro s; dsimp [z]; push_cast; ring_nf
    simp_rw [hexp_eq]
    have hd1 : ∀ s ∈ uIcc (-1 : ℝ) 0,
        HasDerivAt (fun t : ℝ => (((1 + t : ℝ) : ℂ) / z - 1 / z ^ 2) * Complex.exp ((t : ℂ) * z))
          (((1 + s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * z)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hf1 : HasDerivAt (fun t : ℝ => (((1 + t : ℝ) : ℂ) / z - 1 / z ^ 2)) (1 / z) s := by
        have h1t : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) 1 s := by
          have he : (fun t : ℝ => ((1 + t : ℝ) : ℂ)) = (fun t : ℝ => (1 : ℂ) + (t : ℂ)) := by
            ext t; push_cast; rfl
          rw [he]
          simpa using hlin.const_add (1 : ℂ)
        have hdiv : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) / z) (1 / z) s := h1t.div_const z
        simpa using hdiv.sub_const (1 / z ^ 2)
      have hf2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z))
          (Complex.exp ((s : ℂ) * z) * z) s := by
        have htz : HasDerivAt (fun t : ℝ => (t : ℂ) * z) (1 * z) s := hlin.mul_const z
        simpa [one_mul] using htz.cexp
      convert hf1.mul hf2 using 1
      field_simp [hz]
      ring
    have hd2 : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (((1 - t : ℝ) : ℂ) / z + 1 / z ^ 2) * Complex.exp ((t : ℂ) * z))
          (((1 - s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * z)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hf1 : HasDerivAt (fun t : ℝ => (((1 - t : ℝ) : ℂ) / z + 1 / z ^ 2)) (-1 / z) s := by
        have h1t : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1) s := by
          have he : (fun t : ℝ => ((1 - t : ℝ) : ℂ)) = (fun t : ℝ => (1 : ℂ) - (t : ℂ)) := by
            ext t; push_cast; rfl
          rw [he]
          simpa using hlin.const_sub (1 : ℂ)
        have hdiv : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) / z) (-1 / z) s := h1t.div_const z
        simpa using hdiv.add_const (1 / z ^ 2)
      have hf2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z))
          (Complex.exp ((s : ℂ) * z) * z) s := by
        have htz : HasDerivAt (fun t : ℝ => (t : ℂ) * z) (1 * z) s := hlin.mul_const z
        simpa [one_mul] using htz.cexp
      convert hf1.mul hf2 using 1
      field_simp [hz]
      ring
    have hcont1 : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z) :=
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hcont2 : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hi1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcont1.intervalIntegrable _ _)
    have hi2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hcont2.intervalIntegrable _ _)
    rw [hi1, hi2]
    unfold hatFT
    rw [ite_eq_right hξ]
    have hcos : Complex.exp z + Complex.exp (-z) = 2 * (Real.cos ξ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      dsimp [z]
      ring_nf
    have hzsq : z ^ 2 = -((ξ : ℂ) ^ 2) := by
      dsimp [z]; rw [mul_pow, Complex.I_sq]; ring
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    push_cast
    simp only [zero_mul, Complex.exp_zero, mul_one, neg_mul, one_mul]
    have halg :
        (((1 + 0 : ℂ) / z - 1 / z ^ 2) - ((1 + -1 : ℂ) / z - 1 / z ^ 2) * Complex.exp (-z)) +
        (((1 - 1 : ℂ) / z + 1 / z ^ 2) * Complex.exp z - ((1 - 0 : ℂ) / z + 1 / z ^ 2)) =
        (Complex.exp z + Complex.exp (-z) - 2) / z ^ 2 := by
      field_simp [hz]
      ring
    rw [halg, hcos, hzsq]
    rw [Complex.ofReal_cos]
    field_simp [hξc]
    ring

/-! ### Section 5: Smooth weights wL, wR, IBP operator, and Chebyshev average avgE -/

noncomputable def wL (u h v : ℝ) : ℝ :=
  (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 + (v - u) / h)

noncomputable def wL' (u h v : ℝ) : ℝ :=
  (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 / h - (3 / 2 : ℝ) * (1 + (v - u) / h))

noncomputable def wR (u h v : ℝ) : ℝ :=
  (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 - (v - u) / h)

noncomputable def wR' (u h v : ℝ) : ℝ :=
  (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (-(1 / h) - (3 / 2 : ℝ) * (1 - (v - u) / h))

lemma hasDerivAt_wL (u h v : ℝ) : HasDerivAt (wL u h) (wL' u h v) v := by
  unfold wL wL'
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(3 / 2 : ℝ) * x))
      (Real.exp (-(3 / 2 : ℝ) * v) * -(3 / 2 : ℝ)) v := by
    simpa using ((hasDerivAt_id v).const_mul (-(3 / 2 : ℝ))).exp
  have h2 : HasDerivAt (fun x : ℝ => 1 + (x - u) / h) (1 / h) v := by
    simpa using (((hasDerivAt_id v).sub_const u).div_const h).const_add (1 : ℝ)
  convert ((h1.const_mul (1 / h)).mul h2) using 1
  ring

lemma hasDerivAt_wR (u h v : ℝ) : HasDerivAt (wR u h) (wR' u h v) v := by
  unfold wR wR'
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(3 / 2 : ℝ) * x))
      (Real.exp (-(3 / 2 : ℝ) * v) * -(3 / 2 : ℝ)) v := by
    simpa using ((hasDerivAt_id v).const_mul (-(3 / 2 : ℝ))).exp
  have h2 : HasDerivAt (fun x : ℝ => 1 - (x - u) / h) (-(1 / h)) v := by
    simpa using (((hasDerivAt_id v).sub_const u).div_const h).const_sub (1 : ℝ)
  convert ((h1.const_mul (1 / h)).mul h2) using 1
  ring

lemma wL_left (u : ℝ) {h : ℝ} (hh : h ≠ 0) : wL u h (u - h) = 0 := by
  unfold wL; field_simp [hh]; ring

lemma wR_right (u : ℝ) {h : ℝ} (hh : h ≠ 0) : wR u h (u + h) = 0 := by
  unfold wR; field_simp [hh]; ring

lemma wL_eq_wR_center (u h : ℝ) : wL u h u = wR u h u := by
  unfold wL wR; simp

lemma abs_wL'_le {u h v : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hv1 : u - h ≤ v) (hv2 : v ≤ u) :
    |wL' u h v| ≤ (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) := by
  unfold wL'
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hh0), abs_of_pos (Real.exp_pos _)]
  have hlin0 : 0 ≤ 1 + (v - u) / h := by
    have : -1 ≤ (v - u) / h := by rw [le_div_iff₀ hh0]; linarith
    linarith
  have hlin1 : 1 + (v - u) / h ≤ 1 := by
    have : (v - u) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh0.le
    linarith
  have habs : |1 / h - (3 / 2 : ℝ) * (1 + (v - u) / h)| ≤ 3 / h := by
    have h1h : (1 : ℝ) ≤ 1 / h := one_le_one_div hh0 hh1
    have h3h : 3 / h = 3 * (1 / h) := by ring
    rw [h3h, abs_le]
    constructor <;> linarith
  calc (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * |1 / h - (3 / 2 : ℝ) * (1 + (v - u) / h)|
      ≤ (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (3 / h) := by gcongr
    _ = (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) := by ring

lemma abs_wR'_le {u h v : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hv1 : u ≤ v) (hv2 : v ≤ u + h) :
    |wR' u h v| ≤ (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) := by
  unfold wR'
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hh0), abs_of_pos (Real.exp_pos _)]
  have hlin0 : 0 ≤ 1 - (v - u) / h := by
    have : (v - u) / h ≤ 1 := by rw [div_le_one hh0]; linarith
    linarith
  have hlin1 : 1 - (v - u) / h ≤ 1 := by
    have : 0 ≤ (v - u) / h := div_nonneg (by linarith) hh0.le
    linarith
  have habs : |-(1 / h) - (3 / 2 : ℝ) * (1 - (v - u) / h)| ≤ 3 / h := by
    have h1h : (1 : ℝ) ≤ 1 / h := one_le_one_div hh0 hh1
    have h3h : 3 / h = 3 * (1 / h) := by ring
    rw [h3h, abs_le]
    constructor <;> linarith
  calc (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * |-(1 / h) - (3 / 2 : ℝ) * (1 - (v - u) / h)|
      ≤ (1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (3 / h) := by gcongr
    _ = (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) := by ring

noncomputable def Lc (u h : ℝ) (F : ℝ → ℂ) : ℂ :=
  -((∫ v in (u - h)..u, F v * (wL' u h v : ℂ)) +
    (∫ v in u..(u + h), F v * (wR' u h v : ℂ)))

noncomputable def Lr (u h : ℝ) (F : ℝ → ℝ) : ℝ :=
  -((∫ v in (u - h)..u, F v * wL' u h v) +
    (∫ v in u..(u + h), F v * wR' u h v))

lemma Lc_ofReal (u h : ℝ) (F : ℝ → ℝ) :
    Lc u h (fun v => (F v : ℂ)) = (Lr u h F : ℂ) := by
  unfold Lc Lr
  have h1 : (∫ v in (u - h)..u, (F v : ℂ) * (wL' u h v : ℂ)) =
      ((∫ v in (u - h)..u, F v * wL' u h v : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_mul] using
      (intervalIntegral.integral_ofReal (a := u - h) (b := u) (f := fun v => F v * wL' u h v))
  have h2 : (∫ v in u..(u + h), (F v : ℂ) * (wR' u h v : ℂ)) =
      ((∫ v in u..(u + h), F v * wR' u h v : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_mul] using
      (intervalIntegral.integral_ofReal (a := u) (b := u + h) (f := fun v => F v * wR' u h v))
  rw [h1, h2]
  push_cast
  rfl

lemma Lc_sub {u h : ℝ} {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Lc u h (fun v => F v - G v) = Lc u h F - Lc u h G := by
  unfold Lc
  have hwL : Continuous (fun v => (wL' u h v : ℂ)) := by unfold wL'; fun_prop
  have hwR : Continuous (fun v => (wR' u h v : ℂ)) := by unfold wR'; fun_prop
  have h1 : (∫ v in (u - h)..u, (F v - G v) * (wL' u h v : ℂ)) =
      (∫ v in (u - h)..u, F v * (wL' u h v : ℂ)) -
      (∫ v in (u - h)..u, G v * (wL' u h v : ℂ)) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub
      ((hF.mul hwL).intervalIntegrable (u - h) u)
      ((hG.mul hwL).intervalIntegrable (u - h) u)
  have h2 : (∫ v in u..(u + h), (F v - G v) * (wR' u h v : ℂ)) =
      (∫ v in u..(u + h), F v * (wR' u h v : ℂ)) -
      (∫ v in u..(u + h), G v * (wR' u h v : ℂ)) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub
      ((hF.mul hwR).intervalIntegrable u (u + h))
      ((hG.mul hwR).intervalIntegrable u (u + h))
  rw [h1, h2]; ring

lemma Lc_finset_sum {ι : Type*} (s : Finset ι) {u h : ℝ}
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Lc u h (fun v => ∑ i ∈ s, F i v) = ∑ i ∈ s, Lc u h (F i) := by
  unfold Lc
  have hwL : Continuous (fun v => (wL' u h v : ℂ)) := by unfold wL'; fun_prop
  have hwR : Continuous (fun v => (wR' u h v : ℂ)) := by unfold wR'; fun_prop
  have h1 : (∫ v in (u - h)..u, (∑ i ∈ s, F i v) * (wL' u h v : ℂ)) =
      ∑ i ∈ s, ∫ v in (u - h)..u, F i v * (wL' u h v : ℂ) := by
    simp_rw [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun i hi =>
      ((hF i hi).mul hwL).intervalIntegrable (u - h) u
  have h2 : (∫ v in u..(u + h), (∑ i ∈ s, F i v) * (wR' u h v : ℂ)) =
      ∑ i ∈ s, ∫ v in u..(u + h), F i v * (wR' u h v : ℂ) := by
    simp_rw [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun i hi =>
      ((hF i hi).mul hwR).intervalIntegrable u (u + h)
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]

lemma Lc_ibp_smooth {u h : ℝ} (hh : h ≠ 0) {F F' : ℝ → ℂ}
    (hFd : ∀ v, HasDerivAt F (F' v) v) (hF' : Continuous F') :
    Lc u h F =
      (∫ v in (u - h)..u, F' v * (wL u h v : ℂ)) +
      (∫ v in u..(u + h), F' v * (wR u h v : ℂ)) := by
  unfold Lc
  have hwLd : ∀ v, HasDerivAt (fun x => (wL u h x : ℂ)) (wL' u h v : ℂ) v :=
    fun v => (hasDerivAt_wL u h v).ofReal_comp
  have hwRd : ∀ v, HasDerivAt (fun x => (wR u h x : ℂ)) (wR' u h v : ℂ) v :=
    fun v => (hasDerivAt_wR u h v).ofReal_comp
  have hwL' : Continuous (fun v => (wL' u h v : ℂ)) := by unfold wL'; fun_prop
  have hwR' : Continuous (fun v => (wR' u h v : ℂ)) := by unfold wR'; fun_prop
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := u - h) (b := u)
    (fun v _ => hFd v) (fun v _ => hwLd v)
    (hF'.intervalIntegrable (u - h) u) (hwL'.intervalIntegrable (u - h) u)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := u) (b := u + h)
    (fun v _ => hFd v) (fun v _ => hwRd v)
    (hF'.intervalIntegrable u (u + h)) (hwR'.intervalIntegrable u (u + h))
  rw [h1, h2, wL_left u hh, wR_right u hh, wL_eq_wR_center u h]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_sub]
  ring

lemma Lc_zero_term {u h : ℝ} (hh : 0 < h) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    Lc u h (fun v => (((Real.exp v : ℝ) : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) =
      (Complex.exp ((u * ρ.im : ℝ) * I) / ρ) * (hatFT (ρ.im * h) : ℂ) := by
  have hρ0 : ρ ≠ 0 := by
    intro h0; rw [h0] at hre; norm_num at hre
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h1
    have := congrArg Complex.re h1
    simp [hre] at this
    norm_num at this
  have hcpow : ∀ v : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) =
      Complex.exp ((v : ℂ) * (ρ + 1)) := by
    intro v
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne')]
    rw [← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
  simp_rw [hcpow]
  have hFd : ∀ v : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * (ρ + 1)) / (ρ * (ρ + 1)))
        (Complex.exp ((v : ℂ) * (ρ + 1)) / ρ) v := by
    intro v
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * (ρ + 1)) (ρ + 1) v := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (ρ + 1)
    have hexp := hlin.cexp
    convert hexp.div_const (ρ * (ρ + 1)) using 1
    field_simp [hρ0, hρ1]
  rw [Lc_ibp_smooth hh.ne' hFd (by fun_prop)]
  have hcomb : ∀ v : ℝ, Complex.exp ((v : ℂ) * (ρ + 1)) * (Real.exp (-(3 / 2 : ℝ) * v) : ℂ) =
      Complex.exp ((v * ρ.im : ℝ) * I) := by
    intro v
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hρeq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I := by
      apply Complex.ext
      · simp [hre]
      · simp
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hL : (∫ v in (u - h)..u, Complex.exp ((v : ℂ) * (ρ + 1)) / ρ * (wL u h v : ℂ)) =
      (Complex.exp ((u * ρ.im : ℝ) * I) / ρ) *
        (∫ s in (-1 : ℝ)..0, ((1 + s : ℝ) : ℂ) * Complex.exp ((s * (ρ.im * h) : ℝ) * I)) := by
    have hrew : ∀ v : ℝ, Complex.exp ((v : ℂ) * (ρ + 1)) / ρ * (wL u h v : ℂ) =
        (1 / ρ) * ((h⁻¹ : ℂ) * (Complex.exp ((v * ρ.im : ℝ) * I) * ((1 + (v - u) / h : ℝ) : ℂ))) := by
      intro v
      unfold wL
      set E1 := Complex.exp ((v : ℂ) * (ρ + 1))
      set E2 := (Real.exp (-(3 / 2 : ℝ) * v) : ℂ)
      set L := ((1 + (v - u) / h : ℝ) : ℂ)
      have hc : E1 * E2 = Complex.exp ((v * ρ.im : ℝ) * I) := hcomb v
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
      rw [← hc]
      ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun v : ℝ => Complex.exp ((v * ρ.im : ℝ) * I) * ((1 + (v - u) / h : ℝ) : ℂ))
      (a := -1) (b := 0) (c := h) (d := u) hh.ne'
    simp only [mul_neg, mul_one, mul_zero, zero_add] at hsub
    rw [show -h + u = u - h by ring, Complex.real_smul, Complex.ofReal_inv] at hsub
    rw [← hsub]
    have hsimp : ∀ s : ℝ,
        Complex.exp (((h * s + u) * ρ.im : ℝ) * I) * ((1 + (h * s + u - u) / h : ℝ) : ℂ) =
        Complex.exp ((u * ρ.im : ℝ) * I) *
          (((1 + s : ℝ) : ℂ) * Complex.exp ((s * (ρ.im * h) : ℝ) * I)) := by
      intro s
      have hs : (h * s + u - u) / h = s := by field_simp [hh.ne']; ring
      rw [hs]
      have hexp_add : ((h * s + u) * ρ.im : ℝ) * I =
          ((u * ρ.im : ℝ) * I) + ((s * (ρ.im * h) : ℝ) * I) := by push_cast; ring
      rw [hexp_add, Complex.exp_add]
      ring
    simp_rw [hsimp, intervalIntegral.integral_const_mul]
    ring
  have hR : (∫ v in u..(u + h), Complex.exp ((v : ℂ) * (ρ + 1)) / ρ * (wR u h v : ℂ)) =
      (Complex.exp ((u * ρ.im : ℝ) * I) / ρ) *
        (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * Complex.exp ((s * (ρ.im * h) : ℝ) * I)) := by
    have hrew : ∀ v : ℝ, Complex.exp ((v : ℂ) * (ρ + 1)) / ρ * (wR u h v : ℂ) =
        (1 / ρ) * ((h⁻¹ : ℂ) * (Complex.exp ((v * ρ.im : ℝ) * I) * ((1 - (v - u) / h : ℝ) : ℂ))) := by
      intro v
      unfold wR
      set E1 := Complex.exp ((v : ℂ) * (ρ + 1))
      set E2 := (Real.exp (-(3 / 2 : ℝ) * v) : ℂ)
      set R := ((1 - (v - u) / h : ℝ) : ℂ)
      have hc : E1 * E2 = Complex.exp ((v * ρ.im : ℝ) * I) := hcomb v
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
      rw [← hc]
      ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun v : ℝ => Complex.exp ((v * ρ.im : ℝ) * I) * ((1 - (v - u) / h : ℝ) : ℂ))
      (a := 0) (b := 1) (c := h) (d := u) hh.ne'
    simp only [mul_zero, zero_add, mul_one] at hsub
    rw [show h + u = u + h by ring, Complex.real_smul, Complex.ofReal_inv] at hsub
    rw [← hsub]
    have hsimp : ∀ s : ℝ,
        Complex.exp (((h * s + u) * ρ.im : ℝ) * I) * ((1 - (h * s + u - u) / h : ℝ) : ℂ) =
        Complex.exp ((u * ρ.im : ℝ) * I) *
          (((1 - s : ℝ) : ℂ) * Complex.exp ((s * (ρ.im * h) : ℝ) * I)) := by
      intro s
      have hs : (h * s + u - u) / h = s := by field_simp [hh.ne']; ring
      rw [hs]
      have hexp_add : ((h * s + u) * ρ.im : ℝ) * I =
          ((u * ρ.im : ℝ) * I) + ((s * (ρ.im * h) : ℝ) * I) := by push_cast; ring
      rw [hexp_add, Complex.exp_add]
      ring
    simp_rw [hsimp, intervalIntegral.integral_const_mul]
    ring
  rw [hL, hR, ← mul_add, hatFT_integral (ρ.im * h)]

lemma indicator_exp_intervalIntegrable {a b n : ℝ}
    {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun v : ℝ => (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v)
      volume a b := by
  have hmeas : MeasurableSet {v : ℝ | n ≤ Real.exp v} :=
    measurableSet_le measurable_const Real.continuous_exp.measurable
  have hEq : (fun v : ℝ => (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v) =
      Set.indicator {v : ℝ | n ≤ Real.exp v} (fun v => Real.exp v * w v) := by
    ext v
    by_cases hv : n ≤ Real.exp v
    · simp [Set.indicator, hv]
    · simp [Set.indicator, hv]
  rw [hEq]
  have hcont : Continuous (fun v : ℝ => Real.exp v * w v) := Real.continuous_exp.mul hw
  have hint : IntervalIntegrable (fun v : ℝ => Real.exp v * w v) volume a b :=
    hcont.intervalIntegrable a b
  exact ⟨hint.1.indicator hmeas, hint.2.indicator hmeas⟩

lemma ibp_max_exp_sub {a b n : ℝ} (hab : a ≤ b) (hn : 0 < n)
    {w w' : ℝ → ℝ} (hwd : ∀ v, HasDerivAt w (w' v) v) (hw' : Continuous w') :
    -(∫ v in a..b, max (Real.exp v - n) 0 * w' v) =
      max (Real.exp a - n) 0 * w a - max (Real.exp b - n) 0 * w b +
      ∫ v in a..b, (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun v => (hwd v).continuousAt
  by_cases h1 : Real.exp b ≤ n
  · have hzero1 : ∫ v in a..b, max (Real.exp v - n) 0 * w' v = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hab] at hv
      have : Real.exp v ≤ n := (Real.exp_le_exp.mpr hv.2).trans h1
      simp [max_eq_right (sub_nonpos.mpr this)]
    have hzero2 : ∫ v in a..b,
        (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v = 0 := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hae_ne : ∀ᵐ v ∂volume, v ≠ b :=
        ae_iff.mpr (by convert Real.volume_singleton (a := b); simp)
      filter_upwards [hae_ne] with v hvb hv
      have hlt : v < b := lt_of_le_of_ne hv.2 hvb
      have hlt' : Real.exp v < n := (Real.exp_lt_exp.mpr hlt).trans_le h1
      simp [not_le.mpr hlt']
    have ha0 : Real.exp a - n ≤ 0 := sub_nonpos.mpr ((Real.exp_le_exp.mpr hab).trans h1)
    have hb0 : Real.exp b - n ≤ 0 := sub_nonpos.mpr h1
    rw [hzero1, hzero2, max_eq_right ha0, max_eq_right hb0]
    ring
  · push Not at h1
    by_cases h2 : n ≤ Real.exp a
    · have heq1 : ∫ v in a..b, max (Real.exp v - n) 0 * w' v =
          ∫ v in a..b, (Real.exp v - n) * w' v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hab] at hv
        have : n ≤ Real.exp v := h2.trans (Real.exp_le_exp.mpr hv.1)
        simp [max_eq_left (sub_nonneg.mpr this)]
      have heq2 : ∫ v in a..b, (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v =
          ∫ v in a..b, Real.exp v * w v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hab] at hv
        have : n ≤ Real.exp v := h2.trans (Real.exp_le_exp.mpr hv.1)
        simp [this]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        (u := fun v => Real.exp v - n) (u' := Real.exp) (v := w) (v' := w')
        (fun v _ => (Real.hasDerivAt_exp v).sub_const n) (fun v _ => hwd v)
        (Real.continuous_exp.intervalIntegrable a b) (hw'.intervalIntegrable a b)
      have ha0 : 0 ≤ Real.exp a - n := sub_nonneg.mpr h2
      have hb0 : 0 ≤ Real.exp b - n := sub_nonneg.mpr h1.le
      rw [heq1, heq2, hibp, max_eq_left ha0, max_eq_left hb0]
      ring
    · push Not at h2
      let c := Real.log n
      have hac : a ≤ c := by
        have := Real.log_le_log (Real.exp_pos a) h2.le
        rwa [Real.log_exp] at this
      have hcb : c ≤ b := by
        have := Real.log_le_log hn h1.le
        rwa [Real.log_exp] at this
      have hcont1 : Continuous (fun v => max (Real.exp v - n) 0 * w' v) :=
        ((Real.continuous_exp.sub continuous_const).max continuous_const).mul hw'
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont1.intervalIntegrable a c) (hcont1.intervalIntegrable c b)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (indicator_exp_intervalIntegrable hw (a := a) (b := c) (n := n))
        (indicator_exp_intervalIntegrable hw (a := c) (b := b) (n := n))).symm
      have hleft1 : ∫ v in a..c, max (Real.exp v - n) 0 * w' v = 0 := by
        rw [← intervalIntegral.integral_zero (a := a) (b := c)]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hac] at hv
        have : Real.exp v ≤ n := by
          simpa [c, Real.exp_log hn] using Real.exp_le_exp.mpr hv.2
        simp [max_eq_right (sub_nonpos.mpr this)]
      have hleft2 : ∫ v in a..c,
          (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v = 0 := by
        rw [intervalIntegral.integral_of_le hac]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hae_ne : ∀ᵐ v ∂volume, v ≠ c :=
          ae_iff.mpr (by convert Real.volume_singleton (a := c); simp)
        filter_upwards [hae_ne] with v hvc hv
        have hlt : v < c := lt_of_le_of_ne hv.2 hvc
        have hlt' : Real.exp v < n := by
          simpa [c, Real.exp_log hn] using Real.exp_lt_exp.mpr hlt
        simp [not_le.mpr hlt']
      have hright1 : ∫ v in c..b, max (Real.exp v - n) 0 * w' v =
          ∫ v in c..b, (Real.exp v - n) * w' v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hcb] at hv
        have : n ≤ Real.exp v := by
          simpa [c, Real.exp_log hn] using Real.exp_le_exp.mpr hv.1
        simp [max_eq_left (sub_nonneg.mpr this)]
      have hright2 : ∫ v in c..b,
          (if n ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * w v =
          ∫ v in c..b, Real.exp v * w v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hcb] at hv
        have : n ≤ Real.exp v := by
          simpa [c, Real.exp_log hn] using Real.exp_le_exp.mpr hv.1
        simp [this]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := b)
        (u := fun v => Real.exp v - n) (u' := Real.exp) (v := w) (v' := w')
        (fun v _ => (Real.hasDerivAt_exp v).sub_const n) (fun v _ => hwd v)
        (Real.continuous_exp.intervalIntegrable c b) (hw'.intervalIntegrable c b)
      have hc0 : Real.exp c - n = 0 := by simp [c, Real.exp_log hn]
      rw [hsplit1, hleft1, zero_add, hright1, hibp, hc0, zero_mul, sub_zero]
      rw [hsplit2, hleft2, zero_add, hright2]
      rw [max_eq_right (sub_nonpos.mpr h2.le), max_eq_left (sub_nonneg.mpr h1.le)]
      ring

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n

noncomputable def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * Λ n

noncomputable def avgE (u h : ℝ) : ℝ :=
  (∫ v in (u - h)..u, ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
      ((1 / h) * (1 + (v - u) / h))) +
  (∫ v in u..(u + h), ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
      ((1 / h) * (1 - (v - u) / h)))

lemma psi1_eq_sum_max {x : ℝ} {M : ℕ} (hx : ⌊x⌋₊ ≤ M) :
    psi1 x = ∑ n ∈ Finset.Icc 1 M, Λ n * max (x - (n : ℝ)) 0 := by
  unfold psi1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hx)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hle : (n : ℝ) ≤ x := by
      have h1 : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      have hx0 : 0 ≤ x := by
        by_contra hlt
        push Not at hlt
        rw [Nat.floor_eq_zero.mpr (by linarith)] at h1
        have := (Finset.mem_Icc.mp hn).1
        omega
      exact (Nat.le_floor_iff hx0).mp h1
    rw [max_eq_left (sub_nonneg.mpr hle), mul_comm]
  · intro n hn hnot
    have hgt : ⌊x⌋₊ < n := by
      have h1 := (Finset.mem_Icc.mp hn).1
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
    have hle : x - (n : ℝ) ≤ 0 := by
      have hlt : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hgt)
      linarith
    rw [max_eq_right hle, mul_zero]

lemma psi_eq_sum_ite {x : ℝ} {M : ℕ} (hx0 : 0 ≤ x) (hx : ⌊x⌋₊ ≤ M) :
    psi x = ∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ x then (1 : ℝ) else 0) := by
  unfold psi
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hx)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Finset.mem_Icc.mp hn).2
    simp [hle]
  · intro n hn hnot
    have hgt : ⌊x⌋₊ < n := by
      have h1 := (Finset.mem_Icc.mp hn).1
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
    have hlt : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hgt)
    simp [not_le.mpr hlt]

lemma continuous_psi1_exp : Continuous (fun v : ℝ => psi1 (Real.exp v)) := by
  rw [continuous_iff_continuousAt]
  intro v0
  let M : ℕ := ⌊Real.exp (v0 + 1)⌋₊
  have hcont : Continuous (fun v : ℝ => ∑ n ∈ Finset.Icc 1 M, Λ n * max (Real.exp v - (n : ℝ)) 0) := by
    fun_prop
  refine hcont.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (show v0 < v0 + 1 by linarith)] with v hv
  symm
  exact psi1_eq_sum_max (Nat.floor_mono (Real.exp_le_exp.mpr hv.le))

lemma Lr_psi1_sub_half_sq {u h : ℝ} (hh : 0 < h) :
    Lr u h (fun v => psi1 (Real.exp v) - Real.exp (2 * v) / 2) = avgE u h := by
  let M : ℕ := ⌊Real.exp (u + h)⌋₊
  have hwL' : Continuous (wL' u h) := by unfold wL'; fun_prop
  have hwR' : Continuous (wR' u h) := by unfold wR'; fun_prop
  have hwL : Continuous (wL u h) := by unfold wL; fun_prop
  have hwR : Continuous (wR u h) := by unfold wR; fun_prop
  have hL_eq : ∀ v ∈ uIcc (u - h) u,
      psi1 (Real.exp v) = ∑ n ∈ Finset.Icc 1 M, Λ n * max (Real.exp v - (n : ℝ)) 0 := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact psi1_eq_sum_max (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hv.2])))
  have hR_eq : ∀ v ∈ uIcc u (u + h),
      psi1 (Real.exp v) = ∑ n ∈ Finset.Icc 1 M, Λ n * max (Real.exp v - (n : ℝ)) 0 := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact psi1_eq_sum_max (Nat.floor_mono (Real.exp_le_exp.mpr hv.2))
  have hL_psi : ∀ v ∈ uIcc (u - h) u,
      psi (Real.exp v) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact psi_eq_sum_ite (Real.exp_pos v).le (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hv.2])))
  have hR_psi : ∀ v ∈ uIcc u (u + h),
      psi (Real.exp v) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact psi_eq_sum_ite (Real.exp_pos v).le (Nat.floor_mono (Real.exp_le_exp.mpr hv.2))
  have hsingle : ∀ n ∈ Finset.Icc 1 M,
      Lr u h (fun v => max (Real.exp v - (n : ℝ)) 0) =
        (∫ v in (u - h)..u, (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wL u h v) +
        (∫ v in u..(u + h), (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wR u h v) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have h1 := ibp_max_exp_sub (a := u - h) (b := u) (n := (n : ℝ)) (by linarith) hn_pos
      (hasDerivAt_wL u h) hwL'
    have h2 := ibp_max_exp_sub (a := u) (b := u + h) (n := (n : ℝ)) (by linarith) hn_pos
      (hasDerivAt_wR u h) hwR'
    unfold Lr
    rw [neg_add, h1, h2, wL_left u hh.ne', wR_right u hh.ne', wL_eq_wR_center u h]
    ring
  have hpsi1_L : Lr u h (fun v => psi1 (Real.exp v)) =
      (∫ v in (u - h)..u, psi (Real.exp v) * Real.exp v * wL u h v) +
      (∫ v in u..(u + h), psi (Real.exp v) * Real.exp v * wR u h v) := by
    unfold Lr
    have hiL : (∫ v in (u - h)..u, psi1 (Real.exp v) * wL' u h v) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * ∫ v in (u - h)..u, max (Real.exp v - (n : ℝ)) 0 * wL' u h v := by
      rw [intervalIntegral.integral_congr fun v hv => by rw [hL_eq v hv]]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
      · intro n _
        exact (continuous_const.mul
          (((Real.continuous_exp.sub continuous_const).max continuous_const).mul hwL')).intervalIntegrable _ _
    have hiR : (∫ v in u..(u + h), psi1 (Real.exp v) * wR' u h v) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * ∫ v in u..(u + h), max (Real.exp v - (n : ℝ)) 0 * wR' u h v := by
      rw [intervalIntegral.integral_congr fun v hv => by rw [hR_eq v hv]]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
      · intro n _
        exact (continuous_const.mul
          (((Real.continuous_exp.sub continuous_const).max continuous_const).mul hwR')).intervalIntegrable _ _
    rw [hiL, hiR, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    have hsum : (∑ n ∈ Finset.Icc 1 M,
        -(Λ n * (∫ v in (u - h)..u, max (Real.exp v - (n : ℝ)) 0 * wL' u h v) +
          Λ n * (∫ v in u..(u + h), max (Real.exp v - (n : ℝ)) 0 * wR' u h v))) =
        (∑ n ∈ Finset.Icc 1 M,
          Λ n * ∫ v in (u - h)..u, (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wL u h v) +
        (∑ n ∈ Finset.Icc 1 M,
          Λ n * ∫ v in u..(u + h), (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wR u h v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hs := hsingle n hn
      unfold Lr at hs
      linear_combination Λ n * hs
    rw [hsum]
    have hpL : (∫ v in (u - h)..u, psi (Real.exp v) * Real.exp v * wL u h v) =
        ∑ n ∈ Finset.Icc 1 M,
          Λ n * ∫ v in (u - h)..u, (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wL u h v := by
      rw [intervalIntegral.integral_congr fun v hv => by rw [hL_psi v hv]]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => by
          rw [← intervalIntegral.integral_const_mul]
      · intro n _
        have hi := (indicator_exp_intervalIntegrable hwL (a := u - h) (b := u) (n := (n : ℝ))).const_mul (Λ n)
        exact hi.congr fun v _ => by ring
    have hpR : (∫ v in u..(u + h), psi (Real.exp v) * Real.exp v * wR u h v) =
        ∑ n ∈ Finset.Icc 1 M,
          Λ n * ∫ v in u..(u + h), (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wR u h v := by
      rw [intervalIntegral.integral_congr fun v hv => by rw [hR_psi v hv]]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => by
          rw [← intervalIntegral.integral_const_mul]
      · intro n _
        have hi := (indicator_exp_intervalIntegrable hwR (a := u) (b := u + h) (n := (n : ℝ))).const_mul (Λ n)
        exact hi.congr fun v _ => by ring
    rw [hpL, hpR]
  have hmain_L : Lr u h (fun v => Real.exp (2 * v) / 2) =
      (∫ v in (u - h)..u, Real.exp (2 * v) * wL u h v) +
      (∫ v in u..(u + h), Real.exp (2 * v) * wR u h v) := by
    have hd : ∀ v : ℝ, HasDerivAt (fun x : ℝ => Real.exp (2 * x) / 2) (Real.exp (2 * v)) v := by
      intro v
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * v) * 2) v := by
        simpa using ((hasDerivAt_id v).const_mul (2 : ℝ)).exp
      convert h1.div_const 2 using 1; ring
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := u - h) (b := u)
      (fun v _ => hd v) (fun v _ => hasDerivAt_wL u h v)
      ((by fun_prop : Continuous fun v => Real.exp (2 * v)).intervalIntegrable (u - h) u)
      (hwL'.intervalIntegrable (u - h) u)
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := u) (b := u + h)
      (fun v _ => hd v) (fun v _ => hasDerivAt_wR u h v)
      ((by fun_prop : Continuous fun v => Real.exp (2 * v)).intervalIntegrable u (u + h))
      (hwR'.intervalIntegrable u (u + h))
    unfold Lr
    rw [h1, h2, wL_left u hh.ne', wR_right u hh.ne', wL_eq_wR_center u h]
    ring
  have hsub : Lr u h (fun v => psi1 (Real.exp v) - Real.exp (2 * v) / 2) =
      Lr u h (fun v => psi1 (Real.exp v)) - Lr u h (fun v => Real.exp (2 * v) / 2) := by
    unfold Lr
    have h1 : (∫ v in (u - h)..u, (psi1 (Real.exp v) - Real.exp (2 * v) / 2) * wL' u h v) =
        (∫ v in (u - h)..u, psi1 (Real.exp v) * wL' u h v) -
        (∫ v in (u - h)..u, (Real.exp (2 * v) / 2) * wL' u h v) := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub
        ((continuous_psi1_exp.mul hwL').intervalIntegrable (u - h) u)
        (((by fun_prop : Continuous fun v => Real.exp (2 * v) / 2).mul hwL').intervalIntegrable (u - h) u)
    have h2 : (∫ v in u..(u + h), (psi1 (Real.exp v) - Real.exp (2 * v) / 2) * wR' u h v) =
        (∫ v in u..(u + h), psi1 (Real.exp v) * wR' u h v) -
        (∫ v in u..(u + h), (Real.exp (2 * v) / 2) * wR' u h v) := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub
        ((continuous_psi1_exp.mul hwR').intervalIntegrable u (u + h))
        (((by fun_prop : Continuous fun v => Real.exp (2 * v) / 2).mul hwR').intervalIntegrable u (u + h))
    rw [h1, h2]; ring
  rw [hsub, hpsi1_L, hmain_L]
  unfold avgE
  have hintL : IntervalIntegrable (fun v => psi (Real.exp v) * Real.exp v * wL u h v)
      volume (u - h) u := by
    have hbase : IntervalIntegrable (fun v => ∑ n ∈ Finset.Icc 1 M,
        Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wL u h v))
        volume (u - h) u := by
      have hs := IntervalIntegrable.sum (Finset.Icc 1 M) fun n _ =>
        (indicator_exp_intervalIntegrable hwL (a := u - h) (b := u) (n := (n : ℝ))).const_mul (Λ n)
      convert hs using 1
      funext v; simp only [Finset.sum_apply]
    refine hbase.congr_ae ?_
    change ∀ᵐ v ∂volume.restrict (uIoc (u - h) u), _ = _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun v hv => ?_
    have hv' := Set.uIoc_subset_uIcc hv
    rw [hL_psi v hv', Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hintR : IntervalIntegrable (fun v => psi (Real.exp v) * Real.exp v * wR u h v)
      volume u (u + h) := by
    have hbase : IntervalIntegrable (fun v => ∑ n ∈ Finset.Icc 1 M,
        Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wR u h v))
        volume u (u + h) := by
      have hs := IntervalIntegrable.sum (Finset.Icc 1 M) fun n _ =>
        (indicator_exp_intervalIntegrable hwR (a := u) (b := u + h) (n := (n : ℝ))).const_mul (Λ n)
      convert hs using 1
      funext v; simp only [Finset.sum_apply]
    refine hbase.congr_ae ?_
    change ∀ᵐ v ∂volume.restrict (uIoc u (u + h)), _ = _
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun v hv => ?_
    have hv' := Set.uIoc_subset_uIcc hv
    rw [hR_psi v hv', Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsubL : (∫ v in (u - h)..u, psi (Real.exp v) * Real.exp v * wL u h v) -
      (∫ v in (u - h)..u, Real.exp (2 * v) * wL u h v) =
      ∫ v in (u - h)..u, ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 + (v - u) / h)) := by
    have hint2L : IntervalIntegrable (fun v => Real.exp (2 * v) * wL u h v) volume (u - h) u :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hwL).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hintL hint2L]
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold wL
    have he2 : Real.exp (2 * v) = Real.exp v * Real.exp v := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp v * Real.exp (-(3 / 2 : ℝ) * v) = (Real.exp (v / 2))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [he2]
    calc psi (Real.exp v) * Real.exp v *
          ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 + (v - u) / h)) -
          Real.exp v * Real.exp v *
          ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 + (v - u) / h))
        = (psi (Real.exp v) - Real.exp v) * (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) *
            ((1 / h) * (1 + (v - u) / h)) := by ring
      _ = ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
            ((1 / h) * (1 + (v - u) / h)) := by rw [he3]; ring
  have hsubR : (∫ v in u..(u + h), psi (Real.exp v) * Real.exp v * wR u h v) -
      (∫ v in u..(u + h), Real.exp (2 * v) * wR u h v) =
      ∫ v in u..(u + h), ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 - (v - u) / h)) := by
    have hint2R : IntervalIntegrable (fun v => Real.exp (2 * v) * wR u h v) volume u (u + h) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hwR).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hintR hint2R]
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold wR
    have he2 : Real.exp (2 * v) = Real.exp v * Real.exp v := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp v * Real.exp (-(3 / 2 : ℝ) * v) = (Real.exp (v / 2))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [he2]
    calc psi (Real.exp v) * Real.exp v *
          ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 - (v - u) / h)) -
          Real.exp v * Real.exp v *
          ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 - (v - u) / h))
        = (psi (Real.exp v) - Real.exp v) * (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) *
            ((1 / h) * (1 - (v - u) / h)) := by ring
      _ = ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
            ((1 / h) * (1 - (v - u) / h)) := by rw [he3]; ring
  linarith

end Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges
