import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.KcDeviationExceptionSqrtLog.Support.SelbergExplicitCore

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators Topology

noncomputable section

namespace TriangleLogSavingSZ4

/-! ### Section 1: RH Explicit Formula and Conjugation Symmetry -/

lemma re_eq_half_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) (hz : (1 : DirichletCharacter ℂ 1).LFunction s = 0) :
    s.re = 1 / 2 := by
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  refine hRH s hz ?_ ?_
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    norm_num [Complex.mul_re] at hre
    linarith
  · intro h1
    have hre := congrArg Complex.re h1
    simp only [Complex.one_re] at hre
    linarith

lemma analyticOrderNatAt_LOne_eq (s : ℂ) :
    analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction s = analyticOrderNatAt riemannZeta s := by
  rw [DirichletCharacter.LFunction_modOne_eq]

lemma analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hana_ne1 : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ riemannZeta z := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => differentiableAt_riemannZeta hw)
  have ha : AnalyticAt ℂ riemannZeta ρ := hana_ne1 ρ hρ
  have hρc : starRingEnd ℂ ρ ≠ 1 := fun h => hρ (by simpa using congrArg (starRingEnd ℂ) h)
  have hac : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) := hana_ne1 (starRingEnd ℂ ρ) hρc
  have hcon : IsPreconnected {z : ℂ | z ≠ 1} :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ by norm_num : 1 < Module.rank ℝ ℂ) 1).isPreconnected)
  have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρ (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  have hntop_c : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρc (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  set n := analyticOrderNatAt riemannZeta ρ
  obtain ⟨g, hga, hgne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hntop
  let g₁ : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
  have hg1a : AnalyticAt ℂ g₁ (starRingEnd ℂ ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt, Metric.eventually_nhds_iff_ball] at hga
    obtain ⟨r, hr, hdiff⟩ := hga
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (starRingEnd ℂ ρ) hr) fun w hw => ?_
    have hcw : starRingEnd ℂ w ∈ Metric.ball ρ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.norm_conj]
      simpa [map_sub, Complex.conj_conj] using hw
    have hd := (hdiff (starRingEnd ℂ w) hcw).hasDerivAt
    simpa only [g₁, Function.comp_def, Complex.conj_conj] using hd.conj_conj.differentiableAt
  have hg1ne : g₁ (starRingEnd ℂ ρ) ≠ 0 := by
    dsimp [g₁]
    rw [Complex.conj_conj]
    exact (map_ne_zero _).mpr hgne
  have hfg1 : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      riemannZeta w = (w - starRingEnd ℂ ρ) ^ n • g₁ w := by
    have ht : Filter.Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
      simpa [Complex.conj_conj] using
        (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ ρ)).tendsto
    filter_upwards [ht.eventually hfg] with w hw
    have hconj := congrArg (starRingEnd ℂ) hw
    rw [← riemannZeta_conj, Complex.conj_conj] at hconj
    rw [hconj]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, g₁]
    rfl
  exact ((hac.analyticOrderNatAt_eq_iff hntop_c).mpr ⟨g₁, hg1a, hg1ne, hfg1⟩)

lemma mellin_conj (δ : ℝ) (ρ : ℂ) :
    mellin δ (starRingEnd ℂ ρ) = starRingEnd ℂ (mellin δ ρ) := by
  unfold Triangular.mellin
  simp only [map_pow, map_div₀, map_sub, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]

lemma ofReal_cpow_conj {y : ℝ} (hy : 0 < y) (ρ : ℂ) :
    (y : ℂ) ^ (starRingEnd ℂ ρ) = starRingEnd ℂ ((y : ℂ) ^ ρ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

lemma rh_smoothed_diff_explicit_formula (hRH : RiemannHypothesis)
    {T : ℝ} (hT : 2 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0)
    {x h δ : ℝ} (hx : 4 ≤ x) (hh : 0 < h) (hhx : h ≤ x) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    ‖mangoldtSum (1 : DirichletCharacter ℂ 1) H -
      ((h : ℂ) * mellin δ 1 -
        ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ))‖ ≤
      5 * (Real.log (x + h) + δ - 1 / 8) +
      (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
        (8 * (Real.log T + 6) / T ^ 2) := by
  intro H
  classical
  let χ : DirichletCharacter ℂ 1 := 1
  have hχ : χ.IsPrimitive := by
    show χ.conductor = 1
    exact DirichletCharacter.conductor_one
  have hZ' : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0 := by
    intro s
    rw [hZ s, DirichletCharacter.LFunction_modOne_eq]
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_gt_d9]
  have hlogxh : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha_le : (1 / 8 : ℝ) ≤ min (Real.log (x + h) - δ) (Real.log x - δ) :=
    le_min (by linarith) (by linarith)
  have hb_le : max (Real.log (x + h) + δ) (Real.log x + δ) ≤ Real.log (x + h) + δ :=
    max_le le_rfl (by linarith)
  have hab : (1 / 8 : ℝ) ≤ Real.log (x + h) + δ := by linarith
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log (x + h)) (c₀ := Real.log x) hδ hδ t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log (x + h) + δ) :=
    difference_tsupport hδ hδ ha_le hb_le
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log (x + h) + δ) :=
    laplace_difference_cubic_decay hδ hδ ha_le hb_le
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)
  have hlap : ∀ {z : ℂ}, z ≠ 0 →
      laplaceTransform H z = ((((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) * mellin δ z) / z := by
    intro z hz
    change laplace (difference (Real.log (x + h)) δ (Real.log x) δ) z = _
    rw [laplace_difference hδ hδ hz]
    have hex1 : Complex.exp ((Real.log (x + h) : ℂ) * z) = ((x + h : ℝ) : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    have hex2 : Complex.exp ((Real.log x : ℂ) * z) = (x : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    rw [hex1, hex2]; ring
  have hlap1 : laplaceTransform H 1 = (h : ℂ) * mellin δ 1 := by
    rw [hlap one_ne_zero, Complex.cpow_one, Complex.cpow_one, div_one]
    push_cast; ring
  have hdirOrder : ∀ {z : ℂ}, z.re < 1 →
      dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    intro z hz
    have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he; norm_num [he] at hz))
    have hm := meromorphicOrderAt_dirichletL_ne_top χ z
    rw [ha.meromorphicOrderAt_eq] at hm
    have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => by
      rw [ht] at hm
      simp at hm
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
    simp
  have hcrit_eq : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z =
      criticalWeighted χ (laplaceTransform H) z := by
    intro z
    by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
    · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
      · simp only [criticalWeighted, hz.1, hz.2, hzero, and_self, ite_true, dirichletCriticalZeroTerm, hz]
        rw [hdirOrder hz.2, Int.cast_natCast]
      · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
        have horder := (ha.analyticOrderAt_eq_zero).2 hzero
        have hnat0 : analyticOrderNatAt χ.LFunction z = 0 := by
          dsimp [analyticOrderNatAt]; rw [horder]; rfl
        rw [criticalWeighted, if_neg (fun ⟨_, _, hz0⟩ => hzero hz0),
          dirichletCriticalZeroTerm, if_pos hz, hdirOrder hz.2, hnat0, Nat.cast_zero, Int.cast_zero, zero_mul]
    · rw [criticalWeighted, if_neg (fun h' => hz ⟨h'.1, h'.2.1⟩),
        dirichletCriticalZeroTerm, if_neg hz]
  let Vz (z : ℂ) : ℂ := if z ∈ Z then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z else 0
  let Uz (z : ℂ) : ℂ := if T < |z.im| then criticalWeighted χ (laplaceTransform H) z else 0
  let A : ℝ := 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU_spec : ∀ z : ℂ, ‖Uz z‖ ≠ 0 → z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖Uz z‖ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by
      by_contra h'; apply hz; simp only [Uz, if_neg h', norm_zero]
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      by_contra h'; apply hz
      simp only [Uz, if_pos hTz, criticalWeighted, if_neg h', norm_zero]
    have hRe : z.re = 1 / 2 := re_eq_half_of_rh hRH hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hzne : z ≠ 0 := fun h' => by simp [h'] at hRoot
    have hnorm_z : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hM : ‖mellin δ z‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2) := by
      have h1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hzne
      rw [hRe, show |((1 / 2 : ℝ))| = 1 / 2 by norm_num, mul_one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hnorm_z 2) (by positivity)))
    have hcp1 : ‖((x + h : ℝ) : ℂ) ^ z‖ = Real.sqrt (x + h) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hcp2 : ‖(x : ℂ) ^ z‖ = Real.sqrt x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hdiff_cp : ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 2 * Real.sqrt (x + h) := by
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ z‖ + ‖(x : ℂ) ^ z‖ := norm_sub_le _ _
        _ = Real.sqrt (x + h) + Real.sqrt x := by rw [hcp1, hcp2]
        _ ≤ Real.sqrt (x + h) + Real.sqrt (x + h) :=
            by linarith [Real.sqrt_le_sqrt (show x ≤ x + h by linarith)]
        _ = 2 * Real.sqrt (x + h) := by ring
    have hlap_bd : ‖laplaceTransform H z‖ ≤ A / |z.im| ^ 3 := by
      rw [hlap hzne, norm_div, norm_mul]
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ * ‖mellin δ z‖ / ‖z‖
          ≤ (2 * Real.sqrt (x + h)) * (4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2)) / |z.im| := by
            refine div_le_div₀ (by positivity) (mul_le_mul hdiff_cp hM (norm_nonneg _) (by positivity)) hi hnorm_z
        _ = A / |z.im| ^ 3 := by dsimp [A]; field_simp [hδ.ne', hi.ne']; ring
    dsimp only [Uz]
    rw [if_pos hTz, criticalWeighted, if_pos hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hlap_bd (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbd⟩ := primitive_tsum_tail_norm_bound χ hχ hT hA (fun z => ‖Uz z‖) (fun _ => norm_nonneg _) hU_spec
  have hVsum : Summable Vz := summable_of_ne_finset_zero (s := Z) (fun z hz => if_neg hz)
  have hVeq : (∑' z, Vz z) = ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z := by
    rw [tsum_eq_sum (s := Z) (fun z hz => if_neg hz)]
    exact Finset.sum_congr rfl fun z hz => if_pos hz
  have hsplit : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z = Vz z + Uz z := by
    intro z
    rw [hcrit_eq z]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hZz : z ∈ Z ↔ |z.im| ≤ T := by
        simp only [hZ', hRoot.1, hRoot.2.1, hRoot.2.2, true_and, and_true]
      dsimp only [Uz, Vz]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [if_pos (hZz.mpr ht), if_neg (not_lt.mpr ht),
          criticalWeighted, if_pos hRoot, add_zero]
      · rw [if_neg (fun h' => absurd (hZz.mp h') (not_le.mpr ht)), if_pos ht,
          criticalWeighted, if_pos hRoot, zero_add]
    · have hZz : z ∉ Z := fun hm => by
        have h' := (hZ' z).mp hm; exact hRoot ⟨h'.1, h'.2.1, h'.2.2.2⟩
      have hcw : criticalWeighted χ (laplaceTransform H) z = 0 := if_neg hRoot
      dsimp only [Uz, Vz]
      rw [hcw, if_neg hZz, ite_self, add_zero]
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) = (∑' z, Vz z) + (∑' z, Uz z) := by
    simp_rw [hsplit]
    exact hVsum.tsum_add hUsum.of_norm
  have hV_final : (∑' z, Vz z) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ) := by
    rw [hVeq]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρne : ρ ≠ 0 := fun h' => by have := ((hZ' ρ).mp hρ).1; simp [h'] at this
    rw [hlap hρne, analyticOrderNatAt_LOne_eq]
  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log (x + h) + δ - 1 / 8) := by
    change ‖∑' n, laplace H (dirichletTrivialZero χ n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp (norm_difference_le_one hδ hδ)
      (dirichletTrivialZero χ) ?_
    intro n
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re] <;> linarith
  have hif1 : (if (1 : ℕ) = 1 then laplaceTransform H 1 else 0) = (h : ℂ) * mellin δ 1 := by
    simp [hlap1]
  rw [hmain, hcrit, hV_final, hif1]
  have halg :
      ((h : ℂ) * mellin δ 1 -
        ∑' n, laplaceTransform H (dirichletTrivialZero χ n) -
        ((∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) + ∑' z, Uz z)) -
      ((h : ℂ) * mellin δ 1 -
        ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      -(∑' n, laplaceTransform H (dirichletTrivialZero χ n)) + -(∑' z, Uz z) := by ring
  rw [halg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  simpa only [Nat.cast_one, one_mul] using add_le_add htriv ((norm_tsum_le_tsum_norm hUsum).trans hUbd)

/-! ### Section 2: General Measure-Theory, Continuity, Cauchy-Schwarz, and Change-of-Variables Helpers -/

lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma integrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma setIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    exact MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert d t hd iht =>
    simp_rw [Finset.sum_insert hd]
    exact (hf d (Finset.mem_insert_self d t)).add
      (iht fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have hs : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma ae_mem_prod_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∀ᵐ p ∂((μ.restrict s).prod (ν.restrict t)), p ∈ s ×ˢ t := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (hs.prod ht)

lemma ae_mem_prod3_restrict {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ξ]
    {s : Set α} {t : Set β} {u : Set γ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    ∀ᵐ p ∂((μ.restrict s).prod ((ν.restrict t).prod (ξ.restrict u))), p ∈ s ×ˢ (t ×ˢ u) := by
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact ae_restrict_mem (hs.prod (ht.prod hu))

lemma continuousOn_F_block (Z_sub : Finset ℂ) (t : ℝ) :
    ContinuousOn (fun z : ℝ => ∑ ρ ∈ Z_sub, if ρ.im ≤ t then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) else 0) (Set.Ioi 0) := by
  intro z hz
  have hz0 : z ≠ 0 := ne_of_gt hz
  refine ContinuousAt.continuousWithinAt (continuousAt_sum_finset Z_sub _ z fun ρ _ => ?_)
  by_cases hle : ρ.im ≤ t
  · simp only [if_pos hle]
    refine continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ?_)
    refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
    exact continuousAt_const.mul (Real.continuousAt_log hz0)
  · simp only [if_neg hle]; exact continuousAt_const

lemma continuousOn_S_diff (Z_sub : Finset ℂ) {X H δ : ℝ} (hX : 0 < X) (hH : 0 ≤ H) :
    ContinuousOn (fun x : ℝ => ‖∑ ρ ∈ Z_sub, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
        ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ)‖ ^ 2) (Set.Icc X (2 * X)) := by
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  intro x hx
  have hxpos : 0 < x := by linarith [hx.1]
  have hx' : 0 < Real.exp δ * x := mul_pos (Real.exp_pos _) hxpos
  have hxh' : 0 < Real.exp δ * x + Real.exp δ * H := by positivity
  refine ContinuousAt.continuousWithinAt (continuousAt_sum_finset Z_sub _ x fun ρ _ => ?_)
  refine continuousAt_const.mul (ContinuousAt.div_const (ContinuousAt.mul ?_ continuousAt_const) ρ)
  refine ContinuousAt.sub ?_ ?_
  · refine ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp ?_)
      continuousAt_const (Or.inl (by simp only [Complex.ofReal_re]; exact hxh'))
    exact (continuous_const.mul continuous_id |>.add continuous_const).continuousAt
  · refine ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp ?_)
      continuousAt_const (Or.inl (by simp only [Complex.ofReal_re]; exact hx'))
    exact (continuous_const.mul continuous_id).continuousAt

lemma continuousOn_S_pt (Z_sub : Finset ℂ) {X d δ : ℝ} (hX : 0 < X) (hd : 0 ≤ d) :
    ContinuousOn (fun x : ℝ => ‖∑ ρ ∈ Z_sub, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      (((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) (Set.Icc X (2 * X)) := by
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  intro x hx
  have hxd : 0 < Real.exp δ * (x + d) := mul_pos (Real.exp_pos _) (by linarith [hx.1])
  refine ContinuousAt.continuousWithinAt (continuousAt_sum_finset Z_sub _ x fun ρ _ => ?_)
  refine continuousAt_const.mul (ContinuousAt.div_const (ContinuousAt.mul ?_ continuousAt_const) ρ)
  refine ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp ?_)
    continuousAt_const (Or.inl (by simp only [Complex.ofReal_re]; exact hxd))
  exact (continuous_const.mul (continuous_id.add continuous_const)).continuousAt

lemma sq_integral_weighted_le {a b : ℝ} (hab : a ≤ b)
    (w f : ℝ → ℝ) (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume a b)
    (hwf_int : IntervalIntegrable (fun t => w t * f t) volume a b)
    (hwf2_int : IntervalIntegrable (fun t => w t * (f t) ^ 2) volume a b) :
    (∫ t in a..b, w t * f t) ^ 2 ≤ (∫ t in a..b, w t) * (∫ t in a..b, w t * (f t) ^ 2) := by
  set A : ℝ := ∫ t in a..b, w t
  set B : ℝ := ∫ t in a..b, w t * f t
  set C : ℝ := ∫ t in a..b, w t * (f t) ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab hw_nn
  have hquad : ∀ lam : ℝ, 0 ≤ C - 2 * lam * B + lam ^ 2 * A := by
    intro lam
    have hnn : 0 ≤ ∫ t in a..b, w t * (f t - lam) ^ 2 := by
      refine intervalIntegral.integral_nonneg hab fun t ht => ?_
      exact mul_nonneg (hw_nn t ht) (sq_nonneg _)
    have hexpand : ∀ t : ℝ, w t * (f t - lam) ^ 2 =
        w t * (f t) ^ 2 - (2 * lam) * (w t * f t) + (lam ^ 2) * w t := by
      intro t; ring
    have heq : (∫ t in a..b, w t * (f t - lam) ^ 2) = C - 2 * lam * B + lam ^ 2 * A := by
      simp_rw [hexpand]
      rw [intervalIntegral.integral_add ((hwf2_int.sub (hwf_int.const_mul (2 * lam)))) (hw_int.const_mul (lam ^ 2)),
        intervalIntegral.integral_sub hwf2_int (hwf_int.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hne
      have hlam := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, add_zero] at hlam
      have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hne]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hlam := hquad (B / A)
    have hcalc : C - 2 * (B / A) * B + (B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hApos] at hlam
    linarith

lemma norm_sq_integral_weighted_le {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℝ) (g : ℝ → ℂ) (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume a b)
    (_hwg_int : IntervalIntegrable (fun t => (w t : ℂ) * g t) volume a b)
    (hwn_int : IntervalIntegrable (fun t => w t * ‖g t‖) volume a b)
    (hwn2_int : IntervalIntegrable (fun t => w t * ‖g t‖ ^ 2) volume a b) :
    ‖∫ t in a..b, (w t : ℂ) * g t‖ ^ 2 ≤
      (∫ t in a..b, w t) * (∫ t in a..b, w t * ‖g t‖ ^ 2) := by
  have h1 : ‖∫ t in a..b, (w t : ℂ) * g t‖ ≤ ∫ t in a..b, w t * ‖g t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn t ht)]
  have h2 : ‖∫ t in a..b, (w t : ℂ) * g t‖ ^ 2 ≤ (∫ t in a..b, w t * ‖g t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (sq_integral_weighted_le hab w (fun t => ‖g t‖) hw_nn hw_int hwn_int hwn2_int)

lemma four_sq_le {a b c d : ℝ} :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

lemma two_sq_le {a b : ℝ} :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

lemma setIntegral_Icc_scale_shift_le {X c d : ℝ} (hc : 1 ≤ c)
    (A : Set ℝ) (hA : MeasurableSet A)
    (g : ℝ → ℝ) (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g (Set.Icc X (4 * X)))
    (himg : ∀ x ∈ Set.Icc X (2 * X) ∩ A, c * (x + d) ∈ Set.Icc X (4 * X)) :
    (∫ x in Set.Icc X (2 * X), A.indicator (fun x => g (c * (x + d))) x) ≤
      ∫ z in Set.Icc X (4 * X), g z := by
  have hc0 : 0 < c := by linarith
  let h : ℝ → ℝ := (Set.Icc X (4 * X)).indicator g
  have hh_int : Integrable h := (integrableOn_iff_integrable_of_support_subset (fun z hz => by
    by_contra hm; exact hz (Set.indicator_of_notMem hm g))).mp (hg_int.congr_fun (fun z hz =>
      (Set.indicator_of_mem hz g).symm) measurableSet_Icc)
  have hh_shift : Integrable (fun x : ℝ => h (c * (x + d))) := by
    have h1 : Integrable (fun x : ℝ => h (c * x)) :=
      (MeasureTheory.integrable_comp_mul_left_iff h hc0.ne').mpr hh_int
    simpa [mul_add] using h1.comp_add_right d
  have hle_ind : ∀ x : ℝ,
      (Set.Icc X (2 * X)).indicator (A.indicator (fun x => g (c * (x + d)))) x ≤ h (c * (x + d)) := by
    intro x
    by_cases hx1 : x ∈ Set.Icc X (2 * X)
    · rw [Set.indicator_of_mem hx1]
      by_cases hx2 : x ∈ A
      · rw [Set.indicator_of_mem hx2]
        dsimp [h]
        rw [Set.indicator_of_mem (himg x ⟨hx1, hx2⟩)]
      · rw [Set.indicator_of_notMem hx2]
        exact Set.indicator_nonneg (fun z _ => hg_nn z) _
    · rw [Set.indicator_of_notMem hx1]
      exact Set.indicator_nonneg (fun z _ => hg_nn z) _
  have hint_lhs : Integrable ((Set.Icc X (2 * X)).indicator (A.indicator (fun x => g (c * (x + d))))) := by
    refine hh_shift.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · refine ((hh_shift.aestronglyMeasurable.indicator hA).indicator (s := Set.Icc X (2 * X)) measurableSet_Icc).congr ?_
      filter_upwards with x
      by_cases hx1 : x ∈ Set.Icc X (2 * X)
      · by_cases hx2 : x ∈ A
        · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2,
            Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
          exact Set.indicator_of_mem (himg x ⟨hx1, hx2⟩) g
        · simp [hx1, hx2]
      · simp [hx1]
    · have hnn1 : 0 ≤ (Set.Icc X (2 * X)).indicator (A.indicator (fun x => g (c * (x + d)))) x := by
        apply Set.indicator_nonneg; intro y _; apply Set.indicator_nonneg; intro z _; exact hg_nn _
      rw [Real.norm_of_nonneg hnn1]
      exact hle_ind x
  calc (∫ x in Set.Icc X (2 * X), A.indicator (fun x => g (c * (x + d))) x)
      = ∫ x : ℝ, (Set.Icc X (2 * X)).indicator (A.indicator (fun x => g (c * (x + d)))) x := by
        rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ ≤ ∫ x : ℝ, h (c * (x + d)) := MeasureTheory.integral_mono hint_lhs hh_shift hle_ind
    _ = ∫ x : ℝ, h (c * x) := by
        have := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun x : ℝ => h (c * x)) d
        simpa [mul_add] using this
    _ = c⁻¹ * ∫ z : ℝ, h z := by
        rw [Measure.integral_comp_mul_left h c, abs_of_pos (inv_pos.mpr hc0), smul_eq_mul]
    _ ≤ 1 * ∫ z : ℝ, h z := by
        refine mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hc) ?_
        exact integral_nonneg fun z => Set.indicator_nonneg (fun y _ => hg_nn y) z
    _ = ∫ z in Set.Icc X (4 * X), g z := by
        rw [one_mul, MeasureTheory.integral_indicator measurableSet_Icc]

lemma setIntegral_Icc_X_4X_split {X : ℝ} (hX : 0 < X) (g : ℝ → ℝ)
    (hg_int1 : IntegrableOn g (Set.Icc X (2 * X)))
    (hg_int2 : IntegrableOn g (Set.Icc (2 * X) (4 * X))) :
    (∫ z in Set.Icc X (4 * X), g z) =
      (∫ z in Set.Icc X (2 * X), g z) + (∫ z in Set.Icc (2 * X) (4 * X), g z) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hunion : Set.Ioc X (2 * X) ∪ Set.Ioc (2 * X) (4 * X) = Set.Ioc X (4 * X) :=
    Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hdisj : Disjoint (Set.Ioc X (2 * X)) (Set.Ioc (2 * X) (4 * X)) := by
    rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.2, hz2.1]
  rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    (hg_int1.mono_set Set.Ioc_subset_Icc_self) (hg_int2.mono_set Set.Ioc_subset_Icc_self)]

lemma finsum_block_eq_zero_sum (Z : Finset ℂ) (Tcut : ℝ)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ Tcut ∧ riemannZeta s = 0)
    (hRH : RiemannHypothesis)
    {a T : ℝ} (ha : 0 ≤ a) (hTcut : T ≤ Tcut) (x : ℝ) :
    (∑ᶠ y : ℝ, if a < y ∧ y ≤ T then
      ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) else 0) =
      ∑ ρ ∈ Z.filter (fun ρ => a < ρ.im ∧ ρ.im ≤ T),
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ)) := by
  classical
  let Z_sub := Z.filter (fun ρ => a < ρ.im ∧ ρ.im ≤ T)
  let Γ := Z_sub.image Complex.im
  let f : ℝ → ℂ := fun y => if a < y ∧ y ≤ T then
    ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
      Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) else 0
  have hsupp : Function.support f ⊆ (Γ : Set ℝ) := by
    intro y hy
    have hne : f y ≠ 0 := Function.mem_support.mp hy
    by_cases hcond : a < y ∧ y ≤ T
    · simp only [f, if_pos hcond, mul_ne_zero_iff, Nat.cast_ne_zero] at hne
      let s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      have hs_re : s.re = 1 / 2 := by simp [s]
      have hs_im : s.im = y := by simp [s]
      have hs1 : s ≠ 1 := fun h => by
        have := congrArg Complex.re h
        rw [hs_re] at this; norm_num at this
      have hana : AnalyticAt ℂ riemannZeta s :=
        Complex.analyticAt_iff_eventually_differentiableAt.mpr
          (Filter.eventually_of_mem (isOpen_ne.mem_nhds hs1) fun w hw => differentiableAt_riemannZeta hw)
      have hz0 : riemannZeta s = 0 := by
        by_contra hnz
        have hord := hana.analyticOrderAt_eq_zero.mpr hnz
        exact hne.1 (by change analyticOrderNatAt riemannZeta s = 0; simp [analyticOrderNatAt, hord])
      have hsZ : s ∈ Z := (hZ s).mpr ⟨by rw [hs_re]; norm_num, by rw [hs_re]; norm_num,
        by rw [hs_im, abs_of_pos (by linarith [hcond.1])]; linarith [hcond.2], hz0⟩
      have hsSub : s ∈ Z_sub := Finset.mem_filter.mpr ⟨hsZ, by rw [hs_im]; exact hcond⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hsSub, hs_im⟩)
    · exfalso; exact hne (if_neg hcond)
  have hfin : (∑ᶠ y : ℝ, f y) = ∑ y ∈ Γ, f y :=
    finsum_eq_sum_of_support_subset f hsupp
  rw [hfin]
  have hΓ_eq : ∑ y ∈ Γ, f y = ∑ y ∈ Γ,
      ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hy
    have hcond := (Finset.mem_filter.mp hρ).2
    exact if_pos hcond
  rw [hΓ_eq]
  symm
  refine Finset.sum_bij (fun ρ _ => ρ.im)
    (fun ρ hρ => Finset.mem_image_of_mem _ hρ)
    (fun ρ₁ hρ₁ ρ₂ hρ₂ him => ?_)
    (fun y hy => by
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨ρ, hρ, rfl⟩)
    (fun ρ hρ => ?_)
  · have h1 := (hZ ρ₁).mp (Finset.mem_filter.mp hρ₁).1
    have h2 := (hZ ρ₂).mp (Finset.mem_filter.mp hρ₂).1
    have hre1 : ρ₁.re = 1 / 2 := re_eq_half_of_rh hRH h1.1 h1.2.1 (by simpa [DirichletCharacter.LFunction_modOne_eq] using h1.2.2.2)
    have hre2 : ρ₂.re = 1 / 2 := re_eq_half_of_rh hRH h2.1 h2.2.1 (by simpa [DirichletCharacter.LFunction_modOne_eq] using h2.2.2.2)
    exact Complex.ext (by rw [hre1, hre2]) him
  · have h1 := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
    have hre : ρ.re = 1 / 2 := re_eq_half_of_rh hRH h1.1 h1.2.1 (by simpa [DirichletCharacter.LFunction_modOne_eq] using h1.2.2.2)
    have hρeq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by
      apply Complex.ext <;> simp [hre]
    rw [hρeq]

lemma idx_subset_of_le {Y₁ Y₂ : ℝ} (hY₁ : 2 ≤ Y₁) (hY : Y₁ ≤ Y₂) :
    Finset.Ico 2 ⌈Real.sqrt (Real.log Y₁ / 6)⌉₊ ⊆
      Finset.Ico 2 ⌈Real.sqrt (Real.log Y₂ / 6)⌉₊ := by
  intro m hm
  simp only [Finset.mem_Ico] at hm ⊢
  refine ⟨hm.1, hm.2.trans_le ?_⟩
  apply Nat.ceil_mono
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hY) (by norm_num)

lemma lo_le_of_le {X Y : ℝ} {m : ℕ} (hX : 0 < X) (hXY : X ≤ Y) :
    2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * X ^ (1 / (m : ℝ)) ≤
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ)) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow hX.le hXY (by positivity)

lemma hi_le_of_le {Y X₂ : ℝ} {m : ℕ} (hY : 0 < Y) (hYX : Y ≤ X₂) :
    512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ)) ≤
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * X₂ ^ (1 / (m : ℝ)) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow hY.le hYX (by positivity)

lemma log_two_X_ge_one {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.log (2 * X) := by
  have h4 : (4 : ℝ) ≤ 2 * X := by linarith
  have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (h1.trans h4)

lemma log_eight_X_le_two_l {X : ℝ} (hX : 2 ≤ X) :
    Real.log (8 * X) ≤ 2 * Real.log (2 * X) := by
  have h8X : 8 * X ≤ (2 * X) ^ 2 := by nlinarith
  calc Real.log (8 * X) ≤ Real.log ((2 * X) ^ 2) := Real.log_le_log (by positivity) h8X
    _ = 2 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num

lemma X_mul_l_sq_le_V {X H : ℝ} (hX : 2 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X) :
    let l := Real.log (2 * X)
    let T := X / H
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    X * l ^ 2 ≤ V := by
  intro l T lo hi idx V
  have hl1 : 1 ≤ l := log_two_X_ge_one hX
  have hl0 : 0 ≤ l := by linarith
  have hsum_nn : 0 ≤ ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
      (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
    refine Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_min (Real.sqrt_nonneg _) ?_))
    have hhi_nn : 0 ≤ hi (2 * X) m := by dsimp [hi]; positivity
    have hT_nn : 0 ≤ T := by dsimp [T]; positivity
    exact div_nonneg (by linarith) hT_nn
  have hV_ge : H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H))) ≤ V := by
    dsimp only [V]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans ?_ hV_ge
  rcases le_or_gt H (l ^ 2) with hle | hgt
  · have h1 : 1 ≤ Real.sqrt (l ^ 2 / H) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr hle)
    rw [min_eq_left h1, mul_one]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg l)
  · have h1 : Real.sqrt (l ^ 2 / H) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr hgt.le)
    rw [min_eq_right h1, Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl0]
    have hsqrtH : l ≤ Real.sqrt H := by
      rw [← Real.sqrt_sq hl0]
      exact Real.sqrt_le_sqrt hgt.le
    have hrewrite : H * X * (l ^ 2 * (l / Real.sqrt H)) = Real.sqrt H * l * (X * l ^ 2) := by
      have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt (by positivity)
      have hne : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc H * X * (l ^ 2 * (l / Real.sqrt H))
          = (Real.sqrt H * Real.sqrt H) * X * (l ^ 2 * (l / Real.sqrt H)) := by rw [hsq]
        _ = Real.sqrt H * l * (X * l ^ 2) := by field_simp [hne]
    rw [hrewrite]
    have hfac : 1 ≤ Real.sqrt H * l := one_le_mul_of_one_le_of_one_le (hl1.trans hsqrtH) hl1
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (sq_nonneg l)) hfac

lemma H_X_l_le_V {X H : ℝ} (hX : 2 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X) :
    let l := Real.log (2 * X)
    let T := X / H
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    H * X * l ≤ V := by
  intro l T lo hi idx V
  dsimp only [V]
  have hu_nn : 0 ≤ l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) :=
    mul_nonneg (sq_nonneg _) (le_min zero_le_one (Real.sqrt_nonneg _))
  have hsum_nn : 0 ≤ ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
      (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
    refine Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_min (Real.sqrt_nonneg _) ?_))
    have hhi_nn : 0 ≤ hi (2 * X) m := by dsimp [hi]; positivity
    have hT_nn : 0 ≤ T := by dsimp [T]; positivity
    exact div_nonneg (by linarith) hT_nn
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma geom_inv_sqrt2_sum_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / Real.sqrt 2) ^ k ≤ 4 := by
  have hr_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hr_le : 1 / Real.sqrt 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    have h16 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hgeom : ∑ k ∈ Finset.range m, (1 / Real.sqrt 2) ^ k ≤
      ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr_pos.le hr_le k
  refine hgeom.trans ?_
  rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m := by positivity
  rw [show ((3 / 4 : ℝ) ^ m - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ m) by ring]
  linarith

lemma geom_inv_sqrt2_tail_sum_le (k₀ m : ℕ) :
    ∑ k ∈ Finset.Ico k₀ m, (1 / Real.sqrt 2) ^ k ≤ 4 * (1 / Real.sqrt 2) ^ k₀ := by
  by_cases hle : k₀ ≤ m
  · have hbij : ∑ k ∈ Finset.Ico k₀ m, (1 / Real.sqrt 2) ^ k =
        (1 / Real.sqrt 2) ^ k₀ * ∑ j ∈ Finset.range (m - k₀), (1 / Real.sqrt 2) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - k₀)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun a ha b hb hab => by
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun j hj => ⟨j + k₀, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk => by
          have := Finset.mem_Ico.mp hk
          rw [← pow_add, Nat.add_sub_cancel' this.1])
    rw [hbij, mul_comm ((1 / Real.sqrt 2) ^ k₀)]
    exact mul_le_mul_of_nonneg_right (geom_inv_sqrt2_sum_le _) (by positivity)
  · rw [Finset.Ico_eq_empty_of_le (not_le.mp hle).le, Finset.sum_empty]
    positivity

lemma geom_inv_two_sqrt2_sum_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (Real.sqrt 2 / 4) ^ k ≤ 2 := by
  have hr_pos : 0 < Real.sqrt 2 / 4 := by positivity
  have hr_le : Real.sqrt 2 / 4 ≤ 1 / 2 := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hgeom : ∑ k ∈ Finset.range m, (Real.sqrt 2 / 4) ^ k ≤
      ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr_pos.le hr_le k
  refine hgeom.trans ?_
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  rw [show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ m) by ring]
  linarith


end TriangleLogSavingSZ4

end
