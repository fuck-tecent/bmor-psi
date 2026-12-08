import Conjectures.TwinPrimes.ChenMidRangeGrh.Core1B

section
namespace BuchstabSwitchingK2.FiniteSlabs
open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula
open scoped BigOperators
noncomputable section
theorem LFunction_inv_eq_conj {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction ψ⁻¹ s = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ s)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ z))
  have hg_diff : Differentiable ℂ g := fun z => by
    have hL := (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ z)).hasDerivAt
    have hG : HasDerivAt g (starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ z))) z := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h1 := hasDerivAt_iff_tendsto_slope.mp hL
      have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
      have hmap : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun h => hw ((starRingEnd ℂ).injective h)
      have hcomp := (hcont.tendsto _).comp (h1.comp hmap)
      refine hcomp.congr fun w => ?_
      simp only [Function.comp_def, slope_def_field, g, map_div₀, map_sub, Complex.conj_conj]
    exact hG.differentiableAt
  have han1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ⁻¹) Set.univ :=
    (DirichletCharacter.differentiable_LFunction hψinv).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have heq_right : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction ψ⁻¹ z = g z := by
    intro z hz
    have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp [g]
    rw [DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hz, DirichletCharacter.LFunction_eq_LSeries ψ hz']
    unfold LSeries
    have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hz'
    have hconj : HasSum (fun n : ℕ => starRingEnd ℂ (LSeries.term ((fun n : ℕ => ψ n)) (starRingEnd ℂ z) n))
        (starRingEnd ℂ (∑' n : ℕ, LSeries.term ((fun n : ℕ => ψ n)) (starRingEnd ℂ z) n)) :=
      hsum.hasSum.map (starRingEnd ℂ) Complex.continuous_conj
    have hterm : (fun n : ℕ => starRingEnd ℂ (LSeries.term ((fun n : ℕ => ψ n)) (starRingEnd ℂ z) n)) =
        fun n : ℕ => LSeries.term ((fun n : ℕ => (ψ⁻¹) n)) z n := by
      ext n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, map_div₀]
        congr 1
        · exact dirichlet_conj_eq_inv ψ n
        · have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
            ← Complex.exp_conj, map_mul, Complex.conj_conj]
          congr 2
          have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
              Complex.ofReal_log (Nat.cast_nonneg n)]
          rw [hlog, Complex.conj_ofReal]
    rw [hterm] at hconj
    exact hconj.tsum_eq
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), DirichletCharacter.LFunction ψ⁻¹ z = g z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    have hev : ∀ᶠ z in 𝓝[≠] (2 : ℂ), DirichletCharacter.LFunction ψ⁻¹ z = g z :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) (fun z hz => heq_right z hz)
    exact hev.frequently
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 isPreconnected_univ (Set.mem_univ 2) hfreq (Set.mem_univ s)
theorem logDeriv_LFunction_inv_eq_conj {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    deriv (DirichletCharacter.LFunction ψ⁻¹) s / DirichletCharacter.LFunction ψ⁻¹ s =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s) /
        DirichletCharacter.LFunction ψ (starRingEnd ℂ s)) := by
  have hfun : DirichletCharacter.LFunction ψ⁻¹ =
      fun z => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ z)) :=
    funext (LFunction_inv_eq_conj ψ hψ)
  have hder : deriv (DirichletCharacter.LFunction ψ⁻¹) s =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s)) := by
    rw [hfun]
    have hL := (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ s)).hasDerivAt
    have hG : HasDerivAt (fun z => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ z)))
        (starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s))) s := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h1 := hasDerivAt_iff_tendsto_slope.mp hL
      have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
      have hmap : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] s) (𝓝[≠] (starRingEnd ℂ s)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(hcont.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun h => hw ((starRingEnd ℂ).injective h)
      have hcomp := (hcont.tendsto _).comp (h1.comp hmap)
      refine hcomp.congr fun w => ?_
      simp only [Function.comp_def, slope_def_field, map_div₀, map_sub, Complex.conj_conj]
    exact hG.deriv
  rw [hder, LFunction_inv_eq_conj ψ hψ s, map_div₀]
lemma completedLFunction_logDeriv_eq_right' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    exact ((eq_div_iff (gammaFactor_ne_zero_of_re_pos' ψ hw)).mp h1).symm
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiable_LFunction hψ s
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s :=
    (differentiableOn_gammaFactor_rightHalf' ψ).differentiableAt (hopen.mem_nhds hs)
  have hg_ne := gammaFactor_ne_zero_of_re_pos' ψ hs
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne hg_ne hd_L hd_g, logDeriv_apply, logDeriv_apply]
lemma completedLFunction_neg_logDeriv_eq_one_sub' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {w : ℂ} (hw : DirichletCharacter.completedLFunction ψ w ≠ 0) :
    -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hfe_fun : (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) =
      fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u := by
    ext u
    simpa [mul_assoc] using hprim.completedLFunction_one_sub u
  have hlhs_ld : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) := by
    have hcomp := logDeriv_comp (f := DirichletCharacter.completedLFunction ψ)
      (g := fun u : ℂ => 1 - u) (x := z)
      (DirichletCharacter.differentiable_completedLFunction hψ (1 - z))
      ((differentiableAt_const 1).sub differentiableAt_id)
    have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
      (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
    change logDeriv (DirichletCharacter.completedLFunction ψ ∘ fun u : ℂ => 1 - u) z = _
    rw [hcomp, hd_sub, h1z, logDeriv_apply]; ring
  have hrhs_ne : (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ z) ≠ 0 := by
    have hval := congrFun hfe_fun z
    rwa [← h1z, hval] at hw
  have hp1_ne : (f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, zero_mul])
  have hp2_ne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, mul_zero])
  have hd_pow : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2))
      ((f : ℂ) ^ (z - 1 / 2) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hf_ne)).congr_deriv ?_
    dsimp only [id]
    have hcast : ((f : ℝ) : ℂ) = (f : ℂ) := by norm_cast
    rw [← hcast, ← Complex.ofReal_log (Nat.cast_nonneg f)]; ring
  have hd_p1 : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ)
      (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (hd_pow.mul_const (DirichletCharacter.rootNumber ψ)).congr_deriv ?_; ring
  have hld_eq : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      logDeriv (fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u) z := by
    rw [hfe_fun]
  rw [← hlhs_ld, hld_eq,
    logDeriv_fun_mul z hp1_ne hp2_ne hd_p1.differentiableAt
      (DirichletCharacter.differentiable_completedLFunction hψinv z)]
  have h1 : logDeriv (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) z =
      (Real.log (f : ℝ) : ℂ) := by
    rw [logDeriv_apply, hd_p1.deriv, mul_div_cancel_left₀ _ hp1_ne]
  rw [h1, logDeriv_apply]
lemma completedLFunction_eq_zero_iff_crit' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (s : ℂ) :
    DirichletCharacter.completedLFunction ψ s = 0 ↔
      (s.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ s = 0) := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  constructor
  · intro hc0
    rcases lt_or_ge 0 s.re with hs_pos | hs_np
    · have hLz : DirichletCharacter.LFunction ψ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1), hc0, zero_div]
      have hs_lt1 : s.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hLz
      exact ⟨hPrimLine f ψ hprim s hs_pos hs_lt1 hLz, hLz⟩
    · exfalso
      have h1s_ge1 : 1 ≤ (1 - s).re := by simp; linarith
      have h1s_pos : 0 < (1 - s).re := by linarith
      have hfe := hprim.completedLFunction_one_sub (1 - s)
      rw [show (1 : ℂ) - (1 - s) = s by ring] at hfe
      rw [hc0] at hfe
      have hL2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
      have hcomp2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)] at hL2
        exact fun h0 => hL2 (by rw [h0, zero_div])
      have hrne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hcomp2 hfe2
      have hfpow_ne : (f : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => (Nat.cast_ne_zero.mpr (NeZero.ne f)) h.1
      have hinv0 : DirichletCharacter.completedLFunction ψ⁻¹ (1 - s) = 0 :=
        (mul_eq_zero.mp hfe.symm).resolve_left (mul_ne_zero hfpow_ne hrne)
      have hLinv0 : DirichletCharacter.LFunction ψ⁻¹ (1 - s) = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (Or.inr hf1),
          hinv0, zero_div]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) h1s_ge1 hLinv0
  · rintro ⟨hhalf, hLz⟩
    have hs_pos : 0 < s.re := by linarith
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)
    rw [hLz] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right (gammaFactor_ne_zero_of_re_pos' ψ hs_pos)
theorem norm_logDeriv_LFunction_three_halves_le {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 20 := by
  have hs1 : 1 < s.re := by linarith
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1] at hL
  rw [← norm_neg, ← neg_div, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      have hχ1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      have hrp : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
      calc ‖χ n‖ * Λ n / (n : ℝ) ^ s.re
          ≤ 1 * Λ n / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hχ1 ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
        _ = Λ n / (n : ℝ) ^ s.re := by rw [one_mul]
        _ ≤ Λ n / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hrp
  have hle_tsum := (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hpt hsum_dom)
  have h20 : (∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) ≤ 20 := by
    have hpt2 : ∀ j : ℕ, (Λ (j + 2) : ℝ) / (((j + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
        16 * (1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
      intro j
      have hn_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      have hk_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((j + 2 : ℕ) : ℝ) ≤ 4 * ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hn_pos] at h; linarith
      have h1 : (Λ (j + 2) : ℝ) / (((j + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
          4 / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) := by
        have hsplit : ((j + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
            ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
        have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans hlog
        nlinarith [Real.rpow_pos_of_pos hn_pos (5 / 4 : ℝ)]
      have h2 : 1 / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) ≤
          4 * (1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
        set a : ℝ := ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        set b : ℝ := ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos hk_pos _
        have hb_pos : 0 < b := Real.rpow_pos_of_pos hn_pos _
        have hab : a ≤ b := Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ (j + 1)) (by norm_num)
        have ha4 : a ^ 4 = ((j + 1 : ℕ) : ℝ) := by
          dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        have hb4 : b ^ 4 = ((j + 2 : ℕ) : ℝ) := by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hb5 : ((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ) = b ^ 5 := by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hdiff4 : b ^ 4 - a ^ 4 = 1 := by rw [ha4, hb4]; push_cast; ring
        have hfac : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
        have hcub : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
          have hsq1 : a ^ 2 ≤ b ^ 2 := by nlinarith
          have hsq2 : a ^ 3 ≤ b ^ 3 := by nlinarith
          nlinarith
        have h1_le : 1 ≤ 4 * b ^ 3 * (b - a) := by
          rw [← hdiff4, hfac]
          have hba : 0 ≤ b - a := sub_nonneg.mpr hab
          nlinarith
        rw [hb5, div_le_iff₀ (by positivity)]
        have hsub_eq : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
        rw [hsub_eq]
        have hmul : 4 * ((b - a) / (a * b)) * b ^ 5 = (4 * b ^ 3 * (b - a)) * (b / a) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hmul]
        have hba1 : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
        nlinarith
      have h4eq : (4 : ℝ) / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) =
          4 * (1 / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ))) := by ring
      linarith
    have htele1 : HasSum (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) -
        1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
            (1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
            1 - 1 / ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
          have hr : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
              (by simpa [Nat.cast_add] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hr
        simpa [sub_zero] using tendsto_const_nhds.sub hlim
      · intro j
        have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have hle : ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ (j + 1)) (by norm_num)
        linarith [one_div_le_one_div_of_le h1 hle]
    have htele := htele1.mul_left 16
    rw [← hsum_dom.sum_add_tsum_nat_add 2]
    have h01 : ∑ n ∈ Finset.range 2, (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, zero_add]
    have hts := ((summable_nat_add_iff 2).mpr hsum_dom).tsum_le_tsum hpt2 htele.summable
    rw [htele.tsum_eq] at hts
    linarith
  exact hle_tsum.trans h20
private lemma log_le_rpow_quarter' {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h; linarith
private lemma tendsto_log_sq_div_sq_zero (A B : ℝ) :
    Tendsto (fun M : ℕ => (A + B * Real.log ((M : ℝ) + 3)) ^ 2 / ((M : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => (|A| + 4 * |B| + 4 * |B|) ^ 2 * ((1 / (M : ℝ)) * (1 / (M : ℝ) ^ (1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun M : ℕ => 1 / (M : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    simpa using (ha.mul hb).const_mul ((|A| + 4 * |B| + 4 * |B|) ^ 2)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hlog : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1' := log_le_rpow_quarter' (show 0 < (M : ℝ) + 3 by positivity)
    have hle : (M : ℝ) + 3 ≤ 16 * (M : ℝ) := by linarith
    have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le]
      have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]
    have hr := (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans_eq h16
    linarith
  have hMq : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hM1 (by norm_num)
  have habs : |A + B * Real.log ((M : ℝ) + 3)| ≤ (|A| + 8 * |B|) * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have htri := abs_add_le A (B * Real.log ((M : ℝ) + 3))
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
    have hA' : |A| ≤ |A| * (M : ℝ) ^ (1 / 4 : ℝ) := le_mul_of_one_le_right (abs_nonneg A) hMq
    have hB' : |B| * Real.log ((M : ℝ) + 3) ≤ 8 * |B| * (M : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith [abs_nonneg B]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq : (A + B * Real.log ((M : ℝ) + 3)) ^ 2 ≤
      (|A| + 4 * |B| + 4 * |B|) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h1' : (A + B * Real.log ((M : ℝ) + 3)) ^ 2 = |A + B * Real.log ((M : ℝ) + 3)| ^ 2 :=
      (sq_abs _).symm
    have h2' := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h3' : ((|A| + 8 * |B|) * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        (|A| + 4 * |B| + 4 * |B|) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
      ring
    linarith
  have hden : (M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2 = (1 / (M : ℝ)) * (1 / (M : ℝ) ^ (1 / 2 : ℝ)) := by
    have hM2 : (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have hsr : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      nlinarith
    have hMh_ne : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
    rw [hM2]; field_simp [hM_pos.ne', hMh_ne]
  calc (A + B * Real.log ((M : ℝ) + 3)) ^ 2 / (M : ℝ) ^ 2
      ≤ ((|A| + 4 * |B| + 4 * |B|) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsq (sq_nonneg _)
    _ = (|A| + 4 * |B| + 4 * |B|) ^ 2 * ((M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2) := by ring
    _ = (|A| + 4 * |B| + 4 * |B|) ^ 2 * ((1 / (M : ℝ)) * (1 / (M : ℝ) ^ (1 / 2 : ℝ))) := by rw [hden]
private lemma mem_closedBall_strip_of_crit' {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
  rw [mem_closedBall, dist_eq_norm]
  have hfl1 : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
  have hfl2 : ρ.im < (Int.floor ρ.im : ℝ) + 1 := Int.lt_floor_add_one ρ.im
  have him : |ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, sub_im, add_im, mul_im, hre]
    have him2 : (ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2))]
    norm_num at him2 ⊢; nlinarith
  nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]
private lemma floor_im_mem_Icc_of_bound {M : ℕ} {T' y : ℝ}
    (hTM2 : T' ≤ (M : ℝ) + 1) (hy1 : -T' < y) (hy2 : y < T') :
    Int.floor y ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
  rw [Finset.mem_Icc]
  constructor
  · have h1 : (-(M : ℤ) - 1 : ℤ) ≤ y := by push_cast; linarith
    exact Int.le_floor.mpr h1
  · have hlt : Int.floor y < (M : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
private lemma eventually_abs_im_lt_natCast' (S : Finset ℂ) :
    ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ S, |ρ.im| < (M : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a.im|, ih] with M ha hs ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρs
    · exact ha
    · exact hs ρ hρs
private lemma completedLFunction_horizontal_bound {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {M : ℕ} (hM4 : 4 ≤ M) {σ₁ T' : ℝ} (hσ1_leM : σ₁ ≤ (M : ℝ))
    (hTM1 : (M : ℝ) ≤ T') (hTM2 : T' ≤ (M : ℝ) + 1)
    (hTM_hor : ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) :
    ∀ (xr yr : ℝ), 1 - σ₁ ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      DirichletCharacter.completedLFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.completedLFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3100 * ((Real.log (f : ℝ) + Real.log (680 : ℝ) + 30) +
            2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hM4R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have hT'_pos : 0 < T' := by linarith
  set B : ℝ := (Real.log (f : ℝ) + Real.log (680 : ℝ) + 30) +
      2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)
  have hlog680_nn : 0 ≤ Real.log (680 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogM_nn : 0 ≤ Real.log ((M : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hB_ge10 : 10 ≤ B := by dsimp [B]; linarith
  have hB_ge1 : 1 ≤ B := by linarith
  have hlogf_leB : Real.log (f : ℝ) ≤ B := by dsimp [B]; linarith
  have hright_half : ∀ (xr yr : ℝ), 1 / 2 ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      ∀ (χ : DirichletCharacter ℂ f), (χ = ψ ∨ χ = ψ⁻¹) →
        DirichletCharacter.completedLFunction χ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction χ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.completedLFunction χ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3050 * B ^ 2 := by
    intro xr yr hxr1 hxr2 hyr χ hχ
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hχ_ne1 : χ ≠ 1 := by rcases hχ with rfl | rfl; exact hψ; exact hψinv
    have hf1_ne : f ≠ 1 := level_ne_one_of_ne_one' χ hχ_ne1
    have hz_re_pos : 0 < z.re := by simp [z]; linarith
    have hL_ne_and_bd : DirichletCharacter.LFunction χ z ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      by_cases hxr32 : xr ≤ 3 / 2
      · rcases hχ with rfl | rfl
        · exact hTM_hor xr yr (by linarith) hxr32 hyr
        · have hyr' : -yr = T' ∨ -yr = -T' := by
            rcases hyr with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (neg_neg T')
          have h := hTM_hor xr (-yr) (by linarith) hxr32 hyr'
          have hzc : starRingEnd ℂ z = (xr : ℂ) + ((-yr : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp [z]
          refine ⟨?_, ?_⟩
          · rw [LFunction_inv_eq_conj ψ hψ z, hzc]
            intro h0; exact h.1 ((starRingEnd ℂ).injective (by simpa using h0))
          · rw [logDeriv_LFunction_inv_eq_conj ψ hψ z, hzc, norm_conj]
            exact h.2
      · have hge32 : 3 / 2 ≤ z.re := by simp [z]; linarith
        refine ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by linarith), ?_⟩
        have h20 := norm_logDeriv_LFunction_three_halves_le χ hge32
        have hlog_ge : 1 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) := by
          have h680 : Real.exp 1 ≤ 680 * ((M : ℝ) + 3) := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h680
          rw [Real.log_exp] at this; linarith
        have hsq_ge : 1 ≤ (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
          simpa using pow_le_pow_left₀ zero_le_one hlog_ge 2
        linarith
    have hcomp_ne : DirichletCharacter.completedLFunction χ z ≠ 0 := by
      intro h0
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hf1_ne)
      rw [h0, zero_div] at h1
      exact hL_ne_and_bd.1 h1
    refine ⟨hcomp_ne, ?_⟩
    rw [completedLFunction_logDeriv_eq_right' χ hχ_ne1 hz_re_pos hL_ne_and_bd.1]
    have hg_bd := norm_logDeriv_gammaFactor_le_log χ (s := z) (by simp [z]; linarith)
    have hnz : 2 + ‖z‖ ≤ 2 * ((M : ℝ) + 3) ^ 2 := by
      have hz_le : ‖z‖ ≤ xr + |yr| := by
        have := norm_add_le (xr : ℂ) ((yr : ℂ) * I)
        simpa [z, Complex.norm_real, abs_of_pos (show 0 < xr by linarith)] using this
      have hy_le : |yr| ≤ (M : ℝ) + 1 := by
        rcases hyr with rfl | rfl
        · rw [abs_of_pos hT'_pos]; exact hTM2
        · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM2
      nlinarith
    have hlog_z : Real.log (2 + ‖z‖) ≤ Real.log 2 + 2 * Real.log ((M : ℝ) + 3) := by
      calc Real.log (2 + ‖z‖)
          ≤ Real.log (2 * ((M : ℝ) + 3) ^ 2) := Real.log_le_log (by positivity) hnz
        _ = Real.log 2 + Real.log (((M : ℝ) + 3) ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + 2 * Real.log ((M : ℝ) + 3) := by rw [Real.log_pow]; push_cast; ring
    have hlog_680 : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤ B := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      dsimp [B]; linarith
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z)
      (deriv (DirichletCharacter.gammaFactor χ) z / DirichletCharacter.gammaFactor χ z)
    have hsq1 : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hlogf_nn (Real.log_nonneg (by linarith))) hlog_680 2
    have hB_le_sq : B ≤ B ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hB_ge1 (by linarith : 0 ≤ B)
    have hg_lin : 6 + (5 / 2 : ℝ) * Real.log (2 + ‖z‖) ≤ 50 * B ^ 2 := by
      have h1 : 6 + (5 / 2 : ℝ) * Real.log (2 + ‖z‖) ≤ 6 + (5 / 2 : ℝ) * (Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) := by
        linarith
      have h2 : 6 + (5 / 2 : ℝ) * (Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ≤ 5 * B := by
        dsimp [B]; linarith
      linarith
    linarith [hL_ne_and_bd.2]
  intro xr yr hxr1 hxr2 hyr
  rcases le_or_gt (1 / 2 : ℝ) xr with hge | hlt
  · have h := hright_half xr yr hge hxr2 hyr ψ (Or.inl rfl)
    have hB2_nn : 0 ≤ B ^ 2 := sq_nonneg B
    exact ⟨h.1, by linarith [h.2]⟩
  · have h1x1 : 1 / 2 ≤ 1 - xr := by linarith
    have h1x2 : 1 - xr ≤ σ₁ := by linarith
    have hyr' : -yr = T' ∨ -yr = -T' := by
      rcases hyr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have h := hright_half (1 - xr) (-yr) h1x1 h1x2 hyr' ψ⁻¹ (Or.inr rfl)
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have h1z : 1 - z = ((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have hcomp_ne : DirichletCharacter.completedLFunction ψ z ≠ 0 := by
      intro h0
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine z).mp h0).1
      simp [z] at this; linarith
    refine ⟨hcomp_ne, ?_⟩
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_ne
    rw [h1z] at hfe
    rw [← norm_neg, hfe]
    have htri := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ (((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I))
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri
    have hB_le_sq : B ≤ B ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hB_ge1 (by linarith : 0 ≤ B)
    linarith [h.2]
private lemma completedLFunction_two_pole_vertical_right {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1)
    {a₁ a₂ t σ₁ R T' : ℝ} (hσ1_ge3 : 3 ≤ σ₁) (hR2 : 2 ≤ R)
    (hR1 : R ≤ σ₁ - a₁) (hR2' : R ≤ σ₁ - a₂) (hT' : 0 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
         1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hpt : ∀ y ∈ Set.uIcc (-T') T',
      ‖(-(deriv (DirichletCharacter.completedLFunction ψ) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂))‖ ≤
      |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2)) := by
    intro y _
    set w : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
    have hR_pos : 0 < R := by linarith
    have hw1 : w - s₁ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [w, s₁] at this; linarith
    have hw2 : w - s₂ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [w, s₂] at this; linarith
    have hL_ne : DirichletCharacter.LFunction ψ w ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [w]; linarith)
    have hcomp_bd : ‖-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)‖ ≤
        26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|) := by
      rw [norm_neg, completedLFunction_logDeriv_eq_right' ψ hψ (by simp [w]; linarith) hL_ne]
      have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := w) (by simp [w]; linarith)
      have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := w) (by simp [w]; linarith)
      have hnw : 2 + ‖w‖ ≤ (2 + σ₁) * (2 + R + |y|) := by
        have := norm_add_le (σ₁ : ℂ) ((y : ℂ) * I)
        have hw' : ‖w‖ ≤ σ₁ + |y| := by
          simpa [w, Complex.norm_real, abs_of_pos (show 0 < σ₁ by linarith)] using this
        nlinarith [abs_nonneg y]
      have hlogw : Real.log (2 + ‖w‖) ≤ Real.log (2 + σ₁) + Real.log (2 + R + |y|) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hnw
      have htri := norm_add_le
        (deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w)
        (deriv (DirichletCharacter.gammaFactor ψ) w / DirichletCharacter.gammaFactor ψ w)
      linarith
    have hK_bd : ‖1 / (w - s₁) - 1 / (w - s₂)‖ ≤ |a₁ - a₂| / (R ^ 2 + (y - t) ^ 2) := by
      have hK_eq : 1 / (w - s₁) - 1 / (w - s₂) = (s₁ - s₂) / ((w - s₁) * (w - s₂)) := by
        field_simp [hw1, hw2]; ring
      rw [hK_eq, norm_div, norm_mul]
      have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
        have heq : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hd1 : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₁‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, s₁]; nlinarith
      have hd2 : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₂‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, s₂]; nlinarith
      have hprod : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₁‖ * ‖w - s₂‖ := by
        have hsq : (R ^ 2 + (y - t) ^ 2) ^ 2 ≤ (‖w - s₁‖ * ‖w - s₂‖) ^ 2 := by
          rw [mul_pow, sq]; exact mul_le_mul hd1 hd2 (by positivity) (by positivity)
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [hnum]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    rw [norm_mul]
    have hlog_s1_nn : 0 ≤ Real.log (2 + σ₁) := Real.log_nonneg (by linarith)
    have hlog_y_nn : 0 ≤ Real.log (2 + R + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    calc ‖-(deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w)‖ * ‖1 / (w - s₁) - 1 / (w - s₂)‖
        ≤ (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) *
          (|a₁ - a₂| / (R ^ 2 + (y - t) ^ 2)) :=
          mul_le_mul hcomp_bd hK_bd (norm_nonneg _) (by positivity)
      _ = |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) := by ring
  have hcont_dom : Continuous (fun y : ℝ =>
      |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      ((continuous_const.add continuous_abs).log fun y => show 2 + R + |y| ≠ 0 by linarith [abs_nonneg y]))).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity))
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T' ≤ T')
    (Eventually.of_forall fun y hy => hpt y (Set.Ioc_subset_Icc_self hy |> fun h => by rwa [Set.uIcc_of_le (by linarith)]))
    (hcont_dom.intervalIntegrable (-T') T')
  rw [intervalIntegral.integral_const_mul] at hint_bd
  have hlog_s1_nn' : 0 ≤ Real.log (2 + σ₁) := Real.log_nonneg (by linarith)
  have hlog_bd := integral_log_div_sq_le (A := 26 + (5 / 2 : ℝ) * Real.log (2 + σ₁)) (B := 5 / 2)
    (by positivity) (by norm_num) hR2 t T' hT'
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (|a₁ - a₂| * (((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)))) :=
        mul_le_mul_of_nonneg_left
          (hint_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (abs_nonneg _)))
          (by positivity)
    _ = (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := by ring
private lemma continuous_one_div_vertical_sub (a : ℝ) (c : ℂ) (h : a ≠ c.re) :
    Continuous (fun y : ℝ => (1 : ℂ) / (((a : ℂ) + (y : ℂ) * I) - c)) := by
  have hline : Continuous (fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) - c) := by fun_prop
  have hne : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I) - c ≠ 0 := fun y h0 =>
    h (by have := congrArg Complex.re h0; simp at this; linarith)
  simp only [one_div]
  exact continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (g := Inv.inv) (f := fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) - c)
      (continuousAt_inv₀ (hne y)) (hline.continuousAt (x := y))
private lemma analyticAt_one_div_sub (a b : ℂ) (h : b ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) b := by
  have hopen : IsOpen {w : ℂ | w ≠ a} := isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) {w : ℂ | w ≠ a} :=
    fun w hw => ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const a)
      (sub_ne_zero.mpr hw)).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds h)
private lemma completedLFunction_two_pole_vertical_left {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {a₁ a₂ t σ₁ R T' : ℝ} (hσ1_ge3 : 3 ≤ σ₁) (hR2 : 2 ≤ R)
    (hL1 : R ≤ σ₁ + a₁ - 1) (hL2 : R ≤ σ₁ + a₂ - 1) (hT' : 0 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.completedLFunction ψ) (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))) *
        (1 / ((((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
         1 / ((((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (Real.log (f : ℝ) / (2 * Real.pi)) *
        ‖∫ y : ℝ in -T'..T',
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - ((a₂ : ℂ) + (t : ℂ) * I))) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - ((a₁ : ℂ) + (t : ℂ) * I))))‖ +
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf1_ne : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * K w
  have hchg : ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := -T') (b := T')
      (fun y : ℝ => G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))).symm
  have hfe_pt : ∀ y : ℝ, G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      (Real.log (f : ℝ) : ℂ) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁))) +
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
        K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)) := by
    intro y
    set w : ℂ := ((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I
    have h1w : 1 - w = (σ₁ : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [w]
    have hw_eq : w = 1 - ((σ₁ : ℂ) + (y : ℂ) * I) := by rw [← h1w]; ring
    have hw_ne0 : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
      intro h0
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp h0).1
      simp [w] at this; linarith
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hw_ne0
    rw [h1w] at hfe
    have hK_flip : K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)) =
        1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by
      dsimp [K]
      have h1 : 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by ring
      have h2 : 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) := by ring
      rw [h1, h2, div_neg, div_neg]; ring
    dsimp [G]
    rw [hfe, hw_eq, add_mul]
    conv_lhs => arg 1; rw [hK_flip]
  have hcont1 : Continuous (fun y : ℝ => (Real.log (f : ℝ) : ℂ) *
      (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))) :=
    continuous_const.mul
      ((continuous_one_div_vertical_sub σ₁ (1 - s₂) (by simp [s₂]; linarith)).sub
       (continuous_one_div_vertical_sub σ₁ (1 - s₁) (by simp [s₁]; linarith)))
  have hcont2 : Continuous (fun y : ℝ =>
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
        K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      set z : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
      have han : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ⁻¹) z :=
        (DirichletCharacter.differentiable_completedLFunction hψinv).differentiableOn.analyticOnNhd
          isOpen_univ z (Set.mem_univ z)
      have hne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 := by
        intro h0
        have hL0 : DirichletCharacter.LFunction ψ⁻¹ z = 0 := by
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ z (Or.inr hf1_ne), h0, zero_div]
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by simp [z]; linarith) hL0
      have hline_cont : ContinuousAt (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) y :=
        ((continuous_const (y := (σ₁ : ℂ))).add
          (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).continuousAt
      exact ContinuousAt.comp
        (g := fun w : ℂ => deriv (DirichletCharacter.completedLFunction ψ⁻¹) w /
          DirichletCharacter.completedLFunction ψ⁻¹ w)
        (han.deriv.differentiableAt.fun_div han.differentiableAt hne).continuousAt hline_cont
    · have hK_eq_fun : (fun y : ℝ => K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) =
          fun y : ℝ => 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) -
            1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by
        ext y; dsimp [K]
        rw [show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) by ring,
          show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) by ring,
          div_neg, div_neg]; ring
      rw [hK_eq_fun]
      exact (continuous_one_div_vertical_sub σ₁ (1 - s₂) (by simp [s₂]; linarith)).sub
        (continuous_one_div_vertical_sub σ₁ (1 - s₁) (by simp [s₁]; linarith))
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [hchg]
  simp_rw [hfe_pt]
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable (μ := volume) (-T') T')
      (hcont2.intervalIntegrable (μ := volume) (-T') T'),
    intervalIntegral.integral_const_mul, mul_add]
  have htri := norm_add_le
    ((1 / (2 * (Real.pi : ℂ))) * ((Real.log (f : ℝ) : ℂ) *
      ∫ y : ℝ in -T'..T',
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))))
    ((1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)))
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hp1 : ‖(1 / (2 * (Real.pi : ℂ))) * ((Real.log (f : ℝ) : ℂ) *
      ∫ y : ℝ in -T'..T',
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁))))‖ =
      (Real.log (f : ℝ) / (2 * Real.pi)) *
        ‖∫ y : ℝ in -T'..T',
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))‖ := by
    rw [norm_mul, norm_mul, hnorm_fac, Complex.norm_real, Real.norm_of_nonneg hlogf_nn]; ring

  have hp2 : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
    have hflip_int : (∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) =
        ∫ y : ℝ in -T'..T',
          (-(deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have h1 : 1 - s₁ = ((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [s₁]
      have h2 : 1 - s₂ = ((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [s₂]
      dsimp [K]
      rw [show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) by ring,
        show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) by ring,
        h1, h2, div_neg, div_neg]
      ring
    rw [hflip_int]
    have hbd := completedLFunction_two_pole_vertical_right ψ⁻¹ hψinv (a₁ := 1 - a₁) (a₂ := 1 - a₂) (t := -t)
      hσ1_ge3 hR2 (by linarith) (by linarith) hT'
    have habs_a : |(1 - a₁) - (1 - a₂)| = |a₁ - a₂| := by
      rw [show (1 - a₁) - (1 - a₂) = -(a₁ - a₂) by ring, abs_neg]
    rw [habs_a, abs_neg] at hbd
    exact hbd
  exact htri.trans (add_le_add (le_of_eq hp1) hp2)
private lemma tendsto_two_pole_vert_zero (dA A0 t : ℝ) (hdA : 0 ≤ dA) (hA0_ge1 : 1 ≤ A0) :
    Tendsto (fun n : ℕ =>
      (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ =>
      (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hr).const_mul _
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hlog1 : Real.log (2 + (A0 + ((n : ℝ) + 2))) ≤ 4 * ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_quarter' (show 0 < 2 + (A0 + ((n : ℝ) + 2)) by positivity)
    have h2 : 2 + (A0 + ((n : ℝ) + 2)) ≤ (1 + |t| + A0) * ((n : ℝ) + 2) := by
      nlinarith [abs_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by norm_num))
  have hlog2 : Real.log (2 + ((n : ℝ) + 2) + |t|) ≤ 4 * ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_quarter' (show 0 < 2 + ((n : ℝ) + 2) + |t| by positivity)
    have h2 : 2 + ((n : ℝ) + 2) + |t| ≤ (1 + |t| + A0) * ((n : ℝ) + 2) := by
      nlinarith [abs_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by norm_num))
  have hlog3 : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
    log_le_rpow_quarter' (by positivity)
  have hmul_rp : ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) =
      (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
    Real.mul_rpow (by linarith [abs_nonneg t]) (by positivity)
  have hge1 : 1 ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by norm_num)
  have hge1_c : 1 ≤ (1 + |t| + A0) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t| + A0) (by norm_num)
  have hbr_nn : 0 ≤ 26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + (A0 + ((n : ℝ) + 2)))
    have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 2 + ((n : ℝ) + 2) + |t|)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbr_le : 26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) ≤
      (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    rw [hmul_rp] at hlog1 hlog2
    nlinarith
  have hpow_div : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsplit : (n : ℝ) + 2 = ((n : ℝ) + 2) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hne1 : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hne2 : ((n : ℝ) + 2) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    conv_lhs => rhs; rw [hsplit]
    field_simp [hne1, hne2]
  calc (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))
      ≤ (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        ((31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _ = (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2)) := by ring
    _ = (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) := by rw [hpow_div]
theorem two_pole_residue_limit_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {a₁ a₂ : ℝ} (ha1 : a₁ ≠ 1 / 2) (ha2 : a₂ ≠ 1 / 2) (ha12 : a₁ ≠ a₂) (t : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S_zeros : Finset ℂ, S ⊆ S_zeros ∧
      (∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖(deriv (DirichletCharacter.completedLFunction ψ) ((a₁ : ℂ) + (t : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((a₁ : ℂ) + (t : ℂ) * I)) -
       (deriv (DirichletCharacter.completedLFunction ψ) ((a₂ : ℂ) + (t : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((a₂ : ℂ) + (t : ℂ) * I)) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (((a₁ : ℂ) + (t : ℂ) * I) - ρ) - 1 / (((a₂ : ℂ) + (t : ℂ) * I) - ρ))‖ ≤ ε := by
  classical
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hs12_ne : s₁ ≠ s₂ := fun h => ha12 (by have := congrArg Complex.re h; simpa [s₁, s₂] using this)
  have hs1_ne0 : DirichletCharacter.completedLFunction ψ s₁ ≠ 0 := fun h0 =>
    ha1 (by simpa [s₁] using ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₁).mp h0).1)
  have hs2_ne0 : DirichletCharacter.completedLFunction ψ s₂ ≠ 0 := fun h0 =>
    ha2 (by simpa [s₂] using ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₂).mp h0).1)

  set A0 : ℝ := max |a₁| |a₂| + 1
  have hA0_ge1 : 1 ≤ A0 := by dsimp [A0]; linarith [le_max_left |a₁| |a₂|, abs_nonneg a₁]
  have hvert_tend := tendsto_two_pole_vert_zero |a₁ - a₂| A0 t (abs_nonneg _) hA0_ge1
  obtain ⟨n₀, hn₀⟩ := (hvert_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))).exists
  set R : ℝ := (n₀ : ℝ) + 2
  set σ₁ : ℝ := A0 + R
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hσ1_ge3 : 3 ≤ σ₁ := by dsimp [σ₁]; linarith
  have hR1 : R ≤ σ₁ - a₁ := by dsimp [σ₁, A0]; linarith [le_max_left |a₁| |a₂|, le_abs_self a₁]
  have hR2' : R ≤ σ₁ - a₂ := by dsimp [σ₁, A0]; linarith [le_max_right |a₁| |a₂|, le_abs_self a₂]
  have hL1 : R ≤ σ₁ + a₁ - 1 := by dsimp [σ₁, A0]; linarith [le_max_left |a₁| |a₂|, neg_abs_le a₁]
  have hL2 : R ≤ σ₁ + a₂ - 1 := by dsimp [σ₁, A0]; linarith [le_max_right |a₁| |a₂|, neg_abs_le a₂]

  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_LFunction ψ hψ hLine (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM; exact (Classical.choose_spec (hgood M hM)).1; exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  let errLogf : ℕ → ℝ := fun M =>
    (Real.log (f : ℝ) / (2 * Real.pi)) *
      ‖∫ y : ℝ in -(Tseq M)..(Tseq M),
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))‖
  have herrLogf_tend : Tendsto errLogf atTop (𝓝 0) := by
    have h1s1 : (1 - s₁).re < σ₁ := by simp [s₁]; linarith
    have h1s2 : (1 - s₂).re < σ₁ := by simp [s₂]; linarith
    have ht := ((tendsto_vertical_two_pole_zero (1 - s₂) (1 - s₁) h1s2 h1s1).comp hTseq_top).norm
    simpa [errLogf, Function.comp_def] using ht.const_mul (Real.log (f : ℝ) / (2 * Real.pi))
  let C_hor : ℝ := (2 * σ₁ - 1) * |a₁ - a₂| / Real.pi
  let A_hor : ℝ := Real.log (f : ℝ) + Real.log (680 : ℝ) + 30
  let errHor : ℕ → ℝ := fun M =>
    C_hor * 12400 * ((A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 / ((M : ℝ) ^ 2))
  have herrHor_tend : Tendsto errHor atTop (𝓝 0) := by
    have h := tendsto_log_sq_div_sq_zero (A_hor + 2 * Real.log 2) 2
    simpa [errHor] using h.const_mul (C_hor * 12400)
  have herr_sum_tend : Tendsto (fun M => errLogf M + errHor M) atTop (𝓝 0) := by
    simpa [add_zero] using herrLogf_tend.add herrHor_tend
  let M0 : ℕ := max 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
  have hev_M : ∀ᶠ M : ℕ in atTop,
      M0 ≤ M ∧ (∀ ρ ∈ S, |ρ.im| < (M : ℝ)) ∧ errLogf M + errHor M < ε / 2 :=
    (Filter.eventually_ge_atTop M0).and
      ((eventually_abs_im_lt_natCast' S).and
        (herr_sum_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))))
  obtain ⟨M, hM, hS_M, herr_M⟩ := hev_M.exists
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : 2 ≤ M := by omega
  have hM_ge_t : 2 * |t| + 2 ≤ (M : ℝ) := by
    have h1 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have h3 : 2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3 : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast le_max_right 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
    linarith
  have hM_ge_s1 : σ₁ ≤ (M : ℝ) := by
    have h1 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : σ₁ ≤ (Nat.ceil σ₁ : ℝ) := Nat.le_ceil σ₁
    have h3 : 2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3 : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast le_max_right 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
    linarith
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM2, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM2)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_pos : 0 < T' := by linarith [abs_nonneg t]
  have hhor_comp := completedLFunction_horizontal_bound ψ hprim hψ hPrimLine hM4 hM_ge_s1 hTM1 hTM2 hTM_hor

  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => 1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc_of_bound hTM2 him1 him2,
      hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit' hhalf) hLz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hLz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hc0 := (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mpr ⟨hhalf, hLz⟩
    exact (hS_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hc0⟩
  have hS_zeros_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 :=
    fun ρ hρ => (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp ((hS_iff ρ).mp hρ).2.2.2.2
  refine ⟨S_zeros, hS_sub, hS_zeros_crit, ?_⟩
  have hs1_not_Z : s₁ ∉ S_zeros := fun h => hs1_ne0 ((hS_iff s₁).mp h).2.2.2.2
  have hs2_not_Z : s₂ ∉ S_zeros := fun h => hs2_ne0 ((hS_iff s₂).mp h).2.2.2.2
  let S_all : Finset ℂ := insert s₁ (insert s₂ S_zeros)
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * K w
  let res : ℂ → ℂ := fun p =>
    if p = s₁ then -(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁)
    else if p = s₂ then deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂
    else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * K p)
  have hrect_ne : ∀ w ∈ (Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ),
      DirichletCharacter.completedLFunction ψ w ≠ 0 ∧ w ≠ s₁ ∧ w ≠ s₂ := by
    rintro w ⟨hwR, hwS⟩
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
    rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hw1 : w ≠ s₁ := fun h => hwS (by rw [h]; exact Finset.mem_insert_self _ _)
    have hw2 : w ≠ s₂ := fun h => hwS (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    refine ⟨?_, hw1, hw2⟩
    intro h0
    have hcrit := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp h0).1
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hne := (hhor_comp w.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hw_eq : ((w.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = w := by apply Complex.ext <;> simp [← hyeq1]
      rw [hw_eq] at hne; exact hne h0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hne := (hhor_comp w.re T' hx1 hx2 (Or.inl rfl)).1
        have hw_eq : ((w.re : ℂ) + (T' : ℂ) * I) = w := by apply Complex.ext <;> simp [hyeq2]
        rw [hw_eq] at hne; exact hne h0
      · have hmemZ : w ∈ S_zeros := (hS_iff w).mpr ⟨by linarith, by linarith, hylt1, hylt2, h0⟩
        exact hwS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemZ))
  have hG_diff : DifferentiableOn ℂ G
      ((Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro w hw
    rcases hrect_ne w hw with ⟨hne0, hw1, hw2⟩
    have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) w :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ w (Set.mem_univ w)
    have hdK : DifferentiableAt ℂ K w :=
      ((differentiableAt_const 1).fun_div (differentiableAt_id.sub_const s₁) (sub_ne_zero.mpr hw1)).sub
        ((differentiableAt_const 1).fun_div (differentiableAt_id.sub_const s₂) (sub_ne_zero.mpr hw2))
    exact (((hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hne0).fun_neg).fun_mul hdK).differentiableWithinAt
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, G w = res p / (w - p) + g w := by
    intro p hp
    have hanC : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction ψ) Set.univ :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
    by_cases hp1 : p = s₁
    · subst hp1
      let F : ℂ → ℂ := fun w => -(deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w)
      have hF : AnalyticAt ℂ F s₁ :=
        ((hanC s₁ (Set.mem_univ _)).deriv.div (hanC s₁ (Set.mem_univ _)) hs1_ne0).neg
      have h2 : AnalyticAt ℂ (fun w => -(1 / (w - s₂))) s₁ :=
        (analyticAt_one_div_sub s₂ s₁ hs12_ne).neg
      refine ⟨fun w => dslope F s₁ w + F w * (-(1 / (w - s₂))),
        (hF.dslope s₁).add (hF.mul h2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₁ ≠ 0 := sub_ne_zero.mpr hw
      have hds : F w = F s₁ + (w - s₁) * dslope F s₁ w := by
        have := sub_smul_dslope F s₁ w; simpa [smul_eq_mul] using eq_add_of_sub_eq' this.symm
      have hG_split : G w = F w / (w - s₁) + F w * (-(1 / (w - s₂))) := by
        dsimp [G, K, F]; ring
      rw [hG_split, hds, add_div, mul_div_cancel_left₀ _ hne]
      simp only [res, ↓reduceIte, F]; ring
    · by_cases hp2 : p = s₂
      · subst hp2
        let F : ℂ → ℂ := fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
            DirichletCharacter.completedLFunction ψ w
        have hF : AnalyticAt ℂ F s₂ :=
          (hanC s₂ (Set.mem_univ _)).deriv.div (hanC s₂ (Set.mem_univ _)) hs2_ne0
        have h1 : AnalyticAt ℂ (fun w => 1 / (w - s₁)) s₂ :=
          analyticAt_one_div_sub s₁ s₂ hs12_ne.symm
        refine ⟨fun w => dslope F s₂ w + (-F w) * (1 / (w - s₁)),
          (hF.dslope s₂).add (hF.neg.mul h1), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w - s₂ ≠ 0 := sub_ne_zero.mpr hw
        have hds : F w = F s₂ + (w - s₂) * dslope F s₂ w := by
          have := sub_smul_dslope F s₂ w; simpa [smul_eq_mul] using eq_add_of_sub_eq' this.symm
        have hG_split : G w = F w / (w - s₂) + (-F w) * (1 / (w - s₁)) := by
          dsimp [G, K, F]; ring
        rw [hG_split, hds, add_div, mul_div_cancel_left₀ _ hne]
        simp only [res, hp1, ↓reduceIte, F]; ring
      · have hpZ : p ∈ S_zeros := by
          rcases Finset.mem_insert.mp hp with h | h
          · exact (hp1 h).elim
          · rcases Finset.mem_insert.mp h with h | h
            · exact (hp2 h).elim
            · exact h
        have hp_crit := (hS_zeros_crit p hpZ).1
        have hp_re : 0 < p.re := by linarith
        have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
          (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hopen
        have hanG : AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} :=
          (differentiableOn_gammaFactor_rightHalf' ψ).analyticOnNhd hopen
        have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
          intro hev
          have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_halfSpace_re_gt 0).isPreconnected hp_re hev (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
          have hlow := quarter_le_norm_LFunction_two_add_im ψ 0
          simp only [ofReal_zero, zero_mul, add_zero] at hlow
          rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
        obtain ⟨g₀, hg₀, hldL⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
        have hg_an : AnalyticAt ℂ
            (fun z => deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) p :=
          (hanG p hp_re).deriv.div (hanG p hp_re) (gammaFactor_ne_zero_of_re_pos' ψ hp_re)
        have hldC : ∀ᶠ w in 𝓝[≠] p,
            deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w =
              ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℕ) : ℂ) / (w - p) +
              (g₀ w + deriv (DirichletCharacter.gammaFactor ψ) w / DirichletCharacter.gammaFactor ψ w) := by
          filter_upwards [hldL, nhdsWithin_le_nhds (hopen.mem_nhds hp_re)] with w hw hw_pos
          rw [completedLFunction_logDeriv_eq_right' ψ hψ hw_pos hw.1, hw.2, add_assoc]
        have hanK : AnalyticAt ℂ K p :=
          (analyticAt_one_div_sub s₁ p hp1).sub (analyticAt_one_div_sub s₂ p hp2)
        obtain ⟨g_p, hg_p, hev_p⟩ := neg_mul_eq_residue_div_add_analytic (hg₀.add hg_an) hanK hldC
        refine ⟨g_p, hg_p, ?_⟩
        filter_upwards [hev_p] with w hw
        simp only [res, hp1, hp2, ↓reduceIte]
        exact hw
  have hres_eq := residue_rectangle_simple_poles G (1 - σ₁) σ₁ (-T') T' S_all res
    (by linarith) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact ⟨by simp [s₁]; linarith, by simp [s₁]; linarith,
          by simp [s₁]; linarith [abs_lt.mp (by linarith : |t| < T')],
          by simp [s₁]; linarith [abs_lt.mp (by linarith : |t| < T')]⟩
      · rcases Finset.mem_insert.mp h with rfl | hZ
        · exact ⟨by simp [s₂]; linarith, by simp [s₂]; linarith,
            by simp [s₂]; linarith [abs_lt.mp (by linarith : |t| < T')],
            by simp [s₂]; linarith [abs_lt.mp (by linarith : |t| < T')]⟩
        · rcases (hS_iff p).mp hZ with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hG_diff hpoles
  have hshift := contour_vertical_shift_identity (1 - σ₁) σ₁ (-T') T' G (∑ p ∈ S_all, res p) hres_eq

  have hres_ident : -(∑ p ∈ S_all, res p) =
      (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁) -
       (deriv (DirichletCharacter.completedLFunction ψ) s₂ /
          DirichletCharacter.completedLFunction ψ s₂) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
    have hs1_not : s₁ ∉ insert s₂ S_zeros := by simp [hs12_ne, hs1_not_Z]
    rw [show S_all = insert s₁ (insert s₂ S_zeros) from rfl,
      Finset.sum_insert hs1_not, Finset.sum_insert hs2_not_Z]
    have hr1 : res s₁ = -(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁) := by simp [res]
    have hr2 : res s₂ = deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ := by simp [res, hs12_ne.symm]
    have hrZ : ∑ ρ ∈ S_zeros, res ρ =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne1 : ρ ≠ s₁ := fun h => hs1_not_Z (h ▸ hρ)
      have hne2 : ρ ≠ s₂ := fun h => hs2_not_Z (h ▸ hρ)
      simp only [res, hne1, hne2, ↓reduceIte, K]
      rw [show ρ - s₁ = -(s₁ - ρ) by ring, show ρ - s₂ = -(s₂ - ρ) by ring, div_neg, div_neg]
      ring
    rw [hr1, hr2, hrZ]; ring
  have hV_right := completedLFunction_two_pole_vertical_right ψ hψ (a₁ := a₁) (a₂ := a₂) (t := t)
    hσ1_ge3 hR2 hR1 hR2' hT'_pos.le
  have hV_left := completedLFunction_two_pole_vertical_left ψ hprim hψ hPrimLine (a₁ := a₁) (a₂ := a₂) (t := t)
    hσ1_ge3 hR2 hL1 hL2 hT'_pos.le
  have hH_bd : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errHor M := by
    have hside' : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
        ‖∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1) := by
      intro yr hyr
      have habs_y : (M : ℝ) / 2 ≤ |yr - t| := by
        have hy_ge : (M : ℝ) ≤ |yr| := by
          rcases hyr with rfl | rfl
          · rw [abs_of_pos hT'_pos]; exact hTM1
          · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
        linarith [abs_sub_abs_le_abs_sub yr t]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlen : |σ₁ - (1 - σ₁)| = 2 * σ₁ - 1 := by rw [abs_of_nonneg (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun xr hxr => ?_
      rw [Set.uIoc_of_le (by linarith : 1 - σ₁ ≤ σ₁)] at hxr
      set w : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hw1 : w - s₁ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [w, s₁] at this; rw [this, abs_zero] at habs_y; linarith
      have hw2 : w - s₂ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [w, s₂] at this; rw [this, abs_zero] at habs_y; linarith
      have hcomp := (hhor_comp xr yr hxr.1.le hxr.2 hyr).2
      have hK : ‖K w‖ ≤ |a₁ - a₂| / ((M : ℝ) / 2) ^ 2 := by
        have hK_eq : K w = (s₁ - s₂) / ((w - s₁) * (w - s₂)) := by dsimp [K]; field_simp [hw1, hw2]; ring
        rw [hK_eq, norm_div, norm_mul]
        have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
          have heq : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
          rw [heq, Complex.norm_real, Real.norm_eq_abs]
        have hd1 : (M : ℝ) / 2 ≤ ‖w - s₁‖ := by
          have := Complex.abs_im_le_norm (w - s₁); simp [w, s₁] at this; linarith
        have hd2 : (M : ℝ) / 2 ≤ ‖w - s₂‖ := by
          have := Complex.abs_im_le_norm (w - s₂); simp [w, s₂] at this; linarith
        have hprod : ((M : ℝ) / 2) ^ 2 ≤ ‖w - s₁‖ * ‖w - s₂‖ := by
          rw [sq]; exact mul_le_mul hd1 hd2 (by positivity) (by linarith)
        rw [hnum]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
      dsimp [G]
      rw [norm_mul, norm_neg]
      exact mul_le_mul hcomp hK (norm_nonneg _) (by positivity)
    have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnI]
    have hsub := (norm_sub_le _ _).trans
      (add_le_add (hside' (-T') (Or.inr rfl)) (hside' T' (Or.inl rfl)))
    have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    have heq : (1 / (2 * Real.pi)) *
        ((3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1) +
         (3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1)) = errHor M := by
      dsimp [errHor, C_hor]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [Real.pi_pos.ne', hM_ne]; ring
    linarith
  rw [← hres_ident, norm_neg]
  have hsolve : ∑ p ∈ S_all, res p =
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))) := by
    linear_combination -hshift
  rw [hsolve]
  have ht1 := norm_sub_le
    (((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))
  have ht2 := norm_sub_le
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))
  have h2vert : 2 * ((|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
      (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
        (5 / 2 : ℝ) * (2 + Real.log R))) =
      (|a₁ - a₂| / Real.pi) * ((Real.pi + 32) / ((n₀ : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n₀ : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n₀ : ℝ) + 2))) := by
    dsimp [R, σ₁]; ring
  have htot : ‖((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))‖ ≤
      2 * ((|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R))) + errLogf M + errHor M := by
    have hV1 : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := hV_right
    have hV2 : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        errLogf M + (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := hV_left
    have hstep := ht1.trans (add_le_add (ht2.trans (add_le_add hV1 hV2)) hH_bd)
    linarith
  exact htot.trans (by linarith [h2vert, hn₀, herr_M])
theorem hadamard_poisson_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) ((σ : ℂ) + (t : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((σ : ℂ) + (t : ℂ) * I)).re := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs2_ne0 : DirichletCharacter.completedLFunction ψ s₂ ≠ 0 := fun h0 => by
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₂).mp h0).1
    simp [s₂] at this; linarith
  have h1s2 : 1 - s₂ = starRingEnd ℂ s₁ := by apply Complex.ext <;> simp [s₁, s₂]
  have hconj_comp : deriv (DirichletCharacter.completedLFunction ψ⁻¹) (starRingEnd ℂ s₁) /
      DirichletCharacter.completedLFunction ψ⁻¹ (starRingEnd ℂ s₁) =
      starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁) := by
    have hs1_L : DirichletCharacter.LFunction ψ s₁ ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₁]; linarith)
    have hs1_Linv : DirichletCharacter.LFunction ψ⁻¹ (starRingEnd ℂ s₁) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by simp [s₁]; linarith)
    have hgam := logDeriv_gammaFactor_conj ψ (s := s₁) (by simp [s₁]; linarith)
    have hL := logDeriv_LFunction_inv_eq_conj ψ hψ (starRingEnd ℂ s₁)
    rw [Complex.conj_conj] at hL
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₁]; linarith) hs1_L,
      completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by simp [s₁]; linarith) hs1_Linv,
      hL, ← hgam, ← map_add]
  have hrhs_eq : (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁).re -
      (deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂).re =
      Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁).re := by
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hs2_ne0
    rw [h1s2, hconj_comp] at hfe
    have hsub : deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ =
      (Real.log (f : ℝ) : ℂ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
            DirichletCharacter.completedLFunction ψ s₁ +
          starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
            DirichletCharacter.completedLFunction ψ s₁)) := by linear_combination hfe
    have hre := congrArg Complex.re hsub
    simp only [sub_re, add_re, ofReal_re, conj_re] at hre
    linarith
  have hK_crit : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 / (s₁ - ρ) - 1 / (s₂ - ρ)).re = 2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    intro ρ hρ
    have h1 : s₁ - ρ = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₁, hρ]
    have h2 : ρ - s₂ = ((σ - 1 / 2 : ℝ) : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₂, hρ]; ring
    have hre_inv : ∀ (a b : ℝ), ((1 : ℂ) / ((a : ℂ) + (b : ℂ) * I)).re = a / (a ^ 2 + b ^ 2) := by
      intro a b; rw [one_div, Complex.inv_re]; simp [Complex.normSq_apply, sq]
    rw [show s₂ - ρ = -(ρ - s₂) by ring, div_neg, sub_neg_eq_add, add_re, h1, h2, hre_inv, hre_inv]
    rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]; ring
  have hα_pos : 0 < σ - 1 / 2 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S_zeros, hS_sub, hS_crit, hbd⟩ := two_pole_residue_limit_primitive ψ hprim hψ hPrimLine
    (a₁ := σ) (a₂ := 1 - σ) (by linarith) (by linarith) (by linarith) t S hS hε
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ => by positivity
  have hre_sum : (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ))).re =
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [show (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) =
      ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, hK_crit ρ (hS_crit ρ hρ).1]
  have hneg_re : (-(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ -
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))).re ≤ ε := by
    exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  simp only [neg_re, sub_re] at hneg_re
  rw [hrhs_eq, hre_sum] at hneg_re
  linarith
end
end BuchstabSwitchingK2.FiniteSlabs
end
section
namespace BuchstabSwitchingK2.FiniteSlabs
open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula
open scoped BigOperators
noncomputable section
lemma LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) s = -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
lemma norm_logDeriv_Gammaℝ_le_log {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖deriv Complex.Gammaℝ s / s.Gammaℝ‖ ≤ 6 + (5 / 2 : ℝ) * Real.log (2 + ‖s‖) := by
  have hs0 : 0 < s.re := by linarith
  have h := norm_logDeriv_gammaFactor_le_log (1 : DirichletCharacter ℂ 1) hs
  have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
    ext w; simp [DirichletCharacter.gammaFactor]
  rwa [hgf] at h
lemma integral_inv_sq_add_le_pi_div {R : ℝ} (hR_pos : 0 < R) (t T : ℝ) :
    ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ Real.pi / R := by
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (1 / R) * Real.arctan ((y - t) / R))
      (1 / (R ^ 2 + (y - t) ^ 2)) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (y - t) / R) (1 / R) y :=
      ((hasDerivAt_id y).sub_const t).div_const R
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan ((y - t) / R))
        (1 / (1 + ((y - t) / R) ^ 2) * (1 / R)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((y - t) / R)).comp y h1
    have h3 := h2.const_mul (1 / R)
    have heq : (1 / R) * (1 / (1 + ((y - t) / R) ^ 2) * (1 / R)) = 1 / (R ^ 2 + (y - t) ^ 2) := by
      have hden : 1 + ((y - t) / R) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hden2 : R ^ 2 + (y - t) ^ 2 ≠ 0 := hden_ne y
      field_simp [hR_pos.ne', hden, hden2]
    rwa [heq] at h3
  have hcont : Continuous (fun y : ℝ => 1 / (R ^ 2 + (y - t) ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) (hcont.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two ((T - t) / R)
  have h2 := Real.neg_pi_div_two_lt_arctan ((-T - t) / R)
  have hinv_pos : 0 < 1 / R := one_div_pos.mpr hR_pos
  nlinarith [show (1 / R) * (Real.pi / 2) - (1 / R) * (-(Real.pi / 2)) = Real.pi / R by ring]
lemma analyticAt_Gammaℝ {p : ℂ} (hp : 0 < p.re) : AnalyticAt ℂ Complex.Gammaℝ p := by
  have hdG : DifferentiableOn ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
      {w : ℂ | 0 < w.re} := fun w hw => by
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w :=
      DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w :=
      (Complex.differentiableAt_Gamma (w / 2) fun m hm => by
        have := congrArg Complex.re hm; simp at this; linarith [show (0 : ℝ) < w.re from hw]).comp w
        (differentiableAt_id.div_const 2)
    exact (hd1.mul hd2).differentiableWithinAt
  have han : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) p :=
    (hdG.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) p hp
  have heq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) = Complex.Gammaℝ :=
    funext fun z => (Complex.Gammaℝ_def z).symm
  rwa [heq] at han
lemma quad_kernel_le_poisson_193 {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (1 : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  have hsimp : (50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) =
      1 / ((193 / 100 : ℝ) ^ 2 + ρ.im ^ 2) := by
    have hα : (243 / 100 - 1 / 2 : ℝ) = 193 / 100 := by norm_num
    rw [hα]; ring
  rw [hsimp]
  have hsq : ((193 / 100 : ℝ) ^ 2 + ρ.im ^ 2) ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ ^ 2 := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, Complex.re_ofNat, Complex.im_ofNat, hre, add_zero]
    nlinarith [sq_nonneg ρ.im]
  have hle : (193 / 100 : ℝ) ^ 2 + ρ.im ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) hle
lemma re_logDeriv_LFunction_243_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    (deriv (DirichletCharacter.LFunction χ) ((243 / 100 : ℝ) : ℂ) /
      DirichletCharacter.LFunction χ ((243 / 100 : ℝ) : ℂ)).re ≤ 335 / 1000 := by
  refine (Complex.re_le_norm _).trans ?_
  have hs1 : 1 < (((243 / 100 : ℝ) : ℂ)).re := by simp; norm_num
  have hls := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs1
  rw [← norm_neg, ← hls]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) ((243 / 100 : ℝ) : ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((243 / 100 : ℝ) : ℂ)) hs1
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re]
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) ((243 / 100 : ℝ) : ℂ) n‖ ≤
      (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos, ofReal_re]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans neg_logDeriv_zeta_243_le)
theorem quad_zero_sum_bound_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * Real.log (f : ℝ) - 1 / 16 := by
  have h1 : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) ((243 / 100 : ℝ) : ℂ) /
          DirichletCharacter.completedLFunction ψ ((243 / 100 : ℝ) : ℂ)).re) := by
    have hpois := hadamard_poisson_primitive ψ hprim hψ hPrimLine (σ := 243 / 100) (by norm_num) 0 S hS
    simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hpois
    calc ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖
        = ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (50 / 193 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  have hLne : DirichletCharacter.LFunction ψ ((243 / 100 : ℝ) : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp; norm_num)
  rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp) hLne, add_re,
    logDeriv_gammaFactor_eq ψ (by simp)] at h1
  have hreL := re_logDeriv_LFunction_243_le ψ
  have hpi := log_pi_gt_11447
  have hdig : (if ψ (-1) = 1 then
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)).re
    else
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re) ≤
      (-11447 / 10000 + 229 / 1000) / 2 := by
    split_ifs
    · have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith [re_digamma_1215_le]
    · have h2 : ((((243 / 100 : ℝ) : ℂ) + 1) / 2) = ((343 / 200 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith [re_digamma_1715_le]
  have hgam_re : ((if ψ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
      else
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2))).re ≤
      (-11447 / 10000 + 229 / 1000) / 2 := by
    split_ifs at hdig ⊢ <;> exact hdig
  linarith
def ordQuadKernel (u : ℝ) : ℝ :=
  if 0 < u ∧ u ≤ 1 then u * (1 - u) else 0
def ordQuadIocC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) u
def ordMellinQuad (s : ℂ) : ℂ :=
  1 / ((s + 1) * (s + 2))
def ordQuadWeight (x : ℝ) (s : ℂ) : ℂ :=
  ordMellinQuad s * (x : ℂ) ^ s
theorem ordQuadKernel_of_gt_one {u : ℝ} (hu : 1 < u) : ordQuadKernel u = 0 := by
  unfold ordQuadKernel
  simp [not_le.mpr hu]
theorem ordQuadIocC_eq_of_pos {u : ℝ} (hu : 0 < u) :
    ordQuadIocC u = (ordQuadKernel u : ℂ) := by
  unfold ordQuadIocC ordQuadKernel
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp only [Set.indicator_of_mem hmem, hu, hu1, and_self, ↓reduceIte, cpow_one]
    have h2 : (u : ℂ) ^ (2 : ℂ) = (u : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (u : ℂ) 2
    rw [h2]; push_cast; ring
  · simp [hu1]
theorem continuousAt_ordQuadIocC {u : ℝ} (hu : 0 < u) : ContinuousAt ordQuadIocC u := by
  let g : ℝ → ℂ := fun t => ((t * max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).max continuous_const))
  have hev : g =ᶠ[𝓝 u] ordQuadIocC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    rw [ordQuadIocC_eq_of_pos ht]
    dsimp [g, ordQuadKernel]
    by_cases ht1 : t ≤ 1
    · simp [ht, ht1]
    · simp [ht, ht1, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev
theorem hasMellin_ordQuadIocC {s : ℂ} (hs : -1 < s.re) :
    HasMellin ordQuadIocC s (ordMellinQuad s) := by
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h1.1 h2.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h1.2, h2.2]
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold ordMellinQuad
  field_simp [hs1, hs2]
  ring
theorem norm_ordMellinQuad_le_of_re_ge {s : ℂ} (hs : -1 / 4 ≤ s.re) :
    ‖ordMellinQuad s‖ ≤ 1 / (1 + s.im ^ 2) := by
  unfold ordMellinQuad
  rw [norm_div, norm_one, norm_mul]
  have h1sq : 9 / 16 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have h2sq : 49 / 16 + s.im ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hprod_sq : (1 + s.im ^ 2) ^ 2 ≤ (‖s + 1‖ * ‖s + 2‖) ^ 2 := by
    rw [mul_pow]
    have hmul := mul_le_mul h1sq h2sq (by positivity) (sq_nonneg _)
    nlinarith [sq_nonneg s.im]
  have hprod : 1 + s.im ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ :=
    le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod
theorem norm_ordMellinQuad_eq (s : ℂ) : ‖ordMellinQuad s‖ = 1 / ‖(s + 1) * (s + 2)‖ := by
  unfold ordMellinQuad; rw [norm_div, norm_one]
theorem norm_ordQuadWeight {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖ordQuadWeight x s‖ = ‖ordMellinQuad s‖ * x ^ s.re := by
  unfold ordQuadWeight
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
theorem ordQuadWeight_zero (x : ℝ) : ordQuadWeight x 0 = (1 / 2 : ℂ) := by
  unfold ordQuadWeight ordMellinQuad
  rw [Complex.cpow_zero]; norm_num
theorem differentiableAt_ordQuadWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (ordQuadWeight x) s := by
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hden : DifferentiableAt ℂ (fun z : ℂ => (z + 1) * (z + 2)) s :=
    (differentiableAt_id.add_const (1 : ℂ)).mul (differentiableAt_id.add_const (2 : ℂ))
  have hmel : DifferentiableAt ℂ ordMellinQuad s :=
    (differentiableAt_const (1 : ℂ)).div hden (mul_ne_zero hs1 hs2)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hmel.mul hpow
theorem analyticAt_ordQuadWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ (ordQuadWeight x) s := by
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (ordQuadWeight x) {z : ℂ | -1 < z.re} := fun z hz =>
    (differentiableAt_ordQuadWeight hx hz).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen s hs
private lemma verticalIntegrable_mellin_ordQuadIocC :
    Integrable (fun y : ℝ => mellin ordQuadIocC ((3 / 2 : ℝ) + (y : ℂ) * I)) := by
  have hm : ∀ y : ℝ, mellin ordQuadIocC (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
      ordMellinQuad (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := fun y =>
    (hasMellin_ordQuadIocC (by simp; norm_num)).2
  simp_rw [hm]
  have hs : Continuous (fun y : ℝ => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h1 : Continuous (fun y : ℝ => (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 1) := hs.add continuous_const
  have h2 : Continuous (fun y : ℝ => (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 2) := hs.add continuous_const
  have hcont : Continuous (fun y : ℝ => ordMellinQuad (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    simp_rw [ordMellinQuad, one_div]
    exact (h1.mul h2).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h := norm_ordMellinQuad_le_of_re_ge (s := ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp; norm_num)
  have him : (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [him] at h
  rwa [inv_eq_one_div]
private lemma div_cpow_neg_eq_mul_ordQuad {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x) (s : ℂ) :
    (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s * ((n : ℂ) ^ s)⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : 0 < (n : ℝ) / x := div_pos hnR hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hdiv.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hnR.le,
    Real.log_div hnR.ne' hx.ne', Complex.ofReal_sub, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring
theorem sum_Icc_eq_vertical_integral_LSeries_ordQuad
    (a : ℕ → ℂ) (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hsLine_eq : ∀ y : ℝ, sLine y = (3 / 2 : ℂ) + (y : ℂ) * I := fun y => by
    dsimp [sLine]; push_cast; rfl
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ y : ℝ, -1 < (sLine y).re := fun y => by simp [sLine]; norm_num
  have hm_eq : ∀ y : ℝ, mellin ordQuadIocC (sLine y) = ordMellinQuad (sLine y) := fun y =>
    (hasMellin_ordQuadIocC (hs_re y)).2
  have hvi : Integrable (fun y : ℝ => ordMellinQuad (sLine y)) :=
    verticalIntegrable_mellin_ordQuadIocC.congr (Eventually.of_forall fun y => hm_eq y)
  have hvi_norm : Integrable (fun y : ℝ => ‖ordMellinQuad (sLine y)‖) := hvi.norm
  have hterm_id : ∀ n : ℕ, 1 ≤ n →
      a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, LSeries.term a (sLine y) n * (ordMellinQuad (sLine y) * (x : ℂ) ^ (sLine y)) := by
    intro n hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hux : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr hn_pos) hx
    have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) ordQuadIocC hux
      (hasMellin_ordQuadIocC (by simp; norm_num)).1
      verticalIntegrable_mellin_ordQuadIocC
      (continuousAt_ordQuadIocC hux)
    rw [← ordQuadIocC_eq_of_pos hux, ← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull : a n * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) • mellin ordQuadIocC (sLine y)) =
        (1 / (2 * (Real.pi : ℂ))) *
          (a n * ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) * mellin ordQuadIocC (sLine y)) := by
      simp only [smul_eq_mul]; ring
    rw [hpull, ← integral_const_mul]
    refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hm_eq y, div_cpow_neg_eq_mul_ordQuad hn_pos hx (sLine y),
      LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)]
    simp only [div_eq_mul_inv]; ring
  have hfin_eq_tsum :
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
        ∑' n : ℕ, (if n = 0 then 0 else a n * (ordQuadKernel ((n : ℝ) / x) : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [hn0, ↓reduceIte]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : Nat.floor x < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have h1_lt : 1 < (n : ℝ) / x := (one_lt_div hx).mpr (Nat.lt_of_floor_lt hgt)
        rw [ordQuadKernel_of_gt_one h1_lt, Complex.ofReal_zero, mul_zero]
  rw [hfin_eq_tsum]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a (sLine y) n * (ordMellinQuad (sLine y) * (x : ℂ) ^ (sLine y))
  have hLHS_terms : ∀ n : ℕ,
      (if n = 0 then 0 else a n * (ordQuadKernel ((n : ℝ) / x) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, LSeries.term_zero]
    · simp only [hn0, ↓reduceIte]
      exact hterm_id n (Nat.one_le_iff_ne_zero.mpr hn0)
  simp_rw [hLHS_terms, tsum_mul_left]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  have hc2 : Continuous (fun y : ℝ => ordMellinQuad (sLine y)) := by
    have h1 : Continuous (fun y : ℝ => sLine y + 1) := hs_cont.add continuous_const
    have h2 : Continuous (fun y : ℝ => sLine y + 2) := hs_cont.add continuous_const
    simp_rw [ordMellinQuad, one_div]
    exact (h1.mul h2).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp [sLine]; norm_num))
        (Complex.ne_zero_of_re_pos (by simp [sLine]; norm_num))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    have hc1 : Continuous (fun y : ℝ => LSeries.term a (sLine y) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    have hc3 : Continuous (fun y : ℝ => (x : ℂ) ^ (sLine y)) :=
      hs_cont.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hF_norm_eq : ∀ (n : ℕ) (y : ℝ),
      ‖F n y‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ * (x ^ (3 / 2 : ℝ) * ‖ordMellinQuad (sLine y)‖) := fun n y => by
    simp only [F, norm_mul]
    have ht_norm : ‖LSeries.term a (sLine y) n‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [sLine]
    have hx_norm : ‖(x : ℂ) ^ (sLine y)‖ = x ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [sLine]
    rw [ht_norm, hx_norm]; ring
  let Cy : ℝ → ℝ := fun y => x ^ (3 / 2 : ℝ) * ‖ordMellinQuad (sLine y)‖
  have hCy_int : Integrable Cy := hvi_norm.const_mul _
  have hCy_nn : ∀ y : ℝ, 0 ≤ Cy y := fun _ => by positivity
  have hCy_meas : Measurable Cy := (continuous_const.mul hc2.norm).measurable
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ =
        ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ∫⁻ y : ℝ, ENNReal.ofReal (Cy y) := fun n => by
      have heq : (fun y : ℝ => ‖F n y‖ₑ) =
          fun y : ℝ => ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ENNReal.ofReal (Cy y) := by
        ext y
        rw [← ofReal_norm, hF_norm_eq n y, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq, lintegral_const_mul _ hCy_meas.ennreal_ofReal]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    · have hfin := hCy_int.2
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      have heq : (fun y : ℝ => ENNReal.ofReal (Cy y)) = fun y : ℝ => ‖Cy y‖ₑ := by
        ext y; rw [Real.eNorm_eq_ofReal (hCy_nn y)]
      rw [heq]
      exact hfin.ne
  rw [← integral_tsum hF_meas hlint_ne_top]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← hsLine_eq y]
  unfold LSeries ordQuadWeight
  rw [← tsum_mul_right]
lemma integrable_LSeries_ordQuadWeight (a : ℕ → ℂ)
    (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
      ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hvi : Integrable (fun y : ℝ => ‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    have h1 := verticalIntegrable_mellin_ordQuadIocC.norm
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    have hre : -1 < (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    have heq : ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I = (3 / 2 : ℂ) + (y : ℂ) * I := by push_cast; rfl
    rw [(hasMellin_ordQuadIocC hre).2, heq]
  have hcont_w : Continuous (fun y : ℝ => ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := hs.add continuous_const
    have h2 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 2) := hs.add continuous_const
    unfold ordQuadWeight ordMellinQuad
    exact (continuous_const.div (h1.mul h2) fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))).mul
      (hs.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hcont_L : Continuous (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    unfold LSeries
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
            (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
  refine (hvi.const_mul ((∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ))).mono'
    (hcont_L.mul hcont_w).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_ordQuadWeight hx]
  have hL_bd : ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
    unfold LSeries
    have hsumm_y : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℂ) + (y : ℂ) * I) n‖) := by
      refine hsum_norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
    refine (norm_tsum_le_tsum_norm hsumm_y).trans_eq ?_
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hre : ((3 / 2 : ℂ) + (y : ℂ) * I).re = 3 / 2 := by simp
  rw [hre]
  calc ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * (‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ))
      ≤ (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * (‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_bd (by positivity)
    _ = (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ) *
          ‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ := by ring
end
end BuchstabSwitchingK2.FiniteSlabs
end
