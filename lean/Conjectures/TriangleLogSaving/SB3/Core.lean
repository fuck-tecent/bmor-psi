import Conjectures.TriangleLogSaving.SB3.Wind
import Conjectures.TriangleLogSaving.SB1
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology Classical ComplexConjugate
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.PrimeDistribution

namespace Conjectures.TriangleLogSaving.SB3Aux

noncomputable section

/-! ### Properties of `sbZ` and its zero count under RH -/

lemma sbZ_one : sbZ 1 = 1 := by simp [sbZ]

lemma sbZ_conj (s : ℂ) : sbZ (conj s) = conj (sbZ s) := by
  unfold sbZ
  by_cases h : s = 1
  · subst h; simp
  · have hc : conj s ≠ 1 := by
      intro h1
      apply h
      have := congrArg conj h1
      simpa using this
    simp only [hc, h, ↓reduceIte, riemannZeta_conj]
    simp

lemma differentiable_sbZ : Differentiable ℂ sbZ := by
  have hd : DifferentiableOn ℂ sbZ Set.univ := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ)) Filter.univ_mem]
    constructor
    · intro s hs
      have hs1 : s ≠ 1 := by simpa using hs
      have hdiff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
        (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1)
      have hev : sbZ =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * riemannZeta w := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
        simp [sbZ, hw]
      exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hupd : sbZ = Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 := by
        ext s
        by_cases h : s = 1
        · subst h; simp [sbZ]
        · simp [sbZ, h]
      rw [hupd, continuousAt_update_same]
      exact riemannZeta_residue_one
  exact differentiableOn_univ.mp hd

lemma analyticOnNhd_sbZ : AnalyticOnNhd ℂ sbZ Set.univ :=
  differentiable_sbZ.differentiableOn.analyticOnNhd isOpen_univ

lemma sbZ_zero_re_half (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (hz : sbZ s = 0) :
    s.re = 1 / 2 := by
  have hs1 : s ≠ 1 := by
    intro h; subst h; simp [sbZ] at hz
  unfold sbZ at hz
  simp only [hs1, ↓reduceIte, mul_eq_zero] at hz
  have hz0 : riemannZeta s = 0 := hz.resolve_left (sub_ne_zero.mpr hs1)
  have htriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
        Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im, Complex.natCast_im,
        Complex.one_im]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  exact hRH s hz0 htriv hs1

lemma analyticOrderNatAt_sbZ_eq {s : ℂ} (hs1 : s ≠ 1) :
    analyticOrderNatAt sbZ s = analyticOrderNatAt riemannZeta s := by
  have hev : sbZ =ᶠ[𝓝 s] ((fun w : ℂ => w - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    simp [sbZ, hw]
  have hlin : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
  have hdz : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hzeta : AnalyticAt ℂ riemannZeta s := hdz.analyticAt (isOpen_ne.mem_nhds hs1)
  have hlin0 : analyticOrderAt (fun w : ℂ => w - 1) s = 0 :=
    hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs1)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hlin hzeta, hlin0, zero_add]

lemma sbNum_unique {H : ℂ → ℂ} {θ t : ℝ} {m₁ m₂ : ℕ}
    (h₁ : sbNum H θ t m₁) (h₂ : sbNum H θ t m₂) : m₁ = m₂ := by
  obtain ⟨B₁, hB₁, rfl⟩ := h₁
  obtain ⟨B₂, hB₂, rfl⟩ := h₂
  have heq : B₁ = B₂ := by
    ext s
    rw [hB₁, hB₂]
  rw [heq]

lemma sbNum_mono {H : ℂ → ℂ} {θ t₁ t₂ : ℝ} {m₁ m₂ : ℕ}
    (hle : t₁ ≤ t₂) (h₁ : sbNum H θ t₁ m₁) (h₂ : sbNum H θ t₂ m₂) : m₁ ≤ m₂ := by
  obtain ⟨B₁, hB₁, rfl⟩ := h₁
  obtain ⟨B₂, hB₂, rfl⟩ := h₂
  have hsub : B₁ ⊆ B₂ := by
    intro s hs
    rw [hB₁] at hs
    rw [hB₂]
    exact ⟨hs.1, hs.2.1, hs.2.2.1.trans hle, hs.2.2.2⟩
  exact Finset.sum_le_sum_of_subset hsub

lemma exists_sbNum_of_crit {U : Set ℂ} {H : ℂ → ℂ} {θ : ℝ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hH : AnalyticOnNhd ℂ H U)
    (hne : ∃ w ∈ U, H w ≠ 0) (hθ : θ < 1 / 2)
    (hsubU : ∀ s : ℂ, θ < s.re → s ∈ U)
    (hcrit : ∀ s : ℂ, θ < s.re → H s = 0 → s.re = 1 / 2)
    (t : ℝ) (_ht : 0 ≤ t) :
    ∃ m : ℕ, sbNum H θ t m := by
  let K : Set ℂ := {s : ℂ | s.re = 1 / 2 ∧ 0 ≤ s.im ∧ s.im ≤ t}
  have hK_comp : IsCompact K := by
    have h1 : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc 0 t) := by
      ext s
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · intro hs
        refine ⟨(s.re, s.im), ⟨⟨hs.1.ge, hs.1.le⟩, hs.2⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
        exact ⟨by have : x = 1 / 2 := le_antisymm hx2 hx1; simpa using this,
          ⟨by simpa using hy1, by simpa using hy2⟩⟩
    rw [h1]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hKU : K ⊆ U := fun s hs => hsubU s (by linarith [hs.1])
  have hfin := finite_zeros_on_compact hUo hUc hH hK_comp hKU hne
  let B : Finset ℂ := hfin.toFinset.filter (fun s => 0 < s.im)
  refine ⟨∑ s ∈ B, analyticOrderNatAt H s, B, fun s => ?_, rfl⟩
  simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, K]
  constructor
  · rintro ⟨⟨⟨hre, _, hle⟩, hz⟩, him⟩
    exact ⟨by linarith, him, hle, hz⟩
  · rintro ⟨hθs, him, hle, hz⟩
    exact ⟨⟨⟨hcrit s hθs hz, him.le, hle⟩, hz⟩, him⟩

lemma exists_sbNum_sbZ (hRH : RiemannHypothesis) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (t : ℝ) (ht : 0 ≤ t) : ∃ b : ℕ, sbNum sbZ θ t b :=
  exists_sbNum_of_crit isOpen_univ isPreconnected_univ analyticOnNhd_sbZ
    ⟨1, Set.mem_univ _, by simp [sbZ]⟩ hθ1 (fun _ _ => Set.mem_univ _)
    (fun s hs hz => sbZ_zero_re_half hRH (hθ0.trans hs) hz) t ht

lemma sbNum_sbZ_diff_le (hRH : RiemannHypothesis) {θ : ℝ} (hθ0 : 0 < θ) :
    ∃ C_z : ℝ, 0 < C_z ∧ ∀ {t₁ t₂ : ℝ} {b₁ b₂ : ℕ},
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₁ + 2 →
      sbNum sbZ θ t₁ b₁ → sbNum sbZ θ t₂ b₂ →
      (b₂ : ℝ) - (b₁ : ℝ) ≤ C_z * Real.log (t₂ + 2) := by
  obtain ⟨C_s, hCs, HCs⟩ := sum_zeroMultiplicity_strip_le
  refine ⟨C_s, hCs, ?_⟩
  intro t₁ t₂ b₁ b₂ ht₁ ht₁₂ ht₂ hb₁ hb₂
  obtain ⟨B₁, hB₁, rfl⟩ := hb₁
  obtain ⟨B₂, hB₂, rfl⟩ := hb₂
  have hsub : B₁ ⊆ B₂ := by
    intro s hs
    rw [hB₁] at hs
    rw [hB₂]
    exact ⟨hs.1, hs.2.1, hs.2.2.1.trans ht₁₂, hs.2.2.2⟩
  have hdiff_nat : (∑ s ∈ B₂, analyticOrderNatAt sbZ s) =
      (∑ s ∈ B₁, analyticOrderNatAt sbZ s) + (∑ s ∈ B₂ \ B₁, analyticOrderNatAt sbZ s) := by
    rw [← Finset.sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hdiff_real : ((∑ s ∈ B₂, analyticOrderNatAt sbZ s : ℕ) : ℝ) -
      ((∑ s ∈ B₁, analyticOrderNatAt sbZ s : ℕ) : ℝ) =
      ∑ s ∈ B₂ \ B₁, (zeroMultiplicity s : ℝ) := by
    rw [hdiff_nat]
    push_cast
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs2 := (hB₂ s).mp (Finset.mem_sdiff.mp hs).1
    have hre : s.re = 1 / 2 := sbZ_zero_re_half hRH (hθ0.trans hs2.1) hs2.2.2.2
    have hs1 : s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hre] at this
    rw [analyticOrderNatAt_sbZ_eq hs1]
    rfl
  rw [hdiff_real]
  have hstrip : ∀ s ∈ B₂ \ B₁,
      riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ |s.im - t₁| ≤ 2 := by
    intro s hs
    have hs2 := (hB₂ s).mp (Finset.mem_sdiff.mp hs).1
    have hnot1 : ¬ (θ < s.re ∧ 0 < s.im ∧ s.im ≤ t₁ ∧ sbZ s = 0) :=
      fun h => (Finset.mem_sdiff.mp hs).2 ((hB₁ s).mpr h)
    have him_gt : t₁ < s.im := by
      by_contra hle
      exact hnot1 ⟨hs2.1, hs2.2.1, not_lt.mp hle, hs2.2.2.2⟩
    have hre : s.re = 1 / 2 := sbZ_zero_re_half hRH (hθ0.trans hs2.1) hs2.2.2.2
    have hs1 : s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hre] at this
    have hz0 : riemannZeta s = 0 := by
      have hz := hs2.2.2.2
      unfold sbZ at hz
      simp only [hs1, ↓reduceIte, mul_eq_zero] at hz
      exact hz.resolve_left (sub_ne_zero.mpr hs1)
    refine ⟨hz0, by linarith, by linarith, ?_⟩
    rw [abs_of_pos (by linarith)]
    linarith [hs2.2.2.1]
  have h1 := HCs t₁ (B₂ \ B₁) hstrip
  have hlog : Real.log (|t₁| + 2) ≤ Real.log (t₂ + 2) := by
    rw [abs_of_nonneg ht₁]
    exact Real.log_le_log (by linarith) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left hlog hCs.le)

/-! ### Properties of `sbF`, `sbA`, `sbR`, and tail bounds -/

lemma sbF_zero_one (P : ℕ → Bool) : sbF P 0 1 = 1 := by simp [sbF]

lemma sbF_from_SB1 {P : ℕ → Bool} {C θ : ℝ} (hC : 1 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4)
    (hA : ∀ x : ℝ, 1 ≤ x → |sbA P x - x| ≤ C * x ^ θ) :
    AnalyticOnNhd ℂ (sbF P 0) {s : ℂ | θ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → sbF P 0 s ≠ 0) ∧
    (∀ (M : ℕ) (s : ℂ), 1 ≤ M → θ < s.re →
      DifferentiableAt ℂ (sbF P M) s ∧
      ‖sbF P 0 s - sbF P M s‖ ≤ (C * (M : ℝ) ^ (-(s.re - θ)) / (s.re - θ)) * ‖s * (s - 1)‖) := by
  have hSB1 := Conjectures.TriangleLogSaving.SB1 P C θ hC hθ0 hθ1 hA
  refine ⟨?_, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (sbF P 0) {s : ℂ | θ < s.re} :=
      fun s hs => (hSB1.2 s hs).2.1.differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  · intro s hs1
    have hθs : θ < s.re := by linarith
    obtain ⟨Z, hZne, hFeq, _, _⟩ := (hSB1.2 s hθs).2.2.1 hs1
    change sbF P 0 s = (s - 1) * Z at hFeq
    rw [hFeq]
    have hs_ne : s - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re (sub_eq_zero.mp h)
      simp at this
      linarith
    exact mul_ne_zero hs_ne hZne
  · intro M s hM hθs
    have hMpart := (hSB1.2 s hθs).2.2.2 M hM
    exact ⟨hMpart.1, hMpart.2.1⟩

lemma sbF_zero_conj {P : ℕ → Bool} {s : ℂ} :
    sbF P 0 (conj s) = conj (sbF P 0 s) := by
  have hint : (∫ x in Set.Ici (1 : ℝ), sbSmallF P (conj s) x) =
      conj (∫ x in Set.Ici (1 : ℝ), sbSmallF P s x) := by
    rw [← integral_conj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    unfold sbSmallF
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
      ← Complex.ofReal_log hxpos.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      map_sub, map_neg, map_one]
  unfold sbF
  simp only [true_or, ↓reduceIte, map_add, map_mul, map_sub, map_one]
  rw [hint]

lemma continuous_sbF_of_pos (P : ℕ → Bool) {M : ℕ} (hM : 1 ≤ M) :
    Continuous (sbF P M) := by
  have hM0 : M ≠ 0 := by omega
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have heq : sbF P M = fun s : ℂ =>
      s + s * (s - 1) * ∫ x in Set.Icc (1 : ℝ) (M : ℝ), sbSmallF P s x := by
    funext s
    unfold sbF
    congr 2
    have h1 : (fun x : ℝ => if M = 0 ∨ x ≤ (M : ℝ) then sbSmallF P s x else 0) =
        (Set.Iic (M : ℝ)).indicator (sbSmallF P s) := by
      funext x
      simp [Set.indicator, hM0]
    rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic]
  rw [heq]
  refine continuous_id.add ((continuous_id.mul (continuous_id.sub continuous_const)).mul ?_)
  rw [continuous_iff_continuousAt]
  intro s₀
  let R : ℝ := ‖s₀‖ + 2
  have hR : 0 < R := by dsimp only [R]; positivity
  -- Uniform bound on A P x - x on [1, M]
  have hA_mono : Monotone (sbA P) := by
    intro a b hab
    unfold sbA
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.trans (Nat.floor_mono hab)⟩
    · intro n _ _; exact Nat.cast_nonneg _
  have hA_nn : ∀ x : ℝ, 0 ≤ sbA P x := fun x =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let K_A : ℝ := sbA P (M : ℝ) + (M : ℝ)
  let bound : ℝ → ℝ := fun _ => K_A * (M : ℝ) ^ R
  have hmeas_A : Measurable (sbA P) := hA_mono.measurable
  have hmeas_f : ∀ s : ℂ, AEStronglyMeasurable (sbSmallF P s) (volume.restrict (Set.Icc (1 : ℝ) (M : ℝ))) := by
    intro s
    have h1 : Measurable (fun x : ℝ => ((sbA P x - x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hmeas_A.sub measurable_id)
    have h2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) (M : ℝ)) := by
      refine ContinuousOn.congr (f := fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (-s - 1))) ?_ ?_
      · refine Complex.continuous_exp.comp_continuousOn ?_
        exact (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc (1 : ℝ) (M : ℝ)) =>
            (lt_of_lt_of_le zero_lt_one hx.1).ne')).mul
            continuousOn_const
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
          ← Complex.ofReal_log hxpos.le]
    exact (h1.aestronglyMeasurable).mul (h2.aestronglyMeasurable measurableSet_Icc)
  refine MeasureTheory.continuousAt_of_dominated
    (bound := bound) (F := fun s x => sbSmallF P s x)
    (Eventually.of_forall hmeas_f) ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hA_bd : |sbA P x - x| ≤ K_A := by
      have h1 : sbA P x ≤ sbA P (M : ℝ) := hA_mono hx.2
      have h2 := hA_nn x
      rw [abs_le]
      dsimp only [K_A]
      constructor <;> linarith [hx.1, hx.2]
    have hsre : (-s - 1).re ≤ R := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have hsnorm : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have := norm_sub_le s s₀
        have := norm_add_le (s - s₀) s₀
        rw [sub_add_cancel] at this
        linarith
      have habs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
      have h1 : -s.re ≤ ‖s‖ := (neg_le_abs s.re).trans habs
      have h2 : (-s - 1).re = -s.re - 1 := by simp
      dsimp only [R]
      linarith
    have hcpow : ‖(x : ℂ) ^ (-s - 1)‖ ≤ (M : ℝ) ^ R := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      calc x ^ (-s - 1).re ≤ x ^ R := Real.rpow_le_rpow_of_exponent_le hx.1 hsre
        _ ≤ (M : ℝ) ^ R := Real.rpow_le_rpow hxpos.le hx.2 hR.le
    unfold sbSmallF
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hA_bd hcpow (norm_nonneg _) (by dsimp only [K_A]; linarith [hA_nn (M : ℝ)])
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    unfold sbSmallF
    refine ContinuousAt.mul continuousAt_const ?_
    have heq_cp : (fun s : ℂ => (x : ℂ) ^ (-s - 1)) =
        fun s : ℂ => Complex.exp ((Real.log x : ℂ) * (-s - 1)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
        ← Complex.ofReal_log hxpos.le]
    rw [heq_cp]
    fun_prop

lemma norm_s_mul_sub_one_le {s : ℂ} {T : ℝ} (h0 : 0 ≤ s.re) (h2 : s.re ≤ 2)
    (hT : |s.im| ≤ T) : ‖s * (s - 1)‖ ≤ (2 + T) ^ 2 := by
  have h1 : ‖s‖ ≤ 2 + T := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg h0] at this
    linarith
  have h2' : ‖s - 1‖ ≤ 2 + T := by
    have := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have hre : |(s - 1).re| ≤ 1 := by
      simp only [Complex.sub_re, Complex.one_re, abs_le]
      constructor <;> linarith
    have him : |(s - 1).im| = |s.im| := by simp
    linarith
  rw [norm_mul, sq]
  exact mul_le_mul h1 h2' (norm_nonneg _) (by linarith [abs_nonneg s.im])

lemma sbF_tail_bound {P : ℕ → Bool} {θ : ℝ} {C j M : ℕ} {T : ℝ} {s : ℂ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4) (hC : 1 ≤ C) (hM : 1 ≤ M) (_hT : 0 ≤ T)
    (hA : ∀ x : ℝ, 1 ≤ x → |sbA P x - x| ≤ (C : ℝ) * x ^ θ)
    (hre1 : θ + (1 / 2 - θ) / ((j : ℝ) + 1) ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ T) :
    ‖sbF P 0 s - sbF P M s‖ ≤ sbTail M θ C j T := by
  let u : ℝ := (1 / 2 - θ) / ((j : ℝ) + 1)
  have hu_pos : 0 < u := div_pos (by linarith) (by positivity)
  have hus : u ≤ s.re - θ := by dsimp only [u]; linarith
  have hθs : θ < s.re := by linarith
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hSB1 := (sbF_from_SB1 hC1 hθ0 hθ1 hA).2.2 M s hM hθs
  have hpow_le : (M : ℝ) ^ (-(s.re - θ)) ≤ (M : ℝ) ^ (-u) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hdiv_le : (M : ℝ) ^ (-(s.re - θ)) / (s.re - θ) ≤ (M : ℝ) ^ (-u) / u := by
    calc (M : ℝ) ^ (-(s.re - θ)) / (s.re - θ)
        ≤ (M : ℝ) ^ (-u) / (s.re - θ) := div_le_div_of_nonneg_right hpow_le (by linarith)
      _ ≤ (M : ℝ) ^ (-u) / u := div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hu_pos hus
  have hnorm := norm_s_mul_sub_one_le (by linarith) hre2 him
  calc ‖sbF P 0 s - sbF P M s‖
      ≤ ((C : ℝ) * (M : ℝ) ^ (-(s.re - θ)) / (s.re - θ)) * ‖s * (s - 1)‖ := hSB1.2
    _ = (C : ℝ) * ((M : ℝ) ^ (-(s.re - θ)) / (s.re - θ)) * ‖s * (s - 1)‖ := by ring
    _ ≤ (C : ℝ) * ((M : ℝ) ^ (-u) / u) * (2 + T) ^ 2 := by
        apply mul_le_mul _ hnorm (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
    _ = sbTail M θ C j T := by unfold sbTail; dsimp only [u]; ring

lemma sbF_segment_tail_bound {P : ℕ → Bool} {θ : ℝ} {C j M₀ M : ℕ} {T : ℝ} {s : ℂ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4) (hM₀ : 1 ≤ M₀) (hM₀M : M₀ ≤ M) (hT : 0 ≤ T)
    (hA : ∀ x : ℝ, 1 ≤ x → x ≤ (M : ℝ) → |sbA P x - x| ≤ (C : ℝ) * x ^ θ)
    (hre1 : θ + (1 / 2 - θ) / ((j : ℝ) + 1) ≤ s.re) (hre2 : s.re ≤ 2) (him : |s.im| ≤ T) :
    ‖sbF P M s - sbF P M₀ s‖ ≤ sbTail M₀ θ C j T := by
  let u : ℝ := (1 / 2 - θ) / ((j : ℝ) + 1)
  have hu_pos : 0 < u := div_pos (by linarith) (by positivity)
  have hus : u ≤ s.re - θ := by dsimp only [u]; linarith
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
  have hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM_ge : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₀M
  have hM_ne : M ≠ 0 := by omega
  have hM₀_ne : M₀ ≠ 0 := by omega
  -- Rewrite sbF P M s - sbF P M₀ s as s*(s-1) * ∫_{M₀}^M sbSmallF P s x
  have hInt_Icc : ∀ K : ℕ, 1 ≤ K →
      IntegrableOn (sbSmallF P s) (Set.Icc (1 : ℝ) (K : ℝ)) := by
    intro K hK
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hA_mono : Monotone (sbA P) := by
      intro a b hab
      unfold sbA
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, hn.2.trans (Nat.floor_mono hab)⟩
      · intro n _ _; exact Nat.cast_nonneg _
    have hm1 : Measurable (fun x : ℝ => ((sbA P x - x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hA_mono.measurable.sub measurable_id)
    have hc2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) (K : ℝ)) := by
      refine ContinuousOn.congr (f := fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (-s - 1))) ?_ ?_
      · refine Complex.continuous_exp.comp_continuousOn ?_
        exact (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc (1 : ℝ) (K : ℝ)) =>
            (lt_of_lt_of_le zero_lt_one hx.1).ne')).mul
            continuousOn_const
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
          ← Complex.ofReal_log hxpos.le]
    have haesm : AEStronglyMeasurable (sbSmallF P s) (volume.restrict (Set.Icc (1 : ℝ) (K : ℝ))) :=
      hm1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable measurableSet_Icc)
    let Bconst : ℝ := (sbA P (K : ℝ) + (K : ℝ)) * (K : ℝ) ^ (|(-s - 1).re|)
    refine (integrableOn_const (C := Bconst) (hs := measure_Icc_lt_top.ne)).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hA_nn : 0 ≤ sbA P x := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hA_bd : |sbA P x - x| ≤ sbA P (K : ℝ) + (K : ℝ) := by
      have h1 := hA_mono hx.2
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hcp : ‖(x : ℂ) ^ (-s - 1)‖ ≤ (K : ℝ) ^ |(-s - 1).re| := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      calc x ^ (-s - 1).re ≤ x ^ |(-s - 1).re| := Real.rpow_le_rpow_of_exponent_le hx.1 (le_abs_self _)
        _ ≤ (K : ℝ) ^ |(-s - 1).re| := Real.rpow_le_rpow hxpos.le hx.2 (abs_nonneg _)
    unfold sbSmallF
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hA_bd hcp (norm_nonneg _) (by linarith [hA_mono hx.2])
  have hrewrite : ∀ K : ℕ, 1 ≤ K →
      (∫ x in Set.Ici (1 : ℝ), if K = 0 ∨ x ≤ (K : ℝ) then sbSmallF P s x else 0) =
      ∫ x in (1 : ℝ)..(K : ℝ), sbSmallF P s x := by
    intro K hK
    have hKne : K ≠ 0 := by omega
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h1 : (fun x : ℝ => if K = 0 ∨ x ≤ (K : ℝ) then sbSmallF P s x else 0) =
        (Set.Iic (K : ℝ)).indicator (sbSmallF P s) := by
      funext x; simp [Set.indicator, hKne]
    rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hK1]
  have hsub_eq : sbF P M s - sbF P M₀ s =
      s * (s - 1) * ∫ x in (M₀ : ℝ)..(M : ℝ), sbSmallF P s x := by
    unfold sbF
    rw [hrewrite M (by omega), hrewrite M₀ hM₀]
    have hi1 : IntervalIntegrable (sbSmallF P s) volume 1 (M₀ : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM₀_ge1).mpr (hInt_Icc M₀ hM₀)
    have hi2 : IntervalIntegrable (sbSmallF P s) volume (M₀ : ℝ) (M : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM_ge).mpr
        ((hInt_Icc M (by omega)).mono_set (Set.Icc_subset_Icc hM₀_ge1 le_rfl))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  rw [hsub_eq, norm_mul]
  have hnorm_int : ‖∫ x in (M₀ : ℝ)..(M : ℝ), sbSmallF P s x‖ ≤
      (C : ℝ) * (M₀ : ℝ) ^ (-u) / u := by
    have h1 : ‖∫ x in (M₀ : ℝ)..(M : ℝ), sbSmallF P s x‖ ≤
        ∫ x in (M₀ : ℝ)..(M : ℝ), ‖sbSmallF P s x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hM_ge
    have hi_lhs : IntervalIntegrable (fun x => ‖sbSmallF P s x‖) volume (M₀ : ℝ) (M : ℝ) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hM_ge).mpr
        ((hInt_Icc M (by omega)).mono_set (Set.Icc_subset_Icc hM₀_ge1 le_rfl))).norm
    have hrpow_cont : ContinuousOn (fun x : ℝ => (C : ℝ) * x ^ (-u - 1)) (Set.uIcc (M₀ : ℝ) (M : ℝ)) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => ?_)
      left
      rw [Set.uIcc_of_le hM_ge] at hx
      exact (hM₀_pos.trans_le hx.1).ne'
    have hi_rhs : IntervalIntegrable (fun x : ℝ => (C : ℝ) * x ^ (-u - 1)) volume (M₀ : ℝ) (M : ℝ) :=
      hrpow_cont.intervalIntegrable
    have hpt : ∀ x ∈ Set.Icc (M₀ : ℝ) (M : ℝ), ‖sbSmallF P s x‖ ≤ (C : ℝ) * x ^ (-u - 1) := by
      intro x hx
      have hx1 : 1 ≤ x := hM₀_ge1.trans hx.1
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      unfold sbSmallF
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hA_x := hA x hx1 hx.2
      have hexp_eq : (-s - 1).re = -s.re - 1 := by simp
      rw [hexp_eq]
      calc |sbA P x - x| * x ^ (-s.re - 1)
          ≤ ((C : ℝ) * x ^ θ) * x ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right hA_x (Real.rpow_nonneg hxpos.le _)
        _ = (C : ℝ) * (x ^ θ * x ^ (-s.re - 1)) := by ring
        _ = (C : ℝ) * x ^ (θ + (-s.re - 1)) := by rw [← Real.rpow_add hxpos]
        _ ≤ (C : ℝ) * x ^ (-u - 1) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : (∫ x in (M₀ : ℝ)..(M : ℝ), ‖sbSmallF P s x‖) ≤
        ∫ x in (M₀ : ℝ)..(M : ℝ), (C : ℝ) * x ^ (-u - 1) :=
      intervalIntegral.integral_mono_on hM_ge hi_lhs hi_rhs hpt
    have h3 : (∫ x in (M₀ : ℝ)..(M : ℝ), (C : ℝ) * x ^ (-u - 1)) =
        (C : ℝ) * (((M : ℝ) ^ (-u) - (M₀ : ℝ) ^ (-u)) / (-u)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have h0not : (0 : ℝ) ∉ Set.uIcc (M₀ : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le hM_ge]; intro h; linarith [h.1]
      have hne1 : (-u - 1 : ℝ) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hne1, h0not⟩)]
      have hadd : (-u - 1 : ℝ) + 1 = -u := by ring
      rw [hadd]
    have h4 : (C : ℝ) * (((M : ℝ) ^ (-u) - (M₀ : ℝ) ^ (-u)) / (-u)) ≤
        (C : ℝ) * (M₀ : ℝ) ^ (-u) / u := by
      have heq' : ((M : ℝ) ^ (-u) - (M₀ : ℝ) ^ (-u)) / (-u) =
          ((M₀ : ℝ) ^ (-u) - (M : ℝ) ^ (-u)) / u := by
        field_simp [hu_pos.ne']; ring
      rw [heq']
      have hMnn : 0 ≤ (M : ℝ) ^ (-u) := Real.rpow_nonneg (by positivity) _
      have hsub : ((M₀ : ℝ) ^ (-u) - (M : ℝ) ^ (-u)) / u ≤ (M₀ : ℝ) ^ (-u) / u :=
        div_le_div_of_nonneg_right (by linarith) hu_pos.le
      calc (C : ℝ) * (((M₀ : ℝ) ^ (-u) - (M : ℝ) ^ (-u)) / u)
          ≤ (C : ℝ) * ((M₀ : ℝ) ^ (-u) / u) := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
        _ = (C : ℝ) * (M₀ : ℝ) ^ (-u) / u := by ring
    exact h1.trans (h2.trans (h3.trans_le h4))
  have hnorm_s := norm_s_mul_sub_one_le (by linarith) hre2 him
  calc ‖s * (s - 1)‖ * ‖∫ x in (M₀ : ℝ)..(M : ℝ), sbSmallF P s x‖
      ≤ (2 + T) ^ 2 * ((C : ℝ) * (M₀ : ℝ) ^ (-u) / u) :=
        mul_le_mul hnorm_s hnorm_int (norm_nonneg _) (by positivity)
    _ = sbTail M₀ θ C j T := by unfold sbTail; dsimp only [u]; ring

lemma exists_M_sbTail_le {θ : ℝ} {C j : ℕ} {T ε : ℝ}
    (hθ1 : θ < 1 / 4) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → sbTail M θ C j T ≤ ε := by
  let u : ℝ := (1 / 2 - θ) / ((j : ℝ) + 1)
  have hu_pos : 0 < u := div_pos (by linarith) (by positivity)
  have htend : Tendsto (fun M : ℕ => sbTail M θ C j T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-u)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hu_pos
    have h2 : Tendsto (fun M : ℕ => ((M : ℝ) ^ (-u))) atTop (𝓝 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun M : ℕ => ((C : ℝ) * (2 + T) ^ 2 / u) * ((M : ℝ) ^ (-u))) atTop (𝓝 0) := by
      simpa using h2.const_mul ((C : ℝ) * (2 + T) ^ 2 / u)
    refine h3.congr fun M => ?_
    unfold sbTail
    dsimp only [u]
    ring
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max 1 M₁, le_max_left _ _, fun M hM => (hM₁ M ((le_max_right _ _).trans hM)).le⟩

/-! ### Agreement on initial segments and Cantor diagonalization -/

lemma sbD_eq_of_agree {P Q : ℕ → Bool} {n : ℕ} (h : ∀ k ≤ n, P k = Q k) :
    sbD P n = sbD Q n := by
  unfold sbD
  split_ifs with hn
  · rfl
  · congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      have hi_le : i.val + 2 ≤ n := by have := i.isLt; omega
      rw [← h (i.val + 2) hi_le]
      exact h2 i hi
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      have hi_le : i.val + 2 ≤ n := by have := i.isLt; omega
      rw [h (i.val + 2) hi_le]
      exact h2 i hi

lemma sbA_eq_of_agree {P Q : ℕ → Bool} {M : ℕ} (h : ∀ k ≤ M, P k = Q k)
    {x : ℝ} (hx : x ≤ (M : ℝ)) : sbA P x = sbA Q x := by
  unfold sbA
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ M := (Finset.mem_Icc.mp hn).2.trans (Nat.floor_le_of_le hx)
  rw [sbD_eq_of_agree fun k hk => h k (hk.trans hn_le)]

lemma sbF_eq_of_agree {P Q : ℕ → Bool} {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ k ≤ M, P k = Q k) (s : ℂ) : sbF P M s = sbF Q M s := by
  have hMne : M ≠ 0 := by omega
  unfold sbF
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun x _ => ?_
  simp only [hMne, false_or]
  split_ifs with hx
  · unfold sbSmallF
    rw [sbA_eq_of_agree h hx]
  · rfl

lemma sbL_eq_of_agree {P Q : ℕ → Bool} {n : ℕ} (h : ∀ k ≤ n, P k = Q k) :
    sbL P n = sbL Q n := by
  unfold sbL
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h p (Finset.mem_Icc.mp hp).2]

lemma sbS_eq_of_agree {f g : ℕ → ℝ} {N : ℕ} (h : ∀ k ≤ N, f k = g k) :
    sbS f N = sbS g N := by
  unfold sbS
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ N := (Finset.mem_Icc.mp ha).2
  rw [h a ha_le]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2.trans (Nat.sub_le N a)
  rw [h b hb_le]

lemma sbR_eq_of_agree {P Q : ℕ → Bool} {N : ℕ} (h : ∀ k ≤ N, P k = Q k) :
    sbR P N = sbR Q N := by
  unfold sbR
  rw [sbS_eq_of_agree fun k hk => sbL_eq_of_agree fun m hm => h m (hm.trans hk)]

lemma exists_subseq_agree_bool (Pseq : ℕ → (ℕ → Bool)) :
    ∃ (P : ℕ → Bool) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k n : ℕ, n ≤ k → Pseq (φ k) n = P n := by
  -- Nested infinite sets S_k on which Pseq agrees on 0..k-1
  let step : Set ℕ → ℕ → Set ℕ := fun S k =>
    if {m ∈ S | Pseq m k = true}.Infinite then {m ∈ S | Pseq m k = true}
    else {m ∈ S | Pseq m k = false}
  let S : ℕ → Set ℕ := fun k => Nat.rec (Set.univ : Set ℕ) (fun i Si => step Si i) k
  have hS_inf : ∀ k : ℕ, (S k).Infinite := by
    intro k
    induction k with
    | zero => exact Set.infinite_univ
    | succ i ih =>
      change (step (S i) i).Infinite
      dsimp only [step]
      split_ifs with htrue
      · exact htrue
      · have hunion : S i = {m ∈ S i | Pseq m i = true} ∪ {m ∈ S i | Pseq m i = false} := by
          ext m
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · intro hm
            cases hpm : Pseq m i
            · exact Or.inr ⟨hm, rfl⟩
            · exact Or.inl ⟨hm, rfl⟩
          · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
        by_contra hfalse
        have hfin : (S i).Finite := by
          rw [hunion]
          exact (Set.not_infinite.mp htrue).union (Set.not_infinite.mp hfalse)
        exact ih hfin
  have hS_sub : ∀ k : ℕ, S (k + 1) ⊆ S k := by
    intro k m hm
    change m ∈ step (S k) k at hm
    dsimp only [step] at hm
    split_ifs at hm <;> exact hm.1
  have hS_anti : ∀ a b : ℕ, a ≤ b → S b ⊆ S a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step c _ ih => exact (hS_sub c).trans ih
  let P : ℕ → Bool := fun k => decide ({m ∈ S k | Pseq m k = true}.Infinite)
  have hS_agree : ∀ k m : ℕ, m ∈ S (k + 1) → Pseq m k = P k := by
    intro k m hm
    change m ∈ step (S k) k at hm
    dsimp only [step] at hm
    dsimp only [P]
    split_ifs at hm with htrue
    · simp [htrue, hm.2]
    · simp [htrue, hm.2]
  -- Pick strictly increasing φ k ∈ S (k + 1)
  have hpick : ∀ (k bound : ℕ), ∃ m : ℕ, m ∈ S (k + 1) ∧ bound < m := by
    intro k bound
    have hinf := hS_inf (k + 1)
    by_contra hno
    push Not at hno
    have hsub : S (k + 1) ⊆ Set.Iic bound := fun m hm => hno m hm
    exact hinf ((Set.finite_Iic bound).subset hsub)
  let φ : ℕ → ℕ := fun k =>
    Nat.rec (hpick 0 0).choose (fun i prev => (hpick (i + 1) prev).choose) k
  have hφ_mem : ∀ k : ℕ, φ k ∈ S (k + 1) := by
    intro k
    cases k with
    | zero => exact (hpick 0 0).choose_spec.1
    | succ i => exact (hpick (i + 1) (φ i)).choose_spec.1
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun i => (hpick (i + 1) (φ i)).choose_spec.2
  refine ⟨P, φ, hφ_mono, fun k n hnk => ?_⟩
  have hmem : φ k ∈ S (n + 1) := hS_anti (n + 1) (k + 1) (by omega) (hφ_mem k)
  exact hS_agree n (φ k) hmem

end

end Conjectures.TriangleLogSaving.SB3Aux
