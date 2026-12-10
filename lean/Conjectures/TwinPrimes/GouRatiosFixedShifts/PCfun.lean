import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ZetaBounds
import Conjectures.TwinPrimes.GouRatiosFixedShifts.PCfunAux1

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.PCfun in Goldbach-Proofs, revision a072e191a. -/

namespace GouLegendre

open PCAux

open Complex MeasureTheory

noncomputable section

lemma pc_Pfun_eq (z : ℂ) : Pfun z = deriv Zl (1 + z) - ∑' p : ℕ, PT p z := rfl

lemma pc_Cfun_eq (z : ℂ) :
    Cfun z = riemannZeta (1 - z) * riemannZeta (1 + z) * ∏' p : ℕ, (1 + EF p z) := by
  rw [Cfun, Aker_eq_EF]

lemma pc_derivZl_differentiableAt (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : DifferentiableAt ℂ (deriv Zl) s := by
  have hS : IsOpen {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).and isOpen_ne
  have hd : DifferentiableOn ℂ Zl {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := fun w hw =>
    (Zl_differentiableAt hRH hw.1 hw.2).differentiableWithinAt
  exact (hd.deriv hS).differentiableAt (hS.mem_nhds ⟨hs, hs1⟩)

/-- The prime sum in `Pfun` is holomorphic on `Re z > -1/2`. -/
lemma pc_Psum_differentiableAt {z : ℂ} (hz : -1 / 2 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => ∑' p : ℕ, PT p w) z := by
  have hκ : 0 < (z.re + 1 / 2) / 2 := by linarith
  have hU : IsOpen {w : ℂ | -1 / 2 + (z.re + 1 / 2) / 2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hzU : z ∈ {w : ℂ | -1 / 2 + (z.re + 1 / 2) / 2 < w.re} := by
    show -1 / 2 + (z.re + 1 / 2) / 2 < z.re
    linarith
  have h := differentiableOn_tsum_of_summable_norm (F := PT) (summable_PT_bound hκ)
    (fun p w hw => (PT_differentiableAt p (by
      have : -1 / 2 + (z.re + 1 / 2) / 2 < w.re := hw
      linarith)).differentiableWithinAt) hU
    (fun p w hw => PT_norm_le hκ p (le_of_lt hw))
  exact h.differentiableAt (hU.mem_nhds hzU)

/-- The Euler product in `Cfun` is holomorphic on `Re z > -1/2`. -/
lemma pc_Eprod_differentiableAt {z : ℂ} (hz : -1 / 2 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => ∏' p : ℕ, (1 + EF p w)) z := by
  obtain ⟨κ, hκ, hκ', hzκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ -1 / 2 + κ < z.re := by
    refine ⟨min ((z.re + 1 / 2) / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      min_le_right _ _, ?_⟩
    have := min_le_left ((z.re + 1 / 2) / 2) (1 / 2)
    linarith
  have hU : IsOpen {w : ℂ | -1 / 2 + κ < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h := Summable.hasProdLocallyUniformlyOn_one_add (f := EF) hU (summable_EF_bound hκ)
    (Filter.Eventually.of_forall fun p w hw => EF_norm_le hκ hκ' p (le_of_lt hw))
    (fun p => (EF_differentiable p).continuous.continuousOn)
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∏' p : ℕ, (1 + EF p w))
      {w : ℂ | -1 / 2 + κ < w.re} :=
    (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h).differentiableOn
      (Filter.Eventually.of_forall fun s =>
        DifferentiableOn.fun_finsetProd fun p _ =>
          ((EF_differentiable p).const_add 1).differentiableOn) hU
  exact hd.differentiableAt (hU.mem_nhds hzκ)

lemma pc_Psum_bound {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, -1 / 2 + κ ≤ z.re → ‖∑' p : ℕ, PT p z‖ ≤ K :=
  ⟨∑' p : ℕ, 64 / κ ^ 2 * (p : ℝ) ^ (-1 - κ), tsum_nonneg fun p => by positivity,
    fun _ hz => tsum_of_norm_bounded (summable_PT_bound hκ).hasSum fun p => PT_norm_le hκ p hz⟩

lemma pc_Eprod_bound {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, -1 / 2 + κ ≤ z.re → ‖∏' p : ℕ, (1 + EF p z)‖ ≤ K :=
  ⟨Real.exp (∑' p : ℕ, 16 * (p : ℝ) ^ (-1 - 2 * κ)), Real.exp_pos _,
    fun _ hz => norm_tprod_one_add_le (summable_EF_bound hκ) fun p => EF_norm_le hκ hκ' p hz⟩

theorem Pfun_differentiableOn (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ Pfun {z : ℂ | -1 / 2 < z.re ∧ z ≠ 0} := by
  rintro z ⟨hz1, hz0⟩
  have hP : Pfun = fun z : ℂ => deriv Zl (1 + z) - ∑' p : ℕ, PT p z := rfl
  rw [hP]
  have h1 : DifferentiableAt ℂ (deriv Zl) (1 + z) :=
    pc_derivZl_differentiableAt hRH (by rw [Complex.add_re, Complex.one_re]; linarith)
      (by simpa using hz0)
  have h0 : DifferentiableAt ℂ (fun w : ℂ => 1 + w) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => deriv Zl (1 + w)) z := h1.comp z h0
  exact (h2.sub (pc_Psum_differentiableAt hz1)).differentiableWithinAt

theorem Cfun_differentiableOn (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ Cfun {z : ℂ | -1 / 2 < z.re ∧ z ≠ 0} := by
  have _ := hRH
  rintro z ⟨hz1, hz0⟩
  have hC : Cfun = fun z : ℂ =>
      riemannZeta (1 - z) * riemannZeta (1 + z) * ∏' p : ℕ, (1 + EF p z) := by
    funext w
    exact pc_Cfun_eq w
  rw [hC]
  have h1 : DifferentiableAt ℂ riemannZeta (1 - z) :=
    differentiableAt_riemannZeta (by simpa using hz0)
  have h2 : DifferentiableAt ℂ riemannZeta (1 + z) :=
    differentiableAt_riemannZeta (by simpa using hz0)
  have h01 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  have h02 : DifferentiableAt ℂ (fun w : ℂ => 1 + w) z := by fun_prop
  have h1' : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (1 - w)) z := h1.comp z h01
  have h2' : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (1 + w)) z := h2.comp z h02
  exact ((h1'.mul h2').mul (pc_Eprod_differentiableAt hz1)).differentiableWithinAt

theorem PC_strip_bound (hRH : RiemannHypothesis) {c ε : ℝ} (hc : 0 < c) (hc' : c < 1 / 2)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -c ≤ z.re → z.re ≤ 1 / 8 → 1 ≤ |z.im| →
      ‖Pfun z‖ ≤ C * (1 + |z.im|) ^ ε ∧ ‖Cfun z‖ ≤ C * (1 + |z.im|) ^ ε := by
  have hκ : 0 < 1 / 2 - c := by linarith
  have hκ' : 1 / 2 - c ≤ 1 / 2 := by linarith
  obtain ⟨C1, hC1, h1⟩ := Zl_strip_bound hRH (δ := 1 / 2 - c) (τ₁ := 1) (ε := ε) hκ one_pos hε
  obtain ⟨C2, hC2, h2⟩ := zeta_strip_bound hRH (δ := 1 / 2 - c) (τ₁ := 1) (ε := ε / 2) hκ
    one_pos (half_pos hε)
  obtain ⟨C3, hC3, h3⟩ := zeta_strip_bound hRH (δ := 3 / 8) (τ₁ := 1) (ε := ε / 2)
    (by norm_num) one_pos (half_pos hε)
  obtain ⟨K1, hK1, hP⟩ := pc_Psum_bound hκ
  obtain ⟨K2, hK2, hE⟩ := pc_Eprod_bound hκ hκ'
  have hCK : 0 < C3 * C2 * K2 := mul_pos (mul_pos hC3 hC2) hK2
  refine ⟨C1 + K1 + C3 * C2 * K2, by linarith, ?_⟩
  intro z hz1 hz2 hz3
  have hTpos : 0 < 1 + |z.im| := by linarith [abs_nonneg z.im]
  have hT : 1 ≤ (1 + |z.im|) ^ ε :=
    Real.one_le_rpow (by linarith [abs_nonneg z.im]) hε.le
  have him1 : (1 + z).im = z.im := by simp
  have him2 : |(1 - z).im| = |z.im| := by simp
  have hre1 : (1 + z).re = 1 + z.re := by simp
  have hre2 : (1 - z).re = 1 - z.re := by simp
  have hzκ : -1 / 2 + (1 / 2 - c) ≤ z.re := by linarith
  constructor
  · rw [pc_Pfun_eq]
    have hd := (h1 (1 + z) (by rw [hre1]; linarith) (by rw [him1]; exact hz3)).2
    rw [him1] at hd
    have hs : ‖∑' p : ℕ, PT p z‖ ≤ K1 := hP z hzκ
    have hK1T : K1 ≤ K1 * (1 + |z.im|) ^ ε := le_mul_of_one_le_right hK1 hT
    have hCKT : 0 ≤ C3 * C2 * K2 * (1 + |z.im|) ^ ε := by positivity
    calc ‖deriv Zl (1 + z) - ∑' p : ℕ, PT p z‖
        ≤ ‖deriv Zl (1 + z)‖ + ‖∑' p : ℕ, PT p z‖ := norm_sub_le _ _
      _ ≤ C1 * (1 + |z.im|) ^ ε + K1 := add_le_add hd hs
      _ ≤ C1 * (1 + |z.im|) ^ ε + K1 * (1 + |z.im|) ^ ε +
            C3 * C2 * K2 * (1 + |z.im|) ^ ε := by linarith
      _ = (C1 + K1 + C3 * C2 * K2) * (1 + |z.im|) ^ ε := by ring
  · rw [pc_Cfun_eq, norm_mul, norm_mul]
    have ha := (h3 (1 - z) (by rw [hre2]; linarith) (by rw [him2]; exact hz3)).1
    rw [him2] at ha
    have hb := (h2 (1 + z) (by rw [hre1]; linarith) (by rw [him1]; exact hz3)).1
    rw [him1] at hb
    have he : ‖∏' p : ℕ, (1 + EF p z)‖ ≤ K2 := hE z hzκ
    have hsplit : (1 + |z.im|) ^ (ε / 2) * (1 + |z.im|) ^ (ε / 2) = (1 + |z.im|) ^ ε := by
      rw [← Real.rpow_add hTpos, add_halves]
    have hTh : 0 ≤ (1 + |z.im|) ^ (ε / 2) := Real.rpow_nonneg hTpos.le _
    have hC1K1T : 0 ≤ (C1 + K1) * (1 + |z.im|) ^ ε := by positivity
    calc ‖riemannZeta (1 - z)‖ * ‖riemannZeta (1 + z)‖ * ‖∏' p : ℕ, (1 + EF p z)‖
        ≤ (C3 * (1 + |z.im|) ^ (ε / 2)) * (C2 * (1 + |z.im|) ^ (ε / 2)) * K2 := by
          gcongr
      _ = C3 * C2 * K2 * ((1 + |z.im|) ^ (ε / 2) * (1 + |z.im|) ^ (ε / 2)) := by ring
      _ = C3 * C2 * K2 * (1 + |z.im|) ^ ε := by rw [hsplit]
      _ ≤ (C1 + K1 + C3 * C2 * K2) * (1 + |z.im|) ^ ε := by linarith

theorem PC_line_bound (hRH : RiemannHypothesis) {x₀ ε : ℝ} (hx : 0 < x₀) (hx' : x₀ ≤ 1 / 8)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ,
      ‖Pfun ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ C * (1 + |r|) ^ ε ∧
      ‖Cfun ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ C * (1 + |r|) ^ ε := by
  obtain ⟨C0, hC0, h0⟩ := PC_strip_bound hRH (c := 1 / 4) (ε := ε) (by norm_num)
    (by norm_num) hε
  have hcont : Continuous fun r : ℝ => (x₀ : ℂ) + (r : ℂ) * I := by fun_prop
  have hK : IsCompact ((fun r : ℝ => (x₀ : ℂ) + (r : ℂ) * I) '' Set.Icc (-1) 1) :=
    isCompact_Icc.image hcont
  have hsub : (fun r : ℝ => (x₀ : ℂ) + (r : ℂ) * I) '' Set.Icc (-1) 1 ⊆
      {z : ℂ | -1 / 2 < z.re ∧ z ≠ 0} := by
    rintro _ ⟨r, _, rfl⟩
    have hre : ((x₀ : ℂ) + (r : ℂ) * I).re = x₀ := by simp
    refine ⟨by rw [hre]; linarith, fun h => ?_⟩
    have h2 : (x₀ : ℂ) + (r : ℂ) * I = 0 := h
    have h' : ((x₀ : ℂ) + (r : ℂ) * I).re = 0 := by rw [h2, Complex.zero_re]
    rw [hre] at h'
    linarith
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn
    ((Pfun_differentiableOn hRH).continuousOn.mono hsub)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn
    ((Cfun_differentiableOn hRH).continuousOn.mono hsub)
  refine ⟨C0 + |B1| + |B2|, by positivity, ?_⟩
  intro r
  have hre : ((x₀ : ℂ) + (r : ℂ) * I).re = x₀ := by simp
  have him : ((x₀ : ℂ) + (r : ℂ) * I).im = r := by simp
  have hT : 1 ≤ (1 + |r|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg r]) hε.le
  have hT0 : 0 ≤ (1 + |r|) ^ ε := by linarith
  have hB1T : |B1| ≤ |B1| * (1 + |r|) ^ ε := le_mul_of_one_le_right (abs_nonneg _) hT
  have hB2T : |B2| ≤ |B2| * (1 + |r|) ^ ε := le_mul_of_one_le_right (abs_nonneg _) hT
  have hC0T : 0 ≤ C0 * (1 + |r|) ^ ε := mul_nonneg hC0.le hT0
  have hexp : (C0 + |B1| + |B2|) * (1 + |r|) ^ ε =
      C0 * (1 + |r|) ^ ε + |B1| * (1 + |r|) ^ ε + |B2| * (1 + |r|) ^ ε := by ring
  rw [hexp]
  by_cases hr : 1 ≤ |r|
  · have h := h0 ((x₀ : ℂ) + (r : ℂ) * I) (by rw [hre]; linarith) (by rw [hre]; exact hx')
      (by rw [him]; exact hr)
    rw [him] at h
    have hb1 := abs_nonneg B1
    have hb2 := abs_nonneg B2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hmem : (x₀ : ℂ) + (r : ℂ) * I ∈
        (fun r : ℝ => (x₀ : ℂ) + (r : ℂ) * I) '' Set.Icc (-1) 1 := by
      have hr' := abs_le.mp (le_of_lt (not_le.mp hr))
      exact ⟨r, ⟨hr'.1, hr'.2⟩, rfl⟩
    have hb1 := (hB1 _ hmem).trans (le_abs_self B1)
    have hb2 := (hB2 _ hmem).trans (le_abs_self B2)
    have hb1' := abs_nonneg B1
    have hb2' := abs_nonneg B2
    exact ⟨by linarith, by linarith⟩

end

end GouLegendre
