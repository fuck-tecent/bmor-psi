import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.PairFormula
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.ContourShift
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.BlockCore
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.BlockArith

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- Mean square of a block transform over a short window. -/
theorem block_bound {ω : ℝ} (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hRC : RC ω) (hRH : RiemannHypothesis)
    {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (hε : 0 < ε) :
    ∃ C H₀ : ℝ, 0 < C ∧ 8 ≤ H₀ ∧ ∀ H H₁ H₂ τ₀ : ℝ, H₀ ≤ H → H ≤ H₁ → H₁ ≤ H₂ → H₂ ≤ 2 * H →
      H ^ (4 / 3 : ℝ) ≤ Real.exp τ₀ →
      ∫ v in (τ₀ - 100 / H ^ ω)..(τ₀ + 100 / H ^ ω), ‖Bfun (1 / 2 + η) H₁ H₂ v‖ ^ 2 ≤
        C * H ^ (1 - ω + ε) := by
  set e : ℝ := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set ε₁ : ℝ := e / 4 with hε₁
  set ε' : ℝ := e / 8 with hε'
  have hε₁0 : 0 < ε₁ := by positivity
  have hε'0 : 0 < ε' := by positivity
  have hd : (1 / 2 : ℝ) < 1 / 2 + η := by linarith
  have hd1 : (1 / 2 + η : ℝ) < 1 := by linarith
  obtain ⟨C₁, Q₀, hC₁, hQ₀, hpair⟩ := pair_formula (ω := ω) (by linarith) hRC hRH hη hη' hε₁0
  obtain ⟨C₃, hC₃, hPC⟩ := PC_line_bound hRH (x₀ := 2 * η) (ε := ε₁) (by positivity)
    (by linarith) hε₁0
  obtain ⟨CF, hCF, hF⟩ := Zl_line_bound hRH hd hd1 hε'0
  obtain ⟨Cm, hCm, hmain⟩ := main_term_bound hRH hη hη' (c := 2 / 5) (ε := ε₁) (by norm_num)
    (by norm_num) hε₁0 (by linarith)
  obtain ⟨Ck, hCk, hmom⟩ := phiR_moments
  set Ctot : ℝ := 8 * Cm + (32 * CF ^ 2 + C₁) * Ck + 4 * C₁ * Ck + (16 * CF ^ 2 + 2 * C₃) * Ck
    with hCtot
  have hCtot0 : 0 < Ctot := by positivity
  refine ⟨1200 * Real.pi * Ctot, max Q₀ (max 8 ((100 : ℝ) ^ (1 / ω))), by positivity,
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro H H₁ H₂ τ₀ hH hH1 h12 hH2 hτ
  have hHQ : Q₀ ≤ H := le_trans (le_max_left _ _) hH
  have hH8 : (8 : ℝ) ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH100 : (100 : ℝ) ^ (1 / ω) ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hH0 : 0 < H := by linarith
  have hH1' : (1 : ℝ) ≤ H := by linarith
  have hHω : (100 : ℝ) ≤ H ^ ω := by
    have h1 : ((100 : ℝ) ^ (1 / ω)) ^ ω ≤ H ^ ω :=
      Real.rpow_le_rpow (by positivity) hH100 hω.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hω.ne', Real.rpow_one] at h1
  set M : ℝ := H ^ ω / 100 with hMdef
  have hM1 : 1 ≤ M := by
    rw [hMdef, le_div_iff₀ (by norm_num)]
    linarith
  have hM0 : 0 < M := by linarith
  have hMω : M ≤ H ^ ω := by
    rw [hMdef]
    have := Real.rpow_pos_of_pos hH0 ω
    linarith
  have hMhalf : M ≤ H ^ (1 / 2 : ℝ) :=
    hMω.trans (Real.rpow_le_rpow_of_exponent_le hH1' hω2)
  have hMpow : ∀ a : ℝ, 0 ≤ a → M ^ a ≤ H ^ (a / 2) := by
    intro a ha
    calc M ^ a ≤ (H ^ (1 / 2 : ℝ)) ^ a := Real.rpow_le_rpow hM0.le hMhalf ha
      _ = H ^ (a / 2) := by
          rw [← Real.rpow_mul hH0.le]
          congr 1
          ring
  have h2M : 2 * M ≤ H₁ ^ (1 / 2 : ℝ) := by
    have h1 : 2 * M ≤ H ^ (1 / 2 : ℝ) := by
      have h2 : H ^ ω ≤ H ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1' hω2
      rw [hMdef]
      have := Real.rpow_pos_of_pos hH0 ω
      linarith
    exact h1.trans (Real.rpow_le_rpow hH0.le hH1 (by norm_num))
  have hMH : 2 * M ≤ H := by
    have h1 : H ^ (1 / 2 : ℝ) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1' (by norm_num)
    rw [Real.rpow_one] at h1
    have h2 : 2 * M ≤ H ^ (1 / 2 : ℝ) := by
      have h3 : H ^ ω ≤ H ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1' hω2
      rw [hMdef]
      have := Real.rpow_pos_of_pos hH0 ω
      linarith
    linarith
  have hH₁8 : (8 : ℝ) ≤ H₁ := by linarith
  have hH₂0 : 0 < H₂ := by linarith
  -- the sup bound for the line function
  set A : ℝ := CF * (1 + 3 * H) ^ ε' with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hgc : Continuous (gline (1 / 2 + η)) := Zl_line_continuous hRH hd hd1
  have hgb : ∀ y : ℝ, |y| ≤ 3 * H → ‖gline (1 / 2 + η) y‖ ≤ A := by
    intro y hy
    refine (hF y).trans ?_
    rw [hAdef]
    gcongr
  have hAb : ∀ t ∈ Set.Icc H₁ H₂, ‖gline (1 / 2 + η) t‖ ≤ A := by
    intro t ht
    apply hgb
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hKb : ∀ r : ℝ, |r| ≤ 2 * M → ∀ t ∈ Set.Icc H₁ H₂, ‖gline (1 / 2 + η) (t - r)‖ ≤ A := by
    intro r hr t ht
    apply hgb
    have h1 : |t - r| ≤ |t| + |r| := abs_sub _ _
    have h2 : |t| = t := abs_of_nonneg (by linarith [ht.1])
    linarith [ht.2]
  -- inputs for the core estimate
  have hpair' : ∀ r : ℝ, |r| ≤ 2 * M →
      ‖(∫ t in H₁..H₂, Zl (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I) *
          Zl (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (t : ℂ) * I)) -
        Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤
        C₁ * H₂ ^ (1 - ω + ε₁) + C₁ * (1 + |r|) ^ (1 + ε₁) := by
    intro r hr
    exact hpair H₁ H₂ r (hHQ.trans hH1) h12 (by linarith) (hr.trans h2M)
  have hexp : H₂ ≤ Real.exp τ₀ := by
    have h1 : H ^ (1 : ℝ) * H ^ (1 / 3 : ℝ) = H ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hH0]
      norm_num
    have h2 : (2 : ℝ) ≤ H ^ (1 / 3 : ℝ) := by
      have h3 : (8 : ℝ) ^ (1 / 3 : ℝ) ≤ H ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hH8 (by norm_num)
      have h4 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    rw [Real.rpow_one] at h1
    nlinarith
  have hKint := main_integrand_integrable hRH hη hη' hM1 hH₁8 h12 τ₀
  have hmainb := hmain M H₁ H₂ τ₀ hM1 hH₁8 h12 (by linarith) hexp
  have hcore := block_core (d := 1 / 2 + η) (x₀ := 2 * η) (ω := ω) (ε₁ := ε₁) (C₁ := C₁)
    (C₃ := C₃) (Ck := Ck) (A := A) (K := A) (M := M) (H₁ := H₁) (H₂ := H₂) (τ₀ := τ₀)
    (by positivity) hε₁0.le (by linarith) hC₁.le hC₃.le hA0 hA0 hM1 hH₁8 h12 hgc hpair' hPC hAb
    hKb hKint hmainb (fun a ha ha' => hmom M a hM1 ha ha')
  -- window width
  have hwidth : 100 / H ^ ω = 1 / M := by
    rw [hMdef]
    field_simp
  rw [hwidth]
  refine hcore.trans ?_
  -- arithmetic
  have hε₁e : ε₁ = e / 4 := rfl
  have hε'e : ε' = e / 8 := rfl
  have hAle : A ≤ 4 * CF * H ^ (e / 8) := arith_A hCF.le hH1' he0.le he1
  have hAA : A * A ≤ 16 * CF ^ 2 * H ^ (2 * (e / 8)) := arith_AA hCF.le hH1' hA0 hAle
  have hE : Real.exp (-(2 * η + 2 / 5) * τ₀) ≤ H ^ (-(8 / 15) : ℝ) := arith_E hH1' hη.le hτ
  have hE0 : 0 ≤ Real.exp (-(2 * η + 2 / 5) * τ₀) := (Real.exp_pos _).le
  have hT1 : Cm * H₂ ≤ 2 * Cm * H ^ (1 + e) := arith_T1 hCm.le hH1' hH2 he0.le
  have hT2 : Cm * (Real.exp (-(2 * η + 2 / 5) * τ₀) * (H₂ * M ^ (1 + e / 4))) ≤
      2 * Cm * H ^ (1 + e) := arith_T2 hCm.le hH1' hH₂0 hH2 hω2 hM0.le hMω he0.le hE0 hE
  have hT3 : Cm * (Real.exp (-(2 * η + 2 / 5) * τ₀) * (H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4))) ≤
      4 * Cm * H ^ (1 + e) := arith_T3 hCm.le hH1' hH₂0 hH2 hω2 hM0.le hMω he0.le hE0 hE
  have hT4 : (2 * (A * A) + C₁) * (Ck * M ^ (1 + (1 + e / 4))) ≤
      (32 * CF ^ 2 + C₁) * Ck * H ^ (1 + e) :=
    arith_T4 hCF.le hC₁.le hCk.le hH1' hω2 hM0.le hMω he0.le hA0 hAA
  have hT5 : C₁ * H₂ ^ (1 - ω + e / 4) * (Ck * M ^ (1 + (0 : ℝ))) ≤
      4 * C₁ * Ck * H ^ (1 + e) :=
    arith_T5 hC₁.le hCk.le hH1' hH₂0 hH2 hω hω2 hM0.le hMω he0.le he1
  have hT6 : ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) *
      (Ck * M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2)) ≤
      (16 * CF ^ 2 + 2 * C₃) * Ck * H ^ (1 + e) :=
    arith_T6 hCF.le hC₃.le hCk.le hH1' hH1 h12 hH2 hM1 he0.le he1 hA0 hAA
  have hBm : Cm * (H₂ + Real.exp (-(2 * η + 2 / 5) * τ₀) *
      (H₂ * M ^ (1 + e / 4) + H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4))) ≤ 8 * Cm * H ^ (1 + e) := by
    have hsplit : Cm * (H₂ + Real.exp (-(2 * η + 2 / 5) * τ₀) *
        (H₂ * M ^ (1 + e / 4) + H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4))) =
        Cm * H₂ + Cm * (Real.exp (-(2 * η + 2 / 5) * τ₀) * (H₂ * M ^ (1 + e / 4))) +
        Cm * (Real.exp (-(2 * η + 2 / 5) * τ₀) * (H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4))) := by ring
    rw [hsplit]
    linarith
  have htotal : Cm * (H₂ + Real.exp (-(2 * η + 2 / 5) * τ₀) *
        (H₂ * M ^ (1 + e / 4) + H₂ ^ (1 + 2 / 5 : ℝ) * M ^ (e / 4))) +
      ((2 * (A * A) + C₁) * (Ck * M ^ (1 + (1 + e / 4))) +
        C₁ * H₂ ^ (1 - ω + e / 4) * (Ck * M ^ (1 + (0 : ℝ))) +
        ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) *
          (Ck * M ^ (1 + e / 4) * Real.exp (-M ^ 2 / 2))) ≤ Ctot * H ^ (1 + e) := by
    rw [hCtot]
    linarith
  have hfin : 6 / M * (2 * Real.pi * (Ctot * H ^ (1 + e))) ≤
      1200 * Real.pi * Ctot * H ^ (1 - ω + ε) := arith_fin hCtot0.le hH1' heε
  refine le_trans ?_ hfin
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact htotal

end

end GouLegendre
