import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41A
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41B

/-! Lemma 4.1, part C: the slices of `k`, their Fourier transforms and the bounds
`(1 + |ξ|^8) |k̂| ≪ Λ^8/|Ξ|`, `(1 + |η|^8) |k̂| ≪ (Λ |Ξ|)^8/|Ξ|`, `|k̂| ≪ 1/|Ξ|`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory

/-- The constant of the eighth derivatives. -/
noncomputable def Cst (Mψ Mρ : ℝ) : ℝ :=
  ((Nat.factorial 8 : ℝ) * Mψ) * ((Nat.factorial 8 : ℝ) * Mρ) *
    ((Nat.factorial 8 : ℝ) * Mρ) * ((Nat.factorial 8 : ℝ) * 1)

theorem Cst_nonneg {Mψ Mρ : ℝ} (h1 : 0 ≤ Mψ) (h2 : 0 ≤ Mρ) : 0 ≤ Cst Mψ Mρ := by
  unfold Cst; positivity

theorem slice_contDiff (ψ ρ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) : ContDiff ℝ (⊤ : ℕ∞) (slice ψ ρ lamv G H₁ H₂) := by
  rw [slice_eq]
  have cg₁ := contDiff_ofReal_comp ψ hψ
  have cg₂ := contDiff_ofReal_comp ρ hρ
  have cL : ContDiff ℝ (⊤ : ℕ∞) (fun t => 2 * Real.pi * lamv * G t) := contDiff_const.mul hG
  exact (((cg₁.comp hG).mul (cg₂.comp hH₁)).mul (cg₂.comp hH₂)).mul (contDiff_expI.comp cL)

theorem bd_exp2_one (f : ℝ → ℝ) (c₁ b₁ c₂ b₂ : ℝ)
    (hf : f = fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)) (t D : ℝ)
    (hD : 1 ≤ D) (hft : |f t| ≤ D) :
    ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i f t‖ ≤ D ^ i := by
  intro i hi _
  have e : ‖iteratedFDeriv ℝ i f t‖ = |f t| := by
    subst hf; exact norm_iter_exp2_one c₁ b₁ c₂ b₂ i t
  rw [e]; exact le_pow_of_le hft hD i hi

theorem bd_exp2 (f : ℝ → ℝ) (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hf : f = fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) (t D : ℝ)
    (hD : 1 ≤ D) (hft : |c₁| * Real.exp (a₁ * t + b₁) + |c₂| * Real.exp (a₂ * t + b₂) ≤ D) :
    ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i f t‖ ≤ D ^ i := by
  intro i hi _
  have e : ‖iteratedFDeriv ℝ i f t‖ ≤
      |c₁| * Real.exp (a₁ * t + b₁) + |c₂| * Real.exp (a₂ * t + b₂) := by
    subst hf; exact norm_iteratedFDeriv_exp2_le c₁ a₁ b₁ c₂ a₂ b₂ ha₁ ha₂ i t
  exact le_trans e (le_pow_of_le hft hD i hi)

section

variable (ψ ρ : ℝ → ℝ) (Ξ lamv : ℝ)

/-- The eighth derivative in `s`. -/
theorem kk_s8 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (d t : ℝ) :
    ‖iteratedDeriv 8 (fun s => kk ψ ρ Ξ lamv (s, d)) t‖ ≤
      Cst Mψ Mρ * (110 * (1 + |lamv|)) ^ 8 := by
  have e : (fun s => kk ψ ρ Ξ lamv (s, d)) = slice ψ ρ lamv
      (fun s => Ξ * (Real.exp (s + d / 2) - Real.exp (s - d / 2)))
      (fun s => Real.exp (s + d / 2)) (fun s => Real.exp (s - d / 2)) := rfl
  rw [e]
  have hΛ : 1 ≤ 1 + |lamv| := by have := abs_nonneg lamv; linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  refine le_trans (slice8 ψ ρ hψ hρ Mψ Mρ hMψ hMρ hψb hρb lamv _ _ _ (by fun_prop) (by fun_prop)
    (by fun_prop) 5 (10 * Real.pi * (1 + |lamv|)) 32 (by norm_num) (by positivity) (by norm_num)
    ?_ t) ?_
  · intro t hG hH1 hH2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact bd_exp2_one _ Ξ (d / 2) (-Ξ) (-(d / 2)) (by
        funext u
        rw [show (1 : ℝ) * u + d / 2 = u + d / 2 by ring,
          show (1 : ℝ) * u + -(d / 2) = u - d / 2 by ring]
        ring) t 5 (by norm_num) hG
    · apply bd_exp2_one _ (2 * Real.pi * lamv * Ξ) (d / 2) (-(2 * Real.pi * lamv * Ξ)) (-(d / 2))
        (by
          funext u
          rw [show (1 : ℝ) * u + d / 2 = u + d / 2 by ring,
            show (1 : ℝ) * u + -(d / 2) = u - d / 2 by ring]
          ring) t _ (by
            have : 1 ≤ Real.pi * (1 + |lamv|) := by nlinarith
            linarith)
      have hG' : |Ξ * (Real.exp (t + d / 2) - Real.exp (t - d / 2))| ≤ 5 := hG
      show |2 * Real.pi * lamv * (Ξ * (Real.exp (t + d / 2) - Real.exp (t - d / 2)))| ≤ _
      set g := Ξ * (Real.exp (t + d / 2) - Real.exp (t - d / 2)) with hg
      have ha : |2 * Real.pi * lamv * g| = 2 * Real.pi * (|lamv| * |g|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; ring
      rw [ha]
      have hl : |lamv| ≤ 1 + |lamv| := by linarith
      have h1 := mul_le_mul hl hG' (abs_nonneg _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    · exact bd_exp2_one _ 1 (d / 2) 0 0 (by
        funext u
        rw [show (1 : ℝ) * u + d / 2 = u + d / 2 by ring]
        ring) t 32 (by norm_num) (by rw [abs_of_pos (Real.exp_pos _)]; exact hH1)
    · exact bd_exp2_one _ 1 (-(d / 2)) 0 0 (by
        funext u
        rw [show (1 : ℝ) * u + -(d / 2) = u - d / 2 by ring]
        ring) t 32 (by norm_num) (by rw [abs_of_pos (Real.exp_pos _)]; exact hH2)
  · have hC := Cst_nonneg hMψ hMρ
    unfold Cst at hC ⊢
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    have : Real.pi * (1 + |lamv|) ≤ 3.15 * (1 + |lamv|) :=
      mul_le_mul_of_nonneg_right hpi2.le (by linarith)
    linarith [abs_nonneg lamv]

/-- The eighth derivative in `d`. -/
theorem kk_d8 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (s t : ℝ) :
    ‖iteratedDeriv 8 (fun d => kk ψ ρ Ξ lamv (s, d)) t‖ ≤
      Cst Mψ Mρ * (600 * (1 + |lamv|) * |Ξ|) ^ 8 := by
  have e : (fun d => kk ψ ρ Ξ lamv (s, d)) = slice ψ ρ lamv
      (fun d => Ξ * (Real.exp (s + d / 2) - Real.exp (s - d / 2)))
      (fun d => Real.exp (s + d / 2)) (fun d => Real.exp (s - d / 2)) := by
    funext d; rfl
  rw [e]
  have hΛ : 1 ≤ 1 + |lamv| := by have := abs_nonneg lamv; linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hh : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have ha1 : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have ha2 : |(-1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_neg (by norm_num)]; norm_num
  have e1 : ∀ u : ℝ, Real.exp (1 / 2 * u + s) = Real.exp (s + u / 2) := fun u => by ring_nf
  have e2 : ∀ u : ℝ, Real.exp (-1 / 2 * u + s) = Real.exp (s - u / 2) := fun u => by ring_nf
  refine le_trans (slice8 ψ ρ hψ hρ Mψ Mρ hMψ hMρ hψb hρb lamv _ _ _ (by fun_prop) (by fun_prop)
    (by fun_prop) (64 * |Ξ|) (128 * Real.pi * (1 + |lamv|) * |Ξ|) 32 (by positivity)
    (by positivity) (by norm_num) ?_ t) ?_
  · intro t hG hH1 hH2
    have hH1' : Real.exp (s + t / 2) ≤ 32 := hH1
    have hH2' : Real.exp (s - t / 2) ≤ 32 := hH2
    have p1 := Real.exp_pos (s + t / 2)
    have p2 := Real.exp_pos (s - t / 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply bd_exp2 _ Ξ (1 / 2) s (-Ξ) (-1 / 2) s ha1 ha2 (by funext u; rw [e1, e2]; ring) t _
        (by linarith)
      rw [e1, e2, abs_neg]
      have q1 := mul_le_mul_of_nonneg_left hH1' (abs_nonneg Ξ)
      have q2 := mul_le_mul_of_nonneg_left hH2' (abs_nonneg Ξ)
      linarith
    · apply bd_exp2 _ (2 * Real.pi * lamv * Ξ) (1 / 2) s (-(2 * Real.pi * lamv * Ξ)) (-1 / 2) s
        ha1 ha2 (by funext u; rw [e1, e2]; ring) t _ (by
          have h1 : 1 ≤ (1 + |lamv|) * |Ξ| := by nlinarith
          have h2 : 1 ≤ Real.pi * ((1 + |lamv|) * |Ξ|) := by nlinarith
          nlinarith)
      have ha : |2 * Real.pi * lamv * Ξ| = 2 * Real.pi * (|lamv| * |Ξ|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; ring
      rw [e1, e2, abs_neg, ha]
      have hl : |lamv| ≤ 1 + |lamv| := by linarith
      have h3 : |lamv| * |Ξ| ≤ (1 + |lamv|) * |Ξ| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
      have h4 : 0 ≤ |lamv| * |Ξ| := by positivity
      have h5 : 2 * Real.pi * (|lamv| * |Ξ|) * (Real.exp (s + t / 2) + Real.exp (s - t / 2)) ≤
          2 * Real.pi * ((1 + |lamv|) * |Ξ|) * 64 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (by linarith)
          (by positivity) (by positivity)
      nlinarith
    · exact bd_exp2 _ 1 (1 / 2) s 0 (1 / 2) s ha1 ha1 (by funext u; rw [e1]; ring) t 32
        (by norm_num) (by rw [e1]; simp; linarith)
    · exact bd_exp2 _ 1 (-1 / 2) s 0 (-1 / 2) s ha2 ha2 (by funext u; rw [e2]; ring) t 32
        (by norm_num) (by rw [e2]; simp; linarith)
  · have hC := Cst_nonneg hMψ hMρ
    unfold Cst at hC ⊢
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    have hX : 10 ≤ (1 + |lamv|) * |Ξ| := by nlinarith
    have : Real.pi * ((1 + |lamv|) * |Ξ|) ≤ 3.15 * ((1 + |lamv|) * |Ξ|) :=
      mul_le_mul_of_nonneg_right hpi2.le (by linarith)
    have hΞΛ : |Ξ| ≤ (1 + |lamv|) * |Ξ| := by nlinarith [abs_nonneg Ξ]
    nlinarith

end

end KcShiftTII.L41
