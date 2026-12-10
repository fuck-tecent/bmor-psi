import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.InterpAux3

/-!
Helpers for the interpolation family, part 4: the three-lines step in the coordinates of a
numerator variable `w = w0 + σ ξ` (`σ = ±1`, `w0` on the critical line), and the identification
of `Fq` with `Rsum - raw` away from the junk values.
-/

namespace GouB2

open Complex.HadamardThreeLines

/-- `interp_core` for a function `F` of a numerator variable `w`, along `w = w0 + σ ξ`. -/
theorem interp_apply (K κ C1 B C2 D : ℝ) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hC1 : 0 ≤ C1) (hB : 0 ≤ B)
    (hC2 : 0 ≤ C2) (hD : 0 ≤ D) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ (q : ℕ) (F : ℂ → ℂ) (w0 : ℂ) (σ H T θ : ℝ), 1 ≤ q → 0 ≤ H →
      w0.re = 1 / 2 → (σ = 1 ∨ σ = -1) →
      79 * Real.log (2 * (q : ℝ)) ≤ T → 0 ≤ θ → θ ≤ 1 / 8 →
      DiffContOnCl ℂ (fun ξ : ℂ => F (w0 + (σ : ℂ) * ξ)) (verticalStrip 0 (1 / 8)) →
      (∀ (w : ℂ) (x : ℝ), 0 ≤ x → x ≤ 1 / 8 → w.re = 1 / 2 + σ * x →
        ‖F w‖ ≤ C2 * (q : ℝ) ^ K * (1 + H + |w.im - w0.im|) ^ D) →
      (∀ w : ℂ, w.re = 1 / 2 → |w.im - w0.im| ≤ T →
        ‖F w‖ ≤ C1 * (q : ℝ) ^ κ * (1 + H + |w.im - w0.im|) ^ B) →
      ‖F (w0 + (σ : ℂ) * (θ : ℂ))‖ ≤ C3 * (q : ℝ) ^ (κ + 8 * θ * K) * (1 + H) ^ (B + D) := by
  obtain ⟨C3, hC3, hcore⟩ := interp_core K κ C1 B C2 D hK hκ hC1 hB hC2 hD
  refine ⟨C3, hC3, ?_⟩
  intro q F w0 σ H T θ hq hH h0 hσ hT hθ0 hθ1 hd hpoly hleft
  have key : ∀ ξ : ℂ, (w0 + (σ : ℂ) * ξ).re = 1 / 2 + σ * ξ.re ∧
      (w0 + (σ : ℂ) * ξ).im - w0.im = σ * ξ.im := by
    intro ξ
    rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h0]
    exact ⟨rfl, by ring⟩
  have habs : ∀ x : ℝ, |σ * x| = |x| := by
    intro x
    rcases hσ with h | h <;> rw [h] <;> simp
  refine hcore q (fun ξ : ℂ => F (w0 + (σ : ℂ) * ξ)) H T θ hq hH hT hθ0 hθ1 hd ?_ ?_
  · intro ξ h1 h2
    obtain ⟨e1, e2⟩ := key ξ
    have h := hpoly (w0 + (σ : ℂ) * ξ) ξ.re h1 h2 e1
    rw [e2, habs] at h
    exact h
  · intro ξ h1 h2
    obtain ⟨e1, e2⟩ := key ξ
    rw [h1, mul_zero, add_zero] at e1
    have h := hleft (w0 + (σ : ℂ) * ξ) e1 (by rw [e2, habs]; exact h2)
    rw [e2, habs] at h
    exact h

theorem interp_strip_comp (F : ℂ → ℂ) (w0 : ℂ) (h0 : w0.re = 1 / 2) (σ l u : ℝ)
    (hmap : ∀ x : ℝ, 0 < x → x < 1 / 8 → l < 1 / 2 + σ * x ∧ 1 / 2 + σ * x < u)
    (hF : DiffContOnCl ℂ F (verticalStrip l u)) :
    DiffContOnCl ℂ (fun ξ : ℂ => F (w0 + (σ : ℂ) * ξ)) (verticalStrip 0 (1 / 8)) := by
  have hf : Differentiable ℂ (fun ξ : ℂ => w0 + (σ : ℂ) * ξ) := by fun_prop
  refine hF.comp hf.diffContOnCl ?_
  intro ξ hξ
  obtain ⟨hξ1, hξ2⟩ := hξ
  show l < (w0 + (σ : ℂ) * ξ).re ∧ (w0 + (σ : ℂ) * ξ).re < u
  rw [Complex.add_re, Complex.re_ofReal_mul, h0]
  exact hmap ξ.re hξ1 hξ2

/-- The point `1/2 + i y + σ θ` in coordinates. -/
theorem interp_base_point (w : ℂ) (σ : ℝ) (hsign : w.re - 1 / 2 = σ * |w.re - 1 / 2|) :
    (((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I).re = 1 / 2 ∧
    (((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I).im = w.im ∧
    ((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I + (σ : ℂ) * ((|w.re - 1 / 2| : ℝ) : ℂ) = w := by
  have h1 : (((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I).re = 1 / 2 := by simp
  have h2 : (((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I).im = w.im := by simp
  refine ⟨h1, h2, ?_⟩
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, h1, ← hsign]
    ring
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, h2]
    ring

theorem interp_Fq_eq_raw (q : ℕ) [NeZero q] {a b s t : ℂ} (hab : a + b ≠ 1) (h1 : a + t ≠ 1)
    (h2 : b + s ≠ 1) (h3 : 1 - b + t ≠ 1) (h4 : 1 - a + s ≠ 1) :
    Fq q a b s t = Rsum q a b s t - raw q a b s t := by
  unfold Fq
  rw [interp_Mcont_of_ne q hab, interp_rawH_eq_raw q h1 h2 h3 h4]

theorem interp_sg_re_im (η x : ℝ) : (sg η x).re = 1 / 2 + η ∧ (sg η x).im = x := by
  constructor <;> simp [sg]

/-- Heights of a point of a torus. -/
theorem interp_torus_im {X η : ℝ} (hη' : η ≤ 1 / 16) (hX : 1 / 2 ≤ X) (x' w' : ℝ)
    (h1 : |x'| ≤ 10 * X) (h2 : |w'| ≤ η / 8) :
    |x' + w'| ≤ 11 * X ∧ |x' + w'| ≤ |x'| + 1 ∧ |-(x' + w')| ≤ 11 * X ∧
      |-(x' + w')| ≤ |x'| + 1 := by
  have a1 := le_abs_self x'
  have a2 := neg_abs_le x'
  have b1 := le_abs_self w'
  have b2 := neg_abs_le w'
  have h3 : |x' + w'| ≤ |x'| + |w'| := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_neg]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end GouB2
