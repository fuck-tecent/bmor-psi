import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace RivatSargos2001
noncomputable section
open Real

/-- The seven monomial terms of Rivat's 1992 Theorem 2.11, in base-x
    logarithmic coordinates. Here x=MN, h=logₓH, n=logₓN. -/
def liuExponent (γ h n : ℝ) : Fin 7 → ℝ :=
  ![h+(13+γ)/14-4*n/14, h+1-n/3,
    3*h/4+1-γ/4+n/12, 19*h/24+(23-4*γ)/24+n/24,
    h+(23+γ)/24-9*n/24, 3*h/4+3/4+n/4, h+(3+γ)/4-n/4]

/-- For γ>11/13, choose the longer of the two variables as N before
    applying the seven-term bound. All powers then save uniformly. -/
theorem liu_seven_term_saving {γ n h δ : ℝ} (hδ : 0 < δ)
    (hmargin : 100*δ ≤ 13*γ-11) (hγ : γ ≤ 1)
    (hh : h ≤ 1-γ+δ) (hn₀ : 1/2 ≤ n) (hn₁ : n ≤ 3*γ-2-16*δ) :
    ∀ i, liuExponent γ h n i ≤ 1-2*δ := by
  intro i
  fin_cases i <;> simp [liuExponent] <;> linarith

/-- The two orientations of the longer-variable estimate cover precisely
    the central interval used to obtain Theorem 5.5. -/
theorem liu_central_orientation {γ n δ : ℝ}
    (hn₀ : 3*(1-γ)+16*δ ≤ n) (hn₁ : n ≤ 3*γ-2-16*δ) :
    (1/2 ≤ n ∧ n ≤ 3*γ-2-16*δ) ∨
      (1/2 ≤ 1-n ∧ 1-n ≤ 3*γ-2-16*δ) := by
  rcases le_total (1/2) n with h | h
  · exact Or.inl ⟨h,hn₁⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

/-- An additive error of δ in the exponent absorbs the logarithmic factor.
    The bound on S is the seven-term analytic input, as in Theorem 2.11. -/
theorem liu_block_power_of_seven_terms {γ n h δ x C L S : ℝ}
    (hδ : 0 < δ) (hmargin : 100*δ ≤ 13*γ-11) (hγ : γ ≤ 1)
    (hh : h ≤ 1-γ+δ) (hn₀ : 1/2 ≤ n) (hn₁ : n ≤ 3*γ-2-16*δ)
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hlog : L ≤ x^δ)
    (hseven : S ≤ C * L * ∑ i : Fin 7, x^(liuExponent γ h n i)) :
    S ≤ (7*C)*x^(1-δ) := by
  have hcomp := liu_seven_term_saving hδ hmargin hγ hh hn₀ hn₁
  have hs : (∑ i : Fin 7, x^(liuExponent γ h n i)) ≤ 7*x^(1-2*δ) := by
    apply (Finset.sum_le_sum (g := fun _ => x^(1-2*δ))
      (fun i _ => Real.rpow_le_rpow_of_exponent_le hx (hcomp i))).trans_eq
    simp
  calc
    _ ≤ _ := hseven
    _ ≤ (C*x^δ)*(7*x^(1-2*δ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hC) hs (Finset.sum_nonneg (fun i _ => by positivity)) (by positivity)
    _ = (7*C)*(x^δ*x^(1-2*δ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < x)]; congr 2; ring

/-- With the Rivat-Sargos lower bound for γ, a positive margin can be
    left between the upper edge of Theorem 5.5 and the long Type I result. -/
theorem central_meets_long_typeI {γ : ℝ} (hg : 2426/2817 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ 100*δ ≤ 13*γ-11 ∧ 100*δ ≤ 27*γ-23 ∧
      4*(1-γ)+20*δ < 3*γ-2-16*δ ∧ 3*(1-γ)+16*δ < (γ-δ)/2 := by
  let δ := (γ-2426/2817)/10000
  exact ⟨δ,by dsimp [δ]; linarith,by dsimp [δ]; linarith,by dsimp [δ]; linarith,
    by dsimp [δ]; linarith,by dsimp [δ]; linarith⟩

/-- The older Fouvry-Iwaniec Theorem 3 (Rivat's Theorem 2.7) in the same
    normalized coordinates. The longer variable has exponent n. -/
def fouvryIwaniecExponent (γ h n : ℝ) : Fin 4 → ℝ :=
  ![h+(3+γ-n)/4, 1+h-3*n/10, 3/4+3*h/4+n/4, 1+(3*h-γ)/4+n/10]

/-- Fixed-parameter Fouvry-Iwaniec already suffices for the entire middle
    region needed here. No optimization in the shift parameter is required. -/
theorem four_term_middle_saving {γ n h δ : ℝ} (hδ : 0 < δ)
    (hmargin : 100*δ ≤ 20*γ-17) (hγ : γ ≤ 1)
    (hh : h ≤ 1-γ+δ) (hn₀ : 1/2 ≤ n) (hn₁ : n ≤ 3*γ-2-16*δ) :
    ∀ i, fouvryIwaniecExponent γ h n i ≤ 1-2*δ := by
  intro i
  fin_cases i <;> simp [fouvryIwaniecExponent] <;> linarith

/-- The four-term bound is an analytic input here. This implication
    supplies the exact normalization and absorbs its squared logarithm. -/
theorem middle_power_of_four_terms {γ n h δ x C L S : ℝ}
    (hδ : 0 < δ) (hmargin : 100*δ ≤ 20*γ-17) (hγ : γ ≤ 1)
    (hh : h ≤ 1-γ+δ) (hn₀ : 1/2 ≤ n) (hn₁ : n ≤ 3*γ-2-16*δ)
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hlog : L ≤ x^δ)
    (hfour : S ≤ C * L * ∑ i : Fin 4, x^(fouvryIwaniecExponent γ h n i)) :
    S ≤ (4*C)*x^(1-δ) := by
  have hcomp := four_term_middle_saving hδ hmargin hγ hh hn₀ hn₁
  have hs : (∑ i : Fin 4, x^(fouvryIwaniecExponent γ h n i)) ≤ 4*x^(1-2*δ) := by
    apply (Finset.sum_le_sum (g := fun _ => x^(1-2*δ))
      (fun i _ => Real.rpow_le_rpow_of_exponent_le hx (hcomp i))).trans_eq
    simp
  calc
    _ ≤ _ := hfour
    _ ≤ (C*x^δ)*(4*x^(1-2*δ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hC) hs (Finset.sum_nonneg (fun i _ => by positivity)) (by positivity)
    _ = (4*C)*(x^δ*x^(1-2*δ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < x)]; congr 2; ring

end
end RivatSargos2001