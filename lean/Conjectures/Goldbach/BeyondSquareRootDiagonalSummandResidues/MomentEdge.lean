import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentDefs

/- A translated eight-fold box restriction differs from a single box
restriction only in the two end strips. The strips may overlap. -/
namespace GBDiag

open Finset
open scoped BigOperators

noncomputable def cutT (T : ℕ) (ρ : ℤ → ℝ) (t : ℤ) := if t ∈ boxT T then ρ t else 0

private theorem edge_quad_nonneg {f : ℤ → ℝ} (hf : ∀ t, 0 ≤ f t) (x u v : ℤ) :
    0 ≤ quad f x u v :=
  mul_nonneg (mul_nonneg (mul_nonneg (hf _) (hf _)) (hf _)) (hf _)

theorem momG_nonneg {μ ρ : ℤ → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hρ : ∀ t, 0 ≤ ρ t)
    (W₀ a : ℕ) (h g z₁ z₂ z₃ x t : ℤ) :
    0 ≤ momG μ ρ W₀ a h g z₁ z₂ z₃ x t :=
  mul_nonneg (mul_nonneg (mul_nonneg (edge_quad_nonneg hμ _ _ _) (edge_quad_nonneg hμ _ _ _))
    (edge_quad_nonneg hμ _ _ _))
    (mul_nonneg (edge_quad_nonneg hρ _ _ _) (edge_quad_nonneg hρ _ _ _))

private theorem edge_strip_sum (s S : Finset ℤ) {F : ℤ → ℝ} (hF : ∀ t, 0 ≤ F t) :
    (∑ t ∈ s, if t ∈ S then F t else 0) ≤ ∑ t ∈ S, F t := by
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => hF _)

private theorem edge_sum (s l r : Finset ℤ) {F G : ℤ → ℝ}
    (hG : ∀ t, 0 ≤ G t) (hf : ∀ t, F t = 0 ∨ F t = G t)
    (he : ∀ t ∈ s, t ∉ l → t ∉ r → F t = G t) :
    |(∑ t ∈ s, F t) - ∑ t ∈ s, G t| ≤ (∑ t ∈ l, G t) + ∑ t ∈ r, G t := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (add_le_add (edge_strip_sum s l hG) (edge_strip_sum s r hG)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hn := hG t
  by_cases h₁ : t ∈ l
  · rcases hf t with h|h <;> by_cases h₂ : t ∈ r <;>
      simp [h, h₁, h₂, abs_of_nonneg hn, hn]
  · by_cases h₂ : t ∈ r
    · rcases hf t with h|h <;> simp [h, h₁, h₂, abs_of_nonneg hn, hn]
    · simp [he t ht h₁ h₂, h₁, h₂]

private theorem edge_quad_cut (T : ℕ) (ρ : ℤ → ℝ) (t u v : ℤ) :
    quad (cutT T ρ) t u v = 0 ∨ quad (cutT T ρ) t u v = quad ρ t u v := by
  simp only [quad, cutT]
  split_ifs <;> simp

private theorem edge_expect {T N₂ : ℕ} {η : ℝ} {F G : ℤ → ℝ}
    (hT : 0 < T) (hη : (N₂ : ℝ) ≤ η * T) (hG : ∀ t, 0 ≤ G t)
    (hF : ∀ t, F t = 0 ∨ F t = G t)
    (he : ∀ t ∈ boxT T, t ∉ stripL T N₂ → t ∉ stripR T N₂ → F t = G t) :
    |(𝔼 t ∈ boxT T, F t) - (𝔼 t ∈ boxT T, G t)| ≤
      3 * η * ((𝔼 t ∈ stripL T N₂, G t) + (𝔼 t ∈ stripR T N₂, G t)) := by
  have s₀ : (boxT T).card = 2*T+1 := by rw [boxT, Int.card_Icc]; omega
  have sl : (stripL T N₂).card = 3*N₂ := by rw [stripL, Int.card_Icc]; omega
  have sr : (stripR T N₂).card = 3*N₂ := by rw [stripR, Int.card_Icc]; omega
  have hn : (0:ℝ) < (boxT T).card := by rw [s₀]; positivity
  have hη' : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg N₂).trans hη) (by exact_mod_cast hT)
  have hre : ((3*N₂:ℕ) : ℝ) ≤ 3 * η * (boxT T).card := by
    rw [s₀]
    push_cast
    nlinarith [mul_nonneg hη' (Nat.cast_nonneg T)]
  have hnn : 0 ≤ (𝔼 t ∈ stripL T N₂, G t) + (𝔼 t ∈ stripR T N₂, G t) := add_nonneg (expect_nonneg fun t _ => hG t) (expect_nonneg fun t _ => hG t)
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← sub_div,
    abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (edge_sum _ _ _ hG hF he).trans ?_
  rw [← card_mul_expect (stripL T N₂), ← card_mul_expect (stripR T N₂),
    sl, sr, ← mul_add, mul_right_comm (3 * η)]
  exact mul_le_mul_of_nonneg_right hre hnn

theorem momG_boundary {T N₂ W₀ a : ℕ} {μ ρ : ℤ → ℝ} {η : ℝ}
    (hT : 0 < T) (hη : (N₂ : ℝ) ≤ η * T)
    (hμ : ∀ x, 0 ≤ μ x) (hρ : ∀ t, 0 ≤ ρ t)
    (h g z₁ z₂ z₃ x : ℤ) (h₁ : |z₁| ≤ (N₂:ℤ))
    (h₂ : |z₂| ≤ (N₂:ℤ)) (h₃ : |z₃| ≤ (N₂:ℤ)) :
    |(𝔼 t ∈ boxT T, momG μ (cutT T ρ) W₀ a h g z₁ z₂ z₃ x t)
       - (𝔼 t ∈ boxT T, momG μ ρ W₀ a h g z₁ z₂ z₃ x t)| ≤
      3 * η * ((𝔼 t ∈ stripL T N₂, momG μ ρ W₀ a h g z₁ z₂ z₃ x t) +
        (𝔼 t ∈ stripR T N₂, momG μ ρ W₀ a h g z₁ z₂ z₃ x t)) := by
  refine edge_expect hT hη (momG_nonneg hμ hρ W₀ a h g z₁ z₂ z₃ x) ?_ ?_
  · intro t
    rcases edge_quad_cut T ρ t z₁ z₂ with h₄|h₄ <;>
      rcases edge_quad_cut T ρ (t + z₃) z₁ z₂ with h₅|h₅ <;>
      simp [momG,h₄,h₅]
  · intro t ht hl hr
    simp only [stripL, stripR, boxT, mem_Icc, abs_le] at h₁ h₂ h₃ ht hl hr
    have aux (y : ℤ) (hy : y = t ∨ y = t + z₃) :
        quad (cutT T ρ) y z₁ z₂ = quad ρ y z₁ z₂ := by
      have h₄ : y ∈ boxT T := mem_Icc.mpr (by omega)
      have h₅ : y + z₁ ∈ boxT T := mem_Icc.mpr (by omega)
      have h₆ : y + z₂ ∈ boxT T := mem_Icc.mpr (by omega)
      have h₇ : y + z₁ + z₂ ∈ boxT T := mem_Icc.mpr (by omega)
      simp [quad,cutT,h₄,h₅,h₆,h₇]
    simp only [momG, aux t (.inl rfl), aux (t+z₃) (.inr rfl)]

end GBDiag
