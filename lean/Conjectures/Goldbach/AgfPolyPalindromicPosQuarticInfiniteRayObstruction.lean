import Mathlib

open Polynomial in
theorem Conjectures.Goldbach.AgfPolyPalindromicPosQuarticInfiniteRayObstruction : (by
  classical
  exact
    let pal4 : ℤ → ℤ → ℤ → Polynomial ℤ := fun a b c =>
      Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3 +
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a
    (∀ b : ℤ, pal4 1 b 2 = (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1)) ∧
    (∀ B : ℤ,
      ¬ ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
        1 ≤ a₁ ∧ 1 ≤ b₁ ∧ 1 ≤ c₁ ∧ 1 ≤ a₂ ∧ 1 ≤ b₂ ∧ 1 ≤ c₂ ∧
        Irreducible (pal4 a₁ b₁ c₁) ∧ Irreducible (pal4 a₂ b₂ c₂) ∧
        a₁ + a₂ = 2 ∧ b₁ + b₂ = B ∧ c₁ + c₂ = 3)) := by
  intro f
  have hf (b : ℤ) : f 1 b 2 = (X^2+1)*(X^2+C b*X+1) := by
    simp only [f, map_one, map_ofNat]
    ring
  have hh (g : Polynomial ℤ) (h : g.coeff 2 = 1) : ¬IsUnit g := by
    intro e
    have he := natDegree_eq_zero_of_isUnit e
    have hz := coeff_eq_zero_of_natDegree_lt (p := g) (n := 2) (by omega)
    rw [h] at hz
    exact one_ne_zero hz
  have hnot (b : ℤ) : ¬Irreducible (f 1 b 2) := by
    intro h
    rcases h.isUnit_or_isUnit (hf b) with hu | hu
    · exact hh _ (by norm_num [coeff_X_pow, coeff_one]) hu
    · exact hh _ (by rw [coeff_add, coeff_add, coeff_C_mul]; norm_num [coeff_X_pow, coeff_one, coeff_X]) hu
  refine ⟨hf, ?_⟩
  rintro B ⟨a,b,c,d,e,g,ha,_,hc,hd,_,hg,h₁,h₂,h₃,_,h₄⟩
  have ha' : a = 1 := by omega
  have hd' : d = 1 := by omega
  subst a d
  rcases (show c = 2 ∨ g = 2 by omega) with rfl | rfl
  · exact hnot b h₁
  · exact hnot e h₂
