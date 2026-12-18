import Conjectures.TriangleLogSaving.Lc3.CRough

noncomputable section
namespace LC3
open Finset Filter
open scoped Classical

theorem to_tagged
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
      ∀ Y : ℝ, (N M:ℝ)^((23:ℝ)/1000) ≤ Y → Y ≤ N M →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ∀ a : (Fin (M / B M) → Bool) → Bool,
        ‖∑ n ∈ rough (N M) Y, χ (n : ZMod 73) * lab M (B M) a n‖ ≤
          ε*N M/Real.log (N M)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in Filter.atTop,
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ∀ a : (Fin (M / B M) → Bool) → Bool,
        ‖∑ x ∈ C M, if a (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0‖ ≤
          ε*N M/Real.log (N M) := by
  intro ε he
  filter_upwards [eventually_ge_atTop 100,h (ε/3) (by positivity)] with M hM hs χ hχ a
  have hz : 1 ≤ (N M:ℝ) := by
    have hp : 0 < N M := by unfold N H; positivity
    exact_mod_cast (Nat.succ_le_of_lt hp)
  have h₁ : (N M:ℝ)^((23:ℝ)/1000) ≤ (N M:ℝ)^((1:ℝ)/4) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have h₂ : (N M:ℝ)^((1:ℝ)/4) ≤ (N M:ℝ)^((1:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have h₃ : (N M:ℝ)^((1:ℝ)/2) ≤ N M :=
    (Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (Real.rpow_one _)
  rw [reduce_C M hM a χ]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (hs _ le_rfl (h₁.trans (h₂.trans h₃)) χ hχ a)
    (hs _ h₁ (h₂.trans h₃) χ hχ a))) (hs _ (h₁.trans h₂) h₃ χ hχ a)).trans_eq ?_
  ring

end LC3
end
