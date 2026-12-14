import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Bounds
import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Slopes

namespace RudnevStevens

open Slopes

noncomputable section

/-- Proposition 1 in a squared, denominator-free form on each selected slope layer. -/
def PopularSlopeEstimate : Prop :=
  ∃ CP : ℝ, 0 < CP ∧ ∀ A : Finset ℝ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
    ∀ j ≤ Nat.log 2 A.card, (layer A j).Nonempty →
      (∑ lam ∈ ratios A, (multiplicity A lam : ℝ)^2) ≤
        16 * Real.log A.card * ((layer A j).card : ℝ) * ((2 ^ j : ℕ) : ℝ)^2 →
      ∃ G : Finset ℝ, G ⊆ layer A j ∧ (layer A j).card ≤ 64 * G.card ∧
        ∃ T : ℝ, 1 ≤ T ∧ (∀ lam ∈ G, T ≤ ((slopeProducts A lam).card : ℝ)) ∧
          (A.card : ℝ)^36 ≤ CP*T^2*((layer A j).card : ℝ)*
            ((products A).card : ℝ)^8*((sums A).card : ℝ)^16*
            (max 1 (Real.log A.card))^14

/-- The represented-product estimate with a uniform logarithmic loss. -/
def RatioRepresentationEstimate : Prop :=
  ∃ loss : ℕ, ∃ C4 : ℝ, 0 < C4 ∧ ∀ (B P : Finset ℝ) (T : ℝ), B.Nonempty →
    (∀ b ∈ B, 0 < b) → (∀ p ∈ P, 0 < p) → B.card ≤ P.card → 1 ≤ T →
    (∀ b ∈ B, T ≤ (multiplicity P b : ℝ)) →
    (B.card : ℝ)^41*T^33 ≤ C4*((sums B).card : ℝ)^19*
      (P.card : ℝ)^44*(max 1 (Real.log B.card))^loss

set_option maxRecDepth 4096 in
/-- Closing the two geometric estimates gives the frozen statement at every size. -/
theorem target_of_popular_slopes_and_ratio_representation
    (popular : PopularSlopeEstimate) (representation : RatioRepresentationEstimate) :
letI := Classical.propDecidable;
∀ ε : ℝ, ε > 0 → ∃ c : ℝ, c > 0 ∧ ∀ A : Finset ℝ, A.card ≥ 2 → (∀ a ∈ A, a > 0) →
  max (((Finset.image (fun p : ℝ × ℝ => p.1 + p.2) (A ×ˢ A)).card : ℝ))
      (((Finset.image (fun p : ℝ × ℝ => p.1 * p.2) (A ×ˢ A)).card : ℝ))
    ≥ c * (A.card : ℝ) ^ ((4 : ℝ) / 3 + (2 : ℝ) / 1167 - ε) := by
  classical
  obtain ⟨CP, hCP, hpop⟩ := popular
  obtain ⟨loss, C4, hC4, hrepr⟩ := representation
  apply bound_of_log_estimate ((615+2*loss : ℕ) : ℝ) (by positivity)
  let C : ℝ := (16:ℝ)^41*CP^41*(64:ℝ)^82*C4^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.log C, ?_⟩
  intro A hA hpos
  have hproduct_pos : ∀ p ∈ products A, 0 < p := by
    rintro p hp
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact mul_pos (hpos x hx) (hpos y hy)
  have hmain := product_of_popular_slopes_and_representation A hA hpos
    hCP hC4 (hpop A hA hpos) (fun B T hne hposB => hrepr B (products A) T hne hposB hproduct_pos)
  have hA' : 0 < A.card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hA'
  have hprod : (a,a) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha,ha⟩
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA'
  have hs : 0 < sumSize A := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨a+a, Finset.mem_image_of_mem _ hprod⟩
  have hp : 0 < productSize A := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨a*a, Finset.mem_image_of_mem _ hprod⟩
  have hL : 0 < max 1 (Real.log A.card) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  change (A.card : ℝ)^1558 ≤ C * sumSize A ^ 694 * productSize A ^ 473 *
    (max 1 (Real.log A.card))^(615+2*loss) at hmain
  have hlog := Real.log_le_log (pow_pos hn _) hmain
  simp [Real.log_mul, Real.log_pow, hs.ne', hp.ne', hL.ne', hC.ne'] at hlog
  push_cast
  linarith only [hlog]

end
end RudnevStevens
