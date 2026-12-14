import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part038
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part039

/- MRTAllLarge.  -/
section
namespace MrtTt2018

theorem cutSmall3_all_large_w_uniform :
    ∀ η : ℝ, 0 < η →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ M : ℕ, 5 ≤ M →
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧
          ∀ H : ℕ, H₀ ≤ H →
            ∀ (P : ℕ) [NeZero P], P.Prime → M * H < P → P ≤ 2 * M * H →
              ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
                CutSmall3 P (wTrickedDiffOnZMod w b H P) η :=
  cutSmall3_all_large_w_of_inputs gtNuLinearForms4_proved
    (u3InverseBohrProp_of_sharp u3InverseBohrSharp_proved)
    lambdaQU3Small_proved lambda_sub_lambdaQ_orthog_locQuad

theorem cutSmall3_all_large_w :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, 5 ≤ M →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀,
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧
          ∀ H : ℕ, H₀ ≤ H →
            ∀ (P : ℕ) [NeZero P], P.Prime → M * H < P → P ≤ 2 * M * H →
              ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
                CutSmall3 P (wTrickedDiffOnZMod w b H P) η := by
  intro η hη M hM
  obtain ⟨w₀, hw₀, h⟩ := cutSmall3_all_large_w_uniform η hη
  exact ⟨w₀, hw₀, fun w hw => h w hw M hM⟩

end MrtTt2018
end
