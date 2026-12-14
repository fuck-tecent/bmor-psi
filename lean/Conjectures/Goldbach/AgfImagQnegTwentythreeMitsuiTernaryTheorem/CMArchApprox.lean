import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArchApproxCore
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMFejer

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

theorem exists_mode_approx (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d) (F : Arch K → ℂ)
    (B L : ℝ), 0 ≤ B → 0 ≤ L →
    (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x) →
    (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖F (archPoint s) - F (archPoint t)‖ ≤ L * ‖s - t‖) →
    ∀ M : ℕ, 1 ≤ M → ∃ c : (DIdx K → ℤ) → ℂ,
      (∀ m, ‖c m‖ ≤ B) ∧ (∀ m, ¬ModeCompat χ m → c m = 0) ∧
      ∀ x : Arch K, (∀ v, x v ≠ 0) →
        ‖F x - ∑ m ∈ freqBox (DIdx K) M, c m * mode χ m x‖ ≤ C * (L + B) / Real.sqrt M := by
  let H : ℝ := 2 * Real.pi * (NumberField.Units.rank K : ℝ)
  let N : ℝ := Fintype.card (DIdx K)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(H + 1) * (N + 1), one_le_mul_of_one_le_of_one_le
    (by linarith only [hH]) (by linarith only [hN]), ?_⟩
  intro d hd χ F B L hB hL hb hs hu hl M hM
  have hbound : ∀ s, ‖s‖ ≤ 2 → ‖archLift χ F s‖ ≤ B := by
    intro s h
    rw [archLift_norm]
    exact hb s h
  obtain ⟨c, hc, ha⟩ := fejer_approx (archLift χ F) hB
    (by positivity : 0 ≤ L + H * B) hbound (archLift_lipschitz χ F hb hl)
    (archLift_periodic hd χ F hu) M hM
  let S := freqBox (DIdx K) M
  let g : (DIdx K → ℤ) → ℂ := fun m => if m ∈ S then
    (if ModeCompat χ m then c m else 0) else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro m
    dsimp only [g]
    split_ifs with hm hgood
    · exact hc m hm
    · simpa using hB
    · simpa using hB
  · intro m hm
    simp [g, hm]
  intro x hx
  have he : ∑ m ∈ S, g m * mode χ m x =
      ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x := by
    exact Finset.sum_congr rfl fun m hm => by rw [show g m = _ from ite_eq_left hm]
  change ‖F x - ∑ m ∈ S, g m * mode χ m x‖ ≤ _
  rw [he]
  refine (arch_project_approx hd χ F hu S c (archLift_approx χ F hs S c ha) x hx).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    (L + H * B) * N ≤ ((H + 1) * (L + B)) * (N + 1) := by
      exact mul_le_mul (by nlinarith only [hB, mul_nonneg hH hL]) (by linarith only)
        hN (by positivity)
    _ = _ := by ring

end CMGold
end
