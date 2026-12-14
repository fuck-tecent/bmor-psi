import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.ScoreOfMul
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.PolyMul
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Shifts

/-! Choose the smaller slot system first. The same coefficient bound then
works for the larger family and for every embedding of the smaller one. -/
namespace FixedCluster
open Filter

theorem score_eventually (L : ℝ) : ∀ᶠ K : ℕ in atTop, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ X : ℕ in atTop,
      let D := ⌊Real.log X / 100000⌋₊
      let R := ⌊(X:ℝ)^(1/1000:ℝ)⌋₊
      ∀ Y, primorial D ≤ Y → ∀ h : Fin K → ℤ,
        (∀ p : ℕ, p.Prime → D < p → ∀ i j : Fin K, i ≠ j → ¬ (p:ℤ) ∣ h i - h j) →
        Nonempty (Score X D R Y h C ε L) :=
  score_of_mul Poly.mul_model L

theorem score_pair (m : ℕ) : ∃ k K : ℕ, m ≤ k ∧ 2 ≤ k ∧ k ≤ K ∧
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, 0 < U → U*K ≤ cut X → ∀ Y : ℕ, wh X ≤ Y →
        Nonempty (Score X (cut X) (lev X) Y (leftRoots K U) C ε (100*k)) ∧
        ∀ ι : Fin k ↪ Fin K,
          Nonempty (Score X (cut X) (lev X) Y (rightRoots U ι) C ε (100*m)) := by
  obtain ⟨k,⟨C₁,hC₁,hk⟩,hm,h2⟩ := ((score_eventually (100*m)).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop 2))).exists
  obtain ⟨K,⟨C₂,_,hK⟩,hkk⟩ := ((score_eventually (100*k)).and (eventually_ge_atTop k)).exists
  refine ⟨k,K,hm,h2,hkk,max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  intro C hC ε he he'
  filter_upwards [hk C ((le_max_left _ _).trans hC) ε he he',
    hK C ((le_max_right _ _).trans hC) ε he he'] with X hr hl
  intro U hU hD Y hY
  exact ⟨hl Y hY _ (leftRoots_sep hU hD), fun ι => hr Y hY _ (rightRoots_sep ι hU hD)⟩

end FixedCluster
