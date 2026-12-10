import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.Regular
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetLem167MplusRegularTargets

open Filter
namespace GoldbachPowers113
theorem eventually_mplus {δ A₀ A₁ G₀ ζ : ℝ}
    (hδ : 0 < δ) (hhalf : δ ≤ 1/2) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hG : 0 < G₀) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ)
      let z := Real.exp (L^ζ)
      ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
        ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
          ∀ v σ : ℝ, |v| ≤ L ^ G₀ → 0 ≤ σ → σ ≤ 1 →
            ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
              ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
                ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
                  ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                      ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                    (((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ)) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                      (χ (m : ZMod (N * κ))) *
                      ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁)
:= by
  obtain ⟨X₀,hX⟩ := Conjectures.Goldbach.KcTargetLem167MplusRegularTargets δ A₀ A₁ 1 G₀ ζ
    hδ hhalf hA₀ hA₁ zero_lt_one hG hζ hζ1
  have hreg := GoldbachPowers113.eventually_regular δ A₀ A₁ 1 G₀ hδ hA₁.le zero_le_one
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually hreg, ht.eventually_ge_atTop X₀, ht.eventually_ge_atTop 3] with N hreg hN hN3
  exact hX N hN hN3 N le_rfl (by linarith only [hN3]) (hreg N)
end GoldbachPowers113
