import Mathlib
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2

/-! Block (b), L1013: standalone premise-free fork of `KcTargetLem23CharacterSumsV2`
(copied from `Sec10/Bilinear/Forks.lean` without importing `KcTargetLem25SmallCharacters`,
so that it can be imported alongside `Sec10/Bilinear/Lem109.lean` without a `q11` clash). -/

namespace KcSec10.Bil.L23

open Filter Complex ArithmeticFunction
open scoped Topology BigOperators

theorem cpow_It_exp (p : ℕ) (hp : 0 < p) (t : ℝ) :
    (p : ℂ) ^ (Complex.I * (t : ℂ)) =
      Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Complex.cpow_def_of_ne_zero hpc]
  congr 1
  have ep : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  rw [ep, ← Complex.ofReal_log hpr.le]
  ring

theorem lem23NoZF :
∀ β₀ : ℝ, β₀ < 1 →
∀ (A₀ A₁ θ₂ : ℝ), 0 < A₀ → 0 < A₁ → 0 < θ₂ → θ₂ < 1 / 2 →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    let L := Real.log (N : ℝ);
    ∀ lam : ℝ, (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) * Real.log L ≤ lam → lam ≤ L ^ θ₂ →
      ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
        ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
          ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P : ℝ, Real.exp lam / 2 ≤ P → P ≤ Real.exp (2 * lam) →
            ∀ u v : ℕ, u ≤ v → P ≤ (u : ℝ) → (v : ℝ) < 2 * P →
              ‖∑ p ∈ (Finset.Icc u v).filter (fun p : ℕ => Nat.Prime p),
                (χ (p : ZMod (N * κ))) *
                  Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤
                P * L ^ (-A₁) := by
  classical
  intro β hβ A₀ A₁ θ hA₀ hA₁ hθ0 hθ
  have hGRH : Goldbach.GRH := by
    intro q hq χ s hs0 hs1 hz
    exact LFunction_eq_zero_re q χ s hs0 hs1 hz
  obtain ⟨C, hC, hb⟩ := KcCharacterSums.prime_interval_twist hGRH
  let K := A₀ + 4
  let D := 4 * C * K ^ 2
  have hK : 0 < K := by dsimp [K]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : ∀ᶠ N : ℕ in atTop, max 5 (Real.sqrt D) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  refine ⟨N₀, ?_⟩
  intro N hN hN3
  dsimp only
  intro lam hlamlo hlamhi κ hκ hκhi hq χ hχ t ht P hPlo hPhi u v huv hPu hvP
  have hL5 : 5 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans (hN₀ N hN)
  have hsD : Real.sqrt D ≤ Real.log (N : ℝ) := (le_max_right _ _).trans (hN₀ N hN)
  have hconst : 4 * C * K ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    have hh := Real.sq_sqrt hD
    dsimp [D] at hsD hh
    nlinarith [Real.sqrt_nonneg (4 * C * K ^ 2)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkreal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hp := KcCharacterFinal.parameter_bounds hβ hA₀ hA₁ hθ hL5 hNpos rfl
    hlamlo hlamhi hPlo hPhi hkreal hκhi
  have hell0 : 0 ≤ Real.log (6 * ((N * κ : ℕ) : ℝ) * P) := by
    simpa only [Nat.cast_mul] using hp.2.2.2.1
  have hell : Real.log (6 * ((N * κ : ℕ) : ℝ) * P) ≤ K * Real.log (N : ℝ) := by
    simpa only [Nat.cast_mul, K] using hp.2.2.2.2
  exact (hb (N * κ) χ hχ P hp.2.1 u v huv hPu hvP.le t).trans
    (KcCharacterFinal.scalar_bound hC hK hL5 hA₁ hconst hp.1 hell0 hell (abs_nonneg t) ht)

end KcSec10.Bil.L23
