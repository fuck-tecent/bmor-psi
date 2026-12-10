import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserDesign
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FullDensity

namespace Dyadic2k.RI
noncomputable section

open Filter Finset

def AuxiliarySieveSpec (z U : ℕ) (e : ℝ) (sL sU : ArithmeticFunction ℝ) : Prop :=
  (∀ n, ¬ (Odd n ∧ n ≤ U) → sL n = 0 ∧ sU n = 0) ∧
  (∀ n, |sL n| ≤ 1 ∧ |sU n| ≤ 1) ∧
  HasPrimeSupport (oddPrimesUpTo z) sL ∧ HasPrimeSupport (oddPrimesUpTo z) sU ∧
  (∀ m, m ≠ 0 → divisorSum sL m ≤ sieveSetIndicator (oddPrimesUpTo z) m ∧
    sieveSetIndicator (oddPrimesUpTo z) m ≤ divisorSum sU m) ∧
  let V := goldbachEulerProduct z
  V * (1 - e * Real.exp e) ≤ oddTotientMass U sL ∧
    oddTotientMass U sU ≤ V * Real.exp e ∧ V ≤ oddTotientMass U sU ∧
    oddTotientMass U sL ≤ oddTotientMass U sU

/-- Use a small-prime cutoff with positive exponent and a separately fixed
    bound on the support of its sieve coefficients. -/
theorem exists_dyadic_auxiliary_weights {σ e : ℝ} (hσ : 0 < σ) (haσ : σ < a) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η < a ∧ ∃ sL sU : ℕ → ArithmeticFunction ℝ,
      ∀ᶠ k in atTop, 2 ≤ dyadicFloorPower η k ∧ dyadicFloorPower η k < cutoffLo k ∧
        AuxiliarySieveSpec (dyadicFloorPower η k) (dyadicFloorPower σ k) e (sL k) (sU k) := by
  classical
  obtain ⟨M, hM, hSmall⟩ := exists_smallPrime_sieve_weights e he
  let η := σ / (M : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < η := div_pos hσ hM0
  have heta : η < a := (div_le_self hσ.le hM1).trans_lt haσ
  refine ⟨η, hη, heta, ?_⟩
  have hready : ∀ᶠ k : ℕ in atTop,
      2 ≤ dyadicFloorPower η k ∧ dyadicFloorPower η k < cutoffLo k := by
    filter_upwards [(dyadicFloorPower_tendsto hη).eventually_ge_atTop (2 : ℕ),
      dyadicCast_tendsto_atTop.eventually_gt_atTop (1 : ℝ)] with k hk hH
    refine ⟨hk, Nat.lt_ceil.mpr ?_⟩
    change (⌊((2 ^ k : ℕ) : ℝ) ^ η⌋₊ : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ a
    exact (Nat.floor_le (by positivity)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hH heta)
  have hex : ∀ᶠ k : ℕ in atTop, ∃ f : ArithmeticFunction ℝ × ArithmeticFunction ℝ,
      AuxiliarySieveSpec (dyadicFloorPower η k) (dyadicFloorPower σ k) e f.1 f.2 := by
    filter_upwards [hready] with k hk
    let H : ℝ := (2 ^ k : ℕ)
    have hpow : dyadicFloorPower η k ^ M ≤ dyadicFloorPower σ k := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      change (↑(⌊H ^ η⌋₊ ^ M) : ℝ) ≤ H ^ σ
      rw [Nat.cast_pow]
      calc
        _ ≤ (H ^ η) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
        _ = _ := by
          rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ H)]
          dsimp [η]
          rw [div_mul_cancel₀ _ hM0.ne']
    obtain ⟨f, g, hs, hb, hpr, hp, hm⟩ := hSmall _ _ hk.1 hpow
    have hf : HasPrimeSupport (oddPrimesUpTo (dyadicFloorPower η k)) f := by
      intro n hn p hpn
      by_contra hnot
      exact hn (hpr n p hpn hnot).1
    have hg : HasPrimeSupport (oddPrimesUpTo (dyadicFloorPower η k)) g := by
      intro n hn p hpn
      by_contra hnot
      exact hn (hpr n p hpn hnot).2
    exact ⟨(f, g), hs, hb, hf, hg, hp, hm⟩
  let spec k := fun f : ArithmeticFunction ℝ × ArithmeticFunction ℝ =>
    AuxiliarySieveSpec (dyadicFloorPower η k) (dyadicFloorPower σ k) e f.1 f.2
  let f (k : ℕ) : ArithmeticFunction ℝ × ArithmeticFunction ℝ :=
    if h : ∃ f, spec k f then Classical.choose h else (0, 0)
  refine ⟨fun k => (f k).1, fun k => (f k).2, ?_⟩
  filter_upwards [hready, hex] with k hk hs
  refine ⟨hk.1, hk.2, ?_⟩
  change spec k (f k)
  dsimp only [f]
  rw [dite_eq_left (show ∃ f, spec k f from hs)]
  exact Classical.choose_spec hs

end
end Dyadic2k.RI
