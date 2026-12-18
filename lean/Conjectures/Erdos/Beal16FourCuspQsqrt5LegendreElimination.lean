import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

private lemma legendre_identity (L M : ℚ) (hl : L ≠ 0) (hm : M ≠ 0) (hne : L ≠ M) :
    let lam := L / M
    (16 * (L ^ 2 - L * M + M ^ 2)) ^ 3 / (16 * L ^ 2 * M ^ 2 * (L - M) ^ 2) =
      256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) := by
  dsimp only
  have hd : L - M ≠ 0 := sub_ne_zero.mpr hne
  have hd' : 1 - L/M ≠ 0 := sub_ne_zero.mpr (fun h => hne (by
    have := (div_eq_iff hm).mp h.symm
    simpa using this))
  apply (div_eq_div_iff (by exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by decide) (pow_ne_zero _ hl)) (pow_ne_zero _ hm)) (pow_ne_zero _ hd))
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero hl hm)) (pow_ne_zero _ hd'))).mpr
  field_simp
  ring

theorem Conjectures.Erdos.Beal16FourCuspQsqrt5LegendreElimination : (
let IsPrimitiveBealSolution : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → Prop :=
  fun r q p x y z => x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Int.gcd x y = 1 ∧ Int.gcd x z = 1 ∧ Int.gcd y z = 1 ∧ x ^ r + y ^ q = z ^ p
let bealRatio : ℕ → ℕ → ℤ → ℤ → ℚ := fun r q x y => -((y ^ q : ℤ) : ℚ) / ((x ^ r : ℤ) : ℚ)
∀ (isMod5ReducibleBranch : ℕ → ℤ → ℤ → ℤ → Prop),
  let FourCuspElim : Prop :=
    (∀ u : ℚ, u ≠ 0 → u ≠ -1 → u ^ 2 + 3 * u + 1 ≠ 0 →
      let w : ℚ := -u ^ 2
      let d : ℚ := -u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2
      let A' : ℚ := 3 * w + (1 - 6 * d + d ^ 2) / 4
      let B' : ℚ := 3 * w ^ 2 + (1 - 6 * d + d ^ 2) * w / 2 + (d ^ 2 - d) / 2
      let num : ℚ := 1 + 4 * u - 20 * u ^ 3 - 40 * u ^ 4 - 32 * u ^ 5 - 8 * u ^ 6
      let den : ℚ := 64 * u ^ 5 * (1 + u) ^ 5 * (u ^ 2 + 3 * u + 1)
      B' ≠ 0 ∧ A' ^ 2 / (4 * B') = num ^ 2 / den) →
    (∀ u : ZMod 5,
      (u ≠ 1 → (u - 1) * (0 - 1) ≠ (0 : ZMod 5) ∧ (u - 1) * (0 - 1) = (1 : ZMod 5) * ((u - 1) * (0 - 1))) ∧
      (u = 1 → (u - 0) * (-1 - 1) ≠ (0 : ZMod 5) ∧ (u - 1) * (-1 - 0) = (0 : ZMod 5))) →
    ∃ P : ℕ, ∃ E_red : Finset ℚ,
      ∀ p : ℕ, Nat.Prime p → P < p →
        ∀ x y z : ℤ, IsPrimitiveBealSolution 2 5 p x y z →
          isMod5ReducibleBranch p x y z → bealRatio 2 5 x y ∈ E_red
  ((∀ (L M : ℚ), L ≠ 0 → M ≠ 0 → L ≠ M →
      let lam := L / M
      (16 * (L ^ 2 - L * M + M ^ 2)) ^ 3 / (16 * L ^ 2 * M ^ 2 * (L - M) ^ 2) =
        256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)) → FourCuspElim) →
  (∀ (R : Type) [CommRing R] (α β : R),
    α + β = -3 → α * β = 1 →
    (α - β) ^ 2 = 5 ∧ (α - 1) ^ 2 + 5 * (α - 1) + 5 = 0 ∧ (β - 1) ^ 2 + 5 * (β - 1) + 5 = 0) ∧
  (∀ (L M : ℚ), L ≠ 0 → M ≠ 0 → L ≠ M →
    let lam := L / M
    (16 * (L ^ 2 - L * M + M ^ 2)) ^ 3 / (16 * L ^ 2 * M ^ 2 * (L - M) ^ 2) =
      256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)) ∧
  FourCuspElim) := by
  dsimp only
  intro isMod5ReducibleBranch bridge
  refine ⟨?_, legendre_identity, bridge legendre_identity⟩
  intro R _ a b hs hp
  refine ⟨?_,?_,?_⟩
  · linear_combination (a + b - 3) * hs - 4 * hp
  · linear_combination a * hs - hp
  · linear_combination b * hs - hp
