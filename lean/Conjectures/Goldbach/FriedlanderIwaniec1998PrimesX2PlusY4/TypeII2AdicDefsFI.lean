import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIISmoothComparisonFI

/-!
# Shared 2-Adic Splitting Definitions for Type II Dispersion (FI 1998)

Defines the 2-adic valuation layers `IsFIPairK`, `fiOddInnerSumK`, `IsCompPairK`,
`fiSmoothInnerSumK`, and the polylogarithmic cutoff `twoAdicCutoffK`, along with basic
disjointness and inclusion lemmas. Shared by `TypeII2AdicSplitFI` and
`TypeIIDispersionPoissonFI`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- 2-adic layer `k` of `IsFIPair w z` above the angular cutoff `δ_ang`:
`(w * z).im = 4^k * b₀^2` with `Odd b₀` (equivalently `b = 2^k * b₀`, `v_2(b) = k`). -/
def IsFIPairK (k : ℕ) (δ_ang : ℝ) (w z : GaussianInt) : Prop :=
  IsFIPair w z ∧
  δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ) ∧
  ∃ b₀ : ℕ, Odd b₀ ∧ (w * z).im = (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2

/-- 2-adic layer `k` of `IsCompPair w z` above the angular cutoff `δ_ang`:
enforces the exact 2-adic Hensel congruence `(w * z).im ≡ 4^k (mod 8 * 4^k)`. -/
def IsCompPairK (k : ℕ) (δ_ang : ℝ) (w z : GaussianInt) : Prop :=
  IsCompPair w z ∧
  δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ) ∧
  (w * z).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ)

/-- Inner sum for `fiOddRep` restricted to 2-adic layer `k` and angle `≥ δ_ang`. -/
noncomputable def fiOddInnerSumK (k : ℕ) (δ_ang : ℝ) (D₀ D₁ : ℕ)
    (α : ℕ → ℝ) (w : GaussianInt) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsFIPairK k δ_ang w z), α z.norm.toNat

/-- Smooth local model for 2-adic layer `k`, weighted by conditional density
`(2 * 2^k) / √(Im(w * z))` on `(w * z).im ≡ 4^k (mod 8 * 4^k)`. -/
noncomputable def fiSmoothInnerSumK (k : ℕ) (δ_ang : ℝ) (D₀ D₁ : ℕ)
    (α : ℕ → ℝ) (w : GaussianInt) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPairK k δ_ang w z),
    α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)

/-- Polylogarithmic 2-adic truncation height `K_2 = ⌈24 * log₂(log x)⌉₊`. -/
noncomputable def twoAdicCutoffK (x : ℝ) : ℕ :=
  ⌈24 * Real.log (Real.log x) / Real.log 2⌉₊

lemma odd_sq_emod_eight {b₀ : ℕ} (hb : Odd b₀) : ((b₀ : ℤ) ^ 2) % 8 = 1 := by
  rcases hb with ⟨m, rfl⟩
  have h : (((2 * m + 1 : ℕ) : ℤ) ^ 2) = 8 * (((m * (m + 1) / 2 : ℕ) : ℤ)) + 1 := by
    have hev : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    rcases hev with ⟨t, ht⟩
    have hdiv : m * (m + 1) / 2 = t := by omega
    rw [hdiv]
    have htZ : (m : ℤ) * ((m : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
    push_cast
    nlinarith
  rw [h]; omega

lemma isCompPairK_of_isFIPairK {k : ℕ} {δ_ang : ℝ} {w z : GaussianInt}
    (h : IsFIPairK k δ_ang w z) : IsCompPairK k δ_ang w z := by
  rcases h with ⟨hfi, hang, b₀, hb₀, him⟩
  refine ⟨isCompPair_of_isFIPair hfi, hang, ?_⟩
  rw [him]
  have hmod8 : ((b₀ : ℤ) ^ 2) % 8 = 1 := odd_sq_emod_eight hb₀
  set q : ℤ := ((b₀ : ℤ) ^ 2) / 8
  have hdiv : (b₀ : ℤ) ^ 2 = 8 * q + 1 := by dsimp only [q]; omega
  have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
  have hrew : (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2 =
      (4 ^ k : ℤ) + (8 * (4 ^ k : ℤ)) * q := by
    rw [hdiv]; ring
  rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

lemma eq_of_four_pow_mul_odd_sq_eq {k₁ k₂ b₁ b₂ : ℕ} (hb₁ : Odd b₁) (hb₂ : Odd b₂)
    (heq : (4 ^ k₁ : ℤ) * (b₁ : ℤ) ^ 2 = (4 ^ k₂ : ℤ) * (b₂ : ℤ) ^ 2) : k₁ = k₂ := by
  have hnat : 4 ^ k₁ * b₁ ^ 2 = 4 ^ k₂ * b₂ ^ 2 := by exact_mod_cast heq
  have hodd1 : ¬ (2 ∣ b₁ ^ 2) := fun h => by
    have : Odd (b₁ ^ 2) := hb₁.pow
    rcases this with ⟨t, ht⟩; rcases h with ⟨s, hs⟩; omega
  have hodd2 : ¬ (2 ∣ b₂ ^ 2) := fun h => by
    have : Odd (b₂ ^ 2) := hb₂.pow
    rcases this with ⟨t, ht⟩; rcases h with ⟨s, hs⟩; omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 4 ^ k₂ = 4 ^ k₁ * 4 ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hpow, mul_assoc] at hnat
    have h4pos : 0 < 4 ^ k₁ := by positivity
    have hcancel : b₁ ^ 2 = 4 ^ (k₂ - k₁) * b₂ ^ 2 := Nat.eq_of_mul_eq_mul_left h4pos hnat
    have h2dvd : 2 ∣ 4 ^ (k₂ - k₁) := by
      have hge1 : 1 ≤ k₂ - k₁ := by omega
      have : 4 ^ (k₂ - k₁) = 4 * 4 ^ (k₂ - k₁ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hge1]
      rw [this]; exact ⟨2 * 4 ^ (k₂ - k₁ - 1), by ring⟩
    exact hodd1 (hcancel ▸ dvd_mul_of_dvd_left h2dvd _)
  · have hpow : 4 ^ k₁ = 4 ^ k₂ * 4 ^ (k₁ - k₂) := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le]
    rw [hpow, mul_assoc] at hnat
    have h4pos : 0 < 4 ^ k₂ := by positivity
    have hcancel : 4 ^ (k₁ - k₂) * b₁ ^ 2 = b₂ ^ 2 := Nat.eq_of_mul_eq_mul_left h4pos hnat
    have h2dvd : 2 ∣ 4 ^ (k₁ - k₂) := by
      have hge1 : 1 ≤ k₁ - k₂ := by omega
      have : 4 ^ (k₁ - k₂) = 4 * 4 ^ (k₁ - k₂ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hge1]
      rw [this]; exact ⟨2 * 4 ^ (k₁ - k₂ - 1), by ring⟩
    exact hodd2 (hcancel ▸ dvd_mul_of_dvd_left h2dvd _)

lemma isFIPairK_disjoint {k₁ k₂ : ℕ} {δ_ang : ℝ} {w z : GaussianInt}
    (hne : k₁ ≠ k₂) (h₁ : IsFIPairK k₁ δ_ang w z) : ¬ IsFIPairK k₂ δ_ang w z := by
  intro h₂
  rcases h₁ with ⟨_, _, b₁, hb₁, heq₁⟩
  rcases h₂ with ⟨_, _, b₂, hb₂, heq₂⟩
  exact hne (eq_of_four_pow_mul_odd_sq_eq hb₁ hb₂ (heq₁.symm.trans heq₂))

lemma isCompPairK_disjoint {k₁ k₂ : ℕ} {δ_ang : ℝ} {w z : GaussianInt}
    (hne : k₁ ≠ k₂) (h₁ : IsCompPairK k₁ δ_ang w z) : ¬ IsCompPairK k₂ δ_ang w z := by
  intro h₂
  rcases h₁ with ⟨_, _, hmod₁⟩
  rcases h₂ with ⟨_, _, hmod₂⟩
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hne.symm hmod₂ hmod₁ (by omega)
  have hdvd : (8 * (4 ^ k₁ : ℤ)) ∣ (8 * (4 ^ k₂ : ℤ)) := by
    have hpow : (4 ^ k₂ : ℤ) = (4 ^ k₁ : ℤ) * (4 ^ (k₂ - k₁) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hpow]; exact ⟨(4 ^ (k₂ - k₁) : ℤ), by ring⟩
  have h1 : (w * z).im % (8 * (4 ^ k₁ : ℤ)) = ((4 ^ k₂ : ℤ)) % (8 * (4 ^ k₁ : ℤ)) := by
    have hrem := Int.emod_emod_of_dvd (w * z).im hdvd
    rw [hmod₂] at hrem
    exact hrem.symm
  rw [hmod₁] at h1
  have h4pos : (0 : ℤ) < (4 ^ k₁ : ℤ) := by positivity
  have hpow : (4 ^ k₂ : ℤ) = (4 ^ k₁ : ℤ) * (4 ^ (k₂ - k₁) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [hpow] at h1
  rcases eq_or_lt_of_le (show 1 ≤ k₂ - k₁ by omega) with heq1 | hgt1
  · rw [← heq1] at h1
    have hrem4 : ((4 ^ k₁ : ℤ) * 4 ^ 1) % (8 * (4 ^ k₁ : ℤ)) = 4 * (4 ^ k₁ : ℤ) := by
      have : (4 ^ k₁ : ℤ) * 4 ^ 1 = 4 * (4 ^ k₁ : ℤ) := by ring
      rw [this, Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [hrem4] at h1; linarith
  · have h8dvd : (8 * (4 ^ k₁ : ℤ)) ∣ ((4 ^ k₁ : ℤ) * (4 ^ (k₂ - k₁) : ℤ)) := by
      have hge2 : 2 ≤ k₂ - k₁ := by omega
      have hsplit : (4 ^ (k₂ - k₁) : ℤ) = 16 * (4 ^ (k₂ - k₁ - 2) : ℤ) := by
        have hk : k₂ - k₁ = 2 + (k₂ - k₁ - 2) := by omega
        conv_lhs => rw [hk, pow_add]
        norm_num
      rw [hsplit]
      exact ⟨2 * (4 ^ (k₂ - k₁ - 2) : ℤ), by ring⟩
    rw [Int.emod_eq_zero_of_dvd h8dvd] at h1; linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
