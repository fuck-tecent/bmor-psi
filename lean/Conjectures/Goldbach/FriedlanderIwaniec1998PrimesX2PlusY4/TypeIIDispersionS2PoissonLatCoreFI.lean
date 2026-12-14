import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonCoreFI

/-!
# Type II Dispersion S2 Poisson: Bijection, Signed Sheared Lattices, CRT, and 2-Adic Decomposition

Provides the arithmetic-to-lattice foundation for `TypeIIDispersionS2PoissonLatFI`:
1. Exact bijection between `subPairS2` and `validBS2` integer pairs `(b₁, b₂)`, sandwiched by
   `s2PhiLo` and `s2PhiHi` (`subPairS2_sandwich_tsum`).
2. Canonical `SignedShearedLat` representation (`a₁₁ ∣ a₂₂`, `a₂₁ = a₁₁ * μ`), periodic density
   identity `sum_signedLat_density_eq_card_div_sq`, and coprime CRT composition (`crt`, `crtList`).
3. Exact 2-adic sheared sublattice decomposition (`latList2`) matching `(validWMod2 k 3).card / (4 * 2^v₂)`
   with at most `1024 * 16^k` sublattices and the exact dual congruence modulo `2^v₂`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Exact Bijection `subPairS2` to `validBS2` and Smooth Sandwich -/

/-- Exact integer preimage `w` of `(b₁, b₂)` under `wMap k z₁ z₂`. -/
def wMapInt (k : ℕ) (z₁ z₂ : GaussianInt) (b₁ b₂ : ℤ) : GaussianInt :=
  ⟨((4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re)) / gCross z₁ z₂,
   ((4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)) / gCross z₁ z₂⟩

/-- Arithmetic validity predicate on `(b₁, b₂) ∈ ℤ × ℤ` corresponding to `subPairS2 P₀ k δ_ang M₀ M₁ S z₁ z₂`. -/
def validBS2 (P₀ k : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (b₁ b₂ : ℤ) : Prop :=
  Odd b₁.natAbs ∧ Odd b₂.natAbs ∧
  gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) ∧
  gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) ∧
  IsPrimary (wMapInt k z₁ z₂ b₁ b₂) ∧
  bonfDvd S (wMapInt k z₁ z₂ b₁ b₂) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ P₀ → (p : ℤ) ∣ z₁.norm → ¬ ((p : ℤ) ∣ b₁)) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ P₀ → (p : ℤ) ∣ z₂.norm → ¬ ((p : ℤ) ∣ b₂))

lemma wMapInt_of_im_eq {k : ℕ} {z₁ z₂ w : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) {b₁ b₂ : ℤ}
    (h1 : (w * z₁).im = (4 ^ k : ℤ) * b₁ ^ 2)
    (h2 : (w * z₂).im = (4 ^ k : ℤ) * b₂ ^ 2) :
    gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) ∧
    gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) ∧
    wMapInt k z₁ z₂ b₁ b₂ = w := by
  have him1 : w.re * z₁.im + w.im * z₁.re = (4 ^ k : ℤ) * b₁ ^ 2 := by
    rw [← h1, gmul_im]
  have him2 : w.re * z₂.im + w.im * z₂.re = (4 ^ k : ℤ) * b₂ ^ 2 := by
    rw [← h2, gmul_im]
  have hre_mul : (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) = gCross z₁ z₂ * w.re := by
    unfold gCross
    linear_combination z₁.re * him2.symm - z₂.re * him1.symm
  have him_mul : (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) = gCross z₁ z₂ * w.im := by
    unfold gCross
    linear_combination z₂.im * him1.symm - z₁.im * him2.symm
  refine ⟨⟨w.re, hre_mul⟩, ⟨w.im, him_mul⟩, ?_⟩
  ext
  · unfold wMapInt; dsimp only; rw [hre_mul, Int.mul_ediv_cancel_left _ hΔ]
  · unfold wMapInt; dsimp only; rw [him_mul, Int.mul_ediv_cancel_left _ hΔ]

lemma wMapInt_cast_eq_wMap {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) {b₁ b₂ : ℤ}
    (hd1 : gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re))
    (hd2 : gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)) :
    ((wMapInt k z₁ z₂ b₁ b₂).re : ℝ) = (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).1 ∧
    ((wMapInt k z₁ z₂ b₁ b₂).im : ℝ) = (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).2 := by
  have hΔR : (gCross z₁ z₂ : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have h1Z : gCross z₁ z₂ * (wMapInt k z₁ z₂ b₁ b₂).re = (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) :=
    Int.mul_ediv_cancel' hd1
  have h2Z : gCross z₁ z₂ * (wMapInt k z₁ z₂ b₁ b₂).im = (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) :=
    Int.mul_ediv_cancel' hd2
  have h1R : (gCross z₁ z₂ : ℝ) * ((wMapInt k z₁ z₂ b₁ b₂).re : ℝ) =
      (4 ^ k : ℝ) * ((b₂ : ℝ) ^ 2 * (z₁.re : ℝ) - (b₁ : ℝ) ^ 2 * (z₂.re : ℝ)) := by exact_mod_cast h1Z
  have h2R : (gCross z₁ z₂ : ℝ) * ((wMapInt k z₁ z₂ b₁ b₂).im : ℝ) =
      (4 ^ k : ℝ) * ((b₁ : ℝ) ^ 2 * (z₂.im : ℝ) - (b₂ : ℝ) ^ 2 * (z₁.im : ℝ)) := by exact_mod_cast h2Z
  unfold wMap; dsimp only
  constructor
  · field_simp [hΔR]; linarith
  · field_simp [hΔR]; linarith

lemma wMapInt_im_mul {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) {b₁ b₂ : ℤ}
    (hd1 : gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re))
    (hd2 : gCross z₁ z₂ ∣ (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im)) :
    (wMapInt k z₁ z₂ b₁ b₂ * z₁).im = (4 ^ k : ℤ) * b₁ ^ 2 ∧
    (wMapInt k z₁ z₂ b₁ b₂ * z₂).im = (4 ^ k : ℤ) * b₂ ^ 2 := by
  have h1Z : gCross z₁ z₂ * (wMapInt k z₁ z₂ b₁ b₂).re = (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) :=
    Int.mul_ediv_cancel' hd1
  have h2Z : gCross z₁ z₂ * (wMapInt k z₁ z₂ b₁ b₂).im = (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) :=
    Int.mul_ediv_cancel' hd2
  constructor
  · apply Int.eq_of_mul_eq_mul_left hΔ
    rw [gmul_im]; unfold gCross at h1Z h2Z ⊢
    linear_combination z₁.im * h1Z + z₁.re * h2Z
  · apply Int.eq_of_mul_eq_mul_left hΔ
    rw [gmul_im]; unfold gCross at h1Z h2Z ⊢
    linear_combination z₂.im * h1Z + z₂.re * h2Z

private lemma odd_prime_dvd_four_pow_sq_iff {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b : ℤ) :
    (p : ℤ) ∣ (4 ^ k : ℤ) * b ^ 2 ↔ (p : ℤ) ∣ b := by
  have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro h
    rcases hprimeZ.dvd_or_dvd h with h4 | hb2
    · have h4N : p ∣ 4 ^ k := Int.natCast_dvd_natCast.mp h4
      have h2N : p ∣ 4 := hp.dvd_of_dvd_pow h4N
      have h2' : p ∣ 2 * 2 := h2N
      have h2 : p ∣ 2 := (hp.dvd_mul.mp h2').elim id id
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      exact absurd this hp2
    · exact hprimeZ.dvd_of_dvd_pow hb2
  · intro hb; exact dvd_mul_of_dvd_right (dvd_pow hb (by norm_num)) _

/-- Exact `s2PhiLo / s2PhiHi` sandwich of `subPairS2` as a `tsum` over `ℤ × ℤ` weighted by `validBS2`. -/
theorem subPairS2_sandwich_tsum {P₀ k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    (S : Finset ℕ) {z₁ z₂ : GaussianInt}
    (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁)
    (hΔ : gCross z₁ z₂ ≠ 0) (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im) :
    (∑' p : ℤ × ℤ, if validBS2 P₀ k S z₁ z₂ p.1 p.2 then
        s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) else 0) ≤
      subPairS2 P₀ k δ_ang M₀ M₁ S z₁ z₂ ∧
    subPairS2 P₀ k δ_ang M₀ M₁ S z₁ z₂ ≤
      (∑' p : ℤ × ℤ, if validBS2 P₀ k S z₁ z₂ p.1 p.2 then
        s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) else 0) := by
  have hz₁_lo : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
  have hz₁_hi : z₁.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₁).2.2.2
  have hz₂_lo : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
  have hz₂_hi : z₂.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₂).2.2.2
  have hz₁_pos : 0 < z₁.norm := by omega
  have hz₂_pos : 0 < z₂.norm := by omega
  have hη8 : η ≤ 1 / 8 := by linarith
  -- Finite bounding box `Box = [1, N] × [1, N]` covering support of `s2PhiHi` and `subPairS2`
  set α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  set W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
  set N : ℕ := Nat.ceil (3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ))) + 2
  set Box : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) (N : ℤ) ×ˢ Finset.Icc (1 : ℤ) (N : ℤ)
  have hα_le2 : α_r ≤ 2 := by
    have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
    have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
    have h1 : (z₂.norm : ℝ) ≤ 2 * (z₁.norm : ℝ) := by
      have h1' : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁_lo
      have h2' : (z₂.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₂_hi
      linarith
    have h2 : Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hz₁_pos))]
      calc Real.sqrt (z₂.norm : ℝ) ≤ Real.sqrt (2 * (z₁.norm : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 2 * Real.sqrt (z₁.norm : ℝ) := Real.sqrt_mul (by norm_num) _
        _ ≤ 4 * Real.sqrt (z₁.norm : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    calc α_r = Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ)) := rfl
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h2
      _ = 2 := by norm_num
  have hsupp_Hi_Box : ∀ p : ℤ × ℤ, p ∉ Box →
      s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) = 0 := by
    intro p hp
    have hBm1 : 0 < Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ) := by
      have : (0 : ℝ) < (M₀ : ℝ) * (z₁.norm : ℝ) := mul_pos (by exact_mod_cast (by omega : 0 < M₀)) (by exact_mod_cast hz₁_pos)
      positivity
    have hBm2 : 0 < Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ) := by
      have : (0 : ℝ) < (M₀ : ℝ) * (z₂.norm : ℝ) := mul_pos (by exact_mod_cast (by omega : 0 < M₀)) (by exact_mod_cast hz₂_pos)
      positivity
    by_cases hp1 : p.1 ≤ 0
    · unfold s2PhiHi; dsimp only
      have hdiv : (p.1 : ℝ) / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hp1) hBm1.le
      rw [stepInf_eq_zero_of_le hdiv]; ring
    · by_cases hp2 : p.2 ≤ 0
      · unfold s2PhiHi; dsimp only
        have hdiv : (p.2 : ℝ) / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hp2) hBm2.le
        rw [stepInf_eq_zero_of_le hdiv]; ring
      · push Not at hp1 hp2
        have hgt : (N : ℤ) < p.1 ∨ (N : ℤ) < p.2 := by
          by_contra hnot; push Not at hnot
          exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnot.1⟩, Finset.mem_Icc.mpr ⟨by omega, hnot.2⟩⟩)
        have hsh := s2PhiHi_sheared_support (k := k) hD₀ hD₀₁ hD₁2 (by omega) hM₀₁ hM₁2 hδ hδ4 hη hη4
          hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot (p.1 : ℝ) ((p.2 : ℝ) - α_r * (p.1 : ℝ))
        have hrew : ((p.1 : ℝ), α_r * (p.1 : ℝ) + ((p.2 : ℝ) - α_r * (p.1 : ℝ))) = ((p.1 : ℝ), (p.2 : ℝ)) := by
          ext <;> ring
        rw [hrew] at hsh
        apply hsh
        have hN_ge : 3 * B + W ≤ (N : ℝ) := by
          have h1 : 3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ)) ≤
              (Nat.ceil (3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ))) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ))) : ℝ) ≤ (N : ℝ) := by
            dsimp only [N]; push_cast; linarith
          linarith [Real.sqrt_nonneg ((2 * M₁ : ℝ) * (D₁ : ℝ))]
        have hB_nn : 0 ≤ B := by positivity
        have hW_nn : 0 ≤ W := by positivity
        rcases hgt with hgt1 | hgt2
        · left; intro hmem
          have : (N : ℝ) < (p.1 : ℝ) := by exact_mod_cast hgt1
          linarith [hmem.2]
        · by_cases hp1B : B < (p.1 : ℝ)
          · left; intro hmem; linarith [hmem.2]
          · right; intro hmem
            have hp1_le : (p.1 : ℝ) ≤ B := le_of_not_gt hp1B
            have hp1_nn : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ p.1)
            have hαp : α_r * (p.1 : ℝ) ≤ 2 * B := mul_le_mul hα_le2 hp1_le hp1_nn (by norm_num)
            have : (N : ℝ) < (p.2 : ℝ) := by exact_mod_cast hgt2
            linarith [hmem.2]
  have hsupp_Lo_Box : ∀ p : ℤ × ℤ, p ∉ Box →
      s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) = 0 := fun p hp => by
    have h0 := hsupp_Hi_Box p hp
    have hle := s2PhiLo_le_s2PhiHi (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hη hη8 z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ))
    have hnn := s2PhiLo_nonneg (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hη hη8 z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ))
    linarith
  have htsum_Lo : (∑' p : ℤ × ℤ, if validBS2 P₀ k S z₁ z₂ p.1 p.2 then
        s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
      ∑ p ∈ Box.filter (fun p => validBS2 P₀ k S z₁ z₂ p.1 p.2),
        s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) := by
    rw [tsum_eq_sum (s := Box) (fun p hp => by rw [hsupp_Lo_Box p hp]; simp), Finset.sum_filter]
  have htsum_Hi : (∑' p : ℤ × ℤ, if validBS2 P₀ k S z₁ z₂ p.1 p.2 then
        s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
      ∑ p ∈ Box.filter (fun p => validBS2 P₀ k S z₁ z₂ p.1 p.2),
        s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) := by
    rw [tsum_eq_sum (s := Box) (fun p hp => by rw [hsupp_Hi_Box p hp]; simp), Finset.sum_filter]
  rw [htsum_Lo, htsum_Hi]
  -- Define exact middle sum over `Box.filter validBS2` and prove equality with `subPairS2`!
  let midTerm : ℤ × ℤ → ℝ := fun p =>
    let w := wMapInt k z₁ z₂ p.1 p.2
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      if (1 ≤ (w * z₁).re ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
         (1 ≤ (w * z₂).re ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))
      then (1 : ℝ) else 0
  have hmid_eq : subPairS2 P₀ k δ_ang M₀ M₁ S z₁ z₂ =
      ∑ p ∈ Box.filter (fun p => validBS2 P₀ k S z₁ z₂ p.1 p.2), midTerm p := by
    unfold subPairS2
    -- Shrink both finsets to their nonzero terms, then match by bijection `p ↦ wMapInt k z₁ z₂ p.1 p.2`!
    set A := ((gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w)).filter
      (fun w => radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) ≠ 0 ∧
        IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂)
    set Bset := (Box.filter (fun p => validBS2 P₀ k S z₁ z₂ p.1 p.2)).filter
      (fun p => midTerm p ≠ 0)
    have hLHS : (∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w),
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
          if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂ then (1 : ℝ) else 0) =
        ∑ w ∈ A, radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) := by
      have hsubA : A ⊆ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w) :=
        Finset.filter_subset _ _
      rw [← Finset.sum_subset hsubA]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hc := (Finset.mem_filter.mp hw).2.2
        rw [ite_eq_left_iff.mpr (fun hn => (hn hc).elim), mul_one]
      · intro w hw hnot
        by_cases hc : IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂
        · have hrb : radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hw, hne, hc⟩)
          rw [hrb, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim), mul_zero]
    have hRHS : (∑ p ∈ Box.filter (fun p => validBS2 P₀ k S z₁ z₂ p.1 p.2), midTerm p) =
        ∑ p ∈ Bset, radBump (M₀ : ℝ) (M₁ : ℝ) ((wMapInt k z₁ z₂ p.1 p.2).norm : ℝ) := by
      have hsubB : Bset ⊆ Box.filter (fun p => validBS2 P₀ k S z₁ z₂ p.1 p.2) :=
        Finset.filter_subset _ _
      rw [← Finset.sum_subset hsubB]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hne : midTerm p ≠ 0 := (Finset.mem_filter.mp hp).2
        dsimp only [midTerm] at hne ⊢
        split_ifs at hne ⊢ with hcond
        · ring
        · exfalso; exact hne (mul_zero _)
      · intro p hp hnot
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
    rw [hLHS, hRHS]
    symm
    refine Finset.sum_bij (fun p _ => wMapInt k z₁ z₂ p.1 p.2) ?_ ?_ ?_ ?_
    · -- maps `Bset` into `A`
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpBoxV, hmid_ne⟩
      rcases Finset.mem_filter.mp hpBoxV with ⟨hpBox, hval⟩
      rcases hval with ⟨hodd1, hodd2, hd1, hd2, hprim, hbonf, hcop1, hcop2⟩
      have hp1_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).1).1
      have hp2_pos : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).2).1
      set w := wMapInt k z₁ z₂ p.1 p.2
      dsimp only [midTerm] at hmid_ne
      have hrb_ne : radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) ≠ 0 := by
        intro h0; exact hmid_ne (by rw [h0, zero_mul])
      have hang : (1 ≤ (w * z₁).re ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
          (1 ≤ (w * z₂).re ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) := by
        by_contra hnot; exact hmid_ne (by rw [if_neg hnot, mul_zero])
      have hwn_gt : (M₀ : ℝ) / 2 < (w.norm : ℝ) := by
        by_contra hle; push Not at hle; exact hrb_ne (radBump_eq_zero_of_le hle)
      have hwn_lt : (w.norm : ℝ) < 2 * (M₁ : ℝ) := by
        by_contra hge; push Not at hge
        exact hrb_ne (radBump_eq_zero_of_ge (by exact_mod_cast (by omega : 0 < M₀))
          (by exact_mod_cast hM₀₁) hge)
      have hw_disk : w ∈ gDiskPrimary (M₀ / 2) (2 * M₁) := by
        rw [mem_gDiskPrimary_iff]
        refine ⟨hprim, ?_, ?_⟩
        · have hdiv : ((M₀ / 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) / 2 := by
            have : 2 * (M₀ / 2) ≤ M₀ := Nat.mul_div_le M₀ 2
            have hR : (2 : ℝ) * ((M₀ / 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast this
            linarith
          have hltR : ((M₀ / 2 : ℕ) : ℝ) < (w.norm : ℝ) := lt_of_le_of_lt hdiv hwn_gt
          have hZ : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := by push_cast; exact hltR.le
          exact_mod_cast hZ
        · have : (w.norm : ℝ) ≤ ((2 * M₁ : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      obtain ⟨him1, him2⟩ := wMapInt_im_mul (k := k) hΔ hd1 hd2
      have hfi1 : IsFIPairKClean P₀ k δ_ang w z₁ := by
        refine ⟨hang.1.1, hang.1.2, ⟨p.1.natAbs, hodd1, ?_⟩, fun q hq hq2 hqP ⟨hdz, hdim⟩ => ?_⟩
        · rw [him1]; congr 1; exact (Int.natAbs_sq p.1).symm
        · rw [him1] at hdim
          exact hcop1 q hq hq2 hqP hdz ((odd_prime_dvd_four_pow_sq_iff hq hq2 p.1).mp hdim)
      have hfi2 : IsFIPairKClean P₀ k δ_ang w z₂ := by
        refine ⟨hang.2.1, hang.2.2, ⟨p.2.natAbs, hodd2, ?_⟩, fun q hq hq2 hqP ⟨hdz, hdim⟩ => ?_⟩
        · rw [him2]; congr 1; exact (Int.natAbs_sq p.2).symm
        · rw [him2] at hdim
          exact hcop2 q hq hq2 hqP hdz ((odd_prime_dvd_four_pow_sq_iff hq hq2 p.2).mp hdim)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw_disk, hbonf⟩, hrb_ne, hfi1, hfi2⟩
    · -- injective on `Bset`
      intro p₁ hp₁ p₂ hp₂ heq
      have hp1Box := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
      have hp2Box := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
      have hval1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have hval2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      obtain ⟨h1a, h1b⟩ := wMapInt_im_mul (k := k) hΔ hval1.2.2.1 hval1.2.2.2.1
      obtain ⟨h2a, h2b⟩ := wMapInt_im_mul (k := k) hΔ hval2.2.2.1 hval2.2.2.2.1
      rw [heq] at h1a h1b
      have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
      have hsq1 : p₁.1 ^ 2 = p₂.1 ^ 2 := mul_left_cancel₀ h4pos.ne' (h1a.symm.trans h2a)
      have hsq2 : p₁.2 ^ 2 = p₂.2 ^ 2 := mul_left_cancel₀ h4pos.ne' (h1b.symm.trans h2b)
      have hp11 : 1 ≤ p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp1Box).1).1
      have hp12 : 1 ≤ p₁.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp1Box).2).1
      have hp21 : 1 ≤ p₂.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp2Box).1).1
      have hp22 : 1 ≤ p₂.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp2Box).2).1
      ext <;> nlinarith
    · -- surjective onto `A`
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwD, hrb_ne, hfi1, hfi2⟩
      rcases Finset.mem_filter.mp hwD with ⟨hwDisk, hbonf⟩
      rcases mem_gDiskPrimary_iff.mp hwDisk with ⟨hprim, _, hw_hi⟩
      rcases hfi1.2.2.1 with ⟨b₁, hb₁_odd, him1⟩
      rcases hfi2.2.2.1 with ⟨b₂, hb₂_odd, him2⟩
      obtain ⟨hd1, hd2, hw_eq⟩ := wMapInt_of_im_eq (k := k) hΔ him1 him2
      have hb1_pos : 1 ≤ b₁ := hb₁_odd.pos
      have hb2_pos : 1 ≤ b₂ := hb₂_odd.pos
      have hb_le_N : ∀ (b : ℕ) (z : GaussianInt), z.norm ≤ (D₁ : ℤ) →
          (w * z).im = (4 ^ k : ℤ) * (b : ℤ) ^ 2 → (b : ℤ) ≤ (N : ℤ) := by
        intro b z hz_hi him
        have h4ge1 : (1 : ℝ) ≤ (4 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
        have hnorm : ((w * z).norm : ℝ) ≤ (2 * M₁ : ℝ) * (D₁ : ℝ) := by
          rw [Zsqrtd.norm_mul]; push_cast
          exact mul_le_mul (by exact_mod_cast hw_hi) (by exact_mod_cast hz_hi)
            (by exact_mod_cast gnorm_nonneg z) (by positivity)
        have him_sq : (((w * z).im : ℝ)) ^ 2 ≤ ((w * z).norm : ℝ) := by
          have : (w * z).im ^ 2 ≤ (w * z).norm := by rw [gnorm_eq]; exact le_add_of_nonneg_left (sq_nonneg _)
          exact_mod_cast this
        have him_le : ((w * z).im : ℝ) ≤ Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ)) :=
          Real.le_sqrt_of_sq_le (him_sq.trans hnorm)
        have hb_le : (b : ℝ) ≤ Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ)) + 1 := by
          have himR : ((w * z).im : ℝ) = (4 ^ k : ℝ) * (b : ℝ) ^ 2 := by exact_mod_cast him
          have hb2_le : (b : ℝ) ^ 2 ≤ Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ)) :=
            (le_mul_of_one_le_left (sq_nonneg _) h4ge1).trans (himR ▸ him_le)
          have hsq1 : (b : ℝ) ≤ (b : ℝ) ^ 2 + 1 := by
            have := sq_nonneg ((b : ℝ) - 1); linarith
          linarith
        have hN_ge : Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ)) + 1 ≤ (N : ℝ) := by
          have h1 : 3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ)) ≤
              (Nat.ceil (3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ))) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (3 * B + W + 2 * Real.sqrt ((2 * M₁ : ℝ) * (D₁ : ℝ))) : ℝ) + 2 = (N : ℝ) := by
            dsimp only [N]; push_cast; ring
          have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) (pow_nonneg (by norm_num) k)
          have hW_nn : 0 ≤ W := mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))) hB_nn
          linarith [Real.sqrt_nonneg ((2 * M₁ : ℝ) * (D₁ : ℝ))]
        have : ((b : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hpBox : ((b₁ : ℤ), (b₂ : ℤ)) ∈ Box :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_le_N b₁ z₁ hz₁_hi him1⟩,
          Finset.mem_Icc.mpr ⟨by omega, hb_le_N b₂ z₂ hz₂_hi him2⟩⟩
      have hval : validBS2 P₀ k S z₁ z₂ (b₁ : ℤ) (b₂ : ℤ) := by
        refine ⟨by simpa using hb₁_odd, by simpa using hb₂_odd, hd1, hd2,
          hw_eq.symm ▸ hprim, hw_eq.symm ▸ hbonf, ?_, ?_⟩
        · intro q hq hq2 hqP hdz hqb
          exact hfi1.2.2.2 q hq hq2 hqP ⟨hdz, him1 ▸ (odd_prime_dvd_four_pow_sq_iff hq hq2 (b₁ : ℤ)).mpr hqb⟩
        · intro q hq hq2 hqP hdz hqb
          exact hfi2.2.2.2 q hq hq2 hqP ⟨hdz, him2 ▸ (odd_prime_dvd_four_pow_sq_iff hq hq2 (b₂ : ℤ)).mpr hqb⟩
      have hmid_ne : midTerm ((b₁ : ℤ), (b₂ : ℤ)) ≠ 0 := by
        dsimp only [midTerm]; rw [hw_eq, if_pos ⟨⟨hfi1.1, hfi1.2.1⟩, ⟨hfi2.1, hfi2.2.1⟩⟩, mul_one]
        exact hrb_ne
      exact ⟨((b₁ : ℤ), (b₂ : ℤ)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpBox, hval⟩, hmid_ne⟩, hw_eq⟩
    · intro p _; rfl
  rw [hmid_eq]
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpBox, hval⟩
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).1).1
    have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).2).1
    obtain ⟨hre, him⟩ := wMapInt_cast_eq_wMap (k := k) hΔ hval.2.2.1 hval.2.2.2.1
    have hnat1 : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
    have hnat2 : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg (by omega)
    have hR1 : (p.1.toNat : ℝ) = (p.1 : ℝ) := by exact_mod_cast hnat1
    have hR2 : (p.2.toNat : ℝ) = (p.2 : ℝ) := by exact_mod_cast hnat2
    have hsw := s2Phi_sandwich_of_gint (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) (η := η)
      (by omega) hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_pos hz₂_pos hΔ (b₁ := p.1.toNat) (b₂ := p.2.toNat)
      (by omega) (by omega) (hR1.symm ▸ hR2.symm ▸ hre) (hR1.symm ▸ hR2.symm ▸ him)
    rw [hR1, hR2] at hsw
    exact hsw.1
  · refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpBox, hval⟩
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).1).1
    have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).2).1
    obtain ⟨hre, him⟩ := wMapInt_cast_eq_wMap (k := k) hΔ hval.2.2.1 hval.2.2.2.1
    have hnat1 : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
    have hnat2 : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg (by omega)
    have hR1 : (p.1.toNat : ℝ) = (p.1 : ℝ) := by exact_mod_cast hnat1
    have hR2 : (p.2.toNat : ℝ) = (p.2 : ℝ) := by exact_mod_cast hnat2
    have hsw := s2Phi_sandwich_of_gint (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) (η := η)
      (by omega) hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_pos hz₂_pos hΔ (b₁ := p.1.toNat) (b₂ := p.2.toNat)
      (by omega) (by omega) (hR1.symm ▸ hR2.symm ▸ hre) (hR1.symm ▸ hR2.symm ▸ him)
    rw [hR1, hR2] at hsw
    exact hsw.2

/-! ### Section 2: Canonical `SignedShearedLat`, Periodic Density, and CRT Composition -/

/-- Canonical signed sheared 2D integer sublattice
`{(u₀ + a₁₁ n₁, v₀ + (a₁₁ μ) n₁ + (a₁₁ q) n₂) : (n₁, n₂) ∈ ℤ²}`. -/
structure SignedShearedLat where
  sgn : ℤ
  u₀ : ℤ
  v₀ : ℤ
  a₁₁ : ℕ
  μ : ℤ
  q : ℕ
  E : ℕ
  g : ℕ
  ha₁₁ : 1 ≤ a₁₁
  hq : 1 ≤ q
  hE : 1 ≤ E
  hg : 1 ≤ g

namespace SignedShearedLat

def a₂₂ (Λ : SignedShearedLat) : ℕ := Λ.a₁₁ * Λ.q
def a₂₁ (Λ : SignedShearedLat) : ℤ := (Λ.a₁₁ : ℤ) * Λ.μ
def det (Λ : SignedShearedLat) : ℕ := Λ.a₁₁ * Λ.a₂₂

lemma a₂₂_pos (Λ : SignedShearedLat) : 1 ≤ Λ.a₂₂ := Nat.mul_pos Λ.ha₁₁ Λ.hq
lemma det_pos (Λ : SignedShearedLat) : 1 ≤ Λ.det := Nat.mul_pos Λ.ha₁₁ Λ.a₂₂_pos
lemma a₁₁_dvd_a₂₂ (Λ : SignedShearedLat) : Λ.a₁₁ ∣ Λ.a₂₂ := ⟨Λ.q, rfl⟩

/-- Affine map `(n₁, n₂) ↦ (u₀ + a₁₁ n₁, v₀ + a₂₁ n₁ + a₂₂ n₂)`. -/
def pt (Λ : SignedShearedLat) (n : ℤ × ℤ) : ℤ × ℤ :=
  (Λ.u₀ + (Λ.a₁₁ : ℤ) * n.1, Λ.v₀ + Λ.a₂₁ * n.1 + (Λ.a₂₂ : ℤ) * n.2)

/-- Membership predicate `(b₁, b₂) ∈ Λ`. -/
def mem (Λ : SignedShearedLat) (b₁ b₂ : ℤ) : Prop :=
  (Λ.a₁₁ : ℤ) ∣ (b₁ - Λ.u₀) ∧
  (Λ.a₂₂ : ℤ) ∣ (b₂ - Λ.v₀ - Λ.μ * (b₁ - Λ.u₀))

lemma mem_iff_exists_pt (Λ : SignedShearedLat) (b₁ b₂ : ℤ) :
    Λ.mem b₁ b₂ ↔ ∃ n : ℤ × ℤ, Λ.pt n = (b₁, b₂) := by
  constructor
  · rintro ⟨⟨n₁, hn1⟩, ⟨n₂, hn2⟩⟩
    refine ⟨(n₁, n₂), Prod.ext ?_ ?_⟩
    · dsimp only [pt]; linarith
    · dsimp only [pt, a₂₁]; rw [hn1] at hn2; linarith
  · rintro ⟨⟨n₁, n₂⟩, hpt⟩
    have h1 : Λ.u₀ + (Λ.a₁₁ : ℤ) * n₁ = b₁ := congrArg Prod.fst hpt
    have h2 : Λ.v₀ + Λ.a₂₁ * n₁ + (Λ.a₂₂ : ℤ) * n₂ = b₂ := congrArg Prod.snd hpt
    refine ⟨⟨n₁, by linarith⟩, ⟨n₂, ?_⟩⟩
    dsimp only [a₂₁] at h2
    have hsub : b₁ - Λ.u₀ = (Λ.a₁₁ : ℤ) * n₁ := by linarith
    rw [hsub]; linarith

lemma pt_injective (Λ : SignedShearedLat) : Function.Injective Λ.pt := by
  intro n m h
  have h1 : Λ.u₀ + (Λ.a₁₁ : ℤ) * n.1 = Λ.u₀ + (Λ.a₁₁ : ℤ) * m.1 := congrArg Prod.fst h
  have h2 : Λ.v₀ + Λ.a₂₁ * n.1 + (Λ.a₂₂ : ℤ) * n.2 = Λ.v₀ + Λ.a₂₁ * m.1 + (Λ.a₂₂ : ℤ) * m.2 :=
    congrArg Prod.snd h
  have ha1 : (Λ.a₁₁ : ℤ) ≠ 0 := by have := Λ.ha₁₁; omega
  have ha2 : (Λ.a₂₂ : ℤ) ≠ 0 := by have := Λ.a₂₂_pos; omega
  have hn1 : n.1 = m.1 := mul_left_cancel₀ ha1 (by linarith)
  rw [hn1] at h2
  have hn2 : n.2 = m.2 := mul_left_cancel₀ ha2 (by linarith)
  exact Prod.ext hn1 hn2

/-- Exact `tsum` reindexing along `Λ.pt` for any compactly supported `Φ : ℝ × ℝ → ℝ`. -/
lemma tsum_indicator_eq (Λ : SignedShearedLat) (Φ : ℝ × ℝ → ℝ)
    (hsupp : ∃ R : ℝ, 0 < R ∧ ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → Φ p = 0) :
    (∑' p : ℤ × ℤ, if Λ.mem p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
      ∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
                        (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) := by
  rcases hsupp with ⟨R, hR, hΦ0⟩
  let N : ℕ := Nat.ceil R + 1
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hzero_out : ∀ p : ℤ × ℤ, p ∉ S → Φ ((p.1 : ℝ), (p.2 : ℝ)) = 0 := by
    intro p hp
    apply hΦ0
    by_contra hnot; push Not at hnot
    have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by dsimp only [N]; push_cast; linarith)
    have h1 : -(N : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (N : ℝ) := abs_le.mp (hnot.1.trans hRN)
    have h2 : -(N : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (N : ℝ) := abs_le.mp (hnot.2.trans hRN)
    have h1Z : -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have h2Z : -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ) := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1Z, Finset.mem_Icc.mpr h2Z⟩)
  let Nn : ℕ := Nat.ceil (R + |(Λ.u₀ : ℝ)| + |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * (R + |(Λ.u₀ : ℝ)| + 1) + 2) + 1
  let Sn : Finset (ℤ × ℤ) := Finset.Icc (-(Nn : ℤ)) (Nn : ℤ) ×ˢ Finset.Icc (-(Nn : ℤ)) (Nn : ℤ)
  have hzero_out_n : ∀ n : ℤ × ℤ, n ∉ Sn →
      Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
         (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) = 0 := by
    intro n hn
    by_contra hne
    have hnot : ¬ (R < |(Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ)| ∨
                   R < |(Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)|) :=
      fun h => hne (hΦ0 _ h)
    push Not at hnot
    have ha1_ge : (1 : ℝ) ≤ (Λ.a₁₁ : ℝ) := by exact_mod_cast Λ.ha₁₁
    have ha2_ge : (1 : ℝ) ≤ (Λ.a₂₂ : ℝ) := by exact_mod_cast Λ.a₂₂_pos
    have hn1_bd : |(n.1 : ℝ)| ≤ R + |(Λ.u₀ : ℝ)| := by
      have h1 : (Λ.a₁₁ : ℝ) * |(n.1 : ℝ)| = |((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ)) - (Λ.u₀ : ℝ)| := by
        rw [show ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ)) - (Λ.u₀ : ℝ) = (Λ.a₁₁ : ℝ) * (n.1 : ℝ) by ring,
            abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (Λ.a₁₁ : ℝ))]
      have h2 := (abs_sub _ _).trans (by linarith [hnot.1] : |((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ))| + |(Λ.u₀ : ℝ)| ≤ R + |(Λ.u₀ : ℝ)|)
      nlinarith [abs_nonneg (n.1 : ℝ)]
    have hn2_bd : |(n.2 : ℝ)| ≤ R + |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * (R + |(Λ.u₀ : ℝ)| + 1) := by
      have h1 : (Λ.a₂₂ : ℝ) * |(n.2 : ℝ)| =
          |((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) - ((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ))| := by
        rw [show ((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) - ((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ)) =
            (Λ.a₂₂ : ℝ) * (n.2 : ℝ) by ring, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (Λ.a₂₂ : ℝ))]
      have h2 : |((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) - ((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ))| ≤
          R + |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * |(n.1 : ℝ)| := by
        calc _ ≤ |((Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))| + |(Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ)| := abs_sub _ _
          _ ≤ R + (|(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ) * (n.1 : ℝ)|) := by linarith [hnot.2, abs_add_le (Λ.v₀ : ℝ) ((Λ.a₂₁ : ℝ) * (n.1 : ℝ))]
          _ = R + |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * |(n.1 : ℝ)| := by rw [abs_mul]; ring
      have h3 : |(Λ.a₂₁ : ℝ)| * |(n.1 : ℝ)| ≤ |(Λ.a₂₁ : ℝ)| * (R + |(Λ.u₀ : ℝ)| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      nlinarith [abs_nonneg (n.2 : ℝ)]
    have hNn_ge : R + |(Λ.u₀ : ℝ)| + |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * (R + |(Λ.u₀ : ℝ)| + 1) + 2 ≤ (Nn : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [Nn]; push_cast; linarith)
    have h1 := abs_le.mp (hn1_bd.trans (by
      have hnn : 0 ≤ |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * (R + |(Λ.u₀ : ℝ)| + 1) := by positivity
      linarith : R + |(Λ.u₀ : ℝ)| ≤ (Nn : ℝ)))
    have h2 := abs_le.mp (hn2_bd.trans (by linarith [abs_nonneg (Λ.u₀ : ℝ)] : R + |(Λ.v₀ : ℝ)| + |(Λ.a₂₁ : ℝ)| * (R + |(Λ.u₀ : ℝ)| + 1) ≤ (Nn : ℝ)))
    exact hn (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩)
  rw [tsum_eq_sum (s := S) (fun p hp => by rw [hzero_out p hp]; simp),
      tsum_eq_sum (s := Sn) (fun n hn => hzero_out_n n hn), ← Finset.sum_filter]
  -- Match nonzero terms via `Λ.pt`!
  rw [← Finset.sum_filter_ne_zero (s := S.filter (fun p => Λ.mem p.1 p.2)),
      ← Finset.sum_filter_ne_zero (s := Sn)]
  symm
  refine Finset.sum_bij (fun n _ => Λ.pt n) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hne⟩
    have hcast : Φ ((Λ.pt n).1, (Λ.pt n).2) =
        Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
           (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) := by
      dsimp only [pt]; push_cast; rfl
    have hmemS : Λ.pt n ∈ S := by
      by_contra hnot; exact hne (hcast ▸ hzero_out (Λ.pt n) hnot)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemS, (Λ.mem_iff_exists_pt _ _).mpr ⟨n, rfl⟩⟩, hcast.symm ▸ hne⟩
  · intro n₁ _ n₂ _ heq; exact Λ.pt_injective heq
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpSm, hne⟩
    rcases Finset.mem_filter.mp hpSm with ⟨_, hmem⟩
    obtain ⟨n, hpt⟩ := (Λ.mem_iff_exists_pt p.1 p.2).mp hmem
    have hcast : Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
           (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) =
        Φ ((p.1 : ℝ), (p.2 : ℝ)) := by
      have h1 : (Λ.pt n).1 = p.1 := congrArg Prod.fst hpt
      have h2 : (Λ.pt n).2 = p.2 := congrArg Prod.snd hpt
      dsimp only [pt] at h1 h2
      rw [← h1, ← h2]; push_cast; rfl
    have hnSn : n ∈ Sn := by
      by_contra hnot; exact hne (hcast ▸ hzero_out_n n hnot)
    exact ⟨n, Finset.mem_filter.mpr ⟨hnSn, hcast.symm ▸ hne⟩, hpt⟩
  · intro n _; dsimp only [pt]; push_cast; rfl

/-- Cardinality of a single residue class modulo `d` in `Finset.range M` when `d ∣ M`. -/
lemma card_range_congr_eq_div {M d : ℕ} (hd : 1 ≤ d) (hdM : d ∣ M) (c : ℤ) :
    ((Finset.range M).filter (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) - c))).card = M / d := by
  have hd_pos : 0 < d := by omega
  rcases hdM with ⟨k, rfl⟩
  rw [Nat.mul_div_cancel_left k hd_pos]
  let r : ℕ := (c % (d : ℤ)).toNat
  have hr_lt : r < d := by
    have hnn : 0 ≤ c % (d : ℤ) := Int.emod_nonneg c (by omega)
    have hlt : c % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos c (by omega)
    have hcast : (r : ℤ) = c % (d : ℤ) := Int.toNat_of_nonneg hnn
    omega
  have hr_mod : (d : ℤ) ∣ ((r : ℤ) - c) := by
    have hnn : 0 ≤ c % (d : ℤ) := Int.emod_nonneg c (by omega)
    have hcast : (r : ℤ) = c % (d : ℤ) := Int.toNat_of_nonneg hnn
    refine ⟨-(c / (d : ℤ)), ?_⟩
    have hdiv := Int.emod_add_mul_ediv c (d : ℤ)
    linarith
  have hbij : ((Finset.range (d * k)).filter (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) - c))).card =
      (Finset.range k).card := by
    symm
    refine Finset.card_bij (fun t _ => r + d * t) ?_ ?_ ?_
    · intro t ht
      have ht_lt : t < k := Finset.mem_range.mp ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩
      rcases hr_mod with ⟨q, hq⟩
      refine ⟨q + (t : ℤ), ?_⟩
      push_cast; linarith
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxR, hdvd⟩
      have hx_lt : x < d * k := Finset.mem_range.mp hxR
      have hxr_dvd : (d : ℤ) ∣ ((x : ℤ) - (r : ℤ)) := by
        have := dvd_sub hdvd hr_mod
        rwa [show ((x : ℤ) - c) - ((r : ℤ) - c) = (x : ℤ) - (r : ℤ) by ring] at this
      rcases hxr_dvd with ⟨tZ, htZ⟩
      have ht_nn : 0 ≤ tZ := by nlinarith
      have ht_lt : tZ.toNat < k := by
        have hcast : (tZ.toNat : ℤ) = tZ := Int.toNat_of_nonneg ht_nn
        nlinarith
      refine ⟨tZ.toNat, Finset.mem_range.mpr ht_lt, ?_⟩
      have hcast : (tZ.toNat : ℤ) = tZ := Int.toNat_of_nonneg ht_nn
      have hZ : ((r + d * tZ.toNat : ℕ) : ℤ) = (x : ℤ) := by push_cast; rw [hcast]; linarith
      exact_mod_cast hZ
  rw [hbij, Finset.card_range]

/-- Exact lattice point count of `Λ` in `[0, M)^2` when `Λ.a₂₂ ∣ M`: equals `(M / a₁₁) * (M / a₂₂)`. -/
lemma card_range_sq_mem_eq (Λ : SignedShearedLat) {M : ℕ} (hM : Λ.a₂₂ ∣ M) :
    (((Finset.range M ×ˢ Finset.range M).filter (fun bb : ℕ × ℕ => Λ.mem (bb.1 : ℤ) (bb.2 : ℤ))).card : ℝ) =
      ((M : ℝ) ^ 2) / (Λ.det : ℝ) := by
  have ha1M : Λ.a₁₁ ∣ M := dvd_trans Λ.a₁₁_dvd_a₂₂ hM
  have hsum : ((Finset.range M ×ˢ Finset.range M).filter (fun bb : ℕ × ℕ => Λ.mem (bb.1 : ℤ) (bb.2 : ℤ))).card =
      ∑ b₁ ∈ (Finset.range M).filter (fun x : ℕ => (Λ.a₁₁ : ℤ) ∣ ((x : ℤ) - Λ.u₀)),
        ((Finset.range M).filter (fun y : ℕ => (Λ.a₂₂ : ℤ) ∣ ((y : ℤ) - (Λ.v₀ + Λ.μ * ((b₁ : ℤ) - Λ.u₀))))).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    by_cases h1 : (Λ.a₁₁ : ℤ) ∣ ((b₁ : ℤ) - Λ.u₀)
    · rw [if_pos h1, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      unfold mem
      have hiff : ((Λ.a₁₁ : ℤ) ∣ ((b₁ : ℤ) - Λ.u₀) ∧ (Λ.a₂₂ : ℤ) ∣ ((b₂ : ℤ) - Λ.v₀ - Λ.μ * ((b₁ : ℤ) - Λ.u₀))) ↔
          (Λ.a₂₂ : ℤ) ∣ ((b₂ : ℤ) - (Λ.v₀ + Λ.μ * ((b₁ : ℤ) - Λ.u₀))) := by
        simp only [h1, true_and, sub_add_eq_sub_sub]
      simp only [hiff]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      unfold mem; rw [if_neg (fun h => h1 h.1)]
  have hcard : ((Finset.range M ×ˢ Finset.range M).filter (fun bb : ℕ × ℕ => Λ.mem (bb.1 : ℤ) (bb.2 : ℤ))).card =
      (M / Λ.a₁₁) * (M / Λ.a₂₂) := by
    rw [hsum]
    have hinner : ∀ b₁ ∈ (Finset.range M).filter (fun x : ℕ => (Λ.a₁₁ : ℤ) ∣ ((x : ℤ) - Λ.u₀)),
        ((Finset.range M).filter (fun y : ℕ => (Λ.a₂₂ : ℤ) ∣ ((y : ℤ) - (Λ.v₀ + Λ.μ * ((b₁ : ℤ) - Λ.u₀))))).card =
          M / Λ.a₂₂ := fun b₁ _ => card_range_congr_eq_div Λ.a₂₂_pos hM _
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
        card_range_congr_eq_div Λ.ha₁₁ ha1M Λ.u₀]
  rw [hcard]
  have h1 : (M / Λ.a₁₁ : ℕ) * Λ.a₁₁ = M := Nat.div_mul_cancel ha1M
  have h2 : (M / Λ.a₂₂ : ℕ) * Λ.a₂₂ = M := Nat.div_mul_cancel hM
  have hdet_pos : (0 : ℝ) < (Λ.det : ℝ) := by exact_mod_cast Λ.det_pos
  rw [eq_div_iff hdet_pos.ne']
  have hN : (M / Λ.a₁₁) * (M / Λ.a₂₂) * Λ.det = M * M := by
    unfold det
    calc (M / Λ.a₁₁) * (M / Λ.a₂₂) * (Λ.a₁₁ * Λ.a₂₂)
        = ((M / Λ.a₁₁) * Λ.a₁₁) * ((M / Λ.a₂₂) * Λ.a₂₂) := by ring
      _ = M * M := by rw [h1, h2]
  have hR : (((M / Λ.a₁₁) * (M / Λ.a₂₂) * Λ.det : ℕ) : ℝ) = ((M * M : ℕ) : ℝ) := by exact_mod_cast hN
  push_cast at hR ⊢; linarith

/-- Master automatic density identity: if a list `L` of `SignedShearedLat` with `∀ Λ ∈ L, Λ.a₂₂ ∣ M`
represents the indicator of `P` on `ℤ × ℤ`, then `∑ Λ ∈ L, Λ.sgn / Λ.det = #P([0, M)²) / M²`! -/
theorem sum_density_eq_card_div_sq {M : ℕ} (hM_pos : 1 ≤ M) (P : ℤ → ℤ → Prop)
    (L : List SignedShearedLat)
    (hdiv : ∀ Λ ∈ L, Λ.a₂₂ ∣ M)
    (hind : ∀ b₁ b₂ : ℤ, (if P b₁ b₂ then (1 : ℝ) else 0) =
      (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum) :
    (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
      (((Finset.range M ×ˢ Finset.range M).filter (fun bb : ℕ × ℕ => P (bb.1 : ℤ) (bb.2 : ℤ))).card : ℝ) /
        ((M : ℝ) ^ 2) := by
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    positivity
  rw [eq_div_iff hM2_pos.ne']
  have hsum_card : (((Finset.range M ×ˢ Finset.range M).filter (fun bb : ℕ × ℕ => P (bb.1 : ℤ) (bb.2 : ℤ))).card : ℝ) =
      ∑ bb ∈ Finset.range M ×ˢ Finset.range M, if P (bb.1 : ℤ) (bb.2 : ℤ) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_card]
  have hrew : (∑ bb ∈ Finset.range M ×ˢ Finset.range M, if P (bb.1 : ℤ) (bb.2 : ℤ) then (1 : ℝ) else 0) =
      ∑ bb ∈ Finset.range M ×ˢ Finset.range M,
        (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem (bb.1 : ℤ) (bb.2 : ℤ) then (1 : ℝ) else 0)).sum :=
    Finset.sum_congr rfl fun bb _ => hind bb.1 bb.2
  rw [hrew]
  -- Swap `Finset.sum` and `List.sum` by induction on `L`
  have hswap : ∀ (Ls : List SignedShearedLat), (∀ Λ ∈ Ls, Λ.a₂₂ ∣ M) →
      (Ls.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum * (M : ℝ) ^ 2 =
        ∑ bb ∈ Finset.range M ×ˢ Finset.range M,
          (Ls.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem (bb.1 : ℤ) (bb.2 : ℤ) then (1 : ℝ) else 0)).sum := by
    intro Ls
    induction Ls with
    | nil => intro _; simp
    | cons Λ rest ih =>
      intro hdivL
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      congr 1
      · have hcard := card_range_sq_mem_eq Λ (hdivL Λ (List.mem_cons_self ..))
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        ring
      · exact ih (fun Λ' h' => hdivL Λ' (List.mem_cons_of_mem _ h'))
  exact hswap L hdiv

/-- Coprime integer CRT helper: given `Nat.Coprime m₁ m₂` (`m₁, m₂ ≥ 1`), returns `x : ℤ` with
`m₁ ∣ x - a₁` and `m₂ ∣ x - a₂`. -/
def crtInt (m₁ m₂ : ℕ) (a₁ a₂ : ℤ) : ℤ :=
  a₁ + (m₁ : ℤ) * ((Nat.gcdA m₁ m₂) * (a₂ - a₁))

lemma crtInt_spec {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) (a₁ a₂ : ℤ) :
    (m₁ : ℤ) ∣ (crtInt m₁ m₂ a₁ a₂ - a₁) ∧ (m₂ : ℤ) ∣ (crtInt m₁ m₂ a₁ a₂ - a₂) := by
  have hbez : (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  constructor
  · exact ⟨Nat.gcdA m₁ m₂ * (a₂ - a₁), by unfold crtInt; ring⟩
  · refine ⟨-(Nat.gcdB m₁ m₂ * (a₂ - a₁)), ?_⟩
    unfold crtInt
    linear_combination (a₂ - a₁) * hbez

/-- Combine two coprime `SignedShearedLat`s (`Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂`) into one via CRT. -/
def crt (Λ₁ Λ₂ : SignedShearedLat) : SignedShearedLat :=
  let u₀ := crtInt Λ₁.a₁₁ Λ₂.a₁₁ Λ₁.u₀ Λ₂.u₀
  let v₀ := crtInt Λ₁.a₂₂ Λ₂.a₂₂ (Λ₁.v₀ + Λ₁.μ * (u₀ - Λ₁.u₀)) (Λ₂.v₀ + Λ₂.μ * (u₀ - Λ₂.u₀))
  let μ := crtInt Λ₁.q Λ₂.q Λ₁.μ Λ₂.μ
  { sgn := Λ₁.sgn * Λ₂.sgn
    u₀ := u₀
    v₀ := v₀
    a₁₁ := Λ₁.a₁₁ * Λ₂.a₁₁
    μ := μ
    q := Λ₁.q * Λ₂.q
    E := Λ₁.E * Λ₂.E
    g := Λ₁.g * Λ₂.g
    ha₁₁ := Nat.mul_pos Λ₁.ha₁₁ Λ₂.ha₁₁
    hq := Nat.mul_pos Λ₁.hq Λ₂.hq
    hE := Nat.mul_pos Λ₁.hE Λ₂.hE
    hg := Nat.mul_pos Λ₁.hg Λ₂.hg }

lemma crt_a₂₂ (Λ₁ Λ₂ : SignedShearedLat) : (crt Λ₁ Λ₂).a₂₂ = Λ₁.a₂₂ * Λ₂.a₂₂ := by
  unfold crt a₂₂; dsimp only; ring

lemma crt_det (Λ₁ Λ₂ : SignedShearedLat) : (crt Λ₁ Λ₂).det = Λ₁.det * Λ₂.det := by
  unfold crt det a₂₂; dsimp only; ring

lemma crt_μ_spec {Λ₁ Λ₂ : SignedShearedLat} (hcop : Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂) :
    (Λ₁.q : ℤ) ∣ ((crt Λ₁ Λ₂).μ - Λ₁.μ) ∧ (Λ₂.q : ℤ) ∣ ((crt Λ₁ Λ₂).μ - Λ₂.μ) := by
  have hcop_q : Nat.Coprime Λ₁.q Λ₂.q :=
    hcop.coprime_dvd_left ⟨Λ₁.a₁₁, by unfold a₂₂; ring⟩ |>.coprime_dvd_right ⟨Λ₂.a₁₁, by unfold a₂₂; ring⟩
  exact crtInt_spec hcop_q Λ₁.μ Λ₂.μ

lemma crt_mem_iff {Λ₁ Λ₂ : SignedShearedLat} (hcop : Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂) (b₁ b₂ : ℤ) :
    (crt Λ₁ Λ₂).mem b₁ b₂ ↔ Λ₁.mem b₁ b₂ ∧ Λ₂.mem b₁ b₂ := by
  have hcop_a1 : Nat.Coprime Λ₁.a₁₁ Λ₂.a₁₁ :=
    hcop.coprime_dvd_left Λ₁.a₁₁_dvd_a₂₂ |>.coprime_dvd_right Λ₂.a₁₁_dvd_a₂₂
  have hcop_q : Nat.Coprime Λ₁.q Λ₂.q :=
    hcop.coprime_dvd_left ⟨Λ₁.a₁₁, by unfold a₂₂; ring⟩ |>.coprime_dvd_right ⟨Λ₂.a₁₁, by unfold a₂₂; ring⟩
  obtain ⟨hu1, hu2⟩ := crtInt_spec hcop_a1 Λ₁.u₀ Λ₂.u₀
  set u₀ := crtInt Λ₁.a₁₁ Λ₂.a₁₁ Λ₁.u₀ Λ₂.u₀
  obtain ⟨hv1, hv2⟩ := crtInt_spec hcop (Λ₁.v₀ + Λ₁.μ * (u₀ - Λ₁.u₀)) (Λ₂.v₀ + Λ₂.μ * (u₀ - Λ₂.u₀))
  obtain ⟨hμ1, hμ2⟩ := crtInt_spec hcop_q Λ₁.μ Λ₂.μ
  have hcop_a1Z : IsCoprime (Λ₁.a₁₁ : ℤ) (Λ₂.a₁₁ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_a1
  have hcop_a2Z : IsCoprime (Λ₁.a₂₂ : ℤ) (Λ₂.a₂₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hmul_dvd_iff : ∀ {a b c : ℤ}, IsCoprime a b → (a * b ∣ c ↔ a ∣ c ∧ b ∣ c) := fun h =>
    ⟨fun h1 => ⟨dvd_trans (dvd_mul_right _ _) h1, dvd_trans (dvd_mul_left _ _) h1⟩, fun ⟨h1, h2⟩ => h.mul_dvd h1 h2⟩
  have ha1_iff : ((Λ₁.a₁₁ * Λ₂.a₁₁ : ℕ) : ℤ) ∣ (b₁ - u₀) ↔
      (Λ₁.a₁₁ : ℤ) ∣ (b₁ - Λ₁.u₀) ∧ (Λ₂.a₁₁ : ℤ) ∣ (b₁ - Λ₂.u₀) := by
    rw [Nat.cast_mul, hmul_dvd_iff hcop_a1Z]
    constructor
    · rintro ⟨d1, d2⟩
      exact ⟨by convert dvd_add d1 hu1 using 1; ring, by convert dvd_add d2 hu2 using 1; ring⟩
    · rintro ⟨d1, d2⟩
      exact ⟨by convert dvd_sub d1 hu1 using 1; ring, by convert dvd_sub d2 hu2 using 1; ring⟩
  have hμ_diff1 : ((Λ₁.a₁₁ : ℤ) ∣ (b₁ - u₀)) →
      (Λ₁.a₂₂ : ℤ) ∣ ((crt Λ₁ Λ₂).μ - Λ₁.μ) * (b₁ - u₀) := by
    intro h1
    rcases hμ1 with ⟨r1, hr1⟩; rcases h1 with ⟨r2, hr2⟩
    refine ⟨r1 * r2, ?_⟩
    have ha2 : (Λ₁.a₂₂ : ℤ) = (Λ₁.a₁₁ : ℤ) * (Λ₁.q : ℤ) := by unfold a₂₂; push_cast; rfl
    change ((crtInt Λ₁.q Λ₂.q Λ₁.μ Λ₂.μ) - Λ₁.μ) * (b₁ - u₀) = _
    rw [hr1, hr2, ha2]; ring
  have hμ_diff2 : ((Λ₂.a₁₁ : ℤ) ∣ (b₁ - u₀)) →
      (Λ₂.a₂₂ : ℤ) ∣ ((crt Λ₁ Λ₂).μ - Λ₂.μ) * (b₁ - u₀) := by
    intro h2
    rcases hμ2 with ⟨r1, hr1⟩; rcases h2 with ⟨r2, hr2⟩
    refine ⟨r1 * r2, ?_⟩
    have ha2 : (Λ₂.a₂₂ : ℤ) = (Λ₂.a₁₁ : ℤ) * (Λ₂.q : ℤ) := by unfold a₂₂; push_cast; rfl
    change ((crtInt Λ₁.q Λ₂.q Λ₁.μ Λ₂.μ) - Λ₂.μ) * (b₁ - u₀) = _
    rw [hr1, hr2, ha2]; ring
  unfold mem
  rw [crt_a₂₂, Nat.cast_mul, hmul_dvd_iff hcop_a2Z]
  change (((Λ₁.a₁₁ * Λ₂.a₁₁ : ℕ) : ℤ) ∣ (b₁ - u₀) ∧ _) ↔ _
  rw [ha1_iff]
  constructor
  · rintro ⟨⟨hd1, hd2⟩, ⟨he1, he2⟩⟩
    have hb1u : (Λ₁.a₁₁ : ℤ) ∣ (b₁ - u₀) := by convert dvd_sub hd1 hu1 using 1; ring
    have hb2u : (Λ₂.a₁₁ : ℤ) ∣ (b₁ - u₀) := by convert dvd_sub hd2 hu2 using 1; ring
    refine ⟨⟨hd1, ?_⟩, ⟨hd2, ?_⟩⟩
    · have hcomb := dvd_add (dvd_add he1 hv1) (hμ_diff1 hb1u)
      convert hcomb using 1; dsimp only [crt]; ring
    · have hcomb := dvd_add (dvd_add he2 hv2) (hμ_diff2 hb2u)
      convert hcomb using 1; dsimp only [crt]; ring
  · rintro ⟨⟨hd1, he1⟩, ⟨hd2, he2⟩⟩
    have hb1u : (Λ₁.a₁₁ : ℤ) ∣ (b₁ - u₀) := by convert dvd_sub hd1 hu1 using 1; ring
    have hb2u : (Λ₂.a₁₁ : ℤ) ∣ (b₁ - u₀) := by convert dvd_sub hd2 hu2 using 1; ring
    refine ⟨⟨hd1, hd2⟩, ⟨?_, ?_⟩⟩
    · have hcomb := dvd_sub (dvd_sub he1 hv1) (hμ_diff1 hb1u)
      convert hcomb using 1; dsimp only [crt]; ring
    · have hcomb := dvd_sub (dvd_sub he2 hv2) (hμ_diff2 hb2u)
      convert hcomb using 1; dsimp only [crt]; ring

/-- Cartesian CRT product of two lists of `SignedShearedLat`. -/
def crtList (L₁ L₂ : List SignedShearedLat) : List SignedShearedLat :=
  L₁.flatMap (fun Λ₁ => L₂.map (fun Λ₂ => crt Λ₁ Λ₂))

lemma crtList_length (L₁ L₂ : List SignedShearedLat) :
    (crtList L₁ L₂).length = L₁.length * L₂.length := by
  unfold crtList
  induction L₁ with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

lemma mem_crtList_iff {L₁ L₂ : List SignedShearedLat} {Λ : SignedShearedLat} :
    Λ ∈ crtList L₁ L₂ ↔ ∃ Λ₁ ∈ L₁, ∃ Λ₂ ∈ L₂, Λ = crt Λ₁ Λ₂ := by
  unfold crtList
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨Λ₁, h1, Λ₂, h2, rfl⟩; exact ⟨Λ₁, h1, Λ₂, h2, rfl⟩
  · rintro ⟨Λ₁, h1, Λ₂, h2, rfl⟩; exact ⟨Λ₁, h1, Λ₂, h2, rfl⟩

lemma crtList_indicator_sum {L₁ L₂ : List SignedShearedLat}
    (hcop : ∀ Λ₁ ∈ L₁, ∀ Λ₂ ∈ L₂, Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂) (b₁ b₂ : ℤ) :
    ((crtList L₁ L₂).map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
      (L₁.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum *
      (L₂.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum := by
  unfold crtList
  induction L₁ with
  | nil => simp
  | cons Λ₁ rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
    congr 1
    · rw [List.map_map]
      have hinner : ∀ (Ls : List SignedShearedLat), (∀ Λ₂ ∈ Ls, Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂) →
          (Ls.map (fun Λ₂ => ((crt Λ₁ Λ₂).sgn : ℝ) * if (crt Λ₁ Λ₂).mem b₁ b₂ then (1 : ℝ) else 0)).sum =
            ((Λ₁.sgn : ℝ) * if Λ₁.mem b₁ b₂ then (1 : ℝ) else 0) *
              (Ls.map (fun Λ₂ => (Λ₂.sgn : ℝ) * if Λ₂.mem b₁ b₂ then (1 : ℝ) else 0)).sum := by
        intro Ls
        induction Ls with
        | nil => intro _; simp
        | cons Λ₂ rest₂ ih₂ =>
          intro hcop₂
          simp only [List.map_cons, List.sum_cons, mul_add]
          congr 1
          · rw [crt_mem_iff (hcop₂ Λ₂ (List.mem_cons_self ..))]
            have hsgn : ((crt Λ₁ Λ₂).sgn : ℝ) = (Λ₁.sgn : ℝ) * (Λ₂.sgn : ℝ) := by
              unfold crt; dsimp only; push_cast; rfl
            rw [hsgn]
            by_cases h1 : Λ₁.mem b₁ b₂ <;> by_cases h2 : Λ₂.mem b₁ b₂ <;> simp [h1, h2]
          · exact ih₂ (fun Λ' h' => hcop₂ Λ' (List.mem_cons_of_mem _ h'))
      exact hinner L₂ (fun Λ₂ h2 => hcop Λ₁ (List.mem_cons_self ..) Λ₂ h2)
    · exact ih (fun Λ' h1 Λ₂ h2 => hcop Λ' (List.mem_cons_of_mem _ h1) Λ₂ h2)

lemma crtList_density_sum (L₁ L₂ : List SignedShearedLat) :
    ((crtList L₁ L₂).map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
      (L₁.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum *
      (L₂.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum := by
  unfold crtList
  induction L₁ with
  | nil => simp
  | cons Λ₁ rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul, ih]
    congr 1
    rw [List.map_map]
    have hinner : ∀ (Ls : List SignedShearedLat),
        (Ls.map (fun Λ₂ => ((crt Λ₁ Λ₂).sgn : ℝ) / ((crt Λ₁ Λ₂).det : ℝ))).sum =
          ((Λ₁.sgn : ℝ) / (Λ₁.det : ℝ)) * (Ls.map (fun Λ₂ => (Λ₂.sgn : ℝ) / (Λ₂.det : ℝ))).sum := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons Λ₂ rest₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih₂]
        congr 1
        have hsgn : ((crt Λ₁ Λ₂).sgn : ℝ) = (Λ₁.sgn : ℝ) * (Λ₂.sgn : ℝ) := by
          unfold crt; dsimp only; push_cast; rfl
        rw [crt_det, hsgn]; push_cast; ring
    exact hinner L₂

end SignedShearedLat


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
