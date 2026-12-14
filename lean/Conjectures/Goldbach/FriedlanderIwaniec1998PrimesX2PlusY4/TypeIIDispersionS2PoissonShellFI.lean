import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonIntFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonDerivFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonLatFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionDiagFI

/-!
# Type II Dispersion `S₂`: Per-Subset Poisson Dual & Large-`E` Tail Summation (FI 1998)

Combines the integral sandwich (`TypeIIDispersionS2PoissonIntFI`), the `C⁸` anisotropic 2D Fourier
decay (`TypeIIDispersionS2PoissonDerivFI`), the global CRT sheared sublattice decomposition
(`TypeIIDispersionS2PoissonLatFI`), 2D Poisson summation (`TypeIIDispersion2DPoissonFI`), and the
anisotropic dual-frequency counting bound (`dual_freq_anisotropic_count_bound`) to prove the
non-asymptotic off-diagonal error bound `subPairS2_offdiag_fixed_Qbad_bound` for a fixed
Bonferroni subset `S` and fixed bad-prime product `Q_bad`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Basic Support, Divisor, and Geometric Helpers -/

/-- Support bounds for `s2PhiHi`: if `s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ (b₁, b₂) ≠ 0`, then
`0 < b₁ ≤ B`, `0 < b₂ ≤ B`, and `(wMap k z₁ z₂ (b₁, b₂)).norm ≤ 3 * M₁`. -/
lemma s2PhiHi_nonzero_bounds {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    {z₁ z₂ : GaussianInt} (hz₁_hi : z₁.norm ≤ (D₁ : ℤ)) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hΔ : gCross z₁ z₂ ≠ 0) {b₁ b₂ : ℝ}
    (hne : s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ (b₁, b₂) ≠ 0) :
    let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
    let w := wMap k z₁ z₂ (b₁, b₂)
    0 < b₁ ∧ b₁ ≤ B ∧ 0 < b₂ ∧ b₂ ≤ B ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 3 * (M₁ : ℝ) := by
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  set w := wMap k z₁ z₂ (b₁, b₂)
  set wn := w.1 ^ 2 + w.2 ^ 2
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (hD₀.trans hD₀₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hz₁R_hi : (z₁.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₁_hi
  have hz₂R_hi : (z₂.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₂_hi
  unfold s2PhiHi at hne; dsimp only at hne
  have hrad_ne : radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn ≠ 0 := fun h0 => by
    apply hne; rw [h0]; simp
  have hs1_ne : stepInf (b₁ / (Real.sqrt (δ_ang / 16) * ((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4) / (2 ^ k : ℝ))) ≠ 0 :=
    fun h0 => by apply hne; rw [h0]; simp
  have hs2_ne : stepInf (b₂ / (Real.sqrt (δ_ang / 16) * ((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4) / (2 ^ k : ℝ))) ≠ 0 :=
    fun h0 => by apply hne; rw [h0]; simp
  have hz1_nn : (0 : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₁
  have hz2_nn : (0 : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₂
  have hb1_pos : 0 < b₁ := by
    by_contra hle; push Not at hle
    exact hs1_ne (stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg hle (by positivity)))
  have hb2_pos : 0 < b₂ := by
    by_contra hle; push Not at hle
    exact hs2_ne (stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg hle (by positivity)))
  have hwn_3M1 : wn ≤ 3 * (M₁ : ℝ) := by
    by_contra hgt; push Not at hgt
    apply hrad_ne; unfold radCinfHi
    have harg : (2 * (M₁ : ℝ) - wn) / (M₁ : ℝ) ≤ -η := by
      rw [div_le_iff₀ hM₁R]; nlinarith
    rw [stepCinfHi_eq_zero_of_le hη harg, mul_zero]
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  have hle_B : ∀ (b : ℝ) (z : GaussianInt), 0 < b → (z.norm : ℝ) ≤ (D₁ : ℝ) →
      (w.1 * (z.re : ℝ) - w.2 * (z.im : ℝ)) ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2 = wn * (z.norm : ℝ) →
      b ≤ B := by
    intro b z hb hz_hi hnorm_eq
    have h4k_sq : ((4 ^ k : ℝ) * b ^ 2) ^ 2 ≤ 3 * (M₁ : ℝ) * (D₁ : ℝ) := by
      have h1 : ((4 ^ k : ℝ) * b ^ 2) ^ 2 ≤ wn * (z.norm : ℝ) := by nlinarith [sq_nonneg (w.1 * (z.re : ℝ) - w.2 * (z.im : ℝ))]
      have h2 : wn * (z.norm : ℝ) ≤ (3 * (M₁ : ℝ)) * (D₁ : ℝ) :=
        mul_le_mul hwn_3M1 hz_hi (by exact_mod_cast (by have := gnorm_nonneg z; omega : (0 : ℤ) ≤ z.norm)) (by positivity)
      linarith
    have h4k_le : (4 ^ k : ℝ) * b ^ 2 ≤ Real.sqrt (3 * (M₁ : ℝ) * (D₁ : ℝ)) :=
      Real.le_sqrt_of_sq_le h4k_sq
    have hb_sq : b ^ 2 ≤ B ^ 2 := by
      rw [hB_sq, le_div_iff₀ (by positivity)]
      have hsqrt3 : Real.sqrt (3 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 3 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg ((M₁ : ℝ) * (D₁ : ℝ))]
      linarith
    nlinarith [show 0 ≤ B by positivity]
  exact ⟨hb1_pos, hle_B b₁ z₁ hb1_pos hz₁R_hi (wMap_norm_sq_mul_z1 (k := k) hΔ (b₁, b₂)),
         hb2_pos, hle_B b₂ z₂ hb2_pos hz₂R_hi (wMap_norm_sq_mul_z2 (k := k) hΔ (b₁, b₂)), hwn_3M1⟩

/-- Standard compact support radius for `s2PhiLo` and `s2PhiHi`. -/
lemma s2Phi_compact_support {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    {z₁ z₂ : GaussianInt} (hz₁_hi : z₁.norm ≤ (D₁ : ℤ)) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hΔ : gCross z₁ z₂ ≠ 0) :
    ∃ R : ℝ, 0 < R ∧
      (∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ p = 0) ∧
      (∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p = 0) := by
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (hD₀.trans hD₀₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hB_pos : 0 < B := by positivity
  refine ⟨B + 1, by linarith, ?_, ?_⟩
  · intro p hp
    by_contra hne
    have hhi_ne : s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p ≠ 0 := by
      have hnn := s2PhiLo_nonneg (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hη hη8 z₁ z₂ p
      have hle := s2PhiLo_le_s2PhiHi (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hη hη8 z₁ z₂ p
      intro h0; apply hne; linarith
    obtain ⟨h1p, h1B, h2p, h2B, _⟩ := s2PhiHi_nonzero_bounds hD₀ hD₀₁ hM₀ hM₀₁ hη hη8 hz₁_hi hz₂_hi hΔ hhi_ne
    rw [abs_of_pos h1p, abs_of_pos h2p] at hp
    rcases hp with h | h <;> linarith
  · intro p hp
    by_contra hne
    obtain ⟨h1p, h1B, h2p, h2B, _⟩ := s2PhiHi_nonzero_bounds hD₀ hD₀₁ hM₀ hM₀₁ hη hη8 hz₁_hi hz₂_hi hΔ hne
    rw [abs_of_pos h1p, abs_of_pos h2p] at hp
    rcases hp with h | h <;> linarith

/-- Number of pairs `(z₁, z₂) ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁` with `gCross z₁ z₂ ≠ 0` and
`E ∣ (gCross z₁ z₂).natAbs` is at most `180 * D₁^2 / E`. -/
lemma card_gBox_gCross_dvd_le {D₀ D₁ E : ℕ} (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hE : 1 ≤ E) :
    (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ E ∣ (gCross zz.1 zz.2).natAbs)).card : ℝ) ≤
      180 * (D₁ : ℝ) ^ 2 / (E : ℝ) := by
  have hD₁ : 1 ≤ D₁ := hD₀.trans hD₀₁
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hER : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  -- Every `zz` in the filtered set has `1 ≤ |gCross zz.1 zz.2| ≤ D₁`, so `gCross = ± (t * E)` for `t ∈ Icc 1 (D₁ / E)`!
  let Tset : Finset ℤ :=
    (Finset.Icc (1 : ℕ) (D₁ / E)).image (fun t => ((t * E : ℕ) : ℤ)) ∪
    (Finset.Icc (1 : ℕ) (D₁ / E)).image (fun t => -((t * E : ℕ) : ℤ))
  have hsub : (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ E ∣ (gCross zz.1 zz.2).natAbs) ⊆
      Tset.biUnion (fun c => (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = c)) := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hmem, hne, hdvd⟩
    rcases Finset.mem_product.mp hmem with ⟨hz1, hz2⟩
    have hnorm1 : zz.1.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz1).2.2.2
    have hnorm2 : zz.2.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz2).2.2.2
    have hcr_le : (gCross zz.1 zz.2).natAbs ≤ D₁ := by
      have hsq : (gCross zz.1 zz.2) ^ 2 ≤ (D₁ : ℤ) ^ 2 := by
        have hlag : (zz.1.re * zz.2.re + zz.1.im * zz.2.im) ^ 2 + (gCross zz.1 zz.2) ^ 2 =
            zz.1.norm * zz.2.norm := by unfold gCross; rw [gnorm_eq, gnorm_eq]; ring
        have h1 : zz.1.norm * zz.2.norm ≤ (D₁ : ℤ) ^ 2 := by
          rw [sq]; exact mul_le_mul hnorm1 hnorm2 (gnorm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (zz.1.re * zz.2.re + zz.1.im * zz.2.im)]
      have hnat : ((gCross zz.1 zz.2).natAbs) ^ 2 ≤ D₁ ^ 2 := by
        have : (((gCross zz.1 zz.2).natAbs : ℤ)) ^ 2 ≤ (D₁ : ℤ) ^ 2 := by rwa [Int.natAbs_sq]
        exact_mod_cast this
      nlinarith
    rcases hdvd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by
      by_contra h0; push Not at h0
      have : t = 0 := by omega
      subst this; simp at ht; exact hne ht
    have htle : t ≤ D₁ / E := (Nat.le_div_iff_mul_le hE).mpr (by rw [mul_comm]; omega)
    refine Finset.mem_biUnion.mpr ⟨gCross zz.1 zz.2, ?_, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
    dsimp only [Tset]
    by_cases hpos : 0 ≤ gCross zz.1 zz.2
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, htle⟩, ?_⟩)
      have h1 : ((t * E : ℕ) : ℤ) = ((gCross zz.1 zz.2).natAbs : ℤ) := by rw [mul_comm, ← ht]
      rw [h1, Int.natAbs_of_nonneg hpos]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, htle⟩, ?_⟩)
      have h1 : ((t * E : ℕ) : ℤ) = ((gCross zz.1 zz.2).natAbs : ℤ) := by rw [mul_comm, ← ht]
      rw [h1, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos), neg_neg]
  have hcard_le : (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ E ∣ (gCross zz.1 zz.2).natAbs)).card : ℝ) ≤
      ∑ c ∈ Tset, (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = c)).card : ℝ) := by
    have hN := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hN
  have hT_card : (Tset.card : ℝ) ≤ 2 * ((D₁ : ℝ) / (E : ℝ)) := by
    have h1 : Tset.card ≤ 2 * (D₁ / E) := by
      dsimp only [Tset]
      have hu := Finset.card_union_le
        ((Finset.Icc (1 : ℕ) (D₁ / E)).image (fun t => ((t * E : ℕ) : ℤ)))
        ((Finset.Icc (1 : ℕ) (D₁ / E)).image (fun t => -((t * E : ℕ) : ℤ)))
      have hi1 := Finset.card_image_le (s := Finset.Icc (1 : ℕ) (D₁ / E)) (f := fun t => ((t * E : ℕ) : ℤ))
      have hi2 := Finset.card_image_le (s := Finset.Icc (1 : ℕ) (D₁ / E)) (f := fun t => -((t * E : ℕ) : ℤ))
      have hc : (Finset.Icc (1 : ℕ) (D₁ / E)).card = D₁ / E := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      omega
    have hdiv : ((D₁ / E : ℕ) : ℝ) ≤ (D₁ : ℝ) / (E : ℝ) := by
      rw [le_div_iff₀ hER]
      exact_mod_cast Nat.div_mul_le_self D₁ E
    calc (Tset.card : ℝ) ≤ (2 * (D₁ / E) : ℕ) := by exact_mod_cast h1
      _ = 2 * ((D₁ / E : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * ((D₁ : ℝ) / (E : ℝ)) := by linarith
  calc (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ E ∣ (gCross zz.1 zz.2).natAbs)).card : ℝ)
      ≤ ∑ c ∈ Tset, (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = c)).card : ℝ) := hcard_le
    _ ≤ ∑ _c ∈ Tset, (90 * (D₁ : ℝ)) := Finset.sum_le_sum fun c _ => card_gCross_eq_le hD₀ hD₀₁ hD₁2 c
    _ = (Tset.card : ℝ) * (90 * (D₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((D₁ : ℝ) / (E : ℝ))) * (90 * (D₁ : ℝ)) := mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = 180 * (D₁ : ℝ) ^ 2 / (E : ℝ) := by ring

/-- Tail sum of `1 / E ^ 4` for `E ∈ Icc (E_star + 1) N` is at most `2 / E_star ^ 3`. -/
lemma sum_inv_pow4_tail_le {E_star N : ℕ} (hE : 1 ≤ E_star) :
    (∑ E ∈ Finset.Icc (E_star + 1) N, (1 : ℝ) / (E : ℝ) ^ 4) ≤ 2 / (E_star : ℝ) ^ 3 := by
  have h1 : ∀ E ∈ Finset.Icc (E_star + 1) N,
      (1 : ℝ) / (E : ℝ) ^ 4 ≤ (1 / (E_star : ℝ) ^ 2) * ((1 : ℝ) / (E : ℝ) ^ 2) := by
    intro E hE_mem
    have hE_ge : (E_star : ℝ) ≤ (E : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hE_mem).1; omega : E_star ≤ E)
    have hE_pos : (0 : ℝ) < (E : ℝ) := lt_of_lt_of_le (by exact_mod_cast hE) hE_ge
    have hEs_pos : (0 : ℝ) < (E_star : ℝ) := by exact_mod_cast hE
    rw [one_div_mul_one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hsq : (E_star : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 := by nlinarith
    calc (E_star : ℝ) ^ 2 * (E : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 * (E : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (E : ℝ) ^ 4 := by ring
  calc (∑ E ∈ Finset.Icc (E_star + 1) N, (1 : ℝ) / (E : ℝ) ^ 4)
      ≤ ∑ E ∈ Finset.Icc (E_star + 1) N, (1 / (E_star : ℝ) ^ 2) * ((1 : ℝ) / (E : ℝ) ^ 2) :=
        Finset.sum_le_sum h1
    _ = (1 / (E_star : ℝ) ^ 2) * ∑ E ∈ Finset.Icc (E_star + 1) N, (1 : ℝ) / (E : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (E_star : ℝ) ^ 2) * (2 / (E_star : ℝ)) := by
        have htail := sum_inv_sq_tail_le (P := E_star) (N := N) hE
        have hle : (1 : ℝ) / (E_star : ℝ) ≤ 2 / (E_star : ℝ) := by
          have : (0 : ℝ) < (E_star : ℝ) := by exact_mod_cast hE
          exact div_le_div_of_nonneg_right (by norm_num) this.le
        exact mul_le_mul_of_nonneg_left (htail.trans hle) (by positivity)
    _ = 2 / (E_star : ℝ) ^ 3 := by ring

/-- Upper bound `∑_{g ∈ Icc 1 G} 1 / g^2 ≤ 2`. -/
lemma sum_inv_sq_Icc_le_two (G : ℕ) :
    (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ) ^ 2) ≤ 2 := by
  by_cases hG : G = 0
  · subst hG; simp
  · have h1G : 1 ≤ G := Nat.pos_of_ne_zero hG
    have hsplit : Finset.Icc 1 G = insert 1 (Finset.Icc 2 G) := by
      ext g; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 G := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have htail := sum_inv_sq_tail_le (P := 1) (N := G) le_rfl
    norm_num at htail ⊢
    linarith

/-- Elementary upper bound `Real.log (y + 2) + 1 ≤ (1 / ε + 1) * (y + 2) ^ ε` (via `Real.log t ≤ t ^ ε / ε`). -/
lemma log_add_two_le_rpow {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 0 ≤ y) :
    Real.log (y + 2) + 1 ≤ (1 / ε + 1) * (y + 2) ^ ε := by
  have ht1 : (1 : ℝ) ≤ y + 2 := by linarith
  have ht_pos : 0 < y + 2 := by linarith
  have h1 : Real.log (y + 2) ≤ (y + 2) ^ ε / ε := by
    have hlog : ε * Real.log (y + 2) ≤ (y + 2) ^ ε := by
      have hle := Real.add_one_le_exp (ε * Real.log (y + 2))
      rw [mul_comm, ← Real.rpow_def_of_pos ht_pos] at hle
      linarith
    exact (le_div_iff₀' hε).mpr hlog
  have h2 : (1 : ℝ) ≤ (y + 2) ^ ε := Real.one_le_rpow ht1 hε.le
  calc Real.log (y + 2) + 1 ≤ (y + 2) ^ ε / ε + (y + 2) ^ ε := by linarith
    _ = (1 / ε + 1) * (y + 2) ^ ε := by ring

/-! ### Section 2: Single-Lattice 2D Poisson Bound via Dyadic Dual Shells -/

set_option maxHeartbeats 1200000 in
/-- Exact dyadic-shell upper bound for the 2D Poisson summation error on a single sheared lattice `Λ`
for `Φ ∈ {s2PhiLo, s2PhiHi}`:
maps each nonzero dual frequency `m = (m₁, m₂)` injectively to `h = (q m₁ - μ m₂, m₂) ≠ (0, 0)`
with `w' = c_mul * (h₁^2 z₁ - h₂^2 z₂) / Δ ∈ gDisk (R_w j E)`! -/
lemma s2_single_lat_poisson_shell_bound
    {C_f8 : ℝ} (hCf8_pos : 0 < C_f8)
    (hdecay : ∀ {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ},
        1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
        0 < δ_ang → δ_ang ≤ 1 / 4 → 0 < η → η ≤ δ_ang / 4 →
        ∀ {z₁ z₂ : GaussianInt},
          (D₀ : ℤ) ≤ z₁.norm → z₁.norm ≤ (D₁ : ℤ) →
          (D₀ : ℤ) ≤ z₂.norm → z₂.norm ≤ (D₁ : ℤ) →
          gCross z₁ z₂ ≠ 0 → 0 < z₁.re * z₂.re + z₁.im * z₂.im →
          let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
          let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
          let W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
          ∀ (ξ₁ ξ₂ : ℝ),
            ‖∫ x : ℝ, ∫ y : ℝ, ((s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ (x, y) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W /
                (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8 ∧
            ‖∫ x : ℝ, ∫ y : ℝ, ((s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ (x, y) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W /
                (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8)
    {k D₀ D₁ M₀ M₁ Q_bad : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hQ : 1 ≤ Q_bad) (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {z₁ z₂ : GaussianInt}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hΔ : gCross z₁ z₂ ≠ 0) (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im)
    (Λ : SignedShearedLat)
    (hdet_lb : Λ.E * (gCross z₁ z₂).natAbs ≤ 4 ^ k * Λ.det)
    (ha22_ub : Λ.g * Λ.a₂₂ ≤ 32 * 4 ^ k * Q_bad * (gCross z₁ z₂).natAbs)
    (hdual : ∀ m₁ m₂ : ℤ,
      let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
      gCross z₁ z₂ ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * z₁.re - m₂ ^ 2 * z₂.re) ∧
      gCross z₁ z₂ ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * z₁.im - m₂ ^ 2 * z₂.im))
    (isHi : Bool) :
    let Φ := if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂
    let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
    let c_mul : ℕ := 8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2
    let H_u : ℕ → ℕ := fun j => ⌊36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)⌋₊
    let R_w : ℕ → ℕ := fun j =>
      ⌊10 ^ 9 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((Λ.E : ℝ) ^ 2) *
        ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))⌋₊ + 1
    let shellCount : ℕ → ℕ := fun j =>
      ((Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ) ×ˢ Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ)).filter
        (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧
          ∃ w' ∈ gDisk (R_w j), w' ≠ 0 ∧
            (w' * star z₂).im = -(c_mul : ℤ) * hh.1 ^ 2 ∧
            (w' * star z₁).im = -(c_mul : ℤ) * hh.2 ^ 2)).card
    |∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
                       (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
      (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, Φ p| ≤
    ∑' j : ℕ, (32768 * C_f8 / (η ^ 8 * δ_ang ^ 137)) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) / (Λ.E : ℝ) *
      ((1 / 256 : ℝ) ^ j * (shellCount j : ℝ)) := by
  intro Φ B c_mul H_u R_w shellCount
  have hη8 : η ≤ 1 / 8 := by linarith
  have hD₁ : 1 ≤ D₁ := hD₀.trans hD₀₁
  have hM₁ : 1 ≤ M₁ := hM₀.trans hM₀₁
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hER : (0 : ℝ) < (Λ.E : ℝ) := by exact_mod_cast Λ.hE
  have hgR : (0 : ℝ) < (Λ.g : ℝ) := by exact_mod_cast Λ.hg
  have hQR : (0 : ℝ) < (Q_bad : ℝ) := by exact_mod_cast hQ
  have hΔR_pos : 0 < |(gCross z₁ z₂ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hΔN_eq : ((gCross z₁ z₂).natAbs : ℝ) = |(gCross z₁ z₂ : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hB_pos : 0 < B := by positivity
  set α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
  set W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
  have hW_pos : 0 < W := by positivity
  have hα_nn : 0 ≤ α_r := Real.sqrt_nonneg _
  have hα_sq : α_r ^ 2 = Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) := Real.sq_sqrt (by positivity)
  have hα_le2 : α_r ≤ 2 := by
    have hz1R : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁_lo
    have hz2R : (z₂.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₂_hi
    have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
    have h1 : (z₂.norm : ℝ) ≤ 2 * (z₁.norm : ℝ) := by linarith
    have h2 : α_r ^ 2 ≤ 4 := by
      rw [hα_sq, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      calc Real.sqrt (z₂.norm : ℝ) ≤ Real.sqrt (2 * (z₁.norm : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 2 * Real.sqrt (z₁.norm : ℝ) := Real.sqrt_mul (by norm_num) _
        _ ≤ 4 * Real.sqrt (z₁.norm : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    nlinarith
  have hΔ_le_D1 : |(gCross z₁ z₂ : ℝ)| ≤ (D₁ : ℝ) := by
    have hsq : (gCross z₁ z₂ : ℝ) ^ 2 ≤ (D₁ : ℝ) ^ 2 := by
      have hlag : ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) ^ 2 + (gCross z₁ z₂ : ℝ) ^ 2 =
          (z₁.norm : ℝ) * (z₂.norm : ℝ) := by unfold gCross; rw [gnorm_eq, gnorm_eq]; push_cast; ring
      have h1 : (z₁.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₁_hi
      have h2 : (z₂.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₂_hi
      have hprod : (z₁.norm : ℝ) * (z₂.norm : ℝ) ≤ (D₁ : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (by exact_mod_cast gnorm_nonneg z₂) hD₁R.le
      nlinarith [sq_nonneg ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))]
    have : |(gCross z₁ z₂ : ℝ)| ^ 2 ≤ (D₁ : ℝ) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (gCross z₁ z₂ : ℝ)]
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  have hB4 : B ^ 4 = 16 * ((M₁ : ℝ) * (D₁ : ℝ)) / ((4 ^ k : ℝ) ^ 2) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  -- Step 1: Apply `poisson_2d_sheared_lattice_bound` to `Φ`!
  have hΦ_c4 : ContDiff ℝ 4 Φ := by
    dsimp only [Φ]; cases isHi
    · exact s2PhiLo_contDiff 4 k M₀ M₁ δ_ang η z₁ z₂
    · exact s2PhiHi_contDiff 4 k M₀ M₁ δ_ang η z₁ z₂
  have hΦ_supp : ∃ R : ℝ, 0 < R ∧ ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → Φ p = 0 := by
    obtain ⟨R, hR, hlo, hhi⟩ := s2Phi_compact_support hD₀ hD₀₁ hM₀ hM₀₁ hη hη8 hz₁_hi hz₂_hi hΔ
    dsimp only [Φ]; cases isHi
    · exact ⟨R, hR, hlo⟩
    · exact ⟨R, hR, hhi⟩
  have hDlat_eq : (Λ.det : ℤ) = |(Λ.a₁₁ : ℤ) * (Λ.a₂₂ : ℤ) - (0 : ℤ) * Λ.a₂₁| := by
    unfold SignedShearedLat.det; rw [zero_mul, sub_zero, abs_of_nonneg (by positivity)]; push_cast; rfl
  have hpois := poisson_2d_sheared_lattice_bound (Λ.u₀ : ℝ) (Λ.v₀ : ℝ) (Λ.a₁₁ : ℤ) 0 Λ.a₂₁ (Λ.a₂₂ : ℤ)
    Λ.det hDlat_eq Λ.det_pos Φ hΦ_c4 hΦ_supp
  -- Rewrite iterated integral `∫ x, ∫ y, Φ (x, y)` = `∫ p : ℝ × ℝ, Φ p`
  have hint_eq : (∫ x : ℝ, ∫ y : ℝ, Φ (x, y)) = ∫ p : ℝ × ℝ, Φ p := by
    obtain ⟨R, hR, hsupp⟩ := hΦ_supp
    have hcont : Continuous Φ := hΦ_c4.continuous
    have hhas : HasCompactSupport Φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) ?_
      intro p hp
      rw [Function.mem_support] at hp
      by_contra hnot
      apply hp; apply hsupp
      simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with (h | h) | (h | h)
      · exact Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inl (by rw [abs_of_pos (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_pos (by linarith)]; linarith)
    exact (MeasureTheory.integral_prod Φ (hcont.integrable_of_hasCompactSupport hhas)).symm
  rw [hint_eq] at hpois
  have hpois' : |∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
      (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
      (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, Φ p| ≤
      (1 / (Λ.det : ℝ)) * ∑' m : ℤ × ℤ, if m = (0, 0) then (0 : ℝ) else
        ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          (Complex.ofReal (((((Λ.q : ℤ) * m.1 - Λ.μ * m.2 : ℤ) : ℝ) / (Λ.a₂₂ : ℝ))) * (x : ℂ) +
           Complex.ofReal ((m.2 : ℝ) / (Λ.a₂₂ : ℝ)) * (y : ℂ)))‖ := by
    have hL_eq : (∑' p : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + ((Λ.a₁₁ : ℤ) : ℝ) * (p.1 : ℝ) + ((0 : ℤ) : ℝ) * (p.2 : ℝ),
        (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (p.1 : ℝ) + ((Λ.a₂₂ : ℤ) : ℝ) * (p.2 : ℝ))) =
        ∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
          (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) := by
      refine tsum_congr fun n => ?_
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_natCast]
    rw [hL_eq] at hpois
    refine hpois.trans (le_of_eq ?_)
    apply congr_arg ((1 / (Λ.det : ℝ)) * ·)
    refine tsum_congr fun m => ?_
    split_ifs with hm
    · rfl
    · apply congr_arg norm
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      apply congr_arg ((Φ (x, y) : ℂ) * ·)
      apply congr_arg Complex.exp
      apply congr_arg (-2 * (Real.pi : ℂ) * Complex.I * ·)
      have ha11_ne : (Λ.a₁₁ : ℝ) ≠ 0 := by exact_mod_cast (by have := Λ.ha₁₁; omega : Λ.a₁₁ ≠ 0)
      have ha22_ne : (Λ.a₂₂ : ℝ) ≠ 0 := by exact_mod_cast (by have := Λ.a₂₂_pos; omega : Λ.a₂₂ ≠ 0)
      have hdet_R : (Λ.det : ℝ) = (Λ.a₁₁ : ℝ) * (Λ.a₂₂ : ℝ) := by unfold SignedShearedLat.det; push_cast; rfl
      have ha22_R : (Λ.a₂₂ : ℝ) = (Λ.a₁₁ : ℝ) * (Λ.q : ℝ) := by unfold SignedShearedLat.a₂₂; push_cast; rfl
      have ha21_R : (Λ.a₂₁ : ℝ) = (Λ.a₁₁ : ℝ) * (Λ.μ : ℝ) := by unfold SignedShearedLat.a₂₁; push_cast; rfl
      have hreal : (((((Λ.a₂₂ : ℤ) : ℝ) * (m.1 : ℝ) - (Λ.a₂₁ : ℝ) * (m.2 : ℝ)) * x +
          (-((0 : ℤ) : ℝ) * (m.1 : ℝ) + ((Λ.a₁₁ : ℤ) : ℝ) * (m.2 : ℝ)) * y) / (Λ.det : ℝ)) =
          (((((Λ.q : ℤ) * m.1 - Λ.μ * m.2 : ℤ) : ℝ) / (Λ.a₂₂ : ℝ)) * x + ((m.2 : ℝ) / (Λ.a₂₂ : ℝ)) * y) := by
        rw [hdet_R, ha21_R]; push_cast
        have hnum : (Λ.a₂₂ : ℝ) * (m.1 : ℝ) - (Λ.a₁₁ : ℝ) * (Λ.μ : ℝ) * (m.2 : ℝ) =
            (Λ.a₁₁ : ℝ) * ((Λ.q : ℝ) * (m.1 : ℝ) - (Λ.μ : ℝ) * (m.2 : ℝ)) := by rw [ha22_R]; ring
        rw [hnum]
        field_simp [ha11_ne, ha22_ne]; ring
      rw [hreal, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  -- Step 2: Estimate `B * W / Λ.det` and relate `h = (q m₁ - μ m₂, m₂)` in shell `j` to `shellCount j`!
  have hdetR : (0 : ℝ) < (Λ.det : ℝ) := by exact_mod_cast Λ.det_pos
  have hBW_det : B * W / (Λ.det : ℝ) ≤ (128 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) / (Λ.E : ℝ) := by
    have hBW_eq : B * W = (128 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) *
        Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) := by
      dsimp only [W]
      have h1 : B * ((32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B) =
          (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B ^ 2 := by ring
      rw [h1, hB_sq, Real.sqrt_mul hM₁R.le, Real.sqrt_div hM₁R.le]
      have hsqD : Real.sqrt (D₁ : ℝ) ^ 2 = (D₁ : ℝ) := Real.sq_sqrt hD₁R.le
      have hsqD_ne : Real.sqrt (D₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₁R).ne'
      have h4k_ne : (4 ^ k : ℝ) ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [hD₁R.ne', hsqD_ne, h4k_ne]
      rw [hsqD]; ring
    have hdet_div : (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) / (Λ.det : ℝ) ≤ 1 / (Λ.E : ℝ) := by
      have hdet_R : (Λ.E : ℝ) * |(gCross z₁ z₂ : ℝ)| ≤ (4 ^ k : ℝ) * (Λ.det : ℝ) := by
        rw [← hΔN_eq]; exact_mod_cast hdet_lb
      have h4det : (0 : ℝ) < (4 ^ k : ℝ) * (Λ.det : ℝ) := mul_pos (pow_pos (by norm_num) k) hdetR
      rw [div_div, div_le_div_iff₀ h4det hER, one_mul]
      linarith
    have hsqrt_le : 1 / Real.sqrt δ_ang ≤ 1 / δ_ang := by
      refine div_le_div_of_nonneg_left zero_le_one hδ ?_
      have hsq : δ_ang ^ 2 ≤ δ_ang := by nlinarith
      calc δ_ang = Real.sqrt (δ_ang ^ 2) := (Real.sqrt_sq hδ.le).symm
        _ ≤ Real.sqrt δ_ang := Real.sqrt_le_sqrt hsq
    calc B * W / (Λ.det : ℝ)
        = (128 / Real.sqrt δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) *
            ((|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) / (Λ.det : ℝ)) := by rw [hBW_eq]; ring
      _ ≤ (128 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) * (1 / (Λ.E : ℝ)) := by
          have hnn1 : 0 ≤ (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) / (Λ.det : ℝ) :=
            div_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) k)) hdetR.le
          have hnn2 : 0 ≤ (128 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) :=
            mul_nonneg (div_nonneg (by norm_num) hδ.le) (Real.sqrt_nonneg _)
          refine mul_le_mul ?_ hdet_div hnn1 hnn2
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have : 128 / Real.sqrt δ_ang = 128 * (1 / Real.sqrt δ_ang) := by ring
          have : 128 / δ_ang = 128 * (1 / δ_ang) := by ring
          linarith
      _ = (128 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) / (Λ.E : ℝ) := by ring
  -- Helper: any dual frequency `h = (q m₁ - μ m₂, m₂) ≠ (0, 0)` with `A(h) < 2^j` lands in the counted set!
  let toH (m : ℤ × ℤ) : ℤ × ℤ := ((Λ.q : ℤ) * m.1 - Λ.μ * m.2, m.2)
  have htoH_inj : Function.Injective toH := by
    intro m₁ m₂ heq
    dsimp only [toH] at heq
    have ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [h2] at h1
    have hq_ne : (Λ.q : ℤ) ≠ 0 := by have := Λ.hq; omega
    exact Prod.ext (mul_left_cancel₀ hq_ne (by linarith)) h2
  have htoH_ne0 : ∀ m : ℤ × ℤ, m ≠ (0, 0) → toH m ≠ (0, 0) := fun m hm h0 =>
    hm (htoH_inj (h0.trans (by simp [toH])))
  let A_fn (h : ℤ × ℤ) : ℝ :=
    max (|((h.1 : ℝ) / (Λ.a₂₂ : ℝ)) + α_r * ((h.2 : ℝ) / (Λ.a₂₂ : ℝ))| * B)
        (|(h.2 : ℝ) / (Λ.a₂₂ : ℝ)| * W)
  have hshell_mem : ∀ (m : ℤ × ℤ) (j : ℕ), m ≠ (0, 0) → A_fn (toH m) < (2 : ℝ) ^ j →
      toH m ∈ (Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ) ×ˢ Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ)).filter
        (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧
          ∃ w' ∈ gDisk (R_w j), w' ≠ 0 ∧
            (w' * star z₂).im = -(c_mul : ℤ) * hh.1 ^ 2 ∧
            (w' * star z₁).im = -(c_mul : ℤ) * hh.2 ^ 2) := by
    intro m j hm hA_lt
    set h := toH m
    have hh_ne0 : h.1 ≠ 0 ∨ h.2 ≠ 0 := by
      have := htoH_ne0 m hm
      by_contra h0; push Not at h0; exact this (Prod.ext h0.1 h0.2)
    have ha22_posR : (0 : ℝ) < (Λ.a₂₂ : ℝ) := by exact_mod_cast Λ.a₂₂_pos
    have ha22_R : (Λ.g : ℝ) * (Λ.a₂₂ : ℝ) ≤ 32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| := by
      rw [← hΔN_eq]; exact_mod_cast ha22_ub
    have ha22_le : (Λ.a₂₂ : ℝ) ≤ 32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / (Λ.g : ℝ) :=
      (le_div_iff₀' hgR).mpr ha22_R
    have h1_lt : |(h.1 : ℝ) + α_r * (h.2 : ℝ)| < (2 : ℝ) ^ j * (Λ.a₂₂ : ℝ) / B := by
      have hmax1 : |((h.1 : ℝ) / (Λ.a₂₂ : ℝ)) + α_r * ((h.2 : ℝ) / (Λ.a₂₂ : ℝ))| * B < (2 : ℝ) ^ j :=
        lt_of_le_of_lt (le_max_left _ _) hA_lt
      have heq : ((h.1 : ℝ) / (Λ.a₂₂ : ℝ)) + α_r * ((h.2 : ℝ) / (Λ.a₂₂ : ℝ)) =
          ((h.1 : ℝ) + α_r * (h.2 : ℝ)) / (Λ.a₂₂ : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos ha22_posR] at hmax1
      have := (lt_div_iff₀ hB_pos).mpr hmax1
      rwa [div_lt_iff₀ ha22_posR, div_mul_eq_mul_div] at this
    have h2_lt : |(h.2 : ℝ)| < (2 : ℝ) ^ j * (Λ.a₂₂ : ℝ) / W := by
      have hmax2 : |(h.2 : ℝ) / (Λ.a₂₂ : ℝ)| * W < (2 : ℝ) ^ j := lt_of_le_of_lt (le_max_right _ _) hA_lt
      rw [abs_div, abs_of_pos ha22_posR] at hmax2
      have := (lt_div_iff₀ hW_pos).mpr hmax2
      rwa [div_lt_iff₀ ha22_posR, div_mul_eq_mul_div] at this
    have ha22_W : (Λ.a₂₂ : ℝ) / W ≤ (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
      have hW_eq : W = (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B := rfl
      have hsq_le1 : Real.sqrt δ_ang ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      calc (Λ.a₂₂ : ℝ) / W
          ≤ (32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / (Λ.g : ℝ)) / W :=
            div_le_div_of_nonneg_right ha22_le hW_pos.le
        _ = Real.sqrt δ_ang * ((4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) := by
            rw [hW_eq]
            have hs_ne : Real.sqrt δ_ang ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
            field_simp [hgR.ne', hB_pos.ne', hD₁R.ne', hΔR_pos.ne', hs_ne]
        _ ≤ 1 * ((4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) :=
            mul_le_mul_of_nonneg_right hsq_le1 (by positivity)
        _ = (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := one_mul _
    have hh2_bd : |(h.2 : ℝ)| ≤ (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
      calc |(h.2 : ℝ)| ≤ (2 : ℝ) ^ j * ((Λ.a₂₂ : ℝ) / W) := by rw [← mul_div_assoc]; exact h2_lt.le
        _ ≤ (2 : ℝ) ^ j * ((4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) :=
            mul_le_mul_of_nonneg_left ha22_W (by positivity)
        _ = (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
    have ha22_B : (Λ.a₂₂ : ℝ) / B ≤ 32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
      calc (Λ.a₂₂ : ℝ) / B ≤ (32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / (Λ.g : ℝ)) / B :=
            div_le_div_of_nonneg_right ha22_le hB_pos.le
        _ ≤ (32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / (Λ.g : ℝ)) / B :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔ_le_D1 (by positivity)) hgR.le) hB_pos.le
        _ = 32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
    have hh1_bd : |(h.1 : ℝ)| ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
      have htri : |(h.1 : ℝ)| ≤ |(h.1 : ℝ) + α_r * (h.2 : ℝ)| + α_r * |(h.2 : ℝ)| := by
        have h1 : (h.1 : ℝ) = ((h.1 : ℝ) + α_r * (h.2 : ℝ)) - α_r * (h.2 : ℝ) := by ring
        calc |(h.1 : ℝ)| = |((h.1 : ℝ) + α_r * (h.2 : ℝ)) - α_r * (h.2 : ℝ)| := by rw [← h1]
          _ ≤ |(h.1 : ℝ) + α_r * (h.2 : ℝ)| + |α_r * (h.2 : ℝ)| := abs_sub _ _
          _ = |(h.1 : ℝ) + α_r * (h.2 : ℝ)| + α_r * |(h.2 : ℝ)| := by rw [abs_mul, abs_of_nonneg hα_nn]
      have hpart1 : |(h.1 : ℝ) + α_r * (h.2 : ℝ)| ≤
          32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
        calc |(h.1 : ℝ) + α_r * (h.2 : ℝ)| ≤ (2 : ℝ) ^ j * ((Λ.a₂₂ : ℝ) / B) := by rw [← mul_div_assoc]; exact h1_lt.le
          _ ≤ (2 : ℝ) ^ j * (32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) :=
              mul_le_mul_of_nonneg_left ha22_B (by positivity)
          _ = 32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
      have hpart2 : α_r * |(h.2 : ℝ)| ≤
          2 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
        calc α_r * |(h.2 : ℝ)|
            ≤ 2 * ((2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) :=
              mul_le_mul hα_le2 hh2_bd (abs_nonneg _) (by norm_num)
          _ = 2 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
      have hnn : 0 ≤ (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by positivity
      have heq34 : 32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) +
          2 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) +
          2 * ((2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) =
          36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
      linarith
    have hnat_le_Hu : ∀ x : ℤ, |(x : ℝ)| ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) →
        x ∈ Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ) := by
      intro x hx
      have hxN : x.natAbs ≤ H_u j := by
        refine Nat.le_floor ?_
        have : (x.natAbs : ℝ) = |(x : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rwa [this]
      rw [Finset.mem_Icc]
      have hxZ : (x.natAbs : ℤ) ≤ (H_u j : ℤ) := by exact_mod_cast hxN
      have habs : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
      exact abs_le.mp (habs ▸ hxZ)
    have hh2_bd36 : |(h.2 : ℝ)| ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
      have hnn : 0 ≤ (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by positivity
      have h36 : 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) =
          36 * ((2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) := by ring
      linarith
    -- Construct `w' = c_mul * (h₁^2 z₁ - h₂^2 z₂) / Δ`
    obtain ⟨hdre, hdim⟩ := hdual m.1 m.2
    let w' : GaussianInt :=
      ⟨((c_mul : ℤ) * (h.1 ^ 2 * z₁.re - h.2 ^ 2 * z₂.re)) / gCross z₁ z₂,
       ((c_mul : ℤ) * (h.1 ^ 2 * z₁.im - h.2 ^ 2 * z₂.im)) / gCross z₁ z₂⟩
    have hw're : gCross z₁ z₂ * w'.re = (c_mul : ℤ) * (h.1 ^ 2 * z₁.re - h.2 ^ 2 * z₂.re) :=
      Int.mul_ediv_cancel' hdre
    have hw'im : gCross z₁ z₂ * w'.im = (c_mul : ℤ) * (h.1 ^ 2 * z₁.im - h.2 ^ 2 * z₂.im) :=
      Int.mul_ediv_cancel' hdim
    have him_z2 : (w' * star z₂).im = -(c_mul : ℤ) * h.1 ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left hΔ
      rw [gmul_im]; change gCross z₁ z₂ * (w'.re * (-z₂.im) + w'.im * z₂.re) = _
      unfold gCross at hw're hw'im ⊢
      linear_combination -z₂.im * hw're + z₂.re * hw'im
    have him_z1 : (w' * star z₁).im = -(c_mul : ℤ) * h.2 ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left hΔ
      rw [gmul_im]; change gCross z₁ z₂ * (w'.re * (-z₁.im) + w'.im * z₁.re) = _
      unfold gCross at hw're hw'im ⊢
      linear_combination -z₁.im * hw're + z₁.re * hw'im
    have hw'_ne0 : w' ≠ 0 := by
      intro h0
      have hc_pos : 0 < c_mul := by dsimp only [c_mul]; have := Λ.hE; have := Λ.hg; positivity
      rcases hh_ne0 with h1 | h2
      · have hzero : (w' * star z₂).im = 0 := by rw [h0, zero_mul]; rfl
        rw [him_z2] at hzero
        have hsq : h.1 ^ 2 ≠ 0 := pow_ne_zero 2 h1
        have : (-(c_mul : ℤ)) ≠ 0 := by omega
        exact mul_ne_zero this hsq hzero
      · have hzero : (w' * star z₁).im = 0 := by rw [h0, zero_mul]; rfl
        rw [him_z1] at hzero
        have hsq : h.2 ^ 2 ≠ 0 := pow_ne_zero 2 h2
        have : (-(c_mul : ℤ)) ≠ 0 := by omega
        exact mul_ne_zero this hsq hzero
    -- Bound `w'.norm ≤ R_w j` using `norm_scaled_sub_z_le`!
    have hw'_norm : w'.norm ≤ (R_w j : ℤ) := by
      have hw'_R : (w'.norm : ℝ) ≤
          10 ^ 9 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((Λ.E : ℝ) ^ 2) *
            ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) := by
        have hΔ2_norm : (gCross z₁ z₂ : ℝ) ^ 2 * (w'.norm : ℝ) =
            (c_mul : ℝ) ^ 2 *
              (((h.1 : ℝ) ^ 2 * (z₁.re : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.re : ℝ)) ^ 2 +
               ((h.1 : ℝ) ^ 2 * (z₁.im : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.im : ℝ)) ^ 2) := by
          have h1 : (gCross z₁ z₂ : ℝ) * (w'.re : ℝ) = (c_mul : ℝ) * ((h.1 : ℝ) ^ 2 * (z₁.re : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.re : ℝ)) := by
            exact_mod_cast hw're
          have h2 : (gCross z₁ z₂ : ℝ) * (w'.im : ℝ) = (c_mul : ℝ) * ((h.1 : ℝ) ^ 2 * (z₁.im : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.im : ℝ)) := by
            exact_mod_cast hw'im
          rw [gnorm_eq]; push_cast
          linear_combination ((gCross z₁ z₂ : ℝ) * (w'.re : ℝ) + (c_mul : ℝ) * ((h.1 : ℝ) ^ 2 * (z₁.re : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.re : ℝ))) * h1 +
            ((gCross z₁ z₂ : ℝ) * (w'.im : ℝ) + (c_mul : ℝ) * ((h.1 : ℝ) ^ 2 * (z₁.im : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.im : ℝ))) * h2
        -- Split `h₁^2 z₁ - h₂^2 z₂ = (h₁^2 - α_r^2 h₂^2) z₁ + h₂^2 (α_r^2 z₁ - z₂)`
        have hsplit : ((h.1 : ℝ) ^ 2 * (z₁.re : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.re : ℝ)) ^ 2 +
            ((h.1 : ℝ) ^ 2 * (z₁.im : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.im : ℝ)) ^ 2 ≤
            2 * ((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) ^ 2 * (z₁.norm : ℝ) +
            2 * (h.2 : ℝ) ^ 4 * ((α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2) := by
          have hre_id : (h.1 : ℝ) ^ 2 * (z₁.re : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.re : ℝ) =
              ((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) * (z₁.re : ℝ) + (h.2 : ℝ) ^ 2 * (α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ)) := by ring
          have him_id : (h.1 : ℝ) ^ 2 * (z₁.im : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.im : ℝ) =
              ((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) * (z₁.im : ℝ) + (h.2 : ℝ) ^ 2 * (α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)) := by ring
          have h2ab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
          rw [hre_id, him_id, gnorm_eq]; push_cast
          linarith [h2ab (((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) * (z₁.re : ℝ)) ((h.2 : ℝ) ^ 2 * (α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ))),
                    h2ab (((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) * (z₁.im : ℝ)) ((h.2 : ℝ) ^ 2 * (α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)))]
        -- Bound Term A: `|h₁^2 - α_r^2 h₂^2|`
        have hdiff_bd : |(h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2| ≤
            1152 * (4 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * ((Q_bad : ℝ) ^ 2) * |(gCross z₁ z₂ : ℝ)| * (D₁ : ℝ) /
              ((Λ.g : ℝ) ^ 2 * B ^ 2) := by
          have hfac : |(h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2| =
              |(h.1 : ℝ) + α_r * (h.2 : ℝ)| * |(h.1 : ℝ) - α_r * (h.2 : ℝ)| := by
            rw [← abs_mul]; congr 1; ring
          have hplus : |(h.1 : ℝ) + α_r * (h.2 : ℝ)| ≤
              32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / ((Λ.g : ℝ) * B) := by
            calc |(h.1 : ℝ) + α_r * (h.2 : ℝ)| ≤ (2 : ℝ) ^ j * (Λ.a₂₂ : ℝ) / B := h1_lt.le
              _ ≤ (2 : ℝ) ^ j * (32 * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / (Λ.g : ℝ)) / B :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha22_le (by positivity)) hB_pos.le
              _ = 32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / ((Λ.g : ℝ) * B) := by ring
          have hminus : |(h.1 : ℝ) - α_r * (h.2 : ℝ)| ≤
              36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
            have htri : |(h.1 : ℝ) - α_r * (h.2 : ℝ)| ≤ |(h.1 : ℝ) + α_r * (h.2 : ℝ)| + 2 * α_r * |(h.2 : ℝ)| := by
              have h1 : (h.1 : ℝ) - α_r * (h.2 : ℝ) = ((h.1 : ℝ) + α_r * (h.2 : ℝ)) - 2 * α_r * (h.2 : ℝ) := by ring
              calc |(h.1 : ℝ) - α_r * (h.2 : ℝ)| ≤ |(h.1 : ℝ) + α_r * (h.2 : ℝ)| + |2 * α_r * (h.2 : ℝ)| := by
                    rw [h1]; exact abs_sub _ _
                _ = |(h.1 : ℝ) + α_r * (h.2 : ℝ)| + 2 * α_r * |(h.2 : ℝ)| := by
                    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hα_nn)]
            have hp1 : |(h.1 : ℝ) + α_r * (h.2 : ℝ)| ≤
                32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
              refine hplus.trans (div_le_div_of_nonneg_right ?_ (by positivity))
              exact mul_le_mul_of_nonneg_left hΔ_le_D1 (by positivity)
            have hp2 : 2 * α_r * |(h.2 : ℝ)| ≤
                4 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by
              have : 2 * α_r ≤ 4 := by linarith
              calc 2 * α_r * |(h.2 : ℝ)|
                  ≤ 4 * ((2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) :=
                    mul_le_mul this hh2_bd (abs_nonneg _) (by norm_num)
                _ = 4 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
            have h36 : 32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) +
                4 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) =
                36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by ring
            linarith
          rw [hfac]
          calc |(h.1 : ℝ) + α_r * (h.2 : ℝ)| * |(h.1 : ℝ) - α_r * (h.2 : ℝ)|
              ≤ (32 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * |(gCross z₁ z₂ : ℝ)| / ((Λ.g : ℝ) * B)) *
                (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) :=
                mul_le_mul hplus hminus (abs_nonneg _) (by positivity)
            _ = 1152 * ((2 : ℝ) ^ j) ^ 2 * ((4 ^ k : ℝ) ^ 2) * ((Q_bad : ℝ) ^ 2) * |(gCross z₁ z₂ : ℝ)| * (D₁ : ℝ) /
                  ((Λ.g : ℝ) ^ 2 * B ^ 2) := by ring
            _ = 1152 * (4 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * ((Q_bad : ℝ) ^ 2) * |(gCross z₁ z₂ : ℝ)| * (D₁ : ℝ) /
                  ((Λ.g : ℝ) ^ 2 * B ^ 2) := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        -- Bound Term B via `norm_scaled_sub_z_le`!
        have hz_sub : (α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2 ≤
            4 * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ) := by
          have hz1p : 0 < z₁.norm := by omega
          have hz2p : 0 < z₂.norm := by omega
          have hns := norm_scaled_sub_z_le hz1p hz2p hdot
          rw [← hα_sq] at hns
          have hz1_ge : (D₁ : ℝ) / 2 ≤ (z₁.norm : ℝ) := by
            have h1 : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁_lo
            have h2 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
            linarith
          calc _ ≤ 2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ) := hns
            _ ≤ 2 * (gCross z₁ z₂ : ℝ) ^ 2 / ((D₁ : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hz1_ge
            _ = 4 * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ) := by ring
        -- Combine Term A and Term B and divide by `Δ^2`!
        have htermA : 2 * ((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) ^ 2 * (z₁.norm : ℝ) ≤
            2 * (1152 ^ 2) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) * (gCross z₁ z₂ : ℝ) ^ 2 *
              (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2
          rw [sq_abs] at hsq
          have h4sq : ((4 : ℝ) ^ j) ^ 2 = (16 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
          have hz1_le : (z₁.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₁_hi
          calc 2 * ((h.1 : ℝ) ^ 2 - α_r ^ 2 * (h.2 : ℝ) ^ 2) ^ 2 * (z₁.norm : ℝ)
              ≤ 2 * (1152 * (4 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * ((Q_bad : ℝ) ^ 2) * |(gCross z₁ z₂ : ℝ)| * (D₁ : ℝ) /
                  ((Λ.g : ℝ) ^ 2 * B ^ 2)) ^ 2 * (D₁ : ℝ) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hz1_le (by exact_mod_cast gnorm_nonneg z₁) (by positivity)
            _ = 2 * (1152 ^ 2) * ((4 : ℝ) ^ j) ^ 2 * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) *
                  |(gCross z₁ z₂ : ℝ)| ^ 2 * (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by ring
            _ = 2 * (1152 ^ 2) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) * (gCross z₁ z₂ : ℝ) ^ 2 *
                  (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by rw [h4sq, sq_abs]
        have htermB : 2 * (h.2 : ℝ) ^ 4 * ((α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2) ≤
            8 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) * (gCross z₁ z₂ : ℝ) ^ 2 *
              (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by
          have hpow4 := pow_le_pow_left₀ (abs_nonneg _) hh2_bd 4
          have habs4 : |(h.2 : ℝ)| ^ 4 = (h.2 : ℝ) ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          rw [habs4] at hpow4
          have h2p4 : ((2 : ℝ) ^ j) ^ 4 = (16 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 4, pow_mul]; norm_num
          calc 2 * (h.2 : ℝ) ^ 4 * ((α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2)
              ≤ 2 * ((2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) ^ 4 *
                  (4 * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow4 (by norm_num)) hz_sub (by positivity) (by positivity)
            _ = 8 * ((2 : ℝ) ^ j) ^ 4 * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) * (gCross z₁ z₂ : ℝ) ^ 2 *
                  (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by field_simp [hD₁R.ne', hgR.ne', hB_pos.ne']; ring
            _ = 8 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) * (gCross z₁ z₂ : ℝ) ^ 2 *
                  (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by rw [h2p4]
        have hΔ2_pos : 0 < (gCross z₁ z₂ : ℝ) ^ 2 := by rw [← sq_abs]; positivity
        have hc_mul_R : (c_mul : ℝ) = 8 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (Λ.E : ℝ) * (Λ.g : ℝ) ^ 2 := by
          dsimp only [c_mul]; push_cast; ring
        refine le_of_mul_le_mul_left ?_ hΔ2_pos
        rw [hΔ2_norm, mul_comm ((gCross z₁ z₂ : ℝ) ^ 2)]
        calc (c_mul : ℝ) ^ 2 * (((h.1 : ℝ) ^ 2 * (z₁.re : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.re : ℝ)) ^ 2 +
              ((h.1 : ℝ) ^ 2 * (z₁.im : ℝ) - (h.2 : ℝ) ^ 2 * (z₂.im : ℝ)) ^ 2)
            ≤ (c_mul : ℝ) ^ 2 * ((2 * (1152 ^ 2) + 8) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) *
                (gCross z₁ z₂ : ℝ) ^ 2 * (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4)) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hsum_eq : 2 * (1152 ^ 2) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) *
                    (gCross z₁ z₂ : ℝ) ^ 2 * (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) +
                  8 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) *
                    (gCross z₁ z₂ : ℝ) ^ 2 * (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) =
                  (2 * (1152 ^ 2) + 8) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 4) * ((Q_bad : ℝ) ^ 4) *
                    (gCross z₁ z₂ : ℝ) ^ 2 * (D₁ : ℝ) ^ 3 / ((Λ.g : ℝ) ^ 4 * B ^ 4) := by ring
              linarith [hsplit, htermA, htermB, hsum_eq]
          _ = 4 * (2 * (1152 ^ 2) + 8) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((Λ.E : ℝ) ^ 2) *
                ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) * (gCross z₁ z₂ : ℝ) ^ 2 := by
              rw [hc_mul_R, hB4]
              have h4k_ne : (4 ^ k : ℝ) ≠ 0 := pow_ne_zero k (by norm_num)
              field_simp [hgR.ne', hM₁R.ne', hD₁R.ne', h4k_ne]; ring
          _ ≤ 10 ^ 9 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((Λ.E : ℝ) ^ 2) *
                ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) * (gCross z₁ z₂ : ℝ) ^ 2 := by
              have hnn : 0 ≤ (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((Λ.E : ℝ) ^ 2) *
                  ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) * (gCross z₁ z₂ : ℝ) ^ 2 := by positivity
              have hconst : (4 * (2 * (1152 ^ 2) + 8) : ℝ) ≤ 10 ^ 9 := by norm_num
              have hmul := mul_le_mul_of_nonneg_right hconst hnn
              simpa only [mul_assoc] using hmul
      have hfloor_lt : 10 ^ 9 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((Λ.E : ℝ) ^ 2) *
          ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) < (R_w j : ℝ) := by
        dsimp only [R_w]; push_cast; exact Nat.lt_floor_add_one _
      have hw'_lt : (w'.norm : ℝ) < (R_w j : ℝ) := lt_of_le_of_lt hw'_R hfloor_lt
      have hw'_ltZ : w'.norm < (R_w j : ℤ) := by exact_mod_cast hw'_lt
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hnat_le_Hu h.1 hh1_bd, hnat_le_Hu h.2 hh2_bd36⟩,
      hh_ne0, w', mem_gDisk_of_norm_le hw'_norm, hw'_ne0, him_z2, him_z1⟩
  -- Step 3: Bound the dual `tsum` by the dyadic shell `tsum` over `j : ℕ`!
  let pref : ℝ := (32768 * C_f8 / (η ^ 8 * δ_ang ^ 137)) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) / (Λ.E : ℝ)
  have hpref_nn : 0 ≤ pref := by positivity
  -- Summability of the RHS `j`-series (since `shellCount j ≤ (2 H_u j + 1)^2 ≤ C * 4^j`, so `(1/256)^j * shellCount j ≤ C * (1/64)^j`)
  have hsumm_rhs : Summable (fun j : ℕ => pref * ((1 / 256 : ℝ) ^ j * (shellCount j : ℝ))) := by
    let C_hu : ℝ := 36 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) + 1
    have hcard_bd : ∀ j : ℕ, (shellCount j : ℝ) ≤ 9 * C_hu ^ 2 * (4 : ℝ) ^ j := by
      intro j
      have h1 : shellCount j ≤ (2 * H_u j + 1) ^ 2 := by
        dsimp only [shellCount]
        have hsub := Finset.card_filter_le
          (Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ) ×ˢ Finset.Icc (-(H_u j : ℤ)) (H_u j : ℤ))
          (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧ ∃ w' ∈ gDisk (R_w j), w' ≠ 0 ∧
            (w' * star z₂).im = -(c_mul : ℤ) * hh.1 ^ 2 ∧ (w' * star z₁).im = -(c_mul : ℤ) * hh.2 ^ 2)
        rw [Finset.card_product, Int.card_Icc, ← sq] at hsub
        have heq : ((H_u j : ℤ) + 1 - -(H_u j : ℤ)).toNat = 2 * H_u j + 1 := by omega
        rwa [heq] at hsub
      have hHu_le : (H_u j : ℝ) ≤ C_hu * (2 : ℝ) ^ j := by
        have hfl : (H_u j : ℝ) ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) :=
          Nat.floor_le (by positivity)
        have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        dsimp only [C_hu]
        have : 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) =
            (36 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) * (2 : ℝ) ^ j := by ring
        linarith
      have h2H1 : (2 * (H_u j : ℝ) + 1) ≤ 3 * C_hu * (2 : ℝ) ^ j := by
        have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hC1 : (1 : ℝ) ≤ C_hu := by
          dsimp only [C_hu]
          have hnn : 0 ≤ 36 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by positivity
          linarith
        have h1le : (1 : ℝ) ≤ C_hu * (2 : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hC1 h2j1
        linarith
      calc (shellCount j : ℝ) ≤ ((2 * H_u j + 1) ^ 2 : ℕ) := by exact_mod_cast h1
        _ = (2 * (H_u j : ℝ) + 1) ^ 2 := by push_cast; ring
        _ ≤ (3 * C_hu * (2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) h2H1 2
        _ = 9 * C_hu ^ 2 * ((2 : ℝ) ^ j) ^ 2 := by ring
        _ = 9 * C_hu ^ 2 * (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have hgeom : Summable (fun j : ℕ => (pref * (9 * C_hu ^ 2)) * (1 / 64 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg hpref_nn (mul_nonneg (pow_nonneg (by norm_num) j) (Nat.cast_nonneg _))) (fun j => ?_) hgeom
    calc pref * ((1 / 256 : ℝ) ^ j * (shellCount j : ℝ))
        ≤ pref * ((1 / 256 : ℝ) ^ j * (9 * C_hu ^ 2 * (4 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcard_bd j) (by positivity)) hpref_nn
      _ = (pref * (9 * C_hu ^ 2)) * ((1 / 256 : ℝ) * 4) ^ j := by rw [mul_pow]; ring
      _ = (pref * (9 * C_hu ^ 2)) * (1 / 64 : ℝ) ^ j := by norm_num
  -- Bound every finite subset `F : Finset (ℤ × ℤ)` by the RHS `tsum`!
  let termM (m : ℤ × ℤ) : ℝ :=
    if m = (0, 0) then 0 else
      (1 / (Λ.det : ℝ)) * ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        (Complex.ofReal (((((Λ.q : ℤ) * m.1 - Λ.μ * m.2 : ℤ) : ℝ) / (Λ.a₂₂ : ℝ))) * (x : ℂ) +
         Complex.ofReal ((m.2 : ℝ) / (Λ.a₂₂ : ℝ)) * (y : ℂ)))‖
  have hterm_nn : ∀ m, 0 ≤ termM m := fun m => by dsimp only [termM]; split_ifs <;> positivity
  have hfin_le : ∀ F : Finset (ℤ × ℤ), (∑ m ∈ F, termM m) ≤
      ∑' j : ℕ, pref * ((1 / 256 : ℝ) ^ j * (shellCount j : ℝ)) := by
    intro F
    -- Assign each `m ∈ F` its shell index `jOf m := Nat.find (exists_pow_gt A_fn (toH m))`
    have hex_j : ∀ m : ℤ × ℤ, ∃ j : ℕ, A_fn (toH m) < (2 : ℝ) ^ j := fun m => by
      obtain ⟨j, hj⟩ := exists_nat_gt (A_fn (toH m))
      refine ⟨j, lt_of_lt_of_le hj ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    let jOf (m : ℤ × ℤ) : ℕ := Nat.find (hex_j m)
    let J : ℕ := F.sup jOf + 1
    have hj_lt : ∀ m ∈ F, jOf m < J := fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := jOf) hm)
    have hpart : (∑ m ∈ F, termM m) =
        ∑ j ∈ Finset.range J, ∑ m ∈ F.filter (fun m => jOf m = j), termM m := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext m; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hm => ⟨jOf m, hj_lt m hm, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
      · intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]
        intro m hi hj; exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [hpart]
    have hshell_le : ∀ j ∈ Finset.range J,
        (∑ m ∈ F.filter (fun m => jOf m = j), termM m) ≤ pref * ((1 / 256 : ℝ) ^ j * (shellCount j : ℝ)) := by
      intro j _
      -- Each `m ∈ F` with `jOf m = j` and `m ≠ (0, 0)` has `termM m ≤ pref * (1/256)^j` and maps injectively into the counted shell!
      have hterm_pt : ∀ m ∈ F.filter (fun m => jOf m = j),
          termM m ≤ if m = (0, 0) then 0 else pref * (1 / 256 : ℝ) ^ j := by
        intro m hm
        have hjm : jOf m = j := (Finset.mem_filter.mp hm).2
        dsimp only [termM]
        split_ifs with hm0
        · exact le_rfl
        · have hdec := hdecay (k := k) hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot
            (((toH m).1 : ℝ) / (Λ.a₂₂ : ℝ)) (((toH m).2 : ℝ) / (Λ.a₂₂ : ℝ))
          have hdec' : ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              (Complex.ofReal (((((Λ.q : ℤ) * m.1 - Λ.μ * m.2 : ℤ) : ℝ) / (Λ.a₂₂ : ℝ))) * (x : ℂ) +
               Complex.ofReal ((m.2 : ℝ) / (Λ.a₂₂ : ℝ)) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W / (1 + A_fn (toH m)) ^ 8 := by
            dsimp only [Φ, A_fn, toH] at hdec ⊢
            cases isHi
            · exact hdec.1
            · exact hdec.2
          have h1A_ge : (2 : ℝ) ^ j / 2 ≤ 1 + A_fn (toH m) := by
            by_cases hj0 : j = 0
            · subst hj0; norm_num
              have : 0 ≤ A_fn (toH m) := le_trans (by positivity) (le_max_right _ _)
              linarith
            · have hprev : ¬ A_fn (toH m) < (2 : ℝ) ^ (j - 1) :=
                Nat.find_min (hex_j m) (by change j - 1 < jOf m; omega)
              push Not at hprev
              have h2eq : (2 : ℝ) ^ j / 2 = (2 : ℝ) ^ (j - 1) := by
                have hjeq : (j - 1) + 1 = j := by omega
                calc (2 : ℝ) ^ j / 2 = (2 : ℝ) ^ ((j - 1) + 1) / 2 := by rw [hjeq]
                  _ = (2 : ℝ) ^ (j - 1) * 2 / 2 := by rw [pow_succ]
                  _ = (2 : ℝ) ^ (j - 1) := by ring
              linarith
          have hpow8 : (1 / (1 + A_fn (toH m)) ^ 8) ≤ 256 * (1 / 256 : ℝ) ^ j := by
            have h1 : ((2 : ℝ) ^ j / 2) ^ 8 ≤ (1 + A_fn (toH m)) ^ 8 :=
              pow_le_pow_left₀ (by positivity) h1A_ge 8
            have h2 : 1 / (1 + A_fn (toH m)) ^ 8 ≤ 1 / ((2 : ℝ) ^ j / 2) ^ 8 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) h1
            have h3 : 1 / ((2 : ℝ) ^ j / 2) ^ 8 = 256 * (1 / 256 : ℝ) ^ j := by
              rw [div_pow, one_div_pow, one_div_div, show (2 : ℝ) ^ 8 = 256 by norm_num,
                  ← pow_mul, mul_comm j 8, pow_mul, show (2 : ℝ) ^ 8 = 256 by norm_num]
              ring
            linarith
          calc (1 / (Λ.det : ℝ)) * ‖_‖
              ≤ (1 / (Λ.det : ℝ)) * ((C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W / (1 + A_fn (toH m)) ^ 8) :=
                mul_le_mul_of_nonneg_left hdec' (by positivity)
            _ = (C_f8 / (η ^ 8 * δ_ang ^ 136)) * (B * W / (Λ.det : ℝ)) * (1 / (1 + A_fn (toH m)) ^ 8) := by ring
            _ ≤ (C_f8 / (η ^ 8 * δ_ang ^ 136)) *
                  ((128 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) / (Λ.E : ℝ)) *
                  (256 * (1 / 256 : ℝ) ^ j) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hBW_det (by positivity)) hpow8 (by positivity) (by positivity)
            _ = pref * (1 / 256 : ℝ) ^ j := by
                dsimp only [pref]
                rw [show (137 : ℕ) = 136 + 1 by rfl, pow_succ]; ring
      have hcard_inj : ((F.filter (fun m => jOf m = j)).filter (fun m => m ≠ (0, 0))).card ≤ shellCount j := by
        refine Finset.card_le_card_of_injOn toH ?_ (fun _ _ _ _ h => htoH_inj h)
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm1, hm0⟩
        have hjm : jOf m = j := (Finset.mem_filter.mp hm1).2
        have hAlt : A_fn (toH m) < (2 : ℝ) ^ j := by rw [← hjm]; exact Nat.find_spec (hex_j m)
        exact hshell_mem m j hm0 hAlt
      calc (∑ m ∈ F.filter (fun m => jOf m = j), termM m)
          ≤ ∑ m ∈ F.filter (fun m => jOf m = j), (if m = (0, 0) then 0 else pref * (1 / 256 : ℝ) ^ j) :=
            Finset.sum_le_sum hterm_pt
        _ = ∑ _m ∈ (F.filter (fun m => jOf m = j)).filter (fun m => m ≠ (0, 0)), (pref * (1 / 256 : ℝ) ^ j) := by
            symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => by by_cases hm : m = (0, 0) <;> simp [hm]
        _ = (((F.filter (fun m => jOf m = j)).filter (fun m => m ≠ (0, 0))).card : ℝ) * (pref * (1 / 256 : ℝ) ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (shellCount j : ℝ) * (pref * (1 / 256 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inj) (mul_nonneg hpref_nn (pow_nonneg (by norm_num) j))
        _ = pref * ((1 / 256 : ℝ) ^ j * (shellCount j : ℝ)) := by ring
    exact (Finset.sum_le_sum hshell_le).trans
      (hsumm_rhs.sum_le_tsum (Finset.range J) fun j _ => mul_nonneg hpref_nn (mul_nonneg (pow_nonneg (by norm_num) j) (Nat.cast_nonneg _)))
  have htsum_eq : (1 / (Λ.det : ℝ)) * (∑' m : ℤ × ℤ, if m = (0, 0) then (0 : ℝ) else
        ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          (Complex.ofReal (((((Λ.q : ℤ) * m.1 - Λ.μ * m.2 : ℤ) : ℝ) / (Λ.a₂₂ : ℝ))) * (x : ℂ) +
           Complex.ofReal ((m.2 : ℝ) / (Λ.a₂₂ : ℝ)) * (y : ℂ)))‖) = ∑' m : ℤ × ℤ, termM m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => by dsimp only [termM]; split_ifs <;> ring
  rw [htsum_eq] at hpois'
  have hsumm_M : Summable termM :=
    summable_of_sum_le hterm_nn hfin_le
  exact hpois'.trans (hsumm_M.tsum_le_of_sum_le hfin_le)


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
