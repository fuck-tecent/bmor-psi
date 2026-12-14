import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionRadFI

/-!
# Type II Dispersion: Diagonal and Small-Cross Reduction (FI 1998)
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 4: Lattice-Line Pair Counts and Small-Cross / Diagonal Pointwise Bounds -/

/-- For any `c : ℤ` and dyadic box `1 ≤ D₀ ≤ D₁ ≤ 2 * D₀`, the number of pairs
`(z₁, z₂) ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁` with `gCross z₁ z₂ = c` is at most `90 * D₁`. -/
lemma card_gCross_eq_le {D₀ D₁ : ℕ} (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (c : ℤ) :
    (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = c)).card : ℝ) ≤
      90 * (D₁ : ℝ) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD₀₁
  have hcard_box : ((gBoxAll D₀ D₁).card : ℝ) ≤ 9 * (D₁ : ℝ) := by
    have hsub : gBoxAll D₀ D₁ ⊆ gDisk D₁ := fun z hz =>
      mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp hz).2.2.2
    have hdisk : (gDisk D₁).card ≤ 9 * D₁ := by
      unfold gDisk
      have h1 : (Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ)).card = 2 * Nat.sqrt D₁ + 1 := by
        rw [Int.card_Icc]; omega
      calc ((Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ) ×ˢ
              Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ)).image _).card
          ≤ (Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ) ×ˢ
              Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ)).card := Finset.card_image_le
        _ = (2 * Nat.sqrt D₁ + 1) * (2 * Nat.sqrt D₁ + 1) := by rw [Finset.card_product, h1]
        _ ≤ (3 * Nat.sqrt D₁) * (3 * Nat.sqrt D₁) := by
            have hsq1 : 1 ≤ Nat.sqrt D₁ := Nat.le_sqrt.mpr (by simpa using hD₁)
            exact Nat.mul_le_mul (by omega) (by omega)
        _ = 9 * (Nat.sqrt D₁ * Nat.sqrt D₁) := by ring
        _ ≤ 9 * D₁ := Nat.mul_le_mul_left 9 (Nat.sqrt_le D₁)
    exact_mod_cast (Finset.card_le_card hsub).trans hdisk
  have hfiber : ∀ z₁ ∈ gBoxAll D₀ D₁,
      (((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)).card : ℝ) ≤ 10 := by
    intro z₁ hz₁
    have hprim : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
    have hnorm_ge : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
    have hz1_ne : z₁ ≠ 0 := by
      intro h0; subst h0; simp [Zsqrtd.norm] at hnorm_ge; omega
    have hsub : (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c) ⊆
        (gDisk D₁).filter (fun z₂ => (z₁ * star z₂).im = -c) := by
      intro z₂ hz₂
      rcases Finset.mem_filter.mp hz₂ with ⟨hz2_mem, hcross⟩
      rw [Finset.mem_filter]
      refine ⟨mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp hz2_mem).2.2.2, ?_⟩
      rw [← hcross, gmul_im]; unfold gCross
      change z₁.re * (-z₂.im) + z₁.im * z₂.re = -(z₁.re * z₂.im - z₁.im * z₂.re); ring
    have hline := (card_line_solutions_in_gDisk_le hz1_ne (-c) hD₁).2
    have hgcd1 : Int.gcd z₁.re z₁.im = 1 := hprim
    rw [hgcd1, Nat.cast_one, mul_one] at hline
    have hratio : Real.sqrt (D₁ : ℝ) / Real.sqrt (z₁.norm : ℝ) ≤ Real.sqrt 2 := by
      have h1 : (D₁ : ℝ) ≤ 2 * (z₁.norm : ℝ) := by
        have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
        have hnR : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hnorm_ge
        linarith
      have hzn_pos : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z₁.norm)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hzn_pos), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt h1
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc (((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)).card : ℝ)
        ≤ (((gDisk D₁).filter (fun z₂ => (z₁ * star z₂).im = -c)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ 6 * Real.sqrt (D₁ : ℝ) / Real.sqrt (z₁.norm : ℝ) + 1 := hline
      _ = 6 * (Real.sqrt (D₁ : ℝ) / Real.sqrt (z₁.norm : ℝ)) + 1 := by ring
      _ ≤ 6 * (3 / 2) + 1 := by linarith
      _ = 10 := by norm_num
  have hsum_eq : ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 = c)).card =
      ∑ z₁ ∈ gBoxAll D₀ D₁, ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro z₁ _
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  rw [hsum_eq, Nat.cast_sum]
  calc ∑ z₁ ∈ gBoxAll D₀ D₁, (((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)).card : ℝ)
      ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, (10 : ℝ) := Finset.sum_le_sum hfiber
    _ = ((gBoxAll D₀ D₁).card : ℝ) * 10 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (D₁ : ℝ)) * 10 := by gcongr
    _ = 90 * (D₁ : ℝ) := by ring

/-- Pointwise bound on `radPairS0` for any `(z₁, z₂) ∈ (gBoxAll D₀ D₁)^2`. -/
lemma radPairS0_le_pointwise {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hδ : 0 < δ_ang) (hD₀ : 1 ≤ D₀) (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    radPairS0 k δ_ang M₀ M₁ z₁ z₂ ≤
      288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
  unfold radPairS0
  have hM0h : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
    have : M₀ ≤ 4 * (M₀ / 2) := by omega
    have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hterm : ∀ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
        (if IsCompPairK k δ_ang w z₁ ∧ IsCompPairK k δ_ang w z₂ then
          (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) else 0) ≤
      (16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := by
    intro w hw
    have hwn : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm := (mem_gBoxPrimary_iff.mp hw).2.2.2.1
    have hz1n : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
    have hz2n : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
    have hwnR : (M₁ : ℝ) / 8 ≤ (w.norm : ℝ) := by
      have h1 : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hwn
      rw [Int.cast_natCast] at h1
      have h2 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
      linarith
    split_ifs with h
    · have him1 : δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ) := h.1.2.1
      have him2 : δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ) := h.2.2.1
      have hnorm1 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₁).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have hD0R : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz1n
        nlinarith [show (0 : ℝ) ≤ (D₀ : ℝ) by positivity, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
      have hnorm2 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₂).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have hD0R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz2n
        nlinarith [show (0 : ℝ) ≤ (D₀ : ℝ) by positivity, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
      have hlo1 : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) ≤ ((w * z₁).im : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm1) hδ.le) him1
      have hlo2 : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) ≤ ((w * z₂).im : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm2) hδ.le) him2
      have hlo_pos : 0 < δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) := by
        have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
        have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
        positivity
      have hprod_ge : (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8)) ^ 2 ≤
          ((w * z₁).im : ℝ) * ((w * z₂).im : ℝ) := by
        rw [sq]; exact mul_le_mul hlo1 hlo2 hlo_pos.le (le_trans hlo_pos.le hlo1)
      have hsqrt_ge : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) ≤
          Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) := by
        calc δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8)
            = Real.sqrt ((δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8)) ^ 2) :=
              (Real.sqrt_sq hlo_pos.le).symm
          _ ≤ Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) := Real.sqrt_le_sqrt hprod_ge
      have h8 : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) := by
        rw [Real.sqrt_div (by positivity)]
        have hsq8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsq8
      have hdenom_ge : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤
          Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) := by
        calc δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4
            = δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) := by ring
          _ ≤ δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) := mul_le_mul_of_nonneg_left h8 hδ.le
          _ ≤ Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) := hsqrt_ge
      have hfrac : (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) ≤
          (16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := by
        have hdp : 0 < δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 := by
          have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
          have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
          positivity
        calc (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
            ≤ (4 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) :=
              div_le_div_of_nonneg_left (by positivity) hdp hdenom_ge
          _ = (16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := by ring
      calc radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
            ((4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)))
          ≤ 1 * ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) :=
            mul_le_mul (radBump_le_one _ _ _) hfrac (by positivity) (by norm_num)
        _ = (16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := one_mul _
    · rw [mul_zero]; positivity
  have hcard_w : ((gBoxPrimary (M₀ / 2) (2 * M₁)).card : ℝ) ≤ 18 * (M₁ : ℝ) := by
    have hle := card_gBoxPrimary_le (M₀ := M₀ / 2) (M₁ := 2 * M₁) (by omega)
    have hR : ((gBoxPrimary (M₀ / 2) (2 * M₁)).card : ℝ) ≤ ((9 * (2 * M₁) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hR; linarith
  have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  calc (∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
          radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
            (if IsCompPairK k δ_ang w z₁ ∧ IsCompPairK k δ_ang w z₂ then
              (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) else 0))
      ≤ ∑ _w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
          ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = ((gBoxPrimary (M₀ / 2) (2 * M₁)).card : ℝ) *
          ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (18 * (M₁ : ℝ)) * ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) := by gcongr
    _ = 288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
        rw [Real.sqrt_mul hM1p.le, Real.sqrt_div hM1p.le]
        have hsqM : Real.sqrt (M₁ : ℝ) * Real.sqrt (M₁ : ℝ) = (M₁ : ℝ) := Real.mul_self_sqrt hM1p.le
        field_simp [hδ.ne', (Real.sqrt_pos.mpr hM1p).ne', (Real.sqrt_pos.mpr hD0p).ne']
        nlinarith [hsqM]

/-- Count of `w ∈ gBoxPrimary (M₀ / 2) (2 * M₁)` satisfying `IsFIPairK k δ_ang w z₁`
for a fixed `z₁ ∈ gBoxAll D₀ D₁`: at most `30 * (2 * M₁ * D₁)^(1/4) * (√(M₁ / D₀) + 1)`. -/
lemma card_w_isFIPairK_le {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₁ : 1 ≤ M₁)
    {z₁ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) :
    (((gBoxPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairK k δ_ang w z₁)).card : ℝ) ≤
      24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
  set B : ℕ := ⌊((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4))⌋₊
  have hprim : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
  have hz1_lo : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
  have hz1_hi : z₁.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₁).2.2.2
  have hz1_ne : z₁ ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hz1_lo; omega
  have hstar_ne : star z₁ ≠ 0 := by
    intro h0; apply hz1_ne; ext
    · simpa using congrArg Zsqrtd.re h0
    · have := congrArg Zsqrtd.im h0; simp at this; exact this
  -- Every `w` with `IsFIPairK k δ_ang w z₁` has `(w * z₁).im = 4^k * b₀^2` with `1 ≤ b₀ ≤ B`!
  have hmaps : ∀ w ∈ (gBoxPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairK k δ_ang w z₁),
      Nat.sqrt (((w * z₁).im / (4 ^ k : ℤ)).toNat) ∈ Finset.Icc 1 B := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwM, hfi⟩
    rcases hfi with ⟨hfi0, _, b₀, hb₀_odd, him⟩
    have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
    have hdiv : (w * z₁).im / (4 ^ k : ℤ) = (b₀ : ℤ) ^ 2 := by
      rw [him, Int.mul_ediv_cancel_left _ h4pos.ne']
    have hsqrt_eq : Nat.sqrt (((w * z₁).im / (4 ^ k : ℤ)).toNat) = b₀ := by
      rw [hdiv]
      have : ((b₀ : ℤ) ^ 2).toNat = b₀ * b₀ := by
        have h1 : (b₀ : ℤ) ^ 2 = ((b₀ * b₀ : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact Int.toNat_natCast (b₀ * b₀)
      rw [this, Nat.sqrt_eq]
    rw [hsqrt_eq, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rcases hb₀_odd with ⟨t, rfl⟩; omega
    · -- `b₀^4 ≤ (4^k * b₀^2)^2 = (w*z₁).im^2 ≤ (w*z₁).norm = w.norm * z₁.norm ≤ 2 * M₁ * D₁`!
      have hwn_hi : w.norm ≤ ((2 * M₁ : ℕ) : ℤ) := (mem_gBoxPrimary_iff.mp hwM).2.2.2.2
      have hwn_nn : 0 ≤ w.norm := gnorm_nonneg w
      have hb4_le : ((b₀ : ℝ) ^ 4) ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by
        have h1 : ((b₀ : ℤ) ^ 2) ^ 2 ≤ (w * z₁).im ^ 2 := by
          have h4ge1 : (1 : ℤ) ≤ (4 ^ k : ℤ) := by exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
          have hle : (b₀ : ℤ) ^ 2 ≤ (w * z₁).im := by rw [him]; nlinarith [sq_nonneg (b₀ : ℤ)]
          nlinarith [sq_nonneg (b₀ : ℤ)]
        have h2 : (w * z₁).im ^ 2 ≤ (w * z₁).norm := by
          rw [gnorm_eq]; linarith [sq_nonneg (w * z₁).re]
        have h3 : (w * z₁).norm ≤ ((2 * M₁ : ℕ) : ℤ) * (D₁ : ℤ) := by
          rw [Zsqrtd.norm_mul]
          exact mul_le_mul hwn_hi hz1_hi (by omega) (by positivity)
        have h4 : ((b₀ : ℤ) ^ 4) ≤ ((2 * M₁ : ℕ) : ℤ) * (D₁ : ℤ) := by
          have : (b₀ : ℤ) ^ 4 = ((b₀ : ℤ) ^ 2) ^ 2 := by ring
          linarith
        exact_mod_cast (by push_cast at h4 ⊢; exact h4 : ((b₀ : ℤ) ^ 4 : ℤ) ≤ 2 * (M₁ : ℤ) * (D₁ : ℤ))
      apply Nat.le_floor
      have hMD_nn : 0 ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by positivity
      calc (b₀ : ℝ) = ((b₀ : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast (b₀ : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hb4_le (by norm_num)
  -- For each `b₀ ∈ Icc 1 B`, at most `12 * √(M₁ / D₀) + 1` values of `w`!
  have hfiber : ∀ b₀ ∈ Finset.Icc 1 B,
      ((((gBoxPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairK k δ_ang w z₁)).filter
        (fun w => Nat.sqrt (((w * z₁).im / (4 ^ k : ℤ)).toNat) = b₀)).card : ℝ) ≤
      12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
    intro b₀ _
    have hsub : ((gBoxPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairK k δ_ang w z₁)).filter
        (fun w => Nat.sqrt (((w * z₁).im / (4 ^ k : ℤ)).toNat) = b₀) ⊆
        (gDisk (2 * M₁)).filter (fun w => (star z₁ * star w).im = -((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw1, hsqb⟩
      rcases Finset.mem_filter.mp hw1 with ⟨hwM, hfi⟩
      rcases hfi with ⟨_, _, b', _, him⟩
      have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
      have hb_eq : b' = b₀ := by
        have hdiv : (w * z₁).im / (4 ^ k : ℤ) = (b' : ℤ) ^ 2 := by
          rw [him, Int.mul_ediv_cancel_left _ h4pos.ne']
        rw [hdiv] at hsqb
        have h1 : ((b' : ℤ) ^ 2).toNat = b' * b' := by
          have : (b' : ℤ) ^ 2 = ((b' * b' : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact Int.toNat_natCast (b' * b')
        rw [h1, Nat.sqrt_eq] at hsqb; exact hsqb
      subst hb_eq
      rw [Finset.mem_filter]
      refine ⟨mem_gDisk_of_norm_le (mem_gBoxPrimary_iff.mp hwM).2.2.2.2, ?_⟩
      rw [← him, gmul_im, gmul_im]
      change z₁.re * (-w.im) + (-z₁.im) * w.re = -(w.re * z₁.im + w.im * z₁.re); ring
    have hline := (card_line_solutions_in_gDisk_le hstar_ne (-((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2))
      (by omega : 1 ≤ 2 * M₁)).2
    have hgcd_star : Int.gcd (star z₁).re (star z₁).im = 1 := by
      change Int.gcd z₁.re (-z₁.im) = 1
      rw [Int.gcd_neg]; exact hprim
    have hnorm_star : (star z₁).norm = z₁.norm := by
      rw [gnorm_eq, gnorm_eq]; change z₁.re ^ 2 + (-z₁.im) ^ 2 = z₁.re ^ 2 + z₁.im ^ 2; ring
    rw [hgcd_star, hnorm_star, Nat.cast_one, mul_one] at hline
    have hsq_le : Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ) ≤
        2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
      have hzn_ge : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz1_lo
      have h2m : Real.sqrt ((2 * M₁ : ℕ) : ℝ) ≤ 2 * Real.sqrt (M₁ : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (M₁ : ℝ)]
      rw [Real.sqrt_div (by positivity)]
      calc Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ)
          ≤ (2 * Real.sqrt (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ) :=
            div_le_div₀ (by positivity) h2m (Real.sqrt_pos.mpr hD0p) (Real.sqrt_le_sqrt hzn_ge)
        _ = 2 * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by ring
    calc _ ≤ (((gDisk (2 * M₁)).filter (fun w => (star z₁ * star w).im = -((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ 6 * Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ) + 1 := hline
      _ = 6 * (Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ)) + 1 := by ring
      _ ≤ 6 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) + 1 := by linarith
      _ ≤ 12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by linarith
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart, Nat.cast_sum]
  have hB_le : (B : ℝ) ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (by positivity)
  calc ∑ b₀ ∈ Finset.Icc 1 B, _
      ≤ ∑ _b₀ ∈ Finset.Icc 1 B, (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) :=
        Finset.sum_le_sum hfiber
    _ = ((Finset.Icc 1 B).card : ℝ) * (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (B : ℝ) * (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by simp
    _ ≤ ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by gcongr
    _ ≤ 24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
        nlinarith [show (0 : ℝ) ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) by positivity,
          Real.sqrt_nonneg ((M₁ : ℝ) / (D₀ : ℝ))]

/-- Pointwise bound on `radPairS2` for any `(z₁, z₂)` (used for `Δ = 0` diagonal). -/
lemma radPairS2_le_trivial {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₁ : 1 ≤ M₁)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) :
    radPairS2 k δ_ang M₀ M₁ z₁ z₂ ≤
      24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
  unfold radPairS2
  have hle : (∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
        (if IsFIPairK k δ_ang w z₁ ∧ IsFIPairK k δ_ang w z₂ then 1 else 0)) ≤
      (((gBoxPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairK k δ_ang w z₁)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_le_sum (fun w _ => ?_)
    split_ifs with h1 h2
    · rw [mul_one]; exact radBump_le_one _ _ _
    · exact absurd h1.1 h2
    · norm_num
    · norm_num
  exact hle.trans (card_w_isFIPairK_le hD₀ hD₀₁ hM₁ hz₁)

/-- Pointwise bound on `radPairS1` for any `(z₁, z₂) ∈ (gBoxAll D₀ D₁)^2`. -/
lemma radPairS1_le_pointwise {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hδ : 0 < δ_ang) (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    radPairS1 k δ_ang M₀ M₁ z₁ z₂ ≤
      96 * (2 ^ k : ℝ) / Real.sqrt δ_ang *
        ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
  unfold radPairS1
  have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  have hterm : ∀ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
        (if IsFIPairK k δ_ang w z₁ ∧ IsCompPairK k δ_ang w z₂ then
          (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ) else 0) ≤
      (if IsFIPairK k δ_ang w z₁ then
        (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) else 0) := by
    intro w hw
    by_cases h12 : IsFIPairK k δ_ang w z₁ ∧ IsCompPairK k δ_ang w z₂
    · rw [if_pos h12, if_pos h12.1]
      have hwn : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm := (mem_gBoxPrimary_iff.mp hw).2.2.2.1
      have hz2n : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
      have hwnR : (M₁ : ℝ) / 8 ≤ (w.norm : ℝ) := by
        have h1' : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hwn
        rw [Int.cast_natCast] at h1'
        have h2' : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
        have h3' : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
          have : M₀ ≤ 4 * (M₀ / 2) := by omega
          have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hnorm2 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₂).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have hD0R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz2n
        nlinarith
      have him2 : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) ≤ ((w * z₂).im : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm2) hδ.le) h12.2.2.1
      have hsq_ge : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤
          Real.sqrt ((w * z₂).im : ℝ) := by
        have h8 : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) := by
          rw [Real.sqrt_div (by positivity)]
          have hsq8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsq8
        have hprod_ge : δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) ≤ ((w * z₂).im : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left h8 hδ.le) him2
        have hsq_lhs : Real.sqrt (δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4)) =
            Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2 := by
          have h4r : Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) = ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
          rw [Real.sqrt_mul hδ.le, Real.sqrt_div (Real.sqrt_nonneg _),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              h4r]
          ring
        rw [← hsq_lhs]
        exact Real.sqrt_le_sqrt hprod_ge
      have hfrac : (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ) ≤
          (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
        have hdp : 0 < Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2 := by positivity
        calc (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
            ≤ (2 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2) :=
              div_le_div_of_nonneg_left (by positivity) hdp hsq_ge
          _ = (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by ring
      calc radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * ((2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ))
          ≤ 1 * ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) :=
            mul_le_mul (radBump_le_one _ _ _) hfrac (by positivity) (by norm_num)
        _ = (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := one_mul _
    · rw [if_neg h12, mul_zero]; split_ifs <;> positivity
  calc (∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁), _)
      ≤ ∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
          (if IsFIPairK k δ_ang w z₁ then
            (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) else 0) :=
        Finset.sum_le_sum hterm
    _ = (((gBoxPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairK k δ_ang w z₁)).card : ℝ) *
          ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) *
          ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) := by
        gcongr; exact card_w_isFIPairK_le hD₀ hD₀₁ (by omega) hz₁
    _ = 96 * (2 ^ k : ℝ) / Real.sqrt δ_ang *
          ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
          (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by ring

set_option maxHeartbeats 800000 in
/-- Refined `radPairS2` bound for any non-collinear pair `(z₁, z₂) ∈ (gBoxAll D₀ D₁)^2`
with `c = |gCross z₁ z₂| ≥ 1`, using the geometric `b₂`-band + `card_sq_pair_congr_in_band_le`! -/
lemma radPairS2_le_of_cross_ne_zero {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hδ : 0 < δ_ang) (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁)
    (hcross_ne : gCross z₁ z₂ ≠ 0) :
    let c := (gCross z₁ z₂).natAbs
    radPairS2 k δ_ang M₀ M₁ z₁ z₂ ≤
      6 * ((c.divisors.card : ℝ) ^ 2) *
        (((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
          (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
            ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) +
         (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) := by
  intro c
  have hc_pos : 1 ≤ c := Int.natAbs_pos.mpr hcross_ne
  set c' : ℕ := c / Nat.gcd c (4 ^ k)
  have hc'_pos : 1 ≤ c' := by
    have hgd : Nat.gcd c (4 ^ k) ∣ c := Nat.gcd_dvd_left c (4 ^ k)
    have hmul := Nat.mul_div_cancel' hgd
    by_contra h0
    have hc'0 : c' = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
    have hmul' : Nat.gcd c (4 ^ k) * c' = c := hmul
    rw [hc'0, mul_zero] at hmul'; omega
  have hc'_dvd_c : c' ∣ c := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c (4 ^ k))
  have hc'_ge : (c : ℝ) / (4 ^ k : ℝ) ≤ (c' : ℝ) := by
    have h1 : Nat.gcd c (4 ^ k) ≤ 4 ^ k := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right c (4 ^ k))
    have h2 : c = Nat.gcd c (4 ^ k) * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c (4 ^ k))).symm
    have h3 : c ≤ 4 ^ k * c' := by rw [h2]; exact Nat.mul_le_mul_right c' h1
    rw [div_le_iff₀ (by positivity)]
    have h3R : (c : ℝ) ≤ (4 ^ k : ℝ) * (c' : ℝ) := by exact_mod_cast h3
    linarith
  -- Construct `u : ℤ` with `IsCoprime u c'` such that `c' ∣ (b₂^2 - u * b₁^2)` for every valid `w`!
  have hprim1 : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
  have hprim2 : IsPrimitive z₂ := (mem_gBoxAll_iff.mp hz₂).1
  have hcop1 : IsCoprime z₁.re z₁.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim1
  have hcop2 : IsCoprime z₂.re z₂.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim2
  rcases hcop1 with ⟨r₁, s₁, hrs₁⟩
  rcases hcop2 with ⟨r₂, s₂, hrs₂⟩
  set u : ℤ := r₁ * z₂.re + s₁ * z₂.im
  set u' : ℤ := r₂ * z₁.re + s₂ * z₁.im
  have hcop_u : IsCoprime u (c' : ℤ) := by
    -- `u * u' - 1 = (r₁ s₂ - s₁ r₂) * gCross z₁ z₂` is divisible by `c`, hence by `c'`!
    have hid : u * u' - 1 = (s₁ * r₂ - r₁ * s₂) * gCross z₁ z₂ := by
      dsimp only [u, u', gCross]
      have h1 : (r₁ * z₁.re + s₁ * z₁.im) * (r₂ * z₂.re + s₂ * z₂.im) = 1 := by rw [hrs₁, hrs₂, mul_one]
      linarith [show (r₁ * z₂.re + s₁ * z₂.im) * (r₂ * z₁.re + s₂ * z₁.im) -
          (r₁ * z₁.re + s₁ * z₁.im) * (r₂ * z₂.re + s₂ * z₂.im) =
          (s₁ * r₂ - r₁ * s₂) * (z₁.re * z₂.im - z₁.im * z₂.re) by ring]
    have hc_dvd_cross : (c' : ℤ) ∣ gCross z₁ z₂ := by
      have h1 : (c : ℤ) ∣ gCross z₁ z₂ := Int.natAbs_dvd.mpr dvd_rfl
      exact dvd_trans (by exact_mod_cast hc'_dvd_c) h1
    rcases hc_dvd_cross with ⟨q, hq⟩
    refine ⟨u', -(s₁ * r₂ - r₁ * s₂) * q, ?_⟩
    have : u * u' - 1 = (s₁ * r₂ - r₁ * s₂) * ((c' : ℤ) * q) := by rw [hid, hq]
    linarith
  set B : ℕ := ⌊(2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)⌋₊
  have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  set delta_b2 : ℝ := 8 * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
      ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))
  set L : ℕ := ⌈delta_b2⌉₊ + 2
  -- For each `b₁ : ℕ`, define the center `center(b₁) = √(max 0 (((z₁·z₂)/z₁.norm) * b₁^2))`
  -- and band `[⌊center b₁ - delta_b2 / 2⌋, ⌊center b₁ - delta_b2 / 2⌋ + L]`!
  let dot12 : ℤ := z₁.re * z₂.re + z₁.im * z₂.im
  let a : ℕ → ℤ := fun b₁ =>
    ⌊Real.sqrt (max 0 (((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2)) - delta_b2 / 2⌋ - 1
  -- Map `w ∈ W2 := (gBoxPrimary (M₀/2) (2 M₁)).filter (IsFIPairK ... ∧ IsFIPairK ...)`
  -- injectively to `(b₁, (b₂ : ℤ))` via `gaussian_pair_linear_inversion`!
  set W2 := (gBoxPrimary (M₀ / 2) (2 * M₁)).filter
    (fun w => IsFIPairK k δ_ang w z₁ ∧ IsFIPairK k δ_ang w z₂)
  set PSet := (Finset.Icc 1 B).sigma (fun b₁ =>
    (Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
      (fun b₂ : ℤ => (c' : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2)))
  have hinj : W2.card ≤ PSet.card := by
    let phi : GaussianInt → Σ _ : ℕ, ℤ := fun w =>
      ⟨Nat.sqrt (((w * z₁).im / (4 ^ k : ℤ)).toNat),
       (Nat.sqrt (((w * z₂).im / (4 ^ k : ℤ)).toNat) : ℤ)⟩
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwM, hfi1, hfi2⟩
      rcases hfi1 with ⟨hfi1_0, hang1, b₁, hb1_odd, him1⟩
      rcases hfi2 with ⟨hfi2_0, hang2, b₂, hb2_odd, him2⟩
      have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
      have hsq1 : Nat.sqrt (((w * z₁).im / (4 ^ k : ℤ)).toNat) = b₁ := by
        rw [him1, Int.mul_ediv_cancel_left _ h4pos.ne']
        have : ((b₁ : ℤ) ^ 2).toNat = b₁ * b₁ := by
          have : (b₁ : ℤ) ^ 2 = ((b₁ * b₁ : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact Int.toNat_natCast (b₁ * b₁)
        rw [this, Nat.sqrt_eq]
      have hsq2 : Nat.sqrt (((w * z₂).im / (4 ^ k : ℤ)).toNat) = b₂ := by
        rw [him2, Int.mul_ediv_cancel_left _ h4pos.ne']
        have : ((b₂ : ℤ) ^ 2).toNat = b₂ * b₂ := by
          have : (b₂ : ℤ) ^ 2 = ((b₂ * b₂ : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact Int.toNat_natCast (b₂ * b₂)
        rw [this, Nat.sqrt_eq]
      have hphi_eq : phi w = ⟨b₁, (b₂ : ℤ)⟩ := by
        dsimp only [phi]; rw [hsq1, hsq2]
      rw [Finset.mem_coe, hphi_eq, Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · -- `b₁ ∈ Icc 1 B`
        rw [Finset.mem_Icc]
        refine ⟨hb1_odd.pos, ?_⟩
        have hwn_hi : w.norm ≤ ((2 * M₁ : ℕ) : ℤ) := (mem_gBoxPrimary_iff.mp hwM).2.2.2.2
        have hz1_hi : z₁.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₁).2.2.2
        have hb4_le : ((b₁ : ℝ) ^ 4) ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by
          have h1 : ((b₁ : ℤ) ^ 2) ^ 2 ≤ (w * z₁).im ^ 2 := by
            have h4ge1 : (1 : ℤ) ≤ (4 ^ k : ℤ) := by exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
            have hle : (b₁ : ℤ) ^ 2 ≤ (w * z₁).im := by rw [him1]; nlinarith [sq_nonneg (b₁ : ℤ)]
            nlinarith [sq_nonneg (b₁ : ℤ)]
          have h2 : (w * z₁).im ^ 2 ≤ (w * z₁).norm := by rw [gnorm_eq]; linarith [sq_nonneg (w * z₁).re]
          have h3 : (w * z₁).norm ≤ ((2 * M₁ : ℕ) : ℤ) * (D₁ : ℤ) := by
            rw [Zsqrtd.norm_mul]
            exact mul_le_mul hwn_hi hz1_hi (gnorm_nonneg z₁) (by positivity)
          have h4 : (b₁ : ℤ) ^ 4 ≤ 2 * (M₁ : ℤ) * (D₁ : ℤ) := by
            have : (b₁ : ℤ) ^ 4 = ((b₁ : ℤ) ^ 2) ^ 2 := by ring
            push_cast at h3; linarith
          exact_mod_cast h4
        apply Nat.le_floor
        calc (b₁ : ℝ) = ((b₁ : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast (b₁ : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hb4_le (by norm_num)
      · -- `(b₂ : ℤ) ∈ Icc (a b₁) (a b₁ + L)` and `c' ∣ (b₂^2 - u * b₁^2)`!
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · -- Geometric band: `z₁.norm * Im(w z₂) - dot12 * Im(w z₁) = gCross z₁ z₂ * Re(w z₁)`!
          have hid : z₁.norm * (w * z₂).im - dot12 * (w * z₁).im = gCross z₁ z₂ * (w * z₁).re := by
            dsimp only [dot12, gCross]
            rw [gnorm_eq, gmul_re, gmul_im, gmul_im]; ring
          have hz1_lo : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
          have hz1_pos : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z₁.norm)
          have h4posR : (0 : ℝ) < (4 ^ k : ℝ) := by positivity
          have hdiff_sq : |(b₂ : ℝ) ^ 2 - ((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2| ≤
              ((c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ))) / ((4 ^ k : ℝ) * (D₀ : ℝ)) := by
            have hidR : ((z₁.norm : ℝ) * ((4 ^ k : ℝ) * (b₂ : ℝ) ^ 2) -
                (dot12 : ℝ) * ((4 ^ k : ℝ) * (b₁ : ℝ) ^ 2)) =
                (gCross z₁ z₂ : ℝ) * ((w * z₁).re : ℝ) := by
              have h0 : ((z₁.norm * (w * z₂).im - dot12 * (w * z₁).im : ℤ) : ℝ) =
                  ((gCross z₁ z₂ * (w * z₁).re : ℤ) : ℝ) := by exact_mod_cast hid
              rw [him1, him2] at h0; push_cast at h0; exact h0
            have hre_le : |((w * z₁).re : ℝ)| ≤ Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) := by
              have hre2 : ((w * z₁).re : ℝ) ^ 2 ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by
                have h1 : (w * z₁).re ^ 2 ≤ (w * z₁).norm := by rw [gnorm_eq]; linarith [sq_nonneg (w * z₁).im]
                have h2 : (w * z₁).norm ≤ ((2 * M₁ : ℕ) : ℤ) * (D₁ : ℤ) := by
                  rw [Zsqrtd.norm_mul]
                  exact mul_le_mul (mem_gBoxPrimary_iff.mp hwM).2.2.2.2 (mem_gBoxAll_iff.mp hz₁).2.2.2
                    (gnorm_nonneg z₁) (by positivity)
                have h3 : (w * z₁).re ^ 2 ≤ 2 * (M₁ : ℤ) * (D₁ : ℤ) := by push_cast at h2; linarith
                exact_mod_cast h3
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt hre2
            have hcross_abs : |(gCross z₁ z₂ : ℝ)| = (c : ℝ) := by
              dsimp only [c]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hstep : |(b₂ : ℝ) ^ 2 - ((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2| =
                |(gCross z₁ z₂ : ℝ)| * |((w * z₁).re : ℝ)| / ((4 ^ k : ℝ) * (z₁.norm : ℝ)) := by
              have hrew : (b₂ : ℝ) ^ 2 - ((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2 =
                  ((z₁.norm : ℝ) * ((4 ^ k : ℝ) * (b₂ : ℝ) ^ 2) -
                    (dot12 : ℝ) * ((4 ^ k : ℝ) * (b₁ : ℝ) ^ 2)) / ((4 ^ k : ℝ) * (z₁.norm : ℝ)) := by
                field_simp [h4posR.ne', hz1_pos.ne']
              rw [hrew, hidR, abs_div, abs_mul, abs_of_pos (mul_pos h4posR hz1_pos)]
            rw [hstep, hcross_abs]
            have hzn_ge : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz1_lo
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hre_le (by positivity))
              (by positivity) (mul_le_mul_of_nonneg_left hzn_ge h4posR.le)
          -- Lower bound on `2^k * b₂ = √(Im(w z₂)) ≥ √δ_ang * (M₁ * D₀)^(1/4) / 2`!
          have hb2_lo : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ)) ≤ (b₂ : ℝ) := by
            have hwn : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm := (mem_gBoxPrimary_iff.mp hwM).2.2.2.1
            have hz2n : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
            have hwnR : (M₁ : ℝ) / 8 ≤ (w.norm : ℝ) := by
              have h1' : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hwn
              rw [Int.cast_natCast] at h1'
              have h2' : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
              have h3' : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
                have : M₀ ≤ 4 * (M₀ / 2) := by omega
                have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              linarith
            have hnorm2 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₂).norm : ℝ) := by
              rw [Zsqrtd.norm_mul, Int.cast_mul]
              have hD0R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz2n
              nlinarith
            have him2_ge : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) ≤ ((4 ^ k : ℝ) * (b₂ : ℝ) ^ 2) := by
              have h0 := le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm2) hδ.le) hang2
              have him2R : ((w * z₂).im : ℝ) = (4 ^ k : ℝ) * (b₂ : ℝ) ^ 2 := by exact_mod_cast him2
              rwa [him2R] at h0
            have h8 : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ) / 8) := by
              rw [Real.sqrt_div (by positivity)]
              have hsq8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsq8
            have hsq_ge : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤ (2 ^ k : ℝ) * (b₂ : ℝ) := by
              have h1 : δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) ≤ ((2 ^ k : ℝ) * (b₂ : ℝ)) ^ 2 := by
                have : ((2 ^ k : ℝ) * (b₂ : ℝ)) ^ 2 = (4 ^ k : ℝ) * (b₂ : ℝ) ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
                rw [this]; exact le_trans (mul_le_mul_of_nonneg_left h8 hδ.le) him2_ge
              have hsq_lhs : Real.sqrt (δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4)) =
                  Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2 := by
                have h4r : Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) = ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
                  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
                rw [Real.sqrt_mul hδ.le, Real.sqrt_div (Real.sqrt_nonneg _),
                    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                    h4r]
                ring
              rw [← hsq_lhs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ) * (b₂ : ℝ))]
              exact Real.sqrt_le_sqrt h1
            rw [div_le_iff₀ (by positivity)]
            linarith
          -- Deduce `|b₂ - √(max 0 ((dot12/z₁.norm) * b₁^2))| ≤ delta_b2 / 2`!
          set C_val := Real.sqrt (max 0 (((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2))
          have hdiff_lin : |(b₂ : ℝ) - C_val| ≤ delta_b2 / 2 := by
            have hC_nn : 0 ≤ C_val := Real.sqrt_nonneg _
            have hb2_pos : 0 < (b₂ : ℝ) := lt_of_lt_of_le (by positivity) hb2_lo
            have hsq_diff : |(b₂ : ℝ) ^ 2 - C_val ^ 2| ≤
                |(b₂ : ℝ) ^ 2 - ((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2| := by
              rw [Real.sq_sqrt (le_max_left _ _)]
              by_cases hneg : ((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2 ≤ 0
              · rw [max_eq_left hneg, sub_zero, abs_of_nonneg (sq_nonneg _),
                    abs_of_nonneg (by linarith [sq_nonneg (b₂ : ℝ)])]
                linarith
              · rw [max_eq_right (le_of_not_ge hneg)]
            have hfac : |(b₂ : ℝ) - C_val| * ((b₂ : ℝ) + C_val) = |(b₂ : ℝ) ^ 2 - C_val ^ 2| := by
              rw [← abs_of_pos (by linarith : 0 < (b₂ : ℝ) + C_val), ← abs_mul]
              congr 1; ring
            have hden_ge : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ)) ≤
                (b₂ : ℝ) + C_val := by linarith
            have hdiv : |(b₂ : ℝ) - C_val| ≤
                (((c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ))) / ((4 ^ k : ℝ) * (D₀ : ℝ))) /
                (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ))) := by
              rw [le_div_iff₀ (by positivity)]
              calc |(b₂ : ℝ) - C_val| * (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ)))
                  ≤ |(b₂ : ℝ) - C_val| * ((b₂ : ℝ) + C_val) :=
                    mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
                _ = |(b₂ : ℝ) ^ 2 - C_val ^ 2| := hfac
                _ ≤ |(b₂ : ℝ) ^ 2 - ((dot12 : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2| := hsq_diff
                _ ≤ ((c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ))) / ((4 ^ k : ℝ) * (D₀ : ℝ)) := hdiff_sq
            have h2k_ge1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
            have hsq2 : Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
              rw [mul_assoc, Real.sqrt_mul (by norm_num)]
              have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg ((M₁ : ℝ) * (D₁ : ℝ))]
            have hsimp : (((c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ))) / ((4 ^ k : ℝ) * (D₀ : ℝ))) /
                (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ))) ≤
                delta_b2 / 2 := by
              dsimp only [delta_b2]
              have h4k_eq : (4 ^ k : ℝ) = (2 ^ k : ℝ) * (2 ^ k : ℝ) := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
              rw [h4k_eq]
              have hrew : ((c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) /
                  ((2 ^ k : ℝ) * (2 ^ k : ℝ) * (D₀ : ℝ))) /
                  (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ))) =
                  (2 * (c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ))) /
                  ((2 ^ k : ℝ) * ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) := by
                field_simp
              rw [hrew]
              have hnum : 2 * (c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) ≤
                  4 * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by nlinarith
              have hden : (D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤
                  (2 ^ k : ℝ) * ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
                nlinarith [show (0 : ℝ) < (D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) by positivity]
              calc (2 * (c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ))) /
                    ((2 ^ k : ℝ) * ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)))
                  ≤ (4 * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ))) /
                    ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) :=
                    div_le_div₀ (by positivity) hnum (by positivity) hden
                _ = 8 * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                    ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) / 2 := by ring
            exact hdiv.trans hsimp
          have hlo_b2 : C_val - delta_b2 / 2 ≤ (b₂ : ℝ) := by linarith [(abs_le.mp hdiff_lin).1]
          have hhi_b2 : (b₂ : ℝ) ≤ C_val + delta_b2 / 2 := by linarith [(abs_le.mp hdiff_lin).2]
          refine ⟨?_, ?_⟩
          · have hfl : ((a b₁ : ℤ) : ℝ) ≤ (b₂ : ℝ) := by
              dsimp only [a]
              have h1 : ((⌊C_val - delta_b2 / 2⌋ : ℤ) : ℝ) ≤ C_val - delta_b2 / 2 := Int.floor_le _
              push_cast; linarith
            exact_mod_cast hfl
          · have hfl : (b₂ : ℝ) ≤ ((a b₁ + (L : ℤ) : ℤ) : ℝ) := by
              dsimp only [a, L]
              have h1 : C_val - delta_b2 / 2 - 1 < ((⌊C_val - delta_b2 / 2⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
              have h2 : delta_b2 ≤ (⌈delta_b2⌉₊ : ℝ) := Nat.le_ceil _
              push_cast; linarith
            exact_mod_cast hfl
        · -- Congruence `c' ∣ (b₂^2 - u * b₁^2)`!
          have hlin1 : gCross z₁ z₂ * w.re = (w * z₂).im * z₁.re - (w * z₁).im * z₂.re := by
            unfold gCross; rw [gmul_im, gmul_im]; ring
          have hlin2 : gCross z₁ z₂ * w.im = (w * z₁).im * z₂.im - (w * z₂).im * z₁.im := by
            unfold gCross; rw [gmul_im, gmul_im]; ring
          have h1 : (c : ℤ) ∣ ((w * z₁).im * z₂.re - (w * z₂).im * z₁.re) := by
            have hd : gCross z₁ z₂ ∣ ((w * z₁).im * z₂.re - (w * z₂).im * z₁.re) := ⟨-w.re, by linarith [hlin1]⟩
            exact dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) hd
          have h2 : (c : ℤ) ∣ ((w * z₁).im * z₂.im - (w * z₂).im * z₁.im) := by
            have hd : gCross z₁ z₂ ∣ ((w * z₁).im * z₂.im - (w * z₂).im * z₁.im) := ⟨w.im, by linarith [hlin2]⟩
            exact dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) hd
          have hcomb : (c : ℤ) ∣ ((w * z₁).im * u - (w * z₂).im) := by
            have hrew : (w * z₁).im * u - (w * z₂).im =
                r₁ * ((w * z₁).im * z₂.re - (w * z₂).im * z₁.re) +
                s₁ * ((w * z₁).im * z₂.im - (w * z₂).im * z₁.im) := by
              dsimp only [u]
              have : (w * z₂).im = (w * z₂).im * (r₁ * z₁.re + s₁ * z₁.im) := by rw [hrs₁, mul_one]
              linarith
            rw [hrew]
            exact dvd_add (dvd_mul_of_dvd_right h1 r₁) (dvd_mul_of_dvd_right h2 s₁)
          rw [him1, him2] at hcomb
          have hfac : (4 ^ k : ℤ) * (b₁ : ℤ) ^ 2 * u - (4 ^ k : ℤ) * (b₂ : ℤ) ^ 2 =
              -((4 ^ k : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2)) := by ring
          rw [hfac, dvd_neg] at hcomb
          -- Cancel `gcd(c, 4^k)` from `(c : ℤ) ∣ (4^k : ℤ) * (b₂^2 - u * b₁^2)`!
          set g4 : ℕ := Nat.gcd c (4 ^ k)
          have hcg : (c : ℤ) = (g4 : ℤ) * (c' : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left c (4 ^ k))).symm
          have h4g : (4 ^ k : ℤ) = (g4 : ℤ) * ((4 ^ k / g4 : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right c (4 ^ k))).symm
          have hg4_ne : (g4 : ℤ) ≠ 0 := by
            have : 0 < g4 := Nat.gcd_pos_of_pos_left _ (by omega)
            exact_mod_cast this.ne'
          rw [hcg, h4g, mul_assoc] at hcomb
          have hred : (c' : ℤ) ∣ (((4 ^ k / g4 : ℕ) : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2)) :=
            (mul_dvd_mul_iff_left hg4_ne).mp hcomb
          have hcop_c4 : IsCoprime (c' : ℤ) ((4 ^ k / g4 : ℕ) : ℤ) := by
            have := Nat.coprime_div_gcd_div_gcd (by exact Nat.gcd_pos_of_pos_left _ (by omega) : 0 < g4)
            exact_mod_cast this
          exact hcop_c4.dvd_of_dvd_mul_left hred
    · -- Injectivity of `phi` on `W2` via `gaussian_pair_linear_inversion`!
      intro w₁ hw₁ w₂ hw₂ heq
      rcases Finset.mem_filter.mp hw₁ with ⟨_, hfi1_1, hfi1_2⟩
      rcases Finset.mem_filter.mp hw₂ with ⟨_, hfi2_1, hfi2_2⟩
      rcases hfi1_1 with ⟨_, _, b₁, _, him1_1⟩
      rcases hfi1_2 with ⟨_, _, b₂, _, him1_2⟩
      rcases hfi2_1 with ⟨_, _, b₁', _, him2_1⟩
      rcases hfi2_2 with ⟨_, _, b₂', _, him2_2⟩
      have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
      have hsq_id : ∀ (m : ℕ), Nat.sqrt ((((4 ^ k : ℤ) * (m : ℤ) ^ 2) / (4 ^ k : ℤ)).toNat) = m := fun m => by
        rw [Int.mul_ediv_cancel_left _ h4pos.ne']
        have : ((m : ℤ) ^ 2).toNat = m * m := by
          have : (m : ℤ) ^ 2 = ((m * m : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact Int.toNat_natCast (m * m)
        rw [this, Nat.sqrt_eq]
      dsimp only [phi] at heq
      rw [him1_1, him1_2, him2_1, him2_2, hsq_id, hsq_id, hsq_id, hsq_id] at heq
      have hb1_eq : b₁ = b₁' := congrArg Sigma.fst heq
      have hb2_eq : (b₂ : ℤ) = (b₂' : ℤ) := by
        have := congrArg (fun p : Σ _ : ℕ, ℤ => p.2) heq
        simpa using this
      have him_eq1 : (w₁ * z₁).im = (w₂ * z₁).im := by rw [him1_1, him2_1, hb1_eq]
      have him_eq2 : (w₁ * z₂).im = (w₂ * z₂).im := by rw [him1_2, him2_2, hb2_eq]
      have hinv1_re : gCross z₁ z₂ * w₁.re = (w₁ * z₂).im * z₁.re - (w₁ * z₁).im * z₂.re := by
        unfold gCross; rw [gmul_im, gmul_im]; ring
      have hinv1_im : gCross z₁ z₂ * w₁.im = (w₁ * z₁).im * z₂.im - (w₁ * z₂).im * z₁.im := by
        unfold gCross; rw [gmul_im, gmul_im]; ring
      have hinv2_re : gCross z₁ z₂ * w₂.re = (w₂ * z₂).im * z₁.re - (w₂ * z₁).im * z₂.re := by
        unfold gCross; rw [gmul_im, gmul_im]; ring
      have hinv2_im : gCross z₁ z₂ * w₂.im = (w₂ * z₁).im * z₂.im - (w₂ * z₂).im * z₁.im := by
        unfold gCross; rw [gmul_im, gmul_im]; ring
      ext
      · apply mul_left_cancel₀ hcross_ne
        rw [hinv1_re, hinv2_re, him_eq1, him_eq2]
      · apply mul_left_cancel₀ hcross_ne
        rw [hinv1_im, hinv2_im, him_eq1, him_eq2]
  -- Combine `radPairS2 ≤ W2.card ≤ PSet.card ≤ 6 * τ(c')^2 * (B * L / c' + B)`!
  have hS2_le_W2 : radPairS2 k δ_ang M₀ M₁ z₁ z₂ ≤ (W2.card : ℝ) := by
    unfold radPairS2
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_le_sum (fun w _ => ?_)
    split_ifs
    · rw [mul_one]; exact radBump_le_one _ _ _
    · norm_num
  have hPSet_card : (PSet.card : ℝ) = ∑ b₁ ∈ Finset.Icc 1 B,
      (((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
        (fun b₂ : ℤ => (c' : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℝ) := by
    dsimp only [PSet]; rw [Finset.card_sigma, Nat.cast_sum]
  have hband := card_sq_pair_congr_in_band_le hc'_pos hcop_u B L a
  have hdiv_le : (c'.divisors.card : ℝ) ≤ (c.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hc'_dvd_c)
  have hB_le : (B : ℝ) ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hL_le : (L : ℝ) / (c' : ℝ) ≤
      8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
        ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4 := by
    have hL_ub : (L : ℝ) ≤ delta_b2 + 3 := by
      dsimp only [L]
      have : (⌈delta_b2⌉₊ : ℝ) ≤ delta_b2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      push_cast; linarith
    have hc'1 : (1 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'_pos
    have h1 : delta_b2 / (c' : ℝ) ≤
        8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
          ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
      calc delta_b2 / (c' : ℝ) ≤ delta_b2 / ((c : ℝ) / (4 ^ k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hc'_ge
        _ = 8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
              ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
            dsimp only [delta_b2]; field_simp [show (c : ℝ) ≠ 0 by exact_mod_cast (by omega : c ≠ 0)]
    have h2 : 3 / (c' : ℝ) ≤ 4 := by
      have : 3 / (c' : ℝ) ≤ 3 := div_le_self (by norm_num) hc'1
      linarith
    calc (L : ℝ) / (c' : ℝ) ≤ (delta_b2 + 3) / (c' : ℝ) := by gcongr
      _ = delta_b2 / (c' : ℝ) + 3 / (c' : ℝ) := add_div _ _ _
      _ ≤ _ := by linarith
  calc radPairS2 k δ_ang M₀ M₁ z₁ z₂
      ≤ (W2.card : ℝ) := hS2_le_W2
    _ ≤ (PSet.card : ℝ) := by exact_mod_cast hinj
    _ ≤ 6 * ((c'.divisors.card : ℝ) ^ 2) * (((B : ℝ) * (L : ℝ)) / (c' : ℝ) + (B : ℝ)) := by
        rw [hPSet_card]; exact hband
    _ = 6 * ((c'.divisors.card : ℝ) ^ 2) * ((B : ℝ) * ((L : ℝ) / (c' : ℝ)) + (B : ℝ)) := by ring
    _ ≤ 6 * ((c.divisors.card : ℝ) ^ 2) *
          (((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
            (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
              ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) +
           (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) := by
        gcongr

/-! ### Section 5: Master Reduction `dispersion_k_reduce_to_smooth_offdiag` -/

/-- Asymptotic domination helper: for any `α > 0` and `B ≥ 0` and `C > 0`,
eventually `C * (Real.log x) ^ B ≤ x ^ α`. -/
private lemma rpow_dominates_log_pow {α : ℝ} (hα : 0 < α) (B : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * (Real.log x) ^ B ≤ x ^ α := by
  have hlim : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ B / x ^ α) Filter.atTop (nhds 0) := by
    have h0 := isLittleO_log_rpow_rpow_atTop (B : ℝ) hα
    have h1 := h0.tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast]
  have hev := (Metric.tendsto_atTop.mp hlim) (1 / C) (by positivity)
  rcases hev with ⟨X₁, hX₁⟩
  refine ⟨max X₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 < x := by linarith
  have hdist := hX₁ x (le_trans (le_max_left _ _) hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity [Real.log_nonneg hx1.le])] at hdist
  have hxp : 0 < x ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hmul : C * ((Real.log x) ^ B / x ^ α) ≤ 1 := by
    calc C * ((Real.log x) ^ B / x ^ α) ≤ C * (1 / C) := mul_le_mul_of_nonneg_left hdist.le hC.le
      _ = 1 := mul_one_div_cancel hC.ne'
  rw [mul_div_assoc', div_le_one hxp] at hmul
  exact hmul

set_option maxHeartbeats 1600000 in
/-- **Master Diagonal & Small-Cross Reduction Theorem for Layer `k` Dispersion**:
For any `δ ∈ (0, 1/40]`, there exists `X_diag ≥ 16` such that for all `x ≥ X_diag`, all
dyadic parameters `(D₀, D₁, M₀, M₁)` in the `TypeIIBoxBoundFI` range, all `|α d| ≤ 1`,
and every 2-adic layer `k ≤ twoAdicCutoffK x`, the layer-`k` dispersion sum is bounded by
`(D₁ * √x) / (576 * (log x)^42)` plus the radially smoothed off-diagonal bilinear sum over
pairs `(z₁, z₂)` with `|gCross z₁ z₂| > ⌊x^(1/4 - δ/2)⌋₊`. -/
theorem dispersion_k_reduce_to_smooth_offdiag :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_diag : ℝ, 16 ≤ X_diag ∧
        ∀ x : ℝ, X_diag ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            (∀ d, |α d| ≤ 1) →
            (∑ w ∈ gBoxPrimary M₀ M₁,
              (fiOddInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
               fiSmoothInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w) ^ 2) ≤
            (D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42) +
            ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2|),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (radPairS2 k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 2 * radPairS1 k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 +
                 radPairS0 k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2) := by
  intro δ hδ0 hδ_le
  obtain ⟨Cd, hCd_pos, hdiv_bd⟩ := divisor_card_le_rpow (ε := δ / 16) (by positivity)
  -- Pick `X_diag` large enough for all 5 asymptotic power-vs-log inequalities!
  obtain ⟨X1, hX1_16, hX1⟩ := rpow_dominates_log_pow (α := δ / 4) (by positivity) 160 (C := 10 ^ 12 * (Cd ^ 2 + 1)) (by positivity)
  obtain ⟨X2, hX2_16, hX2⟩ := rpow_dominates_log_pow (α := (1 : ℝ) / 2) (by positivity) 10 (C := 100) (by positivity)
  obtain ⟨X3, hX3_16, hX3⟩ := rpow_dominates_log_pow (α := (1 : ℝ) / 8) (by positivity) 2 (C := 16) (by positivity)
  refine ⟨max (max X1 X2) (max X3 100), le_trans (by norm_num) (le_trans (le_max_right X3 100) (le_max_right _ _)), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀_fl hD₀₁ hD₁2 hD₁_hi hM₀ hM₀₁ hM₁2 hDM_hi hDM_lo hk hα
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hx3 : X3 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx100 : 100 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hx_pos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    exact (Real.le_log_iff_exp_le hx_pos).mpr this
  have hlog_pos : 0 < Real.log x := by linarith
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  have hδ_ang_pos : 0 < δ_ang := by positivity
  set Δ_min : ℕ := ⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊
  -- Basic lower bounds on `D₀, M₀, Δ_min` from `x ≥ 100` and `hX2, hX3`!
  have hD0_ge_rpow : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₀ : ℝ) := by
    have hfl : x ^ ((1 : ℝ) / 4 + δ) - 1 < (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : 2 ≤ x ^ ((1 : ℝ) / 4 + δ) := by
      have h1 := hX3 x hx3
      have h2 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : 16 ≤ 16 * (Real.log x) ^ 2 := by nlinarith
      linarith
    have hD0R : (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_fl
    linarith
  have hD0_ge4 : 4 ≤ D₀ := by
    have h1 := hX3 x hx3
    have h2 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : 16 ≤ 16 * (Real.log x) ^ 2 := by nlinarith
    have h4 : (8 : ℝ) ≤ (D₀ : ℝ) := by linarith
    have : (4 : ℝ) ≤ (D₀ : ℝ) := by linarith
    exact_mod_cast this
  have hD0_ge1 : 1 ≤ D₀ := by omega
  have hD1_le_rpow : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
    le_trans (by exact_mod_cast hD₁_hi) (Nat.floor_le (by positivity))
  have hDM_hi_R : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    push_cast at h1; exact h1.trans (Nat.floor_le hx_pos.le)
  have hM0_ge4 : 4 ≤ M₀ := by
    have h1 : x / (2 * (Real.log x) ^ 8) ≤ (D₁ : ℝ) * (M₀ : ℝ) :=
      hDM_lo.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD₀₁) (by positivity))
    have h2 : x / (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) ≤ (M₀ : ℝ) := by
      have hD1p : 0 < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      rw [div_le_iff₀ (by positivity)]
      calc x ≤ 2 * (Real.log x) ^ 8 * ((D₁ : ℝ) * (M₀ : ℝ)) := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log x) ^ 8)).mp h1
            linarith
        _ ≤ 2 * (Real.log x) ^ 8 * (x ^ ((1 : ℝ) / 2 - δ) * (M₀ : ℝ)) := by gcongr
        _ = (M₀ : ℝ) * (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) := by ring
    have h3 := hX2 x hx2
    have h4 : 8 * (Real.log x) ^ 8 ≤ x ^ ((1 : ℝ) / 2) := by
      have hle : (Real.log x) ^ 8 ≤ (Real.log x) ^ 10 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
      have hnn : (0 : ℝ) ≤ (Real.log x) ^ 8 := by positivity
      linarith
    have h5 : 4 * (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) ≤ x := by
      have hxp : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2 - δ) ≤ x := by
        rw [← Real.rpow_add hx_pos]
        calc x ^ ((1 : ℝ) / 2 + ((1 : ℝ) / 2 - δ)) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = x := Real.rpow_one x
      nlinarith [Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2 - δ)]
    have hM0R : (4 : ℝ) ≤ (M₀ : ℝ) := by
      have : (4 : ℝ) ≤ x / (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) :=
        (le_div_iff₀ (by positivity)).mpr h5
      linarith
    exact_mod_cast hM0R
  -- Upper bound on `2^k ≤ 2 * (log x)^24` and `4^k ≤ 4 * (log x)^48`!
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 := by
    have hk_le : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
      have h1 : (k : ℝ) ≤ (twoAdicCutoffK x : ℝ) := by exact_mod_cast hk
      unfold twoAdicCutoffK at h1
      have harg_nn : 0 ≤ 24 * Real.log (Real.log x) / Real.log 2 :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hlog_ge1)) (Real.log_pos (by norm_num)).le
      have h2 := Nat.ceil_lt_add_one harg_nn
      linarith
    calc (2 ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (24 * Real.log (Real.log x) / Real.log 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = (2 : ℝ) ^ (24 * Real.log (Real.log x) / Real.log 2) * 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 2 * (Real.log x) ^ 24 := by
          rw [mul_comm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have harg : Real.log 2 * (24 * Real.log (Real.log x) / Real.log 2) =
              24 * Real.log (Real.log x) := by field_simp [hl2]
          rw [harg, mul_comm 24, ← Real.rpow_def_of_pos hlog_pos]; norm_cast
  have h4k_le : (4 ^ k : ℝ) ≤ 4 * (Real.log x) ^ 48 := by
    have h4eq : (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4eq]
    calc (2 ^ k : ℝ) ^ 2 ≤ (2 * (Real.log x) ^ 24) ^ 2 := pow_le_pow_left₀ (by positivity) h2k_le 2
      _ = 4 * (Real.log x) ^ 48 := by ring
  -- Apply `dispersion_k_le_radPair_expand` and split into `|gCross| ≤ Δ_min` and `|gCross| > Δ_min`!
  have hexp := dispersion_k_le_radPair_expand (D₀ := D₀) (D₁ := D₁) k δ_ang (by omega : 2 ≤ M₀) hM₀₁ α
  set AllPairs := gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁
  set SmallPairs := AllPairs.filter (fun zz => |gCross zz.1 zz.2| ≤ (Δ_min : ℤ))
  set OffPairs := AllPairs.filter (fun zz => (Δ_min : ℤ) < |gCross zz.1 zz.2|)
  have hsplit : (∑ zz ∈ AllPairs,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 -
           2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
           radPairS0 k δ_ang M₀ M₁ zz.1 zz.2)) =
      (∑ zz ∈ SmallPairs,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 -
           2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
           radPairS0 k δ_ang M₀ M₁ zz.1 zz.2)) +
      (∑ zz ∈ OffPairs,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 -
           2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
           radPairS0 k δ_ang M₀ M₁ zz.1 zz.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not AllPairs (fun zz => |gCross zz.1 zz.2| ≤ (Δ_min : ℤ))]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext zz; simp [OffPairs, not_le]
  -- Bound the entire `SmallPairs` sum by `(D₁ * √x) / (576 * (log x)^42)`!
  have hsmall_le : (∑ zz ∈ SmallPairs,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 -
           2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
           radPairS0 k δ_ang M₀ M₁ zz.1 zz.2)) ≤
      (D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42) := by
    -- Triangle inequality using `|α| ≤ 1` and `radPairS_j ≥ 0`!
    have htri : (∑ zz ∈ SmallPairs,
          α zz.1.norm.toNat * α zz.2.norm.toNat *
            (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 -
             2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
             radPairS0 k δ_ang M₀ M₁ zz.1 zz.2)) ≤
        (∑ zz ∈ SmallPairs, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) +
        2 * (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2) +
        (∑ zz ∈ SmallPairs, radPairS0 k δ_ang M₀ M₁ zz.1 zz.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun zz _ => ?_)
      have hαp : |α zz.1.norm.toNat * α zz.2.norm.toNat| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (hα _) (abs_nonneg _) (hα _)
      have h0 := radPairS0_nonneg k δ_ang M₀ M₁ zz.1 zz.2
      have h1 := radPairS1_nonneg k δ_ang M₀ M₁ zz.1 zz.2
      have h2 := radPairS2_nonneg k δ_ang M₀ M₁ zz.1 zz.2
      have habs : |radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 - 2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
          radPairS0 k δ_ang M₀ M₁ zz.1 zz.2| ≤
          radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 + 2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
          radPairS0 k δ_ang M₀ M₁ zz.1 zz.2 := by
        rw [abs_le]; constructor <;> linarith
      calc α zz.1.norm.toNat * α zz.2.norm.toNat * _
          ≤ |α zz.1.norm.toNat * α zz.2.norm.toNat * _| := le_abs_self _
        _ = |α zz.1.norm.toNat * α zz.2.norm.toNat| * |_| := abs_mul _ _
        _ ≤ 1 * (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 + 2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
            radPairS0 k δ_ang M₀ M₁ zz.1 zz.2) :=
          mul_le_mul hαp habs (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    -- Common inequalities: `√(M₁ * D₁) ≤ √x`, `√(M₁ / D₀) ≤ √2 * √x / D₀`, `Δ_min ≤ x^(1/4 - δ/2)`, `1 ≤ Δ_min`!
    have hΔmin_le : (Δ_min : ℝ) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) := Nat.floor_le (by positivity)
    have hΔmin_ge1 : 1 ≤ Δ_min := by
      apply Nat.le_floor
      have h1 := hX3 x hx3
      have h2 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : 16 ≤ 16 * (Real.log x) ^ 2 := by nlinarith
      linarith
    have hcard_small : (SmallPairs.card : ℝ) ≤ 270 * (D₁ : ℝ) * (Δ_min : ℝ) := by
      have hmaps : ∀ zz ∈ SmallPairs, gCross zz.1 zz.2 ∈ Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ) :=
        fun zz hzz => Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hzz).2)
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
      calc ∑ c ∈ Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ), ((SmallPairs.filter (fun zz => gCross zz.1 zz.2 = c)).card : ℝ)
          ≤ ∑ _c ∈ Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ), (90 * (D₁ : ℝ)) := by
            refine Finset.sum_le_sum (fun c _ => ?_)
            have hsub : SmallPairs.filter (fun zz => gCross zz.1 zz.2 = c) ⊆
                AllPairs.filter (fun zz => gCross zz.1 zz.2 = c) :=
              fun zz hzz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hzz).1).1,
                (Finset.mem_filter.mp hzz).2⟩
            exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
              (card_gCross_eq_le hD0_ge1 hD₀₁ hD₁2 c)
        _ = ((Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ)).card : ℝ) * (90 * (D₁ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (Δ_min : ℝ) + 1) * (90 * (D₁ : ℝ)) := by
            rw [Int.card_Icc]; push_cast
            have : ((Δ_min : ℤ) + 1 - -(Δ_min : ℤ)).toNat = 2 * Δ_min + 1 := by omega
            rw [this]; push_cast; ring
        _ ≤ (3 * (Δ_min : ℝ)) * (90 * (D₁ : ℝ)) := by
            have : (1 : ℝ) ≤ (Δ_min : ℝ) := by exact_mod_cast hΔmin_ge1
            gcongr; linarith
        _ = 270 * (D₁ : ℝ) * (Δ_min : ℝ) := by ring
    have hD1_sqrt_MD0 : (D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤ 2 * Real.sqrt x := by
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
      have h1 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
      have hsq : ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx_pos.le]
        have hrew : (D₁ : ℝ) ^ 2 * ((M₁ : ℝ) / (D₀ : ℝ)) = ((D₁ : ℝ) / (D₀ : ℝ)) * ((D₁ : ℝ) * (M₁ : ℝ)) := by ring
        rw [hrew]
        have hrat : (D₁ : ℝ) / (D₀ : ℝ) ≤ 2 := (div_le_iff₀ hD0p).mpr h1
        have hDM_nn : (0 : ℝ) ≤ (D₁ : ℝ) * (M₁ : ℝ) := by positivity
        nlinarith [hDM_hi_R, hDM_nn]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (D₁ : ℝ) by positivity) (Real.sqrt_nonneg ((M₁ : ℝ) / (D₀ : ℝ))),
        Real.sqrt_nonneg x]
    have hlog_dom_gen : ∀ (C : ℝ) (n : ℕ) (e_pow : ℝ),
        0 ≤ C → C ≤ 10 ^ 12 * (Cd ^ 2 + 1) → n ≤ 160 → δ / 4 ≤ e_pow →
        C * (Real.log x) ^ n ≤ x ^ e_pow := by
      intro C n e_pow hC0 hCle hn he
      have h1 : (Real.log x) ^ n ≤ (Real.log x) ^ 160 := pow_le_pow_right₀ hlog_ge1 hn
      have h2 : C * (Real.log x) ^ n ≤ 10 ^ 12 * (Cd ^ 2 + 1) * (Real.log x) ^ 160 :=
        mul_le_mul hCle h1 (by positivity) (by positivity)
      have h3 : x ^ (δ / 4) ≤ x ^ e_pow := Real.rpow_le_rpow_of_exponent_le (by linarith) he
      exact h2.trans ((hX1 x hx1).trans h3)
    have hsqrt_M1D0_ge1 : (1 : ℝ) ≤ Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      -- Since `D₀ ≤ D₁ ≤ x^(1/2 - δ)` and `M₁ ≥ M₀ ≥ x^(1/2 + δ) / (2 (log x)^8) ≥ D₀`!
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
      have hD0_le_M1 : (D₀ : ℝ) ≤ (M₁ : ℝ) := by
        have h1 : (D₀ : ℝ) ^ 2 ≤ x ^ (1 - 2 * δ) := by
          have hD0_hi : (D₀ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
            le_trans (by exact_mod_cast hD₀₁) hD1_le_rpow
          calc (D₀ : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2 - δ)) ^ 2 := pow_le_pow_left₀ (by positivity) hD0_hi 2
            _ = x ^ (1 - 2 * δ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
        have h2 : (D₀ : ℝ) * (M₁ : ℝ) ≥ x / (2 * (Real.log x) ^ 8) :=
          le_trans hDM_lo (mul_le_mul_of_nonneg_left (by exact_mod_cast hM₀₁) (by positivity))
        have h3 : 2 * (Real.log x) ^ 8 ≤ x ^ (2 * δ) :=
          hlog_dom_gen 2 8 (2 * δ) (by norm_num) (by have := sq_nonneg Cd; linarith) (by norm_num) (by linarith)
        have h4 : (D₀ : ℝ) ^ 2 ≤ x / (2 * (Real.log x) ^ 8) := by
          rw [le_div_iff₀ (by positivity)]
          calc (D₀ : ℝ) ^ 2 * (2 * (Real.log x) ^ 8) ≤ x ^ (1 - 2 * δ) * x ^ (2 * δ) :=
                mul_le_mul h1 h3 (by positivity) (by positivity)
            _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith
      rw [Real.one_le_sqrt, one_le_div hD0p]; exact hD0_le_M1
    -- Ratio `(2 M₁ D₁ / (M₁ D₀))^(1/4) ≤ 2` and `(2 M₁ D₁)^(1/4) ≤ 2 * x^(1/4)`!
    have hMD_ratio : (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 := by
      have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
      rw [div_le_iff₀ (by positivity)]
      have hle : 2 * (M₁ : ℝ) * (D₁ : ℝ) ≤ 4 * ((M₁ : ℝ) * (D₀ : ℝ)) := by
        have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
        nlinarith
      calc (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)
          ≤ (4 * ((M₁ : ℝ) * (D₀ : ℝ))) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 4 ^ ((1 : ℝ) / 4) * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
            have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
              calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
                    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
                _ = 2 := by rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num)]; norm_num
            gcongr
    have h2MD_q : (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * x ^ ((1 : ℝ) / 4) := by
      have h1 : 2 * (M₁ : ℝ) * (D₁ : ℝ) ≤ 16 * x := by nlinarith [hDM_hi_R]
      calc (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)
          ≤ (16 * x) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (16 : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := Real.mul_rpow (by norm_num) hx_pos.le
        _ = 2 * x ^ ((1 : ℝ) / 4) := by
            rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
    -- Target lower bound: `(D₁ * √x) / (576 * (log x)^42)`!
    -- Bound 1: `∑_{SmallPairs} radPairS0 ≤ (1/3) * target`!
    have hS0_bd : (∑ zz ∈ SmallPairs, radPairS0 k δ_ang M₀ M₁ zz.1 zz.2) ≤
        (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) := by
      have h1 : (∑ zz ∈ SmallPairs, radPairS0 k δ_ang M₀ M₁ zz.1 zz.2) ≤
          (SmallPairs.card : ℝ) * (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := by
        calc (∑ zz ∈ SmallPairs, radPairS0 k δ_ang M₀ M₁ zz.1 zz.2)
            ≤ ∑ _zz ∈ SmallPairs, (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
              Finset.sum_le_sum (fun zz hzz =>
                radPairS0_le_pointwise hδ_ang_pos hD0_ge1 hM0_ge4 hM₀₁ hM₁2
                  (Finset.mem_product.mp (Finset.mem_filter.mp hzz).1).1
                  (Finset.mem_product.mp (Finset.mem_filter.mp hzz).1).2)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (SmallPairs.card : ℝ) * (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤
          10 ^ 6 * (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := by
        have h4kd : (4 ^ k : ℝ) / δ_ang ≤ 4 * (Real.log x) ^ 92 := by
          dsimp only [δ_ang]; rw [one_div, div_inv_eq_mul]
          calc (4 ^ k : ℝ) * (Real.log x) ^ 44 ≤ (4 * (Real.log x) ^ 48) * (Real.log x) ^ 44 :=
                mul_le_mul_of_nonneg_right h4k_le (by positivity)
            _ = 4 * (Real.log x) ^ 92 := by ring
        have hfac1 : 288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤
            288 * (4 * (Real.log x) ^ 92) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4kd (by norm_num)) (Real.sqrt_nonneg _)
        have hstep1 : (SmallPairs.card : ℝ) * (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤
            (270 * (D₁ : ℝ) * (Δ_min : ℝ)) * (288 * (4 * (Real.log x) ^ 92) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
          mul_le_mul hcard_small hfac1 (by positivity) (by positivity)
        have hstep2 : 311040 * (Real.log x) ^ 92 * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * (Δ_min : ℝ) ≤
            311040 * (Real.log x) ^ 92 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD1_sqrt_MD0 (by positivity)) hΔmin_le (by positivity) (by positivity)
        have hstep3 : 311040 * (Real.log x) ^ 92 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) ≤
            10 ^ 6 * (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := by
          have hnn : 0 ≤ (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := by positivity
          have : 311040 * (Real.log x) ^ 92 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) =
              622080 * ((Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2)) := by ring
          rw [this]
          have : 10 ^ 6 * (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) =
              1000000 * ((Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2)) := by ring
          rw [this]; linarith
        calc (SmallPairs.card : ℝ) * (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))
            ≤ (270 * (D₁ : ℝ) * (Δ_min : ℝ)) * (288 * (4 * (Real.log x) ^ 92) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := hstep1
          _ = 311040 * (Real.log x) ^ 92 * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * (Δ_min : ℝ) := by ring
          _ ≤ 311040 * (Real.log x) ^ 92 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) := hstep2
          _ ≤ 10 ^ 6 * (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := hstep3
      have h3 : 10 ^ 6 * (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) ≤
          (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) := by
        rw [le_div_iff₀ (by positivity)]
        have hD1_ge : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₁ : ℝ) :=
          hD0_ge_rpow.trans (by exact_mod_cast hD₀₁)
        have hlog_dom : 3456 * 10 ^ 6 * (Real.log x) ^ 134 ≤ x ^ (3 * δ / 2) :=
          hlog_dom_gen (3456 * 10 ^ 6) 134 (3 * δ / 2) (by norm_num) (by have := sq_nonneg Cd; linarith) (by norm_num) (by linarith)
        have hpow_eq : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (3 * δ / 2) = x ^ ((1 : ℝ) / 4 + δ) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        calc 10 ^ 6 * (Real.log x) ^ 92 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) * (1728 * (Real.log x) ^ 42)
            = (3456 * 10 ^ 6 * (Real.log x) ^ 134) * (x ^ ((1 : ℝ) / 4 - δ / 2) * Real.sqrt x / 2) := by ring
          _ ≤ x ^ (3 * δ / 2) * (x ^ ((1 : ℝ) / 4 - δ / 2) * Real.sqrt x / 2) :=
              mul_le_mul_of_nonneg_right hlog_dom (by positivity)
          _ = (x ^ ((1 : ℝ) / 4 + δ) / 2) * Real.sqrt x := by rw [← hpow_eq]; ring
          _ ≤ (D₁ : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_right hD1_ge (Real.sqrt_nonneg _)
      exact h1.trans (h2.trans h3)
    -- Bound 2: `2 * ∑_{SmallPairs} radPairS1 ≤ (1/3) * target`!
    have hS1_bd : 2 * (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2) ≤
        (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) := by
      have h1 : (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2) ≤
          (SmallPairs.card : ℝ) *
            (96 * (2 ^ k : ℝ) / Real.sqrt δ_ang * 2 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
        calc (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2)
            ≤ ∑ _zz ∈ SmallPairs,
                (96 * (2 ^ k : ℝ) / Real.sqrt δ_ang * 2 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
              refine Finset.sum_le_sum (fun zz hzz => ?_)
              have hp := radPairS1_le_pointwise (k := k) hδ_ang_pos hD0_ge1 hD₀₁ hM0_ge4 hM₀₁ hM₁2
                (Finset.mem_product.mp (Finset.mem_filter.mp hzz).1).1
                (Finset.mem_product.mp (Finset.mem_filter.mp hzz).1).2
              have hadd : Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 ≤ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by linarith
              exact hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hMD_ratio (by positivity)) hadd (by positivity) (by positivity))
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2k_sq : (2 ^ k : ℝ) / Real.sqrt δ_ang ≤ 2 * (Real.log x) ^ 46 := by
        have hsqd : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
          dsimp only [δ_ang]
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
              show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        rw [hsqd, one_div, div_inv_eq_mul]
        calc (2 ^ k : ℝ) * (Real.log x) ^ 22 ≤ (2 * (Real.log x) ^ 24) * (Real.log x) ^ 22 :=
              mul_le_mul_of_nonneg_right h2k_le (by positivity)
          _ = 2 * (Real.log x) ^ 46 := by ring
      have h2 : 2 * (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2) ≤
          10 ^ 6 * (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := by
        have hfac1 : 96 * (2 ^ k : ℝ) / Real.sqrt δ_ang * 2 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤
            96 * (2 * (Real.log x) ^ 46) * 2 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2k_sq (by norm_num)) (by norm_num))
            (by positivity)
        have hstep1 : 2 * (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2) ≤
            2 * ((270 * (D₁ : ℝ) * (Δ_min : ℝ)) *
              (96 * (2 * (Real.log x) ^ 46) * 2 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul hcard_small hfac1 (by positivity) (by positivity))) (by norm_num)
        have hstep2 : 414720 * (Real.log x) ^ 46 * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * (Δ_min : ℝ) ≤
            414720 * (Real.log x) ^ 46 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD1_sqrt_MD0 (by positivity)) hΔmin_le (by positivity) (by positivity)
        have hstep3 : 414720 * (Real.log x) ^ 46 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) ≤
            10 ^ 6 * (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := by
          have hnn : 0 ≤ (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := by positivity
          have : 414720 * (Real.log x) ^ 46 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) =
              829440 * ((Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2)) := by ring
          rw [this]
          have : 10 ^ 6 * (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) =
              1000000 * ((Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2)) := by ring
          rw [this]; linarith
        calc 2 * (∑ zz ∈ SmallPairs, radPairS1 k δ_ang M₀ M₁ zz.1 zz.2)
            ≤ 2 * ((270 * (D₁ : ℝ) * (Δ_min : ℝ)) *
                (96 * (2 * (Real.log x) ^ 46) * 2 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))))) := hstep1
          _ = 414720 * (Real.log x) ^ 46 * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * (Δ_min : ℝ) := by ring
          _ ≤ 414720 * (Real.log x) ^ 46 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4 - δ / 2) := hstep2
          _ ≤ 10 ^ 6 * (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) := hstep3
      have h3 : 10 ^ 6 * (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) ≤
          (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) := by
        rw [le_div_iff₀ (by positivity)]
        have hD1_ge : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₁ : ℝ) :=
          hD0_ge_rpow.trans (by exact_mod_cast hD₀₁)
        have hlog_dom : 3456 * 10 ^ 6 * (Real.log x) ^ 88 ≤ x ^ (3 * δ / 2) :=
          hlog_dom_gen (3456 * 10 ^ 6) 88 (3 * δ / 2) (by norm_num) (by have := sq_nonneg Cd; linarith) (by norm_num) (by linarith)
        have hpow_eq : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (3 * δ / 2) = x ^ ((1 : ℝ) / 4 + δ) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        calc 10 ^ 6 * (Real.log x) ^ 46 * Real.sqrt x * x ^ ((1 : ℝ) / 4 - δ / 2) * (1728 * (Real.log x) ^ 42)
            = (3456 * 10 ^ 6 * (Real.log x) ^ 88) * (x ^ ((1 : ℝ) / 4 - δ / 2) * Real.sqrt x / 2) := by ring
          _ ≤ x ^ (3 * δ / 2) * (x ^ ((1 : ℝ) / 4 - δ / 2) * Real.sqrt x / 2) :=
              mul_le_mul_of_nonneg_right hlog_dom (by positivity)
          _ = (x ^ ((1 : ℝ) / 4 + δ) / 2) * Real.sqrt x := by rw [← hpow_eq]; ring
          _ ≤ (D₁ : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_right hD1_ge (Real.sqrt_nonneg _)
      exact h2.trans h3
    -- Bound 3: `∑_{SmallPairs} radPairS2 ≤ (1/3) * target` (split `gCross = 0` and `1 ≤ |gCross| ≤ Δ_min`)!
    have hS2_bd : (∑ zz ∈ SmallPairs, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) ≤
        (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) := by
      set DiagPairs := SmallPairs.filter (fun zz => gCross zz.1 zz.2 = 0)
      set NonDiagSmall := SmallPairs.filter (fun zz => gCross zz.1 zz.2 ≠ 0)
      have hsp2 : (∑ zz ∈ SmallPairs, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) =
          (∑ zz ∈ DiagPairs, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) +
          (∑ zz ∈ NonDiagSmall, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) :=
        (Finset.sum_filter_add_sum_filter_not SmallPairs (fun zz => gCross zz.1 zz.2 = 0) _).symm
      -- 3a: Diagonal (`gCross = 0`): `≤ 90 D₁ * 24 * (2 x^(1/4)) * (2 √(M₁/D₀)) ≤ 20000 * x^(3/4)`!
      have hDiag : (∑ zz ∈ DiagPairs, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) ≤
          (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) := by
        have hcard_d : (DiagPairs.card : ℝ) ≤ 90 * (D₁ : ℝ) := by
          have hsub : DiagPairs ⊆ AllPairs.filter (fun zz => gCross zz.1 zz.2 = 0) :=
            fun zz hzz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hzz).1).1,
              (Finset.mem_filter.mp hzz).2⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
            (card_gCross_eq_le hD0_ge1 hD₀₁ hD₁2 0)
        have h1 : (∑ zz ∈ DiagPairs, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) ≤
            (DiagPairs.card : ℝ) * (24 * (2 * x ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
          calc _ ≤ ∑ _zz ∈ DiagPairs, (24 * (2 * x ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
                refine Finset.sum_le_sum (fun zz hzz => ?_)
                have hp := radPairS2_le_trivial (k := k) (δ_ang := δ_ang) (M₀ := M₀) (M₁ := M₁)
                  (z₂ := zz.2) hD0_ge1 hD₀₁ (by omega)
                  (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzz).1).1).1
                have hadd : Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 ≤ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by linarith
                exact hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2MD_q (by norm_num)) hadd (by positivity) (by positivity))
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : (DiagPairs.card : ℝ) * (24 * (2 * x ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) ≤
            20000 * Real.sqrt x * x ^ ((1 : ℝ) / 4) := by
          have hnn : 0 ≤ Real.sqrt x * x ^ ((1 : ℝ) / 4) := by positivity
          calc (DiagPairs.card : ℝ) * (24 * (2 * x ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))))
              ≤ (90 * (D₁ : ℝ)) * (24 * (2 * x ^ ((1 : ℝ) / 4)) * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_d (by positivity)
            _ = 8640 * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * x ^ ((1 : ℝ) / 4) := by ring
            _ ≤ 8640 * (2 * Real.sqrt x) * x ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1_sqrt_MD0 (by norm_num)) (by positivity)
            _ = 17280 * (Real.sqrt x * x ^ ((1 : ℝ) / 4)) := by ring
            _ ≤ 20000 * (Real.sqrt x * x ^ ((1 : ℝ) / 4)) := by linarith
            _ = 20000 * Real.sqrt x * x ^ ((1 : ℝ) / 4) := by ring
        have h3 : 20000 * Real.sqrt x * x ^ ((1 : ℝ) / 4) ≤ (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) := by
          rw [le_div_iff₀ (by positivity)]
          have hD1_ge : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₁ : ℝ) :=
            hD0_ge_rpow.trans (by exact_mod_cast hD₀₁)
          have hlog_dom : 138240000 * (Real.log x) ^ 42 ≤ x ^ δ :=
            hlog_dom_gen 138240000 42 δ (by norm_num) (by have := sq_nonneg Cd; linarith) (by norm_num) (by linarith)
          have hpow_eq : x ^ ((1 : ℝ) / 4) * x ^ δ = x ^ ((1 : ℝ) / 4 + δ) := (Real.rpow_add hx_pos _ _).symm
          calc 20000 * Real.sqrt x * x ^ ((1 : ℝ) / 4) * (3456 * (Real.log x) ^ 42)
              = (138240000 * (Real.log x) ^ 42) * (x ^ ((1 : ℝ) / 4) * Real.sqrt x / 2) := by ring
            _ ≤ x ^ δ * (x ^ ((1 : ℝ) / 4) * Real.sqrt x / 2) :=
                mul_le_mul_of_nonneg_right hlog_dom (by positivity)
            _ = (x ^ ((1 : ℝ) / 4 + δ) / 2) * Real.sqrt x := by rw [← hpow_eq]; ring
            _ ≤ (D₁ : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_right hD1_ge (Real.sqrt_nonneg _)
        exact h1.trans (h2.trans h3)
      -- 3b: Non-diagonal small cross (`1 ≤ |gCross| ≤ Δ_min`) using `radPairS2_le_of_cross_ne_zero`!
      have hNonDiag : (∑ zz ∈ NonDiagSmall, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) ≤
          (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) := by
        have hpt : ∀ zz ∈ NonDiagSmall,
            radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 ≤
              6 * (Cd ^ 2 * x ^ (δ / 8)) *
                (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4)) := by
          intro zz hzz
          rcases Finset.mem_filter.mp hzz with ⟨hsm, hne⟩
          rcases Finset.mem_filter.mp hsm with ⟨hall, hleΔ⟩
          rcases Finset.mem_product.mp hall with ⟨hz1, hz2⟩
          have hpair := radPairS2_le_of_cross_ne_zero (k := k) (M₀ := M₀) (M₁ := M₁)
            hδ_ang_pos hD0_ge1 hD₀₁ hM0_ge4 hM₀₁ hM₁2 hz1 hz2 hne
          set c := (gCross zz.1 zz.2).natAbs
          have hc_pos : 1 ≤ c := Int.natAbs_pos.mpr hne
          have hc_le_Δ : c ≤ Δ_min := by
            have : (c : ℤ) ≤ (Δ_min : ℤ) := by dsimp only [c]; rwa [← Int.abs_eq_natAbs]
            exact_mod_cast this
          have hc_div : (c.divisors.card : ℝ) ^ 2 ≤ Cd ^ 2 * x ^ (δ / 8) := by
            have hd1 := hdiv_bd c hc_pos
            have hcr : (c : ℝ) ^ (δ / 16) ≤ x ^ (δ / 16) := by
              have hc_le_x : (c : ℝ) ≤ x := by
                calc (c : ℝ) ≤ (Δ_min : ℝ) := by exact_mod_cast hc_le_Δ
                  _ ≤ x ^ ((1 : ℝ) / 4 - δ / 2) := hΔmin_le
                  _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
                  _ = x := Real.rpow_one x
              exact Real.rpow_le_rpow (by positivity) hc_le_x (by positivity)
            have hd2 : (c.divisors.card : ℝ) ≤ Cd * x ^ (δ / 16) :=
              hd1.trans (mul_le_mul_of_nonneg_left hcr hCd_pos.le)
            calc (c.divisors.card : ℝ) ^ 2 ≤ (Cd * x ^ (δ / 16)) ^ 2 := pow_le_pow_left₀ (by positivity) hd2 2
              _ = Cd ^ 2 * (x ^ (δ / 16)) ^ 2 := mul_pow _ _ 2
              _ = Cd ^ 2 * x ^ (δ / 8) := by
                  rw [show (x ^ (δ / 16)) ^ 2 = x ^ (δ / 8) by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; apply congrArg (x ^ ·); norm_num; ring]
          have hinner : ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
                (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) +
                (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) ≤
              128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4) := by
            have hsqd : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
              dsimp only [δ_ang]
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
                  show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            have hterm1 : ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
                (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) ≤
                128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) := by
              have hrew : ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
                  (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                    ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) =
                  ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
                  (8 * ((4 ^ k : ℝ) / Real.sqrt δ_ang) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (D₀ : ℝ)) := by ring
              rw [hrew, hsqd, show (4 ^ k : ℝ) / (1 / (Real.log x) ^ 22) = (4 ^ k : ℝ) * (Real.log x) ^ 22 by
                rw [one_div, div_inv_eq_mul]]
              have hsqMD : Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) ≤ Real.sqrt x :=
                Real.sqrt_le_sqrt (by linarith [hDM_hi_R])
              have hD0_ge : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
                have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
                linarith
              have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
              have hlog70 : (Real.log x) ^ 70 ≤ (Real.log x) ^ 72 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
              have hnum : 8 * ((4 ^ k : ℝ) * (Real.log x) ^ 22) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) ≤
                  8 * (4 * (Real.log x) ^ 48 * (Real.log x) ^ 22) * Real.sqrt x :=
                mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4k_le (by positivity)) (by norm_num))
                  hsqMD (Real.sqrt_nonneg _) (by positivity)
              have hquo : 8 * ((4 ^ k : ℝ) * (Real.log x) ^ 22) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (D₀ : ℝ) ≤
                  8 * (4 * (Real.log x) ^ 48 * (Real.log x) ^ 22) * Real.sqrt x / ((D₁ : ℝ) / 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hD0_ge
              calc _ ≤ 2 * (8 * (4 * (Real.log x) ^ 48 * (Real.log x) ^ 22) * Real.sqrt x / ((D₁ : ℝ) / 2)) :=
                    mul_le_mul hMD_ratio hquo (by positivity) (by norm_num)
                _ = 128 * (Real.log x) ^ 70 * Real.sqrt x / (D₁ : ℝ) := by ring
                _ ≤ 128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog70 (by norm_num)) (Real.sqrt_nonneg _))
                      hD1p.le
            linarith [h2MD_q]
          exact hpair.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc_div (by norm_num)) hinner (by positivity) (by positivity))
        have hcard_nd : (NonDiagSmall.card : ℝ) ≤ 270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2) := by
          have h1 : (NonDiagSmall.card : ℝ) ≤ (SmallPairs.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          exact h1.trans (hcard_small.trans (mul_le_mul_of_nonneg_left hΔmin_le (by positivity)))
        have hsum_nd : (∑ zz ∈ NonDiagSmall, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2) ≤
            (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
              (6 * (Cd ^ 2 * x ^ (δ / 8)) *
                (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4))) := by
          calc (∑ zz ∈ NonDiagSmall, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2)
              ≤ ∑ _zz ∈ NonDiagSmall,
                  (6 * (Cd ^ 2 * x ^ (δ / 8)) *
                    (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4))) :=
                Finset.sum_le_sum hpt
            _ = (NonDiagSmall.card : ℝ) *
                  (6 * (Cd ^ 2 * x ^ (δ / 8)) *
                    (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) * _ :=
                mul_le_mul_of_nonneg_right hcard_nd (by positivity)
        have hD1_ge : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₁ : ℝ) :=
          hD0_ge_rpow.trans (by exact_mod_cast hD₀₁)
        have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
        have hpartA : (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
            (6 * (Cd ^ 2 * x ^ (δ / 8)) * (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ))) ≤
            (D₁ : ℝ) * Real.sqrt x / (6912 * (Real.log x) ^ 42) := by
          have hrew : (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
              (6 * (Cd ^ 2 * x ^ (δ / 8)) * (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ))) =
              207360 * Cd ^ 2 * (Real.log x) ^ 72 * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8)) * Real.sqrt x := by
            field_simp [hD1p.ne']; ring
          rw [hrew, le_div_iff₀ (by positivity)]
          have hlog_dom : 2 * 6912 * 207360 * Cd ^ 2 * (Real.log x) ^ 114 ≤ x ^ (11 * δ / 8) :=
            hlog_dom_gen (2 * 6912 * 207360 * Cd ^ 2) 114 (11 * δ / 8) (by positivity)
              (by have := sq_nonneg Cd; linarith) (by norm_num) (by linarith)
          have hpow_eq : x ^ (11 * δ / 8) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8)) = x ^ ((1 : ℝ) / 4 + δ) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; apply congrArg (x ^ ·); ring
          calc 207360 * Cd ^ 2 * (Real.log x) ^ 72 * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8)) * Real.sqrt x *
                (6912 * (Real.log x) ^ 42)
              = (2 * 6912 * 207360 * Cd ^ 2 * (Real.log x) ^ 114) *
                  ((x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8)) * Real.sqrt x / 2) := by ring
            _ ≤ x ^ (11 * δ / 8) * ((x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8)) * Real.sqrt x / 2) :=
                mul_le_mul_of_nonneg_right hlog_dom (by positivity)
            _ = (x ^ ((1 : ℝ) / 4 + δ) / 2) * Real.sqrt x := by rw [← hpow_eq]; ring
            _ ≤ (D₁ : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_right hD1_ge (Real.sqrt_nonneg _)
        have hpartB : (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
            (6 * (Cd ^ 2 * x ^ (δ / 8)) * (10 * x ^ ((1 : ℝ) / 4))) ≤
            (D₁ : ℝ) * Real.sqrt x / (6912 * (Real.log x) ^ 42) := by
          rw [le_div_iff₀ (by positivity)]
          have hlog_dom : 6912 * 16200 * Cd ^ 2 * (Real.log x) ^ 42 ≤ x ^ (3 * δ / 8) :=
            hlog_dom_gen (6912 * 16200 * Cd ^ 2) 42 (3 * δ / 8) (by positivity)
              (by have := sq_nonneg Cd; linarith) (by norm_num) (by linarith)
          have hpow_eq : x ^ (3 * δ / 8) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4)) =
              Real.sqrt x := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
            apply congrArg (x ^ ·); ring
          calc (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
                (6 * (Cd ^ 2 * x ^ (δ / 8)) * (10 * x ^ ((1 : ℝ) / 4))) * (6912 * (Real.log x) ^ 42)
              = (6912 * 16200 * Cd ^ 2 * (Real.log x) ^ 42) *
                  ((D₁ : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4))) := by ring
            _ ≤ x ^ (3 * δ / 8) *
                  ((D₁ : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4))) :=
                mul_le_mul_of_nonneg_right hlog_dom (by positivity)
            _ = (D₁ : ℝ) * (x ^ (3 * δ / 8) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4))) := by ring
            _ = (D₁ : ℝ) * Real.sqrt x := by rw [hpow_eq]
        have hcomb2 : (D₁ : ℝ) * Real.sqrt x / (6912 * (Real.log x) ^ 42) +
            (D₁ : ℝ) * Real.sqrt x / (6912 * (Real.log x) ^ 42) =
            (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) := by ring
        calc (∑ zz ∈ NonDiagSmall, radPairS2 k δ_ang M₀ M₁ zz.1 zz.2)
            ≤ (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
                (6 * (Cd ^ 2 * x ^ (δ / 8)) *
                  (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4))) := hsum_nd
          _ = (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
                (6 * (Cd ^ 2 * x ^ (δ / 8)) * (128 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ))) +
              (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
                (6 * (Cd ^ 2 * x ^ (δ / 8)) * (10 * x ^ ((1 : ℝ) / 4))) := by ring
          _ ≤ (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) := by linarith only [hpartA, hpartB, hcomb2]
      rw [hsp2]
      have hcomb : (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) +
          (D₁ : ℝ) * Real.sqrt x / (3456 * (Real.log x) ^ 42) =
          (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) := by ring
      linarith only [hDiag, hNonDiag, hcomb]
    have hsum3 : (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) +
        (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) +
        (D₁ : ℝ) * Real.sqrt x / (1728 * (Real.log x) ^ 42) =
        (D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42) := by ring
    linarith only [htri, hS0_bd, hS1_bd, hS2_bd, hsum3]
  calc (∑ w ∈ gBoxPrimary M₀ M₁,
          (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2)
      ≤ ∑ zz ∈ AllPairs, _ := hexp
    _ = (∑ zz ∈ SmallPairs, _) + (∑ zz ∈ OffPairs, _) := hsplit
    _ ≤ (D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42) + (∑ zz ∈ OffPairs, _) := by linarith only [hsmall_le]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
