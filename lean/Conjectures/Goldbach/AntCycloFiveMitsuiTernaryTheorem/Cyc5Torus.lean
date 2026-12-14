import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic

/-!
# 4D Torus, Exponential Sums, and Circle-Method Bridge for `Cyc5`

Defines:
* The 4D centered box `primeBox z ⊂ Cyc5` around `z / 3` with half-width
  `boxHalfWidth z = ⌊(cyc5Norm z)^(1/4) / 40⌋₊`
* Embedding and norm bounds for `x ∈ primeBox z` (`x ≠ 0`, `cyc5Norm x ≤ cyc5Norm z`)
* 4D torus characters `e1`, `e4`, and prime exponential sum `primeExpSum z t0 t1 t2 t3`
* Exact 4D orthogonality `circle_integral_eq_weighted_rep`
* 4D Parseval identity `parseval_primeExpSum`
* Non-prime prime-power bound `card_nonprime_lambda_pos_in_primeBox`
* Final bridge `exists_primes_of_circle_lower`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory intervalIntegral

/-- Half-width of the 4D centered coordinate box around `z / 3`. -/
noncomputable def boxHalfWidth (z : Cyc5) : ℕ :=
  ⌊(cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / 40⌋₊

/-- Integer center `⌊z / 3⌋` of the 4D coordinate box. -/
def boxCenter (z : Cyc5) : Cyc5 :=
  ⟨z.c0 / 3, z.c1 / 3, z.c2 / 3, z.c3 / 3⟩

/-- The 4D coordinate box `primeBox z ⊂ Cyc5` of side `2 * boxHalfWidth z + 1`. -/
noncomputable def primeBox (z : Cyc5) : Finset Cyc5 :=
  let c := boxCenter z
  let H : ℤ := (boxHalfWidth z : ℤ)
  (((Finset.Icc (c.c0 - H) (c.c0 + H) ×ˢ Finset.Icc (c.c1 - H) (c.c1 + H)) ×ˢ
    Finset.Icc (c.c2 - H) (c.c2 + H)) ×ˢ Finset.Icc (c.c3 - H) (c.c3 + H)).image
    fun p => ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩

lemma mem_primeBox {z x : Cyc5} :
    x ∈ primeBox z ↔
      (boxCenter z).c0 - (boxHalfWidth z : ℤ) ≤ x.c0 ∧ x.c0 ≤ (boxCenter z).c0 + (boxHalfWidth z : ℤ) ∧
      (boxCenter z).c1 - (boxHalfWidth z : ℤ) ≤ x.c1 ∧ x.c1 ≤ (boxCenter z).c1 + (boxHalfWidth z : ℤ) ∧
      (boxCenter z).c2 - (boxHalfWidth z : ℤ) ≤ x.c2 ∧ x.c2 ≤ (boxCenter z).c2 + (boxHalfWidth z : ℤ) ∧
      (boxCenter z).c3 - (boxHalfWidth z : ℤ) ≤ x.c3 ∧ x.c3 ≤ (boxCenter z).c3 + (boxHalfWidth z : ℤ) := by
  unfold primeBox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · rintro ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
    exact ⟨(((x.c0, x.c1), x.c2), x.c3), ⟨⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ⟨h2l, h2u⟩⟩, ⟨h3l, h3u⟩⟩, rfl⟩

lemma card_primeBox (z : Cyc5) :
    (primeBox z).card = (2 * boxHalfWidth z + 1) ^ 4 := by
  unfold primeBox
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_product, Int.card_Icc]
    have hcard : ∀ a : ℤ, (a + (boxHalfWidth z : ℤ) + 1 - (a - (boxHalfWidth z : ℤ))).toNat =
        2 * boxHalfWidth z + 1 := fun a => by omega
    simp only [hcard]
    ring
  · rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ h
    simp only [Cyc5.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

lemma card_primeBox_le (z : Cyc5) (hN : 10 ^ 8 ≤ cyc5Norm z) :
    ((primeBox z).card : ℝ) ≤ (cyc5Norm z : ℝ) := by
  rw [card_primeBox]
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hr4 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hr_ge : (100 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (100 : ℝ) ^ 4 ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [hr4]; exact_mod_cast hN
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
  have hH : (boxHalfWidth z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / 40 :=
    Nat.floor_le (by positivity)
  have hside : (2 * (boxHalfWidth z : ℝ) + 1) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    linarith
  have hpow : (2 * (boxHalfWidth z : ℝ) + 1) ^ 4 ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hside 4
  rw [hr4] at hpow
  exact_mod_cast hpow

lemma emb_bounds_of_mem_primeBox {z x : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hx : x ∈ primeBox z) :
    (1 / 6 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb1 x‖ ∧
    ‖emb1 x‖ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ∧
    (1 / 20 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb2 x‖ ∧
    ‖emb2 x‖ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
  have hmem := mem_primeBox.mp hx
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hr4 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hr_ge : (100 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (100 : ℝ) ^ 4 ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [hr4]; exact_mod_cast hN
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
  have hH : (boxHalfWidth z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / 40 :=
    Nat.floor_le (by positivity)
  -- Coordinate distance |3 * x.ci - z.ci| ≤ 3 * H + 2
  have hdiv : ∀ a : ℤ, a - 2 ≤ 3 * (a / 3) ∧ 3 * (a / 3) ≤ a := fun a => by omega
  have h3c : (3 : Cyc5) = ⟨3, 0, 0, 0⟩ := rfl
  have hd0 : |((3 * x - z).c0 : ℝ)| ≤ 3 * (boxHalfWidth z : ℝ) + 2 := by
    have h1 : (3 * x - z).c0 = 3 * x.c0 - z.c0 := by
      rw [h3c, Cyc5.sub_c0, Cyc5.mul_c0]; ring
    rw [h1]
    have h := hdiv z.c0
    have hl : -(3 * (boxHalfWidth z : ℤ) + 2) ≤ 3 * x.c0 - z.c0 := by
      simp only [boxCenter] at hmem; omega
    have hu : 3 * x.c0 - z.c0 ≤ 3 * (boxHalfWidth z : ℤ) + 2 := by
      simp only [boxCenter] at hmem; omega
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hd1 : |((3 * x - z).c1 : ℝ)| ≤ 3 * (boxHalfWidth z : ℝ) + 2 := by
    have h1 : (3 * x - z).c1 = 3 * x.c1 - z.c1 := by
      rw [h3c, Cyc5.sub_c1, Cyc5.mul_c1]; ring
    rw [h1]
    have h := hdiv z.c1
    have hl : -(3 * (boxHalfWidth z : ℤ) + 2) ≤ 3 * x.c1 - z.c1 := by
      simp only [boxCenter] at hmem; omega
    have hu : 3 * x.c1 - z.c1 ≤ 3 * (boxHalfWidth z : ℤ) + 2 := by
      simp only [boxCenter] at hmem; omega
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hd2 : |((3 * x - z).c2 : ℝ)| ≤ 3 * (boxHalfWidth z : ℝ) + 2 := by
    have h1 : (3 * x - z).c2 = 3 * x.c2 - z.c2 := by
      rw [h3c, Cyc5.sub_c2, Cyc5.mul_c2]; ring
    rw [h1]
    have h := hdiv z.c2
    have hl : -(3 * (boxHalfWidth z : ℤ) + 2) ≤ 3 * x.c2 - z.c2 := by
      simp only [boxCenter] at hmem; omega
    have hu : 3 * x.c2 - z.c2 ≤ 3 * (boxHalfWidth z : ℤ) + 2 := by
      simp only [boxCenter] at hmem; omega
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hd3 : |((3 * x - z).c3 : ℝ)| ≤ 3 * (boxHalfWidth z : ℝ) + 2 := by
    have h1 : (3 * x - z).c3 = 3 * x.c3 - z.c3 := by
      rw [h3c, Cyc5.sub_c3, Cyc5.mul_c3]; ring
    rw [h1]
    have h := hdiv z.c3
    have hl : -(3 * (boxHalfWidth z : ℤ) + 2) ≤ 3 * x.c3 - z.c3 := by
      simp only [boxCenter] at hmem; omega
    have hu : 3 * x.c3 - z.c3 ≤ 3 * (boxHalfWidth z : ℤ) + 2 := by
      simp only [boxCenter] at hmem; omega
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hdiff1 : ‖3 * emb1 x - emb1 z‖ ≤ (0.38 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    have heq : 3 * emb1 x - emb1 z = emb1 (3 * x - z) := by rw [map_sub, map_mul, map_ofNat]
    rw [heq]
    calc ‖emb1 (3 * x - z)‖
        ≤ |((3 * x - z).c0 : ℝ)| + |((3 * x - z).c1 : ℝ)| +
            |((3 * x - z).c2 : ℝ)| + |((3 * x - z).c3 : ℝ)| := norm_emb1_le_coord _
      _ ≤ 12 * (boxHalfWidth z : ℝ) + 8 := by linarith
      _ ≤ (0.38 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hdiff2 : ‖3 * emb2 x - emb2 z‖ ≤ (0.38 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    have heq : 3 * emb2 x - emb2 z = emb2 (3 * x - z) := by rw [map_sub, map_mul, map_ofNat]
    rw [heq]
    calc ‖emb2 (3 * x - z)‖
        ≤ |((3 * x - z).c0 : ℝ)| + |((3 * x - z).c1 : ℝ)| +
            |((3 * x - z).c2 : ℝ)| + |((3 * x - z).c3 : ℝ)| := norm_emb2_le_coord _
      _ ≤ 12 * (boxHalfWidth z : ℝ) + 8 := by linarith
      _ ≤ (0.38 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have h1z := emb1_bounds_of_isPrimary hz
  have h2z := emb2_bounds_of_isPrimary hz
  have hphi := phi_bounds
  have hinv_phi : (0.61 : ℝ) < phi⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) phi_pos]; linarith
  have htri1a : ‖emb1 z‖ - 3 * ‖emb1 x‖ ≤ ‖3 * emb1 x - emb1 z‖ := by
    have h := norm_sub_norm_le (emb1 z) (3 * emb1 x)
    rw [norm_sub_rev, norm_mul, Complex.norm_ofNat] at h
    exact h
  have htri1b : 3 * ‖emb1 x‖ - ‖emb1 z‖ ≤ ‖3 * emb1 x - emb1 z‖ := by
    have h := norm_sub_norm_le (3 * emb1 x) (emb1 z)
    rw [norm_mul, Complex.norm_ofNat] at h
    exact h
  have htri2a : ‖emb2 z‖ - 3 * ‖emb2 x‖ ≤ ‖3 * emb2 x - emb2 z‖ := by
    have h := norm_sub_norm_le (emb2 z) (3 * emb2 x)
    rw [norm_sub_rev, norm_mul, Complex.norm_ofNat] at h
    exact h
  have htri2b : 3 * ‖emb2 x‖ - ‖emb2 z‖ ≤ ‖3 * emb2 x - emb2 z‖ := by
    have h := norm_sub_norm_le (3 * emb2 x) (emb2 z)
    rw [norm_mul, Complex.norm_ofNat] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h1z.1]
  · nlinarith [h1z.2]
  · nlinarith [h2z.1]
  · linarith [h2z.2]

lemma ne_zero_of_mem_primeBox {z x : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hx : x ∈ primeBox z) : x ≠ 0 := by
  intro h0
  have hb := emb_bounds_of_mem_primeBox hz hN hx
  rw [h0, map_zero, norm_zero] at hb
  have hpos : (0 : ℝ) < (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < cyc5Norm z)) _
  linarith [hb.1]

lemma cyc5Norm_bounds_of_mem_primeBox {z x : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hx : x ∈ primeBox z) :
    (cyc5Norm z : ℝ) / 14400 ≤ (cyc5Norm x : ℝ) ∧ cyc5Norm x ≤ cyc5Norm z := by
  have hb := emb_bounds_of_mem_primeBox hz hN hx
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hr4 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hrpos : 0 ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by positivity
  constructor
  · rw [cyc5Norm_cast x]
    have h1 : ((1 / 6 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ ‖emb1 x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb.1 2
    have h2 : ((1 / 20 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ ‖emb2 x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb.2.2.1 2
    calc (cyc5Norm z : ℝ) / 14400
        = ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 / 14400 := by rw [hr4]
      _ = ((1 / 6 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
            ((1 / 20 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ ≤ ‖emb1 x‖ ^ 2 * ‖emb2 x‖ ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
  · have hle : (cyc5Norm x : ℝ) ≤ (cyc5Norm z : ℝ) := by
      rw [cyc5Norm_cast x]
      have h1 : ‖emb1 x‖ ^ 2 ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb.2.1 2
      have h2 : ‖emb2 x‖ ^ 2 ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb.2.2.2 2
      calc ‖emb1 x‖ ^ 2 * ‖emb2 x‖ ^ 2
          ≤ ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
        _ = (cyc5Norm z : ℝ) := hr4
    exact_mod_cast hle

/-- If `x ∈ primeBox z` and `y = toPrimary x`, then the unit shift `u` with `x = y * u`
has `φ`-exponent `k ∈ [-6, 6]`. -/
lemma unit_shift_of_mem_primeBox {z x : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hx : x ∈ primeBox z) :
    ∃ (r : Fin 10) (k : ℤ), -6 ≤ k ∧ k ≤ 6 ∧ x = toPrimary x * (negZeta ^ r.val * phiZpow k) := by
  have hx0 := ne_zero_of_mem_primeBox hz hN hx
  have hass := (toPrimary_associated hx0).symm
  rcases hass with ⟨u, hu⟩
  obtain ⟨r, k, huk⟩ := unit_classification u.isUnit
  have hp := isPrimary_toPrimary hx0
  have hb := emb_bounds_of_mem_primeBox hz hN hx
  have h1p := emb1_bounds_of_isPrimary hp
  have h2p := emb2_bounds_of_isPrimary hp
  -- Ratio ‖emb1 x‖ / ‖emb2 x‖ ∈ [1/6, 20], while ‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖ ∈ [1, phi^2]
  have hx_eq : x = toPrimary x * (negZeta ^ r.val * phiZpow k) := by
    rw [← huk, hu]
  have hratio : ‖emb1 x‖ / ‖emb2 x‖ = (‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖) * phi ^ (2 * k) := by
    conv_lhs => rw [hx_eq]
    simp only [map_mul, norm_mul, norm_emb1_negZeta_pow, norm_emb2_negZeta_pow, one_mul,
      norm_emb1_phiZpow, norm_emb2_phiZpow]
    have h2pos : 0 < ‖emb2 (toPrimary x)‖ := norm_pos_iff.mpr (emb2_ne_zero hp.1)
    have hpk : 0 < phi ^ (-k) := zpow_pos phi_pos (-k)
    have hkey : phi ^ k = phi ^ (2 * k) * phi ^ (-k) := by
      rw [← zpow_add₀ phi_pos.ne']; congr 1; omega
    rw [div_eq_iff (mul_ne_zero h2pos.ne' hpk.ne')]
    calc ‖emb1 (toPrimary x)‖ * phi ^ k
        = (‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖) * ‖emb2 (toPrimary x)‖ * (phi ^ (2 * k) * phi ^ (-k)) := by
            rw [div_mul_cancel₀ _ h2pos.ne', ← hkey]
      _ = ‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖ * phi ^ (2 * k) * (‖emb2 (toPrimary x)‖ * phi ^ (-k)) := by ring
  have h2xpos : 0 < ‖emb2 x‖ := norm_pos_iff.mpr (emb2_ne_zero hx0)
  have h2ppos : 0 < ‖emb2 (toPrimary x)‖ := norm_pos_iff.mpr (emb2_ne_zero hp.1)
  have hrpos : 0 < (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < cyc5Norm z)) _
  have hrx_lo : (1 / 6 : ℝ) ≤ ‖emb1 x‖ / ‖emb2 x‖ := by
    rw [le_div_iff₀ h2xpos]; linarith [hb.1, hb.2.2.2]
  have hrx_hi : ‖emb1 x‖ / ‖emb2 x‖ ≤ 20 := by
    rw [div_le_iff₀ h2xpos]; linarith [hb.2.1, hb.2.2.1]
  have hrp_lo : (1 : ℝ) ≤ ‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖ :=
    (one_le_div h2ppos).mpr hp.2.1
  have hrp_hi : ‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖ < phi ^ 2 :=
    (div_lt_iff₀ h2ppos).mpr hp.2.2.1
  have hphi_gt : (1.6 : ℝ) < phi := by linarith [phi_bounds.1]
  have hk_lo : -6 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ -7 := by omega
    have hpow : phi ^ (2 * k) ≤ phi ^ (-14 : ℤ) :=
      zpow_le_zpow_right₀ phi_gt_one.le (by omega)
    have hphi12 : (20 : ℝ) < phi ^ (12 : ℕ) := by
      have : (1.6 : ℝ) ^ 12 ≤ phi ^ 12 := pow_le_pow_left₀ (by norm_num) hphi_gt.le 12
      norm_num at this; linarith
    have hprod : phi ^ 2 * phi ^ (-14 : ℤ) = (phi ^ (12 : ℕ))⁻¹ := by
      rw [show (phi ^ 2 : ℝ) = phi ^ (2 : ℤ) by norm_cast,
        ← zpow_add₀ phi_pos.ne', show (2 : ℤ) + -14 = -(12 : ℤ) by norm_num,
        zpow_neg]
      norm_cast
    have hlt' : ‖emb1 x‖ / ‖emb2 x‖ < 1 / 20 := by
      rw [hratio]
      calc (‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖) * phi ^ (2 * k)
          < phi ^ 2 * phi ^ (2 * k) := mul_lt_mul_of_pos_right hrp_hi (zpow_pos phi_pos _)
        _ ≤ phi ^ 2 * phi ^ (-14 : ℤ) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (phi ^ (12 : ℕ))⁻¹ := hprod
        _ < 1 / 20 := by
            rw [one_div]; exact inv_strictAnti₀ (by norm_num) hphi12
    linarith
  have hk_hi : k ≤ 6 := by
    by_contra hgt
    have hk_ge : 7 ≤ k := by omega
    have hpow : phi ^ (14 : ℤ) ≤ phi ^ (2 * k) :=
      zpow_le_zpow_right₀ phi_gt_one.le (by omega)
    have hphi14 : (20 : ℝ) < phi ^ (14 : ℕ) := by
      have : (1.6 : ℝ) ^ 14 ≤ phi ^ 14 := pow_le_pow_left₀ (by norm_num) hphi_gt.le 14
      norm_num at this; linarith
    have hgt' : 20 < ‖emb1 x‖ / ‖emb2 x‖ := by
      rw [hratio]
      calc (20 : ℝ) < phi ^ (14 : ℕ) := hphi14
        _ = 1 * phi ^ (14 : ℤ) := by norm_cast; rw [one_mul]
        _ ≤ (‖emb1 (toPrimary x)‖ / ‖emb2 (toPrimary x)‖) * phi ^ (2 * k) :=
            mul_le_mul hrp_lo hpow (by positivity) (by positivity)
    linarith
  exact ⟨r, k, hk_lo, hk_hi, hx_eq⟩

/-! ### Section 2: 4D Torus Characters and Prime Exponential Sum -/

/-- Standard 1D additive character `e(t) = exp(2πi t)`. -/
noncomputable def e1 (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- 4D additive character on `Cyc5`: `e4 t0 t1 t2 t3 x = e(t0 c0 + t1 c1 + t2 c2 + t3 c3)`. -/
noncomputable def e4 (t0 t1 t2 t3 : ℝ) (x : Cyc5) : ℂ :=
  e1 (t0 * (x.c0 : ℝ) + t1 * (x.c1 : ℝ) + t2 * (x.c2 : ℝ) + t3 * (x.c3 : ℝ))

lemma norm_e1 (t : ℝ) : ‖e1 t‖ = 1 := by
  unfold e1; exact Complex.norm_exp_ofReal_mul_I _

lemma norm_e4 (t0 t1 t2 t3 : ℝ) (x : Cyc5) : ‖e4 t0 t1 t2 t3 x‖ = 1 :=
  norm_e1 _

lemma e1_zero : e1 0 = 1 := by simp [e1]
lemma e1_add (a b : ℝ) : e1 (a + b) = e1 a * e1 b := by
  unfold e1; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma e1_neg (a : ℝ) : e1 (-a) = (e1 a)⁻¹ := by
  unfold e1; rw [← Complex.exp_neg]; congr 1; push_cast; ring
lemma e1_int (n : ℤ) : e1 (n : ℝ) = 1 := by
  unfold e1
  have : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma e1_add_int (t : ℝ) (n : ℤ) : e1 (t + n) = e1 t := by
  rw [e1_add, e1_int, mul_one]

lemma e4_add (t0 t1 t2 t3 : ℝ) (x y : Cyc5) :
    e4 t0 t1 t2 t3 (x + y) = e4 t0 t1 t2 t3 x * e4 t0 t1 t2 t3 y := by
  unfold e4
  rw [← e1_add]
  congr 1
  simp only [Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3, Int.cast_add]
  ring

lemma e4_neg_freq (t0 t1 t2 t3 : ℝ) (x : Cyc5) :
    e4 (-t0) (-t1) (-t2) (-t3) x = e4 t0 t1 t2 t3 (-x) := by
  unfold e4
  congr 1
  simp only [Cyc5.neg_c0, Cyc5.neg_c1, Cyc5.neg_c2, Cyc5.neg_c3, Int.cast_neg]
  ring

lemma e4_zero_arg (t0 t1 t2 t3 : ℝ) : e4 t0 t1 t2 t3 0 = 1 := by
  unfold e4; simp [e1_zero]

lemma e4_add_int (t0 t1 t2 t3 : ℝ) (k0 k1 k2 k3 : ℤ) (x : Cyc5) :
    e4 (t0 + k0) (t1 + k1) (t2 + k2) (t3 + k3) x = e4 t0 t1 t2 t3 x := by
  unfold e4
  have h : (t0 + ↑k0) * ↑x.c0 + (t1 + ↑k1) * ↑x.c1 + (t2 + ↑k2) * ↑x.c2 + (t3 + ↑k3) * ↑x.c3 =
      (t0 * ↑x.c0 + t1 * ↑x.c1 + t2 * ↑x.c2 + t3 * ↑x.c3) +
      ((k0 * x.c0 + k1 * x.c1 + k2 * x.c2 + k3 * x.c3 : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e1_add_int]

lemma e4_factor (t0 t1 t2 t3 : ℝ) (x : Cyc5) :
    e4 t0 t1 t2 t3 x =
      e1 (t0 * x.c0) * e1 (t1 * x.c1) * e1 (t2 * x.c2) * e1 (t3 * x.c3) := by
  unfold e4; rw [e1_add, e1_add, e1_add]

lemma integral_e1_int_01 (m : ℤ) :
    ∫ t in (0 : ℝ)..1, e1 (t * (m : ℝ)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [e1_zero]
  · rw [ite_eq_right hm]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, Complex.I_ne_zero, or_false]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hm'
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c) (e1 (t * (m : ℝ))) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      have h3 := h2.div_const c
      have hsim : Complex.exp (c * (t : ℂ)) * c / c = e1 (t * (m : ℝ)) := by
        rw [mul_div_cancel_right₀ _ hc]
        unfold e1 c; congr 1; push_cast; ring
      simpa [hsim] using h3
    have hcont : Continuous (fun t : ℝ => e1 (t * (m : ℝ))) := by
      unfold e1; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp c = 1 := by
      simp only [c]
      have : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

/-- Fast helper for pulling finite sums out of `∫ t in 0..1`. -/
lemma integral_finset_sum_01 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IntervalIntegrable (f a) volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 := by
      have hfun : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i :=
        funext fun t => (Finset.sum_apply t s f).symm
      rw [hfun]
      exact IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integral_e4_01 (x : Cyc5) :
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      e4 t0 t1 t2 t3 x) = if x = 0 then 1 else 0 := by
  simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, integral_e1_int_01]
  by_cases h0 : x.c0 = 0 <;> by_cases h1 : x.c1 = 0 <;>
    by_cases h2 : x.c2 = 0 <;> by_cases h3 : x.c3 = 0
  · have hx : x = 0 := Cyc5.ext h0 h1 h2 h3
    simp [hx, h0, h1, h2, h3]
  all_goals
    have hx : x ≠ 0 := by intro he; subst he; simp_all
    simp [hx, h0, h1, h2, h3]

/-- Weighted prime exponential sum over `primeBox z`. -/
noncomputable def primeExpSum (z : Cyc5) (t0 t1 t2 t3 : ℝ) : ℂ :=
  ∑ x ∈ primeBox z, (cLambda x : ℂ) * e4 t0 t1 t2 t3 x

lemma continuous_e1_mul (m : ℤ) : Continuous (fun t : ℝ => e1 (t * (m : ℝ))) := by
  unfold e1; fun_prop

lemma continuous_e4 (x : Cyc5) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => e4 p.1 p.2.1 p.2.2.1 p.2.2.2 x) := by
  unfold e4 e1; fun_prop

lemma continuous_primeExpSum (z : Cyc5) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  classical
  unfold primeExpSum
  induction (primeBox z) using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ × ℝ => (0 : ℂ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_e4 a)).add ih

/-- Exact 4D circle-method identity equating the 4D torus integral to the weighted
number of ternary representations in `primeBox z`. -/
theorem circle_integral_eq_weighted_rep (z : Cyc5) :
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z) =
    ∑ x ∈ ((primeBox z ×ˢ primeBox z) ×ˢ primeBox z).filter (fun p => p.1.1 + p.1.2 + p.2 = z),
      ((cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 : ℝ) : ℂ) := by
  classical
  have hexpand : ∀ t0 t1 t2 t3 : ℝ,
      (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z =
      ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
          e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z) := by
    intro t0 t1 t2 t3
    unfold primeExpSum
    rw [pow_three, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun x3 _ => ?_
    have he : e4 t0 t1 t2 t3 (x1 + x2 + x3 - z) =
        e4 t0 t1 t2 t3 x1 * e4 t0 t1 t2 t3 x2 * e4 t0 t1 t2 t3 x3 *
          e4 (-t0) (-t1) (-t2) (-t3) z := by
      rw [sub_eq_add_neg, e4_add, e4_add, e4_add, ← e4_neg_freq]
    rw [he]
    push_cast; ring
  simp_rw [hexpand]
  have hswap3 : ∀ t0 t1 t2 : ℝ,
      (∫ t3 in (0 : ℝ)..1, ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
          e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z)) =
      ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ∫ t3 in (0 : ℝ)..1, ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
          e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z) := by
    intro t0 t1 t2
    apply integral_finset_sum_01; intro p _
    simp_rw [e4_factor, mul_assoc]
    exact (continuous_const.mul (continuous_const.mul (continuous_const.mul
      (continuous_const.mul (continuous_e1_mul _))))).intervalIntegrable 0 1
  simp_rw [hswap3]
  have hswap2 : ∀ t0 t1 : ℝ,
      (∫ t2 in (0 : ℝ)..1, ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ∫ t3 in (0 : ℝ)..1, ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
          e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z)) =
      ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
            e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z) := by
    intro t0 t1
    apply integral_finset_sum_01; intro p _
    simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul]
    exact (continuous_const.mul (continuous_const.mul (continuous_const.mul
      ((continuous_e1_mul _).mul continuous_const)))).intervalIntegrable 0 1
  simp_rw [hswap2]
  have hswap1 : ∀ t0 : ℝ,
      (∫ t1 in (0 : ℝ)..1, ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
            e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z)) =
      ∑ p ∈ (primeBox z ×ˢ primeBox z) ×ˢ primeBox z,
        ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          ((cLambda p.1.1 * cLambda p.1.2 * cLambda p.2 : ℝ) : ℂ) *
            e4 t0 t1 t2 t3 (p.1.1 + p.1.2 + p.2 - z) := by
    intro t0
    apply integral_finset_sum_01; intro p _
    simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul]
    exact (continuous_const.mul (continuous_const.mul
      ((continuous_e1_mul _).mul continuous_const))).intervalIntegrable 0 1
  simp_rw [hswap1]
  rw [integral_finset_sum_01]
  · simp_rw [intervalIntegral.integral_const_mul, integral_e4_01, sub_eq_zero,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  · intro p _
    simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul]
    exact (continuous_const.mul ((continuous_e1_mul _).mul continuous_const)).intervalIntegrable 0 1

/-- 4D Parseval identity for `primeExpSum`. -/
theorem parseval_primeExpSum (z : Cyc5) :
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      ‖primeExpSum z t0 t1 t2 t3‖ ^ 2) =
    ∑ x ∈ primeBox z, (cLambda x) ^ 2 := by
  classical
  have hnorm_sq : ∀ t0 t1 t2 t3 : ℝ,
      ((‖primeExpSum z t0 t1 t2 t3‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ primeBox z ×ˢ primeBox z,
        ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2) := by
    intro t0 t1 t2 t3
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold primeExpSum
    rw [map_sum, Finset.sum_mul, Finset.sum_product]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
    have hconj : starRingEnd ℂ ((cLambda x2 : ℂ) * e4 t0 t1 t2 t3 x2) =
        (cLambda x2 : ℂ) * e4 t0 t1 t2 t3 (-x2) := by
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      unfold e4 e1
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
        Cyc5.neg_c0, Cyc5.neg_c1, Cyc5.neg_c2, Cyc5.neg_c3, Int.cast_neg]
      push_cast; ring
    rw [hconj, sub_eq_add_neg, e4_add]
    push_cast; ring
  have hC : (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      ((‖primeExpSum z t0 t1 t2 t3‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ x ∈ primeBox z, (cLambda x) ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm_sq]
    have hswap3 : ∀ t0 t1 t2 : ℝ,
        (∫ t3 in (0 : ℝ)..1, ∑ p ∈ primeBox z ×ˢ primeBox z,
          ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2)) =
        ∑ p ∈ primeBox z ×ˢ primeBox z,
          ∫ t3 in (0 : ℝ)..1, ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2) := by
      intro t0 t1 t2
      apply integral_finset_sum_01; intro p _
      simp_rw [e4_factor, mul_assoc]
      exact (continuous_const.mul (continuous_const.mul (continuous_const.mul
        (continuous_const.mul (continuous_e1_mul _))))).intervalIntegrable 0 1
    simp_rw [hswap3]
    have hswap2 : ∀ t0 t1 : ℝ,
        (∫ t2 in (0 : ℝ)..1, ∑ p ∈ primeBox z ×ˢ primeBox z,
          ∫ t3 in (0 : ℝ)..1, ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2)) =
        ∑ p ∈ primeBox z ×ˢ primeBox z,
          ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
            ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2) := by
      intro t0 t1
      apply integral_finset_sum_01; intro p _
      simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul]
      exact (continuous_const.mul (continuous_const.mul (continuous_const.mul
        ((continuous_e1_mul _).mul continuous_const)))).intervalIntegrable 0 1
    simp_rw [hswap2]
    have hswap1 : ∀ t0 : ℝ,
        (∫ t1 in (0 : ℝ)..1, ∑ p ∈ primeBox z ×ˢ primeBox z,
          ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
            ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2)) =
        ∑ p ∈ primeBox z ×ˢ primeBox z,
          ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
            ((cLambda p.1 * cLambda p.2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (p.1 - p.2) := by
      intro t0
      apply integral_finset_sum_01; intro p _
      simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul]
      exact (continuous_const.mul (continuous_const.mul
        ((continuous_e1_mul _).mul continuous_const))).intervalIntegrable 0 1
    simp_rw [hswap1]
    rw [integral_finset_sum_01]
    · simp_rw [intervalIntegral.integral_const_mul, integral_e4_01, sub_eq_zero,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_eq_single x]
      · simp [sq]
      · intro y _ hy; simp [Ne.symm hy]
      · intro hx'; exact absurd hx hx'
    · intro p _
      simp_rw [e4_factor, mul_assoc, intervalIntegral.integral_const_mul]
      exact (continuous_const.mul ((continuous_e1_mul _).mul continuous_const)).intervalIntegrable 0 1
  have hre := congrArg Complex.re hC
  have hpull : ∀ f : ℝ → ℝ,
      (∫ t in (0 : ℝ)..1, ((f t : ℝ) : ℂ)).re = ∫ t in (0 : ℝ)..1, f t := fun f => by
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simp only [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre
  exact hre

lemma parseval_primeExpSum_le {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z) :
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      ‖primeExpSum z t0 t1 t2 t3‖ ^ 2) ≤
    (cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 2 := by
  rw [parseval_primeExpSum]
  have hlog : 0 ≤ Real.log (cyc5Norm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z))
  calc ∑ x ∈ primeBox z, (cLambda x) ^ 2
      ≤ ∑ _x ∈ primeBox z, (Real.log (cyc5Norm z : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hle1 := cLambda_le_log_cyc5Norm x
        have hNx := (cyc5Norm_bounds_of_mem_primeBox hz hN hx).2
        have hx0 := ne_zero_of_mem_primeBox hz hN hx
        have hle2 : Real.log (cyc5Norm x : ℝ) ≤ Real.log (cyc5Norm z : ℝ) :=
          Real.log_le_log (by exact_mod_cast cyc5Norm_pos hx0) (by exact_mod_cast hNx)
        exact pow_le_pow_left₀ (cLambda_nonneg x) (hle1.trans hle2) 2
    _ = ((primeBox z).card : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (card_primeBox_le z hN) (sq_nonneg _)

/-! ### Section 3: Non-Prime Prime Powers in `primeBox z` and Final Extraction Bridge -/

open scoped Classical in
/-- Upper bound on the number of non-prime elements with `cLambda x > 0` in `primeBox z`. -/
lemma card_nonprime_lambda_pos_in_primeBox {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z) :
    (((primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ Prime x)).card : ℝ) ≤
      2000000 * Real.sqrt (cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ) + 1) := by
  let R : ℕ := Nat.sqrt (cyc5Norm z)
  let K : ℕ := ⌊Real.log (cyc5Norm z : ℝ)⌋₊ + 2
  let S_src := ((cPrimaryBall R ×ˢ Finset.Icc 2 K) ×ˢ (Finset.univ : Finset (Fin 10))) ×ˢ
    Finset.Icc (-6 : ℤ) 6
  let f : ((Cyc5 × ℕ) × Fin 10) × ℤ → Cyc5 :=
    fun t => toPrimary (t.1.1.1 ^ t.1.1.2) * (negZeta ^ t.1.2.val * phiZpow t.2)
  have hsub : (primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ Prime x) ⊆ S_src.image f := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxbox, hlam, hnp⟩
    obtain ⟨p, k, hp, hk1, hass⟩ := (cLambda_pos_iff x).mp hlam
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [pow_one] at hass
      exact hnp (hass.symm.prime hp)
    let p0 : Cyc5 := toPrimary p
    have hp0_prim : IsPrimary p0 := isPrimary_toPrimary hp.ne_zero
    have hp0_prime : Prime p0 := (toPrimary_associated hp.ne_zero).prime hp
    have hass_pow : Associated (p ^ k) (p0 ^ k) := by
      rcases toPrimary_associated hp.ne_zero with ⟨u, hu⟩
      exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
    have hass0 : Associated x (p0 ^ k) := hass.trans hass_pow
    have hNx : cyc5Norm x ≤ cyc5Norm z := (cyc5Norm_bounds_of_mem_primeBox hz hN hxbox).2
    have hnorm_pow_all : ∀ m : ℕ, cyc5Norm (p0 ^ m) = cyc5Norm p0 ^ m := by
      intro m
      induction m with
      | zero => simp [cyc5Norm_one]
      | succ n ih => rw [pow_succ, cyc5Norm_mul, ih, pow_succ]
    have hpow_le : cyc5Norm p0 ^ k ≤ cyc5Norm z := by
      rw [← hnorm_pow_all k, ← cyc5Norm_of_associated hass0]; exact hNx
    have hp0_le_R : cyc5Norm p0 ≤ R := by
      rw [Nat.le_sqrt]
      calc cyc5Norm p0 * cyc5Norm p0 = cyc5Norm p0 ^ 2 := by ring
        _ ≤ cyc5Norm p0 ^ k := Nat.pow_le_pow_right (cyc5Norm_pos hp0_prime.ne_zero) hk2
        _ ≤ cyc5Norm z := hpow_le
    have hk_le_K : k ≤ K := by
      have h5 := five_le_cyc5Norm_of_prime hp0_prime
      have h5k : 5 ^ k ≤ cyc5Norm z :=
        le_trans (Nat.pow_le_pow_left h5 k) hpow_le
      have hlog5 : (1 : ℝ) < Real.log 5 := by
        have : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
      have h5kR : (k : ℝ) * Real.log 5 ≤ Real.log (cyc5Norm z : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h5k)
      have hk_le_log : (k : ℝ) ≤ Real.log (cyc5Norm z : ℝ) := by nlinarith
      have hfl : k ≤ ⌊Real.log (cyc5Norm z : ℝ)⌋₊ :=
        Nat.le_floor hk_le_log
      omega
    obtain ⟨r, j, hjlo, hjhi, hxeq⟩ := unit_shift_of_mem_primeBox hz hN hxbox
    have htp : toPrimary x = toPrimary (p0 ^ k) := toPrimary_eq_of_associated hass0
    refine Finset.mem_image.mpr ⟨(((p0, k), r), j), ?_, ?_⟩
    · simp only [S_src, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true,
        mem_cPrimaryBall]
      exact ⟨⟨⟨hp0_prim, hp0_le_R⟩, ⟨hk2, hk_le_K⟩⟩, ⟨hjlo, hjhi⟩⟩
    · simp only [f, ← htp, ← hxeq]
  have hcard_le : ((primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ Prime x)).card ≤ S_src.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hS_card : S_src.card = (cPrimaryBall R).card * (Finset.Icc 2 K).card * 10 * 13 := by
    simp only [S_src, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h13 : (Finset.Icc (-6 : ℤ) 6).card = 13 := by decide
    rw [h13]
  have hball_le : ((cPrimaryBall R).card : ℝ) ≤ 10000 * Real.sqrt (cyc5Norm z : ℝ) := by
    have hsubB : cPrimaryBall R ⊆ cPrimaryBox R := Finset.filter_subset _ _
    have hc1 : (cPrimaryBall R).card ≤ (cPrimaryBox R).card := Finset.card_le_card hsubB
    have hc2 : (cPrimaryBox R).card ≤ (2 * Nat.ceil (3 * (R : ℝ) ^ (1 / 4 : ℝ)) + 1) ^ 4 := by
      unfold cPrimaryBox
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_product, Int.card_Icc]
      have h : ∀ n : ℕ, ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := fun n => by omega
      simp only [h]
      exact le_of_eq (by ring)
    have hRle : (R : ℝ) ≤ Real.sqrt (cyc5Norm z : ℝ) := by
      have : (R : ℝ) ^ 2 ≤ (cyc5Norm z : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le (cyc5Norm z)
      exact (Real.le_sqrt (Nat.cast_nonneg R) (Nat.cast_nonneg _)).mpr (by nlinarith)
    have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
    have hRge : (1 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ) := by
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)
    have hRpow : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ) := by
      calc (R : ℝ) ^ (1 / 4 : ℝ) ≤ (Real.sqrt (cyc5Norm z : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg R) hRle (by norm_num)
        _ = ((cyc5Norm z : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow]
        _ = (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    have hceil : (Nat.ceil (3 * (R : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ 3 * (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ) + 1 := by
      calc (Nat.ceil (3 * (R : ℝ) ^ (1 / 4 : ℝ)) : ℝ)
          ≤ 3 * (R : ℝ) ^ (1 / 4 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        _ ≤ 3 * (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ) + 1 := by linarith
    have hside : (2 * (Nat.ceil (3 * (R : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) ≤
        9 * (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ) := by linarith
    have hpow4 : ((cyc5Norm z : ℝ) ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt (cyc5Norm z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    calc ((cPrimaryBall R).card : ℝ)
        ≤ ((2 * Nat.ceil (3 * (R : ℝ) ^ (1 / 4 : ℝ)) + 1) ^ 4 : ℕ) := by
          exact_mod_cast hc1.trans hc2
      _ = (2 * (Nat.ceil (3 * (R : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) ^ 4 := by push_cast; rfl
      _ ≤ (9 * (cyc5Norm z : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hside 4
      _ = 6561 * ((cyc5Norm z : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by ring
      _ = 6561 * Real.sqrt (cyc5Norm z : ℝ) := by rw [hpow4]
      _ ≤ 10000 * Real.sqrt (cyc5Norm z : ℝ) := by linarith [Real.sqrt_nonneg (cyc5Norm z : ℝ)]
  have hK_card : ((Finset.Icc 2 K).card : ℝ) ≤ Real.log (cyc5Norm z : ℝ) + 1 := by
    have h1 : (Finset.Icc 2 K).card = K - 1 := by simp only [Nat.card_Icc]; omega
    rw [h1]
    have h2 : K - 1 = ⌊Real.log (cyc5Norm z : ℝ)⌋₊ + 1 := by simp only [K]; omega
    rw [h2]
    push_cast
    have h1le : (1 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)
    linarith [Nat.floor_le (Real.log_nonneg h1le)]
  calc (((primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ Prime x)).card : ℝ)
      ≤ (S_src.card : ℝ) := by exact_mod_cast hcard_le
    _ = ((cPrimaryBall R).card : ℝ) * ((Finset.Icc 2 K).card : ℝ) * 130 := by
        rw [hS_card]; push_cast; ring
    _ ≤ (10000 * Real.sqrt (cyc5Norm z : ℝ)) * (Real.log (cyc5Norm z : ℝ) + 1) * 130 := by
        have h1 := mul_le_mul hball_le hK_card (by positivity) (by positivity)
        linarith
    _ ≤ 2000000 * Real.sqrt (cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ) + 1) := by
        have h1le : (1 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)
        have : 0 ≤ Real.sqrt (cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ) + 1) :=
          mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.log_nonneg h1le])
        nlinarith

/-- Circle-method extraction bridge: if the 4D circle integral exceeds the non-prime
prime-power error bound, then `z = p + q + r` for three primes `p, q, r : Cyc5`. -/
theorem exists_primes_of_circle_lower {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hgt : 6000000 * (cyc5Norm z : ℝ) * Real.sqrt (cyc5Norm z : ℝ) *
        (Real.log (cyc5Norm z : ℝ) + 1) ^ 4 <
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z).re) :
    ∃ p q r : Cyc5, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  classical
  rw [circle_integral_eq_weighted_rep] at hgt
  have hre : (∑ x ∈ ((primeBox z ×ˢ primeBox z) ×ˢ primeBox z).filter (fun p => p.1.1 + p.1.2 + p.2 = z),
        ((cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 : ℝ) : ℂ)).re =
      ∑ x ∈ ((primeBox z ×ˢ primeBox z) ×ˢ primeBox z).filter (fun p => p.1.1 + p.1.2 + p.2 = z),
        cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Complex.ofReal_re _
  rw [hre] at hgt
  by_contra hno
  push Not at hno
  -- Every triple in the filtered sum has at least one non-prime coordinate
  let B := primeBox z
  let NP := B.filter (fun x => 0 < cLambda x ∧ ¬ Prime x)
  let S := ((B ×ˢ B) ×ˢ B).filter (fun p => p.1.1 + p.1.2 + p.2 = z)
  have hlog_nonneg : 0 ≤ Real.log (cyc5Norm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z))
  have hL : ∀ x ∈ B, cLambda x ≤ Real.log (cyc5Norm z : ℝ) + 1 := fun x hx => by
    have h1 := cLambda_le_log_cyc5Norm x
    have h2 : Real.log (cyc5Norm x : ℝ) ≤ Real.log (cyc5Norm z : ℝ) :=
      Real.log_le_log (by exact_mod_cast cyc5Norm_pos (ne_zero_of_mem_primeBox hz hN hx))
        (by exact_mod_cast (cyc5Norm_bounds_of_mem_primeBox hz hN hx).2)
    linarith
  have hterm : ∀ x ∈ S, cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 ≤
      (if x.1.1 ∈ NP then (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 else 0) +
      (if x.1.2 ∈ NP then (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 else 0) +
      (if x.2 ∈ NP then (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 else 0) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_product] at hx
    rcases hx with ⟨⟨⟨hx1, hx2⟩, hx3⟩, hsum⟩
    by_cases hpos : 0 < cLambda x.1.1 ∧ 0 < cLambda x.1.2 ∧ 0 < cLambda x.2
    · have hnotall : ¬ Prime x.1.1 ∨ ¬ Prime x.1.2 ∨ ¬ Prime x.2 := by
        by_contra hall
        push Not at hall
        exact hno x.1.1 x.1.2 x.2 hall.1 hall.2.1 hall.2.2 hsum
      have hprod : cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by
        have h12 : cLambda x.1.1 * cLambda x.1.2 ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 2 := by
          rw [sq]; exact mul_le_mul (hL _ hx1) (hL _ hx2) (cLambda_nonneg _) (by linarith)
        calc cLambda x.1.1 * cLambda x.1.2 * cLambda x.2
            ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 2 * (Real.log (cyc5Norm z : ℝ) + 1) :=
              mul_le_mul h12 (hL _ hx3) (cLambda_nonneg _) (by positivity)
          _ = (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by ring
      rcases hnotall with h1 | h2 | h3
      · have hmem : x.1.1 ∈ NP := Finset.mem_filter.mpr ⟨hx1, hpos.1, h1⟩
        have hnonneg : (0 : ℝ) ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by positivity
        split_ifs <;> linarith
      · have hmem : x.1.2 ∈ NP := Finset.mem_filter.mpr ⟨hx2, hpos.2.1, h2⟩
        have hnonneg : (0 : ℝ) ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by positivity
        split_ifs <;> linarith
      · have hmem : x.2 ∈ NP := Finset.mem_filter.mpr ⟨hx3, hpos.2.2, h3⟩
        have hnonneg : (0 : ℝ) ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by positivity
        split_ifs <;> linarith
    · have hzero : cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 = 0 := by
        have h1 := cLambda_nonneg x.1.1
        have h2 := cLambda_nonneg x.1.2
        have h3 := cLambda_nonneg x.2
        by_cases ha : 0 < cLambda x.1.1
        · by_cases hb : 0 < cLambda x.1.2
          · have hc : cLambda x.2 = 0 := le_antisymm (not_lt.mp fun hc => hpos ⟨ha, hb, hc⟩) h3
            simp [hc]
          · have hb0 : cLambda x.1.2 = 0 := le_antisymm (not_lt.mp hb) h2
            simp [hb0]
        · have ha0 : cLambda x.1.1 = 0 := le_antisymm (not_lt.mp ha) h1
          simp [ha0]
      rw [hzero]
      have hnonneg : (0 : ℝ) ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by positivity
      split_ifs <;> linarith
  -- Bound each of the 3 indicator sums by NP.card * B.card (since the 3rd coord is uniquely determined by sum = z!)
  have hcnt1 : (S.filter (fun x => x.1.1 ∈ NP)).card ≤ NP.card * B.card := by
    have hinj : Set.InjOn (fun x : (Cyc5 × Cyc5) × Cyc5 => (x.1.1, x.1.2))
        (S.filter (fun x => x.1.1 ∈ NP) : Set ((Cyc5 × Cyc5) × Cyc5)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, S] at hx hy
      simp only [Prod.mk.injEq] at hxy
      rcases x with ⟨⟨x1, x2⟩, x3⟩; rcases y with ⟨⟨y1, y2⟩, y3⟩
      simp only at hxy hx hy
      rcases hxy with ⟨rfl, rfl⟩
      have h3 : x3 = y3 := by
        have h1 := hx.1.2; have h2 := hy.1.2
        linear_combination h1 - h2
      rw [h3]
    have hsub : (S.filter (fun x => x.1.1 ∈ NP)).image (fun x => (x.1.1, x.1.2)) ⊆ NP ×ˢ B := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product] at hx
      exact Finset.mem_product.mpr ⟨hx.2, hx.1.1.1.2⟩
    calc (S.filter (fun x => x.1.1 ∈ NP)).card
        = ((S.filter (fun x => x.1.1 ∈ NP)).image (fun x => (x.1.1, x.1.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (NP ×ˢ B).card := Finset.card_le_card hsub
      _ = NP.card * B.card := Finset.card_product NP B
  have hcnt2 : (S.filter (fun x => x.1.2 ∈ NP)).card ≤ NP.card * B.card := by
    have hinj : Set.InjOn (fun x : (Cyc5 × Cyc5) × Cyc5 => (x.1.2, x.1.1))
        (S.filter (fun x => x.1.2 ∈ NP) : Set ((Cyc5 × Cyc5) × Cyc5)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, S] at hx hy
      simp only [Prod.mk.injEq] at hxy
      rcases x with ⟨⟨x1, x2⟩, x3⟩; rcases y with ⟨⟨y1, y2⟩, y3⟩
      simp only at hxy hx hy
      rcases hxy with ⟨rfl, rfl⟩
      have h3 : x3 = y3 := by linear_combination hx.1.2 - hy.1.2
      rw [h3]
    have hsub : (S.filter (fun x => x.1.2 ∈ NP)).image (fun x => (x.1.2, x.1.1)) ⊆ NP ×ˢ B := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product] at hx
      exact Finset.mem_product.mpr ⟨hx.2, hx.1.1.1.1⟩
    calc (S.filter (fun x => x.1.2 ∈ NP)).card
        = ((S.filter (fun x => x.1.2 ∈ NP)).image (fun x => (x.1.2, x.1.1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (NP ×ˢ B).card := Finset.card_le_card hsub
      _ = NP.card * B.card := Finset.card_product NP B
  have hcnt3 : (S.filter (fun x => x.2 ∈ NP)).card ≤ NP.card * B.card := by
    have hinj : Set.InjOn (fun x : (Cyc5 × Cyc5) × Cyc5 => (x.2, x.1.1))
        (S.filter (fun x => x.2 ∈ NP) : Set ((Cyc5 × Cyc5) × Cyc5)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, S] at hx hy
      simp only [Prod.mk.injEq] at hxy
      rcases x with ⟨⟨x1, x2⟩, x3⟩; rcases y with ⟨⟨y1, y2⟩, y3⟩
      simp only at hxy hx hy
      rcases hxy with ⟨rfl, rfl⟩
      have h2 : x2 = y2 := by linear_combination hx.1.2 - hy.1.2
      rw [h2]
    have hsub : (S.filter (fun x => x.2 ∈ NP)).image (fun x => (x.2, x.1.1)) ⊆ NP ×ˢ B := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product] at hx
      exact Finset.mem_product.mpr ⟨hx.2, hx.1.1.1.1⟩
    calc (S.filter (fun x => x.2 ∈ NP)).card
        = ((S.filter (fun x => x.2 ∈ NP)).image (fun x => (x.2, x.1.1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (NP ×ˢ B).card := Finset.card_le_card hsub
      _ = NP.card * B.card := Finset.card_product NP B
  have hsum_le : ∑ x ∈ S, cLambda x.1.1 * cLambda x.1.2 * cLambda x.2 ≤
      3 * (NP.card : ℝ) * (B.card : ℝ) * (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at h1
    have hc1 : ((S.filter (fun x => x.1.1 ∈ NP)).card : ℝ) ≤ (NP.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hcnt1
    have hc2 : ((S.filter (fun x => x.1.2 ∈ NP)).card : ℝ) ≤ (NP.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hcnt2
    have hc3 : ((S.filter (fun x => x.2 ∈ NP)).card : ℝ) ≤ (NP.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hcnt3
    have hpos3 : (0 : ℝ) ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by positivity
    nlinarith
  have hNP := card_nonprime_lambda_pos_in_primeBox hz hN
  have hB := card_primeBox_le z hN
  have hfinal : 3 * (NP.card : ℝ) * (B.card : ℝ) * (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 ≤
      6000000 * (cyc5Norm z : ℝ) * Real.sqrt (cyc5Norm z : ℝ) *
        (Real.log (cyc5Norm z : ℝ) + 1) ^ 4 := by
    have hmul1 : (NP.card : ℝ) * (B.card : ℝ) ≤
        (2000000 * Real.sqrt (cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ) + 1)) * (cyc5Norm z : ℝ) :=
      mul_le_mul hNP hB (Nat.cast_nonneg _) (by positivity)
    have hpos3 : (0 : ℝ) ≤ (Real.log (cyc5Norm z : ℝ) + 1) ^ 3 := by positivity
    nlinarith
  linarith

end Cyc5Mitsui
