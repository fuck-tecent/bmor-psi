import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionBonfTailFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionLocal2FI

/-!
# Friedlander–Iwaniec (1998) — Exact Small-Prime Local Factors, `archMain`, and Off-Diagonal Tails

This module provides:
1. Exact evaluations of `localF0` and `localF2` at odd primes `p ≤ P₀` with
   `padicValNat p |gCross z₁ z₂| = 1` and `p ∤ z₁.re`:
   - `localF0 P₀ z₁ z₂ p = if (p : ℤ) ∣ z₁.norm then 1 - 1 / p else 1 - 1 / p^2`,
   - `localF2 P₀ z₁ z₂ p = (1 - 1 / p) * (1 + jacobiSym (z₁.re * z₂.re) p)`.
2. Archimedean + 2-adic main-term bounds (`archMain_nonneg`, `archMain_le`) with exact `4^k`
   cancellation and rank-1 separation (`archMain_eq_rank1_sum_integral`).
3. Divisor-moment and pair-counting bounds (`sum_divisors_pow_div_le`, `card_pairs_dvd_gCross_le`,
   `sum_offPos_divisors_pow_le`).
4. The four pair-set tail reductions (`bonfTail`, `largeTau`, `badSq`, `badRe`) reducing
   `∑_{OffPos} α(N(z₁)) α(N(z₂)) (bonfMainS2 - bonfMainS0)` to the clean `fullDensS2 - fullDensS0`
   sum over `goodOffPos` up to `(1/8) * (D₁ * √x / (576 * (Real.log x)^42))`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Exact `localF0` and `localF2` at `p ≤ P₀` with `e = 1` -/

/-- Auxiliary: if `p` is prime and `z₂ ≡ lam * z₁ (mod p)` (`lam ∈ (ZMod p)ˣ`), then
`p ∣ z₁.norm ↔ p ∣ z₂.norm`. -/
lemma dvd_norm_iff_of_ratio_mod_p {p : ℕ} (hp : p.Prime) {z₁ z₂ : GaussianInt} {lam : (ZMod p)ˣ}
    (hre : (z₂.re : ZMod p) = (lam : ZMod p) * (z₁.re : ZMod p))
    (him : (z₂.im : ZMod p) = (lam : ZMod p) * (z₁.im : ZMod p)) :
    (p : ℤ) ∣ z₁.norm ↔ (p : ℤ) ∣ z₂.norm := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hnorm : (z₂.norm : ZMod p) = (lam : ZMod p) ^ 2 * (z₁.norm : ZMod p) := by
    rw [gnorm_eq, gnorm_eq]; push_cast; rw [hre, him]; ring
  rw [hnorm]
  have hlam2 : (lam : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 lam.ne_zero
  simp [hlam2]

/-- Exact evaluation of `localF0 P₀ z₁ z₂ p` when `p ≤ P₀` is an odd prime dividing `gCross z₁ z₂`
with `p ∤ z₁.re` and primitive `z₂`. -/
theorem localF0_of_dvd_gCross {P₀ p : ℕ} {z₁ z₂ : GaussianInt}
    (hp : p.Prime) (hle : p ≤ P₀) (hz₂ : IsPrimitive z₂)
    (hdvd : (p : ℤ) ∣ gCross z₁ z₂) (hre1 : ¬ (p : ℤ) ∣ z₁.re) :
    localF0 P₀ z₁ z₂ p =
      if (p : ℤ) ∣ z₁.norm then 1 - 1 / (p : ℝ) else 1 - 1 / ((p : ℝ) ^ 2) := by
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have hz1p : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im) := fun h => hre1 h.1
  have hz2p : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im) := by
    rintro ⟨h1, h2⟩
    have hgd : p ∣ Int.gcd z₂.re z₂.im :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    rw [hz₂] at hgd; exact hp.not_dvd_one hgd
  obtain ⟨lam, hlam_re, hlam_im⟩ := exists_ratio_mod_p_of_dvd_gCross hp hz1p hz2p hdvd
  have hnorm_iff := dvd_norm_iff_of_ratio_mod_p hp hlam_re hlam_im
  unfold localF0
  by_cases hn1 : (p : ℤ) ∣ z₁.norm
  · have hn2 : (p : ℤ) ∣ z₂.norm := hnorm_iff.mp hn1
    simp only [hn1, ↓reduceIte]
    have hS_sing : localS0Factor P₀ {p} z₁ z₂ p = 0 := by
      unfold localS0Factor
      simp [hn1]
    rw [hS_sing, sub_zero]
    unfold localS0Factor
    simp only [Finset.notMem_empty, ↓reduceIte, hle, hp_pos, ↓reduceDIte]
    let : NeZero (p ^ 1) := ⟨by positivity⟩
    -- Count `w ∈ (ZMod (p^1))^2` with `¬ p ∣ (gMulModP p 1 w z₁).2.val ∧ ¬ p ∣ (gMulModP p 1 w z₂).2.val`
    have hcard : ((Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
        (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))).card : ℕ) = p * (p - 1) := by
      -- Map `ZMod (p^1)` to `ZMod p` via `ZMod.castHom`
      have hcast_eq : ∀ w : ZMod (p ^ 1) × ZMod (p ^ 1),
          ((¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
           (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val)) ↔
          (gMulModP p 1 w z₁).2 ≠ 0 := by
        intro w
        have hzero1 : ¬ p ∣ (gMulModP p 1 w z₁).2.val ↔ (gMulModP p 1 w z₁).2 ≠ 0 := by
          have hlt : (gMulModP p 1 w z₁).2.val < p := by
            simpa [pow_one] using ZMod.val_lt (gMulModP p 1 w z₁).2
          constructor
          · intro hnd h0; apply hnd; rw [h0, ZMod.val_zero]; exact dvd_zero p
          · intro hne hd
            apply hne
            have hv0 : (gMulModP p 1 w z₁).2.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
            exact ZMod.val_injective _ (by simpa [ZMod.val_zero] using hv0)
        have hzero2 : ¬ p ∣ (gMulModP p 1 w z₂).2.val ↔ (gMulModP p 1 w z₂).2 ≠ 0 := by
          have hlt : (gMulModP p 1 w z₂).2.val < p := by
            simpa [pow_one] using ZMod.val_lt (gMulModP p 1 w z₂).2
          constructor
          · intro hnd h0; apply hnd; rw [h0, ZMod.val_zero]; exact dvd_zero p
          · intro hne hd
            apply hne
            have hv0 : (gMulModP p 1 w z₂).2.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
            exact ZMod.val_injective _ (by simpa [ZMod.val_zero] using hv0)
        simp only [hn1, hn2, not_true_eq_false, false_or, hzero1, hzero2]
        -- Show `(gMulModP p 1 w z₂).2 ≠ 0 ↔ (gMulModP p 1 w z₁).2 ≠ 0` using `z₂ ≡ lam * z₁ (mod p)`
        have hrel : (gMulModP p 1 w z₂).2 =
            (((lam : ZMod p).val : ℕ) : ZMod (p ^ 1)) * (gMulModP p 1 w z₁).2 := by
          have hre1' : (z₂.re : ZMod (p ^ 1)) = (((lam : ZMod p).val : ℕ) : ZMod (p ^ 1)) * (z₁.re : ZMod (p ^ 1)) := by
            have h1 : (p : ℤ) ∣ (z₂.re - ((lam : ZMod p).val : ℤ) * z₁.re) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
              rw [ZMod.natCast_zmod_val, hlam_re]; ring
            have h2 : ((p ^ 1 : ℕ) : ℤ) ∣ (z₂.re - ((lam : ZMod p).val : ℤ) * z₁.re) := by simpa [pow_one] using h1
            have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 1)).mpr h2
            push_cast at h3; exact sub_eq_zero.mp h3
          have him1' : (z₂.im : ZMod (p ^ 1)) = (((lam : ZMod p).val : ℕ) : ZMod (p ^ 1)) * (z₁.im : ZMod (p ^ 1)) := by
            have h1 : (p : ℤ) ∣ (z₂.im - ((lam : ZMod p).val : ℤ) * z₁.im) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
              rw [ZMod.natCast_zmod_val, hlam_im]; ring
            have h2 : ((p ^ 1 : ℕ) : ℤ) ∣ (z₂.im - ((lam : ZMod p).val : ℤ) * z₁.im) := by simpa [pow_one] using h1
            have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 1)).mpr h2
            push_cast at h3; exact sub_eq_zero.mp h3
          unfold gMulModP; dsimp only; rw [hre1', him1']; ring
        have hlam_unit : IsUnit ((((lam : ZMod p).val : ℕ) : ZMod (p ^ 1))) := by
          rw [ZMod.isUnit_iff_coprime, pow_one]
          have hne0 : (lam : ZMod p) ≠ 0 := lam.ne_zero
          have hval_pos : 0 < (lam : ZMod p).val := by
            by_contra h0
            have hv0 : (lam : ZMod p).val = 0 := by omega
            exact hne0 (ZMod.val_injective _ (by simpa [ZMod.val_zero] using hv0))
          have hval_lt : (lam : ZMod p).val < p := ZMod.val_lt (lam : ZMod p)
          exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)).symm
        constructor
        · exact fun h => h.1
        · intro h1
          refine ⟨h1, ?_⟩
          rw [hrel]
          intro h0
          exact h1 (hlam_unit.mul_right_eq_zero.mp h0)
      have hfilt_eq : Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
          (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
          (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val)) =
          Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => (gMulModP p 1 w z₁).2 ≠ 0) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcast_eq w
      rw [hfilt_eq]
      -- Biject with `ZMod (p^1) × {y : ZMod (p^1) | y ≠ 0}` via `(w.1, w.1 * z₁.im + w.2 * z₁.re)`
      have hz1re_unit : IsUnit (z₁.re : ZMod (p ^ 1)) := by
        have hcop : IsCoprime z₁.re ((p ^ 1 : ℕ) : ℤ) := by
          rw [pow_one, Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
          rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right z₁.re.natAbs p) with h1 | hself
          · simpa [Int.natAbs_natCast] using h1
          · exfalso; exact hre1 (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_left z₁.re.natAbs p))
        rcases hcop with ⟨u, v, huv⟩
        refine ⟨⟨(z₁.re : ZMod (p ^ 1)), (u : ZMod (p ^ 1)), ?_, ?_⟩, rfl⟩
        · have h := congrArg (fun t : ℤ => (t : ZMod (p ^ 1))) huv
          have hp0 : (((p ^ 1 : ℕ) : ℤ) : ZMod (p ^ 1)) = 0 := by
            rw [Int.cast_natCast, ZMod.natCast_self]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_one, hp0, mul_zero, add_zero] at h
          linear_combination h
        · have h := congrArg (fun t : ℤ => (t : ZMod (p ^ 1))) huv
          have hp0 : (((p ^ 1 : ℕ) : ℤ) : ZMod (p ^ 1)) = 0 := by
            rw [Int.cast_natCast, ZMod.natCast_self]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_one, hp0, mul_zero, add_zero] at h
          linear_combination h
      rcases hz1re_unit with ⟨u_re, hu_re⟩
      have hbij : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => (gMulModP p 1 w z₁).2 ≠ 0)).card =
          ((Finset.univ : Finset (ZMod (p ^ 1))) ×ˢ
           ((Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0))).card := by
        refine Finset.card_bij (fun w _ => (w.1, (gMulModP p 1 w z₁).2)) ?_ ?_ ?_
        · intro w hw
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩
        · intro w₁ _ w₂ _ heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          unfold gMulModP at h2; dsimp only at h2
          rw [h1, ← hu_re] at h2
          have hsub : (w₁.2 - w₂.2) * (u_re : ZMod (p ^ 1)) = 0 := by linear_combination h2
          have hw2 : w₁.2 = w₂.2 := sub_eq_zero.mp (u_re.isUnit.mul_left_eq_zero.mp hsub)
          exact Prod.ext h1 hw2
        · rintro ⟨w1, y⟩ hmem
          have hy : y ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
          refine ⟨(w1, (y - w1 * (z₁.im : ZMod (p ^ 1))) * ((u_re⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1))), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            unfold gMulModP; dsimp only
            rw [← hu_re, mul_assoc, Units.inv_mul, mul_one]
            simpa [add_sub_cancel] using hy
          · refine Prod.ext rfl ?_
            unfold gMulModP; dsimp only
            rw [← hu_re, mul_assoc, Units.inv_mul, mul_one]
            ring
      rw [hbij, Finset.card_product, Finset.card_univ]
      have hcard1 : Fintype.card (ZMod (p ^ 1)) = p := by rw [ZMod.card, pow_one]
      rw [hcard1]
      congr 1
      have her : (Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0) = Finset.univ.erase 0 := by
        ext y; simp [Finset.mem_erase]
      rw [her, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard1]
    rw [hcard]
    have hp1 : 1 ≤ p := hp.one_le
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    push_cast [Nat.cast_sub hp1]
    field_simp [hp_ne]
  · have hn2 : ¬ (p : ℤ) ∣ z₂.norm := fun h => hn1 (hnorm_iff.mpr h)
    simp only [hn1, ↓reduceIte]
    rw [localS0Factor_eq_one_of_not_mem_not_dvd (Finset.notMem_empty p) hn1 hn2]
    unfold localS0Factor
    simp [hn1, hn2]

/-- Exact evaluation of `localF2 P₀ z₁ z₂ p` when `p ≤ P₀` is an odd prime with
`padicValNat p |gCross z₁ z₂| = 1`, primitive `z₂`, and `p ∤ z₁.re`:
`localF2 P₀ z₁ z₂ p = (1 - 1 / p) * (1 + jacobiSym (z₁.re * z₂.re) p)`. -/
theorem localF2_le_P0_of_exact_dvd {P₀ p : ℕ} {z₁ z₂ : GaussianInt}
    (hp : p.Prime) (hodd : Odd p) (hle : p ≤ P₀) (hz₂ : IsPrimitive z₂)
    (he1 : padicValNat p (gCross z₁ z₂).natAbs = 1)
    (hre1 : ¬ (p : ℤ) ∣ z₁.re) :
    localF2 P₀ z₁ z₂ p =
      (1 - 1 / (p : ℝ)) * (1 + (jacobiSym (z₁.re * z₂.re) p : ℝ)) := by
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcross_ne : gCross z₁ z₂ ≠ 0 := by
    intro h0
    rw [Nat.padicValNat_def, h0, Int.natAbs_zero, multiplicity_zero_right] at he1
    omega
  have hp_dvd_nat : p ∣ (gCross z₁ z₂).natAbs := by
    by_contra hnd
    have h0 : padicValNat p (gCross z₁ z₂).natAbs = 0 := by
      rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnd
    omega
  have hp2_not_dvd_nat : ¬ p ^ 2 ∣ (gCross z₁ z₂).natAbs := by
    intro hd2
    have hge : 2 ≤ padicValNat p (gCross z₁ z₂).natAbs := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
      exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hcross_ne)).mp hd2
    omega
  have hp_dvd : (p : ℤ) ∣ gCross z₁ z₂ := Int.natCast_dvd.mpr hp_dvd_nat
  have hp2_not_dvd : ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ := fun h => hp2_not_dvd_nat (Int.natCast_dvd.mp h)
  have hz1p : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im) := fun h => hre1 h.1
  have hz2p : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im) := by
    rintro ⟨h1, h2⟩
    have hgd : p ∣ Int.gcd z₂.re z₂.im :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    rw [hz₂] at hgd; exact hp.not_dvd_one hgd
  obtain ⟨lam, hlam_re, hlam_im⟩ := exists_ratio_mod_p_of_dvd_gCross hp hz1p hz2p hp_dvd
  have hnorm_iff := dvd_norm_iff_of_ratio_mod_p hp hlam_re hlam_im
  have hj_eq : jacobiSym ((lam : ZMod p).val : ℤ) p = jacobiSym (z₁.re * z₂.re) p :=
    jacobiSym_ratio_eq_re hp hlam_re hre1
  -- Key divisibility: `p^2 ∣ (b₁^2 z₂ - b₂^2 z₁)` forces `p ∣ b₁ ∧ p ∣ b₂` (since `p^2 ∤ gCross`).
  have hp2_forces_dvd : ∀ bb : ℕ × ℕ,
      ((p ^ 2 : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) →
      ((p ^ 2 : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) →
      p ∣ bb.1 ∧ p ∣ bb.2 := by
    intro bb hre him
    have hmul : ((p ^ 2 : ℕ) : ℤ) ∣ (bb.1 : ℤ) ^ 2 * gCross z₁ z₂ := by
      have hid : (bb.1 : ℤ) ^ 2 * gCross z₁ z₂ =
          z₁.re * ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) -
          z₁.im * ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) := by
        unfold gCross; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right him _) (dvd_mul_of_dvd_right hre _)
    have hd1 : p ∣ bb.1 := by
      by_contra hnd1
      have hcop : IsCoprime ((bb.1 : ℤ) ^ 2) ((p ^ 2 : ℕ) : ℤ) := by
        have hcp : IsCoprime (bb.1 : ℤ) (p : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
          rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right bb.1 p) with h1 | hself
          · simpa [Int.natAbs_natCast] using h1
          · exfalso; exact hnd1 (hself ▸ Nat.gcd_dvd_left bb.1 p)
        simpa [Nat.cast_pow] using (hcp.pow_left (m := 2)).pow_right (n := 2)
      exact hp2_not_dvd (hcop.symm.dvd_of_dvd_mul_left hmul)
    have hd2 : p ∣ bb.2 := by
      have hp_dvd_p2 : (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by norm_num)
      have hre_p := dvd_trans hp_dvd_p2 hre
      have hd1Z : (p : ℤ) ∣ (bb.1 : ℤ) := Int.natCast_dvd_natCast.mpr hd1
      have h2 : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.re := by
        have hid : (bb.2 : ℤ) ^ 2 * z₁.re = (bb.1 : ℤ) ^ 2 * z₂.re - ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) := by ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow hd1Z (by norm_num)) _) hre_p
      exact Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h2).resolve_right hre1))
    exact ⟨hd1, hd2⟩
  -- Common ZMod-p square-root count `|(ZMod p)^2 with y^2 = lam * x^2 and x ≠ 0| = (p - 1) * (1 + (lam/p))`
  have hroots : (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p))).card : ℤ) =
      1 + jacobiSym ((lam : ZMod p).val : ℤ) p := by
    have hp2 : p ≠ 2 := by rcases hodd with ⟨m, hm⟩; omega
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    have hcast_lam : ((((lam : ZMod p).val : ℤ) : ZMod p)) = (lam : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hne0 : (lam : ZMod p) ≠ 0 := lam.ne_zero
    by_cases hsq : IsSquare (lam : ZMod p)
    · rcases hsq with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hne0 hr
      have hneg_ne : -r ≠ r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination -heq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega
        exact hr_ne ((mul_eq_zero.mp h2r).resolve_left h2ne)
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p)) = {r, -r} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hneg_ne.symm]
      have hleg1 : legendreSym p ((lam : ZMod p).val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff]; · rw [hcast_lam]; exact ⟨r, hr⟩
        · rw [hcast_lam]; exact hne0
      rw [hleg1]; norm_num
    · have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro y _ hy; exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hset, Finset.card_empty]
      have hlegm1 : legendreSym p ((lam : ZMod p).val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]; rw [hcast_lam]; exact hsq
      rw [hlegm1]; norm_num
  have hmod_equiv : ∀ bb : ℕ × ℕ,
      ((p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
       (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)) ↔
      (bb.2 : ZMod p) ^ 2 = (lam : ZMod p) * (bb.1 : ZMod p) ^ 2 := by
    intro bb
    have hz1_re_ne : (z₁.re : ZMod p) ≠ 0 := fun h0 => hre1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hlam_re, hlam_im]
    constructor
    · rintro ⟨h1, _⟩
      have hfac : ((lam : ZMod p) * (bb.1 : ZMod p) ^ 2 - (bb.2 : ZMod p) ^ 2) * (z₁.re : ZMod p) = 0 := by
        linear_combination h1
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hz1_re_ne)).symm
    · intro heq
      exact ⟨by linear_combination -(z₁.re : ZMod p) * heq, by linear_combination -(z₁.im : ZMod p) * heq⟩
  set Snz := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x.1 ≠ 0 ∧ x.2 ^ 2 = (lam : ZMod p) * x.1 ^ 2)
  have hSnz_card : (Snz.card : ℝ) = ((p : ℝ) - 1) * (1 + (jacobiSym (z₁.re * z₂.re) p : ℝ)) := by
    have hbij : Snz.card =
        (((Finset.univ : Finset (ZMod p)).filter (fun x1 => x1 ≠ 0)) ×ˢ
         ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p)))).card := by
      refine Finset.card_bij (fun x _ => (x.1, x.2 * x.1⁻¹)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hx1, hsq⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [mul_pow, hsq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx1, one_pow, mul_one]
      · intro a ha b hb heq
        have ha1 : a.1 ≠ 0 := (Finset.mem_filter.mp ha).2.1
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        rw [← h1] at h2
        exact Prod.ext h1 (mul_right_cancel₀ (inv_ne_zero ha1) h2)
      · rintro ⟨x1, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx1, hy⟩
        have hx1_ne : x1 ≠ 0 := (Finset.mem_filter.mp hx1).2
        have hy_sq : y ^ 2 = (lam : ZMod p) := (Finset.mem_filter.mp hy).2
        refine ⟨(x1, y * x1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_ne, by rw [mul_pow, hy_sq]⟩,
          Prod.ext rfl (by rw [mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one])⟩
    rw [hbij, Finset.card_product]
    have hcard_nz : ((Finset.univ : Finset (ZMod p)).filter (fun x1 => x1 ≠ 0)).card = p - 1 := by
      have h1 : (Finset.univ : Finset (ZMod p)).filter (fun x1 => x1 ≠ 0) = Finset.univ.erase 0 := by
        ext x; simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    rw [hcard_nz]
    have hp1 : 1 ≤ p := hp.one_le
    have hZ : (((p - 1) * ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p))).card : ℕ) : ℤ) =
        ((p : ℤ) - 1) * (1 + jacobiSym (z₁.re * z₂.re) p) := by
      rw [Nat.cast_mul, Nat.cast_sub hp1, hroots, hj_eq]; push_cast; ring
    exact_mod_cast hZ
  -- Generic lifting of any `Smod ⊆ (ZMod p)^2` to `(range (p^2))^2` (factor `p^2`)
  have hlift : ∀ Smod : Finset (ZMod p × ZMod p),
      ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        ((bb.1 : ZMod p), (bb.2 : ZMod p)) ∈ Smod)).card = p ^ 2 * Smod.card := by
    intro Smod
    have hbij : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        ((bb.1 : ZMod p), (bb.2 : ZMod p)) ∈ Smod)).card =
        ((Finset.range p ×ˢ Finset.range p) ×ˢ Smod).card := by
      refine Finset.card_bij
        (fun bb _ => ((bb.1 / p, bb.2 / p), ((bb.1 : ZMod p), (bb.2 : ZMod p)))) ?_ ?_ ?_
      · intro bb hbb
        rcases Finset.mem_filter.mp hbb with ⟨hpr, hmem⟩
        rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [sq] using Finset.mem_range.mp hb1)),
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [sq] using Finset.mem_range.mp hb2))⟩, hmem⟩
      · intro b₁ _ b₂ _ heq
        have hq1 : b₁.1 / p = b₂.1 / p := congrArg (fun x => x.1.1) heq
        have hq2 : b₁.2 / p = b₂.2 / p := congrArg (fun x => x.1.2) heq
        have hr1 : b₁.1 % p = b₂.1 % p := by simpa [ZMod.val_natCast] using congrArg (fun x => x.2.1.val) heq
        have hr2 : b₁.2 % p = b₂.2 % p := by simpa [ZMod.val_natCast] using congrArg (fun x => x.2.2.val) heq
        exact Prod.ext
          (by rw [← Nat.div_add_mod b₁.1 p, ← Nat.div_add_mod b₂.1 p, hq1, hr1])
          (by rw [← Nat.div_add_mod b₁.2 p, ← Nat.div_add_mod b₂.2 p, hq2, hr2])
      · rintro ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hq, hr⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hq1_lt : q1 < p := Finset.mem_range.mp hq1
        have hq2_lt : q2 < p := Finset.mem_range.mp hq2
        have hr1_lt : r1.val < p := ZMod.val_lt r1
        have hr2_lt : r2.val < p := ZMod.val_lt r2
        refine ⟨(p * q1 + r1.val, p * q2 + r2.val), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by rw [sq]; nlinarith),
            Finset.mem_range.mpr (by rw [sq]; nlinarith)⟩, ?_⟩
          simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val] using hr
        · have hd1 : (p * q1 + r1.val) / p = q1 := by rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr1_lt, add_zero]
          have hd2 : (p * q2 + r2.val) / p = q2 := by rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr2_lt, add_zero]
          refine Prod.ext (Prod.ext hd1 hd2) (Prod.ext ?_ ?_)
          · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
          · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_range, ← sq]
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  unfold localF2 localS2Factor
  simp only [hp_pos, ↓reduceDIte, he1, Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte,
    pow_one, add_zero]
  by_cases hn1 : (p : ℤ) ∣ z₁.norm
  · have hn2 : (p : ℤ) ∣ z₂.norm := hnorm_iff.mp hn1
    -- Second term (`p ∈ {p}`) is empty since `p^2 ∣ ...` forces `p ∣ bb.1` contradicting `¬ p ∣ bb.1`
    have hempty : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        ((p ^ 2 : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ 2 : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro bb _ h
      rcases h with ⟨h1, _, hre, him⟩
      have hd1 := (hp2_forces_dvd bb hre him).1
      rcases h1 with hnot | hnd1
      · exact hnot ⟨hle, hn1⟩
      · exact hnd1 hd1
    have hfirst : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) =
        (Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
          ((bb.1 : ZMod p), (bb.2 : ZMod p)) ∈ Snz) := by
      ext bb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Snz, hle, hn1, hn2, and_self,
        not_true_eq_false, false_or]
      refine and_congr_right fun _ => ?_
      rw [hmod_equiv bb, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
      constructor
      · rintro ⟨h1, _, hsq⟩; exact ⟨h1, hsq⟩
      · rintro ⟨h1, hsq⟩
        refine ⟨h1, ?_, hsq⟩
        intro h2
        rw [h2, zero_pow (by norm_num)] at hsq
        exact h1 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq.symm).resolve_left lam.ne_zero))
    rw [show 1 + 1 = 2 by rfl, hempty, hfirst, hlift Snz, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero,
        Nat.cast_mul, Nat.cast_pow, hSnz_card]
    field_simp [hp_ne]; ring
  · have hn2 : ¬ (p : ℤ) ∣ z₂.norm := fun h => hn1 (hnorm_iff.mpr h)
    -- First term: `Snz ∪ {(0, 0)}`
    set Sfull := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x.2 ^ 2 = (lam : ZMod p) * x.1 ^ 2)
    have hSfull_card : (Sfull.card : ℝ) = 1 + (Snz.card : ℝ) := by
      have hsplit : Sfull = {(0, 0)} ∪ Snz := by
        ext x; simp only [Sfull, Snz, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hsq
          by_cases hx1 : x.1 = 0
          · left; rw [hx1, zero_pow (by norm_num), mul_zero, sq_eq_zero_iff] at hsq; exact Prod.ext hx1 hsq
          · right; exact ⟨hx1, hsq⟩
        · rintro (rfl | ⟨_, hsq⟩); · simp
          · exact hsq
      have hdisj : Disjoint ({(0, 0)} : Finset (ZMod p × ZMod p)) Snz := by
        rw [Finset.disjoint_singleton_left]; simp [Snz]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]; push_cast; ring
    have hfirst : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) =
        (Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
          ((bb.1 : ZMod p), (bb.2 : ZMod p)) ∈ Sfull) := by
      ext bb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfull, hn1, hn2, and_false,
        not_false_eq_true, true_or, true_and]
      exact and_congr_right fun _ => hmod_equiv bb
    -- Second term: exactly `{(p a₁, p a₂) : a₁, a₂ < p}`, i.e. `((bb.1 : ZMod p), (bb.2 : ZMod p)) ∈ {(0, 0)}`
    have hsecond : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        ((p ^ 2 : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ 2 : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) =
        (Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
          ((bb.1 : ZMod p), (bb.2 : ZMod p)) ∈ ({(0, 0)} : Finset (ZMod p × ZMod p))) := by
      ext bb
      simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, hn1, hn2, and_false,
        not_false_eq_true, true_or, true_and, ZMod.natCast_eq_zero_iff]
      refine and_congr_right fun _ => ⟨fun ⟨hre, him⟩ => hp2_forces_dvd bb hre him, fun ⟨h1, h2⟩ => ?_⟩
      have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ (bb.1 : ℤ) ^ 2 := by
        exact_mod_cast pow_dvd_pow_of_dvd h1 2
      have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (bb.2 : ℤ) ^ 2 := by
        exact_mod_cast pow_dvd_pow_of_dvd h2 2
      exact ⟨dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _),
             dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)⟩
    rw [show 1 + 1 = 2 by rfl, hfirst, hsecond, hlift Sfull, hlift {(0, 0)}, Finset.card_singleton, mul_one,
        Nat.cast_mul, Nat.cast_pow, hSfull_card, hSnz_card]
    field_simp [hp_ne]; ring

/-! ### Section 2: `archMain` Bounds and Exact Rank-1 Separation -/

lemma radIntegral_nonneg (M₀ M₁ : ℕ) : 0 ≤ radIntegral M₀ M₁ := by
  unfold radIntegral
  exact intervalIntegral.integral_nonneg (Real.sqrt_nonneg _)
    (fun r _ => radBump_nonneg (M₀ : ℝ) (M₁ : ℝ) (r ^ 2))

private lemma intervalIntegrable_of_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ C) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ⟨(intervalIntegrable_const (c := C)).1.mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound),
   (intervalIntegrable_const (c := C)).2.mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)⟩

lemma radIntegral_le (M₀ M₁ : ℕ) : radIntegral M₀ M₁ ≤ Real.sqrt (2 * (M₁ : ℝ)) := by
  unfold radIntegral
  have hmeas_step : Measurable smoothStep := by
    unfold smoothStep
    refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const (by fun_prop))
    · exact measurableSet_le measurable_id measurable_const
    · exact measurableSet_le measurable_const measurable_id
  have hmeas : Measurable (fun r : ℝ => radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2)) := by
    unfold radBump
    have hsq : Measurable (fun r : ℝ => r ^ 2) := by fun_prop
    refine Measurable.ite (measurableSet_le hsq measurable_const) measurable_const
      (Measurable.ite (measurableSet_le hsq measurable_const) (hmeas_step.comp (by fun_prop))
      (Measurable.ite (measurableSet_le hsq measurable_const) measurable_const
      (Measurable.ite (measurableSet_le hsq measurable_const) (hmeas_step.comp (by fun_prop))
        measurable_const)))
  have hint : IntervalIntegrable (fun r : ℝ => radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2))
      MeasureTheory.volume 0 (Real.sqrt (2 * (M₁ : ℝ))) :=
    intervalIntegrable_of_bound hmeas fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (radBump_nonneg _ _ _)]
      exact radBump_le_one _ _ _
  calc ∫ r in (0 : ℝ)..(Real.sqrt (2 * (M₁ : ℝ))), radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2)
      ≤ ∫ _r in (0 : ℝ)..(Real.sqrt (2 * (M₁ : ℝ))), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (Real.sqrt_nonneg _) hint intervalIntegrable_const
          (fun r _ => radBump_le_one _ _ _)
    _ = Real.sqrt (2 * (M₁ : ℝ)) := by simp

/-- Primary `w` residues modulo `8 * 4^k` matching `Im(w * z) ≡ 4^k (mod 8 * 4^k)`. -/
def validWMod2Single (k : ℕ) (z : GaussianInt) : Finset (ℕ × ℕ) :=
  let M : ℕ := 4 ^ k * 2 ^ 3
  let Qk : ℤ := 8 * (4 ^ k : ℤ)
  (Finset.range M ×ˢ Finset.range M).filter (fun w =>
    ((w.1 % 4 = 1 ∧ w.2 % 4 = 0) ∨ (w.1 % 4 = 3 ∧ w.2 % 4 = 2)) ∧
    (((w.1 : ℤ) * z.im + (w.2 : ℤ) * z.re) % Qk = (4 ^ k : ℤ)))

/-- For any primitive Gaussian integer `z` of odd norm, `validWMod2Single k z` has at most `8 * 4^k` elements. -/
lemma card_validWMod2Single_le (k : ℕ) {z : GaussianInt} (hz_odd : Odd z.norm) :
    (validWMod2Single k z).card ≤ 8 * 4 ^ k := by
  set M : ℕ := 4 ^ k * 2 ^ 3
  have hM : M = 8 * 4 ^ k := by dsimp only [M]; ring
  have hodd_coord : Odd z.re ∨ Odd z.im := by
    rw [gnorm_eq] at hz_odd
    by_contra h
    push Not at h
    rcases h.1 with ⟨a, ha⟩
    rcases h.2 with ⟨b, hb⟩
    rcases hz_odd with ⟨t, ht⟩
    have heven : z.re ^ 2 + z.im ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2) := by rw [ha, hb]; ring
    omega
  have hM_pos : 0 < M := by positivity
  rcases hodd_coord with hodd_re | hodd_im
  · -- For each `w.1 ∈ range M`, `w.2` is uniquely determined mod `M` since `gcd(z.re, M) = 1`.
    have hcop : IsCoprime z.re (M : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
      have hM_pow2 : M = 2 ^ (2 * k + 3) := by
        dsimp only [M]; rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]
      rw [hM_pow2]
      refine Nat.Coprime.pow_right _ ?_
      have h2_nd : ¬ (2 : ℤ) ∣ z.re := by rcases hodd_re with ⟨t, ht⟩; omega
      have h2_ndN : ¬ 2 ∣ z.re.natAbs := fun h => h2_nd (Int.natCast_dvd.mpr h)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndN).symm
    have hinj : Set.InjOn Prod.fst (validWMod2Single k z : Set (ℕ × ℕ)) := by
      intro w₁ hw₁ w₂ hw₂ h1
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw₁) with ⟨hpr₁, _, hc₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw₂) with ⟨hpr₂, _, hc₂⟩
      have hlt₁ : w₁.2 < M := Finset.mem_range.mp (Finset.mem_product.mp hpr₁).2
      have hlt₂ : w₂.2 < M := Finset.mem_range.mp (Finset.mem_product.mp hpr₂).2
      have hdvd : (M : ℤ) ∣ ((w₁.2 : ℤ) - (w₂.2 : ℤ)) * z.re := by
        have hMeq : (M : ℤ) = 8 * (4 ^ k : ℤ) := by exact_mod_cast hM
        rw [hMeq]
        have hmod : ((w₁.1 : ℤ) * z.im + (w₁.2 : ℤ) * z.re) ≡
            ((w₂.1 : ℤ) * z.im + (w₂.2 : ℤ) * z.re) [ZMOD (8 * (4 ^ k : ℤ))] := by
          change _ % _ = _ % _; rw [hc₁, hc₂]
        have hd := Int.modEq_iff_dvd.mp hmod.symm
        rw [h1] at hd
        simpa [sub_mul, add_sub_add_left_eq_sub] using hd
      have hdvd2 : (M : ℤ) ∣ ((w₁.2 : ℤ) - (w₂.2 : ℤ)) := hcop.symm.dvd_of_dvd_mul_right hdvd
      rcases hdvd2 with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hqne
        have ha : (M : ℤ) ≤ |(w₁.2 : ℤ) - (w₂.2 : ℤ)| := by
          rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have := Int.one_le_abs hqne; nlinarith [Nat.cast_nonneg (α := ℤ) M]
        have hb : |(w₁.2 : ℤ) - (w₂.2 : ℤ)| < (M : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [hq0, mul_zero] at hq
      exact Prod.ext h1 (by omega)
    calc (validWMod2Single k z).card
        ≤ (Finset.range M).card :=
          Finset.card_le_card_of_injOn Prod.fst (fun w hw =>
            Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1) hinj
      _ = 8 * 4 ^ k := by rw [Finset.card_range, hM]
  · -- Symmetrically, for each `w.2 ∈ range M`, `w.1` is uniquely determined mod `M`.
    have hcop : IsCoprime z.im (M : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
      have hM_pow2 : M = 2 ^ (2 * k + 3) := by
        dsimp only [M]; rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]
      rw [hM_pow2]
      refine Nat.Coprime.pow_right _ ?_
      have h2_nd : ¬ (2 : ℤ) ∣ z.im := by rcases hodd_im with ⟨t, ht⟩; omega
      have h2_ndN : ¬ 2 ∣ z.im.natAbs := fun h => h2_nd (Int.natCast_dvd.mpr h)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndN).symm
    have hinj : Set.InjOn Prod.snd (validWMod2Single k z : Set (ℕ × ℕ)) := by
      intro w₁ hw₁ w₂ hw₂ h2
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw₁) with ⟨hpr₁, _, hc₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw₂) with ⟨hpr₂, _, hc₂⟩
      have hlt₁ : w₁.1 < M := Finset.mem_range.mp (Finset.mem_product.mp hpr₁).1
      have hlt₂ : w₂.1 < M := Finset.mem_range.mp (Finset.mem_product.mp hpr₂).1
      have hdvd : (M : ℤ) ∣ ((w₁.1 : ℤ) - (w₂.1 : ℤ)) * z.im := by
        have hMeq : (M : ℤ) = 8 * (4 ^ k : ℤ) := by exact_mod_cast hM
        rw [hMeq]
        have hmod : ((w₁.1 : ℤ) * z.im + (w₁.2 : ℤ) * z.re) ≡
            ((w₂.1 : ℤ) * z.im + (w₂.2 : ℤ) * z.re) [ZMOD (8 * (4 ^ k : ℤ))] := by
          change _ % _ = _ % _; rw [hc₁, hc₂]
        have hd := Int.modEq_iff_dvd.mp hmod.symm
        rw [h2] at hd
        simpa [sub_mul, add_sub_add_right_eq_sub] using hd
      have hdvd1 : (M : ℤ) ∣ ((w₁.1 : ℤ) - (w₂.1 : ℤ)) := hcop.symm.dvd_of_dvd_mul_right hdvd
      rcases hdvd1 with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hqne
        have ha : (M : ℤ) ≤ |(w₁.1 : ℤ) - (w₂.1 : ℤ)| := by
          rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have := Int.one_le_abs hqne; nlinarith [Nat.cast_nonneg (α := ℤ) M]
        have hb : |(w₁.1 : ℤ) - (w₂.1 : ℤ)| < (M : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [hq0, mul_zero] at hq
      exact Prod.ext (by omega) h2
    calc (validWMod2Single k z).card
        ≤ (Finset.range M).card :=
          Finset.card_le_card_of_injOn Prod.snd (fun w hw =>
            Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2) hinj
      _ = 8 * 4 ^ k := by rw [Finset.card_range, hM]

lemma validWMod2_eq_inter_single (k : ℕ) (z₁ z₂ : GaussianInt) :
    validWMod2 k 3 z₁ z₂ = validWMod2Single k z₁ ∩ validWMod2Single k z₂ := by
  ext w
  unfold validWMod2 validWMod2Single
  simp only [Finset.mem_inter, Finset.mem_filter]
  tauto

lemma card_validWMod2_le (k : ℕ) {z₁ z₂ : GaussianInt} (hz₁ : Odd z₁.norm) :
    (validWMod2 k 3 z₁ z₂).card ≤ 8 * 4 ^ k := by
  rw [validWMod2_eq_inter_single]
  exact (Finset.card_le_card Finset.inter_subset_left).trans (card_validWMod2Single_le k hz₁)

lemma polarDispKernel_nonneg (δ : ℝ) (z₁ z₂ : GaussianInt) :
    0 ≤ polarDispKernel δ z₁ z₂ := by
  unfold polarDispKernel
  refine div_nonneg ?_ (Real.sqrt_nonneg _)
  exact intervalIntegral.integral_nonneg (by positivity) (fun φ _ =>
    mul_nonneg (polarAngWeight_nonneg δ _) (polarAngWeight_nonneg δ _))

lemma polarDispKernel_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    polarDispKernel δ z₁ z₂ ≤
      2 * Real.log (2 / δ) / Real.sqrt (min (z₁.norm : ℝ) (z₂.norm : ℝ)) := by
  rw [polarDispKernel_eq_rank1_integral δ z₁ z₂ hz₁ hz₂]
  set f₁ : ℝ → ℝ := fun φ => polarAngWeight δ (φ + Complex.arg (gToComplex z₁)) / Real.sqrt (Real.sqrt (z₁.norm : ℝ))
  set f₂ : ℝ → ℝ := fun φ => polarAngWeight δ (φ + Complex.arg (gToComplex z₂)) / Real.sqrt (Real.sqrt (z₂.norm : ℝ))
  have hmeas_paw : Measurable (polarAngWeight δ) := by
    unfold polarAngWeight
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    show MeasurableSet ({a : ℝ | 0 < Real.cos a} ∩ {a : ℝ | δ ≤ Real.sin a})
    exact (measurableSet_lt measurable_const Real.continuous_cos.measurable).inter
      (measurableSet_le measurable_const Real.continuous_sin.measurable)
  have hint_sq : ∀ z : GaussianInt, 0 < z.norm →
      IntervalIntegrable (fun φ => (polarAngWeight δ (φ + Complex.arg (gToComplex z)) /
        Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) := by
    intro z _
    have hmeas : Measurable (fun φ => (polarAngWeight δ (φ + Complex.arg (gToComplex z)) /
        Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2) :=
      ((hmeas_paw.comp (measurable_id.add measurable_const)).div_const _).pow_const 2
    refine intervalIntegrable_of_bound (C := ((1 / Real.sqrt δ) / Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2)
      hmeas fun φ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := polarAngWeight_le hδ0 (φ + Complex.arg (gToComplex z))
    have hnn := polarAngWeight_nonneg δ (φ + Complex.arg (gToComplex z))
    gcongr
  have hint_prod : IntervalIntegrable (fun φ => f₁ φ * f₂ φ) MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas : Measurable (fun φ => f₁ φ * f₂ φ) :=
      ((hmeas_paw.comp (measurable_id.add measurable_const)).div_const _).mul
      ((hmeas_paw.comp (measurable_id.add measurable_const)).div_const _)
    refine intervalIntegrable_of_bound
      (C := ((1 / Real.sqrt δ) / Real.sqrt (Real.sqrt (z₁.norm : ℝ))) *
            ((1 / Real.sqrt δ) / Real.sqrt (Real.sqrt (z₂.norm : ℝ)))) hmeas fun φ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (div_nonneg (polarAngWeight_nonneg δ _) (Real.sqrt_nonneg _))
      (div_nonneg (polarAngWeight_nonneg δ _) (Real.sqrt_nonneg _)))]
    exact mul_le_mul
      (div_le_div_of_nonneg_right (polarAngWeight_le hδ0 _) (Real.sqrt_nonneg _))
      (div_le_div_of_nonneg_right (polarAngWeight_le hδ0 _) (Real.sqrt_nonneg _))
      (div_nonneg (polarAngWeight_nonneg δ _) (Real.sqrt_nonneg _)) (by positivity)
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), f₁ φ ^ 2 ≤ 2 * Real.log (2 / δ) / Real.sqrt (z₁.norm : ℝ) := by
    have h := integral_polar_l2_norm_le hδ0 hδ2 {z₁} (fun _ => 1) (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hz₁)
    simpa [f₁, div_eq_mul_inv] using h
  have h2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), f₂ φ ^ 2 ≤ 2 * Real.log (2 / δ) / Real.sqrt (z₂.norm : ℝ) := by
    have h := integral_polar_l2_norm_le hδ0 hδ2 {z₂} (fun _ => 1) (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hz₂)
    simpa [f₂, div_eq_mul_inv] using h
  have hamgm : ∫ φ in (0 : ℝ)..(2 * Real.pi), f₁ φ * f₂ φ ≤
      (1 / 2 : ℝ) * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f₁ φ ^ 2) + (∫ φ in (0 : ℝ)..(2 * Real.pi), f₂ φ ^ 2)) := by
    rw [← intervalIntegral.integral_add (hint_sq z₁ hz₁) (hint_sq z₂ hz₂), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity) hint_prod
      (((hint_sq z₁ hz₁).add (hint_sq z₂ hz₂)).const_mul (1 / 2)) (fun φ _ => ?_)
    nlinarith [sq_nonneg (f₁ φ - f₂ φ)]
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hmin_pos : (0 : ℝ) < min (z₁.norm : ℝ) (z₂.norm : ℝ) := lt_min (by exact_mod_cast hz₁) (by exact_mod_cast hz₂)
  have hr1 : 2 * Real.log (2 / δ) / Real.sqrt (z₁.norm : ℝ) ≤
      2 * Real.log (2 / δ) / Real.sqrt (min (z₁.norm : ℝ) (z₂.norm : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hmin_pos) (Real.sqrt_le_sqrt (min_le_left _ _))
  have hr2 : 2 * Real.log (2 / δ) / Real.sqrt (z₂.norm : ℝ) ≤
      2 * Real.log (2 / δ) / Real.sqrt (min (z₁.norm : ℝ) (z₂.norm : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hmin_pos) (Real.sqrt_le_sqrt (min_le_right _ _))
  linarith

lemma archMain_nonneg (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ archMain k δ_ang M₀ M₁ z₁ z₂ := by
  unfold archMain
  have hrad := radIntegral_nonneg M₀ M₁
  have hpol := polarDispKernel_nonneg δ_ang z₁ z₂
  positivity

/-- Uniform pointwise bound on `archMain` with exact `4^k` cancellation:
for `z₁, z₂ ∈ gBoxAll D₀ D₁` (`1 ≤ D₀`),
`archMain k δ_ang M₀ M₁ z₁ z₂ ≤ Real.sqrt (2 * M₁) * Real.log (2 / δ_ang) / Real.sqrt D₀`. -/
theorem archMain_le {k M₀ M₁ D₀ D₁ : ℕ} {δ_ang : ℝ}
    (hδ0 : 0 < δ_ang) (hδ2 : δ_ang ≤ 1 / 2) (hD₀ : 1 ≤ D₀)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    archMain k δ_ang M₀ M₁ z₁ z₂ ≤
      Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) / Real.sqrt (D₀ : ℝ) := by
  rcases mem_gBoxAll_iff.mp hz₁ with ⟨_, hz1_odd, hz1_lo, _⟩
  rcases mem_gBoxAll_iff.mp hz₂ with ⟨_, _, hz2_lo, _⟩
  have hz1_pos : 0 < z₁.norm := by omega
  have hz2_pos : 0 < z₂.norm := by omega
  have h2adic : (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) ≤ 1 / 2 := by
    have hcard : ((validWMod2 k 3 z₁ z₂).card : ℝ) ≤ 8 * (4 ^ k : ℝ) := by
      exact_mod_cast card_validWMod2_le k hz1_odd
    have h4pos : (0 : ℝ) < (4 ^ k : ℝ) := by positivity
    calc (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2))
        ≤ (4 * (4 ^ k : ℝ)) * ((8 * (4 ^ k : ℝ)) / ((8 * (4 ^ k : ℝ)) ^ 2)) := by
          gcongr
      _ = 1 / 2 := by field_simp [h4pos.ne']; ring
  have hpol : polarDispKernel δ_ang z₁ z₂ ≤ 2 * Real.log (2 / δ_ang) / Real.sqrt (D₀ : ℝ) := by
    refine (polarDispKernel_le hδ0 hδ2 hz1_pos hz2_pos).trans ?_
    have hD0_le : (D₀ : ℝ) ≤ min (z₁.norm : ℝ) (z₂.norm : ℝ) :=
      le_min (by exact_mod_cast hz1_lo) (by exact_mod_cast hz2_lo)
    have hlog_nn : 0 ≤ Real.log (2 / δ_ang) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt hD0_le)
  unfold archMain
  have hrad_nn := radIntegral_nonneg M₀ M₁
  have hpol_nn := polarDispKernel_nonneg δ_ang z₁ z₂
  have hrad_le := radIntegral_le M₀ M₁
  have hstep1 : (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
      radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ ≤
      (1 / 2 : ℝ) * Real.sqrt (2 * (M₁ : ℝ)) * (2 * Real.log (2 / δ_ang) / Real.sqrt (D₀ : ℝ)) := by
    have h12 : (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
        radIntegral M₀ M₁ ≤ (1 / 2 : ℝ) * Real.sqrt (2 * (M₁ : ℝ)) :=
      mul_le_mul h2adic hrad_le hrad_nn (by norm_num)
    exact mul_le_mul h12 hpol hpol_nn (by positivity)
  exact hstep1.trans_eq (by ring)

/-! ### Section 3: Divisor Moments and Exact Pair-Counting Bounds -/

/-- Submultiplicativity of the divisor count function `τ(a * b) ≤ τ(a) * τ(b)` for `a, b ≥ 1`. -/
lemma divisors_card_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [Nat.card_divisors hab, Nat.card_divisors ha, Nat.card_divisors hb,
      Nat.primeFactors_mul ha hb]
  have hterm : ∀ p ∈ a.primeFactors ∪ b.primeFactors,
      (a * b).factorization p + 1 ≤ (a.factorization p + 1) * (b.factorization p + 1) := by
    intro p _
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    nlinarith
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, ((a * b).factorization p + 1)
      ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, ((a.factorization p + 1) * (b.factorization p + 1)) :=
        Finset.prod_le_prod hterm
    _ = (∏ p ∈ a.primeFactors ∪ b.primeFactors, (a.factorization p + 1)) *
        (∏ p ∈ a.primeFactors ∪ b.primeFactors, (b.factorization p + 1)) :=
        Finset.prod_mul_distrib
    _ = (∏ p ∈ a.primeFactors, (a.factorization p + 1)) *
        (∏ p ∈ b.primeFactors, (b.factorization p + 1)) := by
        congr 1
        · refine (Finset.prod_subset Finset.subset_union_left fun p hp hp_not => ?_).symm
          have h0 : a.factorization p = 0 := by
            by_contra hne
            exact hp_not (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne),
               Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne), ha⟩)
          simp [h0]
        · refine (Finset.prod_subset Finset.subset_union_right fun p hp hp_not => ?_).symm
          have h0 : b.factorization p = 0 := by
            by_contra hne
            exact hp_not (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne),
               Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne), hb⟩)
          simp [h0]

/-- Recursive divisor-harmonic moment bound: for every `r : ℕ` and `1 ≤ N`,
`∑_{n=1}^N τ(n)^r / n ≤ (Real.log N + 1) ^ (2 ^ r)`. -/
theorem sum_divisors_pow_div_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
      (Real.log (N : ℝ) + 1) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one]
    linarith [sum_inv_Icc_le_one_add_log hN]
  | succ r ih =>
    have hstep : ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (r + 1) / (n : ℝ)) ≤
        (∑ a ∈ Finset.Icc 1 N, ((a.divisors.card : ℝ) ^ r / (a : ℝ))) ^ 2 := by
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          (n.divisors.card : ℝ) ^ (r + 1) / (n : ℝ) =
          ∑ a ∈ n.divisors, ((n.divisors.card : ℝ) ^ r / (n : ℝ)) := by
        intro n _
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring
      rw [Finset.sum_congr rfl h1]
      -- Swap sums: each `(n, a)` with `a ∣ n` maps injectively to `(a, n / a) ∈ Icc 1 N × Icc 1 N`
      set P := (Finset.Icc 1 N).sigma (fun n => n.divisors)
      have hsigma : ∑ n ∈ Finset.Icc 1 N, ∑ _a ∈ n.divisors, ((n.divisors.card : ℝ) ^ r / (n : ℝ)) =
          ∑ x ∈ P, ((x.1.divisors.card : ℝ) ^ r / (x.1 : ℝ)) := by
        rw [Finset.sum_sigma]
      rw [hsigma, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      set φ : (n : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
      have hmaps : ∀ x ∈ P, φ x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
        intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hn, ha⟩
        have hn1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hn).1
        have hnN : x.1 ≤ N := (Finset.mem_Icc.mp hn).2
        have ha_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors ha
        have ha_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors ha
        have ha_le : x.2 ≤ N := (Nat.le_of_dvd (by omega) ha_dvd).trans hnN
        have hb_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
        have hb_le : x.1 / x.2 ≤ N := (Nat.div_le_self x.1 x.2).trans hnN
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩
      have hinj : Set.InjOn φ (P : Set ((n : ℕ) × ℕ)) := by
        intro x hx y hy heq
        rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨_, hxa⟩
        rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hy) with ⟨_, hya⟩
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        have hx1 : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hxa)).symm
        have hy1 : y.1 = y.2 * (y.1 / y.2) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hya)).symm
        exact Sigma.ext (by rw [hx1, hy1, hb, ha]) (heq_of_eq ha)
      have hterm_le : ∀ x ∈ P,
          (x.1.divisors.card : ℝ) ^ r / (x.1 : ℝ) ≤
          ((φ x).1.divisors.card : ℝ) ^ r / ((φ x).1 : ℝ) * (((φ x).2.divisors.card : ℝ) ^ r / ((φ x).2 : ℝ)) := by
        intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hn, ha⟩
        have hn1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hn).1
        have ha_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors ha
        have ha_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors ha
        have hb_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
        have hfac : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' ha_dvd).symm
        have htauN : x.1.divisors.card ≤ x.2.divisors.card * (x.1 / x.2).divisors.card := by
          have hmul := divisors_card_mul_le (a := x.2) (b := x.1 / x.2) (by omega) (by omega)
          rwa [← hfac] at hmul
        have htau : (x.1.divisors.card : ℝ) ≤ (x.2.divisors.card : ℝ) * ((x.1 / x.2).divisors.card : ℝ) := by
          exact_mod_cast htauN
        have htau_r : (x.1.divisors.card : ℝ) ^ r ≤
            (x.2.divisors.card : ℝ) ^ r * ((x.1 / x.2).divisors.card : ℝ) ^ r := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) htau r
        have hx1R : (x.1 : ℝ) = (x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ) := by exact_mod_cast hfac
        rw [hx1R]
        calc (x.1.divisors.card : ℝ) ^ r / ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ))
            ≤ ((x.2.divisors.card : ℝ) ^ r * ((x.1 / x.2).divisors.card : ℝ) ^ r) /
                ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right htau_r (by positivity)
          _ = ((x.2.divisors.card : ℝ) ^ r / (x.2 : ℝ)) *
              (((x.1 / x.2).divisors.card : ℝ) ^ r / ((x.1 / x.2 : ℕ) : ℝ)) := by ring
      calc ∑ x ∈ P, ((x.1.divisors.card : ℝ) ^ r / (x.1 : ℝ))
          ≤ ∑ x ∈ P, (((φ x).1.divisors.card : ℝ) ^ r / ((φ x).1 : ℝ) *
              (((φ x).2.divisors.card : ℝ) ^ r / ((φ x).2 : ℝ))) := Finset.sum_le_sum hterm_le
        _ = ∑ y ∈ P.image φ, ((y.1.divisors.card : ℝ) ^ r / (y.1 : ℝ) *
              ((y.2.divisors.card : ℝ) ^ r / (y.2 : ℝ))) :=
            (Finset.sum_image (f := fun y : ℕ × ℕ => (y.1.divisors.card : ℝ) ^ r / (y.1 : ℝ) *
              ((y.2.divisors.card : ℝ) ^ r / (y.2 : ℝ))) hinj).symm
        _ ≤ ∑ y ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((y.1.divisors.card : ℝ) ^ r / (y.1 : ℝ) *
              ((y.2.divisors.card : ℝ) ^ r / (y.2 : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
    have hnn : (0 : ℝ) ≤ ∑ a ∈ Finset.Icc 1 N, ((a.divisors.card : ℝ) ^ r / (a : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (r + 1) / (n : ℝ))
        ≤ (∑ a ∈ Finset.Icc 1 N, ((a.divisors.card : ℝ) ^ r / (a : ℝ))) ^ 2 := hstep
      _ ≤ ((Real.log (N : ℝ) + 1) ^ (2 ^ r)) ^ 2 := pow_le_pow_left₀ hnn ih 2
      _ = (Real.log (N : ℝ) + 1) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

/-- Direct power-sum bound `∑_{n=1}^N τ(n)^r ≤ N * (Real.log N + 1) ^ (2 ^ r)` for `1 ≤ N`. -/
theorem sum_divisors_pow_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r) ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ (2 ^ r) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      (n.divisors.card : ℝ) ^ r ≤ (N : ℝ) * ((n.divisors.card : ℝ) ^ r / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    rw [mul_div_assoc', le_div_iff₀ hn_pos, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  calc ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r)
      ≤ ∑ n ∈ Finset.Icc 1 N, ((N : ℝ) * ((n.divisors.card : ℝ) ^ r / (n : ℝ))) := Finset.sum_le_sum h1
    _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r / (n : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) ^ (2 ^ r) :=
        mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le r hN) (by positivity)

/-- Cardinality of `gBoxAll D₀ D₁`: at most `16 * D₁` for `1 ≤ D₁`. -/
lemma card_gBoxAll_le {D₀ D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (gBoxAll D₀ D₁).card ≤ 16 * D₁ := by
  set L := Nat.sqrt D₁
  have hsub : gBoxAll D₀ D₁ ⊆ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image
      (fun ab => (⟨ab.1, ab.2⟩ : GaussianInt)) := by
    intro z hz
    have hhi : z.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz).2.2.2
    have hre : z.re.natAbs ≤ L := Nat.le_sqrt.mpr (by
      have : (z.re.natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
        rw [Int.natAbs_sq]; rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.im]
      exact_mod_cast (by simpa [sq] using this : (z.re.natAbs * z.re.natAbs : ℤ) ≤ (D₁ : ℤ)))
    have him : z.im.natAbs ≤ L := Nat.le_sqrt.mpr (by
      have : (z.im.natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
        rw [Int.natAbs_sq]; rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.re]
      exact_mod_cast (by simpa [sq] using this : (z.im.natAbs * z.im.natAbs : ℤ) ≤ (D₁ : ℤ)))
    refine Finset.mem_image.mpr ⟨(z.re, z.im), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, rfl⟩
    · constructor <;> omega
    · constructor <;> omega
  have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hL2 : L ^ 2 ≤ D₁ := Nat.sqrt_le' D₁
  have hcardI : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  calc (gBoxAll D₀ D₁).card
      ≤ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image _).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).card := Finset.card_image_le
    _ = (2 * L + 1) * (2 * L + 1) := by rw [Finset.card_product, hcardI]
    _ ≤ 16 * D₁ := by nlinarith

/-- For any fixed primitive `z₁ ∈ gBoxAll D₀ D₁` (`1 ≤ D₀`, `D₁ ≤ 2 * D₀`) and any fixed `c : ℤ`,
there are at most `9` points `z₂ ∈ gBoxAll D₀ D₁` with `gCross z₁ z₂ = c`. -/
lemma card_z2_of_gCross_eq_le {D₀ D₁ : ℕ} (hD₀ : 1 ≤ D₀) (hD12 : D₁ ≤ 2 * D₀)
    {z₁ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (c : ℤ) :
    ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)).card ≤ 9 := by
  set F := (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz0_box : z₀ ∈ gBoxAll D₀ D₁ := (Finset.mem_filter.mp hz₀).1
    have hz0_c : gCross z₁ z₀ = c := (Finset.mem_filter.mp hz₀).2
    have hz1_prim : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
    have hz1_lo : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
    have hz0_hi : z₀.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz0_box).2.2.2
    have hsub : F ⊆ (Finset.Icc (-4 : ℤ) 4).image (fun t => ⟨z₀.re + t * z₁.re, z₀.im + t * z₁.im⟩) := by
      intro z₂ hz₂
      have hz2_box : z₂ ∈ gBoxAll D₀ D₁ := (Finset.mem_filter.mp hz₂).1
      have hz2_c : gCross z₁ z₂ = c := (Finset.mem_filter.mp hz₂).2
      have hz2_hi : z₂.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz2_box).2.2.2
      -- `z₁.re * (z₂.im - z₀.im) = z₁.im * (z₂.re - z₀.re)` with `gcd(z₁.re, z₁.im) = 1`
      have hlin : z₁.re * (z₂.im - z₀.im) = z₁.im * (z₂.re - z₀.re) := by
        unfold gCross at hz0_c hz2_c; linarith
      have hcop : IsCoprime z₁.re z₁.im := by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact hz1_prim
      have hdvd_re : z₁.re ∣ (z₂.re - z₀.re) := by
        have h1 : z₁.re ∣ z₁.im * (z₂.re - z₀.re) := ⟨z₂.im - z₀.im, by linarith⟩
        exact hcop.dvd_of_dvd_mul_left h1
      have hdvd_im : z₁.im ∣ (z₂.im - z₀.im) := by
        have h1 : z₁.im ∣ z₁.re * (z₂.im - z₀.im) := ⟨z₂.re - z₀.re, by linarith⟩
        exact hcop.symm.dvd_of_dvd_mul_left h1
      -- Common integer quotient `t`
      have hex_t : ∃ t : ℤ, z₂.re - z₀.re = t * z₁.re ∧ z₂.im - z₀.im = t * z₁.im := by
        by_cases hre0 : z₁.re = 0
        · rcases hdvd_im with ⟨t, ht⟩
          refine ⟨t, ?_, by linarith⟩
          rw [hre0, mul_zero]
          have : z₁.im ≠ 0 := by
            intro hi0; have h0 : z₁.norm = 0 := by rw [gnorm_eq, hre0, hi0]; norm_num
            omega
          rw [hre0, zero_mul] at hlin
          exact (mul_eq_zero.mp hlin.symm).resolve_left this
        · rcases hdvd_re with ⟨t, ht⟩
          refine ⟨t, by linarith, ?_⟩
          have hmul : z₁.re * (z₂.im - z₀.im) = z₁.re * (t * z₁.im) := by
            rw [hlin, ht]; ring
          exact mul_left_cancel₀ hre0 hmul
      rcases hex_t with ⟨t, htre, htim⟩
      have hdiff_norm : t ^ 2 * z₁.norm = (z₂.re - z₀.re) ^ 2 + (z₂.im - z₀.im) ^ 2 := by
        rw [htre, htim, gnorm_eq]; ring
      have hdiff_le : (z₂.re - z₀.re) ^ 2 + (z₂.im - z₀.im) ^ 2 ≤ 4 * (D₁ : ℤ) := by
        rw [gnorm_eq] at hz0_hi hz2_hi
        nlinarith [sq_nonneg (z₂.re + z₀.re), sq_nonneg (z₂.im + z₀.im)]
      have ht2 : t ^ 2 ≤ 8 := by nlinarith
      have ht_mem : t ∈ Finset.Icc (-4 : ℤ) 4 := by
        rw [Finset.mem_Icc]; constructor <;> nlinarith
      exact Finset.mem_image.mpr ⟨t, ht_mem, by ext <;> dsimp only <;> linarith⟩
    calc F.card ≤ ((Finset.Icc (-4 : ℤ) 4).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-4 : ℤ) 4).card := Finset.card_image_le
      _ = 9 := by decide
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Upper bound on `|gCross z₁ z₂|` for `z₁, z₂ ∈ gBoxAll D₀ D₁`: `|gCross z₁ z₂| ≤ D₁`. -/
lemma gCross_natAbs_le {D₀ D₁ : ℕ} {z₁ z₂ : GaussianInt}
    (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    (gCross z₁ z₂).natAbs ≤ D₁ := by
  have h1 := (mem_gBoxAll_iff.mp hz₁).2.2.2
  have h2 := (mem_gBoxAll_iff.mp hz₂).2.2.2
  have hsq : (gCross z₁ z₂) ^ 2 ≤ z₁.norm * z₂.norm := by
    unfold gCross; rw [gnorm_eq, gnorm_eq]
    nlinarith [sq_nonneg (z₁.re * z₂.re + z₁.im * z₂.im)]
  have hsq2 : ((gCross z₁ z₂).natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]
    have hnn1 := gnorm_nonneg z₁
    have hnn2 := gnorm_nonneg z₂
    nlinarith
  have hnat : (gCross z₁ z₂).natAbs ^ 2 ≤ D₁ ^ 2 := by exact_mod_cast hsq2
  nlinarith

/-- Master divisor-multiple pair-counting bound: for ANY `m ≥ 1`, `1 ≤ D₀ ≤ D₁ ≤ 2 * D₀`,
the number of pairs `(z₁, z₂) ∈ gBoxAll D₀ D₁ × gBoxAll D₀ D₁` with `gCross z₁ z₂ ≠ 0` and
`(m : ℤ) ∣ gCross z₁ z₂` is at most `288 * D₁^2 / m` (in `ℝ`). -/
theorem card_pairs_dvd_gCross_le {D₀ D₁ m : ℕ} (hD₀ : 1 ≤ D₀) (hD01 : D₀ ≤ D₁)
    (hD12 : D₁ ≤ 2 * D₀) (hm : 1 ≤ m) :
    ((((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ gCross zz.1 zz.2)).card : ℕ) : ℝ) ≤
      288 * (D₁ : ℝ) ^ 2 / (m : ℝ) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD01
  set S := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ gCross zz.1 zz.2)
  have hfib : S.card = ∑ z₁ ∈ gBoxAll D₀ D₁,
      ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0 ∧ (m : ℤ) ∣ gCross z₁ z₂)).card := by
    have h1 : S.card = ∑ z₁ ∈ gBoxAll D₀ D₁, (S.filter (fun zz => zz.1 = z₁)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext zz; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro h; exact ⟨zz.1, (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro zz h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
    refine Finset.card_bij (fun zz _ => zz.2) ?_ ?_ ?_
    · intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨hS, rfl⟩
      rcases Finset.mem_filter.mp hS with ⟨hpr, hne, hd⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpr).2, hne, hd⟩
    · intro a ha b hb heq
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
    · intro z₂ hz₂
      rcases Finset.mem_filter.mp hz₂ with ⟨hz2B, hne, hd⟩
      exact ⟨(z₁, z₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz2B⟩, hne, hd⟩, rfl⟩, rfl⟩
  -- For each `z₁`, the values of `gCross z₁ z₂` lie in `C = {± k * m : 1 ≤ k ≤ D₁ / m}`, cardinality `≤ 2 * (D₁ / m)`
  set K := D₁ / m
  set C : Finset ℤ := (Finset.Icc 1 K).image (fun k : ℕ => ((k * m : ℕ) : ℤ)) ∪
      (Finset.Icc 1 K).image (fun k : ℕ => -((k * m : ℕ) : ℤ))
  have hC_card : C.card ≤ 2 * K := by
    calc C.card ≤ ((Finset.Icc 1 K).image (fun k : ℕ => ((k * m : ℕ) : ℤ))).card +
                  ((Finset.Icc 1 K).image (fun k : ℕ => -((k * m : ℕ) : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by rw [Nat.card_Icc]; omega
  have hper_z1 : ∀ z₁ ∈ gBoxAll D₀ D₁,
      ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0 ∧ (m : ℤ) ∣ gCross z₁ z₂)).card ≤ 18 * K := by
    intro z₁ hz₁
    have hsub : (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0 ∧ (m : ℤ) ∣ gCross z₁ z₂) ⊆
        C.biUnion (fun c => (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)) := by
      intro z₂ hz₂
      rcases Finset.mem_filter.mp hz₂ with ⟨hz2B, hne, hd⟩
      have habs_le : (gCross z₁ z₂).natAbs ≤ D₁ := gCross_natAbs_le hz₁ hz2B
      have habs_pos : 1 ≤ (gCross z₁ z₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
      have hd_nat : m ∣ (gCross z₁ z₂).natAbs := Int.natCast_dvd.mp hd
      set k := (gCross z₁ z₂).natAbs / m
      have hk_mul : k * m = (gCross z₁ z₂).natAbs := Nat.div_mul_cancel hd_nat
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd habs_pos hd_nat) hm
      have hkK : k ≤ K := Nat.div_le_div_right habs_le
      refine Finset.mem_biUnion.mpr ⟨gCross z₁ z₂, ?_, Finset.mem_filter.mpr ⟨hz2B, rfl⟩⟩
      by_cases hnn : 0 ≤ gCross z₁ z₂
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, ?_⟩)
        rw [hk_mul, Int.natAbs_of_nonneg hnn]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, ?_⟩)
        rw [hk_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
        ring
    calc _ ≤ (C.biUnion (fun c => (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, 9 := Finset.sum_le_sum fun c _ => card_z2_of_gCross_eq_le hD₀ hD12 hz₁ c
      _ = C.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * K) * 9 := Nat.mul_le_mul_right 9 hC_card
      _ = 18 * K := by ring
  have hS_nat : S.card ≤ (16 * D₁) * (18 * K) := by
    rw [hfib]
    calc ∑ z₁ ∈ gBoxAll D₀ D₁, _
        ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, (18 * K) := Finset.sum_le_sum hper_z1
      _ = (gBoxAll D₀ D₁).card * (18 * K) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (16 * D₁) * (18 * K) := Nat.mul_le_mul_right _ (card_gBoxAll_le hD₁)
  have hKR : (K : ℝ) ≤ (D₁ : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
    exact_mod_cast Nat.div_mul_le_self D₁ m
  have hSR : (S.card : ℝ) ≤ (16 * (D₁ : ℝ)) * (18 * (K : ℝ)) := by exact_mod_cast hS_nat
  calc (S.card : ℝ) ≤ (16 * (D₁ : ℝ)) * (18 * (K : ℝ)) := hSR
    _ ≤ (16 * (D₁ : ℝ)) * (18 * ((D₁ : ℝ) / (m : ℝ))) := by gcongr
    _ = 288 * (D₁ : ℝ) ^ 2 / (m : ℝ) := by ring

/-- Divisor-moment sum over nonzero-cross pairs `(z₁, z₂) ∈ gBoxAll D₀ D₁ × gBoxAll D₀ D₁`:
`∑_{gCross ≠ 0} τ(|gCross|)^r ≤ 288 * D₁^2 * (Real.log D₁ + 1) ^ (2 ^ r)`. -/
theorem sum_nonzero_gCross_divisors_pow_le (r : ℕ) {D₀ D₁ : ℕ}
    (hD₀ : 1 ≤ D₀) (hD01 : D₀ ≤ D₁) (hD12 : D₁ ≤ 2 * D₀) :
    ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 ≠ 0),
        ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ r ≤
      288 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ (2 ^ r) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD01
  set S := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 ≠ 0)
  -- Partition `S` by `z₁`, then by `n = |gCross z₁ z₂| ∈ Icc 1 D₁` (at most `18` points `z₂` per `(z₁, n)`).
  have hfib : ∑ zz ∈ S, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ r =
      ∑ z₁ ∈ gBoxAll D₀ D₁,
        ∑ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0),
          ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ r := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z₁ _ => by rw [Finset.sum_filter]
  rw [hfib]
  have hper_z1 : ∀ z₁ ∈ gBoxAll D₀ D₁,
      ∑ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0),
          ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ r ≤
        18 * ∑ n ∈ Finset.Icc 1 D₁, ((n.divisors.card : ℝ) ^ r) := by
    intro z₁ hz₁
    have hmap : ∀ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0),
        (gCross z₁ z₂).natAbs ∈ Finset.Icc 1 D₁ := fun z₂ hz₂ => by
      rcases Finset.mem_filter.mp hz₂ with ⟨hz2B, hne⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne), gCross_natAbs_le hz₁ hz2B⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hconst : ∑ z₂ ∈ ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0)).filter
        (fun z₂ => (gCross z₁ z₂).natAbs = n), ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ r =
        ((((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0)).filter
          (fun z₂ => (gCross z₁ z₂).natAbs = n)).card : ℝ) * ((n.divisors.card : ℝ) ^ r) := by
      have h1 : ∀ z₂ ∈ ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0)).filter
          (fun z₂ => (gCross z₁ z₂).natAbs = n),
          ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ r = ((n.divisors.card : ℝ) ^ r) := by
        intro z₂ hz₂; rw [(Finset.mem_filter.mp hz₂).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard18 : (((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0)).filter
        (fun z₂ => (gCross z₁ z₂).natAbs = n)).card ≤ 18 := by
      have hsub : ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ ≠ 0)).filter
          (fun z₂ => (gCross z₁ z₂).natAbs = n) ⊆
          (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = (n : ℤ)) ∪
          (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = -(n : ℤ)) := by
        intro z₂ hz₂
        rcases Finset.mem_filter.mp hz₂ with ⟨hz₂', hn_eq⟩
        have hz2B := (Finset.mem_filter.mp hz₂').1
        rcases Int.natAbs_eq (gCross z₁ z₂) with hpos | hneg
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz2B, by omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz2B, by omega⟩)
      calc _ ≤ ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = (n : ℤ)) ∪
                (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = -(n : ℤ))).card := Finset.card_le_card hsub
        _ ≤ ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = (n : ℤ))).card +
            ((gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = -(n : ℤ))).card := Finset.card_union_le _ _
        _ ≤ 9 + 9 := Nat.add_le_add (card_z2_of_gCross_eq_le hD₀ hD12 hz₁ (n : ℤ))
              (card_z2_of_gCross_eq_le hD₀ hD12 hz₁ (-(n : ℤ)))
        _ = 18 := by norm_num
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard18) (by positivity)
  calc ∑ z₁ ∈ gBoxAll D₀ D₁, _
      ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, (18 * ∑ n ∈ Finset.Icc 1 D₁, ((n.divisors.card : ℝ) ^ r)) :=
        Finset.sum_le_sum hper_z1
    _ = ((gBoxAll D₀ D₁).card : ℝ) * (18 * ∑ n ∈ Finset.Icc 1 D₁, ((n.divisors.card : ℝ) ^ r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16 * (D₁ : ℝ)) * (18 * ((D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ (2 ^ r))) := by
        refine mul_le_mul (by exact_mod_cast card_gBoxAll_le hD₁)
          (mul_le_mul_of_nonneg_left (sum_divisors_pow_le r hD₁) (by norm_num))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = 288 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ (2 ^ r) := by ring

/-! ### Section 4: Pair-Set Tail Bounds (`bonfTail`, `largeTau`, `badSq`, `badRe`) -/

/-- Cardinality of pairs `(z₁, z₂) ∈ gBoxAll D₀ D₁ × gBoxAll D₀ D₁` with `m ∣ z₁.re ∧ m ∣ z₂.re`
for `1 ≤ m`: at most `64 * D₁^2 / m^2` (for `m ≤ Nat.sqrt D₁`) and `0` for `m > Nat.sqrt D₁`
(since `z.re` is odd, hence nonzero, for primary/odd-norm `z`, wait: for `z ∈ gBoxAll`, `z.re` can be `0`
only when `z = ± i`, which has `z.norm = 1`; so for `2 ≤ D₀`, `z.re ≠ 0` if `z.re` odd? No, `z = 0 + b i`
is primitive only if `|b| = 1`, `z.norm = 1`! So for `2 ≤ D₀`, EVERY `z ∈ gBoxAll D₀ D₁` has `z.re ≠ 0`!). -/
lemma gBoxAll_re_ne_zero {D₀ D₁ : ℕ} (hD₀ : 2 ≤ D₀) {z : GaussianInt} (hz : z ∈ gBoxAll D₀ D₁) :
    z.re ≠ 0 := by
  rcases mem_gBoxAll_iff.mp hz with ⟨hprim, _, hlo, _⟩
  intro h0
  have hg : z.im.natAbs = 1 := by
    have := hprim
    unfold IsPrimitive at this
    rw [h0, Int.gcd_zero_left] at this
    exact this
  have hnorm : z.norm = 1 := by
    rw [gnorm_eq, h0, zero_pow (by norm_num), zero_add, ← Int.natAbs_sq, hg]; norm_num
  omega

lemma card_gBoxAll_re_dvd_le {D₀ D₁ m : ℕ} (hD₀ : 2 ≤ D₀) (hD01 : D₀ ≤ D₁) (hm : 1 ≤ m) :
    (((gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)).card : ℝ) ≤ 16 * (D₁ : ℝ) / (m : ℝ) := by
  set L := Nat.sqrt D₁
  have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hL2 : L ^ 2 ≤ D₁ := Nat.sqrt_le' D₁
  set K := L / m
  set X : Finset ℤ := (Finset.Icc 1 K).image (fun k : ℕ => ((k * m : ℕ) : ℤ)) ∪
      (Finset.Icc 1 K).image (fun k : ℕ => -((k * m : ℕ) : ℤ))
  have hX_card : X.card ≤ 2 * K := by
    calc X.card ≤ ((Finset.Icc 1 K).image (fun k : ℕ => ((k * m : ℕ) : ℤ))).card +
                  ((Finset.Icc 1 K).image (fun k : ℕ => -((k * m : ℕ) : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by rw [Nat.card_Icc]; omega
  have hsub : (gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re) ⊆
      (X ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun ab => (⟨ab.1, ab.2⟩ : GaussianInt)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzB, hd⟩
    have hhi := (mem_gBoxAll_iff.mp hzB).2.2.2
    have hre_ne := gBoxAll_re_ne_zero hD₀ hzB
    have hre_le : z.re.natAbs ≤ L := Nat.le_sqrt.mpr (by
      have : (z.re.natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
        rw [Int.natAbs_sq]; rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.im]
      exact_mod_cast (by simpa [sq] using this : (z.re.natAbs * z.re.natAbs : ℤ) ≤ (D₁ : ℤ)))
    have him_le : z.im.natAbs ≤ L := Nat.le_sqrt.mpr (by
      have : (z.im.natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
        rw [Int.natAbs_sq]; rw [gnorm_eq] at hhi; nlinarith [sq_nonneg z.re]
      exact_mod_cast (by simpa [sq] using this : (z.im.natAbs * z.im.natAbs : ℤ) ≤ (D₁ : ℤ)))
    have hd_nat : m ∣ z.re.natAbs := Int.natCast_dvd.mp hd
    have hpos : 1 ≤ z.re.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hre_ne)
    set k := z.re.natAbs / m
    have hk_mul : k * m = z.re.natAbs := Nat.div_mul_cancel hd_nat
    have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hpos hd_nat) hm
    have hkK : k ≤ K := Nat.div_le_div_right hre_le
    refine Finset.mem_image.mpr ⟨(z.re, z.im), Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    by_cases hnn : 0 ≤ z.re
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, ?_⟩)
      rw [hk_mul, Int.natAbs_of_nonneg hnn]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, ?_⟩)
      rw [hk_mul, Int.ofNat_natAbs_of_nonpos (by omega)]; ring
  have hcardI : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  have hcard_nat : ((gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)).card ≤ (2 * K) * (2 * L + 1) := by
    calc _ ≤ ((X ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image _).card := Finset.card_le_card hsub
      _ ≤ (X ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).card := Finset.card_image_le
      _ = X.card * (2 * L + 1) := by rw [Finset.card_product, hcardI]
      _ ≤ (2 * K) * (2 * L + 1) := Nat.mul_le_mul_right _ hX_card
  have hKR : (K : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
    exact_mod_cast Nat.div_mul_le_self L m
  have hL_le : (L : ℝ) ^ 2 ≤ (D₁ : ℝ) := by exact_mod_cast hL2
  have h2L : (2 * (L : ℝ) + 1) ≤ 3 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  calc (((gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)).card : ℝ)
      ≤ (2 * (K : ℝ)) * (2 * (L : ℝ) + 1) := by exact_mod_cast hcard_nat
    _ ≤ (2 * ((L : ℝ) / (m : ℝ))) * (3 * (L : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKR (by norm_num)) h2L (by positivity) (by positivity)
    _ = 6 * ((L : ℝ) ^ 2) / (m : ℝ) := by ring
    _ ≤ 16 * (D₁ : ℝ) / (m : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity); nlinarith

/-- Tail-sum bound for `∑_{s > Q} 1 / s^2 ≤ 2 / Q` (for `1 ≤ Q ≤ N`). -/
lemma sum_inv_sq_Ioc_le {Q N : ℕ} (hQ : 1 ≤ Q) :
    ∑ s ∈ Finset.Ioc Q N, (1 / ((s : ℝ) ^ 2)) ≤ 2 / (Q : ℝ) := by
  by_cases hle : N ≤ Q
  · have hempty : Finset.Ioc Q N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]; positivity
  · have hQlt : Q < N := by omega
    by_cases hQ1 : Q = 1
    · subst hQ1
      have hsub : Finset.Ioc 1 N = Finset.Icc 2 N := by ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hsub]
      have h1 : ∀ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have h2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
        rw [hcast, div_sub_div _ _ (by linarith) hn_pos.ne', div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have htele : ∀ M : ℕ, 2 ≤ M → ∑ n ∈ Finset.Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 1
          · subst hm; norm_num
          · have hm2 : 2 ≤ m := by omega
            have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hm2]
            simp only [Nat.add_sub_cancel]; ring
      calc ∑ n ∈ Finset.Icc 2 N, (1 / ((n : ℝ) ^ 2))
          ≤ ∑ n ∈ Finset.Icc 2 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum h1
        _ = 1 - 1 / (N : ℝ) := htele N (by omega)
        _ ≤ 2 / (1 : ℝ) := by
            have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
            linarith
    · have h1 : ∀ n ∈ Finset.Ioc Q N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have h2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have h2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
        rw [hcast, div_sub_div _ _ (by linarith) hn_pos.ne', div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have htele : ∀ M : ℕ, Q < M →
          ∑ n ∈ Finset.Ioc Q M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (Q : ℝ) - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = Q
          · subst hm
            have hsing : Finset.Ioc m (m + 1) = {m + 1} := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            rw [hsing, Finset.sum_singleton, Nat.add_sub_cancel]
          · have hIoc : Finset.Ioc Q (m + 1) = insert (m + 1) (Finset.Ioc Q m) := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih (by omega)]
            simp only [Nat.add_sub_cancel]; ring
      calc ∑ n ∈ Finset.Ioc Q N, (1 / ((n : ℝ) ^ 2))
          ≤ ∑ n ∈ Finset.Ioc Q N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum h1
        _ = 1 / (Q : ℝ) - 1 / (N : ℝ) := htele N hQlt
        _ ≤ 2 / (Q : ℝ) := by
            have h1' : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
            have h2' : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
            have h2Q : 2 / (Q : ℝ) = 2 * (1 / (Q : ℝ)) := by ring
            linarith

/-- Generic Cauchy-Schwarz tail bound on any bad subset `B ⊆ OffPos` with `gCross ≠ 0`:
`∑_{zz ∈ B} (τ(|gCross|)^2 + 1) ≤ √(|B|) * (34 * D₁ * (log D₁ + 1)^8 + √(|B|))`. -/
theorem sum_bad_subset_divisors_sq_le {D₀ D₁ : ℕ} (hD₀ : 1 ≤ D₀) (hD01 : D₀ ≤ D₁) (hD12 : D₁ ≤ 2 * D₀)
    {B : Finset (GaussianInt × GaussianInt)}
    (hB : B ⊆ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 ≠ 0)) :
    ∑ zz ∈ B, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      Real.sqrt (B.card : ℝ) * (17 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 8) + (B.card : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  gcongr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ))
    (fun zz => ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h4 : ∑ zz ∈ B, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) ^ 2 ≤
      288 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16 := by
    have hpow : ∀ zz ∈ B, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) ^ 2 =
        ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 4 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpow]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)).trans
      (by simpa [show (2 : ℕ) ^ 4 = 16 by norm_num] using sum_nonzero_gCross_divisors_pow_le 4 hD₀ hD01 hD12)
  have hsq : (∑ zz ∈ B, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) ^ 2 ≤
      (B.card : ℝ) * (288 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16) :=
    hcs.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
      Real.sqrt_mul (by positivity)] at hsqrt
  have hD1_1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast (le_trans hD₀ hD01)
  have hlog_nn : 0 ≤ Real.log (D₁ : ℝ) + 1 := by linarith [Real.log_nonneg hD1_1]
  have h288 : Real.sqrt (288 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16) ≤
      17 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 8 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (17 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 8) ^ 2 =
        289 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16 := by ring
    rw [this]; nlinarith [sq_nonneg (D₁ : ℝ), pow_nonneg hlog_nn 16]
  exact hsqrt.trans (mul_le_mul_of_nonneg_left h288 (Real.sqrt_nonneg _))

/-- Cardinality of `badSq(Q_sq) = {zz ∈ NonzeroCross : ∃ s > Q_sq, s^2 ∣ gCross}` is at most
`576 * D₁^2 / Q_sq`. -/
theorem card_badSq_le {D₀ D₁ Q_sq : ℕ} (hD₀ : 1 ≤ D₀) (hD01 : D₀ ≤ D₁) (hD12 : D₁ ≤ 2 * D₀)
    (hQ : 1 ≤ Q_sq) :
    ((((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, Q_sq < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)).card : ℕ) : ℝ) ≤
      576 * (D₁ : ℝ) ^ 2 / (Q_sq : ℝ) := by
  set B := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, Q_sq < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)
  have hsub : B ⊆ (Finset.Ioc Q_sq (Nat.sqrt D₁)).biUnion (fun s =>
      (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)) := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hpr, hne, s, hs_gt, hs_dvd⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have habs_le : (gCross zz.1 zz.2).natAbs ≤ D₁ := gCross_natAbs_le hz1 hz2
    have habs_pos : 1 ≤ (gCross zz.1 zz.2).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    have hs2_le : s ^ 2 ≤ D₁ := (Nat.le_of_dvd habs_pos (Int.natCast_dvd.mp hs_dvd)).trans habs_le
    have hs_le : s ≤ Nat.sqrt D₁ := Nat.le_sqrt.mpr (by simpa [sq] using hs2_le)
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Ioc.mpr ⟨hs_gt, hs_le⟩,
      Finset.mem_filter.mpr ⟨hpr, hne, hs_dvd⟩⟩
  have hcard : (B.card : ℝ) ≤ ∑ s ∈ Finset.Ioc Q_sq (Nat.sqrt D₁),
      ((((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (B.card : ℝ)
      ≤ ∑ s ∈ Finset.Ioc Q_sq (Nat.sqrt D₁), (288 * (D₁ : ℝ) ^ 2 / ((s ^ 2 : ℕ) : ℝ)) :=
        hcard.trans (Finset.sum_le_sum fun s hs =>
          card_pairs_dvd_gCross_le hD₀ hD01 hD12 (by
            have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
            exact Nat.one_le_pow 2 s hs1))
    _ = 288 * (D₁ : ℝ) ^ 2 * ∑ s ∈ Finset.Ioc Q_sq (Nat.sqrt D₁), (1 / ((s : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by push_cast; ring
    _ ≤ 288 * (D₁ : ℝ) ^ 2 * (2 / (Q_sq : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hQ) (by positivity)
    _ = 576 * (D₁ : ℝ) ^ 2 / (Q_sq : ℝ) := by ring

/-- Cardinality of `badRe(Q_re) = {zz ∈ gBoxAll × gBoxAll : ∃ m > Q_re, m ∣ z₁.re ∧ m ∣ z₂.re}`
is at most `512 * D₁^2 / Q_re`. -/
theorem card_badRe_le {D₀ D₁ Q_re : ℕ} (hD₀ : 2 ≤ D₀) (hD01 : D₀ ≤ D₁) (hQ : 1 ≤ Q_re) :
    ((((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        ∃ m : ℕ, Q_re < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)).card : ℕ) : ℝ) ≤
      512 * (D₁ : ℝ) ^ 2 / (Q_re : ℝ) := by
  set B := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      ∃ m : ℕ, Q_re < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)
  have hsub : B ⊆ (Finset.Ioc Q_re (Nat.sqrt D₁)).biUnion (fun m =>
      (gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re) ×ˢ
      (gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)) := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hpr, m, hm_gt, hd1, hd2⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have hhi := (mem_gBoxAll_iff.mp hz1).2.2.2
    have hne := gBoxAll_re_ne_zero hD₀ hz1
    have hre_le : zz.1.re.natAbs ≤ Nat.sqrt D₁ := Nat.le_sqrt.mpr (by
      have : (zz.1.re.natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
        rw [Int.natAbs_sq]; rw [gnorm_eq] at hhi; nlinarith [sq_nonneg zz.1.im]
      exact_mod_cast (by simpa [sq] using this : (zz.1.re.natAbs * zz.1.re.natAbs : ℤ) ≤ (D₁ : ℤ)))
    have hm_le : m ≤ Nat.sqrt D₁ :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)) (Int.natCast_dvd.mp hd1)).trans hre_le
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, hd1⟩, Finset.mem_filter.mpr ⟨hz2, hd2⟩⟩⟩
  have hcard : (B.card : ℝ) ≤ ∑ m ∈ Finset.Ioc Q_re (Nat.sqrt D₁),
      ((((gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)).card : ℝ) ^ 2) := by
    have h1 : B.card ≤ ∑ m ∈ Finset.Ioc Q_re (Nat.sqrt D₁),
        ((gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)).card ^ 2 := by
      refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq ?_
      refine Finset.sum_congr rfl fun m _ => by rw [Finset.card_product, sq]
    exact_mod_cast h1
  calc (B.card : ℝ)
      ≤ ∑ m ∈ Finset.Ioc Q_re (Nat.sqrt D₁), (16 * (D₁ : ℝ) / (m : ℝ)) ^ 2 :=
        hcard.trans (Finset.sum_le_sum fun m hm =>
          pow_le_pow_left₀ (by positivity)
            (card_gBoxAll_re_dvd_le hD₀ hD01 (by have := (Finset.mem_Ioc.mp hm).1; omega)) 2)
    _ = 256 * (D₁ : ℝ) ^ 2 * ∑ m ∈ Finset.Ioc Q_re (Nat.sqrt D₁), (1 / ((m : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 256 * (D₁ : ℝ) ^ 2 * (2 / (Q_re : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hQ) (by positivity)
    _ = 512 * (D₁ : ℝ) ^ 2 / (Q_re : ℝ) := by ring

/-- Markov tail bound for `largeTau(T_τ) = {zz ∈ NonzeroCross : T_τ < τ(|gCross|)}`:
`∑_{zz ∈ largeTau} (τ(|gCross|)^2 + 1) ≤ 576 * D₁^2 * (Real.log D₁ + 1)^16 / T_τ^2`. -/
theorem sum_largeTau_divisors_sq_le {D₀ D₁ T_τ : ℕ} (hD₀ : 1 ≤ D₀) (hD01 : D₀ ≤ D₁)
    (hD12 : D₁ ≤ 2 * D₀) (hT : 1 ≤ T_τ) :
    ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ T_τ < (gCross zz.1 zz.2).natAbs.divisors.card),
        (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      576 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16 / ((T_τ : ℝ) ^ 2) := by
  set B := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ T_τ < (gCross zz.1 zz.2).natAbs.divisors.card)
  have hterm : ∀ zz ∈ B,
      ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 ≤
      2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 4 / ((T_τ : ℝ) ^ 2) := by
    intro zz hzz
    have hgt : (T_τ : ℝ) ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hzz).2.2.le
    have hT1 : (1 : ℝ) ≤ (T_τ : ℝ) := by exact_mod_cast hT
    have htau1 : (1 : ℝ) ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) := le_trans hT1 hgt
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (T_τ : ℝ) ^ 2)]
    have h1 : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 ≤
        2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 := by nlinarith
    have h2 : (T_τ : ℝ) ^ 2 ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ)]
  have hsub : B ⊆ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 ≠ 0) := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hpr, hne, _⟩
    exact Finset.mem_filter.mpr ⟨hpr, hne⟩
  calc ∑ zz ∈ B, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)
      ≤ ∑ zz ∈ B, (2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 4 / ((T_τ : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (2 / ((T_τ : ℝ) ^ 2)) * ∑ zz ∈ B, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 4 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (2 / ((T_τ : ℝ) ^ 2)) * (288 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (by simpa [show (2 : ℕ) ^ 4 = 16 by norm_num] using sum_nonzero_gCross_divisors_pow_le 4 hD₀ hD01 hD12)
    _ = 576 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16 / ((T_τ : ℝ) ^ 2) := by ring

/-- Clean good off-diagonal pair set: pairs `(z₁, z₂) ∈ OffPos` with
1. `τ(|gCross|) ≤ ⌊(log x)^40⌋₊`,
2. no `s > ⌊(log x)^120⌋₊` with `s^2 ∣ gCross`,
3. no `m > ⌊(log x)^120⌋₊` with `m ∣ z₁.re ∧ m ∣ z₂.re`. -/
noncomputable def goodOffPos (x δ : ℝ) (D₀ D₁ : ℕ) : Finset (GaussianInt × GaussianInt) :=
  let T_τ := ⌊(Real.log x) ^ 40⌋₊
  let Q_bad := ⌊(Real.log x) ^ 120⌋₊
  ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
    (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
    0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)).filter (fun zz =>
      (gCross zz.1 zz.2).natAbs.divisors.card ≤ T_τ ∧
      (∀ s : ℕ, Q_bad < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2) ∧
      (∀ m : ℕ, Q_bad < m → ¬ ((m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)))

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
