import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionJacobiLineFI

/-!
# Type II Dispersion: Reusable Decoupled Fejér + Local-Truncation Bilinear Jacobi Engine

Exports:
1. Exact separable decompositions of `validWMod2`, `δCleanLocal`, `δBadLocal`, and `tripleLocalWeight`
   (with exact Möbius inversion of `p^{e_p} ∥ Δ` into `m ∣ Δ` and zero-loss Cauchy-Schwarz over
   the 2-adic variable `w` and odd-prime variables `w_p`).
2. `decoupled_fejer_prodTrunc_jacobi_bound`: unified `≤ D₁ * √x / L^400` bound for arbitrary
   bounded weights `f₁, f₂`, arbitrary extra cross-modulus `m₀ ≤ L^300`, and any dyadic slice
   `D_pv / 2 ≤ D ≤ (√D₁)^(101/100)` across all three regimes (PV, Heath-Brown QLS, and Seam).
   Shared directly by both `TypeIIDispersionExpansionMidFI` and `TypeIIDispersionExpansionFI`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Exact Separable Expansions of `validWMod2`, `δCleanLocal`, `δBadLocal` -/

/-- Valid 2-adic residues `w ∈ [0, 8*4^k)^2` with primary parity modulo `4`. -/
def validWMod2Range (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (4 ^ k * 2 ^ 3)) ×ˢ (Finset.range (4 ^ k * 2 ^ 3))).filter (fun w =>
    (w.1 % 4 = 1 ∧ w.2 % 4 = 0) ∨ (w.1 % 4 = 3 ∧ w.2 % 4 = 2))

/-- Single-variable 2-adic imaginary-part congruence predicate for `w` and `z`. -/
def validWMod2Pred (k : ℕ) (w : ℕ × ℕ) (z : GaussianInt) : Prop :=
  ((w.1 : ℤ) * z.im + (w.2 : ℤ) * z.re) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ)

lemma validWMod2_card_eq_sum (k : ℕ) (z₁ z₂ : GaussianInt) :
    ((validWMod2 k 3 z₁ z₂).card : ℂ) =
      ∑ w ∈ validWMod2Range k,
        (if validWMod2Pred k w z₁ then (1 : ℂ) else 0) *
        (if validWMod2Pred k w z₂ then (1 : ℂ) else 0) := by
  have h1 : validWMod2 k 3 z₁ z₂ =
      (validWMod2Range k).filter (fun w => validWMod2Pred k w z₁ ∧ validWMod2Pred k w z₂) := by
    ext w; unfold validWMod2 validWMod2Range validWMod2Pred
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; tauto
  rw [h1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => by
    by_cases h1 : validWMod2Pred k w z₁ <;> by_cases h2 : validWMod2Pred k w z₂ <;> simp [h1, h2]

lemma sum_validWMod2Pred_sq_le (k : ℕ) {z : GaussianInt} (hz_odd : Odd z.norm) :
    (∑ w ∈ validWMod2Range k, ‖if validWMod2Pred k w z then (1 : ℂ) else 0‖ ^ 2) ≤
      8 * (4 ^ k : ℝ) := by
  have h1 : (validWMod2Range k).filter (fun w => validWMod2Pred k w z) = validWMod2Single k z := by
    ext w; unfold validWMod2Range validWMod2Pred validWMod2Single
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; tauto
  have hsum : (∑ w ∈ validWMod2Range k, ‖if validWMod2Pred k w z then (1 : ℂ) else 0‖ ^ 2) =
      ((validWMod2Single k z).card : ℝ) := by
    rw [← h1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by
      by_cases hw : validWMod2Pred k w z <;> simp [hw]
  rw [hsum]
  exact_mod_cast card_validWMod2Single_le k hz_odd

lemma card_validWMod2Range_le (k : ℕ) :
    ((validWMod2Range k).card : ℝ) ≤ (8 * (4 ^ k : ℝ)) ^ 2 := by
  have hsub : (validWMod2Range k).card ≤ (4 ^ k * 2 ^ 3) * (4 ^ k * 2 ^ 3) := by
    calc (validWMod2Range k).card
        ≤ ((Finset.range (4 ^ k * 2 ^ 3)) ×ˢ (Finset.range (4 ^ k * 2 ^ 3))).card :=
          Finset.card_filter_le _ _
      _ = (4 ^ k * 2 ^ 3) * (4 ^ k * 2 ^ 3) := by rw [Finset.card_product, Finset.card_range]
  have hR : ((validWMod2Range k).card : ℝ) ≤ ((4 ^ k * 2 ^ 3) * (4 ^ k * 2 ^ 3) : ℕ) := by exact_mod_cast hsub
  push_cast at hR; linarith

/-- Exact 2-term separable formula for `δCleanLocal p z₁ z₂` at any odd prime `p`. -/
lemma δCleanLocal_eq_two_terms {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z₁ z₂ : GaussianInt) :
    δCleanLocal p z₁ z₂ =
      (-1 / ((p : ℝ) + 1)) * (if ¬ (p : ℤ) ∣ z₁.norm then (1 : ℝ) else 0) *
        (if ¬ (p : ℤ) ∣ z₂.norm then (1 : ℝ) else 0) +
      (1 / ((p : ℝ) - 1)) * (if (p : ℤ) ∣ z₁.norm then (1 : ℝ) else 0) *
        (if (p : ℤ) ∣ z₂.norm then (1 : ℝ) else 0) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold δCleanLocal
  rw [baseFactor_cases hp z₁ z₂]
  by_cases h1 : (p : ℤ) ∣ z₁.norm <;> by_cases h2 : (p : ℤ) ∣ z₂.norm <;>
    simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] <;>
    field_simp [hp_ne, hp1_ne, hpp1_ne, hp2_ne] <;> ring

/-- Separable single-prime atom for `δCleanLocal` indexed by `Bool`. -/
noncomputable def cleanAtomCoef (p : ℕ) (b : Bool) : ℝ :=
  if b then 1 / ((p : ℝ) - 1) else -1 / ((p : ℝ) + 1)

def cleanAtomInd (p : ℕ) (b : Bool) (z : GaussianInt) : ℝ :=
  if b then (if (p : ℤ) ∣ z.norm then 1 else 0) else (if ¬ (p : ℤ) ∣ z.norm then 1 else 0)

lemma δCleanLocal_eq_sum_bool {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z₁ z₂ : GaussianInt) :
    δCleanLocal p z₁ z₂ = ∑ b : Bool, cleanAtomCoef p b * cleanAtomInd p b z₁ * cleanAtomInd p b z₂ := by
  rw [Fintype.sum_bool, δCleanLocal_eq_two_terms hp hodd]
  unfold cleanAtomCoef cleanAtomInd; simp only [↓reduceIte, Bool.false_eq_true]; ring

lemma abs_cleanAtomCoef_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) (b : Bool) :
    |cleanAtomCoef p b| ≤ 2 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  unfold cleanAtomCoef
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · simp only [↓reduceIte]
    rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith)), div_le_div_iff₀ (by linarith) (by linarith)]; linarith

lemma abs_cleanAtomInd_le (p : ℕ) (b : Bool) (z : GaussianInt) :
    |cleanAtomInd p b z| ≤ 1 := by
  unfold cleanAtomInd; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> norm_num

/-- Single-variable factor `G_p(w, z)` in `localS2Mod p (e + 1)`. -/
noncomputable def badG (p e : ℕ) [NeZero (p ^ (e + 1))]
    (w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) (z : GaussianInt) : ℝ :=
  if isPrimModP p (e + 1) w ∧ isPrimModP p (e + 1) (gMulModPair p (e + 1) w (zToModPair p (e + 1) z)) then
    (sqCountMod (p ^ (e + 1)) (gMulModPair p (e + 1) w (zToModPair p (e + 1) z)).2 : ℝ)
  else 0

lemma localS2Mod_eq_sum_badG (p e : ℕ) [NeZero (p ^ (e + 1))] (z₁ z₂ : GaussianInt) :
    (localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) =
      ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badG p e w z₁ * badG p e w z₂ := by
  unfold localS2Mod validWModPair badG
  rw [Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : isPrimModP p (e + 1) w <;>
  by_cases h2 : isPrimModP p (e + 1) (gMulModPair p (e + 1) w (zToModPair p (e + 1) z₁)) <;>
  by_cases h3 : isPrimModP p (e + 1) (gMulModPair p (e + 1) w (zToModPair p (e + 1) z₂)) <;>
    simp [h1, h2, h3]

lemma badG_avg_sq_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p) [NeZero (p ^ (e + 1))]
    {z : GaussianInt} (hz : IsPrimitive z) :
    (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
      (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badG p e w z ^ 2) ≤
      2 * ((e : ℝ) + 1) + 1 := by
  have hu : isPrimModP p (e + 1) (zToModPair p (e + 1) z) := by
    rintro ⟨h1, h2⟩
    have hp_pe : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
    have hto : ∀ a : ℤ, p ∣ (a : ZMod (p ^ (e + 1))).val → (p : ℤ) ∣ a := fun a ha => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 : ZMod.castHom hp_pe (ZMod p) (a : ZMod (p ^ (e + 1))) = 0 := by
        rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ (e + 1))), map_natCast, ZMod.natCast_eq_zero_iff]; exact ha
      simpa [map_intCast] using h0
    have hg : p ∣ Int.gcd z.re z.im := Nat.dvd_gcd (Int.natCast_dvd.mp (hto z.re h1)) (Int.natCast_dvd.mp (hto z.im h2))
    rw [hz] at hg; exact hp.not_dvd_one hg
  have hbd := (localS2Mod_div_le hp hodd (by omega : 1 ≤ e + 1)
    (zToModPair p (e + 1) z) (zToModPair p (e + 1) z) hu hu).2
  have heq : (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badG p e w z ^ 2) =
      (localS2Mod p (e + 1) (zToModPair p (e + 1) z) (zToModPair p (e + 1) z) : ℝ) := by
    rw [localS2Mod_eq_sum_badG]; refine Finset.sum_congr rfl fun w _ => by rw [sq]
  rw [heq, one_div_mul_eq_div]
  have hcast : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
  rwa [hcast] at hbd

lemma abs_badG_le (p e : ℕ) [NeZero (p ^ (e + 1))]
    (w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) (z : GaussianInt) :
    |badG p e w z| ≤ (p ^ (e + 1) : ℝ) := by
  unfold badG
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hcard : sqCountMod (p ^ (e + 1)) (gMulModPair p (e + 1) w (zToModPair p (e + 1) z)).2 ≤ p ^ (e + 1) := by
      unfold sqCountMod
      calc _ ≤ (Finset.univ : Finset (ZMod (p ^ (e + 1)))).card := Finset.card_filter_le _ _
        _ = p ^ (e + 1) := by rw [Finset.card_univ, ZMod.card]
    exact_mod_cast hcard
  · rw [abs_zero]; positivity

/-- Separable atoms `badAtomA`, `badAtomB` indexed by `c : Fin 3` and `w : (ZMod (p^(e+1)))^2`. -/
noncomputable def badAtomA (p e : ℕ) [NeZero (p ^ (e + 1))] (c : Fin 3)
    (w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) (z : GaussianInt) : ℝ :=
  if c = 0 then -1
  else if c = 1 then (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ * badG p e w z
  else (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ * (if (p : ℤ) ∣ z.norm then 1 else 0) * badG p e w z

noncomputable def badAtomB (p e : ℕ) [NeZero (p ^ (e + 1))] (c : Fin 3)
    (w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) (z : GaussianInt) : ℝ :=
  if c = 0 then 1
  else if c = 1 then (baseU p z)⁻¹ * badG p e w z
  else (baseU p z)⁻¹ * (if (p : ℤ) ∣ z.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0) * badG p e w z

lemma δBadLocal_eq_sum_fin3 {p e : ℕ} (hp : p.Prime) (hodd : Odd p) [NeZero (p ^ (e + 1))]
    (z₁ z₂ : GaussianInt) :
    δBadLocal p e z₁ z₂ =
      ∑ c : Fin 3, (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
        ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)),
          badAtomA p e c w z₁ * badAtomB p e c w z₂ := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  have hp_pos : 0 < p := hp.pos
  have hpe_ne : ((p ^ (e + 1) : ℝ) ^ 2) ≠ 0 := by positivity
  have hp2_1_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hgn_inv : (baseGN p z₁ z₂)⁻¹ =
      1 + (if (p : ℤ) ∣ z₁.norm then (1 : ℝ) else 0) *
          (if (p : ℤ) ∣ z₂.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0) := by
    unfold baseGN
    by_cases h1 : (p : ℤ) ∣ z₁.norm <;> by_cases h2 : (p : ℤ) ∣ z₂.norm <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, inv_one, one_mul]
    field_simp [show (p : ℝ) ≠ 0 by linarith, hp2_1_ne]; ring
  have hbf_inv : (baseFactor p z₁ z₂)⁻¹ =
      (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z₁)⁻¹ * (baseU p z₂)⁻¹ * (baseGN p z₁ z₂)⁻¹ := by
    unfold baseFactor; rw [mul_inv, mul_inv, mul_inv]
  rw [Fin.sum_univ_three]
  have hc0 : (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
      ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 0 w z₁ * badAtomB p e 0 w z₂ = -1 := by
    unfold badAtomA badAtomB
    simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [hpe_ne]
  have hc12 :
      (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
        (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 1 w z₁ * badAtomB p e 1 w z₂) +
      (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
        (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 2 w z₁ * badAtomB p e 2 w z₂) =
      ((localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) / ((p ^ (e + 1) : ℝ) ^ 2)) /
        baseFactor p z₁ z₂ := by
    rw [div_eq_mul_inv _ (baseFactor p z₁ z₂), hbf_inv, hgn_inv, localS2Mod_eq_sum_badG]
    have hsum1 : ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 1 w z₁ * badAtomB p e 1 w z₂ =
        (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z₁)⁻¹ * (baseU p z₂)⁻¹ *
          ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badG p e w z₁ * badG p e w z₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold badAtomA badAtomB
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
    have hsum2 : ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 2 w z₁ * badAtomB p e 2 w z₂ =
        (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z₁)⁻¹ * (baseU p z₂)⁻¹ *
          ((if (p : ℤ) ∣ z₁.norm then (1 : ℝ) else 0) * (if (p : ℤ) ∣ z₂.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0)) *
          ∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badG p e w z₁ * badG p e w z₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold badAtomA badAtomB
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [h20, h21, ↓reduceIte]; ring
    rw [hsum1, hsum2]; ring
  unfold δBadLocal
  rw [dif_pos hp_pos, add_assoc, hc12, hc0]; ring

lemma badAtom_avg_sq_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p) [NeZero (p ^ (e + 1))]
    (c : Fin 3) {z : GaussianInt} (hz : IsPrimitive z) :
    (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
      (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e c w z ^ 2) ≤ 9 * ((e : ℝ) + 1) ∧
    (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
      (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomB p e c w z ^ 2) ≤ 9 * ((e : ℝ) + 1) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  have hpe_ne : ((p ^ (e + 1) : ℝ) ^ 2) ≠ 0 := by positivity
  have h1p2_le : (1 - 1 / (p : ℝ) ^ 2)⁻¹ ≤ 9 / 8 := by
    have h1 : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : (8 / 9 : ℝ) ≤ 1 - 1 / (p : ℝ) ^ 2 := by linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hbu_inv_le : (baseU p z)⁻¹ ≤ 4 / 3 := by
    unfold baseU; split_ifs
    · rw [inv_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · norm_num
  have hbu_inv_nn : 0 ≤ (baseU p z)⁻¹ := inv_nonneg.mpr (baseU_nonneg p z)
  have h1p2_nn : 0 ≤ (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
    apply inv_nonneg.mpr
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hG := badG_avg_sq_le (e := e) hp hodd hz
  have hG_nn : 0 ≤ (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
      (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badG p e w z ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3e : 3 * (2 * ((e : ℝ) + 1) + 1) ≤ 9 * ((e : ℝ) + 1) := by linarith
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl
  · constructor
    · unfold badAtomA
      simp only [↓reduceIte, neg_sq, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      have h1 : (1 / ((p : ℝ) ^ (e + 1)) ^ 2) * (((p : ℝ) ^ (e + 1) * (p : ℝ) ^ (e + 1)) * 1) = 1 := by
        field_simp [hpe_ne]
      rw [h1]; linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
    · unfold badAtomB
      simp only [↓reduceIte, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      have h1 : (1 / ((p : ℝ) ^ (e + 1)) ^ 2) * (((p : ℝ) ^ (e + 1) * (p : ℝ) ^ (e + 1)) * 1) = 1 := by
        field_simp [hpe_ne]
      rw [h1]; linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
  · constructor
    · have hcoef : ((1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹) ^ 2 ≤ 3 := by
        have h1 : (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ ≤ (9 / 8) * (4 / 3) :=
          mul_le_mul h1p2_le hbu_inv_le hbu_inv_nn (by norm_num)
        nlinarith [mul_nonneg h1p2_nn hbu_inv_nn]
      have hrew : (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
          (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 1 w z ^ 2) =
          ((1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹) ^ 2 *
            ((1 / ((p ^ (e + 1) : ℝ) ^ 2)) * (∑ w, badG p e w z ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold badAtomA; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
      rw [hrew]; nlinarith
    · have hcoef : ((baseU p z)⁻¹) ^ 2 ≤ 3 := by nlinarith
      have hrew : (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
          (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomB p e 1 w z ^ 2) =
          ((baseU p z)⁻¹) ^ 2 *
            ((1 / ((p ^ (e + 1) : ℝ) ^ 2)) * (∑ w, badG p e w z ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold badAtomB; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
      rw [hrew]; nlinarith
  · constructor
    · have hind : (if (p : ℤ) ∣ z.norm then (1 : ℝ) else 0) ^ 2 ≤ 1 := by split_ifs <;> norm_num
      have hcoef : ((1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ * (if (p : ℤ) ∣ z.norm then (1 : ℝ) else 0)) ^ 2 ≤ 3 := by
        have h1 : (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ ≤ (9 / 8) * (4 / 3) :=
          mul_le_mul h1p2_le hbu_inv_le hbu_inv_nn (by norm_num)
        rw [mul_pow]; nlinarith [mul_nonneg h1p2_nn hbu_inv_nn, sq_nonneg ((1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹)]
      have hrew : (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
          (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomA p e 2 w z ^ 2) =
          ((1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ * (if (p : ℤ) ∣ z.norm then (1 : ℝ) else 0)) ^ 2 *
            ((1 / ((p ^ (e + 1) : ℝ) ^ 2)) * (∑ w, badG p e w z ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold badAtomA
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [h20, h21, ↓reduceIte]; ring
      rw [hrew]; nlinarith
    · have hind : (if (p : ℤ) ∣ z.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0) ^ 2 ≤ 1 := by
        split_ifs
        · have : 1 / ((p : ℝ) ^ 2 - 1) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
          nlinarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (p : ℝ) ^ 2 - 1 by nlinarith)]
        · norm_num
      have hcoef : ((baseU p z)⁻¹ * (if (p : ℤ) ∣ z.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0)) ^ 2 ≤ 3 := by
        rw [mul_pow]; nlinarith [sq_nonneg (baseU p z)⁻¹]
      have hrew : (1 / ((p ^ (e + 1) : ℝ) ^ 2)) *
          (∑ w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)), badAtomB p e 2 w z ^ 2) =
          ((baseU p z)⁻¹ * (if (p : ℤ) ∣ z.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0)) ^ 2 *
            ((1 / ((p ^ (e + 1) : ℝ) ^ 2)) * (∑ w, badG p e w z ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold badAtomB
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [h20, h21, ↓reduceIte]; ring
      rw [hrew]; nlinarith

lemma abs_badAtom_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p) [NeZero (p ^ (e + 1))]
    (c : Fin 3) (w : ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) (z : GaussianInt) :
    |badAtomA p e c w z| ≤ 3 * (p ^ (e + 1) : ℝ) ∧
    |badAtomB p e c w z| ≤ 3 * (p ^ (e + 1) : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  have hpe1 : (1 : ℝ) ≤ (p ^ (e + 1) : ℝ) := one_le_pow₀ (by linarith)
  have h1p2_le : (1 - 1 / (p : ℝ) ^ 2)⁻¹ ≤ 9 / 8 := by
    have h1 : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : (8 / 9 : ℝ) ≤ 1 - 1 / (p : ℝ) ^ 2 := by linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1p2_nn : 0 ≤ (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
    apply inv_nonneg.mpr
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hbu_inv_le : (baseU p z)⁻¹ ≤ 4 / 3 := by
    unfold baseU; split_ifs
    · rw [inv_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · norm_num
  have hbu_inv_nn : 0 ≤ (baseU p z)⁻¹ := inv_nonneg.mpr (baseU_nonneg p z)
  have hG := abs_badG_le p e w z
  have hprod_le : (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ ≤ 3 / 2 := by
    have := mul_le_mul h1p2_le hbu_inv_le hbu_inv_nn (by norm_num); linarith
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl
  · constructor
    · unfold badAtomA; simp only [↓reduceIte, abs_neg, abs_one]; linarith
    · unfold badAtomB; simp only [↓reduceIte, abs_one]; linarith
  · constructor
    · unfold badAtomA; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, abs_mul,
        abs_of_nonneg h1p2_nn, abs_of_nonneg hbu_inv_nn]
      nlinarith [abs_nonneg (badG p e w z), mul_nonneg h1p2_nn hbu_inv_nn]
    · unfold badAtomB; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, abs_mul,
        abs_of_nonneg hbu_inv_nn]
      nlinarith [abs_nonneg (badG p e w z)]
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    constructor
    · unfold badAtomA; simp only [h20, h21, ↓reduceIte, abs_mul, abs_of_nonneg h1p2_nn, abs_of_nonneg hbu_inv_nn]
      have hind : |if (p : ℤ) ∣ z.norm then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have h12 : (1 - 1 / (p : ℝ) ^ 2)⁻¹ * (baseU p z)⁻¹ * |if (p : ℤ) ∣ z.norm then (1 : ℝ) else 0| ≤ 3 / 2 := by
        have := mul_le_mul hprod_le hind (abs_nonneg _) (by norm_num); linarith
      nlinarith [abs_nonneg (badG p e w z)]
    · unfold badAtomB; simp only [h20, h21, ↓reduceIte, abs_mul, abs_of_nonneg hbu_inv_nn]
      have hind : |if (p : ℤ) ∣ z.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0| ≤ 1 := by
        split_ifs
        · rw [abs_of_nonneg (div_nonneg zero_le_one (by nlinarith)), div_le_one (by nlinarith)]; nlinarith
        · norm_num
      have h12 : (baseU p z)⁻¹ * |if (p : ℤ) ∣ z.norm then 1 / ((p : ℝ) ^ 2 - 1) else 0| ≤ 4 / 3 := by
        have := mul_le_mul hbu_inv_le hind (abs_nonneg _) (by norm_num); linarith
      nlinarith [abs_nonneg (badG p e w z)]

/-- Exact Möbius inversion of simultaneous exact prime-power divisibilities `p^{e p} ∥ Δ`:
for any finite set `T` of primes and `e : ℕ → ℕ`,
`1_{∀ p ∈ T, p^{e p} ∣ Δ ∧ ¬ p^{e p + 1} ∣ Δ} = ∑_{U ⊆ T} (-1)^|U| * 1_{(∏_{T} p^{e p}) * (∏_{U} p) ∣ Δ}`. -/
lemma prod_exact_dvd_eq_sum {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (e : ℕ → ℕ) (Δ : ℤ) :
    (if ∀ p ∈ T, ((p ^ e p : ℕ) : ℤ) ∣ Δ ∧ ¬ ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0) =
      ∑ U ∈ T.powerset, (-1 : ℂ) ^ U.card *
        (if (((∏ p ∈ T, p ^ e p) * (∏ p ∈ U, p) : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0) := by
  have hprod_cop : ∀ (A B : Finset ℕ), (∀ p ∈ A, p.Prime) → B ⊆ A →
      ((((∏ p ∈ A, p ^ e p) * (∏ p ∈ B, p) : ℕ) : ℤ) ∣ Δ ↔
       ∀ p ∈ A, ((p ^ (if p ∈ B then e p + 1 else e p) : ℕ) : ℤ) ∣ Δ) := by
    intro A B hA hBA
    have heq : (∏ p ∈ A, p ^ e p) * (∏ p ∈ B, p) = ∏ p ∈ A, p ^ (if p ∈ B then e p + 1 else e p) := by
      rw [← Finset.prod_sdiff hBA, ← Finset.prod_sdiff hBA]
      have h1 : ∏ p ∈ A \ B, p ^ (if p ∈ B then e p + 1 else e p) = ∏ p ∈ A \ B, p ^ e p :=
        Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.mem_sdiff.mp hp).2]
      have h2 : ∏ p ∈ B, p ^ (if p ∈ B then e p + 1 else e p) = (∏ p ∈ B, p ^ e p) * (∏ p ∈ B, p) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p hp => by rw [if_pos hp, pow_succ]
      rw [h1, h2]; ring
    rw [heq]
    have hcop_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ f : ℕ → ℕ,
        (((∏ p ∈ S, p ^ f p : ℕ) : ℤ) ∣ Δ ↔ ∀ p ∈ S, ((p ^ f p : ℕ) : ℤ) ∣ Δ) := by
      intro S hS f
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have haP := hS a (Finset.mem_insert_self a s)
        have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((Nat.coprime_primes haP (hsP p hp)).mpr (fun h => ha (h ▸ hp))).pow _ _
        rw [Finset.prod_insert ha, Nat.cast_mul]
        have hcopZ : IsCoprime ((a ^ f a : ℕ) : ℤ) ((∏ p ∈ s, p ^ f p : ℕ) : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hcop.gcd_eq_one
        constructor
        · intro hd p hp
          rcases Finset.mem_insert.mp hp with rfl | hps
          · exact dvd_trans (dvd_mul_right _ _) hd
          · exact (ih hsP).mp (dvd_trans (dvd_mul_left _ _) hd) p hps
        · intro hall
          exact hcopZ.mul_dvd (hall a (Finset.mem_insert_self a s))
            ((ih hsP).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp))
    exact hcop_prod A hA _
  have hprod_ind :
      (if ∀ p ∈ T, ((p ^ e p : ℕ) : ℤ) ∣ Δ ∧ ¬ ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0) =
      ∏ p ∈ T, (((-1 : ℂ) * (if ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0)) +
                (if ((p ^ e p : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0)) := by
    by_cases hall : ∀ p ∈ T, ((p ^ e p : ℕ) : ℤ) ∣ Δ ∧ ¬ ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ
    · rw [if_pos hall]; symm
      refine Finset.prod_eq_one fun p hp => ?_
      rw [if_pos (hall p hp).1, if_neg (hall p hp).2]; ring
    · rw [if_neg hall]; symm
      push Not at hall
      rcases hall with ⟨p, hp, hnot⟩
      refine Finset.prod_eq_zero hp ?_
      by_cases h1 : ((p ^ e p : ℕ) : ℤ) ∣ Δ
      · have h2 : ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ := hnot h1
        rw [if_pos h1, if_pos h2]; ring
      · have h2 : ¬ ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ := fun h =>
          h1 (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (Nat.le_succ _))) h)
        rw [if_neg h1, if_neg h2]; ring
  rw [hprod_ind, Finset.prod_add]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUT : U ⊆ T := Finset.mem_powerset.mp hU
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
  congr 1
  have hcomb :
      (∏ p ∈ U, (if ((p ^ (e p + 1) : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0)) *
      (∏ p ∈ T \ U, (if ((p ^ e p : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0)) =
      ∏ p ∈ T, (if ((p ^ (if p ∈ U then e p + 1 else e p) : ℕ) : ℤ) ∣ Δ then (1 : ℂ) else 0) := by
    rw [← Finset.prod_sdiff hUT, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.mem_sdiff.mp hp).2]
    · exact Finset.prod_congr rfl fun p hp => by rw [if_pos hp]
  rw [hcomb]
  simp only [hprod_cop T U hT hUT]
  by_cases hA : ∀ p ∈ T, ((p ^ (if p ∈ U then e p + 1 else e p) : ℕ) : ℤ) ∣ Δ
  · rw [if_pos hA]; exact Finset.prod_eq_one fun p hp => if_pos (hA p hp)
  · rw [if_neg hA]; push Not at hA; rcases hA with ⟨p, hp, hnp⟩
    exact Finset.prod_eq_zero hp (if_neg hnp)


/-! ### Section 2: Exact Expansion & Zero-Loss Cauchy-Schwarz Lifting for `validWMod2 * tripleLocalWeight` -/

set_option maxHeartbeats 2400000 in
/-- Exact separable expansion of the bilinear sum weighted by `validWMod2 * tripleLocalWeight 1 a₁ a₂`
and an arbitrary kernel `G z₁ z₂`. -/
lemma sum_validWMod2_triple_eq {D₀ D₁ k m₀ a₁ a₂ : ℕ}
    (ha₁_ge1 : 1 ≤ a₁) (ha₁_odd : Odd a₁)
    (ha₂_ge1 : 1 ≤ a₂) (ha₂_odd : Odd a₂)
    [∀ p : a₂.primeFactors, NeZero (p.1 ^ (a₂.factorization p.1 + 1))]
    (β₀ α₀ : GaussianInt → ℂ) (G : GaussianInt → GaussianInt → ℂ) :
    let P₁ := a₁.primeFactors
    let P₂ := a₂.primeFactors
    let W2 := ∀ p : P₂, ZMod (p.1 ^ (a₂.factorization p.1 + 1)) × ZMod (p.1 ^ (a₂.factorization p.1 + 1))
    let β₁ : GaussianInt → ℂ := fun z₁ =>
      if (∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)
      then β₀ z₁ else 0
    let scaleW : ℝ := ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2))
    (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m₀ : ℤ) ∣ gCross z₁ z₂ then
          β₀ z₁ * α₀ z₂ *
            ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) *
            ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ : ℝ) : ℂ) * G z₁ z₂
        else 0) =
    ((1 / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) *
      ∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
        ((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card *
          ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
        ∑ w₂ ∈ validWMod2Range k, ∑ wB : W2,
          ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                  ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
              (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                  (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
              (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                  (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
              G z₁ z₂
            else 0 := by
  dsimp only
  set P₁ := a₁.primeFactors
  set P₂ := a₂.primeFactors
  have hP1_spec : ∀ p ∈ P₁, p.Prime ∧ Odd p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat ha₁_odd (Nat.dvd_of_mem_primeFactors hp)⟩
  have hP2_spec : ∀ p ∈ P₂, p.Prime ∧ Odd p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat ha₂_odd (Nat.dvd_of_mem_primeFactors hp)⟩
  let W2 := ∀ p : P₂, ZMod (p.1 ^ (a₂.factorization p.1 + 1)) × ZMod (p.1 ^ (a₂.factorization p.1 + 1))
  let β₁ : GaussianInt → ℂ := fun z₁ =>
    if (∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)
    then β₀ z₁ else 0
  set scaleW : ℝ := ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2))
  have htriple_eq : ∀ z₁ z₂ : GaussianInt,
      β₀ z₁ * ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ : ℝ) : ℂ) =
      β₁ z₁ *
        ∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset,
          ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
            (((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card *
              ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
              (if (((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
                  (((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p) : ℕ) : ℤ) ∣ gCross z₁ z₂
               then (1 : ℂ) else 0) *
              ∑ wB : W2,
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                  (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                  (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) := by
    intro z₁ z₂
    have hprod1 : (∏ p ∈ P₁, δCleanLocal p z₁ z₂ : ℝ) =
        ∑ c₁ : (P₁ → Bool), (∏ p : P₁, cleanAtomCoef p.1 (c₁ p)) *
          (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) * (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) := by
      rw [← Finset.prod_coe_sort P₁]
      have h1 : ∀ p : P₁, δCleanLocal p.1 z₁ z₂ =
          ∑ b : Bool, cleanAtomCoef p.1 b * cleanAtomInd p.1 b z₁ * cleanAtomInd p.1 b z₂ := fun p =>
        δCleanLocal_eq_sum_bool (hP1_spec p.1 p.2).1 (hP1_spec p.1 p.2).2 z₁ z₂
      simp_rw [h1]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hprod2 : (∏ p ∈ P₂, δBadLocal p (a₂.factorization p) z₁ z₂ : ℝ) =
        scaleW * ∑ c₂ : (P₂ → Fin 3), ∑ wB : W2,
          (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) *
          (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) := by
      rw [← Finset.prod_coe_sort P₂]
      have h1 : ∀ p : P₂, δBadLocal p.1 (a₂.factorization p.1) z₁ z₂ =
          (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2)) *
          ∑ c : Fin 3, ∑ w : ZMod (p.1 ^ (a₂.factorization p.1 + 1)) × ZMod (p.1 ^ (a₂.factorization p.1 + 1)),
            badAtomA p.1 (a₂.factorization p.1) c w z₁ * badAtomB p.1 (a₂.factorization p.1) c w z₂ := fun p => by
        rw [δBadLocal_eq_sum_fin3 (hP2_spec p.1 p.2).1 (hP2_spec p.1 p.2).2, ← Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun wB _ => ?_
      rw [Finset.prod_mul_distrib]
    have hex1 := prod_exact_dvd_eq_sum (fun p hp => (hP1_spec p hp).1) (fun _ => 1) (gCross z₁ z₂)
    have hex2 := prod_exact_dvd_eq_sum (fun p hp => (hP2_spec p hp).1) (fun p => a₂.factorization p) (gCross z₁ z₂)
    have hcond_split :
        ((1 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
        (∀ p ∈ P₁, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re) ∧
        (∀ p ∈ P₂, ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)) ↔
        ((∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)) ∧
        (∀ p ∈ P₁, ((p ^ 1 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (1 + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂) ∧
        (∀ p ∈ P₂, ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂) := by
      simp only [Nat.cast_one, one_dvd, true_and, pow_one]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun p hp => (h1 p hp).2.2, fun p hp => (h2 p hp).2.2⟩,
          fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1⟩, fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1⟩⟩
      · rintro ⟨⟨hr1, hr2⟩, hd1, hd2⟩
        exact ⟨fun p hp => ⟨(hd1 p hp).1, (hd1 p hp).2, hr1 p hp⟩,
          fun p hp => ⟨(hd2 p hp).1, (hd2 p hp).2, hr2 p hp⟩⟩
    have htw : tripleLocalWeight 1 a₁ a₂ z₁ z₂ =
        if ((∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)) ∧
           (∀ p ∈ P₁, ((p ^ 1 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (1 + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂) ∧
           (∀ p ∈ P₂, ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
             ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂) then
          (∏ p ∈ P₁, δCleanLocal p z₁ z₂) * (∏ p ∈ P₂, δBadLocal p (a₂.factorization p) z₁ z₂)
        else 0 := by
      unfold tripleLocalWeight
      simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul]
      exact if_congr hcond_split rfl rfl
    rw [htw]
    by_cases hre : (∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)
    · have hβ1 : β₁ z₁ = β₀ z₁ := if_pos hre
      rw [hβ1]
      have hlhs : β₀ z₁ * ((if ((∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)) ∧
            (∀ p ∈ P₁, ((p ^ 1 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (1 + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂) ∧
            (∀ p ∈ P₂, ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂)
          then (∏ p ∈ P₁, δCleanLocal p z₁ z₂) * (∏ p ∈ P₂, δBadLocal p (a₂.factorization p) z₁ z₂) else 0 : ℝ) : ℂ) =
        β₀ z₁ *
          (if ∀ p ∈ P₁, ((p ^ 1 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (1 + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ then (1 : ℂ) else 0) *
          (if ∀ p ∈ P₂, ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ then (1 : ℂ) else 0) *
          ((∏ p ∈ P₁, δCleanLocal p z₁ z₂ : ℝ) : ℂ) * ((∏ p ∈ P₂, δBadLocal p (a₂.factorization p) z₁ z₂ : ℝ) : ℂ) := by
        by_cases h1 : ∀ p ∈ P₁, ((p ^ 1 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (1 + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂
        · by_cases h2 : ∀ p ∈ P₂, ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂
          · rw [if_pos ⟨hre, h1, h2⟩, if_pos h1, if_pos h2, Complex.ofReal_mul]; ring
          · rw [if_neg (fun h => h2 h.2.2), if_pos h1, if_neg h2, Complex.ofReal_zero]; ring
        · rw [if_neg (fun h => h1 h.2.1), if_neg h1, Complex.ofReal_zero]; ring
      rw [hlhs, mul_assoc, mul_assoc, mul_assoc]; congr 1
      rw [hex1, hex2, hprod1, hprod2]; push_cast
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun U₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun U₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wB _ => ?_
      by_cases d1 : (((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ <;>
      by_cases d2 : (((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ <;>
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, pow_one] at d1 d2 <;>
        simp [d1, d2] <;> ring
    · have hβ1 : β₁ z₁ = 0 := if_neg hre
      rw [hβ1, zero_mul, if_neg (fun h => hre h.1), Complex.ofReal_zero, mul_zero]
  have hlcm_iff : ∀ (m₁ m₂ : ℕ) (Δ : ℤ),
      ((Nat.lcm (Nat.lcm m₀ m₁) m₂ : ℕ) : ℤ) ∣ Δ ↔
      ((m₀ : ℤ) ∣ Δ ∧ ((m₁ : ℤ) ∣ Δ ∧ (m₂ : ℤ) ∣ Δ)) := fun m₁ m₂ Δ => by
    rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd,
        Nat.lcm_dvd_iff, Nat.lcm_dvd_iff, and_assoc]
  have hsw : ∀ U₁ ∈ P₁.powerset, ∀ U₂ ∈ P₂.powerset, ∀ (c₁ : P₁ → Bool) (c₂ : P₂ → Fin 3),
      (∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
              ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
          (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
            (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
              (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
          (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
            (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
              (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
          G z₁ z₂
        else 0) =
      ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m₀ : ℤ) ∣ gCross z₁ z₂ then
          β₁ z₁ * α₀ z₂ * ((validWMod2 k 3 z₁ z₂).card : ℂ) *
          (if (((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
              (((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p) : ℕ) : ℤ) ∣ gCross z₁ z₂
           then (1 : ℂ) else 0) *
          (∑ wB : W2,
            (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
              (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ) *
            (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
              (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
          G z₁ z₂
        else 0 := by
    intro U₁ _ U₂ _ c₁ c₂
    rw [Finset.sum_comm (s := validWMod2Range k) (t := Finset.univ)]
    have h1 : ∀ wB : W2,
        (∑ w₂ ∈ validWMod2Range k, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
            (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
            (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
            G z₁ z₂
          else 0) =
        ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (m₀ : ℤ) ∣ gCross z₁ z₂ then
            β₁ z₁ * α₀ z₂ * ((validWMod2 k 3 z₁ z₂).card : ℂ) *
            (if (((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
                (((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p) : ℕ) : ℤ) ∣ gCross z₁ z₂
             then (1 : ℂ) else 0) *
            ((((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
               (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ) *
             (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
               (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
            G z₁ z₂
          else 0 := by
      intro wB
      rw [Finset.sum_comm (s := validWMod2Range k) (t := gBoxAll D₀ D₁)]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm (s := validWMod2Range k) (t := gBoxAll D₀ D₁)]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [validWMod2_card_eq_sum]
      simp only [hlcm_iff]
      by_cases h0 : (m₀ : ℤ) ∣ gCross z₁ z₂ <;>
      by_cases h12 : (((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          (((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p) : ℕ) : ℤ) ∣ gCross z₁ z₂
      · simp only [h0, h12, and_self, ↓reduceIte, mul_one, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₂ _ => by ring
      · simp only [h0, h12, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_mul]
      · simp only [h0, h12, false_and, ↓reduceIte, Finset.sum_const_zero]
      · simp only [h0, h12, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun wB _ => h1 wB]
    rw [Finset.sum_comm (s := Finset.univ) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    by_cases h0 : (m₀ : ℤ) ∣ gCross z₁ z₂
    · simp only [h0, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
  have hstep1 :
      (∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
        ((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card * ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
        ∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
            (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
            (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
            G z₁ z₂
          else 0) =
      ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m₀ : ℤ) ∣ gCross z₁ z₂ then
          β₀ z₁ * α₀ z₂ * ((validWMod2 k 3 z₁ z₂).card : ℂ) *
          ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ : ℝ) : ℂ) * G z₁ z₂
        else 0 := by
    let term : Finset ℕ → Finset ℕ → (P₁ → Bool) → (P₂ → Fin 3) → GaussianInt → GaussianInt → ℂ :=
      fun U₁ U₂ c₁ c₂ z₁ z₂ =>
        ((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card *
          ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
        (if (((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
            (((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p) : ℕ) : ℤ) ∣ gCross z₁ z₂
         then (1 : ℂ) else 0) *
        ∑ wB : W2,
          (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
            (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ) *
          (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
            (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)
    set Outer := (P₁.powerset ×ˢ P₂.powerset) ×ˢ ((Finset.univ : Finset (P₁ → Bool)) ×ˢ (Finset.univ : Finset (P₂ → Fin 3)))
    have hflat :
        (∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
          ((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card * ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
          ∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                  ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
              (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                  (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
              (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                  (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
              G z₁ z₂
            else 0) =
        ∑ x ∈ Outer, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (m₀ : ℤ) ∣ gCross z₁ z₂ then
            β₁ z₁ * α₀ z₂ * ((validWMod2 k 3 z₁ z₂).card : ℂ) *
              term x.1.1 x.1.2 x.2.1 x.2.2 z₁ z₂ * G z₁ z₂
          else 0 := by
      dsimp only [Outer]
      rw [Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun U₁ hU₁ => Finset.sum_congr rfl fun U₂ hU₂ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      rw [hsw U₁ hU₁ U₂ hU₂ c₁ c₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => by dsimp only [term]; split_ifs <;> ring
    rw [hflat, Finset.sum_comm (s := Outer) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm (s := Outer) (t := gBoxAll D₀ D₁)]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    by_cases h0 : (m₀ : ℤ) ∣ gCross z₁ z₂
    · simp only [h0, ↓reduceIte]
      have hpull :
          (∑ x ∈ Outer, β₁ z₁ * α₀ z₂ * ((validWMod2 k 3 z₁ z₂).card : ℂ) *
            term x.1.1 x.1.2 x.2.1 x.2.2 z₁ z₂ * G z₁ z₂) =
          (β₁ z₁ * ∑ x ∈ Outer, term x.1.1 x.1.2 x.2.1 x.2.2 z₁ z₂) *
            (α₀ z₂ * ((validWMod2 k 3 z₁ z₂).card : ℂ) * G z₁ z₂) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hunflat :
          β₁ z₁ * ∑ x ∈ Outer, term x.1.1 x.1.2 x.2.1 x.2.2 z₁ z₂ =
          β₀ z₁ * ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ : ℝ) : ℂ) := by
        rw [htriple_eq z₁ z₂]
        apply congrArg (β₁ z₁ * ·)
        simp only [Outer, Finset.sum_product, term]
      rw [hpull, hunflat]; ring
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
  rw [hstep1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ => by
    split_ifs
    · push_cast; ring
    · simp

set_option maxHeartbeats 1200000 in
/-- For any `(a₁, a₂)` (odd, `a₁` squarefree) and ANY L² bilinear operator bound `B_op` uniform
in `m ≥ 1`, decouples `validWMod2 * tripleLocalWeight 1 a₁ a₂` with ZERO power loss in `4^k` or `a₂`! -/
theorem decoupled_triple_l2_bound {D₀ D₁ k m₀ a₁ a₂ : ℕ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hm₀ : 1 ≤ m₀)
    (ha₁_ge1 : 1 ≤ a₁) (ha₁_odd : Odd a₁) (ha₁_sqf : Squarefree a₁)
    (ha₂_ge1 : 1 ≤ a₂) (ha₂_odd : Odd a₂)
    (G : GaussianInt → GaussianInt → ℂ)
    {B_op : ℝ} (hB_nn : 0 ≤ B_op)
    (hOp : ∀ (m : ℕ), 1 ≤ m → ∀ (β α : GaussianInt → ℂ),
      ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (m : ℤ) ∣ gCross z₁ z₂ then β z₁ * α z₂ * G z₁ z₂ else 0‖ ≤
        B_op * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) *
               Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖α z₂‖ ^ 2))
    (β₀ α₀ : GaussianInt → ℂ) (hβ₀ : ∀ z, ‖β₀ z‖ ≤ 1) (hα₀ : ∀ z, ‖α₀ z‖ ≤ 1) :
    ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m₀ : ℤ) ∣ gCross z₁ z₂ then
          β₀ z₁ * α₀ z₂ *
            ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) *
            ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ : ℝ) : ℂ) * G z₁ z₂
        else 0‖ ≤
      ((8 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
      ((54 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ)) *
      B_op * (16 * (D₁ : ℝ)) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD₀₁
  set P₁ := a₁.primeFactors
  set P₂ := a₂.primeFactors
  have hP1_spec : ∀ p ∈ P₁, p.Prime ∧ Odd p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat ha₁_odd (Nat.dvd_of_mem_primeFactors hp)⟩
  have hP2_spec : ∀ p ∈ P₂, p.Prime ∧ Odd p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat ha₂_odd (Nat.dvd_of_mem_primeFactors hp)⟩
  letI : ∀ p : P₂, NeZero (p.1 ^ (a₂.factorization p.1 + 1)) := fun p =>
    ⟨pow_ne_zero _ (hP2_spec p.1 p.2).1.ne_zero⟩
  let W2 := ∀ p : P₂, ZMod (p.1 ^ (a₂.factorization p.1 + 1)) × ZMod (p.1 ^ (a₂.factorization p.1 + 1))
  let β₁ : GaussianInt → ℂ := fun z₁ =>
    if (∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)
    then β₀ z₁ else 0
  have hβ₁_bd : ∀ z, ‖β₁ z‖ ≤ 1 := fun z => by dsimp only [β₁]; split_ifs; exact hβ₀ z; simp
  set scaleW : ℝ := ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2))
  have hscaleW_pos : 0 < scaleW := Finset.prod_pos fun p _ => by
    have : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (hP2_spec p.1 p.2).1.pos
    positivity
  have hscaleW_nn : 0 ≤ scaleW := hscaleW_pos.le
  have htau2 : (a₂.divisors.card : ℝ) = ∏ p : P₂, ((a₂.factorization p.1 : ℝ) + 1) := by
    rw [Nat.card_divisors (by omega : a₂ ≠ 0), Nat.cast_prod, ← Finset.prod_coe_sort P₂]
    exact Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hper_tuple : ∀ U₁ ∈ P₁.powerset, ∀ U₂ ∈ P₂.powerset, ∀ (c₁ : P₁ → Bool) (c₂ : P₂ → Fin 3),
      ‖∑ w₂ ∈ validWMod2Range k, ∑ wB : W2,
          ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                  ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
              (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                  (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
              (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                  (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
              G z₁ z₂
            else 0‖ ≤
      (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) *
        B_op * (16 * (D₁ : ℝ)) := by
    intro U₁ hU₁ U₂ hU₂ c₁ c₂
    set m₁ := (∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)
    set m₂ := (∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)
    set m_tot := Nat.lcm (Nat.lcm m₀ m₁) m₂
    have hm1_pos : 1 ≤ m₁ := Nat.mul_pos
      (Finset.prod_pos fun p hp => Nat.pow_pos (hP1_spec p hp).1.pos)
      (Finset.prod_pos fun p hp => (hP1_spec p (Finset.mem_powerset.mp hU₁ hp)).1.pos)
    have hm2_pos : 1 ≤ m₂ := Nat.mul_pos
      (Finset.prod_pos fun p hp => Nat.pow_pos (hP2_spec p hp).1.pos)
      (Finset.prod_pos fun p hp => (hP2_spec p (Finset.mem_powerset.mp hU₂ hp)).1.pos)
    have hmtot_pos : 1 ≤ m_tot := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)) (by omega))
    let F₁ : (ℕ × ℕ) × W2 → GaussianInt → ℂ := fun ww z₁ =>
      β₁ z₁ * (if validWMod2Pred k ww.1 z₁ then (1 : ℂ) else 0) *
        (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
          (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₁) : ℝ) : ℂ)
    let F₂ : (ℕ × ℕ) × W2 → GaussianInt → ℂ := fun ww z₂ =>
      α₀ z₂ * (if validWMod2Pred k ww.1 z₂ then (1 : ℂ) else 0) *
        (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
          (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₂) : ℝ) : ℂ)
    set Wtot := validWMod2Range k ×ˢ (Finset.univ : Finset W2)
    have hcs_w :
        (∑ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) *
                      Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2)) ≤
        Real.sqrt (∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) *
        Real.sqrt (∑ ww ∈ Wtot, ∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Wtot
        (fun ww => Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2))
        (fun ww => Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2))
      have h1 : ∀ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) ^ 2 =
          ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2 := fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : ∀ ww ∈ Wtot, Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2) ^ 2 =
          ∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2 := fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at hcs
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hsum_F1 : ∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2 ≤
        (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)) := by
      rw [Finset.sum_comm]
      have hper_z : ∀ z₁ ∈ gBoxAll D₀ D₁,
          ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2 ≤
          (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by
        intro z₁ hz₁
        rcases mem_gBoxAll_iff.mp hz₁ with ⟨hprim, hodd, _, _⟩
        have hfact : ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2 ≤
            (∑ w₂ ∈ validWMod2Range k, ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2) *
            (∑ wB : W2, ∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁ ^ 2) := by
          dsimp only [Wtot]; rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_le_sum fun w₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun wB _ => ?_
          dsimp only [F₁]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, mul_pow,
              sq_abs, sq_abs, Finset.prod_pow]
          have hβsq : ‖β₁ z₁‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hβ₁_bd z₁)
          have hc1sq : (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) ^ 2 ≤ 1 := by
            rw [← sq_abs, Finset.abs_prod]
            refine pow_le_one₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
            exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun p _ => abs_cleanAtomInd_le p.1 (c₁ p) z₁)).trans_eq Finset.prod_const_one
          have hnn_p : 0 ≤ (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) ^ 2 := sq_nonneg _
          have hnn_i : 0 ≤ ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2 := sq_nonneg _
          have h12 : ‖β₁ z₁‖ ^ 2 * ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2 ≤
              ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2 := by nlinarith
          have h34 : (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) ^ 2 *
              (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) ^ 2 ≤
              (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) ^ 2 := by nlinarith
          exact mul_le_mul h12 h34 (mul_nonneg (sq_nonneg _) hnn_p) hnn_i
        have hbad_sum : scaleW * (∑ wB : W2, ∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁ ^ 2) ≤
            (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
          dsimp only [scaleW]
          rw [← Fintype.prod_sum (fun p w => badAtomA p.1 (a₂.factorization p.1) (c₂ p) w z₁ ^ 2),
              ← Finset.prod_mul_distrib]
          calc ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2)) *
                ∑ w, badAtomA p.1 (a₂.factorization p.1) (c₂ p) w z₁ ^ 2
              ≤ ∏ p : P₂, (9 * ((a₂.factorization p.1 : ℝ) + 1)) :=
                Finset.prod_le_prod₀
                  (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  (fun p _ => (badAtom_avg_sq_le (hP2_spec p.1 p.2).1 (hP2_spec p.1 p.2).2 (c₂ p) hprim).1)
            _ = (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, htau2]
        have hbad_le : (∑ wB : W2, ∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁ ^ 2) ≤
            (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hscaleW_pos, mul_comm]; exact hbad_sum
        calc ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2
            ≤ (8 * (4 ^ k : ℝ)) * ((1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
              hfact.trans (mul_le_mul (sum_validWMod2Pred_sq_le k hodd) hbad_le
                (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity))
          _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by ring
      calc ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2
          ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
            Finset.sum_le_sum hper_z
        _ = ((gBoxAll D₀ D₁).card : ℝ) * ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (D₁ : ℝ)) * ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁) (by positivity)
        _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)) := by ring
    have hsum_F2 : ∑ ww ∈ Wtot, ∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2 ≤
        (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)) := by
      rw [Finset.sum_comm]
      have hper_z : ∀ z₂ ∈ gBoxAll D₀ D₁,
          ∑ ww ∈ Wtot, ‖F₂ ww z₂‖ ^ 2 ≤
          (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by
        intro z₂ hz₂
        rcases mem_gBoxAll_iff.mp hz₂ with ⟨hprim, hodd, _, _⟩
        have hfact : ∑ ww ∈ Wtot, ‖F₂ ww z₂‖ ^ 2 ≤
            (∑ w₂ ∈ validWMod2Range k, ‖if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0‖ ^ 2) *
            (∑ wB : W2, ∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂ ^ 2) := by
          dsimp only [Wtot]; rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_le_sum fun w₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun wB _ => ?_
          dsimp only [F₂]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, mul_pow,
              sq_abs, sq_abs, Finset.prod_pow]
          have hαsq : ‖α₀ z₂‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hα₀ z₂)
          have hc1sq : (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) ^ 2 ≤ 1 := by
            rw [← sq_abs, Finset.abs_prod]
            refine pow_le_one₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
            exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun p _ => abs_cleanAtomInd_le p.1 (c₁ p) z₂)).trans_eq Finset.prod_const_one
          have hnn_p : 0 ≤ (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) ^ 2 := sq_nonneg _
          have hnn_i : 0 ≤ ‖if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0‖ ^ 2 := sq_nonneg _
          have h12 : ‖α₀ z₂‖ ^ 2 * ‖if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0‖ ^ 2 ≤
              ‖if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0‖ ^ 2 := by nlinarith
          have h34 : (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) ^ 2 *
              (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) ^ 2 ≤
              (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) ^ 2 := by nlinarith
          exact mul_le_mul h12 h34 (mul_nonneg (sq_nonneg _) hnn_p) hnn_i
        have hbad_sum : scaleW * (∑ wB : W2, ∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂ ^ 2) ≤
            (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
          dsimp only [scaleW]
          rw [← Fintype.prod_sum (fun p w => badAtomB p.1 (a₂.factorization p.1) (c₂ p) w z₂ ^ 2),
              ← Finset.prod_mul_distrib]
          calc ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2)) *
                ∑ w, badAtomB p.1 (a₂.factorization p.1) (c₂ p) w z₂ ^ 2
              ≤ ∏ p : P₂, (9 * ((a₂.factorization p.1 : ℝ) + 1)) :=
                Finset.prod_le_prod₀
                  (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  (fun p _ => (badAtom_avg_sq_le (hP2_spec p.1 p.2).1 (hP2_spec p.1 p.2).2 (c₂ p) hprim).2)
            _ = (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, htau2]
        have hbad_le : (∑ wB : W2, ∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂ ^ 2) ≤
            (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hscaleW_pos, mul_comm]; exact hbad_sum
        calc ∑ ww ∈ Wtot, ‖F₂ ww z₂‖ ^ 2
            ≤ (8 * (4 ^ k : ℝ)) * ((1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
              hfact.trans (mul_le_mul (sum_validWMod2Pred_sq_le k hodd) hbad_le
                (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity))
          _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by ring
      calc ∑ z₂ ∈ gBoxAll D₀ D₁, ∑ ww ∈ Wtot, ‖F₂ ww z₂‖ ^ 2
          ≤ ∑ _z₂ ∈ gBoxAll D₀ D₁, ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
            Finset.sum_le_sum hper_z
        _ = ((gBoxAll D₀ D₁).card : ℝ) * ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (D₁ : ℝ)) * ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁) (by positivity)
        _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)) := by ring
    set R := (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ))
    have hR_nn : 0 ≤ R := by positivity
    calc ‖∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m_tot : ℤ) ∣ gCross z₁ z₂ then F₁ (w₂, wB) z₁ * F₂ (w₂, wB) z₂ * G z₁ z₂ else 0‖
        = ‖∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m_tot : ℤ) ∣ gCross z₁ z₂ then F₁ ww z₁ * F₂ ww z₂ * G z₁ z₂ else 0‖ := by
            dsimp only [Wtot]; rw [Finset.sum_product]
      _ ≤ ∑ ww ∈ Wtot, ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m_tot : ℤ) ∣ gCross z₁ z₂ then F₁ ww z₁ * F₂ ww z₂ * G z₁ z₂ else 0‖ := norm_sum_le _ _
      _ ≤ ∑ ww ∈ Wtot, B_op * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) *
            Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2) :=
            Finset.sum_le_sum fun ww _ => hOp m_tot hmtot_pos (F₁ ww) (F₂ ww)
      _ = B_op * ∑ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) *
            Real.sqrt (∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ B_op * (Real.sqrt (∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) *
            Real.sqrt (∑ ww ∈ Wtot, ∑ z₂ ∈ gBoxAll D₀ D₁, ‖F₂ ww z₂‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_w hB_nn
      _ ≤ B_op * (Real.sqrt R * Real.sqrt R) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.sqrt_le_sqrt hsum_F1) (Real.sqrt_le_sqrt hsum_F2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              hB_nn
      _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_op * (16 * (D₁ : ℝ)) := by
            rw [Real.mul_self_sqrt hR_nn]; dsimp only [R]; ring
  rw [sum_validWMod2_triple_eq ha₁_ge1 ha₁_odd ha₂_ge1 ha₂_odd β₀ α₀ G,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc1_bd : ∀ c₁ : P₁ → Bool, ‖((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ P₁.card / (a₁ : ℝ) := by
    intro c₁
    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    have ha1_prod : (∏ p : P₁, (p.1 : ℝ)) = (a₁ : ℝ) := by
      rw [Finset.prod_coe_sort P₁ (fun p => (p : ℝ)), ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha₁_sqf]
    calc ∏ p : P₁, |cleanAtomCoef p.1 (c₁ p)|
        ≤ ∏ p : P₁, (2 / (p.1 : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun p _ => abs_cleanAtomCoef_le (hP1_spec p.1 p.2).1 (hP1_spec p.1 p.2).2 (c₁ p))
      _ = (2 : ℝ) ^ P₁.card / (a₁ : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ha1_prod]
  have hcard_c1 : ((Finset.univ : Finset (P₁ → Bool)).card : ℝ) = (2 : ℝ) ^ P₁.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; norm_cast
  have hcard_c2 : ((Finset.univ : Finset (P₂ → Fin 3)).card : ℝ) = (3 : ℝ) ^ P₂.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; norm_cast
  have hscale_cancel : (1 / (8 * (4 ^ k : ℝ))) * (scaleW * ((8 * (4 ^ k : ℝ)) * (1 / scaleW))) = 1 := by
    have h4k_ne : (8 * (4 ^ k : ℝ)) ≠ 0 := by positivity
    have hs_ne : scaleW ≠ 0 := hscaleW_pos.ne'
    field_simp [h4k_ne, hs_ne]
  have hnorm_sum :
      ‖∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
        ((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card * ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
        ∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
            (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
            (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
            G z₁ z₂
          else 0‖ ≤
      (2 : ℝ) ^ P₁.card * (2 : ℝ) ^ P₂.card * (2 : ℝ) ^ P₁.card * (3 : ℝ) ^ P₂.card *
        (((2 : ℝ) ^ P₁.card / (a₁ : ℝ)) * scaleW *
          ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_op * (16 * (D₁ : ℝ)))) := by
    calc _ ≤ ∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
              (((2 : ℝ) ^ P₁.card / (a₁ : ℝ)) * scaleW *
                ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_op * (16 * (D₁ : ℝ)))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun U₁ hU₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun U₂ hU₂ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun c₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun c₂ _ => by
                  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
                      one_pow, one_pow, one_mul, one_mul, Complex.norm_real scaleW, Real.norm_of_nonneg hscaleW_nn]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right (hc1_bd c₁) hscaleW_nn)
                    (hper_tuple U₁ hU₁ U₂ hU₂ c₁ c₂) (norm_nonneg _) (by positivity)))))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            hcard_c1, hcard_c2]
          ring
  calc (1 / (8 * (4 ^ k : ℝ))) * _
      ≤ (1 / (8 * (4 ^ k : ℝ))) *
          ((2 : ℝ) ^ P₁.card * (2 : ℝ) ^ P₂.card * (2 : ℝ) ^ P₁.card * (3 : ℝ) ^ P₂.card *
            (((2 : ℝ) ^ P₁.card / (a₁ : ℝ)) * scaleW *
              ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_op * (16 * (D₁ : ℝ))))) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = ((1 / (8 * (4 ^ k : ℝ))) * (scaleW * ((8 * (4 ^ k : ℝ)) * (1 / scaleW)))) *
          (((2 * 2 * 2 : ℝ) ^ P₁.card / (a₁ : ℝ)) *
           ((2 * 3 * 9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_op * (16 * (D₁ : ℝ))) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ = ((8 : ℝ) ^ P₁.card / (a₁ : ℝ)) * ((54 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_op * (16 * (D₁ : ℝ)) := by
        rw [hscale_cancel, one_mul]; norm_num

set_option maxHeartbeats 1200000 in
/-- Seam (`L² × L∞`) counterpart of `decoupled_triple_l2_bound`:
given an operator bound `(m : ℝ) * B_seam * √(∑ ‖β‖²) * M_α`, decouples `validWMod2 * tripleLocalWeight 1 a₁ a₂`
with exact `scaleW` cancellation and only a polynomial factor in `(m₀, a₁, a₂, √(4^k))`! -/
theorem decoupled_triple_linf_bound {D₀ D₁ k m₀ a₁ a₂ : ℕ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hm₀ : 1 ≤ m₀)
    (ha₁_ge1 : 1 ≤ a₁) (ha₁_odd : Odd a₁) (ha₁_sqf : Squarefree a₁)
    (ha₂_ge1 : 1 ≤ a₂) (ha₂_odd : Odd a₂)
    (G : GaussianInt → GaussianInt → ℂ)
    {B_seam : ℝ} (hB_nn : 0 ≤ B_seam)
    (hOp : ∀ (m : ℕ), 1 ≤ m → ∀ (β α : GaussianInt → ℂ) {M_α : ℝ}, 0 < M_α → (∀ z, ‖α z‖ ≤ M_α) →
      ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if (m : ℤ) ∣ gCross z₁ z₂ then β z₁ * α z₂ * G z₁ z₂ else 0‖ ≤
        (m : ℝ) * B_seam * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖β z₁‖ ^ 2) * M_α)
    (β₀ α₀ : GaussianInt → ℂ) (hβ₀ : ∀ z, ‖β₀ z‖ ≤ 1) (hα₀ : ∀ z, ‖α₀ z‖ ≤ 1) :
    ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        if (m₀ : ℤ) ∣ gCross z₁ z₂ then
          β₀ z₁ * α₀ z₂ *
            ((((validWMod2 k 3 z₁ z₂).card : ℝ) / (8 * (4 ^ k : ℝ)) : ℝ) : ℂ) *
            ((tripleLocalWeight 1 a₁ a₂ z₁ z₂ : ℝ) : ℂ) * G z₁ z₂
        else 0‖ ≤
      ((8 : ℝ) ^ a₁.primeFactors.card * (a₁ : ℝ)) *
      ((54 : ℝ) ^ a₂.primeFactors.card * (a₂ : ℝ) ^ 4 * (a₂.divisors.card : ℝ)) *
      (m₀ : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ)) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD₀₁
  set P₁ := a₁.primeFactors
  set P₂ := a₂.primeFactors
  have hP1_spec : ∀ p ∈ P₁, p.Prime ∧ Odd p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat ha₁_odd (Nat.dvd_of_mem_primeFactors hp)⟩
  have hP2_spec : ∀ p ∈ P₂, p.Prime ∧ Odd p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat ha₂_odd (Nat.dvd_of_mem_primeFactors hp)⟩
  letI : ∀ p : P₂, NeZero (p.1 ^ (a₂.factorization p.1 + 1)) := fun p =>
    ⟨pow_ne_zero _ (hP2_spec p.1 p.2).1.ne_zero⟩
  let W2 := ∀ p : P₂, ZMod (p.1 ^ (a₂.factorization p.1 + 1)) × ZMod (p.1 ^ (a₂.factorization p.1 + 1))
  let β₁ : GaussianInt → ℂ := fun z₁ =>
    if (∀ p ∈ P₁, ¬ (p : ℤ) ∣ z₁.re) ∧ (∀ p ∈ P₂, 2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)
    then β₀ z₁ else 0
  have hβ₁_bd : ∀ z, ‖β₁ z‖ ≤ 1 := fun z => by dsimp only [β₁]; split_ifs; exact hβ₀ z; simp
  set scaleW : ℝ := ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2))
  have hscaleW_pos : 0 < scaleW := Finset.prod_pos fun p _ => by
    have : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (hP2_spec p.1 p.2).1.pos
    positivity
  have hscaleW_nn : 0 ≤ scaleW := hscaleW_pos.le
  have htau2 : (a₂.divisors.card : ℝ) = ∏ p : P₂, ((a₂.factorization p.1 : ℝ) + 1) := by
    rw [Nat.card_divisors (by omega : a₂ ≠ 0), Nat.cast_prod, ← Finset.prod_coe_sort P₂]
    exact Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hcard_W2 : ((Finset.univ : Finset W2).card : ℝ) = 1 / scaleW := by
    rw [Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
    dsimp only [scaleW]
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow, one_div, inv_inv, sq]
  have ha1_prod : (∏ p ∈ P₁, p) = a₁ := Nat.prod_primeFactors_of_squarefree ha₁_sqf
  have ha2_prod : (∏ p ∈ P₂, p ^ a₂.factorization p) = a₂ :=
    (Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)).symm
  have hrad2_le : (∏ p ∈ P₂, p) ≤ a₂ := natRad_le ha₂_ge1
  have hMα_pos : 0 < (3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2 := by positivity
  have hper_tuple : ∀ U₁ ∈ P₁.powerset, ∀ U₂ ∈ P₂.powerset, ∀ (c₁ : P₁ → Bool) (c₂ : P₂ → Fin 3),
      ‖∑ w₂ ∈ validWMod2Range k, ∑ wB : W2,
          ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                  ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
              (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                  (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
              (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
                (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                  (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
              G z₁ z₂
            else 0‖ ≤
      ((m₀ : ℝ) * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) * ((3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2) *
        (8 * (4 ^ k : ℝ)) * (1 / scaleW) * Real.sqrt (8 * (4 ^ k : ℝ)) *
        Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ)) := by
    intro U₁ hU₁ U₂ hU₂ c₁ c₂
    set m₁ := (∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)
    set m₂ := (∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)
    set m_tot := Nat.lcm (Nat.lcm m₀ m₁) m₂
    have hm1_pos : 1 ≤ m₁ := Nat.mul_pos
      (Finset.prod_pos fun p hp => Nat.pow_pos (hP1_spec p hp).1.pos)
      (Finset.prod_pos fun p hp => (hP1_spec p (Finset.mem_powerset.mp hU₁ hp)).1.pos)
    have hm2_pos : 1 ≤ m₂ := Nat.mul_pos
      (Finset.prod_pos fun p hp => Nat.pow_pos (hP2_spec p hp).1.pos)
      (Finset.prod_pos fun p hp => (hP2_spec p (Finset.mem_powerset.mp hU₂ hp)).1.pos)
    have hmtot_pos : 1 ≤ m_tot := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)) (by omega))
    have hmtot_le : (m_tot : ℝ) ≤ (m₀ : ℝ) * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 := by
      have h1 : m₁ ≤ a₁ * a₁ := by
        have hp1 : (∏ p ∈ P₁, p ^ 1) = a₁ := by simp only [pow_one, ha1_prod]
        have hu1 : (∏ p ∈ U₁, p) ≤ a₁ := by
          rw [← ha1_prod]
          exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.mem_powerset.mp hU₁)
            (fun p hp _ => (hP1_spec p hp).1.one_le)
        exact Nat.mul_le_mul hp1.le hu1
      have h2 : m₂ ≤ a₂ * a₂ := by
        have hu2 : (∏ p ∈ U₂, p) ≤ a₂ :=
          (Finset.prod_le_prod_of_subset_of_one_le' (Finset.mem_powerset.mp hU₂)
            (fun p hp _ => (hP2_spec p hp).1.one_le)).trans hrad2_le
        exact Nat.mul_le_mul ha2_prod.le hu2
      have hlcm_le : m_tot ≤ m₀ * m₁ * m₂ := by
        have hA : Nat.lcm m₀ m₁ ≤ m₀ * m₁ := Nat.le_of_dvd (Nat.mul_pos hm₀ hm1_pos) (Nat.lcm_dvd_mul m₀ m₁)
        have hB : Nat.lcm (Nat.lcm m₀ m₁) m₂ ≤ Nat.lcm m₀ m₁ * m₂ :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))) hm2_pos)
            (Nat.lcm_dvd_mul _ m₂)
        exact hB.trans (Nat.mul_le_mul_right m₂ hA)
      have hnat : m_tot ≤ m₀ * (a₁ * a₁) * (a₂ * a₂) :=
        hlcm_le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left m₀ h1) h2)
      have hR : (m_tot : ℝ) ≤ ((m₀ * (a₁ * a₁) * (a₂ * a₂) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith
    let F₁ : (ℕ × ℕ) × W2 → GaussianInt → ℂ := fun ww z₁ =>
      β₁ z₁ * (if validWMod2Pred k ww.1 z₁ then (1 : ℂ) else 0) *
        (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
          (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₁) : ℝ) : ℂ)
    let F₂ : (ℕ × ℕ) × W2 → GaussianInt → ℂ := fun ww z₂ =>
      α₀ z₂ * (if validWMod2Pred k ww.1 z₂ then (1 : ℂ) else 0) *
        (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
          (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₂) : ℝ) : ℂ)
    set Wtot := validWMod2Range k ×ˢ (Finset.univ : Finset W2)
    have hF2_linf : ∀ ww z₂, ‖F₂ ww z₂‖ ≤ (3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2 := by
      intro ww z₂
      dsimp only [F₂]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have h1 : ‖α₀ z₂‖ ≤ 1 := hα₀ z₂
      have h2 : ‖if validWMod2Pred k ww.1 z₂ then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> norm_num
      have h3 : (∏ p : P₁, |cleanAtomInd p.1 (c₁ p) z₂|) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun p _ => abs_cleanAtomInd_le p.1 (c₁ p) z₂)).trans_eq Finset.prod_const_one
      have h4 : (∏ p : P₂, |badAtomB p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₂|) ≤
          (3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2 := by
        calc ∏ p : P₂, |badAtomB p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₂|
            ≤ ∏ p : P₂, (3 * ((p.1 : ℝ) ^ (a₂.factorization p.1 + 1))) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                (fun p _ => (abs_badAtom_le (hP2_spec p.1 p.2).1 (hP2_spec p.1 p.2).2 (c₂ p) (ww.2 p) z₂).2)
          _ = (3 : ℝ) ^ P₂.card * (∏ p ∈ P₂, (p : ℝ) ^ a₂.factorization p) * (∏ p ∈ P₂, (p : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                  Finset.prod_coe_sort P₂ (fun p => (p : ℝ) ^ (a₂.factorization p + 1)), mul_assoc]
              congr 1
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun p _ => pow_succ (p : ℝ) _
          _ ≤ (3 : ℝ) ^ P₂.card * (a₂ : ℝ) * (a₂ : ℝ) := by
              have hpa : (∏ p ∈ P₂, (p : ℝ) ^ a₂.factorization p) = (a₂ : ℝ) := by
                simp_rw [← Nat.cast_pow]; rw [← Nat.cast_prod, ha2_prod]
              have hpr : (∏ p ∈ P₂, (p : ℝ)) ≤ (a₂ : ℝ) := by
                rw [← Nat.cast_prod]; exact_mod_cast hrad2_le
              rw [hpa]
              exact mul_le_mul_of_nonneg_left hpr (by positivity)
          _ = (3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2 := by ring
      have h12 : ‖α₀ z₂‖ * ‖if validWMod2Pred k ww.1 z₂ then (1 : ℂ) else 0‖ ≤ 1 := by
        nlinarith [norm_nonneg (α₀ z₂), norm_nonneg (if validWMod2Pred k ww.1 z₂ then (1 : ℂ) else 0)]
      have h34 : (∏ p : P₁, |cleanAtomInd p.1 (c₁ p) z₂|) *
          (∏ p : P₂, |badAtomB p.1 (a₂.factorization p.1) (c₂ p) (ww.2 p) z₂|) ≤
          (3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2 :=
        (mul_le_mul h3 h4 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul h12 h34
        (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
        zero_le_one).trans_eq (one_mul _)
    have hsum_F1 : ∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2 ≤
        (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)) := by
      rw [Finset.sum_comm]
      have hper_z : ∀ z₁ ∈ gBoxAll D₀ D₁,
          ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2 ≤
          (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by
        intro z₁ hz₁
        rcases mem_gBoxAll_iff.mp hz₁ with ⟨hprim, hodd, _, _⟩
        have hfact : ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2 ≤
            (∑ w₂ ∈ validWMod2Range k, ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2) *
            (∑ wB : W2, ∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁ ^ 2) := by
          dsimp only [Wtot]; rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_le_sum fun w₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun wB _ => ?_
          dsimp only [F₁]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, mul_pow,
              sq_abs, sq_abs, Finset.prod_pow]
          have hβsq : ‖β₁ z₁‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hβ₁_bd z₁)
          have hc1sq : (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) ^ 2 ≤ 1 := by
            rw [← sq_abs, Finset.abs_prod]
            refine pow_le_one₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
            exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun p _ => abs_cleanAtomInd_le p.1 (c₁ p) z₁)).trans_eq Finset.prod_const_one
          have hnn_p : 0 ≤ (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) ^ 2 := sq_nonneg _
          have hnn_i : 0 ≤ ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2 := sq_nonneg _
          have h12 : ‖β₁ z₁‖ ^ 2 * ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2 ≤
              ‖if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0‖ ^ 2 := by nlinarith
          have h34 : (∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) ^ 2 *
              (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) ^ 2 ≤
              (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) ^ 2 := by nlinarith
          exact mul_le_mul h12 h34 (mul_nonneg (sq_nonneg _) hnn_p) hnn_i
        have hbad_sum : scaleW * (∑ wB : W2, ∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁ ^ 2) ≤
            (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
          dsimp only [scaleW]
          rw [← Fintype.prod_sum (fun p w => badAtomA p.1 (a₂.factorization p.1) (c₂ p) w z₁ ^ 2),
              ← Finset.prod_mul_distrib]
          calc ∏ p : P₂, (1 / ((p.1 ^ (a₂.factorization p.1 + 1) : ℝ) ^ 2)) *
                ∑ w, badAtomA p.1 (a₂.factorization p.1) (c₂ p) w z₁ ^ 2
              ≤ ∏ p : P₂, (9 * ((a₂.factorization p.1 : ℝ) + 1)) :=
                Finset.prod_le_prod₀
                  (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  (fun p _ => (badAtom_avg_sq_le (hP2_spec p.1 p.2).1 (hP2_spec p.1 p.2).2 (c₂ p) hprim).1)
            _ = (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, htau2]
        have hbad_le : (∑ wB : W2, ∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁ ^ 2) ≤
            (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hscaleW_pos, mul_comm]; exact hbad_sum
        calc ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2
            ≤ (8 * (4 ^ k : ℝ)) * ((1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
              hfact.trans (mul_le_mul (sum_validWMod2Pred_sq_le k hodd) hbad_le
                (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity))
          _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) := by ring
      calc ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ ww ∈ Wtot, ‖F₁ ww z₁‖ ^ 2
          ≤ ∑ _z₁ ∈ gBoxAll D₀ D₁, ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
            Finset.sum_le_sum hper_z
        _ = ((gBoxAll D₀ D₁).card : ℝ) * ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (D₁ : ℝ)) * ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁) (by positivity)
        _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)) := by ring
    have hcard_Wtot : (Wtot.card : ℝ) ≤ (8 * (4 ^ k : ℝ)) ^ 2 * (1 / scaleW) := by
      dsimp only [Wtot]
      rw [Finset.card_product, Nat.cast_mul, hcard_W2]
      exact mul_le_mul_of_nonneg_right (card_validWMod2Range_le k) (by positivity)
    have hcs_1 : (∑ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2)) ≤
        (8 * (4 ^ k : ℝ)) * (1 / scaleW) * Real.sqrt (8 * (4 ^ k : ℝ)) *
          Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * Real.sqrt (16 * (D₁ : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Wtot (fun _ => (1 : ℝ))
        (fun ww => Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2))
      have h1 : ∀ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) ^ 2 =
          ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2 := fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [Finset.sum_congr rfl h1] at hcs
      have hsq : (∑ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2)) ≤
          Real.sqrt ((Wtot.card : ℝ) * (∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2)) :=
        Real.le_sqrt_of_sq_le hcs
      calc (∑ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2))
          ≤ Real.sqrt (((8 * (4 ^ k : ℝ)) ^ 2 * (1 / scaleW)) *
              ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ)))) :=
            hsq.trans (Real.sqrt_le_sqrt (mul_le_mul hcard_Wtot hsum_F1
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
        _ = Real.sqrt (((8 * (4 ^ k : ℝ)) * (1 / scaleW)) ^ 2 *
              ((8 * (4 ^ k : ℝ)) * (((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * (16 * (D₁ : ℝ))))) := by
            congr 1; ring
        _ = (8 * (4 ^ k : ℝ)) * (1 / scaleW) * Real.sqrt (8 * (4 ^ k : ℝ)) *
              Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * Real.sqrt (16 * (D₁ : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
                Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * (4 ^ k : ℝ)),
                Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))]; ring
    calc ‖∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m_tot : ℤ) ∣ gCross z₁ z₂ then F₁ (w₂, wB) z₁ * F₂ (w₂, wB) z₂ * G z₁ z₂ else 0‖
        = ‖∑ ww ∈ Wtot, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m_tot : ℤ) ∣ gCross z₁ z₂ then F₁ ww z₁ * F₂ ww z₂ * G z₁ z₂ else 0‖ := by
            dsimp only [Wtot]; rw [Finset.sum_product]
      _ ≤ ∑ ww ∈ Wtot, ‖∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
            if (m_tot : ℤ) ∣ gCross z₁ z₂ then F₁ ww z₁ * F₂ ww z₂ * G z₁ z₂ else 0‖ := norm_sum_le _ _
      _ ≤ ∑ ww ∈ Wtot, (m_tot : ℝ) * B_seam * Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) *
            ((3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2) :=
            Finset.sum_le_sum fun ww _ => hOp m_tot hmtot_pos (F₁ ww) (F₂ ww) hMα_pos (hF2_linf ww)
      _ = (m_tot : ℝ) * ((3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2) * B_seam *
            ∑ ww ∈ Wtot, Real.sqrt (∑ z₁ ∈ gBoxAll D₀ D₁, ‖F₁ ww z₁‖ ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ((m₀ : ℝ) * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) * ((3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2) * B_seam *
            ((8 * (4 ^ k : ℝ)) * (1 / scaleW) * Real.sqrt (8 * (4 ^ k : ℝ)) *
              Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * Real.sqrt (16 * (D₁ : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmtot_le (by positivity)) hB_nn)
              hcs_1 (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  rw [sum_validWMod2_triple_eq ha₁_ge1 ha₁_odd ha₂_ge1 ha₂_odd β₀ α₀ G,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc1_bd : ∀ c₁ : P₁ → Bool, ‖((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ P₁.card / (a₁ : ℝ) := by
    intro c₁
    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    have ha1_p : (∏ p : P₁, (p.1 : ℝ)) = (a₁ : ℝ) := by
      rw [Finset.prod_coe_sort P₁ (fun p => (p : ℝ)), ← Nat.cast_prod, ha1_prod]
    calc ∏ p : P₁, |cleanAtomCoef p.1 (c₁ p)|
        ≤ ∏ p : P₁, (2 / (p.1 : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun p _ => abs_cleanAtomCoef_le (hP1_spec p.1 p.2).1 (hP1_spec p.1 p.2).2 (c₁ p))
      _ = (2 : ℝ) ^ P₁.card / (a₁ : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ha1_p]
  have hcard_c1 : ((Finset.univ : Finset (P₁ → Bool)).card : ℝ) = (2 : ℝ) ^ P₁.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; norm_cast
  have hcard_c2 : ((Finset.univ : Finset (P₂ → Fin 3)).card : ℝ) = (3 : ℝ) ^ P₂.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; norm_cast
  have hscale_cancel : (1 / (8 * (4 ^ k : ℝ))) * (scaleW * ((8 * (4 ^ k : ℝ)) * (1 / scaleW))) = 1 := by
    have h4k_ne : (8 * (4 ^ k : ℝ)) ≠ 0 := by positivity
    have hs_ne : scaleW ≠ 0 := hscaleW_pos.ne'
    field_simp [h4k_ne, hs_ne]
  have ha1_cancel : ((1 / (a₁ : ℝ)) * (a₁ : ℝ) ^ 2) = (a₁ : ℝ) := by
    have ha1_ne : (a₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : a₁ ≠ 0)
    field_simp [ha1_ne]
  have hsq_tau : (3 : ℝ) ^ P₂.card * Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) ≤
      (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) := by
    have htau1 : (1 : ℝ) ≤ (a₂.divisors.card : ℝ) := by
      have : 1 ≤ a₂.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hsqrt_le : Real.sqrt (a₂.divisors.card : ℝ) ≤ (a₂.divisors.card : ℝ) := by
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [htau1]⟩
    have h9 : Real.sqrt ((9 : ℝ) ^ P₂.card) = (3 : ℝ) ^ P₂.card := by
      rw [show (9 : ℝ) ^ P₂.card = ((3 : ℝ) ^ P₂.card) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_mul (by positivity), h9]
    calc (3 : ℝ) ^ P₂.card * ((3 : ℝ) ^ P₂.card * Real.sqrt (a₂.divisors.card : ℝ))
        = (9 : ℝ) ^ P₂.card * Real.sqrt (a₂.divisors.card : ℝ) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  set B_t := ((m₀ : ℝ) * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) * ((3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 2) *
      (8 * (4 ^ k : ℝ)) * (1 / scaleW) * Real.sqrt (8 * (4 ^ k : ℝ)) *
      Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ))
  have hnorm_sum :
      ‖∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
        ((-1 : ℂ) ^ U₁.card * (-1 : ℂ) ^ U₂.card * ((∏ p : P₁, cleanAtomCoef p.1 (c₁ p) : ℝ) : ℂ) * (scaleW : ℂ)) *
        ∑ w₂ ∈ validWMod2Range k, ∑ wB : W2, ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
          if ((Nat.lcm (Nat.lcm m₀ ((∏ p ∈ P₁, p ^ 1) * (∏ p ∈ U₁, p)))
                ((∏ p ∈ P₂, p ^ a₂.factorization p) * (∏ p ∈ U₂, p)) : ℕ) : ℤ) ∣ gCross z₁ z₂ then
            (β₁ z₁ * (if validWMod2Pred k w₂ z₁ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₁) *
                (∏ p : P₂, badAtomA p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₁) : ℝ) : ℂ)) *
            (α₀ z₂ * (if validWMod2Pred k w₂ z₂ then (1 : ℂ) else 0) *
              (((∏ p : P₁, cleanAtomInd p.1 (c₁ p) z₂) *
                (∏ p : P₂, badAtomB p.1 (a₂.factorization p.1) (c₂ p) (wB p) z₂) : ℝ) : ℂ)) *
            G z₁ z₂
          else 0‖ ≤
      (2 : ℝ) ^ P₁.card * (2 : ℝ) ^ P₂.card * (2 : ℝ) ^ P₁.card * (3 : ℝ) ^ P₂.card *
        (((2 : ℝ) ^ P₁.card / (a₁ : ℝ)) * scaleW * B_t) := by
    calc _ ≤ ∑ U₁ ∈ P₁.powerset, ∑ U₂ ∈ P₂.powerset, ∑ c₁ : (P₁ → Bool), ∑ c₂ : (P₂ → Fin 3),
              (((2 : ℝ) ^ P₁.card / (a₁ : ℝ)) * scaleW * B_t) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun U₁ hU₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun U₂ hU₂ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun c₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun c₂ _ => by
                  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
                      one_pow, one_pow, one_mul, one_mul, Complex.norm_real scaleW, Real.norm_of_nonneg hscaleW_nn]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right (hc1_bd c₁) hscaleW_nn)
                    (hper_tuple U₁ hU₁ U₂ hU₂ c₁ c₂) (norm_nonneg _) (by positivity)))))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            hcard_c1, hcard_c2]
          ring
  calc (1 / (8 * (4 ^ k : ℝ))) * _
      ≤ (1 / (8 * (4 ^ k : ℝ))) *
          ((2 : ℝ) ^ P₁.card * (2 : ℝ) ^ P₂.card * (2 : ℝ) ^ P₁.card * (3 : ℝ) ^ P₂.card *
            (((2 : ℝ) ^ P₁.card / (a₁ : ℝ)) * scaleW * B_t)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = ((1 / (8 * (4 ^ k : ℝ))) * (scaleW * ((8 * (4 ^ k : ℝ)) * (1 / scaleW)))) *
          ((2 * 2 * 2 : ℝ) ^ P₁.card * ((1 / (a₁ : ℝ)) * (a₁ : ℝ) ^ 2)) *
          ((2 * 3 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 4 *
            ((3 : ℝ) ^ P₂.card * Real.sqrt ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ)))) *
          (m₀ : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ)) := by
        dsimp only [B_t]; rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ 1 * ((8 : ℝ) ^ P₁.card * (a₁ : ℝ)) *
          ((6 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 4 * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) *
          (m₀ : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ)) := by
        rw [hscale_cancel, ha1_cancel]
        have h222 : (2 * 2 * 2 : ℝ) = 8 := by norm_num
        have h23 : (2 * 3 : ℝ) = 6 := by norm_num
        rw [h222, h23]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsq_tau (by positivity))
                  (by positivity))
                (by positivity))
              (by positivity))
            hB_nn)
          (by positivity)
    _ = ((8 : ℝ) ^ P₁.card * (a₁ : ℝ)) *
          ((54 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 4 * (a₂.divisors.card : ℝ)) *
          (m₀ : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ)) := by
        have h54 : (6 : ℝ) ^ P₂.card * (9 : ℝ) ^ P₂.card = (54 : ℝ) ^ P₂.card := by
          rw [← mul_pow]; norm_num
        calc 1 * ((8 : ℝ) ^ P₁.card * (a₁ : ℝ)) *
              ((6 : ℝ) ^ P₂.card * (a₂ : ℝ) ^ 4 * ((9 : ℝ) ^ P₂.card * (a₂.divisors.card : ℝ))) *
              (m₀ : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ))
            = ((8 : ℝ) ^ P₁.card * (a₁ : ℝ)) *
              (((6 : ℝ) ^ P₂.card * (9 : ℝ) ^ P₂.card) * (a₂ : ℝ) ^ 4 * (a₂.divisors.card : ℝ)) *
              (m₀ : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * B_seam * Real.sqrt (16 * (D₁ : ℝ)) := by ring
          _ = _ := by rw [h54]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
