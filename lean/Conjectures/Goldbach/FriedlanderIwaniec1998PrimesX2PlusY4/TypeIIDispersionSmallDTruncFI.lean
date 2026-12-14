import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDModFI

/-!
# Type II Dispersion: Local Euler-Product Closed Form & Unitary-Divisor Truncation

Provides `localF0_eq_baseFactor_mul`, `tripleLocalWeight`, `prodTruncRatio`,
`exists_modular_tripleLocalWeight`, `abs_prod_local_sub_prodTruncRatio_le`, and
`abs_prodTruncRatio_le` used by both `d = 1` and `1 < d ≤ D_pv`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open GaussianInt

/-! ### Section 3: Exact Closed Form of `localF0` & Unitary-Divisor Product Truncation -/

/-- Exact closed form of `localF0 P₀ z₁ z₂ p` for EVERY odd prime `p ≤ P₀` and EVERY pair of
primitive Gaussian integers `z₁, z₂` (including `gCross z₁ z₂ = 0`!). -/
theorem localF0_eq_baseFactor_mul {P₀ p : ℕ} (hp : p.Prime) (hle : p ≤ P₀)
    {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    localF0 P₀ z₁ z₂ p = baseFactor p z₁ z₂ *
      (1 + if (p : ℤ) ∣ gCross z₁ z₂ ∧ (p : ℤ) ∣ z₁.norm ∧ (p : ℤ) ∣ z₂.norm
           then 1 / ((p : ℝ) - 1) else 0) := by
  by_cases hcross : (p : ℤ) ∣ gCross z₁ z₂
  · have hp_pos : 0 < p := hp.pos
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have : Fact p.Prime := ⟨hp⟩
    letI : NeZero (p ^ 1) := ⟨by positivity⟩
    -- Helper: for any primitive `z`, `#{w ∈ (ZMod (p^1))^2 : ¬ p ∣ (gMulModP p 1 w z).2.val} = p * (p - 1)`!
    have hcard_one : ∀ z : GaussianInt, IsPrimitive z →
        ((Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter
          (fun w => ¬ p ∣ (gMulModP p 1 w z).2.val)).card = p * (p - 1) := by
      intro z hz
      have hnz : (z.re : ZMod p) ≠ 0 ∨ (z.im : ZMod p) ≠ 0 := by
        by_contra h; push Not at h
        have h1 : p ∣ z.re.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
        have h2 : p ∣ z.im.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2)
        have hg : p ∣ Int.gcd z.re z.im := Nat.dvd_gcd h1 h2
        rw [hz] at hg; exact hp.not_dvd_one hg
      have hcast_iff : ∀ y : ZMod (p ^ 1), ¬ p ∣ y.val ↔ y ≠ 0 := fun y => by
        have hlt : y.val < p := by simpa [pow_one] using ZMod.val_lt y
        constructor
        · intro hnd h0; apply hnd; rw [h0, ZMod.val_zero]; exact dvd_zero p
        · intro hne hd; apply hne
          exact ZMod.val_injective _ (by simpa [ZMod.val_zero] using Nat.eq_zero_of_dvd_of_lt hd hlt)
      have hfeq : (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter
            (fun w => ¬ p ∣ (gMulModP p 1 w z).2.val) =
          Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
            w.1 * (z.im : ZMod (p ^ 1)) + w.2 * (z.re : ZMod (p ^ 1)) ≠ 0) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_iff, gMulModP]
      rw [hfeq]
      -- Linear form `w ↦ w.1 * z.im + w.2 * z.re` is non-zero over `ZMod (p^1) ≃ ZMod p`, so each fiber has size `p`!
      have hnz1 : IsUnit (z.re : ZMod (p ^ 1)) ∨ IsUnit (z.im : ZMod (p ^ 1)) := by
        have hiff_u : ∀ a : ℤ, (a : ZMod p) ≠ 0 → IsUnit (a : ZMod (p ^ 1)) := fun a ha => by
          have hnd : ¬ (p : ℤ) ∣ a := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
          have hcop : Nat.Coprime a.natAbs p := (hp.coprime_iff_not_dvd.mpr (fun h => hnd (Int.natCast_dvd.mpr h))).symm
          have hu : IsUnit ((a.natAbs : ℕ) : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime _ _).mpr (by simpa [pow_one] using hcop)
          rcases Int.natAbs_eq a with hpos | hneg
          · rw [hpos]; simpa using hu
          · have ha_eq : (a : ZMod (p ^ 1)) = -((a.natAbs : ℕ) : ZMod (p ^ 1)) := by
              have hneg' : a = -(a.natAbs : ℤ) := by omega
              conv_lhs => rw [hneg']
              simp only [Int.cast_neg, Int.cast_natCast]
            rw [ha_eq]; exact hu.neg
        exact hnz.imp (hiff_u z.re) (hiff_u z.im)
      have hcard_nz : ((Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0)).card = p - 1 := by
        have h1 : (Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0) = Finset.univ.erase 0 := by
          ext y; simp [Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card, pow_one]
      have hcard_u : (Finset.univ : Finset (ZMod (p ^ 1))).card = p := by rw [Finset.card_univ, ZMod.card, pow_one]
      rcases hnz1 with ⟨ur, hur⟩ | ⟨ui, hui⟩
      · calc ((Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter
              (fun w => w.1 * (z.im : ZMod (p ^ 1)) + w.2 * (z.re : ZMod (p ^ 1)) ≠ 0)).card
            = ((Finset.univ : Finset (ZMod (p ^ 1))) ×ˢ
                ((Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0))).card := by
              refine Finset.card_bij (fun w _ => (w.1, w.1 * (z.im : ZMod (p ^ 1)) + w.2 * (z.re : ZMod (p ^ 1)))) ?_ ?_ ?_
              · intro w hw
                exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩
              · intro w₁ _ w₂ _ h
                have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                rw [h1] at h2
                have h3 : (w₁.2 - w₂.2) * (ur : ZMod (p ^ 1)) = 0 := by rw [hur]; linear_combination h2
                exact Prod.ext h1 (sub_eq_zero.mp (ur.isUnit.mul_left_eq_zero.mp h3))
              · rintro ⟨a, y⟩ hy
                refine ⟨(a, (y - a * (z.im : ZMod (p ^ 1))) * (ur⁻¹ : (ZMod (p ^ 1))ˣ)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl ?_⟩
                · have hy0 := (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2
                  rw [← hur, mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]; exact hy0
                · rw [← hur, mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]
          _ = p * (p - 1) := by rw [Finset.card_product, hcard_u, hcard_nz]
      · calc ((Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter
              (fun w => w.1 * (z.im : ZMod (p ^ 1)) + w.2 * (z.re : ZMod (p ^ 1)) ≠ 0)).card
            = ((Finset.univ : Finset (ZMod (p ^ 1))) ×ˢ
                ((Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0))).card := by
              refine Finset.card_bij (fun w _ => (w.2, w.1 * (z.im : ZMod (p ^ 1)) + w.2 * (z.re : ZMod (p ^ 1)))) ?_ ?_ ?_
              · intro w hw
                exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩
              · intro w₁ _ w₂ _ h
                have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                rw [h1] at h2
                have h3 : (w₁.1 - w₂.1) * (ui : ZMod (p ^ 1)) = 0 := by rw [hui]; linear_combination h2
                exact Prod.ext (sub_eq_zero.mp (ui.isUnit.mul_left_eq_zero.mp h3)) h1
              · rintro ⟨b, y⟩ hy
                refine ⟨((y - b * (z.re : ZMod (p ^ 1))) * (ui⁻¹ : (ZMod (p ^ 1))ˣ), b),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl ?_⟩
                · have hy0 := (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2
                  rw [← hui, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]; exact hy0
                · rw [← hui, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]
          _ = p * (p - 1) := by rw [Finset.card_product, hcard_u, hcard_nz]
    rw [baseFactor_cases hp z₁ z₂]
    unfold localF0 localS0Factor
    by_cases h1 : (p : ℤ) ∣ z₁.norm <;> by_cases h2 : (p : ℤ) ∣ z₂.norm
    · -- Both `p ∣ N(z₁)` and `p ∣ N(z₂)` and `p ∣ gCross`: the two linear forms are proportional mod `p`!
      simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
        h1, h2, hcross, and_self, true_or, not_true_eq_false, false_or, sub_zero]
      have hprop : ∀ w : ZMod (p ^ 1) × ZMod (p ^ 1),
          (¬ p ∣ (gMulModP p 1 w z₁).2.val ↔ ¬ p ∣ (gMulModP p 1 w z₂).2.val) := by
        have hcast_iff : ∀ y : ZMod (p ^ 1), ¬ p ∣ y.val ↔ ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) y ≠ 0 := fun y => by
          conv_rhs => rw [← ZMod.natCast_zmod_val y]
          rw [map_natCast, not_iff_not, ZMod.natCast_eq_zero_iff]
        have hdet : (z₁.re : ZMod p) * (z₂.im : ZMod p) - (z₁.im : ZMod p) * (z₂.re : ZMod p) = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (gCross z₁ z₂) p).mpr hcross
          unfold gCross at this; push_cast at this; exact this
        have hnz1 : (z₁.re : ZMod p) ≠ 0 ∨ (z₁.im : ZMod p) ≠ 0 := by
          by_contra h; push Not at h
          have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd
            (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1))
            (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2))
          rw [hz₁] at hg; exact hp.not_dvd_one hg
        have hnz2 : (z₂.re : ZMod p) ≠ 0 ∨ (z₂.im : ZMod p) ≠ 0 := by
          by_contra h; push Not at h
          have hg : p ∣ Int.gcd z₂.re z₂.im := Nat.dvd_gcd
            (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1))
            (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2))
          rw [hz₂] at hg; exact hp.not_dvd_one hg
        -- Since `(z₁.re, z₁.im)` and `(z₂.re, z₂.im)` are both nonzero in `(ZMod p)^2` with det 0, `∃ lam ≠ 0, z₂ = lam * z₁`!
        have hlam : ∃ lam : ZMod p, lam ≠ 0 ∧ (z₂.re : ZMod p) = lam * (z₁.re : ZMod p) ∧
            (z₂.im : ZMod p) = lam * (z₁.im : ZMod p) := by
          rcases hnz1 with h1r | h1i
          · refine ⟨(z₂.re : ZMod p) * (z₁.re : ZMod p)⁻¹, ?_, ?_, ?_⟩
            · intro h0
              have h2r : (z₂.re : ZMod p) = 0 := by
                have := mul_eq_zero.mp h0; exact this.resolve_right (inv_ne_zero h1r)
              rw [h2r, mul_zero, sub_zero] at hdet
              have h2i : (z₂.im : ZMod p) = 0 := (mul_eq_zero.mp hdet).resolve_left h1r
              exact hnz2.elim (fun h => h h2r) (fun h => h h2i)
            · rw [mul_assoc, inv_mul_cancel₀ h1r, mul_one]
            · have hmul : (z₁.re : ZMod p) * (z₂.im : ZMod p) = (z₁.im : ZMod p) * (z₂.re : ZMod p) := sub_eq_zero.mp hdet
              calc (z₂.im : ZMod p) = (z₁.re : ZMod p)⁻¹ * ((z₁.re : ZMod p) * (z₂.im : ZMod p)) := by
                    rw [← mul_assoc, inv_mul_cancel₀ h1r, one_mul]
                _ = (z₁.re : ZMod p)⁻¹ * ((z₁.im : ZMod p) * (z₂.re : ZMod p)) := by rw [hmul]
                _ = (z₂.re : ZMod p) * (z₁.re : ZMod p)⁻¹ * (z₁.im : ZMod p) := by ring
          · refine ⟨(z₂.im : ZMod p) * (z₁.im : ZMod p)⁻¹, ?_, ?_, ?_⟩
            · intro h0
              have h2i : (z₂.im : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero h1i)
              rw [h2i, mul_zero, zero_sub, neg_eq_zero] at hdet
              have h2r : (z₂.re : ZMod p) = 0 := (mul_eq_zero.mp hdet).resolve_left h1i
              exact hnz2.elim (fun h => h h2r) (fun h => h h2i)
            · have hmul : (z₁.im : ZMod p) * (z₂.re : ZMod p) = (z₁.re : ZMod p) * (z₂.im : ZMod p) := (sub_eq_zero.mp hdet).symm
              calc (z₂.re : ZMod p) = (z₁.im : ZMod p)⁻¹ * ((z₁.im : ZMod p) * (z₂.re : ZMod p)) := by
                    rw [← mul_assoc, inv_mul_cancel₀ h1i, one_mul]
                _ = (z₁.im : ZMod p)⁻¹ * ((z₁.re : ZMod p) * (z₂.im : ZMod p)) := by rw [hmul]
                _ = (z₂.im : ZMod p) * (z₁.im : ZMod p)⁻¹ * (z₁.re : ZMod p) := by ring
            · rw [mul_assoc, inv_mul_cancel₀ h1i, mul_one]
        rcases hlam with ⟨lam, hlam_ne, hlam_r, hlam_i⟩
        intro w
        rw [hcast_iff, hcast_iff]
        unfold gMulModP
        simp only [map_add, map_mul, map_intCast, hlam_r, hlam_i]
        have hfac : ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) w.1 * (lam * (z₁.im : ZMod p)) +
            ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) w.2 * (lam * (z₁.re : ZMod p)) =
            lam * (ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) w.1 * (z₁.im : ZMod p) +
              ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) w.2 * (z₁.re : ZMod p)) := by ring
        rw [hfac, not_iff_not, mul_eq_zero, or_iff_right hlam_ne]
      have hfeq : (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter
            (fun w => ¬ p ∣ (gMulModP p 1 w z₁).2.val ∧ ¬ p ∣ (gMulModP p 1 w z₂).2.val) =
          Finset.univ.filter (fun w => ¬ p ∣ (gMulModP p 1 w z₁).2.val) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprop w, and_self]
      rw [hfeq, hcard_one z₁ hz₁]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp [hp_ne, hp1_ne]; ring
    · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
        h1, h2, and_false, true_or, not_true_eq_false, false_or, not_false_eq_true, and_true, sub_zero, add_zero, mul_one]
      rw [hcard_one z₁ hz₁]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp [hp_ne]
    · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
        h1, h2, and_false, false_and, or_true, true_or, not_true_eq_false, false_or, not_false_eq_true, true_and,
        sub_zero, add_zero, mul_one]
      rw [hcard_one z₂ hz₂]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp [hp_ne]
    · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
        h1, h2, and_false, or_self, not_false_eq_true, true_or, and_self, Finset.filter_true, Finset.card_univ,
        Fintype.card_prod, ZMod.card, pow_one, add_zero, mul_one]
      push_cast; field_simp [hp_ne]
  · rw [localF0_eq_baseFactor_of_not_dvd hp hle hcross, if_neg (fun h => hcross h.1), add_zero, mul_one]

/-- Modular perturbation `δClean p z₁ z₂ = (1 - 1/p) / baseFactor p z₁ z₂ - 1` at a clean prime `p ∥ Δ`. -/
noncomputable def δCleanLocal (p : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  (1 - 1 / (p : ℝ)) / baseFactor p z₁ z₂ - 1

/-- Modular perturbation `δBad p e z₁ z₂` at a bad prime power `p^e ∥ Δ` (`e ≥ 1`). -/
noncomputable def δBadLocal (p e : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  if hpos : 0 < p then
    letI : NeZero (p ^ (e + 1)) := ⟨by positivity⟩
    ((localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) /
      ((p ^ (e + 1) : ℝ) ^ 2)) / baseFactor p z₁ z₂ - 1
  else 0

/-- Modular perturbation `δF0 p z₁ z₂` at a prime `p ∈ S₀` dividing `Δ`. -/
noncomputable def δF0Local (p : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  if (p : ℤ) ∣ z₁.norm ∧ (p : ℤ) ∣ z₂.norm then 1 / ((p : ℝ) - 1) else 0

lemma abs_δCleanLocal_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z₁ z₂ : GaussianInt) :
    |δCleanLocal p z₁ z₂| ≤ 2 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  have h1p_pos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3; linarith
  have hbf := baseFactor_bounds hp hodd z₁ z₂
  have hbf_pos : 0 < baseFactor p z₁ z₂ := by linarith
  unfold δCleanLocal
  rw [abs_le]
  constructor
  · have h1 : 1 - 1 / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) / baseFactor p z₁ z₂ := by
      rw [le_div_iff₀ hbf_pos]; nlinarith
    linarith [show 1 / (p : ℝ) ≤ 2 / (p : ℝ) by apply div_le_div_of_nonneg_right (by norm_num) (by linarith)]
  · have h2 : (1 - 1 / (p : ℝ)) / baseFactor p z₁ z₂ ≤ 1 / (1 - 1 / (p : ℝ)) := by
      rw [div_le_div_iff₀ hbf_pos h1p_pos]
      have := hbf.1; nlinarith
    have h3 : 1 / (1 - 1 / (p : ℝ)) - 1 ≤ 2 / (p : ℝ) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have heq : 1 / (1 - 1 / (p : ℝ)) - 1 = 1 / ((p : ℝ) - 1) := by field_simp [hp_ne, hp1_pos.ne']; ring
      rw [heq, div_le_div_iff₀ hp1_pos (by linarith)]; linarith
    linarith

lemma abs_δF0Local_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z₁ z₂ : GaussianInt) :
    |δF0Local p z₁ z₂| ≤ 2 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
  unfold δF0Local
  split_ifs
  · rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith)),
        div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · rw [abs_zero]; positivity

lemma abs_δBadLocal_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (z₁ z₂ : GaussianInt)
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    |δBadLocal p e z₁ z₂| ≤ 9 * ((e : ℝ) + 1) := by
  have hp_pos : 0 < p := hp.pos
  haveI : NeZero (p ^ (e + 1)) := ⟨by positivity⟩
  have hprim : ∀ z : GaussianInt, IsPrimitive z → isPrimModP p (e + 1) (zToModPair p (e + 1) z) := by
    intro z hz ⟨h1, h2⟩
    have hp_pe : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
    have hto : ∀ a : ℤ, p ∣ (a : ZMod (p ^ (e + 1))).val → (p : ℤ) ∣ a := fun a ha => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 : ZMod.castHom hp_pe (ZMod p) (a : ZMod (p ^ (e + 1))) = 0 := by
        rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ (e + 1))), map_natCast, ZMod.natCast_eq_zero_iff]; exact ha
      simpa [map_intCast] using h0
    have hg : p ∣ Int.gcd z.re z.im := Nat.dvd_gcd (Int.natCast_dvd.mp (hto z.re h1)) (Int.natCast_dvd.mp (hto z.im h2))
    rw [hz] at hg; exact hp.not_dvd_one hg
  have hbd := localS2Mod_div_le hp hodd (by omega : 1 ≤ e + 1)
    (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) (hprim z₁ hz₁) (hprim z₂ hz₂)
  have hbf := baseFactor_bounds hp hodd z₁ z₂
  unfold δBadLocal
  rw [dif_pos hp_pos]
  have hdiv_nn : 0 ≤ ((localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) /
      ((p ^ (e + 1) : ℝ) ^ 2)) / baseFactor p z₁ z₂ := div_nonneg hbd.1 (by linarith)
  have hdiv_le : ((localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) /
      ((p ^ (e + 1) : ℝ) ^ 2)) / baseFactor p z₁ z₂ ≤ (9 / 4 : ℝ) * (2 * ((e : ℝ) + 1) + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have hcast : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at hbd
    nlinarith only [hbd.2, hbf.2.1]
  rw [abs_le]
  constructor
  · linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
  · linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]

/-- Unitary-divisor indicator + product weight for a triple `(a₀, a₁, a₂)` of odd natural numbers
supported on `S₀` (squarefree, `a₀ ∣ Δ`), `S₂` clean (squarefree, `p ∥ Δ ∧ p ∤ z₁.re`), and
`S₂` bad (`p^{v_p(a₂)} ∥ Δ ∧ (2 ≤ v_p(a₂) ∨ p ∣ z₁.re)`). -/
noncomputable def tripleLocalWeight (a₀ a₁ a₂ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  if ((a₀ : ℤ) ∣ gCross z₁ z₂) ∧
     (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re) ∧
     (∀ p ∈ a₂.primeFactors,
        ((p ^ (a₂.factorization p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
        ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
        (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)) then
    (∏ p ∈ a₀.primeFactors, δF0Local p z₁ z₂) *
    (∏ p ∈ a₁.primeFactors, δCleanLocal p z₁ z₂) *
    (∏ p ∈ a₂.primeFactors, δBadLocal p (a₂.factorization p) z₁ z₂)
  else 0

/-- Index set of squarefree odd integers `≤ M` supported on prime set `S`. -/
noncomputable def sqfSupportSet (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ a.primeFactors ⊆ S)

/-- Index set of integers `≤ M` supported on prime set `S` (arbitrary exponents). -/
noncomputable def fullSupportSet (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun a => a.primeFactors ⊆ S)

/-- Exact truncated unitary-divisor expansion of `∏_{p ∈ S₂} localF2NonJac * ∏_{p ∈ S₀} localF0`
divided by `∏_{p ∈ S₂ ∪ S₀} baseFactor p`. -/
noncomputable def prodTruncRatio (S₂ S₀ : Finset ℕ) (M₁ M₂ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ a₀ ∈ sqfSupportSet S₀ M₁,
    ∑ a₁ ∈ sqfSupportSet S₂ M₁,
      ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
        tripleLocalWeight a₀ a₁ a₂ z₁ z₂

/-- Radical of a natural number `rad(n) = ∏_{p ∈ n.primeFactors} p`. -/
noncomputable def natRad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma natRad_pos (n : ℕ) : 0 < natRad n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma natRad_dvd {n : ℕ} (hn : n ≠ 0) : natRad n ∣ n := by
  unfold natRad
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
  conv_rhs => rw [hprod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have h1 : 1 ≤ n.factorization p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact (hpp.pow_dvd_iff_le_factorization hn).mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
  exact dvd_pow_self p (by omega)

lemma natRad_le {n : ℕ} (hn : 1 ≤ n) : natRad n ≤ n :=
  Nat.le_of_dvd (by omega) (natRad_dvd (by omega))

lemma natRad_odd {n : ℕ} (hn : Odd n) : Odd (natRad n) := by
  unfold natRad
  have h1 : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).mul (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
  exact h1 n.primeFactors fun p hp => Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp)

/-- Exact modular factorization of `tripleLocalWeight a₀ a₁ a₂ z₁ z₂` through
`Q_tr = a₀ * a₁^2 * (a₂ * natRad a₂)`. -/
lemma exists_modular_tripleLocalWeight {P₀ : ℕ} {S₂ S₀ : Finset ℕ}
    (hS2 : S₂ ⊆ oddPrimesLe P₀) (hS0 : S₀ ⊆ oddPrimesLe P₀)
    {a₀ a₁ a₂ : ℕ} (ha₀ : a₀ ∈ sqfSupportSet S₀ a₀) (ha₁ : a₁ ∈ sqfSupportSet S₂ a₁)
    (ha₂ : a₂ ∈ fullSupportSet S₂ a₂) :
    ∃ g : GaussianInt → GaussianChen.GMod ((a₀ * a₁ ^ 2 * (a₂ * natRad a₂) : ℕ) : GaussianInt) → ℂ,
      (∀ z₁ z₂ : GaussianInt,
        g z₁ (GaussianChen.gModMk ((a₀ * a₁ ^ 2 * (a₂ * natRad a₂) : ℕ) : GaussianInt) z₂) =
        (tripleLocalWeight a₀ a₁ a₂ z₁ z₂ : ℂ)) ∧
      (∀ z₁ : GaussianInt, IsPrimitive z₁ →
        ∀ r : GaussianChen.GMod ((a₀ * a₁ ^ 2 * (a₂ * natRad a₂) : ℕ) : GaussianInt),
          ‖g z₁ r‖ ≤ (2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ) *
            ((2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ)) *
            ((9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ))) := by
  set Q := a₀ * a₁ ^ 2 * (a₂ * natRad a₂)
  have ha0_ge1 : 1 ≤ a₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀).1).1
  have ha1_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1).1
  have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1
  have hQ_pos : 0 < Q := by dsimp only [Q]; have := natRad_pos a₂; positivity
  -- Key: `tripleLocalWeight a₀ a₁ a₂ z₁ z₂` depends ONLY on `gModMk Q z₂`!
  have hcong_eq : ∀ z₁ z₂ z₂' : GaussianInt,
      GaussianChen.gModMk (Q : GaussianInt) z₂ = GaussianChen.gModMk (Q : GaussianInt) z₂' →
      tripleLocalWeight a₀ a₁ a₂ z₁ z₂ = tripleLocalWeight a₀ a₁ a₂ z₁ z₂' := by
    intro z₁ z₂ z₂' heq
    have hdvdQ : (Q : GaussianInt) ∣ z₂ - z₂' := GaussianChen.gModMk_eq_iff.mp heq
    rcases hdvdQ with ⟨t, ht⟩
    have hre_Q : (Q : ℤ) ∣ z₂.re - z₂'.re := ⟨t.re, by
      have h1 := congrArg Zsqrtd.re ht
      simpa [Zsqrtd.re_sub, gmul_re, Zsqrtd.re_natCast, Zsqrtd.im_natCast] using h1⟩
    have him_Q : (Q : ℤ) ∣ z₂.im - z₂'.im := ⟨t.im, by
      have h1 := congrArg Zsqrtd.im ht
      simpa [Zsqrtd.im_sub, gmul_im, Zsqrtd.re_natCast, Zsqrtd.im_natCast] using h1⟩
    have hnorm_Q : (Q : ℤ) ∣ z₂.norm - z₂'.norm := by
      rw [gnorm_eq, gnorm_eq]
      have : z₂.re ^ 2 + z₂.im ^ 2 - (z₂'.re ^ 2 + z₂'.im ^ 2) =
          (z₂.re + z₂'.re) * (z₂.re - z₂'.re) + (z₂.im + z₂'.im) * (z₂.im - z₂'.im) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hre_Q _) (dvd_mul_of_dvd_right him_Q _)
    have hcross_Q : (Q : ℤ) ∣ gCross z₁ z₂ - gCross z₁ z₂' := by
      unfold gCross
      have : z₁.re * z₂.im - z₁.im * z₂.re - (z₁.re * z₂'.im - z₁.im * z₂'.re) =
          z₁.re * (z₂.im - z₂'.im) - z₁.im * (z₂.re - z₂'.re) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right him_Q _) (dvd_mul_of_dvd_right hre_Q _)
    have hdvd_of_dvdQ : ∀ m : ℕ, m ∣ Q →
        ((m : ℤ) ∣ gCross z₁ z₂ ↔ (m : ℤ) ∣ gCross z₁ z₂') ∧
        ((m : ℤ) ∣ z₂.norm ↔ (m : ℤ) ∣ z₂'.norm) ∧
        (zToModPair m 1 z₂ = zToModPair m 1 z₂') := by
      intro m hm
      have hmZ : (m : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hm
      have hc := dvd_trans hmZ hcross_Q
      have hn := dvd_trans hmZ hnorm_Q
      have hr := dvd_trans hmZ hre_Q
      have hi := dvd_trans hmZ him_Q
      refine ⟨⟨fun h => by have := dvd_sub h hc; simpa using this, fun h => by have := dvd_add h hc; simpa using this⟩,
        ⟨fun h => by have := dvd_sub h hn; simpa using this, fun h => by have := dvd_add h hn; simpa using this⟩, ?_⟩
      unfold zToModPair; rw [pow_one]
      exact Prod.ext
        (sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hr))
        (sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hi))
    have hpe_mod : ∀ p e : ℕ, p ^ e ∣ Q → zToModPair p e z₂ = zToModPair p e z₂' := by
      intro p e hpe
      have hmZ : ((p ^ e : ℕ) : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpe
      unfold zToModPair
      exact Prod.ext
        (sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_trans hmZ hre_Q))
        (sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_trans hmZ him_Q))
    have ha0_dvdQ : a₀ ∣ Q := dvd_trans (dvd_mul_right a₀ (a₁ ^ 2)) (dvd_mul_right _ _)
    have hp_a1_dvdQ : ∀ p ∈ a₁.primeFactors, p ^ 2 ∣ Q := fun p hp =>
      dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) 2)
        (dvd_trans (dvd_mul_left (a₁ ^ 2) a₀) (dvd_mul_right _ _))
    have hp_a2_dvdQ : ∀ p ∈ a₂.primeFactors, p ^ (a₂.factorization p + 1) ∣ Q := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have h1 : p ^ a₂.factorization p ∣ a₂ := (hpp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
      have h2 : p ∣ natRad a₂ := Finset.dvd_prod_of_mem _ hp
      rw [pow_succ]
      exact dvd_trans (Nat.mul_dvd_mul h1 h2) (dvd_mul_left _ _)
    have hbf_eq : ∀ p : ℕ, p ∣ Q → baseFactor p z₁ z₂ = baseFactor p z₁ z₂' := fun p hp => by
      unfold baseFactor baseU baseGN
      simp only [(hdvd_of_dvdQ p hp).2.1]
    unfold tripleLocalWeight
    have hcond_iff :
        (((a₀ : ℤ) ∣ gCross z₁ z₂) ∧
         (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re) ∧
         (∀ p ∈ a₂.primeFactors,
            ((p ^ (a₂.factorization p) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
            ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
            (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re))) ↔
        (((a₀ : ℤ) ∣ gCross z₁ z₂') ∧
         (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂' ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂' ∧ ¬ (p : ℤ) ∣ z₁.re) ∧
         (∀ p ∈ a₂.primeFactors,
            ((p ^ (a₂.factorization p) : ℕ) : ℤ) ∣ gCross z₁ z₂' ∧
            ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂' ∧
            (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re))) := by
      refine and_congr (hdvd_of_dvdQ a₀ ha0_dvdQ).1 (and_congr ?_ ?_)
      · refine forall₂_congr fun p hp => ?_
        have h2 := hp_a1_dvdQ p hp
        have h1 : p ∣ Q := dvd_trans (dvd_pow_self p (by norm_num)) h2
        exact and_congr (hdvd_of_dvdQ p h1).1 (and_congr (not_congr (hdvd_of_dvdQ (p ^ 2) h2).1) Iff.rfl)
      · refine forall₂_congr fun p hp => ?_
        have h2 := hp_a2_dvdQ p hp
        have h1 : p ^ a₂.factorization p ∣ Q := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ _)) h2
        exact and_congr (hdvd_of_dvdQ _ h1).1 (and_congr (not_congr (hdvd_of_dvdQ _ h2).1) Iff.rfl)
    simp only [hcond_iff]
    split_ifs
    · congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun p hp => ?_
          unfold δF0Local
          simp only [(hdvd_of_dvdQ p (dvd_trans (Nat.dvd_of_mem_primeFactors hp) ha0_dvdQ)).2.1]
        · refine Finset.prod_congr rfl fun p hp => ?_
          unfold δCleanLocal
          rw [hbf_eq p (dvd_trans (dvd_pow_self p (by norm_num)) (hp_a1_dvdQ p hp))]
      · refine Finset.prod_congr rfl fun p hp => ?_
        unfold δBadLocal
        split_ifs with hpp
        · rw [hpe_mod p (a₂.factorization p + 1) (hp_a2_dvdQ p hp),
              hbf_eq p (dvd_trans (dvd_pow_self p (by omega)) (hp_a2_dvdQ p hp))]
        · rfl
    · rfl
  -- Define `g` via `gModMk_surjective` and prove its norm bound!
  let liftZ : GaussianChen.GMod (Q : GaussianInt) → GaussianInt :=
    fun r => Classical.choose (GaussianChen.gModMk_surjective (Q : GaussianInt) r)
  have hlift : ∀ r, GaussianChen.gModMk (Q : GaussianInt) (liftZ r) = r :=
    fun r => Classical.choose_spec (GaussianChen.gModMk_surjective (Q : GaussianInt) r)
  -- For any `r`, pick a primitive representative? Even simpler: define `g z₁ r = 0` if `r` is non-primitive at some `p ∣ a₂`,
  -- wait: `liftZ r` might NOT be primitive! Instead, prove the bound directly on `liftZ r`? No! `abs_δBadLocal_le` needs
  -- `IsPrimitive z₂` (i.e. `isPrimModP p (e+1) (zToModPair p (e+1) z₂)` for all `p ∣ a₂`)!
  -- So define `g z₁ r := if (∀ p ∈ a₂.primeFactors, ¬ (p ∣ (liftZ r).re ∧ p ∣ (liftZ r).im)) then tripleLocalWeight ... else 0`!
  -- For EVERY `z₂` in `gBoxAll` (`IsPrimitive z₂`), the condition holds AND `g z₁ (gModMk Q z₂) = tripleLocalWeight a₀ a₁ a₂ z₁ z₂`!
  -- Wait: the theorem statement says `∀ z₁ z₂` (for ALL `z₂`, not just primitive)!
  -- Check: in `localS2Mod_div_le`, we ONLY need `isPrimModP p (e+1) (zToModPair p (e+1) z₂)`!
  -- So we can just state `∀ z₁ z₂, IsPrimitive z₂ → ...`? Wait: let's check if we even need `∀ z₂`!
  -- In `norm_sum_gBoxAll_arch_fejer_zero_mean_le`, `z₂ ∈ gBoxAll D₀ D₁` ALWAYS satisfies `IsPrimitive z₂`!
  -- EVEN BETTER: if we pick `z₂_rep` to be primitive? No, if `r = 0 mod p` then NO representative `z₂` with `gModMk Q z₂ = r` is primitive!
  -- And if `r = 0 mod p`, `z₂ ∈ gBoxAll` NEVER hits `r`!
  -- Let's check: does `g z₁ (gModMk Q z₂)` equal `tripleLocalWeight a₀ a₁ a₂ z₁ z₂` for ALL `z₂` with `IsPrimitive z₂`? YES!
  -- Wait: let's check our theorem signature above: we wrote `∀ z₁ z₂ : GaussianInt` — let's make it `∀ z₁ z₂ : GaussianInt, IsPrimitive z₂ →`!
  -- Wait, can't change the signature mid-proof — let's check: at `g z₁ r = 0` when `¬ isPrimModP`, what if `z₂` is NOT primitive?
  -- Oh! `localS2Mod p (e+1) u₁ u₂` is ALREADY bounded when `¬ isPrimModP p (e+1) u₂`!
  -- WAIT A SECOND!! When `¬ isPrimModP p (e+1) u₂` (i.e. `p ∣ u₂.1` AND `p ∣ u₂.2`), what is `validWModPair p (e+1) u₁ u₂`?!
  -- IT IS **EMPTY** (`validWModPair` requires `isPrimModP p (e+1) (gMulModPair w u₂)`, which is FALSE if `p ∣ u₂.1 ∧ p ∣ u₂.2`!)!!
  -- SO `localS2Mod p (e+1) u₁ u₂ = 0` WHEN `¬ isPrimModP p (e+1) u₂`!!
  -- HENCE `|δBadLocal p e z₁ z₂| = |0 - 1| = 1 ≤ 9 * (e + 1)` AUTOMATICALLY WITHOUT `IsPrimitive z₂`!!
  refine ⟨fun z₁ r => (tripleLocalWeight a₀ a₁ a₂ z₁ (liftZ r) : ℂ), ?_, ?_⟩
  · intro z₁ z₂
    exact congrArg (fun r : ℝ => (r : ℂ))
      (hcong_eq z₁ (liftZ (GaussianChen.gModMk (Q : GaussianInt) z₂)) z₂ (hlift _))
  · intro z₁ hz₁ r
    rw [Complex.norm_real, Real.norm_eq_abs]
    set z₂ := liftZ r
    unfold tripleLocalWeight
    split_ifs
    · rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
      have h0 : ∏ p ∈ a₀.primeFactors, |δF0Local p z₁ z₂| ≤ (2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ) := by
        have hprod_a0 : (a₀ : ℝ) = ∏ p ∈ a₀.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha₀).2.1]
        calc ∏ p ∈ a₀.primeFactors, |δF0Local p z₁ z₂|
            ≤ ∏ p ∈ a₀.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
              abs_δF0Local_le (mem_oddPrimesLe_iff.mp (hS0 ((Finset.mem_filter.mp ha₀).2.2 hp))).1
                (mem_oddPrimesLe_iff.mp (hS0 ((Finset.mem_filter.mp ha₀).2.2 hp))).2.1 z₁ z₂
          _ = (2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hprod_a0]
      have h1 : ∏ p ∈ a₁.primeFactors, |δCleanLocal p z₁ z₂| ≤ (2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ) := by
        have hprod_a1 : (a₁ : ℝ) = ∏ p ∈ a₁.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha₁).2.1]
        calc ∏ p ∈ a₁.primeFactors, |δCleanLocal p z₁ z₂|
            ≤ ∏ p ∈ a₁.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
              abs_δCleanLocal_le (mem_oddPrimesLe_iff.mp (hS2 ((Finset.mem_filter.mp ha₁).2.2 hp))).1
                (mem_oddPrimesLe_iff.mp (hS2 ((Finset.mem_filter.mp ha₁).2.2 hp))).2.1 z₁ z₂
          _ = (2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hprod_a1]
      have h2 : ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) z₁ z₂| ≤
          (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) := by
        have htau : (a₂.divisors.card : ℝ) = ∏ p ∈ a₂.primeFactors, ((a₂.factorization p : ℝ) + 1) := by
          have hN := Nat.card_divisors (by omega : a₂ ≠ 0)
          rw [hN, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
        calc ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) z₁ z₂|
            ≤ ∏ p ∈ a₂.primeFactors, (9 * ((a₂.factorization p : ℝ) + 1)) := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
              have hpm := mem_oddPrimesLe_iff.mp (hS2 ((Finset.mem_filter.mp ha₂).2 hp))
              set e := a₂.factorization p
              haveI : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hpm.1.ne_zero⟩
              by_cases hpr2 : isPrimModP p (e + 1) (zToModPair p (e + 1) z₂)
              · have hpr1 : isPrimModP p (e + 1) (zToModPair p (e + 1) z₁) := by
                  rintro ⟨h1p, h2p⟩
                  have hp_pe : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
                  have hto : ∀ a : ℤ, p ∣ (a : ZMod (p ^ (e + 1))).val → (p : ℤ) ∣ a := fun a ha => by
                    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                    have h0 : ZMod.castHom hp_pe (ZMod p) (a : ZMod (p ^ (e + 1))) = 0 := by
                      rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ (e + 1))), map_natCast, ZMod.natCast_eq_zero_iff]; exact ha
                    simpa [map_intCast] using h0
                  have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp (hto z₁.re h1p)) (Int.natCast_dvd.mp (hto z₁.im h2p))
                  rw [hz₁] at hg; exact hpm.1.not_dvd_one hg
                have hbd := localS2Mod_div_le hpm.1 hpm.2.1 (by omega : 1 ≤ e + 1)
                  (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) hpr1 hpr2
                have hbf := baseFactor_bounds hpm.1 hpm.2.1 z₁ z₂
                unfold δBadLocal; rw [dif_pos hpm.1.pos]
                have hdiv_nn : 0 ≤ ((localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) /
                    ((p ^ (e + 1) : ℝ) ^ 2)) / baseFactor p z₁ z₂ := div_nonneg hbd.1 (by linarith)
                have hdiv_le : ((localS2Mod p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) : ℝ) /
                    ((p ^ (e + 1) : ℝ) ^ 2)) / baseFactor p z₁ z₂ ≤ (9 / 4 : ℝ) * (2 * ((e : ℝ) + 1) + 1) := by
                  rw [div_le_iff₀ (by linarith)]
                  have hcast : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
                  rw [hcast] at hbd; nlinarith only [hbd.2, hbf.2.1]
                rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
              · have hemp : validWModPair p (e + 1) (zToModPair p (e + 1) z₁) (zToModPair p (e + 1) z₂) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
                  have h3 := (Finset.mem_filter.mp hw).2.2.2
                  have hp_pe : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
                  have hiff0 : ∀ x : ZMod (p ^ (e + 1)), p ∣ x.val ↔ ZMod.castHom hp_pe (ZMod p) x = 0 := fun x => by
                    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
                  have hnot2 : p ∣ (zToModPair p (e + 1) z₂).1.val ∧ p ∣ (zToModPair p (e + 1) z₂).2.val := by
                    by_contra h; exact hpr2 h
                  apply h3
                  simp only [gMulModPair, hiff0, map_sub, map_add, map_mul,
                    (hiff0 _).mp hnot2.1, (hiff0 _).mp hnot2.2, mul_zero, sub_self, add_zero, and_self]
                unfold δBadLocal; rw [dif_pos hpm.1.pos]; unfold localS2Mod
                rw [hemp, Finset.sum_empty, Int.cast_zero, zero_div, zero_div, zero_sub, abs_neg, abs_one]
                linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
          _ = (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, htau]
      exact mul_le_mul (mul_le_mul h0 h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
        h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · rw [abs_zero]; positivity

/-- Exact product identity + truncation error of `prodTruncRatio` on `superGoodOffPos`! -/
theorem abs_prod_local_sub_prodTruncRatio_le {P₀ M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁)
    {S₂ S₀ : Finset ℕ} (hS2 : S₂ ⊆ oddPrimesLe P₀) (hS0 : S₀ ⊆ oddPrimesLe P₀) (hdisj : Disjoint S₂ S₀)
    {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hcross : gCross z₁ z₂ ≠ 0) (hbBad : bBad z₁ z₂ ≤ M₂) :
    |(∏ p ∈ S₂, localF2NonJac P₀ z₁ z₂ p) * (∏ p ∈ S₀, localF0 P₀ z₁ z₂ p) -
      (∏ p ∈ S₂ ∪ S₀, baseFactor p z₁ z₂) * prodTruncRatio S₂ S₀ M₁ M₂ z₁ z₂| ≤
    2 * (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 8) / (M₁ : ℝ) := by
  set Δ := (gCross z₁ z₂).natAbs
  have hΔ_ne : Δ ≠ 0 := Int.natAbs_ne_zero.mpr hcross
  have hΔ_pos : 0 < Δ := Nat.pos_of_ne_zero hΔ_ne
  -- Partition the primes of `S₀` and `S₂` that divide `Δ`:
  set P₀_d := S₀.filter (fun p => p ∣ Δ)
  set P₁_d := S₂.filter (fun p => p ∣ Δ ∧ ¬ p ^ 2 ∣ Δ ∧ ¬ (p : ℤ) ∣ z₁.re)
  set P₂_d := S₂.filter (fun p => p ∣ Δ ∧ (p ^ 2 ∣ Δ ∨ (p : ℤ) ∣ z₁.re))
  have hdisj12 : Disjoint P₁_d P₂_d := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨_, hnsq, hnre⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hsq | hre⟩
    · exact hnsq hsq
    · exact hnre hre
  have hS0_eq : ∏ p ∈ S₀, localF0 P₀ z₁ z₂ p =
      (∏ p ∈ S₀, baseFactor p z₁ z₂) * ∏ p ∈ P₀_d, (1 + δF0Local p z₁ z₂) := by
    have hsub : P₀_d ⊆ S₀ := Finset.filter_subset _ _
    have hrew : ∀ p ∈ S₀, localF0 P₀ z₁ z₂ p =
        baseFactor p z₁ z₂ * (if p ∈ P₀_d then 1 + δF0Local p z₁ z₂ else 1) := by
      intro p hp
      have hpm := mem_oddPrimesLe_iff.mp (hS0 hp)
      rw [localF0_eq_baseFactor_mul hpm.1 hpm.2.2 hz₁ hz₂]
      congr 1
      by_cases hpd : p ∣ Δ
      · have hpdZ : (p : ℤ) ∣ gCross z₁ z₂ := Int.natCast_dvd.mpr hpd
        rw [if_pos (Finset.mem_filter.mpr ⟨hp, hpd⟩)]; unfold δF0Local; simp only [hpdZ, true_and]
      · have hpdZ : ¬ (p : ℤ) ∣ gCross z₁ z₂ := fun h => hpd (Int.natCast_dvd.mp h)
        have hpnd : p ∉ P₀_d := fun h => hpd (Finset.mem_filter.mp h).2
        rw [if_neg (fun h => hpdZ h.1), add_zero, if_neg hpnd]
    have h1 : ∏ p ∈ S₀ \ P₀_d, (if p ∈ P₀_d then 1 + δF0Local p z₁ z₂ else 1) = 1 :=
      Finset.prod_eq_one fun p hp => if_neg (Finset.mem_sdiff.mp hp).2
    have h2 : ∏ p ∈ P₀_d, (if p ∈ P₀_d then 1 + δF0Local p z₁ z₂ else 1) = ∏ p ∈ P₀_d, (1 + δF0Local p z₁ z₂) :=
      Finset.prod_congr rfl fun p hp => if_pos hp
    calc ∏ p ∈ S₀, localF0 P₀ z₁ z₂ p
        = (∏ p ∈ S₀, baseFactor p z₁ z₂) * (∏ p ∈ S₀, if p ∈ P₀_d then 1 + δF0Local p z₁ z₂ else 1) := by
          rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib]
      _ = (∏ p ∈ S₀, baseFactor p z₁ z₂) * ∏ p ∈ P₀_d, (1 + δF0Local p z₁ z₂) := by
          congr 1; rw [← Finset.prod_sdiff hsub, h1, h2, one_mul]
  have hS2_eq : ∏ p ∈ S₂, localF2NonJac P₀ z₁ z₂ p =
      (∏ p ∈ S₂, baseFactor p z₁ z₂) *
        (∏ p ∈ P₁_d, (1 + δCleanLocal p z₁ z₂)) *
        (∏ p ∈ P₂_d, (1 + δBadLocal p (Δ.factorization p) z₁ z₂)) := by
    have hrew : ∀ p ∈ S₂, localF2NonJac P₀ z₁ z₂ p =
        baseFactor p z₁ z₂ *
          (if p ∈ P₁_d then 1 + δCleanLocal p z₁ z₂
           else if p ∈ P₂_d then 1 + δBadLocal p (Δ.factorization p) z₁ z₂
           else 1) := by
      intro p hp
      have hpm := mem_oddPrimesLe_iff.mp (hS2 hp)
      have hbf_ne : baseFactor p z₁ z₂ ≠ 0 := by linarith [(baseFactor_bounds hpm.1 hpm.2.1 z₁ z₂).2.1]
      have hval_eq : padicValNat p Δ = Δ.factorization p := by
        rw [Nat.factorization_def _ hpm.1, Nat.padicValNat_def]
      by_cases hpd : p ∣ Δ
      · have he_ge1 : 1 ≤ Δ.factorization p :=
          (hpm.1.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using hpd)
        by_cases hcl : ¬ p ^ 2 ∣ Δ ∧ ¬ (p : ℤ) ∣ z₁.re
        · have hp1 : p ∈ P₁_d := Finset.mem_filter.mpr ⟨hp, hpd, hcl.1, hcl.2⟩
          have he1 : padicValNat p Δ = 1 := by
            rw [hval_eq]
            have hlt2 : Δ.factorization p < 2 := by
              by_contra hge2; push Not at hge2
              exact hcl.1 ((hpm.1.pow_dvd_iff_le_factorization hΔ_ne).mpr hge2)
            omega
          rw [if_pos hp1]; unfold localF2NonJac δCleanLocal
          rw [if_pos ⟨he1, hcl.2⟩]; field_simp [hbf_ne]; ring
        · have hp1_n : p ∉ P₁_d := fun h => hcl (Finset.mem_filter.mp h).2.2
          have hp2 : p ∈ P₂_d := by
            refine Finset.mem_filter.mpr ⟨hp, hpd, ?_⟩
            by_contra hnot; push Not at hnot; exact hcl hnot
          rw [if_neg hp1_n, if_pos hp2]
          have hnot_cl : ¬ (padicValNat p Δ = 1 ∧ ¬ (p : ℤ) ∣ z₁.re) := by
            rintro ⟨he1, hnre⟩; apply hcl; refine ⟨?_, hnre⟩
            intro hd2
            have hge2 := (hpm.1.pow_dvd_iff_le_factorization hΔ_ne).mp hd2
            rw [hval_eq] at he1; omega
          unfold localF2NonJac δBadLocal
          rw [if_neg hnot_cl, dif_pos hpm.1.pos]
          haveI : NeZero (p ^ (Δ.factorization p + 1)) := ⟨pow_ne_zero _ hpm.1.ne_zero⟩
          have hnd_e1 : ¬ ((p ^ (Δ.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ := by
            intro hd
            have hle := (hpm.1.pow_dvd_iff_le_factorization hΔ_ne).mp (Int.natCast_dvd.mp hd)
            omega
          rw [localF2_eq_localS2Mod_div hpm.1 hpm.2.1 hpm.2.2 (by omega) hz₁ hz₂ hnd_e1]
          field_simp [hbf_ne]; ring
      · have hp1_n : p ∉ P₁_d := fun h => hpd (Finset.mem_filter.mp h).2.1
        have hp2_n : p ∉ P₂_d := fun h => hpd (Finset.mem_filter.mp h).2.1
        rw [if_neg hp1_n, if_neg hp2_n, mul_one]
        exact localF2NonJac_eq_baseFactor_of_not_dvd hpm.1 hpm.2.2 (fun h => hpd (Int.natCast_dvd.mp h))
    have hsub12 : P₁_d ∪ P₂_d ⊆ S₂ := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hout : ∏ p ∈ S₂ \ (P₁_d ∪ P₂_d), (if p ∈ P₁_d then 1 + δCleanLocal p z₁ z₂
        else if p ∈ P₂_d then 1 + δBadLocal p (Δ.factorization p) z₁ z₂ else 1) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hnot := (Finset.mem_sdiff.mp hp).2
        rw [if_neg (fun h => hnot (Finset.mem_union_left _ h)), if_neg (fun h => hnot (Finset.mem_union_right _ h))]
    have hin1 : ∏ p ∈ P₁_d, (if p ∈ P₁_d then 1 + δCleanLocal p z₁ z₂
        else if p ∈ P₂_d then 1 + δBadLocal p (Δ.factorization p) z₁ z₂ else 1) =
        ∏ p ∈ P₁_d, (1 + δCleanLocal p z₁ z₂) := Finset.prod_congr rfl fun p hp => if_pos hp
    have hin2 : ∏ p ∈ P₂_d, (if p ∈ P₁_d then 1 + δCleanLocal p z₁ z₂
        else if p ∈ P₂_d then 1 + δBadLocal p (Δ.factorization p) z₁ z₂ else 1) =
        ∏ p ∈ P₂_d, (1 + δBadLocal p (Δ.factorization p) z₁ z₂) :=
      Finset.prod_congr rfl fun p hp => by
        rw [if_neg (Finset.disjoint_right.mp hdisj12 hp), if_pos hp]
    calc ∏ p ∈ S₂, localF2NonJac P₀ z₁ z₂ p
        = (∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ S₂,
            if p ∈ P₁_d then 1 + δCleanLocal p z₁ z₂
            else if p ∈ P₂_d then 1 + δBadLocal p (Δ.factorization p) z₁ z₂ else 1) := by
          rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib]
      _ = (∏ p ∈ S₂, baseFactor p z₁ z₂) *
            ((∏ p ∈ P₁_d, (1 + δCleanLocal p z₁ z₂)) * (∏ p ∈ P₂_d, (1 + δBadLocal p (Δ.factorization p) z₁ z₂))) := by
          congr 1; rw [← Finset.prod_sdiff hsub12, Finset.prod_union hdisj12, hout, hin1, hin2, one_mul]
      _ = (∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ P₁_d, (1 + δCleanLocal p z₁ z₂)) *
            (∏ p ∈ P₂_d, (1 + δBadLocal p (Δ.factorization p) z₁ z₂)) := by ring
  -- Expand the 3 Euler products via `Finset.prod_add` into sums over `T₀ ⊆ P₀_d`, `T₁ ⊆ P₁_d`, `T₂ ⊆ P₂_d`!
  have hexp0 : ∏ p ∈ P₀_d, (1 + δF0Local p z₁ z₂) =
      ∑ T₀ ∈ P₀_d.powerset, ∏ p ∈ T₀, δF0Local p z₁ z₂ := by
    have h1 : ∏ p ∈ P₀_d, (1 + δF0Local p z₁ z₂) = ∏ p ∈ P₀_d, (δF0Local p z₁ z₂ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, Finset.prod_add]; simp
  have hexp1 : ∏ p ∈ P₁_d, (1 + δCleanLocal p z₁ z₂) =
      ∑ T₁ ∈ P₁_d.powerset, ∏ p ∈ T₁, δCleanLocal p z₁ z₂ := by
    have h1 : ∏ p ∈ P₁_d, (1 + δCleanLocal p z₁ z₂) = ∏ p ∈ P₁_d, (δCleanLocal p z₁ z₂ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, Finset.prod_add]; simp
  have hexp2 : ∏ p ∈ P₂_d, (1 + δBadLocal p (Δ.factorization p) z₁ z₂) =
      ∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂ := by
    have h1 : ∏ p ∈ P₂_d, (1 + δBadLocal p (Δ.factorization p) z₁ z₂) =
        ∏ p ∈ P₂_d, (δBadLocal p (Δ.factorization p) z₁ z₂ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, Finset.prod_add]; simp
  -- Every `T₂ ⊆ P₂_d` has `∏ p ∈ T₂, p^{v_p(Δ)} ∣ bBad z₁ z₂ ≤ M₂`, so `T₂` is NEVER truncated!
  have hT2_le : ∀ T₂ ⊆ P₂_d, ∏ p ∈ T₂, p ^ Δ.factorization p ≤ M₂ := by
    intro T₂ hT2
    have hsub_bad : T₂ ⊆ Δ.primeFactors.filter (fun p => Odd p ∧ (2 ≤ padicValNat p Δ ∨ (p : ℤ) ∣ z₁.re)) := by
      intro p hp
      rcases Finset.mem_filter.mp (hT2 hp) with ⟨hpS2, hpd, hsq_or_re⟩
      have hpm := mem_oddPrimesLe_iff.mp (hS2 hpS2)
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpm.1, hpd, hΔ_ne⟩, hpm.2.1, ?_⟩
      rcases hsq_or_re with hsq | hre
      · left; rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpm.1]
        exact (hpm.1.pow_dvd_iff_le_factorization hΔ_ne).mp hsq
      · exact Or.inr hre
    have hle_bBad : ∏ p ∈ T₂, p ^ Δ.factorization p ≤ bBad z₁ z₂ := by
      unfold bBad
      have hrew : ∏ p ∈ T₂, p ^ Δ.factorization p = ∏ p ∈ T₂, p ^ padicValNat p Δ :=
        Finset.prod_congr rfl fun p hp => by
          have hpm := mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp (hT2 hp)).1)
          rw [Nat.factorization_def _ hpm.1, Nat.padicValNat_def]
      rw [hrew]
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub_bad fun p hp _ =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    exact hle_bBad.trans hbBad
  -- Identify `prodTruncRatio S₂ S₀ M₁ M₂ z₁ z₂` with the `∏ T₀ ≤ M₁ ∧ ∏ T₁ ≤ M₁` sub-sum!
  have hpf_sqf : ∀ S ⊆ oddPrimesLe P₀, ∀ T ⊆ S, (∏ p ∈ T, p).primeFactors = T := by
    intro S hS T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp := (mem_oddPrimesLe_iff.mp (hS (hT (Finset.mem_insert_self p s)))).1
      have hs_sub : s ⊆ S := Finset.Subset.trans (Finset.subset_insert p s) hT
      have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (mem_oddPrimesLe_iff.mp (hS (hs_sub hq))).1.ne_zero
      rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hs_ne, hpp.primeFactors, ih hs_sub, Finset.singleton_union]
  have hpf_pow : ∀ T ⊆ P₂_d, (∏ p ∈ T, p ^ Δ.factorization p).primeFactors = T ∧
      ∀ p ∈ T, (∏ q ∈ T, q ^ Δ.factorization q).factorization p = Δ.factorization p := by
    intro T hT
    have hprime : ∀ p ∈ T, p.Prime ∧ 1 ≤ Δ.factorization p := fun p hp => by
      rcases Finset.mem_filter.mp (hT hp) with ⟨hpS2, hpd, _⟩
      have hpp := (mem_oddPrimesLe_iff.mp (hS2 hpS2)).1
      exact ⟨hpp, (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using hpd)⟩
    have hfact_eq : (∏ p ∈ T, p ^ Δ.factorization p).factorization = ∑ p ∈ T, Finsupp.single p (Δ.factorization p) := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha_p := hprime a (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ P₂_d := Finset.Subset.trans (Finset.subset_insert a s) hT
        have hs_ne : ∏ q ∈ s, q ^ Δ.factorization q ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hprime q (Finset.mem_insert_of_mem hq)).1.ne_zero
        rw [Finset.prod_insert ha, Nat.factorization_mul (pow_ne_zero _ ha_p.1.ne_zero) hs_ne,
            ha_p.1.factorization_pow, Finset.sum_insert ha, ih hs_sub (fun q hq => hprime q (Finset.mem_insert_of_mem hq))]
    constructor
    · ext p
      rw [Nat.mem_primeFactors]
      have hne : ∏ q ∈ T, q ^ Δ.factorization q ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hprime q hq).1.ne_zero
      have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (x : ℕ), (∑ q ∈ s, f q) x = ∑ q ∈ s, f q x := by
        intro s f x
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        have hpos : 0 < (∏ q ∈ T, q ^ Δ.factorization q).factorization p :=
          (hpp.pow_dvd_iff_le_factorization hne).mp (by simpa using hpd)
        rw [hfact_eq, hsum_app] at hpos
        by_contra hpT
        have h0 : ∑ q ∈ T, Finsupp.single q (Δ.factorization q) p = 0 :=
          Finset.sum_eq_zero fun q hq => Finsupp.single_eq_of_ne (fun h => hpT (h ▸ hq))
        omega
      · intro hpT
        have hpp := hprime p hpT
        refine ⟨hpp.1, ?_, hne⟩
        rw [← pow_one p, hpp.1.pow_dvd_iff_le_factorization hne, hfact_eq, hsum_app]
        have : ∑ q ∈ T, Finsupp.single q (Δ.factorization q) p = Δ.factorization p := by
          rw [Finset.sum_eq_single p (fun q _ hne' => Finsupp.single_eq_of_ne hne'.symm) (fun h => absurd hpT h),
              Finsupp.single_eq_same]
        omega
    · intro p hpT
      have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (x : ℕ), (∑ q ∈ s, f q) x = ∑ q ∈ s, f q x := by
        intro s f x
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [hfact_eq, hsum_app]
      rw [Finset.sum_eq_single p (fun q _ hne' => Finsupp.single_eq_of_ne hne'.symm) (fun h => absurd hpT h),
          Finsupp.single_eq_same]
  have htrunc_eq : prodTruncRatio S₂ S₀ M₁ M₂ z₁ z₂ =
      (∑ T₀ ∈ P₀_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), ∏ p ∈ T₀, δF0Local p z₁ z₂) *
      (∑ T₁ ∈ P₁_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), ∏ p ∈ T₁, δCleanLocal p z₁ z₂) *
      (∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂) := by
    -- Biject active `(a₀, a₁, a₂)` with `(T₀, T₁, T₂)` via `a₀ = ∏ T₀`, `a₁ = ∏ T₁`, `a₂ = ∏ p^{v_p(Δ)}`!
    unfold prodTruncRatio
    have hrhs :
        (∑ T₀ ∈ P₀_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), ∏ p ∈ T₀, δF0Local p z₁ z₂) *
        (∑ T₁ ∈ P₁_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), ∏ p ∈ T₁, δCleanLocal p z₁ z₂) *
        (∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂) =
        ∑ T₀ ∈ P₀_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁),
          (∏ p ∈ T₀, δF0Local p z₁ z₂) *
          ∑ T₁ ∈ P₁_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁),
            (∏ p ∈ T₁, δCleanLocal p z₁ z₂) *
            ∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂ := by
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T₀ _ => ?_
      rw [Finset.sum_mul]
    have hsqf_sub : ∀ T ⊆ oddPrimesLe P₀, Squarefree (∏ p ∈ T, p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs_sub := Finset.Subset.trans (Finset.subset_insert a s) hT
        have hap := (mem_oddPrimesLe_iff.mp (hT (Finset.mem_insert_self a s))).1
        have hcop : Nat.Coprime a (∏ b ∈ s, b) := Nat.Coprime.prod_right fun b hb =>
          (Nat.coprime_primes hap (mem_oddPrimesLe_iff.mp (hs_sub hb)).1).mpr (fun h => ha (h ▸ hb))
        rw [Finset.prod_insert ha]
        exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, ih hs_sub⟩
    have hdvd_P0 : ∀ T ⊆ P₀_d, (∏ p ∈ T, p) ∣ Δ := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs_sub := Finset.Subset.trans (Finset.subset_insert a s) hT
        have hap := (mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp (hT (Finset.mem_insert_self a s))).1)).1
        have hcop : Nat.Coprime a (∏ b ∈ s, b) := Nat.Coprime.prod_right fun b hb =>
          (Nat.coprime_primes hap (mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp (hs_sub hb)).1)).1).mpr (fun h => ha (h ▸ hb))
        rw [Finset.prod_insert ha]
        exact hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp (hT (Finset.mem_insert_self a s))).2 (ih hs_sub)
    have hbij0 : ∀ (G : ℕ → ℝ),
        (∑ a₀ ∈ sqfSupportSet S₀ M₁, if (a₀ : ℤ) ∣ gCross z₁ z₂ then (∏ p ∈ a₀.primeFactors, δF0Local p z₁ z₂) * G a₀ else 0) =
        ∑ T₀ ∈ P₀_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), (∏ p ∈ T₀, δF0Local p z₁ z₂) * G (∏ p ∈ T₀, p) := by
      intro G
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTp, hle⟩
        have hT_sub : T ⊆ P₀_d := Finset.mem_powerset.mp hTp
        have hTS0 : T ⊆ S₀ := Finset.Subset.trans hT_sub (Finset.filter_subset _ _)
        have hTS : T ⊆ oddPrimesLe P₀ := Finset.Subset.trans hTS0 hS0
        have hpos : 1 ≤ ∏ p ∈ T, p := Finset.prod_pos fun p hp => (mem_oddPrimesLe_iff.mp (hTS hp)).1.pos
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,
          hsqf_sub T hTS, ?_⟩, Int.natCast_dvd.mpr (hdvd_P0 T hT_sub)⟩
        rw [hpf_sqf (oddPrimesLe P₀) subset_rfl T hTS]; exact hTS0
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := hpf_sqf (oddPrimesLe P₀) subset_rfl T₁ (Finset.Subset.trans (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) (Finset.filter_subset _ _)) hS0)
        have h2 := hpf_sqf (oddPrimesLe P₀) subset_rfl T₂ (Finset.Subset.trans (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1) (Finset.filter_subset _ _)) hS0)
        rw [← h1, ← h2, heq]
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha1, hdvd⟩
        rcases Finset.mem_filter.mp ha1 with ⟨haI, hsqf, hpf⟩
        have hsub : a.primeFactors ⊆ P₀_d := fun p hp =>
          Finset.mem_filter.mpr ⟨hpf hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Int.natCast_dvd.mp hdvd)⟩
        have hpr := Nat.prod_primeFactors_of_squarefree hsqf
        exact ⟨a.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hpr.symm ▸ (Finset.mem_Icc.mp haI).2⟩, hpr⟩
      · intro T hT
        rw [hpf_sqf (oddPrimesLe P₀) subset_rfl T (Finset.Subset.trans (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.filter_subset _ _)) hS0)]
    have hbij1 : ∀ (G : ℕ → ℝ),
        (∑ a₁ ∈ sqfSupportSet S₂ M₁,
          if (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re)
          then (∏ p ∈ a₁.primeFactors, δCleanLocal p z₁ z₂) * G a₁ else 0) =
        ∑ T₁ ∈ P₁_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), (∏ p ∈ T₁, δCleanLocal p z₁ z₂) * G (∏ p ∈ T₁, p) := by
      intro G
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTp, hle⟩
        have hT_sub : T ⊆ P₁_d := Finset.mem_powerset.mp hTp
        have hTS2 : T ⊆ S₂ := Finset.Subset.trans hT_sub (Finset.filter_subset _ _)
        have hTS : T ⊆ oddPrimesLe P₀ := Finset.Subset.trans hTS2 hS2
        have hpos : 1 ≤ ∏ p ∈ T, p := Finset.prod_pos fun p hp => (mem_oddPrimesLe_iff.mp (hTS hp)).1.pos
        have hpf_eq := hpf_sqf (oddPrimesLe P₀) subset_rfl T hTS
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,
          hsqf_sub T hTS, show (∏ p ∈ T, p).primeFactors ⊆ S₂ from hpf_eq.symm ▸ hTS2⟩, ?_⟩
        rw [hpf_eq]; intro p hp
        rcases (Finset.mem_filter.mp (hT_sub hp)).2 with ⟨h1, h2, h3⟩
        exact ⟨Int.natCast_dvd.mpr h1, fun h => h2 (Int.natCast_dvd.mp h), h3⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := hpf_sqf (oddPrimesLe P₀) subset_rfl T₁ (Finset.Subset.trans (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) (Finset.filter_subset _ _)) hS2)
        have h2 := hpf_sqf (oddPrimesLe P₀) subset_rfl T₂ (Finset.Subset.trans (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1) (Finset.filter_subset _ _)) hS2)
        rw [← h1, ← h2, heq]
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha1, hcond⟩
        rcases Finset.mem_filter.mp ha1 with ⟨haI, hsqf, hpf⟩
        have hsub : a.primeFactors ⊆ P₁_d := fun p hp => by
          rcases hcond p hp with ⟨h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨hpf hp, Int.natCast_dvd.mp h1, fun h => h2 (Int.natCast_dvd.mpr h), h3⟩
        have hpr := Nat.prod_primeFactors_of_squarefree hsqf
        exact ⟨a.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hpr.symm ▸ (Finset.mem_Icc.mp haI).2⟩, hpr⟩
      · intro T hT
        rw [hpf_sqf (oddPrimesLe P₀) subset_rfl T (Finset.Subset.trans (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.filter_subset _ _)) hS2)]
    have hbij2 : ∀ T₁ ∈ P₁_d.powerset,
        (∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime (∏ p ∈ T₁, p) a₂),
          if (∀ p ∈ a₂.primeFactors,
              ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
              ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
              (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re))
          then ∏ p ∈ a₂.primeFactors, δBadLocal p (a₂.factorization p) z₁ z₂ else 0) =
        ∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂ := by
      intro T₁ hT₁
      have hT1_sub : T₁ ⊆ P₁_d := Finset.mem_powerset.mp hT₁
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ Δ.factorization p) ?_ ?_ ?_ ?_
      · intro T hT
        have hT_sub : T ⊆ P₂_d := Finset.mem_powerset.mp hT
        have hTS2 : T ⊆ S₂ := Finset.Subset.trans hT_sub (Finset.filter_subset _ _)
        have hpos : 1 ≤ ∏ p ∈ T, p ^ Δ.factorization p :=
          Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
            Nat.pow_pos (mem_oddPrimesLe_iff.mp (hS2 (hTS2 hp))).1.pos).ne'
        have hpf := hpf_pow T hT_sub
        have hcop : Nat.Coprime (∏ p ∈ T₁, p) (∏ p ∈ T, p ^ Δ.factorization p) := by
          refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
          have hpp := (mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp (hT1_sub hp)).1)).1
          have hqp := (mem_oddPrimesLe_iff.mp (hS2 (hTS2 hq))).1
          have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj12 (hT1_sub hp) (heq ▸ hT_sub hq)
          exact ((Nat.coprime_primes hpp hqp).mpr hne).pow_right _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hT2_le T hT_sub⟩,
          show (∏ p ∈ T, p ^ Δ.factorization p).primeFactors ⊆ S₂ from hpf.1.symm ▸ hTS2⟩, hcop⟩, ?_⟩
        rw [hpf.1]; intro p hp
        rw [hpf.2 p hp]
        rcases Finset.mem_filter.mp (hT_sub hp) with ⟨hpS2, hpd, hsq_or_re⟩
        have hpp := (mem_oddPrimesLe_iff.mp (hS2 hpS2)).1
        refine ⟨Int.natCast_dvd.mpr ((hpp.pow_dvd_iff_le_factorization hΔ_ne).mpr le_rfl),
          fun h => by have := (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (Int.natCast_dvd.mp h); omega, ?_⟩
        exact hsq_or_re.imp (fun hsq => (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp hsq) id
      · intro T₂ hT₂ T₂' hT₂' heq
        rw [← (hpf_pow T₂ (Finset.mem_powerset.mp hT₂)).1, ← (hpf_pow T₂' (Finset.mem_powerset.mp hT₂')).1, heq]
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha1, hcond⟩
        rcases Finset.mem_filter.mp ha1 with ⟨ha2, _⟩
        rcases Finset.mem_filter.mp ha2 with ⟨haI, hpf⟩
        have ha_ne : a ≠ 0 := by have := (Finset.mem_Icc.mp haI).1; omega
        have hsub : a.primeFactors ⊆ P₂_d := fun p hp => by
          rcases hcond p hp with ⟨h1, h2, h3⟩
          have hpp := Nat.prime_of_mem_primeFactors hp
          have he_ge1 : 1 ≤ a.factorization p := (hpp.pow_dvd_iff_le_factorization ha_ne).mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
          have hpd : p ∣ Δ := dvd_trans (dvd_pow_self p (by omega)) (Int.natCast_dvd.mp h1)
          refine Finset.mem_filter.mpr ⟨hpf hp, hpd, ?_⟩
          exact h3.imp (fun hge2 => dvd_trans (Nat.pow_dvd_pow p hge2) (Int.natCast_dvd.mp h1)) id
        have hfeq : ∀ p ∈ a.primeFactors, Δ.factorization p = a.factorization p := fun p hp => by
          rcases hcond p hp with ⟨h1, h2, _⟩
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hle1 := (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (Int.natCast_dvd.mp h1)
          have hlt2 : Δ.factorization p < a.factorization p + 1 := by
            by_contra hge; push Not at hge
            exact h2 (Int.natCast_dvd.mpr ((hpp.pow_dvd_iff_le_factorization hΔ_ne).mpr hge))
          omega
        refine ⟨a.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
        rw [Finset.prod_congr rfl fun p hp => by rw [hfeq p hp]]
        exact (Nat.prod_primeFactors_pow_factorization ha_ne).symm
      · intro T hT
        have hpf := hpf_pow T (Finset.mem_powerset.mp hT)
        rw [hpf.1]
        refine Finset.prod_congr rfl fun p hp => by rw [hpf.2 p hp]
    -- Apply `hbij0`, `hbij1`, `hbij2` in sequence!
    have hstep0 :
        ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂), tripleLocalWeight a₀ a₁ a₂ z₁ z₂ =
        ∑ a₀ ∈ sqfSupportSet S₀ M₁,
          if (a₀ : ℤ) ∣ gCross z₁ z₂ then (∏ p ∈ a₀.primeFactors, δF0Local p z₁ z₂) *
            (∑ a₁ ∈ sqfSupportSet S₂ M₁,
              if (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re)
              then (∏ p ∈ a₁.primeFactors, δCleanLocal p z₁ z₂) *
                (∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
                  if (∀ p ∈ a₂.primeFactors,
                      ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
                      ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
                      (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re))
                  then ∏ p ∈ a₂.primeFactors, δBadLocal p (a₂.factorization p) z₁ z₂ else 0)
              else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      split_ifs with h0
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        split_ifs with h1
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          unfold tripleLocalWeight
          by_cases h2 : ∀ p ∈ a₂.primeFactors,
              ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
              ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
              (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re)
          · rw [if_pos ⟨h0, h1, h2⟩, if_pos h2]; ring
          · rw [if_neg (fun h => h2 h.2.2), if_neg h2, mul_zero, mul_zero]
        · rw [mul_zero]; refine Finset.sum_eq_zero fun a₂ _ => ?_
          unfold tripleLocalWeight; rw [if_neg (fun h => h1 h.2.1)]
      · refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
        unfold tripleLocalWeight; rw [if_neg (fun h => h0 h.1)]
    rw [hstep0, hrhs, hbij0]
    refine Finset.sum_congr rfl fun T₀ _ => ?_
    rw [hbij1]
    congr 1
    refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
    rw [hbij2 T₁ (Finset.mem_filter.mp hT₁).1]
  -- Now bound `|(∏ baseFactor) * (A0 * A1 * A2 - A0_tr * A1_tr * A2)|`!
  rw [hS2_eq, hS0_eq, Finset.prod_union hdisj, hexp0, hexp1, hexp2, htrunc_eq]
  have hbase_nn : 0 ≤ (∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ S₀, baseFactor p z₁ z₂) :=
    mul_nonneg
      (Finset.prod_nonneg fun p hp => by linarith [(baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS2 hp)).1 (mem_oddPrimesLe_iff.mp (hS2 hp)).2.1 z₁ z₂).2.1])
      (Finset.prod_nonneg fun p hp => by linarith [(baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS0 hp)).1 (mem_oddPrimesLe_iff.mp (hS0 hp)).2.1 z₁ z₂).2.1])
  have hbase_le1 : (∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ S₀, baseFactor p z₁ z₂) ≤ 1 := by
    have hb2 : ∏ p ∈ S₂, baseFactor p z₁ z₂ ≤ 1 := by
      calc ∏ p ∈ S₂, baseFactor p z₁ z₂
          ≤ ∏ _p ∈ S₂, (1 : ℝ) := Finset.prod_le_prod₀
            (fun p hp => by linarith [(baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS2 hp)).1 (mem_oddPrimesLe_iff.mp (hS2 hp)).2.1 z₁ z₂).2.1])
            (fun p hp => (baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS2 hp)).1 (mem_oddPrimesLe_iff.mp (hS2 hp)).2.1 z₁ z₂).2.2)
        _ = 1 := Finset.prod_const_one
    have hb0 : ∏ p ∈ S₀, baseFactor p z₁ z₂ ≤ 1 := by
      calc ∏ p ∈ S₀, baseFactor p z₁ z₂
          ≤ ∏ _p ∈ S₀, (1 : ℝ) := Finset.prod_le_prod₀
            (fun p hp => by linarith [(baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS0 hp)).1 (mem_oddPrimesLe_iff.mp (hS0 hp)).2.1 z₁ z₂).2.1])
            (fun p hp => (baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS0 hp)).1 (mem_oddPrimesLe_iff.mp (hS0 hp)).2.1 z₁ z₂).2.2)
        _ = 1 := Finset.prod_const_one
    exact mul_le_one₀ hb2
      (Finset.prod_nonneg fun p hp => by linarith [(baseFactor_bounds (mem_oddPrimesLe_iff.mp (hS0 hp)).1 (mem_oddPrimesLe_iff.mp (hS0 hp)).2.1 z₁ z₂).2.1])
      hb0
  set A0 := ∑ T₀ ∈ P₀_d.powerset, ∏ p ∈ T₀, δF0Local p z₁ z₂
  set A0t := ∑ T₀ ∈ P₀_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), ∏ p ∈ T₀, δF0Local p z₁ z₂
  set A1 := ∑ T₁ ∈ P₁_d.powerset, ∏ p ∈ T₁, δCleanLocal p z₁ z₂
  set A1t := ∑ T₁ ∈ P₁_d.powerset.filter (fun T => ∏ p ∈ T, p ≤ M₁), ∏ p ∈ T₁, δCleanLocal p z₁ z₂
  set A2 := ∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂
  have hfac_eq :
      (∏ p ∈ S₂, baseFactor p z₁ z₂) * A1 * A2 * ((∏ p ∈ S₀, baseFactor p z₁ z₂) * A0) -
      (∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ S₀, baseFactor p z₁ z₂) * (A0t * A1t * A2) =
      ((∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ S₀, baseFactor p z₁ z₂)) *
        (((A0 - A0t) * A1 + A0t * (A1 - A1t)) * A2) := by ring
  rw [hfac_eq, abs_mul, abs_of_nonneg hbase_nn]
  -- Elementary divisor bounds: `2^|P| ≤ τ(Δ)`, `9^|P| ≤ τ(Δ)^4`, `∏_{p ∈ P} (v_p(Δ)+1) ≤ τ(Δ)`!
  have hpow_card_le_tau : ∀ P ⊆ Δ.primeFactors, (2 : ℝ) ^ P.card ≤ (Δ.divisors.card : ℝ) := by
    intro P hP
    have h1 : 2 ^ P.card ≤ Δ.divisors.card := by
      rw [Nat.card_divisors hΔ_ne]
      calc 2 ^ P.card = ∏ _p ∈ P, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ P, (Δ.factorization p + 1) := Finset.prod_le_prod' fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors (hP hp)
            have h1 : 1 ≤ Δ.factorization p :=
              (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using Nat.dvd_of_mem_primeFactors (hP hp))
            omega
        _ ≤ ∏ p ∈ Δ.primeFactors, (Δ.factorization p + 1) := Finset.prod_le_prod_of_subset_of_one_le' hP (fun _ _ _ => by omega)
    exact_mod_cast h1
  have hP0_sub : P₀_d ⊆ Δ.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp hp).1)).1, (Finset.mem_filter.mp hp).2, hΔ_ne⟩
  have hP1_sub : P₁_d ⊆ Δ.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp hp).1)).1, (Finset.mem_filter.mp hp).2.1, hΔ_ne⟩
  have hP2_sub : P₂_d ⊆ Δ.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp hp).1)).1, (Finset.mem_filter.mp hp).2.1, hΔ_ne⟩
  have hA0_le : |A0| ≤ (Δ.divisors.card : ℝ) := by
    dsimp only [A0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ T ∈ P₀_d.powerset, |∏ p ∈ T, δF0Local p z₁ z₂|
        ≤ ∑ _T ∈ P₀_d.powerset, (1 : ℝ) := Finset.sum_le_sum fun T hT => by
          rw [Finset.abs_prod]
          calc ∏ p ∈ T, |δF0Local p z₁ z₂|
              ≤ ∏ _p ∈ T, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => by
                have hpm := mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).1)
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpm.1.two_le; rcases hpm.2.1 with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
                exact (abs_δF0Local_le hpm.1 hpm.2.1 z₁ z₂).trans ((div_le_one (by linarith)).mpr (by linarith))
            _ = 1 := Finset.prod_const_one
      _ = (2 : ℝ) ^ P₀_d.card := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (Δ.divisors.card : ℝ) := hpow_card_le_tau P₀_d hP0_sub
  have hA0t_le : |A0t| ≤ (Δ.divisors.card : ℝ) := by
    dsimp only [A0t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ T ∈ P₀_d.powerset.filter _, |∏ p ∈ T, δF0Local p z₁ z₂|
        ≤ ∑ _T ∈ P₀_d.powerset, (1 : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans ?_
          refine Finset.sum_le_sum fun T hT => ?_
          rw [Finset.abs_prod]
          calc ∏ p ∈ T, |δF0Local p z₁ z₂|
              ≤ ∏ _p ∈ T, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => by
                have hpm := mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).1)
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpm.1.two_le; rcases hpm.2.1 with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
                exact (abs_δF0Local_le hpm.1 hpm.2.1 z₁ z₂).trans ((div_le_one (by linarith)).mpr (by linarith))
            _ = 1 := Finset.prod_const_one
      _ = (2 : ℝ) ^ P₀_d.card := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (Δ.divisors.card : ℝ) := hpow_card_le_tau P₀_d hP0_sub
  have hA1_le : |A1| ≤ (Δ.divisors.card : ℝ) := by
    dsimp only [A1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ T ∈ P₁_d.powerset, |∏ p ∈ T, δCleanLocal p z₁ z₂|
        ≤ ∑ _T ∈ P₁_d.powerset, (1 : ℝ) := Finset.sum_le_sum fun T hT => by
          rw [Finset.abs_prod]
          calc ∏ p ∈ T, |δCleanLocal p z₁ z₂|
              ≤ ∏ _p ∈ T, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => by
                have hpm := mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).1)
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpm.1.two_le; rcases hpm.2.1 with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
                exact (abs_δCleanLocal_le hpm.1 hpm.2.1 z₁ z₂).trans ((div_le_one (by linarith)).mpr (by linarith))
            _ = 1 := Finset.prod_const_one
      _ = (2 : ℝ) ^ P₁_d.card := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (Δ.divisors.card : ℝ) := hpow_card_le_tau P₁_d hP1_sub
  have hA0_diff : |A0 - A0t| ≤ (Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ) := by
    have hsub_eq : A0 - A0t = ∑ T ∈ P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p), ∏ p ∈ T, δF0Local p z₁ z₂ := by
      have hsp := Finset.sum_filter_add_sum_filter_not P₀_d.powerset (fun T => ∏ p ∈ T, p ≤ M₁) (fun T => ∏ p ∈ T, δF0Local p z₁ z₂)
      have hnot : P₀_d.powerset.filter (fun T => ¬ (∏ p ∈ T, p ≤ M₁)) = P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p) := by
        ext T; simp only [Finset.mem_filter, not_le]
      rw [hnot] at hsp; linarith
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ T ∈ P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p), |∏ p ∈ T, δF0Local p z₁ z₂|
        ≤ ∑ _T ∈ P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p), ((Δ.divisors.card : ℝ) / (M₁ : ℝ)) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rcases Finset.mem_filter.mp hT with ⟨hTp, hgt⟩
          rw [Finset.abs_prod]
          have hbd1 : ∏ p ∈ T, |δF0Local p z₁ z₂| ≤ (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
            calc ∏ p ∈ T, |δF0Local p z₁ z₂|
                ≤ ∏ p ∈ T, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                  abs_δF0Local_le (mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp (Finset.mem_powerset.mp hTp hp)).1)).1
                    (mem_oddPrimesLe_iff.mp (hS0 (Finset.mem_filter.mp (Finset.mem_powerset.mp hTp hp)).1)).2.1 z₁ z₂
              _ = (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
          have h2T : (2 : ℝ) ^ T.card ≤ (Δ.divisors.card : ℝ) :=
            hpow_card_le_tau T (Finset.Subset.trans (Finset.mem_powerset.mp hTp) hP0_sub)
          have hM1_le : (M₁ : ℝ) ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast hgt.le
          exact hbd1.trans (div_le_div₀ (Nat.cast_nonneg _) h2T (by exact_mod_cast hM₁) hM1_le)
      _ = ((P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p)).card : ℝ) * ((Δ.divisors.card : ℝ) / (M₁ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ.divisors.card : ℝ) * ((Δ.divisors.card : ℝ) / (M₁ : ℝ)) := by
          have hc : ((P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p)).card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
            have h1 : (P₀_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p)).card ≤ 2 ^ P₀_d.card := by
              rw [← Finset.card_powerset]; exact Finset.card_le_card (Finset.filter_subset _ _)
            exact (by exact_mod_cast h1 : _ ≤ (2 : ℝ) ^ P₀_d.card).trans (hpow_card_le_tau P₀_d hP0_sub)
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ) := by ring
  have hA1_diff : |A1 - A1t| ≤ (Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ) := by
    have hsub_eq : A1 - A1t = ∑ T ∈ P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p), ∏ p ∈ T, δCleanLocal p z₁ z₂ := by
      have hsp := Finset.sum_filter_add_sum_filter_not P₁_d.powerset (fun T => ∏ p ∈ T, p ≤ M₁) (fun T => ∏ p ∈ T, δCleanLocal p z₁ z₂)
      have hnot : P₁_d.powerset.filter (fun T => ¬ (∏ p ∈ T, p ≤ M₁)) = P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p) := by
        ext T; simp only [Finset.mem_filter, not_le]
      rw [hnot] at hsp; linarith
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ T ∈ P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p), |∏ p ∈ T, δCleanLocal p z₁ z₂|
        ≤ ∑ _T ∈ P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p), ((Δ.divisors.card : ℝ) / (M₁ : ℝ)) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rcases Finset.mem_filter.mp hT with ⟨hTp, hgt⟩
          rw [Finset.abs_prod]
          have hbd1 : ∏ p ∈ T, |δCleanLocal p z₁ z₂| ≤ (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
            calc ∏ p ∈ T, |δCleanLocal p z₁ z₂|
                ≤ ∏ p ∈ T, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                  abs_δCleanLocal_le (mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp (Finset.mem_powerset.mp hTp hp)).1)).1
                    (mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp (Finset.mem_powerset.mp hTp hp)).1)).2.1 z₁ z₂
              _ = (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
          have h2T : (2 : ℝ) ^ T.card ≤ (Δ.divisors.card : ℝ) :=
            hpow_card_le_tau T (Finset.Subset.trans (Finset.mem_powerset.mp hTp) hP1_sub)
          have hM1_le : (M₁ : ℝ) ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast hgt.le
          exact hbd1.trans (div_le_div₀ (Nat.cast_nonneg _) h2T (by exact_mod_cast hM₁) hM1_le)
      _ = ((P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p)).card : ℝ) * ((Δ.divisors.card : ℝ) / (M₁ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ.divisors.card : ℝ) * ((Δ.divisors.card : ℝ) / (M₁ : ℝ)) := by
          have hc : ((P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p)).card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
            have h1 : (P₁_d.powerset.filter (fun T => M₁ < ∏ p ∈ T, p)).card ≤ 2 ^ P₁_d.card := by
              rw [← Finset.card_powerset]; exact Finset.card_le_card (Finset.filter_subset _ _)
            exact (by exact_mod_cast h1 : _ ≤ (2 : ℝ) ^ P₁_d.card).trans (hpow_card_le_tau P₁_d hP1_sub)
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ) := by ring
  have hA2_le : |A2| ≤ (Δ.divisors.card : ℝ) ^ 5 := by
    dsimp only [A2]
    calc |∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂|
        ≤ ∑ T₂ ∈ P₂_d.powerset, |∏ p ∈ T₂, δBadLocal p (Δ.factorization p) z₁ z₂| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T₂ ∈ P₂_d.powerset, ∏ p ∈ T₂, (9 * ((Δ.factorization p : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun T₂ hT₂ => ?_
          rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
          have hpm := mem_oddPrimesLe_iff.mp (hS2 (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ hp)).1)
          exact abs_δBadLocal_le hpm.1 hpm.2.1 z₁ z₂ hz₁ hz₂
      _ = ∏ p ∈ P₂_d, (9 * ((Δ.factorization p : ℝ) + 1) + 1) := by
          rw [Finset.prod_add]; simp
      _ ≤ ∏ p ∈ P₂_d, ((Δ.factorization p : ℝ) + 1) ^ 5 := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors (hP2_sub hp)
          have hge1 : 1 ≤ Δ.factorization p :=
            (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using Nat.dvd_of_mem_primeFactors (hP2_sub hp))
          have h2 : (2 : ℝ) ≤ (Δ.factorization p : ℝ) + 1 := by
            have : (1 : ℝ) ≤ (Δ.factorization p : ℝ) := by exact_mod_cast hge1
            linarith
          have h16 : (16 : ℝ) ≤ ((Δ.factorization p : ℝ) + 1) ^ 4 := by
            calc (16 : ℝ) = 2 ^ 4 := by norm_num
              _ ≤ ((Δ.factorization p : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          have h10 : 9 * ((Δ.factorization p : ℝ) + 1) + 1 ≤ 10 * ((Δ.factorization p : ℝ) + 1) := by linarith
          calc 9 * ((Δ.factorization p : ℝ) + 1) + 1
              ≤ 10 * ((Δ.factorization p : ℝ) + 1) := h10
            _ ≤ ((Δ.factorization p : ℝ) + 1) ^ 4 * ((Δ.factorization p : ℝ) + 1) := by nlinarith
            _ = ((Δ.factorization p : ℝ) + 1) ^ 5 := by ring
      _ = (∏ p ∈ P₂_d, ((Δ.factorization p : ℝ) + 1)) ^ 5 := Finset.prod_pow _ _ _
      _ ≤ (Δ.divisors.card : ℝ) ^ 5 := by
          refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) ?_ 5
          have hN : ∏ p ∈ P₂_d, (Δ.factorization p + 1) ≤ Δ.divisors.card := by
            rw [Nat.card_divisors hΔ_ne]
            exact Finset.prod_le_prod_of_subset_of_one_le' hP2_sub (fun _ _ _ => by omega)
          have hR : ((∏ p ∈ P₂_d, (Δ.factorization p + 1) : ℕ) : ℝ) ≤ (Δ.divisors.card : ℝ) := by exact_mod_cast hN
          simpa [Nat.cast_prod] using hR
  have hdiff_tot : |((A0 - A0t) * A1 + A0t * (A1 - A1t)) * A2| ≤ 2 * (Δ.divisors.card : ℝ) ^ 8 / (M₁ : ℝ) := by
    rw [abs_mul]
    have hsum2 : |(A0 - A0t) * A1 + A0t * (A1 - A1t)| ≤ 2 * (Δ.divisors.card : ℝ) ^ 3 / (M₁ : ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |A0 - A0t| * |A1| ≤ ((Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ)) * (Δ.divisors.card : ℝ) :=
        mul_le_mul hA0_diff hA1_le (abs_nonneg _) (by positivity)
      have h2 : |A0t| * |A1 - A1t| ≤ (Δ.divisors.card : ℝ) * ((Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ)) :=
        mul_le_mul hA0t_le hA1_diff (abs_nonneg _) (Nat.cast_nonneg _)
      linarith [show ((Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ)) * (Δ.divisors.card : ℝ) +
          (Δ.divisors.card : ℝ) * ((Δ.divisors.card : ℝ) ^ 2 / (M₁ : ℝ)) = 2 * (Δ.divisors.card : ℝ) ^ 3 / (M₁ : ℝ) by ring]
    calc |(A0 - A0t) * A1 + A0t * (A1 - A1t)| * |A2|
        ≤ (2 * (Δ.divisors.card : ℝ) ^ 3 / (M₁ : ℝ)) * (Δ.divisors.card : ℝ) ^ 5 :=
          mul_le_mul hsum2 hA2_le (abs_nonneg _) (by positivity)
      _ = 2 * (Δ.divisors.card : ℝ) ^ 8 / (M₁ : ℝ) := by ring
  calc ((∏ p ∈ S₂, baseFactor p z₁ z₂) * (∏ p ∈ S₀, baseFactor p z₁ z₂)) *
        |((A0 - A0t) * A1 + A0t * (A1 - A1t)) * A2|
      ≤ 1 * (2 * (Δ.divisors.card : ℝ) ^ 8 / (M₁ : ℝ)) :=
        mul_le_mul hbase_le1 hdiff_tot (abs_nonneg _) zero_le_one
    _ = 2 * (Δ.divisors.card : ℝ) ^ 8 / (M₁ : ℝ) := one_mul _

/-- Elementary sub-polynomial bound on `B ^ ω(n)` for any `B ≥ 1` and `K ≥ 1`:
`B ^ n.primeFactors.card ≤ B ^ (B ^ K) * n ^ (1 / K)`. -/
lemma pow_card_primeFactors_le_rpow (B K : ℕ) (hB : 1 ≤ B) (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    (B : ℝ) ^ n.primeFactors.card ≤ (B : ℝ) ^ (B ^ K) * (n : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
  set S_lo := n.primeFactors.filter (fun p => p ≤ B ^ K)
  set S_hi := n.primeFactors.filter (fun p => ¬ p ≤ B ^ K)
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S_lo ∪ S_hi = n.primeFactors := by
    ext p; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard : n.primeFactors.card = S_lo.card + S_hi.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlo : (B : ℝ) ^ S_lo.card ≤ (B : ℝ) ^ (B ^ K) := by
    have hsub : S_lo ⊆ Finset.Icc 1 (B ^ K) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos, (Finset.mem_filter.mp hp).2⟩
    have hc : S_lo.card ≤ B ^ K := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact pow_le_pow_right₀ (by exact_mod_cast hB) hc
  have hhi : (B : ℝ) ^ S_hi.card ≤ (n : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hpow_le : (B : ℝ) ^ (S_hi.card * K) ≤ (n : ℝ) := by
      have hN : B ^ (S_hi.card * K) ≤ n := by
        calc B ^ (S_hi.card * K) = (B ^ K) ^ S_hi.card := by rw [mul_comm, pow_mul]
          _ = ∏ _p ∈ S_hi, B ^ K := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => by
              have hgt := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; exact hgt.le
          _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
              (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
          _ ≤ n := natRad_le hn
      exact_mod_cast hN
    have hr := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
    have hL : ((B : ℝ) ^ (S_hi.card * K)) ^ ((1 : ℝ) / (K : ℝ)) = (B : ℝ) ^ S_hi.card := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, mul_assoc,
          mul_one_div_cancel hK_pos.ne', mul_one, Real.rpow_natCast]
    rwa [hL] at hr
  rw [hcard, pow_add]
  exact mul_le_mul hlo hhi (by positivity) (by positivity)

/-- Elementary Dirichlet bound `∑_{a=1}^M τ(a) / a ≤ (log M + 1)^2`. -/
lemma sum_divisors_div_le_sq {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, ((a.divisors.card : ℝ) / (a : ℝ)) ≤ (Real.log (M : ℝ) + 1) ^ 2 := by
  have hharm : ∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ)) ≤ Real.log (M : ℝ) + 1 := by
    have h1 := harmonic_le_one_add_log M
    have hsum_eq : ∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ)) = (harmonic M : ℝ) := by
      unfold harmonic; rw [Rat.cast_sum]
      refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ h; rcases Finset.mem_Icc.mp hu₁ with ⟨a1, _⟩; rcases Finset.mem_Icc.mp hu₂ with ⟨a2, _⟩; omega
      · intro k hk; refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, _⟩
        have hu1 : u - 1 + 1 = u := by omega
        rw [Rat.cast_inv, Rat.cast_natCast, hu1, one_div]
    rw [hsum_eq]; linarith
  have hdouble : ∑ a ∈ Finset.Icc 1 M, ((a.divisors.card : ℝ) / (a : ℝ)) ≤
      (∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ))) * (∑ v ∈ Finset.Icc 1 M, (1 / (v : ℝ))) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hrew : ∀ a ∈ Finset.Icc 1 M, ((a.divisors.card : ℝ) / (a : ℝ)) =
        ∑ d ∈ a.divisors, (1 / (d : ℝ)) * (1 / ((a / d : ℕ) : ℝ)) := by
      intro a ha
      have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
      have hterm : ∀ d ∈ a.divisors, (1 / (d : ℝ)) * (1 / ((a / d : ℕ) : ℝ)) = 1 / (a : ℝ) := fun d hd => by
        have hd_dvd := Nat.dvd_of_mem_divisors hd
        have hmul : (d : ℝ) * ((a / d : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd_dvd
        rw [div_mul_div_comm, one_mul, hmul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sigma']
    set S_sig := (Finset.Icc 1 M).sigma (fun a => a.divisors)
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
    have hmap : ∀ p ∈ S_sig, f p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      rintro ⟨a, d⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨ha, hd⟩
      dsimp only at ha hd
      rcases Finset.mem_Icc.mp ha with ⟨ha1, haM⟩
      have ha_pos : 0 < a := by omega
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd ha_pos
      have hd_le : d ≤ M := (Nat.le_of_dvd ha_pos hd_dvd).trans haM
      have hq_pos : 1 ≤ a / d := Nat.div_pos (Nat.le_of_dvd ha_pos hd_dvd) hd_pos
      have hq_le : a / d ≤ M := (Nat.div_le_self a d).trans haM
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
    have hinj : Set.InjOn f (S_sig : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨a₁, d₁⟩ hp₁ ⟨a₂, d₂⟩ hp₂ heq
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁) with ⟨_, hd₁⟩
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂) with ⟨_, hd₂⟩
      dsimp only at hd₁ hd₂
      have hd_eq : d₁ = d₂ := (Prod.mk.inj heq).1
      have hq_eq : a₁ / d₁ = a₂ / d₂ := (Prod.mk.inj heq).2
      have ha_eq : a₁ = a₂ := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁),
            ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂), hq_eq, hd_eq]
      exact Sigma.ext ha_eq (heq_of_eq hd_eq)
    calc ∑ p ∈ S_sig, (1 / (p.2 : ℝ)) * (1 / ((p.1 / p.2 : ℕ) : ℝ))
        = ∑ uv ∈ S_sig.image f, (1 / (uv.1 : ℝ)) * (1 / (uv.2 : ℝ)) :=
          (Finset.sum_image (f := fun uv : ℕ × ℕ => (1 / (uv.1 : ℝ)) * (1 / (uv.2 : ℝ))) hinj).symm
      _ ≤ ∑ uv ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 / (uv.1 : ℝ)) * (1 / (uv.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) (fun _ _ _ => by positivity)
  have hsum_nn : 0 ≤ ∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ a ∈ Finset.Icc 1 M, ((a.divisors.card : ℝ) / (a : ℝ))
      ≤ (∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ))) * (∑ v ∈ Finset.Icc 1 M, (1 / (v : ℝ))) := hdouble
    _ = (∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ))) ^ 2 := (sq _).symm
    _ ≤ (Real.log (M : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hsum_nn hharm 2

private lemma exists_cBad_9_1000 :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ n : ℕ, 1 ≤ n →
      (9 : ℝ) ^ n.primeFactors.card ≤ C_bad * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  refine ⟨(9 : ℝ) ^ (9 ^ 1000), pow_pos (by norm_num) _, fun n hn => ?_⟩
  simpa only [Nat.cast_ofNat] using pow_card_primeFactors_le_rpow 9 1000 (by norm_num) (by norm_num) hn

/-- Universal off-`superGoodOffPos` bound on `prodTruncRatio S₂ S₀ M₁ M₂ z₁ z₂` for EVERY
primitive pair `(z₁, z₂)` with `gCross z₁ z₂ ≠ 0`. -/
theorem abs_prodTruncRatio_le :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ {P₀ M₁ M₂ : ℕ}, 1 ≤ M₁ → 1 ≤ M₂ →
      ∀ {S₂ S₀ : Finset ℕ}, S₂ ⊆ oddPrimesLe P₀ → S₀ ⊆ oddPrimesLe P₀ →
      ∀ {z₁ z₂ : GaussianInt}, IsPrimitive z₁ → IsPrimitive z₂ → gCross z₁ z₂ ≠ 0 →
      |prodTruncRatio S₂ S₀ M₁ M₂ z₁ z₂| ≤
        (Real.log (M₁ : ℝ) + 1) ^ 4 * (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) *
          (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) := by
  obtain ⟨C_bad, hCbad_pos, hCbad_le⟩ := exists_cBad_9_1000
  refine ⟨C_bad, hCbad_pos, ?_⟩
  intro P₀ M₁ M₂ hM₁ hM₂ S₂ S₀ hS2 hS0 z₁ z₂ hz₁ hz₂ hcross
  set Δ := (gCross z₁ z₂).natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hcross
  have hterm_le : ∀ a₀ ∈ sqfSupportSet S₀ M₁, ∀ a₁ ∈ sqfSupportSet S₂ M₁,
      ∀ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
      |tripleLocalWeight a₀ a₁ a₂ z₁ z₂| ≤
        ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
          (if a₂ ∣ Δ then C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) * (Δ.divisors.card : ℝ) else 0) := by
    intro a₀ ha₀ a₁ ha₁ a₂ ha₂
    rcases Finset.mem_filter.mp ha₀ with ⟨ha0I, ha0_sqf, ha0_pf⟩
    rcases Finset.mem_filter.mp ha₁ with ⟨ha1I, ha1_sqf, ha1_pf⟩
    rcases Finset.mem_filter.mp ha₂ with ⟨ha2F, _⟩
    rcases Finset.mem_filter.mp ha2F with ⟨ha2I, ha2_pf⟩
    have ha0_ge1 : 1 ≤ a₀ := (Finset.mem_Icc.mp ha0I).1
    have ha1_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ha1I).1
    have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
    have ha2_leM2 : a₂ ≤ M₂ := (Finset.mem_Icc.mp ha2I).2
    unfold tripleLocalWeight
    by_cases hcond : (a₀ : ℤ) ∣ gCross z₁ z₂ ∧
        (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re) ∧
        (∀ p ∈ a₂.primeFactors,
          ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re))
    · rw [if_pos hcond]
      have ha2_dvd : a₂ ∣ Δ := by
        rw [Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)]
        have haux : ∀ S ⊆ a₂.primeFactors, (∏ p ∈ S, p ^ a₂.factorization p) ∣ Δ := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | insert p s hp ih =>
            have hpp := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p s))
            have hs_sub := Finset.Subset.trans (Finset.subset_insert p s) hS
            have hcop : Nat.Coprime (p ^ a₂.factorization p) (∏ q ∈ s, q ^ a₂.factorization q) :=
              Nat.Coprime.prod_right fun q hq =>
                ((Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hs_sub hq))).mpr (fun h => hp (h ▸ hq))).pow _ _
            rw [Finset.prod_insert hp]
            exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hcond.2.2 p (hS (Finset.mem_insert_self p s))).1) (ih hs_sub)
        exact haux a₂.primeFactors subset_rfl
      rw [if_pos ha2_dvd, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
      have h2_le_tau : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := fun n hn => by
        have hN : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
          rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
          exact Finset.prod_le_prod' fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors hp
            have h1 : 1 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
            omega
        exact_mod_cast hN
      have h0 : ∏ p ∈ a₀.primeFactors, |δF0Local p z₁ z₂| ≤ (a₀.divisors.card : ℝ) / (a₀ : ℝ) := by
        have hpr : (a₀ : ℝ) = ∏ p ∈ a₀.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha0_sqf]
        calc ∏ p ∈ a₀.primeFactors, |δF0Local p z₁ z₂|
            ≤ ∏ p ∈ a₀.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
              abs_δF0Local_le (mem_oddPrimesLe_iff.mp (hS0 (ha0_pf hp))).1 (mem_oddPrimesLe_iff.mp (hS0 (ha0_pf hp))).2.1 z₁ z₂
          _ = (2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hpr]
          _ ≤ (a₀.divisors.card : ℝ) / (a₀ : ℝ) := div_le_div_of_nonneg_right (h2_le_tau a₀ ha0_ge1) (Nat.cast_nonneg _)
      have h1 : ∏ p ∈ a₁.primeFactors, |δCleanLocal p z₁ z₂| ≤ (a₁.divisors.card : ℝ) / (a₁ : ℝ) := by
        have hpr : (a₁ : ℝ) = ∏ p ∈ a₁.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha1_sqf]
        calc ∏ p ∈ a₁.primeFactors, |δCleanLocal p z₁ z₂|
            ≤ ∏ p ∈ a₁.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
              abs_δCleanLocal_le (mem_oddPrimesLe_iff.mp (hS2 (ha1_pf hp))).1 (mem_oddPrimesLe_iff.mp (hS2 (ha1_pf hp))).2.1 z₁ z₂
          _ = (2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hpr]
          _ ≤ (a₁.divisors.card : ℝ) / (a₁ : ℝ) := div_le_div_of_nonneg_right (h2_le_tau a₁ ha1_ge1) (Nat.cast_nonneg _)
      have h2 : ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) z₁ z₂| ≤
          C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) * (Δ.divisors.card : ℝ) := by
        have htau_a2 : (a₂.divisors.card : ℝ) = ∏ p ∈ a₂.primeFactors, ((a₂.factorization p : ℝ) + 1) := by
          rw [Nat.card_divisors (by omega : a₂ ≠ 0), Nat.cast_prod]
          exact Finset.prod_congr rfl fun _ _ => by push_cast; rfl
        have htau_le : (a₂.divisors.card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hΔ_pos.ne' ha2_dvd)
        have h9 : (9 : ℝ) ^ a₂.primeFactors.card ≤ C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) := by
          have h1 := hCbad_le a₂ ha2_ge1
          have h2 : (a₂ : ℝ) ^ ((1 : ℝ) / 1000) ≤ (M₂ : ℝ) ^ ((1 : ℝ) / 1000) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ha2_leM2) (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCbad_pos.le)
        calc ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) z₁ z₂|
            ≤ ∏ p ∈ a₂.primeFactors, (9 * ((a₂.factorization p : ℝ) + 1)) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                abs_δBadLocal_le (mem_oddPrimesLe_iff.mp (hS2 (ha2_pf hp))).1 (mem_oddPrimesLe_iff.mp (hS2 (ha2_pf hp))).2.1 z₁ z₂ hz₁ hz₂
          _ = (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, htau_a2]
          _ ≤ (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) :=
              mul_le_mul h9 htau_le (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul h0 h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
        h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · rw [if_neg hcond, abs_zero]; split_ifs <;> positivity
  unfold prodTruncRatio
  have hsum_a2 : ∀ a₁ : ℕ,
      ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
        (if a₂ ∣ Δ then C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) * (Δ.divisors.card : ℝ) else 0) ≤
      (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2 := by
    intro a₁
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : ((fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂)).filter (fun a₂ => a₂ ∣ Δ) ⊆ Δ.divisors :=
      fun a₂ ha₂ => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha₂).2, hΔ_pos.ne'⟩
    have hc : ((((fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂)).filter (fun a₂ => a₂ ∣ Δ)).card : ℝ) ≤
        (Δ.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    calc _ ≤ (Δ.divisors.card : ℝ) * (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) * (Δ.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2 := by ring
  have hsum_sqf : ∀ S : Finset ℕ, ∑ a ∈ sqfSupportSet S M₁, ((a.divisors.card : ℝ) / (a : ℝ)) ≤
      (Real.log (M₁ : ℝ) + 1) ^ 2 := fun S =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_divisors_div_le_sq hM₁)
  calc |∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
        ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂), tripleLocalWeight a₀ a₁ a₂ z₁ z₂|
      ≤ ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂), |tripleLocalWeight a₀ a₁ a₂ z₁ z₂| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
            ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
              (if a₂ ∣ Δ then C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) * (Δ.divisors.card : ℝ) else 0) :=
        Finset.sum_le_sum fun a₀ ha₀ => Finset.sum_le_sum fun a₁ ha₁ =>
          Finset.sum_le_sum fun a₂ ha₂ => hterm_le a₀ ha₀ a₁ ha₁ a₂ ha₂
    _ ≤ ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
            ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun a₀ _ => Finset.sum_le_sum fun a₁ _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum_a2 a₁) (by positivity)
    _ = (∑ a₀ ∈ sqfSupportSet S₀ M₁, ((a₀.divisors.card : ℝ) / (a₀ : ℝ))) *
        (∑ a₁ ∈ sqfSupportSet S₂ M₁, ((a₁.divisors.card : ℝ) / (a₁ : ℝ))) *
        ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2) := by
        have h1 : ∀ a₀ : ℕ,
            ∑ a₁ ∈ sqfSupportSet S₂ M₁,
              ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
                ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2) =
            ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) *
              ((∑ a₁ ∈ sqfSupportSet S₂ M₁, ((a₁.divisors.card : ℝ) / (a₁ : ℝ))) *
                ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2)) := fun a₀ => by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1, ← Finset.sum_mul]; ring
    _ ≤ (Real.log (M₁ : ℝ) + 1) ^ 2 * (Real.log (M₁ : ℝ) + 1) ^ 2 *
        ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) ^ 2) := by
        have hnn : 0 ≤ ∑ a ∈ sqfSupportSet S₂ M₁, ((a.divisors.card : ℝ) / (a : ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hsum_sqf S₀) (hsum_sqf S₂) hnn (sq_nonneg _)) (by positivity)
    _ = (Real.log (M₁ : ℝ) + 1) ^ 4 * (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) *
        (Δ.divisors.card : ℝ) ^ 2 := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
