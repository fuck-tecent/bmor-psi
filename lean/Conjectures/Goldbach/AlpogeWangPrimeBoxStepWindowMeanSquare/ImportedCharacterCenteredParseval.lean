import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxCharacterCenteredParseval
-- Goldbach-Proofs main commit 73e65256cc0e817db1e6c2f0c39b5adb6759cda5; author rruixi.
-- Original source SHA256 25114c5b14fb3b301b7e149357c8efbc3418f6b8a981026f34c560ae42a38430.
-- Adapted with task-local names.

namespace Conjectures.Goldbach.StepWindowOwnedCharacterCenteredParsevalAux

private lemma sum_units_char {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :
    (∑ r : (ZMod d)ˣ, χ (r : ZMod d)) = if χ = 1 then (d.totient : ℂ) else 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    simp only [↓reduceIte, MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  · simp only [hχ, ↓reduceIte]
    have hsum := MulChar.sum_eq_zero_of_ne_one hχ
    have heq : (∑ r : (ZMod d)ˣ, χ (r : ZMod d)) = ∑ x : ZMod d, χ x := by
      have himg : (Finset.univ : Finset (ZMod d)ˣ).image (fun r : (ZMod d)ˣ => (r : ZMod d)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_image (f := fun x : ZMod d => χ x) (g := fun r : (ZMod d)ˣ => (r : ZMod d))
        (fun a _ b _ h => Units.ext h)]
      refine Finset.sum_subset himg ?_
      intro x _ hx
      have hnu : ¬ IsUnit x := fun hu =>
        hx (Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, rfl⟩)
      exact MulChar.map_nonunit χ hnu
    rw [heq, hsum]

private lemma sum_char_mul_star {d : ℕ} [NeZero d] (r s : (ZMod d)ˣ) :
    (∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d) * star (χ (s : ZMod d))) =
      if r = s then (d.totient : ℂ) else 0 := by
  have hterm : ∀ χ : DirichletCharacter ℂ d,
      χ (r : ZMod d) * star (χ (s : ZMod d)) = χ (s : ZMod d)⁻¹ * χ (r : ZMod d) := by
    intro χ
    have hunit : ‖χ (s : ZMod d)‖ = 1 := by
      have hpow : χ (s : ZMod d) ^ Fintype.card (ZMod d)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have h1 : ‖χ (s : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg (χ (s : ZMod d))) Fintype.card_pos.ne').mp h1
    have hmul1 : χ (s : ZMod d) * star (χ (s : ZMod d)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
      norm_num
    have hmul2 : χ (s : ZMod d) * χ (s : ZMod d)⁻¹ = 1 := by
      rw [← map_mul, ZMod.inv_coe_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hne : χ (s : ZMod d) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    have hstar : star (χ (s : ZMod d)) = χ (s : ZMod d)⁻¹ :=
      mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
    rw [hstar, mul_comm]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ s.isUnit]
  have hiff : (s : ZMod d) = (r : ZMod d) ↔ r = s := by
    constructor
    · intro h; exact (Units.ext h).symm
    · rintro rfl; rfl
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : (s : ZMod d) ≠ (r : ZMod d) := fun h => hrs (hiff.mp h)
    simp [hrs, hsr]

end Conjectures.Goldbach.StepWindowOwnedCharacterCenteredParsevalAux

open Conjectures.Goldbach.StepWindowOwnedCharacterCenteredParsevalAux in
theorem Conjectures.Goldbach.StepWindowOwnedCharacterCenteredParseval : (by
  classical
  exact
    ∀ (d : ℕ) [NeZero d] (v : (ZMod d)ˣ → ℂ) (m : ℂ),
      (∑ r : (ZMod d)ˣ, ‖v r - m/(d.totient : ℂ)‖^2) =
        (∑ χ : DirichletCharacter ℂ d,
          ‖(∑ r : (ZMod d)ˣ, χ (r : ZMod d)*v r) - (if χ = 1 then m else 0)‖^2) /
          (d.totient : ℝ)) := by
  classical
  intro d _ v m
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hphi_ne : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  let w : (ZMod d)ˣ → ℂ := fun r => v r - m / (d.totient : ℂ)
  have htransform : ∀ χ : DirichletCharacter ℂ d,
      (∑ r : (ZMod d)ˣ, χ (r : ZMod d) * w r) =
        (∑ r : (ZMod d)ˣ, χ (r : ZMod d) * v r) - (if χ = 1 then m else 0) := by
    intro χ
    have h1 : (∑ r : (ZMod d)ˣ, χ (r : ZMod d) * w r) =
        (∑ r : (ZMod d)ˣ, χ (r : ZMod d) * v r) -
          (∑ r : (ZMod d)ˣ, χ (r : ZMod d)) * (m / (d.totient : ℂ)) := by
      simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1, sum_units_char χ]
    split_ifs with hχ
    · field_simp [hphi_ne]
    · simp
  have hparseval_C :
      ((∑ χ : DirichletCharacter ℂ d, ‖∑ r : (ZMod d)ˣ, χ (r : ZMod d) * w r‖ ^ 2 : ℝ) : ℂ) =
        (d.totient : ℂ) * ((∑ r : (ZMod d)ˣ, ‖w r‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [hsq, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ r : (ZMod d)ˣ, ∑ χ : DirichletCharacter ℂ d, ∑ s : (ZMod d)ˣ,
          χ (r : ZMod d) * w r * (star (w s) * star (χ (s : ZMod d)))) =
        ∑ r : (ZMod d)ˣ, ∑ s : (ZMod d)ˣ,
          (w r * star (w s)) * (∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d) * star (χ (s : ZMod d))) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro χ _
      ring
    rw [hswap]
    simp_rw [sum_char_mul_star]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro s _ hsr
      simp [hsr.symm]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hparseval_R :
      (∑ χ : DirichletCharacter ℂ d, ‖∑ r : (ZMod d)ˣ, χ (r : ZMod d) * w r‖ ^ 2) =
        (d.totient : ℝ) * (∑ r : (ZMod d)ˣ, ‖w r‖ ^ 2) := by
    exact_mod_cast hparseval_C
  simp_rw [← htransform]
  rw [hparseval_R, mul_div_cancel_left₀ _ hphi_pos.ne']
