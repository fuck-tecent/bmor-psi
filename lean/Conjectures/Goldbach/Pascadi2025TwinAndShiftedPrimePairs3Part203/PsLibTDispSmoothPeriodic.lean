import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWRange1
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorSmoothDiag

section PsLibTDispConductorsScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispRows

open Finset BigOperators Filter
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The row of the congruence count, with the short variable restricted to `S`. -/
def countRow (S : Finset ℕ) (d m : ℕ) : ℂ :=
  ((S.filter (fun n => (m * n) % d = 2 % d)).card : ℂ)

/-- Restriction of the Dirichlet character expansion to the indicated conductors. -/
def charRow (S : Finset ℕ) (d m : ℕ) [NeZero d] (P : ℕ → Prop) : ℂ :=
  (1 / (d.totient : ℂ)) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P χ.conductor),
      χ ((2 : ZMod d)⁻¹) * χ (m : ZMod d) * ∑ n ∈ S, χ (n : ZMod d)

/-- The low-conductor contribution to the congruence count. -/
def lowRow (S : Finset ℕ) (L d m : ℕ) [NeZero d] : ℂ :=
  charRow S d m (· ≤ L)

/-- The discrepancy to which the dispersion estimate is applied. -/
def highRow (S : Finset ℕ) (L d m : ℕ) [NeZero d] : ℂ :=
  countRow S d m - lowRow S L d m

/-- The low-conductor projection of the short-prime histogram. -/
def lowClass (S : Finset ℕ) (L d : ℕ) [NeZero d] (b : ZMod d) : ℂ :=
  (1 / (d.totient : ℂ)) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ≤ L),
      χ (b⁻¹) * ∑ n ∈ S, χ (n : ZMod d)

lemma card_eq_sum_indicators {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card : ℂ) = ∑ n ∈ S, if p n then (1 : ℂ) else 0 := by
  rw [← Finset.sum_filter]
  simp

lemma countRow_eq_charRow (S : Finset ℕ) {d : ℕ} [NeZero d] (hodd : Odd d) (m : ℕ) :
    countRow S d m = charRow S d m (fun _ => True) := by
  classical
  have h2 : IsUnit (2 : ZMod d) :=
    (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hodd)
  have hphi : (d.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have h (n : ℕ) : (if (m * n) % d = 2 % d then (1 : ℂ) else 0) =
      (1 / (d.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ d,
        χ ((2 : ZMod d)⁻¹) * χ (m : ZMod d) * χ (n : ZMod d) := by
    have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ h2 ((m * n : ℕ) : ZMod d)
    have heq : ((2 : ZMod d) = ((m * n : ℕ) : ZMod d)) ↔
        (m * n) % d = 2 % d := by
      change (((2 : ℕ) : ZMod d) = ((m * n : ℕ) : ZMod d)) ↔ _
      rw [eq_comm, ZMod.natCast_eq_natCast_iff']
    rw [if_congr heq rfl rfl] at hs
    simp only [Nat.cast_mul, map_mul, ← mul_assoc] at hs
    rw [hs]
    split_ifs <;> simp [hphi]
  unfold countRow charRow
  rw [card_eq_sum_indicators S (fun n => (m * n) % d = 2 % d)]
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.filter_true]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.mul_sum]

lemma highRow_eq_charRow (S : Finset ℕ) {d : ℕ} [NeZero d] (hodd : Odd d) (L m : ℕ) :
    highRow S L d m = charRow S d m (L < ·) := by
  classical
  rw [highRow, countRow_eq_charRow S hodd, lowRow]
  unfold charRow
  rw [← mul_sub]
  simp only [Finset.filter_true]
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (DirichletCharacter ℂ d))) (p := fun χ => χ.conductor ≤ L)]
  simp [not_le]

lemma lowRow_eq_lowClass_mul (S : Finset ℕ) {d : ℕ} [NeZero d] (L m : ℕ)
    (hodd : Odd d) (hm : Nat.Coprime m d) :
    lowRow S L d m = lowClass S L d ((2 : ZMod d) * (m : ZMod d)⁻¹) := by
  classical
  have hu : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hm
  simp only [lowRow, charRow, lowClass]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  have h2 : IsUnit (2 : ZMod d) :=
    (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hodd)
  have hinv : ((2 : ZMod d) * (m : ZMod d)⁻¹)⁻¹ = (2 : ZMod d)⁻¹ * (m : ZMod d) := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc (2 * (m : ZMod d)⁻¹) * (2⁻¹ * (m : ZMod d)) =
        (2 * 2⁻¹) * ((m : ZMod d) * (m : ZMod d)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ h2, ZMod.mul_inv_of_unit _ hu, one_mul]
  rw [hinv, map_mul]

lemma lowRow_eq_zero_of_not_coprime (S : Finset ℕ) {d : ℕ} [NeZero d] (L m : ℕ)
    (hm : ¬ Nat.Coprime m d) : lowRow S L d m = 0 := by
  classical
  have hu : ¬ IsUnit (m : ZMod d) := fun h => hm ((ZMod.isUnit_iff_coprime m d).mp h)
  unfold lowRow charRow
  simp [MulChar.map_nonunit _ hu]

lemma charRow_add_parts (S : Finset ℕ) {d : ℕ} [NeZero d] (L m : ℕ) :
    lowRow S L d m + highRow S L d m = countRow S d m := by
  unfold highRow
  ring

end
end TwinSwitch.Disp

end PartDispRows

section PartDispProjector

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

lemma char_of_inv_unit {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {a : ZMod d}
    (ha : IsUnit a) : χ (a⁻¹) = (χ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ZMod.inv_mul_of_unit _ ha, map_one]

lemma changeLevel_apply_nat {q d a : ℕ} (hqd : q ∣ d)
    (χ : DirichletCharacter ℂ q) (ha : Nat.Coprime a d) :
    DirichletCharacter.changeLevel hqd χ (a : ZMod d) = χ (a : ZMod q) := by
  simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hqd
    (Nat.isCoprime_iff_coprime.mpr ha)

/-- A low-conductor character on `d` comes from `q` when the allowed conductors divide `q`. -/
lemma sum_low_changeLevel {q d L : ℕ} [NeZero q] [NeZero d] (hqd : q ∣ d)
    (hL : ∀ f ≤ L, f ∣ d → f ∣ q) (V : DirichletCharacter ℂ d → ℂ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ≤ L), V χ =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L),
        V (DirichletCharacter.changeLevel hqd χ) := by
  classical
  symm
  refine Finset.sum_bij (fun χ _ => DirichletCharacter.changeLevel hqd χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    simpa [DirichletCharacter.conductor_changeLevel] using hχ
  · intro χ _ ψ _ h
    exact DirichletCharacter.changeLevel_injective hqd h
  · intro χ hχ
    have hχL := (Finset.mem_filter.mp hχ).2
    have hfq := hL χ.conductor hχL χ.conductor_dvd_level
    let ψ := DirichletCharacter.changeLevel hfq χ.primitiveCharacter
    have hψ : DirichletCharacter.changeLevel hqd ψ = χ := by
      unfold ψ
      rw [← DirichletCharacter.changeLevel_trans, DirichletCharacter.changeLevel_primitiveCharacter]
    refine ⟨ψ, ?_, hψ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc := congrArg DirichletCharacter.conductor hψ
    rw [DirichletCharacter.conductor_changeLevel] at hc
    exact hc.le.trans hχL
  · intros
    rfl

lemma lowRow_changeLevel (S : Finset ℕ) {q d L m : ℕ} [NeZero q] [NeZero d]
    (hqd : q ∣ d) (hL : ∀ f ≤ L, f ∣ d → f ∣ q) (hodd : Odd d)
    (hS : ∀ a ∈ S, Nat.Coprime a d) (hm : Nat.Coprime m d) :
    lowRow S L d m = ((q.totient : ℂ) / (d.totient : ℂ)) * lowRow S L q m := by
  classical
  have h2d : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have h2q : Nat.Coprime 2 q := h2d.of_dvd_right hqd
  have hu_d : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr h2d
  have hu_q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr h2q
  have hφq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [lowRow, charRow]
  rw [sum_low_changeLevel hqd hL]
  have hs : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L),
      (DirichletCharacter.changeLevel hqd χ) ((2 : ZMod d)⁻¹) *
        (DirichletCharacter.changeLevel hqd χ) (m : ZMod d) *
          ∑ n ∈ S, (DirichletCharacter.changeLevel hqd χ) (n : ZMod d)) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L),
        χ ((2 : ZMod q)⁻¹) * χ (m : ZMod q) * ∑ n ∈ S, χ (n : ZMod q) := by
    apply Finset.sum_congr rfl
    intro χ _
    have h₂ : DirichletCharacter.changeLevel hqd χ (2 : ZMod d) = χ (2 : ZMod q) := by
      simpa only [Nat.cast_ofNat] using changeLevel_apply_nat hqd χ h2d
    rw [char_of_inv_unit _ hu_d, char_of_inv_unit _ hu_q, h₂, changeLevel_apply_nat hqd χ hm]
    congr 1
    exact Finset.sum_congr rfl fun n hn => changeLevel_apply_nat hqd χ (hS n hn)
  rw [hs]
  field_simp [hφq]

lemma char_pair_orthogonal {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    (∑ b : ZMod q, χ b * (starRingEnd ℂ) (ψ b)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
  classical
  simp_rw [show ∀ b : ZMod q, (starRingEnd ℂ) (ψ b) = ψ⁻¹ b from fun b => MulChar.star_apply' ψ b,
    ← MulChar.mul_apply]
  split_ifs with h
  · subst ψ
    rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · apply MulChar.sum_eq_zero_of_ne_one
    intro he
    apply h
    calc χ = (χ * ψ⁻¹) * ψ := by simp [mul_assoc]
      _ = ψ := by rw [he, one_mul]

/-- Pairing identity for two character polynomials at the same modulus. -/
lemma char_polynomial_inner {q : ℕ} [NeZero q]
    (a c : DirichletCharacter ℂ q → ℂ) :
    (∑ b : ZMod q,
        (∑ χ : DirichletCharacter ℂ q, a χ * χ b) *
          (starRingEnd ℂ) (∑ ψ : DirichletCharacter ℂ q, c ψ * ψ b)) =
      (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, a χ * (starRingEnd ℂ) (c χ) := by
  classical
  calc
    _ = ∑ b : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (a χ * (starRingEnd ℂ) (c ψ)) * (χ b * (starRingEnd ℂ) (ψ b)) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [map_sum, map_mul]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => by ring
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (a χ * (starRingEnd ℂ) (c ψ)) * (∑ b : ZMod q, χ b * (starRingEnd ℂ) (ψ b)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [char_pair_orthogonal]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_eq_single χ]
      · simp; ring
      · intro ψ _ hψ; simp [Ne.symm hψ]
      · exact fun h => (h (Finset.mem_univ _)).elim

end
end TwinSwitch.Disp

end PartDispProjector

section PartDispConductors

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- Character induction, defined also outside the divisible case for use in dependent sums. -/
def induced (f d : ℕ) (χ : DirichletCharacter ℂ f) : DirichletCharacter ℂ d :=
  if h : f ∣ d then DirichletCharacter.changeLevel h χ else 1

/-- Sum over extended characters by their primitive conductors. -/
lemma sum_by_conductor {A : Type*} [AddCommMonoid A] {d : ℕ} [NeZero d]
    (P : ℕ → Prop) [DecidablePred P] (F : DirichletCharacter ℂ d → A) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P χ.conductor), F χ =
      ∑ f ∈ d.divisors.filter P,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          F (induced f d ψ) := by
  classical
  calc
    _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P χ.conductor),
        ∑ f ∈ d.divisors.filter P, if χ.conductor = f then F χ else 0 := by
      apply Finset.sum_congr rfl
      intro χ hχ
      have hf : χ.conductor ∈ d.divisors.filter P := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne d⟩, (Finset.mem_filter.mp hχ).2⟩
      simp [hf]
    _ = ∑ f ∈ d.divisors.filter P,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P χ.conductor),
          if χ.conductor = f then F χ else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      have hfd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
      have hP := (Finset.mem_filter.mp hf).2
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun ψ _ => induced f d ψ) ?_ ?_ ?_ ?_
      · intro ψ hψ
        have hprim := (Finset.mem_filter.mp hψ).2
        have hc : (induced f d ψ).conductor = f := by
          simp only [induced, dite_eq_left hfd, DirichletCharacter.conductor_changeLevel]
          exact hprim
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm ▸ hP⟩, hc⟩
      · intro ψ _ χ _ he
        apply DirichletCharacter.changeLevel_injective hfd
        simpa [induced, hfd] using he
      · intro χ hχ
        have hc := (Finset.mem_filter.mp hχ).2
        subst f
        refine ⟨χ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          χ.primitiveCharacter_isPrimitive⟩, ?_⟩
        simp [induced, hfd, DirichletCharacter.changeLevel_primitiveCharacter]
      · intros
        rfl

/-- The residue-2 discrepancy over two specified sets of primes. -/
def discPrimeRect (I J : Finset ℕ) (d : ℕ) : ℝ :=
  (((I ×ˢ J).filter (fun x => (x.1 * x.2) % d = 2 % d)).card : ℝ) -
    (((I ×ˢ J).filter (fun x => Nat.Coprime (x.1 * x.2) d)).card : ℝ) / (d.totient : ℝ)

/-- The exact discrepancy is the sum over all nonprincipal conductors. -/
lemma discPrimeRect_eq_char (I J : Finset ℕ) {d : ℕ} [NeZero d] (hodd : Odd d) :
    (discPrimeRect I J d : ℂ) = ∑ m ∈ J, charRow I d m (fun f => 1 < f) := by
  classical
  have huh : IsUnit (2 : ZMod d) :=
    (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hodd)
  have hprincip (m : ℕ) : charRow I d m (fun _ => True) - charRow I d m (fun f => 1 < f) =
      ∑ n ∈ I, if Nat.Coprime (n * m) d then (1 : ℂ) / (d.totient : ℂ) else 0 := by
    unfold charRow
    rw [← mul_sub]
    simp only [Finset.filter_true]
    let T := (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor)
    have hset : ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ 1 < χ.conductor)) =
        {1} := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_lt]
      constructor
      · intro hc
        exact χ.eq_one_iff_conductor_eq_one.mpr (by have := χ.conductor_ne_zero; omega)
      · rintro rfl
        simp [DirichletCharacter.conductor_one]
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (DirichletCharacter ℂ d))) (p := fun χ => 1 < χ.conductor), hset]
    simp only [add_sub_cancel_left, Finset.sum_singleton,
      char_of_inv_unit _ huh, MulChar.one_apply huh, inv_one, one_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have heq : (1 : DirichletCharacter ℂ d) (m : ZMod d) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d) =
          (1 : DirichletCharacter ℂ d) ((n * m : ℕ) : ZMod d) := by
      rw [Nat.cast_mul, map_mul, mul_comm]
    rw [heq]
    by_cases h : Nat.Coprime (n * m) d
    · rw [ite_eq_left h, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h), mul_one]
    · rw [ite_eq_right h, MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu)), mul_zero]
  have hterm (m : ℕ) : charRow I d m (fun f => 1 < f) =
      countRow I d m - ∑ n ∈ I, if Nat.Coprime (n*m) d then (1 : ℂ) / (d.totient : ℂ) else 0 := by
    rw [countRow_eq_charRow I hodd, ← hprincip]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  unfold countRow discPrimeRect
  push_cast
  rw [card_eq_sum_indicators (I ×ˢ J) _, card_eq_sum_indicators (I ×ˢ J) _, Finset.sum_product,
    Finset.sum_product, Finset.sum_comm (s := I) (t := J),
    Finset.sum_comm (s := I) (t := J)]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by
      rw [card_eq_sum_indicators I (fun n => (m * n) % d = 2 % d)]
      simp only [mul_comm m]
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp

end
end TwinSwitch.Disp

end PartDispConductors

section PartDispFinite

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The modulus coefficient after grouping the two last factors by their product. -/
def productWeight (U V : Finset ℕ) (β : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ x ∈ (U ×ˢ V).filter (fun x => x.1 * x.2 = t), β x.1 x.2

lemma sum_productWeight (U V T : Finset ℕ) (β : ℕ → ℕ → ℂ) (F : ℕ → ℂ)
    (hT : ∀ u ∈ U, ∀ v ∈ V, u * v ∈ T) :
    ∑ t ∈ T, productWeight U V β t * F t = ∑ u ∈ U, ∑ v ∈ V, β u v * F (u * v) := by
  classical
  unfold productWeight
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_eq_single (u * v)]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · exact fun h => (h (hT u hu v hv)).elim

lemma norm_sum_mul_sq_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤
      (∑ i ∈ S, ‖a i‖ ^ 2) * ∑ i ∈ S, ‖b i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖a i‖ * ‖b i‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le S (fun i => a i * b i)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- The first Cauchy–Schwarz reduction, with a nonnegative smooth enlargement. -/
lemma weighted_rectangle_sq_le (Q J Q' J' : Finset ℕ) (hQ : Q ⊆ Q') (hJ : J ⊆ J')
    (a : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (wQ wJ : ℕ → ℝ)
    (hQ0 : ∀ q ∈ Q', 0 ≤ wQ q) (hJ0 : ∀ m ∈ J', 0 ≤ wJ m)
    (hQ1 : ∀ q ∈ Q, 1 ≤ wQ q) (hJ1 : ∀ m ∈ J, 1 ≤ wJ m) :
    ‖∑ q ∈ Q, a q * ∑ m ∈ J, F q m‖ ^ 2 ≤
      ((J.card : ℝ) * ∑ q ∈ Q, ‖a q‖ ^ 2) *
        ∑ q ∈ Q', wQ q * ∑ m ∈ J', wJ m * ‖F q m‖ ^ 2 := by
  classical
  have hleft : (∑ q ∈ Q, a q * ∑ m ∈ J, F q m) =
      ∑ p ∈ Q ×ˢ J, a p.1 * F p.1 p.2 := by
    rw [Finset.sum_product]
    simp_rw [Finset.mul_sum]
  rw [hleft]
  apply (norm_sum_mul_sq_le (Q ×ˢ J) (fun p => a p.1) (fun p => F p.1 p.2)).trans
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ p ∈ Q ×ˢ J, (wQ p.1 * wJ p.2) * ‖F p.1 p.2‖ ^ 2 := by
      rw [Finset.sum_product]
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro m hm
      simp only
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (hQ1 q hq) (hJ1 m hm))
    _ ≤ ∑ p ∈ Q' ×ˢ J', (wQ p.1 * wJ p.2) * ‖F p.1 p.2‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product hQ hJ)
      intro p hp _
      obtain ⟨hpQ,hpJ⟩ := Finset.mem_product.mp hp
      exact mul_nonneg (mul_nonneg (hQ0 p.1 hpQ) (hJ0 p.2 hpJ)) (sq_nonneg _)
    _ = _ := by simp only [Finset.sum_product, Finset.mul_sum, mul_assoc]

lemma norm_sub_sq_expansion (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * (starRingEnd ℂ) w).re + ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_sub]
  ring

lemma norm_sub_sq_sum (Q M : Finset ℕ) (w : ℕ → ℕ → ℝ) (F G : ℕ → ℕ → ℂ) :
    (∑ q ∈ Q, ∑ m ∈ M, w q m * ‖F q m - G q m‖ ^ 2) =
      (∑ q ∈ Q, ∑ m ∈ M, w q m * ‖G q m‖ ^ 2) -
      2 * (∑ q ∈ Q, ∑ m ∈ M, w q m * (F q m * (starRingEnd ℂ) (G q m)).re) +
      (∑ q ∈ Q, ∑ m ∈ M, w q m * ‖F q m‖ ^ 2) := by
  simp_rw [norm_sub_sq_expansion, mul_add, mul_sub, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma lin_comb_expand {ι : Type*} (S : Finset ι) (a F G : ι → ℂ) :
    (∑ i ∈ S, a i * F i) * (starRingEnd ℂ) (∑ i ∈ S, a i * G i) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * (starRingEnd ℂ) (a j)) * (F i * (starRingEnd ℂ) (G j)) := by
  simp only [map_sum, map_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end
end TwinSwitch.Disp

end PartDispFinite

section PartDispVariance

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- The unnormalized distribution of `S` among the residue classes. -/
def classCount (S : Finset ℕ) {q : ℕ} (b : ZMod q) : ℂ :=
  ((S.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℂ)

/-- The short-prime histogram after restriction to a set of conductors. -/
def classPartial (S : Finset ℕ) {q : ℕ} [NeZero q] (P : ℕ → Prop) (b : ZMod q) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, (if P χ.conductor then
    (∑ n ∈ S, χ (n : ZMod q)) / (q.totient : ℂ) else 0) * (starRingEnd ℂ) (χ b)

lemma classPartial_eq_lowClass (S : Finset ℕ) {q : ℕ} [NeZero q] (L : ℕ)
    {b : ZMod q} (hb : IsUnit b) : classPartial S (· ≤ L) b = lowClass S L q b := by
  classical
  unfold classPartial lowClass
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  have ht : (starRingEnd ℂ) (χ b) = χ (b⁻¹) := by
    rw [show (starRingEnd ℂ) (χ b) = χ⁻¹ b from MulChar.star_apply' χ b,
      MulChar.inv_apply_eq_inv', char_of_inv_unit χ hb]
  split_ifs <;> simp [ht, div_eq_mul_inv]
  ring

lemma classPartial_true (S : Finset ℕ) {q : ℕ} [NeZero q]
    (hS : ∀ n ∈ S, Nat.Coprime n q) (b : ZMod q) :
    classPartial S (fun _ => True) b = classCount S b := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold classPartial classCount
  by_cases hb : IsUnit b
  · rw [card_eq_sum_indicators S (fun n : ℕ => (n : ZMod q) = b)]
    simp only [ite_true, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    have ht (χ : DirichletCharacter ℂ q) : (starRingEnd ℂ) (χ b) = χ (b⁻¹) := by
      rw [show (starRingEnd ℂ) (χ b) = χ⁻¹ b from MulChar.star_apply' χ b,
        MulChar.inv_apply_eq_inv', char_of_inv_unit χ hb]
    simp_rw [ht, show ∀ z w : ℂ, z * (q.totient : ℂ)⁻¹ * w = (q.totient : ℂ)⁻¹ * (w * z)
      from fun z w => by ring]
    rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb]
    by_cases he : (n : ZMod q) = b
    · simp [he, hφ]
    · simp [he, Ne.symm he]
  · have hc (n : ℕ) (hn : n ∈ S) : (n : ZMod q) ≠ b := by
      intro he
      exact hb (he ▸ (ZMod.isUnit_iff_coprime n q).mpr (hS n hn))
    have hχ (χ : DirichletCharacter ℂ q) : χ b = 0 := MulChar.map_nonunit χ hb
    have he : S.filter (fun n : ℕ => (n : ZMod q) = b) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hc
    simp [hχ, he]

lemma classPartial_split (S : Finset ℕ) {q : ℕ} [NeZero q] (L : ℕ) (b : ZMod q) :
    classPartial S (fun _ => True) b - classPartial S (· ≤ L) b =
      classPartial S (L < ·) b := by
  classical
  unfold classPartial
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases h : χ.conductor ≤ L <;> simp [h, show L < χ.conductor ↔ ¬ χ.conductor ≤ L by omega]

lemma classPartial_pair {q : ℕ} [NeZero q] (S : Finset ℕ) (P U : ℕ → Prop) :
    (∑ b : ZMod q, classPartial S P b * (starRingEnd ℂ) (classPartial S U b)) =
      (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        (if P χ.conductor then (∑ n ∈ S, χ (n : ZMod q)) / (q.totient : ℂ) else 0) *
          (starRingEnd ℂ) (if U χ.conductor then (∑ n ∈ S, χ (n : ZMod q)) / (q.totient : ℂ) else 0) := by
  classical
  let a (χ : DirichletCharacter ℂ q) :=
    if P χ.conductor then (∑ n ∈ S, χ (n : ZMod q)) / (q.totient : ℂ) else 0
  let c (χ : DirichletCharacter ℂ q) :=
    if U χ.conductor then (∑ n ∈ S, χ (n : ZMod q)) / (q.totient : ℂ) else 0
  have hh := char_polynomial_inner (q := q) (fun χ => (starRingEnd ℂ) (c χ))
    (fun χ => (starRingEnd ℂ) (a χ))
  change (∑ b : ZMod q, (∑ χ : DirichletCharacter ℂ q, a χ * (starRingEnd ℂ) (χ b)) *
    (starRingEnd ℂ) (∑ χ : DirichletCharacter ℂ q, c χ * (starRingEnd ℂ) (χ b))) = _
  simp only [map_sum, map_mul, Complex.conj_conj] at hh ⊢
  change _ = (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, a χ * (starRingEnd ℂ) (c χ)
  simpa only [mul_comm] using hh

/-- Parseval on the high-conductor part of the short-prime histogram. -/
lemma highClass_variance (S : Finset ℕ) {q : ℕ} [NeZero q] (L : ℕ) :
    (∑ b : ZMod q, ‖classPartial S (L < ·) b‖ ^ 2) =
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => L < χ.conductor),
          ‖∑ n ∈ S, χ (n : ZMod q)‖ ^ 2 := by
  classical
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hp := congrArg Complex.re (classPartial_pair (q := q) S (L < ·) (L < ·))
  simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    ] at hp
  rw [hp, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs
  · rw [norm_div, Complex.norm_natCast, div_pow]
    field_simp [hφ]
  · simp

end
end TwinSwitch.Disp

end PartDispVariance

end PsLibTDispConductorsScope

section PsLibTDispPoissonScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPoisson
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispCRT

open Nat

namespace TwinSwitch.Disp

lemma inverse_mul_modEq {d a : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d) :
    a * WeakChen17693.zmodInvNat d a ≡ 1 [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
    WeakChen17693.zmodInvNat_eq, ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a d).mpr ha)

lemma intModEq_mul_cancel {d n : ℕ} {x y : ℤ} (hc : Nat.Coprime n d)
    (h : x * (n : ℤ) ≡ y * (n : ℤ) [ZMOD (d : ℤ)]) : x ≡ y [ZMOD (d : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact Int.dvd_of_dvd_mul_left_of_gcd_one (c := (n : ℤ))
    (by simpa [sub_mul] using h) (by exact_mod_cast hc.symm.gcd_eq_one)

lemma intModEq_common_factor {q r s : ℕ} {x y : ℤ} (hq : 0 < q) (hrs : Nat.Coprime r s)
    (hr : x ≡ y [ZMOD (q : ℤ) * r]) (hs : x ≡ y [ZMOD (q : ℤ) * s]) :
    x ≡ y [ZMOD (q : ℤ) * r * s] := by
  rw [Int.modEq_iff_dvd] at hr hs ⊢
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ y - x := dvd_trans (dvd_mul_right (q : ℤ) (r : ℤ)) hr
  rw [hk] at hr hs ⊢
  rw [mul_assoc (q : ℤ), mul_dvd_mul_iff_left hq0]
  rw [mul_dvd_mul_iff_left hq0] at hr hs
  have hc : IsCoprime (r : ℤ) (s : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hrs.gcd_eq_one)
  exact hc.mul_dvd hr hs

/-- A joint residue for the two progressions and its exact real phase, before reduction mod 1. -/
lemma jointResidue {q r s n₁ n₂ : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hn₁ : 0 < n₁) (_hn₂ : 0 < n₂)
    (hcop₁₂ : Nat.Coprime n₁ n₂) (hcoprs : Nat.Coprime r s)
    (hcop₁ : Nat.Coprime n₁ (q * r)) (hcop₂ : Nat.Coprime n₂ (q * s))
    (hnmod : n₁ ≡ n₂ [MOD q]) :
    let f : ℤ := ((n₁ : ℤ) - n₂) / (q : ℤ)
    let v := WeakChen17693.zmodInvNat (n₁ * s) (n₂ * r)
    ∃ μ : ℤ,
      (∀ m : ℤ, (m * (n₁ : ℤ) ≡ 2 [ZMOD (q : ℤ) * r]) ∧
          (m * (n₂ : ℤ) ≡ 2 [ZMOD (q : ℤ) * s]) ↔ m ≡ μ [ZMOD (q : ℤ) * r * s]) ∧
      (μ : ℝ) / ((q : ℝ) * r * s) =
        (2 * (f : ℝ) * v) / ((n₁ : ℝ) * s) + 2 / ((q : ℝ) * r * s * n₁) := by
  intro f v
  have hqf : (q : ℤ) * f = (n₁ : ℤ) - n₂ := by
    have hdiv : (q : ℤ) ∣ (n₁ : ℤ) - n₂ := (Int.natCast_modEq_iff.mpr hnmod.symm).dvd
    exact Int.mul_ediv_cancel' hdiv
  have hnr : Nat.Coprime (n₂ * r) (n₁ * s) :=
    (hcop₁₂.symm.mul_right (hcop₂.of_dvd_right (dvd_mul_left _ _))).mul_left
      ((hcop₁.of_dvd_right (dvd_mul_left _ _)).symm.mul_right hcoprs)
  have hv : ((n₂ : ℤ) * r) * (v : ℤ) ≡ 1 [ZMOD (n₁ : ℤ) * s] := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      Int.natCast_modEq_iff.mpr (inverse_mul_modEq (Nat.mul_pos hn₁ hs) hnr)
  let k : ℤ := 2 * f * v
  have hk : k * (n₂ : ℤ) * r ≡ 2 * f [ZMOD (n₁ : ℤ) * s] := by
    convert hv.mul_left (2 * f) using 1 <;> simp [k]
    ring
  obtain ⟨j, hj⟩ := hk.dvd
  have heq : ((q : ℤ) * r * k + 2) * n₂ = (n₁ : ℤ) * (2 - (q : ℤ) * j * s) := by
    linear_combination -(q : ℤ) * hj + 2 * hqf
  have hdvd : (n₁ : ℤ) ∣ (q : ℤ) * r * k + 2 := by
    exact Int.dvd_of_dvd_mul_left_of_gcd_one (c := (n₂ : ℤ))
      (by rw [heq]; exact dvd_mul_right _ _) (by exact_mod_cast hcop₁₂.gcd_eq_one)
  obtain ⟨μ, hμ⟩ := hdvd
  have hμ₁ : μ * (n₁ : ℤ) = (q : ℤ) * r * k + 2 := by simpa [mul_comm] using hμ.symm
  have hμ₂ : μ * (n₂ : ℤ) = 2 - (q : ℤ) * j * s := by
    have hn₁0 : (n₁ : ℤ) ≠ 0 := by exact_mod_cast hn₁.ne'
    apply mul_left_cancel₀ hn₁0
    linear_combination heq + (n₂ : ℤ) * hμ₁
  have hmod₁ : μ * (n₁ : ℤ) ≡ 2 [ZMOD (q : ℤ) * r] := by
    rw [Int.modEq_iff_dvd, hμ₁]
    exact ⟨-k, by ring⟩
  have hmod₂ : μ * (n₂ : ℤ) ≡ 2 [ZMOD (q : ℤ) * s] := by
    rw [Int.modEq_iff_dvd, hμ₂]
    exact ⟨j, by ring⟩
  refine ⟨μ, fun m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hm₁, hm₂⟩
    have hc₁ := intModEq_mul_cancel hcop₁ (by simpa only [Nat.cast_mul] using hm₁.trans hmod₁.symm)
    have hc₂ := intModEq_mul_cancel hcop₂ (by simpa only [Nat.cast_mul] using hm₂.trans hmod₂.symm)
    exact intModEq_common_factor hq hcoprs (by simpa only [Nat.cast_mul] using hc₁)
      (by simpa only [Nat.cast_mul] using hc₂)
  · intro h
    exact ⟨((h.of_dvd (dvd_mul_right _ _)).mul_right (n₁ : ℤ)).trans hmod₁,
      ((h.of_dvd (show (q : ℤ) * s ∣ (q : ℤ) * r * s by
        exact ⟨r, by ring⟩)).mul_right (n₂ : ℤ)).trans hmod₂⟩
  · have hc : (μ : ℝ) * (n₁ : ℝ) = (q : ℝ) * r * (k : ℝ) + 2 := by exact_mod_cast hμ₁
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hn' : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
    have hk' : (k : ℝ) = 2 * (f : ℝ) * v := by exact_mod_cast (show k = 2 * f * v by rfl)
    rw [← hk']
    field_simp [hq', hr', hs', hn']
    linear_combination hc

end TwinSwitch.Disp

end PartDispCRT

section PartDispPoisson

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

open SwitchSqrt

noncomputable section

/-- Finite Poisson summation with an arbitrary integral representative of the progression. -/
lemma finite_poisson_bump (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (d N H : ℕ) (μ : ℤ) (M₀ M : ℝ), 1 ≤ d → 0 ≤ M₀ → 0 < M → M₀ + 3*M ≤ N →
      ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
        bumpC (((m : ℝ) - M₀)/M)) -
        ((M / d : ℝ) : ℂ) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/d) * eC ((h : ℝ)*((μ : ℝ)-M₀)/d)‖ ≤
        C * ((d : ℝ)/M) * ((d : ℝ)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C, hC, hP⟩ := WeakChen17693.poisson_ap_bump_trunc_any P
  refine ⟨C, hC, ?_⟩
  intro d N H μ M₀ M hd hM₀ hM hN
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  let a : ℕ := (μ % (d : ℤ)).toNat
  have haz : (a : ℤ) = μ % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hdz.ne')
  have ha : a < d := by
    have hh := Int.emod_lt_of_pos μ hdz
    rw [← haz] at hh
    exact_mod_cast hh
  have hμa : (a : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
    change (a : ℤ) % (d : ℤ) = μ % (d : ℤ)
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha), haz]
  have hfilt : (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) =
      (Icc 1 N).filter (fun m : ℕ => m % d = a) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, h⟩
      have hh : m % d = a % d := Int.natCast_modEq_iff.mp (h.trans hμa.symm)
      exact ⟨hm, hh.trans (Nat.mod_eq_of_lt ha)⟩
    · rintro ⟨hm, h⟩
      exact ⟨hm, ((Int.natCast_modEq_iff).mpr (h.trans (Nat.mod_eq_of_lt ha).symm)).trans hμa⟩
  rw [hfilt, finset_ap_bump_eq_tsum d a N hd ha M₀ M hM₀ hM hN]
  have hphase (h : ℤ) : eC ((h : ℝ)*((μ : ℝ)-M₀)/d) = eC ((h : ℝ)*((a : ℝ)-M₀)/d) := by
    obtain ⟨j, hj⟩ := hμa.dvd
    have hjr : (μ : ℝ) - (a : ℝ) = (d : ℝ) * (j : ℝ) := by exact_mod_cast hj
    have hh : (h : ℝ)*((μ : ℝ)-M₀)/d = (h : ℝ)*((a : ℝ)-M₀)/d + ((h*j : ℤ) : ℝ) := by
      push_cast
      field_simp [hdr.ne']
      linear_combination (h : ℝ) * hjr
    rw [hh, eC_add, eC_int, mul_one]
  simp_rw [hphase]
  exact hP d hd (a : ℤ) M₀ M hM H

/-- A progression pair uses the same Poisson phase as the second dispersion frequency. -/
lemma joint_poisson_bump (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q r s n₁ n₂ N H : ℕ) (M₀ M : ℝ),
      0 < q → 0 < r → 0 < s → 0 < n₁ → 0 < n₂ →
      Nat.Coprime n₁ n₂ → Nat.Coprime r s → Nat.Coprime n₁ (q*r) → Nat.Coprime n₂ (q*s) →
      n₁ ≡ n₂ [MOD q] → 0 ≤ M₀ → 0 < M → M₀ + 3*M ≤ N →
      let d := q*r*s
      let f : ℤ := ((n₁ : ℤ) - n₂)/(q : ℤ)
      let v := WeakChen17693.zmodInvNat (n₁*s) (n₂*r)
      ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ =>
          (m*n₁) ≡ 2 [MOD q*r] ∧ (m*n₂) ≡ 2 [MOD q*s]), bumpC (((m : ℝ)-M₀)/M)) -
        ((M/d : ℝ) : ℂ) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/d) * eC (-(h : ℝ)*M₀/d) *
            eC (2*(h : ℝ)/((d : ℝ)*n₁)) * eC (2*(h : ℝ)*f*v/((n₁ : ℝ)*s))‖ ≤
        C * ((d : ℝ)/M) * ((d : ℝ)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C,hC,hP⟩ := finite_poisson_bump P
  refine ⟨C,hC,?_⟩
  intro q r s n₁ n₂ N H M₀ M hq hr hs hn₁ hn₂ hnrs hrs hn₁r hn₂s hnmod hM₀ hM hN d f v
  obtain ⟨μ,hμ,harg⟩ := jointResidue hq hr hs hn₁ hn₂ hnrs hrs hn₁r hn₂s hnmod
  have hfilt : (Icc 1 N).filter (fun m : ℕ => (m*n₁) ≡ 2 [MOD q*r] ∧ (m*n₂) ≡ 2 [MOD q*s]) =
      (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) := by
    ext m
    have hh := hμ (m : ℤ)
    have hh' : ((m*n₁ : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)] ∧
        ((m*n₂ : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((q*s : ℕ) : ℤ)] ↔
        (m : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
      simpa only [d, Nat.cast_mul, Nat.cast_ofNat] using hh
    simpa only [Finset.mem_filter, Int.natCast_modEq_iff] using
      (and_congr_right (a := m ∈ Icc 1 N) fun _ => hh')
  rw [hfilt]
  have harg' : (μ : ℝ) / (d : ℝ) = 2*(f : ℝ)*v/((n₁ : ℝ)*s) + 2/((d : ℝ)*n₁) := by
    simpa only [d, Nat.cast_mul] using harg
  have hph (h : ℤ) : eC ((h : ℝ)*((μ : ℝ)-M₀)/d) =
      eC (-(h : ℝ)*M₀/d) * eC (2*(h : ℝ)/((d : ℝ)*n₁)) *
        eC (2*(h : ℝ)*f*v/((n₁ : ℝ)*s)) := by
    rw [← eC_add, ← eC_add]
    congr 1
    calc _ = (h : ℝ) * ((μ : ℝ)/d) - (h : ℝ)*M₀/d := by ring
      _ = _ := by rw [harg']; ring
  have htemp := hP d N H μ M₀ M (Nat.mul_pos (Nat.mul_pos hq hr) hs) hM₀ hM hN
  simpa only [hph, mul_assoc] using htemp

end
end TwinSwitch.Disp

end PartDispPoisson

end PsLibTDispPoissonScope

section PsLibTDispS3Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS3
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators SwitchSqrt
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- A pair of switched progression conditions with the smooth weight in the long variable. -/
def jointCount (N M : ℕ) (q r s i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 N).filter (fun m : ℕ =>
    (m*i) ≡ 2 [MOD q*r] ∧ (m*j) ≡ 2 [MOD q*s]), bumpC ((m : ℝ)/M)

lemma coprime_left_of_mul_modEq_two {m n q : ℕ} (hq : 0 < q) (hodd : Odd q)
    (h : m*n ≡ 2 [MOD q]) : Nat.Coprime m q := by
  let : NeZero q := ⟨hq.ne'⟩
  have h₂ : IsUnit ((2 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr hodd)
  have he : ((m*n : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul] at he
  exact (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left (he.symm ▸ h₂))

lemma short_congruence_of_joint {m q r s i j : ℕ} (hq : 0 < q) (hqodd : Odd q)
    (h₁ : m*i ≡ 2 [MOD q*r]) (h₂ : m*j ≡ 2 [MOD q*s]) : i ≡ j [MOD q] := by
  have h₁q := h₁.of_dvd (dvd_mul_right q r)
  have h₂q := h₂.of_dvd (dvd_mul_right q s)
  exact Nat.ModEq.cancel_left_of_coprime (coprime_left_of_mul_modEq_two hq hqodd h₁q).symm.gcd_eq_one
    (h₁q.trans h₂q.symm)

lemma jointCount_eq_zero_of_ne {N M q r s i j : ℕ} (hq : 0 < q) (hqodd : Odd q)
    (hij : ¬ i ≡ j [MOD q]) : jointCount N M q r s i j = 0 := by
  unfold jointCount
  rw [show (Icc 1 N).filter (fun m : ℕ => (m*i) ≡ 2 [MOD q*r] ∧ (m*j) ≡ 2 [MOD q*s]) = ∅ by
    apply Finset.filter_eq_empty_iff.mpr
    intro m _ hm
    exact hij (short_congruence_of_joint hq hqodd hm.1 hm.2), Finset.sum_empty]

lemma countRow_indicator (I : Finset ℕ) (d m : ℕ) :
    countRow I d m = ∑ n ∈ I, if m*n ≡ 2 [MOD d] then (1 : ℂ) else 0 := by
  unfold countRow
  exact card_eq_sum_indicators I _

lemma conj_countRow (I : Finset ℕ) (d m : ℕ) :
    (starRingEnd ℂ) (countRow I d m) = countRow I d m := by
  simp [countRow]

lemma jointCount_eq_product_count (I : Finset ℕ) (q r s N M : ℕ) :
    (∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) * countRow I (q*r) m * countRow I (q*s) m) =
      ∑ i ∈ I, ∑ j ∈ I, jointCount N M q r s i j := by
  classical
  simp only [countRow_indicator, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold jointCount
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h₁ : m*j ≡ 2 [MOD q*r] <;> by_cases h₂ : m*i ≡ 2 [MOD q*s] <;> simp [h₁,h₂]

lemma sum_s3_expand (I T : Finset ℕ) (β : ℕ → ℂ) (q N M : ℕ) :
    (∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) *
        ((∑ r ∈ T, β r * countRow I (q*r) m) *
          (starRingEnd ℂ) (∑ s ∈ T, β s * countRow I (q*s) m))) =
      ∑ r ∈ T, ∑ s ∈ T, (β r * (starRingEnd ℂ) (β s)) *
        ∑ i ∈ I, ∑ j ∈ I, jointCount N M q r s i j := by
  classical
  simp_rw [lin_comb_expand, conj_countRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc _ = (β r * (starRingEnd ℂ) (β s)) *
      ∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) * countRow I (q*r) m * countRow I (q*s) m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by rw [jointCount_eq_product_count]; simp only [Finset.mul_sum]

/-- The common local density of the three zero frequencies for coprime secondary moduli. -/
lemma totient_shared_factor {q r s : ℕ} (hq : 0 < q) (hrs : Nat.Coprime r s) :
    q.totient * (q*r*s).totient = (q*r).totient * (q*s).totient := by
  have hφ := Nat.totient_gcd_mul_totient_mul (q*r) (q*s)
  have hg : (q*r).gcd (q*s) = q := by rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one]
  have hm : (q*r)*(q*s) = q*(q*r*s) := by ring
  rw [hg, hm, Nat.totient_mul_of_dvd (show q ∣ q*r*s from ⟨r*s, by ring⟩)] at hφ
  apply Nat.eq_of_mul_eq_mul_left hq
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hφ

end
end TwinSwitch.Disp

end PsLibTDispS3Scope

section PsLibTDispSmoothPeriodicScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmoothPeriodic
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispSmoothMean

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

open SwitchSqrt

noncomputable section

lemma card_shifted_progression_le_three (S : Finset ℕ) (a d : ℕ) (μ : ℤ) (hd : 0 < d)
    (hS : ∀ m ∈ S, a ≤ m ∧ m - a < 3 * d ∧ (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) :
    S.card ≤ 3 := by
  have h := card_le_card_of_injOn (s := S) (t := range 3) (fun m => (m - a) / d) ?_ ?_
  · simpa using h
  · intro m hm
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (hS m hm).2.1)
  · intro m hm n hn hq
    obtain ⟨ham, _, hmμ⟩ := hS m hm
    obtain ⟨han, _, hnμ⟩ := hS n hn
    have hmod : m ≡ n [MOD d] := Int.natCast_modEq_iff.mp (hmμ.trans hnμ.symm)
    have hsub := Nat.ModEq.sub ham han hmod (Nat.ModEq.refl a)
    have hrem : (m - a) % d = (n - a) % d := hsub
    have hdiv₁ := Nat.div_add_mod (m - a) d
    have hdiv₂ := Nat.div_add_mod (n - a) d
    change (m - a) / d = (n - a) / d at hq
    rw [hq, hrem, hdiv₂] at hdiv₁
    omega

/-- Replacing a smooth progression count by its zero-frequency term costs a
uniform constant, for every positive modulus. -/
theorem finite_bump_progression_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d N M : ℕ) (μ : ℤ) (M₀ : ℝ), 1 ≤ d → 1 ≤ M → 0 ≤ M₀ →
        M₀ + 3 * (M : ℝ) ≤ N →
        ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
            bumpC (((m : ℝ) - M₀) / M)) -
          ((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hC, hPoisson⟩ := finite_poisson_bump 0
  refine ⟨max C 5, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro d N M μ M₀ hd hM hM₀ hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hsmall : d ≤ M
  · have hh := hPoisson d N 0 μ M₀ (M : ℝ) hd hM₀ hMR hN
    norm_num [eC_zero] at hh
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    refine hh.trans ?_
    calc
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hMR).mpr (by exact_mod_cast hsmall)) hC.le
      _ ≤ _ := by simpa only [mul_one] using le_max_left C (5 : ℝ)
  · let a : ℕ := ⌈M₀⌉₊
    let R := (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)])
    let S := R.filter (fun m : ℕ => bumpC (((m : ℝ) - M₀) / M) ≠ 0)
    have hS : ∀ m ∈ S, a ≤ m ∧ m - a < 3 * d ∧ (m : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
      intro m hm
      obtain ⟨hmR, hmnon⟩ := mem_filter.mp hm
      have hleft : 1 / 2 < ((m : ℝ) - M₀) / M := by
        by_contra! h
        exact hmnon (by simp [bumpC, bumpFun_eq_zero_of_le h])
      have hright : ((m : ℝ) - M₀) / M < 5 / 2 := by
        by_contra! h
        exact hmnon (by simp [bumpC, bumpFun_eq_zero_of_ge h])
      have ham : a ≤ m := by
        exact Nat.ceil_le.mpr (by have := (lt_div_iff₀ hMR).mp hleft; linarith)
      have hma : (m : ℝ) - a < 3 * (d : ℝ) := by
        have hdM : (M : ℝ) < d := by exact_mod_cast (lt_of_not_ge hsmall)
        have haR : M₀ ≤ (a : ℝ) := Nat.le_ceil _
        have := (div_lt_iff₀ hMR).mp hright
        linarith
      refine ⟨ham, ?_, (mem_filter.mp hmR).2⟩
      exact_mod_cast (by rw [Nat.cast_sub ham, Nat.cast_mul, Nat.cast_ofNat]; exact hma :
        ((m - a : ℕ) : ℝ) < ((3 * d : ℕ) : ℝ))
    have hcard : S.card ≤ 3 := card_shifted_progression_le_three S a d μ hd hS
    have hsum : (∑ m ∈ R, bumpC (((m : ℝ) - M₀) / M)) =
        ∑ m ∈ S, bumpC (((m : ℝ) - M₀) / M) := by
      rw [show S = R.filter _ from rfl, sum_filter (s := R)]
      apply sum_congr rfl
      intro m _
      split_ifs with h
      · rfl
      · exact not_not.mp h
    have hsumNorm : ‖∑ m ∈ R, bumpC (((m : ℝ) - M₀) / M)‖ ≤ 3 := by
      rw [hsum]
      calc
        _ ≤ ∑ m ∈ S, ‖bumpC (((m : ℝ) - M₀) / M)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro m _
          rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
          exact bumpFun_le_one _
        _ ≤ 3 := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    have hmainNorm : ‖((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ 2 := by
      obtain ⟨c, hc₁, hc₂, hc⟩ := bumpHat_zero_real
      have hratio : (M : ℝ) / d ≤ 1 := (div_le_one hdR).mpr (by
        exact_mod_cast (lt_of_not_ge hsmall).le)
      rw [norm_mul, hc, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith : 0 ≤ c)]
      exact (mul_le_mul hratio hc₂ (by linarith) zero_le_one).trans_eq (one_mul _)
    exact (norm_sub_le _ _).trans ((add_le_add hsumNorm hmainNorm).trans ((show (3 : ℝ) + 2 ≤ 5 by norm_num).trans (le_max_right C 5)))

theorem finite_bump_unshifted_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d M : ℕ) (μ : ℤ), 1 ≤ d → 1 ≤ M →
        ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
            bumpC ((m : ℝ) / M)) - ((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := finite_bump_progression_mean
  refine ⟨C, hC, ?_⟩
  intro d M μ hd hM
  have hb := h d (3 * M) M μ 0 hd hM le_rfl (by push_cast; ring_nf; exact le_rfl)
  simpa only [sub_zero] using hb

end

end TwinSwitch.Disp

end PartDispSmoothMean

section PartDispSmoothPeriodic

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

open SwitchSqrt

noncomputable section

lemma sum_multiples_periodic (S : Finset ℕ) (B A : ℕ → ℂ) (e f : ℕ)
    (he : 0 < e) (hf : 0 < f) :
    (∑ m ∈ S.filter (fun m => e ∣ m), B m * A (m % f)) =
      ∑ a ∈ range f, A ((e * a) % f) *
        ∑ m ∈ S.filter (fun m => m ≡ e * a [MOD e * f]), B m := by
  let T := S.filter (fun m => e ∣ m)
  let q (m : ℕ) := m / e % f
  have hm : ∀ m ∈ T, q m ∈ range f := by
    intro m _
    exact mem_range.mpr (Nat.mod_lt _ hf)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro a ha
  have haf := mem_range.mp ha
  have hset : T.filter (fun m => q m = a) =
      S.filter (fun m => m ≡ e * a [MOD e * f]) := by
    ext m
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨hmS, ⟨k, rfl⟩⟩, hquot⟩
      have hq' : k % f = a := by simpa [q, Nat.mul_div_cancel_left _ he] using hquot
      have hmod : k ≡ a [MOD f] := hq'.trans (Nat.mod_eq_of_lt haf).symm
      exact ⟨hmS, hmod.mul_left' e⟩
    · rintro ⟨hmS, hm⟩
      have hed : e ∣ m := (hm.dvd_iff (dvd_mul_right e f)).mpr (dvd_mul_right e a)
      obtain ⟨k, rfl⟩ := hed
      refine ⟨⟨hmS, dvd_mul_right e k⟩, ?_⟩
      have hm' := Nat.ModEq.mul_left_cancel' he.ne' hm
      change k % f = a % f at hm'
      have hq' : k % f = a := Eq.trans hm' (Nat.mod_eq_of_lt haf)
      simpa [q, Nat.mul_div_cancel_left _ he] using hq'
  rw [hset, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hmod := (mem_filter.mp hm).2.of_dvd (dvd_mul_left f e)
  change m % f = (e * a) % f at hmod
  rw [hmod, mul_comm]

lemma sum_coprime_mobius (S : Finset ℕ) (w : ℕ) (hw : 1 ≤ w) (B : ℕ → ℂ) :
    (∑ m ∈ S.filter (fun m => Nat.Coprime m w), B m) =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ S.filter (fun m => e ∣ m), B m := by
  calc
    _ = ∑ m ∈ S, B m *
        ∑ e ∈ w.divisors, if e ∣ m then (ArithmeticFunction.moebius e : ℂ) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      rw [WeakChen17693.sum_moebius_divisors_gcd_eq hw]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      split_ifs <;> ring

lemma card_range_modEq_of_dvd {N d : ℕ} (hd : 0 < d) (h : d ∣ N) (a : ℕ) :
    ((range N).filter (fun m => m ≡ a [MOD d])).card = N / d := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a,
    Nat.mod_eq_zero_of_dvd h]
  simp

/-- The arithmetic average obtained by Möbius inversion of a periodic weight
on the integers coprime to a fixed modulus. -/
def coprimePeriodicMean (w f : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
    (((e * f : ℕ) : ℂ)⁻¹ * ∑ a ∈ range f, A ((e * a) % f))

/-- Smooth averaging of a periodic weight over the units has error bounded by
the period times the number of divisors of the coprimality modulus. -/
theorem norm_bump_coprime_periodic_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w f N M : ℕ) (M₀ K : ℝ) (A : ℕ → ℂ),
        1 ≤ w → 1 ≤ f → 1 ≤ M → 0 ≤ M₀ → M₀ + 3 * (M : ℝ) ≤ N →
        0 ≤ K → (∀ a < f, ‖A a‖ ≤ K) →
        ‖(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w),
          bumpC (((m : ℝ) - M₀) / M) * A (m % f)) -
          (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A‖ ≤
          C * K * (f : ℝ) * w.divisors.card := by
  obtain ⟨C, hC, hmean⟩ := finite_bump_progression_mean
  refine ⟨C, hC, ?_⟩
  intro w f N M M₀ K A hw hf hM hM₀ hN hK hA
  let B (m : ℕ) := bumpC (((m : ℝ) - M₀) / M)
  let P (e a : ℕ) :=
    ∑ m ∈ (Icc 1 N).filter (fun m => m ≡ e * a [MOD e * f]), B m
  let G (e : ℕ) := ((M / ((e * f : ℕ) : ℝ) : ℝ) : ℂ) * bumpHat 0
  have hsplit : (∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ (Icc 1 N).filter (fun m => e ∣ m), B m * A (m % f) := by
    exact sum_coprime_mobius _ _ hw _
  have hcoeff (e : ℕ) (he : e ∈ w.divisors) : 0 < e :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hw
  have hRewrite : (∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) -
        (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ a ∈ range f, A ((e * a) % f) * (P e a - G e) := by
    rw [hsplit, coprimePeriodicMean, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [sum_multiples_periodic _ B A e f (hcoeff e he) hf]
    have hmain : (M : ℂ) * bumpHat 0 *
        ((ArithmeticFunction.moebius e : ℂ) * (((e * f : ℕ) : ℂ)⁻¹ *
          ∑ a ∈ range f, A ((e * a) % f))) =
        (ArithmeticFunction.moebius e : ℂ) * ∑ a ∈ range f, A ((e * a) % f) * G e := by
      rw [← sum_mul]
      unfold G
      push_cast
      ring
    rw [hmain, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    unfold P
    ring
  change ‖(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) -
    (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A‖ ≤ _
  rw [hRewrite]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ w.divisors, (f : ℝ) * (K * C) := by
      apply sum_le_sum
      intro e he
      have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := e)
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast h
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖∑ a ∈ range f, A ((e * a) % f) * (P e a - G e)‖ :=
          mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        _ ≤ 1 * ∑ a ∈ range f, K * C := by
          apply mul_le_mul_of_nonneg_left _ zero_le_one
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [norm_mul]
          have hPoiss := hmean (e * f) N M ((e * a : ℕ) : ℤ) M₀ (Nat.mul_pos (hcoeff e he) hf) hM hM₀ hN
          have hP : ‖P e a - G e‖ ≤ C := by
            simpa only [P, G, Int.natCast_modEq_iff] using hPoiss
          exact mul_le_mul (hA _ (Nat.mod_lt _ hf)) hP (norm_nonneg _) hK
        _ = _ := by simp
    _ = _ := by simp; ring


/-- When the period divides the coprimality modulus, the explicit Möbius
mean is the ordinary average of the weight on the unit residues. -/
theorem coprimePeriodicMean_eq_units (w f : ℕ) (hw : 0 < w) (hf : 0 < f)
    (hfw : f ∣ w) (A : ℕ → ℂ) :
    coprimePeriodicMean w f A =
      (w : ℂ)⁻¹ * ∑ a ∈ (range w).filter (fun a => Nat.Coprime a w), A (a % f) := by
  let N := w * f
  let S := (range N).filter (fun m => Nat.Coprime m w)
  have hsum : (∑ m ∈ S, A (m % f)) = (N : ℂ) * coprimePeriodicMean w f A := by
    rw [show S = _ from rfl, sum_coprime_mobius _ _ hw, coprimePeriodicMean, mul_sum]
    apply sum_congr rfl
    intro e he
    have hew := Nat.dvd_of_mem_divisors he
    have he0 := Nat.pos_of_dvd_of_pos hew hw
    have hef : e * f ∣ N := Nat.mul_dvd_mul_right hew f
    have h := sum_multiples_periodic (range N) (fun _ => (1 : ℂ)) A e f he0 hf
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    simp_rw [card_range_modEq_of_dvd (Nat.mul_pos he0 hf) hef]
    rw [← sum_mul]
    rw [Nat.cast_div_charZero hef]
    ring
  let A' (a : ℕ) := if Nat.Coprime a w then A (a % f) else 0
  have hsum' : (∑ m ∈ S, A (m % f)) =
      (f : ℂ) * ∑ a ∈ (range w).filter (fun a => Nat.Coprime a w), A (a % f) := by
    have hLift : (∑ m ∈ S, A (m % f)) = ∑ m ∈ range N, A' (m % w) := by
      unfold S A'
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      simp only [ZMod.coprime_mod_iff_coprime, Nat.mod_mod_of_dvd m hfw]
    rw [hLift]
    have hz := sum_multiples_periodic (range N) (fun _ => (1 : ℂ)) A' 1 w (by decide) hw
    simp only [Nat.one_dvd, filter_true, one_mul, sum_const, nsmul_eq_mul, mul_one] at hz
    rw [hz]
    have hc (a : ℕ) : ((range N).filter (fun m => m ≡ a [MOD w])).card = f := by
      rw [card_range_modEq_of_dvd hw (dvd_mul_right w f : w ∣ N)]
      exact Nat.mul_div_cancel_left f hw
    simp_rw [hc]
    rw [← sum_mul, mul_comm]
    congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    rw [Nat.mod_eq_of_lt (mem_range.mp ha)]
  have hfC : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have heq := hsum.symm.trans hsum'
  unfold N at heq
  push_cast at heq
  apply (mul_left_cancel₀ hfC)
  calc
    _ = (w : ℂ)⁻¹ * (((w : ℂ) * f) * coprimePeriodicMean w f A) := by field_simp [hwC]
    _ = _ := by rw [heq]; ring

end

end TwinSwitch.Disp

end PartDispSmoothPeriodic

end PsLibTDispSmoothPeriodicScope
