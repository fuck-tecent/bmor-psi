import Mathlib
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedCore
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.IncompleteKloosterman
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


open TwinSwitch.Disp

section ReboundDispConductors

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
section PartDispRows

open Finset BigOperators Filter
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def countRow (S : Finset ℕ) (d m : ℕ) : ℂ :=
  ((S.filter (fun n => (m * n) % d = 2 % d)).card : ℂ)

 
def charRow (S : Finset ℕ) (d m : ℕ) [NeZero d] (P : ℕ → Prop) : ℂ :=
  (1 / (d.totient : ℂ)) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P χ.conductor),
      χ ((2 : ZMod d)⁻¹) * χ (m : ZMod d) * ∑ n ∈ S, χ (n : ZMod d)

 
def lowRow (S : Finset ℕ) (L d m : ℕ) [NeZero d] : ℂ :=
  charRow S d m (· ≤ L)

 
def highRow (S : Finset ℕ) (L d m : ℕ) [NeZero d] : ℂ :=
  countRow S d m - lowRow S L d m

 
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
end TwinSwitch.RChenDisp

end PartDispRows

section PartDispProjector

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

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
end TwinSwitch.RChenDisp

end PartDispProjector

section PartDispConductors

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def induced (f d : ℕ) (χ : DirichletCharacter ℂ f) : DirichletCharacter ℂ d :=
  if h : f ∣ d then DirichletCharacter.changeLevel h χ else 1

 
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

 
def discPrimeRect (I J : Finset ℕ) (d : ℕ) : ℝ :=
  (((I ×ˢ J).filter (fun x => (x.1 * x.2) % d = 2 % d)).card : ℝ) -
    (((I ×ˢ J).filter (fun x => Nat.Coprime (x.1 * x.2) d)).card : ℝ) / (d.totient : ℝ)

 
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
end TwinSwitch.RChenDisp

end PartDispConductors

section PartDispFinite

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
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
end TwinSwitch.RChenDisp

end PartDispFinite

section PartDispVariance

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def classCount (S : Finset ℕ) {q : ℕ} (b : ZMod q) : ℂ :=
  ((S.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℂ)

 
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
end TwinSwitch.RChenDisp

end PartDispVariance

end ReboundDispConductors

section ReboundDispMeanSquare

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMeanSquare
open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def primEnergy (I : Finset ℕ) (f : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ f,
    if χ.IsPrimitive then ‖∑ n ∈ I, χ (n : ZMod f)‖ ^ 2 else 0

lemma primEnergy_nonneg (I : Finset ℕ) (f : ℕ) : 0 ≤ primEnergy I f := by
  unfold primEnergy
  exact Finset.sum_nonneg fun χ _ => by split_ifs <;> positivity

lemma primEnergy_largeSieve (I : Finset ℕ) {a b : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (F : ℕ) :
    ∑ f ∈ Icc 1 F, primEnergy I f ≤
      (Real.pi * ((b-a : ℕ) : ℝ) + (F : ℝ)^2) * I.card := by
  classical
  let c : ℕ → ℂ := fun n => if n ∈ I then 1 else 0
  have hc (f : ℕ) (χ : DirichletCharacter ℂ f) :
      (∑ n ∈ Ioc a b, c n * χ (n : ZMod f)) = ∑ n ∈ I, χ (n : ZMod f) := by
    simp only [c, ite_mul, zero_mul, one_mul, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hn => ⟨hI hn, hn⟩⟩
  have hcn : (∑ n ∈ Ioc a b, ‖c n‖^2) = (I.card : ℝ) := by
    simp only [c, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, norm_one, one_pow, zero_pow
      (by decide : (2 : ℕ) ≠ 0), ← Finset.sum_filter]
    have hs : (Ioc a b).filter (fun n => n ∈ I) = I := by
      ext n
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hn => ⟨hI hn, hn⟩⟩
    rw [hs]
    simp
  simpa only [primEnergy, hc, hcn] using SwitchSqrt.rChen_mult_large_sieve_Ioc F a b hab c

 
lemma sum_inv_totient_multiples {f D : ℕ} (hf : 1 ≤ f) (hD : 1 ≤ D) :
    (∑ q ∈ (Icc 1 D).filter (fun q => f ∣ q), 1 / (q.totient : ℝ)) ≤
      (1 / (f.totient : ℝ)) * ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) := by
  classical
  let S := (Icc 1 D).filter (fun q => f ∣ q)
  have hp (q : ℕ) (hq : q ∈ S) : q = f*(q/f) :=
    (Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2).symm
  have hmaps : ∀ q ∈ S, q/f ∈ Icc 1 D := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hfq : f ≤ q := Nat.le_of_dvd hqI.1 (Finset.mem_filter.mp hq).2
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hfq hf, (Nat.div_le_self _ _).trans hqI.2⟩
  change (∑ q ∈ S, _) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (1 / (f.totient : ℝ)) * (1 / ((q/f).totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hprod : (f.totient : ℝ) * ((q/f).totient : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast (show f.totient * (q/f).totient ≤ q.totient from
          (Nat.totient_super_multiplicative f (q/f)).trans_eq (congrArg Nat.totient (hp q hq).symm))
      have hp0 : (0 : ℝ) < (f.totient : ℝ) * ((q/f).totient : ℝ) := by
        have hf0 : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
        have hq0 : (0 : ℝ) < ((q/f).totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp (hmaps q hq)).1
        positivity
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hp0 hprod
    _ ≤ (1 / (f.totient : ℝ)) * ∑ q ∈ Icc 1 D, 1 / (q.totient : ℝ) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum_of_injOn (fun q => q/f) ?_ ?_ (fun _ _ => le_rfl) ?_
      · intro p hp' q hq he
        change p/f = q/f at he
        exact (hp p hp').trans ((congrArg (fun z : ℕ => f*z) he).trans (hp q hq).symm)
      · intro q hq
        obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hq
        exact hmaps p hp'
      · intro q _ _
        positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (SwitchSqrt.rChen_sum_inv_totient_Icc_le D hD) (by positivity)

 
def highVariance (I : Finset ℕ) (L d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    ∑ b : ZMod d, ‖classPartial I (L < ·) b‖ ^ 2

lemma highVariance_primitive (I : Finset ℕ) {d L : ℕ} (hd : 1 ≤ d)
    (hI : ∀ n ∈ I, Nat.Prime n ∧ d < n) :
    highVariance I L d = (1 / (d.totient : ℝ)) *
      ∑ f ∈ d.divisors.filter (L < ·), primEnergy I f := by
  classical
  have hd0 : d ≠ 0 := by omega
  let : NeZero d := ⟨hd0⟩
  rw [highVariance, dite_eq_right hd0, highClass_variance, sum_by_conductor]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  have hfd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
  unfold primEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs with hp
  · rw [induced, dite_eq_left hfd]
    congr 2
    exact Finset.sum_congr rfl fun n hn => changeLevel_apply_nat hfd χ
      ((hI n hn).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (hI n hn).2))
  · rfl

lemma highVariance_mean_le (I : Finset ℕ) {L D : ℕ} (hD : 1 ≤ D)
    (hI : ∀ n ∈ I, Nat.Prime n ∧ D < n) :
    (∑ d ∈ Icc 1 D, highVariance I L d) ≤
      ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) *
        ∑ f ∈ Ioc L D, (1 / (f.totient : ℝ)) * primEnergy I f := by
  classical
  have hg (d : ℕ) (hd : d ∈ Icc 1 D) : highVariance I L d =
      ∑ f ∈ (Ioc L D).filter (fun f => f ∣ d), (1 / (d.totient : ℝ)) * primEnergy I f := by
    obtain ⟨hd1,hdD⟩ := Finset.mem_Icc.mp hd
    rw [highVariance_primitive I hd1 (fun n hn => ⟨(hI n hn).1, hdD.trans_lt (hI n hn).2⟩), Finset.mul_sum]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext f
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hfd, _⟩, hLf⟩
      exact ⟨⟨hLf, (Nat.le_of_dvd hd1 hfd).trans hdD⟩, hfd⟩
    · rintro ⟨⟨hLf, _⟩, hfd⟩
      exact ⟨⟨hfd, by omega⟩, hLf⟩
  rw [Finset.sum_congr rfl hg]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hf1 : 1 ≤ f := by have := (Finset.mem_Ioc.mp hf).1; omega
  calc
    _ = (∑ d ∈ (Icc 1 D).filter (fun d => f ∣ d), (1 / (d.totient : ℝ))) * primEnergy I f := by
      rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ((1 / (f.totient : ℝ)) * ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1))) * primEnergy I f :=
      mul_le_mul_of_nonneg_right (sum_inv_totient_multiples hf1 hD) (primEnergy_nonneg I f)
    _ = _ := by ring

lemma primEnergy_tail (I : Finset ℕ) {a b L D : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (hL : 1 ≤ L) (hD : L ≤ D) :
    (∑ f ∈ Ioc L D, (1 / (f.totient : ℝ)) * primEnergy I f) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) * (2*Real.log (D : ℝ)+1) * (I.card : ℝ) *
        (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
  classical
  let C : ℝ := 2*Real.log (D : ℝ)+1
  let g (f : ℕ) : ℝ := if f ≤ D then (1 / (f.totient : ℝ)) * primEnergy I f else 0
  have hg (f : ℕ) : 0 ≤ g f := by unfold g; split_ifs; exact mul_nonneg (by positivity) (primEnergy_nonneg I f); rfl
  have hD1 : 1 ≤ D := hL.trans hD
  have hC0 : 0 ≤ C := by
    have hh : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    dsimp [C]; positivity
  have hblock (F : ℕ) (hF : L ≤ F) : (∑ f ∈ Ioc F (2*F), g f) ≤
      C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
    by_cases hFD : F ≤ D
    · have hpos : (0 : ℝ) < F := by exact_mod_cast hL.trans hF
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have hbound (f : ℕ) (hf : f ∈ Ioc F (2*F)) : g f ≤ (C / F) * primEnergy I f := by
        unfold g
        split_ifs with hfd
        · have hfp : (0 : ℝ) < f := by exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hf).1)
          have hf_nat : 1 ≤ f := by have := (Finset.mem_Ioc.mp hf).1; omega
          have hh := SwitchSqrt.div_totient_le_two_log_add_one f hf_nat
          have hlog := Real.log_le_log hfp (show (f : ℝ) ≤ D by exact_mod_cast hfd)
          have ht : (f : ℝ) / (f.totient : ℝ) ≤ C := by dsimp [C]; linarith
          apply mul_le_mul_of_nonneg_right _ (primEnergy_nonneg I f)
          calc (1 : ℝ) / (f.totient : ℝ) = ((f : ℝ) / f.totient) / (f : ℝ) := by field_simp [hfp.ne']
            _ ≤ C / (f : ℝ) := div_le_div_of_nonneg_right ht hfp.le
            _ ≤ C / (F : ℝ) := div_le_div_of_nonneg_left hC0 hpos
              (by exact_mod_cast (Finset.mem_Ioc.mp hf).1.le)
        · exact mul_nonneg (by positivity) (primEnergy_nonneg I f)
      have hsubset : Ioc F (2*F) ⊆ Icc 1 (2*F) := by
        intro n hn
        have hh := Finset.mem_Ioc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
      calc
        _ ≤ ∑ f ∈ Ioc F (2*F), (C / F) * primEnergy I f := Finset.sum_le_sum hbound
        _ ≤ (C / F) * ∑ f ∈ Icc 1 (2*F), primEnergy I f := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun f _ _ => primEnergy_nonneg I f)) (by positivity)
        _ ≤ (C / F) * ((Real.pi * ((b-a : ℕ) : ℝ) + ((2*F : ℕ) : ℝ)^2) * I.card) :=
          mul_le_mul_of_nonneg_left (primEnergy_largeSieve I hab hI (2*F)) (by positivity)
        _ = C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / F + 4*(F : ℝ)) := by
          push_cast
          field_simp [hpos.ne']
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact div_le_div_of_nonneg_left (by positivity) hLpos (by exact_mod_cast hF)
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hFD) (by norm_num)
    · have hz (f : ℕ) (hf : f ∈ Ioc F (2*F)) : g f = 0 := by
        have hh := (Finset.mem_Ioc.mp hf).1
        simp [g, show ¬ f ≤ D by omega]
      rw [Finset.sum_eq_zero hz]
      positivity
  have hh (f : ℕ) (hf : f ∈ Ioc L D) : (1 / (f.totient : ℝ)) * primEnergy I f = g f := by
    simp [g, (Finset.mem_Ioc.mp hf).2]
  rw [Finset.sum_congr rfl hh]
  refine (SwitchSqrt.rChen_sum_Ioc_le_dyadic L D hL hD g hg).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 D + 1),
        C * (I.card : ℝ) * (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      apply hblock
      calc L = 1 * L := by simp
        _ ≤ 2 ^ j * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) _))
    _ = _ := by simp [C]; ring

 
lemma highVariance_mean_bound (I : Finset ℕ) {a b L D : ℕ} (hab : a ≤ b)
    (hI : I ⊆ Ioc a b) (hI' : ∀ n ∈ I, Nat.Prime n ∧ D < n)
    (hL : 1 ≤ L) (hD : L ≤ D) :
    (∑ d ∈ Icc 1 D, highVariance I L d) ≤
      ((2*Real.log (D : ℝ)+1)*(Real.log (D : ℝ)+1)) *
        (((Nat.log 2 D + 1 : ℕ) : ℝ) * (2*Real.log (D : ℝ)+1) * (I.card : ℝ) *
          (Real.pi * ((b-a : ℕ) : ℝ) / L + 4*(D : ℝ))) := by
  refine (highVariance_mean_le I (hL.trans hD) hI').trans ?_
  apply mul_le_mul_of_nonneg_left (primEnergy_tail I hab hI hL hD)
  have hD1 : 1 ≤ D := hL.trans hD
  have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
  positivity

end
end TwinSwitch.RChenDisp

end ReboundDispMeanSquare

section ReboundDispSmall

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmall
section PartDispLowSW

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

def lowRect (I J : Finset ℕ) (d L : ℕ) : ℂ :=
  if hd : d = 0 then 0
  else
    letI : NeZero d := ⟨hd⟩
    ∑ m ∈ J, charRow I d m (fun f => 1 < f ∧ f ≤ L)

lemma lowRect_eq (I J : Finset ℕ) (d L : ℕ) [NeZero d] :
    lowRect I J d L = ∑ m ∈ J, charRow I d m (fun f => 1 < f ∧ f ≤ L) := by
  simp [lowRect, NeZero.ne d]

 
theorem norm_sum_induced_le {f d : ℕ} (hfd : f ∣ d) (χ : DirichletCharacter ℂ f)
    (J : Finset ℕ) (Msw : ℝ) (hJ : ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖∑ m ∈ J, induced f d χ (m : ZMod d)‖ ≤ Msw + 1 := by
  have hdiff (m : ℕ) : induced f d χ (m : ZMod d) - χ (m : ZMod f) =
      if ¬ Nat.Coprime m d then -χ (m : ZMod f) else 0 := by
    unfold induced
    rw [dite_eq_left hfd]
    by_cases h : Nat.Coprime m d
    · simp [h, changeLevel_apply_nat hfd χ h]
    · rw [ite_eq_left h, MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu))]
      exact zero_sub _
  have hE : ‖(∑ m ∈ J, induced f d χ (m : ZMod d)) - (∑ m ∈ J, χ (m : ZMod f))‖ ≤ 1 := by
    rw [← sum_sub_distrib, sum_congr rfl (fun x _ => hdiff x), ← sum_filter]
    calc
      _ ≤ ∑ m ∈ J.filter (fun m => ¬ Nat.Coprime m d), ‖-χ (m : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ J.filter (fun m => ¬ Nat.Coprime m d), (1 : ℝ) := by
        apply sum_le_sum
        intro m _
        simpa only [norm_neg] using χ.norm_le_one (m : ZMod f)
      _ ≤ 1 := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hJ
  calc
    _ = ‖(∑ m ∈ J, χ (m : ZMod f)) +
        ((∑ m ∈ J, induced f d χ (m : ZMod d)) - (∑ m ∈ J, χ (m : ZMod f)))‖ := by
      rw [add_comm, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hSW hE)

 
theorem norm_lowRect_le (I J : Finset ℕ) (d L : ℕ) [NeZero d] (Msw : ℝ)
    (hM : 0 ≤ Msw) (hJ : ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ∀ f, 1 < f → f ≤ L → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖lowRect I J d L‖ ≤ ((I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1)) / d.totient := by
  classical
  let A := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor ∧ χ.conductor ≤ L)
  let F (χ : DirichletCharacter ℂ d) :=
    χ ((2 : ZMod d)⁻¹) * (∑ n ∈ I, χ (n : ZMod d)) * (∑ m ∈ J, χ (m : ZMod d))
  have hex : lowRect I J d L = (1 / (d.totient : ℂ)) * ∑ χ ∈ A, F χ := by
    rw [lowRect_eq]
    unfold charRow
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr ?_ ?_
    · ext χ
      simp [A]
    · intro χ _
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
  rw [hex, norm_mul, show ‖(1 : ℂ) / d.totient‖ = 1 / (d.totient : ℝ) by simp]
  have hnorm : ∀ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
      ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖F (induced f d χ)‖ ≤ (I.card : ℝ) * (Msw + 1) := by
    intro f hf χ hχ
    obtain ⟨hfd, hf1, hfL⟩ := mem_filter.mp hf
    have hchar := mem_filter.mp hχ |>.2
    have hb := norm_sum_induced_le (Nat.dvd_of_mem_divisors hfd) χ J Msw hJ (hSW f hf1 hfL χ hchar)
    have hn : ‖∑ n ∈ I, (induced f d χ) (n : ZMod d)‖ ≤ I.card := by
      calc
        _ ≤ ∑ n ∈ I, ‖(induced f d χ) (n : ZMod d)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ I, (1 : ℝ) := sum_le_sum fun n _ => (induced f d χ).norm_le_one (n : ZMod d)
        _ = (I.card : ℝ) := by simp
    unfold F
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (1 * (I.card : ℝ)) * (Msw + 1) :=
        mul_le_mul (mul_le_mul ((induced f d χ).norm_le_one _) hn (norm_nonneg _) zero_le_one)
          hb (norm_nonneg _) (by positivity)
      _ = _ := by rw [one_mul]
  have hsum : ‖∑ χ ∈ A, F χ‖ ≤ ((I.card : ℝ) * (Msw + 1)) * (L : ℝ) ^ 2 := by
    unfold A
    rw [sum_by_conductor (d := d) (fun f : ℕ => 1 < f ∧ f ≤ L) F]
    calc
      _ ≤ ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖F (induced f d χ)‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
          (f : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum
        intro f hf
        let : NeZero f := ⟨by have := (mem_filter.mp hf).2.1; omega⟩
        let S := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
        calc
          _ ≤ ∑ _χ ∈ S, ((I.card : ℝ) * (Msw + 1)) := sum_le_sum (hnorm f hf)
          _ = (S.card : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : S.card ≤ f.totient := by
              calc
                S.card ≤ (univ : Finset (DirichletCharacter ℂ f)).card := card_filter_le _ _
                _ = f.totient := by
                  rw [card_univ, ← Nat.card_eq_fintype_card]
                  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
            exact_mod_cast hcard.trans f.totient_le
      _ ≤ ∑ f ∈ Icc 1 L, (f : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        intro f hf
        obtain ⟨_, hf1, hfL⟩ := mem_filter.mp hf
        exact mem_Icc.mpr ⟨hf1.le, hfL⟩
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum
        intro f hf
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hf).2) (by positivity)
      _ = _ := by simp [Nat.card_Icc, pow_two, mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

theorem card_prime_nonunit_interval_le_one (a b d : ℕ) (hd : 0 < d)
    (hsize : d < (a + 1) ^ 2) :
    (((Ioc a b).filter Nat.Prime).filter (fun m => ¬ Nat.Coprime m d)).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  obtain ⟨hmI, hmd⟩ := mem_filter.mp hm
  obtain ⟨hnI, hnd⟩ := mem_filter.mp hn
  obtain ⟨hmab, hmp⟩ := mem_filter.mp hmI
  obtain ⟨hnab, hnp⟩ := mem_filter.mp hnI
  by_contra hne
  have hmn : Nat.Coprime m n := (Nat.coprime_primes hmp hnp).mpr hne
  have hmdiv : m ∣ d := by
    by_contra h
    exact hmd (hmp.coprime_iff_not_dvd.mpr h)
  have hndiv : n ∣ d := by
    by_contra h
    exact hnd (hnp.coprime_iff_not_dvd.mpr h)
  have hprod := Nat.le_of_dvd hd (hmn.mul_dvd_of_dvd_of_dvd hmdiv hndiv)
  have hupper : (a + 1) ^ 2 ≤ m * n := by
    rw [pow_two]
    exact Nat.mul_le_mul ((mem_Ioc.mp hmab).1) ((mem_Ioc.mp hnab).1)
  exact (not_le.mpr hsize) (hupper.trans hprod)

theorem norm_lowRect_siegelWalfisz (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∃ Y₀ : ℕ, 0 < C ∧ 16 ≤ Y₀ ∧
      ∀ (I : Finset ℕ) (Y₁ Y₂ d L : ℕ) [NeZero d],
        Y₀ ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
        d < (Y₁ + 1) ^ 2 → (L : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ B →
        ‖lowRect I ((Ioc Y₁ Y₂).filter Nat.Prime) d L‖ ≤
          ((I.card : ℝ) * (L : ℝ) ^ 2 * (C * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ A + 1)) /
            d.totient := by
  obtain ⟨C, Y₀, hC, hY₀, hSW⟩ := SwitchSqrt.rChen_prime_char_sum_sw A B hA hB
  refine ⟨C, Y₀, hC, hY₀, ?_⟩
  intro I Y₁ Y₂ d L _ hy₁ hyle hy₂ hsize hL
  have hlog : 0 ≤ Real.log (Y₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y₂ by omega))
  apply norm_lowRect_le _ _ _ _ _ (by positivity)
    (card_prime_nonunit_interval_le_one Y₁ Y₂ d (NeZero.pos d) hsize)
  intro f hf hfL χ hχ
  let : NeZero f := ⟨by omega⟩
  exact hSW Y₁ Y₂ f χ hy₁ hyle hy₂ hf
    ((by exact_mod_cast hfL : (f : ℝ) ≤ L).trans hL) hχ

 
theorem norm_lowRect_weighted_le (I J D : Finset ℕ) (w : ℕ → ℂ) (B L : ℕ)
    (W Msw : ℝ) (hB : 1 ≤ B) (hW0 : 0 ≤ W) (hM : 0 ≤ Msw)
    (hD : D ⊆ Icc 1 B) (hW : ∀ d ∈ D, ‖w d‖ ≤ W)
    (hJ : ∀ d ∈ D, ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ∀ f, 1 < f → f ≤ L → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖∑ d ∈ D, w d * lowRect I J d L‖ ≤
      W * (I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1) *
        ((2 * Real.log (B : ℝ) + 1) * (Real.log (B : ℝ) + 1)) := by
  let C := (I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hpt (d : ℕ) (hd : d ∈ D) : ‖w d * lowRect I J d L‖ ≤ (W * C) * ((1 : ℝ) / d.totient) := by
    let : NeZero d := ⟨by have := (mem_Icc.mp (hD hd)).1; omega⟩
    rw [norm_mul]
    have hlow := norm_lowRect_le I J d L Msw hM (hJ d hd) hSW
    exact (mul_le_mul (hW d hd) hlow (norm_nonneg _) hW0).trans_eq (by unfold C; ring)
  calc
    _ ≤ ∑ d ∈ D, (W * C) * ((1 : ℝ) / d.totient) :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = W * C * (∑ d ∈ D, (1 : ℝ) / d.totient) := by rw [mul_sum]
    _ ≤ W * C * (∑ d ∈ Icc 1 B, (1 : ℝ) / d.totient) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hD (by intros; positivity))
        (mul_nonneg hW0 hC)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (SwitchSqrt.rChen_sum_inv_totient_Icc_le B hB)
      (mul_nonneg hW0 hC)).trans_eq (by unfold C; ring)

end

end TwinSwitch.RChenDisp

end PartDispLowSW

section PartDispSmall

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

def highRect (I J : Finset ℕ) (d L : ℕ) : ℂ :=
  (discPrimeRect I J d : ℂ) - lowRect I J d L

lemma highRect_eq (I J : Finset ℕ) (d L : ℕ) [NeZero d] (hd : Odd d) (hL : 1 ≤ L) :
    highRect I J d L = ∑ m ∈ J, charRow I d m (fun f => L < f) := by
  rw [highRect, discPrimeRect_eq_char I J hd, lowRect_eq, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold charRow
  rw [← mul_sub]
  congr 1
  simp only [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases hc : χ.conductor ≤ L
  · have hc' : ¬ L < χ.conductor := not_lt.mpr hc
    by_cases hχ : 1 < χ.conductor <;> simp [hc, hc', hχ]
  · have hc' : L < χ.conductor := lt_of_not_ge hc
    have hχ : 1 < χ.conductor := hL.trans_lt hc'
    simp [hc, hc', hχ]

def primitiveBilinear (I J : Finset ℕ) (f : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
    ‖∑ n ∈ I, χ (n : ZMod f)‖ * ‖∑ m ∈ J, χ (m : ZMod f)‖

lemma primitiveBilinear_nonneg (I J : Finset ℕ) (f : ℕ) :
    0 ≤ primitiveBilinear I J f := by
  unfold primitiveBilinear
  exact sum_nonneg fun _ _ => by positivity

theorem norm_highRect_le (I J : Finset ℕ) (d L : ℕ) [NeZero d]
    (hd : Odd d) (hL : 1 ≤ L)
    (hI : ∀ n ∈ I, Nat.Coprime n d) (hJ : ∀ m ∈ J, Nat.Coprime m d) :
    ‖highRect I J d L‖ ≤ (1 / (d.totient : ℝ)) *
      ∑ f ∈ d.divisors.filter (fun f => L < f), primitiveBilinear I J f := by
  rw [highRect_eq I J d L hd hL]
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => L < χ.conductor)
  let F (χ : DirichletCharacter ℂ d) := χ ((2 : ZMod d)⁻¹) *
    (∑ n ∈ I, χ (n : ZMod d)) * (∑ m ∈ J, χ (m : ZMod d))
  have hex : (∑ m ∈ J, charRow I d m (fun f => L < f)) =
      (1 / (d.totient : ℂ)) * ∑ χ ∈ S, F χ := by
    unfold charRow
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr ?_ ?_
    · ext χ
      simp [S]
    · intro χ _
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
  rw [hex, norm_mul, show ‖(1 : ℂ) / d.totient‖ = 1 / (d.totient : ℝ) by simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold S
  rw [sum_by_conductor (d := d) (L < ·) F]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  unfold primitiveBilinear
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  let ψ := induced f d χ
  have hfd := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
  have hψ (a : ℕ) (ha : Nat.Coprime a d) : ψ (a : ZMod d) = χ (a : ZMod f) := by
    dsimp [ψ, induced]
    rw [dite_eq_left hfd]
    exact changeLevel_apply_nat hfd χ ha
  have hi : ∑ n ∈ I, ψ (n : ZMod d) = ∑ n ∈ I, χ (n : ZMod f) :=
    sum_congr rfl fun n hn => hψ n (hI n hn)
  have hj : ∑ m ∈ J, ψ (m : ZMod d) = ∑ m ∈ J, χ (m : ZMod f) :=
    sum_congr rfl fun m hm => hψ m (hJ m hm)
  change ‖ψ ((2 : ZMod d)⁻¹) * (∑ n ∈ I, ψ (n : ZMod d)) * (∑ m ∈ J, ψ (m : ZMod d))‖ ≤ _
  rw [norm_mul, norm_mul, hi, hj]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
    (norm_nonneg _)

def conductorWeight (T : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) : ℝ :=
  ∑ d ∈ T.filter (fun d => f ∣ d), ‖w d‖ / (d.totient : ℝ)

lemma conductorWeight_nonneg (T : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) :
    0 ≤ conductorWeight T w f := by
  unfold conductorWeight
  exact sum_nonneg fun _ _ => by positivity

theorem norm_weighted_highRect_le (I J T : Finset ℕ) (w : ℕ → ℂ) (D L : ℕ) (hL : 1 ≤ L)
    (hT : T ⊆ (Icc 1 D).filter Odd)
    (hI : ∀ d ∈ T, ∀ n ∈ I, Nat.Coprime n d)
    (hJ : ∀ d ∈ T, ∀ m ∈ J, Nat.Coprime m d) :
    ‖∑ d ∈ T, w d * highRect I J d L‖ ≤
      ∑ f ∈ Ioc L D, conductorWeight T w f * primitiveBilinear I J f := by
  have hd (d : ℕ) (hdT : d ∈ T) : ‖w d * highRect I J d L‖ ≤
      (‖w d‖ / d.totient) *
        ∑ f ∈ Ioc L D, if f ∣ d then primitiveBilinear I J f else 0 := by
    obtain ⟨hdI, hodd⟩ := mem_filter.mp (hT hdT)
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
    let : NeZero d := ⟨by omega⟩
    have hs : (Ioc L D).filter (fun f => f ∣ d) = d.divisors.filter (fun f => L < f) := by
      ext f
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hfL, _⟩, hfd⟩
        exact ⟨⟨hfd, by omega⟩, hfL⟩
      · rintro ⟨⟨hfd, _⟩, hfL⟩
        exact ⟨⟨hfL, (Nat.le_of_dvd hd1 hfd).trans hdD⟩, hfd⟩
    rw [← sum_filter, hs, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_highRect_le I J d L hodd hL
      (hI d hdT) (hJ d hdT)) (norm_nonneg _)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hd).trans_eq ?_)
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter, conductorWeight, sum_mul]

 
theorem primitiveBilinear_large_sieve (I J : Finset ℕ) (a b c d F : ℕ)
    (hab : a ≤ b) (hcd : c ≤ d) (hI : I ⊆ Ioc a b) (hJ : J ⊆ Ioc c d) :
    ∑ f ∈ Icc 1 F, primitiveBilinear I J f ≤
      Real.sqrt ((Real.pi * ↑(b - a) + (F : ℝ) ^ 2) * I.card) *
        Real.sqrt ((Real.pi * ↑(d - c) + (F : ℝ) ^ 2) * J.card) := by
  let idx : Finset (Σ f : ℕ, DirichletCharacter ℂ f) :=
    (Icc 1 F).sigma (fun f => univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
  let u (x : Σ f : ℕ, DirichletCharacter ℂ f) :=
    ‖∑ n ∈ I, x.2 (n : ZMod x.1)‖
  let v (x : Σ f : ℕ, DirichletCharacter ℂ f) :=
    ‖∑ n ∈ J, x.2 (n : ZMod x.1)‖
  have hs : (∑ f ∈ Icc 1 F, primitiveBilinear I J f) = ∑ x ∈ idx, u x * v x := by
    rw [sum_sigma]
    rfl
  have hL (S : Finset ℕ) (x y : ℕ) (hxy : x ≤ y) (hS : S ⊆ Ioc x y) :
      (∑ j ∈ idx, ‖∑ n ∈ S, j.2 (n : ZMod j.1)‖ ^ 2) ≤
        (Real.pi * ↑(y - x) + (F : ℝ) ^ 2) * S.card := by
    let coeff (n : ℕ) : ℂ := if n ∈ S then 1 else 0
    have hin (f : ℕ) (χ : DirichletCharacter ℂ f) :
        (∑ n ∈ S, χ (n : ZMod f)) = ∑ n ∈ Ioc x y, coeff n * χ (n : ZMod f) := by
      calc
        _ = ∑ n ∈ (Ioc x y).filter (fun n => n ∈ S), χ (n : ZMod f) := by
          rw [filter_mem_eq_inter, inter_eq_right.mpr hS]
        _ = _ := by
          rw [sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases hn : n ∈ S <;> simp [coeff, hn]
    have hcoeff : ∑ n ∈ Ioc x y, ‖coeff n‖ ^ 2 = (S.card : ℝ) := by
      calc
        _ = ∑ n ∈ Ioc x y, if n ∈ S then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro n _
          by_cases hn : n ∈ S <;> simp [coeff, hn]
        _ = ∑ _n ∈ S, (1 : ℝ) := by rw [← sum_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr hS]
        _ = (S.card : ℝ) := by simp
    have h := SwitchSqrt.rChen_mult_large_sieve_Ioc F x y hxy coeff
    rw [hcoeff] at h
    rw [sum_sigma]
    simp_rw [hin, sum_filter]
    exact h
  rw [hs]
  have hCS : ∑ j ∈ idx, u j * v j ≤ Real.sqrt (∑ j ∈ idx, u j ^ 2) *
      Real.sqrt (∑ j ∈ idx, v j ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq idx u v)
  exact hCS.trans (mul_le_mul
    (Real.sqrt_le_sqrt (hL I a b hab hI)) (Real.sqrt_le_sqrt (hL J c d hcd hJ))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

 
theorem norm_weighted_highRect_dyadic_le
    (I J T : Finset ℕ) (w : ℕ → ℂ) (D L a b c d : ℕ) (U : ℕ → ℝ)
    (hL : 1 ≤ L) (hLD : L ≤ D)
    (hT : T ⊆ (Icc 1 D).filter Odd)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hI : I ⊆ Ioc a b) (hJ : J ⊆ Ioc c d)
    (hIunit : ∀ e ∈ T, ∀ n ∈ I, Nat.Coprime n e)
    (hJunit : ∀ e ∈ T, ∀ m ∈ J, Nat.Coprime m e)
    (hU : ∀ j, 0 ≤ U j)
    (hbound : ∀ j ∈ range (Nat.log 2 D + 1), ∀ f ∈ Ioc (2 ^ j * L) (2 * (2 ^ j * L)),
      conductorWeight T w f ≤ U j) :
    ‖∑ e ∈ T, w e * highRect I J e L‖ ≤
      ∑ j ∈ range (Nat.log 2 D + 1), U j *
        (Real.sqrt ((Real.pi * ↑(b - a) + ((2 * (2 ^ j * L) : ℕ) : ℝ) ^ 2) * I.card) *
          Real.sqrt ((Real.pi * ↑(d - c) + ((2 * (2 ^ j * L) : ℕ) : ℝ) ^ 2) * J.card)) := by
  let g (f : ℕ) := conductorWeight T w f * primitiveBilinear I J f
  have hg (f : ℕ) : 0 ≤ g f :=
    mul_nonneg (conductorWeight_nonneg T w f) (primitiveBilinear_nonneg I J f)
  apply (norm_weighted_highRect_le I J T w D L hL hT hIunit hJunit).trans
  apply (SwitchSqrt.rChen_sum_Ioc_le_dyadic L D hL hLD g hg).trans
  apply sum_le_sum
  intro j hj
  let F := 2 * (2 ^ j * L)
  have hsub : Ioc (2 ^ j * L) F ⊆ Icc 1 F := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_Ioc.mp hf
    exact mem_Icc.mpr ⟨by omega, hf2⟩
  calc
    _ ≤ ∑ f ∈ Ioc (2 ^ j * L) F, U j * primitiveBilinear I J f :=
      sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (hbound j hj f hf) (primitiveBilinear_nonneg I J f)
    _ ≤ ∑ f ∈ Icc 1 F, U j * primitiveBilinear I J f :=
      sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => mul_nonneg (hU _) (primitiveBilinear_nonneg I J f))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primitiveBilinear_large_sieve I J a b c d F hab hcd hI hJ) (hU j)

 
theorem conductorWeight_le_submultiplicative (T : Finset ℕ) (w : ℕ → ℂ)
    (D f : ℕ) (ρ : ℕ → ℝ) (hf : 0 < f)
    (hT : T ⊆ Icc 1 D) (hρ : ∀ n, 0 ≤ ρ n)
    (hsub : ∀ a b, ρ (a * b) ≤ ρ a * ρ b)
    (hw : ∀ d ∈ T, ‖w d‖ ≤ ρ d) :
    conductorWeight T w f ≤ (ρ f / (f.totient : ℝ)) * ∑ m ∈ Icc 1 D, ρ m / (m.totient : ℝ) := by
  unfold conductorWeight
  calc
    _ ≤ ∑ d ∈ T.filter (fun d => f ∣ d), ρ d / (d.totient : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_right (hw d (mem_filter.mp hd).1) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ (Icc 1 D).filter (fun d => f ∣ d), ρ d / (d.totient : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_filter.mpr ⟨hT (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
      · intro d _ _
        exact div_nonneg (hρ _) (Nat.cast_nonneg _)
    _ = ∑ m ∈ Icc 1 (D / f), ρ (f * m) / ((f * m).totient : ℝ) := by
      symm
      refine sum_bij (fun m _ => f * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hf hm1,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hf).mp hmD⟩, dvd_mul_right f m⟩
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hf hab
      · intro d hd
        obtain ⟨hdI, ⟨m, rfl⟩⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
        have hm1 : 1 ≤ m := by
          by_contra hm
          have : m = 0 := by omega
          simp [this] at hd1
        have hmD : m ≤ D / f := (Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hdD)
        exact ⟨m, mem_Icc.mpr ⟨hm1, hmD⟩, rfl⟩
      · intros; rfl
    _ ≤ ∑ m ∈ Icc 1 (D / f), (ρ f / (f.totient : ℝ)) * (ρ m / (m.totient : ℝ)) := by
      apply sum_le_sum
      intro m hm
      have hm0 := (mem_Icc.mp hm).1
      have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
      have hφm : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm0
      have hs : (f.totient : ℝ) * m.totient ≤ (f * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative f m
      rw [div_mul_div_comm]
      exact (div_le_div_of_nonneg_right (hsub f m) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (hρ _) (hρ _)) (mul_pos hφf hφm) hs)
    _ ≤ ∑ m ∈ Icc 1 D, (ρ f / (f.totient : ℝ)) * (ρ m / (m.totient : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
        exact mem_Icc.mpr ⟨hm1, hmD.trans (Nat.div_le_self _ _)⟩
      · intro m _ _
        exact mul_nonneg (div_nonneg (hρ _) (Nat.cast_nonneg _)) (div_nonneg (hρ _) (Nat.cast_nonneg _))
    _ = _ := by rw [mul_sum]

 
theorem conductorWeight_le_uniform (T : Finset ℕ) (w : ℕ → ℂ) (D f : ℕ) (W : ℝ)
    (hD : 1 ≤ D) (hf : 0 < f) (hT : T ⊆ Icc 1 D)
    (hW : 0 ≤ W) (hw : ∀ d ∈ T, ‖w d‖ ≤ W) :
    conductorWeight T w f ≤
      W * ((2 * Real.log (D : ℝ) + 1) ^ 2 * (Real.log (D : ℝ) + 1)) / f := by
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  let ρ (_ : ℕ) : ℝ := 1
  let u (d : ℕ) : ℂ := (w d) / (W : ℂ)
  by_cases hWzero : W = 0
  · subst W
    have ht : ∀ d ∈ T, w d = 0 := by
      intro d hd
      exact norm_le_zero_iff.mp (hw d hd)
    unfold conductorWeight
    simp [show (∑ d ∈ T.filter (fun d => f ∣ d), ‖w d‖ / (d.totient : ℝ)) = 0 from
      sum_eq_zero fun d hd => by simp [ht d (mem_filter.mp hd).1]]
  have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hWzero)
  have huc (d : ℕ) (hd : d ∈ T) : ‖u d‖ ≤ ρ d := by
    unfold u ρ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW, div_le_one hWpos]
    exact hw _ hd
  have hu := conductorWeight_le_submultiplicative T u D f ρ hf hT
    (fun _ => zero_le_one) (fun _ _ => by unfold ρ; norm_num) huc
  have hweight : conductorWeight T w f = W * conductorWeight T u f := by
    unfold conductorWeight
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW]
    field_simp
  rw [hweight]
  by_cases hfd : f ≤ D
  · have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
    have hfR : (0 : ℝ) < f := by exact_mod_cast hf
    have hphi := SwitchSqrt.div_totient_le_two_log_add_one f hf
    have hφf' : (f : ℝ) / f.totient ≤ 2 * Real.log (D : ℝ) + 1 := by
      refine hphi.trans ?_
      linarith [Real.log_le_log hfR (by exact_mod_cast hfd : (f : ℝ) ≤ D)]
    have hinv : (1 : ℝ) / f.totient ≤ (2 * Real.log (D : ℝ) + 1) / f := by
      rw [div_le_div_iff₀ hφf hfR]
      simpa only [one_mul] using (div_le_iff₀ hφf).mp hφf'
    refine (mul_le_mul_of_nonneg_left hu hW).trans ?_
    unfold ρ
    have hh := SwitchSqrt.rChen_sum_inv_totient_Icc_le D hD
    calc
      _ ≤ W * ((2 * Real.log (D : ℝ) + 1) / f *
          ((2 * Real.log (D : ℝ) + 1) * (Real.log (D : ℝ) + 1))) := by
        gcongr
      _ = _ := by ring
  · have hEmpty : T.filter (fun d => f ∣ d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdT, hdiv⟩ := mem_filter.mp hd
      exact hfd ((Nat.le_of_dvd (mem_Icc.mp (hT hdT)).1 hdiv).trans (mem_Icc.mp (hT hdT)).2)
    rw [conductorWeight, hEmpty, sum_empty, mul_zero]
    positivity

end

end TwinSwitch.RChenDisp

end PartDispSmall

end ReboundDispSmall

section ReboundEOneSmooth

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneSmooth
section PartEOneAbel

open Finset

namespace TwinSwitch.RChenDisp

 
theorem norm_range_weighted_le (f w : ℕ → ℂ) (L : ℕ) (C : ℝ)
    (h : ∀ j ≤ L, ‖∑ i ∈ range j, f i‖ ≤ C) :
    ‖∑ i ∈ range L, w i * f i‖ ≤
      (‖w (L - 1)‖ + ∑ i ∈ range (L - 1), ‖w (i + 1) - w i‖) * C := by
  let S (j : ℕ) := ∑ i ∈ range j, f i
  have hw : (∑ i ∈ range L, w i * f i) =
      w (L - 1) * S L - ∑ i ∈ range (L - 1), (w (i + 1) - w i) * S (i + 1) := by
    simpa [S, smul_eq_mul] using (Finset.sum_range_by_parts w f (n := L))
  rw [hw]
  calc
    _ ≤ ‖w (L - 1) * S L‖ +
        ‖∑ i ∈ range (L - 1), (w (i + 1) - w i) * S (i + 1)‖ := norm_sub_le _ _
    _ ≤ ‖w (L - 1)‖ * C +
        ∑ i ∈ range (L - 1), ‖w (i + 1) - w i‖ * C := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h L le_rfl) (norm_nonneg _)
      · intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h _ (by have := mem_range.mp hi; omega))
          (norm_nonneg _)
    _ = _ := by rw [add_mul, sum_mul]

 
theorem sum_odd_multiples (B k : ℕ) (hk : 0 < k) (hko : Odd k) (F : ℕ → ℂ) :
    (∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q), F q) =
      ∑ t ∈ range ((B / k + 1) / 2), F (k * (2 * t + 1)) := by
  classical
  symm
  refine sum_bij (fun t _ => k * (2 * t + 1)) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : 2 * t + 1 ≤ B / k := by have := mem_range.mp ht; omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk (by omega), ?_⟩, ?_, dvd_mul_right k _⟩
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hk).mp ht'
    · exact hko.mul ⟨t, by omega⟩
  · intro t _ s _ hts
    have h : 2 * t + 1 = 2 * s + 1 := Nat.eq_of_mul_eq_mul_left hk hts
    omega
  · intro q hq
    obtain ⟨hq, hqo, ⟨m, rfl⟩⟩ := mem_filter.mp hq
    obtain ⟨t, ht⟩ := (Nat.odd_mul.mp hqo).2
    have hm : m ≤ B / k :=
      (Nat.le_div_iff_mul_le hk).mpr ((mul_comm m k).le.trans (mem_Icc.mp hq).2)
    refine ⟨t, mem_range.mpr (by omega), ?_⟩
    congr 1
    omega
  · intros
    rfl

 
theorem progression_variation_le (W : ℕ → ℂ) (a d L B : ℕ) (U V : ℝ)
    (hV : 0 ≤ V) (hB : a + d * (L - 1) ≤ B)
    (hU : ∀ t ≤ B, ‖W t‖ ≤ U)
    (hW : ∀ j k, j ≤ k → k ≤ B → ‖W k - W j‖ ≤ V * ((k : ℝ) - j)) :
    ‖W (a + d * (L - 1))‖ +
      ∑ i ∈ range (L - 1), ‖W (a + d * (i + 1)) - W (a + d * i)‖ ≤ U + V * B := by
  apply add_le_add (hU _ hB)
  calc
    _ ≤ ∑ i ∈ range (L - 1), V * (d : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ L - 1 := by have := mem_range.mp hi; omega
      have hs := hW (a + d * i) (a + d * (i + 1)) (by gcongr; omega)
        ((Nat.add_le_add_left (Nat.mul_le_mul_left d hi') a).trans hB)
      convert hs using 1
      push_cast
      ring
    _ = V * ((d * (L - 1) : ℕ) : ℝ) := by simp [mul_comm, mul_assoc]
    _ ≤ V * B := by
      gcongr
      exact (Nat.le_add_left _ _).trans hB

end TwinSwitch.RChenDisp

end PartEOneAbel

section PartEOneKloost

open Finset

namespace TwinSwitch.RChenDisp

noncomputable def inversePhase (p : ℕ) [NeZero p] (A : ℤ) (x : ℕ) : ℂ :=
  SwitchSqrt.eC ((A : ℝ) * (((x : ZMod p)⁻¹).val : ℝ) / (p : ℝ))

noncomputable def reciprocalBound (p : ℕ) : ℝ :=
  2 + 2 * Real.sqrt (p : ℝ) * (1 + 2 * (Real.log (p : ℝ) + 2))

 
theorem norm_odd_weighted_inverse_le
    {p B k r : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : 2 < p) (hBp : B < p) (hr : Nat.Coprime r p)
    (hk : 0 < k) (A : ℤ) (hA : Nat.Coprime A.natAbs p)
    (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖W t‖ ≤ U)
    (hW : ∀ j l, j ≤ l → l ≤ B → ‖W l - W j‖ ≤ V * ((l : ℝ) - j)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q),
        W q * inversePhase p A (q * r)‖ ≤ (U + V * B) * reciprocalBound p := by
  classical
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hC0 : 0 ≤ reciprocalBound p := by
    unfold reciprocalBound
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    positivity
  by_cases hkb : k ≤ B
  swap
  · have hEmpty : (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hm := mem_filter.mp hq
      exact hkb ((Nat.le_of_dvd (mem_Icc.mp hm.1).1 hm.2.2).trans (mem_Icc.mp hm.1).2)
    rw [hEmpty, sum_empty, norm_zero]
    positivity
  by_cases hko : Odd k
  swap
  · have hEmpty : (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_, ho, ⟨u, rfl⟩⟩ := mem_filter.mp hq
      exact hko (Nat.odd_mul.mp ho).1
    rw [hEmpty, sum_empty, norm_zero]
    positivity
  rw [sum_odd_multiples B k hk hko]
  let L := (B / k + 1) / 2
  have hLpos : 0 < L := by
    dsimp [L]
    have : 1 ≤ B / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkb)
    omega
  have hqB : k + (2 * k) * (L - 1) ≤ B := by
    have h : 2 * (L - 1) + 1 ≤ B / k := by dsimp [L] at *; omega
    have hh := (Nat.le_div_iff_mul_le hk).mp h
    convert hh using 1
    ring
  have hfEq (t : ℕ) : k * (2 * t + 1) = k + 2 * k * t := by ring
  simp only [hfEq]
  let f (t : ℕ) := inversePhase p A ((k + 2 * k * t) * r)
  let w (t : ℕ) := W (k + 2 * k * t)
  change ‖∑ t ∈ range L, w t * f t‖ ≤ _
  have hc2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (by
    intro h; exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide) h))).symm
  have hck : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr (by
    intro h; exact (not_le.mpr (hkb.trans_lt hBp)) (Nat.le_of_dvd hk h))).symm
  have hstep : Nat.Coprime ((2 * k) * r) p := (hc2.mul_left hck).mul_left hr
  let c (t : ℕ) : ℤ := (((2 * k) * r : ℕ) : ℤ) * (t : ℤ) + ((k * r : ℕ) : ℤ)
  have hc (t : ℕ) : (c t : ZMod p) = (((k + 2 * k * t) * r : ℕ) : ZMod p) := by
    dsimp [c]
    push_cast
    ring
  have hprefix (j : ℕ) (hj : j ≤ L) : ‖∑ t ∈ range j, f t‖ ≤ reciprocalBound p := by
    have hjp : j ≤ p := by
      have hLB : L ≤ B := by
        dsimp [L]
        have := Nat.div_le_self B k
        omega
      omega
    have hfUnit : ∀ t ∈ range j, IsUnit (c t : ZMod p) := by
      intro t ht
      have htL : t ≤ L - 1 := by have := mem_range.mp ht; omega
      have htb : k + 2 * k * t ≤ B :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ htL) _).trans hqB
      have htp : Nat.Coprime (k + 2 * k * t) p := (hp.coprime_iff_not_dvd.mpr (by
        intro h
        have hpos : 0 < k + 2 * k * t := by omega
        exact (not_le.mpr (htb.trans_lt hBp)) (Nat.le_of_dvd hpos h))).symm
      rw [hc, ZMod.isUnit_iff_coprime]
      exact htp.mul_left hr
    have hs : (∑ t ∈ range j, f t) = ∑ t ∈ (range j).filter
        (fun t => IsUnit (c t : ZMod p)),
        SwitchSqrt.eC (0 * (t : ℝ)) *
          SwitchSqrt.eC ((A : ℝ) * ((((c t : ZMod p)⁻¹).val : ℕ) : ℝ) / (p : ℝ)) := by
      rw [filter_true_of_mem hfUnit]
      apply sum_congr rfl
      intro t _
      simp [f, inversePhase, hc, SwitchSqrt.eC_zero]
    rw [hs]
    have hInc := SwitchSqrt.incomplete_kloosterman_ap_bound p j ((2 * k) * r)
      ((k * r : ℕ) : ℤ) A 0 hstep
    change ‖∑ t ∈ (range j).filter (fun t => IsUnit (c t : ZMod p)),
        SwitchSqrt.eC (0 * (t : ℝ)) *
          SwitchSqrt.eC ((A : ℝ) * ((((c t : ZMod p)⁻¹).val : ℕ) : ℝ) / (p : ℝ))‖ ≤ _ at hInc
    rw [hA.gcd_eq_one, hp.divisors, card_pair hp.ne_one.symm] at hInc
    have hratio : (j : ℝ) / p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hjp)
    have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    apply hInc.trans
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul]
    unfold reciprocalBound
    gcongr; linarith
  apply (norm_range_weighted_le f w L _ hprefix).trans
  exact mul_le_mul_of_nonneg_right
    (progression_variation_le W k (2 * k) L B U V hV hqB hU hW) hC0

end TwinSwitch.RChenDisp

end PartEOneKloost

section PartEOneTotient

open Finset

namespace TwinSwitch.RChenDisp

 
theorem totient_product_expand {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q : ℝ) * r.totient) / (q * r).totient =
      ∑ g ∈ q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g r),
        (1 : ℝ) / g.totient := by
  classical
  let P := q.primeFactors \ r.primeFactors
  let c := ∏ p ∈ P, p
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hc : c.primeFactors = P := Nat.primeFactors_prod hP
  have hcPos : 0 < c := prod_pos (fun p hp => (hP p hp).pos)
  have hc0 : c ≠ 0 := hcPos.ne'
  have hcDiv : c ∣ q :=
    (prod_dvd_prod_of_subset _ _ _ (sdiff_subset : P ⊆ q.primeFactors)).trans q.prod_primeFactors_dvd
  have hsplit : q.primeFactors ∪ r.primeFactors = P ∪ r.primeFactors := by
    ext p
    simp [P]
  have htotQ : ((q * r).totient : ℚ) * c = (q : ℚ) * r.totient * c.totient := by
    rw [Nat.totient_eq_mul_prod_factors (q * r), Nat.totient_eq_mul_prod_factors r,
      Nat.totient_eq_mul_prod_factors c, Nat.primeFactors_mul hq hr, hc, hsplit,
      prod_union disjoint_sdiff_self_left]
    push_cast
    ring
  have htot : ((q * r).totient : ℝ) * c = (q : ℝ) * r.totient * c.totient := by
    exact_mod_cast htotQ
  have hquotient : ((q : ℝ) * r.totient) / (q * r).totient = (c : ℝ) / c.totient := by
    have h1 : (0 : ℝ) < (q * r).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hr))
    have h2 : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr hcPos
    rw [div_eq_div_iff h1.ne' h2.ne', mul_comm (c : ℝ)]
    exact htot.symm
  rw [hquotient, WeakChen17693.rChen_div_totient_eq_sum_sqfree_inv_totient c hcPos]
  congr 1
  ext g
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hgdvd, _⟩, hsf⟩
    refine ⟨⟨hgdvd.trans hcDiv, hq⟩, hsf, ?_⟩
    apply (Nat.disjoint_primeFactors hsf.ne_zero hr).mp
    have hsub := Nat.primeFactors_mono hgdvd hc0
    rw [hc] at hsub
    exact disjoint_sdiff_self_left.mono_left hsub
  · rintro ⟨⟨hgdvd, _⟩, hsf, hcop⟩
    refine ⟨⟨?_, hc0⟩, hsf⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply (Nat.prod_primeFactors_dvd_iff hc0).mpr
    rw [hc]
    intro p hp
    exact mem_sdiff.mpr
      ⟨Nat.primeFactors_mono hgdvd hq hp, fun hpr => (Finset.disjoint_left.mp hcop.disjoint_primeFactors) hp hpr⟩

theorem reciprocal_totient_product_expand {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (1 : ℝ) / ((q : ℝ) * (q * r).totient) =
      (((q : ℝ) ^ 2 * r.totient)⁻¹) *
        ∑ g ∈ q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g r),
          (1 : ℝ) / g.totient := by
  rw [← totient_product_expand hq hr]
  have h1 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have h2 : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)
  have h3 : (0 : ℝ) < (q * r).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hr))
  field_simp [h1.ne', h2.ne', h3.ne']

end TwinSwitch.RChenDisp

end PartEOneTotient

section PartEOneMixed

open Finset

namespace TwinSwitch.RChenDisp

noncomputable def firstFrequencyWeight (p r : ℕ) (A : ℤ) (W : ℕ → ℂ) (q : ℕ) : ℂ :=
  (W q / (q : ℂ) ^ 2) * SwitchSqrt.eC ((A : ℝ) / ((p : ℝ) * q * r))

noncomputable def firstFrequencyPhase (p r : ℕ) (A : ℤ) (q : ℕ) : ℂ :=
  if h : q * r = 0 then 0
  else
    letI : NeZero (q * r) := ⟨h⟩
    inversePhase (q * r) A p

noncomputable def totientHarmonicBound (B : ℕ) : ℝ :=
  (2 * Real.log (B : ℝ) + 1) * (Real.log (B : ℝ) + 1)

 
theorem norm_firstFrequency_le
    {p B f r s : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (hB : 1 ≤ B) (hBp : B < p) (hf : 0 < f)
    (hr : 0 < r) (hrp : Nat.Coprime r p) (hs : 0 < s)
    (A : ℤ) (hA : Nat.Coprime A.natAbs p)
    (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖firstFrequencyWeight p r A W t‖ ≤ U)
    (hW : ∀ j k, j ≤ k → k ≤ B →
      ‖firstFrequencyWeight p r A W k - firstFrequencyWeight p r A W j‖ ≤
        V * ((k : ℝ) - j)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ f ∣ q),
        W q / ((q : ℂ) * ((q * s).totient : ℂ)) * firstFrequencyPhase p r A q‖ ≤
      ((s.totient : ℝ)⁻¹) * totientHarmonicBound B *
        ((U + V * B) * reciprocalBound p) := by
  classical
  let I := (Icc 1 B).filter (fun q => Odd q ∧ f ∣ q)
  let D := (Icc 1 B).filter (fun g => Squarefree g ∧ Nat.Coprime g s)
  let F (q : ℕ) := firstFrequencyWeight p r A W q * inversePhase p (-A) (q * r)
  let c (g : ℕ) := (1 : ℂ) / g.totient
  have hS : (s.totient : ℝ) > 0 := by exact_mod_cast Nat.totient_pos.mpr hs
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hC0 : 0 ≤ reciprocalBound p := by
    have := Real.log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)
    unfold reciprocalBound
    positivity
  have hBound0 : 0 ≤ ((U + V * B) * reciprocalBound p) := by positivity
  have hterm (q : ℕ) (hq : q ∈ I) :
      W q / ((q : ℂ) * ((q * s).totient : ℂ)) * firstFrequencyPhase p r A q =
        ((s.totient : ℂ)⁻¹) *
          ∑ g ∈ D, if g ∣ q then c g * F q else 0 := by
    obtain ⟨hq1, hqB⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have hq0 : 0 < q := hq1
    have hqd : (D.filter (fun g => g ∣ q)) =
        q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g s) := by
      ext g
      simp only [D, mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hg⟩, hdiv⟩
        exact ⟨⟨hdiv, hq0.ne'⟩, hg⟩
      · rintro ⟨⟨hdiv, _⟩, hg⟩
        have hg0 : 1 ≤ g := Nat.pos_of_dvd_of_pos hdiv hq0
        exact ⟨⟨⟨hg0, (Nat.le_of_dvd hq0 hdiv).trans hqB⟩, hg⟩, hdiv⟩
    rw [← sum_filter, hqd, ← sum_mul]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hqsC : ((q * s).totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hq0 hs)).ne'
    have hsC : (s.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
    have hfactor : (∑ g ∈ q.divisors.filter (fun g => Squarefree g ∧ Nat.Coprime g s), c g)
        = ((q : ℂ) * s.totient) / (q * s).totient := by
      have h := congrArg Complex.ofReal (totient_product_expand hq0.ne' hs.ne').symm
      simpa [c] using h
    rw [hfactor]
    have hcop : Nat.Coprime p (q * r) := by
      have hqp : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (by
        intro h; exact (not_le.mpr (hqB.trans_lt hBp)) (Nat.le_of_dvd hq0 h))
      exact hqp.mul_right hrp.symm
    have hqr : 0 < q * r := Nat.mul_pos hq0 hr
    have hphase : firstFrequencyPhase p r A q =
        inversePhase p (-A) (q * r) * SwitchSqrt.eC ((A : ℝ) / ((p : ℝ) * q * r)) := by
      unfold firstFrequencyPhase
      rw [dite_eq_right hqr.ne']
      simpa [inversePhase, Nat.cast_mul, mul_assoc] using
        (SwitchSqrt.bezout_reciprocity_eC hp.one_le hqr hcop A)
    rw [hphase]
    dsimp [F, firstFrequencyWeight]
    field_simp [hqC, hqsC, hsC]
    <;> ring
  change ‖∑ q ∈ I, _‖ ≤ _
  rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
  have hnorm : ‖(s.totient : ℂ)⁻¹‖ = (s.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [norm_mul, hnorm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hS.le)
  calc
    ‖∑ g ∈ D, ∑ q ∈ I, if g ∣ q then c g * F q else 0‖
      ≤ ∑ g ∈ D, ‖∑ q ∈ I, if g ∣ q then c g * F q else 0‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ D, (1 : ℝ) / g.totient * ((U + V * B) * reciprocalBound p) := by
      apply sum_le_sum
      intro g hg
      rw [← sum_filter, ← mul_sum, norm_mul]
      have hcNorm : ‖c g‖ = (1 : ℝ) / g.totient := by
        simp [c]
      rw [hcNorm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hfilters : I.filter (fun q => g ∣ q) =
          (Icc 1 B).filter (fun q => Odd q ∧ Nat.lcm f g ∣ q) := by
        ext q
        simp [I, Nat.lcm_dvd_iff, and_assoc]
      rw [hfilters]
      exact norm_odd_weighted_inverse_le hp hp2 hBp hrp
        (Nat.lcm_pos hf (mem_Icc.mp (mem_filter.mp hg).1).1) (-A)
        (by simpa using hA) _ U V hV hU hW
    _ = (∑ g ∈ D, (1 : ℝ) / g.totient) * ((U + V * B) * reciprocalBound p) := by
      rw [sum_mul]
    _ ≤ (∑ g ∈ Icc 1 B, (1 : ℝ) / g.totient) * ((U + V * B) * reciprocalBound p) := by
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)) hBound0
    _ ≤ totientHarmonicBound B * ((U + V * B) * reciprocalBound p) := by
      exact mul_le_mul_of_nonneg_right (SwitchSqrt.rChen_sum_inv_totient_Icc_le B hB) hBound0

end TwinSwitch.RChenDisp

end PartEOneMixed

section PartEOneEstimate

open Finset
open scoped ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable def primitiveCharacterMass (f n₁ n₂ : ℕ) : ℂ := by
  classical
  exact if hf : f = 0 then 0
    else
      letI : NeZero f := ⟨hf⟩
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        conj (χ (n₁ : ZMod f)) * χ (n₂ : ZMod f)

noncomputable def firstFrequencyWeightRaw (Q M r : ℕ) (M₀ : ℝ) (h : ℤ) (q : ℕ) : ℂ :=
  (SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℂ) *
    SwitchSqrt.bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) *
      SwitchSqrt.eC (-(h : ℝ) * M₀ / ((q : ℝ) * r))

def firstFrequencyIndices (H : ℕ) : Finset ℤ :=
  (Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)

noncomputable def firstFrequency (I T : Finset ℕ) (β : ℕ → ℂ) (Q M H L : ℕ) (M₀ : ℝ) : ℂ :=
  ∑ f ∈ Icc 1 L, ∑ n₁ ∈ I, ∑ n₂ ∈ I, primitiveCharacterMass f n₁ n₂ *
    ∑ r ∈ T, ∑ s ∈ T, (β r * conj (β s) / (r : ℂ)) *
      ∑ h ∈ firstFrequencyIndices H,
        ∑ q ∈ (Icc 1 (3 * Q)).filter (fun q => Odd q ∧ f ∣ q),
          firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * ((q * s).totient : ℂ)) *
            firstFrequencyPhase n₁ r (2 * h) q

theorem norm_primitiveCharacterMass_le (f n₁ n₂ : ℕ) :
    ‖primitiveCharacterMass f n₁ n₂‖ ≤ (f : ℝ) := by
  classical
  unfold primitiveCharacterMass
  split_ifs with hf
  · subst f; simp
  · letI : NeZero f := ⟨hf⟩
    let S := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
    change ‖∑ χ ∈ S, conj (χ (n₁ : ZMod f)) * χ (n₂ : ZMod f)‖ ≤ (f : ℝ)
    calc
      _ ≤ ∑ χ ∈ S, ‖conj (χ (n₁ : ZMod f)) * χ (n₂ : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul, Complex.norm_conj]
        calc
          _ ≤ 1 * ‖χ (n₂ : ZMod f)‖ := mul_le_mul_of_nonneg_right
            (χ.norm_le_one _) (norm_nonneg _)
          _ ≤ 1 := by simpa only [one_mul] using χ.norm_le_one (n₂ : ZMod f)
      _ = (S.card : ℝ) := by simp
      _ ≤ f := by
        have hc : S.card ≤ f.totient := by
          calc
            S.card ≤ (univ : Finset (DirichletCharacter ℂ f)).card := card_filter_le _ _
            _ = f.totient := by
              rw [card_univ, ← Nat.card_eq_fintype_card]
              exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
        exact_mod_cast hc.trans f.totient_le

 
theorem norm_firstFrequency_sum_le
    (I T : Finset ℕ) (β : ℕ → ℂ) (Q M H L : ℕ) (M₀ U V K : ℝ)
    (hQ : 0 < Q) (hV : 0 ≤ V) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hI : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K)
    (hT : ∀ r ∈ T, 0 < r ∧ ∀ n ∈ I, r < n)
    (hW0 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H, ∀ q ≤ 3 * Q,
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤ U)
    (hW1 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H,
      ∀ j k, j ≤ k → k ≤ 3 * Q →
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) k -
        firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) j‖ ≤
        V * ((k : ℝ) - j)) :
    ‖firstFrequency I T β Q M H L M₀‖ ≤
      (∑ f ∈ Icc 1 L, (f : ℝ)) * (I.card : ℝ) ^ 2 *
        (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
        ((firstFrequencyIndices H).card : ℝ) * totientHarmonicBound (3 * Q) *
        (U + V * (3 * Q : ℕ)) * K := by
  classical
  let C := totientHarmonicBound (3 * Q) * (U + V * (3 * Q : ℕ)) * K
  have hlog : 0 ≤ Real.log (3 * Q : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hC : 0 ≤ C := by
    unfold C totientHarmonicBound
    positivity
  have hb (f n r s : ℕ) (hf : f ∈ Icc 1 L) (hn : n ∈ I) (hr : r ∈ T) (hs : s ∈ T)
      (h : ℤ) (hh : h ∈ firstFrequencyIndices H) :
      ‖∑ q ∈ (Icc 1 (3 * Q)).filter (fun q => Odd q ∧ f ∣ q),
        firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * ((q * s).totient : ℂ)) *
          firstFrequencyPhase n r (2 * h) q‖ ≤ (s.totient : ℝ)⁻¹ * C := by
    obtain ⟨hnp, hnQ, hn2, hnH, hnK⟩ := hI n hn
    obtain ⟨hr0, hrn⟩ := hT r hr
    let : NeZero n := ⟨hnp.ne_zero⟩
    have hcop : Nat.Coprime r n := (hnp.coprime_iff_not_dvd.mpr (by
      intro hd; exact (not_le.mpr (hrn n hn)) (Nat.le_of_dvd hr0 hd))).symm
    have hA0 : 2 * h ≠ 0 := mul_ne_zero (by norm_num) (mem_filter.mp hh).2
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hh).1
      omega
    have hA : Nat.Coprime (2 * h : ℤ).natAbs n := (hnp.coprime_iff_not_dvd.mpr (by
      rw [Int.natAbs_mul]
      intro hd
      have hpos : 0 < (2 : ℤ).natAbs * h.natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natAbs_pos.mpr hA0
      have hle := Nat.le_of_dvd hpos hd
      norm_num at hle
      omega)).symm
    apply (norm_firstFrequency_le hnp hn2 (by omega) hnQ (mem_Icc.mp hf).1 hr0 hcop
      (hT s hs).1 (2 * h) hA _ U V hV (hW0 n hn r hr h hh) (hW1 n hn r hr h hh)).trans
    change (↑s.totient : ℝ)⁻¹ * totientHarmonicBound (3 * Q) *
        ((U + V * ↑(3 * Q)) * reciprocalBound n) ≤ _ 
    unfold C
    have hrecip : 0 ≤ totientHarmonicBound (3 * Q) := by
      unfold totientHarmonicBound
      positivity
    have hprefix0 : 0 ≤ ((s.totient : ℝ)⁻¹ * totientHarmonicBound (3 * Q)) *
        (U + V * ↑(3 * Q)) := by positivity
    convert mul_le_mul_of_nonneg_left hnK hprefix0 using 1 <;> ring
  have hrs : (∑ r ∈ T, ∑ s ∈ T, (‖β r‖ * ‖β s‖ / (r : ℝ)) *
      ∑ _h ∈ firstFrequencyIndices H, (s.totient : ℝ)⁻¹ * C) =
      (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
        (((firstFrequencyIndices H).card : ℝ) * C) := by
    simp only [sum_const, nsmul_eq_mul]
    rw [sum_mul, sum_mul]
    simp_rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    ring
  unfold firstFrequency
  calc
    _ ≤ ∑ f ∈ Icc 1 L, ∑ n₁ ∈ I, ∑ _n₂ ∈ I, (f : ℝ) *
        (∑ r ∈ T, ∑ s ∈ T, (‖β r‖ * ‖β s‖ / (r : ℝ)) *
          ∑ _h ∈ firstFrequencyIndices H, (s.totient : ℝ)⁻¹ * C) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => ?_)
      rw [norm_mul]
      apply mul_le_mul (norm_primitiveCharacterMass_le f n₁ n₂) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (sum_le_sum fun h hh => hb f n₁ r s hf hn₁ hr hs h hh)) (by positivity)
    _ = _ := by
      rw [hrs]
      simp only [sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, ← sum_mul]
      unfold C
      ring

end TwinSwitch.RChenDisp

end PartEOneEstimate

section PartEOneSmooth

namespace TwinSwitch.RChenDisp

noncomputable def safeReciprocal (u : ℝ) : ℝ := (max (1 / 2) u)⁻¹

theorem safeReciprocal_mem (u : ℝ) : 0 ≤ safeReciprocal u ∧ safeReciprocal u ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ max (1 / 2) u := le_max_left _ _
  have hpos : 0 < max (1 / 2 : ℝ) u := by linarith
  constructor
  · exact inv_nonneg.mpr hpos.le
  · unfold safeReciprocal
    rw [← one_div, div_le_iff₀ hpos]
    linarith

theorem safeReciprocal_variation (u v : ℝ) (huv : u ≤ v) :
    |safeReciprocal v - safeReciprocal u| ≤ 4 * (v - u) := by
  let a := max (1 / 2 : ℝ) u
  let b := max (1 / 2 : ℝ) v
  have ha : 1 / 2 ≤ a := le_max_left _ _
  have hb : 1 / 2 ≤ b := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : a ≤ b := max_le_max le_rfl huv
  have hdiff : b - a ≤ v - u := by
    dsimp [a, b]
    by_cases hv : v ≤ 1 / 2
    · rw [max_eq_left hv, max_eq_left (huv.trans hv)]
      linarith
    · rw [max_eq_right (le_of_not_ge hv)]
      linarith [le_max_right (1 / 2 : ℝ) u]
  have hp : 1 / 4 ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hEq : |safeReciprocal v - safeReciprocal u| = (b - a) / (a * b) := by
    change |b⁻¹ - a⁻¹| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ ha0 hab))]
    field_simp; ring
  rw [hEq, div_le_iff₀ (mul_pos ha0 hb0)]
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hp)]

noncomputable def scaledFrequencyKernel (α γ u : ℝ) : ℂ :=
  (safeReciprocal u : ℂ) * SwitchSqrt.weightKernel α γ u

theorem scaledFrequencyKernel_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ α γ u : ℝ, ‖scaledFrequencyKernel α γ u‖ ≤ C) ∧
      (∀ α γ u v : ℝ, u ≤ v →
        ‖scaledFrequencyKernel α γ v - scaledFrequencyKernel α γ u‖ ≤
          C * (1 + |α| + |γ|) * (v - u)) := by
  obtain ⟨C₀, _, _, hC₀, _, _, h0⟩ := SwitchSqrt.weightKernel_deriv_bounds
  obtain ⟨C₁, hC₁, h1⟩ := SwitchSqrt.weightKernel_lipschitz
  refine ⟨4 * C₀ + 2 * C₁, by positivity, ?_, ?_⟩
  · intro α γ u
    rw [scaledFrequencyKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (safeReciprocal_mem u).1]
    exact (mul_le_mul (safeReciprocal_mem u).2 (h0 α γ u).1 (norm_nonneg _) (by norm_num)).trans
      (by linarith)
  · intro α γ u v huv
    let F := SwitchSqrt.weightKernel α γ
    let a := safeReciprocal u
    let b := safeReciprocal v
    have hRewrite : (b : ℂ) * F v - (a : ℂ) * F u =
        (b : ℂ) * (F v - F u) + ((b : ℂ) - (a : ℂ)) * F u := by ring
    have hV := h1 α γ u v
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hV
    have habs : ‖((b : ℂ) - (a : ℂ))‖ = |b - a| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hB : ‖(b : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (safeReciprocal_mem v).1]
      exact (safeReciprocal_mem v).2
    change ‖(b : ℂ) * F v - (a : ℂ) * F u‖ ≤ _
    rw [hRewrite]
    calc
      _ ≤ ‖(b : ℂ)‖ * ‖F v - F u‖ + ‖((b : ℂ) - (a : ℂ))‖ * ‖F u‖ := by
        simpa only [norm_mul] using norm_add_le ((b : ℂ) * (F v - F u))
          (((b : ℂ) - (a : ℂ)) * F u)
      _ ≤ 2 * (C₁ * (1 + |α| + |γ|) * (v - u)) + (4 * (v - u)) * C₀ := by
        rw [habs]
        exact add_le_add (mul_le_mul hB hV (norm_nonneg _) (by norm_num))
          (mul_le_mul (safeReciprocal_variation u v huv) (h0 α γ u).1 (norm_nonneg _)
            (by positivity))
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hC₀.le (add_nonneg (abs_nonneg α) (abs_nonneg γ)))
          (sub_nonneg.mpr huv)]

theorem firstFrequency_weight_eq_scaled (p r Q M q : ℕ) (M₀ : ℝ) (h : ℤ)
    (hp : 0 < p) (hr : 0 < r) (hQ : 0 < Q) :
    firstFrequencyWeight p r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q =
      ((Q : ℂ) ^ 2)⁻¹ *
        scaledFrequencyKernel ((h : ℝ) * M / ((Q : ℝ) * r))
          (((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)) ((q : ℝ) / Q) := by
  unfold firstFrequencyWeight firstFrequencyWeightRaw scaledFrequencyKernel
  by_cases hu : (q : ℝ) / Q ≤ 1 / 2
  · rw [SwitchSqrt.bumpFun_eq_zero_of_le hu, SwitchSqrt.weightKernel_eq_zero_of_le hu]
    simp
  · have hu' : (1 / 2 : ℝ) < (q : ℝ) / Q := lt_of_not_ge hu
    have hq : (q : ℝ) ≠ 0 := by intro hz; rw [hz, zero_div] at hu'; linarith
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQR
    have hhat : (h : ℝ) * M / ((q : ℝ) * r) =
        ((h : ℝ) * M / ((Q : ℝ) * r)) / ((q : ℝ) / Q) := by field_simp
    have hphase : -(h : ℝ) * M₀ / ((q : ℝ) * r) + ((2 * h : ℤ) : ℝ) / ((p : ℝ) * q * r) =
        -(((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)) / ((q : ℝ) / Q) := by
      push_cast
      field_simp; ring
    unfold safeReciprocal SwitchSqrt.weightKernel
    rw [max_eq_right hu'.le, ← hhat, ← hphase, SwitchSqrt.eC_add]
    push_cast
    field_simp

noncomputable def firstFrequencyOscillation (Q R M H : ℕ) (M₀ : ℝ) : ℝ :=
  1 + (H : ℝ) * ((M : ℝ) + |M₀| + 1) / ((Q : ℝ) * R)

theorem firstFrequency_scaled_parameters_le (Q R M H p r : ℕ) (M₀ : ℝ) (h : ℤ)
    (hQ : 0 < Q) (hR : 0 < R) (hr : R ≤ r) (hp : 2 ≤ p) (hh : h.natAbs ≤ H) :
    1 + |(h : ℝ) * M / ((Q : ℝ) * r)| +
      |((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)| ≤
      firstFrequencyOscillation Q R M H M₀ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hRM : (R : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hhH : |(h : ℝ)| ≤ H := by
    have hl : -(H : ℤ) ≤ h := by omega
    have hu : h ≤ (H : ℤ) := by omega
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : (0 : ℝ) < r := hR0.trans_le hRM
  have hqR : (0 : ℝ) < (Q : ℝ) * R := mul_pos hQ0 hR0
  have hqr : (0 : ℝ) < (Q : ℝ) * r := mul_pos hQ0 hr0
  have hphase : |(h : ℝ) * M₀ - 2 * (h : ℝ) / p| ≤ |(h : ℝ)| * (|M₀| + 1) := by
    calc
      _ ≤ |(h : ℝ) * M₀| + |2 * (h : ℝ) / p| := abs_sub _ _
      _ = |(h : ℝ)| * |M₀| + (2 * |(h : ℝ)|) / p := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hp0]
        norm_num
      _ ≤ |(h : ℝ)| * |M₀| + |(h : ℝ)| := by
        gcongr
        exact (div_le_iff₀ hp0).mpr (by nlinarith [abs_nonneg (h : ℝ)])
      _ = _ := by ring
  have habsM : |(M : ℝ)| = M := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, abs_of_pos hqr, abs_mul, habsM,
    abs_div, abs_of_pos hqr]
  calc
    _ ≤ 1 + |(h : ℝ)| * M / ((Q : ℝ) * r) + |(h : ℝ)| * (|M₀| + 1) / ((Q : ℝ) * r) := by
      gcongr
    _ = 1 + |(h : ℝ)| * ((M : ℝ) + |M₀| + 1) / ((Q : ℝ) * r) := by ring
    _ ≤ _ := by
      unfold firstFrequencyOscillation
      gcongr

set_option maxHeartbeats 1200000 in
 
theorem norm_firstFrequency_smooth_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I T : Finset ℕ) (β : ℕ → ℂ) (Q R M H L : ℕ) (M₀ K : ℝ),
        0 < Q → 0 < R → 0 ≤ K →
        (∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K) →
        (∀ r ∈ T, R ≤ r ∧ ∀ n ∈ I, r < n) →
        ‖firstFrequency I T β Q M H L M₀‖ ≤
          (∑ f ∈ Finset.Icc 1 L, (f : ℝ)) * (I.card : ℝ) ^ 2 *
            (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
            ((firstFrequencyIndices H).card : ℝ) * totientHarmonicBound (3 * Q) *
            (C * firstFrequencyOscillation Q R M H M₀ / (Q : ℝ) ^ 2) * K := by
  obtain ⟨C, hC, hU, hLip⟩ := scaledFrequencyKernel_bounds
  refine ⟨4 * C, by positivity, ?_⟩
  intro I T β Q R M H L M₀ K hQ hR hK hI hT
  let Λ := firstFrequencyOscillation Q R M H M₀
  let U := C / (Q : ℝ) ^ 2
  let V := C * Λ / (Q : ℝ) ^ 3
  have hΛ : 1 ≤ Λ := by
    unfold Λ firstFrequencyOscillation
    exact le_add_of_nonneg_right (by positivity)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQR : (Q : ℝ) ≠ 0 := hQ0.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQR
  have hQnorm : ‖((Q : ℂ) ^ 2)⁻¹‖ = ((Q : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  have hU0 : 0 ≤ U := by unfold U; positivity
  have hV0 : 0 ≤ V := by unfold V; positivity
  have hT' : ∀ r ∈ T, 0 < r ∧ ∀ n ∈ I, r < n :=
    fun r hr => ⟨hR.trans_le (hT r hr).1, (hT r hr).2⟩
  have hW0 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H, ∀ q ≤ 3 * Q,
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤ U := by
    intro n hn r hr h _ q _
    rw [firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      norm_mul, hQnorm]
    have ht := hU ((h : ℝ) * M / ((Q : ℝ) * r))
      (((h : ℝ) * M₀ - 2 * (h : ℝ) / n) / ((Q : ℝ) * r)) ((q : ℝ) / Q)
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = U := (div_eq_inv_mul _ _).symm
  have hW1 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H,
      ∀ j k, j ≤ k → k ≤ 3 * Q →
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) k -
        firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) j‖ ≤
        V * ((k : ℝ) - j) := by
    intro n hn r hr h hh j k hjk _
    let α := (h : ℝ) * M / ((Q : ℝ) * r)
    let γ := (((h : ℝ) * M₀ - 2 * (h : ℝ) / n) / ((Q : ℝ) * r))
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      omega
    have hos : 1 + |α| + |γ| ≤ Λ :=
      firstFrequency_scaled_parameters_le _ _ _ _ _ _ _ _ hQ hR (hT r hr).1
        (Nat.le_of_lt (hI n hn).2.2.1) hhH
    rw [firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      ← mul_sub, norm_mul, hQnorm]
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hs : (j : ℝ) / Q ≤ (k : ℝ) / Q := by gcongr
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * (1 + |α| + |γ|) * ((k : ℝ) / Q - (j : ℝ) / Q)) :=
        mul_le_mul_of_nonneg_left (hLip α γ _ _ hs) (by positivity)
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * Λ * ((k : ℝ) / Q - (j : ℝ) / Q)) := by
        gcongr
      _ = V * ((k : ℝ) - j) := by
        unfold V
        field_simp
        <;> ring
  apply (norm_firstFrequency_sum_le I T β Q M H L M₀ U V K hQ hV0 hU0 hK hI hT' hW0 hW1).trans
  have hlog : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hUV : U + V * ((3 * Q : ℕ) : ℝ) ≤ (4 * C) * Λ / (Q : ℝ) ^ 2 := by
    have heq : U + V * ((3 * Q : ℕ) : ℝ) = C / (Q : ℝ) ^ 2 + 3 * C * Λ / (Q : ℝ) ^ 2 := by
      unfold U V
      push_cast
      field_simp
      <;> ring
    rw [heq, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hΛ)]
  have htot : 0 ≤ totientHarmonicBound (3 * Q) := by
    unfold totientHarmonicBound
    positivity
  gcongr

end TwinSwitch.RChenDisp

end PartEOneSmooth

end ReboundEOneSmooth
