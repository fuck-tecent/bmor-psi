import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Range1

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
