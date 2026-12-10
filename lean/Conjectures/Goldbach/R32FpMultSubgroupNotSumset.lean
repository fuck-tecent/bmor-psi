import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/- Multiplicative subgroup classification of Rudnev and Tyrrell (arXiv:2607.24270).
   The argument follows Yip and Yoo (arXiv:2608.02568v2), Sections 2–4. -/

namespace FpSumsetInput

noncomputable def allUnits (p : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun x : ZMod p => IsUnit x)

noncomputable def unitImage {p : ℕ} [NeZero p] (S : Subgroup (ZMod p)ˣ) :
    Finset (ZMod p) := by
  classical
  exact Finset.univ.image (fun u : S => ((u : (ZMod p)ˣ) : ZMod p))

structure GroupFacts {p : ℕ} [NeZero p] (H : Finset (ZMod p)) where
  subgroup : Subgroup (ZMod p)ˣ
  proper : subgroup ≠ ⊤
  mem_iff : ∀ u : (ZMod p)ˣ, u ∈ subgroup ↔ (u : ZMod p) ∈ H
  image_eq : unitImage subgroup = H
  card_eq : Nat.card subgroup = H.card
  pow_eq_one : ∀ x ∈ H, x ^ H.card = 1
  twice_card_le : 2 * H.card ≤ p - 1
  three_le : 3 ≤ p

noncomputable def groupFacts {p : ℕ} [NeZero p] (hp : p.Prime) (H : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) (hOne : (1 : ZMod p) ∈ H)
    (hMul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hInv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hProper : H ≠ allUnits p) : GroupFacts H := by
  classical
  let S : Subgroup (ZMod p)ˣ := {
    carrier := {u | (u : ZMod p) ∈ H}
    one_mem' := hOne
    mul_mem' := fun {u v} hu hv => hMul u hu v hv
    inv_mem' := fun {u} hu => by
      change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ H
      rw [← ZMod.inv_coe_unit]
      exact hInv u hu }
  have memS (u : (ZMod p)ˣ) : u ∈ S ↔ (u : ZMod p) ∈ H := Iff.rfl
  have hS : S ≠ ⊤ := by
    intro heq
    apply hProper
    ext x
    simp only [allUnits, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hunit x, ?_⟩
    rintro ⟨u, rfl⟩
    apply (memS u).mp
    rw [heq]
    trivial
  have hImage : unitImage S = H := by
    ext x
    simp only [unitImage, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      exact (memS u).mp u.property
    · intro hx
      obtain ⟨u, hu⟩ := hunit x hx
      exact ⟨⟨u, (memS u).mpr (hu.symm ▸ hx)⟩, hu⟩
  have hCard : Nat.card S = H.card := by
    have hinj : Function.Injective (fun u : S => ((u : (ZMod p)ˣ) : ZMod p)) :=
      fun _ _ h => Subtype.ext (Units.ext h)
    rw [Nat.card_eq_fintype_card, ← hImage, unitImage,
      Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hPow (x : ZMod p) (hx : x ∈ H) : x ^ H.card = 1 := by
    obtain ⟨u, hu⟩ := hunit x hx
    let v : S := ⟨u, (memS u).mpr (hu.symm ▸ hx)⟩
    have h := congrArg (fun w : S => ((w : (ZMod p)ˣ) : ZMod p))
      (pow_card_eq_one' (x := v))
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one,
      Units.val_one, hCard, v, hu] using h
  have hAmbient : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hDouble : 2 * H.card ≤ p - 1 := calc
    2 * H.card = 2 * Nat.card S := by rw [hCard]
    _ ≤ S.index * Nat.card S := Nat.mul_le_mul_right _ (S.one_lt_index_of_ne_top hS)
    _ = Nat.card (ZMod p)ˣ := S.index_mul_card
    _ = p - 1 := hAmbient
  have hPos : 0 < H.card := Finset.card_pos.mpr ⟨1, hOne⟩
  exact ⟨S, hS, memS, hImage, hCard, hPow, hDouble, by omega⟩

theorem summandCases {p : ℕ} [NeZero p] {H A B : Finset (ZMod p)}
    (hOne : (1 : ZMod p) ∈ H)
    (hSum : H = ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2))) :
    A.card = 1 ∨ B.card = 1 ∨ (2 ≤ A.card ∧ 2 ≤ B.card) := by
  rw [hSum] at hOne
  obtain ⟨⟨a,b⟩, hab, _⟩ := Finset.mem_image.mp hOne
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hA : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hB : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
  omega

end FpSumsetInput

theorem fpSummandCardLe {K : Type*} [AddRightCancelSemigroup K] [DecidableEq K]
    (A B H : Finset K) (hB : B.Nonempty)
    (hH : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2)) :
    A.card ≤ H.card := by
  obtain ⟨b, hb⟩ := hB
  apply Finset.card_le_card_of_injOn (fun a : K => a + b)
  · intro a ha
    rw [hH]
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  · intro x _ y _ h
    exact add_right_cancel h

theorem fpExponentLt {K : Type*} [AddRightCancelSemigroup K] [DecidableEq K]
    (p : ℕ) (hp : 0 < p) (A B H : Finset K) (hB : B.Nonempty)
    (hH : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hproper : 2 * H.card ≤ p - 1) : H.card + A.card - 1 < p := by
  have := fpSummandCardLe A B H hB hH
  omega

-- Yip–Yoo, Lemma 2.4, equations (2.2) and (2.3), https://arxiv.org/html/2608.02568v2#S2.Thmtheorem4
private def fpLagWeight {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (a : K) : K :=
  (∏ b ∈ A.erase a, (a - b))⁻¹

private theorem fpLagWeight_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (a : K) : fpLagWeight A a ≠ 0 := by
  apply inv_ne_zero
  exact Finset.prod_ne_zero_iff.mpr
    (fun b hb => sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)

private theorem fpLagCoeff {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (hA : A.Nonempty) (P : Polynomial K)
    (hP : P.natDegree ≤ A.card - 1) :
    ∑ a ∈ A, fpLagWeight A a * P.eval a = P.coeff (A.card - 1) := by
  have hpos := Finset.card_pos.mpr hA
  have hn : P.natDegree < A.card := by omega
  have hd : P.degree < (A.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hn)
  have h := Lagrange.coeff_eq_sum (s := A) (v := (id : K → K)) (Set.injOn_id _) hd
  simpa only [id_eq, fpLagWeight, div_eq_mul_inv, mul_comm] using h.symm

private theorem fpLagMomentLt {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (hA : A.Nonempty) {j : ℕ} (hj : j < A.card - 1) :
    ∑ a ∈ A, fpLagWeight A a * a ^ j = 0 := by
  have h := fpLagCoeff A hA (Polynomial.X ^ j) (by simpa using hj.le)
  simpa [Polynomial.coeff_X_pow, Nat.ne_of_gt hj] using h

private theorem fpLagMomentTop {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (hA : A.Nonempty) :
    ∑ a ∈ A, fpLagWeight A a * a ^ (A.card - 1) = 1 := by
  simpa [Polynomial.coeff_X_pow] using
    fpLagCoeff A hA (Polynomial.X ^ (A.card - 1)) (by simp)
open Polynomial in
private theorem fpMultLocal {K : Type*} [CommRing K] (A : Finset K) (c : K → K) (b : K)
    (d α : ℕ) (hroot : ∀ a ∈ A, (a + b) ^ d = 1)
    (hmom : ∀ t < α, (∑ a ∈ A, c a * (a + b) ^ t) = if t = α - 1 then 1 else 0) :
    (X - C b) ^ α ∣ (∑ a ∈ A, C (c a) * (X + C a) ^ (d + α - 1)) - 1 := by
  apply (map_dvd_iff (taylorEquiv b)).mp
  change taylor b ((X - C b) ^ α) ∣
    taylor b ((∑ a ∈ A, C (c a) * (X + C a) ^ (d + α - 1)) - 1)
  rw [taylor_pow, taylor_X_sub_C]
  apply X_pow_dvd_iff.mpr
  intro k hk
  have hshift (a : K) : taylor b (X + C a) = X + C (a + b) := by
    rw [map_add, taylor_X, taylor_C, map_add]
    ac_rfl
  simp only [map_sub, map_sum, taylor_mul, taylor_C, taylor_pow, hshift, taylor_one,
    C_1, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_one]
  apply sub_eq_zero.mpr
  calc
    _ = (∑ a ∈ A, c a * (a + b) ^ (α - 1 - k)) * ((d + α - 1).choose k : K) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [show d + α - 1 - k = d + (α - 1 - k) by omega, pow_add, hroot a ha, one_mul, mul_assoc]
    _ = _ := by
      rw [hmom _ (by omega)]
      by_cases hz : k = 0
      · subst k
        simp
      · have ht : α - 1 - k ≠ α - 1 := by omega
        simp [ht, hz]
open Polynomial in
private theorem fpLagShiftMoment {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (b : K) {j : ℕ} (hj : j < A.card) :
    (∑ a ∈ A, fpLagWeight A a * (a + b) ^ j) =
      if j = A.card - 1 then 1 else 0 := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg : ((X + C b) ^ j).natDegree ≤ A.card - 1 := by
    rw [natDegree_pow_X_add_C]
    omega
  have h := fpLagCoeff A hA ((X + C b) ^ j) hdeg
  simp only [eval_pow, eval_add, eval_X, eval_C, coeff_X_add_C_pow] at h
  by_cases htop : j = A.card - 1
  · simpa [htop] using h
  · have hlt : j < A.card - 1 := by omega
    simpa [htop, Nat.choose_eq_zero_of_lt hlt] using h

open Polynomial in
private theorem fpMultLocalWeighted {K : Type*} [Field K] [DecidableEq K]
    (A : Finset K) (b : K) (d : ℕ) (hroot : ∀ a ∈ A, (a + b) ^ d = 1) :
    (X - C b) ^ A.card ∣
      (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ (d + A.card - 1)) - 1 :=
  fpMultLocal A (fpLagWeight A) b d A.card hroot (fun _ hj => fpLagShiftMoment A b hj)
open Polynomial in
private theorem fpLagDegree {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (d : ℕ)
    (hA : 2 ≤ A.card) (hd : 0 < d) (hp : d + A.card - 1 < p) :
    let P : Polynomial (ZMod p) := (∑ a ∈ A,
      C (fpLagWeight A a) * (X + C a) ^ (d + A.card - 1)) - 1
    P.natDegree = d ∧ P.coeff d = ((d + A.card - 1).choose d : ZMod p) ∧
      P.coeff d ≠ 0 := by
  classical
  let N := d + A.card - 1
  let P : Polynomial (ZMod p) := (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ N) - 1
  change P.natDegree = d ∧ P.coeff d = (N.choose d : ZMod p) ∧ P.coeff d ≠ 0
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have coeff_pos (k : ℕ) (hk : 0 < k) :
      P.coeff k = (∑ a ∈ A, fpLagWeight A a * a ^ (N-k)) * (N.choose k : ZMod p) := by
    simp only [P, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_one,
      ite_eq_right (Nat.ne_of_gt hk), sub_zero, Finset.sum_mul, mul_assoc]
  have htop : P.coeff d = (N.choose d : ZMod p) := by
    rw [coeff_pos d hd, show N-d = A.card-1 by dsimp [N]; omega,
      fpLagMomentTop A hne, one_mul]
  have hnonzero : P.coeff d ≠ 0 := by
    rw [htop, Ne, ZMod.natCast_eq_zero_iff]
    intro hchoose
    have hdN : d ≤ N := by dsimp [N]; omega
    have hfac : p ∣ N.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hdN]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hchoose _) _
    exact (Nat.not_le.mpr hp) ((Fact.out : p.Prime).dvd_factorial.mp hfac)
  have hle : P.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have hsmall : N-k < A.card-1 := by dsimp [N]; omega
    rw [coeff_pos k (by omega), fpLagMomentLt A hne hsmall, zero_mul]
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hle hnonzero, htop, hnonzero⟩

open Polynomial

theorem fpCardOfMultiplicity {K : Type*} [Field K] [DecidableEq K]
    (A B H : Finset K) (P : Polynomial K)
    (hH : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hP : P ≠ 0) (hdegree : P.natDegree = H.card)
    (hroot : ∀ b ∈ B, (X - C b) ^ A.card ∣ P) :
    H.card = A.card * B.card ∧ Set.InjOn (fun x : K × K => x.1 + x.2) ↑(A ×ˢ B) := by
  have hm : A.card • B.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro b
    rw [Multiset.count_nsmul]
    by_cases hb : b ∈ B
    · rw [Multiset.count_eq_one_of_mem B.nodup hb, Nat.mul_one, Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff hP).mpr (hroot b hb)
    · rw [Multiset.count_eq_zero.mpr hb, Nat.mul_zero]
      exact Nat.zero_le _
  have hl : A.card * B.card ≤ H.card := by
    calc
      _ = (A.card • B.val).card := (Multiset.card_nsmul _ _).symm
      _ ≤ P.roots.card := Multiset.card_le_card hm
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = _ := hdegree
  have hu : H.card ≤ A.card * B.card := by
    rw [hH, ← Finset.card_product]
    exact Finset.card_image_le
  have he := Nat.le_antisymm hu hl
  refine ⟨he, Finset.injOn_of_card_image_eq ?_⟩
  rw [← hH, Finset.card_product, he]
open Polynomial in
private theorem fpMultFactor {K : Type*} [Field K] (B : Finset K) (Ψ : K[X]) (α : ℕ)
    (_hΨ : Ψ ≠ 0) (hloc : ∀ b ∈ B, (X - C b) ^ α ∣ Ψ)
    (hdeg : Ψ.natDegree = α * B.card) :
    Ψ = C Ψ.leadingCoeff * (∏ b ∈ B, (X - C b)) ^ α := by
  have hm : (∏ b ∈ B, (X - C b)).Monic := monic_prod_X_sub_C id B
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hm.pow α)
  · rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime _ hloc
    intro a _ b _ hab
    exact (pairwise_coprime_X_sub_C (s := id) Function.injective_id hab).pow
  · have hd : (∏ b ∈ B, (X - C b)).natDegree = B.card :=
      natDegree_finsetProd_X_sub_C_eq_card B id
    rw [hdeg, hm.natDegree_pow, hd]
namespace FpSumsetInput

theorem GroupFacts.sum_pow_eq_zero {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)}
    (F : GroupFacts H) {j : ℕ} (hj0 : 0 < j) (hj : j < H.card) :
    ∑ x ∈ H, x ^ j = 0 := by
  classical
  have hjS : j < Fintype.card F.subgroup := by
    rwa [← Nat.card_eq_fintype_card, F.card_eq]
  rw [← F.image_eq, unitImage, Finset.sum_image]
  · exact FiniteField.sum_subgroup_pow_eq_zero (G := F.subgroup) hj0.ne' hjS
  · intro u _ v _ huv
    exact Subtype.ext (Units.ext huv)

end FpSumsetInput

private theorem fpPowerSumConvolution {K : Type*} [CommSemiring K] [DecidableEq K]
    (A B H : Finset K) (hH : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1 + x.2) ↑(A ×ˢ B)) (j : ℕ) :
    (∑ x ∈ H, x ^ j) =
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : K) * (∑ a ∈ A, a ^ i) * (∑ b ∈ B, b ^ (j - i)) := by
  calc
    _ = ∑ x ∈ A ×ˢ B, (x.1 + x.2) ^ j := by rw [hH, Finset.sum_image hinj]
    _ = ∑ i ∈ Finset.range (j + 1), ∑ x ∈ A ×ˢ B,
          x.1 ^ i * x.2 ^ (j - i) * (j.choose i : K) := by
      simp_rw [add_pow]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ a ∈ A, ∑ b ∈ B, ((j.choose i : K) * a ^ i) * b ^ (j - i) := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ac_rfl
        _ = _ := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]

private theorem fpFirstPowerSum {K : Type*} [CommSemiring K] [DecidableEq K]
    (A B H : Finset K) (hH : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1 + x.2) ↑(A ×ˢ B)) :
    (∑ x ∈ H, x) = (B.card : K) * (∑ a ∈ A, a) + (A.card : K) * (∑ b ∈ B, b) := by
  simpa [Finset.sum_range_succ, add_comm, mul_comm] using fpPowerSumConvolution A B H hH hinj 1

private theorem fpFirstMoments_zero_iff {K : Type*} [Field K] [DecidableEq K]
    (A B H : Finset K) (hH : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1 + x.2) ↑(A ×ˢ B))
    (hα : (A.card : K) ≠ 0) (hβ : (B.card : K) ≠ 0) (hs : ∑ x ∈ H, x = 0) :
    (∑ a ∈ A, a) = 0 ↔ (∑ b ∈ B, b) = 0 := by
  have h := (fpFirstPowerSum A B H hH hinj).symm.trans hs
  constructor
  · intro hA
    rw [hA, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hα
  · intro hB
    rw [hB, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hβ
open Polynomial in
private theorem fpHansonPetridis {p : ℕ} [Fact p.Prime] (H A B : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) (hOne : (1 : ZMod p) ∈ H)
    (hMul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hInv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hProper : H ≠ FpSumsetInput.allUnits p)
    (hSum : H = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    let N := H.card + A.card - 1
    let Ψ := (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ N) - 1
    H.card = A.card * B.card ∧
      Set.InjOn (fun x : ZMod p × ZMod p => x.1 + x.2) ↑(A ×ˢ B) ∧
      Ψ = C (N.choose H.card : ZMod p) * (∏ b ∈ B, (X - C b)) ^ A.card ∧
      ∀ j : ℕ, 0 < j → j < H.card →
        (∑ i ∈ Finset.range (j + 1),
          (j.choose i : ZMod p) * (∑ a ∈ A, a ^ i) * (∑ b ∈ B, b ^ (j - i))) = 0 := by
  classical
  intro N Ψ
  have hp : p.Prime := Fact.out
  let g := FpSumsetInput.groupFacts hp H hunit hOne hMul hInv hProper
  have hpos : 0 < H.card := Finset.card_pos.mpr ⟨1, hOne⟩
  have hbound : N < p :=
    fpExponentLt p hp.pos A B H (Finset.card_pos.mp (by omega)) hSum g.twice_card_le
  obtain ⟨hdeg, hcoeff, hnon⟩ := fpLagDegree A H.card hA hpos hbound
  have hΨ : Ψ ≠ 0 := by
    intro hz
    apply hnon
    change Ψ.coeff H.card = 0
    rw [hz, coeff_zero]
  have hl b (hb : b ∈ B) : (X - C b) ^ A.card ∣ Ψ := by
    apply fpMultLocalWeighted
    intro a ha
    apply g.pow_eq_one
    rw [hSum]
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  obtain ⟨hcard, hinj⟩ := fpCardOfMultiplicity A B H Ψ hSum hΨ hdeg hl
  have hlead : Ψ.leadingCoeff = (N.choose H.card : ZMod p) := by
    change Ψ.coeff Ψ.natDegree = _
    rw [show Ψ.natDegree = H.card from hdeg]
    exact hcoeff
  refine ⟨hcard, hinj, ?_, ?_⟩
  · exact (fpMultFactor B Ψ A.card hΨ hl (hdeg.trans hcard)).trans (by rw [hlead])
  · intro j hj0 hj
    exact (fpPowerSumConvolution A B H hSum hinj j).symm.trans (g.sum_pow_eq_zero hj0 hj)

open Polynomial in
private theorem fpJetMulTwo {K : Type*} [CommSemiring K] (P Q : Polynomial K) :
    (P*Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 +
      P.coeff 2 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j) 2]
  simp [Finset.sum_range_succ]

open Polynomial in
private theorem fpJetLow {K : Type*} [CommSemiring K] (Q : Polynomial K) (t : ℕ) :
    (Q^(t+2)).coeff 0 = Q.coeff 0 ^ (t+2) ∧
    (Q^(t+2)).coeff 1 = ((t+2 : ℕ) : K) * Q.coeff 0 ^ (t+1) * Q.coeff 1 ∧
    (Q^(t+2)).coeff 2 = ((t+2 : ℕ) : K) * Q.coeff 0 ^ (t+1) * Q.coeff 2 +
      ((t+2).choose 2 : K) * Q.coeff 0 ^ t * Q.coeff 1 ^ 2 := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [pow_two, mul_coeff_zero, mul_coeff_one, fpJetMulTwo] <;> ring
  | succ t ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hbin : ((t.succ+2).choose 2 : K) =
        ((t+2 : ℕ) : K) + ((t+2).choose 2 : K) := by
      rw [show t.succ + 2 = (t+2)+1 by rfl, Nat.choose_succ_succ' (t+2) 1,
        Nat.choose_one_right, Nat.cast_add]
    have hpow : Q ^ (t.succ + 2) = Q ^ (t+2) * Q := pow_succ Q (t+2)
    rw [hpow, mul_coeff_zero, mul_coeff_one, fpJetMulTwo, h0, h1, h2, hbin]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Nat.cast_succ, pow_succ] <;> ring

open Polynomial in
private theorem fpJetPower {K : Type*} [CommSemiring K] (P : Polynomial K)
    (hP : P.coeff 0 = 0) (m : ℕ) (hm : 2 ≤ m) :
    (P^m).coeff m = P.coeff 1 ^ m ∧
    (P^m).coeff (m+1) = (m : K) * P.coeff 1 ^ (m-1) * P.coeff 2 ∧
    (P^m).coeff (m+2) = (m : K) * P.coeff 1 ^ (m-1) * P.coeff 3 +
      (m.choose 2 : K) * P.coeff 1 ^ (m-2) * P.coeff 2 ^ 2 := by
  have hsplit : P = P.divX * X := by simpa [hP] using (divX_mul_X_add P).symm
  have shift (j : ℕ) : (P^m).coeff (m+j) = (P.divX^m).coeff j := calc
    _ = ((P.divX * X)^m).coeff (m+j) :=
      congrArg (fun T : Polynomial K => (T^m).coeff (m+j)) hsplit
    _ = _ := by rw [mul_pow, Nat.add_comm m j, coeff_mul_X_pow]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t+2 := ⟨m-2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := fpJetLow P.divX t
  exact ⟨by simpa using (shift 0).trans h0, by simpa using (shift 1).trans h1,
    by simpa using (shift 2).trans h2⟩

section

open Polynomial

private theorem fpShiftedSumCoeff {K : Type*} [CommRing K] (A : Finset K) (c : K → K)
    (b : K) (N j : ℕ) (hj : j ≠ 0) :
    (taylor b ((∑ a ∈ A, C (c a) * (X + C a) ^ N) - 1)).coeff j =
      (N.choose j : K) * ∑ a ∈ A, c a * (a + b) ^ (N - j) := by
  have hshift (a : K) : taylor b (X + C a) = X + C (a + b) := by
    rw [map_add, taylor_X, taylor_C, map_add]
    ac_rfl
  simp only [map_sub, map_sum, taylor_mul, taylor_C, taylor_pow, hshift, taylor_one, C_1,
    coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_one, hj, ite_false, sub_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl

private theorem fpLeftJet {K : Type*} [Field K] (A : Finset K) (c : K → K) (b : K)
    (d α k : ℕ) (hα : 0 < α) (hk : k + 1 ≤ d) (hroot : ∀ a ∈ A, (a + b) ^ d = 1) :
    (taylor b ((∑ a ∈ A, C (c a) * (X + C a) ^ (d + α - 1)) - 1)).coeff (α + k) =
      ((d + α - 1).choose (α + k) : K) * ∑ a ∈ A, c a / (a + b) ^ (k + 1) := by
  rw [fpShiftedSumCoeff A c b _ _ (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hx : a + b ≠ 0 := by
    intro hz
    have hr := hroot a ha
    rw [hz, zero_pow (by omega : d ≠ 0)] at hr
    exact zero_ne_one hr
  apply (eq_div_iff (pow_ne_zero _ hx)).mpr
  rw [mul_assoc, ← pow_add, show d + α - 1 - (α + k) + (k + 1) = d by omega,
    hroot a ha, mul_one]

private theorem fpLeftJetAll {K : Type*} [Field K] (A : Finset K) (c : K → K) (b : K)
    (d α k : ℕ) (hα : 0 < α) (hroot : ∀ a ∈ A, (a + b) ^ d = 1) :
    (taylor b ((∑ a ∈ A, C (c a) * (X + C a) ^ (d + α - 1)) - 1)).coeff (α + k) =
      ((d + α - 1).choose (α + k) : K) * ∑ a ∈ A, c a / (a + b) ^ (k + 1) := by
  by_cases hk : k + 1 ≤ d
  · exact fpLeftJet A c b d α k hα hk hroot
  · rw [fpShiftedSumCoeff A c b _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

end

section

open Polynomial

private noncomputable def fpPartialG {K : Type*} [Field K] (A : Finset K) : K[X] :=
  ∏ a ∈ A, (X + C a)

private theorem fpPartialG_split {K : Type*} [Field K] [DecidableEq K] (A : Finset K)
    {a : K} (ha : a ∈ A) : fpPartialG A = (X + C a) * fpPartialG (A.erase a) :=
  (Finset.mul_prod_erase A (fun t => X + C t) ha).symm

private theorem fpPartialPoly {K : Type*} [Field K] [DecidableEq K] (A : Finset K)
    (hA : A.Nonempty) :
    (∑ a ∈ A, C (fpLagWeight A a) * fpPartialG (A.erase a)) = C ((-1 : K) ^ (A.card - 1)) := by
  have hfactor (a t : K) : C (a - t)⁻¹ * (X + C t) =
      (-1 : K[X]) * Lagrange.basisDivisor (-a) (-t) := by
    simp [Lagrange.basisDivisor]
    rw [show -a + t = -(a - t) by ring, inv_neg, map_neg, neg_mul, neg_neg]
  have hterm (a : K) (ha : a ∈ A) : C (fpLagWeight A a) * fpPartialG (A.erase a) =
      C ((-1 : K) ^ (A.card - 1)) * Lagrange.basis A (fun t => -t) a := by
    calc
      _ = ∏ t ∈ A.erase a, (C (a - t)⁻¹ * (X + C t)) := by
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]
        rfl
      _ = ∏ t ∈ A.erase a, ((-1 : K[X]) * Lagrange.basisDivisor (-a) (-t)) :=
        Finset.prod_congr rfl fun t _ => hfactor a t
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem ha]
        simp only [map_pow, map_neg, map_one, Lagrange.basis]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Lagrange.sum_basis (fun _ _ _ _ h => neg_injective h) hA, mul_one]

private theorem fpPartialOne {K : Type*} [Field K] [DecidableEq K] (A : Finset K)
    (hA : A.Nonempty) (b : K) (hb : ∀ a ∈ A, a + b ≠ 0) :
    (∑ a ∈ A, fpLagWeight A a / (a + b)) * (fpPartialG A).eval b = (-1 : K) ^ (A.card - 1) := by
  have h := congrArg (Polynomial.eval b) (fpPartialPoly A hA)
  simp only [eval_finsetSum, eval_mul, eval_C] at h
  rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun a ha => ?_).trans h
  rw [fpPartialG_split A ha, eval_mul, eval_add, eval_X, eval_C, add_comm b a]
  field_simp [hb a ha]

private theorem fpPartialTwo {K : Type*} [Field K] [DecidableEq K] (A : Finset K)
    (hA : A.Nonempty) (b : K) (hb : ∀ a ∈ A, a + b ≠ 0) :
    (∑ a ∈ A, fpLagWeight A a / (a + b) ^ 2) * (fpPartialG A).eval b =
      (∑ a ∈ A, fpLagWeight A a / (a + b)) * (fpPartialG A).derivative.eval b := by
  have hdiff := congrArg (fun P : K[X] => P.derivative.eval b) (fpPartialPoly A hA)
  simp only [map_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C, derivative_C,
    eval_zero] at hdiff
  have hterm (a : K) (ha : a ∈ A) :
      fpLagWeight A a / (a + b) * (fpPartialG A).derivative.eval b =
      fpLagWeight A a / (a + b) ^ 2 * (fpPartialG A).eval b +
        fpLagWeight A a * (fpPartialG (A.erase a)).derivative.eval b := by
    rw [fpPartialG_split A ha]
    simp only [derivative_mul, map_add, derivative_X, derivative_C, add_zero,
      one_mul, eval_add, eval_mul, eval_X, eval_C, add_comm b a]
    field_simp [hb a ha]
  symm
  calc
    _ = ∑ a ∈ A, (fpLagWeight A a / (a + b) * (fpPartialG A).derivative.eval b) :=
      Finset.sum_mul _ _ _
    _ = ∑ a ∈ A, (fpLagWeight A a / (a + b) ^ 2 * (fpPartialG A).eval b +
        fpLagWeight A a * (fpPartialG (A.erase a)).derivative.eval b) := Finset.sum_congr rfl hterm
    _ = _ := by rw [Finset.sum_add_distrib, hdiff, add_zero, Finset.sum_mul]

end


open Polynomial

private theorem fpTaylorSecond {K : Type*} [CommRing K] (P : K[X]) (b : K) :
    2 * (taylor b P).coeff 2 = P.derivative.derivative.eval b := by
  rw [← taylor_coeff_one, taylor_derivative, coeff_derivative]
  push_cast
  ring

private theorem fpChooseStep {K : Type*} [CommSemiring K] (m d : ℕ) (hd : 0 < d) :
    (((d + m - 1).choose (m + 1) : ℕ) : K) * ((m : K) + 1) =
      ((d + m - 1).choose m : K) * ((d - 1 : ℕ) : K) := by
  have h := Nat.choose_succ_right_eq (d + m - 1) m
  rw [show d + m - 1 - m = d - 1 by omega] at h
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → K) h

private theorem fpSecondOrderElim {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (k₀ k₁ L D s₁ s₂ f₁ f₂ g₀ g₁ : K)
    (hz : L * f₁ ^ m ≠ 0)
    (h₀ : k₀ * s₁ = L * f₁ ^ m)
    (h₁ : 2 * k₁ * s₂ = L * (m : K) * f₁ ^ (m - 1) * f₂)
    (hg : s₂ * g₀ = s₁ * g₁)
    (hc : k₁ * ((m : K) + 1) = k₀ * D) :
    2 * D * f₁ * g₁ = (m : K) * ((m : K) + 1) * g₀ * f₂ := by
  apply mul_left_cancel₀ hz
  have hpow : f₁ ^ (m - 1) * f₁ = f₁ ^ m := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  calc
    _ = 2 * (k₀ * D) * (s₁ * g₁) * f₁ := by rw [← h₀]; ring
    _ = ((2 * k₁) * s₂) * ((m : K) + 1) * g₀ * f₁ := by rw [← hc, ← hg]; ring
    _ = L * (f₁ ^ (m - 1) * f₁) * ((m : K) * ((m : K) + 1) * g₀ * f₂) := by
      rw [h₁]; ring
    _ = _ := by rw [hpow]

open Polynomial in
private theorem fpSimpleRoot {K : Type*} [Field K] [DecidableEq K]
    (B : Finset K) (b : K) (hb : b ∈ B) :
    let F := ∏ x ∈ B, (X - C x)
    F.eval b = 0 ∧ F.derivative.eval b ≠ 0 := by
  intro F
  let Q := ∏ x ∈ B.erase b, (X - C x)
  have hF : F = (X - C b) * Q := (Finset.mul_prod_erase B _ hb).symm
  have hn : Q.eval b ≠ 0 := by
    dsimp [Q]
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    simpa using sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm
  rw [hF, derivative_mul]
  simpa using hn

open Polynomial in
private theorem fpSecondAtRoot {K : Type*} [Field K] [DecidableEq K]
    (A B : Finset K) (d : ℕ) (hA : 2 ≤ A.card) (hd : 2 ≤ d) (L : K) (hL : L ≠ 0)
    (b : K) (hb : b ∈ B) (hroot : ∀ a ∈ A, (a + b) ^ d = 1)
    (hfactor : (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ (d + A.card - 1)) - 1 =
      C L * (∏ x ∈ B, (X - C x)) ^ A.card) :
    let F := ∏ x ∈ B, (X - C x)
    let G := fpPartialG A
    2 * ((d - 1 : ℕ) : K) * F.derivative.eval b * G.derivative.eval b =
      (A.card : K) * ((A.card : K) + 1) * G.eval b * F.derivative.derivative.eval b := by
  classical
  intro F G
  let N := d + A.card - 1
  let Ψ := (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ N) - 1
  have hsplit : Ψ = C L * F ^ A.card := hfactor
  obtain ⟨hb₀, hb₁⟩ := fpSimpleRoot B b hb
  have hj := fpJetPower (taylor b F) (by rw [taylor_coeff_zero]; exact hb₀) A.card hA
  have hright (j : ℕ) :
      (taylor b Ψ).coeff j = L * ((taylor b F) ^ A.card).coeff j := by
    rw [hsplit, taylor_mul, taylor_C, taylor_pow, coeff_C_mul]
  let s₁ := ∑ a ∈ A, fpLagWeight A a / (a + b)
  let s₂ := ∑ a ∈ A, fpLagWeight A a / (a + b) ^ 2
  have hzero : (N.choose A.card : K) * s₁ = L * F.derivative.eval b ^ A.card := by
    calc
      _ = (taylor b Ψ).coeff A.card := by
        simpa only [Nat.add_zero, Nat.zero_add, pow_one, s₁, N, Ψ] using
          (fpLeftJet A (fpLagWeight A) b d A.card 0 (by omega) (by omega) hroot).symm
      _ = _ := by rw [hright, hj.1, taylor_coeff_one]
  have hone : (N.choose (A.card + 1) : K) * s₂ =
      L * ((A.card : K) * F.derivative.eval b ^ (A.card - 1) * (taylor b F).coeff 2) := by
    calc
      _ = (taylor b Ψ).coeff (A.card + 1) := by
        exact (fpLeftJet A (fpLagWeight A) b d A.card 1 (by omega) hd hroot).symm
      _ = _ := by rw [hright, hj.2.1, taylor_coeff_one]
  have hunit (a : K) (ha : a ∈ A) : a + b ≠ 0 := by
    intro h
    have he := hroot a ha
    rw [h, zero_pow (by omega : d ≠ 0)] at he
    exact zero_ne_one he
  apply fpSecondOrderElim (K := K) A.card (by omega) (N.choose A.card) (N.choose (A.card + 1)) L _
    s₁ s₂ _ _ _ _ (mul_ne_zero hL (pow_ne_zero _ hb₁)) hzero
  · calc
      _ = 2 * ((N.choose (A.card + 1) : K) * s₂) := by ring
      _ = L * (A.card : K) * F.derivative.eval b ^ (A.card - 1) *
            (2 * (taylor b F).coeff 2) := by rw [hone]; ring
      _ = _ := by rw [fpTaylorSecond]
  · exact fpPartialTwo A (Finset.card_pos.mp (by omega)) b hunit
  · exact fpChooseStep A.card d (by omega)

section

open Polynomial

private noncomputable def fpMirrorF {K : Type*} [Field K] (T : Finset K) : K[X] :=
  ∏ t ∈ T, (X - C t)

private theorem fpMirrorRoots {K : Type*} [Field K] [DecidableEq K] (T : Finset K) :
    fpPartialG T = fpMirrorF (T.image (fun t => -t)) := by
  unfold fpPartialG fpMirrorF
  rw [Finset.prod_image (fun _ _ _ _ h => neg_injective h)]
  simp only [map_neg, sub_neg_eq_add]

private theorem fpMirrorComp {K : Type*} [Field K] (T : Finset K) :
    (fpMirrorF T).comp (-X) = C ((-1 : K) ^ T.card) * fpPartialG T := by
  unfold fpMirrorF fpPartialG
  rw [prod_comp]
  have h (t : K) : -(X : K[X]) - C t = (-1 : K[X]) * (X + C t) := by ring
  simp only [sub_comp, X_comp, C_comp, h, Finset.prod_mul_distrib, Finset.prod_const,
    map_pow, map_neg, map_one]

private theorem fpMirrorEval {K : Type*} [Field K] (T : Finset K) (b : K) :
    (fpMirrorF T).eval (-b) = (-1 : K) ^ T.card * (fpPartialG T).eval b ∧
    (fpMirrorF T).derivative.eval (-b) = -((-1 : K) ^ T.card * (fpPartialG T).derivative.eval b) ∧
    (fpMirrorF T).derivative.derivative.eval (-b) =
      (-1 : K) ^ T.card * (fpPartialG T).derivative.derivative.eval b := by
  have h0 := fpMirrorComp T
  have h1 := congrArg (fun P : K[X] => P.derivative) h0
  simp only [derivative_comp, map_neg, derivative_X, neg_one_mul, derivative_C_mul] at h1
  have h1' := neg_eq_iff_eq_neg.mp h1
  have h2 := congrArg (fun P : K[X] => P.derivative) h1'
  simp only [derivative_comp, map_neg, derivative_X, neg_one_mul, derivative_C_mul, neg_inj] at h2
  exact ⟨by simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using congrArg (eval b) h0,
    by simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using congrArg (eval b) h1',
    by simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using congrArg (eval b) h2⟩

private theorem fpMirrorSecond {K : Type*} [Field K] [DecidableEq K] (A B : Finset K)
    (cB cD : K) (hswap : ∀ a ∈ A,
      cB * (fpPartialG B).eval a * (fpMirrorF A).derivative.derivative.eval a =
      cD * (fpMirrorF A).derivative.eval a * (fpPartialG B).derivative.eval a) :
    ∀ z ∈ A.image (fun a => -a),
      cB * (fpMirrorF B).eval z * (fpPartialG A).derivative.derivative.eval z =
      cD * (fpMirrorF B).derivative.eval z * (fpPartialG A).derivative.eval z := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hb0, hb1, _⟩ := fpMirrorEval B a
  obtain ⟨_, ha1, ha2⟩ := fpMirrorEval A (-a)
  simp only [neg_neg] at ha1 ha2
  have h := hswap a ha
  rw [ha2, ha1] at h
  rw [hb0, hb1]
  apply mul_left_cancel₀ (pow_ne_zero A.card (show (-1 : K) ≠ 0 by simp))
  linear_combination ((-1 : K) ^ B.card) * h

end


open Polynomial in
private theorem fpSecondGlobal {K : Type*} [Field K] [DecidableEq K]
    (B Z : Finset K) (F G : K[X])
    (hF : F = ∏ b ∈ B, (X - C b)) (hG : G = ∏ z ∈ Z, (X - C z))
    (hB : 2 ≤ B.card) (hZ : 2 ≤ Z.card) (hdis : Disjoint B Z)
    (cA cB cD : K)
    (hBlocal : ∀ b ∈ B, cA * G.eval b * F.derivative.derivative.eval b =
      cD * F.derivative.eval b * G.derivative.eval b)
    (hZlocal : ∀ z ∈ Z, cB * F.eval z * G.derivative.derivative.eval z =
      cD * F.derivative.eval z * G.derivative.eval z) :
    C cA * G * F.derivative.derivative + C cB * F * G.derivative.derivative =
      C cD * F.derivative * G.derivative := by
  have hf : F.natDegree = B.card := hF ▸ natDegree_finsetProd_X_sub_C_eq_card B id
  have hg : G.natDegree = Z.card := hG ▸ natDegree_finsetProd_X_sub_C_eq_card Z id
  have hf' := natDegree_derivative_le F
  have hg' := natDegree_derivative_le G
  have hf'' := natDegree_derivative_le F.derivative
  have hg'' := natDegree_derivative_le G.derivative
  have hmul (c : K) (P Q : K[X]) :
      (C c * P * Q).natDegree ≤ P.natDegree + Q.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_C_mul_le c P) _)
  have h₁ := hmul cA G F.derivative.derivative
  have h₂ := hmul cB F G.derivative.derivative
  have h₃ := hmul cD F.derivative G.derivative
  have bound (P : K[X]) (hp : P.natDegree < B.card + Z.card) :
      P.degree < ((B ∪ Z).card : WithBot ℕ) := by
    rw [Finset.card_union_of_disjoint hdis]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  apply eq_of_degrees_lt_of_eval_finset_eq (B ∪ Z)
  · apply bound
    have hsum := natDegree_add_le (C cA * G * F.derivative.derivative)
      (C cB * F * G.derivative.derivative)
    omega
  · apply bound
    omega
  · intro x hx
    simp only [eval_add, eval_mul, eval_C]
    rcases Finset.mem_union.mp hx with hb | hz
    · have hzero : F.eval x = 0 := by
        rw [hF, eval_prod]
        exact Finset.prod_eq_zero hb (by simp)
      rw [hzero, mul_zero, zero_mul, add_zero]
      exact hBlocal x hb
    · have hzero : G.eval x = 0 := by
        rw [hG, eval_prod]
        exact Finset.prod_eq_zero hz (by simp)
      rw [hzero, mul_zero, zero_mul, zero_add]
      exact hZlocal x hz

open Polynomial

private theorem fpSwapSum {K : Type*} [AddCommSemigroup K] [DecidableEq K]
    (A B H : Finset K) (h : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2)) :
    H = (B ×ˢ A).image (fun x : K × K => x.1 + x.2) := by
  rw [h]
  ext x
  constructor <;> intro hx <;> obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hx <;>
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab <;>
    exact Finset.mem_image.mpr ⟨(b,a), Finset.mem_product.mpr ⟨hb,ha⟩, add_comm b a⟩

private theorem fpInputsLocal {p : ℕ} [Fact p.Prime] (H A B : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) (hOne : (1 : ZMod p) ∈ H)
    (hMul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hInv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hProper : H ≠ FpSumsetInput.allUnits p)
    (hSum : H = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (b : ZMod p) (hb : b ∈ B) :
    ((A.card : ZMod p) * (A.card + 1)) * (fpPartialG A).eval b *
      (fpMirrorF B).derivative.derivative.eval b =
      (2 * ((H.card - 1 : ℕ) : ZMod p)) * (fpMirrorF B).derivative.eval b *
        (fpPartialG A).derivative.eval b := by
  let g := FpSumsetInput.groupFacts Fact.out H hunit hOne hMul hInv hProper
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hd := hA.trans (fpSummandCardLe A B H hBne hSum)
  have hlt := fpExponentLt p (Fact.out : p.Prime).pos A B H hBne hSum g.twice_card_le
  have hpos : 0 < H.card := by omega
  obtain ⟨_, hcoeff, hne⟩ := fpLagDegree A H.card hA hpos hlt
  rw [hcoeff] at hne
  obtain ⟨_, _, hf, _⟩ := fpHansonPetridis H A B hunit hOne hMul hInv hProper hSum hA hB
  have hr (a : ZMod p) (ha : a ∈ A) : (a + b) ^ H.card = 1 := by
    apply g.pow_eq_one
    rw [hSum]
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  exact (fpSecondAtRoot A B H.card hA hd _ hne b hb hr hf).symm

private theorem fpDifferentialIdentity {p : ℕ} [Fact p.Prime] (H A B : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) (hOne : (1 : ZMod p) ∈ H)
    (hMul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hInv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hProper : H ≠ FpSumsetInput.allUnits p)
    (hSum : H = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    let F := fpMirrorF B
    let G := fpPartialG A
    C ((A.card : ZMod p) * (A.card + 1)) * G * F.derivative.derivative +
      C ((B.card : ZMod p) * (B.card + 1)) * F * G.derivative.derivative =
      C (2 * ((H.card - 1 : ℕ) : ZMod p)) * F.derivative * G.derivative := by
  classical
  intro F G
  let Z := A.image (fun a => -a)
  have hZ : Z.card = A.card := Finset.card_image_of_injective _ neg_injective
  have hdis : Disjoint B Z := by
    refine Finset.disjoint_left.mpr (fun b hb hz => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have hh : a + -a ∈ H := by
      rw [hSum]
      exact Finset.mem_image.mpr ⟨(a,-a), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
    exact (hunit _ hh).ne_zero (add_neg_cancel a)
  apply fpSecondGlobal B Z F G rfl (fpMirrorRoots A) hB (hZ ▸ hA) hdis
  · exact fpInputsLocal H A B hunit hOne hMul hInv hProper hSum hA hB
  · exact fpMirrorSecond A B _ _ (fpInputsLocal H B A hunit hOne hMul hInv hProper
      (fpSwapSum A B H hSum) hB hA)

private theorem fpCenter {K : Type*} [Field K] [DecidableEq K]
    (A B H : Finset K) (hSum : H = (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1 + x.2) ↑(A ×ˢ B))
    (hα : (A.card : K) ≠ 0) (hs : ∑ x ∈ H, x = 0) :
    let t : K := -(∑ a ∈ A, a) / (A.card : K)
    let U := A.image (fun a => a + t)
    let V := B.image (fun b => b - t)
    U.card = A.card ∧ V.card = B.card ∧
      H = (U ×ˢ V).image (fun x : K × K => x.1 + x.2) ∧
      Set.InjOn (fun x : K × K => x.1 + x.2) ↑(U ×ˢ V) ∧
      (∑ u ∈ U, u) = 0 ∧ (∑ v ∈ V, v) = 0 := by
  let t : K := -(∑ a ∈ A, a) / (A.card : K)
  let U := A.image (fun a => a + t)
  let V := B.image (fun b => b - t)
  have hinjA : Function.Injective (fun a : K => a + t) := fun _ _ h => add_right_cancel h
  have hinjB : Function.Injective (fun b : K => b - t) := by
    intro b b' h
    apply add_right_cancel (b := -t)
    simpa only [sub_eq_add_neg] using h
  have hU : U.card = A.card := Finset.card_image_of_injective A hinjA
  have hV : V.card = B.card := Finset.card_image_of_injective B hinjB
  have hnew : H = (U ×ˢ V).image (fun x : K × K => x.1 + x.2) := by
    rw [hSum]
    ext z
    constructor
    · intro hz
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      refine Finset.mem_image.mpr ⟨(a + t, b - t), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      · change (a + t) + (b - t) = a + b
        ring
    · intro hz
      obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      change a + b = (a + t) + (b - t)
      ring
  have hunique : Set.InjOn (fun x : K × K => x.1 + x.2) ↑(U ×ˢ V) := by
    apply Finset.injOn_of_card_image_eq
    rw [← hnew, hSum, Finset.card_image_of_injOn hinj, Finset.card_product,
      Finset.card_product, hU, hV]
  have hzeroU : (∑ u ∈ U, u) = 0 := by
    have hc : (A.card : K) * t = -(∑ a ∈ A, a) := by
      dsimp [t]
      rw [mul_comm, div_mul_cancel₀ _ hα]
    calc
      (∑ u ∈ U, u) = ∑ a ∈ A, (a + t) := Finset.sum_image hinjA.injOn
      _ = (∑ a ∈ A, a) + (A.card : K) * t := by simp [Finset.sum_add_distrib]
      _ = 0 := by rw [hc, add_neg_cancel]
  have hzeroV := (fpFirstPowerSum U V H hnew hunique).symm.trans hs
  rw [hzeroU, mul_zero, zero_add, hU] at hzeroV
  exact ⟨hU, hV, hnew, hunique, hzeroU, (mul_eq_zero.mp hzeroV).resolve_left hα⟩

open Polynomial in
private theorem fpMomentsDetermineWeights {K : Type*} [Field K] [DecidableEq K]
    (T : Finset K) (w : K → K)
    (hmom : ∀ j < T.card, ∑ t ∈ T, w t * t ^ j = 0)
    {a : K} (ha : a ∈ T) : w a = 0 := by
  let P := Lagrange.basis T (id : K → K) a
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hdegree : P.natDegree < T.card := by
    change (Lagrange.basis T id a).natDegree < T.card
    rw [Lagrange.natDegree_basis (Set.injOn_id _) ha]
    omega
  have hisolate : ∑ t ∈ T, w t * P.eval t = w a := by
    rw [Finset.sum_eq_single a]
    · have he : P.eval a = 1 := Lagrange.eval_basis_self (Set.injOn_id _) ha
      rw [he, mul_one]
    · intro b hb hba
      have he : P.eval b = 0 := Lagrange.eval_basis_of_ne (v := id) hba.symm hb
      rw [he, mul_zero]
    · exact fun h => (h ha).elim
  calc
    w a = ∑ t ∈ T, w t * P.eval t := hisolate.symm
    _ = ∑ j ∈ Finset.range T.card, P.coeff j * ∑ t ∈ T, w t * t ^ j := by
      simp_rw [Polynomial.eval_eq_sum_range' hdegree, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t _
      ac_rfl
    _ = 0 := Finset.sum_eq_zero (fun j hj => by
      rw [hmom j (Finset.mem_range.mp hj), mul_zero])

private theorem fpExistsNonzeroPowerSum {K : Type*} [Field K] [DecidableEq K]
    (T : Finset K) (hT : 2 ≤ T.card) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ T.card ∧ ∑ t ∈ T, t ^ j ≠ 0 := by
  classical
  by_contra! h
  have hmom (j : ℕ) (hj : j < T.card) : ∑ t ∈ T, t * t ^ j = 0 := by
    simpa only [pow_succ'] using h (j+1) (by omega) (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hT
  exact hab ((fpMomentsDetermineWeights T id hmom ha).trans
    (fpMomentsDetermineWeights T id hmom hb).symm)

private theorem fpConvolutionEnds {K : Type*} [CommSemiring K] (A B : Finset K)
    {j : ℕ} (hj : 0 < j) (hlow : ∀ i, 1 ≤ i → i < j → ∑ a ∈ A, a^i = 0) :
    (∑ i ∈ Finset.range (j+1),
      (j.choose i : K) * (∑ a ∈ A, a^i) * ∑ b ∈ B, b^(j-i)) =
      (A.card : K) * (∑ b ∈ B, b^j) + (B.card : K) * ∑ a ∈ A, a^j := by
  rw [Finset.sum_range_succ]
  have lower : (∑ i ∈ Finset.range j,
      (j.choose i : K) * (∑ a ∈ A, a^i) * ∑ b ∈ B, b^(j-i)) =
      (A.card : K) * ∑ b ∈ B, b^j := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [hlow i (by omega) (Finset.mem_range.mp hi), mul_zero, zero_mul]
    · exact fun hn => (hn (Finset.mem_range.mpr hj)).elim
  rw [lower]
  simp [mul_comm]

private theorem fpFirstPairOfConvolution {K : Type*} [Field K] [DecidableEq K]
    (A B : Finset K) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hα : (A.card : K) ≠ 0) (hcenter : ∑ a ∈ A, a = 0)
    (hconv : ∀ j, 0 < j → j < A.card * B.card →
      (∑ i ∈ Finset.range (j+1),
        (j.choose i : K) * (∑ a ∈ A, a^i) * ∑ b ∈ B, b^(j-i)) = 0) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ min A.card B.card ∧
      (∀ j, 1 ≤ j → j < s → ∑ a ∈ A, a^j = 0) ∧
      (∀ j, 1 ≤ j → j < s → ∑ b ∈ B, b^j = 0) ∧
      (∑ a ∈ A, a^s) ≠ 0 ∧
      (A.card : K) * (∑ b ∈ B, b^s) = -((B.card : K) * ∑ a ∈ A, a^s) := by
  classical
  have hex := fpExistsNonzeroPowerSum A hA
  let s := Nat.find hex
  obtain ⟨hs1, hsA, htop⟩ :
      1 ≤ s ∧ s ≤ A.card ∧ (∑ a ∈ A, a^s) ≠ 0 := Nat.find_spec hex
  have hs2 : 2 ≤ s := by
    by_contra! h
    have he : s = 1 := by omega
    exact htop (by simpa only [he, pow_one] using hcenter)
  have Alow (j : ℕ) (hj : 1 ≤ j) (hjs : j < s) : ∑ a ∈ A, a^j = 0 := by
    by_contra hn
    exact Nat.find_min hex hjs ⟨hj, by omega, hn⟩
  have hsize : A.card < A.card * B.card := calc
    A.card = A.card * 1 := (Nat.mul_one _).symm
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have ends (j : ℕ) (hj : 0 < j) (hjs : j ≤ s) :
      (A.card : K) * (∑ b ∈ B, b^j) + (B.card : K) * (∑ a ∈ A, a^j) = 0 :=
    (fpConvolutionEnds A B hj (fun i hi hij => Alow i hi (lt_of_lt_of_le hij hjs))).symm.trans
      (hconv j hj (lt_of_le_of_lt (hjs.trans hsA) hsize))
  have Blow (j : ℕ) (hj : 1 ≤ j) (hjs : j < s) : ∑ b ∈ B, b^j = 0 := by
    have h := ends j hj hjs.le
    rw [Alow j hj hjs, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hα
  have hsB : s ≤ B.card := by
    by_contra! h
    obtain ⟨j, hj, hjB, hnonzero⟩ := fpExistsNonzeroPowerSum B hB
    exact hnonzero (Blow j hj (lt_of_le_of_lt hjB h))
  exact ⟨s, hs2, le_min hsA hsB, Alow, Blow, htop,
    eq_neg_of_add_eq_zero_left (ends s hs1 le_rfl)⟩

private theorem fpFirstPair {K : Type*} [Field K] [DecidableEq K]
    (A B H : Finset K) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hα : (A.card : K) ≠ 0) (hcenter : ∑ a ∈ A, a = 0)
    (hSum : H = (A ×ˢ B).image (fun x : K × K => x.1+x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1+x.2) ↑(A ×ˢ B))
    (hcard : H.card = A.card * B.card)
    (hpowers : ∀ j, 0 < j → j < H.card → ∑ x ∈ H, x^j = 0) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ min A.card B.card ∧
      (∀ j, 1 ≤ j → j < s → ∑ a ∈ A, a^j = 0) ∧
      (∀ j, 1 ≤ j → j < s → ∑ b ∈ B, b^j = 0) ∧
      (∑ a ∈ A, a^s) ≠ 0 ∧
      (A.card : K) * (∑ b ∈ B, b^s) = -((B.card : K) * ∑ a ∈ A, a^s) := by
  apply fpFirstPairOfConvolution A B hA hB hα hcenter
  intro j hj hbound
  rw [← fpPowerSumConvolution A B H hSum hinj j]
  exact hpowers j hj (hcard ▸ hbound)


open Polynomial

private def fpTopJet {R : Type*} [Semiring R] (P : R[X]) (M j : ℕ) : R :=
  if j ≤ M then P.coeff (M - j) else 0

private theorem fpTopJet_as_reflect {R : Type*} [Semiring R] (P : R[X]) (M j : ℕ)
    (hP : P.natDegree ≤ M) : fpTopJet P M j = (reflect M P).coeff j := by
  rw [fpTopJet, coeff_reflect]
  by_cases h : j ≤ M
  · rw [ite_eq_left h, revAt_le h]
  · rw [ite_eq_right h, revAt_eq_self_of_lt (lt_of_not_ge h),
      coeff_eq_zero_of_natDegree_lt (hP.trans_lt (lt_of_not_ge h))]

private theorem fpTopJetMul {R : Type*} [Semiring R] (P Q : R[X]) {M N s : ℕ}
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ N) (hs : 0 < s)
    (hgap : ∀ j : ℕ, 0 < j → j < s → j ≤ M → P.coeff (M - j) = 0) :
    fpTopJet (P * Q) (M + N) s =
      P.coeff M * fpTopJet Q N s + fpTopJet P M s * Q.coeff N := by
  have hleft : (∑ i ∈ Finset.range s, (reflect M P).coeff i * (reflect N Q).coeff (s - i)) =
      (reflect M P).coeff 0 * (reflect N Q).coeff s := by
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero]
    · intro i hi hi₀
      rw [← fpTopJet_as_reflect P M i hP, fpTopJet]
      by_cases him : i ≤ M
      · rw [ite_eq_left him, hgap i (Nat.pos_of_ne_zero hi₀) (Finset.mem_range.mp hi) him, zero_mul]
      · rw [ite_eq_right him, zero_mul]
    · exact fun hn => (hn (Finset.mem_range.mpr hs)).elim
  calc
    _ = (reflect M P * reflect N Q).coeff s := by
      rw [fpTopJet_as_reflect _ _ _ (natDegree_mul_le_of_le hP hQ), reflect_mul P Q hP hQ]
    _ = (reflect M P).coeff 0 * (reflect N Q).coeff s +
          (reflect M P).coeff s * (reflect N Q).coeff 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (reflect M P).coeff i * (reflect N Q).coeff j)]
      rw [Finset.sum_range_succ, hleft, Nat.sub_self]
    _ = _ := by
      rw [← fpTopJet_as_reflect P M s hP, ← fpTopJet_as_reflect Q N s hQ,
        coeff_reflect, coeff_reflect, revAt_zero, revAt_zero]

private theorem fpTopJetMulCoefficients {R : Type*} [Semiring R] (P Q : R[X]) {M N s : ℕ}
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ N) (hs : 0 < s)
    (hsM : s ≤ M) (hsN : s ≤ N)
    (hgap : ∀ j : ℕ, 0 < j → j < s → j ≤ M → P.coeff (M - j) = 0) :
    (P * Q).coeff (M + N - s) =
      P.coeff M * Q.coeff (N - s) + P.coeff (M - s) * Q.coeff N := by
  simpa only [fpTopJet, ite_eq_left hsM, ite_eq_left hsN, ite_eq_left (show s ≤ M + N by omega)] using
    fpTopJetMul P Q hP hQ hs hgap

private theorem fpTopJetMulMonic {R : Type*} [Semiring R] (P Q : R[X]) {M N s : ℕ}
    (hp : P.Monic) (hq : Q.Monic) (hP : P.natDegree = M) (hQ : Q.natDegree = N)
    (hs : 0 < s) (hsM : s ≤ M) (hsN : s ≤ N)
    (hgap : ∀ j : ℕ, 0 < j → j < s → j ≤ M → P.coeff (M - j) = 0) :
    (P * Q).coeff (M + N - s) = P.coeff (M - s) + Q.coeff (N - s) := by
  have h := fpTopJetMulCoefficients P Q hP.le hQ.le hs hsM hsN hgap
  have h₁ : P.coeff M = 1 := hP ▸ hp.coeff_natDegree
  have h₂ : Q.coeff N = 1 := hQ ▸ hq.coeff_natDegree
  simpa only [h₁, h₂, one_mul, mul_one, add_comm] using h

open Polynomial

private theorem fpTopJetDeriv {K : Type*} [CommRing K] (P : K[X]) {M : ℕ}
    (hM : 0 < M) (j : ℕ) :
    fpTopJet P.derivative (M-1) j = ((M : K) - (j : K)) * fpTopJet P M j := by
  by_cases hj : j < M
  · have hidx : M-1-j+1 = M-j := by omega
    have hcast : ((M-1-j : ℕ) : K) + 1 = (M : K) - j := by
      rw [← Nat.cast_add_one, hidx, Nat.cast_sub hj.le]
    simp only [fpTopJet, ite_eq_left (show j ≤ M-1 by omega), ite_eq_left hj.le,
      coeff_derivative, hidx, hcast, mul_comm]
  · by_cases he : j = M
    · subst j
      simp [fpTopJet, show ¬M ≤ M-1 by omega]
    · simp [fpTopJet, show ¬j ≤ M-1 by omega, show ¬j ≤ M by omega]

private theorem fpTopJetDerivTwo {K : Type*} [CommRing K] (P : K[X]) {M : ℕ}
    (hM : 2 ≤ M) (j : ℕ) :
    fpTopJet P.derivative.derivative (M-2) j =
      ((M : K) - j) * ((M : K) - j - 1) * fpTopJet P M j := by
  rw [show M-2 = M-1-1 by omega, fpTopJetDeriv P.derivative (by omega) j,
    fpTopJetDeriv P (by omega) j, Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  ring

private theorem fpTopJetMulAt {K : Type*} [CommRing K] (P Q : K[X]) {M N s : ℕ}
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ N) (hs : 0 < s) (hsum : s ≤ M+N)
    (hgap : ∀ j, 0 < j → j < s → fpTopJet P M j = 0) :
    (P*Q).coeff (M+N-s) = fpTopJet P M 0 * fpTopJet Q N s +
      fpTopJet P M s * fpTopJet Q N 0 := by
  have h := fpTopJetMul P Q hP hQ hs (fun j hj hjs hjM => by
    simpa only [fpTopJet, ite_eq_left hjM] using hgap j hj hjs)
  simpa only [fpTopJet, ite_eq_left hsum, Nat.zero_le, ite_true, Nat.sub_zero] using h

private theorem fpBalanceCoefficient {K : Type*} [Field K] (F G : K[X]) {α β s : ℕ}
    (hFm : F.Monic) (hGm : G.Monic) (hF : F.natDegree = β) (hG : G.natDegree = α)
    (hs : 2 ≤ s) (hsA : s ≤ α) (hsB : s ≤ β)
    (hFgap : ∀ j, 0 < j → j < s → F.coeff (β-j) = 0)
    (hGgap : ∀ j, 0 < j → j < s → G.coeff (α-j) = 0)
    (hDE : C ((α : K)*(α+1))*G*F.derivative.derivative +
      C ((β : K)*(β+1))*F*G.derivative.derivative =
      C (2*((α : K)*β-1))*F.derivative*G.derivative) :
    0 = (α : K)*s*((α : K)*s+α-2*β+s-1)*F.coeff (β-s) +
      (β : K)*s*(-2*(α : K)+(β : K)*s+β+s-1)*G.coeff (α-s) := by
  have hα : 2 ≤ α := hs.trans hsA
  have hβ : 2 ≤ β := hs.trans hsB
  have hF0 : fpTopJet F β 0 = 1 := by
    simpa only [fpTopJet, Nat.zero_le, ite_true, Nat.sub_zero, ← hF] using hFm.coeff_natDegree
  have hG0 : fpTopJet G α 0 = 1 := by
    simpa only [fpTopJet, Nat.zero_le, ite_true, Nat.sub_zero, ← hG] using hGm.coeff_natDegree
  have hFs : fpTopJet F β s = F.coeff (β-s) := by simp only [fpTopJet, ite_eq_left hsB]
  have hGs : fpTopJet G α s = G.coeff (α-s) := by simp only [fpTopJet, ite_eq_left hsA]
  have gapF (j : ℕ) (hj : 0 < j) (hjs : j < s) : fpTopJet F β j = 0 := by
    simpa only [fpTopJet, ite_eq_left (hjs.le.trans hsB)] using hFgap j hj hjs
  have gapG (j : ℕ) (hj : 0 < j) (hjs : j < s) : fpTopJet G α j = 0 := by
    simpa only [fpTopJet, ite_eq_left (hjs.le.trans hsA)] using hGgap j hj hjs
  have gapFd (j : ℕ) (hj : 0 < j) (hjs : j < s) : fpTopJet F.derivative (β-1) j = 0 := by
    rw [fpTopJetDeriv F (by omega) j, gapF j hj hjs, mul_zero]
  have hdF : F.derivative.natDegree ≤ β-1 := hF ▸ natDegree_derivative_le F
  have hdG : G.derivative.natDegree ≤ α-1 := hG ▸ natDegree_derivative_le G
  have hddF : F.derivative.derivative.natDegree ≤ β-2 := by
    have := natDegree_derivative_le F.derivative
    omega
  have hddG : G.derivative.derivative.natDegree ≤ α-2 := by
    have := natDegree_derivative_le G.derivative
    omega
  have hGF := fpTopJetMulAt G F.derivative.derivative hG.le hddF
    (s := s) (by omega) (by omega) gapG
  have hFG := fpTopJetMulAt F G.derivative.derivative hF.le hddG
    (s := s) (by omega) (by omega) gapF
  have hD := fpTopJetMulAt F.derivative G.derivative hdF hdG
    (s := s) (by omega) (by omega) gapFd
  rw [show α+(β-2) = α+β-2 by omega] at hGF
  rw [show β+(α-2) = α+β-2 by omega] at hFG
  rw [show β-1+(α-1) = α+β-2 by omega] at hD
  simp only [fpTopJetDerivTwo F hβ, fpTopJetDerivTwo G hα,
    fpTopJetDeriv F (show 0 < β by omega), fpTopJetDeriv G (show 0 < α by omega),
    hF0, hG0, hFs, hGs, Nat.cast_zero, sub_zero, one_mul, mul_one] at hGF hFG hD
  have he := congrArg (fun P : K[X] => P.coeff (α+β-2-s)) hDE
  simp only [mul_assoc, coeff_add, coeff_C_mul, hGF, hFG, hD] at he
  convert (sub_eq_zero.mpr he).symm using 1
  ring


open Polynomial in
private theorem fpLeadingMoment {K : Type*} [Field K] (T : Finset K) (P : K[X])
    (hP : P = ∏ t ∈ T, (X - C t)) {s : ℕ} (hs : 1 ≤ s) (hk : s ≤ T.card)
    (hzero : ∀ j : ℕ, 1 ≤ j → j < s → ∑ t ∈ T, t ^ j = 0) :
    (s : K) * P.coeff (T.card - s) = -(∑ t ∈ T, t ^ s) := by
  classical
  let ev : MvPolynomial ↥T K →ₐ[K] K := MvPolynomial.aeval (fun t : ↥T => (t : K))
  have hpow (j : ℕ) : ev (MvPolynomial.psum ↥T K j) = ∑ t ∈ T, t ^ j := by
    simp only [ev, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    exact T.sum_coe_sort (fun t => t ^ j)
  have hes (j : ℕ) : ev (MvPolynomial.esymm ↥T K j) = T.val.esymm j := by
    simp only [ev, MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.univ_eq_attach,
      Finset.attach_val]
    exact congrArg (fun m : Multiset K => m.esymm j) (Multiset.attach_map_val T.val)
  have hn := congrArg (fun f => ev f) (MvPolynomial.psum_eq_mul_esymm_sub_sum ↥T K s hs)
  simp only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, hpow, hes] at hn
  have hrem :
      (∑ a ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 s),
        (-1 : K) ^ a.1 * T.val.esymm a.1 * (∑ t ∈ T, t ^ a.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨had, hmid⟩ := Finset.mem_filter.mp ha
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp had
    obtain ⟨hlo, hhi⟩ := hmid
    rw [hzero _ (by omega) (by omega), mul_zero]
  rw [hrem, sub_zero] at hn
  have hv : P.coeff (T.card - s) = (-1 : K) ^ s * T.val.esymm s := by
    rw [hP]
    change (T.val.map (fun t => X - C t)).prod.coeff (T.card - s) = _
    rw [Multiset.prod_X_sub_C_coeff _ (show T.card - s ≤ T.val.card from Nat.sub_le _ _)]
    change (-1 : K) ^ (T.card - (T.card - s)) * T.val.esymm (T.card - (T.card - s)) = _
    rw [Nat.sub_sub_self hk]
  rw [hv, hn, pow_succ]
  ring

open Polynomial in
private theorem fpLeadingMomentLower {K : Type*} [Field K] (T : Finset K) (P : K[X])
    (hP : P = ∏ t ∈ T, (X - C t)) {s : ℕ} (hk : s ≤ T.card)
    (hzero : ∀ i : ℕ, 1 ≤ i → i < s → ∑ t ∈ T, t ^ i = 0)
    {j : ℕ} (hj : 1 ≤ j) (hjs : j < s) (hjK : (j : K) ≠ 0) :
    P.coeff (T.card - j) = 0 := by
  have h := fpLeadingMoment T P hP hj (hjs.le.trans hk)
    (fun i hi hij => hzero i hi (hij.trans hjs))
  rw [hzero j hj hjs, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hjK

open Polynomial in
private theorem fpBalancedLead {K : Type*} [Field K] [DecidableEq K]
    (A B : Finset K) {s : ℕ} (hs : 2 ≤ s) (hsize : s ≤ min A.card B.card)
    (hα : (A.card : K) ≠ 0) (hcasts : ∀ j : ℕ, 1 ≤ j → j ≤ s → (j : K) ≠ 0)
    (hAlow : ∀ j : ℕ, 1 ≤ j → j < s → ∑ a ∈ A, a ^ j = 0)
    (hBlow : ∀ j : ℕ, 1 ≤ j → j < s → ∑ b ∈ B, b ^ j = 0)
    (hbalance : (A.card : K) * (∑ b ∈ B, b ^ s) = -((B.card : K) * ∑ a ∈ A, a ^ s)) :
    (∀ j : ℕ, 1 ≤ j → j < s → (fpMirrorF B).coeff (B.card - j) = 0) ∧
    (∀ j : ℕ, 1 ≤ j → j < s → (fpPartialG A).coeff (A.card - j) = 0) ∧
    (fpMirrorF B).coeff (B.card - s) =
      (B.card : K) * (∑ a ∈ A, a ^ s) / ((A.card : K) * (s : K)) ∧
    (fpPartialG A).coeff (A.card - s) = (-1 : K) ^ (s - 1) * (∑ a ∈ A, a ^ s) / (s : K) := by
  let Z := A.image (fun a : K => -a)
  have hZ : Z.card = A.card := Finset.card_image_of_injective A neg_injective
  have hF : fpMirrorF B = ∏ b ∈ B, (X - C b) := rfl
  have hG : fpPartialG A = ∏ z ∈ Z, (X - C z) := fpMirrorRoots A
  have hsum (j : ℕ) : (∑ z ∈ Z, z ^ j) = (-1 : K) ^ j * ∑ a ∈ A, a ^ j := by
    dsimp only [Z]
    rw [Finset.sum_image neg_injective.injOn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_pow, neg_one_mul]
  have hZlow (j : ℕ) (hj : 1 ≤ j) (hjs : j < s) : ∑ z ∈ Z, z ^ j = 0 := by
    rw [hsum, hAlow j hj hjs, mul_zero]
  obtain ⟨hsA, hsB⟩ := le_min_iff.mp hsize
  have hsZ : s ≤ Z.card := hZ ▸ hsA
  have hs₁ : 1 ≤ s := by omega
  have hsK : (s : K) ≠ 0 := hcasts s hs₁ le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hjs
    exact fpLeadingMomentLower B (fpMirrorF B) hF hsB hBlow hj hjs (hcasts j hj hjs.le)
  · intro j hj hjs
    simpa only [hZ] using fpLeadingMomentLower Z (fpPartialG A) hG hsZ hZlow hj hjs
      (hcasts j hj hjs.le)
  · have h := fpLeadingMoment B (fpMirrorF B) hF hs₁ hsB hBlow
    apply (eq_div_iff (mul_ne_zero hα hsK)).mpr
    calc
      _ = (A.card : K) * ((s : K) * (fpMirrorF B).coeff (B.card - s)) := by ac_rfl
      _ = _ := by rw [h, mul_neg, hbalance, neg_neg]
  · have h := fpLeadingMoment Z (fpPartialG A) hG hs₁ hsZ hZlow
    rw [hZ, hsum] at h
    have hsign : (-1 : K) ^ s = -((-1 : K) ^ (s - 1)) := by
      cases s with
      | zero => omega
      | succ j => simp [pow_succ]
    apply (eq_div_iff hsK).mpr
    rw [mul_comm, h, hsign, neg_mul, neg_neg]

private theorem fpBalanceSubstitute {K : Type*} [Field K] (a b s t e u v : K)
    (ha : a ≠ 0) (hs : s ≠ 0)
    (hu : u = b*t/(a*s)) (hv : v = e*t/s)
    (h : 0 = a*s*(a*s+a-2*b+s-1)*u + b*s*(-2*a+b*s+b+s-1)*v) :
    b*t*((a*s+a-2*b+s-1) + e*(-2*a+b*s+b+s-1)) = 0 := by
  calc
    _ = a*s*(a*s+a-2*b+s-1)*u + b*s*(-2*a+b*s+b+s-1)*v := by
      rw [hu, hv]
      field_simp [ha, hs]
    _ = 0 := h.symm

private theorem fpBalancedArithmetic {p α β s : ℕ} [Fact p.Prime]
    (hα : 2 ≤ α) (hβ : 2 ≤ β) (hsize : 2 * α * β ≤ p-1)
    (hs : 2 ≤ s) (_hsα : s ≤ α) (hsβ : s ≤ β)
    (t u v : ZMod p) (ht : t ≠ 0)
    (hu : u = (β : ZMod p)*t / ((α : ZMod p)*s))
    (hv : v = (-1 : ZMod p)^(s-1)*t / s)
    (heq : 0 = (α : ZMod p)*s*((α : ZMod p)*s+α-2*β+s-1)*u +
      (β : ZMod p)*s*(-2*(α : ZMod p)+(β : ZMod p)*s+β+s-1)*v) :
    α = β ∧ Even s := by
  have hpa := Nat.mul_le_mul_left α hβ
  have hpb := Nat.mul_le_mul_right β hα
  rw [Nat.mul_assoc] at hsize
  have hsum : α + β + 2 < p := by omega
  have nz (a : ℕ) (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt ha hap ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hα0 : (α : ZMod p) ≠ 0 := nz α (by omega) (by omega)
  have hβ0 : (β : ZMod p) ≠ 0 := nz β (by omega) (by omega)
  have hs0 : (s : ZMod p) ≠ 0 := nz s (by omega) (by omega)
  have hred := fpBalanceSubstitute (α : ZMod p) β s t ((-1 : ZMod p)^(s-1)) u v
    hα0 hs0 hu hv heq
  by_cases hsEven : Even s
  · have hodd : Odd (s-1) := by
      rw [Nat.even_iff] at hsEven
      rw [Nat.odd_iff]
      omega
    rw [hodd.neg_one_pow] at hred
    have hfactor : (β : ZMod p) * ((α : ZMod p) - β) * ((s : ZMod p) + 3) * t = 0 := by
      convert hred using 1
      ring
    have hs3 : (s : ZMod p) + 3 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using nz (s+3) (by omega) (by omega)
    have hab : (α : ZMod p) = (β : ZMod p) := by
      apply sub_eq_zero.mp
      by_contra hn
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ0 hn) hs3) ht) hfactor
    have hres := (ZMod.natCast_eq_natCast_iff' α β p).mp hab
    rw [Nat.mod_eq_of_lt (show α < p by omega), Nat.mod_eq_of_lt (show β < p by omega)] at hres
    exact ⟨hres, hsEven⟩
  · have heven : Even (s-1) := by
      rw [Nat.even_iff] at hsEven ⊢
      omega
    rw [heven.neg_one_pow] at hred
    have hfactor : (β : ZMod p) * ((α : ZMod p) + β + 2) * ((s : ZMod p) - 1) * t = 0 := by
      convert hred using 1
      ring
    have hAdd : (α : ZMod p) + β + 2 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using nz (α+β+2) (by omega) hsum
    have hSub : (s : ZMod p) - 1 ≠ 0 := by
      simpa only [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one] using
        nz (s-1) (by omega) (by omega)
    exact ((mul_ne_zero (mul_ne_zero (mul_ne_zero hβ0 hAdd) hSub) ht) hfactor).elim

open Polynomial

private theorem fpCastNonzero {p : ℕ} (j : ℕ) (h : 0 < j) (hj : j < p) :
    (j : ZMod p) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt h hj ((ZMod.natCast_eq_zero_iff j p).mp hz)

private theorem fpRootShape {K : Type*} [Field K] [DecidableEq K] (A B : Finset K) :
    (fpMirrorF B).Monic ∧ (fpPartialG A).Monic ∧
      (fpMirrorF B).natDegree = B.card ∧ (fpPartialG A).natDegree = A.card := by
  rw [fpMirrorRoots]
  exact ⟨monic_prod_X_sub_C id B, monic_prod_X_sub_C id _,
    natDegree_finsetProd_X_sub_C_eq_card B id, (natDegree_finsetProd_X_sub_C_eq_card _ id).trans
      (Finset.card_image_of_injective A neg_injective)⟩

private theorem fpBalancedCentered {p : ℕ} [Fact p.Prime] (H A B : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) (hOne : (1 : ZMod p) ∈ H)
    (hMul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hInv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hProper : H ≠ FpSumsetInput.allUnits p)
    (hSum : H = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hcenter : ∑ a ∈ A, a = 0) :
    A.card = B.card := by
  classical
  let g := FpSumsetInput.groupFacts Fact.out H hunit hOne hMul hInv hProper
  have hd := g.twice_card_le
  obtain ⟨hc, hi, _, _⟩ := fpHansonPetridis H A B hunit hOne hMul hInv hProper hSum hA hB
  have hale := fpSummandCardLe A B H (Finset.card_pos.mp (by omega)) hSum
  have ha := fpCastNonzero (p := p) A.card (by omega) (by omega)
  obtain ⟨s, hs, hsize, halow, hblow, ht, hr⟩ := fpFirstPair A B H hA hB ha hcenter
    hSum hi hc (fun j h0 hlt => g.sum_pow_eq_zero h0 hlt)
  have hsA := (le_min_iff.mp hsize).1
  have hsB := (le_min_iff.mp hsize).2
  have hsz : 2 * A.card * B.card ≤ p - 1 := by simpa only [hc, Nat.mul_assoc] using hd
  obtain ⟨hflo, hglo, hu, hv⟩ := fpBalancedLead A B hs hsize ha
    (fun j hj hjs => fpCastNonzero j hj (by omega)) halow hblow hr
  obtain ⟨hfm, hgm, hfdeg, hgdeg⟩ := fpRootShape A B
  have hdif := fpDifferentialIdentity H A B hunit hOne hMul hInv hProper hSum hA hB
  have hcast : ((H.card - 1 : ℕ) : ZMod p) = (A.card : ZMod p) * B.card - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ H.card), hc, Nat.cast_mul, Nat.cast_one]
  dsimp only at hdif
  rw [hcast] at hdif
  have heq := fpBalanceCoefficient _ _ hfm hgm hfdeg hgdeg hs hsA hsB hflo hglo hdif
  exact (fpBalancedArithmetic hA hB hsz hs hsA hsB _ _ _ ht hu hv heq).1

private theorem fpBalanced {p : ℕ} [Fact p.Prime] (H A B : Finset (ZMod p))
    (hunit : ∀ x ∈ H, IsUnit x) (hOne : (1 : ZMod p) ∈ H)
    (hMul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hInv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hProper : H ≠ FpSumsetInput.allUnits p)
    (hSum : H = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    A.card = B.card ∧ H.card = A.card ^ 2 := by
  classical
  obtain ⟨hc, hi, _, _⟩ := fpHansonPetridis H A B hunit hOne hMul hInv hProper hSum hA hB
  let g := FpSumsetInput.groupFacts Fact.out H hunit hOne hMul hInv hProper
  have hd := g.twice_card_le
  have hale := fpSummandCardLe A B H (Finset.card_pos.mp (by omega)) hSum
  have ha := fpCastNonzero (p := p) A.card (by omega) (by omega)
  have hs : ∑ x ∈ H, x = 0 := by
    simpa only [pow_one] using g.sum_pow_eq_zero (j := 1) (by omega) (by omega)
  obtain ⟨hU, hV, hSum', _, hcent, _⟩ := fpCenter A B H hSum hi ha hs
  have hbal := fpBalancedCentered H _ _ hunit hOne hMul hInv hProper hSum'
    (hA.trans hU.ge) (hB.trans hV.ge) hcent
  rw [hU, hV] at hbal
  exact ⟨hbal, by rw [hc, ← hbal, pow_two]⟩

namespace FpSumsetInput

theorem GroupFacts.prime_form {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)}
    (g : GroupFacts H) : ∃ r : ℕ, 2 ≤ r ∧ p = r * H.card + 1 := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  refine ⟨g.subgroup.index, g.subgroup.one_lt_index_of_ne_top g.proper, ?_⟩
  rw [← g.card_eq, g.subgroup.index_mul_card, hcard]
  have hp := (Fact.out : p.Prime).pos
  omega

end FpSumsetInput

section

open Polynomial

private theorem fpPartialThreeRec {K : Type*} [Field K] [DecidableEq K] (A : Finset K)
    (hA : A.Nonempty) (b : K) (hb : ∀ a ∈ A, a + b ≠ 0) :
    2 * (∑ a ∈ A, fpLagWeight A a / (a + b) ^ 3) * (fpPartialG A).eval b =
      2 * (∑ a ∈ A, fpLagWeight A a / (a + b) ^ 2) * (fpPartialG A).derivative.eval b -
        (∑ a ∈ A, fpLagWeight A a / (a + b)) * (fpPartialG A).derivative.derivative.eval b := by
  have hdiff := congrArg (fun P : K[X] => P.derivative.derivative.eval b) (fpPartialPoly A hA)
  simp only [map_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C, derivative_C,
    map_zero, eval_zero] at hdiff
  have hterm (a : K) (ha : a ∈ A) :
      fpLagWeight A a / (a + b) ^ 3 * (2 * (fpPartialG A).eval b) +
        fpLagWeight A a / (a + b) * (fpPartialG A).derivative.derivative.eval b -
        fpLagWeight A a / (a + b) ^ 2 * (2 * (fpPartialG A).derivative.eval b) =
      fpLagWeight A a * (fpPartialG (A.erase a)).derivative.derivative.eval b := by
    rw [fpPartialG_split A ha]
    simp only [derivative_mul, map_add, derivative_X, derivative_C, add_zero, one_mul,
      eval_add, eval_mul, eval_X, eval_C, add_comm b a]
    field_simp [hb a ha]
    ring
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hdiff] at hsum
  linear_combination hsum

private theorem fpPartialThree {K : Type*} [Field K] [DecidableEq K] (A : Finset K)
    (hA : A.Nonempty) (b : K) (hb : ∀ a ∈ A, a + b ≠ 0) :
    2 * (∑ a ∈ A, fpLagWeight A a / (a + b) ^ 3) * ((fpPartialG A).eval b) ^ 2 =
      (∑ a ∈ A, fpLagWeight A a / (a + b)) * (2 * ((fpPartialG A).derivative.eval b) ^ 2 -
        (fpPartialG A).eval b * (fpPartialG A).derivative.derivative.eval b) := by
  have h3 := fpPartialThreeRec A hA b hb
  have h2 := fpPartialTwo A hA b hb
  linear_combination (fpPartialG A).eval b * h3 + 2 * (fpPartialG A).derivative.eval b * h2

end

section

open Polynomial

private theorem fpTaylorThird {K : Type*} [CommRing K] (P : K[X]) (b : K) :
    6 * (taylor b P).coeff 3 = P.derivative.derivative.derivative.eval b := by
  rw [← taylor_coeff_one, taylor_derivative, taylor_derivative, coeff_derivative, coeff_derivative]
  push_cast
  ring

private theorem fpBalancedChooseTwo {K : Type*} [Field K] (m d : ℕ) (hd : d = m ^ 2)
    (hd2 : 2 ≤ d) (hnz : (m : K) + 1 ≠ 0) :
    ((d + m - 1).choose (m + 2) : K) * ((m : K) + 2) =
      ((d + m - 1).choose m : K) * ((m : K) - 1) * ((m : K) ^ 2 - 2) := by
  let N := d + m - 1
  have h1 : (N.choose (m + 1) : K) * ((m : K) + 1) = (N.choose m : K) * ((d : K) - 1) := by
    simpa only [N, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] using
      fpChooseStep (K := K) m d (by omega)
  have h2 : (N.choose (m + 2) : K) * ((m : K) + 2) = (N.choose (m + 1) : K) * ((d : K) - 2) := by
    have h := Nat.choose_succ_right_eq N (m + 1)
    rw [show N - (m + 1) = d - 2 by dsimp [N]; omega] at h
    have hh := congrArg (Nat.cast : ℕ → K) h
    push_cast [Nat.cast_sub hd2] at hh
    convert hh using 1
    ring
  change (N.choose (m + 2) : K) * ((m : K) + 2) =
    (N.choose m : K) * ((m : K) - 1) * ((m : K) ^ 2 - 2)
  apply mul_right_cancel₀ hnz
  calc
    _ = ((N.choose (m + 1) : K) * ((m : K) + 1)) * ((d : K) - 2) := by rw [h2]; ring
    _ = _ := by rw [h1, hd]; push_cast; ring

private theorem fpThirdJetScale {K : Type*} [CommRing K] (m : ℕ) (hm : 2 ≤ m)
    (k₂ s₃ L f t₂ t₃ u v : K) (hu : f * u = 2 * t₂) (hv : f * v = 6 * t₃)
    (hjet : k₂ * s₃ = L * ((m : K) * f ^ (m - 1) * t₃ + (m.choose 2 : K) * f ^ (m - 2) * t₂ ^ 2)) :
    24 * (k₂ * s₃) = (L * f ^ m) * (4 * (m : K) * v + 3 * (m : K) * ((m : K) - 1) * u ^ 2) := by
  have hp : f ^ m = f ^ (m - 2) * f ^ 2 := by rw [← pow_add, show m - 2 + 2 = m by omega]
  have hp1 : f ^ (m - 1) = f ^ (m - 2) * f := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have hc : 2 * (m.choose 2 : K) = (m : K) * ((m : K) - 1) := by
    have h := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq m 1)
    simpa only [show (1 + 1 : ℕ) = 2 by decide, Nat.choose_one_right, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat, mul_comm (2 : K)] using h
  calc
    _ = L * f ^ (m - 2) * (4 * (m : K) * f * (6 * t₃) +
          3 * (2 * (m.choose 2 : K)) * (2 * t₂) ^ 2) := by rw [hjet, hp1]; ring
    _ = _ := by rw [← hv, ← hu, hc, hp]; ring

private theorem fpThirdJetMerge {K : Type*} [Field K] (m k₀ k₂ s₁ s₃ T u v rho eta : K)
    (hn : T ≠ 0) (h₀ : k₀ * s₁ = T)
    (h₂ : 24 * (k₂ * s₃) = T * (4 * m * v + 3 * m * (m - 1) * u ^ 2))
    (hs : 2 * s₃ = s₁ * (2 * rho ^ 2 - eta)) (hc : k₂ * (m + 2) = k₀ * (m - 1) * (m ^ 2 - 2)) :
    12 * (m - 1) * (m ^ 2 - 2) * (2 * rho ^ 2 - eta) =
      4 * m * (m + 2) * v + 3 * m * (m - 1) * (m + 2) * u ^ 2 := by
  apply mul_left_cancel₀ hn
  calc
    _ = 12 * (k₀ * (m - 1) * (m ^ 2 - 2)) * (s₁ * (2 * rho ^ 2 - eta)) := by rw [← h₀]; ring
    _ = (m + 2) * (24 * (k₂ * s₃)) := by rw [← hc, ← hs]; ring
    _ = _ := by rw [h₂]; ring

private theorem fpThirdAtRoot {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)) (m d : ℕ)
    (hm : 3 ≤ m) (hAm : A.card = m) (hd : d = m ^ 2) (hN : d + m - 1 < p)
    (L : ZMod p) (hL : L ≠ 0) (b : ZMod p) (hb : b ∈ B)
    (hroot : ∀ a ∈ A, (a + b) ^ d = 1)
    (hfactor : (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ (d + m - 1)) - 1 =
      C L * (∏ x ∈ B, (X - C x)) ^ m) :
    let F := ∏ x ∈ B, (X - C x)
    let G := fpPartialG A
    let u := F.derivative.derivative.eval b / F.derivative.eval b
    let v := F.derivative.derivative.derivative.eval b / F.derivative.eval b
    let rho := G.derivative.eval b / G.eval b
    let eta := G.derivative.derivative.eval b / G.eval b
    12 * ((m : ZMod p) - 1) * ((m : ZMod p) ^ 2 - 2) * (2 * rho ^ 2 - eta) =
      4 * (m : ZMod p) * ((m : ZMod p) + 2) * v +
        3 * (m : ZMod p) * ((m : ZMod p) - 1) * ((m : ZMod p) + 2) * u ^ 2 := by
  classical
  intro F G u v rho eta
  let N := d + m - 1
  let Ψ := (∑ a ∈ A, C (fpLagWeight A a) * (X + C a) ^ N) - 1
  let s₁ := ∑ a ∈ A, fpLagWeight A a / (a + b)
  let s₃ := ∑ a ∈ A, fpLagWeight A a / (a + b) ^ 3
  have hd3 : 3 ≤ d := hd ▸ (le_trans (by decide : 3 ≤ 3 ^ 2) (Nat.pow_le_pow_left hm 2))
  have hmn : (m : ZMod p) + 1 ≠ 0 := by
    have hh : ((m + 1 : ℕ) : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < m + 1) (by omega : m + 1 < p)
        ((ZMod.natCast_eq_zero_iff _ _).mp h)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨hf0, hf1⟩ := fpSimpleRoot B b hb
  change F.derivative.eval b ≠ 0 at hf1
  have hj := fpJetPower (taylor b F) (by rw [taylor_coeff_zero]; exact hf0) m (by omega)
  have hright (j : ℕ) : (taylor b Ψ).coeff j = L * ((taylor b F) ^ m).coeff j := by
    rw [show Ψ = C L * F ^ m from hfactor, taylor_mul, taylor_C, taylor_pow, coeff_C_mul]
  have hzero : (N.choose m : ZMod p) * s₁ = L * F.derivative.eval b ^ m := by
    calc
      _ = (taylor b Ψ).coeff m := by
        simpa only [Nat.add_zero, Nat.zero_add, pow_one, s₁, N, Ψ] using
          (fpLeftJet A (fpLagWeight A) b d m 0 (by omega) (by omega) hroot).symm
      _ = _ := by rw [hright, hj.1, taylor_coeff_one]
  have hjet : (N.choose (m + 2) : ZMod p) * s₃ =
      L * ((m : ZMod p) * F.derivative.eval b ^ (m - 1) * (taylor b F).coeff 3 +
        (m.choose 2 : ZMod p) * F.derivative.eval b ^ (m - 2) * ((taylor b F).coeff 2) ^ 2) := by
    calc
      _ = (taylor b Ψ).coeff (m + 2) :=
        (fpLeftJet A (fpLagWeight A) b d m 2 (by omega) hd3 hroot).symm
      _ = _ := by rw [hright, hj.2.2, taylor_coeff_one]
  have hunit (a : ZMod p) (ha : a ∈ A) : a + b ≠ 0 := by
    intro hz
    have hr := hroot a ha
    rw [hz, zero_pow (by omega : d ≠ 0)] at hr
    exact zero_ne_one hr
  have hG : G.eval b ≠ 0 := by
    change (fpPartialG A).eval b ≠ 0
    rw [fpPartialG, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a ha => by simpa [add_comm b a] using hunit a ha
  have hs : 2 * s₃ = s₁ * (2 * rho ^ 2 - eta) := by
    have hr : G.eval b * rho = G.derivative.eval b := by dsimp only [rho]; field_simp
    have he : G.eval b * eta = G.derivative.derivative.eval b := by dsimp only [eta]; field_simp
    apply mul_right_cancel₀ (pow_ne_zero 2 hG)
    calc
      _ = s₁ * (2 * (G.derivative.eval b) ^ 2 - G.eval b * G.derivative.derivative.eval b) :=
        fpPartialThree A (Finset.card_pos.mp (by omega)) b hunit
      _ = _ := by rw [← hr, ← he]; ring
  apply fpThirdJetMerge _ _ _ _ _ _ _ _ _ _ (mul_ne_zero hL (pow_ne_zero _ hf1)) hzero _ hs
    (fpBalancedChooseTwo m d hd (by omega) hmn)
  apply fpThirdJetScale m (by omega) _ _ _ _ _ _ u v _ _ hjet
  · rw [fpTaylorSecond]
    dsimp only [u]
    field_simp [hf1]
  · rw [fpTaylorThird]
    dsimp only [v]
    field_simp [hf1]

end

private theorem fpThirdElimination {K : Type*} [CommRing K] (m u v rho eta : K)
    (h17 : m * u = 2 * (m - 1) * rho)
    (h18 : (2 - m) * (u * rho + eta) + m * v = 0)
    (h21 : 12 * (m - 1) * (m ^ 2 - 2) * (2 * rho ^ 2 - eta) =
      4 * m * (m + 2) * v + 3 * m * (m - 1) * (m + 2) * u ^ 2) :
    m * (3 * m ^ 2 + 4 * m - 1) * v =
      (3 * (3 * m ^ 3 - 2 * m ^ 2 - 5 * m + 2)) * (u * rho - eta) := by
  linear_combination
    -(3 * (m - 1) * (m + 2) * u + 12 * (m ^ 2 - 2) * rho) * h17 +
      3 * (m ^ 2 - 3) * h18 - h21


open Polynomial

private theorem fpBalancedSecond {K : Type*} [Field K] (F G : K[X]) (m : K)
    (hn : m + 1 ≠ 0)
    (h : C (m * (m + 1)) * G * F.derivative.derivative +
         C (m * (m + 1)) * F * G.derivative.derivative =
         C (2 * (m * m - 1)) * F.derivative * G.derivative) :
    C m * (G * F.derivative.derivative + F * G.derivative.derivative) =
      C (2 * (m - 1)) * F.derivative * G.derivative := by
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  calc
    _ = C (m * (m + 1)) * G * F.derivative.derivative +
        C (m * (m + 1)) * F * G.derivative.derivative := by rw [map_mul]; ring
    _ = _ := h
    _ = _ := by simp only [map_mul, map_sub, map_add, map_one]; ring

private theorem fpBalancedAt {K : Type*} [Field K] (F G : K[X]) (m b : K)
    (h : C m * (G * F.derivative.derivative + F * G.derivative.derivative) =
       C (2 * (m - 1)) * F.derivative * G.derivative)
    (hb : F.eval b = 0) (hf : F.derivative.eval b ≠ 0) (hg : G.eval b ≠ 0) :
    let u := F.derivative.derivative.eval b / F.derivative.eval b
    let v := F.derivative.derivative.derivative.eval b / F.derivative.eval b
    let ρ := G.derivative.eval b / G.eval b
    let η := G.derivative.derivative.eval b / G.eval b
    m * u = 2 * (m - 1) * ρ ∧ (2 - m) * (u * ρ + η) + m * v = 0 := by
  dsimp only
  have h₀ := congrArg (eval b) h
  simp only [eval_mul, eval_C, eval_add, hb, zero_mul, add_zero] at h₀
  have h₁ := congrArg (fun P : K[X] => P.derivative.eval b) h
  simp only [derivative_mul, derivative_C, map_add, eval_mul, eval_add, eval_C,
    hb, zero_mul, zero_add, add_zero] at h₁
  constructor
  · field_simp
    linear_combination h₀
  · field_simp
    linear_combination h₁

section

open Polynomial

private def fpThirdRootEq {K : Type*} [Field K] (κ cL : K) (F G : K[X]) (b : K) : Prop :=
  κ * G.eval b * F.derivative.derivative.derivative.eval b =
    cL * (G.derivative.eval b * F.derivative.derivative.eval b -
      F.derivative.eval b * G.derivative.derivative.eval b)

private theorem fpMirrorEvalThird {K : Type*} [Field K] (T : Finset K) (b : K) :
    (fpMirrorF T).derivative.derivative.derivative.eval (-b) =
      -((-1 : K) ^ T.card * (fpPartialG T).derivative.derivative.derivative.eval b) := by
  have h := congrArg (fun P : K[X] => P.derivative.derivative.derivative) (fpMirrorComp T)
  simp only [derivative_comp, map_neg, derivative_X, neg_one_mul, derivative_C_mul, neg_neg] at h
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using
    congrArg (eval b) (neg_eq_iff_eq_neg.mp h)

private theorem fpMirrorThird {K : Type*} [Field K] [DecidableEq K] (A B : Finset K) (κ cL : K)
    (hswap : ∀ a ∈ A, fpThirdRootEq κ cL (fpMirrorF A) (fpPartialG B) a) :
    ∀ z ∈ A.image (fun a => -a), fpThirdRootEq κ cL (fpPartialG A) (fpMirrorF B) z := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hb0, hb1, hb2⟩ := fpMirrorEval B a
  obtain ⟨_, ha1, ha2⟩ := fpMirrorEval A (-a)
  have ha3 := fpMirrorEvalThird A (-a)
  simp only [neg_neg] at ha1 ha2 ha3
  have h := hswap a ha
  unfold fpThirdRootEq at h ⊢
  rw [ha3, ha2, ha1] at h
  rw [hb0, hb1, hb2]
  apply mul_left_cancel₀ (pow_ne_zero A.card (show (-1 : K) ≠ 0 by simp))
  linear_combination -((-1 : K) ^ B.card) * h

private theorem fpThirdGlobal {K : Type*} [Field K] [DecidableEq K] (A B : Finset K)
    (κ cL : K) (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (hdis : Disjoint B (A.image (fun a => -a)))
    (hlocal : ∀ b ∈ B, fpThirdRootEq κ cL (fpMirrorF B) (fpPartialG A) b)
    (hswap : ∀ a ∈ A, fpThirdRootEq κ cL (fpMirrorF A) (fpPartialG B) a) :
    let F := fpMirrorF B
    let G := fpPartialG A
    C κ * (G * F.derivative.derivative.derivative - F * G.derivative.derivative.derivative) =
      C cL * (G.derivative * F.derivative.derivative - F.derivative * G.derivative.derivative) := by
  intro F G
  let Z := A.image (fun a => -a)
  have hZ : Z.card = A.card := Finset.card_image_of_injective _ neg_injective
  have hF : F = ∏ b ∈ B, (X - C b) := rfl
  have hG : G = ∏ z ∈ Z, (X - C z) := fpMirrorRoots A
  have hf : F.natDegree = B.card := hF ▸ natDegree_finsetProd_X_sub_C_eq_card B id
  have hg : G.natDegree = Z.card := hG ▸ natDegree_finsetProd_X_sub_C_eq_card Z id
  have hf1 := natDegree_derivative_le F
  have hf2 := natDegree_derivative_le F.derivative
  have hf3 := natDegree_derivative_le F.derivative.derivative
  have hg1 := natDegree_derivative_le G
  have hg2 := natDegree_derivative_le G.derivative
  have hg3 := natDegree_derivative_le G.derivative.derivative
  have hproducts (c : K) (P Q R S : K[X]) :
      (C c * (P * Q - R * S)).natDegree ≤ max (P.natDegree + Q.natDegree) (R.natDegree + S.natDegree) :=
    (natDegree_C_mul_le c _).trans ((natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le))
  have bound (P : K[X]) (hp : P.natDegree < B.card + Z.card) : P.degree < ((B ∪ Z).card : WithBot ℕ) := by
    rw [Finset.card_union_of_disjoint hdis]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  apply eq_of_degrees_lt_of_eval_finset_eq (B ∪ Z)
  · apply bound
    have := hproducts κ G F.derivative.derivative.derivative F G.derivative.derivative.derivative
    omega
  · apply bound
    have := hproducts cL G.derivative F.derivative.derivative F.derivative G.derivative.derivative
    omega
  · intro x hx
    simp only [eval_mul, eval_sub, eval_C]
    rcases Finset.mem_union.mp hx with hb | hz
    · have hz : F.eval x = 0 := by
        rw [hF, eval_prod]
        exact Finset.prod_eq_zero hb (by simp)
      rw [hz, zero_mul, sub_zero]
      change κ * (G.eval x * F.derivative.derivative.derivative.eval x) = _
      rw [← mul_assoc]
      exact hlocal x hb
    · have hz0 : G.eval x = 0 := by
        rw [hG, eval_prod]
        exact Finset.prod_eq_zero hz (by simp)
      rw [hz0, zero_mul, zero_sub]
      have h : fpThirdRootEq κ cL G F x := fpMirrorThird A B κ cL hswap x hz
      unfold fpThirdRootEq at h
      linear_combination -h

end

open Polynomial

private structure FpDecomposition {p : ℕ} [Fact p.Prime] (H A B : Finset (ZMod p)) : Prop where
  unit : ∀ x ∈ H, IsUnit x
  one : (1 : ZMod p) ∈ H
  mul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H
  inv : ∀ x ∈ H, x⁻¹ ∈ H
  proper : H ≠ FpSumsetInput.allUnits p
  sum : H = (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)
  twoA : 2 ≤ A.card
  twoB : 2 ≤ B.card

namespace FpDecomposition

variable {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}

private theorem swap (q : FpDecomposition H A B) : FpDecomposition H B A :=
  ⟨q.unit, q.one, q.mul, q.inv, q.proper, fpSwapSum A B H q.sum, q.twoB, q.twoA⟩

private theorem balanced (q : FpDecomposition H A B) : A.card = B.card ∧ H.card = A.card ^ 2 :=
  fpBalanced H A B q.unit q.one q.mul q.inv q.proper q.sum q.twoA q.twoB

private theorem mem_sum (q : FpDecomposition H A B) {a b : ZMod p} (ha : a ∈ A) (hb : b ∈ B) :
    a + b ∈ H := by
  rw [q.sum]
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩

private theorem second (q : FpDecomposition H A B) :
    let F := fpMirrorF B
    let G := fpPartialG A
    C (A.card : ZMod p) * (G * F.derivative.derivative + F * G.derivative.derivative) =
      C (2 * ((A.card : ZMod p) - 1)) * F.derivative * G.derivative := by
  obtain ⟨he, hc⟩ := q.balanced
  have g := FpSumsetInput.groupFacts Fact.out H q.unit q.one q.mul q.inv q.proper
  have bound := g.twice_card_le
  have hcard := fpSummandCardLe A B H (Finset.card_pos.mp (by have := q.twoB; omega)) q.sum
  have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨1,q.one⟩
  have hn : (A.card : ZMod p) + 1 ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      fpCastNonzero (p := p) (A.card + 1) (by omega) (by omega)
  have hcast : ((H.card - 1 : ℕ) : ZMod p) = (A.card : ZMod p) * A.card - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one, hc, pow_two, Nat.cast_mul]
  have hd := fpDifferentialIdentity H A B q.unit q.one q.mul q.inv q.proper q.sum q.twoA q.twoB
  dsimp only at hd ⊢
  rw [← he, hcast] at hd
  exact fpBalancedSecond _ _ _ hn hd

private theorem thirdLocal (q : FpDecomposition H A B) (hm : 3 ≤ A.card)
    (b : ZMod p) (hb : b ∈ B) :
    let m : ZMod p := A.card
    fpThirdRootEq (m * (3 * m ^ 2 + 4 * m - 1)) (3 * (3 * m ^ 3 - 2 * m ^ 2 - 5 * m + 2))
      (fpMirrorF B) (fpPartialG A) b := by
  intro m
  let F := fpMirrorF B
  let G := fpPartialG A
  have g := FpSumsetInput.groupFacts Fact.out H q.unit q.one q.mul q.inv q.proper
  have hd : 0 < H.card := Finset.card_pos.mpr ⟨1,q.one⟩
  have hn := fpExponentLt p (Fact.out : p.Prime).pos A B H ⟨b,hb⟩ q.sum g.twice_card_le
  obtain ⟨_, hl, hL⟩ := fpLagDegree A H.card q.twoA hd hn
  rw [hl] at hL
  obtain ⟨_, _, hfct, _⟩ := fpHansonPetridis H A B q.unit q.one q.mul q.inv q.proper
    q.sum q.twoA q.twoB
  have hr (a : ZMod p) (ha : a ∈ A) := g.pow_eq_one (a+b) (q.mem_sum ha hb)
  have h21 := fpThirdAtRoot A B A.card H.card hm rfl q.balanced.2 hn _ hL b hb hr hfct
  obtain ⟨hb₀, hb₁⟩ := fpSimpleRoot B b hb
  have hg : G.eval b ≠ 0 := by
    change (fpPartialG A).eval b ≠ 0
    rw [fpPartialG, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    simpa only [eval_add, eval_X, eval_C, add_comm b a] using (q.unit _ (q.mem_sum ha hb)).ne_zero
  obtain ⟨h17,h18⟩ := fpBalancedAt F G m b q.second hb₀ hb₁ hg
  have h23 := fpThirdElimination m _ _ _ _ h17 h18 h21
  change m * (3*m^2+4*m-1) * G.eval b * F.derivative.derivative.derivative.eval b =
    (3*(3*m^3-2*m^2-5*m+2)) * (G.derivative.eval b * F.derivative.derivative.eval b -
      F.derivative.eval b * G.derivative.derivative.eval b)
  change m * (3 * m ^ 2 + 4 * m - 1) *
    (F.derivative.derivative.derivative.eval b / F.derivative.eval b) =
    (3 * (3 * m ^ 3 - 2 * m ^ 2 - 5 * m + 2)) *
    ((F.derivative.derivative.eval b / F.derivative.eval b) * (G.derivative.eval b / G.eval b) -
      G.derivative.derivative.eval b / G.eval b) at h23
  have hf : F.derivative.eval b ≠ 0 := hb₁
  field_simp [hf, hg] at h23
  linear_combination h23

private theorem third (q : FpDecomposition H A B) (hm : 3 ≤ A.card) :
    let m : ZMod p := A.card
    let F := fpMirrorF B
    let G := fpPartialG A
    C (m * (3*m^2 + 4*m - 1)) *
      (G * F.derivative.derivative.derivative - F * G.derivative.derivative.derivative) =
      C (3*(3*m^3 - 2*m^2 - 5*m + 2)) *
        (G.derivative * F.derivative.derivative - F.derivative * G.derivative.derivative) := by
  have he := q.balanced.1
  have hm' : 3 ≤ B.card := hm.trans he.le
  have hdis : Disjoint B (A.image (fun a => -a)) := by
    refine Finset.disjoint_left.mpr (fun b hb hz => ?_)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact (q.unit _ (q.mem_sum ha hb)).ne_zero (add_neg_cancel a)
  apply fpThirdGlobal A B _ _ hm hm' hdis (q.thirdLocal hm)
  simpa only [he] using q.swap.thirdLocal hm'

end FpDecomposition

private theorem fpSupportedConvolutionEnds {K : Type*} [CommSemiring K]
    (A B : Finset K) {n j : ℕ} (hj : 0 < j) (hcase : j = n ∨ ¬n ∣ j)
    (hA : ∀ i, 0 < i → i < j → ¬n ∣ i → ∑ a ∈ A, a^i = 0)
    (hB : ∀ i, 0 < i → i < j → ¬n ∣ i → ∑ b ∈ B, b^i = 0) :
    (∑ i ∈ Finset.range (j+1),
      (j.choose i : K) * (∑ a ∈ A, a^i) * ∑ b ∈ B, b^(j-i)) =
      (A.card : K) * (∑ b ∈ B, b^j) + (B.card : K) * ∑ a ∈ A, a^j := by
  rw [Finset.sum_range_succ]
  have lower : (∑ i ∈ Finset.range j,
      (j.choose i : K) * (∑ a ∈ A, a^i) * ∑ b ∈ B, b^(j-i)) =
      (A.card : K) * ∑ b ∈ B, b^j := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i him hi0
      have hij := Finset.mem_range.mp him
      by_cases hni : n ∣ i
      · have hnj : ¬n ∣ j-i := by
          intro hdiff
          rcases hcase with rfl | hnondiv
          · exact (Nat.not_le_of_gt hij) (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hni)
          · exact hnondiv ((show i+(j-i) = j by omega) ▸ dvd_add hni hdiff)
        rw [hB (j-i) (by omega) (by omega) hnj, mul_zero]
      · rw [hA i (by omega) hij hni, mul_zero, zero_mul]
    · exact fun h => (h (Finset.mem_range.mpr hj)).elim
  rw [lower]
  simp [mul_comm]

/-- Transfer vanishing at nonmultiples of n up to and including N. -/
private theorem fpSupportTransfer {K : Type*} [Field K] [DecidableEq K]
    (A B H : Finset K) {n N : ℕ} (hN : N < H.card) (hα : (A.card : K) ≠ 0)
    (hSum : H = (A ×ˢ B).image (fun x : K × K => x.1+x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1+x.2) ↑(A ×ˢ B))
    (hH : ∀ j, 0 < j → j < H.card → ∑ x ∈ H, x^j = 0)
    (hA : ∀ j, 0 < j → j ≤ N → ¬n ∣ j → ∑ a ∈ A, a^j = 0) :
    ∀ j, 0 < j → j ≤ N → ¬n ∣ j → ∑ b ∈ B, b^j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjN hnd
    have he := (fpSupportedConvolutionEnds A B hj (Or.inr hnd)
      (fun i hi hij hni => hA i hi (hij.le.trans hjN) hni)
      (fun i hi hij hni => ih i hij hi (hij.le.trans hjN) hni)).symm.trans
        ((fpPowerSumConvolution A B H hSum hinj j).symm.trans
          (hH j hj (lt_of_le_of_lt hjN hN)))
    rw [hA j hj hjN hnd, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hα

private theorem fpSupportedPair {K : Type*} [Field K] [DecidableEq K]
    (A B H : Finset K) {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ A.card)
    (hsize : 2 ≤ A.card) (hα : (A.card : K) ≠ 0)
    (hbal : A.card = B.card) (hcard : H.card = A.card * B.card)
    (hSum : H = (A ×ˢ B).image (fun x : K × K => x.1+x.2))
    (hinj : Set.InjOn (fun x : K × K => x.1+x.2) ↑(A ×ˢ B))
    (hH : ∀ j, 0 < j → j < H.card → ∑ x ∈ H, x^j = 0)
    (hcase : k = n ∨ ¬n ∣ k)
    (hA : ∀ j, 0 < j → j < k → ¬n ∣ j → ∑ a ∈ A, a^j = 0) :
    (∀ j, 0 < j → j < k → ¬n ∣ j → ∑ b ∈ B, b^j = 0) ∧
      (∑ b ∈ B, b^k) = -(∑ a ∈ A, a^k) := by
  have hk0 : 0 < k := by
    by_contra! hz
    have hkz : k = 0 := by omega
    subst k
    rcases hcase with h | h
    · omega
    · exact h (dvd_zero n)
  have hkH : k < H.card := by
    rw [hcard]
    have hprod := Nat.mul_lt_mul_of_pos_left (show 1 < B.card by omega)
      (show 0 < A.card by omega)
    exact lt_of_le_of_lt hk (by simpa only [Nat.mul_one] using hprod)
  have hB (j : ℕ) (hj : 0 < j) (hjk : j < k) (hnd : ¬n ∣ j) : ∑ b ∈ B, b^j = 0 :=
    fpSupportTransfer A B H (N := k-1) (by omega) hα hSum hinj hH
      (fun i hi hik hni => hA i hi (by omega) hni) j hj (by omega) hnd
  refine ⟨hB, ?_⟩
  have he := (fpSupportedConvolutionEnds A B hk0 hcase hA hB).symm.trans
    ((fpPowerSumConvolution A B H hSum hinj k).symm.trans (hH k hk0 hkH))
  rw [← hbal, ← mul_add] at he
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left hα)

open Polynomial in
private theorem fpRootNewton {K : Type*} [Field K] (T : Finset K) (P : K[X])
    (hP : P = ∏ t ∈ T, (X - C t)) {k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T.card) :
    (k : K) * P.coeff (T.card-k) = -(∑ t ∈ T, t^k) -
      ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun q : ℕ × ℕ => q.1 ∈ Set.Ioo 0 k),
        P.coeff (T.card-q.1) * ∑ t ∈ T, t^q.2 := by
  classical
  let ev : MvPolynomial ↥T K →ₐ[K] K := MvPolynomial.aeval (fun t : ↥T => (t : K))
  have hpow (j : ℕ) : ev (MvPolynomial.psum ↥T K j) = ∑ t ∈ T, t^j := by
    simp only [ev, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    exact T.sum_coe_sort (fun t => t^j)
  have hes (j : ℕ) : ev (MvPolynomial.esymm ↥T K j) = T.val.esymm j := by
    simp only [ev, MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.univ_eq_attach,
      Finset.attach_val]
    exact congrArg (fun m : Multiset K => m.esymm j) (Multiset.attach_map_val T.val)
  have vieta (j : ℕ) (hj : j ≤ T.card) :
      P.coeff (T.card-j) = (-1 : K)^j * T.val.esymm j := by
    rw [hP]
    change (T.val.map (fun t => X - C t)).prod.coeff (T.card-j) = _
    rw [Multiset.prod_X_sub_C_coeff _ (show T.card-j ≤ T.val.card from Nat.sub_le _ _)]
    change (-1 : K)^(T.card-(T.card-j)) * T.val.esymm (T.card-(T.card-j)) = _
    rw [Nat.sub_sub_self hj]
  have hn := congrArg (fun f => ev f) (MvPolynomial.psum_eq_mul_esymm_sub_sum ↥T K k hk)
  simp only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, hpow, hes] at hn
  have hrem : (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun q : ℕ × ℕ => q.1 ∈ Set.Ioo 0 k),
      (-1 : K)^q.1 * T.val.esymm q.1 * (∑ t ∈ T, t^q.2)) =
      ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun q : ℕ × ℕ => q.1 ∈ Set.Ioo 0 k),
        P.coeff (T.card-q.1) * ∑ t ∈ T, t^q.2 := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqk : q.1 < k := (Finset.mem_filter.mp hq).2.2
    rw [vieta q.1 (hqk.le.trans hkT)]
  rw [hrem] at hn
  rw [vieta k hkT, hn, pow_succ]
  ring

open Polynomial in
private theorem fpSupportedRootCoeff {K : Type*} [Field K] (T : Finset K) (P : K[X])
    (hP : P = ∏ t ∈ T, (X - C t)) {n k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T.card)
    (hcase : k = n ∨ ¬n ∣ k)
    (hmom : ∀ j, 1 ≤ j → j < k → ¬n ∣ j → ∑ t ∈ T, t^j = 0)
    (hcoeff : ∀ j, 1 ≤ j → j < k → ¬n ∣ j → P.coeff (T.card-j) = 0) :
    (k : K) * P.coeff (T.card-k) = -(∑ t ∈ T, t^k) := by
  rw [fpRootNewton T P hP hk hkT]
  have hrem : (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun q : ℕ × ℕ => q.1 ∈ Set.Ioo 0 k),
      P.coeff (T.card-q.1) * ∑ t ∈ T, t^q.2) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨ha, hmid⟩ := Finset.mem_filter.mp hq
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    obtain ⟨hpos, hlt⟩ := hmid
    by_cases hni : n ∣ q.1
    · have hnj : ¬n ∣ q.2 := by
        intro hdvd
        rcases hcase with rfl | hn
        · exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hpos hni)
        · exact hn (hsum ▸ dvd_add hni hdvd)
      rw [hmom q.2 (by omega) (by omega) hnj, mul_zero]
    · rw [hcoeff q.1 hpos hlt hni, zero_mul]
  rw [hrem, sub_zero]

open Polynomial in
private theorem fpSupportedRootZeros {K : Type*} [Field K] (T : Finset K) (P : K[X])
    (hP : P = ∏ t ∈ T, (X - C t)) {n N : ℕ} (hN : N ≤ T.card)
    (hnz : ∀ j, 1 ≤ j → j ≤ N → (j : K) ≠ 0)
    (hmom : ∀ j, 1 ≤ j → j ≤ N → ¬n ∣ j → ∑ t ∈ T, t^j = 0) :
    ∀ j, 1 ≤ j → j ≤ N → ¬n ∣ j → P.coeff (T.card-j) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjN hnon
    have h := fpSupportedRootCoeff T P hP hj (hjN.trans hN) (Or.inr hnon)
      (fun i hi hij hni => hmom i hi (hij.le.trans hjN) hni)
      (fun i hi hij hni => ih i hij hi (hij.le.trans hjN) hni)
    rw [hmom j hj hjN hnon, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hnz j hj hjN)

open Polynomial in
private theorem fpSupportedRootLeading {K : Type*} [Field K] (T : Finset K) (P : K[X])
    (hP : P = ∏ t ∈ T, (X - C t)) {n k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T.card)
    (hcase : k = n ∨ ¬n ∣ k)
    (hnz : ∀ j, 1 ≤ j → j < k → (j : K) ≠ 0)
    (hmom : ∀ j, 1 ≤ j → j < k → ¬n ∣ j → ∑ t ∈ T, t^j = 0) :
    (k : K) * P.coeff (T.card-k) = -(∑ t ∈ T, t^k) := by
  apply fpSupportedRootCoeff T P hP hk hkT hcase hmom
  intro j hj hjk hnon
  exact fpSupportedRootZeros T P hP (N := k-1) (by omega)
    (fun i hi hik => hnz i hi (by omega))
    (fun i hi hik hni => hmom i hi (by omega) hni) j hj (by omega) hnon

private theorem fpNegPowerSum {K : Type*} [Field K] [DecidableEq K] (A : Finset K) (j : ℕ) :
    (∑ z ∈ A.image (fun a => -a), z ^ j) = (-1 : K) ^ j * ∑ a ∈ A, a ^ j := by
  rw [Finset.sum_image neg_injective.injOn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_pow, neg_one_mul]

namespace FpDecomposition

variable {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}

private theorem size_lt (q : FpDecomposition H A B) : A.card < p := by
  have hab := fpSummandCardLe A B H (Finset.card_pos.mp (by have := q.twoB; omega)) q.sum
  have h := (FpSumsetInput.groupFacts Fact.out H q.unit q.one q.mul q.inv q.proper).twice_card_le
  have := q.twoA
  omega

private theorem phi_form (q : FpDecomposition H A B) :
    ∃ r : ℕ, 2 ≤ r ∧ p = r * A.card ^ 2 + 1 := by
  simpa only [q.balanced.2] using
    (FpSumsetInput.groupFacts Fact.out H q.unit q.one q.mul q.inv q.proper).prime_form

private theorem supportLead (q : FpDecomposition H A B) {n k : ℕ} (hn : 2 ≤ n)
    (hk₀ : 1 ≤ k) (hk : k ≤ A.card) (hcase : k = n ∨ ¬ n ∣ k)
    (hlowA : ∀ j, 0 < j → j < k → ¬ n ∣ j → ∑ a ∈ A, a ^ j = 0) :
    (∀ j, 0 < j → j < k → ¬ n ∣ j → (fpMirrorF B).coeff (A.card - j) = 0) ∧
    (∀ j, 0 < j → j < k → ¬ n ∣ j → (fpPartialG A).coeff (A.card - j) = 0) ∧
    (fpMirrorF B).coeff (A.card - k) = (∑ a ∈ A, a ^ k) / (k : ZMod p) ∧
    (fpPartialG A).coeff (A.card - k) =
      (-1 : ZMod p) ^ (k - 1) * (∑ a ∈ A, a ^ k) / (k : ZMod p) := by
  classical
  let Z := A.image (fun a => -a)
  have hZ : Z.card = A.card := Finset.card_image_of_injective _ neg_injective
  have he := q.balanced.1
  have hlt := q.size_lt
  have hpos := q.twoA
  have nz (j : ℕ) (h0 : 1 ≤ j) (hj : j ≤ k) : (j : ZMod p) ≠ 0 :=
    fpCastNonzero j h0 (by omega)
  obtain ⟨hc, hi, _, _⟩ := fpHansonPetridis H A B q.unit q.one q.mul q.inv q.proper
    q.sum q.twoA q.twoB
  let g := FpSumsetInput.groupFacts Fact.out H q.unit q.one q.mul q.inv q.proper
  obtain ⟨hlowB, htop⟩ := fpSupportedPair A B H hn hk q.twoA (fpCastNonzero _ (by omega) hlt)
    he hc q.sum hi (fun j h0 hj => g.sum_pow_eq_zero h0 hj) hcase hlowA
  have hlowZ (j : ℕ) (h0 : 0 < j) (hj : j < k) (hnd : ¬ n ∣ j) :
      ∑ z ∈ Z, z ^ j = 0 := by rw [fpNegPowerSum A j, hlowA j h0 hj hnd, mul_zero]
  have hF : fpMirrorF B = ∏ t ∈ B, (Polynomial.X - Polynomial.C t) := rfl
  have hG : fpPartialG A = ∏ t ∈ Z, (Polynomial.X - Polynomial.C t) := fpMirrorRoots A
  have hFgap := fpSupportedRootZeros B _ hF (n := n) (N := k - 1) (by omega)
    (fun j h0 hj => nz j h0 (by omega)) (fun j h0 hj => hlowB j h0 (by omega))
  have hGgap := fpSupportedRootZeros Z _ hG (n := n) (N := k - 1) (by omega)
    (fun j h0 hj => nz j h0 (by omega)) (fun j h0 hj => hlowZ j h0 (by omega))
  have hFtop := fpSupportedRootLeading B _ hF hk₀ (by omega) hcase
    (fun j h0 hj => nz j h0 hj.le) hlowB
  have hGtop := fpSupportedRootLeading Z _ hG hk₀ (by omega) hcase
    (fun j h0 hj => nz j h0 hj.le) hlowZ
  rw [← he, htop, neg_neg] at hFtop
  rw [hZ, fpNegPowerSum] at hGtop
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j h0 hj hnd
    simpa only [he] using hFgap j h0 (by omega) hnd
  · intro j h0 hj hnd
    simpa only [hZ] using hGgap j h0 (by omega) hnd
  · exact (eq_div_iff (nz k hk₀ le_rfl)).mpr ((mul_comm _ _).trans hFtop)
  · have hsign : (-1 : ZMod p) ^ k = -((-1 : ZMod p) ^ (k - 1)) := by
      cases k with
      | zero => omega
      | succ j => simp [pow_succ]
    apply (eq_div_iff (nz k hk₀ le_rfl)).mpr
    rw [mul_comm, hGtop, hsign, neg_mul, neg_neg]

end FpDecomposition

private def fpPhiC {K : Type*} [CommRing K] (m : K) : K := 3 * m ^ 2 + 4 * m - 1

private def fpPhi {K : Type*} [CommRing K] (m x : K) : K :=
  fpPhiC m * (x - 1) * (x - 2) - 12 * m * (m - x)

private theorem fpPhiExpanded {K : Type*} [CommRing K] (m x : K) :
    fpPhi m x = (3 * x ^ 2 - 9 * x - 6) * m ^ 2 + 4 * (x ^ 2 + 2) * m -
      (x - 1) * (x - 2) := by
  unfold fpPhi fpPhiC
  ring

private theorem fpPhiCast_ne {p u : ℕ} (hu : 0 < u) (hup : u < p) : (u : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt hu hup ((ZMod.natCast_eq_zero_iff u p).mp h)

private theorem fpPhiBounds {p r m : ℕ} (hp : p = r * m ^ 2 + 1) (hr : 2 ≤ r) (hm : 3 ≤ m) :
    m < p ∧ 12 < p ∧ m ^ 2 + 2 < p := by
  have hprod := Nat.mul_le_mul_right (m ^ 2) hr
  have hmin : 9 ≤ m ^ 2 := by nlinarith [Nat.mul_le_mul hm hm]
  have hsq : m ≤ m ^ 2 := by nlinarith [Nat.mul_le_mul_right m (show 1 ≤ m by omega)]
  omega

private theorem fpPhiC_ne {p r m : ℕ} (hp : p = r * m ^ 2 + 1) (hr : 2 ≤ r)
    (hm : 4 ≤ m) : fpPhiC (m : ZMod p) ≠ 0 := by
  let v := 3 * m ^ 2 + 4 * m - 1
  have hmul := Nat.mul_le_mul_right (m ^ 2) hr
  have hfour : 4 * m ≤ m ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right m hm
  have hone : 1 ≤ 3 * m ^ 2 + 4 * m := by omega
  have hvpos : 0 < v := by dsimp [v]; omega
  have hvlt : v < 2 * p := by dsimp [v]; omega
  have hvcast : (v : ZMod p) = fpPhiC (m : ZMod p) := by
    simp only [v, fpPhiC, Nat.cast_sub hone, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_one, Nat.cast_ofNat]
  intro hc
  have hd : p ∣ v := (ZMod.natCast_eq_zero_iff v p).mp (hvcast.trans hc)
  have he := Nat.eq_of_dvd_of_lt_two_mul hvpos.ne' hd hvlt
  have heq : 3 * m ^ 2 + 4 * m = r * m ^ 2 + 2 := by dsimp [v] at he; omega
  have hl : m ∣ 3 * m ^ 2 + 4 * m := ⟨3 * m + 4, by ring⟩
  have hrdiv : m ∣ r * m ^ 2 := ⟨r * m, by ring⟩
  rw [heq] at hl
  have hm2 := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right hrdiv).mpr hl)
  omega

private theorem fpPhiUnique {p r m n k : ℕ} [Fact p.Prime]
    (hp : p = r * m ^ 2 + 1) (hr : 2 ≤ r)
    (hn : 4 ≤ n) (hnk : n < k) (hkm : k ≤ m)
    (h₁ : fpPhi (m : ZMod p) n = 0) (h₂ : fpPhi (m : ZMod p) k = 0) : False := by
  have bounds := fpPhiBounds hp hr (by omega)
  have hc := fpPhiC_ne hp hr (by omega)
  have hdiff : (k : ZMod p) - n ≠ 0 := by
    simpa only [Nat.cast_sub hnk.le] using
      (fpPhiCast_ne (p := p) (u := k - n) (by omega) (by omega))
  let D := (m - k) * n + m * (k - 3) + 2
  have hk3 : 3 ≤ k := by omega
  have hsmall : D < p := calc
    D ≤ (m - k) * m + m * (k - 3) + 2 := by
      dsimp [D]
      exact Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (hnk.le.trans hkm)) _) _
    _ = m * ((m - k) + (k - 3)) + 2 := by ring
    _ ≤ m ^ 2 + 2 := by
      rw [pow_two]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) _
    _ < p := bounds.2.2
  have hcast : (D : ZMod p) = (m : ZMod p) * (n + (k : ZMod p) - 3) - n * k + 2 := by
    simp only [D, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkm, Nat.cast_sub hk3, Nat.cast_ofNat]
    ring
  have hD : (D : ZMod p) ≠ 0 := fpPhiCast_ne (by dsimp [D]; omega) hsmall
  apply mul_ne_zero (mul_ne_zero hc hdiff) hD
  rw [hcast]
  calc
    _ = fpPhi (m : ZMod p) k * (m - (n : ZMod p)) -
        fpPhi (m : ZMod p) n * (m - (k : ZMod p)) := by unfold fpPhi; ring
    _ = 0 := by rw [h₁, h₂]; ring

private theorem fpPhiTwo_ne {p r m : ℕ} [Fact p.Prime] (hp : p = r * m ^ 2 + 1)
    (hr : 2 ≤ r) (hm : 3 ≤ m) : fpPhi (m : ZMod p) 2 ≠ 0 := by
  obtain ⟨hmp, h12p, _⟩ := fpPhiBounds hp hr hm
  have h12 : (12 : ZMod p) ≠ 0 := fpPhiCast_ne (by decide : 0 < 12) h12p
  have hM : (m : ZMod p) ≠ 0 := fpPhiCast_ne (by omega) hmp
  have hM2 : (m : ZMod p) - 2 ≠ 0 := by
    simpa only [Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat] using
      (fpPhiCast_ne (p := p) (u := m - 2) (by omega) (by omega))
  rw [show fpPhi (m : ZMod p) 2 = -(12 * m * ((m : ZMod p) - 2)) by unfold fpPhi; ring]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h12 hM) hM2)

open Polynomial

private theorem fpTopJetMulCross {R : Type*} [Semiring R] (P Q : R[X]) {M N k : ℕ}
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ N) (hk : 0 < k)
    (hcross : ∀ i, 0 < i → i < k → fpTopJet P M i * fpTopJet Q N (k-i) = 0) :
    fpTopJet (P*Q) (M+N) k =
      fpTopJet P M 0 * fpTopJet Q N k + fpTopJet P M k * fpTopJet Q N 0 := by
  have hsum : (∑ i ∈ Finset.range k, (reflect M P).coeff i * (reflect N Q).coeff (k-i)) =
      (reflect M P).coeff 0 * (reflect N Q).coeff k := by
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero]
    · intro i hi hi₀
      rw [← fpTopJet_as_reflect P M i hP, ← fpTopJet_as_reflect Q N (k-i) hQ]
      exact hcross i (Nat.pos_of_ne_zero hi₀) (Finset.mem_range.mp hi)
    · exact fun hn => (hn (Finset.mem_range.mpr hk)).elim
  calc
    _ = (reflect M P * reflect N Q).coeff k := by
      rw [fpTopJet_as_reflect _ _ _ (natDegree_mul_le_of_le hP hQ), reflect_mul P Q hP hQ]
    _ = (reflect M P).coeff 0 * (reflect N Q).coeff k +
          (reflect M P).coeff k * (reflect N Q).coeff 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (reflect M P).coeff i * (reflect N Q).coeff j)]
      rw [Finset.sum_range_succ, hsum, Nat.sub_self]
    _ = _ := by
      simp only [fpTopJet_as_reflect P M _ hP, fpTopJet_as_reflect Q N _ hQ]

private theorem fpTopJetIterate {R : Type*} [Semiring R] (P : R[X]) {M t : ℕ}
    (ht : t ≤ M) (j : ℕ) :
    fpTopJet (derivative^[t] P) (M-t) j =
      ((M-j).descFactorial t : R) * fpTopJet P M j := by
  by_cases hj : j ≤ M-t
  · have hidx : M-t-j+t = M-j := by omega
    simp only [fpTopJet, ite_eq_left hj, ite_eq_left (show j ≤ M by omega),
      coeff_iterate_derivative, hidx, nsmul_eq_mul]
  · by_cases hjM : j ≤ M
    · have hz : (M-j).descFactorial t = 0 := Nat.descFactorial_of_lt (by omega)
      simp [fpTopJet, hj, hz]
    · simp [fpTopJet, hj, hjM]

private theorem fpSupportedDerivativeProduct {K : Type*} [CommSemiring K]
    (F G : K[X]) {α n k t s : ℕ}
    (hFm : F.Monic) (hGm : G.Monic) (hF : F.natDegree = α) (hG : G.natDegree = α)
    (hk : 0 < k) (hkα : k ≤ α) (hcase : k = n ∨ ¬ n ∣ k)
    (hfgap : ∀ j, 0 < j → j < k → ¬ n ∣ j → F.coeff (α-j) = 0)
    (hggap : ∀ j, 0 < j → j < k → ¬ n ∣ j → G.coeff (α-j) = 0)
    (hroom : k+t+s ≤ 2*α) :
    ((derivative^[t] F)*(derivative^[s] G)).coeff (2*α-t-s-k) =
      ((α-k).descFactorial t : K) * (α.descFactorial s : K) * F.coeff (α-k) +
      (α.descFactorial t : K) * ((α-k).descFactorial s : K) * G.coeff (α-k) := by
  rcases lt_or_ge α t with ht | ht
  · simp [iterate_derivative_eq_zero (hF.trans_lt ht), Nat.descFactorial_of_lt ht,
      Nat.descFactorial_of_lt ((Nat.sub_le α k).trans_lt ht)]
  rcases lt_or_ge α s with hs | hs
  · simp [iterate_derivative_eq_zero (hG.trans_lt hs), Nat.descFactorial_of_lt hs,
      Nat.descFactorial_of_lt ((Nat.sub_le α k).trans_lt hs)]
  have hFd : (derivative^[t] F).natDegree ≤ α-t := hF ▸ natDegree_iterate_derivative F t
  have hGd : (derivative^[s] G).natDegree ≤ α-s := hG ▸ natDegree_iterate_derivative G s
  have cross (i : ℕ) (hi : 0 < i) (hik : i < k) :
      fpTopJet (derivative^[t] F) (α-t) i * fpTopJet (derivative^[s] G) (α-s) (k-i) = 0 := by
    rw [fpTopJetIterate F ht i, fpTopJetIterate G hs (k-i)]
    by_cases hni : n ∣ i
    · have hnd : ¬ n ∣ k-i := by
        intro hd
        rcases hcase with rfl | hnk
        · exact (Nat.not_le_of_gt hik) (Nat.le_of_dvd hi hni)
        · exact hnk ((show i+(k-i) = k by omega) ▸ dvd_add hni hd)
      have hg : fpTopJet G α (k-i) = 0 := by
        simpa only [fpTopJet, ite_eq_left (show k-i ≤ α by omega)] using
          hggap (k-i) (by omega) (by omega) hnd
      rw [hg, mul_zero, mul_zero]
    · have hf : fpTopJet F α i = 0 := by
        simpa only [fpTopJet, ite_eq_left (hik.le.trans hkα)] using hfgap i hi hik hni
      rw [hf, mul_zero, zero_mul]
  have h := fpTopJetMulCross (derivative^[t] F) (derivative^[s] G) hFd hGd hk cross
  have hF0 : fpTopJet F α 0 = 1 := by
    simpa only [fpTopJet, Nat.zero_le, ite_true, Nat.sub_zero, ← hF] using hFm.coeff_natDegree
  have hG0 : fpTopJet G α 0 = 1 := by
    simpa only [fpTopJet, Nat.zero_le, ite_true, Nat.sub_zero, ← hG] using hGm.coeff_natDegree
  have hFk : fpTopJet F α k = F.coeff (α-k) := ite_eq_left hkα
  have hGk : fpTopJet G α k = G.coeff (α-k) := ite_eq_left hkα
  have hidx : α-t+(α-s)-k = 2*α-t-s-k := by omega
  have htop : k ≤ α-t+(α-s) := by omega
  simp only [fpTopJetIterate F ht, fpTopJetIterate G hs, Nat.sub_zero, hF0, hG0,
    hFk, hGk, mul_one] at h
  rw [fpTopJet, ite_eq_left htop, hidx] at h
  exact h.trans (by ac_rfl)

private theorem fpSupportedDerivativeProductTau {K : Type*} [Field K]
    (F G : K[X]) {α n k t s : ℕ} (τ : K)
    (hFm : F.Monic) (hGm : G.Monic) (hF : F.natDegree = α) (hG : G.natDegree = α)
    (hk : 0 < k) (hkα : k ≤ α) (hcase : k = n ∨ ¬ n ∣ k)
    (hfgap : ∀ j, 0 < j → j < k → ¬ n ∣ j → F.coeff (α-j) = 0)
    (hggap : ∀ j, 0 < j → j < k → ¬ n ∣ j → G.coeff (α-j) = 0)
    (hroom : k+t+s ≤ 2*α) (hFk : F.coeff (α-k) = τ / (k : K))
    (hGk : G.coeff (α-k) = (-1 : K)^(k-1) * τ / (k : K)) :
    ((derivative^[t] F)*(derivative^[s] G)).coeff (2*α-t-s-k) =
      τ / (k : K) * (((α-k).descFactorial t : K) * (α.descFactorial s : K) +
        (-1 : K)^(k-1) * (α.descFactorial t : K) * ((α-k).descFactorial s : K)) := by
  rw [fpSupportedDerivativeProduct F G hFm hGm hF hG hk hkα hcase hfgap hggap hroom, hFk, hGk]
  ring

section

open Polynomial

private theorem fpPhiFallThree {K : Type*} [CommRing K] (a : ℕ) :
    (a.descFactorial 3 : K) = (a : K) * ((a : K) - 1) * ((a : K) - 2) := by
  by_cases ha : 2 ≤ a
  · rw [show 3 = 2 + 1 by decide, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub ha, Nat.cast_ofNat, Nat.cast_descFactorial_two]
    ring
  · have h : a ≤ 1 := by omega
    interval_cases a <;> norm_num [Nat.descFactorial]

private theorem fpPhiEndpointEquations {K : Type*} [Field K] (F G : K[X]) {m n k : ℕ} (τ : K)
    (hFm : F.Monic) (hGm : G.Monic) (hF : F.natDegree = m) (hG : G.natDegree = m)
    (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hcase : k = n ∨ ¬ n ∣ k)
    (hf : ∀ j, 0 < j → j < k → ¬ n ∣ j → F.coeff (m - j) = 0)
    (hg : ∀ j, 0 < j → j < k → ¬ n ∣ j → G.coeff (m - j) = 0)
    (hFk : F.coeff (m - k) = τ / (k : K)) (hGk : G.coeff (m - k) = (-1 : K) ^ (k - 1) * τ / (k : K))
    (hsecond : C (m : K) * (G * F.derivative.derivative + F * G.derivative.derivative) =
      C (2 * ((m : K) - 1)) * F.derivative * G.derivative)
    (hthird : C ((m : K) * (3 * (m : K) ^ 2 + 4 * (m : K) - 1)) *
        (G * F.derivative.derivative.derivative - F * G.derivative.derivative.derivative) =
      C (3 * (3 * (m : K) ^ 3 - 2 * (m : K) ^ 2 - 5 * (m : K) + 2)) *
        (G.derivative * F.derivative.derivative - F.derivative * G.derivative.derivative)) :
    (τ / (k : K)) * (1 + (-1 : K) ^ (k - 1)) * (m : K) * (k : K) * ((k : K) - 1) = 0 ∧
    (τ / (k : K)) * (1 - (-1 : K) ^ (k - 1)) * (m : K) * (k : K) * fpPhi (m : K) (k : K) = 0 := by
  have prod (t s ℓ : ℕ) (hℓ : t + s = ℓ) (hroom : k + ℓ ≤ 2 * m) :
      ((derivative^[t] F) * (derivative^[s] G)).coeff (2 * m - ℓ - k) =
      τ / (k : K) * (((m-k).descFactorial t : K) * (m.descFactorial s : K) +
        (-1 : K) ^ (k - 1) * (m.descFactorial t : K) * ((m-k).descFactorial s : K)) := by
    rw [show 2 * m - ℓ - k = 2 * m - t - s - k by omega]
    exact fpSupportedDerivativeProductTau F G τ hFm hGm hF hG (by omega) hkm hcase hf hg
      (by omega) hFk hGk
  have p20 := prod 2 0 2 rfl (by omega)
  have p02 := prod 0 2 2 rfl (by omega)
  have p11 := prod 1 1 2 rfl (by omega)
  have p30 := prod 3 0 3 rfl (by omega)
  have p03 := prod 0 3 3 rfl (by omega)
  have p21 := prod 2 1 3 rfl (by omega)
  have p12 := prod 1 2 3 rfl (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.descFactorial_zero,
    Nat.descFactorial_one, Nat.cast_descFactorial_two, fpPhiFallThree, Nat.cast_sub hkm,
    Nat.cast_one, one_mul, mul_one] at p20 p02 p11 p30 p03 p21 p12
  have e2 := congrArg (fun P : K[X] => P.coeff (2 * m - 2 - k)) hsecond
  simp only [mul_assoc, coeff_C_mul, coeff_add] at e2
  rw [mul_comm G F.derivative.derivative, p20, p02, p11] at e2
  have e3 := congrArg (fun P : K[X] => P.coeff (2 * m - 3 - k)) hthird
  simp only [coeff_C_mul, coeff_sub] at e3
  rw [mul_comm G F.derivative.derivative.derivative, mul_comm G.derivative F.derivative.derivative,
    p30, p03, p21, p12] at e3
  constructor
  · linear_combination e2
  · unfold fpPhi fpPhiC
    linear_combination -e3

private theorem fpPhiCoefficient {p m n k : ℕ} [Fact p.Prime] (F G : (ZMod p)[X]) (τ : ZMod p)
    (hFm : F.Monic) (hGm : G.Monic) (hF : F.natDegree = m) (hG : G.natDegree = m)
    (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hsize : 2 * m ^ 2 + 1 ≤ p)
    (hcase : k = n ∨ ¬ n ∣ k) (hτ : τ ≠ 0)
    (hf : ∀ j, 0 < j → j < k → ¬ n ∣ j → F.coeff (m - j) = 0)
    (hg : ∀ j, 0 < j → j < k → ¬ n ∣ j → G.coeff (m - j) = 0)
    (hFk : F.coeff (m - k) = τ / (k : ZMod p))
    (hGk : G.coeff (m - k) = (-1 : ZMod p) ^ (k - 1) * τ / (k : ZMod p))
    (hsecond : C (m : ZMod p) * (G * F.derivative.derivative + F * G.derivative.derivative) =
      C (2 * ((m : ZMod p) - 1)) * F.derivative * G.derivative)
    (hthird : C ((m : ZMod p) * (3 * (m : ZMod p) ^ 2 + 4 * (m : ZMod p) - 1)) *
        (G * F.derivative.derivative.derivative - F * G.derivative.derivative.derivative) =
      C (3 * (3 * (m : ZMod p) ^ 3 - 2 * (m : ZMod p) ^ 2 - 5 * (m : ZMod p) + 2)) *
        (G.derivative * F.derivative.derivative - F.derivative * G.derivative.derivative)) :
    Even k ∧ fpPhi (m : ZMod p) (k : ZMod p) = 0 := by
  obtain ⟨h2, h3⟩ := fpPhiEndpointEquations F G τ hFm hGm hF hG hm hk hkm hcase hf hg hFk hGk hsecond hthird
  have hms : m ≤ m ^ 2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left m (by omega : 1 ≤ m)
  have hm0 : (m : ZMod p) ≠ 0 := fpPhiCast_ne (by omega) (by omega)
  have hk0 : (k : ZMod p) ≠ 0 := fpPhiCast_ne (by omega) (by omega)
  have hk1 : (k : ZMod p) - 1 ≠ 0 := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using
      (fpPhiCast_ne (p := p) (u := k - 1) (by omega) (by omega))
  have hTwo : (2 : ZMod p) ≠ 0 := fpPhiCast_ne (p := p) (u := 2) (by decide) (by omega)
  have ht : τ / (k : ZMod p) ≠ 0 := div_ne_zero hτ hk0
  have he : 1 + (-1 : ZMod p) ^ (k - 1) = 0 := by
    by_contra h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht h) hm0) hk0) hk1) h2
  have heven : Even k := by
    by_contra h
    have hprev : Even (k - 1) := by rw [Nat.even_iff] at h ⊢; omega
    rw [hprev.neg_one_pow] at he
    exact hTwo (by simpa only [one_add_one_eq_two] using he)
  have hs : (-1 : ZMod p) ^ (k - 1) = -1 := by linear_combination he
  have hn : 1 - (-1 : ZMod p) ^ (k - 1) ≠ 0 := by simpa only [hs, sub_neg_eq_add, one_add_one_eq_two] using hTwo
  exact ⟨heven, (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hn) hm0) hk0)⟩

end

namespace FpDecomposition

variable {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}

private theorem sparse (q : FpDecomposition H A B) (hm : 3 ≤ A.card)
    (hcenter : ∑ a ∈ A, a = 0)
    (hphi : ∀ n k : ℕ, 2 ≤ n → 2 ≤ k → k ≤ A.card → (k = n ∨ ¬ n ∣ k) →
      (∀ j, 0 < j → j < k → ¬ n ∣ j → ∑ a ∈ A, a ^ j = 0) →
      (∑ a ∈ A, a ^ k) ≠ 0 → Even k ∧ fpPhi (A.card : ZMod p) k = 0) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ A.card → ¬ n ∣ j →
      (fpMirrorF B).coeff (A.card - j) = 0 ∧ (fpPartialG A).coeff (A.card - j) = 0 := by
  classical
  obtain ⟨r,hr,hp⟩ := q.phi_form
  let g := FpSumsetInput.groupFacts Fact.out H q.unit q.one q.mul q.inv q.proper
  obtain ⟨hc,hi,_,_⟩ := fpHansonPetridis H A B q.unit q.one q.mul q.inv q.proper
    q.sum q.twoA q.twoB
  have hlt := q.size_lt
  have nz (j : ℕ) (h0 : 1 ≤ j) (hj : j ≤ A.card) : (j : ZMod p) ≠ 0 :=
    fpCastNonzero j h0 (by omega)
  obtain ⟨n,hn,hsize,hlow,_,ht,_⟩ := fpFirstPair A B H q.twoA q.twoB (nz _ (by omega) le_rfl)
    hcenter q.sum hi hc (fun j h0 hj => g.sum_pow_eq_zero h0 hj)
  have hnm := (le_min_iff.mp hsize).1
  obtain ⟨heven,hroot⟩ := hphi n n hn hn hnm (Or.inl rfl) (fun j h0 hj _ => hlow j h0 hj) ht
  have hn2 : n ≠ 2 := by
    rintro rfl
    exact fpPhiTwo_ne hp hr hm (by simpa using hroot)
  have hn4 : 4 ≤ n := by obtain ⟨z,hz⟩ := heven; omega
  have Asupp (j : ℕ) (h0 : 0 < j) (hj : j ≤ A.card) (hnd : ¬ n ∣ j) :
      ∑ a ∈ A, a ^ j = 0 := by
    by_contra hnon
    let bad (i : ℕ) := 0 < i ∧ i ≤ A.card ∧ ¬ n ∣ i ∧ (∑ a ∈ A, a ^ i) ≠ 0
    have hex : ∃ i, bad i := ⟨j,h0,hj,hnd,hnon⟩
    let k := Nat.find hex
    obtain ⟨hk0,hkm,hnk,hkt⟩ : bad k := Nat.find_spec hex
    have hnklt : n < k := by
      rcases lt_trichotomy k n with h | h | h
      · exact (hkt (hlow k hk0 h)).elim
      · exact (hnk (h ▸ dvd_refl n)).elim
      · exact h
    have hpre (i : ℕ) (h0i : 0 < i) (hi : i < k) (hni : ¬ n ∣ i) :
        ∑ a ∈ A, a ^ i = 0 := by
      by_contra hi'
      exact Nat.find_min hex hi ⟨h0i, hi.le.trans hkm, hni, hi'⟩
    have hkroot := (hphi n k hn (by omega) hkm (Or.inr hnk) hpre hkt).2
    exact fpPhiUnique hp hr hn4 hnklt hkm hroot hkroot
  have hal : A.card < H.card := by
    rw [hc]
    exact lt_of_eq_of_lt (Nat.mul_one _).symm
      (Nat.mul_lt_mul_of_pos_left q.twoB (by omega))
  have Bsupp := fpSupportTransfer A B H hal (nz _ (by omega) le_rfl)
    q.sum hi (fun j h0 hj => g.sum_pow_eq_zero h0 hj) Asupp
  let Z := A.image (fun a => -a)
  have hZ : Z.card = A.card := Finset.card_image_of_injective _ neg_injective
  have he := q.balanced.1
  have cF := fpSupportedRootZeros B (fpMirrorF B) rfl he.le nz Bsupp
  have cG := fpSupportedRootZeros Z (fpPartialG A) (fpMirrorRoots A) hZ.ge nz
    (fun j h0 hj hnd => by rw [fpNegPowerSum A j, Asupp j h0 hj hnd, mul_zero])
  refine ⟨n, hn4, fun j h0 hj hnd => ⟨?_, ?_⟩⟩
  · simpa only [he] using cF j h0 hj hnd
  · simpa only [hZ] using cG j h0 hj hnd

end FpDecomposition

section

open Polynomial

private theorem fpSparseRootZero {K : Type*} [Field K] [DecidableEq K] (T : Finset K) :
    (fpMirrorF T).coeff 0 = 0 ↔ 0 ∈ T := by
  simp [fpMirrorF, coeff_zero_eq_eval_zero, eval_prod, Finset.prod_eq_zero_iff]

private theorem fpSparseConstant {K : Type*} [Field K] [DecidableEq K] (T : Finset K)
    (h₁ : (fpMirrorF T).coeff 1 = 0) : (fpMirrorF T).coeff 0 ≠ 0 := by
  intro h₀
  have hz : (fpMirrorF T).derivative.eval 0 ≠ 0 :=
    (fpSimpleRoot T 0 ((fpSparseRootZero T).mp h₀)).2
  apply hz
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simpa using h₁

private theorem fpSparseLowest {K : Type*} [Field K] [DecidableEq K] (A B : Finset K) (m n : ℕ)
    (_hA : A.card = m) (hB : B.card = m) (hm : 3 ≤ m) (hn : 4 ≤ n)
    (hzero : 0 ∉ (A ×ˢ B).image (fun x : K × K => x.1 + x.2))
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ n ∣ j →
      (fpMirrorF B).coeff (m - j) = 0 ∧ (fpPartialG A).coeff (m - j) = 0) :
    let F := fpMirrorF B
    let G := fpPartialG A
    n ∣ m ∧ F.coeff 0 ≠ 0 ∧ G.coeff 0 ≠ 0 ∧
      ∃ ν : ℕ, 4 ≤ ν ∧ ν ≤ m ∧ (∀ j : ℕ, 0 < j → j < ν → F.coeff j = 0 ∧ G.coeff j = 0) ∧
        (F.coeff ν ≠ 0 ∨ G.coeff ν ≠ 0) := by
  classical
  intro F G
  let Z := A.image (fun a => -a)
  have hG : G = fpMirrorF Z := fpMirrorRoots A
  have hd : n ∣ m := by
    by_contra hnd
    obtain ⟨hf, hg⟩ := hs m (by omega) le_rfl hnd
    rw [Nat.sub_self] at hf hg
    have hb := (fpSparseRootZero B).mp hf
    have hgz : (fpMirrorF Z).coeff 0 = 0 := by rw [← hG]; exact hg
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp ((fpSparseRootZero Z).mp hgz)
    have ha0 : a = 0 := neg_eq_zero.mp he
    subst a
    exact hzero (Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨ha, hb⟩, zero_add _⟩)
  have hnm := Nat.le_of_dvd (by omega : 0 < m) hd
  have hsmall (j : ℕ) (hj : 0 < j) (hjn : j < n) : F.coeff j = 0 ∧ G.coeff j = 0 := by
    have hjm : j ≤ m := by omega
    have hnd : ¬ n ∣ m - j := fun h => Nat.not_dvd_of_pos_of_lt hj hjn ((Nat.dvd_sub_iff_right hjm hd).mp h)
    simpa only [show m - (m - j) = j by omega] using hs (m - j) (by omega) (by omega) hnd
  obtain ⟨hf1, hg1⟩ := hsmall 1 (by decide) (by omega)
  have hf0 : F.coeff 0 ≠ 0 := fpSparseConstant B hf1
  have hg0 : G.coeff 0 ≠ 0 := by
    rw [hG] at hg1 ⊢
    exact fpSparseConstant Z hg1
  have hfm : F.Monic := monic_prod_X_sub_C id B
  have hdegree : F.natDegree = m := (natDegree_finsetProd_X_sub_C_eq_card B id).trans hB
  have htop : F.coeff m = 1 := hdegree ▸ hfm.coeff_natDegree
  have hex : ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ (F.coeff j ≠ 0 ∨ G.coeff j ≠ 0) :=
    ⟨m, by omega, le_rfl, Or.inl (htop ▸ one_ne_zero)⟩
  let ν := Nat.find hex
  obtain ⟨hν, hνm, hνc⟩ : 0 < ν ∧ ν ≤ m ∧ (F.coeff ν ≠ 0 ∨ G.coeff ν ≠ 0) := Nat.find_spec hex
  have hνn : n ≤ ν := by
    by_contra! hh
    obtain ⟨hf, hg⟩ := hsmall ν hν hh
    exact hνc.elim (fun h => h hf) (fun h => h hg)
  refine ⟨hd, hf0, hg0, ν, le_trans hn hνn, hνm, ?_, hνc⟩
  intro j hj hjν
  have hmin := Nat.find_min hex hjν
  exact ⟨by by_contra h; exact hmin ⟨hj, by omega, Or.inl h⟩,
    by by_contra h; exact hmin ⟨hj, by omega, Or.inr h⟩⟩

end

open Polynomial

private theorem fpLowProductCoeff {K : Type*} [Semiring K] (P Q : K[X]) {j : ℕ}
    (hz : ∀ i : ℕ, 0 < i → i ≤ j → P.coeff i = 0) :
    (P * Q).coeff j = P.coeff 0 * Q.coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b),
    Finset.sum_eq_single 0]
  · rw [Nat.sub_zero]
  · intro i hi hi₀
    rw [hz i (Nat.pos_of_ne_zero hi₀) (by have := Finset.mem_range.mp hi; omega), zero_mul]
  · exact fun hn => (hn (Finset.mem_range.mpr (Nat.zero_lt_succ j))).elim

private theorem fpLowTermContradiction {K : Type*} [Field K] (F G : K[X]) (m C0 L : K) {ν : ℕ}
    (hν : 4 ≤ ν) (hm : m ≠ 0) (hC0 : C0 ≠ 0)
    (hν0 : (ν : K) ≠ 0) (hν1 : ((ν - 1 : ℕ) : K) ≠ 0) (hν2 : ((ν - 2 : ℕ) : K) ≠ 0)
    (htwo : (2 : K) ≠ 0) (hFG0 : F.eval 0 * G.eval 0 ≠ 0)
    (hFlow : ∀ j : ℕ, 0 < j → j < ν → F.coeff j = 0)
    (hGlow : ∀ j : ℕ, 0 < j → j < ν → G.coeff j = 0)
    (htop : F.coeff ν ≠ 0 ∨ G.coeff ν ≠ 0)
    (hsecond : C m * (G * F.derivative.derivative + F * G.derivative.derivative) =
      C (2 * (m - 1)) * F.derivative * G.derivative)
    (hthird : C (m * C0) * (G * F.derivative.derivative.derivative -
      F * G.derivative.derivative.derivative) =
      C L * (G.derivative * F.derivative.derivative - F.derivative * G.derivative.derivative)) :
    False := by
  have coeffD (P : K[X]) (i : ℕ) :
      P.derivative.coeff i = P.coeff (i + 1) * ((i + 1 : ℕ) : K) := by
    rw [coeff_derivative, Nat.cast_add, Nat.cast_one]
  have d₂ (P : K[X]) : P.derivative.derivative.coeff (ν - 2) =
      P.coeff ν * (ν : K) * ((ν - 1 : ℕ) : K) := by
    rw [coeffD, coeffD, show ν - 2 + 1 + 1 = ν by omega, show ν - 2 + 1 = ν - 1 by omega]
  have d₃ (P : K[X]) : P.derivative.derivative.derivative.coeff (ν - 3) =
      P.coeff ν * (ν : K) * ((ν - 1 : ℕ) : K) * ((ν - 2 : ℕ) : K) := by
    rw [coeffD, coeffD, coeffD, show ν - 3 + 1 + 1 + 1 = ν by omega,
      show ν - 3 + 1 + 1 = ν - 1 by omega, show ν - 3 + 1 = ν - 2 by omega]
  have prodLow (P Q : K[X]) (h : ∀ i : ℕ, 0 < i → i < ν → P.coeff i = 0)
      {j : ℕ} (hj : j < ν) : (P * Q).coeff j = P.coeff 0 * Q.coeff j :=
    fpLowProductCoeff P Q (fun i hi hij => h i hi (hij.trans_lt hj))
  have derProdLow (P Q : K[X]) (h : ∀ i : ℕ, 0 < i → i < ν → P.coeff i = 0)
      {j : ℕ} (hj : j < ν - 1) : (P.derivative * Q).coeff j = 0 := by
    have van (i : ℕ) (hi : i ≤ j) : P.derivative.coeff i = 0 := by
      rw [coeffD, h (i + 1) (by omega) (by omega), zero_mul]
    rw [fpLowProductCoeff _ _ (fun i _ hi => van i hi), van 0 (Nat.zero_le j), zero_mul]
  have e₂ := congrArg (fun P : K[X] => P.coeff (ν - 2)) hsecond
  simp only [mul_assoc, coeff_C_mul, coeff_add] at e₂
  rw [prodLow G _ hGlow (by omega), prodLow F _ hFlow (by omega),
    d₂, d₂, derProdLow F _ hFlow (by omega), mul_zero] at e₂
  have e₃ := congrArg (fun P : K[X] => P.coeff (ν - 3)) hthird
  simp only [coeff_C_mul, coeff_sub] at e₃
  rw [prodLow G _ hGlow (by omega), prodLow F _ hFlow (by omega),
    d₃, d₃, derProdLow G _ hGlow (by omega), derProdLow F _ hFlow (by omega),
    sub_self, mul_zero] at e₃
  let x := G.coeff 0 * F.coeff ν
  let y := F.coeff 0 * G.coeff ν
  have hplus : x + y = 0 := by
    have hh : (m * (ν : K) * ((ν - 1 : ℕ) : K)) * (x + y) = 0 := by
      calc
        _ = m * (G.coeff 0 * (F.coeff ν * (ν : K) * ((ν - 1 : ℕ) : K)) +
            F.coeff 0 * (G.coeff ν * (ν : K) * ((ν - 1 : ℕ) : K))) := by dsimp [x, y]; ring
        _ = 0 := by simpa only [mul_zero] using e₂
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero hm hν0) hν1)
  have hminus : x - y = 0 := by
    have hh : (m * C0 * (ν : K) * ((ν - 1 : ℕ) : K) * ((ν - 2 : ℕ) : K)) * (x - y) = 0 := by
      calc
        _ = (m * C0) * (G.coeff 0 * (F.coeff ν * (ν : K) * ((ν - 1 : ℕ) : K) * ((ν - 2 : ℕ) : K)) -
            F.coeff 0 * (G.coeff ν * (ν : K) * ((ν - 1 : ℕ) : K) * ((ν - 2 : ℕ) : K))) := by
          dsimp [x, y]; ring
        _ = 0 := e₃
    exact (mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hC0) hν0) hν1) hν2)
  have hxy : x = y := sub_eq_zero.mp hminus
  have h2x : (2 : K) * x = 0 := by simpa only [two_mul, ← hxy] using hplus
  have hx : x = 0 := (mul_eq_zero.mp h2x).resolve_left htwo
  have hy : y = 0 := hxy ▸ hx
  have hfg : F.coeff 0 * G.coeff 0 ≠ 0 := by simpa only [coeff_zero_eq_eval_zero] using hFG0
  rcases htop with hF | hG
  · exact hF ((mul_eq_zero.mp hx).resolve_left (right_ne_zero_of_mul hfg))
  · exact hG ((mul_eq_zero.mp hy).resolve_left (left_ne_zero_of_mul hfg))

namespace FpDecomposition

open Polynomial

variable {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}

private theorem endgame (q : FpDecomposition H A B) (hm : 3 ≤ A.card) {n : ℕ}
    (hn : 4 ≤ n) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ A.card → ¬ n ∣ j →
      (fpMirrorF B).coeff (A.card - j) = 0 ∧ (fpPartialG A).coeff (A.card - j) = 0) :
    False := by
  have hzero : 0 ∉ (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2) := by
    rw [← q.sum]
    exact fun h => (q.unit 0 h).ne_zero rfl
  obtain ⟨_, hf₀, hg₀, ν, hν, hνm, hlow, htop⟩ :=
    fpSparseLowest A B A.card n rfl q.balanced.1.symm hm hn hzero hs
  obtain ⟨r, hr, hp⟩ := q.phi_form
  have cast_ne (j : ℕ) (hj : 0 < j) (hjm : j ≤ A.card) : (j : ZMod p) ≠ 0 :=
    fpPhiCast_ne hj (hjm.trans_lt q.size_lt)
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using cast_ne 2 (by decide) (by omega)
  have hFG : (fpMirrorF B).eval 0 * (fpPartialG A).eval 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using mul_ne_zero hf₀ hg₀
  exact fpLowTermContradiction (fpMirrorF B) (fpPartialG A) (A.card : ZMod p)
    (fpPhiC (A.card : ZMod p)) _ hν (cast_ne _ (by omega) le_rfl)
    (fpPhiC_ne hp hr (hν.trans hνm)) (cast_ne ν (by omega) hνm)
    (cast_ne (ν - 1) (by omega) (by omega)) (cast_ne (ν - 2) (by omega) (by omega))
    htwo hFG (fun j hj hjν => (hlow j hj hjν).1) (fun j hj hjν => (hlow j hj hjν).2)
    htop q.second (q.third hm)

end FpDecomposition

namespace FpDecomposition

private theorem noLarge {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}
    (q : FpDecomposition H A B) (hm : 3 ≤ A.card) (hcenter : ∑ a ∈ A, a = 0) : False := by
  obtain ⟨r,hr,hp⟩ := q.phi_form
  have hsize : 2 * A.card ^ 2 + 1 ≤ p :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) 1).trans hp.ge
  obtain ⟨hFm, hGm, hF, hG⟩ := fpRootShape A B
  obtain ⟨n, hn, hsupport⟩ := q.sparse hm hcenter (by
    intro n k hn hk hkm hcase hlow ht
    obtain ⟨hf,hg,hFk,hGk⟩ := q.supportLead hn (by omega) hkm hcase hlow
    exact fpPhiCoefficient _ _ _ hFm hGm (hF.trans q.balanced.1.symm) hG hm hk hkm
      hsize hcase ht hf hg hFk hGk q.second (q.third hm))
  exact q.endgame hm hn hsupport

end FpDecomposition

theorem Conjectures.Goldbach.R32FpMultSubgroupNotSumset : (by
    classical
    exact ∀ (p : ℕ) [NeZero p], p.Prime →
      ∀ (H : Finset (ZMod p)), (∀ x ∈ H, IsUnit x) → (1 : ZMod p) ∈ H →
        (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) → (∀ x ∈ H, x⁻¹ ∈ H) →
        H ≠ (Finset.univ.filter (fun x : ZMod p => IsUnit x)) →
        ∀ (A B : Finset (ZMod p)),
          H = ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)) →
          A.card = 1 ∨ B.card = 1 ∨ (A.card = 2 ∧ B.card = 2 ∧ H.card = 4)) := by
  classical
  intro p _ hp H hunit hOne hMul hInv hProper A B hSum
  let _ : Fact p.Prime := ⟨hp⟩
  rcases FpSumsetInput.summandCases hOne hSum with hA | hB | ⟨hA, hB⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · refine Or.inr (Or.inr ?_)
    let q : FpDecomposition H A B := ⟨hunit, hOne, hMul, hInv, hProper, hSum, hA, hB⟩
    obtain ⟨hab, hcard⟩ := q.balanced
    have hA2 : A.card = 2 := by
      by_contra hlarge
      have hm : 3 ≤ A.card := by omega
      obtain ⟨_, hinj, _, _⟩ := fpHansonPetridis H A B q.unit q.one q.mul q.inv q.proper
        q.sum q.twoA q.twoB
      let g := FpSumsetInput.groupFacts hp H q.unit q.one q.mul q.inv q.proper
      have hbound := g.twice_card_le
      have hle := fpSummandCardLe A B H (Finset.card_pos.mp (by omega)) q.sum
      have ha := fpCastNonzero (p := p) A.card (by omega) (by omega)
      have hz : ∑ x ∈ H, x = 0 := by
        simpa only [pow_one] using g.sum_pow_eq_zero (j := 1) (by omega) (by omega)
      obtain ⟨hU, hV, hnew, _, hcent, _⟩ := fpCenter A B H q.sum hinj ha hz
      let q' : FpDecomposition H _ _ := ⟨q.unit, q.one, q.mul, q.inv, q.proper, hnew,
        q.twoA.trans hU.ge, q.twoB.trans hV.ge⟩
      exact q'.noLarge (hm.trans hU.ge) hcent
    refine ⟨hA2, hab.symm.trans hA2, ?_⟩
    rw [hcard, hA2]
    decide
