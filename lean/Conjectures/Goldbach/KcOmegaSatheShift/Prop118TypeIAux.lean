import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TypeIRed

/-!
# Auxiliary facts for the shifted per-`m` Type I formula

Congruences `k ∣ vOf b m q`, counting in residue classes, `φ(d) ≥ d/2` for rough `d`,
and the interval shape of `Qset lam η b x m`.
-/

namespace KcSatheShift

noncomputable section

open Finset
open scoped BigOperators Classical

/-- The residue class of `q` for the congruence `k ∣ m * q + b`. -/
def residShift (b : ℤ) (m k : ℕ) : ℕ := ((-(b : ZMod k) * (m : ZMod k)⁻¹ : ZMod k)).val

lemma dvd_vOf_iff_mod (b : ℤ) (m k q : ℕ) (hk : 1 ≤ k) (hmk : Nat.Coprime m k)
    (hpos : 0 ≤ (m * q : ℤ) + b) :
    k ∣ vOf b m q ↔ Nat.mod q k = Nat.mod (residShift b m k) k := by
  haveI : NeZero k := ⟨by omega⟩
  show _ ↔ q % k = residShift b m k % k
  have hdvd_iff : k ∣ vOf b m q ↔ (k : ℤ) ∣ (m * q : ℤ) + b := by
    rw [← Int.natCast_dvd_natCast, vOf_cast_int hpos]
  rw [hdvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff',
    residShift, ZMod.natCast_zmod_val]
  push_cast
  have hinv : (m : ZMod k) * (m : ZMod k)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m hmk
  constructor
  · intro h
    have h1 : (m : ZMod k) * (q : ZMod k) = -(b : ZMod k) := eq_neg_of_add_eq_zero_left h
    calc (q : ZMod k) = (m : ZMod k) * (q : ZMod k) * (m : ZMod k)⁻¹ := by
          rw [mul_comm (m : ZMod k) (q : ZMod k), mul_assoc, hinv, mul_one]
      _ = -(b : ZMod k) * (m : ZMod k)⁻¹ := by rw [h1]
  · intro h
    rw [h]
    calc (m : ZMod k) * (-(b : ZMod k) * (m : ZMod k)⁻¹) + (b : ZMod k)
        = -(b : ZMod k) * ((m : ZMod k) * (m : ZMod k)⁻¹) + (b : ZMod k) := by ring
      _ = 0 := by rw [hinv]; ring

lemma residShift_coprime (b : ℤ) (m k : ℕ) (hk : 1 ≤ k) (hmk : Nat.Coprime m k)
    (hbk : Nat.Coprime (Int.natAbs b) k) :
    Nat.Coprime (residShift b m k) k := by
  haveI : NeZero k := ⟨by omega⟩
  set ub : (ZMod k)ˣ :=
    if 0 ≤ b then -(ZMod.unitOfCoprime (Int.natAbs b) hbk) else ZMod.unitOfCoprime (Int.natAbs b) hbk
  set u : (ZMod k)ˣ := ub * (ZMod.unitOfCoprime m hmk)⁻¹
  have hub : (ub : ZMod k) = -(b : ZMod k) := by
    dsimp only [ub]
    split_ifs with hb0
    · rw [Units.val_neg, ZMod.coe_unitOfCoprime]
      have h1 : ((Int.natAbs b : ℕ) : ℤ) = b := Int.natAbs_of_nonneg hb0
      have h2 : ((Int.natAbs b : ℕ) : ZMod k) = (b : ZMod k) := by
        rw [← Int.cast_natCast, h1]
      rw [h2]
    · rw [ZMod.coe_unitOfCoprime]
      have h1 : ((Int.natAbs b : ℕ) : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : ((Int.natAbs b : ℕ) : ZMod k) = -(b : ZMod k) := by
        rw [← Int.cast_natCast, h1, Int.cast_neg]
      exact h2
  have h : (-(b : ZMod k) * (m : ZMod k)⁻¹) = (u : ZMod k) := by
    rw [Units.val_mul, ← ZMod.inv_coe_unit, hub, ZMod.coe_unitOfCoprime]
  unfold residShift
  rw [h]
  exact ZMod.val_coe_unit_coprime u

lemma card_mod_le (Y k r : ℕ) (hk : 1 ≤ k) :
    (((Finset.Ioc 0 Y).filter (fun q => Nat.mod q k = r)).card : ℝ) ≤ (Y : ℝ) / k + 1 := by
  have h1 : ((Finset.Ioc 0 Y).filter (fun q => Nat.mod q k = r)).card ≤
      (Finset.range (Y / k + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => q / k)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hq
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hq.1.2)
    · intro q hq q' hq' hqq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      simp only at hqq
      have e1 := Nat.div_add_mod q k
      have e2 := Nat.div_add_mod q' k
      have h3 : q % k = q' % k := by
        have a : q % k = r := hq.2
        have c : q' % k = r := hq'.2
        omega
      rw [← e1, ← e2, hqq, h3]
  rw [Finset.card_range] at h1
  have h2 : ((Y / k : ℕ) : ℝ) ≤ (Y : ℝ) / k := Nat.cast_div_le
  calc (((Finset.Ioc 0 Y).filter (fun q => Nat.mod q k = r)).card : ℝ) ≤ ((Y / k + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := by push_cast; linarith

lemma two_pow_card_le (d : ℕ) (hd : d ≠ 0) : 2 ^ d.primeFactors.card ≤ d := by
  calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp; exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)

lemma card_primeFactors_le_log (d : ℕ) (hd : d ≠ 0) :
    (d.primeFactors.card : ℝ) ≤ 2 * Real.log (d : ℝ) := by
  have h := two_pow_card_le d hd
  have h1 : ((2 : ℝ)) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast h
  have h2 : (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (d : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h0 : (0 : ℝ) ≤ d.primeFactors.card := Nat.cast_nonneg _
  nlinarith

lemma one_sub_sum_le_prod (S : Finset ℕ) (a : ℕ → ℝ) (h : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1) :
    1 - ∑ p ∈ S, a p ≤ ∏ p ∈ S, (1 - a p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    rw [Finset.sum_insert hc, Finset.prod_insert hc]
    have hS : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1 := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS
    obtain ⟨h0, h1⟩ := h c (Finset.mem_insert_self c S)
    have hP0 : 0 ≤ ∏ p ∈ S, (1 - a p) := Finset.prod_nonneg (fun p hp => by linarith [(hS p hp).2])
    have hsum0 : 0 ≤ ∑ p ∈ S, a p := Finset.sum_nonneg (fun p hp => (hS p hp).1)
    nlinarith [mul_le_mul_of_nonneg_left ih' (show (0 : ℝ) ≤ 1 - a c by linarith), mul_nonneg h0 hsum0]

lemma le_two_mul_totient (z : ℝ) (hz : 0 < z) (d : ℕ) (hd : d ≠ 0)
    (hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)) (hω : (d.primeFactors.card : ℝ) ≤ z / 2) :
    (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) := by
  have hid := Nat.totient_mul_prod_primeFactors d
  have hpos : ∀ p ∈ d.primeFactors, (0 : ℝ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hcast : (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hid
    push_cast at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hPpos : 0 < ∏ p ∈ d.primeFactors, (p : ℝ) := Finset.prod_pos hpos
  have hratio : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) =
      (∏ p ∈ d.primeFactors, (p : ℝ)) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp; field_simp [(hpos p hp).ne']
  have hφ : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [hratio] at hcast
    exact mul_right_cancel₀ hPpos.ne' (by rw [hcast]; ring :
      (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      ((d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * ∏ p ∈ d.primeFactors, (p : ℝ))
  have hsum : ∑ p ∈ d.primeFactors, (1 / (p : ℝ)) ≤ (d.primeFactors.card : ℝ) / z := by
    calc ∑ p ∈ d.primeFactors, (1 / (p : ℝ)) ≤ ∑ _p ∈ d.primeFactors, (1 / z) := by
          apply Finset.sum_le_sum
          intro p hp
          exact one_div_le_one_div_of_le hz (hr p hp).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hprod := one_sub_sum_le_prod d.primeFactors (fun p => 1 / (p : ℝ)) (by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩)
  have hhalf : (1 : ℝ) / 2 ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    have : (d.primeFactors.card : ℝ) / z ≤ 1 / 2 := by
      rw [div_le_iff₀ hz]; linarith
    linarith
  rw [hφ]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- `Qset` is the set of primes of an interval `(Y1, Y2]`. -/
lemma Qset_interval (lam η : ℝ) (hlam : 0 < lam) (b : ℤ) (x m : ℕ)
    (hx : 1 ≤ x) (hb_le : Int.natAbs b ≤ x) :
    ∃ Y1 Y2 : ℕ, 1 ≤ Y1 ∧ Y2 ≤ x + Int.natAbs b ∧
      Qset lam η b x m = (Finset.Ioc Y1 Y2).filter Nat.Prime ∧
      ∀ q, Y1 < q → q ≤ Y2 →
        η * (x : ℝ) ≤ ((m * q : ℕ) : ℝ) + (b : ℝ) ∧
        ((m * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ^ lam < (q : ℝ) := by
  set Lo : ℕ → Prop := fun q =>
    (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus m ≤ q ∧ η * (x : ℝ) ≤ ((m * q : ℕ) : ℝ) + (b : ℝ)
  set Up : ℕ → Prop := fun q =>
    ((m * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧ q ≤ x + Int.natAbs b
  have hxl : (1 : ℝ) ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hx) hlam.le
  have hLo_mono : ∀ q q', q ≤ q' → Lo q → Lo q' := by
    intro q q' hqq ⟨h1, h2, h3⟩
    refine ⟨lt_of_lt_of_le h1 (by exact_mod_cast hqq), le_trans h2 hqq, le_trans h3 ?_⟩
    have hm : ((m * q : ℕ) : ℝ) ≤ ((m * q' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hqq
    linarith
  have hUp_anti : ∀ q q', q' ≤ q → Up q → Up q' := by
    intro q q' hqq ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, le_trans hqq h2⟩
    have hm : ((m * q' : ℕ) : ℝ) ≤ ((m * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m hqq
    linarith
  set SL := (Finset.range (x + Int.natAbs b + 1)).filter (fun q => ¬ Lo q)
  set SU := (Finset.range (x + Int.natAbs b + 1)).filter Up
  have h1L : 1 ∈ SL := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h => ?_⟩
    have := h.1; push_cast at this; linarith
  have h0U : 0 ∈ SU := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, Nat.zero_le _⟩
    simp only [mul_zero, Nat.cast_zero, zero_add]
    have h1 : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
      have hb1 : b ≤ ((Int.natAbs b : ℕ) : ℤ) := by omega
      have hb2 : (b : ℝ) ≤ (((Int.natAbs b : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr hb1
      simpa only [Int.cast_natCast] using hb2
    have h2 : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hb_le
    linarith
  refine ⟨SL.sup id, SU.sup id, Finset.le_sup (f := id) h1L, ?_, ?_, ?_⟩
  · apply Finset.sup_le
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Nat.lt_succ_iff.mp hq.1
  · obtain ⟨qL, hqL, hqLe⟩ := Finset.exists_mem_eq_sup SL ⟨1, h1L⟩ id
    obtain ⟨qU, hqU, hqUe⟩ := Finset.exists_mem_eq_sup SU ⟨0, h0U⟩ id
    ext q
    rw [Qset, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, hqLe, hqUe]
    simp only [id]
    constructor
    · rintro ⟨hqN, hp, hI1, hI2, hlq, hPq⟩
      refine ⟨⟨?_, ?_⟩, hp⟩
      · by_contra hle
        push Not at hle
        have hL : Lo q := ⟨hlq, hPq, hI1⟩
        exact (Finset.mem_filter.mp hqL).2 (hLo_mono q qL hle hL)
      · have hU : Up q := ⟨hI2, by omega⟩
        have : q ∈ SU := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hU⟩
        have := Finset.le_sup (f := id) this
        rw [hqUe] at this; exact this
    · rintro ⟨⟨hq1, hq2⟩, hp⟩
      have hU : Up q := hUp_anti qU q hq2 (Finset.mem_filter.mp hqU).2
      have hqN : q < x + Int.natAbs b + 1 := by have := hU.2; omega
      have hL : Lo q := by
        by_contra hnL
        have : q ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hnL⟩
        have := Finset.le_sup (f := id) this
        rw [hqLe] at this; simp only [id] at this; omega
      exact ⟨hqN, hp, hL.2.2, hU.1, hL.1, hL.2.1⟩
  · intro q hq1 hq2
    obtain ⟨qL, hqL, hqLe⟩ := Finset.exists_mem_eq_sup SL ⟨1, h1L⟩ id
    obtain ⟨qU, hqU, hqUe⟩ := Finset.exists_mem_eq_sup SU ⟨0, h0U⟩ id
    rw [hqUe] at hq2; rw [hqLe] at hq1
    simp only [id] at hq1 hq2
    have hU : Up q := hUp_anti qU q hq2 (Finset.mem_filter.mp hqU).2
    have hqN : q < x + Int.natAbs b + 1 := by have := hU.2; omega
    have hL : Lo q := by
      by_contra hnL
      have : q ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hnL⟩
      have := Finset.le_sup (f := id) this
      rw [hqLe] at this; simp only [id] at this; omega
    exact ⟨hL.2.2, hU.1, hL.1⟩

end

end KcSatheShift
