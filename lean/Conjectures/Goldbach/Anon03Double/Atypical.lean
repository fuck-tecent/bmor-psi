import Conjectures.Goldbach.Anon03Single.AsAtypicalPools
import Conjectures.Goldbach.Anon03Double.Brun
import Conjectures.Goldbach.Anon03Single.AsMertens

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Anon03Single.AsAtypical by the Goldbach-Proofs contributors.
We remove the union of the hit sets and sieve both translates at once.
-/

noncomputable section
namespace ADouble
open ASingle ASingle.Atypical
open Finset Filter ChowlaPoolTypeI
open scoped Classical

namespace Atypical

private def missed (ε : ℝ) (H a T q b h : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ico a (a+T)).filter fun n => n % q = b % q ∧ ∀ p ∈ remaining ε H S, ¬ (p ∣ n ∨ p ∣ n+h)

private theorem cover (ε : ℝ) (H k k' a T q b h : ℕ) :
    (Ico a (a+T)).filter (fun n => n % q = b % q ∧ ¬ Typical ε H k n ∧ ¬ Typical ε H k' (n+h)) ⊆
      (options ε H (k+k')).biUnion (missed ε H a T q b h) := by
  intro n hn
  obtain ⟨hint, hmod, hn₁, hn₂⟩ := mem_filter.mp hn
  let hits := fun t => (range (poolB ε H)).filter fun j => hitH ε H j t
  let S := hits n ∪ hits (n+h)
  have h₁ : (hits n).card < 3*k := Nat.lt_of_not_ge hn₁
  have h₂ : (hits (n+h)).card < 3*k' := Nat.lt_of_not_ge hn₂
  have hS : S ∈ options ε H (k+k') := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), ?_⟩
    exact (card_union_le _ _).trans_lt (by omega)
  refine mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨hint, hmod, ?_⟩⟩
  intro p hp hdiv
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
  obtain ⟨hjB, hjS⟩ := mem_sdiff.mp hj
  apply hjS
  rcases hdiv with hd | hd
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hjB,
      (hitH_iff_exists_poolH ε H j n).mpr ⟨p, hpj, hd⟩⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hjB,
      (hitH_iff_exists_poolH ε H j (n+h)).mpr ⟨p, hpj, hd⟩⟩))

private theorem double_cost {L ε Λ A E : ℝ}
    (hl : 1 ≤ L) (he : 0 < ε) (hA : 0 ≤ A)
    (hlo : (1 - 3*ε/4) * Real.log L ≤ Λ) (herr : E ≤ A / L) :
    2 * A * Real.exp (-Λ) + E ≤ 3 * A * L ^ (-(1:ℝ)+3*ε/4) := by
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hexp : Real.exp (-Λ) ≤ L ^ (-(1:ℝ)+3*ε/4) := by
    rw [Real.rpow_def_of_pos hl']
    exact Real.exp_le_exp.mpr (by linarith only [hlo])
  have hinv : L⁻¹ ≤ L ^ (-(1:ℝ)+3*ε/4) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith only [he])
  rw [div_eq_mul_inv] at herr
  linarith only [mul_le_mul_of_nonneg_left hexp hA, mul_le_mul_of_nonneg_left hinv hA, herr]

private theorem aggregate {ε : ℝ} {H k k' a T q b h : ℕ} (hl : 1 ≤ Real.log H)
    (hopt : 3 * ((options ε H (k+k')).card:ℝ) ≤ Real.log H ^ (ε/8))
    (hbound : ∀ S ∈ options ε H (k+k'), ((missed ε H a T q b h S).card:ℝ) ≤
      3 * ((T:ℝ)/q) * (Real.log H) ^ (-(1:ℝ)+3*ε/4)) :
    (((Ico a (a+T)).filter fun n => n % q = b % q ∧ ¬ Typical ε H k n ∧ ¬ Typical ε H k' (n+h)).card:ℝ)
      ≤ (T:ℝ)/q * (Real.log H)^(-(1:ℝ)+7*ε/8) := by
  have hsum := (card_le_card (cover ε H k k' a T q b h)).trans card_biUnion_le
  refine (Nat.cast_le (α := ℝ) |>.mpr hsum).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hl' : 0 < Real.log H := zero_lt_one.trans_le hl
  calc
    _ = (T:ℝ)/q * (3 * ((options ε H (k+k')).card:ℝ)) * (Real.log H)^(-(1:ℝ)+3*ε/4) := by ring
    _ ≤ (T:ℝ)/q * (Real.log H)^(ε/8) * (Real.log H)^(-(1:ℝ)+3*ε/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hopt (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hl', show ε/8 + (-(1:ℝ)+3*ε/4) = -(1:ℝ)+7*ε/8 by ring]

end Atypical
open Atypical

theorem atypical {ε B D : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hD : 0 < D) (k k' : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ a T q b h : ℕ, 1 ≤ h → (h:ℝ) ≤ (Real.log H)^B → 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B →
      (H:ℝ)/(Real.log H)^D ≤ T → a + T ≤ H →
      (((Ico a (a+T)).filter fun n => n % q = b % q ∧ ¬ Typical ε H k n ∧ ¬ Typical ε H k' (n+h)).card:ℝ)
        ≤ (T:ℝ)/q*(Real.log H)^(-(1:ℝ)+7*ε/8) := by
  have hm := mertens_sharp he he1 (show 0 < ε/16 by positivity)
  filter_upwards [pool_bounds (B := B) he he1 (k+k') hm, ap_error he he1 hB hD]
    with H hp herr a T q b h hh hh' hq hq' hT _
  obtain ⟨hl, hopt, hP⟩ := hp
  refine aggregate hl hopt ?_
  intro S hS
  obtain ⟨hpr, hc, hlo, hhi⟩ := hP q hq hq' S hS
  let r := ⌈20 * Real.log (Real.log H)⌉₊
  have hll := Real.log_nonneg hl
  have hr : 20 * Real.log (Real.log H) ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) ≤ 20 * Real.log (Real.log H) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hll)).le
  have h2 : (∑ p ∈ remaining ε H S, (2:ℝ)/p) = 2 * ∑ p ∈ remaining ε H S, (1:ℝ)/p := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => by rw [← mul_div_assoc, mul_one]
  have hu : 5 * (∑ p ∈ remaining ε H S, (2:ℝ)/p) ≤ (2 * r:ℝ) := by
    linarith only [hr, hhi, hll, h2]
  have hlower : (1 - 3*ε/4) * Real.log (Real.log H) ≤ ∑ p ∈ remaining ε H S, (2:ℝ)/p := by
    linarith only [hlo,h2]
  have hbrun := brun_pure_sieve hq a T b r h (remaining ε H S) (fun p hp =>
    ⟨(hpr p hp).1, (hpr p hp).2, (hpr p hp).1.coprime_iff_not_dvd.mp
      ((hP h hh hh' S hS).1 p hp).2.symm⟩) hu
  exact hbrun.trans (double_cost hl he (by positivity) hlower (herr q T r _ hq hq' hT hr' hc))

end ADouble
end
