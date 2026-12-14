import Conjectures.Goldbach.Anon03Single.AsAtypicalPools
import Conjectures.Goldbach.Anon03Single.AsAtypicalError
import Conjectures.Goldbach.Anon03Single.AsAtypicalBrun
import Conjectures.Goldbach.Anon03Single.AsMertens

/-!
SPDX-License-Identifier: Apache-2.0

The covering argument follows Goldbach-Proofs contributors,
ChowlaReflectedExceptionalPairs. We count a single residue class in
an arbitrary interval and sieve only the unreflected variable.
-/

noncomputable section
namespace ASingle
open Finset Filter ChowlaPoolTypeI
open scoped Classical

namespace Atypical

private def missed (ε : ℝ) (H a T q b : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ico a (a+T)).filter fun n => n % q = b % q ∧ ∀ p ∈ remaining ε H S, ¬ p ∣ n

private theorem cover (ε : ℝ) (H k a T q b : ℕ) :
    (Ico a (a+T)).filter (fun n => n % q = b % q ∧ ¬ Typical ε H k n) ⊆
      (options ε H k).biUnion (missed ε H a T q b) := by
  intro n hn
  obtain ⟨hint, hmod, hnt⟩ := mem_filter.mp hn
  let S := (range (poolB ε H)).filter fun j => hitH ε H j n
  have hS : S ∈ options ε H k :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), Nat.lt_of_not_ge hnt⟩
  refine mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨hint, hmod, ?_⟩⟩
  intro p hp hdiv
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
  obtain ⟨hjB, hjS⟩ := mem_sdiff.mp hj
  exact hjS (mem_filter.mpr ⟨hjB, (hitH_iff_exists_poolH ε H j n).mpr ⟨p, hpj, hdiv⟩⟩)

private theorem single_cost {L ε Λ A E : ℝ}
    (hl : 1 ≤ L) (he : 0 < ε) (hA : 0 ≤ A)
    (hlo : (1/2 - 3*ε/8) * Real.log L ≤ Λ) (herr : E ≤ A / L) :
    2 * A * Real.exp (-Λ) + E ≤ 3 * A * L ^ (-(1/2:ℝ)+3*ε/8) := by
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hexp : Real.exp (-Λ) ≤ L ^ (-(1/2:ℝ)+3*ε/8) := by
    rw [Real.rpow_def_of_pos hl']
    exact Real.exp_le_exp.mpr (by linarith only [hlo])
  have hinv : L⁻¹ ≤ L ^ (-(1/2:ℝ)+3*ε/8) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith only [he])
  rw [div_eq_mul_inv] at herr
  linarith only [mul_le_mul_of_nonneg_left hexp hA, mul_le_mul_of_nonneg_left hinv hA, herr]

private theorem aggregate {ε : ℝ} {H k a T q b : ℕ} (hl : 1 ≤ Real.log H)
    (hopt : 3 * ((options ε H k).card:ℝ) ≤ Real.log H ^ (ε/8))
    (hbound : ∀ S ∈ options ε H k, ((missed ε H a T q b S).card:ℝ) ≤
      3 * ((T:ℝ)/q) * (Real.log H) ^ (-(1/2:ℝ)+3*ε/8)) :
    (((Ico a (a+T)).filter fun n => n % q = b % q ∧ ¬ Typical ε H k n).card:ℝ)
      ≤ (T:ℝ)/q * (Real.log H)^(-(1/2:ℝ)+ε/2) := by
  have hsum := (card_le_card (cover ε H k a T q b)).trans card_biUnion_le
  refine (Nat.cast_le (α := ℝ) |>.mpr hsum).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hl' : 0 < Real.log H := zero_lt_one.trans_le hl
  calc
    _ = (T:ℝ)/q * (3 * ((options ε H k).card:ℝ)) * (Real.log H)^(-(1/2:ℝ)+3*ε/8) := by ring
    _ ≤ (T:ℝ)/q * (Real.log H)^(ε/8) * (Real.log H)^(-(1/2:ℝ)+3*ε/8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hopt (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hl', show ε/8 + (-(1/2:ℝ)+3*ε/8) = -(1/2:ℝ)+ε/2 by ring]

end Atypical
open Atypical

theorem atypical {ε B D : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hD : 0 < D) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ a T q b : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B →
      (H:ℝ)/(Real.log H)^D ≤ T → a + T ≤ H →
      (((Ico a (a+T)).filter fun n => n % q = b % q ∧ ¬ Typical ε H k n).card:ℝ)
        ≤ (T:ℝ)/q*(Real.log H)^(-(1/2:ℝ)+ε/2) := by
  have hm := mertens_sharp he he1 (show 0 < ε/16 by positivity)
  filter_upwards [pool_bounds (B := B) he he1 k hm, ap_error he he1 hB hD]
    with H hp herr a T q b hq hq' hT _
  obtain ⟨hl, hopt, hP⟩ := hp
  refine aggregate hl hopt ?_
  intro S hS
  obtain ⟨hpr, hc, hlo, hhi⟩ := hP q hq hq' S hS
  let r := ⌈10 * Real.log (Real.log H)⌉₊
  have hll := Real.log_nonneg hl
  have hr : 10 * Real.log (Real.log H) ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) ≤ 10 * Real.log (Real.log H) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hll)).le
  have hu : 5 * (∑ p ∈ remaining ε H S, (1:ℝ)/p) ≤ (2 * r:ℝ) := by
    linarith only [hr, hhi, hll]
  have hbrun := brun_pure_sieve hq a T b r (remaining ε H S) hpr hu
  exact hbrun.trans (single_cost hl he (by positivity) hlo (herr q T r _ hq hq' hT hr' hc))

end ASingle
end
