import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuOuterShift
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuOuterEst
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuGcd
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuAtypical
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTypical

/-!
SPDX-License-Identifier: Apache-2.0
The divisor split follows the Goldbach-Proofs contributors in
KcRadicalChowlaLiouville, adapted from a reflected sum to a moving shift.
The pool is chosen at a common ambient multiple H of the shift.
-/

open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace CU

theorem outer :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ h : ℕ, 1 ≤ h → h ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
        (ArithmeticFunction.liouville (n + h) : ℝ)| ≤ ε * (N : ℝ) := by
  intro ε hε
  let δ := ε / 12
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, _, H₀, _, ht⟩ := typical (1/2) (by norm_num) (by norm_num) 1 (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((eventually_ge_atTop H₀).and (atypical k δ hδ)).and (Outer.divisor_est δ hδ))
  refine ⟨N₀, ?_⟩
  intro N hN D hD hu
  obtain ⟨H,hTH,hHN,hDH⟩ := Outer.enlarge hD hu
  obtain ⟨⟨hH,hbad⟩,hsum⟩ := hN₀ H (by omega)
  let P := fun n : ℕ => 3 * k ≤ ((range (poolB (1/2) H)).filter
    (fun j => hitH (1/2) H j n)).card
  let Q := fun n : ℕ => false = true → ¬ P n
  let L := Real.log (H : ℝ)
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) P]
  have atyp :
      |∑ n ∈ (Icc 1 N).filter (fun n => ¬ P n),
        (liouville n : ℝ) * (liouville (n + D) : ℝ)| ≤ δ * H := by
    refine (Outer.abs_product_sum _ (fun n => n) (fun n => n + D)).trans ?_
    refine le_trans ?_ hbad
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (fun n hn => mem_Ioo.mpr (by obtain ⟨_,_⟩ := mem_Icc.mp hn; omega))))
  have main :
      |∑ n ∈ (Icc 1 N).filter P,
        (liouville n : ℝ) * (liouville (n + D) : ℝ)| ≤ δ * H + δ * H := by
    have hP : ∀ g, g ∣ D → ∀ v, P (g * v) ↔ P v := fun g hg v =>
      ChowlaLiouvilleTop.typ_mul_of_dvd_H (dvd_trans hg hDH) v
    have hQ : ∀ g, g ∣ D → ∀ v, Q (g * v) ↔ Q v := fun g hg v =>
      imp_congr_right fun _ => not_congr (hP g hg v)
    rw [Outer.shift N D P, gcd_split_liouville_sum D (N+D) hD P Q hP hQ]
    refine hsum D hDH _ ?_ ?_
    · intro g hg
      refine (Outer.abs_product_sum _ (fun n => n) (fun n => n - D/g)).trans ?_
      refine Nat.cast_le.mpr ((card_filter_le _ _).trans ?_)
      simp only [Nat.card_Ioo, Nat.sub_zero, Nat.add_sub_cancel]
      exact (Nat.le_succ _).trans (Outer.scaled hTH hDH hg)
    · intro g hg hcut
      have hgD := (Nat.mem_divisors.mp hg).1
      have hg0 := Nat.pos_of_mem_divisors hg
      have hdvd : D / g ∣ H := dvd_trans (Nat.div_dvd_of_dvd hgD) hDH
      have h1 : 1 ≤ D / g := Nat.div_pos (Nat.le_of_dvd hD hgD) hg0
      have h2 : D / g ≤ (N+D) / g + 1 :=
        (Nat.div_le_div_right (Nat.le_add_left D N)).trans (Nat.le_succ _)
      have h3 := Outer.scaled hTH hDH hg
      have h4 := Outer.lower (show H ≤ 4 * (N + D) by omega) hg0 hcut
      have htyp := ht H hH ((N+D) / g + 1) (D / g) hdvd h1 h2
        (h3.trans (Nat.div_le_self H g)) h4 false
      rw [show max (1:ℝ) 10 + 4 = ((14:ℕ):ℝ) by norm_num, Real.rpow_natCast] at htyp
      exact htyp.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h3) (by norm_num)) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add main atyp).trans ?_)
  calc δ * H + δ * H + δ * H = ε / 4 * H := by unfold δ; ring
    _ ≤ ε / 4 * (4 * (N:ℝ)) := by gcongr; exact_mod_cast hHN
    _ = ε * N := by ring

end CU
