import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Low

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.LowPairs.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues
namespace Channel
variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem low_clean (hL : 1 ≤ L) (m n : ℝ) :
    L * exp (threshold L) *
      (exp (threshold L) * (L * exp n * (exp (threshold L) * (exp m * loss L 4000000)))) ≤
      exp m * exp n * loss L 1799 := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ha : L * exp (threshold L) *
      (exp (threshold L) * (L * exp (threshold L) * loss L 4000000)) = loss L 999998 := by
    unfold threshold loss
    conv_lhs => rw [← exp_log hp]
    simp only [log_exp,← exp_add]
    congr 1; push_cast;ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_anti hL (by decide : 1799 ≤ 999998))
    (mul_pos (exp_pos m) (exp_pos n)).le)
  rw [← ha]
  exact le_of_eq (by ring)

theorem low_all (h : Channel F D r) (ha : LowReady D L) (hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m)
    (hs : ∀ s ∈ U, s ⊆ band B L) (hn : ∀ s ∈ U, s.Nonempty)
    (hh : ∀ s ∈ U, ell (md s) ≤ threshold L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1799 := by
  have hL : 1 ≤ L := by linarith [ha.1]
  have hp (s) (he : s ∈ U) := (primes_band B L).sub (hs s he)
  have hu : (U.card:ℝ) ≤ L * exp (threshold L) := by
    refine le_trans ?_ (ha.2.2.2 _ (exp_pos _).le)
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn md (fun s he => (mem_ball (exp_pos _).le).mpr
        ⟨(hp s he).nz,(ell_le (hp s he).nz).mp (hh s he)⟩)
      (fun s he t he' => md_inj (hp s he) (hp t he'))
  have hjc : (T.card:ℝ) ≤ L * exp n := by
    refine le_trans ?_ (ha.2.2.2 _ (exp_pos _).le)
    exact Nat.cast_le.mpr (card_le_card (fun j he => (mem_ball (exp_pos _).le).mpr
      ⟨(hj j he).1,ht j he⟩))
  have hp₁ (s) (he : s ∈ U) : toll s ≤ exp (threshold L) := by
    have he' (p) (h : p ∈ s) : 100000 ≤ ell p :=
      hB.1.trans (mem_band.mp (hs s he h)).2.1.le
    exact (toll_le (hp s he) he').trans (exp_le_exp.mpr
      (by linarith [ell_nonneg (hp s he).nz,hh s he]))
  let cost := exp (threshold L) * (exp m * loss L 4000000)
  have hc₀ : 0 ≤ cost := mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (loss_pos _ _).le)
  have h₁ (s) (he : s ∈ U) :
      toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)| ≤
        exp (threshold L) * (L * exp n * cost) := by
    rw [decomposed]
    refine mul_le_mul (hp₁ s he) ?_ (abs_nonneg _) (exp_pos _).le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₂ := sum_le_sum (s:=T) (fun j he' =>
      tiny h ha hb hc hz (hj j he') hm (hs s he) (hn s he) (hh s he))
    rw [sum_const,nsmul_eq_mul] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hjc hc₀)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hu (by have := zero_lt_one.trans_le hL; positivity)).trans
    (low_clean hL m n)

end Channel
end Disc47
