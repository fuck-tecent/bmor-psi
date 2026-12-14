import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Distribution
import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Size

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Distribution.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

def precision (L : ℝ) := exp (-L/200)

def Rough (L : ℝ) (I : Idl) : Prop :=
  I ≠ 0 ∧ ∀ p : Idl, Prime p → p ∣ I → L < ell p

variable {z : R} {B L : ℝ} {I J : Idl}

theorem coprime_test (hi : I ≠ 0)
    (hc : ∀ p : Idl, Prime p → p ∣ I → p ∣ J → False) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hn
  have h₁ := Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)
  have hnz := ne_zero_of_dvd_ne_zero hi h₁
  exact hc p ((Ideal.prime_iff_isPrime hnz).mpr hp.isPrime) h₁
    (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))

theorem Rough.coprime (hi : Rough L I) (hj : Prime J) (hw : ell J ≤ L) : IsCoprime I J := by
  refine coprime_test hi.1 ?_
  intro p hp hd he
  exact (hi.2 p hp hd).not_ge ((ell_mono he hj.ne_zero).trans hw)

theorem g_pos (hp : Prime I) : 0 < g I := mul_pos (by norm_num) (invN_pos hp.ne_zero)

theorem g_lt (h : 2 ≤ ell I) : g I < 1 := by
  have hn : I ≠ 0 := by
    rintro rfl
    norm_num [ell,mass] at h
  have hm : 2 < mass I := by
    rw [← exp_ell hn]
    exact lt_of_lt_of_le (by linarith [exp_one_gt_d9] : 2 < exp 1) (exp_le_exp.mpr (by linarith))
  rw [g,invN,← div_eq_mul_inv,div_lt_iff₀ (mass_pos hn),one_mul]
  exact hm

end Disc47
end
