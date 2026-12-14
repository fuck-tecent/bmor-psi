import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Bilinear

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Scale.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues

variable {u a b T : ℝ}

theorem scale_expansion (hu : 4 ≤ u) (hT : u^40 ≤ T)
    (ha : u^40 ≤ a) (hb : u^40 ≤ b) (hp : T*u^40 ≤ a*b) :
    (u*a + u^4*T) * (u*b + u^4*T) * u^29 ≤ T*(a*b) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ha₀ := (show 0 < u^40 by positivity).trans_le ha
  have hb₀ := (show 0 < u^40 by positivity).trans_le hb
  have hT₀ := (show 0 < u^40 by positivity).trans_le hT
  have pow (m : ℕ) (hm : m ≤ 39) : 4 * u^m ≤ u^40 := by
    calc
      _ ≤ u * u^39 := mul_le_mul hu (pow_le_pow_right₀ hu₁ hm) (by positivity) (by positivity)
      _ = _ := (pow_succ' u 39).symm
  have h₁ := mul_le_mul_of_nonneg_right ((pow 31 (by decide)).trans hT) (mul_pos ha₀ hb₀).le
  have h₂ := mul_le_mul_of_nonneg_left ((pow 34 (by decide)).trans ha) (mul_pos hT₀ hb₀).le
  have h₃ := mul_le_mul_of_nonneg_left ((pow 34 (by decide)).trans hb) (mul_pos hT₀ ha₀).le
  have h₄ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow 37 (by decide)) hT₀.le).trans hp) hT₀.le
  linarith only [h₁,h₂,h₃,h₄]

theorem scale_right (hu : 4 ≤ u) (hT : u^40 ≤ T) (ha : u^40 ≤ a)
    (hb : u^40 ≤ b) (hp : T*u^40 ≤ a*b) :
    (4 * (u*a^2) * (u*a + u^4*T)^2) * (4 * (u*b^2) * (u*b + u^4*T)^2) ≤
      (T / u * (a^2*b^2 / u^20))^2 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ha₀ := (show 0 < u^40 by positivity).trans_le ha
  have hb₀ := (show 0 < u^40 by positivity).trans_le hb
  have hT₀ := (show 0 < u^40 by positivity).trans_le hT
  let c := (u*a + u^4*T) * (u*b + u^4*T)
  have hc : 0 ≤ c := by unfold c; positivity
  have h : 4 * u * (a*b) * c ≤ T/u * (a^2*b^2/u^20) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
    calc
      _ = (a*b) * (c * (4 * u^22)) := by ring
      _ ≤ (a*b) * (c * u^29) := by
        have he : 4 * u^22 ≤ u^29 := by
          calc
            _ ≤ u * u^28 := mul_le_mul hu (pow_le_pow_right₀ hu₁ (by decide))
              (by positivity) hu₀.le
            _ = _ := (pow_succ' u 28).symm
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc) (by positivity)
      _ ≤ (a*b) * (T*(a*b)) := mul_le_mul_of_nonneg_left (scale_expansion hu hT ha hb hp) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  unfold c
  exact le_of_eq (by ring)

theorem choose_side (hu : 40000 ≤ u) (hT : 1 ≤ T) :
    ∃ n : ℕ, 0 < n ∧ 252*T ≤ u⁻¹ * n ∧ (30000+1:ℝ)*n ≤ u^4*T := by
  have hu' : 1 ≤ u := by linarith
  have h₀ : 0 < u := by linarith
  have h₁ : 0 < T := by linarith
  refine ⟨⌈u^2*T⌉₊,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [le_inv_mul_iff₀ h₀]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [← mul_assoc,sq]
    gcongr
    linarith
  · have hn : (⌈u^2*T⌉₊:ℝ) ≤ u^3*T := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ u^2*T)).le.trans ?_
      have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hu') hT
      linarith only [hm,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ u by linarith)
        (show 0 ≤ u^2*T by positivity)]
    refine (mul_le_mul (show (30000+1:ℝ) ≤ u by linarith) hn (by positivity) h₀.le).trans_eq ?_
    ring

end Residues
end Disc47
