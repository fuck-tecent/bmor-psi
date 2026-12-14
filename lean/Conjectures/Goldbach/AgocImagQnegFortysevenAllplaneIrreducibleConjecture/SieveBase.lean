import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Certified
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Switched

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.SieveBase.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


structure Base (B : ℝ) : Prop where
  big : 100000 ≤ B
  bridge : Bridge.Base B
  step : ∀ M L, 5/6*L ≤ M → M ≤ L → factor B M ≤ 3/2*factor B L
  joint : Covers g (-1) (792/100) (7/1000) B
  single : Covers invN 1 (792/100) (4/10000) B
  switched : Covers freq 1 (393/100) (27/1000) B

theorem base : ∀ᶠ B in atTop, Base B := by
  filter_upwards [eventually_ge_atTop (100000:ℝ),Bridge.base,step_threshold,
    joint_range,(single_range _ half_dim).2,(single_range _ switched_dim).1]
    with B h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem Base.low (h : Base B) : 2 ≤ B := by linarith [h.big]

theorem Base.factor (h : Base B) (hL : 1 ≤ L) : (Disc47.factor B L)⁻¹ ≤ L^4 := by
  suffices ∀ N : ℕ, ∀ M : ℝ, M ≤ N → 1 ≤ M → (Disc47.factor B M)⁻¹ ≤ M^4 from
    this ⌈L⌉₊ L (Nat.le_ceil _) hL
  intro N
  induction N with
  | zero => intro M hm hm';push_cast at hm;linarith
  | succ N ih =>
    intro M hm hm'
    by_cases hx : M ≤ B
    · rw [factor_empty hx,inv_one]
      exact one_le_pow₀ hm'
    have hh : 6 ≤ M := by linarith [h.big]
    have he := ih (5/6*M) (by push_cast at hm;linarith) (by linarith)
    have hu := h.step (5/6*M) M le_rfl (by linarith)
    have hv := factor_pos h.low M
    have ht := factor_pos h.low (5/6*M)
    have hi : (Disc47.factor B M)⁻¹ ≤ 3/2 * (Disc47.factor B (5/6*M))⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ ht,inv_mul_le_iff₀ hv]
      linarith
    exact hi.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/2)).trans
      (by nlinarith [show 0 ≤ M^4 by positivity]))

theorem Base.inv (h : Base B) (hf : Dimension f k) (hL : 1 ≤ L) :
    (V f (band B L))⁻¹ ≤ L^4 :=
  (inv_anti₀ (factor_pos h.low L) (hf.compare h.low L)).trans (h.factor hL)

theorem Base.pay (h : Base B) (hf : Dimension f k) (hL : 1 ≤ L)
    {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    w * loss L (n+48) * (V f (band B L))⁻¹^12 ≤ w * loss L n := by
  have hv := (hf.regular h.low L).V_pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (h.inv hf hL) 12)
    (mul_nonneg hw (loss_pos _ _).le))
  rw [mul_assoc,mul_comm (loss _ _),← pow_mul]
  exact le_of_eq (congrArg (w * ·) (loss_mul (zero_lt_one.trans_le hL) 48 n))

theorem Base.small (h : Base B) (hf : Dimension f k) (hL : 10000 ≤ L) :
    loss L 5 ≤ V f (band B L)/10000 := by
  have hp : 0 < L := by linarith
  have hv := (hf.regular h.low L).V_pos
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hv)).mp
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ hv.ne']
  refine (mul_le_mul_of_nonneg_left (h.inv hf (by linarith)) (loss_pos ..).le).trans ?_
  rw [mul_comm,loss_mul hp 4 1,loss,Nat.cast_one,neg_one_mul,exp_neg,exp_log hp,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hL

theorem screened_count (x : Finset R) (m : Idl → R → Prop) (s : Finset Idl) :
    screened (Weight.counting x) m s = survivors x m s := by
  simp only [screened,Weight.count,bit,sum_boole,survivors]

theorem lattice_ok (h : Base B) (hf : Dimension f k) (hL : 10000 ≤ L)
    {x : Finset R} (hy : 0 ≤ y)
    (hl : Level x m ell f (band B L) y (loss L 53) (792/100*L))
    (hc : Covers f σ (792/100) b B) :
    σ * (survivors x m (band B L) - y * V f (band B L)) ≤ y * V f (band B L) * (b+1/10000) := by
  have hr := hc (M:=L) (by linarith) Subset.rfl hy le_rfl (Weight.counting x) m
  rw [Control,screened_count] at hr
  have hb := cap_count (hf.regular h.low L) hl (mul_nonneg (loss_pos ..).le hy)
  rw [mul_comm (loss ..)] at hb
  have he := hb.trans (h.pay hf (by linarith) hy 5)
  linarith [he.trans (mul_le_mul_of_nonneg_left (h.small hf hL) hy)]

end Sieve
end Disc47
