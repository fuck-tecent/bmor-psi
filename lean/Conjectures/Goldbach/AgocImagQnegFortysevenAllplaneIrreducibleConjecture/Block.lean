import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Scale

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Block.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues
variable {a b T u : ℝ} {X Y : Type*} {U : Finset (Finset Idl)}
    {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y z : Y → R}

/-- Quantities that can be absorbed by a small power of the conductor. -/
structure Wide (a b T u : ℝ) : Prop where
  base : 40000 ≤ u
  scale : u^40 ≤ T
  first : u^40 ≤ a
  last : u^40 ≤ b
  level : T*u^40 ≤ a*b
  small : T ≤ u^10000

structure Short (A : Finset X) (w : X → ℝ) (x : X → R) (a u : ℝ) : Prop where
  bound : ∃ (c : ℤ) (d : ℕ), (d:ℝ) ≤ u*a ∧ Bound A w x c d (u*a^2)

theorem corr_scaled (hw : Wide a b T u)
    (hu : Block U T) (hl : ∀ s ∈ U, T/u ≤ mass (md s))
    (hc : (U.card:ℝ) ≤ T^3)
    (hx : Fits U A x) (hy : Fits U B y) (hz : Fits U B z)
    (heq : ∀ s ∈ U, ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j))
    (h₁ : Short A w x a u) (h₂ : Short B v y b u) :
    (∑ s ∈ U, |corr A B w v x z s|) ≤ a^2*b^2 / u^20 := by
  have hbase := hw.base
  have hu' : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hT : 1 ≤ T := (one_le_pow₀ hu').trans hw.scale
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have ha := (show 0 < u^40 by positivity).trans_le hw.first
  have hb := (show 0 < u^40 by positivity).trans_le hw.last
  obtain ⟨n,hn,hv,ht⟩ := choose_side hbase hT
  obtain ⟨c,d,hd,hc'⟩ := h₁.bound
  obtain ⟨c',d',hd',hc''⟩ := h₂.bound
  have hp : u⁻¹^(30000+1) * U.card ≤ 1 := by
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    refine hc.trans ((pow_le_pow_left₀ hT'.le hw.small 3).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hu' (by decide)
  have hs := corr_bound hu hl (by positivity) hx hy hz heq hc' hc'' (by positivity) (by positivity)
    hn (by positivity) (inv_le_one_of_one_le₀ hu') hv hp
  apply le_of_mul_le_mul_left _ (show 0 < T/u by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans (le_trans ?_ (scale_right (by linarith : 4 ≤ u)
    hw.scale hw.first hw.last hw.level))
  have h₃ : ((30000:ℕ):ℝ) + 1 = 30000+1 := by norm_num
  rw [h₃]
  gcongr

theorem Short.of_pointwise {C h : ℝ}
    (hC : 1 ≤ C) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hu : 8 * C^2 * h^2 ≤ u)
    (hd : (A.card:ℝ) ≤ C * a^2) (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ h)
    (hx : ∀ i ∈ A, |((x i).re:ℝ)| ≤ C*a ∧ |((x i).im:ℝ)| ≤ C*a)
    (hinj : Set.InjOn x A) : Short A w x a u := by
  have ha₀ : 0 < a := by linarith
  have hC₀ : 0 < C := by linarith
  have hh₀ : 0 < h := by linarith
  have hb := one_le_mul_of_one_le_of_one_le hC ha
  let m := ⌈C*a⌉₊
  have hm : (m:ℝ) ≤ C*a+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : C*a ≤ m := Nat.le_ceil _
  have h2 : 5*C ≤ u := by
    have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hh) (by positivity : 0 ≤ 8*C^2)
    nlinarith
  refine ⟨⟨-(m:ℤ),2*m+1,?_,?_⟩⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_right h2 ha₀.le]
  have hx' (i) (hi : i ∈ A) : x i ∈ box (-(m:ℤ)) (2*m+1) := by
    have hr : |(x i).re| ≤ (m:ℤ) := by exact_mod_cast (hx i hi).1.trans h1
    have hj : |(x i).im| ≤ (m:ℤ) := by exact_mod_cast (hx i hi).2.trans h1
    rw [mem_box]
    rw [abs_le] at hr hj
    omega
  have hb' (r : R) : (∑ i ∈ A with x i = r, w i) ≤ h := by
    have hc : (A.filter (fun i => x i = r)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    refine (sum_le_sum (fun i hi => (hw i (mem_filter.mp hi).1).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left hh₀.le (by exact_mod_cast hc)
  intro f
  refine (bound_of_fibres (fun i hi => (hw i hi).1) hx' (fun r _ => hb' r) f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hs : (∑ i ∈ A, w i) ≤ C*a^2*h := by
    have hv := sum_le_sum (s:=A) (fun i hi => (hw i hi).2)
    rw [sum_const,nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hd hh₀.le)
  refine (mul_le_mul_of_nonneg_right hs hh₀.le).trans ?_
  rw [show C*a^2*h*h = C*h^2*a^2 by ring]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (show C ≤ 8*C^2 by nlinarith) (sq_nonneg h)).trans hu)
    (sq_nonneg _)

end Residues
end Disc47
