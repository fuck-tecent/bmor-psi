import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Kernel
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.EulerProduct

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Dimension.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}


structure Dimension (f : Idl → ℝ) (k : ℕ) : Prop where
  bounds : ∀ M, ∀ p ∈ band 2 M, 0 ≤ f p ∧ f p ≤ g p
  total : ∀ {a b : ℝ}, 0 < a → a ≤ b →
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), f p) atTop (𝓝 (k*log (b/a)))

theorem double_dim : Dimension g 2 := by
  exact ⟨fun _ _ hp => ⟨(g_pos (mem_band.mp hp).1).le,le_rfl⟩,fun ha hab => by
    push_cast; exact g_band ha hab⟩

theorem half_dim : Dimension invN 1 := by
  constructor
  · intro M p hp
    have h := (invN_pos (mem_band.mp hp).1.ne_zero).le
    exact ⟨h,le_mul_of_one_le_left h (by norm_num : (1:ℝ) ≤ 2)⟩
  intro a b ha hab
  rw [Nat.cast_one,one_mul]
  exact prime_band ha hab

theorem freq_id {p : Idl} (hp : Prime p) : (1-invN p)*freq p = invN p := by
  have hn := mass_pos hp.ne_zero
  have hq : 0 < mass p - 1 := sub_pos.mpr (prime_mass hp)
  unfold freq invN
  field_simp

theorem freq_bounds {p : Idl} (hp : p ∈ band 2 M) :
    0 ≤ freq p ∧ freq p ≤ g p := by
  have hq := (mem_band.mp hp).1
  have hn := freq_pos hq
  have hh := (reg le_rfl M _ hp).2
  rw [g] at hh ⊢
  exact ⟨hn.le,by nlinarith [freq_id hq]⟩

theorem switched_dim : Dimension freq 1 := by
  refine ⟨fun _ _ hp => freq_bounds hp,?_⟩
  intro a b ha hab
  have h := half_dim.total ha hab
  have ht := ((shrink ha).const_add 1).mul h
  rw [add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h ht
  · refine Eventually.of_forall fun L => sum_le_sum fun p hp => ?_
    have hq := (mem_band.mp hp).1
    unfold invN freq
    exact inv_anti₀ (sub_pos.mpr (prime_mass hq)) (sub_le_self _ zero_le_one)
  filter_upwards [he] with L hl
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hq := (mem_band.mp hp).1
  have hx := (freq_bounds (band_subset hl le_rfl hp)).2.trans (max_g hp)
  linarith [freq_id hq,mul_le_mul_of_nonneg_left hx (invN_pos hq.ne_zero).le]

theorem v_ident (s : Finset Idl) (hs : ∀ p ∈ s, Prime p) :
    V invN s * V freq s = V g s := by
  rw [V,V,V,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [g]
  linarith [freq_id (hs i hi)]

namespace Dimension

theorem dominated (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) (p : Idl) (hp : p ∈ band B L) :
    0 ≤ f p ∧ f p ≤ g p := h.bounds L p (band_subset hb le_rfl hp)

theorem regular (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) : Regular f (band B L) :=
  fun _ hi => ⟨(h.dominated hb L _ hi).1, (h.dominated hb L _ hi).2.trans (reg hb L _ hi).2⟩

theorem compare (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) :
    factor B L ≤ V f (band B L) := by
  apply prod_le_prod₀ (fun _ hi => ((reg hb L).pos hi).le)
  exact fun p hp => sub_le_sub_left (h.dominated hb L _ hp).2 _

theorem log_est (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) :
    (∑ i ∈ band B L, f i) ≤ -log (V f (band B L)) ∧
    -log (V f (band B L)) ≤ (1+2*(2*exp (-B)))*(∑ i ∈ band B L, f i) := by
  have hg := h.regular hb L
  rw [V,log_prod (fun _ hi => (hg.pos hi).ne'),← sum_neg_distrib,mul_sum]
  constructor
  · exact sum_le_sum fun i hi => (log_local (hg i hi).2).1
  exact sum_le_sum fun i hi => (log_local (hg i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [((h.dominated hb L i hi).2).trans (max_g hi)])
      (hg i hi).1)

theorem log_limit (h : Dimension f k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (V f (band (a*L) (b*L)))) atTop (𝓝 (k*log (b/a))) := by
  have hl := h.total ha hab
  have ht := (((shrink ha).const_mul 2).const_add 1).mul hl
  rw [mul_zero,add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
  · exact he.mono fun _ hu => (h.log_est hu _).1
  exact he.mono fun _ hu => (h.log_est hu _).2

theorem ratio (h : Dimension f k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (fun L => (V f (band (a*L) L))⁻¹) atTop (𝓝 ((1/a)^k)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (h.log_limit ha ha')
  simp only [Function.comp_def,one_mul,exp_nat_mul,exp_log (div_pos zero_lt_one ha)] at ht
  apply ht.congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2:ℝ))] with L hl
  change 2 ≤ a*L at hl
  rw [exp_neg,exp_log (h.regular hl L).V_pos]

end Dimension

end Sieve
end Disc47
