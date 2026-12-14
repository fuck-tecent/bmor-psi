import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Density

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


open ChowlaPoolTypeI

def depth (D K : ℝ) := (D+K+1)+(K+2)
lemma depth_ge {D K : ℝ} (hd : 0 < D) (hk : 0 < K) :
    1 ≤ depth D K ∧ K ≤ depth D K := by unfold depth; constructor <;> linarith

def budget (z : Params) (T q : ℕ) := (T:ℝ)/q * (1/z.L^2)
def total (z : Params) (T q : ℕ) (f g : ℕ → ℂ) := (T:ℝ)/q * target z f g

variable {z : Params} {H q T : ℕ} {D K C : ℝ}

lemma total_nn (z : Params) (T q : ℕ) (f g : ℕ → ℂ) : 0 ≤ total z T q f g :=
  mul_nonneg (by positivity) (target_pos z f g).le

lemma budget_le (hb : Big z C) (hm : Mertens C) {f g : ℕ → ℂ} (hf : Raw f) (hg : Raw g) (T q : ℕ) :
    budget z T q ≤ Real.exp (2*C) * total z T q f g := by
  rw [total,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (small_le hm hb.x hf hg) (by positivity)

lemma Big.scale (hb : Big z C) (hd : 0 < D) (hk : 0 < K)
    (hu : (H:ℝ) ≤ 8*z.X*z.L^K) (ht : z.X/z.L^D/2 ≤ T)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ z.L^K) :
    (H:ℝ)/z.L^(depth D K) ≤ budget z T q := by
  have hl := hb.lp
  have hL : 16 ≤ z.L := by nlinarith [hb.u,hb.sq]
  have hX : 0 ≤ z.X := by linarith [hb.x]
  have hp := budget_X hX hL le_rfl hd hk hu ht
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  rw [depth,Real.rpow_add hl,Real.rpow_add hl K,Real.rpow_two,div_mul_eq_div_div]
  calc
    _ ≤ (T:ℝ)/(z.L^K*z.L^2) := div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ T / ((q:ℝ)*z.L^2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hq' (by positivity))
    _ = _ := by rw [budget,div_mul_eq_div_div,div_eq_mul_one_div ((T:ℝ)/q)]

lemma Big.eventually (C δ θ κ c : ℝ) :
    ∀ᶠ X : ℝ in atTop, Big ⟨X,δ,θ,κ,c⟩ C := by
  obtain ⟨a,_,ha⟩ := exp_rpow_beats_poly (C:=1) (α:=2) (β:=1) (c:=1)
    (by norm_num) (by norm_num) (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop 4,
    hlog.eventually_ge_atTop 1000,hlog.eventually_ge_atTop C,hlog.eventually_ge_atTop a]
    with X hx hl hu hc h
  refine ⟨hx,hl,hu,hc,?_⟩
  have hr := ha (Real.log (Real.log X)) h
  simpa only [Params.U,Params.L,one_mul,Real.rpow_one,Real.rpow_two,
    Real.exp_log (by linarith : 0 < Real.log X)] using hr

lemma growth (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^A ≤ Real.exp (Real.log X/2) := by
  obtain ⟨a,_,ha⟩ := exp_rpow_beats_poly (C:=1) (α:=A) (β:=1) (c:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop a] with X h
  simpa only [one_mul,Real.rpow_one,one_div,inv_mul_eq_div] using ha _ h

lemma Big.sqrt (hb : Big z C) {A : ℝ} (hx : z.X ≤ H)
    (h : z.L^A ≤ Real.exp (z.L/2)) : Real.exp (z.L/2) ≤ (H:ℝ)/z.L^A := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hb.lp _)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,add_halves,Params.L,Real.exp_log (by linarith [hb.x] : 0 < z.X)]
  exact hx
end Ogp.Amp
