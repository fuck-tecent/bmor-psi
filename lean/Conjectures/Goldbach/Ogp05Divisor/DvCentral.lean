import Conjectures.Goldbach.Ogp05Divisor.DvCost
import Conjectures.Goldbach.Ogp05Divisor.DvAPredict
import Conjectures.Goldbach.Ogp05Divisor.AdCentral

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

lemma replace_constant {c C : ℝ} (hc : c < 1) (hc' : 0 < c) (hC : 0 < C)
    (h : ∀ k : ℕ, 2 ≤ k → |rho k - c| ≤ C/k) {X : ℕ} (hv : 2 ≤ V X) (t : ℝ) :
    ‖(rho ⌈V X⌉₊:ℂ) * predictor X ⌈V X⌉₊ t - ↑(c * exp (-(V X)*t^2))‖ ≤
      C / V X + ‖predictor X ⌈V X⌉₊ t - (exp (-(V X)*t^2):ℂ)‖ := by
  have hle := Nat.le_ceil (V X)
  have hk : 2 ≤ ⌈V X⌉₊ := by exact_mod_cast hv.trans hle
  have h₁ : ‖(rho ⌈V X⌉₊:ℂ) - c‖ ≤ C / V X := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (h _ hk).trans (div_le_div_of_nonneg_left hC.le (by linarith) hle)
  have h₂ : ‖(c:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc']
    exact hc.le
  rw [Complex.ofReal_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((c:ℂ) * predictor X ⌈V X⌉₊ t) _).trans ?_
  rw [← sub_mul,← mul_sub]
  exact add_le_add ((norm_mul_le_of_le h₁ (pred_norm _ _ _)).trans_eq (mul_one _))
    ((norm_mul_le_of_le h₂ le_rfl).trans_eq (one_mul _))

lemma rate {v t A B : ℝ} (hv : 1 ≤ v) (ha : 0 < A) (hb : 0 < B)
    (ht : |t| ≤ v^(-3/8:ℝ)) :
    A * |t| * log v + B/v ≤ (8*A+564+B) * v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  rw [add_mul]
  refine add_le_add ((le_add_of_nonneg_right (by positivity : 0 ≤ 564/v)).trans
      (tiny_angle hv ha ht)) ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num)) hb.le

theorem central : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖chi X t - (↑(c * Real.exp (-(V X)*t^2)):ℂ)‖ ≤ D * (V X)^(-1/4:ℝ) := by
  obtain ⟨c,C,hc,hc',hC,h⟩ := constant_exists
  obtain ⟨A,B,hA,hB,h₁⟩ := oscillation
  obtain ⟨D,hD,h₂⟩ := predict
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).comp p_v_lim
  refine ⟨c,hc,hc',8*A+564+(B+1080+C)+D, by positivity, ?_⟩
  filter_upwards [h₁,h₂,approx_weight,p_v_lim.eventually (eventually_ge_atTop 2),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X ho hp hw hv hu t ht
  have hr' : V X ^ (-3/8:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have hv' : 1 ≤ V X := by linarith
  have hk : 1 ≤ ⌈V X⌉₊ := by exact_mod_cast hv'.trans (Nat.le_ceil _)
  have hq := hw _ hk (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hv')])
    t (ht.trans hr')
  have ha := replace_constant hc' hc hC h hv t
  have hu' := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (ho t) hq)
  have hi := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hu' (ha.trans (add_le_add le_rfl (hp t ht))))
  have hs := rate hv' hA (show 0 < B + 1080 + C by positivity) ht
  rw [add_div,add_div] at hs
  rw [add_mul]
  linarith only [hi,hs]

end Dv05
