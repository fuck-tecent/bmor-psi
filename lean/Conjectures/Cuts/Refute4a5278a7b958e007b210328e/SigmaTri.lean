import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.SigmaDivide

noncomputable section
open Metric Set Filter MeasureTheory
namespace Shift18

def tri (A B C : ℂ) (z : ℂ) :=
  A*Complex.exp (Complex.I*z)+B*Complex.exp (-Complex.I*z)+C

namespace Sig
open Complex

lemma tri_diff (A B C : ℂ) : AnalyticOnNhd ℂ (tri A B C) disk := by
  intro z _
  unfold tri
  fun_prop

lemma tri_large (A B C : ℂ) :
    ∃ z : ℂ, ‖z‖ ≤ 4 ∧ max (max ‖A‖ ‖B‖) ‖C‖ ≤ ‖tri A B C z‖ := by
  let m := max (max ‖A‖ ‖B‖) ‖C‖
  by_contra! h
  have hp : ‖(Real.pi:ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have hq : ‖(Real.pi:ℂ)/2‖ ≤ 4 := by rw [norm_div];norm_num;linarith [Real.pi_lt_d2]
  have h0 : ‖A+B+C‖ < m := by
    simpa only [tri,mul_zero,exp_zero,mul_one] using h 0 (by norm_num)
  have h1 : ‖-A-B+C‖ < m := by
    have hh := h (Real.pi:ℂ) hp
    rw [tri, neg_mul,mul_comm I,exp_pi_mul_I,exp_neg_pi_mul_I] at hh
    simpa only [mul_neg,mul_one,sub_eq_add_neg] using hh
  have h2 : ‖A*I-B*I+C‖ < m := by
    have hh := h ((Real.pi:ℂ)/2) hq
    have he : (-I)*((Real.pi:ℂ)/2) = -((Real.pi:ℂ))/2*I := by ring
    rw [tri,he,mul_comm I,exp_pi_div_two_mul_I,exp_neg_pi_div_two_mul_I] at hh
    simpa only [mul_neg,sub_eq_add_neg] using hh
  have h3 : ‖-A*I+B*I+C‖ < m := by
    have hh := h (-((Real.pi:ℂ)/2)) (by rwa [norm_neg])
    have e1 : I * -((Real.pi:ℂ)/2) = -((Real.pi:ℂ))/2*I := by ring
    have e2 : -I * -((Real.pi:ℂ)/2) = (Real.pi:ℂ)/2*I := by ring
    rw [tri,e1,e2,exp_pi_div_two_mul_I,exp_neg_pi_div_two_mul_I] at hh
    simpa only [mul_neg,neg_mul] using hh
  have hn (u v w : ℂ) (e : u-v = 2*w) (hu : ‖u‖ < m) (hv : ‖v‖ < m) : ‖w‖ < m := by
    have ht := (norm_sub_le u v).trans_lt (add_lt_add hu hv)
    rw [e,norm_mul] at ht
    norm_num at ht
    linarith
  have hc : ‖C‖ < m := hn _ (-(-A-B+C)) _ (by ring) h0 (by rwa [norm_neg])
  have hab : ‖A+B‖ < m := hn _ _ _ (by ring) h0 h1
  have hba : ‖A-B‖ < m := by
    have he := hn _ _ ((A-B)*I) (by ring) h2 h3
    rwa [norm_mul,norm_I,mul_one] at he
  have ha : ‖A‖ < m := hn _ (-(A-B)) _ (by ring) hab (by rwa [norm_neg])
  have hb : ‖B‖ < m := hn _ _ _ (by ring) hab hba
  exact (lt_irrefl m) ((max_lt_iff).mpr ⟨(max_lt_iff.mpr ⟨ha,hb⟩),hc⟩)

lemma tri_good (A B C : ℂ) (f : ℂ → ℂ)
    (hm : 0 < max (max ‖A‖ ‖B‖) ‖C‖)
    (hf : AnalyticOnNhd ℂ f disk)
    (he : ∀ z ∈ disk, ‖f z-tri A B C z‖ ≤ max (max ‖A‖ ‖B‖) ‖C‖ / 10) :
    ∃ z, Good f (max (max ‖A‖ ‖B‖) ‖C‖) z := by
  let m := max (max ‖A‖ ‖B‖) ‖C‖
  obtain ⟨z,hz,hl⟩ := tri_large A B C
  refine ⟨z,hm,hf.differentiableOn,?_,hz,?_⟩
  · intro w hw
    have hw' : ‖w‖ ≤ 40 := by rwa [disk,mem_closedBall,dist_zero_right] at hw
    have hl1 : ‖A * Complex.exp (I*w)‖ ≤ m * Real.exp 40 := by
      rw [norm_mul]
      apply mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) _ (norm_nonneg _) hm.le
      apply (Complex.norm_exp_le_exp_norm _).trans
      rw [norm_mul,norm_I,one_mul]
      exact Real.exp_le_exp.mpr hw'
    have hl2 : ‖B * Complex.exp (-I*w)‖ ≤ m * Real.exp 40 := by
      rw [norm_mul]
      apply mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) _ (norm_nonneg _) hm.le
      apply (Complex.norm_exp_le_exp_norm _).trans
      rw [norm_mul,norm_neg,norm_I,one_mul]
      exact Real.exp_le_exp.mpr hw'
    have hl3 : ‖C‖ ≤ m := le_max_right _ _
    have hb : ‖tri A B C w‖ ≤ m*Real.exp 40 + m*Real.exp 40 + m :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hl1 hl2)) hl3)
    have hd := (norm_sub_norm_le _ _).trans (he w hw)
    unfold U
    have hM : (0:ℝ) < m := hm
    have h40 := Real.one_le_exp (show (0:ℝ) ≤ 40 by norm_num)
    change ‖f w‖ ≤ (3*Real.exp 40+1)*m
    change ‖f w‖-‖tri A B C w‖ ≤ m/10 at hd
    nlinarith
  · have hzz : z ∈ disk := by
      rw [disk,mem_closedBall,dist_zero_right];linarith
    have h1 := he z hzz
    rw [norm_sub_rev] at h1
    linarith [norm_sub_norm_le (tri A B C z) (f z)]

end Sig
end Shift18
