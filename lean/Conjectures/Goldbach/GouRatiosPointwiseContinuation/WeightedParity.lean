import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinUniform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.CosineBounds
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Parity
open scoped Topology
open Complex Set
open GouParityRecovery GouDoubleMellin GouMellinUniform
namespace GouWeightedParity
noncomputable section

def arch (q:ℕ) (a b:ℂ) : ℂ := (2*Real.pi:ℂ)^(a+b)/(4*(q:ℂ)^(a+b-1))

theorem weighted_inverse_eq {q:ℕ} [NeZero q] {a b s t:ℂ}
    (ha:0<a.re) (hb:0<b.re) (hs:0<s.re) (ht:0<t.re) :
    doubleMellin s t/(h q 0 a b-h q 1 a b)=
      (Complex.Gamma s/Complex.Gamma a)*(Complex.Gamma t/Complex.Gamma b)*
      arch q a b*mixing (s+t)/(Complex.cos ((Real.pi:ℂ)*(a+b)/2)) := by
  rw [doubleMellin_eq_mixing hs ht,parity_denominator a b ha hb,Complex.Gammaℂ_def,Complex.Gammaℂ_def]
  have hp : (2*Real.pi:ℂ)≠0 := by exact_mod_cast (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  have hga := Complex.Gamma_ne_zero_of_re_pos ha
  have hgb := Complex.Gamma_ne_zero_of_re_pos hb
  have hpow : (2*Real.pi:ℂ)^(-a)*(2*Real.pi:ℂ)^(-b)=(2*Real.pi:ℂ)^(-(a+b)) := by
    rw [← Complex.cpow_add _ _ hp]
    congr 1
    ring
  have hid : (q:ℂ)^(a+b-1)*(2*(2*Real.pi:ℂ)^(-a)*Complex.Gamma a)*
      (2*(2*Real.pi:ℂ)^(-b)*Complex.Gamma b)=
      4*(q:ℂ)^(a+b-1)*(2*Real.pi:ℂ)^(-(a+b))*Complex.Gamma a*Complex.Gamma b := by
    calc
      _ = 4*(q:ℂ)^(a+b-1)*((2*Real.pi:ℂ)^(-a)*(2*Real.pi:ℂ)^(-b))*Complex.Gamma a*Complex.Gamma b := by ring
      _ = _ := by rw [hpow]
  rw [hid,Complex.cpow_neg]
  unfold arch
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  <;> ring

theorem arch_bound (q:ℕ) [NeZero q] (a b:ℂ) (hlo:1≤a.re+b.re) (hhi:a.re+b.re≤2) :
    ‖arch q a b‖≤(2*Real.pi)^2 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0<2*Real.pi := by positivity
  have hbase : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
  unfold arch
  rw [norm_div,norm_mul]
  simp only [show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
  have hb : ‖(2*Real.pi:ℂ)^(a+b)‖≤(2*Real.pi)^2 := by
    rw [show (2*Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.add_re]
    calc
      _ ≤ (2*Real.pi)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hhi
      _ = _ := Real.rpow_two _
  have hqpow : 1≤‖(q:ℂ)^(a+b-1)‖ := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.one_le_rpow hq1 (by simp only [Complex.sub_re,Complex.add_re,Complex.one_re]; linarith)
  exact (div_le_self (norm_nonneg _) (by linarith)).trans hb

theorem sum_im_close {a b s t:ℂ} (ha:|a.im-s.im|≤1) (hb:|b.im-t.im|≤1) :
    |(s+t).im|≤|(a+b).im|+2 := by
  simp only [Complex.add_im]
  have h1:=abs_add_le (a.im+b.im) ((s.im-a.im)+(t.im-b.im))
  have h2:=abs_add_le (s.im-a.im) (t.im-b.im)
  rw [abs_sub_comm s.im a.im,abs_sub_comm t.im b.im] at h2
  have he : a.im+b.im+((s.im-a.im)+(t.im-b.im))=s.im+t.im := by ring
  rw [he] at h1
  linarith

theorem weighted_inverse_bound (η:ℝ) (hη:0<η) : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q],
    ∀ a b s t:ℂ, 1/8≤a.re → a.re≤7/8 → 1/8≤b.re → b.re≤7/8 →
    1/8 ≤ s.re → s.re≤7/8 → 1/8≤t.re → t.re≤7/8 →
    1+η≤a.re+b.re → a.re+b.re≤2-η → |a.im-s.im|≤1 → |b.im-t.im|≤1 →
    ‖doubleMellin s t/(h q 0 a b-h q 1 a b)‖≤K*(1+|s.im|)^2*(1+|t.im|)^2 := by
  obtain ⟨KG,hKG,hG⟩ := GouGammaUniform.gamma_near_ratio_bound
  obtain ⟨KC,hKC,hCos⟩ := GouCosineBounds.cos_inverse_bound η hη
  refine ⟨KG^2*(2*Real.pi)^2*Real.exp 20*KC*Real.exp Real.pi,by positivity,?_⟩
  intro q _ a b s t ha0 ha1 hb0 hb1 hs0 hs1 ht0 ht1 hlo hhi hai hbi
  rw [weighted_inverse_eq (by linarith) (by linarith) (by linarith) (by linarith),div_eq_mul_inv]
  simp only [norm_mul]
  have hGa:=hG s a hs0 hs1 ha0 ha1 (by rwa [abs_sub_comm])
  have hGb:=hG t b ht0 ht1 hb0 hb1 (by rwa [abs_sub_comm])
  have hA:=arch_bound q a b (by linarith) (by linarith)
  have hJ:=mixing_bound (z:=s+t) (by rw [Complex.add_re]; linarith)
  have hC:=hCos (a+b) (by rwa [Complex.add_re]) (by rwa [Complex.add_re])
  have he : Real.exp (Real.pi/6*|(s+t).im|)*Real.exp (-(Real.pi/2)*|(a+b).im|)≤Real.exp Real.pi := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=sum_im_close hai hbi
    nlinarith [Real.pi_pos,abs_nonneg (a+b).im]
  calc
    _ ≤ (KG*(1+|s.im|)^2)*(KG*(1+|t.im|)^2)*((2*Real.pi)^2)*
      (Real.exp 20*Real.exp (Real.pi/6*|(s+t).im|))*
      (KC*Real.exp (-(Real.pi/2)*|(a+b).im|)) := by gcongr
    _ = (KG^2*(2*Real.pi)^2*Real.exp 20*KC)*(1+|s.im|)^2*(1+|t.im|)^2*
      (Real.exp (Real.pi/6*|(s+t).im|)*Real.exp (-(Real.pi/2)*|(a+b).im|)) := by ring
    _ ≤ (KG^2*(2*Real.pi)^2*Real.exp 20*KC)*(1+|s.im|)^2*(1+|t.im|)^2*Real.exp Real.pi :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring


theorem weighted_sum_bound (η:ℝ) (hη:0<η) : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q],
    ∀ a b s t:ℂ, 0<a.re → 0<b.re →
    1/8 ≤ s.re → s.re≤7/8 → 1/8≤t.re → t.re≤7/8 →
    1+η≤a.re+b.re → a.re+b.re≤2-η → |a.im-s.im|≤1 → |b.im-t.im|≤1 →
    ‖doubleMellin s t*(h q 0 a b+h q 1 a b)/(h q 0 a b-h q 1 a b)‖≤
      K*(1+|s.im|)*(1+|t.im|) := by
  obtain ⟨KG,hKG,hG⟩ := GouGammaUniform.gamma_norm_bound
  obtain ⟨KC,hKC,hCos⟩ := GouCosineBounds.cos_inverse_bound η hη
  refine ⟨KG^2*Real.exp 20*KC*Real.exp (2*Real.pi),by positivity,?_⟩
  intro q _ a b s t ha hb hs0 hs1 ht0 ht1 hlo hhi hai hbi
  rw [mul_div_assoc,parity_quotient ha hb,doubleMellin_eq_mixing (by linarith) (by linarith),div_eq_mul_inv]
  simp only [norm_mul]
  have hGs:=hG s hs0 hs1
  have hGt:=hG t ht0 ht1
  have hJ:=mixing_bound (z:=s+t) (by rw [Complex.add_re]; linarith)
  have hC:=hCos (a+b) (by rwa [Complex.add_re]) (by rwa [Complex.add_re])
  have hD : ‖Complex.cos ((Real.pi:ℂ)*(a-b)/2)‖≤Real.exp (Real.pi/2*|(a-b).im|) := by
    have hh:=GouCosineBounds.cos_norm_upper ((Real.pi:ℂ)*(a-b)/2)
    have he : |((Real.pi:ℂ)*(a-b)/2).im|=Real.pi/2*|(a-b).im| := by
      simp [Complex.mul_im,abs_div,abs_mul,abs_of_pos Real.pi_pos]
      ring
    rwa [he] at hh
  have hdiff : |(a-b).im|≤|s.im|+|t.im|+2 := by
    rw [Complex.sub_im]
    have h1:=abs_add_le s.im (a.im-s.im)
    have h2:=abs_add_le t.im (b.im-t.im)
    have he1 : s.im+(a.im-s.im)=a.im := by ring
    have he2 : t.im+(b.im-t.im)=b.im := by ring
    rw [he1] at h1
    rw [he2] at h2
    linarith [abs_sub a.im b.im]
  have hexp : Real.exp (-(Real.pi/2)*|s.im|)*Real.exp (-(Real.pi/2)*|t.im|)*
      Real.exp (Real.pi/6*|(s+t).im|)*Real.exp (Real.pi/2*|(a-b).im|)*
      Real.exp (-(Real.pi/2)*|(a+b).im|)≤Real.exp (2*Real.pi) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=sum_im_close hai hbi
    nlinarith [Real.pi_pos,abs_nonneg (a+b).im]
  calc
    _ ≤ (KG*(1+|s.im|)*Real.exp (-(Real.pi/2)*|s.im|))*
      (KG*(1+|t.im|)*Real.exp (-(Real.pi/2)*|t.im|))*
      (Real.exp 20*Real.exp (Real.pi/6*|(s+t).im|))*
      (Real.exp (Real.pi/2*|(a-b).im|)*(KC*Real.exp (-(Real.pi/2)*|(a+b).im|))) := by gcongr
    _ = (KG^2*Real.exp 20*KC)*(1+|s.im|)*(1+|t.im|)*
      (Real.exp (-(Real.pi/2)*|s.im|)*Real.exp (-(Real.pi/2)*|t.im|)*
      Real.exp (Real.pi/6*|(s+t).im|)*Real.exp (Real.pi/2*|(a-b).im|)*
      Real.exp (-(Real.pi/2)*|(a+b).im|)) := by ring
    _ ≤ (KG^2*Real.exp 20*KC)*(1+|s.im|)*(1+|t.im|)*Real.exp (2*Real.pi) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

end
end GouWeightedParity
