import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.WeightedParity
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.AffineContinuation
open scoped Topology Classical
open Complex Set
open GouMainAnalytic GouParityRecovery GouDoubleMellin
namespace GouParityError
noncomputable section

def error (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ := ratio q a b s t-rawRegularized q a b s t

def weightedError (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  2*(doubleMellin s t/(h q 0 a b-h q 1 a b))*error q (1-b) (1-a) s t-
    (doubleMellin s t*(h q 0 a b+h q 1 a b)/(h q 0 a b-h q 1 a b))*error q a b s t

theorem error_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,a z+b z≠1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>error q (a z) (b z) s t) U := by
  have hn : DifferentiableOn ℂ (fun z=>numerator q (a z) (b z) s t) U := by
    apply numerator_curve_diff hGRH q hU ha hb
    · intro z hz; constructor <;> linarith [(haR z hz).1,(haR z hz).2]
    · intro z hz; constructor <;> linarith [(hbR z hz).1,(hbR z hz).2]
    · intro z hz; rw [Complex.add_re]; linarith [(haR z hz).1]
    · intro z hz; rw [Complex.add_re]; linarith [(hbR z hz).1]
    · intro z hz; simp only [Complex.add_re,Complex.sub_re,Complex.one_re]; linarith [(hbR z hz).2]
    · intro z hz; simp only [Complex.add_re,Complex.sub_re,Complex.one_re]; linarith [(haR z hz).2]
    · rw [Complex.add_re]; linarith
  have hd : DifferentiableOn ℂ (fun z=>numerator q (a z) (b z) s t/(a z+b z-1)) U :=
    hn.div ((ha.add hb).sub_const 1) (fun z hz=>sub_ne_zero.mpr (hab z hz))
  have he : DifferentiableOn ℂ (fun z=>rawRegularized q (a z) (b z) s t) U := by
    apply hd.congr
    intro z hz
    symm
    have h0 : a z+b z≠0 := by
      intro he; have hh:=congrArg Complex.re he
      simp only [Complex.add_re,Complex.zero_re] at hh
      linarith [(haR z hz).1,(hbR z hz).1]
    have h2 : 2-a z-b z≠0 := by
      intro he; have hh:=congrArg Complex.re he
      norm_num only [Complex.sub_re,Complex.zero_re] at hh
      have htwo : (2:ℂ).re=2 := by norm_num
      rw [htwo] at hh
      linarith [(haR z hz).2,(hbR z hz).2]
    exact numerator_div_eq q h0 (hab z hz) h2
  exact (GouAffineContinuation.ratio_curve_diff q hq ha hb s t).sub he

theorem weighted_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,1<(a z).re+(b z).re) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>weightedError q (a z) (b z) s t) U := by
  have habn : ∀z∈U,a z+b z≠1 := by
    intro z hz he
    have hh:=congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re] at hh
    linarith [hab z hz]
  have he := error_curve_diff hGRH q hq hU ha hb haR hbR habn s t hs ht
  have her : DifferentiableOn ℂ (fun z=>error q (1-b z) (1-a z) s t) U := by
    apply error_curve_diff hGRH q hq hU ((differentiableOn_const 1).sub hb) ((differentiableOn_const 1).sub ha)
    · intro z hz; simp only [Pi.sub_apply,Complex.sub_re,Complex.one_re]; constructor <;> linarith [(hbR z hz).1,(hbR z hz).2]
    · intro z hz; simp only [Pi.sub_apply,Complex.sub_re,Complex.one_re]; constructor <;> linarith [(haR z hz).1,(haR z hz).2]
    · intro z hz hh
      simp only [Pi.sub_apply] at hh
      apply habn z hz
      linear_combination -hh
    · exact hs
    · exact ht
  have hcos : ∀z∈U,Complex.cos ((Real.pi:ℂ)*(a z+b z)/2)≠0 := by
    intro z hz he
    have hd := parity_denominator_ne (q:=q) (a:=a z) (b:=b z)
      (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]) (hab z hz)
      (by linarith [(haR z hz).2,(hbR z hz).2])
    rw [parity_denominator _ _ (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]),he,mul_zero] at hd
    exact hd rfl
  have hc : DifferentiableOn ℂ (fun z=>Complex.cos ((Real.pi:ℂ)*(a z+b z)/2)) U := by
    exact Complex.differentiable_cos.comp_differentiableOn (((ha.add hb).const_mul _).div_const 2)
  have hci := hc.inv hcos
  have hpow : DifferentiableOn ℂ (fun z=>(q:ℂ)^(-(a z+b z-1))) U :=
    (((ha.add hb).sub_const 1).neg).const_cpow (Or.inl (by exact_mod_cast NeZero.ne q))
  have hga := Complex.differentiable_Gammaℂ_inv.comp_differentiableOn ha
  have hgb := Complex.differentiable_Gammaℂ_inv.comp_differentiableOn hb
  have hInv : DifferentiableOn ℂ (fun z=>doubleMellin s t/(h q 0 (a z) (b z)-h q 1 (a z) (b z))) U := by
    have hh := (((hpow.mul hga).mul hgb).mul hci).const_mul (doubleMellin s t)
    apply hh.congr
    intro z hz
    dsimp only [Pi.mul_apply,Function.comp_apply,Pi.inv_apply]
    rw [parity_denominator _ _ (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]),Complex.cpow_neg]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hSum : DifferentiableOn ℂ (fun z=>doubleMellin s t*(h q 0 (a z) (b z)+h q 1 (a z) (b z))/
      (h q 0 (a z) (b z)-h q 1 (a z) (b z))) U := by
    have hnum := Complex.differentiable_cos.comp_differentiableOn (((ha.sub hb).const_mul (Real.pi:ℂ)).div_const 2)
    have hh := (hnum.mul hci).const_mul (doubleMellin s t)
    apply hh.congr
    intro z hz
    rw [mul_div_assoc,parity_quotient (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1])]
    rfl
  exact ((hInv.const_mul 2).mul her).sub (hSum.mul he)


theorem weighted_bound (η:ℝ) (hη:0<η) : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q],
    ∀ a b s t:ℂ, 1/8≤a.re → a.re≤7/8 → 1/8≤b.re → b.re≤7/8 →
    1/8 ≤ s.re → s.re≤7/8 → 1/8≤t.re → t.re≤7/8 →
    1+η≤a.re+b.re → a.re+b.re≤2-η → |a.im-s.im|≤1 → |b.im-t.im|≤1 →
    ∀ E:ℝ, 0≤E → ‖error q a b s t‖≤E → ‖error q (1-b) (1-a) s t‖≤E →
    ‖weightedError q a b s t‖≤K*E*(1+|s.im|)^2*(1+|t.im|)^2 := by
  obtain ⟨K1,hK1,h1⟩ := GouWeightedParity.weighted_inverse_bound η hη
  obtain ⟨K2,hK2,h2⟩ := GouWeightedParity.weighted_sum_bound η hη
  refine ⟨2*K1+K2,by positivity,?_⟩
  intro q _ a b s t ha0 ha1 hb0 hb1 hs0 hs1 ht0 ht1 hlo hhi hai hbi E hE he her
  have hb1:=h1 q a b s t ha0 ha1 hb0 hb1 hs0 hs1 ht0 ht1 hlo hhi hai hbi
  have hb2:=h2 q a b s t (by linarith) (by linarith) hs0 hs1 ht0 ht1 hlo hhi hai hbi
  have hhS : 1+|s.im|≤(1+|s.im|)^2 := by nlinarith [abs_nonneg s.im,sq_nonneg s.im]
  have hhT : 1+|t.im|≤(1+|t.im|)^2 := by nlinarith [abs_nonneg t.im,sq_nonneg t.im]
  unfold weightedError
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  calc
    _ ≤ 2*(K1*(1+|s.im|)^2*(1+|t.im|)^2)*E+(K2*(1+|s.im|)*(1+|t.im|))*E := by gcongr
    _ ≤ 2*(K1*(1+|s.im|)^2*(1+|t.im|)^2)*E+(K2*(1+|s.im|)^2*(1+|t.im|)^2)*E := by gcongr
    _ = _ := by ring

end
end GouParityError
