import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerSmall
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerGlobalBound
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ZetaCrude
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaCrude
open scoped Topology
open Complex Real Set
open GouMainAnalytic GouReciprocalKernel GouEulerKernel
namespace GouKernelUniform
noncomputable section

theorem zeta_line {a:ℝ} (ha:1/2 ≤ a) (ha1:a<1) : ∃C:ℝ,0<C ∧ ∀w:ℂ,w.re=a →
    ‖riemannZeta w‖ ≤ C*(1+|w.im|)^3 := by
  obtain ⟨K,hK,hb⟩:=GouZetaCrude.zetaReg_bound
  refine ⟨K/(1-a),by positivity,?_⟩
  intro w hw
  have hw0:w≠0:=by intro he; simp [he] at hw; linarith
  have hw1:w≠1:=by intro he; simp [he] at hw; linarith
  have he:zetaReg w=(w-1)*riemannZeta w:=by
    simpa [R,Z,finiteEuler] using R_eq 1 hw0 hw1
  have hh:=hb w (by linarith) (by linarith)
  rw [he,norm_mul] at hh
  have hn:1-a ≤ ‖w-1‖:=by
    have h:=Complex.abs_re_le_norm (w-1)
    rw [Complex.sub_re,Complex.one_re,hw,abs_of_neg (by linarith)] at h
    linarith
  have hm: (1-a)*‖riemannZeta w‖ ≤ K*(1+|w.im|)^3:=
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0<1-a by linarith)).mpr
  convert hm using 1 <;> ring

theorem kernel_bound {η ε:ℝ} (hη:0<η) (hη1:η ≤ 1/16) (hε:0<ε) : ∃C:ℝ,0<C ∧
    ∀q:ℕ,0<q → ∀s t:ℂ,s.re=1/2+η → t.re=1/2+η →
      ‖GouReflectedKernel.kernel q s t‖ ≤ C*(q:ℝ)^ε*(1+|s.im+t.im|)^3 := by
  obtain ⟨A,hA,hz⟩:=zeta_line (a:=1-2*η) (by linarith) (by linarith)
  obtain ⟨B,hB,hb⟩:=GouEulerSmall.bounds (ε:=ε/3) (by positivity)
  let P:=GouEulerGlobalBound.productConstant (2*η)
  have hP:0<P:=Real.exp_pos _
  refine ⟨A*B^3*P,by positivity,?_⟩
  intro q hq s t hs ht
  let z:=s+t-1
  have hzre:z.re=2*η:=by dsimp [z]; simp only [Complex.sub_re,Complex.add_re,Complex.one_re,hs,ht]; ring
  have hw:(1-z).re=1-2*η:=by simp [hzre]
  have hF:‖FP q z‖ ≤ P:=GouEulerGlobalBound.FP_bound (by positivity) q (by rw [hzre])
  have hE:‖finiteEuler q (1-z)‖ ≤ B*(q:ℝ)^(ε/3):=(hb q hq).1 _ (by rw [hw]; linarith)
  have hI:‖(finiteEuler q 1)⁻¹‖ ≤ B*(q:ℝ)^(ε/3):=(hb q hq).2
  rw [GouEulerKernel.kernel_eq q hq.ne' s t (by simp only [Complex.add_re,hs,ht]; linarith)]
  change ‖riemannZeta (1-z)*finiteEuler q (1-z)*FP q z/(finiteEuler q 1)^2‖ ≤ _
  rw [div_eq_mul_inv,← inv_pow,norm_mul,norm_mul,norm_mul,norm_pow]
  have hp:((q:ℝ)^(ε/3))^3=(q:ℝ)^ε:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg q)]
    congr 1
    ring
  have him:|(1-z).im|=|s.im+t.im|:=by simp only [z,Complex.sub_im,Complex.add_im,Complex.one_im,sub_zero,zero_sub,abs_neg]
  calc
    _ ≤ (A*(1+|(1-z).im|)^3)*(B*(q:ℝ)^(ε/3))*P*(B*(q:ℝ)^(ε/3))^2 := by
      gcongr
      exact hz _ hw
    _ = _ := by rw [him]; calc
      _ = (A*B^3*P)*((q:ℝ)^(ε/3))^3*(1+|s.im+t.im|)^3 := by ring
      _ = _ := by rw [hp]

theorem conductor_power {q:ℕ} (hq:0<q) {z:ℂ} (hz0:1/2 ≤ z.re) (hz1:z.re ≤ 3/4) :
    ‖((q:ℂ)/(Real.pi:ℂ))^(1/2-z)‖ ≤ 4 := by
  have hq1:1 ≤ (q:ℝ):=by exact_mod_cast hq
  have hqp:0<(q:ℝ)/Real.pi:=div_pos (by positivity) Real.pi_pos
  rw [← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.norm_cpow_eq_rpow_re_of_pos hqp]
  have hre:((1/2:ℂ)-z).re=1/2-z.re:=by simp
  rw [hre]
  by_cases hb:1 ≤ (q:ℝ)/Real.pi
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)).trans (by norm_num)
  · have hh:=Real.rpow_le_rpow_of_exponent_ge hqp (le_of_not_ge hb) (show (-1:ℝ) ≤ 1/2-z.re by linarith)
    rw [Real.rpow_neg_one,inv_div] at hh
    exact hh.trans ((div_le_self Real.pi_pos.le hq1).trans Real.pi_lt_four.le)

theorem X_bound (e:ℕ) (he:e ≤ 1) : ∃C:ℝ,0<C ∧ ∀q:ℕ,0<q → ∀s:ℂ,
    1/2 ≤ s.re → s.re ≤ 3/4 → ‖X q e s‖ ≤ C*(1+|s.im|)^2 := by
  obtain ⟨K,hK,hb⟩:=GouGammaCrude.gammaRatio_bound e he
  refine ⟨4*K,by positivity,?_⟩
  intro q hq s hs0 hs1
  have heq:X q e s=((q:ℂ)/(Real.pi:ℂ))^(1/2-s)*GouGammaCrude.gammaRatio e s:=by unfold X GouGammaCrude.gammaRatio; ring
  rw [heq,norm_mul]
  calc
    _ ≤ 4*(K*(1+|s.im|)^2) := mul_le_mul (conductor_power hq hs0 hs1) (hb s (by linarith) hs1) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end
end GouKernelUniform
