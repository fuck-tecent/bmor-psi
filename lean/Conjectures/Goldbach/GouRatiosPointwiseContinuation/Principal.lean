import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PrimitiveApprox
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouSmoothedBounds GouMellinSelector GouAveraging GouMainContours GouContourIntegrand GouSelectorTransform GouInductionError
namespace GouPrincipal
noncomputable section

theorem prim_two_empty : (Finset.univ.filter (fun χ:DirichletCharacter ℂ 2=>χ.IsPrimitive))=∅ := by
  have hc:Fintype.card (DirichletCharacter ℂ 2)=1:=by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    norm_num
  letI:Subsingleton (DirichletCharacter ℂ 2):=Fintype.card_le_one_iff_subsingleton.mp (by rw [hc])
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro χ hχ
  exact (GouRatioBounds.primitive_nontrivial (by norm_num : 1<2) (Finset.mem_filter.mp hχ).2) (Subsingleton.elim χ 1)

theorem pairs_two (z:ℂ):pairs 2 z=0 := by rw [pairs_eq,prim_two_empty,Finset.sum_empty]
theorem count_two:GouConductorProjection.count 2=0 := by rw [GouConductorDecomposition.count_eq,prim_two_empty,Finset.card_empty]

theorem pairs_one (z:ℂ):pairs 1 z=smoothedTwist (1:DirichletCharacter ℂ 1) z^2 := by
  rw [pairs_eq]
  have hp (χ:DirichletCharacter ℂ 1):χ.IsPrimitive:=by rw [Subsingleton.elim χ 1]; exact DirichletCharacter.conductor_one
  simp only [hp,Finset.filter_true]
  rw [Fintype.sum_subsingleton (fun χ:DirichletCharacter ℂ 1=>χ (-1)*smoothedTwist χ z*smoothedTwist χ⁻¹ z) (1:DirichletCharacter ℂ 1)]
  simp [pow_two]

theorem principal_average {N:ℝ} (hN:0<N):
    GouAveraging.average (fun p=>((scaled N (freq p))⁻¹)^2)=(N:ℂ)^2*M 1 := by
  have he (p:ℝ×ℝ):((scaled N (freq p))⁻¹)^2=(N:ℂ)^2*(GouLaplaceDecay.rate (freq p))^(-(2:ℂ)):=by
    have hh:=GouMellinLaplace.scaled_power hN (freq p) (2:ℂ)
    simpa only [Complex.cpow_neg,Complex.cpow_ofNat,inv_pow] using hh
  have hm:M 1=GouMellinUniform.mixing 2:=by
    rw [M_eq (by norm_num)]
    norm_num [Complex.Gamma_add_one]
  rw [hm]
  unfold GouAveraging.average GouMellinUniform.mixing
  simp_rw [he]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by unfold phase; ring

theorem principal_error (hGRH:GouRatioBounds.GRH):
    ∃C:ℝ,0<C ∧ ∀N:ℝ,32≤N →
      ‖GouAveraging.average (fun p=>pairs 1 (scaled N (freq p)))-(N:ℂ)^2*M 1‖≤C*N^(3/2:ℝ) := by
  obtain ⟨B,hB,hb⟩:=primitive_scaled_bound hGRH
  let K:=B*(Real.log 4+2)
  have hK:0<K:=by dsimp [K]; positivity
  refine ⟨Real.exp 20*(K*(2+K)),by positivity,?_⟩
  intro N hN
  have hN0:0<N:=by linarith
  have hc:Continuous (fun p:ℝ×ℝ=>pairs 1 (scaled N (freq p))):=by
    simp_rw [pairs_one]
    exact ((continuous_smoothed 1 (1:DirichletCharacter ℂ 1) hN).comp (by unfold freq; fun_prop)).pow 2
  have hp:Continuous (fun p:ℝ×ℝ=>((scaled N (freq p))⁻¹)^2):=by
    apply Continuous.pow
    apply Continuous.inv₀ (by unfold scaled GouLaplaceDecay.rate freq; fun_prop)
    intro p he
    have hh:=scaled_re hN0 (freq p)
    rw [he] at hh
    have : 0<(20:ℝ)/N:=by positivity
    norm_num at hh
    linarith
  rw [← principal_average hN0,GouAveraging.average_sub hc hp]
  have hbound:∀ᵐp∂box,‖pairs 1 (scaled N (freq p))-((scaled N (freq p))⁻¹)^2‖≤K*(2+K)*N^(3/2:ℝ):=by
    filter_upwards [freq_bound_ae] with p hfreq
    have hs:‖smoothedTwist (1:DirichletCharacter ℂ 1) (scaled N (freq p))-(scaled N (freq p))⁻¹‖≤K*N^(1/2:ℝ):=by
      have hh:=hb 1 1 DirichletCharacter.conductor_one N (freq p) hN hfreq
      simpa only [ite_true,Nat.cast_one,mul_one,one_mul,K,mul_assoc,mul_comm,mul_left_comm] using hh
    have hz:‖(scaled N (freq p))⁻¹‖≤N:=by
      simpa only [ite_true] using principal_norm (1:DirichletCharacter ℂ 1) DirichletCharacter.conductor_one hN hfreq
    rw [pairs_one]
    have hh:=product_difference (show 0≤K*N^(1/2:ℝ) by positivity) (show 0≤N by linarith) hs hs hz hz
    have hhalf:N^(1/2:ℝ)≤N:=by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤N) (by norm_num : (1/2:ℝ)≤1)
    have hpow:N^(1/2:ℝ)*N=N^(3/2:ℝ):=by
      calc
        N^(1/2:ℝ)*N=N^(1/2:ℝ)*N^(1:ℝ):=by rw [Real.rpow_one]
        _=N^((1/2:ℝ)+1):=(Real.rpow_add hN0 _ _).symm
        _=N^(3/2:ℝ):=by norm_num
    calc
      _ ≤ (K*N^(1/2:ℝ))*(2*N+K*N^(1/2:ℝ)):=by simpa only [pow_two] using hh
      _ ≤ (K*N^(1/2:ℝ))*(2*N+K*N):=by gcongr
      _ = _:=by rw [show (K*N^(1/2:ℝ))*(2*N+K*N)=K*(2+K)*(N^(1/2:ℝ)*N) by ring,hpow]
  exact (average_bound hbound).trans_eq (by ring)

theorem principal_line_bound {η:ℝ} (hη:0<η) (hη1:η≤1/16):
    ∃C:ℝ,0<C ∧ ∀N:ℝ,1≤N → ‖line N (2*η) 1‖≤C*N^(2*η) := by
  let f:ℝ→ℂ:=fun y=>integrand 1 1 (((2*η:ℝ):ℂ)+(y:ℂ)*I)
  have hi:Integrable f:=integrand_vertical (by positivity) (by linarith) (by linarith) le_rfl 1
  let c:ℂ:=((1/(2*Real.pi):ℝ):ℂ)
  refine ⟨1+‖c‖*(∫y:ℝ,‖f y‖),by have := integral_nonneg (μ:=(volume:Measure ℝ)) (fun y=>norm_nonneg (f y)); positivity,?_⟩
  intro N hN
  have hN0:0<N:=by linarith
  have hpoint (y:ℝ):‖integrand N 1 (((2*η:ℝ):ℂ)+(y:ℂ)*I)‖=N^(2*η)*‖f y‖:=by
    simp only [f,integrand,Complex.ofReal_one,Complex.one_cpow,one_mul]
    rw [mul_assoc,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  change ‖c*(∫y:ℝ,integrand N 1 (((2*η:ℝ):ℂ)+(y:ℂ)*I))‖≤_
  rw [norm_mul]
  calc
    _ ≤ ‖c‖*(∫y:ℝ,‖integrand N 1 (((2*η:ℝ):ℂ)+(y:ℂ)*I)‖):=mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = ‖c‖*(N^(2*η)*(∫y:ℝ,‖f y‖)):=by simp_rw [hpoint]; rw [integral_const_mul]
    _ ≤ _:=by nlinarith [Real.rpow_nonneg hN0.le (2*η)]

end
end GouPrincipal
