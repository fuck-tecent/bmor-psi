import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P084

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   Eisenstein.EntireMellinProfile
   Eisenstein.RamifiedValuation
   Eisenstein.SourceCuspKernels
-/

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics

open Filter
open MulChar AddChar
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical

namespace CubicEisenstein
open scoped BigOperators Classical
open MeasureTheory
open Finset AddChar MulChar EisensteinEmbedding

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss

lemma finite_mellin_entire {ι : Type*} [Fintype ι] (f : ι→ℝ→ℂ) (weight : ι→ℂ)
    (hf : ∀i,(∀s:ℂ,MellinConvergent (f i) s) ∧ Differentiable ℂ (mellin (f i))) :
    (∀s:ℂ,MellinConvergent (fun v=>∑i,weight i*f i v) s) ∧
      Differentiable ℂ (mellin (fun v=>∑i,weight i*f i v)) := by
  have hs (s : ℂ) (i : ι) : MellinConvergent (fun v=> weight i*f i v) s := by
    simpa only [smul_eq_mul] using (hf i).1 s |>.const_smul (weight i)
  have hsi (s : ℂ) (i : ι) : IntegrableOn (fun v:ℝ=>(v:ℂ)^(s-1)*(weight i*f i v)) (Set.Ioi 0) := by
    simpa only [MellinConvergent,smul_eq_mul] using hs s i
  have he (s : ℂ) : mellin (fun v=>∑i,weight i*f i v) s=∑i,weight i*mellin (f i) s := by
    unfold mellin
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i hi=> hsi s i)]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [mellin,smul_eq_mul] using mellin_const_smul (f i) s (weight i)
  constructor
  · intro s
    change IntegrableOn (fun v:ℝ=>(v:ℂ)^(s-1)*(∑i,weight i*f i v)) (Set.Ioi 0)
    simpa only [IntegrableOn,Finset.mul_sum] using integrable_finsetSum Finset.univ (fun i hi=> hsi s i)
  · rw [show mellin (fun v=>∑i,weight i*f i v)=(fun s=>∑i,weight i*mellin (f i) s) from funext he]
    exact Differentiable.fun_sum (fun i hi=>(hf i).2.const_mul (weight i))

lemma thetaTwistedCuspProfile_mellin_entire (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] :
    (∀s:ℂ,MellinConvergent (thetaTwistedCuspProfile Ψ c hc) s) ∧
      Differentiable ℂ (mellin (thetaTwistedCuspProfile Ψ c hc)) := by
  apply finite_mellin_entire
  intro h
  have he : thetaFourierTranslation c h=(-3:ℂ)*eisEmbedding (Quotient.out h)/eisEmbedding c := by
    rw [thetaFourierTranslation,TraceLambdaPhase.eisLam_sq]
  rw [he]
  exact conjugateSource_finite_twist_cusp_mellin_entire (Quotient.out h) c hc

theorem completedBesselProfile_mellin_entire_of_periodic
    (Ψ : ActualEisensteinCubic.O→*ℂ) (Q : Ideal ActualEisensteinCubic.O) (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c : ActualEisensteinCubic.O) (hc : c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (hcQ : Ideal.span {c}≤ Ideal.span {(9:ActualEisensteinCubic.O)}*Q) :
    (∀s:ℂ,MellinConvergent (completedBesselProfile Ψ thetaBesselScale) s) ∧
      Differentiable ℂ (mellin (completedBesselProfile Ψ thetaBesselScale)) := by
  have hf := thetaTwistedCuspProfile_mellin_entire Ψ c hc
  have he (v : ℝ) (hv : 0< v) :
      thetaDerivativeScalar⁻¹*thetaTwistedCuspProfile Ψ c hc v=
        completedBesselProfile Ψ thetaBesselScale v := by
    rw [thetaTwistedCuspProfile_eq_completedBesselProfile Ψ Q hΨ c hc hcQ v hv,
      ←mul_assoc,inv_mul_cancel₀ thetaDerivativeScalar_ne_zero,one_mul]
  have hm (s : ℂ) : mellin (completedBesselProfile Ψ thetaBesselScale) s=
      thetaDerivativeScalar⁻¹*mellin (thetaTwistedCuspProfile Ψ c hc) s := by
    have hmul := mellin_const_smul (thetaTwistedCuspProfile Ψ c hc) s thetaDerivativeScalar⁻¹
    simp only [smul_eq_mul] at hmul
    rw [←hmul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    simp only [smul_eq_mul,he v hv]
  constructor
  · intro s
    have hi := (hf.1 s).const_smul thetaDerivativeScalar⁻¹
    apply hi.congr_fun _ measurableSet_Ioi
    intro v hv
    simp only [smul_eq_mul,he v hv]
  · rw [show mellin (completedBesselProfile Ψ thetaBesselScale)=
      (fun s=> thetaDerivativeScalar⁻¹*mellin (thetaTwistedCuspProfile Ψ c hc) s) from funext hm]
    exact hf.2.const_mul _

theorem completedBesselProfile_mellin_entire
    (Ψ : ActualEisensteinCubic.O→*ℂ) (Q : Ideal ActualEisensteinCubic.O) (hQ : Q≠⊥)
    (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ) :
    (∀s:ℂ,MellinConvergent (completedBesselProfile Ψ (1/Real.sqrt 27)) s) ∧
      Differentiable ℂ (mellin (completedBesselProfile Ψ (1/Real.sqrt 27))) := by
  have h9 : (Ideal.span {(9:ActualEisensteinCubic.O)} : Ideal ActualEisensteinCubic.O)≠⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  have hN : Ideal.span {(9:ActualEisensteinCubic.O)}*Q≠⊥ := fun hz=>(Ideal.mul_eq_bot.mp hz).elim h9 hQ
  let c := ConcretePrimeRowBridge.idealGenerator (Ideal.span {(9:ActualEisensteinCubic.O)}*Q)
  have hc : c≠0 := ConcretePrimeRowBridge.idealGenerator_ne_zero _ hN
  let : Finite (ActualEisensteinCubic.O⧸Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (ActualEisensteinCubic.O⧸Ideal.span {c}) := Fintype.ofFinite _
  have hcQ : Ideal.span {c}≤ Ideal.span {(9:ActualEisensteinCubic.O)}*Q := by
    rw [ConcretePrimeRowBridge.span_idealGenerator]
  simpa only [thetaBesselScale_eq] using
    completedBesselProfile_mellin_entire_of_periodic Ψ Q hΨ c hc hcQ

end CubicEisenstein

namespace CompletedGauss
open Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

lemma mellin_eq_of_positive_eq (F G : ℝ→ℂ) (hFG : ∀v : ℝ,0< v→F v=G v) (s : ℂ) :
    mellin F s=mellin G s := by
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [hFG v hv]

lemma continuedBesselDirichlet_finite_sum {ι : Type*} [Fintype ι]
    (F : ι→ℝ→ℂ) (w : ι→ℂ) (q : ℝ) (s : ℂ)
    (hF : ∀i,MellinConvergent (F i) (2*s)) :
    continuedBesselDirichlet (fun v=>∑i,w i*F i v) q s=
      ∑i,w i*continuedBesselDirichlet (F i) q s := by
  have hi (i : ι) : IntegrableOn (fun v : ℝ=>(v:ℂ)^(2*s-1)*(w i*F i v)) (Set.Ioi 0) := by
    simpa only [MellinConvergent,smul_eq_mul] using (hF i).const_smul (w i)
  have hm : mellin (fun v=>∑i,w i*F i v) (2*s)=∑i,w i*mellin (F i) (2*s) := by
    unfold mellin
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i _=> hi i)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mellin,smul_eq_mul] using mellin_const_smul (F i) (2*s) (w i)
  rw [continuedBesselDirichlet,hm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold continuedBesselDirichlet
  ring

lemma besselSmoothingIntegrand_finite_sum {ι : Type*} [Fintype ι]
    (F : ℝ→ℂ) (G : ι→ℝ→ℂ) (w : ι→ℂ)
    (hFG : ∀v : ℝ,0< v→F v=∑i,w i*G i v)
    (q : ℝ) (V : ℝ→ℂ) (X : ℝ) (s : ℂ)
    (hG : ∀i,MellinConvergent (G i) (2*s)) :
    besselSmoothingIntegrand F q V X s=
      ∑i,w i*besselSmoothingIntegrand (G i) q V X s := by
  have hm := mellin_eq_of_positive_eq F (fun v=>∑i,w i*G i v) hFG (2*s)
  have hd : continuedBesselDirichlet F q s=
      continuedBesselDirichlet (fun v=>∑i,w i*G i v) q s := by
    simp only [continuedBesselDirichlet,hm]
  rw [besselSmoothingIntegrand,hd,continuedBesselDirichlet_finite_sum G w q s hG,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold besselSmoothingIntegrand
  ring

theorem besselSmoothingIntegrand_finite_integrable {ι : Type*} [Fintype ι]
    (F : ℝ→ℂ) (G : ι→ℝ→ℂ) (w : ι→ℂ)
    (hFG : ∀v : ℝ,0< v→F v=∑i,w i*G i v)
    (q : ℝ) (V : ℝ→ℂ) (X σ : ℝ)
    (hG : ∀i,∀t : ℝ,MellinConvergent (G i) (2*((σ:ℂ)+t*Complex.I)))
    (hi : ∀i,Integrable (fun t : ℝ=> besselSmoothingIntegrand (G i) q V X ((σ:ℂ)+t*Complex.I))) :
    Integrable (fun t : ℝ=> besselSmoothingIntegrand F q V X ((σ:ℂ)+t*Complex.I)) := by
  have hsum := integrable_finsetSum Finset.univ (fun i _=>(hi i).const_mul (w i))
  apply hsum.congr
  filter_upwards with t
  exact (besselSmoothingIntegrand_finite_sum F G w hFG q V X _ (fun i=> hG i t)).symm

end CompletedGauss

open Filter MeasureTheory
open scoped BigOperators Classical Topology MatrixGroups

namespace CubicEisenstein

section
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CompletedGauss

def unramifiedResidualCoefficient (h:ActualEisensteinCubic.O) :ℂ:=cubicBesselNormalizer h*unramifiedGaussResidue h

lemma primeCubicGauss_two_norm (p:ActualEisensteinCubic.O) (hp:Prime p) (hpp:lambda^2∣p-1)
    (h:ActualEisensteinCubic.O) (hph:¬p∣h) : ‖primeCubicGauss p hp hpp 2 h‖=‖eisEmbedding p‖ := by
  have he:=congrArg norm (primeCubicGauss_one_mul_two p hp hpp h hph)
  rw [norm_mul,primeCubicGauss_two_eq_star,norm_star,Complex.norm_natCast] at he
  have hn:=eisEmbedding_norm_sq_eq_absNorm_span p
  have hg:0≤‖primeCubicGauss p hp hpp 1 h‖:=norm_nonneg _
  have hr:0≤‖eisEmbedding p‖:=norm_nonneg _
  rw [primeCubicGauss_two_eq_star,norm_star]
  nlinarith

lemma unramifiedResidualCoefficient_prime_factor (p:ActualEisensteinCubic.O) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:ActualEisensteinCubic.O) (hph:¬p∣h) :
    unramifiedResidualCoefficient (h*p)=
      (primeCubicGauss p hp hpp 2 h/(‖eisEmbedding p‖:ℂ))*unramifiedResidualCoefficient h := by
  rw [unramifiedResidualCoefficient,cubicBesselNormalizer_mul,
    unramifiedGaussResidue_prime_factor p hp hpp h hph,unramifiedResidualCoefficient]
  calc
    _=((‖eisEmbedding p‖:ℂ)^(1/3:ℂ)*(Ideal.absNorm (Ideal.span {p}):ℂ)^(-(2/3:ℂ)))*
      primeCubicGauss p hp hpp 2 h*(cubicBesselNormalizer h*unramifiedGaussResidue h):=by ring
    _=_:=by rw [prime_normalizer_powers p hp.ne_zero]; ring

lemma unramifiedResidualCoefficient_prime_norm (p:ActualEisensteinCubic.O) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:ActualEisensteinCubic.O) (hph:¬p∣h) :
    ‖unramifiedResidualCoefficient (h*p)‖=‖unramifiedResidualCoefficient h‖ := by
  rw [unramifiedResidualCoefficient_prime_factor p hp hpp h hph,norm_mul,norm_div,
    primeCubicGauss_two_norm p hp hpp h hph,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)),one_mul]

theorem unramifiedGaussResidue_primary_cube (b:ActualEisensteinCubic.O) (hb:b≠0)
    (hbp:lambda^2∣b-1) (h:ActualEisensteinCubic.O) :
    unramifiedGaussResidue (h*b^3)=unramifiedGaussResidue h := by
  obtain ⟨s,hs,hpr⟩:=exists_primary_prime_factorization b hb hbp
  rw [←hs]
  clear hs hb hbp b
  induction s using Multiset.induction_on generalizing h with
  | empty=> simp
  | @cons p s ih=>
    have hp:=hpr p (Multiset.mem_cons_self _ _)
    have hs:∀q∈s,Prime q∧lambda^2∣q-1:=fun q hq=> hpr q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons,show h*(p*s.prod)^3=(h*s.prod^3)*p^3 by ring,
      unramifiedGaussResidue_prime_cube p hp.1 hp.2]
    exact ih h hs

lemma unramifiedResidualCoefficient_primary_cube (b:ActualEisensteinCubic.O) (hb:b≠0)
    (hbp:lambda^2∣b-1) (h:ActualEisensteinCubic.O) :
    unramifiedResidualCoefficient (h*b^3)=
      (‖eisEmbedding b‖:ℂ)*unramifiedResidualCoefficient h := by
  rw [unramifiedResidualCoefficient,cubicBesselNormalizer_mul_cube h b hb,
    unramifiedGaussResidue_primary_cube b hb hbp h,unramifiedResidualCoefficient]
  ring

theorem unramifiedResidualCoefficient_prime_product_norm {ι:Type*}
    (s:Finset ι) (p:ι→ActualEisensteinCubic.O) (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j))
    (h:ActualEisensteinCubic.O) (hph:∀i∈s,¬p i∣h) :
    ‖unramifiedResidualCoefficient (h*(∏i∈s,p i))‖=‖unramifiedResidualCoefficient h‖ := by
  classical
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert i s hi ih=>
    have hpi:=hp i (Finset.mem_insert_self _ _)
    have hpri:=hprimary i (Finset.mem_insert_self _ _)
    have hps:∀j∈s,Prime (p j):=fun j hj=> hp j (Finset.mem_insert_of_mem hj)
    have hprs:∀j∈s,lambda^2∣p j-1:=fun j hj=> hprimary j (Finset.mem_insert_of_mem hj)
    have hcpi:IsCoprime (p i) (∏j∈s,p j):=IsCoprime.prod_right (fun j hj=>
      hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (by intro he;subst j;exact hi hj))
    have hpb:¬p i∣h*(∏j∈s,p j):=by
      intro hd
      rcases hpi.dvd_mul.mp hd with hd|hd
      · exact hph i (Finset.mem_insert_self _ _) hd
      · exact hpi.not_isUnit (hcpi.isUnit_of_dvd hd)
    rw [Finset.prod_insert hi,show h*(p i*(∏j∈s,p j))=(h*(∏j∈s,p j))*p i by ring,
      unramifiedResidualCoefficient_prime_norm (p i) hpi hpri _ hpb]
    exact ih hps hprs (fun j hj k hk hjk=> hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
      (fun j hj=> hph j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 1200000 in
theorem unramifiedResidualCoefficient_squarefree_cube_norm (I J:Ideal ActualEisensteinCubic.O)
    (hI:primaryGenerator I≠0) (hJ:primaryGenerator J≠0) (hsq:Squarefree I)
    (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖unramifiedResidualCoefficient ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)‖=
      ‖eisEmbedding (primaryGenerator J)‖*‖unramifiedResidualCoefficient (u.val*lambda^m)‖ := by
  rw [unramifiedResidualCoefficient_primary_cube _ hJ (primaryGenerator_spec J hJ).2,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine congrArg (‖eisEmbedding (primaryGenerator J)‖ * ·) ?_
  rw [primaryGenerator_squarefree_support I hI hsq]
  apply unramifiedResidualCoefficient_prime_product_norm
  · exact fun P hP=> primaryPrime_isPrime_of_mem I P hI hP
  · exact fun P hP=>(primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2
  · exact primaryPrime_support_coprime I hI
  · intro P hP hd
    have hp:=primaryPrime_isPrime_of_mem I P hI hP
    have hpp:lambda^2∣primaryPrime P-1:=
      (primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2
    have hc:IsCoprime (u.val*lambda^m) (primaryPrime P):=
      (ramified_primary_coprime u m _ hpp).of_mul_left_right
    exact hp.not_isUnit (hc.symm.isUnit_of_dvd hd)

end

section
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal

def threeRamifiedUnit :ActualEisensteinCubic.Oˣ:=-(ramifiedOmegaUnit^2)
def traceRamifiedUnit :ActualEisensteinCubic.Oˣ:=-ramifiedOmegaUnit

lemma three_eq_ramifiedUnit : (3:ActualEisensteinCubic.O)=(threeRamifiedUnit:ActualEisensteinCubic.O)*lambda^2 := by
  have hw:omega^2=-omega-1:=by linear_combination ramified_omega_relation
  have hl:lambda^2=-3*omega:=by
    change (omega-1)^2=-3*omega
    linear_combination hw
  simp only [threeRamifiedUnit,Units.val_neg,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,hl]
  calc
    (3:ActualEisensteinCubic.O)=3*omega^3:=by rw [omega_primitive.pow_eq_one]; ring
    _=_:=by ring

lemma trace_eq_ramifiedUnit : ramifiedTraceLambda=(traceRamifiedUnit:ActualEisensteinCubic.O)*lambda := by
  have hw:=ramified_omega_relation
  simp only [traceRamifiedUnit,Units.val_neg,ramifiedOmegaUnit_val]
  change 1+2*omega=-omega*(omega-1)
  linear_combination hw

def ramifiedSixUnit (side:Bool) :RamifiedSixBranch→ActualEisensteinCubic.Oˣ
  | .inl _=> threeRamifiedUnit*ramifiedCuspRoot side
  | .inr (.inl _)=> threeRamifiedUnit*(-ramifiedCuspRoot side)⁻¹^4*(-ramifiedCuspRoot side)
  | .inr (.inr (.inl _))=> threeRamifiedUnit*(-ramifiedCuspRoot side)⁻¹^4
  | .inr (.inr (.inr j))=> threeRamifiedUnit*(-ramifiedCuspRoot side)⁻¹^4*
      ramifiedCuspScaleUnit side*traceRamifiedUnit*ramifiedOmegaUnit^j.val

def ramifiedSixPower :RamifiedSixBranch→ℕ
  | .inl _=>2
  | .inr (.inl _)=>2
  | .inr (.inr (.inl _))=>2
  | .inr (.inr (.inr _))=>3

lemma ramifiedSixPower_bounds (i:RamifiedSixBranch) : 2≤ ramifiedSixPower i ∧ ramifiedSixPower i≤3 := by
  rcases i with i|i
  · norm_num [ramifiedSixPower]
  rcases i with i|i
  · norm_num [ramifiedSixPower]
  rcases i with i|i <;> norm_num [ramifiedSixPower]

lemma unitCuspUnramifiedIndex_multiplier (u t:ActualEisensteinCubic.Oˣ) (h:ActualEisensteinCubic.O) :
    unitCuspUnramifiedIndex u t h=(3*(↑u⁻¹:ActualEisensteinCubic.O)^4*(t:ActualEisensteinCubic.O))*h := by
  unfold unitCuspUnramifiedIndex
  have ht:(t:ActualEisensteinCubic.O)*(↑t⁻¹:ActualEisensteinCubic.O)=1:=by simp
  calc
    _=(3*(↑u⁻¹:ActualEisensteinCubic.O)^4*(t:ActualEisensteinCubic.O)*h)*((t:ActualEisensteinCubic.O)*(↑t⁻¹:ActualEisensteinCubic.O)):=by ring
    _=_:=by rw [ht,mul_one]

theorem ramifiedSixIndex_multiplier (side:Bool) (h:ActualEisensteinCubic.O)
    (hf:(3:ActualEisensteinCubic.O)∣h-onceCuspScale (ramifiedCuspScaleUnit side)) (i:RamifiedSixBranch) :
    ramifiedSixIndex side h hf i=
      ((ramifiedSixUnit side i:ActualEisensteinCubic.O)*lambda^(ramifiedSixPower i))*h := by
  rcases i with i|i
  · simp only [ramifiedSixIndex,unitCuspUnramifiedIndex_multiplier,
      ramifiedSixUnit,ramifiedSixPower,Units.val_mul,Units.val_one,inv_one,one_pow]
    rw [three_eq_ramifiedUnit]
    ring
  rcases i with i|i
  · simp only [ramifiedSixIndex,unitCuspUnramifiedIndex_multiplier,
      ramifiedSixUnit,ramifiedSixPower,Units.val_mul,Units.val_pow_eq_pow_val]
    rw [three_eq_ramifiedUnit]
    ring
  rcases i with i|j
  · simp only [ramifiedSixIndex,unitCuspUnramifiedIndex_multiplier,
      ramifiedSixUnit,ramifiedSixPower,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one,mul_one]
    rw [three_eq_ramifiedUnit]
    ring
  · have hh:=onceCuspFrequencyQuotient_spec (ramifiedCuspScaleUnit side) h hf j
    change 3*((↑(-ramifiedCuspRoot side)⁻¹:ActualEisensteinCubic.O)^2*
      (onceCuspScale (ramifiedCuspScaleUnit side)*omega^j.val))^2*
      onceCuspFrequencyQuotient (ramifiedCuspScaleUnit side) h hf j=_
    calc
      _=3*(↑(-ramifiedCuspRoot side)⁻¹:ActualEisensteinCubic.O)^4*
          (onceCuspScale (ramifiedCuspScaleUnit side)*omega^j.val)*h:=by
        conv_rhs => rw [hh]
        ring
      _=_:=by
        simp only [ramifiedSixUnit,ramifiedSixPower,Units.val_mul,Units.val_pow_eq_pow_val,
          ramifiedOmegaUnit_val,onceCuspScale]
        rw [three_eq_ramifiedUnit,trace_eq_ramifiedUnit]
        ring

theorem ramifiedBesselValue_prime_power_vanish (side:Bool) (p:ActualEisensteinCubic.O) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:ActualEisensteinCubic.O) (hph:¬p∣h) (k:ℕ) (hk:k % 3=2) :
    ramifiedBesselValue side (h*p^k)=0 := by
  unfold ramifiedBesselValue
  split_ifs with hf
  · have hr:ramifiedArithmeticResidue side (h*p^k) hf=0:=by
      unfold ramifiedArithmeticResidue
      apply Finset.sum_eq_zero
      intro i hi
      rw [ramifiedSixIndex_multiplier]
      have hc:IsCoprime ((ramifiedSixUnit side i:ActualEisensteinCubic.O)*lambda^(ramifiedSixPower i)) p:=
        (ramified_primary_coprime (ramifiedSixUnit side i) (ramifiedSixPower i) p hpp).of_mul_left_right
      have hnot:¬p∣((ramifiedSixUnit side i:ActualEisensteinCubic.O)*lambda^(ramifiedSixPower i))*h:=by
        intro hd
        rcases hp.dvd_mul.mp hd with hd|hd
        · exact hp.not_isUnit (hc.symm.isUnit_of_dvd hd)
        · exact hph hd
      rw [←mul_assoc,unramifiedGaussResidue_prime_power_table p hp hpp _ hnot,hk]
      norm_num
    rw [hr,mul_zero,zero_div]
  · rfl

end

open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal

lemma ramified_norm_third (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖eisEmbedding (u.val*lambda^m)‖^(1/3:ℝ)=(3:ℝ)^((m:ℝ)/6) := by
  have hs:‖eisEmbedding (u.val*lambda^m)‖^2=(3:ℝ)^m:=by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,ramifiedElement_absNorm,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _=(‖eisEmbedding (u.val*lambda^m)‖^2)^(1/6:ℝ):=by
      rw [←Real.rpow_natCast_mul (norm_nonneg _)]
      congr 1
      norm_num
    _=((3:ℝ)^m)^(1/6:ℝ):=by rw [hs]
    _=(3:ℝ)^((m:ℝ)/6):=by
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3)]
      congr 1
      ring

lemma cubicBesselNormalizer_ramified_mul_norm (h:ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖cubicBesselNormalizer (h*(u.val*lambda^m))‖=
      ‖cubicBesselNormalizer h‖*(3:ℝ)^((m:ℝ)/6) := by
  have hp:0<‖eisEmbedding (u.val*lambda^m)‖:=
    norm_pos_iff.mpr (eisEmbedding_ne_zero (ramifiedElement_ne_zero u m))
  rw [cubicBesselNormalizer_mul,norm_mul]
  have he:=Complex.norm_cpow_eq_rpow_re_of_pos hp (1/3:ℂ)
  have hre:(1/3:ℂ).re=(1/3:ℝ):=by norm_num
  rw [hre,ramified_norm_third] at he
  rw [he]
  ring

def unramifiedCoefficientBaseBound :ℝ:=
  ‖cubicBesselNormalizer 1‖*ramifiedResidueFamilyMass 1

lemma unramifiedCoefficientBaseBound_nonneg :0≤ unramifiedCoefficientBaseBound:=
  mul_nonneg (norm_nonneg _) (ramifiedResidueFamilyMass_nonneg _)

lemma unramifiedResidualCoefficient_ramified_bound (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖unramifiedResidualCoefficient (u.val*lambda^m)‖≤
      unramifiedCoefficientBaseBound*(3:ℝ)^((m:ℝ)/6) := by
  have hc:‖cubicBesselNormalizer (u.val*lambda^m)‖=
      ‖cubicBesselNormalizer 1‖*(3:ℝ)^((m:ℝ)/6):=by
    simpa only [one_mul] using cubicBesselNormalizer_ramified_mul_norm 1 u m
  rw [unramifiedResidualCoefficient,norm_mul,hc,unramifiedCoefficientBaseBound]
  have he:=mul_le_mul_of_nonneg_left (unramifiedGaussResidue_unit_lambda_norm_le u m)
    (mul_nonneg (norm_nonneg (cubicBesselNormalizer 1)) (Real.rpow_nonneg (show (0:ℝ)≤3 by norm_num) ((m:ℝ)/6)))
  exact he.trans_eq (by ring)

theorem unramifiedResidualCoefficient_squarefree_cube_bound (I J:Ideal ActualEisensteinCubic.O)
    (hI:CompletedGauss.primaryGenerator I≠0) (hJ:CompletedGauss.primaryGenerator J≠0) (hsq:Squarefree I)
    (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖unramifiedResidualCoefficient ((u.val*lambda^m)*CompletedGauss.primaryGenerator I*
      (CompletedGauss.primaryGenerator J)^3)‖≤
      unramifiedCoefficientBaseBound*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (CompletedGauss.primaryGenerator J)‖ := by
  rw [unramifiedResidualCoefficient_squarefree_cube_norm I J hI hJ hsq u m]
  exact (mul_le_mul_of_nonneg_left (unramifiedResidualCoefficient_ramified_bound u m)
    (norm_nonneg _)).trans_eq (by ring)

end CubicEisenstein

open Filter MeasureTheory
open scoped BigOperators Classical Topology MatrixGroups

namespace CubicEisenstein
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CompletedGauss

lemma ramifiedSixWeight_norm_le_one (side:Bool) (h:ActualEisensteinCubic.O)
    (hf:(3:ActualEisensteinCubic.O)∣h-onceCuspScale (ramifiedCuspScaleUnit side)) (i:RamifiedSixBranch) :
    ‖ramifiedSixWeight side h hf i (4/3)‖≤1 := by
  rcases i with i|i
  · norm_num [ramifiedSixWeight,norm_mul,breveE_norm]
  rcases i with i|i
  · norm_num [ramifiedSixWeight,norm_mul,breveE_norm]
  rcases i with i|i
  · norm_num [ramifiedSixWeight,norm_mul,breveE_norm]
  · unfold ramifiedSixWeight
    dsimp only
    split_ifs
    · simp only [norm_mul,breveE_norm,mul_one]
      norm_num only [norm_inv,norm_div,norm_one,Complex.norm_ofNat]
      have hw:=ramifiedWeight_norm_scalar 1
      norm_num only [pow_one,Nat.cast_ofNat] at hw
      have hb:=ramifiedDecayRatio_lt_one.le
      nlinarith [norm_nonneg ((3:ℂ)^(-(4/3:ℂ)))]
    · simp

lemma ramifiedSixIndex_squarefree_cube (side:Bool) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (n b:ActualEisensteinCubic.O)
    (hf:(3:ActualEisensteinCubic.O)∣((u.val*lambda^m)*n*b^3)-onceCuspScale (ramifiedCuspScaleUnit side))
    (i:RamifiedSixBranch) :
    ramifiedSixIndex side ((u.val*lambda^m)*n*b^3) hf i=
      (((ramifiedSixUnit side i*u:ActualEisensteinCubic.Oˣ):ActualEisensteinCubic.O)*lambda^(ramifiedSixPower i+m))*n*b^3 := by
  rw [ramifiedSixIndex_multiplier,Units.val_mul,pow_add]
  ring

lemma ramifiedSix_normalized_term_bound (side:Bool) (I J:Ideal ActualEisensteinCubic.O)
    (hI:primaryGenerator I≠0) (hJ:primaryGenerator J≠0) (hsq:Squarefree I)
    (u:ActualEisensteinCubic.Oˣ) (m:ℕ)
    (hf:(3:ActualEisensteinCubic.O)∣((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)-
      onceCuspScale (ramifiedCuspScaleUnit side)) (i:RamifiedSixBranch) :
    ‖cubicBesselNormalizer ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)*
      unramifiedGaussResidue (ramifiedSixIndex side
        ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3) hf i)‖≤
      (unramifiedCoefficientBaseBound*(3:ℝ)^(1/2:ℝ))*(3:ℝ)^((m:ℝ)/6)*
        ‖eisEmbedding (primaryGenerator J)‖ := by
  let h:=(u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3
  let idx:=ramifiedSixIndex side h hf i
  have hc:‖cubicBesselNormalizer idx‖=
      ‖cubicBesselNormalizer h‖*(3:ℝ)^((ramifiedSixPower i:ℝ)/6):=by
    dsimp only [idx]
    rw [ramifiedSixIndex_multiplier,mul_comm]
    exact cubicBesselNormalizer_ramified_mul_norm h (ramifiedSixUnit side i) (ramifiedSixPower i)
  have hp:1≤(3:ℝ)^((ramifiedSixPower i:ℝ)/6):=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hcle:‖cubicBesselNormalizer h‖≤‖cubicBesselNormalizer idx‖:=by
    rw [hc]
    exact le_mul_of_one_le_right (norm_nonneg _) hp
  have hnorm:‖unramifiedResidualCoefficient idx‖≤
      unramifiedCoefficientBaseBound*(3:ℝ)^(((ramifiedSixPower i+m:ℕ):ℝ)/6)*
        ‖eisEmbedding (primaryGenerator J)‖:=by
    dsimp only [idx,h]
    rw [ramifiedSixIndex_squarefree_cube]
    exact unramifiedResidualCoefficient_squarefree_cube_bound I J hI hJ hsq
      (ramifiedSixUnit side i*u) (ramifiedSixPower i+m)
  have hexp:((ramifiedSixPower i+m:ℕ):ℝ)/6≤(m:ℝ)/6+1/2:=by
    have hr:(ramifiedSixPower i:ℝ)≤3:=by exact_mod_cast (ramifiedSixPower_bounds i).2
    push_cast
    linarith
  have hpow:(3:ℝ)^(((ramifiedSixPower i+m:ℕ):ℝ)/6)≤
      (3:ℝ)^((m:ℝ)/6)*(3:ℝ)^(1/2:ℝ):=by
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  calc
    _≤‖unramifiedResidualCoefficient idx‖:=by
      rw [unramifiedResidualCoefficient,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right hcle (norm_nonneg _)
    _≤ unramifiedCoefficientBaseBound*(3:ℝ)^(((ramifiedSixPower i+m:ℕ):ℝ)/6)*
        ‖eisEmbedding (primaryGenerator J)‖:=hnorm
    _≤ unramifiedCoefficientBaseBound*((3:ℝ)^((m:ℝ)/6)*(3:ℝ)^(1/2:ℝ))*
        ‖eisEmbedding (primaryGenerator J)‖:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow unramifiedCoefficientBaseBound_nonneg)
        (norm_nonneg _)
    _=_:=by ring

theorem ramifiedBesselValue_squarefree_cube_bound :
    ∃C:ℝ,0< C ∧ ∀(side:Bool) (I J:Ideal ActualEisensteinCubic.O),
      primaryGenerator I≠0→primaryGenerator J≠0→Squarefree I→∀(u:ActualEisensteinCubic.Oˣ) (m:ℕ),
      ‖ramifiedBesselValue side ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ := by
  let V:ℂ:=((9*Real.sqrt 3/2:ℝ):ℂ)
  let A:ℝ:=‖(3:ℂ)^(2/3:ℂ)‖*‖V⁻¹‖
  let B:ℝ:=unramifiedCoefficientBaseBound*(3:ℝ)^(1/2:ℝ)
  have hA:0≤ A:=mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hB:0≤ B:=mul_nonneg unramifiedCoefficientBaseBound_nonneg (Real.rpow_nonneg (by norm_num) _)
  refine ⟨1+6*A*B,by positivity,?_⟩
  intro side I J hI hJ hsq u m
  let h:=(u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3
  let D:ℝ:=B*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖
  have hD:0≤ D:=by dsimp only [D]; positivity
  unfold ramifiedBesselValue
  split_ifs with hf
  · have hs:‖cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf‖≤6*D:=by
      have he:cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf=
          ∑i:RamifiedSixBranch,ramifiedSixWeight side h hf i (4/3)*
            (cubicBesselNormalizer h*unramifiedGaussResidue (ramifiedSixIndex side h hf i)):=by
        rw [ramifiedArithmeticResidue,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he]
      calc
        _≤∑i:RamifiedSixBranch,‖ramifiedSixWeight side h hf i (4/3)*
            (cubicBesselNormalizer h*unramifiedGaussResidue (ramifiedSixIndex side h hf i))‖:=norm_sum_le _ _
        _≤∑i:RamifiedSixBranch,D:=by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (ramifiedSixWeight_norm_le_one side h hf i) (norm_nonneg _)).trans
            (by simpa only [one_mul,D,B,h] using ramifiedSix_normalized_term_bound side I J hI hJ hsq u m hf i)
        _=6*D:=by simp [RamifiedSixBranch]
    have he:‖(3:ℂ)^(2/3:ℂ)*cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf/V‖≤ A*(6*D):=by
      rw [div_eq_mul_inv,mul_assoc ((3:ℂ)^(2/3:ℂ)),norm_mul,norm_mul]
      dsimp only [A]
      nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg ((3:ℂ)^(2/3:ℂ))),norm_nonneg (V⁻¹)]
    refine he.trans ?_
    dsimp only [A,B,D]
    have hnonneg:0≤(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
    nlinarith
  · rw [norm_zero]
    positivity

end CubicEisenstein

end

end OAI

namespace OAI

noncomputable section

namespace CubicEisenstein

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics

open Filter
open MulChar AddChar
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical

section
open Filter MeasureTheory
open scoped BigOperators Classical Topology MatrixGroups

section
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CompletedGauss UniqueFactorizationMonoid

lemma ramifiedFunction_valuation_ne_two (F:ActualEisensteinCubic.O→ℂ)
    (hzero:∀(p:ActualEisensteinCubic.O),Prime p→lambda^2∣p-1→∀h:ActualEisensteinCubic.O,¬p∣h→∀k:ℕ,k % 3=2→F (h*p^k)=0)
    (I P:Ideal ActualEisensteinCubic.O) (hI:primaryGenerator I≠0) (hP:P∈normalizedFactors I)
    (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (hF:F ((u.val*lambda^m)*primaryGenerator I)≠0) :
    (normalizedFactors I).count P % 3≠2 := by
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hprime:=prime_of_normalized_factor P hP
  let p:=primaryPrime P
  have hp0:p≠0:=primaryPrime_factor_ne_zero I P hI hP
  have hps:=primaryPrime_spec P hp0
  have hp:Prime p:=primaryPrime_isPrime_of_mem I P hI (Multiset.mem_toFinset.mpr hP)
  obtain ⟨J,hJ,hnot⟩:=(FiniteMultiplicity.of_prime_left hprime hI0).exists_eq_pow_mul_and_not_dvd
  have hgen:primaryGenerator I=p^(multiplicity P I)*primaryGenerator J:=by
    calc
      _=primaryGenerator (P^(multiplicity P I)*J):=congrArg primaryGenerator hJ
      _=p^(multiplicity P I)*primaryGenerator J:=by
        rw [primaryGenerator_mul,primaryGenerator_pow]
        have he:primaryGenerator P=p:=by
          rw [←hps.2.2.1,primaryGenerator_span p hp0 hps.2.2.2]
        rw [he]
  have hgJ:primaryGenerator J≠0:=by
    intro hz
    exact hI (by rw [hgen,hz,mul_zero])
  have hpd:¬p∣primaryGenerator J:=by
    intro hd
    apply hnot
    rw [Ideal.dvd_iff_le,←hps.2.2.1,←(primaryGenerator_spec J hgJ).1,
      Ideal.span_singleton_le_span_singleton]
    exact hd
  have hbase:¬p∣(u.val*lambda^m)*primaryGenerator J:=by
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact hp.not_isUnit (((ramified_primary_coprime u m p hps.2.2.2).of_mul_left_right).symm.isUnit_of_dvd hd)
    · exact hpd hd
  have hcount:=multiplicity_eq_count_normalizedFactors (b := I) hprime.irreducible
  rw [normalize_normalized_factor P hP] at hcount
  intro hc
  have hm:(multiplicity P I) % 3=2:=by rwa [hcount]
  apply hF
  rw [hgen,show (u.val*lambda^m)*(p^(multiplicity P I)*primaryGenerator J)=
    ((u.val*lambda^m)*primaryGenerator J)*p^(multiplicity P I) by ring]
  exact hzero p hp hps.2.2.2 _ hbase _ hm

theorem ramifiedBesselValue_squarefree_cube_support (side:Bool) (h:ActualEisensteinCubic.O) (hh:h≠0)
    (hB:ramifiedBesselValue side h≠0) :
    ∃(u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=(u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3 := by
  obtain ⟨n,u,m,hn,he⟩:=exists_primary_unit_lambda_factor h hh
  let T:Ideal ActualEisensteinCubic.O:=Ideal.span {n}
  have hT:primaryGenerator T=n:=primaryGenerator_span n (primary_ne_zero n hn) hn
  have hT0:primaryGenerator T≠0:=by rw [hT]; exact primary_ne_zero n hn
  have hFT:ramifiedBesselValue side ((u.val*lambda^m)*primaryGenerator T)≠0:=by
    rw [hT,mul_comm]
    rwa [←he]
  have hv:∀P∈normalizedFactors T,(normalizedFactors T).count P % 3≠2:=by
    intro P hP
    exact ramifiedFunction_valuation_ne_two (ramifiedBesselValue side)
      (fun p hp hpp h hph k hk=> ramifiedBesselValue_prime_power_vanish side p hp hpp h hph k hk)
      T P hT0 hP u m hFT
  have hparts:=thetaParts_mul_cube T (primaryGenerator_ne_zero_ideal T hT0) hv
  have hgen:primaryGenerator T=primaryGenerator (thetaSquarefreePart T)*
      (primaryGenerator (thetaCubePart T))^3:=by
    calc
      _=primaryGenerator (thetaSquarefreePart T*thetaCubePart T^3):=congrArg primaryGenerator hparts.symm
      _=_:=by rw [primaryGenerator_mul,primaryGenerator_pow]
  have hA:primaryGenerator (thetaSquarefreePart T)≠0:=by
    intro hz
    exact hT0 (by rw [hgen,hz,zero_mul])
  have hC:primaryGenerator (thetaCubePart T)≠0:=by
    intro hz
    exact hT0 (by rw [hgen,hz,zero_pow (by decide : (3:ℕ)≠0),mul_zero])
  refine ⟨u,m,thetaSquarefreePart T,thetaCubePart T,thetaSquarefreePart_squarefree T,hA,hC,?_⟩
  rw [he,←hT,hgen]
  ring

end

section
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CompletedGauss

lemma onceCuspScale_not_three_dvd (t:ActualEisensteinCubic.Oˣ) : ¬(3:ActualEisensteinCubic.O)∣onceCuspScale t := by
  rintro ⟨z,hz⟩
  have hq:Ideal.absNorm (Ideal.span {onceCuspScale t})=3:=by
    simpa only [Fin.val_zero,pow_zero,mul_one] using onceCusp_q_absNorm t 0
  have he:=congrArg (fun x:ActualEisensteinCubic.O=> Ideal.absNorm (Ideal.span {x})) hz
  rw [hq,←Ideal.span_singleton_mul_span_singleton,map_mul,three_absNorm] at he
  omega

lemma onceCuspScale_lambda_dvd (t:ActualEisensteinCubic.Oˣ) : lambda∣onceCuspScale t := by
  refine ⟨(t:ActualEisensteinCubic.O)*(traceRamifiedUnit:ActualEisensteinCubic.O),?_⟩
  rw [onceCuspScale,trace_eq_ramifiedUnit]
  ring

theorem ramifiedBesselValue_exact_lambda_valuation (side:Bool) (h:ActualEisensteinCubic.O)
    (hb:ramifiedBesselValue side h≠0) : lambda∣h ∧ ¬lambda^2∣h := by
  have hf:(3:ActualEisensteinCubic.O)∣h-onceCuspScale (ramifiedCuspScaleUnit side):=by
    by_contra hnot
    exact hb (by simp only [ramifiedBesselValue,dite_eq_right hnot])
  have hl3:lambda∣(3:ActualEisensteinCubic.O):=
    (dvd_pow_self lambda (by decide : (2:ℕ)≠0)).trans lambda_sq_dvd_three
  constructor
  · have hd:=hl3.trans hf
    simpa only [sub_add_cancel] using dvd_add hd
      (onceCuspScale_lambda_dvd (ramifiedCuspScaleUnit side))
  · intro h2
    have h3:(3:ActualEisensteinCubic.O)∣h:=three_dvd_lambda_sq.trans h2
    have hq:(3:ActualEisensteinCubic.O)∣onceCuspScale (ramifiedCuspScaleUnit side):=by
      convert dvd_sub h3 hf using 1 ; ring
    exact onceCuspScale_not_three_dvd _ hq

theorem ramifiedBesselValue_once_squarefree_cube_support (side:Bool) (h:ActualEisensteinCubic.O)
    (hb:ramifiedBesselValue side h≠0) :
    ∃(u:ActualEisensteinCubic.Oˣ) (I J:Ideal ActualEisensteinCubic.O),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=(u.val*lambda)*primaryGenerator I*(primaryGenerator J)^3 := by
  obtain ⟨hl,hnot⟩:=ramifiedBesselValue_exact_lambda_valuation side h hb
  have hh:h≠0:=by intro hz; exact hnot (hz▸dvd_zero _)
  obtain ⟨u,m,I,J,hsq,hI,hJ,hfactor⟩:=ramifiedBesselValue_squarefree_cube_support side h hh hb
  have hm2:¬2≤ m:=by
    intro hm
    apply hnot
    rw [hfactor]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow lambda hm) _) _) _
  have hm0:m≠0:=by
    intro hm
    subst m
    rw [pow_zero,mul_one] at hfactor
    have hu:IsCoprime lambda (u:ActualEisensteinCubic.O):=⟨0,(↑u⁻¹:ActualEisensteinCubic.O),by simp⟩
    have hni:IsCoprime lambda (primaryGenerator I):=coprime_of_dvd_sub_one lambda _
      ((dvd_pow_self lambda (by decide : (2:ℕ)≠0)).trans (primaryGenerator_spec I hI).2)
    have hnj:IsCoprime lambda (primaryGenerator J):=coprime_of_dvd_sub_one lambda _
      ((dvd_pow_self lambda (by decide : (2:ℕ)≠0)).trans (primaryGenerator_spec J hJ).2)
    have hc:IsCoprime lambda h:=by rw [hfactor]; exact (hu.mul_right hni).mul_right hnj.pow_right
    exact residue_lambda_prime.not_isUnit (hc.isUnit_of_dvd hl)
  have hm:m=1:=by omega
  exact ⟨u,I,J,hsq,hI,hJ,by simpa only [hm,pow_one] using hfactor⟩

theorem ramifiedBesselValue_once_squarefree_cube_bound :
    ∃C:ℝ,0< C ∧ ∀(side:Bool) (I J:Ideal ActualEisensteinCubic.O),
      primaryGenerator I≠0→primaryGenerator J≠0→Squarefree I→∀u:ActualEisensteinCubic.Oˣ,
      ‖ramifiedBesselValue side ((u.val*lambda)*primaryGenerator I*(primaryGenerator J)^3)‖≤
        C*‖eisEmbedding (primaryGenerator J)‖ := by
  obtain ⟨C,hC,hbound⟩:=ramifiedBesselValue_squarefree_cube_bound
  refine ⟨C*(3:ℝ)^(1/6:ℝ),by positivity,?_⟩
  intro side I J hI hJ hsq u
  simpa only [pow_one,Nat.cast_one] using hbound side I J hI hJ hsq u 1

end

section
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CompletedGauss

lemma sourceResidualFourierCoefficient_prime_norm (p:ActualEisensteinCubic.O) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:ActualEisensteinCubic.O) (hph:¬p∣h) :
    ‖sourceResidualFourierCoefficient (h*p)‖=‖sourceResidualFourierCoefficient h‖ := by
  have hp9:¬p∣9*h:=by
    have ht:=ramified_prime_frequency_not_dvd h p hp hpp hph (1:ActualEisensteinCubic.Oˣ) 0
    simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using ht
  rw [sourceResidualFourierCoefficient_prime_factor p hp hpp h hph,norm_mul,norm_div,
    primeCubicGauss_two_norm p hp hpp (9*h) hp9,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)),one_mul]

theorem sourceResidualFourierCoefficient_prime_product_norm {ι:Type*}
    (s:Finset ι) (p:ι→ActualEisensteinCubic.O) (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j))
    (h:ActualEisensteinCubic.O) (hph:∀i∈s,¬p i∣h) :
    ‖sourceResidualFourierCoefficient (h*(∏i∈s,p i))‖=‖sourceResidualFourierCoefficient h‖ := by
  classical
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert i s hi ih=>
    have hpi:=hp i (Finset.mem_insert_self _ _)
    have hpri:=hprimary i (Finset.mem_insert_self _ _)
    have hps:∀j∈s,Prime (p j):=fun j hj=> hp j (Finset.mem_insert_of_mem hj)
    have hprs:∀j∈s,lambda^2∣p j-1:=fun j hj=> hprimary j (Finset.mem_insert_of_mem hj)
    have hcpi:IsCoprime (p i) (∏j∈s,p j):=IsCoprime.prod_right (fun j hj=>
      hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (by intro he;subst j;exact hi hj))
    have hpb:¬p i∣h*(∏j∈s,p j):=by
      intro hd
      rcases hpi.dvd_mul.mp hd with hd|hd
      · exact hph i (Finset.mem_insert_self _ _) hd
      · exact hpi.not_isUnit (hcpi.isUnit_of_dvd hd)
    rw [Finset.prod_insert hi,show h*(p i*(∏j∈s,p j))=(h*(∏j∈s,p j))*p i by ring,
      sourceResidualFourierCoefficient_prime_norm (p i) hpi hpri _ hpb]
    exact ih hps hprs (fun j hj k hk hjk=> hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
      (fun j hj=> hph j (Finset.mem_insert_of_mem hj))

lemma sourceResidualFourierCoefficient_ramified_bound (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖sourceResidualFourierCoefficient (u.val*lambda^m)‖≤
      (‖cubicBesselNormalizer 1‖*(9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1))*
        (3:ℝ)^((m:ℝ)/6) := by
  have hc:‖cubicBesselNormalizer (u.val*lambda^m)‖=
      ‖cubicBesselNormalizer 1‖*(3:ℝ)^((m:ℝ)/6):=by
    simpa only [one_mul] using cubicBesselNormalizer_ramified_mul_norm 1 u m
  rw [sourceResidualFourierCoefficient,norm_mul,hc]
  exact (mul_le_mul_of_nonneg_left (sourceArithmeticResidue_unit_lambda_bound u m)
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (show (0:ℝ)≤3 by norm_num) ((m:ℝ)/6)))).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
lemma sourceResidualFourierCoefficient_squarefree_cube_norm (I J:Ideal ActualEisensteinCubic.O)
    (hI:primaryGenerator I≠0) (hJ:primaryGenerator J≠0) (hsq:Squarefree I)
    (u:ActualEisensteinCubic.Oˣ) (m:ℕ) :
    ‖sourceResidualFourierCoefficient ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)‖=
      ‖eisEmbedding (primaryGenerator J)‖*‖sourceResidualFourierCoefficient (u.val*lambda^m)‖ := by
  rw [sourceResidualFourierCoefficient_primary_cube _ hJ (primaryGenerator_spec J hJ).2 _
    (mul_ne_zero (ramifiedElement_ne_zero u m) hI),norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine congrArg (‖eisEmbedding (primaryGenerator J)‖ * ·) ?_
  rw [primaryGenerator_squarefree_support I hI hsq]
  apply sourceResidualFourierCoefficient_prime_product_norm
  · exact fun P hP=> primaryPrime_isPrime_of_mem I P hI hP
  · exact fun P hP=>(primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2
  · exact primaryPrime_support_coprime I hI
  · intro P hP hd
    have hp:=primaryPrime_isPrime_of_mem I P hI hP
    have hpp:lambda^2∣primaryPrime P-1:=
      (primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2
    have hc:IsCoprime (u.val*lambda^m) (primaryPrime P):=
      (ramified_primary_coprime u m _ hpp).of_mul_left_right
    exact hp.not_isUnit (hc.symm.isUnit_of_dvd hd)

theorem sourceResidualFourierCoefficient_squarefree_cube_bound :
    ∃C:ℝ,0< C ∧ ∀(I J:Ideal ActualEisensteinCubic.O),primaryGenerator I≠0→primaryGenerator J≠0→
      Squarefree I→∀(u:ActualEisensteinCubic.Oˣ) (m:ℕ),
      ‖sourceResidualFourierCoefficient ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ := by
  let C:ℝ:=‖cubicBesselNormalizer 1‖*(9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1)
  have hC:0≤ C:=by dsimp only [C]; exact mul_nonneg (norm_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) ramifiedSourceFamilyConstant_nonneg) (ramifiedResidueFamilyMass_nonneg _))
  refine ⟨1+C,by positivity,?_⟩
  intro I J hI hJ hsq u m
  rw [sourceResidualFourierCoefficient_squarefree_cube_norm I J hI hJ hsq u m]
  have he:=mul_le_mul_of_nonneg_left (sourceResidualFourierCoefficient_ramified_bound u m)
    (norm_nonneg (eisEmbedding (primaryGenerator J)))
  have hz:0≤(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
  dsimp only [C] at *
  nlinarith

theorem three_cusp_coefficients_squarefree_cube_bound :
    ∃C:ℝ,0< C ∧ ∀(I J:Ideal ActualEisensteinCubic.O),primaryGenerator I≠0→primaryGenerator J≠0→
      Squarefree I→∀(u:ActualEisensteinCubic.Oˣ) (m:ℕ),
      ‖sourceResidualFourierCoefficient ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ ∧
      ∀side:Bool,‖ramifiedBesselValue side ((u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3)‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ := by
  obtain ⟨Cs,hCs,hs⟩:=sourceResidualFourierCoefficient_squarefree_cube_bound
  obtain ⟨Cr,hCr,hr⟩:=ramifiedBesselValue_squarefree_cube_bound
  refine ⟨Cs+Cr,by positivity,?_⟩
  intro I J hI hJ hsq u m
  have hz:0≤(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
  constructor
  · exact (hs I J hI hJ hsq u m).trans (by nlinarith)
  · intro side
    exact (hr side I J hI hJ hsq u m).trans (by nlinarith)

end

open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CompletedGauss UniqueFactorizationMonoid

lemma sourceResidualFourierCoefficient_prime_power_vanish (p:ActualEisensteinCubic.O) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:ActualEisensteinCubic.O) (hph:¬p∣h) (k:ℕ) (hk:k % 3=2) :
    sourceResidualFourierCoefficient (h*p^k)=0 := by
  rw [sourceResidualFourierCoefficient,sourceArithmeticResidue_prime_power_table p hp hpp h hph k,hk]
  norm_num

theorem sourceResidualFourierCoefficient_full_squarefree_cube_support (h:ActualEisensteinCubic.O) (hh:h≠0)
    (hB:sourceResidualFourierCoefficient h≠0) :
    ∃(u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=(u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3 := by
  obtain ⟨n,u,m,hn,he⟩:=exists_primary_unit_lambda_factor h hh
  let T:Ideal ActualEisensteinCubic.O:=Ideal.span {n}
  have hT:primaryGenerator T=n:=primaryGenerator_span n (primary_ne_zero n hn) hn
  have hT0:primaryGenerator T≠0:=by rw [hT]; exact primary_ne_zero n hn
  have hFT:sourceResidualFourierCoefficient ((u.val*lambda^m)*primaryGenerator T)≠0:=by
    rw [hT,mul_comm]
    rwa [←he]
  have hv:∀P∈normalizedFactors T,(normalizedFactors T).count P % 3≠2:=by
    intro P hP
    exact ramifiedFunction_valuation_ne_two (sourceResidualFourierCoefficient)
      (fun p hp hpp h hph k hk=> sourceResidualFourierCoefficient_prime_power_vanish p hp hpp h hph k hk)
      T P hT0 hP u m hFT
  have hparts:=thetaParts_mul_cube T (primaryGenerator_ne_zero_ideal T hT0) hv
  have hgen:primaryGenerator T=primaryGenerator (thetaSquarefreePart T)*
      (primaryGenerator (thetaCubePart T))^3:=by
    calc
      _=primaryGenerator (thetaSquarefreePart T*thetaCubePart T^3):=congrArg primaryGenerator hparts.symm
      _=_:=by rw [primaryGenerator_mul,primaryGenerator_pow]
  have hA:primaryGenerator (thetaSquarefreePart T)≠0:=by
    intro hz
    exact hT0 (by rw [hgen,hz,zero_mul])
  have hC:primaryGenerator (thetaCubePart T)≠0:=by
    intro hz
    exact hT0 (by rw [hgen,hz,zero_pow (by decide : (3:ℕ)≠0),mul_zero])
  refine ⟨u,m,thetaSquarefreePart T,thetaCubePart T,thetaSquarefreePart_squarefree T,hA,hC,?_⟩
  rw [he,←hT,hgen]
  ring

end

section
open scoped Classical BigOperators

open ActualEisensteinCubic CompletedGauss
open PrimaryIdealUnitReindex (GoodIdeal)

abbrev ThetaPrimaryCubePair :=
  {I:Ideal ActualEisensteinCubic.O // Squarefree I ∧ primaryGenerator I≠0} ×
  {J:Ideal ActualEisensteinCubic.O // primaryGenerator J≠0}

def thetaPrimaryProduct (p : ThetaPrimaryCubePair) : GoodIdeal :=
  ⟨p.1.val*p.2.val^3,by
    rw [primaryGenerator_mul,primaryGenerator_pow]
    exact mul_ne_zero p.1.property.2 (pow_ne_zero 3 p.2.property)⟩

lemma thetaPrimaryProduct_injective : Function.Injective thetaPrimaryProduct := by
  intro p q he
  have hprod : p.1.val*p.2.val^3=q.1.val*q.2.val^3 := congrArg Subtype.val he
  have h := squarefree_cube_decomposition_unique
    (primaryGenerator_ne_zero_ideal _ p.2.property)
    (primaryGenerator_ne_zero_ideal _ q.2.property) p.1.property.1 q.1.property.1 hprod
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

abbrev ThetaFullIndex := ActualEisensteinCubic.Oˣ × ℕ × ThetaPrimaryCubePair

def thetaFullFrequency (p : ThetaFullIndex) : ActualEisensteinCubic.O :=
  (p.1.val*lambda^p.2.1)*primaryGenerator p.2.2.1.val*
    (primaryGenerator p.2.2.2.val)^3

lemma thetaFullFrequency_product (p : ThetaFullIndex) :
    thetaFullFrequency p=p.1.val*(lambda^p.2.1*primaryGenerator (thetaPrimaryProduct p.2.2).val) := by
  simp only [thetaFullFrequency,thetaPrimaryProduct,primaryGenerator_mul,primaryGenerator_pow]
  ring

lemma thetaFullFrequency_ne_zero (p : ThetaFullIndex) : thetaFullFrequency p≠0 := by
  rw [thetaFullFrequency_product]
  exact mul_ne_zero p.1.ne_zero
    (mul_ne_zero (pow_ne_zero _ PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
      (thetaPrimaryProduct p.2.2).property)

lemma thetaFullFrequency_span (p : ThetaFullIndex) :
    Ideal.span {thetaFullFrequency p}=ramifiedIdeal^p.2.1*(thetaPrimaryProduct p.2.2).val := by
  rw [thetaFullFrequency_product,Ideal.span_singleton_mul_left_unit p.1.isUnit,
    lambdaFactor_generator_span]

theorem thetaFullFrequency_injective : Function.Injective thetaFullFrequency := by
  rintro ⟨u,m,p⟩ ⟨v,n,q⟩ he
  have hs := congrArg (fun x:ActualEisensteinCubic.O=> Ideal.span {x}) he
  rw [thetaFullFrequency_span,thetaFullFrequency_span] at hs
  have hmap : lambdaFactorMap (m,thetaPrimaryProduct p)=lambdaFactorMap (n,thetaPrimaryProduct q) :=
    Subtype.ext hs
  have hij := lambdaFactorMap_bijective.1 hmap
  have hmn : m=n := congrArg Prod.fst hij
  have hpq : p=q := thetaPrimaryProduct_injective (congrArg Prod.snd hij)
  subst n
  subst q
  have huv : u=v := by
    apply Units.ext
    have hh : lambda^m*primaryGenerator (thetaPrimaryProduct p).val≠0 :=
      mul_ne_zero (pow_ne_zero _ PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
        (thetaPrimaryProduct p).property
    apply mul_right_cancel₀ hh
    simpa only [thetaFullFrequency_product] using he
  subst v
  rfl

end

section
open scoped BigOperators Classical MatrixGroups
open MeasureTheory
open Finset AddChar MulChar EisensteinEmbedding

open CubicKubota EisensteinCuspModThree ConcreteTraceCRT

structure SourceCuspDatum where
  gamma : levelTwo
  index : Fin 3
  lower_ne_zero :
    (integralComplexMatrix (gamma:SL(2,ActualEisensteinCubic.O))*integralComplexMatrix (cuspRepresentative index)) 1 0≠0

namespace SourceCuspDatum

def matrix (d : SourceCuspDatum) : SL(2,ℂ) :=
  integralComplexMatrix (d.gamma:SL(2,ActualEisensteinCubic.O))*integralComplexMatrix (cuspRepresentative d.index)
def point (d : SourceCuspDatum) : ℂ := d.matrix 0 0/d.matrix 1 0
def dualPoint (d : SourceCuspDatum) : ℂ := -d.matrix 1 1/d.matrix 1 0
def heightScale (d : SourceCuspDatum) : ℝ := ‖d.matrix 1 0‖^2
def multiplier (d : SourceCuspDatum) : ℂ := -star (levelTwoComplexCharacter d.gamma)/(d.matrix 1 0)^2

lemma heightScale_pos (d : SourceCuspDatum) : 0< d.heightScale :=
  sq_pos_of_pos (norm_pos_iff.mpr d.lower_ne_zero)

lemma multiplier_norm (d : SourceCuspDatum) : ‖d.multiplier‖=d.heightScale⁻¹ := by
  rw [multiplier,norm_div,norm_neg,norm_star,norm_levelTwoComplexCharacter,norm_pow,one_div]
  rfl

lemma multiplier_ne_zero (d : SourceCuspDatum) : d.multiplier≠0 := by
  intro hz
  have h:=d.multiplier_norm
  rw [hz,norm_zero] at h
  exact (inv_pos.mpr d.heightScale_pos).ne' h.symm

end SourceCuspDatum

lemma exists_sourceCuspDatum (a c : ActualEisensteinCubic.O) (hc : c≠0) :
    ∃d:SourceCuspDatum,d.point=eisEmbedding a/eisEmbedding c := by
  obtain ⟨M,hMc,hratio⟩:=exists_integral_matrix_cusp_ratio a c hc
  obtain ⟨G,j,T,hT,_,_,hM⟩:=three_cusp_decomposition M
  let g:SL(2,ℂ):=integralComplexMatrix (G:SL(2,ActualEisensteinCubic.O))*integralComplexMatrix (cuspRepresentative j)
  have he:integralComplexMatrix M=g*integralComplexMatrix T:=by
    rw [hM,map_mul,map_mul]
  have ht:integralComplexMatrix T 1 0=0:=by rw [integralComplexMatrix_apply,hT,map_zero]
  have hmc:(g*integralComplexMatrix T) 1 0≠0:=by
    rw [←he,integralComplexMatrix_apply]
    exact eisEmbedding_ne_zero hMc
  obtain ⟨hg,hr⟩:=upper_triangular_right_cusp_ratio g (integralComplexMatrix T) ht hmc
  refine ⟨⟨G,j,hg⟩,?_⟩
  change g 0 0/g 1 0=_
  rw [←hr,←he]
  exact hratio

def rationalSourceCusp (a c : ActualEisensteinCubic.O) (hc : c≠0) : SourceCuspDatum :=
  (exists_sourceCuspDatum a c hc).choose

lemma rationalSourceCusp_point (a c : ActualEisensteinCubic.O) (hc : c≠0) :
    (rationalSourceCusp a c hc).point=eisEmbedding a/eisEmbedding c :=
  (exists_sourceCuspDatum a c hc).choose_spec

def sourceCuspZFamily (j : Fin 3) (z : ℂ) : ℝ→ℂ :=
  cuspZProfile (fun w=> cubicSourceConjugateFunction (integralComplexMatrix (cuspRepresentative j) • w)) z

theorem SourceCuspDatum.reflection (d : SourceCuspDatum) (v : ℝ) (hv : 0< v) :
    cuspBarProfile cubicSourceConjugateFunction d.point v=
      d.multiplier/(v:ℂ)^2*sourceCuspZFamily d.index d.dualPoint ((d.heightScale*v)⁻¹) := by
  have he:=cuspBarProfile_conjugate_reflection_levelTwo d.gamma d.matrix
    (integralComplexMatrix (cuspRepresentative d.index)) rfl d.lower_ne_zero v hv
  rw [reflectedCuspProfile_eq_inv_square] at he
  exact he

def finiteTwistCusp (c : ActualEisensteinCubic.O) (hc : c≠0) (h : ActualEisensteinCubic.O⧸Ideal.span {c}) : SourceCuspDatum :=
  rationalSourceCusp (-3*Quotient.out h) c hc

lemma finiteTwistCusp_point (c : ActualEisensteinCubic.O) (hc : c≠0) (h : ActualEisensteinCubic.O⧸Ideal.span {c}) :
    (finiteTwistCusp c hc h).point=thetaFourierTranslation c h := by
  rw [finiteTwistCusp,rationalSourceCusp_point,thetaFourierTranslation,TraceLambdaPhase.eisLam_sq]
  simp only [map_mul,map_neg,map_ofNat]

theorem thetaTwistedCuspProfile_reflection_of_data (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (d : (ActualEisensteinCubic.O⧸Ideal.span {c})→SourceCuspDatum)
    (hd : ∀h,(d h).point=thetaFourierTranslation c h) (v : ℝ) (hv : 0< v) :
    thetaTwistedCuspProfile Ψ c hc v=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
        ((d h).multiplier/(v:ℂ)^2*
          sourceCuspZFamily (d h).index (d h).dualPoint (((d h).heightScale*v)⁻¹)) := by
  unfold thetaTwistedCuspProfile
  apply Finset.sum_congr rfl
  intro h hh
  rw [←hd h,(d h).reflection v hv]

theorem thetaTwistedCuspProfile_reflection (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (v : ℝ) (hv : 0< v) :
    thetaTwistedCuspProfile Ψ c hc v=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
        ((finiteTwistCusp c hc h).multiplier/(v:ℂ)^2*
          sourceCuspZFamily (finiteTwistCusp c hc h).index (finiteTwistCusp c hc h).dualPoint
            (((finiteTwistCusp c hc h).heightScale*v)⁻¹)) := by
  exact thetaTwistedCuspProfile_reflection_of_data Ψ c hc (finiteTwistCusp c hc)
    (finiteTwistCusp_point c hc) v hv

theorem completedBesselProfile_finite_cusp_reflection
    (Ψ : ActualEisensteinCubic.O→*ℂ) (Q : Ideal ActualEisensteinCubic.O) (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c : ActualEisensteinCubic.O) (hc : c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (hcQ : Ideal.span {c}≤ Ideal.span {(9:ActualEisensteinCubic.O)}*Q) (v : ℝ) (hv : 0< v) :
    thetaDerivativeScalar*CompletedGauss.completedBesselProfile Ψ thetaBesselScale v=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
        ((finiteTwistCusp c hc h).multiplier/(v:ℂ)^2*
          sourceCuspZFamily (finiteTwistCusp c hc h).index (finiteTwistCusp c hc h).dualPoint
            (((finiteTwistCusp c hc h).heightScale*v)⁻¹)) := by
  rw [←thetaTwistedCuspProfile_eq_completedBesselProfile Ψ Q hΨ c hc hcQ v hv]
  exact thetaTwistedCuspProfile_reflection Ψ c hc v hv

end

open scoped BigOperators Classical
open MeasureTheory
open Finset AddChar MulChar EisensteinEmbedding

lemma horizontalPhaseMultiplier_scaled_bar (freq : ℂ) (r : ℝ) :
    (1/2:ℂ)*(horizontalPhaseMultiplier freq (1/(r:ℂ))+
      Complex.I*horizontalPhaseMultiplier freq (Complex.I/(r:ℂ)))=
      2*Real.pi*Complex.I*star freq/(r:ℂ) := by
  simp only [horizontalPhaseMultiplier,star_mul,
    Complex.star_def,map_div₀,map_one,Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq,Complex.I_pow_three]
  ; ring

namespace SubexponentialBesselCoefficients

lemma scaled_fullFunction_horizontal_hasDerivAt (coeff : SubexponentialBesselCoefficients)
    (constant : ℂ) (r : ℝ) (hr : 0< r) (v : ℝ) (hv : 0< v) (z direction : ℂ) :
    HasDerivAt (fun t:ℝ=> coeff.fullFunction constant
      (upperPoint ((z+(t:ℂ)*direction)/(r:ℂ)) (v/r) (div_pos hv hr)))
      (∑'h:ActualEisensteinCubic.O,coeff.directionalTerm h (v/r) (z/(r:ℂ)) (direction/(r:ℂ))) 0 := by
  have h:=coeff.fullFunction_horizontal_hasDerivAt constant (v/r) (div_pos hv hr)
    (z/(r:ℂ)) (direction/(r:ℂ)) 0
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  convert h using 1
  funext t
  congr 2
  ring

lemma scaled_fullFunction_wirtingerBar (coeff : SubexponentialBesselCoefficients)
    (constant : ℂ) (r : ℝ) (hr : 0< r) (v : ℝ) (hv : 0< v) (z : ℂ) :
    horizontalWirtingerBar (fun w=> coeff.fullFunction constant
      (upperPoint (w/(r:ℂ)) (v/r) (div_pos hv hr))) z=
      ∑'h:ActualEisensteinCubic.O,(2*Real.pi*Complex.I*star (cuspFrequency h)/(r:ℂ))*coeff.term h (v/r,z/(r:ℂ)) := by
  have h1:=(coeff.scaled_fullFunction_horizontal_hasDerivAt constant r hr v hv z 1).deriv
  have hI:=(coeff.scaled_fullFunction_horizontal_hasDerivAt constant r hr v hv z Complex.I).deriv
  simp only [mul_one] at h1
  rw [horizontalWirtingerBar,h1,hI]
  have hs1:=coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/(r:ℂ)) (1/(r:ℂ))
  have hsI:=(coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/(r:ℂ)) (Complex.I/(r:ℂ))).mul_left Complex.I
  rw [←tsum_mul_left,←hs1.tsum_add hsI,←tsum_mul_left]
  apply tsum_congr
  intro h
  unfold directionalTerm
  linear_combination coeff.term h (v/r,z/(r:ℂ))*horizontalPhaseMultiplier_scaled_bar (cuspFrequency h) r

def scaledConjugateZTerm (coeff : SubexponentialBesselCoefficients)
    (r v : ℝ) (z : ℂ) (h : ActualEisensteinCubic.O) : ℂ :=
  (-2*Real.pi*Complex.I*cuspFrequency h/(r:ℂ))*star (coeff.term h (v/r,z/(r:ℂ)))

theorem scaledConjugate_wirtingerZ (coeff : SubexponentialBesselCoefficients)
    (constant : ℂ) (r : ℝ) (hr : 0< r) (v : ℝ) (hv : 0< v) (z : ℂ) :
    horizontalWirtingerZ (fun w=> star (coeff.fullFunction constant
      (upperPoint (w/(r:ℂ)) (v/r) (div_pos hv hr)))) z=
      ∑'h:ActualEisensteinCubic.O,coeff.scaledConjugateZTerm r v z h := by
  rw [horizontalWirtingerZ_star,coeff.scaled_fullFunction_wirtingerBar constant r hr v hv z,tsum_star]
  apply tsum_congr
  intro h
  unfold scaledConjugateZTerm
  simp only [star_mul,Complex.star_def,map_div₀,map_mul,
    map_ofNat,Complex.conj_ofReal,Complex.conj_I,starRingEnd_self_apply]
  ring

theorem scaledConjugateZTerm_summable (coeff : SubexponentialBesselCoefficients)
    (r : ℝ) (hr : 0< r) (v : ℝ) (hv : 0< v) (z : ℂ) :
    Summable (coeff.scaledConjugateZTerm r v z) := by
  have hs1:=coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/(r:ℂ)) (1/(r:ℂ))
  have hsI:=(coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/(r:ℂ)) (Complex.I/(r:ℂ))).mul_left Complex.I
  apply (((hs1.add hsI).mul_left (1/2:ℂ)).star).congr
  intro h
  simp only [directionalTerm]
  change star ((1/2:ℂ)*(horizontalPhaseMultiplier (cuspFrequency h) (1/(r:ℂ))*coeff.term h (v/r,z/(r:ℂ))+
    Complex.I*(horizontalPhaseMultiplier (cuspFrequency h) (Complex.I/(r:ℂ))*coeff.term h (v/r,z/(r:ℂ)))))=_
  rw [show (1/2:ℂ)*(horizontalPhaseMultiplier (cuspFrequency h) (1/(r:ℂ))*coeff.term h (v/r,z/(r:ℂ))+
    Complex.I*(horizontalPhaseMultiplier (cuspFrequency h) (Complex.I/(r:ℂ))*coeff.term h (v/r,z/(r:ℂ))))=
      ((1/2:ℂ)*(horizontalPhaseMultiplier (cuspFrequency h) (1/(r:ℂ))+
        Complex.I*horizontalPhaseMultiplier (cuspFrequency h) (Complex.I/(r:ℂ))))*coeff.term h (v/r,z/(r:ℂ)) by ring,
    horizontalPhaseMultiplier_scaled_bar]
  unfold scaledConjugateZTerm
  simp only [star_mul,Complex.star_def,map_div₀,map_mul,
    map_ofNat,Complex.conj_ofReal,Complex.conj_I,starRingEnd_self_apply]
  ring

lemma scaledConjugateZTerm_zero (coeff : SubexponentialBesselCoefficients)
    (r v : ℝ) (z : ℂ) : coeff.scaledConjugateZTerm r v z 0=0 := by
  simp only [scaledConjugateZTerm,cuspFrequency,map_zero,zero_div,mul_zero,zero_mul]

lemma scaledConjugateZTerm_bessel (coeff : SubexponentialBesselCoefficients)
    (r : ℝ) (hr : 0< r) (v : ℝ) (hv : 0< v) (z : ℂ) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    coeff.scaledConjugateZTerm r v z h=
      (-2*Real.pi*Complex.I*cuspFrequency h/(r:ℂ))*star (coeff.value h)*((v/r:ℝ):ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*(v/r))*
          ShortDraftTrace.breveE (-cuspFrequency h*(z/(r:ℂ))) := by
  rw [scaledConjugateZTerm,coeff.term_bessel h hh (v/r) (div_pos hv hr) (z/(r:ℂ))]
  have hx : 0<4*Real.pi*‖cuspFrequency h‖*(v/r) :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (norm_pos_iff.mpr (cuspFrequency_ne_zero h hh))) (div_pos hv hr)
  rw [schlafliBesselK_cubic_real _ hx]
  simp only [star_mul,breveE_star,Complex.star_def,Complex.conj_ofReal,neg_mul]
  ring

end SubexponentialBesselCoefficients

end CubicEisenstein

end

end OAI

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics

open Filter
open MulChar AddChar
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical

namespace CubicEisenstein

section
open scoped BigOperators Classical MatrixGroups
open MeasureTheory
open Finset AddChar MulChar EisensteinEmbedding

open CubicKubota EisensteinCuspModThree ConcreteTraceCRT

def sourceCuspCoefficients (j : Fin 3) : SubexponentialBesselCoefficients :=
  ![sourceBesselCoefficients,ramifiedBesselCoefficients false,ramifiedBesselCoefficients true] j

def sourceCuspScale (j : Fin 3) : ℝ := ![1,3,3] j
def sourceCuspBesselConstant (j : Fin 3) : ℂ := ![(3*Real.pi)*constantArithmeticResidue,0,0] j

lemma sourceCuspScale_pos (j : Fin 3) : 0< sourceCuspScale j := by
  fin_cases j <;> norm_num [sourceCuspScale]

lemma ramifiedSource_scaled_fullFunction (side : Bool) (v : ℝ) (hv : 0< v) (z : ℂ) :
    ramifiedSourceFunction (ramifiedCuspRoot side:ActualEisensteinCubic.O) (upperPoint z v hv)=
      (ramifiedBesselCoefficients side).fullFunction 0
        (upperPoint (z/3) (v/3) (by positivity)) := by
  rw [ramifiedSource_eq_series]
  simp only [SubexponentialBesselCoefficients.fullFunction,zero_mul,zero_add,
    SubexponentialBesselCoefficients.function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]

theorem sourceCusp_bessel_expansion (j : Fin 3) (v : ℝ) (hv : 0< v) (z : ℂ) :
    cubicSourceResidualFunction (integralComplexMatrix (cuspRepresentative j) • upperPoint z v hv)=
      (sourceCuspCoefficients j).fullFunction (sourceCuspBesselConstant j)
        (upperPoint (z/(sourceCuspScale j:ℂ)) (v/sourceCuspScale j)
          (div_pos hv (sourceCuspScale_pos j))) := by
  fin_cases j
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      lowerCuspMatrix_zero,sourceBesselFunction] using congrFun cubicSourceResidualFunction_eq_bessel (upperPoint z v hv)
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      ramifiedSourceFunction,ramifiedCuspRoot,ramifiedOmegaUnit_val] using
      ramifiedSource_scaled_fullFunction false v hv z
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      ramifiedSourceFunction,ramifiedCuspRoot,ramifiedOmegaUnit_val] using
      ramifiedSource_scaled_fullFunction true v hv z

def sourceCuspZTerm (j : Fin 3) (z : ℂ) (v : ℝ) (h : ActualEisensteinCubic.O) : ℂ :=
  (sourceCuspCoefficients j).scaledConjugateZTerm (sourceCuspScale j) v z h

theorem sourceCuspZFamily_series (j : Fin 3) (z : ℂ) (v : ℝ) (hv : 0< v) :
    sourceCuspZFamily j z v=∑'h:ActualEisensteinCubic.O,sourceCuspZTerm j z v h := by
  rw [sourceCuspZFamily,cuspZProfile_positive _ _ _ hv]
  have he : (fun w=> cubicSourceConjugateFunction (integralComplexMatrix (cuspRepresentative j) • upperPoint w v hv))=
      fun w=> star ((sourceCuspCoefficients j).fullFunction (sourceCuspBesselConstant j)
        (upperPoint (w/(sourceCuspScale j:ℂ)) (v/sourceCuspScale j) (div_pos hv (sourceCuspScale_pos j)))) := by
    funext w
    exact congrArg star (sourceCusp_bessel_expansion j v hv w)
  rw [he]
  exact (sourceCuspCoefficients j).scaledConjugate_wirtingerZ (sourceCuspBesselConstant j)
    (sourceCuspScale j) (sourceCuspScale_pos j) v hv z

theorem sourceCuspZTerm_summable (j : Fin 3) (z : ℂ) (v : ℝ) (hv : 0< v) :
    Summable (sourceCuspZTerm j z v) :=
  (sourceCuspCoefficients j).scaledConjugateZTerm_summable (sourceCuspScale j) (sourceCuspScale_pos j) v hv z

lemma sourceCuspZTerm_zero (j : Fin 3) (z : ℂ) (v : ℝ) : sourceCuspZTerm j z v 0=0 :=
  (sourceCuspCoefficients j).scaledConjugateZTerm_zero _ _ _

lemma sourceCuspZTerm_bessel (j : Fin 3) (z : ℂ) (v : ℝ) (hv : 0< v)
    (h : ActualEisensteinCubic.O) (hh : h≠0) :
    sourceCuspZTerm j z v h=
      (-2*Real.pi*Complex.I*cuspFrequency h/(sourceCuspScale j:ℂ))*
        star ((sourceCuspCoefficients j).value h)*((v/sourceCuspScale j:ℝ):ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*(v/sourceCuspScale j))*
          ShortDraftTrace.breveE (-cuspFrequency h*(z/(sourceCuspScale j:ℂ))) :=
  (sourceCuspCoefficients j).scaledConjugateZTerm_bessel _ (sourceCuspScale_pos j) v hv z h hh

theorem thetaTwistedCuspProfile_reflected_series (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (d : (ActualEisensteinCubic.O⧸Ideal.span {c})→SourceCuspDatum)
    (hd : ∀h,(d h).point=thetaFourierTranslation c h) (v : ℝ) (hv : 0< v) :
    thetaTwistedCuspProfile Ψ c hc v=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
        ((d h).multiplier/(v:ℂ)^2*
          ∑'n:ActualEisensteinCubic.O,sourceCuspZTerm (d h).index (d h).dualPoint (((d h).heightScale*v)⁻¹) n) := by
  rw [thetaTwistedCuspProfile_reflection_of_data Ψ c hc d hd v hv]
  apply Finset.sum_congr rfl
  intro h hh
  rw [sourceCuspZFamily_series _ _ _ (inv_pos.mpr (mul_pos (d h).heightScale_pos hv))]

def finiteReflectedSourceTerm (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (d : (ActualEisensteinCubic.O⧸Ideal.span {c})→SourceCuspDatum)
    (v : ℝ) (h : ActualEisensteinCubic.O⧸Ideal.span {c}) (n : ActualEisensteinCubic.O) : ℂ :=
  finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
    ((d h).multiplier/(v:ℂ)^2*
      sourceCuspZTerm (d h).index (d h).dualPoint (((d h).heightScale*v)⁻¹) n)

theorem finiteReflectedSourceTerm_summable (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (d : (ActualEisensteinCubic.O⧸Ideal.span {c})→SourceCuspDatum)
    (v : ℝ) (hv : 0< v) (h : ActualEisensteinCubic.O⧸Ideal.span {c}) :
    Summable (finiteReflectedSourceTerm Ψ c hc d v h) :=
  ((sourceCuspZTerm_summable _ _ _ (inv_pos.mpr (mul_pos (d h).heightScale_pos hv))).mul_left _).mul_left _

theorem thetaTwistedCuspProfile_reflected_single_series (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (d : (ActualEisensteinCubic.O⧸Ideal.span {c})→SourceCuspDatum)
    (hd : ∀h,(d h).point=thetaFourierTranslation c h) (v : ℝ) (hv : 0< v) :
    thetaTwistedCuspProfile Ψ c hc v=
      ∑'n:ActualEisensteinCubic.O,∑h:ActualEisensteinCubic.O⧸Ideal.span {c},finiteReflectedSourceTerm Ψ c hc d v h n := by
  rw [thetaTwistedCuspProfile_reflected_series Ψ c hc d hd v hv,
    Summable.tsum_finsetSum (fun h hh=> finiteReflectedSourceTerm_summable Ψ c hc d v hv h)]
  apply Finset.sum_congr rfl
  intro h hh
  simp only [finiteReflectedSourceTerm,tsum_mul_left]

end

open scoped BigOperators Classical
open MeasureTheory
open Finset AddChar MulChar EisensteinEmbedding

open ConcreteTraceCRT

def sourceCuspRadialLength (h : ActualEisensteinCubic.O) : ℝ := if h=0 then 1 else ‖eisEmbedding h‖^2
def sourceCuspRadialScale (j : Fin 3) : ℝ := thetaBesselScale/sourceCuspScale j

def sourceCuspRadialBaseCoefficient (j : Fin 3) (h : ActualEisensteinCubic.O) : ℂ :=
  (-2*Real.pi*Complex.I*cuspFrequency h)*star ((sourceCuspCoefficients j).value h)/
    ((sourceCuspScale j:ℂ)^2*(sourceCuspRadialLength h:ℂ))

def sourceCuspRadialCoefficient (j : Fin 3) (z : ℂ) (h : ActualEisensteinCubic.O) : ℂ :=
  sourceCuspRadialBaseCoefficient j h*
    ShortDraftTrace.breveE (-cuspFrequency h*(z/(sourceCuspScale j:ℂ)))

lemma sourceCuspRadialLength_pos (h : ActualEisensteinCubic.O) : 0< sourceCuspRadialLength h := by
  by_cases hh:h=0
  · simp only [sourceCuspRadialLength,ite_eq_left hh,zero_lt_one]
  · rw [sourceCuspRadialLength,ite_eq_right hh]
    exact sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hh))

lemma sourceCuspRadialScale_pos (j : Fin 3) : 0< sourceCuspRadialScale j :=
  div_pos thetaBesselScale_pos (sourceCuspScale_pos j)

lemma sourceCuspRadialCoefficient_norm (j : Fin 3) (z : ℂ) (h : ActualEisensteinCubic.O) :
    ‖sourceCuspRadialCoefficient j z h‖=‖sourceCuspRadialBaseCoefficient j h‖ := by
  rw [sourceCuspRadialCoefficient,norm_mul,breveE_norm,mul_one]

lemma sourceCuspRadialCoefficient_zero (j : Fin 3) (z : ℂ) :
    sourceCuspRadialCoefficient j z 0=0 := by
  simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,cuspFrequency,
    map_zero,zero_div,mul_zero,zero_mul]

lemma sourceCuspRadialLength_frequency (h : ActualEisensteinCubic.O) (hh : h≠0) :
    ‖cuspFrequency h‖=thetaBesselScale*Real.sqrt (sourceCuspRadialLength h) := by
  rw [cuspFrequency_eq_thetaFrequencyScale,norm_mul,sourceCuspRadialLength,ite_eq_right hh,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem sourceCuspZTerm_eq_radial (j : Fin 3) (z : ℂ) (v : ℝ) (hv : 0< v) (h : ActualEisensteinCubic.O) :
    sourceCuspZTerm j z v h=
      (sourceCuspRadialCoefficient j z h*(sourceCuspRadialLength h:ℂ))*(v:ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*sourceCuspRadialScale j*Real.sqrt (sourceCuspRadialLength h)*v) := by
  by_cases hh:h=0
  · subst h
    rw [sourceCuspZTerm_zero,sourceCuspRadialCoefficient_zero]
    ring
  · rw [sourceCuspZTerm_bessel j z v hv h hh,sourceCuspRadialLength_frequency h hh]
    have ha : 4*Real.pi*(thetaBesselScale*Real.sqrt (sourceCuspRadialLength h))*(v/sourceCuspScale j)=
        4*Real.pi*sourceCuspRadialScale j*Real.sqrt (sourceCuspRadialLength h)*v := by
      unfold sourceCuspRadialScale
      ring
    rw [ha]
    have hs0 : (sourceCuspScale j:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sourceCuspScale_pos j).ne'
    have hl0 : (sourceCuspRadialLength h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sourceCuspRadialLength_pos h).ne'
    simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,Complex.ofReal_div]
    field_simp [hs0,hl0]

theorem sourceCuspZFamily_eq_radialBesselProfile (j : Fin 3) (z : ℂ) (v : ℝ) (hv : 0< v) :
    sourceCuspZFamily j z v=
      radialBesselProfile sourceCuspRadialLength (sourceCuspRadialCoefficient j z) (sourceCuspRadialScale j) v := by
  rw [sourceCuspZFamily_series j z v hv]
  exact tsum_congr (sourceCuspZTerm_eq_radial j z v hv)

theorem thetaTwistedCuspProfile_reflected_radial (Ψ : ActualEisensteinCubic.O→*ℂ) (c : ActualEisensteinCubic.O) (hc : c≠0)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (d : (ActualEisensteinCubic.O⧸Ideal.span {c})→SourceCuspDatum)
    (hd : ∀h,(d h).point=thetaFourierTranslation c h) (v : ℝ) (hv : 0< v) :
    thetaTwistedCuspProfile Ψ c hc v=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
        ((d h).multiplier/(v:ℂ)^2*
          radialBesselProfile sourceCuspRadialLength
            (sourceCuspRadialCoefficient (d h).index (d h).dualPoint)
            (sourceCuspRadialScale (d h).index) (((d h).heightScale*v)⁻¹)) := by
  rw [thetaTwistedCuspProfile_reflection_of_data Ψ c hc d hd v hv]
  apply Finset.sum_congr rfl
  intro h hh
  rw [sourceCuspZFamily_eq_radialBesselProfile _ _ _ (inv_pos.mpr (mul_pos (d h).heightScale_pos hv))]

end CubicEisenstein

open Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace CompletedGauss

lemma positive_nat_pow_cpow (x:ℝ) (hx:0≤ x) (n:ℕ) (s:ℂ) :
    ((x^n:ℝ):ℂ)^s=((x:ℂ)^s)^n := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [pow_succ,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (pow_nonneg hx n) hx,
        hn,pow_succ]

lemma positive_reflection_powers (Q u d X r:ℝ)
    (hQ:0< Q) (hu:0< u) (hd:0< d) (hX:0< X) (hr:0< r) (w:ℂ) :
    (Q:ℂ)^(1+2*w)*(u:ℂ)^(2-2*w)*(2:ℂ)^(4*w)/(d:ℂ)^(2+2*w)*
      (X:ℂ)^(-w)*(r:ℂ)^(-w)=
      ((Q*(u/d)^2:ℝ):ℂ)*((u^2*d^2*X*r/(16*Q^2):ℝ):ℂ)^(-w) := by
  have hQ0:(Q:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hQ.ne'
  have hu0:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.ne'
  have hd0:(d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd.ne'
  have hX0:(X:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hX.ne'
  have hr0:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  have hQp:(Q:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hQ0)
  have hup:(u:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hu0)
  have hdp:(d:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hd0)
  have hXp:(X:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hX0)
  have hrp:(r:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)
  have h2p:(2:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have h16:((16:ℝ):ℂ)^w=((2:ℂ)^w)^4 := by
    have hh:=positive_nat_pow_cpow 2 (by norm_num) 4 w
    norm_num only [show (2:ℝ)^4=16 by norm_num] at hh
    exact hh
  have hy:((u^2*d^2*X*r/(16*Q^2):ℝ):ℂ)^w=
      (((u:ℂ)^w)^2*((d:ℂ)^w)^2*(X:ℂ)^w*(r:ℂ)^w)/
        (((2:ℂ)^w)^4*((Q:ℂ)^w)^2) := by
    rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity)]
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hr.le,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hX.le,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    rw [positive_nat_pow_cpow u hu.le,positive_nat_pow_cpow d hd.le,
      positive_nat_pow_cpow Q hQ.le,h16]
  rw [Complex.cpow_add _ _ hQ0,Complex.cpow_one,
    Complex.cpow_sub _ _ hu0,Complex.cpow_add _ _ hd0]
  simp only [Complex.cpow_ofNat_mul,Complex.cpow_ofNat]
  rw [Complex.cpow_neg,Complex.cpow_neg,Complex.cpow_neg,hy]
  push_cast
  field_simp

theorem bessel_reflection_scale (q d Q X r:ℝ)
    (hq:0< q) (hd:0< d) (hQ:0< Q) (hX:0< X) (hr:0< r) (w:ℂ) :
    (Q:ℂ)^(2-2*(1/2-w))*besselReflectionFactor q d (1/2-w)*
      (X:ℂ)^(-w)*(r:ℂ)^(-w)=
      ((Q*(q/d)^2:ℝ):ℂ)*
        ((CubicReflectionKernel.paperScale*(27*q^2*d^2*X*r/Q^2):ℝ):ℂ)^(-w) := by
  have he:=positive_reflection_powers Q (4*Real.pi*q) (4*Real.pi*d) X r
    hQ (by positivity) (by positivity) hX hr w
  have hp:Q*((4*Real.pi*q)/(4*Real.pi*d))^2=Q*(q/d)^2 := by
    field_simp
  have hy:(4*Real.pi*q)^2*(4*Real.pi*d)^2*X*r/(16*Q^2)=
      CubicReflectionKernel.paperScale*(27*q^2*d^2*X*r/Q^2) := by
    unfold CubicReflectionKernel.paperScale
    ring
  rw [hp,hy] at he
  unfold besselReflectionFactor
  convert he using 1 ; congr 2 ; ring_nf

end CompletedGauss

open Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

namespace CubicReflectionKernel

lemma paperKernel_three_halves (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (x:ℝ) (hx:0< x) :
    paperKernel V x=(1/(2*Real.pi):ℂ)*∫t:ℝ,
      ((paperScale*x:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
        mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I) := by
  have he:=mellinInv_euler_shift V v0 v1 hv0 hVs hV 2 0 (3/2) (by norm_num)
    (paperScale*x) (mul_pos paperScale_pos hx)
  change paperKernel V x=_
  have hl:mellinInv 0 (mellinEulerData V 0) (paperScale*x)=paperKernel V x:=by
    have hf : mellinEulerData V 0=(fun s:ℂ=> mellin V (-s)*gammaMultiplier s) := by
      funext s
      simp only [mellinEulerData,pow_zero,one_mul,mellinData]
    rw [hf]
    rfl
  rw [hl] at he
  simpa only [mellinInv,smul_eq_mul,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] using he

lemma paperKernel_three_halves_bound (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V) :
    ∃C:ℝ,0< C ∧ ∀x:ℝ,0< x→‖paperKernel V x‖≤ C*(paperScale*x)^(-(3/2:ℝ)) := by
  obtain ⟨C,hC,hb⟩:=mellinInv_euler_line_bound V v0 v1 hv0 hVs hV 2 0
  refine ⟨C,hC,?_⟩
  intro x hx
  have he:=mellinInv_euler_shift V v0 v1 hv0 hVs hV 2 0 (3/2) (by norm_num)
    (paperScale*x) (mul_pos paperScale_pos hx)
  have hl:mellinInv 0 (mellinEulerData V 0) (paperScale*x)=paperKernel V x:=by
    have hf : mellinEulerData V 0=(fun s:ℂ=> mellin V (-s)*gammaMultiplier s) := by
      funext s
      simp only [mellinEulerData,pow_zero,one_mul,mellinData]
    rw [hf]
    rfl
  rw [hl] at he
  rw [he]
  exact hb (3/2) (by norm_num) (paperScale*x) (mul_pos paperScale_pos hx)

end CubicReflectionKernel
namespace CompletedGauss

section
open CubicReflectionKernel

lemma paperKernel_weighted_summable {α:Type*}
    (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (c:ℝ) (hc:0< c) : Summable (fun i=> a i*paperKernel V (c*r i)) := by
  obtain ⟨C,hC,hb⟩:=paperKernel_three_halves_bound V v0 v1 hv0 hVs hV
  apply Summable.of_norm
  apply (has.mul_left (C*(paperScale*c)^(-(3/2:ℝ)))).of_nonneg_of_le (fun i=> norm_nonneg _)
  intro i
  rw [norm_mul]
  calc
    _≤‖a i‖*(C*(paperScale*(c*r i))^(-(3/2:ℝ))):=
      mul_le_mul_of_nonneg_left (hb _ (mul_pos hc (hr i))) (norm_nonneg _)
    _=(C*(paperScale*c)^(-(3/2:ℝ)))*(‖a i‖*(r i)^(-(3/2:ℝ))):=by
      rw [show paperScale*(c*r i)=(paperScale*c)*r i by ring,
        Real.mul_rpow (mul_pos paperScale_pos hc).le (hr i).le]
      ring

theorem paperKernel_weighted_mellin {α:Type*} [Countable α]
    (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (c:ℝ) (hc:0< c) :
    (∑'i,a i*paperKernel V (c*r i))=(1/(2*Real.pi):ℂ)*∫t:ℝ,
      (∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
        (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
          mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I)) := by
  let M:ℝ→ℂ:=fun t=>((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
    mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I)
  have hM:Integrable M:=by
    simpa only [M,inverseMellinIntegrand,Complex.ofReal_div,Complex.ofReal_ofNat] using
      inverseMellinIntegrand_vertical_integrable V v0 v1 hv0 hVs hV 2 0 (3/2)
        (by norm_num) (paperScale*c) (mul_pos paperScale_pos hc)
  have hi (i:α) : a i*paperKernel V (c*r i)=(1/(2*Real.pi):ℂ)*∫t:ℝ,
      a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I))*M t := by
    rw [paperKernel_three_halves V v0 v1 hv0 hVs hV _ (mul_pos hc (hr i))]
    rw [←mul_assoc,mul_comm (a i),mul_assoc,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [show paperScale*(c*r i)=(paperScale*c)*r i by ring,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (mul_pos paperScale_pos hc).le (hr i).le]
    dsimp only [M]
    ring
  simp_rw [hi]
  rw [tsum_mul_left]
  congr 1
  simpa only [M,Complex.ofReal_div,Complex.ofReal_ofNat] using
    weighted_vertical_sum_integral r hr a (3/2) has M hM

end

open CubicEisenstein CubicReflectionKernel

lemma besselSmoothingIntegrand_reflected_kernel_line {α:Type*} [Countable α]
    (F:ℝ→ℂ) (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (q d Q:ℝ) (hq:0< q) (hd:0< d) (hQ:0< Q) (A:ℂ)
    (hreflect:∀v:ℝ,0< v→F v=A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (V:ℝ→ℂ) (X:ℝ) (hX:0< X) (t:ℝ) :
    besselSmoothingIntegrand F q V X ((-1:ℂ)+(-t)*Complex.I)=
      (A*((Q*(q/d)^2:ℝ):ℂ))*
        ((∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
          (((paperScale*(27*q^2*d^2*X/Q^2):ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
            mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I))) := by
  let s:ℂ:=(-1:ℂ)+(-t)*Complex.I
  let w:ℂ:=(3/2:ℂ)+t*Complex.I
  have hs:s.re-1/2=-(3/2:ℝ):=by dsimp [s];norm_num
  have hslt:s.re<4/3:=by dsimp [s];norm_num
  have hsum:Summable (fun i=>‖a i‖*(r i)^(s.re-1/2)):=by simpa only [hs] using has
  have hsw:1/2-w=s:=by dsimp [s,w];ring
  have hw:1/2-s=w:=by rw [←hsw];ring
  have hsw':s-1/2=-w:=by rw [←hsw];ring
  have hp:=bessel_reflection_scale q d Q X 1 hq hd hQ hX (by norm_num) w
  simp only [hsw,Complex.ofReal_one,Complex.one_cpow,mul_one] at hp
  have he:=continuedBesselDirichlet_reflection F r hr a q d Q hd hQ A hreflect s hslt hsum
  change besselSmoothingIntegrand F q V X s=_
  rw [besselSmoothingIntegrand,he,hw,hsw']
  change _=(A*((Q*(q/d)^2:ℝ):ℂ))*
    ((∑'i,a i*(r i:ℂ)^(-w))*
      (((paperScale*(27*q^2*d^2*X/Q^2):ℝ):ℂ)^(-w)*mellinEulerData V 0 w))
  rw [mellinEulerData,pow_zero,one_mul,mellinData]
  calc
    _=(A*mellin V (-w)*gammaMultiplier w*(∑'i,a i*(r i:ℂ)^(-w)))*
      ((Q:ℂ)^(2-2*s)*besselReflectionFactor q d s*(X:ℂ)^(-w)):=by ring
    _=_:=by rw [hp];ring

set_option maxHeartbeats 1200000 in
theorem completedT_smoothed_reflection {α:Type*} [Countable α]
    (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀x,‖Ψ x‖≤1)
    (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (q d Q:ℝ) (hq:0< q) (hd:0< d) (hQ:0< Q) (A:ℂ)
    (hF:∀s:ℂ,MellinConvergent (completedBesselProfile Ψ q) s)
    (hFe:Differentiable ℂ (mellin (completedBesselProfile Ψ q)))
    (hreflect:∀v:ℝ,0< v→completedBesselProfile Ψ q v=
      A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (W:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hWs:Function.support W⊆Set.Icc v0 v1) (hW:ContDiff ℝ ∞ W)
    (X:ℝ) (hX:0< X) :
    completedT Ψ W X=
      (A*(Q:ℂ)*((q/d:ℝ):ℂ)^2)*
        ∑'i,a i*paperKernel (Vstar W) (27*q^2*d^2*X*r i/Q^2) := by
  have hVs:=Vstar_support W v0 v1 hWs
  have hV:=Vstar_contDiff W v0 v1 hv0 hWs hW
  have hl:=besselSmoothingIntegrand_reflected_integrable (completedBesselProfile Ψ q)
    r hr a q d Q hq hd hQ A hreflect has (Vstar W) v0 v1 hv0 hVs hV X hX
  have hlreal : Integrable (fun t:ℝ=>
      besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X
        (((-1:ℝ):ℂ)+t*Complex.I)) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hl
  have hshift:=completedT_mellin_shift Ψ hΨ q hq hF hFe W v0 v1 hv0 hWs hW X hX
    (-1) (by norm_num) hlreal
  let c:ℝ:=27*q^2*d^2*X/Q^2
  have hc:0< c:=by dsimp [c];positivity
  let M:ℝ→ℂ:=fun t=>(∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
    (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
      mellinEulerData (Vstar W) 0 ((3/2:ℂ)+t*Complex.I))
  have hk:=paperKernel_weighted_mellin r hr a has (Vstar W) v0 v1 hv0 hVs hV c hc
  have hpoint (t:ℝ) :
      besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X ((-1:ℂ)+(-t)*Complex.I)=
        (A*((Q*(q/d)^2:ℝ):ℂ))*M t :=
    besselSmoothingIntegrand_reflected_kernel_line (completedBesselProfile Ψ q)
      r hr a q d Q hq hd hQ A hreflect has (Vstar W) X hX t
  calc
    completedT Ψ W X=(1/(2*Real.pi):ℂ)*∫t:ℝ,
        besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X ((-1:ℂ)+t*Complex.I):=by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hshift
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,
        besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X ((-1:ℂ)+(-t)*Complex.I):=by
      refine congrArg ((1/(2*Real.pi):ℂ) * ·) ?_
      simpa only [Complex.ofReal_neg] using
        (integral_neg_eq_self (fun t:ℝ=>
          besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X
            ((-1:ℂ)+t*Complex.I)) volume).symm
    _=(A*((Q*(q/d)^2:ℝ):ℂ))*((1/(2*Real.pi):ℂ)*∫t:ℝ,M t):=by
      simp_rw [hpoint]
      rw [integral_const_mul]
      ring
    _=(A*((Q*(q/d)^2:ℝ):ℂ))*(∑'i,a i*paperKernel (Vstar W) (c*r i)):=by rw [hk]
    _=_:=by
      push_cast
      congr 1
      · ring
      · apply tsum_congr
        intro i
        congr 2
        dsimp [c]
        ring

theorem reflected_paperKernel_summable {α:Type*}
    (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (q d Q X:ℝ) (hq:0< q) (hd:0< d) (hQ:0< Q) (hX:0< X)
    (W:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hWs:Function.support W⊆Set.Icc v0 v1) (hW:ContDiff ℝ ∞ W) :
    Summable (fun i=> a i*paperKernel (Vstar W) (27*q^2*d^2*X*r i/Q^2)) := by
  have h:=paperKernel_weighted_summable r hr a has (Vstar W) v0 v1 hv0
    (Vstar_support W v0 v1 hWs) (Vstar_contDiff W v0 v1 hv0 hWs hW)
    (27*q^2*d^2*X/Q^2) (by positivity)
  apply h.congr
  intro i
  congr 2
  ring

end CompletedGauss

open Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

namespace CompletedGauss
open CubicEisenstein CubicReflectionKernel

set_option maxHeartbeats 1200000 in
theorem besselSmoothingIntegral_reflected_kernel {α:Type*} [Countable α]
    (F:ℝ→ℂ) (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (q d Q:ℝ) (hq:0< q) (hd:0< d) (hQ:0< Q) (A:ℂ)
    (hreflect:∀v:ℝ,0< v→F v=A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (X:ℝ) (hX:0< X) :
    (1/(2*Real.pi):ℂ)*∫t:ℝ,besselSmoothingIntegrand F q V X ((-1:ℂ)+t*Complex.I)=
      (A*(Q:ℂ)*((q/d:ℝ):ℂ)^2)*
        ∑'i,a i*paperKernel V (27*q^2*d^2*X*r i/Q^2) := by
  let c:ℝ:=27*q^2*d^2*X/Q^2
  have hc:0< c:=by dsimp [c];positivity
  let M:ℝ→ℂ:=fun t=>(∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
    (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
      mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I))
  have hk:=paperKernel_weighted_mellin r hr a has V v0 v1 hv0 hVs hV c hc
  have hpoint (t:ℝ) :
      besselSmoothingIntegrand F q V X ((-1:ℂ)+(-t)*Complex.I)=
        (A*((Q*(q/d)^2:ℝ):ℂ))*M t :=
    besselSmoothingIntegrand_reflected_kernel_line F
      r hr a q d Q hq hd hQ A hreflect has V X hX t
  calc
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,
        besselSmoothingIntegrand F q V X ((-1:ℂ)+(-t)*Complex.I):=by
      refine congrArg ((1/(2*Real.pi):ℂ) * ·) ?_
      simpa only [Complex.ofReal_neg] using
        (integral_neg_eq_self (fun t:ℝ=>
          besselSmoothingIntegrand F q V X ((-1:ℂ)+t*Complex.I)) volume).symm
    _=(A*((Q*(q/d)^2:ℝ):ℂ))*((1/(2*Real.pi):ℂ)*∫t:ℝ,M t):=by
      simp_rw [hpoint]
      rw [integral_const_mul]
      ring
    _=(A*((Q*(q/d)^2:ℝ):ℂ))*(∑'i,a i*paperKernel V (c*r i)):=by rw [hk]
    _=_:=by
      push_cast
      congr 1
      · ring
      · apply tsum_congr
        intro i
        congr 2
        dsimp [c]
        ring

theorem paperKernel_weighted_norm_summable {α:Type*}
    (r:α→ℝ) (hr:∀i,0< r i) (a:α→ℂ)
    (has:Summable (fun i=>‖a i‖*(r i)^(-(3/2:ℝ))))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (c:ℝ) (hc:0< c) : Summable (fun i=>‖a i*paperKernel V (c*r i)‖) := by
  obtain ⟨C,hC,hb⟩:=paperKernel_three_halves_bound V v0 v1 hv0 hVs hV
  apply (has.mul_left (C*(paperScale*c)^(-(3/2:ℝ)))).of_nonneg_of_le (fun i=> norm_nonneg _)
  intro i
  rw [norm_mul]
  calc
    _≤‖a i‖*(C*(paperScale*(c*r i))^(-(3/2:ℝ))):=
      mul_le_mul_of_nonneg_left (hb _ (mul_pos hc (hr i))) (norm_nonneg _)
    _=(C*(paperScale*c)^(-(3/2:ℝ)))*(‖a i‖*(r i)^(-(3/2:ℝ))):=by
      rw [show paperScale*(c*r i)=(paperScale*c)*r i by ring,
        Real.mul_rpow (mul_pos paperScale_pos hc).le (hr i).le]
      ring

end CompletedGauss

end

end OAI
