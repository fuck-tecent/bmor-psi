import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P088

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   RowCompletion.FixedCuspBranches
   Cusp.StaticReflectionPhases
   Eisenstein.FixedFrequencyExpansion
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

open scoped BigOperators Classical

namespace CanonicalRowCompletion

section
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve UniqueFactorizationMonoid
open ConcretePrimeRowBridge

lemma prime_dvd_iff_factor_count_pos (P A:Ideal ActualEisensteinCubic.O) (hP:Prime P) (hA:A≠0) :
    P∣A ↔ 0<(normalizedFactors A).count P := by
  simp only [Multiset.count_pos,UniqueFactorizationMonoid.mem_normalizedFactors_iff hA,hP,true_and]

theorem goodMaskMovingIdeal_dvd_iff (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:F≠0)
    (m f z:ActualEisensteinCubic.O) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hgood:lambda∉P) (hodd:ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    P∣goodMaskMovingIdeal g r ↔ P∣I*(Ideal.span {m}*F) := by
  have hP:Prime P:=Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  have hmI:(Ideal.span {m}:Ideal ActualEisensteinCubic.O)≠0:=Ideal.span_singleton_eq_bot.not.mpr hm0
  rw [prime_dvd_iff_factor_count_pos P _ hP (goodMaskMovingIdeal_supported g r hg hr).1,
    prime_dvd_iff_factor_count_pos P _ hP (mul_ne_zero hI (mul_ne_zero hmI hF)),
    goodMaskMovingIdeal_count I F hI hF m f z hf hz um am bm g hg hm u a b r hr hx P hgood hodd,
    normalizedFactors_mul hI (mul_ne_zero hmI hF),normalizedFactors_mul hmI hF]
  simp only [Multiset.count_add]
  omega

theorem goodMaskMovingIdeal_primeSupport (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:F≠0)
    (m f z:ActualEisensteinCubic.O) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) :
    IdealMobiusDivisorSum.primeSupport (goodMaskMovingIdeal g r)=
      (IdealMobiusDivisorSum.primeSupport (I*(Ideal.span {m}*F))).filter
        (fun P=> lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2) := by
  have hs:=goodMaskMovingIdeal_supported g r hg hr
  have hmI:(Ideal.span {m}:Ideal ActualEisensteinCubic.O)≠0:=Ideal.span_singleton_eq_bot.not.mpr hm0
  have hprod:=mul_ne_zero hI (mul_ne_zero hmI hF)
  ext P
  simp only [IdealMobiusDivisorSum.primeSupport,Finset.mem_filter,Multiset.mem_toFinset]
  constructor
  · intro hP
    obtain ⟨hmax,hgood,hodd⟩:=supported_factors_good _ hs P hP
    let:P.IsMaximal:=hmax
    have hp:Prime P:=prime_of_normalized_factor P hP
    have hd: P∣goodMaskMovingIdeal g r:=
      ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hs.1).mp hP).2
    exact ⟨(UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod).mpr ⟨hp,
      (goodMaskMovingIdeal_dvd_iff I F hI hF m f z hm0 hf hz um am bm g hg hm
        u a b r hr hx P hgood hodd).mp hd⟩,hgood,hodd⟩
  · rintro ⟨hP,hgood,hodd⟩
    have hp:Prime P:=prime_of_normalized_factor P hP
    let:P.IsMaximal:=(Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    have hd:=((UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod).mp hP).2
    exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff hs.1).mpr ⟨hp,
      (goodMaskMovingIdeal_dvd_iff I F hI hF m f z hm0 hf hz um am bm g hg hm
        u a b r hr hx P hgood hodd).mpr hd⟩

def goodMaskNonresidualPool (I F:Ideal ActualEisensteinCubic.O) (m g r:ActualEisensteinCubic.O) : Finset (Ideal ActualEisensteinCubic.O) :=
  (IdealMobiusDivisorSum.primeSupport (goodMaskMovingIdeal g r)).filter
    (fun P=>¬P∣rowResidualPart I (Ideal.span {m}*F))

theorem goodMaskNonresidualPool_eq (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:F≠0)
    (m f z:ActualEisensteinCubic.O) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) :
    goodMaskNonresidualPool I F m g r=completedReflectionPool I (Ideal.span {m}*F) := by
  rw [goodMaskNonresidualPool,
    goodMaskMovingIdeal_primeSupport I F hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx]
  ext P
  simp only [Finset.mem_filter,completedReflectionPool]
  tauto

theorem goodMaskNonresidualPool_eq_on_fiber (I J F:Ideal ActualEisensteinCubic.O)
    (hI:I≠0) (hJ:J≠0) (hF:F≠0) (m f z w:ActualEisensteinCubic.O) (hm0:m≠0)
    (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I) (hw:Ideal.span {w}=J)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (u':ActualEisensteinCubic.Oˣ) (a' b':ℕ) (r':ActualEisensteinCubic.O) (hr':Supported (Ideal.span {r'}))
    (hx':f^4*w=u'.val*lambda^a'*(2:ActualEisensteinCubic.O)^b'*r')
    (hA:rowPowerfulPart I=rowPowerfulPart J)
    (hT:rowMaskPart I (Ideal.span {m}*F)=rowMaskPart J (Ideal.span {m}*F)) :
    goodMaskNonresidualPool I F m g r=goodMaskNonresidualPool J F m g r' := by
  rw [goodMaskNonresidualPool_eq I F hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx,
    goodMaskNonresidualPool_eq J F hJ hF m f w hm0 hf hw um am bm g hg hm u' a' b' r' hr' hx']
  exact completedReflectionPool_eq_on_fiber I J (Ideal.span {m}*F) hI hJ
    (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF) hA hT

theorem goodMaskNonresidualPool_free_eq (I F Q0:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:F≠0)
    (m f z:ActualEisensteinCubic.O) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) :
    (goodMaskNonresidualPool I F m g r).filter (fun P=>¬Q0≤ P)=
      (completedReflectionPool I (Ideal.span {m}*F)).filter (fun P=>¬Q0≤ P) := by
  rw [goodMaskNonresidualPool_eq I F hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx]

end

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve UniqueFactorizationMonoid
open ConcretePrimeRowBridge CanonicalUnitEuler

theorem goodMaskMovingIdeal_principal_row (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:Squarefree F)
    (m f z:ActualEisensteinCubic.O) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) (n:ActualEisensteinCubic.O) :
    idealRowHom n (goodMaskMovingIdeal g r)=
      principalSexticRow (fun P:PrimeIndex (goodMaskMovingIdeal g r)=> P.val)
        (primeIndex_pairwise_coprime (goodMaskMovingIdeal g r))
        (fun P=>(supported_factors_good _ (goodMaskMovingIdeal_supported g r hg hr)
          P.val (Multiset.mem_toFinset.mp P.property)).2.1)
        (fun P=> completedLocalExponent I F P.val)
        (finitePrimeModulus (fun P:PrimeIndex (goodMaskMovingIdeal g r)=> P.val))
        (span_finitePrimeModulus _) (Ideal.Quotient.mk _ n) := by
  rw [idealRowHom_eq_principalSexticRow _ (goodMaskMovingIdeal_supported g r hg hr)]
  have he:(fun P:PrimeIndex (goodMaskMovingIdeal g r)=>(normalizedFactors (goodMaskMovingIdeal g r)).count P.val % 6)=
      (fun P=> completedLocalExponent I F P.val):=by
    funext P
    have hdata:=supported_factors_good _ (goodMaskMovingIdeal_supported g r hg hr)
      P.val (Multiset.mem_toFinset.mp P.property)
    exact goodMaskMovingIdeal_exponent I F hI hF m f z hf hz um am bm g hg hm
      u a b r hr hx P.val hdata.2.1 hdata.2.2
  rw [he]

theorem rowTwist_eq_computed_principal_row
    (Ψ:ActualEisensteinCubic.O→*ℂ) (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:Squarefree F)
    (m f z:ActualEisensteinCubic.O) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hpr:lambda^2∣r-1) (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (n:ActualEisensteinCubic.O) (hpn:lambda^2∣n-1) :
    rowTwist Ψ m f z n=(Ψ*numeratorBadTwist u a b r hr) n *
      principalSexticRow (fun P:PrimeIndex (goodMaskMovingIdeal g r)=> P.val)
        (primeIndex_pairwise_coprime (goodMaskMovingIdeal g r))
        (fun P=>(supported_factors_good _ (goodMaskMovingIdeal_supported g r hg hr)
          P.val (Multiset.mem_toFinset.mp P.property)).2.1)
        (fun P=> completedLocalExponent I F P.val)
        (finitePrimeModulus (fun P:PrimeIndex (goodMaskMovingIdeal g r)=> P.val))
        (span_finitePrimeModulus _) (Ideal.Quotient.mk _ n) := by
  rw [rowTwist_eq_fixed_times_good_row_primary Ψ m f z hmLam hm2 um am bm g hg hm
    u a b r hr hpr hx n hpn]
  change _*idealRowHom n (goodMaskMovingIdeal g r)=_
  rw [goodMaskMovingIdeal_principal_row I F hI hF m f z hf hz um am bm g hg hm u a b r hr hx n]

theorem goodMaskMovingIdeal_exponent_eq_on_fiber
    (I J F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hJ:J≠0) (hF:Squarefree F)
    (m f z w:ActualEisensteinCubic.O) (hm0:m≠0)
    (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I) (hw:Ideal.span {w}=J)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (u':ActualEisensteinCubic.Oˣ) (a' b':ℕ) (r':ActualEisensteinCubic.O) (hr':Supported (Ideal.span {r'}))
    (hx':f^4*w=u'.val*lambda^a'*(2:ActualEisensteinCubic.O)^b'*r')
    (hA:rowPowerfulPart I=rowPowerfulPart J)
    (hT:rowMaskPart I (Ideal.span {m}*F)=rowMaskPart J (Ideal.span {m}*F))
    (P:completedReflectionPool I (Ideal.span {m}*F)) :
    (normalizedFactors (goodMaskMovingIdeal g r)).count P.val % 6=
      (normalizedFactors (goodMaskMovingIdeal g r')).count P.val % 6 := by
  let:P.val.IsMaximal:=completedReflectionPool_maximal I (Ideal.span {m}*F) P
  have hgood:=completedReflectionPool_good I (Ideal.span {m}*F) P
  have hodd:=completedReflectionPool_odd I (Ideal.span {m}*F) P
  rw [goodMaskMovingIdeal_exponent I F hI hF m f z hf hz um am bm g hg hm u a b r hr hx P.val hgood hodd,
    goodMaskMovingIdeal_exponent J F hJ hF m f w hf hw um am bm g hg hm u' a' b' r' hr' hx' P.val hgood hodd]
  exact completedReflectionPool_exponent_eq I J F (Ideal.span {m}*F) hI hJ
    (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF.ne_zero) hA hT P

end CanonicalRowCompletion

namespace CubicEisenstein

section
open scoped Classical BigOperators MatrixGroups Matrix

open CubicKubota EisensteinCuspModThree ConcreteTraceCRT CompletedGauss CompletedDyadic
namespace FixedCuspShape
variable {H:SL(2,ActualEisensteinCubic.O)} (s:FixedCuspShape H)

lemma amplitude_source_nonzero (p:ThetaFullIndex)
    (hp:s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val≠0) :
    (sourceCuspCoefficients s.index).value (thetaFullFrequency p)≠0 := by
  intro hz
  apply hp
  have hz':(sourceCuspCoefficients s.index).value
      (fixedCuspArrayIndex p.1 p.2.1 p.2.2.1.val p.2.2.2.val)=0:=by
    simpa only [thetaFullFrequency_eq_fixedCuspArrayIndex] using hz
  simp only [amplitude,fixedConjugateCuspArray,fixedCuspArray,hz',zero_div,ite_self,
    star_zero,zero_mul]

lemma amplitude_integral_phase (p:ThetaFullIndex) (c d:ActualEisensteinCubic.O) (hc:c≠0) :
    s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val *
      ShortDraftTrace.breveE (cuspFrequency (thetaFullFrequency p)*eisEmbedding (s.upper 0 0)^2*
        (eisEmbedding d/eisEmbedding c)/(sourceCuspScale s.index:ℂ)) =
    s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val *
      ShortDraftTrace.breveE (-(eisEmbedding d*
        (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency p))/eisLam^4))/
          eisEmbedding c) := by
  by_cases hp:s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val=0
  · rw [hp,zero_mul,zero_mul]
  · rw [sourceCuspPhaseNumerator_phase s.index (s.upper 0 0) (thetaFullFrequency p) c d hc
      (s.amplitude_source_nonzero p hp)]

lemma datum_integral_phase (g:levelTwo) (c:ActualEisensteinCubic.O) (hc:c≠0)
    (hg:((g:SL(2,ActualEisensteinCubic.O))*H) 1 0=c) (p:ThetaFullIndex) :
    (fixedConjugateCuspArray s.index p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
      sourceFrequencyAngle (thetaFullFrequency p))*
      ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency p)*
        ((s.datum g (by rwa [hg])).dualPoint/(sourceCuspScale s.index:ℂ))) =
    s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
      ShortDraftTrace.breveE (-(eisEmbedding (((g:SL(2,ActualEisensteinCubic.O))*H) 1 1)*
        (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency p))/eisLam^4))/
          eisEmbedding c) := by
  have hphase:=s.datum_additive_phase g (by rwa [hg])
    (cuspFrequency (thetaFullFrequency p)) (sourceCuspScale s.index:ℂ)
  simp only [hg] at hphase
  calc
    _=s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
        ShortDraftTrace.breveE (cuspFrequency (thetaFullFrequency p)*eisEmbedding (s.upper 0 0)^2*
          (eisEmbedding (((g:SL(2,ActualEisensteinCubic.O))*H) 1 1)/eisEmbedding c)/(sourceCuspScale s.index:ℂ)) := by
      rw [show -cuspFrequency (thetaFullFrequency p)*
          ((s.datum g (by rwa [hg])).dualPoint/(sourceCuspScale s.index:ℂ))=
        -cuspFrequency (thetaFullFrequency p)*(s.datum g (by rwa [hg])).dualPoint/
          (sourceCuspScale s.index:ℂ) by ring,hphase]
      unfold amplitude
      rw [←thetaFullFrequency_eq_fixedCuspArrayIndex]
      ring
    _=_:=s.amplitude_integral_phase p c _ hc

def stratumShapeFactor (c:ActualEisensteinCubic.O) : ℂ :=
  -star (levelTwoComplexCharacter s.gamma)*eisEmbedding (s.upper 0 0)^2*
    ((Ideal.absNorm (Ideal.span {c}):ℝ):ℂ)/eisEmbedding c^2

lemma datum_common_row_factor (g:levelTwo) (c:ActualEisensteinCubic.O) (hc:c≠0)
    (hg:((g:SL(2,ActualEisensteinCubic.O))*H) 1 0=c) :
    (s.datum g (by rwa [hg])).multiplier*((Ideal.absNorm (Ideal.span {c}):ℝ):ℂ)=
      s.stratumShapeFactor c*star (levelTwoComplexCharacter g) := by
  have hm:=s.smoothed_row_factor g (by rwa [hg])
  simp only [s.datum_heightScale,hg,ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span] at hm
  rw [hm]
  unfold stratumShapeFactor
  ring

end FixedCuspShape
end

open scoped Classical BigOperators ContDiff MatrixGroups Matrix

open CubicKubota EisensteinCuspModThree ConcreteTraceCRT CompletedGauss CompletedDyadic
namespace FixedCuspShape
variable {H:SL(2,ActualEisensteinCubic.O)} (s:FixedCuspShape H)

theorem sum_smoothedKernel_integral_phase {ι:Type*} [Fintype ι]
    (g:ι→levelTwo) (c:ActualEisensteinCubic.O) (hc:c≠0) (hC:∀v,((g v:SL(2,ActualEisensteinCubic.O))*H) 1 0=c)
    (w:ι→ℂ) (W:ℝ→ℂ) (a b:ℝ) (ha:0< a) (hsupp:Function.support W⊆Set.Icc a b)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X) :
    (∑v,w v*(s.datum (g v) (by rw [hC v];exact hc)).smoothedKernel W X)=
      fixedRadialCoefficientScalar*s.stratumShapeFactor c*
      ∑'p:ThetaFullIndex,
        (s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val /
          ((ramifiedScale 1 completedRamifiedStep p.2.1*
            Real.sqrt (Ideal.absNorm p.2.2.1.val:ℝ)*(Ideal.absNorm p.2.2.2.val:ℝ):ℝ):ℂ))*
        CubicReflectionKernel.paperKernel (Vstar W)
          ((X/(27*(sourceCuspScale s.index)^2*(Ideal.absNorm (Ideal.span {c}):ℝ)^2))*
            (ramifiedScale 1 completedRamifiedStep p.2.1)^3*
            (Ideal.absNorm p.2.2.1.val:ℝ)*(Ideal.absNorm p.2.2.2.val:ℝ)^3)*
        (∑v,w v*star (levelTwoComplexCharacter (g v))*
          ShortDraftTrace.breveE (-(eisEmbedding (((g v:SL(2,ActualEisensteinCubic.O))*H) 1 1)*
            (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency p))/eisLam^4))/
              eisEmbedding c)) := by
  let d:ι→SourceCuspDatum:=fun v=> s.datum (g v) (by rw [hC v];exact hc)
  have hindex:∀v,(d v).index=s.index:=fun _=> rfl
  have hheight:∀v,(d v).heightScale=(Ideal.absNorm (Ideal.span {c}):ℝ):=by
    intro v
    dsimp only [d]
    rw [s.datum_heightScale,hC v,ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  have he:=sum_smoothedKernel_common_cusp d w s.index (Ideal.absNorm (Ideal.span {c}):ℝ)
    hindex hheight W a b ha hsupp hW X hX
  rw [he]
  conv_rhs => rw [mul_assoc]
  apply congrArg (fun z:ℂ=> fixedRadialCoefficientScalar*z)
  rw [←tsum_mul_left]
  apply tsum_congr
  intro p
  rw [sourceCusp_full_index_kernel_argument p s.index (Ideal.absNorm (Ideal.span {c}):ℝ) X]
  let A:ℂ:=fixedConjugateCuspArray s.index p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
    sourceFrequencyAngle (thetaFullFrequency p)
  let B:ℂ:=s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val
  let lengthScale:ι→ℂ:=fun v=> w v*((d v).multiplier*((Ideal.absNorm (Ideal.span {c}):ℝ):ℂ))*
    ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency p)*((d v).dualPoint/(sourceCuspScale s.index:ℂ)))
  let R:ι→ℂ:=fun v=> w v*star (levelTwoComplexCharacter (g v))*
    ShortDraftTrace.breveE (-(eisEmbedding (((g v:SL(2,ActualEisensteinCubic.O))*H) 1 1)*
      (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency p))/eisLam^4))/eisEmbedding c)
  have hs:A*(∑v,lengthScale v)=s.stratumShapeFactor c*B*(∑v,R v):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    dsimp only [lengthScale,R]
    calc
      _=w v*(((d v).multiplier*((Ideal.absNorm (Ideal.span {c}):ℝ):ℂ))*
          (A*ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency p)*
            ((d v).dualPoint/(sourceCuspScale s.index:ℂ))))):=by ring
      _=w v*((s.stratumShapeFactor c*star (levelTwoComplexCharacter (g v)))*
          (B*ShortDraftTrace.breveE (-(eisEmbedding (((g v:SL(2,ActualEisensteinCubic.O))*H) 1 1)*
            (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency p))/eisLam^4))/eisEmbedding c))):=by
        rw [s.datum_common_row_factor (g v) c hc (hC v),s.datum_integral_phase (g v) c hc (hC v) p]
      _=_:=by ring
  let D:ℂ:=((ramifiedScale 1 completedRamifiedStep p.2.1*
    Real.sqrt (Ideal.absNorm p.2.2.1.val:ℝ)*(Ideal.absNorm p.2.2.2.val:ℝ):ℝ):ℂ)
  let K:ℂ:=CubicReflectionKernel.paperKernel (Vstar W)
    ((X/(27*(sourceCuspScale s.index)^2*(Ideal.absNorm (Ideal.span {c}):ℝ)^2))*
      (ramifiedScale 1 completedRamifiedStep p.2.1)^3*
      (Ideal.absNorm p.2.2.1.val:ℝ)*(Ideal.absNorm p.2.2.2.val:ℝ)^3)
  change A/D*K*(∑v,lengthScale v)=s.stratumShapeFactor c*(B/D*K*(∑v,R v))
  calc
    _=(A*(∑v,lengthScale v))/D*K:=by ring
    _=(s.stratumShapeFactor c*B*(∑v,R v))/D*K:=by rw [hs]
    _=_:=by ring

lemma stratumShapeFactor_norm (c:ActualEisensteinCubic.O) (hc:c≠0) : ‖s.stratumShapeFactor c‖=1 := by
  have hu:‖eisEmbedding (s.upper 0 0)‖=1:=by
    rcases s.upper_unit with ⟨u,hu⟩
    rw [←hu]
    exact GaussGeneratorTransport.norm_eisEmbedding_unit u
  have hn:‖eisEmbedding c‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hc))
  rw [stratumShapeFactor,norm_div,norm_mul,norm_mul,norm_neg,norm_star,
    norm_levelTwoComplexCharacter,norm_pow,hu,one_pow,one_mul,one_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    ←ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  exact div_self hn

end FixedCuspShape
end CubicEisenstein

open scoped BigOperators Classical ContDiff

namespace CompletedGauss

section
open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve CompletedDyadic

def fixedCuspArrayWithPhase (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) : ℂ :=
  phaseArray m n b*fixedConjugateCuspArray cusp u m n b

lemma fixedCuspArrayWithPhase_norm_le_one (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) : ‖fixedCuspArrayWithPhase cusp u phaseArray m n b‖≤1 := by
  rw [fixedCuspArrayWithPhase,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (hphase m n b)).trans (fixedConjugateCuspArray_norm_le_one cusp u m n b)

lemma fixedCuspArrayWithPhase_zero (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (m:ℕ) (n b:Ideal ActualEisensteinCubic.O)
    (h:¬fixedCuspArrayEligible n b) : fixedCuspArrayWithPhase cusp u phaseArray m n b=0 := by
  simp only [fixedCuspArrayWithPhase,fixedConjugateCuspArray,
    fixedCuspArray_zero_of_ineligible _ _ _ _ _ h,star_zero,mul_zero]

namespace ReflectedBranchData

def extractedFixedCuspArrayWithPhase {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) : ℂ :=
  fixedCuspArrayWithPhase cusp u phaseArray m
    (reflectionExtractedDivisor (fun p:d.primes=> p.val)
      (fun p=> completedLocalExponent I F p.val) d.label 1*n)
    (reflectionExtractedDivisor (fun p:d.primes=> p.val)
      (fun p=> completedLocalExponent I F p.val) d.label 2*b)

lemma extractedFixedCuspArrayWithPhase_norm_le_one {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) : ‖d.extractedFixedCuspArrayWithPhase cusp u phaseArray m n b‖≤1 :=
  fixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase m _ _

lemma extractedFixedCuspArrayWithPhase_eq {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) :
    d.extractedFixedCuspArrayWithPhase cusp u phaseArray m n b=
      phaseArray m
        (reflectionExtractedDivisor (fun p:d.primes=> p.val)
          (fun p=> completedLocalExponent I F p.val) d.label 1*n)
        (reflectionExtractedDivisor (fun p:d.primes=> p.val)
          (fun p=> completedLocalExponent I F p.val) d.label 2*b)*
      d.extractedFixedCuspArray cusp u m n b := rfl

lemma extractedFixedCuspArrayWithPhase_zero {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (m:ℕ) (n b:Ideal ActualEisensteinCubic.O)
    (h:¬fixedCuspArrayEligible
      (reflectionExtractedDivisor (fun p:d.primes=> p.val)
        (fun p=> completedLocalExponent I F p.val) d.label 1*n)
      (reflectionExtractedDivisor (fun p:d.primes=> p.val)
        (fun p=> completedLocalExponent I F p.val) d.label 2*b)) :
    d.extractedFixedCuspArrayWithPhase cusp u phaseArray m n b=0 :=
  fixedCuspArrayWithPhase_zero cusp u phaseArray m _ _ h

def withExtractedFixedCuspArrayWithPhase {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀m k,‖rowPhase m k‖≤1) : ReflectedBranchData levelBound K I F Q :=
  d.withCanonicalCuspArray (d.extractedFixedCuspArrayWithPhase cusp u phaseArray)
    (fun m n b=> d.extractedFixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase m n.val b.val)
    rowPhase hrow

lemma withExtractedFixedCuspArrayWithPhase_amplitude {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀m k,‖rowPhase m k‖≤1) (i:ℕ×ℕ×ℕ) (n b:Ideal ActualEisensteinCubic.O) :
    (d.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow).amplitude i n b=
      d.extractedFixedCuspArrayWithPhase cusp u phaseArray i.1 n b := rfl

theorem withExtractedFixedCuspArrayWithPhase_value {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀m k,‖rowPhase m k‖≤1)
    (W:ℝ→ℂ) (a b:ℝ) (ha:0< a)
    (hsupp:Function.support W⊆Set.Icc a b) (hW:ContDiff ℝ ∞ W)
    (X ρ q:ℝ) (hX:0< X) (hρ:0<ρ) (hq:1< q)
    (hK:0< completedResidualScale K I Q)
    (k:idealRange (completedResidualScale K I Q))
    (hk:completedResidualScale K I Q/2≤(Ideal.absNorm k.val:ℝ)) :
    (d.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow).value W X ρ q k=
      d.rawValue (d.extractedFixedCuspArrayWithPhase cusp u phaseArray) rowPhase W X ρ q k :=
  d.withCanonicalCuspArray_value (d.extractedFixedCuspArrayWithPhase cusp u phaseArray)
    (fun m n b=> d.extractedFixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase m n.val b.val)
    rowPhase hrow W a b ha hsupp hW X ρ q hX hρ hq hK k hk

end ReflectedBranchData
end
section

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve CompletedDyadic

def sixPhaseFixedCuspBranch (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    ReflectedBranchData levelBound K I F Q :=
  (sixReflectedBranch I F Q hI hQ K levelBound levelScale hlevel hbound e
    (fixedCuspArrayWithPhase cusp u phaseArray)
    (fixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase) rowPhase hrow).withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow

lemma sixPhaseFixedCuspBranch_primes (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    (sixPhaseFixedCuspBranch I F Q hI hQ K levelBound levelScale hlevel hbound e cusp u
      phaseArray hphase rowPhase hrow).primes=reflectionActivePool I Q e := rfl

lemma sixPhaseFixedCuspBranch_amplitude (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1)
    (i:ℕ×ℕ×ℕ) (n b:Ideal ActualEisensteinCubic.O) :
    let d:=sixPhaseFixedCuspBranch I F Q hI hQ K levelBound levelScale hlevel hbound e cusp u
      phaseArray hphase rowPhase hrow
    let D:=reflectionExtractedDivisor (fun p:d.primes=> p.val)
      (fun p=> completedLocalExponent I F p.val) d.label 1
    let E:=reflectionExtractedDivisor (fun p:d.primes=> p.val)
      (fun p=> completedLocalExponent I F p.val) d.label 2
    d.amplitude i n b=phaseArray i.1 (D*n) (E*b)*fixedConjugateCuspArray cusp u i.1 (D*n) (E*b) := rfl

lemma sixPhaseFixedCuspBranch_scale (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K X levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    let d:=sixPhaseFixedCuspBranch I F Q hI hQ K levelBound levelScale hlevel hbound e cusp u
      phaseArray hphase rowPhase hrow
    completedBranchScale K (X/d.levelScale) I F Q (fun P:d.primes=> P.val) d.label=
      completedBranchScale K (X/levelScale) I F Q
        (fun P:reflectionActivePool I Q e=> P.val) (reflectionActiveLabel I Q e) := rfl

end

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve LocalReflectionBrackets

def sixPhaseFixedCuspFiber (rays:ℕ) (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound:ℝ) (levelScale:SixReflectionIndex rays I Q→ℝ)
    (hlevel:∀x,0< levelScale x) (hlevelBound:∀x,levelScale x≤ levelBound)
    (cusp:SixReflectionIndex rays I Q→Fin 3) (unit:SixReflectionIndex rays I Q→ActualEisensteinCubic.Oˣ)
    (phaseArray:SixReflectionIndex rays I Q→ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ)
    (hphase:∀x m n b,‖phaseArray x m n b‖≤1)
    (rayWeight:SixReflectionIndex rays I Q→ℂ) (hray:∀x,‖rayWeight x‖≤1)
    (rowPhase:SixReflectionIndex rays I Q→ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀x m k,‖rowPhase x m k‖≤1) : ReflectedFiberData rays levelBound K I F Q where
  pool:=completedReflectionPool I Q
  maximal:=completedReflectionPool_maximal I Q
  divides:=completedReflectionPool_divides I Q hI hQ
  branch:=fun x=> sixPhaseFixedCuspBranch I F Q hI hQ K levelBound (levelScale x) (hlevel x) (hlevelBound x)
    x.2 (cusp x) (unit x) (phaseArray x) (hphase x) (rowPhase x) (hrow x)
  weight:=fun x=> rayWeight x*reflectionSixInactiveWeight I F Q x.2
  weight_bound:=by
    intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (hray x)).trans (reflectionSixInactiveWeight_norm_le_one I F Q x.2)

theorem sixPhaseFixedCuspFiber_value (rays:ℕ) (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound:ℝ) (levelScale:SixReflectionIndex rays I Q→ℝ)
    (hlevel:∀x,0< levelScale x) (hlevelBound:∀x,levelScale x≤ levelBound)
    (cusp:SixReflectionIndex rays I Q→Fin 3) (unit:SixReflectionIndex rays I Q→ActualEisensteinCubic.Oˣ)
    (phaseArray:SixReflectionIndex rays I Q→ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ)
    (hphase:∀x m n b,‖phaseArray x m n b‖≤1)
    (rayWeight:SixReflectionIndex rays I Q→ℂ) (hray:∀x,‖rayWeight x‖≤1)
    (rowPhase:SixReflectionIndex rays I Q→ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀x m k,‖rowPhase x m k‖≤1)
    (W:ℝ→ℂ) (X ρ q:ℝ) (k:idealRange (completedResidualScale K I Q)) :
    let d:=sixPhaseFixedCuspFiber rays I F Q hI hQ K levelBound levelScale hlevel hlevelBound
      cusp unit phaseArray hphase rayWeight hray rowPhase hrow
    d.value W X ρ q k=
      ∑t:Fin rays,∑A:Finset (completedReflectionPool I Q),∑e:A→Fin 3,
        reflectionInactiveStratumWeight I F Q A*rayWeight (t,encodeReflectionSix ⟨A,e⟩)*
          (d.branch (t,encodeReflectionSix ⟨A,e⟩)).value W X ρ q k := by
  dsimp only
  rw [ReflectedFiberData.value,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _=∑e:completedReflectionPool I Q→Fin 6,reflectionSixInactiveWeight I F Q e*
      (rayWeight (t,e)*(sixPhaseFixedCuspBranch I F Q hI hQ K levelBound (levelScale (t,e))
        (hlevel (t,e)) (hlevelBound (t,e)) e (cusp (t,e)) (unit (t,e))
        (phaseArray (t,e)) (hphase (t,e)) (rowPhase (t,e)) (hrow (t,e))).value W X ρ q k) := by
          apply Finset.sum_congr rfl
          intro e _
          dsimp only [sixPhaseFixedCuspFiber]
          ring
    _=_ := by
      rw [sum_reflectionSixInactiveWeight_unpad]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [sixPhaseFixedCuspFiber]
      exact (mul_assoc _ _ _).symm

end CompletedGauss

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

section
open scoped BigOperators Classical MatrixGroups

namespace ShortDraftCusp
open ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT

lemma A4PhaseFromResidue_norm (c0:ActualEisensteinCubic.O) (hc0:c0≠0)
    (v:ActualEisensteinCubic.O⧸Ideal.span {ramifiedTraceLambda^3*c0}) (x:ActualEisensteinCubic.O) :
    ‖A4PhaseFromResidue c0 hc0 v x‖=1 := by
  let:Finite (ActualEisensteinCubic.O⧸Ideal.span {ramifiedTraceLambda^3*c0}):=
    finite_quotient_span (A4_bad_modulus_ne_zero c0 hc0)
  unfold A4PhaseFromResidue
  exact AddChar.norm_apply _ _
end ShortDraftCusp

namespace CubicEisenstein
open ActualEisensteinCubic CompletedGauss ShortDraftCusp ConcreteTraceCRT

lemma sourceFrequencyAngle_norm_le_one (h:ActualEisensteinCubic.O) : ‖sourceFrequencyAngle h‖≤1 := by
  by_cases hh:h=0
  · simp only [hh,sourceFrequencyAngle,map_zero,norm_zero,Complex.ofReal_zero,div_zero]
    norm_num
  · exact (sourceFrequencyAngle_norm h hh).le

namespace FixedCuspShape
variable {H:SL(2,ActualEisensteinCubic.O)} (s:FixedCuspShape H)

def reflectionStaticPhase (c0:ActualEisensteinCubic.O) (hc0:c0≠0)
    (v:ActualEisensteinCubic.O⧸Ideal.span {ramifiedTraceLambda^3*c0})
    (dualNumerator:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ)
    (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) : ℂ :=
  sourceFrequencyAngle (fixedCuspArrayIndex u m I J)*
    ShortDraftTrace.breveE (-cuspFrequency (fixedCuspArrayIndex u m I J)*
      eisEmbedding (s.upper 0 0*s.upper 0 1)/(sourceCuspScale s.index:ℂ))*
    A4PhaseFromResidue c0 hc0 v (dualNumerator m I J)

lemma reflectionStaticPhase_norm_le_one (c0:ActualEisensteinCubic.O) (hc0:c0≠0)
    (v:ActualEisensteinCubic.O⧸Ideal.span {ramifiedTraceLambda^3*c0})
    (dualNumerator:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ)
    (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) : ‖s.reflectionStaticPhase c0 hc0 v dualNumerator u m I J‖≤1 := by
  simp only [reflectionStaticPhase,norm_mul,breveE_norm,A4PhaseFromResidue_norm,mul_one]
  exact sourceFrequencyAngle_norm_le_one _

lemma fixedCuspArrayWithPhase_reflectionStaticPhase (c0:ActualEisensteinCubic.O) (hc0:c0≠0)
    (v:ActualEisensteinCubic.O⧸Ideal.span {ramifiedTraceLambda^3*c0})
    (dualNumerator:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ)
    (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) :
    fixedCuspArrayWithPhase s.index u (s.reflectionStaticPhase c0 hc0 v dualNumerator u) m I J=
      s.amplitude u m I J*A4PhaseFromResidue c0 hc0 v (dualNumerator m I J) := by
  unfold fixedCuspArrayWithPhase reflectionStaticPhase amplitude
  ring

end FixedCuspShape
end CubicEisenstein
end

open scoped Classical BigOperators

namespace CanonicalRowCompletion
open ActualEisensteinCubic CanonicalQuadraticSieve CanonicalCoefficientClass

def reflectionConductor (q:ℕ) : ActualEisensteinCubic.O := (2592*q:ℕ)

def reflectionExcludedPrimes (q:ℕ) : Finset (Ideal ActualEisensteinCubic.O) :=
  gcdMaskPrimes (Ideal.span {reflectionConductor q})

lemma reflectionConductor_ne_zero (q:ℕ) (hq:q≠0) : reflectionConductor q≠0 := by
  unfold reflectionConductor
  exact_mod_cast Nat.mul_ne_zero (by decide : 2592≠0) hq

lemma reflectionConductor_ideal (q:ℕ) :
    Ideal.span {reflectionConductor q}=
      Ideal.span {(9:ActualEisensteinCubic.O)}*(fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) := by
  rw [fixedBaseConductor_principal,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton]
  congr 1
  unfold reflectionConductor
  push_cast
  ring_nf

lemma reflectionExcludedPrimes_bad (q:ℕ) :
    fixedBadPrimes⊆reflectionExcludedPrimes q := Finset.subset_union_left

lemma reflectionExcludedPrimes_prime (q:ℕ) (P:Ideal ActualEisensteinCubic.O)
    (hP:P∈reflectionExcludedPrimes q) : Prime P := by
  let:P.IsMaximal:=gcdMaskPrimes_maximal _ ⟨P,hP⟩
  exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance

lemma reflectionConductor_prime_mem (q:ℕ) (hq:q≠0) (P:Ideal ActualEisensteinCubic.O)
    (hP:Prime P) (hd:P∣Ideal.span {reflectionConductor q}) :
    P∈reflectionExcludedPrimes q := by
  apply Finset.mem_union_right
  apply Multiset.mem_toFinset.mpr
  apply (Ideal.mem_normalizedFactors_iff (Ideal.span_singleton_eq_bot.not.mpr
    (reflectionConductor_ne_zero q hq))).mpr
  exact ⟨Ideal.isPrime_of_prime hP,Ideal.dvd_iff_le.mp hd⟩

lemma reflectionExcludedGenerator_ne_zero (q:ℕ) :
    excludedGenerator (reflectionExcludedPrimes q)≠0 := by
  apply ConcretePrimeRowBridge.idealGenerator_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun P hP=>(reflectionExcludedPrimes_prime q P hP).ne_zero)

lemma reflectionExcludedGenerator_bad (q:ℕ) :
    lambda∣excludedGenerator (reflectionExcludedPrimes q) ∧
      (2:ActualEisensteinCubic.O)∣excludedGenerator (reflectionExcludedPrimes q) := by
  constructor
  · apply Ideal.mem_span_singleton.mp
    exact excludedGenerator_mem _ (reflectionExcludedPrimes_bad q (by simp [fixedBadPrimes]))
  · apply Ideal.mem_span_singleton.mp
    exact excludedGenerator_mem _ (reflectionExcludedPrimes_bad q (by simp [fixedBadPrimes]))

lemma reflectionConductor_coprime_of_not_excluded (q:ℕ) (hq:q≠0)
    (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hP:P∉reflectionExcludedPrimes q) :
    IsCoprime (Ideal.span {reflectionConductor q}) P := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra ht
  have he:P=Ideal.span {reflectionConductor q}⊔P:=
    (show P.IsMaximal from inferInstance).eq_of_le ht le_sup_right
  exact hP (reflectionConductor_prime_mem q hq P
    (Ideal.prime_of_isPrime (NeZero.ne P) inferInstance)
    (Ideal.dvd_iff_le.mpr (le_sup_left.trans he.symm.le)))

lemma reflectionConductor_coprime_primary (q:ℕ) (hq:q≠0)
    (p:ActualEisensteinCubic.O) [(Ideal.span {p}).IsMaximal]
    (hp:Ideal.span {p}∉reflectionExcludedPrimes q) :
    IsCoprime (reflectionConductor q) p :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp
    (reflectionConductor_coprime_of_not_excluded q hq _ hp)

lemma reflectionLevelBound_ge_one (q:ℕ) (hq:q≠0) :
    1≤ CubicEisenstein.fixedCuspLevelBound (reflectionConductor q) :=
  CubicEisenstein.fixedCuspLevelBound_ge_one _ (reflectionConductor_ne_zero q hq)

end CanonicalRowCompletion

open scoped BigOperators Classical

namespace CompletedGauss
open ActualEisensteinCubic UniqueFactorizationMonoid

lemma prime_dvd_rowResidualPart_iff (I Q P:Ideal ActualEisensteinCubic.O) (hP:Prime P) :
    P∣rowResidualPart I Q ↔ P∈normalizedFactors (rowSimplePart I) ∧ ¬P∣Q := by
  have hm:=UniqueFactorizationMonoid.mem_normalizedFactors_iff
    (squarefreeResidualPart_ne_zero (rowSimplePart I) Q) (p:=P)
  simp only [hP,true_and] at hm
  change P∣squarefreeResidualPart (rowSimplePart I) Q ↔ _
  rw [←hm]
  simp only [normalizedFactors_squarefreeResidualPart,Multiset.mem_filter]

lemma rowResidualPart_prime_fixed_mask (I Q Q0 P:Ideal ActualEisensteinCubic.O)
    (hP:Prime P) (hfree:¬Q0≤ P) :
    P∣rowResidualPart I (Q0*Q) ↔ P∣rowResidualPart I Q := by
  have hnd:¬P∣Q0:=by simpa only [Ideal.dvd_iff_le] using hfree
  rw [prime_dvd_rowResidualPart_iff I (Q0*Q) P hP,
    prime_dvd_rowResidualPart_iff I Q P hP,hP.dvd_mul]
  simp only [hnd,false_or]

theorem completedReflectionPool_fixed_mask_filter (I Q Q0:Ideal ActualEisensteinCubic.O)
    (hI:I≠0) (hQ:Q≠0) (hQ0:Q0≠0) :
    (completedReflectionPool I (Q0*Q)).filter (fun P=>¬Q0≤ P)=
      (completedReflectionPool I Q).filter (fun P=>¬Q0≤ P) := by
  ext P
  simp only [Finset.mem_filter,mem_completedReflectionPool I (Q0*Q) P hI (mul_ne_zero hQ0 hQ),
    mem_completedReflectionPool I Q P hI hQ]
  by_cases hP:Prime P
  · by_cases hfree:¬Q0≤ P
    · have hnd:¬P∣Q0:=by simpa only [Ideal.dvd_iff_le] using hfree
      have hdiv:P∣I*(Q0*Q) ↔ P∣I*Q:=by
        rw [hP.dvd_mul,hP.dvd_mul,hP.dvd_mul]
        simp only [hnd,false_or]
      rw [hdiv,rowResidualPart_prime_fixed_mask I Q Q0 P hP hfree]
    · simp only [hfree,and_false]
  · simp only [hP,false_and]

end CompletedGauss

namespace CanonicalRowCompletion
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve

theorem goodMaskNonresidualPool_full_mask (I F Q0:Ideal ActualEisensteinCubic.O)
    (hI:I≠0) (hF:F≠0) (hQ0:Q0≠0)
    (m f z:ActualEisensteinCubic.O) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) :
    (goodMaskNonresidualPool I F m g r).filter (fun P=>¬Q0≤ P)=
      (completedReflectionPool I (Q0*(Ideal.span {m}*F))).filter (fun P=>¬Q0≤ P) := by
  rw [completedReflectionPool_fixed_mask_filter I (Ideal.span {m}*F) Q0 hI
    (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF) hQ0]
  exact goodMaskNonresidualPool_free_eq I F Q0 hI hF m f z hm0 hf hz
    um am bm g hg hm u a b r hr hx

end CanonicalRowCompletion

open scoped BigOperators Classical MatrixGroups Matrix

namespace ShortDraftCusp

section
open ActualEisensteinCubic CubicEisenstein CubicKubota CubicJacobiGlobal ConcreteTraceCRT

theorem A3_ramified_character_of_relative_level (M:SL(2,ActualEisensteinCubic.O)) (u q r:ActualEisensteinCubic.O)
    (hG:M*(lowerCuspMatrix u)⁻¹∈levelThree)
    (ha:lambda^2∣M 0 0-1) (hr:lambda^2∣r-1) (hC:M 1 0=(u*q)*r) :
    complexCharacter ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩=
      eisEmbedding (symbol (-u) (M 0 0-u*M 0 1)*symbol q (M 0 0))*
        eisEmbedding (symbol (M 0 0) r) := by
  have hA:=levelThree_primary ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩
  change lambda^2∣(((M*(lowerCuspMatrix u)⁻¹:SL(2,ActualEisensteinCubic.O)):Matrix (Fin 2) (Fin 2) ActualEisensteinCubic.O) 0 0)-1 at hA
  rw [A3_ramified_relative_matrix] at hA
  have hdet:M 0 0*M 1 1-M 0 1*(u*(q*r))=1 := by
    have hd:=M.property
    simp only [Matrix.det_fin_two,hC] at hd
    linear_combination hd
  rw [A3_ramified_literal_character,hC,show (u*q)*r=u*(q*r) by ring,
    A3_ramified_global_factor _ _ _ _ _ _ hdet ha hA hr,map_mul]

theorem A3_unramified_character_of_relative_level (M:SL(2,ActualEisensteinCubic.O)) (u c0 r:ActualEisensteinCubic.O)
    (hG:M*(A3WeylCusp u)⁻¹∈levelThree)
    (hc:lambda^2∣M 1 0-1) (h9:(9:ActualEisensteinCubic.O)∣M 0 0*M 1 1) (hC:M 1 0=c0*r) :
    complexCharacter ⟨M*(A3WeylCusp u)⁻¹,hG⟩=
      eisEmbedding (symbol (M 0 0) c0)*eisEmbedding (symbol (M 0 0) r) := by
  have hb:=levelThree_primary ⟨M*(A3WeylCusp u)⁻¹,hG⟩
  change lambda^2∣(((M*(A3WeylCusp u)⁻¹:SL(2,ActualEisensteinCubic.O)):Matrix (Fin 2) (Fin 2) ActualEisensteinCubic.O) 0 0)-1 at hb
  rw [A3_unramified_relative_matrix] at hb
  have hdet:M 0 0*M 1 1-M 0 1*(c0*r)=1 := by
    simpa only [Matrix.det_fin_two,hC] using M.property
  rw [hC] at hc
  rw [A3_unramified_literal_character,A3_unramified_global_factor _ _ _ _ _ hdet hb hc h9,map_mul]

end

section
open ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT FiniteGaussPhase
open CompletedGauss CubicKubota CubicJacobiGlobal LocalReflectionBrackets
noncomputable local instance stratumMultiplierField (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Field (ActualEisensteinCubic.O⧸P) := Ideal.Quotient.field P
noncomputable local instance stratumMultiplierFintype (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Fintype (ActualEisensteinCubic.O⧸P) := Fintype.ofFinite _

theorem stratum_multiplier_of_cubic_factor {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (c0 U w x d0:ActualEisensteinCubic.O) (hc0:c0≠0)
    (hbez:U*(∏i,p i)+(ramifiedTraceLambda^3*w)*c0=1)
    (a b d:(∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→ActualEisensteinCubic.O)
    (κ:(∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→ℂ) (κ0:ℂ)
    (hκ:∀v,κ v=κ0*eisEmbedding (symbol (a v) (∏i,p i)))
    (hdet:∀v,a v*d v-b v*(c0*∏i,p i)=1)
    (hD:∀v,ramifiedTraceLambda^3*c0∣d v-d0)
    (σ ε:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)
    (hfreq:∀v i,Ideal.Quotient.mk (Ideal.span {p i}) (a v)=
      (σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(v i:ActualEisensteinCubic.O⧸Ideal.span {p i}))
    (hε:∀i,Ideal.Quotient.mk (Ideal.span {p i})
      (ramifiedTraceLambda^3*c0*cofactor p i)*(σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(ε i:ActualEisensteinCubic.O⧸Ideal.span {p i})=-1)
    (j:ι→ℕ) (hj:∀i,j i<6) :
    (∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,
      (∏i,finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i))
        (fun t=>(actualSextic (Ideal.span {p i}) (hg i)^j i) t) (v i))*
      star (κ v)*ShortDraftTrace.breveE (-(eisEmbedding (d v)*(eisEmbedding x/eisLam^4))/
        (eisEmbedding c0*eisEmbedding (∏i,p i)))) =
    (star κ0*A4BadPhase c0 hc0 d0 U x)*
    ∏i,(((actualSextic (Ideal.span {p i}) (hg i))⁻¹)^2) (σ i)*
      phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (ε i)*
      bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i) (Ideal.Quotient.mk _ x) := by
  let C:=star κ0*A4BadPhase c0 hc0 d0 U x
  let f:=fun i (v:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)=> frequencyRow
    (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i)
    (σ i) (ε i) (Ideal.Quotient.mk _ x) v
  have hpoint (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
      star (κ v)*ShortDraftTrace.breveE (-(eisEmbedding (d v)*(eisEmbedding x/eisLam^4))/
        (eisEmbedding c0*eisEmbedding (∏i,p i)))=
      C*∏i,frequencyMultiplier (actualSextic (Ideal.span {p i}) (hg i))
        (quotientTrace (p i) (hp i)) (σ i) (ε i) (Ideal.Quotient.mk _ x) (v i) := by
    have hbad:A4BadPhase c0 hc0 (d v) U x=A4BadPhase c0 hc0 d0 U x := by
      apply A4BadPhase_eq_of_residue
      convert dvd_mul_of_dvd_left (hD v) U using 1 ; ring
    have hlocal:=A3_A4_frequency_product p hp hcop hg (a v) (b v) c0 (d v)
      U w x hc0 (hdet v) hbez σ ε (fun i=>(v i:ActualEisensteinCubic.O⧸Ideal.span {p i})) (hfreq v) hε
    rw [hκ,star_mul]
    calc
      _=star κ0*(star (eisEmbedding (symbol (a v) (∏i,p i)))*
        ShortDraftTrace.breveE (-(eisEmbedding (d v)*(eisEmbedding x/eisLam^4))/
          (eisEmbedding c0*eisEmbedding (∏i,p i)))) := by ring
      _=_ := by rw [hlocal,hbad];dsimp only [C];ring
  calc
    _=C*∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,∏i,f i (v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [mul_assoc,hpoint]
      simp only [f,frequencyRow,Finset.prod_mul_distrib]
      ring
    _=C*∏i,∑v:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,f i v := by rw [Fintype.prod_sum]
    _=_ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact canonical_frequencyRow_units (Ideal.span {p i}) (hg i) (hchar i)
        (quotientTrace (p i) (hp i))
        (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) (hp i)) (j i) (hj i) (σ i) (ε i) _

end

open ActualEisensteinCubic CubicEisenstein CubicKubota CubicJacobiGlobal ConcreteTraceCRT

lemma A3_ramified_relative_primary (M:SL(2,ActualEisensteinCubic.O)) (u:ActualEisensteinCubic.O)
    (hG:M*(lowerCuspMatrix u)⁻¹∈levelThree) :
    lambda^2∣(M 0 0-u*M 0 1)-1 := by
  have hA:=levelThree_primary ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩
  change lambda^2∣(((M*(lowerCuspMatrix u)⁻¹:SL(2,ActualEisensteinCubic.O)):Matrix (Fin 2) (Fin 2) ActualEisensteinCubic.O) 0 0)-1 at hA
  rw [A3_ramified_relative_matrix] at hA
  exact hA

theorem A3_ramified_fixed_sector_character (M M0:SL(2,ActualEisensteinCubic.O)) (N u q r:ActualEisensteinCubic.O)
    (hG:M*(lowerCuspMatrix u)⁻¹∈levelThree)
    (hG0:M0*(lowerCuspMatrix u)⁻¹∈levelThree)
    (ha:lambda^2∣M 0 0-1) (ha0:lambda^2∣M0 0 0-1)
    (hr:lambda^2∣r-1) (hC:M 1 0=(u*q)*r)
    (h9N:(9:ActualEisensteinCubic.O)∣N) (hqN:q∣N) (huN:u∣N)
    (hA:N∣M 0 0-M0 0 0) (hB:N∣M 0 1-M0 0 1) :
    complexCharacter ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩=
      eisEmbedding (symbol (-u) (M0 0 0-u*M0 0 1)*symbol q (M0 0 0))*
        eisEmbedding (symbol (M 0 0) r) := by
  rw [A3_ramified_character_of_relative_level M u q r hG ha hr hC]
  rw [A3_ramified_fixed_factor_congr N q u (M 0 0) (M0 0 0) (M 0 1) (M0 0 1)
    h9N hqN huN ha ha0 (A3_ramified_relative_primary M u hG)
    (A3_ramified_relative_primary M0 u hG0) hA hB]

theorem A3_unramified_fixed_sector_character (M M0:SL(2,ActualEisensteinCubic.O)) (u c0 r:ActualEisensteinCubic.O)
    (hG:M*(A3WeylCusp u)⁻¹∈levelThree)
    (hc:lambda^2∣M 1 0-1) (h9:(9:ActualEisensteinCubic.O)∣M 0 0*M 1 1) (hC:M 1 0=c0*r)
    (hA:c0∣M 0 0-M0 0 0) :
    complexCharacter ⟨M*(A3WeylCusp u)⁻¹,hG⟩=
      eisEmbedding (symbol (M0 0 0) c0)*eisEmbedding (symbol (M 0 0) r) := by
  rw [A3_unramified_character_of_relative_level M u c0 r hG hc h9 hC,
    symbol_congr hA]

end ShortDraftCusp

namespace CubicEisenstein

section
open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CubicKubota
open CubicJacobiGlobal ShortDraftCusp ShortDraftCRT FiniteGaussPhase

structure ControlledStratumArithmetic {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) (N a0 c0:ActualEisensteinCubic.O) (numeratorMode:Bool) where
  lift : (∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→ι→ActualEisensteinCubic.O
  lift_period : ∀v i,N^2∣lift v i
  lift_residue : ∀v i,Ideal.Quotient.mk (Ideal.span {p i}) (lift v i)=(v i:ActualEisensteinCubic.O⧸Ideal.span {p i})
  U : ActualEisensteinCubic.O
  w : ActualEisensteinCubic.O
  bezout : U*(∏i,p i)+(ramifiedTraceLambda^3*w)*c0=1
  sigma : ∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ
  epsilon : ∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ
  sigma_value : ∀i,(sigma i:ActualEisensteinCubic.O⧸Ideal.span {p i})=
    Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^2*c0*cofactor p i)
  epsilon_value : ∀i,Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^3*c0*cofactor p i)*
    (sigma i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(epsilon i:ActualEisensteinCubic.O⧸Ideal.span {p i})=-1
  matrix : (∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→SL(2,ActualEisensteinCubic.O)
  numerator : ∀v,matrix v 0 0=finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)
  denominator : ∀v,matrix v 1 0=c0*∏i,p i
  matrix_fixed : ∀v i j,N∣matrix v i j-matrix (fun _=>1) i j
  conditions : ∀v,if numeratorMode then
    (9:ActualEisensteinCubic.O)∣matrix v 0 1 ∧ (3:ActualEisensteinCubic.O)∣matrix v 1 1-1
    else (3:ActualEisensteinCubic.O)∣matrix v 0 1+1 ∧ (9:ActualEisensteinCubic.O)∣matrix v 1 1

theorem exists_controlledStratumArithmetic {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hprimary:∀i,lambda^2∣p i-1)
    (N a0 c0:ActualEisensteinCubic.O) (hc0:c0≠0) (hN:(9:ActualEisensteinCubic.O)*c0∣N)
    (mode:Bool) (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (hac:IsCoprime a0 c0) (hNp:∀i,IsCoprime N (p i)) :
    Nonempty (ControlledStratumArithmetic p N a0 c0 mode) := by
  have h9N:(9:ActualEisensteinCubic.O)∣N:=(dvd_mul_right 9 c0).trans hN
  have hcN:c0∣N:=(dvd_mul_left c0 9).trans hN
  have hD9:ramifiedTraceLambda^3*c0∣(9:ActualEisensteinCubic.O)*c0 := by
    refine ⟨ramifiedTraceLambda,?_⟩
    rw [←A4_traceLambda_pow_four]
    ring
  have hDN:ramifiedTraceLambda^3*c0∣N:=hD9.trans hN
  have hl9:ramifiedTraceLambda∣(9:ActualEisensteinCubic.O) := by
    rw [←A4_traceLambda_pow_four]
    exact dvd_pow_self _ (by decide)
  have hlN:ramifiedTraceLambda∣N:=hl9.trans h9N
  have hstdN:lambda^2∣N:=lambda_sq_dvd_three.trans
    ((show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans h9N)
  let r:ActualEisensteinCubic.O:=∏i,p i
  have hr:lambda^2∣r-1:=primary_finset_product Finset.univ p (fun i _=> hprimary i)
  have hNr:IsCoprime N r:=IsCoprime.prod_right (fun i _=> hNp i)
  have hrNc:IsCoprime r (N*c0):=hNr.symm.mul_right
    (hNr.symm.of_isCoprime_of_dvd_right hcN)
  obtain ⟨U,w,huw⟩:=hNr.symm.of_isCoprime_of_dvd_right hDN
  have hbez:U*r+(ramifiedTraceLambda^3*w)*c0=1 := by linear_combination huw
  obtain ⟨σ,ε,hσ,hε⟩:=exists_A4_local_units p hp hcop c0 U w hbez
  have hlf (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ):=exists_strong_unit_frequency_lifts N p hNp v
  choose lift hlift hres hlcop using hlf
  let a:=fun v=> finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)
  have hap (ha0:lambda^2∣a0-1):∀v,lambda^2∣a v-1 := by
    intro v
    have hfixed:N∣a v-a0*r:=finiteCrossNumerator_fixed N a0 c0 ramifiedTraceLambda p (lift v)
      (fun i=>(dvd_pow_self N (by decide : (2:ℕ)≠0)).trans (hlift v i))
    have hbas:=primary_mul a0 r ha0 hr
    convert dvd_add (hstdN.trans hfixed) hbas using 1 ; ring
  have hpairs:Pairwise (Function.onFun IsCoprime p):=by
    intro i k hik
    exact (Ideal.isCoprime_span_singleton_iff _ _).mp (hcop hik)
  have hacop:∀v,IsCoprime (a v) (c0*r) := by
    intro v
    exact finiteCrossNumerator_coprime a0 c0 ramifiedTraceLambda p (lift v) hac hpairs
      (fun i=>(hNp i).of_isCoprime_of_dvd_left hcN)
      (fun i=>(hNp i).of_isCoprime_of_dvd_left hlN) (hlcop v)
  have hfixed:∀v z,(fun (_:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)=>()) v=()→N*c0∣a v-a z := by
    intro v z _
    exact finiteCrossNumerator_fixed_sector N a0 c0 ramifiedTraceLambda p (lift v)
      p (lift z) hcN (hlift v) (hlift z) (by simp)
  have hcompletes:∃(b d:(∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→ActualEisensteinCubic.O)
      (C:Matrix (Fin 2) (Fin 2) (ActualEisensteinCubic.O⧸Ideal.span {N})),
      (∀v,a v*d v-b v*(c0*r)=1) ∧
      (∀v,if mode then (9:ActualEisensteinCubic.O)∣b v ∧ (3:ActualEisensteinCubic.O)∣d v-1 else (3:ActualEisensteinCubic.O)∣b v+1 ∧ (9:ActualEisensteinCubic.O)∣d v) ∧
      ∀v,(!![a v,b v;c0*r,d v]:Matrix (Fin 2) (Fin 2) ActualEisensteinCubic.O).map (Ideal.Quotient.mk (Ideal.span {N}))=C := by
    cases mode
    · obtain ⟨b,d,C,hd,hb,hz,hm⟩:=exists_primary_denominator_sector_completions N c0 h9N hbase
        (fun (_:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)=>()) a (fun _=> r)
        (fun _=> hr) hacop (fun _=> hrNc) (fun v z _=> hfixed v z rfl) (fun _ _ _=> by simp)
      exact ⟨b,d,C (),hd,fun v=>⟨hb v,hz v⟩,hm⟩
    · obtain ⟨b,d,C,hd,hb,hz,hm⟩:=exists_primary_numerator_sector_completions N c0 hc0 h9N
        (fun (_:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)=>()) a (fun _=> r)
        (hap hbase) (fun _=> hr) hacop (fun _=> hrNc)
        (fun v z _=> hfixed v z rfl) (fun _ _ _=> by simp)
      exact ⟨b,d,C (),hd,fun v=>⟨hb v,hz v⟩,hm⟩
  obtain ⟨b,d,C,hdet,hconditions,hmat⟩:=hcompletes
  let mat:=fun v=> controlledCompletionMatrix (a v) (b v) (c0*r) (d v) (hdet v)
  have hentry (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) (i j:Fin 2):
      N∣(mat v) i j-(mat (fun _=>1)) i j := by
    have he:=congrArg (fun T:Matrix (Fin 2) (Fin 2) (ActualEisensteinCubic.O⧸Ideal.span {N})=> T i j)
      ((hmat v).trans (hmat (fun _=>1)).symm)
    change Ideal.Quotient.mk (Ideal.span {N}) ((mat v) i j)=
      Ideal.Quotient.mk (Ideal.span {N}) ((mat (fun _=>1)) i j) at he
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  exact ⟨{
    lift := lift
    lift_period := hlift
    lift_residue := hres
    U := U
    w := w
    bezout := hbez
    sigma := σ
    epsilon := ε
    sigma_value := hσ
    epsilon_value := hε
    matrix := mat
    numerator := fun _=> rfl
    denominator := fun _=> rfl
    matrix_fixed := hentry
    conditions := hconditions
  }⟩

end

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CubicKubota
open CubicJacobiGlobal ShortDraftCusp ShortDraftCRT FiniteGaussPhase
namespace ControlledStratumArithmetic
variable {ι:Type*} [Fintype ι] {p:ι→ActualEisensteinCubic.O} {N a0 c0:ActualEisensteinCubic.O} {mode:Bool}

lemma frequency_congruence (D:ControlledStratumArithmetic p N a0 c0 mode)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) (i:ι) :
    Ideal.Quotient.mk (Ideal.span {p i}) (D.matrix v 0 0)=
      (D.sigma i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(v i:ActualEisensteinCubic.O⧸Ideal.span {p i}) := by
  rw [D.numerator,finiteCrossNumerator_local,D.sigma_value,D.lift_residue]

lemma numerator_congruence (D:ControlledStratumArithmetic p N a0 c0 mode)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    N∣D.matrix v 0 0-a0*∏i,p i := by
  rw [D.numerator]
  exact finiteCrossNumerator_fixed N a0 c0 ramifiedTraceLambda p (D.lift v)
    (fun i=>(dvd_pow_self N (by decide : (2:ℕ)≠0)).trans (D.lift_period v i))

lemma numerator_mod_three (D:ControlledStratumArithmetic p N a0 c0 mode)
    (h3N:(3:ActualEisensteinCubic.O)∣N) (hr:lambda^2∣(∏i,p i)-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : (3:ActualEisensteinCubic.O)∣D.matrix v 0 0-a0 := by
  have hprod:=three_dvd_primary_sub_one (∏i,p i) hr
  convert dvd_add (h3N.trans (D.numerator_congruence v))
    (dvd_mul_of_dvd_right hprod a0) using 1 ; ring

lemma numerator_primary (D:ControlledStratumArithmetic p N a0 c0 mode)
    (h3N:(3:ActualEisensteinCubic.O)∣N) (hr:lambda^2∣(∏i,p i)-1) (ha:lambda^2∣a0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : lambda^2∣D.matrix v 0 0-1 := by
  convert dvd_add (lambda_sq_dvd_three.trans (D.numerator_mod_three h3N hr v)) ha using 1 ; ring

lemma denominator_primary (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hr:lambda^2∣(∏i,p i)-1) (hc:lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : lambda^2∣D.matrix v 1 0-1 := by
  rw [D.denominator]
  exact primary_mul c0 (∏i,p i) hc hr

lemma ramified_relative (D:ControlledStratumArithmetic p N a0 c0 true)
    (h3N:(3:ActualEisensteinCubic.O)∣N) (hr:lambda^2∣(∏i,p i)-1) (ha:lambda^2∣a0-1)
    (u:ActualEisensteinCubic.O) (hcu:(3:ActualEisensteinCubic.O)∣c0-u) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    D.matrix v*(lowerCuspMatrix u)⁻¹∈levelThree := by
  have hcond := D.conditions v
  simp only [ ↓reduceIte] at hcond
  apply A3_ramified_mem_levelThree
  · exact three_dvd_primary_sub_one _ (D.numerator_primary h3N hr ha v)
  · exact (show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans hcond.1
  · rw [D.denominator]
    have hprod:=three_dvd_primary_sub_one (∏i,p i) hr
    convert dvd_add (dvd_mul_of_dvd_right hprod c0) hcu using 1 ; ring
  · exact hcond.2

lemma unramified_relative (D:ControlledStratumArithmetic p N a0 c0 false)
    (h3N:(3:ActualEisensteinCubic.O)∣N) (hr:lambda^2∣(∏i,p i)-1) (hc:lambda^2∣c0-1)
    (u:ActualEisensteinCubic.O) (hau:(3:ActualEisensteinCubic.O)∣a0-u) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    D.matrix v*(A3WeylCusp u)⁻¹∈levelThree := by
  have hcond := D.conditions v
  simp only [Bool.false_eq_true, ↓reduceIte] at hcond
  apply A3_unramified_mem_levelThree
  · convert dvd_add (D.numerator_mod_three h3N hr v) hau using 1 ; ring
  · exact hcond.1
  · exact three_dvd_primary_sub_one _ (D.denominator_primary hr hc v)
  · exact (show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans hcond.2

lemma inverse_fixed (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    ramifiedTraceLambda^3*c0∣D.matrix v 1 1-D.matrix (fun _=>1) 1 1 := by
  have hD9:ramifiedTraceLambda^3*c0∣(9:ActualEisensteinCubic.O)*c0 := by
    refine ⟨ramifiedTraceLambda,?_⟩
    rw [←A4_traceLambda_pow_four]
    ring
  exact (hD9.trans hN).trans (D.matrix_fixed v 1 1)

lemma determinant (D:ControlledStratumArithmetic p N a0 c0 mode)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    D.matrix v 0 0*D.matrix v 1 1-D.matrix v 0 1*(c0*∏i,p i)=1 := by
  simpa only [Matrix.det_fin_two,D.denominator] using (D.matrix v).property

def ramifiedFixedFactor (D:ControlledStratumArithmetic p N a0 c0 true) (u q:ActualEisensteinCubic.O) : ℂ :=
  eisEmbedding (symbol (-u) (D.matrix (fun _=>1) 0 0-u*D.matrix (fun _=>1) 0 1)*
    symbol q (D.matrix (fun _=>1) 0 0))

def unramifiedFixedFactor (D:ControlledStratumArithmetic p N a0 c0 false) : ℂ :=
  eisEmbedding (symbol (D.matrix (fun _=>1) 0 0) c0)

theorem ramified_character (D:ControlledStratumArithmetic p N a0 c0 true)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1) (ha:lambda^2∣a0-1)
    (u q:ActualEisensteinCubic.O) (hc0:c0=u*q) (hcu:(3:ActualEisensteinCubic.O)∣c0-u)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    complexCharacter ⟨D.matrix v*(lowerCuspMatrix u)⁻¹,
      D.ramified_relative ((show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans
        ((dvd_mul_right 9 c0).trans hN)) hr ha u hcu v⟩=
      D.ramifiedFixedFactor u q*eisEmbedding (symbol (D.matrix v 0 0) (∏i,p i)) := by
  have h9N:(9:ActualEisensteinCubic.O)∣N:=(dvd_mul_right 9 c0).trans hN
  have h3N:(3:ActualEisensteinCubic.O)∣N:=(show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans h9N
  have hcN:c0∣N:=(dvd_mul_left c0 9).trans hN
  exact A3_ramified_fixed_sector_character (D.matrix v) (D.matrix (fun _=>1)) N u q (∏i,p i)
    (D.ramified_relative h3N hr ha u hcu v) (D.ramified_relative h3N hr ha u hcu (fun _=>1))
    (D.numerator_primary h3N hr ha v) (D.numerator_primary h3N hr ha (fun _=>1)) hr
    (by rw [D.denominator,hc0]) h9N
    ((hc0 ▸ dvd_mul_left q u).trans hcN) ((hc0 ▸ dvd_mul_right u q).trans hcN)
    (D.matrix_fixed v 0 0) (D.matrix_fixed v 0 1)

theorem unramified_character (D:ControlledStratumArithmetic p N a0 c0 false)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1) (hc:lambda^2∣c0-1)
    (u:ActualEisensteinCubic.O) (hau:(3:ActualEisensteinCubic.O)∣a0-u) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    complexCharacter ⟨D.matrix v*(A3WeylCusp u)⁻¹,
      D.unramified_relative ((show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans
        ((dvd_mul_right 9 c0).trans hN)) hr hc u hau v⟩=
      D.unramifiedFixedFactor*eisEmbedding (symbol (D.matrix v 0 0) (∏i,p i)) := by
  have h9N:(9:ActualEisensteinCubic.O)∣N:=(dvd_mul_right 9 c0).trans hN
  have h3N:(3:ActualEisensteinCubic.O)∣N:=(show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans h9N
  have hcond:=D.conditions v
  simp only [Bool.false_eq_true, ↓reduceIte] at hcond
  exact A3_unramified_fixed_sector_character (D.matrix v) (D.matrix (fun _=>1)) u c0 (∏i,p i)
    (D.unramified_relative h3N hr hc u hau v) (D.denominator_primary hr hc v)
    (dvd_mul_of_dvd_right hcond.2 _) (D.denominator v)
    (((dvd_mul_left c0 9).trans hN).trans (D.matrix_fixed v 0 0))

end ControlledStratumArithmetic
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
open scoped BigOperators Classical MatrixGroups Matrix

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CubicKubota
open CubicJacobiGlobal ShortDraftCusp ShortDraftCRT FiniteGaussPhase LocalReflectionBrackets
namespace ControlledStratumArithmetic
variable {ι:Type*} [Fintype ι] {p:ι→ActualEisensteinCubic.O} {N a0 c0:ActualEisensteinCubic.O} {mode:Bool}

def fixedCusp (a0 c0:ActualEisensteinCubic.O) (mode:Bool) : SL(2,ActualEisensteinCubic.O) :=
  if mode then lowerCuspMatrix c0 else A3WeylCusp a0

lemma relative (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    D.matrix v*(fixedCusp a0 c0 mode)⁻¹∈levelThree := by
  have h3N:(3:ActualEisensteinCubic.O)∣N:=(show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans
    ((dvd_mul_right 9 c0).trans hN)
  cases mode
  · exact D.unramified_relative h3N hr hbase a0 (by simp) v
  · exact D.ramified_relative h3N hr hbase c0 (by simp) v

def relativeGamma (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : levelThree :=
  ⟨D.matrix v*(fixedCusp a0 c0 mode)⁻¹,D.relative hN hr hbase v⟩

lemma relativeGamma_mul (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    (D.relativeGamma hN hr hbase v:SL(2,ActualEisensteinCubic.O))*fixedCusp a0 c0 mode=D.matrix v := by
  exact inv_mul_cancel_right (D.matrix v) (fixedCusp a0 c0 mode)

def fixedFactor (D:ControlledStratumArithmetic p N a0 c0 mode) : ℂ :=
  if mode then
    eisEmbedding (symbol (-c0) (D.matrix (fun _=>1) 0 0-c0*D.matrix (fun _=>1) 0 1)*
      symbol 1 (D.matrix (fun _=>1) 0 0))
  else eisEmbedding (symbol (D.matrix (fun _=>1) 0 0) c0)

theorem relative_character (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    complexCharacter (D.relativeGamma hN hr hbase v)=
      D.fixedFactor*eisEmbedding (symbol (D.matrix v 0 0) (∏i,p i)) := by
  cases mode
  · simpa only [relativeGamma,fixedCusp,fixedFactor,Bool.false_eq_true,↓reduceIte,
      unramifiedFixedFactor] using D.unramified_character hN hr hbase a0 (by simp) v
  · simpa only [relativeGamma,fixedCusp,fixedFactor,Bool.true_eq,↓reduceIte,
      ramifiedFixedFactor] using D.ramified_character hN hr hbase c0 1 (by simp) (by simp) v

theorem fixedFactor_norm (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1) : ‖D.fixedFactor‖=1 := by
  have h3N:(3:ActualEisensteinCubic.O)∣N:=(show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans
    ((dvd_mul_right 9 c0).trans hN)
  cases mode
  · exact norm_A3_unramified_fixed_factor _ _ _ _ _ (D.determinant (fun _=>1)) hbase
  · apply norm_A3_ramified_fixed_factor _ _ 1 (∏i,p i) _ c0
    · simpa only [one_mul] using D.determinant (fun _=>1)
    · exact D.numerator_primary h3N hr hbase (fun _=>1)
    · exact A3_ramified_relative_primary (D.matrix (fun _=>1)) c0
        (D.ramified_relative h3N hr hbase c0 (by simp) (fun _=>1))

noncomputable def fourierWeight [∀i,(Ideal.span {p i}).IsMaximal]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : ℂ := by
  letI (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  exact ∏i,finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i))
    (fun t=>(actualSextic (Ideal.span {p i}) (hg i)^j i) t) (v i)

noncomputable def multiplierSum (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ) (x:ActualEisensteinCubic.O) : ℂ := by
  letI (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  exact ∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,
    fourierWeight hp hg j v*star (complexCharacter (D.relativeGamma hN hr hbase v))*
      ShortDraftTrace.breveE (-(eisEmbedding (D.matrix v 1 1)*(eisEmbedding x/eisLam^4))/
        (eisEmbedding c0*eisEmbedding (∏i,p i)))

noncomputable def bracketProduct (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ) (x:ActualEisensteinCubic.O) : ℂ := by
  letI (i:ι):Field (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Ideal.Quotient.field _
  letI (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  exact ∏i,(((actualSextic (Ideal.span {p i}) (hg i))⁻¹)^2) (D.sigma i)*
    phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (D.epsilon i)*
    bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i) (Ideal.Quotient.mk _ x)

theorem multiplierSum_eq (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (hp:∀i,p i≠0) (hc0:c0≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (j:ι→ℕ) (hj:∀i,j i<6) (x:ActualEisensteinCubic.O) :
    D.multiplierSum hN hr hbase hp hg j x=
      (star D.fixedFactor*A4BadPhase c0 hc0 (D.matrix (fun _=>1) 1 1) D.U x)*
        D.bracketProduct hp hg j x := by
  exact stratum_multiplier_of_cubic_factor p hp hcop hg hchar c0 D.U D.w x
    (D.matrix (fun _=>1) 1 1) hc0 D.bezout
    (fun v=> D.matrix v 0 0) (fun v=> D.matrix v 0 1) (fun v=> D.matrix v 1 1)
    (fun v=> complexCharacter (D.relativeGamma hN hr hbase v)) D.fixedFactor
    (D.relative_character hN hr hbase) D.determinant (D.inverse_fixed hN)
    D.sigma D.epsilon D.frequency_congruence D.epsilon_value j hj

end ControlledStratumArithmetic
end

section
open scoped BigOperators Classical ContDiff MatrixGroups Matrix

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CompletedDyadic CubicKubota
open CubicJacobiGlobal ShortDraftCusp ShortDraftCRT FiniteGaussPhase LocalReflectionBrackets
namespace ControlledStratumArithmetic
variable {ι:Type*} [Fintype ι] {p:ι→ActualEisensteinCubic.O} {N a0 c0:ActualEisensteinCubic.O} {mode:Bool}

def sourceGamma (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : levelTwo :=
  sourceLevelInclusion (D.relativeGamma hN hr hbase v)

lemma sourceGamma_mul (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    (D.sourceGamma hN hr hbase v:SL(2,ActualEisensteinCubic.O))*fixedCusp a0 c0 mode=D.matrix v :=
  D.relativeGamma_mul hN hr hbase v

lemma sourceGamma_character (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    levelTwoComplexCharacter (D.sourceGamma hN hr hbase v)=
      complexCharacter (D.relativeGamma hN hr hbase v) :=
  sourceLevelInclusion_character _

def datum (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (s:FixedCuspShape (fixedCusp a0 c0 mode))
    (hp:∀i,p i≠0) (hc0:c0≠0) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : SourceCuspDatum :=
  s.datum (D.sourceGamma hN hr hbase v) (by
    rw [D.sourceGamma_mul,D.denominator]
    exact mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr (fun i _=> hp i)))

lemma datum_point (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (s:FixedCuspShape (fixedCusp a0 c0 mode))
    (hp:∀i,p i≠0) (hc0:c0≠0) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    (D.datum hN hr hbase s hp hc0 v).point=eisEmbedding a0/eisEmbedding c0+
      eisLam^2*∑i,eisEmbedding (D.lift v i)/eisEmbedding (p i) := by
  rw [datum,s.datum_point,D.sourceGamma_mul,D.numerator,D.denominator]
  simpa only [ramifiedEmbedding_traceLambda] using
    finiteCrossNumerator_fraction a0 c0 ramifiedTraceLambda p (D.lift v) hc0 hp

noncomputable def smoothedValue (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (s:FixedCuspShape (fixedCusp a0 c0 mode))
    (hp:∀i,p i≠0) (hc0:c0≠0) (hg:∀i,lambda∉Ideal.span {p i})
    (j:ι→ℕ) (W:ℝ→ℂ) (X:ℝ) : ℂ := by
  letI (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  exact ∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,fourierWeight hp hg j v*
    (D.datum hN hr hbase s hp hc0 v).smoothedKernel W X

noncomputable def reflectedValue (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (s:FixedCuspShape (fixedCusp a0 c0 mode))
    (hp:∀i,p i≠0) (hc0:c0≠0) (hg:∀i,lambda∉Ideal.span {p i})
    (j:ι→ℕ) (W:ℝ→ℂ) (X:ℝ) : ℂ :=
  fixedRadialCoefficientScalar*s.stratumShapeFactor (c0*∏i,p i)*
    ∑'t:ThetaFullIndex,
      (s.amplitude t.1 t.2.1 t.2.2.1.val t.2.2.2.val /
        ((ramifiedScale 1 completedRamifiedStep t.2.1*
          Real.sqrt (Ideal.absNorm t.2.2.1.val:ℝ)*(Ideal.absNorm t.2.2.2.val:ℝ):ℝ):ℂ))*
      CubicReflectionKernel.paperKernel (Vstar W)
        ((X/(27*(sourceCuspScale s.index)^2*(Ideal.absNorm (Ideal.span {c0*∏i,p i}):ℝ)^2))*
          (ramifiedScale 1 completedRamifiedStep t.2.1)^3*
          (Ideal.absNorm t.2.2.1.val:ℝ)*(Ideal.absNorm t.2.2.2.val:ℝ)^3)*
      ((star D.fixedFactor*A4BadPhase c0 hc0 (D.matrix (fun _=>1) 1 1) D.U
        (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)))*
          D.bracketProduct hp hg j
            (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)))

theorem smoothed_eq_reflected (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (s:FixedCuspShape (fixedCusp a0 c0 mode))
    (hp:∀i,p i≠0) (hc0:c0≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (j:ι→ℕ) (hj:∀i,j i<6)
    (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0< lo) (hsupp:Function.support W⊆Set.Icc lo hi)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X) :
    D.smoothedValue hN hr hbase s hp hc0 hg j W X=D.reflectedValue s hp hc0 hg j W X := by
  let (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  have hc:c0*(∏i,p i)≠0:=mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr (fun i _=> hp i))
  have hC:∀v,((D.sourceGamma hN hr hbase v:SL(2,ActualEisensteinCubic.O))*fixedCusp a0 c0 mode) 1 0=c0*∏i,p i := by
    intro v
    rw [D.sourceGamma_mul,D.denominator]
  have he:=s.sum_smoothedKernel_integral_phase (D.sourceGamma hN hr hbase) _ hc hC
    (fourierWeight hp hg j) W lo hi hlo hsupp hW X hX
  change D.smoothedValue hN hr hbase s hp hc0 hg j W X=_ at he
  rw [he]
  unfold reflectedValue
  apply congrArg (fun z:ℂ=> fixedRadialCoefficientScalar*s.stratumShapeFactor (c0*∏i,p i)*z)
  apply tsum_congr
  intro t
  apply congrArg (fun z:ℂ=>
    (s.amplitude t.1 t.2.1 t.2.2.1.val t.2.2.2.val /
      ((ramifiedScale 1 completedRamifiedStep t.2.1*
        Real.sqrt (Ideal.absNorm t.2.2.1.val:ℝ)*(Ideal.absNorm t.2.2.2.val:ℝ):ℝ):ℂ))*
      CubicReflectionKernel.paperKernel (Vstar W)
        ((X/(27*(sourceCuspScale s.index)^2*(Ideal.absNorm (Ideal.span {c0*∏i,p i}):ℝ)^2))*
          (ramifiedScale 1 completedRamifiedStep t.2.1)^3*
          (Ideal.absNorm t.2.2.1.val:ℝ)*(Ideal.absNorm t.2.2.2.val:ℝ)^3)*z)
  simpa only [multiplierSum,D.sourceGamma_character,D.sourceGamma_mul,map_mul] using
    D.multiplierSum_eq hN hr hbase hp hc0 hcop hg hchar j hj
      (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t))

end ControlledStratumArithmetic

theorem exists_constructed_stratum_reflection {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hprimary:∀i,lambda^2∣p i-1)
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (N a0 c0:ActualEisensteinCubic.O) (hc0:c0≠0) (hN:(9:ActualEisensteinCubic.O)*c0∣N)
    (mode:Bool) (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (hac:IsCoprime a0 c0) (hNp:∀i,IsCoprime N (p i)) :
    ∃s:FixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 mode),
      ∃D:ControlledStratumArithmetic p N a0 c0 mode,
      ∀j:ι→ℕ,(∀i,j i<6)→∀(W:ℝ→ℂ)(lo hi:ℝ),0< lo→
        Function.support W⊆Set.Icc lo hi→ ContDiff ℝ ∞ W→∀X:ℝ,0< X→
        D.smoothedValue hN (primary_finset_product Finset.univ p (fun i _=> hprimary i))
          hbase s hp hc0 hg j W X=D.reflectedValue s hp hc0 hg j W X := by
  obtain ⟨s⟩:=exists_fixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 mode)
  obtain ⟨D⟩:=exists_controlledStratumArithmetic p hp hcop hprimary N a0 c0 hc0 hN mode hbase hac hNp
  refine ⟨s,D,?_⟩
  intro j hj W lo hi hlo hsupp hW X hX
  exact D.smoothed_eq_reflected hN _ hbase s hp hc0 hcop hg hchar j hj W lo hi hlo hsupp hW X hX

end

section
open scoped Classical BigOperators MatrixGroups

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss ShortDraftCusp

structure FixedFourierGeometry (c:ActualEisensteinCubic.O) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) where
  a0 : ActualEisensteinCubic.O
  c0 : ActualEisensteinCubic.O
  denominator_ne_zero : c0≠0
  denominator_dvd : c0∣c
  coprime : IsCoprime a0 c0
  point : eisEmbedding a0/eisEmbedding c0=thetaFourierTranslation c h
  mode : Bool
  primary : if mode then lambda^2∣a0-1 else lambda^2∣c0-1
  shape : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 mode)

lemma exists_fixedFourierGeometry (c:ActualEisensteinCubic.O) (hc:c≠0) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) :
    Nonempty (FixedFourierGeometry c h) := by
  obtain ⟨a0,c0,hc0,hdiv,hcop,hpoint,ha,hcp⟩:=
    ShortDraftCRT.exists_normalized_rational_cusp (-3*Quotient.out h) c hc
  have hp:eisEmbedding a0/eisEmbedding c0=thetaFourierTranslation c h := by
    rw [hpoint,thetaFourierTranslation,TraceLambdaPhase.eisLam_sq]
    simp only [map_mul,map_neg,map_ofNat]
  by_cases hl:lambda∣c0
  · obtain ⟨s⟩:=exists_fixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 true)
    exact ⟨⟨a0,c0,hc0,hdiv,hcop,hp,true,ha hl,s⟩⟩
  · obtain ⟨s⟩:=exists_fixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 false)
    exact ⟨⟨a0,c0,hc0,hdiv,hcop,hp,false,hcp hl,s⟩⟩

def fixedFourierGeometry (c:ActualEisensteinCubic.O) (hc:c≠0) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) :
    FixedFourierGeometry c h := Classical.choice (exists_fixedFourierGeometry c hc h)

namespace FixedFourierGeometry
variable {c:ActualEisensteinCubic.O} {h:ActualEisensteinCubic.O⧸Ideal.span {c}} (G:FixedFourierGeometry c h)

abbrev PhaseResidue := ActualEisensteinCubic.O⧸Ideal.span {ramifiedTraceLambda^3*G.c0}

instance phaseResidue_finite : Finite G.PhaseResidue :=
  finite_quotient_span (A4_bad_modulus_ne_zero G.c0 G.denominator_ne_zero)

def levelScale : ℝ := fixedCuspLevelScale G.shape.index G.c0

lemma levelScale_pos : 0< G.levelScale :=
  fixedCuspLevelScale_pos G.shape.index G.c0 G.denominator_ne_zero

lemma levelScale_le (hc:c≠0) : G.levelScale≤ fixedCuspLevelBound c :=
  fixedCuspLevelScale_le G.shape.index G.c0 c hc G.denominator_dvd

def dualNumerator (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) : ActualEisensteinCubic.O :=
  sourceCuspPhaseNumerator G.shape.index (G.shape.upper 0 0)
    (fixedCuspArrayIndex u m I J)

def staticPhase (v:G.PhaseResidue) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) : ℂ :=
  G.shape.reflectionStaticPhase G.c0 G.denominator_ne_zero v (G.dualNumerator u) u m I J

lemma staticPhase_norm_le_one (v:G.PhaseResidue) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) :
    ‖G.staticPhase v u m I J‖≤1 :=
  G.shape.reflectionStaticPhase_norm_le_one G.c0 G.denominator_ne_zero v _ u m I J

def array (v:G.PhaseResidue) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) : ℂ :=
  fixedCuspArrayWithPhase G.shape.index u (G.staticPhase v u) m I J

lemma array_norm_le_one (v:G.PhaseResidue) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) :
    ‖G.array v u m I J‖≤1 :=
  fixedCuspArrayWithPhase_norm_le_one G.shape.index u _ (G.staticPhase_norm_le_one v u) m I J

lemma array_eq (v:G.PhaseResidue) (u:ActualEisensteinCubic.Oˣ) (m:ℕ) (I J:Ideal ActualEisensteinCubic.O) :
    G.array v u m I J=G.shape.amplitude u m I J*
      A4PhaseFromResidue G.c0 G.denominator_ne_zero v (G.dualNumerator u m I J) :=
  G.shape.fixedCuspArrayWithPhase_reflectionStaticPhase G.c0 G.denominator_ne_zero v _ u m I J

end FixedFourierGeometry

def FixedReflectionRay (c:ActualEisensteinCubic.O) (hc:c≠0) :=
  Σh:ActualEisensteinCubic.O⧸Ideal.span {c},(fixedFourierGeometry c hc h).PhaseResidue×ActualEisensteinCubic.Oˣ

instance fixedReflectionRay_finite (c:ActualEisensteinCubic.O) (hc:c≠0) : Finite (FixedReflectionRay c hc) := by
  let:Finite (ActualEisensteinCubic.O⧸Ideal.span {c}):=finite_quotient_span hc
  let:Finite ActualEisensteinCubic.Oˣ:=PrimaryIdealUnitReindex.finite_units
  unfold FixedReflectionRay
  infer_instance

noncomputable instance fixedReflectionRay_fintype (c:ActualEisensteinCubic.O) (hc:c≠0) :
    Fintype (FixedReflectionRay c hc) := Fintype.ofFinite _

def fixedReflectionRayCount (c:ActualEisensteinCubic.O) (hc:c≠0) : ℕ := Fintype.card (FixedReflectionRay c hc)

def fixedReflectionRayEquiv (c:ActualEisensteinCubic.O) (hc:c≠0) :
    FixedReflectionRay c hc≃Fin (fixedReflectionRayCount c hc) := Fintype.equivFin _

lemma fixedReflectionRayCount_subpower (c:ActualEisensteinCubic.O) (hc:c≠0) (z:ℂ) (κ:ℝ) (hκ:0≤κ) :
    ∃C:ℝ,0≤ C ∧ ∀Z:ℝ,1≤ Z→
      (fixedReflectionRayCount c hc:ℝ)^2*‖z‖^2≤ C*Z^κ := by
  refine ⟨(fixedReflectionRayCount c hc:ℝ)^2*‖z‖^2,by positivity,?_⟩
  intro Z hZ
  have hz:1≤ Z^κ:=Real.one_le_rpow hZ hκ
  exact le_mul_of_one_le_right (by positivity) hz

end

open Filter MeasureTheory
open scoped BigOperators Classical Topology ContDiff MatrixGroups

open CompletedGauss ConcreteTraceCRT

theorem completedT_of_finite_cusp_profiles
    (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀x,‖Ψ x‖≤1)
    (Q:Ideal ActualEisensteinCubic.O) (hperiod:CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (hcQ:Ideal.span {c}≤ Ideal.span {(9:ActualEisensteinCubic.O)}*Q)
    {ι:Type*} [Fintype ι] (d:ι→SourceCuspDatum) (w:ι→ℂ)
    (hFG:∀v:ℝ,0< v→completedBesselProfile Ψ thetaBesselScale v=
      ∑i,w i*cuspBarProfile cubicSourceConjugateFunction (d i).point v)
    (W:ℝ→ℂ) (v0 v1:ℝ) (hv0:0< v0)
    (hWs:Function.support W⊆Set.Icc v0 v1) (hW:ContDiff ℝ ∞ W)
    (X:ℝ) (hX:0< X) :
    completedT Ψ W X=∑i,w i*(d i).smoothedKernel W X := by
  let : Countable ActualEisensteinCubic.O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let G:ι→ℝ→ℂ:=fun h=>
    cuspBarProfile cubicSourceConjugateFunction (d h).point
  have hG (h:ι) : ∀s:ℂ,MellinConvergent (G h) s:=
    (d h).cuspBarProfile_mellin_entire.1
  have hF:=completedBesselProfile_mellin_entire_of_periodic Ψ Q hperiod c hc hcQ
  have hVs:=Vstar_support W v0 v1 hWs
  have hV:=Vstar_contDiff W v0 v1 hv0 hWs hW
  let J:ι→ℝ→ℂ:=fun h t=>
    besselSmoothingIntegrand (G h) thetaBesselScale (Vstar W) X ((-1:ℂ)+t*Complex.I)
  have hi (h:ι) : Integrable (J h):=
    besselSmoothingIntegrand_reflected_integrable (G h) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d h).index (d h).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d h).index) (d h).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d h).heightScale_pos
      (d h).multiplier (d h).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) v0 v1 hv0 hVs hV X hX
  have hireal (h:ι) : Integrable (fun t:ℝ=>
      besselSmoothingIntegrand (G h) thetaBesselScale (Vstar W) X (((-1:ℝ):ℂ)+t*Complex.I)):=by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,J] using hi h
  have hleft:=besselSmoothingIntegrand_finite_integrable
    (completedBesselProfile Ψ thetaBesselScale) G w hFG thetaBesselScale (Vstar W) X (-1)
    (fun h t=> hG h _) hireal
  have hshift:=completedT_mellin_shift Ψ hΨ thetaBesselScale thetaBesselScale_pos hF.1 hF.2
    W v0 v1 hv0 hWs hW X hX (-1) (by norm_num) hleft
  have hline (h:ι) : (1/(2*Real.pi):ℂ)*(∫t:ℝ,J h t)=(d h).smoothedKernel W X:=by
    exact besselSmoothingIntegral_reflected_kernel (G h) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d h).index (d h).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d h).index) (d h).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d h).heightScale_pos
      (d h).multiplier (d h).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) v0 v1 hv0 hVs hV X hX
  calc
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,
        besselSmoothingIntegrand (completedBesselProfile Ψ thetaBesselScale)
          thetaBesselScale (Vstar W) X ((-1:ℂ)+t*Complex.I):=by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hshift
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,∑h,w h*J h t:=by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      exact besselSmoothingIntegrand_finite_sum
        (completedBesselProfile Ψ thetaBesselScale) G w hFG thetaBesselScale (Vstar W) X _
        (fun h=> hG h _)
    _=∑h,w h*((1/(2*Real.pi):ℂ)*∫t:ℝ,J h t):=by
      rw [integral_finsetSum Finset.univ (fun h _=>(hi h).const_mul (w h)),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [integral_const_mul]
      ring
    _=∑h,w h*(d h).smoothedKernel W X:=by simp_rw [hline]

end CubicEisenstein

open scoped BigOperators Classical

namespace CanonicalRowCompletion

section
open ActualEisensteinCubic CompletedGauss
open CubicEisenstein hiding summand

def fixedRowFourierPhase (c:ActualEisensteinCubic.O) (hc:c≠0) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (n:ActualEisensteinCubic.O) : ℂ :=
  quotientTrace c hc (h*Ideal.Quotient.mk _ n)

def fixedRowFourierCoeff (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (φ:ActualEisensteinCubic.O→*ℂ) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) : ℂ :=
  finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedQuotientValue (Ideal.span {c}) φ) h

lemma fixedRowFourierCoeff_norm (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (φ:ActualEisensteinCubic.O→*ℂ) (hφ:∀n,‖φ n‖≤1) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) :
    ‖fixedRowFourierCoeff c hc φ h‖≤1 :=
  finiteAdditiveFourierCoeff_norm _ _ (fixedQuotientValue_norm _ φ hφ) h

lemma fixedRowFourierCoeff_mass (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (φ:ActualEisensteinCubic.O→*ℂ) (hφ:∀n,‖φ n‖≤1) :
    (∑h:ActualEisensteinCubic.O⧸Ideal.span {c},‖fixedRowFourierCoeff c hc φ h‖)≤
      (Fintype.card (ActualEisensteinCubic.O⧸Ideal.span {c}):ℝ) := by
  calc
    _≤∑_h:ActualEisensteinCubic.O⧸Ideal.span {c},(1:ℝ):=
      Finset.sum_le_sum (fun h _=> fixedRowFourierCoeff_norm c hc φ hφ h)
    _=_:=by simp

lemma fixedRowFourierPhase_norm (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})] (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (n:ActualEisensteinCubic.O) :
    ‖fixedRowFourierPhase c hc h n‖=1 := AddChar.norm_apply _ _

lemma fixedRowFourierPhase_translation (c:ActualEisensteinCubic.O) (hc:c≠0) (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (n:ActualEisensteinCubic.O) :
    fixedRowFourierPhase c hc h n=
      ShortDraftTrace.breveE (-cuspFrequency n*thetaFourierTranslation c h) :=
  (thetaFourierTranslation_phase c hc h n).symm

lemma fixedRowFourier_inversion (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (φ:ActualEisensteinCubic.O→*ℂ) (hφ:CanonicalCoefficientClass.FactorsModulo (Ideal.span {c}) φ) (n:ActualEisensteinCubic.O) :
    (∑h:ActualEisensteinCubic.O⧸Ideal.span {c},fixedRowFourierCoeff c hc φ h*fixedRowFourierPhase c hc h n)=φ n := by
  rw [show (∑h:ActualEisensteinCubic.O⧸Ideal.span {c},fixedRowFourierCoeff c hc φ h*fixedRowFourierPhase c hc h n)=
      fixedQuotientValue (Ideal.span {c}) φ (Ideal.Quotient.mk _ n) from
    finiteAdditiveFourier_inversion (quotientTrace c hc)
      (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc)
      (fixedQuotientValue (Ideal.span {c}) φ) _]
  exact fixedQuotientValue_mk _ φ hφ n

lemma summand_mul_fixed_twist (φ χ:ActualEisensteinCubic.O→*ℂ) (W:ℝ→ℂ) (X:ℝ) (I J:Ideal ActualEisensteinCubic.O) :
    summand (φ*χ) W X I J=
      φ (primaryGenerator I*(primaryGenerator J)^3)*summand χ W X I J := by
  have he (η:ActualEisensteinCubic.O→*ℂ) : cubeWeight η J=
      star (FiniteGaussPhase.angularFactor (primaryGenerator J))^3*
        η (primaryGenerator J)^3/(Ideal.absNorm J:ℂ):=rfl
  rw [summand,summand,he,he]
  simp only [columnWeight,MonoidHom.mul_apply,map_mul,map_pow,mul_pow]
  ring

def completedFixedFrequency (χ:ActualEisensteinCubic.O→*ℂ) (c:ActualEisensteinCubic.O) (hc:c≠0)
    (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (W:ℝ→ℂ) (X:ℝ) : ℂ :=
  ∑'p:Ideal ActualEisensteinCubic.O×Ideal ActualEisensteinCubic.O,summand χ W X p.1 p.2*
    fixedRowFourierPhase c hc h (primaryGenerator p.1*(primaryGenerator p.2)^3)

lemma completedFixedFrequency_summable (χ:ActualEisensteinCubic.O→*ℂ) (c:ActualEisensteinCubic.O) (hc:c≠0)
    (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (W:ℝ→ℂ) (hW:HasCompactSupport W) (X:ℝ) (hX:0< X) :
    Summable (fun p:Ideal ActualEisensteinCubic.O×Ideal ActualEisensteinCubic.O=> summand χ W X p.1 p.2*
      fixedRowFourierPhase c hc h (primaryGenerator p.1*(primaryGenerator p.2)^3)) := by
  apply summable_of_hasFiniteSupport
  apply (completedT_finite_support χ W hW X hX).subset
  intro p hp
  exact left_ne_zero_of_mul hp

theorem completedT_fixed_fourier (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (φ χ:ActualEisensteinCubic.O→*ℂ) (hφ:CanonicalCoefficientClass.FactorsModulo (Ideal.span {c}) φ)
    (W:ℝ→ℂ) (hW:HasCompactSupport W) (X:ℝ) (hX:0< X) :
    completedT (φ*χ) W X=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},fixedRowFourierCoeff c hc φ h*completedFixedFrequency χ c hc h W X := by
  have hp (p:Ideal ActualEisensteinCubic.O×Ideal ActualEisensteinCubic.O) : summand (φ*χ) W X p.1 p.2=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},fixedRowFourierCoeff c hc φ h*
        (summand χ W X p.1 p.2*
          fixedRowFourierPhase c hc h (primaryGenerator p.1*(primaryGenerator p.2)^3)) := by
    rw [summand_mul_fixed_twist,←fixedRowFourier_inversion c hc φ hφ,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h hh
    ring
  calc
    completedT (φ*χ) W X=∑'p:Ideal ActualEisensteinCubic.O×Ideal ActualEisensteinCubic.O,summand (φ*χ) W X p.1 p.2 :=
      (completedT_summable (φ*χ) W hW X hX).tsum_prod.symm
    _=∑'p:Ideal ActualEisensteinCubic.O×Ideal ActualEisensteinCubic.O,∑h:ActualEisensteinCubic.O⧸Ideal.span {c},fixedRowFourierCoeff c hc φ h*
        (summand χ W X p.1 p.2*
          fixedRowFourierPhase c hc h (primaryGenerator p.1*(primaryGenerator p.2)^3)) :=
      tsum_congr hp
    _=∑h:ActualEisensteinCubic.O⧸Ideal.span {c},∑'p:Ideal ActualEisensteinCubic.O×Ideal ActualEisensteinCubic.O,fixedRowFourierCoeff c hc φ h*
        (summand χ W X p.1 p.2*
          fixedRowFourierPhase c hc h (primaryGenerator p.1*(primaryGenerator p.2)^3)) :=
      Summable.tsum_finsetSum (fun h _=>(completedFixedFrequency_summable χ c hc h W hW X hX).mul_left _)
    _=_:=by simp only [tsum_mul_left,completedFixedFrequency]

end

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve
open CubicEisenstein hiding summand

theorem actual_completedT_fixed_fourier (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O) (hQ:Q≠0)
    (hcQ:Ideal.span {c}≤ Q*Ideal.span {(72:ActualEisensteinCubic.O)})
    (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ) (hΨnorm:∀n,‖Ψ n‖≤1)
    (m f z:ActualEisensteinCubic.O) (hm:m≠0) (hf:f≠0) (hz:z≠0) (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) :
    ∃(I:Ideal ActualEisensteinCubic.O)(hI:Supported I)(φ:ActualEisensteinCubic.O→*ℂ),
      CanonicalCoefficientClass.FactorsModulo (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) φ ∧
      (∀n,‖φ n‖≤1) ∧
      IsCoprime (Q*Ideal.span {(72:ActualEisensteinCubic.O)})
        (∏P:FreePrimeIndex I (Q*Ideal.span {(72:ActualEisensteinCubic.O)}),P.val.val) ∧
      (∀h:ActualEisensteinCubic.O⧸Ideal.span {c},‖fixedRowFourierCoeff c hc φ h‖≤1) ∧
      (∀(W:ℝ→ℂ),HasCompactSupport W→∀X:ℝ,0< X→
        completedT (rowTwist Ψ m f z) W X=
          ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},fixedRowFourierCoeff c hc φ h*
            completedFixedFrequency (freePrimeRow I hI (Q*Ideal.span {(72:ActualEisensteinCubic.O)})) c hc h W X) := by
  obtain ⟨I,hI,φ,hφ,hφn,hcop,hmod,hperiod,hnorm,hT⟩:=
    exists_actual_coprime_completed_row Ψ Q hQ hΨ hΨnorm m f z hm hf hz hmLam hm2
  refine ⟨I,hI,φ,hφ,hφn,hcop,fixedRowFourierCoeff_norm c hc φ hφn,?_⟩
  intro W hW X hX
  rw [hT W X]
  exact completedT_fixed_fourier c hc φ _ (fun x y hxy=> hφ x y (hcQ hxy)) W hW X hX

end CanonicalRowCompletion

end

end OAI
