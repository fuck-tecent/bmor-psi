import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P087

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   RowCompletion.PeriodicRows
   GaussSum.ReflectionPool
   Eisenstein.FixedConductor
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
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CanonicalUnitEuler

lemma numeratorBadTwist_zero_of_not_supported (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O)
    (hr:Supported (Ideal.span {r})) (n:ActualEisensteinCubic.O) (hn:¬Supported (Ideal.span {n})) :
    numeratorBadTwist u a b r hr n=0 := by
  have hu:unitSupplement u n=0:=by
    change (if Supported (Ideal.span {n}) then _ else 0)=0
    rw [ite_eq_right hn]
  change ((unitSupplement u n * (supportedIdealRow lambda n)^a) * (twoSupplement n)^b) *
    sexticReciprocityPhase r n=0
  rw [hu,zero_mul,zero_mul,zero_mul]

lemma rowTwist_zero_of_not_supported (Ψ:ActualEisensteinCubic.O→*ℂ) (m f z n:ActualEisensteinCubic.O)
    (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) (hn:¬Supported (Ideal.span {n})) :
    rowTwist Ψ m f z n=0 := by
  have hu:unitSupplement (1:ActualEisensteinCubic.Oˣ) n=0:=by
    change (if Supported (Ideal.span {n}) then _ else 0)=0
    rw [ite_eq_right hn]
  have h:=congrArg (fun T:ActualEisensteinCubic.O→*ℂ=> T n) (rowTwist_unitSupplement Ψ m f z (1:ActualEisensteinCubic.Oˣ) hmLam hm2)
  change rowTwist Ψ m f ((1:ActualEisensteinCubic.Oˣ).val*z) n=unitSupplement (1:ActualEisensteinCubic.Oˣ) n*rowTwist Ψ m f z n at h
  simpa only [Units.val_one,one_mul,hu,zero_mul] using h

def actualPeriodicRow (Ψ:ActualEisensteinCubic.O→*ℂ) (m:ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O)
    (hr:Supported (Ideal.span {r})) : ActualEisensteinCubic.O→*ℂ :=
  Ψ * coprimalityMask m * numeratorBadTwist u a b r hr * movingNumeratorRow r hr

lemma actualPeriodicRow_norm (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1)
    (m:ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r})) (n:ActualEisensteinCubic.O) :
    ‖actualPeriodicRow Ψ m u a b r hr n‖≤1 := by
  change ‖((Ψ n*coprimalityMask m n)*numeratorBadTwist u a b r hr n)*movingNumeratorRow r hr n‖≤1
  simp only [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _)
    (hΨ n)).trans (coprimalityMask_norm m n))).trans (numeratorBadTwist_norm u a b r hr n))).trans
    (movingNumeratorRow_norm r hr n)

lemma actualPeriodicRow_periodic (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O)
    (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (m:ActualEisensteinCubic.O) (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r})) :
    CanonicalCoefficientClass.FactorsModulo
      (Q*Ideal.span {m}*Ideal.span {(72:ActualEisensteinCubic.O)}*Ideal.span {r})
      (actualPeriodicRow Ψ m u a b r hr) := by
  intro x y hxy
  have hQ:x-y∈Q:=Ideal.mul_le_left (Ideal.mul_le_left (Ideal.mul_le_left hxy))
  have hm:x-y∈Ideal.span {m}:=Ideal.mul_le_right (Ideal.mul_le_left (Ideal.mul_le_left hxy))
  have h72:x-y∈Ideal.span {(72:ActualEisensteinCubic.O)}:=Ideal.mul_le_right (Ideal.mul_le_left hxy)
  have hrxy:x-y∈Ideal.span {r}:=Ideal.mul_le_right hxy
  change ((Ψ x*coprimalityMask m x)*numeratorBadTwist u a b r hr x)*movingNumeratorRow r hr x=
    ((Ψ y*coprimalityMask m y)*numeratorBadTwist u a b r hr y)*movingNumeratorRow r hr y
  rw [hΨ x y hQ,coprimalityMask_periodic m x y hm,numeratorBadTwist_periodic u a b r hr x y h72,
    movingNumeratorRow_periodic r hr x y hrxy]

theorem rowTwist_eq_actualPeriodicRow_primary (Ψ:ActualEisensteinCubic.O→*ℂ) (m f z:ActualEisensteinCubic.O)
    (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O)
    (hr:Supported (Ideal.span {r})) (hpr:lambda^2∣r-1)
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (n:ActualEisensteinCubic.O) (hpn:lambda^2∣n-1) :
    rowTwist Ψ m f z n=actualPeriodicRow Ψ m u a b r hr n := by
  by_cases hn:Supported (Ideal.span {n})
  · rw [rowTwist_extract_sixth_mask Ψ m f z n hn,hx,
      idealRowHom_factor_numerator u a b r n hr hpr hn hpn]
    change _=((Ψ n*coprimalityMask m n)*numeratorBadTwist u a b r hr n)*movingNumeratorRow r hr n
    ring
  · rw [rowTwist_zero_of_not_supported Ψ m f z n hmLam hm2 hn]
    change 0=((Ψ n*coprimalityMask m n)*numeratorBadTwist u a b r hr n)*movingNumeratorRow r hr n
    rw [numeratorBadTwist_zero_of_not_supported u a b r hr n hn,mul_zero,zero_mul]

theorem exists_actual_periodic_row (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O)
    (hQ:Q≠0) (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ) (hΨnorm:∀n,‖Ψ n‖≤1)
    (m f z:ActualEisensteinCubic.O) (hm:m≠0) (hf:f≠0) (hz:z≠0) (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) :
    ∃(u:ActualEisensteinCubic.Oˣ)(a b:ℕ)(r:ActualEisensteinCubic.O)(hr:Supported (Ideal.span {r})),
      lambda^2∣r-1 ∧ f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r ∧
      (Q*Ideal.span {m}*Ideal.span {(72:ActualEisensteinCubic.O)}*Ideal.span {r})≠0 ∧
      CanonicalCoefficientClass.FactorsModulo
        (Q*Ideal.span {m}*Ideal.span {(72:ActualEisensteinCubic.O)}*Ideal.span {r})
        (actualPeriodicRow Ψ m u a b r hr) ∧
      (∀n,‖actualPeriodicRow Ψ m u a b r hr n‖≤1) ∧
      (∀n,lambda^2∣n-1 → rowTwist Ψ m f z n=actualPeriodicRow Ψ m u a b r hr n) := by
  obtain ⟨u,a,b,r,hr,hpr,hx⟩:=exists_supported_numerator_factorization (f^4*z)
    (mul_ne_zero (pow_ne_zero _ hf) hz)
  refine ⟨u,a,b,r,hr,hpr,hx,?_,actualPeriodicRow_periodic Ψ Q hΨ m u a b r hr,
    actualPeriodicRow_norm Ψ hΨnorm m u a b r hr,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hQ (by
      simpa only [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] using hm))
      (by simp only [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot];norm_num)) hr.1
  · exact fun n hpn=> rowTwist_eq_actualPeriodicRow_primary Ψ m f z hmLam hm2 u a b r hr hpr hx n hpn

end CanonicalRowCompletion

namespace CompletedGauss

section
open ActualEisensteinCubic IdealMobiusDivisorSum UniqueFactorizationMonoid

def completedReflectionPool (I Q:Ideal ActualEisensteinCubic.O) : Finset (Ideal ActualEisensteinCubic.O) :=
  (primeSupport (I*Q)).filter (fun P=> lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2 ∧ ¬P∣rowResidualPart I Q)

lemma mem_completedReflectionPool (I Q P:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0) :
    P∈completedReflectionPool I Q ↔
      Prime P ∧ P∣I*Q ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2 ∧ ¬P∣rowResidualPart I Q := by
  simp only [completedReflectionPool,Finset.mem_filter,primeSupport,Multiset.mem_toFinset,
    UniqueFactorizationMonoid.mem_normalizedFactors_iff (mul_ne_zero hI hQ)]
  aesop

lemma completedReflectionPool_maximal (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) :
    P.val.IsMaximal := by
  have hm: P.val∈normalizedFactors (I*Q):=
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp P.property).1
  have hp:=prime_of_normalized_factor P.val hm
  exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero

lemma completedReflectionPool_good (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) :
    lambda∉P.val := (Finset.mem_filter.mp P.property).2.1

lemma completedReflectionPool_odd (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) :
    ringChar (ActualEisensteinCubic.O⧸P.val)≠2 := (Finset.mem_filter.mp P.property).2.2.1

lemma completedReflectionPool_nonresidual (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) :
    ¬P.val∣rowResidualPart I Q := (Finset.mem_filter.mp P.property).2.2.2

lemma completedReflectionPool_divides (I Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (P:completedReflectionPool I Q) : P.val∣I*Q :=
  ((mem_completedReflectionPool I Q P.val hI hQ).mp P.property).2.1

lemma completedReflectionPool_coprime (I Q:Ideal ActualEisensteinCubic.O) :
    Pairwise (fun P R:completedReflectionPool I Q=> IsCoprime P.val R.val) := by
  let (P:completedReflectionPool I Q):P.val.IsMaximal:=completedReflectionPool_maximal I Q P
  intro P R hPR
  exact Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne hPR)

theorem completedReflectionPool_eq_on_fiber (I J Q:Ideal ActualEisensteinCubic.O)
    (hI:I≠0) (hJ:J≠0) (hQ:Q≠0)
    (hA:rowPowerfulPart I=rowPowerfulPart J)
    (hT:rowMaskPart I Q=rowMaskPart J Q) :
    completedReflectionPool I Q=completedReflectionPool J Q := by
  ext P
  rw [mem_completedReflectionPool I Q P hI hQ,mem_completedReflectionPool J Q P hJ hQ]
  constructor
  · rintro ⟨hP,hdiv,hgood,hodd,hres⟩
    obtain ⟨hdivJ,hresJ,_⟩:=nonresidual_prime_transport I J 1 Q P hI hJ hP hA hT hdiv hres
    exact ⟨hP,hdivJ,hgood,hodd,hresJ⟩
  · rintro ⟨hP,hdiv,hgood,hodd,hres⟩
    obtain ⟨hdivI,hresI,_⟩:=nonresidual_prime_transport J I 1 Q P hJ hI hP hA.symm hT.symm hdiv hres
    exact ⟨hP,hdivI,hgood,hodd,hresI⟩

lemma completedReflectionPool_exponent_eq (I J F Q:Ideal ActualEisensteinCubic.O)
    (hI:I≠0) (hJ:J≠0) (hQ:Q≠0)
    (hA:rowPowerfulPart I=rowPowerfulPart J)
    (hT:rowMaskPart I Q=rowMaskPart J Q)
    (P:completedReflectionPool I Q) :
    completedLocalExponent I F P.val=completedLocalExponent J F P.val := by
  rcases (mem_completedReflectionPool I Q P.val hI hQ).mp P.property with
    ⟨hP,hdiv,_,_,hres⟩
  exact (nonresidual_prime_transport I J F Q P.val hI hJ hP hA hT hdiv hres).2.2

theorem completedBranchScale_eq_on_fiber {ι:Type*} [Fintype ι]
    (K X:ℝ) (I J F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hJ:J≠0) (hQ:Q≠0)
    (hA:rowPowerfulPart I=rowPowerfulPart J)
    (hT:rowMaskPart I Q=rowMaskPart J Q)
    (P:ι→Ideal ActualEisensteinCubic.O) (hP:∀i,P i∈completedReflectionPool I Q) (e:ι→Fin 3) :
    completedBranchScale K X I F Q P e=completedBranchScale K X J F Q P e := by
  have hj:(fun i=> completedLocalExponent I F (P i))=(fun i=> completedLocalExponent J F (P i)):=by
    funext i
    exact completedReflectionPool_exponent_eq I J F Q hI hJ hQ hA hT ⟨P i,hP i⟩
  simp only [completedBranchScale,completedResidualScale_eq_on_fiber K I J Q hA hT,hj]

end

section

def reflectionSixActive (e:Fin 6) : Prop := 3≤ e.val

def reflectionSixLabel (e:Fin 6) : Fin 3 := ⟨e.val % 3,Nat.mod_lt _ (by decide)⟩

def reflectionSixValid {ι:Type*} (e:ι→Fin 6) : Prop :=
  ∀i,e i=0 ∨ reflectionSixActive (e i)

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def encodeReflectionSix (x:ΣA:Finset ι,A→Fin 3) : ι→Fin 6 := fun i=>
  if h:i∈x.1 then ⟨3+(x.2 ⟨i,h⟩).val,by have ht:=(x.2 ⟨i,h⟩).isLt; omega⟩ else 0

def reflectionSixSupport (e:ι→Fin 6) : Finset ι :=
  Finset.univ.filter (fun i=> reflectionSixActive (e i))

def decodeReflectionSix (e:ι→Fin 6) : ΣA:Finset ι,A→Fin 3 :=
  ⟨reflectionSixSupport e,fun i=> reflectionSixLabel (e i.val)⟩

omit [Fintype ι] in
lemma reflectionSixActive_encode (x:ΣA:Finset ι,A→Fin 3) (i:ι) :
    reflectionSixActive (encodeReflectionSix x i) ↔ i∈x.1 := by
  by_cases hi:i∈x.1
  · simp [encodeReflectionSix,hi,reflectionSixActive]
  · simp [encodeReflectionSix,hi,reflectionSixActive]

omit [Fintype ι] in
lemma encodeReflectionSix_valid (x:ΣA:Finset ι,A→Fin 3) :
    reflectionSixValid (encodeReflectionSix x) := by
  intro i
  by_cases hi:i∈x.1
  · exact Or.inr ((reflectionSixActive_encode x i).mpr hi)
  · left
    simp [encodeReflectionSix,hi]

lemma reflectionSixSupport_encode (x:ΣA:Finset ι,A→Fin 3) :
    reflectionSixSupport (encodeReflectionSix x)=x.1 := by
  ext i
  simp only [reflectionSixSupport,Finset.mem_filter,Finset.mem_univ,true_and,
    reflectionSixActive_encode]

lemma encodeReflectionSix_injective :
    Function.Injective (encodeReflectionSix (ι:=ι)) := by
  intro x y hxy
  have hsets:x.1=y.1:=by
    rw [←reflectionSixSupport_encode x,←reflectionSixSupport_encode y,hxy]
  rcases x with ⟨A,e⟩
  rcases y with ⟨B,f⟩
  dsimp only at hsets
  subst B
  congr 1
  funext i
  have he:=congrFun hxy i.val
  simp only [encodeReflectionSix,dite_eq_left i.property] at he
  apply Fin.ext
  have hv:=congrArg Fin.val he
  exact Nat.add_left_cancel hv

lemma encode_decodeReflectionSix (e:ι→Fin 6) (he:reflectionSixValid e) :
    encodeReflectionSix (decodeReflectionSix e)=e := by
  funext i
  by_cases hi:reflectionSixActive (e i)
  · have him:i∈reflectionSixSupport e:=by simp [reflectionSixSupport,hi]
    dsimp only [encodeReflectionSix, decodeReflectionSix]
    rw [dite_eq_left him]
    apply Fin.ext
    change 3 + (e i).val % 3 = (e i).val
    have hl:=(e i).isLt
    dsimp only [reflectionSixActive] at hi
    omega
  · have him:i∉reflectionSixSupport e:=by simp [reflectionSixSupport,hi]
    have hz:e i=0:=(he i).resolve_right hi
    simp [encodeReflectionSix,decodeReflectionSix,him,hz]

lemma decode_encodeReflectionSix (x:ΣA:Finset ι,A→Fin 3) :
    decodeReflectionSix (encodeReflectionSix x)=x :=
  encodeReflectionSix_injective (encode_decodeReflectionSix _ (encodeReflectionSix_valid x))

def reflectionSixEquiv : (ΣA:Finset ι,A→Fin 3) ≃ {e:ι→Fin 6 // reflectionSixValid e} where
  toFun x:=⟨encodeReflectionSix x,encodeReflectionSix_valid x⟩
  invFun e:=decodeReflectionSix e.val
  left_inv:=decode_encodeReflectionSix
  right_inv e:=Subtype.ext (encode_decodeReflectionSix e.val e.property)

theorem sum_active_exceptional_eq_six {V:Type*} [AddCommMonoid V]
    (F:∀A:Finset ι,(A→Fin 3)→V) :
    (∑A:Finset ι,∑e:A→Fin 3,F A e)=
      ∑e:ι→Fin 6,if reflectionSixValid e then
        F (decodeReflectionSix e).1 (decodeReflectionSix e).2 else 0 := by
  have he:=Equiv.sum_comp (reflectionSixEquiv (ι:=ι))
    (fun e:{e:ι→Fin 6 // reflectionSixValid e}=>
      F (decodeReflectionSix e.val).1 (decodeReflectionSix e.val).2)
  have hs:(∑x:ΣA:Finset ι,A→Fin 3,F x.1 x.2)=
      ∑e:{e:ι→Fin 6 // reflectionSixValid e},F (decodeReflectionSix e.val).1 (decodeReflectionSix e.val).2 := by
    calc
      _=∑x:ΣA:Finset ι,A→Fin 3,
          F (decodeReflectionSix (encodeReflectionSix x)).1
            (decodeReflectionSix (encodeReflectionSix x)).2 := by
        apply Finset.sum_congr rfl
        intro x _
        exact (congrArg (fun y:ΣA:Finset ι,A→Fin 3=> F y.1 y.2)
          (decode_encodeReflectionSix x)).symm
      _=_ := he
  rw [Fintype.sum_sigma] at hs
  rw [hs,←Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter reflectionSixValid)
    (by simp) (fun e:ι→Fin 6=> F (decodeReflectionSix e).1 (decodeReflectionSix e).2)).symm

end
section

open ActualEisensteinCubic LocalReflectionBrackets
noncomputable local instance reflectionWeightField (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] : Field (ActualEisensteinCubic.O⧸P) :=
  Ideal.Quotient.field P
noncomputable local instance reflectionWeightFintype (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] : Fintype (ActualEisensteinCubic.O⧸P) :=
  Fintype.ofFinite _

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def reflectionStratumWeight (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (j:ι→ℕ)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ) (A:Finset ι) : ℂ :=
  (∏i∈A,(((actualSextic (P i) (hg i))⁻¹)^2) (σ A i)*
    phase (actualSextic (P i) (hg i)) (ψ A i) (j i) (ε A i))*
  (∏i∈(Finset.univ:Finset ι)\A,zeroFourierCoefficient (actualSextic (P i) (hg i)) (j i))

lemma reflectionStratumWeight_norm_le_one (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (hc:∀i,ringChar (ActualEisensteinCubic.O⧸P i)≠2) (j:ι→ℕ) (hj:∀i,j i<6)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ) (hψ:∀A i,(ψ A i).IsPrimitive)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ) (A:Finset ι) :
    ‖reflectionStratumWeight P hg j ψ σ ε A‖≤1 := by
  have hactive (i:ι) : ‖(((actualSextic (P i) (hg i))⁻¹)^2) (σ A i)*
      phase (actualSextic (P i) (hg i)) (ψ A i) (j i) (ε A i)‖=1 := by
    rw [norm_mul,FiniteRayExpansion.norm_char_unit]
    simpa only [one_mul,actualSextic] using canonical_phase_norm (P i) (hg i) (hc i)
      (ψ A i) (hψ A i) (j i) (hj i) (ε A i)
  have hinactive (i:ι) : ‖zeroFourierCoefficient (actualSextic (P i) (hg i)) (j i)‖≤1 := by
    by_cases hi:j i=0
    · rw [hi]
      exact zeroFourierCoefficient_zero_norm_le_one _
    · have he:=canonical_zeroFourierCoefficient (P i) (hg i) (hc i) (j i) (hj i)
      have hz:zeroFourierCoefficient (actualSextic (P i) (hg i)) (j i)=0 := by
        simpa only [actualSextic,ite_eq_right hi] using he
      rw [hz]
      simp
  rw [reflectionStratumWeight,norm_mul,norm_prod,norm_prod]
  simp only [hactive,Finset.prod_const_one,one_mul]
  exact Finset.prod_le_one₀ (fun _ _=> norm_nonneg _) (fun i _=> hinactive i)

def reflectionSixWeight (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (j:ι→ℕ)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ) (e:ι→Fin 6) : ℂ :=
  if reflectionSixValid e then reflectionStratumWeight P hg j ψ σ ε (reflectionSixSupport e) else 0

lemma reflectionSixWeight_norm_le_one (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (hc:∀i,ringChar (ActualEisensteinCubic.O⧸P i)≠2) (j:ι→ℕ) (hj:∀i,j i<6)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ) (hψ:∀A i,(ψ A i).IsPrimitive)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ) (e:ι→Fin 6) :
    ‖reflectionSixWeight P hg j ψ σ ε e‖≤1 := by
  unfold reflectionSixWeight
  split_ifs
  · exact reflectionStratumWeight_norm_le_one P hg hc j hj ψ hψ σ ε _
  · simp

theorem sum_reflectionStratumWeight_eq_six (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (j:ι→ℕ)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ)
    (G:∀A:Finset ι,(A→Fin 3)→ℂ) :
    (∑A:Finset ι,∑e:A→Fin 3,reflectionStratumWeight P hg j ψ σ ε A*G A e)=
      ∑e:ι→Fin 6,reflectionSixWeight P hg j ψ σ ε e*
        G (decodeReflectionSix e).1 (decodeReflectionSix e).2 := by
  rw [sum_active_exceptional_eq_six]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he:reflectionSixValid e <;> simp [reflectionSixWeight,he,decodeReflectionSix]

theorem stratum_weighted_brackets_eq_branches (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (j:ι→ℕ)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ) (A:Finset ι) (n b:ActualEisensteinCubic.O) :
    reflectionStratumWeight P hg j ψ σ ε A*
      (∏i:A,bracket (actualSextic (P i.val) (hg i.val)) (j i.val)
        (Ideal.Quotient.mk (P i.val) (n*b^3)))=
    ∑e:A→Fin 3,reflectionStratumWeight P hg j ψ σ ε A*
      reflectedBranch (fun i:A=> P i.val) (fun i=> hg i.val) (fun i=> j i.val) e n b := by
  rw [prod_bracket_eq_full_branches,Finset.mul_sum]
  apply Finset.sum_congr
  · ext e
    simp
  · intro e _
    rfl

theorem sum_reflectionSixWeight_unpad (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal]
    (hg:∀i,lambda∉P i) (j:ι→ℕ)
    (ψ:Finset ι→∀i,AddChar (ActualEisensteinCubic.O⧸P i) ℂ)
    (σ ε:Finset ι→∀i,(ActualEisensteinCubic.O⧸P i)ˣ) (G:(ι→Fin 6)→ℂ) :
    (∑e:ι→Fin 6,reflectionSixWeight P hg j ψ σ ε e*G e)=
      ∑A:Finset ι,∑e:A→Fin 3,reflectionStratumWeight P hg j ψ σ ε A*
        G (encodeReflectionSix ⟨A,e⟩) := by
  rw [sum_reflectionStratumWeight_eq_six]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he:reflectionSixValid e
  · rw [encode_decodeReflectionSix e he]
  · simp only [reflectionSixWeight,ite_eq_right he,zero_mul]

end
section

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve CompletedDyadic

def reflectionChoiceValue (I Q:Ideal ActualEisensteinCubic.O) (e:completedReflectionPool I Q→Fin 6)
    (P:Ideal ActualEisensteinCubic.O) : Fin 6 :=
  if h:P∈completedReflectionPool I Q then e ⟨P,h⟩ else 0

def reflectionActivePool (I Q:Ideal ActualEisensteinCubic.O) (e:completedReflectionPool I Q→Fin 6) : Finset (Ideal ActualEisensteinCubic.O) :=
  (completedReflectionPool I Q).filter (fun P=> reflectionSixActive (reflectionChoiceValue I Q e P))

lemma reflectionActivePool_subset (I Q:Ideal ActualEisensteinCubic.O) (e:completedReflectionPool I Q→Fin 6) :
    reflectionActivePool I Q e⊆completedReflectionPool I Q := Finset.filter_subset _ _

lemma mem_reflectionActivePool (I Q:Ideal ActualEisensteinCubic.O) (e:completedReflectionPool I Q→Fin 6)
    (P:completedReflectionPool I Q) :
    P.val∈reflectionActivePool I Q e ↔ reflectionSixActive (e P) := by
  rw [reflectionActivePool, Finset.mem_filter]
  simp only [P.property, true_and]
  rw [reflectionChoiceValue, dite_eq_left P.property]

lemma reflectionActivePool_encode (I Q:Ideal ActualEisensteinCubic.O)
    (A:Finset (completedReflectionPool I Q)) (e:A→Fin 3) :
    reflectionActivePool I Q (encodeReflectionSix ⟨A,e⟩)=A.image Subtype.val := by
  ext P
  constructor
  · intro hP
    let p:completedReflectionPool I Q:=⟨P,reflectionActivePool_subset I Q _ hP⟩
    have hp:p∈A:=(reflectionSixActive_encode ⟨A,e⟩ p).mp
      ((mem_reflectionActivePool I Q _ p).mp hP)
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  · intro hP
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hP
    exact (mem_reflectionActivePool I Q _ p).mpr ((reflectionSixActive_encode ⟨A,e⟩ p).mpr hp)

def reflectionActiveLabel (I Q:Ideal ActualEisensteinCubic.O) (e:completedReflectionPool I Q→Fin 6)
    (P:reflectionActivePool I Q e) : Fin 3 :=
  reflectionSixLabel (e ⟨P.val,reflectionActivePool_subset I Q e P.property⟩)

def sixReflectedBranch (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6)
    (amplitude:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hamp:∀m n b,‖amplitude m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    ReflectedBranchData levelBound K I F Q where
  levelScale:=levelScale
  levelScale_pos:=hlevel
  levelScale_le:=hbound
  primes:=reflectionActivePool I Q e
  maximal:=fun P=> completedReflectionPool_maximal I Q ⟨P.val,reflectionActivePool_subset I Q e P.property⟩
  good:=fun P=> completedReflectionPool_good I Q ⟨P.val,reflectionActivePool_subset I Q e P.property⟩
  coprime:=by
    intro P R hPR
    let : P.val.IsMaximal:=completedReflectionPool_maximal I Q ⟨P.val,reflectionActivePool_subset I Q e P.property⟩
    let : R.val.IsMaximal:=completedReflectionPool_maximal I Q ⟨R.val,reflectionActivePool_subset I Q e R.property⟩
    exact Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne hPR)
  divides:=fun P=> completedReflectionPool_divides I Q hI hQ ⟨P.val,reflectionActivePool_subset I Q e P.property⟩
  nonresidual:=fun P=> completedReflectionPool_nonresidual I Q ⟨P.val,reflectionActivePool_subset I Q e P.property⟩
  label:=reflectionActiveLabel I Q e
  nColumns:=fun i=> dualIdealDyad i.2.2
  bColumns:=fun i=> dualIdealDyad i.2.1
  nBounds:=fun i n hn=> dualIdealDyad_bounds i.2.2 n hn
  bBounds:=fun i b hb=> dualIdealDyad_bounds i.2.1 b hb
  amplitude:=fun i=> amplitude i.1
  amplitude_bound:=fun i n _ b _=> hamp i.1 n b
  rowPhase:=fun i=> rowPhase i.1
  rowPhase_bound:=fun i k=> hrow i.1 k

def sixFixedCuspBranch (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    ReflectedBranchData levelBound K I F Q :=
  (sixReflectedBranch I F Q hI hQ K levelBound levelScale hlevel hbound e
    (fixedConjugateCuspArray cusp u) (fixedConjugateCuspArray_norm_le_one cusp u) rowPhase hrow).withExtractedFixedCuspArray cusp u rowPhase hrow

lemma sixFixedCuspBranch_primes (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    (sixFixedCuspBranch I F Q hI hQ K levelBound levelScale hlevel hbound e cusp u rowPhase hrow).primes=
      reflectionActivePool I Q e := rfl

lemma sixFixedCuspBranch_scale (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K X levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:completedReflectionPool I Q→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1) :
    let d:=sixFixedCuspBranch I F Q hI hQ K levelBound levelScale hlevel hbound e cusp u rowPhase hrow
    completedBranchScale K (X/d.levelScale) I F Q (fun P:d.primes=> P.val) d.label=
      completedBranchScale K (X/levelScale) I F Q
        (fun P:reflectionActivePool I Q e=> P.val) (reflectionActiveLabel I Q e) := rfl

end

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve LocalReflectionBrackets
local instance poolMaximal (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) : P.val.IsMaximal :=
  completedReflectionPool_maximal I Q P
noncomputable local instance poolField (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) : Field (ActualEisensteinCubic.O⧸P.val) :=
  Ideal.Quotient.field P.val
noncomputable local instance poolFintype (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) : Fintype (ActualEisensteinCubic.O⧸P.val) :=
  Fintype.ofFinite _

def reflectionInactiveStratumWeight (I F Q:Ideal ActualEisensteinCubic.O) (A:Finset (completedReflectionPool I Q)) : ℂ :=
  ∏P∈(Finset.univ:Finset (completedReflectionPool I Q))\A,
    zeroFourierCoefficient (actualSextic P.val (completedReflectionPool_good I Q P))
      (completedLocalExponent I F P.val)

lemma reflectionInactiveStratumWeight_norm_le_one (I F Q:Ideal ActualEisensteinCubic.O)
    (A:Finset (completedReflectionPool I Q)) : ‖reflectionInactiveStratumWeight I F Q A‖≤1 := by
  rw [reflectionInactiveStratumWeight,norm_prod]
  apply Finset.prod_le_one₀ (fun _ _=> norm_nonneg _)
  intro P _
  by_cases hj:completedLocalExponent I F P.val=0
  · rw [hj]
    exact zeroFourierCoefficient_zero_norm_le_one _
  · have he:=canonical_zeroFourierCoefficient P.val (completedReflectionPool_good I Q P)
      (completedReflectionPool_odd I Q P) (completedLocalExponent I F P.val)
      (Nat.mod_lt _ (by decide : 0<6))
    have hz:zeroFourierCoefficient (actualSextic P.val (completedReflectionPool_good I Q P))
        (completedLocalExponent I F P.val)=0 := by
      simpa only [actualSextic,ite_eq_right hj] using he
    rw [hz]
    simp

def reflectionSixInactiveWeight (I F Q:Ideal ActualEisensteinCubic.O) (e:completedReflectionPool I Q→Fin 6) : ℂ :=
  if reflectionSixValid e then reflectionInactiveStratumWeight I F Q (reflectionSixSupport e) else 0

lemma reflectionSixInactiveWeight_norm_le_one (I F Q:Ideal ActualEisensteinCubic.O)
    (e:completedReflectionPool I Q→Fin 6) : ‖reflectionSixInactiveWeight I F Q e‖≤1 := by
  unfold reflectionSixInactiveWeight
  split_ifs
  · exact reflectionInactiveStratumWeight_norm_le_one I F Q _
  · simp

lemma sum_reflectionSixInactiveWeight_unpad (I F Q:Ideal ActualEisensteinCubic.O)
    (G:(completedReflectionPool I Q→Fin 6)→ℂ) :
    (∑e:completedReflectionPool I Q→Fin 6,reflectionSixInactiveWeight I F Q e*G e)=
      ∑A:Finset (completedReflectionPool I Q),∑e:A→Fin 3,
        reflectionInactiveStratumWeight I F Q A*G (encodeReflectionSix ⟨A,e⟩) := by
  rw [sum_active_exceptional_eq_six]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he:reflectionSixValid e
  · rw [ite_eq_left he,encode_decodeReflectionSix e he]
    simp only [reflectionSixInactiveWeight,ite_eq_left he,decodeReflectionSix]
  · simp only [ite_eq_right he,reflectionSixInactiveWeight,zero_mul]

abbrev SixReflectionIndex (rays:ℕ) (I Q:Ideal ActualEisensteinCubic.O) :=
  Fin rays×(completedReflectionPool I Q→Fin 6)

def sixFixedCuspFiber (rays:ℕ) (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound:ℝ) (levelScale:SixReflectionIndex rays I Q→ℝ)
    (hlevel:∀x,0< levelScale x) (hlevelBound:∀x,levelScale x≤ levelBound)
    (cusp:SixReflectionIndex rays I Q→Fin 3) (unit:SixReflectionIndex rays I Q→ActualEisensteinCubic.Oˣ)
    (rayWeight:SixReflectionIndex rays I Q→ℂ) (hray:∀x,‖rayWeight x‖≤1)
    (rowPhase:SixReflectionIndex rays I Q→ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀x m k,‖rowPhase x m k‖≤1) : ReflectedFiberData rays levelBound K I F Q where
  pool:=completedReflectionPool I Q
  maximal:=completedReflectionPool_maximal I Q
  divides:=completedReflectionPool_divides I Q hI hQ
  branch:=fun x=> sixFixedCuspBranch I F Q hI hQ K levelBound (levelScale x) (hlevel x) (hlevelBound x)
    x.2 (cusp x) (unit x) (rowPhase x) (hrow x)
  weight:=fun x=> rayWeight x*reflectionSixInactiveWeight I F Q x.2
  weight_bound:=by
    intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (hray x)).trans (reflectionSixInactiveWeight_norm_le_one I F Q x.2)

theorem sixFixedCuspFiber_value (rays:ℕ) (I F Q:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound:ℝ) (levelScale:SixReflectionIndex rays I Q→ℝ)
    (hlevel:∀x,0< levelScale x) (hlevelBound:∀x,levelScale x≤ levelBound)
    (cusp:SixReflectionIndex rays I Q→Fin 3) (unit:SixReflectionIndex rays I Q→ActualEisensteinCubic.Oˣ)
    (rayWeight:SixReflectionIndex rays I Q→ℂ) (hray:∀x,‖rayWeight x‖≤1)
    (rowPhase:SixReflectionIndex rays I Q→ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀x m k,‖rowPhase x m k‖≤1)
    (W:ℝ→ℂ) (X ρ q:ℝ) (k:idealRange (completedResidualScale K I Q)) :
    let d:=sixFixedCuspFiber rays I F Q hI hQ K levelBound levelScale hlevel hlevelBound
      cusp unit rayWeight hray rowPhase hrow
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
      (rayWeight (t,e)*(sixFixedCuspBranch I F Q hI hQ K levelBound (levelScale (t,e))
        (hlevel (t,e)) (hlevelBound (t,e)) e (cusp (t,e)) (unit (t,e))
        (rowPhase (t,e)) (hrow (t,e))).value W X ρ q k) := by
          apply Finset.sum_congr rfl
          intro e _
          dsimp only [sixFixedCuspFiber]
          ring
    _=_ := by
      rw [sum_reflectionSixInactiveWeight_unpad]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [sixFixedCuspFiber]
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

open scoped BigOperators Classical

namespace CompletedGauss
open ActualEisensteinCubic LocalReflectionBrackets
local instance poolMaximalCount (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) : P.val.IsMaximal :=
  completedReflectionPool_maximal I Q P
noncomputable local instance poolFieldCount (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) : Field (ActualEisensteinCubic.O⧸P.val) :=
  Ideal.Quotient.field P.val
noncomputable local instance poolFintypeCount (I Q:Ideal ActualEisensteinCubic.O) (P:completedReflectionPool I Q) : Fintype (ActualEisensteinCubic.O⧸P.val) :=
  Fintype.ofFinite _

lemma reflectionSixInactiveWeight_support (I F Q:Ideal ActualEisensteinCubic.O)
    (e:completedReflectionPool I Q→Fin 6) (hne:reflectionSixInactiveWeight I F Q e≠0)
    (P:completedReflectionPool I Q) (hj:completedLocalExponent I F P.val≠0) :
    reflectionSixActive (e P) := by
  have he:reflectionSixValid e:=by
    by_contra he
    exact hne (by simp [reflectionSixInactiveWeight,he])
  have hprod:reflectionInactiveStratumWeight I F Q (reflectionSixSupport e)≠0:=by
    simpa only [reflectionSixInactiveWeight,ite_eq_left he] using hne
  by_contra hP
  have hm:P∈(Finset.univ:Finset (completedReflectionPool I Q))\reflectionSixSupport e:=by
    simp [reflectionSixSupport,hP]
  have hp:zeroFourierCoefficient (actualSextic P.val (completedReflectionPool_good I Q P))
      (completedLocalExponent I F P.val)≠0:=
    (Finset.prod_ne_zero_iff.mp hprod) P hm
  have hz:=canonical_zeroFourierCoefficient P.val (completedReflectionPool_good I Q P)
    (completedReflectionPool_odd I Q P) (completedLocalExponent I F P.val)
    (Nat.mod_lt _ (by decide : 0<6))
  apply hp
  simpa only [actualSextic,ite_eq_right hj] using hz

lemma sixReflectionIndex_card (rays:ℕ) (I Q:Ideal ActualEisensteinCubic.O) :
    Fintype.card (SixReflectionIndex rays I Q)=rays*6^(completedReflectionPool I Q).card := by
  simp [SixReflectionIndex]

theorem completedReflectionPool_count_small_power (ε:ℝ) (hε:0<ε) :
    ∃C:ℝ,0< C ∧ ∀I Q:Ideal ActualEisensteinCubic.O,I≠0→Q≠0→
      (6:ℝ)^(2*(completedReflectionPool I Q).card)≤
        C*((Ideal.absNorm I:ℝ)*(Ideal.absNorm Q:ℝ))^ε := by
  obtain ⟨C,hC,hbound⟩:=completed_branch_count_small_power ε hε
  refine ⟨C,hC,?_⟩
  intro I Q hI hQ
  have h:=hbound (I*Q) (mul_ne_zero hI hQ)
    (fun P:completedReflectionPool I Q=> P.val) Subtype.val_injective
    (completedReflectionPool_divides I Q hI hQ)
  simpa only [Fintype.card_coe,map_mul,Nat.cast_mul] using h

end CompletedGauss

namespace CanonicalRowCompletion

section
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve UniqueFactorizationMonoid

lemma actualSextic_sixth_one (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hg:lambda∉P) :
    actualSextic P hg^6=1 := by
  apply MulChar.ext
  intro t
  obtain ⟨n,hn⟩:=Ideal.Quotient.mk_surjective (t:ActualEisensteinCubic.O⧸P)
  have hnot:n∉P:=by
    intro hm
    have ht:(t:ActualEisensteinCubic.O⧸P)=0:=by rw [←hn];exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    exact t.ne_zero ht
  have h:=canonicalSextic_sixth_power_mask P hg n
  change actualSextic P hg (Ideal.Quotient.mk P (n^6))=_ at h
  rw [map_pow,map_pow,ite_eq_right hnot] at h
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,←hn]
  exact h

lemma actualSextic_power_mod_six (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hg:lambda∉P)
    (k:ℕ) (hk:k≠0) (n:ActualEisensteinCubic.O) :
    actualSextic P hg (Ideal.Quotient.mk P n)^k=
      (actualSextic P hg^(k % 6)) (Ideal.Quotient.mk P n) := by
  rw [←MulChar.pow_apply' _ hk,pow_eq_pow_mod _ (actualSextic_sixth_one P hg)]

lemma idealRowHom_eq_prime_count_product (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (n:ActualEisensteinCubic.O) :
    idealRowHom n I=∏P:PrimeIndex I,
      (actualSextic P.val ((supported_factors_good I hI P.val (Multiset.mem_toFinset.mp P.property)).2.1) ^
        ((normalizedFactors I).count P.val % 6)) (Ideal.Quotient.mk P.val n) := by
  have he:I=∏P:PrimeIndex I,P.val^((normalizedFactors I).count P.val):=by
    change I=∏P:(normalizedFactors I).toFinset,P.val^((normalizedFactors I).count P.val)
    exact ((Ideal.prod_normalizedFactors_eq_self hI.1).symm.trans (Finset.prod_multiset_count _)).trans
      (Finset.prod_coe_sort (normalizedFactors I).toFinset (fun P=> P^((normalizedFactors I).count P))).symm
  calc
    idealRowHom n I = idealRowHom n (∏P:PrimeIndex I,P.val^((normalizedFactors I).count P.val)) :=
      congrArg (idealRowHom n) he
    _ = ∏P:PrimeIndex I,idealRowHom n P.val ^ ((normalizedFactors I).count P.val) := by
      simp only [map_prod,map_pow]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro P hP
      rw [idealRowHom_prime n P.val
        ((supported_factors_good I hI P.val (Multiset.mem_toFinset.mp P.property)).2.1)]
      exact actualSextic_power_mod_six P.val _ _
        (Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.property))) n

lemma primeIndex_pairwise_coprime (I:Ideal ActualEisensteinCubic.O) :
    Pairwise (Function.onFun IsCoprime (fun P:PrimeIndex I=> P.val)) := by
  intro P Q hPQ
  exact Ideal.isCoprime_of_isMaximal (fun he=> hPQ (Subtype.ext he))

theorem idealRowHom_eq_principalSexticRow (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (n:ActualEisensteinCubic.O) :
    idealRowHom n I=
      principalSexticRow (fun P:PrimeIndex I=> P.val) (primeIndex_pairwise_coprime I)
        (fun P=>(supported_factors_good I hI P.val (Multiset.mem_toFinset.mp P.property)).2.1)
        (fun P=>(normalizedFactors I).count P.val % 6)
        (finitePrimeModulus (fun P:PrimeIndex I=> P.val))
        (span_finitePrimeModulus _)
        (Ideal.Quotient.mk _ n) := by
  rw [principalSexticRow_mk]
  exact idealRowHom_eq_prime_count_product I hI n

end

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CanonicalUnitEuler

lemma coprimalityMask_good_part (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r n:ActualEisensteinCubic.O)
    (hn:Supported (Ideal.span {n})) :
    coprimalityMask (u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) n=coprimalityMask r n := by
  have hl:IsCoprime lambda n:=
    PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mpr ((supported_span_iff n).mp hn).1
  have hneg2:IsCoprime (-2:ActualEisensteinCubic.O) n:=negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
    (by simpa only [neg_dvd] using ((supported_span_iff n).mp hn).2)
  have h2:IsCoprime (2:ActualEisensteinCubic.O) n:=hneg2.of_isCoprime_of_dvd_left ⟨-1,by ring⟩
  have hu:IsCoprime u.val n:=⟨(u⁻¹).val,0,by simp⟩
  have hla:IsCoprime (lambda^a) n:=hl.pow_left
  have h2b:IsCoprime ((2:ActualEisensteinCubic.O)^b) n:=h2.pow_left
  change (if IsCoprime (u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) n then (1:ℂ) else 0)=_
  rw [IsCoprime.mul_left_iff,IsCoprime.mul_left_iff,IsCoprime.mul_left_iff]
  simp only [hu,hla,h2b,true_and]
  rfl

lemma idealRowHom_sixth_denominator_mask (r n:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r})) :
    idealRowHom n ((Ideal.span {r})^6)=coprimalityMask r n := by
  rw [map_pow,←idealRowHom_argument_pow n 6 _ hr,idealRowHom_sixth_eq_mask n r hr]
  change (if IsCoprime n r then (1:ℂ) else 0)=(if IsCoprime r n then 1 else 0)
  rw [isCoprime_comm]

lemma mask_times_good_row (m:ActualEisensteinCubic.O) (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g r n:ActualEisensteinCubic.O)
    (hg:Supported (Ideal.span {g})) (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (hn:Supported (Ideal.span {n})) :
    coprimalityMask m n*idealRowHom n (Ideal.span {r})=
      idealRowHom n ((Ideal.span {g})^6*Ideal.span {r}) := by
  rw [hm,coprimalityMask_good_part um am bm g n hn,map_mul,
    idealRowHom_sixth_denominator_mask g n hg]

theorem rowTwist_eq_fixed_times_good_row_primary
    (Ψ:ActualEisensteinCubic.O→*ℂ) (m f z:ActualEisensteinCubic.O) (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hpr:lambda^2∣r-1) (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (n:ActualEisensteinCubic.O) (hpn:lambda^2∣n-1) :
    rowTwist Ψ m f z n=(Ψ*numeratorBadTwist u a b r hr) n *
      idealRowHom n ((Ideal.span {g})^6*Ideal.span {r}) := by
  rw [rowTwist_eq_actualPeriodicRow_primary Ψ m f z hmLam hm2 u a b r hr hpr hx n hpn]
  by_cases hn:Supported (Ideal.span {n})
  · change ((Ψ n*coprimalityMask m n)*numeratorBadTwist u a b r hr n)*idealRowHom n (Ideal.span {r})=
      (Ψ n*numeratorBadTwist u a b r hr n)*_
    rw [show ((Ψ n*coprimalityMask m n)*numeratorBadTwist u a b r hr n)*idealRowHom n (Ideal.span {r})=
      (Ψ n*numeratorBadTwist u a b r hr n)*(coprimalityMask m n*idealRowHom n (Ideal.span {r})) by ring,
      mask_times_good_row m um am bm g r n hg hm hn]
  · change ((Ψ n*coprimalityMask m n)*numeratorBadTwist u a b r hr n)*_=
      (Ψ n*numeratorBadTwist u a b r hr n)*_
    rw [numeratorBadTwist_zero_of_not_supported u a b r hr n hn]
    simp only [mul_zero,zero_mul]

lemma fixedNumeratorTwist_periodic (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O)
    (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r})) :
    CanonicalCoefficientClass.FactorsModulo (Q*Ideal.span {(72:ActualEisensteinCubic.O)})
      (Ψ*numeratorBadTwist u a b r hr) := by
  intro x y hxy
  change Ψ x*numeratorBadTwist u a b r hr x=Ψ y*numeratorBadTwist u a b r hr y
  rw [hΨ x y (Ideal.mul_le_left hxy),numeratorBadTwist_periodic u a b r hr x y (Ideal.mul_le_right hxy)]

theorem exists_fixed_twist_principal_row (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O)
    (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ) (hΨnorm:∀n,‖Ψ n‖≤1)
    (m f z:ActualEisensteinCubic.O) (hm:m≠0) (hf:f≠0) (hz:z≠0) (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) :
    ∃(I:Ideal ActualEisensteinCubic.O)(hI:Supported I)(φ:ActualEisensteinCubic.O→*ℂ),
      CanonicalCoefficientClass.FactorsModulo (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) φ ∧
      (∀n,‖φ n‖≤1) ∧
      (∀n,lambda^2∣n-1 → rowTwist Ψ m f z n=φ n *
        principalSexticRow (fun P:PrimeIndex I=> P.val) (primeIndex_pairwise_coprime I)
          (fun P=>(supported_factors_good I hI P.val (Multiset.mem_toFinset.mp P.property)).2.1)
          (fun P=>(UniqueFactorizationMonoid.normalizedFactors I).count P.val % 6)
          (finitePrimeModulus (fun P:PrimeIndex I=> P.val)) (span_finitePrimeModulus _)
          (Ideal.Quotient.mk _ n)) := by
  obtain ⟨um,am,bm,g,hg,hpg,hmf⟩:=exists_supported_numerator_factorization m hm
  obtain ⟨u,a,b,r,hr,hpr,hxf⟩:=exists_supported_numerator_factorization (f^4*z)
    (mul_ne_zero (pow_ne_zero _ hf) hz)
  let I:Ideal ActualEisensteinCubic.O:=(Ideal.span {g})^6*Ideal.span {r}
  have hI:Supported I:=by
    change Supported ((Ideal.span {g})^6*Ideal.span {r})
    rw [supported_mul_iff]
    exact ⟨supported_pow hg 6,hr⟩
  refine ⟨I,hI,Ψ*numeratorBadTwist u a b r hr,
    fixedNumeratorTwist_periodic Ψ Q hΨ u a b r hr,?_,?_⟩
  · intro n
    change ‖Ψ n*numeratorBadTwist u a b r hr n‖≤1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (hΨnorm n)).trans (numeratorBadTwist_norm u a b r hr n)
  · intro n hpn
    rw [←idealRowHom_eq_principalSexticRow I hI n]
    exact rowTwist_eq_fixed_times_good_row_primary Ψ m f z hmLam hm2 um am bm g hg hmf
      u a b r hr hpr hxf n hpn

theorem rowTwist_completedT_eq_periodic (Ψ:ActualEisensteinCubic.O→*ℂ) (m f z:ActualEisensteinCubic.O)
    (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O)
    (hr:Supported (Ideal.span {r})) (hpr:lambda^2∣r-1)
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r) (W:ℝ→ℂ) (X:ℝ) :
    completedT (rowTwist Ψ m f z) W X=completedT (actualPeriodicRow Ψ m u a b r hr) W X :=
  completedT_congr_primary _ _
    (rowTwist_eq_actualPeriodicRow_primary Ψ m f z hmLam hm2 u a b r hr hpr hx) W X

end CanonicalRowCompletion

namespace ShortDraftCusp
open ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT FiniteGaussPhase
noncomputable local instance A4unitsField (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Field (ActualEisensteinCubic.O⧸P) := Ideal.Quotient.field P

theorem exists_A4_local_units {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (c0 U w:ActualEisensteinCubic.O) (hbez:U*(∏i,p i)+(ramifiedTraceLambda^3*w)*c0=1) :
    ∃σ ε:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,
      (∀i,(σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})=
        Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^2*c0*cofactor p i)) ∧
      ∀i,Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^3*c0*cofactor p i)*
        (σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(ε i:ActualEisensteinCubic.O⧸Ideal.span {p i})=-1 := by
  have hone (i:ι) : ∃σ ε:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,
      (σ:ActualEisensteinCubic.O⧸Ideal.span {p i})=Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^2*c0*cofactor p i) ∧
      Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^3*c0*cofactor p i)*
        (σ:ActualEisensteinCubic.O⧸Ideal.span {p i})*(ε:ActualEisensteinCubic.O⧸Ideal.span {p i})=-1 := by
    let q:=Ideal.Quotient.mk (Ideal.span {p i})
    have hz:q (∏k,p k)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem p (Finset.mem_univ i)))
    have hb:q (ramifiedTraceLambda^3*c0)*q w=1 := by
      have he:=congrArg q hbez
      simp only [map_add,map_mul,map_pow,map_one,hz,mul_zero,zero_add] at he
      simpa only [map_mul,map_pow,mul_assoc,mul_comm,mul_left_comm] using he
    have hb0:q (ramifiedTraceLambda^3*c0)≠0 := by
      intro he
      rw [he,zero_mul] at hb
      exact zero_ne_one hb
    have hc0:q (cofactor p i)≠0 := by
      intro he
      have hi:=productTraceShift_inverse p hp hcop i
      change q (cofactor p i)*_=1 at hi
      rw [he,zero_mul] at hi
      exact zero_ne_one hi
    have hB:q (ramifiedTraceLambda^3*c0*cofactor p i)≠0 := by
      rw [map_mul]
      exact mul_ne_zero hb0 hc0
    have hS:q (ramifiedTraceLambda^2*c0*cofactor p i)≠0 := by
      intro he
      apply hB
      calc
        _=q ramifiedTraceLambda*q (ramifiedTraceLambda^2*c0*cofactor p i) := by
          simp only [map_mul,map_pow]
          ring
        _=0:=by rw [he,mul_zero]
    let σ:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ:=Units.mk0 _ hS
    let B:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ:=Units.mk0 _ hB
    refine ⟨σ,-(B*σ)⁻¹,rfl,?_⟩
    have hcancel:=congrArg (fun u:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ=>(u:ActualEisensteinCubic.O⧸Ideal.span {p i}))
      (mul_inv_cancel (B*σ))
    simpa only [B,Units.val_mk0,Units.val_mul,Units.val_one,Units.val_neg,mul_neg] using congrArg Neg.neg hcancel
  choose σ ε hσ hε using hone
  exact ⟨σ,ε,hσ,hε⟩

end ShortDraftCusp

section
open scoped BigOperators Classical MatrixGroups Matrix

namespace ShortDraftCusp
open ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT FiniteGaussPhase
open CompletedGauss CubicKubota CubicJacobiGlobal LocalReflectionBrackets
noncomputable local instance principalStratumField (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Field (ActualEisensteinCubic.O⧸P) := Ideal.Quotient.field P
noncomputable local instance principalStratumFintype (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Fintype (ActualEisensteinCubic.O⧸P) := Fintype.ofFinite _

theorem principal_stratum_multiplier {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (c0 U w x:ActualEisensteinCubic.O) (hc0:c0≠0) (hr:lambda^2∣(∏i,p i)-1)
    (hbez:U*(∏i,p i)+(ramifiedTraceLambda^3*w)*c0=1)
    (g:(∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→levelThree)
    (hC:∀v,(g v:SL(2,ActualEisensteinCubic.O)) 1 0=c0*∏i,p i)
    (hA:∀v,(9:ActualEisensteinCubic.O)*c0∣(g v:SL(2,ActualEisensteinCubic.O)) 0 0-(g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0)
    (hD:∀v,ramifiedTraceLambda^3*c0∣(g v:SL(2,ActualEisensteinCubic.O)) 1 1-(g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1)
    (σ ε:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)
    (hfreq:∀v i,Ideal.Quotient.mk (Ideal.span {p i}) ((g v:SL(2,ActualEisensteinCubic.O)) 0 0)=
      (σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(v i:ActualEisensteinCubic.O⧸Ideal.span {p i}))
    (hε:∀i,Ideal.Quotient.mk (Ideal.span {p i})
      (ramifiedTraceLambda^3*c0*cofactor p i)*(σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(ε i:ActualEisensteinCubic.O⧸Ideal.span {p i})=-1)
    (j:ι→ℕ) (hj:∀i,j i<6) :
    (∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,
      (∏i,finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i))
        (fun t=>(actualSextic (Ideal.span {p i}) (hg i)^j i) t) (v i))*
      star (complexCharacter (g v))*
      ShortDraftTrace.breveE (-(eisEmbedding ((g v:SL(2,ActualEisensteinCubic.O)) 1 1)*(eisEmbedding x/eisLam^4))/
        (eisEmbedding c0*eisEmbedding (∏i,p i)))) =
    (star (eisEmbedding (symbol c0 ((g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0)))*
      A4BadPhase c0 hc0 ((g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1) U x)*
    ∏i,(((actualSextic (Ideal.span {p i}) (hg i))⁻¹)^2) (σ i)*
      phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (ε i)*
      bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i) (Ideal.Quotient.mk _ x) := by
  let a0:=(g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0
  let d0:=(g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1
  let C:=star (eisEmbedding (symbol c0 a0))*A4BadPhase c0 hc0 d0 U x
  let f:=fun i (v:(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)=> frequencyRow
    (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i)
    (σ i) (ε i) (Ideal.Quotient.mk _ x) v
  have hpoint (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
      star (complexCharacter (g v))*
      ShortDraftTrace.breveE (-(eisEmbedding ((g v:SL(2,ActualEisensteinCubic.O)) 1 1)*(eisEmbedding x/eisLam^4))/
        (eisEmbedding c0*eisEmbedding (∏i,p i)))=
      C*∏i,frequencyMultiplier (actualSextic (Ideal.span {p i}) (hg i))
        (quotientTrace (p i) (hp i)) (σ i) (ε i) (Ideal.Quotient.mk _ x) (v i) := by
    have hbad:A4BadPhase c0 hc0 ((g v:SL(2,ActualEisensteinCubic.O)) 1 1) U x=A4BadPhase c0 hc0 d0 U x := by
      apply A4BadPhase_eq_of_residue
      convert dvd_mul_of_dvd_left (hD v) U using 1 ; ring
    have hfixed:symbol c0 ((g v:SL(2,ActualEisensteinCubic.O)) 0 0)=symbol c0 a0 :=
      A3_fixed_factor_congr 9 c0 _ _ (dvd_refl _) (levelThree_primary (g v))
        (levelThree_primary (g (fun _=>1))) (hA v)
    have hdet:(g v:SL(2,ActualEisensteinCubic.O)) 0 0*(g v:SL(2,ActualEisensteinCubic.O)) 1 1-
        (g v:SL(2,ActualEisensteinCubic.O)) 0 1*(c0*∏i,p i)=1 := by
      rw [←hC v]
      simpa only [Matrix.det_fin_two] using (g v:SL(2,ActualEisensteinCubic.O)).property
    have hlocal:=A3_A4_frequency_product p hp hcop hg
      ((g v:SL(2,ActualEisensteinCubic.O)) 0 0) ((g v:SL(2,ActualEisensteinCubic.O)) 0 1) c0 ((g v:SL(2,ActualEisensteinCubic.O)) 1 1)
      U w x hc0 hdet hbez σ ε (fun i=>(v i:ActualEisensteinCubic.O⧸Ideal.span {p i})) (hfreq v) hε
    rw [A3_principal_character (g v) (g v).property c0 (∏i,p i) (hC v) hr,hfixed,star_mul]
    calc
      _=star (eisEmbedding (symbol c0 a0))*
          (star (eisEmbedding (symbol ((g v:SL(2,ActualEisensteinCubic.O)) 0 0) (∏i,p i)))*
            ShortDraftTrace.breveE (-(eisEmbedding ((g v:SL(2,ActualEisensteinCubic.O)) 1 1)*(eisEmbedding x/eisLam^4))/
              (eisEmbedding c0*eisEmbedding (∏i,p i)))) := by ring
      _=_ := by rw [hlocal,hbad];dsimp only [C];ring
  calc
    _=C*∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,∏i,f i (v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [mul_assoc, hpoint]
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

end ShortDraftCusp

namespace CubicEisenstein
open ActualEisensteinCubic CubicKubota EisensteinCuspModThree ConcreteTraceCRT

lemma cuspRepresentative_zero_eq_one : cuspRepresentative 0=(1:SL(2,ActualEisensteinCubic.O)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspRepresentative,cuspParameter,lowerCuspMatrix]

def principalCuspDatum (g:levelThree) (hc:(g:SL(2,ActualEisensteinCubic.O)) 1 0≠0) : SourceCuspDatum where
  gamma:=sourceLevelInclusion g
  index:=0
  lower_ne_zero:=by
    change (integralComplexMatrix (g:SL(2,ActualEisensteinCubic.O))*integralComplexMatrix (cuspRepresentative 0)) 1 0≠0
    rw [cuspRepresentative_zero_eq_one,map_one,mul_one,integralComplexMatrix_apply]
    exact eisEmbedding_ne_zero hc

lemma principalCuspDatum_matrix (g:levelThree) (hc:(g:SL(2,ActualEisensteinCubic.O)) 1 0≠0) :
    (principalCuspDatum g hc).matrix=integralComplexMatrix (g:SL(2,ActualEisensteinCubic.O)) := by
  change integralComplexMatrix (g:SL(2,ActualEisensteinCubic.O))*integralComplexMatrix (cuspRepresentative 0)=_
  rw [cuspRepresentative_zero_eq_one,map_one,mul_one]

lemma principalCuspDatum_height (g:levelThree) (hc:(g:SL(2,ActualEisensteinCubic.O)) 1 0≠0) :
    (principalCuspDatum g hc).heightScale=‖eisEmbedding ((g:SL(2,ActualEisensteinCubic.O)) 1 0)‖^2 := by
  rw [SourceCuspDatum.heightScale,principalCuspDatum_matrix,integralComplexMatrix_apply]

lemma principalCuspDatum_dual (g:levelThree) (hc:(g:SL(2,ActualEisensteinCubic.O)) 1 0≠0) :
    (principalCuspDatum g hc).dualPoint=
      -eisEmbedding ((g:SL(2,ActualEisensteinCubic.O)) 1 1)/eisEmbedding ((g:SL(2,ActualEisensteinCubic.O)) 1 0) := by
  rw [SourceCuspDatum.dualPoint,principalCuspDatum_matrix]
  rfl

lemma principalCuspDatum_multiplier (g:levelThree) (hc:(g:SL(2,ActualEisensteinCubic.O)) 1 0≠0) :
    (principalCuspDatum g hc).multiplier=
      -star (complexCharacter g)/(eisEmbedding ((g:SL(2,ActualEisensteinCubic.O)) 1 0))^2 := by
  rw [SourceCuspDatum.multiplier,principalCuspDatum_matrix,integralComplexMatrix_apply]
  change -star (levelTwoComplexCharacter (sourceLevelInclusion g))/_=_
  rw [sourceLevelInclusion_character]

lemma infinity_phaseNumerator_embedding (h:ActualEisensteinCubic.O) :
    eisEmbedding (ramifiedTraceLambda*h)=-eisLam^4*cuspFrequency h := by
  rw [map_mul,ramifiedEmbedding_traceLambda,cuspFrequency]
  field_simp [eisLam_ne_zero]
  linear_combination eisEmbedding h*TraceLambdaPhase.eisLam_sq

lemma principalCuspDatum_phase (g:levelThree) (hc:(g:SL(2,ActualEisensteinCubic.O)) 1 0≠0) (h:ActualEisensteinCubic.O) :
    ShortDraftTrace.breveE (-cuspFrequency h*(principalCuspDatum g hc).dualPoint)=
      ShortDraftTrace.breveE (-(eisEmbedding ((g:SL(2,ActualEisensteinCubic.O)) 1 1)*
        (eisEmbedding (ramifiedTraceLambda*h)/eisLam^4))/eisEmbedding ((g:SL(2,ActualEisensteinCubic.O)) 1 0)) := by
  rw [principalCuspDatum_dual,infinity_phaseNumerator_embedding]
  congr 1
  field_simp [eisLam_ne_zero,eisEmbedding_ne_zero hc]

end CubicEisenstein
end

namespace CubicEisenstein
open scoped BigOperators Classical ContDiff MatrixGroups Matrix

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CompletedDyadic
open CubicKubota CubicJacobiGlobal ShortDraftCusp LocalReflectionBrackets FiniteGaussPhase
noncomputable local instance smoothingField (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Field (ActualEisensteinCubic.O⧸P) := Ideal.Quotient.field P
noncomputable local instance smoothingFintype (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] :
    Fintype (ActualEisensteinCubic.O⧸P) := Fintype.ofFinite _

set_option maxHeartbeats 1200000 in
theorem principal_stratum_smoothed {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (c0 U w:ActualEisensteinCubic.O) (hc0:c0≠0) (hr:lambda^2∣(∏i,p i)-1)
    (hbez:U*(∏i,p i)+(ramifiedTraceLambda^3*w)*c0=1)
    (g:(∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→levelThree)
    (hC:∀v,(g v:SL(2,ActualEisensteinCubic.O)) 1 0=c0*∏i,p i)
    (hA:∀v,(9:ActualEisensteinCubic.O)*c0∣(g v:SL(2,ActualEisensteinCubic.O)) 0 0-(g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0)
    (hD:∀v,ramifiedTraceLambda^3*c0∣(g v:SL(2,ActualEisensteinCubic.O)) 1 1-(g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1)
    (σ ε:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)
    (hfreq:∀v i,Ideal.Quotient.mk (Ideal.span {p i}) ((g v:SL(2,ActualEisensteinCubic.O)) 0 0)=
      (σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(v i:ActualEisensteinCubic.O⧸Ideal.span {p i}))
    (hε:∀i,Ideal.Quotient.mk (Ideal.span {p i})
      (ramifiedTraceLambda^3*c0*cofactor p i)*(σ i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(ε i:ActualEisensteinCubic.O⧸Ideal.span {p i})=-1)
    (j:ι→ℕ) (hj:∀i,j i<6)
    (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0< lo) (hsupp:Function.support W⊆Set.Icc lo hi)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X) :
    let c:=c0*∏i,p i
    let Q:ℝ:=‖eisEmbedding c‖^2
    let hc:∀v,(g v:SL(2,ActualEisensteinCubic.O)) 1 0≠0:=fun v=> by
      rw [hC v];exact mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr (fun i _=> hp i))
    let weight:=fun v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ=>
      ∏i,finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i))
        (fun t=>(actualSextic (Ideal.span {p i}) (hg i)^j i) t) (v i)
    (∑v,weight v*(principalCuspDatum (g v) (hc v)).smoothedKernel W X)=
    fixedRadialCoefficientScalar*∑'t:ThetaFullIndex,
      ((fixedConjugateCuspArray 0 t.1 t.2.1 t.2.2.1.val t.2.2.2.val*
        sourceFrequencyAngle (thetaFullFrequency t))/
        ((ramifiedScale 1 completedRamifiedStep t.2.1*
          Real.sqrt (Ideal.absNorm t.2.2.1.val:ℝ)*(Ideal.absNorm t.2.2.2.val:ℝ):ℝ):ℂ))*
      CubicReflectionKernel.paperKernel (Vstar W)
        (X*sourceCuspRadialLength (thetaFullFrequency t)/(27*Q^2))*
      (-(Q:ℂ)/(eisEmbedding c)^2*
        ((star (eisEmbedding (symbol c0 ((g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0)))*
          A4BadPhase c0 hc0 ((g (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1) U (ramifiedTraceLambda*thetaFullFrequency t))*
        ∏i,(((actualSextic (Ideal.span {p i}) (hg i))⁻¹)^2) (σ i)*
          phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (ε i)*
          bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i)
            (Ideal.Quotient.mk _ (ramifiedTraceLambda*thetaFullFrequency t)))) := by
  dsimp only
  let c:=c0*∏i,p i
  let Q:ℝ:=‖eisEmbedding c‖^2
  have hc:∀v,(g v:SL(2,ActualEisensteinCubic.O)) 1 0≠0:=fun v=> by
    rw [hC v];exact mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr (fun i _=> hp i))
  let d:=fun v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ=> principalCuspDatum (g v) (hc v)
  let weight:=fun v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ=>
    ∏i,finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i))
      (fun t=>(actualSextic (Ideal.span {p i}) (hg i)^j i) t) (v i)
  have hheight:∀v,(d v).heightScale=Q:=by
    intro v
    rw [principalCuspDatum_height,hC v]
  have hcol:=sum_smoothedKernel_common_cusp d weight 0 Q (fun _=> rfl) hheight
    W lo hi hlo hsupp hW X hX
  change (∑v,weight v*(d v).smoothedKernel W X)=_
  rw [hcol]
  refine congrArg (fixedRadialCoefficientScalar * ·) ?_
  apply tsum_congr
  intro t
  simp only [sourceCuspScale,Matrix.cons_val_zero,Complex.ofReal_one,div_one,one_pow,mul_one]
  refine congrArg ((_ : ℂ) * ·) ?_
  let x:=ramifiedTraceLambda*thetaFullFrequency t
  have hlocal:=principal_stratum_multiplier p hp hcop hg hchar c0 U w x hc0 hr hbez
    g hC hA hD σ ε hfreq hε j hj
  calc
    _=(-(Q:ℂ)/(eisEmbedding c)^2)*
        ∑v,weight v*star (complexCharacter (g v))*
          ShortDraftTrace.breveE (-(eisEmbedding ((g v:SL(2,ActualEisensteinCubic.O)) 1 1)*(eisEmbedding x/eisLam^4))/
            (eisEmbedding c0*eisEmbedding (∏i,p i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      change weight v*((principalCuspDatum (g v) (hc v)).multiplier*(Q:ℂ))*
        ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency t)*(principalCuspDatum (g v) (hc v)).dualPoint)=_
      rw [principalCuspDatum_multiplier,principalCuspDatum_phase,hC v,map_mul]
      dsimp only [c,x]
      rw [map_mul]
      ring
    _=_:=by rw [hlocal]

end CubicEisenstein

open scoped Classical BigOperators MatrixGroups

namespace ShortDraftCRT
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT PrimaryIdealUnitReindex

lemma exists_primary_unit_multiple (x:ActualEisensteinCubic.O) (hx:¬lambda∣x) :
    ∃u:ActualEisensteinCubic.Oˣ,lambda^2∣u.val*x-1 := by
  have hg:primaryGenerator (Ideal.span {x})≠0:=primaryGenerator_span_ne_zero_iff x |>.mpr hx
  have hspec:=primaryGenerator_spec (Ideal.span {x}) hg
  have ha:Associated x (primaryGenerator (Ideal.span {x})):=
    Ideal.span_singleton_eq_span_singleton.mp hspec.1.symm
  obtain ⟨u,hu⟩:=ha
  refine ⟨u,?_⟩
  rw [mul_comm,hu]
  exact hspec.2

lemma normalize_coprime_pair (a c:ActualEisensteinCubic.O) (hcop:IsCoprime a c) :
    ∃u:ActualEisensteinCubic.Oˣ,IsCoprime (u.val*a) (u.val*c) ∧
      (lambda∣u.val*c→lambda^2∣u.val*a-1) ∧
      (¬lambda∣u.val*c→lambda^2∣u.val*c-1) := by
  have hunit (u:ActualEisensteinCubic.Oˣ):IsCoprime (u.val*a) (u.val*c) := by
    obtain ⟨r,s,hrs⟩:=hcop
    refine ⟨r*(↑u⁻¹:ActualEisensteinCubic.O),s*(↑u⁻¹:ActualEisensteinCubic.O),?_⟩
    calc
      _=((↑u⁻¹:ActualEisensteinCubic.O)*u.val)*(r*a+s*c):=by ring
      _=1:=by rw [Units.inv_mul,hrs,mul_one]
  have hd (u:ActualEisensteinCubic.Oˣ):lambda∣u.val*c↔lambda∣c := by
    constructor
    · intro h
      have hh:=dvd_mul_of_dvd_right h (↑u⁻¹:ActualEisensteinCubic.O)
      simpa only [←mul_assoc,Units.inv_mul,one_mul] using hh
    · intro h
      exact dvd_mul_of_dvd_right h u.val
  by_cases hc:lambda∣c
  · have ha:¬lambda∣a:=fun h=> lambda_prime_actual.not_isUnit (hcop.isUnit_of_dvd' h hc)
    obtain ⟨u,hu⟩:=exists_primary_unit_multiple a ha
    exact ⟨u,hunit u,fun _=> hu,fun hn=> False.elim (hn ((hd u).mpr hc))⟩
  · obtain ⟨u,hu⟩:=exists_primary_unit_multiple c hc
    exact ⟨u,hunit u,fun h=> False.elim (hc ((hd u).mp h)),fun _=> hu⟩

theorem exists_normalized_rational_cusp (a c:ActualEisensteinCubic.O) (hc:c≠0) :
    ∃a0 c0:ActualEisensteinCubic.O,c0≠0 ∧ c0∣c ∧ IsCoprime a0 c0 ∧
      eisEmbedding a0/eisEmbedding c0=eisEmbedding a/eisEmbedding c ∧
      (lambda∣c0→lambda^2∣a0-1) ∧ (¬lambda∣c0→lambda^2∣c0-1) := by
  let d:ActualEisensteinCubic.O:=IsBezout.gcd a c
  obtain ⟨a',ha⟩:=IsBezout.gcd_dvd_left a c
  obtain ⟨c',hc'⟩:=IsBezout.gcd_dvd_right a c
  change a=d*a' at ha
  change c=d*c' at hc'
  have hd:d≠0:=by intro hz; exact hc (by rw [hc',hz,zero_mul])
  have hcp:c'≠0:=by intro hz; exact hc (by rw [hc',hz,mul_zero])
  obtain ⟨r,s,hrs⟩:=IsBezout.gcd_eq_sum a c
  have hred:IsCoprime a' c':=by
    refine ⟨r,s,?_⟩
    apply mul_left_cancel₀ hd
    change d*(r*a'+s*c')=d*1
    calc
      _=r*a+s*c:=by rw [ha,hc'];ring
      _=d:=hrs
      _=_:=by ring
  obtain ⟨u,hu,hua,huc⟩:=normalize_coprime_pair a' c' hred
  refine ⟨u.val*a',u.val*c',mul_ne_zero u.ne_zero hcp,?_,hu,?_,hua,huc⟩
  · refine ⟨d*(↑u⁻¹:ActualEisensteinCubic.O),?_⟩
    rw [hc']
    calc
      d*c'=((u.val*(↑u⁻¹:ActualEisensteinCubic.O))*d)*c':=by rw [Units.mul_inv,one_mul]
      _=_:=by ring
  · rw [ha,hc',map_mul,map_mul,map_mul,map_mul]
    have he:=eisEmbedding_ne_zero hd
    have hf:=eisEmbedding_ne_zero hcp
    have hu0:=eisEmbedding_ne_zero u.ne_zero
    field_simp

end ShortDraftCRT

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

open scoped Classical

namespace CubicEisenstein

section
open ActualEisensteinCubic

lemma divisor_principal_norm_le (c0 c:ActualEisensteinCubic.O) (hc:c≠0) (hdiv:c0∣c) :
    (Ideal.absNorm (Ideal.span {c0}):ℝ)≤(Ideal.absNorm (Ideal.span {c}):ℝ) := by
  have hp:0< Ideal.absNorm (Ideal.span {c}):=Nat.pos_of_ne_zero (by
    intro hz
    exact hc (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz)))
  have hd:Ideal.absNorm (Ideal.span {c0})∣Ideal.absNorm (Ideal.span {c}) := by
    obtain ⟨d,hd⟩:=hdiv
    rw [hd,←Ideal.span_singleton_mul_span_singleton,map_mul]
    exact dvd_mul_right _ _
  exact_mod_cast Nat.le_of_dvd hp hd

def fixedCuspLevelBound (c:ActualEisensteinCubic.O) : ℝ :=
  243*(Ideal.absNorm (Ideal.span {c}):ℝ)^2

def fixedCuspLevelScale (j:Fin 3) (c0:ActualEisensteinCubic.O) : ℝ :=
  27*(sourceCuspScale j)^2*(Ideal.absNorm (Ideal.span {c0}):ℝ)^2

lemma fixedCuspLevelBound_ge_one (c:ActualEisensteinCubic.O) (hc:c≠0) : 1≤ fixedCuspLevelBound c := by
  have hp:1≤ Ideal.absNorm (Ideal.span {c}):=Nat.one_le_iff_ne_zero.mpr (by
    intro hz
    exact hc (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz)))
  have hr:(1:ℝ)≤(Ideal.absNorm (Ideal.span {c}):ℝ):=by exact_mod_cast hp
  unfold fixedCuspLevelBound
  nlinarith

lemma fixedCuspLevelScale_pos (j:Fin 3) (c0:ActualEisensteinCubic.O) (hc0:c0≠0) : 0< fixedCuspLevelScale j c0 := by
  have hp:0< Ideal.absNorm (Ideal.span {c0}):=Nat.pos_of_ne_zero (by
    intro hz
    exact hc0 (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz)))
  have hr:(0:ℝ)<(Ideal.absNorm (Ideal.span {c0}):ℝ):=by exact_mod_cast hp
  have hs:=sourceCuspScale_pos j
  unfold fixedCuspLevelScale
  positivity

lemma fixedCuspLevelScale_le (j:Fin 3) (c0 c:ActualEisensteinCubic.O) (hc:c≠0) (hdiv:c0∣c) :
    fixedCuspLevelScale j c0≤ fixedCuspLevelBound c := by
  have hd:=divisor_principal_norm_le c0 c hc hdiv
  have hs:(sourceCuspScale j)^2≤9:=by fin_cases j <;> norm_num [sourceCuspScale]
  unfold fixedCuspLevelScale fixedCuspLevelBound
  calc
    27*(sourceCuspScale j)^2*(Ideal.absNorm (Ideal.span {c0}):ℝ)^2≤
      27*9*(Ideal.absNorm (Ideal.span {c}):ℝ)^2:=by gcongr
    _=_:=by ring

end

section
open scoped BigOperators Classical MatrixGroups Matrix

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CubicKubota
open CubicJacobiGlobal ShortDraftCusp ShortDraftCRT FiniteGaussPhase

lemma A4_traceLambda_pow_four : ramifiedTraceLambda^4=(9:ActualEisensteinCubic.O) := by
  apply eisEmbedding_injective
  rw [map_pow,map_ofNat,ramifiedEmbedding_traceLambda]
  calc
    _=(eisLam^2)^2:=by ring
    _=9:=by rw [TraceLambdaPhase.eisLam_sq];norm_num

structure PrincipalStratumArithmetic {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) (N a0 c0:ActualEisensteinCubic.O) where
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
  gamma : (∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)→levelThree
  numerator : ∀v,(gamma v:SL(2,ActualEisensteinCubic.O)) 0 0=finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)
  denominator : ∀v,(gamma v:SL(2,ActualEisensteinCubic.O)) 1 0=c0*∏i,p i
  numerator_fixed : ∀v,(9:ActualEisensteinCubic.O)*c0∣(gamma v:SL(2,ActualEisensteinCubic.O)) 0 0-(gamma (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0
  inverse_fixed : ∀v,ramifiedTraceLambda^3*c0∣(gamma v:SL(2,ActualEisensteinCubic.O)) 1 1-(gamma (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1

theorem exists_principalStratumArithmetic {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hprimary:∀i,lambda^2∣p i-1)
    (N a0 c0:ActualEisensteinCubic.O) (hc0:c0≠0) (hc3:(3:ActualEisensteinCubic.O)∣c0)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (ha0:lambda^2∣a0-1) (hac:IsCoprime a0 c0)
    (hNp:∀i,IsCoprime N (p i)) :
    Nonempty (PrincipalStratumArithmetic p N a0 c0) := by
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
  have hbez:U*r+(ramifiedTraceLambda^3*w)*c0=1 := by
    linear_combination huw
  obtain ⟨σ,ε,hσ,hε⟩:=exists_A4_local_units p hp hcop c0 U w hbez
  have hlf (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ):=
    exists_strong_unit_frequency_lifts N p hNp v
  choose lift hlift hres hlcop using hlf
  let a:=fun v=> finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)
  have hap:∀v,lambda^2∣a v-1 := by
    intro v
    have hfixed:N∣a v-a0*r:=finiteCrossNumerator_fixed N a0 c0 ramifiedTraceLambda p (lift v)
      (fun i=>(dvd_pow_self N (by decide : (2:ℕ)≠0)).trans (hlift v i))
    have hbase:=primary_mul a0 r ha0 hr
    convert dvd_add (hstdN.trans hfixed) hbase using 1 ; ring
  have hpairs:Pairwise (Function.onFun IsCoprime p):=by
    intro i k hik
    exact (Ideal.isCoprime_span_singleton_iff _ _).mp (hcop hik)
  have hacop:∀v,IsCoprime (a v) (c0*r) := by
    intro v
    exact finiteCrossNumerator_coprime a0 c0 ramifiedTraceLambda p (lift v) hac hpairs
      (fun i=>(hNp i).of_isCoprime_of_dvd_left hcN)
      (fun i=>(hNp i).of_isCoprime_of_dvd_left hlN) (hlcop v)
  obtain ⟨b,d,C,hdet,hb,hd,hmat⟩:=exists_primary_numerator_sector_completions
    N c0 hc0 h9N (fun (_:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ)=>()) a (fun _=> r)
    hap (fun _=> hr) hacop (fun _=> hrNc)
    (fun v z _=> finiteCrossNumerator_fixed_sector N a0 c0 ramifiedTraceLambda p (lift v)
      p (lift z) hcN (hlift v) (hlift z) (by simp))
    (fun _ _ _=> by simp)
  let mat:=fun v=> controlledCompletionMatrix (a v) (b v) (c0*r) (d v) (hdet v)
  have hm:∀v,mat v∈levelThree:=by
    intro v
    apply A3_principal_mem_levelThree (mat v)
    · exact three_dvd_primary_sub_one (a v) (hap v)
    · exact (show (3:ActualEisensteinCubic.O)∣9 from ⟨3,by norm_num⟩).trans (hb v)
    · exact dvd_mul_of_dvd_left hc3 r
    · exact hd v
  let gamma:=fun v=>(⟨mat v,hm v⟩:levelThree)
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
    gamma := gamma
    numerator := fun _=> rfl
    denominator := fun _=> rfl
    numerator_fixed := fun v=> hN.trans (hentry v 0 0)
    inverse_fixed := fun v=> hDN.trans (hentry v 1 1)
  }⟩

lemma PrincipalStratumArithmetic.frequency_congruence {ι:Type*} [Fintype ι]
    {p:ι→ActualEisensteinCubic.O} {N a0 c0:ActualEisensteinCubic.O} (D:PrincipalStratumArithmetic p N a0 c0)
    (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) (i:ι) :
    Ideal.Quotient.mk (Ideal.span {p i}) ((D.gamma v:SL(2,ActualEisensteinCubic.O)) 0 0)=
      (D.sigma i:ActualEisensteinCubic.O⧸Ideal.span {p i})*(v i:ActualEisensteinCubic.O⧸Ideal.span {p i}) := by
  rw [D.numerator,finiteCrossNumerator_local,D.sigma_value,D.lift_residue]

end

open scoped BigOperators Classical ContDiff MatrixGroups Matrix

open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss CompletedDyadic
open CubicKubota CubicJacobiGlobal ShortDraftCusp LocalReflectionBrackets FiniteGaussPhase
namespace PrincipalStratumArithmetic
variable {ι:Type*} [Fintype ι] {p:ι→ActualEisensteinCubic.O} {N a0 c0:ActualEisensteinCubic.O}

noncomputable def datum (D:PrincipalStratumArithmetic p N a0 c0)
    (hp:∀i,p i≠0) (hc0:c0≠0) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) : SourceCuspDatum :=
  principalCuspDatum (D.gamma v) (by
    rw [D.denominator];exact mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr (fun i _=> hp i)))

lemma datum_point (D:PrincipalStratumArithmetic p N a0 c0)
    (hp:∀i,p i≠0) (hc0:c0≠0) (v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ) :
    (D.datum hp hc0 v).point=eisEmbedding a0/eisEmbedding c0+
      eisLam^2*∑i,eisEmbedding (D.lift v i)/eisEmbedding (p i) := by
  rw [SourceCuspDatum.point,datum,principalCuspDatum_matrix,
    integralComplexMatrix_apply,integralComplexMatrix_apply,D.numerator,D.denominator]
  simpa only [ramifiedEmbedding_traceLambda] using
    ShortDraftCRT.finiteCrossNumerator_fraction a0 c0 ramifiedTraceLambda p (D.lift v) hc0 hp

noncomputable def smoothedValue (D:PrincipalStratumArithmetic p N a0 c0)
    [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0) (hc0:c0≠0)
    (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ) (W:ℝ→ℂ) (X:ℝ) : ℂ := by
  letI (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  exact ∑v:∀i,(ActualEisensteinCubic.O⧸Ideal.span {p i})ˣ,
    (∏i,finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i))
      (fun t=>(actualSextic (Ideal.span {p i}) (hg i)^j i) t) (v i))*
    (D.datum hp hc0 v).smoothedKernel W X

noncomputable def reflectedValue (D:PrincipalStratumArithmetic p N a0 c0)
    [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0) (hc0:c0≠0)
    (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ) (W:ℝ→ℂ) (X:ℝ) : ℂ := by
  letI (i:ι):Field (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Ideal.Quotient.field _
  letI (i:ι):Fintype (ActualEisensteinCubic.O⧸Ideal.span {p i}):=Fintype.ofFinite _
  let c:=c0*∏i,p i
  let Q:ℝ:=‖eisEmbedding c‖^2
  exact fixedRadialCoefficientScalar*∑'t:ThetaFullIndex,
    ((fixedConjugateCuspArray 0 t.1 t.2.1 t.2.2.1.val t.2.2.2.val*
      sourceFrequencyAngle (thetaFullFrequency t))/
      ((ramifiedScale 1 completedRamifiedStep t.2.1*
        Real.sqrt (Ideal.absNorm t.2.2.1.val:ℝ)*(Ideal.absNorm t.2.2.2.val:ℝ):ℝ):ℂ))*
    CubicReflectionKernel.paperKernel (Vstar W)
      (X*sourceCuspRadialLength (thetaFullFrequency t)/(27*Q^2))*
    (-(Q:ℂ)/(eisEmbedding c)^2*
      ((star (eisEmbedding (symbol c0 ((D.gamma (fun _=>1):SL(2,ActualEisensteinCubic.O)) 0 0)))*
        A4BadPhase c0 hc0 ((D.gamma (fun _=>1):SL(2,ActualEisensteinCubic.O)) 1 1) D.U (ramifiedTraceLambda*thetaFullFrequency t))*
      ∏i,(((actualSextic (Ideal.span {p i}) (hg i))⁻¹)^2) (D.sigma i)*
        phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (D.epsilon i)*
        bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i)
          (Ideal.Quotient.mk _ (ramifiedTraceLambda*thetaFullFrequency t))))

theorem smoothed_eq_reflected (D:PrincipalStratumArithmetic p N a0 c0)
    [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0) (hc0:c0≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (hr:lambda^2∣(∏i,p i)-1) (j:ι→ℕ) (hj:∀i,j i<6)
    (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0< lo) (hsupp:Function.support W⊆Set.Icc lo hi)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X) :
    D.smoothedValue hp hc0 hg j W X=D.reflectedValue hp hc0 hg j W X := by
  simpa only [smoothedValue,reflectedValue,datum] using
    principal_stratum_smoothed p hp hcop hg hchar c0 D.U D.w hc0 hr D.bezout
      D.gamma D.denominator D.numerator_fixed D.inverse_fixed D.sigma D.epsilon
      D.frequency_congruence D.epsilon_value j hj W lo hi hlo hsupp hW X hX

end PrincipalStratumArithmetic

theorem exists_constructed_principal_reflection {ι:Type*} [Fintype ι]
    (p:ι→ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=> Ideal.span {p i})))
    (hprimary:∀i,lambda^2∣p i-1)
    (hg:∀i,lambda∉Ideal.span {p i}) (hchar:∀i,ringChar (ActualEisensteinCubic.O⧸Ideal.span {p i})≠2)
    (N a0 c0:ActualEisensteinCubic.O) (hc0:c0≠0) (hc3:(3:ActualEisensteinCubic.O)∣c0)
    (hN:(9:ActualEisensteinCubic.O)*c0∣N) (ha0:lambda^2∣a0-1) (hac:IsCoprime a0 c0)
    (hNp:∀i,IsCoprime N (p i)) :
    ∃D:PrincipalStratumArithmetic p N a0 c0,
      ∀j:ι→ℕ,(∀i,j i<6)→∀(W:ℝ→ℂ)(lo hi:ℝ),0< lo→
        Function.support W⊆Set.Icc lo hi→ ContDiff ℝ ∞ W→∀X:ℝ,0< X→
        D.smoothedValue hp hc0 hg j W X=D.reflectedValue hp hc0 hg j W X := by
  obtain ⟨D⟩:=exists_principalStratumArithmetic p hp hcop hprimary N a0 c0 hc0 hc3 hN ha0 hac hNp
  refine ⟨D,?_⟩
  intro j hj W lo hi hlo hsupp hW X hX
  exact D.smoothed_eq_reflected hp hc0 hcop hg hchar
    (primary_finset_product Finset.univ p (fun i _=> hprimary i)) j hj W lo hi hlo hsupp hW X hX

end CubicEisenstein

open scoped BigOperators Classical

namespace CanonicalRowCompletion

section
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve UniqueFactorizationMonoid

abbrev BasePrimeIndex (I Q:Ideal ActualEisensteinCubic.O) := {P:PrimeIndex I // Q≤ P.val}
abbrev FreePrimeIndex (I Q:Ideal ActualEisensteinCubic.O) := {P:PrimeIndex I // ¬Q≤ P.val}

def basePrimeRow (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) : ActualEisensteinCubic.O→*ℂ where
  toFun n:=∏P:BasePrimeIndex I Q,
    (actualSextic P.val.val ((supported_factors_good I hI P.val.val
      (Multiset.mem_toFinset.mp P.val.property)).2.1)^((normalizedFactors I).count P.val.val % 6))
        (Ideal.Quotient.mk P.val.val n)
  map_one' := by simp only [map_one,Finset.prod_const_one]
  map_mul' x y := by simp only [map_mul,Finset.prod_mul_distrib]

def freePrimeRow (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) : ActualEisensteinCubic.O→*ℂ where
  toFun n:=∏P:FreePrimeIndex I Q,
    (actualSextic P.val.val ((supported_factors_good I hI P.val.val
      (Multiset.mem_toFinset.mp P.val.property)).2.1)^((normalizedFactors I).count P.val.val % 6))
        (Ideal.Quotient.mk P.val.val n)
  map_one' := by simp only [map_one,Finset.prod_const_one]
  map_mul' x y := by simp only [map_mul,Finset.prod_mul_distrib]

lemma basePrimeRow_norm (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) (n:ActualEisensteinCubic.O) :
    ‖basePrimeRow I hI Q n‖≤1 := by
  change ‖∏P:BasePrimeIndex I Q,_‖≤1
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro P hP;exact norm_nonneg _
  · intro P hP;exact FiniteRayExpansion.norm_char_le_one _ _

lemma freePrimeRow_norm (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) (n:ActualEisensteinCubic.O) :
    ‖freePrimeRow I hI Q n‖≤1 := by
  change ‖∏P:FreePrimeIndex I Q,_‖≤1
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro P hP;exact norm_nonneg _
  · intro P hP;exact FiniteRayExpansion.norm_char_le_one _ _

lemma basePrimeRow_periodic (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) :
    CanonicalCoefficientClass.FactorsModulo Q (basePrimeRow I hI Q) := by
  intro x y hxy
  change (∏P:BasePrimeIndex I Q,_)=∏P:BasePrimeIndex I Q,_
  apply Finset.prod_congr rfl
  intro P hP
  have he:Ideal.Quotient.mk P.val.val x=Ideal.Quotient.mk P.val.val y:=
    Ideal.Quotient.eq.mpr (P.property hxy)
  rw [he]

lemma idealRowHom_fixed_conductor_split (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) (n:ActualEisensteinCubic.O) :
    idealRowHom n I=basePrimeRow I hI Q n*freePrimeRow I hI Q n := by
  rw [idealRowHom_eq_prime_count_product I hI n]
  exact (Fintype.prod_subtype_mul_prod_subtype (fun P:PrimeIndex I=> Q≤ P.val)
    (fun P:PrimeIndex I=>(actualSextic P.val ((supported_factors_good I hI P.val
      (Multiset.mem_toFinset.mp P.property)).2.1)^((normalizedFactors I).count P.val % 6))
      (Ideal.Quotient.mk P.val n))).symm

lemma freePrimeIndex_pairwise_coprime (I Q:Ideal ActualEisensteinCubic.O) :
    Pairwise (Function.onFun IsCoprime (fun P:FreePrimeIndex I Q=> P.val.val)) := by
  intro P R hPR
  exact Ideal.isCoprime_of_isMaximal (fun he=> hPR (Subtype.ext (Subtype.ext he)))

lemma freePrimeIndex_coprime (I Q:Ideal ActualEisensteinCubic.O) (P:FreePrimeIndex I Q) :
    IsCoprime Q P.val.val := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra ht
  have he:P.val.val=Q⊔P.val.val:=
    (show P.val.val.IsMaximal from inferInstance).eq_of_le ht le_sup_right
  exact P.property (le_sup_left.trans he.symm.le)

lemma freePrimeProduct_coprime (I Q:Ideal ActualEisensteinCubic.O) :
    IsCoprime Q (∏P:FreePrimeIndex I Q,P.val.val) :=
  IsCoprime.prod_right (fun P _=> freePrimeIndex_coprime I Q P)

lemma freePrimeRow_eq_principalSexticRow (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) (n:ActualEisensteinCubic.O) :
    freePrimeRow I hI Q n=
      principalSexticRow (fun P:FreePrimeIndex I Q=> P.val.val) (freePrimeIndex_pairwise_coprime I Q)
        (fun P=>(supported_factors_good I hI P.val.val (Multiset.mem_toFinset.mp P.val.property)).2.1)
        (fun P=>(normalizedFactors I).count P.val.val % 6)
        (finitePrimeModulus (fun P:FreePrimeIndex I Q=> P.val.val))
        (span_finitePrimeModulus _) (Ideal.Quotient.mk _ n) := by
  rw [principalSexticRow_mk]
  rfl

theorem fixed_conductor_absorb_shared_primes (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O)
    (φ:ActualEisensteinCubic.O→*ℂ) (hφ:CanonicalCoefficientClass.FactorsModulo Q φ) (hφn:∀n,‖φ n‖≤1) :
    CanonicalCoefficientClass.FactorsModulo Q (φ*basePrimeRow I hI Q) ∧
    (∀n,‖(φ*basePrimeRow I hI Q) n‖≤1) ∧
    IsCoprime Q (∏P:FreePrimeIndex I Q,P.val.val) ∧
    (∀n,φ n*idealRowHom n I=(φ*basePrimeRow I hI Q) n*freePrimeRow I hI Q n) := by
  refine ⟨?_,?_,freePrimeProduct_coprime I Q,?_⟩
  · intro x y hxy
    change φ x*basePrimeRow I hI Q x=φ y*basePrimeRow I hI Q y
    rw [hφ x y hxy,basePrimeRow_periodic I hI Q x y hxy]
  · intro n
    change ‖φ n*basePrimeRow I hI Q n‖≤1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφn n)).trans (basePrimeRow_norm I hI Q n)
  · intro n
    rw [idealRowHom_fixed_conductor_split I hI Q n]
    exact (mul_assoc _ _ _).symm

end
section

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve

lemma freePrimeRow_periodic (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O) :
    CanonicalCoefficientClass.FactorsModulo (∏P:FreePrimeIndex I Q,P.val.val) (freePrimeRow I hI Q) := by
  intro x y hxy
  change (∏P:FreePrimeIndex I Q,_)=∏P:FreePrimeIndex I Q,_
  apply Finset.prod_congr rfl
  intro P hP
  have hm:x-y∈P.val.val:=
    (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ P))) hxy
  rw [Ideal.Quotient.eq.mpr hm]

lemma fixedFreeRow_periodic (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O)
    (φ:ActualEisensteinCubic.O→*ℂ) (hφ:CanonicalCoefficientClass.FactorsModulo Q φ) :
    CanonicalCoefficientClass.FactorsModulo (Q*(∏P:FreePrimeIndex I Q,P.val.val))
      (φ*freePrimeRow I hI Q) := by
  intro x y hxy
  change φ x*freePrimeRow I hI Q x=φ y*freePrimeRow I hI Q y
  rw [hφ x y (Ideal.mul_le_left hxy),freePrimeRow_periodic I hI Q x y (Ideal.mul_le_right hxy)]

lemma fixedFreeRow_norm (I:Ideal ActualEisensteinCubic.O) (hI:Supported I) (Q:Ideal ActualEisensteinCubic.O)
    (φ:ActualEisensteinCubic.O→*ℂ) (hφ:∀n,‖φ n‖≤1) (n:ActualEisensteinCubic.O) : ‖(φ*freePrimeRow I hI Q) n‖≤1 := by
  change ‖φ n*freePrimeRow I hI Q n‖≤1
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ n)).trans (freePrimeRow_norm I hI Q n)

theorem exists_actual_coprime_row (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O)
    (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ) (hΨnorm:∀n,‖Ψ n‖≤1)
    (m f z:ActualEisensteinCubic.O) (hm:m≠0) (hf:f≠0) (hz:z≠0) (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) :
    ∃(I:Ideal ActualEisensteinCubic.O)(hI:Supported I)(φ:ActualEisensteinCubic.O→*ℂ),
      CanonicalCoefficientClass.FactorsModulo (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) φ ∧
      (∀n,‖φ n‖≤1) ∧
      IsCoprime (Q*Ideal.span {(72:ActualEisensteinCubic.O)})
        (∏P:FreePrimeIndex I (Q*Ideal.span {(72:ActualEisensteinCubic.O)}),P.val.val) ∧
      (∀n,lambda^2∣n-1 → rowTwist Ψ m f z n=φ n*freePrimeRow I hI (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) n) := by
  obtain ⟨I,hI,φ,hφ,hφn,hrow⟩:=exists_fixed_twist_principal_row Ψ Q hΨ hΨnorm m f z hm hf hz hmLam hm2
  obtain ⟨hperiod,hnorm,hcop,hprod⟩:=fixed_conductor_absorb_shared_primes I hI _ φ hφ hφn
  refine ⟨I,hI,φ*basePrimeRow I hI _,hperiod,hnorm,hcop,?_⟩
  intro n hpn
  rw [hrow n hpn,←idealRowHom_eq_principalSexticRow I hI n,hprod n]

theorem exists_actual_coprime_completed_row (Ψ:ActualEisensteinCubic.O→*ℂ) (Q:Ideal ActualEisensteinCubic.O)
    (hQ:Q≠0) (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ) (hΨnorm:∀n,‖Ψ n‖≤1)
    (m f z:ActualEisensteinCubic.O) (hm:m≠0) (hf:f≠0) (hz:z≠0) (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m) :
    ∃(I:Ideal ActualEisensteinCubic.O)(hI:Supported I)(φ:ActualEisensteinCubic.O→*ℂ),
      CanonicalCoefficientClass.FactorsModulo (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) φ ∧
      (∀n,‖φ n‖≤1) ∧
      IsCoprime (Q*Ideal.span {(72:ActualEisensteinCubic.O)})
        (∏P:FreePrimeIndex I (Q*Ideal.span {(72:ActualEisensteinCubic.O)}),P.val.val) ∧
      (Q*Ideal.span {(72:ActualEisensteinCubic.O)}*(∏P:FreePrimeIndex I (Q*Ideal.span {(72:ActualEisensteinCubic.O)}),P.val.val))≠0 ∧
      CanonicalCoefficientClass.FactorsModulo
        (Q*Ideal.span {(72:ActualEisensteinCubic.O)}*(∏P:FreePrimeIndex I (Q*Ideal.span {(72:ActualEisensteinCubic.O)}),P.val.val))
        (φ*freePrimeRow I hI (Q*Ideal.span {(72:ActualEisensteinCubic.O)})) ∧
      (∀n,‖(φ*freePrimeRow I hI (Q*Ideal.span {(72:ActualEisensteinCubic.O)})) n‖≤1) ∧
      (∀W X,completedT (rowTwist Ψ m f z) W X=
        completedT (φ*freePrimeRow I hI (Q*Ideal.span {(72:ActualEisensteinCubic.O)})) W X) := by
  obtain ⟨I,hI,φ,hφ,hφn,hcop,hrow⟩:=exists_actual_coprime_row Ψ Q hΨ hΨnorm m f z hm hf hz hmLam hm2
  refine ⟨I,hI,φ,hφ,hφn,hcop,?_,fixedFreeRow_periodic I hI _ φ hφ,
    fixedFreeRow_norm I hI _ φ hφn,?_⟩
  · apply mul_ne_zero
    · apply mul_ne_zero hQ
      simp only [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
      norm_num
    · exact finite_prime_product_ne_bot (fun P:FreePrimeIndex I (Q*Ideal.span {(72:ActualEisensteinCubic.O)})=> P.val.val)
  · intro W X
    exact completedT_congr_primary _ _ hrow W X

def fixedQuotientValue (Q:Ideal ActualEisensteinCubic.O) (φ:ActualEisensteinCubic.O→*ℂ) (x:ActualEisensteinCubic.O⧸Q) : ℂ := φ (Quotient.out x)

lemma fixedQuotientValue_mk (Q:Ideal ActualEisensteinCubic.O) (φ:ActualEisensteinCubic.O→*ℂ)
    (hφ:CanonicalCoefficientClass.FactorsModulo Q φ) (n:ActualEisensteinCubic.O) :
    fixedQuotientValue Q φ (Ideal.Quotient.mk Q n)=φ n :=
  hφ _ _ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))

lemma fixedQuotientValue_norm (Q:Ideal ActualEisensteinCubic.O) (φ:ActualEisensteinCubic.O→*ℂ) (hφ:∀n,‖φ n‖≤1) (x:ActualEisensteinCubic.O⧸Q) :
    ‖fixedQuotientValue Q φ x‖≤1 := hφ _

end

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve UniqueFactorizationMonoid
open ConcretePrimeRowBridge

def goodMaskMovingIdeal (g r:ActualEisensteinCubic.O) : Ideal ActualEisensteinCubic.O := (Ideal.span {g})^6*Ideal.span {r}

lemma goodMaskMovingIdeal_supported (g r:ActualEisensteinCubic.O)
    (hg:Supported (Ideal.span {g})) (hr:Supported (Ideal.span {r})) :
    Supported (goodMaskMovingIdeal g r) := by
  exact (supported_mul_iff _ _).mpr ⟨supported_pow hg 6,hr⟩

lemma good_odd_prime_two_not_mem (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal]
    (hodd:ringChar (ActualEisensteinCubic.O⧸P)≠2) : (2:ActualEisensteinCubic.O)∉P := by
  intro ht
  have he:=maximal_ideal_eq_span_of_mem P inferInstance (2:ActualEisensteinCubic.O) twoIdeal_maximal ht
  exact hodd (he ▸ twoIdeal_characteristic)

lemma count_span_eq_zero_of_not_mem (P:Ideal ActualEisensteinCubic.O) (x:ActualEisensteinCubic.O) (hx:x∉P) :
    (normalizedFactors (Ideal.span {x})).count P=0 := by
  apply Multiset.count_eq_zero.mpr
  intro hm
  have h0:(Ideal.span {x}:Ideal ActualEisensteinCubic.O)≠0:=by
    apply Ideal.span_singleton_eq_bot.not.mpr
    intro he
    exact hx (he ▸ P.zero_mem)
  exact hx (Ideal.dvd_span_singleton.mp
    ((UniqueFactorizationMonoid.mem_normalizedFactors_iff h0).mp hm).2)

lemma good_factor_count (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal]
    (hgood:lambda∉P) (hodd:ringChar (ActualEisensteinCubic.O⧸P)≠2)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r})) :
    (normalizedFactors (Ideal.span {u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r})).count P=
      (normalizedFactors (Ideal.span {r})).count P := by
  have hl:(Ideal.span {lambda}:Ideal ActualEisensteinCubic.O)≠0:=
    Ideal.span_singleton_eq_bot.not.mpr PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero
  have ht:(Ideal.span {(2:ActualEisensteinCubic.O)}:Ideal ActualEisensteinCubic.O)≠0:=Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  have hcl:=count_span_eq_zero_of_not_mem P lambda hgood
  have hct:=count_span_eq_zero_of_not_mem P 2 (good_odd_prime_two_not_mem P hodd)
  rw [show u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r=u.val*(lambda^a*(2:ActualEisensteinCubic.O)^b*r) by ring,
    Ideal.span_singleton_mul_left_unit u.isUnit,
    ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
    ←Ideal.span_singleton_pow,←Ideal.span_singleton_pow,
    normalizedFactors_mul (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ ht)) hr.1,
    normalizedFactors_mul (pow_ne_zero _ hl) (pow_ne_zero _ ht)]
  simp only [Multiset.count_add,normalizedFactors_pow,Multiset.count_nsmul,hcl,hct,mul_zero,zero_add]

theorem goodMaskMovingIdeal_count (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:F≠0)
    (m f z:ActualEisensteinCubic.O) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hgood:lambda∉P) (hodd:ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    (normalizedFactors (goodMaskMovingIdeal g r)).count P=
      6*(normalizedFactors (Ideal.span {m})).count P+
        4*(normalizedFactors F).count P+(normalizedFactors I).count P := by
  have hmc:(normalizedFactors (Ideal.span {m})).count P=(normalizedFactors (Ideal.span {g})).count P:=by
    rw [hm]
    exact good_factor_count P hgood hodd um am bm g hg
  have hrc:(normalizedFactors (Ideal.span {r})).count P=
      4*(normalizedFactors F).count P+(normalizedFactors I).count P:=by
    have hh:=good_factor_count P hgood hodd u a b r hr
    rw [←hx,←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow,hf,hz,
      normalizedFactors_mul (pow_ne_zero 4 hF) hI] at hh
    simpa only [Multiset.count_add,normalizedFactors_pow,Multiset.count_nsmul] using hh.symm
  rw [goodMaskMovingIdeal,normalizedFactors_mul (pow_ne_zero 6 hg.1) hr.1]
  simp only [Multiset.count_add,normalizedFactors_pow,Multiset.count_nsmul,←hmc,hrc]
  omega

lemma squarefree_prime_count_indicator (F P:Ideal ActualEisensteinCubic.O) (hF:Squarefree F) (hP:Prime P) :
    (normalizedFactors F).count P=if P∣F then 1 else 0 := by
  have hle:=Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hF.ne_zero).mp hF) P
  by_cases hPF:P∣F
  · rw [ite_eq_left hPF]
    have hp:=Multiset.count_pos.mpr
      ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hF.ne_zero).mpr ⟨hP,hPF⟩)
    omega
  · rw [ite_eq_right hPF]
    apply Multiset.count_eq_zero.mpr
    intro hm
    exact hPF ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hF.ne_zero).mp hm).2

theorem goodMaskMovingIdeal_exponent (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:Squarefree F)
    (m f z:ActualEisensteinCubic.O) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hgood:lambda∉P) (hodd:ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    (normalizedFactors (goodMaskMovingIdeal g r)).count P % 6=completedLocalExponent I F P := by
  rw [goodMaskMovingIdeal_count I F hI hF.ne_zero m f z hf hz um am bm g hg hm u a b r hr hx P hgood hodd,
    squarefree_prime_count_indicator F P hF (Ideal.prime_of_isPrime (NeZero.ne P) inferInstance)]
  unfold completedLocalExponent
  omega

theorem goodMaskMovingIdeal_generator_exponent (I F:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hF:Squarefree F)
    (m:ActualEisensteinCubic.O) (v:ActualEisensteinCubic.Oˣ)
    (um:ActualEisensteinCubic.Oˣ) (am bm:ℕ) (g:ActualEisensteinCubic.O) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:ActualEisensteinCubic.O)^bm*g)
    (u:ActualEisensteinCubic.Oˣ) (a b:ℕ) (r:ActualEisensteinCubic.O) (hr:Supported (Ideal.span {r}))
    (hx:(idealGenerator F)^4*(v.val*idealGenerator I)=u.val*lambda^a*(2:ActualEisensteinCubic.O)^b*r)
    (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hgood:lambda∉P) (hodd:ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    (normalizedFactors (goodMaskMovingIdeal g r)).count P % 6=completedLocalExponent I F P := by
  exact goodMaskMovingIdeal_exponent I F hI hF m (idealGenerator F) (v.val*idealGenerator I)
    (span_idealGenerator F) (by rw [Ideal.span_singleton_mul_left_unit v.isUnit,span_idealGenerator])
    um am bm g hg hm u a b r hr hx P hgood hodd

end CanonicalRowCompletion

end

end OAI
