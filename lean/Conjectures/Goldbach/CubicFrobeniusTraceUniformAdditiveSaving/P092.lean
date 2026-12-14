import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P091

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   RowCompletion.RowAmplitudes
   GaussSum.ActiveReindexing
   RowCompletion.ReflectedFibers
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
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein
namespace GoodMaskRowData
variable {m f z:ActualEisensteinCubic.O} (D:GoodMaskRowData m f z)
variable (Q:Ideal ActualEisensteinCubic.O) (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (hcQ:(Ideal.span {c}:Ideal ActualEisensteinCubic.O)=Ideal.span {(9:ActualEisensteinCubic.O)}*(Q*Ideal.span {(72:ActualEisensteinCubic.O)}))
    (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (G:FixedFourierGeometry c h)
    (A:Finset (FreePrimeIndex D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)})))

abbrev activeStratum :=
  freePrimaryControlledStratum D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) D.movingSupported c hcQ h G A

def sourceRowScalar (Ψ:ActualEisensteinCubic.O→*ℂ) (u:ActualEisensteinCubic.Oˣ) (n:ℕ) : ℂ := by
  letI : ∀P:A,(Ideal.span {(freePrimaryPrime D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    fun P=> freePrimaryPrime_maximal D.movingIdeal _ D.movingSupported P.val
  exact fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h*
    G.shape.stratumShapeFactor (G.c0*∏P:A,freePrimaryPrime D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)*
    (D.activeStratum Q c hcQ h G A).modelRowPhase G.shape
      (fun P=> freePrimaryPrime_ne_zero D.movingIdeal _ D.movingSupported P.val)
      (fun P=> freePrimaryPrime_good D.movingIdeal _ D.movingSupported P.val)
      (fun P=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val.val % 6) u n

lemma sourceRowScalar_norm (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1) (u:ActualEisensteinCubic.Oˣ) (n:ℕ) :
    ‖D.sourceRowScalar Q c hc hcQ h G A Ψ u n‖≤1 := by
  let : ∀P:A,(Ideal.span {(freePrimaryPrime D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    fun P=> freePrimaryPrime_maximal D.movingIdeal _ D.movingSupported P.val
  have hp:(G.c0*∏P:A,freePrimaryPrime D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)≠0:=
    mul_ne_zero G.denominator_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun P _=> freePrimaryPrime_ne_zero D.movingIdeal _ D.movingSupported P.val))
  have hs:=G.shape.stratumShapeFactor_norm _ hp
  have hr:=(D.activeStratum Q c hcQ h G A).modelRowPhase_norm
    (mul_dvd_mul_left 9 G.denominator_dvd)
    (primary_finset_product Finset.univ
      (fun P:A=> freePrimaryPrime D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)
      (fun P _=> freePrimaryPrime_primary D.movingIdeal _ D.movingSupported P.val))
    G.primary G.shape
    (fun P=> freePrimaryPrime_ne_zero D.movingIdeal _ D.movingSupported P.val)
    (fun P=> freePrimaryPrime_good D.movingIdeal _ D.movingSupported P.val)
    (fun P=> freePrimaryPrime_odd D.movingIdeal _ D.movingSupported P.val)
    (fun P=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val.val % 6)
    (fun _=> Nat.mod_lt _ (by decide)) u n
  unfold sourceRowScalar
  rw [norm_mul,norm_mul,hs,hr,mul_one,mul_one]
  exact D.fixedCoefficient_norm Ψ Q hΨ c hc h

def sourceRowResidue : G.PhaseResidue :=
  Ideal.Quotient.mk _ (-((D.activeStratum Q c hcQ h G A).matrix (fun _=>1) 1 1)*
    (D.activeStratum Q c hcQ h G A).U)

def selectedSourceRowScalar (Ψ:ActualEisensteinCubic.O→*ℂ) (u:ActualEisensteinCubic.Oˣ) (n:ℕ)
    (rho:G.PhaseResidue) (k dN dB:Ideal ActualEisensteinCubic.O) : ℂ :=
  if rho=D.sourceRowResidue Q c hcQ h G A then
    D.sourceRowScalar Q c hc hcQ h G A Ψ u n*residualArgumentPhase k 1 dN dB else 0

lemma selectedSourceRowScalar_norm (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1) (u:ActualEisensteinCubic.Oˣ) (n:ℕ)
    (rho:G.PhaseResidue) (k dN dB:Ideal ActualEisensteinCubic.O) :
    ‖D.selectedSourceRowScalar Q c hc hcQ h G A Ψ u n rho k dN dB‖≤1 := by
  unfold selectedSourceRowScalar
  split_ifs
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (D.sourceRowScalar_norm Q c hc hcQ h G A Ψ hΨ u n)).trans (residualArgumentPhase_norm_le_one k 1 dN dB)
  · simp

lemma sum_selectedSourceRowScalar [Fintype G.PhaseResidue]
    (Ψ:ActualEisensteinCubic.O→*ℂ) (u:ActualEisensteinCubic.Oˣ) (n:ℕ) (k dN dB:Ideal ActualEisensteinCubic.O) :
    (∑rho:G.PhaseResidue,D.selectedSourceRowScalar Q c hc hcQ h G A Ψ u n rho k dN dB)=
      D.sourceRowScalar Q c hc hcQ h G A Ψ u n*residualArgumentPhase k 1 dN dB := by
  simp only [selectedSourceRowScalar,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end GoodMaskRowData
end
section

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein
namespace GoodMaskRowData
variable {m f z:ActualEisensteinCubic.O} (D:GoodMaskRowData m f z)

theorem completedT_eq_actualControlledSource
    (Q:Ideal ActualEisensteinCubic.O) (hQ:Q≠0) (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (hcQ:(Ideal.span {c}:Ideal ActualEisensteinCubic.O)=Ideal.span {(9:ActualEisensteinCubic.O)}*(Q*Ideal.span {(72:ActualEisensteinCubic.O)}))
    (G:∀h:ActualEisensteinCubic.O⧸Ideal.span {c},FixedFourierGeometry c h)
    (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:CanonicalCoefficientClass.FactorsModulo Q Ψ) (hΨnorm:∀n,‖Ψ n‖≤1)
    (hmLam:lambda∣m) (hm2:(2:ActualEisensteinCubic.O)∣m)
    (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0< lo) (hsupp:Function.support W⊆Set.Icc lo hi)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X) :
    completedT (rowTwist Ψ m f z) W X=
      actualControlledSource D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)}) D.movingSupported
        c hc hcQ G (D.fixedFactor Ψ Q) W X := by
  rw [D.completedT_eq_fixedFactor Ψ Q hmLam hm2 W X]
  apply fixedFree_completedT_eq_actualControlledSource D.movingIdeal _ D.movingSupported _
    c hc hcQ G (D.fixedFactor Ψ Q) (D.fixedFactor_periodic Ψ Q hΨ)
    (D.fixedFactor_norm Ψ Q hΨnorm) W lo hi hlo hsupp hW X hX
  apply mul_ne_zero hQ
  apply Ideal.span_singleton_eq_bot.not.mpr
  norm_num

end GoodMaskRowData
end

variable {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ]

def residualActivePrimes (e:α⊕β ≃ γ) : Finset γ :=
  Finset.univ.image (fun a:α=> e (Sum.inl a))

omit [Fintype β] [Fintype γ] in
lemma residualActivePrimes_not_inr (e:α⊕β ≃ γ) (b:β) :
    e (Sum.inr b)∉residualActivePrimes e := by
  intro h
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
  cases e.injective ha

def nonresidualComplementMap (e:α⊕β ≃ γ) : β → {g:γ // g∉residualActivePrimes e} :=
  fun b=>⟨e (Sum.inr b),residualActivePrimes_not_inr e b⟩

omit [Fintype β] [Fintype γ] in
lemma nonresidualComplementMap_bijective (e:α⊕β ≃ γ) :
    Function.Bijective (nonresidualComplementMap e) := by
  constructor
  · intro a b hab
    exact Sum.inr.inj (e.injective (congrArg Subtype.val hab))
  · intro g
    obtain ⟨x,hx⟩:=e.surjective g.val
    cases x with
    | inl a=>
      exact (g.property (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,hx⟩)).elim
    | inr b=> exact ⟨b,Subtype.ext hx⟩

noncomputable def nonresidualComplementEquiv (e:α⊕β ≃ γ) :
    β ≃ {g:γ // g∉residualActivePrimes e} :=
  Equiv.ofBijective (nonresidualComplementMap e) (nonresidualComplementMap_bijective e)

omit [Fintype β] [Fintype γ] in
lemma nonresidualComplementEquiv_val (e:α⊕β ≃ γ) (b:β) :
    (nonresidualComplementEquiv e b).val=e (Sum.inr b) := rfl

omit [Fintype β] [Fintype γ] in
lemma complementActive_image (e:α⊕β ≃ γ) (B:Finset β) :
    (B.map (nonresidualComplementEquiv e).toEmbedding).image Subtype.val=
      B.image (fun b=> e (Sum.inr b)) := by
  simp only [Finset.map_eq_image,Finset.image_image,Function.comp_def,
    Equiv.toEmbedding_apply,nonresidualComplementEquiv_val]

lemma inactive_product_nonresidual (e:α⊕β ≃ γ) (z:γ → ℂ) (B:Finset β) :
    (∏g∈(Finset.univ:Finset {g:γ // g∉residualActivePrimes e})\
      B.map (nonresidualComplementEquiv e).toEmbedding,z g.val)=
      ∏b∈(Finset.univ:Finset β)\B,z (e (Sum.inr b)) := by
  symm
  apply Finset.prod_equiv (nonresidualComplementEquiv e)
  · intro b
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
  · intro b hb
    rfl

theorem inactive_weight_nonresidual_subsets (e:α⊕β ≃ γ) (z:γ → ℂ)
    (hz:∀a:α,z (e (Sum.inl a))=0) (F:Finset γ → ℂ) :
    (∑A:Finset γ,(∏g∈(Finset.univ:Finset γ)\A,z g)*F A)=
      ∑B:Finset β,(∏b∈(Finset.univ:Finset β)\B,z (e (Sum.inr b)))*
        F (residualActivePrimes e∪B.image (fun b=> e (Sum.inr b))) := by
  have hres:∀g∈residualActivePrimes e,z g=0:=by
    intro g hg
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hg
    exact hz a
  rw [CompletedGauss.inactive_weight_optional_active (residualActivePrimes e) z hres F]
  symm
  apply Fintype.sum_equiv (nonresidualComplementEquiv e).finsetCongr
  intro B
  change _=(∏g∈(Finset.univ:Finset {g:γ // g∉residualActivePrimes e})\
    B.map (nonresidualComplementEquiv e).toEmbedding,z g.val)*
    F (residualActivePrimes e∪(B.map (nonresidualComplementEquiv e).toEmbedding).image Subtype.val)
  rw [inactive_product_nonresidual,complementActive_image]

end CanonicalRowCompletion

open scoped BigOperators Classical ContDiff

namespace CompletedGauss
open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve CompletedDyadic LocalReflectionBrackets

lemma active_product_residual_equiv {ι β:Type*} [Fintype ι] [Fintype β]
    (I Q:Ideal ActualEisensteinCubic.O) (P:ι→Ideal ActualEisensteinCubic.O) (R:β→Ideal ActualEisensteinCubic.O)
    (E:PrimeIndex (rowResidualPart I Q)⊕β≃ι)
    (hres:∀r,P (E (Sum.inl r))=r.val) (hnonres:∀r,P (E (Sum.inr r))=R r) :
    (∏i,P i)=rowResidualPart I Q*∏i,R i := by
  rw [←E.prod_comp,Fintype.prod_sum_type]
  simp only [hres,hnonres]
  congr 1
  change (∏r:primeSupport (rowResidualPart I Q),r.val)=rowResidualPart I Q
  exact (Finset.prod_coe_sort (primeSupport (rowResidualPart I Q))
      (fun r : Ideal ActualEisensteinCubic.O => r)).trans
    (IdealMobiusDivisorSum.squarefree_support_product_self (rowResidualPart_squarefree I Q))

lemma actual_bracket_ideal_congr (P Q:Ideal ActualEisensteinCubic.O) [P.IsMaximal] [Q.IsMaximal]
    (hP:lambda∉P) (hQ:lambda∉Q) (hPQ:P=Q) (j:ℕ) (z:ActualEisensteinCubic.O) :
    bracket (actualSextic P hP) j (Ideal.Quotient.mk P z)=
      bracket (actualSextic Q hQ) j (Ideal.Quotient.mk Q z) := by
  subst Q
  rfl

theorem residual_equiv_coefficient {ι β:Type*} [Fintype ι] [Fintype β]
    (I F Q:Ideal ActualEisensteinCubic.O) (hFQ:F∣Q) (hbad:∀P∈fixedBadPrimes,P∣Q)
    (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal] (hg:∀i,lambda∉P i)
    (R:β→Ideal ActualEisensteinCubic.O) [∀i,(R i).IsMaximal] (hR:∀i,lambda∉R i)
    (E:PrimeIndex (rowResidualPart I Q)⊕β≃ι)
    (hres:∀r,P (E (Sum.inl r))=r.val) (hnonres:∀r,P (E (Sum.inr r))=R r)
    (j:ι→ℕ) (hjres:∀r,j (E (Sum.inl r))=1)
    (hjnonres:∀r,j (E (Sum.inr r))=completedLocalExponent I F (R r))
    (e:β→Fin 3) (ρ q:ℝ) (η:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (σ:ℕ→ℂ)
    (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) :
    let A:=reflectionExtractedDivisor R (fun r=> completedLocalExponent I F (R r)) e 1
    let B:=reflectionExtractedDivisor R (fun r=> completedLocalExponent I F (R r)) e 2
    unextractedCuspCoefficient P hg j (residualLabelVia E e) ρ q η σ m (A*n) (B*b)=
      4*canonicalRawBranchCoefficient R hR (fun r=> completedLocalExponent I F (R r)) e ρ q
        (fun l a c=>η l (A*a) (B*c))
        (fun l=>σ l*residualArgumentPhase (rowResidualPart I Q) 1 A B)
        (rowResidualPart I Q) m n b := by
  dsimp only
  rw [unextractedCuspCoefficient,reflectedBranch_drop_residual_equiv E P hg j hjres]
  have hchar (r:PrimeIndex (rowResidualPart I Q)) (z:ActualEisensteinCubic.O) :
      bracket (actualSextic (P (E (Sum.inl r))) (hg (E (Sum.inl r)))) 1 (Ideal.Quotient.mk _ z)=
      bracket (actualSextic r.val (admissiblePrimeGood _ (rowResidualPart_admissible I Q hbad) r))
        (completedLocalExponent I F r.val) (Ideal.Quotient.mk _ z) := by
    rw [completedLocalExponent_residual I F Q hFQ]
    exact actual_bracket_ideal_congr _ _ _ _ (hres r) 1 z
  have hnbranch (a b:ActualEisensteinCubic.O):
      reflectedBranch (fun r=> P (E (Sum.inr r))) (fun r=> hg (E (Sum.inr r)))
        (fun r=> j (E (Sum.inr r))) e a b=
      reflectedBranch R hR (fun r=> completedLocalExponent I F (R r)) e a b := by
    unfold reflectedBranch
    apply Finset.prod_congr rfl
    intro r hr
    change reflectedLocalPiece (P (E (Sum.inr r))) _ (j (E (Sum.inr r))) (e r) a b=_
    simp only [hnonres r,hjnonres r]
  simp_rw [hchar]
  rw [hnbranch]
  have ht:=residual_coefficient_eq_canonical_argument I F Q hFQ hbad R hR
    (fun r=> completedLocalExponent I F (R r)) e ρ q (fun _=>1) η σ m n b
  simp only [one_mul] at ht
  convert ht using 1 ; ring

end CompletedGauss

namespace CubicEisenstein
open ActualEisensteinCubic CompletedGauss CompletedDyadic CanonicalQuadraticSieve
namespace FixedFourierGeometry
variable {c:ActualEisensteinCubic.O} {h:ActualEisensteinCubic.O⧸Ideal.span {c}} (G:FixedFourierGeometry c h)
variable {ι:Type*} [Fintype ι] {p:ι→ActualEisensteinCubic.O} {N:ActualEisensteinCubic.O}

theorem stratumBranchTerm_tsum_eq_rawValue
    (D:ControlledStratumArithmetic p N G.a0 G.c0 G.mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ)
    {I F Q:Ideal ActualEisensteinCubic.O} {levelBound K:ℝ} (d:ReflectedBranchData levelBound K I F Q)
    (hFQ:F∣Q) (hbad:∀P∈fixedBadPrimes,P∣Q) (hK:0< completedResidualScale K I Q)
    (k:idealRange (completedResidualScale K I Q)) (hk:k.val=rowResidualPart I Q)
    (E:PrimeIndex (rowResidualPart I Q)⊕d.primes≃ι)
    (hres:∀r,Ideal.span {p (E (Sum.inl r))}=r.val)
    (hnonres:∀r,Ideal.span {p (E (Sum.inr r))}=r.val)
    (hjres:∀r,j (E (Sum.inl r))=1)
    (hjnonres:∀r,j (E (Sum.inr r))=completedLocalExponent I F r.val)
    (hlevel:d.levelScale=G.levelScale) (u:ActualEisensteinCubic.Oˣ) (W:ℝ→ℂ) (X:ℝ) :
    letI : ∀r:d.primes,r.val.IsMaximal:=d.maximal
    let A:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
      (fun r=> completedLocalExponent I F r.val) d.label 1
    let B:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
      (fun r=> completedLocalExponent I F r.val) d.label 2
    let hA:=reflectionExtractedDivisor_ne_zero (fun r:d.primes=> r.val) (fun _r=> NeZero.ne _)
      (fun r=> completedLocalExponent I F r.val) d.label 1
    let hB:=reflectionExtractedDivisor_ne_zero (fun r:d.primes=> r.val) (fun _r=> NeZero.ne _)
      (fun r=> completedLocalExponent I F r.val) d.label 2
    (∑'x:ℕ×NonzeroDualIdeal×NonzeroDualIdeal,
      G.stratumBranchTerm D hp hg j u (residualLabelVia E d.label) W X (nonzeroDualDilation A B hA hB x))=
      4*d.rawValue
        (fun m n b=> G.array (Ideal.Quotient.mk _ (-(D.matrix (fun _=>1) 1 1)*D.U)) u m (A*n) (B*b))
        (fun m k'=> D.modelRowPhase G.shape hp hg j u m*residualArgumentPhase k'.val 1 A B)
        W X 1 completedRamifiedStep k := by
  let : ∀r:d.primes,r.val.IsMaximal:=d.maximal
  dsimp only
  let A:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
    (fun r=> completedLocalExponent I F r.val) d.label 1
  let B:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
    (fun r=> completedLocalExponent I F r.val) d.label 2
  let η:=G.array (Ideal.Quotient.mk _ (-(D.matrix (fun _=>1) 1 1)*D.U)) u
  let σ:=D.modelRowPhase G.shape hp hg j u
  have hfull:Ideal.span {∏i,p i}=k.val*∏r:d.primes,r.val := by
    rw [FiniteGaussPhase.span_finset_prod,hk]
    exact active_product_residual_equiv I Q (fun i=> Ideal.span {p i})
      (fun r:d.primes=> r.val) E hres hnonres
  have hk0:k.val≠0:=(mem_idealRange.mp k.property).1.1
  unfold ReflectedBranchData.rawValue
  rw [←tsum_mul_left]
  apply tsum_congr
  intro x
  have hcoef:=residual_equiv_coefficient I F Q hFQ hbad (fun i=> Ideal.span {p i}) hg
    (fun r:d.primes=> r.val) d.good E hres hnonres j hjres hjnonres d.label
    1 completedRamifiedStep η σ x.1 x.2.1.val x.2.2.val
  have harg:
      (X/(G.levelScale*(Ideal.absNorm (Ideal.span {∏i,p i}):ℝ)^2))*
        (1*completedRamifiedStep^x.1)^3*(Ideal.absNorm (A*x.2.1.val):ℝ)*
        (Ideal.absNorm (B*x.2.2.val):ℝ)^3=
      ((completedBranchScale K (X/d.levelScale) I F Q (fun r:d.primes=> r.val) d.label)⁻¹*
        (completedResidualScale K I Q/(Ideal.absNorm k.val:ℝ))^2)*
        (1*completedRamifiedStep^x.1)^3*(Ideal.absNorm x.2.1.val:ℝ)*
        (Ideal.absNorm x.2.2.val:ℝ)^3 := by
    rw [hlevel,completedBranchScale_raw_argument K X G.levelScale (1*completedRamifiedStep^x.1)
      I F Q (fun r:d.primes=> r.val) d.label k.val x.2.1.val x.2.2.val hK G.levelScale_pos hk0]
    rw [hfull]
    simp only [map_mul,Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  dsimp only [stratumBranchTerm,nonzeroDualDilation,rawDualKernelTerm]
  change unextractedCuspCoefficient (fun i=> Ideal.span {p i}) hg j (residualLabelVia E d.label)
      1 completedRamifiedStep η σ x.1 (A*x.2.1.val) (B*x.2.2.val)*_=_
  rw [hcoef,harg,hk]
  exact mul_assoc _ _ _

end FixedFourierGeometry
end CubicEisenstein

open scoped Classical BigOperators ContDiff

namespace CanonicalRowCompletion
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CanonicalCoefficientClass
open ConcretePrimeRowBridge SecondPassArithmetic

def HasFixedShellModels (S:Finset (Ideal ActualEisensteinCubic.O)) (base:ActualEisensteinCubic.O→*ℂ)
    (rays:ℕ) (scale:ℂ) (ρ q level:ℝ) : Prop :=
  ∀ Ψ:ActualEisensteinCubic.O→*ℂ,IsBaseRayTwist base Ψ→∀m:ActualEisensteinCubic.O,m≠0→
    ∀ F:ℝ,∀f:idealRange F,∀u:ActualEisensteinCubic.Oˣ,∀ W:ℝ→ℂ,∀a b:ℝ,
      0< a→Function.support W⊆Set.Icc a b→ ContDiff ℝ ∞ W→
      ∀K X:ℝ,0< K→0< X→∀rows:Finset (Ideal ActualEisensteinCubic.O),
        (∀I∈rows,I≠0 ∧ K/2≤(Ideal.absNorm I:ℝ) ∧ (Ideal.absNorm I:ℝ)≤ K)→
        HasExactCompletedModels rays rows K X ρ q level f.val
          (Ideal.span {m*excludedGenerator S}*f.val) W
          (CompletedUnitRows.unitRowFamily Ψ (m*excludedGenerator S) u f) scale

lemma normTwistedSource_contDiff (W:ℝ→ℂ) (a b:ℝ) (ha:0< a)
    (hs:Function.support W⊆Set.Icc a b) (hW:ContDiff ℝ ∞ W) (t:ℝ) :
    ContDiff ℝ ∞ (CompletedHeight.normTwistedSource W t) := by
  have he:(CompletedHeight.uniformTwistedSchwartz W a b ha hs hW t:ℝ→ℂ)=
      CompletedHeight.normTwistedSource W t:=by
    funext x
    exact CompletedHeight.uniformTwistedSchwartz_apply W a b ha hs hW t x
  rw [←he]
  exact (CompletedHeight.uniformTwistedSchwartz W a b ha hs hW t).smooth ⊤

theorem hasCanonicalThetaModels_of_fixed_shell_models
    (S:Finset (Ideal ActualEisensteinCubic.O)) (base:ActualEisensteinCubic.O→*ℂ) (rays:ℕ) (scale:ℂ) (ρ q level:ℝ)
    (hmodels:HasFixedShellModels S base rays scale ρ q level) :
    HasCanonicalThetaModels S base ρ q level := by
  intro A hA W hs hW κ hκ
  refine ⟨(rays:ℝ)^2*‖scale‖^2,by positivity,?_⟩
  intro Z K X F θ hZ hK hX hF hFZ Ψ hΨ m hm
  dsimp only
  intro hmargin
  refine ⟨rays,scale,?_,?_⟩
  · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hZ hκ.le)
  · intro u f H hH
    have hH0:H≠0:=((mem_shortCubeRange _ H).mp hH).1
    have hHN:(0:ℝ)<(Ideal.absNorm H:ℝ):=by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hH0)
    have hXH:0< X/(Ideal.absNorm H:ℝ)^3:=by positivity
    have hsTw:Function.support (CompletedHeight.normTwistedSource W θ)⊆
        Set.Icc (Real.exp (-A)) (Real.exp A):=
      (CompletedHeight.normTwistedSource_support W θ).trans hs
    have hTw:=normTwistedSource_contDiff W (Real.exp (-A)) (Real.exp A)
      (Real.exp_pos _) hs hW θ
    let rows:=((firstFrequencyDisk (2*K)).erase 0).image (fun z:ActualEisensteinCubic.O=> Ideal.span {z})
    have hrows:∀I∈rows,I≠0:=by
      intro I hI
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hI
      exact Ideal.span_singleton_eq_bot.not.mpr (Finset.mem_erase.mp hz).1
    intro j hj
    exact hmodels Ψ hΨ m hm F f u (CompletedHeight.normTwistedSource W θ)
      (Real.exp (-A)) (Real.exp A) (Real.exp_pos _) hsTw hTw
      ((2:ℝ)^j) (X/(Ideal.absNorm H:ℝ)^3) (by positivity) hXH
      (completedRowDyad rows j) (completedRowDyad_bounds rows j hrows)

end CanonicalRowCompletion

open scoped Classical BigOperators

namespace CompletedGauss.ReflectedBranchData
open ActualEisensteinCubic CanonicalQuadraticSieve CompletedDyadic
variable {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
variable (d:ReflectedBranchData levelBound K I F Q)
variable (η:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ)
variable (σ τ:ℕ→idealRange (completedResidualScale K I Q)→ℂ)
variable (W:ℝ→ℂ) (X ρ q:ℝ) (k:idealRange (completedResidualScale K I Q))

lemma rawValue_congr_phase_at (h:∀m,σ m k=τ m k) :
    d.rawValue η σ W X ρ q k=d.rawValue η τ W X ρ q k := by
  unfold rawValue
  apply tsum_congr
  intro x
  simp only [rawDualKernelTerm,canonicalRawBranchCoefficient,h]

lemma rawValue_zero_phase : d.rawValue η (fun _ _=>0) W X ρ q k=0 := by
  unfold rawValue
  simp only [rawDualKernelTerm,canonicalRawBranchCoefficient,zero_mul,tsum_zero]

lemma rawValue_mul_phase_at (a:idealRange (completedResidualScale K I Q)→ℂ) :
    d.rawValue η (fun m l=> a l*σ m l) W X ρ q k=a k*d.rawValue η σ W X ρ q k := by
  unfold rawValue
  rw [←tsum_mul_left]
  apply tsum_congr
  intro x
  unfold rawDualKernelTerm canonicalRawBranchCoefficient
  ring

lemma rawValue_select_phase_at (P:idealRange (completedResidualScale K I Q)→Prop)
    [DecidablePred P] :
    d.rawValue η (fun m l=> if P l then σ m l else 0) W X ρ q k=
      if P k then d.rawValue η σ W X ρ q k else 0 := by
  by_cases hp:P k
  · rw [ite_eq_left hp]
    exact d.rawValue_congr_phase_at η _ σ W X ρ q k (fun m=> ite_eq_left hp)
  · rw [ite_eq_right hp]
    calc
      _=d.rawValue η (fun _ _=>0) W X ρ q k:=
        d.rawValue_congr_phase_at η _ _ W X ρ q k (fun m=> ite_eq_right hp)
      _=0:=d.rawValue_zero_phase η W X ρ q k

end CompletedGauss.ReflectedBranchData

open scoped BigOperators Classical

namespace CanonicalRowCompletion
variable {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ]

def completeActiveSet (e:α⊕β ≃ γ) (B:Finset β) : Finset γ :=
  residualActivePrimes e∪B.image (fun b=> e (Sum.inr b))

omit [Fintype β] [Fintype γ] in
lemma completeActiveSet_residual (e:α⊕β ≃ γ) (B:Finset β) (a:α) :
    e (Sum.inl a)∈completeActiveSet e B :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩)

omit [Fintype γ] in
lemma optionalPrimeActive_completeActiveSet (e:α⊕β ≃ γ) (B:Finset β) :
    optionalPrimeActive e (completeActiveSet e B)=B := by
  ext b
  rw [mem_optionalPrimeActive]
  change e (Sum.inr b)∈residualActivePrimes e∪B.image (fun b=> e (Sum.inr b)) ↔ b∈B
  simp only [Finset.mem_union,residualActivePrimes_not_inr,false_or,Finset.mem_image]
  constructor
  · rintro ⟨b',hb',he⟩
    have hb:b'=b:=Sum.inr.inj (e.injective he)
    exact hb ▸ hb'
  · intro hb
    exact ⟨b,hb,rfl⟩

noncomputable def selectedActiveEquiv (e:α⊕β ≃ γ) (B:Finset β) :
    α⊕B ≃ completeActiveSet e B := by
  let t : B ≃ optionalPrimeActive e (completeActiveSet e B):={
    toFun:=fun b=>⟨b.val,by simpa only [optionalPrimeActive_completeActiveSet] using b.property⟩
    invFun:=fun b=>⟨b.val,by simpa only [optionalPrimeActive_completeActiveSet] using b.property⟩
    left_inv:=fun _=> rfl
    right_inv:=fun _=> rfl }
  exact (Equiv.sumCongr (Equiv.refl _) t).trans
    (activePrimeUnionEquiv e (completeActiveSet e B) (completeActiveSet_residual e B))

omit [Fintype γ] in
lemma selectedActiveEquiv_inl (e:α⊕β ≃ γ) (B:Finset β) (a:α) :
    (selectedActiveEquiv e B (Sum.inl a)).val=e (Sum.inl a) := rfl

omit [Fintype γ] in
lemma selectedActiveEquiv_inr (e:α⊕β ≃ γ) (B:Finset β) (b:B) :
    (selectedActiveEquiv e B (Sum.inr b)).val=e (Sum.inr b.val) := rfl

end CanonicalRowCompletion

open scoped BigOperators Classical

namespace CanonicalRowCompletion.ActualFiber
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein

def maskElement (q:ℕ) (m:ActualEisensteinCubic.O) : ActualEisensteinCubic.O := m*excludedGenerator (reflectionExcludedPrimes q)
def maskIdeal (q:ℕ) (m:ActualEisensteinCubic.O) (F:Ideal ActualEisensteinCubic.O) : Ideal ActualEisensteinCubic.O := Ideal.span {maskElement q m}*F
def freeConductor (q:ℕ) : Ideal ActualEisensteinCubic.O := CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}
abbrev RowIndex (q:ℕ) (m:ActualEisensteinCubic.O) (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) :=
  representativeRowFiber rows R (maskIdeal q m F)

lemma maskElement_ne_zero (q:ℕ) (m:ActualEisensteinCubic.O) (hm:m≠0) : maskElement q m≠0 :=
  mul_ne_zero hm (reflectionExcludedGenerator_ne_zero q)
lemma maskIdeal_ne_zero (q:ℕ) (m:ActualEisensteinCubic.O) (hm:m≠0) (F:Ideal ActualEisensteinCubic.O) (hF:F≠0) : maskIdeal q m F≠0 :=
  mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr (maskElement_ne_zero q m hm)) hF
lemma mask_bad (q:ℕ) (m:ActualEisensteinCubic.O) (F:Ideal ActualEisensteinCubic.O) : ∀P∈fixedBadPrimes,P∣maskIdeal q m F :=
  reflection_row_mask_bad q m F

variable (q:ℕ) (hq:q≠0) (m:ActualEisensteinCubic.O) (hm:m≠0)
    (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hF:Squarefree F)
    (hrows:∀I∈rows,I≠0) (v:ActualEisensteinCubic.Oˣ)

noncomputable def data (J:RowIndex q m rows R F) :
    GoodMaskRowData (maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
      (v.val*ConcretePrimeRowBridge.idealGenerator J.val) :=
  fiberGoodMaskRowData rows R F (maskElement q m) (maskElement_ne_zero q m hm) hF.ne_zero hrows v J

noncomputable def splitIndex (J:RowIndex q m rows R F) :
    PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕
      FreeReflection.pool R (maskIdeal q m F) (freeConductor q) ≃
      FreePrimeIndex (data q m hm rows R F hF hrows v J).movingIdeal (freeConductor q) := by
  have hJ:J.val≠0:=hrows J.val (Finset.mem_filter.mp J.property).1
  have hz:Ideal.span {v.val*ConcretePrimeRowBridge.idealGenerator J.val}=J.val:=by
    rw [Ideal.span_singleton_mul_left_unit v.isUnit,ConcretePrimeRowBridge.span_idealGenerator]
  have parts:=representativeFiber_parts rows R (maskIdeal q m F) J
  exact (data q m hm rows R F hF hrows v J).primeFiberEquiv R J.val F (freeConductor q)
    hR hJ hF (maskElement_ne_zero q m hm) (ConcretePrimeRowBridge.span_idealGenerator F) hz
    (mask_bad q m F) (residual_coprime_free_base q hq m F J.val) parts.1.symm parts.2.symm

noncomputable def activeSet (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (J:RowIndex q m rows R F) :
    Finset (FreePrimeIndex (data q m hm rows R F hF hrows v J).movingIdeal (freeConductor q)) :=
  completeActiveSet (splitIndex q hq m hm rows R F hR hF hrows v J) (reflectionSixSupport e)

def columnDivisor (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (side:Fin 3) : Ideal ActualEisensteinCubic.O :=
  reflectionExtractedDivisor
    (fun P:FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e=> P.val)
    (fun P=> completedLocalExponent R F P.val)
    (FreeReflection.reflectionActiveLabel R (maskIdeal q m F) (freeConductor q) e) side

variable [Fintype (ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})]

noncomputable def rowScalar (Ψ:ActualEisensteinCubic.O→*ℂ)
    (x:FreeReflection.FixedBranchIndex (reflectionConductor q) (reflectionConductor_ne_zero q hq)
      R (maskIdeal q m F) (freeConductor q)) (n:ℕ) (J:RowIndex q m rows R F) : ℂ :=
  (data q m hm rows R F hF hrows v J).selectedSourceRowScalar
    (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) (reflectionConductor_ideal q) x.1.1
    (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) x.1.1)
    (activeSet q hq m hm rows R F hR hF hrows v x.2 J) Ψ x.1.2.2 n x.1.2.1
    (rowResidualPart J.val (maskIdeal q m F))
    (columnDivisor q m R F x.2 1) (columnDivisor q m R F x.2 2)

lemma rowScalar_norm (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1)
    (x:FreeReflection.FixedBranchIndex (reflectionConductor q) (reflectionConductor_ne_zero q hq)
      R (maskIdeal q m F) (freeConductor q)) (n:ℕ) (J:RowIndex q m rows R F) :
    ‖rowScalar q hq m hm rows R F hR hF hrows v Ψ x n J‖≤1 := by
  exact (data q m hm rows R F hF hrows v J).selectedSourceRowScalar_norm
    (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) (reflectionConductor_ideal q) x.1.1
    (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) x.1.1)
    (activeSet q hq m hm rows R F hR hF hrows v x.2 J) Ψ hΨ x.1.2.2 n x.1.2.1
    (rowResidualPart J.val (maskIdeal q m F))
    (columnDivisor q m R F x.2 1) (columnDivisor q m R F x.2 2)

noncomputable def reflectedFiber (K:ℝ) (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1) :
    ReflectedFiberData (fixedReflectionRayCount (reflectionConductor q) (reflectionConductor_ne_zero q hq))
      (fixedCuspLevelBound (reflectionConductor q)) K R F (maskIdeal q m F) :=
  FreeReflection.fixedRayFiberFromRows (reflectionConductor q) (reflectionConductor_ne_zero q hq)
    rows R F (maskIdeal q m F) (freeConductor q) hR (maskIdeal_ne_zero q m hm F hF.ne_zero) K
    (fun a J=> rowScalar q hq m hm rows R F hR hF hrows v Ψ a.1 a.2 J)
    (fun a J=> rowScalar_norm q hq m hm rows R F hR hF hrows v Ψ hΨ a.1 a.2 J)

lemma reflectedFiber_rowPhase (K:ℝ) (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1)
    (hbound:∀I∈rows,(Ideal.absNorm I:ℝ)≤ K)
    (J:RowIndex q m rows R F)
    (ray:FixedReflectionRay (reflectionConductor q) (reflectionConductor_ne_zero q hq))
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6) (i:ℕ×ℕ×ℕ) :
    ((reflectedFiber q hq m hm rows R F hR hF hrows v K Ψ hΨ).branch
      (fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq) ray,e)).rowPhase i
        (fiberResidualIndex rows R (maskIdeal q m F) K (mask_bad q m F)
          (fun I hI=>⟨hrows I hI,hbound I hI⟩) J)=
      rowScalar q hq m hm rows R F hR hF hrows v Ψ (ray,e) i.1 J := by
  exact FreeReflection.fixedRayFiberFromRows_rowPhase _ _ _ _ _ _ _ _ _ _ _ _
    (mask_bad q m F) (fun I hI=>⟨hrows I hI,hbound I hI⟩) J ray e i

end CanonicalRowCompletion.ActualFiber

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

open scoped BigOperators Classical ContDiff

namespace CompletedGauss
open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve CompletedDyadic LocalReflectionBrackets

lemma active_product_admissible_equiv {ι β:Type*} [Fintype ι] [Fintype β]
    (k:Ideal ActualEisensteinCubic.O) (hk:Squarefree k) (P:ι→Ideal ActualEisensteinCubic.O) (R:β→Ideal ActualEisensteinCubic.O)
    (E:PrimeIndex k⊕β≃ι)
    (hres:∀r,P (E (Sum.inl r))=r.val) (hnonres:∀r,P (E (Sum.inr r))=R r) :
    (∏i,P i)=k*∏i,R i := by
  rw [←E.prod_comp,Fintype.prod_sum_type]
  simp only [hres,hnonres]
  congr 1
  change (∏r:primeSupport k,r.val)=k
  exact (Finset.prod_coe_sort (primeSupport k) (fun r:Ideal ActualEisensteinCubic.O=> r)).trans
    (IdealMobiusDivisorSum.squarefree_support_product_self hk)

theorem residual_bracket_extracted_admissible (k:Ideal ActualEisensteinCubic.O) (hk:Admissible k)
    (z:ActualEisensteinCubic.O) (A B n b:Ideal ActualEisensteinCubic.O) :
    (∏P:PrimeIndex k,
      bracket (actualSextic P.val (admissiblePrimeGood k hk P)) 1
        (Ideal.Quotient.mk P.val (z*primaryGenerator (A*n)*(primaryGenerator (B*b))^3)))=
      residualArgumentPhase k z A B*quadraticRow k (primaryGenerator (n*b)) := by
  rw [residual_bracket_product]
  rw [←quadraticRow_eq_primeIndex k hk,←quadraticRow_eq_primeIndex k hk]
  simp only [primaryGenerator_mul,residualArgumentPhase,canonical_quadraticRow_argument_mul k hk]
  ring

theorem residual_coefficient_eq_canonical_admissible {ι:Type*} [Fintype ι]
    (k:Ideal ActualEisensteinCubic.O) (hk:Admissible k)
    (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal] (hg:∀i,lambda∉P i)
    (j:ι→ℕ) (e:ι→Fin 3) (ρ q:ℝ) (residualArgument:ℕ→ActualEisensteinCubic.O)
    (η:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (rowPhase:ℕ→ℂ) (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) :
    let A:=reflectionExtractedDivisor P j e 1
    let B:=reflectionExtractedDivisor P j e 2
    (rowPhase m*(∏p:PrimeIndex k,
        bracket (actualSextic p.val (admissiblePrimeGood k hk p)) 1
          (Ideal.Quotient.mk p.val (residualArgument m*primaryGenerator (A*n)*(primaryGenerator (B*b))^3))) *
      η m (A*n) (B*b)*reflectedBranch P hg j e (primaryGenerator (A*n)) (primaryGenerator (B*b)))/
        ((ramifiedScale ρ q m*Real.sqrt (Ideal.absNorm (A*n):ℝ)*(Ideal.absNorm (B*b):ℝ):ℝ):ℂ)=
      4*canonicalRawBranchCoefficient P hg j e ρ q
        (fun l a c=>η l (A*a) (B*c))
        (fun l=> rowPhase l*residualArgumentPhase k (residualArgument l) A B) k m n b := by
  dsimp only
  rw [residual_bracket_extracted_admissible k hk]
  unfold canonicalRawBranchCoefficient reflectedDyadicCoefficient
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  norm_num
  ring

theorem residual_equiv_coefficient_admissible {ι β:Type*} [Fintype ι] [Fintype β]
    (k:Ideal ActualEisensteinCubic.O) (hk:Admissible k)
    (P:ι→Ideal ActualEisensteinCubic.O) [∀i,(P i).IsMaximal] (hg:∀i,lambda∉P i)
    (R:β→Ideal ActualEisensteinCubic.O) [∀i,(R i).IsMaximal] (hR:∀i,lambda∉R i)
    (E:PrimeIndex k⊕β≃ι)
    (hres:∀r,P (E (Sum.inl r))=r.val) (hnonres:∀r,P (E (Sum.inr r))=R r)
    (j:ι→ℕ) (jβ:β→ℕ) (hjres:∀r,j (E (Sum.inl r))=1)
    (hjnonres:∀r,j (E (Sum.inr r))=jβ r)
    (e:β→Fin 3) (ρ q:ℝ) (η:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (σ:ℕ→ℂ)
    (m:ℕ) (n b:Ideal ActualEisensteinCubic.O) :
    let A:=reflectionExtractedDivisor R jβ e 1
    let B:=reflectionExtractedDivisor R jβ e 2
    unextractedCuspCoefficient P hg j (residualLabelVia E e) ρ q η σ m (A*n) (B*b)=
      4*canonicalRawBranchCoefficient R hR jβ e ρ q
        (fun l a c=>η l (A*a) (B*c))
        (fun l=>σ l*residualArgumentPhase k 1 A B) k m n b := by
  dsimp only
  rw [unextractedCuspCoefficient,reflectedBranch_drop_residual_equiv E P hg j hjres]
  have hchar (r:PrimeIndex k) (z:ActualEisensteinCubic.O) :
      bracket (actualSextic (P (E (Sum.inl r))) (hg (E (Sum.inl r)))) 1 (Ideal.Quotient.mk _ z)=
      bracket (actualSextic r.val (admissiblePrimeGood k hk r)) 1 (Ideal.Quotient.mk _ z) :=
    actual_bracket_ideal_congr _ _ _ _ (hres r) 1 z
  have hnbranch (a b:ActualEisensteinCubic.O):
      reflectedBranch (fun r=> P (E (Sum.inr r))) (fun r=> hg (E (Sum.inr r)))
        (fun r=> j (E (Sum.inr r))) e a b=reflectedBranch R hR jβ e a b := by
    unfold reflectedBranch
    apply Finset.prod_congr rfl
    intro r hr
    change reflectedLocalPiece (P (E (Sum.inr r))) _ (j (E (Sum.inr r))) (e r) a b=_
    simp only [hnonres r,hjnonres r]
  simp_rw [hchar]
  rw [hnbranch]
  have ht:=residual_coefficient_eq_canonical_admissible k hk R hR jβ e ρ q (fun _=>1) η σ m n b
  simp only [one_mul] at ht
  convert ht using 1 ; ring

end CompletedGauss

namespace CubicEisenstein
open ActualEisensteinCubic CompletedGauss CompletedDyadic CanonicalQuadraticSieve
namespace FixedFourierGeometry
variable {c:ActualEisensteinCubic.O} {h:ActualEisensteinCubic.O⧸Ideal.span {c}} (G:FixedFourierGeometry c h)
variable {ι:Type*} [Fintype ι] {p:ι→ActualEisensteinCubic.O} {N:ActualEisensteinCubic.O}

theorem stratumBranchTerm_tsum_eq_rawValue_at_row
    (D:ControlledStratumArithmetic p N G.a0 G.c0 G.mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ)
    {I F Q:Ideal ActualEisensteinCubic.O} {levelBound K:ℝ} (d:ReflectedBranchData levelBound K I F Q)
    (hK:0< completedResidualScale K I Q)
    (k:idealRange (completedResidualScale K I Q))
    (E:PrimeIndex k.val⊕d.primes≃ι)
    (hres:∀r,Ideal.span {p (E (Sum.inl r))}=r.val)
    (hnonres:∀r,Ideal.span {p (E (Sum.inr r))}=r.val)
    (hjres:∀r,j (E (Sum.inl r))=1)
    (hjnonres:∀r,j (E (Sum.inr r))=completedLocalExponent I F r.val)
    (hlevel:d.levelScale=G.levelScale) (u:ActualEisensteinCubic.Oˣ) (W:ℝ→ℂ) (X:ℝ) :
    letI : ∀r:d.primes,r.val.IsMaximal:=d.maximal
    let A:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
      (fun r=> completedLocalExponent I F r.val) d.label 1
    let B:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
      (fun r=> completedLocalExponent I F r.val) d.label 2
    let hA:=reflectionExtractedDivisor_ne_zero (fun r:d.primes=> r.val) (fun _r=> NeZero.ne _)
      (fun r=> completedLocalExponent I F r.val) d.label 1
    let hB:=reflectionExtractedDivisor_ne_zero (fun r:d.primes=> r.val) (fun _r=> NeZero.ne _)
      (fun r=> completedLocalExponent I F r.val) d.label 2
    (∑'x:ℕ×NonzeroDualIdeal×NonzeroDualIdeal,
      G.stratumBranchTerm D hp hg j u (residualLabelVia E d.label) W X (nonzeroDualDilation A B hA hB x))=
      4*d.rawValue
        (fun m n b=> G.array (Ideal.Quotient.mk _ (-(D.matrix (fun _=>1) 1 1)*D.U)) u m (A*n) (B*b))
        (fun m k'=> D.modelRowPhase G.shape hp hg j u m*residualArgumentPhase k'.val 1 A B)
        W X 1 completedRamifiedStep k := by
  let : ∀r:d.primes,r.val.IsMaximal:=d.maximal
  dsimp only
  let A:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
    (fun r=> completedLocalExponent I F r.val) d.label 1
  let B:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
    (fun r=> completedLocalExponent I F r.val) d.label 2
  let η:=G.array (Ideal.Quotient.mk _ (-(D.matrix (fun _=>1) 1 1)*D.U)) u
  let σ:=D.modelRowPhase G.shape hp hg j u
  have hfull:Ideal.span {∏i,p i}=k.val*∏r:d.primes,r.val := by
    rw [FiniteGaussPhase.span_finset_prod]
    exact active_product_admissible_equiv k.val (mem_idealRange.mp k.property).1.2.1 (fun i=> Ideal.span {p i})
      (fun r:d.primes=> r.val) E hres hnonres
  have hk0:k.val≠0:=(mem_idealRange.mp k.property).1.1
  unfold ReflectedBranchData.rawValue
  rw [←tsum_mul_left]
  apply tsum_congr
  intro x
  have hcoef:=residual_equiv_coefficient_admissible k.val (mem_idealRange.mp k.property).1 (fun i=> Ideal.span {p i}) hg
    (fun r:d.primes=> r.val) d.good E hres hnonres j
    (fun r=> completedLocalExponent I F r.val) hjres hjnonres d.label
    1 completedRamifiedStep η σ x.1 x.2.1.val x.2.2.val
  have harg:
      (X/(G.levelScale*(Ideal.absNorm (Ideal.span {∏i,p i}):ℝ)^2))*
        (1*completedRamifiedStep^x.1)^3*(Ideal.absNorm (A*x.2.1.val):ℝ)*
        (Ideal.absNorm (B*x.2.2.val):ℝ)^3=
      ((completedBranchScale K (X/d.levelScale) I F Q (fun r:d.primes=> r.val) d.label)⁻¹*
        (completedResidualScale K I Q/(Ideal.absNorm k.val:ℝ))^2)*
        (1*completedRamifiedStep^x.1)^3*(Ideal.absNorm x.2.1.val:ℝ)*
        (Ideal.absNorm x.2.2.val:ℝ)^3 := by
    rw [hlevel,completedBranchScale_raw_argument K X G.levelScale (1*completedRamifiedStep^x.1)
      I F Q (fun r:d.primes=> r.val) d.label k.val x.2.1.val x.2.2.val hK G.levelScale_pos hk0]
    rw [hfull]
    simp only [map_mul,Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  dsimp only [stratumBranchTerm,nonzeroDualDilation,rawDualKernelTerm]
  change unextractedCuspCoefficient (fun i=> Ideal.span {p i}) hg j (residualLabelVia E d.label)
      1 completedRamifiedStep η σ x.1 (A*x.2.1.val) (B*x.2.2.val)*_=_
  rw [hcoef,harg]
  exact mul_assoc _ _ _

end FixedFourierGeometry
end CubicEisenstein

namespace CompletedGauss.FreeReflection
open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve CompletedDyadic

private lemma extract_twice {levelBound K:ℝ} {I F Q:Ideal ActualEisensteinCubic.O}
    (d:ReflectedBranchData levelBound K I F Q) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ)
    (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀m k,‖rowPhase m k‖≤1) :
    let r := d.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow
    r.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow = r := by
  rfl

set_option maxHeartbeats 1200000 in
theorem sixPhaseFixedCuspBranch_value_eq_rawValue
    (I F Q Q0:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound levelScale:ℝ) (hlevel:0< levelScale) (hbound:levelScale≤ levelBound)
    (e:pool I Q Q0→Fin 6) (cusp:Fin 3) (u:ActualEisensteinCubic.Oˣ)
    (phaseArray:ℕ→Ideal ActualEisensteinCubic.O→Ideal ActualEisensteinCubic.O→ℂ) (hphase:∀m n b,‖phaseArray m n b‖≤1)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1)
    (W:ℝ→ℂ) (a b:ℝ) (ha:0< a) (hsupp:Function.support W⊆Set.Icc a b)
    (hW:ContDiff ℝ ∞ W) (X ρ q:ℝ) (hX:0< X) (hρ:0<ρ) (hq:1< q)
    (hK:0< completedResidualScale K I Q)
    (k:idealRange (completedResidualScale K I Q))
    (hk:completedResidualScale K I Q/2≤(Ideal.absNorm k.val:ℝ)) :
    let d:=sixPhaseFixedCuspBranch I F Q Q0 hI hQ K levelBound levelScale hlevel hbound
      e cusp u phaseArray hphase rowPhase hrow
    d.value W X ρ q k=
      d.rawValue (d.extractedFixedCuspArrayWithPhase cusp u phaseArray) rowPhase W X ρ q k := by
  let d₀ := sixReflectedBranch I F Q Q0 hI hQ K levelBound levelScale hlevel hbound e
    (fixedCuspArrayWithPhase cusp u phaseArray)
    (fixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase) rowPhase hrow
  let r := d₀.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow
  have hi : r.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow = r :=
    extract_twice d₀ cusp u phaseArray hphase rowPhase hrow
  have hv := r.withExtractedFixedCuspArrayWithPhase_value cusp u phaseArray hphase rowPhase hrow
    W a b ha hsupp hW X ρ q hX hρ hq hK k hk
  rw [hi] at hv
  exact hv

end CompletedGauss.FreeReflection
namespace CubicEisenstein.FixedFourierGeometry
open ActualEisensteinCubic CompletedGauss CompletedGauss.FreeReflection CanonicalQuadraticSieve CompletedDyadic

theorem sixPhaseFixedCuspBranch_value_eq_geometric_rawValue
    {c:ActualEisensteinCubic.O} {h:ActualEisensteinCubic.O⧸Ideal.span {c}} (G:FixedFourierGeometry c h)
    (I F Q Q0:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K levelBound:ℝ) (hbound:G.levelScale≤ levelBound)
    (e:pool I Q Q0→Fin 6) (v:G.PhaseResidue) (u:ActualEisensteinCubic.Oˣ)
    (rowPhase:ℕ→idealRange (completedResidualScale K I Q)→ℂ) (hrow:∀m k,‖rowPhase m k‖≤1)
    (W:ℝ→ℂ) (a b:ℝ) (ha:0< a) (hsupp:Function.support W⊆Set.Icc a b)
    (hW:ContDiff ℝ ∞ W) (X ρ q:ℝ) (hX:0< X) (hρ:0<ρ) (hq:1< q)
    (hK:0< completedResidualScale K I Q)
    (k:idealRange (completedResidualScale K I Q))
    (hk:completedResidualScale K I Q/2≤(Ideal.absNorm k.val:ℝ)) :
    let d:=sixPhaseFixedCuspBranch I F Q Q0 hI hQ K levelBound G.levelScale G.levelScale_pos hbound
      e G.shape.index u (G.staticPhase v u) (G.staticPhase_norm_le_one v u) rowPhase hrow
    let A:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
      (fun r=> completedLocalExponent I F r.val) d.label 1
    let B:=reflectionExtractedDivisor (fun r:d.primes=> r.val)
      (fun r=> completedLocalExponent I F r.val) d.label 2
    d.value W X ρ q k=
      d.rawValue (fun m n b=> G.array v u m (A*n) (B*b)) rowPhase W X ρ q k := by
  exact sixPhaseFixedCuspBranch_value_eq_rawValue I F Q Q0 hI hQ K levelBound
    G.levelScale G.levelScale_pos hbound e G.shape.index u (G.staticPhase v u)
    (G.staticPhase_norm_le_one v u) rowPhase hrow W a b ha hsupp hW X ρ q hX hρ hq hK k hk

end CubicEisenstein.FixedFourierGeometry

open scoped BigOperators Classical

namespace CompletedGauss.FreeReflection
open ActualEisensteinCubic

def supportActivePoolEquiv (I Q Q0:Ideal ActualEisensteinCubic.O) (e:pool I Q Q0 → Fin 6) :
    reflectionSixSupport e ≃ reflectionActivePool I Q Q0 e where
  toFun b:=⟨b.val.val,(mem_reflectionActivePool I Q Q0 e b.val).mpr
    (Finset.mem_filter.mp b.property).2⟩
  invFun P:=⟨⟨P.val,reflectionActivePool_subset I Q Q0 e P.property⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_reflectionActivePool I Q Q0 e _).mp P.property⟩⟩
  left_inv _b:=rfl
  right_inv _P:=rfl

lemma supportActivePoolEquiv_val (I Q Q0:Ideal ActualEisensteinCubic.O) (e:pool I Q Q0 → Fin 6)
    (b:reflectionSixSupport e) :
    (supportActivePoolEquiv I Q Q0 e b).val=b.val.val := rfl

lemma supportActivePoolEquiv_symm_val (I Q Q0:Ideal ActualEisensteinCubic.O) (e:pool I Q Q0 → Fin 6)
    (P:reflectionActivePool I Q Q0 e) :
    ((supportActivePoolEquiv I Q Q0 e).symm P).val.val=P.val := rfl

lemma supportActivePoolEquiv_label (I Q Q0:Ideal ActualEisensteinCubic.O) (e:pool I Q Q0 → Fin 6)
    (b:reflectionSixSupport e) :
    reflectionActiveLabel I Q Q0 e (supportActivePoolEquiv I Q Q0 e b)=
      reflectionSixLabel (e b.val) := rfl

def encodedActivePoolEquiv (I Q Q0:Ideal ActualEisensteinCubic.O) (B:Finset (pool I Q Q0)) (l:B → Fin 3) :
    B ≃ reflectionActivePool I Q Q0 (encodeReflectionSix ⟨B,l⟩) where
  toFun b:=⟨b.val.val,by
    rw [reflectionActivePool_encode]
    exact Finset.mem_image.mpr ⟨b.val,b.property,rfl⟩⟩
  invFun P:=⟨⟨P.val,reflectionActivePool_subset I Q Q0 _ P.property⟩,by
    have hp:P.val∈B.image Subtype.val:=by
      simpa only [reflectionActivePool_encode] using P.property
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hp
    have he':b=⟨P.val,reflectionActivePool_subset I Q Q0 _ P.property⟩:=Subtype.ext he
    exact he' ▸ hb⟩
  left_inv b:=rfl
  right_inv P:=rfl

lemma encodedActivePoolEquiv_val (I Q Q0:Ideal ActualEisensteinCubic.O) (B:Finset (pool I Q Q0)) (l:B → Fin 3)
    (b:B) : (encodedActivePoolEquiv I Q Q0 B l b).val=b.val.val := rfl

lemma encodedActivePoolEquiv_label (I Q Q0:Ideal ActualEisensteinCubic.O) (B:Finset (pool I Q Q0)) (l:B → Fin 3)
    (b:B) :
    reflectionActiveLabel I Q Q0 (encodeReflectionSix ⟨B,l⟩) (encodedActivePoolEquiv I Q Q0 B l b)=l b := by
  change reflectionSixLabel (encodeReflectionSix ⟨B,l⟩ b.val)=l b
  apply Fin.ext
  simp only [encodeReflectionSix,dite_eq_left b.property,reflectionSixLabel]
  change (3+(l b).val) % 3=(l b).val
  have hlt:=(l b).isLt
  omega

lemma encodedActivePoolEquiv_divisor (I F Q Q0:Ideal ActualEisensteinCubic.O)
    (B:Finset (pool I Q Q0)) (l:B → Fin 3) (side:Fin 3) :
    reflectionExtractedDivisor
      (fun P:reflectionActivePool I Q Q0 (encodeReflectionSix ⟨B,l⟩)=> P.val)
      (fun P=> completedLocalExponent I F P.val)
      (reflectionActiveLabel I Q Q0 (encodeReflectionSix ⟨B,l⟩)) side=
    reflectionExtractedDivisor (fun b:B=> b.val.val)
      (fun b=> completedLocalExponent I F b.val.val) l side := by
  unfold reflectionExtractedDivisor
  symm
  apply Fintype.prod_equiv (encodedActivePoolEquiv I Q Q0 B l)
  intro b
  rw [encodedActivePoolEquiv_label]
  rfl

end CompletedGauss.FreeReflection

namespace CanonicalRowCompletion.ActualFiber
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein
variable (q:ℕ) (hq:q≠0) (m:ActualEisensteinCubic.O) (hm:m≠0)
    (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hF:Squarefree F)
    (hrows:∀I∈rows,I≠0) (v:ActualEisensteinCubic.Oˣ)
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (J:RowIndex q m rows R F)

noncomputable def activeModelPrimeEquiv :
    PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕
      FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e ≃
        activeSet q hq m hm rows R F hR hF hrows v e J :=
  (Equiv.sumCongr (Equiv.refl _)
    (FreeReflection.supportActivePoolEquiv R (maskIdeal q m F) (freeConductor q) e).symm).trans
    (selectedActiveEquiv (splitIndex q hq m hm rows R F hR hF hrows v J) (reflectionSixSupport e))

lemma splitIndex_prime_val
    (P:PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕ FreeReflection.pool R (maskIdeal q m F) (freeConductor q)) :
    (splitIndex q hq m hm rows R F hR hF hrows v J P).val.val=
      Sum.elim Subtype.val Subtype.val P := by
  cases P <;> rfl

lemma splitIndex_local_exponent
    (P:PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕ FreeReflection.pool R (maskIdeal q m F) (freeConductor q)) :
    (UniqueFactorizationMonoid.normalizedFactors (data q m hm rows R F hF hrows v J).movingIdeal).count
      (splitIndex q hq m hm rows R F hR hF hrows v J P).val.val % 6=
      Sum.elim (fun _=>1) (fun b=> completedLocalExponent R F b.val) P := by
  unfold splitIndex
  apply GoodMaskRowData.primeFiberEquiv_exponent

lemma activeModelPrimeEquiv_prime_val
    (P:PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕
      FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e) :
    (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val.val.val=
      Sum.elim Subtype.val Subtype.val P := by
  cases P <;> rfl

lemma activeModelPrimeEquiv_span
    (P:PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕
      FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e) :
    Ideal.span {(freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal (freeConductor q)
      (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val)}=
      Sum.elim Subtype.val Subtype.val P := by
  rw [freePrimaryPrime_span _ _ (data q m hm rows R F hF hrows v J).movingSupported]
  exact activeModelPrimeEquiv_prime_val q hq m hm rows R F hR hF hrows v e J P

lemma activeModelPrimeEquiv_exponent
    (P:PrimeIndex (rowResidualPart J.val (maskIdeal q m F)) ⊕
      FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e) :
    (UniqueFactorizationMonoid.normalizedFactors (data q m hm rows R F hF hrows v J).movingIdeal).count
      (activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J P).val.val.val % 6=
      Sum.elim (fun _=>1) (fun b=> completedLocalExponent R F b.val) P := by
  cases P with
  | inl P=> exact splitIndex_local_exponent q hq m hm rows R F hR hF hrows v J (Sum.inl P)
  | inr P=>
    exact splitIndex_local_exponent q hq m hm rows R F hR hF hrows v J
      (Sum.inr ⟨P.val,FreeReflection.reflectionActivePool_subset R (maskIdeal q m F) (freeConductor q) e P.property⟩)

end CanonicalRowCompletion.ActualFiber

namespace CubicEisenstein
open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss LocalReflectionBrackets

noncomputable local instance inactiveField (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] : Field (ActualEisensteinCubic.O⧸P) :=
  Ideal.Quotient.field P
noncomputable local instance inactiveFintype (P:Ideal ActualEisensteinCubic.O) [P.IsMaximal] : Fintype (ActualEisensteinCubic.O⧸P) :=
  Fintype.ofFinite _

lemma finiteAdditiveFourierCoeff_zero {R:Type*} [Field R] [Fintype R]
    (ψ:AddChar R ℂ) (χ:MulChar R ℂ) (j:ℕ) :
    finiteAdditiveFourierCoeff ψ (fun x=>(χ^j) x) 0=zeroFourierCoefficient χ j := by
  simp only [finiteAdditiveFourierCoeff,zeroFourierCoefficient,neg_zero,zero_mul,
    AddChar.map_zero_eq_one,mul_one,div_eq_mul_inv]
  ring

lemma prime_zeroFourier_norm_formula (p:ActualEisensteinCubic.O) [(Ideal.span {p}).IsMaximal]
    (hp:p≠0) (hg:lambda∉Ideal.span {p}) (hodd:ringChar (ActualEisensteinCubic.O⧸Ideal.span {p})≠2)
    (j:ℕ) (hj:j<6) :
    finiteAdditiveFourierCoeff (quotientTrace p hp)
      (fun x=>(actualSextic (Ideal.span {p}) hg^j) x) 0=
      if j=0 then 1-(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹ else 0 := by
  rw [finiteAdditiveFourierCoeff_zero]
  have he:=canonical_zeroFourierCoefficient (Ideal.span {p}) hg hodd j hj
  convert he using 1
  exact congrArg (fun n:ℕ=>(if j=0 then 1-(n:ℂ)⁻¹ else 0)) (by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card])

end CubicEisenstein

namespace CompletedGauss.FreeReflection
open ActualEisensteinCubic CubicEisenstein LocalReflectionBrackets
local instance inactivePoolMaximal (I Q Q0:Ideal ActualEisensteinCubic.O) (P:pool I Q Q0) : P.val.IsMaximal:=
  pool_maximal I Q Q0 P
noncomputable local instance inactivePoolField (I Q Q0:Ideal ActualEisensteinCubic.O) (P:pool I Q Q0) : Field (ActualEisensteinCubic.O⧸P.val):=
  Ideal.Quotient.field P.val
noncomputable local instance inactivePoolFintype (I Q Q0:Ideal ActualEisensteinCubic.O) (P:pool I Q Q0) : Fintype (ActualEisensteinCubic.O⧸P.val):=
  Fintype.ofFinite _

lemma reflectionInactiveStratumWeight_formula (I F Q Q0:Ideal ActualEisensteinCubic.O) (A:Finset (pool I Q Q0)) :
    reflectionInactiveStratumWeight I F Q Q0 A=
      ∏P∈(Finset.univ:Finset (pool I Q Q0))\A,
        if completedLocalExponent I F P.val=0 then 1-(Ideal.absNorm P.val:ℂ)⁻¹ else 0 := by
  unfold reflectionInactiveStratumWeight
  apply Finset.prod_congr (by ext P; simp only [Finset.mem_sdiff,Finset.mem_univ])
  intro P hP
  have he:=canonical_zeroFourierCoefficient P.val (pool_good I Q Q0 P) (pool_odd I Q Q0 P)
    (completedLocalExponent I F P.val) (Nat.mod_lt _ (by decide))
  convert he using 1
  exact congrArg (fun n:ℕ=>(if completedLocalExponent I F P.val=0 then 1-(n:ℂ)⁻¹ else 0))
    (by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card])

end CompletedGauss.FreeReflection

namespace CanonicalRowCompletion
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein
namespace GoodMaskRowData
variable {m f z:ActualEisensteinCubic.O} (D:GoodMaskRowData m f z)
variable (R I F Q0:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hI:I≠0) (hF:Squarefree F)
    (hm:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (hbad:∀P∈fixedBadPrimes,P∣Ideal.span {m}*F)
    (hcop:IsCoprime Q0 (rowResidualPart I (Ideal.span {m}*F)))
    (hA:rowPowerfulPart R=rowPowerfulPart I)
    (hT:rowMaskPart R (Ideal.span {m}*F)=rowMaskPart I (Ideal.span {m}*F))
include R I F Q0 hR hI hF hm hf hz hbad hcop hA hT

theorem inactive_source_reindex (w:Finset (FreePrimeIndex D.movingIdeal Q0)→ℂ) :
    letI : ∀P:FreePrimeIndex D.movingIdeal Q0,
      (Ideal.span {(freePrimaryPrime D.movingIdeal Q0 P)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
        freePrimaryPrime_maximal D.movingIdeal Q0 D.movingSupported
    let E:=D.primeFiberEquiv R I F Q0 hR hI hF hm hf hz hbad hcop hA hT
    (∑A:Finset (FreePrimeIndex D.movingIdeal Q0),
      primeInactiveFourierWeight (freePrimaryPrime D.movingIdeal Q0)
        (freePrimaryPrime_ne_zero D.movingIdeal Q0 D.movingSupported)
        (freePrimaryPrime_good D.movingIdeal Q0 D.movingSupported)
        (fun P=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val % 6) A*w A)=
      ∑B:Finset (FreeReflection.pool R (Ideal.span {m}*F) Q0),
        FreeReflection.reflectionInactiveStratumWeight R F (Ideal.span {m}*F) Q0 B*
          w (residualActivePrimes E∪B.image (fun P=> E (Sum.inr P))) := by
  let : ∀P:FreePrimeIndex D.movingIdeal Q0,
      (Ideal.span {(freePrimaryPrime D.movingIdeal Q0 P)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
        freePrimaryPrime_maximal D.movingIdeal Q0 D.movingSupported
  dsimp only
  let E:=D.primeFiberEquiv R I F Q0 hR hI hF hm hf hz hbad hcop hA hT
  let Z:FreePrimeIndex D.movingIdeal Q0→ℂ:=fun P=>
    if (UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val % 6=0 then
      1-(Ideal.absNorm P.val.val:ℂ)⁻¹ else 0
  have hzero (P:PrimeIndex (rowResidualPart I (Ideal.span {m}*F))) : Z (E (Sum.inl P))=0:=by
    dsimp only [Z]
    rw [D.primeFiberEquiv_exponent R I F Q0 hR hI hF hm hf hz hbad hcop hA hT (Sum.inl P)]
    norm_num
  have hnonres (P:FreeReflection.pool R (Ideal.span {m}*F) Q0) :
      Z (E (Sum.inr P))=
        if completedLocalExponent R F P.val=0 then 1-(Ideal.absNorm P.val:ℂ)⁻¹ else 0:=by
    dsimp only [Z]
    rw [D.primeFiberEquiv_exponent R I F Q0 hR hI hF hm hf hz hbad hcop hA hT (Sum.inr P),
      D.primeFiberEquiv_val R I F Q0 hR hI hF hm hf hz hbad hcop hA hT (Sum.inr P)]
    rfl
  have hw (A:Finset (FreePrimeIndex D.movingIdeal Q0)) :
      primeInactiveFourierWeight (freePrimaryPrime D.movingIdeal Q0)
        (freePrimaryPrime_ne_zero D.movingIdeal Q0 D.movingSupported)
        (freePrimaryPrime_good D.movingIdeal Q0 D.movingSupported)
        (fun P=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val % 6) A=
      ∏P∈(Finset.univ:Finset (FreePrimeIndex D.movingIdeal Q0))\A,Z P:=by
    unfold primeInactiveFourierWeight
    apply Finset.prod_congr (by ext P; simp only [Finset.mem_sdiff,Finset.mem_univ])
    intro P hP
    rw [prime_zeroFourier_norm_formula _ _ _ (freePrimaryPrime_odd D.movingIdeal Q0 D.movingSupported P)
      _ (Nat.mod_lt _ (by decide)),freePrimaryPrime_span D.movingIdeal Q0 D.movingSupported P]
  simp only [hw]
  have he:=inactive_weight_nonresidual_subsets E Z hzero w
  refine Eq.trans ?_ (Eq.trans he ?_)
  · apply Finset.sum_congr (by ext A; simp only [Finset.mem_univ])
    intro A hA
    congr 1
    apply Finset.prod_congr (by ext P; simp only [Finset.mem_sdiff,Finset.mem_univ])
    intro P hP
    rfl
  apply Finset.sum_congr (by ext B; simp only [Finset.mem_univ])
  intro B hB
  congr 1
  · rw [FreeReflection.reflectionInactiveStratumWeight_formula]
    apply Finset.prod_congr (by ext P; simp only [Finset.mem_sdiff,Finset.mem_univ])
    intro P hP
    exact hnonres P
  · apply congrArg w
    ext P
    simp only [E,residualActivePrimes,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]

end GoodMaskRowData
end CanonicalRowCompletion

open scoped BigOperators Classical

namespace CubicEisenstein
open ActualEisensteinCubic
noncomputable local instance rayUnitsFintype : Fintype ActualEisensteinCubic.Oˣ := by
  letI : Finite ActualEisensteinCubic.Oˣ:=PrimaryIdealUnitReindex.finite_units
  exact Fintype.ofFinite _

theorem sum_fixedReflectionRay {M:Type*} [AddCommMonoid M]
    (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    [∀h:ActualEisensteinCubic.O⧸Ideal.span {c},Fintype (fixedFourierGeometry c hc h).PhaseResidue]
    (F:FixedReflectionRay c hc → M) :
    (∑r:FixedReflectionRay c hc,F r)=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},∑rho:(fixedFourierGeometry c hc h).PhaseResidue,
        ∑u:ActualEisensteinCubic.Oˣ,F ⟨h,rho,u⟩ := by
  let e : FixedReflectionRay c hc ≃
      (Σ h : ActualEisensteinCubic.O⧸Ideal.span {c}, (fixedFourierGeometry c hc h).PhaseResidue × ActualEisensteinCubic.Oˣ) :=
    Equiv.refl _
  calc
    _ = ∑ r : (Σ h : ActualEisensteinCubic.O⧸Ideal.span {c},
        (fixedFourierGeometry c hc h).PhaseResidue × ActualEisensteinCubic.Oˣ), F (e.symm r) :=
      Fintype.sum_equiv e _ _ (fun r => congrArg F (e.symm_apply_apply r).symm)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro h hh
      exact Fintype.sum_prod_type _

theorem sum_fixedReflectionRayFin {M:Type*} [AddCommMonoid M]
    (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    [∀h:ActualEisensteinCubic.O⧸Ideal.span {c},Fintype (fixedFourierGeometry c hc h).PhaseResidue]
    (F:Fin (fixedReflectionRayCount c hc) → M) :
    (∑i:Fin (fixedReflectionRayCount c hc),F i)=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {c},∑rho:(fixedFourierGeometry c hc h).PhaseResidue,
        ∑u:ActualEisensteinCubic.Oˣ,F (fixedReflectionRayEquiv c hc ⟨h,rho,u⟩) := by
  calc
    _=∑r:FixedReflectionRay c hc,F (fixedReflectionRayEquiv c hc r):=
      (Fintype.sum_equiv (fixedReflectionRayEquiv c hc) _ _ (fun _=> rfl)).symm
    _=_:=sum_fixedReflectionRay c hc _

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
open scoped BigOperators Classical

namespace CanonicalRowCompletion.GoodMaskRowData
open ActualEisensteinCubic CompletedGauss CubicEisenstein

theorem sum_selectedSourceRowScalar_mul {m f z:ActualEisensteinCubic.O} (D:GoodMaskRowData m f z)
    (Q:Ideal ActualEisensteinCubic.O) (c:ActualEisensteinCubic.O) (hc:c≠0) [Fintype (ActualEisensteinCubic.O⧸Ideal.span {c})]
    (hcQ:(Ideal.span {c}:Ideal ActualEisensteinCubic.O)=Ideal.span {(9:ActualEisensteinCubic.O)}*(Q*Ideal.span {(72:ActualEisensteinCubic.O)}))
    (h:ActualEisensteinCubic.O⧸Ideal.span {c}) (G:FixedFourierGeometry c h)
    (A:Finset (FreePrimeIndex D.movingIdeal (Q*Ideal.span {(72:ActualEisensteinCubic.O)})))
    [Fintype G.PhaseResidue] (Ψ:ActualEisensteinCubic.O→*ℂ) (u:ActualEisensteinCubic.Oˣ) (n:ℕ)
    (k dN dB:Ideal ActualEisensteinCubic.O) (weight:G.PhaseResidue → ℂ) :
    (∑rho:G.PhaseResidue,D.selectedSourceRowScalar Q c hc hcQ h G A Ψ u n rho k dN dB*weight rho)=
      (D.sourceRowScalar Q c hc hcQ h G A Ψ u n*residualArgumentPhase k 1 dN dB)*
        weight (D.sourceRowResidue Q c hcQ h G A) := by
  simp only [selectedSourceRowScalar,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end CanonicalRowCompletion.GoodMaskRowData

namespace CanonicalRowCompletion.ActualFiber
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein
noncomputable local instance rayUnitsFintype : Fintype ActualEisensteinCubic.Oˣ := by
  letI : Finite ActualEisensteinCubic.Oˣ:=PrimaryIdealUnitReindex.finite_units
  exact Fintype.ofFinite _

variable (q:ℕ) (hq:q≠0) (m:ActualEisensteinCubic.O) (hm:m≠0)
    (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hF:Squarefree F)
    (hrows:∀I∈rows,I≠0) (v:ActualEisensteinCubic.Oˣ)
    [Fintype (ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})]
    [∀h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q},
      Fintype (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).PhaseResidue]

def rowResidue (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (J:RowIndex q m rows R F) :
    (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).PhaseResidue :=
  (data q m hm rows R F hF hrows v J).sourceRowResidue
    (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
    (reflectionConductor_ideal q) h
    (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h)
    (activeSet q hq m hm rows R F hR hF hrows v e J)

def rowAmplitude (Ψ:ActualEisensteinCubic.O→*ℂ) (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q}) (u:ActualEisensteinCubic.Oˣ)
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (n:ℕ) (J:RowIndex q m rows R F) : ℂ :=
  (data q m hm rows R F hF hrows v J).sourceRowScalar
    (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) (reflectionConductor_ideal q) h
    (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h)
    (activeSet q hq m hm rows R F hR hF hrows v e J) Ψ u n*
      residualArgumentPhase (rowResidualPart J.val (maskIdeal q m F)) 1
        (columnDivisor q m R F e 1) (columnDivisor q m R F e 2)

omit [∀ h : ActualEisensteinCubic.O ⧸ Ideal.span {reflectionConductor q},
  Fintype (fixedFourierGeometry (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) h).PhaseResidue] in
lemma rowScalar_eq_ite (Ψ:ActualEisensteinCubic.O→*ℂ)
    (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q}) (u:ActualEisensteinCubic.Oˣ)
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (n:ℕ) (J:RowIndex q m rows R F)
    (rho:(fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).PhaseResidue) :
    rowScalar q hq m hm rows R F hR hF hrows v Ψ (⟨h,rho,u⟩,e) n J=
      if rho=rowResidue q hq m hm rows R F hR hF hrows v h e J then
        rowAmplitude q hq m hm rows R F hR hF hrows v Ψ h u e n J else 0 := rfl

theorem sum_rowScalar_phase_mul (Ψ:ActualEisensteinCubic.O→*ℂ)
    (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q}) (u:ActualEisensteinCubic.Oˣ)
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (n:ℕ) (J:RowIndex q m rows R F)
    (weight:(fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).PhaseResidue → ℂ) :
    (∑rho:(fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).PhaseResidue,
      rowScalar q hq m hm rows R F hR hF hrows v Ψ (⟨h,rho,u⟩,e) n J*weight rho)=
      rowAmplitude q hq m hm rows R F hR hF hrows v Ψ h u e n J*
        weight (rowResidue q hq m hm rows R F hR hF hrows v h e J) := by
  exact (data q m hm rows R F hF hrows v J).sum_selectedSourceRowScalar_mul
    (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) (reflectionConductor_ideal q) h
    (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h)
    (activeSet q hq m hm rows R F hR hF hrows v e J) Ψ u n
    (rowResidualPart J.val (maskIdeal q m F))
    (columnDivisor q m R F e 1) (columnDivisor q m R F e 2) weight

theorem sum_rowScalar_fixedRays (Ψ:ActualEisensteinCubic.O→*ℂ)
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (n:ℕ) (J:RowIndex q m rows R F)
    (weight:FixedReflectionRay (reflectionConductor q) (reflectionConductor_ne_zero q hq) → ℂ) :
    (∑ray:FixedReflectionRay (reflectionConductor q) (reflectionConductor_ne_zero q hq),
      rowScalar q hq m hm rows R F hR hF hrows v Ψ (ray,e) n J*weight ray)=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q},∑u:ActualEisensteinCubic.Oˣ,
        rowAmplitude q hq m hm rows R F hR hF hrows v Ψ h u e n J*
          weight ⟨h,rowResidue q hq m hm rows R F hR hF hrows v h e J,u⟩ := by
  rw [sum_fixedReflectionRay]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  exact sum_rowScalar_phase_mul q hq m hm rows R F hR hF hrows v Ψ h u e n J _

theorem sum_rowScalar_fixedRayFin (Ψ:ActualEisensteinCubic.O→*ℂ)
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (n:ℕ) (J:RowIndex q m rows R F)
    (weight:Fin (fixedReflectionRayCount (reflectionConductor q) (reflectionConductor_ne_zero q hq)) → ℂ) :
    (∑i:Fin (fixedReflectionRayCount (reflectionConductor q) (reflectionConductor_ne_zero q hq)),
      rowScalar q hq m hm rows R F hR hF hrows v Ψ
        ((fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq)).symm i,e)
        n J*weight i)=
      ∑h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q},∑u:ActualEisensteinCubic.Oˣ,
        rowAmplitude q hq m hm rows R F hR hF hrows v Ψ h u e n J*
          weight (fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq)
            ⟨h,rowResidue q hq m hm rows R F hR hF hrows v h e J,u⟩) := by
  calc
    _=(∑ray:FixedReflectionRay (reflectionConductor q) (reflectionConductor_ne_zero q hq),
      rowScalar q hq m hm rows R F hR hF hrows v Ψ (ray,e) n J*
        weight (fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq) ray)):=by
      symm
      apply Fintype.sum_equiv (fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq))
      intro ray
      simp only [Equiv.symm_apply_apply]
    _=_:=sum_rowScalar_fixedRays q hq m hm rows R F hR hF hrows v Ψ e n J _

end CanonicalRowCompletion.ActualFiber

namespace CompletedGauss
open ActualEisensteinCubic

theorem hasExactCompletedModels_of_representative_identity
    (rays:ℕ) (rows:Finset (Ideal ActualEisensteinCubic.O)) (K X ρ q levelBound:ℝ)
    (F Q:Ideal ActualEisensteinCubic.O) (W:ℝ→ℂ) (Ψ:Ideal ActualEisensteinCubic.O→ActualEisensteinCubic.O→*ℂ) (scale:ℂ)
    (model:∀I:Ideal ActualEisensteinCubic.O,I∈rows→ReflectedFiberData rays levelBound K I F Q)
    (hmodel:∀(I:Ideal ActualEisensteinCubic.O) (hI:I∈rows),∀J∈representativeRowFiber rows I Q,
      completedT (Ψ J) W X=scale*(model I hI).idealValue W X ρ q (rowResidualPart J Q)) :
    HasExactCompletedModels rays rows K X ρ q levelBound F Q W Ψ scale := by
  intro A hA T hT hnonempty
  obtain ⟨I,hI⟩:=hnonempty
  obtain ⟨hIrows,hIA,hIT⟩:=Finset.mem_filter.mp hI
  refine ⟨I,hI,model I hIrows,?_⟩
  intro J hJ
  apply hmodel I hIrows J
  simpa only [representativeRowFiber,hIA,hIT] using hJ

end CompletedGauss

open scoped BigOperators Classical ContDiff

namespace CanonicalRowCompletion.ActualFiber
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein CubicJacobiGlobal

variable (q:ℕ) (hq:q≠0) (m:ActualEisensteinCubic.O) (hm:m≠0)
    (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hF:Squarefree F)
    (hrows:∀I∈rows,I≠0) (v:ActualEisensteinCubic.Oˣ)
variable [Fintype (ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})]

noncomputable def sourcePrimeSet (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (J:RowIndex q m rows R F) :
    Finset (FreePrimeIndex (data q m hm rows R F hF hrows v J).movingIdeal (freeConductor q)) :=
  completeActiveSet (splitIndex q hq m hm rows R F hR hF hrows v J) B

omit [Fintype (ActualEisensteinCubic.O ⧸ span {reflectionConductor q})] in
lemma sourcePrimeSet_encode (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (e:B→Fin 3) (J:RowIndex q m rows R F) :
    activeSet q hq m hm rows R F hR hF hrows v (encodeReflectionSix ⟨B,e⟩) J=
      sourcePrimeSet q hq m hm rows R F hR hF hrows v B J := by
  unfold activeSet sourcePrimeSet
  rw [reflectionSixSupport_encode]

noncomputable abbrev sourceStratum
    (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})
    (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (J:RowIndex q m rows R F) :=
  (data q m hm rows R F hF hrows v J).activeStratum
    (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q) (reflectionConductor_ideal q)
    h (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h)
    (sourcePrimeSet q hq m hm rows R F hR hF hrows v B J)

noncomputable def sourceStratumValue
    (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})
    (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (J:RowIndex q m rows R F) (W:ℝ→ℂ) (X:ℝ) : ℂ := by
  let lengthScale:Ideal ActualEisensteinCubic.O:=(data q m hm rows R F hF hrows v J).movingIdeal
  have hL:Supported lengthScale:=(data q m hm rows R F hF hrows v J).movingSupported
  let A:=sourcePrimeSet q hq m hm rows R F hR hF hrows v B J
  let G:=fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h
  letI : ∀P:sourcePrimeSet q hq m hm rows R F hR hF hrows v B J,
      (Ideal.span {(freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal
        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    fun P=> freePrimaryPrime_maximal _ _ (data q m hm rows R F hF hrows v J).movingSupported P.val
  exact @ControlledStratumArithmetic.smoothedValue A (Finset.Subtype.fintype A)
    _ _ _ _ _ (sourceStratum q hq m hm rows R F hR hF hrows v h B J) _
    (mul_dvd_mul_left 9 G.denominator_dvd)
    (primary_finset_product Finset.univ (fun P:A=> freePrimaryPrime lengthScale (freeConductor q) P.val)
      (fun P _=> freePrimaryPrime_primary lengthScale (freeConductor q) hL P.val))
    G.primary G.shape (fun P=> freePrimaryPrime_ne_zero lengthScale (freeConductor q) hL P.val)
    G.denominator_ne_zero (fun P=> freePrimaryPrime_good lengthScale (freeConductor q) hL P.val)
    (fun P=>(UniqueFactorizationMonoid.normalizedFactors lengthScale).count P.val.val.val % 6) W X

private lemma finset_union_image_decidableEq_eq {α β : Type*} (d₁ d₂ : DecidableEq β)
    (t : Finset β) (f : α → β) (s : Finset α) :
    (letI : DecidableEq β := d₁; t ∪ @Finset.image α β d₁ f s) =
      (letI : DecidableEq β := d₂; t ∪ @Finset.image α β d₂ f s) := by
  cases Subsingleton.elim d₁ d₂
  rfl

theorem completedT_eq_nonresidual_source
    (Ψ:ActualEisensteinCubic.O→*ℂ)
    (hΨ:CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ)
    (hΨnorm:∀n,‖Ψ n‖≤1)
    (J:RowIndex q m rows R F) (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0< lo)
    (hsupp:Function.support W⊆Set.Icc lo hi) (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X) :
    completedT (rowTwist Ψ (maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
      (v.val*ConcretePrimeRowBridge.idealGenerator J.val)) W X=
      thetaDerivativeScalar⁻¹*
        ∑h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q},
          fixedThetaRowCoeff (reflectionConductor q) (reflectionConductor_ne_zero q hq)
            ((data q m hm rows R F hF hrows v J).fixedFactor Ψ (CanonicalCoefficientClass.fixedBaseConductor q)) h*
          ∑B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)),
            FreeReflection.reflectionInactiveStratumWeight R F (maskIdeal q m F) (freeConductor q) B*
              sourceStratumValue q hq m hm rows R F hR hF hrows v h B J W X := by
  let D:=data q m hm rows R F hF hrows v J
  let : ∀P:FreePrimeIndex D.movingIdeal (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}),
      (Ideal.span {(freePrimaryPrime D.movingIdeal
        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) P)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    freePrimaryPrime_maximal D.movingIdeal _ D.movingSupported
  let (A:Finset (FreePrimeIndex D.movingIdeal (freeConductor q))) :
      ∀P:A,(Ideal.span {(freePrimaryPrime D.movingIdeal
        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    fun P=> freePrimaryPrime_maximal D.movingIdeal _ D.movingSupported P.val
  have hJ:J.val≠0:=hrows J.val (Finset.mem_filter.mp J.property).1
  have hz:Ideal.span {v.val*ConcretePrimeRowBridge.idealGenerator J.val}=J.val:=by
    rw [Ideal.span_singleton_mul_left_unit v.isUnit,ConcretePrimeRowBridge.span_idealGenerator]
  have parts:=representativeFiber_parts rows R (maskIdeal q m F) J
  have hsplit:splitIndex q hq m hm rows R F hR hF hrows v J=
      D.primeFiberEquiv R J.val F (freeConductor q) hR hJ hF (maskElement_ne_zero q m hm)
        (ConcretePrimeRowBridge.span_idealGenerator F) hz (mask_bad q m F)
        (residual_coprime_free_base q hq m F J.val) parts.1.symm parts.2.symm := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    cases x <;> rfl
  have hml:lambda∣maskElement q m:=by
    exact ((reflectionExcludedGenerator_bad q).1).trans (dvd_mul_left _ m)
  have hm2:(2:ActualEisensteinCubic.O)∣maskElement q m:=by
    exact ((reflectionExcludedGenerator_bad q).2).trans (dvd_mul_left _ m)
  rw [D.completedT_eq_actualControlledSource (CanonicalCoefficientClass.fixedBaseConductor q)
    (CanonicalCoefficientClass.fixedBaseConductor_ne_zero q hq) (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) (reflectionConductor_ideal q)
    (fun h=> fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h)
    Ψ hΨ hΨnorm hml hm2 W lo hi hlo hsupp hW X hX]
  unfold actualControlledSource
  apply congrArg (fun z:ℂ=> thetaDerivativeScalar⁻¹*z)
  apply Finset.sum_congr rfl
  intro h hh
  apply congrArg (fun z:ℂ=> fixedThetaRowCoeff (reflectionConductor q)
    (reflectionConductor_ne_zero q hq) (D.fixedFactor Ψ (CanonicalCoefficientClass.fixedBaseConductor q)) h*z)
  let weight : Finset (FreePrimeIndex D.movingIdeal (freeConductor q)) → ℂ := fun A =>
    @ControlledStratumArithmetic.smoothedValue A (Finset.Subtype.fintype A)
      _ _ _ _ _ (D.activeStratum (CanonicalCoefficientClass.fixedBaseConductor q)
        (reflectionConductor q) (reflectionConductor_ideal q) h
        (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h) A) _
      (mul_dvd_mul_left 9 (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).denominator_dvd)
      (primary_finset_product Finset.univ (fun P:A=> freePrimaryPrime D.movingIdeal (freeConductor q) P.val)
        (fun P _=> freePrimaryPrime_primary D.movingIdeal (freeConductor q) D.movingSupported P.val))
      (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).primary
      (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).shape
      (fun P=> freePrimaryPrime_ne_zero D.movingIdeal (freeConductor q) D.movingSupported P.val)
      (fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).denominator_ne_zero
      (fun P=> freePrimaryPrime_good D.movingIdeal (freeConductor q) D.movingSupported P.val)
      (fun P=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val.val % 6) W X
  convert D.inactive_source_reindex R J.val F (freeConductor q) hR hJ hF
    (maskElement_ne_zero q m hm) (ConcretePrimeRowBridge.span_idealGenerator F) hz
    (mask_bad q m F) (residual_coprime_free_base q hq m F J.val) parts.1.symm parts.2.symm
    weight using 1
  · apply Finset.sum_congr (by ext A; exact iff_of_true (Finset.mem_univ A) (Finset.mem_univ A))
    intro A hA
    rfl
  · apply Finset.sum_congr (by ext B; exact iff_of_true (Finset.mem_univ B) (Finset.mem_univ B))
    intro B hB
    congr 1
    calc
      sourceStratumValue q hq m hm rows R F hR hF hrows v h B J W X=
          weight (sourcePrimeSet q hq m hm rows R F hR hF hrows v B J):=by
        rfl
      _=_:=by
        apply congrArg weight
        rw [sourcePrimeSet, completeActiveSet, hsplit]
        exact finset_union_image_decidableEq_eq _ _ _ _ _

end CanonicalRowCompletion.ActualFiber

open scoped Classical BigOperators ContDiff

namespace CompletedGauss.FreeReflection
open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve

lemma fixedRayFiber_branch (c:ActualEisensteinCubic.O) (hc:c≠0) (I F Q Q0:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0)
    (K:ℝ)
    (rayWeight:FixedBranchIndex c hc I Q Q0→ℂ) (hray:∀x,‖rayWeight x‖≤1)
    (rowPhase:FixedBranchIndex c hc I Q Q0→ℕ→idealRange (completedResidualScale K I Q)→ℂ)
    (hrow:∀x m k,‖rowPhase x m k‖≤1)
    (r:FixedReflectionRay c hc) (e:pool I Q Q0→Fin 6) :
    let G:=fixedFourierGeometry c hc r.1
    (fixedRayFiber c hc I F Q Q0 hI hQ K rayWeight hray rowPhase hrow).branch
      (fixedReflectionRayEquiv c hc r,e)=
      sixPhaseFixedCuspBranch I F Q Q0 hI hQ K (fixedCuspLevelBound c) G.levelScale
        G.levelScale_pos (G.levelScale_le hc) e G.shape.index r.2.2
        (G.staticPhase r.2.1 r.2.2) (G.staticPhase_norm_le_one r.2.1 r.2.2)
        (rowPhase (r,e)) (hrow (r,e)) := by
  let f : FixedReflectionRay c hc → ReflectedBranchData (fixedCuspLevelBound c) K I F Q := fun t =>
    let G:=fixedFourierGeometry c hc t.1
    sixPhaseFixedCuspBranch I F Q Q0 hI hQ K (fixedCuspLevelBound c) G.levelScale
      G.levelScale_pos (G.levelScale_le hc) e G.shape.index t.2.2
      (G.staticPhase t.2.1 t.2.2) (G.staticPhase_norm_le_one t.2.1 t.2.2)
      (rowPhase (t,e)) (hrow (t,e))
  change f ((fixedReflectionRayEquiv c hc).symm ((fixedReflectionRayEquiv c hc) r))=f r
  exact congrArg f ((fixedReflectionRayEquiv c hc).symm_apply_apply r)

theorem fixedRayFiberFromRows_branch_value
    (c:ActualEisensteinCubic.O) (hc:c≠0) (rows:Finset (Ideal ActualEisensteinCubic.O))
    (I F Q Q0:Ideal ActualEisensteinCubic.O) (hI:I≠0) (hQ:Q≠0) (K:ℝ)
    (scalar:(FixedBranchIndex c hc I Q Q0×ℕ) → representativeRowFiber rows I Q → ℂ)
    (hscalar:∀a J,‖scalar a J‖≤1)
    (hbad:∀P∈fixedBadPrimes,P∣Q)
    (hrows:∀J∈rows,J≠0 ∧ (Ideal.absNorm J:ℝ)≤ K)
    (J:representativeRowFiber rows I Q) (r:FixedReflectionRay c hc)
    (e:pool I Q Q0→Fin 6)
    (W:ℝ→ℂ) (a b:ℝ) (ha:0< a) (hsupp:Function.support W⊆Set.Icc a b)
    (hW:ContDiff ℝ ∞ W) (X ρ q:ℝ) (hX:0< X) (hρ:0<ρ) (hq:1< q)
    (hK:0< completedResidualScale K I Q)
    (hk:completedResidualScale K I Q/2≤
      (Ideal.absNorm (fiberResidualIndex rows I Q K hbad hrows J).val:ℝ)) :
    let G:=fixedFourierGeometry c hc r.1
    let d:=(fixedRayFiberFromRows c hc rows I F Q Q0 hI hQ K scalar hscalar).branch
      (fixedReflectionRayEquiv c hc r,e)
    let A:=reflectionExtractedDivisor (fun P:d.primes=> P.val)
      (fun P=> completedLocalExponent I F P.val) d.label 1
    let B:=reflectionExtractedDivisor (fun P:d.primes=> P.val)
      (fun P=> completedLocalExponent I F P.val) d.label 2
    d.value W X ρ q (fiberResidualIndex rows I Q K hbad hrows J)=
      d.rawValue (fun m n b=> G.array r.2.1 r.2.2 m (A*n) (B*b))
        (fun m _=> scalar ((r,e),m) J) W X ρ q (fiberResidualIndex rows I Q K hbad hrows J) := by
  let G:=fixedFourierGeometry c hc r.1
  let σ:ℕ→idealRange (completedResidualScale K I Q)→ℂ:=
    fun m=> extendFiberRowScalar rows I Q K scalar ((r,e),m)
  have hσ:∀m k,‖σ m k‖≤1:=fun m=> extendFiberRowScalar_norm_le_one rows I Q K scalar hscalar ((r,e),m)
  have hb:=fixedRayFiber_branch c hc I F Q Q0 hI hQ K (fun _=>1) (by intro x;simp)
    (fun x m=> extendFiberRowScalar rows I Q K scalar (x,m))
    (fun x m=> extendFiberRowScalar_norm_le_one rows I Q K scalar hscalar (x,m)) r e
  change (fixedRayFiberFromRows c hc rows I F Q Q0 hI hQ K scalar hscalar).branch _=_ at hb
  let P (d : ReflectedBranchData (fixedCuspLevelBound c) K I F Q) : Prop :=
    let A := reflectionExtractedDivisor (fun P : d.primes => P.val)
      (fun P => completedLocalExponent I F P.val) d.label 1
    let B := reflectionExtractedDivisor (fun P : d.primes => P.val)
      (fun P => completedLocalExponent I F P.val) d.label 2
    d.value W X ρ q (fiberResidualIndex rows I Q K hbad hrows J) =
      d.rawValue (fun m n b => G.array r.2.1 r.2.2 m (A * n) (B * b))
        (fun m _ => scalar ((r, e), m) J) W X ρ q
        (fiberResidualIndex rows I Q K hbad hrows J)
  apply Eq.mpr (congrArg P hb)
  dsimp only [P]
  rw [G.sixPhaseFixedCuspBranch_value_eq_geometric_rawValue I F Q Q0 hI hQ K
    (fixedCuspLevelBound c) (G.levelScale_le hc) e r.2.1 r.2.2 σ hσ
    W a b ha hsupp hW X ρ q hX hρ hq hK (fiberResidualIndex rows I Q K hbad hrows J) hk]
  apply ReflectedBranchData.rawValue_congr_phase_at
  intro m
  exact extendFiberRowScalar_at_original rows I Q K hbad hrows scalar ((r,e),m) J

end CompletedGauss.FreeReflection

open scoped BigOperators Classical ContDiff

namespace CanonicalRowCompletion.ActualFiber
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein
variable (q:ℕ) (hq:q≠0) (m:ActualEisensteinCubic.O) (hm:m≠0)
    (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hF:Squarefree F)
    (hrows:∀I∈rows,I≠0) (v:ActualEisensteinCubic.Oˣ)
variable [Fintype (ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})]

omit [Fintype (ActualEisensteinCubic.O ⧸ span {reflectionConductor q})] in
lemma columnDivisor_ne_zero
    (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6) (side:Fin 3) :
    columnDivisor q m R F e side≠0 := by
  let : ∀P:FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e,
      P.val.IsMaximal:=fun P=> FreeReflection.pool_maximal R (maskIdeal q m F) (freeConductor q)
        ⟨P.val,FreeReflection.reflectionActivePool_subset R (maskIdeal q m F) (freeConductor q) e P.property⟩
  exact reflectionExtractedDivisor_ne_zero
    (fun P:FreeReflection.reflectionActivePool R (maskIdeal q m F) (freeConductor q) e=> P.val)
    (fun P=> NeZero.ne P.val) _ _ _

theorem reflectedFiber_branch_exact
    (K:ℝ) (Ψ:ActualEisensteinCubic.O→*ℂ) (hΨ:∀n,‖Ψ n‖≤1)
    (hbound:∀I∈rows,(Ideal.absNorm I:ℝ)≤ K)
    (J:RowIndex q m rows R F)
    (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})
    (rho:(fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h).PhaseResidue)
    (u:ActualEisensteinCubic.Oˣ) (e:FreeReflection.pool R (maskIdeal q m F) (freeConductor q) → Fin 6)
    (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0< lo) (hsupp:Function.support W⊆Set.Icc lo hi)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0< X)
    (hK:0< completedResidualScale K R (maskIdeal q m F))
    (hk:completedResidualScale K R (maskIdeal q m F)/2≤
      (Ideal.absNorm (rowResidualPart J.val (maskIdeal q m F)):ℝ)) :
    let D:=data q m hm rows R F hF hrows v J
    let A:=activeSet q hq m hm rows R F hR hF hrows v e J
    let G:=fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h
    let S:=D.activeStratum (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
      (reflectionConductor_ideal q) h G A
    let E:=activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J
    letI : ∀P:A,(Ideal.span {(freePrimaryPrime D.movingIdeal (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
      fun P=> freePrimaryPrime_maximal _ _ D.movingSupported P.val
    let hp:=fun P:A=> freePrimaryPrime_ne_zero _ _ D.movingSupported P.val
    let hg:=fun P:A=> freePrimaryPrime_good _ _ D.movingSupported P.val
    let j:=fun P:A=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val.val % 6
    let ray:FixedReflectionRay (reflectionConductor q) (reflectionConductor_ne_zero q hq):=⟨h,rho,u⟩
    let d:=(reflectedFiber q hq m hm rows R F hR hF hrows v K Ψ hΨ).branch
      (fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq) ray,e)
    let k:=fiberResidualIndex rows R (maskIdeal q m F) K (mask_bad q m F)
      (fun I hI=>⟨hrows I hI,hbound I hI⟩) J
    let dN:=columnDivisor q m R F e 1
    let dB:=columnDivisor q m R F e 2
    let hdN:=columnDivisor_ne_zero q m R F e 1
    let hdB:=columnDivisor_ne_zero q m R F e 2
    4*d.value W X 1 completedRamifiedStep k=
      if rho=D.sourceRowResidue (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
        (reflectionConductor_ideal q) h G A then
        fixedThetaRowCoeff (reflectionConductor q) (reflectionConductor_ne_zero q hq)
          (D.fixedFactor Ψ (CanonicalCoefficientClass.fixedBaseConductor q)) h*
        G.shape.stratumShapeFactor (G.c0*∏P:A,freePrimaryPrime D.movingIdeal (freeConductor q) P.val)*
        ∑'x:ℕ×NonzeroDualIdeal×NonzeroDualIdeal,
          @FixedFourierGeometry.stratumBranchTerm _ _ G A (Finset.Subtype.fintype A) _ _ S _ hp hg j u
            (residualLabelVia E (FreeReflection.reflectionActiveLabel R (maskIdeal q m F) (freeConductor q) e))
            W X (nonzeroDualDilation dN dB hdN hdB x)
      else 0 := by
  let D:=data q m hm rows R F hF hrows v J
  let A:=activeSet q hq m hm rows R F hR hF hrows v e J
  let G:=fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h
  let S:=D.activeStratum (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
    (reflectionConductor_ideal q) h G A
  let E:=activeModelPrimeEquiv q hq m hm rows R F hR hF hrows v e J
  let : ∀P:A,(Ideal.span {(freePrimaryPrime D.movingIdeal (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    fun P=> freePrimaryPrime_maximal _ _ D.movingSupported P.val
  let hp:=fun P:A=> freePrimaryPrime_ne_zero _ _ D.movingSupported P.val
  let hg:=fun P:A=> freePrimaryPrime_good _ _ D.movingSupported P.val
  let j:=fun P:A=>(UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val.val % 6
  let ray:FixedReflectionRay (reflectionConductor q) (reflectionConductor_ne_zero q hq):=⟨h,rho,u⟩
  let k:=fiberResidualIndex rows R (maskIdeal q m F) K (mask_bad q m F)
    (fun I hI=>⟨hrows I hI,hbound I hI⟩) J
  let scalar:(FreeReflection.FixedBranchIndex (reflectionConductor q) (reflectionConductor_ne_zero q hq)
      R (maskIdeal q m F) (freeConductor q)×ℕ) → RowIndex q m rows R F → ℂ:=fun a J=> rowScalar q hq m hm rows R F hR hF hrows v Ψ a.1 a.2 J
  have hscalar:∀a J,‖scalar a J‖≤1:=fun a J=> rowScalar_norm q hq m hm rows R F hR hF hrows v Ψ hΨ a.1 a.2 J
  let σ:ℕ→idealRange (completedResidualScale K R (maskIdeal q m F))→ℂ:=
    fun n=> extendFiberRowScalar rows R (maskIdeal q m F) K scalar ((ray,e),n)
  have hσ:∀n k,‖σ n k‖≤1:=fun n=> extendFiberRowScalar_norm_le_one rows R (maskIdeal q m F)
    K scalar hscalar ((ray,e),n)
  let d:=FreeReflection.sixPhaseFixedCuspBranch R F (maskIdeal q m F) (freeConductor q) hR
    (maskIdeal_ne_zero q m hm F hF.ne_zero) K (fixedCuspLevelBound (reflectionConductor q))
    G.levelScale G.levelScale_pos (G.levelScale_le (reflectionConductor_ne_zero q hq))
    e G.shape.index u (G.staticPhase rho u) (G.staticPhase_norm_le_one rho u) σ hσ
  have hb:=FreeReflection.fixedRayFiber_branch (reflectionConductor q) (reflectionConductor_ne_zero q hq)
    R F (maskIdeal q m F) (freeConductor q) hR (maskIdeal_ne_zero q m hm F hF.ne_zero) K
    (fun _=>1) (by intro;simp)
    (fun x n=> extendFiberRowScalar rows R (maskIdeal q m F) K scalar (x,n))
    (fun x n=> extendFiberRowScalar_norm_le_one rows R (maskIdeal q m F) K scalar hscalar (x,n)) ray e
  change (reflectedFiber q hq m hm rows R F hR hF hrows v K Ψ hΨ).branch
    (fixedReflectionRayEquiv (reflectionConductor q) (reflectionConductor_ne_zero q hq) ray,e)=d at hb
  dsimp only
  rw [hb]
  let dN:=columnDivisor q m R F e 1
  let dB:=columnDivisor q m R F e 2
  let η:=fun n I J=> G.array rho u n (dN*I) (dB*J)
  let τ:=fun n (l:idealRange (completedResidualScale K R (maskIdeal q m F)))=>
    @ControlledStratumArithmetic.modelRowPhase A (Finset.Subtype.fintype A) _ _ _ _ _ S _ G.shape hp hg j u n*residualArgumentPhase l.val 1 dN dB
  let weight:=fixedThetaRowCoeff (reflectionConductor q) (reflectionConductor_ne_zero q hq)
      (D.fixedFactor Ψ (CanonicalCoefficientClass.fixedBaseConductor q)) h*
    G.shape.stratumShapeFactor (G.c0*∏P:A,freePrimaryPrime D.movingIdeal (freeConductor q) P.val)
  have hraw:d.value W X 1 completedRamifiedStep k=d.rawValue η σ W X 1 completedRamifiedStep k:=by
    exact G.sixPhaseFixedCuspBranch_value_eq_geometric_rawValue R F (maskIdeal q m F) (freeConductor q)
      hR (maskIdeal_ne_zero q m hm F hF.ne_zero) K (fixedCuspLevelBound (reflectionConductor q))
      (G.levelScale_le (reflectionConductor_ne_zero q hq)) e rho u σ hσ
      W lo hi hlo hsupp hW X 1 completedRamifiedStep hX (by norm_num) completedRamifiedStep_gt_one hK k hk
  rw [hraw]
  have hσrow (n:ℕ):σ n k=rowScalar q hq m hm rows R F hR hF hrows v Ψ (ray,e) n J:=
    extendFiberRowScalar_at_original rows R (maskIdeal q m F) K (mask_bad q m F)
      (fun I hI=>⟨hrows I hI,hbound I hI⟩) scalar ((ray,e),n) J
  by_cases hphase:rho=D.sourceRowResidue (CanonicalCoefficientClass.fixedBaseConductor q)
    (reflectionConductor q) (reflectionConductor_ideal q) h G A
  · rw [ite_eq_left hphase]
    have hσmatch (n:ℕ):σ n k=weight*τ n k := by
      rw [hσrow]
      change (if rho=D.sourceRowResidue (CanonicalCoefficientClass.fixedBaseConductor q)
        (reflectionConductor q) (reflectionConductor_ideal q) h G A then
        D.sourceRowScalar (CanonicalCoefficientClass.fixedBaseConductor q) (reflectionConductor q)
          (reflectionConductor_ne_zero q hq) (reflectionConductor_ideal q) h G A Ψ u n*
            residualArgumentPhase k.val 1 dN dB else 0)=_
      rw [ite_eq_left hphase]
      dsimp only [GoodMaskRowData.sourceRowScalar,weight,τ]
      change (weight*@ControlledStratumArithmetic.modelRowPhase A (Finset.Subtype.fintype A) _ _ _ _ _ S _ G.shape hp hg j u n)*residualArgumentPhase k.val 1 dN dB=
        weight*(@ControlledStratumArithmetic.modelRowPhase A (Finset.Subtype.fintype A) _ _ _ _ _ S _ G.shape hp hg j u n*residualArgumentPhase k.val 1 dN dB)
      exact mul_assoc _ _ _
    rw [d.rawValue_congr_phase_at η σ (fun n l=> weight*τ n l) W X 1 completedRamifiedStep k hσmatch,
      d.rawValue_mul_phase_at η τ W X 1 completedRamifiedStep k (fun _=> weight)]
    have hterm:=@FixedFourierGeometry.stratumBranchTerm_tsum_eq_rawValue_at_row _ _ G A
      (Finset.Subtype.fintype A) _ _ S _ hp hg j _ _ _ _ _ d hK k E
      (fun P=> activeModelPrimeEquiv_span q hq m hm rows R F hR hF hrows v e J (Sum.inl P))
      (fun P=> activeModelPrimeEquiv_span q hq m hm rows R F hR hF hrows v e J (Sum.inr P))
      (fun P=> activeModelPrimeEquiv_exponent q hq m hm rows R F hR hF hrows v e J (Sum.inl P))
      (fun P=> activeModelPrimeEquiv_exponent q hq m hm rows R F hR hF hrows v e J (Sum.inr P)) rfl u W X
    have harr:η=fun n I J=> G.array
        (Ideal.Quotient.mk _ (-(@ControlledStratumArithmetic.matrix A (Finset.Subtype.fintype A) _ _ _ _ _ S (fun _=>1) 1 1)*(@ControlledStratumArithmetic.U A (Finset.Subtype.fintype A) _ _ _ _ _ S))) u n (dN*I) (dB*J):=by
      dsimp only [η]
      rw [hphase]
      rfl
    rw [harr]
    calc
      _=weight*(4*d.rawValue
          (fun n I J=> G.array (Ideal.Quotient.mk _ (-(@ControlledStratumArithmetic.matrix A (Finset.Subtype.fintype A) _ _ _ _ _ S (fun _=>1) 1 1)*(@ControlledStratumArithmetic.U A (Finset.Subtype.fintype A) _ _ _ _ _ S))) u n (dN*I) (dB*J))
          τ W X 1 completedRamifiedStep k):=by ring
      _=_:=congrArg (fun z:ℂ=> weight*z) hterm.symm
  · rw [ite_eq_right hphase]
    have hσzero (n:ℕ):σ n k=0 := by
      rw [hσrow]
      change (if rho=D.sourceRowResidue (CanonicalCoefficientClass.fixedBaseConductor q)
        (reflectionConductor q) (reflectionConductor_ideal q) h G A then _ else 0)=0
      rw [ite_eq_right hphase]
    rw [d.rawValue_congr_phase_at η σ (fun _ _=>0) W X 1 completedRamifiedStep k hσzero,
      d.rawValue_zero_phase η W X 1 completedRamifiedStep k,mul_zero]

end CanonicalRowCompletion.ActualFiber

open scoped Classical

namespace CanonicalRowCompletion
open ActualEisensteinCubic CompletedGauss CubicEisenstein CanonicalCoefficientClass

theorem dirichletTarget_of_reflection_shells
    (hmodels:∀(q₀:ℕ) [NeZero q₀] (χ:DirichletCharacter ℂ q₀),
      ∃(rays:ℕ) (scale:ℂ),
        HasFixedShellModels (reflectionExcludedPrimes q₀) (initialBase χ)
          rays scale 1 completedRamifiedStep (fixedCuspLevelBound (reflectionConductor q₀))) :
    ShortDraft.DirichletTarget := by
  apply dirichletTarget_of_theta_models
  intro q₀ hq₀ χ
  obtain ⟨rays,scale,hm⟩:=hmodels q₀ χ
  refine ⟨reflectionExcludedPrimes q₀,reflectionExcludedPrimes_bad q₀,
    reflectionExcludedPrimes_prime q₀,1,completedRamifiedStep,
    fixedCuspLevelBound (reflectionConductor q₀),by norm_num,
    completedRamifiedStep_gt_one,reflectionLevelBound_ge_one q₀ (NeZero.ne q₀),?_⟩
  exact hasCanonicalThetaModels_of_fixed_shell_models
    (reflectionExcludedPrimes q₀) (initialBase χ) rays scale 1 completedRamifiedStep
    (fixedCuspLevelBound (reflectionConductor q₀)) hm

end CanonicalRowCompletion

namespace ShortDraft

theorem zeta_nonvanishing_of_dirichletTarget (h:DirichletTarget)
    (s:ℂ) (hs:(23/24:ℝ)< s.re) (hs1:s≠1) : riemannZeta s≠0 := by
  have he:=h 1 (1:DirichletCharacter ℂ 1) s hs (by simp only [true_and]; exact hs1)
  simpa only [DirichletCharacter.LFunction_modOne_eq] using he

end ShortDraft

open scoped BigOperators Classical ContDiff

namespace CanonicalRowCompletion.ActualFiber
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve CubicEisenstein CubicJacobiGlobal
variable (q:ℕ) (hq:q≠0) (m:ActualEisensteinCubic.O) (hm:m≠0)
    (rows:Finset (Ideal ActualEisensteinCubic.O)) (R F:Ideal ActualEisensteinCubic.O) (hR:R≠0) (hF:Squarefree F)
    (hrows:∀I∈rows,I≠0) (v:ActualEisensteinCubic.Oˣ)
variable [Fintype (ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})]

def sourceDivisor (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (l:B→Fin 3) (side:Fin 3) : Ideal ActualEisensteinCubic.O :=
  reflectionExtractedDivisor (fun b:B=> b.val.val) (fun b=> completedLocalExponent R F b.val.val) l side

omit [Fintype (ActualEisensteinCubic.O ⧸ span {reflectionConductor q})] in
lemma sourceDivisor_ne_zero (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (l:B→Fin 3) (side:Fin 3) : sourceDivisor q m R F B l side≠0 := by
  have hn (b:B):b.val.val≠0:=by
    let : b.val.val.IsMaximal:=FreeReflection.pool_maximal R (maskIdeal q m F) (freeConductor q) b.val
    exact NeZero.ne _
  exact reflectionExtractedDivisor_ne_zero _ hn
    (fun b=> completedLocalExponent R F b.val.val) l side

noncomputable def sourceCompressedTerm
    (h:ActualEisensteinCubic.O⧸Ideal.span {reflectionConductor q})
    (B:Finset (FreeReflection.pool R (maskIdeal q m F) (freeConductor q)))
    (J:RowIndex q m rows R F) (u:ActualEisensteinCubic.Oˣ) (l:B→Fin 3) (W:ℝ→ℂ) (X:ℝ) : ℂ := by
  let lengthScale:Ideal ActualEisensteinCubic.O:=(data q m hm rows R F hF hrows v J).movingIdeal
  have hL:Supported lengthScale:=(data q m hm rows R F hF hrows v J).movingSupported
  let A:=sourcePrimeSet q hq m hm rows R F hR hF hrows v B J
  let G:=fixedFourierGeometry (reflectionConductor q) (reflectionConductor_ne_zero q hq) h
  let E:=selectedActiveEquiv (splitIndex q hq m hm rows R F hR hF hrows v J) B
  letI : ∀P:sourcePrimeSet q hq m hm rows R F hR hF hrows v B J,
      (Ideal.span {(freePrimaryPrime (data q m hm rows R F hF hrows v J).movingIdeal
        (CanonicalCoefficientClass.fixedBaseConductor q*Ideal.span {(72:ActualEisensteinCubic.O)}) P.val)}:Ideal ActualEisensteinCubic.O).IsMaximal:=
    fun P=> freePrimaryPrime_maximal _ _ (data q m hm rows R F hF hrows v J).movingSupported P.val
  exact ∑'x:ℕ×NonzeroDualIdeal×NonzeroDualIdeal,
    @FixedFourierGeometry.stratumBranchTerm _ _ G A (Finset.Subtype.fintype A) _ _
      (sourceStratum q hq m hm rows R F hR hF hrows v h B J) _
      (fun P:A=> freePrimaryPrime_ne_zero lengthScale (freeConductor q) hL P.val)
      (fun P:A=> freePrimaryPrime_good lengthScale (freeConductor q) hL P.val)
      (fun P:A=>(UniqueFactorizationMonoid.normalizedFactors lengthScale).count P.val.val.val % 6)
      u (residualLabelVia E l) W X
      (nonzeroDualDilation (sourceDivisor q m R F B l 1) (sourceDivisor q m R F B l 2)
        (sourceDivisor_ne_zero q m R F B l 1) (sourceDivisor_ne_zero q m R F B l 2) x)

end CanonicalRowCompletion.ActualFiber

end

end OAI
