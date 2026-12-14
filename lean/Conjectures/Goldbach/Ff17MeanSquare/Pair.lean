import Conjectures.Goldbach.FqMonicThreeIrreducibles.CircleMethodPart1

/- SPDX-License-Identifier: Apache-2.0
Adapted from goldbach-proofs cbf0408825ad, FqMonicThreeIrreducibles,
TraceCorePart2 and CircleMethodPart1. Two factors and a binary layer bound. -/
namespace FfBinary
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox FqMonicThree.Jet
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]

def localPair (q : ℕ) (F p : K[X]) : ℝ :=
  if p ∣ F then 1 / ((q : ℝ)^p.natDegree-1) else -1 / ((q : ℝ)^p.natDegree-1)^2
def pairSeries [Finite K] (F : K[X]) (S : Finset K[X]) (D : ℕ) : ℝ :=
  ∑B∈S.powerset.filter (fun B => primeSetDegree B≤D),∏p∈B,localPair (Nat.card K) F p
theorem prime_residue_pair (p F : K[X]) [Fact (Irreducible p)]
    (ψ : AddChar (AdjoinRoot p) ℂ) (hψ : ψ≠1)
    [Finite (AdjoinRoot p)] :
    (unitCharSum ψ 1 / ((Nat.card (AdjoinRoot p)ˣ : ℕ):ℂ))^2 *
      unitCharSum ψ (-(AdjoinRoot.mk p F)) = (localPair (Nat.card K) F p : ℂ) := by
  classical
  let R := AdjoinRoot p
  have hr : Nat.card R=Nat.card K^p.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K:=K)]
    congr 1
    exact (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finrank
  have hpos : 1<Nat.card R := Finite.one_lt_card (α:=R)
  have hn : Nat.card (AdjoinRoot p)ˣ=Nat.card R-1 := Nat.card_units R
  have hn' : ((Nat.card (AdjoinRoot p)ˣ : ℕ):ℂ) = (Nat.card R:ℂ)-1 := by
    rw [hn,Nat.cast_sub (by omega : 1≤Nat.card R),Nat.cast_one]
  have hne : (Nat.card R:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hpos.ne')
  rw [field_unitCharSum ψ hψ 1,field_unitCharSum ψ hψ (-(AdjoinRoot.mk p F)),hn']
  simp only [one_ne_zero,↓reduceIte,neg_eq_zero,AdjoinRoot.mk_eq_zero]
  by_cases h:p∣F
  · simp only [h,↓reduceIte,localPair,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [←Nat.cast_pow,←hr]
    field_simp [hne]; ring
  · simp only [h,↓reduceIte,localPair, Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [←Nat.cast_pow,←hr]
    field_simp [hne]

private theorem unit_shift_at_one {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ) (u:Rˣ) :
    unitCharSum (ψ.mulShift (u:R)) 1=unitCharSum ψ 1 := by
  classical
  let := Fintype.ofFinite Rˣ
  have h := Equiv.sum_comp (Equiv.mulLeft u) (fun v:Rˣ => ψ (v:R))
  change (∑v:Rˣ,ψ ((u:R)*(v:R)))=∑v:Rˣ,ψ (v:R) at h
  simpa only [unitCharSum,mul_one,AddChar.mulShift_apply] using h


theorem all_prim_pair {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (x : R) [Fintype {χ : AddChar R ℂ // χ.IsPrimitive}] :
    (∑χ : {χ : AddChar R ℂ // χ.IsPrimitive},
      (unitCharSum χ.1 1/(Nat.card Rˣ:ℂ))^2*χ.1 x) =
       (unitCharSum ψ 1/(Nat.card Rˣ:ℂ))^2 * unitCharSum ψ x := by
  classical
  let := Fintype.ofFinite Rˣ
  rw [←(primitiveUnitsEquiv ψ hψ).sum_comp (fun χ : {χ : AddChar R ℂ // χ.IsPrimitive} =>
    (unitCharSum χ.1 1/(Nat.card Rˣ:ℂ))^2*χ.1 x)]
  change (∑u:Rˣ,(unitCharSum (ψ.mulShift (u:R)) 1/(Nat.card Rˣ:ℂ))^2*(ψ.mulShift (u:R)) x)=_
  simp_rw [unit_shift_at_one]
  change (∑u:Rˣ, _* ψ ((u:R)*x))=_*(∑u:Rˣ,ψ ((u:R)*x))
  rw [Finset.mul_sum]
theorem ringProduct_prim_pair {ι R : Type*} [Fintype ι] [CommRing R] [Finite R] {T : ι → Type*}
    [∀i,CommRing (T i)] [∀i,Finite (T i)] (e : R ≃+* ((i:ι) → T i)) (ψ : ∀i,AddChar (T i) ℂ)
    (hψ : ∀i,(ψ i).IsPrimitive) (x : R) [Fintype {χ : AddChar R ℂ // χ.IsPrimitive}] :
    (∑χ : {χ : AddChar R ℂ // χ.IsPrimitive},
      (unitCharSum χ.1 1/(Nat.card Rˣ:ℂ))^2*χ.1 x) =
      ∏i,(unitCharSum (ψ i) 1/(Nat.card (T i)ˣ:ℂ))^2*unitCharSum (ψ i) ((e x) i) := by
  classical
  let _ (i:ι) : Fintype (T i)ˣ := Fintype.ofFinite _
  have ec := (Units.mapEquiv e.toMulEquiv).toEquiv.trans
    (MulEquiv.piUnits.toEquiv : ((i:ι) → T i)ˣ ≃ ((i:ι) → (T i)ˣ))
  have hc : Nat.card Rˣ=∏i,Nat.card (T i)ˣ := by
    rw [Nat.card_congr ec,Nat.card_pi]
  let φ := (piChar ψ).compAddMonoidHom e.toAddMonoidHom
  have hφ := primitive_equiv e (piChar ψ) (piChar_primitive ψ hψ)
  rw [all_prim_pair φ hφ,unitCharSum_equiv,unitCharSum_equiv,map_one,unitCharSum_pi,unitCharSum_pi,hc,Nat.cast_prod,
    Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_div_distrib]
  rfl
variable [Finite K]

private theorem finiteResidue (g : K[X]) (hg : g≠0) : Finite (AdjoinRoot g) :=
  Finite.of_equiv (Fin g.natDegree → K) (AdjoinRoot.powerBasis hg).basis.equivFun.toEquiv.symm


noncomputable def pairContrib (F g : K[X]) (hg : g.Monic) : ℂ := by
  let := finiteResidue g hg.ne_zero
  let := Fintype.ofFinite (AdjoinRoot g)
  let := Fintype.ofFinite {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive}
  exact ∑χ : {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive},
    (unitCharSum χ.1 1/(Nat.card (AdjoinRoot g)ˣ:ℂ))^2*χ.1 (-(AdjoinRoot.mk g F))


theorem pairContrib_form_iff (F g : K[X]) (hg : g.Monic) (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    let R := AdjoinRoot g
    letI := finiteResidue g hg.ne_zero
    letI : Finite (R→ₗ[K] K) := Finite.of_injective (fun B:R→ₗ[K] K => (B:R→K)) DFunLike.coe_injective
    letI := Fintype.ofFinite {B : R→ₗ[K] K // ∀r:K[X], AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0}
    (∑ B : {B : R →ₗ[K] K // ∀r:K[X], AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0},
      (unitCharSum (ψ.compAddMonoidHom B.1.toAddMonoidHom) 1/(Nat.card Rˣ:ℂ))^2 *
        ψ (-B.1 (AdjoinRoot.mk g F))) = pairContrib F g hg := by
  classical
  dsimp only
  let := finiteResidue g hg.ne_zero
  let := Fintype.ofFinite (AdjoinRoot g)
  let := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : Finite (AdjoinRoot g →ₗ[K] K) := Finite.of_injective (fun B : AdjoinRoot g →ₗ[K] K => (B:AdjoinRoot g→K)) DFunLike.coe_injective
  let := Fintype.ofFinite {B : AdjoinRoot g →ₗ[K] K // ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0}
  let := Fintype.ofFinite {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive}
  let e := (Equiv.subtypeEquivRight (fun B:AdjoinRoot g →ₗ[K] K => (formNondeg_quotient g B).symm)).trans (primitiveFormEquiv ψ hψ)
  have h := Equiv.sum_comp e (fun χ : {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive} =>
    (unitCharSum χ.1 1/(Nat.card (AdjoinRoot g)ˣ:ℂ))^2*χ.1 (-(AdjoinRoot.mk g F)))
  change (∑ B : {B : AdjoinRoot g →ₗ[K] K // ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0},
    _*ψ (-B.1 (AdjoinRoot.mk g F))) =_
  unfold pairContrib
  rw [←h]
  apply Finset.sum_congr rfl;intro B _
  change _*ψ (-B.1 (AdjoinRoot.mk g F))= _*ψ (B.1 (-(AdjoinRoot.mk g F)))
  rw [B.1.map_neg]
  rfl

theorem pairContrib_nonsquarefree (F g : K[X]) (hg : g.Monic) (hs : ¬ Squarefree g) :
    pairContrib F g hg=0 := by
  classical
  obtain ⟨p,hi,hd⟩ : ∃p:K[X], Irreducible p ∧ p^2∣g := by
    by_contra! hf
    exact hs ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hg.ne_zero).mpr (fun p hp => by simpa [pow_two] using hf p hp))
  let := finiteResidue g hg.ne_zero
  unfold pairContrib
  apply Finset.sum_eq_zero;intro χ _
  rw [nonsquarefree_residue_first_zero g p hg.ne_zero hi hd χ.1 χ.2]
  simp


theorem pairContrib_sqfreeProduct (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hm : (primeSetPoly S).Monic) :
    pairContrib F (primeSetPoly S) hm = ∏p∈S,(localPair (Nat.card K) F p:ℂ) := by
  classical
  let := finiteResidue (primeSetPoly S) hm.ne_zero
  let := Fintype.ofFinite (AdjoinRoot (primeSetPoly S))
  let := Fintype.ofFinite {χ : AddChar (AdjoinRoot (primeSetPoly S)) ℂ // χ.IsPrimitive}
  let _ (p:S) : Fact (Irreducible p.1) := ⟨(hs p.1 p.2).2⟩
  let _ (p:S) : Finite (AdjoinRoot p.1) := finiteResidue p.1 (hs p.1 p.2).1.ne_zero
  have hex (p:S) : ∃χ:AddChar (AdjoinRoot p.1) ℂ,χ≠1 := by
    obtain ⟨φ,hφ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:AdjoinRoot p.1)≠0)
    exact ⟨φ,AddChar.ne_one_iff.mpr ⟨_,hφ⟩⟩
  choose φ hφ using hex
  have he := ringProduct_prim_pair (primeSetCRT S hs) φ (fun p => AddChar.IsPrimitive.of_ne_one (hφ p))
    (-(AdjoinRoot.mk (primeSetPoly S) F))
  change (∑χ : {χ : AddChar (AdjoinRoot (primeSetPoly S)) ℂ // χ.IsPrimitive}, _)=_
  rw [he]
  calc
    _ = ∏p:S,(localPair (Nat.card K) F p.1:ℂ) := by
      apply Finset.prod_congr rfl;intro p _
      simpa only [map_neg,Pi.neg_apply,primeSetCRT_mk] using prime_residue_pair p.1 F (φ p) (hφ p)
    _ = _ := Finset.prod_coe_sort S (fun p => (localPair (Nat.card K) F p:ℂ))
noncomputable def pairWeight (F g : K[X]) : ℂ := if h:g.Monic then pairContrib F g h else 0

omit [Finite K] in
private theorem monic_primeSet {B : Finset K[X]} (hh : PrimeList B) : (primeSetPoly B).Monic :=
  Polynomial.monic_prod_of_monic B id fun p hp => (hh p hp).1


private theorem squarefree_cover (g : K[X]) (hm : g.Monic) (hg : Squarefree g) (D : ℕ) (hd : g.natDegree≤D) :
    ∃ B:Finset K[X], B⊆centrePrimes K D ∧ primeSetDegree B≤D ∧ primeSetPoly B=g := by
  classical
  let B : Finset K[X] := ⟨UniqueFactorizationMonoid.normalizedFactors g,(UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hg⟩
  have hf (p : K[X]) (hp : p∈B) : Irreducible p ∧ p.Monic ∧ p∣g :=
    (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
  have hprod : primeSetPoly B=g := by
    simpa [primeSetPoly,Finset.prod,B] using ((UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self)
  have hdeg : (primeSetPoly B).natDegree=primeSetDegree B :=
    Polynomial.natDegree_prod_of_monic B id fun p hp => (hf p hp).2.1
  refine ⟨B,fun p hp => (mem_centrePrimes_iff D p).mpr ?_,hdeg ▸ hprod ▸ hd,hprod⟩
  exact ⟨(hf p hp).2.1,(hf p hp).1,(natDegree_le_of_dvd (hf p hp).2.2 hm.ne_zero).trans hd⟩


theorem pairEuler (F : K[X]) (D : ℕ) :
    (∑g∈centreModuli K D,pairWeight F g)=(pairSeries F (centrePrimes K D) D:ℂ) := by
  classical
  let S:=centrePrimes K D
  let T:=S.powerset.filter (fun B => primeSetDegree B≤D)
  let V:=T.image primeSetPoly
  have hS : PrimeList S := centrePrimes_primeList D
  have hB (B : Finset K[X]) (hb : B∈T) : PrimeList B :=
    fun p hp => hS p (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1 hp)
  have hv : V⊆centreModuli K D := by
    intro g hg;obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hg
    have hde : (primeSetPoly B).natDegree=primeSetDegree B :=
      Polynomial.natDegree_prod_of_monic B id fun p hp => (hB B hb p hp).1
    exact (mem_centreModuli_iff _ D).mpr ⟨monic_primeSet (hB B hb), hde ▸ (Finset.mem_filter.mp hb).2⟩
  have hrest (g : K[X]) (hg : g∈centreModuli K D) (hout : g∉V) : pairWeight F g=0 := by
    obtain ⟨hm,hd⟩ := (mem_centreModuli_iff g D).mp hg
    have hns : ¬Squarefree g := by
      intro h;obtain ⟨B,hs,hdeg,hp⟩:=squarefree_cover g hm h D hd
      exact hout (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hdeg⟩,hp⟩)
    simpa [pairWeight,hm] using pairContrib_nonsquarefree F g hm hns
  rw [←Finset.sum_subset hv hrest]
  change (∑g∈T.image primeSetPoly,pairWeight F g)=_
  rw [Finset.sum_image (fun B hb C hc he => primeSetPoly_injOn S hS (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 he)]
  unfold pairSeries
  push_cast
  apply Finset.sum_congr rfl
  intro B hb;have h := monic_primeSet (hB B hb)
  simpa [pairWeight,h] using pairContrib_sqfreeProduct F B (hB B hb) h
end
end FfBinary
namespace FfBinary
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox FqMonicThree.Jet
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K]
theorem pair_modulus_sum (D:ℕ) (ψ:AddChar K ℂ) (hψ:ψ≠1) (F:K[X]) (g:ModulusTag K D) :
    letI:=formTagFintype g.1 g.2.1
    (∑B:FormTag g.1, ψ (-(B.1 (AdjoinRoot.mk g.1 F))) *
      (tagMean (D:=D) ⟨g,B⟩ ψ)^2)=pairWeight F g.1 := by
  classical
  let _ : Finite (AdjoinRoot g.1):=Finite.of_equiv (Fin g.1.natDegree→K)
    (AdjoinRoot.powerBasisAux' g.2.1).equivFun.toEquiv.symm
  let _ := residueUnitsFintype g.1 g.2.1
  let _ := formTagFintype g.1 g.2.1
  rw [pairWeight,dite_eq_left g.2.1,←pairContrib_form_iff F g.1 g.2.1 ψ hψ]
  apply Finset.sum_congr rfl
  intro B _
  rw [mul_comm]
  congr 2
  simp [tagMean,finiteMean,unitCharSum,Nat.card_eq_fintype_card]

theorem pair_tag_sum (D:ℕ) (ψ:AddChar K ℂ) (hψ:ψ≠1) (F:K[X]) (Z:ℂ)
    (idZ:∀ [Fintype (CentreTag K D)],Z=∑t:CentreTag K D,ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 F)))*(tagMean t ψ)^2) :
    Z=(pairSeries F (centrePrimes K D) D:ℂ) := by
  classical
  let _:=modulusTagFintype (K:=K) D
  let inst (g:ModulusTag K D):Fintype (FormTag g.1):=formTagFintype g.1 g.2.1
  let _ : (g:ModulusTag K D)→Fintype (FormTag g.1):=inst
  rw [←pairEuler,idZ]
  change (∑t:(g:ModulusTag K D) × FormTag g.1,_)=_
  rw [Fintype.sum_sigma]
  calc
    _ = ∑g:ModulusTag K D,pairWeight F g.1 := Finset.sum_congr rfl fun g _=>
      pair_modulus_sum D ψ hψ F g
    _ = ∑g:↑(centreModuli K D),pairWeight F g.1 :=
      (modulusTagsEquiv (K:=K) D).sum_comp fun g=>pairWeight F g.1
    _ = _ := Finset.sum_coe_sort _ _
end FfBinary
namespace FfBinary
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Finite K]
theorem layer_two (S:Finset K[X]) (hs:PrimeList S) (k:ℕ) (hq:2=Nat.card K) :
    (∑B∈primeLayer S k,layerTotientWeight (Nat.card K) B) ≤
      Real.exp 4 := by
  classical
  let T:=primeLayer S k
  let Q:ℝ:=Nat.card K
  let x:=Q/(Q-1)^2
  let s:=∑p∈S,primeLoss (Nat.card K) p.natDegree
  let w:=layerTotientWeight (K:=K) (Nat.card K)
  have hQ:Q=2:=by dsimp [Q];exact_mod_cast hq.symm
  have hpos:0<Q:=by linarith
  have hQQ:0<Q^k:=pow_pos hpos k
  have hcard:(T.card:ℝ)≤Q^k:=by dsimp [T,Q];exact_mod_cast primeLayer_card_le S hs k
  have hsq (B:Finset K[X]):w B^2=∏p∈B,primeLoss (Nat.card K) p.natDegree:=by
    simp [w,layerTotientWeight,primeLoss,Finset.prod_pow]
  have hmass:(∑B∈T,w B^2)≤Real.exp (2*s)/Q^k:=by
    simp_rw [hsq]
    exact lossLayer_bound S hs k
  have factors:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) w
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at factors
  have hbound:(∑B∈T,w B)^2≤Real.exp s^2:=calc
    _ ≤ (T.card:ℝ)*(∑B∈T,w B^2) := factors
    _ ≤ Q^k*(Real.exp (2*s)/Q^k) := mul_le_mul hcard hmass
      (Finset.sum_nonneg fun _ _=>sq_nonneg _) hQQ.le
    _ = _ := by rw [show 2*s=s+s by ring,Real.exp_add];field_simp
  apply (le_of_sq_le_sq hbound (Real.exp_pos s).le).trans
  apply Real.exp_le_exp.mpr
  refine (prime_loss_second_order S hs).trans ?_
  rw [← hq]
  norm_num
end FfBinary
