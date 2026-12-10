import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Ideal.Quotient.Operations

section

/-! Exact Ramanujan unit mean; the local target factor uses the genuine residue F mod P. -/
namespace FqMonicThree.TracePolynomial
open Polynomial
open scoped BigOperators Classical

noncomputable def unitCharSum {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ) (t : R) : ℂ := by
  let := Fintype.ofFinite Rˣ
  exact ∑u:Rˣ, ψ ((u:R)*t)

theorem field_unitCharSum {R : Type*} [Field R] [Finite R] (ψ : AddChar R ℂ) (hψ : ψ≠1)
    (t : R) : unitCharSum ψ t = if t=0 then (Nat.card R:ℂ)-1 else -1 := by
  classical
  let := Fintype.ofFinite R
  let := Fintype.ofFinite Rˣ
  have hu : unitCharSum ψ t = ∑ x∈Finset.univ.erase (0:R), ψ (x*t) := by
    have h1 : unitCharSum ψ t = ∑x : {x:R // x≠0}, ψ (x.1*t) :=
      (unitsEquivNeZero.sum_comp (fun x : {a:R // a≠0} => ψ (x.1*t)))
    have hsub : (Finset.univ : Finset R).subtype (fun x => x≠0)=Finset.univ := by ext x;simp
    rw [h1,←hsub,Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun x:R => x≠0) (fun x:R => ψ (x*t))]
    congr 1
    ext x; simp [and_comm]
  have hz := (Finset.univ : Finset R).sum_erase_add (fun x => ψ (x*t)) (Finset.mem_univ (0:R))
  rw [←hu,zero_mul,ψ.map_zero_eq_one,AddChar.sum_mulShift t (AddChar.IsPrimitive.of_ne_one hψ)] at hz
  rw [Nat.card_eq_fintype_card]
  split_ifs at hz ⊢ with ht <;> linear_combination hz

/-- Nonzero Frobenius-pairing linear forms give a genuinely primitive complex character, even if
`K` has nonprime order and the chosen base additive character has a kernel. -/
theorem primitive_composed_form {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (B : R →ₗ[K] K) (ψ : AddChar K ℂ) (hψ : ψ≠1)
    (hB : ∀r:R,r≠0 → ∃s:R,B (r*s)≠0) :
    (ψ.compAddMonoidHom B.toAddMonoidHom).IsPrimitive := by
  intro r hr
  obtain ⟨s,hs⟩ := hB r hr
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp hψ
  apply AddChar.ne_one_iff.mpr
  let k : K := a / B (r*s)
  refine ⟨k • s,?_⟩
  change ψ (B (r*(k • s))) ≠ 1
  rw [mul_smul_comm,map_smul,smul_eq_mul]
  simpa [k,hs] using ha

variable {K : Type*} [Field K]

/-- Equal-character unit means at a single prime, with the final target character summed over
 all nonzero shifts.  Character signs match F↦−F and F=0 is expressly allowed. -/
theorem prime_residue_cube (p F : K[X]) [Fact (Irreducible p)]
    (ψ : AddChar (AdjoinRoot p) ℂ) (hψ : ψ≠1)
    [Finite (AdjoinRoot p)] :
    (unitCharSum ψ 1 / ((Nat.card (AdjoinRoot p)ˣ : ℕ):ℂ))^3 *
      unitCharSum ψ (-(AdjoinRoot.mk p F)) = (localSaving (Nat.card K) F p : ℂ) := by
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
  · simp only [h,↓reduceIte,localSaving,primeLoss,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [←Nat.cast_pow,←hr]
    field_simp [hne]
    ring
  · simp only [h,↓reduceIte,localSaving,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [←Nat.cast_pow,←hr]
    field_simp [hne]

/-- The first local mean vanishes whenever a finite ring has a nonzero square-zero element.
The unit group is translated by a nilpotent in an ideal detected by the primitive character. -/
theorem unitCharSum_nilpotent_zero {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ)
    (hψ : ψ.IsPrimitive) (z : R) (hz : z≠0) (hz2 : z^2=0) : unitCharSum ψ 1=0 := by
  classical
  let := Fintype.ofFinite Rˣ
  obtain ⟨s,ht⟩ := AddChar.ne_one_iff.mp (hψ hz)
  let d := z*s
  have hnon : ψ d ≠ 1 := ht
  have hnil : IsNilpotent d := ⟨2,by dsimp [d]; rw [mul_pow,hz2,zero_mul]⟩
  have hu (u:Rˣ) : IsUnit ((u:R)+d) := hnil.isUnit_add_left_of_commute u.isUnit (Commute.all ..)
  let T : Rˣ → Rˣ := fun u => (hu u).unit
  have hval (u:Rˣ) : (T u : R)=(u:R)+d := (hu u).unit_spec
  have hinj : Function.Injective T := by
    intro x y he
    apply Units.ext;apply add_right_cancel (b:=d)
    rw [←hval,←hval,he]
  let e := Equiv.ofBijective T ((Finite.injective_iff_bijective).mp hinj)
  have he := e.sum_comp (fun u:Rˣ => ψ (u:R))
  have hval' (u:Rˣ) : (e u : R)=(u:R)+d := hval u
  simp only [hval',ψ.map_add_eq_mul,←Finset.sum_mul] at he
  have hprod : (∑u:Rˣ,ψ (u:R))*(ψ d-1)=0 := by rw [mul_sub,he,mul_one,sub_self]
  have hzero := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hnon)
  simpa only [unitCharSum,mul_one] using hzero

/-- A genuine nonsquarefree polynomial modulus contributes zero, independent of the target,
not just zero after summing over residue functionals. -/
theorem nonsquarefree_residue_first_zero (g p : K[X]) (hg : g≠0) (hp : Irreducible p)
    (hd : p^2∣g) [Finite (AdjoinRoot g)] (ψ : AddChar (AdjoinRoot g) ℂ) (hψ : ψ.IsPrimitive) :
    unitCharSum ψ 1 = 0 := by
  obtain ⟨b,he⟩ := hd
  have hb : b≠0 := fun h => hg (by rw [he,h,mul_zero])
  have hpb : p*b≠0 := mul_ne_zero hp.ne_zero hb
  have hdeg : (p*b).natDegree<g.natDegree := by
    rw [he,natDegree_mul (pow_ne_zero 2 hp.ne_zero) hb,natDegree_pow,natDegree_mul hp.ne_zero hb]
    have h := hp.natDegree_pos
    omega
  have hn : AdjoinRoot.mk g (p*b)≠0 := fun h =>
    hdeg.not_ge (natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hpb)
  apply unitCharSum_nilpotent_zero ψ hψ _ hn
  rw [←map_pow,AdjoinRoot.mk_eq_zero]
  exact ⟨b,by rw [he];ring⟩

/-- Restricted additive duals: primitive K-linear functionals and primitive additive characters
are in bijection, not merely an upper bound on their cardinality. -/
def FormNondeg {R : Type*} [CommRing R] [Algebra K R] (B : R →ₗ[K] K) : Prop :=
  ∀r:R,r≠0 → ∃s:R, B (r*s)≠0

theorem primitive_form_iff {R : Type*} [CommRing R] [Algebra K R]
    (B : R →ₗ[K] K) (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    FormNondeg B ↔ (ψ.compAddMonoidHom B.toAddMonoidHom).IsPrimitive := by
  refine ⟨primitive_composed_form B ψ hψ,?_⟩
  intro h r hr
  obtain ⟨s,hs⟩ := AddChar.ne_one_iff.mp (h hr)
  exact ⟨s,fun h0 => hs (by change ψ (B (r*s))=1;rw [h0,ψ.map_zero_eq_one])⟩

/-- AP's polynomial-representative quantifier and the intrinsic ring version coincide exactly. -/
theorem formNondeg_quotient (g : K[X]) (B : AdjoinRoot g →ₗ[K] K) :
    FormNondeg B ↔ ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0 := by
  constructor
  · intro h r hr;obtain ⟨s,hs⟩ := h _ hr
    obtain ⟨t,he⟩ := AdjoinRoot.mk_surjective s
    exact ⟨t,by rw [map_mul,he];exact hs⟩
  · intro h r hr
    obtain ⟨t,he⟩ := AdjoinRoot.mk_surjective r
    obtain ⟨s,hs⟩ := h t (he ▸ hr)
    exact ⟨AdjoinRoot.mk g s,by rw [map_mul,he] at hs;exact hs⟩

noncomputable def formCharEquiv {R : Type*} [CommRing R] [Algebra K R] [Finite K] [Finite R]
    [FiniteDimensional K R] (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    (R →ₗ[K] K) ≃ AddChar R ℂ := by
  classical
  let := Fintype.ofFinite R
  have : Finite (R→ₗ[K] K) := Finite.of_injective (fun B:R→ₗ[K] K => (B:R→K)) DFunLike.coe_injective
  let := Fintype.ofFinite (R→ₗ[K] K)
  apply Equiv.ofBijective (fun B => ψ.compAddMonoidHom B.toAddMonoidHom)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro B C he
    ext x
    apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
    ext y
    have hv := DFunLike.congr_fun he (y • x)
    change ψ (B (y • x)) = ψ (C (y • x)) at hv
    simpa [AddChar.mulShift_apply,mul_comm] using hv
  · rw [AddChar.card_eq,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K:=K) (V:=R→ₗ[K] K),Module.natCard_eq_pow_finrank (K:=K) (V:=R)]
    rw [show Module.finrank K (R→ₗ[K] K)=Module.finrank K R from Subspace.dual_finrank_eq]

noncomputable def primitiveFormEquiv {R : Type*} [CommRing R] [Algebra K R] [Finite K] [Finite R]
    [FiniteDimensional K R] (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    {B : R →ₗ[K] K // FormNondeg B} ≃ {χ : AddChar R ℂ // χ.IsPrimitive} :=
  (formCharEquiv ψ hψ).subtypeEquiv (fun B => primitive_form_iff B ψ hψ)

/-- Multiplicative shifts of one primitive additive character parametrize exactly the whole
primitive dual of a finite commutative ring, including the zero ring. -/
noncomputable def primitiveUnitsEquiv {R : Type*} [CommRing R] [Finite R]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) : Rˣ ≃ {χ : AddChar R ℂ // χ.IsPrimitive} := by
  classical
  let := Fintype.ofFinite R
  let e : R ≃ AddChar R ℂ := Equiv.ofBijective ψ.mulShift
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive hψ,(AddChar.card_eq (α:=R)).symm⟩)
  let e' : Rˣ ≃ {r:R // IsUnit r} := {
    toFun := fun u => ⟨u,u.isUnit⟩
    invFun := fun r => r.property.unit
    left_inv := fun u => Units.ext u.isUnit.unit_spec
    right_inv := fun r => Subtype.ext r.property.unit_spec }
  apply e'.trans
  apply e.subtypeEquiv
  intro r;change IsUnit r ↔ (ψ.mulShift r).IsPrimitive
  constructor
  · intro hu a ha;rw [AddChar.mulShift_mulShift];exact hψ (hu.mul_right_eq_zero.not.mpr ha)
  · exact fun h => by_contra (fun hnu => ψ.not_isPrimitive_mulShift hnu h)

private theorem unit_shift_at_one {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ) (u:Rˣ) :
    unitCharSum (ψ.mulShift (u:R)) 1=unitCharSum ψ 1 := by
  classical
  let := Fintype.ofFinite Rˣ
  have h := Equiv.sum_comp (Equiv.mulLeft u) (fun v:Rˣ => ψ (v:R))
  change (∑v:Rˣ,ψ ((u:R)*(v:R)))=∑v:Rˣ,ψ (v:R) at h
  simpa only [unitCharSum,mul_one,AddChar.mulShift_apply] using h

/-- Exact sum over every primitive character.  The remaining factor is one Ramanujan unit sum
at the target, with no extra unit count (the cube has denominator (unit count)^3). -/
theorem all_prim_cube {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (x : R) [Fintype {χ : AddChar R ℂ // χ.IsPrimitive}] :
    (∑χ : {χ : AddChar R ℂ // χ.IsPrimitive},
      (unitCharSum χ.1 1/(Nat.card Rˣ:ℂ))^3*χ.1 x) =
       (unitCharSum ψ 1/(Nat.card Rˣ:ℂ))^3 * unitCharSum ψ x := by
  classical
  let := Fintype.ofFinite Rˣ
  rw [←(primitiveUnitsEquiv ψ hψ).sum_comp (fun χ : {χ : AddChar R ℂ // χ.IsPrimitive} =>
    (unitCharSum χ.1 1/(Nat.card Rˣ:ℂ))^3*χ.1 x)]
  change (∑u:Rˣ,(unitCharSum (ψ.mulShift (u:R)) 1/(Nat.card Rˣ:ℂ))^3*(ψ.mulShift (u:R)) x)=_
  simp_rw [unit_shift_at_one]
  change (∑u:Rˣ, _* ψ ((u:R)*x))=_*(∑u:Rˣ,ψ ((u:R)*x))
  rw [Finset.mul_sum]

/-- Product characters, defined directly on finite products of rings, including the empty product. -/
noncomputable def piChar {ι : Type*} [Fintype ι] {R : ι → Type*} [∀i,CommRing (R i)]
    (ψ : ∀i,AddChar (R i) ℂ) : AddChar ((i:ι) → R i) ℂ where
  toFun := fun x => ∏i,ψ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intro a b;simp only [Pi.add_apply,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem piChar_primitive {ι : Type*} [Fintype ι] {R : ι → Type*} [∀i,CommRing (R i)]
    (ψ : ∀i,AddChar (R i) ℂ) (hψ : ∀i,(ψ i).IsPrimitive) : (piChar ψ).IsPrimitive := by
  classical
  intro r hr
  obtain ⟨i,hi⟩ : ∃i,r i≠0 := by by_contra! h;exact hr (funext h)
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp (hψ i hi)
  apply AddChar.ne_one_iff.mpr
  refine ⟨Pi.single i a,?_⟩
  change (∏j,ψ j (r j*Pi.single i a j))≠1
  rw [Finset.prod_eq_single i]
  · simpa using ha
  · intro j _ hji;rw [Pi.single_eq_of_ne hji,mul_zero,(ψ j).map_zero_eq_one]
  · simp

/-- Chinese-product factorization with the honest unit-group measures. -/
theorem unitCharSum_pi {ι : Type*} [Fintype ι] {R : ι → Type*} [∀i,CommRing (R i)] [∀i,Finite (R i)]
    (ψ : ∀i,AddChar (R i) ℂ) (x : (i:ι) → R i) :
    unitCharSum (piChar ψ) x=∏i,unitCharSum (ψ i) (x i) := by
  classical
  let _ (i:ι) : Fintype (R i)ˣ := Fintype.ofFinite _
  let := Fintype.ofFinite ((i:ι) → R i)ˣ
  have he := Equiv.sum_comp (MulEquiv.piUnits.toEquiv : ((i:ι) → R i)ˣ ≃ ((i:ι) → (R i)ˣ))
    (fun v => ∏i,ψ i ((v i:R i)*x i))
  change (∑u:((i:ι) → R i)ˣ, ∏i,ψ i (((u:∀j,R j) i)*x i))=∏i,∑u:(R i)ˣ,ψ i ((u:R i)*x i)
  rw [Fintype.prod_sum]
  exact he

theorem unitCharSum_equiv {R T : Type*} [CommRing R] [CommRing T] [Finite R] [Finite T]
    (e : R ≃+* T) (ψ : AddChar T ℂ) (x : R) :
    unitCharSum (ψ.compAddMonoidHom e.toAddMonoidHom) x=unitCharSum ψ (e x) := by
  classical
  let := Fintype.ofFinite Rˣ
  let := Fintype.ofFinite Tˣ
  have h := Equiv.sum_comp (Units.mapEquiv e.toMulEquiv).toEquiv (fun t:Tˣ => ψ ((t:T)*e x))
  change (∑u:Rˣ,ψ (e ((u:R)*x)))=∑u:Tˣ,ψ ((u:T)*e x)
  simp_rw [map_mul]
  exact h

theorem primitive_equiv {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T) (ψ : AddChar T ℂ)
    (hψ : ψ.IsPrimitive) : (ψ.compAddMonoidHom e.toAddMonoidHom).IsPrimitive := by
  intro r hr
  obtain ⟨s,hs⟩ := AddChar.ne_one_iff.mp (hψ (show e r≠0 from (map_ne_zero_iff e e.injective).2 hr))
  apply AddChar.ne_one_iff.mpr
  refine ⟨e.symm s,?_⟩
  change ψ (e (r*e.symm s))≠1
  simpa only [map_mul,e.apply_symm_apply,AddChar.mulShift_apply] using hs

/-- The genuinely factorized sum over an entire primitive dual of a CRT product. -/
theorem ringProduct_prim_cube {ι R : Type*} [Fintype ι] [CommRing R] [Finite R] {T : ι → Type*}
    [∀i,CommRing (T i)] [∀i,Finite (T i)] (e : R ≃+* ((i:ι) → T i)) (ψ : ∀i,AddChar (T i) ℂ)
    (hψ : ∀i,(ψ i).IsPrimitive) (x : R) [Fintype {χ : AddChar R ℂ // χ.IsPrimitive}] :
    (∑χ : {χ : AddChar R ℂ // χ.IsPrimitive},
      (unitCharSum χ.1 1/(Nat.card Rˣ:ℂ))^3*χ.1 x) =
      ∏i,(unitCharSum (ψ i) 1/(Nat.card (T i)ˣ:ℂ))^3*unitCharSum (ψ i) ((e x) i) := by
  classical
  let _ (i:ι) : Fintype (T i)ˣ := Fintype.ofFinite _
  have ec := (Units.mapEquiv e.toMulEquiv).toEquiv.trans
    (MulEquiv.piUnits.toEquiv : ((i:ι) → T i)ˣ ≃ ((i:ι) → (T i)ˣ))
  have hc : Nat.card Rˣ=∏i,Nat.card (T i)ˣ := by
    rw [Nat.card_congr ec,Nat.card_pi]
  let φ := (piChar ψ).compAddMonoidHom e.toAddMonoidHom
  have hφ := primitive_equiv e (piChar ψ) (piChar_primitive ψ hψ)
  rw [all_prim_cube φ hφ,unitCharSum_equiv,unitCharSum_equiv,map_one,unitCharSum_pi,unitCharSum_pi,hc,Nat.cast_prod,
    Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_div_distrib]
  rfl

private theorem list_pairwise (S : Finset K[X]) (hs : PrimeList S) :
    (S : Set K[X]).Pairwise (fun p r => IsCoprime p r) := by
  intro p hp r hr hne
  exact (hs p hp).2.coprime_iff_not_dvd.mpr (fun hd => hne (Polynomial.eq_of_monic_of_associated
    (hs p hp).1 (hs r hr).1 ((hs p hp).2.associated_of_dvd (hs r hr).2 hd)))

noncomputable def primeSetCRT (S : Finset K[X]) (hs : PrimeList S) :
    AdjoinRoot (primeSetPoly S) ≃+* ((p:S) → AdjoinRoot p.1) := by
  classical
  let J := fun p:S => Ideal.span ({p.1}:Set K[X])
  have hi : Pairwise (Function.onFun IsCoprime J) := fun p r hpr =>
    (Ideal.isCoprime_span_singleton_iff p.1 r.1).mpr (list_pairwise S hs p.2 r.2 (fun h => hpr (Subtype.ext h)))
  have he : Ideal.span ({primeSetPoly S}:Set K[X])=⨅p:S,J p := by
    ext z;rw [Ideal.mem_span_singleton];simp only [Submodule.mem_iInf,J,Ideal.mem_span_singleton]
    constructor
    · intro hd p;exact (Finset.dvd_prod_of_mem id p.2).trans hd
    · intro h;exact Finset.prod_dvd_of_coprime (list_pairwise S hs) (fun p hp => h ⟨p,hp⟩)
  exact (Ideal.quotEquivOfEq he).trans (Ideal.quotientInfRingEquivPiQuotient J hi)

theorem primeSetCRT_mk (S : Finset K[X]) (hs : PrimeList S) (F : K[X]) (p:S) :
    primeSetCRT S hs (AdjoinRoot.mk (primeSetPoly S) F) p=AdjoinRoot.mk p.1 F := by rfl

section Terminal
variable [Finite K]

private theorem finiteResidue (g : K[X]) (hg : g≠0) : Finite (AdjoinRoot g) :=
  Finite.of_equiv (Fin g.natDegree → K) (AdjoinRoot.powerBasis hg).basis.equivFun.toEquiv.symm

/-- Every primitive residue additive character for this actual monic g, normalized by the
true number of invertible residue classes.  In particular g=1 is allowed. -/
noncomputable def denomContrib (F g : K[X]) (hg : g.Monic) : ℂ := by
  let := finiteResidue g hg.ne_zero
  let := Fintype.ofFinite (AdjoinRoot g)
  let := Fintype.ofFinite {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive}
  exact ∑χ : {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive},
    (unitCharSum χ.1 1/(Nat.card (AdjoinRoot g)ˣ:ℂ))^3*χ.1 (-(AdjoinRoot.mk g F))

/-- Direct bridge from polynomial representatives to the actual centre sum; this is the same
predicate that minimal-denominator RayApprox.PrimitiveForm uses, without importing that branch. -/
theorem denomContrib_form_iff (F g : K[X]) (hg : g.Monic) (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    let R := AdjoinRoot g
    letI := finiteResidue g hg.ne_zero
    letI : Finite (R→ₗ[K] K) := Finite.of_injective (fun B:R→ₗ[K] K => (B:R→K)) DFunLike.coe_injective
    letI := Fintype.ofFinite {B : R→ₗ[K] K // ∀r:K[X], AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0}
    (∑ B : {B : R →ₗ[K] K // ∀r:K[X], AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0},
      (unitCharSum (ψ.compAddMonoidHom B.1.toAddMonoidHom) 1/(Nat.card Rˣ:ℂ))^3 *
        ψ (-B.1 (AdjoinRoot.mk g F))) = denomContrib F g hg := by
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
    (unitCharSum χ.1 1/(Nat.card (AdjoinRoot g)ˣ:ℂ))^3*χ.1 (-(AdjoinRoot.mk g F)))
  change (∑ B : {B : AdjoinRoot g →ₗ[K] K // ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0},
    _*ψ (-B.1 (AdjoinRoot.mk g F))) =_
  unfold denomContrib
  rw [←h]
  apply Finset.sum_congr rfl;intro B _
  change _*ψ (-B.1 (AdjoinRoot.mk g F))= _*ψ (B.1 (-(AdjoinRoot.mk g F)))
  rw [B.1.map_neg]
  rfl

theorem denomContrib_nonsquarefree (F g : K[X]) (hg : g.Monic) (hs : ¬ Squarefree g) :
    denomContrib F g hg=0 := by
  classical
  obtain ⟨p,hi,hd⟩ : ∃p:K[X], Irreducible p ∧ p^2∣g := by
    by_contra! hf
    exact hs ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hg.ne_zero).mpr (fun p hp => by simpa [pow_two] using hf p hp))
  let := finiteResidue g hg.ne_zero
  unfold denomContrib
  apply Finset.sum_eq_zero;intro χ _
  rw [nonsquarefree_residue_first_zero g p hg.ne_zero hi hd χ.1 χ.2]
  simp

/-- The entire g-center, not merely a single shifted character, is the product of the actual
local polynomial residue factors. -/
theorem denomContrib_sqfreeProduct (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hm : (primeSetPoly S).Monic) :
    denomContrib F (primeSetPoly S) hm = ∏p∈S,(localSaving (Nat.card K) F p:ℂ) := by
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
  have he := ringProduct_prim_cube (primeSetCRT S hs) φ (fun p => AddChar.IsPrimitive.of_ne_one (hφ p))
    (-(AdjoinRoot.mk (primeSetPoly S) F))
  change (∑χ : {χ : AddChar (AdjoinRoot (primeSetPoly S)) ℂ // χ.IsPrimitive}, _)=_
  rw [he]
  calc
    _ = ∏p:S,(localSaving (Nat.card K) F p.1:ℂ) := by
      apply Finset.prod_congr rfl;intro p _
      simpa only [map_neg,Pi.neg_apply,primeSetCRT_mk] using prime_residue_cube p.1 F (φ p) (hφ p)
    _ = _ := Finset.prod_coe_sort S (fun p => (localSaving (Nat.card K) F p:ℂ))

/-- All monic candidate moduli, including degree zero and without any squarefreeness restriction. -/
noncomputable def centreModuli (K : Type*) [Field K] [Finite K] (D : ℕ) : Finset K[X] :=
  (Finset.range (D+1)).biUnion (monicDegreePolys K)

theorem mem_centreModuli_iff (g : K[X]) (D : ℕ) : g∈centreModuli K D ↔ g.Monic ∧ g.natDegree≤D := by
  classical
  simp only [centreModuli,Finset.mem_biUnion,Finset.mem_range,mem_monicDegreePolys_iff]
  constructor
  · rintro ⟨k,hk,hm,he⟩;exact ⟨hm,by omega⟩
  · rintro ⟨hm,hd⟩; exact ⟨g.natDegree,by omega,hm,rfl⟩

noncomputable def denomWeight (F g : K[X]) : ℂ := if h:g.Monic then denomContrib F g h else 0

omit [Finite K] in
private theorem monic_primeSet {B : Finset K[X]} (hh : PrimeList B) : (primeSetPoly B).Monic :=
  Polynomial.monic_prod_of_monic B id fun p hp => (hh p hp).1

/-- Squarefree monic polynomials in the degree window lift to a unique prime subset.
The case g=1 is the empty product and no distinguished denominator is dropped. -/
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

/-- Terminal equality: the sum over *all* actual primitive-center unit-cube sums for deg g≤D
is the real, finite, explicitly bounded Euler polynomial. -/
theorem all_centres_eq_finiteEuler (F : K[X]) (D : ℕ) :
    (∑g∈centreModuli K D,denomWeight F g)=(finiteSingularTrunc F (centrePrimes K D) D:ℂ) := by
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
  have hrest (g : K[X]) (hg : g∈centreModuli K D) (hout : g∉V) : denomWeight F g=0 := by
    obtain ⟨hm,hd⟩ := (mem_centreModuli_iff g D).mp hg
    have hns : ¬Squarefree g := by
      intro h;obtain ⟨B,hs,hdeg,hp⟩:=squarefree_cover g hm h D hd
      exact hout (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hdeg⟩,hp⟩)
    simpa [denomWeight,hm] using denomContrib_nonsquarefree F g hm hns
  rw [←Finset.sum_subset hv hrest]
  change (∑g∈T.image primeSetPoly,denomWeight F g)=_
  rw [Finset.sum_image (fun B hb C hc he => primeSetPoly_injOn S hS (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 he)]
  unfold finiteSingularTrunc
  push_cast
  apply Finset.sum_congr rfl
  intro B hb;have h := monic_primeSet (hB B hb)
  simpa [denomWeight,h] using denomContrib_sqfreeProduct F B (hB B hb) h

/-- The full center-model lower endpoint, now **directly on the complex sum of real residue centers**. -/
theorem all_centres_lower_three (F : K[X]) (D : ℕ) (hq : 3≤Nat.card K) :
    Real.exp (-(3/2))-Real.exp (9/4)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) ≤
      (∑g∈centreModuli K D,denomWeight F g).re := by
  rw [all_centres_eq_finiteEuler,Complex.ofReal_re];exact fullTrunc_three F D hq

theorem all_centres_lower_five (F : K[X]) (D : ℕ) (hq : 5≤Nat.card K) :
    (1-1/((Nat.card K:ℝ)-1)^2)^(Nat.card K) *
      (1-(Nat.card K:ℝ)^4/(2*((Nat.card K:ℝ)^2-1)^2*(Nat.card K)*(Nat.card K-1:ℝ)))
      -(9/4)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) ≤ (∑g∈centreModuli K D,denomWeight F g).re := by
  rw [all_centres_eq_finiteEuler,Complex.ofReal_re];exact fullTrunc_five F D hq

/-- On a squarefree conductor each primitive mean has norm 1/φ(g), whereas there are φ(g)
primitive characters. This identity is for the actual complex unit means, not their majorants. -/
private theorem unit_second {R : Type*} [CommRing R] [Finite R] (ψ : AddChar R ℂ)
    (hψ : ψ.IsPrimitive) (h1 : ‖unitCharSum ψ 1‖=1) [Fintype {χ : AddChar R ℂ // χ.IsPrimitive}] :
    (∑χ : {χ : AddChar R ℂ // χ.IsPrimitive}, ‖unitCharSum χ.1 1/(Nat.card Rˣ:ℂ)‖^2)
      = 1/(Nat.card Rˣ:ℝ) := by
  classical
  let := Fintype.ofFinite Rˣ
  have he := Equiv.sum_comp (primitiveUnitsEquiv ψ hψ)
    (fun χ : {χ : AddChar R ℂ // χ.IsPrimitive} => ‖unitCharSum χ.1 1/(Nat.card Rˣ:ℂ)‖^2)
  rw [←he]
  change (∑u:Rˣ,‖unitCharSum (ψ.mulShift (u:R)) 1/(Nat.card Rˣ:ℂ)‖^2)=_
  simp_rw [unit_shift_at_one]
  rw [Finset.sum_const,Finset.card_univ,norm_div,h1,Complex.norm_natCast,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  have hpos : (0:ℝ)<Nat.card Rˣ := by exact_mod_cast (Nat.card_pos (α:=Rˣ))
  field_simp [hpos.ne']

noncomputable def denomSecond (g : K[X]) (hg : g.Monic) : ℝ := by
  let := finiteResidue g hg.ne_zero
  let := Fintype.ofFinite (AdjoinRoot g)
  let := Fintype.ofFinite {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive}
  exact ∑χ : {χ : AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive},
    ‖unitCharSum χ.1 1/(Nat.card (AdjoinRoot g)ˣ:ℂ)‖^2

theorem denomSecond_nonsquarefree (g : K[X]) (hg : g.Monic) (hs : ¬Squarefree g) : denomSecond g hg=0 := by
  classical
  obtain ⟨p,hi,hd⟩ : ∃p:K[X],Irreducible p ∧ p^2∣g := by
    by_contra! hf; exact hs ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hg.ne_zero).mpr
      (fun p hp => by simpa [pow_two] using hf p hp))
  let := finiteResidue g hg.ne_zero
  unfold denomSecond;apply Finset.sum_eq_zero;intro χ _
  rw [nonsquarefree_residue_first_zero g p hg.ne_zero hi hd χ.1 χ.2];simp

theorem denomSecond_sqfreeProduct (S : Finset K[X]) (hs : PrimeList S) (hm : (primeSetPoly S).Monic) :
    denomSecond (primeSetPoly S) hm=∏p∈S,1/((Nat.card K:ℝ)^p.natDegree-1) := by
  classical
  let R := AdjoinRoot (primeSetPoly S)
  let := finiteResidue (primeSetPoly S) hm.ne_zero
  let := Fintype.ofFinite R
  let := Fintype.ofFinite {χ : AddChar R ℂ // χ.IsPrimitive}
  let _ (p:S) : Fact (Irreducible p.1) := ⟨(hs p.1 p.2).2⟩
  let _ (p:S) : Finite (AdjoinRoot p.1) := finiteResidue p.1 (hs p.1 p.2).1.ne_zero
  have hex (p:S) : ∃χ:AddChar (AdjoinRoot p.1) ℂ,χ≠1 := by
    obtain ⟨φ,hφ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:AdjoinRoot p.1)≠0)
    exact ⟨φ,AddChar.ne_one_iff.mpr ⟨_,hφ⟩⟩
  choose φ hφ using hex
  let e := primeSetCRT S hs
  let ξ := (piChar φ).compAddMonoidHom e.toAddMonoidHom
  have hξ : ξ.IsPrimitive := primitive_equiv e _ (piChar_primitive φ (fun p => AddChar.IsPrimitive.of_ne_one (hφ p)))
  have hh : unitCharSum ξ 1=∏_p:S,(-1:ℂ) := by
    unfold ξ;rw [unitCharSum_equiv,map_one,unitCharSum_pi]
    apply Finset.prod_congr rfl;intro p _;simpa using field_unitCharSum (φ p) (hφ p) 1
  have h1 : ‖unitCharSum ξ 1‖=1 := by rw [hh];simp
  have hc : Nat.card Rˣ=∏p:S,Nat.card (AdjoinRoot p.1)ˣ := by
    have ec := (Units.mapEquiv e.toMulEquiv).toEquiv.trans
      (MulEquiv.piUnits.toEquiv : ((p:S) → AdjoinRoot p.1)ˣ ≃ ((p:S) → (AdjoinRoot p.1)ˣ))
    rw [Nat.card_congr ec,Nat.card_pi]
  have hcard (p:S) : (Nat.card (AdjoinRoot p.1)ˣ :ℝ)=(Nat.card K:ℝ)^p.1.natDegree-1 := by
    have h : Nat.card (AdjoinRoot p.1)=Nat.card K^p.1.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K:=K)]
      congr 1;exact (AdjoinRoot.powerBasis (hs p.1 p.2).1.ne_zero).finrank
    have hpos := Nat.card_pos (α:=AdjoinRoot p.1)
    rw [Nat.card_units,Nat.cast_sub (by omega : 1≤Nat.card (AdjoinRoot p.1)),h,Nat.cast_pow,Nat.cast_one]
  calc
    _ = 1/(Nat.card Rˣ:ℝ) := unit_second ξ hξ h1
    _ = ∏p:S,1/((Nat.card K:ℝ)^p.1.natDegree-1) := by
      rw [hc,Nat.cast_prod]
      simp_rw [hcard,one_div]
      rw [Finset.prod_inv_distrib]
    _ = _ := Finset.prod_coe_sort S (fun p => 1/((Nat.card K:ℝ)^p.natDegree-1))

noncomputable def denomSecondWeight (g : K[X]) : ℝ := if h:g.Monic then denomSecond g h else 0

theorem actual_centre_energy_layer (k : ℕ) :
    (∑g∈monicDegreePolys K k,denomSecondWeight g)=
    ∑B∈primeLayer (centrePrimes K k) k, ∏p∈B,1/((Nat.card K:ℝ)^p.natDegree-1) := by
  classical
  let S:=centrePrimes K k
  let T:=primeLayer S k
  let V:=T.image primeSetPoly
  have hS : PrimeList S := centrePrimes_primeList k
  have hB (B : Finset K[X]) (hb : B∈T) : PrimeList B :=
    fun p hp => hS p (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1 hp)
  have hv : V⊆monicDegreePolys K k := by
    intro g hg;obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hg
    have hde : (primeSetPoly B).natDegree=primeSetDegree B :=
      Polynomial.natDegree_prod_of_monic B id fun p hp => (hB B hb p hp).1
    exact (mem_monicDegreePolys_iff K k _).mpr ⟨monic_primeSet (hB B hb),hde.trans (Finset.mem_filter.mp hb).2⟩
  have hrest (g : K[X]) (hg : g∈monicDegreePolys K k) (hout : g∉V) : denomSecondWeight g=0 := by
    obtain ⟨hm,hd⟩ := (mem_monicDegreePolys_iff K k g).mp hg
    have hns : ¬Squarefree g := by
      intro h;obtain ⟨B,hsub,_,hp⟩ := squarefree_cover g hm h k hd.le
      have hdeg : (primeSetPoly B).natDegree=primeSetDegree B :=
        Polynomial.natDegree_prod_of_monic B id fun p h => (hS p (hsub h)).1
      exact hout (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
          hdeg.symm.trans ((congrArg natDegree hp).trans hd)⟩,hp⟩)
    simpa [denomSecondWeight,hm] using denomSecond_nonsquarefree g hm hns
  rw [←Finset.sum_subset hv hrest]
  change (∑g∈T.image primeSetPoly,denomSecondWeight g)=_
  have hi : (T : Set (Finset K[X])).InjOn primeSetPoly := fun B hb C hc he =>
    primeSetPoly_injOn S hS (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 he
  rw [Finset.sum_image hi]
  apply Finset.sum_congr rfl;intro B hb
  have h := monic_primeSet (hB B hb)
  simpa [denomSecondWeight,h] using denomSecond_sqfreeProduct B (hB B hb) h

/-- Functional version of the second mass, with the genuine M_g(B;ψ) in the numerator. -/
theorem denomSecond_forms (g : K[X]) (hg : g.Monic) (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    let R:=AdjoinRoot g
    letI := finiteResidue g hg.ne_zero
    letI : Finite (R→ₗ[K] K) := Finite.of_injective (fun B:R→ₗ[K] K => (B:R→K)) DFunLike.coe_injective
    letI := Fintype.ofFinite {B:R→ₗ[K] K // ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X],B (AdjoinRoot.mk g (r*s))≠0}
    (∑B:{B:R→ₗ[K] K // ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X],B (AdjoinRoot.mk g (r*s))≠0},
      ‖unitCharSum (ψ.compAddMonoidHom B.1.toAddMonoidHom) 1/(Nat.card Rˣ:ℂ)‖^2)=denomSecond g hg := by
  classical
  dsimp only
  let := finiteResidue g hg.ne_zero
  let := Fintype.ofFinite (AdjoinRoot g)
  let := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : Finite (AdjoinRoot g →ₗ[K] K) := Finite.of_injective (fun B:AdjoinRoot g→ₗ[K] K => (B:AdjoinRoot g→K)) DFunLike.coe_injective
  let := Fintype.ofFinite {B:AdjoinRoot g→ₗ[K] K // ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X],B (AdjoinRoot.mk g (r*s))≠0}
  let := Fintype.ofFinite {χ:AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive}
  let e := (Equiv.subtypeEquivRight (fun B:AdjoinRoot g →ₗ[K] K => (formNondeg_quotient g B).symm)).trans (primitiveFormEquiv ψ hψ)
  exact Equiv.sum_comp e (fun χ:{χ:AddChar (AdjoinRoot g) ℂ // χ.IsPrimitive} => ‖unitCharSum χ.1 1/(Nat.card (AdjoinRoot g)ˣ:ℂ)‖^2)

/-- The complete primitive Ramanujan sum on a squarefree modulus is μ(g), including g=1. -/
theorem unitCharSum_squarefree_mu (S : Finset K[X]) (hs : PrimeList S)
    [Finite (AdjoinRoot (primeSetPoly S))] (χ:AddChar (AdjoinRoot (primeSetPoly S)) ℂ) (hχ:χ.IsPrimitive) :
    unitCharSum χ 1=(-1:ℂ)^S.card := by
  classical
  let _ (p:S) : Fact (Irreducible p.1) := ⟨(hs p.1 p.2).2⟩
  let _ (p:S) : Finite (AdjoinRoot p.1) := finiteResidue p.1 (hs p.1 p.2).1.ne_zero
  have hex (p:S) : ∃φ:AddChar (AdjoinRoot p.1) ℂ,φ≠1 := by
    obtain ⟨φ,hφ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:AdjoinRoot p.1)≠0)
    exact ⟨φ,AddChar.ne_one_iff.mpr ⟨_,hφ⟩⟩
  choose φ hφ using hex
  let e:=primeSetCRT S hs
  let ξ := (piChar φ).compAddMonoidHom e.toAddMonoidHom
  have hξ : ξ.IsPrimitive := primitive_equiv e _ (piChar_primitive φ (fun p => AddChar.IsPrimitive.of_ne_one (hφ p)))
  obtain ⟨u,hu⟩ := (primitiveUnitsEquiv ξ hξ).surjective ⟨χ,hχ⟩
  have he' : ξ.mulShift (u:AdjoinRoot (primeSetPoly S))=χ := congrArg Subtype.val hu
  rw [←he',unit_shift_at_one]
  have he : unitCharSum ξ 1=∏_p:S,(-1:ℂ) := by
    unfold ξ;rw [unitCharSum_equiv,map_one,unitCharSum_pi]
    apply Finset.prod_congr rfl;intro p _;simpa using field_unitCharSum (φ p) (hφ p) 1
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_coe] using he

/-- Classical polynomial Möbius value, taken directly at a monic modulus (no analytic facts). -/
noncomputable def polynomialMobius (g:K[X]) : ℂ :=
  if Squarefree g then (-1:ℂ)^(UniqueFactorizationMonoid.normalizedFactors g).card else 0

theorem unitCharSum_eq_polynomialMobius (g:K[X]) (hg:g.Monic) [Finite (AdjoinRoot g)]
    (χ:AddChar (AdjoinRoot g) ℂ) (hχ:χ.IsPrimitive) : unitCharSum χ 1=polynomialMobius g := by
  classical
  by_cases hsf:Squarefree g
  · let B:Finset K[X] := ⟨UniqueFactorizationMonoid.normalizedFactors g,
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg.ne_zero).mp hsf⟩
    have hB : PrimeList B := fun p hp => by
      obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp hp
      exact ⟨hm,hi⟩
    have hprod : primeSetPoly B=g := by
      simpa [primeSetPoly,Finset.prod,B] using ((UniqueFactorizationMonoid.prod_normalizedFactors_eq hg.ne_zero).trans hg.normalize_eq_self)
    have hp (t:K[X]) (ht:primeSetPoly B=t) [Finite (AdjoinRoot t)] (φ:AddChar (AdjoinRoot t) ℂ)
        (hφ:φ.IsPrimitive) : unitCharSum φ 1=(-1:ℂ)^B.card := by
      subst t;exact unitCharSum_squarefree_mu B hB φ hφ
    simpa [polynomialMobius,hsf,B] using hp g hprod χ hχ
  · obtain ⟨p,hi,hd⟩ : ∃p:K[X], Irreducible p ∧ p^2∣g := by
      by_contra! hf;exact hsf ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hg.ne_zero).mpr
        (fun p hp => by simpa [pow_two] using hf p hp))
    simpa [polynomialMobius,hsf] using nonsquarefree_residue_first_zero g p hg.ne_zero hi hd χ hχ

private theorem pow_subunit (Q : ℝ) (hQ : 1≤Q) (d : ℕ) (hd : 0<d) :
    (Q-1)^d ≤ Q^d-1 := by
  cases d with
  | zero => omega
  | succ d =>
    induction d with
    | zero => simp
    | succ d ih =>
      have h := mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr hQ)
      have hp := one_le_pow₀ hQ (n:=d+1)
      rw [pow_succ (Q-1) (d+1),pow_succ Q (d+1)]
      nlinarith

/-- An honest per-character bound at high denominators; a squarefree conductor pays its entire
unit count, not its square root. Nonsquarefree conductors vanish before taking norms. -/
theorem norm_primitive_poly_mean (g : K[X]) (hg : g.Monic) [Finite (AdjoinRoot g)]
    (χ : AddChar (AdjoinRoot g) ℂ) (hχ : χ.IsPrimitive) :
    ‖unitCharSum χ 1/(Nat.card (AdjoinRoot g)ˣ:ℂ)‖ ≤ 1/((Nat.card K:ℝ)-1)^g.natDegree := by
  classical
  let Q := (Nat.card K:ℝ)
  have hQ : 1<Q := by dsimp [Q];exact_mod_cast (Finite.one_lt_card (α:=K))
  by_cases hsf : Squarefree g
  · obtain ⟨S,hSub,_,hprod⟩ := squarefree_cover g hg hsf g.natDegree le_rfl
    have hs : PrimeList S := fun p hp => centrePrimes_primeList _ p (hSub hp)
    subst g
    let _ (p:S) : Fact (Irreducible p.1) := ⟨(hs p.1 p.2).2⟩
    let _ (p:S) : Finite (AdjoinRoot p.1) := finiteResidue p.1 (hs p.1 p.2).1.ne_zero
    let e:=primeSetCRT S hs
    have hχ1 : ‖unitCharSum χ 1‖=1 := by rw [unitCharSum_squarefree_mu S hs χ hχ];simp
    have hcard (p:S) : (Nat.card (AdjoinRoot p.1)ˣ:ℝ)=Q^p.1.natDegree-1 := by
      have h : Nat.card (AdjoinRoot p.1)=Nat.card K^p.1.natDegree := by
        rw [Module.natCard_eq_pow_finrank (K:=K)];congr 1;exact (AdjoinRoot.powerBasis (hs p.1 p.2).1.ne_zero).finrank
      have hpos := Nat.card_pos (α:=AdjoinRoot p.1)
      rw [Nat.card_units,Nat.cast_sub (by omega : 1≤Nat.card (AdjoinRoot p.1)),h,Nat.cast_pow,Nat.cast_one]
    have hc : Nat.card (AdjoinRoot (primeSetPoly S))ˣ=∏p:S,Nat.card (AdjoinRoot p.1)ˣ := by
      have ec := (Units.mapEquiv e.toMulEquiv).toEquiv.trans
        (MulEquiv.piUnits.toEquiv : ((p:S)→AdjoinRoot p.1)ˣ≃((p:S)→(AdjoinRoot p.1)ˣ))
      rw [Nat.card_congr ec,Nat.card_pi]
    have hd : (primeSetPoly S).natDegree = ∑p:S,p.1.natDegree := by
      rw [Finset.sum_coe_sort];exact Polynomial.natDegree_prod_of_monic S id (fun p hp => (hs p hp).1)
    rw [norm_div,hχ1,Complex.norm_natCast,hc,Nat.cast_prod,hd]
    apply one_div_le_one_div_of_le (pow_pos (by change 0<Q-1;linarith) _)
    rw [←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (sub_nonneg.mpr hQ.le) _)
    intro p _;rw [hcard];exact pow_subunit Q hQ.le p.1.natDegree (hs p.1 p.2).2.natDegree_pos
  · obtain ⟨p,hi,hd⟩ : ∃p:K[X], Irreducible p ∧ p^2∣g := by
      by_contra! hf;exact hsf ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hg.ne_zero).mpr
        (fun p hp => by simpa [pow_two] using hf p hp))
    rw [nonsquarefree_residue_first_zero g p hg.ne_zero hi hd χ hχ,zero_div,norm_zero]
    exact one_div_nonneg.mpr (pow_nonneg (sub_nonneg.mpr hQ.le) _)

end Terminal
end FqMonicThree.TracePolynomial

end

section

/-! Normalized true-prime extraction at exactly the costs used in the two circle-method lanes. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

theorem real_halfFloorPower_le (q j : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ^ (j/2) ≤ (q : ℝ) ^ ((j : ℝ)/2) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  have h : ((j/2 : ℕ) : ℝ) * 2 ≤ j := by exact_mod_cast Nat.div_mul_le_self j 2
  linarith

theorem real_cost_term_le (q j m k : ℕ) (hq : 1 ≤ q) :
    ((3*q^(j/2)*q^m*k : ℕ) : ℝ) ≤ 3 * (q : ℝ)^((j : ℝ)/2) * (q : ℝ)^m * k := by
  push_cast
  gcongr
  exact real_halfFloorPower_le q j hq

/-- The first summand has degree n and may be flagged, while both remaining degrees equal m.
It is essential that the latter two coordinates determine the first, not the other way round. -/
theorem three_irreducibles_of_normalized_mass {K : Type*} [Field K] [Finite K]
    (F : K[X]) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hq : 3 ≤ Nat.card K)
    {A B C : Finset K[X]} (hA : A ⊆ monicDegreePolys K n)
    (hB : B ⊆ monicDegreePolys K m) (hC : C ⊆ monicDegreePolys K m)
    (h : (3/2 : ℝ) * m * (Nat.card K : ℝ) ^ ((n : ℝ)/2 - m)
        + 3 * n * (Nat.card K : ℝ) ^ (-(m : ℝ)/2) <
      (weightedTriple F A B C (polyMangoldt K) (polyMangoldt K) (polyMangoldt K) : ℝ)
        / (Nat.card K : ℝ)^(2*m)) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F = g+h+k := by
  apply three_irreducibles_of_triple_cost F hn hm hm hq hA hB hC
  let Q := Nat.card K
  let R := weightedTriple F A B C (polyMangoldt K) (polyMangoldt K) (polyMangoldt K)
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hp : (0 : ℝ) < (Q : ℝ)^m := pow_pos hQ m
  have hrel (j : ℕ) : (Q : ℝ) ^ ((j : ℝ)/2 - m) = (Q : ℝ)^((j : ℝ)/2) / (Q : ℝ)^m := by
    rw [Real.rpow_sub hQ, Real.rpow_natCast]
  change (3/2 : ℝ) * m * (Q : ℝ)^((n : ℝ)/2 - m) +
      3 * n * (Q : ℝ)^(-(m : ℝ)/2) < (R : ℝ) / (Q : ℝ)^(2*m) at h
  rw [show -(m : ℝ)/2 = (m : ℝ)/2 - m by ring, hrel n, hrel m,
    Nat.mul_comm 2 m, pow_mul] at h
  have hh := (lt_div_iff₀ (sq_pos_of_pos hp)).mp h
  have hh' : 3 * (Q : ℝ)^((n : ℝ)/2) * (Q : ℝ)^m * m +
      3 * (Q : ℝ)^((m : ℝ)/2) * (Q : ℝ)^m * n +
      3 * (Q : ℝ)^((m : ℝ)/2) * (Q : ℝ)^m * n < 2 * (R : ℝ) := by
    calc
      _ = 2 * (((3/2 : ℝ)*m*((Q : ℝ)^((n : ℝ)/2)/(Q : ℝ)^m) +
          3*n*((Q : ℝ)^((m : ℝ)/2)/(Q : ℝ)^m)) * ((Q : ℝ)^m)^2) := by
        field_simp [hp.ne']
        ring
      _ < _ := mul_lt_mul_of_pos_left hh (by norm_num)
  have hw := add_le_add (add_le_add (real_cost_term_le Q n m m (by omega))
    (real_cost_term_le Q m m n (by omega))) (real_cost_term_le Q m m n (by omega))
  have hr := hw.trans_lt hh'
  exact_mod_cast hr

/-- The actual weighted first-coordinate-flagged convolution. -/
noncomputable def flaggedTripleMass (K : Type*) [Field K] [Finite K] (F : K[X]) (n m : ℕ)
    (c : K) : ℕ :=
  weightedTriple F ((monicDegreePolys K n).filter (fun p => p.nextCoeff = c))
    (monicDegreePolys K m) (monicDegreePolys K m) (polyMangoldt K) (polyMangoldt K)
    (polyMangoldt K)

/-- Direct interface to the mixed-degree circle bound, c arbitrary and n=m+1. -/
theorem three_irreducibles_of_flagged_cutoff {K : Type*} [Field K] [Finite K]
    (F : K[X]) (m : ℕ) (hm : 0 < m) (hq : 3 ≤ Nat.card K) (c : K)
    (h : (3/2 : ℝ) * m * (Nat.card K : ℝ) ^ (-((m+1 : ℕ) - (2:ℝ))/2)
      + 3 * (m+1 : ℕ) * (Nat.card K : ℝ) ^ (-(m : ℝ)/2) <
      (flaggedTripleMass K F (m+1) m c : ℝ)/(Nat.card K : ℝ)^(2*m)) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F = g+h+k := by
  apply three_irreducibles_of_normalized_mass F (Nat.succ_pos m) hm hq
    (Finset.filter_subset (fun p : K[X] => p.nextCoeff = c) (monicDegreePolys K (m+1)))
    (Finset.Subset.rfl (s := monicDegreePolys K m)) (Finset.Subset.rfl (s := monicDegreePolys K m))
  have he : ((m+1:ℕ):ℝ)/2 - m = -(((m+1:ℕ):ℝ) - 2)/2 := by push_cast; ring
  simpa only [he, flaggedTripleMass] using h

/-- The unflagged equal-degree convolution, used when all three leading coefficients cancel. -/
noncomputable def equalDegreeTripleMass (K : Type*) [Field K] [Finite K] (F : K[X])
    (m : ℕ) : ℕ :=
  weightedTriple F (monicDegreePolys K m) (monicDegreePolys K m) (monicDegreePolys K m)
    (polyMangoldt K) (polyMangoldt K) (polyMangoldt K)

theorem three_irreducibles_of_equal_degree_cutoff {K : Type*} [Field K] [Finite K]
    (F : K[X]) (m : ℕ) (hm : 0 < m) (hq : 3 ≤ Nat.card K)
    (h : (9/2 : ℝ) * m * (Nat.card K : ℝ) ^ (-(m : ℝ)/2) <
      (equalDegreeTripleMass K F m : ℝ)/(Nat.card K : ℝ)^(2*m)) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F = g+h+k := by
  apply three_irreducibles_of_normalized_mass F hm hm hq
    (Finset.Subset.rfl (s := monicDegreePolys K m)) (Finset.Subset.rfl (s := monicDegreePolys K m))
    (Finset.Subset.rfl (s := monicDegreePolys K m))
  rw [show (m : ℝ)/2 - m = -(m : ℝ)/2 by ring]
  change _ < (equalDegreeTripleMass K F m : ℝ) / _
  linarith only [h]

end FqMonicThree.TracePolynomial

end

section

/-! Additive coefficient-space orthogonality for genuine polynomial convolutions. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

/-- First m ascending coefficients, exactly the unshifted coefficient group of degree < m. -/
def lowerCoeffs (m : ℕ) (p : K[X]) : Fin m → K := fun i => p.coeff (i : ℕ)

def HighAligned (m : ℕ) (F : K[X]) (A B C : Finset K[X]) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ C, ∀ k : ℕ, m ≤ k →
    p.coeff k + q.coeff k + r.coeff k = F.coeff k

theorem low_eq_zero_iff {m : ℕ} {p q r F : K[X]}
    (hh : ∀ k : ℕ, m ≤ k → p.coeff k + q.coeff k + r.coeff k = F.coeff k) :
    lowerCoeffs m p + lowerCoeffs m q + lowerCoeffs m r - lowerCoeffs m F = 0 ↔ p+q+r=F := by
  constructor
  · intro h
    ext k
    simp only [Polynomial.coeff_add]
    by_cases hk : k < m
    · exact sub_eq_zero.mp (congrFun h ⟨k,hk⟩)
    · exact hh k (Nat.le_of_not_lt hk)
  · rintro rfl
    ext i
    simp [lowerCoeffs]

theorem highAligned_flagged [Finite K] {m : ℕ} (F : K[X]) (hF : F.Monic)
    (hd : F.natDegree = m+1) :
    HighAligned m F ((monicDegreePolys K (m+1)).filter (fun p =>
      p.nextCoeff = F.coeff m - 2)) (monicDegreePolys K m) (monicDegreePolys K m) := by
  intro p hp q hq r hr k hk
  obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨pm, pd⟩ := (mem_monicDegreePolys_iff K (m+1) p).mp ha
  obtain ⟨qm, qd⟩ := (mem_monicDegreePolys_iff K m q).mp hq
  obtain ⟨rm, rd⟩ := (mem_monicDegreePolys_iff K m r).mp hr
  by_cases hm : k=m
  · subst k
    have hpcoef : p.coeff m = F.coeff m - 2 := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), pd, Nat.add_sub_cancel] at hc
      exact hc
    rw [hpcoef, ← qd, qm.coeff_natDegree, qd, ← rd, rm.coeff_natDegree, rd]
    ring
  · have hqz := Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := k) (by omega)
    have hrz := Polynomial.coeff_eq_zero_of_natDegree_lt (p := r) (n := k) (by omega)
    rw [hqz, hrz, add_zero, add_zero]
    by_cases ht : k = m+1
    · rw [ht, ← pd, pm.coeff_natDegree, pd, ← hd, hF.coeff_natDegree]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := F) (by omega)]

theorem highAligned_three_equal [Finite K] [CharP K 3] {m : ℕ} (F : K[X])
    (hF : F.natDegree < m) :
    HighAligned m F (monicDegreePolys K m) (monicDegreePolys K m) (monicDegreePolys K m) := by
  intro p hp q hq r hr k hk
  obtain ⟨pm, pd⟩ := (mem_monicDegreePolys_iff K m p).mp hp
  obtain ⟨qm, qd⟩ := (mem_monicDegreePolys_iff K m q).mp hq
  obtain ⟨rm, rd⟩ := (mem_monicDegreePolys_iff K m r).mp hr
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := F) (by omega)]
  by_cases ht : k=m
  · subst k
    rw [← pd, pm.coeff_natDegree, pd, ← qd, qm.coeff_natDegree, qd, ← rd, rm.coeff_natDegree]
    have hz := CharP.cast_eq_zero K 3
    norm_num at hz ⊢
    linear_combination hz
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := r) (by omega), zero_add, zero_add]

noncomputable def rawCoeffFourier (m : ℕ) (A : Finset K[X]) (u : K[X] → ℕ)
    (χ : AddChar (Fin m → K) ℂ) : ℂ :=
  ∑ p ∈ A, (u p : ℂ) * χ (lowerCoeffs m p)

noncomputable def coeffFourier [Finite K] (m : ℕ) (A : Finset K[X]) (u : K[X] → ℕ)
    (χ : AddChar (Fin m → K) ℂ) : ℂ :=
  rawCoeffFourier m A u χ / (Nat.card K : ℂ) ^ m

private theorem expandThree {ι : Type*} (A B C : Finset ι) (f g h : ι → ℂ) (s : ℂ) :
    s * (∑ p ∈ A, f p) * (∑ q ∈ B, g q) * (∑ r ∈ C, h r) =
      ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, s * f p * g q * h r := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem commuteFourSums {ι κ : Type*} (D : Finset κ) (A B C : Finset ι)
    (f : κ → ι → ι → ι → ℂ) :
    (∑ x ∈ D, ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, f x p q r) =
      ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, ∑ x ∈ D, f x p q r := by
  rw [Finset.sum_comm (s := D) (t := A)]
  apply Finset.sum_congr rfl; intro p hp
  rw [Finset.sum_comm (s := D) (t := B)]
  apply Finset.sum_congr rfl; intro q hq
  exact Finset.sum_comm

/-- The raw character sum, with every additive character counted once. -/
theorem raw_three_fourier [Fintype K] (m : ℕ) (F : K[X]) (A B C : Finset K[X])
    (u v w : K[X] → ℕ) (hc : HighAligned m F A B C) :
    (∑ χ : AddChar (Fin m → K) ℂ, χ (-lowerCoeffs m F) * rawCoeffFourier m A u χ *
      rawCoeffFourier m B v χ * rawCoeffFourier m C w χ) =
      (Nat.card K : ℂ)^m * (weightedTriple F A B C u v w : ℂ) := by
  classical
  let v₀ := lowerCoeffs (K := K) m
  let phase := fun p q r : K[X] => v₀ p + v₀ q + v₀ r - v₀ F
  have hcard : (Fintype.card (Fin m → K) : ℂ) = (Nat.card K : ℂ)^m := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.card_eq_fintype_card]
  calc
    _ = ∑ χ : AddChar (Fin m → K) ℂ, ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C,
        ((u p : ℂ) * v q * w r) * χ (phase p q r) := by
      apply Finset.sum_congr rfl; intro χ hχ
      unfold rawCoeffFourier
      rw [expandThree]
      apply Finset.sum_congr rfl; intro p hp
      apply Finset.sum_congr rfl; intro q hq
      apply Finset.sum_congr rfl; intro r hr
      simp only [phase, v₀, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, ∑ χ : AddChar (Fin m → K) ℂ,
          ((u p : ℂ) * v q * w r) * χ (phase p q r) := commuteFourSums _ _ _ _ _
    _ = _ := by
      simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, hcard]
      unfold weightedTriple
      push_cast
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p hp
      apply Finset.sum_congr rfl; intro q hq
      apply Finset.sum_congr rfl; intro r hr
      have he : phase p q r = 0 ↔ p+q+r=F := low_eq_zero_iff (hc p hp q hq r hr)
      by_cases e : p+q+r=F <;> simp [he,e,mul_comm]

/-- All three sums are divided by q^m, hence the *actual* triple mass is divided by q^(2m). -/
theorem normalized_three_fourier [Fintype K] (m : ℕ) (F : K[X]) (A B C : Finset K[X])
    (u v w : K[X] → ℕ) (hc : HighAligned m F A B C) :
    (∑ χ : AddChar (Fin m → K) ℂ, χ (-lowerCoeffs m F) * coeffFourier m A u χ *
      coeffFourier m B v χ * coeffFourier m C w χ) =
      (weightedTriple F A B C u v w : ℂ) / (Nat.card K : ℂ)^(2*m) := by
  classical
  let Q := (Nat.card K : ℂ)
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := K)))
  calc
    _ = (∑ χ : AddChar (Fin m → K) ℂ, χ (-lowerCoeffs m F) * rawCoeffFourier m A u χ *
      rawCoeffFourier m B v χ * rawCoeffFourier m C w χ) / (Q^m)^3 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro χ hχ
      unfold coeffFourier
      change _ * (_ / Q^m) * (_ / Q^m) * (_ / Q^m) = _
      ring
    _ = _ := by
      rw [raw_three_fourier m F A B C u v w hc, Nat.mul_comm 2 m, pow_mul]
      change Q^m * _ / (Q^m)^3 = _ / (Q^m)^2
      field_simp [hQ]


noncomputable def fullPrimeSpectrum [Finite K] (m : ℕ) (χ : AddChar (Fin m → K) ℂ) : ℂ :=
  coeffFourier m (monicDegreePolys K m) (polyMangoldt K) χ

noncomputable def flaggedPrimeSpectrum [Finite K] (m : ℕ) (c : K)
    (χ : AddChar (Fin m → K) ℂ) : ℂ :=
  coeffFourier m ((monicDegreePolys K (m+1)).filter (fun p => p.nextCoeff=c))
    (polyMangoldt K) χ

noncomputable def flaggedCircle [Fintype K] (m : ℕ) (F : K[X]) : ℂ :=
  ∑ χ : AddChar (Fin m → K) ℂ, χ (-lowerCoeffs m F) *
    flaggedPrimeSpectrum m (F.coeff m-2) χ * fullPrimeSpectrum m χ ^ 2

noncomputable def equalDegreeCircle [Fintype K] (m : ℕ) (F : K[X]) : ℂ :=
  ∑ χ : AddChar (Fin m → K) ℂ, χ (-lowerCoeffs m F) * fullPrimeSpectrum m χ ^ 3

theorem flaggedCircle_eq_mass [Fintype K] (m : ℕ) (F : K[X])
    (hF : F.Monic) (hd : F.natDegree = m+1) :
    flaggedCircle m F = (flaggedTripleMass K F (m+1) m (F.coeff m-2) : ℂ) /
      (Nat.card K : ℂ)^(2*m) := by
  simpa only [flaggedCircle, flaggedPrimeSpectrum, fullPrimeSpectrum, flaggedTripleMass,
    pow_two, mul_assoc] using normalized_three_fourier m F _ _ _ (polyMangoldt K)
    (polyMangoldt K) (polyMangoldt K) (highAligned_flagged F hF hd)

theorem equalDegreeCircle_eq_mass [Fintype K] [CharP K 3] (m : ℕ) (F : K[X])
    (hd : F.natDegree < m) :
    equalDegreeCircle m F = (equalDegreeTripleMass K F m : ℂ)/(Nat.card K : ℂ)^(2*m) := by
  simpa only [equalDegreeCircle, fullPrimeSpectrum, equalDegreeTripleMass, pow_succ,
    pow_zero, one_mul, mul_assoc] using normalized_three_fourier m F _ _ _ (polyMangoldt K)
    (polyMangoldt K) (polyMangoldt K) (highAligned_three_equal F hd)

theorem complex_nat_ratio_re (r q k : ℕ) :
    ((r : ℂ)/(q : ℂ)^k).re = (r : ℝ)/(q : ℝ)^k := by
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- A lower bound on the real part of this concrete character sum suffices for the original witness. -/
theorem three_irreducibles_of_flagged_circle [Fintype K] (F : K[X]) (m : ℕ)
    (hm : 0 < m) (hq : 3 ≤ Nat.card K) (hF : F.Monic) (hd : F.natDegree = m+1)
    (h : (3/2 : ℝ) * m * (Nat.card K : ℝ) ^ (-((m+1 : ℕ) - (2:ℝ))/2)
      + 3 * (m+1 : ℕ) * (Nat.card K : ℝ) ^ (-(m : ℝ)/2) < (flaggedCircle m F).re) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F = g+h+k := by
  rw [flaggedCircle_eq_mass m F hF hd, complex_nat_ratio_re] at h
  exact three_irreducibles_of_flagged_cutoff F m hm hq _ h

theorem three_irreducibles_of_equal_degree_circle [Fintype K] [CharP K 3]
    (F : K[X]) (m : ℕ) (hm : 0 < m) (hq : 3 ≤ Nat.card K) (hd : F.natDegree < m)
    (h : (9/2 : ℝ) * m * (Nat.card K : ℝ) ^ (-(m : ℝ)/2) < (equalDegreeCircle m F).re) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F = g+h+k := by
  rw [equalDegreeCircle_eq_mass m F hd, complex_nat_ratio_re] at h
  exact three_irreducibles_of_equal_degree_cutoff F m hm hq h

end FqMonicThree.TracePolynomial

end

section

/-! Actual additive Parseval in the degree-m coefficient group, for both monic families. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical ComplexConjugate

variable {K : Type*} [Field K]

theorem lowerCoeffs_injOn_of_high {m : ℕ} {S : Finset K[X]}
    (h : ∀ p ∈ S, ∀ r ∈ S, ∀ k, m ≤ k → p.coeff k = r.coeff k) :
    Set.InjOn (lowerCoeffs (K:=K) m) ↑S := by
  intro p hp r hr he
  ext k
  by_cases hk : k < m
  · exact congrFun he ⟨k,hk⟩
  · exact h p hp r hr k (Nat.le_of_not_lt hk)

theorem lowerCoeffs_injOn_monic [Finite K] (m : ℕ) :
    Set.InjOn (lowerCoeffs (K:=K) m) ↑(monicDegreePolys K m) := by
  apply lowerCoeffs_injOn_of_high
  intro p hp r hr k hk
  obtain ⟨pm,pd⟩ := (mem_monicDegreePolys_iff K m p).mp hp
  obtain ⟨rm,rd⟩ := (mem_monicDegreePolys_iff K m r).mp hr
  by_cases h : k=m
  · rw [h, ← pd, pm.coeff_natDegree, pd, ← rd, rm.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p:=p) (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (p:=r) (by omega)]

theorem lowerCoeffs_injOn_flagged [Finite K] (m : ℕ) (c : K) :
    Set.InjOn (lowerCoeffs (K:=K) m)
      ↑((monicDegreePolys K (m+1)).filter (fun p => p.nextCoeff=c)) := by
  apply lowerCoeffs_injOn_of_high
  intro p hp r hr k hk
  obtain ⟨hp',hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr',ht⟩ := Finset.mem_filter.mp hr
  obtain ⟨pm,pd⟩ := (mem_monicDegreePolys_iff K (m+1) p).mp hp'
  obtain ⟨rm,rd⟩ := (mem_monicDegreePolys_iff K (m+1) r).mp hr'
  by_cases h : k=m
  · rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), pd, Nat.add_sub_cancel] at hc
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), rd, Nat.add_sub_cancel] at ht
    exact h ▸ hc.trans ht.symm
  · by_cases h' : k=m+1
    · rw [h', ← pd, pm.coeff_natDegree, pd, ← rd, rm.coeff_natDegree]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p:=p) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p:=r) (by omega)]

theorem conjugate_addChar {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) (v : G) : conj (χ v) = χ (-v) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (χ.norm_apply v)]

/-- Raw Plancherel: injectivity is on the *actual* support, not all polynomials whatsoever. -/
theorem rawCoeffFourier_plancherel [Fintype K] (m : ℕ) (S : Finset K[X])
    (u : K[X] → ℕ) (hi : Set.InjOn (lowerCoeffs (K:=K) m) ↑S) :
    (∑ χ : AddChar (Fin m → K) ℂ, ‖rawCoeffFourier m S u χ‖ ^ 2) =
      (Nat.card K : ℝ)^m * ∑ p ∈ S, (u p : ℝ)^2 := by
  classical
  let w := lowerCoeffs (K:=K) m
  have hcard : (Fintype.card (Fin m → K) : ℂ) = (Nat.card K : ℂ)^m := by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.card_eq_fintype_card]
  have hraw : (∑ χ : AddChar (Fin m → K) ℂ, rawCoeffFourier m S u χ * conj (rawCoeffFourier m S u χ)) =
      (Nat.card K : ℂ)^m * ∑ p ∈ S, (u p : ℂ)^2 := by
    calc
      _ = ∑ χ : AddChar (Fin m → K) ℂ, ∑ p ∈ S, ∑ r ∈ S,
          ((u p : ℂ) * u r) * χ (w p - w r) := by
        apply Finset.sum_congr rfl; intro χ hχ
        unfold rawCoeffFourier
        rw [map_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro p hp
        apply Finset.sum_congr rfl; intro r hr
        simp only [map_mul, map_natCast, conjugate_addChar, w, sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
      _ = ∑ p ∈ S, ∑ r ∈ S, ((u p : ℂ) * u r) *
          ∑ χ : AddChar (Fin m → K) ℂ, χ (w p-w r) := by
        rw [Finset.sum_comm (s:=Finset.univ) (t:=S)]
        apply Finset.sum_congr rfl; intro p hp
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        simp_rw [AddChar.sum_apply_eq_ite,sub_eq_zero,hcard]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p hp
        rw [Finset.sum_eq_single_of_mem p hp (fun r hr hrp => ?_)]
        · simp; ring
        · have hne : w p ≠ w r := fun h => hrp (hi hp hr h).symm
          simp [hne]
  simp_rw [Complex.mul_conj'] at hraw
  exact_mod_cast hraw

theorem coeffFourier_plancherel [Fintype K] (m : ℕ) (S : Finset K[X]) (u : K[X] → ℕ)
    (hi : Set.InjOn (lowerCoeffs (K:=K) m) ↑S) :
    (∑ χ : AddChar (Fin m → K) ℂ, ‖coeffFourier m S u χ‖^2) =
      (∑ p ∈ S, (u p : ℝ)^2)/(Nat.card K : ℝ)^m := by
  classical
  simp_rw [coeffFourier, norm_div, norm_pow, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div, rawCoeffFourier_plancherel m S u hi]
  have hn : (Nat.card K:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α:=K)))
  field_simp [hn]

theorem coeffFourier_energy_le [Fintype K] (m : ℕ) (S : Finset K[X]) (u : K[X] → ℕ)
    (hi : Set.InjOn (lowerCoeffs (K:=K) m) ↑S) (b : ℕ) (hb : ∀ p ∈ S, u p ≤ b)
    (hm : (∑ p ∈ S, u p) = Nat.card K ^ m) :
    (∑ χ : AddChar (Fin m → K) ℂ, ‖coeffFourier m S u χ‖^2) ≤ b := by
  classical
  rw [coeffFourier_plancherel m S u hi]
  have hp : (0 : ℝ) < (Nat.card K : ℝ)^m := by
    apply pow_pos
    exact_mod_cast (Nat.card_pos (α:=K))
  apply (div_le_iff₀ hp).mpr
  have h : ∑ p ∈ S, (u p)^2 ≤ b * Nat.card K ^ m := by
    calc
      _ ≤ ∑ p ∈ S, b * u p := by
        apply Finset.sum_le_sum
        intro p hs
        rw [Nat.pow_two]
        exact Nat.mul_le_mul_right _ (hb p hs)
      _ = _ := by rw [← Finset.mul_sum, hm]
  exact_mod_cast h

theorem full_spectrum_energy_le [Fintype K] (m : ℕ) (hm : 0 < m) :
    (∑ χ : AddChar (Fin m → K) ℂ, ‖fullPrimeSpectrum m χ‖^2) ≤ m := by
  apply coeffFourier_energy_le m (monicDegreePolys K m) (polyMangoldt K)
    (lowerCoeffs_injOn_monic m) m (weight_le_on_monic_subset Finset.Subset.rfl)
  exact monic_mangoldt_mass K m hm

theorem flagged_spectrum_energy_le [Fintype K] (m : ℕ) (c : K) :
    (∑ χ : AddChar (Fin m → K) ℂ, ‖flaggedPrimeSpectrum m c χ‖^2) ≤ m+1 := by
  have h := coeffFourier_energy_le m _ (polyMangoldt K) (lowerCoeffs_injOn_flagged m c) (m+1)
    (weight_le_on_monic_subset (Finset.filter_subset _ _)) (by
      simpa only [Nat.add_sub_cancel] using monic_firstCoeff_mangoldt_mass K (m+1) (Nat.succ_pos m) c)
  simpa only [flaggedPrimeSpectrum, Nat.cast_add, Nat.cast_one] using h

end FqMonicThree.TracePolynomial

end

section

/-! Reindex the dual group by the explicit Laurent coefficient vector of each frequency. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

def dotWith {m : ℕ} (a : Fin m → K) : (Fin m → K) →+ K where
  toFun v := ∑ i, a i * v i
  map_zero' := by simp
  map_add' v v' := by simp [mul_add, Finset.sum_add_distrib]

/-- Coefficient of T^-1 in (a₀T^-1+...+a_{m-1}T^-m)p(T), inside the base additive character. -/
def frequencyChar {m : ℕ} (ψ : AddChar K ℂ) (a : Fin m → K) : AddChar (Fin m → K) ℂ :=
  ψ.compAddMonoidHom (dotWith a)

theorem frequencyChar_coeff {m : ℕ} (ψ : AddChar K ℂ) (a : Fin m → K) (p : K[X]) :
    frequencyChar ψ a (lowerCoeffs m p) = ψ (∑ i : Fin m, a i * p.coeff i) := rfl

private theorem dotWith_single {m : ℕ} (a : Fin m → K) (i : Fin m) (y : K) :
    dotWith a (fun j => if j=i then y else 0) = a i * y := by
  change (∑ j, a j * (if j=i then y else 0)) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem frequencyChar_injective {m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Injective (frequencyChar (m:=m) ψ) := by
  intro a b hab
  funext i
  apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
  ext y
  have h := DFunLike.congr_fun hab (fun j => if j=i then y else 0)
  change ψ (dotWith a _) = ψ (dotWith b _) at h
  simpa only [dotWith_single, AddChar.mulShift_apply] using h

theorem frequencyChar_bijective [Fintype K] (m : ℕ) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective (frequencyChar (m:=m) ψ) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨frequencyChar_injective ψ hψ, (AddChar.card_eq (α:=Fin m → K)).symm⟩

noncomputable def frequencyEquiv [Fintype K] (m : ℕ) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (Fin m → K) ≃ AddChar (Fin m → K) ℂ := Equiv.ofBijective _ (frequencyChar_bijective m ψ hψ)

theorem sum_frequencyCoords [Fintype K] {M : Type*} [AddCommMonoid M] (m : ℕ)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (W : AddChar (Fin m → K) ℂ → M) :
    (∑ a : Fin m → K, W (frequencyChar ψ a)) = ∑ χ : AddChar (Fin m → K) ℂ, W χ :=
  (frequencyEquiv m ψ hψ).sum_comp W

theorem exists_nontrivial_baseChar (K : Type*) [Field K] [Finite K] :
    ∃ ψ : AddChar K ℂ, ψ ≠ 1 := by
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)
  exact ⟨ψ, AddChar.ne_one_iff.mpr ⟨_, hψ⟩⟩

/-- The two-degree identity in the *actual* q^m-vector parameter, not only in the abstract dual. -/
theorem flagged_coord_circle_eq_mass [Fintype K] (m : ℕ) (F : K[X]) (hF : F.Monic)
    (hd : F.natDegree=m+1) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ a : Fin m → K, frequencyChar ψ a (-lowerCoeffs m F) *
      flaggedPrimeSpectrum m (F.coeff m-2) (frequencyChar ψ a) * fullPrimeSpectrum m (frequencyChar ψ a)^2) =
      (flaggedTripleMass K F (m+1) m (F.coeff m-2) : ℂ)/(Nat.card K : ℂ)^(2*m) := by
  rw [← flaggedCircle_eq_mass m F hF hd]
  exact sum_frequencyCoords m ψ hψ (fun χ => χ (-lowerCoeffs m F) *
    flaggedPrimeSpectrum m (F.coeff m-2) χ * fullPrimeSpectrum m χ ^ 2)

theorem equal_coord_circle_eq_mass [Fintype K] [CharP K 3] (m : ℕ) (F : K[X])
    (hd : F.natDegree < m) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ a : Fin m → K, frequencyChar ψ a (-lowerCoeffs m F) *
      fullPrimeSpectrum m (frequencyChar ψ a)^3) =
      (equalDegreeTripleMass K F m : ℂ)/(Nat.card K : ℂ)^(2*m) := by
  rw [← equalDegreeCircle_eq_mass m F hd]
  exact sum_frequencyCoords m ψ hψ (fun χ => χ (-lowerCoeffs m F) * fullPrimeSpectrum m χ ^ 3)

theorem full_coord_energy_le [Fintype K] (m : ℕ) (hm : 0 < m)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ a : Fin m → K, ‖fullPrimeSpectrum m (frequencyChar ψ a)‖^2) ≤ m := by
  exact (sum_frequencyCoords m ψ hψ (fun χ => ‖fullPrimeSpectrum m χ‖^2)).le.trans
    (full_spectrum_energy_le m hm)

theorem flagged_coord_energy_le [Fintype K] (m : ℕ) (c : K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ a : Fin m → K, ‖flaggedPrimeSpectrum m c (frequencyChar ψ a)‖^2) ≤ m+1 := by
  exact (sum_frequencyCoords m ψ hψ (fun χ => ‖flaggedPrimeSpectrum m c χ‖^2)).le.trans
    (flagged_spectrum_energy_le m c)

end FqMonicThree.TracePolynomial

end
