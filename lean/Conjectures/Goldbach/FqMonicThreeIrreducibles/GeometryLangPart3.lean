import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart2
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial

section

namespace GoldbachDesk.Hayes
open Polynomial UniqueFactorizationMonoid
variable {k : Type*} [Field k]

theorem reverseOriginCoprime (P : k[X]) (m : P.Monic) (l : ℕ) :
    IsCoprime (jetModulus k l) P.reverse := by
  have h : IsCoprime (X : k[X]) P.reverse := (irreducible_X.isCoprime_or_dvd _).resolve_right (by
    rw [X_dvd_iff, coeff_zero_reverse,m.leadingCoeff]; exact one_ne_zero)
  exact h.pow_left

noncomputable def hayesPolynomialClass (g : k[X]) (l : ℕ) (P : k[X])
    (m : P.Monic) (c : IsCoprime g P) : hayesPrincipalGroup g l :=
  let a := polyResidueUnit g P c
  let h := jetModulus k l
  let b := polyResidueUnit h P.reverse (reverseOriginCoprime P m l)
  ⟨(a,b), by
    apply Units.ext
    change AdjoinRoot.lift (RingHom.id k) 0 _ (b : AdjoinRoot h) = 1
    rw [show (b : AdjoinRoot h) = AdjoinRoot.mk h P.reverse from polyResidueVal _ _ _,
      AdjoinRoot.lift_mk,eval₂_id,← coeff_zero_eq_eval_zero,coeff_zero_reverse,m.leadingCoeff]⟩

theorem hayesPolynomialClassValues (g : k[X]) (l : ℕ) (P : k[X])
    (m : P.Monic) (c : IsCoprime g P) :
    let a := hayesPolynomialClass g l P m c
    (a.val.1 : AdjoinRoot g) = AdjoinRoot.mk _ P ∧
    (a.val.2 : AdjoinRoot (jetModulus k l)) = AdjoinRoot.mk _ P.reverse :=
  ⟨polyResidueVal _ _ c,polyResidueVal _ _ (reverseOriginCoprime P m l)⟩

theorem hayesClassExt (g : k[X]) (l : ℕ) (a b : hayesPrincipalGroup g l)
    (hf : (a.val.1 : AdjoinRoot g) = b.val.1)
    (hi : (a.val.2 : AdjoinRoot (jetModulus k l)) = b.val.2) : a = b :=
  Subtype.ext (Prod.ext (Units.ext hf) (Units.ext hi))

theorem hayesPolynomialClassOne (g : k[X]) (l : ℕ) :
    hayesPolynomialClass g l 1 monic_one isCoprime_one_right = 1 := by
  have h := hayesPolynomialClassValues g l 1 monic_one isCoprime_one_right
  apply hayesClassExt
  · change _ = (1 : AdjoinRoot g)
    exact h.1.trans (map_one _)
  · change _ = (1 : AdjoinRoot (jetModulus k l))
    have he : (1 : k[X]).reverse = 1 := by simp only [reverse,natDegree_one,reflect_one,pow_zero]
    exact h.2.trans ((congrArg (AdjoinRoot.mk _) he).trans (map_one _))

theorem hayesPolynomialClassMul (g : k[X]) (l : ℕ) (P Q : k[X]) (hp : P.Monic) (hq : Q.Monic)
    (cp : IsCoprime g P) (cq : IsCoprime g Q) :
    hayesPolynomialClass g l (P*Q) (hp.mul hq) (cp.mul_right cq) =
      hayesPolynomialClass g l P hp cp * hayesPolynomialClass g l Q hq cq := by
  have h := hayesPolynomialClassValues g l (P*Q) (hp.mul hq) (cp.mul_right cq)
  have t := hayesPolynomialClassValues g l P hp cp
  have v := hayesPolynomialClassValues g l Q hq cq
  apply hayesClassExt
  · exact h.1.trans ((map_mul _ _ _).trans (congrArg₂ (·*·) t.1.symm v.1.symm))
  · rw [reverse_mul_of_domain] at h
    exact h.2.trans ((map_mul _ _ _).trans (congrArg₂ (·*·) t.2.symm v.2.symm))

theorem monicFactorInd (R : k[X] → Prop) (h1 : R 1)
    (hm : ∀ P Q, P.Monic → Q.Monic → R P → R Q → R (P*Q))
    (hi : ∀ P, P.Monic → Irreducible P → R P) : ∀ P, P.Monic → R P := by
  classical
  intro P hp
  have he : (normalizedFactors P).prod = P := by
    simpa only [hp.leadingCoeff, C_1, one_mul] using leadingCoeff_mul_prod_normalizedFactors P
  have step (s : Multiset k[X]) (h : ∀ z ∈ s, Irreducible z ∧ z.Monic) : R s.prod ∧ s.prod.Monic := by
    induction s using Multiset.induction with
    | empty => exact ⟨h1,monic_one⟩
    | cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨t,mt⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
      rw [Multiset.prod_cons]
      exact ⟨hm a s.prod ha.2 mt (hi a ha.2 ha.1) t,ha.2.mul mt⟩
  rw [←he]
  exact (step _ (fun z hz => let h := (Polynomial.mem_normalizedFactors_iff hp.ne_zero).mp hz;
    ⟨h.1,h.2.1⟩)).1

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k Ω : Type*} [Field k] [Field Ω] [Fintype k]
theorem orbitFrobApply (p e d : ℕ) [ExpChar Ω p] (x : Ω) :
    iterateFrobenius Ω p (e*d) x = x^(p^e)^d := by
  simp only [iterateFrobenius_def,pow_mul]

theorem residueOrbitIdentity (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k = p^e)
    (A : k →+* Ω) (g : k[X]) (P b : Ω[X]) (d : ℕ)
    (hf : g.map A ∣ P.map (iterateFrobenius Ω p e)-P*b) :
    let G := g.map A
    AdjoinRoot.mk G (P.map (iterateFrobenius Ω p (e*d))) =
      AdjoinRoot.mk G P * AdjoinRoot.mk G (∏ i ∈ Finset.range d, b.map (iterateFrobenius Ω p (e*i))) := by
  let G := g.map A
  let F := fun i => iterateFrobenius Ω p (e*i)
  have comp (i : ℕ) : (F i).comp (iterateFrobenius Ω p e)=F (i+1) := by
    ext x
    change (x^(p^e))^(p^(e*i)) = x^(p^(e*(i+1)))
    rw [← pow_mul,Nat.mul_succ, pow_add,Nat.mul_comm (p^e)]
  have fixed (i : ℕ) : G.map (F i) = G := by
    ext j
    simp only [G,coeff_map,F,orbitFrobApply,← hc,← map_pow]
    have ht : ∀ (y : k) (n : ℕ), y^(Fintype.card k)^n=y := by
      intro y n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,pow_mul,ih,FiniteField.pow_card]
    rw [ht]
  change AdjoinRoot.mk G (P.map (F d)) = AdjoinRoot.mk G P * AdjoinRoot.mk G (∏ i ∈ Finset.range d, b.map (F i))
  induction d with
  | zero => simp only [F,Nat.mul_zero,iterateFrobenius_zero,Polynomial.map_id,Finset.range_zero,Finset.prod_empty,map_one,mul_one]
  | succ n ih =>
    have hr := Polynomial.map_dvd (F n) hf
    rw [show (g.map A).map (F n)=g.map A from fixed n,Polynomial.map_sub,
      Polynomial.map_map,comp,Polynomial.map_mul] at hr
    have he := AdjoinRoot.mk_eq_mk.mpr hr
    rw [map_mul] at he
    rw [Finset.prod_range_succ,map_mul,← mul_assoc]
    exact he.trans (congrArg (fun y : AdjoinRoot G => y*AdjoinRoot.mk G (b.map (F n))) ih)

theorem identifyClosedResidue (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k=p^e)
    (A : k →+* Ω) (g : k[X]) (hg : g.Monic) (P b : Ω[X]) (d : ℕ) (D C : k[X])
    (u : IsCoprime (g.map A) P)
    (h1 : g.map A ∣ P.map (iterateFrobenius Ω p e)-P*b)
    (h2 : g.map A ∣ P.map (iterateFrobenius Ω p (e*d))-P*D.map A)
    (hp : C.map A = ∏ i ∈ Finset.range d, b.map (iterateFrobenius Ω p (e*i))) :
    AdjoinRoot.mk g D = AdjoinRoot.mk g C := by
  let G := g.map A
  have e1 := residueOrbitIdentity p e hc A g P b d h1
  have e2 := AdjoinRoot.mk_eq_mk.mpr h2
  rw [map_mul] at e2
  rw [← hp] at e1
  apply residueBaseMapInjective A g hg
  rw [residueBaseMapMk,residueBaseMapMk]
  exact ((coprimeIffResidueUnit G P).mp u).mul_left_cancel (e2.symm.trans e1)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]

theorem transportBezout (B : Subalgebra k E) (G W u v : B[X])
    (h : u.map B.val.toRingHom*G.map B.val.toRingHom+
      v.map B.val.toRingHom*W.map B.val.toRingHom=1) : IsCoprime G W := by
  refine ⟨u,v,Polynomial.map_injective B.val.toRingHom Subtype.val_injective ?_⟩
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] using h

theorem twoUnitFiniteModel [FiniteDimensional K E] (g h : k[X]) (W Z : E[X])
    (w : IsCoprime (g.map (algebraMap k E)) W) (z : IsCoprime (h.map (algebraMap k E)) Z)
    (S : Finset E) : ∃ B : Subalgebra k E, Algebra.FiniteType k B ∧ (∀ x ∈ S, x ∈ B) ∧
      (∀ (s : E ≃ₐ[K] E) (x : E), x ∈ B → s x ∈ B) ∧ ∃ U V : B[X],
        U.map B.val.toRingHom = W ∧ V.map B.val.toRingHom = Z ∧
        IsCoprime (g.map (algebraMap k B)) U ∧ IsCoprime (h.map (algebraMap k B)) V := by
  classical
  obtain ⟨a,b,hab⟩ := w
  obtain ⟨c,d,hcd⟩ := z
  let L : Finset E[X] := {W,Z,a,b,c,d}
  obtain ⟨B,ft,inc,st,lift⟩ := stablePolynomialModel (k:=k) (K:=K) S L
  obtain ⟨U,hU⟩ := lift W (by simp [L])
  obtain ⟨V,hV⟩ := lift Z (by simp [L])
  obtain ⟨u,hu⟩ := lift a (by simp [L])
  obtain ⟨v,hv⟩ := lift b (by simp [L])
  obtain ⟨s,hs⟩ := lift c (by simp [L])
  obtain ⟨t,ht⟩ := lift d (by simp [L])
  have incP (P : k[X]) : (P.map (algebraMap k B)).map B.val.toRingHom=P.map (algebraMap k E) := by
    rw [Polynomial.map_map]; rfl
  refine ⟨B,ft,inc,st,U,V,hU,hV,transportBezout B _ _ u v ?_,transportBezout B _ _ s t ?_⟩
  · rw [hu,hv,hU,incP]; exact hab
  · rw [hs,ht,hV,incP]; exact hcd

theorem polynomialDisplacement {k E : Type*} [Field k] [Field E] (j : k →+* E)
    (g : k[X]) (s : E →+* E) (hs : s.comp j=j) (u : (AdjoinRoot (g.map j))ˣ)
    (a : (AdjoinRoot g)ˣ) (W D : E[X]) (D0 : k[X])
    (hW : (u : AdjoinRoot (g.map j))=AdjoinRoot.mk _ W) (hD : D=D0.map j)
    (h0 : AdjoinRoot.mk g D0=(a : AdjoinRoot g))
    (he : coeffOverUnits j g s hs u = baseUnitMap j g a * u) :
    g.map j ∣ W.map s-W*D := by
  have v := congrArg (fun y : (AdjoinRoot (g.map j))ˣ => (y : AdjoinRoot (g.map j))) he
  change coeffOverRing j g s hs (u : AdjoinRoot (g.map j)) =
    AdjoinRoot.map j g _ _ (a : AdjoinRoot g)*(u : AdjoinRoot (g.map j)) at v
  rw [hW,coeffOverRingMk,←h0,residueBaseMapMk,mul_comm,←map_mul,←hD] at v
  exact AdjoinRoot.mk_eq_mk.mp v

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k D : Type*} [Field k] [Group D]

theorem pairClassForProducts (g B : k[X]) (l : ℕ) (c : D)
    (H : Subgroup (hayesPrincipalGroup g l × D))
    (hi : ∀ (h : k[X]) (hM : h.Monic) (hc : IsCoprime g h), IsCoprime B h → Irreducible h →
      (hayesPolynomialClass g l h hM hc,c^h.natDegree) ∈ H)
    (P : k[X]) (hm : P.Monic) (hc : IsCoprime g P) (hB : IsCoprime B P) :
    (hayesPolynomialClass g l P hm hc,c^P.natDegree) ∈ H := by
  let R : k[X] → Prop := fun h => ∀ (u : h.Monic) (w : IsCoprime g h), IsCoprime B h →
    (hayesPolynomialClass g l h u w, c^h.natDegree) ∈ H
  apply monicFactorInd R (P := P) _ _ _ hm hm hc hB
  · intro _ _ _
    rw [hayesPolynomialClassOne, natDegree_one, pow_zero]; exact H.one_mem
  · intro P Q hP hQ hp hq hM hc' hB'
    have hn := hc'.of_mul_right_left
    have ht := hc'.of_mul_right_right
    have aa := hp hP hn hB'.of_mul_right_left
    have bb := hq hQ ht hB'.of_mul_right_right
    rw [hayesPolynomialClassMul g l P Q hP hQ hn ht, natDegree_mul hP.ne_zero hQ.ne_zero, pow_add]
    exact H.mul_mem aa bb
  · intro h m irr m' v h'
    exact hi h m' v h' irr

theorem particularDegreeAll (g B : k[X]) (hg : g.Monic) (hb : B.Monic) (co : IsCoprime g B)
    (l : ℕ) (c : D) (H : Subgroup (hayesPrincipalGroup g l × D))
    (hi : ∀ (h : k[X]) (hM : h.Monic) (hc : IsCoprime g h), IsCoprime B h → Irreducible h →
      (hayesPolynomialClass g l h hM hc,c^h.natDegree) ∈ H)
    (m : ℕ) (hm : g.natDegree+B.natDegree+l ≤ m) (a : hayesPrincipalGroup g l) :
    (a,c^m) ∈ H := by
  obtain ⟨P,hP,hn,hf,hI,hB⟩ := exactMixedClassSurjection g B hg hb co l m hm a
  have hp := (coprimeIffResidueUnit g P).mpr (by rw [hf]; exact a.val.1.isUnit)
  have hcp : IsCoprime B P := by
    have h := IsCoprime.add_one_right_of_dvd hB
    simpa only [sub_add_cancel] using h
  have h := hayesPolynomialClassValues g l P hP hp
  have ht := pairClassForProducts g B l c H hi P hP hp hcp
  rw [hayesClassExt g l _ a (h.1.trans hf) (h.2.trans hI),hn] at ht
  exact ht

theorem frobeniusImageCrt (g B : k[X]) (hg : g.Monic) (hb : B.Monic) (co : IsCoprime g B)
    (l : ℕ) (c : D) (H : Subgroup (hayesPrincipalGroup g l × D))
    (hi : ∀ (h : k[X]) (hM : h.Monic) (hc : IsCoprime g h), IsCoprime B h → Irreducible h →
      (hayesPolynomialClass g l h hM hc,c^h.natDegree) ∈ H) :
    (1,c) ∈ H ∧ ∀ a : hayesPrincipalGroup g l, (a,1) ∈ H := by
  let m := g.natDegree+B.natDegree+l
  have hx := particularDegreeAll g B hg hb co l c H hi
  have h1 := H.mul_mem (H.inv_mem (hx m le_rfl 1)) (hx (m+1) (Nat.le_succ _) 1)
  change ((1 : hayesPrincipalGroup g l)⁻¹ * 1, (c^m)⁻¹*c^(m+1)) ∈ H at h1
  rw [inv_one, mul_one, pow_succ, inv_mul_cancel_left] at h1
  refine ⟨h1,fun a => ?_⟩
  have h0 := H.mul_mem (hx m le_rfl a) (H.inv_mem (hx m le_rfl 1))
  change (a*1⁻¹,c^m*(c^m)⁻¹) ∈ H at h0
  rwa [inv_one,mul_one,mul_inv_cancel] at h0

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra K E]

structure arithmeticData (p e : ℕ) [ExpChar E p] (j : k →+* E) (g : k[X]) (l : ℕ)
    (x : E) (W Z : E[X]) (r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l) : Prop where
  unitF : IsCoprime (g.map j) W
  unitI : IsCoprime ((jetModulus k l).map j) Z
  langF : g.map j ∣ W.map (iterateFrobenius E p e)-W*(X-C x)
  langI : (jetModulus k l).map j ∣ Z.map (iterateFrobenius E p e)-Z*(1-C x*X)
  moveF : ∀ (s : E ≃ₐ[K] E) (D : k[X]), AdjoinRoot.mk g D=((r s).val.1 : AdjoinRoot g) →
    g.map j ∣ W.map s.toRingHom-W*D.map j
  moveI : ∀ (s : E ≃ₐ[K] E) (D : k[X]),
    AdjoinRoot.mk (jetModulus k l) D=((r s).val.2 : AdjoinRoot (jetModulus k l)) →
    (jetModulus k l).map j ∣ Z.map s.toRingHom-Z*D.map j

theorem arithmeticOfUnits (p e : ℕ) [ExpChar E p] (A : k →+* K) (g : k[X]) (l : ℕ)
    (x : K) (W Z : E[X]) (hD : sourceSpec p e (g.map A) x l W Z)
    (u : mixedOver ((algebraMap K E).comp A) g l)
    (r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l)
    (wu : (u.1 : AdjoinRoot (g.map ((algebraMap K E).comp A))) = AdjoinRoot.mk _ W)
    (zu : (u.2 : AdjoinRoot ((jetModulus k l).map ((algebraMap K E).comp A))) = AdjoinRoot.mk _ Z)
    (act : ∀ s, mixedCoeffAction A g l s u=mixedBaseLift ((algebraMap K E).comp A) g l (r s)*u) :
    arithmeticData p e ((algebraMap K E).comp A) g l (algebraMap K E x) W Z r := by
  let j := (algebraMap K E).comp A
  have gm : (g.map A).map (algebraMap K E)=g.map j := Polynomial.map_map _ _ _
  have im : (jetModulus K l).map (algebraMap K E)=(jetModulus k l).map j := by
    simp only [jetModulus,Polynomial.map_pow,Polynomial.map_X]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← gm]; exact hD.unitF
  · rw [← im]; exact hD.unitI
  · rw [← gm]; exact hD.eqF
  · rw [← im]; exact hD.eqI
  · intro s D h
    exact polynomialDisplacement j g s.toRingHom (autConstantEmbedding A s) u.1 (r s).val.1
      W (D.map j) D wu rfl h (congrArg Prod.fst (act s))
  · intro s D h
    exact polynomialDisplacement j (jetModulus k l) s.toRingHom (autConstantEmbedding A s) u.2 (r s).val.2
      Z (D.map j) D zu rfl h (congrArg Prod.snd (act s))

theorem hasArithmeticData [Fintype k] (p e : ℕ) [ExpChar K p] [ExpChar E p]
    (hc : Fintype.card k=p^e) (A : k →+* K) (g : k[X]) (hg : g.Monic) (l : ℕ)
    (x : K) (hx : (g.map A).eval x ≠ 0) (U V : E[X]) (sp : sourceSpec p e (g.map A) x l U V) :
    let S := sourceField K U V
    let j := (algebraMap K S).comp A
    ∃ (W Z : S[X]) (r : (S ≃ₐ[K] S) →* hayesPrincipalGroup g l),
      Function.Injective r ∧ arithmeticData p e j g l (algebraMap K S x) W Z r := by
  let S := sourceField K U V
  let j := (algebraMap K S).comp A
  obtain ⟨W,Z,u,r,wU,zV,wu,zu,inj,act⟩ := faithfulSourceTranslations p e hc A g hg x hx l U V sp
  obtain ⟨W',Z',hw,hz,hD⟩ := sourceCoordinateDescends p e (g.map A) (hg.map A) x l U V sp
  have ew : W'=W := Polynomial.map_injective S.val.toRingHom S.val.injective (hw.trans wU.symm)
  have ez : Z'=Z := Polynomial.map_injective S.val.toRingHom S.val.injective (hz.trans zV.symm)
  rw [ew,ez] at hD
  exact ⟨W,Z,r,inj,arithmeticOfUnits p e A g l x W Z hD u r wu zu act⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial

theorem closedPointFactorProducts {k Ω : Type*} [Field k] [Field Ω] [Fintype k]
    [Algebra k Ω] (p e : ℕ) [ExpChar Ω p] (hc : Fintype.card k=p^e)
    (x : Ω) (P : k[X]) (hp : P=minpoly k x) (hi : IsIntegral k x) :
    P.map (algebraMap k Ω) =
      ∏ i ∈ Finset.range P.natDegree, (X-C x).map (iterateFrobenius Ω p (e*i)) ∧
    P.reverse.map (algebraMap k Ω) =
      ∏ i ∈ Finset.range P.natDegree, (1-C x*X).map (iterateFrobenius Ω p (e*i)) := by
  subst P
  have h := closedPointMinpolyProduct p e hc x hi
  constructor
  · rw [h]
    simp only [orbitMonic, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, orbitFrobApply,hc]
  · rw [reverseMapsField,h,reverseOrbitMonic]
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_mul,orbitFrobApply,hc]

theorem residueAtPrime {k K E Ω : Type*} [Field k] [Field K] [Field E] [Field Ω]
    [Fintype k] [Algebra K E] [Algebra k E]
    (p e : ℕ) [ExpChar E p] [ExpChar Ω p] (hc : Fintype.card k = p^e)
    (B : Subalgebra k E) (st : ∀ (s : E ≃ₐ[K] E) (z : E), z ∈ B → s z ∈ B)
    (s : E ≃ₐ[K] E) (v : B →+* Ω) (A : k →+* Ω) (hv : ∀ a, v (algebraMap k B a)=A a)
    (d : ℕ) (g D H : k[X]) (hg : g.Monic) (W b : B[X])
    (unit : IsCoprime (g.map (algebraMap k B)) W)
    (frob : g.map (algebraMap k E) ∣ (W.map B.val.toRingHom).map (iterateFrobenius E p e)-
      W.map B.val.toRingHom*b.map B.val.toRingHom)
    (transl : g.map (algebraMap k E) ∣ (W.map B.val.toRingHom).map s.toRingHom-
      W.map B.val.toRingHom*D.map (algebraMap k E))
    (coeff : ∀ i, v (atModel st s (W.coeff i))=(v (W.coeff i))^(Fintype.card k)^d)
    (norm : H.map A=∏ i ∈ Finset.range d,(b.map v).map (iterateFrobenius Ω p (e*i))) :
    AdjoinRoot.mk g D = AdjoinRoot.mk g H := by
  let jB := algebraMap k B
  let jE := algebraMap k E
  have hI (T : k[X]) : (T.map jB).map B.val.toRingHom=T.map jE := by
    rw [Polynomial.map_map]; rfl
  have hV (T : k[X]) : (T.map jB).map v=T.map A := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext hv
  have ul := unit.map (Polynomial.mapRingHom v)
  change IsCoprime ((g.map jB).map v) (W.map v) at ul
  rw [hV] at ul
  have hL := transportLangRelation p e B v (g.map jB) W b (hg.map _) ((hI g) ▸ frob)
  rw [hV] at hL
  have hS := transportModelDisplacement B st s v (iterateFrobenius Ω p (e*d)) (g.map jB)
    W (D.map jB) (hg.map _) (fun i => by rw [orbitFrobApply,←hc]; exact coeff i)
    (by rw [hI,hI]; exact transl)
  rw [hV,hV] at hS
  exact identifyClosedResidue p e hc A g hg _ _ d D H ul hL hS norm

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k Γ D : Type*} [Field k] [Group Γ] [Group D]

theorem faithfulProjectionForcesConstants (g B : k[X]) (hg : g.Monic) (hb : B.Monic)
    (co : IsCoprime g B) (l : ℕ) (r : Γ →* hayesPrincipalGroup g l) (hr : Function.Injective r)
    (d : Γ →* D) (c : D)
    (hi : ∀ (h : k[X]) (hm : h.Monic) (hc : IsCoprime g h), IsCoprime B h → Irreducible h →
      ∃ s : Γ, r s = hayesPolynomialClass g l h hm hc ∧ d s = c^h.natDegree) :
    Function.Surjective r ∧ c = 1 := by
  let f := r.prod d
  have hp := frobeniusImageCrt g B hg hb co l c f.range (fun h hm hc hv ht => by
    obtain ⟨s,hs,hd⟩ := hi h hm hc hv ht
    exact ⟨s,Prod.ext hs hd⟩)
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨s,hs⟩ := hp.2 a
    exact ⟨s,congrArg Prod.fst hs⟩
  · obtain ⟨s,hs⟩ := hp.1
    have he : r s = 1 := congrArg Prod.fst hs
    have h1 : s = 1 := hr (he.trans r.map_one.symm)
    have h2 : d s = c := congrArg Prod.snd hs
    rw [h1,map_one] at h2
    exact h2.symm

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k K E Ω : Type*} [Field k] [Field K] [Field E] [Field Ω]
    [Fintype k] [Algebra k E] [Algebra K E] [Algebra k Ω]

theorem identifyClosedClass (p e : ℕ) [ExpChar E p] [ExpChar Ω p] (hc : Fintype.card k = p^e)
    (g : k[X]) (hg : g.Monic) (l : ℕ) (x0 : E) (W Z : E[X])
    (r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l) (data : arithmeticData p e (algebraMap k E) g l x0 W Z r)
    (B : Subalgebra k E) (st : ∀ (s : E ≃ₐ[K] E) (z : E), z ∈ B → s z ∈ B)
    (U V : B[X]) (hU : U.map B.val.toRingHom=W) (hV : V.map B.val.toRingHom=Z)
    (uU : IsCoprime (g.map (algebraMap k B)) U)
    (uV : IsCoprime ((jetModulus k l).map (algebraMap k B)) V)
    (bX : B) (hX : bX.val = x0) (s : E ≃ₐ[K] E) (v : B →+* Ω)
    (hv : ∀ a, v (algebraMap k B a)=algebraMap k Ω a) (x : Ω) (bxx : v bX=x)
    (P : k[X]) (m : P.Monic) (cp : IsCoprime g P) (hp : P=minpoly k x)
    (hi : IsIntegral k x)
    (wC : ∀ i, v (atModel st s (U.coeff i))=(v (U.coeff i))^(Fintype.card k)^P.natDegree)
    (zC : ∀ i, v (atModel st s (V.coeff i))=(v (V.coeff i))^(Fintype.card k)^P.natDegree) :
    r s = hayesPolynomialClass g l P m cp := by
  let d := P.natDegree
  let A := algebraMap k Ω
  let h := jetModulus k l
  have np := closedPointFactorProducts p e hc x P hp hi
  have rv := hayesPolynomialClassValues g l P m cp
  obtain ⟨D,hD⟩ := AdjoinRoot.mk_surjective ((r s).val.1 : AdjoinRoot g)
  obtain ⟨I,hI⟩ := AdjoinRoot.mk_surjective ((r s).val.2 : AdjoinRoot h)
  have xm : B.val.toRingHom bX = x0 := hX
  have fX : (X-C bX : B[X]).map v = (X-C x : Ω[X]) := by
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,bxx]
  have iX : (1-C bX*X : B[X]).map v = (1-C x*X : Ω[X]) := by
    rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,bxx]
  have cf := residueAtPrime p e hc B st s v A hv d g D P hg U (X-C bX) uU
    (by rw [hU,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,xm]; exact data.langF)
    (by rw [hU]; exact data.moveF s D hD) wC (by
      rw [fX]
      exact np.1)
  have ci := residueAtPrime p e hc B st s v A hv d h I P.reverse (jetModulusMonic k l)
    V (1-C bX*X) uV (by
      rw [hV,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,xm]
      exact data.langI) (by rw [hV]; exact data.moveI s I hI) zC (by
      rw [iX]
      exact np.2)
  exact hayesClassExt g l _ _ (hD.symm.trans (cf.trans rv.1.symm)) (hI.symm.trans (ci.trans rv.2.symm))

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
universe u

noncomputable def allCoeffs {R : Type*} [Semiring R] (W : R[X]) : Finset R := by
  classical
  exact insert 0 (W.support.image W.coeff)

theorem inAllCoeffs {R : Type*} [Semiring R] (W : R[X]) (i : ℕ) : W.coeff i ∈ allCoeffs W := by
  classical
  by_cases h : W.coeff i=0
  · rw [h]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_support_iff.mpr h,rfl⟩)

variable {k Ω : Type u} [Field k] [Field Ω] [Fintype k] [Algebra k Ω] [IsAlgClosed Ω]
variable {E : Type*} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [IsGalois (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]

theorem primeClassSimultaneous (p e : ℕ) [ExpChar E p] [ExpChar Ω p] [PerfectRing Ω p]
    (hc : Fintype.card k=p^e) (g : k[X]) (hg : g.Monic) (l : ℕ) (W Z : E[X])
    (r : (E ≃ₐ[RatFunc k] E) →* hayesPrincipalGroup g l)
    (data : arithmeticData p e (algebraMap k E) g l (algebraMap (RatFunc k) E RatFunc.X) W Z r)
    (D : IntermediateField k E) [Fintype D]
    (stD : ∀ (s : E ≃ₐ[RatFunc k] E) (z : E), z ∈ D → s z ∈ D) :
    ∃ H : k[X], H.Monic ∧ IsCoprime g H ∧
      ∀ (P : k[X]) (m : P.Monic) (cp : IsCoprime g P), IsCoprime H P → Irreducible P →
        ∃ s : E ≃ₐ[RatFunc k] E, r s=hayesPolynomialClass g l P m cp ∧
          ∀ z : D, s z.val = z.val^(Fintype.card k)^P.natDegree := by
  classical
  let x0 := algebraMap (RatFunc k) E RatFunc.X
  let DC : Finset E := Finset.univ.image (Subtype.val : D → E)
  obtain ⟨B,ft,inc,st,U,V,hU,hV,uU,uV⟩ := twoUnitFiniteModel (K:=RatFunc k) g
    (jetModulus k l) W Z data.unitF data.unitI (insert x0 DC)
  let : Algebra.FiniteType k B := ft
  let bX : B := ⟨x0,inc x0 (Finset.mem_insert_self _ _)⟩
  have incD (z : D) : z.val ∈ B := inc _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))
  let jD : D →+* B :=
    { toFun := fun z => ⟨z.val,incD z⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  let T : Finset B := (allCoeffs U ∪ allCoeffs V) ∪ Finset.univ.image jD
  obtain ⟨H,hm,hgH,action⟩ := primeModelAction (Ω:=Ω) p e hc g B st bX rfl T
  refine ⟨H,hm,hgH,fun P m cp cH irr => ?_⟩
  obtain ⟨x,v,s,hp,hx,hv,hs⟩ := action P m irr cp cH
  have hi : IsIntegral k x := ⟨P,m,by rw [hp]; exact minpoly.aeval k x⟩
  refine ⟨s,identifyClosedClass p e hc g hg l x0 W Z r data B st U V hU hV uU uV bX rfl
    s v hv x hx P m cp hp hi
    (fun i => hs _ (Finset.mem_union_left _ (Finset.mem_union_left _ (inAllCoeffs U i))))
    (fun i => hs _ (Finset.mem_union_left _ (Finset.mem_union_right _ (inAllCoeffs V i)))),?_⟩
  intro z
  let zz : D := ⟨s z.val,stD s z.val z.property⟩
  have hcD := hs (jD z) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))
  have he : zz=z^(Fintype.card k)^P.natDegree := by
    apply (v.comp jD).injective
    rw [map_pow]
    exact hcD
  exact congrArg Subtype.val he

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open IntermediateField Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E]

def restrictFieldAut (D : IntermediateField k E) (st : ∀ (s : E ≃ₐ[K] E) (z : E), z ∈ D → s z ∈ D) :
    (E ≃ₐ[K] E) →* (D ≃+* D) where
  toFun s :=
    { toFun := fun z => ⟨s z.val,st s _ z.property⟩
      invFun := fun z => ⟨s.symm z.val,st s.symm _ z.property⟩
      left_inv := fun z => Subtype.ext (s.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (s.apply_symm_apply z.val)
      map_add' := fun z t => Subtype.ext (map_add s z.val t.val)
      map_mul' := fun z t => Subtype.ext (map_mul s z.val t.val) }
  map_one' := RingEquiv.ext fun _ => rfl
  map_mul' _ _ := RingEquiv.ext fun _ => rfl

theorem finiteStableConstants [Fintype k] [FiniteDimensional K E] (y : E) (hy : IsIntegral k y) :
    ∃ D : IntermediateField k E, Finite D ∧ y ∈ D ∧
      ∀ (s : E ≃ₐ[K] E) (x : E), x ∈ D → s x ∈ D := by
  classical
  let T : Finset E := Finset.univ.image (fun s : E ≃ₐ[K] E => s y)
  let D := IntermediateField.adjoin k (T : Set E)
  have base (s : E ≃ₐ[K] E) : s y ∈ T := Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  let : FiniteDimensional k D := IntermediateField.finiteDimensional_adjoin (S := (T : Set E)) (by
    intro x hx; obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx; exact hy.map s)
  refine ⟨D,Module.finite_of_finite k,IntermediateField.subset_adjoin k _ (base 1),?_⟩
  intro s x hx
  apply IntermediateField.adjoin_induction k (motive := fun z _ => s z ∈ D) _ _ _ _ _ hx
  · intro z hz
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (show z ∈ T from hz)
    exact IntermediateField.subset_adjoin k _ (base (s*t))
  · intro z
    rw [IsScalarTower.algebraMap_apply k K E,s.commutes,←IsScalarTower.algebraMap_apply k K E]
    exact D.algebraMap_mem z
  · intro a b _ _ ha hb; rw [map_add]; exact D.add_mem ha hb
  · intro a _ ha; rw [map_inv₀]; exact D.inv_mem ha
  · intro a b _ _ ha hb; rw [map_mul]; exact D.mul_mem ha hb

theorem powerOfFieldFrob {D : Type*} [Field D] (p e n : ℕ) [ExpChar D p] [PerfectRing D p] (x : D) :
    ((iterateFrobeniusEquiv D p e)^n) x = x^(p^e)^n := by
  rw [iterateFrobeniusEquiv_eq_pow,← pow_mul,← iterateFrobeniusEquiv_eq_pow,iterateFrobeniusEquiv_def,pow_mul]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
universe u
variable {k Ω : Type u} [Field k] [Field Ω] [Fintype k] [Algebra k Ω] [IsAlgClosed Ω]
variable {E : Type*} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [IsGalois (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]

theorem trivialFiniteConstants (p e : ℕ) [ExpChar E p] [ExpChar Ω p] [PerfectRing Ω p]
    (hc : Fintype.card k=p^e) (g : k[X]) (hg : g.Monic) (l : ℕ) (W Z : E[X])
    (r : (E ≃ₐ[RatFunc k] E) →* hayesPrincipalGroup g l) (inj : Function.Injective r)
    (data : arithmeticData p e (algebraMap k E) g l (algebraMap (RatFunc k) E RatFunc.X) W Z r)
    (D : IntermediateField k E) [Fintype D]
    (st : ∀ (s : E ≃ₐ[RatFunc k] E) (z : E), z ∈ D → s z ∈ D) :
    Function.Surjective r ∧ ∀ z : D, z.val ∈ (algebraMap k E).range := by
  let : ExpChar D p := D.val.toRingHom.expChar D.val.injective p
  let c := iterateFrobeniusEquiv D p e
  let δ := restrictFieldAut D st
  obtain ⟨H,hm,hco,sp⟩ := primeClassSimultaneous (Ω:=Ω) p e hc g hg l W Z r data D st
  obtain ⟨sur,triv⟩ := faithfulProjectionForcesConstants g H hg hm hco l r inj δ c
    (fun P m cp hP irr => by
      obtain ⟨s,hs,hfix⟩ := sp P m cp hP irr
      refine ⟨s,hs,RingEquiv.ext fun z => Subtype.ext ?_⟩
      change s z.val = ((c^P.natDegree) z).val
      rw [show (c^P.natDegree) z = z^(p^e)^P.natDegree from powerOfFieldFrob _ _ _ _,← hc]
      exact hfix z)
  refine ⟨sur,fun z => finiteFieldFixedScalar (algebraMap k E) z.val ?_⟩
  have h := congrArg (fun f : D ≃+* D => (f z).val) triv
  change (z.val)^(p^e)=z.val at h
  rwa [hc]

theorem arithmeticFullRegular (p e : ℕ) [ExpChar E p] [ExpChar Ω p] [PerfectRing Ω p]
    (hc : Fintype.card k=p^e) (g : k[X]) (hg : g.Monic) (l : ℕ) (W Z : E[X])
    (r : (E ≃ₐ[RatFunc k] E) →* hayesPrincipalGroup g l) (inj : Function.Injective r)
    (data : arithmeticData p e (algebraMap k E) g l (algebraMap (RatFunc k) E RatFunc.X) W Z r) :
    Function.Surjective r ∧ ∀ y : E, IsIntegral k y → y ∈ (algebraMap k E).range := by
  have fit (y : E) (hy : IsIntegral k y) : Function.Surjective r ∧ y ∈ (algebraMap k E).range := by
    obtain ⟨D,fd,yd,st⟩ := finiteStableConstants (K:=RatFunc k) y hy
    let : Finite D := fd
    let : Fintype D := Fintype.ofFinite D
    obtain ⟨sur,fix⟩ := trivialFiniteConstants (Ω:=Ω) p e hc g hg l W Z r inj data D st
    exact ⟨sur,fix ⟨y,yd⟩⟩
  exact ⟨(fit 0 isIntegral_zero).1,fun y hy => (fit y hy).2⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
universe u
variable {k : Type u} [Field k] [Fintype k]

theorem transcendentalParameter {k : Type*} [Field k] (g : k[X]) (hg : g.Monic) :
    (g.map (algebraMap k (RatFunc k))).eval RatFunc.X ≠ 0 := by
  rw [←eval₂_eq_eval_map]
  exact fun h => (RatFunc.transcendental_X (K:=k)) ⟨g,hg.ne_zero,h⟩

theorem fullRegularFromSource (p e : ℕ) [ExpChar k p] (hc : Fintype.card k=p^e)
    {L : Type*} [Field L] [Algebra (RatFunc k) L] [ExpChar L p]
    (g : k[X]) (hg : g.Monic) (l : ℕ) (U V : L[X])
    (sp : sourceSpec p e (g.map (algebraMap k (RatFunc k))) RatFunc.X l U V)
    [FiniteDimensional (RatFunc k) (sourceField (RatFunc k) U V)] [IsGalois (RatFunc k) (sourceField (RatFunc k) U V)] :
    let E := sourceField (RatFunc k) U V
    let A := (algebraMap (RatFunc k) E).comp (algebraMap k (RatFunc k))
    ∃ r : (E ≃ₐ[RatFunc k] E) →* hayesPrincipalGroup g l,
      Function.Bijective r ∧ ∀ y : E, A.IsIntegralElem y → y ∈ A.range := by
  let K := RatFunc k
  let E := sourceField K U V
  let j := (algebraMap K E).comp (algebraMap k K)
  let : Algebra k E := j.toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq' rfl
  let : ExpChar K p := expChar_of_injective_ringHom (algebraMap k K).injective p
  let : ExpChar (AlgebraicClosure k) p := expChar_of_injective_ringHom (algebraMap k (AlgebraicClosure k)).injective p
  obtain ⟨W,Z,r,inj,data⟩ := hasArithmeticData p e hc (algebraMap k K) g hg l RatFunc.X
    (transcendentalParameter g hg) U V sp
  obtain ⟨sur,reg⟩ := arithmeticFullRegular (Ω:=AlgebraicClosure k) p e hc g hg l W Z r inj data
  exact ⟨r,⟨inj,sur⟩,reg⟩

theorem rationalHayesGalois (p e : ℕ) [ExpChar k p] (hc : Fintype.card k=p^e)
    (g : k[X]) (hg : g.Monic) (l : ℕ) {L : Type*} [Field L] [Algebra (RatFunc k) L]
    [IsAlgClosed L] [Algebra.IsAlgebraic (RatFunc k) L] [ExpChar L p] :
    ∃ U V : L[X], sourceSpec p e (g.map (algebraMap k (RatFunc k))) RatFunc.X l U V ∧
      FiniteDimensional (RatFunc k) (sourceField (RatFunc k) U V) ∧ IsGalois (RatFunc k) (sourceField (RatFunc k) U V) ∧
      let E := sourceField (RatFunc k) U V
      let A := (algebraMap (RatFunc k) E).comp (algebraMap k (RatFunc k))
      ∃ r : (E ≃ₐ[RatFunc k] E) →* hayesPrincipalGroup g l,
        Function.Bijective r ∧ ∀ y : E, A.IsIntegralElem y → y ∈ A.range := by
  let K := RatFunc k
  let : ExpChar K p := expChar_of_injective_ringHom (algebraMap k K).injective p
  obtain ⟨U,V,sp,fd,gal,_⟩ := hayesSourceGalois (L:=L) p e hc (algebraMap k K) g hg RatFunc.X
    (transcendentalParameter g hg) l
  let : FiniteDimensional K (sourceField K U V) := fd
  let : IsGalois K (sourceField K U V) := gal
  exact ⟨U,V,sp,fd,gal,fullRegularFromSource p e hc g hg l U V sp⟩

end GoldbachDesk.Hayes

end
