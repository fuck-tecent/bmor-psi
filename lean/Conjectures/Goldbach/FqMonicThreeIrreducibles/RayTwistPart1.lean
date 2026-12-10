import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart2
import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart3
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesSpectralPart1

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes
open scoped BigOperators Classical

def iterEnd {U:Type*} [Monoid U] (f:U→*U) : ℕ→U→*U
  | 0 => MonoidHom.id _
  | n+1 => (iterEnd f n).comp f

theorem iterMap_commutes {U V:Type*} [Monoid U] [Monoid V] (f:U→*U) (g:V→*V)
    (j:U→*V) (h:∀x,j (f x)=g (j x)) (n:ℕ) (x:U) : j (iterEnd f n x)=iterEnd g n (j x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [show iterEnd f (n+1) x=iterEnd f n (f x) from rfl,ih,h];rfl

theorem iterLang {U:Type*} [CommMonoid U] (f:U→*U) (x b:U) (h:f x=x*b) (m:ℕ) :
    iterEnd f m x=x*∏i∈Finset.range m,iterEnd f i b := by
  induction m with
  | zero => simp [iterEnd]
  | succ n ih =>
    change iterEnd f n (f x)=_
    rw [h,map_mul,ih,Finset.prod_range_succ,mul_assoc]

variable {K Ω:Type*} [Field K] [Field Ω] [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (A:K→+*Ω) (g:K[X]) (l:ℕ)

def langFibre (b:mixedOver A g l) := {v:mixedOver A g l //
  mixedOverPrincipal A g l v ∧ mixedFrob p e hc A g l v=v*b}

def twistedFibre (b:mixedOver A g l) (m:ℕ) (a:hayesPrincipalGroup g l) :=
  {v:langFibre p e hc A g l b // iterEnd (mixedFrob p e hc A g l) m v.val=
    v.val*mixedBaseLift A g l a.val}

omit [Fintype K] in
theorem principalLift {a:hayesPrincipalGroup g l} : mixedOverPrincipal A g l (mixedBaseLift A g l a.val) := by
  change originUnit _ _ (baseUnitMap A (jetModulus K l) a.val.2)=1
  rw [originUnitBase A _ (jetModulusOrigin K l),show originUnit _ (jetModulusOrigin K l) a.val.2=1 from a.property,map_one]

omit [Fintype K] in
theorem principalProduct {v w:mixedOver A g l} (hv:mixedOverPrincipal A g l v)
    (hw:mixedOverPrincipal A g l w) : mixedOverPrincipal A g l (v*w) := by
  change originUnit _ _ (v.2*w.2)=1
  rw [map_mul,show originUnit _ _ v.2=1 from hv,show originUnit _ _ w.2=1 from hw,mul_one]

noncomputable def fibreEquiv [IsAlgClosed Ω] (hg:g.Monic) (b:mixedOver A g l) (hb:mixedOverPrincipal A g l b) :
    hayesPrincipalGroup g l ≃ langFibre p e hc A g l b := by
  classical
  let E:=mixedHayesLangFibre p e hc A g hg l b hb
  let u:=Classical.choose E
  have hu:=Classical.choose_spec E
  let F:=mixedFrob p e hc A g l
  let L:=mixedBaseLift A g l
  have hf (a:hayesPrincipalGroup g l):F (L a.val)=L a.val:=
    Prod.ext (baseUnitFixed p e hc A g a.val.1) (baseUnitFixed p e hc A _ a.val.2)
  let phi (a:hayesPrincipalGroup g l):langFibre p e hc A g l b :=
    ⟨L a.val*u,principalProduct A g l (principalLift A g l) hu.1,by
      change F (L a.val*u)=L a.val*u*b
      rw [map_mul,hf,show F u=u*b from hu.2.1,mul_assoc]⟩
  apply Equiv.ofBijective phi
  constructor
  · intro a b h
    apply Subtype.ext
    exact mixedLiftIsInjective A g hg l (mul_right_cancel (congrArg Subtype.val h))
  · intro v
    obtain ⟨a,ha,_⟩:=(hu.2.2 v.val v.property.1).mp v.property.2
    exact ⟨⟨a,ha.1⟩,Subtype.ext ha.2⟩

theorem fibre_card_norm [IsAlgClosed Ω] (hg:g.Monic) (b:mixedOver A g l)
    (hb:mixedOverPrincipal A g l b) (m:ℕ) (a:hayesPrincipalGroup g l) :
    Nat.card (twistedFibre p e hc A g l b m a)=
      if (∏i∈Finset.range m,iterEnd (mixedFrob p e hc A g l) i b)=mixedBaseLift A g l a.val
      then Nat.card (hayesPrincipalGroup g l) else 0 := by
  classical
  let S:=langFibre p e hc A g l b
  let T:=twistedFibre p e hc A g l b m a
  let F:=mixedFrob p e hc A g l
  let N:=∏i∈Finset.range m,iterEnd F i b
  have each (x:S):iterEnd F m x.val=x.val*N:=iterLang F x.val b x.property.2 m
  by_cases he:N=mixedBaseLift A g l a.val
  · rw [ite_eq_left he]
    let fr:T→S:=Subtype.val
    have fs:Function.Surjective fr:=fun x=>⟨⟨x,(each x).trans (congrArg (x.val*·) he)⟩,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective fr ⟨Subtype.val_injective,fs⟩)).trans
      (Nat.card_congr (fibreEquiv p e hc A g l hg b hb).symm)
  · rw [ite_eq_right he]
    let _ : IsEmpty T := ⟨fun x=>he (mul_left_cancel ((each x.val).symm.trans x.property))⟩
    exact Nat.card_eq_zero.mpr (Or.inl (inferInstance : IsEmpty T))

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes
open scoped BigOperators Classical
variable {K Ω:Type*} [Field K] [Field Ω] [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (A:K→+*Ω) (g:K[X])

theorem frob_steps_comp (n:ℕ) :
    (iterateFrobenius Ω p (e*n)).comp (iterateFrobenius Ω p e)=iterateFrobenius Ω p (e*(n+1)) := by
  ext x
  change (x^(p^e))^(p^(e*n))=x^(p^(e*(n+1)))
  rw [←pow_mul,Nat.mul_succ,pow_add,Nat.mul_comm (p^e)]

theorem residue_iter_mk (n:ℕ) (u:(AdjoinRoot (g.map A))ˣ) (B:Ω[X])
    (h:(u:AdjoinRoot (g.map A))=AdjoinRoot.mk _ B) :
    (iterEnd (finiteResidueFrob p e hc A g) n u:AdjoinRoot (g.map A))=
      AdjoinRoot.mk _ (B.map (iterateFrobenius Ω p (e*n))) := by
  induction n generalizing u B with
  | zero => rw [Nat.mul_zero,iterateFrobenius_zero,Polynomial.map_id];exact h
  | succ n ih =>
    let f:=finiteResidueFrob p e hc A g
    have hnext:(f u:AdjoinRoot (g.map A))=AdjoinRoot.mk _ (B.map (iterateFrobenius Ω p e)) := by
      change AdjoinRoot.map _ _ _ _ (u:AdjoinRoot (g.map A))=_
      rw [h,quotientCoeffMapMk]
    have hh:=ih (f u) _ hnext
    rw [Polynomial.map_map,frob_steps_comp] at hh
    exact hh

theorem orbit_product_mk {U:Type*} [CommMonoid U] (f:U→*U)
    (pr:U→*(AdjoinRoot (g.map A))ˣ) (comm:∀v,pr (f v)=finiteResidueFrob p e hc A g (pr v))
    (b:U) (P:Ω[X]) (hb:(pr b:AdjoinRoot (g.map A))=AdjoinRoot.mk _ P) (m:ℕ) :
    (pr (∏i∈Finset.range m,iterEnd f i b):AdjoinRoot (g.map A))=
      AdjoinRoot.mk _ (∏i∈Finset.range m,P.map (iterateFrobenius Ω p (e*i))) := by
  let ev:U→*AdjoinRoot (g.map A):=(Units.coeHom _).comp pr
  change ev (∏i∈Finset.range m,iterEnd f i b)=_
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (pr (iterEnd f i b):AdjoinRoot (g.map A))=_
  rw [iterMap_commutes _ _ _ comm]
  exact residue_iter_mk p e hc A g i _ P hb

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes
open scoped BigOperators Classical
variable {K Ω:Type*} [Field K] [Field Ω]

noncomputable def pointStep (A:K→+*Ω) (g:K[X]) (l:ℕ) (x:Ω) (hx:(g.map A).eval x≠0) :
    mixedOver A g l := by
  have H:=hayesPointUnits (g.map A) x hx l
  have hv:IsCoprime ((jetModulus K l).map A) (1-C x*X) := by simpa only [jetModulus,Polynomial.map_pow,Polynomial.map_X] using H.2.1
  exact (polyResidueUnit _ _ H.1,polyResidueUnit _ _ hv)

theorem step_representations (A:K→+*Ω) (g:K[X]) (l:ℕ) (x:Ω) (hx:(g.map A).eval x≠0) :
    ((pointStep A g l x hx).1:AdjoinRoot (g.map A))=AdjoinRoot.mk _ (X-C x) ∧
    ((pointStep A g l x hx).2:AdjoinRoot ((jetModulus K l).map A))=AdjoinRoot.mk _ (1-C x*X) := by
  have H:=hayesPointUnits (g.map A) x hx l
  have hv:IsCoprime ((jetModulus K l).map A) (1-C x*X) := by simpa only [jetModulus,Polynomial.map_pow,Polynomial.map_X] using H.2.1
  exact ⟨polyResidueVal _ _ H.1,polyResidueVal _ _ hv⟩

theorem step_principal (A:K→+*Ω) (g:K[X]) (l:ℕ) (x:Ω) (hx:(g.map A).eval x≠0) :
    mixedOverPrincipal A g l (pointStep A g l x hx) := by
  apply Units.ext
  change AdjoinRoot.lift (RingHom.id Ω) 0 _ ((pointStep A g l x hx).2:AdjoinRoot ((jetModulus K l).map A))=1
  rw [(step_representations A g l x hx).2,AdjoinRoot.lift_mk,eval₂_id]
  simp

variable [Fintype K] [Algebra K Ω]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e)
variable (g:K[X]) (l:ℕ) (x:Ω) (hi:IsIntegral K x) (m:ℕ) (hd:(minpoly K x).natDegree∣m)

noncomputable abbrev pointPolynomial (K:Type*) [Field K] {Ω:Type*} [Field Ω] [Algebra K Ω] (x:Ω) (m:ℕ) : K[X] :=
  (minpoly K x)^(m/(minpoly K x).natDegree)

include hd in
theorem point_norm_lift (hx:(g.map (algebraMap K Ω)).eval x≠0) (cp:IsCoprime g (pointPolynomial K x m)) :
    let A:=algebraMap K Ω
    let F:=mixedFrob p e hc A g l
    let bp:=pointStep A g l x hx
    (∏i∈Finset.range m,iterEnd F i bp)=mixedBaseLift A g l
      (hayesPolynomialClass g l (pointPolynomial K x m) ((minpoly.monic hi).pow _) cp).val := by
  let A:=algebraMap K Ω
  let F:=mixedFrob p e hc A g l
  let bp:=pointStep A g l x hx
  let P:=pointPolynomial K x m
  let a:=hayesPolynomialClass g l P ((minpoly.monic hi).pow _) cp
  have norms:=closedPointNormPowers p e hc x hi m hd
  change P.map A=orbitMonic (Fintype.card K) x m ∧ P.reverse.map A=_ at norms
  have h1:(∏i∈Finset.range m,(X-C x:Ω[X]).map (iterateFrobenius Ω p (e*i)))=P.map A := by
    rw [norms.1,orbitMonic]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,orbitFrobApply,←hc]
  have h2:(∏i∈Finset.range m,(1-C x*X:Ω[X]).map (iterateFrobenius Ω p (e*i)))=P.reverse.map A := by
    rw [norms.2]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,orbitFrobApply,←hc]
  have c1:=orbit_product_mk p e hc A g F (MonoidHom.fst _ _) (fun _=>rfl) bp _ (step_representations A g l x hx).1 m
  have c2:=orbit_product_mk p e hc A (jetModulus K l) F (MonoidHom.snd _ _) (fun _=>rfl) bp _ (step_representations A g l x hx).2 m
  have vals:=hayesPolynomialClassValues g l P ((minpoly.monic hi).pow _) cp
  change (a.val.1:AdjoinRoot g)=AdjoinRoot.mk _ P ∧ (a.val.2:AdjoinRoot (jetModulus K l))=AdjoinRoot.mk _ P.reverse at vals
  change (∏i∈Finset.range m,iterEnd F i bp)=mixedBaseLift A g l a.val
  apply Prod.ext
  · apply Units.ext
    change _=AdjoinRoot.map A _ _ _ (a.val.1:AdjoinRoot g)
    rw [vals.1,residueBaseMapMk]
    exact c1.trans (congrArg (AdjoinRoot.mk _) h1)
  · apply Units.ext
    change _=AdjoinRoot.map A _ _ _ (a.val.2:AdjoinRoot (jetModulus K l))
    rw [vals.2,residueBaseMapMk]
    exact c2.trans (congrArg (AdjoinRoot.mk _) h2)

include hd in
theorem point_fibre_card [IsAlgClosed Ω] (hg:g.Monic) (hx:(g.map (algebraMap K Ω)).eval x≠0)
    (cp:IsCoprime g (pointPolynomial K x m)) (a:hayesPrincipalGroup g l) :
    Nat.card (twistedFibre p e hc (algebraMap K Ω) g l (pointStep _ g l x hx) m a)=
      if hayesPolynomialClass g l (pointPolynomial K x m) ((minpoly.monic hi).pow _) cp=a
      then Nat.card (hayesPrincipalGroup g l) else 0 := by
  let A:=algebraMap K Ω
  let b:=hayesPolynomialClass g l (pointPolynomial K x m) ((minpoly.monic hi).pow _) cp
  rw [fibre_card_norm p e hc A g l hg _ (step_principal A g l x hx),
    point_norm_lift p e hc g l x hi m hd hx cp]
  change (if mixedBaseLift A g l b.val=mixedBaseLift A g l a.val then _ else _) =
    if b=a then _ else _
  split <;> rename_i h
  · rw [ite_eq_left (Subtype.ext (mixedLiftIsInjective A g hg l h))]
  · rw [ite_eq_right (fun he=>h (congrArg (fun t:hayesPrincipalGroup g l=>mixedBaseLift A g l t.val) he))]

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes
open scoped BigOperators Classical

private theorem groupMapDivision {U V:Type*} [Group U] [Group V] (f:U→*V) (a b:U) : f (a/b)=f a / f b := by
  simp only [div_eq_mul_inv,map_mul,map_inv]

variable {K Ω:Type*} [Field K] [Field Ω] [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (A:K→+*Ω) (g:K[X]) (l m:ℕ)

include hc in
theorem iter_constant_polynomial (n:ℕ) :
    (g.map A).map (iterateFrobenius Ω p (e*n))=g.map A := by
  induction n with
  | zero => rw [Nat.mul_zero,iterateFrobenius_zero,Polynomial.map_id]
  | succ n ih =>
    rw [←frob_steps_comp p e n,←Polynomial.map_map,residueConstantsFixed p e hc A g,ih]

theorem lang_iter_residue [IsAlgClosed Ω] (hg:g.Monic) (hm:0<m)
    (b:(AdjoinRoot (g.map A))ˣ) :
    ∃u,iterEnd (finiteResidueFrob p e hc A g) m u=u*b := by
  have hs0:1<p^e:=hc ▸ Fintype.one_lt_card
  have hs:1<p^(e*m):=by rw [pow_mul];exact one_lt_pow₀ hs0 hm.ne'
  obtain ⟨u,hu⟩:=langResidueUnits hs (g.map A) (hg.map A) (iter_constant_polynomial p e hc A g m) b
  refine ⟨u,?_⟩
  refine Eq.trans ?_ hu
  apply Units.ext
  obtain ⟨P,hP⟩:=AdjoinRoot.mk_surjective (u:AdjoinRoot (g.map A))
  change (iterEnd (finiteResidueFrob p e hc A g) m u:AdjoinRoot (g.map A))=AdjoinRoot.map _ _ _ _ (u:AdjoinRoot (g.map A))
  rw [residue_iter_mk p e hc A g m u P hP.symm,←hP,quotientCoeffMapMk]

theorem lang_iter_principal [IsAlgClosed Ω] (hg:g.Monic) (hm:0<m) (b:mixedOver A g l)
    (hb:mixedOverPrincipal A g l b) :
    ∃t:mixedOver A g l,mixedOverPrincipal A g l t ∧ iterEnd (mixedFrob p e hc A g l) m t=t*b := by
  let G:=jetModulus K l
  let f:=finiteResidueFrob p e hc A G
  let cl:=originUnit _ (mapOriginZero A G (jetModulusOrigin K l))
  let s:=scalarResidueUnit (G.map A)
  let fk:=Units.map (iterateFrobenius Ω p e).toMonoidHom
  obtain ⟨u,hu⟩:=lang_iter_residue p e hc A g m hg hm b.1
  obtain ⟨v,hv⟩:=lang_iter_residue p e hc A G m (jetModulusMonic K l) hm b.2
  have hcl:iterEnd fk m (cl v)=cl v := by
    rw [←iterMap_commutes f fk cl (originUnitFrob p e hc A G (jetModulusOrigin K l)),hv,map_mul,show cl b.2=1 from hb,mul_one]
  have hsv:iterEnd f m (s (cl v))=s (cl v) := by
    rw [←iterMap_commutes fk f s (fun c=>(scalarUnitFrob p e hc A G c).symm),hcl]
  let w:=v/s (cl v)
  have hw:cl w=1 := by
    change cl (v/s (cl v))=1
    rw [groupMapDivision,show cl (s (cl v))=cl v from originUnitSection _ _ _,div_self']
  have hf:iterEnd f m w=w*b.2 := by
    change iterEnd f m (v/s (cl v))=(v/s (cl v))*b.2
    rw [groupMapDivision,hsv,hv]
    simp only [div_eq_mul_inv,mul_right_comm]
  let F:=mixedFrob p e hc A g l
  let t:mixedOver A g l:=(u,w)
  refine ⟨t,hw,Prod.ext ?_ ?_⟩
  · exact (iterMap_commutes F _ (MonoidHom.fst _ _) (fun _=>rfl) m t).trans hu
  · exact (iterMap_commutes F _ (MonoidHom.snd _ _) (fun _=>rfl) m t).trans hf

omit [Fintype K] in
theorem principalQuotient {v w:mixedOver A g l} (hv:mixedOverPrincipal A g l v)
    (hw:mixedOverPrincipal A g l w) : mixedOverPrincipal A g l (v/w) := by
  change originUnit _ _ (v.2/w.2)=1
  rw [groupMapDivision,show originUnit _ _ v.2=1 from hv,show originUnit _ _ w.2=1 from hw,div_self']

def translatedFibre (b t:mixedOver A g l) := {w:mixedOver A g l //
  mixedOverPrincipal A g l w ∧
    mixedFrob p e hc A g l w=w*(b*t/mixedFrob p e hc A g l t) ∧
    iterEnd (mixedFrob p e hc A g l) m w=w}

noncomputable def translationEquiv (b:mixedOver A g l) (a:hayesPrincipalGroup g l)
    (t:mixedOver A g l) (ht:mixedOverPrincipal A g l t)
    (hT:iterEnd (mixedFrob p e hc A g l) m t=t*mixedBaseLift A g l a.val) :
    twistedFibre p e hc A g l b m a ≃ translatedFibre p e hc A g l m b t := by
  let F:=mixedFrob p e hc A g l
  let u:=mixedBaseLift A g l a.val
  refine {toFun:=fun z=>⟨z.val.val/t,principalQuotient A g l z.val.property.1 ht,?_,?_⟩
          invFun:=fun w=>⟨⟨w.val*t,principalProduct A g l w.property.1 ht,?_⟩,?_⟩
          left_inv:=fun z=>Subtype.ext (Subtype.ext (div_mul_cancel _ _))
          right_inv:=fun w=>Subtype.ext (mul_div_cancel_right _ _) }
  · change F (z.val.val/t)=(z.val.val/t)*(b*t/F t)
    rw [groupMapDivision,show F z.val.val=z.val.val*b from z.val.property.2]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    rw [mul_left_comm t z.val.val,mul_inv_cancel_left]
  · change iterEnd F m (z.val.val/t)=z.val.val/t
    rw [groupMapDivision,z.property,hT,mul_div_mul_right_eq_div]
  · change F (w.val*t)=w.val*t*b
    rw [map_mul,show F w.val=w.val*(b*t/F t) from w.property.2.1]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  · change iterEnd F m (w.val*t)=w.val*t*u
    rw [map_mul,show iterEnd F m w.val=w.val from w.property.2.2,hT,mul_assoc]

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes
open scoped BigOperators Classical

variable {L Ω:Type*} [Field L] [Field Ω]

noncomputable def embedUnitAt (j:L→+*Ω) (G:L[X]) (W:Ω[X]) (h:W=G.map j) :
  (AdjoinRoot G)ˣ→*(AdjoinRoot W)ˣ :=
  Units.map (AdjoinRoot.map j G W (dvd_of_eq h)).toMonoidHom

theorem embedUnitAt_mk (j:L→+*Ω) (G:L[X]) (W:Ω[X]) (h:W=G.map j)
    (u:(AdjoinRoot G)ˣ) (P:L[X]) (hP:(u:AdjoinRoot G)=AdjoinRoot.mk G P) :
    (embedUnitAt j G W h u:AdjoinRoot W)=AdjoinRoot.mk W (P.map j) := by
  subst W
  change AdjoinRoot.map j G (G.map j) _ (u:AdjoinRoot G)=_
  rw [hP,residueBaseMapMk]

theorem embedUnitAt_injective (j:L→+*Ω) (G:L[X]) (W:Ω[X]) (h:W=G.map j) (hG:G.Monic) :
    Function.Injective (embedUnitAt j G W h) := by
  subst W
  exact Units.map_injective (residueBaseMapInjective j G hG)

theorem embedUnitAt_origin (j:L→+*Ω) (G:L[X]) (W:Ω[X]) (h:W=G.map j) (h0:G.eval 0=0)
    (hW:W.eval 0=0) (u:(AdjoinRoot G)ˣ) :
    originUnit W hW (embedUnitAt j G W h u)=Units.map j.toMonoidHom (originUnit G h0 u) := by
  subst W; exact originUnitBase j G h0 u

theorem fixedUnitAt_iff [Fintype L] (p E:ℕ) [ExpChar Ω p] (hcard:Fintype.card L=p^E)
    (j:L→+*Ω) (G:L[X]) (W:Ω[X]) (h:W=G.map j) (hG:G.Monic)
    (hf:W.map (iterateFrobenius Ω p E)=W) (u:(AdjoinRoot W)ˣ) :
    Units.map (AdjoinRoot.map (iterateFrobenius Ω p E) W W (dvd_of_eq hf.symm)).toMonoidHom u=u
      ↔∃!w:(AdjoinRoot G)ˣ,embedUnitAt j G W h w=u := by
  subst W
  constructor
  · intro hh
    obtain ⟨w,hw⟩:=fixedResidueUnitLift p E hcard j G hG u hh
    exact ⟨w,hw,fun w' hw'=>embedUnitAt_injective j G _ rfl hG (hw'.trans hw.symm)⟩
  · rintro ⟨w,hw,_⟩
    rw [←hw]
    exact baseUnitFixed p E hcard j G w

variable {K:Type*} [Field K] [Algebra K L] [Algebra K Ω] (i:L→ₐ[K]Ω)

theorem field_poly_embed (g:K[X]) :
    g.map (algebraMap K Ω)=(g.map (algebraMap K L)).map i.toRingHom := by
  rw [Polynomial.map_map]
  exact congrArg (fun h:K→+*Ω=>g.map h) (RingHom.ext (fun x=>(i.commutes x).symm))

noncomputable def fieldUnit (g:K[X]) :=
  embedUnitAt i.toRingHom (g.map (algebraMap K L)) (g.map (algebraMap K Ω)) (field_poly_embed i g)

noncomputable def fieldMixed (g:K[X]) (l:ℕ) :
    mixedOver (algebraMap K L) g l→*mixedOver (algebraMap K Ω) g l :=
  (fieldUnit i g).prodMap (fieldUnit i (jetModulus K l))

theorem fieldMixed_injective (g:K[X]) (hg:g.Monic) (l:ℕ) :
    Function.Injective (fieldMixed i g l) := by
  intro u v h
  exact Prod.ext (embedUnitAt_injective _ _ _ (field_poly_embed i g) (hg.map _) (congrArg Prod.fst h))
    (embedUnitAt_injective _ _ _ (field_poly_embed i _) ((jetModulusMonic K l).map _) (congrArg Prod.snd h))

theorem fieldMixed_principal (g:K[X]) (l:ℕ) (a:mixedOver (algebraMap K L) g l) :
    mixedOverPrincipal (algebraMap K Ω) g l (fieldMixed i g l a) ↔ mixedOverPrincipal (algebraMap K L) g l a := by
  let G:=jetModulus K l
  change originUnit _ _ (fieldUnit i G a.2)=1 ↔ originUnit _ _ a.2=1
  rw [show originUnit _ _ (fieldUnit i G a.2)=Units.map i.toRingHom.toMonoidHom (originUnit _ _ a.2) from
    embedUnitAt_origin _ _ _ (field_poly_embed i G) (mapOriginZero _ _ (jetModulusOrigin K l)) _ a.2]
  constructor
  · intro h;exact Units.map_injective i.injective (f:=i.toRingHom.toMonoidHom) (h.trans (map_one _).symm)
  · intro h;rw [h,map_one]

variable [Fintype K] [Fintype L] (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e)
variable (g:K[X]) (l m:ℕ) (hL:Fintype.card L=(Fintype.card K)^m)

theorem iter_residue_as_map (u:(AdjoinRoot (g.map (algebraMap K Ω)))ˣ) :
    iterEnd (finiteResidueFrob p e hc (algebraMap K Ω) g) m u=
      Units.map (AdjoinRoot.map (iterateFrobenius Ω p (e*m)) _ _
        (dvd_of_eq (iter_constant_polynomial p e hc (algebraMap K Ω) g m).symm)).toMonoidHom u := by
  apply Units.ext
  obtain ⟨P,hP⟩:=AdjoinRoot.mk_surjective (u:AdjoinRoot (g.map (algebraMap K Ω)))
  change _=AdjoinRoot.map _ _ _ _ (u:AdjoinRoot (g.map (algebraMap K Ω)))
  rw [residue_iter_mk p e hc (algebraMap K Ω) g m u P hP.symm,←hP,quotientCoeffMapMk]

include hL in
theorem fieldFixedUnit (hg:g.Monic) (u:(AdjoinRoot (g.map (algebraMap K Ω)))ˣ) :
    iterEnd (finiteResidueFrob p e hc (algebraMap K Ω) g) m u=u ↔
      ∃!a,fieldUnit i g a=u := by
  have hcL:Fintype.card L=p^(e*m):=by rw [hL,hc,pow_mul]
  rw [iter_residue_as_map p e hc g m u]
  exact fixedUnitAt_iff p _ hcL i.toRingHom _ _ (field_poly_embed i g) (hg.map _) (iter_constant_polynomial p e hc (algebraMap K Ω) g m) u

include hL in
theorem fieldFixedMixed (hg:g.Monic) (v:mixedOver (algebraMap K Ω) g l) :
    iterEnd (mixedFrob p e hc (algebraMap K Ω) g l) m v=v ↔
      ∃!w:mixedOver (algebraMap K L) g l,fieldMixed i g l w=v := by
  let F:=mixedFrob p e hc (algebraMap K Ω) g l
  let h1:=iterMap_commutes F (finiteResidueFrob p e hc (algebraMap K Ω) g) (MonoidHom.fst _ _) (fun _=>rfl) m v
  let h2:=iterMap_commutes F (finiteResidueFrob p e hc (algebraMap K Ω) (jetModulus K l)) (MonoidHom.snd _ _) (fun _=>rfl) m v
  constructor
  · intro h
    obtain ⟨u1,hu1,_⟩:=(fieldFixedUnit i p e hc g m hL hg v.1).mp (h1.symm.trans (congrArg Prod.fst h))
    obtain ⟨u2,hu2,_⟩:=(fieldFixedUnit i p e hc (jetModulus K l) m hL (jetModulusMonic K l) v.2).mp (h2.symm.trans (congrArg Prod.snd h))
    let w:mixedOver (algebraMap K L) g l:=(u1,u2)
    have hw:fieldMixed i g l w=v:=Prod.ext hu1 hu2
    exact ⟨w,hw,fun w' hw'=>fieldMixed_injective i g hg l (hw'.trans hw.symm)⟩
  · rintro ⟨w,hw,_⟩
    apply Prod.ext
    · exact h1.trans ((fieldFixedUnit i p e hc g m hL hg v.1).mpr
        ⟨w.1,congrArg Prod.fst hw,fun z hz=>embedUnitAt_injective _ _ _ (field_poly_embed i g) (hg.map _) (hz.trans (congrArg Prod.fst hw).symm)⟩)
    · exact h2.trans ((fieldFixedUnit i p e hc (jetModulus K l) m hL (jetModulusMonic K l) v.2).mpr
        ⟨w.2,congrArg Prod.snd hw,fun z hz=>embedUnitAt_injective _ _ _ (field_poly_embed i _) ((jetModulusMonic K l).map _) (hz.trans (congrArg Prod.snd hw).symm)⟩)

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.TrueL
open scoped BigOperators Classical

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [FiniteDimensional K L] (i:L→ₐ[K]Ω)

theorem embedded_divides (x:L) : (minpoly K (i x)).natDegree∣finrank K L := by
  rw [minpoly.algHom_eq i i.injective]
  open IntermediateField in
    have h:=Module.finrank_mul_finrank K K⟮x⟯ L
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K x)] at h
  exact ⟨_,h.symm⟩

omit [Algebra K L] [FiniteDimensional K L] in
theorem good_coprime_iff (g:K[X]) (y:Ω) (hy:IsIntegral K y) (m:ℕ) (hm:0<m)
    (hd:(minpoly K y).natDegree∣m) :
    IsCoprime g (pointPolynomial K y m) ↔ (g.map (algebraMap K Ω)).eval y≠0 := by
  rw [Polynomial.eval_map_algebraMap]
  have hj:0<m/(minpoly K y).natDegree:=Nat.div_pos (Nat.le_of_dvd hm hd) (minpoly.natDegree_pos hy)
  have hroot:aeval y (pointPolynomial K y m)=0 := by
    rw [pointPolynomial,map_pow,minpoly.aeval,zero_pow hj.ne']
  constructor
  · rintro ⟨u,v,h⟩ hzero
    have ht:=congrArg (aeval y) h
    simp only [map_add,map_mul,hzero,hroot,mul_zero,zero_add,map_one] at ht
    exact zero_ne_one ht
  · intro hzero
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    apply ((minpoly.irreducible hy).isCoprime_or_dvd g).resolve_right
    rintro ⟨h,rfl⟩
    exact hzero (by rw [map_mul,minpoly.aeval,zero_mul])

variable [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e)
variable (g:K[X]) (l m:ℕ) (a:hayesPrincipalGroup g l)

noncomputable def pointFibreAt (x:L) : Type _ :=
  if hx:(g.map (algebraMap K Ω)).eval (i x)≠0 then
    twistedFibre p e hc (algebraMap K Ω) g l (pointStep _ g l (i x) hx) m a
  else PEmpty

omit [Fintype K] in
theorem embedded_class (x:L) (hi:IsIntegral K (i x)) :
    closedClass K g l m x=
      if cp:IsCoprime g (pointPolynomial K (i x) m) then
        some (hayesPolynomialClass g l (pointPolynomial K (i x) m) ((minpoly.monic hi).pow _) cp)
      else none := by
  simp only [closedClass,pointPolynomial,minpoly.algHom_eq i i.injective]

variable [IsAlgClosed Ω]

theorem pointFibre_card_class (hg:g.Monic) (hm:0<m) (hmf:finrank K L=m) (x:L) :
  Nat.card (pointFibreAt i p e hc g l m a x)=
    if closedClass K g l m x=some a then Nat.card (hayesPrincipalGroup g l) else 0 := by
  have hi:IsIntegral K (i x):=(IsIntegral.of_finite K x).map i
  have hd:(minpoly K (i x)).natDegree∣m:=hmf ▸ embedded_divides i x
  have eqc:=good_coprime_iff g (i x) hi m hm hd
  rw [embedded_class i g l m x hi]
  unfold pointFibreAt
  split <;> rename_i hx
  · have cp:=eqc.mpr hx
    rw [dite_eq_left cp,point_fibre_card p e hc g l (i x) hi m hd hg hx cp]
    simp only [Option.some.injEq]
  · rw [dite_eq_right (fun h=>hx (eqc.mp h))]
    simp

omit [FiniteDimensional K L] in
theorem pointFibre_finite (hg:g.Monic) (x:L) : Finite (pointFibreAt i p e hc g l m a x) := by
  classical
  unfold pointFibreAt;split <;> rename_i h
  · let A:=algebraMap K Ω
    let u:=pointStep A g l (i x) h
    let :Finite (AdjoinRoot g):=Finite.of_equiv (Fin g.natDegree→K) (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
    let :Finite (AdjoinRoot (jetModulus K l)):=Finite.of_equiv (Fin (jetModulus K l).natDegree→K)
      (AdjoinRoot.powerBasisAux' (jetModulusMonic K l)).equivFun.toEquiv.symm
    let :Finite (langFibre p e hc A g l u):=Finite.of_equiv (hayesPrincipalGroup g l)
      (fibreEquiv p e hc A g l hg u (step_principal A g l (i x) h))
    unfold twistedFibre
    infer_instance
  · infer_instance

abbrev allTwistedPoints := Σx:L,pointFibreAt i p e hc g l m a x

theorem allTwistedPoints_card [Fintype L] (hg:g.Monic) (hm:0<m) (hmf:finrank K L=m) :
    Nat.card (allTwistedPoints i p e hc g l m a)=
      Nat.card (hayesPrincipalGroup g l)*
        (Finset.univ.filter (fun x:L=>closedClass K g l m x=some a)).card := by
  classical
  let (x:L):Finite (pointFibreAt i p e hc g l m a x):=pointFibre_finite i p e hc g l m a hg x
  let (x:L):=Fintype.ofFinite (pointFibreAt i p e hc g l m a x)
  change Nat.card (Σx:L,pointFibreAt i p e hc g l m a x)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [←Nat.card_eq_fintype_card,pointFibre_card_class i p e hc g l m a hg hm hmf]
  rw [←Finset.sum_filter]
  simp [Nat.mul_comm]

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.TrueL
open scoped BigOperators Classical

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable (i:L→ₐ[K]Ω) [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e)
variable (g:K[X]) (l m:ℕ)

noncomputable def rationalAt (t:mixedOver (algebraMap K Ω) g l) (x:L) : Type _ :=
  if hx:(g.map (algebraMap K Ω)).eval (i x)≠0 then
    translatedFibre p e hc (algebraMap K Ω) g l m (pointStep _ g l (i x) hx) t
  else PEmpty

abbrev rationalTwistPoints (t:mixedOver (algebraMap K Ω) g l) :=
  Σx:L,rationalAt i p e hc g l m t x

noncomputable def twistEquivRational (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l) (ht:mixedOverPrincipal _ g l t)
    (hT:iterEnd (mixedFrob p e hc _ g l) m t=t*mixedBaseLift _ g l a.val) :
    allTwistedPoints i p e hc g l m a ≃ rationalTwistPoints i p e hc g l m t := by
  classical
  apply Equiv.sigmaCongrRight
  intro x
  unfold rationalAt pointFibreAt
  by_cases h:(g.map (algebraMap K Ω)).eval (i x)≠0
  · rw [dite_eq_left h,dite_eq_left h]
    exact translationEquiv p e hc _ g l m _ a t ht hT
  · rw [dite_eq_right h,dite_eq_right h]

variable [IsAlgClosed Ω] [Fintype L] [FiniteDimensional K L]

theorem rationalTwistPoints_card (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l) (ht:mixedOverPrincipal _ g l t)
    (hT:iterEnd (mixedFrob p e hc _ g l) m t=t*mixedBaseLift _ g l a.val)
    (hg:g.Monic) (hm:0<m) (hmf:finrank K L=m) :
    Nat.card (rationalTwistPoints i p e hc g l m t)=
      Nat.card (hayesPrincipalGroup g l)*(Finset.univ.filter (fun x:L=>closedClass K g l m x=some a)).card :=
  (Nat.card_congr (twistEquivRational i p e hc g l m a t ht hT).symm).trans
    (allTwistedPoints_card i p e hc g l m a hg hm hmf)

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.TrueL
open scoped BigOperators Classical

variable {K Ω:Type*} [Field K] [Field Ω] [Algebra K Ω] [Fintype K]
variable (p e:ℕ) [Fact p.Prime] [CharP K p] [ExpChar Ω p] (hc:Fintype.card K=p^e)
variable (g:K[X]) (l m:ℕ) (a:hayesPrincipalGroup g l)

private theorem filteredCardInstances {I:Type*} (P:I→Prop) (F H:Fintype I) (u v:DecidablePred P) :
    (@Finset.filter I P u (@Finset.univ I F)).card=(@Finset.filter I P v (@Finset.univ I H)).card := by
  rw [Subsingleton.elim F H,Subsingleton.elim u v]

theorem rational_class_identity [IsAlgClosed Ω] [NeZero m]
    (i:FiniteField.Extension K p m→ₐ[K]Ω) (hg:g.Monic)
    (t:mixedOver (algebraMap K Ω) g l) (ht:mixedOverPrincipal _ g l t)
    (hT:iterEnd (mixedFrob p e hc _ g l) m t=t*mixedBaseLift _ g l a.val) :
    Nat.card (rationalTwistPoints i p e hc g l m t)=
    Nat.card (hayesPrincipalGroup g l)*geometricClassCount K p g l m a := by
  classical
  let L:=FiniteField.Extension K p m
  let :Fintype L:=Fintype.ofFinite L
  have hm:0<m:=Nat.pos_of_ne_zero (NeZero.ne m)
  rw [rationalTwistPoints_card i p e hc g l m a t ht hT hg hm (FiniteField.finrank_extension K p m)]
  simp only [geometricClassCount,dite_eq_left hm]
  apply congrArg (Nat.card (hayesPrincipalGroup g l) * ·)
  apply filteredCardInstances

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes
open scoped BigOperators Classical

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable (i:L→ₐ[K]Ω) (g:K[X])

theorem reduced_field_coeff (hg:g.Monic) (a:(AdjoinRoot (g.map (algebraMap K L)))ˣ)
    (P:Ω[X]) (hP:AdjoinRoot.mk _ P=(fieldUnit i g a:AdjoinRoot (g.map (algebraMap K Ω))))
    (hD:P.degree<(g.map (algebraMap K Ω)).degree) (k:ℕ) : P.coeff k∈Set.range i := by
  let G:=g.map (algebraMap K Ω)
  let A:=g.map (algebraMap K L)
  obtain ⟨Q,hQ⟩:=AdjoinRoot.mk_surjective (a:AdjoinRoot A)
  have he:AdjoinRoot.mk G P=AdjoinRoot.mk G (Q.map i.toRingHom) := hP.trans
    (embedUnitAt_mk i.toRingHom A G (field_poly_embed i g) a Q hQ.symm)
  have h:P=(Q %ₘ A).map i.toRingHom := calc
    P=P %ₘ G := ((modByMonic_eq_self_iff (hg.map _)).mpr hD).symm
    _=Q.map i.toRingHom %ₘ G := modByMonic_eq_of_dvd_sub (hg.map _) (AdjoinRoot.mk_eq_mk.mp he)
    _=(Q %ₘ A).map i.toRingHom := by rw [Polynomial.map_modByMonic _ (hg.map _),←field_poly_embed i g]
  exact ⟨(Q %ₘ A).coeff k,h ▸ (coeff_map i.toRingHom k).symm⟩

variable [Fintype K] [Fintype L] (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e)
variable (l m:ℕ) (hL:Fintype.card L=(Fintype.card K)^m)

include hL in
theorem translated_coeffs (hg:g.Monic) (b t:mixedOver (algebraMap K Ω) g l)
    (w:translatedFibre p e hc (algebraMap K Ω) g l m b t) (P Q:Ω[X])
    (hP:AdjoinRoot.mk _ P=(w.val.1:AdjoinRoot (g.map (algebraMap K Ω))))
    (hQ:AdjoinRoot.mk _ Q=(w.val.2:AdjoinRoot ((jetModulus K l).map (algebraMap K Ω))))
    (dP:P.degree<(g.map (algebraMap K Ω)).degree)
    (dQ:Q.degree<((jetModulus K l).map (algebraMap K Ω)).degree) :
    ∀ k:ℕ,P.coeff k∈Set.range i ∧ Q.coeff k∈Set.range i := by
  obtain ⟨u,hu,_⟩:=(fieldFixedMixed i p e hc g l m hL hg w.val).mp w.property.2.2
  intro k
  rw [←hu] at hP hQ
  exact ⟨reduced_field_coeff i g hg u.1 P hP dP k,
    reduced_field_coeff i _ (jetModulusMonic K l) u.2 Q hQ dQ k⟩

variable [IsAlgClosed Ω]

omit [Fintype L] in
theorem translated_card_le (hg:g.Monic) (b:mixedOver (algebraMap K Ω) g l)
    (hb:mixedOverPrincipal _ g l b) (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l) (ht:mixedOverPrincipal _ g l t)
    (hT:iterEnd (mixedFrob p e hc _ g l) m t=t*mixedBaseLift _ g l a.val) :
    Nat.card (translatedFibre p e hc (algebraMap K Ω) g l m b t)≤Nat.card (hayesPrincipalGroup g l) := by
  rw [←Nat.card_congr (translationEquiv p e hc _ g l m b a t ht hT),
    fibre_card_norm p e hc _ g l hg b hb m a]
  split <;> omega

omit [Fintype L] in
theorem single_base_loss (hg:g.Monic) (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l) (ht:mixedOverPrincipal _ g l t)
    (hT:iterEnd (mixedFrob p e hc _ g l) m t=t*mixedBaseLift _ g l a.val) (x:L) :
    Nat.card (rationalAt i p e hc g l m t x)≤Nat.card (hayesPrincipalGroup g l) := by
  unfold rationalAt;split <;> rename_i h
  · exact translated_card_le g p e hc l m hg _ (step_principal _ g l (i x) h) a t ht hT
  · simp

theorem finite_base_loss (B:Finset Ω) (hg:g.Monic) (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l) (ht:mixedOverPrincipal _ g l t)
    (hT:iterEnd (mixedFrob p e hc _ g l) m t=t*mixedBaseLift _ g l a.val) :
    (∑x∈Finset.univ.filter (fun x:L=>i x∈B),Nat.card (rationalAt i p e hc g l m t x))
      ≤ B.card*Nat.card (hayesPrincipalGroup g l) := by
  classical
  let S:=Finset.univ.filter (fun x:L=>i x∈B)
  have hs:S.card≤B.card := Finset.card_le_card_of_injOn i (fun x hx=>(Finset.mem_filter.mp hx).2)
    i.injective.injOn
  calc
    _≤∑_x∈S,Nat.card (hayesPrincipalGroup g l) := Finset.sum_le_sum
      (fun x _=>single_base_loss i g p e hc l m hg a t ht hT x)
    _=S.card*Nat.card (hayesPrincipalGroup g l) := by simp
    _≤_ := Nat.mul_le_mul_right _ hs

end FqMonicThree.Twist

end
