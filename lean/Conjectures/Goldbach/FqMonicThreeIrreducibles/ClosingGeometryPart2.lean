import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart3
import Mathlib.FieldTheory.AlgebraicClosure

section

/-! Turn the two plain specialized polynomial congruences into an honest mixed Lang
solution. Each base translate of that solution contributes its actual packed scalar
over the prescribed embedded field. -/
namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [Fintype K] [Fintype L] [FiniteDimensional K L]
variable (i:L→ₐ[K]Ω) (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (ℓ:ℕ)

private theorem packed_residue {E:Type*} [Field E] (G P D J:E[X]) (u v t:(AdjoinRoot G)ˣ)
    (hP:AdjoinRoot.mk G P=(u:AdjoinRoot G))
    (hD:AdjoinRoot.mk G D=(v:AdjoinRoot G)) (hJ:AdjoinRoot.mk G J=(t⁻¹:((AdjoinRoot G)ˣ))) :
    AdjoinRoot.mk G ((P*D*J)%ₘG)=((u*v/t:(AdjoinRoot G)ˣ):AdjoinRoot G) := by
  rw [AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub (P*D*J) G),map_mul,map_mul,hP,hD,hJ]
  simp only [div_eq_mul_inv,Units.val_mul]

/-- Variables named a and d0 are different classes: a is the norm class of the
base point; d0 ranges over every solution in its translated orbit. Both divisibility
assumptions are in polynomial rings, before passing to any residue-unit representation. -/
theorem specialized_packed_row (hg:g.Monic) (a d0:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r)
    (x:L) (hclass:closedClass K g ℓ (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) x=some a)
    (t:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (P Q D1 D2 J H:Ω[X])
    (cp:IsCoprime (g.map (algebraMap K Ω)) P)
    (cq:IsCoprime ((jetModulus K ℓ).map (algebraMap K Ω)) Q)
    (hP:g.map (algebraMap K Ω) ∣ P.map (iterateFrobenius Ω p e)-P*(X-C (i x)))
    (hQ:(jetModulus K ℓ).map (algebraMap K Ω) ∣ Q.map (iterateFrobenius Ω p e)-Q*(1-C (i x)*X))
    (d1:AdjoinRoot.mk _ D1=((mixedBaseLift (algebraMap K Ω) g ℓ d0.val).1:AdjoinRoot (g.map (algebraMap K Ω))))
    (d2:AdjoinRoot.mk _ D2=((mixedBaseLift (algebraMap K Ω) g ℓ d0.val).2:AdjoinRoot ((jetModulus K ℓ).map (algebraMap K Ω))))
    (jj:AdjoinRoot.mk (g.map (algebraMap K Ω)) J=(↑(t.1⁻¹):AdjoinRoot (g.map (algebraMap K Ω))))
    (hh:AdjoinRoot.mk ((jetModulus K ℓ).map (algebraMap K Ω)) H=(↑(t.2⁻¹):AdjoinRoot ((jetModulus K ℓ).map (algebraMap K Ω))))
    (D n:ℕ) :
    (((P*D1*J)%ₘ(g.map (algebraMap K Ω)))+X^D*((Q*D2*H)%ₘ((jetModulus K ℓ).map (algebraMap K Ω)))).eval
      ((i x)^n)∈Set.range i := by
  let A:=algebraMap K Ω
  let m:=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r
  let G:=g.map A
  let I:=(jetModulus K ℓ).map A
  let F:=mixedFrob p e hc A g ℓ
  have hi:IsIntegral K (i x):=(IsIntegral.of_finite K x).map i
  have hm:0<m:=Nat.mul_pos hj (Nat.add_pos_left Nat.zero_lt_one _)
  have hf':finrank K L=m:=hf
  have hdiv:(minpoly K (i x)).natDegree∣m:=hf' ▸ embedded_divides i x
  have hclass':closedClass K g ℓ m x=some a:=hclass
  rw [embedded_class i g ℓ m x hi] at hclass'
  have hcp:IsCoprime g (pointPolynomial K (i x) m):=by
    by_contra h
    rw [dite_eq_right h] at hclass'
    cases hclass'
  have hx:(g.map A).eval (i x)≠0:=(good_coprime_iff g (i x) hi m hm hdiv).mp hcp
  let b:=pointStep A g ℓ (i x) hx
  let u0:mixedOver A g ℓ:=(polyResidueUnit G P cp,polyResidueUnit I Q cq)
  let k:=mixedBaseLift A g ℓ d0.val
  have hb:=hayesPointUnits G (i x) hx ℓ
  have hb2:IsCoprime I (1-C (i x)*X):=by simpa only [I,jetModulus,Polynomial.map_pow,Polynomial.map_X] using hb.2.1
  have h0:F u0=u0*b:=by
    apply Prod.ext
    · exact residueUnitLangStep p e hc A g _ P hb.1 cp hP
    · exact residueUnitLangStep p e hc A (jetModulus K ℓ) _ Q hb2 cq hQ
  have hfk:F k=k:=Prod.ext (baseUnitFixed p e hc A g d0.val.1) (baseUnitFixed p e hc A _ d0.val.2)
  have hu:F (u0*k)=(u0*k)*b:=by rw [map_mul,h0,hfk];ac_rfl
  apply fixed_projected_row_in_field i p e hc g ℓ hg a j r hj hf x hx hclass t (u0*k) ht hu _ _
  · exact packed_residue G P D1 J u0.1 k.1 t.1 (polyResidueVal _ _ cp).symm d1 jj
  · exact packed_residue I Q D2 H u0.2 k.2 t.2 (polyResidueVal _ _ cq).symm d2 hh
  · exact degree_modByMonic_lt _ (hg.map _)
  · exact degree_modByMonic_lt _ ((jetModulusMonic K ℓ).map _)

end FqMonicThree.Twist

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter
variable {Ω T I : Type*} [Field Ω] [Field T] [Algebra Ω T] [Fintype I]

theorem modelLayerAt (p e : ℕ) [ExpChar Ω p] [ExpChar T p] (B : Subalgebra Ω T)
    (v : B →+* Ω) (cv : ∀ c, v (algebraMap Ω B c)=c) (G : Ω[X]) (hg : G.Monic)
    (P b : B[X]) (u : IsCoprime (G.map (algebraMap Ω B)) P)
    (h : G.map (algebraMap Ω T) ∣ (P.map B.val.toRingHom).map (iterateFrobenius T p e)-
        P.map B.val.toRingHom*b.map B.val.toRingHom) :
    IsCoprime G (P.map v) ∧ G ∣ (P.map v).map (iterateFrobenius Ω p e)-P.map v*b.map v := by
  have comp : v.comp (algebraMap Ω B)=RingHom.id Ω := RingHom.ext cv
  have hi : (G.map (algebraMap Ω B)).map B.val.toRingHom=G.map (algebraMap Ω T) := by
    rw [Polynomial.map_map]; rfl
  have hv : (G.map (algebraMap Ω B)).map v=G := by rw [Polynomial.map_map,comp,Polynomial.map_id]
  have uv := u.map (Polynomial.mapRingHom v)
  change IsCoprime ((G.map (algebraMap Ω B)).map v) (P.map v) at uv
  have he := transportLangRelation p e B v (G.map (algebraMap Ω B)) P b (hg.map _) (hi ▸ h)
  rw [hv] at he uv; exact ⟨uv,he⟩

theorem specializePackedLang (p e : ℕ) [ExpChar Ω p] [ExpChar T p]
    (G H J K : Ω[X]) (D V : I → Ω[X]) (hg : G.Monic) (hh : H.Monic)
    (P Q : T[X]) (x : T) (d n : ℕ)
    (up : IsCoprime (G.map (algebraMap Ω T)) P) (uq : IsCoprime (H.map (algebraMap Ω T)) Q)
    (hp : G.map (algebraMap Ω T) ∣ P.map (iterateFrobenius T p e)-P*(X-C x))
    (hq : H.map (algebraMap Ω T) ∣ Q.map (iterateFrobenius T p e)-Q*(1-C x*X))
    (Y : I → T) (hy : ∀i, Y i=packedLayerValue (algebraMap Ω T) G H (D i) (V i) J K P Q x d n)
    (S : T →+* curveGerm Ω) (sc : ∀ c, S (algebraMap Ω T c)=Germ.ofFun (fun _ : Ω => c))
    (sx : S x=Germ.ofFun (fun t : Ω => t)) :
    ∀ᶠ v in (cofinite : Filter Ω), ∃ U W : Ω[X],
      IsCoprime G U ∧ IsCoprime H W ∧ G ∣ U.map (iterateFrobenius Ω p e)-U*(X-C v) ∧
      H ∣ W.map (iterateFrobenius Ω p e)-W*(1-C v*X) ∧ ∀ i,
        germValue cofinite (S (Y i)) v=packedLayerValue (RingHom.id Ω) G H (D i) (V i) J K U W v d n := by
  classical
  obtain ⟨B,ft,inc,_,U,W,hU,hW,gu,gw⟩ := twoUnitFiniteModel (K:=T) G H P Q up uq {x}
  let : Algebra.FiniteType Ω B := ft
  let bX : B := ⟨x,inc _ (Finset.mem_singleton_self _)⟩
  have bx : B.val.toRingHom bX=x := rfl
  let bY := fun i => packedLayerValue (algebraMap Ω B) G H (D i) (V i) J K U W bX d n
  have ymap (i : I) : B.val (bY i)=Y i := by
    change B.val.toRingHom (packedLayerValue _ _ _ _ _ _ _ _ _ _ _ _)=_
    rw [packedLayerMap _ _ _ _ _ _ _ _ hg hh,hU,hW,hy]; rfl
  let J0 := S.comp B.val.toRingHom
  have fc (c : Ω) : J0 (algebraMap Ω B c)=Germ.ofFun (fun _ : Ω => (RingHom.id Ω) c) := sc c
  have spread := finiteAlgebraGermSpreads (B:=B) cofinite (RingHom.id Ω) J0 fc
    (insert bX (Finset.univ.image bY))
  have good : ∀ᶠ t in (cofinite : Filter Ω), germValue cofinite (J0 bX) t=t :=
    Germ.coe_eq.mp ((germValueSpec _ _).trans sx)
  filter_upwards [spread,good] with t hv hx
  obtain ⟨v,cv,vs⟩ := hv
  have vb : v bX=t := (vs bX (Finset.mem_insert_self _ _)).trans hx
  have comp : v.comp (algebraMap Ω B)=RingHom.id Ω := RingHom.ext cv
  have h1 := modelLayerAt p e B v cv G hg U (X-C bX) gu (by
    simpa only [bx,hU,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hp)
  have h2 := modelLayerAt p e B v cv H hh W (1-C bX*X) gw (by
    simpa only [bx,hW,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_one] using hq)
  refine ⟨U.map v,W.map v,h1.1,h2.1,?_,?_,fun i => ?_⟩
  · simpa only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,vb] using h1.2
  · simpa only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_one,vb] using h2.2
  · have hvi := vs (bY i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    change v (bY i)=germValue cofinite (S (B.val (bY i))) t at hvi
    rw [ymap] at hvi
    rw [←hvi,show bY i=_ from rfl,packedLayerMap _ _ _ _ _ _ _ _ hg hh,comp,vb]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k Ω T E K : Type*} [Field k] [Field Ω] [Field T] [Field E] [Field K]
    [Algebra K E] [Algebra k Ω] [Algebra Ω T]

theorem mappedLangStep (p e : ℕ) [ExpChar E p] [ExpChar T p] (v : E →+* T)
    (G W B : E[X]) (h : G ∣ W.map (iterateFrobenius E p e)-W*B) :
    G.map v ∣ (W.map v).map (iterateFrobenius T p e)-W.map v*B.map v := by
  rw [←mapLangDifference p e v]; exact Polynomial.map_dvd v h

theorem mappedCoprime {R S : Type*} [CommRing R] [CommRing S] (v : R →+* S) (G W : R[X])
    (hc : IsCoprime G W) : IsCoprime (G.map v) (W.map v) :=
  hc.map (Polynomial.mapRingHom v)

theorem genericPackedOrbit (p e : ℕ) [ExpChar E p] (A : k →+* E) (v : E →+* T)
    (comp : v.comp A=(algebraMap Ω T).comp (algebraMap k Ω))
    (g : k[X]) (hg : g.Monic) (l : ℕ) (x : E) (W Z : E[X])
    (r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l) (ri : Function.Injective r)
    (M : arithmeticData p e A g l x W Z r) [Fintype (E ≃ₐ[K] E)]
    (J H : Ω[X]) (hj : IsCoprime (g.map (algebraMap k Ω)) J)
    (hh : IsCoprime ((jetModulus k l).map (algebraMap k Ω)) H)
    (s : (E ≃ₐ[K] E) → T →+* T)
    (se : ∀ i, (s i).comp v=v.comp i.toRingHom)
    (sc : ∀i, (s i).comp (algebraMap Ω T)=algebraMap Ω T)
    (sx : ∀i,s i (v x)=v x) (xp : Function.Injective (fun n:ℕ=>(v x)^n)) :
    ∃ (n : ℕ) (w : T), Function.Injective (fun i => s i w) ∧ ∀i,s i w=
      packedLayerValue (algebraMap Ω T) (g.map (algebraMap k Ω)) ((jetModulus k l).map (algebraMap k Ω))
        ((residueRepresentative g ((r i).val.1 : AdjoinRoot g)).map (algebraMap k Ω))
        ((residueRepresentative _ ((r i).val.2 : AdjoinRoot (jetModulus k l))).map (algebraMap k Ω))
        J H (W.map v) (Z.map v) (v x) g.natDegree n := by
  let c := algebraMap Ω T
  let b := algebraMap k Ω
  let f := v.comp A
  have mt (P : k[X]) : (P.map b).map c=P.map f := by rw [Polynomial.map_map,←comp]
  have me (P : k[X]) : (P.map A).map v=P.map f := Polynomial.map_map _ _ _
  have ww := mappedCoprime v _ _ M.unitF
  have zz := mappedCoprime v _ _ M.unitI
  have jj := mappedCoprime c _ _ hj
  have hh' := mappedCoprime c _ _ hh
  rw [me] at ww zz
  rw [mt] at jj hh'
  have mv (i : E ≃ₐ[K] E) : (originCode f g l (W.map v) (Z.map v) (J.map c) (H.map c)).map (s i)=
      twistCode f g l (W.map v) (Z.map v) (J.map c) (H.map c) (r i) := by
    have sf : (s i).comp f=f := by
      change (s i).comp (v.comp A)=v.comp A
      rw [comp,←RingHom.comp_assoc,sc]
    apply moveTwistCode f g hg l _ _ _ _ (s i) sf
    · rw [Polynomial.map_map,sc]
    · rw [Polynomial.map_map,sc]
    · exact liftDisplacement A v _ _ (se i) _ _ _ (M.moveF i _ (representativeValue _ _))
    · exact liftDisplacement A v _ _ (se i) _ _ _ (M.moveI i _ (representativeValue _ _))
  obtain ⟨n,sep,eqn⟩ := separatedTwistOrbit f g hg l _ _ _ _ r ri ww jj zz hh' s mv (v x) sx xp
  refine ⟨n,_,sep,fun i => (eqn i).trans ?_⟩
  unfold packedLayerValue twistCode twistLayer
  simp only [Polynomial.map_map,←comp]
  rfl

end GoldbachDesk.Hayes

end

section

/-! The geometric function is precisely the named twistCode of the actual model. -/
namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

private theorem lift_rep {K Ω:Type*} [Field K] [Field Ω] (A:K→+*Ω) (g:K[X]) (v:(AdjoinRoot g)ˣ) :
    AdjoinRoot.mk (g.map A) ((residueRepresentative g (v:AdjoinRoot g)).map A)=
      (baseUnitMap A g v:AdjoinRoot (g.map A)) := by
  change _=AdjoinRoot.map A g (g.map A) (dvd_refl _) (v:AdjoinRoot g)
  rw [←residueBaseMapMk,representativeValue]

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [Fintype K] [Fintype L] [FiniteDimensional K L]
variable (i:L→ₐ[K]Ω) (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (ℓ:ℕ)

/-- On every target-class base point, every specialized conjugate row of the coded
geometric model takes its value in the actual fixed subfield. -/
theorem specialized_twistCode_in_field (hg:g.Monic) (a d0:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r)
    (x:L) (hclass:closedClass K g ℓ (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) x=some a)
    (t:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (P Q J H:Ω[X]) (cp:IsCoprime (g.map (algebraMap K Ω)) P)
    (cq:IsCoprime ((jetModulus K ℓ).map (algebraMap K Ω)) Q)
    (hP:g.map (algebraMap K Ω) ∣ P.map (iterateFrobenius Ω p e)-P*(X-C (i x)))
    (hQ:(jetModulus K ℓ).map (algebraMap K Ω) ∣ Q.map (iterateFrobenius Ω p e)-Q*(1-C (i x)*X))
    (jj:AdjoinRoot.mk (g.map (algebraMap K Ω)) J=(↑(t.1⁻¹):AdjoinRoot (g.map (algebraMap K Ω))))
    (hh:AdjoinRoot.mk ((jetModulus K ℓ).map (algebraMap K Ω)) H=(↑(t.2⁻¹):AdjoinRoot ((jetModulus K ℓ).map (algebraMap K Ω))))
    (n:ℕ) :
    (twistCode (algebraMap K Ω) g ℓ P Q J H d0).eval ((i x)^n)∈Set.range i := by
  let A:=algebraMap K Ω
  exact specialized_packed_row i p e hc g ℓ hg a d0 j r hj hf x hclass t ht P Q
    ((residueRepresentative g (d0.val.1:AdjoinRoot g)).map A)
    ((residueRepresentative (jetModulus K ℓ) (d0.val.2:AdjoinRoot (jetModulus K ℓ))).map A)
    J H cp cq hP hQ (lift_rep A g d0.val.1) (lift_rep A (jetModulus K ℓ) d0.val.2) jj hh g.natDegree n

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Filter GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

variable {K Ω Γ:Type*} [Field K] [Field Ω] [Algebra K Ω] [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (l j:ℕ)

theorem cofiniteLangRows (hg:g.Monic) (hj:0<j) (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l)
    (ht:iterEnd (mixedFrob p e hc _ g l) j t=t*mixedBaseLift _ g l a.val)
    (τ:Γ→hayesPrincipalGroup g l) (D V:Γ→Ω[X]) (J T:Ω[X])
    (hD:∀s,AdjoinRoot.mk _ (D s)=((mixedBaseLift (algebraMap K Ω) g l (τ s).val).1:AdjoinRoot (g.map (algebraMap K Ω))))
    (hV:∀s,AdjoinRoot.mk _ (V s)=((mixedBaseLift (algebraMap K Ω) g l (τ s).val).2:AdjoinRoot ((jetModulus K l).map (algebraMap K Ω))))
    (hJ:AdjoinRoot.mk (g.map (algebraMap K Ω)) J=(↑(t.1⁻¹):AdjoinRoot (g.map (algebraMap K Ω))))
    (hT:AdjoinRoot.mk ((jetModulus K l).map (algebraMap K Ω)) T=(↑(t.2⁻¹):AdjoinRoot ((jetModulus K l).map (algebraMap K Ω))))
    (d n:ℕ) (U:Γ→Ω→Ω)
    (spread:∀ᶠ ξ in (cofinite:Filter Ω), ∃P Q:Ω[X],
      IsCoprime (g.map (algebraMap K Ω)) P ∧ IsCoprime ((jetModulus K l).map (algebraMap K Ω)) Q ∧
      g.map (algebraMap K Ω) ∣ P.map (iterateFrobenius Ω p e)-P*(X-C ξ) ∧
      (jetModulus K l).map (algebraMap K Ω) ∣ Q.map (iterateFrobenius Ω p e)-Q*(1-C ξ*X) ∧
      ∀s,U s ξ=packedLayerValue (RingHom.id Ω) (g.map (algebraMap K Ω))
        ((jetModulus K l).map (algebraMap K Ω)) (D s) (V s) J T P Q ξ d n) :
    ∃bad:Finset Ω,rowsOnClass g l j a U bad := by
  classical
  let bad:Finset Ω:=(eventually_cofinite.mp spread).toFinset
  refine ⟨bad,?_⟩
  intro L fL ftL alg dim i r
  dsimp only
  intro hf x hclass hx s
  have good:=Classical.byContradiction (fun h=>hx ((eventually_cofinite.mp spread).mem_toFinset.mpr h))
  obtain ⟨P,Q,cp,cq,hP,hQ,rows⟩:=good
  rw [rows s]
  simpa only [packedLayerValue,Polynomial.map_id] using
    specialized_packed_row i p e hc g l hg a (τ s) j r hj hf x hclass t ht P Q (D s) (V s) J T
      cp cq hP hQ (hD s) (hV s) hJ hT d n

end FqMonicThree.Twist

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k Ω T E K : Type*} [Field k] [Field Ω] [Field T] [Field E] [Field K]
    [Algebra K E] [Algebra k Ω] [Algebra Ω T]

theorem packedLangLifts (p e : ℕ) [ExpChar E p] [ExpChar T p] (A : k →+* E) (v : E →+* T)
    (comp : v.comp A=(algebraMap Ω T).comp (algebraMap k Ω)) (g : k[X]) (l : ℕ)
    (x : E) (W Z : E[X]) (r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l)
    (M : arithmeticData p e A g l x W Z r) :
    let G := (g.map (algebraMap k Ω)).map (algebraMap Ω T)
    let H := ((jetModulus k l).map (algebraMap k Ω)).map (algebraMap Ω T)
    IsCoprime G (W.map v) ∧ IsCoprime H (Z.map v) ∧
      G ∣ (W.map v).map (iterateFrobenius T p e)-W.map v*(X-C (v x)) ∧
      H ∣ (Z.map v).map (iterateFrobenius T p e)-Z.map v*(1-C (v x)*X) := by
  let b := algebraMap k Ω; let c := algebraMap Ω T
  have join (P : k[X]) : (P.map b).map c=(P.map A).map v := by rw [Polynomial.map_map,Polynomial.map_map,comp]
  change IsCoprime ((g.map b).map c) _ ∧ IsCoprime (((jetModulus k l).map b).map c) _ ∧ _ ∧ _
  rw [join g,join (jetModulus k l)]
  exact ⟨mappedCoprime v _ _ M.unitF,mappedCoprime v _ _ M.unitI,
    by simpa only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X] using mappedLangStep p e v _ _ _ M.langF,
    by simpa only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_one]
       using mappedLangStep p e v _ _ _ M.langI⟩

theorem embeddedPlaneRelation {k Ω L T : Type*} [Field k] [Field Ω] [Field L] [Field T]
    [Algebra k Ω] [Algebra Ω T] [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] (v : T →+* L) (c : Ω →+* L) (x : T)
    (vc : v.comp (algebraMap Ω T)=c) (cc : c.comp (algebraMap k Ω)=algebraMap k L)
    (vx : v x=algebraMap (RatFunc k) L RatFunc.X) (w : T) :
    ∃R:(Ω[X])[X], R≠0 ∧ R.eval₂ (eval₂RingHom (algebraMap Ω T) x) w=0 := by
  obtain ⟨R,hr,hz⟩:=rawBivariateRelation (algebraMap k Ω) c cc (v w)
  refine ⟨R,hr,v.injective ?_⟩
  change v (bivariateValue (algebraMap Ω T) x w R)=v 0
  rw [mapBivariate,vc,vx,map_zero]; exact hz

theorem representativeCoprime {Ω : Type*} [Field Ω] (G : Ω[X]) (u : (AdjoinRoot G)ˣ) :
    IsCoprime G (residueRepresentative G (u : AdjoinRoot G)) :=
  (coprimeIffResidueUnit _ _).mpr ((representativeValue G (u : AdjoinRoot G)).symm ▸ u.isUnit)

end GoldbachDesk.Hayes

end

section

namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

/-- The concrete fixed inverse-polynomial parameters also meet the coprimality
hypotheses of the geometric orbit separation. -/
theorem inverse_parameter_data {Ω:Type*} [Field Ω] (G:Ω[X]) (v:(AdjoinRoot G)ˣ) :
    let J:=residueRepresentative G (↑(v⁻¹):AdjoinRoot G)
    IsCoprime G J ∧ AdjoinRoot.mk G J=(↑(v⁻¹):AdjoinRoot G) := by
  let J:=residueRepresentative G (↑(v⁻¹):AdjoinRoot G)
  have he:AdjoinRoot.mk G J=(↑(v⁻¹):AdjoinRoot G):=representativeValue _ _
  exact ⟨(coprimeIffResidueUnit G J).mpr (he ▸ Units.isUnit _),he⟩

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [Fintype K] [Fintype L] [FiniteDimensional K L]
variable (i:L→ₐ[K]Ω) (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (ℓ:ℕ)

/-- Same expression as in the geometric specialization of the generic orbit, including
the base identity map on the fixed constants. -/
theorem specialized_packedLayerValue_in_field (hg:g.Monic) (a d0:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r)
    (x:L) (hclass:closedClass K g ℓ (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) x=some a)
    (t:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (P Q J H:Ω[X]) (cp:IsCoprime (g.map (algebraMap K Ω)) P)
    (cq:IsCoprime ((jetModulus K ℓ).map (algebraMap K Ω)) Q)
    (hP:g.map (algebraMap K Ω) ∣ P.map (iterateFrobenius Ω p e)-P*(X-C (i x)))
    (hQ:(jetModulus K ℓ).map (algebraMap K Ω) ∣ Q.map (iterateFrobenius Ω p e)-Q*(1-C (i x)*X))
    (jj:AdjoinRoot.mk (g.map (algebraMap K Ω)) J=(↑(t.1⁻¹):AdjoinRoot (g.map (algebraMap K Ω))))
    (hh:AdjoinRoot.mk ((jetModulus K ℓ).map (algebraMap K Ω)) H=(↑(t.2⁻¹):AdjoinRoot ((jetModulus K ℓ).map (algebraMap K Ω))))
    (n:ℕ) :
    let A:=algebraMap K Ω
    packedLayerValue (RingHom.id Ω) (g.map A) ((jetModulus K ℓ).map A)
      ((residueRepresentative g (d0.val.1:AdjoinRoot g)).map A)
      ((residueRepresentative (jetModulus K ℓ) (d0.val.2:AdjoinRoot (jetModulus K ℓ))).map A)
      J H P Q (i x) g.natDegree n∈Set.range i := by
  simpa only [packedLayerValue,Polynomial.map_id,twistCode,twistLayer] using
    specialized_twistCode_in_field i p e hc g ℓ hg a d0 j r hj hf x hclass t ht P Q J H cp cq hP hQ jj hh n

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Filter GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical
universe u v w
variable {K:Type u} [Field K] [Fintype K] {Ω:Type*} [Field Ω] [Algebra K Ω]
variable {Γ:Type w} (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (l j:ℕ)

def canonicalSpreads (τ:Γ→hayesPrincipalGroup g l) (J T:Ω[X]) (n:ℕ) (U:Γ→Ω→Ω) : Prop :=
  let A:=algebraMap K Ω
  ∀ᶠ ξ in (cofinite:Filter Ω),∃P Q:Ω[X],IsCoprime (g.map A) P ∧ IsCoprime ((jetModulus K l).map A) Q ∧
    g.map A ∣ P.map (iterateFrobenius Ω p e)-P*(X-C ξ) ∧
    (jetModulus K l).map A ∣ Q.map (iterateFrobenius Ω p e)-Q*(1-C ξ*X) ∧
    ∀s,U s ξ=packedLayerValue (RingHom.id Ω) (g.map A) ((jetModulus K l).map A)
      ((residueRepresentative g ((τ s).val.1:AdjoinRoot g)).map A)
      ((residueRepresentative (jetModulus K l) ((τ s).val.2:AdjoinRoot (jetModulus K l))).map A)
      J T P Q ξ g.natDegree n

theorem canonicalRowsOnClass (hg:g.Monic) (hj:0<j) (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l)
    (ht:iterEnd (mixedFrob p e hc _ g l) j t=t*mixedBaseLift _ g l a.val)
    (τ:Γ→hayesPrincipalGroup g l) (J T:Ω[X])
    (hJ:AdjoinRoot.mk (g.map (algebraMap K Ω)) J=(↑(t.1⁻¹):AdjoinRoot (g.map (algebraMap K Ω))))
    (hT:AdjoinRoot.mk ((jetModulus K l).map (algebraMap K Ω)) T=(↑(t.2⁻¹):AdjoinRoot ((jetModulus K l).map (algebraMap K Ω))))
    (n:ℕ) (U:Γ→Ω→Ω) (spread:canonicalSpreads p e g l τ J T n U) :
    ∃bad:Finset Ω,rowsOnClass g l j a U bad := by
  classical
  unfold canonicalSpreads at spread
  let bad:Finset Ω:=(eventually_cofinite.mp spread).toFinset
  refine ⟨bad,?_⟩
  intro L fL ftL alg dim i r
  dsimp only
  intro hf x hclass hx s
  have good:=Classical.byContradiction (fun h=>hx ((eventually_cofinite.mp spread).mem_toFinset.mpr h))
  obtain ⟨P,Q,cp,cq,hP,hQ,rows⟩:=good
  rw [rows s]
  exact specialized_packedLayerValue_in_field i p e hc g l hg a (τ s) j r hj hf x hclass t ht P Q J T
    cp cq hP hQ hJ hT n

theorem classWitness_of_specialized_orbit (hg:g.Monic) (hj:0<j) (a:hayesPrincipalGroup g l)
    (t:mixedOver (algebraMap K Ω) g l)
    (ht:iterEnd (mixedFrob p e hc _ g l) j t=t*mixedBaseLift _ g l a.val)
    (E:Type v) [Field E] [Fintype Γ] (card:Fintype.card Γ=Nat.card (hayesPrincipalGroup g l))
    (ψ:Ω[X]→+*E) (z:E) (al:∃R:(Ω[X])[X],R≠0 ∧ R.eval₂ ψ z=0)
    (J0:E→+*curveGerm Ω) (coeff:∀U:Ω[X],J0 (ψ U)=Germ.ofFun (fun x:Ω=>U.eval x))
    (σ:Γ→E→+*E) (sep:Function.Injective (fun s=>σ s z)) (fix:∀s,∀U:Ω[X],σ s (ψ U)=ψ U)
    (U:Γ→Ω→Ω) (germs:∀s,Germ.ofFun (U s)=J0 (σ s z))
    (τ:Γ→hayesPrincipalGroup g l) (J T:Ω[X])
    (hJ:AdjoinRoot.mk (g.map (algebraMap K Ω)) J=(↑(t.1⁻¹):AdjoinRoot (g.map (algebraMap K Ω))))
    (hT:AdjoinRoot.mk ((jetModulus K l).map (algebraMap K Ω)) T=(↑(t.2⁻¹):AdjoinRoot ((jetModulus K l).map (algebraMap K Ω))))
    (n:ℕ) (spread:canonicalSpreads p e g l τ J T n U) :
    Nonempty (ClassRowWitness.{u,v,w} (Ω:=Ω) g l j a) := by
  obtain ⟨B,hB⟩:=canonicalRowsOnClass p e hc g l j hg hj a t ht τ J T hJ hT n U spread
  exact rows_from_algebraic_relation g l j a E Γ card ψ z al J0 coeff σ sep fix U germs B hB

end FqMonicThree.Twist

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter FqMonicThree.Twist
variable {k Ω T E K : Type} [Field k] [Fintype k] [Field Ω] [Field T] [Field E] [Field K]
    [Algebra K E] [Algebra k Ω] [Algebra Ω T]

theorem classWitnessFromSource (p e : ℕ) [ExpChar E p] [ExpChar T p] [ExpChar Ω p] [IsAlgClosed Ω]
    (hc : Fintype.card k=p^e) (A : k →+* E) (v : E →+* T)
    (comp : v.comp A=(algebraMap Ω T).comp (algebraMap k Ω))
    (g : k[X]) (hg : g.Monic) (l j : ℕ) (hj : 0<j) (a : hayesPrincipalGroup g l)
    (x : E) (W Z : E[X]) (r : (E ≃ₐ[K] E) →* hayesPrincipalGroup g l) (bij : Function.Bijective r)
    (M : arithmeticData p e A g l x W Z r) [Fintype (E ≃ₐ[K] E)]
    (s : (E ≃ₐ[K] E) → T →+* T) (se : ∀ i, (s i).comp v=v.comp i.toRingHom)
    (sc : ∀i, (s i).comp (algebraMap Ω T)=algebraMap Ω T)
    (sx : ∀i,s i (v x)=v x) (xp : Function.Injective (fun n:ℕ=>(v x)^n))
    (raw : ∀ w : T,∃R:(Ω[X])[X],R≠0 ∧ R.eval₂ (eval₂RingHom (algebraMap Ω T) (v x)) w=0)
    (F : T →+* curveGerm Ω) (fc : ∀c,F (algebraMap Ω T c)=Germ.ofFun (fun _ : Ω => c))
    (fx : F (v x)=Germ.ofFun (fun t : Ω => t))
    (coeff : ∀U:Ω[X],F (U.eval₂ (algebraMap Ω T) (v x))=Germ.ofFun (fun t:Ω=>U.eval t))
    (fix : ∀i,∀U:Ω[X],s i (U.eval₂ (algebraMap Ω T) (v x))=U.eval₂ (algebraMap Ω T) (v x)) :
    Nonempty (ClassRowWitness.{0,0,0} (Ω:=Ω) g l j a) := by
  classical
  let b := algebraMap k Ω
  let G := g.map b
  let H := (jetModulus k l).map b
  obtain ⟨t,_,ht,_⟩ := exists_fixed_translation p e hc b g l hg a j hj
  let J := residueRepresentative G (t.1⁻¹ : (AdjoinRoot G)ˣ)
  let V := residueRepresentative H (t.2⁻¹ : (AdjoinRoot H)ˣ)
  have uJ : IsCoprime G J := representativeCoprime G (t.1⁻¹)
  have uV : IsCoprime H V := representativeCoprime H (t.2⁻¹)
  obtain ⟨n,w,sep,eqw⟩ := genericPackedOrbit p e A v comp g hg l x W Z r bij.1 M J V uJ uV s se sc sx xp
  let rows := fun i => germValue cofinite (F (s i w))
  have card : Fintype.card (E ≃ₐ[K] E)=Nat.card (hayesPrincipalGroup g l) := by
    rw [←Nat.card_eq_fintype_card]; exact Nat.card_congr (Equiv.ofBijective r bij)
  let D := fun i => (residueRepresentative g ((r i).val.1 : AdjoinRoot g)).map b
  let I' := fun i => (residueRepresentative _ ((r i).val.2 : AdjoinRoot (jetModulus k l))).map b
  obtain ⟨up,uq,hp,hq⟩ := packedLangLifts (Ω:=Ω) p e A v comp g l x W Z r M
  have spr := specializePackedLang p e G H J V D I' (hg.map b) ((jetModulusMonic k l).map b)
    (W.map v) (Z.map v) (v x) g.natDegree n up uq hp hq (fun i=>s i w) eqw F fc fx
  exact classWitness_of_specialized_orbit p e hc g l j hg hj a t ht T card
    (eval₂RingHom (algebraMap Ω T) (v x)) w (raw w) F coeff s sep fix rows
    (fun _=>germValueSpec _ _) r J V (representativeValue G _) (representativeValue H _) n spr

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter IntermediateField FqMonicThree.Twist
open scoped TensorProduct
variable {k E L : Type} [Field k] [Fintype k] [Field E] [Field L]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    [Algebra (RatFunc k) L] [IsScalarTower (RatFunc k) E L] [IsScalarTower k (RatFunc k) L]
    [FiniteDimensional (RatFunc k) E] [IsGalois (RatFunc k) E]
    [IsAlgClosed L] [Algebra.IsAlgebraic (RatFunc k) L]

theorem regularTensorClassRows (p e : ℕ) [ExpChar E p] [ExpChar L p] (hc:Fintype.card k=p^e)
    (g : k[X]) (hg:g.Monic) (l j:ℕ) (hj:0<j) (a:hayesPrincipalGroup g l)
    (W Z:E[X]) (r:(E ≃ₐ[RatFunc k] E)→*hayesPrincipalGroup g l) (bij:Function.Bijective r)
    (reg:∀y:E,IsIntegral k y→y∈(algebraMap k E).range)
    (M:arithmeticData p e (algebraMap k E) g l (algebraMap (RatFunc k) E RatFunc.X) W Z r) :
    Nonempty (ClassRowWitness.{0,0,0} (Ω:=algebraicClosure k L) g l j a) := by
  classical
  let C0 := algebraicClosure k L
  let Ω := (C0 : Type)
  let T := Ω ⊗[k] E
  let x := algebraMap (RatFunc k) E RatFunc.X
  let hf : IsField T := geometricTensorField reg C0
  let : Field T := hf.toField
  let c := algebraMap Ω T
  let v := (Algebra.TensorProduct.includeRight : E →ₐ[k] Ω ⊗[k] E).toRingHom
  let s := fun i : E ≃ₐ[RatFunc k] E => tensorArithmeticAction (Ω:=Ω) i
  let : ExpChar Ω p := C0.val.toRingHom.expChar C0.val.injective p
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  let : ExpChar T p := expChar_of_injective_ringHom v.injective p
  have comp : v.comp (algebraMap k E)=c.comp (algebraMap k Ω) := tensorScalarsCommute
  obtain ⟨ι,hι,hval⟩ := geometricTensorEmbed (E:=E) C0 hf
  have hcι : ι.toRingHom.comp c=C0.val.toRingHom := by
    ext1 b
    change ι (b ⊗ₜ[k] (1:E))=C0.val b
    rw [hval,map_one,mul_one]; rfl
  have hxι : ι (v x)=algebraMap (RatFunc k) L RatFunc.X := by
    change ι ((1:Ω) ⊗ₜ[k] x)=_
    rw [hval]
    change (1:L)*(algebraMap E L x)=_
    rw [one_mul]
    exact (IsScalarTower.algebraMap_apply (RatFunc k) E L RatFunc.X).symm
  obtain ⟨F,fc,fx⟩:=actualTensorSections (k:=k) (C:=Ω) E
  have fcx (c0:Ω): F (c c0)=Germ.ofFun (fun _:Ω=>c0):=fc c0
  have fxx : F (v x)=Germ.ofFun (fun t:Ω=>t):=fx
  have se (i:E≃ₐ[RatFunc k]E): (s i).comp v=v.comp i.toRingHom := tensorActionE i
  have sc (i:E≃ₐ[RatFunc k]E): (s i).comp c=c := tensorActionC i
  have sx (i:E≃ₐ[RatFunc k]E): s i (v x)=v x := tensorActionX i
  let ρ := v.comp (algebraMap (RatFunc k) E)
  have xp : Function.Injective (fun n:ℕ=>(v x)^n) := ratParameterPowers ρ
  have raw (w:T) := embeddedPlaneRelation ι.toRingHom C0.val.toRingHom (v x) hcι
    (show C0.val.toRingHom.comp (algebraMap k Ω)=algebraMap k L from RingHom.ext C0.val.commutes) hxι w
  exact classWitnessFromSource p e hc (algebraMap k E) v comp g hg l j hj a x W Z r bij M s se sc sx xp
    raw F fcx fxx (parameterRowGerms F (v x) fcx fxx) (fun i=>parameterRowFix (s i) (v x) (sc i) (sx i))

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open IntermediateField Polynomial FqMonicThree.RayApprox

theorem actualFieldClassRows (k : Type) [Field k] [Fintype k] (p e : ℕ) [ExpChar k p]
    (hc : Fintype.card k=p^e) (g:k[X]) (hg:g.Monic) (l j:ℕ) (hj:0<j) (a:hayesPrincipalGroup g l) :
    Nonempty (FqMonicThree.Twist.ClassRowWitness.{0,0,0}
      (Ω:=algebraicClosure k (AlgebraicClosure (RatFunc k))) g l j a) := by
  classical
  let K := RatFunc k
  let L := AlgebraicClosure K
  let : ExpChar K p := expChar_of_injective_ringHom (algebraMap k K).injective p
  let : ExpChar L p := expChar_of_injective_ringHom (algebraMap K L).injective p
  obtain ⟨U,V,sp,fd,gal,_⟩ := hayesSourceGalois (L:=L) p e hc (algebraMap k K) g hg RatFunc.X
    (transcendentalParameter g hg) l
  let E := sourceField K U V
  let : FiniteDimensional K E := fd
  let : IsGalois K E := gal
  let A := (algebraMap K E).comp (algebraMap k K)
  let : Algebra k E := A.toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun t => by
    rw [IsScalarTower.algebraMap_apply k K L]
    change algebraMap K L (algebraMap k K t)=algebraMap E L (algebraMap K E (algebraMap k K t))
    exact IsScalarTower.algebraMap_apply K E L _
  obtain ⟨W,Z,r,bij,reg,M⟩ := fullDataFromSource p e hc g hg l U V sp
  exact regularTensorClassRows (L:=L) p e hc g hg l j hj a W Z r bij reg M

theorem actualPrimeProjectedRows (p : ℕ) [Fact p.Prime] : primeProjectedRows p := by
  intro g hg l j hj _ a
  exact actualFieldClassRows (ZMod p) p 1 (by rw [pow_one]; exact ZMod.card p) g hg l j hj a

theorem ternaryMonicOriginal : ∀ (q : ℕ) [Fact q.Prime] (F : Polynomial (ZMod q)), q ≠ 2 →
    F.Monic → 2 ≤ F.natDegree → ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
    Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k :=
  frozen_after_projected_rows (fun p _ _=>actualPrimeProjectedRows p)

end GoldbachDesk.Hayes

end
