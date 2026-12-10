import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveOrbit
import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart3
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesGermEvaluation
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesSpectralPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.RayCompleteReduction
import Conjectures.Goldbach.FqMonicThreeIrreducibles.RayTwistPart1
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.TensorProduct.Maps

section

namespace GoldbachDesk.Hayes
open Polynomial

noncomputable def bivariateValue {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (x y : S) :
    (R[X])[X] →+* S := eval₂RingHom (eval₂RingHom i x) y

theorem rawBivariateRelation {k C L : Type*} [Field k] [Field C] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] (a : k →+* C) (i : C →+* L) (hc : i.comp a=algebraMap k L)
    (y : L) : ∃ P : (C[X])[X], P ≠ 0 ∧
      bivariateValue i (algebraMap (RatFunc k) L RatFunc.X) y P=0 := by
  let K := RatFunc k
  let x := algebraMap K L RatFunc.X
  let ρ : k[X] →+* L := (algebraMap K L).comp (algebraMap k[X] K)
  let : Algebra k[X] L := ρ.toAlgebra
  let : IsScalarTower k[X] K L := IsScalarTower.of_algebraMap_eq' rfl
  have alg := (IsFractionRing.isAlgebraic_iff k[X] K L).mpr (Algebra.IsAlgebraic.isAlgebraic (R:=K) y)
  obtain ⟨P,hp,hv⟩ := alg
  let aP := Polynomial.mapRingHom a
  let Q := P.map aP
  have nz : Q≠0 := (Polynomial.map_ne_zero_iff (f:=aP) (Polynomial.map_injective a a.injective)).mpr hp
  have cP : (eval₂RingHom i x).comp aP=ρ := by
    apply Polynomial.ringHom_ext
    · intro r
      change ((Polynomial.C r).map a).eval₂ i x=algebraMap K L (algebraMap k[X] K (Polynomial.C r))
      rw [Polynomial.map_C,eval₂_C,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C,
        ←IsScalarTower.algebraMap_apply k K L]
      exact DFunLike.congr_fun hc r
    · change ((X : k[X]).map a).eval₂ i x=algebraMap K L (algebraMap k[X] K X)
      rw [Polynomial.map_X,eval₂_X,RatFunc.algebraMap_X]
  have hz : bivariateValue i x y Q=0 := by
    change (P.map aP).eval₂ (eval₂RingHom i x) y=0
    rw [Polynomial.eval₂_map,cP]
    exact hv
  exact ⟨Q,nz,hz⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L]
    [Algebra k L] [IsScalarTower k E L]

theorem constantMinpolyBaseChange (reg : ∀ y : E, IsIntegral k y → y ∈ (algebraMap k E).range)
    (x : L) (hx : IsIntegral k x) : (minpoly k x).map (algebraMap k E)=minpoly E x := by
  let j := algebraMap k E
  let f := minpoly k x
  let h := minpoly E x
  have hxE := hx.tower_top (A:=E)
  have monf : f.Monic := minpoly.monic hx
  have monh : h.Monic := minpoly.monic hxE
  have dvd : h ∣ f.map j := minpoly.dvd E x (by
    rw [show j = algebraMap k E from rfl,aeval_map_algebraMap]; exact minpoly.aeval k x)
  have lift : h ∈ Polynomial.lifts j := (Polynomial.lifts_iff_coeff_lifts h).mpr
    (fun i => reg _ (Polynomial.isIntegral_coeff_of_dvd f h monf monh dvd i))
  obtain ⟨v,hv⟩ := lift
  change v.map j=h at hv
  have mv : v.Monic := monic_map_iff.mp (hv ▸ monh)
  have vroot : aeval x v=0 := by
    rw [←aeval_map_algebraMap E x v,show v.map (algebraMap k E)=h from hv]
    exact minpoly.aeval E x
  have d1 : f ∣ v := minpoly.dvd k x vroot
  have d2 : v ∣ f := (Polynomial.map_dvd_map j j.injective mv).mp (hv ▸ dvd)
  have vf : f=v := eq_of_monic_of_associated monf mv (associated_of_dvd_dvd d1 d2)
  exact (congrArg (fun t : k[X] => t.map j) vf).trans hv

theorem embedThroughRoot {A F : Type*} [Field A] [Field F] [Algebra A F]
    (x : F) (hx : IsIntegral A x) (s : A →+* F)
    (h : (minpoly A x).eval₂ s x=0) :
    ∃ t : (adjoin A ({x} : Set F)) →+* F,
      (∀ z : A, t (algebraMap A _ z)=s z) ∧ t (AdjoinSimple.gen A x)=x := by
  let P := minpoly A x
  let hα := adjoinRootEquivAdjoin A hx
  let u := AdjoinRoot.lift s x h
  refine ⟨u.comp hα.symm.toRingHom,?_,?_⟩
  · intro z
    change u (hα.symm (algebraMap A _ z))=s z
    rw [hα.symm.commutes]
    exact AdjoinRoot.lift_of h
  · change u (hα.symm (AdjoinSimple.gen A x))=x
    rw [show hα.symm (AdjoinSimple.gen A x)=AdjoinRoot.root P from adjoinRootEquivAdjoin_symm_apply_gen _ _]
    exact AdjoinRoot.lift_root h

theorem extendAutConstantEmbedding (reg : ∀ y : E, IsIntegral k y → y ∈ (algebraMap k E).range)
    (x : L) (hx : IsIntegral k x) (s : E ≃ₐ[k] E) :
    ∃ t : (adjoin E ({x} : Set L)) →+* L,
      (∀ z : E, t (algebraMap E _ z)=algebraMap E L (s z)) ∧ t (AdjoinSimple.gen E x)=x := by
  let a := algebraMap E L
  have eqn := constantMinpolyBaseChange reg x hx
  have hom : s.toRingHom.comp (algebraMap k E)=algebraMap k E := RingHom.ext s.commutes
  have hfix : (minpoly E x).map s.toRingHom=minpoly E x := by
    rw [←eqn,Polynomial.map_map,hom]
  have hr : (minpoly E x).eval₂ (a.comp s.toRingHom) x=0 := by
    rw [←Polynomial.eval₂_map,hfix]
    exact minpoly.aeval E x
  exact embedThroughRoot x (hx.tower_top (A:=E)) (a.comp s.toRingHom) hr

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter
variable {C T I : Type*} [Field C] [Field T] [Algebra C T] [Fintype I]

theorem separatedSpread (J : T →+* curveGerm C)
    (jc : ∀ c, J (algebraMap C T c)=Germ.ofFun (fun _ : C => c))
    (t : T) (jt : J t=Germ.ofFun (fun x : C => x))
    (Z : I → T) (hi : Function.Injective Z) (S : Finset T) :
    ∃ B : Subalgebra C T, Algebra.FiniteType C B ∧ (∀ z ∈ S, z ∈ B) ∧
      ∃ (bX : B) (w : I → B), bX.val=t ∧ (∀ i, (w i).val=Z i) ∧
      ∀ᶠ x in (cofinite : Filter C), ∃ v : B →+* C,
        (∀ c, v (algebraMap C B c)=c) ∧ v bX=x ∧ Function.Injective (v ∘ w) := by
  classical
  let Y : Finset T := Finset.univ.image Z
  let U : Finset T := (Finset.univ : Finset (I × I)).image (fun z => (Z z.1-Z z.2)⁻¹)
  let F : Finset T := insert t (S ∪ (Y ∪ U))
  let B := Algebra.adjoin C (F : Set T)
  let : Algebra.FiniteType C B := Algebra.FiniteType.adjoin_of_finite F.finite_toSet
  have incS (z : T) (hz : z ∈ S) : z ∈ B :=
    Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  let bX : B := ⟨t,Algebra.subset_adjoin (Finset.mem_insert_self _ _)⟩
  let w : I → B := fun i => ⟨Z i,Algebra.subset_adjoin (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))))⟩
  have iw (i j : I) : (Z i-Z j)⁻¹ ∈ B := Algebra.subset_adjoin (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))))
  let h := J.comp B.val.toRingHom
  have fc (c : C) : h (algebraMap C B c)=Germ.ofFun (fun _ : C => (RingHom.id C) c) := jc c
  have sp := finiteAlgebraGermSpreads (B:=B) cofinite (RingHom.id C) h fc {bX}
  have good : ∀ᶠ x in (cofinite : Filter C), germValue cofinite (h bX) x=x :=
    Germ.coe_eq.mp ((germValueSpec _ _).trans jt)
  refine ⟨B,inferInstance,incS,bX,w,rfl,fun _ => rfl,?_⟩
  filter_upwards [sp,good] with x hx hxx
  obtain ⟨v,cv,hv⟩ := hx
  refine ⟨v,cv,(hv bX (Finset.mem_singleton_self _)).trans hxx,?_⟩
  intro i j eqv
  by_contra ne
  let z : B := ⟨(Z i-Z j)⁻¹,iw i j⟩
  have inv' : (w i-w j)*z=1 := Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr (hi.ne ne)))
  have mapped := congrArg v inv'
  change v (w i)=v (w j) at eqv
  rw [map_mul,map_sub,map_one,eqv,sub_self,zero_mul] at mapped
  exact zero_ne_one mapped

end GoldbachDesk.Hayes

end

section

/-! Consecutive blocks, rather than an estimate in all extension degrees, isolate the
reciprocal roots. Each application of a shift-minus-scalar uses exactly one column of
the block. The gaps between the blocks are unrestricted. -/
namespace FqMonicThree.TrueL
open Polynomial FqMonicThree.Jet
open scoped BigOperators Classical

private theorem radius_on_starts (start:ℕ→ℕ) (hs:∀k,k≤start k) (w z:ℂ) (hw:w≠0)
    {R C:ℝ} (hR:0<R) (N:ℕ) (h:∀k,N≤k→‖w*z^(start k)‖≤C*R^(start k)) :
    ‖z‖≤R := by
  by_contra! hz
  have ht : 1<‖z‖/R := (one_lt_div hR).mpr hz
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (C/‖w‖) ht
  let k:=max m N
  have hlow:=hm.trans_le (pow_le_pow_right₀ ht.le ((le_max_left m N).trans (hs k)))
  have hup:(‖z‖/R)^(start k)≤C/‖w‖ := by
    apply (le_div_iff₀ (norm_pos_iff.mpr hw)).mpr
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hR (start k))]
    simpa only [norm_mul,norm_pow,mul_comm] using h k (le_max_right m N)
  exact (not_lt_of_ge hup) hlow

/-- Any cofinal sequence of blocks of length only the number of distinct bases
suffices, even for arbitrary complex weights and arbitrarily large gaps. -/
theorem weighted_block_radius (s:Finset ℂ) (a:ℂ) (ha:a∈s) (w:ℂ→ℂ) (hw:w a≠0)
    {R C:ℝ} (hR:0<R) (hC:0≤C) (N:ℕ) (start:ℕ→ℕ) (hs:∀k,k≤start k)
    (h:∀k,N≤k→∀j:ℕ,j<s.card→‖∑z∈s,w z*z^(start k+j)‖≤C*R^(start k+j)) :
    ‖a‖≤R := by
  classical
  induction s using Finset.strongInductionOn generalizing w C with | _ s ih
  by_cases hsing:s={a}
  · subst s
    exact radius_on_starts start hs (w a) a hw hR N (fun k hk=>by
      simpa using h k hk 0 (by simp))
  · obtain ⟨b,hb,hb'⟩ : ∃b∈s,b≠a := by
      by_contra! hl
      exact hsing ((Finset.Nonempty.subset_singleton_iff ⟨a,ha⟩).mp
        (Finset.subset_singleton_iff'.mpr hl))
    let v:=fun z=>w z*(z-b)
    have hv:v a≠0:=mul_ne_zero hw (sub_ne_zero.mpr hb'.symm)
    let Z:=fun n:ℕ=>∑z∈s,w z*z^n
    have hop (n:ℕ):∑z∈s.erase b,v z*z^n=Z (n+1)-b*Z n := by
      have hz:(v b)*b^n=0:=by simp [v]
      have he:=Finset.add_sum_erase s (fun z=>v z*z^n) hb
      rw [hz,zero_add] at he
      rw [he]
      dsimp only [Z]
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro z _
      simp only [v,pow_succ];ring
    apply ih (s.erase b) (Finset.erase_ssubset hb) (Finset.mem_erase.mpr ⟨hb'.symm,ha⟩) v hv
      (C:=(R+‖b‖)*C) (by positivity)
    intro k hk j hj
    have hc:=Finset.card_erase_add_one hb
    have h0:=h k hk j (by omega)
    have h1:=h k hk (j+1) (by omega)
    rw [←Nat.add_assoc] at h1
    rw [hop]
    calc
      _ ≤ ‖Z (start k+j+1)‖+‖b‖*‖Z (start k+j)‖ := by rw [←norm_mul];exact norm_sub_le _ _
      _ ≤ C*R^(start k+j+1)+‖b‖*(C*R^(start k+j)) := add_le_add h1 (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
      _ = _ := by rw [pow_succ];ring

theorem multiset_block_radius (s:Multiset ℂ) (a:ℂ) (ha:a∈s) {R C:ℝ} (hR:0<R) (hC:0≤C)
    (N:ℕ) (start:ℕ→ℕ) (hs:∀k,k≤start k)
    (h:∀k,N≤k→∀j:ℕ,j<s.card→‖(s.map (fun z=>z^(start k+j))).sum‖≤C*R^(start k+j)) :
    ‖a‖≤R := by
  classical
  have hh:(s.count a:ℂ)≠0:=by exact_mod_cast (Multiset.count_pos.mpr ha).ne'
  apply weighted_block_radius s.toFinset a (Multiset.mem_toFinset.mpr ha) (fun z=>(s.count z:ℂ)) hh hR hC N start hs
  intro k hk j hj
  simpa only [Finset.sum_multiset_map_count,nsmul_eq_mul] using h k hk j (hj.trans_le (Multiset.toFinset_card_le s))

private theorem root_sum_bound (s:Multiset ℂ) {R:ℝ} (hb:∀z∈s,‖z‖≤R) (n:ℕ) :
    ‖(s.map (fun z=>z^n)).sum‖≤(s.card:ℝ)*R^n := by
  induction s using Multiset.induction with
  | empty=>simp
  | cons a s ih=>
    have ha:=hb a (Multiset.mem_cons_self _ _)
    have ht:=ih (fun z hz=>hb z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    calc
      _≤‖a^n‖+‖(s.map (fun z=>z^n)).sum‖:=norm_add_le _ _
      _≤R^n+(s.card:ℝ)*R^n:=add_le_add (by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) ha _) ht
      _=_:=by ring

/-- This is the original true mixed Lambda sum, with no interpolation assumption.
Even the fixed constant may depend on the character, as can the block starting time. -/
theorem mixed_sharp_of_blocks {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (g:K[X]) (hg:g.Monic) (ℓ:ℕ) (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (hne:χ≠1)
    (start:ℕ→ℕ) (hs:∀k,k≤start k) (hp:∀k,0<start k) (C:ℝ) (hC:0≤C) (N:ℕ)
    (h:∀k,N≤k→∀j:ℕ,j<g.natDegree+ℓ→‖mixedLambdaAt K g ℓ (start k+j) χ‖≤
      C*(Real.sqrt (Fintype.card K:ℝ))^(start k+j)) :
    ∀m:ℕ,0<m→‖mixedLambdaAt K g ℓ m χ‖≤((g.natDegree+ℓ-1:ℕ):ℝ)*
      Real.sqrt ((Fintype.card K:ℝ)^m) := by
  let R:=Real.sqrt (Fintype.card K:ℝ)
  have hR:0<R := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hcard : (rayRoots g ℓ χ).card≤g.natDegree+ℓ :=
    (card_rayRoots g hg ℓ χ hne).trans (Nat.sub_le _ _)
  have hb (z:ℂ) (hz:z∈rayRoots g ℓ χ) : ‖z‖≤R := by
    apply multiset_block_radius (rayRoots g ℓ χ) z hz hR hC N start hs
    intro k hk j hj
    have hm:0<start k+j := by have:=hp k;omega
    simpa only [mixedLambda_roots g hg ℓ χ hne _ hm,norm_neg] using h k hk j (hj.trans_le hcard)
  intro m hm
  have hsq (j:ℕ):Real.sqrt ((Fintype.card K:ℝ)^j)=R^j := by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  rw [mixedLambda_roots g hg ℓ χ hne m hm,norm_neg,hsq]
  exact (root_sum_bound _ hb m).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_rayRoots g hg ℓ χ hne) (pow_nonneg hR.le m))

end FqMonicThree.TrueL

end

section

namespace GoldbachDesk.Hayes
open Filter Polynomial
variable {F I : Type*} [Field F] [Fintype I]

theorem separatePolynomialFamily (P : I → F[X]) (hp : Function.Injective P) (v : ℕ → F)
    (hv : Function.Injective v) : ∃ n : ℕ, Function.Injective (fun i => (P i).eval (v n)) := by
  classical
  have sep (i j : I) : ∀ᶠ n in (cofinite : Filter ℕ), i ≠ j → (P i).eval (v n) ≠ (P j).eval (v n) := by
    by_cases h : i=j
    · exact Eventually.of_forall fun _ hj => (hj h).elim
    · have hp' := eventually_eval_ne_zero_cofinite (sub_ne_zero.mpr (hp.ne h))
      exact (hv.tendsto_cofinite.eventually hp').mono fun n hn _ => by
        simpa only [eval_sub,sub_ne_zero] using hn
  have allsep : ∀ᶠ n in (cofinite : Filter ℕ), ∀ i j : I, i ≠ j →
      (P i).eval (v n) ≠ (P j).eval (v n) :=
    (Filter.eventually_all).mpr fun i => (Filter.eventually_all).mpr (sep i)
  obtain ⟨n,hn⟩ := allsep.exists
  exact ⟨n,fun i j he => not_not.mp (fun h => hn i j h he)⟩

theorem packTwoPolynomials {F : Type*} [Field F] (n : ℕ) (U V A B : F[X])
    (hU : U.degree < (n : WithBot ℕ)) (hV : V.degree < (n : WithBot ℕ))
    (h : U+X^n*A=V+X^n*B) : U=V ∧ A=B := by
  have dvd : (X:F[X])^n ∣ U-V := ⟨B-A,by linear_combination h⟩
  have ev := modByMonic_eq_of_dvd_sub (monic_X_pow n) dvd
  rw [(modByMonic_eq_self_iff (monic_X_pow n)).mpr (by rw [degree_X_pow]; exact hU),
    (modByMonic_eq_self_iff (monic_X_pow n)).mpr (by rw [degree_X_pow]; exact hV)] at ev
  refine ⟨ev,?_⟩
  rw [ev,add_right_inj] at h
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
universe u
variable {k : Type u} [Field k] [Fintype k]

theorem fullDataFromSource (p e : ℕ) [ExpChar k p] (hc : Fintype.card k=p^e)
    {L : Type*} [Field L] [Algebra (RatFunc k) L] [ExpChar L p]
    (g : k[X]) (hg : g.Monic) (l : ℕ) (U V : L[X])
    (sp : sourceSpec p e (g.map (algebraMap k (RatFunc k))) RatFunc.X l U V)
    [FiniteDimensional (RatFunc k) (sourceField (RatFunc k) U V)] [IsGalois (RatFunc k) (sourceField (RatFunc k) U V)] :
    let E := sourceField (RatFunc k) U V
    let A := (algebraMap (RatFunc k) E).comp (algebraMap k (RatFunc k))
    ∃ (W Z : E[X]) (r : (E ≃ₐ[RatFunc k] E) →* hayesPrincipalGroup g l),
      Function.Bijective r ∧ (∀ y : E, A.IsIntegralElem y → y ∈ A.range) ∧
        arithmeticData p e A g l (algebraMap (RatFunc k) E RatFunc.X) W Z r := by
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
  exact ⟨W,Z,r,⟨inj,sur⟩,reg,data⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField Module
variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L]
    [Algebra k L] [IsScalarTower k E L]

theorem finiteConstantsDisjoint (reg : ∀ y : E, IsIntegral k y → y ∈ (algebraMap k E).range)
    (C : IntermediateField k L) [FiniteDimensional k C] [Algebra.IsSeparable k C] :
    C.LinearDisjoint E := by
  let b := Field.powerBasisOfFiniteOfSeparable k C
  let x := C.val b.gen
  have hx : IsIntegral k x := b.isIntegral_gen.map C.val
  have deg : (minpoly E x).natDegree=b.dim := by
    rw [←constantMinpolyBaseChange reg x hx, natDegree_map]
    change (minpoly k (C.val b.gen)).natDegree=b.dim
    rw [minpoly.algHom_eq C.val C.val.injective, b.natDegree_minpoly]
  have h := linearIndependent_pow (K:=E) x
  rw [deg] at h
  apply IntermediateField.LinearDisjoint.of_basis_left b.basis
  simpa only [Function.comp_def,b.basis_eq_pow,map_pow] using h

theorem allConstantsDisjoint [PerfectField k] (reg : ∀ y : E, IsIntegral k y → y ∈ (algebraMap k E).range)
    (C : IntermediateField k L) [Algebra.IsAlgebraic k C] : C.LinearDisjoint E := by
  change C.toSubalgebra.LinearDisjoint _
  apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left
  intro A _ hA
  let D := Algebra.IsAlgebraic.toIntermediateField A
  let : FiniteDimensional k D := hA
  exact finiteConstantsDisjoint reg D

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter

theorem mapBivariate {C R S : Type*} [CommRing C] [CommRing R] [CommRing S]
    (f : R →+* S) (j : C →+* R) (x y : R) (P : (C[X])[X]) :
    f (bivariateValue j x y P)=bivariateValue (f.comp j) (f x) (f y) P := by
  have h : f.comp (eval₂RingHom j x)=eval₂RingHom (f.comp j) (f x) := RingHom.ext fun Q =>
    hom_eval₂ Q j f x
  change f (P.eval₂ (eval₂RingHom j x) y)=_
  rw [hom_eval₂,h]; rfl

theorem spreadPlaneProjection {C T I : Type*} [Field C] [Field T] [Algebra C T] [Fintype I]
    (J : T →+* curveGerm C) (jc : ∀ c, J (algebraMap C T c)=Germ.ofFun (fun _ : C => c))
    (t : T) (jt : J t=Germ.ofFun (fun x : C => x))
    (Y : I → T) (yi : Function.Injective Y) (S : Finset T)
    (F : (C[X])[X]) (hf : ∀ i, bivariateValue (algebraMap C T) t (Y i) F=0) :
    ∃ B : Subalgebra C T, Algebra.FiniteType C B ∧ (∀ z ∈ S, z ∈ B) ∧
      ∃ (bX : B) (w : I → B), bX.val=t ∧ (∀ i, (w i).val=Y i) ∧
      ∀ᶠ x in (cofinite : Filter C), ∃ v : B →+* C,
        (∀ c, v (algebraMap C B c)=c) ∧ v bX=x ∧ Function.Injective (v ∘ w) ∧
          ∀ i, bivariateValue (RingHom.id C) x (v (w i)) F=0 := by
  obtain ⟨B,ft,inc,bX,w,hx,hw,hs⟩ := separatedSpread J jc t jt Y yi S
  have bzero (i : I) : bivariateValue (algebraMap C B) bX (w i) F=0 := by
    apply Subtype.val_injective
    change B.val.toRingHom (bivariateValue _ _ _ _)=B.val.toRingHom 0
    rw [map_zero,mapBivariate]
    change bivariateValue (algebraMap C T) bX.val (w i).val F=0
    rw [hx,hw,hf]
  refine ⟨B,ft,inc,bX,w,hx,hw,?_⟩
  filter_upwards [hs] with x hv
  obtain ⟨v,cv,vx,inj⟩ := hv
  refine ⟨v,cv,vx,inj,fun i => ?_⟩
  have h := congrArg v (bzero i)
  rw [map_zero,mapBivariate,vx,show v.comp (algebraMap C B)=RingHom.id C from RingHom.ext cv] at h
  exact h

theorem translateVanishes {C T : Type*} [CommRing C] [CommRing T] (a : C →+* T)
    (s : T →+* T) (ha : s.comp a=a) (x y : T) (hx : s x=x) (F : (C[X])[X])
    (h : bivariateValue a x y F=0) : bivariateValue a x (s y) F=0 := by
  have hz := congrArg s h
  rwa [mapBivariate,ha,hx,map_zero] at hz

end GoldbachDesk.Hayes

end

section

/-! The geometric backend can use finitely many fixed twists in fixed base extensions.
For base degree j the only extensions used subsequently have relative degree one modulo
the order of the ray group. The fixed plane models require no uniform degree bound. -/
namespace FqMonicThree.TrueL
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.Jet FqMonicThree.RayApprox
open scoped Classical BigOperators
variable (K:Type*) [Field K] [Fintype K] [DecidableEq K]
variable (p:ℕ) [Fact p.Prime] [CharP K p]

/-- Actual mixed trace at a single specified extension degree. The additive term is exactly
the branch budget, not a factor times the number of ray classes. -/
theorem mixedLambda_at_class_caps (g:K[X]) (hg:g.Monic) (ℓ m:ℕ) (hm:0<m)
    (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (hne:χ≠1) (E:ℝ)
    (hcap:∀b:hayesPrincipalGroup g ℓ,
      (Nat.card (hayesPrincipalGroup g ℓ):ℝ)*(geometricClassCount K p g ℓ m b:ℝ)≤
        (Fintype.card K:ℝ)^m+E) :
    ‖mixedLambdaAt K g ℓ m χ‖≤E+(g.natDegree:ℝ) := by
  classical
  let G:=hayesPrincipalGroup g ℓ
  let : Finite (AdjoinRoot g):=Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  let : Finite (AdjoinRoot (jetModulus K ℓ)):=finiteTruncAt K ℓ
  let : Fintype G:=Fintype.ofFinite _
  let : NeZero m:=⟨hm.ne'⟩
  let L:=FiniteField.Extension K p m
  let : Fintype L:=Fintype.ofFinite L
  let T:=closedClass K (L:=L) g ℓ m
  let e:=geometryRayEquiv K g ℓ
  let w:G→*ℂˣ:=χ.comp e.toMonoidHom
  have hw:w≠1:=by
    intro h
    apply hne;ext x
    have h':=congrArg (fun ξ:G→*ℂˣ=>ξ (e.symm x)) h
    change χ (e (e.symm x))=1 at h'
    rw [e.apply_symm_apply] at h'
    exact congrArg Units.val h'
  have hL:(Fintype.card L:ℝ)=(Fintype.card K:ℝ)^m := by
    exact_mod_cast (show Fintype.card L=(Fintype.card K)^m by
      rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K),←Nat.card_eq_fintype_card,FiniteField.finrank_extension])
  have hsum : geometricMoment K p g ℓ χ m=∑x:L,(T x).elim 0 (fun b=>(w b:ℂ)) := by
    unfold geometricMoment;rw [dite_eq_left hm]
    apply Finset.sum_congr rfl;intro x _
    unfold T closedClass
    by_cases h:IsCoprime g ((minpoly K x)^(m/(minpoly K x).natDegree)) <;> simp [h,w,e]
  rw [←geometricMoment_eq K p g ℓ χ m hm,hsum]
  refine (option_character_from_upper T w hw E ?_).trans (add_le_add le_rfl ?_)
  · intro b
    rw [hL,←Nat.card_eq_fintype_card]
    simpa only [geometricClassCount,dite_eq_left hm,T,L] using hcap b
  · exact_mod_cast bad_closedClass_count K (L:=L) g hg ℓ m

def fixedTwistDegree (j e t:ℕ) : ℕ:=j*(1+e*t)

omit [DecidableEq K] in
private theorem sqrt_card_pow (n:ℕ) : Real.sqrt ((Fintype.card K:ℝ)^n)=(Real.sqrt (Fintype.card K:ℝ))^n := by
  induction n with
  | zero=>simp
  | succ n ih=> rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]

/-- A single fixed twist over each base of degree j, per class, suffices. At relative
degree 1+|G|t its class is unchanged. The constants and starting times may each depend
on g, the jet length, j and the individual class. There is no uniform plane-model input. -/
theorem hasMixedRootBound_of_fixed_twists
    (hgeo:∀g:K[X],g.Monic→∀(ℓ j:ℕ),0<j→j≤g.natDegree+ℓ→∀b:hayesPrincipalGroup g ℓ,
      ∃C:ℝ,∀ᶠ t:ℕ in Filter.atTop,
        let m:=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) t
        (Nat.card (hayesPrincipalGroup g ℓ):ℝ)*(geometricClassCount K p g ℓ m b:ℝ)≤
          (Fintype.card K:ℝ)^m+C*Real.sqrt ((Fintype.card K:ℝ)^m)) :
    HasMixedRootBound K := by
  classical
  intro g hg ℓ m hm χ hne
  let G:=hayesPrincipalGroup g ℓ
  let : Finite (AdjoinRoot g):=Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  let : Finite (AdjoinRoot (jetModulus K ℓ)):=finiteTruncAt K ℓ
  let : Fintype G:=Fintype.ofFinite _
  let h:=g.natDegree+ℓ
  let e:=Nat.card G
  let M:=e*h.factorial
  let n:=fun (k j:ℕ)=>M*k+(j+1)
  have hM:0<M := Nat.mul_pos (Nat.card_pos (α:=G)) (Nat.factorial_pos _)
  have hfamily (i:Fin h × G) : ∃C:ℝ,∀ᶠ k:ℕ in Filter.atTop,
      (e:ℝ)*(geometricClassCount K p g ℓ (n k i.1.val) i.2:ℝ)≤
        (Fintype.card K:ℝ)^(n k i.1.val)+C*Real.sqrt ((Fintype.card K:ℝ)^(n k i.1.val)) := by
    let j:=i.1.val+1
    have hj:0<j:=Nat.succ_pos _
    have hjh:j≤h:=i.1.isLt
    obtain ⟨d,hd⟩:=Nat.dvd_factorial hj hjh
    have hdp:0<d:=by
      by_contra! hz
      have h0:d=0:=by omega
      rw [h0,mul_zero] at hd
      exact (Nat.factorial_ne_zero _) hd
    obtain ⟨C,hC⟩:=hgeo g hg ℓ j hj hjh i.2
    obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp hC
    refine ⟨C,Filter.eventually_atTop.mpr ⟨N,?_⟩⟩
    intro k hk
    have hdk:k≤d*k:=by simpa using Nat.mul_le_mul_right k hdp
    have HH:=hN (d*k) (hk.trans hdk)
    change (e:ℝ)*(geometricClassCount K p g ℓ (fixedTwistDegree j e (d*k)) i.2:ℝ)≤
      (Fintype.card K:ℝ)^(fixedTwistDegree j e (d*k))+C*Real.sqrt ((Fintype.card K:ℝ)^(fixedTwistDegree j e (d*k))) at HH
    have hEq:fixedTwistDegree j e (d*k)=n k i.1.val:=by
      change j*(1+e*(d*k))=e*h.factorial*k+j
      rw [hd];ring
    simpa only [hEq] using HH
  choose c hc using hfamily
  let C:=∑i:Fin h × G,|c i|
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hc' (i:Fin h × G):c i≤C:=(le_abs_self _).trans
    (Finset.single_le_sum (fun i _=>abs_nonneg (c i)) (Finset.mem_univ i))
  have hsim:∀ᶠ k:ℕ in Filter.atTop,∀i:Fin h × G,
      (e:ℝ)*(geometricClassCount K p g ℓ (n k i.1.val) i.2:ℝ)≤
        (Fintype.card K:ℝ)^(n k i.1.val)+c i*Real.sqrt ((Fintype.card K:ℝ)^(n k i.1.val)) :=
    Filter.eventually_all.mpr hc
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp hsim
  let start:=fun k:ℕ=>M*k+1
  have hstart (k:ℕ):k≤start k:=by
    have hk:k≤M*k:=by simpa using Nat.mul_le_mul_right k hM
    dsimp only [start];omega
  apply mixed_sharp_of_blocks g hg ℓ χ hne start hstart (fun _=>Nat.succ_pos _)
    (C+g.natDegree) (by positivity) N _ m hm
  intro k hk j hj
  let i:Fin h:=⟨j,hj⟩
  have hjk:n k j=start k+j:=by dsimp only [n,start];omega
  rw [←hjk]
  let B:=Real.sqrt ((Fintype.card K:ℝ)^(n k j))
  have hp:0<n k j:=by dsimp only [n];omega
  have hcap (b:G) : (e:ℝ)*(geometricClassCount K p g ℓ (n k j) b:ℝ)≤(Fintype.card K:ℝ)^(n k j)+C*B :=
    (hN k hk (i,b)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc' (i,b)) (Real.sqrt_nonneg _)))
  have ub:=mixedLambda_at_class_caps K p g hg ℓ (n k j) hp χ hne (C*B) hcap
  have hB:1≤B := Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α:=K)))
  calc
    _≤C*B+(g.natDegree:ℝ):=ub
    _≤C*B+(g.natDegree:ℝ)*B := add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hB)
    _=(C+g.natDegree)*(Real.sqrt (Fintype.card K:ℝ))^(n k j) := by
      rw [←sqrt_card_pow K];dsimp only [B];ring

end FqMonicThree.TrueL

end

section

namespace GoldbachDesk.Hayes
open IntermediateField Polynomial
open scoped TensorProduct

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L]
    [Algebra k L] [IsScalarTower k E L]

theorem geometricTensorField [PerfectField k]
    (reg : ∀ y : E, IsIntegral k y → y ∈ (algebraMap k E).range)
    (C : IntermediateField k L) [Algebra.IsAlgebraic k C] :
    IsField (C ⊗[k] E) := (allConstantsDisjoint reg C).isField_of_isAlgebraic (Or.inl inferInstance)

theorem geometricTensorEmbed (C : IntermediateField k L) (hf : IsField (C ⊗[k] E)) :
    ∃ j : C ⊗[k] E →ₐ[k] L, Function.Injective j ∧
      ∀ (c : C) (z : E), j (c ⊗ₜ[k] z)=c.val*(algebraMap E L z) := by
  let j := Algebra.TensorProduct.lift C.val (IsScalarTower.toAlgHom k E L) (fun _ _ => Commute.all _ _)
  have inj : Function.Injective j := by
    let : Field (C ⊗[k] E) := hf.toField
    exact j.toRingHom.injective
  exact ⟨j,inj, fun c z => Algebra.TensorProduct.lift_tmul _ _ _ _ _⟩

noncomputable def tensorConjugate {k C E : Type*} [Field k] [Field C] [Field E] [Algebra k C]
    [Algebra k E] (s : E ≃ₐ[k] E) : C ⊗[k] E ≃ₐ[k] C ⊗[k] E :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[k] C) s

theorem tensorConjugateValue {k C E : Type*} [Field k] [Field C] [Field E] [Algebra k C]
    [Algebra k E] (s : E ≃ₐ[k] E) (c : C) (z : E) :
    tensorConjugate s (c ⊗ₜ[k] z)=c ⊗ₜ[k] (s z) := by
  change Algebra.TensorProduct.map (AlgHom.id k C) s.toAlgHom (c ⊗ₜ[k] z)=_
  rw [Algebra.TensorProduct.map_tmul]
  rfl

end GoldbachDesk.Hayes

end

section

/-! One genuine translation over a fixed algebraic closure for each class and base degree.
It identifies all relative degrees equal to one modulo the order of the base group, so
the translated equations do not vary with the extension degree. -/
namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

private theorem iter_add_apply {U:Type*} [Monoid U] (f:U→*U) (m n:ℕ) (x:U) :
    iterEnd f (m+n) x=iterEnd f m (iterEnd f n x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)

private theorem iter_fixed {U:Type*} [Monoid U] (f:U→*U) {v:U} (hv:f v=v) (j:ℕ) :
    iterEnd f j v=v := by
  induction j with
  | zero=>rfl
  | succ j ih=>change iterEnd f j (f v)=v;rw [hv,ih]

/-- The action of the large Frobenius is computed in the actual multiplicative fibre. -/
theorem frob_block_displacement {U:Type*} [Monoid U] (f:U→*U) (x b:U) (j:ℕ)
    (hx:iterEnd f j x=x*b) (hb:f b=b) (n:ℕ) : iterEnd f (j*n) x=x*b^n := by
  induction n with
  | zero=>simp [iterEnd]
  | succ n ih=>
    rw [Nat.mul_succ,iter_add_apply,hx,map_mul,ih,iter_fixed f hb,pow_succ,mul_assoc]

variable {K Ω:Type*} [Field K] [Field Ω] [Fintype K]
variable (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (A:K→+*Ω) (g:K[X]) (ℓ:ℕ)

theorem fixed_translation_persists (a:hayesPrincipalGroup g ℓ) (j:ℕ)
    (t:mixedOver A g ℓ) (hj:iterEnd (mixedFrob p e hc A g ℓ) j t=t*mixedBaseLift A g ℓ a.val) (r:ℕ) :
    iterEnd (mixedFrob p e hc A g ℓ) (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) t=
      t*mixedBaseLift A g ℓ a.val := by
  let F:=mixedFrob p e hc A g ℓ
  let b:=mixedBaseLift A g ℓ a.val
  have hfixed:F b=b:=Prod.ext (baseUnitFixed p e hc A g a.val.1) (baseUnitFixed p e hc A _ a.val.2)
  have hb:b^Nat.card (hayesPrincipalGroup g ℓ)=1 := by
    change (mixedBaseLift A g ℓ a.val)^_=1
    rw [←map_pow,←Subgroup.coe_pow,pow_card_eq_one',Subgroup.coe_one,map_one]
  change iterEnd F (j*(1+Nat.card (hayesPrincipalGroup g ℓ)*r)) t=t*b
  rw [frob_block_displacement F t b j hj hfixed,pow_add,pow_one,pow_mul,hb,one_pow,mul_one]

/-- The translation in this existential is chosen before every subsequent extension r. -/
theorem exists_fixed_translation [IsAlgClosed Ω] (hg:g.Monic) (a:hayesPrincipalGroup g ℓ)
    (j:ℕ) (hj:0<j) : ∃t:mixedOver A g ℓ,mixedOverPrincipal A g ℓ t ∧
      iterEnd (mixedFrob p e hc A g ℓ) j t=t*mixedBaseLift A g ℓ a.val ∧
      ∀r:ℕ,iterEnd (mixedFrob p e hc A g ℓ) (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) t=
        t*mixedBaseLift A g ℓ a.val := by
  obtain ⟨t,ht,hd⟩:=lang_iter_principal p e hc A g ℓ j hg hj (mixedBaseLift A g ℓ a.val)
    (principalLift A g ℓ (a:=a))
  exact ⟨t,ht,hd,fixed_translation_persists p e hc A g ℓ a j t hd⟩

variable [Algebra K Ω] [IsAlgClosed Ω]
variable {L:Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Individual ordinary translated fibres have the exact original class size, including
the fibre at a root of g. No rejection of branch points is hidden in this equality. -/
theorem fixed_rational_fibre_card (i:L→ₐ[K]Ω) (hg:g.Monic) (a:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (t:mixedOver (algebraMap K Ω) g ℓ)
    (ht:mixedOverPrincipal _ g ℓ t) (hd:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) (x:L) :
    let m:=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r
    Nat.card (rationalAt i p e hc g ℓ m t x)=
      if closedClass K g ℓ m x=some a then Nat.card (hayesPrincipalGroup g ℓ) else 0 := by
  classical
  let m:=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r
  have hm:0<m:=Nat.mul_pos hj (Nat.add_pos_left Nat.zero_lt_one _)
  have hmT:=fixed_translation_persists p e hc (algebraMap K Ω) g ℓ a j t hd r
  have E:pointFibreAt i p e hc g ℓ m a x ≃ rationalAt i p e hc g ℓ m t x := by
    unfold pointFibreAt rationalAt
    by_cases h:(g.map (algebraMap K Ω)).eval (i x)≠0
    · rw [dite_eq_left h,dite_eq_left h];exact translationEquiv p e hc _ g ℓ m _ a t ht hmT
    · rw [dite_eq_right h,dite_eq_right h]
  exact (Nat.card_congr E.symm).trans (pointFibre_card_class i p e hc g ℓ m a hg hm hf x)

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Filter Module GoldbachDesk.Hayes FqMonicThree.TrueL FqMonicThree.RayApprox
open scoped BigOperators Classical
universe u v w

structure FixedPlaneRows (Ω:Type*) [Field Ω] where
  E:Type v
  [fieldE:Field E]
  labels:Type w
  [finiteLabels:Fintype labels]
  ψ:Ω[X]→+*E
  z:E
  P:(Ω[X])[X]
  irr:Irreducible P
  zero:P.eval₂ ψ z=0
  J:E→+*curveGerm Ω
  coeff:∀n∈P.support,J (ψ (P.coeff n))=Germ.ofFun (fun x:Ω=>(P.coeff n).eval x)
  σ:labels→E→+*E
  separate:Function.Injective (fun s=>σ s z)
  fix:∀s,∀n∈P.support,σ s (ψ (P.coeff n))=ψ (P.coeff n)
  row:labels→Ω→Ω
  germ:∀s,Germ.ofFun (row s)=J (σ s z)

variable {K:Type u} [Field K] [Fintype K] {Ω:Type*} [Field Ω] [Algebra K Ω]
variable (g:K[X]) (l j:ℕ) (a:hayesPrincipalGroup g l)

def rowsOnClass {Γ:Type*} (U:Γ→Ω→Ω) (bad:Finset Ω) : Prop :=
  ∀ (L:Type) [Field L] [Fintype L] [Algebra K L] [FiniteDimensional K L] (i:L→ₐ[K]Ω) (s:ℕ),
    let m:=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g l)) s
    finrank K L=m → ∀x:L,closedClass K g l m x=some a → i x ∉ bad → ∀t,U t (i x) ∈ Set.range i

structure ClassRowWitness extends FixedPlaneRows.{v,w} Ω where
  labelCard:@Fintype.card labels finiteLabels=Nat.card (hayesPrincipalGroup g l)
  bad:Finset Ω
  inRange:rowsOnClass g l j a row bad

private theorem geoClass_filter (p:ℕ) [Fact p.Prime] [CharP K p] (m:ℕ) [NeZero m]
    [Fintype (FiniteField.Extension K p m)] :
    geometricClassCount K p g l m a=(Finset.univ.filter
      (fun x:FiniteField.Extension K p m=>closedClass K g l m x=some a)).card := by
  classical
  have hm:0<m:=Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [geometricClassCount,dite_eq_left hm]
  let L:=FiniteField.Extension K p m
  have repair (P:L→Prop) (F H:Fintype L) (u v:DecidablePred P) :
    (@Finset.filter L P u (@Finset.univ L F)).card=(@Finset.filter L P v (@Finset.univ L H)).card := by
    rw [Subsingleton.elim F H,Subsingleton.elim u v]
  apply repair

private theorem sqrt_nat_cap (N:ℕ) : (Nat.sqrt N:ℝ)≤Real.sqrt (N:ℝ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast (Nat.sqrt_le' N)

theorem classCount_of_rows [IsAlgClosed Ω] (p:ℕ) [Fact p.Prime] [CharP K p]
    (hj:0<j) (R:ClassRowWitness.{u,v,w} (Ω:=Ω) g l j a) :
    ∃ C:ℝ,∀s:ℕ,
      let m:=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g l)) s
      (Nat.card (hayesPrincipalGroup g l):ℝ)*(geometricClassCount K p g l m a:ℝ)≤
        (Fintype.card K:ℝ)^m+C*Real.sqrt ((Fintype.card K:ℝ)^m) := by
  classical
  let := R.fieldE
  let := R.finiteLabels
  obtain ⟨c,cap⟩:=fixedRowFamilyCapacity.{0} R.ψ R.z R.P R.irr R.zero R.J R.coeff R.σ R.separate R.fix R.row R.germ
  let G:=Nat.card (hayesPrincipalGroup g l)
  refine ⟨(c:ℝ)+(G:ℝ)*R.bad.card,?_⟩
  intro s
  let m:=fixedTwistDegree j G s
  have hm:0<m:=Nat.mul_pos hj (Nat.add_pos_left Nat.zero_lt_one _)
  let :NeZero m:=⟨hm.ne'⟩
  let L:=FiniteField.Extension K p m
  let :Fintype L:=Fintype.ofFinite L
  let i:L→ₐ[K]Ω:=IsAlgClosed.lift
  let :Algebra L Ω:=i.toRingHom.toAlgebra
  let S:Finset L:=Finset.univ.filter (fun x:L=>closedClass K g l m x=some a)
  have fin:finrank K L=m:=FiniteField.finrank_extension K p m
  have hi (x:L) (hx:x∈S) (hb:algebraMap L Ω x∉R.bad) (s':R.labels) :
      R.row s' (algebraMap L Ω x)∈Set.range (algebraMap L Ω) :=
    R.inRange L i s fin x (Finset.mem_filter.mp hx).2 hb s'
  have H:=cap L S R.bad hi
  have hq:Fintype.card L=(Fintype.card K)^m:=by
    rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K),←Nat.card_eq_fintype_card,fin]
  have ha:geometricClassCount K p g l m a=S.card:=geoClass_filter g l a p m
  rw [R.labelCard] at H
  change (G:ℝ)*(geometricClassCount K p g l m a:ℝ)≤_
  rw [ha]
  change (G:ℝ)*(S.card:ℝ)≤(Fintype.card K:ℝ)^m+((c:ℝ)+(G:ℝ)*R.bad.card)*Real.sqrt ((Fintype.card K:ℝ)^m)
  have hQ:(Fintype.card L:ℝ)=(Fintype.card K:ℝ)^m:=by exact_mod_cast hq
  let Q:ℝ:=Fintype.card L
  have hr:1≤Real.sqrt Q:=Real.one_le_sqrt.mpr (by dsimp [Q];exact_mod_cast (show 1≤Fintype.card L from Fintype.card_pos))
  have hsum:(G:ℝ)*(S.card:ℝ)≤Q+(c:ℝ)*(Nat.sqrt (Fintype.card L):ℝ)+(G:ℝ)*R.bad.card:=by dsimp only [Q,G];exact_mod_cast H
  rw [←hQ]
  calc
    _≤Q+(c:ℝ)*Real.sqrt Q+(G:ℝ)*R.bad.card:=hsum.trans (by gcongr;exact sqrt_nat_cap _)
    _≤Q+(c:ℝ)*Real.sqrt Q+((G:ℝ)*R.bad.card)*Real.sqrt Q:=
      by exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg G) (Nat.cast_nonneg R.bad.card)) hr)
    _=_:=by dsimp only [Q];ring

theorem hasMixedRootBound_of_fixed_plane_rows [IsAlgClosed Ω] [DecidableEq K]
    (p:ℕ) [Fact p.Prime] [CharP K p]
    (rows:∀g:K[X],g.Monic→∀l j:ℕ,0<j→j≤g.natDegree+l→∀a:hayesPrincipalGroup g l,
      Nonempty (ClassRowWitness.{u,v,w} (Ω:=Ω) g l j a)) : HasMixedRootBound K := by
  apply hasMixedRootBound_of_fixed_twists K p
  intro g hg l j hj hd a
  obtain ⟨r⟩:=rows g hg l j hj hd a
  obtain ⟨c,h⟩:=classCount_of_rows g l j a p hj r
  exact ⟨c,Filter.Eventually.of_forall h⟩

end FqMonicThree.Twist

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter
open scoped TensorProduct

noncomputable def scalarGerm {C : Type*} [Field C] : C →+* curveGerm C :=
  (ratCurveGerm C).comp RatFunc.C

theorem scalarGermValue {C : Type*} [Field C] (c : C) :
    scalarGerm c=Germ.ofFun (fun _ : C => c) := ratCurveGermC c

theorem jointTensorMaps {k C E R : Type*} [Field k] [Field C] [Field E] [CommRing R]
    [Algebra k C] [Algebra k E] (a0 : C →+* R) (j0 : E →+* R)
    (hc : ∀ z : k, j0 (algebraMap k E z)=a0 (algebraMap k C z)) :
    ∃ σ : C ⊗[k] E →+* R, ∀ (c : C) (y : E), σ (c ⊗ₜ[k] y)=a0 c*j0 y := by
  let : Algebra k R := (a0.comp (algebraMap k C)).toAlgebra
  let a : C →ₐ[k] R := ⟨a0,fun _ => rfl⟩
  let b : E →ₐ[k] R := ⟨j0,hc⟩
  let φ := Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)
  exact ⟨φ.toRingHom,fun c y => Algebra.TensorProduct.lift_tmul a b _ c y⟩

theorem tensorSections {k C E : Type*} [Field k] [Field C] [Field E] [Algebra k C]
    [Algebra k E] (J : E →+* curveGerm C)
    (hc : ∀ z : k, J (algebraMap k E z)=scalarGerm (algebraMap k C z)) :
    ∃ σ : C ⊗[k] E →+* curveGerm C, ∀ (c : C) (y : E),
      σ (c ⊗ₜ[k] y)=scalarGerm c*J y := jointTensorMaps scalarGerm J hc

universe u

theorem actualTensorSections {k C : Type u} [Field k] [Field C] [Algebra k C] [IsAlgClosed C]
    (E : Type*) [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [Algebra.IsSeparable (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E] :
    ∃ σ : C ⊗[k] E →+* curveGerm C,
      (∀ c : C, σ (c ⊗ₜ[k] (1 : E))=Germ.ofFun (fun _ : C => c)) ∧
      σ ((1 : C) ⊗ₜ[k] algebraMap (RatFunc k) E RatFunc.X)=Germ.ofFun (fun x : C => x) := by
  let A := algebraMap k C
  let K := RatFunc k
  obtain ⟨J,hJ⟩ := separableExtensionGerm (E:=E) (ratBaseGerm A)
  have spec (r : K) : J (algebraMap K E r)=ratBaseGerm A r := DFunLike.congr_fun hJ r
  have const (z : k) : J (algebraMap k E z)=scalarGerm (A z) := by
    rw [IsScalarTower.algebraMap_apply k K E,spec,RatFunc.algebraMap_eq_C,scalarGermValue]
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun t : C => RatFunc.eval_C A t))
  obtain ⟨σ,hs⟩ := tensorSections J const
  refine ⟨σ,fun c => ?_,?_⟩
  · rw [hs,map_one,mul_one,scalarGermValue]
  · rw [hs,map_one,one_mul,spec]
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun t : C => RatFunc.eval_X A t))

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k T : Type*} [Field k] [Field T]

noncomputable def residueRepresentative {F : Type*} [Field F] (g : F[X]) (a : AdjoinRoot g) : F[X] :=
  (AdjoinRoot.mk_surjective a).choose %ₘ g

theorem representativeValue {F : Type*} [Field F] (g : F[X]) (a : AdjoinRoot g) :
    AdjoinRoot.mk g (residueRepresentative g a)=a := by
  let p := (AdjoinRoot.mk_surjective a).choose
  exact (AdjoinRoot.mk_eq_mk.mpr (Polynomial.dvd_modByMonic_sub p g)).trans
    (AdjoinRoot.mk_surjective a).choose_spec

theorem representativeDeg {F : Type*} [Field F] (g : F[X]) (hg : g.Monic) (a : AdjoinRoot g) :
    (residueRepresentative g a).degree<g.degree := degree_modByMonic_lt _ hg

theorem remainderTransport (f : T →+* T) (G U D J : T[X]) (hg : G.Monic)
    (fix : G.map f=G) (hj : J.map f=J) (h : G ∣ U.map f-U*D) :
    ((U*J)%ₘG).map f=(U*D*J)%ₘG := by
  rw [Polynomial.map_modByMonic f hg,fix,Polynomial.map_mul,hj]
  apply modByMonic_eq_of_dvd_sub hg
  rw [←sub_mul]
  exact dvd_mul_of_dvd_left h _

theorem equalRemaindersCancel (A : k →+* T) (g : k[X]) (hg : g.Monic) (W J : T[X])
    (uW : IsCoprime (g.map A) W) (uJ : IsCoprime (g.map A) J) (a b : (AdjoinRoot g)ˣ)
    (P Q : k[X]) (hP : AdjoinRoot.mk g P=(a : AdjoinRoot g)) (hQ : AdjoinRoot.mk g Q=(b : AdjoinRoot g))
    (he : (W*P.map A*J)%ₘ(g.map A)=(W*Q.map A*J)%ₘ(g.map A)) : a=b := by
  let G := g.map A
  let v := AdjoinRoot.mk G
  have idm (D : T[X]) : v (D %ₘ G)=v D := AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub D G)
  have h : v (W*P.map A*J)=v (W*Q.map A*J) := (idm _).symm.trans ((congrArg v he).trans (idm _))
  simp only [map_mul] at h
  have ht := ((coprimeIffResidueUnit G J).mp uJ).mul_right_cancel h
  have hc := ((coprimeIffResidueUnit G W).mp uW).mul_left_cancel ht
  apply Units.ext
  apply residueBaseMapInjective A g hg
  rw [←hP,←hQ,residueBaseMapMk,residueBaseMapMk]
  exact hc

end GoldbachDesk.Hayes

end

section

/-! Forward direction for a specialized conjugate row. One need not identify the set
of all specialized rows with the full rational fibre. Every Lang solution at a base
point in the selected class, divided by the single chosen translation, descends. -/
namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [Fintype K] [Fintype L] [FiniteDimensional K L]
variable (i:L→ₐ[K]Ω) (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (ℓ:ℕ)

/-- The input is any solution of the one-step Lang equation, not a rational
translated-fibre subtype, and no assumption on its origin coordinate is needed. -/
theorem target_solution_descends (hg:g.Monic) (a:hayesPrincipalGroup g ℓ) (m:ℕ)
    (hm:0<m) (hf:finrank K L=m) (x:L) (hx:(g.map (algebraMap K Ω)).eval (i x)≠0)
    (hclass:closedClass K g ℓ m x=some a) (t u:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) m t=t*mixedBaseLift _ g ℓ a.val)
    (hu:mixedFrob p e hc _ g ℓ u=u*pointStep _ g ℓ (i x) hx) :
    ∃!v:mixedOver (algebraMap K L) g ℓ,fieldMixed i g ℓ v=u/t := by
  let A:=algebraMap K Ω
  let F:=mixedFrob p e hc A g ℓ
  let b:=pointStep A g ℓ (i x) hx
  have hi:IsIntegral K (i x):=(IsIntegral.of_finite K x).map i
  have hd:(minpoly K (i x)).natDegree∣m:=hf ▸ embedded_divides i x
  have cp:IsCoprime g (pointPolynomial K (i x) m):=(good_coprime_iff g (i x) hi m hm hd).mpr hx
  have hgclass:=embedded_class i g ℓ m x hi
  rw [hgclass,dite_eq_left cp] at hclass
  have ha:=Option.some.inj hclass
  have hnorm:=point_norm_lift p e hc g ℓ (i x) hi m hd hx cp
  rw [ha] at hnorm
  have hiter:iterEnd F m u=u*mixedBaseLift A g ℓ a.val:=
    (iterLang F u b hu m).trans (congrArg (u*·) hnorm)
  have hfix:iterEnd F m (u/t)=u/t:=by
    have hdiv:iterEnd F m (u/t)=iterEnd F m u/iterEnd F m t := by
      simp only [div_eq_mul_inv,map_mul,map_inv]
    rw [hdiv,hiter,ht,mul_div_mul_right_eq_div]
  have hL:Fintype.card L=(Fintype.card K)^m:=by
    rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K),←Nat.card_eq_fintype_card,hf]
  exact (fieldFixedMixed i p e hc g ℓ m hL hg (u/t)).mp hfix

/-- The same scalar t is valid in all extensions used by the sparse spectral gate. -/
theorem fixed_target_solution_descends (hg:g.Monic) (a:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r)
    (x:L) (hx:(g.map (algebraMap K Ω)).eval (i x)≠0)
    (hclass:closedClass K g ℓ (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) x=some a)
    (t u:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (hu:mixedFrob p e hc _ g ℓ u=u*pointStep _ g ℓ (i x) hx) :
    ∃!v:mixedOver (algebraMap K L) g ℓ,fieldMixed i g ℓ v=u/t :=
  target_solution_descends i p e hc g ℓ hg a _ (Nat.mul_pos hj (Nat.add_pos_left Nat.zero_lt_one _))
    hf x hx hclass t u (fixed_translation_persists p e hc _ g ℓ a j t ht r) hu

end FqMonicThree.Twist

end

section

namespace FqMonicThree.Twist
open Polynomial Filter GoldbachDesk.Hayes FqMonicThree.TrueL FqMonicThree.RayApprox
open scoped Classical
universe u v w

variable {K:Type u} [Field K] {Ω:Type*} [Field Ω] [Algebra K Ω]

theorem rows_from_algebraic_relation (g:K[X]) (l j:ℕ) (a:hayesPrincipalGroup g l)
    (E:Type v) [Field E] (Γ:Type w) [Fintype Γ] (card:Fintype.card Γ=Nat.card (hayesPrincipalGroup g l))
    (ψ:Ω[X]→+*E) (z:E) (al:∃R:(Ω[X])[X],R≠0 ∧ R.eval₂ ψ z=0)
    (J:E→+*curveGerm Ω) (onCoeffs:∀U:Ω[X],J (ψ U)=Germ.ofFun (fun x:Ω=>U.eval x))
    (σ:Γ→E→+*E) (sep:Function.Injective (fun r=>σ r z)) (fix:∀r,∀U:Ω[X],σ r (ψ U)=ψ U)
    (rows:Γ→Ω→Ω) (germs:∀r,Germ.ofFun (rows r)=J (σ r z))
    (bad:Finset Ω) (range:rowsOnClass g l j a rows bad) :
    Nonempty (ClassRowWitness.{u,v,w} (Ω:=Ω) g l j a) := by
  obtain ⟨P,hP,hz,_⟩:=choosePlaneOfFixedRelation ψ z al
  exact ⟨{ E:=E, fieldE:=inferInstance, labels:=Γ, finiteLabels:=inferInstance,
           ψ:=ψ, z:=z, P:=P, irr:=hP, zero:=hz, J:=J, coeff:=fun n _=>onCoeffs (P.coeff n),
           σ:=σ, separate:=sep, fix:=fun r n _=>fix r (P.coeff n),
           row:=rows,germ:=germs,labelCard:=card,bad:=bad,inRange:=range }⟩

end FqMonicThree.Twist

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter
variable {Ω T : Type*} [Field Ω] [Field T] [Algebra Ω T]

theorem parameterRowGerms (F : T →+* curveGerm Ω) (x : T)
    (fc : ∀c,F (algebraMap Ω T c)=Germ.ofFun (fun _ : Ω=>c))
    (fx : F x=Germ.ofFun (fun t : Ω=>t)) (U : Ω[X]) :
    F (U.eval₂ (algebraMap Ω T) x)=Germ.ofFun (fun t:Ω=>U.eval t) := by
  let H := Germ.coeRingHom (R:=Ω) (cofinite:Filter Ω)
  let A := Pi.constRingHom Ω Ω
  let X' := (id : Ω→Ω)
  have funs : U.eval₂ A X'=(fun t:Ω=>U.eval t) := by
    funext b
    change Pi.evalRingHom (fun _ : Ω=>Ω) b (U.eval₂ A X')=U.eval b
    rw [Polynomial.hom_eval₂]
    change U.eval₂ (RingHom.id Ω) b=U.eval b
    rw [eval₂_id]
  have h : F.comp (eval₂RingHom (algebraMap Ω T) x)=H.comp (eval₂RingHom A X') := by
    apply Polynomial.ringHom_ext
    · intro c
      change F ((C c).eval₂ _ x)=H ((C c).eval₂ A X')
      rw [eval₂_C,eval₂_C,fc]; rfl
    · change F (X.eval₂ _ x)=H (X.eval₂ A X')
      rw [eval₂_X,eval₂_X,fx]; rfl
  change F ((eval₂RingHom _ x) U)=H _
  rw [←funs]
  exact DFunLike.congr_fun h U

theorem parameterRowFix (s:T→+*T) (x:T) (sc:s.comp (algebraMap Ω T)=algebraMap Ω T)
    (sx:s x=x) (U:Ω[X]) : s (U.eval₂ (algebraMap Ω T) x)=U.eval₂ (algebraMap Ω T) x := by
  rw [Polynomial.hom_eval₂,sc,sx]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField
open scoped TensorProduct
variable {k Ω E : Type*} [Field k] [Field Ω] [Field E] [Algebra k Ω] [Algebra k E]
    [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]

theorem ratParameterPowers {k T : Type*} [Field k] [Field T] (v : RatFunc k →+* T) :
    Function.Injective (fun n : ℕ => (v RatFunc.X)^n) := by
  intro n m h
  change (v RatFunc.X)^n=(v RatFunc.X)^m at h
  rw [←map_pow,←map_pow] at h
  have eq : (X:k[X])^n=X^m := (IsFractionRing.injective k[X] (RatFunc k)) (by
    rw [map_pow,map_pow,RatFunc.algebraMap_X]; exact v.injective h)
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree eq

noncomputable def tensorArithmeticAction (s : E ≃ₐ[RatFunc k] E) :
    Ω ⊗[k] E →+* Ω ⊗[k] E := (tensorConjugate (s.restrictScalars k)).toRingHom

theorem tensorActionE (s : E ≃ₐ[RatFunc k] E) :
    (tensorArithmeticAction (Ω:=Ω) s).comp Algebra.TensorProduct.includeRight.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp s.toRingHom := RingHom.ext fun z =>
    tensorConjugateValue (s.restrictScalars k) (1 : Ω) z

theorem tensorActionC (s : E ≃ₐ[RatFunc k] E) :
    (tensorArithmeticAction (Ω:=Ω) s).comp (algebraMap Ω (Ω ⊗[k] E))=algebraMap Ω (Ω ⊗[k] E) := by
  ext1 c
  change tensorConjugate (s.restrictScalars k) (c ⊗ₜ[k] (1:E))=c ⊗ₜ[k] (1:E)
  rw [tensorConjugateValue,map_one]

theorem tensorActionX (s : E ≃ₐ[RatFunc k] E) :
    tensorArithmeticAction (Ω:=Ω) s ((1:Ω) ⊗ₜ[k] algebraMap (RatFunc k) E RatFunc.X)=
      (1:Ω) ⊗ₜ[k] algebraMap (RatFunc k) E RatFunc.X := by
  rw [show tensorArithmeticAction (Ω:=Ω) s _= _ from tensorConjugateValue (s.restrictScalars k) (1:Ω) _]
  change (1:Ω) ⊗ₜ[k] s (algebraMap (RatFunc k) E RatFunc.X)=_
  rw [s.commutes]

omit [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] in
theorem tensorScalarsCommute :
    (Algebra.TensorProduct.includeRight : E →ₐ[k] Ω ⊗[k] E).toRingHom.comp (algebraMap k E)=
      (algebraMap Ω (Ω ⊗[k] E)).comp (algebraMap k Ω) := by
  ext1 a
  exact (Algebra.TensorProduct.includeRight.commutes a).trans
    (IsScalarTower.algebraMap_apply k Ω (Ω ⊗[k] E) a)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k M : Type*} [Field k] [Field M]

noncomputable def twistLayer (A : k →+* M) (g : k[X]) (W J : M[X]) (a : (AdjoinRoot g)ˣ) : M[X] :=
  (W*(residueRepresentative g (a : AdjoinRoot g)).map A*J)%ₘ(g.map A)

theorem twistLayerInjective (A : k →+* M) (g : k[X]) (hg : g.Monic) (W J : M[X])
    (hw : IsCoprime (g.map A) W) (hj : IsCoprime (g.map A) J) : Function.Injective (twistLayer A g W J) :=
  fun _ _ he => equalRemaindersCancel A g hg W J hw hj _ _ _ _ (representativeValue _ _) (representativeValue _ _) he

noncomputable def twistCode (A : k →+* M) (g : k[X]) (l : ℕ) (W Z J H : M[X])
    (a : hayesPrincipalGroup g l) : M[X] :=
  twistLayer A g W J a.val.1+X^g.natDegree*twistLayer A (jetModulus k l) Z H a.val.2

noncomputable def originCode (A : k →+* M) (g : k[X]) (l : ℕ) (W Z J H : M[X]) : M[X] :=
  ((W*J)%ₘ(g.map A))+X^g.natDegree*((Z*H)%ₘ((jetModulus k l).map A))

theorem twistCodeInjective (A : k →+* M) (g : k[X]) (hg : g.Monic) (l : ℕ) (W Z J H : M[X])
    (hw : IsCoprime (g.map A) W) (hj : IsCoprime (g.map A) J)
    (hz : IsCoprime ((jetModulus k l).map A) Z) (hh : IsCoprime ((jetModulus k l).map A) H) :
    Function.Injective (twistCode A g l W Z J H) := by
  have hd (a : (AdjoinRoot g)ˣ) : (twistLayer A g W J a).degree<(g.natDegree:WithBot ℕ) := by
    calc
      _ < (g.map A).degree := degree_modByMonic_lt _ (hg.map A)
      _ = (g.natDegree : WithBot ℕ) := (Polynomial.degree_map g A).trans (degree_eq_natDegree hg.ne_zero)
  intro a b he
  obtain ⟨eq1,eq2⟩ := packTwoPolynomials _ _ _ _ _ (hd _) (hd _) he
  exact Subtype.ext (Prod.ext (twistLayerInjective A g hg W J hw hj eq1)
    (twistLayerInjective A _ (jetModulusMonic k l) Z H hz hh eq2))

theorem moveTwistLayer (A : k →+* M) (g : k[X]) (hg : g.Monic) (W J : M[X])
    (s : M →+* M) (sA : s.comp A=A) (sJ : J.map s=J) (a : (AdjoinRoot g)ˣ)
    (he : g.map A ∣ W.map s-W*(residueRepresentative g (a : AdjoinRoot g)).map A) :
    ((W*J)%ₘ(g.map A)).map s = twistLayer A g W J a := by
  apply remainderTransport s (g.map A) W _ J (hg.map A) _ sJ he
  rw [Polynomial.map_map,sA]

theorem moveTwistCode (A : k →+* M) (g : k[X]) (hg : g.Monic) (l : ℕ) (W Z J H : M[X])
    (s : M →+* M) (sA : s.comp A=A) (sJ : J.map s=J) (sH : H.map s=H) (a : hayesPrincipalGroup g l)
    (he : g.map A ∣ W.map s-W*(residueRepresentative g (a.val.1 : AdjoinRoot g)).map A)
    (hi : (jetModulus k l).map A ∣ Z.map s-Z*(residueRepresentative (jetModulus k l)
        (a.val.2 : AdjoinRoot (jetModulus k l))).map A) :
    (originCode A g l W Z J H).map s = twistCode A g l W Z J H a := by
  simp only [originCode,twistCode,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    moveTwistLayer A g hg W J s sA sJ _ he, moveTwistLayer A _ (jetModulusMonic k l) Z H s sA sH _ hi]

theorem liftDisplacement {E : Type*} [Field E] (a : k →+* E) (v : E →+* M)
    (s : M →+* M) (d : E →+* E) (cs : s.comp v=v.comp d) (g D : k[X]) (W : E[X])
    (hw : g.map a ∣ W.map d-W*D.map a) :
    g.map (v.comp a) ∣ (W.map v).map s-W.map v*D.map (v.comp a) := by
  have h := Polynomial.map_dvd v hw
  simp only [Polynomial.map_map,Polynomial.map_sub,Polynomial.map_mul] at h ⊢
  rw [cs]; exact h

end GoldbachDesk.Hayes

end

section

/-! Range of the one packed polynomial row used by finite-row capacity. All Lang
solutions are allowed, not just solutions previously proved to be rational. -/
namespace FqMonicThree.Twist
open Polynomial GoldbachDesk.Hayes FqMonicThree.TrueL Module
open scoped BigOperators Classical

variable {K L Ω:Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [Fintype K] [Fintype L] [FiniteDimensional K L]
variable (i:L→ₐ[K]Ω) (p e:ℕ) [ExpChar Ω p] (hc:Fintype.card K=p^e) (g:K[X]) (ℓ:ℕ)

theorem fixed_target_coefficients (hg:g.Monic) (a:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r)
    (x:L) (hx:(g.map (algebraMap K Ω)).eval (i x)≠0)
    (hclass:closedClass K g ℓ (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) x=some a)
    (t u:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (hu:mixedFrob p e hc _ g ℓ u=u*pointStep _ g ℓ (i x) hx)
    (P Q:Ω[X]) (hP:AdjoinRoot.mk _ P=((u/t).1:AdjoinRoot (g.map (algebraMap K Ω))))
    (hQ:AdjoinRoot.mk _ Q=((u/t).2:AdjoinRoot ((jetModulus K ℓ).map (algebraMap K Ω))))
    (dP:P.degree<(g.map (algebraMap K Ω)).degree)
    (dQ:Q.degree<((jetModulus K ℓ).map (algebraMap K Ω)).degree) :
    ∀k:ℕ,P.coeff k∈Set.range i ∧ Q.coeff k∈Set.range i := by
  obtain ⟨v,hv,_⟩:=fixed_target_solution_descends i p e hc g ℓ hg a j r hj hf x hx hclass t u ht hu
  rw [←hv] at hP hQ
  intro k
  exact ⟨reduced_field_coeff i g hg v.1 P hP dP k,
    reduced_field_coeff i _ (jetModulusMonic K ℓ) v.2 Q hQ dQ k⟩

omit [Fintype K] [Fintype L] [FiniteDimensional K L] in
private theorem eval_in_field (P:Ω[X]) (hP:∀n:ℕ,P.coeff n∈Set.range i) (v:L) :
    P.eval (i v)∈Set.range i := by
  classical
  choose c hc using hP
  refine ⟨∑n∈Finset.range (P.natDegree+1),c n*v^n,?_⟩
  rw [map_sum,Polynomial.eval_eq_sum_range]
  simp only [map_mul,map_pow,hc]

/-- The row may use any fixed exponents, even zero. It lands in the specified actual
embedded field for every plain solution of the one-step Lang equation. -/
theorem fixed_projected_row_in_field (hg:g.Monic) (a:hayesPrincipalGroup g ℓ)
    (j r:ℕ) (hj:0<j) (hf:finrank K L=fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r)
    (x:L) (hx:(g.map (algebraMap K Ω)).eval (i x)≠0)
    (hclass:closedClass K g ℓ (fixedTwistDegree j (Nat.card (hayesPrincipalGroup g ℓ)) r) x=some a)
    (t u:mixedOver (algebraMap K Ω) g ℓ)
    (ht:iterEnd (mixedFrob p e hc _ g ℓ) j t=t*mixedBaseLift _ g ℓ a.val)
    (hu:mixedFrob p e hc _ g ℓ u=u*pointStep _ g ℓ (i x) hx)
    (P Q:Ω[X]) (hP:AdjoinRoot.mk _ P=((u/t).1:AdjoinRoot (g.map (algebraMap K Ω))))
    (hQ:AdjoinRoot.mk _ Q=((u/t).2:AdjoinRoot ((jetModulus K ℓ).map (algebraMap K Ω))))
    (dP:P.degree<(g.map (algebraMap K Ω)).degree)
    (dQ:Q.degree<((jetModulus K ℓ).map (algebraMap K Ω)).degree) (D d:ℕ) :
    (P+X^D*Q).eval ((i x)^d)∈Set.range i := by
  let C:=fixed_target_coefficients i p e hc g ℓ hg a j r hj hf x hx hclass t u ht hu P Q hP hQ dP dQ
  obtain ⟨v,hv⟩:=eval_in_field i P (fun n=>(C n).1) (x^d)
  obtain ⟨w,hw⟩:=eval_in_field i Q (fun n=>(C n).2) (x^d)
  refine ⟨v+(x^d)^D*w,?_⟩
  simp only [map_pow] at hv hw
  simp only [map_add,map_mul,map_pow,hv,hw,eval_add,eval_mul,eval_pow,eval_X]

end FqMonicThree.Twist

end

section

namespace FqMonicThree.RayApprox
open Polynomial GoldbachDesk.Hayes FqMonicThree.Twist
open scoped Classical

noncomputable abbrev primeRowAmbient (p:ℕ) [Fact p.Prime] :=
  algebraicClosure (ZMod p) (AlgebraicClosure (RatFunc (ZMod p)))

def primeProjectedRows (p:ℕ) [Fact p.Prime] : Prop :=
  ∀g:(ZMod p)[X],g.Monic→∀l j:ℕ,0<j→j≤g.natDegree+l→∀a:hayesPrincipalGroup g l,
    Nonempty (ClassRowWitness.{0,0,0} (Ω:=primeRowAmbient p) g l j a)

theorem frozen_after_projected_rows (H:∀ (p:ℕ) [Fact p.Prime],p≠2→primeProjectedRows p) :
    ∀(q:ℕ)[Fact q.Prime] (F:Polynomial (ZMod q)),q≠2→F.Monic→2≤F.natDegree→
      ∃g h k:Polynomial (ZMod q),g.Monic ∧ h.Monic ∧ k.Monic ∧
        Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k := by
  apply frozen_after_mixed
  intro p _ hp
  apply mixedRoot_transfer
  let : IsAlgClosed (primeRowAmbient p):=IsAlgClosure.isAlgClosed (ZMod p)
  exact hasMixedRootBound_of_fixed_plane_rows (K:=ZMod p) (Ω:=primeRowAmbient p) p (H p hp)

end FqMonicThree.RayApprox

end

section

namespace GoldbachDesk.Hayes
open Polynomial Filter

noncomputable def packedLayerValue {C R : Type*} [Field C] [CommRing R] (a : C →+* R)
    (G H D I J T : C[X]) (P Q : R[X]) (Xv : R) (d n : ℕ) : R :=
  (((P*D.map a*J.map a)%ₘ(G.map a))+
    X^d*((Q*I.map a*T.map a)%ₘ(H.map a))).eval (Xv^n)

theorem packedLayerMap {C R S : Type*} [Field C] [CommRing R] [CommRing S]
    (a : C →+* R) (v : R →+* S) (G H D I J T : C[X]) (g : G.Monic) (h : H.Monic)
    (P Q : R[X]) (Xv : R) (d n : ℕ) :
    v (packedLayerValue a G H D I J T P Q Xv d n)=
      packedLayerValue (v.comp a) G H D I J T (P.map v) (Q.map v) (v Xv) d n := by
  unfold packedLayerValue
  rw [←Polynomial.eval_map_apply,map_pow]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_modByMonic v (g.map a),Polynomial.map_modByMonic v (h.map a),
    Polynomial.map_mul,Polynomial.map_map]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
variable {k T I : Type*} [Field k] [Field T] [Fintype I]

theorem separatedTwistOrbit (A : k →+* T) (g : k[X]) (hg : g.Monic) (l : ℕ)
    (W Z J H : T[X]) (r : I → hayesPrincipalGroup g l) (ri : Function.Injective r)
    (hw : IsCoprime (g.map A) W) (hj : IsCoprime (g.map A) J)
    (hz : IsCoprime ((jetModulus k l).map A) Z) (hh : IsCoprime ((jetModulus k l).map A) H)
    (s : I → T →+* T) (hs : ∀ i, (originCode A g l W Z J H).map (s i)=twistCode A g l W Z J H (r i))
    (x : T) (xf : ∀ i, s i x=x) (xp : Function.Injective (fun n : ℕ => x^n)) :
    ∃ n : ℕ, let w := (originCode A g l W Z J H).eval (x^n)
      Function.Injective (fun i => s i w) ∧ ∀ i, s i w = (twistCode A g l W Z J H (r i)).eval (x^n) := by
  let v := fun i => twistCode A g l W Z J H (r i)
  have vs := (twistCodeInjective A g hg l W Z J H hw hj hz hh).comp ri
  obtain ⟨n,sep⟩ := separatePolynomialFamily v vs _ xp
  let w := (originCode A g l W Z J H).eval (x^n)
  have eqw (i : I) : s i w=(v i).eval (x^n) := by
    change s i ((originCode A g l W Z J H).eval _) = _
    rw [←Polynomial.eval_map_apply,hs,map_pow,xf]
  exact ⟨n,fun a b ab => sep ((eqw a).symm.trans (ab.trans (eqw b))),eqw⟩

end GoldbachDesk.Hayes

end
