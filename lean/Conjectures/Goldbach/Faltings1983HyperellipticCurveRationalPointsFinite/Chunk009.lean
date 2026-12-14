import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk008

-- FaltActualClassNorthcott
section
open Polynomial
noncomputable section
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c ≠ 0)
def classSupport (γ : ClassGroup (CurveAffineIntegers g c)) : ℚ[X] :=
  ((actualReducedClassEquiv g c hc).symm γ).val.1
def classOrdinate (γ : ClassGroup (CurveAffineIntegers g c)) : ℚ[X] :=
  ((actualReducedClassEquiv g c hc).symm γ).val.2
theorem classSupport_monic (γ : ClassGroup (CurveAffineIntegers g c)) :
    (classSupport g c hc γ).Monic :=
  ((actualReducedClassEquiv g c hc).symm γ).property.1
theorem classSupport_natDegree (γ : ClassGroup (CurveAffineIntegers g c)) :
    (classSupport g c hc γ).natDegree ≤ g :=
  ((actualReducedClassEquiv g c hc).symm γ).property.2.1
theorem finite_classes_of_finite_supports
    (S : Set ℚ[X]) (hS : S.Finite) :
    {γ : ClassGroup (CurveAffineIntegers g c) | classSupport g c hc γ ∈ S}.Finite := by
  let f := classSupport g c hc
  let v := classOrdinate g c hc
  let U : Set (ClassGroup (CurveAffineIntegers g c)) := {γ | f γ ∈ S}
  change U.Finite
  apply Set.Finite.of_finite_fibers f
  · exact hS.subset (by rintro _ ⟨_,h,rfl⟩; exact h)
  · intro p hp
    obtain ⟨γ,hγ,hp'⟩ := hp
    have hm : p.Monic := hp' ▸ classSupport_monic g c hc γ
    have hF : Squarefree (((X : ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree _ c (by omega) hc
    have htwo : IsUnit (2 : ℚ[X]) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℚ) ≠ 0)).map
        (Polynomial.C : ℚ →+* ℚ[X])
    let Sₚ := U ∩ f ⁻¹' ({p} : Set ℚ[X])
    change Sₚ.Finite
    apply Set.Finite.of_finite_image (f := v)
    · refine (fixed_support_reduced_ordinates_finite p (((X : ℚ[X])^(2*g+1)+C c)) hm.ne_zero hF htwo).subset ?_
      rintro _ ⟨δ,hδ,rfl⟩
      have hu : f δ = p := hδ.2
      have hred := ((actualReducedClassEquiv g c hc).symm δ).property
      obtain ⟨_,_,hv,hh⟩ := hred
      change (v δ = 0 ∨ (v δ).natDegree < (f δ).natDegree) at hv
      change f δ ∣ (v δ)^2-(((X : ℚ[X])^(2*g+1)+C c)) at hh
      rw [hu] at hv hh
      exact ⟨hv,by simpa only [neg_sub] using (dvd_neg.mpr hh)⟩
    · intro δ hδ δ' hδ' hv
      have hu : f δ = p := hδ.2
      have hu' : f δ' = p := hδ'.2
      apply (actualReducedClassEquiv g c hc).symm.injective
      exact Subtype.ext (Prod.ext (hu.trans hu'.symm) hv)
theorem finite_classes_of_support_image (T : Set (ClassGroup (CurveAffineIntegers g c)))
    (hT : ((classSupport g c hc) '' T).Finite) : T.Finite :=
  (finite_classes_of_finite_supports g c hc _ hT).subset
    (fun γ hγ => ⟨γ,hγ,rfl⟩)
end DotFaltMumford
end
end

-- FaltActualNonbranchClassCover
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped nonZeroDivisors
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
noncomputable def nonbranchClassSet : Set (Additive (ClassGroup (CurveAffineIntegers g c))) :=
  {γ | IsCoprime (classSupport g c hc γ.toMul) (((X:ℚ[X])^(2*g+1)+C c))}
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_primitive_reduce_ordinate (q v : ℚ[X]) (hq : q.Monic) (hr : q.natDegree≤g)
    (hD : q∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) :
    ∃ p : ActualReducedPairs g c,
      p.val.1=q ∧ actualReducedClass g c hc p=ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q v) := by
  let w := v %ₘ q
  have hSub : q∣w-v := dvd_modByMonic_sub v q
  have hvq : q∣w^2-(((X:ℚ[X])^(2*g+1)+C c)) := by
    have hh := dvd_mul_of_dvd_left hSub (w+v)
    rw [show (w-v)*(w+v) = w^2-v^2 by ring] at hh
    have he := dvd_add hh (dvd_neg.mpr hD)
    rwa [neg_sub,show w^2-v^2+(v^2-(((X:ℚ[X])^(2*g+1)+C c)))=w^2-(((X:ℚ[X])^(2*g+1)+C c)) by ring] at he
  have hw : w=0 ∨ w.natDegree<q.natDegree := by
    by_cases he : q=1
    · left
      simp [w,he]
    · exact Or.inr (natDegree_modByMonic_lt v hq he)
  let p : ActualReducedPairs g c := ⟨(q,w),hq,hr,hw,hvq⟩
  refine ⟨p,rfl,?_⟩
  apply congrArg ClassGroup.mk0
  exact Subtype.ext (primitiveAffineIdeal_congr_ordinate g c q w v hSub)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_nonbranch_class_finite_translate_cover :
    ∃ T : Finset (Additive (ClassGroup (CurveAffineIntegers g c))), (∀ r∈T,r+r=0) ∧
      ∀ γ : (Additive (ClassGroup (CurveAffineIntegers g c))),∃ r∈T,γ-r∈nonbranchClassSet g c hc := by
  classical
  let V := ((normalizedFactors (((X:ℚ[X])^(2*g+1)+C c))).powerset.toFinset).image Multiset.prod
  let B := V.filter fun p => p.Monic ∧ p∣(((X:ℚ[X])^(2*g+1)+C c))
  let T := B.image (fun w => Additive.ofMul (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0)))
  have hn : (((X:ℚ[X])^(2*g+1)+C c))≠0 := (monic_X_pow_add_C _ (by omega : 2*g+1≠0)).ne_zero
  have hFs : Squarefree (((X:ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree _ c (by omega) hc
  refine ⟨T,?_,?_⟩
  · intro γ hγ
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨hwM,hwF⟩ := (Finset.mem_filter.mp hw).2
    have hd := primitiveAffineClass_branch_sq g c hc w 0 hwM.ne_zero hwF (dvd_zero _)
    change (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0))^2=1 at hd
    change Additive.ofMul (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0)*
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0))=Additive.ofMul 1
    rw [←pow_two,hd]
  · intro γ
    let p := (actualReducedClassEquiv g c hc).symm γ.toMul
    obtain ⟨hu,hdeg,hv,hdiv⟩ := p.property
    let u := p.val.1
    let v := p.val.2
    have hdiv' : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2 := by
      change u∣v^2-(((X:ℚ[X])^(2*g+1)+C c)) at hdiv
      simpa only [neg_sub] using (dvd_neg.mpr hdiv)
    obtain ⟨w,q,hw,hq,huq,hwF,hqF,hqd,hqdeg,_,_,hclass⟩ :=
      actual_reduced_branch_split g c hc u v hu hdiv'
    let r : (Additive (ClassGroup (CurveAffineIntegers g c))) := Additive.ofMul (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc w 0))
    let s : (Additive (ClassGroup (CurveAffineIntegers g c))) := Additive.ofMul (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q v))
    have hV : w∈V := by
      have hfac := (dvd_iff_normalizedFactors_le_normalizedFactors hw.ne_zero hn).mp hwF
      exact Finset.mem_image.mpr ⟨normalizedFactors w,
        Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hfac),
        (prod_normalizedFactors_eq hw.ne_zero).trans hw.normalize_eq_self⟩
    have hr : r∈T := Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hV,hw,hwF⟩,rfl⟩
    have he : γ=r+s := by
      have hp := (actualReducedClassEquiv g c hc).apply_symm_apply γ.toMul
      change ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v)=γ.toMul at hp
      exact congrArg Additive.ofMul (hp.symm.trans hclass)
    refine ⟨r,hr,?_⟩
    rw [he,add_sub_cancel_left]
    obtain ⟨z,hz,hClass⟩ := actual_primitive_reduce_ordinate g c hc q v hq (hqdeg.trans hdeg) hqd
    change IsCoprime (classSupport g c hc s.toMul) (((X:ℚ[X])^(2*g+1)+C c))
    have hsz : (actualReducedClassEquiv g c hc).symm s.toMul=z := by
      apply (actualReducedClassEquiv g c hc).injective
      rw [Equiv.apply_symm_apply]
      exact hClass.symm
    rw [classSupport,hsz,hz]
    exact hqF
end DotFaltMumford
end

-- FaltAffinePrimeFrameDichotomy
section
open Polynomial IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
theorem affine_frame_contraction (I : Ideal (CurveAffineIntegers g c)) (w u V : ℚ[X]) (hw : w≠0)
    (hframe : ∀ a b : ℚ[X],((algebraMap ℚ[X] (CurveAffineIntegers g c))) a+((algebraMap ℚ[X] (CurveAffineIntegers g c))) b*(yA (2*g+1) c)∈I ↔
      ∃ r s : ℚ[X],a=w*(r*u+s*V) ∧ b=w*s) :
    I.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c)))=Ideal.span ({w*u} : Set ℚ[X]) := by
  ext P
  rw [Ideal.mem_comap,Ideal.mem_span_singleton]
  have h0 := hframe P 0
  simp only [map_zero,zero_mul,add_zero] at h0
  constructor
  · intro h
    obtain ⟨r,s,ha,hb⟩ := h0.mp h
    have hs : s=0 := (mul_eq_zero.mp hb.symm).resolve_left hw
    exact ⟨r,by rw [ha,hs]; ring⟩
  · rintro ⟨r,hr⟩
    exact h0.mpr ⟨r,0,by rw [hr]; ring,by simp⟩
theorem affine_prime_scalar_or_ordinate (hc : c≠0) (I : Ideal (CurveAffineIntegers g c))
    (hI : I.IsPrime) (hne : I≠⊥) :
    ∃ P : ℚ[X], Prime P ∧ I.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c)))=Ideal.span ({P} : Set ℚ[X]) ∧
      (I=Ideal.span ({((algebraMap ℚ[X] (CurveAffineIntegers g c))) P} : Set (CurveAffineIntegers g c)) ∨
       ∃ V : ℚ[X],P∣(((X:ℚ[X])^(2*g+1)+C c))-V^2 ∧ I=primitiveAffineIdeal g c P V) := by
  let e := quadraticAffineIntegralEquiv g c hc
  have hcoord (z : (CurveAffineIntegers g c)) : ∃ a b : ℚ[X],z=((algebraMap ℚ[X] (CurveAffineIntegers g c))) a+((algebraMap ℚ[X] (CurveAffineIntegers g c))) b*(yA (2*g+1) c) := by
    obtain ⟨q,hq⟩ := e.surjective z
    exact ⟨q.re,q.im,hq.symm.trans (quadraticAffineIntegralEquiv_pair g c hc q.re q.im)⟩
  obtain ⟨w,u,V,hw,hu,hd,hframe⟩ := affine_integral_ideal_primitive_frame g c hc I hne
  let S : Ideal (CurveAffineIntegers g c) := Ideal.span {((algebraMap ℚ[X] (CurveAffineIntegers g c))) w}
  let J := primitiveAffineIdeal g c u V
  have hfact : I=S*J := frame_factor_ideal ((algebraMap ℚ[X] (CurveAffineIntegers g c))) (yA (2*g+1) c) I hcoord w u V hframe
  have hcon := affine_frame_contraction g c I w u V hw hframe
  have hP : Prime (w*u) := (Ideal.span_singleton_prime (mul_ne_zero hw hu)).mp
    (hcon ▸ hI.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c))))
  by_cases hmem : ((algebraMap ℚ[X] (CurveAffineIntegers g c))) w∈I
  · have hIS : I=S := le_antisymm (hfact ▸ Ideal.mul_le_left) ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hwu : w*u∣w := (Ideal.mem_span_singleton).mp (hcon ▸ (show w∈I.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c))) from hmem))
    obtain ⟨t,ht⟩ := hwu
    have heq : u*t=1 := mul_left_cancel₀ hw (by simpa only [mul_assoc,mul_one] using ht.symm)
    have huw : IsUnit u := isUnit_iff_exists_inv.mpr ⟨t,heq⟩
    have hcon' : I.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c)))=Ideal.span ({w} : Set ℚ[X]) := by
      rw [hcon,mul_comm w u,Ideal.span_singleton_mul_left_unit huw]
    exact ⟨w,(Ideal.span_singleton_prime hw).mp (hcon' ▸ hI.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c)))),hcon',Or.inl hIS⟩
  · have hj : J≤I := by
      rcases hI.mul_le.mp (le_of_eq hfact.symm) with hs|hj
      · exact (hmem (hs (Ideal.mem_span_singleton_self _))).elim
      · exact hj
    have hIJ : I=J := le_antisymm (hfact ▸ Ideal.mul_le_right) hj
    have hz : ((algebraMap ℚ[X] (CurveAffineIntegers g c))) V+(yA (2*g+1) c)∈I := hj (Ideal.subset_span (by simp [J,primitiveAffineIdeal]))
    have hz' : ((algebraMap ℚ[X] (CurveAffineIntegers g c))) V+((algebraMap ℚ[X] (CurveAffineIntegers g c))) 1*(yA (2*g+1) c)∈I := by simpa only [map_one,one_mul] using hz
    obtain ⟨_,t,_,ht⟩ := (hframe V 1).mp hz'
    have hwu : IsUnit w := isUnit_iff_exists_inv.mpr ⟨t,ht.symm⟩
    have hcon' : I.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c)))=Ideal.span ({u} : Set ℚ[X]) := by
      rw [hcon,Ideal.span_singleton_mul_left_unit hwu]
    exact ⟨u,(Ideal.span_singleton_prime hu).mp (hcon' ▸ hI.comap ((algebraMap ℚ[X] (CurveAffineIntegers g c)))),hcon',Or.inr ⟨V,hd,hIJ⟩⟩
end DotFaltMumford
end

-- FaltPrincipalNormBranchOrder
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem principal_norm_repeated_root_ordinate_ne
    (A B f V : K[X]) (hN0 : A^2-B^2*f≠0)
    (hsimple : ∀ z : K, f.eval z=0 → f.derivative.eval z≠0)
    (hcoord : ∀ z : K, (A^2-B^2*f).eval z=0 →
        B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z)
    (z : K) [DecidableEq K] (hm : 1 < (A^2-B^2*f).roots.count z) :
    V.eval z≠0 := by
  let N := A^2-B^2*f
  have hr : z∈N.roots := Multiset.count_pos.mp (zero_lt_one.trans hm)
  have hroot : N.eval z=0 := (mem_roots hN0).mp hr
  have hmult : 1<N.rootMultiplicity z := by rwa [←count_roots]
  have hd : N.derivative.eval z=0 := by
    simpa only [IsRoot.def,Function.iterate_one] using
      (isRoot_iterate_derivative_of_lt_rootMultiplicity hmult)
  obtain ⟨hb,hv⟩ := hcoord z hroot
  intro hv0
  have ha : A.eval z=0 := by
    rw [hv,div_eq_zero_iff] at hv0
    exact hv0.resolve_right hb
  have hfp : f.eval z=0 := by
    have hprod : (B.eval z)^2*f.eval z=0 := by
      simpa only [N,eval_sub,eval_mul,eval_pow,ha,zero_pow (by decide : (2:ℕ)≠0),zero_sub,neg_eq_zero] using hroot
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hb)
  have hfd := hsimple z hfp
  have hh : N.derivative.eval z = -((B.eval z)^2*f.derivative.eval z) := by
    simp [N,derivative_sub,derivative_pow,derivative_mul,ha,hfp]
  rw [hh,neg_eq_zero] at hd
  exact hfd ((mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hb))
end DotFaltReciprocity
end

-- FaltInvolutionFiberDivisorDraft
section
open Polynomial
namespace DotFaltInvolution
theorem split_fiber_ideal {R : Type*} [CommRing R] (t z b : R)
    (ht : t ∣ (z - b) * (z + b)) (hb : IsUnit (2 * b)) :
    (Ideal.span {t} ⊔ Ideal.span {z - b}) * (Ideal.span {t} ⊔ Ideal.span {z + b}) =
      Ideal.span {t} := by
  let I : Ideal R := Ideal.span {t} ⊔ Ideal.span {z - b}
  let J : Ideal R := Ideal.span {t} ⊔ Ideal.span {z + b}
  change I * J = Ideal.span {t}
  apply le_antisymm
  · dsimp [I, J]
    simp only [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, sup_le_iff,
      Ideal.span_singleton_le_span_singleton]
    exact ⟨⟨dvd_mul_right _ _, dvd_mul_left _ _⟩, dvd_mul_right _ _, ht⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have htI : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_left) (Ideal.subset_span (by simp))
    have htJ : t ∈ J := (show Ideal.span {t} ≤ J from le_sup_left) (Ideal.subset_span (by simp))
    have hzI : z - b ∈ I := (show Ideal.span {z-b} ≤ I from le_sup_right) (Ideal.subset_span (by simp))
    have hzJ : z + b ∈ J := (show Ideal.span {z+b} ≤ J from le_sup_right) (Ideal.subset_span (by simp))
    have e : t * (2 * b) ∈ I * J := by
      have h := (I * J).sub_mem (Ideal.mul_mem_mul htI hzJ) (Ideal.mul_mem_mul hzI htJ)
      rwa [show t * (z + b) - (z - b) * t = t * (2 * b) by ring] at h
    obtain ⟨u, hu⟩ := hb
    have h := (I * J).mul_mem_left ((u⁻¹ : Rˣ) : R) e
    rwa [← hu, mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at h
theorem affine_fiber_ideal {K : Type*} [Field K] [CharZero K] (P : K[X]) (a b : K)
    (hP : b ^ 2 = P.eval a) (hb : b ≠ 0) :
    let R := DotFaltOverlap.A P
    let t : R := DotFaltOverlap.x P - DotFaltOverlap.k P a
    let z : R := DotFaltOverlap.y P
    let c : R := DotFaltOverlap.k P b
    (Ideal.span {t} ⊔ Ideal.span {z - c}) * (Ideal.span {t} ⊔ Ideal.span {z + c}) =
      Ideal.span {t} := by
  dsimp only
  apply split_fiber_ideal
  · have hrel : (DotFaltOverlap.y P) ^ 2 =
      AdjoinRoot.of (X ^ 2 - C P) P := by
      have hf : AdjoinRoot.mk (X ^ 2 - C P) (X ^ 2 - C P) = 0 := AdjoinRoot.mk_self
      apply sub_eq_zero.mp
      simpa only [DotFaltOverlap.y, AdjoinRoot.root, map_sub, map_pow, AdjoinRoot.mk_C] using hf
    have hd := map_dvd (AdjoinRoot.of (X ^ 2 - C P)) (Polynomial.X_sub_C_dvd_sub_C_eval (p := P) (a := a))
    simp only [map_sub] at hd
    change DotFaltOverlap.x P - DotFaltOverlap.k P a ∣
      AdjoinRoot.of (X ^ 2 - C P) P - DotFaltOverlap.k P (P.eval a) at hd
    rw [← hP, map_pow] at hd
    have e : (DotFaltOverlap.y P - DotFaltOverlap.k P b) *
        (DotFaltOverlap.y P + DotFaltOverlap.k P b) =
        AdjoinRoot.of (X ^ 2 - C P) P - (DotFaltOverlap.k P b) ^ 2 := by
      rw [← hrel]
      ring
    rw [e]
    exact hd
  · have hu : IsUnit ((2 : K) * b) := isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero hb)
    simpa only [map_mul, map_ofNat] using hu.map (DotFaltOverlap.k P)
end DotFaltInvolution
end

-- FaltSimpleBranchFiberIdeal
section
open Polynomial
namespace DotFaltInvolution
theorem branch_fiber_ideal {R : Type*} [CommRing R] (t z s : R)
    (hrel : z^2 = t*s) (hcop : IsCoprime t s) :
    (Ideal.span {t} ⊔ Ideal.span {z})^2 = Ideal.span {t} := by
  rw [pow_two]
  let I : Ideal R := Ideal.span {t} ⊔ Ideal.span {z}
  change I*I = Ideal.span {t}
  apply le_antisymm
  · dsimp [I]
    simp only [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, sup_le_iff,
      Ideal.span_singleton_le_span_singleton]
    exact ⟨⟨dvd_mul_right _ _, dvd_mul_left _ _⟩, dvd_mul_right _ _, ⟨s, by simpa only [pow_two] using hrel⟩⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have ht : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_left) (Ideal.subset_span (by simp))
    have hz : z ∈ I := (show Ideal.span {z} ≤ I from le_sup_right) (Ideal.subset_span (by simp))
    obtain ⟨u,v,huv⟩ := hcop
    have h1 := (I*I).mul_mem_left u (Ideal.mul_mem_mul ht ht)
    have h2 := (I*I).mul_mem_left v (Ideal.mul_mem_mul hz hz)
    have hs := (I*I).add_mem h1 h2
    rw [← pow_two z,hrel,show u*(t*t)+v*(t*s) = t*(u*t+v*s) by ring,huv,mul_one] at hs
    exact hs
theorem affine_branch_fiber_ideal {K : Type*} [Field K] (P : K[X]) (a : K)
    (hPa : P.eval a = 0) (hP' : P.derivative.eval a ≠ 0) :
    let R := DotFaltOverlap.A P
    let t : R := DotFaltOverlap.x P - DotFaltOverlap.k P a
    let z : R := DotFaltOverlap.y P
    (Ideal.span {t} ⊔ Ideal.span {z})^2 = Ideal.span {t} := by
  dsimp only
  obtain ⟨r,hr⟩ := (dvd_iff_isRoot.mpr hPa : X-C a ∣ P)
  have hde : P.derivative.eval a = r.eval a := by
    rw [hr,derivative_mul]
    simp
  have hcop : IsCoprime (X-C a) r :=
    (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
      (fun hd => hP' (hde.trans (dvd_iff_isRoot.mp hd)))
  let i := AdjoinRoot.of (X^2-C P)
  have hrel : (DotFaltOverlap.y P)^2 = i P := by
    have h := (AdjoinRoot.mk_self (f := X^2-C P))
    apply sub_eq_zero.mp
    simpa only [i,DotFaltOverlap.y,AdjoinRoot.root,map_sub,map_pow,AdjoinRoot.mk_C] using h
  have he : i (X-C a) = DotFaltOverlap.x P - DotFaltOverlap.k P a := by
    rw [map_sub]
    rfl
  apply branch_fiber_ideal _ _ (i r)
  · calc
      _ = i P := hrel
      _ = i ((X-C a)*r) := congrArg i hr
      _ = _ := by rw [map_mul,he]
  · exact he ▸ hcop.map i
end DotFaltInvolution
end

-- FaltAffineSplitContent
section
open Polynomial
namespace DotFaltInvolution
theorem split_content_span {K S : Type*} [Field K] [CommRing S]
    (i : K[X] →+* S) (g : K[X]) (hg : g ≠ 0) (hgs : g.Splits) :
    Ideal.span ({i g} : Set S) =
      (g.roots.map (fun a => Ideal.span ({i (X-C a)} : Set S))).prod := by
  classical
  let q : K[X] := (g.roots.map (fun a => X-C a)).prod
  have hq : i g = i (C g.leadingCoeff) * i q :=
    (congrArg i hgs.eq_prod_roots).trans (map_mul i _ _)
  rw [hq,Ideal.span_singleton_mul_left_unit
      ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg))).map i)]
  change Ideal.span ({i ((g.roots.map (fun a => X-C a)).prod)} : Set S) = _
  generalize g.roots = E
  induction E using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | cons a E ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,← Ideal.span_singleton_mul_span_singleton,
      ih,Multiset.map_cons,Multiset.prod_cons]
variable {K : Type*} [Field K] [CharZero K]
noncomputable def contentPointIdeal (P : K[X]) (a b : K) : Ideal (DotFaltOverlap.A P) :=
  Ideal.span {DotFaltOverlap.x P - DotFaltOverlap.k P a} ⊔
    Ideal.span {DotFaltOverlap.y P - DotFaltOverlap.k P b}
theorem affine_split_content_span (P g : K[X]) (hg : g ≠ 0) (hgs : g.Splits)
    (b : K → K) (hb : ∀ a ∈ g.roots, b a ^ 2 = P.eval a)
    (hs : ∀ a ∈ g.roots, P.eval a = 0 → P.derivative.eval a ≠ 0) :
    Ideal.span ({AdjoinRoot.of (X^2-C P) g} : Set (DotFaltOverlap.A P)) =
      (g.roots.map (fun a => contentPointIdeal P a (b a) *
        contentPointIdeal P a (-b a))).prod := by
  rw [split_content_span _ _ hg hgs]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have ht : AdjoinRoot.of (X^2-C P : (K[X])[X]) (X-C a) =
      DotFaltOverlap.x P-DotFaltOverlap.k P a := by
    rw [map_sub]
    rfl
  rw [ht]
  by_cases hz : b a = 0
  · have hPa : P.eval a=0 := by simpa only [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] using (hb a ha).symm
    simpa only [contentPointIdeal, hz, neg_zero, map_zero, sub_zero, pow_two] using
      (affine_branch_fiber_ideal P a hPa (hs a ha hPa)).symm
  · simpa only [contentPointIdeal,map_neg,sub_neg_eq_add] using
      (affine_fiber_ideal P a (b a) (hb a ha) hz).symm
theorem affine_extract_content (P g a b : K[X]) :
    let i := AdjoinRoot.of (X^2-C P : (K[X])[X])
    let y := DotFaltOverlap.y P
    Ideal.span ({i (g*a)+i (g*b)*y} : Set (DotFaltOverlap.A P)) =
      Ideal.span {i g} * Ideal.span {i a+i b*y} := by
  dsimp only
  rw [Ideal.span_singleton_mul_span_singleton, map_mul,map_mul]
  congr 1
  congr 1
  ring
end DotFaltInvolution
end

-- FaltPrimitivePrincipalZeroIdeal
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltMumford
variable {K : Type*} [Field K] [CharZero K]
theorem principal_primitive_ideal_root_factorization
    (A B f : K[X]) (hc : IsCoprime A B)
    (hN : A^2-B^2*f≠0) (hs : (A^2-B^2*f).Splits)
    (hf : ∀ z : K, f.eval z=0 → f.derivative.eval z≠0) :
    let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
    let i := AdjoinRoot.of (X^2-C f : (K[X])[X])
    let N := A^2-B^2*f
    ∃ V : K[X], (∀ z : K, N.eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z)
      ∧ Ideal.span ({i A+i B*Y} : Set _) =
        (N.roots.map (splitMumfordPointIdeal Y V)).prod := by
  classical
  intro Y i N
  obtain ⟨V,hVD,hcoord,heq⟩ := principal_span_norm_compatible_ordinate A B f hc
  refine ⟨V,hcoord,?_⟩
  rw [heq]
  let p : K[X] := (N.roots.map (fun z => X-C z)).prod
  have hp : p ∣ N := by
    have hNs : N.Splits := hs
    exact hNs.eq_prod_roots ▸ (dvd_mul_left p (C N.leadingCoeff))
  have hi : i N = i (C N.leadingCoeff)*i p :=
    (congrArg i hs.eq_prod_roots).trans (map_mul _ _ _)
  have hu : IsUnit (i (C N.leadingCoeff)) :=
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hN))).map i
  have hy : Y^2=algebraMap K[X] (AdjoinRoot (X^2-C f : (K[X])[X])) f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [AdjoinRoot.algebraMap_eq,Y,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  have hspan : Ideal.span ({i N,Y+i V} : Set _) = splitPrimitiveIdeal Y p V := by
    unfold splitPrimitiveIdeal
    change Ideal.span ({i N,Y+i V} : Set _) = Ideal.span ({i p,Y+i V} : Set _)
    rw [Ideal.span_insert,Ideal.span_insert,hi,Ideal.span_singleton_mul_left_unit hu]
  rw [hspan]
  exact splitPrimitiveIdeal_root_multiset_allow_branch Y f V N.roots hy two_ne_zero
    (hp.trans hVD) (fun z hz => principal_norm_repeated_root_ordinate_ne A B f V hN hf hcoord z hz)
end DotFaltReciprocity
end

-- FaltPrincipalDefectSum
section
open scoped BigOperators
namespace DotFaltGraphHomogenize
theorem global_principal_defect_of_local
    {V Q : Type*} [DecidableEq V] (S E : Finset V) (T : Finset Q)
    (coeff : Q → ℝ) (degreeBound : ℝ)
    (localKernel principal : V → Q → ℝ) (scale loss : V → ℝ)
    (hdeg : ∑ q ∈ T, coeff q=0)
    (hdegBound : ∑ q ∈ T, |coeff q|≤degreeBound)
    (hloss : ∀ v, 0≤loss v) (hloss₀ : ∀ v ∉ E, loss v=0)
    (hprincipal : ∀ q ∈ T, ∑ v ∈ S, principal v q=0)
    (hlocal : ∀ v ∈ S, ∀ q ∈ T, |localKernel v q-principal v q-scale v|≤loss v) :
    |∑ q ∈ T, coeff q*(∑ v ∈ S,localKernel v q)|≤
      degreeBound*(∑ v ∈ E,loss v) := by
  classical
  let B := fun v q => localKernel v q-principal v q-scale v
  have hnorm (q : Q) (hq : q ∈ T) :
      (∑ v ∈ S,localKernel v q) = (∑ v ∈ S,B v q)+(∑ v ∈ S,scale v) := by
    simp only [B,Finset.sum_sub_distrib,hprincipal q hq,sub_zero,sub_add_cancel]
  have heq : (∑ q ∈ T, coeff q*(∑ v ∈ S,localKernel v q)) =
      ∑ q ∈ T, coeff q*(∑ v ∈ S,B v q) := by
    calc
      _ = ∑ q ∈ T, coeff q*((∑ v ∈ S,B v q)+(∑ v ∈ S,scale v)) :=
        Finset.sum_congr rfl fun q hq => congrArg (fun u => coeff q*u) (hnorm q hq)
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hdeg,zero_mul,add_zero]
  have hB (q : Q) (hq : q ∈ T) : |∑ v ∈ S,B v q|≤∑ v ∈ S,loss v :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v hv => hlocal v hv q hq))
  have hS : ∑ v ∈ S,loss v ≤ ∑ v ∈ E,loss v := by
    calc
      _ = ∑ v ∈ S∩E,loss v := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro v hv hn
        apply hloss₀
        intro he
        exact hn (Finset.mem_inter.mpr ⟨hv,he⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun v _ _ => hloss v)
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ T, |coeff q| * (∑ v ∈ E,loss v) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB q hq).trans hS) (abs_nonneg _)
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hdegBound (Finset.sum_nonneg fun _ _ => hloss _)
end DotFaltGraphHomogenize
end

-- FaltPrincipalLocalLogDefect
section
namespace DotFaltGraphHomogenize
theorem local_principal_log_defect
    (A D h R P Q U : ℝ) (hA : 0<A) (hD : 0<D) (hh : 0<h) (hR : 0<R)
    (hP : 0<P) (hQ : 0<Q) (hU : 0<U)
    (heq : A*h*R*P = D*U*Q)
    (eR eP eU : ℝ) (hER : |Real.log R|≤eR) (hEP : |Real.log P|≤eP)
    (hEU : |Real.log U|≤eU) :
    |Real.log Q-Real.log h-(Real.log A-Real.log D)|≤eR+eP+eU := by
  have hl := congrArg Real.log heq
  rw [Real.log_mul (by positivity : A*h*R≠0) hP.ne',
    Real.log_mul (by positivity : A*h≠0) hR.ne',Real.log_mul hA.ne' hh.ne',
    Real.log_mul (by positivity : D*U≠0) hQ.ne',Real.log_mul hD.ne' hU.ne'] at hl
  rw [show Real.log Q-Real.log h-(Real.log A-Real.log D) =
      Real.log R+Real.log P-Real.log U by linarith only [hl]]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hER hEP)) hEU)
end DotFaltGraphHomogenize
end

-- FaltPencilProductMeasure
section
namespace DotFaltGraphHomogenize
theorem pencil_product_measure {I P : Type*} [CommMonoid P]
    (μ : P →* ℝ) (s : Multiset I) (test ref : I → P) (δ : I → ℝ)
    (h : ∀ x ∈ s, μ (test x) = δ x * μ (ref x)) :
    μ ((s.map test).prod) = (s.map δ).prod * μ ((s.map ref).prod) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring
theorem pencil_determinant_measure_of_reciprocity {I P : Type*} [CommMonoid P]
    (μ : P →* ℝ) (s : Multiset I) (test ref : I → P) (δ : I → ℝ)
    (h : ∀ x ∈ s, μ (test x) = δ x * μ (ref x))
    (scale dTest dRef : P)
    (heq : scale*dTest*(s.map ref).prod=dRef*(s.map test).prod)
    (href : μ ((s.map ref).prod) ≠ 0) :
    μ scale * μ dTest = μ dRef * (s.map δ).prod := by
  have e := congrArg μ heq
  simp only [map_mul] at e
  rw [pencil_product_measure μ s test ref δ h] at e
  apply mul_right_cancel₀ href
  simpa only [mul_assoc] using e
end DotFaltGraphHomogenize
end

-- FaltGaussMahlerCompare
section
open Polynomial
namespace DotFaltReciprocity
theorem gauss_mahler_comparable (P : ℂ[X]) (d : ℕ) (h : P.natDegree≤d) :
    P.gaussNorm (normRingSeminorm ℂ) 1≤(2:ℝ)^d*P.mahlerMeasure ∧
      P.mahlerMeasure≤((d+1:ℕ):ℝ)*P.gaussNorm (normRingSeminorm ℂ) 1 := by
  let ν := normRingSeminorm ℂ
  constructor
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm ν 1 P
    rw [hi,one_pow,mul_one]
    have hn : ((P.natDegree.choose i:ℕ):ℝ)≤(2:ℝ)^d := by
      exact_mod_cast (Nat.choose_le_choose i h).trans (Nat.choose_le_two_pow d i)
    exact (norm_coeff_le_choose_mul_mahlerMeasure i P).trans
      (mul_le_mul_of_nonneg_right hn (mahlerMeasure_nonneg _))
  · refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_def]
    calc
      _ ≤ ∑ i ∈ Finset.range (d+1), ‖P.coeff i‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((P.le_natDegree_of_mem_supp i hi).trans h))
        · intro i _ _
          exact norm_nonneg _
      _ ≤ ∑ _ ∈ Finset.range (d+1), P.gaussNorm ν 1 := by
        apply Finset.sum_le_sum
        intro i _
        change ν (P.coeff i)≤P.gaussNorm ν 1
        simpa only [one_pow,mul_one] using le_gaussNorm ν P (show (0:ℝ)≤1 by norm_num) i
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ν]
end DotFaltReciprocity
end

-- FaltNormedPencilExtract
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem gauss_const_mul_normed_field (a : K) (r : K[X]) :
    (C a*r).gaussNorm (normRingSeminorm K) 1 =
      ‖a‖*r.gaussNorm (normRingSeminorm K) 1 := by
  let ν := normRingSeminorm K
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm ν 1 (C a*r)
  obtain ⟨j,hj⟩ := exists_eq_gaussNorm ν 1 r
  have hc (n : ℕ) : ν ((C a*r).coeff n)=‖a‖*ν (r.coeff n) := by
    rw [coeff_C_mul]
    change ‖a*r.coeff n‖=‖a‖*‖r.coeff n‖
    exact norm_mul _ _
  apply le_antisymm
  · rw [hi,one_pow,mul_one,hc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_pow,mul_one] using le_gaussNorm ν r (show (0:ℝ)≤1 by norm_num) i)
      (norm_nonneg _)
  · rw [hj,one_pow,mul_one,←hc]
    simpa only [one_pow,mul_one] using le_gaussNorm ν (C a*r) (show (0:ℝ)≤1 by norm_num) j
theorem normed_gauss_norm_extract_test
    (x : K[X]) (r s : (K[X])[X]) (hr : r.Monic) (a : K) (ha : s.eval x=C a) :
    (Algebra.norm (K[X]) (AdjoinRoot.mk ((X-C x)*r) s)).gaussNorm (normRingSeminorm K) 1 =
      ‖a‖*(Algebra.norm (K[X]) (AdjoinRoot.mk r s)).gaussNorm (normRingSeminorm K) 1 := by
  rw [norm_split_monic_test_factor x r s hr,ha,gauss_const_mul_normed_field]
theorem arch_mahler_extract_test
    (x : ℂ[X]) (r s : (ℂ[X])[X]) (hr : r.Monic) (a : ℂ) (ha : s.eval x=C a) :
    (Algebra.norm (ℂ[X]) (AdjoinRoot.mk ((X-C x)*r) s)).mahlerMeasure =
      ‖a‖*(Algebra.norm (ℂ[X]) (AdjoinRoot.mk r s)).mahlerMeasure := by
  rw [norm_split_monic_test_factor x r s hr,ha,mahlerMeasure_mul,mahlerMeasure_const]
theorem log_abs_le_of_pos_bounds (l u x : ℝ) (hl : 0<l) (hlx : l≤x) (hxu : x≤u) :
    |Real.log x|≤max |Real.log l| |Real.log u| := by
  have hx : 0<x := hl.trans_le hlx
  have hlo := Real.log_le_log hl hlx
  have hup := Real.log_le_log hx hxu
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
    hup.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem gauss_linear_eq_max_norm (a b : K) :
    (C a*X+C b).gaussNorm (normRingSeminorm K) 1=max ‖a‖ ‖b‖ := by
  let ν := normRingSeminorm K
  let W : K[X] := C a*X+C b
  have hb : W.coeff 0=b := by simp [W,coeff_C_mul]
  have ha : W.coeff 1=a := by simp [W,coeff_C_mul]
  have h₀ := le_gaussNorm ν W (show (0:ℝ)≤1 by norm_num) 0
  have h₁ := le_gaussNorm ν W (show (0:ℝ)≤1 by norm_num) 1
  rw [hb,one_pow,mul_one] at h₀
  rw [ha,one_pow,mul_one] at h₁
  refine le_antisymm ?_ (max_le h₁ h₀)
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm ν 1 W
  change W.gaussNorm ν 1≤_
  rw [hi,one_pow,mul_one]
  rcases i with _|i
  · rw [hb]; exact le_max_right _ _
  · rcases i with _|i
    · rw [ha]; exact le_max_left _ _
    · have hd : W.natDegree≤1 := by
        change (C a*X+C b : K[X]).natDegree≤1
        exact (natDegree_add_le _ _).trans (max_le
          (by simpa only [pow_one] using natDegree_C_mul_X_pow_le a 1) (by simp))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (show 1 < i+1+1 by omega)),map_zero]
      exact (norm_nonneg _).trans (le_max_left _ _)
end DotFaltReciprocity
end

-- FaltSignedLocalPrincipalDefect
section
namespace DotFaltGraphHomogenize
theorem signed_local_principal_defect
    (A h₁ h₀ D₁ D₀ R₁ R₀ M₁ M₀ Q₁ Q₀ : ℝ)
    (hA : 0<A) (hh₁ : 0<h₁) (hh₀ : 0<h₀)
    (hd₁ : 0<D₁) (hd₀ : 0<D₀) (hr₁ : 0<R₁) (hr₀ : 0<R₀)
    (hm₁ : 0<M₁) (hm₀ : 0<M₀) (hq₁ : 0<Q₁) (hq₀ : 0<Q₀)
    (eq₁ : A*h₁*R₁*M₁=D₁*Q₁) (eq₀ : A*h₀*R₀*M₀=D₀*Q₀)
    (err₁ err₀ : ℝ)
    (he₁ : |Real.log R₁|+|Real.log M₁|+|Real.log D₁|≤err₁)
    (he₀ : |Real.log R₀|+|Real.log M₀|+|Real.log D₀|≤err₀) :
    |Real.log (Q₁/Q₀)-Real.log (h₁/h₀)| ≤ err₁+err₀ := by
  have hi₁ := local_principal_log_defect A 1 h₁ R₁ M₁ Q₁ D₁ hA zero_lt_one
    hh₁ hr₁ hm₁ hq₁ hd₁ (by simpa only [one_mul] using eq₁)
    _ _ _ (le_refl _) (le_refl _) (le_refl _)
  have hi₀ := local_principal_log_defect A 1 h₀ R₀ M₀ Q₀ D₀ hA zero_lt_one
    hh₀ hr₀ hm₀ hq₀ hd₀ (by simpa only [one_mul] using eq₀)
    _ _ _ (le_refl _) (le_refl _) (le_refl _)
  rw [Real.log_div hq₁.ne' hq₀.ne',Real.log_div hh₁.ne' hh₀.ne']
  rw [show Real.log Q₁-Real.log Q₀-(Real.log h₁-Real.log h₀) =
      (Real.log Q₁-Real.log h₁-(Real.log A-Real.log 1))-
      (Real.log Q₀-Real.log h₀-(Real.log A-Real.log 1)) by ring]
  exact (abs_sub _ _).trans (add_le_add (hi₁.trans he₁) (hi₀.trans he₀))
end DotFaltGraphHomogenize
end

-- FaltMultisetPencilLogDefect
section
namespace DotFaltGraphHomogenize
theorem multiset_pencil_log_defect {I : Type*}
    (s : Multiset I) (p q δ : I → ℝ) (E : ℝ)
    (hp : ∀ x ∈ s, 0<p x) (hq : ∀ x ∈ s, 0<q x)
    (hd : ∀ x ∈ s, 0<δ x)
    (herr : ∀ x ∈ s, |Real.log (p x/q x)-Real.log (δ x)|≤E) :
    |Real.log ((s.map p).prod/(s.map q).prod)-Real.log (s.map δ).prod|≤s.card*E := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have h₀ := herr x (by simp)
    have hl := ih (fun y hy => hp y (by simp [hy])) (fun y hy => hq y (by simp [hy]))
      (fun y hy => hd y (by simp [hy])) (fun y hy => herr y (by simp [hy]))
    have hprod (f : I → ℝ) (hf : ∀ y ∈ s,0<f y) : 0<(s.map f).prod := by
      apply Multiset.prod_pos
      intro a ha
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
      exact hf y hy
    have hpp := hprod p (fun y hy => hp y (by simp [hy]))
    have hpq := hprod q (fun y hy => hq y (by simp [hy]))
    have hpd := hprod δ (fun y hy => hd y (by simp [hy]))
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Nat.cast_succ]
    rw [mul_div_mul_comm,Real.log_mul (div_pos (hp x (by simp)) (hq x (by simp))).ne'
      (div_pos hpp hpq).ne',Real.log_mul (hd x (by simp)).ne' hpd.ne']
    have ht := (abs_add_le (Real.log (p x/q x)-Real.log (δ x))
      (Real.log ((s.map p).prod/(s.map q).prod)-Real.log (s.map δ).prod)).trans (add_le_add h₀ hl)
    simpa only [add_comm (s.card:ℝ) 1,add_mul,one_mul,sub_add_sub_comm] using ht
end DotFaltGraphHomogenize
end

-- FaltCappedLocalSectionLog
section
namespace DotFaltGraphHomogenize
theorem capped_section_local_log_comparison {I : Type*}
    (s : Multiset I) (p q δ : I → ℝ)
    (hp : ∀ x ∈ s, 0<p x) (hq : ∀ x ∈ s, 0<q x)
    (hd : ∀ x ∈ s, 0<δ x)
    (E : ℝ) (hE : ∀ x ∈ s, |Real.log (p x/q x)-Real.log (δ x)|≤E)
    (A h R U : ℝ) (ha : 0<A) (hh : 0<h) (hr : 0<R) (hu : 0<U)
    (heq : A*h*R*(s.map q).prod=U*(s.map p).prod) :
    |Real.log (s.map δ).prod-Real.log h-Real.log A| ≤
      (s.card:ℝ)*E+|Real.log R|+|Real.log U| := by
  have hprod (f : I → ℝ) (hf : ∀ y ∈ s,0<f y) : 0<(s.map f).prod := by
    apply Multiset.prod_pos
    intro a ha
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
    exact hf y hy
  have hP := hprod p hp
  have hQ := hprod q hq
  have hl := multiset_pencil_log_defect s p q δ E hp hq hd hE
  rw [Real.log_div hP.ne' hQ.ne'] at hl
  have heLog := congrArg Real.log heq
  rw [Real.log_mul (by positivity : A*h*R≠0) hQ.ne',
    Real.log_mul (by positivity : A*h≠0) hr.ne',
    Real.log_mul ha.ne' hh.ne',Real.log_mul hu.ne' hP.ne'] at heLog
  rw [show Real.log (s.map δ).prod-Real.log h-Real.log A =
      -(Real.log (s.map p).prod-Real.log (s.map q).prod-Real.log (s.map δ).prod)
        +Real.log R-Real.log U by linarith only [heLog]]
  refine (abs_sub _ _).trans ?_
  have h₁ := abs_add_le (-(Real.log (s.map p).prod-Real.log (s.map q).prod-Real.log (s.map δ).prod))
    (Real.log R)
  rw [abs_neg] at h₁
  exact add_le_add (h₁.trans (add_le_add hl le_rfl)) le_rfl
end DotFaltGraphHomogenize
end

-- FaltActualAffinePrincipalParameter
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
theorem affine_principal_parameter_at_closed_point
    (g : ℕ) (hg : 0<g) (c a b : K) (A B : K[X])
    (hBn : B≠0) (hcop : IsCoprime A B)
    (hNn : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hNs : (A^2-B^2*(X^(2*g+1)+C c)).Splits) :
    let F : K[X] := X^(2*g+1)+C c
    let N := A^2-B^2*F
    let q : (K[X])[X] := C (C b)+(X-C (C a))*(X^g+C (X:K[X]))
    let r : (K[X])[X] := X^(g+1)+C (X:K[X])
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let Q := q^2-f
    let R := r^2-f
    let W := A.map C+B.map C*q
    let J := A.map C+B.map C*r
    ∃ V : K[X], (∀ z : K, N.eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z) ∧
      (Algebra.norm (K[X]) (AdjoinRoot.mk Q W))*paramPrincipalProduct N V r =
        (Algebra.norm (K[X]) (AdjoinRoot.mk R J))*paramPrincipalProduct N V q := by
  intro F N q r f Q R W J
  let M := FractionRing K[X]
  let L := AlgebraicClosure M
  let e : K[X] →+* L := (algebraMap M L).comp (algebraMap K[X] M)
  let j : K →+* L := e.comp C
  have he : Function.Injective e := (algebraMap M L).injective.comp
    (IsFractionRing.injective K[X] M)
  have hj : Function.Injective j := j.injective
  have jnz (P : K[X]) (hp : P≠0) : P.map j≠0 :=
    fun hz => hp (Polynomial.map_injective j hj (hz.trans (Polynomial.map_zero j).symm))
  obtain ⟨V,_,hcoord,_⟩ := principal_span_norm_compatible_ordinate A B F hcop
  refine ⟨V,hcoord,?_⟩
  have hFM : F.map j=f.map e := by simp [F,f,j]
  have hNM : N.map j=(A.map j)^2-(B.map j)^2*(f.map e) := by simp [N,hFM]
  have evalj (P : K[X]) (z : K) : (P.map j).eval (j z)=j (P.eval z) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have hcoord' (z : L) (hz : (N.map j).eval z=0) :
      (B.map j).eval z≠0 ∧ (V.map j).eval z=(A.map j).eval z/(B.map j).eval z := by
    have hroot : z∈(N.map j).roots := (mem_roots (jnz N hNn)).mpr hz
    rw [hNs.roots_map j] at hroot
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hroot
    obtain ⟨h₁,h₂⟩ := hcoord w ((mem_roots hNn).mp hw)
    rw [evalj,evalj,evalj,h₂,map_div₀]
    exact ⟨fun hh => h₁ (hj (hh.trans (map_zero j).symm)),rfl⟩
  obtain ⟨hq,hqd,_⟩ := high_pencil_section_ring g hg (C a) (C b) (X:K[X])
  have hr : r.Monic := monic_X_pow_add_C _ (by omega)
  have hrd : r.natDegree=g+1 := natDegree_X_pow_add_C
  have hf : f.Monic := monic_X_pow_add_C _ (by omega)
  have hfd : f.natDegree=2*(g+1)-1 := by dsimp [f]; rw [natDegree_X_pow_add_C]; omega
  have hm (S : (K[X])[X]) (hs : S.Monic) (hd : S.natDegree=g+1) :
      (S^2-f).Monic := by
    have hle : f.natDegree<(S^2).natDegree := by rw [hfd,hs.natDegree_pow,hd]; omega
    exact (leadingCoeff_sub_of_degree_lt (degree_lt_degree hle)).trans (hs.pow 2)
  have hqn : W≠0 := by
    have hq' : q = (C b+(X-C a)*X^g:K[X]).map C+(X-C a:K[X]).map C*C (X:K[X]) := by
      simp only [q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
         Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow]
      ring
    unfold W
    rw [hq']
    exact param_affine_section_ne_zero A B _ _ hBn (monic_X_sub_C a).ne_zero
  have hrn : J≠0 := param_reference_section_ne_zero g A B hBn
  have hWnd : W.map e≠0 := fun hz => hqn (Polynomial.map_injective e he (hz.trans (Polynomial.map_zero e).symm))
  have hJnd : J.map e≠0 := fun hz => hrn (Polynomial.map_injective e he (hz.trans (Polynomial.map_zero e).symm))
  have hEq := principalPencilDetRatio (g+1) (by omega) (A.map j) (B.map j)
    (f.map e) (V.map j) (q.map e) (r.map e) (jnz B hBn)
    (hq.map e).ne_zero (hr.map e).ne_zero
    ((hq.natDegree_map e).trans hqd) ((hr.natDegree_map e).trans hrd)
    (hf.map e) ((hf.natDegree_map e).trans hfd)
    (by simpa [W,Polynomial.map_map,j] using hWnd)
    (by simpa [J,Polynomial.map_map,j] using hJnd)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _) (by rw [←hNM]; exact jnz N hNn)
    (IsAlgClosed.splits _) (by rw [←hNM]; exact hcoord')
  dsimp only at hEq
  rw [←hNM,(hq.map e).leadingCoeff,(hr.map e).leadingCoeff,one_pow,one_mul,one_mul] at hEq
  apply he
  simp only [map_mul,map_param_principal_product e N V _ hNs,
    map_norm_mk_ring e Q W (hm q hq hqd),map_norm_mk_ring e R J (hm r hr hrd)]
  rw [←monic_pencilDet_eq_norm _ _ ((hm q hq hqd).map e),
      ←monic_pencilDet_eq_norm _ _ ((hm r hr hrd).map e)]
  simpa only [Q,R,W,J,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_map,j] using hEq
end DotFaltReciprocity
end

-- FaltActualParamPointFactors
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
noncomputable def referenceFactor (g : ℕ) (x y : K) : K[X] :=
  C (-1)*X+C (y-x^(g+1))
noncomputable def affineTestFactor (g : ℕ) (a b x y : K) : K[X] :=
  C (-(x-a))*X+C (y-b-(x-a)*x^g)
noncomputable def reciprocalTestFactor (g : ℕ) (a b x y : K) : K[X] :=
  C (-(x^g*(1-a*x)))*X+C (y-b*x^(g+1))
theorem reference_principal_point_factors (g : ℕ) (N V : K[X]) :
    paramPrincipalProduct N V (X^(g+1)+C (X:K[X])) =
      (N.roots.map fun x => -referenceFactor g x (-(V.eval x))).prod := by
  unfold paramPrincipalProduct
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp only [referenceFactor,eval_add,eval_pow,eval_X,eval_C,map_pow,map_neg,map_sub,map_one]
  ring
theorem affine_test_principal_point_factors (g : ℕ) (N V : K[X]) (a b : K) :
    paramPrincipalProduct N V (C (C b)+(X-C (C a))*(X^g+C (X:K[X]))) =
      (N.roots.map fun x => -affineTestFactor g a b x (-(V.eval x))).prod := by
  unfold paramPrincipalProduct
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp only [affineTestFactor,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    map_pow,map_neg,map_sub,map_mul,map_add]
  ring
theorem reciprocal_test_principal_point_factors (g : ℕ) (N V : K[X]) (a b : K) :
    paramPrincipalProduct N V (C (C b-C a*X)*X^(g+1)+C (X:K[X])*X^g) =
      (N.roots.map fun x => -reciprocalTestFactor g a b x (-(V.eval x))).prod := by
  unfold paramPrincipalProduct
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp only [reciprocalTestFactor,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    map_pow,map_neg,map_sub,map_mul,map_one,pow_succ]
  ring
theorem norm_root_point_lies_on_curve (N V f : K[X]) (hN : N≠0)
    (hNV : N∣f-V^2) (x : K) (hx : x∈N.roots) :
    (-(V.eval x))^2=f.eval x := by
  obtain ⟨q,hq⟩ := hNV
  have h := congrArg (eval x) hq
  have hx' : N.eval x=0 := (mem_roots hN).mp hx
  simp only [eval_sub,eval_mul,eval_pow,hx',zero_mul,sub_eq_zero] at h
  simpa only [neg_sq] using h.symm
end DotFaltReciprocity
end

-- FaltPadicReciprocalPencilGauss
section
open scoped Padic
namespace DotFaltIncidence
variable {p : ℕ} [Fact (Nat.Prime p)]
private theorem padic_sub_small_keeps_norm_one (a b : ℤ_[p]) (ha : ‖a‖=1) (hb : ‖b‖<1) :
    ‖a-b‖=1 := by
  rw [sub_eq_add_neg,PadicInt.norm_add_eq_max_of_ne]
  · rw [norm_neg,ha,max_eq_left hb.le]
  · rw [norm_neg,ha]; exact hb.ne.symm
theorem reciprocal_pencil_gauss_at_affine_padic
    (g : ℕ) (c a b x y : ℤ_[p]) (hc : ‖c‖=1)
    (ha : ‖a‖<1) (hb : ‖b‖<1) (hy : y^2=x^(2*g+1)+c) :
    max ‖y-b*x^(g+1)‖ ‖x^g*(1-a*x)‖=1 := by
  have hap : ‖a*x‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt ha
  have hunit : ‖1-a*x‖=1 := padic_sub_small_keeps_norm_one 1 _ norm_one hap
  by_cases hx : ‖x‖=1
  · rw [norm_mul,hunit,mul_one,norm_pow,hx,one_pow,max_eq_right (PadicInt.norm_le_one _)]
  · have hx' : ‖x‖<1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hx
    have hxp : ‖x^(2*g+1)‖<1 := by
      rw [pow_succ,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hx'
    have hyy : ‖y‖^2=1 := by
      rw [←norm_pow,hy,PadicInt.norm_add_eq_max_of_ne (by rw [hc]; exact hxp.ne),
        hc,max_eq_right hxp.le]
    have hy1 : ‖y‖=1 := by nlinarith only [hyy,norm_nonneg y]
    have hb' : ‖b*x^(g+1)‖<1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hb
    rw [padic_sub_small_keeps_norm_one y _ hy1 hb',max_eq_left (PadicInt.norm_le_one _)]
end DotFaltIncidence
end

-- FaltBadPrimeMixedPencilGauss
section
open scoped Padic
namespace DotFaltIncidence
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem reciprocal_pencil_gauss_at_affine_bad_padic
    (g : ℕ) (c a b x y : ℤ_[p])
    (ha : ‖a‖<1) (hy : y^2=x^(2*g+1)+c) :
    ‖c‖≤max ‖y-b*x^(g+1)‖ ‖x^g*(1-a*x)‖ ∧
      max ‖y-b*x^(g+1)‖ ‖x^g*(1-a*x)‖≤1 := by
  have hX : 0≤‖x‖ := norm_nonneg x
  have hX₁ : ‖x‖≤1 := PadicInt.norm_le_one x
  have hY : 0≤‖y‖ := norm_nonneg y
  have hY₁ : ‖y‖≤1 := PadicInt.norm_le_one y
  refine ⟨?_,max_le (PadicInt.norm_le_one _) (PadicInt.norm_le_one _)⟩
  have hap : ‖a*x‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hX₁).trans_lt ha
  have hunit : ‖1-a*x‖=1 := by
    rw [sub_eq_add_neg,PadicInt.norm_add_eq_max_of_ne]
    · rw [norm_neg,norm_one,max_eq_left hap.le]
    · rw [norm_neg,norm_one]; exact hap.ne.symm
  by_cases hx : ‖c‖≤‖x‖^(2*g+1)
  · refine (hx.trans ((pow_le_pow_of_le_one hX hX₁ (by omega : g≤2*g+1)).trans_eq ?_)).trans (le_max_right _ _)
    rw [norm_mul,hunit,mul_one,norm_pow]
  · push_neg at hx
    have hxpow : ‖x^(2*g+1)‖<‖c‖ := by rwa [norm_pow]
    have hyy : ‖y‖^2=‖c‖ := by
      rw [←norm_pow,hy,PadicInt.norm_add_eq_max_of_ne hxpow.ne,max_eq_right hxpow.le]
    have hby₂ : ‖b*x^(g+1)‖^2<‖y‖^2 := by
      rw [norm_mul,norm_pow,mul_pow,←pow_mul,hyy]
      refine (mul_le_of_le_one_left (pow_nonneg hX _) (pow_le_one₀ (norm_nonneg b) (PadicInt.norm_le_one b))).trans_lt ?_
      exact (pow_le_pow_of_le_one hX hX₁ (by omega : 2*g+1≤(g+1)*2)).trans_lt hx
    have hby : ‖b*x^(g+1)‖<‖y‖ := by
      by_contra! h
      exact hby₂.not_ge (pow_le_pow_left₀ hY h _)
    have hnorm : ‖y-b*x^(g+1)‖=‖y‖ := by
      rw [sub_eq_add_neg,PadicInt.norm_add_eq_max_of_ne]
      · rw [norm_neg,max_eq_left hby.le]
      · rw [norm_neg]; exact hby.ne.symm
    apply le_trans _ (le_max_left _ _)
    rw [hnorm,←hyy,pow_two]
    exact mul_le_of_le_one_right hY hY₁
end DotFaltIncidence
end

-- FaltNonarchPencilExtension
section
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem norm_add_eq_right_of_nonarch_lt
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖) (a b : K) (h : ‖a‖<‖b‖) :
    ‖a+b‖=‖b‖ := by
  apply le_antisymm ((hna a b).trans_eq (max_eq_right h.le))
  by_contra! hh
  have hb := hna (a+b) (-a)
  rw [show (a+b)+(-a)=b by ring,norm_neg] at hb
  exact (not_le_of_gt (max_lt hh h)) hb
theorem affine_pencil_gauss_nonarch_extension
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (x y a b : K) (hx : ‖x‖≤1) :
    max ‖y-b-(x-a)*x^g‖ ‖x-a‖=max ‖y-b‖ ‖x-a‖ := by
  let d := x-a
  let z := y-b
  change max ‖z-d*x^g‖ ‖d‖=max ‖z‖ ‖d‖
  have hd : ‖d*x^g‖≤‖d‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have h₁ : ‖z-d*x^g‖≤max ‖z‖ ‖d‖ := by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (by rw [norm_neg]; exact max_le_max le_rfl hd)
  have h₂ : ‖z‖≤max ‖z-d*x^g‖ ‖d‖ := by
    calc
      ‖z‖ = ‖(z-d*x^g)+d*x^g‖ := congrArg norm (sub_add_cancel _ _).symm
      _ ≤ _ := (hna _ _).trans (max_le_max le_rfl hd)
  exact le_antisymm (max_le h₁ (le_max_right _ _)) (max_le h₂ (le_max_right _ _))
theorem reciprocal_pencil_mixed_nonarch_extension
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (c a b x y : K) (ha : ‖a‖<1) (hb : ‖b‖≤1) (hx : ‖x‖≤1) (hc : ‖c‖≤1)
    (hy : y^2=x^(2*g+1)+c) :
    ‖c‖≤max ‖y-b*x^(g+1)‖ ‖x^g*(1-a*x)‖ ∧
      max ‖y-b*x^(g+1)‖ ‖x^g*(1-a*x)‖≤1 := by
  have hx₀ := norm_nonneg x
  have hY := norm_nonneg y
  have hY₁ : ‖y‖≤1 := by
    have h : ‖y‖^2≤1 := by
      rw [←norm_pow,hy]
      exact (hna _ _).trans (max_le (by rw [norm_pow]; exact pow_le_one₀ hx₀ hx) hc)
    nlinarith only [h,hY]
  have hap : ‖a*x‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt ha
  have hunit : ‖1-a*x‖=1 := by
    rw [sub_eq_add_neg,add_comm]
    have h := norm_add_eq_right_of_nonarch_lt hna (-(a*x)) 1 (by simpa only [norm_neg,norm_one] using hap)
    simpa only [norm_one] using h
  have hYb : ‖b*x^(g+1)‖≤1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg hx₀ _) hb).trans (pow_le_one₀ hx₀ hx)
  have hRight : ‖x^g*(1-a*x)‖=‖x‖^g := by rw [norm_mul,hunit,mul_one,norm_pow]
  refine ⟨?_,max_le ?_ (hRight.le.trans (pow_le_one₀ hx₀ hx))⟩
  · by_cases hcX : ‖c‖≤‖x‖^(2*g+1)
    · rw [hRight]
      exact (hcX.trans (pow_le_pow_of_le_one hx₀ hx (by omega))).trans (le_max_right _ _)
    · have hxpow : ‖x^(2*g+1)‖<‖c‖ := by rw [norm_pow]; exact lt_of_not_ge hcX
      have hyy : ‖y‖^2=‖c‖ := by rw [←norm_pow,hy,norm_add_eq_right_of_nonarch_lt hna _ _ hxpow]
      have hby₂ : ‖b*x^(g+1)‖^2<‖y‖^2 := by
        rw [norm_mul,norm_pow,mul_pow,←pow_mul,hyy]
        refine (mul_le_of_le_one_left (pow_nonneg hx₀ _) (pow_le_one₀ (norm_nonneg _) hb)).trans_lt ?_
        exact (pow_le_pow_of_le_one hx₀ hx (by omega : 2*g+1≤(g+1)*2)).trans_lt (lt_of_not_ge hcX)
      have hby : ‖b*x^(g+1)‖<‖y‖ := by
        by_contra! h
        exact hby₂.not_ge (pow_le_pow_left₀ hY h _)
      have hnorm : ‖y-b*x^(g+1)‖=‖y‖ := by
        rw [sub_eq_add_neg,add_comm]
        exact norm_add_eq_right_of_nonarch_lt hna _ _ (by rwa [norm_neg])
      apply le_trans _ (le_max_left _ _)
      rw [hnorm,←hyy,pow_two]
      exact mul_le_of_le_one_right hY hY₁
  · rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hY₁ (by simpa only [norm_neg] using hYb))
end DotFaltIncidence
end

-- FaltArchPencilComparison
section
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem normed_scalar_shear_compare (a b c : K) (R : ℝ)
    (hR : 0≤R) (hc : ‖c‖≤R) :
    max ‖a-b*c‖ ‖b‖≤(1+R)*max ‖a‖ ‖b‖ ∧
      max ‖a‖ ‖b‖≤(1+R)*max ‖a-b*c‖ ‖b‖ := by
  let M := max ‖a‖ ‖b‖
  let N := max ‖a-b*c‖ ‖b‖
  have hM : 0≤M := (norm_nonneg _).trans (le_max_left _ _)
  have hN : 0≤N := (norm_nonneg _).trans (le_max_left _ _)
  constructor
  · apply max_le
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h := add_le_add (le_max_left ‖a‖ ‖b‖)
        (mul_le_mul (le_max_right ‖a‖ ‖b‖) hc (norm_nonneg _) hM)
      exact h.trans_eq (by ring)
    · exact (le_max_right ‖a‖ ‖b‖).trans (le_mul_of_one_le_left hM (by linarith))
  · apply max_le
    · have h := norm_add_le (a-b*c) (b*c)
      rw [sub_add_cancel,norm_mul] at h
      refine h.trans ((add_le_add (le_max_left ‖a-b*c‖ ‖b‖)
        (mul_le_mul (le_max_right ‖a-b*c‖ ‖b‖) hc (norm_nonneg _) hN)).trans_eq ?_)
      ring
    · exact (le_max_right ‖a-b*c‖ ‖b‖).trans (le_mul_of_one_le_left hN (by linarith))
theorem bounded_normed_pow_difference (x z : K) (R : ℝ) (hR : 1≤R)
    (hx : ‖x‖≤R) (hz : ‖z‖≤R) (n : ℕ) :
    ‖z^n-x^n‖≤(n:ℝ)*R^n*‖z-x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hR₀ : 0≤R := zero_le_one.trans hR
    rw [show z^(n+1)-x^(n+1)=z*(z^n-x^n)+(z-x)*x^n by simp only [pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    have ha := mul_le_mul hz ih (norm_nonneg _) hR₀
    have hxpow := pow_le_pow_left₀ (norm_nonneg _) hx n
    have hb := mul_le_mul_of_nonneg_left hxpow (norm_nonneg (z-x))
    refine (add_le_add ha hb).trans ?_
    rw [Nat.cast_succ,pow_succ]
    have hh := mul_le_mul_of_nonneg_right hR
      (mul_nonneg (pow_nonneg hR₀ n) (norm_nonneg (z-x)))
    nlinarith only [hh]
theorem normed_wedge_le_of_difference {ι : Type*}
    (X Y : ι → K) (M D : ℝ) (hX : ∀ i,‖X i‖≤M) (hD : ∀ i,‖Y i-X i‖≤D)
    (i j : ι) : ‖X i*Y j-X j*Y i‖≤2*M*D := by
  rw [show X i*Y j-X j*Y i=X i*(Y j-X j)-X j*(Y i-X i) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hi := mul_le_mul (hX i) (hD j) (norm_nonneg _) ((norm_nonneg _).trans (hX i))
  have hj := mul_le_mul (hX j) (hD i) (norm_nonneg _) ((norm_nonneg _).trans (hX j))
  exact (add_le_add hi hj).trans_eq (by ring)
end DotFaltIncidence
end

-- FaltReferenceFactorGauss
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem affine_reference_factor_gauss
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (x y : K) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    (C (-1) * X + C (y-x^(g+1))).gaussNorm (normRingSeminorm K) 1 = 1 := by
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm, norm_neg, norm_one, max_eq_left]
  rw [sub_eq_add_neg]
  exact (hna _ _).trans (max_le hy (by rw [norm_neg,norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx))
theorem reciprocal_reference_factor_gauss
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (u v : K) (hu : ‖u‖<1) (hv : ‖v‖<1) :
    (C (-u^(g+1)) * X + C (v-1)).gaussNorm (normRingSeminorm K) 1 = 1 := by
  have hh : ‖v-1‖ = 1 := by
    rw [sub_eq_add_neg, norm_add_eq_right_of_nonarch_lt hna]
    · rw [norm_neg,norm_one]
    · rwa [norm_neg,norm_one]
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm,hh]
  have hp : ‖-u^(g+1)‖≤1 := by
    rw [norm_neg,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hu.le
  exact max_eq_right hp
theorem reciprocal_reference_ordinate_lt_one
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (u v c : K) (hu : ‖u‖<1) (hc : ‖c‖≤1)
    (h : v^2=u+c*u^(2*g+2)) :
    ‖v‖<1 := by
  have hup : ‖u‖^(2*g+2) < 1 := pow_lt_one₀ (norm_nonneg _) hu (by omega)
  have hcp : ‖c*u^(2*g+2)‖<1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hc).trans_lt hup
  have hv : ‖v‖^2<1 := by
    rw [←norm_pow,h]
    exact (hna _ _).trans_lt (max_lt hu hcp)
  by_contra! hn
  nlinarith only [hv,hn,mul_nonneg (sub_nonneg.mpr hn) (norm_nonneg v)]
end DotFaltIncidence
end
