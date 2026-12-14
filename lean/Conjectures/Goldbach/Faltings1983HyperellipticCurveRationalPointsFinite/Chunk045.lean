import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk044

-- FaltPolynomialLegendreConic
section
open Polynomial
namespace DotFaltMumford
theorem polynomial_legendre_from_small_congruences
    {K : Type*} [Field K] (f u v w r s t : K[X]) (e : K)
    (hf : f ≠ 0) (hu : u ≠ 0) (hodd : Odd f.natDegree)
    (hcop : IsCoprime u f)
    (hv : u ∣ f-v^2) (hw : f ∣ C e*u-w^2)
    (hr₁ : u ∣ r-v*s) (hr₂ : f ∣ r-w*t)
    (hdegree₁ : 2*r.natDegree < f.natDegree+u.natDegree)
    (hdegree₂ : f.natDegree+2*s.natDegree < f.natDegree+u.natDegree)
    (hdegree₃ : u.natDegree+2*t.natDegree < f.natDegree+u.natDegree)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    t ≠ 0 ∧ principalNorm f r s = C e*u*t^2 := by
  let P := r^2-f*s^2-C e*u*t^2
  have hPu : u ∣ P := by
    have heq : P = (r-v*s)*(r+v*s) - (f-v^2)*s^2 - u*(C e*t^2) := by
      dsimp [P]
      ring
    rw [heq]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hr₁ _) (dvd_mul_of_dvd_left hv _)) (dvd_mul_right ..)
  have hPf : f ∣ P := by
    have heq : P = (r-w*t)*(r+w*t) - (C e*u-w^2)*t^2 - f*s^2 := by
      dsimp [P]
      ring
    rw [heq]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hr₂ _) (dvd_mul_of_dvd_left hw _)) (dvd_mul_right ..)
  have hdiv : u*f ∣ P := hcop.mul_dvd hPu hPf
  have hdegree : P.natDegree < f.natDegree+u.natDegree := by
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · apply (natDegree_sub_le _ _).trans_lt
      apply max_lt
      · simpa only [natDegree_pow] using hdegree₁
      · exact natDegree_mul_le.trans_lt (by simpa only [natDegree_pow] using hdegree₂)
    · exact natDegree_mul_le.trans_lt (by
        have hconstant : (C e*u).natDegree ≤ u.natDegree := by
          exact natDegree_mul_le.trans (by simp)
        rw [natDegree_pow]
        omega)
  have hzero : P = 0 := by
    by_contra hp
    have hlarge := natDegree_le_of_dvd hdiv hp
    rw [natDegree_mul hu hf] at hlarge
    omega
  have hnorm : principalNorm f r s = C e*u*t^2 := by
    exact sub_eq_zero.mp hzero
  refine ⟨?_,hnorm⟩
  intro ht
  have heq : r^2 = f*s^2 := by
    apply sub_eq_zero.mp
    simpa only [principalNorm, ht, zero_pow (by decide : 2 ≠ 0), mul_zero] using hnorm
  by_cases hs : s = 0
  · have hr : r = 0 := by
      by_contra hR
      exact (pow_ne_zero 2 hR) (by simpa only [hs,zero_pow (by decide : 2 ≠ 0),mul_zero] using heq)
    exact hne.elim (fun h => h hr) (fun h => h.elim (fun j => j hs) (fun j => j ht))
  · have hh := congrArg natDegree heq
    rw [natDegree_pow,natDegree_mul hf (pow_ne_zero _ hs),natDegree_pow] at hh
    obtain ⟨k,hk⟩ := hodd
    omega
end DotFaltMumford
end

-- FaltSignedClassLegendreNorm
section
open Polynomial
namespace DotFaltMumford
noncomputable section
variable {K : Type*} [Field K]
theorem signedClass_one_has_polynomial_sqrt (f u : K[X]) (hcop : IsCoprime u f)
    (h : signedClass f u hcop = 1) :
    ∃ w : K[X], f ∣ C ((-1 : K)^u.natDegree)*u-w^2 := by
  let U := (signedEval_isUnit_of_coprime f u hcop).unit
  have hq : (QuotientGroup.mk' (powMonoidHom (α := (AdjoinRoot f)ˣ) 2).range) U = 1 := h
  obtain ⟨V,hV⟩ := (QuotientGroup.eq_one_iff _).mp hq
  obtain ⟨w,hw⟩ := (AdjoinRoot.mk_surjective (g := f)) (V : AdjoinRoot f)
  have hV' : (V : AdjoinRoot f)^2 = signedEval f u := by
    have hp : V^2 = U := hV
    have hh := congrArg (fun x : (AdjoinRoot f)ˣ => (x : AdjoinRoot f)) hp
    simpa only [Units.val_pow_eq_pow_val,U,IsUnit.unit_spec] using hh
  refine ⟨w,AdjoinRoot.mk_eq_zero.mp ?_⟩
  simp only [map_sub,map_mul,map_pow,hw,hV',map_neg,map_one,signedEval,sub_self]
private theorem natDegree_lt_of_degree_lt_pos (p : K[X]) (n : ℕ) (hn : 0 < n)
    (h : p.degree < (n : WithBot ℕ)) : p.natDegree < n := by
  by_cases hp : p = 0
  · simpa [hp] using hn
  · rwa [degree_eq_natDegree hp, Nat.cast_lt] at h
theorem signedClass_one_has_actual_norm (f u v : K[X]) (hf : f.Monic)
    (hu : u.Monic) (ho : Odd f.natDegree) (hm : 0 < u.natDegree)
    (hc : IsCoprime u f) (hv : u ∣ f-v^2)
    (hs : signedClass f u hc = 1) :
    ∃ (p : QuadraticAlgebra K[X] f 0) (t : K[X]), p ≠ 0 ∧ t ≠ 0 ∧
      Algebra.norm K[X] p = C ((-1 : K)^u.natDegree)*u*t^2 := by
  obtain ⟨w,hw⟩ := signedClass_one_has_polynomial_sqrt f u hc hs
  obtain ⟨r,s,t,hr,hS,ht,hne,h1,h2⟩ := DotFaltPolynomialLegendre.exists_legendre_tuple u f v w hu hf ho
  have hdf : 0 < f.natDegree := by obtain ⟨k,hk⟩ := ho; omega
  have d₁ := natDegree_lt_of_degree_lt_pos r _ (by omega) hr
  have d₂ := natDegree_lt_of_degree_lt_pos s _ (by omega) hS
  have d₃ := natDegree_lt_of_degree_lt_pos t _ (by omega) ht
  have hnon : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 := by tauto
  obtain ⟨ht0,hn⟩ := polynomial_legendre_from_small_congruences f u v w r s t
    ((-1 : K)^u.natDegree) hf.ne_zero hu.ne_zero ho hc hv hw h1 h2
    (by omega) (by omega) (by omega) hnon
  refine ⟨⟨r,s⟩,t,?_,ht0,?_⟩
  · intro hp
    have he : r = 0 ∧ s = 0 := QuadraticAlgebra.ext_iff.mp hp
    have hR : C ((-1 : K)^u.natDegree)*u*t^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hu.ne_zero)
        (pow_ne_zero _ ht0)
    apply hR
    rw [← hn, principalNorm, he.1, he.2]
    simp
  · exact (DotFaltAffineNormGap.norm_eq_explicit f (⟨r,s⟩ : QuadraticAlgebra K[X] f 0)).trans hn
end
end DotFaltMumford
end

-- FaltPrincipalPrimitiveNorm
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance principalNormAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem principal_reduced_pairs_primitive_norm (hc : c ≠ 0)
    (p : CurveReducedPairs g c) (hp : p ≠ 0) :
    ∃ w u v : ℚ[X], w ≠ 0 ∧ u ≠ 0 ∧ u ∣ ((X^(2*g+1)+C c)-v^2) ∧
      Ideal.span {quadraticAffineIntegralEquiv g c hc p} =
        Ideal.span {algebraMap ℚ[X] (CurveAffineIntegers g c) w} *
        primitiveAffineIdeal g c u v ∧
      (w^2*u ∣ Algebra.norm ℚ[X] p) ∧ (Algebra.norm ℚ[X] p ∣ w^2*u) ∧
      ∃ hJ : primitiveAffineIdeal g c u v ∈ (Ideal (CurveAffineIntegers g c))⁰,
        ClassGroup.mk0 ⟨primitiveAffineIdeal g c u v,hJ⟩ = 1 := by
  let e := quadraticAffineIntegralEquiv g c hc
  let A := CurveAffineIntegers g c
  let i := algebraMap ℚ[X] A
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  let I : Ideal A := Ideal.span {e p}
  have hp' : e p ≠ 0 := fun h => hp (e.injective (h.trans (map_zero e).symm))
  have hI : I ≠ ⊥ := by
    intro h
    have hh : e p ∈ I := Ideal.subset_span (Set.mem_singleton _)
    exact hp' (Ideal.mem_bot.mp (h ▸ hh))
  have he (a b : ℚ[X]) : e ⟨a,b⟩ = i a+i b*y := quadraticAffineIntegralEquiv_pair g c hc a b
  have hi : Function.Injective i := by
    intro a b h
    apply congrArg QuadraticAlgebra.re (e.injective (show e ⟨a,0⟩=e ⟨b,0⟩ from ?_))
    simpa only [he,map_zero,zero_mul,add_zero] using h
  have hcoord (z : A) : ∃ a b : ℚ[X], z=i a+i b*y := by
    obtain ⟨q,hq⟩ := e.surjective z
    exact ⟨q.re,q.im,hq.symm.trans (he q.re q.im)⟩
  obtain ⟨w,u,v,hw,hu,hd,hframe⟩ := affine_integral_ideal_primitive_frame g c hc I hI
  let J := primitiveAffineIdeal g c u v
  have heq : I = Ideal.span {i w} * J := frame_factor_ideal i y I hcoord w u v hframe
  have htop : primitiveAffineIdeal g c 1 0 = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hh : i (1:ℚ[X]) ∈ primitiveAffineIdeal g c 1 0 :=
      Ideal.subset_span (Set.mem_insert _ _)
    simpa only [map_one] using hh
  have hfac : Ideal.span {i w} * J =
      Ideal.span {e p} * primitiveAffineIdeal g c 1 0 := by
    rw [htop,← Ideal.one_eq_top,mul_one]
    exact heq.symm
  have hnorm := actual_scaled_primitive_norm_dvd_dvd g c hc u 1 v 0 w hd
    (one_dvd _) p hfac
  simp only [mul_one] at hnorm
  have hu' : i u ≠ 0 := fun h => hu (hi (h.trans (map_zero i).symm))
  have hw' : i w ≠ 0 := fun h => hw (hi (h.trans (map_zero i).symm))
  have hJ0 : J ≠ 0 := by
    intro hz
    have hm : i u ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    rw [hz] at hm
    exact hu' (Ideal.mem_bot.mp hm)
  let hJ : J ∈ (Ideal A)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hJ0
  let hI' : I ∈ (Ideal A)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI
  have hclass : ClassGroup.mk0 ⟨J,hJ⟩ = ClassGroup.mk0 ⟨I,hI'⟩ := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨i w,1,hw',one_ne_zero,?_⟩
    simpa only [Ideal.span_singleton_one, ← Ideal.one_eq_top,one_mul] using heq.symm
  have hclassI : ClassGroup.mk0 ⟨I,hI'⟩ = 1 := by
    apply (ClassGroup.mk0_eq_one_iff hI').mpr
    change (Ideal.span {e p}).IsPrincipal
    infer_instance
  exact ⟨w,u,v,hw,hu,hd,heq,hnorm.1,hnorm.2,hJ,hclass.trans hclassI⟩
end
end DotFaltMumford
end

-- FaltActualWeakMWKernel
section
open Polynomial DotFaltSquareClasses DotFaltMumfordFactorParity
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem actualSignedClass_kernel_is_square (hc : c ≠ 0) (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c)))
    (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic) (γ : ClassGroup (CurveAffineIntegers g c))
    (hγ : actualSignedClassHom g c hc hfm hf γ = 1) :
    γ ∈ (powMonoidHom (α := ClassGroup (CurveAffineIntegers g c)) 2).range := by
  let R := monicMovingRepresentative g c hc γ (((X : ℚ[X])^(2*g+1)+C c)) hfm.ne_zero
  change signedClass (((X : ℚ[X])^(2*g+1)+C c)) R.u R.cop = 1 at hγ
  by_cases hz : R.u.natDegree = 0
  · have hu : R.u = 1 := R.monic.natDegree_eq_zero.mp hz
    have he : γ = 1 := by
      rw [← R.class_eq,hu]
      exact actualSupportClass_one g c hc R.v
    rw [he]
    exact Subgroup.one_mem _
  have hm : 0 < R.u.natDegree := by omega
  have ho : Odd ((((X : ℚ[X])^(2*g+1)+C c))).natDegree := by rw [natDegree_X_pow_add_C]; exact Fact.out
  obtain ⟨p,t,hp,ht,hn⟩ := signedClass_one_has_actual_norm (((X : ℚ[X])^(2*g+1)+C c)) R.u R.v hfm R.monic ho hm R.cop R.div hγ
  obtain ⟨w,U₀,V,hw,hU₀,hV₀,_,hL,hR,hJ,hJcl⟩ := principal_reduced_pairs_primitive_norm g c hc p hp
  let U := normalize U₀
  have hdu : U ∣ U₀ := normalize_dvd_iff.mpr dvd_rfl
  have hdu' : U₀ ∣ U := dvd_normalize_iff.mpr dvd_rfl
  have hUm : U.Monic := monic_normalize hU₀
  have hV : U ∣ (((X : ℚ[X])^(2*g+1)+C c))-V^2 := hdu.trans hV₀
  have hcU : actualSupportClass g c hc V U = 1 :=
    (primitiveAffineClass_normalize g c hc U₀ V).trans hJcl
  have hAssoc : Associated (w^2*U) (C ((-1 : ℚ)^R.u.natDegree)*R.u*t^2) := by
    rw [← hn]
    exact associated_of_dvd_dvd ((mul_dvd_mul_left _ hdu).trans hL)
      (hR.trans (mul_dvd_mul_left _ hdu'))
  have hs : (-1 : ℚ)^R.u.natDegree ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hUF := coprime_of_associated_square_and_mod hf hUm.ne_zero hV R.cop hw R.monic.ne_zero ht hs hAssoc
  have hpar := polynomial_parityFactors_eq hw hUm.ne_zero hs R.monic.ne_zero ht hAssoc
  have hq := actualSupportClass_eq_mod_squares_of_factorParity g c hc R.u U R.v V
    R.monic hUm R.div hV R.cop hUF hf hpar.symm
  rw [hcU] at hq
  apply (QuotientGroup.eq_one_iff _).mp
  rw [← R.class_eq]
  exact hq.trans (QuotientGroup.mk_one _)
private theorem squareQuot_exp_two {G : Type*} [CommGroup G] (z : SqQuot G) : z^2=1 := by
  refine QuotientGroup.induction_on z ?_
  intro v
  change ((v : G) : SqQuot G)^2=1
  rw [← QuotientGroup.mk_pow]
  exact class_eq_one_pow_two v
private theorem square_range_le_ker {G H : Type*} [CommGroup G] [Group H]
    (δ : G →* H) (h : ∀ z : H, z^2=1) :
    (powMonoidHom (α := G) 2).range ≤ δ.ker := by
  intro a ha
  obtain ⟨x,hx⟩ := ha
  have hx' : x^2=a := hx
  apply MonoidHom.mem_ker.mpr
  exact (congrArg δ hx'.symm).trans ((map_pow δ x 2).trans (h (δ x)))
theorem actualSignedClass_ker_eq_squares (hc : c ≠ 0) (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c)))
    (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic) :
    (actualSignedClassHom g c hc hfm hf).ker =
      (powMonoidHom (α := ClassGroup (CurveAffineIntegers g c)) 2).range :=
  le_antisymm
    (fun γ hγ => actualSignedClass_kernel_is_square g c hc hf hfm γ (MonoidHom.mem_ker.mp hγ))
    (square_range_le_ker (actualSignedClassHom g c hc hfm hf)
      (fun z : UnitSquareClass (((X : ℚ[X])^(2*g+1)+C c)) => squareQuot_exp_two z))
end
end DotFaltMumford
end

-- FaltWeakMWFromEtaleParity
section
open Polynomial DotFaltSquareClasses DotFaltEtale
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem finite_class_group_mod_squares_of_parity (hc : c ≠ 0)
    (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic) [Fact ((((X : ℚ[X])^(2*g+1)+C c)) ≠ 0)]
    (S : ∀ i : Factor (((X : ℚ[X])^(2*g+1)+C c)), Set (IsDedekindDomain.HeightOneSpectrum (FactorIntegers i)))
    (hS : ∀ i, (S i).Finite)
    (hp : ∀ (γ : ClassGroup (CurveAffineIntegers g c)) (i : Factor (((X : ℚ[X])^(2*g+1)+C c))) w, w ∉ S i →
      parity (FactorIntegers i) w (arithmeticSquareclassCoord hfm hf i
        (actualSignedClassHom g c hc hfm hf γ)) = 1) :
    Finite (SqQuot (ClassGroup (CurveAffineIntegers g c))) := by
  let δ := actualSignedClassHom g c hc hfm hf
  have hr : (Set.range δ).Finite := by
    apply (finite_etale_parity_classes hfm hf S hS).subset
    rintro _ ⟨γ,rfl⟩
    exact hp γ
  haveI : Finite δ.range := hr.to_subtype
  have he := QuotientGroup.quotientKerEquivRange δ
  haveI : Finite ((ClassGroup (CurveAffineIntegers g c)) ⧸ δ.ker) :=
    Finite.of_injective he he.injective
  unfold SqQuot
  rw [← actualSignedClass_ker_eq_squares g c hc hf hfm]
  infer_instance
end
end DotFaltMumford
end

-- FaltActualWeakMordellWeil
section
open Polynomial DotFaltEtale DotFaltSquareClasses DotFaltPointwiseDescent IsDedekindDomain
open scoped NumberField nonZeroDivisors Classical
namespace DotFaltMumford
noncomputable section
theorem factorFractionEquiv_preserves_order {f : ℚ[X]} [Fact (f ≠ 0)] (i : Factor f)
    (P : HeightOneSpectrum (FactorIntegers i)) (x : FactorField i) :
    fieldOrder P (factorFractionEquiv i x) = ambientFieldOrder P x := by
  by_cases hx : x = 0
  · simp only [hx,map_zero,fieldOrder_zero,ambientFieldOrder_zero]
  let A := FactorIntegers i
  let K := FactorField i
  obtain ⟨a,b,hb,hq⟩ := IsFractionRing.div_surjective A x
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by intro e; exact hx (by rw [← hq,e,map_zero,zero_div])
  have he (a : A) : factorFractionEquiv i (algebraMap A K a) =
      algebraMap A (FactorFraction i) a :=
    (IsLocalization.algEquiv A⁰ K (FactorFraction i)).commutes a
  rw [← hq,map_div₀,he,he,fieldOrder_integral_ratio_eq_exponent_sub P a b ha hb₀,
    ambientFieldOrder_integral_ratio P a b ha hb₀]
theorem finite_actual_affine_class_group_mod_squares (g : ℕ) [Fact (Odd (2*g+1))]
    (c : ℤ) (hc : c ≠ 0) :
    Finite (SqQuot (ClassGroup (CurveAffineIntegers g (c:ℚ)))) := by
  let d := 2*g+1
  let f := descentPolynomial d c
  have hd : 0 < d := by dsimp [d]; omega
  have ho : Odd d := Fact.out
  have hcr : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hm : f.Monic := DotFaltPolynomial.affine_monic d (c:ℚ) hd
  have hf : Squarefree f := DotFaltPolynomial.affine_squarefree d (c:ℚ) hd hcr
  letI : Fact (f ≠ 0) := ⟨hm.ne_zero⟩
  let S (i : Factor f) : Set (HeightOneSpectrum (FactorIntegers i)) :=
    {P | (d:FactorIntegers i)*(c:FactorIntegers i) ∈ P.asIdeal}
  apply finite_class_group_mod_squares_of_parity g (c:ℚ) hcr hf hm S
    (fun i => finite_bad_places (FactorField i) d c hd hc)
  intro γ i P hP
  let M := monicMovingRepresentative g (c:ℚ) hcr γ f hm.ne_zero
  change parity (FactorIntegers i) P
    (arithmeticSquareclassCoord hm hf i (signedClass f M.u M.cop)) = 1
  apply signedClass_coord_parity_of_support_even
  rw [factorFractionEquiv_preserves_order]
  let K := FactorField i
  let α := integerRoot d c (AdjoinRoot.root i.val) hd (descentRoot_pow d c _ (factor_spec hm.ne_zero i).2.2)
  have hα : (α : K)^d+(c:K)=0 := by
    have hr := descentRoot_pow d c i.val (factor_spec hm.ne_zero i).2.2
    change (AdjoinRoot.root i.val)^d+(c:K)=0
    rw [hr,neg_add_cancel]
  let u := M.u.map (algebraMap ℚ K)
  let v := M.v.map (algebraMap ℚ K)
  have hu : u.Monic := M.monic.map _
  have hc' : u ∣ (X^d+C (c:K))-v^2 := by
    have h := (map_dvd (Polynomial.mapRingHom (algebraMap ℚ K)) M.div)
    change u ∣ (f-M.v^2).map (algebraMap ℚ K) at h
    have hfmap : f.map (algebraMap ℚ K) = X^d+C (c:K) := by
      change (X^d+C (c:ℚ)).map (algebraMap ℚ K) = _
      rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
      exact congrArg (fun z : K => (X:K[X])^d + C z) (map_intCast (algebraMap ℚ K) c)
    rw [Polynomial.map_sub,Polynomial.map_pow,hfmap] at h
    exact h
  have hEval : u.eval (α : K) = AdjoinRoot.mk i.val M.u := by
    change (M.u.map (algebraMap ℚ K)).eval (AdjoinRoot.root i.val) = _
    rw [Polynomial.eval_map,← aeval_def]
    exact AdjoinRoot.aeval_eq (f := i.val) M.u
  have hnon : u.eval (α:K) ≠ 0 := by
    have hcop := M.cop.of_isCoprime_of_dvd_right (factor_spec hm.ne_zero i).2.2
    have huU := signedEval_isUnit_of_coprime i.val M.u hcop
    intro hh
    rw [hEval] at hh
    rw [signedEval,hh,mul_zero] at huU
    exact (not_isUnit_zero : ¬IsUnit (0 : K)) huU
  have hdn : (d : FactorIntegers i) ∉ P.asIdeal := fun h =>
    hP (P.asIdeal.mul_mem_right _ h)
  have hcn : (c : FactorIntegers i) ∉ P.asIdeal := fun h =>
    hP (P.asIdeal.mul_mem_left _ h)
  rw [← hEval]
  exact support_eval_ambient_even d ho c u v hu hc' α hα hnon P hdn hcn
end
end DotFaltMumford
end

-- FaltWeakMWHeightAssembly
section
open DotFaltSquareClasses
open scoped BigOperators nonZeroDivisors
namespace DotFaltMordellWeil
noncomputable section
theorem bounded_height_reps_of_finite_squareQuot {G : Type*} [CommGroup G]
    [Finite (SqQuot G)] (H : Additive G → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Additive G, ∃ r y : Additive G, x = r+(y+y) ∧ H r ≤ R := by
  classical
  letI := Fintype.ofFinite (SqQuot G)
  let q : G →* SqQuot G := QuotientGroup.mk' _
  let r (u : SqQuot G) : G := Quotient.out u
  let R : ℝ := ∑ u : SqQuot G, |H (Additive.ofMul (r u))|
  refine ⟨R,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x
  let u := q x.toMul
  have hr : q (r u) = q x.toMul := Quotient.out_eq u
  have hQ : q ((r u)⁻¹*x.toMul) = 1 := by
    rw [map_mul,map_inv,hr,inv_mul_cancel]
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp hQ
  change y^2 = (r u)⁻¹*x.toMul at hy
  have hy' : y*y = (r u)⁻¹*x.toMul := by simpa only [pow_two] using hy
  refine ⟨Additive.ofMul (r u),Additive.ofMul y,?_,?_⟩
  · change x.toMul = r u*(y*y)
    rw [hy',mul_inv_cancel_left]
  · exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (H (Additive.ofMul (r j))))
      (Finset.mem_univ u))
theorem finite_int_module_of_weakMW_and_height {G : Type*} [CommGroup G]
    [Finite (SqQuot G)] (H Q : Additive G → ℝ) (E : ℝ)
    (hH : ∀ x, 0 ≤ H x) (hE : 0 ≤ E)
    (hNorthcott : ∀ B : ℝ, {x : Additive G | H x ≤ B}.Finite)
    (hclose : ∀ x, |H x-Q x| ≤ E)
    (hdbl : ∀ x, Q (x+x) = 4*Q x)
    (hpar : ∀ x r, Q (x-r)+Q (x+r)=2*Q x+2*Q r) :
    Module.Finite ℤ (Additive G) := by
  obtain ⟨R,hR,hrep⟩ := bounded_height_reps_of_finite_squareQuot H
  obtain ⟨s,hs⟩ := finite_generators_of_quadratic_comparison H Q E R
    hH hE hR hNorthcott hrep hclose hdbl hpar
  apply Module.Finite.of_fg_top
  refine ⟨s,top_unique ?_⟩
  intro x _
  have hsub : AddSubgroup.closure (s : Set (Additive G)) ≤
      (Submodule.span ℤ (s : Set (Additive G))).toAddSubgroup :=
    (AddSubgroup.closure_le _).mpr Submodule.subset_span
  apply hsub
  rw [hs]
  exact AddSubgroup.mem_top x
end
end DotFaltMordellWeil
end

-- FaltTrimPSD
section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace FaltTrimPSD
theorem exists_euclidean_realization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    ∃ f : (ι → ℝ) → EuclideanSpace ℝ ι,
      ∀ x y, ⟪f x, f y⟫ = x ⬝ᵥ (A *ᵥ y) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨fun x => WithLp.toLp 2 (B *ᵥ x), ?_⟩
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  have hT : (star B).transpose = B := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]
  conv_rhs =>
    rw [hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hT]
  exact dotProduct_comm _ _
theorem posSemidef_of_rat_coordinates {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hq : ∀ x : ι → ℚ,
      0 ≤ (fun i => (x i : ℝ)) ⬝ᵥ (A *ᵥ (fun i => (x i : ℝ)))) :
    A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro x
  have hd : DenseRange (fun x : ι → ℚ => fun i => (x i : ℝ)) :=
    DenseRange.piMap (fun (_ : ι) => Rat.denseRange_cast)
  have hc : Continuous (fun x : ι → ℝ => x ⬝ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  simpa only [star_trivial] using
    hd.induction_on (p := fun v => 0 ≤ v ⬝ᵥ (A *ᵥ v)) x
      (isClosed_le continuous_const hc) hq
theorem posSemidef_of_int_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hz : ∀ x : ι → ℤ,
      0 ≤ (fun i => (x i : ℝ)) ⬝ᵥ (A *ᵥ (fun i => (x i : ℝ)))) :
    A.PosSemidef := by
  apply posSemidef_of_rat_coordinates A hA
  intro q
  let D : ℕ := ∏ i, (q i).den
  have hD : (0 : ℝ) < D := by
    exact_mod_cast (Finset.prod_pos fun i _ => (q i).den_pos)
  have hdiv : ∀ i, (q i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose k hk using hdiv
  let z : ι → ℤ := fun i => (k i : ℤ) * (q i).num
  have hzcoord : (fun i => (z i : ℝ)) = (D : ℝ) • (fun i => (q i : ℝ)) := by
    funext i
    have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
    change ((z i : ℤ) : ℝ) = (D : ℝ) * (q i : ℝ)
    simp only [z, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    rw [hk i, Nat.cast_mul]
    field_simp [hden]
  specialize hz z
  rw [hzcoord, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hz
  simp only [smul_eq_mul] at hz
  by_contra! h
  exact (not_lt_of_ge hz) (mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg hD h))
theorem exists_euclidean_of_generators {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] (b : G →+ G →+ ℝ) (g : ι → G)
    (hspan : ∀ x : G, ∃ z : ι → ℤ, ∑ i, z i • g i = x)
    (hsym : ∀ x y, b x y = b y x) (hpos : ∀ x, 0 ≤ b x x) :
    ∃ f : G → EuclideanSpace ℝ ι, ∀ x y, ⟪f x, f y⟫ = b x y := by
  let A : Matrix ι ι ℝ := fun i j => b (g i) (g j)
  have hA : A.IsHermitian := by
    ext i j
    change star (b (g j) (g i)) = b (g i) (g j)
    simpa only [star_trivial] using hsym (g j) (g i)
  let s : (ι → ℤ) → G := fun z => ∑ i, z i • g i
  have hrepr (u v : ι → ℤ) :
      (fun i => (u i : ℝ)) ⬝ᵥ (A *ᵥ (fun i => (v i : ℝ))) = b (s u) (s v) := by
    simp [dotProduct, Matrix.mulVec, A, s, Finset.mul_sum, mul_comm]
    exact Finset.sum_comm
  have hAp := posSemidef_of_int_coordinates A hA (fun z => hrepr z z ▸ hpos (s z))
  obtain ⟨f, hf⟩ := exists_euclidean_realization A hAp
  choose z hz using hspan
  refine ⟨fun x => f (fun i => (z x i : ℝ)), ?_⟩
  intro x y
  rw [hf, hrepr]
  exact congrArg₂ (fun a b' => b a b') (hz x) (hz y)
theorem exists_euclidean_of_finite {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (b : G →+ G →+ ℝ) (hsym : ∀ x y, b x y = b y x) (hpos : ∀ x, 0 ≤ b x x) :
    ∃ s : Finset G, ∃ f : G → EuclideanSpace ℝ s, ∀ x y, ⟪f x, f y⟫ = b x y := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ G).FG)
  refine ⟨s, exists_euclidean_of_generators b (fun i : s => i.1) (fun x => ?_) hsym hpos⟩
  apply (Submodule.mem_span_finset' (R := ℤ) (s := s)).mp
  rw [hs]
  exact Submodule.mem_top
end FaltTrimPSD
end

-- FaltActualGraphNorthcott
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped NNReal nonZeroDivisors
namespace DotFaltMumford
open DotFaltGraphHomogenize DotFaltMordellWeil
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_class_graph_height_northcott (hg : 0<g) :
    ∃ b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ, (∀ x y,b x y=b y x) ∧ (∀ x,0≤b x x) ∧ ModelsActualRawPairing g c (-b) ∧
      ∀ a : ℝ, {x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) | b x x≤a}.Finite := by
  obtain ⟨b,C,hC,hsym,hModel,hCoerc⟩ := actual_nonbranch_class_pairing_coercive g c hg
  let B := -b
  let S := nonbranchClassSet g (c:ℚ) ((Fact.out : (c:ℚ)≠0))
  obtain ⟨T,_,hCover⟩ := actual_nonbranch_class_finite_translate_cover g (c:ℚ) ((Fact.out : (c:ℚ)≠0))
  have hSym (x y : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))))) : B x y=B y x := by
    change -b x y = -b y x
    rw [hsym]
  have hCtrl (γ : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))))) (hγ : γ∈S) :
      Real.log (((primitiveRationalLift (classSupport g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) γ.toMul)).map
        (Int.castRingHom ℂ)).mahlerMeasure)-C≤B γ γ := by
    let p := (actualReducedClassEquiv g (c:ℚ) ((Fact.out : (c:ℚ)≠0))).symm γ.toMul
    let u := p.val.1
    let v := p.val.2
    obtain ⟨hu,hdeg,hv,hdiv⟩ := p.property
    have hd : u∣(((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ)))-v^2 := by
      change u∣v^2-(((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ))) at hdiv
      simpa only [neg_sub] using dvd_neg.mpr hdiv
    have hcop : IsCoprime u (((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ))) := hγ
    let I := primitiveAffineIdeal g (c:ℚ) u v
    have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (primitiveAffineIdealUnit g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) u v).property
    have hclass : affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) I)=γ := by
      rw [class_of_affine_divisor_of_ideal g (c:ℚ) I hI]
      have hh := (actualReducedClassEquiv g (c:ℚ) ((Fact.out : (c:ℚ)≠0))).apply_symm_apply γ.toMul
      exact congrArg Additive.ofMul hh
    have hh := hCoerc u v hu hd hcop hdeg
    change actualEffectiveXOrbitHeight g c (primitiveAffineIdeal g (c:ℚ) u v)-C≤
      -b (affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) I))
        (affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) I)) at hh
    rw [reduced_primitive_effective_x_height_mahler g c u v hu hd hcop] at hh
    have hnew : -b (affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) I))
        (affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) I))=-b γ γ := by rw [hclass]
    exact hh.trans hnew.le
  have hLower (γ : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))))) (hγ : γ∈S) : -C≤B γ γ := by
    let p := (actualReducedClassEquiv g (c:ℚ) ((Fact.out : (c:ℚ)≠0))).symm γ.toMul
    obtain ⟨hu,hdeg,hv,hdiv⟩ := p.property
    have hdiv' : p.val.1∣(((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ)))-p.val.2^2 := by
      change p.val.1∣p.val.2^2-(((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ))) at hdiv
      simpa only [neg_sub] using dvd_neg.mpr hdiv
    have hEq := reduced_primitive_effective_x_height_mahler g c p.val.1 p.val.2 hu hdiv' hγ
    have hh := actual_effective_x_orbit_height_nonneg g c (primitiveAffineIdeal g (c:ℚ) p.val.1 p.val.2)
    rw [hEq] at hh
    change 0≤Real.log (((primitiveRationalLift (classSupport g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) γ.toMul)).map (Int.castRingHom ℂ)).mahlerMeasure) at hh
    linarith only [hh,hCtrl γ hγ]
  have hPSD := graph_pairing_psd_of_finite_translates B hSym T S C hC hCover hLower
  refine ⟨B,hSym,hPSD,by simpa only [B,neg_neg] using hModel,graph_pairing_northcott_of_finite_translates B T S hPSD hCover ?_⟩
  intro a
  let E : ℝ≥0 := ⟨Real.exp (a+C), (Real.exp_pos _).le⟩
  have hFin := (actual_class_support_mahler_northcott g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) E).image
    (fun γ : ClassGroup (CurveAffineIntegers g (c:ℚ)) => Additive.ofMul γ)
  apply hFin.subset
  intro γ hγ
  refine ⟨γ.toMul,?_,rfl⟩
  let M := ((primitiveRationalLift (classSupport g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) γ.toMul)).map (Int.castRingHom ℂ)).mahlerMeasure
  change M≤Real.exp (a+C)
  have hh := hCtrl γ hγ.1
  have hh' : Real.log M≤a+C := by linarith only [hh,hγ.2]
  by_cases he : 0<M
  · exact (Real.log_le_iff_le_exp he).mp hh'
  · exact (le_of_not_gt he).trans (Real.exp_pos _).le
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_affine_class_group_finite_generation (hg : 0<g) : Module.Finite ℤ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) := by
  letI := finite_actual_affine_class_group_mod_squares g c (by exact_mod_cast ((Fact.out : (c:ℚ)≠0)))
  obtain ⟨b,hsym,hpos,_,hN⟩ := actual_class_graph_height_northcott g c hg
  let Q := fun x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) => b x x
  have hd (x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))))) : Q (x+x)=4*Q x := by
    simp only [Q,map_add,AddMonoidHom.add_apply]
    ring
  have hp (x y : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))))) : Q (x-y)+Q (x+y)=2*Q x+2*Q y := by
    simp only [Q,map_sub,map_add,AddMonoidHom.sub_apply,AddMonoidHom.add_apply]
    ring
  exact finite_int_module_of_weakMW_and_height Q Q 0 hpos le_rfl hN
    (fun x => by simp) hd hp
end DotFaltMumford
end

-- FaltSectionDivisorLocalDraft
section
open DotFaltAuxiliarySection
namespace DotFaltSectionDivisorLocal
variable {R F : Type*} [CommRing R] [Field F]
theorem regular_of_denominator_unit (f : R →+* F) (N d : R) (m : ℕ)
    (hd : IsUnit d) : ∃ z : R, f z = f N / (f d)^m := by
  let e := hd.unit
  have he : (e : R) = d := hd.unit_spec
  let E : Fˣ := Units.map f.toMonoidHom e
  have hE : (E : F) = f d := by change f (e : R) = _; rw [he]
  have hdn : f d ≠ 0 := hE ▸ E.ne_zero
  refine ⟨N*(↑e⁻¹ : R)^m, (eq_div_iff (pow_ne_zero _ hdn)).2 ?_⟩
  have hR : (N*(↑e⁻¹ : R)^m)*d^m = N := by
    rw [← he, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  simpa only [map_mul, map_pow] using congrArg f hR
theorem diagonal_unit_factor (d : ℕ) (c x₁ y₁ x₂ y₂ : R)
    (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c)
    (hs : IsUnit (secantSum d x₁ x₂)) (hy : IsUnit (y₂+y₁)) :
    ∃ e : Rˣ, x₂-x₁ = (e : R)*(y₂-y₁) := by
  let s := hs.unit
  let t := hy.unit
  have hs' : (s : R) = secantSum d x₁ x₂ := hs.unit_spec
  have ht : (t : R) = y₂+y₁ := hy.unit_spec
  have h := secant_identity d c x₁ y₁ x₂ y₂ h₁ h₂
  refine ⟨s⁻¹*t, ?_⟩
  calc
    x₂-x₁ = (↑s⁻¹ : R)*((s : R)*(x₂-x₁)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑s⁻¹ : R)*((y₂-y₁)*(y₂+y₁)) := by rw [hs', ← h]
    _ = _ := by rw [Units.val_mul, ht]; ring
theorem regular_of_divisible_unit_factor (f : R →+* F) (N z t q : R) (m : ℕ)
    (ht : f t ≠ 0) (hnum : N = t^m*q)
    (hz : ∃ e : Rˣ, z = (e : R)*t) :
    ∃ r : R, f r = f N/(f z)^m := by
  obtain ⟨e, he⟩ := hz
  have he0 : f (e : R) ≠ 0 := (Units.map f.toMonoidHom e).ne_zero
  obtain ⟨r, hr⟩ := regular_of_denominator_unit f q (e : R) m e.isUnit
  refine ⟨r, hr.trans ?_⟩
  simp only [hnum, he, map_mul, map_pow, mul_pow]
  field_simp [he0, ht] <;> ring
theorem graph_unit_factor (d : ℕ) (c x₁ y₁ x₂ y₂ : R)
    (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c)
    (hs : IsUnit (secantSum d x₁ x₂)) (hy : IsUnit (y₂-y₁)) :
    ∃ e : Rˣ, x₂-x₁ = (e : R)*(y₂+y₁) := by
  let s := hs.unit
  let t := hy.unit
  have hs' : (s : R) = secantSum d x₁ x₂ := hs.unit_spec
  have ht : (t : R) = y₂-y₁ := hy.unit_spec
  have h := secant_identity d c x₁ y₁ x₂ y₂ h₁ h₂
  refine ⟨s⁻¹*t, ?_⟩
  calc
    x₂-x₁ = (↑s⁻¹ : R)*((s : R)*(x₂-x₁)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑s⁻¹ : R)*((y₂-y₁)*(y₂+y₁)) := by rw [hs', ← h]
    _ = _ := by rw [Units.val_mul, ht]; ring
theorem boundary_denominator_unit (f : R →+* F) (u v W x : R)
    (hu : f u ≠ 0) (h : v^2 = u*W)
    (hW : IsUnit W) (hx : IsUnit (1-x*u)) :
    ∃ e : Rˣ, (f v)^2 * ((f u)⁻¹-f x) = f (e : R) := by
  let e := hW.unit * hx.unit
  refine ⟨e, ?_⟩
  have hf := congrArg f h
  simp only [map_pow, map_mul] at hf
  have he : (e : R) = W*(1-x*u) := by simp only [e, Units.val_mul, hW.unit_spec, hx.unit_spec]
  simp only [hf, he, map_mul, map_sub, map_one]
  calc
    _ = f W * (f u * (f u)⁻¹ - f x * f u) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hu]
theorem order_of_unit_factor (f : R →+* F) (ord : F → ℤ)
    (hmul : ∀ a b : F, a ≠ 0 → b ≠ 0 → ord (a*b) = ord a + ord b)
    (hunit : ∀ e : Rˣ, ord (f (e : R)) = 0)
    (z t : R) (ht : f t ≠ 0)
    (hfact : ∃ e : Rˣ, z = (e : R)*t) :
    ord (f z) = ord (f t) := by
  obtain ⟨e, he⟩ := hfact
  have hn : f (e : R) ≠ 0 := (Units.map f.toMonoidHom e).ne_zero
  rw [he, map_mul, hmul _ _ hn ht, hunit, zero_add]
theorem boundary_order (f : R →+* F) (ord : F → ℤ)
    (hmul : ∀ a b : F, a ≠ 0 → b ≠ 0 → ord (a*b) = ord a + ord b)
    (hunit : ∀ e : Rˣ, ord (f (e : R)) = 0)
    (u v W x : R) (hu : f u ≠ 0) (h : v^2 = u*W)
    (hW : IsUnit W) (hx : IsUnit (1-x*u)) :
    ord ((f u)⁻¹-f x) = -2*ord (f v) := by
  obtain ⟨e, he⟩ := boundary_denominator_unit f u v W x hu h hW hx
  have hn : f (e : R) ≠ 0 := (Units.map f.toMonoidHom e).ne_zero
  have hprod : (f v)^2*((f u)⁻¹-f x) ≠ 0 := fun hh => hn (he.symm.trans hh)
  have hv : f v ≠ 0 := by
    intro hv
    exact hprod (by simp [hv])
  have hd : (f u)⁻¹-f x ≠ 0 := right_ne_zero_of_mul hprod
  have hz := congrArg ord he
  rw [hmul _ _ (pow_ne_zero _ hv) hd, pow_two, hmul _ _ hv hv, hunit] at hz
  omega
end DotFaltSectionDivisorLocal
end

-- FaltRamificationGraph
section
open Polynomial DotFaltOverlap DotFaltInfinityField
noncomputable section
namespace DotFaltRamificationGraph
variable {R S : Type*} [CommRing R] [CommRing S]
theorem map_diagonal (f : R →+* S) (x₁ x₂ y₁ y₂ : R) (v : S)
    (hx : f x₂ = f x₁) (h₁ : f y₁ = v) (h₂ : f y₂ = -v) :
    Ideal.map f (Ideal.span {x₂-x₁} ⊔ Ideal.span {y₂-y₁}) =
      Ideal.span {-(2 * v)} := by
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span]
  simp only [Set.image_singleton, map_sub, hx, h₁, h₂, sub_self,
    Ideal.span_singleton_zero, bot_sup_eq]
  congr 2 <;> ring
def chartInvolution {K : Type*} [CommRing K] (P : K[X]) : A P →+* A P :=
  mapChart P (k P) (x P) (-y P) (by rw [neg_sq]; exact relation P)
@[simp] theorem chartInvolution_x {K : Type*} [CommRing K] (P : K[X]) :
    chartInvolution P (x P) = x P := mapChart_x _ _ _ _ _
@[simp] theorem chartInvolution_y {K : Type*} [CommRing K] (P : K[X]) :
    chartInvolution P (y P) = -y P := mapChart_y _ _ _ _ _
theorem chart_graph_diagonal {K : Type*} [CommRing K] (P : K[X]) :
    Ideal.span {chartInvolution P (x P)-x P} ⊔
      Ideal.span {chartInvolution P (y P)-y P} = Ideal.span {-(2 * y P)} := by
  simpa using map_diagonal (RingHom.id (A P)) (x P) (chartInvolution P (x P))
    (y P) (chartInvolution P (y P)) (y P) (by simp) (by simp) (by simp)
theorem actual_y_weight {K : Type*} [Field K] [CharZero K] (g : ℕ) (c : K) :
    curveV g c^(2*g+1) * curveY g c =
      curveScalars g c (hyperW g c)^(g+1) := by
  have h := fixedChartMonomial_eq g (2*g+1) 0 1 c 1 (by simp)
  simpa [fixedChartMonomial, chartToField_scalar] using h.symm
end DotFaltRamificationGraph
end
end

-- FaltReflectionXHeight
section
namespace DotFaltRamificationGraph
theorem self_pairing_sub_xheight_le {P : Type*} (iota : P → P)
    (hx : P → ℝ) (hDelta B : P → P → ℝ) (g : ℕ)
    (Cdelta CR : ℝ) (p : P)
    (hreflection : B p (iota p) = -B p p)
    (hcenter : |hDelta p (iota p) - hx p + B p (iota p)| ≤ Cdelta)
    (hram : |hDelta p (iota p) - ((g : ℝ)+1)*hx p| ≤ CR) :
    |B p p - (g : ℝ)*hx p| ≤ Cdelta + CR := by
  rw [hreflection] at hcenter
  have he : B p p - (g : ℝ)*hx p =
      -(hDelta p (iota p) - hx p + -B p p) +
      (hDelta p (iota p) - ((g : ℝ)+1)*hx p) := by ring
  rw [he]
  calc
    _ ≤ |-(hDelta p (iota p) - hx p + -B p p)| +
          |hDelta p (iota p) - ((g : ℝ)+1)*hx p| := abs_add_le _ _
    _ ≤ Cdelta + CR := by rw [abs_neg]; exact add_le_add hcenter hram
theorem self_pairing_sub_xheight_le_of_infinity_height {P : Type*} (iota : P → P)
    (hx hO : P → ℝ) (hDelta B : P → P → ℝ) (g : ℕ)
    (Cdelta CR Cx : ℝ) (p : P)
    (hreflection : B p (iota p) = -B p p)
    (hcenter : |hDelta p (iota p) - hO p - hO (iota p) + B p (iota p)| ≤ Cdelta)
    (hcentering : |hO p + hO (iota p) - hx p| ≤ Cx)
    (hram : |hDelta p (iota p) - ((g : ℝ)+1)*hx p| ≤ CR) :
    |B p p - (g : ℝ)*hx p| ≤ (Cdelta + Cx) + CR := by
  have he : hDelta p (iota p) - hx p + B p (iota p) =
      (hDelta p (iota p) - hO p - hO (iota p) + B p (iota p)) +
      (hO p + hO (iota p) - hx p) := by ring
  apply self_pairing_sub_xheight_le iota hx hDelta B g (Cdelta + Cx) CR p hreflection _ hram
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hcenter hcentering)
end DotFaltRamificationGraph
end

-- FaltDegreeOneClassReflectionDraft
section
open Polynomial DotFaltRamificationGraph
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance reflectionAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
def degreeOneClass (hc : c ≠ 0) (x y : ℚ) : ClassGroup (CurveAffineIntegers g c) :=
  primitiveAffineClass g c hc (X-C x) (C (-y)) (X_sub_C_ne_zero x)
theorem degreeOneClass_reflection (hc : c ≠ 0) (x y : ℚ)
    (h : y^2=x^(2*g+1)+c) :
    degreeOneClass g c hc x (-y) = (degreeOneClass g c hc x y)⁻¹ := by
  have hd : (X-C x) ∣ sharedF g c-(C (-y))^2 := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp only [Polynomial.IsRoot, sharedF, eval_sub, eval_add, eval_pow, eval_X, eval_C, neg_sq]
    rw [h,sub_self]
  have he := primitiveAffineClass_opposite g c hc (X-C x) (C (-y)) (X_sub_C_ne_zero x) hd
  simpa only [degreeOneClass, map_neg, neg_neg] using he
theorem degreeOne_pairing_reflection (hc : c ≠ 0)
    (B : ClassGroup (CurveAffineIntegers g c) →*
      ClassGroup (CurveAffineIntegers g c) →* Multiplicative ℝ)
    (x y : ℚ) (h : y^2=x^(2*g+1)+c) :
    Multiplicative.toAdd (B (degreeOneClass g c hc x y) (degreeOneClass g c hc x (-y))) =
      -Multiplicative.toAdd (B (degreeOneClass g c hc x y) (degreeOneClass g c hc x y)) := by
  rw [degreeOneClass_reflection g c hc x y h, map_inv]
  rfl
end
end DotFaltMumford
end

-- FaltActualPointEuclideanNorthcott
section
open Polynomial
open scoped RealInnerProductSpace
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
abbrev ActualRationalCurvePoints (g' : ℕ) (c' : ℤ) :=
  {p : ℚ × ℚ | p.2^2=p.1^(2*g'+1)+(c':ℚ)}
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem degree_one_pair_is_reduced (hg : 0<g) (p : (ActualRationalCurvePoints g c)) :
    ReducedPair g (((X:ℚ[X])^(2*g+1)+C (c:ℚ))) (X-C p.val.1) (C (-p.val.2)) := by
  refine ⟨monic_X_sub_C _,?_,?_,?_⟩
  · rw [natDegree_X_sub_C]; omega
  · right
    rw [natDegree_C,natDegree_X_sub_C]
    omega
  · change (X-C p.val.1)∣(C (-p.val.2))^2-(((X:ℚ[X])^(2*g+1)+C (c:ℚ)))
    apply Polynomial.dvd_iff_isRoot.mpr
    simp only [Polynomial.IsRoot,eval_sub,eval_pow,eval_C,neg_sq,eval_add,eval_X]
    exact sub_eq_zero.mpr p.property
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualPointAddClass (p : (ActualRationalCurvePoints g c)) : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) :=
  Additive.ofMul (degreeOneClass g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) p.val.1 p.val.2)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_point_add_class_injective (hg : 0<g) :
    Function.Injective (actualPointAddClass g c) := by
  intro p q h
  let a : ActualReducedPairs g (c:ℚ) :=
    ⟨(X-C p.val.1,C (-p.val.2)),degree_one_pair_is_reduced g c hg p⟩
  let b : ActualReducedPairs g (c:ℚ) :=
    ⟨(X-C q.val.1,C (-q.val.2)),degree_one_pair_is_reduced g c hg q⟩
  have hab : a=b := by
    apply (actualReducedClassEquiv g (c:ℚ) ((Fact.out : (c:ℚ)≠0))).injective
    exact congrArg Additive.toMul h
  have hx := congrArg (fun t : ActualReducedPairs g (c:ℚ) => t.val.1.coeff 0) hab
  have hy := congrArg (fun t : ActualReducedPairs g (c:ℚ) => t.val.2.coeff 0) hab
  change (X-C p.val.1 : ℚ[X]).coeff 0=(X-C q.val.1 : ℚ[X]).coeff 0 at hx
  change (C (-p.val.2)).coeff 0=(C (-q.val.2)).coeff 0 at hy
  simp only [coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,neg_inj] at hx hy
  exact Subtype.ext (Prod.ext hx hy)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_curve_has_euclidean_northcott_model (hg : 0<g) :
    ∃ (s : Finset (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ))))) (f : (ActualRationalCurvePoints g c) → EuclideanSpace ℝ s),
      ∀ a : ℝ, {p | ‖f p‖≤a}.Finite := by
  letI := actual_affine_class_group_finite_generation g c hg
  obtain ⟨b,hsym,hpsd,_,hN⟩ := actual_class_graph_height_northcott g c hg
  obtain ⟨s,f,hf⟩ := FaltTrimPSD.exists_euclidean_of_finite b hsym hpsd
  refine ⟨s,f ∘ actualPointAddClass g c,?_⟩
  intro a
  let w := actualPointAddClass g c
  have hF : (w ⁻¹' {x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) | b x x≤(max 0 a)^2}).Finite :=
    (hN _).preimage ((actual_point_add_class_injective g c hg).injOn)
  apply hF.subset
  intro p hp
  change b (w p) (w p)≤(max 0 a)^2
  rw [←hf,real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((show ‖f (w p)‖≤a from hp).trans (le_max_right _ _)) 2
end DotFaltMumford
end

-- FaltActualRationalPointOrbit
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
noncomputable def actualRationalPointIdeal (p : (ActualRationalCurvePoints g c)) : Ideal (CurveAffineIntegers g (c:ℚ)) :=
  primitiveAffineIdeal g (c:ℚ) (X-C p.val.1) (C (-p.val.2))
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_point_ideal_eq_reduced (p : (ActualRationalCurvePoints g c)) :
    actualRationalPointIdeal g c p=primitiveAffineIdeal g (c:ℚ) (X-C p.val.1) (C (-p.val.2)) :=
  rfl
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_point_ideal_prime (p : (ActualRationalCurvePoints g c)) : Prime (actualRationalPointIdeal g c p) := by
  let x := p.val.1
  let y := p.val.2
  let u : ℚ[X] := X-C x
  let i := algebraMap ℚ[X] (CurveAffineIntegers g (c:ℚ))
  let t := yA (2*g+1) (c:ℚ)
  have hp : y^2=((((X:ℚ[X])^(2*g+1)+C (c:ℚ)))).eval x := by
    rw [eval_add,eval_pow,eval_X,eval_C]
    exact p.property
  let E := rational_geometric_eval g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) x y hp
  have hEt : E t=y := (rational_geometric_eval_coordinates g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) x y hp).2
  have hEV (v : ℚ[X]) : E (i v)=v.eval x := by
    rw [affine_algHom_eval_polynomial g (c:ℚ) E,
      (rational_geometric_eval_coordinates g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) x y hp).1,
      Polynomial.aeval_def]
    rfl
  let P := actualRationalPointIdeal g c p
  have hx : i u ∈ P := Ideal.subset_span (Set.mem_insert _ _)
  have hy : i (C (-y))+t ∈ P := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
  have he : P=RingHom.ker E.toRingHom := by
    apply le_antisymm
    · change Ideal.span ({i u,i (C (-y))+t}:Set (CurveAffineIntegers g (c:ℚ)))≤_
      rw [Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
      constructor
      · change E (i u)=0
        rw [hEV]
        simp [u]
      · change E (i (C (-y))+t)=0
        rw [map_add,hEV,hEt,eval_C,neg_add_cancel]
    · intro z hz
      have hZ : E z=0 := hz
      obtain ⟨⟨a,b⟩,rfl⟩ := (quadraticAffineIntegralEquiv g (c:ℚ) ((Fact.out : (c:ℚ)≠0))).surjective z
      rw [quadraticAffineIntegralEquiv_pair] at hZ ⊢
      let W := a+b*C y
      have hroot : W.eval x=0 := by
        rw [map_add,map_mul,hEV,hEV,hEt] at hZ
        simpa [W,eval_add,eval_mul,eval_C] using hZ
      have hD : u∣W := Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨v,hv⟩ := hD
      have hW : i W∈P := by
        rw [hv,map_mul]
        exact P.mul_mem_right _ hx
      have hB := P.mul_mem_left (i b) hy
      have hEq : i a+i b*t=i W+i b*(i (C (-y))+t) := by
        simp only [W,map_add,map_mul,C_neg,map_neg]
        ring
      rw [hEq]
      exact P.add_mem hW hB
  have hNZ : P≠⊥ := by
    intro h
    have hZ := h ▸ hx
    have hpair := quadraticAffineIntegralEquiv_pair g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) u 0
    simp only [map_zero,zero_mul,add_zero] at hpair
    have hh := (quadraticAffineIntegralEquiv g (c:ℚ) ((Fact.out : (c:ℚ)≠0))).injective
      (hpair.trans ((Ideal.mem_bot.mp hZ).trans (map_zero _).symm))
    exact (X_sub_C_ne_zero x) (congrArg QuadraticAlgebra.re hh)
  have hpr : P.IsPrime := he.symm ▸ RingHom.ker_isPrime E.toRingHom
  exact (Ideal.isPrime_iff_bot_or_prime.mp hpr).resolve_left hNZ
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_point_factors (p : (ActualRationalCurvePoints g c)) :
    normalizedFactors (actualRationalPointIdeal g c p)={actualRationalPointIdeal g c p} := by
  let P := actualRationalPointIdeal g c p
  have hP : Prime P := actual_rational_point_ideal_prime g c p
  simpa only [Multiset.prod_singleton] using
    (normalizedFactors_prod_of_prime (m:=({P}:Multiset (Ideal (CurveAffineIntegers g (c:ℚ))))) (by
      intro q hq
      rw [Multiset.mem_singleton.mp hq]
      exact hP))
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_nonbranch_orbit
    {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K] (p : (ActualRationalCurvePoints g c)) (hp : p.val.2≠0) :
    actualClosedOrbitPoints (K:=K) g (c:ℚ) (actualRationalPointIdeal g c p) =
      {((p.val.1:K),(p.val.2:K))} := by
  let u : ℚ[X] := X-C p.val.1
  let v : ℚ[X] := C (-p.val.2)
  have hd : u∣(((X:ℚ[X])^(2*g+1)+C (c:ℚ)))-v^2 := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp only [u,v,Polynomial.IsRoot,eval_sub,eval_add,eval_pow,eval_X,eval_C,neg_sq]
    rw [p.property,sub_self]
  have hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C (c:ℚ))) := by
    have hzero : ((((X:ℚ[X])^(2*g+1)+C (c:ℚ)))).eval p.val.1≠0 := by
      rw [eval_add,eval_pow,eval_X,eval_C,←show p.val.2^2=p.val.1^(2*g+1)+(c:ℚ) from p.property]
      exact pow_ne_zero _ hp
    exact (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun h => hzero (Polynomial.dvd_iff_isRoot.mp h))
  have H := reduced_primitive_actual_orbit_packing (K:=K) g c u v (monic_X_sub_C _) hd hc
  have he : primitiveAffineIdeal g (c:ℚ) u v=actualRationalPointIdeal g c p :=
    (actual_rational_point_ideal_eq_reduced g c p).symm
  rw [he,actual_rational_point_factors,Multiset.singleton_bind] at H
  simpa [u,v,roots_X_sub_C] using H.symm
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_nonbranch_degree (p : (ActualRationalCurvePoints g c)) (hp : p.val.2≠0) :
    actualAffineIdealDegree g (c:ℚ) (actualRationalPointIdeal g c p)=1 := by
  unfold actualAffineIdealDegree
  rw [actual_rational_point_factors,Multiset.map_singleton,Multiset.sum_singleton,
    ←actual_orbit_card_eq_finrank (K:=ℂ) _ (actual_rational_point_ideal_prime g c p),
    actual_rational_nonbranch_orbit g c p hp,Multiset.card_singleton]
end DotFaltMumford
end

-- FaltLocalRothGraphIsometry
section
open scoped Padic
namespace DotFaltActualTensorJet
theorem local_graph_distance_map_isometric {K L : Type*} [NormedField K] [NormedField L]
    (e : K →+* L) (he : ∀ a : K,‖e a‖=‖a‖) (g : ℕ) (x y z t : K) :
    localProjectiveGraphDistance g (e x) (e y) (e z) (e t)=localProjectiveGraphDistance g x y z t := by
  have h (a b : K) (i : WedgeCoords g) : powOrdinate g (e a) (e b) i=e (powOrdinate g a b i) := by
    cases i with
    | inl i => simp [powOrdinate]
    | inr i => rfl
  unfold localProjectiveGraphDistance
  simp only [h,←map_mul,←map_sub,he]
theorem actual_complex_graph_is_real_roth (g : ℕ) (x y z t : ℝ) :
    localProjectiveGraphDistance g (x:ℂ) (-(y:ℂ)) (z:ℂ) (t:ℂ)=
      realRothProjectiveDistance g x y z t := by
  rw [←Complex.ofReal_neg]
  change localProjectiveGraphDistance g (Complex.ofRealHom x) (Complex.ofRealHom (-y))
    (Complex.ofRealHom z) (Complex.ofRealHom t)=_
  rw [local_graph_distance_map_isometric Complex.ofRealHom Complex.norm_real,
    local_real_graph_is_roth_distance]
theorem actual_padic_algcl_graph_is_padic_roth (p : ℕ) [Fact p.Prime] (g : ℕ)
    (c : ℤ) (x y z t : ℚ_[p])
    (hx : y^2=x^(2*g+1)+(c:ℚ_[p])) (hz : t^2=z^(2*g+1)+(c:ℚ_[p])) :
    localProjectiveGraphDistance g (algebraMap ℚ_[p] (PadicAlgCl p) x)
      (-algebraMap ℚ_[p] (PadicAlgCl p) y) (algebraMap ℚ_[p] (PadicAlgCl p) z)
      (algebraMap ℚ_[p] (PadicAlgCl p) t)=padicRothDistance g x y z t := by
  rw [←map_neg,local_graph_distance_map_isometric (algebraMap ℚ_[p] (PadicAlgCl p))
    (PadicAlgCl.norm_extends p),local_padic_graph_is_roth_distance p g c x y z t hx hz]
end DotFaltActualTensorJet
end

-- FaltActualRationalRothPair
section
open UniqueFactorizationMonoid
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltChordal
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
def actualRationalReflectPoint (p : (ActualRationalCurvePoints g c)) : (ActualRationalCurvePoints g c) :=
  ⟨(p.val.1,-p.val.2),by
    change (-p.val.2)^2=p.val.1^(2*g+1)+(c:ℚ)
    rw [neg_sq]
    exact p.property⟩
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_reflected_point_class (p : (ActualRationalCurvePoints g c)) :
    actualPointAddClass g c (actualRationalReflectPoint g c p)= -actualPointAddClass g c p := by
  exact congrArg Additive.ofMul (degreeOneClass_reflection g (c:ℚ) ((Fact.out : (c:ℚ)≠0)) p.val.1 p.val.2 p.property)
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_arch_rational_reflected_prime_pair
    (p q : (ActualRationalCurvePoints g c)) (hp : p.val.2≠0) (hq : q.val.2≠0) :
    localActualAffinePrimePair (K:=ℂ) ((actualRationalPointIdeal g c) (actualRationalReflectPoint g c p)) ((actualRationalPointIdeal g c) q)=
      -Real.log (realRothProjectiveDistance g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ)) := by
  unfold localActualAffinePrimePair
  rw [actual_rational_nonbranch_orbit g c (actualRationalReflectPoint g c p) (neg_ne_zero.mpr hp),
    actual_rational_nonbranch_orbit g c q hq]
  simp only [Multiset.map_singleton,Multiset.sum_singleton,actualRationalReflectPoint,Rat.cast_neg]
  simpa only [Complex.ofReal_ratCast] using congrArg (fun t : ℝ => -Real.log t)
    (actual_complex_graph_is_real_roth g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ))
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_finite_rational_reflected_prime_pair
    (p q : (ActualRationalCurvePoints g c)) (hp : p.val.2≠0) (hq : q.val.2≠0) (n : ℕ) :
    actualAffinePrimePairFinite n ((actualRationalPointIdeal g c) (actualRationalReflectPoint g c p)) ((actualRationalPointIdeal g c) q)=
      -finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 n := by
  by_cases hn : n.Prime
  · letI : Fact n.Prime := ⟨hn⟩
    rw [actualAffinePrimePairFinite,dif_pos hn,finitePadicDistanceLog,dif_pos hn]
    unfold localActualAffinePrimePair
    rw [actual_rational_nonbranch_orbit g c (actualRationalReflectPoint g c p) (neg_ne_zero.mpr hp),
      actual_rational_nonbranch_orbit g c q hq]
    simp only [Multiset.map_singleton,Multiset.sum_singleton,actualRationalReflectPoint,Rat.cast_neg]
    have hP : (p.val.2:ℚ_[n])^2=(p.val.1:ℚ_[n])^(2*g+1)+(c:ℚ_[n]) := by exact_mod_cast p.property
    have hQ : (q.val.2:ℚ_[n])^2=(q.val.1:ℚ_[n])^(2*g+1)+(c:ℚ_[n]) := by exact_mod_cast q.property
    have h := actual_padic_algcl_graph_is_padic_roth n g c
      (p.val.1:ℚ_[n]) (p.val.2:ℚ_[n]) (q.val.1:ℚ_[n]) (q.val.2:ℚ_[n]) hP hQ
    simpa only [map_ratCast] using congrArg (fun t : ℝ => -Real.log t) h
  · simp [actualAffinePrimePairFinite,finitePadicDistanceLog,hn]
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_rational_reflected_prime_pair_on_places (p q : (ActualRationalCurvePoints g c))
    (hp : p.val.2≠0) (hq : q.val.2≠0) (S : Finset ℕ)
    (hs : Function.support (fun n => actualAffinePrimePairFinite n ((actualRationalPointIdeal g c) (actualRationalReflectPoint g c p)) ((actualRationalPointIdeal g c) q))⊆↑S) :
    actualAdelicAffinePrimePair ((actualRationalPointIdeal g c) (actualRationalReflectPoint g c p)) ((actualRationalPointIdeal g c) q)=
      -(Real.log (realRothProjectiveDistance g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ))+
          ∑ n∈S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 n) := by
  unfold actualAdelicAffinePrimePair
  rw [actual_arch_rational_reflected_prime_pair g c p q hp hq,finsum_eq_sum_of_support_subset _ hs]
  simp only [actual_finite_rational_reflected_prime_pair g c p q hp hq,Finset.sum_neg_distrib]
  ring
end DotFaltMumford
end
