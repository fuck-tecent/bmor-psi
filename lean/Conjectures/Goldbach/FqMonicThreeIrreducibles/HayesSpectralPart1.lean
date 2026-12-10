import Conjectures.Goldbach.FqMonicThreeIrreducibles.CircleMethodPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.GeometryLangPart3
import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

section

/-! Euler-facing realization of the actual finite/infinite Dirichlet character at a monic
polynomial. Angular and finite coefficients are those consumed by Jet.mixedLambdaAt. -/
namespace FqMonicThree.TrueL
open Polynomial Module FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]
variable (g : K[X]) (ℓ : ℕ)

noncomputable def rayWeight (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) (f : K[X]) : ℂ :=
  if h : f.Monic ∧ IsCoprime f g then ↑(χ (mixedRayAt K ℓ g ⟨f,h⟩)) else 0

omit [Fintype K] [DecidableEq K] in
private theorem rayAt_mul (f h : K[X]) (mf:f.Monic) (mh:h.Monic)
    (cf:IsCoprime f g) (ch:IsCoprime h g) :
    mixedRayAt K ℓ g ⟨f*h,mf.mul mh,cf.mul_left ch⟩ =
    mixedRayAt K ℓ g ⟨f,mf,cf⟩ * mixedRayAt K ℓ g ⟨h,mh,ch⟩ := by
  apply Prod.ext
  · apply Units.ext
    simp only [mixedRayAt,Prod.fst_mul,Units.val_mul,residueUnit_val,map_mul]
  · apply Subtype.ext
    apply Units.ext
    simp only [mixedRayAt,Prod.snd_mul,Subgroup.coe_mul,Units.val_mul,reciprocalAt_val,
      reverse_mul_of_domain,map_mul]

omit [Fintype K] in
theorem rayWeight_mul (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ)
    {f h : K[X]} (mf:f.Monic) (mh:h.Monic) :
    rayWeight K g ℓ χ (f*h) = rayWeight K g ℓ χ f * rayWeight K g ℓ χ h := by
  classical
  by_cases cf : IsCoprime f g <;> by_cases ch : IsCoprime h g
  · simp only [rayWeight, mf,mh,mf.mul mh,cf,ch,cf.mul_left ch, true_and,↓reduceDIte,
      rayAt_mul,map_mul,Units.val_mul]
  · have c : ¬IsCoprime (f*h) g := fun he => ch (IsCoprime.mul_left_iff.mp he).2
    simp [rayWeight,c,ch]
  · have c : ¬IsCoprime (f*h) g := fun he => cf (IsCoprime.mul_left_iff.mp he).1
    simp [rayWeight,c,cf]
  · have c : ¬IsCoprime (f*h) g := fun he => cf (IsCoprime.mul_left_iff.mp he).1
    simp [rayWeight,c,cf]

omit [Fintype K] in
theorem rayWeight_one (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) :
    rayWeight K g ℓ χ 1=1 := by
  have hp : IsCoprime (1:K[X]) g := isCoprime_one_left
  have he : mixedRayAt K ℓ g ⟨1,monic_one,hp⟩=1 := by
    apply Prod.ext
    · apply Units.ext
      exact (residueUnit_val K 1 g hp).trans (map_one _)
    · apply Subtype.ext
      apply Units.ext
      change ((reciprocalAt K ℓ 1 monic_one).val:TruncAt K ℓ)=1
      rw [reciprocalAt_val]
      have hr : (1:K[X]).reverse=1 := by simp [reverse]
      rw [hr,map_one]
  simp only [rayWeight,hp,monic_one,and_self,↓reduceDIte,he,map_one,Units.val_one]

omit [Fintype K] in
theorem rayWeight_pow (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ)
    {f:K[X]} (mf:f.Monic) (a:ℕ) :
    rayWeight K g ℓ χ (f^a)=rayWeight K g ℓ χ f^a := by
  induction a with
  | zero => simp [rayWeight_one]
  | succ a ih => rw [pow_succ,pow_succ,rayWeight_mul K g ℓ χ (mf.pow a) mf,ih]

noncomputable def rayCoeff (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) (n:ℕ) : ℂ :=
  ∑f∈monicDegreePolys K n,rayWeight K g ℓ χ f

theorem rayCoeff_zero (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) :
    rayCoeff K g ℓ χ 0=1 := by
  have h : monicDegreePolys K 0={1} := by
    ext f
    rw [mem_monicDegreePolys_iff,Finset.mem_singleton]
    exact ⟨fun ⟨hm,hd⟩ => eq_one_of_monic_natDegree_zero hm hd,fun h => h ▸ ⟨monic_one,natDegree_one⟩⟩
  simp [rayCoeff,h,rayWeight_one]

theorem mixedLambda_eq_monic (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) (n:ℕ) :
    mixedLambdaAt K g ℓ n χ = ∑ f ∈ monicDegreePolys K n, (polyMangoldt K f : ℂ)*rayWeight K g ℓ χ f := by
  classical
  let W:=fun f:K[X] => (polyMangoldt K f:ℂ)*rayWeight K g ℓ χ f
  calc
    _ = ∑p∈goodDegree K g n,W p.1 := by
      apply Finset.sum_congr rfl; intro p _
      simp only [W,rayWeight,p.2,and_self,↓reduceDIte]
    _ = ∑f∈(monicDegreePolys K n).filter (fun f => IsCoprime f g),W f := sum_good_degree K g n W
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hnot
      have hbad:¬IsCoprime f g := fun hc=>hnot (Finset.mem_filter.mpr ⟨hf,hc⟩)
      simp [W,rayWeight,hbad]

theorem mixedLambda_eq_primePowers (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ) (n:ℕ) (hn:0<n) :
    mixedLambdaAt K g ℓ n χ = ∑p∈irreducibleBases K n hn,
      (p.natDegree:ℂ)*(rayWeight K g ℓ χ p)^(n/p.natDegree) := by
  rw [mixedLambda_eq_monic]
  have h:=sum_mangoldt_smul_reindex K n hn (rayWeight K g ℓ χ)
  simp only [nsmul_eq_mul] at h
  rw [h]
  apply Finset.sum_congr rfl;intro p hp
  rw [rayWeight_pow K g ℓ χ ((mem_irreducibleBases_iff K n hn p).mp hp).1]

omit [DecidableEq K] in
theorem closedPoint_test (L:Type*) [Field L] [Fintype L] [Algebra K L] [FiniteDimensional K L]
    [Normal K L] [Algebra.IsSeparable K L] (W:K[X]→ℂ) :
    ∑p∈irreducibleBases K (finrank K L) Module.finrank_pos,(p.natDegree:ℂ)*W p =
      ∑x:L,W (minpoly K x) := by
  classical
  have he : irreducibleBases K (finrank K L) Module.finrank_pos=attainedMinpolys K L := by
    ext p; rw [mem_irreducibleBases_iff,mem_attainedMinpolys_iff]
  rw [he]
  have hh := Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ:Finset L)) (t:=attainedMinpolys K L)
    (g:=minpoly K) (fun x _ => Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    (fun x => W (minpoly K x))
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl;intro p hp
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
  have hcard : (Finset.univ.filter (fun y:L=>minpoly K y=minpoly K x)).card=(minpoly K x).natDegree := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using natCard_minpoly_fiber K L x
  calc
    _ = ∑_y∈Finset.univ.filter (fun y:L=>minpoly K y=minpoly K x),W (minpoly K x) := by
      rw [Finset.sum_const,hcard,nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl (fun y hy => congrArg W (Finset.mem_filter.mp hy).2.symm)

/-- On the geometric side every closed-point weight uses exactly the corresponding base
polynomial raised to the extension-to-residue degree. -/
theorem mixedLambda_eq_closedPoints (χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ)
    (L:Type*) [Field L] [Fintype L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [Algebra.IsSeparable K L] :
    mixedLambdaAt K g ℓ (finrank K L) χ =
      ∑x:L,rayWeight K g ℓ χ ((minpoly K x)^(finrank K L/(minpoly K x).natDegree)) := by
  classical
  rw [mixedLambda_eq_primePowers K g ℓ χ _ Module.finrank_pos]
  refine Eq.trans ?_ (closedPoint_test K L (fun p=>rayWeight K g ℓ χ (p^(finrank K L/p.natDegree))))
  apply Finset.sum_congr rfl;intro p hp
  rw [rayWeight_pow K g ℓ χ ((mem_irreducibleBases_iff K _ _ p).mp hp).1]

end FqMonicThree.TrueL

end

section

/-! The elementary divisor identity and its exact formal logarithmic-derivative consequence. -/
namespace FqMonicThree.TrueL
open Polynomial UniqueFactorizationMonoid FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable (K : Type*) [Field K] [Fintype K]

noncomputable def divMass (f:K[X]) (i:ℕ) : ℕ :=
  ∑t∈monicDegreePolys K i,if t∣f then polyMangoldt K t else 0

theorem divMass_grade (f:K[X]) (hf:f.Monic) (i:ℕ) (hi : 0 < i) :
    divMass K f i = ∑p∈(normalizedFactors f).toFinset,
      if p.natDegree∣i ∧ p^(i/p.natDegree)∣f then p.natDegree else 0 := by
  classical
  let I:=irreducibleBases K i hi
  let F:=(normalizedFactors f).toFinset
  have he : I.filter (fun p => p^(i/p.natDegree)∣f)=
            F.filter (fun p => p.natDegree∣i ∧ p^(i/p.natDegree)∣f) := by
    ext p
    simp only [I,F,Finset.mem_filter,Multiset.mem_toFinset,mem_irreducibleBases_iff,
      Polynomial.mem_normalizedFactors_iff hf.ne_zero]
    constructor
    · rintro ⟨⟨hm,hr,hd⟩,hp⟩
      have hk:=Nat.div_pos (Nat.le_of_dvd hi hd) hr.natDegree_pos
      exact ⟨⟨hr,hm,dvd_trans (dvd_pow_self p hk.ne') hp⟩,hd,hp⟩
    · rintro ⟨⟨hr,hm,_⟩,hd,hp⟩
      exact ⟨⟨hm,hr,hd⟩,hp⟩
  have h:=sum_mangoldt_smul_reindex K i hi (fun t=>if t∣f then (1:ℕ) else 0)
  simp only [nsmul_eq_mul,Nat.cast_id,mul_ite,mul_one,mul_zero] at h
  rw [divMass,h]
  change (∑p∈I,if p^(i/p.natDegree)∣f then p.natDegree else 0)=_
  rw [←Finset.sum_filter,he,Finset.sum_filter]

private theorem count_multiple_set (d c n:ℕ) (hd:0<d) (hc:c*d≤n) :
    ((Finset.Icc 1 n).filter (fun i => d∣i ∧ i/d≤c)).card=c := by
  classical
  have he : ((Finset.Icc 1 n).filter (fun i=>d∣i ∧ i/d≤c))=
      (Finset.Icc 1 c).image (fun a=>a*d) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hi,_⟩,hdi,hc'⟩
      exact ⟨i/d,⟨Nat.div_pos (Nat.le_of_dvd hi hdi) hd,hc'⟩,Nat.div_mul_cancel hdi⟩
    · rintro ⟨a,⟨ha,ha'⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos ha hd,(Nat.mul_le_mul_right d ha').trans hc⟩,
        dvd_mul_left _ _,(Nat.mul_div_cancel a hd).le.trans ha'⟩
  rw [he,Finset.card_image_of_injective _ (fun a b h=>Nat.eq_of_mul_eq_mul_right hd h)]
  simp

theorem sum_divMass (f:K[X]) (hf:f.Monic) :
    ∑i∈Finset.Icc 1 f.natDegree,divMass K f i=f.natDegree := by
  classical
  let F:=(normalizedFactors f).toFinset
  calc
    _=∑i∈Finset.Icc 1 f.natDegree,∑p∈F,
        if p.natDegree∣i ∧ p^(i/p.natDegree)∣f then p.natDegree else 0 :=
      Finset.sum_congr rfl (fun i hi=>divMass_grade K f hf i (Finset.mem_Icc.mp hi).1)
    _=∑p∈F,∑i∈Finset.Icc 1 f.natDegree,
        if p.natDegree∣i ∧ p^(i/p.natDegree)∣f then p.natDegree else 0 := Finset.sum_comm
    _=∑p∈F,(normalizedFactors f).count p • p.natDegree := by
      apply Finset.sum_congr rfl; intro p hp
      obtain ⟨hr,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp hp)
      have hv (a:ℕ) : p^a∣f ↔ a≤(normalizedFactors f).count p := by
        rw [pow_dvd_iff_le_emultiplicity,emultiplicity_eq_count_normalizedFactors hr hf.ne_zero,
          hm.normalize_eq_self]
        exact_mod_cast Iff.rfl
      have hc := natDegree_le_of_dvd ((hv _).mpr le_rfl) hf.ne_zero
      rw [natDegree_pow] at hc
      simp_rw [hv]
      rw [←Finset.sum_filter,Finset.sum_const,count_multiple_set _ _ _ hr.natDegree_pos hc]
    _=_ := (Finset.sum_multiset_map_count _ _).symm.trans (sum_natDegree_normalizedFactors f)

private theorem monic_multiple_weight (d:K[X]) (hd:d.Monic) (n:ℕ) (hdn:d.natDegree≤n) (W:K[X]→ℂ) :
    ∑h∈monicDegreePolys K (n-d.natDegree),W (d*h) =
      ∑f∈(monicDegreePolys K n).filter (fun f=>d∣f),W f := by
  classical
  have he : (monicDegreePolys K (n-d.natDegree)).image (fun h=>d*h)=
      (monicDegreePolys K n).filter (fun f=>d∣f) := by
    ext f; simp only [Finset.mem_image,Finset.mem_filter,mem_monicDegreePolys_iff]
    constructor
    · rintro ⟨h,⟨hm,hh⟩,rfl⟩
      exact ⟨⟨hd.mul hm,by rw [natDegree_mul hd.ne_zero hm.ne_zero,hh];omega⟩,dvd_mul_right _ _⟩
    · rintro ⟨⟨mf,mn⟩,h,hf⟩
      have mh:=hd.of_mul_monic_left (hf ▸ mf)
      refine ⟨h,⟨mh,?_⟩,hf.symm⟩
      rw [hf,natDegree_mul hd.ne_zero mh.ne_zero] at mn
      omega
  rw [←he,Finset.sum_image (fun _ _ _ _ heq=>mul_left_cancel₀ hd.ne_zero heq)]

/-- Exact coefficientwise identity, including the grade n=0. No root bound enters. -/
theorem convolution_exact (w:K[X]→ℂ) (hw:∀d h:K[X],d.Monic→h.Monic→w (d*h)=w d*w h) (n:ℕ) :
    (∑i∈Finset.Icc 1 n,(∑d∈monicDegreePolys K i,(polyMangoldt K d:ℂ)*w d)*
        (∑h∈monicDegreePolys K (n-i),w h)) =
      (n:ℂ)*(∑f∈monicDegreePolys K n,w f) := by
  classical
  have row (i:ℕ) (hi:i∈Finset.Icc 1 n) :
      (∑d∈monicDegreePolys K i,(polyMangoldt K d:ℂ)*w d)*(∑h∈monicDegreePolys K (n-i),w h) =
      ∑f∈monicDegreePolys K n, (divMass K f i:ℂ)*w f := by
    rw [Finset.sum_mul]
    calc
      _=∑d∈monicDegreePolys K i,∑f∈monicDegreePolys K n,
          if d∣f then (polyMangoldt K d:ℂ)*w f else 0 := by
        apply Finset.sum_congr rfl;intro d hd
        obtain ⟨hm,hi'⟩ := (mem_monicDegreePolys_iff K i d).mp hd
        rw [Finset.mul_sum,←Finset.sum_filter]
        calc
          _ = ∑h∈monicDegreePolys K (n-i),(polyMangoldt K d:ℂ)*w (d*h) := by
            apply Finset.sum_congr rfl;intro h hmem
            rw [hw d h hm ((mem_monicDegreePolys_iff K _ h).mp hmem).1,mul_assoc]
          _ = _ := by
            simpa only [hi'] using monic_multiple_weight K d hm n (hi' ▸ (Finset.mem_Icc.mp hi).2)
              (fun f=>(polyMangoldt K d:ℂ)*w f)
      _=_:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro f _
        simp [divMass,Finset.sum_mul,ite_mul]
  calc
    _=∑i∈Finset.Icc 1 n,∑f∈monicDegreePolys K n,(divMass K f i:ℂ)*w f := Finset.sum_congr rfl row
    _=_:=by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro f hf
      obtain ⟨hm,hd⟩:=(mem_monicDegreePolys_iff K n f).mp hf
      rw [←Finset.sum_mul,←Nat.cast_sum,←hd,sum_divMass K f hm]

theorem mixed_log_derivative [DecidableEq K] (g:K[X]) (ℓ:ℕ)
    (χ:((AdjoinRoot g)ˣ × FqMonicThree.Jet.unitsAt K ℓ)→*ℂˣ) (n:ℕ) :
    ∑i∈Finset.Icc 1 n,FqMonicThree.Jet.mixedLambdaAt K g ℓ i χ * rayCoeff K g ℓ χ (n-i) =
       (n:ℂ)*rayCoeff K g ℓ χ n := by
  simp_rw [mixedLambda_eq_monic]
  exact convolution_exact K _ (fun _ _ => rayWeight_mul K g ℓ χ) n

end FqMonicThree.TrueL

end

section

/-! The groups on the geometric and additive-circle routes use the same actual finite quotient
and reciprocal truncation; in particular no conjugation or inverse twists the character. -/
namespace FqMonicThree.TrueL
open Polynomial Module FqMonicThree.Jet FqMonicThree.TracePolynomial GoldbachDesk.Hayes
open scoped BigOperators Classical
variable (K : Type*) [Field K]

noncomputable def geometryRayEquiv (g:K[X]) (ℓ:ℕ) :
    hayesPrincipalGroup g ℓ ≃* ((AdjoinRoot g)ˣ × unitsAt K ℓ) where
  toFun a := (a.val.1,⟨a.val.2,a.property⟩)
  invFun a := ⟨(a.1,a.2.1),a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem geometry_of_mixed (g:K[X]) (ℓ:ℕ) (f:K[X]) (mf:f.Monic) (cf:IsCoprime f g) :
    geometryRayEquiv K g ℓ (hayesPolynomialClass g ℓ f mf cf.symm)=mixedRayAt K ℓ g ⟨f,mf,cf⟩ := by
  have h:=hayesPolynomialClassValues g ℓ f mf cf.symm
  apply Prod.ext
  · apply Units.ext
    exact h.1.trans (residueUnit_val K f g cf).symm
  · apply Subtype.ext
    apply Units.ext
    exact h.2.trans (reciprocalAt_val K ℓ f mf).symm

/-- The function on the geometric closed points is the actual character extended by zero. -/
theorem geometry_closed_points [Fintype K] [DecidableEq K] (g:K[X]) (ℓ:ℕ)
    (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (L:Type*) [Field L] [Fintype L] [Algebra K L]
    [FiniteDimensional K L] [Normal K L] [Algebra.IsSeparable K L] :
    mixedLambdaAt K g ℓ (finrank K L) χ =
      ∑ x:L, let f := (minpoly K x)^(finrank K L / (minpoly K x).natDegree)
        if c : IsCoprime g f then
          (χ (geometryRayEquiv K g ℓ (hayesPolynomialClass g ℓ f
            ((minpoly.monic (IsIntegral.of_finite K x)).pow _) c)):ℂ) else 0 := by
  classical
  rw [mixedLambda_eq_closedPoints K g ℓ χ L]
  apply Finset.sum_congr rfl;intro x _
  dsimp only
  let f:K[X]:=(minpoly K x)^(finrank K L / (minpoly K x).natDegree)
  have mf:f.Monic:=(minpoly.monic (IsIntegral.of_finite K x)).pow _
  change rayWeight K g ℓ χ f=if c:IsCoprime g f then _ else _
  by_cases cf:IsCoprime g f
  · rw [dite_eq_left cf,geometry_of_mixed K g ℓ f mf cf.symm]
    simp [rayWeight,mf,cf.symm]
  · have hc:¬IsCoprime f g:=fun h=>cf h.symm
    simp [rayWeight,cf,hc]

end FqMonicThree.TrueL

end

section

/-! Every sufficiently long monic degree realizes all mixed classes equally often, by an
explicit translation preserving that degree. A nontrivial character therefore gives a polynomial. -/
namespace FqMonicThree.TrueL
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]
variable (g : K[X]) (ℓ : ℕ)
private abbrev G := (AdjoinRoot g)ˣ × unitsAt K ℓ

private def checks (a:G K g ℓ) (f:K[X]) : Prop :=
  AdjoinRoot.mk g f=(a.1:AdjoinRoot g) ∧ classAt K ℓ f.reverse=(a.2.1:TruncAt K ℓ)

private noncomputable def fibre (n:ℕ) (a:G K g ℓ) : Finset K[X] :=
  (monicDegreePolys K n).filter (checks K g ℓ a)

omit [Fintype K] [DecidableEq K] in
private theorem checks_iff (a:G K g ℓ) {f:K[X]} (mf:f.Monic) (cf:IsCoprime f g) :
    checks K g ℓ a f ↔ mixedRayAt K ℓ g ⟨f,mf,cf⟩=a := by
  constructor
  · rintro ⟨h₁,h₂⟩
    apply Prod.ext
    · apply Units.ext
      exact (residueUnit_val K f g cf).trans h₁
    · apply Subtype.ext;apply Units.ext
      exact (reciprocalAt_val K ℓ f mf).trans h₂
  · rintro rfl
    exact ⟨(residueUnit_val K f g cf).symm,(reciprocalAt_val K ℓ f mf).symm⟩

omit [Fintype K] [DecidableEq K] in
private theorem checks_coprime (a:G K g ℓ) {f:K[X]} (h:checks K g ℓ a f) : IsCoprime f g := by
  obtain ⟨t,ht⟩:=AdjoinRoot.mk_surjective (((a.1)⁻¹:(AdjoinRoot g)ˣ):AdjoinRoot g)
  have hd:g∣f*t-1 := AdjoinRoot.mk_eq_mk.mp (by rw [map_mul,map_one,h.1,ht];simp)
  obtain ⟨v,hv⟩:=hd
  exact ⟨t,-v,by linear_combination hv⟩

omit [DecidableEq K] in
private theorem fibre_exists (hg:g.Monic) (n:ℕ) (hn:g.natDegree+ℓ≤n) (a:G K g ℓ) :
    ∃f,f∈fibre K g ℓ n a := by
  obtain ⟨P,hm,hd,h₁,h₂,_⟩:=exactMixedClassSurjection g 1 hg monic_one isCoprime_one_right ℓ n
    (by simpa using hn) ((geometryRayEquiv K g ℓ).symm a)
  exact ⟨P,Finset.mem_filter.mpr ⟨(mem_monicDegreePolys_iff K n P).mpr ⟨hm,hd⟩,h₁,h₂⟩⟩

omit [DecidableEq K] in
private theorem fibre_card_le (hg:g.Monic) (n:ℕ) (hn:g.natDegree+ℓ≤n) (a b:G K g ℓ) :
    (fibre K g ℓ n a).card≤(fibre K g ℓ n b).card := by
  classical
  obtain ⟨P,hP⟩:=fibre_exists K g ℓ hg n hn a
  obtain ⟨Q,hQ⟩:=fibre_exists K g ℓ hg n hn b
  obtain ⟨hP,ap⟩:=Finset.mem_filter.mp hP
  obtain ⟨hQ,aq⟩:=Finset.mem_filter.mp hQ
  obtain ⟨mp,dp⟩:=(mem_monicDegreePolys_iff K n P).mp hP
  obtain ⟨mq,dq⟩:=(mem_monicDegreePolys_iff K n Q).mp hQ
  have dQ:=degree_eq_natDegree mq.ne_zero
  have dP:=degree_eq_natDegree mp.ne_zero
  have he:(Q-P).degree<(n:WithBot ℕ) := by
    have h:=degree_sub_lt_left (p:=Q) (q:=P) (by rw [dQ,dP,dp,dq]) mq.ne_zero (mq.trans mp.symm)
    simpa only [dQ,dq] using h
  apply Finset.card_le_card_of_injOn (fun f=>f+(Q-P)) _ (fun _ _ _ _ h=>add_right_cancel h)
  intro f hf
  obtain ⟨hmem,af⟩:=Finset.mem_filter.mp hf
  obtain ⟨mf,df⟩:=(mem_monicDegreePolys_iff K n f).mp hmem
  have hlt:(Q-P).degree<f.degree := by rw [degree_eq_natDegree mf.ne_zero,df];exact he
  have mf':=mf.add_of_left hlt
  have df':(f+(Q-P)).natDegree=n := (natDegree_add_eq_left_of_degree_lt hlt).trans df
  apply Finset.mem_filter.mpr
  refine ⟨(mem_monicDegreePolys_iff K n _).mpr ⟨mf',df'⟩,?_,?_⟩
  · rw [map_add,map_sub,af.1,aq.1,ap.1];abel
  · change classAt K ℓ ((f+(Q-P)).reflect (f+(Q-P)).natDegree)=_
    have u := af.2
    have v := ap.2
    have w := aq.2
    unfold Polynomial.reverse at u v w
    rw [df] at u;rw [dp] at v;rw [dq] at w
    rw [df',reflect_add,reflect_sub,map_add,map_sub,u,v,w];abel

private theorem char_sum_zero {H : Type*} [CommGroup H] [Fintype H] (χ:H→*ℂˣ)
    (hne:χ≠1) : (∑a:H,(χ a:ℂ))=0 := by
  classical
  obtain ⟨x,hx⟩ : ∃x:H,χ x≠1 := by
    by_contra! h;exact hne (MonoidHom.ext h)
  have hx':(χ x:ℂ)≠1 := fun he=>hx (Units.ext he)
  have h : (χ x:ℂ)*(∑a:H,(χ a:ℂ))=∑a:H,(χ a:ℂ) := by
    rw [Finset.mul_sum]
    have he:=Equiv.sum_comp (Equiv.mulLeft x) (fun y:H=>(χ y:ℂ))
    change (∑i:H,(χ (x*i):ℂ))=_ at he
    simpa only [map_mul,Units.val_mul] using he
  exact (mul_eq_zero.mp (show ((χ x:ℂ)-1)*(∑a:H,(χ a:ℂ))=0 by rw [sub_mul,one_mul,h,sub_self])).resolve_left
    (sub_ne_zero.mpr hx')

theorem rayCoeff_large_zero (hg:g.Monic) (χ:G K g ℓ→*ℂˣ) (hne:χ≠1) (n:ℕ)
    (hn:g.natDegree+ℓ≤n) : rayCoeff K g ℓ χ n=0 := by
  classical
  let : Finite (AdjoinRoot g) := Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  let : Fintype (AdjoinRoot g)ˣ := Fintype.ofFinite _
  have hcard (u:G K g ℓ) : (fibre K g ℓ n u).card=(fibre K g ℓ n 1).card :=
    le_antisymm (fibre_card_le K g ℓ hg n hn u 1) (fibre_card_le K g ℓ hg n hn 1 u)
  calc
    _=∑u:G K g ℓ,∑f∈monicDegreePolys K n,if checks K g ℓ u f then (χ u:ℂ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro f hf
      have mf:=((mem_monicDegreePolys_iff K n f).mp hf).1
      by_cases cf:IsCoprime f g
      · simp_rw [checks_iff K g ℓ _ mf cf]
        simp [rayWeight,mf,cf]
      · have h (u:G K g ℓ) : ¬checks K g ℓ u f:=fun he=>cf (checks_coprime K g ℓ u he)
        simp [rayWeight,cf,h]
    _=∑u:G K g ℓ,((fibre K g ℓ n 1).card:ℂ)*(χ u:ℂ) := by
      apply Finset.sum_congr rfl;intro u _
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←hcard u]
      rfl
    _=0 := by rw [←Finset.mul_sum,char_sum_zero χ hne,mul_zero]

/-- The actual character L polynomial (the coefficients come from the entire monic grade). -/
noncomputable def rayPolynomial (χ:G K g ℓ→*ℂˣ) : ℂ[X] :=
  ∑i∈Finset.range (g.natDegree+ℓ),monomial i (rayCoeff K g ℓ χ i)

theorem rayPolynomial_coeff (hg:g.Monic) (χ:G K g ℓ→*ℂˣ) (hne:χ≠1) (j:ℕ):
    (rayPolynomial K g ℓ χ).coeff j=rayCoeff K g ℓ χ j := by
  classical
  unfold rayPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · exact (rayCoeff_large_zero K g ℓ hg χ hne j
      (Nat.le_of_not_gt (fun t=>hd (Finset.mem_range.mpr t)))).symm

theorem rayPolynomial_degree (hg:g.Monic) (χ:G K g ℓ→*ℂˣ) (hne:χ≠1) :
    (rayPolynomial K g ℓ χ).natDegree ≤ g.natDegree+ℓ-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [rayPolynomial_coeff K g ℓ hg χ hne,
    rayCoeff_large_zero K g ℓ hg χ hne n (by omega)]

end FqMonicThree.TrueL

end

section

/-! Exact Newton sums of the reciprocal roots of the actual polynomial, with minus sign. -/
namespace FqMonicThree.TrueL
open Polynomial FqMonicThree.Jet
open scoped BigOperators Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def linearZero (z:ℂ) : ℂ[X] := 1-Polynomial.C z*Polynomial.X
private noncomputable def polyProd (s:Multiset ℂ) : ℂ[X] := (s.map linearZero).prod
private noncomputable def geom (z:ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n=>z^(n+1))
private noncomputable def poles (s:Multiset ℂ) : PowerSeries ℂ := (s.map geom).sum

private theorem reverse_lin (s:Multiset ℂ) :
    ((s.map (fun z:ℂ=>(X-C z))).prod).reverse=polyProd s := by
  induction s using Multiset.induction with
  | empty => simp [polyProd,reverse]
  | cons a s ih =>
    have ha : (X-C a).reverse=linearZero a := by
      rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one];rfl
    simp only [Multiset.map_cons,Multiset.prod_cons,reverse_mul_of_domain,ha,ih,polyProd]

theorem factor_reciprocal (P:ℂ[X]) (hp:P.coeff 0=1) :
    P=polyProd P.reverse.roots := by
  have htr:P.natTrailingDegree=0 := natTrailingDegree_eq_zero.mpr (Or.inr (hp ▸ one_ne_zero))
  have hd:P.reverse.natDegree=P.natDegree := by rw [reverse_natDegree,htr,Nat.sub_zero]
  have hm:P.reverse.Monic := by
    rw [Monic,reverse_leadingCoeff,trailingCoeff,htr,hp]
  have he: P.reverse.reverse=P := by
    change P.reverse.reflect P.reverse.natDegree=P
    rw [hd]; exact reflect_reflect
  have hf:=(IsAlgClosed.splits P.reverse).eq_prod_roots_of_monic hm
  exact he.symm.trans ((congrArg Polynomial.reverse hf).trans (reverse_lin _))

private theorem geom_identity (z:ℂ) :
    ((linearZero z : ℂ[X]):PowerSeries ℂ) * geom z=PowerSeries.C z := by
  unfold linearZero
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_X,sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n;cases n with
  | zero => simp [geom]
  | succ n =>
    rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
    simp [geom,PowerSeries.coeff_mk,pow_succ,mul_comm]

private theorem deriv_factors (s:Multiset ℂ) :
    PowerSeries.derivative ((polyProd s:ℂ[X]):PowerSeries ℂ)=
      -(poles s)*((polyProd s:ℂ[X]):PowerSeries ℂ) := by
  induction s using Multiset.induction with
  | empty => simp [polyProd,poles]
  | cons a s ih =>
    have ha : PowerSeries.derivative ((linearZero a:ℂ[X]):PowerSeries ℂ)= -PowerSeries.C a := by
      rw [PowerSeries.derivative_coe]
      simp [linearZero]
    have hp : polyProd (a::ₘ s)=linearZero a*polyProd s := by simp [polyProd]
    have hsum:poles (a::ₘ s)=geom a+poles s := by simp [poles]
    rw [hp,hsum,Polynomial.coe_mul,Derivation.leibniz,ha,ih,smul_eq_mul,smul_eq_mul,←geom_identity a]
    ring

private theorem poles_coeff (s:Multiset ℂ) (n:ℕ) :
    PowerSeries.coeff n (poles s) = (s.map (fun a=>a^(n+1))).sum := by
  induction s using Multiset.induction with
  | empty => simp [poles]
  | cons a s ih =>
    have h : poles (a::ₘ s)=geom a+poles s := by simp [poles]
    rw [h,map_add,ih];simp [geom,PowerSeries.coeff_mk]

/-- The multiset of reciprocal roots is intrinsic and includes multiplicities. -/
noncomputable def rayRoots (g:K[X]) (ℓ:ℕ)
    (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) : Multiset ℂ := (rayPolynomial K g ℓ χ).reverse.roots

theorem card_rayRoots (g:K[X]) (hg:g.Monic) (ℓ:ℕ)
    (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (hne:χ≠1) :
    (rayRoots g ℓ χ).card≤g.natDegree+ℓ-1 := by
  exact (card_roots' _).trans ((reverse_natDegree_le _).trans (rayPolynomial_degree K g ℓ hg χ hne))

theorem mixedLambda_roots (g:K[X]) (hg:g.Monic) (ℓ:ℕ)
    (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (hne:χ≠1) (m:ℕ) (hm:0<m) :
    mixedLambdaAt K g ℓ m χ = -((rayRoots g ℓ χ).map (fun z=>z^m)).sum := by
  classical
  let P:=rayPolynomial K g ℓ χ
  let L:PowerSeries ℂ := P
  let Z:PowerSeries ℂ := PowerSeries.mk (fun j=>mixedLambdaAt K g ℓ (j+1) χ)
  let s:=rayRoots g ℓ χ
  have hpc (j:ℕ):P.coeff j=rayCoeff K g ℓ χ j := rayPolynomial_coeff K g ℓ hg χ hne j
  have hp:P.coeff 0=1 := (hpc 0).trans (rayCoeff_zero K g ℓ χ)
  have hl:P=polyProd s:=factor_reciprocal P hp
  have hn:L≠0 := by
    intro hz
    have hh:=congrArg (PowerSeries.coeff (R:=ℂ) 0) hz
    have hl0 : PowerSeries.coeff 0 L=1 := (Polynomial.coeff_coe P 0).trans hp
    rw [hl0,map_zero] at hh;exact one_ne_zero hh
  have hdiff:PowerSeries.derivative L=Z*L := by
    apply PowerSeries.ext;intro n
    rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [L,Z,PowerSeries.coeff_mk,Polynomial.coeff_coe,hpc]
    have e : Finset.Icc 1 (n+1) = Finset.Ico 1 (n+2) := by
      ext x; simp only [Finset.mem_Icc,Finset.mem_Ico];omega
    have hh:=mixed_log_derivative K g ℓ χ (n+1)
    rw [e,Finset.sum_Ico_eq_sum_range] at hh
    simp only [Nat.cast_add,Nat.cast_one] at hh
    rw [mul_comm]
    refine hh.symm.trans ?_
    apply Finset.sum_congr (by congr 1)
    intro j _
    rw [Nat.add_comm 1 j,show n+1-(j+1)=n-j by omega]
  have hdiff':PowerSeries.derivative L= -(poles s)*L := by
    change PowerSeries.derivative (↑P:PowerSeries ℂ)= -(poles s)*↑P
    rw [hl];exact deriv_factors s
  have hid:Z= -(poles s) := mul_right_cancel₀ hn (hdiff.symm.trans hdiff')
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h:=congrArg (PowerSeries.coeff (R:=ℂ) n) hid
  simpa only [Z,PowerSeries.coeff_mk,map_neg,poles_coeff] using h

end FqMonicThree.TrueL

end

section

/-! Elementary spectral sharpening. Applying the shift-minus-b operator kills exactly a chosen
different base; induction on the finite support isolates each wanted exponential, even with repeated
reciprocal roots. No cancellation assumption or asymptotic leading coefficient is required. -/
namespace FqMonicThree.TrueL
open Polynomial FqMonicThree.Jet
open scoped BigOperators Classical

private theorem single_radius (w z:ℂ) (hw:w≠0) {R C:ℝ} (hR:0<R) (N:ℕ)
    (h:∀n,N≤n→‖w*z^n‖≤C*R^n) : ‖z‖≤R := by
  by_contra! hz
  have ht : 1<‖z‖/R := (one_lt_div hR).mpr hz
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C/‖w‖) ht
  let n:=max m N
  have hlow := hm.trans_le (pow_le_pow_right₀ ht.le (le_max_left m N))
  have hup : (‖z‖/R)^n≤C/‖w‖ := by
    apply (le_div_iff₀ (norm_pos_iff.mpr hw)).mpr
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hR n)]
    simpa only [norm_mul,norm_pow,mul_comm] using h n (le_max_right m N)
  exact (not_lt_of_ge hup) hlow

/-- A genuine eventual all-integer power-sum estimate implies the radius estimate, with
arbitrary nonzero weights, not just positive unit weights or distinct unweighted roots. -/
theorem weighted_power_radius (s:Finset ℂ) (a:ℂ) (ha:a∈s) (w:ℂ→ℂ) (hw:w a≠0)
    {R:ℝ} (hR:0<R) {C:ℝ} (hC:0≤C) (N:ℕ)
    (h:∀n,N≤n→‖∑z∈s,w z*z^n‖≤C*R^n) : ‖a‖≤R := by
  classical
  induction s using Finset.strongInductionOn generalizing w C with | _ s ih
  by_cases hs:s={a}
  · subst s
    exact single_radius (w a) a hw hR N (by simpa using h)
  · obtain ⟨b,hb,hb'⟩ : ∃b∈s,b≠a := by
      by_contra! hl
      exact hs ((Finset.Nonempty.subset_singleton_iff ⟨a,ha⟩).mp (Finset.subset_singleton_iff'.mpr hl))
    let v:=fun z=>w z*(z-b)
    have hv : v a≠0 := mul_ne_zero hw (sub_ne_zero.mpr hb'.symm)
    let Z:=fun n:ℕ=>∑z∈s,w z*z^n
    have hop (n:ℕ) : ∑z∈s.erase b,v z*z^n=Z (n+1)-b*Z n := by
      have hz:(v b)*b^n=0 := by simp [v]
      have he:=Finset.add_sum_erase s (fun z=>v z*z^n) hb
      rw [hz,zero_add] at he
      rw [he]
      dsimp only [Z]
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro z _
      simp only [v,pow_succ];ring
    apply ih (s.erase b) (Finset.erase_ssubset hb) (Finset.mem_erase.mpr ⟨hb'.symm,ha⟩) v hv
      (C:=(R+‖b‖)*C) (by positivity)
    intro n hn
    rw [hop]
    calc
      _ ≤ ‖Z (n+1)‖+‖b‖*‖Z n‖ := by rw [←norm_mul];exact norm_sub_le _ _
      _ ≤ C*R^(n+1)+‖b‖*(C*R^n) := add_le_add (h _ (by omega))
        (mul_le_mul_of_nonneg_left (h _ hn) (norm_nonneg _))
      _ = _ := by rw [pow_succ];ring

theorem multiset_power_radius (s:Multiset ℂ) (z:ℂ) (hz:z∈s) {R C:ℝ} (hR:0<R)
    (hC:0≤C) (N:ℕ) (h:∀n,N≤n→‖(s.map (fun a=>a^n)).sum‖≤C*R^n) : ‖z‖≤R := by
  classical
  have hct:(s.count z:ℂ)≠0:=by exact_mod_cast (Multiset.count_pos.mpr hz).ne'
  exact weighted_power_radius s.toFinset z (Multiset.mem_toFinset.mpr hz)
    (fun a=>(s.count a:ℂ)) hct hR hC N (fun n hn=>by
      simpa only [Finset.sum_multiset_map_count,nsmul_eq_mul] using h n hn)

private theorem multiset_power_norm (s:Multiset ℂ) {R:ℝ} (hs:∀z∈s,‖z‖≤R) (n:ℕ) :
    ‖(s.map (fun a=>a^n)).sum‖≤(s.card:ℝ)*R^n := by
  induction s using Multiset.induction with
  | empty=>simp
  | cons a s ih=>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hh := ih (fun z h=>hs z (Multiset.mem_cons_of_mem h))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    calc
      _≤‖a^n‖+‖(s.map (fun z=>z^n)).sum‖ := norm_add_le _ _
      _≤R^n+(s.card:ℝ)*R^n := add_le_add (by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) ha _) hh
      _=_ := by ring

/-- The precise conditional input left to algebraic geometry is only an eventual bound with a
possibly conductor-dependent constant and threshold. It implies the original sharp constant at
every positive extension degree, including integers below that threshold. -/
theorem mixed_sharp_of_eventual {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (g:K[X]) (hg:g.Monic) (ℓ:ℕ) (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (hne:χ≠1)
    (hcoarse:∃C:ℝ,0≤C ∧ ∃N:ℕ,∀n,N≤n→‖mixedLambdaAt K g ℓ n χ‖≤
      C*(Real.sqrt (Fintype.card K:ℝ))^n) :
    ∀m:ℕ,0<m→‖mixedLambdaAt K g ℓ m χ‖≤((g.natDegree+ℓ-1:ℕ):ℝ) *
      Real.sqrt ((Fintype.card K:ℝ)^m) := by
  obtain ⟨C,hC,N,h⟩:=hcoarse
  let R:=Real.sqrt (Fintype.card K:ℝ)
  have hR:0<R := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hb (z:ℂ) (hz:z∈rayRoots g ℓ χ) : ‖z‖≤R := by
    apply multiset_power_radius (rayRoots g ℓ χ) z hz hR hC (max N 1)
    intro n hn
    have hpos:0<n := (le_max_right N 1).trans hn
    simpa only [mixedLambda_roots g hg ℓ χ hne n hpos,norm_neg] using h n ((le_max_left N 1).trans hn)
  intro m hm
  have hsqrt (j:ℕ) : Real.sqrt ((Fintype.card K:ℝ)^j)=R^j := by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  rw [mixedLambda_roots g hg ℓ χ hne m hm,norm_neg,hsqrt]
  exact (multiset_power_norm _ hb m).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_rayRoots g hg ℓ χ hne) (pow_nonneg hR.le m))

end FqMonicThree.TrueL

end

section

/-! The adapter takes only a coarse eventual estimate for actual closed point phases. The
arithmetic, finite fibre reindexing, rationality, exact degree, all reciprocal roots, and constant
sharpening are theorems, not further hypotheses. -/
namespace FqMonicThree.TrueL
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.Jet FqMonicThree.RayApprox
open scoped BigOperators Classical
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]
variable (p:ℕ) [Fact p.Prime] [CharP K p]

noncomputable def geometricMoment (g:K[X]) (ℓ:ℕ) (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (m:ℕ) : ℂ := by
  classical
  if hm : 0<m then
    let : NeZero m:=⟨hm.ne'⟩
    let L:=FiniteField.Extension K p m
    let : Fintype L:=Fintype.ofFinite L
    exact ∑x:L,let f:K[X]:=(minpoly K x)^(m/(minpoly K x).natDegree)
      if h:IsCoprime g f then (χ (geometryRayEquiv K g ℓ (hayesPolynomialClass g ℓ f
        ((minpoly.monic (IsIntegral.of_finite K x)).pow _) h)):ℂ) else 0
  else exact 0

theorem geometricMoment_eq (g:K[X]) (ℓ:ℕ) (χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ) (m:ℕ) (hm:0<m) :
    geometricMoment K p g ℓ χ m=mixedLambdaAt K g ℓ m χ := by
  classical
  let : NeZero m:=⟨hm.ne'⟩
  let L:=FiniteField.Extension K p m
  let : Fintype L:=Fintype.ofFinite L
  have h:=geometry_closed_points K g ℓ χ L
  unfold geometricMoment
  rw [dite_eq_left hm]
  simpa only [L,FiniteField.finrank_extension] using h.symm

/-- Constants may depend on the field, the finite modulus, jet length and character. No effective
onset, no common implied constant, and no information at any prescribed small extension degree
are needed. The conclusion is exactly the analysis-side predicate. -/
theorem hasMixedRootBound_of_geometric_eventual
    (hgeom:∀g:K[X],g.Monic→∀(ℓ:ℕ)(χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ),χ≠1→
      ∃C:ℝ,∀ᶠ m:ℕ in Filter.atTop,‖geometricMoment K p g ℓ χ m‖≤C*Real.sqrt ((Fintype.card K:ℝ)^m)) :
    HasMixedRootBound K := by
  intro g hg ℓ m hm χ hne
  obtain ⟨C,hC⟩:=hgeom g hg ℓ χ hne
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp hC
  apply mixed_sharp_of_eventual g hg ℓ χ hne _ m hm
  refine ⟨max C 0,le_max_right _ _,max N 1,?_⟩
  intro j hj
  have hp : 0<j := (le_max_right N 1).trans hj
  have hh:=hN j ((le_max_left N 1).trans hj)
  rw [geometricMoment_eq K p g ℓ χ j hp] at hh
  have hsq (j:ℕ): Real.sqrt ((Fintype.card K:ℝ)^j)=(Real.sqrt (Fintype.card K:ℝ))^j := by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  rw [hsq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.sqrt_nonneg _) _))

end FqMonicThree.TrueL

end

section

/-! The geometric source need only provide upper estimates on twist counts, not two-sided counts
and not a character estimate. A finite Fourier calculation and the branch-point budget recover
the whole bound, with no uncontrolled uniformity in the class. -/
namespace FqMonicThree.TrueL
open Polynomial Module GoldbachDesk.Hayes FqMonicThree.Jet FqMonicThree.RayApprox
open scoped BigOperators Classical

private noncomputable def countOption {I A:Type*} [Fintype I] (u:I→Option A) (b:Option A) : ℕ :=
  (Finset.univ.filter (fun x=>u x=b)).card

private theorem option_sum {I A:Type*} [Fintype I] [Fintype A] (u:I→Option A) (w:A→ℂ) :
    (∑x:I,(u x).elim 0 w)=∑b:A,(countOption u (some b):ℂ)*w b := by
  classical
  let W:=fun a:Option A=>a.elim 0 w
  have hh:=Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ:Finset I)) (t:=(Finset.univ:Finset (Option A)))
    (g:=u) (fun x _=>Finset.mem_univ _) (fun x=>W (u x))
  refine hh.symm.trans ?_
  have he (b:Option A) : ∑x∈Finset.univ.filter (fun x=>u x=b),W (u x)=(countOption u b:ℂ)*W b := by
    calc
      _=∑_x∈Finset.univ.filter (fun x=>u x=b),W b :=
        Finset.sum_congr rfl (fun x hx=>congrArg W (Finset.mem_filter.mp hx).2)
      _=_ := by simp [countOption,nsmul_eq_mul]
  simp_rw [he]
  simp [Fintype.sum_option,W]

private theorem option_count_total {I A:Type*} [Fintype I] [Fintype A] (u:I→Option A) :
    countOption u none+∑a:A,countOption u (some a)=Fintype.card I := by
  classical
  have hh:=Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset I)) (t:=(Finset.univ:Finset (Option A)))
    (f:=u) (fun x _=>Finset.mem_univ _)
  simpa only [countOption,Fintype.sum_option,Finset.card_univ] using hh.symm

private theorem sum_nontrivial {G:Type*} [CommGroup G] [Fintype G] (χ:G→*ℂˣ) (hne:χ≠1) :
    (∑a:G,(χ a:ℂ))=0 := by
  classical
  obtain ⟨z,hz⟩ : ∃z:G,χ z≠1 := by by_contra! h;exact hne (MonoidHom.ext h)
  have hz':(χ z:ℂ)≠1:=fun he=>hz (Units.ext he)
  have h := Equiv.sum_comp (Equiv.mulLeft z) (fun x:G=>(χ x:ℂ))
  change (∑x:G,(χ (z*x):ℂ))=_ at h
  simp only [map_mul,Units.val_mul,←Finset.mul_sum] at h
  exact (mul_eq_zero.mp (show ((χ z:ℂ)-1)*(∑x:G,(χ x:ℂ))=0 by rw [sub_mul,one_mul,h,sub_self])).resolve_left
    (sub_ne_zero.mpr hz')

/-- A one-sided cap on each complete fibre is enough. The constant is the cap's additive
excess plus the exact number of missing points, and is not multiplied by the number of classes. -/
theorem option_character_from_upper {I G:Type*} [Fintype I] [CommGroup G] [Fintype G]
    (u:I→Option G) (χ:G→*ℂˣ) (hne:χ≠1) (E:ℝ)
    (hcap:∀b:G,(Fintype.card G:ℝ)*(countOption u (some b):ℝ)≤(Fintype.card I:ℝ)+E) :
    ‖∑x:I,(u x).elim 0 (fun b=>(χ b:ℂ))‖≤E+(countOption u none:ℝ) := by
  classical
  let A:=((Fintype.card I:ℝ)+E)/(Fintype.card G:ℝ)
  let t:=fun b:G=>(countOption u (some b):ℝ)
  have hc (b:G):t b≤A := (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α:=G))).mpr
    (by simpa [t,mul_comm] using hcap b)
  have hs : (∑b:G,(t b:ℂ)*(χ b:ℂ)) = -(∑b:G,((A-t b:ℝ):ℂ)*(χ b:ℂ)) := by
    simp only [Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,
      sum_nontrivial χ hne,mul_zero,zero_sub,neg_neg]
  have hm : (countOption u none:ℝ)+∑b:G,t b=(Fintype.card I:ℝ) := by
    dsimp only [t];exact_mod_cast option_count_total u
  have hA:(Fintype.card G:ℝ)*A=(Fintype.card I:ℝ)+E := by
    dsimp only [A];field_simp
  rw [option_sum]
  change ‖∑b:G,(t b:ℂ)*(χ b:ℂ)‖≤_
  rw [hs,norm_neg]
  calc
    _≤∑b:G,‖((A-t b:ℝ):ℂ)*(χ b:ℂ)‖ := norm_sum_le _ _
    _=∑b:G,(A-t b) := Finset.sum_congr rfl (fun b _=>by
      rw [norm_mul,norm_eval_character,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hc b)),mul_one])
    _=_:=by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hA]
      linarith

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

noncomputable def closedClass {L:Type*} [Field L] [Algebra K L] [FiniteDimensional K L] (g:K[X])
    (ℓ m:ℕ) (x:L) : Option (hayesPrincipalGroup g ℓ) := by
  classical
  let f:K[X]:=(minpoly K x)^(m/(minpoly K x).natDegree)
  exact if h:IsCoprime g f then some (hayesPolynomialClass g ℓ f
    ((minpoly.monic (IsIntegral.of_finite K x)).pow _) h) else none

omit [Fintype K] [DecidableEq K] in
theorem bad_closedClass_count {L:Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [Fintype L]
    (g:K[X]) (hg:g.Monic) (ℓ m:ℕ) :
    countOption (closedClass K (L:=L) g ℓ m) none ≤ g.natDegree := by
  classical
  let S:=Finset.univ.filter (fun x:L=>closedClass K g ℓ m x=none)
  have hs: S ⊆ (g.map (algebraMap K L)).roots.toFinset := by
    intro x hx
    have hh:= (Finset.mem_filter.mp hx).2
    have hi:=(minpoly.irreducible (IsIntegral.of_finite K x))
    have hd:minpoly K x ∣ g := by
      by_contra hp
      have hc := (hi.isCoprime_or_dvd g).resolve_right hp
      simp [closedClass,hc.symm.pow_right] at hh
    have hxg : aeval x g=0 := by
      obtain ⟨h,rfl⟩:=hd
      rw [map_mul,minpoly.aeval,zero_mul]
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (Polynomial.map_ne_zero hg.ne_zero)).mpr
    change (g.map (algebraMap K L)).eval x=0
    rw [Polynomial.eval_map_algebraMap];exact hxg
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans (g.card_roots_map_le_natDegree (f:=algebraMap K L)))

variable (p:ℕ) [Fact p.Prime] [CharP K p]

/-- Cardinality of the actual target fibre in the specified degree-m finite extension. -/
noncomputable def geometricClassCount (g:K[X]) (ℓ m:ℕ) (b:hayesPrincipalGroup g ℓ) : ℕ := by
  classical
  if hm:0<m then
    let : NeZero m:=⟨hm.ne'⟩
    let L:=FiniteField.Extension K p m
    let : Fintype L:=Fintype.ofFinite L
    exact countOption (closedClass K (L:=L) g ℓ m) (some b)
  else exact 0

/-- Only an upper twist-count estimate for each individual class, with independent constants
and start times, is needed. The main coefficient is precisely one, times q to the degree. -/
theorem hasMixedRootBound_of_class_upper
    (hgeo:∀g:K[X],g.Monic→∀(ℓ:ℕ)(b:hayesPrincipalGroup g ℓ),
      ∃C:ℝ,∀ᶠ m:ℕ in Filter.atTop,
        (Nat.card (hayesPrincipalGroup g ℓ):ℝ)*(geometricClassCount K p g ℓ m b:ℝ)≤
          (Fintype.card K:ℝ)^m+C*Real.sqrt ((Fintype.card K:ℝ)^m)) : HasMixedRootBound K := by
  apply hasMixedRootBound_of_geometric_eventual K p
  intro g hg ℓ χ hne
  let G:=hayesPrincipalGroup g ℓ
  let : Finite (AdjoinRoot g):=Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  let : Finite (AdjoinRoot (jetModulus K ℓ)):=finiteTruncAt K ℓ
  let : Fintype G:=Fintype.ofFinite _
  choose c h using hgeo g hg ℓ
  let C:=∑b:G,|c b|
  have hc (b:G):c b≤C := (le_abs_self _).trans (Finset.single_le_sum (fun b _=>abs_nonneg (c b)) (Finset.mem_univ b))
  refine ⟨C+g.natDegree,?_⟩
  have hsim : ∀ᶠ m:ℕ in Filter.atTop,∀b:G,
      (Nat.card G:ℝ)*(geometricClassCount K p g ℓ m b:ℝ)≤
        (Fintype.card K:ℝ)^m+c b*Real.sqrt ((Fintype.card K:ℝ)^m) :=
    Filter.eventually_all.mpr h
  filter_upwards [hsim,Filter.eventually_ge_atTop 1] with m hAll hm
  have hm':0<m:=hm
  let : NeZero m:=⟨hm'.ne'⟩
  let L:=FiniteField.Extension K p m
  let : Fintype L:=Fintype.ofFinite L
  let T:=closedClass K (L:=L) g ℓ m
  let e:=geometryRayEquiv K g ℓ
  let w:G→*ℂˣ:=χ.comp e.toMonoidHom
  have hw:w≠1 := by
    intro h
    apply hne;ext x
    have h':=congrArg (fun ξ:G→*ℂˣ => ξ (e.symm x)) h
    change χ (e (e.symm x))=1 at h'
    rw [e.apply_symm_apply] at h'
    exact congrArg Units.val h'
  have hL : (Fintype.card L:ℝ)=(Fintype.card K:ℝ)^m := by
    exact_mod_cast (show Fintype.card L=(Fintype.card K)^m by
      rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K),←Nat.card_eq_fintype_card,FiniteField.finrank_extension])
  let B:=Real.sqrt ((Fintype.card K:ℝ)^m)
  have hCap (b:G) : (Fintype.card G:ℝ)*(countOption T (some b):ℝ)≤(Fintype.card L:ℝ)+C*B := by
    rw [hL,←Nat.card_eq_fintype_card]
    have hcount : geometricClassCount K p g ℓ m b=countOption T (some b) := by
      simp only [geometricClassCount,dite_eq_left hm',T,L]
    rw [←hcount]
    exact (hAll b).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc b) (Real.sqrt_nonneg _)))
  have hsum : geometricMoment K p g ℓ χ m=∑x:L,(T x).elim 0 (fun b=>(w b:ℂ)) := by
    unfold geometricMoment;rw [dite_eq_left hm']
    apply Finset.sum_congr rfl;intro x _
    unfold T closedClass
    by_cases h:IsCoprime g ((minpoly K x)^(m/(minpoly K x).natDegree)) <;> simp [h,w,e]
  rw [hsum]
  have hbad : (countOption T none:ℝ)≤(g.natDegree:ℝ):=by exact_mod_cast bad_closedClass_count K (L:=L) g hg ℓ m
  have hB:1≤B := (Real.one_le_sqrt).mpr (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α:=K)))
  calc
    _ ≤ C*B+(countOption T none:ℝ) := option_character_from_upper T w hw _ hCap
    _ ≤ C*B+(g.natDegree:ℝ)*B := add_le_add le_rfl (hbad.trans (le_mul_of_one_le_right (by positivity) hB))
    _ = _ := by dsimp only [B];ring

end FqMonicThree.TrueL

end
