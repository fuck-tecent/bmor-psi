import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk033

-- FaltScalarPrimeNoBranch
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
theorem ordinate_not_mem_scalar_prime (hc : c≠0) (P : ℚ[X]) (hp : Prime P) :
    (yA (2*g+1) c)∉(Ideal.span ({((algebraMap ℚ[X] (CurveAffineIntegers g c))) P} : Set (CurveAffineIntegers g c))) := by
  intro hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hy
  let e := quadraticAffineIntegralEquiv g c hc
  obtain ⟨q,rfl⟩ := e.surjective z
  have he (A B : ℚ[X]) : e ⟨A,B⟩=((algebraMap ℚ[X] (CurveAffineIntegers g c))) A+((algebraMap ℚ[X] (CurveAffineIntegers g c))) B*(yA (2*g+1) c) := quadraticAffineIntegralEquiv_pair g c hc A B
  have h1 : e ⟨0,1⟩=(yA (2*g+1) c) := by simp only [he,map_zero,map_one,one_mul,zero_add]
  have hh : e ⟨P*q.re,P*q.im⟩=((algebraMap ℚ[X] (CurveAffineIntegers g c))) P*e q := by
    rcases q with ⟨A,B⟩
    simp only [he,map_mul,mul_add,mul_assoc]
  have h := e.injective (h1.trans (hz.trans hh.symm))
  have heq : 1=P*q.im := congrArg QuadraticAlgebra.im h
  exact hp.not_unit (isUnit_iff_exists_inv.mpr ⟨q.im,heq.symm⟩)
theorem scalar_prime_not_over_branch (hc : c≠0) (P : ℚ[X]) (hp : Prime P)
    (hI : (Ideal.span ({((algebraMap ℚ[X] (CurveAffineIntegers g c))) P} : Set (CurveAffineIntegers g c))).IsPrime) : ¬ P∣(((X:ℚ[X])^(2*g+1)+C c)) := by
  intro h
  have hh : (yA (2*g+1) c)*(yA (2*g+1) c)∈Ideal.span ({((algebraMap ℚ[X] (CurveAffineIntegers g c))) P} : Set (CurveAffineIntegers g c)) := by
    rw [←pow_two,yA_sq]
    exact Ideal.mem_span_singleton.mpr (map_dvd ((algebraMap ℚ[X] (CurveAffineIntegers g c))) h)
  exact ordinate_not_mem_scalar_prime g c hc P hp ((hI.mul_mem_iff_mem_or_mem.mp hh).elim id id)
theorem no_scalar_branch_geometric_root {K : Type*} [Field K] [CharZero K]
    (hc : c≠0) (P : ℚ[X]) (hp : Prime P)
    (hI : (Ideal.span ({((algebraMap ℚ[X] (CurveAffineIntegers g c))) P} : Set (CurveAffineIntegers g c))).IsPrime) (a : K)
    (ha : a∈(P.map (Rat.castHom K)).roots) :
    ((X:K[X])^(2*g+1)+C (c:K)).eval a≠0 := by
  intro hz
  have hcP := hp.irreducible.coprime_iff_not_dvd.mpr (scalar_prime_not_over_branch g c hc P hp hI)
  obtain ⟨A,B,hAB⟩ := hcP
  let z := eval₂RingHom (Rat.castHom K) a
  have hP : z P=0 := by
    rw [show z P=(P.map (Rat.castHom K)).eval a by rw [eval_map]; rfl]
    exact (mem_roots (map_ne_zero hp.ne_zero)).mp ha
  have hF : z (((X:ℚ[X])^(2*g+1)+C c))=0 := by
    rw [show z (((X:ℚ[X])^(2*g+1)+C c))=(((((X:ℚ[X])^(2*g+1)+C c))).map (Rat.castHom K)).eval a by rw [eval_map]; rfl]
    simpa only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      show (Rat.castHom K) c=(c:K) from rfl] using hz
  have h := congrArg z hAB
  simp only [map_add,map_mul,map_one,hP,hF,mul_zero,add_zero] at h
  exact zero_ne_one h
end DotFaltMumford
end

-- FaltActualPrimeSplitDistinct
section
open Polynomial
namespace DotFaltMumford
open DotFaltReciprocity DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem affine_prime_split_into_distinct_points (hc : c≠0) (I : Ideal (CurveAffineIntegers g c)) (hI : I.IsPrime)
    (hne : I≠⊥) :
    ∃ T : Multiset (K × K), T.Nodup ∧
      (∀ z∈T,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
      I.map (affineSplitBaseMap g c hc)=
        (T.map (fun z => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2)).prod := by
  classical
  obtain ⟨P,hP,_,hcase⟩ := affine_prime_scalar_or_ordinate g c hc I hI hne
  let Q := P.map (Rat.castHom K)
  have hsep : Q.Separable := hP.irreducible.separable.map
  have hnodup : Q.roots.Nodup := nodup_roots hsep
  rcases hcase with hscalar | ⟨V,hV,hgraph⟩
  · have hb (a : K) : ∃ b : K,b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a := IsAlgClosed.exists_pow_nat_eq _ (by decide : 0<(2:ℕ))
    let y := fun a => (hb a).choose
    have hy (a : K) : (y a)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a := (hb a).choose_spec
    let A := Q.roots.map (fun a => (a,y a))
    let B := Q.roots.map (fun a => (a,-y a))
    have hPos : ∀ a∈Q.roots,y a≠0 := by
      intro a ha ha0
      have hn := no_scalar_branch_geometric_root g c hc P hP (hscalar ▸ hI) a ha
      exact hn (by rw [←hy,ha0]; simp)
    have hnA : A.Nodup := Multiset.Nodup.map (fun _ _ h => congrArg Prod.fst h) hnodup
    have hnB : B.Nodup := Multiset.Nodup.map (fun _ _ h => congrArg Prod.fst h) hnodup
    have hd : Disjoint A B := by
      apply Multiset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨b,hb,hEq⟩ := Multiset.mem_map.mp hw
      have hab := congrArg Prod.fst hEq
      change b=a at hab
      subst b
      have hh := congrArg Prod.snd hEq
      change -y a=y a at hh
      exact hPos a ha (by linear_combination (-(1/2:K)) * hh)
    refine ⟨A+B,Multiset.nodup_add.mpr ⟨hnA,hnB,hd⟩,?_,?_⟩
    · intro z hz
      rcases Multiset.mem_add.mp hz with ha|hb
      · obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp ha
        exact hy a
      · obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hb
        simpa only [neg_sq] using hy a
    · rw [hscalar,affine_split_map_scalar]
      change Ideal.span ({AdjoinRoot.of (X^2-C (((X:K[X])^(2*g+1)+C (c:K)))) Q} : Set (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))))=_
      rw [affine_split_content_span (((X:K[X])^(2*g+1)+C (c:K))) Q hsep.ne_zero (IsAlgClosed.splits _) y
        (fun a _ => hy a) (fun a _ => affine_odd_curve_simple_branch (2*g+1) (c:K) a (by omega) (by exact_mod_cast hc))]
      simp only [A,B,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_apply,Multiset.prod_map_mul]
  · let W := V.map (Rat.castHom K)
    have hd : Q∣(((X:K[X])^(2*g+1)+C (c:K)))-W^2 := by
      have h := map_dvd (Polynomial.mapRingHom (Rat.castHom K)) hV
      change Q∣(((((X:ℚ[X])^(2*g+1)+C c))-V^2).map (Rat.castHom K)) at h
      simpa only [Polynomial.map_sub,Polynomial.map_add,
        Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,show (Rat.castHom K) c=(c:K) from rfl] using h
    refine ⟨Q.roots.map (fun a => (a,-W.eval a)),
      Multiset.Nodup.map (fun _ _ h => congrArg Prod.fst h) hnodup,?_,?_⟩
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
      exact split_separable_primitive_point_lies_on_curve (((X:K[X])^(2*g+1)+C (c:K))) Q W hsep.ne_zero hd ha
    · rw [hgraph,affine_split_map_primitive]
      simpa only [Multiset.map_map,Function.comp_apply] using
        split_separable_primitive_ideal (((X:K[X])^(2*g+1)+C (c:K))) Q W hsep (IsAlgClosed.splits _) hd
end DotFaltMumford
end

-- FaltGeometricPointIdealInjective
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltReciprocity
open DotFaltOverlap DotFaltInvolution
variable {K : Type*} [Field K]
theorem geometric_point_ideal_injective_on_curve (f : K[X]) (a b s t : K)
    (ha : b^2=f.eval a) (hs : t^2=f.eval s)
    (h : contentPointIdeal f a b=contentPointIdeal f s t) :
    (a,b)=(s,t) := by
  have hx : x f-k f a ∈ contentPointIdeal f a b :=
    (show Ideal.span {x f-k f a}≤contentPointIdeal f a b from le_sup_left) (Ideal.subset_span (by simp))
  have hy : y f-k f b ∈ contentPointIdeal f a b :=
    (show Ideal.span {y f-k f b}≤contentPointIdeal f a b from le_sup_right) (Ideal.subset_span (by simp))
  rw [h,←geometric_point_ideal_kernel f s t hs] at hx hy
  let E := geometricPointEval f s t hs
  change E (x f-k f a)=0 at hx
  change E (y f-k f b)=0 at hy
  have hX : E (x f)=s := mapChart_x f _ _ _ _
  have hY : E (y f)=t := mapChart_y f _ _ _ _
  have hK (r : K) : E (k f r)=r := mapChart_k f _ _ _ _ _
  rw [map_sub,hX,hK,sub_eq_zero] at hx
  rw [map_sub,hY,hK,sub_eq_zero] at hy
  exact Prod.ext hx.symm hy.symm
theorem nodup_geometric_ideal_multiset (f : K[X]) (T : Multiset (K × K)) (hT : T.Nodup)
    (hcurve : ∀ z∈T,z.2^2=f.eval z.1) :
    (T.map (fun z => contentPointIdeal f z.1 z.2)).Nodup := by
  apply (Multiset.nodup_map_iff_of_inj_on fun z hz w hw he =>
    geometric_point_ideal_injective_on_curve f z.1 z.2 w.1 w.2 (hcurve z hz) (hcurve w hw) he).mpr
  exact hT
end DotFaltReciprocity
end

-- FaltActualPrimeMultiplicitySplit
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltReciprocity DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance [Fact (c≠0)] : IsDedekindDomain (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) :=
  DotFaltGeometricIntegral.geometric_affine_dedekind (2*g+1) (c:K) (by exact_mod_cast (Fact.out : c≠0))
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_prime_multiplicity_unchanged_by_splitting [Fact (c≠0)]
    (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) (a b : K) (hab : b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a) :
    let j := affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)
    let Q := contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b
    letI : DecidableEq (Ideal (CurveAffineIntegers g c)) := Classical.decEq _
    letI : DecidableEq (Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := Classical.decEq _
    (normalizedFactors (I.map j)).count Q=(normalizedFactors I).count (Q.comap j) := by
  classical
  intro j Q
  have step (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
      ∃ M : Multiset (Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))), P.map j=M.prod ∧ (∀ p∈M,Prime p) ∧ M.Nodup := by
    obtain ⟨T,hT,hCurve,hProd⟩ := affine_prime_split_into_distinct_points (K:=K) g c
      (Fact.out : c≠0) P (Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hP)) hP.ne_zero
    let f : K × K → Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) := fun z => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2
    let N : Multiset (Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := T.map f
    have hprod' : P.map j=N.prod := hProd
    have hnodup : N.Nodup := nodup_geometric_ideal_multiset (((X:K[X])^(2*g+1)+C (c:K))) T hT hCurve
    refine ⟨N,hprod',?_,hnodup⟩
    intro p hp
    change p ∈ T.map f at hp
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hp
    change Prime (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2)
    exact prime_geometric_point_ideal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2 (hCurve z hz)
  let M : Ideal (CurveAffineIntegers g c) → Multiset (Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := fun P => if hP : Prime P then (step P hP).choose else 0
  have hM (P : Ideal (CurveAffineIntegers g c)) (hp : P∈normalizedFactors I) :
      P.map j=(M P).prod ∧ (∀ p∈M P,Prime p) ∧ (M P).Nodup := by
    have hP : Prime P := prime_of_normalized_factor _ hp
    simpa only [M,dif_pos hP] using (step P hP).choose_spec
  exact normalizedFactors_ideal_map_count_eq j I hI M (fun P hp => (hM P hp).1)
    (fun P hp => (hM P hp).2.1) (fun P hp => (hM P hp).2.2) Q
    (prime_geometric_point_ideal (((X:K[X])^(2*g+1)+C (c:K))) a b hab)
end DotFaltMumford
end

-- FaltActualSectionMultiplicityTags
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) :=
  DotFaltGeometricIntegral.geometric_affine_dedekind (2*g+1) (c:K) (by exact_mod_cast (Fact.out : c≠0))
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_section_tags_count_affine_prime
    (D A B : ℚ[X]) (y : K → K)
    (hD : D.map (Rat.castHom K)≠0) (hcop : IsCoprime (A.map (Rat.castHom K)) (B.map (Rat.castHom K)))
    (hN : (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))≠0)
    (hy : ∀ z∈(D.map (Rat.castHom K)).roots,(y z)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z)
    (hI : (Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c)))≠⊥) :
    let j := affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)
    let I := Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c))
    let N := (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))
    ∃ W : K[X], (∀ z,N.eval z=0 → (B.map (Rat.castHom K)).eval z≠0 ∧ W.eval z=(A.map (Rat.castHom K)).eval z/(B.map (Rat.castHom K)).eval z) ∧
      ∀ a b : K,b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a →
        let Q := contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b
        letI : DecidableEq (Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := Classical.decEq _
        letI : DecidableEq (Ideal (CurveAffineIntegers g c)) := Classical.decEq _
        ((N.roots.map (fun z => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z (-W.eval z)))+
          ((D.map (Rat.castHom K)).roots.map (fun z => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z (y z)))+
          ((D.map (Rat.castHom K)).roots.map (fun z => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z (-y z)))).count Q =
          (normalizedFactors I).count (Q.comap j) := by
  classical
  intro j I N
  have hcK : (c:K)≠0 := by exact_mod_cast (Fact.out : c≠0)
  have hh (z : K) : ((((X:K[X])^(2*g+1)+C (c:K)))).eval z=0 → ((((X:K[X])^(2*g+1)+C (c:K)))).derivative.eval z≠0 :=
    affine_odd_curve_simple_branch (2*g+1) (c:K) z (by omega) hcK
  obtain ⟨W,hW,hWf⟩ := full_section_normalizedFactors_exact (((X:K[X])^(2*g+1)+C (c:K))) (D.map (Rat.castHom K)) (A.map (Rat.castHom K))
    (B.map (Rat.castHom K)) y hD hcop hN (IsAlgClosed.splits _) (IsAlgClosed.splits _) hh hy
  refine ⟨W,hW,?_⟩
  intro a b hab Q
  have hc := actual_prime_multiplicity_unchanged_by_splitting g c I hI a b hab
  let w : (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) := AdjoinRoot.of (X ^ 2 - C (((X:K[X])^(2*g+1)+C (c:K)))) (D.map (Rat.castHom K) * A.map (Rat.castHom K)) +
    AdjoinRoot.of (X ^ 2 - C (((X:K[X])^(2*g+1)+C (c:K)))) (D.map (Rat.castHom K) * B.map (Rat.castHom K)) * DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K)))
  let p : (CurveAffineIntegers g c) := algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)
  let q : (CurveAffineIntegers g c) := algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)
  let Y : (CurveAffineIntegers g c) := yA (2*g+1) c
  have hp : j p=AdjoinRoot.of (X^2-C (((X:K[X])^(2*g+1)+C (c:K)))) (D.map (Rat.castHom K) * A.map (Rat.castHom K)) := by
    simpa only [Polynomial.map_mul] using affine_split_map_coeff (K:=K) g c (Fact.out : c≠0) (D*A)
  have hq : j q=AdjoinRoot.of (X^2-C (((X:K[X])^(2*g+1)+C (c:K)))) (D.map (Rat.castHom K) * B.map (Rat.castHom K)) := by
    simpa only [Polynomial.map_mul] using affine_split_map_coeff (K:=K) g c (Fact.out : c≠0) (D*B)
  have hY : j Y=DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K))) := affine_split_map_ordinate (K:=K) g c (Fact.out : c≠0)
  have hw : j (p+q*Y)=w := by
    calc
      _ = j p+j (q*Y) := map_add j _ _
      _ = j p+j q*j Y := congrArg (fun z => j p+z) (map_mul j _ _)
      _ = w := congrArg₂ (fun a b => a+b) hp (congrArg₂ (· * ·) hq hY)
  have hm : I.map j=Ideal.span ({w} : Set (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := by
    change (Ideal.span ({p+q*Y} : Set (CurveAffineIntegers g c))).map j=_
    rw [Ideal.map_span,Set.image_singleton,hw]
  change (normalizedFactors (I.map j)).count Q=(normalizedFactors I).count (Q.comap j) at hc
  rw [hm] at hc
  exact (congrArg (Multiset.count Q) hWf).symm.trans hc
end DotFaltMumford
end

-- FaltBoundedSectionJetsPole
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
theorem choose_bounded_section_with_jets_and_pole
    {K R ι : Type*} [Field K] [CommRing R] [Fintype ι]
    (g m : ℕ) (e : K[X] →+* R) (y : R)
    (hcoord : ∀ a : R, ∃ A B : K[X], a=e A+e B*y)
    (I : ι → Ideal R) (n : ι → ℕ) (P : ι → K[X])
    (hcop : Pairwise (Function.onFun IsCoprime I))
    (hjets : ∀ i, ∃ a : R, a ∈ I i^n i ∧ a ∉ I i^(n i+1))
    (hm : ∀ i, (P i).Monic) (hP : ∀ i,e (P i)∈I i)
    (hD : 0<∑ i,(P i).natDegree*(n i+1))
    (hlarge : 2*(∑ i,(P i).natDegree*(n i+1))+(2*g+1)≤m) :
    ∃ A B : K[X], sectionPoleWeight g A B=m ∧
      ∀ i, e A+e B*y∈I i^n i ∧ e A+e B*y∉I i^(n i+1) := by
  classical
  let q := ∏ i,(P i)^(n i+1)
  have hq : q.Monic := monic_prod_of_monic _ _ (fun i _ => (hm i).pow _)
  have hqD : q.natDegree=∑ i,(P i).natDegree*(n i+1) := by
    exact (natDegree_prod_of_monic (s:=Finset.univ) (f:=fun i => (P i)^(n i+1)) (fun i _ => (hm i).pow _)).trans
      (Finset.sum_congr rfl (fun i _ => by rw [natDegree_pow,Nat.mul_comm]))
  have hq1 : q≠1 := by intro h; rw [h,natDegree_one] at hqD; omega
  have hqI (i : ι) : e q∈I i^(n i+1) := by
    have hd : (P i)^(n i+1)∣q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨w,hw⟩ := hd
    rw [hw,map_mul,map_pow,mul_comm]
    exact (I i^(n i+1)).mul_mem_left _ (Ideal.pow_mem_pow (hP i) _)
  obtain ⟨u,hu⟩ := choose_exact_ideal_power_jets I n hcop hjets
  obtain ⟨A,B,hab⟩ := hcoord u
  rw [hab] at hu
  obtain ⟨A',B',hA',hB',hjet⟩ := section_modByMonic_preserves_jets e y A B q hq hq1 I n hqI hu
  obtain ⟨A'',B'',hA,hB,hpole⟩ := section_add_annihilator_prescribe_pole g m q A' B' hq hA' hB'
    (by rw [hqD]; exact hlarge)
  refine ⟨A'',B'',hpole,?_⟩
  obtain ⟨A₀,ha⟩ := hA
  obtain ⟨B₀,hb⟩ := hB
  have he : (e A''+e B''*y)-(e A'+e B'*y)=e q*(e A₀+e B₀*y) := by
    have ha' := congrArg e ha
    have hb' := congrArg e hb
    simp only [map_sub,map_mul] at ha' hb'
    linear_combination ha'+y*hb'
  intro i
  have hdiff : (e A''+e B''*y)-(e A'+e B'*y)∈I i^(n i+1) := by
    rw [he,mul_comm]
    exact (I i^(n i+1)).mul_mem_left _ (hqI i)
  have hl := Ideal.pow_le_pow_right (Nat.le_succ (n i)) hdiff
  refine ⟨?_,?_⟩
  · simpa only [sub_add_cancel] using (I i^n i).add_mem hl (hjet i).1
  · intro hh
    exact (hjet i).2 (by simpa only [sub_sub_cancel] using (I i^(n i+1)).sub_mem hh hdiff)
end DotFaltIncidence
end

-- FaltDedekindExactMoving
section
open Polynomial
namespace DotFaltIncidence
theorem dedekind_exact_ideal_power {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) (hI0 : I≠⊥) (hItop : I≠⊤) (n : ℕ) :
    ∃ a : R, a ∈ I^n ∧ a ∉ I^(n+1) := by
  have hi : I ≠ (0 : Ideal R) := by simpa only [Ideal.zero_eq_bot] using hI0
  have hne : I^n ≠ I^(n+1) := by
    intro he
    have hmul : I^n*1=I^n*I := by simpa only [mul_one,←pow_succ] using he
    have h1 : (1:Ideal R)=I := mul_left_cancel₀ (pow_ne_zero n hi) hmul
    exact hItop (by simpa only [Ideal.one_eq_top] using h1.symm)
  by_contra! hh
  exact hne (le_antisymm (fun a ha => hh a ha) (Ideal.pow_le_pow_right (Nat.le_succ n)))
theorem minpoly_annihilator_for_point
    {K R L : Type*} [Field K] [CommRing R] [Field L] [Algebra K L]
    [FiniteDimensional K L] (e : K[X] →+* R) (ev : R →+* L) (x : L)
    (hev : ∀ p, ev (e p)=aeval x p) :
    ∃ P : K[X], P.Monic ∧ P.natDegree≤Module.finrank K L ∧ e P ∈ RingHom.ker ev := by
  refine ⟨minpoly K x,minpoly.monic (Algebra.IsIntegral.isIntegral x),minpoly.natDegree_le (A := K) x,?_⟩
  rw [RingHom.mem_ker,hev]
  exact minpoly.aeval K x
end DotFaltIncidence
end

-- FaltDedekindSignedJets
section
open Polynomial
open scoped BigOperators
namespace DotFaltIncidence
theorem dedekind_sections_equal_pole_signed_jets
    {K R ι : Type*} [Field K] [CommRing R] [IsDedekindDomain R] [Fintype ι]
    (g m : ℕ) (e : K[X] →+* R) (y : R)
    (hcoord : ∀ t : R, ∃ A B : K[X], t=e A+e B*y)
    (I : ι → Ideal R) (n d : ι → ℕ) (P : ι → K[X])
    (hcop : Pairwise (Function.onFun IsCoprime I))
    (hzero : ∀ i,I i≠⊥) (htop : ∀ i,I i≠⊤)
    (hP : ∀ i,e (P i)∈I i) (hm : ∀ i,(P i).Monic)
    (hn : 0<∑ i,(P i).natDegree*(n i+1))
    (hd : 0<∑ i,(P i).natDegree*(d i+1))
    (hlarge : 2*(∑ i,(P i).natDegree*(max (n i) (d i)+1))+(2*g+1)≤m) :
    ∃ A B C D : K[X], sectionPoleWeight g A B=m ∧ sectionPoleWeight g C D=m ∧
      (∀ i,e A+e B*y∈I i^n i ∧ e A+e B*y∉I i^(n i+1)) ∧
      (∀ i,e C+e D*y∈I i^d i ∧ e C+e D*y∉I i^(d i+1)) := by
  have hs (q : ι → ℕ) (hq : ∀ i, q i≤max (n i) (d i)) :
      (∑ i,(P i).natDegree*(q i+1))≤∑ i,(P i).natDegree*(max (n i) (d i)+1) :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.succ_le_succ (hq i))
  have hn' := hs n (fun i => le_max_left _ _)
  have hd' := hs d (fun i => le_max_right _ _)
  obtain ⟨A,B,hab,hAB⟩ := choose_bounded_section_with_jets_and_pole g m e y hcoord I n P
    hcop (fun i => dedekind_exact_ideal_power _ (hzero i) (htop i) _) hm hP hn (by omega)
  obtain ⟨C,D,hcd,hCD⟩ := choose_bounded_section_with_jets_and_pole g m e y hcoord I d P
    hcop (fun i => dedekind_exact_ideal_power _ (hzero i) (htop i) _) hm hP hd (by omega)
  exact ⟨A,B,C,D,hab,hcd,hAB,hCD⟩
end DotFaltIncidence
end

-- FaltBoundedMovingResidueDraft
section
open Polynomial Set
namespace DotFaltMumford
private theorem quadratic_nonzero_of_not_all_zero {L : Type*} [CommRing L]
    (a b e : L) (h : ¬ (a=0 ∧ b=0 ∧ e=0)) :
    (C a + C b * X + C e * X^2 : L[X]) ≠ 0 := by
  intro hz
  apply h
  have h₀ := congrArg (fun p : L[X] => p.coeff 0) hz
  have h₁ := congrArg (fun p : L[X] => p.coeff 1) hz
  have h₂ := congrArg (fun p : L[X] => p.coeff 2) hz
  exact ⟨by simpa [coeff_add,coeff_C_mul,coeff_X_pow] using h₀,
    by simpa [coeff_add,coeff_C_mul,coeff_X_pow] using h₁,
    by simpa [coeff_add,coeff_C_mul,coeff_X_pow] using h₂⟩
theorem moving_complement_residue_quadratic_ne_zero
    (p f u v q : ℚ[X]) [Fact (Irreducible p)]
    (hf : Squarefree f) (h : f-v^2=u*q) :
    (C (AdjoinRoot.mk p q) + C (-(2:AdjoinRoot p) * AdjoinRoot.mk p v) * X +
      C (-AdjoinRoot.mk p u) * X^2 : (AdjoinRoot p)[X]) ≠ 0 := by
  apply quadratic_nonzero_of_not_all_zero
  rintro ⟨hq,hv,hu⟩
  have htwo : (2 : AdjoinRoot p) ≠ 0 := by
    letI : CharZero (AdjoinRoot p) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot p)).injective
    exact two_ne_zero
  have hv' : AdjoinRoot.mk p v = 0 :=
    (mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr htwo)
  have hu' : AdjoinRoot.mk p u = 0 := neg_eq_zero.mp hu
  exact (Fact.out : Irreducible p).not_isUnit
    (squarefree_complement_common_unit f u v q p hf h
      (AdjoinRoot.mk_eq_zero.mp hu') (AdjoinRoot.mk_eq_zero.mp hq)
      (AdjoinRoot.mk_eq_zero.mp hv'))
theorem moving_complement_bad_parameters_finite
    (p f u v q : ℚ[X]) [Fact (Irreducible p)]
    (hf : Squarefree f) (h : f-v^2=u*q) :
    Set.Finite {t : ℚ | p ∣ q-2*C t*v-(C t)^2*u} := by
  let J : (AdjoinRoot p)[X] :=
    C (AdjoinRoot.mk p q) + C (-(2:AdjoinRoot p) * AdjoinRoot.mk p v) * X +
      C (-AdjoinRoot.mk p u) * X^2
  let i : ℚ →+* AdjoinRoot p := algebraMap ℚ (AdjoinRoot p)
  have hJ : J ≠ 0 := moving_complement_residue_quadratic_ne_zero p f u v q hf h
  have hFin := (finite_setOfPred_isRoot hJ).preimage i.injective.injOn
  apply hFin.subset
  intro t ht
  change J.IsRoot (i t)
  rw [IsRoot.def]
  have hz : AdjoinRoot.mk p (q-2*C t*v-(C t)^2*u) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr ht
  have hC : AdjoinRoot.mk p (C t) = i t := rfl
  simp only [map_sub,map_mul,map_pow,map_ofNat,hC] at hz
  simp only [J,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  linear_combination hz
theorem exists_moving_complement_avoiding_factors
    (s : Finset ℚ[X]) (hs : ∀ p ∈ s, Irreducible p)
    (f u v q : ℚ[X]) (hf : Squarefree f) (h : f-v^2=u*q) :
    ∃ t : ℚ, ∀ p ∈ s, ¬ p ∣ q-2*C t*v-(C t)^2*u := by
  let bad (p : ℚ[X]) : Set ℚ := {t | p ∣ q-2*C t*v-(C t)^2*u}
  have hbad : (⋃ p ∈ (↑s : Set ℚ[X]), bad p).Finite :=
    s.finite_toSet.biUnion (fun p hp => by
      letI : Fact (Irreducible p) := ⟨hs p hp⟩
      exact moving_complement_bad_parameters_finite p f u v q hf h)
  by_contra! hn
  apply (Set.infinite_univ : (Set.univ : Set ℚ).Infinite).not_finite
  apply hbad.subset
  intro t _
  obtain ⟨p,hp,hp'⟩ := hn t
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,hp'⟩⟩
end DotFaltMumford
end

-- FaltAffinePrimeOrdinateClassDraft
section
open Polynomial
open scoped nonZeroDivisors Classical
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem primitiveAffineClass_ordinate_congr (hc : c ≠ 0) (p v w : ℚ[X])
    (h : p ∣ v-w) :
    ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p v) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p w) := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have hh : i p ∣ i v-i w := by
    simpa only [map_sub] using map_dvd i h
  have he : primitiveAffineIdeal g c p v = primitiveAffineIdeal g c p w := by
    simpa only [primitiveAffineIdeal, add_comm] using
      mumford_span_congr_of_dvd (i p) y (i v) (i w) hh
  exact congrArg ClassGroup.mk0 (Subtype.ext he)
set_option maxHeartbeats 1200000 in
theorem primitiveAffineClass_neg_ordinate (hc : c ≠ 0) (p v : ℚ[X])
    (hp : p ≠ 0) (hv : p ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) :
    ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p (-v)) =
      (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p v))⁻¹ := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let e := quadraticAffineIntegralEquiv g c hc
  have hi : i p ≠ 0 := by
    intro H
    have hh : e (⟨p,0⟩ : CurveReducedPairs g c) = i p := by
      simpa only [map_zero,zero_mul,add_zero] using quadraticAffineIntegralEquiv_pair g c hc p 0
    have hz : e (⟨p,0⟩ : CurveReducedPairs g c) = e 0 :=
      hh.trans (H.trans (map_zero e).symm)
    exact hp (congrArg QuadraticAlgebra.re (e.injective hz))
  obtain ⟨q,hq⟩ := hv
  have ho := primitiveAffineIdeal_opposite_mul g c p v q hf hq
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  refine ⟨i p,hi,?_⟩
  change primitiveAffineIdeal g c p (-v) * primitiveAffineIdeal g c p v =
    Ideal.span {i p}
  exact (mul_comm (primitiveAffineIdeal g c p (-v)) (primitiveAffineIdeal g c p v)).trans ho
theorem primitiveAffineClass_common_prime_sign (hc : c ≠ 0)
    (p u U v V : ℚ[X]) (hp : Prime p) (hpu : p ∣ u) (hpU : p ∣ U)
    (hv : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hV : U ∣ (((X : ℚ[X])^(2*g+1)+C c))-V^2) (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) :
    (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p v) =
       ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p V)) ∨
    (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p v) =
       (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p V))⁻¹) := by
  have hvp := dvd_trans hpu hv
  have hVp := dvd_trans hpU hV
  rcases ordinate_sign_of_common_prime hp hvp hVp with he|he
  · exact Or.inl (primitiveAffineClass_ordinate_congr g c hc p v V he)
  · have hneg : p ∣ v-(-V) := by simpa only [sub_neg_eq_add] using he
    exact Or.inr ((primitiveAffineClass_ordinate_congr g c hc p v (-V) hneg).trans
      (primitiveAffineClass_neg_ordinate g c hc p V hp.ne_zero hVp hf))
end
end DotFaltMumford
end

-- FaltMovedComplementClass
section
open Polynomial
noncomputable section
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
def movedOrdinate (u v : ℚ[X]) (t : ℚ) : ℚ[X] := v + C t*u
def movedComplement (u v q₀ : ℚ[X]) (t : ℚ) : ℚ[X] :=
  q₀ - 2*C t*v - (C t)^2*u
theorem moved_complement_exact (u v q₀ : ℚ[X]) (t : ℚ)
    (h : (((X : ℚ[X])^(2*g+1)+C c))-v^2=u*q₀) :
    (((X : ℚ[X])^(2*g+1)+C c))-(movedOrdinate u v t)^2 = u*movedComplement u v q₀ t := by
  unfold movedOrdinate movedComplement
  linear_combination h
theorem moved_ordinate_degree (u v : ℚ[X]) (t : ℚ)
    (hu : u.natDegree ≤ g) (hv : v.natDegree ≤ g) :
    (movedOrdinate u v t).natDegree ≤ g := by
  apply natDegree_add_le_of_degree_le hv
  calc
    (C t*u).natDegree ≤ (C t).natDegree + u.natDegree := natDegree_mul_le
    _ ≤ g := by rw [natDegree_C,zero_add]; exact hu
theorem moved_complement_preserves_class (hc : c ≠ 0) (u v q₀ : ℚ[X]) (t : ℚ)
    (hu₀ : u ≠ 0) (htu : u.natDegree ≤ g) (htv : v.natDegree ≤ g)
    (h : (((X : ℚ[X])^(2*g+1)+C c))-v^2=u*q₀) :
    let q := movedComplement u v q₀ t
    let w := movedOrdinate u v t
    (((X : ℚ[X])^(2*g+1)+C c))-w^2=u*q ∧ q ≠ 0 ∧ q.natDegree+u.natDegree=2*g+1 ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q (-w)) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) := by
  dsimp only
  let q := movedComplement u v q₀ t
  let w := movedOrdinate u v t
  have hE : (((X : ℚ[X])^(2*g+1)+C c))-w^2=u*q := moved_complement_exact g c u v q₀ t h
  have hFd : ((((X : ℚ[X])^(2*g+1)+C c))).natDegree = 2*g+1 := natDegree_X_pow_add_C
  have hWd : (w^2).natDegree < ((((X : ℚ[X])^(2*g+1)+C c))).natDegree := by
    have hW : w.natDegree ≤ g := moved_ordinate_degree g u v t htu htv
    have hW' : (w^2).natDegree ≤ 2*w.natDegree := natDegree_pow_le
    rw [hFd]
    omega
  have hD : ((((X : ℚ[X])^(2*g+1)+C c))-w^2).natDegree = 2*g+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt hWd).trans hFd
  have hq : q ≠ 0 := by
    intro hz
    rw [hE,hz,mul_zero,natDegree_zero] at hD
    omega
  have hdeg : q.natDegree+u.natDegree=2*g+1 := by
    rw [hE,natDegree_mul hu₀ hq] at hD
    omega
  refine ⟨hE,hq,hdeg,?_⟩
  have hSq : Squarefree (((X : ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree _ c (by omega) hc
  have hvw : u ∣ w-v := by
    change u ∣ v+C t*u-v
    refine ⟨C t,?_⟩
    ring
  exact (cantor_complement_class_eq g c hc u w q hq hSq hE).symm.trans
    (primitiveAffineClass_ordinate_congr g c hc u w v hvw)
end DotFaltMumford
end
end

-- FaltActualBoundedMumfordMoving
section
open Polynomial UniqueFactorizationMonoid
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem bounded_moving_representative (hc : c ≠ 0) (b : ℚ[X]) (hb : b ≠ 0)
    (γ : ClassGroup (CurveAffineIntegers g c)) :
    ∃ q w : ℚ[X], q.Monic ∧ q.natDegree ≤ 2*g+1 ∧ w.natDegree ≤ g ∧
      q ∣ (((X : ℚ[X])^(2*g+1)+C c))-w^2 ∧ IsCoprime q b ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q w) = γ := by
  obtain ⟨u,v,⟨hu,hud,hvd,hd⟩,hclass⟩ := classGroup_has_reduced_affine_pair g c hc γ
  have htv : v.natDegree ≤ g := by
    rcases hvd with h|h
    · rw [h,natDegree_zero]; omega
    · omega
  have hdiv : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2 := by
    change u ∣ v^2-(((X : ℚ[X])^(2*g+1)+C c)) at hd
    simpa only [neg_sub] using dvd_neg.mpr hd
  obtain ⟨q₀,hq₀⟩ := hdiv
  have hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree (2*g+1) c (by omega) hc
  let s := (normalizedFactors b).toFinset
  have hs : ∀ p ∈ s, Irreducible p := fun p hp =>
    irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  obtain ⟨t,ht⟩ := exists_moving_complement_avoiding_factors s hs (((X : ℚ[X])^(2*g+1)+C c)) u v q₀ hf hq₀
  let q := movedComplement u v q₀ t
  let w := -(movedOrdinate u v t)
  obtain ⟨he,hqn,hqd,hcl⟩ := moved_complement_preserves_class g c hc u v q₀ t hu.ne_zero hud htv hq₀
  have hcop : IsCoprime q b := by
    apply isRelPrime_iff_isCoprime.mp
    intro d hdq hdb
    by_contra hdu
    obtain ⟨p,hp⟩ := exists_mem_normalizedFactors (ne_zero_of_dvd_ne_zero hqn hdq) hdu
    have hpd := dvd_of_mem_normalizedFactors hp
    obtain ⟨a,hab,hpa⟩ := exists_mem_normalizedFactors_of_dvd hb
      (irreducible_of_normalized_factor p hp) (hpd.trans hdb)
    have H : a ∣ q := hpa.symm.dvd.trans (hpd.trans hdq)
    exact ht a (Multiset.mem_toFinset.mpr hab) H
  have hw : w.natDegree ≤ g := by unfold w; rw [natDegree_neg]; exact moved_ordinate_degree g u v t hud htv
  have hnq : (normalize q).natDegree = q.natDegree := by
    change (normalize q).natDegree = q.natDegree
    exact Polynomial.natDegree_normalize
  have hnorm : normalize q ∣ q := normalize_dvd_iff.mpr dvd_rfl
  have hd' : q ∣ (((X : ℚ[X])^(2*g+1)+C c))-w^2 := ⟨u,by simpa only [w,neg_sq,mul_comm] using he⟩
  refine ⟨normalize q,w,monic_normalize hqn,?_,hw,hnorm.trans hd',
    hcop.of_isCoprime_of_dvd_left hnorm,?_⟩
  · have hqd' : q.natDegree+u.natDegree=2*g+1 := hqd
    rw [hnq]
    omega
  · exact (primitiveAffineClass_normalize g c hc q w).trans (hcl.trans hclass)
end
end DotFaltMumford
end

-- FaltActualCurveSignedJets
section
open Polynomial
open scoped BigOperators
namespace DotFaltMumford
open DotFaltIncidence
theorem actual_curve_equal_pole_signed_jets
    {ι : Type*} [Fintype ι]
    (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0) (m : ℕ)
    (I : ι → Ideal (CurveAffineIntegers g c)) (n d : ι → ℕ) (P : ι → ℚ[X])
    (hmax : ∀ i, (I i).IsMaximal) (hinj : Function.Injective I)
    (hzero : ∀ i,I i≠⊥)
    (hP : ∀ i,algebraMap ℚ[X] (CurveAffineIntegers g c) (P i)∈I i)
    (hm : ∀ i,(P i).Monic)
    (hn : 0<∑ i,(P i).natDegree*(n i+1))
    (hd : 0<∑ i,(P i).natDegree*(d i+1))
    (hlarge : 2*(∑ i,(P i).natDegree*(max (n i) (d i)+1))+(2*g+1)≤m) :
    let e := algebraMap ℚ[X] (CurveAffineIntegers g c)
    let y := DotFaltAffineIntegral.yA (2*g+1) c
    ∃ A B C D : ℚ[X], sectionPoleWeight g A B=m ∧ sectionPoleWeight g C D=m ∧
      (∀ i,e A+e B*y∈I i^n i ∧ e A+e B*y∉I i^(n i+1)) ∧
      (∀ i,e C+e D*y∈I i^d i ∧ e C+e D*y∉I i^(d i+1)) := by
  intro e y
  letI : IsDedekindDomain (CurveAffineIntegers g c) :=
    DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
  have hcoord (z : CurveAffineIntegers g c) : ∃ a b : ℚ[X], z=e a+e b*y := by
    obtain ⟨q,hq⟩ := (quadraticAffineIntegralEquiv g c hc).surjective z
    exact ⟨q.re,q.im,hq.symm.trans (quadraticAffineIntegralEquiv_pair g c hc q.re q.im)⟩
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    letI := hmax i
    letI := hmax j
    exact Ideal.isCoprime_of_isMaximal (fun ht => hij (hinj ht))
  exact dedekind_sections_equal_pole_signed_jets g m e y hcoord I n d P
    hcop hzero (fun i => (hmax i).ne_top) hP hm hn hd hlarge
end DotFaltMumford
end

-- FaltIntegralNumeratorFromPoles
section
open WithZero
namespace DotFaltIncidence
theorem integral_numerator_of_bounded_poles
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (h : K) (b : R) (hb : b≠0)
    (n : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (hh : ∀ v, v.valuation K h ≤ exp (n v : ℤ))
    (hjet : ∀ v, b ∈ v.asIdeal^(n v)) :
    ∃ a : R, h=algebraMap R K a/algebraMap R K b := by
  have hval (v : IsDedekindDomain.HeightOneSpectrum R) :
      v.valuation K (algebraMap R K b) ≤ exp (-(n v:ℤ)) := by
    rw [v.valuation_of_algebraMap (K := K) b]
    exact (v.intValuation_le_pow_iff_mem b (n v)).mpr (hjet v)
  have hv (v : IsDedekindDomain.HeightOneSpectrum R) :
      v.valuation K (h * algebraMap R K b) ≤ 1 := by
    rw [map_mul]
    have hu := mul_le_mul' (hh v) (hval v)
    simpa only [←exp_add,add_neg_cancel,exp_zero] using hu
  obtain ⟨a,ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K
    (h * algebraMap R K b) hv
  exact ⟨a,(eq_div_iff (fun hz => hb ((IsFractionRing.injective R K) (hz.trans (map_zero _).symm)))).mpr ha.symm⟩
end DotFaltIncidence
end

-- FaltActualSectionPoleDifference
section
open Polynomial
namespace DotFaltMumford
open DotFaltIncidence
noncomputable def actualSectionNorm (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
    (hc : c≠0) : CurveAffineIntegers g c →* ℚ[X] :=
  (Algebra.norm ℚ[X]).comp (quadraticAffineIntegralEquiv g c hc).symm.toMonoidHom
theorem actual_section_norm_ne_zero (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
    (hc : c≠0) (a : CurveAffineIntegers g c) (ha : a≠0) :
    actualSectionNorm g c hc a≠0 := by
  let z := (quadraticAffineIntegralEquiv g c hc).symm a
  have hz : z≠0 := fun he => ha ((quadraticAffineIntegralEquiv g c hc).symm.injective
    (he.trans (map_zero _).symm))
  have hab : z.re≠0 ∨ z.im≠0 := by
    by_contra! h
    exact hz (by ext <;> simp [h.1,h.2])
  change Algebra.norm ℚ[X] z≠0
  rw [DotFaltAffineNormGap.norm_eq_explicit,mul_comm ((X:ℚ[X])^(2*g+1)+C c)]
  exact affine_section_norm_ne_zero g c z.re z.im hab
theorem actual_section_norm_degree_mul (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
    (a b : CurveAffineIntegers g c) (ha : a≠0) (hb : b≠0) :
    (actualSectionNorm g c hc (a*b)).natDegree =
      (actualSectionNorm g c hc a).natDegree+(actualSectionNorm g c hc b).natDegree := by
  rw [map_mul,natDegree_mul (actual_section_norm_ne_zero g c hc a ha)
    (actual_section_norm_ne_zero g c hc b hb)]
theorem actual_section_pole_difference_eq (g : ℕ) [Fact (Odd (2*g+1))]
    (c : ℚ) (hc : c≠0) (a b a₀ b₀ : CurveAffineIntegers g c)
    (ha : a≠0) (hb : b≠0) (ha₀ : a₀≠0) (hb₀ : b₀≠0)
    (he : a*b₀=a₀*b) :
    let P := fun z => ((actualSectionNorm g c hc z).natDegree:ℤ)
    P a-P b=P a₀-P b₀ := by
  intro P
  have hdeg := congrArg (fun z => (actualSectionNorm g c hc z).natDegree) he
  rw [actual_section_norm_degree_mul g c hc a b₀ ha hb₀,
    actual_section_norm_degree_mul g c hc a₀ b ha₀ hb] at hdeg
  dsimp [P]
  omega
end DotFaltMumford
end

-- FaltActualBoundedPoleNumerator
section
open Polynomial
namespace DotFaltMumford
open DotFaltIncidence
local instance section_curve_dedekind (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) :
    IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem actual_section_weight_eq_norm_degree (g : ℕ) [Fact (Odd (2*g+1))]
    (c : ℚ) (hc : c≠0) (A B : ℚ[X]) :
    let e := algebraMap ℚ[X] (CurveAffineIntegers g c)
    let y := DotFaltAffineIntegral.yA (2*g+1) c
    (actualSectionNorm g c hc (e A+e B*y)).natDegree=sectionPoleWeight g A B := by
  intro e y
  have he := quadraticAffineIntegralEquiv_pair g c hc A B
  change (actualSectionNorm g c hc (e A+e B*y)).natDegree=_
  rw [←he]
  change (Algebra.norm ℚ[X]
    ((quadraticAffineIntegralEquiv g c hc).symm (quadraticAffineIntegralEquiv g c hc ⟨A,B⟩))).natDegree=_
  rw [RingEquiv.symm_apply_apply,DotFaltAffineNormGap.norm_eq_explicit]
  change (A^2-(X^(2*g+1)+C c)*B^2).natDegree=_
  rw [mul_comm ((X:ℚ[X])^(2*g+1)+C c)]
  exact norm_degree_eq_section_pole g c A B
theorem actual_bounded_pole_numerator
    (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
    {K : Type*} [Field K] [Algebra (CurveAffineIntegers g c) K]
    [IsFractionRing (CurveAffineIntegers g c) K]
    (h : K) (h0 : h≠0) (b a₀ b₀ : CurveAffineIntegers g c)
    (hb : b≠0) (ha₀ : a₀≠0) (hb₀ : b₀≠0)
    (hrep : h=algebraMap (CurveAffineIntegers g c) K a₀ /
      algebraMap (CurveAffineIntegers g c) K b₀)
    (n : IsDedekindDomain.HeightOneSpectrum (CurveAffineIntegers g c) → ℕ)
    (hh : ∀ v, v.valuation K h ≤ WithZero.exp (n v : ℤ))
    (hjet : ∀ v, b ∈ v.asIdeal^(n v)) :
    let P := fun z => ((actualSectionNorm g c hc z).natDegree:ℤ)
    ∃ a : CurveAffineIntegers g c, h=algebraMap (CurveAffineIntegers g c) K a/
      algebraMap (CurveAffineIntegers g c) K b ∧ P a-P b=P a₀-P b₀ := by
  intro P
  letI : IsDedekindDomain (CurveAffineIntegers g c) :=
    DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
  obtain ⟨a,ha⟩ := integral_numerator_of_bounded_poles h b hb n hh hjet
  have ha0 : a≠0 := by
    intro he
    exact h0 (by simpa [he] using ha)
  let e := algebraMap (CurveAffineIntegers g c) K
  have he : Function.Injective e := IsFractionRing.injective _ _
  have hb' : e b≠0 := fun hz => hb (he (hz.trans (map_zero _).symm))
  have hb₀' : e b₀≠0 := fun hz => hb₀ (he (hz.trans (map_zero _).symm))
  have heq : a*b₀=a₀*b := by
    apply he
    simp only [map_mul]
    exact (div_eq_div_iff hb' hb₀').mp (ha.symm.trans hrep)
  exact ⟨a,ha,actual_section_pole_difference_eq g c hc a b a₀ b₀ ha0 hb ha₀ hb₀ heq⟩
end DotFaltMumford
end

-- FaltChooseActualDenominatorAtPoles
section
open Polynomial
open scoped BigOperators
namespace DotFaltMumford
open DotFaltIncidence IsDedekindDomain
local instance denominator_curve_dedekind (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) :
    IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem choose_actual_denominator_at_poles
    (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
    {K : Type*} [Field K] [Algebra (CurveAffineIntegers g c) K]
    [IsFractionRing (CurveAffineIntegers g c) K]
    (h : K) (h0 : h≠0) (a₀ b₀ : CurveAffineIntegers g c)
    (ha₀ : a₀≠0) (hb₀ : b₀≠0)
    (hrep : h=algebraMap (CurveAffineIntegers g c) K a₀ /
      algebraMap (CurveAffineIntegers g c) K b₀)
    (S : Finset (HeightOneSpectrum (CurveAffineIntegers g c)))
    (n : HeightOneSpectrum (CurveAffineIntegers g c) → ℕ)
    (hS : ∀ v∉S,n v=0) (hh : ∀ v,v.valuation K h≤WithZero.exp (n v:ℤ))
    (P : S → ℚ[X]) (hP : ∀ i,algebraMap ℚ[X] (CurveAffineIntegers g c) (P i)∈i.val.asIdeal)
    (hm : ∀ i,(P i).Monic) (hcost : 0<∑ i:S,(P i).natDegree*(n i.val+1))
    (m : ℕ) (hlarge : 2*(∑ i:S,(P i).natDegree*(n i.val+1))+(2*g+1)≤m) :
    let e := algebraMap ℚ[X] (CurveAffineIntegers g c)
    let y := DotFaltAffineIntegral.yA (2*g+1) c
    let W := fun z => ((actualSectionNorm g c hc z).natDegree:ℤ)
    ∃ U V : ℚ[X], ∃ a : CurveAffineIntegers g c,
      let b := e U+e V*y
      sectionPoleWeight g U V=m ∧ b≠0 ∧
      (∀ i:S,b∈i.val.asIdeal^(n i.val) ∧ b∉i.val.asIdeal^(n i.val+1)) ∧
      h=algebraMap (CurveAffineIntegers g c) K a/algebraMap (CurveAffineIntegers g c) K b ∧
      W a-W b=W a₀-W b₀ := by
  classical
  intro e y W
  let I (i : S) := i.val.asIdeal
  have hdistinct : Function.Injective I := fun i j he => Subtype.ext
    (HeightOneSpectrum.asIdeal_injective he)
  obtain ⟨U,V,_,_,hUV,_,hden,_⟩ := actual_curve_equal_pole_signed_jets g c hc m I
    (fun i => n i.val) (fun i => n i.val) P (fun i => i.val.isMaximal) hdistinct
    (fun i => i.val.ne_bot) hP hm hcost hcost (by simpa only [max_self] using hlarge)
  let b := e U+e V*y
  have hb0 : b≠0 := by
    have hne : S.Nonempty := by
      by_contra h
      have hs : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst S
      simp at hcost
    obtain ⟨v,hv⟩ := hne
    intro hz
    have hno := (hden ⟨v,hv⟩).2
    apply hno
    change b∈I ⟨v,hv⟩^(n v+1)
    rw [hz]
    exact (I ⟨v,hv⟩^(n v+1)).zero_mem
  have hjet (v : HeightOneSpectrum (CurveAffineIntegers g c)) : b∈v.asIdeal^(n v) := by
    by_cases hv : v∈S
    · exact (hden ⟨v,hv⟩).1
    · rw [hS v hv,pow_zero,Ideal.one_eq_top]
      trivial
  obtain ⟨a,ha,hw⟩ := actual_bounded_pole_numerator g c hc h h0 b a₀ b₀ hb0 ha₀ hb₀ hrep n hh hjet
  exact ⟨U,V,a,hUV,hb0,hden,ha,hw⟩
end DotFaltMumford
end

-- FaltProjectedAnnihilatorDegree
section
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators
namespace DotFaltIncidence
theorem monic_projected_annihilator_le
    {K R : Type*} [Field K] [CommRing R] (e : K[X] →+* R) (I : Ideal R)
    (q : K[X]) (hq : q≠0) (hqI : e q∈I) :
    ∃ p : K[X], p.Monic ∧ p.natDegree≤q.natDegree ∧ e p∈I := by
  let J := Ideal.comap e I
  let p := Submodule.IsPrincipal.generator J
  have hspan : Ideal.span ({p} : Set K[X])=J := Ideal.span_singleton_generator J
  have hqJ : q∈J := hqI
  have hd : p∣q := by
    rw [←hspan] at hqJ
    exact Ideal.mem_span_singleton.mp hqJ
  have hp : p≠0 := ne_zero_of_dvd_ne_zero hq hd
  have hpJ : p∈J := by rw [←hspan]; exact Ideal.subset_span (Set.mem_singleton _)
  have hlc := leadingCoeff_ne_zero.mpr hp
  let P := C p.leadingCoeff⁻¹*p
  refine ⟨P,?_,?_,?_⟩
  · unfold P Monic
    rw [leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hlc]
  · dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hlc)]
    exact natDegree_le_of_dvd hd hq
  · dsimp [P]
    rw [map_mul]
    exact I.mul_mem_left _ hpJ
theorem projected_exact_jet_degree_budget {ι : Type*} [Fintype ι]
    (d n : ι → ℕ) :
    (∑ i,d i*(n i+1))≤2*(∑ i,d i*n i)+
      ∑ i,if n i=0 then d i else 0 := by
  classical
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : n i=0
  · simp [hi]
  · rw [if_neg hi,add_zero,←mul_assoc,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
end DotFaltIncidence
end

-- FaltAffinePrimeResidueFinite
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral
theorem finite_of_two_polynomial_coordinates {E : Type*} [CommRing E] [Algebra ℚ E]
    (φ : ℚ[X] →ₐ[ℚ] E) (y : E) (P : ℚ[X]) (hP : P.Monic) (hzero : φ P=0)
    (hrep : ∀ z : E,∃ A B : ℚ[X],φ A+φ B*y=z) : Module.Finite ℚ E := by
  let x : E := φ X
  have hφ : aeval x=φ := by
    apply Polynomial.algHom_ext
    simp [x]
  have hroot : P.eval₂ (algebraMap ℚ E) x=0 := by
    rw [←Polynomial.aeval_def,hφ]
    exact hzero
  let L := AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ E) x hroot
  have hL (A : ℚ[X]) : L (AdjoinRoot.mk P A)=φ A := by
    change aeval x A=φ A
    exact DFunLike.congr_fun hφ A
  let T : AdjoinRoot P × AdjoinRoot P →ₗ[ℚ] E := {
    toFun := fun z => L z.1+L z.2*y
    map_add' := by intro u v; simp [map_add,add_mul]; ring
    map_smul' := by
      intro a z
      change L (a • z.1)+L (a • z.2)*y = a • (L z.1+L z.2*y)
      simp only [Algebra.smul_def, map_mul, L.commutes]
      ring }
  have hsurj : Function.Surjective T := by
    intro z
    obtain ⟨A,B,h⟩ := hrep z
    exact ⟨(AdjoinRoot.mk P A,AdjoinRoot.mk P B),by
      change L (AdjoinRoot.mk P A)+L (AdjoinRoot.mk P B)*y=z
      rw [hL,hL,h]⟩
  letI := hP.finite_adjoinRoot
  exact Module.Finite.of_surjective T hsurj
theorem affine_prime_residue_finite (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
    (v : IsDedekindDomain.HeightOneSpectrum (CurveAffineIntegers g c)) :
    Module.Finite ℚ (CurveAffineIntegers g c ⧸ v.asIdeal) := by
  let R := CurveAffineIntegers g c
  let E := R ⧸ v.asIdeal
  let m : R →+* E := Ideal.Quotient.mk v.asIdeal
  let φ : ℚ[X] →ₐ[ℚ] E := (Ideal.Quotient.mkₐ ℚ v.asIdeal).comp (IsScalarTower.toAlgHom ℚ ℚ[X] R)
  let y : E := m (yA (2*g+1) c)
  obtain ⟨w,u,V,hw,hu,_,hframe⟩ := affine_integral_ideal_primitive_frame g c hc v.asIdeal v.ne_bot
  have hwU : algebraMap ℚ[X] R (w*u) ∈ v.asIdeal := by
    have h := (hframe (w*u) 0).2 ⟨1,0,by simp,by simp⟩
    simpa only [map_zero,zero_mul,add_zero] using h
  obtain ⟨P,hP,_,hPmem⟩ := DotFaltIncidence.monic_projected_annihilator_le
    (algebraMap ℚ[X] R) v.asIdeal (w*u) (mul_ne_zero hw hu) hwU
  have hzero : φ P=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hPmem
  apply finite_of_two_polynomial_coordinates φ y P hP hzero
  intro z
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective z
  let t := (quadraticAffineIntegralEquiv g c hc).symm q
  refine ⟨t.re,t.im,?_⟩
  change m (algebraMap ℚ[X] R t.re)+m (algebraMap ℚ[X] R t.im)*m (yA (2*g+1) c)=z
  rw [←m.map_mul,←m.map_add,←quadraticAffineIntegralEquiv_pair g c hc]
  change m ((quadraticAffineIntegralEquiv g c hc) t)=z
  exact (congrArg m ((quadraticAffineIntegralEquiv g c hc).apply_symm_apply q)).trans hq
end DotFaltMumford
end

-- FaltClosedOrbitActualCoordinates
section
open Polynomial
namespace DotFaltMumford
theorem closed_orbit_coordinates_of_finite
    (E : Type*) [Field E] [Algebra ℚ E] [Module.Finite ℚ E] (x y : E) :
    ∃ r U V : ℚ[X], r.Monic ∧ 0<r.natDegree ∧ r.natDegree=Module.finrank ℚ E ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L],
        ∃ b : {z : L // z∈r.aroots L} ≃ (E →ₐ[ℚ] L),
          ∀ z, b z x=aeval z.val U ∧ b z y=aeval z.val V := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ E
  obtain ⟨U,hU⟩ := pb.exists_eq_aeval' x
  obtain ⟨V,hV⟩ := pb.exists_eq_aeval' y
  let r := minpoly ℚ pb.gen
  have hm : r.Monic := minpoly.monic pb.isIntegral_gen
  have hdim : r.natDegree=Module.finrank ℚ E := pb.natDegree_minpoly.trans pb.finrank.symm
  refine ⟨r,U,V,hm,by rw [hdim]; exact Module.finrank_pos,hdim,?_⟩
  intro L _ _
  refine ⟨pb.liftEquiv'.symm,?_⟩
  intro z
  let f := pb.liftEquiv'.symm z
  have hf : f pb.gen=z.val := by
    have h := congrArg Subtype.val (pb.liftEquiv'.apply_symm_apply z)
    exact h
  change f x=aeval z.val U ∧ f y=aeval z.val V
  constructor
  · rw [hU,←Polynomial.aeval_algHom_apply,hf]
  · rw [hV,←Polynomial.aeval_algHom_apply,hf]
open DotFaltAffineIntegral
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_affine_prime_closed_orbit
    (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
    (v : IsDedekindDomain.HeightOneSpectrum (CurveAffineIntegers g c)) :
    let R := CurveAffineIntegers g c
    let E := R ⧸ v.asIdeal
    letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    letI : Field E := Ideal.Quotient.field v.asIdeal
    letI : Algebra ℚ E := inferInstanceAs (Algebra ℚ (CurveAffineIntegers g c ⧸ v.asIdeal))
    let x : E := Ideal.Quotient.mk v.asIdeal (algebraMap ℚ[X] R X)
    let y : E := Ideal.Quotient.mk v.asIdeal (yA (2*g+1) c)
    ∃ r U V : ℚ[X], r.Monic ∧ 0<r.natDegree ∧ r.natDegree=Module.finrank ℚ E ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L],
        ∃ b : {z : L // z∈r.aroots L} ≃ (E →ₐ[ℚ] L),
          ∀ z, b z x=aeval z.val U ∧ b z y=aeval z.val V := by
  dsimp only
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field (CurveAffineIntegers g c ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI := affine_prime_residue_finite g c hc v
  exact closed_orbit_coordinates_of_finite _ _ _
end DotFaltMumford
end

-- FaltActualPrimeOrbitDisjoint
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
variable {L : Type*} [Field L] [Algebra ℚ L]
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_algHom_eval_polynomial (f : (CurveAffineIntegers g c) →ₐ[ℚ] L) (P : ℚ[X]) :
    f (algebraMap ℚ[X] (CurveAffineIntegers g c) P)=aeval (f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))) P := by
  have h : f.comp (IsScalarTower.toAlgHom ℚ ℚ[X] (CurveAffineIntegers g c))=aeval (f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply,aeval_X]
    rfl
  exact DFunLike.congr_fun h P
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_algHom_eval_section (f : (CurveAffineIntegers g c) →ₐ[ℚ] L) (P Q : ℚ[X]) :
    f (algebraMap ℚ[X] (CurveAffineIntegers g c) P+algebraMap ℚ[X] (CurveAffineIntegers g c) Q*(yA (2*g+1) c))=
      aeval (f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))) P+aeval (f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))) Q*f (yA (2*g+1) c) := by
  calc
    _ = f (algebraMap ℚ[X] (CurveAffineIntegers g c) P)+f (algebraMap ℚ[X] (CurveAffineIntegers g c) Q*(yA (2*g+1) c)) := map_add f _ _
    _ = f (algebraMap ℚ[X] (CurveAffineIntegers g c) P)+f (algebraMap ℚ[X] (CurveAffineIntegers g c) Q)*f (yA (2*g+1) c) :=
      congrArg (fun z => f (algebraMap ℚ[X] (CurveAffineIntegers g c) P)+z) (map_mul f _ _)
    _ = _ := congrArg₂ (fun i j => i+j*f (yA (2*g+1) c))
      (affine_algHom_eval_polynomial g c f P) (affine_algHom_eval_polynomial g c f Q)
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_algHom_ext_coordinates (hc : c≠0) (f h : (CurveAffineIntegers g c) →ₐ[ℚ] L)
    (hx : f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))=h ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))) (hy : f (yA (2*g+1) c)=h (yA (2*g+1) c)) : f=h := by
  apply AlgHom.ext
  intro z
  obtain ⟨⟨P,Q⟩,rfl⟩ := (quadraticAffineIntegralEquiv g c hc).surjective z
  rw [quadraticAffineIntegralEquiv_pair,affine_algHom_eval_section,
    affine_algHom_eval_section,hx,hy]
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem quotient_orbit_eval_nonzero_iff
    (I : Ideal (CurveAffineIntegers g c)) [I.IsMaximal] (f : ((CurveAffineIntegers g c) ⧸ I) →ₐ[ℚ] L) (z : (CurveAffineIntegers g c)) :
    f (Ideal.Quotient.mk I z)≠0 ↔ z∉I := by
  letI : Field ((CurveAffineIntegers g c) ⧸ I) := Ideal.Quotient.field I
  have h : f (Ideal.Quotient.mk I z)=0 ↔ Ideal.Quotient.mk I z=0 :=
    ⟨fun he => f.injective (he.trans (f.map_zero).symm),fun he => by rw [he,map_zero]⟩
  exact not_congr (h.trans Ideal.Quotient.eq_zero_iff_mem)
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem quotient_orbit_coordinates_disjoint
    (hc : c≠0) (I J : Ideal (CurveAffineIntegers g c)) [I.IsMaximal] [J.IsMaximal] (hIJ : I≠J)
    (f : ((CurveAffineIntegers g c) ⧸ I) →ₐ[ℚ] L) (h : ((CurveAffineIntegers g c) ⧸ J) →ₐ[ℚ] L) :
    (f (Ideal.Quotient.mk I ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))),f (Ideal.Quotient.mk I (yA (2*g+1) c)))≠
    (h (Ideal.Quotient.mk J ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))),h (Ideal.Quotient.mk J (yA (2*g+1) c))) := by
  intro he
  have hh : f.comp (Ideal.Quotient.mkₐ ℚ I)=h.comp (Ideal.Quotient.mkₐ ℚ J) :=
    affine_algHom_ext_coordinates g c hc _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)
  apply hIJ
  ext z
  have hz := DFunLike.congr_fun hh z
  change f (Ideal.Quotient.mk I z)=h (Ideal.Quotient.mk J z) at hz
  exact not_iff_not.mp ((quotient_orbit_eval_nonzero_iff g c I f z).symm.trans
    ((by rw [hz] : (f (Ideal.Quotient.mk I z)≠0) ↔ (h (Ideal.Quotient.mk J z)≠0)).trans
    (quotient_orbit_eval_nonzero_iff g c J h z)))
end DotFaltMumford
end
