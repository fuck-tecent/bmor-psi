import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk034

-- FaltGeometricContractionOrbit
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltOverlap DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def rational_geometric_eval (a b : K) (h : b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a) : (CurveAffineIntegers g c) →ₐ[ℚ] K where
  __ := (geometricPointEval (((X:K[X])^(2*g+1)+C (c:K))) a b h).comp (affineSplitBaseMap g c hc)
  commutes' q := by
    change geometricPointEval (((X:K[X])^(2*g+1)+C (c:K))) a b h (affineSplitBaseMap g c hc (algebraMap ℚ (CurveAffineIntegers g c) q)) = algebraMap ℚ K q
    rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (CurveAffineIntegers g c),Polynomial.algebraMap_eq,
      affine_split_map_coeff,geometric_point_eval_coeff,Polynomial.map_C,eval_C]
    exact (map_ratCast (algebraMap ℚ K) q).symm
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem rational_geometric_eval_coordinates (a b : K) (h : b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a) :
    let f := rational_geometric_eval g c hc a b h
    f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))=a ∧ f (yA (2*g+1) c)=b := by
  intro f
  constructor
  · change geometricPointEval (((X:K[X])^(2*g+1)+C (c:K))) a b h (affineSplitBaseMap g c hc ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X]))))=a
    rw [affine_split_map_coeff,geometric_point_eval_coeff,Polynomial.map_X,eval_X]
  · change geometricPointEval (((X:K[X])^(2*g+1)+C (c:K))) a b h (affineSplitBaseMap g c hc (yA (2*g+1) c))=b
    rw [affine_split_map_ordinate]
    exact mapChart_y (((X:K[X])^(2*g+1)+C (c:K))) _ _ _ _
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem geometric_point_contraction_iff_embedding (I : Ideal (CurveAffineIntegers g c)) [I.IsMaximal]
    (a b : K) (h : b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a) :
    (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b).comap (affineSplitBaseMap g c hc)=I ↔
    ∃ ψ : ((CurveAffineIntegers g c) ⧸ I) →ₐ[ℚ] K,ψ (Ideal.Quotient.mk I ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X]))))=a ∧ ψ (Ideal.Quotient.mk I (yA (2*g+1) c))=b := by
  let E := rational_geometric_eval g c hc a b h
  have hxy : E ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))=a ∧ E (yA (2*g+1) c)=b := rational_geometric_eval_coordinates g c hc a b h
  have hker : (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b).comap (affineSplitBaseMap g c hc)=RingHom.ker E.toRingHom := by
    rw [←geometric_point_ideal_kernel (((X:K[X])^(2*g+1)+C (c:K))) a b h]
    rfl
  rw [hker]
  constructor
  · intro hi
    have hzero : ∀ z : (CurveAffineIntegers g c),z∈I → E z=0 := fun z hz => (hi.symm ▸ hz : z∈RingHom.ker E.toRingHom)
    let ψ : ((CurveAffineIntegers g c) ⧸ I) →ₐ[ℚ] K := {
      __ := Ideal.Quotient.lift I E.toRingHom hzero
      commutes' q := E.commutes q }
    exact ⟨ψ,hxy⟩
  · rintro ⟨ψ,hx,hy⟩
    have he : E=ψ.comp (Ideal.Quotient.mkₐ ℚ I) :=
      affine_algHom_ext_coordinates g c hc _ _ (hxy.1.trans hx.symm) (hxy.2.trans hy.symm)
    ext z
    change E z=0 ↔ z∈I
    rw [he]
    change ψ (Ideal.Quotient.mk I z)=0 ↔ z∈I
    exact not_iff_not.mp (quotient_orbit_eval_nonzero_iff g c I ψ z)
end DotFaltMumford
end

-- FaltActualSectionPointCounts
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_section_geometric_point_count
    (D A B : ℚ[X]) (y : K → K)
    (hD : D.map (Rat.castHom K)≠0) (hcop : IsCoprime (A.map (Rat.castHom K)) (B.map (Rat.castHom K)))
    (hN : (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))≠0)
    (hy : ∀ z∈(D.map (Rat.castHom K)).roots,(y z)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z)
    (hI : (Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c)))≠⊥) :
    let j := affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)
    let I := Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c))
    let N := (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))
    ∃ W : K[X],
      (∀ z,N.eval z=0 → (B.map (Rat.castHom K)).eval z≠0 ∧ W.eval z=(A.map (Rat.castHom K)).eval z/(B.map (Rat.castHom K)).eval z) ∧
      let T := (N.roots.map (fun z => (z,-W.eval z)))+
        ((D.map (Rat.castHom K)).roots.map (fun z => (z,y z)))+
        ((D.map (Rat.castHom K)).roots.map (fun z => (z,-y z)))
      (∀ z∈T,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
      (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
        letI : DecidableEq (K × K) := Classical.decEq _
        letI : DecidableEq (Ideal (CurveAffineIntegers g c)) := Classical.decEq _
        T.count z=(normalizedFactors I).count ((contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap j)) := by
  classical
  intro j I N
  obtain ⟨W,hW,h⟩ := actual_section_tags_count_affine_prime g c D A B y hD hcop hN hy hI
  refine ⟨W,hW,?_⟩
  intro T
  have hcurve (z : K × K) (hz : z∈T) : z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 := by
    simp only [T,Multiset.mem_add,Multiset.mem_map] at hz
    rcases hz with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
    · have hw := hW a ((mem_roots hN).mp ha)
      have hn : ((A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))).eval a=0 := (mem_roots hN).mp ha
      simp only [eval_sub,eval_mul,eval_pow,sub_eq_zero] at hn
      change (-W.eval a)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a
      rw [neg_sq,hw.2,div_pow,div_eq_iff (pow_ne_zero _ hw.1)]
      simpa only [mul_comm] using hn
    · exact hy a ha
    · simpa only [neg_sq] using hy a ha
  refine ⟨hcurve,?_⟩
  intro z hz
  letI : DecidableEq (K × K) := Classical.decEq _
  letI : DecidableEq (Ideal (CurveAffineIntegers g c)) := Classical.decEq _
  letI : DecidableEq (Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))) := Classical.decEq _
  let F : K × K → Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) := fun v => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) v.1 v.2
  have hh := h z.1 z.2 hz
  have hmap : (T.map F).count (F z) = (normalizedFactors I).count ((F z).comap j) := by
    simpa only [T,F,N,I,j,Multiset.map_add,Multiset.map_map,Function.comp_apply] using hh
  have hfilters : T.filter (fun a => F z=F a)=T.filter (fun a => z=a) := by
    apply Multiset.filter_congr
    intro a ha
    constructor
    · intro he
      exact geometric_point_ideal_injective_on_curve (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2 a.1 a.2 hz (hcurve a ha) he
    · exact congrArg F
  rw [Multiset.count_map,hfilters] at hmap
  simpa only [F,Multiset.count,Multiset.countP_eq_card_filter] using hmap
end DotFaltMumford
end

-- FaltSectionOrbitPacking
section
open Polynomial
namespace DotFaltMumford
theorem multiset_of_geometric_counts_eq_closed_orbits
    {P X : Type*} [DecidableEq P] [DecidableEq X]
    (valid : X → Prop) (C : X → P) (T : Multiset X) (I : Multiset P) (M : P → Multiset X)
    (ht : ∀ z∈T,valid z)
    (hm : ∀ p∈I,∀ z∈M p,valid z)
    (hn : ∀ p∈I,(M p).Nodup)
    (hmem : ∀ p∈I,∀ z,valid z → (z∈M p ↔ C z=p))
    (hc : ∀ z,valid z → T.count z=I.count (C z)) :
    T=I.bind M := by
  classical
  apply Multiset.ext.mpr
  intro z
  by_cases hz : valid z
  · rw [hc z hz]
    symm
    have hcount (U : Multiset P) (hU : U≤I) : (U.bind M).count z=U.count (C z) := by
      induction U using Multiset.induction_on with
      | empty => simp
      | cons p U ih =>
        have hp : p∈I := Multiset.mem_of_le hU (by simp)
        rw [Multiset.cons_bind,Multiset.count_add,ih ((Multiset.le_cons_self _ _).trans hU),Multiset.count_cons]
        by_cases he : C z=p
        · have hOne := Multiset.count_eq_one_of_mem (hn p hp) ((hmem p hp z hz).mpr he)
          simp [hOne,he,Nat.add_comm]
        · have hZero := Multiset.count_eq_zero.mpr (fun h => he ((hmem p hp z hz).mp h))
          simp [hZero,he]
    exact hcount I le_rfl
  · have hT : z∉T := fun h => hz (ht z h)
    have hI : z∉I.bind M := by
      intro h
      obtain ⟨p,hp,hz'⟩ := Multiset.mem_bind.mp h
      exact hz (hm p hp z hz')
    rw [Multiset.count_eq_zero.mpr hT,Multiset.count_eq_zero.mpr hI]
end DotFaltMumford
end

-- FaltClosedOrbitSeparableCoordinates
section
open Polynomial
namespace DotFaltMumford
theorem separable_closed_orbit_coordinates_of_finite
    (E : Type*) [Field E] [Algebra ℚ E] [Module.Finite ℚ E] (x y : E) :
    ∃ r U V : ℚ[X], r.Monic ∧ r.Separable ∧ 0<r.natDegree ∧ r.natDegree=Module.finrank ℚ E ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L],
        ∃ b : {z : L // z∈r.aroots L} ≃ (E →ₐ[ℚ] L),
          ∀ z, b z x=aeval z.val U ∧ b z y=aeval z.val V := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ E
  obtain ⟨U,hU⟩ := pb.exists_eq_aeval' x
  obtain ⟨V,hV⟩ := pb.exists_eq_aeval' y
  let r := minpoly ℚ pb.gen
  have hm : r.Monic := minpoly.monic pb.isIntegral_gen
  have hdim : r.natDegree=Module.finrank ℚ E := pb.natDegree_minpoly.trans pb.finrank.symm
  have hs : r.Separable := (minpoly.irreducible pb.isIntegral_gen).separable
  refine ⟨r,U,V,hm,hs,by rw [hdim]; exact Module.finrank_pos,hdim,?_⟩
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
theorem actual_affine_prime_separable_closed_orbit
    (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
    (v : IsDedekindDomain.HeightOneSpectrum (CurveAffineIntegers g c)) :
    let R := CurveAffineIntegers g c
    let E := R ⧸ v.asIdeal
    letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    letI : Field E := Ideal.Quotient.field v.asIdeal
    letI : Algebra ℚ E := inferInstanceAs (Algebra ℚ (CurveAffineIntegers g c ⧸ v.asIdeal))
    let x : E := Ideal.Quotient.mk v.asIdeal (algebraMap ℚ[X] R X)
    let y : E := Ideal.Quotient.mk v.asIdeal (yA (2*g+1) c)
    ∃ r U V : ℚ[X], r.Monic ∧ r.Separable ∧ 0<r.natDegree ∧ r.natDegree=Module.finrank ℚ E ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L],
        ∃ b : {z : L // z∈r.aroots L} ≃ (E →ₐ[ℚ] L),
          ∀ z, b z x=aeval z.val U ∧ b z y=aeval z.val V := by
  dsimp only
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field (CurveAffineIntegers g c ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI := affine_prime_residue_finite g c hc v
  exact separable_closed_orbit_coordinates_of_finite _ _ _
end DotFaltMumford
end

-- FaltActualSectionAffineOrbitPacking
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
theorem actual_prime_geometric_orbit_exists (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    ∃ M : Multiset (K × K), M.Nodup ∧
      (∀ z∈M,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
      (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
        (z∈M ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))) = P)) := by
  classical
  have hp : P.IsPrime := Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hP)
  obtain ⟨M,hM,hCurve,hProd⟩ := affine_prime_split_into_distinct_points (K:=K) g c
    (Fact.out : c≠0) P hp hP.ne_zero
  refine ⟨M,hM,hCurve,?_⟩
  intro z hz
  let F : K × K → Ideal (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) := fun w => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) w.1 w.2
  let Q := F z
  have hQ : Prime Q := prime_geometric_point_ideal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2 hz
  have hQM : Q.IsPrime := Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hQ)
  change z∈M ↔ Q.comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=P
  constructor
  · intro hzM
    have hmem : Q∈M.map F := Multiset.mem_map.mpr ⟨z,hzM,rfl⟩
    have hle : (M.map F).prod≤Q := Ideal.dvd_iff_le.mp (Multiset.dvd_prod hmem)
    have hi : P≤Q.comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))) := Ideal.map_le_iff_le_comap.mp (hProd.trans_le hle)
    exact ((hp.isMaximal hP.ne_zero).eq_of_le (Ideal.comap_ne_top _ hQM.ne_top) hi).symm
  · intro hzP
    have hi : P.map (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))≤Q := Ideal.map_le_iff_le_comap.mpr hzP.ge
    have hle : (M.map F).prod≤Q := hProd.symm.trans_le hi
    have hmem := prime_ideal_mem_of_prod_le Q hQ (M.map F) (by
      intro J hJ
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hJ
      exact prime_geometric_point_ideal (((X:K[X])^(2*g+1)+C (c:K))) w.1 w.2 (hCurve w hw)) hle
    obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp hmem
    have heq : w=z := geometric_point_ideal_injective_on_curve (((X:K[X])^(2*g+1)+C (c:K))) w.1 w.2 z.1 z.2 (hCurve w hw) hz he
    exact heq ▸ hw
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_section_affine_orbit_packing
    (D A B : ℚ[X]) (y : K → K)
    (hD : D.map (Rat.castHom K)≠0) (hcop : IsCoprime (A.map (Rat.castHom K)) (B.map (Rat.castHom K)))
    (hN : (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))≠0)
    (hy : ∀ z∈(D.map (Rat.castHom K)).roots,(y z)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z)
    (hI : (Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c)))≠⊥) :
    let I := Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c))
    let N := (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))
    ∃ (W : K[X]) (M : Ideal (CurveAffineIntegers g c) → Multiset (K × K)),
      (∀ z,N.eval z=0 → (B.map (Rat.castHom K)).eval z≠0 ∧ W.eval z=(A.map (Rat.castHom K)).eval z/(B.map (Rat.castHom K)).eval z) ∧
      (∀ p∈normalizedFactors I,(M p).Nodup ∧
        (∀ z∈M p,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
        (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
          (z∈M p ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=p))) ∧
      (N.roots.map (fun z => (z,-W.eval z)))+
        ((D.map (Rat.castHom K)).roots.map (fun z => (z,y z)))+
        ((D.map (Rat.castHom K)).roots.map (fun z => (z,-y z)))=(normalizedFactors I).bind M := by
  classical
  letI : DecidableEq (K × K) := Classical.decEq _
  letI : DecidableEq (Ideal (CurveAffineIntegers g c)) := Classical.decEq _
  intro I N
  obtain ⟨W,hW,hc,hct⟩ := actual_section_geometric_point_count g c D A B y hD hcop hN hy hI
  let M : Ideal (CurveAffineIntegers g c) → Multiset (K × K) :=
    fun p => if hp : Prime p then (actual_prime_geometric_orbit_exists (K:=K) g c p hp).choose else 0
  have hh (p : Ideal (CurveAffineIntegers g c)) (hp : p∈normalizedFactors I) :
      (M p).Nodup ∧ (∀ z∈M p,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
      (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
        (z∈M p ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=p)) := by
    have hpr : Prime p := prime_of_normalized_factor _ hp
    simpa only [M,dif_pos hpr] using
      (actual_prime_geometric_orbit_exists (K:=K) g c p hpr).choose_spec
  refine ⟨W,M,hW,hh,?_⟩
  exact multiset_of_geometric_counts_eq_closed_orbits (fun z => z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1)
    (fun z => (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))) _ _ M hc
    (fun p hp => (hh p hp).2.1) (fun p hp => (hh p hp).1) (fun p hp => (hh p hp).2.2) hct
end DotFaltMumford
end

-- FaltActualPrimeOrbitRepresentation
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_algHom_coordinates_on_curve (f : (CurveAffineIntegers g c) →ₐ[ℚ] K) :
    (f (yA (2*g+1) c))^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval (f ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))) := by
  have h := congrArg f (yA_sq (2*g+1) c)
  rw [show f ((yA (2*g+1) c)^2)=(f (yA (2*g+1) c))^2 from map_pow f _ _,affine_algHom_eval_polynomial g c f] at h
  simpa only [map_add,map_pow,aeval_X,aeval_C,eval_add,eval_pow,eval_X,eval_C,
    show ∀ r : ℚ, algebraMap ℚ K r=(r:K) from fun r => by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) r] using h
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_quotient_embedding_ext_coordinates (I : Ideal (CurveAffineIntegers g c))
    (ψ φ : ((CurveAffineIntegers g c) ⧸ I) →ₐ[ℚ] K)
    (hx : ψ (Ideal.Quotient.mk I ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X]))))=φ (Ideal.Quotient.mk I ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))))
    (hy : ψ (Ideal.Quotient.mk I (yA (2*g+1) c))=φ (Ideal.Quotient.mk I (yA (2*g+1) c))) : ψ=φ := by
  have h := affine_algHom_ext_coordinates g c (Fact.out : c≠0)
    (ψ.comp (Ideal.Quotient.mkₐ ℚ I)) (φ.comp (Ideal.Quotient.mkₐ ℚ I)) hx hy
  ext z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun h p
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_prime_orbit_representation
    (v : IsDedekindDomain.HeightOneSpectrum (CurveAffineIntegers g c)) :
    ∃ r U V : ℚ[X],r.Monic ∧ 0<r.natDegree ∧ r.natDegree=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ v.asIdeal) ∧
      ∀ (L : Type*) [Field L] [CharZero L] [IsAlgClosed L],
        let f := ((X:L[X])^(2*g+1)+C (c:L))
        let η := Rat.castHom L
        let T := (r.map η).roots.map (fun z => ((U.map η).eval z,(V.map η).eval z))
        T.Nodup ∧ (∀ z∈T,z.2^2=f.eval z.1) ∧
          (∀ z : L × L,z.2^2=f.eval z.1 →
            (z∈T ↔ (contentPointIdeal f z.1 z.2).comap
              (affineSplitBaseMap (K:=L) g c (Fact.out : c≠0))=v.asIdeal)) := by
  have h := actual_affine_prime_separable_closed_orbit g c (Fact.out : c≠0) v
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨r,U,V,hr,hs,hd,hdegree,hrep⟩ := h
  refine ⟨r,U,V,hr,hd,hdegree,?_⟩
  intro L _ _ _ f η T
  obtain ⟨b,hb⟩ := hrep L
  have he : algebraMap ℚ L=η := by
    ext q
    change (algebraMap ℚ L) q=(q:L)
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) q
  have hroot (z : L) (hz : z∈(r.map η).roots) : z∈r.aroots L := by
    change z ∈ (r.map (algebraMap ℚ L)).roots
    rwa [he]
  let F : L → L × L := fun z => ((U.map η).eval z,(V.map η).eval z)
  have hcoords (z : {a : L // a∈r.aroots L}) :
      ((b z) (Ideal.Quotient.mk v.asIdeal ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X])))),(b z) (Ideal.Quotient.mk v.asIdeal (yA (2*g+1) c)))=F z.val := by
    obtain ⟨hx,hy⟩ := hb z
    apply Prod.ext
    · simpa only [F,eval_map,Polynomial.aeval_def,he] using hx
    · simpa only [F,eval_map,Polynomial.aeval_def,he] using hy
  have hi (x : L) (hx : x∈(r.map η).roots) (y : L) (hy : y∈(r.map η).roots) (hxy : F x=F y) :
      x=y := by
    let p : {a : L // a∈r.aroots L} := ⟨x,hroot x hx⟩
    let q : {a : L // a∈r.aroots L} := ⟨y,hroot y hy⟩
    have hh := (hcoords p).trans (hxy.trans (hcoords q).symm)
    have hh' := affine_quotient_embedding_ext_coordinates g c v.asIdeal (b p) (b q)
      (congrArg Prod.fst hh) (congrArg Prod.snd hh)
    exact congrArg Subtype.val (b.injective hh')
  refine ⟨Multiset.Nodup.map_on hi (nodup_roots hs.map),?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    let p : {a : L // a∈r.aroots L} := ⟨a,hroot a ha⟩
    have h := affine_algHom_coordinates_on_curve g c ((b p).comp (Ideal.Quotient.mkₐ ℚ v.asIdeal))
    have hc := hcoords p
    change ((b p) (Ideal.Quotient.mk v.asIdeal (yA (2*g+1) c)))^2=f.eval ((b p) (Ideal.Quotient.mk v.asIdeal ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X]))))) at h
    have h1 : (b p) (Ideal.Quotient.mk v.asIdeal ((algebraMap ℚ[X] (CurveAffineIntegers g c) (X:ℚ[X]))))=(U.map η).eval a := congrArg Prod.fst hc
    have h2 : (b p) (Ideal.Quotient.mk v.asIdeal (yA (2*g+1) c))=(V.map η).eval a := congrArg Prod.snd hc
    rw [h1,h2] at h
    exact h
  · intro z hz
    rw [geometric_point_contraction_iff_embedding g c (Fact.out : c≠0) v.asIdeal z.1 z.2 hz]
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
      let p : {a : L // a∈r.aroots L} := ⟨a,hroot a ha⟩
      exact ⟨b p,congrArg Prod.fst (hcoords p),congrArg Prod.snd (hcoords p)⟩
    · rintro ⟨ψ,hx,hy⟩
      let p := b.symm ψ
      have hps : b p=ψ := b.apply_symm_apply ψ
      apply Multiset.mem_map.mpr
      refine ⟨p.val,?_ ,?_⟩
      · have hh := p.property
        change p.val ∈ (r.map (algebraMap ℚ L)).roots at hh
        rwa [he] at hh
      · have hc := hcoords p
        rw [hps,hx,hy] at hc
        exact hc.symm
end DotFaltMumford
end

-- FaltNormalizedGraphOrbitLog
section
open Polynomial
namespace DotFaltIncidence
open DotFaltActualTensorJet DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem normalized_graph_full_support_product {g k : ℕ} {c : K}
    (s : NormalizedGraphSection g k c) (a b : K) (W : K[X])
    (hw : ∀ z,s.n.eval z=0 → s.B.eval z≠0 ∧ W.eval z=s.A.eval z/s.B.eval z) :
    let T := (s.n.roots.map (fun z => (z,-W.eval z)))+
             (s.D.roots.map (fun z => (z,s.y z)))+
             (s.D.roots.map (fun z => (z,-s.y z)))
    s.graph a b =
      (T.map (fun P => localProjectiveGraphDistance g a b P.1 P.2)).prod *
      graphDistanceToInfinity g a b^(2*k-(2*s.D.natDegree+s.n.natDegree)) := by
  intro T
  rw [←s.graph_eq a b W hw]
  simp only [T,cappedFullSupport,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_apply,
    fullPencilPoint,Option.elim,Multiset.map_replicate,Multiset.prod_replicate]
  ac_rfl
theorem log_multiset_product_of_pos {I : Type*} (T : Multiset I) (f : I → ℝ)
    (h : ∀ x∈T,0<f x) :
    Real.log (T.map f).prod=(T.map (fun x => Real.log (f x))).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha : 0<f a := h a (by simp)
    have ht : ∀ x∈T,0<f x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hn : (T.map f).prod≠0 := by
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hz
      exact (ne_of_gt (ht z hz)) he
    rw [Multiset.map_cons,Multiset.prod_cons,Real.log_mul (ne_of_gt ha) hn,
      Multiset.map_cons,Multiset.sum_cons,ih ht]
theorem normalized_graph_log_affine_orbit_sum {g k : ℕ} {c : K} {I : Type*}
    (s : NormalizedGraphSection g k c) (a b : K) (W : K[X])
    (hw : ∀ z,s.n.eval z=0 → s.B.eval z≠0 ∧ W.eval z=s.A.eval z/s.B.eval z)
    (U : Multiset I) (M : I → Multiset (K × K))
    (hpack : (s.n.roots.map (fun z => (z,-W.eval z)))+
             (s.D.roots.map (fun z => (z,s.y z)))+
             (s.D.roots.map (fun z => (z,-s.y z)))=U.bind M)
    (hp : ∀ P∈U.bind M,0<localProjectiveGraphDistance g a b P.1 P.2)
    (hInf : 0<graphDistanceToInfinity g a b) :
    Real.log (s.graph a b) =
      (U.map (fun q => ((M q).map (fun P =>
        Real.log (localProjectiveGraphDistance g a b P.1 P.2))).sum)).sum +
      (2*k-(2*s.D.natDegree+s.n.natDegree):ℕ)*Real.log (graphDistanceToInfinity g a b) := by
  have h := normalized_graph_full_support_product s a b W hw
  dsimp only at h
  rw [hpack] at h
  rw [h]
  have hP : ((U.bind M).map (fun P => localProjectiveGraphDistance g a b P.1 P.2)).prod≠0 := by
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨z,hz,hzero⟩ := Multiset.mem_map.mp hz
    exact (ne_of_gt (hp z hz)) hzero
  rw [Real.log_mul hP (pow_ne_zero _ (ne_of_gt hInf)),log_multiset_product_of_pos _ _ hp,
    Real.log_pow,Multiset.map_bind,Multiset.sum_bind]
end DotFaltIncidence
end

-- FaltActualDivisorGraphLog
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltIncidence DotFaltActualTensorJet
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
variable {K : Type*} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem normalized_rational_graph_log_is_actual_divisor
    (D A B : ℚ[X]) (s : NormalizedGraphSection g k (c:K))
    (hA : s.A=A.map (Rat.castHom K)) (hB : s.B=B.map (Rat.castHom K)) (hD' : s.D.roots=(D.map (Rat.castHom K)).roots)
    (hD : D.map (Rat.castHom K)≠0)
    (hI : (Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c)))≠⊥) :
    let I := Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c))
    ∃ M : Ideal (CurveAffineIntegers g c) → Multiset (K × K),
      (∀ p∈normalizedFactors I,(M p).Nodup ∧
        (∀ z∈M p,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
        (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
          (z∈M p ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=p))) ∧
      ∀ a b : K, s.value a b≠0 →
        Real.log (s.graph a b) =
          ((normalizedFactors I).map (fun q => ((M q).map (fun P =>
              Real.log (localProjectiveGraphDistance g a b P.1 P.2))).sum)).sum +
          (2*k-(2*s.D.natDegree+s.n.natDegree):ℕ)*Real.log (graphDistanceToInfinity g a b) := by
  intro I
  have hN : s.n=(A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K))) := by rw [NormalizedGraphSection.n,hA,hB]
  have hNc : (A.map (Rat.castHom K))^2-(B.map (Rat.castHom K))^2*(((X:K[X])^(2*g+1)+C (c:K)))≠0 := hN ▸ s.n_ne
  have hCop : IsCoprime (A.map (Rat.castHom K)) (B.map (Rat.castHom K)) := by rw [←hA,←hB]; exact s.cop
  have hY : ∀ z∈(D.map (Rat.castHom K)).roots, (s.y z)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z := by rw [←hD']; exact s.dy
  obtain ⟨W,M,hW,hm,hpack⟩ := actual_section_affine_orbit_packing g c D A B s.y hD hCop hNc hY hI
  have hW' (z : K) (hz : s.n.eval z=0) :
      s.B.eval z≠0 ∧ W.eval z=s.A.eval z/s.B.eval z := by
    rw [hA,hB]
    exact hW z (hN ▸ hz)
  have hpack' : (s.n.roots.map (fun z => (z,-W.eval z)))+
             (s.D.roots.map (fun z => (z,s.y z)))+
             (s.D.roots.map (fun z => (z,-s.y z)))=(normalizedFactors I).bind M := by
    rw [hN,hD']
    exact hpack
  refine ⟨M,hm,?_⟩
  intro a b hval
  apply normalized_graph_log_affine_orbit_sum s a b W hW' _ M hpack'
  · intro P hP
    have hh := hP
    rw [←hpack'] at hh
    have hsep := section_value_ne_zero_excludes_full_tags s.D s.n s.A s.B W s.y a b 0
      s.n_ne s.d_ne hW' hval
    have hne : P≠(a,b) := by
      simp only [Multiset.mem_add,Multiset.mem_map] at hh
      rcases hh with (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩) | ⟨z,hz,rfl⟩
      · intro h
        exact hsep (some (Sum.inl z)) (by simpa [cappedFullSupport] using hz) (congrArg some h)
      · intro h
        exact hsep (some (Sum.inr (z,false))) (by simpa [cappedFullSupport] using hz) (congrArg some h)
      · intro h
        exact hsep (some (Sum.inr (z,true))) (by simpa [cappedFullSupport] using hz) (congrArg some h)
    exact graph_distance_positive_of_ne g a b P.1 P.2 hne.symm
  · unfold graphDistanceToInfinity
    exact div_pos (lt_of_lt_of_le
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _) (le_max_left _ _))
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
end DotFaltMumford
end

-- FaltNormalizeRationalSectionContent
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem normalize_pair_with_coefficient_witness (A B : K[X]) (h : A≠0 ∨ B≠0) :
    ∃ s : K, s≠0 ∧ ((∃ i,A.coeff i=s) ∨ (∃ i,B.coeff i=s)) ∧
      (∀ n, ‖(C s⁻¹*A).coeff n‖≤1) ∧
      (∀ n, ‖(C s⁻¹*B).coeff n‖≤1) ∧
      ((∃ n,(C s⁻¹*A).coeff n=1) ∨ (∃ n,(C s⁻¹*B).coeff n=1)) := by
  let v := normRingSeminorm K
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v 1 A
  obtain ⟨j,hj⟩ := exists_eq_gaussNorm v 1 B
  simp only [one_pow,mul_one] at hi hj
  change A.gaussNorm v 1=‖A.coeff i‖ at hi
  change B.gaussNorm v 1=‖B.coeff j‖ at hj
  have ha (n : ℕ) : ‖A.coeff n‖≤‖A.coeff i‖ := by
    rw [←hi]
    have h0 := le_gaussNorm v A (show (0:ℝ)≤1 by norm_num) n
    rw [one_pow,mul_one] at h0
    change v (A.coeff n)≤_
    exact h0
  have hb (n : ℕ) : ‖B.coeff n‖≤‖B.coeff j‖ := by
    rw [←hj]
    have h0 := le_gaussNorm v B (show (0:ℝ)≤1 by norm_num) n
    rw [one_pow,mul_one] at h0
    change v (B.coeff n)≤_
    exact h0
  have step (s : K) (hs : s≠0) (F : K[X]) (hF : ∀ n,‖F.coeff n‖≤‖s‖) (k : ℕ) :
      ‖(C s⁻¹*F).coeff k‖≤1 := by
    rw [coeff_C_mul,norm_mul,norm_inv,←div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr hs)).mpr (hF k)
  obtain ⟨s,haS,hbS,hcoeff⟩ :
      ∃ s : K, (∀ n,‖A.coeff n‖≤‖s‖) ∧ (∀ n,‖B.coeff n‖≤‖s‖) ∧
        ((∃ n,A.coeff n=s) ∨ (∃ n,B.coeff n=s)) := by
    by_cases hcomp : ‖B.coeff j‖ ≤ ‖A.coeff i‖
    · exact ⟨A.coeff i,ha,fun n => (hb n).trans hcomp,Or.inl ⟨i,rfl⟩⟩
    · exact ⟨B.coeff j,fun n => (ha n).trans (le_of_not_ge hcomp),hb,Or.inr ⟨j,rfl⟩⟩
  have hs : s≠0 := by
    intro he
    have hA : A=0 := Polynomial.ext fun n => by
      simpa only [coeff_zero] using norm_eq_zero.mp (le_antisymm (by simpa [he] using haS n) (norm_nonneg _))
    have hB : B=0 := Polynomial.ext fun n => by
      simpa only [coeff_zero] using norm_eq_zero.mp (le_antisymm (by simpa [he] using hbS n) (norm_nonneg _))
    exact h.elim (fun hz => hz hA) (fun hz => hz hB)
  refine ⟨s,hs,hcoeff,step s hs A haS,step s hs B hbS,?_⟩
  rcases hcoeff with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact Or.inl ⟨n,by rw [coeff_C_mul,hn,inv_mul_cancel₀ hs]⟩
  · exact Or.inr ⟨n,by rw [coeff_C_mul,hn,inv_mul_cancel₀ hs]⟩
theorem normalize_mapped_rational_section_content [CharZero K] (D A B : ℚ[X])
    (h : D*A≠0 ∨ D*B≠0) :
    let e := Rat.castHom K
    ∃ s : ℚ, s≠0 ∧
      ((∃ i,(D*A).coeff i=s) ∨ (∃ i,(D*B).coeff i=s)) ∧
      let D' := C (e s)⁻¹*(D.map e)
      ∀ (N : K[X]) (n : ℕ),
        cappedFullSupport D' N n=cappedFullSupport (D.map e) N n ∧
        (∀ i,‖(D'*(A.map e)).coeff i‖≤1) ∧
        (∀ i,‖(D'*(B.map e)).coeff i‖≤1) ∧
        ((∃ i,(D'*(A.map e)).coeff i=1) ∨ (∃ i,(D'*(B.map e)).coeff i=1)) := by
  intro e
  have hn : (D*A).map e≠0 ∨ (D*B).map e≠0 := h.imp
    (fun h₀ => fun hz => h₀ (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
    (fun h₀ => fun hz => h₀ (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm)))
  obtain ⟨t,ht,hcoef,hA,hB,hU⟩ :=
    normalize_pair_with_coefficient_witness ((D*A).map e) ((D*B).map e) hn
  have hex : ∃ s : ℚ, e s=t ∧ ((∃ i,(D*A).coeff i=s) ∨ (∃ i,(D*B).coeff i=s)) := by
    rcases hcoef with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact ⟨(D*A).coeff i,by simpa only [coeff_map] using hi,Or.inl ⟨i,rfl⟩⟩
    · exact ⟨(D*B).coeff i,by simpa only [coeff_map] using hi,Or.inr ⟨i,rfl⟩⟩
  obtain ⟨s,he,hc⟩ := hex
  have hs : s≠0 := fun hz => ht (by rw [←he,hz,map_zero])
  refine ⟨s,hs,hc,?_⟩
  intro D' N n
  have hroot : D'.roots=(D.map e).roots :=
    roots_C_mul _ (inv_ne_zero (he.symm ▸ ht))
  have hDA : D'*A.map e=C t⁻¹*((D*A).map e) := by
    simp only [D',he,Polynomial.map_mul,mul_assoc]
  have hDB : D'*B.map e=C t⁻¹*((D*B).map e) := by
    simp only [D',he,Polynomial.map_mul,mul_assoc]
  refine ⟨?_,?_⟩
  · simp only [cappedFullSupport,hroot]
  · rw [hDA,hDB]
    exact ⟨hA,hB,hU⟩
end DotFaltReciprocity
end

-- FaltMakeRationalGraphSection
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {K : Type*} [NormedField K] [CharZero K]
theorem normalize_rational_graph_section (g k : ℕ) (c : ℚ) (D A B : ℚ[X])
    (hD : D≠0) (hB : B≠0) (hcop : IsCoprime A B)
    (hN : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hc : 2*D.natDegree+(A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k)
    (hAdeg : (D*A).natDegree≤k) (hBdeg : (D*B).natDegree≤k-(g+1))
    (y : K → K) :
    let e := Rat.castHom K
    (∀ z∈(D.map e).roots,y z^2=(X^(2*g+1)+C (c:K) : K[X]).eval z) →
    ∃ σ : ℚ, σ≠0 ∧ ∃ s : NormalizedGraphSection g k (c:K),
      s.A=A.map e ∧ s.B=B.map e ∧ s.y=y ∧ s.D.natDegree=D.natDegree ∧ s.D.roots=(D.map e).roots ∧
      (∀ N m,cappedFullSupport s.D N m=cappedFullSupport (D.map e) N m) ∧
      (∀ a b,s.value a b*e σ=((D*A).map e).eval a+((D*B).map e).eval a*b) := by
  intro e hy
  obtain ⟨σ,hσ,_,hnorm⟩ :=
    normalize_mapped_rational_section_content (K:=K) D A B (Or.inr (mul_ne_zero hD hB))
  let D' : K[X] := C (e σ)⁻¹*(D.map e)
  have hscale : (e σ)⁻¹≠0 := inv_ne_zero (by simpa only [map_zero] using e.injective.ne hσ)
  have hmap_ne (P : ℚ[X]) (h : P≠0) : P.map e≠0 :=
    fun hz => h (Polynomial.map_injective e e.injective (hz.trans (Polynomial.map_zero e).symm))
  have hdeg (P : ℚ[X]) : (P.map e).natDegree=P.natDegree :=
    natDegree_map_eq_of_injective e.injective P
  have hdeg' (P : ℚ[X]) : (C (e σ)⁻¹*(P.map e)).natDegree=P.natDegree := by
    rw [natDegree_C_mul hscale,hdeg]
  have hroots : D'.roots=(D.map e).roots := roots_C_mul _ hscale
  have hDA : D'*A.map e=C (e σ)⁻¹*((D*A).map e) := by simp only [D',Polynomial.map_mul,mul_assoc]
  have hDB : D'*B.map e=C (e σ)⁻¹*((D*B).map e) := by simp only [D',Polynomial.map_mul,mul_assoc]
  have hNM : (A^2-B^2*(X^(2*g+1)+C c)).map e =
      (A.map e)^2-(B.map e)^2*(X^(2*g+1)+C (c:K)) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
    rfl
  obtain ⟨_,huA,huB,hU⟩ := hnorm 0 0
  let s : NormalizedGraphSection g k (c:K) := {
    D:=D', A:=A.map e, B:=B.map e, y:=y
    d_ne:=mul_ne_zero (C_ne_zero.mpr hscale) (hmap_ne D hD)
    b_ne:=hmap_ne B hB
    cop:=hcop.map (Polynomial.mapRingHom e)
    n_ne:= hNM ▸ hmap_ne _ hN
    cap:=by rw [hdeg' D,←hNM,hdeg]; exact hc
    dy:=by rw [hroots]; exact hy
    adeg:=by rw [hDA,hdeg']; exact hAdeg
    bdeg:=by rw [hDB,hdeg']; exact hBdeg
    aunit:=huA, bunit:=huB, unit:=hU }
  refine ⟨σ,hσ,s,rfl,rfl,rfl,hdeg' D,hroots,fun N m => (hnorm N m).1,?_⟩
  intro a b
  change ((D'*A.map e).eval a+(D'*B.map e).eval a*b)*e σ=_
  simp only [hDA,hDB,eval_mul,eval_C]
  have hσK : e σ≠0 := by simpa only [map_zero] using e.injective.ne hσ
  field_simp <;> ring
end DotFaltIncidence
end

-- FaltRationalSectionActualGraph
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltIncidence DotFaltActualTensorJet
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
variable {K : Type*} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem rational_full_section_ideal_ne_bot (D A B : ℚ[X]) (hD : D≠0) (hB : B≠0) :
    (Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c)))≠⊥ := by
  let E := quadraticAffineIntegralEquiv g c (Fact.out : c≠0)
  have h : E ⟨D*A,D*B⟩=algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c :=
    quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) (D*A) (D*B)
  intro he
  rw [←h,Ideal.span_singleton_eq_bot] at he
  have hh := E.injective (he.trans (map_zero E).symm)
  exact (mul_ne_zero hD hB) (congrArg QuadraticAlgebra.im hh)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem rational_section_normalized_actual_graph
    (D A B : ℚ[X]) (hD : D≠0) (hB : B≠0) (hcop : IsCoprime A B)
    (hN : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hcap : 2*D.natDegree+(A^2-B^2*(X^(2*g+1)+C c)).natDegree≤2*k)
    (hAdeg : (D*A).natDegree≤k) (hBdeg : (D*B).natDegree≤k-(g+1))
    (y : K → K) (hy : ∀ z∈(D.map (Rat.castHom K)).roots,(y z)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z) :
    let I := Ideal.span ({algebraMap ℚ[X] (CurveAffineIntegers g c) (D*A)+algebraMap ℚ[X] (CurveAffineIntegers g c) (D*B)*yA (2*g+1) c} : Set (CurveAffineIntegers g c))
    ∃ σ : ℚ, σ≠0 ∧ ∃ (s : NormalizedGraphSection g k (c:K)) (M : Ideal (CurveAffineIntegers g c) → Multiset (K × K)),
      (∀ a b,s.value a b*(Rat.castHom K) σ=((D*A).map (Rat.castHom K)).eval a+((D*B).map (Rat.castHom K)).eval a*b) ∧
      (∀ p∈normalizedFactors I,(M p).Nodup ∧ (∀ z∈M p,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
        (∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
          (z∈M p ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=p))) ∧
      ∀ a b : K,s.value a b≠0 →
        Real.log (s.graph a b) =
          ((normalizedFactors I).map (fun q => ((M q).map (fun P =>
              Real.log (localProjectiveGraphDistance g a b P.1 P.2))).sum)).sum +
          (2*k-(2*D.natDegree+(A^2-B^2*(X^(2*g+1)+C c)).natDegree):ℕ)*
            Real.log (graphDistanceToInfinity g a b) := by
  intro I
  obtain ⟨σ,hσ,s,hA,hBs,_,hDdeg,hRoots,_,hVal⟩ :=
    normalize_rational_graph_section (K:=K) g k c D A B hD hB hcop hN hcap hAdeg hBdeg y hy
  obtain ⟨M,hM,hMlog⟩ := normalized_rational_graph_log_is_actual_divisor g k c D A B
    s hA hBs hRoots (map_ne_zero hD) (rational_full_section_ideal_ne_bot g c D A B hD hB)
  refine ⟨σ,hσ,s,M,hVal,hM,?_⟩
  have hn : s.n=(A^2-B^2*(X^(2*g+1)+C c)).map (Rat.castHom K) := by
    rw [NormalizedGraphSection.n,hA,hBs]
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,show (Rat.castHom K) c=(c:K) from rfl]
  intro a b hne
  have hh := hMlog a b hne
  rw [hDdeg,hn,natDegree_map_eq_of_injective (Rat.castHom K).injective] at hh
  exact hh
end DotFaltMumford
end

-- FaltActualOrbitMultisetAgreement
section
namespace DotFaltMumford
theorem actual_orbit_multisets_equal_of_contraction
    {X P : Type*} (valid : X → Prop) (C : X → P) (p : P)
    (A B : Multiset X) (hA : A.Nodup) (hB : B.Nodup)
    (hVA : ∀ z∈A,valid z) (hVB : ∀ z∈B,valid z)
    (hMA : ∀ z,valid z → (z∈A ↔ C z=p))
    (hMB : ∀ z,valid z → (z∈B ↔ C z=p)) : A=B := by
  apply (Multiset.Nodup.ext hA hB).mpr
  intro z
  constructor
  · intro hz
    exact (hMB z (hVA z hz)).mpr ((hMA z (hVA z hz)).mp hz)
  · intro hz
    exact (hMA z (hVB z hz)).mpr ((hMB z (hVB z hz)).mp hz)
end DotFaltMumford
end

-- FaltCanonicalRationalOrbitChart
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltIncidence DotFaltActualTensorJet
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def chartRootPoints {K : Type} [Field K] [CharZero K]
    (r U V : ℚ[X]) : Multiset (K × K) :=
  let e := Rat.castHom K
  (r.map e).roots.map fun z => ((U.map e).eval z,(V.map e).eval z)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
structure ActualOrbitChart (P : Ideal (CurveAffineIntegers g c)) where
  r : ℚ[X]
  U : ℚ[X]
  V : ℚ[X]
  monic : r.Monic
  deg_pos : 0<r.natDegree
  deg_eq : r.natDegree=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P)
  orbit : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let f := ((X:K[X])^(2*g+1)+C (c:K))
    let T := chartRootPoints (K:=K) r U V
    T.Nodup ∧ (∀ z∈T,z.2^2=f.eval z.1) ∧
      (∀ z : K × K,z.2^2=f.eval z.1 →
        (z∈T ↔ (contentPointIdeal f z.1 z.2).comap
          (affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))=P))
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualOrbitChart (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) : ActualOrbitChart g c P :=
  Classical.choice (by
    let v : HeightOneSpectrum (CurveAffineIntegers g c) := ⟨P,Ideal.isPrime_iff_bot_or_prime.mpr (Or.inr hP),hP.ne_zero⟩
    obtain ⟨r,U,V,hr,hd,hde,horbit⟩ := actual_prime_orbit_representation g c v
    exact ⟨⟨r,U,V,hr,hd,hde,horbit⟩⟩)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualClosedOrbitPoints {K : Type} [Field K] [CharZero K]
    (P : Ideal (CurveAffineIntegers g c)) : Multiset (K × K) := by
  classical
  exact if hp : Prime P then
    let C := actualOrbitChart g c P hp
    chartRootPoints C.r C.U C.V else 0
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actualClosedOrbitPoints_prime {K : Type} [Field K] [CharZero K]
    (P : Ideal (CurveAffineIntegers g c)) (hp : Prime P) :
    let C := actualOrbitChart g c P hp
    actualClosedOrbitPoints (K:=K) g c P=chartRootPoints C.r C.U C.V := by
  simp [actualClosedOrbitPoints,hp]
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actualClosedOrbitPoints_matches {P : Ideal (CurveAffineIntegers g c)}
    (hp : Prime P) (M : Multiset (K × K)) (hM : M.Nodup)
    (hc : ∀ z∈M,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1)
    (hm : ∀ z : K × K,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 →
      (z∈M ↔ (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=P)) :
    M=actualClosedOrbitPoints (K:=K) g c P := by
  rw [actualClosedOrbitPoints_prime g c P hp]
  obtain ⟨hd,hv,hh⟩ := (actualOrbitChart g c P hp).orbit K
  exact actual_orbit_multisets_equal_of_contraction (fun z => z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1)
    (fun z => (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2).comap (((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))) P M _ hM hd hc hv hm hh
end DotFaltMumford
end

-- FaltActualSignedSectionClosedOrbit
section
open Polynomial
namespace DotFaltGraphHomogenize
noncomputable def orbitSectionValue (A B U V : ℚ[X]) : ℚ[X] :=
  A.comp U + B.comp U * V
theorem orbit_section_value_eval {L : Type*} [Field L] (e : ℚ →+* L)
    (A B U V : ℚ[X]) (z : L) :
    ((orbitSectionValue A B U V).map e).eval z =
      (A.map e).eval ((U.map e).eval z) +
      (B.map e).eval ((U.map e).eval z)*(V.map e).eval z := by
  simp only [orbitSectionValue,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_comp,eval_add,eval_mul,eval_comp]
theorem signed_section_closed_orbit {L : Type*} [NormedField L]
    (e : ℚ →+* L) (r A₁ B₁ A₀ B₀ U V : ℚ[X])
    (hr : r.Monic) (hs : (r.map e).Splits)
    (F : L → L → ℝ) (Ω E : ℝ)
    (hp : ∀ z∈(r.map e).roots,
      ((orbitSectionValue A₁ B₁ U V).map e).eval z≠0)
    (hq : ∀ z∈(r.map e).roots,
      ((orbitSectionValue A₀ B₀ U V).map e).eval z≠0)
    (hloc : ∀ z∈(r.map e).roots,
      let x := (U.map e).eval z
      let y := (V.map e).eval z
      |F x y-(-Real.log ‖((A₁.map e).eval x+(B₁.map e).eval x*y)/
        ((A₀.map e).eval x+(B₀.map e).eval x*y)‖+Ω)|≤E) :
    |((r.map e).roots.map (fun z => F ((U.map e).eval z) ((V.map e).eval z))).sum -
      Real.log ‖e ((Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₀ B₀ U V)))/
                  (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₁ B₁ U V))))‖ -
      (r.natDegree:ℝ)*Ω| ≤ (r.natDegree:ℝ)*E := by
  have hcard : (r.map e).roots.card=r.natDegree :=
    hs.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective e.injective r)
  rw [←hcard]
  apply closed_point_log_defect_of_geometric_root_bound e r _ _ hr hs _ Ω E hq hp
  intro z hz
  have h := hloc z hz
  dsimp only at h
  rw [orbit_section_value_eval,orbit_section_value_eval]
  rw [←inv_div, norm_inv, Real.log_inv]
  rw [←sub_add_eq_sub_sub]
  exact h
end DotFaltGraphHomogenize
end

-- FaltActualOrbitSectionNonzero
section
open Polynomial
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltGraphHomogenize
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c≠0)
variable {K : Type*} [NormedField K] [CharZero K]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem section_value_nonzero_on_actual_orbit (P : Ideal (CurveAffineIntegers g c)) (r U V A B : ℚ[X])
    (hAB : algebraMap ℚ[X] (CurveAffineIntegers g c) A+algebraMap ℚ[X] (CurveAffineIntegers g c) B*yA (2*g+1) c∉P)
    (hOrbit : ∀ z∈(r.map (Rat.castHom K)).roots,
      let a := (U.map (Rat.castHom K)).eval z
      let b := (V.map (Rat.castHom K)).eval z
      b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a ∧
        (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b).comap (affineSplitBaseMap (K:=K) g c hc)=P) :
    ∀ z∈(r.map (Rat.castHom K)).roots,((orbitSectionValue A B U V).map (Rat.castHom K)).eval z≠0 := by
  intro z hz
  let a := (U.map (Rat.castHom K)).eval z
  let b := (V.map (Rat.castHom K)).eval z
  obtain ⟨hcurve,hP⟩ := hOrbit z hz
  change b^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval a at hcurve
  let F := rational_geometric_eval g c hc a b hcurve
  have hf := rational_geometric_eval_coordinates g c hc a b hcurve
  have hker : (contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) a b).comap (affineSplitBaseMap (K:=K) g c hc)=
      RingHom.ker F.toRingHom := by
    rw [←geometric_point_ideal_kernel (((X:K[X])^(2*g+1)+C (c:K))) a b hcurve]
    rfl
  let w : (CurveAffineIntegers g c) := algebraMap ℚ[X] (CurveAffineIntegers g c) A+algebraMap ℚ[X] (CurveAffineIntegers g c) B*yA (2*g+1) c
  have hw : F w≠0 := by
    intro hz₀
    apply hAB
    rw [←hP,hker]
    exact hz₀
  have hval := affine_algHom_eval_section g c F A B
  change F w=aeval (F (algebraMap ℚ[X] (CurveAffineIntegers g c) X)) A+
      aeval (F (algebraMap ℚ[X] (CurveAffineIntegers g c) X)) B*F (yA (2*g+1) c) at hval
  have hx : F (algebraMap ℚ[X] (CurveAffineIntegers g c) X)=a := hf.1
  have hy : F (yA (2*g+1) c)=b := hf.2
  rw [hx,hy] at hval
  have he : algebraMap ℚ K=(Rat.castHom K) := by
    ext q
    change (algebraMap ℚ K) q=(q:K)
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
  rw [orbit_section_value_eval]
  simpa only [hval,Polynomial.aeval_def,he,eval_map,a,b] using hw
end DotFaltMumford
end

-- FaltGlobalClosedPointPrincipalDefect
section
open scoped BigOperators
namespace DotFaltGraphHomogenize
open DotFaltReciprocity
theorem global_closed_point_principal_defect
    {Q : Type*} (S : Finset ℕ) (T : Finset Q)
    (coef : Q → ℝ) (n : ℝ) (normVal : Q → ℚ)
    (hN : ∀ q ∈ T, (normVal q).num.natAbs.factorization.support ⊆ S)
    (hD : ∀ q ∈ T, (normVal q).den.factorization.support ⊆ S)
    (hne : ∀ q ∈ T,normVal q≠0)
    (hdeg : ∑ q ∈ T,coef q=0) (hdegBound : ∑ q ∈ T,|coef q|≤n)
    (arch : Q → ℝ) (fin : ℕ → Q → ℝ) (a E : ℝ) (scale loss : ℕ → ℝ)
    (hE : 0≤E) (hloss : ∀ p ∈ S,0≤loss p)
    (hArch : ∀ q ∈ T, |arch q-Real.log |(normVal q:ℝ)|-a|≤E)
    (hFin : ∀ p ∈ S,∀ q ∈ T,|fin p q-ratFiniteLog (normVal q) p-scale p|≤loss p) :
    |∑ q ∈ T,coef q*(arch q+∑ p ∈ S,fin p q)|≤n*(E+∑ p ∈ S,loss p) := by
  classical
  let H := a+∑ p ∈ S,scale p
  have hq (q : Q) (hq : q∈T) :
      |arch q+(∑ p ∈ S,fin p q)-H|≤E+∑ p ∈ S,loss p := by
    have hbase := rational_orbit_norm_log_cancellation (normVal q) (hne q hq) S (hN q hq) (hD q hq)
    have heq : arch q+(∑ p ∈ S,fin p q)-H =
        (arch q-Real.log |(normVal q:ℝ)|-a)+
        ∑ p ∈ S,(fin p q-ratFiniteLog (normVal q) p-scale p) := by
      simp only [H,Finset.sum_sub_distrib]
      linarith only [hbase]
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (hArch q hq)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => hFin p hp q hq)))
  have ht : (∑ q ∈ T,coef q*(arch q+∑ p ∈ S,fin p q)) =
      ∑ q ∈ T,coef q*(arch q+(∑ p ∈ S,fin p q)-H) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hdeg,zero_mul,sub_zero]
  have hl : 0≤E+∑ p ∈ S,loss p := add_nonneg hE (Finset.sum_nonneg hloss)
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ T,|coef q| * (E+∑ p ∈ S,loss p) := by
      apply Finset.sum_le_sum
      intro q h
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hq q h) (abs_nonneg _)
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hdegBound hl
end DotFaltGraphHomogenize
end

-- FaltGlobalWeightedClosedPointDefect
section
open scoped BigOperators
namespace DotFaltGraphHomogenize
open DotFaltReciprocity
theorem global_weighted_closed_point_principal_defect
    {Q : Type*} (S : Finset ℕ) (T : Finset Q)
    (coef deg : Q → ℝ) (n : ℝ) (normVal : Q → ℚ)
    (hN : ∀ q ∈ T, (normVal q).num.natAbs.factorization.support ⊆ S)
    (hD : ∀ q ∈ T, (normVal q).den.factorization.support ⊆ S)
    (hne : ∀ q ∈ T,normVal q≠0)
    (hdeg : ∑ q ∈ T,coef q*deg q=0)
    (hdegBound : ∑ q ∈ T,|coef q| *deg q≤n)
    (arch : Q → ℝ) (fin : ℕ → Q → ℝ) (a E : ℝ) (scale loss : ℕ → ℝ)
    (hE : 0≤E) (hloss : ∀ p ∈ S,0≤loss p)
    (hArch : ∀ q ∈ T, |arch q-Real.log |(normVal q:ℝ)|-deg q*a|≤deg q*E)
    (hFin : ∀ p ∈ S,∀ q ∈ T,|fin p q-ratFiniteLog (normVal q) p-deg q*scale p|≤deg q*loss p) :
    |∑ q ∈ T,coef q*(arch q+∑ p ∈ S,fin p q)|≤n*(E+∑ p ∈ S,loss p) := by
  classical
  let H := a+∑ p ∈ S,scale p
  have hq (q : Q) (hq : q∈T) :
      |arch q+(∑ p ∈ S,fin p q)-deg q*H|≤deg q*(E+∑ p ∈ S,loss p) := by
    have hbase := rational_orbit_norm_log_cancellation (normVal q) (hne q hq) S (hN q hq) (hD q hq)
    have heq : arch q+(∑ p ∈ S,fin p q)-deg q*H =
        (arch q-Real.log |(normVal q:ℝ)|-deg q*a)+
        ∑ p ∈ S,(fin p q-ratFiniteLog (normVal q) p-deg q*scale p) := by
      simp only [H,Finset.sum_sub_distrib,mul_add,Finset.mul_sum]
      linarith only [hbase]
    rw [heq]
    rw [mul_add,Finset.mul_sum]
    exact (abs_add_le _ _).trans (add_le_add (hArch q hq)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => hFin p hp q hq)))
  have ht : (∑ q ∈ T,coef q*(arch q+∑ p ∈ S,fin p q)) =
      ∑ q ∈ T,coef q*(arch q+(∑ p ∈ S,fin p q)-deg q*H) := by
    simp only [mul_sub,←mul_assoc,Finset.sum_sub_distrib,←Finset.sum_mul,hdeg,zero_mul,sub_zero]
  have hl : 0≤E+∑ p ∈ S,loss p := add_nonneg hE (Finset.sum_nonneg hloss)
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ T,(|coef q| *deg q) * (E+∑ p ∈ S,loss p) := by
      apply Finset.sum_le_sum
      intro q h
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hq q h) (abs_nonneg _)
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hdegBound hl
end DotFaltGraphHomogenize
end
