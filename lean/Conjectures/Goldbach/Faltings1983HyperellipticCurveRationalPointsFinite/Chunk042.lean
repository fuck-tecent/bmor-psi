import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk041

-- FaltReducedPrimitiveOrbitPacking
section
open scoped nonZeroDivisors
open Polynomial UniqueFactorizationMonoid
namespace DotFaltMumford
open DotFaltReciprocity DotFaltInvolution DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) := DotFaltGeometricIntegral.geometric_affine_dedekind
  (2*g+1) (c:K) (by exact_mod_cast (Fact.out : c≠0))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_actual_orbit_packing (u v : ℚ[X]) (hu : u.Monic)
    (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C c))) :
    ((u.map (Rat.castHom K)).roots.map fun a => (a,-((v.map (Rat.castHom K)).eval a))) =
      (normalizedFactors (primitiveAffineIdeal g c u v)).bind
        (actualClosedOrbitPoints (K:=K) g c) := by
  classical
  let q := u.map (Rat.castHom K)
  let w := v.map (Rat.castHom K)
  let I := primitiveAffineIdeal g c u v
  let T := q.roots.map fun a => (a,-w.eval a)
  let C₀ := fun z : K × K => contentPointIdeal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2
  let M := actualClosedOrbitPoints (K:=K) g c
  have hq : q.Monic := hu.map (Rat.castHom K)
  have hf : ((((X:ℚ[X])^(2*g+1)+C c))).map (Rat.castHom K)=(((X:K[X])^(2*g+1)+C (c:K))) := by
    simp only [Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C] <;> rfl
  have hqd : q∣(((X:K[X])^(2*g+1)+C (c:K)))-w^2 := by
    have h := map_dvd (Polynomial.mapRingHom (Rat.castHom K)) hd
    change u.map (Rat.castHom K) ∣ ((((X:ℚ[X])^(2*g+1)+C c))-v^2).map (Rat.castHom K) at h
    rw [Polynomial.map_sub,Polynomial.map_pow,hf] at h
    exact h
  have hqc : IsCoprime q (((X:K[X])^(2*g+1)+C (c:K))) := by
    have h := hc.map (Polynomial.mapRingHom (Rat.castHom K))
    change IsCoprime (u.map (Rat.castHom K)) (((((X:ℚ[X])^(2*g+1)+C c))).map (Rat.castHom K)) at h
    rwa [hf] at h
  have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp (primitiveAffineIdealUnit g c (Fact.out : c≠0) u v).property
  have hT (z : K × K) (hz : z∈T) : z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 := by
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    exact split_separable_primitive_point_lies_on_curve (((X:K[X])^(2*g+1)+C (c:K))) q w hq.ne_zero hqd ha
  have hMapped : I.map ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))=(T.map C₀).prod := by
    rw [show I=primitiveAffineIdeal g c u v from rfl,affine_split_map_primitive g c (Fact.out : c≠0)]
    change splitPrimitiveIdeal (DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K)))) q w=_
    let Y := DotFaltOverlap.y (((X:K[X])^(2*g+1)+C (c:K)))
    let i : K[X] →+* (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K)))) := algebraMap K[X] (DotFaltOverlap.A (((X:K[X])^(2*g+1)+C (c:K))))
    have hY : Y^2=i (((X:K[X])^(2*g+1)+C (c:K))) := by
      have hh := AdjoinRoot.eval₂_root (X^2-C (((X:K[X])^(2*g+1)+C (c:K))) : (K[X])[X])
      simpa only [i,AdjoinRoot.algebraMap_eq,Y,DotFaltOverlap.y,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
    have hqprod : q=(q.roots.map (fun a => X-C a)).prod :=
      (IsAlgClosed.splits q).eq_prod_roots_of_monic hq
    have hfact := splitPrimitiveIdeal_root_multiset Y (((X:K[X])^(2*g+1)+C (c:K))) w q.roots hY
      (by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:K)≠0)).map (C : K →+* K[X]))
      (hqprod ▸ hqd) (hqprod ▸ hqc)
    calc
      splitPrimitiveIdeal Y q w = (q.roots.map (splitMumfordPointIdeal Y w)).prod := by
        calc
          _ = splitPrimitiveIdeal Y (q.roots.map (fun a => X-C a)).prod w :=
            congrArg (fun p => splitPrimitiveIdeal Y p w) hqprod
          _ = _ := hfact
      _ = (T.map C₀).prod := by
        simp only [T,Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro a _
        exact primitive_point_ideal_eq_content (((X:K[X])^(2*g+1)+C (c:K))) w a
  have hFactors : normalizedFactors (I.map ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))=T.map C₀ := by
    rw [hMapped,normalizedFactors_prod_of_prime]
    intro P hP
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hP
    exact prime_geometric_point_ideal (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2 (hT z hz)
  have hcounts (z : K × K) (hz : z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) :
      T.count z=(normalizedFactors I).count ((C₀ z).comap ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))) := by
    have h := actual_prime_multiplicity_unchanged_by_splitting (K:=K) g c I hI z.1 z.2 hz
    change (normalizedFactors (I.map ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))).count (C₀ z)=(normalizedFactors I).count ((C₀ z).comap ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))) at h
    rw [hFactors] at h
    have hfilters : T.filter (fun a => C₀ z=C₀ a)=T.filter (fun a => z=a) := by
      apply Multiset.filter_congr
      intro a ha
      constructor
      · exact geometric_point_ideal_injective_on_curve (((X:K[X])^(2*g+1)+C (c:K))) z.1 z.2 a.1 a.2 hz (hT a ha)
      · exact congrArg C₀
    rw [Multiset.count_map,hfilters] at h
    simpa only [Multiset.count,Multiset.countP_eq_card_filter] using h
  have hOrbits (P : Ideal (CurveAffineIntegers g c)) (hp : P∈normalizedFactors I) :
      (M P).Nodup ∧ (∀ z∈M P,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
        (∀ z, z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 → (z∈M P ↔ (C₀ z).comap ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))=P)) := by
    have hPr := prime_of_normalized_factor _ hp
    have h := (actualOrbitChart g c P hPr).orbit K
    change (actualClosedOrbitPoints (K:=K) g c P).Nodup ∧
      (∀ z∈actualClosedOrbitPoints (K:=K) g c P,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) ∧
      (∀ z,z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1 → (z∈actualClosedOrbitPoints (K:=K) g c P ↔ (C₀ z).comap ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0)))=P))
    rw [actualClosedOrbitPoints_prime g c P hPr]
    exact h
  exact multiset_of_geometric_counts_eq_closed_orbits
    (fun z : K×K => z.2^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z.1) (fun z => (C₀ z).comap ((affineSplitBaseMap (K:=K) g c (Fact.out : c≠0))))
    T (normalizedFactors I) M hT (fun p hp => (hOrbits p hp).2.1)
    (fun p hp => (hOrbits p hp).1) (fun p hp => (hOrbits p hp).2.2) hcounts
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_actual_degree (u v : ℚ[X]) (hu : u.Monic)
    (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C c))) :
    actualAffineIdealDegree g c (primitiveAffineIdeal g c u v)=u.natDegree := by
  classical
  have h := congrArg Multiset.card (reduced_primitive_actual_orbit_packing (K:=ℂ) g c u v hu hd hc)
  rw [Multiset.card_map,←(IsAlgClosed.splits (u.map (Rat.castHom ℂ))).natDegree_eq_card_roots,
    natDegree_map,Multiset.card_bind] at h
  unfold actualAffineIdealDegree
  rw [h]
  congr 1
  apply Multiset.map_congr rfl
  intro P hp
  exact (actual_orbit_card_eq_finrank (K:=ℂ) P (prime_of_normalized_factor _ hp)).symm
end DotFaltMumford
end

-- FaltReducedPrimitiveOrbitCoords
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltReciprocity DotFaltInvolution DotFaltAffineIntegral DotFaltOverlap
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem reduced_primitive_orbit_coords (u v : ℚ[X]) (hu : u.Monic) (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2)
    (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C c))) (P : Ideal (CurveAffineIntegers g c)) (hP : P∈normalizedFactors (primitiveAffineIdeal g c u v))
    (z : K × K) (hz : z∈actualClosedOrbitPoints (K:=K) g c P) :
    z.1∈(u.map (Rat.castHom K)).roots ∧ z.2= -((v.map (Rat.castHom K)).eval z.1) ∧ z.2≠0 := by
  have he := reduced_primitive_actual_orbit_packing (K:=K) g c u v hu hd hc
  have hm := Multiset.mem_bind.mpr ⟨P,hP,hz⟩
  rw [←he] at hm
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hm
  refine ⟨ha,rfl,?_⟩
  have hcc := hc.map (Polynomial.mapRingHom (Rat.castHom K))
  change IsCoprime (u.map (Rat.castHom K)) (((((X:ℚ[X])^(2*g+1)+C c))).map (Rat.castHom K)) at hcc
  have hf : ((((X:ℚ[X])^(2*g+1)+C c))).map (Rat.castHom K)=(((X:K[X])^(2*g+1)+C (c:K))) := by simp
  rw [hf] at hcc
  have hnot : ((((X:K[X])^(2*g+1)+C (c:K)))).eval a≠0 := by
    intro hh
    obtain ⟨A,B,hab⟩ := hcc
    have h := congrArg (fun p : K[X] => p.eval a) hab
    have hzero : (u.map (Rat.castHom K)).eval a=0 :=
      (mem_roots (hu.map (Rat.castHom K)).ne_zero).mp ha
    simp only [eval_add,eval_mul,eval_one,hzero,hh,mul_zero,zero_add,zero_ne_one] at h
  have hV := actual_orbit_curve_eq P (prime_of_normalized_factor _ hP) _ hz
  simp only [eval_add,eval_pow,eval_X,eval_C] at hnot
  intro hh
  rw [hh,zero_pow (by decide : (2:ℕ)≠0)] at hV
  exact hnot hV.symm
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem reduced_primitive_prime_ordinate_not_mem (u v : ℚ[X]) (hu : u.Monic) (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2)
    (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C c))) (P : Ideal (CurveAffineIntegers g c)) (hP : P∈normalizedFactors (primitiveAffineIdeal g c u v)) :
    yA (2*g+1) c∉P := by
  have hPr := prime_of_normalized_factor _ hP
  let C₀ := actualOrbitChart g c P hPr
  let T := actualClosedOrbitPoints (K:=ℂ) g c P
  have ht : 0<T.card := by
    rw [show T.card=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P) from actual_orbit_card_eq_finrank (K:=ℂ) P hPr,←C₀.deg_eq]
    exact C₀.deg_pos
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp ht
  have hnon := (reduced_primitive_orbit_coords g c u v hu hd hc P hP z hz).2.2
  have hz' := hz
  change z∈actualClosedOrbitPoints (K:=ℂ) g c P at hz'
  rw [actualClosedOrbitPoints_prime g c P hPr] at hz'
  obtain ⟨_,hC,hcp⟩ := C₀.orbit ℂ
  have hEq := hC z hz'
  have hP' := (hcp z hEq).mp hz'
  let F := (rational_geometric_eval g c (Fact.out : c≠0) z.1 z.2 hEq)
  have he := (rational_geometric_eval_coordinates g c (Fact.out : c≠0) z.1 z.2 hEq).2
  change F (yA (2*g+1) c)=z.2 at he
  intro h
  rw [←hP',←geometric_point_ideal_kernel _ _ _ hEq] at h
  change F (yA (2*g+1) c)=0 at h
  exact hnon (he.symm.trans h)
end DotFaltMumford
end

-- FaltActualMatchedReflectionPairLocal
section
open UniqueFactorizationMonoid
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltReciprocity DotFaltIncidence DotFaltActualTensorJet DotFaltAffineIntegral
variable {g : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_local_reflection_pair_lower {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
    (P Q : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hQ : actualClosedOrbitPoints (K:=K) g c Q =
      (actualClosedOrbitPoints (K:=K) g c P).map (fun z => (z.1,-z.2)))
    (C : ℝ) (hC : 0≤C)
    (h : ∀ x∈actualClosedOrbitPoints (K:=K) g c P,
         ∀ y∈actualClosedOrbitPoints (K:=K) g c P,
          -C≤-Real.log (localProjectiveGraphDistance g x.1 x.2 y.1 (-y.2))) :
    actualLocalMatchedReflectionHeight (K:=K) P-(Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)^2*C≤
      localActualAffinePrimePair (K:=K) P Q := by
  classical
  let T := actualClosedOrbitPoints (K:=K) g c P
  let e := fun z : K × K => (z.1,-z.2)
  let f := fun x y : K × K => -Real.log (localProjectiveGraphDistance g x.1 x.2 y.1 y.2)
  have hh := multiset_pair_sum_ge_matched T e f C hC h
  rw [show T.card=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P) from actual_orbit_card_eq_finrank (K:=K) P hP] at hh
  unfold localActualAffinePrimePair actualLocalMatchedReflectionHeight
  rw [hQ]
  simp only [Multiset.map_map]
  change _≤ (T.map (fun x => (T.map (f x ∘ e)).sum)).sum
  convert hh using 2
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  exact congrArg (fun t : ℝ => -Real.log t) (local_graph_distance_comm g x.1 (-x.2) x.1 x.2)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem local_projective_graph_distance_nonneg {K : Type*} [NormedField K]
    (g : ℕ) (x y z t : K) : 0≤localProjectiveGraphDistance g x y z t := by
  unfold localProjectiveGraphDistance
  refine div_nonneg ?_ (by positivity)
  let F : WedgeCoords g × WedgeCoords g → ℝ := fun ij =>
    ‖powOrdinate g x y ij.1*powOrdinate g z t ij.2-
      powOrdinate g x y ij.2*powOrdinate g z t ij.1‖
  let j : WedgeCoords g × WedgeCoords g := (Sum.inr (),Sum.inr ())
  exact (show 0≤F j from norm_nonneg _).trans (Finset.le_sup' F (Finset.mem_univ j))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_matched_reflection_pair_arch_lower (P Q : Ideal (CurveAffineIntegers g c)) (hP : Prime P)
    (hQ : actualClosedOrbitPoints (K:=ℂ) g c Q =
      (actualClosedOrbitPoints (K:=ℂ) g c P).map (fun z => (z.1,-z.2))) :
    actualLocalMatchedReflectionHeight (K:=ℂ) P-
      (Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)^2*Real.log (2*(1+‖(c:ℂ)‖)^2)≤
      localActualAffinePrimePair (K:=ℂ) P Q := by
  let L := 1+‖(c:ℂ)‖
  have hL : 1≤L := by dsimp [L]; linarith only [norm_nonneg (c:ℂ)]
  have hB : 1≤2*L^2 := by nlinarith only [(show 1≤L^2 from one_le_pow₀ hL)]
  apply actual_local_reflection_pair_lower P Q hP hQ _ (Real.log_nonneg hB)
  intro x hx y hy
  have hyc : (-y.2)^2=y.1^(2*g+1)+(c:ℂ) := by rw [neg_sq,actual_orbit_curve_eq P hP y hy]
  have htri (x y : ℂ) : ‖x-y‖≤2*max ‖x‖ ‖y‖ :=
    (norm_sub_le x y).trans (by linarith only [le_max_left ‖x‖ ‖y‖,le_max_right ‖x‖ ‖y‖])
  have h := local_graph_distance_uniform_bound 2 (by norm_num) htri g x.1 x.2 y.1 (-y.2) L hL
    (arch_ordinate_uniform_bound g _ _ _ (actual_orbit_curve_eq P hP x hx))
    (arch_ordinate_uniform_bound g _ _ _ hyc)
  by_cases hz : localProjectiveGraphDistance g x.1 x.2 y.1 (-y.2)=0
  · rw [hz,Real.log_zero,neg_zero]
    exact neg_nonpos.mpr (Real.log_nonneg hB)
  · exact neg_le_neg (Real.log_le_log
      (lt_of_le_of_ne (local_projective_graph_distance_nonneg _ _ _ _ _) (Ne.symm hz)) h)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_matched_reflection_pair_finite_lower (a : ℤ) [Fact ((a:ℚ)≠0)] (p : ℕ)
    (P Q : Ideal (CurveAffineIntegers g (a:ℚ))) (hP : Prime P)
    (hQ : ∀ [Fact p.Prime], actualClosedOrbitPoints (K:=PadicAlgCl p) g (a:ℚ) Q =
      (actualClosedOrbitPoints (K:=PadicAlgCl p) g (a:ℚ) P).map (fun z => (z.1,-z.2))) :
    actualFiniteMatchedReflectionHeight p P≤actualAffinePrimePairFinite p P Q := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [actualFiniteMatchedReflectionHeight,dif_pos hp,actualAffinePrimePairFinite,dif_pos hp]
    have hh := actual_local_reflection_pair_lower (K:=PadicAlgCl p) P Q hP hQ 0 le_rfl ?_
    · simpa only [mul_zero,sub_zero] using hh
    · intro x hx y hy
      have hyc : (-y.2)^2=y.1^(2*g+1)+((a:ℚ):PadicAlgCl p) := by rw [neg_sq,actual_orbit_curve_eq P hP y hy]
      have hna := PadicAlgCl.isNonarchimedean p
      have htri (z w : PadicAlgCl p) : ‖z-w‖≤1*max ‖z‖ ‖w‖ := by
        simpa only [sub_eq_add_neg,norm_neg,one_mul] using hna z (-w)
      have hc := actual_integral_curve_finite_norm_le_one p a
      have h := local_graph_distance_uniform_bound 1 (by norm_num) htri g x.1 x.2 y.1 (-y.2) 1 le_rfl
        (by simpa only [one_mul] using (nonarch_ordinate_uniform_bound hna g _ _ _ hc
          (actual_orbit_curve_eq P hP x hx)))
        (by simpa only [one_mul] using (nonarch_ordinate_uniform_bound hna g _ _ _ hc hyc))
      rw [neg_zero]
      apply neg_nonneg.mpr
      exact Real.log_nonpos (local_projective_graph_distance_nonneg _ _ _ _ _) (by simpa using h)
  · simp [actualFiniteMatchedReflectionHeight,actualAffinePrimePairFinite,hp]
end DotFaltMumford
end

-- FaltActualMatchedReflectionPairAdelic
section
open UniqueFactorizationMonoid
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltAffineIntegral DotFaltReciprocity
variable {g : ℕ} [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_matched_reflection_pair_adelic_lower
    (P Q : Ideal (CurveAffineIntegers g (c:ℚ))) (hP : Prime P) (hQ : Prime Q) (hne : P≠Q)
    (hY : yA (2*g+1) (c:ℚ)∉P)
    (hA : actualClosedOrbitPoints (K:=ℂ) g (c:ℚ) Q =
      (actualClosedOrbitPoints (K:=ℂ) g (c:ℚ) P).map (fun z => (z.1,-z.2)))
    (hF : ∀ p [Fact p.Prime],actualClosedOrbitPoints (K:=PadicAlgCl p) g (c:ℚ) Q =
      (actualClosedOrbitPoints (K:=PadicAlgCl p) g (c:ℚ) P).map (fun z => (z.1,-z.2))) :
    (g+1:ℕ)*actualAdelicXOrbitHeight P-
      (Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ P):ℝ)^2*Real.log (2*(1+‖((c:ℚ):ℂ)‖)^2)≤
      actualAdelicAffinePrimePair P Q := by
  classical
  let N := actualOrdinateDoubleNorm P hP
  have hN : N≠0 := actual_ordinate_double_norm_ne_zero P hP hY
  obtain ⟨T,hT⟩ := actual_finite_x_orbit_support c P hP
  obtain ⟨U,hU⟩ := affine_prime_pair_finite_log_support P Q hP hQ hne
  let S := (T∪U)∪N.num.natAbs.factorization.support∪N.den.factorization.support
  have hXT : Function.support (fun p => actualFiniteXOrbitHeight p P)⊆↑S :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hT hp)))
  have hXU : Function.support (fun p => actualAffinePrimePairFinite p P Q)⊆↑S :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hU hp)))
  have hns : N.num.natAbs.factorization.support⊆S :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have hds : N.den.factorization.support⊆S :=
    fun p hp => Finset.mem_union_right _ hp
  have hnA (z : ℂ × ℂ) (hz : z∈actualClosedOrbitPoints (K:=ℂ) g (c:ℚ) P) : z.2≠0 :=
    actual_orbit_ordinate_ne_zero_of_not_mem P hP hY z hz
  have hnF (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p × PadicAlgCl p)
      (hz : z∈actualClosedOrbitPoints (K:=PadicAlgCl p) g (c:ℚ) P) : z.2≠0 :=
    actual_orbit_ordinate_ne_zero_of_not_mem P hP hY z hz
  have he := actual_matched_reflection_height_on_places P hP hnA hnF hN S hns hds
  have hm := actual_matched_reflection_pair_arch_lower P Q hP hA
  have hmf : ∑ p∈S,actualFiniteMatchedReflectionHeight p P≤
      ∑ p∈S,actualAffinePrimePairFinite p P Q :=
    Finset.sum_le_sum (fun p _ => actual_matched_reflection_pair_finite_lower c p P Q hP (hF p))
  unfold actualAdelicXOrbitHeight actualAdelicAffinePrimePair
  rw [finsum_eq_sum_of_support_subset _ hXT,finsum_eq_sum_of_support_subset _ hXU,←he]
  linarith only [hm,hmf]
end DotFaltMumford
end

-- FaltActualAffineReflectionFactors
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltIncidence DotFaltAffineIntegral
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_reflect_ideal_eq_map (I : Ideal (CurveAffineIntegers g c)) :
    (actualReflectIdeal g c (Fact.out : c≠0)) I=I.map (actualAffineReflection g c (Fact.out : c≠0)).toRingHom := by
  let E := actualAffineReflection g c (Fact.out : c≠0)
  ext z
  rw [Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective]
  change E z∈I ↔ ∃ a∈I,E a=z
  constructor
  · intro H
    exact ⟨E z,H,actual_affine_reflection_twice g c (Fact.out : c≠0) z⟩
  · rintro ⟨a,ha,rfl⟩
    simpa only [E,actual_affine_reflection_twice] using ha
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_reflect_normalized_factors (I : Ideal (CurveAffineIntegers g c)) (hI : I≠⊥) :
    normalizedFactors ((actualReflectIdeal g c (Fact.out : c≠0)) I)=(normalizedFactors I).map ((actualReflectIdeal g c (Fact.out : c≠0))) := by
  classical
  let E := actualAffineReflection g c (Fact.out : c≠0)
  have hh : (actualReflectIdeal g c (Fact.out : c≠0)) I=((normalizedFactors I).map ((actualReflectIdeal g c (Fact.out : c≠0)))).prod := by
    have he (J : Ideal (CurveAffineIntegers g c)) : (actualReflectIdeal g c (Fact.out : c≠0)) J=J.map E.toRingHom := actual_reflect_ideal_eq_map g c J
    simp only [he]
    let M := Ideal.mapHom E.toRingHom
    change M I=((normalizedFactors I).map M).prod
    rw [←map_multiset_prod M,Ideal.prod_normalizedFactors_eq_self hI]
  rw [hh,normalizedFactors_prod_of_prime]
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hq
  exact actual_reflect_ideal_prime g c (Fact.out : c≠0) p (prime_of_normalized_factor _ hp)
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_reflected_orbit_x_height (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    actualAdelicXOrbitHeight ((actualReflectIdeal g c (Fact.out : c≠0)) P)=actualAdelicXOrbitHeight P := by
  have hh {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K] :
      actualLocalXOrbitHeight (K:=K) ((actualReflectIdeal g c (Fact.out : c≠0)) P)=actualLocalXOrbitHeight (K:=K) P := by
    unfold actualLocalXOrbitHeight
    rw [actual_orbit_of_reflect_ideal g c (Fact.out : c≠0) P hP,Multiset.map_map]
    rfl
  unfold actualAdelicXOrbitHeight
  rw [hh]
  congr 1
  apply congrArg finsum
  funext p
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [actualFiniteXOrbitHeight,dif_pos hp,actualFiniteXOrbitHeight,dif_pos hp,hh]
  · simp [actualFiniteXOrbitHeight,hp]
set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_factors_reflect_disjoint (u v : ℚ[X]) (hu : u.Monic)
    (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C c)))
    (P Q : Ideal (CurveAffineIntegers g c)) (hP : P∈normalizedFactors (primitiveAffineIdeal g c u v))
    (hQ : Q∈normalizedFactors (primitiveAffineIdeal g c u v)) :
    P≠(actualReflectIdeal g c (Fact.out : c≠0)) Q := by
  intro hPQ
  let O := actualClosedOrbitPoints (K:=ℂ) g c Q
  have hPr : Prime Q := prime_of_normalized_factor _ hQ
  let C₀ := actualOrbitChart g c Q hPr
  have ht : 0<O.card := by
    rw [show O.card=Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ Q) from actual_orbit_card_eq_finrank (K:=ℂ) Q hPr,←C₀.deg_eq]
    exact C₀.deg_pos
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp ht
  have hzR : (z.1,-z.2)∈actualClosedOrbitPoints (K:=ℂ) g c P := by
    rw [hPQ,actual_orbit_of_reflect_ideal g c (Fact.out : c≠0) Q hPr]
    exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨_,he,hz0⟩ := reduced_primitive_orbit_coords g c u v hu hd hc Q hQ z hz
  obtain ⟨_,he',_⟩ := reduced_primitive_orbit_coords g c u v hu hd hc P hP _ hzR
  change -z.2= -((v.map (Rat.castHom ℂ)).eval z.1) at he'
  exact hz0 (by linear_combination -(he'+(-he))/2)
end DotFaltMumford
end

-- FaltActualReducedReflectedPairLower
section
namespace DotFaltMumford
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic nonZeroDivisors
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_reduced_reflected_pair_lower (u v : ℚ[X]) (hu : u.Monic)
    (hd : u∣(((X:ℚ[X])^(2*g+1)+C (c:ℚ)))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C (c:ℚ)))) :
    let I := primitiveAffineIdeal g (c:ℚ) u v
    let J := primitiveAffineIdeal g (c:ℚ) u (-v)
    (g+1:ℕ)*actualEffectiveXOrbitHeight g c I-
      Real.log (2*(1+‖((c:ℚ):ℂ)‖)^2)*(u.natDegree:ℝ)^2≤
      rawAdelicAffineDivisorPair g (c:ℚ)
        (affineDivisorOfIdeal g (c:ℚ) I) (affineDivisorOfIdeal g (c:ℚ) J) := by
  classical
  intro I J
  let w := fun p : Ideal (CurveAffineIntegers g (c:ℚ)) => (Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ p):ℝ)
  let h := fun p : Ideal (CurveAffineIntegers g (c:ℚ)) => (g+1:ℕ)*actualAdelicXOrbitHeight p
  let C₀ := Real.log (2*(1+‖((c:ℚ):ℂ)‖)^2)
  let F := fun p q : Ideal (CurveAffineIntegers g (c:ℚ)) => actualAdelicAffinePrimePair p ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) q)
  let T := normalizedFactors I
  have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp
    (primitiveAffineIdealUnit g (c:ℚ) (Fact.out : (c:ℚ)≠0) u v).property
  have hj : (actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) I=J := actual_reflect_primitive_ideal g (c:ℚ) (Fact.out : (c:ℚ)≠0) u v
  have hFactors : normalizedFactors J=T.map ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0))) := by
    rw [←hj,actual_reflect_normalized_factors g (c:ℚ) I hI]
  have hOrb (q : Ideal (CurveAffineIntegers g (c:ℚ))) (hq : Prime q) :
      Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ (actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) q)=Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ q) := by
    rw [←actual_orbit_card_eq_finrank (K:=ℂ) ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) q)
        (actual_reflect_ideal_prime g (c:ℚ) (Fact.out : (c:ℚ)≠0) q hq),
      ←actual_orbit_card_eq_finrank (K:=ℂ) q hq,
      actual_orbit_of_reflect_ideal g (c:ℚ) (Fact.out : (c:ℚ)≠0) q hq,Multiset.card_map]
  have hPair (p : Ideal (CurveAffineIntegers g (c:ℚ))) (hp : p∈T) (q : Ideal (CurveAffineIntegers g (c:ℚ))) (hq : q∈T) :
      0≤F p q+C₀*w p*w q := by
    have hq' : Prime q := prime_of_normalized_factor _ hq
    have hh := actual_adelic_pair_uniform_lower c p ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) q) (prime_of_normalized_factor _ hp)
      (actual_reflect_ideal_prime g (c:ℚ) (Fact.out : (c:ℚ)≠0) q hq')
    rw [hOrb q hq'] at hh
    dsimp [F,C₀,w]
    linarith only [hh]
  have hDiag (p : Ideal (CurveAffineIntegers g (c:ℚ))) (hp : p∈T) : h p≤F p p+C₀*w p*w p := by
    have hPr : Prime p := prime_of_normalized_factor _ hp
    have hh := actual_matched_reflection_pair_adelic_lower c p ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) p) hPr
      (actual_reflect_ideal_prime g (c:ℚ) (Fact.out : (c:ℚ)≠0) p hPr)
      (reduced_primitive_factors_reflect_disjoint g (c:ℚ) u v hu hd hc p p hp hp)
      (reduced_primitive_prime_ordinate_not_mem g (c:ℚ) u v hu hd hc p hp)
      (actual_orbit_of_reflect_ideal (K:=ℂ) g (c:ℚ) (Fact.out : (c:ℚ)≠0) p hPr)
      (fun q _ => actual_orbit_of_reflect_ideal (K:=PadicAlgCl q) g (c:ℚ) (Fact.out : (c:ℚ)≠0) p hPr)
    dsimp [h,F,C₀,w]
    linarith only [hh]
  have H := multiset_weighted_pair_lower T F w h C₀ hPair hDiag
  have hsum : (T.map w).sum=(u.natDegree:ℝ) := by
    have hz := reduced_primitive_actual_degree g (c:ℚ) u v hu hd hc
    change ((T.map (fun p => Module.finrank ℚ ((CurveAffineIntegers g (c:ℚ)) ⧸ p))).sum)=u.natDegree at hz
    simpa only [w,Nat.cast_multiset_sum,Multiset.map_map,Function.comp_apply] using congrArg (fun z : ℕ => (z:ℝ)) hz
  rw [hsum,show (T.map h).sum=(g+1:ℕ)*actualEffectiveXOrbitHeight g c I from
    multiset_sum_map_mul_const T _ (g+1:ℕ)] at H
  rw [actual_raw_pair_effective_sum,hFactors,Multiset.map_map]
  have hf : (T.map (fun p => (T.map (F p)).sum)).sum =
      (T.map (fun q => (T.map (actualAdelicAffinePrimePair ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) q))).sum)).sum := by
    rw [multiset_double_sum_comm T T F]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    congr 1
    apply Multiset.map_congr rfl
    intro p hp
    exact actual_adelic_affine_prime_pair_comm p ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) q)
  rw [hf] at H
  exact H
end DotFaltMumford
end

-- FaltReducedEffectiveOpposite
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators nonZeroDivisors
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem effective_actual_support_card_le_degree (I : Ideal (CurveAffineIntegers g c)) :
    (affineDivisorOfIdeal g c I).support.card≤actualAffineIdealDegree g c I := by
  classical
  let T := normalizedFactors I
  have h (p : (HeightOneSpectrum (CurveAffineIntegers g c))) (hp : p∈(affineDivisorOfIdeal g c I).support) : p.asIdeal∈T := by
    apply Multiset.count_pos.mp
    apply Nat.pos_of_ne_zero
    intro hn
    have hh := (Finsupp.mem_support_iff.mp hp)
    rw [affine_divisor_of_ideal_coeff,show (normalizedFactors I).count p.asIdeal=0 from hn,Int.natCast_zero] at hh
    exact hh rfl
  calc
    _ ≤ T.toFinset.card := Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal
      (fun p hp => Multiset.mem_toFinset.mpr (h p hp)) (fun p _ q _ he => HeightOneSpectrum.ext he)
    _ ≤ T.card := Multiset.toFinset_card_le _
    _ ≤ _ := by
      unfold actualAffineIdealDegree
      have hin (M : Multiset (Ideal (CurveAffineIntegers g c))) (hM : ∀ p∈M,p∈T) :
          M.card≤(M.map (fun p => Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ p))).sum := by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons p M ih =>
          have hpT := hM p (by simp)
          have hp : Prime p := prime_of_normalized_factor _ hpT
          let C₀ := actualOrbitChart g c p hp
          have hPr : 0<Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ p) := C₀.deg_eq ▸ C₀.deg_pos
          simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
          have hrest := ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq))
          omega
      exact hin T (fun _ h => h)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_opposite_disjoint (u v : ℚ[X]) (hu : u.Monic)
    (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C c))) :
    Disjoint (affineDivisorOfIdeal g c (primitiveAffineIdeal g c u v)).support
      (affineDivisorOfIdeal g c (primitiveAffineIdeal g c u (-v))).support := by
  classical
  let I := primitiveAffineIdeal g c u v
  let J := primitiveAffineIdeal g c u (-v)
  have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp
    (primitiveAffineIdealUnit g c (Fact.out : c≠0) u v).property
  apply Finset.disjoint_left.mpr
  intro p hpI hpJ
  have hm (W : Ideal (CurveAffineIntegers g c)) (hp : p∈(affineDivisorOfIdeal g c W).support) :
      p.asIdeal∈normalizedFactors W := by
    apply Multiset.count_pos.mp
    apply Nat.pos_of_ne_zero
    intro hn
    have h := Finsupp.mem_support_iff.mp hp
    rw [affine_divisor_of_ideal_coeff,hn,Int.natCast_zero] at h
    exact h rfl
  have hF := hm J hpJ
  have hj : (actualReflectIdeal g c (Fact.out : c≠0)) I=J := actual_reflect_primitive_ideal g c (Fact.out : c≠0) u v
  rw [←hj,actual_reflect_normalized_factors g c I hI] at hF
  obtain ⟨q,hq,he⟩ := Multiset.mem_map.mp hF
  exact reduced_primitive_factors_reflect_disjoint g c u v hu hd hc p.asIdeal q (hm I hpI) hq he.symm
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_opposite_class (u v : ℚ[X]) (hu : u.Monic) (hd : u∣(((X:ℚ[X])^(2*g+1)+C c))-v^2) :
    affineDivisorClass g c (affineDivisorOfIdeal g c (primitiveAffineIdeal g c u (-v))) =
      -affineDivisorClass g c (affineDivisorOfIdeal g c (primitiveAffineIdeal g c u v)) := by
  let I := primitiveAffineIdeal g c u v
  let J := primitiveAffineIdeal g c u (-v)
  have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp
    (primitiveAffineIdealUnit g c (Fact.out : c≠0) u v).property
  have hJ : J≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp
    (primitiveAffineIdealUnit g c (Fact.out : c≠0) u (-v)).property
  obtain ⟨q,hq⟩ := hd
  have hFs : Squarefree (((X:ℚ[X])^(2*g+1)+C c)) := DotFaltPolynomial.affine_squarefree _ c (by omega) (Fact.out : c≠0)
  have he := primitiveAffineIdeal_opposite_mul g c u v q hFs hq
  have hn : algebraMap ℚ[X] (CurveAffineIntegers g c) u≠0 := by
    intro hz
    have h := quadraticAffineIntegralEquiv_pair g c (Fact.out : c≠0) u 0
    simp only [map_zero,zero_mul,add_zero,hz] at h
    have hh := (quadraticAffineIntegralEquiv g c (Fact.out : c≠0)).injective (h.trans (map_zero _).symm)
    exact hu.ne_zero (congrArg QuadraticAlgebra.re hh)
  have h := affine_principal_divisor_class_zero g c _ hn
  rw [←he] at h
  change affineDivisorClass g c (affineDivisorOfIdeal g c (I*J))=0 at h
  rw [affine_divisor_of_ideal_mul g c I J hI hJ,map_add] at h
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)
end DotFaltMumford
end

-- FaltActualNonbranchCoercive
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped BigOperators nonZeroDivisors
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem effective_x_orbit_height_reflection (I : Ideal (CurveAffineIntegers g (c:ℚ))) (hI : I≠⊥) :
    actualEffectiveXOrbitHeight g c ((actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) I)=actualEffectiveXOrbitHeight g c I := by
  unfold actualEffectiveXOrbitHeight
  rw [actual_reflect_normalized_factors g (c:ℚ) I hI,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  exact actual_reflected_orbit_x_height g (c:ℚ) p (prime_of_normalized_factor _ hp)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem actual_nonbranch_class_pairing_coercive (hg : 0<g) :
    ∃ (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ) (C : ℝ),0≤C ∧ (∀ x y,b x y=b y x) ∧ ModelsActualRawPairing g c b ∧
      ∀ u v : ℚ[X],u.Monic → u∣(((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ)))-v^2 → IsCoprime u (((X:ℚ[X])^(2*g+1)+Polynomial.C (c:ℚ))) → u.natDegree≤g →
        let I := primitiveAffineIdeal g (c:ℚ) u v
        let γ := affineDivisorClass g (c:ℚ) (affineDivisorOfIdeal g (c:ℚ) I)
        actualEffectiveXOrbitHeight g c I-C≤-b γ γ := by
  classical
  obtain ⟨b,K,hK,hSym,hModel,hC⟩ := raw_centered_degree_bounded_class_comparison g c hg
  obtain ⟨M,hM,hInf⟩ := actual_effective_infinity_height_error g c
  let L := 1+‖((c:ℚ):ℂ)‖
  let E := Real.log (2*L^2)
  have hL : 1≤L := by dsimp [L]; linarith only [norm_nonneg ((c:ℚ):ℂ)]
  have hE : 0≤E := Real.log_nonneg (by nlinarith only [(show 1≤L^2 from one_le_pow₀ hL)])
  refine ⟨b,K+(g:ℝ)^2*(E+2*M),by positivity,hSym,hModel,?_⟩
  intro u v hu hd hc hr I γ
  let J := primitiveAffineIdeal g (c:ℚ) u (-v)
  let A := affineDivisorOfIdeal g (c:ℚ) I
  let B := affineDivisorOfIdeal g (c:ℚ) J
  let r := u.natDegree
  have hI : I≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp
    (primitiveAffineIdealUnit g (c:ℚ) (Fact.out : (c:ℚ)≠0) u v).property
  have hJ : J≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp
    (primitiveAffineIdealUnit g (c:ℚ) (Fact.out : (c:ℚ)≠0) u (-v)).property
  have hdi : actualAffineIdealDegree g (c:ℚ) I=r :=
    reduced_primitive_actual_degree g (c:ℚ) u v hu hd hc
  have hdj : actualAffineIdealDegree g (c:ℚ) J=r :=
    reduced_primitive_actual_degree g (c:ℚ) u (-v) hu (by simpa only [neg_sq] using hd) hc
  have hDisj : Disjoint A.support B.support :=
    reduced_primitive_opposite_disjoint g (c:ℚ) u v hu hd hc
  have hcard : A.support.card+B.support.card≤2*g := by
    have h₁ := effective_actual_support_card_le_degree g (c:ℚ) I
    have h₂ := effective_actual_support_card_le_degree g (c:ℚ) J
    change A.support.card≤actualAffineIdealDegree g (c:ℚ) I at h₁
    change B.support.card≤actualAffineIdealDegree g (c:ℚ) J at h₂
    omega
  have hClass : affineDivisorClass g (c:ℚ) B= -affineDivisorClass g (c:ℚ) A :=
    reduced_primitive_opposite_class g (c:ℚ) u v hu hd
  have hQ := hC I J r hI hJ hdi hdj hr hDisj hcard hClass
  have hraw := actual_reduced_reflected_pair_lower g c u v hu hd hc
  have h₁ := hInf I
  have h₂ := hInf J
  have hX : actualEffectiveXOrbitHeight g c J=actualEffectiveXOrbitHeight g c I := by
    rw [←show (actualReflectIdeal g (c:ℚ) (Fact.out : (c:ℚ)≠0)) I=J from actual_reflect_primitive_ideal g (c:ℚ) (Fact.out : (c:ℚ)≠0) u v]
    exact effective_x_orbit_height_reflection g c I hI
  rw [hdi] at h₁
  rw [hdj,hX] at h₂
  let h := actualEffectiveXOrbitHeight g c I
  have hX₀ : 0≤h := actual_effective_x_orbit_height_nonneg g c I
  have hrR : (r:ℝ)≤g := by exact_mod_cast hr
  have hR₀ : 0≤(r:ℝ) := by positivity
  have hR := mul_le_mul_of_nonneg_right hrR hX₀
  have hE' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR₀ hrR 2)
    (show 0≤E+2*M by positivity)
  have hh₁ := mul_le_mul_of_nonneg_left h₁ hR₀
  have hh₂ := mul_le_mul_of_nonneg_left h₂ hR₀
  change (g+1:ℕ)*h-E*(r:ℝ)^2≤rawAdelicAffineDivisorPair g (c:ℚ) A B at hraw
  change rawAdelicAffineDivisorPair g (c:ℚ) A B+
    (r:ℝ)*(actualDivisorInfinityLog g c A+actualDivisorInfinityLog g c B)-K≤-b γ γ at hQ
  change (r:ℝ)*(-actualDivisorInfinityLog g c A)≤(r:ℝ)*(h/2+(r:ℝ)*M) at hh₁
  change (r:ℝ)*(-actualDivisorInfinityLog g c B)≤(r:ℝ)*(h/2+(r:ℝ)*M) at hh₂
  change h-(K+(g:ℝ)^2*(E+2*M))≤-b γ γ
  push_cast at hraw
  nlinarith only [hraw,hQ,hh₁,hh₂,hR,hE']
end DotFaltMumford
end

-- FaltPrimitiveSupportLiftScale
section
open Polynomial IsLocalization
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable def exactPrimitiveSupportLift (p : ℚ[X]) : ℤ[X] :=
  (integerNormalization ℤ⁰ p).primPart
theorem primitive_rational_lift_map_eq_leading_mul (p : ℚ[X]) (hp : p.Monic) :
    (exactPrimitiveSupportLift p).map (Int.castRingHom ℚ) =
      C (((exactPrimitiveSupportLift p).leadingCoeff : ℤ) : ℚ)*p := by
  let N := integerNormalization ℤ⁰ p
  let P := exactPrimitiveSupportLift p
  let i : ℤ →+* ℚ := Int.castRingHom ℚ
  obtain ⟨b,hb,he⟩ := integerNormalization_spec ℤ⁰ p
  have he' : N.map i = C (i b)*p := by
    have hbpoly : (algebraMap ℤ ℚ[X]) b=C (i b) := by
      change (b:ℚ[X])=C (b:ℚ)
      rw [map_intCast]
    rw [Algebra.smul_def,hbpoly] at he
    exact he
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hi : Function.Injective i := Int.cast_injective
  have hb' : i b ≠ 0 := fun hh => hb0 (hi (hh.trans (map_zero i).symm))
  have hN : N ≠ 0 := by
    intro hz
    exact mul_ne_zero (C_ne_zero.mpr hb') hp.ne_zero (by simpa [hz] using he'.symm)
  have hc : i N.content ≠ 0 := by
    intro h
    exact hN (content_eq_zero_iff.mp (hi (h.trans (map_zero i).symm)))
  have hm : C (i N.content)*(P.map i) = C (i b)*p := by
    rw [← map_C, ← Polynomial.map_mul]
    exact (congrArg (Polynomial.map i) N.eq_C_content_mul_primPart).symm.trans he'
  have hconst := congrArg Polynomial.leadingCoeff hm
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,hp.leadingCoeff,
    mul_one,leadingCoeff_map_of_injective (show Function.Injective i from Int.cast_injective)] at hconst
  apply mul_left_cancel₀ (C_ne_zero.mpr hc)
  calc
    _ = C (i b)*p := hm
    _ = _ := by
      change C (i b)*p=C (i N.content)*(C (i P.leadingCoeff)*p)
      rw [←mul_assoc,←map_mul,hconst]
theorem primitive_rational_lift_is_primitive (p : ℚ[X]) :
    (exactPrimitiveSupportLift p).IsPrimitive :=
  isPrimitive_primPart _
end DotFaltMumford
end

-- FaltTrimBounded
section
open scoped LinearAlgebra.Projectivization
namespace DotFaltTrimBounded
variable {K ι : Type*} [Field K] [Height.AdmissibleAbsValues K] [Finite ι]
theorem ratio_logHeight_le (x : ι → K) (i j : ι) :
    Height.logHeight₁ (x i / x j) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  convert Height.logHeight_comp_le (![i, j] : Fin 2 → ι) x using 1
  congr 1
  funext k
  fin_cases k <;> rfl
omit [Height.AdmissibleAbsValues K] [Finite ι] in
private theorem exists_rep_ne_zero (p : ℙ K (ι → K)) :
    ∃ i, p.rep i ≠ 0 := by
  by_contra! h
  exact p.rep_ne_zero (funext h)
noncomputable def chart (p : ℙ K (ι → K)) : ι :=
  Classical.choose (exists_rep_ne_zero p)
omit [Height.AdmissibleAbsValues K] [Finite ι] in
theorem chart_ne_zero (p : ℙ K (ι → K)) : p.rep (chart p) ≠ 0 :=
  Classical.choose_spec (exists_rep_ne_zero p)
noncomputable def ratios (p : ℙ K (ι → K)) : ι → K :=
  fun i => p.rep i / p.rep (chart p)
theorem ratios_logHeight_le (p : ℙ K (ι → K)) (i : ι) :
    Height.logHeight₁ (ratios p i) ≤ Projectivization.logHeight p := by
  calc
    Height.logHeight₁ (ratios p i) ≤ Height.logHeight p.rep := ratio_logHeight_le _ _ _
    _ = Projectivization.logHeight p := by
      rw [← Projectivization.logHeight_mk p.rep_ne_zero, p.mk_rep]
theorem chart_ratio_injective :
    Function.Injective (fun p : ℙ K (ι → K) => (chart p, ratios p)) := by
  intro p q h
  have he := congrArg Prod.snd h
  change ratios p = ratios q at he
  rw [← p.mk_rep, ← q.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨p.rep (chart p) / q.rep (chart q), ?_⟩
  funext i
  have hi := congrFun he i
  change p.rep i / p.rep (chart p) = q.rep i / q.rep (chart q) at hi
  have hm := (div_eq_div_iff (chart_ne_zero p) (chart_ne_zero q)).1 hi
  change p.rep (chart p) / q.rep (chart q) * q.rep i = p.rep i
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff (chart_ne_zero q)).2 (by simpa only [mul_comm (p.rep (chart p)) (q.rep i)] using hm.symm)
theorem finite_projective_logHeight_le
    [Northcott (Height.logHeight₁ (K := K))] (B : ℝ) :
    {p : ℙ K (ι → K) | Projectivization.logHeight p ≤ B}.Finite := by
  let S := {x : K | Height.logHeight₁ x ≤ B}
  have hS : S.Finite := Northcott.finite_le B
  let _ : Finite S := hS
  let F : {p : ℙ K (ι → K) // Projectivization.logHeight p ≤ B} → ι × (ι → S) :=
    fun p => (chart p.val, fun i => ⟨ratios p.val i, (ratios_logHeight_le p.val i).trans p.property⟩)
  refine Finite.of_injective F ?_
  intro p q h
  apply Subtype.ext
  apply chart_ratio_injective
  exact congrArg (fun a : ι × (ι → S) => (a.1, fun i => (a.2 i).val)) h
theorem finite_bounded_norm_of_projective_comparison
    {K' : Type*} [Field K'] [NumberField K'] {ι' : Type*} [Finite ι']
    {X : Type*} (φ : X → ℙ K' (ι' → K')) (hφ : Function.Injective φ)
    (ν : X → ℝ) (a c B : ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hc : ∀ x, Projectivization.logHeight (φ x) ≤ a * (ν x)^2 + c * (1 + ν x)) :
    {x : X | ν x < B}.Finite := by
  let M := |a| * B^2 + |c| * (1 + B)
  have hfin := finite_projective_logHeight_le (K := K') (ι := ι') M
  refine Set.Finite.of_finite_image (f := φ) (hfin.subset ?_) hφ.injOn
  rintro _ ⟨x, hx, rfl⟩
  change ν x < B at hx
  change Projectivization.logHeight (φ x) ≤ M
  refine (hc x).trans ?_
  dsimp [M]
  refine add_le_add ?_ ?_
  · exact mul_le_mul (le_abs_self a) (pow_le_pow_left₀ (hν x) hx.le 2)
      (sq_nonneg (ν x)) (abs_nonneg a)
  · exact mul_le_mul (le_abs_self c) (add_le_add (le_refl (1 : ℝ)) hx.le) (by linarith [hν x]) (abs_nonneg c)
theorem finite_affine_curve_points_of_projective_height (d : ℕ) (c B : ℚ) :
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ d + c ∧ Height.logHeight ![p.1, p.2, 1] ≤ (B : ℝ)}.Finite := by
  let S := {x : ℚ | Height.logHeight₁ x ≤ (B : ℝ)}
  have hS : S.Finite := Northcott.finite_le _
  refine (hS.prod hS).subset ?_
  intro p hp
  change p.2 ^ 2 = p.1 ^ d + c ∧ Height.logHeight ![p.1, p.2, 1] ≤ (B : ℝ) at hp
  constructor
  · change Height.logHeight₁ p.1 ≤ (B : ℝ)
    have h := ratio_logHeight_le ![p.1, p.2, 1] 0 2
    simpa using h.trans hp.2
  · change Height.logHeight₁ p.2 ≤ (B : ℝ)
    have h := ratio_logHeight_le ![p.1, p.2, 1] 1 2
    simpa using h.trans hp.2
end DotFaltTrimBounded
end

-- FaltMumfordNorthcott
section
namespace DotFaltMumford
theorem finite_of_rational_coordinate_bounds {X I : Type*} [Finite I]
    (coords : X → I → ℚ) (hinj : Function.Injective coords)
    (H : X → ℝ) (bound : ℝ → ℝ)
    (hcontrol : ∀ x i B, H x ≤ B →
      Height.logHeight₁ (coords x i) ≤ bound B) (B : ℝ) :
    {x : X | H x ≤ B}.Finite := by
  let S := {z : ℚ | Height.logHeight₁ z ≤ bound B}
  have hS : S.Finite := Northcott.finite_le _
  let _ : Finite S := hS
  let f : {x : X // H x ≤ B} → I → S :=
    fun x i => ⟨coords x.val i,hcontrol x.val i B x.property⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply hinj
  funext i
  exact congrArg (fun u : I → S => (u i).val) h
theorem finite_of_mumford_coefficient_bounds {X : Type*}
    (g : ℕ) (f : Polynomial ℚ) (U V : X → Polynomial ℚ) (H : X → ℝ) (bound : ℝ → ℝ)
    (hred : ∀ x, (U x).Monic ∧ (U x).natDegree ≤ g ∧
      (V x).natDegree ≤ g ∧ Congruence f (U x) (V x))
    (huniq : ∀ x y, U x = U y → V x = V y → x = y)
    (hU : ∀ x (i : Fin (g+1)) B, H x ≤ B →
      Height.logHeight₁ ((U x).coeff i) ≤ bound B)
    (hV : ∀ x (i : Fin (g+1)) B, H x ≤ B →
      Height.logHeight₁ ((V x).coeff i) ≤ bound B) (B : ℝ) :
    {x : X | H x ≤ B}.Finite := by
  let coord : X → (Fin (g+1) ⊕ Fin (g+1)) → ℚ :=
    fun x => Sum.elim (fun i => (U x).coeff i) (fun i => (V x).coeff i)
  refine finite_of_rational_coordinate_bounds coord ?_ H bound ?_ B
  · intro x y he
    apply huniq
    · ext n
      by_cases hn : n < g+1
      · exact congrFun he (Sum.inl ⟨n,hn⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (hred x).2.1; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (hred y).2.1; omega)]
    · ext n
      by_cases hn : n < g+1
      · exact congrFun he (Sum.inr ⟨n,hn⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (hred x).2.2.1; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (hred y).2.2.1; omega)]
  · intro x i b hx
    cases i with
    | inl i => exact hU x i b hx
    | inr i => exact hV x i b hx
end DotFaltMumford
end

-- FaltMumfordMahlerNorthcott
section
open Polynomial IsLocalization
open scoped nonZeroDivisors NNReal
namespace DotFaltMumford
noncomputable def primitiveRationalLift (p : ℚ[X]) : ℤ[X] :=
  (integerNormalization ℤ⁰ p).primPart
theorem primitiveRationalLift_natDegree_le (p : ℚ[X]) :
    (primitiveRationalLift p).natDegree ≤ p.natDegree := by
  rw [primitiveRationalLift,natDegree_primPart]
  by_cases h : integerNormalization ℤ⁰ p = 0
  · simp [h]
  · have hs := integerNormalization_support ℤ⁰ p
    exact le_natDegree_of_mem_supp _ (hs (natDegree_mem_support_of_nonzero h))
theorem primitiveRationalLift_injOn :
    Set.InjOn primitiveRationalLift {p : ℚ[X] | p.Monic} := by
  intro p hp q hq h
  have hrepr (r : ℚ[X]) (hr : r.Monic) :
      (primitiveRationalLift r).map (Int.castRingHom ℚ) =
        C (((primitiveRationalLift r).leadingCoeff : ℤ) : ℚ)*r :=
    primitive_rational_lift_map_eq_leading_mul r hr
  have hr₁ := hrepr p hp
  have hr₂ := hrepr q hq
  rw [h] at hr₁
  have hl : ((primitiveRationalLift q).leadingCoeff:ℚ) ≠ 0 := by
    exact_mod_cast (leadingCoeff_ne_zero.mpr (primPart_ne_zero _))
  exact mul_left_cancel₀ (C_ne_zero.mpr hl) (hr₁.symm.trans hr₂)
theorem finite_monic_rational_support_mahler_le (g : ℕ) (B : ℝ≥0) :
    {p : ℚ[X] | p.Monic ∧ p.natDegree ≤ g ∧
      ((primitiveRationalLift p).map (Int.castRingHom ℂ)).mahlerMeasure ≤ B}.Finite := by
  refine Set.Finite.of_finite_image (f := primitiveRationalLift)
    ((Polynomial.finite_mahlerMeasure_le g B).subset ?_) ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(primitiveRationalLift_natDegree_le p).trans hp.2.1,hp.2.2⟩
  · exact primitiveRationalLift_injOn.mono (fun _ hp => hp.1)
end DotFaltMumford
end

-- FaltPrimitiveSupportAdelicMahler
section
open Polynomial
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltReciprocity DotFaltGraphHomogenize
theorem primitive_support_int_gauss_one (p : ℕ) [Fact p.Prime]
    (T : ℤ[X]) (hT : T.IsPrimitive) :
    (T.map (Int.castRingHom (PadicAlgCl p))).gaussNorm (normRingSeminorm (PadicAlgCl p)) 1=1 := by
  let K := PadicAlgCl p
  let T' := T.map (Int.castRingHom K)
  let ν := normRingSeminorm K
  have hcoeff (i : ℕ) : ‖T'.coeff i‖≤1 := by
    change ‖(T.map (Int.castRingHom K)).coeff i‖≤1
    rw [coeff_map]
    change ‖((T.coeff i):K)‖≤1
    rw [←map_intCast (algebraMap ℚ_[p] K),PadicAlgCl.norm_extends,
      ←PadicInt.coe_intCast,PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have hex : ∃ i, ¬(p:ℤ)∣T.coeff i := by
    by_contra! h
    have hC : C (p:ℤ) ∣ T := (C_dvd_iff_dvd_coeff (p:ℤ) T).mpr h
    have hu := (isPrimitive_iff_isUnit_of_C_dvd.mp hT) _ hC
    have hp : p.Prime := Fact.out
    have hz : (p:ℤ).natAbs=1 := Int.isUnit_iff_natAbs_eq.mp hu
    exact hp.ne_one (by simpa using hz)
  obtain ⟨i,hi⟩ := hex
  have hi' : ‖T'.coeff i‖=1 := by
    rw [show T'.coeff i=((T.coeff i):K) by simp [T']]
    exact closed_point_intCast_unit_norm p _ hi
  change T'.gaussNorm ν 1=1
  apply le_antisymm
  · obtain ⟨j,hj⟩ := exists_eq_gaussNorm ν 1 T'
    rw [hj,one_pow,mul_one]
    exact hcoeff j
  · have hlo := le_gaussNorm ν T' (show (0:ℝ)≤1 by norm_num) i
    change ‖T'.coeff i‖*1^i≤_ at hlo
    simpa only [hi',one_pow,mul_one] using hlo
theorem primitive_support_scalar_map {K : Type*} [Field K] [CharZero K]
    (U : ℚ[X]) (hU : U.Monic) :
    let T := primitiveRationalLift U
    T.map (Int.castRingHom K) =
      C (T.leadingCoeff:K)*U.map (Rat.castHom K) := by
  intro T
  have ho : T.map (Int.castRingHom ℚ)=C (T.leadingCoeff:ℚ)*U :=
    primitive_rational_lift_map_eq_leading_mul U hU
  have h := congrArg (Polynomial.map (Rat.castHom K)) ho
  have hcomp : (Rat.castHom K).comp (Int.castRingHom ℚ)=Int.castRingHom K := by
    ext a
    exact map_intCast (Rat.castHom K) a
  have hconst : (C (T.leadingCoeff:ℚ)).map (Rat.castHom K)=C (T.leadingCoeff:K) := by
    rw [Polynomial.map_C,map_intCast]
  simpa only [Polynomial.map_map,hcomp,Polynomial.map_mul,hconst] using h
theorem primitive_support_leading_ne_zero (U : ℚ[X]) (hU : U.Monic) :
    (primitiveRationalLift U).leadingCoeff≠0 := by
  exact leadingCoeff_ne_zero.mpr (primPart_ne_zero _)
theorem monic_support_finite_gauss_log (p : ℕ) [Fact p.Prime] (U : ℚ[X]) (hU : U.Monic) :
    let K := PadicAlgCl p
    Real.log ((U.map (Rat.castHom K)).gaussNorm (normRingSeminorm K) 1) =
      -ratFiniteLog ((primitiveRationalLift U).leadingCoeff:ℚ) p := by
  intro K
  let T := primitiveRationalLift U
  have hPrim : T.IsPrimitive := primitive_rational_lift_is_primitive U
  have h := primitive_support_int_gauss_one p T hPrim
  have hm := primitive_support_scalar_map (K:=K) U hU
  dsimp only at hm
  rw [hm] at h
  rw [←gauss_measure_apply (PadicAlgCl.isNonarchimedean p),map_mul,
    gauss_measure_apply (PadicAlgCl.isNonarchimedean p),
    gauss_measure_apply (PadicAlgCl.isNonarchimedean p),gaussNorm_C] at h
  change ‖(T.leadingCoeff:K)‖*((U.map (Rat.castHom K)).gaussNorm (normRingSeminorm K) 1)=1 at h
  have hl : (T.leadingCoeff:ℚ)≠0 := by exact_mod_cast primitive_support_leading_ne_zero U hU
  have hln : ‖(T.leadingCoeff:K)‖≠0 := norm_ne_zero_iff.mpr (by exact_mod_cast hl)
  have hgn : ((U.map (Rat.castHom K)).gaussNorm (normRingSeminorm K) 1)≠0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  have hlog := congrArg Real.log h
  rw [Real.log_mul hln hgn,Real.log_one] at hlog
  have hp := padic_rat_cast_log_eq_finite_log p (T.leadingCoeff:ℚ) hl
  push_cast at hp
  linarith only [hlog,hp]
theorem monic_support_arch_mahler_log (U : ℚ[X]) (hU : U.Monic) :
    let T := primitiveRationalLift U
    Real.log ((T.map (Int.castRingHom ℂ)).mahlerMeasure) =
      Real.log ((U.map (Rat.castHom ℂ)).mahlerMeasure)+
      Real.log |((T.leadingCoeff:ℤ):ℝ)| := by
  intro T
  have hl : (T.leadingCoeff:ℂ)≠0 := by exact_mod_cast primitive_support_leading_ne_zero U hU
  have hUm : (U.map (Rat.castHom ℂ)).mahlerMeasure≠0 := by
    rw [monic_split_mahler_root_height _ (hU.map _)]
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨z,_,hz'⟩ := Multiset.mem_map.mp hz
    exact (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne' hz'
  rw [primitive_support_scalar_map (K:=ℂ) U hU,mahlerMeasure_mul,mahlerMeasure_const,
    Real.log_mul (norm_ne_zero_iff.mpr hl) hUm,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  ring
end DotFaltMumford
open Polynomial
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltReciprocity DotFaltGraphHomogenize
noncomputable def rationalSupportFiniteGaussLog (U : ℚ[X]) (p : ℕ) : ℝ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    let K := PadicAlgCl p
    Real.log ((U.map (Rat.castHom K)).gaussNorm (normRingSeminorm K) 1)
  else 0
theorem monic_support_total_gauss_mahler (U : ℚ[X]) (hU : U.Monic)
    (S : Finset ℕ)
    (hS : (primitiveRationalLift U).leadingCoeff.natAbs.factorization.support ⊆ S) :
    Real.log (((primitiveRationalLift U).map (Int.castRingHom ℂ)).mahlerMeasure) =
      Real.log ((U.map (Rat.castHom ℂ)).mahlerMeasure)+∑ p∈S,rationalSupportFiniteGaussLog U p := by
  let a : ℤ := (primitiveRationalLift U).leadingCoeff
  have ha : (a:ℚ)≠0 := by exact_mod_cast primitive_support_leading_ne_zero U hU
  have hn : ((a:ℚ).num.natAbs.factorization.support) ⊆ S := by simpa [a] using hS
  have hd : ((a:ℚ).den.factorization.support) ⊆ S := by simp
  have hprod := rational_orbit_norm_log_cancellation (a:ℚ) ha S hn hd
  have hor (p : ℕ) : rationalSupportFiniteGaussLog U p= -ratFiniteLog (a:ℚ) p := by
    by_cases hp : p.Prime
    · letI : Fact p.Prime := ⟨hp⟩
      rw [rationalSupportFiniteGaussLog,dif_pos hp]
      exact monic_support_finite_gauss_log p U hU
    · rw [rationalSupportFiniteGaussLog,dif_neg hp]
      have hn (v : ℕ) : v.factorization p=0 :=
        Finsupp.notMem_support_iff.mp (fun h => hp (Nat.prime_of_mem_primeFactors h))
      simp only [ratFiniteLog,DotFaltChordal.facLog,hn,Nat.cast_zero,zero_mul,sub_zero,neg_zero]
  simp_rw [hor,Finset.sum_neg_distrib]
  rw [monic_support_arch_mahler_log U hU]
  push_cast at hprod
  linarith only [hprod]
end DotFaltMumford
end
