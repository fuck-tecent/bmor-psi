import Mathlib
import Conjectures.Erdos.P1083.Part001
import Conjectures.Erdos.P1083.Part005

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.BisectionSpace
noncomputable section
namespace DistinctDistances.TrackC
theorem bisection_polynomial_embedding (d m D : ℕ) (h : m < Nat.choose (D+d) d) :
    ∃ F : E (m+1) →ₗ[ℝ] Poly d, Function.Injective F ∧
      ∀ c : E (m+1), (F c).totalDegree ≤ D := by
  classical
  let V := OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℝ) D
  letI : Module.Finite ℝ V := OAI.QuarticPowerFree.totalSpace_finite D
  have hV : Module.finrank ℝ V = Nat.choose (D+d) d :=
    OAI.QuarticPowerFree.totalSpace_finrank D
  have hdim : Module.finrank ℝ (E (m+1)) ≤ Module.finrank ℝ V := by
    rw [hV]
    simpa using Nat.succ_le_of_lt h
  obtain ⟨F, hF⟩ := (finrank_le_iff_exists_linearMap.mp hdim)
  refine ⟨V.subtype.comp F, Subtype.val_injective.comp hF, ?_⟩
  intro c
  exact OAI.QuarticPowerFree.mem_totalSpace.mp (F c).property
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionDegree
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
theorem polynomial_space_grid_lower (d k : ℕ) :
    (k+1)^d ≤ Nat.choose (d*k+d) d := by
  classical
  let e : (Fin d → Fin (k+1)) → (Fin d →₀ ℕ) :=
    fun v => Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  have he : Function.Injective e := by
    intro v w hvw
    funext i
    apply Fin.ext
    have h := congrArg (fun q : Fin d →₀ ℕ => q i) hvw
    simpa [e] using h
  have hdegree (v : Fin d → Fin (k+1)) : (e v).degree ≤ d*k := by
    change (e v).sum (fun _ n => n) ≤ d*k
    rw [Finsupp.sum_fintype]
    · calc
        (∑ i : Fin d, (e v) i) ≤ ∑ _i : Fin d, k := by
          apply Finset.sum_le_sum
          intro i hi
          have h := (v i).isLt
          change (v i).val ≤ k
          omega
        _ = d*k := by simp
    · intro i
      rfl
  have hsub : Finset.univ.image e ⊆ OAI.QuarticPowerFree.simplexExponents d (d*k) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact (OAI.QuarticPowerFree.mem_simplexExponents (e v)).mpr (hdegree v)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ he, Finset.card_univ,
    OAI.QuarticPowerFree.card_simplexExponents] at hcard
  simpa using hcard
theorem bisection_level_dimension (d j : ℕ) (hd : 1 ≤ d) :
    2^j < Nat.choose (d * 2^(j/d+1) + d) d := by
  have hgrid := polynomial_space_grid_lower d (2^(j/d+1))
  have hj : j < d * (j/d+1) := by
    have hmod := Nat.mod_lt j (by omega : 0 < d)
    have hsum := Nat.mod_add_div j d
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow : 2^j < (2^(j/d+1))^d := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by simpa [Nat.mul_comm] using hj)
  exact hpow.trans_le ((Nat.pow_le_pow_left (by omega) d).trans hgrid)
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PlanarBoundary
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
private theorem planar_totalDegree_associated (f g : Poly 2) (h : Associated f g) :
    f.totalDegree = g.totalDegree := by
  by_cases hf : f = 0
  · have hg : g = 0 := h.eq_zero_iff.mp hf
    simp [hf,hg]
  · obtain ⟨u,hu⟩ := h
    have hdeg : (u : Poly 2).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hf u.ne_zero, hdeg, add_zero]
private theorem planar_totalDegree_multiset_prod (s : Multiset (Poly 2)) (hs : ∀ p ∈ s, p ≠ 0) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have hp : p ≠ 0 := hs p (by simp)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq => hs q (by simp [hq])
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun hz => hs' 0 hz rfl)
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hp hprod, ih hs']
    simp
private theorem planar_degree_sum_toFinset_le (s : Multiset (Poly 2)) :
    (∑ p ∈ s.toFinset,p.totalDegree) ≤ (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    simp only [Multiset.toFinset_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases hp : p ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem hp]
      omega
    · rw [Finset.sum_insert hp]
      omega
private theorem planar_factor_degree_sum_le [NormalizationMonoid (Poly 2)]
    (f : Poly 2) (hf : f ≠ 0) :
    ∑ g ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,g.totalDegree ≤ f.totalDegree := by
  let s := UniqueFactorizationMonoid.normalizedFactors f
  have hs : ∀ p ∈ s,p ≠ 0 := fun p hp => (UniqueFactorizationMonoid.prime_of_normalized_factor p hp).ne_zero
  have heq := planar_totalDegree_multiset_prod s hs
  have hass := planar_totalDegree_associated s.prod f (UniqueFactorizationMonoid.prod_normalizedFactors hf)
  calc
    _ ≤ (s.map MvPolynomial.totalDegree).sum := planar_degree_sum_toFinset_le s
    _ = _ := heq.symm.trans hass
private theorem planar_linear_irreducible (p : Poly 2) (hp : p.totalDegree = 1) : Irreducible p := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one hp
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro hz
  subst a
  have hp0 : p = 0 := by
    apply MvPolynomial.ext
    intro m
    simpa using ha m
  rw [hp0,MvPolynomial.totalDegree_zero] at hp
  omega
private theorem planar_zeroSet_associated (p q : Poly 2) (h : Associated p q) : zeroSet p = zeroSet q := by
  have hsubset : ∀ p q : Poly 2, p ∣ q → zeroSet p ⊆ zeroSet q := by
    intro p q hdiv x hx
    obtain ⟨r,rfl⟩ := hdiv
    change MvPolynomial.eval x p = 0 at hx
    change MvPolynomial.eval x (p*r) = 0
    rw [map_mul,hx,zero_mul]
  exact Set.Subset.antisymm (hsubset p q h.dvd) (hsubset q p h.symm.dvd)
theorem planar_contained_line_count (f : Poly 2) (hf : f ≠ 0) :
    FiniteCardBound {l : Line 2 | onPolynomial f l} f.totalDegree := by
  letI : StrongNormalizationMonoid (Poly 2) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let F := (UniqueFactorizationMonoid.normalizedFactors f).toFinset.filter (fun p => p.totalDegree = 1)
  let A : Poly 2 → Set (Line 2) := fun p => {l | zeroSet p = (l.1:Set (E 2))}
  have hA : ∀ p, FiniteCardBound (A p) 1 := by
    intro p
    have hss : (A p).Subsingleton := by
      intro l hl l' hl'
      exact Subtype.ext (SetLike.coe_injective (hl.symm.trans hl'))
    exact ⟨hss.finite,by exact_mod_cast (Set.ncard_le_one hss.finite).mpr hss⟩
  have hsub : {l : Line 2 | onPolynomial f l} ⊆ ⋃ p ∈ F,A p := by
    intro l hl
    obtain ⟨p,hp,hpf,hzero⟩ := planar_line_factor f l hl
    obtain ⟨q,hq,hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf
      (planar_linear_irreducible p hp) hpf
    have hqdegree : q.totalDegree = 1 := (planar_totalDegree_associated p q hass).symm.trans hp
    have hqF : q ∈ F := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hq,hqdegree⟩
    exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hqF,(planar_zeroSet_associated p q hass).symm.trans hzero⟩⟩
  have hfinite : (⋃ p ∈ F,A p).Finite := F.finite_toSet.biUnion (fun p hp => (hA p).1)
  have hcard : F.card ≤ f.totalDegree := by
    calc
      F.card = ∑ p ∈ F,p.totalDegree := by
        symm
        simpa using Finset.sum_const_nat (s := F) (m := 1) (f := MvPolynomial.totalDegree)
          (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,p.totalDegree :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := planar_factor_degree_sum_le f hf
  refine ⟨hfinite.subset hsub,?_⟩
  calc
    _ ≤ ((⋃ p ∈ F,A p).ncard:ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub hfinite
    _ ≤ ∑ p ∈ F,((A p).ncard:ℝ) := by exact_mod_cast F.set_ncard_biUnion_le A
    _ ≤ ∑ _p ∈ F,(1:ℝ) := Finset.sum_le_sum (fun p hp => (hA p).2)
    _ = (F.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard
theorem planar_contained_line_incidence (f : Poly 2) (hf : f ≠ 0) (X : Finset (E 2))
    (L : Finset (Line 2)) (hL : ∀ l ∈ L,onPolynomial f l) :
    relationMass X L (fun x l => x ∈ l.1) ≤ X.card+(f.totalDegree:ℝ)^2 := by
  have hb := planar_contained_line_count f hf
  have hcard : (L.card:ℝ) ≤ f.totalDegree :=
    (Nat.cast_le.mpr (finset_card_le_ncard L _ hb.1 hL)).trans hb.2
  apply (line_pair_incidence_bound X L).trans
  gcongr
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.PartitionCauchy
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
theorem sum_sqrt_le {α : Type*} (I : Finset α) (a : α → ℝ) (ha : ∀ i ∈ I,0 ≤ a i) :
    (∑ i ∈ I,Real.sqrt (a i)) ≤ Real.sqrt (∑ i ∈ I,a i)*Real.sqrt (I.card:ℝ) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt I (fun i => Real.sqrt (a i)) (fun _ => 1)
  have heq : (∑ i ∈ I,(Real.sqrt (a i))^2) = ∑ i ∈ I,a i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (ha i hi))
  simpa only [mul_one,heq,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using h
theorem partition_sqrt_sum {α : Type*} (I : Finset α) (a b : α → ℝ)
    (p D n m r : ℝ) (hp : 0 ≤ p) (hD : 0 ≤ D) (hn : 0 ≤ n) (hm : 0 ≤ m) (hr : 0 < r)
    (ha : ∀ i ∈ I,0 ≤ a i ∧ a i ≤ p*n/r^2) (hb : ∀ i ∈ I,0 ≤ b i)
    (hI : (I.card:ℝ) ≤ p*r^2) (hsum : (∑ i ∈ I,b i) ≤ D*m*r) :
    (∑ i ∈ I,a i*Real.sqrt (b i)) ≤ (p*Real.sqrt D*Real.sqrt p)*n*Real.sqrt m/Real.sqrt r := by
  have hs : (∑ i ∈ I,Real.sqrt (b i)) ≤ Real.sqrt (D*m*r)*Real.sqrt (p*r^2) := by
    calc
      _ ≤ Real.sqrt (∑ i ∈ I,b i)*Real.sqrt (I.card:ℝ) := sum_sqrt_le I b hb
      _ ≤ _ := by gcongr
  let R := Real.sqrt r
  have hR : 0 < R := Real.sqrt_pos.mpr hr
  have hR2 : R^2 = r := Real.sq_sqrt hr.le
  calc
    _ ≤ ∑ i ∈ I,(p*n/r^2)*Real.sqrt (b i) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (ha i hi).2 (Real.sqrt_nonneg _))
    _ = (p*n/r^2)*(∑ i ∈ I,Real.sqrt (b i)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (p*n/r^2)*(Real.sqrt (D*m*r)*Real.sqrt (p*r^2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hD hm),Real.sqrt_mul hD,Real.sqrt_mul hp,Real.sqrt_sq hr.le]
      change (p*n/r^2)*(Real.sqrt D*Real.sqrt m*R*(Real.sqrt p*r)) =
        (p*Real.sqrt D*Real.sqrt p)*n*Real.sqrt m/R
      rw [← hR2]
      field_simp [hR.ne']
      <;> ring
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.RichLineUniformity
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem rich_line_uniformity_remove (C : ℝ) (hC : 0 < C)
    (hUniform : ∀ (L : Finset (Line 3)) (S : Finset (E 3)) (B : ℝ) (k : ℕ),
      L.Nonempty → 0 ≤ B → planeCap L B → 3 ≤ k →
      (∀ x ∈ S,k ≤ lineMultiplicity L x ∧ lineMultiplicity L x ≤ 2*k) →
      (L.card:ℝ)/100 ≤ ((L.filter (fun l => (S.card:ℝ)*k/(100*(L.card:ℝ)) ≤
        (pointsOn S l).card)).card:ℝ) →
      (S.card:ℝ) ≤ C*richLineBudget L.card B k) :
    ∀ (L : Finset (Line 3)) (S : Finset (E 3)) (B : ℝ) (k : ℕ),
      0 ≤ B → planeCap L B → 3 ≤ k →
      (∀ x ∈ S,k ≤ lineMultiplicity L x ∧ lineMultiplicity L x ≤ 2*k) →
      (S.card:ℝ) ≤ C*richLineBudget L.card B k := by
  have hall : ∀ n : ℕ,∀ (L : Finset (Line 3)),L.card = n →
      ∀ (S : Finset (E 3)) (B : ℝ) (k : ℕ),0 ≤ B → planeCap L B → 3 ≤ k →
        (∀ x ∈ S,k ≤ lineMultiplicity L x ∧ lineMultiplicity L x ≤ 2*k) →
        (S.card:ℝ) ≤ C*richLineBudget L.card B k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hLn S B k hB hcap hk hS
      have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      by_cases hSempty : S = ∅
      · subst S
        simpa using mul_nonneg hC.le (richLineBudget_nonneg L.card B k (Nat.cast_nonneg _) hB hkpos.le)
      by_cases hLempty : L = ∅
      · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
        have hxk := (hS x hx).1
        simp [hLempty,lineMultiplicity] at hxk
        omega
      have hL : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr hLempty
      let L₁ := L.filter (fun l => (S.card:ℝ)*k/(100*(L.card:ℝ)) ≤ (pointsOn S l).card)
      by_cases hlarge : (L.card:ℝ)/100 ≤ (L₁.card:ℝ)
      · exact hUniform L S B k hL hB hcap hk hS hlarge
      · have hsmall : (L₁.card:ℝ) < (L.card:ℝ)/100 := lt_of_not_ge hlarge
        have hsmaller : L₁.card < n := by
          have hr : (L₁.card:ℝ) < L.card := hsmall.trans_le (div_le_self (Nat.cast_nonneg _) (by norm_num))
          rw [← hLn]
          exact_mod_cast hr
        have hsub : L₁ ⊆ L := Finset.filter_subset _ _
        have hcap₁ : planeCap L₁ B := by
          intro H
          apply (show ((L₁.filter (fun l => l.1 ≤ H.1)).card:ℝ) ≤
              ((L.filter (fun l => l.1 ≤ H.1)).card:ℝ) from Nat.cast_le.mpr ?_).trans (hcap H)
          apply Finset.card_le_card
          intro l hl
          exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2⟩
        obtain ⟨S',k',hS'sub,hk'3,hk'k,hkhalf,hS',hsize⟩ :=
          sparse_line_uniformity_selection L S k hL hk hS L₁ rfl hsmall
        have hbound := ih L₁.card hsmaller L₁ rfl S' B k' hB hcap₁ hk'3 hS'
        have hcontract := richLineBudget_sparse L.card L₁.card B k k'
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsmall.le hB hkpos hkhalf
        calc
          _ ≤ 4*(S'.card:ℝ) := hsize
          _ ≤ 4*(C*richLineBudget L₁.card B k') := mul_le_mul_of_nonneg_left hbound (by norm_num)
          _ ≤ 4*(C*(richLineBudget L.card B k/4)) := by gcongr
          _ = _ := by ring
  intro L S B k hB hcap hk hS
  exact hall L.card L rfl S B k hB hcap hk hS
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.RichLineTail
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem richPoints_finite (d : ℕ) (L : Finset (Line d)) (k : ℕ) (hk : 2 ≤ k) :
    (richPoints L k).Finite := by
  let A : Line d × Line d → Set (E d) := fun ll => (ll.1.1:Set (E d)) ∩ (ll.2.1:Set (E d))
  have hfinite : (⋃ ll ∈ L.offDiag,A ll).Finite := L.offDiag.finite_toSet.biUnion (fun ll hll =>
    (affine_lines_intersection_bound d ll.1 ll.2 (Finset.mem_offDiag.mp hll).2.2).1)
  apply hfinite.subset
  intro x hx
  have hc : 1 < (L.filter (fun l => x ∈ l.1)).card := by
    change k ≤ (L.filter (fun l => x ∈ l.1)).card at hx
    omega
  obtain ⟨l,hl,l',hl',hne⟩ := Finset.one_lt_card.mp hc
  exact Set.mem_iUnion.mpr ⟨(l,l'),Set.mem_iUnion.mpr
    ⟨Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl').1,hne⟩,
     (Finset.mem_filter.mp hl).2,(Finset.mem_filter.mp hl').2⟩⟩
theorem rich_line_tail_bound (C : ℝ) (hC : 0 < C) (L : Finset (Line 3)) (B : ℝ)
    (hB : 0 ≤ B)
    (hUniform : ∀ (S : Finset (E 3)) (j : ℕ),3 ≤ j →
      (∀ x ∈ S,j ≤ lineMultiplicity L x ∧ lineMultiplicity L x ≤ 2*j) →
      (S.card:ℝ) ≤ C*richLineBudget L.card B j) (k : ℕ) (hk : 3 ≤ k) :
    FiniteCardBound (richPoints L k) (2*C*richLineBudget L.card B k) := by
  have hall : ∀ n : ℕ,∀ j : ℕ,L.card+1-j = n → 3 ≤ j →
      ((richPoints L j).ncard:ℝ) ≤ 2*C*richLineBudget L.card B j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hjn hj
      have hjpos : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      by_cases hlarge : L.card < j
      · have hempty : richPoints L j = ∅ := by
          ext x
          simp only [richPoints,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
          intro hx
          have hc : lineMultiplicity L x ≤ L.card := Finset.card_filter_le _ _
          omega
        rw [hempty]
        simpa using mul_nonneg (by positivity : 0 ≤ 2*C)
          (richLineBudget_nonneg L.card B j (Nat.cast_nonneg _) hB hjpos.le)
      · have hf := richPoints_finite 3 L j (by omega)
        have hf₂ := richPoints_finite 3 L (2*j) (by omega)
        let U := hf.toFinset
        let S := U.filter (fun x => lineMultiplicity L x < 2*j)
        let V := U.filter (fun x => ¬lineMultiplicity L x < 2*j)
        have hV : V = hf₂.toFinset := by
          ext x
          constructor
          · intro hx
            have hxnot : ¬lineMultiplicity L x < 2*j := (Finset.mem_filter.mp hx).2
            apply hf₂.mem_toFinset.mpr
            exact Nat.le_of_not_gt hxnot
          · intro hx
            have hx₂ : 2*j ≤ lineMultiplicity L x := hf₂.mem_toFinset.mp hx
            have hx₁ : j ≤ lineMultiplicity L x := by omega
            exact Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hx₁,by omega⟩
        have hsplit : S.card+V.card = U.card :=
          Finset.card_filter_add_card_filter_not (s := U) (fun x => lineMultiplicity L x < 2*j)
        have hS : (S.card:ℝ) ≤ C*richLineBudget L.card B j := by
          apply hUniform S j hj
          intro x hx
          have hxU := (Finset.mem_filter.mp hx).1
          have hxR : x ∈ richPoints L j := hf.mem_toFinset.mp hxU
          exact ⟨hxR,Nat.le_of_lt (Finset.mem_filter.mp hx).2⟩
        have hnext : L.card+1-2*j < n := by omega
        have htail := ih (L.card+1-2*j) hnext (2*j) rfl (by omega)
        have hVcard : (V.card:ℝ) ≤ 2*C*richLineBudget L.card B (2*j) := by
          rw [hV,← Set.ncard_eq_toFinset_card (richPoints L (2*j)) hf₂]
          simpa only [Nat.cast_mul,Nat.cast_ofNat] using htail
        have hcontract := richLineBudget_double L.card B j (Nat.cast_nonneg _) hB hjpos
        have hVbound : (V.card:ℝ) ≤ C*richLineBudget L.card B j := by
          apply hVcard.trans
          calc
            _ ≤ 2*C*(richLineBudget L.card B j/2) := by gcongr
            _ = _ := by ring
        have hcount : (U.card:ℝ) = (S.card:ℝ)+(V.card:ℝ) := by exact_mod_cast hsplit.symm
        rw [Set.ncard_eq_toFinset_card (richPoints L j) hf]
        change (U.card:ℝ) ≤ _
        linarith
  exact ⟨richPoints_finite 3 L k (by omega),hall (L.card+1-k) k rfl hk⟩
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.LinePartitionOptimization
noncomputable section
namespace DistinctDistances.TrackC
set_option maxHeartbeats 2000000 in
theorem line_partition_optimize (K n m I : ℝ) (hK : 0 < K)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hpair : I ≤ n + m ^ 2)
    (hpart : ∀ r : ℕ, 1 ≤ r →
      I ≤ K * (n * Real.sqrt m / Real.sqrt r + m * r + n + (r : ℝ) ^ 2)) :
    I ≤ (8 * K + 2) * (n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) + n + m) := by
  let main : ℝ := n ^ ((2 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)
  let target : ℝ := main + n + m
  let C : ℝ := 8 * K + 2
  have hnpos : 0 < n := by linarith
  have hmpos : 0 < m := by linarith
  have hmain : 0 ≤ main := by dsimp [main]; positivity
  have htarget : 0 ≤ target := by dsimp [target]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCtwo : 2 ≤ C := by dsimp [C]; linarith
  have hCfour : 4 * K ≤ C := by dsimp [C]; linarith
  have hCfive : 5 * K ≤ C := by dsimp [C]; linarith
  by_cases hsmall : m ^ 2 ≤ n
  · have hI : I ≤ 2 * n := by linarith [hpair]
    have hnT : n ≤ target := by dsimp [target]; linarith
    calc
      I ≤ 2 * n := hI
      _ ≤ C * n := mul_le_mul_of_nonneg_right hCtwo hnpos.le
      _ ≤ C * target := mul_le_mul_of_nonneg_left hnT hC.le
  by_cases hlarge : n ^ 2 ≤ m
  · have hroot : n ≤ Real.sqrt m := by
      apply (Real.le_sqrt hnpos.le hmpos.le).2
      exact hlarge
    have hterm : n * Real.sqrt m ≤ m := by
      calc
        n * Real.sqrt m ≤ Real.sqrt m * Real.sqrt m :=
          mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
        _ = m := Real.mul_self_sqrt hmpos.le
    have hnm : n ≤ m := by nlinarith [sq_nonneg (n - 1)]
    have hpartOne : I ≤ K * (n * Real.sqrt m + m + n + 1) := by
      simpa using hpart 1 (by norm_num)
    have hterms : n * Real.sqrt m + m + n + 1 ≤ 4 * m := by linarith
    have hmT : m ≤ target := by dsimp [target]; linarith
    calc
      I ≤ K * (n * Real.sqrt m + m + n + 1) := hpartOne
      _ ≤ K * (4 * m) := mul_le_mul_of_nonneg_left hterms hK.le
      _ = (4 * K) * m := by ring
      _ ≤ C * m := mul_le_mul_of_nonneg_right hCfour hmpos.le
      _ ≤ C * target := mul_le_mul_of_nonneg_left hmT hC.le
  have hnm2 : n ≤ m ^ 2 := (lt_of_not_ge hsmall).le
  have hmn2 : m < n ^ 2 := lt_of_not_ge hlarge
  let t : ℝ := n ^ ((2 : ℝ) / 3) / m ^ ((1 : ℝ) / 3)
  let rNat : ℕ := ⌊t⌋₊
  let r : ℝ := rNat
  have htpos : 0 < t := by dsimp [t]; positivity
  have ht3 : t ^ 3 = n ^ 2 / m := by
    dsimp [t]
    rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnpos.le,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hmpos.le]
    norm_num
  have htone : 1 < t := by
    have hratio : 1 < n ^ 2 / m := by
      apply (lt_div_iff₀ hmpos).2
      simpa only [one_mul] using hmn2
    have hpow : (1 : ℝ) ^ 3 < t ^ 3 := by simpa [ht3] using hratio
    exact (pow_lt_pow_iff_left₀ (n := 3) (by norm_num) htpos.le (by norm_num)).1 hpow
  have hrone : 1 ≤ rNat := (Nat.one_le_floor_iff t).2 htone.le
  have hrle : r ≤ t := Nat.floor_le htpos.le
  have hrpos : 0 < r := by dsimp [r]; exact_mod_cast (show 0 < rNat by omega)
  have hrhalf : t / 2 ≤ r := by
    by_cases ht2 : t < 2
    · have hrfloorlt : rNat < 2 := (Nat.floor_lt htpos.le).2 ht2
      have hreq : rNat = 1 := by omega
      dsimp [r]
      rw [hreq]
      linarith
    · have ht2' : 2 ≤ t := le_of_not_gt ht2
      have htfloor := Nat.lt_floor_add_one t
      dsimp [r, rNat]
      linarith
  have hmSplit : m ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3) = m := by
    rw [← Real.rpow_add hmpos]
    norm_num
  have hmDiv : m / m ^ ((1 : ℝ) / 3) = m ^ ((2 : ℝ) / 3) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hmpos ((1 : ℝ) / 3)).ne').2
    simpa [mul_comm] using hmSplit.symm
  have hMainEq : m * t = main := by
    dsimp [t, main]
    calc
      m * (n ^ ((2 : ℝ) / 3) / m ^ ((1 : ℝ) / 3)) =
          n ^ ((2 : ℝ) / 3) * (m / m ^ ((1 : ℝ) / 3)) := by ring
      _ = _ := by rw [hmDiv]
  have htle : t ≤ m := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hmpos ((1 : ℝ) / 3))).2
    calc
      n ^ ((2 : ℝ) / 3) ≤ (m ^ 2) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hnpos.le hnm2 (by norm_num)
      _ = m * m ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hmpos.le]
        calc
          m ^ ((2 : ℝ) * (2 / 3)) = m ^ ((1 : ℝ) + 1 / 3) := by
            congr 1 <;> norm_num
          _ = m * m ^ ((1 : ℝ) / 3) := by rw [Real.rpow_add hmpos, Real.rpow_one]
  have htsq : t ^ 2 ≤ main := by nlinarith [htle, hMainEq]
  have hnSplit : n ^ ((1 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) = n := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hnDiv : n / n ^ ((1 : ℝ) / 3) = n ^ ((2 : ℝ) / 3) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hnpos ((1 : ℝ) / 3)).ne').2
    simpa [mul_comm] using hnSplit.symm
  have hsqrtt : Real.sqrt t = n ^ ((1 : ℝ) / 3) / m ^ ((1 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [t]
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hnpos.le, ← Real.rpow_mul hmpos.le]
    congr 1 <;> norm_num
  have hmSix : Real.sqrt m * m ^ ((1 : ℝ) / 6) = m ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hmpos]
    congr 1 <;> norm_num
  have hterm1id : n * Real.sqrt m / Real.sqrt t = main := by
    calc
      n * Real.sqrt m / Real.sqrt t =
          (n / n ^ ((1 : ℝ) / 3)) * (Real.sqrt m * m ^ ((1 : ℝ) / 6)) := by
        rw [hsqrtt]
        field_simp
        <;> ring
      _ = main := by rw [hnDiv, hmSix]
  have hden : Real.sqrt t / 2 ≤ Real.sqrt r := by
    have htwo : Real.sqrt 2 ≤ (2 : ℝ) := by norm_num
    calc
      Real.sqrt t / 2 ≤ Real.sqrt t / Real.sqrt 2 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) htwo
      _ = Real.sqrt (t / 2) := (Real.sqrt_div htpos.le 2).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrhalf
  have hterm1 : n * Real.sqrt m / Real.sqrt r ≤ 2 * main := by
    calc
      n * Real.sqrt m / Real.sqrt r ≤ n * Real.sqrt m / (Real.sqrt t / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * (n * Real.sqrt m / Real.sqrt t) := by ring
      _ = 2 * main := by rw [hterm1id]
  have hterm2 : m * r ≤ main := by
    calc
      m * r ≤ m * t := mul_le_mul_of_nonneg_left hrle hmpos.le
      _ = main := hMainEq
  have hterm4 : r ^ 2 ≤ main :=
    (pow_le_pow_left₀ hrpos.le hrle 2).trans htsq
  have hterms : n * Real.sqrt m / Real.sqrt r + m * r + n + r ^ 2 ≤ 5 * target := by
    dsimp [target]
    linarith
  have hpartBound : I ≤ K * (n * Real.sqrt m / Real.sqrt r + m * r + n + r ^ 2) :=
    hpart rNat hrone
  calc
    I ≤ K * (n * Real.sqrt m / Real.sqrt r + m * r + n + r ^ 2) := hpartBound
    _ ≤ K * (5 * target) := mul_le_mul_of_nonneg_left hterms hK.le
    _ = (5 * K) * target := by ring
    _ ≤ C * target := mul_le_mul_of_nonneg_right hCfive htarget
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.CircleAlgebra
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DistinctDistances.TrackC
noncomputable def circleEquation (a b r : ℝ) : Poly 2 :=
  (X 0 - C a) ^ 2 + (X 1 - C b) ^ 2 - C (r ^ 2)
theorem bivariate_linear_form (p : Poly 2) (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 1 := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1
  · rcases hm with rfl | rfl | rfl
    all_goals simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, eq_comm]
  · have hc : p.coeff m = 0 := by
      by_contra hc
      have hdegree := (MvPolynomial.le_totalDegree (mem_support_iff.mpr hc)).trans hp
      have hsum : m.sum (fun _ n => n) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype] <;> simp [Fin.sum_univ_two]
      rw [hsum] at hdegree
      apply hm
      by_cases h0 : m 0 = 0
      · by_cases h1 : m 1 = 0
        · left
          ext i
          fin_cases i <;> simp [h0, h1]
        · right; right
          have h1' : m 1 = 1 := by omega
          ext i
          fin_cases i <;> simp [h0, h1']
      · right; left
        have h0' : m 0 = 1 := by omega
        have h1 : m 1 = 0 := by omega
        ext i
        fin_cases i <;> simp [h0', h1]
    simp only [not_or] at hm
    simp [MvPolynomial.coeff_X, hc, hm.1, hm.2.1, hm.2.2, eq_comm]
theorem circleEquation_totalDegree (a b r : ℝ) :
    (circleEquation a b r).totalDegree = 2 := by
  classical
  have hlin (i : Fin 2) (c : ℝ) : ((X i - C c : Poly 2)).totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (by simp)
  have hsq (i : Fin 2) (c : ℝ) : ((X i - C c : Poly 2) ^ 2).totalDegree ≤ 2 := by
    exact (totalDegree_pow _ _).trans (by have := hlin i c; omega)
  have hup : (circleEquation a b r).totalDegree ≤ 2 := by
    exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (hsq 0 a) (hsq 1 b))) (by simp only [totalDegree_C]; omega))
  have hc : (circleEquation a b r).coeff (Finsupp.single 0 2) = 1 := by
    have he : circleEquation a b r = X 0 ^ 2 + X 1 ^ 2 +
        C (-2 * a) * X 0 + C (-2 * b) * X 1 + C (a ^ 2 + b ^ 2 - r ^ 2) := by
      norm_num only [circleEquation, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rw [he]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num [Finsupp.single_eq_single_iff, eq_comm]
  have hlow := le_totalDegree (mem_support_iff.mpr (by rw [hc]; norm_num))
  have : 2 ≤ (circleEquation a b r).totalDegree := by simpa using hlow
  omega
private theorem isUnit_of_totalDegree_zero (p : Poly 2) (hp : p ≠ 0)
    (hdeg : p.totalDegree = 0) : IsUnit p := by
  apply MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
  refine ⟨isUnit_iff_ne_zero.mpr ?_, hdeg⟩
  intro hc
  apply hp
  rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, hc]
  simp
theorem circleEquation_irreducible (a b r : ℝ) : Irreducible (circleEquation a b r) := by
  classical
  have hdeg := circleEquation_totalDegree a b r
  have hne : circleEquation a b r ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdeg
    omega
  refine ⟨?_, ?_⟩
  · intro hunit
    have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hunit).2
    omega
  · intro g h heq
    by_cases hgu : IsUnit g
    · exact Or.inl hgu
    by_cases hhu : IsUnit h
    · exact Or.inr hhu
    exfalso
    have hg0 : g ≠ 0 := by intro hz; rw [hz, zero_mul] at heq; exact hne heq
    have hh0 : h ≠ 0 := by intro hz; rw [hz, mul_zero] at heq; exact hne heq
    have hsum : g.totalDegree + h.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain hg0 hh0, ← heq]
      exact hdeg
    have hgpos : 0 < g.totalDegree := by
      by_contra! hn
      exact hgu (isUnit_of_totalDegree_zero g hg0 (Nat.le_zero.mp hn))
    have hhpos : 0 < h.totalDegree := by
      by_contra! hn
      exact hhu (isUnit_of_totalDegree_zero h hh0 (Nat.le_zero.mp hn))
    have hgdeg : g.totalDegree ≤ 1 := by omega
    have hhdeg : h.totalDegree ≤ 1 := by omega
    let g0 := g.coeff 0
    let gx := g.coeff (Finsupp.single 0 1)
    let gy := g.coeff (Finsupp.single 1 1)
    let h0 := h.coeff 0
    let hx := h.coeff (Finsupp.single 0 1)
    let hy := h.coeff (Finsupp.single 1 1)
    have heval (x y : ℝ) :
        (x-a)^2 + (y-b)^2 - r^2 = (g0 + gx*x + gy*y) * (h0 + hx*x + hy*y) := by
      have hv := congrArg (MvPolynomial.eval (![x,y] : Fin 2 → ℝ)) heq
      rw [bivariate_linear_form g hgdeg, bivariate_linear_form h hhdeg] at hv
      simpa [circleEquation, g0, gx, gy, h0, hx, hy] using hv
    have hxx : gx * hx = 1 := by
      have h1 := heval 1 0
      have hn := heval (-1) 0
      have hz := heval 0 0
      nlinarith
    have hyy : gy * hy = 1 := by
      have h1 := heval 0 1
      have hn := heval 0 (-1)
      have hz := heval 0 0
      nlinarith
    have hxy : gx * hy + gy * hx = 0 := by
      have h1 := heval 1 1
      have hn := heval (-1) (-1)
      have hz := heval 0 0
      nlinarith
    have hp : (gx * hy) * (gy * hx) = 1 := by
      calc
        (gx * hy) * (gy * hx) = (gx * hx) * (gy * hy) := by ring
        _ = 1 := by rw [hxx, hyy]; norm_num
    have hz : (gx * hy + gy * hx)^2 = 0 := by rw [hxy]; norm_num
    nlinarith [sq_nonneg (gx * hy - gy * hx)]
private theorem coefficient_eq_zero_of_interval (p : MvPolynomial (Fin 1) ℝ)
    (l u : ℝ) (hlu : l < u)
    (hp : ∀ y ∈ Set.Ioo l u, MvPolynomial.eval (fun _ => y) p = 0) : p = 0 := by
  apply (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective
  rw [map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Ioo_infinite hlu).mono
  intro y hy
  change ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) p).eval y = 0
  have he := MvPolynomial.eval₂_const_uniqueAlgEquiv
    (f := p) (φ := RingHom.id ℝ) (a := y)
  change ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) p).eval y =
    MvPolynomial.eval (fun _ => y) p at he
  rw [he]
  exact hp y hy
theorem circleEquation_dvd_of_vanish (a b r : ℝ) (hr : 0 < r) (f : Poly 2)
    (hf : ∀ x y : ℝ, (x-a)^2 + (y-b)^2 = r^2 →
      MvPolynomial.eval (![x,y] : Fin 2 → ℝ) f = 0) :
    circleEquation a b r ∣ f := by
  classical
  let e := MvPolynomial.finSuccEquiv ℝ 1
  let q : Polynomial (MvPolynomial (Fin 1) ℝ) :=
    (Polynomial.X - Polynomial.C (C a))^2 +
      Polynomial.C ((X 0 - C b)^2 - C (r^2))
  have hqeq : e (circleEquation a b r) = q := by
    have hcases : Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 1) ℝ))
        (fun i => Polynomial.C (X i)) (1 : Fin 2) = Polynomial.C (X 0) := rfl
    simp [e, q, circleEquation, MvPolynomial.finSuccEquiv_apply, hcases] <;> ring
  have hsq : ((Polynomial.X - Polynomial.C (C a))^2 :
      Polynomial (MvPolynomial (Fin 1) ℝ)).Monic :=
    (Polynomial.monic_X_sub_C (C a)).pow 2
  have hsdeg : ((Polynomial.X - Polynomial.C (C a))^2 :
      Polynomial (MvPolynomial (Fin 1) ℝ)).natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C (C a)).natDegree_pow]
    simp
  have hqmon : q.Monic := by
    apply hsq.add_of_left
    apply lt_of_le_of_lt Polynomial.degree_C_le
    rw [Polynomial.degree_eq_natDegree hsq.ne_zero, hsdeg]
    norm_num
  have hqdeg : q.natDegree = 2 := by
    simpa only [q, Polynomial.natDegree_add_C] using hsdeg
  have hqone : q ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hqdeg
    omega
  let v := (e f) %ₘ q
  have hvdeg : v.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_modByMonic_lt (e f) hqmon hqone
    change ((e f) %ₘ q).natDegree ≤ 1
    omega
  have hvlinear : v = Polynomial.C (v.coeff 1) * Polynomial.X + Polynomial.C (v.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hvdeg
  have heval (x y : ℝ) : (e f).eval₂ (MvPolynomial.eval (fun _ => y)) x =
      MvPolynomial.eval (![x,y] : Fin 2 → ℝ) f := by
    have h := (MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => y) x f).symm
    have hvec : Fin.cons x (fun _ : Fin 1 => y) = (![x,y] : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> rfl
    simpa [e, Polynomial.eval_map, hvec] using h
  have hcoeff (y : ℝ) (hy : y ∈ Set.Ioo (b-r) (b+r)) :
      MvPolynomial.eval (fun _ => y) (v.coeff 1) = 0 ∧
      MvPolynomial.eval (fun _ => y) (v.coeff 0) = 0 := by
    let t := Real.sqrt (r^2 - (y-b)^2)
    have hinner : 0 < r^2 - (y-b)^2 := by
      have hp := mul_pos (show 0 < r - (y-b) by linarith [hy.2])
        (show 0 < r + (y-b) by linarith [hy.1])
      nlinarith
    have ht : 0 < t := Real.sqrt_pos.mpr hinner
    have htsq : t^2 = r^2 - (y-b)^2 := Real.sq_sqrt hinner.le
    have hroot (x : ℝ) (hx : (x-a)^2 + (y-b)^2 = r^2) :
        q.eval₂ (MvPolynomial.eval (fun _ => y)) x = 0 := by
      simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_sub, map_pow, eval_X, eval_C]
      nlinarith
    have hrem (x : ℝ) (hx : (x-a)^2 + (y-b)^2 = r^2) :
        MvPolynomial.eval (fun _ => y) (v.coeff 1) * x +
          MvPolynomial.eval (fun _ => y) (v.coeff 0) = 0 := by
      have hv : v.eval₂ (MvPolynomial.eval (fun _ => y)) x = 0 := by
        rw [show v = (e f) %ₘ q from rfl,
          Polynomial.eval₂_modByMonic_eq_self_of_root (hroot x hx), heval]
        exact hf x y hx
      rw [hvlinear] at hv
      simpa using hv
    have hp := hrem (a+t) (by nlinarith [htsq])
    have hm := hrem (a-t) (by nlinarith [htsq])
    have hmul : MvPolynomial.eval (fun _ => y) (v.coeff 1) * t = 0 := by nlinarith
    have hA : MvPolynomial.eval (fun _ => y) (v.coeff 1) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (ne_of_gt ht)
    refine ⟨hA, ?_⟩
    rw [hA] at hp
    simpa using hp
  have hA : v.coeff 1 = 0 := coefficient_eq_zero_of_interval _ (b-r) (b+r)
    (by linarith) (fun y hy => (hcoeff y hy).1)
  have hB : v.coeff 0 = 0 := coefficient_eq_zero_of_interval _ (b-r) (b+r)
    (by linarith) (fun y hy => (hcoeff y hy).2)
  have hvzero : v = 0 := by rw [hvlinear, hA, hB]; simp
  have hdiv : q ∣ e f := (Polynomial.modByMonic_eq_zero_iff_dvd hqmon).mp hvzero
  obtain ⟨g, hg⟩ := hdiv
  refine ⟨e.symm g, ?_⟩
  apply e.injective
  rw [map_mul, hqeq, e.apply_symm_apply]
  exact hg
end DistinctDistances.TrackC
end
