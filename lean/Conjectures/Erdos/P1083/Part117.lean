import Mathlib
import Conjectures.Erdos.P1083.Part116

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.Stars
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
set_option maxHeartbeats 1000000 in
theorem exists_independent_selection {α K V : Type*} [DecidableEq α] [Field K] [AddCommGroup V]
    [Module K V] (G : Finset (α × α)) (hG : ∀ e ∈ G, e.swap ∈ G) (vec : α → α → V)
    (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hrank : ∀ p : α, ∀ T ⊆ (G.filter fun e => e.1 = p).image Prod.snd,
      c₁ * T.card ≤ Module.finrank K (Submodule.span K ((vec p) '' (T : Set α)))) :
    ∃ S ⊆ G, (∀ e ∈ S, e.swap ∈ S) ∧ c₁ / (c₁ + 2) * G.card ≤ S.card ∧
      ∀ p : α, LinearIndependent K
        (fun q : ((S.filter fun e => e.1 = p).image Prod.snd : Finset α) => vec p q) := by
  classical
  let partners (S : Finset (α × α)) (p : α) : Finset α :=
    (S.filter fun e => e.1 = p).image Prod.snd
  let Good : Finset (α × α) → Prop := fun S =>
    S ⊆ G ∧ (∀ e ∈ S, e.swap ∈ S) ∧
      ∀ p : α, LinearIndependent K
        (fun q : (partners S p : Finset α) => vec p q)
  let candidates := G.powerset.filter Good
  have hCandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp), ?_⟩
    refine ⟨by simp, ?_, ?_⟩
    · simp
    · intro p
      rw [show partners (∅ : Finset (α × α)) p = ∅ by simp [partners]]
      exact linearIndependent_empty_type
  obtain ⟨S, hSCan, hSmax⟩ := Finset.exists_max_image candidates Finset.card hCandidates
  have hSgood : Good S := (Finset.mem_filter.mp hSCan).2
  have hSsub : S ⊆ G := hSgood.1
  have hSsymm : ∀ e ∈ S, e.swap ∈ S := hSgood.2.1
  have hSindep : ∀ p : α, LinearIndependent K
      (fun q : (partners S p : Finset α) => vec p q) := hSgood.2.2
  let vertices := G.image Prod.fst
  have hsourceCard (F : Finset (α × α)) (hFG : F ⊆ G) :
      F.card = ∑ p ∈ vertices, ((F.filter fun e => e.1 = p).image Prod.snd).card := by
    let fiber := fun p : α => F.filter fun e => e.1 = p
    have hUnion : vertices.biUnion fiber = F := by
      ext e
      constructor
      · intro he
        rcases Finset.mem_biUnion.mp he with ⟨p, hpV, hpF⟩
        exact (Finset.mem_filter.mp hpF).1
      · intro he
        have heG := hFG he
        apply Finset.mem_biUnion.mpr
        refine ⟨e.1, Finset.mem_image.mpr ⟨e, heG, rfl⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨he, rfl⟩
    have hDisjoint : (vertices : Set α).PairwiseDisjoint fiber := by
      intro p hpV q hqV hpq
      apply Finset.disjoint_left.mpr
      intro e hep heq
      have hep' := (Finset.mem_filter.mp hep).2
      have heq' := (Finset.mem_filter.mp heq).2
      exact hpq (hep'.symm.trans heq')
    have hFiberCard (p : α) :
        (fiber p).card = ((fiber p).image Prod.snd).card := by
      symm
      apply Finset.card_image_of_injOn
      intro e he e' he' hsnd
      have hefst := (Finset.mem_filter.mp he).2
      have he'fst := (Finset.mem_filter.mp he').2
      exact Prod.ext (hefst.trans he'fst.symm) hsnd
    calc
      F.card = (vertices.biUnion fiber).card := by rw [hUnion]
      _ = ∑ p ∈ vertices, (fiber p).card := Finset.card_biUnion hDisjoint
      _ = ∑ p ∈ vertices, ((fiber p).image Prod.snd).card := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hFiberCard p
  have hblock (e : α × α) (heG : e ∈ G) (heS : e ∉ S) :
      vec e.1 e.2 ∈ Submodule.span K (vec e.1 '' (partners S e.1 : Set α)) ∨
      vec e.2 e.1 ∈ Submodule.span K (vec e.2 '' (partners S e.2 : Set α)) := by
    rcases e with ⟨p, q⟩
    let e : α × α := (p, q)
    by_contra hn
    have hno1 : vec e.1 e.2 ∉ Submodule.span K (vec e.1 '' (partners S e.1 : Set α)) := by
      intro h
      exact hn (Or.inl h)
    have hno2 : vec e.2 e.1 ∉ Submodule.span K (vec e.2 '' (partners S e.2 : Set α)) := by
      intro h
      exact hn (Or.inr h)
    let S' := insert e (insert e.swap S)
    have hS'sub : S' ⊆ G := by
      intro f hf
      rcases Finset.mem_insert.mp hf with hfe | hf
      · rw [hfe]
        exact heG
      · rcases Finset.mem_insert.mp hf with hfswap | hf
        · rw [hfswap]
          exact hG e heG
        · exact hSsub hf
    have hS'symm : ∀ f ∈ S', f.swap ∈ S' := by
      intro f hf
      rcases Finset.mem_insert.mp hf with hfe | hf
      · rw [hfe]
        simp [S', e]
      · rcases Finset.mem_insert.mp hf with hfswap | hf
        · rw [hfswap]
          simp [S', e]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSsymm f hf))
    have hstar1 : partners S' e.1 = insert e.2 (partners S e.1) := by
      ext q
      simp [S', partners, e] <;> aesop
    have hstar2 : partners S' e.2 = insert e.1 (partners S e.2) := by
      ext q
      simp [S', partners, e] <;> aesop
    have hstarOther (p : α) (hp1 : p ≠ e.1) (hp2 : p ≠ e.2) :
        partners S' p = partners S p := by
      ext q
      simp [S', partners, e, hp1, hp2, ne_comm] <;> aesop
    have hqnot : e.2 ∉ partners S e.1 := by
      intro hq
      apply hno1
      exact Submodule.subset_span ⟨e.2, hq, rfl⟩
    have hpnot : e.1 ∉ partners S e.2 := by
      intro hp
      apply hno2
      exact Submodule.subset_span ⟨e.1, hp, rfl⟩
    have hNew1 : LinearIndependent K
        (fun x : Option (partners S e.1) => Option.casesOn' x (vec e.1 e.2) (fun y => vec e.1 y)) := by
      have hrange : Set.range (fun y : partners S e.1 => vec e.1 y) =
          vec e.1 '' (partners S e.1 : Set α) := by
        ext v
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy⟩, rfl⟩
      have hnoRange : vec e.1 e.2 ∉
          Submodule.span K (Set.range (fun y : partners S e.1 => vec e.1 y)) := by
        simpa [hrange] using hno1
      exact LinearIndependent.option (hSindep e.1) hnoRange
    have hNew2 : LinearIndependent K
        (fun x : Option (partners S e.2) => Option.casesOn' x (vec e.2 e.1) (fun y => vec e.2 y)) := by
      have hrange : Set.range (fun y : partners S e.2 => vec e.2 y) =
          vec e.2 '' (partners S e.2 : Set α) := by
        ext v
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy⟩, rfl⟩
      have hnoRange : vec e.2 e.1 ∉
          Submodule.span K (Set.range (fun y : partners S e.2 => vec e.2 y)) := by
        simpa [hrange] using hno2
      exact LinearIndependent.option (hSindep e.2) hnoRange
    let eSub1 := Finset.subtypeInsertEquivOption hqnot
    have hfun1 : (fun x : Option (partners S e.1) =>
        Option.casesOn' x (vec e.1 e.2) (fun y => vec e.1 y)) ∘ eSub1 =
          fun x : (insert e.2 (partners S e.1) : Finset α) => vec e.1 x := by
      funext x
      by_cases hx : (x : α) = e.2
      · have hx' : x = ⟨e.2, Finset.mem_insert_self _ _⟩ := Subtype.ext hx
        subst x
        simp [eSub1, Finset.subtypeInsertEquivOption]
      · simp [eSub1, Finset.subtypeInsertEquivOption, hx]
    let eSub2 := Finset.subtypeInsertEquivOption hpnot
    have hfun2 : (fun x : Option (partners S e.2) =>
        Option.casesOn' x (vec e.2 e.1) (fun y => vec e.2 y)) ∘ eSub2 =
          fun x : (insert e.1 (partners S e.2) : Finset α) => vec e.2 x := by
      funext x
      by_cases hx : (x : α) = e.1
      · have hx' : x = ⟨e.1, Finset.mem_insert_self _ _⟩ := Subtype.ext hx
        subst x
        simp [eSub2, Finset.subtypeInsertEquivOption]
      · simp [eSub2, Finset.subtypeInsertEquivOption, hx]
    have hNew1Fin : LinearIndependent K
        (fun x : (insert e.2 (partners S e.1) : Finset α) => vec e.1 x) :=
      (linearIndependent_equiv' eSub1 hfun1).mpr hNew1
    have hNew2Fin : LinearIndependent K
        (fun x : (insert e.1 (partners S e.2) : Finset α) => vec e.2 x) :=
      (linearIndependent_equiv' eSub2 hfun2).mpr hNew2
    have hS'Indep : ∀ p : α, LinearIndependent K
        (fun q : (partners S' p : Finset α) => vec p q) := by
      intro p
      by_cases hp1 : p = e.1
      · subst p
        rw [hstar1]
        exact hNew1Fin
      · by_cases hp2 : p = e.2
        · subst p
          rw [hstar2]
          exact hNew2Fin
        · rw [hstarOther p hp1 hp2]
          exact hSindep p
    have hS'good : Good S' := ⟨hS'sub, hS'symm, hS'Indep⟩
    have hS'can : S' ∈ candidates := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr hS'sub, hS'good⟩
    have hS'le : S'.card ≤ S.card := hSmax S' hS'can
    have hSsubset' : S ⊆ S' := by
      intro f hf
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hf)
    have hS'neq : S ≠ S' := by
      intro hEq
      apply heS
      have heIn : e ∈ S' := by simp [S', e]
      simpa [hEq] using heIn
    have hS'card : S.card < S'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsubset', hS'neq⟩)
    omega
  let bad := (G \ S).filter fun e =>
    vec e.1 e.2 ∈ Submodule.span K (vec e.1 '' (partners S e.1 : Set α))
  have hBadSub : bad ⊆ G := by
    intro e he
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp he).1)).1
  have hBadCover : G \ S ⊆ bad ∪ bad.image Prod.swap := by
    intro e he
    have heG := (Finset.mem_sdiff.mp he).1
    have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
    rcases hblock e heG heS with hleft | hright
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨he, hleft⟩))
    · have hswapG : e.swap ∈ G := hG e heG
      have hswapS : e.swap ∉ S := by
        intro hs
        apply heS
        simpa using hSsymm e.swap hs
      have hswapBad : e.swap ∈ bad := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨hswapG, hswapS⟩, ?_⟩
        simpa using hright
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e.swap, hswapBad, by simp⟩))
  have hBadCard : (G \ S).card ≤ 2 * bad.card := by
    calc
      (G \ S).card ≤ (bad ∪ bad.image Prod.swap).card := Finset.card_le_card hBadCover
      _ ≤ bad.card + (bad.image Prod.swap).card := Finset.card_union_le _ _
      _ = 2 * bad.card := by
        have hswapCard : (bad.image Prod.swap).card = bad.card := by
          apply Finset.card_image_of_injOn
          intro e he e' he' hs
          exact Prod.ext (congrArg Prod.fst (congrArg Prod.swap hs))
            (congrArg Prod.snd (congrArg Prod.swap hs))
        rw [hswapCard]
        omega
  have hBadSum := hsourceCard bad hBadSub
  have hStarSum := hsourceCard S hSsub
  have hBadSumR : (bad.card : ℝ) =
      ∑ p ∈ vertices, (((bad.filter fun e => e.1 = p).image Prod.snd).card : ℝ) := by
    exact_mod_cast hBadSum
  have hStarSumR : (∑ p ∈ vertices, (partners S p).card : ℝ) = (S.card : ℝ) := by
    have h := hStarSum
    simpa [partners] using congrArg (fun n : ℕ => (n : ℝ)) h.symm
  have hBadBound (p : α) (hpV : p ∈ vertices) :
      c₁ * (((bad.filter fun e => e.1 = p).image Prod.snd).card : ℝ) ≤
        ((partners S p).card : ℝ) := by
    let T := (bad.filter fun e => e.1 = p).image Prod.snd
    have hTsub : T ⊆ (G.filter fun e => e.1 = p).image Prod.snd := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      have heB := (Finset.mem_filter.mp he).1
      have heG := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp heB).1)).1
      have hep := (Finset.mem_filter.mp he).2
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heG, hep⟩, rfl⟩
    have hvec : ∀ q ∈ T, vec p q ∈ Submodule.span K (vec p '' (partners S p : Set α)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      have heB := (Finset.mem_filter.mp he).1
      have hefirst := (Finset.mem_filter.mp he).2
      have hcond := (Finset.mem_filter.mp heB).2
      simpa [hefirst] using hcond
    have hspan : Submodule.span K (vec p '' (T : Set α)) ≤
        Submodule.span K (vec p '' (partners S p : Set α)) := by
      apply Submodule.span_le.2
      rintro _ ⟨q, hq, rfl⟩
      exact hvec q hq
    letI : FiniteDimensional K (Submodule.span K (vec p '' (partners S p : Set α))) :=
      FiniteDimensional.span_of_finite K
        (Set.Finite.image (vec p) (Set.toFinite (partners S p : Set α)))
    have hdim : Module.finrank K (Submodule.span K (vec p '' (T : Set α))) ≤
        Module.finrank K (Submodule.span K (vec p '' (partners S p : Set α))) :=
      Submodule.finrank_mono hspan
    have hdimS : Module.finrank K (Submodule.span K (vec p '' (partners S p : Set α))) ≤
        (partners S p).card := by
      have himage : ((partners S p).image (vec p) : Set V) =
          vec p '' (partners S p : Set α) := by
        ext x
        simp
      rw [← himage]
      calc
        Module.finrank K (Submodule.span K
            (((partners S p).image (vec p) : Finset V) : Set V)) ≤
            ((partners S p).image (vec p)).card := by
              simpa only [Set.finrank] using finrank_span_finset_le_card ((partners S p).image (vec p))
        _ ≤ (partners S p).card := Finset.card_image_le
    have hr := hrank p T hTsub
    have hdimR : (Module.finrank K (Submodule.span K (vec p '' (T : Set α))) : ℝ) ≤
        (Module.finrank K (Submodule.span K (vec p '' (partners S p : Set α))) : ℝ) := by
      exact_mod_cast hdim
    have hdimSR : (Module.finrank K (Submodule.span K (vec p '' (partners S p : Set α))) : ℝ) ≤
        (partners S p).card := by
      exact_mod_cast hdimS
    have hrR : c₁ * (T.card : ℝ) ≤
        (Module.finrank K (Submodule.span K (vec p '' (T : Set α))) : ℝ) := hr
    exact hrR.trans (hdimR.trans hdimSR)
  have hsumBound : c₁ * (bad.card : ℝ) ≤ (S.card : ℝ) := by
    calc
      c₁ * (bad.card : ℝ) =
          ∑ p ∈ vertices, c₁ * (((bad.filter fun e => e.1 = p).image Prod.snd).card : ℝ) := by
            rw [hBadSumR, Finset.mul_sum]
      _ ≤ ∑ p ∈ vertices, ((partners S p).card : ℝ) :=
        Finset.sum_le_sum fun p hp => hBadBound p hp
      _ = (S.card : ℝ) := hStarSumR
  have hBadCardR : ((G \ S).card : ℝ) ≤ 2 * (bad.card : ℝ) := by exact_mod_cast hBadCard
  have hdelScaled : c₁ * ((G \ S).card : ℝ) ≤ 2 * (S.card : ℝ) := by
    calc
      c₁ * ((G \ S).card : ℝ) ≤ c₁ * (2 * (bad.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hBadCardR (le_of_lt hc₁)
      _ = 2 * (c₁ * (bad.card : ℝ)) := by ring
      _ ≤ 2 * (S.card : ℝ) := mul_le_mul_of_nonneg_left hsumBound (by norm_num)
  have hPartition : (G \ S).card + S.card = G.card := Finset.card_sdiff_add_card_eq_card hSsub
  have hPartitionR : ((G \ S).card : ℝ) + (S.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hPartition
  have hTotal : c₁ * (G.card : ℝ) ≤ (c₁ + 2) * (S.card : ℝ) := by
    rw [← hPartitionR]
    nlinarith [hdelScaled]
  have hden : 0 < c₁ + 2 := by linarith
  refine ⟨S, hSsub, hSsymm, ?_, ?_⟩
  · have hratio : (c₁ * (G.card : ℝ)) / (c₁ + 2) ≤ (S.card : ℝ) :=
      (div_le_iff₀ hden).2 (by simpa [mul_comm] using hTotal)
    simpa [div_mul_eq_mul_div] using hratio
  · simpa [partners] using hSindep
variable {d : ℕ}
theorem independentStar_aeval_monomial_smul {D : ℕ} (c : ℂ) (v : Fin d → ℂ)
    (s : Fin d →₀ ℕ) (a : ℂ) (hs : s.degree = D) :
    MvPolynomial.aeval (c • v) (MvPolynomial.monomial s a) =
      c ^ D * MvPolynomial.aeval v (MvPolynomial.monomial s a) := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hsmul : ∀ i : Fin d, ((c • v) i) = c * v i := fun i => by
    simp [Pi.smul_apply, smul_eq_mul]
  have hprod : s.prod (fun i k => ((c • v) i) ^ k) =
      c ^ D * s.prod (fun i k => (v i) ^ k) := by
    simp only [Finsupp.prod]
    calc ∏ i ∈ s.support, (((c • v) i) ^ (s i))
        = ∏ i ∈ s.support, (c ^ (s i) * (v i) ^ (s i)) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hsmul i, mul_pow]
      _ = (∏ i ∈ s.support, c ^ (s i)) * (∏ i ∈ s.support, (v i) ^ (s i)) :=
        Finset.prod_mul_distrib
      _ = c ^ D * (∏ i ∈ s.support, (v i) ^ (s i)) := by
        congr 1
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hs]
  calc a * s.prod (fun i k => ((c • v) i) ^ k)
      = a * (c ^ D * s.prod (fun i k => (v i) ^ k)) := by rw [hprod]
    _ = c ^ D * (a * s.prod (fun i k => (v i) ^ k)) := by ring
theorem independentStar_aeval_homogeneous_smul {D : ℕ} (c : ℂ) (v : Fin d → ℂ)
    (p : MvPolynomial (Fin d) ℂ) (h : p.IsHomogeneous D) :
    MvPolynomial.aeval (c • v) p = c ^ D * MvPolynomial.aeval v p := by
  have hexpand : ∀ w : Fin d → ℂ, MvPolynomial.aeval w p =
      ∑ s ∈ p.support, MvPolynomial.aeval w (MvPolynomial.monomial s (p.coeff s)) := by
    intro w
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hexpand (c • v), hexpand v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hsum : D = ∑ i ∈ s.support, s i := h.degree_eq_sum_deg_support hs
  have hdeg : s.degree = D := by
    rw [Finsupp.degree_apply]
    exact hsum.symm
  exact independentStar_aeval_monomial_smul c v s (p.coeff s) hdeg
theorem independentStar_homEval_smul {D : ℕ} (c : ℂ) (v : Fin d → ℂ) :
    homEval d D (c • v) = c ^ D • homEval d D v := by
  ext ⟨p, hp⟩
  show MvPolynomial.aeval (c • v) p = (c ^ D • homEval d D v) ⟨p, hp⟩
  rw [LinearMap.smul_apply]
  show MvPolynomial.aeval (c • v) p = c ^ D • MvPolynomial.aeval v p
  rw [smul_eq_mul]
  exact independentStar_aeval_homogeneous_smul c v p
    ((MvPolynomial.mem_homogeneousSubmodule D p).mp hp)
theorem independentStar_cplx_smul (t : ℝ) (a : RPoint d) :
    cplx (t • a) = (t : ℂ) • cplx a := by
  ext i
  simp [cplx]
end Reduction
section
open Reduction
variable {d : ℕ}
theorem IndependentStar.eq_of_smul {D : ℕ} {p : RPoint d} {T : Finset (RPoint d)}
    (hT : IndependentStar D p T) {q q' : RPoint d} (hq : q ∈ T) (hq' : q' ∈ T) (t : ℝ)
    (h : q' - p = t • (q - p)) : q' = q := by
  have hcmplx : cplx (q' - p) = (t : ℂ) • cplx (q - p) := by
    rw [h]
    exact independentStar_cplx_smul t (q - p)
  have hscale : homEval d D (cplx (q' - p)) =
      ((t : ℂ) ^ D) • homEval d D (cplx (q - p)) := by
    rw [hcmplx]
    exact independentStar_homEval_smul ((t : ℂ)) (cplx (q - p))
  have hidx : (⟨q', hq'⟩ : T) = ⟨q, hq⟩ :=
    hT.eq_of_smul_apply_eq_smul_apply (1 : ℂ) (((t : ℂ) ^ D))
      ⟨q', hq'⟩ ⟨q, hq⟩ one_ne_zero (by simpa using hscale)
  exact congrArg Subtype.val hidx
open Classical in
theorem IndependentStar.image_linearIsometryEquiv {D : ℕ} {p : RPoint d} {T : Finset (RPoint d)}
    (hT : IndependentStar D p T) (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) :
    IndependentStar D (R p) (T.image R) := by
  classical
  let H := MvPolynomial.homogeneousSubmodule (Fin d) ℂ D
  let sub (L : RPoint d ≃ₗ[ℝ] RPoint d) (i : Fin d) : MvPolynomial (Fin d) ℂ :=
    ∑ j : Fin d, MvPolynomial.C
      (((L (EuclideanSpace.basisFun (Fin d) ℝ j)) i : ℝ) : ℂ) * MvPolynomial.X j
  have hsubHom (L : RPoint d ≃ₗ[ℝ] RPoint d) (i : Fin d) : (sub L i).IsHomogeneous 1 := by
    change (∑ j : Fin d,
      MvPolynomial.C (((L (EuclideanSpace.basisFun (Fin d) ℝ j)) i : ℝ) : ℂ) *
        MvPolynomial.X j).IsHomogeneous 1
    apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    exact MvPolynomial.isHomogeneous_C_mul_X _ _
  have hrepr (v : RPoint d) :
      v = ∑ j : Fin d, v j • EuclideanSpace.basisFun (Fin d) ℝ j := by
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v |>.symm
  have hcoeff (A B : RPoint d ≃ₗ[ℝ] RPoint d) (hAB : ∀ x, A (B x) = x)
      (i k : Fin d) :
      ∑ j : Fin d, (A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
          (B (EuclideanSpace.basisFun (Fin d) ℝ k) j) =
        (EuclideanSpace.basisFun (Fin d) ℝ k) i := by
    have hreprB : B (EuclideanSpace.basisFun (Fin d) ℝ k) =
        ∑ j : Fin d, B (EuclideanSpace.basisFun (Fin d) ℝ k) j •
          EuclideanSpace.basisFun (Fin d) ℝ j := hrepr _
    have h := congrArg (fun x : RPoint d => x i) (congrArg A hreprB)
    rw [hAB] at h
    simpa [map_sum, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm
  have hsubComp (A B : RPoint d ≃ₗ[ℝ] RPoint d) (hAB : ∀ x, A (B x) = x) :
      (MvPolynomial.aeval (sub B)).comp (MvPolynomial.aeval (sub A)) =
        AlgHom.id ℂ (MvPolynomial (Fin d) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
    change MvPolynomial.aeval (sub B) (sub A i) = MvPolynomial.X i
    calc
      MvPolynomial.aeval (sub B) (sub A i) =
          ∑ j : Fin d, MvPolynomial.C
            (algebraMap ℝ ℂ (A (EuclideanSpace.basisFun (Fin d) ℝ j) i)) *
            (∑ k : Fin d, MvPolynomial.C
              (algebraMap ℝ ℂ (B (EuclideanSpace.basisFun (Fin d) ℝ k) j)) *
              MvPolynomial.X k) := by
        simp [sub]
      _ = ∑ k : Fin d, (∑ j : Fin d,
            MvPolynomial.C (algebraMap ℝ ℂ (A (EuclideanSpace.basisFun (Fin d) ℝ j) i)) *
              MvPolynomial.C (algebraMap ℝ ℂ (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) *
              MvPolynomial.X k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        have hsum := Finset.sum_mul (Finset.univ : Finset (Fin d))
          (fun j : Fin d =>
            MvPolynomial.C (algebraMap ℝ ℂ (A (EuclideanSpace.basisFun (Fin d) ℝ j) i)) *
              MvPolynomial.C (algebraMap ℝ ℂ (B (EuclideanSpace.basisFun (Fin d) ℝ k) j)))
          (MvPolynomial.X k)
        simpa [mul_assoc] using hsum.symm
      _ = ∑ k : Fin d,
          MvPolynomial.C (algebraMap ℝ ℂ ((EuclideanSpace.basisFun (Fin d) ℝ k) i)) *
            MvPolynomial.X k := by
        apply Finset.sum_congr rfl
        intro k hk
        congr 1
        have hCsum : (∑ j : Fin d,
            MvPolynomial.C (σ := Fin d) (algebraMap ℝ ℂ
              ((A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                (B (EuclideanSpace.basisFun (Fin d) ℝ k) j)))) =
            MvPolynomial.C (σ := Fin d) (∑ j : Fin d, algebraMap ℝ ℂ
              ((A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) := by
          simpa using (map_sum (MvPolynomial.C : ℂ →+* MvPolynomial (Fin d) ℂ)
            (fun j : Fin d => algebraMap ℝ ℂ
              ((A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                (B (EuclideanSpace.basisFun (Fin d) ℝ k) j)))
            (Finset.univ : Finset (Fin d))).symm
        have hMap : (∑ j : Fin d, algebraMap ℝ ℂ
            ((A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
              (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) =
            algebraMap ℝ ℂ (∑ j : Fin d,
              (A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                (B (EuclideanSpace.basisFun (Fin d) ℝ k) j)) := by
          simpa using (map_sum (algebraMap ℝ ℂ)
            (fun j : Fin d => (A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
              (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))
            (Finset.univ : Finset (Fin d))).symm
        calc
          (∑ j : Fin d,
              MvPolynomial.C (σ := Fin d) (algebraMap ℝ ℂ (A (EuclideanSpace.basisFun (Fin d) ℝ j) i)) *
                MvPolynomial.C (σ := Fin d) (algebraMap ℝ ℂ (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) =
              ∑ j : Fin d, MvPolynomial.C (σ := Fin d) (algebraMap ℝ ℂ
                ((A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                  (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [map_mul]
          _ = MvPolynomial.C (σ := Fin d) (∑ j : Fin d, algebraMap ℝ ℂ
              ((A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) := hCsum
          _ = MvPolynomial.C (σ := Fin d) (algebraMap ℝ ℂ (∑ j : Fin d,
              (A (EuclideanSpace.basisFun (Fin d) ℝ j) i) *
                (B (EuclideanSpace.basisFun (Fin d) ℝ k) j))) :=
            congrArg (fun x : ℂ => MvPolynomial.C (σ := Fin d) x) hMap
          _ = MvPolynomial.C (σ := Fin d) (algebraMap ℝ ℂ
              ((EuclideanSpace.basisFun (Fin d) ℝ k) i)) := by
            exact congrArg (fun x : ℂ => MvPolynomial.C (σ := Fin d) x)
              (congrArg (algebraMap ℝ ℂ) (hcoeff A B hAB i k))
      _ = MvPolynomial.X i := by simp
  have hsubEval (L : RPoint d ≃ₗ[ℝ] RPoint d) (v : RPoint d) (i : Fin d) :
      MvPolynomial.aeval (cplx v) (sub L i) = cplx (L v) i := by
    have hreprL : L v = ∑ j : Fin d,
        v j • L (EuclideanSpace.basisFun (Fin d) ℝ j) := by
      calc
        L v = L (∑ j : Fin d, v j • EuclideanSpace.basisFun (Fin d) ℝ j) :=
          congrArg L (hrepr v)
        _ = ∑ j : Fin d, v j • L (EuclideanSpace.basisFun (Fin d) ℝ j) := by simp
    have hreal : ∑ j : Fin d,
        (L (EuclideanSpace.basisFun (Fin d) ℝ j) i) * v j = (L v) i := by
      have h := congrArg (fun x : RPoint d => x i) hreprL
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm
    change MvPolynomial.aeval (fun j => algebraMap ℝ ℂ (v j)) (sub L i) =
      algebraMap ℝ ℂ ((L v) i)
    calc
      MvPolynomial.aeval (fun j => algebraMap ℝ ℂ (v j)) (sub L i) =
          algebraMap ℝ ℂ (∑ j : Fin d,
            (L (EuclideanSpace.basisFun (Fin d) ℝ j) i) * v j) := by
        simp [sub, MvPolynomial.aeval_def, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, map_sum, map_mul]
      _ = algebraMap ℝ ℂ ((L v) i) := congrArg (algebraMap ℝ ℂ) hreal
  let pull (L : RPoint d ≃ₗ[ℝ] RPoint d) : H →ₗ[ℂ] H :=
    { toFun := fun f => ⟨MvPolynomial.aeval (sub L) (f : MvPolynomial (Fin d) ℂ), by
        have hf : (f : MvPolynomial (Fin d) ℂ).IsHomogeneous D := f.2
        have h := hf.aeval (sub L) (hsubHom L)
        simpa [H] using h
      ⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact map_add (MvPolynomial.aeval (sub L)) (f : MvPolynomial (Fin d) ℂ)
          (g : MvPolynomial (Fin d) ℂ)
      map_smul' := by
        intro c f
        apply Subtype.ext
        exact map_smul (MvPolynomial.aeval (sub L)) c (f : MvPolynomial (Fin d) ℂ) }
  let L := R.toLinearEquiv
  have hpullLeft : (pull L.symm).comp (pull L) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change MvPolynomial.aeval (sub L.symm)
      (MvPolynomial.aeval (sub L) (f : MvPolynomial (Fin d) ℂ)) = (f : MvPolynomial (Fin d) ℂ)
    rw [← AlgHom.comp_apply, hsubComp L L.symm (fun x => L.apply_symm_apply x)]
    rfl
  have hpullRight : (pull L).comp (pull L.symm) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change MvPolynomial.aeval (sub L)
      (MvPolynomial.aeval (sub L.symm) (f : MvPolynomial (Fin d) ℂ)) = (f : MvPolynomial (Fin d) ℂ)
    rw [← AlgHom.comp_apply, hsubComp L.symm L (fun x => L.symm_apply_apply x)]
    rfl
  let pullEquiv : H ≃ₗ[ℂ] H :=
    LinearEquiv.ofLinearMap (pull L) (pull L.symm) hpullRight hpullLeft
  have hEval (v : RPoint d) :
      homEval d D (cplx (R v)) = pullEquiv.dualMap (homEval d D (cplx v)) := by
    ext f
    change MvPolynomial.aeval (cplx (R v)) (f : MvPolynomial (Fin d) ℂ) =
      MvPolynomial.aeval (cplx v) (MvPolynomial.aeval (sub L) (f : MvPolynomial (Fin d) ℂ))
    calc
      MvPolynomial.aeval (cplx (R v)) (f : MvPolynomial (Fin d) ℂ) =
          MvPolynomial.aeval (fun i => MvPolynomial.aeval (cplx v) (sub L i))
            (f : MvPolynomial (Fin d) ℂ) := by
        have hvec : (fun i => MvPolynomial.aeval (cplx v) (sub L i)) = cplx (R v) := by
          funext i
          simpa [L] using hsubEval L v i
        exact (congrArg (fun w => MvPolynomial.aeval w (f : MvPolynomial (Fin d) ℂ)) hvec).symm
      _ = MvPolynomial.aeval (cplx v)
          (MvPolynomial.aeval (sub L) (f : MvPolynomial (Fin d) ℂ)) := by
        rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  let eT : T ≃ (T.image R) :=
    { toFun := fun q => ⟨R q, Finset.mem_image.mpr ⟨q, q.2, rfl⟩⟩
      invFun := fun q => ⟨R.symm q, by
        rcases Finset.mem_image.mp q.2 with ⟨x, hx, hq⟩
        have heq : R.symm (q : RPoint d) = x := by rw [← hq]; simp
        simpa [heq] using hx
      ⟩
      left_inv := by intro q; apply Subtype.ext; exact R.symm_apply_apply q
      right_inv := by intro q; apply Subtype.ext; exact R.apply_symm_apply q }
  have hfamily :
      (fun q : T.image R => homEval d D (cplx ((q : RPoint d) - R p))) ∘ eT =
        (fun q : T => pullEquiv.dualMap (homEval d D (cplx ((q : RPoint d) - p)))) := by
    funext q
    apply LinearMap.ext
    intro f
    simp only [Function.comp_apply]
    have hdiff : (R (q : RPoint d) - R p) = R ((q : RPoint d) - p) :=
      (map_sub R.toLinearMap (q : RPoint d) p).symm
    rw [show ((eT q : RPoint d) - R p) = R ((q : RPoint d) - p) by simpa [eT] using hdiff]
    simpa [L] using congrArg (fun g : Module.Dual ℂ H => g f) (hEval ((q : RPoint d) - p))
  change LinearIndependent ℂ
    (fun q : T.image R => homEval d D (cplx ((q : RPoint d) - R p)))
  change LinearIndependent ℂ
    (fun q : T => homEval d D (cplx ((q : RPoint d) - p))) at hT
  have hmapped : LinearIndependent ℂ
      (fun q : T => pullEquiv.dualMap (homEval d D (cplx ((q : RPoint d) - p)))) := by
    change LinearIndependent ℂ
      ((pullEquiv.dualMap).toLinearMap ∘ fun q : T => homEval d D (cplx ((q : RPoint d) - p)))
    exact hT.map' (pullEquiv.dualMap).toLinearMap
      (LinearMap.ker_eq_bot.mpr (LinearEquiv.injective (pullEquiv.dualMap)))
  exact (linearIndependent_equiv' eT hfamily).mp hmapped
end
namespace Reduction
variable {d : ℕ}
set_option maxHeartbeats 1000000 in
theorem exists_selection_starRank (hd : 3 ≤ d) (hIH : IH d) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ,
      ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
        ∃ G : Finset (RPoint d × RPoint d), IsSymmSelection P G ∧
          c₀ * (P.card : ℝ) ^ 2 ≤ G.card ∧
          ∀ p : RPoint d, ∀ T ⊆ star G p,
            c₁ * T.card ≤ starRank (testDegree d P.card) p T := by
  classical
  obtain ⟨c₀, C, hc₀, hC, ε₀, hε₀, N₀, hselect⟩ := exists_selection_directionCaps hd hIH
  obtain ⟨c, hc, henv⟩ := TrackA.poly_envelope_projective_lower d
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hden : 0 < C * (2 : ℝ) ^ d := by positivity
  let c₁ : ℝ := (c : ℝ) / (C * (2 : ℝ) ^ d)
  refine ⟨c₀, c₁, hc₀, div_pos hcR hden, ε₀, hε₀, max N₀ 2, ?_⟩
  intro P hN hMP
  obtain ⟨G, hG, hGcard, hcap⟩ := hselect P ((Nat.le_max_left _ _).trans hN) hMP
  refine ⟨G, hG, hGcard, ?_⟩
  intro p T hT
  have hP : 2 ≤ P.card := (Nat.le_max_right _ _).trans hN
  let A := Ascale d P.card
  let D := testDegree d P.card
  have hA : 1 ≤ A := (global_parameter_scale hd P.card hP).1
  obtain ⟨hD, hAD⟩ := global_rank_degree_scale A hA
  change 1 ≤ D at hD
  change A ≤ 2 * (D : ℝ) at hAD
  have hp : p ∉ T := by
    intro hpT
    have hpp : (p, p) ∈ G := mem_pair_of_mem_star (hT hpT)
    exact (Finset.mem_offDiag.mp (hG.1 hpp)).2.2 rfl
  obtain ⟨V, hpoints, hkernel, hcomponents⟩ :=
    Bridges.projective_envelope d (starDirections p T) D
  obtain ⟨F, hF, hlocus⟩ := Request.homogeneous_envelope_carriers d hd D
    (Bridges.homogeneousEquations (starDirections p T) D)
    (fun f hf => hf.1) V hpoints
  have hdefined : ProjectiveFamily.ComponentsDefinedInDegree F D := by
    refine ⟨Bridges.homogeneousEquations (starDirections p T) D, ?_, ?_⟩
    · intro f hf
      exact ⟨D, le_rfl, hf.1⟩
    · intro Y hY
      exact hcomponents Y (hF Y hY).2.1
  have hinside : starDirections p T ⊆ V.points := by
    intro z hz
    rw [hpoints]
    intro f hf
    exact hf.2 z.rep ⟨z.rep_nonzero, by simpa only [Projectivization.mk_rep] using hz⟩
  have hcover := star_family_covers_partners p T hp V F hinside hlocus
  have hcount : ∀ Y ∈ F,
      ((T.filter fun q => DirMem Y p q).card : ℝ) ≤ C * (Y.degree : ℝ) * A ^ Y.dimension := by
    intro Y hY
    have hsub : T.filter (fun q => DirMem Y p q) ⊆ (star G p).filter (fun q => DirMem Y p q) := by
      intro q hq
      obtain ⟨hqT, hqY⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hT hqT, hqY⟩
    have hcard : ((T.filter fun q => DirMem Y p q).card : ℝ) ≤
        ((star G p).filter fun q => DirMem Y p q).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hcap p Y (hF Y hY).1)
  have hweight := star_rank_weighted_count p T F C A hC hA hcover hcount
  have hcompare := star_rank_weighted_compare F A hA D hD hAD
    (fun Y hY => ⟨(hF Y hY).1, (hF Y hY).2.2⟩)
  have hrank : starRank D p T = ProjectiveFamily.hilbert F D := by
    change starRank D p T = (ProjectiveFamily.locus F).hilbert D
    rw [hlocus]
    exact Bridges.starRank_eq_hilbert p T hp V (star_envelope_physical_kernel p T hp D V hkernel)
  have henvR : (c : ℝ) * (TrackA.projectiveWeightedDegree F D : ℝ) ≤ (starRank D p T : ℝ) := by
    have h : (c : ℝ) * (TrackA.projectiveWeightedDegree F D : ℝ) ≤
        (ProjectiveFamily.hilbert F D : ℝ) := by
      exact_mod_cast henv F D hD hdefined
    rwa [← hrank] at h
  have htotal : (c : ℝ) * (T.card : ℝ) ≤ (C * (2 : ℝ) ^ d) * (starRank D p T : ℝ) := by
    calc
      (c : ℝ) * (T.card : ℝ) ≤
          (c : ℝ) * (C * ∑ Y ∈ F, (Y.degree : ℝ) * A ^ Y.dimension) :=
            mul_le_mul_of_nonneg_left hweight hcR.le
      _ ≤ (c : ℝ) * (C * ((2 : ℝ) ^ d * (TrackA.projectiveWeightedDegree F D : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcompare hC.le) hcR.le
      _ = (C * (2 : ℝ) ^ d) * ((c : ℝ) * (TrackA.projectiveWeightedDegree F D : ℝ)) := by ring
      _ ≤ (C * (2 : ℝ) ^ d) * (starRank D p T : ℝ) :=
            mul_le_mul_of_nonneg_left henvR hden.le
  change ((c : ℝ) / (C * (2 : ℝ) ^ d)) * (T.card : ℝ) ≤ (starRank D p T : ℝ)
  calc
    ((c : ℝ) / (C * (2 : ℝ) ^ d)) * (T.card : ℝ) =
        ((c : ℝ) * (T.card : ℝ)) / (C * (2 : ℝ) ^ d) := by ring
    _ ≤ (starRank D p T : ℝ) := (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using htotal)
theorem exists_selection_independentStars (hd : 3 ≤ d) (hIH : IH d) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ,
      ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
        ∃ S : Finset (RPoint d × RPoint d), IsSymmSelection P S ∧
          c * (P.card : ℝ) ^ 2 ≤ S.card ∧
          ∀ p : RPoint d, IndependentStar (testDegree d P.card) p (star S p) := by
  classical
  obtain ⟨c₀, c₁, hc₀, hc₁, ε₀, hε₀, N₀, hstarRank⟩ :=
    exists_selection_starRank hd hIH
  have hratio : 0 < c₁ / (c₁ + 2) := by positivity
  refine ⟨c₀ * (c₁ / (c₁ + 2)), mul_pos hc₀ hratio, ε₀, hε₀, N₀, ?_⟩
  intro P hN hM
  obtain ⟨G, hG, hGcard, hGstarRank⟩ := hstarRank P hN hM
  let vec : RPoint d → RPoint d →
      Module.Dual ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ (testDegree d P.card)) :=
    fun p q => homEval d (testDegree d P.card) (cplx (q - p))
  have hrank : ∀ p : RPoint d,
      ∀ T ⊆ (G.filter fun e => e.1 = p).image Prod.snd,
        c₁ * T.card ≤ Module.finrank ℂ (Submodule.span ℂ ((vec p) '' (T : Set (RPoint d)))) := by
    intro p T hT
    have h := hGstarRank p T (by simpa [star] using hT)
    have hRange : Set.range (fun q : T =>
        homEval d (testDegree d P.card) (cplx ((q : RPoint d) - p))) =
        (fun q : RPoint d => homEval d (testDegree d P.card) (cplx (q - p))) ''
          (T : Set (RPoint d)) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, q.2, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
    rw [starRank, hRange] at h
    simpa [vec] using h
  obtain ⟨S, hSG, hSsymm, hScard, hSindep⟩ :=
    exists_independent_selection G hG.2 vec c₁ hc₁ hrank
  have hSselection : IsSymmSelection P S := ⟨hSG.trans hG.1, hSsymm⟩
  have hSsize : c₀ * (c₁ / (c₁ + 2)) * (P.card : ℝ) ^ 2 ≤ S.card := by
    calc
      c₀ * (c₁ / (c₁ + 2)) * (P.card : ℝ) ^ 2 =
          (c₁ / (c₁ + 2)) * (c₀ * (P.card : ℝ) ^ 2) := by ring
      _ ≤ (c₁ / (c₁ + 2)) * G.card :=
        mul_le_mul_of_nonneg_left hGcard (le_of_lt hratio)
      _ ≤ S.card := hScard
  refine ⟨S, hSselection, ?_, ?_⟩
  · simpa [mul_assoc] using hSsize
  · intro p
    simpa [IndependentStar, star, vec] using hSindep p
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.Graph
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
def EdAdj (SP SQ : Finset (RPoint d × RPoint d)) (x y : RPoint d × RPoint d) : Prop :=
  (x.1, y.1) ∈ SP ∧ (x.2, y.2) ∈ SQ ∧ dist x.1 y.1 = dist x.2 y.2
set_option maxHeartbeats 5000000 in
theorem exists_linearIsometryEquiv_add_ne_zero (hd : 2 ≤ d) (X : Finset (RPoint d × RPoint d))
    (hX : ∀ e ∈ X, e.1 ≠ 0) :
    ∃ R : RPoint d ≃ₗᵢ[ℝ] RPoint d, ∀ e ∈ X, R e.1 + e.2 ≠ 0 := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (RPoint d) := by infer_instance
  let ι := {e : RPoint d × RPoint d // e ∈ X}
  let bad : Option (ι × Bool) → Submodule ℝ (RPoint d) := fun i =>
    match i with
    | none => ⊥
    | some (e, true) => LinearMap.ker (innerSL ℝ (e : RPoint d × RPoint d).1).toLinearMap
    | some (e, false) => ℝ ∙ ((e : RPoint d × RPoint d).1 - (e : RPoint d × RPoint d).2)
  have hspan_ne_top (v : RPoint d) : (ℝ ∙ v) ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ (ℝ ∙ v) = d := by
      calc
        Module.finrank ℝ (ℝ ∙ v) = Module.finrank ℝ (⊤ : Submodule ℝ (RPoint d)) := by rw [htop]
        _ = d := by simp [RPoint]
    by_cases hv : v = 0
    · rw [hv] at hdim
      rw [show Module.finrank ℝ (ℝ ∙ (0 : RPoint d)) = 0 by simp] at hdim
      omega
    · rw [finrank_span_singleton hv] at hdim
      omega
  have hker_ne_top (v : RPoint d) (hv : v ≠ 0) :
      LinearMap.ker (innerSL ℝ v).toLinearMap ≠ ⊤ := by
    intro htop
    have hmem : v ∈ LinearMap.ker (innerSL ℝ v).toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    have hzero := LinearMap.mem_ker.mp hmem
    have hinner : inner ℝ v v = 0 := by simpa using hzero
    exact (ne_of_gt (real_inner_self_pos.mpr hv)) hinner
  have hbad : ∀ i, bad i ≠ ⊤ := by
    intro i
    cases i with
    | none => exact bot_ne_top
    | some j =>
      rcases j with ⟨e, b⟩
      cases b with
      | false => exact hspan_ne_top (e.val.1 - e.val.2)
      | true => exact hker_ne_top e.val.1 (hX e.val e.property)
  obtain ⟨n, hn⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  let K : Submodule ℝ (RPoint d) := ℝ ∙ n
  let R : RPoint d ≃ₗᵢ[ℝ] RPoint d := K.reflection
  refine ⟨R, ?_⟩
  intro e he
  have hnker : n ∉ LinearMap.ker (innerSL ℝ e.1).toLinearMap := by
    have h := hn (some ((⟨e, he⟩ : ι), true))
    simpa [bad] using h
  have hinner : inner ℝ e.1 n ≠ 0 := by
    intro hzero
    apply hnker
    apply LinearMap.mem_ker.mpr
    simpa using hzero
  have hnspan : n ∉ ℝ ∙ (e.1 - e.2) := by
    have h := hn (some ((⟨e, he⟩ : ι), false))
    simpa [bad] using h
  intro hzero
  have hR : R e.1 = -e.2 := by
    exact (eq_neg_iff_add_eq_zero).2 hzero
  by_cases hxy : e.1 = e.2
  · have hproj : K.starProjection e.1 = 0 := by
      have hR' := hR
      change K.reflection e.1 = -e.2 at hR'
      rw [Submodule.reflection_apply] at hR'
      have hRreal : (2 : ℝ) • K.starProjection e.1 - e.1 = -e.2 := by
        have hcast : (2 : ℝ) • K.starProjection e.1 =
            (2 : ℕ) • K.starProjection e.1 := Nat.cast_smul_eq_nsmul ℝ 2 _
        rw [hcast]
        exact hR'
      have hsmul : (2 : ℝ) • K.starProjection e.1 = 0 := by
        calc
          (2 : ℝ) • K.starProjection e.1 =
              (2 : ℝ) • K.starProjection e.1 - e.1 + e.1 := by abel
          _ = -e.2 + e.1 := by rw [hRreal]
          _ = 0 := by rw [hxy]; abel
      rcases smul_eq_zero.mp hsmul with htwo | hproj
      · norm_num at htwo
      · exact hproj
    have horth : e.1 ∈ Kᗮ := (K.starProjection_apply_eq_zero_iff).mp hproj
    have hinnerzero : inner ℝ e.1 n = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp horth
    exact hinner hinnerzero
  · have hdiff : e.1 - e.2 ∈ K := by
      have hR' := hR
      change K.reflection e.1 = -e.2 at hR'
      rw [Submodule.reflection_apply] at hR'
      have hRreal : (2 : ℝ) • K.starProjection e.1 - e.1 = -e.2 := by
        have hcast : (2 : ℝ) • K.starProjection e.1 =
            (2 : ℕ) • K.starProjection e.1 := Nat.cast_smul_eq_nsmul ℝ 2 _
        rw [hcast]
        exact hR'
      have hEq : e.1 - e.2 = (2 : ℝ) • K.starProjection e.1 := by
        have hproj : (2 : ℝ) • K.starProjection e.1 = -e.2 + e.1 :=
          (sub_eq_iff_eq_add).mp hRreal
        rw [hproj]
        abel
      rw [hEq]
      exact Submodule.smul_mem _ _ (K.starProjection_apply_mem e.1)
    rcases Submodule.mem_span_singleton.mp hdiff with ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hxy
      have hs : e.1 - e.2 = 0 := by rw [← ha, ha0, zero_smul]
      exact sub_eq_zero.mp hs
    have hnmem : n ∈ ℝ ∙ (e.1 - e.2) := by
      rw [Submodule.mem_span_singleton]
      refine ⟨a⁻¹, ?_⟩
      calc
        a⁻¹ • (e.1 - e.2) = a⁻¹ • (a • n) := by rw [ha]
        _ = n := by simp [ha0]
    exact hnspan hnmem
set_option maxHeartbeats 5000000 in
open Classical in
theorem card_edAdj_ge (P : Finset (RPoint d)) (S : Finset (RPoint d × RPoint d))
    (hS : IsSymmSelection P S) (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) :
    (S.card : ℝ) ^ 2 / Mcount P ≤
      (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
        EdAdj S (S.image (Prod.map R R)) xy.1 xy.2).card := by
  classical
  let D := S.image fun e : RPoint d × RPoint d => dist e.1 e.2
  let fiber := fun r : ℝ => S.filter fun e => dist e.1 e.2 = r
  let T := (S.product S).filter fun ee : (RPoint d × RPoint d) × (RPoint d × RPoint d) =>
    dist ee.1.1 ee.1.2 = dist ee.2.1 ee.2.2
  let f : ((RPoint d × RPoint d) × (RPoint d × RPoint d)) →
      ((RPoint d × RPoint d) × (RPoint d × RPoint d)) := fun ee =>
    ((ee.1.1, R ee.2.1), (ee.1.2, R ee.2.2))
  have hf : Function.Injective f := by
    intro a b hab
    have h₁ : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) hab
    have h₂ : R a.2.1 = R b.2.1 := congrArg (fun x => x.1.2) hab
    have h₃ : a.1.2 = b.1.2 := congrArg (fun x => x.2.1) hab
    have h₄ : R a.2.2 = R b.2.2 := congrArg (fun x => x.2.2) hab
    have he₁ : a.1 = b.1 := Prod.ext h₁ h₃
    have he₂ : a.2 = b.2 := Prod.ext (R.injective h₂) (R.injective h₄)
    exact Prod.ext he₁ he₂
  have hsub : T.image f ⊆
      ((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
        EdAdj S (S.image (Prod.map R R)) xy.1 xy.2 := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨ee, hee, rfl⟩
    rcases Finset.mem_filter.mp hee with ⟨hee, hd⟩
    rcases Finset.mem_product.mp hee with ⟨he₁, he₂⟩
    have he11 := (Finset.mem_offDiag.mp (hS.1 he₁)).1
    have he12 := (Finset.mem_offDiag.mp (hS.1 he₁)).2.1
    have he21 := (Finset.mem_offDiag.mp (hS.1 he₂)).1
    have he22 := (Finset.mem_offDiag.mp (hS.1 he₂)).2.1
    apply Finset.mem_filter.mpr
    change (f ee ∈ (P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)) ∧
      EdAdj S (S.image (Prod.map R R)) (f ee).1 (f ee).2
    simp only [Finset.mem_product, EdAdj, f]
    exact And.intro
      (And.intro (And.intro he11 (Finset.mem_image.mpr ⟨ee.2.1, he21, rfl⟩))
        (And.intro he12 (Finset.mem_image.mpr ⟨ee.2.2, he22, rfl⟩)))
      (And.intro he₁ (And.intro
        (Finset.mem_image.mpr ⟨ee.2, he₂, by ext <;> rfl⟩)
        (by simpa only [R.dist_map] using hd)))
  have hsum : ∑ r ∈ D, (fiber r).card = S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    apply Finset.filter_eq_self.mpr
    intro e he
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hT : T.card = ∑ r ∈ D, (fiber r).card ^ 2 := by
    have hfib (r : ℝ) :
        T.filter (fun ee => dist ee.1.1 ee.1.2 = r) = (fiber r).product (fiber r) := by
      ext ee
      simp only [T, fiber, Finset.mem_filter, Finset.mem_product]
      aesop
    have hcover : T.filter (fun ee => dist ee.1.1 ee.1.2 ∈ D) = T := by
      apply Finset.filter_eq_self.mpr
      intro ee hee
      apply Finset.mem_image.mpr
      exact ⟨ee.1, (Finset.mem_product.mp (Finset.mem_filter.mp hee).1).1, rfl⟩
    have hs := Finset.sum_card_fiberwise_eq_card_filter T D
      (fun ee => dist ee.1.1 ee.1.2)
    rw [hcover] at hs
    rw [← hs]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hfib r]
    simp [pow_two]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℕ))
    (fun r => (fiber r).card)
  have hNat : S.card ^ 2 ≤ D.card * T.card := by
    simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, hsum, ← hT] using hCS
  have hDset : D ⊆ distanceSet P := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨e, he, rfl⟩
    have heP := hS.1 he
    exact Finset.mem_image.mpr ⟨e, heP, rfl⟩
  have hD : D.card ≤ distinctDistances P := by
    simpa [distinctDistances] using Finset.card_le_card hDset
  have hReal : (S.card : ℝ) ^ 2 ≤ Mcount P * (T.card : ℝ) := by
    have hn : S.card ^ 2 ≤ distinctDistances P * T.card := le_trans hNat
      (Nat.mul_le_mul_right T.card hD)
    have hn' : (S.card : ℝ) ^ 2 ≤ (distinctDistances P : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hn
    dsimp [Mcount]
    nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
  have hTcard : (T.card : ℝ) ≤
      (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
        EdAdj S (S.image (Prod.map R R)) xy.1 xy.2).card := by
    have hn : T.card ≤
        (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
          EdAdj S (S.image (Prod.map R R)) xy.1 xy.2).card := by
      rw [← Finset.card_image_of_injective T hf]
      exact Finset.card_le_card hsub
    exact_mod_cast hn
  have hM : 0 < Mcount P := by unfold Mcount; positivity
  apply (div_le_iff₀ hM).mpr
  calc
    (S.card : ℝ) ^ 2 ≤ Mcount P * (T.card : ℝ) := hReal
    _ ≤ Mcount P * (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
        EdAdj S (S.image (Prod.map R R)) xy.1 xy.2).card :=
      mul_le_mul_of_nonneg_left hTcard hM.le
    _ = (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
        EdAdj S (S.image (Prod.map R R)) xy.1 xy.2).card * Mcount P := by ring
set_option maxHeartbeats 5000000 in
open Classical in
private theorem edge_card_le_erase_add_two_degree {V : Type*} (U : Finset V)
    (adj : V → V → Prop) (hsymm : ∀ v w, adj v w → adj w v) {v : V} (hv : v ∈ U) :
    (((U ×ˢ U).filter fun e => adj e.1 e.2).card : ℕ) ≤
      (((U.erase v ×ˢ U.erase v).filter fun e => adj e.1 e.2).card : ℕ) +
        2 * (U.filter fun w => adj v w).card := by
  classical
  let edges := fun T : Finset V => (T ×ˢ T).filter fun e => adj e.1 e.2
  let out := U.filter fun w => adj v w
  let left := (edges U).filter fun e => e.1 = v
  let right := (edges U).filter fun e => e.2 = v
  have hleft : left = out.image fun w => (v, w) := by
    ext e
    rcases e with ⟨x, y⟩
    simp only [left, edges, out, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxv⟩
      subst x
      exact ⟨y, ⟨hy, hxy⟩, rfl, rfl⟩
    · rintro ⟨w, ⟨hw, hvw⟩, hvx, hwy⟩
      subst x
      subst y
      exact ⟨⟨⟨hv, hw⟩, hvw⟩, rfl⟩
  have hright : right = out.image fun w => (w, v) := by
    ext e
    rcases e with ⟨x, y⟩
    simp only [right, edges, out, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxv⟩, hyv⟩
      subst y
      exact ⟨x, ⟨hx, hsymm x v hxv⟩, rfl, rfl⟩
    · rintro ⟨w, ⟨hw, hvw⟩, hwx, hvy⟩
      subst x
      subst y
      exact ⟨⟨⟨hw, hv⟩, hsymm v w hvw⟩, rfl⟩
  have hleftCard : left.card = out.card := by
    rw [hleft, Finset.card_image_of_injective]
    intro a b h
    exact congrArg Prod.snd h
  have hrightCard : right.card = out.card := by
    rw [hright, Finset.card_image_of_injective]
    intro a b h
    exact congrArg Prod.fst h
  have hcover : edges U ⊆ edges (U.erase v) ∪ (left ∪ right) := by
    intro e he
    rcases e with ⟨x, y⟩
    rcases Finset.mem_filter.mp he with ⟨heprod, hxy⟩
    rcases Finset.mem_product.mp heprod with ⟨hx, hy⟩
    by_cases hxv : x = v
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, hxv⟩
    by_cases hyv : y = v
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, hyv⟩
    · apply Finset.mem_union.mpr
      apply Or.inl
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, Finset.mem_erase.mpr ⟨hyv, hy⟩⟩, hxy⟩
  calc
    (edges U).card ≤ (edges (U.erase v) ∪ (left ∪ right)).card := Finset.card_le_card hcover
    _ ≤ (edges (U.erase v)).card + (left ∪ right).card := Finset.card_union_le _ _
    _ ≤ (edges (U.erase v)).card + (left.card + right.card) := by
      exact Nat.add_le_add_left (Finset.card_union_le left right) _
    _ = (edges (U.erase v)).card + 2 * out.card := by rw [hleftCard, hrightCard]; omega
set_option maxHeartbeats 5000000 in
open Classical in
theorem exists_minDegree_core {V : Type*} (W : Finset V) (adj : V → V → Prop)
    (hsymm : ∀ v w, adj v w → adj w v)
    (hE : 0 < ((W ×ˢ W).filter fun vw => adj vw.1 vw.2).card) :
    ∃ W' ⊆ W, W'.Nonempty ∧ ∀ v ∈ W',
      (((W ×ˢ W).filter fun vw => adj vw.1 vw.2).card : ℝ) / (2 * W.card) ≤
        ((W'.filter fun w => adj v w).card : ℝ) := by
  classical
  let edgeCount := fun U : Finset V => ((U ×ˢ U).filter fun e => adj e.1 e.2).card
  let threshold : ℝ := (edgeCount W : ℝ) / (2 * (W.card : ℝ))
  let score := fun U : Finset V => (edgeCount U : ℝ) - 2 * threshold * (U.card : ℝ)
  have hWnon : W.Nonempty := by
    have hEdges : ((W ×ˢ W).filter fun e => adj e.1 e.2).Nonempty := Finset.card_pos.mp hE
    rcases hEdges with ⟨e, he⟩
    exact ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩
  have hWcard : 0 < W.card := hWnon.card_pos
  have hden : (2 * (W.card : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  have hscoreW : score W = 0 := by
    dsimp [score, threshold]
    field_simp
    <;> ring
  have hscoreEmpty : score (∅ : Finset V) = 0 := by simp [score, edgeCount]
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image W.powerset score
    (Finset.powerset_nonempty W)
  have hUsub : U ⊆ W := Finset.mem_powerset.mp hUmem
  have hscoreU : 0 ≤ score U := by
    have h := hUmax W (Finset.mem_powerset_self W)
    rw [hscoreW] at h
    exact h
  have hstep {T : Finset V} {x : V} (hx : x ∈ T)
      (hdeg : ((T.filter fun y => adj x y).card : ℝ) < threshold) :
      score T < score (T.erase x) := by
    have hed := edge_card_le_erase_add_two_degree T adj hsymm hx
    have hed' : (edgeCount T : ℝ) ≤
        (edgeCount (T.erase x) : ℝ) + 2 * ((T.filter fun y => adj x y).card : ℝ) := by
      exact_mod_cast hed
    have hed'' : (edgeCount T : ℝ) <
        (edgeCount (T.erase x) : ℝ) + 2 * threshold := by
      nlinarith
    have hcard : (T.card : ℝ) = ((T.erase x).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hx).symm
    dsimp [score]
    rw [hcard]
    nlinarith
  by_cases hUempty : U = ∅
  · refine ⟨W, Finset.Subset.rfl, hWnon, ?_⟩
    intro v hv
    by_contra hdeg
    have hlow : ((W.filter fun w => adj v w).card : ℝ) < threshold := lt_of_not_ge hdeg
    have hstrict := hstep hv hlow
    have hdelmax := hUmax (W.erase v) (Finset.mem_powerset.mpr (Finset.erase_subset _ _))
    rw [hUempty, hscoreEmpty] at hdelmax
    rw [hscoreW] at hstrict
    linarith
  · have hUnon : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUempty
    refine ⟨U, hUsub, hUnon, ?_⟩
    intro v hv
    by_contra hdeg
    have hlow : ((U.filter fun w => adj v w).card : ℝ) < threshold := lt_of_not_ge hdeg
    have hstrict := hstep hv hlow
    have hdelmax := hUmax (U.erase v)
      (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hUsub))
    linarith
private theorem edAdj_symm (P : Finset (RPoint d)) (S : Finset (RPoint d × RPoint d))
    (hS : IsSymmSelection P S) (R : RPoint d ≃ₗᵢ[ℝ] RPoint d)
    {x y : RPoint d × RPoint d}
    (hxy : EdAdj S (S.image (Prod.map R R)) x y) :
    EdAdj S (S.image (Prod.map R R)) y x := by
  rcases hxy with ⟨h₁, h₂, hdist⟩
  have hdist' : dist y.1 x.1 = dist y.2 x.2 := by
    calc
      dist y.1 x.1 = dist x.1 y.1 := dist_comm _ _
      _ = dist x.2 y.2 := hdist
      _ = dist y.2 x.2 := dist_comm _ _
  refine ⟨hS.2 _ h₁, ?_, hdist'⟩
  rcases Finset.mem_image.mp h₂ with ⟨e, he, hxy'⟩
  apply Finset.mem_image.mpr
  refine ⟨e.swap, hS.2 e he, ?_⟩
  simpa [Prod.map] using congrArg Prod.swap hxy'
set_option maxHeartbeats 5000000 in
open Classical in
private theorem exists_retained_core_degree (P : Finset (RPoint d))
    (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) (adj : (RPoint d × RPoint d) → (RPoint d × RPoint d) → Prop)
    (hsymm : ∀ x y, adj x y → adj y x) (c : ℝ) (hc : 0 < c) (hN2 : 0 < P.card)
    (hE : (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P ≤
      (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter
        (fun xy : (RPoint d × RPoint d) × (RPoint d × RPoint d) => adj xy.1 xy.2)).card) :
    ∃ W ⊆ P ×ˢ P.image R, W.Nonempty ∧
      ∀ x ∈ W, (c ^ 2 / 4) * (P.card : ℝ) ^ 2 / Mcount P ≤
        ((W.filter fun y => adj x y).card : ℝ) := by
  classical
  let V := P ×ˢ P.image R
  let E := (V ×ˢ V).filter fun xy => adj xy.1 xy.2
  have hM : 0 < Mcount P := by
    unfold Mcount
    positivity
  have hN : 0 < (P.card : ℝ) := by exact_mod_cast hN2
  have hVcard : (V.card : ℝ) = (P.card : ℝ) ^ 2 := by
    simp [V, Finset.card_product, Finset.card_image_of_injective _ R.injective]
    <;> ring
  have hEposR : 0 < (E.card : ℝ) := by
    have hbase : 0 < (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P := by positivity
    have hle : (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P ≤ (E.card : ℝ) := by
      simpa [V, E] using hE
    exact lt_of_lt_of_le hbase hle
  have hEpos : 0 < E.card := by exact_mod_cast hEposR
  obtain ⟨W, hWsub, hWnon, hdegree⟩ :=
    exists_minDegree_core V adj hsymm hEpos
  refine ⟨W, ?_, hWnon, ?_⟩
  · simpa [V] using hWsub
  · intro x hx
    have hden : 0 < 2 * (V.card : ℝ) := by rw [hVcard]; positivity
    have hdiv := div_le_div_of_nonneg_right hE (le_of_lt hden)
    have hcalc : ((c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P) /
        (2 * (V.card : ℝ)) = (c ^ 2 / 4) * (P.card : ℝ) ^ 2 / Mcount P := by
      rw [hVcard]
      field_simp [hM.ne', hN.ne']
      <;> ring
    have hdegree' := hdegree x hx
    change ((E.card : ℝ) / (2 * (V.card : ℝ))) ≤
      ((W.filter fun y => adj x y).card : ℝ) at hdegree'
    rw [← hcalc]
    exact le_trans hdiv hdegree'
set_option maxHeartbeats 5000000 in
private theorem exists_good_graph_rotation (hd : 2 ≤ d)
    (P : Finset (RPoint d)) (S : Finset (RPoint d × RPoint d))
    (hS : IsSymmSelection P S) :
    ∃ R : RPoint d ≃ₗᵢ[ℝ] RPoint d, ∀ x y,
      EdAdj S (S.image (Prod.map R R)) x y →
        (y.1 - x.1) + (y.2 - x.2) ≠ 0 := by
  classical
  let X := (S ×ˢ S).image fun z : (RPoint d × RPoint d) × (RPoint d × RPoint d) =>
    (z.2.2 - z.2.1, z.1.2 - z.1.1)
  have hX : ∀ e ∈ X, e.1 ≠ 0 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
    have hz₂ : z.2 ∈ S := (Finset.mem_product.mp hz).2
    have hne := (Finset.mem_offDiag.mp (hS.1 hz₂)).2.2
    intro hzero
    apply hne
    exact (sub_eq_zero.mp hzero).symm
  obtain ⟨R, hrotate⟩ := exists_linearIsometryEquiv_add_ne_zero hd X hX
  refine ⟨R, ?_⟩
  intro x y hadj
  rcases hadj with ⟨hxy, hxyR, _⟩
  rcases Finset.mem_image.mp hxyR with ⟨q, hq, hqxy⟩
  have hXin : (q.2 - q.1, y.1 - x.1) ∈ X := by
    apply Finset.mem_image.mpr
    refine ⟨((x.1, y.1), q), Finset.mem_product.mpr ⟨hxy, hq⟩, ?_⟩
    rfl
  have hrotate' := hrotate (q.2 - q.1, y.1 - x.1) hXin
  have hx : x.2 = R q.1 := by simpa using (congrArg Prod.fst hqxy).symm
  have hy : y.2 = R q.2 := by simpa using (congrArg Prod.snd hqxy).symm
  have hdiff : y.2 - x.2 = R (q.2 - q.1) := by
    rw [hy, hx, map_sub]
  intro hzero
  apply hrotate'
  rw [← hdiff]
  simpa [add_comm] using hzero
set_option maxHeartbeats 5000000 in
open Classical in
private theorem good_graph_edge_count_lower (P : Finset (RPoint d))
    (S : Finset (RPoint d × RPoint d)) (c : ℝ) (hc : 0 < c)
    (hS : IsSymmSelection P S) (hSc : c * (P.card : ℝ) ^ 2 ≤ S.card)
    (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) :
    c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P ≤
      (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter
        (fun xy : (RPoint d × RPoint d) × (RPoint d × RPoint d) =>
          EdAdj S (S.image (Prod.map R R)) xy.1 xy.2)).card := by
  have hM : 0 < Mcount P := by
    unfold Mcount
    positivity
  have hN : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hS0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hlow0 : 0 ≤ c * (P.card : ℝ) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hSsq : (c * (P.card : ℝ) ^ 2) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((S.card : ℝ) - c * (P.card : ℝ) ^ 2)]
  have hdiv : c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P ≤
      (S.card : ℝ) ^ 2 / Mcount P := by
    convert div_le_div_of_nonneg_right hSsq (le_of_lt hM) using 1 <;> ring
  exact hdiv.trans (card_edAdj_ge P S hS R)
set_option maxHeartbeats 5000000 in
open Classical in
theorem exists_retained_graph (hd : 3 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ c₃ C₀ ε₁ : ℝ, 0 < c₃ ∧ 0 < C₀ ∧ 0 < ε₁ ∧
      ∀ (P : Finset (RPoint d)) (S : Finset (RPoint d × RPoint d)), IsSymmSelection P S →
        2 ≤ P.card → c * (P.card : ℝ) ^ 2 ≤ S.card → Mcount P ≤ ε₁ * Ascale d P.card →
        ∃ (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) (W : Finset (RPoint d × RPoint d))
          (adj : RPoint d × RPoint d → RPoint d × RPoint d → Prop),
          W ⊆ P ×ˢ P.image R ∧ W.Nonempty ∧
          (∀ x y, adj x y →
            EdAdj S (S.image (Prod.map R R)) x y ∧ (y.1 - x.1) + (y.2 - x.2) ≠ 0) ∧
          (∀ x ∈ W, c₃ * (P.card : ℝ) ^ 2 / Mcount P ≤ ((W.filter fun y => adj x y).card : ℝ)) ∧
          (∀ x ∈ W, ∀ T : RPoint d ≃ₗᵢ[ℝ] RPoint d,
            ((W.filter fun y => adj x y ∧ y.2 - x.2 = T (y.1 - x.1)).card : ℝ) ≤
              C₀ * Ascale d P.card ^ (d - 2)) := by
  classical
  by_cases hd3 : d = 3
  · subst d
    obtain ⟨Crich, Krich, hCrich, hKrich, hRich⟩ := Request.richMotions
    let ε₁ : ℝ := min 1 (c ^ 2 / (2 * Krich))
    refine ⟨c ^ 2 / 4, Crich, ε₁, by positivity, hCrich, by positivity, ?_⟩
    intro P S hS hN2 hSc hMsmall
    have hNpos : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
    have hNone : 1 ≤ (P.card : ℝ) := by exact_mod_cast (show 1 ≤ P.card by omega)
    have hAone : 1 ≤ Ascale 3 P.card := by
      unfold Ascale
      exact Real.one_le_rpow hNone (by norm_num)
    have hApos : 0 < Ascale 3 P.card := lt_of_lt_of_le zero_lt_one hAone
    have hMpos : 0 < Mcount P := by
      unfold Mcount
      positivity
    have hεone : ε₁ ≤ 1 := min_le_left _ _
    have hεK : ε₁ ≤ c ^ 2 / (2 * Krich) := min_le_right _ _
    have hMleA : Mcount P ≤ Ascale 3 P.card := by
      calc
        Mcount P ≤ ε₁ * Ascale 3 P.card := hMsmall
        _ ≤ 1 * Ascale 3 P.card :=
          mul_le_mul_of_nonneg_right hεone hApos.le
        _ = Ascale 3 P.card := one_mul _
    obtain ⟨R, hrotate⟩ := exists_good_graph_rotation (by omega) P S hS
    have hEbase := good_graph_edge_count_lower P S c hc hS hSc R
    let V := P ×ˢ P.image R
    let E₀ := (V ×ˢ V).filter fun xy => EdAdj S (S.image (Prod.map R R)) xy.1 xy.2
    have hE₀ : c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P ≤ (E₀.card : ℝ) := by
      simpa [E₀, V] using hEbase
    obtain ⟨G, hRichCover, hRichSum⟩ := hRich P R (by omega) hMleA
    let matchPts := fun g : RPoint 3 ≃ᵃⁱ[ℝ] RPoint 3 =>
      P.filter fun p => g p ∈ P.image R
    let matchVerts := fun g : RPoint 3 ≃ᵃⁱ[ℝ] RPoint 3 =>
      (matchPts g).image fun p => (p, g p)
    let removed := G.biUnion fun g => matchVerts g ×ˢ matchVerts g
    let adj : (RPoint 3 × RPoint 3) → (RPoint 3 × RPoint 3) → Prop := fun x y =>
      EdAdj S (S.image (Prod.map R R)) x y ∧ (x, y) ∉ removed
    let E := E₀.filter fun e => e ∉ removed
    let adj : (RPoint 3 × RPoint 3) → (RPoint 3 × RPoint 3) → Prop := fun x y =>
      (x, y) ∈ E
    have hmatchVertsCard (g : RPoint 3 ≃ᵃⁱ[ℝ] RPoint 3) :
        (matchVerts g).card = (matchPts g).card := by
      dsimp [matchVerts]
      rw [Finset.card_image_of_injective]
      intro p q hpq
      exact congrArg Prod.fst hpq
    have hremovedNat : removed.card ≤ ∑ g ∈ G, (matchPts g).card ^ 2 := by
      calc
        removed.card ≤ ∑ g ∈ G, (matchVerts g ×ˢ matchVerts g).card :=
          Finset.card_biUnion_le
        _ = ∑ g ∈ G, (matchPts g).card ^ 2 := by
          apply Finset.sum_congr rfl
          intro g hg
          rw [Finset.card_product, hmatchVertsCard, pow_two]
    have hremoved : (removed.card : ℝ) ≤
        ∑ g ∈ G, ((matchPts g).card : ℝ) ^ 2 := by
      exact_mod_cast hremovedNat
    have hremovedBound : (removed.card : ℝ) ≤
        Krich * (P.card : ℝ) ^ 4 / Ascale 3 P.card := hremoved.trans hRichSum
    have hKm : Krich * Mcount P ≤ (c ^ 2 / 2) * Ascale 3 P.card := by
      calc
        Krich * Mcount P ≤ Krich * (ε₁ * Ascale 3 P.card) :=
          mul_le_mul_of_nonneg_left hMsmall hKrich.le
        _ = (Krich * ε₁) * Ascale 3 P.card := by ring
        _ ≤ (c ^ 2 / 2) * Ascale 3 P.card := by
          apply mul_le_mul_of_nonneg_right ?_ hApos.le
          calc
            Krich * ε₁ ≤ Krich * (c ^ 2 / (2 * Krich)) :=
              mul_le_mul_of_nonneg_left hεK hKrich.le
            _ = c ^ 2 / 2 := by field_simp [hKrich.ne']
    have hKdiv : Krich / Ascale 3 P.card ≤ (c ^ 2 / 2) / Mcount P := by
      apply (div_le_div_iff₀ hApos hMpos).2
      simpa [mul_comm, mul_left_comm, mul_assoc] using hKm
    have hremovedSmall : (removed.card : ℝ) ≤
        (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P := by
      calc
        (removed.card : ℝ) ≤ Krich * (P.card : ℝ) ^ 4 / Ascale 3 P.card := hremovedBound
        _ = (Krich / Ascale 3 P.card) * (P.card : ℝ) ^ 4 := by ring
        _ ≤ ((c ^ 2 / 2) / Mcount P) * (P.card : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hKdiv (by positivity)
        _ = (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P := by ring
    have hcover : E₀ ⊆ E ∪ removed := by
      intro e he
      by_cases hbad : e ∈ removed
      · exact Finset.mem_union.mpr (Or.inr hbad)
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_filter.mpr
        exact ⟨he, hbad⟩
    have hE₀cover : (E₀.card : ℝ) ≤ (E.card : ℝ) + (removed.card : ℝ) := by
      have hnat : E₀.card ≤ E.card + removed.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hE : (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P ≤ (E.card : ℝ) := by
      have hfull : c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P =
          2 * ((c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P) := by ring
      have hbaseHalf : 2 * ((c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P) ≤
          (E₀.card : ℝ) := by rw [← hfull]; exact hE₀
      linarith
    have hadjSymm : ∀ x y, adj x y → adj y x := by
      intro x y hxy
      change (x, y) ∈ E at hxy
      rcases Finset.mem_filter.mp hxy with ⟨hxy₀, hnot⟩
      rcases Finset.mem_filter.mp hxy₀ with ⟨hprod, hEdj⟩
      have hprod' : (y, x) ∈ V ×ˢ V := by
        rcases Finset.mem_product.mp hprod with ⟨hxV, hyV⟩
        exact Finset.mem_product.mpr ⟨hyV, hxV⟩
      have hEdj' := edAdj_symm P S hS R hEdj
      have hxy₀' : (y, x) ∈ E₀ := Finset.mem_filter.mpr ⟨hprod', hEdj'⟩
      have hnot' : (y, x) ∉ removed := by
        intro hrev
        rcases Finset.mem_biUnion.mp hrev with ⟨g, hg, hpair⟩
        rcases Finset.mem_product.mp hpair with ⟨hy, hx⟩
        apply hnot
        change (x, y) ∈ G.biUnion (fun g => matchVerts g ×ˢ matchVerts g)
        exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_product.mpr ⟨hx, hy⟩⟩
      exact Finset.mem_filter.mpr ⟨hxy₀', hnot'⟩
    have hEposR : 0 < (E.card : ℝ) := by
      have hbase : 0 < (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P := by positivity
      exact lt_of_lt_of_le hbase hE
    have hEpos : 0 < E.card := by exact_mod_cast hEposR
    have hEhelper : (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P ≤
        (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
          adj xy.1 xy.2).card := by
      have hEq : (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy =>
          adj xy.1 xy.2) = E := by
        ext e
        constructor
        · intro he
          exact (Finset.mem_filter.mp he).2
        · intro he
          have he₀ := (Finset.mem_filter.mp he).1
          have hprodV := (Finset.mem_filter.mp he₀).1
          have hprod : e ∈ (P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R) := by
            simpa [V] using hprodV
          exact Finset.mem_filter.mpr ⟨hprod, he⟩
      rw [hEq]
      exact hE
    obtain ⟨W, hWsub, hWnon, hdegree⟩ :=
      exists_retained_core_degree P R adj hadjSymm c hc (by omega) hEhelper
    refine ⟨R, W, adj, hWsub, hWnon, ?_, ?_, ?_⟩
    · intro x y hxy
      change (x, y) ∈ E at hxy
      rcases Finset.mem_filter.mp hxy with ⟨hxy₀, _⟩
      rcases Finset.mem_filter.mp hxy₀ with ⟨_, hEdj⟩
      exact ⟨hEdj, hrotate x y hEdj⟩
    · intro x hx
      change (c ^ 2 / 4) * (P.card : ℝ) ^ 2 / Mcount P ≤
        ((W.filter fun y => adj x y).card : ℝ)
      exact hdegree x hx
    · intro x hx T
      let L := W.filter fun y => adj x y ∧ y.2 - x.2 = T (y.1 - x.1)
      let b := x.2 - T x.1
      let g : RPoint 3 ≃ᵃⁱ[ℝ] RPoint 3 :=
        AffineIsometryEquiv.mk' (fun z => T z + b) T b (by intro z; simp; abel)
      have hgx : g x.1 = x.2 := by
        dsimp [g, b]
        simp
      have hgy (y : RPoint 3 × RPoint 3) (hy : y ∈ L) : g y.1 = y.2 := by
        have hrel := (Finset.mem_filter.mp hy).2.2
        dsimp [g, b]
        calc
          T y.1 + (x.2 - T x.1) = T (y.1 - x.1) + x.2 := by rw [map_sub]; abel
          _ = (y.2 - x.2) + x.2 := by rw [hrel]
          _ = y.2 := by abel
      have hcard : L.card ≤ (matchPts g).card := by
        let f : {y : RPoint 3 × RPoint 3 // y ∈ L} → {p : RPoint 3 // p ∈ matchPts g} :=
          fun y => ⟨y.1.1, by
            have hyW := (Finset.mem_filter.mp y.2).1
            have hyV := hWsub hyW
            rcases Finset.mem_product.mp hyV with ⟨hyP, hyQ⟩
            apply Finset.mem_filter.mpr
            exact ⟨hyP, by rw [hgy y.1 y.2]; exact hyQ⟩⟩
        have hf : Function.Injective f := by
          intro y z heq
          apply Subtype.ext
          have hfst : y.1.1 = z.1.1 := congrArg Subtype.val heq
          apply Prod.ext hfst
          calc
            y.1.2 = g y.1.1 := (hgy y.1 y.2).symm
            _ = g z.1.1 := by rw [hfst]
            _ = z.1.2 := hgy z.1 z.2
        have hcard' := Fintype.card_le_of_injective f hf
        simpa [f] using hcard'
      have hcardR : (L.card : ℝ) ≤ (matchPts g).card := by exact_mod_cast hcard
      by_cases hlarge : Crich * Ascale 3 P.card ≤ (matchPts g).card
      · have hgG : g ∈ G := hRichCover g hlarge
        have hLempty : L = ∅ := by
          by_contra hne
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hyAdj := (Finset.mem_filter.mp hy).2.1
          change (x, y) ∈ E at hyAdj
          have hyNotRemoved := (Finset.mem_filter.mp hyAdj).2
          have hxV := hWsub hx
          rcases Finset.mem_product.mp hxV with ⟨hxP, hxQ⟩
          have hxMatch : x.1 ∈ matchPts g := by
            apply Finset.mem_filter.mpr
            exact ⟨hxP, by rw [hgx]; exact hxQ⟩
          have hyW := (Finset.mem_filter.mp hy).1
          have hyV := hWsub hyW
          rcases Finset.mem_product.mp hyV with ⟨hyP, hyQ⟩
          have hyMatch : y.1 ∈ matchPts g := by
            apply Finset.mem_filter.mpr
            exact ⟨hyP, by rw [hgy y hy]; exact hyQ⟩
          have hxVert : x ∈ matchVerts g := by
            apply Finset.mem_image.mpr
            refine ⟨x.1, hxMatch, ?_⟩
            exact Prod.ext rfl hgx
          have hyVert : y ∈ matchVerts g := by
            apply Finset.mem_image.mpr
            refine ⟨y.1, hyMatch, ?_⟩
            exact Prod.ext rfl (hgy y hy)
          have hremovedxy : (x, y) ∈ removed := by
            change (x, y) ∈ G.biUnion (fun g => matchVerts g ×ˢ matchVerts g)
            exact Finset.mem_biUnion.mpr ⟨g, hgG, Finset.mem_product.mpr ⟨hxVert, hyVert⟩⟩
          exact hyNotRemoved hremovedxy
        have hLcard : L.card = 0 := by rw [hLempty]; simp
        have hcap : (L.card : ℝ) ≤ Crich * Ascale 3 P.card ^ (3 - 2) := by
          simpa [hLcard] using (le_of_lt (mul_pos hCrich hApos))
        simpa [L] using hcap
      · have hsmall : (matchPts g).card < Crich * Ascale 3 P.card := lt_of_not_ge hlarge
        have hcap : (L.card : ℝ) ≤ Crich * Ascale 3 P.card :=
          hcardR.trans hsmall.le
        simpa [L] using hcap
  · have hd4 : 4 ≤ d := by omega
    refine ⟨c ^ 2 / 4, 1, 1, by positivity, by norm_num, by norm_num, ?_⟩
    intro P S hS hN2 hSc _hMsmall
    have hNpos : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
    have hNone : 1 ≤ (P.card : ℝ) := by exact_mod_cast (show 1 ≤ P.card by omega)
    obtain ⟨R, hrotate⟩ := exists_good_graph_rotation (by omega) P S hS
    let adj : (RPoint d × RPoint d) → (RPoint d × RPoint d) → Prop :=
      EdAdj S (S.image (Prod.map R R))
    have hadjSymm : ∀ x y, adj x y → adj y x := by
      intro x y hxy
      exact edAdj_symm P S hS R hxy
    have hEbase := good_graph_edge_count_lower P S c hc hS hSc R
    have hMposBase : 0 < Mcount P := by unfold Mcount; positivity
    have hEhalf : (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P ≤
        (((P ×ˢ P.image R) ×ˢ (P ×ˢ P.image R)).filter fun xy => adj xy.1 xy.2).card := by
      have hle : (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P ≤
          c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P := by
        calc
          (c ^ 2 / 2) * (P.card : ℝ) ^ 4 / Mcount P =
              (c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P) / 2 := by ring
          _ ≤ c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P := by
            apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
            nlinarith [show 0 ≤ c ^ 2 * (P.card : ℝ) ^ 4 / Mcount P by positivity]
      exact hle.trans hEbase
    obtain ⟨W, hWsub, hWnon, hdegree⟩ :=
      exists_retained_core_degree P R adj hadjSymm c hc (by omega) hEhalf
    have hNleA : (P.card : ℝ) ≤ Ascale d P.card ^ (d - 2) := by
      have hExponent : (1 : ℝ) ≤ ((2 : ℝ) / (d : ℝ)) * ((d - 2 : ℕ) : ℝ) := by
        have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        have hdpos : 0 < (d : ℝ) := by positivity
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hdpos).2
        have hsub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ d)]
          norm_num
        rw [hsub]
        nlinarith
      have hpow : Ascale d P.card ^ (d - 2) =
          (P.card : ℝ) ^ (((2 : ℝ) / (d : ℝ)) * ((d - 2 : ℕ) : ℝ)) := by
        unfold Ascale
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg P.card)]
      calc
        (P.card : ℝ) = (P.card : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (P.card : ℝ) ^ (((2 : ℝ) / (d : ℝ)) * ((d - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hNone hExponent
        _ = Ascale d P.card ^ (d - 2) := hpow.symm
    refine ⟨R, W, adj, hWsub, hWnon, ?_, ?_, ?_⟩
    · intro x y hxy
      exact ⟨hxy, hrotate x y hxy⟩
    · intro x hx
      exact hdegree x hx
    · intro x hx T
      let L := W.filter fun y => adj x y ∧ y.2 - x.2 = T (y.1 - x.1)
      have hcard : L.card ≤ P.card := by
        let f : {y : RPoint d × RPoint d // y ∈ L} → {p : RPoint d // p ∈ P} :=
          fun y => ⟨y.1.1, by
            have hyW := (Finset.mem_filter.mp y.2).1
            exact (Finset.mem_product.mp (hWsub hyW)).1⟩
        have hf : Function.Injective f := by
          intro y z heq
          apply Subtype.ext
          have hfst : y.1.1 = z.1.1 := congrArg Subtype.val heq
          apply Prod.ext hfst
          have hyrel := (Finset.mem_filter.mp y.2).2.2
          have hzrel := (Finset.mem_filter.mp z.2).2.2
          rw [hfst] at hyrel
          calc
            y.1.2 = (y.1.2 - x.2) + x.2 := by abel
            _ = (z.1.2 - x.2) + x.2 := by rw [hyrel, hzrel]
            _ = z.1.2 := by abel
        have hcard' := Fintype.card_le_of_injective f hf
        simpa [f] using hcard'
      have hcardR : (L.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard
      simpa [L] using hcardR.trans hNleA
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.Concentration
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
theorem global_rank_lower (hd : 3 ≤ d) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ P Q : Finset (RPoint d), 2 ≤ P.card → Q.card = P.card →
      Mcount P ≤ Ascale d P.card → Mcount Q ≤ Ascale d P.card →
      ∀ W ⊆ P ×ˢ Q,
        c₄ * W.card * Ascale d P.card ^ Nat.choose d 2 ≤
          (restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) (testDegree d P.card) : ℝ) := by
  classical
  let n := Fintype.card (SkewIdx (d + 1))
  let s₀ := Nat.choose d 2
  obtain ⟨C, hC, hconc⟩ := global_concentration hd
  obtain ⟨c, hc, henv⟩ := TrackA.poly_envelope_lower n
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hden : 0 < C * (2 : ℝ) ^ n := by positivity
  let c₄ : ℝ := (c : ℝ) / (C * (2 : ℝ) ^ n)
  refine ⟨c₄, div_pos hcR hden, ?_⟩
  intro P Q hP hQ hMP hMQ W hW
  let A := Ascale d P.card
  let D := testDegree d P.card
  have hA : 1 ≤ A := (global_parameter_scale hd P.card hP).1
  obtain ⟨hD, hAD⟩ := global_rank_degree_scale A hA
  change 1 ≤ D at hD
  change A ≤ 2 * (D : ℝ) at hAD
  obtain ⟨F, hF, hdefined, hlocus, hcover⟩ :=
    Request.pair_flat_envelope_carriers d W D
  have hdim : ∀ V ∈ F, V.IsIrreducible ∧ V.dimension ≤ n := by
    intro V hV
    exact ⟨hF V hV, Bridges.affine_dimension_le V⟩
  have hn : n = s₀ + d := by
    dsimp [n, s₀]
    rw [card_skewIdx]
    simpa [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ d 1)
  have hcomponent : ∀ V ∈ F, s₀ ≤ V.dimension →
      ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) ≤
        C * (V.degree : ℝ) * A ^ (V.dimension - s₀) := by
    intro V hV hs
    have hvdim := (hdim V hV).2
    have hh : V.dimension - s₀ ≤ d := by omega
    have hsplit : s₀ + (V.dimension - s₀) = V.dimension := Nat.add_sub_of_le hs
    exact hconc P Q hP hQ hMP hMQ W hW (V.dimension - s₀) hh V (hF V hV) hsplit.symm
  have hcount := global_rank_weighted_count W F C A hC hA hF hcover hcomponent
  have hcompare := global_rank_weighted_compare F A hA D hD hAD hdim
  have hrank := global_rank_envelope_hilbert W D F hlocus
  have henvR : (c : ℝ) * (TrackA.affineWeightedDegree F D : ℝ) ≤
      (restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) D : ℝ) := by
    have h : (c : ℝ) * (TrackA.affineWeightedDegree F D : ℝ) ≤
        (AffineFamily.hilbert F D : ℝ) := by
      exact_mod_cast henv F D hD hdefined
    rwa [hrank] at h
  have htotal : (c : ℝ) * ((W.card : ℝ) * A ^ s₀) ≤
      (C * (2 : ℝ) ^ n) * (restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) D : ℝ) := by
    calc
      (c : ℝ) * ((W.card : ℝ) * A ^ s₀) ≤
          (c : ℝ) * (C * ∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension) :=
            mul_le_mul_of_nonneg_left hcount hcR.le
      _ ≤ (c : ℝ) * (C * ((2 : ℝ) ^ n * (TrackA.affineWeightedDegree F D : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcompare hC.le) hcR.le
      _ = (C * (2 : ℝ) ^ n) * ((c : ℝ) * (TrackA.affineWeightedDegree F D : ℝ)) := by ring
      _ ≤ (C * (2 : ℝ) ^ n) * (restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) D : ℝ) :=
            mul_le_mul_of_nonneg_left henvR hden.le
  change ((c : ℝ) / (C * (2 : ℝ) ^ n)) * (W.card : ℝ) * A ^ s₀ ≤
    (restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) D : ℝ)
  calc
    ((c : ℝ) / (C * (2 : ℝ) ^ n)) * (W.card : ℝ) * A ^ s₀ =
        ((c : ℝ) * ((W.card : ℝ) * A ^ s₀)) / (C * (2 : ℝ) ^ n) := by ring
    _ ≤ (restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) D : ℝ) :=
        (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using htotal)
theorem exists_linearIsometryEquiv_of_inner_eq {ι : Type*} (u w : ι → RPoint d)
    (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (w i) (w j)) :
    ∃ T : RPoint d ≃ₗᵢ[ℝ] RPoint d, ∀ i, T (u i) = w i := by
  classical
  let U : (ι →₀ ℝ) →ₗ[ℝ] RPoint d := Finsupp.linearCombination ℝ u
  let W : (ι →₀ ℝ) →ₗ[ℝ] RPoint d := Finsupp.linearCombination ℝ w
  have hcombo (a b : ι →₀ ℝ) :
      inner ℝ (U a) (U b) = inner ℝ (W a) (W b) := by
    change inner ℝ (a.sum fun i c => c • u i) (b.sum fun i c => c • u i) =
      inner ℝ (a.sum fun i c => c • w i) (b.sum fun i c => c • w i)
    simp_rw [Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right, h]
  have hker : LinearMap.ker U = LinearMap.ker W := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro ha
      have hzero : inner ℝ (W a) (W a) = 0 := by
        rw [← hcombo a a, ha]
        simp
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp hzero
    · intro ha
      have hzero : inner ℝ (U a) (U a) = 0 := by
        rw [hcombo a a, ha]
        simp
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp hzero
  let e : LinearMap.range U ≃ₗ[ℝ] LinearMap.range W :=
    U.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq (LinearMap.ker U) (LinearMap.ker W) hker).trans
        W.quotKerEquivRange)
  have heApply (a : ι →₀ ℝ) :
      e ⟨U a, LinearMap.mem_range_self U a⟩ =
        ⟨W a, LinearMap.mem_range_self W a⟩ := by
    calc
      e ⟨U a, LinearMap.mem_range_self U a⟩ =
          W.quotKerEquivRange ((LinearMap.ker W).mkQ a) := by simp [e]
      _ = ⟨W a, LinearMap.mem_range_self W a⟩ := by
        apply Subtype.ext
        exact LinearMap.quotKerEquivRange_apply_mk W a
  have heinner : ∀ x y : LinearMap.range U, inner ℝ (e x) (e y) = inner ℝ x y := by
    intro x y
    rcases x with ⟨x, ⟨a, rfl⟩⟩
    rcases y with ⟨y, ⟨b, rfl⟩⟩
    have hA := congrArg Subtype.val (heApply a)
    have hB := congrArg Subtype.val (heApply b)
    simpa [hA, hB] using (hcombo a b).symm
  let eIso := e.isometryOfInner heinner
  let L : (LinearMap.range U) →ₗᵢ[ℝ] RPoint d :=
    (LinearMap.range W).subtypeₗᵢ.comp eIso.toLinearIsometry
  let T : RPoint d →ₗᵢ[ℝ] RPoint d := LinearIsometry.extend L
  have hTsurj : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := T.toLinearMap) T.injective
  have hTmap (i : ι) : T (u i) = w i := by
    let x : LinearMap.range U :=
      ⟨u i, ⟨Finsupp.single i 1, by simp [U]⟩⟩
    have hx : e x = ⟨w i, ⟨Finsupp.single i 1, by simp [W]⟩⟩ := by
      apply Subtype.ext
      have h := congrArg Subtype.val (heApply (Finsupp.single i (1 : ℝ)))
      simpa [x, U, W] using h
    calc
      T (u i) = T (x : RPoint d) := rfl
      _ = L x := LinearIsometry.extend_apply L x
      _ = w i := by
        change (eIso x : RPoint d) = w i
        exact congrArg Subtype.val hx
  refine ⟨LinearIsometryEquiv.ofSurjective T hTsurj, ?_⟩
  intro i
  simpa using hTmap i
open Classical in
theorem local_concentration (hd : 3 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∀ D : ℕ, (D : ℝ) ≤ A →
      ∀ (p q : RPoint d) (TP TQ : Finset (RPoint d)),
        IndependentStar D p TP → IndependentStar D q TQ →
      ∀ Nb : Finset (RPoint d × RPoint d),
        (∀ y ∈ Nb, y.1 ∈ TP ∧ y.2 ∈ TQ ∧ dist p y.1 = dist q y.2 ∧
          (y.1 - p) + (y.2 - q) ≠ 0) →
        (∀ T : RPoint d ≃ₗᵢ[ℝ] RPoint d,
          ((Nb.filter fun y => y.2 - q = T (y.1 - p)).card : ℝ) ≤ C₀ * A ^ (d - 2)) →
      ∀ g : MvPolynomial (SkewIdx d) ℂ, g ≠ 0 → g.totalDegree ≤ D →
        ((Nb.filter fun y => ∀ z ∈ evalFlat (cplx ((y.1 - p) + (y.2 - q)))
            (cplx ((y.1 - p) - (y.2 - q))), MvPolynomial.eval z g = 0).card : ℝ) ≤
          C * A ^ (d - 1) := by
  classical
  set C₀' : ℝ := max C₀ 2 with hC₀'def
  have hC₀'1 : 1 ≤ C₀' := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨Cc, hCc, hconc⟩ := Request.uniformConcentration d hd C₀' hC₀'1
  refine ⟨Cc, hCc, ?_⟩
  intro A hA D hDA p q TP TQ hTP hTQ Nb hNb hiso g hg0 hgdeg
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hnorm : ∀ y ∈ Nb, ‖y.1 - p‖ = ‖y.2 - q‖ := by
    intro y hy
    have h := (hNb y hy).2.2.1
    rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev p, norm_sub_rev q] at h
  have hu0 : ∀ y ∈ Nb, y.1 - p ≠ 0 := by
    intro y hy hu
    have hw : y.2 - q = 0 := by
      have := hnorm y hy
      rw [hu, norm_zero] at this
      exact norm_eq_zero.mp this.symm
    exact (hNb y hy).2.2.2 (by rw [hu, hw, add_zero])
  set lam : RPoint d × RPoint d → (Fin d → ℂ) × (Fin d → ℂ) :=
    fun y => (cplx ((y.1 - p) + (y.2 - q)), cplx ((y.1 - p) - (y.2 - q))) with hlamdef
  have hlam_inj : Function.Injective lam := by
    intro y y' h
    have h1 := cplx_injective (congrArg Prod.fst h)
    have h2 := cplx_injective (congrArg Prod.snd h)
    have hu : y.1 - p = y'.1 - p := by
      have e : (2 : ℝ) • (y.1 - p) = (2 : ℝ) • (y'.1 - p) := by
        rw [two_smul, two_smul]
        calc (y.1 - p) + (y.1 - p) = ((y.1 - p) + (y.2 - q)) + ((y.1 - p) - (y.2 - q)) := by abel
          _ = ((y'.1 - p) + (y'.2 - q)) + ((y'.1 - p) - (y'.2 - q)) := by rw [h1, h2]
          _ = (y'.1 - p) + (y'.1 - p) := by abel
      exact smul_right_injective _ two_ne_zero e
    have hw : y.2 - q = y'.2 - q := by
      have e : (2 : ℝ) • (y.2 - q) = (2 : ℝ) • (y'.2 - q) := by
        rw [two_smul, two_smul]
        calc (y.2 - q) + (y.2 - q) = ((y.1 - p) + (y.2 - q)) - ((y.1 - p) - (y.2 - q)) := by abel
          _ = ((y'.1 - p) + (y'.2 - q)) - ((y'.1 - p) - (y'.2 - q)) := by rw [h1, h2]
          _ = (y'.2 - q) + (y'.2 - q) := by abel
      exact smul_right_injective _ two_ne_zero e
    exact Prod.ext (sub_left_injective hu) (sub_left_injective hw)
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  ·
    have hg' : g.totalDegree = 0 := by omega
    have hgC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg'
    have hc : g.coeff 0 ≠ 0 := by
      intro h; apply hg0; rw [hgC, h, map_zero]
    have hempty : (Nb.filter fun y => ∀ z ∈ evalFlat (cplx ((y.1 - p) + (y.2 - q)))
        (cplx ((y.1 - p) - (y.2 - q))), MvPolynomial.eval z g = 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y hy hall
      obtain ⟨z, hz⟩ := evalFlat_nonempty (y.1 - p) (y.2 - q) (hnorm y hy) (hNb y hy).2.2.2
      have := hall z hz
      rw [hgC, MvPolynomial.eval_C] at this
      exact hc this
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  set Λ := Nb.image lam with hΛdef
  set n := Fintype.card (SkewIdx d) with hndef
  set g' := MvPolynomial.rename (Fintype.equivFin (SkewIdx d)) g with hg'def
  have hg'0 : g' ≠ 0 := by
    intro h
    apply hg0
    apply MvPolynomial.rename_injective _ (Fintype.equivFin (SkewIdx d)).injective
    rw [← hg'def, h, map_zero]
  have hg'deg : g'.totalDegree ≤ D := (MvPolynomial.totalDegree_rename_le _ _).trans hgdeg
  obtain ⟨F, hF, hFdeg, hFaff⟩ := Request.hypersurfaceComponents n g' hg'0
  have hch : d.choose 2 = (d - 1).choose 2 + (d - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h := Nat.choose_succ_succ k 1
    rw [Nat.choose_one_right] at h
    rw [show (k + 1).choose 2 = k + k.choose 2 from h]
    ring
  have hn : n = d.choose 2 := card_skewIdx d
  have h1 : ∀ l ∈ Λ, l.1 ≠ 0 ∧ ∑ i, l.2 i * l.1 i = 0 := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨?_, ?_⟩
    · show cplx ((y.1 - p) + (y.2 - q)) ≠ 0
      rw [Ne, cplx_eq_zero_iff]
      exact (hNb y hy).2.2.2
    · show ∑ i, cplx ((y.1 - p) - (y.2 - q)) i * cplx ((y.1 - p) + (y.2 - q)) i = 0
      rw [sum_cplx_mul]
      have : inner ℝ ((y.1 - p) - (y.2 - q)) ((y.1 - p) + (y.2 - q)) =
          ‖y.1 - p‖ ^ 2 - ‖y.2 - q‖ ^ 2 := by
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm (y.1 - p) (y.2 - q)]
        ring
      rw [this, hnorm y hy]
      simp
  have h2 : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∀ c : ℂ, l' = c • l → l' = l := by
    intro l hl l' hl' c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hl'
    have e1 : cplx ((y'.1 - p) + (y'.2 - q)) = c • cplx ((y.1 - p) + (y.2 - q)) :=
      congrArg Prod.fst hc
    have e2 : cplx ((y'.1 - p) - (y'.2 - q)) = c • cplx ((y.1 - p) - (y.2 - q)) :=
      congrArg Prod.snd hc
    have hcoord : ∀ j, (((y'.1 - p) j : ℝ) : ℂ) = c * (((y.1 - p) j : ℝ) : ℂ) := by
      intro j
      have a1 := congrFun e1 j
      have a2 := congrFun e2 j
      simp only [cplx, PiLp.add_apply, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
      push_cast at a1 a2 ⊢
      linear_combination (a1 + a2) / 2
    obtain ⟨i, hi⟩ : ∃ i, (y.1 - p) i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hu0 y hy (by ext j; simp [hall j])
    set t : ℝ := (y'.1 - p) i / (y.1 - p) i with htdef
    have hct : c = (t : ℂ) := by
      have := hcoord i
      rw [htdef, Complex.ofReal_div, this, mul_div_assoc, div_self (by exact_mod_cast hi),
        mul_one]
    have hsmul : y'.1 - p = t • (y.1 - p) := by
      ext j
      have := hcoord j
      rw [hct] at this
      have h' : (((y'.1 - p) j : ℝ) : ℂ) = ((t * (y.1 - p) j : ℝ) : ℂ) := by
        rw [this]; push_cast; ring
      rw [PiLp.smul_apply, smul_eq_mul]
      exact_mod_cast h'
    have hy1 : y'.1 = y.1 := IndependentStar.eq_of_smul hTP (hNb y hy).1 (hNb y' hy').1 t hsmul
    have hc1 : c = 1 := by
      have := hcoord i
      rw [hy1] at this
      have hi' : (((y.1 - p) i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
      have h3 : (1 - c) * (((y.1 - p) i : ℝ) : ℂ) = 0 := by linear_combination this
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linear_combination -h4
      · exact absurd h4 hi'
    rw [hc, hc1, one_smul]
  have hevsub : ∀ (x : Fin d ⊕ Fin d → ℂ) (σ : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℂ)
      (s : MvPolynomial (Fin d) ℂ), MvPolynomial.eval x (MvPolynomial.aeval σ s) =
        MvPolynomial.aeval (fun i => MvPolynomial.eval x (σ i)) s := by
    intro x σ s
    induction s using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_X, ha]
  set σp : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℂ := fun i =>
    MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i))
    with hσpdef
  set σm : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℂ := fun i =>
    MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i))
    with hσmdef
  have hσp : ∀ i, (σp i).IsHomogeneous 1 := fun i =>
    ((MvPolynomial.isHomogeneous_X ℂ _).add (MvPolynomial.isHomogeneous_X ℂ _)).C_mul _
  have hσm : ∀ i, (σm i).IsHomogeneous 1 := fun i =>
    ((MvPolynomial.isHomogeneous_X ℂ _).sub (MvPolynomial.isHomogeneous_X ℂ _)).C_mul _
  have hevp : ∀ y' : RPoint d × RPoint d,
      (fun i => MvPolynomial.eval (Sum.elim (lam y').1 (lam y').2) (σp i)) = cplx (y'.1 - p) := by
    intro y'
    funext i
    simp only [hσpdef, hlamdef, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_add, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, cplx,
      PiLp.add_apply, PiLp.sub_apply]
    push_cast
    ring
  have hevm : ∀ y' : RPoint d × RPoint d,
      (fun i => MvPolynomial.eval (Sum.elim (lam y').1 (lam y').2) (σm i)) = cplx (y'.2 - q) := by
    intro y'
    funext i
    simp only [hσmdef, hlamdef, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, cplx,
      PiLp.add_apply, PiLp.sub_apply]
    push_cast
    ring
  have h3 : ∀ l ∈ Λ, ∃ (k : ℕ) (f : MvPolynomial (Fin d ⊕ Fin d) ℂ), 1 ≤ k ∧
      (k : ℝ) ≤ C₀' * A ∧ f.IsHomogeneous k ∧ MvPolynomial.eval (Sum.elim l.1 l.2) f ≠ 0 ∧
      ∀ l' ∈ Λ, l' ≠ l → MvPolynomial.eval (Sum.elim l'.1 l'.2) f = 0 := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨s, hs, hs1, hs0⟩ := IndependentStar.exists_separator hTP (hNb y hy).1
    obtain ⟨t, ht, ht1, ht0⟩ := IndependentStar.exists_separator hTQ (hNb y hy).2.1
    have hev : ∀ y' : RPoint d × RPoint d, MvPolynomial.eval (Sum.elim (lam y').1 (lam y').2)
        (MvPolynomial.aeval σp s * MvPolynomial.aeval σm t) =
          MvPolynomial.aeval (cplx (y'.1 - p)) s * MvPolynomial.aeval (cplx (y'.2 - q)) t := by
      intro y'
      rw [MvPolynomial.eval_mul, hevsub, hevsub, hevp, hevm]
    refine ⟨1 * D + 1 * D, MvPolynomial.aeval σp s * MvPolynomial.aeval σm t, by omega, ?_,
      (hs.aeval σp hσp).mul (ht.aeval σm hσm), ?_, ?_⟩
    · have h2C : (2 : ℝ) ≤ C₀' := le_max_right _ _
      push_cast
      nlinarith
    · rw [hev y, hs1, ht1]
      norm_num
    · intro l' hl' hne
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hl'
      rw [hev y']
      by_cases hy1 : y'.1 = y.1
      · have hy2 : y'.2 ≠ y.2 := fun hy2 => hne (by rw [Prod.ext hy1 hy2])
        rw [ht0 _ (hNb y' hy').2.1 hy2, mul_zero]
      · rw [hs0 _ (hNb y' hy').1 hy1, zero_mul]
  have h4 : ∀ L : Submodule ℂ ((Fin d → ℂ) × (Fin d → ℂ)), Module.finrank ℂ L = d →
      (∀ x ∈ L, ∀ x' ∈ L, ∑ i, (x.2 i * x'.1 i + x'.2 i * x.1 i) = 0) →
      ((Λ.filter (· ∈ L)).card : ℝ) ≤ C₀' * A ^ (d - 2) := by
    intro L _ hLiso
    set Y := Nb.filter fun y => lam y ∈ L with hYdef
    have hgram : ∀ y y' : Y, inner ℝ ((y : RPoint d × RPoint d).1 - p)
        ((y' : RPoint d × RPoint d).1 - p) =
          inner ℝ ((y : RPoint d × RPoint d).2 - q) ((y' : RPoint d × RPoint d).2 - q) := by
      intro y y'
      have hy := (Finset.mem_filter.mp y.2).2
      have hy' := (Finset.mem_filter.mp y'.2).2
      have hiso' := hLiso _ hy _ hy'
      have := (isotropy_sum_eq ((y : RPoint d × RPoint d).1 - p) ((y : RPoint d × RPoint d).2 - q)
        ((y' : RPoint d × RPoint d).1 - p) ((y' : RPoint d × RPoint d).2 - q)).symm.trans hiso'
      have h0 := Complex.ofReal_eq_zero.mp this
      linarith
    obtain ⟨T, hT⟩ := Reduction.exists_linearIsometryEquiv_of_inner_eq
      (fun y : Y => (y : RPoint d × RPoint d).1 - p) (fun y : Y => (y : RPoint d × RPoint d).2 - q)
      hgram
    have hYsub : Y ⊆ Nb.filter fun y => y.2 - q = T (y.1 - p) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (hT ⟨y, hy⟩).symm⟩
    have hΛY : Λ.filter (· ∈ L) ⊆ Y.image lam := by
      intro l hl
      obtain ⟨hlΛ, hlL⟩ := Finset.mem_filter.mp hl
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hlΛ
      exact Finset.mem_image_of_mem lam (Finset.mem_filter.mpr ⟨hy, hlL⟩)
    calc ((Λ.filter (· ∈ L)).card : ℝ) ≤ (Y.image lam).card := by
          exact_mod_cast Finset.card_le_card hΛY
      _ ≤ Y.card := by exact_mod_cast Finset.card_image_le
      _ ≤ (Nb.filter fun y => y.2 - q = T (y.1 - p)).card := by
          exact_mod_cast Finset.card_le_card hYsub
      _ ≤ C₀ * A ^ (d - 2) := hiso T
      _ ≤ C₀' * A ^ (d - 2) := by gcongr; exact le_max_left _ _
  have hcount : ∀ V ∈ F, ((Λ.filter fun l => skewToPoint '' evalFlat l.1 l.2 ⊆ V.points).card : ℝ)
      ≤ Cc * (V.degree : ℝ) * A ^ (d - 2) := by
    intro V hV
    obtain ⟨hVirr, hVdim, hVzero⟩ := hF V hV
    refine hconc A hA Λ h1 h2 h3 h4 V hVirr (d - 2) (by omega) (by omega) ?_
      (Or.inr ⟨g', hg'0, ?_, hVzero⟩)
    · omega
    · calc (g'.totalDegree : ℝ) ≤ D := by exact_mod_cast hg'deg
        _ ≤ A := hDA
        _ ≤ C₀' * A := le_mul_of_one_le_left hA0.le hC₀'1
  have hXsub : (Nb.filter fun y => ∀ z ∈ evalFlat (cplx ((y.1 - p) + (y.2 - q)))
      (cplx ((y.1 - p) - (y.2 - q))), MvPolynomial.eval z g = 0) ⊆
        F.biUnion fun V => Nb.filter fun y => skewToPoint '' evalFlat (lam y).1 (lam y).2 ⊆
          V.points := by
    intro y hy
    obtain ⟨hyN, hyz⟩ := Finset.mem_filter.mp hy
    have hne : (skewAffine (lam y).1 (lam y).2 : Set (Point n)).Nonempty := by
      rw [coe_skewAffine]
      exact (evalFlat_nonempty _ _ (hnorm y hyN) (hNb y hyN).2.2.2).image _
    obtain ⟨V, hV, hLV⟩ := hFaff (skewAffine (lam y).1 (lam y).2) hne (by
      intro x hx
      rw [← SetLike.mem_coe, coe_skewAffine] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rw [hg'def, eval_rename_skewToPoint]
      exact hyz z hz)
    rw [coe_skewAffine] at hLV
    exact Finset.mem_biUnion.mpr ⟨V, hV, Finset.mem_filter.mpr ⟨hyN, hLV⟩⟩
  have hsumdeg : (∑ V ∈ F, (V.degree : ℝ)) ≤ A :=
    hFdeg.trans ((by exact_mod_cast hg'deg : (g'.totalDegree : ℝ) ≤ D).trans hDA)
  calc ((Nb.filter fun y => ∀ z ∈ evalFlat (cplx ((y.1 - p) + (y.2 - q)))
        (cplx ((y.1 - p) - (y.2 - q))), MvPolynomial.eval z g = 0).card : ℝ)
      ≤ ((F.biUnion fun V => Nb.filter fun y =>
          skewToPoint '' evalFlat (lam y).1 (lam y).2 ⊆ V.points).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hXsub
    _ ≤ ∑ V ∈ F, ((Nb.filter fun y =>
          skewToPoint '' evalFlat (lam y).1 (lam y).2 ⊆ V.points).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ V ∈ F, Cc * (V.degree : ℝ) * A ^ (d - 2) := by
        apply Finset.sum_le_sum
        intro V hV
        refine le_trans ?_ (hcount V hV)
        have hmaps : Set.MapsTo lam
            (Nb.filter fun y => skewToPoint '' evalFlat (lam y).1 (lam y).2 ⊆ V.points)
            (Λ.filter fun l => skewToPoint '' evalFlat l.1 l.2 ⊆ V.points) := by
          intro y hy
          obtain ⟨hyN, hyV⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem lam hyN, hyV⟩
        exact_mod_cast Finset.card_le_card_of_injOn lam hmaps hlam_inj.injOn
    _ = Cc * A ^ (d - 2) * ∑ V ∈ F, (V.degree : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro V _
        ring
    _ ≤ Cc * A ^ (d - 2) * A := by gcongr
    _ = Cc * A ^ (d - 1) := by
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
open Classical in
theorem local_concentration_ambient (hd : 3 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∀ D : ℕ, (D : ℝ) ≤ A →
      ∀ (p q : RPoint d) (TP TQ : Finset (RPoint d)),
        IndependentStar D p TP → IndependentStar D q TQ →
      ∀ Nb : Finset (RPoint d × RPoint d),
        (∀ y ∈ Nb, y.1 ∈ TP ∧ y.2 ∈ TQ ∧ dist p y.1 = dist q y.2 ∧
          (y.1 - p) + (y.2 - q) ≠ 0) →
        (∀ T : RPoint d ≃ₗᵢ[ℝ] RPoint d,
          ((Nb.filter fun y => y.2 - q = T (y.1 - p)).card : ℝ) ≤ C₀ * A ^ (d - 2)) →
      ∀ f : MvPolynomial (SkewIdx (d + 1)) ℂ, f.totalDegree ≤ D →
        (∃ z ∈ pairFlat p q, MvPolynomial.eval z f ≠ 0) →
        ((Nb.filter fun y => ∀ z ∈ pairFlat p q ∩ pairFlat y.1 y.2,
            MvPolynomial.eval z f = 0).card : ℝ) ≤ C * A ^ (d - 1) := by
  obtain ⟨C, hC, hlocal⟩ := local_concentration hd C₀
  refine ⟨C, hC, ?_⟩
  intro A hA D hDA p q TP TQ hTP hTQ Nb hNb hIso f hf hfnz
  let g : MvPolynomial (SkewIdx d) ℂ := MvPolynomial.bind₁ (ambientVarLift p q) f
  have hgdegree : g.totalDegree ≤ D := by
    exact (totalDegree_bind₁_le_of_vars_le_one (ambientVarLift p q)
      (ambientVarLift_degree p q) f).trans hf
  have hgfnz : g ≠ 0 := by
    intro hgzero
    obtain ⟨z, hz, hzfnz⟩ := hfnz
    have hEval : MvPolynomial.eval (zBlock z) g = MvPolynomial.eval z f := by
      calc
        MvPolynomial.eval (zBlock z) g =
            MvPolynomial.eval (ambientSection p q (zBlock z)) f := by
              simpa [g] using ambientSection_eq_fun_eval p q (zBlock z) f
        _ = MvPolynomial.eval z f := by
              rw [ambientSection_eq_of_mem_pairFlat p q z hz]
    rw [hgzero] at hEval
    exact hzfnz hEval.symm
  have hlocalCount := hlocal A hA D hDA p q TP TQ hTP hTQ Nb hNb hIso g hgfnz hgdegree
  let ambientBad := Nb.filter fun y => ∀ z ∈ pairFlat p q ∩ pairFlat y.1 y.2,
    MvPolynomial.eval z f = 0
  let coordinateBad := Nb.filter fun y => ∀ Z ∈ evalFlat
      (cplx ((y.1 - p) + (y.2 - q))) (cplx ((y.1 - p) - (y.2 - q))),
        MvPolynomial.eval Z g = 0
  have hbadSub : ambientBad ⊆ coordinateBad := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyNb, hyvanish⟩
    apply Finset.mem_filter.mpr
    refine ⟨hyNb, ?_⟩
    intro Z hZ
    have hbase : ambientSection p q Z ∈ pairFlat p q :=
      ambientSection_mem_pairFlat p q Z
    have hother : ambientSection p q Z ∈ pairFlat y.1 y.2 := by
      apply (mem_pairFlat_inter_iff p q y.1 y.2 (ambientSection p q Z) hbase).2
      simpa only [zBlock_ambientSection] using hZ
    have hvanish := hyvanish (ambientSection p q Z) ⟨hbase, hother⟩
    calc
      MvPolynomial.eval Z g = MvPolynomial.eval (ambientSection p q Z) f := by
        simpa [g] using ambientSection_eq_fun_eval p q Z f
      _ = 0 := hvanish
  have hcard : (ambientBad.card : ℝ) ≤ coordinateBad.card := by
    exact_mod_cast Finset.card_le_card hbadSub
  exact hcard.trans hlocalCount
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.Top
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances
noncomputable section
theorem distinctDistances_image_linearIsometryEquiv {d : ℕ} (P : Finset (RPoint d))
    (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) :
    distinctDistances (P.image R) = distinctDistances P := by
  classical
  unfold distinctDistances distanceSet
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, hne⟩, rfl⟩
    exact ⟨a', b', ⟨ha', hb', fun h => hne (h ▸ rfl)⟩, (R.dist_map a' b').symm⟩
  · rintro ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩
    exact ⟨R a, R b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hne (R.injective h)⟩,
      R.dist_map a b⟩
theorem star_image_prodMap {d : ℕ} (S : Finset (RPoint d × RPoint d))
    (R : RPoint d ≃ₗᵢ[ℝ] RPoint d) (b : RPoint d) :
    star (S.image (Prod.map R R)) (R b) = (star S b).image R := by
  classical
  ext q
  constructor
  · intro hq
    simp only [star, Finset.mem_image, Finset.mem_filter] at hq ⊢
    obtain ⟨e, ⟨he, he1⟩, rfl⟩ := hq
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨e'.2, ⟨e', ⟨he', R.injective he1⟩, rfl⟩, rfl⟩
  · intro hq
    simp only [star, Finset.mem_image, Finset.mem_filter] at hq ⊢
    obtain ⟨c, ⟨e, ⟨he, he1⟩, rfl⟩, rfl⟩ := hq
    exact ⟨Prod.map R R e, ⟨⟨e, he, rfl⟩, by simp [he1]⟩, rfl⟩
theorem exists_sq_mul_exp_neg_lt {κ : ℝ} (hκ : 0 < κ) :
    ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n → (n : ℝ) ^ 2 * Real.exp (-(κ * n)) < 1 / 2 := by
  have ht : Tendsto (fun n : ℕ => (κ * n) ^ 2 * Real.exp (-(κ * n))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
  have hk2 : (0 : ℝ) < κ ^ 2 / 2 := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hk2))
  refine ⟨N₂, fun n hn => ?_⟩
  have h := hN₂ n hn
  have hκ2 : 0 < κ ^ 2 := by positivity
  rw [mul_pow] at h
  have h' : κ ^ 2 * ((n : ℝ) ^ 2 * Real.exp (-(κ * n))) < κ ^ 2 * (1 / 2) := by
    rw [← mul_assoc]; linarith
  exact lt_of_mul_lt_mul_left h' hκ2.le
theorem sq_eq_Ascale_pow {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : (N : ℝ) ^ 2 = Ascale d N ^ d := by
  unfold Ascale
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg N)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [div_mul_cancel₀ _ hd']
  norm_cast
theorem regime_excluded (d : ℕ) (hd : 3 ≤ d) (hIH : IH d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ, ∀ P : Finset (RPoint d), N₀ ≤ P.card →
      ε₀ * Ascale d P.card < Mcount P := by
  classical
  obtain ⟨c, hc, ε₁, hε₁, N₁, hstars⟩ := Reduction.exists_selection_independentStars hd hIH
  obtain ⟨c₃, C₀, ε₂, hc₃, hC₀, hε₂, hgraph⟩ := Reduction.exists_retained_graph hd c hc
  obtain ⟨c₄, hc₄, hglobal⟩ := Reduction.global_rank_lower hd
  obtain ⟨C, hC, hlocal⟩ := Reduction.local_concentration_ambient hd C₀
  set s₀ := Nat.choose d 2 with hs₀
  set C₁ : ℝ := ((1 + s₀ : ℕ) : ℝ) ^ s₀ with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  set θ : ℝ := min 1 (c₄ / (4 * C₁)) with hθdef
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθC : 2 * θ * C₁ < c₄ := by
    have h1 : θ ≤ c₄ / (4 * C₁) := min_le_right _ _
    have h2 : θ * C₁ ≤ c₄ / 4 := by
      calc θ * C₁ ≤ c₄ / (4 * C₁) * C₁ := by gcongr
        _ = c₄ / 4 := by field_simp
    linarith
  set κ : ℝ := θ ^ 2 * c₃ / 2 with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_sq_mul_exp_neg_lt hκ
  set ε₀ : ℝ := min (min ε₁ ε₂) (min 1 (θ * c₃ / (4 * C))) with hε₀def
  have hε₀ : 0 < ε₀ := by
    refine lt_min (lt_min hε₁ hε₂) (lt_min one_pos ?_)
    positivity
  have hε₀₁ : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀₂ : ε₀ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀1 : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀C : ε₀ ≤ θ * c₃ / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, hε₀, max (max N₁ N₂) 2, ?_⟩
  intro P hP
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have hPN₁ : N₁ ≤ P.card := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hPN₂ : N₂ ≤ P.card := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have hN2 : 2 ≤ P.card := (le_max_right _ _).trans hP
  set N := P.card with hNdef
  set A := Ascale d N with hAdef
  set M := Mcount P with hMdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA1 : 1 ≤ A := Real.one_le_rpow hN1 (by positivity)
  have hApos : 0 < A := lt_of_lt_of_le one_pos hA1
  have hAN : A ≤ N := Real.rpow_le_self_of_one_le hN1 (by
    rw [div_le_one hdpos]; exact_mod_cast (show 2 ≤ d by omega))
  have hM1 : 1 ≤ M := by
    simp only [hMdef, Mcount]; linarith [(Nat.cast_nonneg (distinctDistances P) : (0 : ℝ) ≤ _)]
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hMA1 : M ≤ ε₁ * A := hlt.trans (by gcongr)
  have hMA2 : M ≤ ε₂ * A := hlt.trans (by gcongr)
  have hMA : M ≤ A := hlt.trans (by nlinarith)
  obtain ⟨S, hS, hScard, hSind⟩ := hstars P hPN₁ hMA1
  obtain ⟨R, W, adj, hWsub, hWne, hadj, hdeg, hiso⟩ := hgraph P S hS hN2 hScard hMA2
  set Q := P.image R with hQdef
  have hQcard : Q.card = N := Finset.card_image_of_injective _ R.injective
  have hMQ : Mcount Q = M := by
    simp only [hMdef, Mcount, hQdef, distinctDistances_image_linearIsometryEquiv]
  have hglob := hglobal P Q hN2 hQcard hMA (by rw [hMQ]; exact hMA) W hWsub
  set D := testDegree d N with hDdef
  have hDA : (D : ℝ) ≤ A := Nat.floor_le hApos.le
  have hloc : ∀ v ∈ W, ∀ f : MvPolynomial (SkewIdx (d + 1)) ℂ, f.totalDegree ≤ D →
      (∃ z ∈ (fun v : RPoint d × RPoint d => Reduction.pairFlat v.1 v.2) v, MvPolynomial.eval z f ≠ 0) →
      ((W.filter fun w => adj v w ∧ ∀ z ∈ (fun v : RPoint d × RPoint d => Reduction.pairFlat v.1 v.2) v ∩
          (fun v : RPoint d × RPoint d => Reduction.pairFlat v.1 v.2) w,
          MvPolynomial.eval z f = 0).card : ℝ) ≤ C * A ^ (d - 1) := by
    intro v hv f hf hnz
    obtain ⟨_, hv2⟩ := Finset.mem_product.mp (hWsub hv)
    obtain ⟨b, _, hbv⟩ := Finset.mem_image.mp hv2
    have hTQ : IndependentStar D v.2 (star (S.image (Prod.map R R)) v.2) := by
      rw [← hbv, star_image_prodMap]
      exact IndependentStar.image_linearIsometryEquiv (hSind b) R
    have h := hlocal A hA1 D hDA v.1 v.2 (star S v.1) (star (S.image (Prod.map R R)) v.2)
      (hSind v.1) hTQ (W.filter fun w => adj v w) ?_ ?_ f hf hnz
    · rwa [Finset.filter_filter] at h
    · intro y hy
      obtain ⟨_, hvy⟩ := Finset.mem_filter.mp hy
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hadj v y hvy
      refine ⟨?_, ?_, h3, h4⟩
      · unfold star
        exact Finset.mem_image.mpr ⟨(v.1, y.1), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩
      · unfold star
        exact Finset.mem_image.mpr ⟨(v.2, y.2), Finset.mem_filter.mpr ⟨h2, rfl⟩, rfl⟩
    · intro T
      rw [Finset.filter_filter]
      exact hiso v hv T
  have hflat : ∀ v ∈ W, (restrictionRank ((fun v : RPoint d × RPoint d => Reduction.pairFlat v.1 v.2) v)
      D : ℝ) ≤ C₁ * A ^ s₀ := by
    intro v _
    have h1 := Reduction.restrictionRank_pairFlat_le v.1 v.2 D
    have h2 := Nat.choose_le_pow (D + s₀) s₀
    have h3 : ((D + s₀ : ℕ) : ℝ) ≤ ((1 + s₀ : ℕ) : ℝ) * A := by
      push_cast
      have : (s₀ : ℝ) ≤ s₀ * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA1
      nlinarith
    calc (restrictionRank (Reduction.pairFlat v.1 v.2) D : ℝ)
        ≤ ((Nat.choose (D + s₀) s₀ : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ ((D + s₀ : ℕ) : ℝ) ^ s₀ := by exact_mod_cast h2
      _ ≤ (((1 + s₀ : ℕ) : ℝ) * A) ^ s₀ := by gcongr
      _ = C₁ * A ^ s₀ := by rw [mul_pow]
  have hNA := sq_eq_Ascale_pow (show 1 ≤ d by omega) N
  have hcap : C * A ^ (d - 1) < θ * (c₃ * (N : ℝ) ^ 2 / M) / 2 := by
    have hMle : M ≤ θ * c₃ / (4 * C) * A := hlt.trans (by gcongr)
    have hAd : A ^ d = A ^ (d - 1) * A := by
      rw [← pow_succ]; congr 1; omega
    rw [hNA, hAd]
    have hAd1 : 0 < A ^ (d - 1) := by positivity
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', lt_div_iff₀ hMpos]
    have h4 : 4 * C * M ≤ θ * c₃ * A := by
      have := mul_le_mul_of_nonneg_left hMle (show (0 : ℝ) ≤ 4 * C by positivity)
      calc 4 * C * M ≤ 4 * C * (θ * c₃ / (4 * C) * A) := this
        _ = θ * c₃ * A := by field_simp
    have h5 : 0 < θ * c₃ * A * A ^ (d - 1) := by positivity
    nlinarith
  have hunion : (W.card : ℝ) * Real.exp (-(θ ^ 2 * (c₃ * (N : ℝ) ^ 2 / M) / 2)) < 1 / 2 := by
    have hWcard : (W.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have := Finset.card_le_card hWsub
      rw [Finset.card_product, hQcard] at this
      exact_mod_cast (show W.card ≤ N ^ 2 by rw [sq]; exact this)
    have hexp : Real.exp (-(θ ^ 2 * (c₃ * (N : ℝ) ^ 2 / M) / 2)) ≤ Real.exp (-(κ * N)) := by
      apply Real.exp_le_exp.mpr
      have hMN : M ≤ N := hMA.trans hAN
      have : (N : ℝ) ≤ (N : ℝ) ^ 2 / M := by
        rw [le_div_iff₀ hMpos, sq]
        exact mul_le_mul_of_nonneg_left hMN hNpos.le
      have hk : κ * N ≤ θ ^ 2 * (c₃ * (N : ℝ) ^ 2 / M) / 2 := by
        rw [hκdef]
        have h0 : 0 ≤ θ ^ 2 * c₃ / 2 := by positivity
        calc θ ^ 2 * c₃ / 2 * N ≤ θ ^ 2 * c₃ / 2 * ((N : ℝ) ^ 2 / M) :=
              mul_le_mul_of_nonneg_left this h0
          _ = θ ^ 2 * (c₃ * (N : ℝ) ^ 2 / M) / 2 := by ring
      linarith
    calc (W.card : ℝ) * Real.exp (-(θ ^ 2 * (c₃ * (N : ℝ) ^ 2 / M) / 2))
        ≤ (N : ℝ) ^ 2 * Real.exp (-(κ * N)) := by
          apply mul_le_mul hWcard hexp (Real.exp_pos _).le (by positivity)
      _ < 1 / 2 := hN₂ N hPN₂
  exact Reduction.main_contradiction (fun v : RPoint d × RPoint d => Reduction.pairFlat v.1 v.2) W hWne adj
    D s₀ A c₄ C₁ (C * A ^ (d - 1)) (c₃ * (N : ℝ) ^ 2 / M) θ hApos hglob hflat hdeg hloc hθ0 hθ1
    hθC hcap hunion
theorem lowerBound_of_IH (d : ℕ) (hd : 3 ≤ d) (hIH : IH d) : LowerBound d := by
  by_contra hfail
  obtain ⟨r⟩ := failure_gives_regime hd hIH hfail
  obtain ⟨ε₀, hε₀, N₀, hN₀⟩ := regime_excluded d hd hIH
  have hsmall := r.M_div_A_tendsto.eventually (gt_mem_nhds hε₀)
  have hlarge := r.card_tendsto.eventually (eventually_ge_atTop N₀)
  obtain ⟨k, hk, hkN⟩ := (hsmall.and hlarge).exists
  have hlt := hN₀ (r.P k) hkN
  have hA := r.A_pos k
  have hMA : r.M k < ε₀ * r.A k := by
    have := (div_lt_iff₀ hA).mp hk
    linarith
  have hM : Mcount (r.P k) = r.M k := by
    simp only [Mcount, Regime.M]
    ring
  have hAeq : Ascale d (r.P k).card = r.A k := rfl
  rw [hM, hAeq] at hlt
  linarith
theorem lower_bound : ∀ d : ℕ, 3 ≤ d →
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ P.card →
      c * (P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ (distinctDistances P : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    exact lowerBound_of_IH d hd fun u hu hud => ih u hud hu
end
end DistinctDistances
end

-- DistinctDistances.Main
noncomputable section
namespace DistinctDistances
theorem jsp_000900 :
    ∀ d : ℕ, 3 ≤ d →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ P : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ P.card →
          c * (P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ (distinctDistances P : ℝ)) ∧
        (∀ n : ℕ, 2 ≤ n → ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧
          (distinctDistances P : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
  intro d hd
  obtain ⟨c, hc, hlow⟩ := lower_bound d hd
  obtain ⟨C, hC, hup⟩ := upper_bound d (by omega)
  exact ⟨c, C, hc, hC, hlow, hup⟩
end DistinctDistances
end
