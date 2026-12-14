import Mathlib
import Conjectures.Erdos.P1083.Part018
import Conjectures.Erdos.P1083.Part020
import Conjectures.Erdos.P1083.Part023

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.Geometry.Borsuk.Simplicial.SubdivSimplex
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
noncomputable def subdivSimplex (L : PreAbstractSimplicialComplex W) (b : Finset V → W)
    (s : Finset V) : Chain L :=
  if _hs : s.Nonempty then
    if s.card = 1 then simplex L {b s}
    else cone L (b s) (∑ a ∈ s.attach, subdivSimplex L b (s.erase a.val))
  else 0
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem a.property
@[simp] lemma subdivSimplex_empty (L : PreAbstractSimplicialComplex W) (b : Finset V → W) :
    subdivSimplex L b ∅ = 0 := by rw [subdivSimplex]; simp
lemma subdivSimplex_one (L : PreAbstractSimplicialComplex W) (b : Finset V → W)
    {s : Finset V} (hc : s.card = 1) : subdivSimplex L b s = simplex L {b s} := by
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [subdivSimplex, dite_eq_left hn, ite_eq_left hc]
lemma subdivSimplex_many (L : PreAbstractSimplicialComplex W) (b : Finset V → W)
    {s : Finset V} (hn : s.Nonempty) (hc : s.card ≠ 1) :
    subdivSimplex L b s = cone L (b s) (∑ a ∈ s, subdivSimplex L b (s.erase a)) := by
  rw [subdivSimplex, dite_eq_left hn, ite_eq_right hc]
  exact congrArg (cone L (b s)) (Finset.sum_attach s (fun a : V => subdivSimplex L b (s.erase a)))
def vertexCarrier (b : Finset V → W) (s : Finset V) : Set W :=
  {w | ∃ t : Finset V, t.Nonempty ∧ t ⊆ s ∧ b t = w}
omit [DecidableEq V] [DecidableEq W] in
lemma vertexCarrier_mono (b : Finset V → W) {s t : Finset V} (hst : s ⊆ t) :
    vertexCarrier b s ⊆ vertexCarrier b t := by
  rintro w ⟨u, hu, hus, hb⟩
  exact ⟨u, hu, hus.trans hst, hb⟩
omit [DecidableEq V] [DecidableEq W] in
lemma center_mem_carrier (b : Finset V → W) {s : Finset V} (hs : s.Nonempty) :
    b s ∈ vertexCarrier b s := ⟨s, hs, Finset.Subset.refl _, rfl⟩
lemma support_sum_chains (L : PreAbstractSimplicialComplex W) {α : Type*}
    (s : Finset α) (c : α → Chain L) {t : {s : Finset W // s ∈ L}}
    (ht : t ∈ (∑ a ∈ s, c a).support) : ∃ a ∈ s, t ∈ (c a).support := by
  classical
  by_contra hn
  push Not at hn
  have hh : (∑ a ∈ s, c a) t = 0 := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero (fun a ha => Finsupp.notMem_support_iff.mp (hn a ha))
  exact Finsupp.mem_support_iff.mp ht hh
lemma subdivSimplex_carrier (L : PreAbstractSimplicialComplex W) (b : Finset V → W)
    (s : Finset V) {t : {s : Finset W // s ∈ L}}
    (ht : t ∈ (subdivSimplex L b s).support) : ↑t.val ⊆ vertexCarrier b s := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp at ht
    by_cases hc : s.card = 1
    · rw [subdivSimplex_one L b hc, mem_support_simplex] at ht
      rw [ht]
      exact Finset.singleton_subset_set_iff.mpr (center_mem_carrier b hn)
    · rw [subdivSimplex_many L b hn hc] at ht
      obtain ⟨u, hu, _, htu⟩ := support_cone L (b s) _ ht
      obtain ⟨a, ha, hua⟩ := support_sum_chains L s _ hu
      have hu' := ih (s.erase a) (Finset.erase_ssubset ha) hua
      rw [htu, Finset.coe_insert]
      exact Set.insert_subset (center_mem_carrier b hn)
        (hu'.trans (vertexCarrier_mono b (Finset.erase_subset a s)))
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.SimplexMemDegreeAll
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
omit [DecidableEq V] in
lemma simplex_mem_degree_all (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    simplex K s ∈ degreeChains K s.card := by
  classical
  by_cases hs : s ∈ K
  · exact simplex_mem_degree K hs
  · simp only [simplex, dite_eq_right hs]
    exact Submodule.zero_mem _
lemma subdivSimplex_degree (L : PreAbstractSimplicialComplex W) (b : Finset V → W)
    (s : Finset V) : subdivSimplex L b s ∈ degreeChains L s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [subdivSimplex_empty]
      exact Submodule.zero_mem _
    by_cases hc : s.card = 1
    · rw [subdivSimplex_one L b hc, hc]
      exact simplex_mem_degree_all L {b s}
    · rw [subdivSimplex_many L b hn hc]
      have hsum : (∑ a ∈ s, subdivSimplex L b (s.erase a)) ∈ degreeChains L (s.card-1) := by
        apply Submodule.sum_mem
        intro a ha
        have hh := ih (s.erase a) (Finset.erase_ssubset ha)
        simpa only [Finset.card_erase_of_mem ha] using hh
      have hpos := hn.card_pos
      simpa only [Submodule.mem_comap, Nat.sub_add_cancel hpos] using
        cone_degree L (b s) (s.card-1) hsum
def SubdivisionCarrier (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    (b : Finset V → W) : Prop :=
  ∀ s ∈ K, ∀ t : Finset W, t.Nonempty → ↑t ⊆ vertexCarrier b s → t ∈ L
omit [DecidableEq V] [DecidableEq W] in
lemma SubdivisionCarrier.center (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) (hb : SubdivisionCarrier K L b)
    {s : Finset V} (hs : s ∈ K) : {b s} ∈ L :=
  hb s hs {b s} (Finset.singleton_nonempty _) (Finset.singleton_subset_set_iff.mpr
    (center_mem_carrier b (K.isRelLowerSet_faces hs).1))
lemma subdivSimplex_augmentation (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) (hb : SubdivisionCarrier K L b)
    {s : Finset V} (hs : s ∈ K) :
    augmentation L (subdivSimplex L b s) = augmentation K (simplex K s) := by
  rw [augmentation_simplex K hs]
  by_cases hc : s.card = 1
  · rw [subdivSimplex_one L b hc, augmentation_simplex L (hb.center K L b hs)]
    simp [hc]
  · rw [ite_eq_right hc]
    exact augmentation_eq_zero_of_degree L _ hc (subdivSimplex_degree L b s)
noncomputable def subdivMap (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) : Chain K →ₗ[F₂] Chain L :=
  Finsupp.linearCombination F₂ (fun s => subdivSimplex L b s.val)
lemma subdivMap_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) {s : Finset V} (hs : s ∈ K) :
    subdivMap K L b (simplex K s) = subdivSimplex L b s := by
  simp [simplex_of_mem K hs, subdivMap, Finsupp.linearCombination_single]
lemma subdivMap_simplex_subset (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) {s t : Finset V}
    (ht : t ∈ K) (hs : s ⊆ t) : subdivMap K L b (simplex K s) = subdivSimplex L b s := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact subdivMap_simplex K L b ((K.isRelLowerSet_faces ht).2 hs hn)
lemma subdivMap_augmentation (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) (hb : SubdivisionCarrier K L b) :
    (augmentation L).comp (subdivMap K L b) = augmentation K := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := subdivSimplex_augmentation K L b hb s.property
  have hm := subdivMap_simplex K L b s.property
  rw [simplex_of_mem K s.property] at hs hm
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hm, hs]
lemma subdivMap_boundary_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) {s : Finset V} (hs : s ∈ K) :
    subdivMap K L b (boundary K (simplex K s)) =
      ∑ a ∈ s, subdivSimplex L b (s.erase a) := by
  rw [boundary_simplex K hs, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact subdivMap_simplex_subset K L b hs (Finset.erase_subset a s)
lemma subdivSimplex_boundary (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) (hb : SubdivisionCarrier K L b)
    {s : Finset V} (hs : s ∈ K) :
    boundary L (subdivSimplex L b s) = subdivMap K L b (boundary K (simplex K s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hn := (K.isRelLowerSet_faces hs).1
    by_cases hc : s.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      rw [subdivSimplex_one L b hc, boundary_simplex L (hb.center K L b hs),
        boundary_simplex K hs]
      simp
    · have hd : boundary L (subdivMap K L b (boundary K (simplex K s))) = 0 := by
        have he : boundary L (subdivMap K L b (boundary K (simplex K s))) =
            subdivMap K L b (boundary K (boundary K (simplex K s))) := by
          rw [boundary_simplex K hs]
          simp only [map_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rcases (s.erase a).eq_empty_or_nonempty with heq | hne
          · simp [heq]
          · have hK : s.erase a ∈ K := (K.isRelLowerSet_faces hs).2 (Finset.erase_subset a s) hne
            rw [subdivMap_simplex K L b hK]
            exact ih (s.erase a) (Finset.erase_ssubset ha) hK
        rw [he, boundary_twice_simplex K hs, map_zero]
      have hε : augmentation L (subdivMap K L b (boundary K (simplex K s))) = 0 := by
        have hh := LinearMap.congr_fun (subdivMap_augmentation K L b hb)
          (boundary K (simplex K s))
        rw [LinearMap.comp_apply, augmentation_boundary_simplex K hs] at hh
        exact hh
      have hcone : ∀ t ∈ (subdivMap K L b (boundary K (simplex K s))).support,
          insert (b s) t.val ∈ L := by
        rw [subdivMap_boundary_simplex K L b hs]
        intro t ht
        obtain ⟨a, ha, hta⟩ := support_sum_chains L s _ ht
        have ht' := (subdivSimplex_carrier L b _ hta).trans
          (vertexCarrier_mono b (Finset.erase_subset a s))
        apply hb s hs _ (Finset.insert_nonempty _ _)
        rw [Finset.coe_insert]
        exact Set.insert_subset (center_mem_carrier b hn) ht'
      rw [subdivSimplex_many L b hn hc, ← subdivMap_boundary_simplex K L b hs,
        cone_boundary L (b s) _ hcone, hd, hε, map_zero, zero_smul, add_zero, add_zero]
lemma subdivMap_boundary (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) (hb : SubdivisionCarrier K L b) :
    (boundary L).comp (subdivMap K L b) = (subdivMap K L b).comp (boundary K) := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := subdivSimplex_boundary K L b hb s.property
  have hm := subdivMap_simplex K L b s.property
  rw [simplex_of_mem K s.property] at hs hm
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hm, hs]
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.MapChainsEquivSimplexAll
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]
omit [DecidableEq W] [DecidableEq U] in
lemma mapChains_equiv_simplex_all (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (s : Finset V) :
    mapChains K K e (simplex K s) = simplex K (s.image e) := by
  classical
  by_cases hs : s ∈ K
  · rw [mapChains_simplex K K e hs, mapSimplex,
      ite_eq_left (Finset.card_image_iff.mpr e.injective.injOn)]
  · have ht : s.image e ∉ K := (he s).not.mp hs
    simp [simplex, hs, ht]
omit [DecidableEq W] [DecidableEq U] in
lemma cone_equivariant (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (a : V) :
    (mapChains K K e).comp (cone K a) = (cone K (e a)).comp (mapChains K K e) := by
  apply Finsupp.lhom_ext
  intro s r
  have hm := mapChains_equiv_simplex_all K e he s.val
  have hc := cone_simplex K a s.property
  have hsc := cone_simplex K (e a) ((he s.val).mp s.property)
  have hh : mapChains K K e (cone K a (simplex K s.val)) =
      cone K (e a) (mapChains K K e (simplex K s.val)) := by
    rw [hc, hm, hsc]
    by_cases ha : a ∈ s.val
    · rw [ite_eq_left ha, ite_eq_left (Finset.mem_image_of_mem e ha), map_zero]
    · have hna : e a ∉ s.val.image e := by
        intro h
        obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h
        exact ha (e.injective heq ▸ hb)
      rw [ite_eq_right ha, ite_eq_right hna, mapChains_equiv_simplex_all K e he,
        Finset.image_insert]
  rw [simplex_of_mem K s.property] at hh
  have hr : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, hr, map_smul, hh]
omit [DecidableEq U] in
lemma subdivSimplex_equivariant (L : PreAbstractSimplicialComplex W)
    (e : V ≃ V) (d : W ≃ W) (hd : ∀ s, s ∈ L ↔ s.image d ∈ L)
    (b : Finset V → W) (hb : ∀ s, b (s.image e) = d (b s)) (s : Finset V) :
    mapChains L L d (subdivSimplex L b s) = subdivSimplex L b (s.image e) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    have hc : (s.image e).card = s.card := Finset.card_image_iff.mpr e.injective.injOn
    by_cases hs : s.card = 1
    · rw [subdivSimplex_one L b hs, subdivSimplex_one L b (hc.trans hs),
        mapChains_equiv_simplex_all L d hd, Finset.image_singleton, hb]
    · rw [subdivSimplex_many L b hn hs,
        subdivSimplex_many L b (hn.image e) (by omega)]
      have hcone := LinearMap.congr_fun (cone_equivariant L d hd (b s))
        (∑ a ∈ s, subdivSimplex L b (s.erase a))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcone
      rw [hcone, map_sum, hb, Finset.sum_image (fun a _ b _ he => e.injective he)]
      apply congrArg (cone L (d (b s)))
      apply Finset.sum_congr rfl
      intro a ha
      rw [ih (s.erase a) (Finset.erase_ssubset ha), image_erase_of_injOn e s e.injective.injOn ha]
omit [DecidableEq U] in
lemma subdivMap_equivariant (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (e : V ≃ V) (d : W ≃ W)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (hd : ∀ s, s ∈ L ↔ s.image d ∈ L)
    (b : Finset V → W) (hb : ∀ s, b (s.image e) = d (b s)) :
    (mapChains L L d).comp (subdivMap K L b) =
      (subdivMap K L b).comp (mapChains K K e) := by
  apply Finsupp.lhom_ext
  intro s r
  have hh : mapChains L L d (subdivMap K L b (simplex K s.val)) =
      subdivMap K L b (mapChains K K e (simplex K s.val)) := by
    rw [subdivMap_simplex K L b s.property, subdivSimplex_equivariant L e d hd b hb,
      mapChains_equiv_simplex_all K e he, subdivMap_simplex K L b ((he s.val).mp s.property)]
  rw [simplex_of_mem K s.property] at hh
  have hr : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, hr, map_smul, hh]
omit [DecidableEq U] in
lemma subdivMap_norm (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (e : V ≃ V) (d : W ≃ W)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (hd : ∀ s, s ∈ L ↔ s.image d ∈ L)
    (b : Finset V → W) (hb : ∀ s, b (s.image e) = d (b s)) :
    (normMap L d).comp (subdivMap K L b) =
      (subdivMap K L b).comp (normMap K e) := by
  simp only [normMap, LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
    LinearMap.comp_id, subdivMap_equivariant K L e d he hd b hb]
omit [DecidableEq U] in
lemma subdivMap_degree (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (b : Finset V → W) (d : ℕ) :
    degreeChains K d ≤ (degreeChains L d).comap (subdivMap K L b) := by
  apply grade_map K L _ d d
  intro s hs hsd
  rw [subdivMap_simplex K L b hs, ← hsd]
  exact subdivSimplex_degree L b s
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.LinearMapSupport
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
omit [DecidableEq V] in
lemma linearMap_eq_of_support {K : PreAbstractSimplicialComplex V}
    {M : Type*} [AddCommMonoid M] [Module F₂ M]
    (T U : Chain K →ₗ[F₂] M) (c : Chain K)
    (hc : ∀ s ∈ c.support, T (simplex K s.val) = U (simplex K s.val)) : T c = U c := by
  rw [chain_eq_sum K c, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul, map_smul, hc s hs]
lemma mapChains_boundary_simplex_of_image (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    {s : Finset V} (hs : s ∈ K) (ht : s.image f ∈ L) :
    boundary L (mapChains K L f (simplex K s)) =
      mapChains K L f (boundary K (simplex K s)) := by
  rw [mapChains_simplex K L f hs, boundary_simplex K hs, map_sum]
  have h (a : V) : mapChains K L f (simplex K (s.erase a)) = mapSimplex L f (s.erase a) :=
    mapChains_simplex_subset K L f hs (Finset.erase_subset a s)
  simp_rw [h]
  by_cases hinj : Set.InjOn f s
  · rw [mapSimplex, ite_eq_left (Finset.card_image_iff.mpr hinj), boundary_simplex L ht]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a ha
      have hj : Set.InjOn f (s.erase a) := hinj.mono (Finset.erase_subset a s)
      rw [mapSimplex, ite_eq_left (Finset.card_image_iff.mpr hj), image_erase_of_injOn f s hinj ha]
    · exact hinj
  · rw [mapSimplex, ite_eq_right (mt Finset.card_image_iff.mp hinj), map_zero,
      mapSimplex_boundary_degenerate L f s hinj]
lemma mapChains_boundary_of_support (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) (c : Chain K)
    (hc : ∀ s ∈ c.support, s.val.image f ∈ L) :
    boundary L (mapChains K L f c) = mapChains K L f (boundary K c) := by
  apply linearMap_eq_of_support ((boundary L).comp (mapChains K L f))
    ((mapChains K L f).comp (boundary K)) c
  intro s hs
  exact mapChains_boundary_simplex_of_image K L f s.property (hc s hs)
omit [DecidableEq V] in
lemma mapChains_augmentation_simplex_of_image (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    {s : Finset V} (hs : s ∈ K) (ht : s.image f ∈ L) :
    augmentation L (mapChains K L f (simplex K s)) = augmentation K (simplex K s) := by
  rw [mapChains_simplex K L f hs, augmentation_simplex K hs]
  by_cases hcard : (s.image f).card = s.card
  · rw [mapSimplex, ite_eq_left hcard, augmentation_simplex L ht, hcard]
  · have hne : s.card ≠ 1 := by
      intro hc
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
      simp at hcard
    simp [mapSimplex, hcard, hne]
omit [DecidableEq V] in
lemma mapChains_augmentation_of_support (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) (c : Chain K)
    (hc : ∀ s ∈ c.support, s.val.image f ∈ L) :
    augmentation L (mapChains K L f c) = augmentation K c := by
  apply linearMap_eq_of_support ((augmentation L).comp (mapChains K L f)) (augmentation K) c
  intro s hs
  exact mapChains_augmentation_simplex_of_image K L f s.property (hc s hs)
omit [DecidableEq V] in
lemma mapChains_degree_all (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) (d : ℕ) :
    degreeChains K d ≤ (degreeChains L d).comap (mapChains K L f) := by
  apply grade_map K L _ d d
  intro s hs hd
  rw [mapChains_simplex K L f hs, mapSimplex]
  split_ifs with hh
  · rw [← hd, ← hh]
    exact simplex_mem_degree_all L _
  · exact Submodule.zero_mem _
lemma mapChains_equivariant (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (e : V ≃ V) (d : W ≃ W)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (hd : ∀ s, s ∈ L ↔ s.image d ∈ L)
    (f : V → W) (hf : ∀ s ∈ K, ∀ x ∈ s, f (e x) = d (f x)) :
    (mapChains L L d).comp (mapChains K L f) =
      (mapChains K L f).comp (mapChains K K e) := by
  apply Finsupp.lhom_ext
  intro s r
  have him : (s.val.image e).image f = (s.val.image f).image d := by
    simp only [Finset.image_image]
    exact Finset.image_congr (fun x hx => hf s.val s.property x hx)
  have hcard : (s.val.image e).card = s.val.card := Finset.card_image_iff.mpr e.injective.injOn
  have hcard' : ((s.val.image f).image d).card = (s.val.image f).card :=
    Finset.card_image_iff.mpr d.injective.injOn
  have hh : mapChains L L d (mapChains K L f (simplex K s.val)) =
      mapChains K L f (mapChains K K e (simplex K s.val)) := by
    rw [mapChains_simplex K L f s.property, mapChains_equiv_simplex_all K e he,
      mapChains_simplex K L f ((he s.val).mp s.property)]
    simp only [mapSimplex, him, hcard, hcard']
    split_ifs
    · exact mapChains_equiv_simplex_all L d hd _
    · exact map_zero _
  rw [simplex_of_mem K s.property] at hh
  have hr : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, hr, map_smul, hh]
lemma mapChains_norm (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (e : V ≃ V) (d : W ≃ W)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (hd : ∀ s, s ∈ L ↔ s.image d ∈ L)
    (f : V → W) (hf : ∀ s ∈ K, ∀ x ∈ s, f (e x) = d (f x)) :
    (normMap L d).comp (mapChains K L f) =
      (mapChains K L f).comp (normMap K e) := by
  simp only [normMap, LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
    LinearMap.comp_id, mapChains_equivariant K L e d he hd f hf]
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.SignedVertex
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
abbrev SignedVertex := ℕ × Bool
def flip : SignedVertex ≃ SignedVertex :=
  Equiv.prodCongr (Equiv.refl ℕ) Equiv.boolNot
@[simp] lemma flip_apply (v : SignedVertex) : flip v = (v.1, !v.2) := rfl
lemma flip_involutive : Function.Involutive flip := by
  intro v
  simp
lemma flip_ne (v : SignedVertex) : flip v ≠ v := by
  intro equality
  exact Bool.not_ne_self v.2 (congrArg Prod.snd equality)
def cross (n : ℕ) : PreAbstractSimplicialComplex SignedVertex where
  faces := {s | s.Nonempty ∧ (∀ v ∈ s, v.1 < n) ∧ Set.InjOn Prod.fst (s : Set SignedVertex)}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, fun v hv => hs.2.1 v (hts hv), hs.2.2.mono hts⟩
lemma cross_flip_forward (n : ℕ) (s : Finset SignedVertex) (hs : s ∈ cross n) :
    s.image flip ∈ cross n := by
  refine ⟨hs.1.image _, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact hs.2.1 w hw
  · intro v hv w hw he
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    exact congrArg flip (hs.2.2 hv' hw' he)
lemma cross_flip (n : ℕ) (s : Finset SignedVertex) :
    s ∈ cross n ↔ s.image flip ∈ cross n := by
  refine ⟨cross_flip_forward n s, ?_⟩
  intro hs
  have h := cross_flip_forward n _ hs
  rw [Finset.image_image] at h
  have hh : flip ∘ flip = id := funext flip_involutive
  simpa only [hh, Finset.image_id] using h
lemma cross_free (n : ℕ) (s : Finset SignedVertex) (hs : s ∈ cross n) :
    s.image flip ≠ s := by
  intro he
  obtain ⟨v, hv⟩ := hs.1
  have hv' : flip v ∈ s := he ▸ Finset.mem_image_of_mem flip hv
  exact flip_ne v (hs.2.2 hv' hv rfl)
lemma cross_card (n : ℕ) (s : Finset SignedVertex) (hs : s ∈ cross n) : s.card ≤ n := by
  calc
    s.card = (s.image Prod.fst).card := (Finset.card_image_iff.mpr hs.2.2).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card (by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hs.2.1 v hv))
    _ = n := Finset.card_range n
lemma cross_singleton (n i : ℕ) (hi : i < n) (b : Bool) :
    ({(i,b)} : Finset SignedVertex) ∈ cross n := by
  refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
  · simpa using hi
  · simpa only [Finset.coe_singleton] using Set.injOn_singleton Prod.fst (i,b)
lemma cross_insert (n i : ℕ) (hi : i < n) (s : Finset SignedVertex)
    (hs : s ∈ cross n) (hsi : ∀ v ∈ s, v.1 < i) (b : Bool) :
    insert (i,b) s ∈ cross n := by
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hi
    · exact hs.2.1 v hv
  · intro v hv w hw he
    rcases Finset.mem_insert.mp hv with rfl | hv <;>
      rcases Finset.mem_insert.mp hw with rfl | hw
    · rfl
    · exact False.elim ((ne_of_lt (hsi w hw)) he.symm)
    · exact False.elim ((ne_of_lt (hsi v hv)) he)
    · exact hs.2.2 hv hw he
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
omit [DecidableEq V] in
lemma support_mapChains_injective (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) (hf : Function.Injective f)
    (c : Chain K) {t : {s : Finset W // s ∈ L}}
    (ht : t ∈ (mapChains K L f c).support) :
    ∃ s ∈ c.support, t.val = s.val.image f := by
  obtain ⟨s, hs, hst⟩ := support_linearMap K L (mapChains K L f) c ht
  rw [mapChains_simplex K L f s.property, mapSimplex,
    ite_eq_left (Finset.card_image_iff.mpr hf.injOn), mem_support_simplex] at hst
  exact ⟨s, hs, hst⟩
lemma normMap_sq (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (hi : Function.Involutive e) :
    (normMap K e).comp (normMap K e) = 0 := by
  rw [normMap_eq K e he]
  exact SmithTheory.involutionNorm_sq _ (faceEquiv_involutive K e he hi)
lemma normMap_degree (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s ∈ K, s.image e ∈ K) (d : ℕ) :
    degreeChains K d ≤ (degreeChains K d).comap (normMap K e) := by
  intro c hc
  exact (degreeChains K d).add_mem hc (mapChains_degree K K e he d hc)
noncomputable def crossTower (n : ℕ) : ℕ → Chain (cross n)
  | 0 => simplex (cross n) {(0,false)}
  | i+1 => cone (cross n) (i+1,false) (normMap (cross n) flip (crossTower n i))
lemma crossTower_support (n i : ℕ) {s : {s : Finset SignedVertex // s ∈ cross n}}
    (hs : s ∈ (crossTower n i).support) : ∀ v ∈ s.val, v.1 ≤ i := by
  induction i generalizing s with
  | zero =>
    have he := (mem_support_simplex (cross n) {(0,false)} s).mp hs
    rw [he]
    intro v hv
    have he' := Finset.mem_singleton.mp hv
    exact he' ▸ Nat.le_refl 0
  | succ i ih =>
    obtain ⟨t, ht, _, he⟩ := support_cone (cross n) (i+1,false) _ hs
    rw [he]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact le_rfl
    · have hu : t ∈ (crossTower n i).support ∪
          (mapChains (cross n) (cross n) flip (crossTower n i)).support :=
        Finsupp.support_add ht
      rcases Finset.mem_union.mp hu with ht | ht
      · exact (ih ht v hv).trans (Nat.le_succ i)
      · obtain ⟨u, hu, he⟩ := support_mapChains_injective (cross n) (cross n) flip
          flip.injective _ ht
        rw [he] at hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact (ih hu w hw).trans (Nat.le_succ i)
lemma crossTower_degree (n i : ℕ) : crossTower n i ∈ degreeChains (cross n) (i+1) := by
  induction i with
  | zero => exact simplex_mem_degree_all (cross n) {(0,false)}
  | succ i ih =>
    exact cone_degree (cross n) (i+1,false) (i+1)
      (normMap_degree (cross n) flip (cross_flip_forward n) (i+1) ih)
lemma crossTower_cone_faces (n i : ℕ) (hi : i+1 < n)
    {s : {s : Finset SignedVertex // s ∈ cross n}}
    (hs : s ∈ (normMap (cross n) flip (crossTower n i)).support) :
    insert (i+1,false) s.val ∈ cross n := by
  apply cross_insert n (i+1) hi s.val s.property
  intro v hv
  have hu : s ∈ (crossTower n i).support ∪
      (mapChains (cross n) (cross n) flip (crossTower n i)).support :=
    Finsupp.support_add hs
  rcases Finset.mem_union.mp hu with hs | hs
  · exact Nat.lt_succ_of_le (crossTower_support n i hs v hv)
  · obtain ⟨t, ht, he⟩ := support_mapChains_injective (cross n) (cross n) flip
      flip.injective _ hs
    rw [he] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact Nat.lt_succ_of_le (crossTower_support n i ht w hw)
lemma crossTower_norm_boundary (n i : ℕ) (hi : i < n) :
    boundary (cross n) (normMap (cross n) flip (crossTower n i)) = 0 := by
  induction i with
  | zero =>
    have hc := LinearMap.congr_fun (boundary_normMap (cross n) flip (cross_flip_forward n))
      (crossTower n 0)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
    rw [hc]
    change normMap (cross n) flip (boundary (cross n) (simplex (cross n) {(0,false)})) = 0
    rw [boundary_simplex (cross n) (cross_singleton n 0 hi false)]
    simp
  | succ i ih =>
    have hc := LinearMap.congr_fun (boundary_normMap (cross n) flip (cross_flip_forward n))
      (crossTower n (i+1))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
    rw [hc]
    change normMap (cross n) flip (boundary (cross n)
      (cone (cross n) (i+1,false) (normMap (cross n) flip (crossTower n i)))) = 0
    rw [cone_boundary (cross n) _ _ (fun s hs => crossTower_cone_faces n i hi hs),
      ih (by omega)]
    have ha := LinearMap.congr_fun (augmentation_normMap (cross n) flip (cross_flip_forward n))
      (crossTower n i)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at ha
    rw [ha, map_zero, zero_smul, add_zero, add_zero]
    exact LinearMap.congr_fun (normMap_sq (cross n) flip (cross_flip n) flip_involutive) _
lemma crossTower_boundary (n i : ℕ) (hi : i+1 < n) :
    boundary (cross n) (crossTower n (i+1)) = normMap (cross n) flip (crossTower n i) := by
  change boundary (cross n) (cone (cross n) (i+1,false)
    (normMap (cross n) flip (crossTower n i))) = _
  rw [cone_boundary (cross n) _ _ (fun s hs => crossTower_cone_faces n i hi hs),
    crossTower_norm_boundary n i (by omega)]
  have ha := LinearMap.congr_fun (augmentation_normMap (cross n) flip (cross_flip_forward n))
    (crossTower n i)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at ha
  rw [ha, map_zero, zero_smul, add_zero, add_zero]
lemma crossTower_augmentation (n : ℕ) (hn : 0 < n) :
    augmentation (cross n) (crossTower n 0) = 1 := by
  rw [crossTower, augmentation_simplex (cross n) (cross_singleton n 0 hn false)]
  simp
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.CrossChainDimensionBound
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
lemma cross_chain_dimension_bound (n m : ℕ)
    (T : Chain (cross n) →ₗ[F₂] Chain (cross m))
    (hd : (boundary (cross m)).comp T = T.comp (boundary (cross n)))
    (hN : (normMap (cross m) flip).comp T = T.comp (normMap (cross n) flip))
    (ha : (augmentation (cross m)).comp T = augmentation (cross n))
    (hgrade : ∀ d, degreeChains (cross n) d ≤ (degreeChains (cross m) d).comap T) :
    n ≤ m := by
  by_contra hnm
  have hmn : m < n := Nat.lt_of_not_ge hnm
  let c : ℕ → Chain (cross m) := fun i => T (crossTower n i)
  have hstep : ∀ i < m, boundary (cross m) (c (i+1)) =
      normMap (cross m) flip (c i) := by
    intro i hi
    change boundary (cross m) (T (crossTower n (i+1))) =
      normMap (cross m) flip (T (crossTower n i))
    rw [← LinearMap.comp_apply, hd, LinearMap.comp_apply,
      crossTower_boundary n i (by omega), ← LinearMap.comp_apply, ← hN,
      LinearMap.comp_apply]
  have htop : c m = 0 := by
    have hg := hgrade (m+1) (crossTower_degree n m)
    change c m ∈ degreeChains (cross m) (m+1) at hg
    rw [degreeChains_eq_bot_of_card_bound (cross m) (m+1)
      (fun s hs => Nat.lt_succ_of_le (cross_card m s hs)), Submodule.mem_bot] at hg
    exact hg
  have hh := antipodal_tower_augmentation_zero (cross m) flip (cross_flip m)
    flip_involutive (cross_free m) m c hstep (by rw [htop, map_zero])
  change augmentation (cross m) (T (crossTower n 0)) = 0 at hh
  rw [← LinearMap.comp_apply, ha, crossTower_augmentation n (by omega)] at hh
  exact one_ne_zero hh
end BorsukNine.SimplicialChains
namespace BorsukNine.SimplicialChains
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def barycenter (s : Finset E) : E := (s.card : ℝ)⁻¹ • ∑ x ∈ s, x
lemma barycenter_eq_centerMass (s : Finset E) :
    barycenter s = s.centerMass (fun _ => (1 : ℝ)) id := by
  simp [barycenter, Finset.centerMass]
lemma barycenter_mem_convex {A : Set E} (hA : Convex ℝ A) {s : Finset E}
    (hs : s.Nonempty) (hsA : (s : Set E) ⊆ A) : barycenter s ∈ A := by
  rw [barycenter_eq_centerMass]
  apply hA.centerMass_mem
  · intro x hx; exact zero_le_one
  · simpa using (Nat.cast_pos.mpr hs.card_pos : (0 : ℝ) < s.card)
  · intro x hx; exact hsA hx
lemma barycenter_norm_le {s : Finset E} (hs : s.Nonempty) {D : ℝ}
    (hD : ∀ x ∈ s, ‖x‖ ≤ D) : ‖barycenter s‖ ≤ D := by
  have h := barycenter_mem_convex (convex_closedBall (0 : E) D) hs (A := Metric.closedBall 0 D)
    (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hD x hx)
  simpa only [Metric.mem_closedBall, dist_zero_right] using h
lemma barycenter_inner {s : Finset E} (hs : s.Nonempty) (w : E)
    (hw : ∀ x ∈ s, ⟪w,x⟫ = 1) : ⟪w,barycenter s⟫ = 1 := by
  rw [barycenter, real_inner_smul_right, inner_sum]
  simp only [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast hs.card_ne_zero)
def hemisphereComplex (R : ℝ) : PreAbstractSimplicialComplex E where
  faces := {s | s.Nonempty ∧ ∃ w : E, ‖w‖ ≤ R ∧ ∀ x ∈ s, ‖x‖ ≤ 1 ∧ ⟪w,x⟫ = 1}
  isRelLowerSet_faces := by
    rintro s ⟨hs, w, hw, hs'⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    exact ⟨ht, w, hw, fun x hx => hs' x (hts hx)⟩
lemma barycenter_sub_eq {s : Finset E} (hs : s.Nonempty) (x : E) :
    barycenter s - x = (s.card : ℝ)⁻¹ • ∑ y ∈ s, (y-x) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hs.card_ne_zero), one_smul]
  rfl
lemma barycenter_dist_vertex [DecidableEq E] {s : Finset E} {x : E} (hx : x ∈ s)
    {D : ℝ} (hD : ∀ y ∈ s, ∀ z ∈ s, dist y z ≤ D) :
    dist (barycenter s) x ≤ ((s.card : ℝ)-1) / s.card * D := by
  have hs : s.Nonempty := ⟨x,hx⟩
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [dist_eq_norm, barycenter_sub_eq hs x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_of_lt hc))]
  have hh : (∑ y ∈ s, (y-x)) = ∑ y ∈ s.erase x, (y-x) := by
    rw [← Finset.sum_erase_add _ _ hx]
    simp
  rw [hh]
  calc
    (s.card : ℝ)⁻¹ * ‖∑ y ∈ s.erase x, (y-x)‖ ≤
        (s.card : ℝ)⁻¹ * ∑ y ∈ s.erase x, ‖y-x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hc))
    _ ≤ (s.card : ℝ)⁻¹ * ∑ y ∈ s.erase x, D := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hc))
      apply Finset.sum_le_sum
      intro y hy
      simpa only [dist_eq_norm] using hD y (Finset.mem_of_mem_erase hy) x hx
    _ = ((s.card : ℝ)-1) / s.card * D := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
        Nat.cast_sub hs.card_pos, Nat.cast_one]
      ring
lemma barycenter_dist_carrier [DecidableEq E] {s t : Finset E} (ht : t.Nonempty)
    (hts : t ⊆ s) {D : ℝ} (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    dist (barycenter s) (barycenter t) ≤ ((s.card : ℝ)-1) / s.card * D := by
  have h := barycenter_mem_convex
    (convex_closedBall (barycenter s) (((s.card : ℝ)-1) / s.card * D)) ht
    (fun x hx => (Metric.mem_closedBall').mpr (barycenter_dist_vertex (hts hx) hD))
  exact (Metric.mem_closedBall').mp h
lemma barycenter_mesh_factor {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    ((a : ℝ)-1) / a ≤ ((n : ℝ)-1) / n := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le ha han
  apply (div_le_div_iff₀ ha' hn').mpr
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  nlinarith
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.BarycenterNeg
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
lemma barycenter_neg (s : Finset E) : barycenter (s.image Neg.neg) = -barycenter s := by
  rw [barycenter, Finset.card_image_iff.mpr neg_injective.injOn,
    Finset.sum_image neg_injective.injOn, Finset.sum_neg_distrib,
    smul_neg, barycenter]
lemma hemisphere_neg (R : ℝ) (s : Finset E) :
    s ∈ hemisphereComplex R ↔ s.image Neg.neg ∈ hemisphereComplex R := by
  constructor
  · rintro ⟨hn,w,hw,hh⟩
    refine ⟨hn.image _, -w, by simpa using hw, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa using hh y hy
  · rintro ⟨hn,w,hw,hh⟩
    refine ⟨Finset.image_nonempty.mp hn, -w, by simpa using hw, ?_⟩
    intro x hx
    have h := hh (-x) (Finset.mem_image_of_mem Neg.neg hx)
    simpa using h
omit [DecidableEq E] in
lemma hemisphere_subdivision_carrier (R : ℝ) :
    SubdivisionCarrier (hemisphereComplex R : PreAbstractSimplicialComplex E)
      (hemisphereComplex R) barycenter := by
  rintro s ⟨hn,w,hw,hh⟩ t ht hts
  refine ⟨ht,w,hw,?_⟩
  intro x hx
  obtain ⟨u,hu,hus,rfl⟩ := hts hx
  exact ⟨barycenter_norm_le hu (fun y hy => (hh y (hus hy)).1),
    barycenter_inner hu w (fun y hy => (hh y (hus hy)).2)⟩
lemma subdivSimplex_mesh (R : ℝ) (s : Finset E) (n : ℕ) (hsn : s.card ≤ n)
    (D : ℝ) (hD : 0 ≤ D) (hsD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {t : {s : Finset E // s ∈ hemisphereComplex R}}
    (ht : t ∈ (subdivSimplex (hemisphereComplex R) barycenter s).support) :
    ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ ((n : ℝ)-1) / n * D := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp at ht
    have hfac : 0 ≤ ((n : ℝ)-1) / n := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hn.card_pos hsn
      exact div_nonneg (by linarith) (by positivity)
    by_cases hc : s.card = 1
    · rw [subdivSimplex_one _ _ hc, mem_support_simplex] at ht
      intro x hx y hy
      rw [ht, Finset.mem_singleton] at hx hy
      subst x; subst y
      simpa only [dist_self] using mul_nonneg hfac hD
    · rw [subdivSimplex_many _ _ hn hc] at ht
      obtain ⟨u,hu,_,htu⟩ := support_cone _ (barycenter s) _ ht
      obtain ⟨a,ha,hua⟩ := support_sum_chains _ s _ hu
      have hsmall := ih (s.erase a) (Finset.erase_ssubset ha)
        (le_trans (Finset.card_le_card (Finset.erase_subset a s)) hsn)
        (fun x hx y hy => hsD x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) hua
      have hcarrier := (subdivSimplex_carrier _ barycenter _ hua).trans
        (vertexCarrier_mono barycenter (Finset.erase_subset a s))
      have hcenter (x : E) (hx : x ∈ u.val) :
          dist (barycenter s) x ≤ ((n : ℝ)-1) / n * D := by
        obtain ⟨v,hv,hvs,rfl⟩ := hcarrier hx
        exact (barycenter_dist_carrier hv hvs hsD).trans
          (mul_le_mul_of_nonneg_right (barycenter_mesh_factor hn.card_pos hsn) hD)
      intro x hx y hy
      rw [htu, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simpa only [dist_self] using mul_nonneg hfac hD
      · exact hcenter y hy
      · rw [dist_comm]; exact hcenter x hx
      · exact hsmall x hx y hy
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.CrossEmbedding
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
open scoped RealInnerProductSpace
noncomputable def crossEmbedding (n : ℕ) (v : SignedVertex) : EuclideanSpace ℝ (Fin n) :=
  if h : v.1 < n then (if v.2 then (-1:ℝ) else 1) • EuclideanSpace.single ⟨v.1,h⟩ 1 else 0
lemma crossEmbedding_norm (n : ℕ) (v : SignedVertex) (hv : v.1 < n) :
    ‖crossEmbedding n v‖ = 1 := by
  simp only [crossEmbedding, dite_eq_left hv, norm_smul, PiLp.norm_single]
  cases v.2 <;> norm_num
lemma crossEmbedding_flip (n : ℕ) (v : SignedVertex) :
    crossEmbedding n (flip v) = -crossEmbedding n v := by
  rcases v with ⟨i,b⟩
  cases b <;> simp only [crossEmbedding, flip_apply] <;> split_ifs <;> simp_all
lemma crossEmbedding_inner_ne (n : ℕ) {v w : SignedVertex}
    (hvw : v.1 ≠ w.1) : ⟪crossEmbedding n v, crossEmbedding n w⟫ = 0 := by
  unfold crossEmbedding
  split_ifs <;> simp_all [EuclideanSpace.inner_single_left]
lemma crossEmbedding_inner_self (n : ℕ) (v : SignedVertex) (hv : v.1 < n) :
    ⟪crossEmbedding n v, crossEmbedding n v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, crossEmbedding_norm n v hv]
  norm_num
lemma crossEmbedding_face (n : ℕ) (s : Finset SignedVertex) (hs : s ∈ cross n) :
    s.image (crossEmbedding n) ∈ hemisphereComplex (n:ℝ) := by
  refine ⟨hs.1.image _, ∑ v ∈ s, crossEmbedding n v, ?_, ?_⟩
  · calc
      ‖∑ v ∈ s, crossEmbedding n v‖ ≤ ∑ v ∈ s, ‖crossEmbedding n v‖ := norm_sum_le _ _
      _ = s.card := by simp only [Finset.sum_congr rfl (fun v hv => crossEmbedding_norm n v (hs.2.1 v hv)), Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (n:ℝ) := by exact_mod_cast cross_card n s hs
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨le_of_eq (crossEmbedding_norm n v (hs.2.1 v hv)), ?_⟩
    rw [sum_inner, Finset.sum_eq_single v]
    · exact crossEmbedding_inner_self n v (hs.2.1 v hv)
    · intro w hw hwv
      exact crossEmbedding_inner_ne n (fun he => hwv (hs.2.2 hw hv he))
    · exact fun hn => False.elim (hn hv)
noncomputable def crossGeometricMap (n : ℕ) :
    Chain (cross n) →ₗ[F₂] Chain (hemisphereComplex (n:ℝ) :
      PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin n))) :=
  mapChains (cross n) (hemisphereComplex (n:ℝ)) (crossEmbedding n)
lemma crossGeometricMap_boundary (n : ℕ) :
    (boundary (hemisphereComplex (n:ℝ))).comp (crossGeometricMap n) =
      (crossGeometricMap n).comp (boundary (cross n)) :=
  mapChains_boundary _ _ _ (crossEmbedding_face n)
lemma crossGeometricMap_augmentation (n : ℕ) :
    (augmentation (hemisphereComplex (n:ℝ))).comp (crossGeometricMap n) =
      augmentation (cross n) := mapChains_augmentation _ _ _ (crossEmbedding_face n)
lemma crossGeometricMap_degree (n d : ℕ) :
    degreeChains (cross n) d ≤ (degreeChains (hemisphereComplex (n:ℝ)) d).comap
      (crossGeometricMap n) := mapChains_degree _ _ _ (crossEmbedding_face n) d
lemma crossGeometricMap_norm (n : ℕ) :
    (normMap (hemisphereComplex (n:ℝ)) (Equiv.neg _)).comp (crossGeometricMap n) =
      (crossGeometricMap n).comp (normMap (cross n) flip) := by
  apply mapChains_norm _ _ flip (Equiv.neg _) (cross_flip n) (hemisphere_neg (n:ℝ))
  intro s hs x hx
  exact crossEmbedding_flip n x
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.Refinement
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
noncomputable def refinement (R : ℝ) : ℕ →
    Chain (hemisphereComplex R : PreAbstractSimplicialComplex E) →ₗ[F₂]
      Chain (hemisphereComplex R : PreAbstractSimplicialComplex E)
  | 0 => LinearMap.id
  | r+1 => (subdivMap (hemisphereComplex R) (hemisphereComplex R) barycenter).comp
      (refinement R r)
lemma refinement_boundary (R : ℝ) (r : ℕ) :
    (boundary (hemisphereComplex R : PreAbstractSimplicialComplex E)).comp (refinement R r) =
      (refinement R r).comp (boundary (hemisphereComplex R)) := by
  induction r with
  | zero => simp only [refinement, LinearMap.comp_id, LinearMap.id_comp]
  | succ r ih =>
    rw [refinement, ← LinearMap.comp_assoc, subdivMap_boundary _ _ _ (hemisphere_subdivision_carrier R),
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
lemma refinement_augmentation (R : ℝ) (r : ℕ) :
    (augmentation (hemisphereComplex R : PreAbstractSimplicialComplex E)).comp
      (refinement R r) = augmentation (hemisphereComplex R) := by
  induction r with
  | zero => simp only [refinement, LinearMap.comp_id]
  | succ r ih =>
    rw [refinement, ← LinearMap.comp_assoc,
      subdivMap_augmentation _ _ _ (hemisphere_subdivision_carrier R), ih]
lemma refinement_norm (R : ℝ) (r : ℕ) :
    (normMap (hemisphereComplex R : PreAbstractSimplicialComplex E) (Equiv.neg E)).comp
      (refinement R r) = (refinement R r).comp (normMap (hemisphereComplex R) (Equiv.neg E)) := by
  induction r with
  | zero => simp only [refinement, LinearMap.comp_id, LinearMap.id_comp]
  | succ r ih =>
    rw [refinement, ← LinearMap.comp_assoc,
      subdivMap_norm _ _ (Equiv.neg E) (Equiv.neg E) (hemisphere_neg R) (hemisphere_neg R)
        barycenter (barycenter_neg), LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
lemma refinement_degree (R : ℝ) (r d : ℕ) :
    degreeChains (hemisphereComplex R : PreAbstractSimplicialComplex E) d ≤
      (degreeChains (hemisphereComplex R) d).comap (refinement R r) := by
  induction r with
  | zero => intro c hc; exact hc
  | succ r ih =>
    intro c hc
    change subdivMap (hemisphereComplex R) (hemisphereComplex R) barycenter
      (refinement R r c) ∈ degreeChains (hemisphereComplex R) d
    exact subdivMap_degree (hemisphereComplex R : PreAbstractSimplicialComplex E)
      (hemisphereComplex R) barycenter d (ih hc)
lemma refinement_mesh (R : ℝ) (r n : ℕ) {c : Chain (hemisphereComplex R : PreAbstractSimplicialComplex E)}
    (hc : c ∈ degreeChains (hemisphereComplex R) n) {D : ℝ} (hD : 0 ≤ D)
    (hmesh : ∀ s ∈ c.support, ∀ x ∈ s.val, ∀ y ∈ s.val, dist x y ≤ D)
    {t : {s : Finset E // s ∈ hemisphereComplex R}}
    (ht : t ∈ (refinement R r c).support) :
    ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ (((n:ℝ)-1)/n)^r * D := by
  induction r generalizing t with
  | zero => simpa only [refinement, LinearMap.id_apply, pow_zero, one_mul] using hmesh t ht
  | succ r ih =>
    change t ∈ (subdivMap (hemisphereComplex R) (hemisphereComplex R) barycenter
      (refinement R r c)).support at ht
    obtain ⟨s,hs,hts⟩ := support_linearMap _ _ _ _ ht
    rw [subdivMap_simplex _ _ _ s.property] at hts
    have hdeg := refinement_degree R r n hc hs
    change s.val.card = n at hdeg
    have hn : 0 < n := hdeg ▸ s.property.1.card_pos
    have hfac : 0 ≤ ((n:ℝ)-1)/n := by
      have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (by linarith) (by positivity)
    have hh := subdivSimplex_mesh R s.val n (le_of_eq hdeg)
      ((((n:ℝ)-1)/n)^r * D) (mul_nonneg (pow_nonneg hfac _) hD) (ih hs) hts
    simpa only [pow_succ', mul_assoc] using hh
omit [DecidableEq E] in
lemma hemisphere_mesh_two (R : ℝ) {s : Finset E} (hs : s ∈ hemisphereComplex R)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ 2 := by
  obtain ⟨_, _, _, unit_norm⟩ := hs
  calc
    dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    _ ≤ 2 := by linarith [(unit_norm x hx).1, (unit_norm y hy).1]
lemma refinement_mesh_uniform (R : ℝ) (r n d : ℕ) (hd : d ≤ n)
    {c : Chain (hemisphereComplex R : PreAbstractSimplicialComplex E)}
    (hc : c ∈ degreeChains (hemisphereComplex R) d)
    {t : {s : Finset E // s ∈ hemisphereComplex R}}
    (ht : t ∈ (refinement R r c).support) :
    ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ (((n:ℝ)-1)/n)^r * 2 := by
  have hdeg := refinement_degree R r d hc ht
  have htpos := t.property.1.card_pos
  change t.val.card = d at hdeg
  have hdpos : 0 < d := hdeg ▸ htpos
  have hfac : 0 ≤ ((d:ℝ)-1)/d := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast hdpos
    exact div_nonneg (by linarith) (by positivity)
  have hm := refinement_mesh R r d hc (D := 2) (by norm_num)
    (fun simplex _ _ first_mem _ second_mem =>
      hemisphere_mesh_two R simplex.property first_mem second_mem) ht
  intro x hx y hy
  exact (hm x hx y hy).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hfac (barycenter_mesh_factor hdpos hd) r) (by norm_num))
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.MaxIndex
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
noncomputable def maxIndex {m : ℕ} [NeZero m] (g : Fin m → ℝ) : Fin m :=
  (Finset.exists_max_image Finset.univ g Finset.univ_nonempty).choose
lemma maxIndex_le {m : ℕ} [NeZero m] (g : Fin m → ℝ) (i : Fin m) :
    g i ≤ g (maxIndex g) :=
  (Finset.exists_max_image Finset.univ g Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)
noncomputable def peakIndex {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) : Fin m :=
  maxIndex (fun i => |y i|)
lemma peakIndex_neg {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) :
    peakIndex (-y) = peakIndex y := by
  unfold peakIndex
  congr 1
  ext i
  simp
lemma euclidean_norm_le_sum_abs {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ≤ ∑ i, |y i| := by
  have hy : y = ∑ i, EuclideanSpace.single i (y i) := by
    ext i
    simp
  calc
    ‖y‖ = ‖∑ i, EuclideanSpace.single i (y i)‖ := congrArg norm hy
    _ ≤ ∑ i, ‖EuclideanSpace.single i (y i)‖ := norm_sum_le _ _
    _ = ∑ i, |y i| := by simp
lemma peak_large {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ = 1) :
    (1:ℝ) / m ≤ |y (peakIndex y)| := by
  have h := euclidean_norm_le_sum_abs y
  rw [hy] at h
  have hsum : ∑ i : Fin m, |y i| ≤ (m:ℝ) * |y (peakIndex y)| := by
    calc
      ∑ i : Fin m, |y i| ≤ ∑ _ : Fin m, |y (peakIndex y)| :=
        Finset.sum_le_sum (fun i _ => maxIndex_le (fun j => |y j|) i)
      _ = _ := by simp
  exact (div_le_iff₀ (by exact_mod_cast NeZero.pos m)).mpr (by nlinarith)
noncomputable def sphereLabel {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) : SignedVertex :=
  ((peakIndex y).val, decide (y (peakIndex y) < 0))
lemma sphereLabel_bound {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) :
    (sphereLabel y).1 < m := (peakIndex y).isLt
lemma sphereLabel_neg {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ = 1) :
    sphereLabel (-y) = flip (sphereLabel y) := by
  have hpeak : y (peakIndex y) ≠ 0 := by
    have h := peak_large y hy
    have hm : (0:ℝ) < (1:ℝ)/m := div_pos zero_lt_one (by exact_mod_cast NeZero.pos m)
    intro he
    rw [he, abs_zero] at h
    linarith
  apply Prod.ext
  · simp only [sphereLabel, peakIndex_neg, flip_apply]
  · simp only [sphereLabel, peakIndex_neg, flip_apply, PiLp.neg_apply]
    by_cases h : y (peakIndex y) < 0
    · have h' : ¬ -y (peakIndex y) < 0 := by linarith
      simp [h,h']
    · have h' : -y (peakIndex y) < 0 := by rcases lt_or_gt_of_ne hpeak with hn | hp <;> linarith
      simp [h,h']
lemma sphereLabel_compatible {m : ℕ} [NeZero m]
    (y z : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hd : dist y z < (1:ℝ)/m) (hi : (sphereLabel y).1 = (sphereLabel z).1) :
    sphereLabel y = sphereLabel z := by
  have he : peakIndex y = peakIndex z := Fin.ext hi
  have hcoord : |y (peakIndex y) - z (peakIndex y)| ≤ dist y z := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le y z (peakIndex y)
  have hym := peak_large y hy
  have hzm := peak_large z hz
  rw [← he] at hzm
  apply Prod.ext hi
  change decide (y (peakIndex y) < 0) = decide (z (peakIndex z) < 0)
  rw [← he]
  congr 1
  apply propext
  constructor
  · intro hyneg
    by_contra hzneg
    have hzpos := le_of_not_gt hzneg
    rw [abs_of_neg hyneg] at hym
    rw [abs_of_nonpos (by linarith)] at hcoord
    linarith
  · intro hzneg
    by_contra hyneg
    have hypos := le_of_not_gt hyneg
    rw [abs_of_neg hzneg] at hzm
    rw [abs_of_nonneg (by linarith)] at hcoord
    linarith
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.FineCrossMap
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
open scoped RealInnerProductSpace
noncomputable def fineCrossMap (n r : ℕ) :
    Chain (cross n) →ₗ[F₂] Chain (hemisphereComplex (n:ℝ) :
      PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin n))) :=
  (refinement (n:ℝ) r).comp (crossGeometricMap n)
lemma fineCrossMap_boundary (n r : ℕ) :
    (boundary (hemisphereComplex (n:ℝ))).comp (fineCrossMap n r) =
      (fineCrossMap n r).comp (boundary (cross n)) := by
  rw [fineCrossMap, ← LinearMap.comp_assoc, refinement_boundary,
    LinearMap.comp_assoc, crossGeometricMap_boundary, ← LinearMap.comp_assoc]
lemma fineCrossMap_augmentation (n r : ℕ) :
    (augmentation (hemisphereComplex (n:ℝ))).comp (fineCrossMap n r) = augmentation (cross n) := by
  rw [fineCrossMap, ← LinearMap.comp_assoc, refinement_augmentation,
    crossGeometricMap_augmentation]
lemma fineCrossMap_norm (n r : ℕ) :
    (normMap (hemisphereComplex (n:ℝ)) (Equiv.neg _)).comp (fineCrossMap n r) =
      (fineCrossMap n r).comp (normMap (cross n) flip) := by
  rw [fineCrossMap, ← LinearMap.comp_assoc, refinement_norm,
    LinearMap.comp_assoc, crossGeometricMap_norm, ← LinearMap.comp_assoc]
lemma fineCrossMap_degree (n r d : ℕ) :
    degreeChains (cross n) d ≤ (degreeChains (hemisphereComplex (n:ℝ)) d).comap
      (fineCrossMap n r) := by
  intro c hc
  change refinement (n:ℝ) r (crossGeometricMap n c) ∈ degreeChains (hemisphereComplex (n:ℝ)) d
  exact refinement_degree (E := EuclideanSpace ℝ (Fin n)) (n:ℝ) r d
    (crossGeometricMap_degree n d hc)
lemma fineCrossMap_simplex_mesh (n r : ℕ) {s : Finset SignedVertex} (hs : s ∈ cross n)
    {t : {s : Finset (EuclideanSpace ℝ (Fin n)) // s ∈ hemisphereComplex (n:ℝ)}}
    (ht : t ∈ (fineCrossMap n r (simplex (cross n) s)).support) :
    ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ (((n:ℝ)-1)/n)^r * 2 := by
  apply refinement_mesh_uniform (n:ℝ) r n s.card (cross_card n s hs)
    (crossGeometricMap_degree n s.card (simplex_mem_degree _ hs)) ht
def annulus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (1:ℝ)/n ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
lemma annulus_compact (n : ℕ) : IsCompact (annulus n) := by
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
lemma hemisphere_vertex_annulus (n : ℕ) (hn : 0 < n)
    {s : Finset (EuclideanSpace ℝ (Fin n))} (hs : s ∈ hemisphereComplex (n:ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) : x ∈ annulus n := by
  obtain ⟨_,w,hw,hh⟩ := hs
  refine ⟨?_,(hh x hx).1⟩
  apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
  have h := real_inner_le_norm w x
  rw [(hh x hx).2] at h
  calc
    1 ≤ ‖w‖ * ‖x‖ := h
    _ ≤ (n:ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg x)
    _ = ‖x‖ * (n:ℝ) := mul_comm _ _
lemma annular_odd_dimension_bound (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hg : ContinuousOn g (annulus n)) (hgn : ∀ x ∈ annulus n, ‖g x‖ = 1)
    (hgo : ∀ x ∈ annulus n, g (-x) = -g x) : n ≤ m := by
  classical
  let : NeZero m := ⟨by omega⟩
  have hunif := (annulus_compact n).uniformContinuousOn_of_continuous hg
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hunif ((1:ℝ)/m)
    (div_pos zero_lt_one (by exact_mod_cast hm))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : ((n:ℝ)-1)/n < 1 := (div_lt_one hn').mpr (by linarith)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < δ/2 by linarith) hq
  have hmeshδ : (((n:ℝ)-1)/n)^r * 2 < δ := by linarith
  let K : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin n)) := hemisphereComplex (n:ℝ)
  let f : EuclideanSpace ℝ (Fin n) → SignedVertex := fun x => sphereLabel (g x)
  let U : Chain K →ₗ[F₂] Chain (cross m) := mapChains K (cross m) f
  let T : Chain (cross n) →ₗ[F₂] Chain (cross m) := U.comp (fineCrossMap n r)
  have hfine (s : Finset SignedVertex) (hs : s ∈ cross n)
      (t : {s : Finset (EuclideanSpace ℝ (Fin n)) // s ∈ K})
      (ht : t ∈ (fineCrossMap n r (simplex (cross n) s)).support) : t.val.image f ∈ cross m := by
    refine ⟨t.property.1.image _, ?_, ?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact sphereLabel_bound (g x)
    · intro v hv w hw he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      have hxa := hemisphere_vertex_annulus n hn t.property hx
      have hya := hemisphere_vertex_annulus n hn t.property hy
      apply sphereLabel_compatible (g x) (g y) (hgn x hxa) (hgn y hya) _ he
      exact hclose x hxa y hya ((fineCrossMap_simplex_mesh n r hs ht x hx y hy).trans_lt hmeshδ)
  have hdb : (boundary (cross m)).comp T = T.comp (boundary (cross n)) := by
    apply Finsupp.lhom_ext
    intro s a
    have hh : boundary (cross m) (T (simplex (cross n) s.val)) =
        T (boundary (cross n) (simplex (cross n) s.val)) := by
      change boundary (cross m) (mapChains K (cross m) f
        (fineCrossMap n r (simplex (cross n) s.val))) = _
      rw [mapChains_boundary_of_support K (cross m) f _ (hfine s.val s.property)]
      have hb := LinearMap.congr_fun (fineCrossMap_boundary n r) (simplex (cross n) s.val)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hb
      rw [hb]
      rfl
    rw [simplex_of_mem (cross n) s.property] at hh
    have ha : Finsupp.single s a = a • Finsupp.single s (1:F₂) := by simp
    simp only [LinearMap.comp_apply, ha, map_smul, hh]
  have haug : (augmentation (cross m)).comp T = augmentation (cross n) := by
    apply Finsupp.lhom_ext
    intro s a
    have hh : augmentation (cross m) (T (simplex (cross n) s.val)) =
        augmentation (cross n) (simplex (cross n) s.val) := by
      change augmentation (cross m) (mapChains K (cross m) f
        (fineCrossMap n r (simplex (cross n) s.val))) = _
      rw [mapChains_augmentation_of_support K (cross m) f _ (hfine s.val s.property)]
      exact LinearMap.congr_fun (fineCrossMap_augmentation n r) _
    rw [simplex_of_mem (cross n) s.property] at hh
    have ha : Finsupp.single s a = a • Finsupp.single s (1:F₂) := by simp
    simp only [LinearMap.comp_apply, ha, map_smul, hh]
  have hnorm : (normMap (cross m) flip).comp T = T.comp (normMap (cross n) flip) := by
    have hu : (normMap (cross m) flip).comp U = U.comp (normMap K (Equiv.neg _)) := by
      apply mapChains_norm K (cross m) (Equiv.neg _) flip
        (hemisphere_neg (n:ℝ)) (cross_flip m) f
      intro s hs x hx
      have hxa := hemisphere_vertex_annulus n hn hs hx
      change sphereLabel (g (-x)) = flip (sphereLabel (g x))
      rw [hgo x hxa, sphereLabel_neg _ (hgn x hxa)]
    change (normMap (cross m) flip).comp (U.comp (fineCrossMap n r)) =
      (U.comp (fineCrossMap n r)).comp (normMap (cross n) flip)
    rw [← LinearMap.comp_assoc, hu, LinearMap.comp_assoc,
      fineCrossMap_norm, ← LinearMap.comp_assoc]
  apply cross_chain_dimension_bound n m T hdb hnorm haug
  intro d c hc
  change mapChains K (cross m) f (fineCrossMap n r c) ∈ degreeChains (cross m) d
  exact mapChains_degree_all K (cross m) f d (fineCrossMap_degree n r d hc)
end BorsukNine.SimplicialChains
end OAI
end

-- OAI.Geometry.Borsuk.Simplicial.UnitRadial
noncomputable section
namespace OAI
namespace BorsukNine.SimplicialChains
open Finset
open scoped RealInnerProductSpace
noncomputable def unitRadial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  ‖x‖⁻¹ • x
lemma unitRadial_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖unitRadial x‖ = 1 := by
  rw [unitRadial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
lemma unitRadial_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    unitRadial (-x) = -unitRadial x := by simp [unitRadial]
lemma unitRadial_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : ∀ x ∈ S, x ≠ 0) : ContinuousOn unitRadial S := by
  exact (continuous_norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hS x hx))).smul
    continuous_id.continuousOn
lemma odd_sphere_dimension_bound (n m : ℕ) (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ContinuousOn f {x | ‖x‖ = 1}) (hfn : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1)
    (hfo : ∀ x, ‖x‖ = 1 → f (-x) = -f x) : n ≤ m := by
  by_cases hm : 0 < m
  · have ha : ∀ x ∈ annulus n, x ≠ 0 := by
      intro x hx hzero
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hp : (0:ℝ) < 1/(n:ℝ) := div_pos zero_lt_one hn'
      simp only [annulus, Set.mem_ofPred_eq, hzero, norm_zero] at hx
      linarith [hx.1]
    apply annular_odd_dimension_bound n m hn hm (fun x => f (unitRadial x))
    · exact hf.comp (unitRadial_continuousOn ha) (fun x hx => unitRadial_norm (ha x hx))
    · intro x hx
      exact hfn _ (unitRadial_norm (ha x hx))
    · intro x hx
      rw [unitRadial_neg, hfo _ (unitRadial_norm (ha x hx))]
  · have hm0 : m = 0 := by omega
    subst m
    let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0,hn⟩ 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hzero : f x = 0 := Subsingleton.elim _ _
    have hh := hfn x hx
    rw [hzero, norm_zero] at hh
    exact False.elim (zero_ne_one hh)
end BorsukNine.SimplicialChains
end OAI
end

-- DistinctDistances.OAIInterface.Borsuk
noncomputable section
namespace DistinctDistances.OAIInterface
theorem odd_sphere_dimension_bound (n m : ℕ) (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ContinuousOn f {x | ‖x‖ = 1}) (hfn : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1)
    (hfo : ∀ x, ‖x‖ = 1 → f (-x) = -f x) : n ≤ m := by
  exact OAI.BorsukNine.SimplicialChains.odd_sphere_dimension_bound n m hn f hf hfn hfo
end DistinctDistances.OAIInterface
end

-- DistinctDistances.TrackC.BisectionBalance
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
noncomputable def bisectionImbalance (d m : ℕ) (S : Fin m → Finset (E d))
    (L : E d → E (m+1) →L[ℝ] ℝ) (n : ℕ) (c : E (m+1)) : E m :=
  WithLp.toLp 2 (fun j => ∑ x ∈ S j, softSign (((n+1 : ℕ) : ℝ) * L x c))
theorem bisectionImbalance_continuous (d m : ℕ) (S : Fin m → Finset (E d))
    (L : E d → E (m+1) →L[ℝ] ℝ) (n : ℕ) :
    Continuous (bisectionImbalance d m S L n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
  apply continuous_pi
  intro j
  exact continuous_finsetSum (S j) (fun x hx =>
    softSign_continuous.comp (continuous_const.mul (L x).continuous))
theorem bisectionImbalance_neg (d m : ℕ) (S : Fin m → Finset (E d))
    (L : E d → E (m+1) →L[ℝ] ℝ) (n : ℕ) (c : E (m+1)) :
    bisectionImbalance d m S L n (-c) = -bisectionImbalance d m S L n c := by
  ext j
  simp [bisectionImbalance, mul_neg, Finset.sum_neg_distrib]
theorem bisection_zero_imbalance (d m : ℕ) (S : Fin m → Finset (E d))
    (L : E d → E (m+1) →L[ℝ] ℝ) (n : ℕ) :
    ∃ c : E (m+1), ‖c‖ = 1 ∧ bisectionImbalance d m S L n c = 0 := by
  classical
  let H := bisectionImbalance d m S L n
  by_contra! hno
  have hnzero : ∀ c : E (m+1), ‖c‖ = 1 → H c ≠ 0 := hno
  let f : E (m+1) → E m := fun c => OAI.BorsukNine.SimplicialChains.unitRadial (H c)
  have hdim : m+1 ≤ m := DistinctDistances.OAIInterface.odd_sphere_dimension_bound
    (m+1) m (by omega) f
    ((OAI.BorsukNine.SimplicialChains.unitRadial_continuousOn
      (S := {z : E m | z ≠ 0}) (fun z hz => hz)).comp
      (bisectionImbalance_continuous d m S L n).continuousOn
      (fun c hc => hnzero c hc))
    (fun c hc => OAI.BorsukNine.SimplicialChains.unitRadial_norm (hnzero c hc))
    (by
      intro c hc
      change OAI.BorsukNine.SimplicialChains.unitRadial (H (-c)) =
        -OAI.BorsukNine.SimplicialChains.unitRadial (H c)
      rw [show H (-c) = -H c from bisectionImbalance_neg d m S L n c]
      exact OAI.BorsukNine.SimplicialChains.unitRadial_neg (H c))
  omega
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.BisectionLimit
noncomputable section
open Filter
open scoped Topology BigOperators
namespace DistinctDistances.TrackC
theorem bisection_positive_softSign_limit (a : ℕ → ℝ) (A : ℝ) (hA : 0 < A)
    (ha : Tendsto a atTop (𝓝 A)) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Tendsto (fun n => softSign (((φ n + 1 : ℕ) : ℝ) * a n)) atTop (𝓝 (1 : ℝ)) := by
  have hcast : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hn : Tendsto (fun n => ((φ n + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa using tendsto_atTop_add_const_right atTop (1 : ℝ) hcast
  exact tendsto_softSign_atTop.comp (hn.atTop_mul_pos hA ha)
theorem bisection_linear_family (d m : ℕ) (S : Fin m → Finset (E d))
    (L : E d → E (m+1) →L[ℝ] ℝ) :
    ∃ c : E (m+1), ‖c‖ = 1 ∧ ∀ j : Fin m,
      (((S j).filter (fun x => 0 < L x c)).card : ℝ) ≤ (S j).card / 2 ∧
      (((S j).filter (fun x => L x c < 0)).card : ℝ) ≤ (S j).card / 2 := by
  classical
  choose c hcNorm hcZero using bisection_zero_imbalance d m S L
  have hmember (n : ℕ) : c n ∈ Metric.sphere (0 : E (m+1)) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hcNorm n
  obtain ⟨a, haSphere, φ, hφ, ha⟩ :=
    (isCompact_sphere (0 : E (m+1)) 1).isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall hmember)
  have haNorm : ‖a‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using haSphere
  refine ⟨a, haNorm, ?_⟩
  intro j
  let w := fun n x => softSign (((φ n + 1 : ℕ) : ℝ) * L x (c (φ n)))
  have hbal (n : ℕ) : ∑ x ∈ S j, w n x = 0 := by
    have h := congrArg (fun z : E m => z j) (hcZero (φ n))
    simpa [w, bisectionImbalance] using h
  have hvalue (x : E d) : Tendsto (fun n => L x (c (φ n))) atTop (𝓝 (L x a)) :=
    (L x).continuous.continuousAt.tendsto.comp ha
  constructor
  · apply bisection_subset_half d (S j) ((S j).filter (fun x => 0 < L x a))
      (Finset.filter_subset _ _) w hbal
    · intro n x hx
      exact neg_one_le_softSign _
    · intro x hx
      exact bisection_positive_softSign_limit _ _ (Finset.mem_filter.mp hx).2 (hvalue x) φ hφ
  · apply bisection_subset_half d (S j) ((S j).filter (fun x => L x a < 0))
      (Finset.filter_subset _ _) (fun n x => -w n x)
    · intro n
      simpa only [Finset.sum_neg_distrib, hbal, neg_zero]
    · intro n x hx
      exact neg_le_neg (softSign_le_one _)
    · intro x hx
      have h := bisection_positive_softSign_limit
        (fun n => -L x (c (φ n))) (-L x a) (neg_pos.mpr (Finset.mem_filter.mp hx).2)
        (hvalue x).neg φ hφ
      simpa [w, mul_neg] using h
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.BisectionPolynomial
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
theorem polynomial_bisection_construct (d : ℕ) (S : Finset (Finset (E d))) (D : ℕ)
    (hD : S.card < Nat.choose (D+d) d) :
    ∃ f : Poly d, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ X ∈ S,
      ((X.filter (fun x => 0 < evalR f x)).card : ℝ) ≤ (X.card : ℝ) / 2 ∧
      ((X.filter (fun x => evalR f x < 0)).card : ℝ) ≤ (X.card : ℝ) / 2 := by
  classical
  obtain ⟨F, hF, hdegree⟩ := bisection_polynomial_embedding d S.card D hD
  let L := fun x : E d =>
    ((MvPolynomial.aeval x).toLinearMap.comp F).toContinuousLinearMap
  let family : Fin S.card → Finset (E d) := fun j => (S.equivFin.symm j).val
  obtain ⟨c, hc, hsign⟩ := bisection_linear_family d S.card family L
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc
    norm_num at hc
  have hf0 : F c ≠ 0 := by
    intro hz
    apply hc0
    exact hF (by simpa using hz)
  have heval (x : E d) : L x c = evalR (F c) x := by
    change MvPolynomial.aeval x (F c) = MvPolynomial.eval x (F c)
    simp [MvPolynomial.aeval_def]
  refine ⟨F c, hf0, hdegree c, ?_⟩
  intro X hX
  let j := S.equivFin ⟨X, hX⟩
  have hj : family j = X := by simp [family, j]
  have h := hsign j
  rw [hj] at h
  simpa only [heval] using h
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionIteration
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
theorem iterated_sign_bisection (d : ℕ) (hd : 1 ≤ d) (S : Finset (E d)) (J : ℕ) :
    ∃ fs : List (Poly d), fs.length = J ∧ fs.prod ≠ 0 ∧
      fs.prod.totalDegree ≤ ∑ j ∈ Finset.range J, d * 2^(j/d+1) ∧
      ∀ σ : Fin fs.length → Bool,
        ((pointsIn S (factorSignCell fs σ)).card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ)^J := by
  classical
  induction J with
  | zero =>
    refine ⟨[], rfl, by simp, by simp, ?_⟩
    intro σ
    simp [pointsIn]
  | succ J ih =>
    obtain ⟨fs, hlen, hprod, hdegree, hcount⟩ := ih
    let family : Finset (Finset (E d)) :=
      Finset.univ.image (fun σ : Fin fs.length → Bool => pointsIn S (factorSignCell fs σ))
    have hfamily : family.card ≤ 2^J := by
      have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin fs.length → Bool)))
        (f := fun σ => pointsIn S (factorSignCell fs σ))
      simpa [family, hlen] using h
    have hdim : family.card < Nat.choose (d * 2^(J/d+1)+d) d :=
      hfamily.trans_lt (bisection_level_dimension d J hd)
    obtain ⟨f, hf0, hfdegree, hfcount⟩ :=
      polynomial_bisection_construct d family (d * 2^(J/d+1)) hdim
    refine ⟨f::fs, by simp [hlen], by simpa using mul_ne_zero hf0 hprod, ?_, ?_⟩
    · calc
        (f::fs).prod.totalDegree ≤ f.totalDegree + fs.prod.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ d * 2^(J/d+1) + ∑ j ∈ Finset.range J, d * 2^(j/d+1) := Nat.add_le_add hfdegree hdegree
        _ = ∑ j ∈ Finset.range (J+1), d * 2^(j/d+1) := by rw [Finset.sum_range_succ]; omega
    · intro σ
      let τ : Fin fs.length → Bool := fun i => σ i.succ
      let X := pointsIn S (factorSignCell fs τ)
      have hX : X ∈ family := Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩
      have hhalf := hfcount X hX
      have hold : (X.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ)^J := hcount τ
      have hsmall : (X.card : ℝ) / 2 ≤ (S.card : ℝ) / (2 : ℝ)^(J+1) := by
        have h := div_le_div_of_nonneg_right hold (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [pow_succ, div_div] using h
      have hset : pointsIn S (factorSignCell (f::fs) σ) =
          if σ 0 then X.filter (fun x => 0 < evalR f x) else X.filter (fun x => evalR f x < 0) := by
        ext x
        cases hσ : σ 0 <;>
          simp [pointsIn, factorSignCell_cons, X, τ, hσ, and_assoc, and_comm, and_left_comm]
      rw [hset]
      cases hσ : σ 0
      · simpa [hσ] using hhalf.2.trans hsmall
      · simpa [hσ] using hhalf.1.trans hsmall
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionConstruction
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
theorem sign_partition_construction (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset (E d)) (r : ℕ), 1 ≤ r →
      ∃ (fs : List (Poly d)) (cells : Finset (Set (E d))),
        fs.prod ≠ 0 ∧ (fs.prod.totalDegree : ℝ) ≤ C*r ∧
        (cells.card : ℝ) ≤ C*(r : ℝ)^d ∧
        (∀ R ∈ cells, (∃ σ, R = factorSignCell fs σ) ∧ IsOpen R ∧
          ((pointsIn S R).card : ℝ) ≤ C*S.card/(r : ℝ)^d) ∧
        (∀ R ∈ cells, ∀ R' ∈ cells, R ≠ R' → Disjoint R R') ∧
        (⋃ R ∈ cells, R) = (zeroSet fs.prod)ᶜ := by
  classical
  let C : ℝ := 8*(d : ℝ)^2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 < C := by dsimp [C]; positivity
  have hC2 : (2 : ℝ) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro S r hr
  let J := partitionLevelCount d r
  obtain ⟨fs, hlen, hf0, hdegree, hcount⟩ := iterated_sign_bisection d hd S J
  have hscale := partitionLevelCount_bounds d r hd hr
  let cells := factorSignCells fs
  have hdegnat : fs.prod.totalDegree ≤ 8*d^2*r := by
    have hsum := bisection_degree_sum_bound d J hd
    have hpow : 2^(J/d) ≤ 2*r := hscale.2.2
    have h := hdegree.trans (hsum.trans (Nat.mul_le_mul_left (4*d^2) hpow))
    have heq : 4*d^2*(2*r) = 8*d^2*r := by ring
    simpa only [heq] using h
  have hdeg : (fs.prod.totalDegree : ℝ) ≤ C*r := by
    dsimp [C]
    exact_mod_cast hdegnat
  have hcellnat : cells.card ≤ 2*r^d :=
    (factorSignCells_card fs).trans (by simpa [hlen] using hscale.2.1)
  have hcells : (cells.card : ℝ) ≤ C*(r : ℝ)^d := by
    have hsmall : (cells.card : ℝ) ≤ 2*(r : ℝ)^d := by exact_mod_cast hcellnat
    exact hsmall.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  refine ⟨fs, cells, hf0, hdeg, hcells, ?_, ?_, factorSignCells_cover fs⟩
  · intro R hR
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hR
    refine ⟨⟨σ, rfl⟩, factorSignCell_open fs σ, ?_⟩
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hden : (r : ℝ)^d ≤ (2 : ℝ)^J := by exact_mod_cast hscale.1.le
    have hsmall : (S.card : ℝ)/(2 : ℝ)^J ≤ (S.card : ℝ)/(r : ℝ)^d :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hbig : (S.card : ℝ)/(r : ℝ)^d ≤ C*S.card/(r : ℝ)^d := by
      have hc1 : (1 : ℝ) ≤ C := by linarith
      have h := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ S.card/(r : ℝ)^d) hc1
      simpa only [mul_div_assoc] using h
    exact (hcount σ).trans (hsmall.trans hbig)
  · intro R hR R' hR' hne
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hR'
    apply factorSignCell_disjoint
    intro hστ
    exact hne (congrArg (factorSignCell fs) hστ)
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionTheorem
noncomputable section
open Classical
namespace DistinctDistances.TrackC
theorem partition_dimension_construct (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset (E d)) (r : ℕ), 1 ≤ r →
      ∃ (fs : List (Poly d)) (cells : Finset (Set (E d))),
        fs.prod ≠ 0 ∧ (fs.prod.totalDegree : ℝ) ≤ C*r ∧
        (cells.card : ℝ) ≤ C*(r : ℝ)^d ∧
        (∀ R ∈ cells, (∃ σ, R = factorSignCell fs σ) ∧ IsOpen R ∧
          ((pointsIn S R).card : ℝ) ≤ C*S.card/(r : ℝ)^d) ∧
        (∀ R ∈ cells, ∀ R' ∈ cells, R ≠ R' → Disjoint R R') ∧
        (⋃ R ∈ cells, R) = (zeroSet fs.prod)ᶜ ∧
        (∀ l : Line d, ¬ onPolynomial fs.prod l →
          (cells.filter (fun R => (R ∩ (l.1 : Set (E d))).Nonempty)).card ≤
            fs.prod.totalDegree+1) := by
  obtain ⟨C, hC, hpartition⟩ := sign_partition_construction d hd
  refine ⟨C, hC, ?_⟩
  intro S r hr
  obtain ⟨fs, cells, hf0, hdegree, hcard, hcells, hdisj, hcover⟩ := hpartition S r hr
  refine ⟨fs, cells, hf0, hdegree, hcard, hcells, hdisj, hcover, ?_⟩
  intro l hn
  exact partition_line_crossing d fs cells (fun R hR => (hcells R hR).1) hdisj l hn
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.CPolynomialAux
noncomputable section
open scoped BigOperators
open Classical
namespace DistinctDistances.TrackC
private noncomputable def affineFlatBase {n k : ℕ} (h : Flat n k) : E n :=
  h.2.1.choose
private theorem affineFlatBase_mem {n k : ℕ} (h : Flat n k) : affineFlatBase h ∈ h.1 :=
  h.2.1.choose_spec
private noncomputable def affineFlatCoordinates {n k : ℕ} (h : Flat n k) :
    (Fin k → ℝ) ≃ₗ[ℝ] h.1.direction :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa [h.2.2]))
private noncomputable def affineFlatLinearPart {n k : ℕ} (h : Flat n k) :
    (Fin k → ℝ) →ₗ[ℝ] E n :=
  h.1.direction.subtype.comp (affineFlatCoordinates h).toLinearMap
private theorem affineFlatLinearPart_sum {n k : ℕ} (h : Flat n k) (y : Fin k → ℝ) :
    affineFlatLinearPart h y =
      ∑ j : Fin k, y j • affineFlatLinearPart h (Pi.single j 1) := by
  have hy : y = ∑ j : Fin k, y j • (Pi.single j (1 : ℝ)) := pi_eq_sum_univ' y
  calc
    affineFlatLinearPart h y =
        affineFlatLinearPart h (∑ j : Fin k, y j • Pi.single j 1) := congrArg _ hy
    _ = ∑ j : Fin k, y j • affineFlatLinearPart h (Pi.single j 1) := by
      rw [map_sum]
      simp only [map_smul]
private noncomputable def affineFlatSubstitution {n k : ℕ} (h : Flat n k) :
    Fin n → Poly k := fun i =>
      MvPolynomial.C (affineFlatBase h i) +
        ∑ j : Fin k,
          MvPolynomial.X j * MvPolynomial.C (affineFlatLinearPart h (Pi.single j 1) i)
private theorem affineFlatSubstitution_degree {n k : ℕ} (h : Flat n k) (i : Fin n) :
    (affineFlatSubstitution h i).totalDegree ≤ 1 := by
  unfold affineFlatSubstitution
  have hsum :
      (∑ j : Fin k,
        MvPolynomial.X j * MvPolynomial.C (affineFlatLinearPart h (Pi.single j 1) i)).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    calc
      (MvPolynomial.X j * MvPolynomial.C (affineFlatLinearPart h (Pi.single j 1) i)).totalDegree ≤
          (MvPolynomial.X j).totalDegree +
            (MvPolynomial.C (affineFlatLinearPart h (Pi.single j 1) i)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = 1 := by simp
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) hsum)
private theorem affineSubstitution_monomial_degree_le {n k : ℕ}
    (g : Fin n → Poly k) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (s : Fin n →₀ ℕ) (a : ℝ) :
    (MvPolynomial.aeval g (MvPolynomial.monomial s a)).totalDegree ≤ s.sum (fun _ e => e) := by
  rw [MvPolynomial.aeval_monomial]
  have hconst : (algebraMap ℝ (Poly k) a).totalDegree = 0 := by simp
  calc
    (algebraMap ℝ (Poly k) a * s.prod (fun i e => g i ^ e)).totalDegree ≤
        (algebraMap ℝ (Poly k) a).totalDegree +
          (s.prod (fun i e => g i ^ e)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i ∈ s.support, s i := by
      rw [hconst, zero_add]
      calc
        (s.prod (fun i e => g i ^ e)).totalDegree ≤
            ∑ i ∈ s.support, (g i ^ s i).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i ∈ s.support, s i := by
          apply Finset.sum_le_sum
          intro i hi
          calc
            (g i ^ s i).totalDegree ≤ s i * (g i).totalDegree :=
              MvPolynomial.totalDegree_pow (g i) (s i)
            _ ≤ s i := by simpa using Nat.mul_le_mul_left (s i) (hg i)
    _ = s.sum (fun _ e => e) := rfl
set_option maxHeartbeats 500000 in
private theorem affineSubstitution_totalDegree_le {n k : ℕ} (g : Fin n → Poly k)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (f : Poly n) :
    (MvPolynomial.aeval g f).totalDegree ≤ f.totalDegree := by
  classical
  have hsum : MvPolynomial.aeval g f =
      ∑ s ∈ f.support, MvPolynomial.aeval g (MvPolynomial.monomial s (f.coeff s)) := by
    calc
      MvPolynomial.aeval g f =
          MvPolynomial.aeval g (∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s)) :=
        congrArg (MvPolynomial.aeval g) (MvPolynomial.as_sum f)
      _ = ∑ s ∈ f.support, MvPolynomial.aeval g (MvPolynomial.monomial s (f.coeff s)) :=
        map_sum (MvPolynomial.aeval g) (fun s => MvPolynomial.monomial s (f.coeff s)) f.support
  rw [hsum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  exact (affineSubstitution_monomial_degree_le g hg s (f.coeff s)).trans
    (MvPolynomial.le_totalDegree hs)
private theorem affineFlatSubstitution_eval {n k : ℕ} (h : Flat n k) (f : Poly n)
    (y : Fin k → ℝ) :
    MvPolynomial.eval y (MvPolynomial.aeval (affineFlatSubstitution h) f) =
      evalR f (affineFlatBase h + affineFlatLinearPart h y) := by
  classical
  rw [MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval y).comp (algebraMap ℝ (Poly k)) = RingHom.id ℝ := by
    ext a
    simp
  rw [hcoeff]
  change MvPolynomial.eval₂ (RingHom.id ℝ)
      (fun i => MvPolynomial.eval y (affineFlatSubstitution h i)) f = _
  have hvars :
      (fun i => MvPolynomial.eval y (affineFlatSubstitution h i)) =
        (fun i => (affineFlatBase h + affineFlatLinearPart h y) i) := by
    funext i
    rw [affineFlatSubstitution]
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [affineFlatLinearPart_sum]
    simp [PiLp.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hvars]
  rfl
private noncomputable def affineFlatRestriction {n k : ℕ} (h : Flat n k) :
    Poly n →ₗ[ℝ] Poly k :=
  (MvPolynomial.aeval (affineFlatSubstitution h)).toLinearMap
private noncomputable def affineFlatRestrictionBounded {n k D : ℕ} (h : Flat n k) :
    OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℝ) D →ₗ[ℝ]
      OAI.QuarticPowerFree.totalSpace (σ := Fin k) (K := ℝ) D := by
  let L := affineFlatRestriction h
  exact (L.domRestrict (OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℝ) D)).codRestrict
    (OAI.QuarticPowerFree.totalSpace (σ := Fin k) (K := ℝ) D)
    (fun p => OAI.QuarticPowerFree.mem_totalSpace.mpr <|
      (affineSubstitution_totalDegree_le (affineFlatSubstitution h)
        (affineFlatSubstitution_degree h) p.1).trans
          (OAI.QuarticPowerFree.mem_totalSpace.mp p.2))
private noncomputable def affineFlatRestrictionFamily {n k D : ℕ}
    (H : Finset (Flat n k)) :
    OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℝ) D →ₗ[ℝ]
      (∀ h : {h // h ∈ H}, OAI.QuarticPowerFree.totalSpace (σ := Fin k) (K := ℝ) D) :=
    LinearMap.pi (fun h => affineFlatRestrictionBounded h.1)
theorem flatInterpolationAux {n k D : ℕ} (H : Finset (Flat n k))
    (hsize : H.card * Nat.choose (D + k) k < Nat.choose (D + n) n) :
    ∃ f : Poly n, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ h ∈ H, onPolynomial f h := by
  classical
  let V := OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℝ) D
  let W := OAI.QuarticPowerFree.totalSpace (σ := Fin k) (K := ℝ) D
  letI : Module.Finite ℝ V := OAI.QuarticPowerFree.totalSpace_finite D
  letI : Module.Finite ℝ W := OAI.QuarticPowerFree.totalSpace_finite D
  letI : Fintype {h // h ∈ H} := Finset.Subtype.fintype H
  letI : ∀ h : {h // h ∈ H}, Module.Free ℝ W := fun _ => Module.Free.of_divisionRing ℝ W
  letI : ∀ h : {h // h ∈ H}, Module.Finite ℝ W := fun _ => OAI.QuarticPowerFree.totalSpace_finite D
  letI : Module.Finite ℝ (∀ h : {h // h ∈ H}, W) := by infer_instance
  let F := affineFlatRestrictionFamily H (D := D)
  have hdimV : Module.finrank ℝ V = Nat.choose (D + n) n := by
    exact OAI.QuarticPowerFree.totalSpace_finrank D
  have hdimW : Module.finrank ℝ (∀ h : {h // h ∈ H}, W) =
      H.card * Nat.choose (D + k) k := by
    rw [Module.finrank_pi_fintype]
    simp [W, OAI.QuarticPowerFree.totalSpace_finrank, Fintype.card_coe]
  have hdim : Module.finrank ℝ (∀ h : {h // h ∈ H}, W) < Module.finrank ℝ V := by
    rw [hdimW, hdimV]
    exact hsize
  have hker : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨q, hqmem, hqne⟩ := (LinearMap.ker F).ne_bot_iff.mp hker
  have hzero : F q = 0 := LinearMap.mem_ker.mp hqmem
  have hpoly : (q : Poly n) ≠ 0 := by
    intro hq0
    apply hqne
    apply Subtype.ext
    exact hq0
  have hdeg : (q : Poly n).totalDegree ≤ D :=
    OAI.QuarticPowerFree.mem_totalSpace.mp q.property
  refine ⟨q, hpoly, hdeg, ?_⟩
  intro h hh x hx
  let hv : h.1.direction :=
    ⟨x -ᵥ affineFlatBase h, AffineSubspace.vsub_mem_direction hx (affineFlatBase_mem h)⟩
  let y : Fin k → ℝ := affineFlatCoordinates h |>.symm hv
  have hlinear : affineFlatLinearPart h y = x -ᵥ affineFlatBase h := by
    simp [affineFlatLinearPart, y, hv]
  have hpoint : x = affineFlatBase h + affineFlatLinearPart h y := by
    have hxv : (x -ᵥ affineFlatBase h) +ᵥ affineFlatBase h = x := vsub_vadd x _
    rw [← hlinear] at hxv
    calc
      x = affineFlatLinearPart h y +ᵥ affineFlatBase h := hxv.symm
      _ = affineFlatBase h + affineFlatLinearPart h y := by
        simp [PiLp.add_apply, add_comm]
  have hcoord : affineFlatRestrictionBounded h q = 0 := congrFun hzero ⟨h, hh⟩
  have hrestrict : affineFlatRestriction h (q : Poly n) = 0 := by
    have hv := congrArg Subtype.val hcoord
    simpa [affineFlatRestrictionBounded, affineFlatRestriction] using hv
  have hvalue : evalR (q : Poly n) (affineFlatBase h + affineFlatLinearPart h y) = 0 := by
    have hrestrict' : MvPolynomial.aeval (affineFlatSubstitution h) (q : Poly n) = 0 := by
      exact hrestrict
    have heval : MvPolynomial.eval y (MvPolynomial.aeval (affineFlatSubstitution h) (q : Poly n)) = 0 := by
      rw [hrestrict']
      simp
    rw [← affineFlatSubstitution_eval h (q : Poly n) y]
    exact heval
  simpa [hpoint] using hvalue
end DistinctDistances.TrackC
end

-- DistinctDistances.Bridges.RealLineLift
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
theorem cplx_injective {n : ℕ} : Function.Injective (cplx : RPoint n → Point n) := by
  intro x y he
  ext i
  exact Complex.ofReal_injective (congrFun he i)
theorem cplx_add {n : ℕ} (x y : RPoint n) : cplx (x + y) = cplx x + cplx y := by
  funext i
  simp [cplx]
theorem cplx_smul {n : ℕ} (r : ℝ) (x : RPoint n) : cplx (r • x) = (r : ℂ) • cplx x := by
  funext i
  simp [cplx]
theorem realLine_parameters (l : TrackC.Line 3) :
    ∃ a v : RPoint 3, v ≠ 0 ∧
      (l.val : Set (RPoint 3)) = {x | ∃ t : ℝ, x = a + t • v} := by
  classical
  obtain ⟨a, ha⟩ := l.property.1
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one
    (R := ℝ) (M := l.val.direction) l.property.2
  let w : l.val.direction := e 1
  have hw : w ≠ 0 := by
    intro hz
    exact one_ne_zero (e.injective (hz.trans e.map_zero.symm))
  let v : RPoint 3 := w.val
  have hv : v ≠ 0 := fun hz => hw (Subtype.ext hz)
  refine ⟨a, v, hv, ?_⟩
  ext x
  change (x ∈ l.val) ↔ ∃ t : ℝ, x = a + t • v
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha x]
  change (x - a ∈ l.val.direction) ↔ ∃ t : ℝ, x = a + t • v
  constructor
  · intro hx
    let u : l.val.direction := ⟨x - a, hx⟩
    let t := e.symm u
    have ht : t • w = u := by
      dsimp only [w]
      rw [← e.map_smul, smul_eq_mul, mul_one]
      exact e.apply_symm_apply u
    have hsub : x - a = t • v := (congrArg Subtype.val ht).symm
    refine ⟨t, ?_⟩
    calc
      x = t • v + a := sub_eq_iff_eq_add.mp hsub
      _ = a + t • v := add_comm _ _
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left]
    exact l.val.direction.smul_mem t w.property
def realLineBase (l : TrackC.Line 3) : RPoint 3 := (realLine_parameters l).choose
def realLineVector (l : TrackC.Line 3) : RPoint 3 := (realLine_parameters l).choose_spec.choose
theorem realLineVector_ne_zero (l : TrackC.Line 3) : realLineVector l ≠ 0 :=
  (realLine_parameters l).choose_spec.choose_spec.1
theorem realLine_parameter_set (l : TrackC.Line 3) :
    (l.val : Set (RPoint 3)) = {x | ∃ t : ℝ, x = realLineBase l + t • realLineVector l} :=
  (realLine_parameters l).choose_spec.choose_spec.2
theorem realLine_pivot (l : TrackC.Line 3) : ∃ j : Fin 3, realLineVector l j ≠ 0 := by
  by_contra h
  push Not at h
  apply realLineVector_ne_zero l
  ext j
  exact h j
def realLineLift (l : TrackC.Line 3) : AffineVariety 3 :=
  complexLine (cplx (realLineBase l)) (cplx (realLineVector l))
theorem cplx_line_param_iff {n : ℕ} (a v : RPoint n) (j : Fin n) (hj : v j ≠ 0)
    (x : RPoint n) :
    (∃ t : ℂ, cplx x = cplx a + t • cplx v) ↔ ∃ r : ℝ, x = a + r • v := by
  constructor
  · rintro ⟨t, he⟩
    have hcoord := congrFun he j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cplx] at hcoord
    have him := congrArg Complex.im hcoord
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      mul_zero, zero_add] at him
    have ht : t.im = 0 := (mul_eq_zero.mp him.symm).resolve_right hj
    have hr : (t.re : ℂ) = t := by
      apply Complex.ext <;> simp [ht]
    refine ⟨t.re, cplx_injective ?_⟩
    simpa only [cplx_add, cplx_smul, hr] using he
  · rintro ⟨r, rfl⟩
    refine ⟨(r : ℂ), ?_⟩
    rw [cplx_add, cplx_smul]
theorem realLineLift_mem_iff (l : TrackC.Line 3) (x : RPoint 3) :
    cplx x ∈ (realLineLift l).points ↔ x ∈ l.val := by
  obtain ⟨j, hj⟩ := realLine_pivot l
  have hjC : cplx (realLineVector l) j ≠ 0 := by
    change ((realLineVector l j : ℝ) : ℂ) ≠ 0
    exact_mod_cast hj
  rw [realLineLift, complexLine_points _ _ j hjC]
  change (∃ t : ℂ, cplx x = cplx (realLineBase l) + t • cplx (realLineVector l)) ↔
    x ∈ (l.val : Set (RPoint 3))
  rw [realLine_parameter_set l]
  exact cplx_line_param_iff _ _ j hj x
theorem realLineLift_injective : Function.Injective realLineLift := by
  intro l m he
  apply Subtype.ext
  apply AffineSubspace.ext
  intro x
  rw [← realLineLift_mem_iff l x, ← realLineLift_mem_iff m x, he]
theorem realLineLift_irreducible (l : TrackC.Line 3) : (realLineLift l).IsIrreducible :=
  complexLine_irreducible _ _
theorem realLineLift_dimension_degree (l : TrackC.Line 3) :
    (realLineLift l).dimension = 1 ∧ (realLineLift l).degree = 1 := by
  obtain ⟨j, hj⟩ := realLine_pivot l
  have hjC : cplx (realLineVector l) j ≠ 0 := by
    change ((realLineVector l j : ℝ) : ℂ) ≠ 0
    exact_mod_cast hj
  exact ⟨complexLine_dimension _ _ j hjC, complexLine_degree _ _ j hjC⟩
theorem realLineLift_points_infinite (l : TrackC.Line 3) : (realLineLift l).points.Infinite := by
  obtain ⟨j, hj⟩ := realLine_pivot l
  have hjC : cplx (realLineVector l) j ≠ 0 := by
    change ((realLineVector l j : ℝ) : ℂ) ≠ 0
    exact_mod_cast hj
  exact complexLine_points_infinite _ _ j hjC
def realLinePullback (l : TrackC.Line 3) : TrackC.Poly 3 →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (realLineBase l i) +
    MvPolynomial.C (realLineVector l i) * MvPolynomial.X 0)
theorem realLinePullback_map (l : TrackC.Line 3) (f : TrackC.Poly 3) :
    linePullback (cplx (realLineBase l)) (cplx (realLineVector l))
        (MvPolynomial.map (algebraMap ℝ ℂ) f) =
      MvPolynomial.map (algebraMap ℝ ℂ) (realLinePullback l f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [linePullback, realLinePullback]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.map_X]
    rw [hf]
    congr 1
    simp [linePullback, realLinePullback, cplx]
theorem realLinePullback_eq_zero (l : TrackC.Line 3) (f : TrackC.Poly 3)
    (h : TrackC.onPolynomial f l) : realLinePullback l f = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  have hmem : realLineBase l + x 0 • realLineVector l ∈ l.val := by
    change realLineBase l + x 0 • realLineVector l ∈ (l.val : Set (RPoint 3))
    rw [realLine_parameter_set l]
    exact ⟨x 0, rfl⟩
  have hz := h (realLineBase l + x 0 • realLineVector l) hmem
  have he : MvPolynomial.eval x (realLinePullback l f) =
      TrackC.evalR f (realLineBase l + x 0 • realLineVector l) := by
    change MvPolynomial.aeval x (realLinePullback l f) =
      MvPolynomial.aeval (realLineBase l + x 0 • realLineVector l) f
    rw [realLinePullback, MvPolynomial.comp_aeval_apply]
    apply congrArg (fun ys : Fin 3 → ℝ => MvPolynomial.aeval ys f)
    funext i
    simp [smul_eq_mul, mul_comm]
  exact he.trans hz
theorem realLineLift_onPolynomial (l : TrackC.Line 3) (f : TrackC.Poly 3)
    (h : TrackC.onPolynomial f l) :
    MvPolynomial.map (algebraMap ℝ ℂ) f ∈ (realLineLift l).ideal := by
  change linePullback (cplx (realLineBase l)) (cplx (realLineVector l))
    (MvPolynomial.map (algebraMap ℝ ℂ) f) = 0
  rw [realLinePullback_map, realLinePullback_eq_zero l f h, map_zero]
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.AffineRank
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
theorem restrictionRank_eq_hilbertOfSet {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (T : Set (σ → ℂ)) (D : ℕ) :
    restrictionRank T D =
      hilbertOfSet ((fun x : σ → ℂ => fun i => x (e.symm i)) '' T) D := by
  let T' : Set (Point (Fintype.card σ)) :=
    (fun x : σ → ℂ => fun i => x (e.symm i)) '' T
  let V := AffineVariety.closure T'
  let rename := MvPolynomial.renameEquiv ℂ e
  let q : MvPolynomial.restrictTotalDegree σ ℂ D →ₗ[ℂ] (Poly (Fintype.card σ) ⧸ V.ideal) :=
    (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap.comp
      (rename.toLinearMap.comp (MvPolynomial.restrictTotalDegree σ ℂ D).subtype)
  have hrange : LinearMap.range q = V.restrictionSpace D := by
    ext y
    change (∃ f, q f = y) ↔ ∃ f,
      f ∈ OAI.QuarticPowerFree.totalSpace D ∧
        (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap f = y
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨rename f.val, OAI.QuarticPowerFree.mem_totalSpace.mpr ?_, rfl⟩
      rw [MvPolynomial.totalDegree_renameEquiv]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property
    · rintro ⟨f, hf, rfl⟩
      have hdegree : (rename.symm f).totalDegree ≤ D := by
        rw [MvPolynomial.renameEquiv_symm, MvPolynomial.totalDegree_renameEquiv]
        exact OAI.QuarticPowerFree.mem_totalSpace.mp hf
      let p : MvPolynomial.restrictTotalDegree σ ℂ D :=
        ⟨rename.symm f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdegree⟩
      refine ⟨p, ?_⟩
      change Ideal.Quotient.mk V.ideal (rename (rename.symm f)) =
        Ideal.Quotient.mk V.ideal f
      rw [rename.apply_symm_apply]
  have hker : LinearMap.ker (restrictionMap T D) = LinearMap.ker q := by
    ext f
    change (restrictionMap T D f = 0) ↔
      Ideal.Quotient.mk V.ideal (rename f.val) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change (restrictionMap T D f = 0) ↔
      ∀ x ∈ T', MvPolynomial.aeval x (rename f.val) = 0
    constructor
    · intro hf x hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hzero := congrFun hf ⟨z, hz⟩
      change MvPolynomial.aeval z f.val = 0 at hzero
      simpa only [rename, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename,
        Function.comp_def, Equiv.symm_apply_apply] using hzero
    · intro hf
      funext z
      have hzero := hf (fun i => z.val (e.symm i)) ⟨z.val, z.property, rfl⟩
      change MvPolynomial.aeval z.val f.val = 0
      simpa only [rename, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename,
        Function.comp_def, Equiv.symm_apply_apply] using hzero
  have he := (restrictionMap T D).finrank_range_add_finrank_ker
  have hq := q.finrank_range_add_finrank_ker
  rw [← hker] at hq
  change Module.finrank ℂ (LinearMap.range (restrictionMap T D)) =
    Module.finrank ℂ (V.restrictionSpace D)
  rw [← hrange]
  exact Nat.add_right_cancel (he.trans hq.symm)
end
end DistinctDistances.Bridges
end
