import Conjectures.Erdos.P1057.Part072

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
section
namespace Bounty
section Local
variable {Z I K I' K' : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (I ⊕ K))) (steps' : List (Option (I' ⊕ K')))
  (h : fullMixedCommonShape M B steps = fullMixedCommonShape M B steps')
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps')))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps')) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps'))) → ℝ)
  (encode : Z → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_local_multiplier_shape_heq
    (u : Fin steps.length) (v : Fin steps'.length)
    (huv : Fin.cast (congrArg Sigma.fst h) u = v)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z)
    (label' : FullMixedCommonLocalAddress M B (steps'.get v) → Option Z)
    (hl : HEq label label') :
    fullMixedCommonLocalOperationMultiplier M B steps
      (cast (congrArg (fun q => BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M q))) h.symm) code)
      (birthFourierFrequencyCast (congrArg (fun q => Fintype.card (FullMixedCommonShapeAddress M q)) h) θ)
      encode u label =
    fullMixedCommonLocalOperationMultiplier M B steps' code θ encode v label' := by
  subst v
  rw [full_mixed_local_multiplier_shape, full_mixed_local_multiplier_shape]
  refine (full_mixed_shape_local_cast M h code θ encode u label).trans ?_
  congr 1
  funext a
  exact congr_heq hl (full_mixed_shape_address_symm_heq h u a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_tagged_multiplier_shape_heq
    (u : Fin steps.length) (v : Fin steps'.length)
    (huv : Fin.cast (congrArg Sigma.fst h) u = v)
    (tag : Option (I ⊕ K)) (tag' : Option (I' ⊕ K'))
    (htag : steps.get u = tag) (htag' : steps'.get v = tag')
    (label : FullMixedCommonLocalAddress M B tag → Option Z)
    (label' : FullMixedCommonLocalAddress M B tag' → Option Z)
    (hl : HEq label label') :
    fullMixedCommonTaggedOperationMultiplier M B steps
      (cast (congrArg (fun q => BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M q))) h.symm) code)
      (birthFourierFrequencyCast (congrArg (fun q => Fintype.card (FullMixedCommonShapeAddress M q)) h) θ)
      encode u tag htag label =
    fullMixedCommonTaggedOperationMultiplier M B steps' code θ encode v tag' htag' label' := by
  unfold fullMixedCommonTaggedOperationMultiplier
  apply full_mixed_local_multiplier_shape_heq M B steps steps' h code θ encode u v huv
  exact (birth_label_precomp_cast_heq _ label).trans
    (hl.trans (birth_label_precomp_cast_heq _ label').symm)
end Local
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_tag_visit {n : ℕ} (j : Fin (n + 1)) :
    physicalSelectedFineTag n (4 * j.val) = some (.inl j) := by
  have hj := j.isLt
  have hi : 4 * j.val < 4 * n + 1 := by omega
  have h0 : (4 * j.val) % 4 = 0 := by omega
  have hd : (4 * j.val) / 4 = j.val := by omega
  simp only [physicalSelectedFineTag, dif_pos hi, dif_pos h0]
  apply congrArg (fun k : Fin (n + 1) => some (Sum.inl k))
  exact Fin.ext hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_tag_edge {n : ℕ} (j : Fin n) :
    physicalSelectedFineTag n (4 * j.val + 2) = some (.inr j) := by
  have hj := j.isLt
  have hi : 4 * j.val + 2 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 2) % 4 = 0 := by omega
  have h2 : (4 * j.val + 2) % 4 = 2 := by omega
  have hd : (4 * j.val + 2) / 4 = j.val := by omega
  simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_pos h2]
  apply congrArg (fun k : Fin n => some (Sum.inr k))
  exact Fin.ext hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_visit_position {n i : ℕ} (j : Fin (n + 1))
    (h : physicalSelectedFineTag n i = some (.inl j)) : i = 4 * j.val := by
  unfold physicalSelectedFineTag at h
  split_ifs at h with hi h0 h2
  · have hv := congrArg Fin.val (Sum.inl.inj (Option.some.inj h))
    dsimp only at hv
    omega
  · cases h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_edge_position {n i : ℕ} (j : Fin n)
    (h : physicalSelectedFineTag n i = some (.inr j)) : i = 4 * j.val + 2 := by
  unfold physicalSelectedFineTag at h
  split_ifs at h with hi h0 h2
  · cases h
  · have hv := congrArg Fin.val (Sum.inr.inj (Option.some.inj h))
    dsimp only at hv
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSelectedVisitPosition {n : ℕ} (j : Fin (n + 1)) :
    Fin ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).length :=
  ⟨4 * j.val, by simp only [List.length_map, List.length_range]; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSelectedEdgePosition {n : ℕ} (j : Fin n) :
    Fin ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).length :=
  ⟨4 * j.val + 2, by simp only [List.length_map, List.length_range]; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_visit_get {n : ℕ} (j : Fin (n + 1)) :
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).get
      (physicalSelectedVisitPosition j) = some (.inl j) := by
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range,
    physicalSelectedVisitPosition, physical_selected_fine_tag_visit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_get {n : ℕ} (j : Fin n) :
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).get
      (physicalSelectedEdgePosition j) = some (.inr j) := by
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range,
    physicalSelectedEdgePosition, physical_selected_fine_tag_edge]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Empty
variable {J K Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (u : Fin steps.length) (htag : steps.get u = none)
include htag
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_empty_operation_unaffected :
    u.succ ∉ birthForestAffectedOperations code (fullMixedCommonIndexStage M B steps) := by
  let _ : DecidableEq (Fin (steps.length + 1)) := fun a b => Classical.propDecidable (a = b)
  intro h
  unfold birthForestAffectedOperations at h
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  obtain ⟨a, _⟩ := (full_mixed_common_index_stage_succ_iff M B steps u i).mp hi
  let az : FullMixedCommonLocalAddress (J := J) (K := K) M B none :=
    cast (congrArg (FullMixedCommonLocalAddress M B) htag) a
  exact Fin.elim0 az.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_empty_operation_multiplier
    (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
    (encode : Z → ℤ)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z) :
    fullMixedCommonLocalOperationMultiplier M B steps code θ encode u label = 1 :=
  full_mixed_common_local_multiplier_untouched M B steps code θ encode u label
    (full_mixed_empty_operation_unaffected M B steps code u htag)
end Empty
end Bounty
end
section
namespace Bounty
section Multiplier
variable {Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B n : ℕ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : Z → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedBirthMultiplier :
    (tag : Option (Fin (n + 1) ⊕ Fin n)) →
      (FullMixedCommonLocalAddress M B tag → Option Z) → ℂ
  | none, _ => 1
  | some (.inl j), label =>
    fullMixedCommonTaggedOperationMultiplier M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) code θ encode
      (physicalSelectedVisitPosition j) (some (.inl j)) (physical_selected_visit_get j) label
  | some (.inr j), label =>
    fullMixedCommonTaggedOperationMultiplier M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) code θ encode
      (physicalSelectedEdgePosition j) (some (.inr j)) (physical_selected_edge_get j) label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_birth_multiplier_norm_le
    (tag : Option (Fin (n + 1) ⊕ Fin n))
    (label : FullMixedCommonLocalAddress M B tag → Option Z) :
    ‖physicalSelectedBirthMultiplier M B n code θ encode tag label‖ ≤ 1 := by
  cases tag with
  | none => exact (norm_one : ‖(1 : ℂ)‖ = 1).le
  | some tag =>
    cases tag with
    | inl j =>
      exact full_mixed_common_tagged_multiplier_norm_le M B _ code θ encode
        (physicalSelectedVisitPosition j) _ (physical_selected_visit_get j) label
    | inr j =>
      exact full_mixed_common_tagged_multiplier_norm_le M B _ code θ encode
        (physicalSelectedEdgePosition j) _ (physical_selected_edge_get j) label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_birth_multiplier_tagged
    (u : Fin ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).length)
    (tag : Option (Fin (n + 1) ⊕ Fin n))
    (htag : ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).get u = tag)
    (label : FullMixedCommonLocalAddress M B tag → Option Z) :
    physicalSelectedBirthMultiplier M B n code θ encode tag label =
      fullMixedCommonTaggedOperationMultiplier M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) code θ encode u tag htag label := by
  cases tag with
  | none =>
    dsimp only [physicalSelectedBirthMultiplier, fullMixedCommonTaggedOperationMultiplier]
    exact (full_mixed_empty_operation_multiplier M B _ code u htag θ encode _).symm
  | some tag =>
    cases tag with
    | inl j =>
      have hu : u = physicalSelectedVisitPosition j := by
        apply Fin.ext
        change u.val = 4 * j.val
        apply physical_selected_fine_visit_position j
        simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using htag
      subst u
      rfl
    | inr j =>
      have hu : u = physicalSelectedEdgePosition j := by
        apply Fin.ext
        change u.val = 4 * j.val + 2
        apply physical_selected_fine_edge_position j
        simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using htag
      subst u
      rfl
end Multiplier
end Bounty
end
section
namespace Bounty
section Planned
variable {Z S I : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B n : ℕ)
  (L : PhysicalMarkLists Ps J ell)
  (pl : PhysicalMixedSmallPlan (I := I)
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : Z → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_planned_birth_multiplier
    (u : Fin (physicalMixedBigSteps
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).length)
    (tag : Option (Fin (n + 1) ⊕
      PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n)))
    (htag : (physicalMixedBigSteps
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).get u = tag)
    (label : FullMixedCommonLocalAddress M B tag → Option Z) :
    fullMixedCommonTaggedOperationMultiplier M B
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl)
      ((physicalMixedCommonForestEquiv M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).symm code)
      (physicalMixedCommonFrequency M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl θ)
      encode u tag htag label =
    physicalSelectedBirthMultiplier M B n code θ encode (physicalMixedBigTagErase tag)
      (fun a => label (physicalMixedTagBirthAddressEquiv M B tag a)) := by
  let ks := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
  let v : Fin ks.length :=
    Fin.cast (congrArg Sigma.fst (physical_mixed_big_common_shape M B ks L pl)) u
  have hv : ks.get v = physicalMixedBigTagErase tag := by
    calc
      _ = physicalMixedBigTagErase ((physicalMixedBigSteps ks L pl).get u) :=
        (physical_mixed_big_tag_at_position M B ks L pl u).symm
      _ = _ := congrArg physicalMixedBigTagErase htag
  have h := full_mixed_tagged_multiplier_shape_heq M B
    (physicalMixedBigSteps ks L pl) ks (physical_mixed_big_common_shape M B ks L pl)
    code θ encode u v rfl tag (physicalMixedBigTagErase tag) htag hv label
    (fun a => label (physicalMixedTagBirthAddressEquiv M B tag a))
    (physical_mixed_erased_birth_label_heq M B tag label)
  exact h.trans (physical_selected_birth_multiplier_tagged M B n code θ encode v
    (physicalMixedBigTagErase tag) hv
    (fun a => label (physicalMixedTagBirthAddressEquiv M B tag a))).symm
end Planned
end Bounty
end
section
open Finset Classical
namespace Bounty
section Phase
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : (g : Fin N) → P g → ℕ) (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : Sigma P → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonForestStagePhase (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s) : ℂ :=
  residual (steps.get u) s e * fullMixedCommonLocalOperationMultiplier M B steps code θ encode u
    (fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) s e)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Phase
end Bounty
end
section
open Finset
namespace Bounty
section Phase
variable {S I : Type} {Ps : S → Finset ℕ} {J ell N n : ℕ} {P : Fin N → Type}
  (sizes : ∀ g, P g → ℕ) {M : Fin N → ℕ}
variable (shared : (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n)) → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (aux : ∀ k, SharedActiveLabels P (shared k) → Type)
  (Δ D : ∀ k c, aux k c → Fin N → ℤ)
  (residual : ∀ (tag : Option (Fin (n + 1) ⊕ (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n)))) x,
    FullPermutationMixedEvent sizes shared B aux Δ D tag x → ℂ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : Sigma P → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedDecoratedPhase
    (tag : Option (Fin (n + 1) ⊕ (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n))))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (sizes g)) M B)
    (event : FullPermutationMixedEvent sizes shared B aux Δ D tag x) : ℂ :=
  residual tag x event * physicalSelectedBirthMultiplier M B n code θ encode
    (physicalMixedBigTagErase tag)
    (fun a => fullMixedCommonEventBirthLabel (J := Fin (n + 1)) (K := (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n))) (P := P) (M := M) sizes shared B aux Δ D tag x event
      (physicalMixedTagBirthAddressEquiv M B tag a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_decorated_phase_at_position
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))
    (u : Fin (physicalMixedBigSteps
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).length)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (sizes g)) M B)
    (event : FullPermutationMixedEvent sizes shared B aux Δ D
      ((physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).get u) x) :
    fullMixedCommonForestStagePhase (J := Fin (n + 1)) (K := (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n))) (P := P) (M := M) sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl)
      residual ((physicalMixedCommonForestEquiv M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).symm code)
      (physicalMixedCommonFrequency M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl θ) encode u x event =
    physicalSelectedDecoratedPhase sizes shared B aux Δ D residual code θ encode _ x event := by
  unfold fullMixedCommonForestStagePhase physicalSelectedDecoratedPhase
  apply congrArg (fun z : ℂ => residual _ x event * z)
  exact physical_selected_planned_birth_multiplier M B n L pl code θ encode u _ rfl
    (fullMixedCommonEventBirthLabel (J := Fin (n + 1)) (K := (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n))) (P := P) (M := M) sizes shared B aux Δ D _ x event)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_decorated_phase_product
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (sizes g)) M B)
    (p : FullPermutationMixedPath sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) x) :
    (∏ u : Fin (physicalMixedBigSteps
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).length,
      let event := finiteEventPathOccurrence (FullPermutationMixedEvent sizes shared B aux Δ D)
        (fullPermutationMixedEventTarget sizes shared B aux Δ D)
        (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) x p u
      fullMixedCommonForestStagePhase (J := Fin (n + 1)) (K := (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n))) (P := P) (M := M) sizes shared B aux Δ D
        (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl)
        residual ((physicalMixedCommonForestEquiv M B
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).symm code)
        (physicalMixedCommonFrequency M B
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl θ) encode u event.1 event.2) =
    finiteEventLocalPhase (FullPermutationMixedEvent sizes shared B aux Δ D)
      (fullPermutationMixedEventTarget sizes shared B aux Δ D)
      (physicalSelectedDecoratedPhase sizes shared B aux Δ D residual code θ encode)
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) x p := by
  rw [finite_event_local_phase_occurrences]
  apply prod_congr rfl
  intro u _
  exact physical_selected_decorated_phase_at_position sizes shared B aux Δ D residual
    code θ encode L pl u _ _
end Phase
end Bounty
end
section
open Finset Classical
namespace Bounty
section Product
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : (g : Fin N) → P g → ℕ) (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : Sigma P → ℤ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_phase_product :
    fullMixedCommonBoundaryMultiplier M B steps code θ encode (fullMixedCommonInitialPrime x) *
      (∏ u : Fin steps.length,
        let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
          (fullPermutationMixedEventTarget n S B A Δ D) steps x p u
        fullMixedCommonForestStagePhase n S B A Δ D steps residual code θ encode u e.1 e.2) =
      finiteEventLocalPhase (FullPermutationMixedEvent n S B A Δ D)
        (fullPermutationMixedEventTarget n S B A Δ D) residual steps x p *
      (if ∀ i ∈ birthForestTouched code, fullMixedCommonIndexedPerformed n S B A Δ D steps x p i then
        ∏ i, physicalReturnPhase (birthForestLocalFrequency code θ i)
          (fullMixedCommonIndexedValue n S B A Δ D steps encode x p i) else 0) := by
  simp only [fullMixedCommonForestStagePhase]
  rw [prod_mul_distrib, ← finite_event_local_phase_occurrences]
  rw [mul_left_comm]
  rw [full_mixed_common_boundary_event_product n S B A Δ D steps x p code θ encode]
end Product
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
section Weighted
variable {I K Ω : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (steps : List (Option (I ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_weighted_forest_fourier
    (paths : Finset Ω)
    (x : Ω → ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : ∀ a, FullPermutationMixedPath n S B A Δ D steps (x a)) (F : Ω → ℂ)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (encode : Sigma P → ℤ) :
    birthForestPathSum paths
      (fun a => F a * fullMixedCommonResidualWeight n S B A Δ D edgePhase ω μ q ρ V steps (x a) (p a))
      (fun a => fullMixedCommonIndexedPerformed n S B A Δ D steps (x a) (p a))
      (fun a => fullMixedCommonIndexedValue n S B A Δ D steps encode (x a) (p a)) code =
    ∫ θ, ∑ a ∈ paths,
      F a * (finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
        (fullPermutationMixedEventTarget n S B A Δ D)
        (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) *
      fullMixedCommonBoundaryMultiplier M B steps code θ encode (fullMixedCommonInitialPrime (x a)) *
      (∏ u : Fin steps.length,
        let event := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
          (fullPermutationMixedEventTarget n S B A Δ D) steps (x a) (p a) u
        fullMixedCommonForestStagePhase n S B A Δ D steps
          (fullMixedBirthResidualPhase n S B A Δ D edgePhase) code θ encode u event.1 event.2)
      ∂birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) := by
  rw [← birthForestPathSum_fourier_integral]
  apply integral_congr_ae
  filter_upwards [] with θ
  apply sum_congr rfl
  intro a _
  have hp := congrArg
    (fun z : ℂ => F a * (finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) * z)
    (full_mixed_common_phase_product n S B A Δ D steps
      (fullMixedBirthResidualPhase n S B A Δ D edgePhase) code θ encode (x a) (p a))
  unfold fullMixedCommonResidualWeight
  split_ifs at hp ⊢ <;> convert hp.symm using 1 <;> ring
end Weighted
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_fourier_integrable {Ω : Type*} {n : ℕ}
    (paths : Finset Ω) (w : Ω → ℂ) (performed : Ω → Fin n → Prop)
    (f : Ω → Fin n → ℤ) (code : BirthForestCode n) :
    Integrable (fun θ : (Fin n × Fin n) → ℝ =>
      ∑ a ∈ paths, if ∀ i ∈ birthForestTouched code, performed a i then
        w a * ∏ i, physicalReturnPhase (birthForestLocalFrequency code θ i) (f a i) else 0)
      (birthFourierCubeMeasure (Fin n × Fin n)) := by
  apply integrable_finsetSum
  intro a _
  by_cases h : ∀ i ∈ birthForestTouched code, performed a i
  · simp only [if_pos h]
    have hi := (birth_fourier_cube_phase_integrable (birthForestEdgeDifference code (f a))).const_mul (w a)
    simpa only [birthForestEdgeDifference_phase_product] using hi
  · simp only [if_neg h]
    exact integrable_zero _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_integrable_card_transport {m n : ℕ} (h : m = n)
    (F : ((Fin m × Fin m) → ℝ) → ℂ)
    (hF : Integrable F (birthFourierCubeMeasure (Fin m × Fin m))) :
    Integrable (fun θ => F (birthFourierFrequencyCast h θ))
      (birthFourierCubeMeasure (Fin n × Fin n)) := by
  cases h
  exact hF
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
section Weighted
variable {I K Ω : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (steps : List (Option (I ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_weighted_fourier_integrable
    (paths : Finset Ω)
    (x : Ω → ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : ∀ a, FullPermutationMixedPath n S B A Δ D steps (x a)) (F : Ω → ℂ)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (encode : Sigma P → ℤ) :
    Integrable (fun θ => ∑ a ∈ paths,
      F a * (finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
        (fullPermutationMixedEventTarget n S B A Δ D)
        (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) *
      fullMixedCommonBoundaryMultiplier M B steps code θ encode (fullMixedCommonInitialPrime (x a)) *
      (∏ u : Fin steps.length,
        let event := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
          (fullPermutationMixedEventTarget n S B A Δ D) steps (x a) (p a) u
        fullMixedCommonForestStagePhase n S B A Δ D steps
          (fullMixedBirthResidualPhase n S B A Δ D edgePhase) code θ encode u event.1 event.2))
      (birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)))) := by
  have hi := birth_forest_fourier_integrable paths
    (fun a => F a * fullMixedCommonResidualWeight n S B A Δ D edgePhase ω μ q ρ V steps (x a) (p a))
    (fun a => fullMixedCommonIndexedPerformed n S B A Δ D steps (x a) (p a))
    (fun a => fullMixedCommonIndexedValue n S B A Δ D steps encode (x a) (p a)) code
  apply hi.congr
  filter_upwards [] with θ
  apply sum_congr rfl
  intro a _
  have hp := congrArg
    (fun z : ℂ => F a * (finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) * z)
    (full_mixed_common_phase_product n S B A Δ D steps
      (fullMixedBirthResidualPhase n S B A Δ D edgePhase) code θ encode (x a) (p a))
  unfold fullMixedCommonResidualWeight
  split_ifs at hp ⊢ <;> convert hp.symm using 1 <;> ring
end Weighted
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_forest_path_sum_encoding {Ω α : Type*} {m : ℕ}
    (paths : Finset Ω) (w : Ω → ℂ)
    (performed : Ω → Fin m → Prop) (label : Ω → Fin m → Option α)
    (hp : ∀ a ∈ paths, ∀ i, performed a i → (label a i).isSome = true)
    (encode : α → ℤ) (hinj : Function.Injective encode) (code : BirthForestCode m) :
    birthForestPathSum paths w performed label code =
      birthForestPathSum paths w performed (fun a i => ((label a i).map encode).getD 0) code := by
  unfold birthForestPathSum
  apply sum_congr rfl
  intro a ha
  rw [optional_forest_encoding_iff (performed a) (label a) (hp a ha) encode hinj code]
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Fourier
variable {S I Ω : Type} {Ps : S → Finset ℕ} {J ell N n : ℕ} {P : Fin N → Type}
  (sizes : ∀ g, P g → ℕ) {M : Fin N → ℕ}
variable (shared : (PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n)) → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (aux : ∀ k, SharedActiveLabels P (shared k) → Type)
  (Δ D : ∀ k c, aux k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (sizes g)) M B) →
    FullActiveEdgeEvent sizes (shared k) B (aux k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, aux k c → ℝ) (μ : ∀ g, P g → ℝ)
  (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_plan_forest_fourier
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))
    (paths : Finset Ω)
    (x : Ω → ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (sizes g)) M B)
    (p : ∀ a, FullPermutationMixedPath sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) (x a))
    (F : Ω → ℂ) (encode : Sigma P → ℤ) (hinj : Function.Injective encode)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) :
    let ks := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
    let steps := physicalMixedBigSteps ks L pl
    birthForestPathSum paths
      (fun a => F a * fullMixedCommonResidualWeight sizes shared B aux Δ D edgePhase ω μ q ρ V steps (x a) (p a))
      (fun a => fullMixedCommonIndexedPerformed sizes shared B aux Δ D steps (x a) (p a))
      (fun a i => fullMixedCommonBirthLabel sizes shared B aux Δ D steps (x a) (p a)
        (fullMixedCommonBirthOrder M B steps i))
      ((physicalMixedCommonForestEquiv M B ks L pl).symm code) =
    ∫ θ, ∑ a ∈ paths,
      F a * (finiteEventPathWeight (FullPermutationMixedEvent sizes shared B aux Δ D)
        (fullPermutationMixedEventTarget sizes shared B aux Δ D)
        (fullPermutationMixedEventWeight sizes shared B aux Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) *
      fullMixedCommonBoundaryMultiplier M B ks code θ encode (fullMixedCommonInitialPrime (x a)) *
      finiteEventLocalPhase (FullPermutationMixedEvent sizes shared B aux Δ D)
        (fullPermutationMixedEventTarget sizes shared B aux Δ D)
        (physicalSelectedDecoratedPhase sizes shared B aux Δ D
          (fullMixedBirthResidualPhase sizes shared B aux Δ D edgePhase) code θ encode)
        steps (x a) (p a)
      ∂birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress M B ks)) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress M B ks))) := by
  dsimp only
  have henc := optional_forest_path_sum_encoding paths
    (fun a => F a * fullMixedCommonResidualWeight sizes shared B aux Δ D edgePhase ω μ q ρ V
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) (x a) (p a))
    (fun a => fullMixedCommonIndexedPerformed sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) (x a) (p a))
    (fun a i => fullMixedCommonBirthLabel sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) (x a) (p a)
      (fullMixedCommonBirthOrder M B
        (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) i))
    (fun _ _ _ hi => hi) encode hinj ((physicalMixedCommonForestEquiv M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).symm code)
  rw [henc]
  change birthForestPathSum paths _ _
    (fun a => fullMixedCommonIndexedValue sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl)
      encode (x a) (p a)) _ = _
  rw [full_mixed_weighted_forest_fourier]
  rw [birth_fourier_integral_card_transport (physical_mixed_big_common_card M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl)]
  apply integral_congr_ae
  filter_upwards [] with θ
  apply sum_congr rfl
  intro a _
  change _ * fullMixedCommonBoundaryMultiplier M B _ _
    (physicalMixedCommonFrequency M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl θ) _ _ * _ = _
  rw [physical_mixed_common_boundary_multiplier]
  congr 1
  exact physical_selected_decorated_phase_product sizes shared B aux Δ D
    (fullMixedBirthResidualPhase sizes shared B aux Δ D edgePhase) code θ encode L pl (x a) (p a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_plan_fourier_integrable
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))
    (paths : Finset Ω)
    (x : Ω → ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (sizes g)) M B)
    (p : ∀ a, FullPermutationMixedPath sizes shared B aux Δ D
      (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) (x a))
    (F : Ω → ℂ) (encode : Sigma P → ℤ)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) :
    let ks := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
    let steps := physicalMixedBigSteps ks L pl
    Integrable (fun θ => ∑ a ∈ paths,
      F a * (finiteEventPathWeight (FullPermutationMixedEvent sizes shared B aux Δ D)
        (fullPermutationMixedEventTarget sizes shared B aux Δ D)
        (fullPermutationMixedEventWeight sizes shared B aux Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) *
      fullMixedCommonBoundaryMultiplier M B ks code θ encode (fullMixedCommonInitialPrime (x a)) *
      finiteEventLocalPhase (FullPermutationMixedEvent sizes shared B aux Δ D)
        (fullPermutationMixedEventTarget sizes shared B aux Δ D)
        (physicalSelectedDecoratedPhase sizes shared B aux Δ D
          (fullMixedBirthResidualPhase sizes shared B aux Δ D edgePhase) code θ encode)
        steps (x a) (p a))
      (birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress M B ks)) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress M B ks)))) := by
  dsimp only
  have hn := full_mixed_weighted_fourier_integrable sizes shared B aux Δ D edgePhase ω μ q ρ V
    (physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl)
    paths x p F ((physicalMixedCommonForestEquiv M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl).symm code) encode
  have hc := birth_fourier_integrable_card_transport (physical_mixed_big_common_card M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl) _ hn
  apply hc.congr
  filter_upwards [] with θ
  apply sum_congr rfl
  intro a _
  change _ * fullMixedCommonBoundaryMultiplier M B _ _
    (physicalMixedCommonFrequency M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) L pl θ) _ _ * _ = _
  rw [physical_mixed_common_boundary_multiplier]
  congr 1
  exact physical_selected_decorated_phase_product sizes shared B aux Δ D
    (fullMixedBirthResidualPhase sizes shared B aux Δ D edgePhase) code θ encode L pl (x a) (p a)
end Fourier
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlanFourierIntegrand
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2)) sizes shared B aux delta displacement
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x
  let F := fun path : FullPermutationMixedPath sizes shared B aux delta displacement steps x =>
    physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 x path *
    f (finiteEventPathTerminal (FullPermutationMixedEvent sizes shared B aux delta displacement)
      (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x path)
  ∑ path : FullPermutationMixedPath sizes shared B aux delta displacement steps x,
    F path * (finiteEventPathWeight (FullPermutationMixedEvent sizes shared B aux delta displacement)
      (fullPermutationMixedEventTarget sizes shared B aux delta displacement)
      (fullPermutationMixedEventWeight sizes shared B aux delta displacement omega
        (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)) steps x path : ℂ) *
    fullMixedCommonBoundaryMultiplier (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      code ν encode (fullMixedCommonInitialPrime x) *
    finiteEventLocalPhase (FullPermutationMixedEvent sizes shared B aux delta displacement)
      (fullPermutationMixedEventTarget sizes shared B aux delta displacement)
      (physicalSelectedDecoratedPhase sizes shared B aux delta displacement
        (fullMixedBirthResidualPhase sizes shared B aux delta displacement (physicalFullCombinedEdgePhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
          (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)))
        code ν encode) steps x path
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_common_forest_fourier
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootCommonForestAction groups e patterns C hC k pl V q ζ K r θ β retention ρ code f x =
      ∫ ν, physicalRootPlanFourierIntegrand groups e patterns C hC k pl V q ζ K r θ β retention ρ
        code encode ν f x ∂birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2)) sizes shared B aux delta displacement
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x
  let F := fun path : FullPermutationMixedPath sizes shared B aux delta displacement steps x =>
    physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 x path *
    f (finiteEventPathTerminal (FullPermutationMixedEvent sizes shared B aux delta displacement)
      (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x path)
  exact physical_selected_plan_forest_fourier sizes shared B aux delta displacement
    (physicalFullCombinedEdgePhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
          (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)) omega (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    pl.1 pl.2 univ (fun _ => x) (fun path => path) F encode hinj code
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Ledger
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)]
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ Δ' D D' : ∀ k c, A k c → Fin N → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_ledger_update
    (tag : Option (J ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag x) :
    fullMixedLedgerUpdate n S B A Δ' D' tag H x
      (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e) =
    fullMixedLedgerUpdate n S B A Δ D tag H x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr k =>
      dsimp only [fullMixedLedgerUpdate, fullPermutationParameterEventEquiv]
      unfold fullEdgeLedgerUpdate
      erw [full_active_parameter_target]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_ledger_phase
    (phase : ∀ (tag : Option (J ⊕ K)), ((g : Fin N) → Finset (P g)) →
      (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
      FullPermutationMixedEvent n S B A Δ' D' tag x → ℂ)
    (steps : List (Option (J ⊕ K))) (H : (g : Fin N) → Finset (P g))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x) :
    deterministicLedgerPhase (FullPermutationMixedEvent n S B A Δ' D')
      (fullPermutationMixedEventTarget n S B A Δ' D')
      (fullMixedLedgerUpdate n S B A Δ' D') phase steps H x
      (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) =
    deterministicLedgerPhase (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedLedgerUpdate n S B A Δ D)
      (fun tag H x e => phase tag H x
        (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e)) steps H x p :=
  deterministic_ledger_phase_equiv _ _ _ _ id _ _ _ _
    (full_permutation_parameter_ledger_update n S B A Δ Δ' D D' hΔ hD)
    _ _ (fun _ _ _ _ => rfl) steps H x p
end Ledger
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {S K V : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedEffectiveBigEventEquiv
    (tag : Option (V ⊕ K))
    (x : PhysicalFullBoundedState P J ell B) :
    FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) tag x ≃
    FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
      (fun key => physicalFullEdgeD (C key)) tag x :=
  fullPermutationParameterEventEquiv _ _ B _ _ _ _ _
    (fun key => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun key c a g p => physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    tag x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_big_ledger_phase
    (phase : ∀ (tag : Option (V ⊕ K)), ((g : Fin N) → Finset (P g)) →
      (x : PhysicalFullBoundedState P J ell B) →
      FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)) tag x → ℂ)
    (steps : List (Option (V ⊕ K))) (H : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) steps x) :
    deterministicLedgerPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)))
      (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)))
      phase steps H x (physicalMixedEffectiveBigPathEquiv hPs hP hdis C d k B steps x p) =
    deterministicLedgerPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)))
      (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)))
      (fun tag H x e => phase tag H x
        (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B tag x e)) steps H x p :=
  full_permutation_parameter_ledger_phase _ _ B _ _ _ _ _
    (fun key => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun key c a g p => physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    phase steps H x p
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
section History
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedDecoratedBigTarget :=
  fullPermutationMixedEventTarget (J := V) n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedBigEventPullback {H T : Type*}
    (F : ∀ tag, H →
      (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
      PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → T)
    (tag : Option (V ⊕ K)) (h : H)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) : T :=
  F (physicalMixedBigEventTag n shared B A Δ D tag s e) h s.2
    (physicalMixedBigEventProjection n shared B A Δ D tag s e)
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  {H : Type*}
  (update : ∀ tag, H →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → H)
  (phase : ∀ tag, H →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_projected_history_pack
    (ks : List (Option (V ⊕ K))) (h : H)
    (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (z : Σ pl : PhysicalMixedSmallPlan (I := I) ks,
      PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    deterministicLedgerPhase
      (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (physicalMixedBigEventPullback n shared B A Δ D update)
      (physicalMixedBigEventPullback n shared B A Δ D phase)
      ks h ((r, L), x) (physicalMixedPathPack n shared B A Δ D kbig ks r L x z) =
    deterministicLedgerPhase
      (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      update phase (physicalMixedBigSteps ks L z.1) h x z.2 := by
  induction ks generalizing h r L x with
  | nil => rcases z with ⟨⟨⟩, ⟨⟩⟩; rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases z with ⟨⟨σ, pl⟩, ⟨⟨τ⟩, p⟩⟩
      dsimp only [physicalMixedPathPack, physicalMixedBigSteps, deterministicLedgerPhase,
        physicalMixedBigEventPullback, physicalMixedBigEventTag, physicalMixedBigEventProjection]
      erw [ih]
      rfl
    | some tag =>
      cases tag with
      | inl j =>
        rcases z with ⟨pl, ⟨⟨e⟩, p⟩⟩
        dsimp only [physicalMixedPathPack, physicalMixedBigSteps, deterministicLedgerPhase,
          physicalMixedBigEventPullback, physicalMixedBigEventTag, physicalMixedBigEventProjection]
        erw [ih]
        rfl
      | inr k =>
        rcases z with ⟨⟨⟨i, R⟩, pl⟩, ⟨⟨a, e⟩, p⟩⟩
        dsimp only [physicalMixedPathPack, physicalMixedBigSteps, deterministicLedgerPhase,
          physicalMixedBigEventPullback, physicalMixedBigEventTag, physicalMixedBigEventProjection]
        erw [ih]
        rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_projected_history_unpack
    (ks : List (Option (V ⊕ K))) (h : H)
    (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x)) :
    deterministicLedgerPhase
      (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (physicalMixedBigEventPullback n shared B A Δ D update)
      (physicalMixedBigEventPullback n shared B A Δ D phase) ks h ((r, L), x) p =
    let z := physicalMixedPathUnpack n shared B A Δ D kbig ks r L x p
    deterministicLedgerPhase
      (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      update phase (physicalMixedBigSteps ks L z.1) h x z.2 := by
  have hp := physical_mixed_projected_history_pack n shared B A Δ D kbig update phase ks h r L x
    (physicalMixedPathUnpack n shared B A Δ D kbig ks r L x p)
  rw [physical_mixed_path_pack_unpack] at hp
  exact hp
end History
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedLocalPhase
    (tag : Option (Fin (n + 2) ⊕ PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))))
    (H : (g : Fin M) → Finset (P (e.symm g).val))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (event : PhysicalMixedDecoratedBigEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) tag x) : ℂ :=
  physicalRootEffectiveLocalPhase (n := n) groups e patterns C hC k V ζ K θ β ρ tag H x
    (physicalMixedEffectiveBigEventEquiv hPs hPb hdis
      (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
      (fun key => physicalSharedPrefix key.2.2.1)
      (fun key => k (n - key.1.val) key.2.1.val) B tag x event)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedHistory
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k pl x) : ℂ :=
  deterministicLedgerPhase
    (PhysicalMixedDecoratedBigEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)))
    (physicalMixedDecoratedBigTarget (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)))
    (fullMixedLedgerUpdate (fun g (p : P (e.symm g).val) => p.val)
      (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => physicalFullSharedIndices (ell := ell) (C key.2.1.val (e.symm g).val)) B
      (fun key _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val))
      (fun key => physicalMixedEdgeDelta (fun g => C key.2.1.val (e.symm g).val)
        (k (n - key.1.val) key.2.1.val) (physicalSharedPrefix key.2.2.1))
      (fun key => physicalMixedEdgeD (fun g => C key.2.1.val (e.symm g).val) (physicalSharedPrefix key.2.2.1)))
    (physicalRootPlannedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
    (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2)
    (fullActiveInitialLedger x) x path
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_planned_remainder_history
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k pl x) :
    physicalRootPlannedRemainder groups e patterns C hC k pl V ζ K θ β ρ hPs hPb hdis x path =
      physicalRootPlannedHistory groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis pl x path := by
  unfold physicalRootPlannedRemainder
  rw [physical_root_effective_remainder_history]
  unfold physicalRootEffectiveHistory physicalRootPlannedHistory physicalRootPlannedLocalPhase
    physicalMixedDecoratedBigTarget
  dsimp only
  exact physical_mixed_effective_big_ledger_phase hPs hPb hdis _ _ _ B _ _ _ x path
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Local
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedBigLocalPullback
    (phase : ∀ tag,
      (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
      PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → ℂ)
    (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) : ℂ :=
  phase (physicalMixedBigEventTag n shared B A Δ D tag s e) s.2
    (physicalMixedBigEventProjection n shared B A Δ D tag s e)
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (phase : ∀ tag,
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_projected_local_pack
    (ks : List (Option (V ⊕ K)))
    (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (z : Σ pl : PhysicalMixedSmallPlan (I := I) ks,
      PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    finiteEventLocalPhase (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (physicalMixedBigLocalPullback n shared B A Δ D phase)
      ks ((r, L), x) (physicalMixedPathPack n shared B A Δ D kbig ks r L x z) =
    finiteEventLocalPhase (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      phase (physicalMixedBigSteps ks L z.1) x z.2 := by
  induction ks generalizing r L x with
  | nil => rcases z with ⟨⟨⟩, ⟨⟩⟩; rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases z with ⟨⟨σ, pl⟩, ⟨⟨τ⟩, p⟩⟩
      dsimp only [physicalMixedPathPack, physicalMixedBigSteps, finiteEventLocalPhase,
        physicalMixedBigLocalPullback, physicalMixedBigEventTag, physicalMixedBigEventProjection]
      erw [ih]
      rfl
    | some tag =>
      cases tag with
      | inl j =>
        rcases z with ⟨pl, ⟨⟨e⟩, p⟩⟩
        dsimp only [physicalMixedPathPack, physicalMixedBigSteps, finiteEventLocalPhase,
          physicalMixedBigLocalPullback, physicalMixedBigEventTag, physicalMixedBigEventProjection]
        erw [ih]
        rfl
      | inr k =>
        rcases z with ⟨⟨⟨i, R⟩, pl⟩, ⟨⟨a, e⟩, p⟩⟩
        dsimp only [physicalMixedPathPack, physicalMixedBigSteps, finiteEventLocalPhase,
          physicalMixedBigLocalPullback, physicalMixedBigEventTag, physicalMixedBigEventProjection]
        erw [ih]
        rfl
end Local
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveFourierPhase :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  physicalSelectedDecoratedPhase sizes shared B aux delta displacement
    (fullMixedBirthResidualPhase sizes shared B aux delta displacement
      (physicalFullCombinedEdgePhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
        (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ))) code ν encode
variable (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedFourierPhase
    (tag : Option (Fin (n + 2) ⊕ PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (event : PhysicalMixedDecoratedBigEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) tag x) : ℂ :=
  physicalRootEffectiveFourierPhase (n := n) groups e patterns C hC k V ζ K θ β ρ code encode ν tag x
    (physicalMixedEffectiveBigEventEquiv hPs hPb hdis
      (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
      (fun key => physicalSharedPrefix key.2.2.1)
      (fun key => k (n - key.1.val) key.2.1.val) B tag x event)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedFourierPhase :=
  physicalMixedBigLocalPullback (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (physicalRootPlannedFourierPhase (n := n) groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis)
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Rows
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G] [Fintype I]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_projected_rows
    (phase : ∀ tag,
      (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
      PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → ℂ)
    (ks : List (Option (V ⊕ K)))
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
    (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    let _ := physicalMixedSmallPlanFintype (Ps := Ps) (J := J) (ell := ell) (I := I) ks
    finiteOperatorListAction
      (physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
        (physicalMixedBigLocalPullback n shared B A Δ D phase)) ks (fun s => f s.2) ((r, L), x) =
    ∑ pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks,
      physicalMixedPlannedBigAction n shared B A Δ D ω μ qghost ρ Vb ks L pl
        (fun y p => (physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl y p : ℂ) *
          finiteEventLocalPhase (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
            (physicalMixedDecoratedBigTarget n shared B A Δ D)
            phase (physicalMixedBigSteps ks L pl) y p) f x := by
  let _ := physicalMixedSmallPlanFintype (Ps := Ps) (J := J) (ell := ell) (I := I) ks
  rw [physical_mixed_word_eq_original_big_paths]
  apply sum_congr rfl
  intro pl _
  unfold physicalMixedPlannedBigAction fullPermutationMixedPathAction finiteEventPathAction
  apply sum_congr rfl
  intro p _
  dsimp only
  have hp := physical_mixed_projected_local_pack n shared B A Δ D kbig phase ks r L x ⟨pl, p⟩
  have ht := physical_mixed_planned_big_terminal n shared B A Δ D kbig ks r L pl x p
  erw [hp, ht]
  dsimp only [physicalMixedPlannedBigTerminal]
  ring
end Rows
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierPlannedAction
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  physicalMixedPlannedBigAction (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) a) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
    (fun y p => (physicalMixedPlanSmallFactor (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 y p : ℂ) *
      finiteEventLocalPhase (PhysicalMixedDecoratedBigEvent (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)))
        (physicalMixedDecoratedBigTarget (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))) (physicalRootPlannedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis)
        (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2) y p) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierWord
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  finiteOperatorListAction (physicalMixedWordRow (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) a) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) (physicalRootMixedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis))
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (fun s => f s.2) ((physicalGroupResidueVector r, L), x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_word_eq_plans
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
    code encode ν f L x =
  ∑ sp : PhysicalMixedSmallPlan (Ps := (fun s : ↥groupsᶜ => P s.val)) (J := J) (ell := ell)
      (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))),
    physicalRootFourierPlannedAction groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
      code encode ν (L, sp) f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  exact physical_mixed_projected_rows (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) a) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) (physicalRootPlannedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    f (physicalGroupResidueVector r) L x
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Birth
variable {S I V K : Type} [Fintype S] {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  [∀ g, DecidableEq (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedBirthLedgerUpdate :=
  physicalMixedBigEventPullback (V := V) (ell := ell) n shared B A Δ D
    (fullMixedLedgerUpdate n
      (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
      (fun key _ => A key.2.1)
      (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
      (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a))
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (phase : ∀ tag, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → ℂ)
end Birth
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedBirthUpdate :=
  physicalMixedBirthLedgerUpdate (V := Fin (n + 2))
    (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell)
    (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedLocalPhase :=
  physicalMixedBigEventPullback (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (physicalRootPlannedLocalPhase (n := n) groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedHistory
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) : ℂ :=
  deterministicLedgerPhase
    (PhysicalRootMixedEvent groups e patterns C k)
    (physicalRootMixedTarget groups e patterns C k)
    (physicalRootMixedBirthUpdate (n := n) groups e patterns C k)
    (physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (fullActiveInitialLedger s.2) s path
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_phase_history
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) :
    physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s path =
      physicalRootMixedHistory groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s path := by
  unfold physicalRootMixedPhase
  dsimp only
  erw [physical_root_planned_remainder_history]
  unfold physicalRootPlannedHistory physicalRootMixedHistory physicalRootMixedBirthUpdate
    physicalRootMixedLocalPhase physicalMixedBirthLedgerUpdate
    physicalRootMixedPackingEquiv physicalMixedPathPackingEquiv
  dsimp only
  exact (physical_mixed_projected_history_unpack (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) _ _ _ _ _ _ _ path).symm
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Exceptions
variable {Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B n : ℕ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedAffectedEdges : Finset (Fin n) :=
  univ.filter (fun j => (physicalSelectedEdgePosition j).succ ∈
    birthForestAffectedOperations code
      (fullMixedCommonIndexStage M B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_operation_injective :
    Function.Injective (fun j : Fin n => (physicalSelectedEdgePosition j).succ) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 4 * i.val + 2 + 1 = 4 * j.val + 2 + 1 at hv
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_affected_edges_card :
    (physicalSelectedAffectedEdges M B n code).card ≤ 2 * birthForestRank code := by
  apply le_trans _ (birthForestAffectedOperations_card_le code
    (fullMixedCommonIndexStage M B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))
  apply card_le_card_of_injOn (fun j : Fin n => (physicalSelectedEdgePosition j).succ)
  · intro j hj
    exact (mem_filter.mp hj).2
  · exact (physical_selected_edge_operation_injective n).injOn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_multiplier_untouched
    (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
    (encode : Z → ℤ) (j : Fin n)
    (hj : j ∉ physicalSelectedAffectedEdges M B n code)
    (label : FullMixedCommonLocalAddress M B (some (.inr j) : Option (Fin (n + 1) ⊕ Fin n)) → Option Z) :
    physicalSelectedBirthMultiplier M B n code θ encode (some (.inr j)) label = 1 := by
  have hu : (physicalSelectedEdgePosition j).succ ∉ birthForestAffectedOperations code
      (fullMixedCommonIndexStage M B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))) := by
    intro h
    exact hj (mem_filter.mpr ⟨mem_univ j, h⟩)
  unfold physicalSelectedBirthMultiplier fullMixedCommonTaggedOperationMultiplier
  exact full_mixed_common_local_multiplier_untouched M B _ code θ encode
    (physicalSelectedEdgePosition j) _ hu
end Exceptions
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveFourierMultiplier :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  physicalSelectedDecoratedPhase sizes shared B aux delta displacement
    (fun _ _ _ => 1) code ν encode
variable (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedFourierMultiplier
    (tag : Option (Fin (n + 2) ⊕ PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (event : PhysicalMixedDecoratedBigEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) tag x) : ℂ :=
  physicalRootEffectiveFourierMultiplier (n := n) groups e patterns C k code encode ν tag x
    (physicalMixedEffectiveBigEventEquiv hPs hPb hdis
      (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
      (fun key => physicalSharedPrefix key.2.2.1)
      (fun key => k (n - key.1.val) key.2.1.val) B tag x event)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedFourierMultiplier :=
  physicalMixedBigLocalPullback (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (physicalRootPlannedFourierMultiplier (n := n) groups e patterns C k code encode ν hPs hPb hdis)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_multiplier_norm_le
    (tag : Option (Fin (n + 2) ⊕ Fin (n + 1)))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k tag s) :
    ‖physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis tag s ev‖ ≤ 1 := by
  unfold physicalRootMixedFourierMultiplier physicalMixedBigLocalPullback
    physicalRootPlannedFourierMultiplier physicalRootEffectiveFourierMultiplier
  dsimp only [physicalSelectedDecoratedPhase]
  simp only [one_mul]
  exact physical_selected_birth_multiplier_norm_le _ _ _ _ _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_edge_factor
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k (some (.inr j)) s) :
    physicalRootMixedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis
        (some (.inr j)) s ev =
      physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis
        (some (.inr j)) (fun _ => ∅) s ev *
      physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis
        (some (.inr j)) s ev := by
  unfold physicalRootMixedFourierPhase physicalRootMixedFourierMultiplier
    physicalMixedBigLocalPullback physicalRootPlannedFourierPhase
    physicalRootPlannedFourierMultiplier physicalRootEffectiveFourierPhase
    physicalRootEffectiveFourierMultiplier physicalRootMixedLocalPhase
    physicalMixedBigEventPullback physicalRootPlannedLocalPhase physicalRootEffectiveLocalPhase
  dsimp only [physicalSelectedDecoratedPhase]
  simp only [one_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_ghost_factor
    (j : Fin (n + 2))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k (some (.inl j)) s) :
    physicalRootMixedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis
        (some (.inl j)) s ev =
      physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis
        (some (.inl j)) s ev := by
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_permutation_factor
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k none s) :
    physicalRootMixedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis
        none s ev = 1 := by
  change (1 : ℂ) * 1 = 1
  exact mul_one _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_edge_multiplier_untouched
    (j : Fin (n + 1))
    (hj : j ∉ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code)
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k (some (.inr j)) s) :
    physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis
        (some (.inr j)) s ev = 1 := by
  unfold physicalRootMixedFourierMultiplier physicalMixedBigLocalPullback
    physicalRootPlannedFourierMultiplier physicalRootEffectiveFourierMultiplier
  dsimp only [physicalSelectedDecoratedPhase]
  simp only [one_mul]
  exact physical_selected_edge_multiplier_untouched _ _ _ code ν encode j hj _
end Root
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_operator_list_action_map {I K X : Type*}
    (row : I → (X → ℂ) → X → ℂ) (tag : K → I) (ks : List K) (f : X → ℂ) :
    finiteOperatorListAction row (ks.map tag) f =
      finiteOperatorListAction (fun k => row (tag k)) ks f := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, finiteOperatorListAction, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_tag_before_edge {n : ℕ} (j : Fin n) :
    physicalSelectedFineTag n (4 * j.val + 1) = none := by
  have hi : 4 * j.val + 1 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 1) % 4 = 0 := by omega
  have h2 : ¬ (4 * j.val + 1) % 4 = 2 := by omega
  simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_neg h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_tag_after_edge {n : ℕ} (j : Fin n) :
    physicalSelectedFineTag n (4 * j.val + 3) = none := by
  have hi : 4 * j.val + 3 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 3) % 4 = 0 := by omega
  have h2 : ¬ (4 * j.val + 3) % 4 = 2 := by omega
  simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_neg h2]
section Grouped
variable {X : Type*} {n : ℕ}
  (row : Option (Fin (n + 1) ⊕ Fin n) → (X → ℂ) → X → ℂ)
end Grouped
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierRow :
    Option (Fin (n + 2) ⊕ Fin (n + 1)) →
      (PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ) →
      PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  physicalMixedWordRow (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) a) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) (physicalRootMixedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_word_rows
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
      code encode ν f L x =
    finiteOperatorListAction
      (physicalRootFourierRow (n := n) groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
        code encode ν)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (fun s => f s.2) ((physicalGroupResidueVector r, L), x) := rfl
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Rows
variable {S G I V K : Type} [Fintype S] [Fintype G] [dG : DecidableEq G]
  [Fintype I] [dS : DecidableEq S] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
  (phase : ∀ tag s, PhysicalMixedWordEvent (ell := ell) n shared B A Δ D tag s → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_row_joint_average
    (hphase : ∀ s e, phase none s e = 1)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase none F s =
      physicalSmallBigJointAverage F s := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalMixedWordRow finiteLocalPhasedRow
  rw [physical_small_big_joint_average_eq_sum]
  let _ := physicalMixedWordEventFintype (ell := ell) (V := V) n shared B A Δ D
  apply Finset.sum_congr
  · ext ev
    exact iff_of_true (@Finset.mem_univ _ _ ev) (@Finset.mem_univ _ _ ev)
  · intro ev _
    simp only [physicalMixedWordWeight, physicalMixedWordTarget]
    erw [hphase, mul_one]
    rfl
end Rows
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_permutation_row
    (f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ) :
    physicalRootFourierRow (n := n) groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν none f =
      physicalSmallBigJointAverage (S := ↥groupsᶜ) (G := Fin M)
        (Ps := fun s => P s.val) (P := fun g => ↥(P (e.symm g).val))
        (Z := fun g => UnrestrictedResidueParticle (fun p : P (e.symm g).val => p.val))
        (J := J) (ell := ell) (M := fun _ => J + ell) (B := B) f := by
  funext s
  exact physical_mixed_word_row_joint_average (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) a) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) (physicalRootMixedFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν hPs hPb hdis)
    (fun y ev => physical_root_fourier_permutation_factor groups e patterns C hC k V ζ K θ β ρ
      code encode ν hPs hPb hdis y ev) f s
end Root
end Bounty
end
end
section
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (j : Fin (n + 1))
  (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
  (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEdgeKey :
    PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) :=
  (j, ev.1, s.1.2, ev.2.2.1)
variable (hPs : ∀ (g : ↥groupsᶜ) p, p ∈ P g.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
  (hdis : ∀ (g : ↥groupsᶜ) (h : Fin M), Disjoint (P g.val) (P (reindex.symm h).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveEdgeEvent :
    PhysicalFullEdgeEvent (fun g => C ev.1.val (reindex.symm g).val)
      (k (n - j.val) ev.1.val * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)) s.2 :=
  let key := physicalRootEdgeKey groups reindex patterns C k j s ev
  let cuts := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C z.2.1.val (reindex.symm g).val
  let prefixes := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      physicalSharedPrefix z.2.2.1
  let steps := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - z.1.val) z.2.1.val
  physicalMixedEffectiveBigEventEquiv hPs hPb hdis cuts prefixes steps B
    (some (.inr key) : Option (Fin (n + 2) ⊕ _)) s.2 ⟨ev.2.1, ev.2.2.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveEdgeWeight
    (V : Fin N → ℝ) (β : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ) : ℝ :=
  let cut := fun g => C ev.1.val (reindex.symm g).val
  let step := k (n - j.val) ev.1.val *
    (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)
  fullActiveEdgeEventWeight (fun g (p : P (reindex.symm g).val) => p.val)
    (fun g => physicalFullSharedIndices (cut g)) B
    (fun _ => PhysicalAuxLabels (fun g => P (reindex.symm g).val) cut)
    (physicalFullEdgeDelta cut step) (physicalFullEdgeD cut)
    (fun _ aux => physicalAuxMass (fun g => V (reindex.symm g).val) cut aux)
    (fun g p => β g p / V (reindex.symm g).val) ρ (fun g => V (reindex.symm g).val)
    s.2 (physicalRootEffectiveEdgeEvent groups reindex patterns C k j s ev hPs hPb hdis)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {S K V : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_big_target
    (tag : Option (V ⊕ K)) (x : PhysicalFullBoundedState P J ell B)
    (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) tag x) :
    fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalFullEdgeDelta (C key)
        (k key * (physicalSharedProduct (d key) : ℕ)))
      (fun key => physicalFullEdgeD (C key)) tag x
      (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B tag x e) =
    fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) tag x e :=
  full_permutation_parameter_target _ _ B _ _ _ _ _
    (fun key => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun key c a g p =>
      physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    tag x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_big_auxiliary
    (key : K) (x : PhysicalFullBoundedState P J ell B)
    (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key))
      (some (.inr key) : Option (V ⊕ K)) x) :
    (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B
      (some (.inr key) : Option (V ⊕ K)) x e).1 = e.1 :=
  full_active_parameter_auxiliary _ _ B _ _ _ _ _
    (funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun c a g p =>
      physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_key_coefficient
    (ζ : K → ℝ)
    (coeff : ∀ key, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C key) → ℂ)
    (key : K) (x : PhysicalFullBoundedState P J ell B)
    (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key))
      (some (.inr key) : Option (V ⊕ K)) x) :
    physicalFullKeyCoefficientPhase C
      (fun key => k key * (physicalSharedProduct (d key) : ℕ)) ζ coeff
      (some (.inr key) : Option (V ⊕ K)) x
      (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B
        (some (.inr key) : Option (V ⊕ K)) x e) =
    physicalActiveCoefficient (C key) (C key) (C key) (ζ key) (coeff key)
      (fun g => (x g).1)
      (fun g => (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key))
        (some (.inr key) : Option (V ⊕ K)) x e g).1) e.1 := by
  dsimp only [physicalFullKeyCoefficientPhase]
  rw [physical_mixed_effective_big_target, physical_mixed_effective_big_auxiliary]
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (j : Fin (n + 1))
  (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
  (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s)
  (hPs : ∀ (g : ↥groupsᶜ) p, p ∈ P g.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
  (hdis : ∀ (g : ↥groupsᶜ) (h : Fin M), Disjoint (P g.val) (P (reindex.symm h).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_edge_auxiliary :
    (physicalRootEffectiveEdgeEvent groups reindex patterns C k j s ev hPs hPb hdis).1 =
      ev.2.1 := by
  unfold physicalRootEffectiveEdgeEvent
  exact physical_mixed_effective_big_auxiliary hPs hPb hdis _ _ _ B _ _ _
end Root
end Bounty
end
end
end
