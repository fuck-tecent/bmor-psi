import Mathlib

/-- The hub has three marked elements, one for each private pair. -/
private def cuiHuSeed : Finset (Finset (Fin 9)) :=
  let H : Finset (Fin 9) := {0, 1, 2}
  let P₁ : Finset (Fin 9) := {3, 4}
  let P₂ : Finset (Fin 9) := {5, 6}
  let P₃ : Finset (Fin 9) := {7, 8}
  {∅,
    H.erase 0 ∪ P₁, H.erase 1 ∪ P₂, H.erase 2 ∪ P₃,
    H ∪ P₁, H ∪ P₂, H ∪ P₃,
    H ∪ P₁ ∪ P₂, H ∪ P₁ ∪ P₃, H ∪ P₂ ∪ P₃,
    H ∪ P₁ ∪ P₂ ∪ P₃}

private def cuiHuPrivatePoints : Finset (Fin 9) := {3, 4, 5, 6, 7, 8}

private theorem cuiHuSeed_union_closed :
    ∀ A ∈ cuiHuSeed, ∀ B ∈ cuiHuSeed, A ∪ B ∈ cuiHuSeed := by
  decide +kernel

private theorem cuiHuSeed_counts :
    (∅ : Finset (Fin 9)) ∈ cuiHuSeed ∧
      (Finset.univ : Finset (Fin 9)) ∈ cuiHuSeed ∧
      (∀ A ∈ cuiHuSeed, A.Nonempty → 4 ≤ A.card) ∧
      (∃ A ∈ cuiHuSeed, A.card = 4) ∧
      cuiHuSeed.card = 11 ∧ cuiHuPrivatePoints.card = 6 ∧
      (∀ i ∈ cuiHuPrivatePoints, (cuiHuSeed.filter fun A => i ∈ A).card = 5) := by
  decide +kernel

theorem Conjectures.Erdos.CuiHuQ3InfiniteDisproof : (∀ h : ℕ, 5 ≤ h → ∃ F : Finset (Finset (Fin (h + 6))), (∅ : Finset (Fin (h + 6))) ∈ F ∧ (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧ (∀ i : Fin (h + 6), ∃ A ∈ F, i ∈ A) ∧ (∀ A ∈ F, A.Nonempty → h + 1 ≤ A.card) ∧ (∃ A ∈ F, A.card = h + 1) ∧ ((Finset.univ : Finset (Fin (h + 6))).filter (fun i => F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card)).card < h + 1) := by
  intro h hh
  let e : Fin 9 ↪ Fin (h + 6) := Fin.castLEEmb (by omega)
  let seedPoints : Finset (Fin (h + 6)) := Finset.univ.map e
  let common : Finset (Fin (h + 6)) := Finset.univ \ seedPoints
  -- Extend the hub by adjoining the remaining points to every nonempty seed set.
  let lift (A : Finset (Fin 9)) : Finset (Fin (h + 6)) :=
    A.map e ∪ if A.Nonempty then common else ∅
  have outsideCommon (i : Fin 9) : e i ∉ common := by
    simp [common, seedPoints, Finset.mem_map']
  have memLift (i : Fin 9) (A : Finset (Fin 9)) : e i ∈ lift A ↔ i ∈ A := by
    by_cases hA : A.Nonempty <;> simp [lift, hA, outsideCommon i, Finset.mem_map']
  have liftInjective : Function.Injective lift := by
    intro A B hAB
    ext i
    rw [← memLift i A, ← memLift i B, hAB]
  let liftEmbedding : Finset (Fin 9) ↪ Finset (Fin (h + 6)) := ⟨lift, liftInjective⟩
  let F := cuiHuSeed.map liftEmbedding
  have liftEmpty : lift ∅ = ∅ := by simp [lift]
  have liftUniv : lift Finset.univ = Finset.univ := by
    simp only [lift, Finset.univ_nonempty, ite_true]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have liftUnion (A B : Finset (Fin 9)) : lift (A ∪ B) = lift A ∪ lift B := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [liftEmpty]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [liftEmpty]
    have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    simp only [lift, ite_eq_left hA, ite_eq_left hB, ite_eq_left hAB, Finset.map_union]
    exact Finset.union_union_distrib_right _ _ _
  have commonCard : common.card = h + 6 - 9 := by
    dsimp only [common, seedPoints]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_map, Finset.card_fin]
  have liftCard (A : Finset (Fin 9)) (hA : A.Nonempty) :
      (lift A).card = A.card + common.card := by
    have disjointCommon : Disjoint (A.map e) common := by
      apply Finset.disjoint_left.mpr
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact outsideCommon j
    simp only [lift, ite_eq_left hA, Finset.card_union_of_disjoint disjointCommon, Finset.card_map]
  have liftFrequency (i : Fin 9) :
      (F.filter fun A => e i ∈ A).card = (cuiHuSeed.filter fun A => i ∈ A).card := by
    dsimp only [F]
    rw [Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun A _ => memLift i A)
  obtain ⟨seedEmpty, seedUniv, seedMin, seedAttainsMin, seedCard, privateCard, seedFrequency⟩ :=
    cuiHuSeed_counts
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← liftEmpty]
    exact Finset.mem_map_of_mem liftEmbedding seedEmpty
  · intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hY
    change lift A ∪ lift B ∈ F
    rw [← liftUnion]
    exact Finset.mem_map_of_mem liftEmbedding (cuiHuSeed_union_closed A hA B hB)
  · have full : (Finset.univ : Finset (Fin (h + 6))) ∈ F := by
      rw [← liftUniv]
      exact Finset.mem_map_of_mem liftEmbedding seedUniv
    intro i
    exact ⟨Finset.univ, full, Finset.mem_univ i⟩
  · intro X hX hXne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hX
    change (lift A).Nonempty at hXne
    have hAne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp only [liftEmpty, Finset.not_nonempty_empty] at hXne
      · exact hAne
    change h + 1 ≤ (lift A).card
    rw [liftCard A hAne, commonCard]
    have minimum := seedMin A hA hAne
    omega
  · obtain ⟨A, hA, hAc⟩ := seedAttainsMin
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨lift A, Finset.mem_map_of_mem liftEmbedding hA, ?_⟩
    rw [liftCard A hAne, commonCard, hAc]
    omega
  · let privatePoints := cuiHuPrivatePoints.map e
    have familyCard : F.card = 11 := (Finset.card_map _).trans seedCard
    have privatePointsCard : privatePoints.card = 6 := (Finset.card_map _).trans privateCard
    have abundantSubset :
        (Finset.univ.filter fun i => F.card ≤ 2 * (F.filter fun A => i ∈ A).card) ⊆
          Finset.univ \ privatePoints := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hPrivate
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hPrivate
      have abundant := (Finset.mem_filter.mp hi).2
      rw [familyCard, liftFrequency j, seedFrequency j hj] at abundant
      omega
    have remainingCard : (Finset.univ \ privatePoints).card = h := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, privatePointsCard]
      omega
    have bound := Finset.card_le_card abundantSubset
    omega
