import Mathlib

private def sumset (X Y : Finset ℤ) : Finset ℤ :=
  (X ×ˢ Y).image (fun x : ℤ × ℤ => x.1 + x.2)

private lemma mem_sumset (X Y : Finset ℤ) (z : ℤ) :
    z ∈ sumset X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + y = z := by
  simp only [sumset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
    exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), ⟨hx, hy⟩, h⟩

private lemma sumset_comm (X Y : Finset ℤ) : sumset X Y = sumset Y X := by
  ext z
  simp only [mem_sumset]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, x, hx, by omega⟩
  · rintro ⟨y, hy, x, hx, h⟩
    exact ⟨x, hx, y, hy, by omega⟩

private lemma sumset_assoc (X Y Z : Finset ℤ) :
    sumset (sumset X Y) Z = sumset X (sumset Y Z) := by
  ext w
  simp only [mem_sumset]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y + z, ⟨y, hy, z, hz, rfl⟩, by omega⟩
  · rintro ⟨x, hx, v, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, by omega⟩

private lemma sumset_empty_right (X : Finset ℤ) : sumset X ∅ = ∅ := by
  simp [sumset]

private lemma sumset_insert_right (X B : Finset ℤ) (b : ℤ) :
    sumset X (insert b B) = sumset X B ∪ X.image (fun x => x + b) := by
  ext z
  simp only [mem_sumset, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, y, rfl | hy, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, hx, y, hy, rfl⟩
  · rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, y, Or.inr hy, rfl⟩
    · exact ⟨x, hx, b, Or.inl rfl, rfl⟩

private lemma card_translate (X : Finset ℤ) (b : ℤ) :
    (X.image (fun x => x + b)).card = X.card := by
  apply Finset.card_image_of_injective
  intro x y h
  dsimp at h
  omega

private lemma card_le_sumset_left (X Y : Finset ℤ) (hX : X.Nonempty) :
    Y.card ≤ (sumset X Y).card := by
  obtain ⟨x, hx⟩ := hX
  have hsub : Y.image (fun y => x + y) ⊆ sumset X Y := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [mem_sumset]
    exact ⟨x, hx, y, hy, rfl⟩
  have hcard : (Y.image (fun y => x + y)).card = Y.card := by
    apply Finset.card_image_of_injective
    intro u v h
    dsimp at h
    omega
  calc Y.card = (Y.image (fun y => x + y)).card := hcard.symm
    _ ≤ (sumset X Y).card := Finset.card_le_card hsub

private lemma exists_min_cross (f g : Finset ℤ → ℕ) (S : Finset (Finset ℤ))
    (hS : S.Nonempty) (hg : ∀ Y ∈ S, 0 < g Y) :
    ∃ X ∈ S, ∀ Y ∈ S, f X * g Y ≤ f Y * g X := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hS
    simp at hx
  | @insert Z S' hZ ih =>
    by_cases hS' : S'.Nonempty
    · obtain ⟨X, hXS', hXmin⟩ := ih hS' (fun Y hY => hg Y (Finset.mem_insert_of_mem hY))
      by_cases hcmp : f Z * g X ≤ f X * g Z
      · refine ⟨Z, Finset.mem_insert_self Z S', ?_⟩
        intro Y hY
        rcases Finset.mem_insert.mp hY with rfl | hYS'
        · exact le_refl _
        · have h1 := hXmin Y hYS'
          have hXpos : 0 < g X := hg X (Finset.mem_insert_of_mem hXS')
          have hmul : (f Z * g Y) * g X ≤ (f Y * g Z) * g X := by
            calc (f Z * g Y) * g X = (f Z * g X) * g Y := by ring
              _ ≤ (f X * g Z) * g Y := Nat.mul_le_mul_right (g Y) hcmp
              _ = (f X * g Y) * g Z := by ring
              _ ≤ (f Y * g X) * g Z := Nat.mul_le_mul_right (g Z) h1
              _ = (f Y * g Z) * g X := by ring
          exact Nat.le_of_mul_le_mul_right hmul hXpos
      · refine ⟨X, Finset.mem_insert_of_mem hXS', ?_⟩
        intro Y hY
        rcases Finset.mem_insert.mp hY with rfl | hYS'
        · omega
        · exact hXmin Y hYS'
    · refine ⟨Z, Finset.mem_insert_self Z S', ?_⟩
      intro Y hY
      rcases Finset.mem_insert.mp hY with rfl | hYS'
      · exact le_refl _
      · exact absurd ⟨Y, hYS'⟩ hS'

private lemma petridis_induction (A C X : Finset ℤ) (hXsub : X ⊆ C)
    (hXmin : ∀ Y : Finset ℤ, Y ⊆ C → (sumset X A).card * Y.card ≤ (sumset Y A).card * X.card)
    (B : Finset ℤ) :
    X.card * (sumset (sumset X A) B).card ≤ (sumset X A).card * (sumset X B).card := by
  induction B using Finset.induction_on with
  | empty =>
    rw [sumset_empty_right, sumset_empty_right]
    simp
  | @insert b B' hb ih =>
    let S : Finset ℤ := X.filter (fun x => x + b ∈ sumset X B')
    have hSsub : S ⊆ C := Finset.Subset.trans (Finset.filter_subset _ _) hXsub
    have hSmin : (sumset X A).card * S.card ≤ (sumset S A).card * X.card := hXmin S hSsub
    have hinter1 : sumset X B' ∩ X.image (fun x => x + b) = S.image (fun x => x + b) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, S]
      constructor
      · rintro ⟨hz, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
        exact ⟨hz, x, hx, rfl⟩
    have hcard1 : (sumset X (insert b B')).card + S.card = (sumset X B').card + X.card := by
      have h := Finset.card_union_add_card_inter (sumset X B') (X.image (fun x => x + b))
      rw [← sumset_insert_right, hinter1, card_translate, card_translate] at h
      exact h
    have hsub2 : (sumset S A).image (fun x => x + b) ⊆
        sumset (sumset X A) B' ∩ (sumset X A).image (fun x => x + b) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [mem_sumset] at hw
      obtain ⟨s, hs, a, ha, rfl⟩ := hw
      have hsX : s ∈ X := (Finset.mem_filter.mp hs).1
      have hsb : s + b ∈ sumset X B' := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_inter]
      constructor
      · rw [mem_sumset] at hsb
        obtain ⟨x', hx', b', hb', hxb⟩ := hsb
        rw [mem_sumset]
        refine ⟨x' + a, ?_, b', hb', by omega⟩
        rw [mem_sumset]
        exact ⟨x', hx', a, ha, rfl⟩
      · rw [Finset.mem_image]
        refine ⟨s + a, ?_, rfl⟩
        rw [mem_sumset]
        exact ⟨s, hsX, a, ha, rfl⟩
    have hinter2 : (sumset S A).card ≤
        (sumset (sumset X A) B' ∩ (sumset X A).image (fun x => x + b)).card := by
      calc (sumset S A).card = ((sumset S A).image (fun x => x + b)).card :=
            (card_translate (sumset S A) b).symm
        _ ≤ (sumset (sumset X A) B' ∩ (sumset X A).image (fun x => x + b)).card :=
            Finset.card_le_card hsub2
    have hcard2 : (sumset (sumset X A) (insert b B')).card + (sumset S A).card ≤
        (sumset (sumset X A) B').card + (sumset X A).card := by
      have h := Finset.card_union_add_card_inter
        (sumset (sumset X A) B') ((sumset X A).image (fun x => x + b))
      rw [← sumset_insert_right, card_translate] at h
      omega
    have hcomb : X.card * (sumset (sumset X A) (insert b B')).card + (sumset X A).card * S.card ≤
        (sumset X A).card * (sumset X (insert b B')).card + (sumset X A).card * S.card := by
      calc X.card * (sumset (sumset X A) (insert b B')).card + (sumset X A).card * S.card
          ≤ X.card * (sumset (sumset X A) (insert b B')).card + (sumset S A).card * X.card :=
            Nat.add_le_add_left hSmin _
        _ = X.card * ((sumset (sumset X A) (insert b B')).card + (sumset S A).card) := by ring
        _ ≤ X.card * ((sumset (sumset X A) B').card + (sumset X A).card) :=
            Nat.mul_le_mul_left _ hcard2
        _ = X.card * (sumset (sumset X A) B').card + X.card * (sumset X A).card := by ring
        _ ≤ (sumset X A).card * (sumset X B').card + X.card * (sumset X A).card :=
            Nat.add_le_add_right ih _
        _ = (sumset X A).card * ((sumset X B').card + X.card) := by ring
        _ = (sumset X A).card * ((sumset X (insert b B')).card + S.card) := by rw [hcard1]
        _ = (sumset X A).card * (sumset X (insert b B')).card + (sumset X A).card * S.card := by ring
    exact Nat.le_of_add_le_add_right hcomb

theorem Conjectures.Goldbach.AcantRuzsaS08 : (by
  classical
  exact ∀ A C : Finset ℤ, C.card * ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card ≤ ((((A) ×ˢ (C)).image (fun x : ℤ × ℤ => x.1+x.2))).card ^ 2) := by
  classical
  intro A C
  change C.card * (sumset A A).card ≤ (sumset A C).card ^ 2
  by_cases hC : C = ∅
  · subst hC
    simp
  · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC
    let T : Finset (Finset ℤ) := C.powerset.filter (fun Y => Y.Nonempty)
    have hTne : T.Nonempty :=
      ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl C), hCne⟩⟩
    have hTpos : ∀ Y ∈ T, 0 < Y.card := by
      intro Y hY
      exact (Finset.mem_filter.mp hY).2.card_pos
    obtain ⟨X, hXT, hXminT⟩ :=
      exists_min_cross (fun Y => (sumset Y A).card) (fun Y => Y.card) T hTne hTpos
    have hXsub : X ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hXT).1
    have hXne : X.Nonempty := (Finset.mem_filter.mp hXT).2
    have hXmin : ∀ Y : Finset ℤ, Y ⊆ C → (sumset X A).card * Y.card ≤ (sumset Y A).card * X.card := by
      intro Y hYsub
      by_cases hY : Y = ∅
      · subst hY
        simp
      · have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY
        have hYT : Y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYsub, hYne⟩
        exact hXminT Y hYT
    have hpet := petridis_induction A C X hXsub hXmin A
    have hleAA : (sumset A A).card ≤ (sumset (sumset X A) A).card := by
      rw [sumset_assoc]
      exact card_le_sumset_left X (sumset A A) hXne
    have hstep1 : X.card * (sumset A A).card ≤ (sumset X A).card * (sumset X A).card :=
      le_trans (Nat.mul_le_mul_left _ hleAA) hpet
    have hCmin : (sumset X A).card * C.card ≤ (sumset A C).card * X.card := by
      have h := hXmin C (Finset.Subset.refl C)
      rwa [sumset_comm C A] at h
    have hXleC : X.card ≤ C.card := Finset.card_le_card hXsub
    have h1 : (C.card * (sumset A A).card) * (C.card * X.card) ≤
        ((sumset A C).card ^ 2) * (C.card * X.card) := by
      calc (C.card * (sumset A A).card) * (C.card * X.card)
          = (X.card * (sumset A A).card) * (C.card * C.card) := by ring
        _ ≤ ((sumset X A).card * (sumset X A).card) * (C.card * C.card) :=
            Nat.mul_le_mul_right _ hstep1
        _ = ((sumset X A).card * C.card) * ((sumset X A).card * C.card) := by ring
        _ ≤ ((sumset A C).card * X.card) * ((sumset A C).card * X.card) :=
            Nat.mul_le_mul hCmin hCmin
        _ = ((sumset A C).card ^ 2) * (X.card * X.card) := by ring
        _ ≤ ((sumset A C).card ^ 2) * (C.card * X.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hXleC)
    have hpos : 0 < C.card * X.card := Nat.mul_pos hCne.card_pos hXne.card_pos
    exact Nat.le_of_mul_le_mul_right h1 hpos
