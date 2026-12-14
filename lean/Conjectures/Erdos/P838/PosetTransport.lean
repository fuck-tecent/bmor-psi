import Conjectures.Erdos.P838.PosetShiftOrder
import Conjectures.Erdos.P838.PosetPartition

noncomputable section
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*} {T : Finset α} {a u : α → ℝ} {d : ℝ}

def massInterval (T : Finset α) (a u : α → ℝ) (d : ℝ) (i : α) : Set ℝ :=
  Set.Ico (prefixMass T a u i + d) (prefixMass T a u i + a i + d)

private theorem prefix_nonneg (ha : ∀ i ∈ T, 0 ≤ a i) (i : α) : 0 ≤ prefixMass T a u i :=
  Finset.sum_nonneg fun j hj => ha j (Finset.mem_filter.mp hj).1

private theorem prefix_add_le (ha : ∀ i ∈ T, 0 ≤ a i) {i j : α} (hi : i ∈ T) (hij : u i < u j) :
    prefixMass T a u i + a i ≤ prefixMass T a u j := by
  unfold prefixMass
  have hs : insert i (T.filter fun k => u k < u i) ⊆ T.filter fun k => u k < u j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨hi, hij⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans hij⟩
  have hn : i ∉ T.filter (fun k => u k < u i) := by simp
  simpa [Finset.sum_insert hn, add_comm] using
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun k hk _ => ha k (Finset.mem_filter.mp hk).1)

private theorem prefix_add_le_total (ha : ∀ i ∈ T, 0 ≤ a i) {i : α} (hi : i ∈ T) :
    prefixMass T a u i + a i ≤ ∑ j ∈ T, a j := by
  unfold prefixMass
  have hn : i ∉ T.filter (fun k => u k < u i) := by simp
  simpa [Finset.sum_insert hn, add_comm] using Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset hi (Finset.filter_subset (fun k => u k < u i) T)) (fun j hj _ => ha j hj)

private theorem massInterval_disjoint (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) :
    (T : Set α).PairwiseDisjoint (massInterval T a u d) := by
  intro i hi j hj hne
  rcases lt_or_gt_of_ne (fun he => hne (hu hi hj he)) with hij | hji
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    linarith [hx.2, hy.1, prefix_add_le ha hi hij]
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    linarith [hx.1, hy.2, prefix_add_le ha hj hji]

private theorem massInterval_sub (ha : ∀ i ∈ T, 0 ≤ a i) {i : α} (hi : i ∈ T) :
    massInterval T a u d i ⊆ Set.Ico d ((∑ j ∈ T, a j) + d) := by
  intro t ht
  exact ⟨by linarith [ht.1, prefix_nonneg (u := u) ha i], by linarith [ht.2, prefix_add_le_total (u := u) ha hi]⟩

private theorem massInterval_union (ha : ∀ i ∈ T, 0 < a i) (hu : Set.InjOn u (T : Set α)) :
    (⋃ i ∈ T, massInterval T a u d i) = Set.Ico d ((∑ j ∈ T, a j) + d) := by
  ext t
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, hti⟩
    exact massInterval_sub (fun i hi => (ha i hi).le) hi hti
  · intro hti
    let l : α → ℝ := fun i => prefixMass T a u i + d
    have hsep : (T : Set α).Pairwise (fun i j => l i + a i ≤ l j ∨ l j + a j ≤ l i) := by
      intro i hi j hj hne
      rcases lt_or_gt_of_ne (fun he => hne (hu hi hj he)) with hlt | hgt
      · exact Or.inl (by dsimp [l]; linarith [prefix_add_le (fun x hx => (ha x hx).le) hi hlt])
      · exact Or.inr (by dsimp [l]; linarith [prefix_add_le (fun x hx => (ha x hx).le) hj hgt])
    have hle : d ≤ (∑ j ∈ T, a j) + d := by linarith [Finset.sum_nonneg fun i hi => (ha i hi).le]
    have hbounds (i : α) (hi : i ∈ T) : d ≤ l i ∧ l i + a i ≤ (∑ j ∈ T, a j) + d := by
      dsimp [l]
      exact ⟨by linarith [prefix_nonneg (u := u) (fun x hx => (ha x hx).le) i],
        by linarith [prefix_add_le_total (u := u) (fun x hx => (ha x hx).le) hi]⟩
    obtain ⟨i, hi, hti⟩ := (packed_intervals ha hsep hle hbounds).2 (by ring) t hti
    refine ⟨i, hi, hti.1, ?_⟩
    dsimp [l] at hti
    linarith [hti.2]

private def transportSet (T : Finset α) (a u : α → ℝ) (d : ℝ) (i j : α) : Set ℝ :=
  massInterval T a u d i ∩ massInterval T a u 0 j

def transport (T : Finset α) (a u : α → ℝ) (d : ℝ) (i j : α) : ℝ :=
  volume.real (transportSet T a u d i j)

theorem transport_nonneg (i j : α) : 0 ≤ transport T a u d i j := ENNReal.toReal_nonneg

private theorem transportSet_meas (i j : α) : MeasurableSet (transportSet T a u d i j) :=
  measurableSet_Ico.inter measurableSet_Ico

private theorem transportSet_finite (i j : α) : volume (transportSet T a u d i j) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [massInterval, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_left)

private theorem transportSet_disjoint (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) :
    (↑(T ×ˢ T : Finset (α × α)) : Set (α × α)).PairwiseDisjoint (fun p => transportSet T a u d p.1 p.2) := by
  intro p hp q hq hne
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
  by_cases h : p.1 = q.1
  · exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp
      (massInterval_disjoint ha hu hp2 hq2 (fun he => hne (Prod.ext h he))) hx.2 hy.2
  · exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp
      (massInterval_disjoint ha hu hp1 hq1 h) hx.1 hy.1

theorem transport_row_le (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) {i : α} (hi : i ∈ T) :
    ∑ j ∈ T, transport T a u d i j ≤ a i := by
  have hdis : (T : Set α).PairwiseDisjoint (transportSet T a u d i) := by
    intro j hj k hk hne
    exact Set.disjoint_left.mpr fun t ht ht' =>
      Set.disjoint_left.mp (massInterval_disjoint ha hu hj hk hne) ht.2 ht'.2
  unfold transport
  rw [← measureReal_biUnion_finset hdis (fun j _ => transportSet_meas i j) (fun j _ => transportSet_finite i j)]
  have h : (⋃ j ∈ T, transportSet T a u d i j) ⊆ massInterval T a u d i := by
    simp only [Set.iUnion_subset_iff]
    exact fun _ _ => Set.inter_subset_left
  have he : volume.real (massInterval T a u d i) = a i := by
    rw [massInterval, Real.volume_real_Ico_of_le (by linarith [ha i hi])]
    ring
  rw [← he]
  exact measureReal_mono h (by rw [massInterval, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem transport_col_le (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) {j : α} (hj : j ∈ T) :
    ∑ i ∈ T, transport T a u d i j ≤ a j := by
  have hdis : (T : Set α).PairwiseDisjoint (fun i => transportSet T a u d i j) := by
    intro i hi k hk hne
    exact Set.disjoint_left.mpr fun t ht ht' =>
      Set.disjoint_left.mp (massInterval_disjoint ha hu hi hk hne) ht.1 ht'.1
  unfold transport
  rw [← measureReal_biUnion_finset hdis (fun i _ => transportSet_meas i j) (fun i _ => transportSet_finite i j)]
  have h : (⋃ i ∈ T, transportSet T a u d i j) ⊆ massInterval T a u 0 j := by
    simp only [Set.iUnion_subset_iff]
    exact fun _ _ => Set.inter_subset_right
  have he : volume.real (massInterval T a u 0 j) = a j := by
    rw [massInterval, Real.volume_real_Ico_of_le (by linarith [ha j hj])]
    ring
  rw [← he]
  exact measureReal_mono h (by rw [massInterval, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem transport_total (ha : ∀ i ∈ T, 0 < a i) (hu : Set.InjOn u (T : Set α)) (hd : 0 ≤ d) :
    ∑ i ∈ T, ∑ j ∈ T, transport T a u d i j = max ((∑ j ∈ T, a j) - d) 0 := by
  rw [← Finset.sum_product (f := fun p : α × α => transport T a u d p.1 p.2)]
  unfold transport
  rw [← measureReal_biUnion_finset (transportSet_disjoint (fun i hi => (ha i hi).le) hu)
    (fun p _ => transportSet_meas p.1 p.2) (fun p _ => transportSet_finite p.1 p.2)]
  have he : (⋃ p ∈ T ×ˢ T, transportSet T a u d p.1 p.2) =
      (⋃ i ∈ T, massInterval T a u d i) ∩ (⋃ j ∈ T, massInterval T a u 0 j) := by
    ext t
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff, Prod.exists, Finset.mem_product, transportSet]
    exact ⟨fun ⟨i, j, ⟨hi, hj⟩, hx, hy⟩ => ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩,
      fun ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩ => ⟨i, j, ⟨hi, hj⟩, hx, hy⟩⟩
  rw [he, massInterval_union ha hu, massInterval_union ha hu, Set.Ico_inter_Ico, add_zero, max_eq_left hd,
    min_eq_right (le_add_of_nonneg_right hd), Real.volume_real_Ico]

theorem transport_move_ge {s : Finset α} {π : α → ℝ} (hπ : IsLaw s π) (hT : T ⊆ s)
    (ha : ∀ i ∈ T, 0 ≤ a i) (hle : ∀ i ∈ T, a i ≤ π i)
    (hu : Set.InjOn u (T : Set α)) {δ : ℝ} (hδ : ∀ i ∈ s, π i ≤ δ) (hd : 0 ≤ d)
    {i j : α} (hi : i ∈ T) (hj : j ∈ T) (ht : 0 < transport T a u d i j) :
    d - δ ≤ midrank s π u j - midrank s π u i := by
  have hne : (transportSet T a u d i j).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    unfold transport at ht
    simp [he] at ht
  obtain ⟨t, ht₁, ht₂⟩ := hne
  have hmono : u i ≤ u j := by
    by_contra hn
    have he := prefix_add_le ha hj (lt_of_not_ge hn)
    linarith [ht₁.1, ht₂.2]
  rcases hmono.eq_or_lt with h | h
  · have he := hu hi hj h
    subst j
    have htδ := hδ i (hT hi)
    linarith [ht₁.1, ht₂.2, hle i hi]
  · let A := T.filter (fun k => u i ≤ u k ∧ u k < u j)
    let B := s.filter (fun k => u i ≤ u k ∧ u k < u j)
    have hAB : A ⊆ B := by
      intro x hx
      obtain ⟨hxT, hx'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hT hxT, hx'⟩
    have hsplit (Z : Finset α) (b : α → ℝ) :
        prefixMass Z b u i + (∑ k ∈ Z.filter (fun k => u i ≤ u k ∧ u k < u j), b k) = prefixMass Z b u j := by
      unfold prefixMass
      rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hZ, hlt⟩ | ⟨hZ, hboth⟩)
          · exact ⟨hZ, hlt.trans h⟩
          · exact ⟨hZ, hboth.2⟩
        · intro hk
          rcases lt_or_ge (u k) (u i) with hlt | hge
          · exact Or.inl ⟨hk.1, hlt⟩
          · exact Or.inr ⟨hk.1, hge, hk.2⟩
      · exact Finset.disjoint_left.mpr fun k hk hk' =>
          (not_le_of_gt (Finset.mem_filter.mp hk).2) (Finset.mem_filter.mp hk').2.1
    have hA : ∑ k ∈ A, a k ≤ ∑ k ∈ B, π k :=
      (Finset.sum_le_sum fun k hk => hle k (Finset.mem_filter.mp hk).1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hAB (fun k hk _ => (hπ.pos k (Finset.mem_filter.mp hk).1).le))
    have hsA := hsplit T a
    have hsB := hsplit s π
    change prefixMass T a u i + (∑ k ∈ A, a k) = prefixMass T a u j at hsA
    change prefixMass s π u i + (∑ k ∈ B, π k) = prefixMass s π u j at hsB
    have ht₁' : prefixMass T a u i + d ≤ t := ht₁.1
    have h'' : t < prefixMass T a u j + a j := by simpa [massInterval] using ht₂.2
    unfold midrank
    linarith [hle j hj, hδ i (hT hi), hδ j (hT hj)]

theorem transport_order (ha : ∀ i ∈ T, 0 ≤ a i) (hd : 0 ≤ d) {i j : α} (hj : j ∈ T)
    (ht : 0 < transport T a u d i j) : u i ≤ u j := by
  have hne : (transportSet T a u d i j).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    unfold transport at ht
    simp [he] at ht
  obtain ⟨t, ht₁, ht₂⟩ := hne
  by_contra hn
  have he := prefix_add_le ha hj (lt_of_not_ge hn)
  linarith [ht₁.1, ht₂.2]

def crossingMass (T : Finset α) (a u : α → ℝ) (d : ℝ) (w : α → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, if w i < z ∧ z ≤ w j then transport T a u d i j else 0

theorem crossingMass_le (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) (hd : 0 ≤ d)
    {w : α → ℝ} (hw : ∀ i ∈ T, ∀ j ∈ T, u i ≤ u j → w i ≤ w j) (z : ℝ) : crossingMass T a u d w z ≤ d := by
  let I := (T ×ˢ T).filter (fun p : α × α => w p.1 < z ∧ z ≤ w p.2)
  let b := ∑ i ∈ T.filter (fun i => w i < z), a i
  have hsub : I ⊆ T ×ˢ T := Finset.filter_subset _ _
  have he : crossingMass T a u d w z = ∑ p ∈ I, transport T a u d p.1 p.2 := by
    unfold crossingMass I
    rw [Finset.sum_filter, Finset.sum_product]
  have hdis : (I : Set (α × α)).PairwiseDisjoint (fun p => transportSet T a u d p.1 p.2) :=
    fun i hi j hj hne => transportSet_disjoint ha hu (hsub hi) (hsub hj) hne
  rw [he]
  unfold transport
  rw [← measureReal_biUnion_finset hdis (fun p _ => transportSet_meas p.1 p.2) (fun p _ => transportSet_finite p.1 p.2)]
  have hunion : (⋃ p ∈ I, transportSet T a u d p.1 p.2) ⊆ Set.Ico b (b + d) := by
    simp only [Set.iUnion_subset_iff]
    intro p hp t ht
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := show ((p.1 ∈ T ∧ p.2 ∈ T) ∧ w p.1 < z ∧ z ≤ w p.2) from by
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
      exact ⟨Finset.mem_product.mp hm, hn⟩
    have hlo : b ≤ prefixMass T a u p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hiT, hiz⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hiT, lt_of_not_ge ?_⟩
        exact fun hne => (not_le_of_gt (hiz.trans_le h₄)) (hw _ h₂ _ hiT hne)
      · exact fun i hi _ => ha i (Finset.mem_filter.mp hi).1
    have hhi : prefixMass T a u p.1 + a p.1 ≤ b := by
      unfold prefixMass b
      have hmem : p.1 ∉ T.filter (fun i => u i < u p.1) := by simp
      have hp' : insert p.1 (T.filter (fun i => u i < u p.1)) ⊆ T.filter (fun i => w i < z) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_filter.mpr ⟨h₁, h₃⟩
        · obtain ⟨hiT, hlt⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hiT, (hw _ hiT _ h₁ hlt.le).trans_lt h₃⟩
      simpa [Finset.sum_insert hmem, add_comm] using
        Finset.sum_le_sum_of_subset_of_nonneg hp' (fun i hi _ => ha i (Finset.mem_filter.mp hi).1)
    exact ⟨by linarith [ht.2.1], by linarith [ht.1.2]⟩
  have hh := measureReal_mono (μ := volume) hunion (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rwa [Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left] at hh

theorem transport_mean_move_le (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) (hd : 0 ≤ d)
    {w : α → ℝ} (hw : ∀ i ∈ T, ∀ j ∈ T, u i ≤ u j → w i ≤ w j)
    (hb : ∀ i ∈ T, w i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ T, ∑ j ∈ T, transport T a u d i j * (w j - w i) ≤ d := by
  let K : Finset ℝ := {0, 1} ∪ T.image w
  have h₀ : 0 ∈ K := by simp [K]
  have h₁ : 1 ∈ K := by simp [K]
  have hk (x : ℝ) (hx : x ∈ K) : 0 ≤ x ∧ x ≤ 1 := by
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hb i hi
  have hpoint (i j : α) (hi : i ∈ T) (hj : j ∈ T) :
      transport T a u d i j * (w j - w i) =
        ∑ k ∈ cutAtoms K, if w i ≤ cutValue K k ∧ cutValue K k < w j then
          transport T a u d i j * atomLength K k else 0 := by
    rcases (transport_nonneg (T := T) (a := a) (u := u) (d := d) i j).eq_or_lt with h | h
    · simp [← h]
    have hwise : w i ≤ w j := hw i hi j hj (transport_order ha hd hj h)
    have hw₁ : w i ∈ K := Finset.mem_union_right _ (Finset.mem_image_of_mem w hi)
    have hw₂ : w j ∈ K := Finset.mem_union_right _ (Finset.mem_image_of_mem w hj)
    rw [← sum_atomLengths_interval hw₁ hw₂ hwise, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmem : cutValue K k ∈ Set.Ico (w i) (w j)
    · rw [ite_eq_left hmem, ite_eq_left (show w i ≤ cutValue K k ∧ cutValue K k < w j from hmem)]
    · rw [ite_eq_right hmem, ite_eq_right (show ¬ (w i ≤ cutValue K k ∧ cutValue K k < w j) from hmem)]
  have he : (∑ i ∈ T, ∑ j ∈ T, transport T a u d i j * (w j - w i)) =
      ∑ k ∈ cutAtoms K, atomLength K k * crossingMass T a u d w (cutValue K (k + 1)) := by
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hpoint i j hi hj))]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk' => ?_
    unfold crossingMass
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hK : k < K.card - 1 := Finset.mem_range.mp hk'
    have he' (i : α) (hi : i ∈ T) : w i ≤ cutValue K k ↔ w i < cutValue K (k + 1) := by
      obtain ⟨p, hp, hwp⟩ : ∃ p < K.card, cutValue K p = w i :=
        cutValue_exists (Finset.mem_union_right _ (Finset.mem_image_of_mem w hi))
      rw [← hwp, cutValue_le_iff hp (by omega), cutValue_lt_iff hp (by omega)]
      omega
    have he'' : cutValue K k < w j ↔ cutValue K (k + 1) ≤ w j := by
      obtain ⟨p, hp, hwp⟩ : ∃ p < K.card, cutValue K p = w j :=
        cutValue_exists (Finset.mem_union_right _ (Finset.mem_image_of_mem w hj))
      rw [← hwp, cutValue_lt_iff (by omega) hp, cutValue_le_iff (by omega) hp]
      omega
    simp only [he' i hi, he'', mul_ite, mul_zero]
    split_ifs <;> ring
  rw [he]
  calc
    _ ≤ ∑ k ∈ cutAtoms K, atomLength K k * d :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (crossingMass_le ha hu hd hw _) (atomLength_pos hk).le
    _ = _ := by rw [← Finset.sum_mul, sum_atomLengths h₀ h₁ hk]; norm_num

theorem transport_fast_move_le (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) (hd : 0 ≤ d)
    {w : α → ℝ} (hw : ∀ i ∈ T, ∀ j ∈ T, u i ≤ u j → w i ≤ w j)
    (hb : ∀ i ∈ T, w i ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hθ : 0 < θ) :
    ∑ i ∈ T, ∑ j ∈ T, (if θ < w j - w i then transport T a u d i j else 0) ≤ d / θ := by
  apply (le_div_iff₀ hθ).mpr
  simp_rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_).trans
    (transport_mean_move_le ha hu hd hw hb)
  have hh := transport_nonneg (T := T) (a := a) (u := u) (d := d) i j
  by_cases h : θ < w j - w i
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left h.le hh
  · rw [ite_eq_right h, zero_mul]
    rcases hh.eq_or_lt with he | he
    · simp [← he]
    · exact mul_nonneg hh (sub_nonneg.mpr (hw i hi j hj (transport_order ha hd hj he)))

theorem transport_bin_change_le (ha : ∀ i ∈ T, 0 ≤ a i) (hu : Set.InjOn u (T : Set α)) (hd : 0 ≤ d)
    {w : α → ℝ} (hw : ∀ i ∈ T, ∀ j ∈ T, u i ≤ u j → w i ≤ w j)
    (hb : ∀ i ∈ T, w i ∈ Set.Ico (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ T, ∑ j ∈ T, (if gridBin m (w i) ≠ gridBin m (w j) then transport T a u d i j else 0) ≤ (m : ℝ) * d := by
  let f (k : ℕ) (i j : α) : ℝ := if w i < (k : ℝ) / m ∧ (k : ℝ) / m ≤ w j then transport T a u d i j else 0
  have hbound (i j : α) (hi : i ∈ T) (hj : j ∈ T) :
      (if gridBin m (w i) ≠ gridBin m (w j) then transport T a u d i j else 0) ≤ ∑ k ∈ Finset.range m, f k i j := by
    have hnon (k : ℕ) (_ : k ∈ Finset.range m) : 0 ≤ f k i j := by
      unfold f
      split_ifs
      · exact transport_nonneg i j
      · exact le_rfl
    by_cases he : gridBin m (w i) ≠ gridBin m (w j)
    · rw [ite_eq_left he]
      rcases (transport_nonneg (T := T) (a := a) (u := u) (d := d) i j).eq_or_lt with h | h
      · rw [← h]
        exact Finset.sum_nonneg hnon
      have hlt := lt_of_le_of_ne (gridBin_monotone m (hw i hi j hj (transport_order ha hd hj h))) he
      let k := gridBin m (w i) + 1
      have hk : k ≤ gridBin m (w j) := Nat.succ_le_iff.mpr hlt
      have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (hk.trans_lt (gridBin_lt hm (hb j hj)))
      have hk₁ : w i < (k : ℝ) / m := by
        simpa [k] using (gridBin_bounds hm (hb i hi).1).2
      have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hk₂ : (k : ℝ) / m ≤ w j :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hk) hm').trans (gridBin_bounds hm (hb j hj).1).1
      have hsingle := Finset.single_le_sum hnon hkm
      simpa only [f, ite_eq_left (And.intro hk₁ hk₂)] using hsingle
    · rw [ite_eq_right he]
      exact Finset.sum_nonneg hnon
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ∑ k ∈ Finset.range m, f k i j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbound i j hi hj
    _ = ∑ k ∈ Finset.range m, crossingMass T a u d w ((k : ℝ) / m) := by
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rfl
    _ ≤ ∑ k ∈ Finset.range m, d := Finset.sum_le_sum fun k _ => crossingMass_le ha hu hd hw _
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem transport_eq_of_order {v : α → ℝ}
    (hv : ∀ i ∈ T, ∀ j ∈ T, u i < u j ↔ v i < v j) {i j : α} (hi : i ∈ T) (hj : j ∈ T) :
    transport T a u d i j = transport T a v d i j := by
  have he (k : α) (hk : k ∈ T) : prefixMass T a u k = prefixMass T a v k := by
    unfold prefixMass
    congr 1
    ext l
    simp only [Finset.mem_filter]
    exact and_congr_right fun hl => hv l hl k hk
  simp only [transport, transportSet, massInterval, he i hi, he j hj]

end Erdos838.Poset
