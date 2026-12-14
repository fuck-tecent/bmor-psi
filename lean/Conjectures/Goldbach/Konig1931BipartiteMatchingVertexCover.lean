import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

theorem Conjectures.Goldbach.Konig1931BipartiteMatchingVertexCover : (
    letI := Classical.propDecidable
    ∀ (m n : ℕ) (E : Fin m → Fin n → Prop),
      ∃ (M : Finset (Fin m × Fin n)) (S : Finset (Fin m)) (T : Finset (Fin n)),
        (∀ e ∈ M, E e.1 e.2) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ u v, E u v → u ∈ S ∨ v ∈ T) ∧
        M.card = S.card + T.card) := by
  classical
  intro m n E
  let neighbors (W : Finset (Fin m)) : Finset (Fin n) :=
    Finset.univ.filter (fun v => ∃ u ∈ W, E u v)
  let deficiency (W : Finset (Fin m)) : ℤ :=
    (W.card : ℤ) - (neighbors W).card
  obtain ⟨U, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset (Fin m))) deficiency ⟨∅, Finset.mem_univ _⟩
  have hnonneg : 0 ≤ deficiency U := by
    simpa [deficiency, neighbors] using hmax ∅ (Finset.mem_univ _)
  let d := (deficiency U).toNat
  have hd : (d : ℤ) = (U.card : ℤ) - (neighbors U).card :=
    Int.toNat_of_nonneg hnonneg
  let augmented (u : Fin m) (v : Fin n ⊕ Fin d) : Prop :=
    Sum.elim (E u) (fun _ => True) v
  obtain ⟨f, hf, hneighbor⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective augmented).mp (by
      intro W
      by_cases hW : W.Nonempty
      · refine le_trans (b := ((neighbors W).disjSum (Finset.univ : Finset (Fin d))).card)
          ?_ (le_of_eq ?_)
        · rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
          have hle := hmax W (Finset.mem_univ _)
          change (W.card : ℤ) - (neighbors W).card ≤ deficiency U at hle
          omega
        · congr 1
          ext v
          cases v with
          | inl v => simp [augmented, neighbors, Finset.inl_mem_disjSum]
          | inr j => simpa [augmented, Finset.inr_mem_disjSum, Finset.Nonempty] using hW
      · rw [Finset.not_nonempty_iff_eq_empty.mp hW]
        simp)
  let M : Finset (Fin m × Fin n) :=
    Finset.univ.filter (fun uv => f uv.1 = Sum.inl uv.2)
  let D : Finset (Fin m) :=
    Finset.univ.filter (fun u => ∃ j : Fin d, f u = Sum.inr j)
  let S : Finset (Fin m) := Finset.univ \ U
  let T := neighbors U
  have hM {uv : Fin m × Fin n} (huv : uv ∈ M) : f uv.1 = Sum.inl uv.2 :=
    (Finset.mem_filter.mp huv).2
  have hEdge {uv : Fin m × Fin n} (huv : uv ∈ M) : E uv.1 uv.2 := by
    simpa [hM huv, augmented] using hneighbor uv.1
  have hLeft {uv xy : Fin m × Fin n} (huv : uv ∈ M) (hxy : xy ∈ M)
      (h : uv.1 = xy.1) : uv = xy := by
    refine Prod.ext h (Sum.inl.inj (β := Fin d) ?_)
    rw [← hM huv, ← hM hxy, h]
  have hRight {uv xy : Fin m × Fin n} (huv : uv ∈ M) (hxy : xy ∈ M)
      (h : uv.2 = xy.2) : uv = xy := by
    refine Prod.ext (hf ?_) h
    rw [hM huv, hM hxy, h]
  have hCover (u : Fin m) (v : Fin n) (he : E u v) : u ∈ S ∨ v ∈ T := by
    by_cases hu : u ∈ U
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, he⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
  have hdummy : D.card ≤ d := by
    refine (Finset.card_le_card_of_injOn
      (fun u => Sum.elim (fun _ => 0) Fin.val (f u))
      (t := Finset.range d) ?_ ?_).trans_eq (Finset.card_range d)
    · intro u hu
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (show u ∈ D from hu)).2
      simp [hj, j.isLt]
    · intro u hu v hv h
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (show u ∈ D from hu)).2
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp (show v ∈ D from hv)).2
      have hv' : j.val = k.val := by simpa [hj, hk] using h
      apply hf
      rw [hj, hk, Fin.ext hv']
  have hmatched : M.card = (Finset.univ \ D).card := by
    refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
    · intro uv huv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hu
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hu).2
      rw [hM huv] at hj
      cases hj
    · exact fun _ hu _ hv h => hLeft hu hv h
    · intro u hu
      cases hfu : f u with
      | inl v => exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩, rfl⟩
      | inr j =>
        exact ((Finset.mem_sdiff.mp hu).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hfu⟩)).elim
  have hMtotal : M.card + D.card = m := by
    rw [hmatched, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin]
  have hStotal : S.card + U.card = m := by
    change (Finset.univ \ U).card + U.card = m
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin]
  have hLower : S.card + T.card ≤ M.card := by
    change (d : ℤ) = (U.card : ℤ) - T.card at hd
    omega
  have hUpper : M.card ≤ S.card + T.card := by
    let P : (Fin m × Fin n) → Prop := fun uv => uv.1 ∈ S
    have hp : (M.filter P).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · exact fun _ h => (Finset.mem_filter.mp h).2
      · exact fun _ hu _ hv h =>
          hLeft (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h
    have hn : (M.filter (fun uv => ¬ P uv)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro uv huv
        obtain ⟨hm, hs⟩ := Finset.mem_filter.mp huv
        exact (hCover uv.1 uv.2 (hEdge hm)).resolve_left hs
      · exact fun _ hu _ hv h =>
          hRight (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h
    have hpartition := Finset.card_filter_add_card_filter_not (s := M) P
    omega
  exact ⟨M, S, T, fun _ h => hEdge h,
    fun _ hu _ hv h => ⟨fun e => h (hLeft hu hv e), fun e => h (hRight hu hv e)⟩,
    hCover, Nat.le_antisymm hUpper hLower⟩
