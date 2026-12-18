import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffHalfTransfer : (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let m := 3*k
      let r := fun p : ℕ => (P.filter (fun q => q<p)).card % m
      ∀ t < m,
      let S := ((P.filter (fun p => n-p ∈ P)).image (fun p => (r p,r (n-p)))).filter
          (fun z => z.1 ≠ z.2 ∧ z.1 ≠ t ∧ z.2 ≠ t)
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ j : ℕ, 3*k ≤ 4*(S.filter (fun z => z.1<z.2 ∧ g z=j)).card →
        3*k ≤ 2*(S.filter (fun z => g z=j)).card) := by
  classical
  intro n _ _ k P m r t _ S N H g hg j hj
  have flipS : ∀ z ∈ S, Prod.swap z ∈ S := by
    intro z hz
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
    have he : n - (n - p) = p :=
      Nat.sub_sub_self (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n-p, ?_, ?_⟩,
      hc.1.symm, hc.2.2, hc.2.1⟩
    · exact Finset.mem_filter.mpr ⟨hq, he.symm ▸ hp⟩
    · rw [he]
      rfl
  have flipN (z w : ℕ × ℕ) (hw : w ∈ N z) :
      w.swap ∈ N z.swap ∧ w.1 + w.2 < z.1 + z.2 ∧ w ∈ S := by
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp hw
    refine ⟨Finset.mem_filter.mpr ⟨flipS w hs, ?_⟩, ?_, hs⟩
    · rcases h with h | h | ⟨a,b,c⟩
      · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
      · exact Or.inl ⟨h.2,h.1⟩
      · exact Or.inr (Or.inr ⟨b,a,c.symm⟩)
    · omega
  have symmG (z : ℕ × ℕ) (hz : z ∈ S) : g z.swap = g z := by
    induction z using WellFounded.induction
        (measure (fun u : ℕ × ℕ => u.1 + u.2)).wf with
    | h z ih =>
      have aux (u : ℕ × ℕ) (hu : u ∈ S) (e : u.1 + u.2 = z.1 + z.2) :
          g u ≤ g u.swap := by
        by_contra! lt
        obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp ((hg u hu).2 _ lt)
        obtain ⟨hf, hl, hs⟩ := flipN u w hw
        rw [e] at hl
        exact (hg _ (flipS u hu)).1 (Finset.mem_image.mpr
          ⟨w.swap, hf, (ih w hl hs).trans eq⟩)
      exact le_antisymm (aux z.swap (flipS z hz) (Nat.add_comm _ _)) (aux z hz rfl)
  let A := S.filter (fun z => z.1 < z.2 ∧ g z = j)
  let B := A.image Prod.swap
  have hcard : B.card = A.card :=
    Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg Prod.swap h)
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro z ha hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp ha).2.1.not_ge (Finset.mem_filter.mp hw).2.1.le
  have sub : A ∪ B ⊆ S.filter (fun z => g z = j) := by
    intro z hz
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hz with ha | hb
    · exact ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hs,_,he⟩ := Finset.mem_filter.mp hw
      exact ⟨flipS w hs, (symmG w hs).trans he⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd, hcard] at bound
  change 3*k ≤ 4*A.card at hj
  omega
