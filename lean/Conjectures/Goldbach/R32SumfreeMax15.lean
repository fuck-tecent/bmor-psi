import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold

theorem Conjectures.Goldbach.R32SumfreeMax15 : (by
    classical
    exact (((Finset.univ : Finset (ZMod 15)).powerset).filter
        (fun S : Finset (ZMod 15) => ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)).sup Finset.card = 6 ∧
      (∀ x ∈ (Finset.univ : Finset (ZMod 15)).filter
          (fun x : ZMod 15 => x.val % 5 = 2 ∨ x.val % 5 = 3),
        ∀ y ∈ (Finset.univ : Finset (ZMod 15)).filter
          (fun x : ZMod 15 => x.val % 5 = 2 ∨ x.val % 5 = 3),
        x + y ∉ (Finset.univ : Finset (ZMod 15)).filter
          (fun x : ZMod 15 => x.val % 5 = 2 ∨ x.val % 5 = 3)) ∧
      ((Finset.univ : Finset (ZMod 15)).filter
        (fun x : ZMod 15 => x.val % 5 = 2 ∨ x.val % 5 = 3)).card = 6) := by
  let W₀ : Finset (ZMod 15) := {2, 3, 7, 8, 12, 13}
  have hW0_card : W₀.card = 6 := by decide
  have hW0_sf : ∀ x ∈ W₀, ∀ y ∈ W₀, x + y ∉ W₀ := by decide
  have hW_iff : ∀ x : ZMod 15, (Nat.mod x.val 5 = 2 ∨ Nat.mod x.val 5 = 3) ↔ x ∈ W₀ := by decide
  have hP2_raw : ∀ x y : ZMod 15,
      (Nat.mod x.val 5 = 2 ∨ Nat.mod x.val 5 = 3) →
      (Nat.mod y.val 5 = 2 ∨ Nat.mod y.val 5 = 3) →
      ¬ (Nat.mod (x + y).val 5 = 2 ∨ Nat.mod (x + y).val 5 = 3) := by decide
  let g : ZMod 3 → ZMod 5 → ZMod 15 := fun r u => ((10 * r.val + 6 * u.val : ℕ) : ZMod 15)
  have hg_add : ∀ r₁ r₂ : ZMod 3, ∀ u₁ u₂ : ZMod 5, g (r₁ + r₂) (u₁ + u₂) = g r₁ u₁ + g r₂ u₂ := by
    decide
  have hg_surj : ∀ x : ZMod 15, g ((x.val : ℕ) : ZMod 3) ((x.val : ℕ) : ZMod 5) = x := by decide
  have hr3 : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
  have hz5_0 : ∀ A : Finset (ZMod 5), (∀ u ∈ A, ∀ v ∈ A, u + v ∉ A) → A.card ≤ 2 := by decide
  have hz5_01 : ∀ A B : Finset (ZMod 5),
      (∀ u ∈ A, ∀ v ∈ A, u + v ∉ A) → (∀ u ∈ A, ∀ v ∈ B, u + v ∉ B) → 0 < A.card → B.card ≤ 2 := by
    decide
  have hz5_12 : ∀ B C : Finset (ZMod 5),
      (∀ u ∈ B, ∀ v ∈ B, u + v ∉ C) → (∀ u ∈ C, ∀ v ∈ C, u + v ∉ B) →
      0 < B.card → 0 < C.card → B.card + C.card ≤ 4 := by decide
  have hz5_max : ∀ A : Finset (ZMod 5), A.card ≤ 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · apply Finset.sup_le
      intro S hS
      rw [Finset.mem_filter] at hS
      rcases hS with ⟨_, hSF⟩
      let F : ZMod 3 → Finset (ZMod 5) :=
        fun r => (Finset.univ : Finset (ZMod 5)).filter (fun u => g r u ∈ S)
      have hF_sf : ∀ r₁ r₂ : ZMod 3, ∀ u ∈ F r₁, ∀ v ∈ F r₂, u + v ∉ F (r₁ + r₂) := by
        intro r₁ r₂ u hu v hv huv
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv huv
        rw [hg_add] at huv
        exact hSF (g r₁ u) hu (g r₂ v) hv huv
      have hsub : S ⊆ (F 0).image (g 0) ∪ ((F 1).image (g 1) ∪ (F 2).image (g 2)) := by
        intro x hx
        have hgx : g ((x.val : ℕ) : ZMod 3) ((x.val : ℕ) : ZMod 5) = x := hg_surj x
        rcases hr3 ((x.val : ℕ) : ZMod 3) with hr | hr | hr
        · rw [hr] at hgx
          have huF : ((x.val : ℕ) : ZMod 5) ∈ F 0 := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hgx, hx]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, huF, hgx⟩)
        · rw [hr] at hgx
          have huF : ((x.val : ℕ) : ZMod 5) ∈ F 1 := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hgx, hx]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, huF, hgx⟩))
        · rw [hr] at hgx
          have huF : ((x.val : ℕ) : ZMod 5) ∈ F 2 := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hgx, hx]
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, huF, hgx⟩))
      have hcard1 : S.card ≤ ((F 0).image (g 0) ∪ ((F 1).image (g 1) ∪ (F 2).image (g 2))).card :=
        Finset.card_le_card hsub
      have hcard2 : ((F 0).image (g 0) ∪ ((F 1).image (g 1) ∪ (F 2).image (g 2))).card ≤
          ((F 0).image (g 0)).card + (((F 1).image (g 1)).card + ((F 2).image (g 2)).card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      have hcard3 : ((F 0).image (g 0)).card ≤ (F 0).card := Finset.card_image_le
      have hcard4 : ((F 1).image (g 1)).card ≤ (F 1).card := Finset.card_image_le
      have hcard5 : ((F 2).image (g 2)).card ≤ (F 2).card := Finset.card_image_le
      have hb0 : (F 0).card ≤ 2 := hz5_0 (F 0) (by simpa using hF_sf 0 0)
      have hb01 : 0 < (F 0).card → (F 1).card ≤ 2 :=
        hz5_01 (F 0) (F 1) (by simpa using hF_sf 0 0) (by simpa using hF_sf 0 1)
      have hb02 : 0 < (F 0).card → (F 2).card ≤ 2 :=
        hz5_01 (F 0) (F 2) (by simpa using hF_sf 0 0) (by simpa using hF_sf 0 2)
      have h11 : (1 : ZMod 3) + 1 = 2 := by decide
      have h22 : (2 : ZMod 3) + 2 = 1 := by decide
      have hb12 : 0 < (F 1).card → 0 < (F 2).card → (F 1).card + (F 2).card ≤ 4 :=
        hz5_12 (F 1) (F 2) (by simpa [h11] using hF_sf 1 1) (by simpa [h22] using hF_sf 2 2)
      have hm1 : (F 1).card ≤ 5 := hz5_max (F 1)
      have hm2 : (F 2).card ≤ 5 := hz5_max (F 2)
      omega
    · rw [← hW0_card]
      refine Finset.le_sup (f := Finset.card) ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ W₀), hW0_sf⟩
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy hxy
    exact hP2_raw x y hx.2 hy.2 hxy.2
  · refine (congrArg Finset.card ?_).trans hW0_card
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hW_iff x
