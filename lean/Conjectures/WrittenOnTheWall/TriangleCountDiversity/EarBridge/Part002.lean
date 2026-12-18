import Conjectures.WrittenOnTheWall.TriangleCountDiversity.EarBridge.Part001
namespace WrittenOnTheWallII.GraphConjecture384b.EarBridge
open SimpleGraph Finset UniformCert JointCert OtherBridge
section Helpers
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]
theorem ear_strata_cases (hE : EarCore G) :
    ∃ (many : Bool) (pivs : List ℕ) (q : ℕ) (low : Bool) (e₁ x y : α),
      (many = true ↔ 2 ≤ (lowTri G).card) ∧
      (pivs = [] ∨ pivs = [2] ∨ pivs = [3] ∨ pivs = [2, 3]) ∧
      q ≤ 3 ∧
      (low = true → (pivs = [] ∨ pivs = [3]) ∧ q ≤ 1) ∧
      pivs.Nodup ∧
      (∀ t ∈ pivs, t ∈ (pivots G).image G.numTrianglesAtVertex) ∧
      (∀ t ∈ (pivots G).image G.numTrianglesAtVertex, t ∈ pivs) ∧
      e₁ ∈ lowTri G ∧ x ∈ core G ∧ y ∈ core G ∧
      G.Adj e₁ x ∧ G.Adj e₁ y ∧ G.Adj x y ∧ G.neighborFinset e₁ = {x, y} ∧
      q = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card ∧
      low = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
        (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1)) := by
  classical
  obtain ⟨e₁, he₁⟩ := hE.ears_nonempty
  obtain ⟨x, y, hx, hy, he₁x, he₁y, hxy, hNe₁⟩ := hE.ear_shape e₁ he₁
  let many : Bool := decide (2 ≤ (lowTri G).card)
  let q := min 3 (coreNeighbors G x ∩ coreNeighbors G y).card
  let low : Bool := decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
    (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))
  let I := (pivots G).image G.numTrianglesAtVertex
  have hI_sub : I ⊆ {2, 3} := by
    intro t ht
    obtain ⟨q', hq'P, rfl⟩ := mem_image.mp ht
    have h2 := hE.ge_two q' ((mem_pivots G).mp hq'P).1
    have h3 := pivot_triangles_le_three G hq'P
    simp only [mem_insert, mem_singleton]; omega
  let pivs : List ℕ := (if (2 : ℕ) ∈ I then [2] else []) ++ (if (3 : ℕ) ∈ I then [3] else [])
  have hpivs_cases : pivs = [] ∨ pivs = [2] ∨ pivs = [3] ∨ pivs = [2, 3] := by
    dsimp only [pivs]; by_cases h2 : (2 : ℕ) ∈ I <;> by_cases h3 : (3 : ℕ) ∈ I <;> simp [h2, h3]
  have hpivs_nodup : pivs.Nodup := by
    rcases hpivs_cases with h | h | h | h <;> rw [h] <;> decide
  have hpivs_iff : ∀ t, t ∈ pivs ↔ t ∈ I := by
    intro t; dsimp only [pivs]
    by_cases h2 : (2 : ℕ) ∈ I <;> by_cases h3 : (3 : ℕ) ∈ I
    · simp only [h2, h3, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => h.elim (fun e => e ▸ h2) (fun e => e ▸ h3), fun ht => by simpa using hI_sub ht⟩
    · simp only [h2, h3, ↓reduceIte, List.append_nil, List.mem_singleton]
      exact ⟨fun e => e ▸ h2, fun ht => by
        have := hI_sub ht; simp only [mem_insert, mem_singleton] at this
        exact this.resolve_right (fun e => h3 (e ▸ ht))⟩
    · simp only [h2, h3, ↓reduceIte, List.nil_append, List.mem_singleton]
      exact ⟨fun e => e ▸ h3, fun ht => by
        have := hI_sub ht; simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left (fun e => h2 (e ▸ ht))⟩
    · simp only [h2, h3, ↓reduceIte, List.append_nil, List.not_mem_nil, false_iff]
      intro ht; have := hI_sub ht; simp only [mem_insert, mem_singleton] at this
      exact this.elim (fun e => h2 (e ▸ ht)) (fun e => h3 (e ▸ ht))
  have hlow_imp : low = true → (pivs = [] ∨ pivs = [3]) ∧ q ≤ 1 := by
    intro hlt
    have hlow_p := of_decide_eq_true hlt
    have h2_notI : (2 : ℕ) ∉ I := by
      intro h2I
      obtain ⟨q', hq'P, htq'⟩ := mem_image.mp h2I
      have hq'c := ((mem_pivots G).mp hq'P).1
      have hnot_ep : ∀ {a : α}, a ∈ core G → G.Adj e₁ a → a ≠ q' := by
        intro a _ hea h; subst h
        have he₁c : e₁ ∉ core G := ((mem_lowTri G).mp he₁).1
        exact he₁c (mem_filter.mp (((mem_pivots G).mp hq'P).2.2 ▸ (G.mem_neighborFinset ..).mpr hea.symm)).1
      rcases hlow_p with ⟨htx, _⟩ | ⟨hty, _⟩
      · exact hnot_ep hx he₁x (hE.inj_counts hx hq'c (htx.trans htq'.symm))
      · exact hnot_ep hy he₁y (hE.inj_counts hy hq'c (hty.trans htq'.symm))
    have hpivs_no2 : pivs = [] ∨ pivs = [3] := by
      dsimp only [pivs]; rw [ite_eq_right h2_notI]; by_cases h3 : (3 : ℕ) ∈ I <;> simp [h3]
    
    have hq_le1 : q ≤ 1 := by
      have hle_ct (a b : α) (ha : a ∈ core G) (hb : b ∈ core G) (hab : G.Adj a b) :
          (coreNeighbors G a ∩ coreNeighbors G b).card ≤ (coreTri G a).card := by
        apply card_le_card_of_injOn (fun w => ({a, b, w} : Finset α))
        · intro w hw
          have hwa := (mem_inter.mp hw).1; have hwb := (mem_inter.mp hw).2
          refine mem_filter.mpr ⟨triangle_mem G hab (mem_filter.mp hwa).2 (mem_filter.mp hwb).2, ?_⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact (mem_filter.mp hwa).1
        · intro w₁ hw₁ w₂ hw₂ heq
          dsimp only at heq
          have hw1a : w₁ ≠ a := (mem_filter.mp (mem_inter.mp hw₁).1).2.ne.symm
          have hw1b : w₁ ≠ b := (mem_filter.mp (mem_inter.mp hw₁).2).2.ne.symm
          have hmem : w₁ ∈ ({a, b, w₂} : Finset α) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hmem
          exact (hmem.resolve_left hw1a).resolve_left hw1b
      rcases hlow_p with ⟨htx, hbx1⟩ | ⟨hty, hby1⟩
      · have h1 := (earCore_counts_and_ears G hE hx).1
        have h2 := hle_ct x y hx hy hxy
        dsimp only [q]; omega
      · have h1 := (earCore_counts_and_ears G hE hy).1
        have h2 := hle_ct y x hy hx hxy.symm
        rw [inter_comm] at h2
        dsimp only [q]; omega
    exact ⟨hpivs_no2, hq_le1⟩
  exact ⟨many, pivs, q, low, e₁, x, y, decide_eq_true_iff, hpivs_cases, Nat.min_le_left ..,
    hlow_imp, hpivs_nodup, fun t ht => (hpivs_iff t).mp ht, fun t ht => (hpivs_iff t).mpr ht,
    he₁, hx, hy, he₁x, he₁y, hxy, hNe₁, rfl, rfl⟩

end Helpers

end WrittenOnTheWallII.GraphConjecture384b.EarBridge
