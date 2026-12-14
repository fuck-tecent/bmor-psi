import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.SierksmaTenBlockShapesAndUniqueCenter : (by
  classical
  exact
    let valid := fun (P : Fin 10 → ℝ × ℝ) (F : Finset (Finset (Fin 10))) =>
      F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))
    ∀ P : Fin 10 → ℝ × ℝ, Function.Injective P →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i ∉ affineSpan ℝ ({P j, P k} : Set (ℝ × ℝ))) →
    (∀ σ : Fin 6 → Fin 10, Function.Injective σ →
      ¬ ∃ y : ℝ × ℝ, y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set (ℝ × ℝ))) →
    ∀ F, valid P F →
      let n := fun k : ℕ => (F.filter (fun B => B.card = k)).card
      ((n 1 = 1 ∧ n 3 = 3) ∨ (n 2 = 2 ∧ n 3 = 2)) ∧
        ∃! y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))) := by
  intro valid P hp hcol hconc F hf n
  obtain ⟨hcard, hne, hpart, y, hy⟩ := hf
  have dis : (F : Set (Finset (Fin 10))).PairwiseDisjoint id := by
    intro B hB C hC hbc
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hbc ((hpart i).unique ⟨hB, hi⟩ ⟨hC, hj⟩)
  have sep {B C : Finset (Fin 10)} (hB : B ∈ F) (hC : C ∈ F) (hbc : B ≠ C)
      {i j} (hi : i ∈ B) (hj : j ∈ C) : i ≠ j := by
    rintro rfl
    exact Finset.disjoint_left.mp (dis hB hC hbc) hi hj
  have total : ∑ B ∈ F, B.card ≤ 10 := by
    have h := (F.biUnion id).card_le_univ
    rw [Finset.card_biUnion dis] at h
    simpa using h
  have low : 16 ≤ (∑ B ∈ F, B.card) + 3 * n 1 + 2 * n 2 + n 3 := by
    have h : (∑ _B ∈ F, (4 : ℕ)) ≤ ∑ B ∈ F, (B.card +
        3 * (if B.card = 1 then 1 else 0) + 2 * (if B.card = 2 then 1 else 0) +
        (if B.card = 3 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro B hB
      have := Finset.card_pos.mpr (hne B hB)
      split_ifs <;> omega
    simpa only [Finset.sum_const, smul_eq_mul, hcard, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, n] using h
  have high : n 1 + n 2 + n 3 ≤ 4 := by
    have h : (∑ B ∈ F, ((if B.card = 1 then 1 else 0) +
        (if B.card = 2 then 1 else 0) + (if B.card = 3 then 1 else 0) : ℕ)) ≤
        ∑ _B ∈ F, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro B hB
      split_ifs <;> omega
    simpa only [Finset.sum_const, smul_eq_mul, hcard, Finset.sum_add_distrib,
      Finset.sum_boole, Nat.cast_id, n, mul_one] using h
  have single {z : ℝ × ℝ} (hz : ∀ B ∈ F, z ∈ convexHull ℝ (P '' (B : Set (Fin 10))))
      {i} (hi : {i} ∈ F) : z = P i := by
    simpa using hz _ hi
  have pair {z : ℝ × ℝ} (hz : ∀ B ∈ F, z ∈ convexHull ℝ (P '' (B : Set (Fin 10))))
      {i j} (hi : {i,j} ∈ F) : z ∈ affineSpan ℝ ({P i, P j} : Set (ℝ × ℝ)) := by
    refine convexHull_subset_affineSpan (𝕜 := ℝ) {P i, P j} ?_
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair] using hz _ hi
  by_cases hs : 0 < n 1
  · obtain ⟨B, hB⟩ := Finset.card_pos.mp hs
    obtain ⟨hB, hb⟩ := Finset.mem_filter.mp hB
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hb
    have yi := single hy hB
    have h1 : n 1 ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro C hC D hD
      obtain ⟨hc, ec⟩ := Finset.mem_filter.mp hC
      obtain ⟨hd, ed⟩ := Finset.mem_filter.mp hD
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp ec
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp ed
      rw [hp ((single hy hc).symm.trans (single hy hd))]
    have h2 : n 2 = 0 := by
      by_contra! h
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨hc, ec⟩ := Finset.mem_filter.mp hC
      obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp ec
      have d : ({i} : Finset _) ≠ {j,k} := by
        intro e
        rw [← e, Finset.card_singleton] at ec
        contradiction
      exact hcol i j k (sep hB hc d (by simp) (by simp)) (sep hB hc d (by simp) (by simp))
        hjk (yi ▸ pair hy hc)
    exact ⟨Or.inl (by omega), y, hy, fun z hz => (single hz hB).trans yi.symm⟩
  · have h2 : n 2 ≤ 2 := by
      by_contra! h
      obtain ⟨B, hB, C, hC, D, hD, bc, bd, cd⟩ := Finset.two_lt_card.mp h
      obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hB
      obtain ⟨hc, ec⟩ := Finset.mem_filter.mp hC
      obtain ⟨hd, ed⟩ := Finset.mem_filter.mp hD
      obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.mp eb
      obtain ⟨k, l, kl, rfl⟩ := Finset.card_eq_two.mp ec
      obtain ⟨p, q, pq, rfl⟩ := Finset.card_eq_two.mp ed
      have ik : i ≠ k := sep hb hc bc (by simp) (by simp)
      have il : i ≠ l := sep hb hc bc (by simp) (by simp)
      have jk : j ≠ k := sep hb hc bc (by simp) (by simp)
      have jl : j ≠ l := sep hb hc bc (by simp) (by simp)
      have ip : i ≠ p := sep hb hd bd (by simp) (by simp)
      have iq : i ≠ q := sep hb hd bd (by simp) (by simp)
      have jp : j ≠ p := sep hb hd bd (by simp) (by simp)
      have jq : j ≠ q := sep hb hd bd (by simp) (by simp)
      have kp : k ≠ p := sep hc hd cd (by simp) (by simp)
      have kq : k ≠ q := sep hc hd cd (by simp) (by simp)
      have lp : l ≠ p := sep hc hd cd (by simp) (by simp)
      have lq : l ≠ q := sep hc hd cd (by simp) (by simp)
      refine hconc ![i,j,k,l,p,q] ?_ ⟨y, pair hy hb, pair hy hc, pair hy hd⟩
      simp [Function.Injective, Fin.forall_fin_succ, ij, kl, pq, ik, il, jk, jl,
        ip, iq, jp, jq, kp, kq, lp, lq, Ne.symm]
    refine ⟨Or.inr (by omega), y, hy, ?_⟩
    intro z hz
    by_contra hzy
    have hh : 1 < n 2 := by omega
    obtain ⟨B, hB, C, hC, bc⟩ := Finset.one_lt_card.mp hh
    obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hB
    obtain ⟨hc, ec⟩ := Finset.mem_filter.mp hC
    obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.mp eb
    obtain ⟨k, l, kl, rfl⟩ := Finset.card_eq_two.mp ec
    have ik : i ≠ k := sep hb hc bc (by simp) (by simp)
    have il : i ≠ l := sep hb hc bc (by simp) (by simp)
    have e := (affineSpan_pair_eq_of_mem_of_mem_of_ne (pair hz hb) (pair hy hb) hzy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (pair hz hc) (pair hy hc) hzy)
    apply hcol i k l ik il kl
    rw [← e]
    exact subset_affineSpan ℝ _ (by simp)
