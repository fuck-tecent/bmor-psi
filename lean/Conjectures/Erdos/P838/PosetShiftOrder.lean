import Conjectures.Erdos.P838.PosetGrid

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*} {s C : Finset α} {u v : α → ℝ} {m : ℕ}

def shiftKey (m : ℕ) (u v : α → ℝ) (i : α) : ℝ :=
  -((gridBin m (u i) + gridBin m (v i) : ℕ) : ℝ) + u i / 2

def shiftRank (C : Finset α) (m : ℕ) (u v : α → ℝ) (i : α) : ℕ :=
  (C.filter (fun j => shiftKey m u v j < shiftKey m u v i)).card + 1

theorem shiftRank_pos (i : α) : 0 < shiftRank C m u v i := Nat.zero_lt_succ _

theorem shiftRank_le_card {i : α} (hi : i ∈ C) : shiftRank C m u v i ≤ C.card := by
  unfold shiftRank
  have hi' : i ∉ C.filter (fun j => shiftKey m u v j < shiftKey m u v i) := by simp
  rw [← Finset.card_insert_of_notMem hi']
  exact Finset.card_le_card (Finset.insert_subset hi (Finset.filter_subset _ _))

theorem shiftRank_lt_of_key {i j : α} (hi : i ∈ C) (h : shiftKey m u v i < shiftKey m u v j) :
    shiftRank C m u v i < shiftRank C m u v j := by
  unfold shiftRank
  have hn : i ∉ C.filter (fun x => shiftKey m u v x < shiftKey m u v i) := by simp
  have hsub : insert i (C.filter (fun x => shiftKey m u v x < shiftKey m u v i)) ⊆
      C.filter (fun x => shiftKey m u v x < shiftKey m u v j) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hi, h⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans h⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hn] at hcard
  omega

theorem shiftRank_lt_of_uTie {i j : α} (hi : i ∈ C)
    (h : crossReversal u v (cell u v (gridBin m) (gridBin m)) i j)
    (hu : gridBin m (u i) = gridBin m (u j)) : shiftRank C m u v i < shiftRank C m u v j := by
  apply shiftRank_lt_of_key hi
  have hv : gridBin m (v j) < gridBin m (v i) := by
    refine lt_of_le_of_ne (gridBin_monotone m h.1.2.le) ?_
    exact fun e => h.2 (Prod.ext hu e.symm)
  have hvr : (gridBin m (v j) : ℝ) < gridBin m (v i) := by exact_mod_cast hv
  unfold shiftKey
  push_cast
  rw [hu]
  linarith [h.1.1]

theorem shiftRank_lt_of_vTie {i j : α} (hj : j ∈ C)
    (h : crossReversal u v (cell u v (gridBin m) (gridBin m)) i j)
    (hi' : u i ∈ Set.Icc (0 : ℝ) 1) (hj' : u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : gridBin m (v i) = gridBin m (v j)) : shiftRank C m u v j < shiftRank C m u v i := by
  apply shiftRank_lt_of_key hj
  have hu : gridBin m (u i) < gridBin m (u j) := by
    exact lt_of_le_of_ne (gridBin_monotone m h.1.1.le) (fun e => h.2 (Prod.ext e hv))
  have hur : (gridBin m (u i) : ℝ) + 1 ≤ gridBin m (u j) := by exact_mod_cast (Nat.succ_le_iff.mpr hu)
  unfold shiftKey
  push_cast
  rw [hv]
  linarith [hi'.1, hj'.2]

theorem gridBin_lt_of_sep {M : ℕ} (hM : 0 < M) {x y : ℝ} (hx : 0 ≤ x)
    (hgap : 1 / (M : ℝ) ≤ y - x) : gridBin M x < gridBin M y := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hxy : x < y := by linarith [one_div_pos.mpr hMr]
  have h₁ := (gridBin_bounds hM hx).1
  have h₂ := (gridBin_bounds hM (hx.trans hxy.le)).2
  by_contra hn
  have hle := (gridBin_monotone M hxy.le).antisymm (le_of_not_gt hn)
  rw [← hle, add_div] at h₂
  linarith

theorem gridBin_refines {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : gridBin m x < gridBin m y) : gridBin (m * n) x < gridBin (m * n) y := by
  let k := gridBin m y
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx₁ := (lt_div_iff₀ hm').mp (gridBin_bounds hm hx).2
  have hy₁ := (div_le_iff₀ hm').mp (gridBin_bounds hm hy).1
  have hkr : (gridBin m x : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_iff.mpr h)
  have hx₂ : (m : ℝ) * (n : ℝ) * x < ((k * n : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_lt_mul_of_pos_right (hx₁.trans_le hkr) hn']
  have hy₂ : ((k * n : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) * y := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hy₁ hn'.le]
  apply lt_of_lt_of_le (b := k * n)
  · unfold gridBin
    apply (Nat.floor_lt (by positivity)).mpr
    simpa only [Nat.cast_mul] using hx₂
  · unfold gridBin
    apply Nat.le_floor
    simpa only [Nat.cast_mul] using hy₂

theorem shifted_pair {n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {R δ : ℝ} {d : ℕ → ℝ}
    (hd : ∀ k l, k < l → R * d k ≤ d l)
    (hsmall : ∀ k ∈ C, 1 / ((m * n : ℕ) : ℝ) ≤ 3 * d (shiftRank C m u v k) / 4 - δ)
    {i j : α} (hi : i ∈ C) (hj : j ∈ C)
    (h : crossReversal u v (cell u v (gridBin m) (gridBin m)) i j)
    (hi' : u i ∈ Set.Icc (0 : ℝ) 1) (hj' : u j ∈ Set.Icc (0 : ℝ) 1)
    {G : Finset α} (hiG : i ∈ G) (hjG : j ∈ G)
    {x y : α → ℝ} (hpos : ∀ k ∈ G, 0 ≤ x k ∧ 0 ≤ y k)
    (hretain : ∀ k ∈ G, gridBin m (x k) = gridBin m (u k) ∧ gridBin m (y k) = gridBin m (v k))
    (hmove : ∀ k ∈ G,
      (d (shiftRank C m u v k) - δ ≤ x k - u k ∧ x k - u k ≤ R * d (shiftRank C m u v k) / 4) ∧
      (d (shiftRank C m u v k) - δ ≤ y k - v k ∧ y k - v k ≤ R * d (shiftRank C m u v k) / 4)) :
    cellOrder (cell x y (gridBin (m * n)) (gridBin (m * n)) i)
      (cell x y (gridBin (m * n)) (gridBin (m * n)) j) := by
  constructor
  · change gridBin (m * n) (x i) < gridBin (m * n) (x j)
    rcases (gridBin_monotone m h.1.1.le).eq_or_lt with he | hlt
    · apply gridBin_lt_of_sep (Nat.mul_pos hm hn) (hpos i hiG).1
      have hrank := shiftRank_lt_of_uTie hi h he
      linarith [hd _ _ hrank, (hmove i hiG).1.2, (hmove j hjG).1.1, hsmall j hj, h.1.1]
    · apply gridBin_refines hm hn (hpos i hiG).1 (hpos j hjG).1
      rwa [(hretain i hiG).1, (hretain j hjG).1]
  · change gridBin (m * n) (y j) < gridBin (m * n) (y i)
    rcases (gridBin_monotone m h.1.2.le).eq_or_lt with he | hlt
    · apply gridBin_lt_of_sep (Nat.mul_pos hm hn) (hpos j hjG).2
      have hrank := shiftRank_lt_of_vTie hj h hi' hj' he.symm
      linarith [hd _ _ hrank, (hmove j hjG).2.2, (hmove i hiG).2.1, hsmall i hi, h.1.2]
    · apply gridBin_refines hm hn (hpos j hjG).2 (hpos i hiG).2
      rwa [(hretain j hjG).2, (hretain i hiG).2]

end Erdos838.Poset
