import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS02 : (by
  classical
  exact ∀ (k : ℕ) (a d : ℤ), 1 ≤ k → d ≠ 0 → ((Fintype.piFinset (fun _ : Fin 4 => ((Finset.range k).image (fun i => a+(i:ℤ)*d)))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = k*(2*k^2+1)/3) := by
  intro k a d hk hd
  let P := Finset.range k ×ˢ Finset.range k
  have hpart : (P ×ˢ P).filter (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1.1 + u.1.2 = u.2.1 + u.2.2) =
      (Finset.range (2 * k)).biUnion (fun m =>
        (P.filter (fun p => p.1 + p.2 = m)) ×ˢ (P.filter (fun q => q.1 + q.2 = m))) := by
    ext u
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hs⟩
      refine ⟨u.1.1 + u.1.2, by omega, ⟨⟨h1, h2⟩, rfl⟩, ⟨⟨h3, h4⟩, hs.symm⟩⟩
    · rintro ⟨m, _, ⟨⟨h1, h2⟩, hm1⟩, ⟨⟨h3, h4⟩, hm2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 * k)))
      (fun m => (P.filter (fun p => p.1 + p.2 = m)) ×ˢ (P.filter (fun q => q.1 + q.2 = m))) := by
    intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_product, Finset.mem_filter] at hu1 hu2
    exact hne (hu1.1.2.symm.trans hu2.1.2)
  have hfiber : ∀ m : ℕ, m < 2 * k →
      (P.filter (fun p => p.1 + p.2 = m)).card =
        if m < k then m + 1 else 2 * k - 1 - m := by
    intro m hm
    split_ifs with hmk
    · rw [← Finset.card_range (m + 1)]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by omega)
      · intro i hi
        simp only [Finset.mem_range] at hi
        refine ⟨(i, m - i), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · have hlen : (Finset.Icc (m + 1 - k) (k - 1)).card = 2 * k - 1 - m := by
        rw [Nat.card_Icc]; omega
      rw [← hlen]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by omega)
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        refine ⟨(i, m - i), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  have hsum_eq :
      ∑ m ∈ Finset.range (2 * k), (P.filter (fun p => p.1 + p.2 = m)).card ^ 2 =
        ∑ j ∈ Finset.range k, (j + 1) ^ 2 + ∑ j ∈ Finset.range (k - 1), (j + 1) ^ 2 := by
    have hrng : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
      ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega
    rw [hrng, Finset.sum_union hdj]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m < k := Finset.mem_range.mp hm
      rw [hfiber m (by omega), if_pos hmk]
    · have heq_ico : Finset.Ico k (2 * k) = insert (2 * k - 1) (Finset.Ico k (2 * k - 1)) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot : 2 * k - 1 ∉ Finset.Ico k (2 * k - 1) := by simp
      rw [heq_ico, Finset.sum_insert hnot, hfiber (2 * k - 1) (by omega), if_neg (by omega),
        show 2 * k - 1 - (2 * k - 1) = 0 by omega, zero_pow two_ne_zero, zero_add]
      refine Finset.sum_bij (fun m _ => 2 * k - 2 - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
        exact ⟨2 * k - 2 - j, by omega, by omega⟩
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        rw [hfiber m (by omega), if_neg (by omega)]
        congr 1
        omega
  have hclosed : ∀ n : ℕ, 1 ≤ n →
      3 * (∑ j ∈ Finset.range n, (j + 1) ^ 2 + ∑ j ∈ Finset.range (n - 1), (j + 1) ^ 2) =
        n * (2 * n ^ 2 + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_range_succ, show m + 1 - 1 = m by omega]
      have hm1 : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      have hnm : m - 1 ∉ Finset.range (m - 1) := by simp
      have hsplit : ∑ j ∈ Finset.range m, (j + 1) ^ 2 =
          ∑ j ∈ Finset.range (m - 1), (j + 1) ^ 2 + m ^ 2 := by
        rw [hm1, Finset.sum_insert hnm, show m - 1 + 1 = m by omega, add_comm]
      rw [hsplit] at ih ⊢
      calc 3 * (∑ j ∈ Finset.range (m - 1), (j + 1) ^ 2 + m ^ 2 + (m + 1) ^ 2 +
            (∑ j ∈ Finset.range (m - 1), (j + 1) ^ 2 + m ^ 2))
          = 3 * (∑ j ∈ Finset.range (m - 1), (j + 1) ^ 2 + m ^ 2 +
              ∑ j ∈ Finset.range (m - 1), (j + 1) ^ 2) + 3 * ((m + 1) ^ 2 + m ^ 2) := by ring
        _ = m * (2 * m ^ 2 + 1) + 3 * ((m + 1) ^ 2 + m ^ 2) := by rw [ih]
        _ = (m + 1) * (2 * (m + 1) ^ 2 + 1) := by ring
  have hPcard : ((P ×ˢ P).filter (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1.1 + u.1.2 = u.2.1 + u.2.2)).card =
      k * (2 * k ^ 2 + 1) / 3 := by
    rw [hpart, Finset.card_biUnion hdisj]
    have hsq : ∑ m ∈ Finset.range (2 * k),
        ((P.filter (fun p => p.1 + p.2 = m)) ×ˢ (P.filter (fun q => q.1 + q.2 = m))).card =
        ∑ m ∈ Finset.range (2 * k), (P.filter (fun p => p.1 + p.2 = m)).card ^ 2 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.card_product, sq]
    rw [hsq, hsum_eq]
    have h3 := hclosed k hk
    omega
  rw [← hPcard]
  refine (Finset.card_bij (fun u _ => fun j : Fin 4 =>
    match j with
    | 0 => a + (u.1.1 : ℤ) * d
    | 1 => a + (u.1.2 : ℤ) * d
    | 2 => a + (u.2.1 : ℤ) * d
    | 3 => a + (u.2.2 : ℤ) * d) ?_ ?_ ?_).symm
  · intro u hu
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image]
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j
      · refine ⟨(u.1.1 : ℤ), ?_, rfl⟩; simp [hu.1.1.1]
      · refine ⟨(u.1.2 : ℤ), ?_, rfl⟩; simp [hu.1.1.2]
      · refine ⟨(u.2.1 : ℤ), ?_, rfl⟩; simp [hu.1.2.1]
      · refine ⟨(u.2.2 : ℤ), ?_, rfl⟩; simp [hu.1.2.2]
    · have heq : (u.1.1 : ℤ) + (u.1.2 : ℤ) = (u.2.1 : ℤ) + (u.2.2 : ℤ) := by
        exact_mod_cast hu.2
      change (a + (u.1.1 : ℤ) * d) + (a + (u.1.2 : ℤ) * d) =
        (a + (u.2.1 : ℤ) * d) + (a + (u.2.2 : ℤ) * d)
      linear_combination d * heq
  · intro u _ v _ huv
    have h0 : a + (u.1.1 : ℤ) * d = a + (v.1.1 : ℤ) * d := congrFun huv 0
    have h1 : a + (u.1.2 : ℤ) * d = a + (v.1.2 : ℤ) * d := congrFun huv 1
    have h2 : a + (u.2.1 : ℤ) * d = a + (v.2.1 : ℤ) * d := congrFun huv 2
    have h3 : a + (u.2.2 : ℤ) * d = a + (v.2.2 : ℤ) * d := congrFun huv 3
    have c0 : u.1.1 = v.1.1 := by
      exact_mod_cast mul_right_cancel₀ hd (add_left_cancel h0)
    have c1 : u.1.2 = v.1.2 := by
      exact_mod_cast mul_right_cancel₀ hd (add_left_cancel h1)
    have c2 : u.2.1 = v.2.1 := by
      exact_mod_cast mul_right_cancel₀ hd (add_left_cancel h2)
    have c3 : u.2.2 = v.2.2 := by
      exact_mod_cast mul_right_cancel₀ hd (add_left_cancel h3)
    exact Prod.ext (Prod.ext c0 c1) (Prod.ext c2 c3)
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image] at hf
    obtain ⟨x0, hx0, h0⟩ := hf.1 0
    obtain ⟨x1, hx1, h1⟩ := hf.1 1
    obtain ⟨x2, hx2, h2⟩ := hf.1 2
    obtain ⟨x3, hx3, h3⟩ := hf.1 3
    simp at hx0 hx1 hx2 hx3
    obtain ⟨i0, hi0, rfl⟩ := hx0
    obtain ⟨i1, hi1, rfl⟩ := hx1
    obtain ⟨i2, hi2, rfl⟩ := hx2
    obtain ⟨i3, hi3, rfl⟩ := hx3
    have hsumz : ((i0 : ℤ) + i1 - (i2 + i3)) * d = 0 := by
      have := hf.2
      rw [← h0, ← h1, ← h2, ← h3] at this
      linear_combination this
    have hsum : i0 + i1 = i2 + i3 := by
      have := (mul_eq_zero.mp hsumz).resolve_right hd
      omega
    refine ⟨((i0, i1), (i2, i3)), ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hi0, hi1⟩, ⟨hi2, hi3⟩⟩, hsum⟩
    · ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
