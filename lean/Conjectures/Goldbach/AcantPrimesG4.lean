import Mathlib

theorem Conjectures.Goldbach.AcantPrimesG4 : (by
  classical
  exact ∀ n : ℕ, ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ => x.1.Prime ∧ x.2.Prime ∧ x.1+x.2=n)).card = 2*((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1+x.2=n)).card - (if ∃ p : ℕ, p.Prime ∧ 2*p=n then 1 else 0)) := by
  classical
  intro n
  set S := (Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ => x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 = n)
  set S_lt := S.filter (fun x : ℕ × ℕ => x.1 < x.2)
  set S_gt := S.filter (fun x : ℕ × ℕ => x.2 < x.1)
  set S_eq := S.filter (fun x : ℕ × ℕ => x.1 = x.2)
  have hSle : (Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter
      (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 = n) = S_lt ∪ S_eq := by
    ext x
    simp only [S, S_lt, S_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hle, h1, h2, h3⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact ⟨⟨hx, h1, h2, h3⟩, hlt⟩
      · right; exact ⟨⟨hx, h1, h2, h3⟩, heq⟩
    · rintro (⟨⟨hx, h1, h2, h3⟩, hlt⟩ | ⟨⟨hx, h1, h2, h3⟩, heq⟩)
      · exact ⟨hx, hlt.le, h1, h2, h3⟩
      · exact ⟨hx, heq.le, h1, h2, h3⟩
  have hS_part : S = S_lt ∪ (S_eq ∪ S_gt) := by
    ext x
    simp only [S, S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · left; exact ⟨hx, h⟩
      · right; left; exact ⟨hx, h⟩
      · right; right; exact ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd_lt_eq : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [S_lt, S_eq, Finset.mem_filter] at h1 h2; omega
  have hd_eq_gt : Disjoint S_eq S_gt := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [S_eq, S_gt, Finset.mem_filter] at h1 h2; omega
  have hd_lt_eg : Disjoint S_lt (S_eq ∪ S_gt) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with h2 | h2 <;> omega
  have hswap : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.2.1, hx.1.2.1, by omega⟩, hx.2⟩
    · intro x _ y _ hxy
      exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
    · intro y hy
      simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_product] at hy ⊢
      exact ⟨(y.2, y.1), ⟨⟨⟨hy.1.1.2, hy.1.1.1⟩, hy.1.2.2.1, hy.1.2.1, by omega⟩, hy.2⟩, rfl⟩
  have hSeq_card : S_eq.card = if ∃ p : ℕ, p.Prime ∧ 2 * p = n then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨p, hp, h2p⟩ := hex
      have hset : S_eq = {(p, p)} := by
        ext ⟨a, b⟩
        simp only [S_eq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, _, hab⟩, rfl⟩
          have : a = p := by omega
          exact ⟨this, this⟩
        · rintro ⟨ha_eq, hb_eq⟩
          rw [ha_eq, hb_eq]
          have hp2 : 2 ≤ p := hp.two_le
          have hpn : p ≤ n := by omega
          exact ⟨⟨⟨⟨hp2, hpn⟩, ⟨hp2, hpn⟩⟩, hp, hp, by omega⟩, rfl⟩
      rw [hset, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨a, b⟩ hab
      simp only [S_eq, S, Finset.mem_filter] at hab
      exact hex ⟨a, hab.1.2.1, by omega⟩
  rw [hSle, Finset.card_union_of_disjoint hd_lt_eq]
  have hS_card : S.card = S_lt.card + (S_eq.card + S_gt.card) := by
    rw [hS_part, Finset.card_union_of_disjoint hd_lt_eg, Finset.card_union_of_disjoint hd_eq_gt]
  rw [hswap] at hS_card
  rw [hSeq_card] at hS_card ⊢
  omega
