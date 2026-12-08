import Mathlib

theorem Conjectures.Goldbach.R20RingTwoPrimeCountParity : (by
    classical
    exact ∀ (n : ℕ) (_ : 6 ≤ n) (_ : Even n),
      Odd (((Finset.Icc 3 n).filter (fun p => p.Prime ∧ Odd p) ×ˢ
        (Finset.Icc 3 n).filter (fun p => p.Prime ∧ Odd p)).filter
        (fun pq => pq.1 + pq.2 = n)).card ↔ (n / 2).Prime) := by
  intro n hn6 hne
  let P : Finset ℕ := (Finset.Icc 3 n).filter (fun p => p.Prime ∧ Odd p)
  let S : Finset (ℕ × ℕ) := (P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)
  let T : Finset (ℕ × ℕ) := S.filter (fun pq => pq.1 ≠ pq.2)
  let F : Finset (ℕ × ℕ) := S.filter (fun pq => pq.1 = pq.2)
  change Odd S.card ↔ (n / 2).Prime
  have hmemP {p : ℕ} : p ∈ P ↔ 3 ≤ p ∧ p ≤ n ∧ p.Prime ∧ Odd p := by
    simp [P, and_assoc]
  have hmemS {p q : ℕ} : (p, q) ∈ S ↔ p ∈ P ∧ q ∈ P ∧ p + q = n := by
    simp [S, and_assoc]
  have hswapS {p q : ℕ} (h : (p, q) ∈ S) : (q, p) ∈ S := by
    rw [hmemS] at h ⊢
    exact ⟨h.2.1, h.1, by omega⟩
  have hF_subset : F ⊆ {(n / 2, n / 2)} := by
    intro x hx
    rw [Finset.mem_singleton]
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hxeq : x.1 = x.2 := (Finset.mem_filter.mp hx).2
    rw [hmemS] at hxS
    have hsum : x.1 + x.2 = n := hxS.2.2
    have h2 : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even hne
    have hx1 : x.1 = n / 2 := by omega
    exact Prod.ext hx1 (by omega)
  have hF_card_le_one : F.card ≤ 1 := by
    calc F.card ≤ ({(n / 2, n / 2)} : Finset (ℕ × ℕ)).card := Finset.card_le_card hF_subset
      _ = 1 := by simp
  have hF_one_iff : F.card = 1 ↔ (n / 2).Prime := by
    constructor
    · intro hcard
      have hpos : 0 < F.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hxsing := hF_subset hx
      rw [Finset.mem_singleton] at hxsing
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      rw [hmemS] at hxS
      rw [hxsing] at hxS
      exact (hmemP.mp hxS.1).2.2.1
    · intro hp
      have h2 : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even hne
      have h3 : 3 ≤ n / 2 := by omega
      have hle : n / 2 ≤ n := by omega
      have hodd : Odd (n / 2) := hp.odd_iff.mpr h3
      have hsum : n / 2 + n / 2 = n := by omega
      have hmem : (n / 2, n / 2) ∈ F := by
        rw [Finset.mem_filter]
        exact ⟨hmemS.mpr ⟨hmemP.mpr ⟨h3, hle, hp, hodd⟩,
          hmemP.mpr ⟨h3, hle, hp, hodd⟩, hsum⟩, rfl⟩
      have hF_eq : F = {(n / 2, n / 2)} := by
        refine Finset.Subset.antisymm hF_subset ?_
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hmem
      rw [hF_eq]
      simp
  have hF_odd_iff_one : Odd F.card ↔ F.card = 1 := by
    constructor
    · intro hodd
      rcases hodd with ⟨k, hk⟩
      omega
    · intro hone
      rw [hone]
      exact odd_one
  let A : Finset (ℕ × ℕ) := T.filter (fun pq => pq.1 < pq.2)
  let B : Finset (ℕ × ℕ) := T.filter (fun pq => pq.2 < pq.1)
  have hswapT {x : ℕ × ℕ} (hx : x ∈ T) : (x.2, x.1) ∈ T := by
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hxne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_filter]
    exact ⟨hswapS hxS, by omega⟩
  have hTB : T.filter (fun pq => ¬ pq.1 < pq.2) = B := by
    ext x
    simp only [B, Finset.mem_filter]
    constructor
    · rintro ⟨hxT, hxnot⟩
      have hxT' : x ∈ T := hxT
      change x ∈ S.filter (fun pq : ℕ × ℕ => pq.1 ≠ pq.2) at hxT'
      rw [Finset.mem_filter] at hxT'
      have hxne : x.1 ≠ x.2 := hxT'.2
      exact ⟨hxT, by omega⟩
    · rintro ⟨hxT, hlt⟩
      exact ⟨hxT, by omega⟩
  have hTsplit : T.card = A.card + B.card := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun pq : ℕ × ℕ => pq.1 < pq.2)
    rw [hTB] at h
    exact h.symm
  have hAB : A.image (fun x : ℕ × ℕ => (x.2, x.1)) = B := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
      have hyT : y ∈ T := (Finset.mem_filter.mp hyA).1
      have hylt : y.1 < y.2 := (Finset.mem_filter.mp hyA).2
      rw [Finset.mem_filter]
      exact ⟨hswapT hyT, hylt⟩
    · intro hx
      have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
      have hxlt : x.2 < x.1 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨(x.2, x.1), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨hswapT hxT, hxlt⟩
      · simp
  have hcardAB : A.card = B.card := by
    rw [← hAB]
    exact (Finset.card_image_of_injOn (f := fun x : ℕ × ℕ => (x.2, x.1)) (by
      intro x _ y _ h
      exact Prod.ext (by simpa using congrArg (fun z : ℕ × ℕ => z.2) h)
        (by simpa using congrArg (fun z : ℕ × ℕ => z.1) h))).symm
  have hTeven : Even T.card := by
    rw [hTsplit, hcardAB]
    exact ⟨A.card, by omega⟩
  have hSsplit : S.card = F.card + T.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun pq : ℕ × ℕ => pq.1 = pq.2)
    simpa [F, T] using h.symm
  have hpar : Odd S.card ↔ Odd F.card := by
    rw [hSsplit, Nat.odd_add]
    simp [hTeven]
  rw [hpar, hF_odd_iff_one, hF_one_iff]

