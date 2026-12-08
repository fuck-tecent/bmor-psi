import Mathlib

theorem Conjectures.Goldbach.R20FnSumDirichlet : (by
    classical
    exact ∀ (M : ℕ),
      (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors, (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)).card) =
      ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)).card * (M / d)) := by
  classical
  intro M
  let R (d : ℕ) := (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ
    (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
      (fun pq => pq.1 + pq.2 = d)).card
  let S := Finset.Icc 1 M
  change (∑ m ∈ S, ∑ d ∈ m.divisors, R d) = ∑ d ∈ S, R d * (M / d)
  have hs (m : ℕ) (hm : m ∈ S) : m.divisors = S.filter (fun d => d ∣ m) := by
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, S, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm1, (Nat.le_of_dvd hm1 hd).trans hmM⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  calc
    _ = ∑ m ∈ S, ∑ d ∈ S, if d ∣ m then R d else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hs m hm, Finset.sum_filter]
    _ = ∑ d ∈ S, ∑ m ∈ S, if d ∣ m then R d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hI : S = Finset.Ioc 0 M := by ext m; simp [S]; omega
      rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
      rfl
