import Mathlib

theorem Conjectures.Goldbach.Wave15Bridge : (by
  classical
  exact
    let zeros := fun (T : ℝ) (S : Finset ℂ) => ∀ r : ℂ,
     (r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0)
    let W := fun (S : Finset ℂ) (x : ℝ) =>
     x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r).re -
     Real.log (2*Real.pi) - Real.log (1-1/x^2)/2
    let J := fun (S : Finset ℂ) (n : ℕ) => W S (n+1/2) - W S ((n : ℝ)-1/2)
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    let clean := fun n : ℕ => ¬ ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ n = a^k
    let hit := fun (S : Finset ℂ) (n : ℕ) => 2 ≤ n ∧ clean n ∧ 1/3 < J S n
    let pairs := fun (S : Finset ℂ) (N : ℕ) =>
     ((Finset.range N).filter (fun n => hit S n ∧ hit S (N-n))).card
    ∀ K : ℕ, 4 ≤ K →
     (∀ N : ℕ, 2 < N → N < K → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) →
     (∀ N : ℕ, K ≤ N → Even N → ∃ S : Finset ℂ, zeros ((N : ℝ)*(Real.log N)^3) S ∧
     (∀ n : ℕ, 2 ≤ n → n ≤ N → |J S n - L n| ≤ 1/8) ∧
     (N : ℝ)/(10*(Real.log N)^2) ≤ (pairs S N : ℝ)) →
     ∀ N : ℕ, 2 < N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) := by
  classical
  intro zeros W J L C clean hit pairs K hK small large N hN evenN
  by_cases h : N < K
  · exact small N hN h evenN
  obtain ⟨S, _, acc, lower⟩ := large N (le_of_not_gt h) evenN
  have logpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have pos : 0 < (pairs S N : ℝ) := lt_of_lt_of_le (by positivity) lower
  have count : 0 < pairs S N := by exact_mod_cast pos
  unfold pairs at count
  obtain ⟨n, hn⟩ := Finset.card_pos.mp count
  obtain ⟨hr, ha, hb⟩ := Finset.mem_filter.mp hn
  have prime : ∀ m : ℕ, m ≤ N → hit S m → m.Prime := by
    rintro m hm ⟨two, cl, jump⟩
    have bound := (abs_le.mp (acc m two hm)).2
    have hp : 0 < L m := by linarith only [bound, jump]
    obtain ⟨p, k, pp, hk, eq⟩ := (isPrimePow_nat_iff m).mp
      (ArithmeticFunction.vonMangoldt_pos_iff.mp hp)
    by_cases one : k = 1
    · rw [one, pow_one] at eq
      exact eq ▸ pp
    exact False.elim (cl ⟨p, k, pp.two_le, by omega, eq.symm⟩)
  have le := (Finset.mem_range.mp hr).le
  exact ⟨n, N-n, prime n le ha, prime _ (Nat.sub_le _ _) hb, Nat.add_sub_of_le le⟩
