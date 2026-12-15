import Mathlib

/- At k = 20 the destination erases a multiple of 120 from the
   difference. The two possible prime residues give different small
   divisors, both strictly smaller than the tested difference. -/
private theorem destination_misses (p : ℕ) (hp : p.Prime)
    (hl : 5 ≤ p) (hu : p ≤ 20^4) :
    ¬ Nat.Prime (1048586 + 6 * ((p / 6) % 20) - p) := by
  have h₂ : ¬ 2 ∣ p := by
    intro h
    have := (Nat.dvd_prime hp).mp h
    omega
  have h₃ : ¬ 3 ∣ p := by
    intro h
    have := (Nat.dvd_prime hp).mp h
    omega
  change p ≤ 160000 at hu
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
  intro h
  rcases hr with hr | hr
  · have hd : 5 ∣ 1048586 + 6 * ((p / 6) % 20) - p := by omega
    have := (Nat.dvd_prime h).mp hd
    omega
  · have hd : 3 ∣ 1048586 + 6 * ((p / 6) % 20) - p := by omega
    have := (Nat.dvd_prime h).mp hd
    omega

theorem Conjectures.Cuts.Refute6f56c3f798a4cde3091f8a01 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (k^4)).filter Nat.Prime
        let hit := fun j p : ℕ => Nat.Prime (n+6*j-p)
        let dest := fun p : ℕ => (p/6) % k
        let go := fun i p : ℕ => if hit i p ∧ hit (dest p) p then dest p else i
        ∃ d : ℕ → ℕ → ℝ, ∀ i < k, ∀ j < k,
          0 ≤ d i j ∧ d i j ≤ (k:ℝ)^3 ∧
          (i = j → d i j = 0) ∧
          (i ≠ j → d i j ≥ 1 +
            (∑ p ∈ P, d (go i p) (go j p))/(P.card:ℝ))) := by
  intro claim
  obtain ⟨d, hd⟩ := claim 20 le_rfl 1048586 (by decide) (by decide) ⟨524293, rfl⟩
  let P := (Finset.Icc 5 (20^4)).filter Nat.Prime
  let hit := fun j p : ℕ => Nat.Prime (1048586 + 6*j - p)
  let dest := fun p : ℕ => (p / 6) % 20
  let go := fun i p : ℕ => if hit i p ∧ hit (dest p) p then dest p else i
  have stationary (p : ℕ) (hp : p ∈ P) (i : ℕ) : go i p = i := by
    obtain ⟨hmem,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hmem
    exact ite_eq_right (fun h => destination_misses p hprime hl hu h.2)
  have hn : P.Nonempty :=
    ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, by decide⟩⟩
  have hc : (P.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hn).ne'
  have havg : (∑ p ∈ P, d (go 0 p) (go 1 p)) / (P.card : ℝ) = d 0 1 := by
    apply (div_eq_iff hc).mpr
    calc
      _ = ∑ _p ∈ P, d 0 1 := Finset.sum_congr rfl fun p hp => by
        rw [stationary p hp 0, stationary p hp 1]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have drop : d 0 1 ≥ 1 + (∑ p ∈ P, d (go 0 p) (go 1 p)) / (P.card : ℝ) :=
    (hd 0 (by decide) 1 (by decide)).2.2.2 (by decide)
  rw [havg] at drop
  linarith
