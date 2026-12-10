import Mathlib

theorem Conjectures.Goldbach.R32SnULeFPlusP : (by
    classical
    have pn : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    have Sn : ℕ → AddSubmonoid ℕ := fun n =>
      AddSubmonoid.closure {q : ℕ | q.Prime ∧ pn n ≤ q}
    have f : ℕ → ℕ := fun n => sSup {m : ℕ | m ∉ (Sn n : Set ℕ)}
    have atom : ℕ → ℕ → Prop := fun n m => m ∈ (Sn n : Set ℕ) ∧ m ≠ 0 ∧
      ¬ ∃ a b : ℕ, a ∈ (Sn n : Set ℕ) ∧ b ∈ (Sn n : Set ℕ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = m
    have u : ℕ → ℕ := fun n => sSup {m : ℕ | atom n m}
    have genus : ℕ → ℕ := fun n =>
      ((Finset.range (f n + 1)).filter (fun m : ℕ => m ∉ (Sn n : Set ℕ))).card
    have emb : ℕ → ℕ := fun n =>
      ((Finset.range (f n + pn n + 1)).filter (fun m : ℕ => atom n m)).card
    exact ∀ n : ℕ, 1 ≤ n → u n ≤ f n + pn n) := by
  classical
  let z (n : ℕ) := Nat.nth Nat.Prime (n-1)
  let gen (n : ℕ) : Set ℕ := {q : ℕ | q.Prime ∧ z n ≤ q}
  let S (n : ℕ) := AddSubmonoid.closure (gen n)
  let F (n : ℕ) := sSup {m : ℕ | m ∉ S n}
  change ∀ n : ℕ, 1 ≤ n →
    sSup {m : ℕ | m ∈ S n ∧ m ≠ 0 ∧ ¬ ∃ a b : ℕ,
      a ∈ S n ∧ b ∈ S n ∧ a ≠ 0 ∧ b ≠ 0 ∧ a+b = m} ≤ F n + z n
  intro n _
  have hp : (z n).Prime := Nat.prime_nth_prime _
  have hgen : z n ∈ S n := by
    apply AddSubmonoid.subset_closure
    exact ⟨hp, le_rfl⟩
  obtain ⟨q, hqsize, hq⟩ := Nat.exists_infinite_primes (z n+1)
  have hpq : z n < q := by omega
  have coin := frobeniusNumber_pair ((Nat.coprime_primes hp hq).2 hpq.ne) hp.one_lt hq.one_lt
  have sub : ({z n, q} : Set ℕ) ⊆ gen n := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      exact ⟨hp, le_rfl⟩
    · have he : x = q := Set.mem_singleton_iff.mp h
      subst x
      exact ⟨hq, hpq.le⟩
  have inc := AddSubmonoid.closure_mono sub
  have hb : BddAbove {m : ℕ | m ∉ S n} := by
    refine ⟨z n*q-z n-q, ?_⟩
    intro m hm
    exact coin.2 (show m ∉ AddSubmonoid.closure {z n, q} from fun h => hm (inc h))
  apply csSup_le'
  intro m hm
  obtain ⟨_, _, hatom⟩ := hm
  by_contra! h
  have hgt : F n < m-z n := by omega
  have hmem : m-z n ∈ S n := by
    by_contra hh
    have hle : m-z n ≤ F n := le_csSup hb hh
    omega
  exact hatom ⟨z n, m-z n, hgen, hmem, hp.ne_zero, by omega, by omega⟩
