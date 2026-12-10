import Mathlib

theorem Conjectures.Goldbach.R32SnFrobeniusRange : (by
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
    exact ∀ n : ℕ, 1 ≤ n → f n ≤ pn n * pn (n + 1) - pn n - pn (n + 1)) := by
  let z (n : ℕ) := Nat.nth Nat.Prime (n-1)
  let gen (n : ℕ) : Set ℕ := {q : ℕ | q.Prime ∧ z n ≤ q}
  change ∀ n : ℕ, 1 ≤ n →
    sSup {m : ℕ | m ∉ AddSubmonoid.closure (gen n)} ≤ z n*z (n+1)-z n-z (n+1)
  intro n hn
  have hp : (z n).Prime := Nat.prime_nth_prime _
  have hq : (z (n+1)).Prime := Nat.prime_nth_prime _
  have hlt : z n < z (n+1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : n-1 < (n+1)-1)
  have cop := (Nat.coprime_primes hp hq).2 hlt.ne
  have bound := frobeniusNumber_pair cop hp.one_lt hq.one_lt
  have sub : ({z n, z (n+1)} : Set ℕ) ⊆ gen n := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      exact ⟨hp, le_rfl⟩
    · have he : x = z (n+1) := Set.mem_singleton_iff.mp h
      subst x
      exact ⟨hq, hlt.le⟩
  have incl := AddSubmonoid.closure_mono sub
  apply csSup_le'
  intro m hm
  exact bound.2 (show m ∉ AddSubmonoid.closure {z n, z (n+1)} from
    fun h => hm (incl h))
