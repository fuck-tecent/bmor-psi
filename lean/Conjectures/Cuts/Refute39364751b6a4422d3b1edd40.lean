import Conjectures.Cuts.Refute39364751b6a4422d3b1edd40.Obstructions
import Conjectures.Cuts.Refute39364751b6a4422d3b1edd40.Sieve

/-
Refutation by a sparse family of inputs.

Take b = 2^w and k = 2^b. Work on the cycle with 4b binary digits. A new
winning site must have two winning predecessors with different jump exponents.
We keep the whole set of starting residues used by each such derivation.

Geometry bounds the bit strings possible in every gap between the initial
jump positions. Counting turns these bounds into estimates on the frequency
of configurations among the even inputs. Derivations treats the first
encounters of at most four starting sites, including overlapping histories.
Obstructions extracts a configuration of one to eight different sites that
would occur too frequently if every origin were winning.

Sieve proves the incompatible upper bound by counting inputs on which all
the complementary integers avoid small divisors. The forward argument only
needs this necessary condition for a hit. Both directions of the round
equivalences and the two primality conditions are retained in the statement.
-/

theorem Conjectures.Cuts.Refute39364751b6a4422d3b1edd40 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let hit := fun x : ℕ => Nat.Prime (2*x+1) ∧ Nat.Prime (n-(2*x+1))
        let m := k^4
        let b := Nat.log 2 k
        ∃ R : ℕ → ℕ → Prop,
          (∀ x < m, R 0 x ↔ hit x) ∧
          (∀ d < b, ∀ x < m, R (d+1) x ↔
            R d x ∨ ∀ j < k, ∃ i < k, i ≠ j ∧
              (R d ((x+2^i) % m) ∨ R d ((x+m-2^i % m) % m))) ∧
          ∀ x < m, R b x) := by
  intro win
  apply Veto.no_strategy Veto.scarcity
  intro k hk n hn hn' he
  obtain ⟨R,h₀,hs,hf⟩ := win k hk n hn hn' he
  refine ⟨R,?_,?_,hf⟩
  · intro x hx h
    exact Veto.prime_unsplit ((h₀ x hx).mp h).2
  · intro t ht x hx h
    exact (hs t ht x hx).mp h
