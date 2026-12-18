import Conjectures.Oeis.A237720Conjecture1.Main

/-
OEIS A237720 Conjecture 1.
Formal statement adapted for this platform from Formal Conjectures,
FormalConjectures/OEIS/237720.lean, OeisA237720.conjecture_1,
by The Formal Conjectures Authors (Apache-2.0).
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/237720.lean
https://oeis.org/A237720

Proof uses verified modules Main (GRH/RH) and Conjectures.Goldbach.RhSchoenfeldPsi
(Apache-2.0) via a Fejer-tent explicit formula, a certified Pocklington prime ladder
on [3301, 4001316997], and a certified small-n interval cover on [6, 10903206).
-/

theorem Conjectures.Oeis.A237720Conjecture1 : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      ∑ p ∈ Finset.Icc 1 ((n + 1) / 2),
        if p.Prime ∧ (Nat.sqrt (n - p)).Prime then 1 else 0
    ∀ (n : ℕ) (hn : 5 < n), 0 < a n) :=
  A237720C1.conjecture_1
