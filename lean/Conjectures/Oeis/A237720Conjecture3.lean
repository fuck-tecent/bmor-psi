import Conjectures.Oeis.A237720Conjecture3.Main

/-
OEIS A237720 Conjecture 3.
Formal statement adapted for this platform from Formal Conjectures,
FormalConjectures/OEIS/237720.lean, OeisA237720.conjecture_3,
by The Formal Conjectures Authors (Apache-2.0).
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/237720.lean
https://oeis.org/A237720

Proof uses verified modules Main (GRH/RH) and Conjectures.Goldbach.RhSchoenfeldPsi
(Apache-2.0) via a Fejer-tent explicit formula, a certified Pocklington prime ladder
on [3301, 4001316997], and a certified small-n interval cover on [3, 10896599).
-/

theorem Conjectures.Oeis.A237720Conjecture3 : (by
  classical
  exact
    ∀ (n : ℕ) (hn : 2 < n), ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime) :=
  A237720C3.conjecture_3
