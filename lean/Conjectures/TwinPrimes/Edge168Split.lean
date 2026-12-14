import Mathlib

theorem Conjectures.TwinPrimes.Edge168Split : (by
  classical
  exact
    ∀ d h f t u a b c e r : ℂ, d = h+a+b+r → u = t-c-e → d = (h-f)+(f-u)+t+(a-c)+(b-e)+r) := by
  intro d h f t u a b c e r h1 h2
  subst h1
  subst h2
  ring
