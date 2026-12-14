import Conjectures.JoshiAbc.OpenaiRationalReduction
import Conjectures.JoshiAbc.OpenaiFiniteObstruction
import Conjectures.JoshiAbc.OpenaiWittVanishing
import Conjectures.JoshiAbc.OpenaiRationalProbes
import Conjectures.JoshiAbc.OpenaiWittCertificates

/-
Adapted from OpenAI/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Upstream source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Goldbach adaptation: expose the indicated result through a research desk entry point.
-/

theorem Conjectures.JoshiAbc.OpenaiClassicalAbc :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
        (c : ℝ) ≤ K * (↑((a * b * c).primeFactors.prod id) : ℝ) ^ (1 + ε) := by
  have certs := Conjectures.JoshiAbc.OpenaiWittCertificates Conjectures.JoshiAbc.OpenaiWittVanishing.2
  exact Conjectures.JoshiAbc.OpenaiRationalReduction Conjectures.JoshiAbc.OpenaiFiniteObstruction
    Conjectures.JoshiAbc.OpenaiWittVanishing.1 Conjectures.JoshiAbc.OpenaiRationalProbes certs.1 certs.2
