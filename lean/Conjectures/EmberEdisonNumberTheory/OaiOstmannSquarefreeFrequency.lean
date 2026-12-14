import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannSquarefreeFrequency.Ostmann.QuadraticCenter.SquarefreeFrequency

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SquarefreeFrequency.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannSquarefreeFrequency :
    (∀ (L u : ℕ), 0 < L → 0 < u →
      ∃! a : ℕ × ℕ × ℕ, 0 < a.1 ∧ 0 < a.2.1 ∧ 0 < a.2.2 ∧
        Squarefree (a.1 * a.2.1) ∧ a.2.1 ∣ L ∧ a.1.Coprime L ∧
        a.1 * a.2.1 * a.2.2 ^ 2 = u) := by
  intro L u hL hu
  obtain ⟨a⟩ := OAI.Ostmann.exists_squarefreeFrequency hL hu
  refine ⟨(a.s, a.v, a.w), ⟨a.s_pos, a.v_pos, a.w_pos, a.kernel_squarefree,
    a.v_dvd, a.s_coprime, a.value⟩, ?_⟩
  rintro ⟨s, v, w⟩ ⟨hs, hv, hw, hsq, hdvd, hcop, hvalue⟩
  let b : OAI.Ostmann.SquarefreeFrequency L u := ⟨s, v, w, hs, hv, hw, hsq, hdvd, hcop, hvalue⟩
  exact congrArg (fun t : OAI.Ostmann.SquarefreeFrequency L u => (t.s, t.v, t.w))
    (OAI.Ostmann.SquarefreeFrequency.unique b a)
