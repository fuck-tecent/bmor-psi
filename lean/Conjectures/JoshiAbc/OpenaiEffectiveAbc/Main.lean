import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.EffectiveBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.OptimalSearch
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLogRadicalReduction
import Conjectures.JoshiAbc.OpenaiAbcOneTarget
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective

 
theorem log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) :=
  Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLogRadicalReduction Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing Conjectures.JoshiAbc.OpenaiAbcOneTarget

 
theorem effective_abc : EffectiveBound :=
  effective_abc_of_log_radical_bound log_radical_bound

 
theorem computable_optimal_search :
    (∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ t : ℕ × ℕ, AllowedPair t → cutoff δ ≤ t.1 + t.2 →
      pairRatio δ t < pairRatio δ (1, 1)) ∧
    ∃ pairs : ℕ × ℕ → List (ℕ × ℕ), Computable pairs ∧
      ∀ p q : ℕ, 0 < p → 0 < q →
        let δ : ℝ := (p : ℝ) / q
        pairs (p, q) ≠ [] ∧
        (∀ t, t ∈ pairs (p, q) ↔
          AllowedPair t ∧ ∀ u, AllowedPair u → pairRatio δ u ≤ pairRatio δ t) ∧
        (∀ t ∈ pairs (p, q), t.1 + t.2 < cutoff δ) :=
  ⟨effective_abc.bound, fun δ hd t ht hn =>
    effective_abc.strict δ hd t.1 t.2 (t.1 + t.2) ⟨ht.1, ht.2.1, rfl, ht.2.2⟩ hn,
    optimal_search_of_log_radical_bound log_radical_bound⟩

 
theorem explicit_abc_bound (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) :=
  effective_abc.bound δ hδ a b c ha hb hadd hcop

 
theorem strict_cutoff (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) :=
  effective_abc.strict δ hδ t.1 t.2.1 t.2.2 ht hc

 
theorem optimal_multiplier (δ : ℝ) (hδ : 0 < δ) :
    (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ) :=
  effective_abc.optimal δ hδ

 
theorem primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ :=
  ⟨threshold, winners, effective_abc.effective.1, effective_abc.effective.2.1,
    fun p q hp hq => ⟨effective_abc.threshold_eq p q hp hq, effective_abc.enumeration p q hp hq⟩⟩

 
theorem primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  obtain ⟨_, _, hpower, hdyadic⟩ := effective_abc.effective
  refine ⟨maximumPower, fun x n => dyadic x.2 (maximumPower x.1 x.2) n,
    hpower, ?_, effective_abc.value⟩
  exact hdyadic.comp ((Primrec.snd.comp Primrec.fst).pair
    ((Primrec.comp hpower Primrec.fst).pair Primrec.snd))

end OAI.NumberTheory.ABC.Effective
