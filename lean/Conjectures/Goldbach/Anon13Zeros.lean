import Mathlib
import Conjectures.Goldbach.Anon13Zeros.Enumeration
import Conjectures.Goldbach.Anon13Zeros.EffectivePeriod

open Anon13Zeros

theorem Conjectures.Goldbach.Anon13Zeros : (by
  classical
  exact
    let R := fun (c v : List ℤ) (u : ℕ → ℤ) =>
    (∀ i < c.length, u i = List.getD v i 0) ∧
    (∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, (List.getD c i 0) * u (n+i))
    ∃ alg : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable alg ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length → R c v u →
    let out := alg (c,v)
    (∀ p ∈ out.2, 0 < p.2) ∧ ∀ n, (u n = 0 ↔ n ∈ out.1 ∨ ∃ p ∈ out.2, ∃ j : ℕ, n = p.1 + p.2*j)) := by
  obtain ⟨exponent,hcomp,hperiod⟩ := effectivePeriod
  refine ⟨algorithm exponent,computable_algorithm hcomp,?_⟩
  intro coeffs initial seq hpos hlen hseq
  let start := startAt exponent (coeffs,initial)
  let step := period coeffs.length
  have hrec (num : ℕ) : seq (num+coeffs.length) =
      ∑ idx : Fin coeffs.length, coeffs.getD idx.val 0 * seq (num+idx.val) := by
    rw [hseq.2, ← Fin.sum_univ_eq_sum_range]
  have hh := hperiod coeffs.length hpos (fun idx => coeffs.getD idx.val 0) seq hrec
    (magnitude (coeffs,initial)) (le_max_of_le_left (size_spec coeffs).1)
    (fun idx => le_max_of_le_left ((size_spec coeffs).2 idx.val))
    (fun idx hi => by rw [hseq.1 idx hi]; exact le_max_of_le_right ((size_spec initial).2 idx))
  exact describe_spec seq _ start step (period_pos _) (fun idx hi =>
    (simulate_spec coeffs initial seq hlen hseq.1 hseq.2 (start + step - coeffs.length)).2 idx
      (by omega)) hh
