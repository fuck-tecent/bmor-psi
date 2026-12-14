import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Erdos.P145.AbcAP
import Conjectures.Erdos.P145.Tail

/-
Erdős problem 145: for every real exponent at least zero the normalised moment of the gaps
between consecutive squarefree numbers converges.

Proof outline (Granville, ABC allows us to count squarefrees, IMRN 1998):
* abc (merged theorem OaiDec12B01AbcVariantsLtConstantMul) together with a Belyi polynomial
  for an arithmetic progression of marks bounds the product of the large prime square factors
  of `n, n + M, ..., n + (k-1) M` by `C n ^ 2` (P145/AbcAP, P145/Belyi).
* hence every gap after `s i` is at most `s i ^ δ` for large `i` (P145/GapBound);
* a sieve over progressions gives a uniform tail bound for all natural moments (P145/Tail);
* the gap-length densities and the Cauchy argument of Erdős 1951 finish the proof
  (P145/Erdos1951, adapted from yooeonwoo/erdos-145-squarefree-gaps-lean, Apache-2.0).
-/

theorem Conjectures.Erdos.P145 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let s := Nat.nth (Squarefree : ℕ → Prop);
∀ α : ℝ, 0 ≤ α → ∃ L : ℝ, Tendsto (fun x : ℝ =>
  (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n => (s n : ℝ) ≤ x),
    ((s (n+1) : ℝ) - s n)^α) / x) atTop (𝓝 L)
)) := by
  have abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) :=
    Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  have hgap := Erdos145.gap_le_rpow (Erdos145.abc_ap_bound abc)
  have htail : ∀ a : ℕ, ∀ ε > (0 : ℝ), ∃ D : ℕ, 1 ≤ D ∧ ∃ X : ℝ, ∀ x ≥ X,
      (1 / x) * ∑ n ∈ (Erdos145.A x).filter (fun n => D ≤ Erdos145.s (n + 1) - Erdos145.s n),
        ((Erdos145.s (n + 1) - Erdos145.s n : ℕ) : ℝ) ^ a ≤ ε := by
    intro a ε hε
    obtain ⟨D, hD, X, hX⟩ := Erdos145.tail_pow hgap (a + 1) (by omega) ε hε
    refine ⟨D, hD, max X 0, fun x hx => le_trans ?_ (hX x (le_trans (le_max_left _ _) hx))⟩
    have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro n _
    have h1 : (1 : ℝ) ≤ ((Erdos145.s (n + 1) - Erdos145.s n : ℕ) : ℝ) := by
      have := Erdos145.gap_pos n
      exact_mod_cast this
    exact pow_le_pow_right₀ h1 (by omega)
  exact Erdos145.final_of_moments_frozen (fun α hα => Erdos145.moments_of_nat_tail htail α hα)
