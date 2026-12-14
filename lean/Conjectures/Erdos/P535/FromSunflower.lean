import Mathlib
import Conjectures.Erdos.P535.Finite
import Conjectures.Erdos.P535.LogBound

/-!
Derive the frozen equal-gcd estimate directly from the frozen statement of
Erdős problem 20. The classical factorial bound is used only to ensure
that the infimum in the hypothesis is attained.
-/

namespace GcdSunflower

open Filter Real Finset
open scoped Classical

theorem of_sunflower (hsun : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (n k : ℕ) := sInf {m : ℕ | ∀ (V : Type) (F : Finset (Finset V)),
  (∀ S ∈ F, S.card = n) → m ≤ F.card → ∃ B ⊆ F, B.card = k ∧
    ∃ core : Finset V, ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core};
∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → f n k < c ^ n
))) :
    (letI := Classical.propDecidable;
open ArithmeticFunction in
open Filter Real in
open scoped omega Omega in
let f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k};
∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ)))) := by
  intro f r hr
  obtain ⟨C, hC, hexp⟩ := hsun r (by omega)
  have hbase : Exponential r C := hexp
  have hc : 1 ≤ ((2*C : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*C by omega)
  refine ⟨64 + 2 * log ((2*C : ℕ) : ℝ), by linarith [log_nonneg hc], ?_⟩
  have hz : ∀ᶠ N : ℕ in atTop, 4 ≤ log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hz, eventually_gt_atTop 0] with N hlog hN
  have hY := (cutoff_bounds N hlog).1
  have hfin : f r N ≤ (Nat.log 2 N + 1) ^ cutoff N * (2*C) ^ Nat.log (cutoff N) N := by
    unfold f
    apply csSup_le
    · refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
      intro S hS heq
      have hh := card_le_card hS
      rw [card_empty, heq] at hh
      omega
    · rintro k ⟨A, hA, havoid, rfl⟩
      exact finite_bound hC hbase hA havoid hY
  exact (Nat.cast_le.mpr hfin).trans (growth_bound C N hC hN hlog)

end GcdSunflower
