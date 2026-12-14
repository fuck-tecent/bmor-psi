import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAdditiveNumberTheoryCircleMethod
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith

open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

noncomputable def logPrimePhase (x : ℝ) (k : ℕ) : ℂ :=
  if k.Prime then (Real.log k : ℂ) * e (x*k) else 0

noncomputable def windowLogPrimeSum (w : ℝ → ℂ) (X x : ℝ) : ℂ :=
  ∑ k ∈ Ioc 0 ⌊X⌋₊, w ((k : ℝ)/X) * logPrimePhase x k

noncomputable def primeWindowCoeff (w : ℝ → ℂ) (X : ℝ) (k : ℕ) : ℂ :=
  if k.Prime then w ((k : ℝ)/X) * (Real.log k : ℂ) else 0

theorem windowLogPrimeSum_eq_expSum (w : ℝ → ℂ) (X : ℝ) :
    windowLogPrimeSum w X = expSum (primeWindowCoeff w X) (Ioc 0 ⌊X⌋₊) := by
  funext t
  unfold windowLogPrimeSum expSum
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.Prime <;> simp [logPrimePhase,primeWindowCoeff,hk,mul_assoc]

theorem windowLogPrimeSum_periodic (w : ℝ → ℂ) (X : ℝ) :
    Function.Periodic (windowLogPrimeSum w X) 1 := by
  rw [windowLogPrimeSum_eq_expSum]
  intro t
  exact periodic_expSum _ _ t 

theorem windowLogPrimeSum_frozen_shape (w : ℝ → ℝ) (X : ℕ) (x : ℝ) :
    windowLogPrimeSum (fun t => (w t : ℂ)) (X : ℝ) x =
      ∑ p ∈ ((Finset.range (X + 1)).filter Nat.Prime),
        ((Real.log (p : ℝ) * w ((p : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((p : ℝ)*x) : ℝ) : ℂ) * Complex.I) := by
  unfold windowLogPrimeSum logPrimePhase
  simp only [Nat.floor_natCast, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have he : (Ioc 0 X).filter Nat.Prime = (range (X+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_range]
    constructor
    · intro h
      exact ⟨by omega, h.2⟩
    · intro h
      have := h.2.pos
      exact ⟨⟨by omega, by omega⟩, h.2⟩
  rw [he]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Complex.ofReal_mul, e]
  push_cast
  ring_nf

theorem windowLogPrimeSum_energy (w : ℝ → ℂ) {X B : ℝ}
    (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hw : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖w u‖ ≤ B) :
    (∫ x in (0 : ℝ)..1, ‖windowLogPrimeSum w X x‖^2) ≤ X*(B*Real.log X)^2 := by
  have hXp : 0 < X := by linarith
  have hL := Real.log_nonneg hX
  rw [windowLogPrimeSum_eq_expSum, integral_norm_sq_expSum]
  calc
    _ ≤ ∑ _k ∈ Ioc (0 : ℕ) ⌊X⌋₊, (B*Real.log X)^2 := by
      apply sum_le_sum
      intro k hk
      have hk1 : 1 ≤ k := (mem_Ioc.mp hk).1
      have hkX := (Nat.cast_le.mpr (mem_Ioc.mp hk).2 : (k : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hXp.le)
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      by_cases hp : k.Prime
      · rw [primeWindowCoeff, if_pos hp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg hk1r)]
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul (hw _ ⟨by positivity, (div_le_iff₀ hXp).2 (by simpa using hkX)⟩)
          (Real.log_le_log (by positivity : 0 < (k : ℝ)) hkX)
          (Real.log_nonneg hk1r) hB
      · simpa [primeWindowCoeff,hp] using (sq_nonneg (B*Real.log X))
    _ = (⌊X⌋₊ : ℝ)*(B*Real.log X)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hXp.le) (sq_nonneg _)

end SignedArcs
