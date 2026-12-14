import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenMaskedWitness
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.BumpFull
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set Finset
open scoped Interval
namespace SignedArcs

noncomputable def frozenSignedPeak : ℕ → ℕ → ℂ := by
  classical
  exact
    let w : ℝ → ℝ := fun x =>
      if (1 / 3 : ℝ) < x ∧ x < 2 / 3 then
        Real.exp (-1 / ((x - 1 / 3) * (2 / 3 - x))) else 0
    let e : ℝ → ℂ := fun x =>
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let primeSum : ℕ → ℝ → ℂ := fun N t =>
      ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime),
        (((Real.log (p : ℝ) * w ((p : ℝ) / (N : ℝ))) : ℝ) : ℂ) * e ((p : ℝ) * t)
    let Q : ℕ → ℕ := fun X => ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊
    let largePart : ℕ → Set ℝ := fun X =>
      {t : ℝ | (X : ℝ) ^ (11 / 20 : ℝ) ≤ ‖primeSum X t‖ ∧
        ¬∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q X : ℝ) / (X : ℝ)}
    let signedPeak : ℕ → ℕ → ℂ := fun X n =>
      intervalIntegral ((largePart X).indicator
        (fun t : ℝ => primeSum X t ^ 2 * e (-(n : ℝ) * t)))
        0 1 MeasureTheory.volume
    signedPeak

theorem mask_peak_frozen_eq (X n : ℕ) :
    frozenSignedPeak X n =
      maskedPeak (windowLogPrimeSum FrozenPeakWeight.wc (X : ℝ))
        ((X : ℝ) ^ (11/20 : ℝ)) (smallArc (X : ℝ) ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊) (n : ℤ) := by
  classical
  unfold frozenSignedPeak maskedPeak flightFourier
  dsimp only
  have hfun (t : ℝ) := windowLogPrimeSum_frozen_shape FrozenPeakWeight.w X t
  simp only [FrozenPeakWeight.w] at hfun
  simp_rw [← hfun]
  push_cast
  congr 1
  funext t
  by_cases h : t ∈ (smallArc (X : ℝ) ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊)ᶜ ∩
        {x : ℝ | (X : ℝ) ^ (11/20 : ℝ) ≤ ‖windowLogPrimeSum FrozenPeakWeight.wc (X : ℝ) x‖}
  · have hh : (X : ℝ) ^ (11/20 : ℝ) ≤ ‖windowLogPrimeSum FrozenPeakWeight.wc (X : ℝ) t‖ ∧
        t ∉ smallArc (X : ℝ) ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊ := ⟨h.2,h.1⟩
    simp only [maskedSquare, h, Set.indicator_of_mem, smallArc] at *
    rw [Set.indicator_of_mem hh]
    rw [Set.indicator_of_mem h]
    rfl
  · have hh : ¬ ((X : ℝ) ^ (11/20 : ℝ) ≤ ‖windowLogPrimeSum FrozenPeakWeight.wc (X : ℝ) t‖ ∧
        t ∉ smallArc (X : ℝ) ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊) := fun hh => h ⟨hh.2,hh.1⟩
    simp only [maskedSquare, h, Set.indicator_of_notMem, zero_mul, smallArc] at *
    rw [Set.indicator_of_notMem hh]
    rw [Set.indicator_of_notMem h, zero_mul]

theorem frozen_wc_bounds :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, ‖deriv FrozenPeakWeight.wc u‖ ≤ A) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, ‖FrozenPeakWeight.wc u‖ ≤ B) := by
  have hw : ContDiff ℝ 1 FrozenPeakWeight.wc := FrozenPeakWeight.wc_smooth.of_le (by norm_num)
  have hd := (hw.continuous_deriv (by norm_num)).norm
  have hf := hw.continuous.norm
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (β := ℝ) (K := Set.Icc (0:ℝ) 1) hd.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (β := ℝ) (K := Set.Icc (0:ℝ) 1) hf.continuousOn
  have ha (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) := hA (Set.mem_image_of_mem (fun t => ‖deriv FrozenPeakWeight.wc t‖) hu)
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) := hB (Set.mem_image_of_mem (fun t => ‖FrozenPeakWeight.wc t‖) hu)
  exact ⟨A,B,(norm_nonneg _).trans (ha 0 (by norm_num)),(norm_nonneg _).trans (hb 0 (by norm_num)),ha,hb⟩

end SignedArcs
