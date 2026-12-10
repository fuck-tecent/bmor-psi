import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.CorrelationL1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.GWindowGridWeak
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylDifferenceV1

noncomputable section
open Finset KcNpc
open scoped Classical ComplexConjugate

namespace KcNpcShift

def initialSignal (z : ℝ) (b n : ℕ) : ℝ :=
  if n ∈ Icc 1 b then Fw z n else 0

theorem initialSignal_dft (z : ℝ) (b J : ℕ) (hbJ : b < J) (j : ℕ) :
    dft J (initialSignal z b) j = fhat z 1 b ((j : ℝ) / (J : ℝ)) :=
  moment_dft_u z 1 b J (initialSignal z b) hbJ (fun _ => rfl) j

theorem fhat_real_conjugation (z α : ℝ) (a b : ℕ) :
    fhat z a b (-α) = conj (fhat z a b α) := by
  unfold fhat
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [map_mul]
  simp only [Complex.conj_ofReal]
  apply congrArg (fun w : ℂ => (Fw z n : ℂ) * w)
  simpa only [zero_sub, eK_zero, one_mul, mul_neg] using eK_sub 0 ((n : ℝ) * α)

theorem norm_fhat_neg (z α : ℝ) (a b : ℕ) :
    ‖fhat z a b (-α)‖ = ‖fhat z a b α‖ := by
  rw [fhat_real_conjugation, Complex.norm_conj]

theorem devM_initial_correlation (z : ℝ) (M L J b s : ℕ)
    (hb : b ≤ L) (hs : s ≤ L) (hLJ : 2 * L < J) :
    devM z 1 b (M - s) =
      cyclicCorrelation J (initialSignal z b) (shiftGMinus M L) s := by
  have hsub : Icc 1 b ⊆ range J := by
    intro n hn
    have hn' := (mem_Icc.mp hn).2
    exact mem_range.mpr (by omega)
  unfold devM cyclicCorrelation
  symm
  calc
    _ = ∑ n ∈ Icc 1 b, initialSignal z b n * shiftGMinus M L ((s + n) % J) := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hnot
      simp [initialSignal, hnot]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := (mem_Icc.mp hn).2
      have hsm : s + n ≤ 2 * L := by omega
      have hsmJ : s + n < J := by omega
      simp only [initialSignal, if_pos hn, Nat.mod_eq_of_lt hsmJ,
        shiftGMinus, if_pos hsm, Nat.sub_sub]

theorem devP_initial_correlation (z : ℝ) (M L J b s : ℕ)
    (hb : b ≤ L) (hs : s ≤ L) (hLJ : 2 * L < J) :
    devP z 1 b (M + s) =
      cyclicCorrelation J (initialSignal z b) (shiftGPlus M L) s := by
  have hsub : Icc 1 b ⊆ range J := by
    intro n hn
    have hn' := (mem_Icc.mp hn).2
    exact mem_range.mpr (by omega)
  unfold devP cyclicCorrelation
  symm
  calc
    _ = ∑ n ∈ Icc 1 b, initialSignal z b n * shiftGPlus M L ((s + n) % J) := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hnot
      simp [initialSignal, hnot]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := (mem_Icc.mp hn).2
      have hsm : s + n ≤ 2 * L := by omega
      have hsmJ : s + n < J := by omega
      simp only [initialSignal, if_pos hn, Nat.mod_eq_of_lt hsmJ,
        shiftGPlus, if_pos hsm, Nat.add_assoc]

end KcNpcShift
