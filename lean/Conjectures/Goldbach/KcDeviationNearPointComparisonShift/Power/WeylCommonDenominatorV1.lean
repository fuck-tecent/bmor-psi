import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylRationalReconstructionV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylFinitePigeonholeV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylIntegerLabelsV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

theorem reconstruct_common_denominator (d N : ℕ) (θ Q L : ℝ)
    (H : Finset ℕ) (aH : ℕ → ℤ) (hd : 2 ≤ d) (hQ : 1 ≤ Q) (hL : 0 < L)
    (hN : 14 * L * Q ≤ (N : ℝ)) (hH : H ⊆ Icc 1 N)
    (hcard : (N : ℝ) / L ≤ (H.card : ℝ))
    (happrox : ∀ h ∈ H, |rationalError θ (h : ℤ) (aH h)| ≤
      Q / (N : ℝ) ^ (d - 1)) :
    ∃ s : ℕ, ∃ a : ℤ, 1 ≤ s ∧ (s : ℝ) ≤ 2 * L ∧
      |rationalError θ (s : ℤ) a| ≤
        28 * (s : ℝ) * L * Q ^ 2 / (N : ℝ) ^ d := by
  have hQ0 : 0 < Q := by linarith
  have hLQ : L ≤ L * Q := le_mul_of_one_le_right hL.le hQ
  have hNr : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hNnat : 0 < N := Nat.cast_pos.mp hNr
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNL : 4 ≤ (N : ℝ) / L := by
    apply (le_div_iff₀ hL).mpr
    nlinarith [hN, hLQ]
  obtain ⟨u, hu, v, hv, huv, huvL⟩ := close_pair_of_card H N L hL hNL hH hcard
  let s : ℕ := v - u
  let a : ℤ := aH v - aH u
  let δ : ℝ := Q / (N : ℝ) ^ (d - 1)
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hsR : (s : ℝ) = (v : ℝ) - (u : ℝ) := by
    dsimp only [s]
    rw [Nat.cast_sub huv.le]
  have hsL : (s : ℝ) ≤ 2 * L := hsR.trans_le huvL
  have he : |rationalError θ (s : ℤ) a| ≤ 2 * δ := by
    have hx := error_difference θ δ (u : ℤ) (v : ℤ) (aH u) (aH v)
      (happrox u hu) (happrox v hv)
    simpa only [rationalError, s, a, Int.cast_sub, Int.cast_natCast,
      Nat.cast_sub huv.le] using hx
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hpow : (N : ℝ) ≤ (N : ℝ) ^ (d - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hNr1 (by omega : 1 ≤ d - 1)
  have hδN : (N : ℝ) * δ ≤ Q := by
    have hx : δ ≤ Q / (N : ℝ) :=
      div_le_div_of_nonneg_left hQ0.le hNr hpow
    have hx' := (le_div_iff₀ hNr).mp hx
    nlinarith
  have h2LN : 2 * L ≤ (N : ℝ) := by nlinarith [hN, hLQ]
  let z : ℕ → ℤ := fun h => rationalLabel (s : ℤ) a (h : ℤ) (aH h)
  have hz : ∀ h ∈ H, |(z h : ℝ)| ≤ 3 * Q := by
    intro h hh
    have hhN : (h : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp (hH hh)).2
    have hhabs : |((h : ℤ) : ℝ)| ≤ (N : ℝ) := by
      simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg h)] using hhN
    have hsabs : |((s : ℤ) : ℝ)| ≤ 2 * L := by
      simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s)] using hsL
    have hx := label_bound θ (N : ℝ) (2 * L) (2 * δ) δ
      (s : ℤ) a (h : ℤ) (aH h) hNr.le (by positivity) hhabs hsabs he (happrox h hh)
    change |(z h : ℝ)| ≤ (N : ℝ) * (2 * δ) + (2 * L) * δ at hx
    have hy : (2 * L) * δ ≤ Q :=
      (mul_le_mul_of_nonneg_right h2LN hδ0).trans hδN
    nlinarith [hx, hδN, hy]
  obtain ⟨z₀, hzc⟩ := exists_bounded_int_fiber H z Q hQ hz
  let G := H.filter (fun h => z h = z₀)
  let R : ℝ := (N : ℝ) / (7 * L * Q)
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    apply (le_div_iff₀ (by positivity : 0 < 7 * L * Q)).mpr
    nlinarith [hN]
  have hRc : R ≤ (G.card : ℝ) := by
    calc
      R = ((N : ℝ) / L) / (7 * Q) := by
        dsimp only [R]
        field_simp [ne_of_gt hL, ne_of_gt hQ0] <;> ring
      _ ≤ (H.card : ℝ) / (7 * Q) :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ _ := hzc
  obtain ⟨x, hx, y, hy, hxy, hgap⟩ := far_pair_of_card G R hR2 hRc
  have hxH : x ∈ H := (Finset.mem_filter.mp hx).1
  have hyH : y ∈ H := (Finset.mem_filter.mp hy).1
  have hlabel : rationalLabel (s : ℤ) a (x : ℤ) (aH x) =
      rationalLabel (s : ℤ) a (y : ℤ) (aH y) := by
    change z x = z y
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hgapI : R / 2 ≤ (((y : ℤ) - (x : ℤ) : ℤ) : ℝ) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hgap
  have hsmall := same_label_far_pair θ δ (R / 2) (s : ℤ) a (x : ℤ) (y : ℤ)
    (aH x) (aH y) (by linarith) hgapI (happrox x hxH) (happrox y hyH) hlabel
  have hpow' : (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * (N : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  have hfinal : 2 * |((s : ℤ) : ℝ)| * δ / (R / 2) =
      28 * (s : ℝ) * L * Q ^ 2 / (N : ℝ) ^ d := by
    simp only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s)]
    dsimp only [δ, R]
    rw [hpow']
    field_simp [ne_of_gt hNr, ne_of_gt hL, ne_of_gt hQ0] <;> ring
  exact ⟨s, a, hs1, hsL, hsmall.trans_eq hfinal⟩

end KcNpcShift
