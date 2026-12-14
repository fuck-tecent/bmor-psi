import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.PacketPower
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- DSPacketAmplitude -/
section SourceDSPacketAmplitude

namespace WangDS.DoubleSieve5TypeI2Shell

open DS5Plan Function
open scoped ContDiff

noncomputable section

/-- Interface to the double Poisson truncation, with a nonnegative sequence
of derivative constants uniform over box parameters, offsets and n. -/
theorem smoothedAmplitude_packet (K r : ℝ) (hK : 1 ≤ K) (hr : 0 < r) :
    ∃ Derv : ℕ → ℝ, (∀ j, 0 ≤ Derv j) ∧
      ∀ (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (β : ℝ),
      3 ≤ X → FixedBox X b K → RetainedSides X b r → x X * |β| ≤ 2 * x X ^ r →
      let W := smoothedAmplitude X b E (x X ^ (-10 * r)) β
      (∀ n, ContDiff ℝ ∞ (uncurry (W n))) ∧
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) ∧
      (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤
        Derv j * x X ^ (11 * r * j) * L X ^ 2) := by
  obtain ⟨D,hD⟩ := smoothedAmplitude_derivatives K r hK hr
  refine ⟨fun j => max 0 (D j), fun _ => le_max_left _ _, ?_⟩
  intro X b E β hX hb hs hβ W
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  refine ⟨smoothedAmplitude_contDiff X b E _ β, ?_, ?_⟩
  · exact smoothedAmplitude_support (by positivity) (zero_lt_one.trans_le hb.2.1)
      (zero_lt_one.trans_le hb.2.2.1)
  · intro n j p
    exact (hD X b E β hX hb hs hβ n j p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity)) (sq_nonneg _))

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceDSPacketAmplitude

/- LogInterval -/
section SourceLogInterval

namespace WangWide
open Finset
noncomputable section

private lemma log_step (j : ℕ) :
    Real.log j ≤ Real.log (↑(j+1 : ℕ) : ℝ) := by
  by_cases hj : j = 0
  · simp [hj]
  · apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_succ j

private lemma log_nat_mono : Monotone (fun j : ℕ => Real.log j) :=
  monotone_nat_of_le_succ log_step

theorem logarithmic_interval (f : ℕ → ℂ) (m n : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (hb : ∀ k, k ≤ n → ‖∑ j ∈ Ioc m k, f j‖ ≤ G) :
    ‖∑ j ∈ Ioc m n, (Real.log j : ℂ) * f j‖ ≤ 2 * Real.log n * G := by
  have hmain : ∀ k : ℕ, k ≤ n →
      ‖(↑(Real.log k) : ℂ) * (∑ j ∈ Ioc m k, f j) -
        ∑ j ∈ Ioc m k, (Real.log j : ℂ) * f j‖ ≤ Real.log k * G := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      by_cases hkm : k < m
      · rw [Ioc_eq_empty_of_le (by omega : k+1 ≤ m)]
        simpa using mul_nonneg (Real.log_natCast_nonneg (k+1)) hG
      have hprev := ih (by omega)
      have hdiff : 0 ≤ Real.log (↑(k+1 : ℕ) : ℝ) - Real.log k :=
        sub_nonneg.mpr (log_step k)
      rw [sum_Ioc_succ_top (le_of_not_gt hkm), sum_Ioc_succ_top (le_of_not_gt hkm)]
      let s := ∑ j ∈ Ioc m k, f j
      let w := ∑ j ∈ Ioc m k, (Real.log j : ℂ) * f j
      let a := Real.log k
      let b := Real.log (↑(k+1 : ℕ) : ℝ)
      have haux : ‖(↑(b-a) : ℂ) * s‖ ≤ (b-a) * G := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hb k (by omega)) hdiff
      have he : (b : ℂ) * (s + f (k+1)) - (w + (b : ℂ) * f (k+1)) =
          ((a : ℂ) * s - w) + (↑(b-a) : ℂ) * s := by push_cast; ring
      change ‖(b : ℂ) * (s + f (k+1)) - (w + (b : ℂ) * f (k+1))‖ ≤ b * G
      rw [he]
      apply (norm_add_le _ _).trans
      exact (add_le_add hprev haux).trans_eq (by change a * G + (b-a)*G = b*G; ring)
  have hn := Real.log_natCast_nonneg n
  let s := ∑ j ∈ Ioc m n, f j
  let w := ∑ j ∈ Ioc m n, (Real.log j : ℂ) * f j
  let z := (↑(Real.log n) : ℂ) * s
  have hz : ‖z‖ ≤ Real.log n * G := by
    unfold z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hb n le_rfl) hn
  calc
    ‖w‖ = ‖z - (z - w)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
    _ ≤ Real.log n * G + Real.log n * G := add_le_add hz (hmain n le_rfl)
    _ = _ := by ring

theorem weighted_interval (f : ℕ → ℂ) (m n D : ℕ) (flag : Bool) {G : ℝ}
    (hG : 0 ≤ G) (hn : n ≤ D)
    (hb : ∀ k, k ≤ n → ‖∑ j ∈ Ioc m k, f j‖ ≤ G) :
    ‖∑ j ∈ Ioc m n, (if flag then (Real.log j : ℂ) else (1 : ℂ)) * f j‖ ≤
      2 * (1 + Real.log D) * G := by
  cases flag with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (hb n le_rfl).trans (le_mul_of_one_le_left hG (by linarith [Real.log_natCast_nonneg D]))
  | true =>
    simp only [↓reduceIte]
    refine (logarithmic_interval f m n hG hb).trans (mul_le_mul_of_nonneg_right ?_ hG)
    have h : Real.log n ≤ Real.log D := log_nat_mono hn
    linarith

end
end WangWide

end SourceLogInterval
