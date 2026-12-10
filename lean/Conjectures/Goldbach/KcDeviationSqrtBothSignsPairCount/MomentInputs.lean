import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.FinalAlg

/-!
The moment input of the final assembly, for `d = 2` (fourth moment of squares) and for `d ≥ 3`
(the loss-free high moment), in the form used by the dual bound.
-/

open Real Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- The shifted primes of the frozen statement. -/
def primeSet (Y : ℝ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) ⌊(2 * Y)⌋₊).filter (fun (r : ℕ) => r.Prime ∧ Y < (r : ℝ))

theorem momJ_d2 (ca : ℝ) (M : ℕ) (Y L W : ℝ) (B : Finset ℕ) (plus : Bool) (hY1 : 1 ≤ Y)
    (hB : B ⊆ primeSet Y) (hBM : ∀ r ∈ B, 2 * r ^ 2 ≤ M) (hL : 1 ≤ L)
    (hlog : 1 + Real.log (2 * Y) ≤ L) (hW : W = 128 * Y ^ 2) :
    (ca * W / L ^ 6) ^ 2 / (Y / L ^ 3) ^ (4 - 2) *
        (∫ x in (0 : ℝ)..1, ‖Kdual M 2 B plus x‖ ^ 4) ≤
      (4608 * ca ^ 2) * W * Y ^ 2 / L ^ 5 := by
  have hY0 : 0 < Y := by linarith
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNle : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hBsub : B ⊆ Finset.Icc 1 N := fun r hr => (Finset.mem_filter.mp (hB hr)).1
  -- the fourth moment
  have hmom : (∫ x in (0 : ℝ)..1, ‖Kdual M 2 B plus x‖ ^ 4) ≤ 9 * (N : ℝ) ^ 2 * (1 + Real.log N) := by
    have h := FM.fourth_moment_squares B N hN1 hBsub (if plus then -1 else 1)
      (by cases plus <;> simp)
    refine le_trans (le_of_eq ?_) h
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [norm_Kdual_eq M 2 B plus hBM α]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase FM.e
    congr 3
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    · simp only [↓reduceIte]
      push_cast
      ring
  have hmom2 : (∫ x in (0 : ℝ)..1, ‖Kdual M 2 B plus x‖ ^ 4) ≤ 36 * Y ^ 2 * L := by
    have hlogN : Real.log N ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) hNle
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1r
    have hN2 : (N : ℝ) ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hNle 2
    calc (∫ x in (0 : ℝ)..1, ‖Kdual M 2 B plus x‖ ^ 4) ≤ 9 * (N : ℝ) ^ 2 * (1 + Real.log N) := hmom
      _ ≤ 9 * (2 * Y) ^ 2 * L := by
          have h1 : 1 + Real.log N ≤ L := by linarith
          have h2 : 0 ≤ 9 * (N : ℝ) ^ 2 := by positivity
          calc 9 * (N : ℝ) ^ 2 * (1 + Real.log N) ≤ 9 * (N : ℝ) ^ 2 * L :=
                mul_le_mul_of_nonneg_left h1 h2
            _ ≤ 9 * (2 * Y) ^ 2 * L := by gcongr
      _ = 36 * Y ^ 2 * L := by ring
  have hpre : 0 ≤ (ca * W / L ^ 6) ^ 2 / (Y / L ^ 3) ^ (4 - 2) := by positivity
  calc (ca * W / L ^ 6) ^ 2 / (Y / L ^ 3) ^ (4 - 2) *
        (∫ x in (0 : ℝ)..1, ‖Kdual M 2 B plus x‖ ^ 4)
      ≤ (ca * W / L ^ 6) ^ 2 / (Y / L ^ 3) ^ (4 - 2) * (36 * Y ^ 2 * L) :=
        mul_le_mul_of_nonneg_left hmom2 hpre
    _ ≤ (4608 * ca ^ 2) * W * Y ^ 2 / L ^ 5 :=
        alg_d2 hY0 hL rfl rfl hW rfl

theorem momJ_d3 (d : ℕ) (hd : 3 ≤ d) : ∃ Cp Yp : ℝ, 0 ≤ Cp ∧ 1 ≤ Yp ∧
    ∀ (ca : ℝ) (M : ℕ) (Y L W : ℝ) (B : Finset ℕ) (plus : Bool), Yp ≤ Y →
    B ⊆ primeSet Y → (∀ r ∈ B, 2 * r ^ d ≤ M) → 1 ≤ L → W = 2 ^ (d + 5) * Y ^ d →
    (ca * W / L ^ (3 * 2 ^ d + 3)) ^ 2 / (Y / L ^ 3) ^ (2 * 2 ^ d + 2 - 2) *
        (∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ (2 * 2 ^ d + 2)) ≤
      (ca ^ 2 * Cp * 2 ^ (d + 5)) * W * Y ^ 2 / L ^ 5 := by
  obtain ⟨Cp, Yp, hCp, hYp, H⟩ := PM.power_moment d hd
  refine ⟨Cp, Yp, hCp.le, by linarith, ?_⟩
  intro ca M Y L W B plus hY hB hBM hL hW
  have hY0 : 0 < Y := by linarith
  have hdn : d ≤ 2 * 2 ^ d + 2 := by
    have := PM.lt_two_pow' d
    omega
  have hm : 2 * 2 ^ d + 2 = 2 * (2 ^ d + 1) := by ring
  have hJeq : (∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ (2 * 2 ^ d + 2)) =
      (solCount B d (2 ^ d + 1) : ℝ) := by
    rw [hm]
    exact moment_Kdual M d B plus hBM (2 ^ d + 1)
  have hBI : B ⊆ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro r hr
    have h1 := Finset.mem_filter.mp (hB hr)
    have hrI := Finset.mem_Icc.mp h1.1
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hY0.le).mpr h1.2.2, hrI.2⟩
  have hcount : (solCount B d (2 ^ d + 1) : ℝ) ≤ Cp * Y ^ (2 * 2 ^ d + 2 - d) := by
    have h1 : solCount B d (2 ^ d + 1) ≤ solCount (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) d (2 ^ d + 1) :=
      solCount_mono hBI d _
    have h2 := H Y hY
    rw [← hm] at h2
    calc (solCount B d (2 ^ d + 1) : ℝ)
        ≤ (solCount (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) d (2 ^ d + 1) : ℝ) := by exact_mod_cast h1
      _ ≤ Cp * Y ^ (2 * 2 ^ d + 2 - d) := h2
  rw [hJeq]
  have hpre : 0 ≤ (ca * W / L ^ (3 * 2 ^ d + 3)) ^ 2 / (Y / L ^ 3) ^ (2 * 2 ^ d + 2 - 2) := by
    have hL0 : 0 < L := by linarith
    positivity
  calc (ca * W / L ^ (3 * 2 ^ d + 3)) ^ 2 / (Y / L ^ 3) ^ (2 * 2 ^ d + 2 - 2) *
        (solCount B d (2 ^ d + 1) : ℝ)
      ≤ (ca * W / L ^ (3 * 2 ^ d + 3)) ^ 2 / (Y / L ^ 3) ^ (2 * 2 ^ d + 2 - 2) *
          (Cp * Y ^ (2 * 2 ^ d + 2 - d)) := mul_le_mul_of_nonneg_left hcount hpre
    _ ≤ (ca ^ 2 * Cp * 2 ^ (d + 5)) * W * Y ^ 2 / L ^ 5 :=
        alg_d3 (n := 2 ^ d) hY0 hL rfl rfl hW hdn rfl hCp.le

end KcSqrtPair
