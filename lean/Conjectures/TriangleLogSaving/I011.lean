import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

open Real
open scoped BigOperators Classical

theorem Conjectures.TriangleLogSaving.I011 :
    ∀ (A Φ R : ℝ), 0 < A → 2 * A * Real.cos Φ + R = 0 →
      ∃! p : ℤ × ℝ,
        (-Real.pi / 2 < p.2 ∧ p.2 ≤ Real.pi / 2 ∧
          Φ = Real.pi / 2 + (p.1 : ℝ) * Real.pi + p.2) ∧
        Real.sin p.2 = (-1 : ℝ) ^ p.1 * R / (2 * A) ∧
        |p.2| ≤ Real.pi * |R| / (4 * A) := by
  intro A Φ R hA hcos
  let t : ℝ := (Φ - Real.pi / 2) / Real.pi
  let k : ℤ := Int.ceil (t - 1 / 2)
  let η : ℝ := Φ - Real.pi / 2 - (k : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hAne : A ≠ 0 := ne_of_gt hA
  have htk_lower : t - 1 / 2 ≤ (k : ℝ) := Int.le_ceil (t - 1 / 2)
  have htk_upper : (k : ℝ) < t + 1 / 2 := by
    have h := Int.ceil_lt_add_one (t - 1 / 2)
    linarith
  have hη_eq : η = Real.pi * (t - (k : ℝ)) := by
    dsimp [η, t]
    field_simp [hpi.ne']
  have hη_lower : -Real.pi / 2 < η := by
    rw [hη_eq]
    nlinarith [hpi]
  have hη_upper : η ≤ Real.pi / 2 := by
    rw [hη_eq]
    nlinarith [hpi]
  have hΦ : Φ = Real.pi / 2 + (k : ℝ) * Real.pi + η := by
    dsimp [η]
    ring
  have hcosΦ : Real.cos Φ = -R / (2 * A) := by
    have h2A : (2:ℝ) * A ≠ 0 := by positivity
    field_simp [h2A]
    linarith [hcos]
  have hsinphase : Real.sin (Φ - Real.pi / 2) = R / (2 * A) := by
    rw [Real.sin_sub_pi_div_two, hcosΦ]
    field_simp [hAne]
  have hphase_eq : Φ - Real.pi / 2 = η + (k : ℝ) * Real.pi := by
    rw [hΦ]
    ring
  have hsign : Real.sin (Φ - Real.pi / 2) = (-1 : ℝ) ^ k * Real.sin η := by
    rw [hphase_eq]
    exact Real.sin_add_int_mul_pi η k
  have hσ2 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have heven : Even (k + k) := ⟨k, by ring⟩
    simpa using Even.neg_one_zpow (α := ℝ) heven
  have hsinη : Real.sin η = (-1 : ℝ) ^ k * R / (2 * A) := by
    calc Real.sin η = ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) * Real.sin η := by
          rw [hσ2, one_mul]
      _ = (-1 : ℝ) ^ k * (Real.sin (Φ - Real.pi / 2)) := by
          rw [hsign]
          ring
      _ = (-1 : ℝ) ^ k * (R / (2 * A)) := by rw [hsinphase]
      _ = (-1 : ℝ) ^ k * R / (2 * A) := by ring
  have hrange : |η| ≤ Real.pi / 2 := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsin_abs : |Real.sin η| = |R| / (2 * A) := by
    rw [hsinη, abs_div, abs_mul, abs_neg_one_zpow]
    have h2A : |2 * A| = 2 * A := abs_of_pos (by positivity)
    rw [h2A]
    ring
  have hbound : |η| ≤ Real.pi * |R| / (4 * A) := by
    have hj := Real.mul_abs_le_abs_sin hrange
    rw [hsin_abs] at hj
    have h2 : |η| ≤ (Real.pi / 2) * (|R| / (2 * A)) := by
      have hm := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ Real.pi / 2)
      have hl : (Real.pi / 2) * (2 / Real.pi * |η|) = |η| := by
        field_simp [hpi.ne']
      rwa [hl] at hm
    have heq : (Real.pi / 2) * (|R| / (2 * A)) = Real.pi * |R| / (4 * A) := by
      field_simp [hAne]
      ring
    linarith
  refine ⟨(k, η), ?_, ?_⟩
  · exact ⟨⟨hη_lower, hη_upper, hΦ⟩, hsinη, hbound⟩
  · intro p hp
    rcases p with ⟨kp, ηp⟩
    rcases hp with ⟨⟨hlo, hhi, hΦp⟩, hsinp, hbndp⟩
    have hdiff : |ηp - η| < Real.pi := by
      rw [abs_lt]
      constructor <;> linarith
    have hEq : ηp - η = ((k - kp : ℤ) : ℝ) * Real.pi := by
      have h : Real.pi / 2 + (kp : ℝ) * Real.pi + ηp =
          Real.pi / 2 + (k : ℝ) * Real.pi + η := by
        rw [← hΦp, hΦ]
      have h' : (kp : ℝ) * Real.pi + ηp = (k : ℝ) * Real.pi + η := by linarith [h]
      have hcast : ((k - kp : ℤ) : ℝ) * Real.pi =
          (k : ℝ) * Real.pi - (kp : ℝ) * Real.pi := by push_cast; ring
      rw [hcast]
      linarith [h']
    have habs : |((k - kp : ℤ) : ℝ)| * Real.pi = |ηp - η| := by
      rw [← abs_of_pos hpi, ← abs_mul, hEq]
    have hprod : |((k - kp : ℤ) : ℝ)| < 1 := by
      nlinarith [hpi, habs, hdiff]
    have hIntAbs : |(k - kp : ℤ)| < 1 := by
      have h := hprod
      rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h
    have hk : k - kp = 0 := Int.abs_lt_one_iff.mp hIntAbs
    have hk' : kp = k := by omega
    subst kp
    have hηp : ηp = η := by
      have h := hEq
      simp at h
      linarith
    subst ηp
    rfl
