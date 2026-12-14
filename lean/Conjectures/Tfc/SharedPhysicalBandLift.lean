import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.SharedPhysicalBandLift : (by
    classical
    exact ∀ (v y : ℝ), 0 ≤ v → v ≤ 1 →
      let G := fun a : ℝ => a + v^4*a^5
      let z := v*G y
      let b := if v = 1 then (3 : ℝ) else min 3 ((12/25)*v/(1-v))
      let c := max (-b) (min b z)
      let w := Function.invFun (fun s : ℝ => s+s^5) c
      |z| ≤ 3 → |(1-v)*G y| ≤ 12/25 →
      c = z ∧ Function.invFun G (G y) = y ∧ w = v*y ∧
        (if v = 0 then 0 else 5/v^2*(w^3+3*w^2/(1+5*w^4)*(z-c))) = 5*v*y^3) := by
  classical
  intro v y hv hv₁ G z b c w hz hband
  have hzband : |z| ≤ b := by
    dsimp only [b]
    split_ifs with h
    · exact hz
    · refine le_min hz ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hv₁ h))).2 ?_)
      have heq : |z| * (1 - v) = v * |(1 - v) * G y| := by
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hv₁)]
        ring
      rw [heq, mul_comm (12 / 25 : ℝ) v]
      exact mul_le_mul_of_nonneg_left hband hv
  have hc : c = z := by
    dsimp only [c]
    rw [min_eq_right (abs_le.mp hzband).2, max_eq_right (abs_le.mp hzband).1]
  have hp : StrictMono (fun s : ℝ => s ^ 5) :=
    (show Odd (5 : ℕ) from ⟨2, by decide⟩).strictMono_pow
  have hG : StrictMono G := by
    intro s t hst
    exact add_lt_add_of_lt_of_le hst (mul_le_mul_of_nonneg_left (hp.monotone hst.le) (pow_nonneg hv 4))
  let f : ℝ → ℝ := fun s => s + s ^ 5
  have hf : StrictMono f := fun _ _ hst => add_lt_add hst (hp hst)
  have hfy : f (v * y) = z := by dsimp only [f, z, G]; ring
  have hw : w = v * y := by
    change Function.invFun f c = v * y
    rw [hc, ← hfy]
    exact Function.leftInverse_invFun hf.injective _
  refine ⟨hc, Function.leftInverse_invFun hG.injective _, hw, ?_⟩
  rw [hw, hc, sub_self, mul_zero, add_zero]
  split_ifs with h
  · simp [h]
  · field_simp
