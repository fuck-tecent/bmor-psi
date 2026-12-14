import Conjectures.Goldbach.Anon01Shift.Marked
import Conjectures.Goldbach.Anon06Mobius.Transfer

noncomputable section
open Finset Filter
namespace DeltaShift

def exponent (ε : ℝ) : ℝ := 8 / (3 * Real.pi) - 2 + ε

def goal (a : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ h : ℕ, 1 ≤ h → h ≤ X →
    |corr a X h| ≤ C * X * Real.log X ^ exponent ε

lemma log_atTop : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem delta_mean : ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, ∑ n ∈ Icc 1 X, DeltaMean.a n ^ 2 ≤ B * X := by
  obtain ⟨B,hB,H⟩ := DeltaMean.mean
  refine ⟨B,hB,fun X => ?_⟩
  rw [show Icc 1 X = Ioc 0 X by ext; simp; omega]
  exact H X

lemma sq_to_log {L W X B u : ℝ} (hl : 1 ≤ L) (hw : L^5 ≤ W) (hx : 0 ≤ X) (hb : 0 ≤ B)
    (hu : u ^ 2 ≤ 2 * X / W * (B * X * L)) :
    |u| ≤ (B+1) * X / L^2 := by
  have hl0 : 0 < L := by linarith
  have hw0 : 0 < W := (by positivity : 0 < L^5).trans_le hw
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  refine hu.trans ?_
  calc
    _ ≤ 2 * X / L^5 * (B * X * L) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hw)
        (by positivity)
    _ = 2 * B * (X / L^2)^2 := by field_simp
    _ ≤ (B+1)^2 * (X / L^2)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg _)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

end DeltaShift
end
