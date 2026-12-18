import Conjectures.TriangleLogSaving.SF9.Spectral

noncomputable section
open MeasureTheory
namespace SquareWindow

def cut (X H : ℝ) := ⌊Real.sqrt H * X^(4/100:ℝ)⌋₊
def cap (X : ℝ) := ⌊3*X⌋₊

lemma budget_ge {X H : ℝ} (hx : 0 < X) : 0 ≤ budget X H := by
  unfold budget
  positivity

lemma cap_hi {X : ℝ} (hx : 2 ≤ X) : (cap X:ℝ) ≤ 3*X := Nat.floor_le (by linarith)

lemma cap_lo {X : ℝ} (hx : 2 ≤ X) : 2*X ≤ (cap X:ℝ) := by
  unfold cap
  linarith [Nat.lt_floor_add_one (3*X)]

lemma cap_pos {X : ℝ} (hx : 2 ≤ X) : 1 ≤ cap X := by
  have h : (1:ℝ) ≤ cap X := by linarith [cap_lo hx]
  exact_mod_cast h

lemma cap_sq {X : ℝ} (hx : 2 ≤ X) : 3*X ≤ (cap X:ℝ)^2 := by
  nlinarith [cap_lo hx]

lemma cut_hi {X H : ℝ} (hx : 2 ≤ X) :
    (cut X H:ℝ) ≤ Real.sqrt H * X^(4/100:ℝ) := by
  have : 0 < X := by linarith
  exact Nat.floor_le (by positivity)

lemma cut_pos {X H : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) : 1 ≤ cut X H := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hh)
    (Real.one_le_rpow (by linarith) (by norm_num))

lemma cut_le_cap {X H : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X) :
    cut X H ≤ cap X := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (cut_hi hx).trans
  rw [Real.sqrt_eq_rpow]
  calc
    _ ≤ X^(1/2:ℝ) * X^(4/100:ℝ) := by gcongr
    _ = X^(1/2+4/100:ℝ) := (Real.rpow_add hx0 _ _).symm
    _ ≤ X := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    _ ≤ _ := by linarith [cap_lo hx]

lemma cap_log {X : ℝ} (hx : 2 ≤ X) :
    1 + Real.log (cap X) ≤ 8*X^(20/100:ℝ) := by
  have hx0 : 0 < X := by linarith
  have hcap := cap_pos hx
  have h₁ := Real.log_le_log (by positivity) (cap_hi hx)
  rw [Real.log_mul (by norm_num) hx0.ne'] at h₁
  have h₂ := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 20/100)
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h₄ := Real.one_le_rpow (by linarith : 1 ≤ X) (by norm_num : (0:ℝ) ≤ 20/100)
  linarith

lemma scale_diag {X H : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) :
    X^2 * (growth (X/H) / (X/H)^2) * ((X/H)/((cut X H:ℝ)+1)) ≤ X * Real.sqrt H := by
  have hx₀ : 0 < X := by linarith
  have hh₀ : 0 < H := by linarith
  have hc := Nat.lt_floor_add_one (Real.sqrt H * X^(4/100:ℝ))
  have hg : growth (X/H) ≤ X^(4/100:ℝ) := by
    unfold growth
    exact (Real.rpow_le_rpow (by positivity) (div_le_self hx₀.le hh) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hM : growth (X/H)*H ≤ Real.sqrt H*((cut X H:ℝ)+1) := by
    calc
      _ ≤ X^(4/100:ℝ)*H := by gcongr
      _ = Real.sqrt H * (Real.sqrt H * X^(4/100:ℝ)) := by
        rw [← mul_assoc,Real.mul_self_sqrt hh₀.le,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.le (Real.sqrt_nonneg _)
  apply le_trans (b := X * (growth (X/H)*H/((cut X H:ℝ)+1)))
  · exact le_of_eq (by field_simp)
  · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hM) hx₀.le

lemma scale_log {X H : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) :
    X^2 * (growth (X/H) / (X/H)^2) * (1 + Real.log (cap X)) ≤
      8 * (H^2 * X^(22/100:ℝ)) := by
  have hx₀ : 0 < X := by linarith
  have hh₀ : 0 < H := by linarith
  have hg : growth (X/H) ≤ growth X :=
    Real.rpow_le_rpow (by positivity) (div_le_self hx₀.le hh) (by norm_num)
  calc
    _ = H^2 * growth (X/H) * (1 + Real.log (cap X)) := by field_simp
    _ ≤ H^2 * growth X * (8*X^(20/100:ℝ)) := by
      have hlog := Real.log_natCast_nonneg (cap X)
      have hgr := growth_pos hx₀
      have hgr' := growth_pos (div_pos hx₀ hh₀)
      gcongr
      exact cap_log hx
    _ = _ := by
      unfold growth
      rw [show (22/100:ℝ) = 2/100+20/100 by norm_num, Real.rpow_add hx₀]
      ring

lemma scale_final {X H : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) :
    X^2 * scale (cut X H) (cap X) (X/H) ≤ 8 * budget X H := by
  have hx₀ : 0 < X := by linarith
  unfold scale mvScale budget
  rw [← mul_assoc,mul_add]
  linarith [scale_diag hx hh,scale_log hx hh, show 0 ≤ X * Real.sqrt H by positivity]

end SquareWindow
end
