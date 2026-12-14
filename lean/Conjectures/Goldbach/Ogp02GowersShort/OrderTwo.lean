import Conjectures.Goldbach.Ogp02GowersShort.Major
import Conjectures.Goldbach.Ogp02GowersShort.Fourier
import Conjectures.Goldbach.Ogp02GowersShort.Transport

noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

theorem linear_inverse {X : ℕ} {f : ℕ → ℂ} (hx : 16 ≤ X) (hf : B f) {η : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (α : ℝ) (hlarge : η^2 * X / 16 ≤ ‖Arc.linearSum X f α‖) :
    Real.log (Real.log X) ≤ 100000000 * height η ∨
      LargeAP X f (Real.exp (100000000 * height η)) := by
  let Z := 1000000 / η^2
  let R := Z^2
  have hx' : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hz0 : 0 < Z := by unfold Z; positivity
  have hz : 1000000 ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hη.le h1 2]
  have hr : 10000 ≤ R := by unfold R; nlinarith
  have hr0 : 0 < R := by linarith
  have he : η^2 * Z = 1000000 := by unfold Z; field_simp
  have hzlog : Real.log Z ≤ 1000000 - 2 * Real.log η := by
    unfold Z
    rw [Real.log_div (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]
  have hrlog : Real.log R ≤ 2000000 - 4 * Real.log η := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith
  have heta := Real.log_nonpos hη.le h1
  rcases le_or_gt (Real.log X) (2 * R) with hl | hl
  · left
    have h := Real.log_le_log (by linarith [log_one hx'] : 0 < Real.log X) hl
    rw [Real.log_mul (by norm_num) hr0.ne'] at h
    unfold height
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log R ≤ 2 * Z := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hz0]
  have hid : η^2 * R = 1000000 * Z := by
    calc
      _ = η^2 * Z * Z := by unfold R; ring
      _ = _ := by rw [he]
  have hsave : 10000 * X * (Real.log R / R) < η^2 * X / 16 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 10000 * Real.log R * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hbig : 17 * X / R < ‖Arc.linearSum X f α‖ := by
    apply lt_of_lt_of_le _ hlarge
    rw [div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 17 * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hmajor : ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ R^5 ∧ ∃ a : ℤ,
      |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R) := by
    by_contra hn
    push Not at hn
    exact hsave.not_ge (hlarge.trans (Arc.phase_minor X f hf α R hr hx hl.le hn))
  obtain ⟨q,hq,hqR,a,ha⟩ := hmajor
  right
  refine (Arc.major_at_scale hx hr hbig hq hqR a ha).mono (by positivity) ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  unfold height
  norm_num
  linarith

theorem detect_two : Detection 2 1 := by
  refine ⟨100000000, by norm_num, ?_⟩
  intro X f hx hf _ η hp hη
  have hx1 : 1 ≤ X := by omega
  have : NeZero (5*X) := ⟨by omega⟩
  obtain ⟨α,ha⟩ := fourier_extract hx1 hf hp hη (transfer le_rfl hx1 (by omega) f)
  rw [Real.rpow_one]
  exact linear_inverse hx hf hp (hη.trans (U_le_one hx1 hf)) α ha

theorem order_two : Bound 2 1 := detect_two.bound le_rfl

end OGPWindow
