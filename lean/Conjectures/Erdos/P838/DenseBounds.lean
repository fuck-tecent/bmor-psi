import Conjectures.Erdos.P838.DensePowers
import Conjectures.Erdos.P838.PosetScaleData

noncomputable section
open Filter
open scoped Classical Topology
namespace Erdos838.Tree.ScaleChoice
open Poset.DenseTest

variable {B κ : ℝ} {H : ℕ}

lemma shift (hB : 200 ≤ B) (hH : 2 ≤ H) (hl : 11*(H:ℝ)^2 ≤ B) :
    shiftError H (ratio B) ≤ (eps B)^2 / 2 * (prob B / 4) := by
  have h1 : 1 ≤ B := by linarith
  have hr : 0 < (ratio B : ℝ) := by
    have := large_ratio (show 4 ≤ B by linarith)
    exact_mod_cast (by omega : 0 < ratio B)
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl' : 1 + Real.log H ≤ B := by
    nlinarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hh)]
  let x := 11 * (H:ℝ)^2 / ratio B
  have hx : x ≤ 1 / B^78 := by
    apply (div_le_div_of_nonneg_right hl hr.le).trans
    rw [div_le_div_iff₀ hr (by positivity),one_mul]
    rw [show B * B^78 = B^79 by ring]
    exact (pow_le_pow_right₀ h1 (by decide : 79 ≤ (80:ℕ))).trans (Nat.le_ceil _)
  have hs : Real.sqrt x ≤ 1 / B^39 := by
    apply (Real.sqrt_le_sqrt hx).trans_eq
    rw [show (1:ℝ)/B^78 = (1/B^39)^2 by ring,Real.sqrt_sq (by positivity)]
  have h2 : x * (1 + Real.log H) ≤ 1/B^39 := by
    have hx' : 0 ≤ x := by unfold x; positivity
    refine (mul_le_mul_of_nonneg_left hl' hx').trans
      ((mul_le_mul_of_nonneg_right hx (show 0 ≤ B by positivity)).trans ?_)
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [show B * B^39 = B^40 by ring]
    exact pow_le_pow_right₀ h1 (by decide)
  have h3 : (3:ℝ)/B^39 ≤ (eps B)^2 / 2 * (prob B / 4) := by
    rw [eps,prob]
    have hB3 : 24 ≤ B^3 := by
      nlinarith only [hB,pow_le_pow_right₀ h1 (by decide : 1 ≤ (3:ℕ))]
    field_simp
    linarith
  change 2 * Real.sqrt x + x * (1 + Real.log H) ≤ _
  apply le_trans _ h3
  rw [show (3:ℝ)/B^39 = 3*(1/B^39) by ring]
  linarith only [hs,h2]

lemma tol (hB : 200 ≤ B) (hH : 2 ≤ H) (hl : (H : ℝ) ≤ B)
    (hk : 500*(H:ℝ) ≤ κ*B) :
    correctionFactor H (eps B) *
      (2 + Real.log (H : ℝ) - Real.log (correctionFactor H (eps B) * (prob B / 4))) ≤ κ := by
  have h1 : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hh' : (0:ℝ) < H := zero_lt_one.trans_le hh
  have h0 : 1 ≤ (3:ℝ)*H := by linarith
  have he : correctionFactor H (eps B) * (prob B / 4) = 3*H / B^34 := by
    rw [correctionFactor,eps,prob]
    ring
  have hlog : 2 + Real.log (H : ℝ) - Real.log (correctionFactor H (eps B) * (prob B / 4))
      ≤ 36*B := by
    rw [he,Real.log_div (by positivity) (by positivity),Real.log_pow]
    norm_num
    linarith only [hl,h1,Real.log_le_sub_one_of_pos hp, Real.log_le_sub_one_of_pos hh',
      Real.log_nonneg h0]
  rw [correctionFactor,eps]
  refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 12 * H * (1/B^2))).trans ?_
  field_simp
  linarith

lemma small (hB : 200 ≤ B) (hH : 2 ≤ H) (hl : 12*(H : ℝ)^2 ≤ B) :
    correctionFactor H (eps B) * Real.log (H:ℝ) ≤ 1 := by
  have hh : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hh' := Real.log_le_sub_one_of_pos hh
  rw [correctionFactor,eps]
  refine (mul_le_mul_of_nonneg_left (show Real.log H ≤ (H:ℝ) by linarith)
    (by positivity : 0 ≤ 12*H*(1/B^2))).trans ?_
  field_simp
  nlinarith

lemma arithmetic (hB : 200 ≤ B) (hH : 2 ≤ H) (hl : 12*(H : ℝ)^2 ≤ B)
    (hk : 500*(H:ℝ) ≤ κ*B) :
    DenseArithmetic H (ratio B) (count B) (prob B) κ (eps B) := by
  have hr := large_ratio (show 4 ≤ B by linarith)
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl' : (H:ℝ) ≤ B := by nlinarith
  refine ⟨hr,by unfold prob; positivity,by unfold eps; positivity,?_,
    bins (by linarith) (gridScale_ge H (by omega) _),shift hB hH (by nlinarith),
    growth hB hH hl',small hB hH hl,tol hB hH hl' hk⟩
  rw [eps]
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))

lemma power_limit (H : ℕ) (hH : 2 ≤ H) (κ : ℝ) (hk : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, ∃ R J : ℕ, ∃ e : ℝ, 2 ≤ gridScale H R J ∧
      (gridScale H R J : ℝ) ≤ L ^ (1/16 : ℝ) ∧
      DenseArithmetic H R J ((Real.log L)^(-4:ℤ)) κ e := by
  filter_upwards [eventually_ge_atTop (1:ℝ),rad_top.eventually (eventually_ge_atTop (200:ℝ)),
    rad_top.eventually (eventually_ge_atTop (12*(H:ℝ)^2)),
    rad_top.eventually (eventually_ge_atTop (500*(H:ℝ)/κ)),
    rad_top.eventually (eventually_ge_atTop (16 * 81 * (1 + 2*((H:ℝ)+1))))] with L hl hb hh he hg
  let B := rad L
  have h1 : 200 ≤ B := hb
  have h2 : 4 ≤ B := by linarith
  have hk' : 500*(H:ℝ) ≤ κ*B := by rw [mul_comm κ]; exact (div_le_iff₀ hk).mp he
  have hD := arithmetic h1 hH hh hk'
  have hR : 4 ≤ ratio B := hD.ratio
  have hm : 2 ≤ gridScale H (ratio B) (count B) :=
    le_trans (by omega : 2 ≤ ratio B) (gridScale_ge H (by omega) _)
  refine ⟨ratio B,count B,eps B,hm,?_,by rw [←prob_rad hl]; exact hD⟩
  have hpos : 0 < (gridScale H (ratio B) (count B):ℝ) := by
    exact_mod_cast (by omega : 0 < gridScale H (ratio B) (count B))
  apply (Real.log_le_log_iff hpos (by positivity)).mp
  rw [Real.log_rpow (by positivity),←rad_pow hl]
  exact grid_log h2 hg

end Erdos838.Tree.ScaleChoice
