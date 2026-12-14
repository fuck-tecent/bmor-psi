import Conjectures.Erdos.P838.TreeParams

/- Choosing the eighth root of log L as the auxiliary scale keeps all
parameters integral powers up to rounding. This avoids a second logarithm
and leaves a full power of slack in the final grid size. -/
noncomputable section
open Filter
open scoped Classical Topology
namespace Erdos838.Tree.ScaleChoice

def rad (L : ℝ) := (Real.log L) ^ (1/8 : ℝ)
def ratio (B : ℝ) := ⌈B ^ (80 : ℕ)⌉₊
def count (B : ℝ) := ⌈B ^ (6 : ℕ)⌉₊
def prob (B : ℝ) := 1 / B ^ (32 : ℕ)
def eps (B : ℝ) := 1 / B ^ (2 : ℕ)

lemma rad_top : Tendsto rad atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp Real.tendsto_log_atTop

lemma rad_pow {L : ℝ} (h : 1 ≤ L) : rad L ^ 8 = Real.log L := by
  rw [rad,←Real.rpow_natCast,←Real.rpow_mul (Real.log_nonneg h)]
  norm_num

lemma prob_rad {L : ℝ} (h : 1 ≤ L) : prob (rad L) = (Real.log L)^(-4 : ℤ) := by
  rw [prob,zpow_neg,zpow_ofNat,one_div,←rad_pow h,←pow_mul]

variable {B : ℝ} {H : ℕ}

lemma large_ratio (hB : 4 ≤ B) : 4 ≤ ratio B := by
  have h1 : 1 ≤ B := by linarith
  have h : (4 : ℝ) ≤ ratio B := hB.trans
    ((by simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ (80 : ℕ))
      : B ≤ B^(80 : ℕ)).trans (Nat.le_ceil _))
  exact_mod_cast h

lemma ratio_log (hB : 4 ≤ B) : Real.log (ratio B) ≤ 81 * B := by
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ B^80 := one_le_pow₀ h1
  have hr : (0:ℝ) < ratio B := by
    have := large_ratio hB
    exact_mod_cast (by omega : 0 < ratio B)
  have h3 : (ratio B : ℝ) ≤ 2 * B^80 := (Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith)
  have hh := Real.log_le_log hr h3
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,hB,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]

lemma grid_log (hB : 4 ≤ B) (hH : 16 * 81 * (1 + 2*((H:ℝ)+1)) ≤ B) :
    Real.log ((ratio B * (ratio B ^ (H+1)) ^ count B : ℕ) : ℝ) ≤ (1/16:ℝ) * B^8 := by
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ B^6 := one_le_pow₀ h1
  have hr : (0:ℝ) < ratio B := by
    have := large_ratio hB
    exact_mod_cast (by omega : 0 < ratio B)
  have hj : (count B : ℝ) ≤ 2 * B^6 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hh : 1 + (count B:ℝ) * ((H:ℝ)+1) ≤ (1 + 2*((H:ℝ)+1)) * B^6 := by
    linarith only [h2,mul_le_mul_of_nonneg_right hj (show 0 ≤ (H:ℝ)+1 by positivity)]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_succ]
  calc
    _ = (1+(count B:ℝ) * ((H:ℝ)+1)) * Real.log (ratio B) := by ring
    _ ≤ (1 + 2*((H:ℝ)+1)) * B^6 * (81*B) := by
      exact mul_le_mul hh (ratio_log hB)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ ratio B by have := large_ratio hB; omega)))
        (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hH (show 0 ≤ B^7 by positivity)]

lemma bins (hB : 8 ≤ B) {g : ℕ} (hg : ratio B ≤ g) :
    2 * (1 / (ratio B : ℝ) + 1 / (g : ℝ)^2) ≤ prob B / 2 := by
  have h1 : 1 ≤ B := by linarith
  have hr : 4 ≤ ratio B := large_ratio (by linarith)
  have hr' : (0:ℝ) < ratio B := by exact_mod_cast (by omega : 0 < ratio B)
  have h2 : 8*B^32 ≤ (ratio B : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    calc
      _ ≤ B*B^32 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = B^33 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hf : (ratio B : ℝ) ≤ (g:ℝ)^2 := by
    have hg' : (1:ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
    have hgr : (ratio B:ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  have hh : 1 / (ratio B : ℝ) ≤ prob B / 8 := by
    rw [prob,div_div,mul_comm]
    exact one_div_le_one_div_of_le (by positivity) h2
  linarith only [hh,one_div_le_one_div_of_le hr' hf]

lemma gain_log {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : x / 2 ≤ Real.log (1+x) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

lemma growth (hB : 200 ≤ B) (hH : 2 ≤ H) (hl : (H:ℝ) ≤ B) :
    Real.log H < (1 + (eps B)^2 / 2)^count B * (prob B / 4) := by
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ B^2 := one_le_pow₀ h1
  have he : 0 < eps B := by unfold eps; positivity
  have he' : eps B ≤ 1 := (div_le_one (by positivity : 0 < B^2)).mpr h2
  have hg := gain_log (x := (eps B)^2/2) (by positivity) (by nlinarith)
  have hj : B^6 ≤ (count B:ℝ) := Nat.le_ceil _
  have hJ : B^2 / 4 ≤ (count B:ℝ) * Real.log (1+(eps B)^2/2) := by
    have hmul := mul_le_mul hj hg (by positivity) (Nat.cast_nonneg _)
    unfold eps at *
    refine le_trans (le_of_eq ?_) hmul
    field_simp
    norm_num
  have hn : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  apply lt_trans (b := (H:ℝ)) (by linarith only [Real.log_le_sub_one_of_pos hn])
  unfold prob
  apply (Real.log_lt_log_iff hn (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_div (by positivity)
    (by positivity),Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow]
  norm_num
  nlinarith only [hJ,hB,hl, Real.log_le_sub_one_of_pos hn,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end Erdos838.Tree.ScaleChoice
