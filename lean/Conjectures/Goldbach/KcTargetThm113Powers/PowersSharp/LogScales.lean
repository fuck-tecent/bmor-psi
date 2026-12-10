import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.ScaleSum
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.MarkedPrimeTwists

open Filter Finset KcThm26
noncomputable section
namespace GoldbachPowers113

def markLam (N i : ℕ) : ℝ := (7:ℝ)^(i-1)*(91105/4)*Real.log (Real.log N)

def markScales (N : ℕ) : ℕ := ⌈6300000000*Real.log (Real.log (N:ℝ))/Real.log 2⌉₊

theorem log_subpower {b : ℝ} (hb : 0 < b) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, K*(1+Real.log L) ≤ L^b := by
  let D := max 1 K
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have h := (isLittleO_log_rpow_atTop hb).bound (show 0 < 1/(2*D) by positivity)
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with L hl hlog hL
  change ‖Real.log L‖ ≤ _*‖L^b‖ at hl
  rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hl
  calc K*(1+Real.log L) ≤ D*(2*Real.log L) :=
          mul_le_mul (le_max_right ..) (by linarith) (by linarith) hD.le
       _ ≤ D*(2*((1/(2*D))*L^b)) := by gcongr
       _ = _ := by field_simp

theorem family_seven : ∀ᶠ N : ℕ in atTop, Family N 7 (markLam N) (91105/4) (1/1000) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (log_subpower (by norm_num : (0:ℝ) < 1/1000) ((7:ℝ)^6*(91105/4))),
    hl.eventually_ge_atTop 1] with N h hL
  have hlog := Real.log_nonneg hL
  refine ⟨by norm_num [markLam], ?_, ?_⟩
  · change (7:ℝ)^6*(91105/4)*Real.log (Real.log N) ≤ _
    exact le_trans (by nlinarith only [hlog] : _ ≤ (7:ℝ)^6*(91105/4)*(1+Real.log (Real.log N))) h
  · intro i hi _
    have he : i=i-1+1 := by omega
    simp only [markLam,Nat.add_sub_cancel]
    conv_rhs => rw [he,pow_succ]
    ring_nf
    exact le_rfl

theorem mark_scales_upper {b : ℝ} (hb : 0<b) :
    ∀ᶠ N : ℕ in atTop, (markScales N:ℝ) ≤ (Real.log (N:ℝ))^b := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let K := 6300000000/Real.log 2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [hl.eventually (log_subpower hb (K+1)),hl.eventually_ge_atTop 1] with N h hL
  have hx := Real.log_nonneg hL
  change 0 ≤ Real.log (Real.log (N:ℝ)) at hx
  have he : 6300000000*Real.log (Real.log N)/Real.log 2 = K*Real.log (Real.log N) := by dsimp [K]; ring
  change (⌈_⌉₊:ℝ) ≤ _
  rw [he]
  exact (Nat.ceil_lt_add_one (mul_nonneg hk hx)).le.trans ((by nlinarith only [hk,hx] : _ ≤ (K+1)*(1+Real.log (Real.log N))).trans h)

theorem mark_scales_cover (N : ℕ) (hL : 0 < Real.log (N:ℝ)) {a : ℕ}
    (ha : (a:ℝ) ≤ (Real.log (N:ℝ))^(6300000000:ℝ)) : a ≤ 2^markScales N := by
  have h2 : 0 < Real.log 2 := by positivity
  have h := Nat.le_ceil (6300000000*Real.log (Real.log (N:ℝ))/Real.log 2)
  have he := (div_le_iff₀ h2).mp h
  exact_mod_cast ha.trans (show (Real.log (N:ℝ))^(6300000000:ℝ) ≤ (2:ℝ)^markScales N by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr (by change _ ≤ Real.log 2 * (markScales N:ℝ); change _ ≤ (markScales N:ℝ) * Real.log 2 at he; linarith))

end GoldbachPowers113
