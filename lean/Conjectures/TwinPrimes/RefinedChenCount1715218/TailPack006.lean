import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack004
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

open Finset Filter Real
open scoped Classical

namespace Chen1715.Tail

theorem twinConstant_pos : 0 < twinConstant :=
  ChenCore.twinConst_pos

theorem scale_nonneg (X : ℕ) : 0 ≤ scale X := by
  unfold scale
  positivity [twinConstant_pos]

theorem scale_pos {X : ℕ} (hX : 1 < X) : 0 < scale X := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  unfold scale
  positivity [twinConstant_pos, Real.log_pos hx]

theorem tendsto_scale : Tendsto scale atTop atTop := by
  have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (hr.const_mul_atTop (show 0 < 2*twinConstant by positivity [twinConstant_pos]))
  filter_upwards [TwinSwitch.RChenDisp.log_le_power 2 (1/2) (by norm_num),
    eventually_gt_atTop 1] with X hlog hX
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hxp := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [rpow_two] at hlog
  unfold scale
  rw [le_div_iff₀ (sq_pos_of_pos hl)]
  have hp := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (2*twinConstant)*((X : ℝ)^(1/2:ℝ)) by positivity [twinConstant_pos])
  have he : ((X : ℝ)^(1/2:ℝ)) * ((X : ℝ)^(1/2:ℝ)) = X := by
    rw [← rpow_add hxp]
    norm_num
  simpa only [Function.comp_apply, mul_assoc, he] using hp

private theorem scale_half {k : ℝ} (hk : 1/2 < k) :
    ∀ᶠ X : ℕ in atTop, scale (X/2) ≤ k * scale X := by
  let δ := min 1 ((k - 1/2)/2)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hdk : δ ≤ (k - 1/2)/2 := min_le_right _ _
  have hrate : (1+δ)^2/2 ≤ k := by
    have hh := mul_le_mul_of_nonneg_left hd₁ hd.le
    nlinarith only [hh, hdk, hk]
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6,
    hlog.eventually_ge_atTop ((1+δ)*Real.log 3/δ)] with X hX hLX
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hhalf : (1 : ℝ) < (X / 2 : ℕ) := by exact_mod_cast (show 1 < X/2 by omega)
  change (1+δ)*Real.log 3/δ ≤ Real.log (X:ℝ) at hLX
  have hLX' := (div_le_iff₀ hd).mp hLX
  have h₁ : (X : ℝ)/3 ≤ (X/2 : ℕ) := by
    have hh : X ≤ (X/2) * 3 := by omega
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by exact_mod_cast hh)
  have h₂ : ((X/2 : ℕ) : ℝ) ≤ (X : ℝ)/2 := by
    have hh : (X/2)*2 ≤ X := by omega
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast hh)
  have hl := log_pos hhalf
  have hlog_sub := log_le_log (div_pos (zero_lt_one.trans hx) (by norm_num)) h₁
  rw [log_div (zero_lt_one.trans hx).ne' (by norm_num)] at hlog_sub
  have hlog_sq : (Real.log (X : ℝ))^2 ≤ (1+δ)^2 * (Real.log (X/2 : ℕ))^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (log_nonneg hx.le)
    have hh := mul_le_mul_of_nonneg_left hlog_sub (show 0 ≤ 1+δ by positivity)
    nlinarith only [hh,hLX']
  have ht := twinConstant_pos
  have hden : 0 < (Real.log (X : ℝ))^2 := sq_pos_of_pos (log_pos hx)
  have hden₂ : 0 < (Real.log (X/2 : ℕ))^2 := sq_pos_of_pos hl
  unfold scale
  rw [← mul_div_assoc, div_le_div_iff₀ hden₂ hden]
  calc
    _ ≤ (2*twinConstant*((X : ℝ)/2)) *
        ((1+δ)^2 * (Real.log (X/2 : ℕ))^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) hlog_sq
        (sq_nonneg _) (by positivity)
    _ = ((1+δ)^2/2) * (2*twinConstant*(X:ℝ)) * (Real.log (X/2 : ℕ))^2 := by ring
    _ ≤ _ := by gcongr

private theorem scale_add_two {k : ℝ} (hk : 1 < k) :
    ∀ᶠ X : ℕ in atTop, scale (X+2) ≤ k * scale X := by
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,
    hcast.eventually_ge_atTop (2/(k-1))] with X hX hb
  have hx : (1 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hb' := (div_le_iff₀ (sub_pos.mpr hk)).mp hb
  have hnum : (X : ℝ) + 2 ≤ k * X := by nlinarith only [hb']
  have hlog : 0 < Real.log (X : ℝ) := log_pos hx
  have hln := log_le_log (zero_lt_one.trans hx) (show (X : ℝ) ≤ (X+2 : ℕ) by push_cast; linarith)
  unfold scale
  rw [← mul_div_assoc]
  apply div_le_div₀ (by positivity [twinConstant_pos])
  · push_cast
    calc
      _ ≤ (2*twinConstant)*(k*(X:ℝ)) :=
        mul_le_mul_of_nonneg_left hnum (by positivity [twinConstant_pos])
      _ = _ := by ring
  · exact sq_pos_of_pos hlog
  · exact pow_le_pow_left₀ hlog.le hln 2

theorem badPrefix_card_of_window {c C : ℝ} (hc : 0 ≤ c) (hcC : c < C)
    (hwindow : ∀ᶠ X : ℕ in atTop, ((badWindow X).card : ℝ) ≤ c/2 * scale X) :
    ∀ᶠ X : ℕ in atTop, ((badPrefix X).card : ℝ) ≤ C * scale X := by
  let d := (c+C)/2
  have hd : 0 < d := by dsimp [d]; linarith only [hc,hcC]
  have hd' : c < d := by dsimp [d]; linarith only [hcC]
  have hdC : d < C := by dsimp [d]; linarith only [hcC]
  let k := 1 - c/(2*d)
  have hk : 1/2 < k := by
    dsimp [k]
    have hh := (div_lt_iff₀ (show 0 < 2*d by positivity)).mpr
      (show c < (1/2:ℝ)*(2*d) by linarith only [hd'])
    linarith only [hh]
  have he : d*k+c/2 = d := by
    dsimp [k]
    field_simp [hd.ne']
    ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hwindow.and (scale_half hk)).and (eventually_ge_atTop 3))
  let E := (T : ℝ) + 1
  have hpre : ∀ X : ℕ, ((badPrefix X).card : ℝ) ≤ d * scale X + E := by
    intro X
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hX : T ≤ X
      · obtain ⟨⟨hw, hs⟩, hx⟩ := hT X hX
        have hi := ih (X/2) (by omega : X/2 < X)
        rw [prefix_card_eq, Nat.cast_add]
        calc
          _ ≤ d*scale (X/2) + E + (c/2)*scale X := add_le_add hi hw
          _ ≤ d*(k*scale X) + E + (c/2)*scale X := by gcongr
          _ = d*scale X + E := by linear_combination scale X * he
      · have hcard : ((badPrefix X).card : ℝ) ≤ (X : ℝ) + 1 := by
          have h : (badPrefix X).card ≤ X + 1 := by
            simpa [badPrefix] using card_filter_le (range (X+1)) badProduct
          exact_mod_cast h
        have hxt : (X : ℝ) ≤ T := by exact_mod_cast (le_of_not_ge hX)
        dsimp [E]
        linarith only [hcard,hxt,mul_nonneg hd.le (scale_nonneg X)]
  filter_upwards [tendsto_scale.eventually_ge_atTop (E/(C-d))] with X hE
  have hh := (div_le_iff₀ (sub_pos.mpr hdC)).mp hE
  nlinarith only [hh,hpre X]

theorem bad_card_of_window {c C : ℝ} (hc : 0 ≤ c) (hcC : c < C)
    (hwindow : ∀ᶠ X : ℕ in atTop, ((badWindow X).card : ℝ) ≤ c/2 * scale X) :
    ∀ᶠ X : ℕ in atTop, ((bad X).card : ℝ) ≤ C * scale X := by
  let d := (c+C)/2
  have hd : 0 < d := by dsimp [d]; linarith only [hc,hcC]
  have hd' : c < d := by dsimp [d]; linarith only [hcC]
  have hdk : 1 < C/d := (lt_div_iff₀ hd).mpr (by dsimp [d]; linarith only [hcC])
  obtain ⟨T,hT⟩ := eventually_atTop.mp (badPrefix_card_of_window hc hd' hwindow)
  filter_upwards [eventually_ge_atTop T, scale_add_two hdk] with X hX hs
  have hp := hT (X+2) (by omega)
  have hb : ((bad X).card : ℝ) ≤ (badPrefix (X+2)).card := by exact_mod_cast bad_card_le_prefix X
  refine (hb.trans hp).trans ((mul_le_mul_of_nonneg_left hs hd.le).trans_eq ?_)
  field_simp [hd.ne']

end Chen1715.Tail
