import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common

section PartDispPowerBase

open Filter

namespace TwinSwitch.Disp

noncomputable section

def dispDelta (margin u : ℝ) : ℝ := min (margin/10000) (u/10000)
def dispY (x margin : ℝ) : ℝ := x^(margin/100)
def dispK (x margin u : ℝ) : ℕ := ⌈x^(dispDelta margin u)⌉₊
def dispW (x u : ℝ) : ℕ := ⌊x^u⌋₊

lemma dispDelta_pos {margin u : ℝ} (hm : 0 < margin) (hu : 0 < u) :
    0 < dispDelta margin u := by
  unfold dispDelta
  exact lt_min (by positivity) (by positivity)

lemma dispDelta_margin (margin u : ℝ) : 10000*dispDelta margin u ≤ margin := by
  have h : dispDelta margin u ≤ margin/10000 := min_le_left _ _
  linarith

lemma dispDelta_rough (margin u : ℝ) : 10000*dispDelta margin u ≤ u := by
  have h : dispDelta margin u ≤ u/10000 := min_le_right _ _
  linarith

lemma disp_q_ratio {x margin t q : ℝ} {N Q : ℕ} (hx : 1 ≤ x)
    (hqt : q + margin ≤ t) (hn : x^t/2 ≤ N) (hq : (Q:ℝ) ≤ 2*x^q) :
    (Q:ℝ)/N ≤ 4 * x^(-margin) := by
  have hx' := zero_lt_one.trans_le hx
  calc
    _ ≤ 2*x^q/(x^t/2) := by
      exact (div_le_div_of_nonneg_right hq (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hn)
    _ = 4*x^(q-t) := by rw [Real.rpow_sub hx']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)

/-- All pointwise divisor weights of a fixed degree fit the same cap. -/
theorem eventually_divisor_power_divK {j : ℕ} {margin u : ℝ} (hm : 0 < margin) (hu : 0 < u) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card^j ≤ dispK x margin u := by
  let δ := dispDelta margin u
  have hd : 0 < δ := dispDelta_pos hm hu
  let ε : ℝ := δ/(20*(j+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hτ⟩ := SwitchSqrt.tau_le_const_rpow ε he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).eventually
      (eventually_ge_atTop (C^j))] with x hx hconst
  intro n hn
  have hx' := zero_lt_one.trans_le hx
  have he' : δ/2 + ((10:ℕ):ℝ)*ε*j ≤ δ := by
    unfold ε
    push_cast
    field_simp
    linarith
  have hk : x^δ ≤ (dispK x margin u:ℝ) := Nat.le_ceil _
  have hn' : (n.divisors.card:ℝ) ≤ C*((x^10)^ε) := by
    by_cases h : n = 0
    · simp [h]
      positivity
    · exact (hτ n (Nat.one_le_iff_ne_zero.mpr h)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn he.le) hC.le)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  refine le_trans ?_ hk
  calc
    _ ≤ (C*((x^10)^ε))^j := by gcongr
    _ = C^j * x^(((10:ℕ):ℝ)*ε*j) := by
      rw [mul_pow, Real.rpow_mul_natCast hx'.le, Real.rpow_natCast_mul hx'.le]
    _ ≤ x^(δ/2) * x^(((10:ℕ):ℝ)*ε*j) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hx']
      exact Real.rpow_le_rpow_of_exponent_le hx he'

/-- Absorb a fixed constant and both prescribed logarithmic powers. -/
theorem eventually_power_log_le (C a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, C*(Real.log x)^a*x^(-δ) ≤ (Real.log x)^(-b) := by
  have h := (isLittleO_log_rpow_rpow_atTop (a+b) hδ).def
    (by positivity : 0 < (|C|+1)⁻¹)
  filter_upwards [eventually_gt_atTop (1:ℝ), h] with x hx hx'
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  change ‖Real.log x ^ (a+b)‖ ≤ _ * ‖x ^ δ‖ at hx'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ (by positivity)] at hx'
  rw [Real.rpow_neg hx0.le, Real.rpow_neg hl.le, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [mul_assoc, ← Real.rpow_add hl]
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)).trans hx'

end
end TwinSwitch.Disp

end PartDispPowerBase

section PartDispPower

open Filter

namespace TwinSwitch.Disp

/-- One divisor bound and one roughness threshold for all three dispersion sums. -/
structure PowerBudget (x margin u : ℝ) (P : ℕ) : Prop where
  x_ge : 1 ≤ x
  k_ge : 1 ≤ dispK x margin u
  w_ge : 1 ≤ dispW x u
  y_ge : 1 ≤ dispY x margin
  w_le : (dispW x u:ℝ) ≤ x^u
  k_le : (dispK x margin u:ℝ) ≤ 2*x^(dispDelta margin u)
  w_lower : x^u ≤ 2*(dispW x u:ℝ)
  q_ratio : ∀ {t q : ℝ} {N Q : ℕ}, q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
    (Q:ℝ)/N ≤ 4*x^(-margin)
  poisson : x^10*(dispK x margin u:ℝ)^10*(48/dispY x margin)^P ≤ x^(-dispDelta margin u)
  rough : (dispK x margin u:ℝ)^10/dispW x u ≤ x^(-dispDelta margin u)
  short : ∀ {t q : ℝ} {N Q : ℕ}, q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
    (dispK x margin u:ℝ)^10*((Q:ℝ)/N) ≤ x^(-dispDelta margin u)
  spectrum : (dispK x margin u:ℝ)^10*x^(-(margin/40)) ≤ x^(-dispDelta margin u)
  first : (dispK x margin u:ℝ)^10*x^(-(1/20:ℝ)) ≤ x^(-dispDelta margin u)

private lemma dispense {x C δ s : ℝ} (hx : 1 ≤ x) (hc : C ≤ x^δ) (hs : s+δ ≤ -δ) :
    C*x^s ≤ x^(-δ) := by
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ x^δ*x^s := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = x^(s+δ) := by rw [add_comm,Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hs

theorem eventually_powerBudget {margin u : ℝ} {P : ℕ}
    (hm : 0 < margin) (hm' : margin ≤ 1) (hu : 0 < u)
    (hP : 20 ≤ (P:ℝ)*margin/100) :
    ∀ᶠ x : ℝ in atTop, PowerBudget x margin u P := by
  let δ := dispDelta margin u
  have hδ : 0 < δ := dispDelta_pos hm hu
  have hd₁ : 10000*δ ≤ margin := dispDelta_margin _ _
  have hd₂ : 10000*δ ≤ u := dispDelta_rough _ _
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (4:ℝ)),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop ((48:ℝ)^P))] with x hx h4 h48
  have hx0 := zero_lt_one.trans_le hx
  have h2 : 2 ≤ x^δ := le_trans (by norm_num : (2:ℝ) ≤ 4) h4
  have hw : 1 ≤ dispW x u := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx hu.le)
  have hw' : 0 < (dispW x u:ℝ) := by exact_mod_cast hw
  have hwl : x^u ≤ 2*(dispW x u:ℝ) := by
    have h : x^u < (dispW x u:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h, (show (1:ℝ) ≤ dispW x u by exact_mod_cast hw)]
  have hk : 1 ≤ dispK x margin u := Nat.ceil_pos.mpr (by positivity)
  have hku : (dispK x margin u:ℝ) ≤ 2*x^δ := by
    have h : (dispK x margin u:ℝ) < x^δ+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,h2]
  have hk10 : (dispK x margin u:ℝ)^10 ≤ x^(20*δ) := by
    calc
      _ ≤ (x^δ*x^δ)^10 := pow_le_pow_left₀ (by positivity)
        (hku.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) _
      _ = x^(20*δ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_mul_natCast hx0.le]
        congr 1
        push_cast
        ring
  have hy : 1 ≤ dispY x margin := Real.one_le_rpow hx (by positivity)
  refine ⟨hx,hk,hw,hy,Nat.floor_le (by positivity),hku,hwl,
    fun ht hn hq => disp_q_ratio hx ht hn hq,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ x^10*x^(20*δ)*(48/dispY x margin)^P := by gcongr
      _ = (48:ℝ)^P*x^(10+20*δ-margin/100*P) := by
        unfold dispY
        rw [Real.rpow_sub hx0, Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le]
        norm_num [Real.rpow_ofNat]
        ring
      _ ≤ _ := dispense hx h48 (by linarith only [hP,hd₁,hm'])
  · calc
      _ ≤ x^(20*δ)/(x^u/2) := by
        apply (div_le_div_of_nonneg_right hk10 hw'.le).trans
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hwl])
      _ = 2*x^(20*δ-u) := by rw [Real.rpow_sub hx0]; ring
      _ ≤ _ := dispense hx h2 (by linarith only [hd₂,hδ])
  · intro t q N Q ht hn hq
    calc
      _ ≤ x^(20*δ)*(4*x^(-margin)) :=
        mul_le_mul hk10 (disp_q_ratio hx ht hn hq) (by positivity) (by positivity)
      _ = 4*x^(20*δ-margin) := by rw [Real.rpow_sub hx0, Real.rpow_neg hx0.le]; ring
      _ ≤ _ := dispense hx h4 (by linarith only [hd₁,hδ])
  · calc
      _ ≤ x^(20*δ)*x^(-(margin/40)) := mul_le_mul_of_nonneg_right hk10 (by positivity)
      _ = x^(20*δ + -(margin/40)) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hd₁,hδ])
  · calc
      _ ≤ x^(20*δ)*x^(-(1/20:ℝ)) := mul_le_mul_of_nonneg_right hk10 (by positivity)
      _ = x^(20*δ + -(1/20:ℝ)) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hd₁,hm'])

end TwinSwitch.Disp

end PartDispPower
