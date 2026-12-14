import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Budget
open Filter
namespace ChenP3Level
noncomputable def cut (X:ℕ) (σ:ℝ) := ⌈(X:ℝ)^σ⌉₊

theorem radius {σ:ℝ} (hs:0<σ) (ht:σ<1/4) (B:ℝ) : ∀ᶠ X:ℕ in atTop,
    let R := cut X σ
    1≤R ∧ (X:ℝ)^σ≤R ∧ R^2≤X ∧ R^2≤⌊(X:ℝ)^(1/2:ℝ)/(Real.log X)^B⌋₊ ∧
      (R:ℝ)≤2*(X:ℝ)^(1/2:ℝ) := by
  have ltl := (isLittleO_log_rpow_rpow_atTop B (show 0<(1/2:ℝ)-2*σ by linarith)).bound (show (0:ℝ)<1/4 by norm_num)
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have sl := (tendsto_rpow_atTop (show 0<1-2*σ by linarith)).eventually_ge_atTop (4:ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ltl, tendsto_natCast_atTop_atTop.eventually sl,
    loglim.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with X hlo hpow hl hx
  intro R
  have xo : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have xp : 0<(X:ℝ) := zero_lt_one.trans_le xo
  have lp : 0<Real.log X := zero_lt_one.trans_le hl
  have lb := Real.rpow_pos_of_pos lp B
  change ‖(Real.log X)^B‖ ≤ (1/4:ℝ)*‖(X:ℝ)^(1/2-2*σ:ℝ)‖ at hlo
  simp only [Real.norm_eq_abs,abs_of_pos lb,abs_of_pos (Real.rpow_pos_of_pos xp _)] at hlo
  change (4:ℝ) ≤ (X:ℝ)^(1-2*σ:ℝ) at hpow
  have sr : (X:ℝ)^σ≤R := Nat.le_ceil _
  have one := Real.one_le_rpow xo hs.le
  have up : (R:ℝ)≤2*(X:ℝ)^σ := by
    have uu : (R:ℝ)<(X:ℝ)^σ+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg xp.le _)
    linarith
  have square : ((R^2:ℕ):ℝ)≤4*(X:ℝ)^(2*σ) := by
    push_cast
    calc (R:ℝ)^2 ≤ (2*(X:ℝ)^σ)^2 := pow_le_pow_left₀ (by positivity) up 2
         _ = _ := by rw [mul_pow,←Real.rpow_natCast ((X:ℝ)^σ) 2,←Real.rpow_mul xp.le];norm_num;ring_nf
  have toProd (e:ℝ) : (X:ℝ)^(2*σ)*(X:ℝ)^(e-2*σ) = (X:ℝ)^e := by rw [←Real.rpow_add xp];ring_nf
  refine ⟨by exact_mod_cast (one.trans sr),sr,?_,?_,?_⟩
  · exact_mod_cast square.trans (calc 4*(X:ℝ)^(2*σ) ≤ (X:ℝ)^(2*σ)*(X:ℝ)^(1-2*σ) := by rw [mul_comm (4:ℝ)]; gcongr
                                       _ = _ := (toProd 1).trans (Real.rpow_one _))
  · apply Nat.le_floor
    apply (le_div_iff₀ lb).mpr
    calc ((R^2:ℕ):ℝ)*(Real.log X)^B ≤ 4*(X:ℝ)^(2*σ)*((1/4:ℝ)*(X:ℝ)^(1/2-2*σ)) := mul_le_mul square hlo lb.le (by positivity)
         _ = (X:ℝ)^(2*σ)*(X:ℝ)^(1/2-2*σ) := by ring
         _ = _ := toProd _
  · exact up.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le xo (by linarith)) (by norm_num))

end ChenP3Level
