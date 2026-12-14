import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3FixedMass
open Finset Filter
namespace ChenP3Remainder

private theorem correction_scale (A B:ℝ) (hB:0<B) :
    ∀ᶠ X:ℕ in atTop, let D:=ChenMoving.finalLevel X B
      2≤Z X ∧ 3*(Real.exp 1*(1+Real.log D)/((Z X:ℝ)-1)) ≤
        (12*Real.exp 1)/(Real.log X)^A := by
  let h := (isLittleO_log_rpow_rpow_atTop (A+1) (show (0:ℝ)<1/10 by norm_num)).bound zero_lt_one
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have rootlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,loglim.eventually_ge_atTop 1,
    rootlim.eventually_ge_atTop 2,eventually_ge_atTop (2:ℕ)] with X hx hl hz hX
  intro D
  let L := Real.log X
  change 1≤L at hl
  change (2:ℝ)≤(X:ℝ)^(1/10:ℝ) at hz
  have lpos : 0<L := zero_lt_one.trans_le hl
  have xpos : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have up : (X:ℝ)^(1/10:ℝ)≤Z X := Nat.le_ceil _
  have hzz : 2≤Z X := by exact_mod_cast hz.trans up
  have zp : 0<(Z X:ℝ)-1 := by have : (2:ℝ)≤ Z X := by exact_mod_cast hzz
                              linarith
  refine ⟨hzz,?_⟩
  have dX : (D:ℝ)≤X := calc
    _ ≤ (X:ℝ)^(1/2:ℝ)/L^B := Nat.floor_le (by positivity)
    _ ≤ (X:ℝ)^(1/2:ℝ) := div_le_self (by positivity) (Real.one_le_rpow hl hB.le)
    _ ≤ _ := by
      have hXone : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (show 1≤X by omega)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXone (by norm_num : (1/2:ℝ)≤1)
  have ld : Real.log D ≤ L := by
    by_cases hd:D=0
    · simpa [hd] using lpos.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hd) dX
  have la := Real.rpow_pos_of_pos lpos A
  have nonneg := Real.rpow_nonneg (le_of_lt xpos) (1/10:ℝ)
  change ‖L^(A+1)‖≤1*‖(X:ℝ)^(1/10:ℝ)‖ at hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg lpos.le _),Real.norm_eq_abs,
    abs_of_nonneg nonneg,one_mul,Real.rpow_add_one lpos.ne'] at hx
  have step : (1+Real.log D)*L^A ≤ 2*(X:ℝ)^(1/10:ℝ) := calc
    _ ≤ (2*L)*L^A := mul_le_mul_of_nonneg_right (by linarith) la.le
    _ = 2*(L^A*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by norm_num)
  change 3*(Real.exp 1*(1+Real.log D)/((Z X:ℝ)-1)) ≤ 12*Real.exp 1/L^A
  apply (le_div_iff₀ la).mpr
  rw [show 3*(Real.exp 1*(1+Real.log D)/((Z X:ℝ)-1))*L^A =
      3*Real.exp 1*((1+Real.log D)*L^A)/((Z X:ℝ)-1) by ring]
  apply (div_le_iff₀ zp).mpr
  calc
    _ ≤ 3*Real.exp 1*(2*(X:ℝ)^(1/10:ℝ)) :=
      mul_le_mul_of_nonneg_left step (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left up (Real.exp_pos 1).le,
      mul_le_mul_of_nonneg_left hz (Real.exp_pos 1).le]

theorem unweighted (A : ℝ) (hA : 0<A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop, let X:=2*N
      ∑ d ∈ moduli X (ChenMoving.finalLevel X B), |pairRem X d| ≤ C*(X:ℝ)/(Real.log X)^A := by
  obtain ⟨B,C,hB,hC,h⟩ := raw_BV A hA
  refine ⟨B,C+12*Real.exp 1,hB,by positivity,?_⟩
  have grow : Tendsto (fun N:ℕ => 2*N) atTop atTop := by
    apply tendsto_atTop.mpr; intro v
    filter_upwards [eventually_ge_atTop v] with n hn
    omega
  filter_upwards [grow.eventually (correction_scale A B hB),eventually_ge_atTop (16:ℕ)] with N hs hN
  intro X
  let D := ChenMoving.finalLevel X B
  have hx : 0<X := by dsimp [X];omega
  have nz : 0 ≤ 3*(Real.exp 1*(1+Real.log D)/((Z X:ℝ)-1)) := by
    have hzz : (2:ℝ)≤Z X := by exact_mod_cast hs.1
    positivity [Real.log_natCast_nonneg D,show (0:ℝ) ≤ Z X-1 by linarith]
  have m := mul_le_mul (show ((pool X).card:ℝ)≤X by exact_mod_cast pool_card_le X hx) hs.2 nz (Nat.cast_nonneg _)
  refine (fixed_mass_bound X D hs.1).trans ?_
  exact (add_le_add (h N (Y X) hN) m).trans_eq (by ring)

end ChenP3Remainder
