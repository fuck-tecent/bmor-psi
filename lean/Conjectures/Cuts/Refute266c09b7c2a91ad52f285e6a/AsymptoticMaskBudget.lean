import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.DeepBudget
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.GrowthScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
namespace SignedArcs

theorem eventual_cofinal_mask_budget (A B H : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hH : 0<H) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, 2≤X ∧
      ∀ K C : ℝ, Real.exp ((Real.log X)^(1/5:ℝ)/2)≤K →
      K≤Real.exp ((Real.log X)^(1/5:ℝ)) → X/K^(1/10:ℝ)≤C →
      let b := X/K^(1/8:ℝ)
      0≤b ∧ 2*K<X ∧
      deepBound X K A ^ 2*(X*(B*Real.log X)^2)<C*b^2 ∧
      (X^(11/20:ℝ))^2*(8*K^2/X)≤b ∧
      b≤H*X/(Real.log (Real.log X))^k := by
  let D := (30048*A)^2*B^2+1
  have hD : 0<D := by dsimp [D]; positivity
  have h1 := eventually_stretched_exp_lt_power (1/5) 1 (2/5) 1
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := eventually_stretched_exp_lt_power (1/5) 1 1 2
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := eventually_stretched_exp_lt_power (1/5) (17/8) (9/10) 8
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := (Real.tendsto_log_atTop.eventually
    (eventual_power_le_stretched_exp 10 (1/5) (13/40) D (by norm_num) (by norm_num) hD))
  have h5 := Real.tendsto_log_atTop.eventually
    (eventual_power_le_stretched_exp k (1/5) (1/16) (1/H) (by norm_num) (by norm_num) (by positivity))
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 1,
    h1,h2,h3,h4,h5] with X hX hL h1 h2 h3 h4 h5
  have hX0 : 0<X := by linarith
  let L := Real.log X
  change 1<L at hL
  rw [Real.rpow_ofNat] at h4
  rw [Real.rpow_natCast] at h5
  have hL0 : 0<L := by linarith
  refine ⟨hX,?_⟩
  intro K C hK₀ hK₁ hC
  have hK : 0<K := (Real.exp_pos _).trans_le hK₀
  have hKX : K≤X^(2/5:ℝ) := hK₁.trans (by simpa using h1.le)
  have hsep : 2*K<X := by
    have hu := mul_le_mul_of_nonneg_left hK₁ (by norm_num : (0:ℝ)≤2)
    exact hu.trans_lt (by simpa using h2)
  have hpow₀ {s : ℝ} (hs : 0≤s) :
      Real.exp ((s/2)*L^(1/5:ℝ))≤K^s := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hK₀ hs
    rw [← Real.exp_mul] at h
    convert h using 2 <;> ring
  have hlog : (30048*A)^2*B^2*L^10<K^(13/20:ℝ) := by
    have hd0 : (30048*A)^2*B^2≤D := by dsimp [D]; linarith
    have hd := mul_le_mul_of_nonneg_right hd0 (pow_nonneg hL0.le 10)
    exact hd.trans_lt (h4.trans_le (by simpa only [L, show (13/20:ℝ)/2=13/40 by norm_num] using hpow₀ (show (0:ℝ)≤13/20 by norm_num)))
  have hb0 : 0≤X/K^(1/8:ℝ) := by positivity
  refine ⟨hb0,hsep,deep_budget_of_stretched_scale hX0 hK hA hB hKX hC hlog,?_,?_⟩
  · have hpow : 8*K^(17/8:ℝ)<X^(9/10:ℝ) := by
      have he := Real.rpow_le_rpow hK.le hK₁ (show (0:ℝ)≤17/8 by norm_num)
      rw [← Real.exp_mul] at he
      apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤8)).trans_lt
      convert h3 using 3 <;> ring
    have hK' : K^2*K^(1/8:ℝ)=K^(17/8:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hK]
      norm_num
    have hX' : (X^(11/20:ℝ))^2*X^(9/10:ℝ)=X^2 := by
      rw [← Real.rpow_natCast (X^(11/20:ℝ)) 2,← Real.rpow_mul hX0.le,← Real.rpow_add hX0]
      norm_num
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hX0 (Real.rpow_pos_of_pos hK _)).2
    calc _ = (X^(11/20:ℝ))^2*(8*K^(17/8:ℝ)) := by rw [← hK']; ring
         _ ≤ (X^(11/20:ℝ))^2*X^(9/10:ℝ) := mul_le_mul_of_nonneg_left hpow.le (sq_nonneg _)
         _ = _ := by rw [hX',pow_two]
  · have hl := Real.log_pos hL
    have hw : (Real.log L)^k ≤ L^k :=
      pow_le_pow_left₀ hl.le (Real.log_le_self hL0.le) k
    have hy := (mul_le_mul_of_nonneg_left hw (by positivity : 0≤1/H)).trans_lt
      (h5.trans_le (by simpa only [L, show (1/8:ℝ)/2=1/16 by norm_num] using hpow₀ (show (0:ℝ)≤1/8 by norm_num)))
    rw [one_div_mul_eq_div] at hy
    have hy' := ((div_le_iff₀ hH).1 hy.le)
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hK _) (pow_pos hl _)).2
    nlinarith only [mul_le_mul_of_nonneg_right hy' hX0.le]

end SignedArcs
