import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenMaskedWitness
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.GrowthScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
namespace SignedArcs

theorem deepBound_le_single_scale {X K A : ℝ}
    (hX : 0<X) (hK : 0<K) (hA : 0≤A) (hKX : K≤X^(2/5:ℝ)) :
    deepBound X K A ≤ 30048*A*X*(Real.log X)^4/Real.sqrt K := by
  have hs : 0<Real.sqrt K := Real.sqrt_pos.mpr hK
  have hsr : Real.sqrt K ≤ X^(1/5:ℝ) := by
    calc _ ≤ Real.sqrt (X^(2/5:ℝ)) := Real.sqrt_le_sqrt hKX
         _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hX.le]; norm_num
  have hpow : X^(4/5:ℝ) ≤ X/Real.sqrt K := by
    apply (le_div_iff₀ hs).2
    calc _ ≤ X^(4/5:ℝ)*X^(1/5:ℝ) :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
         _ = X := by rw [← Real.rpow_add hX]; norm_num
  have hscale : 2*X/Real.sqrt K + X^(4/5:ℝ) ≤ 3*X/Real.sqrt K := by
    rw [show 3*X/Real.sqrt K=2*X/Real.sqrt K+X/Real.sqrt K by ring]
    linarith
  unfold deepBound
  calc _ ≤ 10016*(3*X/Real.sqrt K)*(Real.log X)^4*A := by gcongr
       _ = _ := by ring

theorem deep_budget_of_stretched_scale {X K A B C : ℝ}
    (hX : 0<X) (hK : 0<K) (hA : 0≤A) (hB : 0≤B) (hKX : K≤X^(2/5:ℝ))
    (hcard : X/K^(1/10:ℝ) ≤ C)
    (hlog : (30048*A)^2*B^2*(Real.log X)^10 < K^(13/20:ℝ)) :
    deepBound X K A ^2 * (X*(B*Real.log X)^2) < C*(X/K^(1/8:ℝ))^2 := by
  have hd := deepBound_le_single_scale hX hK hA hKX
  have hD : 0≤deepBound X K A := by unfold deepBound; positivity
  have hs : Real.sqrt K ^ 2=K := Real.sq_sqrt hK.le
  have hBigger : deepBound X K A ^ 2 * (X*(B*Real.log X)^2) ≤
      ((30048*A)^2*B^2*(Real.log X)^10)*X^3/K := by
    calc _ ≤ (30048*A*X*(Real.log X)^4/Real.sqrt K)^2 * (X*(B*Real.log X)^2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD hd _) (by positivity)
      _ = _ := by rw [div_pow,hs]; ring
  have heq : K^(13/20:ℝ)*X^3/K = (X/K^(1/10:ℝ))*(X/K^(1/8:ℝ))^2 := by
    have hpq : (K^(1/8:ℝ))^2 = K^(1/4:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hK.le]
      norm_num
    rw [div_pow,hpq,div_mul_div_comm]
    have he : K = K^(13/20:ℝ)*(K^(1/10:ℝ)*K^(1/4:ℝ)) := by
      rw [← Real.rpow_add hK, ← Real.rpow_add hK]
      norm_num
    apply (div_eq_div_iff hK.ne' (by positivity : K^(1/10:ℝ)*K^(1/4:ℝ)≠0)).2
    calc _ = X^3 * (K^(13/20:ℝ)*(K^(1/10:ℝ)*K^(1/4:ℝ))) := by ring
         _ = _ := by rw [← he]; ring
  calc
    _ ≤ _ := hBigger
    _ < K^(13/20:ℝ)*X^3/K :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlog (pow_pos hX _)) hK
    _ = _ := heq
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

end SignedArcs
