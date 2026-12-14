import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Count
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.HeckeBase

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Lambda.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
namespace Zsqrt3Chen.HinzPrimePsiBridge

open HinzVaughan HinzDivisorMoment HinzMitsuiUnweightedSector ZS3Mitsui
open scoped Classical BigOperators

private noncomputable instance : IsDomain GI :=
  QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GI :=
  HinzBridge.golden_principal_ideals

theorem lambdaI_prin_toOrder (z : ZS3) : lambdaI (prin (toOrder z)) = qLambda z := by
  by_cases h : ∃ P : Ideal GI, Prime P ∧ ∃ n : ℕ, prin (toOrder z) = P^(n+1)
  · obtain ⟨P,hP,n,he⟩ := h
    obtain ⟨a,ha⟩ := (inferInstance : P.IsPrincipal).principal
    change P = prin a at ha
    have ha' : Prime a := Ideal.prime_span_singleton_iff.mp (ha ▸ hP : Prime (prin a))
    have hp : Prime (toOrder.symm a) := (MulEquiv.prime_iff toOrder.symm).mpr ha'
    have hz : Associated z ((toOrder.symm a)^(n+1)) := by
      have h₁ : Associated (toOrder z) (a^(n+1)) := by
        apply Ideal.span_singleton_eq_span_singleton.mp
        rw [ha] at he
        unfold prin at he
        rw [Ideal.span_singleton_pow] at he
        exact he
      simpa only [RingEquiv.symm_apply_apply,map_pow] using Associated.map toOrder.symm h₁
    rw [he,lambdaI_power P hP,qLambda_of_associated hz,
      qLambda_prime_pow hp (k:=n+1) (by omega),←normI_prin_toOrder,RingEquiv.apply_symm_apply,ha]
  · rw [lambdaI,dif_neg h]
    unfold qLambda
    split_ifs with hq
    · exfalso
      obtain ⟨p,k,_,hp,hk,ha⟩ := hq
      cases k with
      | zero => omega
      | succ n =>
        apply h
        refine ⟨prin (toOrder p), Ideal.prime_span_singleton_iff.mpr
          ((MulEquiv.prime_iff toOrder).mpr hp), n, ?_⟩
        unfold prin
        rw [Ideal.span_singleton_pow,←map_pow]
        exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.map toOrder ha.symm)
    · rfl

theorem sum_bounded_lambdaI {t : ℝ} (ht : 0 ≤ t) :
    (∑ q ∈ bounded t, lambdaI q) = ∑ z ∈ qRepBall ⌊t⌋₊, qLambda z := by
  rw [sum_bounded_eq ht]
  exact Finset.sum_congr rfl (fun z _ => lambdaI_prin_toOrder z)

theorem primeIdealPsiPNT_raw :
    ∀ η : ℝ, 0 < η → ∃ T : ℝ, 1 < T ∧
      ∀ x ≥ T, |(∑ q ∈ bounded x, lambdaI q) - x| ≤ η*x := by
  obtain ⟨C,hC,hP⟩ := zs3_prime_ideal_theorem 1 zero_lt_one
  intro η hη
  refine ⟨max 3 (max (Real.exp (2*C/η) + 1) (2/η)),
    (by norm_num : (1:ℝ) < 3).trans_le (le_max_left _ _), ?_⟩
  intro x hx
  obtain ⟨hx3,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hxE,hxη⟩ := max_le_iff.mp hx'
  have hx₀ : 0 ≤ x := by linarith only [hx3]
  rw [sum_bounded_lambdaI hx₀]
  have hfloor := Nat.floor_le hx₀
  have hfloor' := Nat.lt_floor_add_one x
  have hX : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith only [hx3])
  have h := hP ⌊x⌋₊ hX
  rw [Real.rpow_one] at h
  have hlog : 2*C/η ≤ Real.log ⌊x⌋₊ := by
    have hE : Real.exp (2*C/η) ≤ (⌊x⌋₊:ℝ) := by linarith only [hxE,hfloor']
    have hh := Real.log_le_log (Real.exp_pos _) hE
    rwa [Real.log_exp] at hh
  have hp : 0 < Real.log ⌊x⌋₊ := lt_of_lt_of_le (by positivity) hlog
  have hmain : C * (⌊x⌋₊:ℝ) / Real.log ⌊x⌋₊ ≤ η/2 * (⌊x⌋₊:ℝ) := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hlog) (Nat.cast_nonneg ⌊x⌋₊)]
  have h' := abs_le.mp (h.trans hmain)
  apply abs_le.mpr
  constructor <;> linarith only [h'.1,h'.2,hfloor,hfloor',
    mul_le_mul_of_nonneg_left hfloor hη.le,(div_le_iff₀ hη).mp hxη]

end Zsqrt3Chen.HinzPrimePsiBridge
