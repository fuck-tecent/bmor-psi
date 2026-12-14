import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Prop92
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron
namespace KcShift95.Bilinear
open Finset Complex Classical Filter
open KcShiftTII KcSec10.Cells
noncomputable section
set_option maxHeartbeats 3500000 in

def roughMu (x ζ : ℝ) (m : ℕ) : ℂ :=
  if m=1 ∨ Real.exp (Real.log x^ζ) < (m.minFac:ℝ) then ((ArithmeticFunction.moebius m:ℤ):ℂ) else 0

def roughTw (x ζ : ℝ) (a b : ℕ) (t : ℝ) (m : ℕ) : ℂ :=
  if a < m ∧ m ≤ b then roughMu x ζ m*(m:ℂ)^(Complex.I*(t:ℂ)) else 0

lemma roughMu_norm (x ζ : ℝ) (m : ℕ) : ‖roughMu x ζ m‖ ≤ 1 := by
  exact KcShiftTII.F.norm_nu_le _ m

lemma roughTw_coeffs {x N C ζ ζβ a b c d β} (hL : 1 ≤ Real.log x) (hC : 0 ≤ C)
    (hβ : ∀ n, ‖β n‖ ≤ Real.log x^C)
    (hβs : ∀ n, ¬ (c < n ∧ n ≤ d ∧ Nat.Coprime n N.natAbs ∧
      (ζβ=0 ∨ n=1 ∨ Real.exp (Real.log x^ζ) < (n.minFac:ℝ))) → β n=0)
    (t : ℝ) : Coeffs x N C ζ ζβ a b c d (roughTw x ζ a b t) (tw β t) := by
  have hLC := Real.one_le_rpow hL hC
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    unfold roughTw
    split_ifs
    · rw [norm_mul]
      exact (mul_le_mul (roughMu_norm _ _ _) (norm_natCpow_le_one _ _) (norm_nonneg _) zero_le_one).trans
        (by simpa using hLC)
    · rw [norm_zero]; positivity
  · intro n
    unfold tw
    rw [norm_mul]
    exact (mul_le_mul (hβ n) (norm_natCpow_le_one _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · intro m hm
    unfold roughTw
    split_ifs with hi
    · have hr : ¬ (m=1 ∨ Real.exp (Real.log x^ζ) < (m.minFac:ℝ)) := fun h => hm ⟨hi.1,hi.2,h⟩
      rw [roughMu,if_neg hr,zero_mul]
    · rfl
  · intro n hn
    rw [tw,hβs n hn,zero_mul]

lemma combined_height {x t τ : ℝ} (hx : 4 ≤ x) (ht : |t| ≤ x) (hτ : |τ| ≤ x^((5:ℝ)/2)) :
    |t+τ| ≤ x^3 := by
  have hx0 : 0 < x := by linarith
  have hsq : (2:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hs : x^((1:ℝ)/2) ≥ 2 := by rw [← Real.sqrt_eq_rpow]; exact hsq
  have h := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hx0.le ((5:ℝ)/2))
  rw [← Real.rpow_add hx0,show (1:ℝ)/2+5/2=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  have hxle : x ≤ x^((5:ℝ)/2) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by norm_num : (1:ℝ) ≤ 5/2)
    rwa [Real.rpow_one] at hh
  exact (abs_add_le _ _).trans ((add_le_add ht hτ).trans (by linarith))

theorem rough_tw_mstar (N : ℤ) (hN : N ≠ 0) (δ ζ A A₁ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) (hA₁ : 0 ≤ A₁) :
    ∀ᶠ H : ℕ in atTop, ∀ M a b : ℕ, (H:ℝ)^δ ≤ M → (M:ℝ) ≤ H →
      ∀ t : ℝ, |t| ≤ H → ∀ τ : ℝ, |τ| ≤ (H:ℝ)^((5:ℝ)/2) →
      CondMStar (H:ℝ) N A A₁ M (tw (roughTw (H:ℝ) ζ a b t) τ) := by
  obtain ⟨C₂,hC₂,x₁,hx₁,h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter
    δ A (A₁+1) ζ hδ hA (by linarith) hζ hζ1 N hN
  have hCev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max C₂ 1)
  filter_upwards [eventually_ge_atTop (4:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop x₁,hCev]
    with H hH hHx hHC
  intro M a b hMδ hMhi t ht τ hτ q _ ξ hq w hw u v hu hv
  let x := (H:ℝ)
  let L := Real.log x
  have hL1 : 1 ≤ L := (le_max_right C₂ 1).trans hHC
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hx4 : (4:ℝ) ≤ H := by exact_mod_cast hH
  have htx : |t+τ| ≤ x^3 := combined_height hx4 ht hτ
  have key := h22 x hHx M hMδ hMhi (max u a) (min v b)
    (le_max_of_le_left hu) (min_le_of_left_le hv) 0 le_rfl zero_le_one (t+τ) htx q ξ hq w hw
  have hs : Ioc (max u a) (min v b) = (Ioc u v).filter (fun m => a < m ∧ m ≤ b) := by
    ext m
    simp only [Finset.mem_Ioc,Finset.mem_filter,max_lt_iff,le_min_iff]
    omega
  refine (le_of_eq (congrArg norm ?_)).trans (key.trans ?_)
  · rw [hs,Finset.sum_filter]
    refine sum_congr rfl fun m hm => ?_
    unfold tw roughTw roughMu
    by_cases hi : a < m ∧ m ≤ b
    · rw [if_pos hi,if_pos hi,Real.rpow_zero,Complex.ofReal_one,mul_one]
      have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hex : (-((0:ℝ):ℂ)+Complex.I*((t+τ+w:ℝ):ℂ)) =
          (Complex.I*(t:ℂ)+Complex.I*(τ:ℂ))+Complex.I*(w:ℂ) := by push_cast; ring
      rw [hex,Complex.cpow_add _ _ hm0,Complex.cpow_add _ _ hm0]
      ring
    · rw [if_neg hi,if_neg hi,zero_mul,zero_mul,zero_mul]
  · change C₂*(M:ℝ)*L^(-(A₁+1)) ≤ (M:ℝ)*L^(-A₁)
    rw [show -(A₁+1) = -A₁ + -1 by ring,Real.rpow_add hL0,Real.rpow_neg_one]
    have hC : C₂*L⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one hL0]; exact (le_max_left _ _).trans hHC
    calc C₂*(M:ℝ)*(L^(-A₁)*L⁻¹) = (C₂*L⁻¹)*((M:ℝ)*L^(-A₁)) := by ring
      _ ≤ 1*((M:ℝ)*L^(-A₁)) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := one_mul _
end
end KcShift95.Bilinear
