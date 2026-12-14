import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.NormF
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.Scale
namespace KcShift95.Transfer
open scoped BigOperators
open KcThm26.MinRed
noncomputable section

def pairing (P : PrmW) (f : (ℕ × ℕ) × ℕ → ℂ) : ℂ :=
  ∑ g ∈ Finset.range P.N.natAbs, (κ_J P : ℂ) *
    ∑ u ∈ S_fiber P g, ∑ u' ∈ S_fiber P g, star (f u) * K_Aw P g u u' * f u'

theorem localized_trace (P : PrmW) (hP : HypW P) {F d₁ u C₂ C₄ : ℝ}
    (hu : 0 < u) (hud : (Lg P) ^ (-d₁) ≤ u) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (htrans : ‖T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ) - avgMW P‖ ≤
      C₂ * (Lg P) ^ (-(2 * (RR P : ℝ)) * (F + d₁)))
    (hmodel : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P s t r‖ ≤ C₄ * ((Lg P) ^ (-F) * u) ^ (2 * RR P)) :
    ‖T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ)‖ ≤
      (C₂ + 15 * C₄) * (Lg P) ^ (-(2 * (RR P : ℝ)) * (F - Real.log u / Real.log (Lg P))) := by
  have hL := Lg_pos P hP
  have hL0 : 0 < Lg P := by linarith
  set F' := F - Real.log u / Real.log (Lg P)
  have hF' : F' ≤ F + d₁ := KcSec10.P1017.shift_le hL hu hud
  have hm : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P s t r‖ ≤ C₄ * (Lg P) ^ (-(2 * (RR P : ℝ)) * F') := by
    intro s hs t ht r hr
    refine (hmodel s hs t ht r hr).trans (le_of_eq ?_)
    rw [← KcSec10.P1017.rpow_shift hL hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 2
    push_cast; ring
  have ha : ‖avgMW P‖ ≤ 15 * (C₄ * (Lg P) ^ (-(2 * (RR P : ℝ)) * F')) := by
    unfold avgMW
    exact norm_avgM_le (by positivity) (M_RW P) hm
  have ht : ‖T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ) - avgMW P‖ ≤
      C₂ * (Lg P) ^ (-(2 * (RR P : ℝ)) * F') := by
    refine htrans.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    apply Real.rpow_le_rpow_of_exponent_le hL.le
    have : 0 ≤ 2 * (RR P : ℝ) := by positivity
    nlinarith
  have hh := (norm_add_le (T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ) - avgMW P) (avgMW P)).trans (add_le_add ht ha)
  rw [sub_add_cancel] at hh
  calc _ ≤ _ := hh
    _ = _ := by ring

theorem scale_localized (P : PrmW) (hP : HypW P) (f : (ℕ × ℕ) × ℕ → ℂ)
    {C E ζ ζβ u d₁ C₂ C₄ sD : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hζβ : ζβ = 0 ∨ ζβ = ζ)
    (hψ : ∀ x, P.ψ (-x) = P.ψ x)
    (hf : ∀ v, ‖f v‖ ≤ (Lg P) ^ (2 * C))
    (huniq : ∀ g, ∀ v ∈ S_fiber P g, f v ≠ 0 → ∀ v' ∈ S_fiber P g, v'.1 = v.1 → v' = v)
    (hM : 1 ≤ P.M) (hN₀ : 1 ≤ P.N₀) (hJ : 1 ≤ JJ P) (hsD : 0 ≤ sD)
    (hlog4Y : Real.log ((4 * P.Y : ℕ) : ℝ) ≤ 3 * (P.k : ℝ) * (Lg P) ^ P.θ₂)
    (h2Rθ : (Lg P) ^ (P.θ₂ + P.ι) ≤ 2 * (RR P : ℝ))
    (h2Rϱ : (Lg P) ^ P.ϱ ≤ 2 * (RR P : ℝ))
    (hS : κ_J P * ∑ g ∈ Finset.range P.N.natAbs, ∑ v ∈ S_fiber P g, ‖f v‖ ^ 2 ≤
      9 * ((P.D : ℝ) * P.Y * P.M * P.N₀) * (Lg P) ^ (4 * C - ζ - ζβ) * sD)
    (hu : 0 < u) (hud : (Lg P) ^ (-d₁) ≤ u) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (htrans : ‖T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ) - avgMW P‖ ≤
      C₂ * (Lg P) ^ (-(2 * (RR P : ℝ)) * ((E + 4 * C - ζ - ζβ) + d₁)))
    (hmodel : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P s t r‖ ≤ C₄ * ((Lg P) ^ (-(E + 4 * C - ζ - ζβ)) * u) ^ (2 * RR P)) :
    ‖((Vp P ^ 2 / (P.D : ℝ) : ℝ) : ℂ) * pairing P f‖ ≤
      (9 * (2 ^ 23 * 2 * Real.exp (9 * (P.k : ℝ)) * ((C₂ + 15 * C₄) + 1) * Real.exp (2 / P.ϱ))) *
        Vp P ^ 2 * ((P.M : ℝ) * P.N₀) * (P.Y : ℝ) * ((Lg P) ^ (-E) * u) *
        sD ^ (1 - 1 / (2 * (RR P : ℝ))) := by
  have hL := Lg_pos P hP
  have hκ : 0 ≤ κ_J P := by unfold κ_J Vp KcThm26.Vmass; positivity
  have hR : 1 ≤ RR P := Nat.one_le_pow _ 2 (by norm_num)
  have hp := pairA_le hP f ((Lg P) ^ (2 * C)) hκ (by positivity) hf hψ hM huniq
  have hθ : 0 ≤ 1 - 1 / (2 * (RR P : ℝ)) := by
    have hRr : (1 : ℝ) ≤ RR P := by exact_mod_cast hR
    have : 1 / (2 * (RR P : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hp' : ‖pairing P f‖ ≤
      (9 * ((P.D : ℝ) * P.Y * P.M * P.N₀) * (Lg P) ^ (4 * C - ζ - ζβ) * sD) ^
        (1 - 1 / (2 * (RR P : ℝ))) *
      (2 ^ 23 * (RR P : ℝ) * ((P.D * P.Y : ℕ) : ℝ) * ((Lg P) ^ (2 * C)) ^ 2 * ‖T_RW P‖) ^
        (1 / (2 * (RR P : ℝ))) := by
    refine hp.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact Real.rpow_le_rpow (by positivity) hS hθ
  have ht := localized_trace P hP hu hud hC₂ hC₄ htrans hmodel
  have ht' : ‖T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ)‖ ≤
      (C₂ + 15 * C₄) * (Lg P) ^ (-(2 * (RR P : ℝ)) *
        KcShiftTII.Fpar C (E - Real.log u / Real.log (Lg P)) ζ ζβ) := by
    convert ht using 2 <;> unfold KcShiftTII.Fpar <;> ring
  have hr := KcShiftTII.C2Red.piece4_scale_le (V := Vp P) (κ := κ_J P) hL hζ0 hζ1 hζβ
    (by linarith [hP.hθ0,hP.hι,hP.hϱι]) hP.hD1 hP.hY1 hM hN₀ hJ hR hP.hk hκ hsD
    (by positivity : 0 ≤ C₂ + 15 * C₄) hP.hDhi (JJ_le P hP) hlog4Y h2Rθ h2Rϱ hp' ht'
  simpa only [KcSec10.P1017.rpow_shift hL hu] using hr
end
end KcShift95.Transfer
