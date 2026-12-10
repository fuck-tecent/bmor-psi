import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Excision
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop101.Piece4
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.PairW

/-! Proposition 10.17, Step 8 at one scale `D`: Lemma 5.6 (`pairAw_le`), the endpoint norm
(10.5), the transfer (Step 6) and the model bound A.11 give
`(V²/D) |⟨f_D, A♮ f_D⟩| ≪ V² X Y L^(-E) (υ₁υ₂)^(1/2) s_D^(1 - 1/(2R))`.
The factor `u = (υ₁υ₂)^(1/2) ≥ L^(-d₁)` is absorbed into the exponents
`F' = F - log u / log L`, `E' = E - log u / log L` of `KcSec10.P101.piece4_D`.  Owner KTf. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.P1017

open KcThm26 KcThm26.MinRed KcSec10.W KcSec10.W.TR

/-- `L^(-(F - log u / log L)) = L^(-F) u`. -/
lemma rpow_shift {L F u : ℝ} (hL : 1 < L) (hu : 0 < u) :
    L ^ (-(F - Real.log u / Real.log L)) = L ^ (-F) * u := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hLpos, ← Real.exp_log hu,
    ← Real.exp_add, Real.exp_log hu]
  congr 1
  field_simp
  ring

/-- `F - log u / log L ≤ F + d₁` when `L^(-d₁) ≤ u`. -/
lemma shift_le {L F u d₁ : ℝ} (hL : 1 < L) (hu : 0 < u) (hud : L ^ (-d₁) ≤ u) :
    F - Real.log u / Real.log L ≤ F + d₁ := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have h1 : Real.log (L ^ (-d₁)) ≤ Real.log u :=
    Real.log_le_log (Real.rpow_pos_of_pos hLpos _) hud
  rw [Real.log_rpow hLpos] at h1
  have h2 : -d₁ ≤ Real.log u / Real.log L := (le_div_iff₀ hlog).mpr h1
  linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Step 8 at one scale.** -/
theorem scale_bound (P : PrmW) (hg₁ : P.g₁ = 1 / 5) (hg₂ : P.g₂ = 7 / 10)
    (hψ : ∀ u, P.ψ (-u) = P.ψ u) {x₁ x₂ y₁ y₂ : ℕ}
    {ζ C_β ζs F E d₁ u S sD C₂ C₄ cMN KL : ℝ}
    (hH : 4 ≤ P.H) (hk : 1 ≤ P.k) (hCβ : 0 < C_β)
    (hdisj : ∀ i j : Fin P.k, i ≠ j → Disjoint (markSet P.H P.k P.lam i) (markSet P.H P.k P.lam j))
    (hlam : 0 < P.lam 1) (hle : ∀ i : Fin P.k, P.lam 1 ≤ P.lam ((i : ℕ) + 1))
    (hM : 1 ≤ P.M) (hN₀ : 1 ≤ P.N₀) (hMN : P.M * P.N₀ ≤ P.H) (hY1 : 1 ≤ P.Y) (hD1 : 1 ≤ P.D)
    (hz : ∀ i : Fin P.k, ∀ p ∈ markSet P.H P.k P.lam i,
      (p : ℝ) < Real.exp ((Real.log (P.H : ℝ)) ^ ζ))
    (hV_pos : 0 < Vmass P.H P.k P.lam)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (P.H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (P.H : ℝ)) ^ (C_β / 2))
    (I_M : Finset ℕ) (hI_M : I_M = (Finset.Ioc x₁ x₂).filter (fun m =>
      (m = 1 ∨ Real.exp (Real.log (P.H : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m P.H))
    (hS_D : (∑ g ∈ Finset.range P.H, kappaJ P.H P.k P.lam (JJ P) *
      ∑ u ∈ SFiber P.H P.k P.lam (JJ P) P.M P.N₀ P.Y P.D g,
        ‖fD I_M (Finset.Ioc y₁ y₂) α β u‖ ^ 2) ≤ S)
    (hS0 : 0 ≤ S)
    (hSb : S ≤ 8 * cMN * ((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) *
      Real.log (P.H : ℝ) ^ (2 * C_β - ζs) * sD)
    (hu : 0 < u) (hud : Real.log (P.H : ℝ) ^ (-d₁) ≤ u)
    (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (htrans : ‖T_RW P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgMW P‖ ≤
      C₂ * (Lg P) ^ (-(2 * (RR P : ℝ)) * (F + d₁)))
    (hmodel : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P s t₀ r‖ ≤ C₄ * (Real.log (P.H : ℝ) ^ (-F) * u) ^ (2 * RR P))
    (hcMN : 0 ≤ cMN) (hs : 0 ≤ sD) (hζs0 : 0 ≤ ζs) (hζs2 : ζs ≤ 2)
    (hFE : 2 * C_β - ζs - F = -E)
    (hJ1 : 1 ≤ JJ P) (hD_hi : P.D ≤ (4 * P.Y) ^ (2 * JJ P))
    (hJ_le : (JJ P : ℝ) ≤ Real.log (P.H : ℝ) ^ P.ι)
    (hlog4Y : Real.log ((4 * P.Y : ℕ) : ℝ) ≤ 3 * (P.k : ℝ) * Real.log (P.H : ℝ) ^ P.θ₂)
    (h2R_gt : Real.log (P.H : ℝ) ^ (P.θ₂ + P.ι) < 2 * (RR P : ℝ))
    (hLR : Real.log (P.H : ℝ) ^ (1 / (RR P : ℝ)) ≤ KL) :
    ‖((Vmass P.H P.k P.lam ^ 2 / (P.D : ℝ) : ℝ) : ℂ) *
        pairAw P.H P.k P.lam P.η P.ψ P.A₀ (JJ P) P.M P.N₀ P.Y P.D I_M (Finset.Ioc y₁ y₂) α β
          (cellTW P.U P.T) (goodExt P.H P.k P.lam P.Y P.D P.ext)‖ ≤
      Vmass P.H P.k P.lam ^ 2 *
        (1040 * Real.exp (9 * (P.k : ℝ)) * KL * (8 * cMN + 1) * ((C₂ + 15 * C₄) + 1)) *
        ((P.M : ℝ) * (P.N₀ : ℝ) * (P.Y : ℝ)) * (Real.log (P.H : ℝ) ^ (-E) * u) *
        sD ^ (1 - 1 / (2 * (RR P : ℝ))) := by
  set L := Real.log (P.H : ℝ) with hLdef
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hR1 : 1 ≤ RR P := Nat.one_le_pow _ 2 (by norm_num)
  set F' : ℝ := F - Real.log u / Real.log L with hF'
  set E' : ℝ := E - Real.log u / Real.log L with hE'
  have hFE' : 2 * C_β - ζs - F' = -E' := by rw [hF', hE']; linear_combination hFE
  have hFd : F' ≤ F + d₁ := shift_le hL hu hud
  -- the model bound in the form `L^(-2R F')`
  have hmodel' : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P s t₀ r‖ ≤ C₄ * L ^ (-(2 * (RR P : ℝ)) * F') := by
    intro s hs t₀ ht₀ r hr
    refine (hmodel s hs t₀ ht₀ r hr).trans (le_of_eq ?_)
    rw [← rpow_shift hL hu, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 2
    push_cast; ring
  have havg : ‖avgMW P‖ ≤ 15 * (C₄ * L ^ (-(2 * (RR P : ℝ)) * F')) := by
    unfold avgMW
    exact norm_avgM_le (mul_nonneg hC₄ (Real.rpow_nonneg hLpos.le _)) (M_RW P) hmodel'
  have htrans' : ‖T_RW P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgMW P‖ ≤
      C₂ * L ^ (-(2 * (RR P : ℝ)) * F') := by
    refine htrans.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    have h2R : (0 : ℝ) ≤ 2 * (RR P : ℝ) := by positivity
    nlinarith
  have hXp : (0 : ℝ) < (P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ) := by
    have h1 : (0 : ℝ) < P.D := by exact_mod_cast hD1
    have h2 : (0 : ℝ) < P.Y := by exact_mod_cast hY1
    have h3 : (0 : ℝ) < P.M := by exact_mod_cast hM
    have h4 : (0 : ℝ) < P.N₀ := by exact_mod_cast hN₀
    positivity
  have hT := KcSec10.P101.TR_le hXp htrans' havg
  have hpA := pairAw_le P hg₁ hg₂ hψ hH hk hCβ hdisj hlam hle hM hN₀ hMN hY1 hD1 hz hV_pos
    hα hβ I_M hI_M hS_D
  have hmain := KcSec10.P101.piece4_D (L := L) (C_β := C_β) (ζs := ζs) (F := F') (E := E')
    (c₂₄ := C₂ + 15 * C₄) (cMN := cMN) (KL := KL) (V := Vmass P.H P.k P.lam) (s := sD)
    (S := S) (ι := P.ι) (θ₂ := P.θ₂) (D := P.D) (Y := P.Y) (M := P.M) (N₀ := P.N₀)
    (J := JJ P) (R := RR P) (k := P.k)
    hL (by linarith) hcMN hs hζs0 hζs2 hFE' hD1 hY1 hM hN₀ hJ1 hR1 hD_hi hJ_le hlog4Y h2R_gt hLR
    hS0 hSb (norm_nonneg _) hT hpA
  have hscal_nn : 0 ≤ Vmass P.H P.k P.lam ^ 2 / (P.D : ℝ) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
  refine hmain.trans (le_of_eq ?_)
  rw [hE', rpow_shift hL hu]

end KcSec10.P1017
