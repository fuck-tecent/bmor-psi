import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Sieve
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Fiber
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Bad
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Transfer
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Common
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Expand
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.PairA
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Facts
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Lemma93

/-! Sharp minor-arc reduction (Proposition 10.3(i) / Theorem 17.2 of Karalis-Cleveland Zenodo v4):
assembles `Prop34SharpStmt` from `MinBadSharpStmt`, `MinTransferSharpStmt`, and
`MinContrSharpForAllA0` using the rough-sieve endpoint norm `(10.5)` and dyadic mark-weight
summation, then discharges bad-state removal and base-point transfer via `KcThm16.fiberEqui` to
export `KcThm16.prop34_sharp_of_contr`.

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Reduction.lean). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm16.MinRed

open KcThm16

lemma log_div_twoR_le {L ϱ : ℝ} {R : ℕ} (hL : 1 < L) (hϱ : 0 < ϱ)
    (h2R : L ^ ϱ < 2 * (R : ℝ)) :
    Real.log L / (2 * (R : ℝ)) ≤ 1 / ϱ := by
  have hLpos : 0 < L := by linarith
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := lt_trans (Real.rpow_pos_of_pos hLpos ϱ) h2R
  have h1 : Real.log L * ϱ ≤ L ^ ϱ := by
    rw [Real.rpow_def_of_pos hLpos]
    linarith [Real.add_one_le_exp (Real.log L * ϱ)]
  rw [div_le_div_iff₀ h2R_pos hϱ, one_mul]
  linarith

lemma piece4_single_scale_bound_rough
    {L C_β C_r ζ A_Q F C₂ C₄ V ι θ₂ ϱ s_D : ℝ} {D Y M N₀ J R k : ℕ} {pairA T_R avgM : ℂ}
    (hL : 1 < L) (hζ : 0 < ζ) (hϱ : 0 < ϱ) (hCr : 0 < C_r) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hsD : 0 ≤ s_D)
    (hF : F = A_Q + 2 * C_β - 2 * ζ)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM1 : 1 ≤ M) (hN₀1 : 1 ≤ N₀) (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R) (hk1 : 1 ≤ k)
    (hD_hi : D ≤ (4 * Y) ^ (2 * J))
    (hJ_le : (J : ℝ) ≤ L ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂)
    (h2R_gt : L ^ (θ₂ + ι) < 2 * (R : ℝ))
    (h2R_gt_ϱ : L ^ ϱ < 2 * (R : ℝ))
    (hpairA : ‖pairA‖ ≤
      (1040 + 8 * C_r ^ 2) * ((D : ℝ) * (Y : ℝ)) ^ (1 / (2 * (R : ℝ))) *
        L ^ (2 * ζ * (1 / (2 * (R : ℝ)))) * L ^ (2 * C_β - 2 * ζ) *
        s_D ^ (1 - 1 / (2 * (R : ℝ))) *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ (1 / (2 * (R : ℝ))))
    (htrans : ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM‖ ≤
      C₂ * L ^ (-(2 * (R : ℝ)) * F))
    (havg : ‖avgM‖ ≤ 15 * (C₄ * L ^ (-(2 * (R : ℝ)) * F))) :
    ‖((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairA‖ ≤
      V ^ 2 * ((1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) * (C₂ + 15 * C₄ + 1)) *
        s_D ^ (1 - 1 / (2 * (R : ℝ))) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
  have hLpos : 0 < L := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ))
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  have hTR_div_bd :
      ‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) ≤
        (C₂ + 15 * C₄) * L ^ (-(2 * (R : ℝ)) * F) := by
    have hnorm_div : ‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) =
        ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ)‖ := by
      rw [norm_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos]
    rw [hnorm_div]
    have htri := (norm_add_le (T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM) avgM).trans
      (my_le_add htrans havg)
    rw [sub_add_cancel] at htri
    exact htri.trans_eq (by ring)
  have hC24_rpow : (C₂ + 15 * C₄) ^ θ ≤ C₂ + 15 * C₄ + 1 := by
    have hnn : 0 ≤ C₂ + 15 * C₄ := by linarith only [hC₂, hC₄]
    by_cases h1 : C₂ + 15 * C₄ ≤ 1
    · exact (Real.rpow_le_one hnn h1 hθ_pos.le).trans (by linarith only [hnn])
    · push Not at h1
      have h2 : (C₂ + 15 * C₄) ^ θ ≤ (C₂ + 15 * C₄) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1.le hθ_le1
      rw [Real.rpow_one] at h2
      linarith only [h2]
  have hTR_rpow :
      (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ θ ≤
        (C₂ + 15 * C₄ + 1) * L ^ (-F) := by
    have hstep := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hX_pos.le) hTR_div_bd hθ_pos.le
    rw [Real.mul_rpow (by linarith only [hC₂, hC₄]) (Real.rpow_nonneg hLpos.le _),
      ← Real.rpow_mul hLpos.le] at hstep
    have hexp : -(2 * (R : ℝ)) * F * θ = -F := by
      dsimp only [θ]; field_simp [h2R_pos.ne']
    rw [hexp] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hC24_rpow (Real.rpow_nonneg hLpos.le _))
  have hDY_rpow : ((D : ℝ) * (Y : ℝ)) ^ θ ≤ Real.exp (9 * (k : ℝ)) := by
    have hDY_le : D * Y ≤ (4 * Y) ^ (2 * J + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hD_hi (by omega : Y ≤ 4 * Y)
    have hlogDY : Real.log ((D : ℝ) * (Y : ℝ)) ≤ 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have h1 : Real.log ((D : ℝ) * (Y : ℝ)) ≤ ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := by
        calc Real.log ((D : ℝ) * (Y : ℝ))
            ≤ Real.log (((4 * Y : ℕ) : ℝ) ^ (2 * J + 1)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hDY_le)
          _ = ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := Real.log_pow _ _
      have h2J1 : ((2 * J + 1 : ℕ) : ℝ) ≤ 3 * L ^ ι := by
        push_cast
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        linarith only [hJ_le, hJ1r]
      have h2 : ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul h2J1 hlog4Y (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
      have h3 : (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
        rw [Real.rpow_add hLpos]; ring
      linarith only [h1, h2, h3]
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    dsimp only [θ]
    rw [mul_one_div, div_le_iff₀ h2R_pos]
    have hk0 : (0 : ℝ) ≤ 9 * (k : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h2R_gt.le hk0
    linarith only [hlogDY, this]
  have hLζ_rpow : L ^ (2 * ζ * θ) ≤ Real.exp (2 * ζ / ϱ) := by
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    have hlog_bd := log_div_twoR_le hL hϱ h2R_gt_ϱ
    have heq : Real.log L * (2 * ζ * θ) = (2 * ζ) * (Real.log L / (2 * (R : ℝ))) := by
      dsimp only [θ]; ring
    rw [heq]
    calc (2 * ζ) * (Real.log L / (2 * (R : ℝ))) ≤ (2 * ζ) * (1 / ϱ) :=
          mul_le_mul_of_nonneg_left hlog_bd (by linarith)
      _ = 2 * ζ / ϱ := by ring
  have hDY_Lζ : ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * ζ * θ) ≤ Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) := by
    rw [Real.exp_add]
    exact mul_le_mul hDY_rpow hLζ_rpow (Real.rpow_nonneg hLpos.le _) (Real.exp_pos _).le
  have hscal_nn : 0 ≤ V ^ 2 / (D : ℝ) := div_nonneg (sq_nonneg V) hD_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
  have hA_bound : ‖pairA‖ ≤
      (1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) * L ^ (2 * C_β - 2 * ζ) *
        s_D ^ (1 - θ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        ((C₂ + 15 * C₄ + 1) * L ^ (-F)) := by
    refine hpairA.trans ?_
    have h1 : (1040 + 8 * C_r ^ 2) * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * ζ * θ) *
          L ^ (2 * C_β - 2 * ζ) * s_D ^ (1 - θ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) ≤
        (1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) *
          L ^ (2 * C_β - 2 * ζ) * s_D ^ (1 - θ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) := by
      have h0 : (1040 + 8 * C_r ^ 2) * (((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * ζ * θ)) ≤
          (1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) :=
        mul_le_mul_of_nonneg_left hDY_Lζ (by positivity)
      have h0' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg hLpos.le (2 * C_β - 2 * ζ)))
          (Real.rpow_nonneg hsD (1 - θ)))
        hX_pos.le
      linarith only [h0']
    exact mul_le_mul h1 hTR_rpow
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hX_pos.le) _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Real.rpow_nonneg hLpos.le _)) (Real.rpow_nonneg hsD _)) hX_pos.le)
  have hL_cancel : L ^ (2 * C_β - 2 * ζ) * L ^ (-F) = 1 / L ^ A_Q := by
    rw [← Real.rpow_add hLpos]
    have hexp : 2 * C_β - 2 * ζ + -F = -A_Q := by rw [hF]; ring
    rw [hexp, Real.rpow_neg hLpos.le, one_div]
  calc (V ^ 2 / (D : ℝ)) * ‖pairA‖
      ≤ (V ^ 2 / (D : ℝ)) *
          ((1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) * L ^ (2 * C_β - 2 * ζ) *
            s_D ^ (1 - θ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
            ((C₂ + 15 * C₄ + 1) * L ^ (-F))) :=
        mul_le_mul_of_nonneg_left hA_bound hscal_nn
    _ = V ^ 2 * ((1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) * (C₂ + 15 * C₄ + 1)) *
          s_D ^ (1 - θ) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * (L ^ (2 * C_β - 2 * ζ) * L ^ (-F)) := by
        field_simp [hD_pos.ne']
    _ = V ^ 2 * ((1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) * (C₂ + 15 * C₄ + 1)) *
          s_D ^ (1 - θ) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by rw [hL_cancel]; ring

/-- `K L^c L^(-B) ≤ 1` once `K ≤ L` and `c + 1 ≤ B`. -/
lemma pow_saving {L B c K : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hKL : K ≤ L) (hc : c + 1 ≤ B) :
    K * L ^ c * L ^ (-B) ≤ 1 := by
  have hLpos : 0 < L := by linarith
  have h1 : L ^ c * L ^ (-B) ≤ L ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h2 : L ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one, one_div]
  calc K * L ^ c * L ^ (-B) = K * (L ^ c * L ^ (-B)) := by ring
    _ ≤ K * (1 / L) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hK
    _ ≤ 1 := by rw [mul_one_div, div_le_one hLpos]; exact hKL

/-- `exp(-λ) ≤ L^(-B)` when `B log L ≤ λ`. -/
lemma exp_neg_le_rpow {L B lam1 : ℝ} (hL : 0 < L) (h : B * Real.log L ≤ lam1) :
    Real.exp (-lam1) ≤ L ^ (-B) := by
  rw [Real.rpow_def_of_pos hL]
  exact Real.exp_le_exp.mpr (by nlinarith)

set_option maxHeartbeats 1000000 in
open Classical in
/-- Sharp Proposition 3.4 (`Prop34SharpStmt`) from bad-state removal, base-point transfer,
and universally-`A₀`-quantified model contraction (`MinContrSharpForAllA0`). -/
theorem prop34_sharp_of_split
    (hBad : MinBadSharpStmt)
    (hTransfer : MinTransferSharpStmt)
    (hContr : MinContrSharpForAllA0) : Prop34SharpStmt := by
  intro θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0 hθιϱ hϱ C E γ₀ hC hE hFpos hγ₀ k hk1 h2F_lt hFϱ_lt
    η ψ hη hψ
  have hηb := hη
  have hψc := hψ
  obtain ⟨_, _, hη01⟩ := hηb
  obtain ⟨_, hψ1, hψ0, hψ_even, hψ01⟩ := hψc
  have hζ0 : 0 < ζ := lt_trans hθ0 hθζ
  have hϱ0 : 0 < ϱ := by linarith only [hθ0, hι0, hθιϱ]
  obtain ⟨C_β, hCβdef⟩ : ∃ x : ℝ, x = 2 * C := ⟨_, rfl⟩
  have hCβ : 0 < C_β := by rw [hCβdef]; linarith
  set A_Q : ℝ := E with hA_Q
  set F : ℝ := E + 4 * C - 2 * ζ with hFdef
  have hF_eq : F = A_Q + 2 * C_β - 2 * ζ := by rw [hFdef, hA_Q, hCβdef]; ring
  set A₀ : ℝ := max (F + 2) ((γ₀ + 1) / 3) with hA₀def
  have hA₀_ge_F2 : F + 2 ≤ A₀ := le_max_left _ _
  have hA₀ : 0 < A₀ := by linarith only [hFpos, hA₀_ge_F2]
  have hγ₀_A₀ : γ₀ + 1 ≤ 3 * A₀ := by
    have : (γ₀ + 1) / 3 ≤ A₀ := le_max_right _ _
    linarith
  set E_bad : ℝ := A_Q + 2 with hE_baddef
  have hE_bad : 0 < E_bad := by rw [hE_baddef]; linarith
  obtain ⟨C_r, hCr, hSieve⟩ := KcThm16.Sieve.rough_interval_card_le
  obtain ⟨Bc, hBc⟩ := hContr θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0 hθιϱ hϱ F hFpos k hk1 h2F_lt hFϱ_lt
    η ψ hη hψ A₀ hA₀_ge_F2
  obtain ⟨Bt, hBt⟩ := hTransfer θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0 hθιϱ hϱ A₀ hA₀ k hk1 F hFpos
    η ψ hη hψ
  obtain ⟨Bb, hBb⟩ := hBad θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0 hθιϱ hϱ A₀ hA₀ k hk1 C E_bad hC hE_bad
    η ψ hη hψ
  set P0 : ℝ := 2 * C_β + 3 * A₀ + A_Q with hP0def
  have hP0 : 0 ≤ P0 := by rw [hP0def]; linarith
  refine ⟨A₀, hA₀, hγ₀_A₀, max (max Bc Bt) (max Bb (max (γ₀ + 2) (2 * P0 + ι + 10))),
    fun B₀ hB2 hB => ?_⟩
  have hBc' : Bc ≤ B₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have hBt' : Bt ≤ B₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hBb' : Bb ≤ B₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hBγ : γ₀ + 2 ≤ B₀ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB
  have hBaux : 2 * P0 + ι + 10 ≤ B₀ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB
  have hB0 : 0 < B₀ := by linarith
  intro δ hδ hδ2
  obtain ⟨C₄, hC₄, H₀_4, _, hContr_app⟩ := hBc B₀ hB2 hBc' δ hδ hδ2
  obtain ⟨C₂, hC₂, H₀_2, _, hTrans_app⟩ := hBt B₀ hB2 hBt' δ hδ hδ2
  obtain ⟨C₁, hC₁, H₀_1, _, hBad_app⟩ := hBb B₀ hB2 hBb' δ hδ hδ2
  obtain ⟨L₀, hL₀1, hL₀⟩ := L_large (θ₂ := θ₂) (ζ := ζ) (ι := ι) (δ := δ) (k := k)
    hθ0 (by linarith only [hθ12]) hθζ hζ1 (by linarith only [hθιϱ, hϱ, hθ0]) hδ hk1
  set C_4base : ℝ := (1040 + 8 * C_r ^ 2) * Real.exp (9 * (k : ℝ) + 2 * ζ / ϱ) * (C₂ + 15 * C₄ + 1)
    with hC_4basedef
  set C_4tot : ℝ := (6 : ℝ) ^ (2 * k) * 5 * Real.exp (1 / ϱ) * C_4base with hC_4totdef
  set C_tot : ℝ := 2 + C₁ + C_4tot with hC_totdef
  have hC_4base_pos : 0 < C_4base := by rw [hC_4basedef]; positivity
  have hC_tot : 0 < C_tot := by rw [hC_totdef, hC_4totdef]; positivity
  refine ⟨C_tot, hC_tot, max (max H₀_4 H₀_2) (max H₀_1 (⌈Real.exp L₀⌉₊ + 4)), ?_⟩
  intro H _ hH lam hFam M N₀ M₁ M₂ N₁ N₂ hRanges α β hCo Y hY1 hAY_ne
  have hH_4 : H₀_4 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH_2 : H₀_2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH_1 : H₀_1 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH_aux : ⌈Real.exp L₀⌉₊ + 4 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hH4 : 4 ≤ H := by omega
  have hH3 : 3 ≤ H := by omega
  set L := Real.log (H : ℝ) with hLdef
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ H)
    linarith
  obtain ⟨hL20, hLθ2, hζbig, hδbig, hζδbig, hdybig, h6k_le_L, hkL⟩ := hL₀ L hLL₀
  obtain ⟨hT40, hlamk, hHsub⟩ := family_large hFam hB2 hθ12 hL20
  have hlam : 0 < lam 1 := by linarith
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    lam_one_le hFam hB0 hH3 ((i : ℕ) + 1) (by omega) (by omega)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j) :=
    fun i j hij => markSet_disjoint hFam hB0 hH3 hij
  obtain ⟨hVj_bds, hV_lo, hV_hi⟩ := Vi_bounds hFam hB0 hH4 hT40 hlamk hHsub
  obtain ⟨hM_lo, hN₀_lo, hMN_lo, hMN_le_r, hM1, hM12, hM2, hN01, hN12, hN2⟩ := hRanges
  obtain ⟨hα, hβ, hαsupp, hβsupp⟩ := hCo
  have hLC : L ^ C = L ^ (C_β / 2) := by rw [hCβdef]; congr 1; ring
  have hα' : ∀ m, ‖α m‖ ≤ L ^ (C_β / 2) := fun m => (hα m).trans_eq hLC
  have hβ' : ∀ n, ‖β n‖ ≤ L ^ (C_β / 2) := fun n => (hβ n).trans_eq hLC
  -- Pass to rough coprime intervals I_M and I_N
  set z := Real.exp (L ^ ζ) with hzdef
  rw [QpmY_filter (z := z) hαsupp hβsupp, QmajY_filter (z := z) hαsupp hβsupp,
    Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
  set I_M := (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    with hI_M
  set I_N := (Finset.Ioc N₁ N₂).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    with hI_N
  set A_Y := AY H k lam Y with hA_Y
  -- Size facts from Ranges103
  have hHδ1 : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hHδ1.trans hM_lo
    exact_mod_cast this
  have hN₀_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := hHδ1.trans hN₀_lo
    exact_mod_cast this
  have hMN : M * N₀ ≤ H := by exact_mod_cast hMN_le_r
  have hN2_le_2H : N₂ ≤ 2 * H := by
    have hN₀_le_H : N₀ ≤ H := by
      calc N₀ = 1 * N₀ := (one_mul N₀).symm
        _ ≤ M * N₀ := Nat.mul_le_mul_right N₀ hM_ge1
        _ ≤ H := hMN
    omega
  -- Rough-sieve cardinality bounds on I_M and I_N
  have hz_ge2 : 2 ≤ z := by
    have hLζ_ge2 : 2 ≤ L ^ ζ :=
      hLθ2.trans (Real.rpow_le_rpow_of_exponent_le hL.le hθζ.le)
    rw [hzdef]
    linarith [Real.add_one_le_exp (L ^ ζ)]
  have hHδ : (H : ℝ) ^ δ = Real.exp (δ * L) := by
    rw [Real.rpow_def_of_pos (by positivity), hLdef, mul_comm]
  have hz2_le_Hδ : z ^ 2 ≤ (H : ℝ) ^ δ := by
    have h2Lζ : 2 * L ^ ζ ≤ δ * L := by
      have := hζδbig
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at this
      linarith only [this]
    rw [hzdef, ← Real.exp_nat_mul, hHδ]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hIM_rough : (I_M.card : ℝ) ≤ C_r * (M : ℝ) / L ^ ζ := by
    have hsub : I_M ⊆ (Finset.Ioc M (2 * M)).filter (fun m : ℕ => m = 1 ∨ z < (m.minFac : ℝ)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmR, _⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨hm1, hm2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hM1 hm1, hm2.trans hM2⟩, hmR⟩
    have hs := hSieve M z hz_ge2 (hz2_le_Hδ.trans hM_lo)
    rw [hzdef, Real.log_exp] at hs
    exact (by exact_mod_cast Finset.card_le_card hsub : (I_M.card : ℝ) ≤ _).trans hs
  have hIN_rough : (I_N.card : ℝ) ≤ C_r * (N₀ : ℝ) / L ^ ζ := by
    have hsub : I_N ⊆ (Finset.Ioc N₀ (2 * N₀)).filter (fun n : ℕ => n = 1 ∨ z < (n.minFac : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnR, _⟩
      rcases Finset.mem_Ioc.mp hnI with ⟨hn1, hn2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hN01 hn1, hn2.trans hN2⟩, hnR⟩
    have hs := hSieve N₀ z hz_ge2 (hz2_le_Hδ.trans hN₀_lo)
    rw [hzdef, Real.log_exp] at hs
    exact (by exact_mod_cast Finset.card_le_card hsub : (I_N.card : ℝ) ≤ _).trans hs
  -- The scale Y
  have hY_4 : Real.exp (lam 1) < 4 * (Y : ℝ) := AY_lower hFam hB0 hH3 hk1 hdisj hAY_ne
  have hY_lo : Real.exp (lam 1) / 4 ≤ (Y : ℝ) := by linarith only [hY_4]
  have hY_hi : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    obtain ⟨a₀, ha₀⟩ := hAY_ne
    obtain ⟨⟨hYa, _⟩, _, _, _, hab⟩ := AY_mem_facts hFam hB0 hH3 hdisj ha₀
    have : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    linarith only [this, hab]
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith only [this, hLθ2]
  have hY2 : 2 ≤ Y := by
    have h41 : (41 : ℝ) ≤ Real.exp (lam 1) := by
      have := Real.add_one_le_exp (lam 1); linarith only [this, hT40]
    have : (2 : ℝ) ≤ (Y : ℝ) := by linarith only [h41, hY_4]
    exact_mod_cast this
  have hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i, (p : ℝ) < Real.exp (L ^ ζ) := by
    intro i p hp
    have h1 := (mark_bounds hFam hB0 hH3 hp).2
    refine h1.trans_lt (Real.exp_lt_exp.mpr ?_)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith only [hζbig, this, hLθ2]
  have h5Yz : 5 * (Y : ℝ) < z := by
    have he2 : (5 : ℝ) < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [this, h22]
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith
      _ < Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_lt_mul_of_pos_right he2 (Real.exp_pos _)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
      _ ≤ z := Real.exp_le_exp.mpr (by linarith only [hζbig, hkL2])
  have h4Y_sq : (4 * Y) * (4 * Y) ≤ M := by
    have he3 : (16 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have h33 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith only [this, h33, Real.exp_pos 1]
    have hδL : 6 * (k : ℝ) * L ^ θ₂ ≤ δ * L := by
      have := hδbig
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at this
      linarith only [this]
    have h1 : (((4 * Y) * (4 * Y) : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      calc 4 * (Y : ℝ) * (4 * (Y : ℝ)) = 16 * ((Y : ℝ) * (Y : ℝ)) := by ring
        _ ≤ Real.exp 3 * (Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂)) :=
            mul_le_mul he3 (mul_le_mul hY_hi hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 + 4 * (k : ℝ) * L ^ θ₂) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr (by linarith only [hδL, hkL2])
        _ = (H : ℝ) ^ δ := hHδ.symm
        _ ≤ (M : ℝ) := hM_lo
    exact_mod_cast h1
  have h4Y_le_H : 4 * Y ≤ H := by
    have h1 : 4 * Y ≤ (4 * Y) * (4 * Y) := Nat.le_mul_self (4 * Y)
    have h2 : M ≤ M * N₀ := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hL4 : (4 : ℝ) ≤ L := by linarith only [hL20, exp_twenty_ge]
    have hLγ2 : L ^ (γ₀ + 2) ≤ Real.exp (lam 1) := by
      have h1 : B₀ * Real.log L ≤ lam 1 := hFam.1
      have h2 : (γ₀ + 2) * Real.log L ≤ B₀ * Real.log L :=
        mul_le_mul_of_nonneg_right hBγ (Real.log_nonneg hL.le)
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
      exact Real.exp_le_exp.mpr (h2.trans h1)
    have hLγ1_le_Y : L ^ (γ₀ + 1) ≤ (Y : ℝ) := by
      have h1 : 4 * L ^ (γ₀ + 1) ≤ L ^ (γ₀ + 2) := by
        have hadd : L ^ (γ₀ + 2) = L * L ^ (γ₀ + 1) := by
          rw [show γ₀ + 2 = 1 + (γ₀ + 1) by ring, Real.rpow_add hLpos, Real.rpow_one]
        rw [hadd]
        exact mul_le_mul_of_nonneg_right hL4 (Real.rpow_nonneg hLpos.le _)
      linarith only [h1, hLγ2, hY_lo]
    have hcancel : L ^ (γ₀ + 1) * L ^ (-γ₀ - 1) = 1 := by
      rw [← Real.rpow_add hLpos, show γ₀ + 1 + (-γ₀ - 1) = 0 by ring, Real.rpow_zero]
    calc (H : ℝ) = L ^ (γ₀ + 1) * ((H : ℝ) * L ^ (-γ₀ - 1)) := by
          rw [← mul_assoc, mul_comm (L ^ (γ₀ + 1)) (H : ℝ), mul_assoc, hcancel, mul_one]
      _ ≤ (Y : ℝ) * ((M : ℝ) * (N₀ : ℝ)) :=
          mul_le_mul hLγ1_le_Y hMN_lo (by positivity) (Nat.cast_nonneg _)
      _ = (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by ring
  -- Setup V, J, R, DyadicR
  let V := Vmass H k lam
  let J := ⌊L ^ ι⌋₊
  let m_exp := ⌊(ϱ * Real.log L / Real.log 2)⌋₊
  let R := 2 ^ m_exp
  have hJ_ge1 : 1 ≤ J := Nat.le_floor (by
    push_cast; exact Real.one_le_rpow hL.le hι0.le)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hVsq_le_6k : V ^ 2 ≤ (6 : ℝ) ^ (2 * k) := by
    calc V ^ 2 ≤ ((6 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
      _ = (6 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hVsq_le_L : V ^ 2 ≤ L := hVsq_le_6k.trans h6k_le_L
  let P := markSet H k lam
  let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  let isProdCard := fun (m c : ℕ) =>
    ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
      c = ∏ i, ∏ p ∈ S i, p
  let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
  let H_min := fun (t : ℤ) (a b : ℕ) =>
    if (H : ℤ) ∣ t then
      ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
        MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
          (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
    else 0
  let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
  let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
    (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
      Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
  let r_fib := fun (g : ℕ) (v : ℕ × ℕ) =>
    (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
  let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
  let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
    ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
  let goodState_of := fun (D : ℕ) (c : ℕ) (r : ℝ) =>
    (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
        (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
    (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
      let i_star := I.max' hI
      let lam_star := lam ((i_star : ℕ) + 1)
      let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
      let T_set := (Finset.Icc 1 H).filter (isProdOn (Finset.univ \ I))
      let V_out := ∏ i ∈ Finset.univ \ I, V_i i
      let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
        (fun b => c / b)
      let badT := fun (Tf : ℕ) =>
        ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
          d₁ * Z₁ ≠ d₂ * Z₂ ∧
          distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
            100 * Real.exp (-lam_star)
      ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
  let pairT_of := fun (D : ℕ) =>
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
    ∑ g ∈ Finset.range H, (κ_J : ℂ) *
      ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
  let pairA_of := fun (D : ℕ) =>
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState_of D u.2 (r_fib g u.1) ∧ goodState_of D u'.2 (r_fib g u'.1) then K_T u u' else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
    ∑ g ∈ Finset.range H, (κ_J : ℂ) *
      ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
  let s_D_of := fun (D : ℕ) =>
    κ_J * ∑ c ∈ (Finset.Icc 1 (8 * D * Y)).filter
      (fun c => D * Y ≤ 2 * c ∧ isProdCard (J + 1) c), (1 : ℝ) / (c : ℝ)
  let isPrim := fun (a b m r n s : ℕ) =>
    Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  let S_Y_min_prim : ℂ :=
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
      else 0
  let DyadicR := (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
    (fun r => Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))
  -- Bounds on log(4*Y), DyadicR.card, and 2 * R
  have hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂ := by
    have h4Y_le : ((4 * Y : ℕ) : ℝ) ≤ Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h22]
      push_cast
      calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul he2 hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
    have := (Real.log_le_log (by positivity) h4Y_le).trans_eq (Real.log_exp _)
    linarith only [this, hkL2]
  have hJ_le_r : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL.le (by linarith)
  have hDyadic_card : (DyadicR.card : ℝ) ≤ L := by
    have hcard1 : DyadicR.card ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hlog_bd : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) ≤ 12 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have hpow_le : ((2 : ℝ) ^ Nat.log 2 ((4 * Y) ^ (2 * J))) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0))
      have hlog_ineq : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * Real.log 2 ≤
          (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
        exact h1
      have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hprod : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        have h1 : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤
            (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul (by linarith only [hJ_le_r]) hlog4Y
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
        have h2 : (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
          rw [Real.rpow_add hLpos]; ring
        linarith only [h1, h2]
      have h3 : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * (1 / 2) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        have := mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg (Nat.log 2 ((4 * Y) ^ (2 * J))))
        linarith only [this, hlog_ineq, hprod]
      linarith only [h3]
    have hcard_r : (DyadicR.card : ℝ) ≤ (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) + 1 := by
      exact_mod_cast hcard1
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (1 : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by nlinarith only [hk1r, hLθι1]
    linarith only [hcard_r, hlog_bd, hdybig, this]
  have h2R_gt_ϱ : L ^ ϱ < 2 * (R : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : ϱ * Real.log L / Real.log 2 < (m_exp : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : ϱ * Real.log L < ((m_exp : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hlt
    have hexp1 : L ^ ϱ = Real.exp (ϱ * Real.log L) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hexp2 : 2 * (R : ℝ) = Real.exp (((m_exp : ℝ) + 1) * Real.log 2) := by
      show 2 * ((2 ^ m_exp : ℕ) : ℝ) = _
      rw [show 2 * ((2 ^ m_exp : ℕ) : ℝ) = (2 : ℝ) ^ (m_exp + 1) by push_cast; rw [pow_succ'],
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_add,
        Nat.cast_one, mul_comm]
    rw [hexp1, hexp2]
    exact Real.exp_lt_exp.mpr hmul
  have h2R_gt : L ^ (θ₂ + ι) < 2 * (R : ℝ) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hL.le hθιϱ.le) h2R_gt_ϱ
  -- Error budgets (with log(4H) + 1 ≤ 2L)
  have hlog4H : Real.log (4 * (H : ℝ)) + 1 ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith only [Real.log_two_lt_d9]
    have h2 : (3 : ℝ) ≤ L := by linarith only [hL20, exp_twenty_ge]
    linarith only [h1, h2]
  have hlog4H_nn : 0 ≤ Real.log (4 * (H : ℝ)) + 1 := by
    have : 0 ≤ Real.log (4 * (H : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      linarith only [this])
    linarith only [this]
  have hlog4 : (Real.log (4 * (H : ℝ)) + 1) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (Real.log (4 * (H : ℝ)) + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ hlog4H_nn hlog4H 4
      _ = 16 * L ^ 4 := by ring
  have hlamB : B₀ * Real.log L ≤ lam 1 := hFam.1
  have hErr1_le1 : 30000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) *
      (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-(lam 1) / 2) ≤ 1 := by
    have he : Real.exp (-(lam 1) / 2) ≤ L ^ (-(B₀ / 2)) := by
      rw [neg_div]
      exact exp_neg_le_rpow hLpos (by linarith only [hlamB])
    have hsav := pow_saving (L := L) (B := B₀ / 2) (c := P0 + 4) (K := 480000 * (k : ℝ))
      hL.le (by positivity)
      (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith only [this, hkL])
      (by linarith only [hBaux, hP0, hι0])
    have hP : L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ) = L ^ (P0 + 4) := by
      rw [← Real.rpow_add hLpos]
    calc 30000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2)
        ≤ 30000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (16 * L ^ (4 : ℝ)) * L ^ (-(B₀ / 2)) := by
          gcongr
      _ = 480000 * (k : ℝ) * (L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ)) * L ^ (-(B₀ / 2)) := by ring
      _ ≤ 1 := by rw [hP]; exact hsav
  have hErr2_le1 : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 4352 *
      L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-(lam 1)) ≤ 1 := by
    have he : Real.exp (-(lam 1)) ≤ L ^ (-B₀) := exp_neg_le_rpow hLpos hlamB
    have hι1 : ι < 1 := by linarith only [hθιϱ, hϱ, hθ0, hθ12]
    have hJ2 : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
      have h1 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
        calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_le_r 2
          _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
          _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL.le (by linarith only [hι1])
      have h2 : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
        mul_le_mul hJ_le_r (by linarith only [hL]) (by positivity) (by positivity)
      have h3 : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]; ring
      linarith only [h1, h2, h3]
    have hsav := pow_saving (L := L) (B := B₀) (c := P0 + 5 + ι) (K := 31334400 * (k : ℝ))
      hL.le (by positivity) hkL (by linarith only [hBaux, hP0])
    have hP : L ^ (ι + 1) * L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ) = L ^ (P0 + 5 + ι) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; rw [hP0def]; ring
    calc 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 4352 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-(lam 1))
        ≤ 30 * (k : ℝ) * (15 * L ^ (ι + 1)) * 4352 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (16 * L ^ (4 : ℝ)) * L ^ (-B₀) := by gcongr
      _ = 31334400 * (k : ℝ) * (L ^ (ι + 1) * L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ)) *
          L ^ (-B₀) := by ring
      _ ≤ 1 := by rw [hP]; exact hsav
  -- Piece 1: Excision & absolute bound
  have hAY_sub : A_Y ⊆ Finset.Icc Y (4 * Y) := by
    rw [hA_Y]; unfold AY; exact Finset.filter_subset _ _
  have hAY_props : ∀ a ∈ A_Y,
      (Y ≤ a ∧ a ≤ 4 * Y) ∧ Nat.Coprime a H ∧ a.primeFactors.card = k ∧
      (∀ p : ℕ, p.Prime → p ∣ a → Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) < z) := by
    intro a ha
    obtain ⟨h1, h2, h3, h4, _⟩ := AY_mem_facts hFam hB0 hH3 hdisj ha
    refine ⟨h1, h2, h3, fun p hp hpa => ?_⟩
    obtain ⟨i, hi⟩ := h4 p hp hpa
    exact ⟨(mark_bounds hFam hB0 hH3 hi).1, hz i p hi⟩
  obtain ⟨hPiece1_raw, hAbs_raw⟩ := excision_and_abs_bound (H := H) (M := M) (N₀ := N₀)
    (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y) (C_β := C_β) (A₀ := A₀) (T := lam 1)
    (z := z) (η := η) (ψ := ψ) (A_Y := A_Y) (α := α) (β := β)
    hH4 hA₀ hk1 hCβ hlam.le hη01 hψ1 hψ0 hψ01 hAY_sub hAY_props hM_ge1 hN₀_ge1 hM1 hM12 hM2
    hN01 hN12 hN2 hMN hY2 hY_lo h5Yz h4Y_sq hα' hβ'
  have hMN_Y_nn : 0 ≤ ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) := by positivity
  have hLAQ_pos : 0 < L ^ A_Q := Real.rpow_pos_of_pos hLpos A_Q
  have hpow : L ^ (2 * C_β + 3 * A₀) = L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q := by
    rw [eq_div_iff hLAQ_pos.ne', ← Real.rpow_add hLpos]
  have hPiece1 : ‖((QpmY H k lam η I_M I_N α β Y : ℝ) : ℂ) - QmajY H k lam η ψ A₀ I_M I_N α β Y -
      S_Y_min_prim‖ ≤ 1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    refine hPiece1_raw.trans ?_
    rw [hpow]
    have hrw : 30000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
          (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2) =
        (30000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2)) * (((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw, one_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr1_le1 (div_nonneg hMN_Y_nn hLAQ_pos.le)
  -- Piece 2: Lemma 9.3 dyadic sum bound
  have hPiece2_raw := lemma93_dyadic_sum_bound (η := η) (ψ := ψ) (A₀ := A₀) (ζ := ζ)
    hH4 hk1 hJ_ge1 hdisj hlam hle hM1 hM2 hN01 hN2 hN2_le_2H hY1 h4Y_le_H hz
    (fun i => (hVj_bds i).1) α β hAY_ne
  have hPiece2 :
      ‖S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)‖ ≤
        1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hstep := hPiece2_raw.trans (mul_le_mul_of_nonneg_left hAbs_raw (by positivity))
    refine hstep.trans ?_
    rw [hpow]
    have hrw : (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) *
          (4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4) =
        (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 4352 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1))) * (((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw, one_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr2_le1 (div_nonneg hMN_Y_nn hLAQ_pos.le)
  -- Per-scale helper for D = 2^r with r ∈ DyadicR
  have hDy_props : ∀ r ∈ DyadicR,
      1 ≤ 2 ^ r ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ) ∧
        2 ^ r ≤ (4 * Y) ^ (2 * J) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_rng, hr_lo⟩
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨Nat.one_le_pow r 2 (by norm_num), hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- Piece 3: Bad-state removal summed over DyadicR
  have hPiece3 :
      ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ ≤
        C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hper : ∀ r ∈ DyadicR,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ ≤
          V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad := by
      intro r hr
      obtain ⟨hD1, hD_lo, hD_hi⟩ := hDy_props r hr
      have hbad_D : ‖pairT_of (2 ^ r) - pairA_of (2 ^ r)‖ ≤
          C₁ * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E_bad :=
        hBad_app H hH_1 lam hFam M N₀ M₁ M₂ N₁ N₂ Y (2 ^ r)
          hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hHYMN hAY_ne
          hD1 hD_lo hD_hi (fun m => star (α m)) β (fun m => by rw [norm_star]; exact hα m) hβ
      have hD_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal_nn : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hD_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) * ‖pairT_of (2 ^ r) - pairA_of (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (C₁ * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E_bad) :=
            mul_le_mul_of_nonneg_left hbad_D hscal_nn
        _ = V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad := by
            field_simp [hD_pos.ne']
    have hLE_eq : L ^ E_bad = L ^ A_Q * (L * L) := by
      rw [hE_baddef, Real.rpow_add hLpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, sq]
    calc ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖
        ≤ ∑ r ∈ DyadicR, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ DyadicR, V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad :=
          Finset.sum_le_sum hper
      _ = ((DyadicR.card : ℝ) * V ^ 2) * (C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L * L) * (C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDyadic_card hVsq_le_L (sq_nonneg V) hLpos.le)
            (div_nonneg (mul_nonneg (mul_nonneg hC₁.le (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
              (Nat.cast_nonneg Y)) (Real.rpow_nonneg hLpos.le _))
      _ = C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
          rw [hLE_eq]; field_simp [hLpos.ne', hLAQ_pos.ne']
  -- Piece 4: Sharp rough-sieve spectral reduction + Moment transfer + Relative moment contraction
  have hPiece4 :
      ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ ≤
        C_4tot * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    set θ : ℝ := 1 / (2 * (R : ℝ))
    have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
    have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
    have hθ_le1 : θ ≤ 1 := by
      dsimp only [θ]; rw [div_le_one h2R_pos]
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      linarith
    have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ_le1]
    have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
    have hsD_nn : ∀ D : ℕ, 0 ≤ s_D_of D := fun D =>
      mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => by positivity)
    have hper : ∀ r ∈ DyadicR,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ ≤
          V ^ 2 * C_4base * s_D_of (2 ^ r) ^ (1 - θ) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
      intro r hr
      obtain ⟨hD1, hD_lo, hD_hi⟩ := hDy_props r hr
      set D : ℕ := 2 ^ r
      have hpairA := pairA_D_le_of_TR_rough (J := J) (η := η) (H_min := H_min) (m_exp := m_exp)
        (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (ζ := ζ) (C_r := C_r) (D := D)
        hH4 hk1 hCβ hCr hdisj hlam hle hM_ge1 hN₀_ge1 hM1 hM2 hN01 hN2 hMN hY1 hD1 hz hV_pos
        hα' hβ' hIM_rough hIN_rough
        (fun t a b => H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b)
        (goodState_of D) r_fib
      have htrans := hTrans_app H hH_2 lam hFam M N₀ Y D
        hM_lo hN₀_lo hMN hY1 hHYMN hAY_ne hD1 hD_lo hD_hi
      have hcontr_all : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2,
          ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1, _ := fun s hs t₀ ht₀ r_tilde hr_t =>
        hContr_app H hH_4 lam hFam M N₀ Y D
          hM_lo hN₀_lo hMN hY1 hHYMN hAY_ne hD1 hD_lo hD_hi s hs t₀ ht₀ r_tilde hr_t
      have havg_bd := norm_avgM_le (B := C₄ * L ^ (-(2 * (R : ℝ)) * F))
        (mul_nonneg hC₄.le (Real.rpow_nonneg hLpos.le _)) _ hcontr_all
      exact piece4_single_scale_bound_rough (V := V) (k := k) (C_r := C_r) (ζ := ζ) (ϱ := ϱ)
        (s_D := s_D_of D) hL hζ0 hϱ0 hCr hC₂ hC₄ (hsD_nn D) hF_eq
        hD1 hY1 hM_ge1 hN₀_ge1 hJ_ge1 hR_ge1 hk1 hD_hi hJ_le_r hlog4Y h2R_gt h2R_gt_ϱ
        hpairA htrans havg_bd
    have hs_sum : ∑ r ∈ DyadicR, s_D_of (2 ^ r) ≤ 5 :=
      sum_sD_dyadic_le hdisj hY1 hV_pos hAY_ne DyadicR
    have hs_holder : ∑ r ∈ DyadicR, s_D_of (2 ^ r) ^ (1 - θ) ≤ 5 * Real.exp (1 / ϱ) := by
      have hh := holder_sum_rpow DyadicR (fun r => s_D_of (2 ^ r)) (fun _ => (1 : ℝ))
        (fun r _ => hsD_nn (2 ^ r)) (fun _ _ => zero_le_one) hR_ge1
      have h1rpow : ∀ r ∈ DyadicR, s_D_of (2 ^ r) ^ (1 - θ) = s_D_of (2 ^ r) ^ (1 - θ) * (1 : ℝ) ^ θ :=
        fun r _ => by rw [Real.one_rpow, mul_one]
      have hcard_eq : (∑ _r ∈ DyadicR, (1 : ℝ)) = (DyadicR.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h5_rpow : (∑ r ∈ DyadicR, s_D_of (2 ^ r)) ^ (1 - θ) ≤ 5 := by
        calc (∑ r ∈ DyadicR, s_D_of (2 ^ r)) ^ (1 - θ)
            ≤ (5 : ℝ) ^ (1 - θ) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun r _ => hsD_nn (2 ^ r)) hs_sum h1mθ_nn
          _ ≤ (5 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hθ_pos])
          _ = 5 := Real.rpow_one 5
      have hL_rpow : (DyadicR.card : ℝ) ^ θ ≤ Real.exp (1 / ϱ) := by
        calc (DyadicR.card : ℝ) ^ θ
            ≤ L ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hDyadic_card hθ_pos.le
          _ = Real.exp (Real.log L * θ) := Real.rpow_def_of_pos hLpos θ
          _ ≤ Real.exp (1 / ϱ) := by
              apply Real.exp_le_exp.mpr
              rw [show Real.log L * θ = Real.log L / (2 * (R : ℝ)) by dsimp only [θ]; ring]
              exact log_div_twoR_le hL hϱ0 h2R_gt_ϱ
      calc ∑ r ∈ DyadicR, s_D_of (2 ^ r) ^ (1 - θ)
          = ∑ r ∈ DyadicR, s_D_of (2 ^ r) ^ (1 - θ) * (1 : ℝ) ^ θ := Finset.sum_congr rfl h1rpow
        _ ≤ (∑ r ∈ DyadicR, s_D_of (2 ^ r)) ^ (1 - θ) * (∑ _r ∈ DyadicR, (1 : ℝ)) ^ θ := hh
        _ = (∑ r ∈ DyadicR, s_D_of (2 ^ r)) ^ (1 - θ) * (DyadicR.card : ℝ) ^ θ := by rw [hcard_eq]
        _ ≤ 5 * Real.exp (1 / ϱ) :=
            mul_le_mul h5_rpow hL_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    have hfac_nn : 0 ≤ C_4base * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by positivity
    calc ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖
        ≤ ∑ r ∈ DyadicR, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ DyadicR,
            V ^ 2 * C_4base * s_D_of (2 ^ r) ^ (1 - θ) * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q :=
          Finset.sum_le_sum hper
      _ = (V ^ 2 * ∑ r ∈ DyadicR, s_D_of (2 ^ r) ^ (1 - θ)) *
            (C_4base * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ((6 : ℝ) ^ (2 * k) * (5 * Real.exp (1 / ϱ))) *
            (C_4base * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hVsq_le_6k hs_holder
              (Finset.sum_nonneg fun r _ => Real.rpow_nonneg (hsD_nn (2 ^ r)) _) (by positivity))
            hfac_nn
      _ = C_4tot * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by rw [hC_4totdef]; ring
  -- Final 4-way triangle inequality
  have hdecomp :
      ((QpmY H k lam η I_M I_N α β Y : ℝ) : ℂ) - QmajY H k lam η ψ A₀ I_M I_N α β Y =
        (((QpmY H k lam η I_M I_N α β Y : ℝ) : ℂ) - QmajY H k lam η ψ A₀ I_M I_N α β Y -
          S_Y_min_prim) +
        (S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)) := by
    have hsplit_sum :
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)) =
        ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linear_combination -hsplit_sum
  rw [hdecomp]
  exact ((norm_add_le _ _).trans
    (my_le_add ((norm_add_le _ _).trans
      (my_le_add ((norm_add_le _ _).trans (my_le_add hPiece1 hPiece2)) hPiece3)) hPiece4)).trans_eq
    (by rw [hC_totdef]; ring)

end KcThm16.MinRed

/-- Exported sharp Proposition 3.4 reduction conditional only on `KcThm16.MinContrSharpForAllA0`. -/
theorem KcThm16.prop34_sharp_of_contr
    (hContr : KcThm16.MinContrSharpForAllA0) :
    KcThm16.Prop34SharpStmt :=
  KcThm16.MinRed.prop34_sharp_of_split
    (KcThm16.minBadSharp_of_fiber KcThm16.fiberEqui)
    (KcThm16.minTransferSharp_of_fiber KcThm16.fiberEqui)
    hContr
