import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Prod
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop101.Piece4
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs

/-! Proposition 10.17, Step 8: the sum over the dyadic scales `D = 2^r` of the per-scale bounds
(Hölder over `D` with `Σ_D s_D ≤ 5`, as in Piece 4 of `KcSec10.P101.minorSq_A10`), and an
elementary eventual inequality.  Owner KTf. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.P1017

open KcThm26 KcThm26.MinRed

/-- `a L^K ≤ exp(L^θ)` for all large `L`. -/
lemma ev_mul_rpow_le_exp (a K θ : ℝ) (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L → a * L ^ K ≤ Real.exp (L ^ θ) := by
  have hev1 : ∀ᶠ L : ℝ in Filter.atTop, a * L ^ K ≤ L ^ (K + 1) := by
    filter_upwards [Filter.eventually_gt_atTop 0,
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < (K + 1) - K)).eventually_ge_atTop a] with L hL ha
    have h : L ^ (K + 1) = L ^ ((K + 1) - K) * L ^ K := by rw [← Real.rpow_add hL]; congr 1; ring
    rw [h]
    exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hL.le _)
  have hev2 : ∀ᶠ L : ℝ in Filter.atTop, ((K + 1) / (θ / 2)) * L ^ (θ / 2) ≤ L ^ θ := by
    filter_upwards [Filter.eventually_gt_atTop 0,
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < θ - θ / 2)).eventually_ge_atTop
        ((K + 1) / (θ / 2))] with L hL ha
    have h : L ^ θ = L ^ (θ - θ / 2) * L ^ (θ / 2) := by rw [← Real.rpow_add hL]; congr 1; ring
    rw [h]
    exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hL.le _)
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp ((hev1.and hev2).and (Filter.eventually_ge_atTop 1))
  refine ⟨max L₁ 1, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hL₁ L (le_trans (le_max_left _ _) hL)
  have hLpos : 0 < L := by linarith
  refine h1.trans ?_
  have hlog := Real.log_le_rpow_div hLpos.le (by linarith : (0 : ℝ) < θ / 2)
  have hK1 : 0 ≤ K + 1 := by linarith
  have h4 : (K + 1) * Real.log L ≤ L ^ θ := by
    calc (K + 1) * Real.log L ≤ (K + 1) * (L ^ (θ / 2) / (θ / 2)) :=
          mul_le_mul_of_nonneg_left hlog hK1
      _ = ((K + 1) / (θ / 2)) * L ^ (θ / 2) := by ring
      _ ≤ L ^ θ := h2
  rw [Real.rpow_def_of_pos hLpos]
  exact Real.exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Hölder over the scales** (Piece 4 of `minorSq_A10`): if each scale `D = 2^r` contributes
at most `V² K₁ X s_D^(1-θ)` with `Σ_D s_D ≤ 5`-type label sums, the total is
`≤ 6^(2k) K₁ X (6 KL)`. -/
theorem dyadic_sum {H k J Y : ℕ} {lam : ℕ → ℝ} {R : ℕ} {L KL K1 X : ℝ}
    (hk1 : 1 ≤ k) (hY1 : 1 ≤ Y) (hR_ge1 : 1 ≤ R) (hL : 1 < L) (hKL : 0 ≤ KL) (hK1 : 0 ≤ K1)
    (hX0 : 0 ≤ X)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hV_pos : 0 < Vmass H k lam) (hV_hi : Vmass H k lam ≤ (6 : ℝ) ^ k)
    (DyR : Finset ℕ) (hDyR : ∀ r ∈ DyR, 2 ^ r ≤ (4 * Y) ^ (2 * J))
    (hDyadic_card : (DyR.card : ℝ) ≤ L)
    (hLR : L ^ (1 / (R : ℝ)) ≤ KL)
    (a : ℕ → ℝ)
    (hper : ∀ r ∈ DyR, a r ≤ Vmass H k lam ^ 2 * K1 * X *
      (((Nat.factorial (J + 1) : ℝ) ^ k) / (Vmass H k lam ^ (J + 1)) *
        ∑ c ∈ (Finset.Icc 1 (8 * 2 ^ r * Y)).filter
          (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c ∧ 2 ^ r * Y ≤ 2 * c), (1 : ℝ) / (c : ℝ)) ^
        (1 - 1 / (2 * (R : ℝ)))) :
    ∑ r ∈ DyR, a r ≤ (6 : ℝ) ^ (2 * k) * K1 * X * (6 * KL) := by
  set V := Vmass H k lam
  set κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1)) with hκdef
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθdef
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
  have hθp : 0 < θ := by rw [hθdef]; exact div_pos one_pos (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one (by linarith)]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    linarith
  have hθR : θ ≤ 1 / (R : ℝ) := by
    rw [hθdef]
    exact one_div_le_one_div_of_le hR0 (by linarith)
  let sD := fun (D : ℕ) => κ_J * ∑ c ∈ (Finset.Icc 1 (8 * D * Y)).filter
    (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c ∧ D * Y ≤ 2 * c), (1 : ℝ) / (c : ℝ)
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  have hsD_nn : ∀ D, 0 ≤ sD D := fun D =>
    mul_nonneg hκ_nn (Finset.sum_nonneg fun c _ => by positivity)
  set Mbig : ℕ := 8 * (4 * Y) ^ (2 * J) * Y with hMbig
  have hbig : ∀ r ∈ DyR, 8 * 2 ^ r * Y ≤ Mbig := by
    intro r hr
    have := hDyR r hr
    rw [hMbig]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  have hsum_s : ∑ r ∈ DyR, sD (2 ^ r) ≤ 5 := by
    have h1 := KcSec10.P101.sum_scales_le DyR (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c) hY1 hbig
    have hinv := prodCard_sum_inv_le (m := J + 1) (M := Mbig) hdisj
    have hVpow_pos : 0 < V ^ (J + 1) := pow_pos hV_pos _
    have hκ1 : κ_J * ∑ c ∈ (Finset.Icc 1 Mbig).filter (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c),
        (1 : ℝ) / (c : ℝ) ≤ 1 := by
      rw [hκdef, div_mul_eq_mul_div, div_le_one hVpow_pos]
      exact hinv
    calc ∑ r ∈ DyR, sD (2 ^ r)
        = κ_J * ∑ r ∈ DyR, ∑ c ∈ (Finset.Icc 1 (8 * 2 ^ r * Y)).filter
            (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c ∧ 2 ^ r * Y ≤ 2 * c), (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ κ_J * (5 * ∑ c ∈ (Finset.Icc 1 Mbig).filter (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c),
            (1 : ℝ) / (c : ℝ)) := mul_le_mul_of_nonneg_left h1 hκ_nn
      _ = 5 * (κ_J * ∑ c ∈ (Finset.Icc 1 Mbig).filter (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c),
            (1 : ℝ) / (c : ℝ)) := by ring
      _ ≤ 5 := by linarith
  have hholder : ∑ r ∈ DyR, (sD (2 ^ r)) ^ (1 - θ) ≤
      (∑ r ∈ DyR, sD (2 ^ r)) ^ (1 - θ) * ((DyR.card : ℕ) : ℝ) ^ θ :=
    KcSec10.P101.holder_scales DyR (fun r => sD (2 ^ r)) (fun r _ => hsD_nn _) hR_ge1
  have hsum_nn : 0 ≤ ∑ r ∈ DyR, sD (2 ^ r) := Finset.sum_nonneg fun r _ => hsD_nn _
  have hsumθ : (∑ r ∈ DyR, sD (2 ^ r)) ^ (1 - θ) ≤ 6 :=
    (KcSec10.P101.rpow_le_add_one hsum_nn (by linarith) (by linarith)).trans (by linarith)
  have hcardθ : ((DyR.card : ℕ) : ℝ) ^ θ ≤ KL := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hDyadic_card hθp.le).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hL.le hθR).trans hLR
  have hV2 : V ^ 2 ≤ (6 : ℝ) ^ (2 * k) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hV_pos.le hV_hi 2
  have hS6 : ∑ r ∈ DyR, (sD (2 ^ r)) ^ (1 - θ) ≤ 6 * KL :=
    hholder.trans (mul_le_mul hsumθ hcardθ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num))
  have hSnn : 0 ≤ ∑ r ∈ DyR, (sD (2 ^ r)) ^ (1 - θ) :=
    Finset.sum_nonneg fun r _ => Real.rpow_nonneg (hsD_nn _) _
  calc ∑ r ∈ DyR, a r
      ≤ ∑ r ∈ DyR, V ^ 2 * K1 * X * (sD (2 ^ r)) ^ (1 - θ) := Finset.sum_le_sum hper
    _ = V ^ 2 * K1 * X * ∑ r ∈ DyR, (sD (2 ^ r)) ^ (1 - θ) := by rw [Finset.mul_sum]
    _ ≤ (6 : ℝ) ^ (2 * k) * K1 * X * (6 * KL) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV2 hK1) hX0)
          hS6 hSnn (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hK1) hX0)

end KcSec10.P1017
