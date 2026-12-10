import Mathlib
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakCore

/-!
# Generalized main-peak slice core (`h ≤ Hc * log log x`)

Generalizes `KcBeyondPbClt.MainPeak.InSliceBox`, `slice_A1`, and `slice_A5` from
`h ≤ Hc * √(log log x)` to `h ≤ Hc * log log x`, reusing all definitions and
auxiliary lemmas from `KcOmegaBeyondPbClt.SliceMainPeakCore`.
-/

namespace KcBeyondPb.SlicePeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2U KcSatheShift.KOA5 KcBeyondPbClt.MainPeak
open scoped BigOperators Classical

/-- Main-peak slice parameter box with logarithmic `h`-range `h ≤ Hc * log log x`. -/
def InSliceBoxLog (b : ℤ) (Hc : ℝ) (x h i : ℕ) : Prop :=
  let P : ℕ := Pb b
  let L2 : ℝ := Real.log (Real.log (x : ℝ))
  1 ≤ h ∧ 1 ≤ i ∧ (h : ℝ) ≤ Hc * L2 ∧
    (P : ℝ) / 2 * L2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ R_of b * L2

/-! ### 1. Polylogarithmic bounds for `P^h ≤ L^(Hc * log P)` -/

lemma Ph_le_L_rpow {P : ℕ} (hP : 1 ≤ P) {Hc : ℝ} {x h : ℕ}
    (hL0 : 0 < Real.log (x : ℝ))
    (hh : (h : ℝ) ≤ Hc * Real.log (Real.log (x : ℝ))) :
    (P : ℝ) ^ h ≤ Real.log (x : ℝ) ^ (Hc * Real.log (P : ℝ)) := by
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hlogP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have hhexp : (h : ℝ) * Real.log (P : ℝ) ≤
      (Hc * Real.log (P : ℝ)) * Real.log (Real.log (x : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hh hlogP0
    linarith only [h1]
  calc (P : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log (P : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hPpos, mul_comm]
    _ ≤ Real.exp ((Hc * Real.log (P : ℝ)) * Real.log (Real.log (x : ℝ))) :=
        Real.exp_le_exp.mpr hhexp
    _ = Real.log (x : ℝ) ^ (Hc * Real.log (P : ℝ)) := by
        rw [Real.rpow_def_of_pos hL0, mul_comm]

lemma ev_log_rpow_le_c_rpow (β c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → Real.log (x : ℝ) ^ β ≤ c * (x : ℝ) ^ α := by
  have h1 := (isLittleO_log_rpow_rpow_atTop β hα).bound hc
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h1.and (eventually_ge_atTop (3 : ℝ))))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨ho, hx3⟩ := hx0 x hx
  have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith only [hx3])
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx3]) _)] at ho
  exact ho

lemma tendsto_id_div_log_rpow (β : ℝ) :
    Tendsto (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ β) atTop atTop := by
  have h1 := (isLittleO_log_rpow_rpow_atTop β (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Filter.tendsto_atTop]
  intro M
  have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h1.and (eventually_ge_atTop (3 : ℝ)))).and (h2.eventually (eventually_ge_atTop M))
  filter_upwards [hev] with x ⟨⟨ho, hx3r⟩, hxM⟩
  simp only [Function.comp] at hxM
  have hxpos : 0 < (x : ℝ) := by linarith only [hx3r]
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith only [hx3r])
  have hLβpos : 0 < Real.log (x : ℝ) ^ β := Real.rpow_pos_of_pos hLpos β
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLβpos.le,
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at ho
  rw [le_div_iff₀ hLβpos]
  have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  by_cases hM0 : 0 ≤ M
  · have hmul := mul_le_mul hxM ho hLβpos.le (Real.rpow_nonneg hxpos.le _)
    linarith only [hmul, hsplit]
  · have hnp : M * Real.log (x : ℝ) ^ β ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) hLβpos.le
    linarith only [hnp, hxpos]

/-! ### 2. Step 1 (`slice_A1_log`): black-box `Prop118Stmt` for `h ≤ Hc * L2` -/

theorem slice_A1_log (b : ℤ) (hb : b ≠ 0) (_hbe : Even b) (Hc : ℝ) (hHc : 0 ≤ Hc) :
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
          WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) - MSlice lam η b x k h i|
        ≤ ε * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  set κ : ℝ := R * Real.log (2 * R + 1) with hκdef
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  set β : ℝ := Hc * Real.log (P : ℝ) with hβdef
  have hβ0 : 0 ≤ β := mul_nonneg hHc (Real.log_nonneg (by exact_mod_cast hP1))
  obtain ⟨k, hk, h118k⟩ := KcSatheShift.prop118_shift_proof (κ + β + 2) (by linarith)
  refine ⟨k, hk, fun η hη hη4 lam hl hl8 ε hε => ?_⟩
  obtain ⟨C, hC, xp, hxp⟩ := h118k b hb η hη (by linarith) lam hl hl8
  obtain ⟨xs, hxs⟩ := sb_small b' (1 / 2) (by norm_num)
  have hSpos : 0 < Sb b' := Sb_pos b'
  obtain ⟨xl, hxl⟩ := ev_logpow_small k (ε * Sb b' / C) (by positivity)
  refine ⟨max (max xp xs) xl, ?_⟩
  intro x hx h i hbox
  have hxp' : xp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxs' : xs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxl' : xl ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hL2one, hsb⟩ := hxs x hxs'
  obtain ⟨hL1, hLk⟩ := hxl x hxl'
  set L := Real.log (x : ℝ) with hL
  set L2 := Real.log L with hL2
  have hL0 : 0 < L := by linarith
  have hBL : (BOf x : ℝ) ≤ L2 := BOf_le x hL1
  have hcard := card_chains_le k (BOf x) L2 hBL
  have hPhL : (P : ℝ) ^ h ≤ L ^ β := Ph_le_L_rpow hP1 hL0 hbox.2.2.1
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos (by exact_mod_cast hP1) h
  have hLβpos : 0 < L ^ β := Real.rpow_pos_of_pos hL0 β
  set Qp : ℝ := L ^ (-κ) with hQp
  have hQppos : 0 < Qp := Real.rpow_pos_of_pos hL0 _
  have hpow : L ^ (-(κ + β + 2)) = Qp / (L ^ 2 * L ^ β) := by
    have hsplit : -(κ + β + 2) = -κ + (-β + -(2 : ℝ)) := by ring
    rw [hsplit, Real.rpow_add hL0, Real.rpow_add hL0, hQp, Real.rpow_neg hL0.le β,
      Real.rpow_neg hL0.le (2 : ℝ), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hchain : ∀ J ∈ chains k (BOf x),
      |lhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J) -
        rhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J)|
        ≤ C * (x : ℝ) * (Qp / (L ^ 2 * L ^ β)) := by
    intro J hJ
    have h1 := hxp x hxp' J hJ (cSlice b (lam0Of x) (BOf x) k h i J)
      (fun d => cSlice_abs_le b (lam0Of x) (BOf x) k h i J d)
      (fun d hd => cSlice_coprime hb (lam0Of x) (BOf x) k h i J d hd)
    rwa [hpow] at h1
  have hdiff : |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
        WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) - MSlice lam η b x k h i|
      ≤ ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (Qp / (L ^ 2 * L ^ β))) := by
    rw [sum_lhs_slice, MSlice, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hchain) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hdiff ?_
  have hm : L2 / 2 ≤ mb b' x := by unfold mb; rw [← hL, ← hL2]; linarith
  have hHL := HL_lower b' R hR x i hL0 hL2one hbox.2.1 hbox.2.2.2.2 hm
  have hkey : ((chains k (BOf x)).card : ℝ) * C ≤ ε * Sb b' * L := by
    have h1 : L2 ^ k * C ≤ (ε * Sb b' / C * L) * C := mul_le_mul_of_nonneg_right hLk hC.le
    have h2 : (ε * Sb b' / C * L) * C = ε * Sb b' * L := by field_simp
    have h3 : ((chains k (BOf x)).card : ℝ) * C ≤ L2 ^ k * C :=
      mul_le_mul_of_nonneg_right hcard hC.le
    linarith
  have hdiv_Ph : (1 : ℝ) / L ^ β ≤ 1 / (P : ℝ) ^ h := one_div_le_one_div_of_le hPhpos hPhL
  have hHL_div : Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h) ≤ HL b' x i / (P : ℝ) ^ h := by
    rw [show Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h) = (Sb b' * (x : ℝ) * Qp / L) / (P : ℝ) ^ h by ring]
    exact div_le_div_of_nonneg_right hHL hPhpos.le
  calc ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (Qp / (L ^ 2 * L ^ β)))
      = (((chains k (BOf x)).card : ℝ) * C) * ((x : ℝ) * Qp / (L ^ 2 * L ^ β)) := by ring
    _ ≤ (ε * Sb b' * L) * ((x : ℝ) * Qp / (L ^ 2 * L ^ β)) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = ε * (Sb b' * (x : ℝ) * Qp / L) * (1 / L ^ β) := by field_simp
    _ ≤ ε * (Sb b' * (x : ℝ) * Qp / L) * (1 / (P : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left hdiv_Ph (by positivity)
    _ = ε * (Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h)) := by ring
    _ ≤ ε * (HL b' x i / (P : ℝ) ^ h) := mul_le_mul_of_nonneg_left hHL_div hε.le

/-! ### 3. Step 4 (`slice_A5_log`): Selberg-Delange evaluation for `h ≤ Hc * L2` -/

private lemma a5_v_bounds {L L2 ℓ C_h R τ K1 ε Mv u hlogP : ℝ}
    (hL0 : 0 < L) (hL21 : 1 ≤ L2) (hR : 0 < R) (hτ0 : 0 < τ) (hε : 0 < ε) (hK0 : 0 < K1)
    (_hMv0 : 0 < Mv) (hL_4ℓ : 4 * ℓ / τ ≤ L) (hL_12R : 12 * R * ℓ ≤ L)
    (hL_16K : 16 * K1 * (8 + 18 * R) * ℓ / ε ≤ L)
    (hMv_4Ch : 4 * C_h / τ ≤ Mv) (hMv_12R : 12 * R * C_h ≤ Mv)
    (hMv_16K : 16 * K1 * (8 + 18 * R) * C_h / ε ≤ Mv)
    (hMv_L2 : Mv * L2 ≤ L) (hu_abs : |u| ≤ ℓ) (hhlogP0 : 0 ≤ hlogP)
    (hhlogP : hlogP ≤ C_h * L2) :
    let v := (u - hlogP) / L
    |v| ≤ τ / 2 ∧ 3 * R * |v| ≤ 1 / 2 ∧
      K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) ≤ ε / 8 := by
  intro v
  have hL2pos : 0 < L2 := by linarith only [hL21]
  have hv_abs : |v| ≤ ℓ / L + C_h * L2 / L := by
    rw [show v = (u - hlogP) / L from rfl, abs_div, abs_of_pos hL0, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have h1 : |u - hlogP| ≤ |u| + |hlogP| := abs_sub _ _
    rw [abs_of_nonneg hhlogP0] at h1
    linarith only [h1, hu_abs, hhlogP]
  have hℓ1 : ℓ / L ≤ τ / 4 := by
    rw [div_le_iff₀ hL0]; linarith only [(div_le_iff₀ hτ0).mp hL_4ℓ]
  have hCh1 : C_h * L2 / L ≤ τ / 4 := by
    rw [div_le_iff₀ hL0]
    have h2 := (div_le_iff₀ hτ0).mp hMv_4Ch
    have h3 := mul_le_mul_of_nonneg_right h2 hL2pos.le
    have h4 : Mv * τ * L2 = τ * (Mv * L2) := by ring
    have h5 := mul_le_mul_of_nonneg_left hMv_L2 hτ0.le
    linarith only [h3, h4, h5]
  have hℓ2 : 3 * R * (ℓ / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith only [hL_12R]
  have hCh2 : 3 * R * (C_h * L2 / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have h2 := mul_le_mul_of_nonneg_right hMv_12R hL2pos.le
    linarith only [h2, hMv_L2]
  have hℓ3 : K1 * (8 + 18 * R) * (ℓ / L) ≤ ε / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith only [(div_le_iff₀ hε).mp hL_16K]
  have hCh3 : K1 * (8 + 18 * R) * (C_h * L2 / L) ≤ ε / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have h2 := (div_le_iff₀ hε).mp hMv_16K
    have h3 := mul_le_mul_of_nonneg_right h2 hL2pos.le
    have h4 : Mv * ε * L2 = ε * (Mv * L2) := by ring
    have h5 := mul_le_mul_of_nonneg_left hMv_L2 hε.le
    linarith only [h3, h4, h5]
  refine ⟨by linarith only [hv_abs, hℓ1, hCh1], ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hv_abs (show 0 ≤ 3 * R by linarith only [hR])
    linarith only [h1, hℓ2, hCh2]
  · have h' := mul_le_mul_of_nonneg_left hv_abs (by positivity : (0 : ℝ) ≤ K1 * (8 + 18 * R))
    have e : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) = K1 * (8 + 18 * R) * |v| := by ring
    rw [e]; linarith only [h', hℓ3, hCh3]

private lemma slice_A5_endpoint_log {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {η ε Hc : ℝ}
    (hη : 0 < η) (hε : 0 < ε)
    {K1 C X0 Q' τ ℓ C_h B_abs Mv : ℝ} (hK1 : 1 ≤ K1) (hC : 0 < C)
    (hQ'0 : 0 < Q') (hQg : Q' ≤ (R_of b + (R_of b + (pR (R_of b) : ℝ)) / 2) / 2)
    (hQq : Q' ≤ Rq false (R_of b)) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hRQ : R_of b ≤ Q' * (1 - 2 * τ))
    (hℓdef : ℓ = Real.log (2 / η)) (hlog2_le_ℓ : Real.log 2 ≤ ℓ)
    (hChdef : C_h = Hc * Real.log (Pb b : ℝ)) (hMv0 : 0 < Mv)
    (hEul : (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ Rq false (R_of b) →
        Tendsto (fun y => GpSel false (b * (Pb b : ℤ)) ξ y) atTop
          (nhds (Glim false (b * (Pb b : ℤ)) ξ)) ∧
        1 / K1 ≤ Afun false (b * (Pb b : ℤ)) ξ ∧ Afun false (b * (Pb b : ℤ)) ξ ≤ K1) ∧
      ∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ Rq false (R_of b) → 0 ≤ ξ' → ξ' ≤ Rq false (R_of b) →
        |Afun false (b * (Pb b : ℤ)) ξ - Afun false (b * (Pb b : ℤ)) ξ'| ≤ K1 * |ξ - ξ'|)
    (hSD : ∀ X : ℝ, X0 ≤ X → ∀ b0 : ℤ, b0 ≠ 0 → (Int.natAbs b0 : ℝ) ≤ X ^ 2 →
      ∀ (flat : Bool) (r : ℕ),
        (flat = false → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R_of b → (p : ℤ) ∣ b0) ∧
          (r : ℝ) ≤ (R_of b + (R_of b + (pR (R_of b) : ℝ)) / 2) / 2 *
            (Real.log (Real.log X) - KcSatheShift.sb b0)) →
        (flat = true → (r : ℝ) ≤ (R_of b + (R_of b + 1)) / 2 *
          (Real.log (Real.log X) - KcSatheShift.sb b0)) →
        ∃ G : ℝ, Tendsto (fun y => GpSel flat b0 ((r : ℝ) / (Real.log (Real.log X) - KcSatheShift.sb b0)) y)
            atTop (nhds G) ∧
          |SX flat b0 (r + 1 + varpi b0) X - mainX b0 r X *
            (Real.exp (KcSatheShift.sb b0 * ((r : ℝ) / (Real.log (Real.log X) - KcSatheShift.sb b0))) *
              G / Real.Gamma (1 + (r : ℝ) / (Real.log (Real.log X) - KcSatheShift.sb b0)))| ≤
          C * mainX b0 r X * ((r : ℝ) + 1) / (Real.log (Real.log X) - KcSatheShift.sb b0) ^ 2)
    {x h i : ℕ} (hx4 : 4 ≤ x) (hbox : InSliceBoxLog b Hc x h i)
    (hL21 : 1 ≤ Real.log (Real.log (x : ℝ)))
    (hsτ : KcSatheShift.sb (b * (Pb b : ℤ)) ≤ τ * Real.log (Real.log (x : ℝ)))
    (hL_4ℓ : 4 * ℓ / τ ≤ Real.log (x : ℝ))
    (hL_12R : 12 * R_of b * ℓ ≤ Real.log (x : ℝ))
    (hL_16K : 16 * K1 * (8 + 18 * R_of b) * ℓ / ε ≤ Real.log (x : ℝ))
    (hL2_256 : 256 * C * (R_of b + 1) / ε ≤ Real.log (Real.log (x : ℝ)))
    (hMv_4Ch : 4 * C_h / τ ≤ Mv) (hMv_12R : 12 * R_of b * C_h ≤ Mv)
    (hMv_16K : 16 * K1 * (8 + 18 * R_of b) * C_h / ε ≤ Mv)
    (hMv_L2 : Mv * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ))
    (hxh_8K : 8 * K1 * B_abs / ε ≤ (x : ℝ) / (Pb b : ℝ) ^ h)
    {X c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hX0 : X0 ≤ X)
    (hb'X2 : (Int.natAbs (b * (Pb b : ℤ)) : ℝ) ≤ X ^ 2) (hXp : 0 < X)
    (hXlo : η / 2 ≤ X / ((x : ℝ) / (Pb b : ℝ) ^ h))
    (hXhi : X / ((x : ℝ) / (Pb b : ℝ) ^ h) ≤ 2)
    (hXc : |X / ((x : ℝ) / (Pb b : ℝ) ^ h) - c| ≤ B_abs / ((x : ℝ) / (Pb b : ℝ) ^ h)) :
    |Sb (b * (Pb b : ℤ)) * SX false (b * (Pb b : ℤ)) (i + 1) X -
        c * Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
      (ε / 2) * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hPpos h
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  set s := KcSatheShift.sb b'
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hs0 : 0 ≤ s := sb_nonneg b'
  set xh : ℝ := (x : ℝ) / (P : ℝ) ^ h
  have hxh_pos : 0 < xh := div_pos hx0 hPhpos
  have hmb : mb b' x = L2 - s := rfl
  have hm0 : 0 < L2 - s := by
    have h1 : τ * L2 ≤ (1 / 4) * L2 := mul_le_mul_of_nonneg_right hτ1 (by linarith only [hL21])
    linarith only [hL21, hsτ, h1]
  have hrR : (i : ℝ) ≤ R * L2 := hbox.2.2.2.2
  set α : ℝ := (i : ℝ) / mb b' x
  have hα0 : 0 ≤ α := by rw [show α = (i : ℝ) / mb b' x from rfl, hmb]; exact div_nonneg (Nat.cast_nonneg i) hm0.le
  have hαQ : α ≤ Q' := by
    rw [show α = (i : ℝ) / mb b' x from rfl, hmb, div_le_iff₀ hm0]
    have h1 : (1 - 2 * τ) * L2 ≤ L2 - s := by
      have : 0 ≤ τ * L2 := mul_nonneg hτ0.le (by linarith only [hL21])
      linarith only [hsτ, this]
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith only [hL21])
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * (L2 - s) := mul_le_mul_of_nonneg_left h1 hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith only [hrR, h2, h3, e]
  have hHLh0 : 0 ≤ HL b' x i / (P : ℝ) ^ h := by
    refine div_nonneg ?_ hPhpos.le
    unfold HL Hstar
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Sb_nonneg b') hx0.le)
      (by rw [hmb]; exact pow_nonneg hm0.le i)) (by positivity)) hL0.le
  have hK0 : 0 < K1 := by linarith only [hK1]
  have hhlogP0 : 0 ≤ (h : ℝ) * Real.log (P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg h) (Real.log_nonneg (by exact_mod_cast hP1))
  have hhlogP : (h : ℝ) * Real.log (P : ℝ) ≤ C_h * L2 := by
    rw [hChdef]
    calc (h : ℝ) * Real.log (P : ℝ)
        ≤ (Hc * L2) * Real.log (P : ℝ) :=
          mul_le_mul_of_nonneg_right hbox.2.2.1 (Real.log_nonneg (by exact_mod_cast hP1))
      _ = Hc * Real.log (P : ℝ) * L2 := by ring
  set P1 := X / xh
  have hP0 : 0 < P1 := div_pos hXp hxh_pos
  set u := Real.log P1
  have hu_abs : |u| ≤ ℓ := by
    rw [abs_le]
    refine ⟨?_, le_trans (Real.log_le_log hP0 hXhi) hlog2_le_ℓ⟩
    rw [show u = Real.log P1 from rfl, hℓdef, ← Real.log_inv]
    have : (2 / η)⁻¹ = η / 2 := by field_simp
    rw [this]; exact Real.log_le_log (by positivity) hXlo
  set v := (u - (h : ℝ) * Real.log (P : ℝ)) / L
  obtain ⟨hv_τ, hRv, he2⟩ := a5_v_bounds hL0 hL21 hR hτ0 hε hK0 hMv0 hL_4ℓ hL_12R hL_16K
    hMv_4Ch hMv_12R hMv_16K hMv_L2 hu_abs hhlogP0 hhlogP
  obtain ⟨hmX1, _, hρc, _, hρ8, hαX, hEbd⟩ :=
    ratio_est_two_sided (L2 := L2) (s := s) (v := v) (P1 := P1) (R := R) (τ := τ) (c := c)
      (δ0 := B_abs / xh) i hL21 hτ0.le hτ1 hs0 hsτ hv_τ hR hRv hrR hP0 hXhi hXc
  have hXeq : X = xh * P1 := by dsimp only [P1]; field_simp
  have hLX : Real.log X = L * (1 + v) := by
    rw [hXeq, show xh = (x : ℝ) / (P : ℝ) ^ h from rfl,
      Real.log_mul (div_pos hx0 hPhpos).ne' hP0.ne',
      Real.log_div hx0.ne' hPhpos.ne', Real.log_pow]
    dsimp only [v, u, L]
    have hLne : Real.log (x : ℝ) ≠ 0 := hL0.ne'
    field_simp [hLne]; ring
  have h1v : 0 < 1 + v := by linarith only [(abs_le.mp hv_τ).1, hτ1]
  have hLLX : Real.log (Real.log X) = L2 + Real.log (1 + v) := by
    rw [hLX, Real.log_mul hL0.ne' h1v.ne']
  set mX := L2 + Real.log (1 + v) - s
  have hmXe : Real.log (Real.log X) - KcSatheShift.sb b' = mX := by rw [hLLX]
  have hmXp : 0 < mX := by
    have : 0 < (1 - 2 * τ) * L2 := mul_pos (by linarith only [hτ1]) (by linarith only [hL21])
    linarith only [hmX1, this]
  have hrX : (i : ℝ) ≤ Q' * mX := by
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith only [hL21])
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * mX := mul_le_mul_of_nonneg_left hmX1 hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith only [hrR, h2, h3, e]
  obtain ⟨G, hG1, hG2⟩ := hSD X hX0 b' hb' hb'X2 false i
    (fun _ => ⟨RCond_dvd hRC, by rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQg hmXp.le)⟩)
    (fun h => by cases h)
  rw [hmXe, varpi_eq_zero_of_even hbe', add_zero] at hG2
  rw [hmXe] at hG1
  set αX : ℝ := (i : ℝ) / mX
  have hαX0 : 0 ≤ αX := div_nonneg (Nat.cast_nonneg i) hmXp.le
  have hαXQ : αX ≤ Q' := by dsimp only [αX]; rw [div_le_iff₀ hmXp]; exact hrX
  obtain ⟨hT, hAXlo, hAXhi⟩ := hEul.1 αX hαX0 (hαXQ.trans hQq)
  have hGeq : G = Glim false b' αX := tendsto_nhds_unique hG1 hT
  have hAX : Real.exp (KcSatheShift.sb b' * αX) * G / Real.Gamma (1 + αX) = Afun false b' αX := by
    rw [hGeq]; rfl
  rw [hAX] at hG2
  have hLip' : |Afun false b' αX - Afun false b' α| ≤ K1 * (6 * R * |v|) :=
    (hEul.2 αX α hαX0 (hαXQ.trans hQq) hα0 (hαQ.trans hQq)).trans
      (mul_le_mul_of_nonneg_left (by exact hαX) hK0.le)
  have hmain : Sb b' * mainX b' i X =
      (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (HL b' x i / (P : ℝ) ^ h) := by
    unfold mainX HL Hstar
    rw [hmXe, hLX, hmb, div_pow, hXeq]
    dsimp only [L, xh]
    have hLne : Real.log (x : ℝ) ≠ 0 := hL0.ne'
    have hvne : 1 + v ≠ 0 := h1v.ne'
    have hmne : (L2 - s) ^ i ≠ 0 := pow_ne_zero _ hm0.ne'
    have hPhne : (P : ℝ) ^ h ≠ 0 := hPhpos.ne'
    field_simp
  have hSDf : |SX false b' (i + 1) X - mainX b' i X * Afun false b' αX| ≤
      C * mainX b' i X * (((i : ℝ) + 1) / mX ^ 2) := by
    rw [← mul_div_assoc]; exact hG2
  have hcore := perX_core (Sst := Sb b') (A := Afun false b' α) (c := c) (Sb_nonneg b') hHLh0
    (le_trans (by positivity) hAXlo) hAXhi hc0 hc1 hmain hSDf hρc hLip' hK0.le (by positivity)
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hHLh0)
  have e1 : K1 * (B_abs / xh) ≤ ε / 8 := by
    have h' := (div_le_iff₀ hε).mp hxh_8K
    rw [← mul_div_assoc, div_le_iff₀ hxh_pos]; linarith only [h']
  have e3 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (((i : ℝ) + 1) / mX ^ 2) ≤ ε / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hρ8 hC.le
    have h2 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (((i : ℝ) + 1) / mX ^ 2) ≤
        C * 8 * (4 * (R + 1) / L2) := mul_le_mul h1 hEbd (by positivity) (by positivity)
    have h3 : C * 8 * (4 * (R + 1) / L2) ≤ ε / 8 := by
      have h' := (div_le_iff₀ hε).mp hL2_256
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hL21])]; linarith only [h']
    linarith only [h2, h3]
  have e4 : K1 * (B_abs / xh + (8 + 12 * R) * |v|) =
      K1 * (B_abs / xh) + K1 * ((8 + 12 * R) * |v|) := by ring
  rw [e4]; linarith only [e1, he2, e3, hε]

private lemma a5_endpoints_geom {b : ℤ} (hb : b ≠ 0) {η X0 : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) {x h : ℕ} (hx0 : 0 < (x : ℝ))
    (hPhpos : 0 < (Pb b : ℝ) ^ h) (hPh1 : (1 : ℝ) ≤ (Pb b : ℝ) ^ h)
    {xh : ℝ} (hxhdef : xh = (x : ℝ) / (Pb b : ℝ) ^ h)
    (hxh_ge4 : 4 ≤ xh)
    (hN1 : 2 * (|X0| + ((Int.natAbs b : ℝ) + 2) + 2) ≤ xh * η)
    (hN2 : 4 * ((Int.natAbs b : ℝ) + 2) ≤ xh * η)
    (hN3 : 4 * ((Int.natAbs (b * (Pb b : ℤ)) : ℝ) + 1) ≤ xh * η ^ 2) :
    let P := Pb b
    let b' := b * (P : ℤ)
    let B_abs : ℝ := (Int.natAbs b : ℝ) + 2
    let X1 : ℝ := ((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h
    let X0_pt : ℝ := ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) - 1 : ℕ) : ℝ)
    ((Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ η * (x : ℝ)) ∧
    (X0 ≤ X1 ∧ (Int.natAbs b' : ℝ) ≤ X1 ^ 2 ∧ 0 < X1 ∧ η / 2 ≤ X1 / xh ∧
      X1 / xh ≤ 2 ∧ |X1 / xh - 1| ≤ B_abs / xh) ∧
    (X0 ≤ X0_pt ∧ (Int.natAbs b' : ℝ) ≤ X0_pt ^ 2 ∧ 0 < X0_pt ∧ η / 2 ≤ X0_pt / xh ∧
      X0_pt / xh ≤ 2 ∧ |X0_pt / xh - η| ≤ B_abs / xh) := by
  intro P b' B_abs X1 X0_pt
  have hxh_pos : 0 < xh := by linarith only [hxh_ge4]
  have hBabs_pos : 0 < B_abs := by dsimp only [B_abs]; positivity
  have hb_abs : |(b : ℝ)| = (Int.natAbs b : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by linarith only [(abs_le.mp hb_abs.le).2]
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_abs.le).1]
  have hηx_big : (Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ η * (x : ℝ) := by
    have h1 : B_abs ≤ η * xh := by dsimp only [B_abs]; linarith only [hN2, hBabs_pos]
    have h2 : B_abs * (P : ℝ) ^ h ≤ η * (x : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hPhpos.le
      rw [hxhdef, mul_div_assoc', div_mul_cancel₀ _ hPhpos.ne'] at this
      exact this
    have h3 : (Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ B_abs * (P : ℝ) ^ h := by
      dsimp only [B_abs]; nlinarith only [hPh1, Nat.cast_nonneg (α := ℝ) (Int.natAbs b)]
    linarith only [h2, h3]
  have hsq : ∀ X : ℝ, η * xh / 2 ≤ X → (Int.natAbs b' : ℝ) ≤ X ^ 2 := by
    intro X hX
    have h1 := pow_le_pow_left₀ (by positivity) hX 2
    have h2 : (η * xh / 2) ^ 2 = (xh * η ^ 2) * xh / 4 := by ring
    have h3 : 4 * ((Int.natAbs b' : ℝ) + 1) * xh ≤ (xh * η ^ 2) * xh :=
      mul_le_mul_of_nonneg_right hN3 hxh_pos.le
    nlinarith only [h1, h2, h3, hxh_ge4, Nat.cast_nonneg (α := ℝ) (Int.natAbs b')]
  have hlo_ge2 : 2 ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h := by
    rw [le_div_iff₀ hPhpos]; linarith only [hηx_big, hb_le]
  have hc1 : 1 ≤ Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith only [hlo_ge2])))
  have hacast : X0_pt = ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) : ℕ) : ℝ) - 1 := by
    dsimp only [X0_pt]; rw [Nat.cast_sub hc1]; simp
  have ha1 : X0_pt ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h := by
    have := Nat.ceil_lt_add_one (by linarith only [hlo_ge2] : 0 ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h)
    linarith only [hacast, this]
  have ha2 : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h - 1 ≤ X0_pt := by
    have := Nat.le_ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h)
    linarith only [hacast, this]
  have hb_div : |(b : ℝ)| / (P : ℝ) ^ h ≤ (Int.natAbs b : ℝ) := by
    rw [hb_abs]; exact div_le_self (Nat.cast_nonneg _) hPh1
  have hb_div_le : (b : ℝ) / (P : ℝ) ^ h ≤ (Int.natAbs b : ℝ) :=
    (div_le_div_of_nonneg_right hb_le hPhpos.le).trans (div_le_self (Nat.cast_nonneg _) hPh1)
  have hb_div_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) / (P : ℝ) ^ h := by
    have h1 : -(Int.natAbs b : ℝ) ≤ -(Int.natAbs b : ℝ) / (P : ℝ) ^ h := by
      rw [neg_div]; exact neg_le_neg (div_le_self (Nat.cast_nonneg _) hPh1)
    exact h1.trans (div_le_div_of_nonneg_right hb_ge hPhpos.le)
  have hηxh_eq : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h = η * xh - (b : ℝ) / (P : ℝ) ^ h := by
    rw [hxhdef]; ring
  have hX1_eq : X1 = xh - (b : ℝ) / (P : ℝ) ^ h := by dsimp only [X1]; rw [hxhdef]; ring
  have hηxh_le : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
  have hX0_lo : η * xh / 2 ≤ X0_pt := by linarith only [ha2, hηxh_eq, hb_div_le, hN2]
  have hX1_lo : η * xh / 2 ≤ X1 := by linarith only [hX1_eq, hb_div_le, hN2, hηxh_le]
  have hX0_abs := le_abs_self X0
  have hX1_c : |X1 / xh - 1| ≤ B_abs / xh := by
    have heq : X1 / xh - 1 = -((b : ℝ) / (P : ℝ) ^ h) / xh := by
      dsimp only [X1, P]; rw [hxhdef]; field_simp [hPhpos.ne', hx0.ne']; ring
    rw [heq, abs_div, abs_neg, abs_div, abs_of_pos hxh_pos, abs_of_pos hPhpos]
    exact div_le_div_of_nonneg_right (by dsimp only [B_abs]; linarith only [hb_div]) hxh_pos.le
  have hX0_c : |X0_pt / xh - η| ≤ B_abs / xh := by
    have heq : X0_pt / xh - η = (X0_pt - η * xh) / xh := by field_simp [hxh_pos.ne']
    rw [heq, abs_div, abs_of_pos hxh_pos]
    refine div_le_div_of_nonneg_right ?_ hxh_pos.le
    have h2 : |(b : ℝ) / (P : ℝ) ^ h| ≤ (Int.natAbs b : ℝ) := by
      rw [abs_div, abs_of_pos hPhpos]; exact hb_div
    have h2' := abs_le.mp h2
    rw [abs_le]; constructor <;> dsimp only [B_abs] <;>
      linarith only [ha1, ha2, hηxh_eq, h2'.1, h2'.2]
  refine ⟨hηx_big,
    ⟨by linarith only [hX0_abs, hN1, hX1_lo, hBabs_pos], hsq X1 hX1_lo,
      lt_of_lt_of_le (by positivity) hX1_lo,
      by rw [le_div_iff₀ hxh_pos]; linarith only [hX1_lo],
      by rw [div_le_iff₀ hxh_pos]; linarith only [hX1_eq, hb_div_ge, hN2, hηxh_le], hX1_c⟩,
    ⟨by linarith only [hX0_abs, hN1, hX0_lo, hBabs_pos], hsq X0_pt hX0_lo,
      lt_of_lt_of_le (by positivity) hX0_lo,
      by rw [le_div_iff₀ hxh_pos]; linarith only [hX0_lo],
      by rw [div_le_iff₀ hxh_pos]; linarith only [ha1, hηxh_eq, hb_div_ge, hN2, hηxh_le], hX0_c⟩⟩

theorem slice_A5_log (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (Hc : ℝ) (hHc : 0 ≤ Hc)
    (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      |SSlice η b x h i -
          (1 - η) * Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
            (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
        ε * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  obtain ⟨C, hC, X0, hSD⟩ := SD_apply R hR
  have hpR := lt_pR R
  set Q' : ℝ := min (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4)
  have hQ' : R < Q' := lt_min (by linarith only) (by linarith only [hpR])
  have hQ'0 : 0 < Q' := by linarith only [hR, hQ']
  have hQg : Q' ≤ (R + (R + (pR R : ℝ)) / 2) / 2 := by
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4); linarith only [this]
  have hQq : Q' ≤ Rq false R := by
    simp only [Rq, Bool.false_eq_true, ↓reduceIte]
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4)
    linarith only [this, hpR]
  set τ : ℝ := min (1 / 4) ((Q' - R) / (2 * Q'))
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos (by linarith only [hQ']) (by linarith only [hQ'0]))
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have hRQ : R ≤ Q' * (1 - 2 * τ) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 4) ((Q' - R) / (2 * Q')))
      (show 0 ≤ 2 * Q' by linarith only [hQ'0])
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    linarith only [h1]
  set ℓ : ℝ := Real.log (2 / η)
  have hlog2_le_ℓ : Real.log 2 ≤ ℓ :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη]; linarith only [hη, hη4])
  set C_h : ℝ := Hc * Real.log (P : ℝ)
  set B_abs : ℝ := (Int.natAbs b : ℝ) + 2
  set Λ : ℝ := max 1 (max (4 * ℓ / τ) (max (12 * R * ℓ) (16 * K1 * (8 + 18 * R) * ℓ / ε)))
  set Λ2 : ℝ := max 1 (256 * C * (R + 1) / ε)
  set Mv : ℝ := max (4 * C_h / τ) (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε)) + 1
  have hMv0 : 0 < Mv := by
    have hCh0 : 0 ≤ C_h := mul_nonneg hHc (Real.log_nonneg (by exact_mod_cast hP1))
    have h1 : 0 ≤ 4 * C_h / τ := div_nonneg (by linarith only [hCh0]) hτ0.le
    have h2 := le_max_left (4 * C_h / τ) (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε))
    linarith only [h1, h2]
  obtain ⟨x1, hx1⟩ := sb_small b' τ hτ0
  obtain ⟨x2, hx2⟩ := ev_log_ge Λ
  obtain ⟨x3, hx3⟩ := ev_log2_ge Λ2
  obtain ⟨x4, hx4⟩ := ev_logpow_small 1 (1 / Mv) (by positivity)
  set Nc : ℝ := max 4 (max (8 * K1 * B_abs / ε)
    (max (2 * (|X0| + B_abs + 2) / η) (max (4 * B_abs / η) (4 * ((Int.natAbs b' : ℝ) + 1) / η ^ 2))))
  obtain ⟨x6, hx6⟩ := eventually_atTop.mp ((tendsto_id_div_log_rpow C_h).eventually (eventually_ge_atTop Nc))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max x6 4), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx4_nat : 4 ≤ x := by omega
  obtain ⟨hL21, hsτ⟩ := hx1 x hx1'
  have hLΛ : Λ ≤ Real.log (x : ℝ) := hx2 x hx2'
  have hL2Λ : Λ2 ≤ Real.log (Real.log (x : ℝ)) := hx3 x hx3'
  obtain ⟨_, hL2_le⟩ := hx4 x hx4'
  have hxdivN : Nc ≤ (x : ℝ) / Real.log (x : ℝ) ^ C_h := hx6 x hx6'
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPhL : (P : ℝ) ^ h ≤ Real.log (x : ℝ) ^ C_h := Ph_le_L_rpow hP1 hL0 hbox.2.2.1
  set xh : ℝ := (x : ℝ) / (P : ℝ) ^ h
  have hxh_ge_N : Nc ≤ xh :=
    hxdivN.trans (div_le_div_of_nonneg_left hx0.le hPhpos hPhL)
  have hMv_L2 : Mv * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
    rw [pow_one] at hL2_le
    have h2 := mul_le_mul_of_nonneg_left hL2_le hMv0.le
    rw [show Mv * (1 / Mv * Real.log (x : ℝ)) = Real.log (x : ℝ) by field_simp] at h2
    exact h2
  have hL_4ℓ : 4 * ℓ / τ ≤ Real.log (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLΛ
  have hL_12R : 12 * R * ℓ ≤ Real.log (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLΛ
  have hL_16K : 16 * K1 * (8 + 18 * R) * ℓ / ε ≤ Real.log (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLΛ
  have hL2_256 : 256 * C * (R + 1) / ε ≤ Real.log (Real.log (x : ℝ)) :=
    le_trans (le_max_right _ _) hL2Λ
  have hMv_4Ch : 4 * C_h / τ ≤ Mv := by
    have := le_max_left (4 * C_h / τ) (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε))
    linarith only [this]
  have hMv_12R : 12 * R * C_h ≤ Mv := by
    have := le_trans (le_max_left _ _) (le_max_right (4 * C_h / τ)
      (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε)))
    linarith only [this]
  have hMv_16K : 16 * K1 * (8 + 18 * R) * C_h / ε ≤ Mv := by
    have := le_trans (le_max_right _ _) (le_max_right (4 * C_h / τ)
      (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε)))
    linarith only [this]
  have hxh_8K : 8 * K1 * B_abs / ε ≤ xh :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxh_ge_N
  have hN1 : 2 * (|X0| + B_abs + 2) ≤ xh * η :=
    (div_le_iff₀ hη).mp (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxh_ge_N)
  have hN2 : 4 * B_abs ≤ xh * η :=
    (div_le_iff₀ hη).mp (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxh_ge_N)
  have hN3 : 4 * ((Int.natAbs b' : ℝ) + 1) ≤ xh * η ^ 2 :=
    (div_le_iff₀ (by positivity)).mp (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxh_ge_N)
  obtain ⟨hηx_big, ⟨hX1_X0, hX1_sq, hX1_pos, hX1_lo', hX1_hi, hX1_c⟩,
      ⟨hX0_X0, hX0_sq, hX0_pos, hX0_lo', hX0_hi, hX0_c⟩⟩ :=
    a5_endpoints_geom hb hη hη4 hx0 hPhpos hPh1 rfl (le_trans (le_max_left _ _) hxh_ge_N) hN1 hN2 hN3
  have hk1 := slice_A5_endpoint_log hb hbe hη hε hK1 hC hQ'0 hQg hQq hτ0 hτ1 hRQ rfl
    hlog2_le_ℓ rfl hMv0 (hE' false b' hb' hRC) hSD hx4_nat hbox hL21 hsτ
    hL_4ℓ hL_12R hL_16K hL2_256 hMv_4Ch hMv_12R hMv_16K hMv_L2 hxh_8K
    zero_le_one le_rfl hX1_X0 hX1_sq hX1_pos hX1_lo' hX1_hi hX1_c
  have hk0 := slice_A5_endpoint_log hb hbe hη hε hK1 hC hQ'0 hQg hQq hτ0 hτ1 hRQ rfl
    hlog2_le_ℓ rfl hMv0 (hE' false b' hb' hRC) hSD hx4_nat hbox hL21 hsτ
    hL_4ℓ hL_12R hL_16K hL2_256 hMv_4Ch hMv_12R hMv_16K hMv_L2 hxh_8K
    hη.le (by linarith only [hη4]) hX0_X0 hX0_sq hX0_pos hX0_lo' hX0_hi hX0_c
  rw [SSlice_eq_SX_sub hη hη4 hb hηx_big, mul_sub]
  set X1 : ℝ := ((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h
  set X0_pt : ℝ := ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) - 1 : ℕ) : ℝ)
  have heq_sub :
      Sb b' * SX false b' (i + 1) X1 - Sb b' * SX false b' (i + 1) X0_pt -
        (1 - η) * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h) =
      (Sb b' * SX false b' (i + 1) X1 - 1 * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h)) -
      (Sb b' * SX false b' (i + 1) X0_pt - η * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h)) := by
    ring
  rw [heq_sub]
  exact (abs_sub _ _).trans (by linarith only [hk1, hk0])

end

end KcBeyondPb.SlicePeak
