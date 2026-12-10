import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.BeyondPbCltSliceMainPeakCore

-- Adapted from KcOmegaBeyondPbClt.SliceMainPeakCore by whyself.
namespace KcWide

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2U KcSatheShift.KOA5 KcBeyondPbClt.MainPeak
open scoped BigOperators Classical


lemma wide_log_pow {P x h : ℕ} (hP : 1 ≤ P) (hx : 1 < (x : ℝ)) (Hc : ℝ)
    (hh : (h : ℝ) ≤ Hc * Real.log (Real.log (x : ℝ))) :
    (P : ℝ) ^ h ≤ Real.log (x : ℝ) ^ (Hc * Real.log (P : ℝ)) := by
  have hp : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hL := Real.log_pos hx
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hp),
    Real.rpow_def_of_pos hL, Real.exp_le_exp]
  calc Real.log (P : ℝ) * (h : ℝ) ≤ Real.log (P : ℝ) * (Hc * Real.log (Real.log (x : ℝ))) :=
         mul_le_mul_of_nonneg_left hh (Real.log_nonneg hp)
    _ = _ := by ring

lemma wide_pow_small (P : ℕ) (hP : 1 ≤ P) (Hc a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → ∀ h : ℕ,
      (h : ℝ) ≤ Hc * Real.log (Real.log (x : ℝ)) → (P : ℝ)^h ≤ t * (x : ℝ)^a := by
  have he := (isLittleO_log_rpow_rpow_atTop (Hc * Real.log (P : ℝ)) ha).bound ht
  apply eventually_atTop.mp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 2] with x hx hx2
  have hx1 : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hx0 := zero_lt_one.trans hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_pos hx1).le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  exact fun h hh => (wide_log_pow hP hx1 Hc hh).trans hx

def WideBox (b : ℤ) (Hc : ℝ) (x h i : ℕ) : Prop :=
  let P : ℕ := Pb b
  let L2 : ℝ := Real.log (Real.log (x : ℝ))
  1 ≤ h ∧ 1 ≤ i ∧ (h : ℝ) ≤ Hc * L2 ∧
    (P : ℝ) / 2 * L2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ R_of b * L2


theorem wide_A1 (b : ℤ) (hb : b ≠ 0) (_hbe : Even b) (Hc : ℝ) (hHc : 0 ≤ Hc) :
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, WideBox b Hc x h i →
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
  let T : ℝ := Hc * Real.log (P : ℝ)
  have hT : 0 ≤ T := mul_nonneg hHc (Real.log_nonneg (by exact_mod_cast hP1))
  obtain ⟨k, hk, h118k⟩ := KcSatheShift.prop118_shift_proof (κ + (2 + T)) (by linarith)
  refine ⟨k, hk, fun η hη hη4 lam hl hl8 ε hε => ?_⟩
  obtain ⟨C, hC, xp, hxp⟩ := h118k b hb η hη (by linarith) lam hl hl8
  obtain ⟨xs, hxs⟩ := sb_small b' (1 / 2) (by norm_num)
  have hSpos : 0 < Sb b' := Sb_pos b'
  obtain ⟨xl, hxl⟩ := ev_logpow_small k (ε * Sb b' / C) (by positivity)
  let xP : ℕ := 4
  refine ⟨max (max xp xs) (max xl xP), ?_⟩
  intro x hx h i hbox
  have hxp' : xp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxs' : xs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxl' : xl ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxP' : xP ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hL2one, hsb⟩ := hxs x hxs'
  obtain ⟨hL1, hLk⟩ := hxl x hxl'
  have hx1 : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x from lt_of_lt_of_le (by decide : 1 < 4) hxP')
  set L := Real.log (x : ℝ) with hL
  set L2 := Real.log L with hL2
  have hL0 : 0 < L := by linarith
  have hBL : (BOf x : ℝ) ≤ L2 := BOf_le x hL1
  have hcard := card_chains_le k (BOf x) L2 hBL
  have hPhL : (P : ℝ) ^ h ≤ L ^ T := wide_log_pow hP1 hx1 Hc hbox.2.2.1
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos (by exact_mod_cast hP1) h
  set Qp : ℝ := L ^ (-κ) with hQp
  have hQppos : 0 < Qp := Real.rpow_pos_of_pos hL0 _
  have hpow : L ^ (-(κ + (2 + T))) = Qp / (L ^ 2 * L ^ T) := by
    rw [show -(κ + (2 + T)) = -κ + (-(2 : ℝ) + -T) by ring, Real.rpow_add hL0,
      Real.rpow_add hL0, Real.rpow_neg hL0.le (2 : ℝ), Real.rpow_neg hL0.le T, Real.rpow_two, hQp]
    ring
  have hchain : ∀ J ∈ chains k (BOf x),
      |lhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J) -
        rhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J)|
        ≤ C * (x : ℝ) * (Qp / (L ^ 2 * L ^ T)) := by
    intro J hJ
    have h1 := hxp x hxp' J hJ (cSlice b (lam0Of x) (BOf x) k h i J)
      (fun d => cSlice_abs_le b (lam0Of x) (BOf x) k h i J d)
      (fun d hd => cSlice_coprime hb (lam0Of x) (BOf x) k h i J d hd)
    rwa [hpow] at h1
  have hdiff : |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
        WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) - MSlice lam η b x k h i|
      ≤ ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (Qp / (L ^ 2 * L ^ T))) := by
    rw [sum_lhs_slice, MSlice, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hchain) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hdiff ?_
  have hm : L2 / 2 ≤ mb b' x := by unfold mb; rw [← hL, ← hL2]; linarith
  have hHL := HL_lower b' R hR x i hL0 hL2one hbox.2.1 hbox.2.2.2.2 hm
  have hkey : ((chains k (BOf x)).card : ℝ) * C ≤ ε * Sb b' * L := by
    have h1 : L2 ^ k * C ≤ (ε * Sb b' / C * L) * C :=
      mul_le_mul_of_nonneg_right hLk hC.le
    have h2 : (ε * Sb b' / C * L) * C = ε * Sb b' * L := by field_simp
    have h3 : ((chains k (BOf x)).card : ℝ) * C ≤ L2 ^ k * C :=
      mul_le_mul_of_nonneg_right hcard hC.le
    linarith
  have hdiv_Ph : (1 : ℝ) / L ^ T ≤ 1 / (P : ℝ) ^ h := one_div_le_one_div_of_le hPhpos hPhL
  have hHL_div : Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h) ≤ HL b' x i / (P : ℝ) ^ h := by
    rw [show Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h) = (Sb b' * (x : ℝ) * Qp / L) / (P : ℝ) ^ h by ring]
    exact div_le_div_of_nonneg_right hHL hPhpos.le
  calc ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (Qp / (L ^ 2 * L ^ T)))
      = (((chains k (BOf x)).card : ℝ) * C) * ((x : ℝ) * Qp / (L ^ 2 * L ^ T)) := by ring
    _ ≤ (ε * Sb b' * L) * ((x : ℝ) * Qp / (L ^ 2 * L ^ T)) := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = ε * (Sb b' * (x : ℝ) * Qp / L) * (1 / L ^ T) := by
        field_simp
    _ ≤ ε * (Sb b' * (x : ℝ) * Qp / L) * (1 / (P : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left hdiv_Ph (by positivity)
    _ = ε * (Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h)) := by ring
    _ ≤ ε * (HL b' x i / (P : ℝ) ^ h) := mul_le_mul_of_nonneg_left hHL_div hε.le

set_option maxHeartbeats 1200000 in
lemma wide_A5_endpoint {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {η ε Hc : ℝ}
    (hη : 0 < η) (_hη4 : η ≤ 1 / 4) (hε : 0 < ε) (_hHc : 0 ≤ Hc)
    {K1 C X0 Q' τ ℓ C_h B_abs Mv : ℝ} (hK1 : 1 ≤ K1) (hC : 0 < C)
    (_hQ' : R_of b < Q') (hQ'0 : 0 < Q') (hQg : Q' ≤ (R_of b + (R_of b + (pR (R_of b) : ℝ)) / 2) / 2)
    (hQq : Q' ≤ Rq false (R_of b)) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hRQ : R_of b ≤ Q' * (1 - 2 * τ))
    (hℓdef : ℓ = Real.log (2 / η)) (hlog2_le_ℓ : Real.log 2 ≤ ℓ)
    (hChdef : C_h = Hc * Real.log (Pb b : ℝ)) (_hBabs_pos : 0 < B_abs) (_hMv0 : 0 < Mv)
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
    {x h i : ℕ} (hx4 : 4 ≤ x) (hbox : WideBox b Hc x h i)
    (hL21 : 1 ≤ Real.log (Real.log (x : ℝ)))
    (hsτ : KcSatheShift.sb (b * (Pb b : ℤ)) ≤ τ * Real.log (Real.log (x : ℝ)))
    (hL_4ℓ : 4 * ℓ / τ ≤ Real.log (x : ℝ))
    (hL_12R : 12 * R_of b * ℓ ≤ Real.log (x : ℝ))
    (hL_16K : 16 * K1 * (8 + 18 * R_of b) * ℓ / ε ≤ Real.log (x : ℝ))
    (hL2_256 : 256 * C * (R_of b + 1) / ε ≤ Real.log (Real.log (x : ℝ)))
    (hMv_4Ch : 4 * C_h / τ ≤ Mv) (hMv_12R : 12 * R_of b * C_h ≤ Mv)
    (hMv_16K : 16 * K1 * (8 + 18 * R_of b) * C_h / ε ≤ Mv)
    (hMv_L2 : Mv * (Real.log (Real.log (x : ℝ))) ≤ Real.log (x : ℝ))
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
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hPpos h
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  set s := KcSatheShift.sb b' with hsdef
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hs0 : 0 ≤ s := sb_nonneg b'
  set xh : ℝ := (x : ℝ) / (P : ℝ) ^ h with hxhdef
  have hxh_pos : 0 < xh := div_pos hx0 hPhpos
  have hmb : mb b' x = L2 - s := rfl
  have hm0 : 0 < L2 - s := by
    have h1 : τ * L2 ≤ (1 / 4) * L2 := mul_le_mul_of_nonneg_right hτ1 (by linarith only [hL21])
    linarith only [hL21, hsτ, h1]
  have hrR : (i : ℝ) ≤ R * L2 := hbox.2.2.2.2
  set α : ℝ := (i : ℝ) / mb b' x with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef, hmb]; exact div_nonneg (Nat.cast_nonneg i) hm0.le
  have hαQ : α ≤ Q' := by
    rw [hαdef, hmb, div_le_iff₀ hm0]
    have h1 : (1 - 2 * τ) * L2 ≤ L2 - s := by
      have : 0 ≤ τ * L2 := mul_nonneg hτ0.le (by linarith only [hL21])
      linarith only [hsτ, this]
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith only [hL21])
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * (L2 - s) := mul_le_mul_of_nonneg_left h1 hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith only [hrR, h2, h3, e]
  set A := Afun false b' α with hAdef
  have hHLh0 : 0 ≤ HL b' x i / (P : ℝ) ^ h := by
    refine div_nonneg ?_ hPhpos.le
    unfold HL Hstar
    refine mul_nonneg (div_nonneg ?_ (by positivity)) hL0.le
    exact mul_nonneg (mul_nonneg (Sb_nonneg b') hx0.le) (by rw [hmb]; exact pow_nonneg hm0.le i)
  have hK0 : 0 < K1 := by linarith only [hK1]
  have hhlogP : (h : ℝ) * Real.log (P : ℝ) ≤ C_h * L2 := by
    rw [hChdef]
    calc (h : ℝ) * Real.log (P : ℝ)
        ≤ (Hc * L2) * Real.log (P : ℝ) :=
          mul_le_mul_of_nonneg_right hbox.2.2.1 (Real.log_nonneg (by exact_mod_cast hP1))
      _ = Hc * Real.log (P : ℝ) * L2 := by ring
  set P1 := X / xh with hP1def
  have hP0 : 0 < P1 := div_pos hXp hxh_pos
  set u := Real.log P1 with hudef
  have hu_abs : |u| ≤ ℓ := by
    rw [abs_le]
    constructor
    · rw [hudef, hℓdef, ← Real.log_inv]
      have : (2 / η)⁻¹ = η / 2 := by field_simp
      rw [this]
      exact Real.log_le_log (by positivity) hXlo
    · exact le_trans (Real.log_le_log hP0 hXhi) hlog2_le_ℓ
  set v := (u - (h : ℝ) * Real.log (P : ℝ)) / L with hvdef
  have hv_abs : |v| ≤ ℓ / L + C_h * L2 / L := by
    rw [hvdef, abs_div, abs_of_pos hL0, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have h1 : |u - (h : ℝ) * Real.log (P : ℝ)| ≤ |u| + |(h : ℝ) * Real.log (P : ℝ)| := abs_sub _ _
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg h) (Real.log_nonneg (by exact_mod_cast hP1)))] at h1
    linarith only [h1, hu_abs, hhlogP]
  have hℓ1 : ℓ / L ≤ τ / 4 := by
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hτ0).mp hL_4ℓ
    linarith only [this]
  have hCh1 : C_h * L2 / L ≤ τ / 4 := by
    rw [div_le_iff₀ hL0]
    have h2 := (div_le_iff₀ hτ0).mp hMv_4Ch
    have h3 := mul_le_mul_of_nonneg_right h2 ((show 0 ≤ L2 by linarith only [hL21]))
    have h4 : Mv * τ * L2 = τ * (Mv * L2) := by ring
    have h5 := mul_le_mul_of_nonneg_left hMv_L2 hτ0.le
    linarith only [h3, h4, h5]
  have hℓ2 : 3 * R * (ℓ / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith only [hL_12R]
  have hCh2 : 3 * R * (C_h * L2 / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have h2 := mul_le_mul_of_nonneg_right hMv_12R ((show 0 ≤ L2 by linarith only [hL21]))
    linarith only [h2, hMv_L2]
  have hℓ3 : K1 * (8 + 18 * R) * (ℓ / L) ≤ ε / 16 := by
    have h' := (div_le_iff₀ hε).mp hL_16K
    rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith only [h']
  have hCh3 : K1 * (8 + 18 * R) * (C_h * L2 / L) ≤ ε / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have h2 := (div_le_iff₀ hε).mp hMv_16K
    have h3 := mul_le_mul_of_nonneg_right h2 ((show 0 ≤ L2 by linarith only [hL21]))
    have h4 : Mv * ε * L2 = ε * (Mv * L2) := by ring
    have h5 := mul_le_mul_of_nonneg_left hMv_L2 hε.le
    linarith only [h3, h4, h5]
  have hv_τ : |v| ≤ τ / 2 := by linarith only [hv_abs, hℓ1, hCh1]
  have hRv : 3 * R * |v| ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_abs (show 0 ≤ 3 * R by linarith only [hR])
    linarith only [h1, hℓ2, hCh2]
  obtain ⟨hmX1, _, hρc, _, hρ8, hαX, hEbd⟩ :=
    ratio_est_two_sided (L2 := L2) (s := s) (v := v) (P1 := P1) (R := R) (τ := τ) (c := c)
      (δ0 := B_abs / xh) i hL21 hτ0.le hτ1 hs0 hsτ hv_τ hR hRv hrR hP0 hXhi hXc
  have hXeq : X = xh * P1 := by rw [hP1def]; field_simp
  have hLX : Real.log X = L * (1 + v) := by
    rw [hXeq, hxhdef, Real.log_mul (div_pos hx0 hPhpos).ne' hP0.ne',
      Real.log_div hx0.ne' hPhpos.ne', Real.log_pow, hvdef, ← hLdef, ← hudef]
    field_simp; ring
  have h1v : 0 < 1 + v := by
    have h1 := (abs_le.mp hv_τ).1
    linarith only [h1, hτ1]
  have hLLX : Real.log (Real.log X) = L2 + Real.log (1 + v) := by
    rw [hLX, Real.log_mul hL0.ne' h1v.ne']
  set mX := L2 + Real.log (1 + v) - s with hmXdef
  have hmXe : Real.log (Real.log X) - KcSatheShift.sb b' = mX := by rw [hLLX]
  have hmXp : 0 < mX := by
    have : 0 < (1 - 2 * τ) * L2 := mul_pos (by linarith only [hτ1]) (by linarith only [hL21])
    linarith only [hmX1, this]
  have hrX : (i : ℝ) ≤ Q' * mX := by
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith only [hL21])
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * mX := mul_le_mul_of_nonneg_left hmX1 hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith only [hrR, h2, h3, e]
  have hcondF : false = false → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b') ∧
      (i : ℝ) ≤ (R + (R + (pR R : ℝ)) / 2) / 2 * (Real.log (Real.log X) - KcSatheShift.sb b') := by
    intro _
    exact ⟨RCond_dvd hRC, by rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQg hmXp.le)⟩
  have hcondT : false = true →
      (i : ℝ) ≤ (R + (R + 1)) / 2 * (Real.log (Real.log X) - KcSatheShift.sb b') := fun h => by cases h
  obtain ⟨G, hG1, hG2⟩ := hSD X hX0 b' hb' hb'X2 false i hcondF hcondT
  rw [hmXe] at hG1 hG2
  rw [varpi_eq_zero_of_even hbe', add_zero] at hG2
  set αX : ℝ := (i : ℝ) / mX with hαXdef
  have hαX0 : 0 ≤ αX := div_nonneg (Nat.cast_nonneg i) hmXp.le
  have hαXQ : αX ≤ Q' := by rw [hαXdef, div_le_iff₀ hmXp]; exact hrX
  obtain ⟨hT, hAXlo, hAXhi⟩ := hEul.1 αX hαX0 (hαXQ.trans hQq)
  have hGeq : G = Glim false b' αX := tendsto_nhds_unique hG1 hT
  have hAX : Real.exp (KcSatheShift.sb b' * αX) * G / Real.Gamma (1 + αX) = Afun false b' αX := by
    rw [hGeq]; rfl
  rw [hAX] at hG2
  have hLip := hEul.2 αX α hαX0 (hαXQ.trans hQq) hα0 (hαQ.trans hQq)
  have hαd : |αX - α| ≤ 6 * R * |v| := by rw [hαXdef, hαdef, hmb]; exact hαX
  have hLip' : |Afun false b' αX - A| ≤ K1 * (6 * R * |v|) :=
    hLip.trans (mul_le_mul_of_nonneg_left hαd hK0.le)
  have hmain : Sb b' * mainX b' i X =
      (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (HL b' x i / (P : ℝ) ^ h) := by
    unfold mainX HL Hstar
    rw [hmXe, hLX, hmb, div_pow, ← hLdef, hXeq, hxhdef]
    have hLne : L ≠ 0 := hL0.ne'
    have hvne : 1 + v ≠ 0 := h1v.ne'
    have hmne : (L2 - s) ^ i ≠ 0 := pow_ne_zero _ hm0.ne'
    have hPhne : (P : ℝ) ^ h ≠ 0 := hPhpos.ne'
    field_simp
  have hSDf : |SX false b' (i + 1) X - mainX b' i X * Afun false b' αX| ≤
      C * mainX b' i X * (((i : ℝ) + 1) / mX ^ 2) := by
    rw [← mul_div_assoc]; exact hG2
  have hcore := perX_core (Sst := Sb b') (A := A) (c := c) (Sb_nonneg b') hHLh0
    (le_trans (by positivity) hAXlo) hAXhi hc0 hc1 hmain hSDf hρc hLip' hK0.le (by positivity)
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hHLh0)
  have e1 : K1 * (B_abs / xh) ≤ ε / 8 := by
    have h' := (div_le_iff₀ hε).mp hxh_8K
    rw [← mul_div_assoc, div_le_iff₀ hxh_pos]; linarith only [h']
  have e2 : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) ≤ ε / 8 := by
    have h' := mul_le_mul_of_nonneg_left hv_abs (by positivity : (0 : ℝ) ≤ K1 * (8 + 18 * R))
    have e : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) = K1 * (8 + 18 * R) * |v| := by ring
    rw [e]; linarith only [h', hℓ3, hCh3]
  have e3 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (((i : ℝ) + 1) / mX ^ 2) ≤ ε / 8 := by
    have h1 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) ≤ C * 8 :=
      mul_le_mul_of_nonneg_left hρ8 hC.le
    have h2 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (((i : ℝ) + 1) / mX ^ 2) ≤
        C * 8 * (4 * (R + 1) / L2) := mul_le_mul h1 hEbd (by positivity) (by positivity)
    have h3 : C * 8 * (4 * (R + 1) / L2) ≤ ε / 8 := by
      have h' := (div_le_iff₀ hε).mp hL2_256
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hL21])]; linarith only [h']
    linarith only [h2, h3]
  have e4 : K1 * (B_abs / xh + (8 + 12 * R) * |v|) =
      K1 * (B_abs / xh) + K1 * ((8 + 12 * R) * |v|) := by ring
  rw [e4]; linarith only [e1, e2, e3, hε]

set_option maxHeartbeats 800000 in
theorem wide_A5 (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (Hc : ℝ) (hHc : 0 ≤ Hc)
    (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, WideBox b Hc x h i →
      |SSlice η b x h i -
          (1 - η) * Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
            (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
        ε * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  obtain ⟨C, hC, X0, hSD⟩ := SD_apply R hR
  have hpR := lt_pR R
  set Q' : ℝ := min (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4) with hQ'def
  have hQ' : R < Q' := lt_min (by linarith only) (by linarith only [hpR])
  have hQ'0 : 0 < Q' := by linarith only [hR, hQ']
  have hQg : Q' ≤ (R + (R + (pR R : ℝ)) / 2) / 2 := by
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4); linarith only [this]
  have hQq : Q' ≤ Rq false R := by
    simp only [Rq, Bool.false_eq_true, ↓reduceIte]
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4)
    linarith only [this, hpR]
  set τ : ℝ := min (1 / 4) ((Q' - R) / (2 * Q')) with hτdef
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos (by linarith only [hQ']) (by linarith only [hQ'0]))
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have hτ2 : τ ≤ (Q' - R) / (2 * Q') := min_le_right _ _
  have hRQ : R ≤ Q' * (1 - 2 * τ) := by
    have h1 := mul_le_mul_of_nonneg_left hτ2 (show 0 ≤ 2 * Q' by linarith only [hQ'0])
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    linarith only [h1]
  set ℓ : ℝ := Real.log (2 / η) with hℓdef
  have hlog2_le_ℓ : Real.log 2 ≤ ℓ :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη]; linarith only [hη, hη4])
  set C_h : ℝ := Hc * Real.log (P : ℝ) with hChdef
  set B_abs : ℝ := (Int.natAbs b : ℝ) + 2 with hBabs
  have hBabs_pos : 0 < B_abs := by positivity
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
  have hNc : 0 < Nc := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨x5, hx5⟩ := wide_pow_small P hP1 Hc 1 (1 / Nc) one_pos (one_div_pos.mpr hNc)
  let x6 : ℕ := 4
  obtain ⟨x7, hx7⟩ := ev_log_ge 2
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 4)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx4_nat : 4 ≤ x := by omega
  obtain ⟨hL21, hsτ⟩ := hx1 x hx1'
  have hLΛ : Λ ≤ Real.log (x : ℝ) := hx2 x hx2'
  have hL2Λ : Λ2 ≤ Real.log (Real.log (x : ℝ)) := hx3 x hx3'
  obtain ⟨_, hL2_le⟩ := hx4 x hx4'
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  set xh : ℝ := (x : ℝ) / (P : ℝ) ^ h with hxhdef
  have hxh_ge_N : Nc ≤ xh :=
    by
      have hd := hx5 x hx5' h hbox.2.2.1
      rw [Real.rpow_one, one_div_mul_eq_div] at hd
      rw [le_div_iff₀ hPhpos]
      linarith only [(le_div_iff₀ hNc).mp hd]
  have hxh_pos : 0 < xh := div_pos hx0 hPhpos
  have hMv_L2 : Mv * (Real.log (Real.log (x : ℝ))) ≤ Real.log (x : ℝ) := by
    rw [pow_one] at hL2_le
    have h1 : Mv * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hL2_le hMv0.le
      rw [show Mv * (1 / Mv * Real.log (x : ℝ)) = Real.log (x : ℝ) by field_simp] at h2
      exact h2
    exact h1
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
  have hN1 : 2 * (|X0| + B_abs + 2) / η ≤ xh :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxh_ge_N
  have hN2 : 4 * B_abs / η ≤ xh :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxh_ge_N
  have hN3 : 4 * ((Int.natAbs b' : ℝ) + 1) / η ^ 2 ≤ xh :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxh_ge_N
  rw [div_le_iff₀ hη] at hN1 hN2
  rw [div_le_iff₀ (by positivity)] at hN3
  have hxh_ge4 : 4 ≤ xh := le_trans (le_max_left _ _) hxh_ge_N
  have hb_abs : |(b : ℝ)| = (Int.natAbs b : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by linarith only [(abs_le.mp hb_abs.le).2]
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_abs.le).1]
  have hηx_big : (Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ η * (x : ℝ) := by
    have h1 : B_abs ≤ η * xh := by linarith only [hN2, hBabs_pos]
    have h2 : B_abs * (P : ℝ) ^ h ≤ η * (x : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hPhpos.le
      rw [hxhdef, mul_div_assoc', div_mul_cancel₀ _ hPhpos.ne'] at this
      exact this
    have h3 : (Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ B_abs * (P : ℝ) ^ h := by
      rw [hBabs]; nlinarith only [hPh1, Nat.cast_nonneg (α := ℝ) (Int.natAbs b)]
    linarith only [h2, h3]
  have hsq : ∀ X : ℝ, η * xh / 2 ≤ X → (Int.natAbs b' : ℝ) ≤ X ^ 2 := by
    intro X hX
    have h1 := pow_le_pow_left₀ (by positivity) hX 2
    have h2 : (η * xh / 2) ^ 2 = (xh * η ^ 2) * xh / 4 := by ring
    have h3 : 4 * ((Int.natAbs b' : ℝ) + 1) * xh ≤ (xh * η ^ 2) * xh :=
      mul_le_mul_of_nonneg_right hN3 hxh_pos.le
    nlinarith only [h1, h2, h3, hxh_ge4, Nat.cast_nonneg (α := ℝ) (Int.natAbs b')]
  set X1 : ℝ := ((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h with hX1def
  set a : ℕ := Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) - 1 with hadef
  set X0_pt : ℝ := (a : ℝ) with hX0pt
  have hlo_ge2 : 2 ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h := by
    rw [le_div_iff₀ hPhpos]; linarith only [hηx_big, hb_le]
  have hc1 : 1 ≤ Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith only [hlo_ge2])))
  have hacast : X0_pt = ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) : ℕ) : ℝ) - 1 := by
    rw [hX0pt, hadef, Nat.cast_sub hc1]; simp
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
  have hX1_eq : X1 = xh - (b : ℝ) / (P : ℝ) ^ h := by rw [hX1def, hxhdef]; ring
  have hX0_lo : η * xh / 2 ≤ X0_pt := by linarith only [ha2, hηxh_eq, hb_div_le, hN2, hBabs]
  have hX1_lo : η * xh / 2 ≤ X1 := by
    have h1 : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
    linarith only [hX1_eq, hb_div_le, hN2, hBabs, h1]
  have hX0_X0 : X0 ≤ X0_pt := by
    have h1 := le_abs_self X0
    linarith only [h1, hN1, hX0_lo, hBabs_pos]
  have hX1_X0 : X0 ≤ X1 := by
    have h1 := le_abs_self X0
    linarith only [h1, hN1, hX1_lo, hBabs_pos]
  have hX1_hi : X1 / xh ≤ 2 := by
    rw [div_le_iff₀ hxh_pos]
    have h1 : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
    linarith only [hX1_eq, hb_div_ge, hN2, hBabs, h1]
  have hX0_hi : X0_pt / xh ≤ 2 := by
    rw [div_le_iff₀ hxh_pos]
    have h1 : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
    linarith only [ha1, hηxh_eq, hb_div_ge, hN2, hBabs, h1]
  have hX1_c : |X1 / xh - 1| ≤ B_abs / xh := by
    have heq : X1 / xh - 1 = -((b : ℝ) / (P : ℝ) ^ h) / xh := by
      rw [hX1def, hxhdef]; field_simp [hPhpos.ne', hx0.ne']; ring
    rw [heq, abs_div, abs_neg, abs_div, abs_of_pos hxh_pos, abs_of_pos hPhpos]
    exact div_le_div_of_nonneg_right (by linarith only [hb_div, hBabs]) hxh_pos.le
  have hX0_c : |X0_pt / xh - η| ≤ B_abs / xh := by
    have heq : X0_pt / xh - η = (X0_pt - η * xh) / xh := by field_simp [hxh_pos.ne']
    rw [heq, abs_div, abs_of_pos hxh_pos]
    refine div_le_div_of_nonneg_right ?_ hxh_pos.le
    have h2 : |(b : ℝ) / (P : ℝ) ^ h| ≤ (Int.natAbs b : ℝ) := by
      rw [abs_div, abs_of_pos hPhpos]; exact hb_div
    have h2' := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith only [ha1, ha2, hηxh_eq, h2'.1, h2'.2, hBabs]
  have hX1_pos : 0 < X1 := by
    have h1 : 0 < η * xh / 2 := by positivity
    linarith only [h1, hX1_lo]
  have hX0_pos : 0 < X0_pt := by
    have h1 : 0 < η * xh / 2 := by positivity
    linarith only [h1, hX0_lo]
  have hX1_lo' : η / 2 ≤ X1 / xh := by
    rw [le_div_iff₀ hxh_pos]; linarith only [hX1_lo]
  have hX0_lo' : η / 2 ≤ X0_pt / xh := by
    rw [le_div_iff₀ hxh_pos]; linarith only [hX0_lo]
  have hk1 := wide_A5_endpoint hb hbe hη hη4 hε hHc hK1 hC hQ' hQ'0 hQg hQq hτ0 hτ1 hRQ hℓdef
    hlog2_le_ℓ hChdef hBabs_pos hMv0 (hE' false b' hb' hRC) hSD hx4_nat hbox hL21 hsτ
    hL_4ℓ hL_12R hL_16K hL2_256 hMv_4Ch hMv_12R hMv_16K hMv_L2 hxh_8K
    zero_le_one le_rfl hX1_X0 (hsq X1 hX1_lo) hX1_pos hX1_lo' hX1_hi hX1_c
  have hk0 := wide_A5_endpoint hb hbe hη hη4 hε hHc hK1 hC hQ' hQ'0 hQg hQq hτ0 hτ1 hRQ hℓdef
    hlog2_le_ℓ hChdef hBabs_pos hMv0 (hE' false b' hb' hRC) hSD hx4_nat hbox hL21 hsτ
    hL_4ℓ hL_12R hL_16K hL2_256 hMv_4Ch hMv_12R hMv_16K hMv_L2 hxh_8K
    hη.le (by linarith only [hη4]) hX0_X0 (hsq X0_pt hX0_lo) hX0_pos hX0_lo' hX0_hi hX0_c
  rw [SSlice_eq_SX_sub hη hη4 hb hηx_big, mul_sub]
  have heq_sub :
      Sb b' * SX false b' (i + 1) X1 - Sb b' * SX false b' (i + 1) X0_pt -
        (1 - η) * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h) =
      (Sb b' * SX false b' (i + 1) X1 - 1 * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h)) -
      (Sb b' * SX false b' (i + 1) X0_pt - η * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h)) := by
    ring
  rw [heq_sub]
  exact (abs_sub _ _).trans (by linarith only [hk1, hk0])

end
end KcWide
