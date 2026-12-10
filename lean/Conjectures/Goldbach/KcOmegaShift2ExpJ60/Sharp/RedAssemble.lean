import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem52
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Defs
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Excise
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.L93
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.SabsPrim
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Bad
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Transfer
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.PairAD
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.SharpContr

/-!
# Sharp Proposition 3.4 assembly (`SharpProp34OneStmt`) from `SharpMinContrShiftStmt`

Combines the verified shift-2 excision, Lemma 9.3, `SabsPrim`, `sdSum`, `lem51`, `lem52`,
and the sharpened bad-state removal and transfer modules to reduce `SharpProp34OneStmt`
purely to `SharpMinContrShiftStmt`.
-/

noncomputable section

open scoped BigOperators
open Finset KcShiftTII KcShiftTII.C2Red

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp

open Classical

private lemma sharpParamHyp_facts {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    MinorParamHyp θ₂ ζ ι ϱ ∧
    0 < Fpar C E ζ ζβ ∧
    Fpar C E ζ ζβ < sharpTpar C E ζ ζβ ι k ∧
    sharpTpar C E ζ ζβ ι k + 1 ≤ sharpA0par C E ζ ζβ ι k ∧
    0 < sharpA0par C E ζ ζβ ι k ∧
    ι * (k : ℝ) > 2 * sharpTpar C E ζ ζβ ι k ∧
    50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * sharpA0par C E ζ ζβ ι k + 3) ≤
      sharpB0par δ C E ζ ζβ ι k ∧
    10 * (2 * (k : ℝ) + 3 * sharpA0par C E ζ ζβ ι k + 1 + sharpTpar C E ζ ζβ ι k + 2) ≤
      sharpB0par δ C E ζ ζβ ι k ∧
    400 * (k : ℝ) + 20 * (ι * (k : ℝ) / 2) + 300 ≤ sharpB0par δ C E ζ ζβ ι k ∧
    5 * (2 * (ι * (k : ℝ) / 2 + 2) + 2 * (1 + 3 * sharpA0par C E ζ ζβ ι k + 2 * (k : ℝ)) + 5) + 10 ≤
      sharpB0par δ C E ζ ζβ ι k ∧
    2 ≤ sharpB0par δ C E ζ ζβ ι k := by
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, hF, hk7, hιk⟩ := hP
  have hmin_pos : 0 < min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by nlinarith)
  have hFt : Fpar C E ζ ζβ < sharpTpar C E ζ ζβ ι k := by
    unfold sharpTpar; linarith
  have ht_hi : sharpTpar C E ζ ζβ ι k ≤
      Fpar C E ζ ζβ + (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) := by
    unfold sharpTpar
    linarith [min_le_right (1 : ℝ) ((1 / 2) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ))]
  have hA0 : 0 < sharpA0par C E ζ ζβ ι k := by unfold sharpA0par; linarith
  have hB1 : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * sharpA0par C E ζ ζβ ι k + 3) ≤
      sharpB0par δ C E ζ ζβ ι k := by
    unfold sharpB0par; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 10 * (2 * (k : ℝ) + 3 * sharpA0par C E ζ ζβ ι k + 1 + sharpTpar C E ζ ζβ ι k + 2) ≤
      sharpB0par δ C E ζ ζβ ι k := by
    unfold sharpB0par
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hB3 : 400 * (k : ℝ) + 20 * (ι * (k : ℝ) / 2) + 300 ≤ sharpB0par δ C E ζ ζβ ι k := by
    unfold sharpB0par
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hB4 : 5 * (2 * (ι * (k : ℝ) / 2 + 2) + 2 * (1 + 3 * sharpA0par C E ζ ζβ ι k + 2 * (k : ℝ)) + 5) + 10 ≤
      sharpB0par δ C E ζ ζβ ι k := by
    unfold sharpB0par
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  refine ⟨⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1⟩, hF, hFt, by unfold sharpA0par; exact le_rfl,
    hA0, by linarith, hB1, hB2, hB3, hB4, by linarith⟩

private lemma sharpLem93Shift_of_abs (h93 : SharpLem93ShiftAbsStmt) (hsabs : SharpSabsPrimStmt) :
    ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
    ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
    ∀ N : ℤ, N ≠ 0 →
    ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
      ‖SminPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ DyadicR x ι lam Y,
            ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTD x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
        C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, _, hk7, _⟩ := hP'
  obtain ⟨_, _, _, _, hA0, _, hB1, _, _, _, _⟩ := sharpParamHyp_facts hP
  obtain ⟨x₁, hx₁3, h93_app⟩ := h93 θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Cs, hCs, x₂, hx₂3, hsabs_app⟩ := hsabs θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  refine ⟨450 * (k : ℝ) * Cs, by positivity, max x₁ x₂, le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁3 hx1
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have h1 := h93_app x hx1 lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  have h2 := hsabs_app x hx2 lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  set J := Jpar x ι with hJdef
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hι1 : ι < 1 := by linarith
  have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
      calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
        _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
        _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
      mul_le_mul hJle (by linarith) (by positivity) (by positivity)
    have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]; ring
    linarith
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-(sharpB0par δ C E ζ ζβ ι k)) :=
    exp_neg_le_rpow_shift hLpos hD.1.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hB_exp : ι + 1 + (4 * C + 3 * sharpA0par C E ζ ζβ ι k + 8) + E ≤
      sharpB0par δ C E ζ ζβ ι k := by
    nlinarith
  have hLpow : L ^ (ι + 1) * L ^ (-(sharpB0par δ C E ζ ζβ ι k)) *
      L ^ (4 * C + 3 * sharpA0par C E ζ ζβ ι k + 8) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hSabs0 : 0 ≤ SabsPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β := by
    unfold SabsPrim
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(sharpB0par δ C E ζ ζβ ι k))) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc ‖SminPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ DyadicR x ι lam Y,
            ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTD x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
      ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
          SabsPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β := h1
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(sharpB0par δ C E ζ ζβ ι k)))) *
          (Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (4 * C + 3 * sharpA0par C E ζ ζβ ι k + 8)) :=
        mul_le_mul hpref h2 hSabs0 (by positivity)
    _ = 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-(sharpB0par δ C E ζ ζβ ι k)) *
            L ^ (4 * C + 3 * sharpA0par C E ζ ζβ ι k + 8)) := by ring
    _ ≤ 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)

private def sharpPairAD (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          sharpKA x N k lam η ψ A₀ h (Jpar x ι) D Y g u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

private lemma ev_rpow_sharp (a p q : ℝ) (hpq : p < q) :
    ∀ᶠ L : ℝ in Filter.atTop, a * L ^ p ≤ L ^ q := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < q - p)).eventually_ge_atTop a] with L hL ha
  have h : L ^ q = L ^ (q - p) * L ^ p := by rw [← Real.rpow_add hL]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hL.le _)

/-- Sharp Proposition 3.4 for constant multiplier weight `h = fun _ => 1` and `3 ≤ Fpar`. -/
def SharpProp34OneStmt2 : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
    3 ≤ Fpar C E ζ ζβ →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η (fun _ => 1) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (sharpA0par C E ζ ζβ ι k) (fun _ => 1)
          (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

set_option maxHeartbeats 2400000 in
theorem sharpProp34One2 : SharpProp34OneStmt2 := by
  have hctr := Contr.sharpMinContrShift2
  have hexc := ExciseMod.sharpExciseShift
  have h93 := sharpLem93Shift_of_abs L93Mod.sharpLem93ShiftAbs SabsMod.sharpSabsPrim
  have hsd := sdSum
  have hbad := BadMod.sharpMinBadShift
  have htr := sharpMinTransferShift
  have h51 := KcShiftTII.lem51
  have h52 := KcShiftTII.lem52
  intro θ₂ ζ ι ϱ δ C E ζβ k hP hF2 η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hζh, hι, hθιϱ, hϱ1, hδ0, hδ2, hC, hE, hζβ, hF0, hk7, hιk⟩ := hP'
  have hk : 1 ≤ k := by omega
  obtain ⟨hMP, _, hFt, hA0_le, hA0_pos, hιk_t, _, hB_ctr, hB_mk1, hB_mk2, hB2⟩ :=
    sharpParamHyp_facts hP
  set A₀ := sharpA0par C E ζ ζβ ι k with hA0def
  set B₀ := sharpB0par δ C E ζ ζβ ι k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := sharpTpar C E ζ ζβ ι k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hE0_pos : 0 < E₀ := by linarith
  have hE0_lt : E₀ < t := by linarith
  have ht3 : 3 ≤ t := by linarith
  have hF_le_E0 : F ≤ E₀ := by linarith
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  obtain ⟨Cexc, hCexc, x_exc, hx_exc3, hexc_app⟩ :=
    hexc θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨C93, hC93, x_93, hx_933, h93_app⟩ :=
    h93 θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Csd, hCsd, x_sd, hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2 hk N hN
  obtain ⟨Cbad, hCbad, x_bad, hx_bad3, hbad_app⟩ :=
    hbad θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Ctr, hCtr, x_tr, hx_tr3, htr_app⟩ :=
    htr θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Cctr, hCctr, x_ctr, hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ hMP E₀ t A₀ B₀ k hE0_pos hE0_lt ht3 hA0_le hk7 hιk_t hB_mk1 hB_mk2 hB_ctr
      η ψ hη hψ δ hδ0 hδ2 N hN
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      (N.natAbs : ℝ) + 1 ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) ∧
      ((N.natAbs : ℝ) + 1) ≤ L ^ ζ := by
    refine ((((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (Filter.eventually_ge_atTop ((N.natAbs : ℝ) + 1))).and
      (ev_rpow_sharp 3 θ₂ ζ hθζ)).and
      (ev_rpow_sharp (26 / δ) ζ 1 hζ1)).and
      ((tendsto_rpow_atTop hθ0).eventually_ge_atTop 2)).and
      (ev_rpow_sharp (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1)).and
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ζ)).eventually_ge_atTop ((N.natAbs : ℝ) + 1))
      |>.mono fun L h => ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set Mtr : ℝ := Ctr * (Cctr + 1) with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ)) with hK4def
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd with hCtotdef
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc x_93) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀))) with hx0def
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx => ?_⟩
  have hxx_exc : x_exc ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, hNL, h3θζ, h26δ, h2θ, h13k, hNζ⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_one] at h26δ h13k
  have h26 : 26 * L ^ ζ ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left h26δ hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
  have h2θζ : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  intro lam M₁ M₂ a b c₂ d₂ α β hD Y hY1 hAY
  let h : ℕ → ℂ := fun _ => 1
  have hh : ∀ a', ‖h a'‖ ≤ 1 := fun _ => by simp [h]
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, hβsupp⟩ := id hCo
  have hx1 : 1 ≤ x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxδ1.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hxδ1.trans hM₂lo)
  set V := Vmass x N k lam with hVdef
  set J := Jpar x ι with hJdef
  set R := Rpar x ϱ with hRdef
  set Dy := DyadicR x ι lam Y with hDydef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hκ0 : 0 ≤ kappaJ x N k lam J := by
    unfold kappaJ; exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_bounds hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRanges x δ N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  have hP1 : ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖ ≤
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    hexc_app x hxx_exc lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  have hP2 : ‖SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    h93_app x hxx_93 lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
          Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
      intro r hr
      have hbd := hbad_app x hxx_bad lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr)
        hMa hb hMc hd (fun m => star (α m)) β hαstar hβ h hh
      have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              ‖pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
                sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
            mul_le_mul_of_nonneg_left hbd hscal
        _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
            field_simp [hDpos.ne']
    have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
      have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
      rw [e, ← Real.rpow_add hLpos]; congr 1; ring
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
          Finset.sum_le_sum hper
      _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_right hDy_card (by positivity)
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]
  have hNlam : (N.natAbs : ℝ) < Real.exp (lam 1) := by
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
    have h2 : L ≤ Real.exp (lam 1) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    linarith
  have hNz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le (by linarith) hM₁lo hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ M₂ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (rough_card_le_three hxpos hL1.le (by linarith) hM₂lo hMc hd h26)
  have hP4 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
          K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      set D : ℕ := 2 ^ r with hDdef
      have hMR := hDy_MR r hr
      have hD1 : 1 ≤ D := Nat.one_le_two_pow
      have hDhi : D ≤ (4 * Y) ^ (2 * J) := hMR.2.2.2.2.2.2.2.2
      set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) β
      have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
        intro u
        simp only [f, fD]
        split_ifs
        · rw [norm_mul, norm_star]
          calc ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C * L ^ C :=
                mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
            _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
        fun g u hu hf u' hu' hpos =>
          state_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
      have hpair := sharpPairA_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
        (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
        h51 h52 f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
      have hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          Nat.Coprime u.1.1 N.natAbs :=
        fun g u hu hf => coprime_first_of_fD_ne_zero hN hFam hB0_pos hL1 hNlam hNz hu hf
      have hnf := normSq_fD_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
        (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
        (α := fun m => star (α m)) (β := β) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
      set sD : ℝ := kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ)) with hsDdef
      have hsD0 : 0 ≤ sD := by positivity
      have hnorm_le : kappaJ x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
          9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
        have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
              ‖f u‖ ^ 2 ≤
            L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetD x N k lam J D Y M₁ b).card : ℝ) := by
          refine hnf.trans ?_
          rw [hLC4]
          have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
          have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
        calc kappaJ x N k lam J *
                ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
            ≤ kappaJ x N k lam J *
                (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
                  ((CsetD x N k lam J D Y M₁ b).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnf2 hκ0
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
                (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
              rw [hsDdef]; field_simp [hDYpos.ne']; ring
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
              rw [hLcomb]
      have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
        have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hpair' : ‖sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
          (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
              (1 - 1 / (2 * (R : ℝ))) *
            (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
              ‖sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
        refine hpair.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow
          (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          hnorm_le h1θ0
      have hW0 : 0 ≤ Wpar R D Y := by unfold Wpar; positivity
      have hWle : Wpar R D Y ≤ Wpar R D Y + 20 := by linarith
      have hMsup_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
          ‖sharpMR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
        intro s hs t₀ ht₀ rv hrv
        have hc : ‖sharpMR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * E₀) :=
          hctr_app x hxx_ctr lam hFam M₁ M₂ Y D hMR (Wpar R D Y) hW0 hWle s hs t₀ ht₀ rv hrv
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hCctr.le)
        apply Real.rpow_le_rpow_of_exponent_le hL1.le
        have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
        linarith
      have hTR_bd := htr_app x hxx_tr lam hFam M₁ M₂ Y D hMR h hh
        (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
      have hTR_bd' : ‖sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
        refine hTR_bd.trans_eq ?_
        rw [hMtrdef]; ring
      exact piece4_scale_le (V := V) (κ := kappaJ x N k lam J) (sD := sD) (Mtr := Mtr)
        hL1 (by linarith) hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 (by positivity)
        hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd'
    have hsd_bd := hsd_app x hxx_sd lam hFam Y M₁ b hY1 hAY hM₁1 hb
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Finset.sum_le_sum hper
      _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ∑ r ∈ Dy, (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
          mul_le_mul_of_nonneg_left hsd_bd (by positivity)
      _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
  have hdecomp :
      ((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
        (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
          SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
        (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) := by
    have hsplit :
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) =
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have htri1 := norm_add_le
    (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β)
    (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have htri2 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
        sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
  have htri3 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
      (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      sharpPairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have hsum_eq :
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) =
      Ctot * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    rw [hCtotdef]; ring
  linarith

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp
