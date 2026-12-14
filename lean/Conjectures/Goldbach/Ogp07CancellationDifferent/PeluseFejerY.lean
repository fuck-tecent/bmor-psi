import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseFourier
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseTaperDual

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.PeluseFejerY

open Finset
open Conjectures.Goldbach.Ogp07

noncomputable section

/-!
# PeluseFejerY: 3Y Fejér Double-Average `y`-DFT for Lower Slow-Lipschitz Slots

Implements the polynomial-free `3Y` Fejér double-average `y`-DFT selection on
`S = [1 - Y, 2Y]` (`R = 3Y`, zero wrap-around) together with the polynomial
step-Lipschitz product variation bound:
1. `exists_single_y_mode_of_step_variation`: replaces any `1`-bounded `q`-step
   slowly-varying weight `W x y` by a SINGLE global linear `y`-phase
   `Common.eC (b * y / (3 * Y))` (`b ∈ Finset.range (3 * Y)`, independent of `x`)
   times a `1`-bounded `x`-weight `c x` supported on `I`, losing only
   `(1 / 96) * ρ^2 / max (A + q) 1`.
2. `poly_step_lipschitz_prod_variation`: proves that a finite product of `1`-bounded
   `IsStepLipschitz` functions composed with integer polynomials `P_i` (`deg P_i ≥ 1`)
   has `q`-step variation `≤ A / Y` on `[1 - Y, 2Y - q]`.
3. `exists_single_y_mode_of_poly_lipschitz` and `exists_poly_phase_of_poly_lipschitz`:
   direct 1-line interface absorbing lower slow-Lipschitz slots into a fixed-degree
   polynomial `y`-phase `R' : Polynomial ℝ` (`R'.natDegree ≤ max R.natDegree 1`).
-/

/-! ## Section 1: Pure Step-Variation Telescoping & 3Y Fejér Kernel Orthogonality -/

private lemma eC_eq_peluse (x : ℝ) : Common.eC x = Peluse.eC x := rfl

/-- Telescoping step bound for positive multiples of `q` inside `[1 - Y, 2Y]`. -/
private lemma norm_step_add_nat_le {Y q : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (hY : 1 ≤ Y)
    {w : ℤ → ℂ}
    (hstep : ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ) - (q : ℤ)),
      ‖w (y + (q : ℤ)) - w y‖ ≤ A / (Y : ℝ))
    {y : ℤ} (hy_lo : 1 - (Y : ℤ) ≤ y) :
    ∀ k : ℕ, y + (q : ℤ) * (k : ℤ) ≤ 2 * (Y : ℤ) →
      ‖w (y + (q : ℤ) * (k : ℤ)) - w y‖ ≤ (k : ℝ) * (A / (Y : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hhi
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    have hk_le : y + (q : ℤ) * (k : ℤ) ≤ 2 * (Y : ℤ) - (q : ℤ) := by
      have : y + (q : ℤ) * ((k + 1 : ℕ) : ℤ) = y + (q : ℤ) * (k : ℤ) + (q : ℤ) := by
        push_cast; ring
      omega
    have hmem : y + (q : ℤ) * (k : ℤ) ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ) - (q : ℤ)) := by
      rw [Finset.mem_Icc]
      refine ⟨?_, hk_le⟩
      have hmul : (0 : ℤ) ≤ (q : ℤ) * (k : ℤ) := mul_nonneg hq_nn (Int.natCast_nonneg k)
      omega
    have hsplit : w (y + (q : ℤ) * ((k + 1 : ℕ) : ℤ)) - w y =
        (w ((y + (q : ℤ) * (k : ℤ)) + (q : ℤ)) - w (y + (q : ℤ) * (k : ℤ))) +
        (w (y + (q : ℤ) * (k : ℤ)) - w y) := by
      have harg : y + (q : ℤ) * ((k + 1 : ℕ) : ℤ) = (y + (q : ℤ) * (k : ℤ)) + (q : ℤ) := by
        push_cast; ring
      rw [harg]; ring
    rw [hsplit]
    have hih := ih (by omega)
    have h1 := hstep _ hmem
    have hsum := (norm_add_le _ _).trans (add_le_add h1 hih)
    refine hsum.trans_eq ?_
    have _hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    have _hAnn : 0 ≤ A / (Y : ℝ) := div_nonneg hA0 _hYpos.le
    push_cast; ring

/-- Signed telescoping step bound for `y ∈ [1, Y]` and `h, h' ∈ [1, H]` with `q * H ≤ Y`. -/
private lemma norm_step_diff_le {Y q H : ℕ} {A : ℝ} (hY : 1 ≤ Y) (hA0 : 0 ≤ A)
    (hqH : q * H ≤ Y) {w : ℤ → ℂ}
    (hstep : ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ) - (q : ℤ)),
      ‖w (y + (q : ℤ)) - w y‖ ≤ A / (Y : ℝ))
    {y h h' : ℤ} (hy : y ∈ Finset.Icc (1 : ℤ) (Y : ℤ))
    (hh : h ∈ Finset.Icc (1 : ℤ) (H : ℤ)) (hh' : h' ∈ Finset.Icc (1 : ℤ) (H : ℤ)) :
    ‖w (y + (q : ℤ) * (h - h')) - w y‖ ≤ (H : ℝ) * (A / (Y : ℝ)) := by
  rw [Finset.mem_Icc] at hy hh hh'
  have hqH_Z : (q : ℤ) * (H : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hqH
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAY_nn : 0 ≤ A / (Y : ℝ) := div_nonneg hA0 hY_pos.le
  rcases le_total h' h with hle | hge
  · set k : ℕ := (h - h').toNat
    have hk_eq : (k : ℤ) = h - h' := Int.toNat_of_nonneg (by omega)
    have hk_le_H : k ≤ H := by omega
    have hhi : y + (q : ℤ) * (k : ℤ) ≤ 2 * (Y : ℤ) := by
      have hmul : (q : ℤ) * (k : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hk_le_H) (Int.natCast_nonneg q)
      omega
    rw [← hk_eq]
    refine (norm_step_add_nat_le hA0 hY hstep (by omega) k hhi).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le_H) hAY_nn
  · set k : ℕ := (h' - h).toNat
    have hk_eq : (k : ℤ) = h' - h := Int.toNat_of_nonneg (by omega)
    have hk_le_H : k ≤ H := by omega
    set z : ℤ := y + (q : ℤ) * (h - h')
    have hz_add : z + (q : ℤ) * (k : ℤ) = y := by
      dsimp [z]; rw [hk_eq]; ring
    have hz_lo : 1 - (Y : ℤ) ≤ z := by
      have hmul : (q : ℤ) * (k : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hk_le_H) (Int.natCast_nonneg q)
      omega
    have hz_hi : z + (q : ℤ) * (k : ℤ) ≤ 2 * (Y : ℤ) := by omega
    have hbd := norm_step_add_nat_le hA0 hY hstep hz_lo k hz_hi
    rw [hz_add, norm_sub_rev] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le_H) hAY_nn)

/-- Exact orthogonality total mass of the `3Y` Fejér kernel `m b = ‖(1/H) ∑_{h=1}^H e(b q h / (3Y))‖²`. -/
private lemma sum_fejer_kernel_eq {Y q H : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hqH : q * H ≤ Y) :
    let R : ℕ := 3 * Y
    let Khat : ℕ → ℂ := fun b =>
      ((H : ℂ)⁻¹) * ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
        Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ))
    ∑ b ∈ Finset.range R, ‖Khat b‖ ^ 2 = (R : ℝ) / (H : ℝ) := by
  intro R Khat
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hH0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH0R : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : ((∑ b ∈ Finset.range R, ‖Khat b‖ ^ 2 : ℝ) : ℂ) = (((R : ℝ) / (H : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ b ∈ Finset.range R,
        ((‖Khat b‖ ^ 2 : ℝ) : ℂ) =
        ((H : ℂ)⁻¹) ^ 2 * ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
          Peluse.eC (((b : ℝ) * (((q : ℤ) * (h - h') : ℤ) : ℝ)) / (R : ℝ)) := by
      intro b _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [Khat]
      rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum (starRingEnd ℂ)]
      have hmul : (((H : ℂ)⁻¹) * ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ))) *
          (((H : ℂ)⁻¹) * ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            (starRingEnd ℂ) (Peluse.eC (((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ)))) =
          ((H : ℂ)⁻¹) ^ 2 *
            ((∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
              Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ))) *
             (∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
              (starRingEnd ℂ) (Peluse.eC (((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ))))) := by
        ring
      rw [hmul, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
      rw [← Complex.star_def, Peluse.star_eC, ← Peluse.eC_add]
      congr 1
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
        ∑ b ∈ Finset.range R, ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
          Peluse.eC (((b : ℝ) * (((q : ℤ) * (h - h') : ℤ) : ℝ)) / (R : ℝ)) = (R : ℂ) := by
      intro h hh
      rw [Finset.sum_comm]
      have hdvd_eq : ∀ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
          ∑ b ∈ Finset.range R,
            Peluse.eC (((b : ℝ) * (((q : ℤ) * (h - h') : ℤ) : ℝ)) / (R : ℝ)) =
          if h' = h then (R : ℂ) else 0 := by
        intro h' hh'
        rw [Peluse.sum_eC_range_div R hR1 ((q : ℤ) * (h - h'))]
        have hiff : (R : ℤ) ∣ (q : ℤ) * (h - h') ↔ h' = h := by
          rw [Finset.mem_Icc] at hh hh'
          have hqH_Z : (q : ℤ) * (H : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hqH
          constructor
          · rintro ⟨k, hk⟩
            have hlt1 : -((R : ℤ)) < (q : ℤ) * (h - h') := by
              have : -(H : ℤ) < h - h' := by omega
              have h1 : (q : ℤ) * (-(H : ℤ)) < (q : ℤ) * (h - h') :=
                mul_lt_mul_of_pos_left this (by exact_mod_cast (show 0 < q by omega))
              dsimp [R]; linarith
            have hlt2 : (q : ℤ) * (h - h') < (R : ℤ) := by
              have : h - h' < (H : ℤ) := by omega
              have h1 : (q : ℤ) * (h - h') < (q : ℤ) * (H : ℤ) :=
                mul_lt_mul_of_pos_left this (by exact_mod_cast (show 0 < q by omega))
              dsimp [R]; linarith
            rw [hk] at hlt1 hlt2
            have hk0 : k = 0 := by nlinarith
            subst hk0
            simp only [mul_zero] at hk
            have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
            have hsub0 : h - h' = 0 := (mul_eq_zero.mp hk).resolve_left hqne
            omega
          · rintro rfl; simp
        simp only [hiff]
      rw [Finset.sum_congr rfl hdvd_eq, Finset.sum_ite_eq' (Finset.Icc (1 : ℤ) (H : ℤ)) h]
      simp only [eq_true hh, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Int.card_Icc]
    have hcard : ((H : ℤ) + 1 - 1).toNat = H := by omega
    rw [hcard, nsmul_eq_mul]
    push_cast
    field_simp [hH0]
  exact_mod_cast hC

/-! ## Section 2: Main Polynomial-Free `3Y` Fejér `y`-Mode Selection Theorems -/

/-- **Theorem 1A (`exists_single_y_mode_of_step_variation_blocks`)**:
Block-indexed sum-of-norms version (handles both intermediate `m + 1 < k` and top `m + 1 = k`
slots simultaneously): given a `1`-bounded `q`-step slowly-varying weight `W x y` on
`y ∈ [1 - Y, 2Y]` with `‖W x (y + q) - W x y‖ ≤ A / Y` on `y ∈ [1 - Y, 2Y - q]`, if
`∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ [1, Y], W x y * F t x y‖ ≥ ρ * (∑ t ∈ T_idx, |B t|) * Y`,
then there is a **SINGLE global frequency** `b ∈ Finset.range (3 * Y)` (independent of `t` and `x`)
and a **SINGLE `1`-bounded `c : ℤ → ℂ`** (supported on `T_idx.biUnion B`) such that
`∑ t ∈ T_idx, ‖∑ x ∈ B t, c x * ∑ y ∈ [1, Y], Common.eC (b * y / (3 * Y)) * F t x y‖ ≥ (1 / 96) * ρ^2 / max (A + q) 1 * (∑ t ∈ T_idx, |B t|) * Y`. -/
theorem exists_single_y_mode_of_step_variation_blocks {τ : Type*}
    {Y q : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q)
    {T_idx : Finset τ} {B : τ → Finset ℤ} {ρ A : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hA0 : 0 ≤ A)
    {W : ℤ → ℤ → ℂ} {F : τ → ℤ → ℤ → ℂ}
    (hW1 : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ)), ‖W x y‖ ≤ 1)
    (hWstep : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ) - (q : ℤ)),
      ‖W x (y + (q : ℤ)) - W x y‖ ≤ A / (Y : ℝ))
    (hF1 : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F t x y‖ ≤ 1)
    (hCorr : ρ * ((∑ t ∈ T_idx, ((B t).card : ℝ)) * (Y : ℝ)) ≤
      ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y‖) :
    ∃ (b : ℕ) (c : ℤ → ℂ),
      b ∈ Finset.range (3 * Y) ∧
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ T_idx.biUnion B → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A + (q : ℝ)) 1 *
          ((∑ t ∈ T_idx, ((B t).card : ℝ)) * (Y : ℝ)) ≤
        ∑ t ∈ T_idx, ‖∑ x ∈ B t, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (((b : ℝ) * (y : ℝ)) / ((3 * Y : ℕ) : ℝ)) * F t x y‖ := by
  let R : ℕ := 3 * Y
  let S : Finset ℤ := Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ))
  let I_all : Finset ℤ := T_idx.biUnion B
  let TotB : ℝ := ∑ t ∈ T_idx, ((B t).card : ℝ)
  have hTotB_nn : 0 ≤ TotB := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSsub : S ⊆ Finset.Icc (1 - (Y : ℤ)) ((1 - (Y : ℤ)) + (R : ℤ) - 1) := by
    intro z hz
    dsimp [S, R] at hz ⊢
    rw [Finset.mem_Icc] at hz ⊢
    omega
  have hScard : S.card = R := by
    dsimp [S, R]
    rw [Int.card_Icc]
    omega
  have hIccY_card : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by
    rw [Int.card_Icc]; omega
  -- Normalized Fourier coefficients c_raw b x = (1 / R) * dftS R S (W x) b (zero outside I_all)
  let c_raw : ℕ → ℤ → ℂ := fun b x =>
    if x ∈ I_all then ((R : ℂ)⁻¹) * Peluse.dftS R S (W x) b else 0
  have hc_bdd : ∀ b : ℕ, ∀ x : ℤ, ‖c_raw b x‖ ≤ 1 := by
    intro b x
    dsimp [c_raw]
    split_ifs with hx
    · obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hdft_le : ‖Peluse.dftS R S (W x) b‖ ≤ (R : ℝ) := by
        unfold Peluse.dftS
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ z ∈ S, ‖W x z * Peluse.eC (-(((b : ℝ) * (z : ℝ)) / (R : ℝ)))‖
            ≤ ∑ _z ∈ S, (1 : ℝ) := by
              refine Finset.sum_le_sum fun z hz => ?_
              rw [norm_mul, Peluse.norm_eC, mul_one]
              exact hW1 t ht x hxt z hz
          _ = (R : ℝ) := by rw [Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      have h1 := mul_le_mul_of_nonneg_left hdft_le (inv_nonneg.mpr hRpos.le)
      rwa [inv_mul_cancel₀ hRpos.ne'] at h1
    · simp
  have hc_supp : ∀ b : ℕ, ∀ x : ℤ, x ∉ I_all → c_raw b x = 0 := by
    intro b x hx
    dsimp [c_raw]
    simp only [eq_false hx, ↓reduceIte]
  let Score : ℕ → ℝ := fun b =>
    ∑ t ∈ T_idx, ‖∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
      Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y‖
  have hRngNE : (Finset.range R).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨b_max, hb_mem, hb_max⟩ := Finset.exists_max_image (Finset.range R) Score hRngNE
  let M : ℝ := max (A + (q : ℝ)) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_ge_Aq : A + (q : ℝ) ≤ M := le_max_left _ _
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_le_M : A ≤ M := by linarith
  have hq_le_M : (q : ℝ) ≤ M := by linarith
  set H : ℕ := ⌊ρ * (Y : ℝ) / (8 * M)⌋₊
  by_cases hH0 : H = 0
  · -- Case 1: H = 0 ⇒ ρ * Y < 8 * M ⇒ R = 3Y < 24 * M / ρ; direct 3Y-mode expansion!
    have hlt1 : ρ * (Y : ℝ) / (8 * M) < 1 := by
      have := Nat.lt_floor_add_one (ρ * (Y : ℝ) / (8 * M))
      change ρ * (Y : ℝ) / (8 * M) < (H : ℝ) + 1 at this
      rw [hH0] at this
      simpa using this
    have hR_lt : (R : ℝ) < 24 * M / ρ := by
      have h1 : ρ * (Y : ℝ) < 8 * M := (div_lt_one (by positivity)).mp hlt1
      have hR_eq : (R : ℝ) = 3 * (Y : ℝ) := by dsimp [R]; push_cast; ring
      rw [hR_eq, lt_div_iff₀ hρ0]
      linarith
    have hexpand_t : ∀ t ∈ T_idx,
        (∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y) =
        ∑ b ∈ Finset.range R, ∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y := by
      intro t ht
      have hpt : ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          W x y * F t x y = ∑ b ∈ Finset.range R,
            c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y) := by
        intro x hxt y hy
        have hxI : x ∈ I_all := Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩
        have hyS : y ∈ S := by
          dsimp [S]; rw [Finset.mem_Icc] at hy ⊢; omega
        have hinv := (Peluse.dftS_inversion hR1 hSsub (W x) hyS).symm
        rw [hinv, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [c_raw]
        simp only [eq_true hxI, ↓reduceIte, eC_eq_peluse]
        ring
      calc
        ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y
          = ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ b ∈ Finset.range R,
              c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hpt x hx y hy
        _ = ∑ x ∈ B t, ∑ b ∈ Finset.range R, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b ∈ Finset.range R, ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y) :=
            Finset.sum_comm
        _ = ∑ b ∈ Finset.range R, ∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hsum_le : ρ * (TotB * (Y : ℝ)) ≤ (R : ℝ) * Score b_max := by
      have h1 : ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y‖ ≤
          ∑ b ∈ Finset.range R, Score b := by
        calc
          ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y‖
            = ∑ t ∈ T_idx, ‖∑ b ∈ Finset.range R, ∑ x ∈ B t, c_raw b x *
                ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y‖ :=
              Finset.sum_congr rfl fun t ht => by rw [hexpand_t t ht]
          _ ≤ ∑ t ∈ T_idx, ∑ b ∈ Finset.range R, ‖∑ x ∈ B t, c_raw b x *
                ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ = ∑ b ∈ Finset.range R, Score b := Finset.sum_comm
      refine hCorr.trans (h1.trans ?_)
      calc
        ∑ b ∈ Finset.range R, Score b ≤ ∑ _b ∈ Finset.range R, Score b_max :=
          Finset.sum_le_sum fun b hb => hb_max b hb
        _ = (R : ℝ) * Score b_max := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcoeff : (1 / 96 : ℝ) * ρ ^ 2 / M ≤ ρ / (R : ℝ) := by
      rw [div_le_div_iff₀ hM_pos hRpos]
      have h1 : (R : ℝ) * ρ < 24 * M := by rwa [lt_div_iff₀ hρ0] at hR_lt
      have h2 : (1 / 96 : ℝ) * ρ ^ 2 * (R : ℝ) ≤ (1 / 4 : ℝ) * ρ * M := by
        have hmul := mul_le_mul_of_nonneg_left h1.le (show (0 : ℝ) ≤ (1 / 96 : ℝ) * ρ by positivity)
        linarith [show (1 / 96 : ℝ) * ρ * ((R : ℝ) * ρ) = (1 / 96 : ℝ) * ρ ^ 2 * (R : ℝ) by ring,
          show (1 / 96 : ℝ) * ρ * (24 * M) = (1 / 4 : ℝ) * ρ * M by ring]
      nlinarith [mul_pos hρ0 hM_pos]
    refine ⟨b_max, c_raw b_max, hb_mem, hc_bdd b_max, hc_supp b_max, ?_⟩
    have hdiv : ρ / (R : ℝ) * (TotB * (Y : ℝ)) ≤ Score b_max := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hRpos]
      linarith
    exact (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hTotB_nn hYpos.le)).trans hdiv
  · -- Case 2: 1 ≤ H; Fejér double average V_x(y) = E_{1≤h,h'≤H} W_x(y + q(h - h'))!
    have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hH_le_real : (H : ℝ) ≤ ρ * (Y : ℝ) / (8 * M) := Nat.floor_le (by positivity)
    have hqH : q * H ≤ Y := by
      have hR_bd : ((q * H : ℕ) : ℝ) ≤ (Y : ℝ) := by
        push_cast
        have h1 : (q : ℝ) * (H : ℝ) ≤ (q : ℝ) * (ρ * (Y : ℝ) / (8 * M)) :=
          mul_le_mul_of_nonneg_left hH_le_real hqR_pos.le
        have h2 : (q : ℝ) * (ρ * (Y : ℝ) / (8 * M)) ≤ M * (1 * (Y : ℝ) / (8 * M)) := by
          have hnum : ρ * (Y : ℝ) ≤ 1 * (Y : ℝ) := mul_le_mul_of_nonneg_right hρ1 hYpos.le
          have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ 8 * M by positivity)
          exact mul_le_mul hq_le_M hdiv (by positivity) hM_pos.le
        have h3 : M * (1 * (Y : ℝ) / (8 * M)) = (Y : ℝ) / 8 := by field_simp [hM_pos.ne']
        linarith
      exact_mod_cast hR_bd
    have hHA_le : (H : ℝ) * (A / (Y : ℝ)) ≤ ρ / 8 := by
      have h1 : (H : ℝ) * (A / (Y : ℝ)) ≤ (ρ * (Y : ℝ) / (8 * M)) * (M / (Y : ℝ)) :=
        mul_le_mul hH_le_real (div_le_div_of_nonneg_right hA_le_M hYpos.le) (by positivity) (by positivity)
      refine h1.trans_eq ?_
      field_simp [hM_pos.ne', hYpos.ne']
    let V : ℤ → ℤ → ℂ := fun x y =>
      ((H : ℂ)⁻¹) ^ 2 * ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
        W x (y + (q : ℤ) * (h - h'))
    have hIccH_card : (Finset.Icc (1 : ℤ) (H : ℤ)).card = H := by
      rw [Int.card_Icc]; omega
    -- Step 2a: Pointwise replacement error ‖V x y - W x y‖ ≤ ρ / 8 on x ∈ B t, y ∈ [1, Y]
    have hVW_err : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖V x y - W x y‖ ≤ ρ / 8 := by
      intro t ht x hxt y hy
      have hW_avg : W x y = ((H : ℂ)⁻¹) ^ 2 *
          ∑ _h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ _h' ∈ Finset.Icc (1 : ℤ) (H : ℤ), W x y := by
        simp only [Finset.sum_const, hIccH_card, nsmul_eq_mul]
        have hH0C : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hH0C]
      have hdiff : V x y - W x y = ((H : ℂ)⁻¹) ^ 2 *
          ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            (W x (y + (q : ℤ) * (h - h')) - W x y) := by
        dsimp only [V]
        conv_lhs => arg 2; rw [hW_avg]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_sub_distrib]
      rw [hdiff, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      have hsum_bd : ‖∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            (W x (y + (q : ℤ) * (h - h')) - W x y)‖ ≤ (H : ℝ) ^ 2 * (ρ / 8) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
              ‖∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ), (W x (y + (q : ℤ) * (h - h')) - W x y)‖
            ≤ ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
                ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ), ‖W x (y + (q : ℤ) * (h - h')) - W x y‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ ≤ ∑ _h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
                ∑ _h' ∈ Finset.Icc (1 : ℤ) (H : ℤ), (ρ / 8) :=
              Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' =>
                (norm_step_diff_le hY hA0 hqH (hWstep t ht x hxt) hy hh hh').trans hHA_le
          _ = (H : ℝ) ^ 2 * (ρ / 8) := by
              simp only [Finset.sum_const, hIccH_card, nsmul_eq_mul]; ring
      have hmul := mul_le_mul_of_nonneg_left hsum_bd (pow_nonneg (inv_nonneg.mpr hH_pos.le) 2)
      refine hmul.trans_eq ?_
      field_simp [hH_pos.ne']
    -- Step 2b: Block-wise triangle inequality ⇒ ∑_t ‖... V ...‖ ≥ (1/2) ρ * TotB * Y
    have hV_corr : (1 / 2 : ℝ) * ρ * (TotB * (Y : ℝ)) ≤
        ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y‖ := by
      have hblock : ∀ t ∈ T_idx,
          ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y‖ ≤
            ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y‖ +
            (ρ / 8) * (((B t).card : ℝ) * (Y : ℝ)) := by
        intro t ht
        have hsub_le : ‖(∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y) -
              (∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y)‖ ≤
            (ρ / 8) * (((B t).card : ℝ) * (Y : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ x ∈ B t, ‖(∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y) -
                (∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y)‖
              ≤ ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖(W x y - V x y) * F t x y‖ := by
                refine Finset.sum_le_sum fun x _ => ?_
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
                rw [sub_mul]
            _ ≤ ∑ _x ∈ B t, ∑ _y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), (ρ / 8) := by
                refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
                rw [norm_mul, norm_sub_rev]
                exact (mul_le_mul (hVW_err t ht x hx y hy) (hF1 t ht x hx y hy)
                  (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
            _ = (ρ / 8) * (((B t).card : ℝ) * (Y : ℝ)) := by
                simp only [Finset.sum_const, hIccY_card, nsmul_eq_mul]; ring
        have htri := norm_add_le
          ((∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F t x y) -
           (∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y))
          (∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y)
        rw [sub_add_cancel] at htri
        linarith
      have hsum_blk := (Finset.sum_le_sum hblock).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul])
      have hTotY_nn : 0 ≤ TotB * (Y : ℝ) := mul_nonneg hTotB_nn hYpos.le
      nlinarith [hCorr, hsum_blk]
    -- Step 2c: Exact Fejér Fourier expansion V x y = ∑_b m b * c_raw b x * eC(b y / R)
    let Khat : ℕ → ℂ := fun b =>
      ((H : ℂ)⁻¹) * ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ),
        Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ))
    let m : ℕ → ℝ := fun b => ‖Khat b‖ ^ 2
    have hV_fourier : ∀ x ∈ I_all, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        V x y = ∑ b ∈ Finset.range R,
          ((m b : ℝ) : ℂ) * c_raw b x * Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) := by
      intro x hx y hy
      have hshift_mem : ∀ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∀ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
          y + (q : ℤ) * (h - h') ∈ S := by
        intro h hh h' hh'
        rw [Finset.mem_Icc] at hy hh hh'
        dsimp [S]; rw [Finset.mem_Icc]
        have hqH_Z : (q : ℤ) * (H : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hqH
        have h1 : (q : ℤ) * (h - h') ≤ (q : ℤ) * (H : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg q)
        have h2 : (q : ℤ) * (-(H : ℤ)) ≤ (q : ℤ) * (h - h') :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg q)
        have hneg : (q : ℤ) * (-(H : ℤ)) = -((q : ℤ) * (H : ℤ)) := by ring
        constructor <;> linarith
      have hinv_hh : ∀ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∀ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
          W x (y + (q : ℤ) * (h - h')) =
          ∑ b ∈ Finset.range R,
            c_raw b x * Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) *
            Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ)) *
            (starRingEnd ℂ) (Peluse.eC (((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ))) := by
        intro h hh h' hh'
        have hinv := (Peluse.dftS_inversion hR1 hSsub (W x) (hshift_mem h hh h' hh')).symm
        rw [hinv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [c_raw]
        simp only [eq_true hx, ↓reduceIte, eC_eq_peluse]
        rw [← Complex.star_def, Peluse.star_eC]
        have hec : Peluse.eC (((b : ℝ) * ((y + (q : ℤ) * (h - h') : ℤ) : ℝ)) / (R : ℝ)) =
            Peluse.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) *
            Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ)) *
            Peluse.eC (-(((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ))) := by
          rw [← Peluse.eC_add, ← Peluse.eC_add]
          congr 1; push_cast; ring
        rw [hec]; ring
      dsimp only [V]
      rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => hinv_hh h hh h' hh']
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hm_eq : ((m b : ℝ) : ℂ) = ((H : ℂ)⁻¹) ^ 2 *
          (∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ))) *
          (∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            (starRingEnd ℂ) (Peluse.eC (((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ)))) := by
        dsimp only [m, Khat]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          map_mul, map_inv₀, Complex.conj_natCast, map_sum (starRingEnd ℂ)]
        ring
      rw [hm_eq]
      have hfac : (∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            c_raw b x * Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) *
            Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ)) *
            (starRingEnd ℂ) (Peluse.eC (((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ)))) =
          (c_raw b x * Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ))) *
          ((∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), Peluse.eC (((b : ℝ) * (q : ℝ) * (h : ℝ)) / (R : ℝ))) *
           (∑ h' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
            (starRingEnd ℂ) (Peluse.eC (((b : ℝ) * (q : ℝ) * (h' : ℝ)) / (R : ℝ))))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => by ring
      rw [hfac]; ring
    -- Step 2d: Weighted triangle inequality per block + total mass ∑ m_b = R / H
    have hV_expand_t : ∀ t ∈ T_idx,
        (∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y) =
        ∑ b ∈ Finset.range R, ((m b : ℝ) : ℂ) *
          ∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y := by
      intro t ht
      calc
        ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y
          = ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ b ∈ Finset.range R,
              ((m b : ℝ) : ℂ) * (c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y)) := by
            refine Finset.sum_congr rfl fun x hxt => Finset.sum_congr rfl fun y hy => ?_
            have hxI : x ∈ I_all := Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩
            rw [hV_fourier x hxI y hy, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x ∈ B t, ∑ b ∈ Finset.range R, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              ((m b : ℝ) : ℂ) * (c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b ∈ Finset.range R, ∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              ((m b : ℝ) : ℂ) * (c_raw b x * (Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y)) :=
            Finset.sum_comm
        _ = ∑ b ∈ Finset.range R, ((m b : ℝ) : ℂ) *
              ∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hmass : ∑ b ∈ Finset.range R, m b = (R : ℝ) / (H : ℝ) :=
      sum_fejer_kernel_eq hY hq hH1 hqH
    have hTmax_bd : (1 / 2 : ℝ) * ρ * (TotB * (Y : ℝ)) ≤ ((R : ℝ) / (H : ℝ)) * Score b_max := by
      have h1 : ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y‖ ≤
          ∑ b ∈ Finset.range R, m b * Score b := by
        calc
          ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), V x y * F t x y‖
            = ∑ t ∈ T_idx, ‖∑ b ∈ Finset.range R, ((m b : ℝ) : ℂ) *
                ∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y‖ :=
              Finset.sum_congr rfl fun t ht => by rw [hV_expand_t t ht]
          _ ≤ ∑ t ∈ T_idx, ∑ b ∈ Finset.range R, m b *
                ‖∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y‖ := by
              refine Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans ?_
              refine Finset.sum_le_sum fun b _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          _ = ∑ b ∈ Finset.range R, ∑ t ∈ T_idx, m b *
                ‖∑ x ∈ B t, c_raw b x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  Common.eC (((b : ℝ) * (y : ℝ)) / (R : ℝ)) * F t x y‖ := Finset.sum_comm
          _ = ∑ b ∈ Finset.range R, m b * Score b :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      refine hV_corr.trans (h1.trans ?_)
      calc
        ∑ b ∈ Finset.range R, m b * Score b ≤ ∑ b ∈ Finset.range R, m b * Score b_max :=
          Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hb_max b hb) (sq_nonneg _)
        _ = (∑ b ∈ Finset.range R, m b) * Score b_max := (Finset.sum_mul _ _ _).symm
        _ = ((R : ℝ) / (H : ℝ)) * Score b_max := by rw [hmass]
    -- Step 2e: Lower bound H ≥ ρ * Y / (16 * M) ⇒ (1/2) ρ / (R / H) ≥ ρ^2 / (96 * M)
    have hH_ge : ρ * (Y : ℝ) / (16 * M) ≤ (H : ℝ) := by
      have h1 : ρ * (Y : ℝ) / (8 * M) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      have hdiv2 : ρ * (Y : ℝ) / (16 * M) = (ρ * (Y : ℝ) / (8 * M)) / 2 := by ring
      linarith
    have hcoeff : (1 / 96 : ℝ) * ρ ^ 2 / M ≤ (1 / 2 : ℝ) * ρ * (H : ℝ) / (R : ℝ) := by
      have hR_eq : (R : ℝ) = 3 * (Y : ℝ) := by dsimp [R]; push_cast; ring
      rw [hR_eq, div_le_div_iff₀ hM_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hH_ge (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ρ * M by positivity)
      have heq1 : (1 / 2 : ℝ) * ρ * M * (ρ * (Y : ℝ) / (16 * M)) = (1 / 32 : ℝ) * ρ ^ 2 * (Y : ℝ) := by
        field_simp [hM_pos.ne']; ring
      rw [heq1] at hmul
      linarith
    refine ⟨b_max, c_raw b_max, hb_mem, hc_bdd b_max, hc_supp b_max, ?_⟩
    have hdiv : (1 / 2 : ℝ) * ρ * (H : ℝ) / (R : ℝ) * (TotB * (Y : ℝ)) ≤ Score b_max := by
      have h1 := mul_le_mul_of_nonneg_left hTmax_bd (show (0 : ℝ) ≤ (H : ℝ) / (R : ℝ) by positivity)
      have hl : (H : ℝ) / (R : ℝ) * ((1 / 2 : ℝ) * ρ * (TotB * (Y : ℝ))) =
          (1 / 2 : ℝ) * ρ * (H : ℝ) / (R : ℝ) * (TotB * (Y : ℝ)) := by ring
      have hr : (H : ℝ) / (R : ℝ) * ((R : ℝ) / (H : ℝ) * Score b_max) = Score b_max := by
        field_simp [hH_pos.ne', hRpos.ne']
      rw [hl, hr] at h1
      exact h1
    exact (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hTotB_nn hYpos.le)).trans hdiv

/-- **Theorem 1B (`exists_single_y_mode_of_step_variation`)**:
Single-block specialization (`T_idx = {()}`) of `exists_single_y_mode_of_step_variation_blocks`. -/
theorem exists_single_y_mode_of_step_variation
    {Y q : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q)
    {I : Finset ℤ} {ρ A : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hA0 : 0 ≤ A)
    {W F : ℤ → ℤ → ℂ}
    (hW1 : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ)), ‖W x y‖ ≤ 1)
    (hWstep : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ) - (q : ℤ)),
      ‖W x (y + (q : ℤ)) - W x y‖ ≤ A / (Y : ℝ))
    (hF1 : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F x y‖ ≤ 1)
    (hCorr : ρ * ((I.card : ℝ) * (Y : ℝ)) ≤
      ‖∑ x ∈ I, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W x y * F x y‖) :
    ∃ (b : ℕ) (c : ℤ → ℂ),
      b ∈ Finset.range (3 * Y) ∧
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ I → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A + (q : ℝ)) 1 * ((I.card : ℝ) * (Y : ℝ)) ≤
        ‖∑ x ∈ I, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (((b : ℝ) * (y : ℝ)) / ((3 * Y : ℕ) : ℝ)) * F x y‖ := by
  have h := exists_single_y_mode_of_step_variation_blocks
    (T_idx := ({()} : Finset Unit)) (B := fun _ => I) (F := fun _ => F)
    hY hq hρ0 hρ1 hA0
    (fun _ _ x hx y hy => hW1 x hx y hy)
    (fun _ _ x hx y hy => hWstep x hx y hy)
    (fun _ _ x hx y hy => hF1 x hx y hy)
    (by simpa using hCorr)
  simpa using h

/-! ## Section 3: Polynomial Step-Lipschitz Product Variation (`poly_step_lipschitz_prod_variation`) -/

/-- `ℓ¹` coefficient norm `∑_{t ≤ deg P} |coeff_t(P)|` of an integer polynomial `P`. -/
def polyCoeffNorm (P : Polynomial ℤ) : ℝ :=
  ∑ t ∈ Finset.range (P.natDegree + 1), ((P.coeff t).natAbs : ℝ)

lemma polyCoeffNorm_nonneg (P : Polynomial ℤ) : 0 ≤ polyCoeffNorm P :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Signed integer-step Lipschitz bound from `PeluseExt.IsStepLipschitz`. -/
lemma isStepLipschitz_mul_int {q : ℕ} {L : ℝ} {ψ : ℤ → ℂ}
    (h : PeluseExt.IsStepLipschitz q L ψ) (n m : ℤ) :
    ‖ψ (n + m * (q : ℤ)) - ψ n‖ ≤ (m.natAbs : ℝ) * L := by
  rcases le_total 0 m with hpos | hneg
  · set k : ℕ := m.toNat
    have hk : (k : ℤ) = m := Int.toNat_of_nonneg hpos
    have hnatAbs : m.natAbs = k := by omega
    rw [hnatAbs, ← hk]
    simpa [Nat.cast_mul] using PeluseExt.isStepLipschitz_mul_nat (m := k) h n
  · set k : ℕ := (-m).toNat
    have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hnatAbs : m.natAbs = k := by omega
    have hstep := PeluseExt.isStepLipschitz_mul_nat (m := k) h (n + m * (q : ℤ))
    have harg : n + m * (q : ℤ) + ((k * q : ℕ) : ℤ) = n := by
      push_cast; rw [hk]; ring
    rw [harg, norm_sub_rev] at hstep
    rwa [hnatAbs]

/-- Upper bound on `|P(y + q) - P(y)|` when `|y| ≤ 2Y` and `|y + q| ≤ 2Y` (`1 ≤ Y`, `1 ≤ deg P`). -/
private lemma abs_poly_eval_add_sub_le {Y q : ℕ} (hY : 1 ≤ Y) (P : Polynomial ℤ)
    (hdeg : 1 ≤ P.natDegree) {y : ℤ}
    (hy_lo : 1 - (Y : ℤ) ≤ y) (hy_hi : y ≤ 2 * (Y : ℤ) - (q : ℤ)) :
    |((P.eval (y + (q : ℤ)) - P.eval y : ℤ) : ℝ)| ≤
      (q : ℝ) * (polyCoeffNorm P * (P.natDegree : ℝ) * 2 ^ (P.natDegree - 1)) *
        (Y : ℝ) ^ (P.natDegree - 1) := by
  set d : ℕ := P.natDegree
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have h2Y_ge1 : (1 : ℝ) ≤ 2 * (Y : ℝ) := by linarith
  have hy_abs : |(y : ℝ)| ≤ 2 * (Y : ℝ) := by
    rw [abs_le]
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    constructor
    · exact_mod_cast (show -(2 * (Y : ℤ)) ≤ y by omega)
    · exact_mod_cast (show y ≤ 2 * (Y : ℤ) by omega)
  have hz_abs : |((y + (q : ℤ) : ℤ) : ℝ)| ≤ 2 * (Y : ℝ) := by
    rw [abs_le]
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    constructor
    · exact_mod_cast (show -(2 * (Y : ℤ)) ≤ y + (q : ℤ) by omega)
    · exact_mod_cast (show y + (q : ℤ) ≤ 2 * (Y : ℤ) by omega)
  have heval : P.eval (y + (q : ℤ)) - P.eval y =
      ∑ t ∈ Finset.range (d + 1), P.coeff t * ((y + (q : ℤ)) ^ t - y ^ t) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [heval, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ t ∈ Finset.range (d + 1),
      |((P.coeff t * ((y + (q : ℤ)) ^ t - y ^ t) : ℤ) : ℝ)| ≤
        ((P.coeff t).natAbs : ℝ) * ((q : ℝ) * ((d : ℝ) * 2 ^ (d - 1)) * (Y : ℝ) ^ (d - 1)) := by
    intro t ht
    have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [Int.cast_mul, abs_mul, show |((P.coeff t : ℤ) : ℝ)| = ((P.coeff t).natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp; positivity
    · have hgeom : ((y + (q : ℤ) : ℤ) : ℝ) ^ t - (y : ℝ) ^ t =
          (q : ℝ) * ∑ r ∈ Finset.range t, ((y + (q : ℤ) : ℤ) : ℝ) ^ r * (y : ℝ) ^ (t - 1 - r) := by
        have h := geom_sum₂_mul ((y + (q : ℤ) : ℤ) : ℝ) (y : ℝ) t
        have hsub : ((y + (q : ℤ) : ℤ) : ℝ) - (y : ℝ) = (q : ℝ) := by push_cast; ring
        rw [hsub, mul_comm] at h
        exact h.symm
      rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, hgeom, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      have hsum_le : |∑ r ∈ Finset.range t, ((y + (q : ℤ) : ℤ) : ℝ) ^ r * (y : ℝ) ^ (t - 1 - r)| ≤
          ((d : ℝ) * 2 ^ (d - 1)) * (Y : ℝ) ^ (d - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpow_le : ∀ r ∈ Finset.range t,
            |((y + (q : ℤ) : ℤ) : ℝ) ^ r * (y : ℝ) ^ (t - 1 - r)| ≤
              (2 * (Y : ℝ)) ^ (d - 1) := by
          intro r hr
          have hr_lt : r < t := Finset.mem_range.mp hr
          rw [abs_mul, abs_pow, abs_pow]
          have h1 : |((y + (q : ℤ) : ℤ) : ℝ)| ^ r * |(y : ℝ)| ^ (t - 1 - r) ≤
              (2 * (Y : ℝ)) ^ r * (2 * (Y : ℝ)) ^ (t - 1 - r) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz_abs r)
              (pow_le_pow_left₀ (abs_nonneg _) hy_abs (t - 1 - r)) (by positivity) (by positivity)
          rw [← pow_add, show r + (t - 1 - r) = t - 1 by omega] at h1
          exact h1.trans (pow_le_pow_right₀ h2Y_ge1 (by omega))
        calc
          ∑ r ∈ Finset.range t, |((y + (q : ℤ) : ℤ) : ℝ) ^ r * (y : ℝ) ^ (t - 1 - r)|
            ≤ ∑ _r ∈ Finset.range t, (2 * (Y : ℝ)) ^ (d - 1) := Finset.sum_le_sum hpow_le
          _ = (t : ℝ) * (2 * (Y : ℝ)) ^ (d - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (2 * (Y : ℝ)) ^ (d - 1) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast ht_le) (by positivity)
          _ = ((d : ℝ) * 2 ^ (d - 1)) * (Y : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
      have hmul := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg q)
      linarith [show (q : ℝ) * (((d : ℝ) * 2 ^ (d - 1)) * (Y : ℝ) ^ (d - 1)) =
        (q : ℝ) * ((d : ℝ) * 2 ^ (d - 1)) * (Y : ℝ) ^ (d - 1) by ring]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  dsimp only [polyCoeffNorm, d]
  linarith [show (∑ t ∈ Finset.range (P.natDegree + 1), ((P.coeff t).natAbs : ℝ)) *
      ((q : ℝ) * ((P.natDegree : ℝ) * 2 ^ (P.natDegree - 1)) * (Y : ℝ) ^ (P.natDegree - 1)) =
      (q : ℝ) * ((∑ t ∈ Finset.range (P.natDegree + 1), ((P.coeff t).natAbs : ℝ)) *
        (P.natDegree : ℝ) * 2 ^ (P.natDegree - 1)) * (Y : ℝ) ^ (P.natDegree - 1) by ring]

/-- Product of `1`-bounded complex numbers has norm `≤ 1`. -/
private lemma norm_prod_le_one {ι : Type*} (S_idx : Finset ι) (u : ι → ℂ)
    (hu : ∀ i ∈ S_idx, ‖u i‖ ≤ 1) : ‖∏ i ∈ S_idx, u i‖ ≤ 1 := by
  induction S_idx using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    exact (mul_le_mul (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Telescoping bound `‖∏_{i ∈ S} u i - ∏_{i ∈ S} v i‖ ≤ ∑_{i ∈ S} ‖u i - v i‖` for `1`-bounded factors. -/
private lemma norm_prod_sub_prod_le {ι : Type*} (S_idx : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ S_idx, ‖u i‖ ≤ 1) (hv : ∀ i ∈ S_idx, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ S_idx, u i - ∏ i ∈ S_idx, v i‖ ≤ ∑ i ∈ S_idx, ‖u i - v i‖ := by
  induction S_idx using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        (u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    rw [hsplit]
    have hprod_u : ‖∏ i ∈ s, u i‖ ≤ 1 :=
      norm_prod_le_one s u fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have h1 : ‖(u a - v a) * ∏ i ∈ s, u i‖ ≤ ‖u a - v a‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hprod_u
    have h2 : ‖v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hv a (Finset.mem_insert_self a s))).trans ?_
      exact ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
        (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Explicit polynomial step-variation constant `A` for a finite product of `IsStepLipschitz` functions
composed with integer polynomials `P_i` (`deg P_i ≥ 1`), with common step `q = ∏_{i ∈ S_idx} q_i`. -/
def polyStepVarBound {ι : Type*} (S_idx : Finset ι)
    (P : ι → Polynomial ℤ) (q_i : ι → ℕ) (A_i : ι → ℝ) : ℝ :=
  let q : ℕ := ∏ i ∈ S_idx, q_i i
  ∑ i ∈ S_idx,
    A_i i * ((q : ℝ) / (q_i i : ℝ)) *
      (polyCoeffNorm (P i) * ((P i).natDegree : ℝ) * 2 ^ ((P i).natDegree - 1))

lemma polyStepVarBound_nonneg {ι : Type*} (S_idx : Finset ι)
    (P : ι → Polynomial ℤ) (q_i : ι → ℕ) (A_i : ι → ℝ)
    (hA : ∀ i ∈ S_idx, 0 ≤ A_i i) :
    0 ≤ polyStepVarBound S_idx P q_i A_i := by
  dsimp [polyStepVarBound]
  refine Finset.sum_nonneg fun i hi => ?_
  have h1 := hA i hi
  have h2 := polyCoeffNorm_nonneg (P i)
  positivity

/-- **Theorem 2 (`poly_step_lipschitz_prod_variation`)**:
Given `1`-bounded `Φ_i` that are `IsStepLipschitz (q_i i) (A_i i / Y^(deg P_i))` along integer
polynomials `P_i` (`deg P_i ≥ 1`), setting `q = ∏_{i ∈ S_idx} q_i i`, the product
`W x y = ∏_{i ∈ S_idx} Φ_i (x + P_i(y))` satisfies `‖W x (y + q) - W x y‖ ≤ polyStepVarBound / Y`
for all `x : ℤ` and `y ∈ [1 - Y, 2Y - q]`. -/
theorem poly_step_lipschitz_prod_variation {ι : Type*}
    {Y : ℕ} (hY : 1 ≤ Y)
    (S_idx : Finset ι) (P : ι → Polynomial ℤ) (Φ : ι → ℤ → ℂ)
    (q_i : ι → ℕ) (A_i : ι → ℝ)
    (hdeg : ∀ i ∈ S_idx, 1 ≤ (P i).natDegree)
    (hΦ1 : ∀ i ∈ S_idx, ∀ n : ℤ, ‖Φ i n‖ ≤ 1)
    (hq_pos : ∀ i ∈ S_idx, 1 ≤ q_i i)
    (hA_nn : ∀ i ∈ S_idx, 0 ≤ A_i i)
    (hLip : ∀ i ∈ S_idx,
      PeluseExt.IsStepLipschitz (q_i i) (A_i i / (Y : ℝ) ^ (P i).natDegree) (Φ i)) :
    let q : ℕ := ∏ i ∈ S_idx, q_i i
    1 ≤ q ∧
    (∀ x : ℤ, ∀ y : ℤ, ‖∏ i ∈ S_idx, Φ i (x + (P i).eval y)‖ ≤ 1) ∧
    (∀ x : ℤ, ∀ y ∈ Finset.Icc (1 - (Y : ℤ)) (2 * (Y : ℤ) - (q : ℤ)),
      ‖(∏ i ∈ S_idx, Φ i (x + (P i).eval (y + (q : ℤ)))) -
       (∏ i ∈ S_idx, Φ i (x + (P i).eval y))‖ ≤
        polyStepVarBound S_idx P q_i A_i / (Y : ℝ)) := by
  intro q
  have hq1 : 1 ≤ q := Finset.one_le_prod hq_pos
  have hW1 : ∀ x : ℤ, ∀ y : ℤ, ‖∏ i ∈ S_idx, Φ i (x + (P i).eval y)‖ ≤ 1 :=
    fun x y => norm_prod_le_one S_idx _ fun i hi => hΦ1 i hi _
  refine ⟨hq1, hW1, ?_⟩
  intro x y hy
  rw [Finset.mem_Icc] at hy
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (norm_prod_sub_prod_le S_idx _ _ (fun i hi => hΦ1 i hi _) (fun i hi => hΦ1 i hi _)).trans ?_
  dsimp only [polyStepVarBound]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hqi1 : 1 ≤ q_i i := hq_pos i hi
  have hqi_posR : (0 : ℝ) < (q_i i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : 1 ≤ (P i).natDegree := hdeg i hi
  -- Divisibility: q_i i ∣ q ∣ P_i(y + q) - P_i(y)
  have hqi_dvd_q : q_i i ∣ q := Finset.dvd_prod_of_mem q_i hi
  have hq_dvd_diff : (q : ℤ) ∣ (P i).eval (y + (q : ℤ)) - (P i).eval y := by
    have h := Polynomial.sub_dvd_eval_sub (y + (q : ℤ)) y (P i)
    rwa [add_sub_cancel_left] at h
  have hqi_dvd_diff : (q_i i : ℤ) ∣ (P i).eval (y + (q : ℤ)) - (P i).eval y :=
    (Int.natCast_dvd_natCast.mpr hqi_dvd_q).trans hq_dvd_diff
  rcases hqi_dvd_diff with ⟨m, hm⟩
  have harg : x + (P i).eval (y + (q : ℤ)) = (x + (P i).eval y) + m * (q_i i : ℤ) := by
    linarith [mul_comm (q_i i : ℤ) m]
  rw [harg]
  have hstep := isStepLipschitz_mul_int (hLip i hi) (x + (P i).eval y) m
  have hm_abs : (m.natAbs : ℝ) =
      |(((P i).eval (y + (q : ℤ)) - (P i).eval y : ℤ) : ℝ)| / (q_i i : ℝ) := by
    have hmR : (((P i).eval (y + (q : ℤ)) - (P i).eval y : ℤ) : ℝ) = (q_i i : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    rw [hmR, abs_mul, abs_of_nonneg hqi_posR.le, mul_div_cancel_left₀ _ hqi_posR.ne',
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdiff_bd := abs_poly_eval_add_sub_le hY (P i) hd_ge1 hy.1 hy.2
  have hAi_nn : 0 ≤ A_i i := hA_nn i hi
  have hm_le : (m.natAbs : ℝ) ≤
      ((q : ℝ) / (q_i i : ℝ)) *
        (polyCoeffNorm (P i) * ((P i).natDegree : ℝ) * 2 ^ ((P i).natDegree - 1)) *
        (Y : ℝ) ^ ((P i).natDegree - 1) := by
    rw [hm_abs]
    have h1 := div_le_div_of_nonneg_right hdiff_bd hqi_posR.le
    refine h1.trans_eq ?_
    ring
  have hYpow : (Y : ℝ) ^ ((P i).natDegree - 1) / (Y : ℝ) ^ (P i).natDegree = 1 / (Y : ℝ) := by
    have hd_eq : (P i).natDegree = ((P i).natDegree - 1) + 1 := (Nat.sub_add_cancel hd_ge1).symm
    conv_lhs => arg 2; rw [hd_eq, pow_succ]
    field_simp [hYpos.ne']
  calc
    ‖Φ i (x + (P i).eval y + m * (q_i i : ℤ)) - Φ i (x + (P i).eval y)‖
      ≤ (m.natAbs : ℝ) * (A_i i / (Y : ℝ) ^ (P i).natDegree) := hstep
    _ ≤ (((q : ℝ) / (q_i i : ℝ)) *
          (polyCoeffNorm (P i) * ((P i).natDegree : ℝ) * 2 ^ ((P i).natDegree - 1)) *
          (Y : ℝ) ^ ((P i).natDegree - 1)) * (A_i i / (Y : ℝ) ^ (P i).natDegree) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = A_i i * ((q : ℝ) / (q_i i : ℝ)) *
          (polyCoeffNorm (P i) * ((P i).natDegree : ℝ) * 2 ^ ((P i).natDegree - 1)) *
          ((Y : ℝ) ^ ((P i).natDegree - 1) / (Y : ℝ) ^ (P i).natDegree) := by ring
    _ = A_i i * ((q : ℝ) / (q_i i : ℝ)) *
          (polyCoeffNorm (P i) * ((P i).natDegree : ℝ) * 2 ^ ((P i).natDegree - 1)) / (Y : ℝ) := by
        rw [hYpow]; ring

/-! ## Section 4: Direct 1-Line Composition for `PeluseDegreeLower` -/

/-- **Theorem 3A (`exists_single_y_mode_of_poly_lipschitz_blocks`)**:
Block-indexed sum-of-norms composition of `poly_step_lipschitz_prod_variation` and
`exists_single_y_mode_of_step_variation_blocks` (handles `S_idx = ∅` automatically with `q = 1, A = 0`). -/
theorem exists_single_y_mode_of_poly_lipschitz_blocks {τ ι : Type*}
    {Y : ℕ} (hY : 1 ≤ Y)
    {T_idx : Finset τ} {B : τ → Finset ℤ} {S_idx : Finset ι}
    {P : ι → Polynomial ℤ} {Φ : ι → ℤ → ℂ} {q_i : ι → ℕ} {A_i : ι → ℝ}
    {F : τ → ℤ → ℤ → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hdeg : ∀ i ∈ S_idx, 1 ≤ (P i).natDegree)
    (hΦ1 : ∀ i ∈ S_idx, ∀ n : ℤ, ‖Φ i n‖ ≤ 1)
    (hq_pos : ∀ i ∈ S_idx, 1 ≤ q_i i)
    (hA_nn : ∀ i ∈ S_idx, 0 ≤ A_i i)
    (hLip : ∀ i ∈ S_idx,
      PeluseExt.IsStepLipschitz (q_i i) (A_i i / (Y : ℝ) ^ (P i).natDegree) (Φ i))
    (hF1 : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F t x y‖ ≤ 1)
    (hCorr : ρ * ((∑ t ∈ T_idx, ((B t).card : ℝ)) * (Y : ℝ)) ≤
      ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        (∏ i ∈ S_idx, Φ i (x + (P i).eval y)) * F t x y‖) :
    let q : ℕ := ∏ i ∈ S_idx, q_i i
    let A : ℝ := polyStepVarBound S_idx P q_i A_i
    ∃ (b : ℕ) (c : ℤ → ℂ),
      b ∈ Finset.range (3 * Y) ∧
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ T_idx.biUnion B → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A + (q : ℝ)) 1 *
          ((∑ t ∈ T_idx, ((B t).card : ℝ)) * (Y : ℝ)) ≤
        ∑ t ∈ T_idx, ‖∑ x ∈ B t, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (((b : ℝ) * (y : ℝ)) / ((3 * Y : ℕ) : ℝ)) * F t x y‖ := by
  intro q A
  obtain ⟨hq1, hW1, hWstep⟩ :=
    poly_step_lipschitz_prod_variation hY S_idx P Φ q_i A_i hdeg hΦ1 hq_pos hA_nn hLip
  exact exists_single_y_mode_of_step_variation_blocks hY hq1 hρ0 hρ1
    (polyStepVarBound_nonneg S_idx P q_i A_i hA_nn)
    (fun _ _ x _ y _ => hW1 x y)
    (fun _ _ x _ y hy => hWstep x y hy)
    hF1 hCorr

/-- **Theorem 3B (`exists_single_y_mode_of_poly_lipschitz`)**:
Single-block specialization (`T_idx = {()}`) of `exists_single_y_mode_of_poly_lipschitz_blocks`. -/
theorem exists_single_y_mode_of_poly_lipschitz {ι : Type*}
    {Y : ℕ} (hY : 1 ≤ Y)
    {I : Finset ℤ} {S_idx : Finset ι}
    {P : ι → Polynomial ℤ} {Φ : ι → ℤ → ℂ} {q_i : ι → ℕ} {A_i : ι → ℝ}
    {F : ℤ → ℤ → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hdeg : ∀ i ∈ S_idx, 1 ≤ (P i).natDegree)
    (hΦ1 : ∀ i ∈ S_idx, ∀ n : ℤ, ‖Φ i n‖ ≤ 1)
    (hq_pos : ∀ i ∈ S_idx, 1 ≤ q_i i)
    (hA_nn : ∀ i ∈ S_idx, 0 ≤ A_i i)
    (hLip : ∀ i ∈ S_idx,
      PeluseExt.IsStepLipschitz (q_i i) (A_i i / (Y : ℝ) ^ (P i).natDegree) (Φ i))
    (hF1 : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F x y‖ ≤ 1)
    (hCorr : ρ * ((I.card : ℝ) * (Y : ℝ)) ≤
      ‖∑ x ∈ I, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        (∏ i ∈ S_idx, Φ i (x + (P i).eval y)) * F x y‖) :
    let q : ℕ := ∏ i ∈ S_idx, q_i i
    let A : ℝ := polyStepVarBound S_idx P q_i A_i
    ∃ (b : ℕ) (c : ℤ → ℂ),
      b ∈ Finset.range (3 * Y) ∧
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ I → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A + (q : ℝ)) 1 * ((I.card : ℝ) * (Y : ℝ)) ≤
        ‖∑ x ∈ I, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (((b : ℝ) * (y : ℝ)) / ((3 * Y : ℕ) : ℝ)) * F x y‖ := by
  intro q A
  obtain ⟨b, c, hb, hc1, hcsupp, hbd⟩ := exists_single_y_mode_of_poly_lipschitz_blocks
    (T_idx := ({()} : Finset Unit)) (B := fun _ => I) (F := fun _ => F)
    hY hρ0 hρ1 hdeg hΦ1 hq_pos hA_nn hLip
    (fun _ _ x hx y hy => hF1 x hx y hy)
    (by simpa only [Finset.sum_singleton] using hCorr)
  exact ⟨b, c, hb, hc1, fun x hx => hcsupp x (by simpa using hx),
    by simpa only [Finset.sum_singleton] using hbd⟩

/-- **Corollary 4A (`exists_poly_phase_of_poly_lipschitz_blocks`)**:
Block-indexed sum-of-norms polynomial phase absorption: replaces the lower slow-Lipschitz slots
by updating a fixed-degree real polynomial `y`-phase `R : Polynomial ℝ` to
`R' : Polynomial ℝ` (`R'.natDegree ≤ max R.natDegree 1`) and a single global `1`-bounded `c : ℤ → ℂ`. -/
theorem exists_poly_phase_of_poly_lipschitz_blocks {τ ι : Type*}
    {Y : ℕ} (hY : 1 ≤ Y)
    {T_idx : Finset τ} {B : τ → Finset ℤ} {S_idx : Finset ι}
    {P : ι → Polynomial ℤ} {Φ : ι → ℤ → ℂ} {q_i : ι → ℕ} {A_i : ι → ℝ}
    (R : Polynomial ℝ) {F : τ → ℤ → ℤ → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hdeg : ∀ i ∈ S_idx, 1 ≤ (P i).natDegree)
    (hΦ1 : ∀ i ∈ S_idx, ∀ n : ℤ, ‖Φ i n‖ ≤ 1)
    (hq_pos : ∀ i ∈ S_idx, 1 ≤ q_i i)
    (hA_nn : ∀ i ∈ S_idx, 0 ≤ A_i i)
    (hLip : ∀ i ∈ S_idx,
      PeluseExt.IsStepLipschitz (q_i i) (A_i i / (Y : ℝ) ^ (P i).natDegree) (Φ i))
    (hF1 : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F t x y‖ ≤ 1)
    (hCorr : ρ * ((∑ t ∈ T_idx, ((B t).card : ℝ)) * (Y : ℝ)) ≤
      ∑ t ∈ T_idx, ‖∑ x ∈ B t, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        (∏ i ∈ S_idx, Φ i (x + (P i).eval y)) *
        (Common.eC (R.eval (y : ℝ)) * F t x y)‖) :
    let q : ℕ := ∏ i ∈ S_idx, q_i i
    let A : ℝ := polyStepVarBound S_idx P q_i A_i
    ∃ (R' : Polynomial ℝ) (c : ℤ → ℂ),
      R'.natDegree ≤ max R.natDegree 1 ∧
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ T_idx.biUnion B → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A + (q : ℝ)) 1 *
          ((∑ t ∈ T_idx, ((B t).card : ℝ)) * (Y : ℝ)) ≤
        ∑ t ∈ T_idx, ‖∑ x ∈ B t, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (R'.eval (y : ℝ)) * F t x y‖ := by
  intro q A
  have hRF1 : ∀ t ∈ T_idx, ∀ x ∈ B t, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
      ‖Common.eC (R.eval (y : ℝ)) * F t x y‖ ≤ 1 := by
    intro t ht x hxt y hy
    rw [norm_mul, eC_eq_peluse, Peluse.norm_eC, one_mul]
    exact hF1 t ht x hxt y hy
  obtain ⟨b, c, _hb, hc1, hcsupp, hbd⟩ :=
    exists_single_y_mode_of_poly_lipschitz_blocks hY hρ0 hρ1 hdeg hΦ1 hq_pos hA_nn hLip hRF1 hCorr
  let lin : Polynomial ℝ := Polynomial.C ((b : ℝ) / ((3 * Y : ℕ) : ℝ)) * Polynomial.X
  let R' : Polynomial ℝ := R + lin
  have hdeg_lin : lin.natDegree ≤ 1 := by
    dsimp [lin]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hdeg_R' : R'.natDegree ≤ max R.natDegree 1 :=
    (Polynomial.natDegree_add_le R lin).trans (max_le_max_left _ hdeg_lin)
  refine ⟨R', c, hdeg_R', hc1, hcsupp, ?_⟩
  refine hbd.trans_eq (Finset.sum_congr rfl fun t _ =>
    congrArg norm (Finset.sum_congr rfl fun x _ => congrArg (c x * ·)
      (Finset.sum_congr rfl fun y _ => ?_)))
  rw [← mul_assoc]
  congr 1
  rw [eC_eq_peluse, eC_eq_peluse, eC_eq_peluse, ← Peluse.eC_add]
  congr 1
  dsimp [R', lin]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- **Corollary 4B (`exists_poly_phase_of_poly_lipschitz`)**:
Single-block specialization (`T_idx = {()}`) of `exists_poly_phase_of_poly_lipschitz_blocks`. -/
theorem exists_poly_phase_of_poly_lipschitz {ι : Type*}
    {Y : ℕ} (hY : 1 ≤ Y)
    {I : Finset ℤ} {S_idx : Finset ι}
    {P : ι → Polynomial ℤ} {Φ : ι → ℤ → ℂ} {q_i : ι → ℕ} {A_i : ι → ℝ}
    (R : Polynomial ℝ) {F : ℤ → ℤ → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hdeg : ∀ i ∈ S_idx, 1 ≤ (P i).natDegree)
    (hΦ1 : ∀ i ∈ S_idx, ∀ n : ℤ, ‖Φ i n‖ ≤ 1)
    (hq_pos : ∀ i ∈ S_idx, 1 ≤ q_i i)
    (hA_nn : ∀ i ∈ S_idx, 0 ≤ A_i i)
    (hLip : ∀ i ∈ S_idx,
      PeluseExt.IsStepLipschitz (q_i i) (A_i i / (Y : ℝ) ^ (P i).natDegree) (Φ i))
    (hF1 : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F x y‖ ≤ 1)
    (hCorr : ρ * ((I.card : ℝ) * (Y : ℝ)) ≤
      ‖∑ x ∈ I, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        (∏ i ∈ S_idx, Φ i (x + (P i).eval y)) *
        (Common.eC (R.eval (y : ℝ)) * F x y)‖) :
    let q : ℕ := ∏ i ∈ S_idx, q_i i
    let A : ℝ := polyStepVarBound S_idx P q_i A_i
    ∃ (R' : Polynomial ℝ) (c : ℤ → ℂ),
      R'.natDegree ≤ max R.natDegree 1 ∧
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ I → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A + (q : ℝ)) 1 * ((I.card : ℝ) * (Y : ℝ)) ≤
        ‖∑ x ∈ I, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (R'.eval (y : ℝ)) * F x y‖ := by
  intro q A
  obtain ⟨R', c, hdeg', hc1, hcsupp, hbd⟩ := exists_poly_phase_of_poly_lipschitz_blocks
    (T_idx := ({()} : Finset Unit)) (B := fun _ => I) (F := fun _ => F)
    hY R hρ0 hρ1 hdeg hΦ1 hq_pos hA_nn hLip
    (fun _ _ x hx y hy => hF1 x hx y hy)
    (by simpa only [Finset.sum_singleton] using hCorr)
  exact ⟨R', c, hdeg', hc1, fun x hx => hcsupp x (by simpa using hx),
    by simpa only [Finset.sum_singleton] using hbd⟩

/-- **Corollary 4C (`exists_linear_phase_of_single_poly_lipschitz`)**:
Single-slot (`m = 1`) linear-phase absorption for serial single-slot deletion (`L3_SERIAL_GEOMETRY` §C.2):
replaces `Φ(x + P(y)) * eC(β * y) * F x y` by `c x * eC(β' * y) * F x y` with `β' = β + b / (3Y)`
and `1`-bounded `c : ℤ → ℂ` supported on `I`. -/
theorem exists_linear_phase_of_single_poly_lipschitz
    {Y q : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q)
    {I : Finset ℤ} {P : Polynomial ℤ} {Φ : ℤ → ℂ} {A β ρ : ℝ} {F : ℤ → ℤ → ℂ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hdeg : 1 ≤ P.natDegree) (hA0 : 0 ≤ A)
    (hΦ1 : ∀ n : ℤ, ‖Φ n‖ ≤ 1)
    (hLip : PeluseExt.IsStepLipschitz q (A / (Y : ℝ) ^ P.natDegree) Φ)
    (hF1 : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖F x y‖ ≤ 1)
    (hCorr : ρ * ((I.card : ℝ) * (Y : ℝ)) ≤
      ‖∑ x ∈ I, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        Φ (x + P.eval y) * (Common.eC (β * (y : ℝ)) * F x y)‖) :
    let A_eff : ℝ := A * (polyCoeffNorm P * (P.natDegree : ℝ) * 2 ^ (P.natDegree - 1))
    ∃ (β' : ℝ) (c : ℤ → ℂ),
      (∀ x : ℤ, ‖c x‖ ≤ 1) ∧
      (∀ x : ℤ, x ∉ I → c x = 0) ∧
      (1 / 96 : ℝ) * ρ ^ 2 / max (A_eff + (q : ℝ)) 1 * ((I.card : ℝ) * (Y : ℝ)) ≤
        ‖∑ x ∈ I, c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (β' * (y : ℝ)) * F x y‖ := by
  intro A_eff
  have hβF1 : ∀ x ∈ I, ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
      ‖Common.eC (β * (y : ℝ)) * F x y‖ ≤ 1 := by
    intro x hx y hy
    rw [norm_mul, eC_eq_peluse, Peluse.norm_eC, one_mul]
    exact hF1 x hx y hy
  obtain ⟨b, c, _hb, hc1, hcsupp, hbd⟩ := exists_single_y_mode_of_poly_lipschitz
    (S_idx := ({()} : Finset Unit)) (P := fun _ => P) (Φ := fun _ => Φ)
    (q_i := fun _ => q) (A_i := fun _ => A)
    (F := fun x y => Common.eC (β * (y : ℝ)) * F x y)
    hY hρ0 hρ1
    (fun _ _ => hdeg) (fun _ _ => hΦ1) (fun _ _ => hq) (fun _ _ => hA0) (fun _ _ => hLip)
    hβF1 (by simpa only [Finset.prod_singleton] using hCorr)
  have hA_eq : polyStepVarBound ({()} : Finset Unit) (fun _ => P) (fun _ => q) (fun _ => A) = A_eff := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [polyStepVarBound, A_eff]
    simp only [Finset.prod_singleton, Finset.sum_singleton, div_self hq_ne, mul_one]
  have hq_eq : (∏ _i ∈ ({()} : Finset Unit), q) = q := Finset.prod_singleton _ _
  rw [hA_eq, hq_eq] at hbd
  refine ⟨β + (b : ℝ) / ((3 * Y : ℕ) : ℝ), c, hc1, hcsupp, ?_⟩
  refine hbd.trans_eq (congrArg norm (Finset.sum_congr rfl fun x _ => congrArg (c x * ·)
    (Finset.sum_congr rfl fun y _ => ?_)))
  rw [← mul_assoc]
  congr 1
  rw [eC_eq_peluse, eC_eq_peluse, eC_eq_peluse, ← Peluse.eC_add]
  congr 1; ring

end

end Conjectures.Goldbach.Ogp07.PeluseFejerY
