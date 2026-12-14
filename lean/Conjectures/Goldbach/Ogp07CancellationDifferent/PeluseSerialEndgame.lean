import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseTaperDual
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseAutocorr
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeightExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseFejerY

/-!
# Peluse Serial Single-Slot Deletion Endgame (`PeluseSerialEndgame`)

Implements Part C (Single-Slot Deletion Recursion) of `L3_SERIAL_GEOMETRY.md`, parameterized
verbatim over `SingleSlotReadoutHyp` (Part B, `PeluseReadout`):
1. Reorders any distinct-degree polynomial tuple `Q` (`Q b = 0`) by strictly increasing degree.
2. Untruncated dual `fullDual` with exact Fubini / Cauchy-Schwarz / conjugate flip-back identities
   on the natural support envelope `[1 - A_P * L₁, Z + A_P * L₁]` (zero boundary loss).
3. Serial single-slot deletion recursion maintaining only `(a(x), β, tail)` via
   `PeluseFejerY.exists_linear_phase_of_single_poly_lipschitz`.
4. Closes BOTH:
   - Wave 1 (`PROB-L3` + `PROB-L4`): `unweightedTopSlotLipschitz_of_readout` and
     `peluseGlobalU2_of_readout : SingleSlotReadoutHyp → Common.PeluseGlobalU2Hyp`.
   - Wave 2 (`PROB-L1` + `PROB-L2`): `unweightedAnySlotBoxAvg_stmt_of_readout` (feeding
     `PeluseLocalEndgame.peluseLocalU2_of_readout` without cross-bundle imports).
-/

namespace Conjectures.Goldbach.Ogp07.Endgame

open Finset
open Conjectures.Goldbach.Ogp07.Common
open Conjectures.Goldbach.Ogp07.PeluseExt
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Locked Part B Contract (`SingleSlotReadoutHyp`) -/

/-- Part B Single-Slot Readout contract (`PeluseReadout.SingleSlotReadoutHyp`, verbatim DefEq). -/
def SingleSlotReadoutHyp : Prop :=
  ∀ (r : ℕ) (P : Fin (r + 2) → Polynomial ℤ),
    P 0 = 0 →
    (∀ i : Fin (r + 2), (P i).eval 0 = 0) →
    (∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree) →
    ∃ (C₁ B c₁ c₀ : ℝ) (Y₀ : ℕ),
      1 ≤ C₁ ∧ 1 ≤ B ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
      ∀ (Y Z : ℕ), Y₀ ≤ Y → Y ^ (P (Fin.last (r + 1))).natDegree ≤ Z →
        let L₁ : ℕ := Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree
        let A_P : ℕ := ∑ t ∈ Finset.range ((P (Fin.succ (0 : Fin (r + 1)))).natDegree + 1),
          ((P (Fin.succ (0 : Fin (r + 1)))).coeff t).natAbs
        ∀ (β : ℝ) (f : Fin (r + 2) → ℤ → ℂ) (δ : ℝ),
          (β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree) →
          0 < δ → δ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → f 0 n = 0) →
          δ * ((Z : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              Common.eC (β * (y : ℝ)) *
                ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                  ∏ i : Fin (r + 2), f i (x + (P i).eval y)‖ →
          δ ≤ (Y : ℝ) ^ (-c₀) ∨
            ∃ (q : ℕ) (ψ : ℤ → ℂ),
              1 ≤ q ∧ (q : ℝ) ≤ C₁ * δ ^ (-B) ∧
              (∀ n : ℤ, ‖ψ n‖ ≤ 1) ∧
              PeluseExt.IsStepLipschitz q (C₁ * δ ^ (-B) / (L₁ : ℝ)) ψ ∧
              c₁ * δ ^ B * (Z : ℝ) ≤
                ‖∑ n ∈ Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ)),
                  f (Fin.succ (0 : Fin (r + 1))) n * ψ n‖

/-! ### 2. Basic Scale, Envelope, and Quantitative Helpers -/

/-- Natural-number `L¹` coefficient sum of an integer polynomial. -/
def polyCoeffSum (P : Polynomial ℤ) : ℕ :=
  ∑ t ∈ Finset.range (P.natDegree + 1), (P.coeff t).natAbs

private lemma eC_zero_mul (r : ℝ) : Common.eC (0 * r) = 1 := by
  rw [zero_mul]
  unfold Common.eC
  simp

private lemma norm_eC_eq_one (r : ℝ) : ‖Common.eC r‖ = 1 := by
  unfold Common.eC
  have hArg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hArg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, g i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have ha1 : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a t)
    have ht1 : ‖∏ i ∈ t, g i‖ ≤ 1 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul ha1 ht1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma sum_Icc_nat_eq_sum_Icc_int {α : Type*} [AddCommMonoid α] (Y : ℕ) (g : ℤ → α) :
    ∑ y ∈ Finset.Icc 1 Y, g (y : ℤ) = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), g y := by
  have hEq : Finset.Icc (1 : ℤ) (Y : ℤ) = (Finset.Icc 1 Y).image (fun y : ℕ => (y : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, hY⟩
      refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨hy1, hyY⟩, rfl⟩
      exact ⟨by exact_mod_cast hy1, by exact_mod_cast hyY⟩
  rw [hEq, Finset.sum_image (fun a _ b _ hab => Nat.cast_injective hab)]

private lemma abs_eval_le_polyCoeffSum_mul_pow {P : Polynomial ℤ} {Y : ℕ} {y : ℤ}
    (hy : y ∈ Finset.Icc (1 : ℤ) (Y : ℤ)) :
    |P.eval y| ≤ (polyCoeffSum P : ℤ) * ((Y ^ P.natDegree : ℕ) : ℤ) := by
  rcases Finset.mem_Icc.mp hy with ⟨hy1, hyY⟩
  have hY1 : 1 ≤ Y := by omega
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hTerm : ∀ t ∈ Finset.range (P.natDegree + 1),
      |P.coeff t * y ^ t| ≤ ((P.coeff t).natAbs : ℤ) * ((Y ^ P.natDegree : ℕ) : ℤ) := by
    intro t ht
    have htLe : t ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [abs_mul, Int.abs_eq_natAbs, abs_pow, abs_of_nonneg (by omega : (0 : ℤ) ≤ y)]
    refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
    have h1 : y ^ t ≤ (Y : ℤ) ^ t := pow_le_pow_left₀ (by omega) hyY t
    have h2 : (Y : ℤ) ^ t ≤ (Y : ℤ) ^ P.natDegree :=
      pow_le_pow_right₀ (by exact_mod_cast hY1) htLe
    exact (h1.trans h2).trans_eq (by push_cast; rfl)
  calc
    ∑ t ∈ Finset.range (P.natDegree + 1), |P.coeff t * y ^ t|
        ≤ ∑ t ∈ Finset.range (P.natDegree + 1),
            ((P.coeff t).natAbs : ℤ) * ((Y ^ P.natDegree : ℕ) : ℤ) :=
          Finset.sum_le_sum hTerm
    _ = (∑ t ∈ Finset.range (P.natDegree + 1), ((P.coeff t).natAbs : ℤ)) *
          ((Y ^ P.natDegree : ℕ) : ℤ) := by rw [← Finset.sum_mul]
    _ = (polyCoeffSum P : ℤ) * ((Y ^ P.natDegree : ℕ) : ℤ) := by
          unfold polyCoeffSum; push_cast; rfl

private lemma floor_rpow_ge_of_pow_le {N D Y₀ : ℕ} (hD : 1 ≤ D) (hN : Y₀ ^ D ≤ N) :
    Y₀ ≤ ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊ := by
  refine Nat.le_floor ?_
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have h1 : ((Y₀ : ℝ) ^ D) ^ (1 / (D : ℝ)) ≤ (N : ℝ) ^ (1 / (D : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Y₀),
    mul_one_div_cancel hDne, Real.rpow_one] at h1
  exact h1

private lemma floor_rpow_pow_le {N D d : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D) (hd : d ≤ D) :
    ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊ ^ d ≤ N := by
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hYD : Y ^ D ≤ N := by
    have hYLe : (Y : ℝ) ≤ (N : ℝ) ^ (1 / (D : ℝ)) := Nat.floor_le (by positivity)
    have hPow : (Y : ℝ) ^ D ≤ ((N : ℝ) ^ (1 / (D : ℝ))) ^ D :=
      pow_le_pow_left₀ (Nat.cast_nonneg Y) hYLe D
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (D : ℝ))), ← Real.rpow_mul (Nat.cast_nonneg N),
      one_div_mul_cancel hDne, Real.rpow_one] at hPow
    exact_mod_cast hPow
  have hY1 : 1 ≤ Y := floor_rpow_ge_of_pow_le hD (by simpa using hN)
  exact (Nat.pow_le_pow_right hY1 hd).trans hYD

private lemma floor_rpow_pow_D_ge {N D : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) :
    (N : ℝ) / (2 : ℝ) ^ D ≤ (⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊ : ℝ) ^ D := by
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  have hY1 : 1 ≤ Y := floor_rpow_ge_of_pow_le hD (by simpa using hN)
  have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
  have hLt : (N : ℝ) ^ (1 / (D : ℝ)) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLe : (N : ℝ) ^ (1 / (D : ℝ)) ≤ 2 * (Y : ℝ) := by linarith
  have hPow : ((N : ℝ) ^ (1 / (D : ℝ))) ^ D ≤ (2 * (Y : ℝ)) ^ D :=
    pow_le_pow_left₀ (by positivity) hLe D
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
    one_div_mul_cancel hDne, Real.rpow_one, mul_pow] at hPow
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma small_Y_of_scaled_pow {Y : ℕ} {c_s E c_Y γ : ℝ}
    (hc_s : 0 < c_s) (hE : 0 < E) (hc_Y : 0 < c_Y) (hγ0 : 0 < γ)
    (hY : ⌈(c_s⁻¹) ^ (2 / c_Y)⌉₊ + 1 ≤ Y)
    (hSmall : c_s * γ ^ E ≤ (Y : ℝ) ^ (-c_Y)) :
    γ ≤ (Y : ℝ) ^ (-(c_Y / (2 * E))) := by
  have hY1 : 1 ≤ Y := by omega
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hCinvLe : c_s⁻¹ ≤ (Y : ℝ) ^ (c_Y / 2) := by
    have h1 : (c_s⁻¹) ^ (2 / c_Y) ≤ (Y : ℝ) := by
      have hCeil : (c_s⁻¹) ^ (2 / c_Y) ≤ (⌈(c_s⁻¹) ^ (2 / c_Y)⌉₊ : ℝ) := Nat.le_ceil _
      have hYR : (⌈(c_s⁻¹) ^ (2 / c_Y)⌉₊ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show _ ≤ Y by omega)
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ c_Y / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h2
    have hExp : (2 / c_Y) * (c_Y / 2) = 1 := by field_simp [hc_Y.ne']
    rwa [hExp, Real.rpow_one] at h2
  have hγELe : γ ^ E ≤ (Y : ℝ) ^ (-(c_Y / 2)) := by
    have h1 : γ ^ E ≤ c_s⁻¹ * (Y : ℝ) ^ (-c_Y) := by
      have hMul := mul_le_mul_of_nonneg_left hSmall (inv_nonneg.mpr hc_s.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_s.ne', one_mul] at hMul
    calc
      γ ^ E ≤ c_s⁻¹ * (Y : ℝ) ^ (-c_Y) := h1
      _ ≤ (Y : ℝ) ^ (c_Y / 2) * (Y : ℝ) ^ (-c_Y) :=
            mul_le_mul_of_nonneg_right hCinvLe (by positivity)
      _ = (Y : ℝ) ^ (-(c_Y / 2)) := by
            rw [← Real.rpow_add hYPos]; congr 1; ring
  have hRoot := Real.rpow_le_rpow (by positivity) hγELe (inv_nonneg.mpr hE.le)
  rw [← Real.rpow_mul hγ0.le, mul_inv_cancel₀ hE.ne', Real.rpow_one,
    ← Real.rpow_mul hYPos.le] at hRoot
  have hExp : -(c_Y / 2) * E⁻¹ = -(c_Y / (2 * E)) := by field_simp [hE.ne']
  rwa [hExp] at hRoot

private lemma small_Z_of_Y_rpow {N K D : ℕ} {c_Y γ : ℝ}
    (hK : 1 ≤ K) (hD : 1 ≤ D) (hc_Y : 0 < c_Y)
    (hN : max 2 (⌈((2 * (K : ℝ) ^ (1 / (D : ℝ))) ^ c_Y) ^ (2 * (D : ℝ) / c_Y)⌉₊ + 1) ≤ N)
    (hSmall : γ ≤ (⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊ : ℝ) ^ (-c_Y)) :
    γ ≤ ((K * N : ℕ) : ℝ) ^ (-(c_Y / (2 * (D : ℝ)))) := by
  let Z : ℕ := K * N
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  have hN1 : 1 ≤ N := by have := (le_max_left _ _).trans hN; omega
  have hZ1 : 1 ≤ Z := Nat.mul_le_mul hK hN1
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hY1 : 1 ≤ Y := floor_rpow_ge_of_pow_le hD (by simpa using hN1)
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hYGe : (N : ℝ) ^ (1 / (D : ℝ)) / 2 ≤ (Y : ℝ) := by
    have hLt : (N : ℝ) ^ (1 / (D : ℝ)) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
    linarith
  have hNDivK : (N : ℝ) = (Z : ℝ) / (K : ℝ) := by
    dsimp [Z]; push_cast; field_simp [hKPos.ne']
  let C_aux : ℝ := (2 * (K : ℝ) ^ (1 / (D : ℝ))) ^ c_Y
  have hCauxPos : 0 < C_aux := by dsimp [C_aux]; positivity
  have hYInv : (Y : ℝ) ^ (-c_Y) ≤ C_aux * (Z : ℝ) ^ (-(c_Y / (D : ℝ))) := by
    have hBase : (Z : ℝ) ^ (1 / (D : ℝ)) / (2 * (K : ℝ) ^ (1 / (D : ℝ))) ≤ (Y : ℝ) := by
      have h1 : (N : ℝ) ^ (1 / (D : ℝ)) = (Z : ℝ) ^ (1 / (D : ℝ)) / (K : ℝ) ^ (1 / (D : ℝ)) := by
        rw [hNDivK, Real.div_rpow hZPos.le hKPos.le]
      have h2 : (N : ℝ) ^ (1 / (D : ℝ)) / 2 =
          (Z : ℝ) ^ (1 / (D : ℝ)) / (2 * (K : ℝ) ^ (1 / (D : ℝ))) := by
        rw [h1, div_div, mul_comm]
      linarith
    have hPow := Real.rpow_le_rpow_of_nonpos (by positivity) hBase (neg_nonpos.mpr hc_Y.le)
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hZPos.le] at hPow
    have hEq1 : (Z : ℝ) ^ ((1 / (D : ℝ)) * -c_Y) / (2 * (K : ℝ) ^ (1 / (D : ℝ))) ^ (-c_Y) =
        C_aux * (Z : ℝ) ^ (-(c_Y / (D : ℝ))) := by
      dsimp [C_aux]
      rw [Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
      congr 2; ring
    rwa [hEq1] at hPow
  have hCauxLe : C_aux ≤ (Z : ℝ) ^ (c_Y / (2 * (D : ℝ))) := by
    have hNGe : C_aux ^ (2 * (D : ℝ) / c_Y) ≤ (Z : ℝ) := by
      have hCeil : C_aux ^ (2 * (D : ℝ) / c_Y) ≤ (⌈C_aux ^ (2 * (D : ℝ) / c_Y)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hNLeZ : N ≤ Z := by dsimp [Z]; exact Nat.le_mul_of_pos_left N (by omega)
      have h1 : ⌈C_aux ^ (2 * (D : ℝ) / c_Y)⌉₊ ≤ Z :=
        (Nat.le_succ _).trans (((le_max_right _ _).trans hN).trans hNLeZ)
      have h1R : (⌈C_aux ^ (2 * (D : ℝ) / c_Y)⌉₊ : ℝ) ≤ (Z : ℝ) := by exact_mod_cast h1
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) hNGe (show (0 : ℝ) ≤ c_Y / (2 * (D : ℝ)) by positivity)
    rw [← Real.rpow_mul hCauxPos.le] at h2
    have hExp : (2 * (D : ℝ) / c_Y) * (c_Y / (2 * (D : ℝ))) = 1 := by
      field_simp [hc_Y.ne', hDPos.ne']
    rwa [hExp, Real.rpow_one] at h2
  calc
    γ ≤ (Y : ℝ) ^ (-c_Y) := hSmall
    _ ≤ C_aux * (Z : ℝ) ^ (-(c_Y / (D : ℝ))) := hYInv
    _ ≤ (Z : ℝ) ^ (c_Y / (2 * (D : ℝ))) * (Z : ℝ) ^ (-(c_Y / (D : ℝ))) :=
          mul_le_mul_of_nonneg_right hCauxLe (by positivity)
    _ = (Z : ℝ) ^ (-(c_Y / (2 * (D : ℝ)))) := by
          rw [← Real.rpow_add hZPos]; congr 1; ring

/-! ### 3. Distinct-Degree Reordering into Strictly Increasing Degrees -/

private lemma natDegree_pos_of_ne_base {k : ℕ} {Q : Fin (k + 1) → Polynomial ℤ} {b : Fin (k + 1)}
    (hQb : Q b = 0) (hInj : Function.Injective Q) (hEval0 : ∀ i, (Q i).eval 0 = 0)
    {i : Fin (k + 1)} (hi : i ≠ b) : 1 ≤ (Q i).natDegree := by
  by_contra h0
  have hDeg0 : (Q i).natDegree = 0 := by omega
  have hEqC : Q i = Polynomial.C ((Q i).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hDeg0
  have hC0 : (Q i).coeff 0 = 0 := by
    have hEv := hEval0 i
    rw [hEqC, Polynomial.eval_C] at hEv
    exact hEv
  have hQi0 : Q i = 0 := by rw [hEqC, hC0, map_zero]
  exact hi (hInj (hQi0.trans hQb.symm))

/-- Reorders any distinct-degree polynomial tuple `Q` (`Q b = 0`) by a permutation `e` such that
`e 0 = b`, `Q ∘ e` has strictly increasing degrees, and `PolyDeg (Q ∘ e) = PolyDeg Q`. -/
lemma exists_sorted_equiv_of_distinctDeg {k : ℕ} {Q : Fin (k + 1) → Polynomial ℤ} {b : Fin (k + 1)}
    (hQb : Q b = 0) (hInj : Function.Injective Q) (hEval0 : ∀ i, (Q i).eval 0 = 0)
    (hDist : ∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (Q i₁).natDegree ≠ (Q i₂).natDegree) :
    ∃ e : Fin (k + 1) ≃ Fin (k + 1),
      e 0 = b ∧
      (∀ i j : Fin (k + 1), i < j → (Q (e i)).natDegree < (Q (e j)).natDegree) ∧
      PolyDeg (fun i => Q (e i)) = PolyDeg Q ∧
      (Q (e (Fin.last k))).natDegree = PolyDeg Q := by
  let T : Finset (Fin (k + 1)) := Finset.univ.erase b
  have hTcard : T.card = k := by
    dsimp [T]
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    omega
  let S : Finset ℕ := T.image (fun i => (Q i).natDegree)
  have hInjOn : Set.InjOn (fun i => (Q i).natDegree) (T : Set (Fin (k + 1))) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    by_contra hNe
    have h1 : i₁ ≠ b := (Finset.mem_erase.mp hi₁).1
    have h2 : i₂ ≠ b := (Finset.mem_erase.mp hi₂).1
    exact hDist i₁ i₂ h1 h2 hNe hEq
  have hScard : S.card = k := by
    dsimp [S]
    rw [Finset.card_image_of_injOn hInjOn, hTcard]
  let emb : Fin k ↪o ℕ := S.orderEmbOfFin hScard
  have hPickEx (u : Fin k) : ∃ i ∈ T, (Q i).natDegree = emb u := by
    have hMem : emb u ∈ S := Finset.orderEmbOfFin_mem S hScard u
    exact Finset.mem_image.mp hMem
  let pick : Fin k → Fin (k + 1) := fun u => Classical.choose (hPickEx u)
  have hPickMem (u : Fin k) : pick u ∈ T := (Classical.choose_spec (hPickEx u)).1
  have hPickDeg (u : Fin k) : (Q (pick u)).natDegree = emb u := (Classical.choose_spec (hPickEx u)).2
  let f : Fin (k + 1) → Fin (k + 1) := Fin.cases b pick
  have hfInj : Function.Injective f := by
    intro i₁ i₂
    refine Fin.cases ?_ (fun u₁ => ?_) i₁
    · refine Fin.cases (fun _ => rfl) (fun u₂ hEq' => ?_) i₂
      dsimp [f] at hEq'
      exact absurd hEq'.symm (Finset.mem_erase.mp (hPickMem u₂)).1
    · refine Fin.cases (fun hEq' => ?_) (fun u₂ hEq' => ?_) i₂
      · dsimp [f] at hEq'
        exact absurd hEq' (Finset.mem_erase.mp (hPickMem u₁)).1
      · dsimp [f] at hEq'
        have hEmb : emb u₁ = emb u₂ := by rw [← hPickDeg u₁, ← hPickDeg u₂, hEq']
        exact congrArg Fin.succ (emb.injective hEmb)
  let e : Fin (k + 1) ≃ Fin (k + 1) :=
    Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfInj)
  have he0 : e 0 = b := rfl
  have heSucc (u : Fin k) : e u.succ = pick u := rfl
  have hStrict : ∀ i j : Fin (k + 1), i < j → (Q (e i)).natDegree < (Q (e j)).natDegree := by
    intro i j
    refine Fin.cases ?_ (fun u₁ => ?_) i
    · refine Fin.cases (fun hlt => absurd hlt (lt_irrefl _)) (fun u₂ _ => ?_) j
      rw [he0, hQb, Polynomial.natDegree_zero, heSucc]
      have hNe : pick u₂ ≠ b := (Finset.mem_erase.mp (hPickMem u₂)).1
      exact natDegree_pos_of_ne_base hQb hInj hEval0 hNe
    · refine Fin.cases (fun hlt => absurd hlt (Fin.not_lt_zero _)) (fun u₂ hlt => ?_) j
      rw [heSucc, heSucc, hPickDeg, hPickDeg]
      exact emb.strictMono (Fin.succ_lt_succ_iff.mp hlt)
  have hPolyDeg : PolyDeg (fun i => Q (e i)) = PolyDeg Q := by
    unfold PolyDeg
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun l => (Q l).natDegree) (Finset.mem_univ (e i))
    · exact Finset.sup_le fun l _ => by
        have h := Finset.le_sup (f := fun i => (Q (e i)).natDegree) (Finset.mem_univ (e.symm l))
        simpa using h
  have hLast : (Q (e (Fin.last k))).natDegree = PolyDeg Q := by
    rw [← hPolyDeg]
    unfold PolyDeg
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => (Q (e i)).natDegree) (Finset.mem_univ (Fin.last k))
    · refine Finset.sup_le fun i _ => ?_
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
      · exact le_rfl
      · exact (hStrict i (Fin.last k) hlt).le
  exact ⟨e, he0, hStrict, hPolyDeg, hLast⟩

/-! ### 4. Untruncated Dual `fullDual`, Exact Fubini, Cauchy-Schwarz, and Conjugate Flip-Back -/

/-- Untruncated polynomial-shift dual `K(n) = (1 / Y) ∑_{y ∈ [1, Y]} W(n - P₁(y), y)`. -/
def fullDual (Y : ℕ) (P₁ : Polynomial ℤ) (W : ℤ → ℤ → ℂ) (n : ℤ) : ℂ :=
  (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W (n - P₁.eval y) y

private lemma norm_fullDual_le_one {Y : ℕ} (hY : 1 ≤ Y) (P₁ : Polynomial ℤ)
    {W : ℤ → ℤ → ℂ} (hW1 : ∀ x y, ‖W x y‖ ≤ 1) (n : ℤ) :
    ‖fullDual Y P₁ W n‖ ≤ 1 := by
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hCardY : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by rw [Int.card_Icc]; omega
  unfold fullDual
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
  calc
    (Y : ℝ)⁻¹ * ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W (n - P₁.eval y) y‖
        ≤ (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖W (n - P₁.eval y) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
    _ ≤ (Y : ℝ)⁻¹ * ∑ _y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hW1 _ y) (inv_nonneg.mpr hYPos.le)
    _ = 1 := by simp [hCardY, inv_mul_cancel₀ hYPos.ne']

private lemma fullDual_eq_zero_of_not_mem {Y Z : ℕ} (P₁ : Polynomial ℤ) {W : ℤ → ℤ → ℂ}
    (hWSupp : ∀ x y, x ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → W x y = 0)
    {n : ℤ}
    (hn : n ∉ Finset.Icc (1 - (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))
        ((Z : ℤ) + (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))) :
    fullDual Y P₁ W n = 0 := by
  unfold fullDual
  rw [Finset.sum_eq_zero, mul_zero]
  intro y hy
  refine hWSupp _ y fun hMem => hn ?_
  rcases Finset.mem_Icc.mp hMem with ⟨h1, hZ⟩
  have hAbs := abs_eval_le_polyCoeffSum_mul_pow (P := P₁) hy
  rcases abs_le.mp hAbs with ⟨hLo, hHi⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Exact untruncated dual Fubini identity for ANY `g : ℤ → ℂ` (no support restriction on `g`). -/
private lemma mul_sum_fullDual_eq {Y Z : ℕ} (hY : 1 ≤ Y) (P₁ : Polynomial ℤ)
    {W : ℤ → ℤ → ℂ}
    (hWSupp : ∀ x y, x ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → W x y = 0)
    (g : ℤ → ℂ) :
    let I_env := Finset.Icc (1 - (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))
      ((Z : ℤ) + (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))
    (Y : ℂ) * ∑ n ∈ I_env, g n * fullDual Y P₁ W n =
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g (x + P₁.eval y) * W x y := by
  intro I_env
  have hYNeC : (Y : ℂ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 by omega)
  have hCancel : (Y : ℂ) * (((Y : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hYNeC]
  have hExpand :
      (Y : ℂ) * ∑ n ∈ I_env, g n * fullDual Y P₁ W n =
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ n ∈ I_env, g n * W (n - P₁.eval y) y := by
    unfold fullDual
    rw [Finset.mul_sum]
    have hStep :
        ∑ n ∈ I_env, (Y : ℂ) * (g n * ((((Y : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W (n - P₁.eval y) y)) =
          ∑ n ∈ I_env, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), g n * W (n - P₁.eval y) y := by
      refine Finset.sum_congr rfl fun n _ => ?_
      calc
        (Y : ℂ) * (g n * ((((Y : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W (n - P₁.eval y) y))
            = ((Y : ℂ) * (((Y : ℝ)⁻¹ : ℝ) : ℂ)) *
                (g n * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), W (n - P₁.eval y) y) := by ring
        _ = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), g n * W (n - P₁.eval y) y := by
              rw [hCancel, one_mul, Finset.mul_sum]
    rw [hStep, Finset.sum_comm]
  rw [hExpand]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hAbs := abs_eval_le_polyCoeffSum_mul_pow (P := P₁) hy
  rcases abs_le.mp hAbs with ⟨hLo, hHi⟩
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  have hSub : I_Z.image (fun x => x + P₁.eval y) ⊆ I_env := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hxZ⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hImg :
      ∑ x ∈ I_Z, g (x + P₁.eval y) * W x y =
        ∑ n ∈ I_Z.image (fun x => x + P₁.eval y), g n * W (n - P₁.eval y) y := by
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_right]
  rw [hImg]
  exact (Finset.sum_subset hSub fun n _ hnNot => by
    have hNotZ : n - P₁.eval y ∉ I_Z := fun hMem =>
      hnNot (Finset.mem_image.mpr ⟨n - P₁.eval y, hMem, sub_add_cancel n (P₁.eval y)⟩)
    rw [hWSupp _ y hNotZ, mul_zero]).symm

/-- Exact Cauchy-Schwarz dualization on `I_env`: replaces `f₁` by `star ∘ fullDual` losing only
`γ ↦ γ^2 / (1 + 2 * polyCoeffSum P₁)`. -/
private lemma dual_cs_lower {Y Z : ℕ} (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (P₁ : Polynomial ℤ)
    (hL1LeZ : Y ^ P₁.natDegree ≤ Z)
    {W : ℤ → ℤ → ℂ} (hWSupp : ∀ x y, x ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → W x y = 0)
    {f₁ : ℤ → ℂ} (hf₁ : ∀ n, ‖f₁ n‖ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ)
    (hCorr : γ * ((Z : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), f₁ (x + P₁.eval y) * W x y‖) :
    (γ ^ 2 / ((1 + 2 * polyCoeffSum P₁ : ℕ) : ℝ)) * ((Z : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), star (fullDual Y P₁ W (x + P₁.eval y)) * W x y‖ := by
  let L₁ : ℕ := Y ^ P₁.natDegree
  let A_P : ℕ := polyCoeffSum P₁
  let I_env := Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ))
  let K := fullDual Y P₁ W
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hDenPos : (0 : ℝ) < ((1 + 2 * A_P : ℕ) : ℝ) := by positivity
  have hCardLe : (I_env.card : ℝ) ≤ ((1 + 2 * A_P : ℕ) : ℝ) * (Z : ℝ) := by
    have hCard : I_env.card = Z + 2 * (A_P * L₁) := by
      dsimp [I_env]
      rw [Int.card_Icc]
      have hAL0 : (0 : ℤ) ≤ (A_P : ℤ) * (L₁ : ℤ) := by positivity
      have hSub : (Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ) + 1 - (1 - (A_P : ℤ) * (L₁ : ℤ)) =
          ((Z + 2 * (A_P * L₁) : ℕ) : ℤ) := by push_cast; ring
      rw [hSub, Int.toNat_natCast]
    have hNatLe : Z + 2 * (A_P * L₁) ≤ (1 + 2 * A_P) * Z := by
      have h1 : A_P * L₁ ≤ A_P * Z := Nat.mul_le_mul_left A_P hL1LeZ
      nlinarith
    have hNat : I_env.card ≤ (1 + 2 * A_P) * Z := hCard ▸ hNatLe
    exact_mod_cast hNat
  have hFub1 := mul_sum_fullDual_eq hY P₁ hWSupp f₁
  have hFub2 := mul_sum_fullDual_eq hY P₁ hWSupp (fun n => star (K n))
  have hSumLower : γ * (Z : ℝ) ≤ ‖∑ n ∈ I_env, f₁ n * K n‖ := by
    have h1 := hCorr
    rw [← hFub1, norm_mul, Complex.norm_natCast] at h1
    nlinarith
  have hCS : ‖∑ n ∈ I_env, f₁ n * K n‖ ^ 2 ≤ (I_env.card : ℝ) * ∑ n ∈ I_env, ‖K n‖ ^ 2 := by
    have hTri : ‖∑ n ∈ I_env, f₁ n * K n‖ ≤ ∑ n ∈ I_env, ‖K n‖ * 1 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf₁ n)
    calc
      ‖∑ n ∈ I_env, f₁ n * K n‖ ^ 2
          ≤ (∑ n ∈ I_env, ‖K n‖ * 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      _ ≤ (∑ n ∈ I_env, ‖K n‖ ^ 2) * (∑ _n ∈ I_env, (1 : ℝ) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (I_env.card : ℝ) * ∑ n ∈ I_env, ‖K n‖ ^ 2 := by simp [mul_comm]
  have hEnergy : (γ ^ 2 / ((1 + 2 * A_P : ℕ) : ℝ)) * (Z : ℝ) ≤ ∑ n ∈ I_env, ‖K n‖ ^ 2 := by
    have hSq : (γ * (Z : ℝ)) ^ 2 ≤ ((1 + 2 * A_P : ℕ) : ℝ) * (Z : ℝ) * ∑ n ∈ I_env, ‖K n‖ ^ 2 := by
      calc
        (γ * (Z : ℝ)) ^ 2 ≤ ‖∑ n ∈ I_env, f₁ n * K n‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hSumLower 2
        _ ≤ (I_env.card : ℝ) * ∑ n ∈ I_env, ‖K n‖ ^ 2 := hCS
        _ ≤ (((1 + 2 * A_P : ℕ) : ℝ) * (Z : ℝ)) * ∑ n ∈ I_env, ‖K n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hCardLe (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hDenPos]
    have hCancel : γ ^ 2 * (Z : ℝ) * (Z : ℝ) ≤
        ((1 + 2 * A_P : ℕ) : ℝ) * (Z : ℝ) * ∑ n ∈ I_env, ‖K n‖ ^ 2 := by
      linarith [show (γ * (Z : ℝ)) ^ 2 = γ ^ 2 * (Z : ℝ) * (Z : ℝ) by ring]
    nlinarith
  have hReal : (∑ n ∈ I_env, star (K n) * K n) = ((∑ n ∈ I_env, ‖K n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hNormEq : ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), star (K (x + P₁.eval y)) * W x y‖ =
      (Y : ℝ) * ∑ n ∈ I_env, ‖K n‖ ^ 2 := by
    rw [← hFub2, norm_mul, Complex.norm_natCast, hReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hNormEq]
  have hMul := mul_le_mul_of_nonneg_left hEnergy hYPos.le
  linarith

/-- Exact conjugate flip-back identity:
`‖∑_{y, x} star(ψ(x + P₁(y))) * W x y‖ = Y * ‖∑_{n ∈ I_env} star(K n) * ψ n‖`. -/
private lemma norm_flip_back_eq {Y Z : ℕ} (hY : 1 ≤ Y) (P₁ : Polynomial ℤ)
    {W : ℤ → ℤ → ℂ} (hWSupp : ∀ x y, x ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → W x y = 0)
    (ψ : ℤ → ℂ) :
    let I_env := Finset.Icc (1 - (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))
      ((Z : ℤ) + (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))
    ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), star (ψ (x + P₁.eval y)) * W x y‖ =
      (Y : ℝ) * ‖∑ n ∈ I_env, star (fullDual Y P₁ W n) * ψ n‖ := by
  intro I_env
  rw [← mul_sum_fullDual_eq hY P₁ hWSupp (fun n => star (ψ n)), norm_mul, Complex.norm_natCast]
  congr 1
  have hStar : star (∑ n ∈ I_env, star (fullDual Y P₁ W n) * ψ n) =
      ∑ n ∈ I_env, star (ψ n) * fullDual Y P₁ W n := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul, star_star]
  rw [← hStar, norm_star]

/-! ### 5. Slot-Dropping Combinators (`dropSlotOne`, `dropPrefix`) -/

/-- Drops slot `1` from a tuple of length `r + 3`, keeping slot `0` and slots `2 .. r + 2`. -/
def dropSlotOne {α : Type*} {r : ℕ} (g : Fin (r + 3) → α) : Fin (r + 2) → α :=
  Fin.cases (g 0) (fun u : Fin (r + 1) => g u.succ.succ)

/-- Drops the first `s` positive slots (`1 .. s`), keeping slot `0` and slots `s + 1 .. r + s + 1`. -/
def dropPrefix {α : Type*} {r : ℕ} : (s : ℕ) → (Fin (r + s + 2) → α) → (Fin (r + 2) → α)
  | 0, g => g
  | s + 1, g => dropPrefix s (dropSlotOne g)

/-- Replaces slot `0` of `dropPrefix s f` by `a'`, leaving all remaining tail slots untouched. -/
def dropPrefixFun {r s : ℕ} (a' : ℤ → ℂ) (f : Fin (r + s + 2) → ℤ → ℂ) : Fin (r + 2) → ℤ → ℂ :=
  Fin.cases a' (fun u : Fin (r + 1) => dropPrefix s f u.succ)

private lemma dropSlotOne_zero {α : Type*} {r : ℕ} (g : Fin (r + 3) → α) :
    dropSlotOne g 0 = g 0 := rfl

private lemma dropSlotOne_succ {α : Type*} {r : ℕ} (g : Fin (r + 3) → α) (u : Fin (r + 1)) :
    dropSlotOne g u.succ = g u.succ.succ := rfl

private lemma dropSlotOne_last {α : Type*} {r : ℕ} (g : Fin (r + 3) → α) :
    dropSlotOne g (Fin.last (r + 1)) = g (Fin.last (r + 2)) := by
  have h1 : Fin.last (r + 1) = (Fin.last r).succ := rfl
  have h2 : Fin.last (r + 2) = (Fin.last r).succ.succ := rfl
  rw [h1, h2, dropSlotOne_succ]

private lemma dropPrefix_zero_slot {α : Type*} {r : ℕ} :
    ∀ (s : ℕ) (g : Fin (r + s + 2) → α), dropPrefix s g 0 = g 0
  | 0, _ => rfl
  | s + 1, g => by
    simp only [dropPrefix]
    exact (dropPrefix_zero_slot s (dropSlotOne g)).trans rfl

private lemma dropPrefix_last {α : Type*} {r : ℕ} :
    ∀ (s : ℕ) (g : Fin (r + s + 2) → α),
      dropPrefix s g (Fin.last (r + 1)) = g (Fin.last (r + s + 1))
  | 0, _ => rfl
  | s + 1, g => by
    simp only [dropPrefix]
    exact (dropPrefix_last s (dropSlotOne g)).trans (dropSlotOne_last g)

private lemma sum_Icc_eq_sum_Icc_env {Z R : ℕ} {g : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n =
      ∑ n ∈ Finset.Icc (1 - (R : ℤ)) ((Z : ℤ) + (R : ℤ)), g n := by
  refine Finset.sum_subset ?_ fun n _ hn => hSupp n hn
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨h1, hZ⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Helper replacing slot `0` cleanly with an explicit non-dependent result type. -/
def replaceSlot0 {α : Type*} {n : ℕ} (a : α) (rest : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a rest

private lemma dropPrefix_succ_val {α : Type*} {r : ℕ} :
    ∀ (s : ℕ) (g : Fin (r + s + 2) → α) (u : Fin (r + 1)),
      dropPrefix s g u.succ = g ⟨u.val + s + 1, by omega⟩
  | 0, _, _ => rfl
  | s + 1, g, u => by
    simp only [dropPrefix]
    rw [dropPrefix_succ_val s (dropSlotOne g) u]
    have hEq : (⟨u.val + s + 1, by omega⟩ : Fin (r + s + 2)) =
        (⟨u.val + s, by omega⟩ : Fin (r + s + 1)).succ := by
      apply Fin.ext; simp
    rw [hEq, dropSlotOne_succ]
    exact congrArg g (Fin.ext (by simp; omega))

private lemma dropPrefix_succ_eq_of_eq_succ {α : Type*} {r : ℕ}
    (s : ℕ) {g₁ g₂ : Fin (r + s + 2) → α}
    (hEq : ∀ u : Fin (r + s + 1), g₁ u.succ = g₂ u.succ) (u : Fin (r + 1)) :
    dropPrefix s g₁ u.succ = dropPrefix s g₂ u.succ := by
  rw [dropPrefix_succ_val, dropPrefix_succ_val]
  have hIdx : (⟨u.val + s + 1, by omega⟩ : Fin (r + s + 2)) =
      (⟨u.val + s, by omega⟩ : Fin (r + s + 1)).succ := by
    apply Fin.ext; simp
  rw [hIdx]
  exact hEq ⟨u.val + s, by omega⟩

private lemma dropSlotOne_strictMono {r : ℕ} {P : Fin (r + 3) → Polynomial ℤ}
    (hMono : ∀ i j : Fin (r + 3), i < j → (P i).natDegree < (P j).natDegree) :
    ∀ i j : Fin (r + 2), i < j → (dropSlotOne P i).natDegree < (dropSlotOne P j).natDegree := by
  intro i j
  refine Fin.cases ?_ (fun u₁ => ?_) i
  · refine Fin.cases (fun hlt => absurd hlt (lt_irrefl _)) (fun u₂ _ => ?_) j
    rw [dropSlotOne_zero, dropSlotOne_succ]
    exact hMono 0 u₂.succ.succ (Fin.succ_pos _)
  · refine Fin.cases (fun hlt => absurd hlt (Fin.not_lt_zero _)) (fun u₂ hlt => ?_) j
    rw [dropSlotOne_succ, dropSlotOne_succ]
    exact hMono u₁.succ.succ u₂.succ.succ
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mp hlt)))

private lemma dropSlotOne_deg_ge_two {r : ℕ} {P : Fin (r + 3) → Polynomial ℤ}
    (hMono : ∀ i j : Fin (r + 3), i < j → (P i).natDegree < (P j).natDegree) :
    2 ≤ (dropSlotOne P (Fin.succ (0 : Fin (r + 1)))).natDegree := by
  have h01 : (0 : Fin (r + 3)) < Fin.succ (0 : Fin (r + 2)) := Fin.succ_pos _
  have h12 : Fin.succ (0 : Fin (r + 2)) < (Fin.succ (0 : Fin (r + 1))).succ :=
    Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)
  have hd1 := hMono _ _ h01
  have hd2 := hMono _ _ h12
  rw [dropSlotOne_succ]
  omega

private lemma prod_split_slotOne {r : ℕ} (g : Fin (r + 3) → ℂ) :
    ∏ i : Fin (r + 3), g i =
      g (Fin.succ (0 : Fin (r + 2))) *
        (g 0 * ∏ u : Fin (r + 1), g u.succ.succ) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  ring

private lemma prod_dropSlotOne {r : ℕ} (a : ℂ) (g : Fin (r + 3) → ℂ) :
    ∏ i : Fin (r + 2), (Fin.cases a (fun u : Fin (r + 1) => g u.succ.succ) i) =
      a * ∏ u : Fin (r + 1), g u.succ.succ := by
  rw [Fin.prod_univ_succ]
  rfl

/-! ### 6. Single-Slot Deletion Step (`delete_one_slot`) and Serial Induction (`delete_prefix_slots`) -/

/-- Single-slot deletion step (`L3_SERIAL_GEOMETRY` §C.1–C.2): deletes slot `1` via untruncated
dual `fullDual` → `SingleSlotReadoutHyp` → conjugate flip-back →
`PeluseFejerY.exists_linear_phase_of_single_poly_lipschitz`, updating ONLY `(a(x), β)`. -/
private lemma delete_one_slot (hRead : SingleSlotReadoutHyp) {r : ℕ}
    (P : Fin (r + 3) → Polynomial ℤ)
    (hP0 : P 0 = 0)
    (hEval0 : ∀ i, (P i).eval 0 = 0)
    (hMono : ∀ i j : Fin (r + 3), i < j → (P i).natDegree < (P j).natDegree) :
    ∃ (c_step E_step c₀_step : ℝ) (Y₀ : ℕ),
      0 < c_step ∧ c_step ≤ 1 ∧ 1 ≤ E_step ∧ 0 < c₀_step ∧ 1 ≤ Y₀ ∧
      ∀ (Y Z : ℕ), Y₀ ≤ Y → Y ^ (P (Fin.last (r + 2))).natDegree ≤ Z →
        ∀ (β : ℝ) (f : Fin (r + 3) → ℤ → ℂ) (γ : ℝ),
          (β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + 2)))).natDegree) →
          0 < γ → γ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → f 0 n = 0) →
          γ * ((Z : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β * (y : ℝ)) *
              ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                ∏ i : Fin (r + 3), f i (x + (P i).eval y)‖ →
          γ ≤ (Y : ℝ) ^ (-c₀_step) ∨
          ∃ (β' : ℝ) (a' : ℤ → ℂ),
            (∀ n : ℤ, ‖a' n‖ ≤ 1) ∧
            (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → a' n = 0) ∧
            (c_step * γ ^ E_step) * ((Z : ℝ) * (Y : ℝ)) ≤
              ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β' * (y : ℝ)) *
                ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                  ∏ i : Fin (r + 2),
                    replaceSlot0 a' (fun u : Fin (r + 1) => f u.succ.succ) i
                      (x + (dropSlotOne P i).eval y)‖ := by
  obtain ⟨C₁, B, c₁, c₀, Y₀_r, hC₁, hB, hc₁, hc₁Le, hc₀, hY₀_r, hReadMain⟩ :=
    hRead (r + 1) P hP0 hEval0 hMono
  let P₁ : Polynomial ℤ := P (Fin.succ (0 : Fin (r + 2)))
  let A_P : ℕ := polyCoeffSum P₁
  let D_env : ℝ := ((1 + 2 * A_P : ℕ) : ℝ)
  have hDenvGe1 : 1 ≤ D_env := by dsimp [D_env]; exact_mod_cast (show 1 ≤ 1 + 2 * A_P by omega)
  have hDenvPos : 0 < D_env := by linarith
  let M_P : ℝ := PeluseFejerY.polyCoeffNorm P₁ * (P₁.natDegree : ℝ) * 2 ^ (P₁.natDegree - 1)
  have hMPnn : 0 ≤ M_P := by
    dsimp [M_P]
    have hNormNN := PeluseFejerY.polyCoeffNorm_nonneg P₁
    positivity
  let c_step : ℝ := (c₁ ^ 2 / (96 * (M_P + 1) * C₁)) * (D_env⁻¹) ^ (3 * B)
  let E_step : ℝ := 6 * B
  let c₀_step : ℝ := c₀ / 4
  let Y₀ : ℕ := max Y₀_r (⌈D_env ^ (2 / c₀)⌉₊ + 1)
  have hc_stepPos : 0 < c_step := by dsimp [c_step]; positivity
  have hc_stepLe1 : c_step ≤ 1 := by
    dsimp [c_step]
    have hFracLe1 : c₁ ^ 2 / (96 * (M_P + 1) * C₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hc1Sq : c₁ ^ 2 ≤ 1 := by nlinarith
      have hDenGe : 1 ≤ 96 * (M_P + 1) * C₁ := by nlinarith
      linarith
    have hInvLe1 : (D_env⁻¹) ^ (3 * B) ≤ 1 :=
      Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hDenvGe1) (by positivity)
    exact (mul_le_mul hFracLe1 hInvLe1 (by positivity) zero_le_one).trans_eq (mul_one 1)
  have hE_stepGe1 : 1 ≤ E_step := by dsimp [E_step]; linarith
  have hc₀_stepPos : 0 < c₀_step := by dsimp [c₀_step]; positivity
  have hY₀Ge1 : 1 ≤ Y₀ := hY₀_r.trans (le_max_left _ _)
  refine ⟨c_step, E_step, c₀_step, Y₀, hc_stepPos, hc_stepLe1, hE_stepGe1, hc₀_stepPos, hY₀Ge1, ?_⟩
  intro Y Z hY hZ β f γ hβdeg hγ0 hγ1 hf1 hf0Supp hCorr
  have hY_r : Y₀_r ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := hY₀_r.trans hY_r
  have hZ1 : 1 ≤ Z := (Nat.one_le_pow _ _ hY1).trans hZ
  have hDeg1Pos : 1 ≤ P₁.natDegree := by
    have h01 := hMono 0 (Fin.succ (0 : Fin (r + 2))) (Fin.succ_pos _)
    rw [hP0, Polynomial.natDegree_zero] at h01
    exact h01
  have hDeg1LeLast : P₁.natDegree ≤ (P (Fin.last (r + 2))).natDegree := by
    rcases eq_or_lt_of_le (Fin.le_last (Fin.succ (0 : Fin (r + 2)))) with hEq | hLt
    · exact le_of_eq (congrArg (fun x => (P x).natDegree) hEq)
    · exact (hMono _ _ hLt).le
  have hL1LeZ : Y ^ P₁.natDegree ≤ Z := (Nat.pow_le_pow_right hY1 hDeg1LeLast).trans hZ
  -- Build untruncated dual `K` for slot `1`
  let F_tail : ℤ → ℤ → ℂ := fun x y =>
    f 0 x * ∏ u : Fin (r + 1), f u.succ.succ (x + (P u.succ.succ).eval y)
  let W : ℤ → ℤ → ℂ := fun x y => Common.eC (β * (y : ℝ)) * F_tail x y
  have hFtail1 : ∀ x y, ‖F_tail x y‖ ≤ 1 := fun x y => by
    dsimp [F_tail]
    rw [norm_mul]
    exact (mul_le_mul (hf1 0 x)
      (norm_prod_le_one Finset.univ _ fun u _ => hf1 u.succ.succ _)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hW1 : ∀ x y, ‖W x y‖ ≤ 1 := fun x y => by
    dsimp [W]
    rw [norm_mul, norm_eC_eq_one, one_mul]
    exact hFtail1 x y
  have hWSupp : ∀ x y, x ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → W x y = 0 := fun x y hx => by
    dsimp [W, F_tail]
    rw [hf0Supp x hx, zero_mul, mul_zero]
  have hRewrite (g : ℤ → ℂ) :
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β * (y : ℝ)) *
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
          ∏ i : Fin (r + 3),
            replaceSlot0 (f 0) (replaceSlot0 g (fun u : Fin (r + 1) => f u.succ.succ)) i
              (x + (P i).eval y) =
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g (x + P₁.eval y) * W x y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_split_slotOne]
    have hEval0P : (P 0).eval y = 0 := by rw [hP0, Polynomial.eval_zero]
    have hSlot1 : replaceSlot0 (f 0) (replaceSlot0 g (fun u : Fin (r + 1) => f u.succ.succ))
        (Fin.succ (0 : Fin (r + 2))) = g := rfl
    have hSlot0 : replaceSlot0 (f 0) (replaceSlot0 g (fun u : Fin (r + 1) => f u.succ.succ)) 0 =
        f 0 := rfl
    have hSlotRest : ∀ u : Fin (r + 1),
        replaceSlot0 (f 0) (replaceSlot0 g (fun u : Fin (r + 1) => f u.succ.succ)) u.succ.succ =
          f u.succ.succ := fun _ => rfl
    rw [hSlot1, hSlot0]
    simp only [hSlotRest]
    dsimp [W, F_tail, P₁]
    rw [hEval0P, add_zero]
    ring
  have hCorrW : γ * ((Z : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), f (Fin.succ (0 : Fin (r + 2))) (x + P₁.eval y) * W x y‖ := by
    have hEqProd :
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β * (y : ℝ)) *
          ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 3), f i (x + (P i).eval y) =
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
            f (Fin.succ (0 : Fin (r + 2))) (x + P₁.eval y) * W x y := by
      rw [← hRewrite (f (Fin.succ (0 : Fin (r + 2))))]
      refine Finset.sum_congr rfl fun y _ => congrArg _ (Finset.sum_congr rfl fun x _ =>
        Finset.prod_congr rfl fun i _ => ?_)
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    rwa [hEqProd] at hCorr
  let K : ℤ → ℂ := fullDual Y P₁ W
  let γ₁ : ℝ := γ ^ 2 / D_env
  have hγ₁Pos : 0 < γ₁ := by dsimp [γ₁]; positivity
  have hγ₁Le1 : γ₁ ≤ 1 := by
    dsimp [γ₁]
    rw [div_le_one hDenvPos]
    have hSq : γ ^ 2 ≤ 1 := by nlinarith
    linarith
  have hDualCorr := dual_cs_lower hY1 hZ1 P₁ hL1LeZ hWSupp (hf1 _) hγ0 hCorrW
  let fDual : Fin (r + 3) → ℤ → ℂ :=
    replaceSlot0 (f 0) (replaceSlot0 (fun n => star (K n)) (fun u : Fin (r + 1) => f u.succ.succ))
  have hfDual1 : ∀ i n, ‖fDual i n‖ ≤ 1 := fun i n => by
    refine Fin.cases (hf1 0 n) (fun j => Fin.cases ?_ (fun u => hf1 u.succ.succ n) j) i
    change ‖star (K n)‖ ≤ 1
    rw [norm_star]
    exact norm_fullDual_le_one hY1 P₁ hW1 n
  have hDualCorrFmt : γ₁ * ((Z : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β * (y : ℝ)) *
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 3), fDual i (x + (P i).eval y)‖ := by
    rw [hRewrite (fun n => star (K n))]
    exact hDualCorr
  rcases hReadMain Y Z hY_r hZ β fDual γ₁ hβdeg hγ₁Pos hγ₁Le1 hfDual1 hf0Supp hDualCorrFmt with
      hSmall | ⟨q, ψ, hq1, hqLe, hψ1, hψLip, hψCorr⟩
  · left
    have hYThr : ⌈(D_env⁻¹)⁻¹ ^ (2 / c₀)⌉₊ + 1 ≤ Y := by
      rw [inv_inv]
      exact (le_max_right _ _).trans hY
    have hSmall' : D_env⁻¹ * γ ^ (2 : ℝ) ≤ (Y : ℝ) ^ (-c₀) := by
      rw [Real.rpow_two]
      simpa only [γ₁, div_eq_inv_mul] using hSmall
    have hγOut := small_Y_of_scaled_pow (inv_pos.mpr hDenvPos) (by norm_num : (0 : ℝ) < 2)
      hc₀ hγ0 hYThr hSmall'
    have hExpEq : -(c₀ / (2 * 2)) = -c₀_step := by dsimp [c₀_step]; ring
    rwa [hExpEq] at hγOut
  · right
    let Φ : ℤ → ℂ := fun n => star (ψ n)
    have hΦ1 : ∀ n, ‖Φ n‖ ≤ 1 := fun n => by
      change ‖star (ψ n)‖ ≤ 1
      rw [norm_star]
      exact hψ1 n
    have hΦLip : PeluseExt.IsStepLipschitz q (C₁ * γ₁ ^ (-B) / (Y : ℝ) ^ P₁.natDegree) Φ := by
      have h1 := PeluseExt.isStepLipschitz_conj hψLip
      simpa only [Nat.cast_pow] using h1
    let ρ : ℝ := c₁ * γ₁ ^ B
    have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ ≤ 1 := by
      dsimp [ρ]
      have hPow : γ₁ ^ B ≤ 1 := Real.rpow_le_one hγ₁Pos.le hγ₁Le1 (by linarith)
      nlinarith
    have hFlip : ρ * (((Finset.Icc (1 : ℤ) (Z : ℤ)).card : ℝ) * (Y : ℝ)) ≤
        ‖∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Φ (x + P₁.eval y) * (Common.eC (β * (y : ℝ)) * F_tail x y)‖ := by
      have hCardZ : ((Finset.Icc (1 : ℤ) (Z : ℤ)).card : ℝ) = (Z : ℝ) := by
        have hC : (Finset.Icc (1 : ℤ) (Z : ℤ)).card = Z := by rw [Int.card_Icc]; omega
        exact_mod_cast hC
      rw [hCardZ, Finset.sum_comm]
      have hEqFlip := norm_flip_back_eq hY1 P₁ hWSupp ψ
      change _ ≤ ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
        star (ψ (x + P₁.eval y)) * W x y‖
      rw [hEqFlip]
      have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have hMul := mul_le_mul_of_nonneg_left hψCorr hYPos.le
      have hNormEq :
          ‖∑ n ∈ Finset.Icc (1 - ((∑ t ∈ Finset.range (P₁.natDegree + 1), (P₁.coeff t).natAbs : ℕ) : ℤ) *
              ((Y ^ P₁.natDegree : ℕ) : ℤ))
              ((Z : ℤ) + ((∑ t ∈ Finset.range (P₁.natDegree + 1), (P₁.coeff t).natAbs : ℕ) : ℤ) *
              ((Y ^ P₁.natDegree : ℕ) : ℤ)),
            fDual (Fin.succ (0 : Fin (r + 2))) n * ψ n‖ =
          ‖∑ n ∈ Finset.Icc (1 - (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ))
              ((Z : ℤ) + (polyCoeffSum P₁ : ℤ) * ((Y ^ P₁.natDegree : ℕ) : ℤ)),
            star (fullDual Y P₁ W n) * ψ n‖ := rfl
      rw [hNormEq] at hMul
      have hLhsEq : ρ * ((Z : ℝ) * (Y : ℝ)) = (Y : ℝ) * (c₁ * γ₁ ^ B * (Z : ℝ)) := by
        dsimp [ρ]; ring
      rw [hLhsEq]
      exact hMul
    obtain ⟨β', c, hc1, hcSupp, hFejer⟩ :=
      PeluseFejerY.exists_linear_phase_of_single_poly_lipschitz hY1 hq1 hρ0 hρ1 hDeg1Pos
        (by positivity) hΦ1 hΦLip (fun x _ y _ => hFtail1 x y) hFlip
    let a' : ℤ → ℂ := fun x => c x * f 0 x
    have ha'1 : ∀ x, ‖a' x‖ ≤ 1 := fun x => by
      dsimp [a']; rw [norm_mul]
      exact (mul_le_mul (hc1 x) (hf1 0 x) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have ha'Supp : ∀ x, x ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → a' x = 0 := fun x hx => by
      dsimp [a']; rw [hcSupp x hx, zero_mul]
    refine ⟨β', a', ha'1, ha'Supp, ?_⟩
    -- Clean algebraic lower bound on the Fejer output coefficient
    have hγ₁NegBGe1 : 1 ≤ γ₁ ^ (-B) := by
      rw [Real.rpow_neg hγ₁Pos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ₁Pos B)).mpr
        (Real.rpow_le_one hγ₁Pos.le hγ₁Le1 (by linarith))
    have hMaxLe : max (C₁ * γ₁ ^ (-B) * M_P + (q : ℝ)) 1 ≤ (M_P + 1) * C₁ * γ₁ ^ (-B) := by
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    have hCoeffLower : c_step * γ ^ E_step ≤
        (1 / 96 : ℝ) * ρ ^ 2 / max (C₁ * γ₁ ^ (-B) * M_P + (q : ℝ)) 1 := by
      have hStep1 :
          (1 / 96 : ℝ) * ρ ^ 2 / ((M_P + 1) * C₁ * γ₁ ^ (-B)) ≤
            (1 / 96 : ℝ) * ρ ^ 2 / max (C₁ * γ₁ ^ (-B) * M_P + (q : ℝ)) 1 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hMaxLe
      have hStep2 : c_step * γ ^ E_step = (1 / 96 : ℝ) * ρ ^ 2 / ((M_P + 1) * C₁ * γ₁ ^ (-B)) := by
        have hPow3 : γ₁ ^ (3 * B) = (D_env⁻¹) ^ (3 * B) * γ ^ (6 * B) := by
          dsimp [γ₁]
          rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_two,
            ← Real.rpow_mul hγ0.le]
          congr 2; ring
        have hPowDiv : (γ₁ ^ B) ^ 2 / γ₁ ^ (-B) = γ₁ ^ (3 * B) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ₁Pos.le, ← Real.rpow_sub hγ₁Pos]
          congr 1; ring
        dsimp [c_step, E_step, ρ]
        rw [mul_pow, mul_assoc, ← hPow3, ← hPowDiv, div_mul_div_comm, one_div, inv_mul_eq_div,
          div_div]
        congr 1
        ring
      linarith
    have hCardZ : ((Finset.Icc (1 : ℤ) (Z : ℤ)).card : ℝ) = (Z : ℝ) := by
      have hC : (Finset.Icc (1 : ℤ) (Z : ℤ)).card = Z := by rw [Int.card_Icc]; omega
      exact_mod_cast hC
    rw [hCardZ] at hFejer
    have hSumEq :
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC (β' * (y : ℝ)) * F_tail x y =
          ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β' * (y : ℝ)) *
            ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
              ∏ i : Fin (r + 2),
                replaceSlot0 a' (fun u : Fin (r + 1) => f u.succ.succ) i
                  (x + (dropSlotOne P i).eval y) := by
      calc
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), c x * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC (β' * (y : ℝ)) * F_tail x y
            = ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                Common.eC (β' * (y : ℝ)) * (c x * F_tail x y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β' * (y : ℝ)) *
              ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), c x * F_tail x y := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by
              refine Finset.sum_congr rfl fun y _ => congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
              have hP0' : (dropSlotOne P 0).eval y = 0 := by
                rw [dropSlotOne_zero, hP0, Polynomial.eval_zero]
              rw [Fin.prod_univ_succ]
              dsimp [a', F_tail, replaceSlot0]
              rw [hP0', add_zero]
              simp only [dropSlotOne_succ]
              ring
    rw [hSumEq] at hFejer
    exact (mul_le_mul_of_nonneg_right hCoeffLower (by positivity)).trans hFejer

/-- Serial induction deleting the first `s` positive-degree slots (`L3_SERIAL_GEOMETRY` §C). -/
theorem delete_prefix_slots (hRead : SingleSlotReadoutHyp) :
    ∀ (s r : ℕ) (P : Fin (r + s + 2) → Polynomial ℤ),
      P 0 = 0 →
      (∀ i, (P i).eval 0 = 0) →
      (∀ i j : Fin (r + s + 2), i < j → (P i).natDegree < (P j).natDegree) →
      ∃ (c_del E_del c₀_del : ℝ) (Y₀ : ℕ),
        0 < c_del ∧ c_del ≤ 1 ∧ 1 ≤ E_del ∧ 0 < c₀_del ∧ 1 ≤ Y₀ ∧
        ∀ (Y Z : ℕ), Y₀ ≤ Y → Y ^ (P (Fin.last (r + s + 1))).natDegree ≤ Z →
          ∀ (β : ℝ) (f : Fin (r + s + 2) → ℤ → ℂ) (γ : ℝ),
            (β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + s + 1)))).natDegree) →
            0 < γ → γ ≤ 1 →
            (∀ i n, ‖f i n‖ ≤ 1) →
            (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → f 0 n = 0) →
            γ * ((Z : ℝ) * (Y : ℝ)) ≤
              ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β * (y : ℝ)) *
                ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                  ∏ i : Fin (r + s + 2), f i (x + (P i).eval y)‖ →
            γ ≤ (Y : ℝ) ^ (-c₀_del) ∨
            ∃ (β' : ℝ) (a' : ℤ → ℂ),
              (β' = 0 ∨ 2 ≤ (dropPrefix s P (Fin.succ (0 : Fin (r + 1)))).natDegree) ∧
              (∀ n : ℤ, ‖a' n‖ ≤ 1) ∧
              (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → a' n = 0) ∧
              (c_del * γ ^ E_del) * ((Z : ℝ) * (Y : ℝ)) ≤
                ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (β' * (y : ℝ)) *
                  ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                    ∏ i : Fin (r + 2),
                      dropPrefixFun a' f i (x + (dropPrefix s P i).eval y)‖ := by
  intro s
  induction s with
  | zero =>
    intro r P _ _ _
    refine ⟨1, 1, 1, 1, zero_lt_one, le_rfl, le_rfl, zero_lt_one, le_rfl, ?_⟩
    intro Y Z _ _ β f γ hβdeg hγ0 _ hf1 hf0Supp hCorr
    right
    refine ⟨β, f 0, hβdeg, hf1 0, hf0Supp, ?_⟩
    rw [Real.rpow_one, one_mul]
    refine hCorr.trans_eq (congrArg norm (Finset.sum_congr rfl fun y _ =>
      congrArg _ (Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_)))
    refine Fin.cases rfl (fun _ => rfl) i
  | succ s ih =>
    intro r P hP0 hEval0 hMono
    obtain ⟨c₁, E₁, c₀₁, Y₀₁, hc₁Pos, hc₁Le, hE₁Ge, hc₀₁Pos, hY₀₁Ge, hStep1⟩ :=
      delete_one_slot hRead P hP0 hEval0 hMono
    have hP0' : dropSlotOne P 0 = 0 := hP0
    have hEval0' : ∀ i : Fin (r + s + 2), (dropSlotOne P i).eval 0 = 0 := fun i =>
      Fin.cases (hEval0 0) (fun u => hEval0 u.succ.succ) i
    have hMono' := dropSlotOne_strictMono hMono
    obtain ⟨c₂, E₂, c₀₂, Y₀₂, hc₂Pos, hc₂Le, hE₂Ge, hc₀₂Pos, hY₀₂Ge, hTail⟩ :=
      ih r (dropSlotOne P) hP0' hEval0' hMono'
    let c_del : ℝ := c₂ * c₁ ^ E₂
    let E_del : ℝ := E₁ * E₂
    let c₀_del : ℝ := min c₀₁ (c₀₂ / (2 * E₁))
    let Y₀ : ℕ := max (max Y₀₁ Y₀₂) (⌈(c₁⁻¹) ^ (2 / c₀₂)⌉₊ + 1)
    have hc_delPos : 0 < c_del := by dsimp [c_del]; positivity
    have hc_delLe : c_del ≤ 1 := by
      dsimp [c_del]
      have h1 : c₁ ^ E₂ ≤ 1 := Real.rpow_le_one hc₁Pos.le hc₁Le (by linarith)
      nlinarith
    have hE_delGe : 1 ≤ E_del := by dsimp [E_del]; nlinarith
    have hc₀_delPos : 0 < c₀_del := by dsimp [c₀_del]; positivity
    have hY₀Ge : 1 ≤ Y₀ := hY₀₁Ge.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨c_del, E_del, c₀_del, Y₀, hc_delPos, hc_delLe, hE_delGe, hc₀_delPos, hY₀Ge, ?_⟩
    intro Y Z hY hZ β f γ hβdeg hγ0 hγ1 hf1 hf0Supp hCorr
    have hY₁ : Y₀₁ ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
    have hY₂ : Y₀₂ ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
    have hY1 : 1 ≤ Y := hY₀₁Ge.trans hY₁
    rcases hStep1 Y Z hY₁ hZ β f γ hβdeg hγ0 hγ1 hf1 hf0Supp hCorr with
        hSmall1 | ⟨β₁, a₁, ha₁1, ha₁Supp, hCorr1⟩
    · left
      exact hSmall1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1)
        (neg_le_neg (min_le_left _ _)))
    · let f₁ : Fin (r + s + 2) → ℤ → ℂ := replaceSlot0 a₁ (fun u => f u.succ.succ)
      let γ₁ : ℝ := c₁ * γ ^ E₁
      have hγ₁Pos : 0 < γ₁ := by dsimp [γ₁]; positivity
      have hγ₁Le : γ₁ ≤ 1 := by
        dsimp [γ₁]
        have hPow : γ ^ E₁ ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by linarith)
        nlinarith
      have hf₁1 : ∀ i n, ‖f₁ i n‖ ≤ 1 := fun i n =>
        Fin.cases (ha₁1 n) (fun u => hf1 u.succ.succ n) i
      have hZ' : Y ^ (dropSlotOne P (Fin.last (r + s + 1))).natDegree ≤ Z := by
        have hL := dropSlotOne_last (r := r + s) P
        rw [hL]; exact hZ
      have hβ₁deg : β₁ = 0 ∨ 2 ≤ (dropSlotOne P (Fin.succ (0 : Fin (r + s + 1)))).natDegree :=
        Or.inr (dropSlotOne_deg_ge_two hMono)
      rcases hTail Y Z hY₂ hZ' β₁ f₁ γ₁ hβ₁deg hγ₁Pos hγ₁Le hf₁1 ha₁Supp hCorr1 with
          hSmall2 | ⟨β', a', hβ'deg, ha'1, ha'Supp, hCorr2⟩
      · left
        have hYThr : ⌈(c₁⁻¹) ^ (2 / c₀₂)⌉₊ + 1 ≤ Y := (le_max_right _ _).trans hY
        have hOut := small_Y_of_scaled_pow hc₁Pos (by linarith : 0 < E₁) hc₀₂Pos hγ0 hYThr hSmall2
        exact hOut.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1)
          (neg_le_neg (min_le_right _ _)))
      · right
        refine ⟨β', a', hβ'deg, ha'1, ha'Supp, ?_⟩
        have hCoeffEq : c_del * γ ^ E_del = c₂ * γ₁ ^ E₂ := by
          dsimp [c_del, E_del, γ₁]
          rw [Real.mul_rpow hc₁Pos.le (by positivity), ← Real.rpow_mul hγ0.le]
          ring
        rw [hCoeffEq]
        refine hCorr2.trans_eq (congrArg norm (Finset.sum_congr rfl fun y _ =>
          congrArg _ (Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_)))
        refine Fin.cases rfl (fun u => ?_) i
        change dropPrefix s f₁ u.succ _ = dropPrefix s (dropSlotOne f) u.succ _
        rw [dropPrefix_succ_eq_of_eq_succ s (g₁ := f₁) (g₂ := dropSlotOne f) (fun _ => rfl) u]
        rfl

/-! ### 7. Unified Any-Slot Slow-Lipschitz Inverse Theorem (`anySlot_lipschitz_of_readout`) -/

/-- Master Part C output: for ANY rebased distinct-degree tuple `Q` (`Q b = 0`) and ANY target
slot `j ≠ b`, serial single-slot deletion + terminal readout yields a `1`-bounded `q`-step
slow-Lipschitz correlator `ψ` of `F j` at scale `L_j = Y ^ (Q j).natDegree`. -/
theorem anySlot_lipschitz_of_readout (hRead : SingleSlotReadoutHyp) :
    ∀ (k : ℕ) (Q : Fin (k + 1) → Polynomial ℤ) (b j : Fin (k + 1)) (K : ℕ),
      1 ≤ k → 1 ≤ K → b ≠ j → Q b = 0 → Function.Injective Q → (∀ i, (Q i).eval 0 = 0) →
      (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (Q i₁).natDegree ≠ (Q i₂).natDegree) →
      ∃ C₁ B c₁ c₀ : ℝ, 1 ≤ C₁ ∧ 1 ≤ B ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let Z : ℕ := K * N
        let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg Q : ℝ))⌋₊
        let L_j : ℕ := Y ^ (Q j).natDegree
        ∀ (F : Fin (k + 1) → ℤ → ℂ) (γ : ℝ),
          0 < γ → γ ≤ 1 →
          (∀ i n, ‖F i n‖ ≤ 1) →
          (∀ i n, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F i n = 0) →
          γ * ((Z : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
              ∏ i, F i (x + (Q i).eval (y : ℤ))‖ →
          γ ≤ (Z : ℝ) ^ (-c₀) ∨
          ∃ (q : ℕ) (ψ : ℤ → ℂ),
            1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
            (∀ n : ℤ, ‖ψ n‖ ≤ 1) ∧
            PeluseExt.IsStepLipschitz q (C₁ * γ ^ (-B) / (L_j : ℝ)) ψ ∧
            c₁ * γ ^ B * (Z : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), F j n * ψ n‖ := by
  intro k Q b j K hk hK hbj hQb hInj hEval0 hDist
  let D : ℕ := PolyDeg Q
  obtain ⟨e, he0, hStrictE, hDegE, hLastE⟩ :=
    exists_sorted_equiv_of_distinctDeg hQb hInj hEval0 hDist
  have hD1 : 1 ≤ D := by
    have h1 := natDegree_pos_of_ne_base hQb hInj hEval0 hbj.symm
    exact h1.trans (Finset.le_sup (f := fun i => (Q i).natDegree) (Finset.mem_univ j))
  let t : Fin (k + 1) := e.symm j
  have htNe0 : t ≠ 0 := by
    intro h0
    have := congrArg e h0
    rw [Equiv.apply_symm_apply, he0] at this
    exact hbj this.symm
  have htPos : 1 ≤ t.val := by
    have hNe : t.val ≠ 0 := fun h => htNe0 (Fin.ext h)
    omega
  let s : ℕ := t.val - 1
  let r : ℕ := k - t.val
  have hLen : r + s + 2 = k + 1 := by
    have := t.isLt; dsimp [r, s]; omega
  let P : Fin (r + s + 2) → Polynomial ℤ := fun i => Q (e (Fin.cast hLen i))
  have hP0 : P 0 = 0 := by
    dsimp [P]
    rw [he0, hQb]
  have hPEval0 : ∀ i, (P i).eval 0 = 0 := fun i => hEval0 _
  have hPMono : ∀ i₁ i₂ : Fin (r + s + 2), i₁ < i₂ → (P i₁).natDegree < (P i₂).natDegree :=
    fun i₁ i₂ hlt => hStrictE _ _ hlt
  have hPLastDeg : (P (Fin.last (r + s + 1))).natDegree = D := by
    dsimp [P, D]
    have hL : Fin.cast hLen (Fin.last (r + s + 1)) = Fin.last k := by
      apply Fin.ext; simp
    rw [hL, hLastE]
  -- Delete the first `s` slots
  obtain ⟨c_del, E_del, c₀_del, Y₀_del, hc_delPos, hc_delLe, hE_delGe, hc₀_delPos, hY₀_delGe, hDel⟩ :=
    delete_prefix_slots hRead s r P hP0 hPEval0 hPMono
  -- Terminal readout on `P_tail := dropPrefix s P`
  let P_tail : Fin (r + 2) → Polynomial ℤ := dropPrefix s P
  have hPTail0 : P_tail 0 = 0 := (dropPrefix_zero_slot s P).trans hP0
  have hPTailEval0 : ∀ i, (P_tail i).eval 0 = 0 := fun i => by
    refine Fin.cases ?_ (fun u => ?_) i
    · rw [hPTail0, Polynomial.eval_zero]
    · dsimp [P_tail]; rw [dropPrefix_succ_val]; exact hPEval0 _
  have hPTailMono : ∀ i₁ i₂ : Fin (r + 2), i₁ < i₂ →
      (P_tail i₁).natDegree < (P_tail i₂).natDegree := by
    intro i₁ i₂
    refine Fin.cases ?_ (fun u₁ => ?_) i₁
    · refine Fin.cases (fun hlt => absurd hlt (lt_irrefl _)) (fun u₂ _ => ?_) i₂
      dsimp [P_tail]
      rw [dropPrefix_zero_slot, dropPrefix_succ_val]
      exact hPMono 0 ⟨u₂.val + s + 1, by omega⟩ (by show (0 : ℕ) < u₂.val + s + 1; omega)
    · refine Fin.cases (fun hlt => absurd hlt (Fin.not_lt_zero _)) (fun u₂ hlt => ?_) i₂
      dsimp [P_tail]
      rw [dropPrefix_succ_val, dropPrefix_succ_val]
      have hu : u₁.val < u₂.val := Fin.succ_lt_succ_iff.mp hlt
      exact hPMono _ _ (by show u₁.val + s + 1 < u₂.val + s + 1; omega)
  have hPTailTarget : P_tail (Fin.succ (0 : Fin (r + 1))) = Q j := by
    change dropPrefix s P (Fin.succ (0 : Fin (r + 1))) = Q j
    rw [dropPrefix_succ_val]
    dsimp [P]
    have hEqT : Fin.cast hLen (⟨0 + s + 1, by omega⟩ : Fin (r + s + 2)) = t := by
      apply Fin.ext; simp [s]; omega
    rw [hEqT]
    exact congrArg Q (Equiv.apply_symm_apply e j)
  obtain ⟨C_r, B_r, c_r, c₀_r, Y₀_r, hCr1, hBr1, hcrPos, hcrLe, hc₀rPos, hY₀r1, hReadTail⟩ :=
    hRead r P_tail hPTail0 hPTailEval0 hPTailMono
  -- Combine constants cleanly
  let C_out : ℝ := C_r * (c_del⁻¹) ^ B_r
  let B_out : ℝ := E_del * B_r
  let c_out : ℝ := c_r * c_del ^ B_r
  let c_Y : ℝ := min c₀_del (c₀_r / (2 * E_del))
  let c₀_out : ℝ := c_Y / (2 * (D : ℝ))
  let Y_min : ℕ := max (max Y₀_del Y₀_r) (⌈(c_del⁻¹) ^ (2 / c₀_r)⌉₊ + 1)
  let N₀ : ℕ := max (Y_min ^ D)
    (max 2 (⌈((2 * (K : ℝ) ^ (1 / (D : ℝ))) ^ c_Y) ^ (2 * (D : ℝ) / c_Y)⌉₊ + 1))
  have hCoutGe1 : 1 ≤ C_out := by
    dsimp [C_out]
    have h1 : 1 ≤ (c_del⁻¹) ^ B_r :=
      Real.one_le_rpow ((one_le_inv₀ hc_delPos).mpr hc_delLe) (by linarith)
    nlinarith
  have hBoutGe1 : 1 ≤ B_out := by dsimp [B_out]; nlinarith
  have hcoutPos : 0 < c_out := by dsimp [c_out]; positivity
  have hcoutLe1 : c_out ≤ 1 := by
    dsimp [c_out]
    have h1 : c_del ^ B_r ≤ 1 := Real.rpow_le_one hc_delPos.le hc_delLe (by linarith)
    nlinarith
  have hcYPos : 0 < c_Y := by dsimp [c_Y]; positivity
  have hc₀OutPos : 0 < c₀_out := by dsimp [c₀_out]; positivity
  refine ⟨C_out, B_out, c_out, c₀_out, hCoutGe1, hBoutGe1, hcoutPos, hcoutLe1, hc₀OutPos, N₀, ?_⟩
  intro N hN Z Y L_j F γ hγ0 hγ1 hF1 hFSupp hCorr
  have hN1 : 1 ≤ N := by
    have := ((le_max_left _ _).trans ((le_max_right _ _).trans hN)); omega
  have hYMin : Y_min ≤ Y := floor_rpow_ge_of_pow_le hD1 ((le_max_left _ _).trans hN)
  have hYDel : Y₀_del ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hYMin
  have hYR : Y₀_r ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hYMin
  have hY1 : 1 ≤ Y := hY₀_delGe.trans hYDel
  have hYDLeZ : Y ^ D ≤ Z := (floor_rpow_pow_le hN1 hD1 le_rfl).trans
    (Nat.le_mul_of_pos_left N (by omega))
  have hZLast : Y ^ (P (Fin.last (r + s + 1))).natDegree ≤ Z := by rw [hPLastDeg]; exact hYDLeZ
  let F_ord : Fin (r + s + 2) → ℤ → ℂ := fun i => F (e (Fin.cast hLen i))
  have hFord1 : ∀ i n, ‖F_ord i n‖ ≤ 1 := fun i n => hF1 _ n
  have hFord0Supp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F_ord 0 n = 0 :=
    fun n hn => hFSupp _ n hn
  have hCorrOrd : γ * ((Z : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC ((0 : ℝ) * (y : ℝ)) *
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + s + 2), F_ord i (x + (P i).eval y)‖ := by
    have hEqSum :
        ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
          ∏ i, F i (x + (Q i).eval (y : ℤ)) =
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC ((0 : ℝ) * (y : ℝ)) *
          ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
            ∏ i : Fin (r + s + 2), F_ord i (x + (P i).eval y) := by
      rw [sum_Icc_nat_eq_sum_Icc_int (g := fun y =>
        ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i, F i (x + (Q i).eval y))]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [eC_zero_mul, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      let eAll : Fin (r + s + 2) ≃ Fin (k + 1) := (finCongr hLen).trans e
      exact (Fintype.prod_equiv eAll
        (fun i => F_ord i (x + (P i).eval y))
        (fun i => F i (x + (Q i).eval y))
        (fun i => rfl)).symm
    rwa [hEqSum] at hCorr
  rcases hDel Y Z hYDel hZLast 0 F_ord γ (Or.inl rfl) hγ0 hγ1 hFord1 hFord0Supp hCorrOrd with
      hSmallDel | ⟨β', a', hβ'deg, ha'1, ha'Supp, hCorrDel⟩
  · left
    have hSmallY : γ ≤ (Y : ℝ) ^ (-c_Y) :=
      hSmallDel.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1)
        (neg_le_neg (min_le_left _ _)))
    exact small_Z_of_Y_rpow hK hD1 hcYPos ((le_max_right _ _).trans hN) hSmallY
  · let F_tail : Fin (r + 2) → ℤ → ℂ := dropPrefixFun a' F_ord
    let γ_t : ℝ := c_del * γ ^ E_del
    have hγtPos : 0 < γ_t := by dsimp [γ_t]; positivity
    have hγtLe : γ_t ≤ 1 := by
      dsimp [γ_t]
      have hPow : γ ^ E_del ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by linarith)
      nlinarith
    have hFtail1 : ∀ i n, ‖F_tail i n‖ ≤ 1 := fun i n => by
      refine Fin.cases (ha'1 n) (fun u => ?_) i
      dsimp [F_tail, dropPrefixFun]
      rw [dropPrefix_succ_val]
      exact hFord1 _ n
    have hZTail : Y ^ (P_tail (Fin.last (r + 1))).natDegree ≤ Z := by
      dsimp [P_tail]; rw [dropPrefix_last]; exact hZLast
    rcases hReadTail Y Z hYR hZTail β' F_tail γ_t hβ'deg hγtPos hγtLe hFtail1 ha'Supp hCorrDel with
        hSmallTail | ⟨q, ψ, hq1, hqLe, hψ1, hψLip, hψCorr⟩
    · left
      have hYThr : ⌈(c_del⁻¹) ^ (2 / c₀_r)⌉₊ + 1 ≤ Y := (le_max_right _ _).trans hYMin
      have hOut := small_Y_of_scaled_pow hc_delPos (by linarith : 0 < E_del) hc₀rPos hγ0 hYThr
        hSmallTail
      have hSmallY : γ ≤ (Y : ℝ) ^ (-c_Y) :=
        hOut.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1)
          (neg_le_neg (min_le_right _ _)))
      exact small_Z_of_Y_rpow hK hD1 hcYPos ((le_max_right _ _).trans hN) hSmallY
    · right
      have hCγtNeg : C_r * γ_t ^ (-B_r) = C_out * γ ^ (-B_out) := by
        dsimp [C_out, B_out, γ_t]
        rw [Real.mul_rpow hc_delPos.le (by positivity), Real.rpow_neg hc_delPos.le,
          ← Real.rpow_mul hγ0.le]
        have hInv : (c_del ^ B_r)⁻¹ = (c_del⁻¹) ^ B_r := (Real.inv_rpow hc_delPos.le B_r).symm
        rw [hInv]; ring
      have hcγtPos : c_r * γ_t ^ B_r = c_out * γ ^ B_out := by
        dsimp [c_out, B_out, γ_t]
        rw [Real.mul_rpow hc_delPos.le (by positivity), ← Real.rpow_mul hγ0.le]
        ring
      have hFtailTarget : F_tail (Fin.succ (0 : Fin (r + 1))) = F j := by
        funext n
        change dropPrefix s F_ord (Fin.succ (0 : Fin (r + 1))) n = F j n
        rw [dropPrefix_succ_val]
        dsimp [F_ord]
        have hEqT : Fin.cast hLen (⟨0 + s + 1, by omega⟩ : Fin (r + s + 2)) = t := by
          apply Fin.ext; simp [s]; omega
        rw [hEqT, Equiv.apply_symm_apply]
      have hLipOut : PeluseExt.IsStepLipschitz q (C_out * γ ^ (-B_out) / (L_j : ℝ)) ψ := by
        rw [← hCγtNeg]
        simpa only [L_j, hPTailTarget] using hψLip
      have hCorrOut : c_out * γ ^ B_out * (Z : ℝ) ≤
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), F j n * ψ n‖ := by
        rw [← hcγtPos]
        rw [hFtailTarget] at hψCorr
        let A_tail : ℕ := ∑ t ∈ Finset.range ((P_tail (Fin.succ (0 : Fin (r + 1)))).natDegree + 1),
          ((P_tail (Fin.succ (0 : Fin (r + 1)))).coeff t).natAbs
        let L_tail : ℕ := Y ^ (P_tail (Fin.succ (0 : Fin (r + 1)))).natDegree
        have hSumEq := sum_Icc_eq_sum_Icc_env (Z := Z) (R := A_tail * L_tail)
          (g := fun n => F j n * ψ n) (fun n hn => by rw [hFSupp j n hn, zero_mul])
        rw [Int.natCast_mul A_tail L_tail] at hSumEq
        rw [hSumEq]
        exact hψCorr
      exact ⟨q, ψ, hq1, by rwa [← hCγtNeg], hψ1, hLipOut, hCorrOut⟩

/-! ### 8. Wave 1 Endpoint (`PROB-L3` + `PROB-L4`) -/

/-- Wave 1 top-slot slow-Lipschitz contract (`PeluseExt.UnweightedTopSlotLipschitzHyp`) from
`SingleSlotReadoutHyp`. -/
theorem unweightedTopSlotLipschitz_of_readout (hRead : SingleSlotReadoutHyp) :
    PeluseExt.UnweightedTopSlotLipschitzHyp := by
  intro k Q b j K hk hK hbj hQb hInj hEval0 hDist hTop
  obtain ⟨C₁, B, c₁, c₀, hC₁, hB, hc₁, _hc₁Le, hc₀, N₀, hMain⟩ :=
    anySlot_lipschitz_of_readout hRead k Q b j K hk hK hbj hQb hInj hEval0 hDist
  let D : ℕ := PolyDeg Q
  have hD1 : 1 ≤ D := by
    have h1 := natDegree_pos_of_ne_base hQb hInj hEval0 hbj.symm
    exact h1.trans (Finset.le_sup (f := fun i => (Q i).natDegree) (Finset.mem_univ j))
  have hjDegD : (Q j).natDegree = D := by
    dsimp [D]; unfold PolyDeg
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => (Q i).natDegree) (Finset.mem_univ j)
    · refine Finset.sup_le fun i _ => ?_
      by_cases hij : i = j
      · rw [hij]
      · exact (hTop i hij).le
  let scale : ℝ := (2 : ℝ) ^ D * (K : ℝ)
  have hScaleGe1 : 1 ≤ scale := by
    dsimp [scale]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  refine ⟨scale * C₁, B, c₁, c₀, by positivity, by positivity, hc₁, hc₀, max N₀ 1, ?_⟩
  intro N hN Z Y F γ hγ0 hγ1 hF1 hFSupp hCorr
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  rcases hMain N hN0 F γ hγ0 hγ1 hF1 hFSupp hCorr with
      hSmall | ⟨q, ψ, hq1, hqLe, hψ1, hψLip, hψCorr⟩
  · exact Or.inl hSmall
  · right
    have hqLe' : (q : ℝ) ≤ scale * C₁ * γ ^ (-B) := by
      have h1 : C₁ * γ ^ (-B) ≤ scale * C₁ * γ ^ (-B) := by
        have hP : 0 ≤ C₁ * γ ^ (-B) := by positivity
        nlinarith
      exact hqLe.trans h1
    have hLjGe : (Z : ℝ) / scale ≤ ((Y ^ (Q j).natDegree : ℕ) : ℝ) := by
      rw [hjDegD, Nat.cast_pow]
      have hYD := floor_rpow_pow_D_ge hD1 hN1
      have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hEq : (Z : ℝ) / scale = (N : ℝ) / (2 : ℝ) ^ D := by
        dsimp [Z, scale]; push_cast; field_simp [hKPos.ne']
      rw [hEq]
      exact hYD
    have hZPos : (0 : ℝ) < (Z : ℝ) := by
      have hZ1 : 1 ≤ Z := Nat.mul_le_mul hK hN1
      exact_mod_cast (show 0 < Z by omega)
    have hLipLe : C₁ * γ ^ (-B) / ((Y ^ (Q j).natDegree : ℕ) : ℝ) ≤
        scale * C₁ * γ ^ (-B) / (Z : ℝ) := by
      have h1 : C₁ * γ ^ (-B) / ((Y ^ (Q j).natDegree : ℕ) : ℝ) ≤
          C₁ * γ ^ (-B) / ((Z : ℝ) / scale) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLjGe
      have hEq : C₁ * γ ^ (-B) / ((Z : ℝ) / scale) = scale * C₁ * γ ^ (-B) / (Z : ℝ) := by
        field_simp [hZPos.ne', (show scale ≠ 0 by linarith)]
      linarith
    exact ⟨q, ψ, hq1, hqLe', hψ1, PeluseExt.isStepLipschitz_mono hLipLe hψLip, hψCorr⟩

/-- Wave 1 Endgame (`PROB-L3` + `PROB-L4`): proves `Common.PeluseGlobalU2Hyp` from
`SingleSlotReadoutHyp` (ZERO Teräväinen). -/
theorem peluseGlobalU2_of_readout (hRead : SingleSlotReadoutHyp) :
    Common.PeluseGlobalU2Hyp :=
  PeluseExt.peluseGlobalU2_of_unweightedLipschitz (unweightedTopSlotLipschitz_of_readout hRead)

/-! ### 9. Wave 2 Endpoint Core (`PROB-L1` + `PROB-L2`, Zero Cross-Bundle Import) -/

/-- Wave 2 any-slot box-average inverse contract proven cleanly inside `Ogp07CancellationBoth`
(DefEq to `PeluseLocal.UnweightedAnySlotBoxAvgHyp`, wrapped in `PeluseLocalEndgame`). -/
theorem unweightedAnySlotBoxAvg_stmt_of_readout (hRead : SingleSlotReadoutHyp) :
    ∀ (k : ℕ) (Q : Fin (k + 1) → Polynomial ℤ) (b j : Fin (k + 1)) (K : ℕ),
      1 ≤ k → 1 ≤ K → b ≠ j → Q b = 0 → Function.Injective Q → (∀ i, (Q i).eval 0 = 0) →
      (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (Q i₁).natDegree ≠ (Q i₂).natDegree) →
      ∃ C₁ B c₁ c₀ : ℝ, 0 < C₁ ∧ 0 < B ∧ 0 < c₁ ∧ 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let Z : ℕ := K * N
        let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg Q : ℝ))⌋₊
        let L_j : ℕ := Y ^ (Q j).natDegree
        ∀ (F : Fin (k + 1) → ℤ → ℂ) (γ : ℝ),
          0 < γ → γ ≤ 1 →
          (∀ i n, ‖F i n‖ ≤ 1) →
          (∀ i n, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F i n = 0) →
          γ * ((Z : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
              ∏ i, F i (x + (Q i).eval (y : ℤ))‖ →
          γ ≤ (Z : ℝ) ^ (-c₀) ∨
          ∃ q H_j : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
            1 ≤ H_j ∧ c₁ * γ ^ B * (L_j : ℝ) ≤ (H_j : ℝ) ∧
            c₁ * γ ^ B * (Z : ℝ) ≤
              ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_j : ℤ)) (Z : ℤ), ‖boxAvg q H_j (F j) x‖ ^ 2 := by
  intro k Q b j K hk hK hbj hQb hInj hEval0 hDist
  obtain ⟨C₁, B, c₁, c₀, hC₁, hB, hc₁, hc₁Le, hc₀, N₀, hMain⟩ :=
    anySlot_lipschitz_of_readout hRead k Q b j K hk hK hbj hQb hInj hEval0 hDist
  let D : ℕ := PolyDeg Q
  have hD1 : 1 ≤ D := by
    have h1 := natDegree_pos_of_ne_base hQb hInj hEval0 hbj.symm
    exact h1.trans (Finset.le_sup (f := fun i => (Q i).natDegree) (Finset.mem_univ j))
  have hjDeg1 : 1 ≤ (Q j).natDegree := natDegree_pos_of_ne_base hQb hInj hEval0 hbj.symm
  have hjDegLeD : (Q j).natDegree ≤ D :=
    Finset.le_sup (f := fun i => (Q i).natDegree) (Finset.mem_univ j)
  let B' : ℝ := 2 * B
  let c₁' : ℝ := min (c₁ / (4 * C₁)) (c₁ ^ 2 / 8)
  let c_Y : ℝ := 1 / (4 * B)
  let c₀' : ℝ := min c₀ (c_Y / (2 * (D : ℝ)))
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hc₁' : 0 < c₁' := by dsimp [c₁']; positivity
  have hcY : 0 < c_Y := by dsimp [c_Y]; positivity
  have hc₀' : 0 < c₀' := by dsimp [c₀']; positivity
  let Y_thr : ℕ := ⌈(2 * C₁ / c₁) ^ (2 : ℕ)⌉₊ + 2
  let N_thr : ℕ := max (Y_thr ^ D)
    (max 2 (⌈((2 * (K : ℝ) ^ (1 / (D : ℝ))) ^ c_Y) ^ (2 * (D : ℝ) / c_Y)⌉₊ + 1))
  refine ⟨C₁, B', c₁', c₀', by positivity, hB', hc₁', hc₀', max N₀ N_thr, ?_⟩
  intro N hN Z Y L_j F γ hγ0 hγ1 hF1 hFSupp hCorr
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNThr : N_thr ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by
    have := ((le_max_left _ _).trans ((le_max_right _ _).trans hNThr)); omega
  have hZ1 : 1 ≤ Z := Nat.mul_le_mul hK hN1
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hYGeThr : Y_thr ≤ Y := floor_rpow_ge_of_pow_le hD1 ((le_max_left _ _).trans hNThr)
  have hY1 : 1 ≤ Y := by dsimp [Y_thr] at hYGeThr; omega
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hYLeLj : Y ≤ L_j := by
    dsimp [L_j]
    calc
      Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ (Q j).natDegree := Nat.pow_le_pow_right hY1 hjDeg1
  have hLjLeZ : L_j ≤ Z := (floor_rpow_pow_le hN1 hD1 hjDegLeD).trans
    (Nat.le_mul_of_pos_left N (by omega))
  have hLjPos : (0 : ℝ) < (L_j : ℝ) := by
    have : 1 ≤ L_j := hY1.trans hYLeLj
    exact_mod_cast (show 0 < L_j by omega)
  rcases hMain N hN0 F γ hγ0 hγ1 hF1 hFSupp hCorr with
      hSmall | ⟨q, ψ, hq1, hqLe, hψ1, hψLip, hψCorr⟩
  · left
    exact hSmall.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hZ1)
      (neg_le_neg (min_le_left _ _)))
  · have hγPowB : γ ^ B ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by linarith)
    have hγNegBLe : γ ^ (-B) ≤ γ ^ (-B') := by
      refine Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 ?_
      dsimp [B']; linarith
    let t_win : ℝ := (c₁ / (2 * C₁)) * γ ^ B' * (L_j : ℝ)
    by_cases ht1 : t_win < 1
    · left
      have hγB'Lt : γ ^ B' < (2 * C₁ / c₁) / (Y : ℝ) := by
        have hPos : 0 < c₁ / (2 * C₁) := by positivity
        have hProd : (c₁ / (2 * C₁)) * (γ ^ B' * (L_j : ℝ)) < 1 := by
          dsimp [t_win] at ht1; linarith
        have h1 : γ ^ B' * (L_j : ℝ) < 2 * C₁ / c₁ := by
          have h2 := (lt_div_iff₀' hPos).mpr hProd
          have hEq : 1 / (c₁ / (2 * C₁)) = 2 * C₁ / c₁ := by
            field_simp [hc₁.ne', (show C₁ ≠ 0 by linarith)]
          linarith
        have h2 : γ ^ B' < (2 * C₁ / c₁) / (L_j : ℝ) := (lt_div_iff₀ hLjPos).mpr h1
        have hDivLe : (2 * C₁ / c₁) / (L_j : ℝ) ≤ (2 * C₁ / c₁) / (Y : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hYPos (by exact_mod_cast hYLeLj)
        linarith
      have hRatioLe : 2 * C₁ / c₁ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (2 * C₁ / c₁) ^ 2 ≤ (Y : ℝ) := by
          have h2 : (2 * C₁ / c₁) ^ (2 : ℕ) ≤ (⌈(2 * C₁ / c₁) ^ (2 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
          have h3 : (⌈(2 * C₁ / c₁) ^ (2 : ℕ)⌉₊ : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast (show ⌈(2 * C₁ / c₁) ^ (2 : ℕ)⌉₊ ≤ Y by dsimp [Y_thr] at hYGeThr; omega)
          linarith
        have hRoot := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hRoot
        exact hRoot
      have hγB'Le : γ ^ B' ≤ (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc
          γ ^ B' ≤ (2 * C₁ / c₁) / (Y : ℝ) := hγB'Lt.le
          _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ) := div_le_div_of_nonneg_right hRatioLe hYPos.le
          _ = (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
          _ = (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hYPos]; norm_num
      have hγLeY : γ ≤ (Y : ℝ) ^ (-c_Y) := by
        have h1 := Real.rpow_le_rpow (by positivity) hγB'Le (inv_nonneg.mpr hB'.le)
        rw [← Real.rpow_mul hγ0.le, mul_inv_cancel₀ hB'.ne', Real.rpow_one,
          ← Real.rpow_mul hYPos.le] at h1
        have hExp : -(1 / 2 : ℝ) * B'⁻¹ = -c_Y := by
          dsimp [B', c_Y]
          rw [neg_mul, neg_inj, one_div, one_div, ← mul_inv]
          congr 1; ring
        rwa [hExp] at h1
      have hγLeZ := small_Z_of_Y_rpow hK hD1 hcY ((le_max_right _ _).trans hNThr) hγLeY
      exact hγLeZ.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hZ1)
        (neg_le_neg (min_le_right _ _)))
    · right
      have htGe1 : 1 ≤ t_win := not_lt.mp ht1
      let H_j : ℕ := ⌊t_win⌋₊
      have hH1 : 1 ≤ H_j := Nat.le_floor htGe1
      have hHLe : (H_j : ℝ) ≤ t_win := Nat.floor_le (by linarith)
      have hHGe : t_win / 2 ≤ (H_j : ℝ) := by
        have hLt : t_win < (H_j : ℝ) + 1 := Nat.lt_floor_add_one t_win
        have h1R : (1 : ℝ) ≤ (H_j : ℝ) := by exact_mod_cast hH1
        linarith
      have hqLeB' : (q : ℝ) ≤ C₁ * γ ^ (-B') :=
        hqLe.trans (mul_le_mul_of_nonneg_left hγNegBLe (by positivity))
      have hHLower : c₁' * γ ^ B' * (L_j : ℝ) ≤ (H_j : ℝ) := by
        calc
          c₁' * γ ^ B' * (L_j : ℝ) ≤ (c₁ / (4 * C₁)) * γ ^ B' * (L_j : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hLjPos.le
          _ = t_win / 2 := by dsimp [t_win]; ring
          _ ≤ (H_j : ℝ) := hHGe
      have hStep : (H_j : ℝ) * (C₁ * γ ^ (-B) / (L_j : ℝ)) ≤ (c₁ * γ ^ B) / 2 := by
        have hγBB : γ ^ B' * γ ^ (-B) = γ ^ B := by
          rw [← Real.rpow_add hγ0]; dsimp [B']; congr 1; ring
        calc
          (H_j : ℝ) * (C₁ * γ ^ (-B) / (L_j : ℝ))
              ≤ t_win * (C₁ * γ ^ (-B) / (L_j : ℝ)) :=
                mul_le_mul_of_nonneg_right hHLe (by positivity)
          _ = (c₁ / 2) * (γ ^ B' * γ ^ (-B)) := by
                dsimp [t_win]; field_simp [hLjPos.ne', (show C₁ ≠ 0 by linarith)]
          _ = (c₁ * γ ^ B) / 2 := by rw [hγBB]; ring
      have hqHLeZ : (q : ℝ) * (H_j : ℝ) ≤ (Z : ℝ) := by
        have hγBB : γ ^ (-B) * γ ^ B' = γ ^ B := by
          rw [← Real.rpow_add hγ0]; dsimp [B']; congr 1; ring
        have hLjLeZR : (L_j : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hLjLeZ
        calc
          (q : ℝ) * (H_j : ℝ) ≤ (C₁ * γ ^ (-B)) * t_win :=
            mul_le_mul hqLe hHLe (Nat.cast_nonneg H_j) (by positivity)
          _ = (c₁ / 2) * (γ ^ (-B) * γ ^ B') * (L_j : ℝ) := by
            dsimp [t_win]; field_simp [(show C₁ ≠ 0 by linarith)]
          _ = (c₁ / 2) * γ ^ B * (L_j : ℝ) := by rw [hγBB]
          _ ≤ 1 * 1 * (Z : ℝ) := by
            refine mul_le_mul ?_ hLjLeZR hLjPos.le (by norm_num : (0 : ℝ) ≤ 1 * 1)
            exact mul_le_mul (by linarith) hγPowB (by positivity) zero_le_one
          _ = (Z : ℝ) := by ring
      have hBox := boxAvg_l2_of_stepLipschitz_corr hZ1 hH1 (by positivity)
        (hFSupp j) (fun n _ => hF1 j n) hψ1 hψLip hψCorr hStep
      have hEnergy : c₁' * γ ^ B' * (Z : ℝ) ≤
          ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_j : ℤ)) (Z : ℤ), ‖boxAvg q H_j (F j) x‖ ^ 2 := by
        have hSqPow : (γ ^ B) ^ 2 = γ ^ B' := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]; dsimp [B']; congr 1; ring
        have hDenLe : 4 * ((Z : ℝ) + (q : ℝ) * (H_j : ℝ)) ≤ 8 * (Z : ℝ) := by linarith
        calc
          c₁' * γ ^ B' * (Z : ℝ) ≤ (c₁ ^ 2 / 8) * γ ^ B' * (Z : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hZPos.le
          _ = (c₁ * γ ^ B) ^ 2 * (Z : ℝ) ^ 2 / (8 * (Z : ℝ)) := by
            rw [mul_pow, hSqPow]; field_simp [hZPos.ne']
          _ ≤ (c₁ * γ ^ B) ^ 2 * (Z : ℝ) ^ 2 / (4 * ((Z : ℝ) + (q : ℝ) * (H_j : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hDenLe
          _ ≤ ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H_j : ℤ)) (Z : ℤ), ‖boxAvg q H_j (F j) x‖ ^ 2 := hBox
      exact ⟨q, H_j, hq1, hqLeB', hH1, hHLower, hEnergy⟩

end

end Conjectures.Goldbach.Ogp07.Endgame
