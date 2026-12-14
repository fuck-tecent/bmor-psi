import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseTaperDual
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseAutocorr
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseBohr

/-!
# Reverse-Degree Scalar Weyl Elimination, `ZMod M` Frequency Counting & Global `boxAvg` Correlators (`PeluseWeylElim`)

Wave-1 / Wave-2 arithmetic-analytic elimination helpers (Astra `0959Z`, `1008Z`, `1038Z`),
using zero matrix libraries and zero `Main` dependency:
1. `WeylPolyInverseHyp`: exact DefEq contract matching `Peluse.weyl_poly_inverse`.
2. `reverse_deg_weyl_elim`: reverse-degree scalar elimination for strictly increasing positive-degree
   integer polynomials on an arbitrary AP `y = r₀ + a * u` (`1 ≤ u ≤ J`).
3. `weylFreqSet`, `weylFreqSet_symm`, `card_weylFreqSet_le`: symmetric finite frequency set on
   `ZMod M` with cardinality bound independent of `M` when `M ≍ Y^d`.
4. `stepLipschitz_eC_of_distInt`, `boxAvgAdjoint`, and `exists_global_stepLipschitz_of_block_chars`:
   assembling blockwise near-rational characters into a single global `q`-step-Lipschitz correlator.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common (eC)
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Exact Contract for Quantitative Weyl Polynomial Inverse (`Peluse.weyl_poly_inverse`) -/

/-- Quantitative Weyl polynomial exponential-sum inverse contract (`Peluse Lemma 7.1`),
definitionally identical to `Conjectures.Goldbach.Ogp07.Peluse.weyl_poly_inverse`. -/
def WeylPolyInverseHyp : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∃ (C B : ℝ), 1 ≤ C ∧ 1 ≤ B ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 →
      ∀ (a : ℕ → ℝ),
        γ * (N : ℝ) ≤
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            eC (∑ i ∈ Finset.range (m + 1), a i * (n : ℝ) ^ i)‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * γ ^ (-B) ∧
          ∀ i ∈ Finset.Icc 1 m,
            Peluse.distInt ((q : ℝ) * a i) ≤ C * γ ^ (-B) / (N : ℝ) ^ i

/-! ### 2. Shift-Scale Integer Polynomial Coefficients & Reverse-Degree Scalar Elimination -/

/-- Sum of absolute values of coefficients of an integer polynomial `p`. -/
def polyL1Norm (p : Polynomial ℤ) : ℕ :=
  ∑ t ∈ Finset.range (p.natDegree + 1), (p.coeff t).natAbs

lemma polyL1Norm_pos_of_natDegree_pos {p : Polynomial ℤ} (hd : 1 ≤ p.natDegree) :
    1 ≤ polyL1Norm p := by
  have hp0 : p ≠ 0 := by
    intro h0; subst h0; simp at hd
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hMem : p.natDegree ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ≤ (p.coeff p.natDegree).natAbs := by
    rw [Polynomial.coeff_natDegree]
    exact Int.natAbs_pos.mpr hlc
  unfold polyL1Norm
  exact h1.trans (Finset.single_le_sum (f := fun t => (p.coeff t).natAbs) (fun _ _ => Nat.zero_le _) hMem)

/-- Coefficient of `u ^ j` in `p(r₀ + a * u)` as an exact integer. -/
def shiftScaleCoeff (p : Polynomial ℤ) (r₀ : ℤ) (a : ℕ) (j : ℕ) : ℤ :=
  (a : ℤ) ^ j * ∑ t ∈ Finset.Icc j p.natDegree,
    p.coeff t * (Nat.choose t j : ℤ) * r₀ ^ (t - j)

lemma shiftScaleCoeff_eq_zero_of_gt {p : Polynomial ℤ} {r₀ : ℤ} {a j : ℕ}
    (hj : p.natDegree < j) : shiftScaleCoeff p r₀ a j = 0 := by
  unfold shiftScaleCoeff
  have hEmp : Finset.Icc j p.natDegree = ∅ := Finset.Icc_eq_empty_of_lt hj
  rw [hEmp, Finset.sum_empty, mul_zero]

lemma shiftScaleCoeff_diag (p : Polynomial ℤ) (r₀ : ℤ) (a : ℕ) :
    shiftScaleCoeff p r₀ a p.natDegree = (a : ℤ) ^ p.natDegree * p.leadingCoeff := by
  unfold shiftScaleCoeff
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.sub_self, pow_zero,
    Polynomial.coeff_natDegree]
  push_cast
  ring

lemma eval_shift_scale_eq_sum_range {p : Polynomial ℤ} {D : ℕ} (hD : p.natDegree ≤ D)
    (r₀ : ℤ) (a : ℕ) (u : ℤ) :
    ((p.eval (r₀ + (a : ℤ) * u) : ℤ) : ℝ) =
      ∑ j ∈ Finset.range (D + 1), (shiftScaleCoeff p r₀ a j : ℝ) * (u : ℝ) ^ j := by
  have hEval : ((p.eval (r₀ + (a : ℤ) * u) : ℤ) : ℝ) =
      ∑ t ∈ Finset.range (p.natDegree + 1),
        (p.coeff t : ℝ) * ((r₀ : ℝ) + (a : ℝ) * (u : ℝ)) ^ t := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [hEval, Peluse.poly_shift_scale_expand p.natDegree (fun t => (p.coeff t : ℝ)) (r₀ : ℝ) (a : ℝ) (u : ℝ)]
  have hSub : Finset.range (p.natDegree + 1) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (by omega)
  symm
  rw [Finset.sum_subset hSub]
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold shiftScaleCoeff
    push_cast
    rfl
  · intro j _ hjNot
    have hGt : p.natDegree < j := by
      rw [Finset.mem_range] at hjNot; omega
    rw [Finset.Icc_eq_empty_of_lt hGt, Finset.sum_empty, mul_zero, zero_mul]

lemma abs_shiftScaleCoeff_le {p : Polynomial ℤ} {r₀ : ℤ} {a j Y : ℕ}
    (hY : 1 ≤ Y) (hr₀ : |r₀| ≤ (Y : ℤ)) (hj : j ≤ p.natDegree) :
    |(shiftScaleCoeff p r₀ a j : ℝ)| ≤
      (a : ℝ) ^ j * ((polyL1Norm p : ℝ) * (2 : ℝ) ^ p.natDegree) *
        (Y : ℝ) ^ (p.natDegree - j) := by
  unfold shiftScaleCoeff
  push_cast
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg a)]
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hr₀R : |(r₀ : ℝ)| ≤ (Y : ℝ) := by exact_mod_cast hr₀
  have hSum :
      |∑ t ∈ Finset.Icc j p.natDegree,
          (p.coeff t : ℝ) * (Nat.choose t j : ℝ) * (r₀ : ℝ) ^ (t - j)| ≤
        ((polyL1Norm p : ℝ) * (2 : ℝ) ^ p.natDegree) * (Y : ℝ) ^ (p.natDegree - j) := by
    calc
      |∑ t ∈ Finset.Icc j p.natDegree,
          (p.coeff t : ℝ) * (Nat.choose t j : ℝ) * (r₀ : ℝ) ^ (t - j)|
          ≤ ∑ t ∈ Finset.Icc j p.natDegree,
              |(p.coeff t : ℝ) * (Nat.choose t j : ℝ) * (r₀ : ℝ) ^ (t - j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc j p.natDegree,
            ((p.coeff t).natAbs : ℝ) * (2 : ℝ) ^ p.natDegree * (Y : ℝ) ^ (p.natDegree - j) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rcases Finset.mem_Icc.mp ht with ⟨htj, htd⟩
            rw [abs_mul, abs_mul, abs_pow]
            have hChAbs : |(Nat.choose t j : ℝ)| = (Nat.choose t j : ℝ) :=
              abs_of_nonneg (Nat.cast_nonneg _)
            have hCoeff : |(p.coeff t : ℝ)| = ((p.coeff t).natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hCh : (Nat.choose t j : ℝ) ≤ (2 : ℝ) ^ p.natDegree := by
              have h1 : Nat.choose t j ≤ 2 ^ t := Nat.choose_le_two_pow t j
              have h2 : 2 ^ t ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by omega) htd
              exact_mod_cast h1.trans h2
            have hPow : |(r₀ : ℝ)| ^ (t - j) ≤ (Y : ℝ) ^ (p.natDegree - j) :=
              (pow_le_pow_left₀ (abs_nonneg _) hr₀R (t - j)).trans
                (pow_le_pow_right₀ hY1 (by omega))
            rw [hChAbs, hCoeff]
            refine mul_le_mul ?_ hPow (pow_nonneg (abs_nonneg _) _) (by positivity)
            exact mul_le_mul_of_nonneg_left hCh (Nat.cast_nonneg _)
      _ = (∑ t ∈ Finset.Icc j p.natDegree, ((p.coeff t).natAbs : ℝ)) *
            (2 : ℝ) ^ p.natDegree * (Y : ℝ) ^ (p.natDegree - j) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (polyL1Norm p : ℝ) * (2 : ℝ) ^ p.natDegree * (Y : ℝ) ^ (p.natDegree - j) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            unfold polyL1Norm
            push_cast
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => Nat.cast_nonneg _)
            rcases Finset.mem_Icc.mp ht with ⟨_, htd⟩
            exact Finset.mem_range.mpr (by omega)
  calc
    (a : ℝ) ^ j * |∑ t ∈ Finset.Icc j p.natDegree,
        (p.coeff t : ℝ) * (Nat.choose t j : ℝ) * (r₀ : ℝ) ^ (t - j)|
        ≤ (a : ℝ) ^ j * (((polyL1Norm p : ℝ) * (2 : ℝ) ^ p.natDegree) * (Y : ℝ) ^ (p.natDegree - j)) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = (a : ℝ) ^ j * ((polyL1Norm p : ℝ) * (2 : ℝ) ^ p.natDegree) * (Y : ℝ) ^ (p.natDegree - j) := by
          ring

private lemma distInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Peluse.distInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Peluse.distInt (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : Peluse.distInt 0 = 0 := by simpa using Peluse.distInt_int 0
    exact le_of_eq h0
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Peluse.distInt_add_le _ _).trans (by linarith)

private lemma distInt_int_abs_mul (k : ℤ) (x : ℝ) :
    Peluse.distInt ((k.natAbs : ℝ) * x) = Peluse.distInt ((k : ℝ) * x) := by
  rcases Int.natAbs_eq k with hpos | hneg
  · have hEq : (k : ℝ) = (k.natAbs : ℝ) := by
      conv_lhs => rw [hpos]
      simp
    rw [hEq]
  · have hEq : (k : ℝ) = -(k.natAbs : ℝ) := by
      conv_lhs => rw [hneg]
      simp
    rw [hEq, neg_mul, Peluse.distInt_neg]

/-- **Reverse-degree scalar Weyl elimination** (Astra `0959Z` + `1008Z`, zero matrix libraries):
from a single polynomial exponential sum on an AP `y = r₀ + a * u` (`1 ≤ u ≤ J`) for strictly
increasing positive-degree polynomials `P 0, ..., P r`, recovers a common denominator `q`
controlling `distInt (q * β i) ≲ (a Y / J)^D * γ^(-B) / Y^(deg P i)` for every `i`. -/
theorem reverse_deg_weyl_elim (hW : WeylPolyInverseHyp)
    {r : ℕ} (P : Fin (r + 1) → Polynomial ℤ)
    (hDegPos : 1 ≤ (P 0).natDegree)
    (hDegMono : ∀ i j : Fin (r + 1), i < j → (P i).natDegree < (P j).natDegree) :
    ∃ (C_el B_el D_el : ℝ), 1 ≤ C_el ∧ 1 ≤ B_el ∧ 1 ≤ D_el ∧
      ∀ (Y a J : ℕ) (r₀ : ℤ) (β : Fin (r + 1) → ℝ) (γ : ℝ),
        1 ≤ Y → 1 ≤ a → 1 ≤ J → |r₀| ≤ (Y : ℤ) → (a : ℝ) * (J : ℝ) ≤ (Y : ℝ) →
        0 < γ → γ ≤ 1 →
        γ * (J : ℝ) ≤
          ‖∑ u ∈ Finset.Icc (1 : ℤ) (J : ℤ),
            eC (∑ i : Fin (r + 1), β i * (((P i).eval (r₀ + (a : ℤ) * u) : ℤ) : ℝ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧
          (q : ℝ) ≤ C_el * ((a : ℝ) ^ D_el) * γ ^ (-B_el) ∧
          ∀ i : Fin (r + 1),
            Peluse.distInt ((q : ℝ) * β i) ≤
              C_el * (((a : ℝ) * (Y : ℝ)) / (J : ℝ)) ^ D_el * γ ^ (-B_el) /
                (Y : ℝ) ^ ((P i).natDegree) := by
  let D : ℕ := (P (Fin.last r)).natDegree
  have hDegLe : ∀ i : Fin (r + 1), (P i).natDegree ≤ D := by
    intro i
    by_cases hEq : i = Fin.last r
    · subst hEq; exact le_rfl
    · have hLt : i < Fin.last r := lt_of_le_of_ne (Fin.le_last i) hEq
      exact (hDegMono i (Fin.last r) hLt).le
  have hDegGe1 : ∀ i : Fin (r + 1), 1 ≤ (P i).natDegree := by
    intro i
    by_cases h0 : i = 0
    · subst h0; exact hDegPos
    · have hPos : (0 : Fin (r + 1)) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h0)
      exact hDegPos.trans (hDegMono 0 i hPos).le
  have hD1 : 1 ≤ D := hDegGe1 (Fin.last r)
  obtain ⟨C₀, B₀, hC₀1, hB₀1, hWeyl⟩ := hW D hD1
  have hLcPos : ∀ i : Fin (r + 1), 1 ≤ (P i).leadingCoeff.natAbs := fun i => by
    have hPi0 : P i ≠ 0 := by
      intro h0; have := hDegGe1 i; rw [h0, Polynomial.natDegree_zero] at this; omega
    exact Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPi0)
  let M_P : ℝ := 1 + ∑ i : Fin (r + 1),
    (((polyL1Norm (P i) : ℝ) * (2 : ℝ) ^ (P i).natDegree) + ((P i).leadingCoeff.natAbs : ℝ))
  have hMP1 : 1 ≤ M_P := by
    have hNonneg : 0 ≤ ∑ i : Fin (r + 1),
        (((polyL1Norm (P i) : ℝ) * (2 : ℝ) ^ (P i).natDegree) + ((P i).leadingCoeff.natAbs : ℝ)) :=
      Finset.sum_nonneg fun i _ => by positivity
    dsimp [M_P]; linarith
  let L_prod : ℕ := ∏ i : Fin (r + 1), (P i).leadingCoeff.natAbs
  have hLprod1 : 1 ≤ L_prod := Finset.one_le_prod fun i _ => hLcPos i
  let Kstep : ℝ := ((r : ℝ) + 2) * M_P * (L_prod : ℝ) * C₀
  have hKstep1 : 1 ≤ Kstep := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have h2 : (1 : ℝ) ≤ (L_prod : ℝ) := by exact_mod_cast hLprod1
    have h12 : (1 : ℝ) ≤ ((r : ℝ) + 2) * M_P := by nlinarith
    have h34 : (1 : ℝ) ≤ (L_prod : ℝ) * C₀ := by nlinarith
    dsimp [Kstep]
    nlinarith
  let D_nat : ℕ := 2 * (r + 1) * D
  have hDnat1 : 1 ≤ D_nat := by dsimp [D_nat]; nlinarith
  let C_el : ℝ := (Kstep + 1) ^ (r + 2)
  have hCel1 : 1 ≤ C_el := one_le_pow₀ (by linarith)
  refine ⟨C_el, B₀, (D_nat : ℝ), hCel1, hB₀1, by exact_mod_cast hDnat1, ?_⟩
  intro Y a J r₀ β γ hY hA hJ hr₀ haJ hγ0 hγ1 hSum
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hA1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hA
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hYdivJ : (1 : ℝ) ≤ (Y : ℝ) / (J : ℝ) := by
    rw [one_le_div hJPos]
    nlinarith
  let R_rat : ℝ := ((a : ℝ) * (Y : ℝ)) / (J : ℝ)
  have hA_le_R : (a : ℝ) ≤ R_rat := by
    dsimp [R_rat]
    rw [le_div_iff₀ hJPos]
    nlinarith
  have hYJ_le_R : (Y : ℝ) / (J : ℝ) ≤ R_rat := by
    dsimp [R_rat]
    rw [div_le_div_iff_of_pos_right hJPos]
    nlinarith
  have hR1 : (1 : ℝ) ≤ R_rat := hA1.trans hA_le_R
  -- Expand the exponential sum phase into `∑ j ∈ range (D + 1), A j * u ^ j`
  let A : ℕ → ℝ := fun j => ∑ i : Fin (r + 1), β i * (shiftScaleCoeff (P i) r₀ a j : ℝ)
  have hPhaseEq : ∀ u : ℤ,
      ∑ i : Fin (r + 1), β i * (((P i).eval (r₀ + (a : ℤ) * u) : ℤ) : ℝ) =
        ∑ j ∈ Finset.range (D + 1), A j * (u : ℝ) ^ j := by
    intro u
    calc
      ∑ i : Fin (r + 1), β i * (((P i).eval (r₀ + (a : ℤ) * u) : ℤ) : ℝ)
          = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range (D + 1),
              β i * ((shiftScaleCoeff (P i) r₀ a j : ℝ) * (u : ℝ) ^ j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [eval_shift_scale_eq_sum_range (hDegLe i) r₀ a u, Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (D + 1), ∑ i : Fin (r + 1),
            β i * ((shiftScaleCoeff (P i) r₀ a j : ℝ) * (u : ℝ) ^ j) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (D + 1), A j * (u : ℝ) ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [A]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
  have hSum' : γ * (J : ℝ) ≤
      ‖∑ u ∈ Finset.Icc (1 : ℤ) (J : ℤ), eC (∑ j ∈ Finset.range (D + 1), A j * (u : ℝ) ^ j)‖ := by
    have hEqSum :
        ∑ u ∈ Finset.Icc (1 : ℤ) (J : ℤ),
          eC (∑ i : Fin (r + 1), β i * (((P i).eval (r₀ + (a : ℤ) * u) : ℤ) : ℝ)) =
        ∑ u ∈ Finset.Icc (1 : ℤ) (J : ℤ),
          eC (∑ j ∈ Finset.range (D + 1), A j * (u : ℝ) ^ j) :=
      Finset.sum_congr rfl fun u _ => congrArg eC (hPhaseEq u)
    rwa [hEqSum] at hSum
  obtain ⟨q₀, hq₀1, hq₀Le, hDistA⟩ := hWeyl J hJ γ hγ0 hγ1 A hSum'
  -- Explicit truncated diagonal products `diagProd m` for the top `m` indices
  let diagFac : Fin (r + 1) → ℕ := fun i => a ^ (P i).natDegree * (P i).leadingCoeff.natAbs
  have hDiagFacPos : ∀ i : Fin (r + 1), 1 ≤ diagFac i := fun i =>
    Nat.mul_pos (Nat.pow_pos (by omega)) (hLcPos i)
  let topSet : ℕ → Finset (Fin (r + 1)) := fun m =>
    Finset.univ.filter (fun i : Fin (r + 1) => r + 1 - m ≤ i.val)
  let diagProd : ℕ → ℕ := fun m => ∏ i ∈ topSet m, diagFac i
  have hDiagProdPos : ∀ m : ℕ, 1 ≤ diagProd m := fun m =>
    Finset.one_le_prod fun i _ => hDiagFacPos i
  have hDiagProdLe : ∀ m : ℕ, m ≤ r + 1 →
      (diagProd m : ℝ) ≤ (L_prod : ℝ) * (a : ℝ) ^ (m * D) := by
    intro m hm
    have hProdSplit :
        diagProd m = (∏ i ∈ topSet m, a ^ (P i).natDegree) *
          (∏ i ∈ topSet m, (P i).leadingCoeff.natAbs) := by
      unfold diagProd; dsimp [diagFac]; exact Finset.prod_mul_distrib
    have hCardLe : (topSet m).card ≤ m := by
      have hInj : Function.Injective (fun i : Fin (r + 1) => i.val) := Fin.val_injective
      have hSub : (topSet m).image (fun i : Fin (r + 1) => i.val) ⊆ Finset.Ico (r + 1 - m) (r + 1) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hGe := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨hGe, i.isLt⟩
      have h1 : (topSet m).card = ((topSet m).image (fun i : Fin (r + 1) => i.val)).card :=
        (Finset.card_image_of_injective _ hInj).symm
      rw [h1]
      exact (Finset.card_le_card hSub).trans (by rw [Nat.card_Ico]; omega)
    have hPowLeNat : (∏ i ∈ topSet m, a ^ (P i).natDegree) ≤ a ^ (m * D) := by
      have hProdLe : ∀ s : Finset (Fin (r + 1)),
          (∏ i ∈ s, a ^ (P i).natDegree) ≤ ∏ _i ∈ s, a ^ D := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x t hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (hDegLe x)) ih
      calc
        ∏ i ∈ topSet m, a ^ (P i).natDegree
            ≤ ∏ _i ∈ topSet m, a ^ D := hProdLe (topSet m)
        _ = (a ^ D) ^ (topSet m).card := Finset.prod_const _
        _ = a ^ (D * (topSet m).card) := by rw [← pow_mul]
        _ ≤ a ^ (m * D) := Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact Nat.mul_le_mul_right D hCardLe)
    have hPowLe : (∏ i ∈ topSet m, (a : ℝ) ^ (P i).natDegree) ≤ (a : ℝ) ^ (m * D) := by
      exact_mod_cast hPowLeNat
    have hLcLe : (∏ i ∈ topSet m, (P i).leadingCoeff.natAbs) ≤ L_prod := by
      unfold L_prod
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun i _ _ => hLcPos i
    rw [hProdSplit]
    push_cast
    rw [mul_comm (L_prod : ℝ)]
    exact mul_le_mul hPowLe (by exact_mod_cast hLcLe) (by positivity) (by positivity)
  -- Reverse-degree induction on `m ≤ r + 1`
  have hInd : ∀ m : ℕ, m ≤ r + 1 →
      ∀ i ∈ topSet m,
        Peluse.distInt (((q₀ * diagProd m : ℕ) : ℝ) * β i) ≤
          (Kstep + 1) ^ m * R_rat ^ (2 * m * D) * γ ^ (-B₀) / (Y : ℝ) ^ ((P i).natDegree) := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      exfalso
      have hGe := (Finset.mem_filter.mp hi).2
      have := i.isLt
      omega
    | succ m ih =>
      intro hm1 i hi
      have hm : m ≤ r := by omega
      let idx : Fin (r + 1) := ⟨r - m, by omega⟩
      have hIdxNotMem : idx ∉ topSet m := by
        intro hMem
        have hGe := (Finset.mem_filter.mp hMem).2
        dsimp [idx] at hGe; omega
      have hTopSucc : topSet (m + 1) = insert idx (topSet m) := by
        ext t
        simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      have hDiagSucc : diagProd (m + 1) = diagFac idx * diagProd m := by
        unfold diagProd
        rw [hTopSucc, Finset.prod_insert hIdxNotMem]
      have hFacLe : (diagFac idx : ℝ) ≤ (L_prod : ℝ) * R_rat ^ D := by
        have h1 : (P idx).leadingCoeff.natAbs ≤ L_prod := by
          unfold L_prod
          exact Finset.single_le_prod (fun j _ => hLcPos j) (Finset.mem_univ idx)
        have h2 : (a : ℝ) ^ (P idx).natDegree ≤ R_rat ^ D :=
          (pow_le_pow_left₀ (by positivity) hA_le_R _).trans (pow_le_pow_right₀ hR1 (hDegLe idx))
        dsimp [diagFac]; push_cast
        rw [mul_comm (L_prod : ℝ)]
        exact mul_le_mul h2 (by exact_mod_cast h1) (by positivity) (by positivity)
      rw [hTopSucc, Finset.mem_insert] at hi
      rcases hi with rfl | hiOld
      · -- New index `idx`, degree `d = (P idx).natDegree`
        let d : ℕ := (P idx).natDegree
        have hd1 : 1 ≤ d := hDegGe1 idx
        have hdD : d ≤ D := hDegLe idx
        let Qm : ℕ := q₀ * diagProd m
        have hQsucc : q₀ * diagProd (m + 1) = diagFac idx * Qm := by
          rw [hDiagSucc]; dsimp [Qm]; ring
        have hSplitA :
            A d = ((shiftScaleCoeff (P idx) r₀ a d : ℤ) : ℝ) * β idx +
              ∑ j ∈ topSet m, ((shiftScaleCoeff (P j) r₀ a d : ℤ) : ℝ) * β j := by
          dsimp [A]
          have hFilt :
              ∑ j : Fin (r + 1), β j * (shiftScaleCoeff (P j) r₀ a d : ℝ) =
                ∑ j ∈ topSet (m + 1), β j * (shiftScaleCoeff (P j) r₀ a d : ℝ) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjNot => ?_).symm
            have hjLt : j < idx := by
              rw [Fin.lt_def]
              have hNot : ¬ (r + 1 - (m + 1) ≤ j.val) := fun hGe =>
                hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hGe⟩)
              dsimp [idx]; omega
            have hDegLt : (P j).natDegree < d := hDegMono j idx hjLt
            rw [shiftScaleCoeff_eq_zero_of_gt hDegLt, Int.cast_zero, mul_zero]
          rw [hFilt, hTopSucc, Finset.sum_insert hIdxNotMem]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
        have hDiagCoeff : ((shiftScaleCoeff (P idx) r₀ a d : ℤ) : ℝ) =
            (((a : ℤ) ^ d * (P idx).leadingCoeff : ℤ) : ℝ) := by
          dsimp [d]; rw [shiftScaleCoeff_diag]
        have hDiagNatAbs : (((a : ℤ) ^ d * (P idx).leadingCoeff : ℤ).natAbs : ℕ) = diagFac idx := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hKeyEq :
            ((((a : ℤ) ^ d * (P idx).leadingCoeff : ℤ) : ℝ) * ((Qm : ℝ) * β idx)) =
              (diagProd m : ℝ) * ((q₀ : ℝ) * A d) -
                ∑ j ∈ topSet m, (shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j) := by
          rw [hSplitA, ← hDiagCoeff]
          dsimp [Qm]
          push_cast
          rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
          have hSumEq :
              ∑ j ∈ topSet m, (diagProd m : ℝ) * ((q₀ : ℝ) * ((shiftScaleCoeff (P j) r₀ a d : ℝ) * β j)) =
                ∑ j ∈ topSet m, (shiftScaleCoeff (P j) r₀ a d : ℝ) * ((q₀ : ℝ) * (diagProd m : ℝ) * β j) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [hSumEq]
          ring
        have hLHS_dist :
            Peluse.distInt (((q₀ * diagProd (m + 1) : ℕ) : ℝ) * β idx) =
              Peluse.distInt ((((a : ℤ) ^ d * (P idx).leadingCoeff : ℤ) : ℝ) * ((Qm : ℝ) * β idx)) := by
          rw [hQsucc]
          have hCast1 : ((diagFac idx * Qm : ℕ) : ℝ) * β idx =
              ((diagFac idx : ℕ) : ℝ) * ((Qm : ℝ) * β idx) := by push_cast; ring
          rw [hCast1, ← hDiagNatAbs, distInt_int_abs_mul]
        rw [hLHS_dist, hKeyEq]
        have hTri : Peluse.distInt ((diagProd m : ℝ) * ((q₀ : ℝ) * A d) -
              ∑ j ∈ topSet m, (shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j)) ≤
            (diagProd m : ℝ) * Peluse.distInt ((q₀ : ℝ) * A d) +
              ∑ j ∈ topSet m, Peluse.distInt ((shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j)) :=
          (Peluse.distInt_sub_le _ _).trans
            (add_le_add (Peluse.distInt_nat_mul_le (diagProd m) _) (distInt_sum_le _ _))
        -- Bound Term 1: `diagProd m * distInt (q₀ * A d)`
        have hT1 :
            (diagProd m : ℝ) * Peluse.distInt ((q₀ : ℝ) * A d) ≤
              ((L_prod : ℝ) * C₀) * R_rat ^ ((m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by
          have hAd := hDistA d (Finset.mem_Icc.mpr ⟨hd1, hdD⟩)
          have hDP := hDiagProdLe m (by omega)
          have hA_pow : (a : ℝ) ^ (m * D) ≤ R_rat ^ (m * D) :=
            pow_le_pow_left₀ (by positivity) hA_le_R _
          have hYJ_pow : ((Y : ℝ) / (J : ℝ)) ^ d ≤ R_rat ^ D :=
            (pow_le_pow_left₀ (by positivity) hYJ_le_R _).trans (pow_le_pow_right₀ hR1 hdD)
          have hJ_to_Y : C₀ * γ ^ (-B₀) / (J : ℝ) ^ d =
              C₀ * ((Y : ℝ) / (J : ℝ)) ^ d * γ ^ (-B₀) / (Y : ℝ) ^ d := by
            rw [div_pow]
            field_simp [hYPos.ne', hJPos.ne']
          have h1 : (diagProd m : ℝ) * Peluse.distInt ((q₀ : ℝ) * A d) ≤
              ((L_prod : ℝ) * R_rat ^ (m * D)) * (C₀ * R_rat ^ D * γ ^ (-B₀) / (Y : ℝ) ^ d) := by
            refine mul_le_mul (hDP.trans (mul_le_mul_of_nonneg_left hA_pow (by positivity))) ?_
              (Peluse.distInt_nonneg _) (by positivity)
            rw [hJ_to_Y] at hAd
            refine hAd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYJ_pow (by positivity)) (by positivity)
          refine h1.trans_eq ?_
          have hExp : m * D + D = (m + 1) * D := by ring
          rw [← hExp, pow_add]
          ring
        -- Bound Term 2: off-diagonal sum over `j ∈ topSet m`
        have hT2 :
            ∑ j ∈ topSet m, Peluse.distInt ((shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j)) ≤
              (m : ℝ) * M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by
          have hEach : ∀ j ∈ topSet m,
              Peluse.distInt ((shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j)) ≤
                M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by
            intro j hj
            have hIdxLt : idx < j := by
              rw [Fin.lt_def]
              have hGe := (Finset.mem_filter.mp hj).2
              dsimp [idx]; omega
            have hdLeJ : d ≤ (P j).natDegree := (hDegMono idx j hIdxLt).le
            have hC1 := Peluse.distInt_int_mul_le (shiftScaleCoeff (P j) r₀ a d) ((Qm : ℝ) * β j)
            have hC2 := abs_shiftScaleCoeff_le (p := P j) (r₀ := r₀) (a := a) (j := d) hY hr₀ hdLeJ
            have hIHj := ih (by omega) j hj
            have hMPj : (polyL1Norm (P j) : ℝ) * (2 : ℝ) ^ (P j).natDegree ≤ M_P := by
              have hSingle := Finset.single_le_sum (s := Finset.univ)
                (f := fun l : Fin (r + 1) =>
                  ((polyL1Norm (P l) : ℝ) * (2 : ℝ) ^ (P l).natDegree) + ((P l).leadingCoeff.natAbs : ℝ))
                (fun l _ => by positivity) (Finset.mem_univ j)
              dsimp [M_P]
              have hLc0 : (0 : ℝ) ≤ ((P j).leadingCoeff.natAbs : ℝ) := Nat.cast_nonneg _
              linarith
            have hAd_le : (a : ℝ) ^ d ≤ R_rat ^ D :=
              (pow_le_pow_left₀ (by positivity) hA_le_R _).trans (pow_le_pow_right₀ hR1 hdD)
            have hCoeffLe : |(shiftScaleCoeff (P j) r₀ a d : ℝ)| ≤
                M_P * R_rat ^ D * (Y : ℝ) ^ ((P j).natDegree - d) := by
              refine hC2.trans ?_
              calc
                (a : ℝ) ^ d * ((polyL1Norm (P j) : ℝ) * (2 : ℝ) ^ (P j).natDegree) *
                    (Y : ℝ) ^ ((P j).natDegree - d)
                    ≤ R_rat ^ D * M_P * (Y : ℝ) ^ ((P j).natDegree - d) := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      exact mul_le_mul hAd_le hMPj (by positivity) (by positivity)
                _ = M_P * R_rat ^ D * (Y : ℝ) ^ ((P j).natDegree - d) := by ring
            have hCancelY : (Y : ℝ) ^ ((P j).natDegree - d) / (Y : ℝ) ^ ((P j).natDegree) =
                ((Y : ℝ) ^ d)⁻¹ := by
              have hSub : (P j).natDegree = ((P j).natDegree - d) + d := by omega
              conv_lhs => arg 2; rw [hSub, pow_add]
              field_simp [hYPos.ne']
            calc
              Peluse.distInt ((shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j))
                  ≤ |(shiftScaleCoeff (P j) r₀ a d : ℝ)| * Peluse.distInt ((Qm : ℝ) * β j) := hC1
              _ ≤ (M_P * R_rat ^ D * (Y : ℝ) ^ ((P j).natDegree - d)) *
                    ((Kstep + 1) ^ m * R_rat ^ (2 * m * D) * γ ^ (-B₀) / (Y : ℝ) ^ ((P j).natDegree)) :=
                  mul_le_mul hCoeffLe hIHj (Peluse.distInt_nonneg _) (by positivity)
              _ = M_P * (Kstep + 1) ^ m * (R_rat ^ D * R_rat ^ (2 * m * D)) * γ ^ (-B₀) *
                    ((Y : ℝ) ^ ((P j).natDegree - d) / (Y : ℝ) ^ ((P j).natDegree)) := by ring
              _ = M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by
                    rw [hCancelY, ← pow_add, show D + 2 * m * D = (2 * m + 1) * D by ring, div_eq_mul_inv]
          have hCardLe : ((topSet m).card : ℝ) ≤ (m : ℝ) := by
            have hInj : Function.Injective (fun l : Fin (r + 1) => l.val) := Fin.val_injective
            have hSub : (topSet m).image (fun l : Fin (r + 1) => l.val) ⊆
                Finset.Ico (r + 1 - m) (r + 1) := by
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
              exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩
            have h1 : (topSet m).card = ((topSet m).image (fun l : Fin (r + 1) => l.val)).card :=
              (Finset.card_image_of_injective _ hInj).symm
            exact_mod_cast h1.le.trans ((Finset.card_le_card hSub).trans (by rw [Nat.card_Ico]; omega))
          calc
            ∑ j ∈ topSet m, Peluse.distInt ((shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j))
                ≤ ∑ _j ∈ topSet m,
                    (M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d) :=
                  Finset.sum_le_sum hEach
            _ = ((topSet m).card : ℝ) *
                  (M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * (M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d) :=
                  mul_le_mul_of_nonneg_right hCardLe (by positivity)
            _ = (m : ℝ) * M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by
                  ring
        -- Combine `hT1` and `hT2`
        have hPow1 : R_rat ^ ((m + 1) * D) ≤ R_rat ^ (2 * (m + 1) * D) :=
          pow_le_pow_right₀ hR1 (by
            have hE : 2 * (m + 1) * D = (m + 1) * D + (m + 1) * D := by ring
            omega)
        have hPow2 : R_rat ^ ((2 * m + 1) * D) ≤ R_rat ^ (2 * (m + 1) * D) :=
          pow_le_pow_right₀ hR1 (by
            have hE : 2 * (m + 1) * D = (2 * m + 1) * D + D := by ring
            omega)
        have hConstSum :
            (L_prod : ℝ) * C₀ + (m : ℝ) * M_P * (Kstep + 1) ^ m ≤ (Kstep + 1) ^ (m + 1) := by
          have hPow1Le : (1 : ℝ) ≤ (Kstep + 1) ^ m := one_le_pow₀ (by linarith)
          have hr2 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
          have h12 : (1 : ℝ) ≤ ((r : ℝ) + 2) * M_P := one_le_mul_of_one_le_of_one_le hr2 hMP1
          have hLC0 : (0 : ℝ) ≤ (L_prod : ℝ) * C₀ := by positivity
          have hLC_le_K : (L_prod : ℝ) * C₀ ≤ Kstep := by
            have hKeq : Kstep = (((r : ℝ) + 2) * M_P) * ((L_prod : ℝ) * C₀) := by dsimp [Kstep]; ring
            rw [hKeq]; exact le_mul_of_one_le_left hLC0 h12
          have hmMP_le_K : (m : ℝ) * M_P ≤ Kstep := by
            have hmLe : (m : ℝ) ≤ (r : ℝ) + 2 := by exact_mod_cast (show m ≤ r + 2 by omega)
            have hL1 : (1 : ℝ) ≤ (L_prod : ℝ) := by exact_mod_cast hLprod1
            have hLC1 : (1 : ℝ) ≤ (L_prod : ℝ) * C₀ := one_le_mul_of_one_le_of_one_le hL1 hC₀1
            have hKeq : Kstep = (((r : ℝ) + 2) * M_P) * ((L_prod : ℝ) * C₀) := by dsimp [Kstep]; ring
            rw [hKeq]
            have hA : (m : ℝ) * M_P ≤ ((r : ℝ) + 2) * M_P :=
              mul_le_mul_of_nonneg_right hmLe (by linarith)
            exact hA.trans (le_mul_of_one_le_right (by positivity) hLC1)
          rcases Nat.eq_zero_or_pos m with rfl | hmPos
          · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, pow_one]; linarith
          · have hKLePow : Kstep + 1 ≤ (Kstep + 1) ^ m := le_self_pow₀ (by linarith) (by omega)
            have hTerm1 : (L_prod : ℝ) * C₀ ≤ (Kstep + 1) ^ m := by linarith
            have hTerm2 : (m : ℝ) * M_P * (Kstep + 1) ^ m ≤ Kstep * (Kstep + 1) ^ m :=
              mul_le_mul_of_nonneg_right hmMP_le_K (by positivity)
            rw [pow_succ']
            linarith
        calc
          Peluse.distInt (((diagProd m : ℝ) * ((q₀ : ℝ) * A d)) -
              ∑ j ∈ topSet m, (shiftScaleCoeff (P j) r₀ a d : ℝ) * ((Qm : ℝ) * β j))
              ≤ ((L_prod : ℝ) * C₀) * R_rat ^ ((m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d +
                  (m : ℝ) * M_P * (Kstep + 1) ^ m * R_rat ^ ((2 * m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d :=
                hTri.trans (add_le_add hT1 hT2)
          _ ≤ ((L_prod : ℝ) * C₀) * R_rat ^ (2 * (m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d +
                (m : ℝ) * M_P * (Kstep + 1) ^ m * R_rat ^ (2 * (m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by
                exact add_le_add
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hPow1 (by positivity)) (by positivity)) (by positivity))
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hPow2 (by positivity)) (by positivity)) (by positivity))
          _ = ((L_prod : ℝ) * C₀ + (m : ℝ) * M_P * (Kstep + 1) ^ m) *
                R_rat ^ (2 * (m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d := by ring
          _ ≤ (Kstep + 1) ^ (m + 1) * R_rat ^ (2 * (m + 1) * D) * γ ^ (-B₀) / (Y : ℝ) ^ d :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hConstSum (by positivity)) (by positivity)) (by positivity)
      · -- Previous index `i ∈ topSet m`: scale `distInt` by `diagFac idx`
        have hMul : ((q₀ * diagProd (m + 1) : ℕ) : ℝ) * β i =
            (diagFac idx : ℝ) * (((q₀ * diagProd m : ℕ) : ℝ) * β i) := by
          rw [hDiagSucc]; push_cast; ring
        rw [hMul]
        have hStep := (Peluse.distInt_nat_mul_le (diagFac idx) _).trans
          (mul_le_mul hFacLe (ih (by omega) i hiOld) (Peluse.distInt_nonneg _) (by positivity))
        have hL_le_K : (L_prod : ℝ) ≤ Kstep + 1 := by
          have hr2 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
          have h12 : (1 : ℝ) ≤ ((r : ℝ) + 2) * M_P := one_le_mul_of_one_le_of_one_le hr2 hMP1
          have h1 : (1 : ℝ) ≤ ((r : ℝ) + 2) * M_P * C₀ := one_le_mul_of_one_le_of_one_le h12 hC₀1
          have hK_eq : Kstep = ((r : ℝ) + 2) * M_P * C₀ * (L_prod : ℝ) := by dsimp [Kstep]; ring
          have hL_le_Kstep : (L_prod : ℝ) ≤ Kstep := by
            rw [hK_eq]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
          linarith
        have hPowLe : R_rat ^ (D + 2 * m * D) ≤ R_rat ^ (2 * (m + 1) * D) :=
          pow_le_pow_right₀ hR1 (by
            have hE : 2 * (m + 1) * D = D + 2 * m * D + D := by ring
            omega)
        calc
          Peluse.distInt ((diagFac idx : ℝ) * (((q₀ * diagProd m : ℕ) : ℝ) * β i))
              ≤ ((L_prod : ℝ) * R_rat ^ D) *
                  ((Kstep + 1) ^ m * R_rat ^ (2 * m * D) * γ ^ (-B₀) / (Y : ℝ) ^ ((P i).natDegree)) := hStep
          _ = ((L_prod : ℝ) * (Kstep + 1) ^ m) * (R_rat ^ D * R_rat ^ (2 * m * D)) * γ ^ (-B₀) /
                (Y : ℝ) ^ ((P i).natDegree) := by ring
          _ ≤ ((Kstep + 1) * (Kstep + 1) ^ m) * R_rat ^ (2 * (m + 1) * D) * γ ^ (-B₀) /
                (Y : ℝ) ^ ((P i).natDegree) := by
                refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
                rw [← pow_add]
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_right hL_le_K (by positivity)) hPowLe (by positivity) (by positivity)
          _ = (Kstep + 1) ^ (m + 1) * R_rat ^ (2 * (m + 1) * D) * γ ^ (-B₀) /
                (Y : ℝ) ^ ((P i).natDegree) := by rw [pow_succ']
  -- Finish at `m = r + 1`
  let q : ℕ := q₀ * diagProd (r + 1)
  have hq1 : 1 ≤ q := Nat.mul_pos hq₀1 (hDiagProdPos (r + 1))
  have hqLe : (q : ℝ) ≤ C_el * ((a : ℝ) ^ (D_nat : ℝ)) * γ ^ (-B₀) := by
    have hDP := hDiagProdLe (r + 1) le_rfl
    have hPowA : (a : ℝ) ^ ((r + 1) * D) ≤ (a : ℝ) ^ (D_nat : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_right₀ hA1 (by
        have hE : D_nat = (r + 1) * D + (r + 1) * D := by dsimp [D_nat]; ring
        omega)
    have hCL_le : C₀ * (L_prod : ℝ) ≤ C_el := by
      have hr2 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have h2 : (1 : ℝ) ≤ ((r : ℝ) + 2) * M_P := one_le_mul_of_one_le_of_one_le hr2 hMP1
      have hK_eq : Kstep = (((r : ℝ) + 2) * M_P) * (C₀ * (L_prod : ℝ)) := by dsimp [Kstep]; ring
      have h1 : C₀ * (L_prod : ℝ) ≤ Kstep := by
        rw [hK_eq]; exact le_mul_of_one_le_left (by positivity) h2
      have hPowGe : Kstep + 1 ≤ (Kstep + 1) ^ (r + 2) :=
        le_self_pow₀ (by linarith) (by omega)
      have hCelEq : C_el = (Kstep + 1) ^ (r + 2) := rfl
      linarith
    dsimp [q]; push_cast
    calc
      (q₀ : ℝ) * (diagProd (r + 1) : ℝ)
          ≤ (C₀ * γ ^ (-B₀)) * ((L_prod : ℝ) * (a : ℝ) ^ ((r + 1) * D)) :=
            mul_le_mul hq₀Le hDP (by positivity) (by positivity)
      _ = (C₀ * (L_prod : ℝ)) * (a : ℝ) ^ ((r + 1) * D) * γ ^ (-B₀) := by ring
      _ ≤ C_el * (a : ℝ) ^ (D_nat : ℝ) * γ ^ (-B₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCL_le hPowA (by positivity) (by positivity)) (by positivity)
  refine ⟨q, hq1, hqLe, fun i => ?_⟩
  have hiMem : i ∈ topSet (r + 1) := by
    simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self, Nat.zero_le]
  have hFinal := hInd (r + 1) le_rfl i hiMem
  have hPowC : (Kstep + 1) ^ (r + 1) ≤ C_el := by
    dsimp [C_el]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hPowR : R_rat ^ (2 * (r + 1) * D) = R_rat ^ (D_nat : ℝ) := by
    rw [Real.rpow_natCast]
  rw [hPowR] at hFinal
  exact hFinal.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPowC (by positivity)) (by positivity)) (by positivity))

/-! ### 3. Symmetric Weyl Frequency Set on `ZMod M` & Uniform Cardinality Bound -/

/-- Major-arc Weyl frequency set on `ZMod M`:
`{a : ZMod M | ∃ q ∈ [1, Q_max], distInt (q * (c * a.val / M + R_coef)) ≤ δ_max}`. -/
def weylFreqSet (M : ℕ) [NeZero M] (c : ℤ) (R_coef : ℝ) (Q_max : ℕ) (δ_max : ℝ) : Finset (ZMod M) :=
  Finset.univ.filter fun a : ZMod M =>
    ∃ q ∈ Finset.Icc 1 Q_max,
      Peluse.distInt ((q : ℝ) * ((c : ℝ) * ((a.val : ℝ) / (M : ℝ)) + R_coef)) ≤ δ_max

/-- When `R_coef = 0`, `weylFreqSet` is symmetric under negation `a ↦ -a` on `ZMod M`. -/
lemma weylFreqSet_symm (M : ℕ) [NeZero M] (c : ℤ) (Q_max : ℕ) (δ_max : ℝ) :
    ∀ a ∈ weylFreqSet M c 0 Q_max δ_max, -a ∈ weylFreqSet M c 0 Q_max δ_max := by
  intro a ha
  unfold weylFreqSet at ha ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  rcases ha with ⟨q, hq, hDist⟩
  refine ⟨q, hq, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simpa using hDist
  · have hMpos : 0 < M := NeZero.pos M
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hValPos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha0 ((ZMod.val_eq_zero a).mp h0)
    have hValLt : a.val < M := ZMod.val_lt a
    have hNegVal : (-a).val = M - a.val := by
      rw [ZMod.neg_val' a, Nat.mod_eq_of_lt (by omega)]
    have hEq : (q : ℝ) * ((c : ℝ) * (((-a).val : ℝ) / (M : ℝ)) + 0) =
        -((q : ℝ) * ((c : ℝ) * ((a.val : ℝ) / (M : ℝ)) + 0)) + (((q : ℤ) * c : ℤ) : ℝ) := by
      rw [hNegVal, Nat.cast_sub hValLt.le]
      push_cast
      field_simp [hMne]
      ring
    rw [hEq, Peluse.distInt_add_int, Peluse.distInt_neg]
    exact hDist

/-- Cardinality of a finite set of natural numbers whose real diameter is at most `D`. -/
private lemma card_nat_le_of_diam {S : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hDiam : ∀ x ∈ S, ∀ y ∈ S, |(x : ℝ) - (y : ℝ)| ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hEmp : S = ∅
  · subst hEmp; simp; linarith
  · have hNe : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
    let m : ℕ := S.min' hNe
    have hmMem : m ∈ S := Finset.min'_mem S hNe
    have hSub : S ⊆ Finset.Icc m (m + ⌊D⌋₊) := by
      intro x hx
      have hGe : m ≤ x := Finset.min'_le S x hx
      have hDiff : |(x : ℝ) - (m : ℝ)| ≤ D := hDiam x hx m hmMem
      have hNonneg : (0 : ℝ) ≤ (x : ℝ) - (m : ℝ) := by
        have : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hGe
        linarith
      rw [abs_of_nonneg hNonneg] at hDiff
      have hSubLe : x - m ≤ ⌊D⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_sub hGe]
        exact hDiff
      exact Finset.mem_Icc.mpr ⟨hGe, by omega⟩
    have hCard : S.card ≤ ⌊D⌋₊ + 1 :=
      (Finset.card_le_card hSub).trans (by rw [Nat.card_Icc]; omega)
    calc
      (S.card : ℝ) ≤ ((⌊D⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hCard
      _ = (⌊D⌋₊ : ℝ) + 1 := by push_cast; ring
      _ ≤ D + 1 := by linarith [Nat.floor_le hD]

/-- Uniform cardinality bound for `weylFreqSet M c R_coef Q_max δ_max` on `ZMod M`:
independent of `M` whenever `M * δ_max` is bounded (e.g., `M ≍ Y^d` and `δ_max ≍ Y^(-d)`). -/
lemma card_weylFreqSet_le (M : ℕ) [NeZero M] {c : ℤ} (hc : c ≠ 0) (R_coef : ℝ)
    {Q_max : ℕ} (hQ : 1 ≤ Q_max) {δ_max : ℝ} (hδ : 0 ≤ δ_max) :
    ((weylFreqSet M c R_coef Q_max δ_max).card : ℝ) ≤
      16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (c.natAbs : ℝ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMPosR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hcPos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
  let S_of (q : ℕ) : Finset (ZMod M) := Finset.univ.filter fun a : ZMod M =>
    Peluse.distInt ((q : ℝ) * ((c : ℝ) * ((a.val : ℝ) / (M : ℝ)) + R_coef)) ≤ δ_max
  have hSubUnion : weylFreqSet M c R_coef Q_max δ_max ⊆ (Finset.Icc 1 Q_max).biUnion S_of := by
    intro a ha
    unfold weylFreqSet at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨q, hq, hDist⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hDist⟩⟩
  have hUnionCard :
      ((weylFreqSet M c R_coef Q_max δ_max).card : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 Q_max, ((S_of q).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSubUnion).trans Finset.card_biUnion_le
  have hEachQ : ∀ q ∈ Finset.Icc 1 Q_max,
      ((S_of q).card : ℝ) ≤ 16 * ((M : ℝ) * δ_max + (Q_max : ℝ) * (c.natAbs : ℝ)) := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
    let m : ℕ := q * c.natAbs
    have hm1 : 1 ≤ m := Nat.mul_pos hq1 hcPos
    have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hqcAbs : |(q : ℝ) * (c : ℝ)| = (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      have hca : |(c : ℝ)| = (c.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hca]; dsimp [m]; push_cast; rfl
    let phase (a : ZMod M) : ℝ := (q : ℝ) * ((c : ℝ) * ((a.val : ℝ) / (M : ℝ)) + R_coef)
    let lo : ℤ := ⌊(q : ℝ) * R_coef - (m : ℝ) - 1⌋
    let hi : ℤ := ⌈(q : ℝ) * R_coef + (m : ℝ) + 1⌉
    let Kset : Finset ℤ := Finset.Icc lo hi
    have hRoundMem : ∀ a : ZMod M, round (phase a) ∈ Kset := by
      intro a
      have hValLt : (a.val : ℝ) < (M : ℝ) := by exact_mod_cast ZMod.val_lt a
      have hFracLe : (a.val : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMPosR).mpr hValLt.le
      have hTermAbs : |(q : ℝ) * (c : ℝ) * ((a.val : ℝ) / (M : ℝ))| ≤ (m : ℝ) := by
        rw [abs_mul, hqcAbs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hMPosR.le)]
        exact mul_le_of_le_one_right hmPosR.le hFracLe
      have hPhEq : phase a = (q : ℝ) * (c : ℝ) * ((a.val : ℝ) / (M : ℝ)) + (q : ℝ) * R_coef := by
        dsimp [phase]; ring
      have hSubHalf : |phase a - (round (phase a) : ℝ)| ≤ 1 / 2 := abs_sub_round (phase a)
      have hAbsLe := abs_le.mp hTermAbs
      have hRoundLe := abs_le.mp hSubHalf
      have hLoR : (lo : ℝ) ≤ (round (phase a) : ℝ) := by
        have h1 : (lo : ℝ) ≤ (q : ℝ) * R_coef - (m : ℝ) - 1 := Int.floor_le _
        linarith
      have hHiR : (round (phase a) : ℝ) ≤ (hi : ℝ) := by
        have h1 : (q : ℝ) * R_coef + (m : ℝ) + 1 ≤ (hi : ℝ) := Int.le_ceil _
        linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hLoR, by exact_mod_cast hHiR⟩
    have hKCard : (Kset.card : ℝ) ≤ 2 * (m : ℝ) + 5 := by
      have hLoGe : (q : ℝ) * R_coef - (m : ℝ) - 2 < (lo : ℝ) := by
        have := Int.lt_floor_add_one ((q : ℝ) * R_coef - (m : ℝ) - 1)
        dsimp [lo]; linarith
      have hHiLe : (hi : ℝ) < (q : ℝ) * R_coef + (m : ℝ) + 2 := by
        have := Int.ceil_lt_add_one ((q : ℝ) * R_coef + (m : ℝ) + 1)
        dsimp [hi]; linarith
      have hDiff : (hi : ℝ) - (lo : ℝ) < 2 * (m : ℝ) + 4 := by linarith
      have hDiffZ : hi - lo ≤ 2 * (m : ℤ) + 4 := by
        have h1 : ((hi - lo : ℤ) : ℝ) < ((2 * (m : ℤ) + 4 : ℤ) : ℝ) := by push_cast; linarith
        have h2 : hi - lo < 2 * (m : ℤ) + 4 := by exact_mod_cast h1
        omega
      have hCardLe : Kset.card ≤ 2 * m + 5 := by
        dsimp [Kset]; rw [Int.card_Icc]; omega
      exact_mod_cast hCardLe
    -- Partition `S_of q` by `k = round (phase a) ∈ Kset`
    have hFiber : S_of q ⊆ Kset.biUnion (fun k => (S_of q).filter (fun a => round (phase a) = k)) := by
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨round (phase a), hRoundMem a,
        Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    have hFiberCard :
        ((S_of q).card : ℝ) ≤
          ∑ k ∈ Kset, (((S_of q).filter (fun a => round (phase a) = k)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hFiber).trans Finset.card_biUnion_le
    have hEachK : ∀ k ∈ Kset,
        (((S_of q).filter (fun a => round (phase a) = k)).card : ℝ) ≤
          2 * (M : ℝ) * δ_max / (m : ℝ) + 1 := by
      intro k _
      let Fk : Finset (ZMod M) := (S_of q).filter (fun a => round (phase a) = k)
      have hInjVal : Set.InjOn (fun a : ZMod M => a.val) (Fk : Set (ZMod M)) :=
        fun a _ b _ hab => ZMod.val_injective M hab
      have hCardImg : (Fk.image (fun a : ZMod M => a.val)).card = Fk.card :=
        Finset.card_image_of_injOn hInjVal
      rw [← hCardImg]
      refine card_nat_le_of_diam (by positivity) fun x hx y hy => ?_
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haS, haK⟩
      rcases Finset.mem_filter.mp hb with ⟨hbS, hbK⟩
      have haD : |phase a - (k : ℝ)| ≤ δ_max := by
        have := (Finset.mem_filter.mp haS).2
        unfold Peluse.distInt at this; rwa [haK] at this
      have hbD : |phase b - (k : ℝ)| ≤ δ_max := by
        have := (Finset.mem_filter.mp hbS).2
        unfold Peluse.distInt at this; rwa [hbK] at this
      have hSub : |phase a - phase b| ≤ 2 * δ_max := by
        have hEq : phase a - phase b = (phase a - (k : ℝ)) - (phase b - (k : ℝ)) := by ring
        rw [hEq]
        exact (abs_sub _ _).trans (by linarith)
      have hFactor : |phase a - phase b| =
          (m : ℝ) * |(a.val : ℝ) - (b.val : ℝ)| / (M : ℝ) := by
        have hEq : phase a - phase b =
            ((q : ℝ) * (c : ℝ)) * (((a.val : ℝ) - (b.val : ℝ)) / (M : ℝ)) := by
          dsimp [phase]; ring
        rw [hEq, abs_mul, hqcAbs, abs_div, abs_of_pos hMPosR, mul_div_assoc]
      rw [hFactor, div_le_iff₀ hMPosR] at hSub
      rw [le_div_iff₀' hmPosR]
      linarith
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmLeQ : (m : ℝ) ≤ (Q_max : ℝ) * (c.natAbs : ℝ) := by
      dsimp [m]; push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg _)
    have hProd :
        (2 * (m : ℝ) + 5) * (2 * (M : ℝ) * δ_max / (m : ℝ) + 1) ≤
          16 * ((M : ℝ) * δ_max + (m : ℝ)) := by
      have hExpand :
          (2 * (m : ℝ) + 5) * (2 * (M : ℝ) * δ_max / (m : ℝ) + 1) =
            4 * (M : ℝ) * δ_max + 10 * ((M : ℝ) * δ_max / (m : ℝ)) + 2 * (m : ℝ) + 5 := by
        field_simp [hmPosR.ne']; ring
      have hDivLe : (M : ℝ) * δ_max / (m : ℝ) ≤ (M : ℝ) * δ_max :=
        div_le_self (by positivity) hm1R
      linarith [hExpand, hDivLe, show (0 : ℝ) ≤ (M : ℝ) * δ_max by positivity]
    calc
      ((S_of q).card : ℝ)
          ≤ ∑ _k ∈ Kset, (2 * (M : ℝ) * δ_max / (m : ℝ) + 1) :=
            hFiberCard.trans (Finset.sum_le_sum hEachK)
      _ = (Kset.card : ℝ) * (2 * (M : ℝ) * δ_max / (m : ℝ) + 1) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ) + 5) * (2 * (M : ℝ) * δ_max / (m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hKCard (by positivity)
      _ ≤ 16 * ((M : ℝ) * δ_max + (m : ℝ)) := hProd
      _ ≤ 16 * ((M : ℝ) * δ_max + (Q_max : ℝ) * (c.natAbs : ℝ)) := by linarith
  have hCardQ : ((Finset.Icc 1 Q_max).card : ℝ) = (Q_max : ℝ) := by
    have : (Finset.Icc 1 Q_max).card = Q_max := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc
    ((weylFreqSet M c R_coef Q_max δ_max).card : ℝ)
        ≤ ∑ _q ∈ Finset.Icc 1 Q_max, (16 * ((M : ℝ) * δ_max + (Q_max : ℝ) * (c.natAbs : ℝ))) :=
          hUnionCard.trans (Finset.sum_le_sum hEachQ)
    _ = (Q_max : ℝ) * (16 * ((M : ℝ) * δ_max + (Q_max : ℝ) * (c.natAbs : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hCardQ]
    _ = 16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (c.natAbs : ℝ)) := by ring

/-! ### 4. Step-Lipschitz Characters & Global Self-Adjoint `boxAvg` Correlator -/

/-- A linear character `n ↦ eC (α * n)` is `(q, 2π ε)`-step-Lipschitz whenever `distInt (q * α) ≤ ε`. -/
lemma stepLipschitz_eC_of_distInt {q : ℕ} {α ε : ℝ} (hDist : Peluse.distInt ((q : ℝ) * α) ≤ ε) :
    IsStepLipschitz q (2 * Real.pi * ε) (fun n : ℤ => eC (α * (n : ℝ))) := by
  intro n
  have hFac : eC (α * ((n + (q : ℤ) : ℤ) : ℝ)) - eC (α * (n : ℝ)) =
      eC (α * (n : ℝ)) * (eC ((q : ℝ) * α) - 1) := by
    have hAdd : α * ((n + (q : ℤ) : ℤ) : ℝ) = α * (n : ℝ) + (q : ℝ) * α := by push_cast; ring
    rw [hAdd, eC_add]; ring
  rw [hFac, norm_mul, norm_eC, one_mul]
  exact (Peluse.norm_eC_sub_one_le ((q : ℝ) * α)).trans
    (mul_le_mul_of_nonneg_left hDist (by positivity))

/-- Self-adjoint `boxAvg` correlator: `ψ(n) = (1 / H) ∑_{s ∈ [1, H]} star (boxAvg q H G (n - q * s))`. -/
def boxAvgAdjoint (q H : ℕ) (G : ℤ → ℂ) (n : ℤ) : ℂ :=
  (((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H, star (boxAvg q H G (n - (q : ℤ) * (s : ℤ)))

lemma norm_boxAvg_le_one {q H : ℕ} (hH : 1 ≤ H) {G : ℤ → ℂ} (hG : ∀ n, ‖G n‖ ≤ 1) (x : ℤ) :
    ‖boxAvg q H G x‖ ≤ 1 := by
  unfold boxAvg
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hCard : (Finset.Icc 1 H).card = H := by rw [Nat.card_Icc]; omega
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hHPos.le)]
  calc
    (H : ℝ)⁻¹ * ‖∑ s ∈ Finset.Icc 1 H, G (x + (q : ℤ) * (s : ℤ))‖
        ≤ (H : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 H, ‖G (x + (q : ℤ) * (s : ℤ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hHPos.le)
    _ ≤ (H : ℝ)⁻¹ * ∑ _s ∈ Finset.Icc 1 H, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hG _) (inv_nonneg.mpr hHPos.le)
    _ = 1 := by simp only [Finset.sum_const, hCard, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hHPos.ne']

lemma norm_boxAvgAdjoint_le_one {q H : ℕ} (hH : 1 ≤ H) {G : ℤ → ℂ} (hG : ∀ n, ‖G n‖ ≤ 1) (n : ℤ) :
    ‖boxAvgAdjoint q H G n‖ ≤ 1 := by
  unfold boxAvgAdjoint
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hCard : (Finset.Icc 1 H).card = H := by rw [Nat.card_Icc]; omega
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hHPos.le)]
  calc
    (H : ℝ)⁻¹ * ‖∑ s ∈ Finset.Icc 1 H, star (boxAvg q H G (n - (q : ℤ) * (s : ℤ)))‖
        ≤ (H : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 H, ‖star (boxAvg q H G (n - (q : ℤ) * (s : ℤ)))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hHPos.le)
    _ ≤ (H : ℝ)⁻¹ * ∑ _s ∈ Finset.Icc 1 H, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (inv_nonneg.mpr hHPos.le)
          rw [norm_star]; exact norm_boxAvg_le_one hH hG _
    _ = 1 := by simp only [Finset.sum_const, hCard, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hHPos.ne']

lemma isStepLipschitz_boxAvgAdjoint {q H : ℕ} (hH : 1 ≤ H) {G : ℤ → ℂ} (hG : ∀ n, ‖G n‖ ≤ 1) :
    IsStepLipschitz q (2 / (H : ℝ)) (boxAvgAdjoint q H G) := by
  intro n
  unfold boxAvgAdjoint
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let f : ℕ → ℂ := fun s => star (boxAvg q H G (n - (q : ℤ) * (s : ℤ)))
  have hShift :
      ∑ s ∈ Finset.Icc 1 H, star (boxAvg q H G (n + (q : ℤ) - (q : ℤ) * (s : ℤ))) =
        ∑ t ∈ Finset.Icc 0 (H - 1), f t := by
    refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsH⟩
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := (Finset.mem_Icc.mp hs₁).1
      have h2 := (Finset.mem_Icc.mp hs₂).1
      omega
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨_, htH⟩
      exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      have hs1 := (Finset.mem_Icc.mp hs).1
      dsimp [f]
      congr 2
      have hSub : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by exact_mod_cast Int.ofNat_sub hs1
      rw [hSub]; ring
  have hSplit1 :
      ∑ t ∈ Finset.Icc 0 (H - 1), f t = f 0 + ∑ t ∈ Finset.Icc 1 (H - 1), f t := by
    have hEq : Finset.Icc 0 (H - 1) = insert 0 (Finset.Icc 1 (H - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp)]
  have hSplit2 :
      ∑ s ∈ Finset.Icc 1 H, f s = (∑ t ∈ Finset.Icc 1 (H - 1), f t) + f H := by
    have hEq : Finset.Icc 1 H = insert H (Finset.Icc 1 (H - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp; omega), add_comm]
  have hDiff :
      (((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H, star (boxAvg q H G (n + (q : ℤ) - (q : ℤ) * (s : ℤ))) -
        (((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H, star (boxAvg q H G (n - (q : ℤ) * (s : ℤ))) =
      (((H : ℝ)⁻¹ : ℝ) : ℂ) * (f 0 - f H) := by
    rw [hShift]
    change (((H : ℝ)⁻¹ : ℝ) : ℂ) * (∑ t ∈ Finset.Icc 0 (H - 1), f t) -
        (((H : ℝ)⁻¹ : ℝ) : ℂ) * (∑ s ∈ Finset.Icc 1 H, f s) = _
    rw [hSplit1, hSplit2]
    ring
  rw [hDiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hHPos.le)]
  have hf0 : ‖f 0‖ ≤ 1 := by
    change ‖star (boxAvg q H G (n - (q : ℤ) * (0 : ℕ)))‖ ≤ 1
    rw [norm_star]; exact norm_boxAvg_le_one hH hG _
  have hfH : ‖f H‖ ≤ 1 := by
    change ‖star (boxAvg q H G (n - (q : ℤ) * (H : ℤ)))‖ ≤ 1
    rw [norm_star]; exact norm_boxAvg_le_one hH hG _
  have hSubLe : ‖f 0 - f H‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  calc
    (H : ℝ)⁻¹ * ‖f 0 - f H‖ ≤ (H : ℝ)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hSubLe (inv_nonneg.mpr hHPos.le)
    _ = 2 / (H : ℝ) := by rw [div_eq_mul_inv, mul_comm]

/-- Exact self-adjointness identity: `∑_{n ∈ [1, Z]} G(n) * boxAvgAdjoint q H G n = ∑_{x ∈ [1 - qH, Z]} ‖boxAvg q H G x‖²`. -/
lemma sum_mul_boxAvgAdjoint_eq {Z q H : ℕ} {G : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → G n = 0) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), G n * boxAvgAdjoint q H G n =
      ((∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H G x‖ ^ 2 : ℝ) : ℂ) := by
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  let S_A := Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ)
  rw [Complex.ofReal_sum]
  have hRHS :
      ∑ x ∈ S_A, ((‖boxAvg q H G x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ S_A, boxAvg q H G x * star (boxAvg q H G x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hRHS]
  unfold boxAvgAdjoint
  calc
    ∑ n ∈ I_Z, G n * ((((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H, star (boxAvg q H G (n - (q : ℤ) * (s : ℤ))))
        = (((H : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ n ∈ I_Z, ∑ s ∈ Finset.Icc 1 H, G n * star (boxAvg q H G (n - (q : ℤ) * (s : ℤ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]; ring_nf
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
    _ = (((H : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ s ∈ Finset.Icc 1 H, ∑ n ∈ I_Z, G n * star (boxAvg q H G (n - (q : ℤ) * (s : ℤ))) := by
          rw [Finset.sum_comm]
    _ = (((H : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ s ∈ Finset.Icc 1 H, ∑ x ∈ S_A, G (x + (q : ℤ) * (s : ℤ)) * star (boxAvg q H G x) := by
          congr 1
          refine Finset.sum_congr rfl fun s hs => ?_
          rcases Finset.mem_Icc.mp hs with ⟨_, hsH⟩
          have hSub : I_Z.image (fun n => n - (q : ℤ) * (s : ℤ)) ⊆ S_A := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
            rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
            have hqs : (q : ℤ) * (s : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hsH) (Nat.cast_nonneg q)
            have hqs0 : (0 : ℤ) ≤ (q : ℤ) * (s : ℤ) := by positivity
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hImg :
              ∑ n ∈ I_Z, G n * star (boxAvg q H G (n - (q : ℤ) * (s : ℤ))) =
                ∑ x ∈ I_Z.image (fun n => n - (q : ℤ) * (s : ℤ)),
                  G (x + (q : ℤ) * (s : ℤ)) * star (boxAvg q H G x) := by
            rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
            refine Finset.sum_congr rfl fun n _ => by rw [sub_add_cancel]
          rw [hImg]
          refine Finset.sum_subset hSub fun x _ hxNot => ?_
          have hNotIZ : x + (q : ℤ) * (s : ℤ) ∉ I_Z := fun hMem =>
            hxNot (Finset.mem_image.mpr ⟨x + (q : ℤ) * (s : ℤ), hMem, add_sub_cancel_right _ _⟩)
          rw [hSupp _ hNotIZ, zero_mul]
    _ = ∑ x ∈ S_A, boxAvg q H G x * star (boxAvg q H G x) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold boxAvg
          rw [mul_assoc, Finset.sum_mul]

/-- Local shifted-block `boxAvg` energy lower bound: shifting `boxAvg_l2_of_stepLipschitz_corr`
to an arbitrary block `[x₀ + 1, x₀ + L₀]`. -/
lemma boxAvg_l2_block_of_stepLipschitz_corr {x₀ : ℤ} {L₀ q H : ℕ} {L η : ℝ}
    (hL₀ : 1 ≤ L₀) (hH : 1 ≤ H) (hη : 0 < η)
    {G ψ : ℤ → ℂ}
    (hG1 : ∀ n ∈ Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ)), ‖G n‖ ≤ 1)
    (hψ1 : ∀ n : ℤ, ‖ψ n‖ ≤ 1)
    (hLip : IsStepLipschitz q L ψ)
    (hCorr : η * (L₀ : ℝ) ≤ ‖∑ n ∈ Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ)), G n * ψ n‖)
    (hStep : (H : ℝ) * L ≤ η / 2) :
    η ^ 2 * (L₀ : ℝ) ^ 2 / (4 * ((L₀ : ℝ) + (q : ℝ) * (H : ℝ))) ≤
      ∑ x ∈ Finset.Icc (x₀ + 1 - (q : ℤ) * (H : ℤ)) (x₀ + (L₀ : ℤ)),
        ‖boxAvg q H (fun n => if n ∈ Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ)) then G n else 0) x‖ ^ 2 := by
  let F : ℤ → ℂ := fun n =>
    if n ∈ Finset.Icc (1 : ℤ) (L₀ : ℤ) then G (x₀ + n) else 0
  let ψ' : ℤ → ℂ := fun n => ψ (x₀ + n)
  have hFSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (L₀ : ℤ) → F n = 0 := fun n hn => by
    dsimp [F]; simp only [eq_false hn, ↓reduceIte]
  have hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (L₀ : ℤ), ‖F n‖ ≤ 1 := fun n hn => by
    dsimp [F]; simp only [eq_true hn, ↓reduceIte]
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    exact hG1 (x₀ + n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hLip' : IsStepLipschitz q L ψ' := fun n => by
    dsimp [ψ']
    have hArg : x₀ + (n + (q : ℤ)) = (x₀ + n) + (q : ℤ) := by ring
    rw [hArg]; exact hLip (x₀ + n)
  have hSumShift :
      ∑ n ∈ Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ)), G n * ψ n =
        ∑ n ∈ Finset.Icc (1 : ℤ) (L₀ : ℤ), F n * ψ' n := by
    refine Finset.sum_bij (fun m _ => m - x₀) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact ⟨x₀ + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      have hMem : m - x₀ ∈ Finset.Icc (1 : ℤ) (L₀ : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp [F, ψ']; simp only [eq_true hMem, ↓reduceIte, add_sub_cancel]
  have hBase := boxAvg_l2_of_stepLipschitz_corr hL₀ hH hη.le hFSupp hF1 (fun n => hψ1 (x₀ + n))
    hLip' (by rw [← hSumShift]; exact hCorr) hStep
  refine hBase.trans_eq ?_
  refine Finset.sum_bij (fun x _ => x₀ + x) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h; omega
  · intro y hy
    rcases Finset.mem_Icc.mp hy with ⟨h1, h2⟩
    exact ⟨y - x₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro x _
    congr 2
    unfold boxAvg
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [F]
    have hArg : x₀ + (x + (q : ℤ) * (s : ℤ)) = x₀ + x + (q : ℤ) * (s : ℤ) := by ring
    rw [hArg]
    by_cases hm : x + (q : ℤ) * (s : ℤ) ∈ Finset.Icc (1 : ℤ) (L₀ : ℤ)
    · have hm' : x₀ + x + (q : ℤ) * (s : ℤ) ∈ Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ)) := by
        rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [eq_true hm, eq_true hm', ↓reduceIte]
    · have hm' : x₀ + x + (q : ℤ) * (s : ℤ) ∉ Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ)) := fun hMem => by
        rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
        exact hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [eq_false hm, eq_false hm', ↓reduceIte]

/-- Assemble blockwise near-rational character correlations on disjoint `L₀`-blocks
`[m * L₀ + 1, (m + 1) * L₀]` (`m ∈ [0, K - 1]`, `K * L₀ ≤ Z`) into a single global `1`-bounded
`(q, 2 / H)`-step-Lipschitz correlator `ψ = boxAvgAdjoint q H G` on `[1, Z]`. -/
theorem exists_global_stepLipschitz_of_block_chars {Z K L₀ Q_max : ℕ} {η E : ℝ}
    (hK : 1 ≤ K) (hL₀ : 1 ≤ L₀) (hQ : 1 ≤ Q_max) (hKL : K * L₀ ≤ Z)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hE : 1 ≤ E)
    {G : ℤ → ℂ} (hG1 : ∀ n : ℤ, ‖G n‖ ≤ 1)
    (hGSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → G n = 0)
    (hBlocks : ∃ GoodM : Finset ℕ, GoodM ⊆ Finset.range K ∧
      η * (K : ℝ) ≤ (GoodM.card : ℝ) ∧
      ∀ m ∈ GoodM, ∃ (q : ℕ) (α : ℝ), 1 ≤ q ∧ q ≤ Q_max ∧
        Peluse.distInt ((q : ℝ) * α) ≤ E / (L₀ : ℝ) ∧
        η * (L₀ : ℝ) ≤
          ‖∑ n ∈ Finset.Icc ((m : ℤ) * (L₀ : ℤ) + 1) (((m : ℤ) + 1) * (L₀ : ℤ)),
            G n * eC (α * (n : ℝ))‖)
    (hSmallScale : 32 * Real.pi * (Q_max : ℝ) * E ≤ η ^ 2 * (L₀ : ℝ)) :
    ∃ (q H : ℕ) (ψ : ℤ → ℂ),
      1 ≤ q ∧ q ≤ Q_max ∧
      1 ≤ H ∧
      η ^ 2 * (L₀ : ℝ) / (64 * Real.pi * (Q_max : ℝ) * E) ≤ (H : ℝ) ∧
      (∀ n : ℤ, ‖ψ n‖ ≤ 1) ∧
      IsStepLipschitz q (2 / (H : ℝ)) ψ ∧
      η ^ 3 * ((K * L₀ : ℕ) : ℝ) / (256 * (Q_max : ℝ)) ≤
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), G n * ψ n‖ := by
  rcases hBlocks with ⟨GoodM, hGoodSub, hGoodCard, hEachM⟩
  have hL₀Pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (show 0 < L₀ by omega)
  have hQPos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hPiPos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Step 1: Pigeonhole over `q ∈ Finset.Icc 1 Q_max`
  choose qOf αOf hq1Of hqQOf hDistOf hCorrOf using fun (m : ℕ) (hm : m ∈ GoodM) => hEachM m hm
  let fib (q : ℕ) : Finset ℕ := GoodM.filter (fun m => ∃ hm : m ∈ GoodM, qOf m hm = q)
  have hFibSum : ∑ q ∈ Finset.Icc 1 Q_max, ((fib q).card : ℝ) = (GoodM.card : ℝ) := by
    have hMap : ∀ m ∈ GoodM, (if hm : m ∈ GoodM then qOf m hm else 1) ∈ Finset.Icc 1 Q_max := by
      intro m hm
      simp only [eq_true hm, ↓reduceDIte]
      exact Finset.mem_Icc.mpr ⟨hq1Of m hm, hqQOf m hm⟩
    have hFiber := Finset.sum_card_fiberwise_eq_card_filter (s := GoodM) (t := Finset.Icc 1 Q_max)
      (g := fun m => if hm : m ∈ GoodM then qOf m hm else 1)
    have hFiltEq : GoodM.filter (fun m => (if hm : m ∈ GoodM then qOf m hm else 1) ∈ Finset.Icc 1 Q_max) = GoodM :=
      Finset.filter_true_of_mem hMap
    rw [hFiltEq] at hFiber
    have hMatch : ∀ q ∈ Finset.Icc 1 Q_max,
        (GoodM.filter (fun m => (if hm : m ∈ GoodM then qOf m hm else 1) = q)).card = (fib q).card := by
      intro q _
      congr 1; ext m; simp only [fib, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hEq⟩
        simp only [eq_true hm, ↓reduceDIte] at hEq
        exact ⟨hm, hm, hEq⟩
      · rintro ⟨hm, _, hEq⟩
        refine ⟨hm, ?_⟩
        simp only [eq_true hm, ↓reduceDIte]
        exact hEq
    have hNat : ∑ q ∈ Finset.Icc 1 Q_max, (fib q).card = GoodM.card := by
      rw [← hFiber]
      exact Finset.sum_congr rfl fun q hq => (hMatch q hq).symm
    exact_mod_cast hNat
  have hExistQ : ∃ q ∈ Finset.Icc 1 Q_max, η * (K : ℝ) / (Q_max : ℝ) ≤ ((fib q).card : ℝ) := by
    by_contra hAll
    have hLt : ∀ q ∈ Finset.Icc 1 Q_max, ((fib q).card : ℝ) < η * (K : ℝ) / (Q_max : ℝ) := by
      intro q hq
      exact lt_of_not_ge fun hGe => hAll ⟨q, hq, hGe⟩
    have hNe : (Finset.Icc 1 Q_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩⟩
    have hSumLt := Finset.sum_lt_sum_of_nonempty hNe hLt
    have hCardIcc : ((Finset.Icc 1 Q_max).card : ℝ) = (Q_max : ℝ) := by
      have : (Finset.Icc 1 Q_max).card = Q_max := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    simp only [Finset.sum_const, nsmul_eq_mul, hCardIcc] at hSumLt
    have hCancel : (Q_max : ℝ) * (η * (K : ℝ) / (Q_max : ℝ)) = η * (K : ℝ) := by
      field_simp [hQPos.ne']
    rw [hFibSum, hCancel] at hSumLt
    linarith
  rcases hExistQ with ⟨q, hqMem, hFibCard⟩
  rcases Finset.mem_Icc.mp hqMem with ⟨hq1, hqQ⟩
  -- Step 2: Choose window `H = ⌊η^2 * L₀ / (32 π Q_max E)⌋₊`
  let t : ℝ := η ^ 2 * (L₀ : ℝ) / (32 * Real.pi * (Q_max : ℝ) * E)
  have htGe1 : 1 ≤ t := by
    dsimp [t]
    rw [one_le_div (by positivity)]
    exact hSmallScale
  let H : ℕ := ⌊t⌋₊
  have hH1 : 1 ≤ H := Nat.le_floor htGe1
  have hHLe : (H : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hHGe : t / 2 ≤ (H : ℝ) := by
    have hLt : t < (H : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    linarith
  have hHLower : η ^ 2 * (L₀ : ℝ) / (64 * Real.pi * (Q_max : ℝ) * E) ≤ (H : ℝ) := by
    refine le_trans ?_ hHGe
    dsimp [t]; ring_nf; rfl
  have hqHLe : (q : ℝ) * (H : ℝ) ≤ (L₀ : ℝ) / 8 ∧ (q : ℝ) * (H : ℝ) ≤ η ^ 2 * (L₀ : ℝ) / 32 := by
    have hPi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hqLeQ : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hqQ
    have h1 : (q : ℝ) * (H : ℝ) ≤ (Q_max : ℝ) * t :=
      mul_le_mul hqLeQ hHLe (Nat.cast_nonneg H) (by positivity)
    have h2 : (Q_max : ℝ) * t = η ^ 2 * (L₀ : ℝ) / (32 * Real.pi * E) := by
      dsimp [t]; field_simp [hQPos.ne']
    have h3 : η ^ 2 * (L₀ : ℝ) / (32 * Real.pi * E) ≤ η ^ 2 * (L₀ : ℝ) / 32 := by
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
      nlinarith
    have h4 : η ^ 2 * (L₀ : ℝ) / 32 ≤ (L₀ : ℝ) / 8 := by
      have hηsq : η ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact ⟨(h1.trans_eq h2).trans (h3.trans h4), (h1.trans_eq h2).trans h3⟩
  have hqH_nat : q * H ≤ L₀ := by
    have hR : ((q * H : ℕ) : ℝ) ≤ (L₀ : ℝ) := by push_cast; linarith [hqHLe.1]
    exact_mod_cast hR
  -- Step 3: Per-block `boxAvg` energy lower bound and interior-restriction comparison
  have hStepLip : (H : ℝ) * (2 * Real.pi * (E / (L₀ : ℝ))) ≤ η / 2 := by
    have hQ1R : (1 : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hQ
    have h1 : (H : ℝ) * (2 * Real.pi * (E / (L₀ : ℝ))) ≤ t * (2 * Real.pi * (E / (L₀ : ℝ))) :=
      mul_le_mul_of_nonneg_right hHLe (by positivity)
    have h2 : t * (2 * Real.pi * (E / (L₀ : ℝ))) = η ^ 2 / (16 * (Q_max : ℝ)) := by
      dsimp [t]; field_simp [hPiPos.ne', hQPos.ne', (show E ≠ 0 by linarith), hL₀Pos.ne']; ring
    have h3 : η ^ 2 / (16 * (Q_max : ℝ)) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (h1.trans_eq h2).trans h3
  have hBlockEnergy : ∀ m ∈ fib q,
      η ^ 2 * (L₀ : ℝ) / 32 ≤
        ∑ x ∈ Finset.Icc ((m : ℤ) * (L₀ : ℤ) + 1) (((m : ℤ) + 1) * (L₀ : ℤ)),
          ‖boxAvg q H G x‖ ^ 2 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmG, _, hqEq⟩
    let x₀ : ℤ := (m : ℤ) * (L₀ : ℤ)
    let Bm : Finset ℤ := Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ))
    have hBmEq : Bm = Finset.Icc ((m : ℤ) * (L₀ : ℤ) + 1) (((m : ℤ) + 1) * (L₀ : ℤ)) := by
      dsimp [Bm, x₀]; congr 1; ring
    let Gm : ℤ → ℂ := fun n => if n ∈ Bm then G n else 0
    have hLipM : IsStepLipschitz q (2 * Real.pi * (E / (L₀ : ℝ))) (fun n : ℤ => eC (αOf m hmG * (n : ℝ))) := by
      rw [← hqEq]; exact stepLipschitz_eC_of_distInt (hDistOf m hmG)
    have hCorrM : η * (L₀ : ℝ) ≤ ‖∑ n ∈ Bm, G n * eC (αOf m hmG * (n : ℝ))‖ := by
      rw [hBmEq]; exact hCorrOf m hmG
    have hBoxM := boxAvg_l2_block_of_stepLipschitz_corr (x₀ := x₀) (L₀ := L₀) (q := q) (H := H)
      hL₀ hH1 hη0 (fun n _ => hG1 n) (fun n => by rw [norm_eC]) hLipM hCorrM hStepLip
    have hLo1 : η ^ 2 * (L₀ : ℝ) / 8 ≤
        ∑ x ∈ Finset.Icc (x₀ + 1 - (q : ℤ) * (H : ℤ)) (x₀ + (L₀ : ℤ)), ‖boxAvg q H Gm x‖ ^ 2 := by
      have hDen : 4 * ((L₀ : ℝ) + (q : ℝ) * (H : ℝ)) ≤ 8 * (L₀ : ℝ) := by linarith [hqHLe.1]
      calc
        η ^ 2 * (L₀ : ℝ) / 8 = η ^ 2 * (L₀ : ℝ) ^ 2 / (8 * (L₀ : ℝ)) := by
          field_simp [hL₀Pos.ne']
        _ ≤ η ^ 2 * (L₀ : ℝ) ^ 2 / (4 * ((L₀ : ℝ) + (q : ℝ) * (H : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        _ ≤ _ := hBoxM
    -- Split `Icc (x₀ + 1 - qH) (x₀ + L₀)` into interior `I_int = Icc (x₀ + 1) (x₀ + L₀ - qH)`
    -- (where `boxAvg q H Gm x = boxAvg q H G x`!) and boundary of size `≤ 2 * q * H`!
    let I_full : Finset ℤ := Finset.Icc (x₀ + 1 - (q : ℤ) * (H : ℤ)) (x₀ + (L₀ : ℤ))
    let I_int : Finset ℤ := Finset.Icc (x₀ + 1) (x₀ + (L₀ : ℤ) - (q : ℤ) * (H : ℤ))
    have hIntSubFull : I_int ⊆ I_full := fun x hx => by
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hqH0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hIntSubBm : I_int ⊆ Bm := fun x hx => by
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hqH0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    have hAgree : ∀ x ∈ I_int, boxAvg q H Gm x = boxAvg q H G x := by
      intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      unfold boxAvg; congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsH⟩
      have hqsLe : (q : ℤ) * (s : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hsH) (Nat.cast_nonneg q)
      have hqs0 : (0 : ℤ) ≤ (q : ℤ) * (s : ℤ) := by positivity
      have hInBm : x + (q : ℤ) * (s : ℤ) ∈ Bm := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp [Gm]; simp only [eq_true hInBm, ↓reduceIte]
    have hDiffSub : I_full \ I_int ⊆
        Finset.Icc (x₀ + 1 - (q : ℤ) * (H : ℤ)) x₀ ∪
          Finset.Icc (x₀ + (L₀ : ℤ) - (q : ℤ) * (H : ℤ) + 1) (x₀ + (L₀ : ℤ)) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hF, hNotI⟩
      rcases Finset.mem_Icc.mp hF with ⟨h1, h2⟩
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hLeft : x ≤ x₀
      · exact Or.inl ⟨h1, hLeft⟩
      · refine Or.inr ⟨?_, h2⟩
        by_contra hLt
        exact hNotI (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hDiffCard : ((I_full \ I_int).card : ℝ) ≤ 2 * ((q : ℝ) * (H : ℝ)) := by
      have hC1 : (Finset.Icc (x₀ + 1 - (q : ℤ) * (H : ℤ)) x₀).card = q * H := by
        rw [Int.card_Icc]; omega
      have hC2 : (Finset.Icc (x₀ + (L₀ : ℤ) - (q : ℤ) * (H : ℤ) + 1) (x₀ + (L₀ : ℤ))).card = q * H := by
        rw [Int.card_Icc]; omega
      have hNat : (I_full \ I_int).card ≤ 2 * (q * H) :=
        (Finset.card_le_card hDiffSub).trans ((Finset.card_union_le _ _).trans (by omega))
      exact_mod_cast hNat
    have hGm1 : ∀ n : ℤ, ‖Gm n‖ ≤ 1 := fun n => by
      dsimp [Gm]; split_ifs
      · exact hG1 n
      · rw [norm_zero]; exact zero_le_one
    have hBdyLe : ∑ x ∈ I_full \ I_int, ‖boxAvg q H Gm x‖ ^ 2 ≤ η ^ 2 * (L₀ : ℝ) / 16 := by
      calc
        ∑ x ∈ I_full \ I_int, ‖boxAvg q H Gm x‖ ^ 2
            ≤ ∑ _x ∈ I_full \ I_int, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              have h1 := norm_boxAvg_le_one (q := q) hH1 hGm1 x
              nlinarith [norm_nonneg (boxAvg q H Gm x)]
        _ = ((I_full \ I_int).card : ℝ) := by simp
        _ ≤ 2 * ((q : ℝ) * (H : ℝ)) := hDiffCard
        _ ≤ η ^ 2 * (L₀ : ℝ) / 16 := by linarith [hqHLe.2]
    have hSplitSum :
        ∑ x ∈ I_full, ‖boxAvg q H Gm x‖ ^ 2 =
          (∑ x ∈ I_int, ‖boxAvg q H Gm x‖ ^ 2) + ∑ x ∈ I_full \ I_int, ‖boxAvg q H Gm x‖ ^ 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIntSubFull]
    have hIntEq : ∑ x ∈ I_int, ‖boxAvg q H Gm x‖ ^ 2 = ∑ x ∈ I_int, ‖boxAvg q H G x‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hAgree x hx]
    have hIntLeBm : ∑ x ∈ I_int, ‖boxAvg q H G x‖ ^ 2 ≤ ∑ x ∈ Bm, ‖boxAvg q H G x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hIntSubBm fun _ _ _ => sq_nonneg _
    rw [← hBmEq]
    linarith
  -- Step 4: Sum over disjoint blocks `m ∈ fib q` inside `[1, Z] ⊆ [1 - qH, Z]`!
  let blk (m : ℕ) : Finset ℤ := Finset.Icc ((m : ℤ) * (L₀ : ℤ) + 1) (((m : ℤ) + 1) * (L₀ : ℤ))
  have hDisj : Set.PairwiseDisjoint (fib q : Set ℕ) blk := by
    intro m₁ _ m₂ _ hNe
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rcases Finset.mem_Icc.mp hx₁ with ⟨a₁, b₁⟩
    rcases Finset.mem_Icc.mp hx₂ with ⟨a₂, b₂⟩
    have hL₀Z : (0 : ℤ) < (L₀ : ℤ) := by exact_mod_cast (show 0 < L₀ by omega)
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have hStep : ((m₁ : ℤ) + 1) * (L₀ : ℤ) ≤ (m₂ : ℤ) * (L₀ : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hL₀Z.le
      omega
    · have hStep : ((m₂ : ℤ) + 1) * (L₀ : ℤ) ≤ (m₁ : ℤ) * (L₀ : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hL₀Z.le
      omega
  have hBiUnionSub : (fib q).biUnion blk ⊆ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
    have hmK : m < K := Finset.mem_range.mp (hGoodSub (Finset.mem_filter.mp hm).1)
    rcases Finset.mem_Icc.mp hxm with ⟨h1, h2⟩
    have hm1LeK : m + 1 ≤ K := by omega
    have hUpper : (m + 1) * L₀ ≤ Z := (Nat.mul_le_mul_right L₀ hm1LeK).trans hKL
    have hUpperZ : ((m : ℤ) + 1) * (L₀ : ℤ) ≤ (Z : ℤ) := by exact_mod_cast hUpper
    have hqH0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
    have hmL0 : (0 : ℤ) ≤ (m : ℤ) * (L₀ : ℤ) := by positivity
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hGlobalEnergy :
      η ^ 3 * ((K * L₀ : ℕ) : ℝ) / (256 * (Q_max : ℝ)) ≤
        ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H G x‖ ^ 2 := by
    have hSumDisj := Finset.sum_biUnion hDisj (f := fun x => ‖boxAvg q H G x‖ ^ 2)
    have hSumLo :
        (fib q).card * (η ^ 2 * (L₀ : ℝ) / 32) ≤
          ∑ m ∈ fib q, ∑ x ∈ blk m, ‖boxAvg q H G x‖ ^ 2 := by
      have h1 := Finset.sum_le_sum hBlockEnergy
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1
    have hSubLe : ∑ x ∈ (fib q).biUnion blk, ‖boxAvg q H G x‖ ^ 2 ≤
        ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H G x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hBiUnionSub fun _ _ _ => sq_nonneg _
    have hStep1 : (η * (K : ℝ) / (Q_max : ℝ)) * (η ^ 2 * (L₀ : ℝ) / 32) ≤
        ((fib q).card : ℝ) * (η ^ 2 * (L₀ : ℝ) / 32) :=
      mul_le_mul_of_nonneg_right hFibCard (by positivity)
    have hEq1 : (η * (K : ℝ) / (Q_max : ℝ)) * (η ^ 2 * (L₀ : ℝ) / 32) =
        η ^ 3 * ((K * L₀ : ℕ) : ℝ) / (32 * (Q_max : ℝ)) := by
      push_cast; field_simp [hQPos.ne']
    have hLo2 : η ^ 3 * ((K * L₀ : ℕ) : ℝ) / (256 * (Q_max : ℝ)) ≤
        η ^ 3 * ((K * L₀ : ℕ) : ℝ) / (32 * (Q_max : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith [hLo2, hEq1, hStep1, hSumLo, hSumDisj, hSubLe]
  -- Step 5: Return `ψ = boxAvgAdjoint q H G`!
  refine ⟨q, H, boxAvgAdjoint q H G, hq1, hqQ, hH1, hHLower,
    norm_boxAvgAdjoint_le_one hH1 hG1, isStepLipschitz_boxAvgAdjoint hH1 hG1, ?_⟩
  rw [sum_mul_boxAvgAdjoint_eq hGSupp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact hGlobalEnergy

end

end Conjectures.Goldbach.Ogp07.PeluseExt
