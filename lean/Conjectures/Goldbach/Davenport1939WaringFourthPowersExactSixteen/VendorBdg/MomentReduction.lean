import Mathlib
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg.Orthogonality


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/MomentReduction.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
open Finset

namespace GoldbachVMVT

/-- The mean of the even powers of a function on a finite set. -/
noncomputable def finiteMoment {ι : Type*} [Fintype ι] (f : ι → ℝ) (s : ℕ) : ℝ :=
  (∑ i, f i ^ (2 * s)) / (Fintype.card ι : ℝ)

/-- Interpolation of the even moments with respect to the uniform weights. -/
theorem finiteMoment_le_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {s t : ℕ} (hst : s ≤ t) (ht : 0 < t) :
    finiteMoment f s ≤ finiteMoment f t ^ ((s : ℝ) / t) := by
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast ht
  have hst₀ : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let w : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hweights : ∑ _i : ι, w = 1 := by
    simp [w, hc.ne']
  have hj := (Real.concaveOn_rpow (div_nonneg (Nat.cast_nonneg s) ht₀.le)
      ((div_le_one ht₀).2 hst₀)).le_map_sum (t := (univ : Finset ι))
    (w := fun _ => w) (p := fun i => f i ^ (2 * t))
    (fun _ _ => inv_nonneg.mpr hc.le) hweights (fun i _ => pow_nonneg (hf i) _)
  have hpow (i : ι) : (f i ^ (2 * t)) ^ ((s : ℝ) / t) = f i ^ (2 * s) := by
    rw [← Real.rpow_natCast_mul (hf i), ← Real.rpow_natCast (f i) (2 * s)]
    congr 1
    push_cast
    field_simp
  simp_rw [hpow] at hj
  simpa only [smul_eq_mul, ← mul_sum, finiteMoment, w, div_eq_inv_mul] using hj

/-- A pointwise bound controls the moments of greater order. -/
theorem finiteMoment_le_mul {ι : Type*} [Fintype ι] {f : ι → ℝ} {R : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hR : ∀ i, f i ≤ R) {s t : ℕ} (hts : t ≤ s) :
    finiteMoment f s ≤ R ^ (2 * (s - t)) * finiteMoment f t := by
  simp only [finiteMoment, div_eq_mul_inv, ← mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  conv_lhs => rw [← Nat.add_sub_of_le hts, Nat.mul_add, pow_add]
  rw [mul_comm (R ^ (2 * (s - t)))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf i) (hR i) _) (pow_nonneg (hf i) _)

/-- The finite weighted inequality used when refining a congruence class. -/
theorem norm_weighted_sum_pow_le {ι : Type*} (A : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∑ i ∈ A, w i ^ 2 = 1) (s : ℕ) :
    ‖∑ i ∈ A, w i • z i‖ ^ (2 * s) ≤ (A.card : ℝ) ^ s * ∑ i ∈ A, w i ^ 2 * ‖z i‖ ^ (2 * s) := by
  have hsq : ‖∑ i ∈ A, w i • z i‖ ^ 2 ≤ (A.card : ℝ) * ∑ i ∈ A, w i ^ 2 * ‖z i‖ ^ 2 := by
    calc
      ‖∑ i ∈ A, w i • z i‖ ^ 2 ≤ (∑ i ∈ A, ‖w i • z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (A.card : ℝ) * ∑ i ∈ A, ‖w i • z i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hj := (convexOn_pow (𝕜 := ℝ) s).map_sum_le (t := A) (w := fun i => w i ^ 2)
    (p := fun i => ‖z i‖ ^ 2) (fun i _ => sq_nonneg (w i)) hw
    (fun i _ => sq_nonneg ‖z i‖)
  simp only [smul_eq_mul, ← pow_mul] at hj
  calc
    ‖∑ i ∈ A, w i • z i‖ ^ (2 * s) ≤ ((A.card : ℝ) * ∑ i ∈ A, w i ^ 2 * ‖z i‖ ^ 2) ^ s := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- The separation into equal and unequal classes in Wooley's equation (6.6). -/
theorem norm_sum_sq_le_diagonal_add_offDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) : ‖∑ i, f i‖ ^ 2 ≤
      (∑ i, ‖f i‖ ^ 2) + ∑ i, ∑ j ∈ univ.erase i, ‖f i‖ * ‖f j‖ := by
  calc
    ‖∑ i, f i‖ ^ 2 ≤ (∑ i, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = ∑ i, ∑ j, ‖f i‖ * ‖f j‖ := by
      rw [pow_two, sum_mul]
      simp_rw [mul_sum]
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_erase_add _ _ (mem_univ i), pow_two, add_comm]

/-- The sum of the degrees in the system of power sums. -/
def criticalIndex (k : ℕ) : ℕ := k * (k + 1) / 2

theorem criticalIndex_cast (k : ℕ) :
    (criticalIndex k : ℝ) = ((k * (k + 1) : ℕ) : ℝ) / 2 := by
  have hprod : 2 * criticalIndex k = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have hreal : (2 : ℝ) * (criticalIndex k : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hprod
  linarith

theorem criticalIndex_pos {k : ℕ} (hk : 1 ≤ k) : 0 < criticalIndex k := by
  have hreal := criticalIndex_cast k
  have hprod : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
    positivity
  exact_mod_cast (show (0 : ℝ) < criticalIndex k by linarith)

private theorem moment_eq_finiteMoment (k s X Q : ℕ) [NeZero Q] :
    moment k s X Q = finiteMoment (fun a => ‖spectrum k X Q a‖) s := by
  simp [moment, finiteMoment, ZMod.card]

theorem solutionCount_le_rpow {k s t X : ℕ} (hst : s ≤ t) (ht : 0 < t) :
    (solutionCount k s X : ℝ) ≤ (solutionCount k t X : ℝ) ^ ((s : ℝ) / t) := by
  let Q := t * X ^ k + 1
  let _ : NeZero Q := ⟨by omega⟩
  have htQ : t * X ^ k < Q := Nat.lt_succ_self _
  have hsQ : s * X ^ k < Q := (Nat.mul_le_mul_right _ hst).trans_lt htQ
  rw [solutionCount_eq_moment k s X Q hsQ, solutionCount_eq_moment k t X Q htQ,
    moment_eq_finiteMoment, moment_eq_finiteMoment]
  exact finiteMoment_le_rpow (fun _ => norm_nonneg _) hst ht

theorem solutionCount_le_mul {k s t X : ℕ} (hts : t ≤ s) :
    (solutionCount k s X : ℝ) ≤ (X : ℝ) ^ (2 * (s - t)) * solutionCount k t X := by
  let Q := s * X ^ k + 1
  let _ : NeZero Q := ⟨by omega⟩
  have hsQ : s * X ^ k < Q := Nat.lt_succ_self _
  have htQ : t * X ^ k < Q := (Nat.mul_le_mul_right _ hts).trans_lt hsQ
  rw [solutionCount_eq_moment k s X Q hsQ, solutionCount_eq_moment k t X Q htQ,
    moment_eq_finiteMoment, moment_eq_finiteMoment]
  exact finiteMoment_le_mul (fun _ => norm_nonneg _) (norm_spectrum_le k X Q) hts

/-- The critical mean value estimate implies the stated bound at every moment order. -/
theorem solutionCount_bound_of_critical {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ} (hC : 0 < C)
    (hcritical : ∀ X : ℕ, 1 ≤ X →
      (solutionCount k (criticalIndex k) X : ℝ) ≤ C * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε))
    (s : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X → (solutionCount k s X : ℝ) ≤
      C' * (X : ℝ) ^ ε * ((X : ℝ) ^ s +
        (X : ℝ) ^ (2 * (s : ℝ) - (((k * (k + 1) : ℕ) : ℝ) / 2))) := by
  let t := criticalIndex k
  have ht : 0 < t := criticalIndex_pos hk
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← criticalIndex_cast]
  change ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X → (solutionCount k s X : ℝ) ≤
      C' * (X : ℝ) ^ ε * ((X : ℝ) ^ s + (X : ℝ) ^ (2 * (s : ℝ) - t))
  by_cases hst : s ≤ t
  · let θ := (s : ℝ) / t
    have hθ₀ : 0 ≤ θ := div_nonneg (Nat.cast_nonneg s) ht₀.le
    have hθ₁ : θ ≤ 1 := (div_le_one ht₀).2 (by exact_mod_cast hst)
    refine ⟨C ^ θ, by positivity, fun X hX => ?_⟩
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have hx₀ : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hexp : ((t : ℝ) + ε) * θ ≤ s + ε := by
      have hcancel : (t : ℝ) * θ = s := by
        dsimp [θ]
        field_simp
      rw [add_mul, hcancel]
      gcongr
      simpa using mul_le_mul_of_nonneg_left hθ₁ hε.le
    calc
      (solutionCount k s X : ℝ) ≤ (solutionCount k t X : ℝ) ^ θ :=
        solutionCount_le_rpow hst ht
      _ ≤ (C * (X : ℝ) ^ ((t : ℝ) + ε)) ^ θ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hcritical X hX) hθ₀
      _ = C ^ θ * (X : ℝ) ^ (((t : ℝ) + ε) * θ) := by
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg hx₀ _), Real.rpow_mul hx₀]
      _ ≤ C ^ θ * (X : ℝ) ^ ((s : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hexp) (by positivity)
      _ ≤ C ^ θ * (X : ℝ) ^ ε * ((X : ℝ) ^ s + (X : ℝ) ^ (2 * (s : ℝ) - t)) := by
        rw [add_comm (s : ℝ), Real.rpow_add (lt_of_lt_of_le zero_lt_one hx),
          Real.rpow_natCast, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hts : t ≤ s := le_of_lt (lt_of_not_ge hst)
    refine ⟨C, hC, fun X hX => ?_⟩
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    calc
      (solutionCount k s X : ℝ) ≤ (X : ℝ) ^ (2 * (s - t)) * solutionCount k t X :=
        solutionCount_le_mul hts
      _ ≤ (X : ℝ) ^ (2 * (s - t)) * (C * (X : ℝ) ^ ((t : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left (hcritical X hX) (by positivity)
      _ = C * (X : ℝ) ^ ε * (X : ℝ) ^ (2 * (s : ℝ) - t) := by
        rw [← Real.rpow_natCast (X : ℝ) (2 * (s - t))]
        push_cast [Nat.cast_sub hts]
        rw [mul_left_comm, ← Real.rpow_add hx, mul_assoc, ← Real.rpow_add hx]
        congr 2
        ring
      _ ≤ C * (X : ℝ) ^ ε * ((X : ℝ) ^ s + (X : ℝ) ^ (2 * (s : ℝ) - t)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private theorem solutionCount_one_one_le (X : ℕ) : solutionCount 1 1 X ≤ X := by
  classical
  let _ := Classical.propDecidable
  have hdiag (xy : (Fin 1 → Fin X) × (Fin 1 → Fin X))
      (h : ∀ j ∈ Icc 1 1,
        (∑ i : Fin 1, ((xy.1 i).val + 1) ^ j) = ∑ i : Fin 1, ((xy.2 i).val + 1) ^ j) :
      xy.1 0 = xy.2 0 := by
    have hp := h 1 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    apply Fin.ext
    simpa using hp
  calc
    solutionCount 1 1 X ≤ (univ : Finset (Fin X)).card := by
      unfold solutionCount
      apply card_le_card_of_injOn (fun xy => xy.1 0) (fun _ _ => mem_univ _)
      intro xy hxy zw hzw h
      have hleft := hdiag xy (mem_filter.mp hxy).2
      have hright := hdiag zw (mem_filter.mp hzw).2
      apply Prod.ext
      · funext i
        simpa only [Fin.eq_zero i] using h
      · funext i
        rw [Fin.eq_zero i, ← hleft, ← hright]
        exact h
    _ = X := by simp

theorem solutionCount_bound_linear (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → (solutionCount 1 s X : ℝ) ≤
      C * (X : ℝ) ^ ε * ((X : ℝ) ^ s + (X : ℝ) ^ (2 * (s : ℝ) - 1)) := by
  have h := solutionCount_bound_of_critical (k := 1) le_rfl hε (C := 1) zero_lt_one
    (fun X hX => by
      have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
      change (solutionCount 1 1 X : ℝ) ≤ 1 * (X : ℝ) ^ ((1 : ℕ) + ε)
      rw [Nat.cast_one, one_mul]
      have hcount : (solutionCount 1 1 X : ℝ) ≤ X := by
        exact_mod_cast solutionCount_one_one_le X
      exact hcount.trans (by
        calc
          (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith))) s
  norm_num at h
  exact h

end GoldbachVMVT
