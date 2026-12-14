import Conjectures.Erdos.P1017.Part010
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- DustCellBridge
section
noncomputable section
namespace Erdos1017.DustCellBridge
open scoped BigOperators
open Selector
def maskedDual {m : ℕ} (D : Dual m) (S : Finset (Fin m)) : Dual m :=
  removeZeros (fun i => if i ∈ S then 0 else 1) D
def maskedMass {m : ℕ} (S : Finset (Fin m)) (p : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i ∈ S then 0 else p i
def mixedRow {m : ℕ} (D : Dual m) (q : Fin m → ℝ) (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ S then 0 else ∑ j, D.beta i j * q j
def coefficients {m : ℕ} (D : Dual m) (q : Fin m → ℝ) (S : Finset (Fin m)) :
    MultipartiteDust.Coefficients m
  | .inl i => (maskedDual D S).alpha i
  | .inr (.inl (i, j)) => -(maskedDual D S).beta i j
  | .inr (.inr (.inl i)) => -mixedRow D q S i
  | .inr (.inr (.inr false)) => dustLinear D q
  | .inr (.inr (.inr true)) => dustPenalty D q
theorem symmetric_half_sum {m : ℕ} (D : Dual m) (p : Fin m → ℝ) :
    (∑ i, ∑ j, D.beta i j * (p i * p j)) / 2 =
      ∑ i, ∑ j, D.beta i j * (if i < j then 1 else 0) * p i * p j := by
  have h := SelectorLinearProgram.symmetric_pair_sum (fun i j => D.beta i j * (p i * p j))
    (fun i j => by rw [D.beta_symm]; ring) (fun i => by simp [D.beta_diag])
  have htri : (∑ i, ∑ j, if i < j then D.beta i j * (p i * p j) else 0) =
      ∑ ij : SelectorLinearProgram.Pair m, D.beta ij.val.1 ij.val.2 * (p ij.val.1 * p ij.val.2) := by
    rw [← Fintype.sum_prod_type (fun ij : Fin m × Fin m =>
      if ij.1 < ij.2 then D.beta ij.1 ij.2 * (p ij.1 * p ij.2) else 0), ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have hterm (i j : Fin m) : D.beta i j * (if i < j then 1 else 0) * p i * p j =
      if i < j then D.beta i j * (p i * p j) else 0 := by split_ifs <;> ring
  simp_rw [hterm]
  rw [htri]
  linarith
theorem mixedRow_sum {m : ℕ} (D : Dual m) (q p : Fin m → ℝ) (S : Finset (Fin m)) :
    (∑ i, mixedRow D q S i * p i) =
      ∑ i, ∑ j, D.beta i j * (maskedMass S p i * q j) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [mixedRow, maskedMass, hi]
  · simp only [mixedRow, maskedMass, hi, ↓reduceIte, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
theorem maskedDual_objective {m : ℕ} (D : Dual m) (S : Finset (Fin m)) (p : Fin m → ℝ) :
    objective p (maskedDual D S) = objective (maskedMass S p) D := by
  rw [maskedDual, removeZeros_objective]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [maskedMass, hi]
theorem objective_eq_averagedValue {m : ℕ} (D : Dual m) (q p : Fin m → ℝ)
    (S : Finset (Fin m)) (s : ℝ) :
    MultipartiteDust.objective p s (coefficients D q S) =
      averagedValue D (maskedMass S p) q s := by
  rw [averagedValue, ← maskedDual_objective, ← mixedRow_sum]
  unfold MultipartiteDust.objective MultipartiteDust.head MultipartiteDust.pair
    MultipartiteDust.incident MultipartiteDust.linear MultipartiteDust.penalty coefficients objective
  rw [symmetric_half_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [← Finset.sum_mul]
  ring
theorem charge_eq_objective {m : ℕ} (C : MultipartiteDust.Coefficients m)
    (X : Selection m) (k : ℕ) :
    MultipartiteDust.charge C X k =
      MultipartiteDust.objective (fun i => bit (X i)) (k : ℝ) C +
        MultipartiteDust.penalty C * (k : ℝ) / 2 := by
  unfold MultipartiteDust.charge MultipartiteDust.objective
  rw [← Finset.sum_mul]
  ring
theorem mixedRow_bounds {m : ℕ} (D : Dual m) (q : Fin m → ℝ) (S : Finset (Fin m))
    (hbeta : ∀ i j, -1 ≤ D.beta i j ∧ D.beta i j ≤ 0)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) (i : Fin m) :
    -1 ≤ mixedRow D q S i ∧ mixedRow D q S i ≤ 0 := by
  unfold mixedRow
  split_ifs
  · norm_num
  · constructor
    · calc
        -1 = ∑ j, (-1 : ℝ) * q j := by rw [← Finset.mul_sum, hq]; ring
        _ ≤ _ := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_right (hbeta i j).1 (hq₀ j))
    · exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hbeta i j).2 (hq₀ j))
theorem coefficients_in_box {m : ℕ} (D : Dual m) (q : Fin m → ℝ) (S : Finset (Fin m))
    (halpha : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hbeta : ∀ i j, -1 ≤ D.beta i j ∧ D.beta i j ≤ 0)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) :
    coefficients D q S ∈ Set.Icc 0 1 := by
  have ha (i : Fin m) : 0 ≤ (maskedDual D S).alpha i ∧ (maskedDual D S).alpha i ≤ 1 := by
    by_cases hi : i ∈ S <;> simp [maskedDual, removeZeros, hi, halpha]
  have hb (i j : Fin m) : -1 ≤ (maskedDual D S).beta i j ∧ (maskedDual D S).beta i j ≤ 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [maskedDual, removeZeros, hi, hj, hbeta]
  have hdust := dust_coefficients_bounded D q halpha hbeta hq₀ hq
  have hboth (c : MultipartiteDust.Coordinate m) :
      0 ≤ coefficients D q S c ∧ coefficients D q S c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b))
    · exact ha i
    · change 0 ≤ -(maskedDual D S).beta i j ∧ -(maskedDual D S).beta i j ≤ 1
      constructor <;> linarith [hb i j]
    · change 0 ≤ -mixedRow D q S i ∧ -mixedRow D q S i ≤ 1
      constructor <;> linarith [mixedRow_bounds D q S hbeta hq₀ hq i]
    · cases b
      · exact hdust.1
      · exact hdust.2
  exact ⟨fun c => (hboth c).1, fun c => (hboth c).2⟩
theorem coefficients_feasible {m : ℕ} (D : Dual m) (q : Fin m → ℝ) (S : Finset (Fin m))
    (hD : DualFeasible D) (halpha : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hbeta : ∀ i j, -1 ≤ D.beta i j ∧ D.beta i j ≤ 0)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) (hsupport : ∀ i, i ∉ S → q i = 0) :
    coefficients D q S ∈ MultipartiteDust.feasible m := by
  refine ⟨coefficients_in_box D q S halpha hbeta hq₀ hq, ?_⟩
  intro X k
  let b : Fin m → ℕ := fun i => if i ∈ S then 0 else if X i then 1 else 0
  have hb (i : Fin m) : (b i : ℝ) = maskedMass S (fun i => bit (X i)) i := by
    by_cases hi : i ∈ S <;> cases X i <;> simp [b, maskedMass, bit, hi]
  have hself : (∑ i, D.alpha i * (b i : ℝ) * ((b i : ℝ) - 1) / 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S <;> cases hX : X i <;> simp [b, hi, hX]
  have hzero : (∑ i, D.alpha i * (b i : ℝ) * q i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · simp [b, hi]
    · simp [hsupport i hi]
  have havg := averaged_count_le_one D hD (fun i => (halpha i).1)
    (fun i j => (hbeta i j).2) q hq₀ hq b k
  unfold repeatedCharge at havg
  rw [hself, hzero] at havg
  simp only [sub_zero, mul_zero, hb] at havg
  rw [charge_eq_objective, objective_eq_averagedValue]
  change averagedValue D (maskedMass S (fun i => bit (X i))) q (k : ℝ) +
    dustPenalty D q * (k : ℝ) / 2 ≤ 1
  unfold averagedValue
  nlinarith [havg]
theorem selector_value_le_dust_add_error {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ) (hpzero : ∀ i ∈ S, p i = 0)
    (hp : ∀ i, 0 ≤ p i + s * uniformCellWeights S i ∧
      p i + s * uniformCellWeights S i ≤ 1) :
    Selector.value (fun i => p i + s * uniformCellWeights S i) ≤
      MultipartiteDust.value p s + s ^ 2 / (2 * (S.card : ℝ)) := by
  obtain ⟨D, hD, halpha, hbeta⟩ := exists_bounded_optimal
    (fun i => p i + s * uniformCellWeights S i) hp
  have hb : ∀ i j, -1 ≤ D.beta i j ∧ D.beta i j ≤ 0 := by
    intro i j
    refine ⟨?_, (hbeta i j).2⟩
    have hmin : min (D.alpha i) (D.alpha j) ≤ 1 := (min_le_left _ _).trans (halpha i).2
    linarith [(hbeta i j).1]
  have hq := uniformCellWeights_total S hS
  have hfeas := coefficients_feasible D (uniformCellWeights S) S hD.1 halpha hb
    (uniformCellWeights_nonneg S) hq (fun i hi => by simp [uniformCellWeights, hi])
  have hbound : MultipartiteDust.objective p s (coefficients D (uniformCellWeights S) S) ≤
      MultipartiteDust.value p s := by
    apply le_csSup
    · exact (MultipartiteDust.feasible_isCompact m).image
        (MultipartiteDust.objective_continuous p s) |>.bddAbove
    · exact ⟨_, hfeas, rfl⟩
  have hmask : maskedMass S p = p := by
    funext i
    by_cases hi : i ∈ S <;> simp [maskedMass, hi, hpzero]
  rw [objective_eq_averagedValue, hmask] at hbound
  have hloss := (uniform_cells_averaging D hD.1 halpha (fun i j => (hbeta i j).2) S hS p s).2.2
  rw [optimal_objective_eq_value _ hp D hD] at hloss
  linarith
end Erdos1017.DustCellBridge
end
end
-- DustCellRestriction
section
noncomputable section
namespace Erdos1017.DustCellRestriction
open scoped BigOperators
open Selector DustCellBridge
def headDual {m : ℕ} (C : MultipartiteDust.Coefficients m) : Dual m where
  alpha := MultipartiteDust.head C
  beta i j := -(if i < j then MultipartiteDust.pair C i j else
    if j < i then MultipartiteDust.pair C j i else 0)
  beta_symm i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · rfl
    · simp [h, not_lt_of_gt h]
  beta_diag i := by simp
theorem headDual_objective {m : ℕ} (C : MultipartiteDust.Coefficients m) (p : Fin m → ℝ) :
    objective p (headDual C) = MultipartiteDust.objective p 0 C := by
  unfold objective
  rw [symmetric_half_sum]
  have hterm (i j : Fin m) : (headDual C).beta i j * (if i < j then 1 else 0) * p i * p j =
      -(MultipartiteDust.pair C i j * (if i < j then 1 else 0) * p i * p j) := by
    by_cases h : i < j <;> simp [headDual, h]
  simp_rw [hterm]
  simp [headDual, MultipartiteDust.objective, Finset.sum_neg_distrib, sub_eq_add_neg]
def cell {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ S then 1 else 0
def incidence {m : ℕ} (C : MultipartiteDust.Coefficients m) (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ S then 0 else MultipartiteDust.incident C i
def restrictedDual {m : ℕ} (C : MultipartiteDust.Coefficients m) (S : Finset (Fin m)) : Dual m where
  alpha i := (maskedDual (headDual C) S).alpha i + MultipartiteDust.linear C * cell S i
  beta i j := (maskedDual (headDual C) S).beta i j - incidence C S i * cell S j -
    cell S i * incidence C S j - MultipartiteDust.penalty C * cell S i * cell S j +
    if i = j then MultipartiteDust.penalty C * cell S i else 0
  beta_symm i j := by
    rw [(maskedDual (headDual C) S).beta_symm]
    by_cases h : i = j
    · subst j
      rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
      ring
  beta_diag i := by
    rw [(maskedDual (headDual C) S).beta_diag]
    by_cases h : i ∈ S <;> simp [incidence, cell, h]
def cellMass {m : ℕ} (S : Finset (Fin m)) (p : Fin m → ℝ) : ℝ := ∑ i, cell S i * p i
theorem restrictedDual_objective {m : ℕ} (C : MultipartiteDust.Coefficients m)
    (S : Finset (Fin m)) (p : Fin m → ℝ) :
    objective p (restrictedDual C S) =
      MultipartiteDust.objective (maskedMass S p) (cellMass S p) C +
        MultipartiteDust.penalty C * (∑ i, cell S i * p i ^ 2) / 2 := by
  have hrow : (∑ i, ∑ j, incidence C S i * cell S j * (p i * p j)) =
      (∑ i, incidence C S i * p i) * cellMass S p := by
    unfold cellMass
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hcol : (∑ i, ∑ j, cell S i * incidence C S j * (p i * p j)) =
      (∑ i, incidence C S i * p i) * cellMass S p := by
    rw [Finset.sum_comm]
    unfold cellMass
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hquad : (∑ i, ∑ j, MultipartiteDust.penalty C * cell S i * cell S j * (p i * p j)) =
      MultipartiteDust.penalty C * (cellMass S p) ^ 2 := by
    unfold cellMass
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hdiag : (∑ i, ∑ j, (if i = j then MultipartiteDust.penalty C * cell S i else 0) * (p i * p j)) =
      MultipartiteDust.penalty C * ∑ i, cell S i * p i ^ 2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hlinear : (∑ i, MultipartiteDust.linear C * cell S i * p i) =
      MultipartiteDust.linear C * cellMass S p := by
    unfold cellMass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hincidence : (∑ i, incidence C S i * p i) =
      ∑ i, MultipartiteDust.incident C i * maskedMass S p i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [incidence, maskedMass, h]
  have hhead := maskedDual_objective (headDual C) S p
  rw [headDual_objective] at hhead
  unfold objective at hhead
  unfold objective restrictedDual
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrow, hcol, hquad, hdiag, hlinear, hincidence]
  unfold MultipartiteDust.objective at *
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
    Finset.sum_const_zero] at hhead
  rw [← Finset.sum_mul]
  linarith
theorem restrictedDual_feasible {m : ℕ} (C : MultipartiteDust.Coefficients m)
    (hC : C ∈ MultipartiteDust.feasible m) (S : Finset (Fin m)) :
    DualFeasible (restrictedDual C S) := by
  intro X
  let Y : Selection m := fun i => if i ∈ S then false else X i
  let k : ℕ := ∑ i, if i ∈ S then if X i then 1 else 0 else 0
  have hY : (fun i => bit (Y i)) = maskedMass S (fun i => bit (X i)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Y, maskedMass, bit, hi]
  have hk : (k : ℝ) = cellMass S (fun i => bit (X i)) := by
    unfold k cellMass
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> cases hX : X i <;> simp [cell, bit, hi]
  have hdiag : (∑ i, cell S i * bit (X i) ^ 2) = cellMass S (fun i => bit (X i)) := by
    apply Finset.sum_congr rfl
    intro i _
    cases hX : X i <;> simp [bit, hX]
  have heq : quadratic (restrictedDual C S) X = MultipartiteDust.charge C Y k := by
    rw [quadratic, restrictedDual_objective, charge_eq_objective, hY, hk, hdiag]
  rw [heq]
  exact hC.2 Y k
theorem uniform_cell_moments {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ) (hpzero : ∀ i ∈ S, p i = 0) :
    maskedMass S (fun i => p i + s * uniformCellWeights S i) = p ∧
    cellMass S (fun i => p i + s * uniformCellWeights S i) = s ∧
    (∑ i, cell S i * (p i + s * uniformCellWeights S i) ^ 2) = s ^ 2 / (S.card : ℝ) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  refine ⟨?_, ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ S <;> simp [maskedMass, uniformCellWeights, hi, hpzero]
  · unfold cellMass
    have ht (i : Fin m) : cell S i * (p i + s * uniformCellWeights S i) =
        s * uniformCellWeights S i := by
      by_cases hi : i ∈ S <;> simp [cell, uniformCellWeights, hi, hpzero]
    simp_rw [ht]
    rw [← Finset.mul_sum, uniformCellWeights_total S hS, mul_one]
  · have ht (i : Fin m) : cell S i * (p i + s * uniformCellWeights S i) ^ 2 =
        if i ∈ S then s ^ 2 / (S.card : ℝ) ^ 2 else 0 := by
      by_cases hi : i ∈ S
      · simp [cell, uniformCellWeights, hi, hpzero, mul_pow, div_eq_mul_inv]
      · simp [cell, hi]
    simp_rw [ht]
    simp only [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
    field_simp
theorem dust_value_le_selector_value {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ) (hpzero : ∀ i ∈ S, p i = 0)
    (hp : ∀ i, 0 ≤ p i + s * uniformCellWeights S i ∧
      p i + s * uniformCellWeights S i ≤ 1) :
    MultipartiteDust.value p s ≤ Selector.value (fun i => p i + s * uniformCellWeights S i) := by
  obtain ⟨C, hC, heq⟩ := MultipartiteDust.exists_value_eq p s
  have hdual := objective_le_value (fun i => p i + s * uniformCellWeights S i)
    (restrictedDual C S) hp (restrictedDual_feasible C hC S)
  rw [restrictedDual_objective] at hdual
  obtain ⟨hmask, hmass, hsquare⟩ := uniform_cell_moments S hS p s hpzero
  rw [hmask, hmass, hsquare] at hdual
  have hpen : 0 ≤ MultipartiteDust.penalty C := hC.1.1 _
  have hcorrection : 0 ≤ MultipartiteDust.penalty C * (s ^ 2 / (S.card : ℝ)) / 2 := by positivity
  rw [heq]
  linarith
theorem finite_cell_value_error {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ) (hpzero : ∀ i ∈ S, p i = 0)
    (hp : ∀ i, 0 ≤ p i + s * uniformCellWeights S i ∧
      p i + s * uniformCellWeights S i ≤ 1) :
    0 ≤ Selector.value (fun i => p i + s * uniformCellWeights S i) - MultipartiteDust.value p s ∧
      Selector.value (fun i => p i + s * uniformCellWeights S i) - MultipartiteDust.value p s ≤
        s ^ 2 / (2 * (S.card : ℝ)) := by
  constructor
  · exact sub_nonneg.mpr (dust_value_le_selector_value S hS p s hpzero hp)
  · linarith [selector_value_le_dust_add_error S hS p s hpzero hp]
end Erdos1017.DustCellRestriction
end
end
-- DustCountExtension
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
def repeatedCharge {m : ℕ} (C : Coefficients m) (n : Fin m → ℕ) (d : ℕ) : ℝ :=
  Selector.repeatedCharge (DustCellRestriction.headDual C) n +
    (d : ℝ) * (linear C - ∑ i, incident C i * n i) - penalty C * d * ((d : ℝ) - 1) / 2
theorem repeatedCharge_update {m : ℕ} (C : Coefficients m) (n : Fin m → ℕ)
    (d : ℕ) (i : Fin m) (k : ℕ) :
    repeatedCharge C (Function.update n i k) d = repeatedCharge C n d +
      ((k : ℝ) - n i) * (head C i +
        ∑ j, (DustCellRestriction.headDual C).beta i j * n j - (d : ℝ) * incident C i) -
      head C i * ((k : ℝ) * (k - 1) - (n i : ℝ) * ((n i : ℝ) - 1)) / 2 := by
  have hsum : (∑ j, incident C j * (Function.update n i k j : ℝ)) =
      (∑ j, incident C j * n j) + incident C i * ((k : ℝ) - n i) := by
    have ht (j : Fin m) : incident C j * (Function.update n i k j : ℝ) =
        incident C j * n j + if j = i then incident C i * ((k : ℝ) - n i) else 0 := by
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, ↓reduceIte]
        ring
      · simp [h, Function.update_of_ne]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  unfold repeatedCharge
  rw [Selector.repeatedCharge_update, hsum]
  simp only [show (DustCellRestriction.headDual C).alpha = head C from rfl]
  ring
theorem head_pair_nonpos {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m) (i j : Fin m) :
    (DustCellRestriction.headDual C).beta i j ≤ 0 := by
  dsimp only [DustCellRestriction.headDual]
  split_ifs
  · exact neg_nonpos.mpr (hC.1.1 (.inr (.inl (i, j))))
  · exact neg_nonpos.mpr (hC.1.1 (.inr (.inl (j, i))))
  · norm_num
theorem repeatedRow_nonpos {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (n : Fin m → ℕ) (d : ℕ) (i : Fin m) :
    (∑ j, (DustCellRestriction.headDual C).beta i j * n j) - (d : ℝ) * incident C i ≤ 0 := by
  apply sub_nonpos.mpr
  apply le_trans (Finset.sum_nonpos (fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (head_pair_nonpos C hC i j) (Nat.cast_nonneg _)))
  exact mul_nonneg (Nat.cast_nonneg _) (hC.1.1 (.inr (.inr (.inl i))))
theorem repeatedCharge_two_le {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (n : Fin m → ℕ) (d : ℕ) (i : Fin m) (hi : n i = 2) :
    repeatedCharge C n d ≤ repeatedCharge C (Function.update n i 1) d := by
  have hrow := repeatedRow_nonpos C hC n d i
  rw [repeatedCharge_update, hi]
  norm_num
  linarith
theorem repeatedCharge_many_le {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (n : Fin m → ℕ) (d : ℕ) (i : Fin m) (hi : 3 ≤ n i) :
    repeatedCharge C n d ≤ repeatedCharge C (Function.update n i 0) d := by
  have hrow := repeatedRow_nonpos C hC n d i
  have hn : (3 : ℝ) ≤ n i := by exact_mod_cast hi
  have hself := mul_nonneg (mul_nonneg (hC.1.1 (.inl i)) (Nat.cast_nonneg (n i)))
    (sub_nonneg.mpr hn)
  have hcross := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (n i)) hrow
  rw [repeatedCharge_update]
  norm_num
  change 0 ≤ head C i * (n i : ℝ) * ((n i : ℝ) - 3) at hself
  nlinarith
theorem repeatedCharge_boolean {m : ℕ} (C : Coefficients m) (X : Selector.Selection m) (d : ℕ) :
    repeatedCharge C (fun i => if X i then 1 else 0) d = charge C X d := by
  have hbit (i : Fin m) : ((if X i then 1 else 0 : ℕ) : ℝ) = Selector.bit (X i) := by
    cases X i <;> simp [Selector.bit]
  have hself : (∑ i, (DustCellRestriction.headDual C).alpha i * Selector.bit (X i) *
      (Selector.bit (X i) - 1) / 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases X i <;> simp [Selector.bit]
  unfold repeatedCharge Selector.repeatedCharge
  simp_rw [hbit]
  rw [hself, sub_zero, DustCellRestriction.headDual_objective]
  simp only [objective, charge, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, sub_zero]
theorem repeatedCharge_le_one {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (n : Fin m → ℕ) (d : ℕ) : repeatedCharge C n d ≤ 1 := by
  suffices h : ∀ N : ℕ, ∀ n : Fin m → ℕ, (∑ i, n i) = N → repeatedCharge C n d ≤ 1 by
    exact h _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n hn
    by_cases hsmall : ∀ i, n i ≤ 1
    · let X : Selector.Selection m := fun i => decide (n i = 1)
      have hnX : n = fun i => if X i then 1 else 0 := by
        funext i
        have hi := hsmall i
        have hz : n i = 0 ∨ n i = 1 := by omega
        rcases hz with hz | hz <;> simp [X, hz]
      rw [hnX, repeatedCharge_boolean]
      exact hC.2 X d
    · push Not at hsmall
      obtain ⟨i, hi⟩ := hsmall
      have hreduce (k : ℕ) (hk : k < n i) :
          repeatedCharge C (Function.update n i k) d ≤ 1 := by
        apply ih (∑ j, Function.update n i k j) ?_ _ rfl
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i
          · subst j
            simpa using hk.le
          · simp [Function.update_of_ne hj]
        · exact ⟨i, Finset.mem_univ _, by simpa using hk⟩
      by_cases htwo : n i = 2
      · exact (repeatedCharge_two_le C hC n d i htwo).trans (hreduce 1 (by omega))
      · exact (repeatedCharge_many_le C hC n d i (by omega)).trans (hreduce 0 (by omega))
end Erdos1017.MultipartiteDust
end
end
-- DustTwoTypeAveraging
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
open Selector.Collision
theorem two_type_expectation {k : ℕ} (q : Fin 2 → ℝ) (hq : ∑ i, q i = 1)
    (A u v c t p : ℝ) :
    (∑ w : Fin k → Fin 2, wordWeight q w *
      (A + (wordCount w 0 : ℝ) * u + (wordCount w 1 : ℝ) * v -
        c * (wordCount w 0 : ℝ) * (wordCount w 1 : ℝ) -
        t * (wordCount w 0 : ℝ) * ((wordCount w 0 : ℝ) - 1) / 2 -
        p * (wordCount w 1 : ℝ) * ((wordCount w 1 : ℝ) - 1) / 2)) =
      A + (k : ℝ) * (u * q 0 + v * q 1) -
        (k : ℝ) * ((k : ℝ) - 1) * (t * q 0 ^ 2 + 2 * c * q 0 * q 1 + p * q 1 ^ 2) / 2 := by
  have ht (w : Fin k → Fin 2) : wordWeight q w *
      (A + (wordCount w 0 : ℝ) * u + (wordCount w 1 : ℝ) * v -
        c * (wordCount w 0 : ℝ) * (wordCount w 1 : ℝ) -
        t * (wordCount w 0 : ℝ) * ((wordCount w 0 : ℝ) - 1) / 2 -
        p * (wordCount w 1 : ℝ) * ((wordCount w 1 : ℝ) - 1) / 2) =
      wordWeight q w * A + u * (wordWeight q w * (wordCount w 0 : ℝ)) +
        v * (wordWeight q w * (wordCount w 1 : ℝ)) -
        c * (wordWeight q w * ((wordCount w 0 : ℝ) * (wordCount w 1 : ℝ))) -
        (t / 2) * (wordWeight q w * ((wordCount w 0 : ℝ) * ((wordCount w 0 : ℝ) - 1))) -
        (p / 2) * (wordWeight q w * ((wordCount w 1 : ℝ) * ((wordCount w 1 : ℝ) - 1))) := by ring
  simp_rw [ht]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, wordWeight_total q hq, word_first_moment q hq 0,
    word_first_moment q hq 1, word_pair_moment q hq 0 1 (by decide),
    word_factorial_moment q hq 0, word_factorial_moment q hq 1]
  ring
theorem two_type_average_le_one {k : ℕ} (q : Fin 2 → ℝ)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) (A u v c t p : ℝ)
    (htest : ∀ n d : ℕ, A + (n : ℝ) * u + (d : ℝ) * v - c * n * d -
      t * n * ((n : ℝ) - 1) / 2 - p * d * ((d : ℝ) - 1) / 2 ≤ 1) :
    A + (k : ℝ) * (u * q 0 + v * q 1) -
      (k : ℝ) * ((k : ℝ) - 1) * (t * q 0 ^ 2 + 2 * c * q 0 * q 1 + p * q 1 ^ 2) / 2 ≤ 1 := by
  rw [← two_type_expectation q hq]
  conv_rhs => rw [← wordWeight_total (k := k) q hq]
  apply Finset.sum_le_sum
  intro w _
  have hw : 0 ≤ wordWeight q w := Finset.prod_nonneg (fun i _ => hq₀ (w i))
  simpa using mul_le_mul_of_nonneg_left (htest (wordCount w 0) (wordCount w 1)) hw
theorem single_head_count_test {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (X : Selector.Selection m) (i : Fin m) (hXi : X i = false) (n d : ℕ) :
    objective (fun j => Selector.bit (X j)) 0 C +
      (n : ℝ) * (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j)) +
      (d : ℝ) * (linear C - ∑ j, incident C j * Selector.bit (X j)) -
      incident C i * n * d - head C i * n * ((n : ℝ) - 1) / 2 -
      penalty C * d * ((d : ℝ) - 1) / 2 ≤ 1 := by
  let b : Fin m → ℕ := fun j => if X j then 1 else 0
  have hb : b i = 0 := by simp [b, hXi]
  have hbit (j : Fin m) : (b j : ℝ) = Selector.bit (X j) := by
    cases h : X j <;> simp [b, h, Selector.bit]
  have htest := repeatedCharge_le_one C hC (Function.update b i n) d
  rw [repeatedCharge_update, hb] at htest
  have hbase : repeatedCharge C b d = charge C X d := repeatedCharge_boolean C X d
  rw [hbase] at htest
  simp_rw [hbit] at htest
  have hcharge : charge C X d = objective (fun j => Selector.bit (X j)) 0 C +
      (d : ℝ) * (linear C - ∑ j, incident C j * Selector.bit (X j)) -
      penalty C * d * ((d : ℝ) - 1) / 2 := by
    simp [charge, objective]
  rw [hcharge] at htest
  convert htest using 1
  norm_num
  ring
theorem single_head_average_test {m k : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (X : Selector.Selection m) (i : Fin m) (hXi : X i = false)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    objective (fun j => Selector.bit (X j)) 0 C +
      (k : ℝ) * ((head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j)) * q 0 +
        (linear C - ∑ j, incident C j * Selector.bit (X j)) * q 1) -
      (k : ℝ) * ((k : ℝ) - 1) *
        (head C i * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2) / 2 ≤ 1 := by
  apply two_type_average_le_one q hq₀ hq
  exact single_head_count_test C hC X i hXi
end Erdos1017.MultipartiteDust
end
end
-- DustSingleMerge
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
def eraseSelection {m : ℕ} (X : Selector.Selection m) (i : Fin m) : Selector.Selection m :=
  fun j => if j = i then false else X j
def mergeOne {m : ℕ} (C : Coefficients m) (i : Fin m) (q : Fin 2 → ℝ) : Coefficients m
  | .inl j => if j = i then 0 else head C j
  | .inr (.inl (j, k)) => if j = i ∨ k = i then 0 else pair C j k
  | .inr (.inr (.inl j)) => if j = i then 0 else
      -(DustCellRestriction.headDual C).beta i j * q 0 + incident C j * q 1
  | .inr (.inr (.inr false)) => head C i * q 0 + linear C * q 1
  | .inr (.inr (.inr true)) =>
      head C i * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2
theorem mergeOne_charge {m : ℕ} (C : Coefficients m) (i : Fin m) (q : Fin 2 → ℝ)
    (X : Selector.Selection m) (k : ℕ) :
    charge (mergeOne C i q) X k =
      objective (fun j => Selector.bit (eraseSelection X i j)) 0 C +
      (k : ℝ) * ((head C i + ∑ j, (DustCellRestriction.headDual C).beta i j *
          Selector.bit (eraseSelection X i j)) * q 0 +
        (linear C - ∑ j, incident C j * Selector.bit (eraseSelection X i j)) * q 1) -
      (k : ℝ) * ((k : ℝ) - 1) *
        (head C i * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2) / 2 := by
  have hhead : (∑ j, head (mergeOne C i q) j * Selector.bit (X j)) =
      ∑ j, head C j * Selector.bit (eraseSelection X i j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [head, mergeOne, eraseSelection, hj, Selector.bit]
  have hpair : (∑ j, ∑ l, pair (mergeOne C i q) j l * (if j < l then 1 else 0) *
      Selector.bit (X j) * Selector.bit (X l)) =
      ∑ j, ∑ l, pair C j l * (if j < l then 1 else 0) *
        Selector.bit (eraseSelection X i j) * Selector.bit (eraseSelection X i l) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j = i <;> by_cases hl : l = i <;>
      simp [pair, mergeOne, eraseSelection, hj, hl, Selector.bit]
  have hinc : (∑ j, incident (mergeOne C i q) j * Selector.bit (X j)) =
      -(∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (eraseSelection X i j)) * q 0 +
        (∑ j, incident C j * Selector.bit (eraseSelection X i j)) * q 1 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [incident, mergeOne, eraseSelection, hj, Selector.bit]
    · simp only [incident, mergeOne, hj, ↓reduceIte, eraseSelection]
      ring
  unfold charge
  rw [hhead, hpair, hinc]
  simp only [linear, penalty, mergeOne, objective, mul_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_div, sub_zero]
  ring
theorem mergeOne_tests {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (i : Fin m) (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    ∀ X k, charge (mergeOne C i q) X k ≤ 1 := by
  intro X k
  rw [mergeOne_charge]
  exact single_head_average_test C hC (eraseSelection X i) i
    (by simp [eraseSelection]) q hq₀ hq
theorem mergeOne_box {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (i : Fin m) (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    mergeOne C i q ∈ Set.Icc 0 1 := by
  have hqsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq
  have hcoef (j : Coordinate m) : 0 ≤ C j ∧ C j ≤ 1 := ⟨hC.1.1 j, hC.1.2 j⟩
  have hb (j : Fin m) : 0 ≤ -(DustCellRestriction.headDual C).beta i j ∧
      -(DustCellRestriction.headDual C).beta i j ≤ 1 := by
    dsimp only [DustCellRestriction.headDual]
    rw [neg_neg]
    split_ifs
    · exact hcoef (.inr (.inl (i, j)))
    · exact hcoef (.inr (.inl (j, i)))
    · norm_num
  have hmix (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
      0 ≤ x * q 0 + y * q 1 ∧ x * q 0 + y * q 1 ≤ 1 := by
    constructor
    · exact add_nonneg (mul_nonneg hx.1 (hq₀ 0)) (mul_nonneg hy.1 (hq₀ 1))
    · nlinarith [mul_le_mul_of_nonneg_right hx.2 (hq₀ 0),
        mul_le_mul_of_nonneg_right hy.2 (hq₀ 1)]
  have ht : 0 ≤ head C i ∧ head C i ≤ 1 := hcoef (.inl i)
  have hc : 0 ≤ incident C i ∧ incident C i ≤ 1 := hcoef (.inr (.inr (.inl i)))
  have hp : 0 ≤ penalty C ∧ penalty C ≤ 1 := hcoef (.inr (.inr (.inr true)))
  have hpen : 0 ≤ head C i * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2 ∧
      head C i * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2 ≤ 1 := by
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg ht.1 (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.1) (hq₀ 0)) (hq₀ 1)))
        (mul_nonneg hp.1 (sq_nonneg _))
    · have hcross := mul_le_mul_of_nonneg_right hc.2 (mul_nonneg (hq₀ 0) (hq₀ 1))
      have hsumSquare : q 0 ^ 2 + 2 * q 0 * q 1 + q 1 ^ 2 = 1 := by nlinarith [sq_nonneg (q 0 + q 1 - 1)]
      nlinarith [mul_le_mul_of_nonneg_right ht.2 (sq_nonneg (q 0)),
        mul_le_mul_of_nonneg_right hp.2 (sq_nonneg (q 1))]
  have hall (j : Coordinate m) : 0 ≤ mergeOne C i q j ∧ mergeOne C i q j ≤ 1 := by
    rcases j with j | (⟨j, l⟩ | (j | b))
    · dsimp only [mergeOne]
      split_ifs
      · norm_num
      · exact hcoef (.inl j)
    · dsimp only [mergeOne]
      split_ifs
      · norm_num
      · exact hcoef (.inr (.inl (j, l)))
    · dsimp only [mergeOne]
      split_ifs
      · norm_num
      · exact hmix _ _ (hb j) (hcoef (.inr (.inr (.inl j))))
    · cases b
      · exact hmix _ _ ht (hcoef (.inr (.inr (.inr false))))
      · exact hpen
  exact ⟨fun j => (hall j).1, fun j => (hall j).2⟩
theorem mergeOne_feasible {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (i : Fin m) (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    mergeOne C i q ∈ feasible m :=
  ⟨mergeOne_box C hC i q hq₀ hq, mergeOne_tests C hC i q hq₀ hq⟩
theorem objective_dust_split {m : ℕ} (C : Coefficients m) (p : Fin m → ℝ) (s : ℝ) :
    objective p s C = Selector.objective p (DustCellRestriction.headDual C) +
      s * (linear C - ∑ j, incident C j * p j) - penalty C * s ^ 2 / 2 := by
  rw [DustCellRestriction.headDual_objective]
  unfold objective
  rw [← Finset.sum_mul]
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, sub_zero]
  ring
theorem mergeOne_objective {m : ℕ} (C : Coefficients m) (i : Fin m) (q : Fin 2 → ℝ)
    (p : Fin m → ℝ) (hpi : p i = 0) (s : ℝ) :
    objective p s (mergeOne C i q) = objective p 0 C +
      s * ((head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * p j) * q 0 +
        (linear C - ∑ j, incident C j * p j) * q 1) -
      (head C i * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2) * s ^ 2 / 2 := by
  have hh : (∑ j, head (mergeOne C i q) j * p j) = ∑ j, head C j * p j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [head, mergeOne, hj, hpi]
  have hp : (∑ j, ∑ l, pair (mergeOne C i q) j l * (if j < l then 1 else 0) * p j * p l) =
      ∑ j, ∑ l, pair C j l * (if j < l then 1 else 0) * p j * p l := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j = i <;> by_cases hl : l = i <;> simp [pair, mergeOne, hj, hl, hpi]
  have hc : (∑ j, incident (mergeOne C i q) j * p j) =
      -(∑ j, (DustCellRestriction.headDual C).beta i j * p j) * q 0 +
        (∑ j, incident C j * p j) * q 1 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [incident, mergeOne, hj, hpi]
    · simp only [incident, mergeOne, hj, ↓reduceIte]
      ring
  unfold objective
  rw [hh, hp, ← Finset.sum_mul, hc]
  simp only [linear, penalty, mergeOne, mul_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_div, sub_zero]
  ring
theorem objective_add_head {m : ℕ} (C : Coefficients m) (i : Fin m)
    (p : Fin m → ℝ) (hpi : p i = 0) (x s : ℝ) :
    objective (Function.update p i x) s C = objective p 0 C +
      x * (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * p j) +
      s * (linear C - ∑ j, incident C j * p j) - incident C i * x * s - penalty C * s ^ 2 / 2 := by
  have hc : (∑ j, incident C j * Function.update p i x j) =
      (∑ j, incident C j * p j) + incident C i * x := by
    have ht (j : Fin m) : incident C j * Function.update p i x j =
        incident C j * p j + if j = i then incident C i * x else 0 := by
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne, hpi]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  rw [objective_dust_split, Selector.objective_update, hc, hpi, sub_zero,
    DustCellRestriction.headDual_objective]
  simp only [show (DustCellRestriction.headDual C).alpha = head C from rfl]
  ring
theorem mergeOne_loss {m : ℕ} (C : Coefficients m) (i : Fin m) (q : Fin 2 → ℝ)
    (p : Fin m → ℝ) (hpi : p i = 0) (s : ℝ) :
    objective (Function.update p i (s * q 0)) (s * q 1) C -
      objective p s (mergeOne C i q) = head C i * (s * q 0) ^ 2 / 2 := by
  rw [objective_add_head C i p hpi, mergeOne_objective C i q p hpi]
  ring
theorem objective_le_value {m : ℕ} (p : Fin m → ℝ) (s : ℝ)
    (C : Coefficients m) (hC : C ∈ feasible m) : objective p s C ≤ value p s := by
  exact le_csSup ((feasible_isCompact m).image (objective_continuous p s)).bddAbove ⟨C, hC, rfl⟩
theorem value_le_single_merge {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (i : Fin m)
    (hpi : 0 ≤ p i) (hs : 0 ≤ s) :
    value p s ≤ value (Function.update p i 0) (s + p i) + (p i) ^ 2 / 2 := by
  by_cases hT : s + p i = 0
  · have hi : p i = 0 := by linarith
    have hs0 : s = 0 := by linarith
    have hup : Function.update p i 0 = p := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
    simp [hi, hs0, hup]
  · have hTpos : 0 < s + p i := lt_of_le_of_ne (add_nonneg hs hpi) (Ne.symm hT)
    let q : Fin 2 → ℝ := fun j => if j = 0 then p i / (s + p i) else s / (s + p i)
    have hq₀ (j : Fin 2) : 0 ≤ q j := by
      dsimp only [q]
      split_ifs <;> positivity
    have hq : ∑ j, q j = 1 := by
      simp only [Fin.sum_univ_two, q]
      norm_num
      field_simp
      ring
    have hx : (s + p i) * q 0 = p i := by
      dsimp only [q]
      simp only [↓reduceIte]
      field_simp
    have hy : (s + p i) * q 1 = s := by
      dsimp only [q]
      norm_num
      field_simp
    obtain ⟨C, hC, hvalue⟩ := exists_value_eq p s
    have hloss := mergeOne_loss C i q (Function.update p i 0) (by simp) (s + p i)
    rw [hx, hy] at hloss
    have hpback : Function.update (Function.update p i 0) i (p i) = p := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [hpback] at hloss
    have hbound := objective_le_value (Function.update p i 0) (s + p i)
      (mergeOne C i q) (mergeOne_feasible C hC i q hq₀ hq)
    have ht : head C i ≤ 1 := hC.1.2 (.inl i)
    have hsquare := mul_le_mul_of_nonneg_right ht (sq_nonneg (p i))
    rw [hvalue]
    linarith
end Erdos1017.MultipartiteDust
end
end
-- DustSingleSplit
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
def splitOne {m : ℕ} (C : Coefficients m) (i : Fin m) : Coefficients m
  | .inl j => if j = i then linear C else head C j
  | .inr (.inl (j, k)) => if j = i then incident C k else
      if k = i then incident C j else pair C j k
  | .inr (.inr (.inl j)) => if j = i then penalty C else incident C j
  | .inr (.inr (.inr false)) => linear C
  | .inr (.inr (.inr true)) => penalty C
theorem splitOne_row {m : ℕ} (C : Coefficients m) (i j : Fin m) :
    (DustCellRestriction.headDual (splitOne C i)).beta i j =
      if j = i then 0 else -incident C j := by
  by_cases hij : j = i
  · subst j
    simpa using (DustCellRestriction.headDual (splitOne C i)).beta_diag i
  · rcases lt_or_gt_of_ne (Ne.symm hij) with h | h <;>
      simp [DustCellRestriction.headDual, pair, splitOne, hij, h, not_lt_of_gt h]
theorem splitOne_retained {m : ℕ} (C : Coefficients m) (i : Fin m)
    (p : Fin m → ℝ) (hpi : p i = 0) : objective p 0 (splitOne C i) = objective p 0 C := by
  have hh : (∑ j, head (splitOne C i) j * p j) = ∑ j, head C j * p j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [head, splitOne, hj, hpi]
  have hp : (∑ j, ∑ l, pair (splitOne C i) j l * (if j < l then 1 else 0) * p j * p l) =
      ∑ j, ∑ l, pair C j l * (if j < l then 1 else 0) * p j * p l := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j = i <;> by_cases hl : l = i <;> simp [pair, splitOne, hj, hl, hpi]
  simp only [objective, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, sub_zero, hh, hp]
theorem splitOne_objective {m : ℕ} (C : Coefficients m) (i : Fin m)
    (p : Fin m → ℝ) (hpi : p i = 0) (x s : ℝ) :
    objective (Function.update p i x) s (splitOne C i) =
      objective p (s + x) C + penalty C * x ^ 2 / 2 := by
  have hr : (∑ j, (DustCellRestriction.headDual (splitOne C i)).beta i j * p j) =
      -(∑ j, incident C j * p j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [splitOne_row]
    by_cases hj : j = i <;> simp [hj, hpi]
  have hi : (∑ j, incident (splitOne C i) j * p j) = ∑ j, incident C j * p j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [incident, splitOne, hj, hpi]
  rw [objective_add_head (splitOne C i) i p hpi, splitOne_retained C i p hpi, hr, hi,
    objective_dust_split C p (s + x), DustCellRestriction.headDual_objective]
  simp only [head, incident, linear, penalty, splitOne, ↓reduceIte]
  ring
theorem splitOne_charge {m : ℕ} (C : Coefficients m) (i : Fin m)
    (X : Selector.Selection m) (k : ℕ) :
    charge (splitOne C i) X k =
      charge C (eraseSelection X i) (k + if X i then 1 else 0) := by
  let p := fun j => Selector.bit (eraseSelection X i j)
  have hpi : p i = 0 := by simp [p, eraseSelection, Selector.bit]
  have hback : Function.update p i (Selector.bit (X i)) = fun j => Selector.bit (X j) := by
    funext j
    by_cases hj : j = i <;> simp [Function.update_of_ne, hj, p, eraseSelection]
  rw [DustCellBridge.charge_eq_objective, ← hback,
    splitOne_objective C i p hpi, DustCellBridge.charge_eq_objective]
  dsimp only [p]
  cases hXi : X i <;> simp [Selector.bit, penalty, splitOne]
  ring
theorem splitOne_feasible {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m) (i : Fin m) :
    splitOne C i ∈ feasible m := by
  have hcoef (j : Coordinate m) : 0 ≤ C j ∧ C j ≤ 1 := ⟨hC.1.1 j, hC.1.2 j⟩
  have hb (j : Coordinate m) : 0 ≤ splitOne C i j ∧ splitOne C i j ≤ 1 := by
    rcases j with j | (⟨j, l⟩ | (j | b))
    · dsimp only [splitOne]
      split_ifs
      · exact hcoef (.inr (.inr (.inr false)))
      · exact hcoef (.inl j)
    · dsimp only [splitOne]
      split_ifs
      · exact hcoef (.inr (.inr (.inl l)))
      · exact hcoef (.inr (.inr (.inl j)))
      · exact hcoef (.inr (.inl (j, l)))
    · dsimp only [splitOne]
      split_ifs
      · exact hcoef (.inr (.inr (.inr true)))
      · exact hcoef (.inr (.inr (.inl j)))
    · cases b
      · exact hcoef (.inr (.inr (.inr false)))
      · exact hcoef (.inr (.inr (.inr true)))
  refine ⟨⟨fun j => (hb j).1, fun j => (hb j).2⟩, ?_⟩
  intro X k
  rw [splitOne_charge]
  exact hC.2 _ _
theorem single_merge_le_value {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (i : Fin m) :
    value (Function.update p i 0) (s + p i) ≤ value p s := by
  obtain ⟨C, hC, heq⟩ := exists_value_eq (Function.update p i 0) (s + p i)
  have h := splitOne_objective C i (Function.update p i 0) (by simp) (p i) s
  have hback : Function.update (Function.update p i 0) i (p i) = p := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [hback] at h
  have hbound := objective_le_value p s (splitOne C i) (splitOne_feasible C hC i)
  have hp : 0 ≤ penalty C := hC.1.1 (.inr (.inr (.inr true)))
  have hcorrection := mul_nonneg hp (sq_nonneg (p i))
  rw [heq]
  linarith
theorem single_merge_value_error {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (i : Fin m)
    (hpi : 0 ≤ p i) (hs : 0 ≤ s) :
    0 ≤ value p s - value (Function.update p i 0) (s + p i) ∧
      value p s - value (Function.update p i 0) (s + p i) ≤ (p i) ^ 2 / 2 := by
  constructor
  · exact sub_nonneg.mpr (single_merge_le_value p s i)
  · linarith [value_le_single_merge p s i hpi hs]
end Erdos1017.MultipartiteDust
end
end
-- DustZeroHead
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
def removeHead {m : ℕ} (i : Fin (m + 1)) (C : Coefficients (m + 1)) : Coefficients m
  | .inl j => head C (i.succAbove j)
  | .inr (.inl (j, k)) => pair C (i.succAbove j) (i.succAbove k)
  | .inr (.inr (.inl j)) => incident C (i.succAbove j)
  | .inr (.inr (.inr false)) => linear C
  | .inr (.inr (.inr true)) => penalty C
def insertHead {m : ℕ} (i : Fin (m + 1)) (C : Coefficients m) : Coefficients (m + 1)
  | .inl j => (i.insertNth (0 : ℝ) (head C) : Fin (m + 1) → ℝ) j
  | .inr (.inl (j, k)) => (i.insertNth (fun _ : Fin (m + 1) => (0 : ℝ))
      (fun j => i.insertNth (0 : ℝ) (pair C j)) : Fin (m + 1) → Fin (m + 1) → ℝ) j k
  | .inr (.inr (.inl j)) => (i.insertNth (0 : ℝ) (incident C) : Fin (m + 1) → ℝ) j
  | .inr (.inr (.inr false)) => linear C
  | .inr (.inr (.inr true)) => penalty C
theorem removeHead_objective {m : ℕ} (i : Fin (m + 1)) (C : Coefficients (m + 1))
    (p : Fin m → ℝ) (s : ℝ) :
    objective p s (removeHead i C) = objective (i.insertNth 0 p) s C := by
  simp [objective, head, pair, incident, linear, penalty, removeHead,
    Fin.sum_univ_succAbove _ i, Fin.succAbove_lt_succAbove_iff]
theorem insertHead_objective {m : ℕ} (i : Fin (m + 1)) (C : Coefficients m)
    (p : Fin (m + 1) → ℝ) (s : ℝ) :
    objective p s (insertHead i C) = objective (i.removeNth p) s C := by
  simp [objective, head, pair, incident, linear, penalty, insertHead,
    Fin.sum_univ_succAbove _ i, Fin.succAbove_lt_succAbove_iff, Fin.removeNth]
theorem removeHead_feasible {m : ℕ} (i : Fin (m + 1)) (C : Coefficients (m + 1))
    (hC : C ∈ feasible (m + 1)) : removeHead i C ∈ feasible m := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c
    rcases c with j | (⟨j, k⟩ | (j | b))
    · exact hC.1.1 _
    · exact hC.1.1 _
    · exact hC.1.1 _
    · cases b <;> exact hC.1.1 _
  · intro c
    rcases c with j | (⟨j, k⟩ | (j | b))
    · exact hC.1.2 _
    · exact hC.1.2 _
    · exact hC.1.2 _
    · cases b <;> exact hC.1.2 _
  · intro X k
    have h := hC.2 (i.insertNth false X) k
    rw [DustCellBridge.charge_eq_objective] at h ⊢
    rw [removeHead_objective]
    have hbit : i.insertNth 0 (fun j => Selector.bit (X j)) =
        fun j => Selector.bit ((i.insertNth false X : Fin (m + 1) → Bool) j) := by
      funext j
      induction j using i.succAboveCases <;> simp [Selector.bit]
    simpa only [hbit, penalty, removeHead] using h
theorem insertHead_feasible {m : ℕ} (i : Fin (m + 1)) (C : Coefficients m)
    (hC : C ∈ feasible m) : insertHead i C ∈ feasible (m + 1) := by
  have hb (c : Coordinate m) : 0 ≤ C c ∧ C c ≤ 1 := ⟨hC.1.1 c, hC.1.2 c⟩
  have hbox (c : Coordinate (m + 1)) : 0 ≤ insertHead i C c ∧ insertHead i C c ≤ 1 := by
    rcases c with j | (⟨j, k⟩ | (j | b))
    · induction j using i.succAboveCases <;> simp [insertHead, head, hb]
    · induction j using i.succAboveCases <;> induction k using i.succAboveCases <;>
        simp [insertHead, pair, hb]
    · induction j using i.succAboveCases <;> simp [insertHead, incident, hb]
    · cases b <;> exact hb _
  refine ⟨⟨fun c => (hbox c).1, fun c => (hbox c).2⟩, ?_⟩
  intro X k
  rw [DustCellBridge.charge_eq_objective, insertHead_objective]
  have h := hC.2 (i.removeNth X) k
  rw [DustCellBridge.charge_eq_objective] at h
  exact h
theorem value_insert_zero {m : ℕ} (i : Fin (m + 1)) (p : Fin m → ℝ) (s : ℝ) :
    value (i.insertNth 0 p) s = value p s := by
  obtain ⟨C, hC, heq⟩ := exists_value_eq (i.insertNth 0 p) s
  obtain ⟨D, hD, heq'⟩ := exists_value_eq p s
  apply le_antisymm
  · rw [heq, ← removeHead_objective]
    exact le_csSup ((feasible_isCompact m).image (objective_continuous p s)).bddAbove
      ⟨removeHead i C, removeHead_feasible i C hC, rfl⟩
  · have h := le_csSup ((feasible_isCompact (m + 1)).image
        (objective_continuous (i.insertNth 0 p) s)).bddAbove
      ⟨insertHead i D, insertHead_feasible i D hD, rfl⟩
    change objective (i.insertNth 0 p) s (insertHead i D) ≤ value (i.insertNth 0 p) s at h
    simpa only [insertHead_objective, Fin.removeNth_insertNth, ← heq'] using h
theorem value_append_zero {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) :
    value (Fin.append p (fun _ : Fin n => 0)) s = value p s := by
  induction n with
  | zero =>
    have hp : Fin.append p (fun _ : Fin 0 => (0 : ℝ)) = p := by
      funext i
      simp only [Fin.append, Fin.addCases]
      split_ifs with hi
      · exact congrArg p (Fin.ext rfl)
      · exact (hi i.isLt).elim
    rw [hp]
  | succ n ih =>
    have hz : (fun _ : Fin (n + 1) => (0 : ℝ)) = Fin.snoc (fun _ : Fin n => 0) 0 := by
      funext i
      induction i using Fin.lastCases <;> simp
    rw [hz, Fin.append_snoc, ← Fin.insertNth_last', value_insert_zero, ih]
end Erdos1017.MultipartiteDust
end
end
-- MultipartiteProfiles
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
open Set
abbrev Profile := ℝ × (ℕ → ℝ)
def space (L : ℝ) : Set Profile :=
  Icc (0, 0) (L, 1) ∩ {x | Antitone x.2 ∧
    (∀ n, ∑ i ∈ Finset.range n, x.2 i ≤ x.1) ∧
    ∀ n, ∑ i ∈ Finset.range n, (x.2 i) ^ 2 ≤ 1}
theorem space_isCompact (L : ℝ) : IsCompact (space L) := by
  apply isCompact_Icc.inter_right
  have hanti : IsClosed {x : Profile | Antitone x.2} := by
    change IsClosed {x : Profile | ∀ i j, i ≤ j → x.2 j ≤ x.2 i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  have hsum : IsClosed {x : Profile | ∀ n, ∑ i ∈ Finset.range n, x.2 i ≤ x.1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le (by fun_prop) continuous_fst
  have hsquare : IsClosed {x : Profile | ∀ n, ∑ i ∈ Finset.range n, (x.2 i) ^ 2 ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le (by fun_prop) continuous_const
  exact hanti.inter (hsum.inter hsquare)
def residual (n : ℕ) (x : Profile) : ℝ := x.1 - ∑ i ∈ Finset.range n, x.2 i
def dust (x : Profile) : ℝ := ⨅ n : ℕ, residual n x
theorem residual_nonneg {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    0 ≤ residual n x := sub_nonneg.mpr (hx.2.2.1 n)
theorem residual_continuous (n : ℕ) : Continuous (residual n) := by
  unfold residual
  fun_prop
theorem dust_upperSemicontinuousOn (L : ℝ) : UpperSemicontinuousOn dust (space L) := by
  apply upperSemicontinuousOn_ciInf
  · intro x hx
    exact ⟨0, by rintro _ ⟨n, rfl⟩; exact residual_nonneg hx n⟩
  · intro n
    exact (residual_continuous n).upperSemicontinuous.upperSemicontinuousOn (space L)
theorem exists_greatest_dust {L : ℝ} {K : Set Profile}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ space L) :
    ∃ x ∈ K, ∀ y ∈ K, dust y ≤ dust x := by
  exact UpperSemicontinuousOn.exists_isMaxOn hne hK
    ((dust_upperSemicontinuousOn L).mono hsub)
theorem coordinate_bound {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    x.2 n ≤ L / (n + 1) := by
  have hsum : (∑ i ∈ Finset.range (n + 1), x.2 n) ≤
      ∑ i ∈ Finset.range (n + 1), x.2 i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hx.2.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have htotal := (hx.2.2.1 (n + 1)).trans hx.1.2.1
  have hden : (0 : ℝ) < n + 1 := by positivity
  apply (le_div_iff₀ hden).mpr
  push_cast at hsum
  nlinarith
theorem square_tail_bound {L : ℝ} {x : Profile} (hx : x ∈ space L) (n N : ℕ) :
    (∑ i ∈ (Finset.range N).filter (fun i => n ≤ i), (x.2 i) ^ 2) ≤ L ^ 2 / (n + 1) := by
  let S := (Finset.range N).filter (fun i => n ≤ i)
  have hL : 0 ≤ L := hx.1.1.1.trans hx.1.2.1
  have hfactor : 0 ≤ L / ((n : ℝ) + 1) := div_nonneg hL (by positivity)
  have hfirst : (∑ i ∈ S, x.2 i) ≤ L := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => hx.1.1.2 i))
    exact (hx.2.2.1 N).trans hx.1.2.1
  calc
    (∑ i ∈ S, (x.2 i) ^ 2) ≤ ∑ i ∈ S, (L / ((n : ℝ) + 1)) * x.2 i := by
      apply Finset.sum_le_sum
      intro i hi
      have hni := (Finset.mem_filter.mp hi).2
      have hi' := (hx.2.1 hni).trans (coordinate_bound hx n)
      nlinarith [mul_le_mul_of_nonneg_right hi' (hx.1.1.2 i)]
    _ = (L / ((n : ℝ) + 1)) * ∑ i ∈ S, x.2 i := (Finset.mul_sum _ _ _).symm
    _ ≤ (L / ((n : ℝ) + 1)) * L := mul_le_mul_of_nonneg_left hfirst hfactor
    _ = L ^ 2 / ((n : ℝ) + 1) := by ring
theorem atoms_summable {L : ℝ} {x : Profile} (hx : x ∈ space L) : Summable x.2 :=
  summable_of_sum_range_le (fun i => hx.1.1.2 i) hx.2.2.1
theorem squares_summable {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    Summable (fun i => (x.2 i) ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) hx.2.2.2
theorem dust_eq_sub_tsum {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    dust x = x.1 - ∑' i, x.2 i := by
  have hanti : Antitone (fun n => residual n x) := by
    intro n N hn
    unfold residual
    apply sub_le_sub_left
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => hx.1.1.2 i)
  have hbdd : BddBelow (range (fun n => residual n x)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact residual_nonneg hx n⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd)
    (tendsto_const_nhds.sub (atoms_summable hx).hasSum.tendsto_sum_nat)
theorem squareMoment_continuousOn (L : ℝ) :
    ContinuousOn (fun x : Profile => ∑' i, (x.2 i) ^ 2) (space L) := by
  have hseries : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using h
  apply continuousOn_tsum (fun i => (show Continuous (fun x : Profile => (x.2 i) ^ 2) by
    fun_prop).continuousOn) (hseries.mul_left (L ^ 2))
  intro n x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hbound := coordinate_bound hx n
  have hsq := mul_self_le_mul_self (hx.1.1.2 n) hbound
  calc
    (x.2 n) ^ 2 ≤ (L / ((n : ℝ) + 1)) ^ 2 := by nlinarith
    _ = L ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by rw [div_pow]; ring
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteProfileValues
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteProfiles
def finiteValue (n : ℕ) (x : Profile) : ℝ :=
  MultipartiteDust.value (fun i : Fin n => x.2 i.val) (residual n x)
theorem finiteValue_continuous (n : ℕ) : Continuous (finiteValue n) := by
  unfold finiteValue
  have harg : Continuous (fun x : Profile => ((fun i : Fin n => x.2 i.val), residual n x)) :=
    (continuous_pi (fun i => (continuous_apply i.val).comp continuous_snd)).prodMk
      (residual_continuous n)
  simpa only [Function.comp_def] using (MultipartiteDust.value_continuous n).comp harg
theorem finiteValue_step {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    0 ≤ finiteValue (n + 1) x - finiteValue n x ∧
      finiteValue (n + 1) x - finiteValue n x ≤ (x.2 n) ^ 2 / 2 := by
  let p : Fin (n + 1) → ℝ := fun i => x.2 i.val
  have h := MultipartiteDust.single_merge_value_error p (residual (n + 1) x) (Fin.last n)
    (hx.1.1.2 n) (residual_nonneg hx (n + 1))
  have hp : Function.update p (Fin.last n) 0 =
      (Fin.last n).insertNth 0 (fun i : Fin n => x.2 i.val) := by
    rw [Fin.insertNth_last']
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [p]
  have hs : residual (n + 1) x + p (Fin.last n) = residual n x := by
    simp only [residual, Finset.sum_range_succ, p, Fin.val_last]
    ring
  rw [hp, hs, MultipartiteDust.value_insert_zero] at h
  exact h
theorem finiteValue_monotone {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    Monotone (fun n => finiteValue n x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact sub_nonneg.mp (finiteValue_step hx n).1
theorem finiteValue_tail_error {L : ℝ} {x : Profile} (hx : x ∈ space L)
    (n N : ℕ) (hnN : n ≤ N) :
    finiteValue N x - finiteValue n x ≤
      (∑ i ∈ (Finset.range N).filter (fun i => n ≤ i), (x.2 i) ^ 2) / 2 := by
  induction N, hnN using Nat.le_induction with
  | base =>
    have he : (Finset.range n).filter (fun i => n ≤ i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      omega
    simp [he]
  | @succ N hnN ih =>
    have he : (Finset.range (N + 1)).filter (fun i => n ≤ i) =
        insert N ((Finset.range N).filter (fun i => n ≤ i)) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      simp [hnN]
    have hnot : N ∉ (Finset.range N).filter (fun i => n ≤ i) := by simp
    rw [he, Finset.sum_insert hnot]
    linarith [(finiteValue_step hx N).2]
theorem finiteValue_uniform_error {L : ℝ} {x : Profile} (hx : x ∈ space L)
    (n N : ℕ) : finiteValue N x - finiteValue n x ≤ L ^ 2 / (2 * (n + 1)) := by
  by_cases h : n ≤ N
  · have htail := finiteValue_tail_error hx n N h
    have hsquare := square_tail_bound hx n N
    have hdiv : L ^ 2 / ((n : ℝ) + 1) / 2 = L ^ 2 / (2 * (n + 1)) := by
      rw [div_div, mul_comm ((n : ℝ) + 1) 2]
    rw [← hdiv]
    linarith
  · have hmono := finiteValue_monotone hx (Nat.le_of_lt (Nat.lt_of_not_ge h))
    have hnonneg : 0 ≤ L ^ 2 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
def limitValue (x : Profile) : ℝ := sSup (Set.range (fun n => finiteValue n x))
theorem finiteValue_bddAbove {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    BddAbove (Set.range (fun n => finiteValue n x)) := by
  refine ⟨finiteValue 0 x + L ^ 2 / 2, ?_⟩
  rintro _ ⟨N, rfl⟩
  have h := finiteValue_uniform_error hx 0 N
  norm_num at h
  linarith
theorem limitValue_error {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    0 ≤ limitValue x - finiteValue n x ∧
      limitValue x - finiteValue n x ≤ L ^ 2 / (2 * (n + 1)) := by
  have hlower : finiteValue n x ≤ limitValue x :=
    le_csSup (finiteValue_bddAbove hx) ⟨n, rfl⟩
  have hupper : limitValue x ≤ finiteValue n x + L ^ 2 / (2 * (n + 1)) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨N, rfl⟩
    linarith [finiteValue_uniform_error hx n N]
  constructor <;> linarith
theorem finiteValue_tendstoUniformlyOn (L : ℝ) :
    TendstoUniformlyOn finiteValue limitValue Filter.atTop (space L) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (L ^ 2 / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro x hx
  have herr := limitValue_error hx n
  rw [Real.dist_eq, abs_of_nonneg herr.1]
  apply lt_of_le_of_lt herr.2
  apply (div_lt_iff₀ (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)).mpr
  have hsmall := (div_lt_iff₀ hε).mp hN
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hcast hε.le
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
theorem limitValue_continuousOn (L : ℝ) : ContinuousOn limitValue (space L) := by
  apply (finiteValue_tendstoUniformlyOn L).continuousOn
  exact (Filter.Eventually.of_forall (fun n => (finiteValue_continuous n).continuousOn)).frequently
def squareTail (n : ℕ) (x : Profile) : ℝ := ∑' i, if n ≤ i then (x.2 i) ^ 2 else 0
theorem squareTail_summable {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    Summable (fun i => if n ≤ i then (x.2 i) ^ 2 else 0) := by
  have h := (squares_summable hx).indicator {i | n ≤ i}
  convert h using 1
  funext i
  by_cases hi : n ≤ i
  · rw [ite_eq_left hi, Set.indicator_of_mem (show i ∈ {i | n ≤ i} from hi)]
  · rw [ite_eq_right hi, Set.indicator_of_notMem (show i ∉ {i | n ≤ i} from hi)]
theorem limitValue_squareTail_error {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    limitValue x - finiteValue n x ≤ squareTail n x / 2 := by
  have hnonneg (i : ℕ) : 0 ≤ (if n ≤ i then (x.2 i) ^ 2 else 0) := by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have htail₀ : 0 ≤ squareTail n x := tsum_nonneg hnonneg
  have hupper : limitValue x ≤ finiteValue n x + squareTail n x / 2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨N, rfl⟩
    by_cases hnN : n ≤ N
    · have hfinite := finiteValue_tail_error hx n N hnN
      have hsum := Summable.sum_le_tsum (Finset.range N) (fun i _ => hnonneg i)
        (squareTail_summable hx n)
      rw [← Finset.sum_filter] at hsum
      change (∑ i ∈ (Finset.range N).filter (fun i => n ≤ i), (x.2 i) ^ 2) ≤ squareTail n x at hsum
      linarith
    · have hmono := finiteValue_monotone hx (Nat.le_of_lt (Nat.lt_of_not_ge hnN))
      linarith
  linarith
end Erdos1017.MultipartiteProfiles
end
end
-- DustMassContinuity
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
theorem objective_dust_lipschitz {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s t T : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hT : (∑ i, p i) + max s t ≤ T)
    {D : Coefficients m} (hD : D ∈ feasible m) :
    |objective p s D - objective p t D| ≤ (1 + T) * |s - t| := by
  have hp₀ : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hc₀ : 0 ≤ ∑ i, incident D i * p i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hD.1.1 _) (hp i))
  have hc₁ : (∑ i, incident D i * p i) ≤ ∑ i, p i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (hp i) (hD.1.2 _)
  have hv₀ : 0 ≤ linear D := hD.1.1 _
  have hv₁ : linear D ≤ 1 := hD.1.2 _
  have hq₀ : 0 ≤ penalty D := hD.1.1 _
  have hq₁ : penalty D ≤ 1 := hD.1.2 _
  have hq : penalty D * ((s + t) / 2) ≤ (s + t) / 2 :=
    mul_le_of_le_one_left (by positivity) hq₁
  have hT₀ : 0 ≤ T := by linarith [le_max_left s t]
  have havg : (s + t) / 2 ≤ max s t := by
    linarith [le_max_left s t, le_max_right s t]
  have hbound : |linear D - (∑ i, incident D i * p i) - penalty D * ((s + t) / 2)| ≤
      1 + T := by
    rw [abs_le]
    constructor
    · linarith
    · have hn : 0 ≤ penalty D * ((s + t) / 2) := mul_nonneg hq₀ (by positivity)
      linarith
  have heq : objective p s D - objective p t D =
      (linear D - (∑ i, incident D i * p i) - penalty D * ((s + t) / 2)) * (s - t) := by
    simp only [objective, ← Finset.sum_mul]
    ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
theorem value_dust_lipschitz {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s t T : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hT : (∑ i, p i) + max s t ≤ T) :
    |value p s - value p t| ≤ (1 + T) * |s - t| := by
  obtain ⟨D, hD, hDs⟩ := exists_value_eq p s
  obtain ⟨E, hE, hEt⟩ := exists_value_eq p t
  have h₁ := (abs_le.mp (objective_dust_lipschitz p hp s t T hs ht hT hD)).2
  have h₂ := (abs_le.mp (objective_dust_lipschitz p hp s t T hs ht hT hE)).1
  have hDt := objective_le_value p t D hD
  have hEs := objective_le_value p s E hE
  rw [abs_le]
  constructor <;> linarith
end Erdos1017.MultipartiteDust
end
end
-- MultipartiteActualDust
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
open Filter
theorem dust_nonneg {L : ℝ} {x : Profile} (hx : x ∈ space L) : 0 ≤ dust x := by
  apply le_ciInf
  exact residual_nonneg hx
theorem dust_le_residual {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    dust x ≤ residual n x := by
  exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact residual_nonneg hx i⟩ n
theorem residual_tendsto_dust {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    Tendsto (fun n => residual n x) atTop (nhds (dust x)) := by
  rw [dust_eq_sub_tsum hx]
  exact tendsto_const_nhds.sub (atoms_summable hx).hasSum.tendsto_sum_nat
def actualDustValue (n : ℕ) (x : Profile) : ℝ :=
  MultipartiteDust.value (fun i : Fin n => x.2 i.val) (dust x)
theorem actualDustValue_error {L : ℝ} {x : Profile} (hx : x ∈ space L) (n : ℕ) :
    |actualDustValue n x - finiteValue n x| ≤
      (1 + x.1) * (residual n x - dust x) := by
  have htotal : (∑ i : Fin n, x.2 i.val) + max (dust x) (residual n x) ≤ x.1 := by
    rw [max_eq_right (dust_le_residual hx n), Fin.sum_univ_eq_sum_range]
    unfold residual
    linarith
  have h := MultipartiteDust.value_dust_lipschitz (fun i : Fin n => x.2 i.val)
    (fun i => hx.1.1.2 i.val) (dust x) (residual n x) x.1
    (dust_nonneg hx) (residual_nonneg hx n) htotal
  rw [abs_sub_comm (dust x), abs_of_nonneg (sub_nonneg.mpr (dust_le_residual hx n))] at h
  exact h
theorem actualDustValue_tendsto {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    Tendsto (fun n => actualDustValue n x) atTop (nhds (limitValue x)) := by
  have hzero : Tendsto (fun n => actualDustValue n x - finiteValue n x) atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (show Tendsto (fun n => (1 + x.1) * (residual n x - dust x)) atTop (nhds 0) from by
        simpa using tendsto_const_nhds.mul ((residual_tendsto_dust hx).sub_const (dust x)))
    simpa only [Real.norm_eq_abs] using actualDustValue_error hx n
  have hfinite := (finiteValue_tendstoUniformlyOn L).tendsto_at hx
  simpa only [sub_add_cancel, zero_add] using hzero.add hfinite
end Erdos1017.MultipartiteProfiles
end
end
-- PhysicalCellLift
section
noncomputable section
namespace Erdos1017.PhysicalCellLift
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
def law (μ : ι → Measure Ω) (w : Multipartite.Selection ι → ℝ)
    (X : Multipartite.Selection ι) : Measure (ι → Ω) :=
  ENNReal.ofReal (w X) • Measure.pi μ
theorem law_trivial (μ : ι → Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (hw : Multipartite.PrimalFeasible a w)
    (X : Multipartite.Selection ι) (hX : ¬Multipartite.Nontrivial X) : law μ w X = 0 := by
  simp [law, hw.2.1 X hX]
def pairLoad (μ : ι → Measure Ω) (w : Multipartite.Selection ι → ℝ)
    (i j : ι) : Measure (Ω × Ω) :=
  ∑ X, if X i = true ∧ X j = true then
    (law μ w X).map (fun x => (x i, x j)) else 0
omit [DecidableEq ι] in
theorem pair_map (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (i j : ι) (hij : i ≠ j) :
    (Measure.pi μ).map (fun x => (x i, x j)) = (μ i).prod (μ j) := by
  have hind := iIndepFun_pi (μ := μ) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)
  have h := (hind.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  simpa only [id_eq, (measurePreserving_eval μ i).map_eq,
    (measurePreserving_eval μ j).map_eq] using h
theorem pairLoad_eq (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ)
    (hw : Multipartite.PrimalFeasible a w) (i j : ι) (hij : i ≠ j) :
    pairLoad μ w i j = ENNReal.ofReal (a i * a j) • (μ i).prod (μ j) := by
  have ht (X : Multipartite.Selection ι) :
      (if X i = true ∧ X j = true then
        (law μ w X).map (fun x => (x i, x j)) else 0) =
      ENNReal.ofReal (w X * (Selector.bit (X i) * Selector.bit (X j))) •
        (μ i).prod (μ j) := by
    rw [law, Measure.map_smul _ ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable, pair_map μ i j hij]
    cases X i <;> cases X j <;> simp [Selector.bit]
  unfold pairLoad
  simp_rw [ht]
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg]
  · rw [hw.2.2 i j hij]
  · intro X _
    exact mul_nonneg (hw.1 X) (mul_nonneg (by cases X i <;> norm_num [Selector.bit])
      (by cases X j <;> norm_num [Selector.bit]))
theorem law_cost (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (w : Multipartite.Selection ι → ℝ) (hw : ∀ X, 0 ≤ w X) :
    (∑ X, (law μ w X) Set.univ).toReal = Multipartite.cost w := by
  simp only [law, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ => hw X), ENNReal.toReal_ofReal]
  · rfl
  · exact Finset.sum_nonneg (fun X _ => hw X)
def repair (μ : ι → Measure Ω) (a : ι → ℝ) (i : ι) : Measure (Ω × Ω) :=
  ENNReal.ofReal (a i ^ 2 / 2) • (μ i).prod (μ i)
omit [Fintype ι] [DecidableEq ι] in
theorem repair_cost (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (S : Finset ι) :
    (∑ i ∈ S, repair μ a i Set.univ).toReal = (∑ i ∈ S, a i ^ 2) / 2 := by
  simp only [repair, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ENNReal.toReal_ofReal]
  · exact Finset.sum_div S (fun i => a i ^ 2) 2 |>.symm
  · exact Finset.sum_nonneg (fun i _ => by positivity)
def Adj (S : Finset ι) (x y : ι × Ω) : Prop :=
  x ≠ y ∧ (x.1 ≠ y.1 ∨ x.1 ∈ S)
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] in
theorem selected_clique (S : Finset ι) (X : Multipartite.Selection ι) (x : ι → Ω)
    (i j : ι) (hij : i ≠ j) (_hi : X i = true) (_hj : X j = true) :
    Adj S (i, x i) (j, x j) := by
  exact ⟨fun h => hij (congrArg Prod.fst h), Or.inl hij⟩
omit [Fintype ι] [DecidableEq ι] in
theorem product_diagonal_null [MeasurableEq Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (μ.prod μ) (Set.diagonal Ω) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have hpre (x : Ω) : Prod.mk x ⁻¹' Set.diagonal Ω = {x} := by
    ext y
    simp [Set.diagonal, eq_comm]
  simp_rw [hpre, measure_singleton]
  simp
omit [Fintype ι] [DecidableEq ι] in
theorem repair_edges [MeasurableEq Ω] (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (a : ι → ℝ) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    ∀ᵐ z ∂repair μ a i, Adj S (i, z.1) (i, z.2) := by
  have hnull : repair μ a i (Set.diagonal Ω) = 0 := by
    simp [repair, Measure.smul_apply, product_diagonal_null]
  have hne : ∀ᵐ z ∂repair μ a i, z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa only [not_not, Set.diagonal] using hnull
  filter_upwards [hne] with z hz
  exact ⟨fun h => hz (congrArg Prod.snd h), Or.inr hi⟩
omit [Fintype ι] [DecidableEq ι] in
theorem repair_swap (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (i : ι) : (repair μ a i).map Prod.swap = repair μ a i := by
  rw [repair, Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]
omit [Fintype ι] [DecidableEq ι] in
theorem repair_pairLoad (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (i : ι) :
    repair μ a i + (repair μ a i).map Prod.swap =
      ENNReal.ofReal (a i ^ 2) • (μ i).prod (μ i) := by
  rw [repair_swap, repair, ← add_smul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring
def completedPairLoad (μ : ι → Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) (i j : ι) : Measure (Ω × Ω) :=
  if i = j then
    if i ∈ S then repair μ a i + (repair μ a i).map Prod.swap else 0
  else pairLoad μ w i j
theorem completedPairLoad_eq (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ)
    (hw : Multipartite.PrimalFeasible a w) (S : Finset ι) (i j : ι) :
    completedPairLoad μ a w S i j =
      if i ≠ j ∨ i ∈ S then ENNReal.ofReal (a i * a j) • (μ i).prod (μ j) else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [completedPairLoad, hi, repair_pairLoad, pow_two]
  · simp [completedPairLoad, hij, pairLoad_eq μ a w hw i j hij]
def cost (μ : ι → Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ X, law μ w X Set.univ).toReal + (∑ i ∈ S, repair μ a i Set.univ).toReal
theorem cost_eq (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ) (hw : ∀ X, 0 ≤ w X) (S : Finset ι) :
    cost μ a w S = Multipartite.cost w + (∑ i ∈ S, a i ^ 2) / 2 := by
  rw [cost, law_cost μ w hw, repair_cost]
def tagPair (i j : ι) (z : Ω × Ω) : (ι × Ω) × (ι × Ω) := ((i, z.1), (j, z.2))
variable [MeasurableSpace ι]
def occupation (μ : ι → Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) : Measure ((ι × Ω) × (ι × Ω)) :=
  ∑ i, ∑ j, (completedPairLoad μ a w S i j).map (tagPair i j)
def demand (μ : ι → Measure Ω) (a : ι → ℝ)
    (S : Finset ι) : Measure ((ι × Ω) × (ι × Ω)) :=
  ∑ i, ∑ j, if i ≠ j ∨ i ∈ S then
    ENNReal.ofReal (a i * a j) • ((μ i).prod (μ j)).map (tagPair i j) else 0
theorem occupation_eq_demand (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ)
    (hw : Multipartite.PrimalFeasible a w) (S : Finset ι) :
    occupation μ a w S = demand μ a S := by
  unfold occupation demand
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [completedPairLoad_eq μ a w hw S i j]
  split_ifs
  · exact Measure.map_smul _ (((measurable_const.prodMk measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd)).aemeasurable)
  · exact Measure.map_zero _
def Feasible (μ : ι → Measure Ω) (a : ι → ℝ) (S : Finset ι)
    (w : Multipartite.Selection ι → ℝ) : Prop :=
  (∀ X, ¬Multipartite.Nontrivial X → law μ w X = 0) ∧
    (∀ X, ∀ᵐ x ∂law μ w X, ∀ i j, i ≠ j → X i = true → X j = true →
      Adj S (i, x i) (j, x j)) ∧
    (∀ i ∈ S, ∀ᵐ z ∂repair μ a i, Adj S (i, z.1) (i, z.2)) ∧
    occupation μ a w S = demand μ a S
theorem feasible_lift [MeasurableEq Ω] (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ)
    (hw : Multipartite.PrimalFeasible a w) (S : Finset ι) : Feasible μ a S w := by
  refine ⟨law_trivial μ a w hw, ?_, ?_, occupation_eq_demand μ a w hw S⟩
  · intro X
    exact Filter.Eventually.of_forall (fun x i j hij hi hj => selected_clique S X x i j hij hi hj)
  · intro i hi
    exact repair_edges μ a S i hi
end Erdos1017.PhysicalCellLift
end
end
-- DustPhysicalLift
section
noncomputable section
namespace Erdos1017.DustPhysicalLift
open MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
theorem exists_anchored_lift {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (μ : Option (Fin m) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset (Option (Fin m))) :
    ∃ w : Multipartite.Selection (Option (Fin m)) → ℝ,
      Multipartite.PrimalFeasible (Multipartite.anchorMasses p) w ∧
      PhysicalCellLift.cost μ (Multipartite.anchorMasses p) w S =
        Selector.value p + (∑ i ∈ S, Multipartite.anchorMasses p i ^ 2) / 2 := by
  obtain ⟨v, hv, heq, _⟩ := Selector.value_attained p hp
  refine ⟨Multipartite.anchorWeight v, Multipartite.anchor_feasible p v hv, ?_⟩
  rw [PhysicalCellLift.cost_eq μ _ _ (Multipartite.anchor_feasible p v hv).1,
    Multipartite.anchor_cost, heq]
theorem uniform_repair_square {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ) (hpzero : ∀ i ∈ S, p i = 0) :
    (∑ i ∈ S.image some,
      Multipartite.anchorMasses (fun j => p j + s * Selector.uniformCellWeights S j) i ^ 2) =
      s ^ 2 / (S.card : ℝ) := by
  rw [Finset.sum_image (fun i _ j _ h => Option.some.inj h)]
  have h := (DustCellRestriction.uniform_cell_moments S hS p s hpzero).2.2
  simpa [DustCellRestriction.cell, Finset.sum_ite, Multipartite.anchorMasses] using h
theorem exists_uniform_cell_lift {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty)
    (p : Fin m → ℝ) (s : ℝ) (hpzero : ∀ i ∈ S, p i = 0)
    (hp : ∀ i, 0 ≤ p i + s * Selector.uniformCellWeights S i ∧
      p i + s * Selector.uniformCellWeights S i ≤ 1)
    (μ : Option (Fin m) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ w : Multipartite.Selection (Option (Fin m)) → ℝ,
      Multipartite.PrimalFeasible
        (Multipartite.anchorMasses (fun i => p i + s * Selector.uniformCellWeights S i)) w ∧
      (∀ i j, PhysicalCellLift.completedPairLoad μ
        (Multipartite.anchorMasses (fun i => p i + s * Selector.uniformCellWeights S i))
        w (S.image some) i j =
        if i ≠ j ∨ i ∈ S.image some then
          ENNReal.ofReal
            (Multipartite.anchorMasses (fun i => p i + s * Selector.uniformCellWeights S i) i *
              Multipartite.anchorMasses (fun i => p i + s * Selector.uniformCellWeights S i) j) •
              (μ i).prod (μ j) else 0) ∧
      PhysicalCellLift.cost μ
        (Multipartite.anchorMasses (fun i => p i + s * Selector.uniformCellWeights S i))
        w (S.image some) ≤ MultipartiteDust.value p s + s ^ 2 / (S.card : ℝ) := by
  obtain ⟨w, hw, hcost⟩ := exists_anchored_lift
    (fun i => p i + s * Selector.uniformCellWeights S i) hp μ (S.image some)
  refine ⟨w, hw, PhysicalCellLift.completedPairLoad_eq μ _ w hw (S.image some), ?_⟩
  rw [hcost, uniform_repair_square S hS p s hpzero]
  have h := DustCellBridge.selector_value_le_dust_add_error S hS p s hpzero hp
  have herr : s ^ 2 / (2 * (S.card : ℝ)) = (s ^ 2 / (S.card : ℝ)) / 2 := by ring
  rw [herr] at h
  linarith
end Erdos1017.DustPhysicalLift
end
end
-- DustPaddedCells
section
noncomputable section
namespace Erdos1017.DustPaddedCells
open MeasureTheory
open scoped BigOperators
def cells (m n : ℕ) : Finset (Fin (m + n)) := Finset.univ.map (Fin.natAddEmb m)
theorem cells_card (m n : ℕ) : (cells m n).card = n := by simp [cells]
theorem cells_nonempty (m n : ℕ) (hn : 0 < n) : (cells m n).Nonempty := by
  apply Finset.card_pos.mp
  simpa [cells_card] using hn
theorem natAdd_mem_cells (m n : ℕ) (i : Fin n) : Fin.natAdd m i ∈ cells m n :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
theorem castAdd_not_mem_cells (m n : ℕ) (i : Fin m) : Fin.castAdd n i ∉ cells m n := by
  rintro h
  obtain ⟨j, _, heq⟩ := Finset.mem_map.mp h
  have hv := congrArg Fin.val heq
  simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
  omega
def target {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) : Fin (m + n) → ℝ :=
  fun i => Fin.append p (fun _ : Fin n => 0) i + s * Selector.uniformCellWeights (cells m n) i
theorem target_head {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) (i : Fin m) :
    target p s n (Fin.castAdd n i) = p i := by
  simp [target, Selector.uniformCellWeights, castAdd_not_mem_cells]
theorem target_cell {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) (i : Fin n) :
    target p s n (Fin.natAdd m i) = s / (n : ℝ) := by
  simp [target, Selector.uniformCellWeights, natAdd_mem_cells, cells_card, div_eq_mul_inv]
theorem padded_zero {m n : ℕ} (p : Fin m → ℝ) :
    ∀ i ∈ cells m n, Fin.append p (fun _ : Fin n => 0) i = 0 := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact Fin.append_right _ _ j
theorem target_cube {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) :
    ∀ i, 0 ≤ target p s n i ∧ target p s n i ≤ 1 := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [target_head] using hp i
  | right i =>
    rw [target_cell]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨div_nonneg hs hn'.le, (div_le_one hn').mpr hsn⟩
theorem finite_cell_value_error {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) :
    0 ≤ Selector.value (target p s n) - MultipartiteDust.value p s ∧
      Selector.value (target p s n) - MultipartiteDust.value p s ≤ s ^ 2 / (2 * (n : ℝ)) := by
  unfold target
  have h := DustCellRestriction.finite_cell_value_error (cells m n) (cells_nonempty m n hn)
    (Fin.append p (fun _ : Fin n => 0)) s (padded_zero p) (target_cube p hp s hs n hn hsn)
  simpa only [target, MultipartiteDust.value_append_zero, cells_card] using h
theorem exists_physical_lift {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (hn : 0 < n) (hsn : s ≤ n)
    (μ : Option (Fin (m + n)) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ w : Multipartite.Selection (Option (Fin (m + n))) → ℝ,
      Multipartite.PrimalFeasible (Multipartite.anchorMasses (target p s n)) w ∧
      (∀ i j, PhysicalCellLift.completedPairLoad μ (Multipartite.anchorMasses (target p s n))
        w ((cells m n).image some) i j =
        if i ≠ j ∨ i ∈ (cells m n).image some then
          ENNReal.ofReal (Multipartite.anchorMasses (target p s n) i *
            Multipartite.anchorMasses (target p s n) j) • (μ i).prod (μ j) else 0) ∧
      PhysicalCellLift.cost μ (Multipartite.anchorMasses (target p s n)) w ((cells m n).image some) ≤
        MultipartiteDust.value p s + s ^ 2 / (n : ℝ) := by
  unfold target
  have h := DustPhysicalLift.exists_uniform_cell_lift (cells m n) (cells_nonempty m n hn)
    (Fin.append p (fun _ : Fin n => 0)) s (padded_zero p) (target_cube p hp s hs n hn hsn) μ
  simpa only [target, MultipartiteDust.value_append_zero, cells_card] using h
theorem exists_physical_partition {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (hn : 0 < n) (hsn : s ≤ n)
    (μ : Option (Fin (m + n)) → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    let : MeasurableSpace (Option (Fin (m + n))) := ⊤
    ∃ w : Multipartite.Selection (Option (Fin (m + n))) → ℝ,
      PhysicalCellLift.Feasible μ (Multipartite.anchorMasses (target p s n))
        ((cells m n).image some) w ∧
      PhysicalCellLift.cost μ (Multipartite.anchorMasses (target p s n)) w ((cells m n).image some) ≤
        MultipartiteDust.value p s + s ^ 2 / (n : ℝ) := by
  let : MeasurableSpace (Option (Fin (m + n))) := ⊤
  obtain ⟨w, hw, _, hcost⟩ := exists_physical_lift p hp s hs n hn hsn μ
  exact ⟨w, PhysicalCellLift.feasible_lift μ _ w hw _, hcost⟩
end Erdos1017.DustPaddedCells
end
end
-- PhysicalCellDemand
section
noncomputable section
namespace Erdos1017.PhysicalCellLift
open MeasureTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSpace Ω] [MeasurableEq ι] [MeasurableEq Ω]
def vertexMeasure (μ : ι → Measure Ω) (a : ι → ℝ) : Measure (ι × Ω) :=
  Measure.sum (fun i => ENNReal.ofReal (a i) • (μ i).map (fun x => (i, x)))
def edgeSet (S : Finset ι) : Set ((ι × Ω) × (ι × Ω)) :=
  {z | Adj S z.1 z.2}
omit [Fintype ι] [DecidableEq ι] in
theorem edgeSet_measurable (S : Finset ι) : MeasurableSet (edgeSet (Ω := Ω) S) := by
  have hlabel : MeasurableSet {z : (ι × Ω) × (ι × Ω) | z.1.1 = z.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hpoint : MeasurableSet {z : (ι × Ω) × (ι × Ω) | z.1.2 = z.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have hmem : MeasurableSet {z : (ι × Ω) × (ι × Ω) | z.1.1 ∈ S} :=
    S.finite_toSet.measurableSet.preimage (measurable_fst.comp measurable_fst)
  convert (hlabel.inter hpoint).compl.inter (hlabel.compl.union hmem) using 1
  ext z
  simp [edgeSet, Adj, Prod.ext_iff]
  tauto
omit [Fintype ι] in
theorem restrict_pair_block (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (S : Finset ι) (i j : ι) :
    (((μ i).prod (μ j)).map (tagPair i j)).restrict (edgeSet S) =
      if i ≠ j ∨ i ∈ S then ((μ i).prod (μ j)).map (tagPair i j) else 0 := by
  have hm : Measurable (tagPair (Ω := Ω) i j) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  rw [Measure.restrict_map hm (edgeSet_measurable S)]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S
    · simp only [ne_eq, not_true_eq_false, hi, or_true, ↓reduceIte]
      congr 1
      apply Measure.restrict_eq_self_of_ae_mem
      have hne : ∀ᵐ z ∂(μ i).prod (μ i), z.1 ≠ z.2 := by
        rw [ae_iff]
        simpa only [not_not, Set.diagonal] using product_diagonal_null (μ i)
      filter_upwards [hne] with z hz
      exact ⟨fun h => hz (congrArg Prod.snd h), Or.inr hi⟩
    · simp [edgeSet, Adj, tagPair, hi]
  · have hpre : tagPair (Ω := Ω) i j ⁻¹' edgeSet S = Set.univ := by
      ext z
      simp only [Set.mem_preimage, edgeSet, Set.mem_ofPred_eq, tagPair, Adj, Set.mem_univ,
        iff_true]
      exact ⟨fun h => hij (congrArg Prod.fst h), Or.inl hij⟩
    simp [hij, hpre]
theorem demand_eq_restrict_product (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset ι) :
    demand μ a S = ((vertexMeasure μ a).prod (vertexMeasure μ a)).restrict (edgeSet S) := by
  unfold vertexMeasure
  rw [Measure.prod_sum_left]
  simp_rw [Measure.prod_sum_right, Measure.restrict_sum_of_countable, Measure.sum_fintype]
  unfold demand
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_prod_map (μ i) (μ j) (f := fun x => (i, x)) (g := fun x => (j, x))
      (measurable_const.prodMk measurable_id) (measurable_const.prodMk measurable_id)]
  change (if i ≠ j ∨ i ∈ S then
      ENNReal.ofReal (a i * a j) • ((μ i).prod (μ j)).map (tagPair i j) else 0) =
    ((ENNReal.ofReal (a i) * ENNReal.ofReal (a j)) •
      ((μ i).prod (μ j)).map (tagPair i j)).restrict (edgeSet S)
  rw [Measure.restrict_smul, restrict_pair_block]
  rw [ENNReal.ofReal_mul (ha i)]
  split_ifs <;> simp
end Erdos1017.PhysicalCellLift
end
end
-- PhysicalCellCollapse
section
noncomputable section
namespace Erdos1017.PhysicalCellLift
open MeasureTheory
open scoped BigOperators ENNReal
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def groupedMass (e : ι → κ) (a : ι → ℝ) (k : κ) : ℝ :=
  ∑ i, if e i = k then a i else 0
omit [Fintype κ] [DecidableEq ι] in
theorem groupedMass_nonneg (e : ι → κ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (k : κ) :
    0 ≤ groupedMass e a k := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact ha i
  · exact le_rfl
omit [DecidableEq ι] in
theorem weighted_group_sum {M : Type*} [AddCommMonoid M] [Module ℝ≥0∞ M]
    (e : ι → κ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (f : κ → M) :
    (∑ i, ENNReal.ofReal (a i) • f (e i)) = ∑ k, ENNReal.ofReal (groupedMass e a k) • f k := by
  have hsum (k : κ) : ENNReal.ofReal (groupedMass e a k) =
      ∑ i, if e i = k then ENNReal.ofReal (a i) else 0 := by
    rw [groupedMass, ENNReal.ofReal_sum_of_nonneg]
    · simp only [apply_ite, ENNReal.ofReal_zero]
    · intro i _
      split_ifs
      · exact ha i
      · exact le_rfl
  simp_rw [hsum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
variable [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSpace Ω]
def collapse (e : ι → κ) (x : ι × Ω) : κ × Ω := (e x.1, x.2)
omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem collapse_measurable (e : ι → κ) (he : Measurable e) :
    Measurable (collapse (Ω := Ω) e) := (he.comp measurable_fst).prodMk measurable_snd
omit [DecidableEq ι] in
theorem map_vertexMeasure (e : ι → κ) (he : Measurable e)
    (ν : Measure Ω) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (vertexMeasure (fun _ : ι => ν) a).map (collapse e) =
      vertexMeasure (fun _ : κ => ν) (groupedMass e a) := by
  have hm := collapse_measurable (Ω := Ω) e he
  simp only [vertexMeasure, Measure.sum_fintype, ← Measure.mapₗ_apply_of_measurable hm,
    map_sum, map_smul]
  have hterm (i : ι) : (Measure.mapₗ (collapse e)) (ν.map (fun x => (i, x))) =
      ν.map (fun x => (e i, x)) := by
    have hi : Measurable (fun x : Ω => (i, x)) := measurable_const.prodMk measurable_id
    rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_map hm hi]
    rfl
  simp_rw [hterm]
  exact weighted_group_sum e a ha (fun k => ν.map (fun x => (k, x)))
theorem demand_weighted (ν : Measure Ω) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset ι) :
    demand (fun _ : ι => ν) a S = ∑ i, ENNReal.ofReal (a i) •
      ∑ j, ENNReal.ofReal (a j) •
        (if i ≠ j ∨ i ∈ S then (ν.prod ν).map (tagPair i j) else 0) := by
  unfold demand
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_mul (ha i)]
  split_ifs <;> simp
theorem map_demand (e : ι → κ) (he : Measurable e)
    (ν : Measure Ω) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset ι) (T : Finset κ)
    (hblocks : ∀ i j, (i ≠ j ∨ i ∈ S) ↔ (e i ≠ e j ∨ e i ∈ T)) :
    (demand (fun _ : ι => ν) a S).map (Prod.map (collapse e) (collapse e)) =
      demand (fun _ : κ => ν) (groupedMass e a) T := by
  have hm := (collapse_measurable (Ω := Ω) e he).prodMap (collapse_measurable (Ω := Ω) e he)
  rw [demand_weighted ν a ha S, demand_weighted ν _ (groupedMass_nonneg e a ha) T]
  simp only [← Measure.mapₗ_apply_of_measurable hm, map_sum, map_smul]
  have hterm (i j : ι) :
      Measure.mapₗ (Prod.map (collapse e) (collapse e))
        (if i ≠ j ∨ i ∈ S then (ν.prod ν).map (tagPair i j) else 0) =
      if e i ≠ e j ∨ e i ∈ T then (ν.prod ν).map (tagPair (e i) (e j)) else 0 := by
    simp only [hblocks]
    split_ifs
    · have ht : Measurable (tagPair (Ω := Ω) i j) :=
        (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
      rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_map hm ht]
      rfl
    · exact map_zero _
  simp_rw [hterm]
  have hrow (i : ι) :
      (∑ j, ENNReal.ofReal (a j) •
        (if e i ≠ e j ∨ e i ∈ T then (ν.prod ν).map (tagPair (e i) (e j)) else 0)) =
      ∑ l, ENNReal.ofReal (groupedMass e a l) •
        (if e i ≠ l ∨ e i ∈ T then (ν.prod ν).map (tagPair (e i) l) else 0) :=
    weighted_group_sum e a ha (fun l =>
      if e i ≠ l ∨ e i ∈ T then (ν.prod ν).map (tagPair (e i) l) else 0)
  simp_rw [hrow]
  exact weighted_group_sum e a ha (fun k => ∑ l, ENNReal.ofReal (groupedMass e a l) •
    (if k ≠ l ∨ k ∈ T then (ν.prod ν).map (tagPair k l) else 0))
omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [MeasurableSpace ι] [MeasurableSpace κ] in
theorem law_pairwise_distinct [MeasurableEq Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (w : Multipartite.Selection ι → ℝ) (X : Multipartite.Selection ι) :
    ∀ᵐ x ∂law (fun _ : ι => ν) w X, ∀ i j, i ≠ j → x i ≠ x j := by
  have hpi : ∀ᵐ x ∂Measure.pi (fun _ : ι => ν), ∀ i j, i ≠ j → x i ≠ x j := by
    simp only [ae_all_iff]
    intro i j hij
    have hm : Measurable (fun x : ι → Ω => (x i, x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have h := congrArg (fun μ : Measure (Ω × Ω) => μ (Set.diagonal Ω))
      (pair_map (fun _ : ι => ν) i j hij)
    rw [Measure.map_apply hm measurableSet_diagonal, product_diagonal_null ν] at h
    rw [ae_iff]
    simpa only [not_not, Set.diagonal, Set.preimage_ofPred_eq] using h
  exact (Measure.absolutelyContinuous_rfl.smul_left (ENNReal.ofReal (w X))) hpi
omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [MeasurableSpace ι] [MeasurableSpace κ] in
theorem collapsed_selected_clique [MeasurableEq Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (w : Multipartite.Selection ι → ℝ) (X : Multipartite.Selection ι)
    (e : ι → κ) (T : Finset κ)
    (hblocks : ∀ i j, i ≠ j → e i ≠ e j ∨ e i ∈ T) :
    ∀ᵐ x ∂law (fun _ : ι => ν) w X, ∀ i j, i ≠ j → X i = true → X j = true →
      Adj T (e i, x i) (e j, x j) := by
  filter_upwards [law_pairwise_distinct ν w X] with x hx
  intro i j hij _ _
  exact ⟨fun h => hx i j hij (congrArg Prod.snd h), hblocks i j hij⟩
def TransportedFeasible (ν : Measure Ω) (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ)
    (S : Finset ι) (e : ι → κ) (T : Finset κ) : Prop :=
  (∀ X, ¬Multipartite.Nontrivial X → law (fun _ : ι => ν) w X = 0) ∧
    (∀ X, ∀ᵐ x ∂law (fun _ : ι => ν) w X,
      ∀ i j, i ≠ j → X i = true → X j = true → Adj T (e i, x i) (e j, x j)) ∧
    (∀ i ∈ S, ∀ᵐ z ∂repair (fun _ : ι => ν) a i, Adj T (e i, z.1) (e i, z.2)) ∧
    (occupation (fun _ : ι => ν) a w S).map (Prod.map (collapse e) (collapse e)) =
      demand (fun _ : κ => ν) (groupedMass e a) T
theorem transported_feasible [MeasurableEq Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (w : Multipartite.Selection ι → ℝ)
    (hw : Multipartite.PrimalFeasible a w) (S : Finset ι) (e : ι → κ) (he : Measurable e)
    (T : Finset κ) (hblocks : ∀ i j, (i ≠ j ∨ i ∈ S) ↔ (e i ≠ e j ∨ e i ∈ T)) :
    TransportedFeasible ν a w S e T := by
  refine ⟨law_trivial _ a w hw, ?_, ?_, ?_⟩
  · intro X
    exact collapsed_selected_clique ν w X e T (fun i j hij => (hblocks i j).mp (Or.inl hij))
  · intro i hi
    have heT : e i ∈ T := by simpa using (hblocks i i).mp (Or.inr hi)
    have hne : ∀ᵐ z ∂repair (fun _ : ι => ν) a i, z.1 ≠ z.2 := by
      rw [ae_iff]
      simp only [not_not]
      change (ENNReal.ofReal (a i ^ 2 / 2) • ν.prod ν) (Set.diagonal Ω) = 0
      rw [Measure.smul_apply, product_diagonal_null ν, smul_zero]
    filter_upwards [hne] with z hz
    exact ⟨fun h => hz (congrArg Prod.snd h), Or.inr heT⟩
  · rw [occupation_eq_demand _ a w hw S, map_demand e he ν a ha S T hblocks]
end Erdos1017.PhysicalCellLift
end
end
-- DustCommonRealization
section
noncomputable section
namespace Erdos1017.DustCommonRealization
open MeasureTheory PhysicalCellLift
open scoped BigOperators
abbrev Label (m : ℕ) := Option (Fin m) ⊕ Unit
scoped instance finiteOption (k : ℕ) : MeasurableSpace (Option (Fin k)) := ⊤
scoped instance finiteLabel (m : ℕ) : MeasurableSpace (Label m) := ⊤
def masses {m : ℕ} (p : Fin m → ℝ) (s : ℝ) : Label m → ℝ :=
  Sum.elim (Multipartite.anchorMasses p) (fun _ => s)
def merge (m n : ℕ) : Option (Fin (m + n)) → Label m
  | none => .inl none
  | some i => Fin.addCases (fun j => .inl (some j)) (fun _ => .inr ()) i
theorem merge_anchor (m n : ℕ) : merge m n none = .inl none := rfl
theorem merge_head (m n : ℕ) (i : Fin m) : merge m n (some (Fin.castAdd n i)) = .inl (some i) := by
  simp [merge]
theorem merge_cell (m n : ℕ) (i : Fin n) : merge m n (some (Fin.natAdd m i)) = .inr () := by
  simp [merge]
theorem merge_blocks (m n : ℕ) (i j : Option (Fin (m + n))) :
    (i ≠ j ∨ i ∈ (DustPaddedCells.cells m n).image some) ↔
      (merge m n i ≠ merge m n j ∨ merge m n i ∈ ({.inr ()} : Finset (Label m))) := by
  cases i with
  | none =>
    cases j with
    | none => simp [merge]
    | some j =>
      induction j using Fin.addCases <;> simp [merge_head, merge_cell, merge_anchor]
  | some i =>
    induction i using Fin.addCases with
    | left i =>
      cases j with
      | none => simp [merge_head, merge_anchor]
      | some j =>
        induction j using Fin.addCases with
        | left j => simp [merge_head, DustPaddedCells.castAdd_not_mem_cells]
        | right j =>
          have hne : Fin.castAdd n i ≠ Fin.natAdd m j := by
            intro h
            exact DustPaddedCells.castAdd_not_mem_cells m n i
              (h ▸ DustPaddedCells.natAdd_mem_cells m n j)
          simp [merge_head, merge_cell, hne]
    | right i => simp [merge_cell, DustPaddedCells.natAdd_mem_cells]
theorem grouped_masses {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) (hn : 0 < n) :
    groupedMass (merge m n) (Multipartite.anchorMasses (DustPaddedCells.target p s n)) = masses p s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext k
  rcases k with h | u
  · cases h with
    | none =>
      simp [groupedMass, Fin.sum_univ_add, merge_head, merge_cell, merge_anchor,
        masses, Multipartite.anchorMasses]
    | some i =>
      simp [groupedMass, Fin.sum_univ_add, merge_head, merge_cell, merge_anchor,
        DustPaddedCells.target_head, masses, Multipartite.anchorMasses]
  · cases u
    simp [groupedMass, Fin.sum_univ_add, merge_head, merge_cell, merge_anchor,
      DustPaddedCells.target_cell, masses, Multipartite.anchorMasses]
    field_simp
theorem map_vertices {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) (ν : Measure Ω) :
    (vertexMeasure (fun _ : Option (Fin (m + n)) => ν)
      (Multipartite.anchorMasses (DustPaddedCells.target p s n))).map (collapse (merge m n)) =
      vertexMeasure (fun _ : Label m => ν) (masses p s) := by
  have ha : ∀ i, 0 ≤ Multipartite.anchorMasses (DustPaddedCells.target p s n) i := by
    intro i
    cases i with
    | none => norm_num [Multipartite.anchorMasses]
    | some i => exact (DustPaddedCells.target_cube p hp s hs n hn hsn i).1
  rw [map_vertexMeasure (merge m n) (measurable_of_countable _) ν _ ha, grouped_masses p s n hn]
theorem exists_fixed_partition {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ w : Multipartite.Selection (Option (Fin (m + n))) → ℝ,
      TransportedFeasible ν (Multipartite.anchorMasses (DustPaddedCells.target p s n)) w
        ((DustPaddedCells.cells m n).image some) (merge m n) {.inr ()} ∧
      (occupation (fun _ : Option (Fin (m + n)) => ν)
        (Multipartite.anchorMasses (DustPaddedCells.target p s n)) w
        ((DustPaddedCells.cells m n).image some)).map
          (Prod.map (collapse (merge m n)) (collapse (merge m n))) =
        ((vertexMeasure (fun _ : Label m => ν) (masses p s)).prod
          (vertexMeasure (fun _ : Label m => ν) (masses p s))).restrict (edgeSet {.inr ()}) ∧
      cost (fun _ : Option (Fin (m + n)) => ν)
        (Multipartite.anchorMasses (DustPaddedCells.target p s n)) w
        ((DustPaddedCells.cells m n).image some) ≤ MultipartiteDust.value p s + s ^ 2 / (n : ℝ) := by
  obtain ⟨w, hw, _, hcost⟩ := DustPaddedCells.exists_physical_lift p hp s hs n hn hsn
    (fun _ => ν)
  have ha : ∀ i, 0 ≤ Multipartite.anchorMasses (DustPaddedCells.target p s n) i := by
    intro i
    cases i with
    | none => norm_num [Multipartite.anchorMasses]
    | some i => exact (DustPaddedCells.target_cube p hp s hs n hn hsn i).1
  have hfeasible := transported_feasible ν _ ha w hw ((DustPaddedCells.cells m n).image some)
    (merge m n) (measurable_of_countable _) {.inr ()} (merge_blocks m n)
  refine ⟨w, hfeasible, ?_, hcost⟩
  have hbalance := hfeasible.2.2.2
  rw [grouped_masses p s n hn] at hbalance
  rw [hbalance, demand_eq_restrict_product]
  intro i
  rcases i with h | u
  · cases h with
    | none => norm_num [masses, Multipartite.anchorMasses]
    | some i => exact (hp i).1
  · exact hs
end Erdos1017.DustCommonRealization
end
end
-- MultipartiteCountableMeasure
section
noncomputable section
namespace Erdos1017.MultipartiteCountableMeasure
open MeasureTheory
open scoped BigOperators ENNReal
abbrev Label := Option ℕ ⊕ Unit
local instance : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω]
def component (ν : Measure Ω) (i : Label) : Measure (Label × Ω) :=
  ν.map (fun x => (i, x))
def headMeasure (ν : Measure Ω) (p : ℕ → ℝ) (i : ℕ) : Measure (Label × Ω) :=
  ENNReal.ofReal (p i) • component ν (.inl (some i))
def vertexMeasure (ν : Measure Ω) (p : ℕ → ℝ) (s : ℝ) : Measure (Label × Ω) :=
  component ν (.inl none) + ENNReal.ofReal s • component ν (.inr ()) + Measure.sum (headMeasure ν p)
def prefixMeasure (ν : Measure Ω) (p : ℕ → ℝ) (s : ℝ) (n : ℕ) : Measure (Label × Ω) :=
  component ν (.inl none) + ENNReal.ofReal s • component ν (.inr ()) +
    ∑ i ∈ Finset.range n, headMeasure ν p i
def tailMeasure (ν : Measure Ω) (p : ℕ → ℝ) (n : ℕ) : Measure (Label × Ω) :=
  Measure.sum (fun i => if n ≤ i then headMeasure ν p i else 0)
theorem component_univ (ν : Measure Ω) [IsProbabilityMeasure ν] (i : Label) :
    component ν i Set.univ = 1 := by
  simp [component]
theorem headMeasure_univ (ν : Measure Ω) [IsProbabilityMeasure ν] (p : ℕ → ℝ) (i : ℕ) :
    headMeasure ν p i Set.univ = ENNReal.ofReal (p i) := by
  simp [headMeasure, component_univ]
theorem vertexMeasure_eq_prefix_add_tail (ν : Measure Ω) (p : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    vertexMeasure ν p s = prefixMeasure ν p s n + tailMeasure ν p n := by
  have hsplit : Measure.sum (headMeasure ν p) =
      (∑ i ∈ Finset.range n, headMeasure ν p i) + tailMeasure ν p n := by
    ext E hE
    simp only [Measure.sum_apply _ hE, Measure.add_apply, Measure.finsetSum_apply, tailMeasure]
    have hsmall : (∑' i, if i < n then headMeasure ν p i E else 0) =
        ∑ i ∈ Finset.range n, headMeasure ν p i E := by
      rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
        simp only [Finset.mem_range] at hi
        simp [hi])]
      exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
    rw [← hsmall, ← ENNReal.tsum_add]
    apply tsum_congr
    intro i
    by_cases hi : i < n
    · simp [hi, Nat.not_le_of_lt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  unfold vertexMeasure prefixMeasure
  rw [hsplit]
  ac_rfl
theorem vertexMeasure_finite (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hsum : Summable p) (s : ℝ) : IsFiniteMeasure (vertexMeasure ν p s) := by
  constructor
  simp only [vertexMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    component_univ, mul_one, Measure.sum_apply _ MeasurableSet.univ, headMeasure_univ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.ofReal_lt_top⟩,
    hsum.tsum_ofReal_lt_top⟩
theorem prefixMeasure_finite (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hsum : Summable p) (s : ℝ) (n : ℕ) :
    IsFiniteMeasure (prefixMeasure ν p s n) := by
  have := vertexMeasure_finite ν p hsum s
  apply isFiniteMeasure_of_le (vertexMeasure ν p s)
  rw [vertexMeasure_eq_prefix_add_tail ν p s n]
  intro E
  exact le_self_add
theorem tailMeasure_finite (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hsum : Summable p) (n : ℕ) : IsFiniteMeasure (tailMeasure ν p n) := by
  have := vertexMeasure_finite ν p hsum 0
  apply isFiniteMeasure_of_le (vertexMeasure ν p 0)
  rw [vertexMeasure_eq_prefix_add_tail ν p 0 n]
  intro E
  exact le_add_self
theorem vertexMeasure_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) :
    (vertexMeasure ν p s).real Set.univ = 1 + s + ∑' i, p i := by
  simp only [measureReal_def, vertexMeasure, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, component_univ, mul_one, Measure.sum_apply _ MeasurableSet.univ,
    headMeasure_univ, ← ENNReal.ofReal_tsum_of_nonneg hp hsum]
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (by norm_num) ENNReal.ofReal_ne_top]
  simp [hs, tsum_nonneg hp]
theorem prefixMeasure_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (prefixMeasure ν p s n).real Set.univ = 1 + s + ∑ i ∈ Finset.range n, p i := by
  simp only [measureReal_def, prefixMeasure, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, component_univ, mul_one, Measure.finsetSum_apply, headMeasure_univ]
  rw [ENNReal.toReal_add (by finiteness) (by simp),
    ENNReal.toReal_add (by norm_num) ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  simp [hs, hp]
theorem tailMeasure_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (n : ℕ) :
    (tailMeasure ν p n).real Set.univ = (∑' i, p i) - ∑ i ∈ Finset.range n, p i := by
  have := prefixMeasure_finite ν p hsum 0 n
  have := tailMeasure_finite ν p hsum n
  have h := congrArg (fun μ : Measure (Label × Ω) => μ.real Set.univ)
    (vertexMeasure_eq_prefix_add_tail ν p 0 n)
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    vertexMeasure_mass ν p hp hsum 0 le_rfl, prefixMeasure_mass ν p hp 0 le_rfl n] at h
  linarith
theorem tailMeasure_mass_tendsto_zero (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) :
    Filter.Tendsto (fun n => (tailMeasure ν p n).real Set.univ) Filter.atTop (nhds 0) := by
  simp_rw [tailMeasure_mass ν p hp hsum]
  simpa using (tendsto_const_nhds (x := ∑' i, p i)).sub hsum.hasSum.tendsto_sum_nat
end Erdos1017.MultipartiteCountableMeasure
end
end
-- PhysicalLabelCounts
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.PhysicalPrimal
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
def labelCount (label : ι → κ) (a : κ) : ℕ := ∑ i, if label i = a then 1 else 0
theorem sum_by_label (label : ι → κ) (f : κ → ℝ) :
    (∑ i, f (label i)) = ∑ a, (labelCount label a : ℝ) * f a := by
  simp only [labelCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp
theorem sum_pairs_by_label (label : ι → κ) (K : κ → κ → ℝ) :
    (∑ i, ∑ j, K (label i) (label j)) =
      ∑ a, ∑ b, K a b * (labelCount label a : ℝ) * (labelCount label b : ℝ) := by
  have hinner (i : ι) := sum_by_label label (K (label i))
  simp_rw [hinner]
  rw [sum_by_label label (fun a => ∑ b, (labelCount label b : ℝ) * K a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring
theorem charge_by_label {n : ℕ} (label : Fin n → κ) (K : κ → κ → ℝ) :
    charge (fun z : κ × κ => K z.1 z.2) label =
      ((∑ a, ∑ b, K a b * (labelCount label a : ℝ) * (labelCount label b : ℝ)) -
        ∑ a, K a a * (labelCount label a : ℝ)) / 2 := by
  classical
  have hpair : (∑ ij : PairIndex n, K (label ij.val.1) (label ij.val.2)) =
      ∑ i, ∑ j, if i ≠ j then K (label i) (label j) else 0 := by
    rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
      if ij.1 ≠ ij.2 then K (label ij.1) (label ij.2) else 0)]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype
      (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2))
      (by simp) (fun ij => K (label ij.1) (label ij.2))).symm
  have hterm (i j : Fin n) : (if i ≠ j then K (label i) (label j) else 0) =
      K (label i) (label j) - if i = j then K (label i) (label j) else 0 := by
    by_cases h : i = j <;> simp [h]
  unfold charge
  rw [hpair]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_pairs_by_label, sum_by_label label (fun a => K a a)]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  ring
omit [Fintype κ] in
theorem labelCount_le_one (label : ι → κ) (a : κ)
    (hinj : ∀ i j, label i = a → label j = a → i = j) : labelCount label a ≤ 1 := by
  classical
  have hcount : labelCount label a = (Finset.univ.filter (fun i => label i = a)).card := by
    simp only [labelCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcount, Finset.card_le_one]
  intro i hi j hj
  exact hinj i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
end Erdos1017.PhysicalPrimal
end
end
-- DustPhysicalKernel
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.DustCommonRealization
def kernel {m : ℕ} (C : MultipartiteDust.Coefficients m) : Label m → Label m → ℝ
  | .inl i, .inl j => (Multipartite.anchorDual (DustCellRestriction.headDual C)).beta i j
  | .inl none, .inr _ => MultipartiteDust.linear C
  | .inr _, .inl none => MultipartiteDust.linear C
  | .inl (some i), .inr _ => -MultipartiteDust.incident C i
  | .inr _, .inl (some i) => -MultipartiteDust.incident C i
  | .inr _, .inr _ => -MultipartiteDust.penalty C
theorem kernel_symm {m : ℕ} (C : MultipartiteDust.Coefficients m) (i j : Label m) :
    kernel C i j = kernel C j i := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (Multipartite.anchorDual (DustCellRestriction.headDual C)).beta_symm i j
    | inr j => cases i <;> rfl
  | inr i =>
    cases j with
    | inl j => cases j <;> rfl
    | inr j => rfl
theorem kernel_weighted_sum {m : ℕ} (C : MultipartiteDust.Coefficients m)
    (p : Fin m → ℝ) (s r : ℝ) :
    (∑ a, ∑ b, kernel C a b *
      (Sum.elim (Option.elim' r p) (fun _ => s) a) *
      (Sum.elim (Option.elim' r p) (fun _ => s) b)) / 2 =
      r * ((∑ i, MultipartiteDust.head C i * p i) + MultipartiteDust.linear C * s) -
      (∑ i, ∑ j, MultipartiteDust.pair C i j * (if i < j then 1 else 0) * p i * p j) -
      (∑ i, MultipartiteDust.incident C i * p i * s) - MultipartiteDust.penalty C * s ^ 2 / 2 := by
  have hhead := DustCellRestriction.headDual_objective C p
  unfold Selector.objective MultipartiteDust.objective at hhead
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, sub_zero] at hhead
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique,
    kernel, Multipartite.anchorDual, Sum.elim_inl, Sum.elim_inr, Option.elim',
    zero_mul, zero_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul]
  have hlin₁ : (∑ i, (DustCellRestriction.headDual C).alpha i * p i * r) =
      r * ∑ i, MultipartiteDust.head C i * p i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change MultipartiteDust.head C i * p i * r = _
    ring
  have hlin₂ : (∑ i, (DustCellRestriction.headDual C).alpha i * r * p i) =
      r * ∑ i, MultipartiteDust.head C i * p i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change MultipartiteDust.head C i * r * p i = _
    ring
  have hinc : (∑ i, MultipartiteDust.incident C i * s * p i) =
      ∑ i, MultipartiteDust.incident C i * p i * s := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpair : (∑ i, ∑ j, (DustCellRestriction.headDual C).beta i j * p i * p j) =
      ∑ i, ∑ j, (DustCellRestriction.headDual C).beta i j * (p i * p j) := by
    simp only [mul_assoc]
  rw [hlin₁, hlin₂, hinc, hpair]
  simp only [show (DustCellRestriction.headDual C).alpha = MultipartiteDust.head C from rfl] at hhead
  nlinarith [hhead]
theorem kernel_charge_by_counts {m n : ℕ} (C : MultipartiteDust.Coefficients m)
    (label : Fin n → Label m) :
    let p := fun i => (PhysicalPrimal.labelCount label (.inl (some i)) : ℝ)
    let k := PhysicalPrimal.labelCount label (.inr ())
    let r := (PhysicalPrimal.labelCount label (.inl none) : ℝ)
    PhysicalPrimal.charge (fun z => kernel C z.1 z.2) label =
      r * ((∑ i, MultipartiteDust.head C i * p i) + MultipartiteDust.linear C * k) -
      (∑ i, ∑ j, MultipartiteDust.pair C i j * (if i < j then 1 else 0) * p i * p j) -
      (∑ i, MultipartiteDust.incident C i * p i * k) -
      MultipartiteDust.penalty C * k * ((k : ℝ) - 1) / 2 := by
  dsimp only
  let p := fun i => (PhysicalPrimal.labelCount label (.inl (some i)) : ℝ)
  let k := PhysicalPrimal.labelCount label (.inr ())
  let r := (PhysicalPrimal.labelCount label (.inl none) : ℝ)
  have hw : Sum.elim (Option.elim' r p) (fun _ => (k : ℝ)) =
      fun a => (PhysicalPrimal.labelCount label a : ℝ) := by
    funext a
    cases a with
    | inl a => cases a <;> rfl
    | inr a => cases a; rfl
  have hsum := kernel_weighted_sum C p k r
  rw [hw] at hsum
  have hdiag : (∑ a, kernel C a a * (PhysicalPrimal.labelCount label a : ℝ)) =
      -MultipartiteDust.penalty C * k := by
    simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique,
      kernel, Multipartite.anchorDual, (DustCellRestriction.headDual C).beta_diag,
      zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  rw [PhysicalPrimal.charge_by_label, hdiag]
  dsimp only [p, k, r] at hsum
  dsimp only [k]
  nlinarith [hsum]
theorem kernel_charge_le_one {m n : ℕ} (C : MultipartiteDust.Coefficients m)
    (hC : C ∈ MultipartiteDust.feasible m) (label : Fin n → Label m)
    (hindependent : ∀ a : Option (Fin m), ∀ i j,
      label i = .inl a → label j = .inl a → i = j) :
    PhysicalPrimal.charge (fun z => kernel C z.1 z.2) label ≤ 1 := by
  let X : Selector.Selection m := fun i =>
    decide (PhysicalPrimal.labelCount label (.inl (some i)) = 1)
  let k := PhysicalPrimal.labelCount label (.inr ())
  have hcount (a : Option (Fin m)) : PhysicalPrimal.labelCount label (.inl a) ≤ 1 :=
    PhysicalPrimal.labelCount_le_one label (.inl a) (hindependent a)
  have hbit (i : Fin m) : Selector.bit (X i) =
      (PhysicalPrimal.labelCount label (.inl (some i)) : ℝ) := by
    have hi := hcount (some i)
    have hz : PhysicalPrimal.labelCount label (.inl (some i)) = 0 ∨
        PhysicalPrimal.labelCount label (.inl (some i)) = 1 := by omega
    rcases hz with hz | hz <;> simp [X, Selector.bit, hz]
  have hr : (PhysicalPrimal.labelCount label (.inl none) : ℝ) ≤ 1 := by
    exact_mod_cast hcount none
  have hnonneg : 0 ≤ (∑ i, MultipartiteDust.head C i * Selector.bit (X i)) +
      MultipartiteDust.linear C * k := by
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (hC.1.1 (.inl i))
      rw [hbit]
      positivity
    · exact mul_nonneg (hC.1.1 (.inr (.inr (.inr false)))) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hr hnonneg
  have heq := kernel_charge_by_counts C label
  dsimp only at heq
  simp_rw [← hbit] at heq
  have htest := hC.2 X k
  unfold MultipartiteDust.charge at htest
  simp_rw [← Finset.sum_mul] at heq
  dsimp only [k] at htest hnonneg hmul
  nlinarith [heq]
theorem physical_clique_test {Ω : Type*} {m n : ℕ}
    (C : MultipartiteDust.Coefficients m) (hC : C ∈ MultipartiteDust.feasible m)
    (v : Fin n → Label m × Ω)
    (hv : ∀ i j, i ≠ j → PhysicalCellLift.Adj ({Sum.inr ()} : Finset (Label m)) (v i) (v j)) :
    PhysicalPrimal.charge (fun z => kernel C z.1.1 z.2.1) v ≤ 1 := by
  apply kernel_charge_le_one C hC (fun i => (v i).1)
  intro a i j hi hj
  by_contra hij
  have h := (hv i j hij).2
  simp [hi, hj] at h
end Erdos1017.DustCommonRealization
end
end
-- DustPhysicalDuality
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1017.DustCommonRealization
variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
def physicalKernel (C : MultipartiteDust.Coefficients m) (z : (Label m × Ω) × (Label m × Ω)) : ℝ :=
  kernel C z.1.1 z.2.1
theorem physicalKernel_measurable (C : MultipartiteDust.Coefficients m) :
    Measurable (physicalKernel (Ω := Ω) C) := by
  have h : Measurable (fun z : Label m × Label m => kernel C z.1 z.2) :=
    measurable_of_countable _
  exact h.comp (measurable_fst.fst.prodMk measurable_snd.fst)
theorem integral_physicalKernel (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s)
    (C : MultipartiteDust.Coefficients m) :
    Integrable (physicalKernel C) (PhysicalCellLift.demand (fun _ => ν) (masses p s) {.inr ()}) ∧
      (∫ z, physicalKernel C z ∂PhysicalCellLift.demand (fun _ => ν) (masses p s) {.inr ()}) / 2 =
        MultipartiteDust.objective p s C := by
  classical
  let Y := physicalKernel (Ω := Ω) C
  let a := masses p s
  have ha (i : Label m) : 0 ≤ a i := by
    cases i with
    | inl i => cases i <;> simp [a, masses, Multipartite.anchorMasses, Option.elim', hp]
    | inr i => exact hs
  have hm (i j : Label m) : Measurable (PhysicalCellLift.tagPair (Ω := Ω) i j) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hi (i j : Label m) : Integrable Y ((ν.prod ν).map (PhysicalCellLift.tagPair i j)) := by
    apply (integrable_map_measure (physicalKernel_measurable C).aestronglyMeasurable
      (hm i j).aemeasurable).mpr
    exact integrable_const (kernel C i j)
  have hv (i j : Label m) :
      (∫ z, Y z ∂(ν.prod ν).map (PhysicalCellLift.tagPair i j)) = kernel C i j := by
    rw [integral_map (hm i j).aemeasurable (hi i j).aestronglyMeasurable]
    exact integral_const (kernel C i j) |>.trans (by simp)
  let block (i j : Label m) : Measure ((Label m × Ω) × (Label m × Ω)) :=
    if i ≠ j ∨ i ∈ ({.inr ()} : Finset (Label m)) then
      ENNReal.ofReal (a i * a j) • ((ν.prod ν).map (PhysicalCellLift.tagPair i j)) else 0
  have hb (i j : Label m) : Integrable Y (block i j) := by
    dsimp only [block]
    split_ifs
    · exact (hi i j).smul_measure ENNReal.ofReal_ne_top
    · exact integrable_zero_measure
  have hsum : Integrable Y (∑ i, ∑ j, block i j) := by
    apply integrable_finsetSum_measure.mpr
    intro i _
    exact integrable_finsetSum_measure.mpr (fun j _ => hb i j)
  have hblock (i j : Label m) : (∫ z, Y z ∂block i j) = kernel C i j * a i * a j := by
    dsimp only [block]
    split_ifs with h
    · rw [integral_smul_measure, hv, ENNReal.toReal_ofReal (mul_nonneg (ha i) (ha j))]
      simp only [smul_eq_mul]
      ring
    · have hij : i = j := by simpa using not_or.mp h |>.1
      subst j
      have hn := (not_or.mp h).2
      cases i with
      | inl i => cases i <;> simp [kernel, Multipartite.anchorDual, DustCellRestriction.headDual]
      | inr i => exact False.elim (hn (by cases i; simp))
  refine ⟨hsum, ?_⟩
  change (∫ z, Y z ∂∑ i, ∑ j, block i j) / 2 = _
  rw [integral_finsetSum_measure (fun i _ =>
    integrable_finsetSum_measure.mpr (fun j _ => hb i j))]
  simp_rw [integral_finsetSum_measure (fun j _ => hb _ j), hblock]
  have h := kernel_weighted_sum C p s 1
  simpa [a, masses, Multipartite.anchorMasses, MultipartiteDust.objective] using h
theorem objective_le_physical_cost (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s)
    (C : MultipartiteDust.Coefficients m) (hC : C ∈ MultipartiteDust.feasible m)
    (μ : PhysicalPrimal.Laws (Label m × Ω)) [∀ n, IsFiniteMeasure (μ n)]
    (hμ : PhysicalPrimal.Feasible
      (PhysicalCellLift.Adj ({.inr ()} : Finset (Label m)))
      (PhysicalCellLift.demand (fun _ => ν) (masses p s) {.inr ()}) μ) :
    MultipartiteDust.objective p s C ≤ PhysicalPrimal.cost μ := by
  classical
  let demand := PhysicalCellLift.demand (fun _ : Label m => ν) (masses p s) {.inr ()}
  have hb (i j : Label m) : IsFiniteMeasure
      (if i ≠ j ∨ i ∈ ({.inr ()} : Finset (Label m)) then
        ENNReal.ofReal (masses p s i * masses p s j) •
          (ν.prod ν).map (PhysicalCellLift.tagPair i j) else 0) := by
    split_ifs
    · exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    · infer_instance
  have : IsFiniteMeasure demand := by
    dsimp only [demand, PhysicalCellLift.demand]
    infer_instance
  have h := integral_physicalKernel ν p hp s hs C
  rw [← h.2]
  apply PhysicalPrimal.weak_duality_of_clique_tests μ
    (PhysicalCellLift.Adj ({.inr ()} : Finset (Label m))) (physicalKernel C) demand hμ h.1
  intro n v hv
  exact physical_clique_test C hC v hv
theorem value_le_physical_cost (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s)
    (μ : PhysicalPrimal.Laws (Label m × Ω)) [∀ n, IsFiniteMeasure (μ n)]
    (hμ : PhysicalPrimal.Feasible
      (PhysicalCellLift.Adj ({.inr ()} : Finset (Label m)))
      (PhysicalCellLift.demand (fun _ => ν) (masses p s) {.inr ()}) μ) :
    MultipartiteDust.value p s ≤ PhysicalPrimal.cost μ := by
  obtain ⟨C, hC, heq⟩ := MultipartiteDust.exists_value_eq p s
  rw [heq]
  exact objective_le_physical_cost ν p hp s hs C hC μ hμ
theorem value_le_restricted_physical_cost [MeasurableEq Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s)
    (μ : PhysicalPrimal.Laws (Label m × Ω)) [∀ n, IsFiniteMeasure (μ n)]
    (hμ : PhysicalPrimal.Feasible
      (PhysicalCellLift.Adj ({.inr ()} : Finset (Label m)))
      (((PhysicalCellLift.vertexMeasure (fun _ => ν) (masses p s)).prod
        (PhysicalCellLift.vertexMeasure (fun _ => ν) (masses p s))).restrict
        (PhysicalCellLift.edgeSet ({.inr ()} : Finset (Label m)))) μ) :
    MultipartiteDust.value p s ≤ PhysicalPrimal.cost μ := by
  have ha (i : Label m) : 0 ≤ masses p s i := by
    cases i with
    | inl i => cases i <;> simp [masses, Multipartite.anchorMasses, Option.elim', hp]
    | inr i => exact hs
  apply value_le_physical_cost ν p hp s hs μ
  rwa [PhysicalCellLift.demand_eq_restrict_product (fun _ => ν) (masses p s) ha]
end Erdos1017.DustCommonRealization
end
end
