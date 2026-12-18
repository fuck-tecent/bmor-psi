import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P009

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
noncomputable def hjLetter (β : ℝ) : ℤ := ⌈β⌉
noncomputable def hjRotate (β : ℝ) : ℝ := ((hjLetter β : ℝ) - β)⁻¹
theorem hjLetter_sub_pos {β : ℝ} (hβ : Irrational β) : 0 < (hjLetter β : ℝ) - β := by
  apply sub_pos.mpr
  exact lt_of_le_of_ne (Int.le_ceil β) (hβ.ne_int _)
theorem hjLetter_sub_lt_one (β : ℝ) : (hjLetter β : ℝ) - β < 1 := by
  have := Int.ceil_lt_add_one β
  dsimp [hjLetter] at *
  linarith
theorem one_lt_hjRotate {β : ℝ} (hβ : Irrational β) : 1 < hjRotate β := by
  rw [hjRotate, one_lt_inv₀ (hjLetter_sub_pos hβ)]
  exact hjLetter_sub_lt_one β
theorem irrational_hjRotate {β : ℝ} (hβ : Irrational β) : Irrational (hjRotate β) := by
  rw [hjRotate, irrational_inv_iff, irrational_intCast_sub_iff]
  exact hβ
theorem two_le_hjLetter {β : ℝ} (hβ : 1 < β) : 2 ≤ hjLetter β := by
  rw [show (2 : ℤ) = 1 + 1 by rfl, Int.add_one_le_iff]
  change 1 < ⌈β⌉
  exact Int.lt_ceil.mpr (by simpa using hβ)
theorem hjRotate_add_intCast (β : ℝ) (k : ℤ) : hjRotate (β + k) = hjRotate β := by
  unfold hjRotate hjLetter
  rw [Int.ceil_add_intCast]
  push_cast
  ring_nf
noncomputable def hjPeriod (β : ℝ) (n : ℕ) : ℝ := hjRotate^[n] β
@[simp] theorem hjPeriod_zero (β : ℝ) : hjPeriod β 0 = β := rfl
theorem hjPeriod_succ_left (β : ℝ) (n : ℕ) : hjPeriod β (n + 1) = hjPeriod (hjRotate β) n :=
  Function.iterate_succ_apply _ _ _
theorem hjPeriod_succ (β : ℝ) (n : ℕ) : hjPeriod β (n + 1) = hjRotate (hjPeriod β n) :=
  Function.iterate_succ_apply' _ _ _
theorem hjPeriod_add (β : ℝ) (m n : ℕ) : hjPeriod β (m + n) = hjPeriod (hjPeriod β m) n := by
  rw [hjPeriod, hjPeriod, hjPeriod, Nat.add_comm, Function.iterate_add_apply]
theorem irrational_hjPeriod {β : ℝ} (hβ : Irrational β) (n : ℕ) : Irrational (hjPeriod β n) := by
  induction n generalizing β with
  | zero => exact hβ
  | succ n ih =>
      rw [hjPeriod_succ_left]
      exact ih (irrational_hjRotate hβ)
theorem one_lt_hjPeriod_succ {β : ℝ} (hβ : Irrational β) (n : ℕ) : 1 < hjPeriod β (n + 1) := by
  rw [hjPeriod_succ]
  exact one_lt_hjRotate (irrational_hjPeriod hβ n)
theorem one_lt_hjPeriod {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β) (n : ℕ) :
    1 < hjPeriod β n := by
  cases n with
  | zero => exact hβ1
  | succ n => exact one_lt_hjPeriod_succ hβ n
noncomputable def hjLetters (β : ℝ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => hjLetter β :: hjLetters (hjRotate β) n
noncomputable def hjCycleMatrix (β : ℝ) : ℕ → SL(2, ℤ)
  | 0 => 1
  | n + 1 => T ^ hjLetter β * S * hjCycleMatrix (hjRotate β) n
@[simp] theorem hjLetters_zero (β : ℝ) : hjLetters β 0 = [] := rfl
theorem hjLetters_succ (β : ℝ) (n : ℕ) :
    hjLetters β (n + 1) = hjLetter β :: hjLetters (hjRotate β) n := rfl
@[simp] theorem hjCycleMatrix_zero (β : ℝ) : hjCycleMatrix β 0 = 1 := rfl
theorem hjCycleMatrix_succ (β : ℝ) (n : ℕ) :
    hjCycleMatrix β (n + 1) = T ^ hjLetter β * S * hjCycleMatrix (hjRotate β) n := rfl
@[simp] theorem hjLetters_length (β : ℝ) (n : ℕ) : (hjLetters β n).length = n := by
  induction n generalizing β with
  | zero => rfl
  | succ n ih => simp [hjLetters_succ, ih]
theorem two_le_of_mem_hjLetters {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β) (n : ℕ) :
    ∀ x ∈ hjLetters β n, 2 ≤ x := by
  induction n generalizing β with
  | zero => simp
  | succ n ih =>
      intro x hx
      rw [hjLetters_succ, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact two_le_hjLetter hβ1
      · exact ih (irrational_hjRotate hβ) (one_lt_hjRotate hβ) x hx
theorem hjCycleMatrix_add (β : ℝ) (m n : ℕ) :
    hjCycleMatrix β (m + n) = hjCycleMatrix β m * hjCycleMatrix (hjPeriod β m) n := by
  induction m generalizing β with
  | zero => simp
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega, hjCycleMatrix_succ, ih,
        hjCycleMatrix_succ, hjPeriod_succ_left]
      group
theorem hjCycleMatrix_succ_right (β : ℝ) (n : ℕ) :
    hjCycleMatrix β (n + 1) = hjCycleMatrix β n * (T ^ hjLetter (hjPeriod β n) * S) := by
  rw [hjCycleMatrix_add β n 1, hjCycleMatrix_succ, hjCycleMatrix_zero, mul_one]
theorem hjCycleMatrix_inv_succ_apply_zero (β : ℝ) (n : ℕ) (j : Fin 2) :
    ((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) 0 j = ((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) 1 j := by
  rw [hjCycleMatrix_succ_right, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, coe_T_zpow_mul_S]
  fin_cases j <;> simp
def IsHJCompanion (β : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n + 1) ≠ 0 ∧ x n = (hjLetter (hjPeriod β n) : ℝ) - 1 / x (n + 1)
theorem IsHJCompanion.succ_ne_zero {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (n : ℕ) : x (n + 1) ≠ 0 := (hx n).1
theorem IsHJCompanion.recurrence {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (n : ℕ) : x n = (hjLetter (hjPeriod β n) : ℝ) - 1 / x (n + 1) := (hx n).2
theorem isHJCompanion_hjPeriod {β : ℝ} (hβ : Irrational β) : IsHJCompanion β (hjPeriod β) := by
  intro n
  constructor
  · exact ne_of_gt (lt_trans zero_lt_one (one_lt_hjPeriod_succ hβ n))
  · rw [hjPeriod_succ, hjRotate, one_div, inv_inv]
    ring
theorem IsHJCompanion.shift {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x) :
    IsHJCompanion (hjRotate β) (fun n ↦ x (n + 1)) := by
  intro n
  obtain ⟨h1, h2⟩ := hx (n + 1)
  exact ⟨h1, by simpa [hjPeriod_succ_left] using h2⟩
private theorem flt_and_fltDenominator_hjCycleMatrix {β : ℝ} {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (n : ℕ) :
    flt (hjCycleMatrix β n : SL(2, ℤ)) (x n) = x 0 ∧
      fltDenominator (hjCycleMatrix β n : SL(2, ℤ)) (x n) =
        ∏ i ∈ Finset.range n, x (i + 1) := by
  induction n generalizing β x with
  | zero => norm_num [flt, fltDenominator]
  | succ n ih =>
      have ih' := ih hx.shift
      have hprod : ∏ i ∈ Finset.range n, x (i + 1 + 1) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact (hx.succ_ne_zero (i + 1))
      have hB :
          fltDenominator
              ((hjCycleMatrix (hjRotate β) n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
              (x (n + 1)) ≠ 0 := by
        rw [ih'.2]
        exact hprod
      constructor
      · rw [hjCycleMatrix_succ, Matrix.SpecialLinearGroup.coe_mul,
          flt_mul _ _ _ hB, ih'.1, flt_T_zpow_mul_S _ (hx.succ_ne_zero 0)]
        simpa using (hx.recurrence 0).symm
      · rw [hjCycleMatrix_succ, Matrix.SpecialLinearGroup.coe_mul,
          fltDenominator_mul _ _ _ hB, ih'.1, fltDenominator_T_zpow_mul_S,
          ih'.2, Finset.prod_range_succ', mul_comm]
theorem IsHJCompanion.flt_hjCycleMatrix {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (n : ℕ) :
    flt (hjCycleMatrix β n : SL(2, ℤ)) (x n) = x 0 :=
  (flt_and_fltDenominator_hjCycleMatrix hx n).1
theorem IsHJCompanion.fltDenominator_hjCycleMatrix {β : ℝ} {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (n : ℕ) :
    fltDenominator (hjCycleMatrix β n : SL(2, ℤ)) (x n) =
      ∏ i ∈ Finset.range n, x (i + 1) :=
  (flt_and_fltDenominator_hjCycleMatrix hx n).2
theorem IsHJCompanion.flt_hjCycleMatrix_inv {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (n : ℕ) :
    flt (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) = x n := by
  have hden :
      fltDenominator (hjCycleMatrix β n : SL(2, ℤ))
          (x n) ≠ 0 := by
    rw [hx.fltDenominator_hjCycleMatrix, Finset.prod_ne_zero_iff]
    intro i _
    exact (hx.succ_ne_zero i)
  have h := flt_inv_flt (hjCycleMatrix β n) (x n) hden
  rw [hx.flt_hjCycleMatrix] at h
  exact h
theorem IsHJCompanion.fltDenominator_hjCycleMatrix_inv {β : ℝ} {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (n : ℕ) :
    fltDenominator (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) =
      (∏ i ∈ Finset.range n, x (i + 1))⁻¹ := by
  have hden :
      fltDenominator (hjCycleMatrix β n : SL(2, ℤ))
          (x n) ≠ 0 := by
    rw [hx.fltDenominator_hjCycleMatrix, Finset.prod_ne_zero_iff]
    intro i _
    exact (hx.succ_ne_zero i)
  have h := fltDenominator_inv_flt (hjCycleMatrix β n) (x n) hden
  rw [hx.flt_hjCycleMatrix, hx.fltDenominator_hjCycleMatrix] at h
  exact eq_inv_of_mul_eq_one_left h
lemma fltDenominator_hjCycleMatrix_inv_pos {x : ℝ} (hx : Irrational x) (N : ℕ) :
    0 < fltDenominator
      (((hjCycleMatrix x N)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x := by
  have heq := (isHJCompanion_hjPeriod hx).fltDenominator_hjCycleMatrix_inv N
  rw [hjPeriod_zero] at heq
  rw [heq]
  exact inv_pos.mpr (Finset.prod_pos fun i _ =>
    lt_trans zero_lt_one (one_lt_hjPeriod_succ hx i))
noncomputable def hjCompanion (β x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => ((hjLetter (hjPeriod β n) : ℝ) - hjCompanion β x₀ n)⁻¹
@[simp] theorem hjCompanion_zero (β x₀ : ℝ) : hjCompanion β x₀ 0 = x₀ := rfl
theorem hjCompanion_succ (β x₀ : ℝ) (n : ℕ) :
    hjCompanion β x₀ (n + 1) = ((hjLetter (hjPeriod β n) : ℝ) - hjCompanion β x₀ n)⁻¹ := rfl
theorem irrational_hjCompanion {β x₀ : ℝ} (hx₀ : Irrational x₀) (n : ℕ) :
    Irrational (hjCompanion β x₀ n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
      rw [hjCompanion_succ, irrational_inv_iff, irrational_intCast_sub_iff]
      exact ih
theorem isHJCompanion_hjCompanion {β x₀ : ℝ} (hx₀ : Irrational x₀) :
    IsHJCompanion β (hjCompanion β x₀) := by
  intro n
  constructor
  · exact (irrational_hjCompanion hx₀ (n + 1)).ne_zero
  · rw [hjCompanion_succ, one_div, inv_inv]
    ring
theorem hjCompanion_eq_flt_inv {β x₀ : ℝ} (hx₀ : Irrational x₀) (n : ℕ) :
    hjCompanion β x₀ n =
      flt (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x₀ := by
  simpa only [hjCompanion_zero] using
    ((isHJCompanion_hjCompanion hx₀).flt_hjCycleMatrix_inv n).symm
theorem flt_hjCycleMatrix {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    flt (hjCycleMatrix β n : SL(2, ℤ)) (hjPeriod β n) = β :=
  (isHJCompanion_hjPeriod hβ).flt_hjCycleMatrix n
theorem fltDenominator_hjCycleMatrix {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    fltDenominator (hjCycleMatrix β n : SL(2, ℤ))
      (hjPeriod β n) = ∏ i ∈ Finset.range n, hjPeriod β (i + 1) :=
  (isHJCompanion_hjPeriod hβ).fltDenominator_hjCycleMatrix n
theorem fltDenominator_hjCycleMatrix_pos {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    0 < fltDenominator (hjCycleMatrix β n : SL(2, ℤ))
      (hjPeriod β n) := by
  rw [fltDenominator_hjCycleMatrix hβ n]
  apply Finset.prod_pos
  intro i _
  exact lt_trans zero_lt_one (one_lt_hjPeriod_succ hβ i)
theorem wordToMatrix_hjLetters (β : ℝ) (n : ℕ) :
    wordToMatrix (hjLetters β n ++ [0]) = hjCycleMatrix β n := by
  induction n generalizing β with
  | zero => simp [wordToMatrix]
  | succ n ih =>
      rw [hjLetters_succ, List.cons_append,
        wordToMatrix_cons_of_ne_nil _ _ (List.append_ne_nil_of_right_ne_nil _ (by simp)), ih,
        hjCycleMatrix_succ]
theorem hjCycleMatrix_eq_letterWord (β : ℝ) (n : ℕ) :
    hjCycleMatrix β n = letterWord (hjLetters β n) := by
  rw [letterWord_eq_wordToMatrix, wordToMatrix_hjLetters]
theorem isHJWord_hjLetters {β : ℝ} (hβ : Irrational β) {n : ℕ} (hn : n ≠ 0) :
    IsHJWord (hjLetters β n ++ [0]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  constructor
  · simp
  · intro x hx
    rw [hjLetters_succ, List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.dropLast_concat] at hx
    exact two_le_of_mem_hjLetters (irrational_hjRotate hβ) (one_lt_hjRotate hβ) m x hx
theorem isHJTail_hjLetters {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β) (n : ℕ) :
    IsHJTail (hjLetters β n ++ [0]) := by
  constructor
  · exact List.append_ne_nil_of_right_ne_nil _ (by simp)
  · intro x hx
    rw [List.dropLast_concat] at hx
    exact two_le_of_mem_hjLetters hβ hβ1 n x hx
theorem lowerLeft_hjCycleMatrix_pos {β : ℝ} (hβ : Irrational β) {n : ℕ} (hn : n ≠ 0) :
    0 < (hjCycleMatrix β n) 1 0 := by
  rw [← wordToMatrix_hjLetters]
  exact wordToMatrix_lowerLeft_pos (isHJWord_hjLetters hβ hn)
theorem lowerLeft_hjCycleMatrix_nonneg {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    0 ≤ (hjCycleMatrix β n) 1 0 := by
  cases n with
  | zero =>
      rw [hjCycleMatrix_zero, Matrix.SpecialLinearGroup.coe_one]
      simp
  | succ n =>
      exact (lowerLeft_hjCycleMatrix_pos hβ (Nat.succ_ne_zero n)).le
theorem hjStep_hjCycleMatrix {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    hjStep (hjCycleMatrix β (n + 1)) = (hjLetter β, hjCycleMatrix (hjRotate β) n) := by
  have htail :=
    isHJTail_hjLetters (irrational_hjRotate hβ) (one_lt_hjRotate hβ) n
  rw [← wordToMatrix_hjLetters, hjLetters_succ, List.cons_append,
    hjStep_wordToMatrix_cons htail, wordToMatrix_hjLetters]
theorem wordRademacher_hjCycleMatrix {β : ℝ} (hβ : Irrational β) (n : ℕ)
    (h0 : 0 ≤ (hjCycleMatrix β n) 1 0) :
    wordRademacher (hjCycleMatrix β n) h0 =
      ∑ m ∈ Finset.range n, (hjLetter (hjPeriod β m) - 3) := by
  induction n generalizing β with
  | zero =>
      have hz : (hjCycleMatrix β 0) 1 0 = 0 := by
        rw [hjCycleMatrix_zero, Matrix.SpecialLinearGroup.coe_one]
        simp
      rw [wordRademacher_of_lowerLeft_eq_zero _ h0 hz, hjCycleMatrix_zero,
        Matrix.SpecialLinearGroup.coe_one]
      simp
  | succ n ih =>
      have hz : (hjCycleMatrix β (n + 1)) 1 0 ≠ 0 :=
        (lowerLeft_hjCycleMatrix_pos hβ (Nat.succ_ne_zero n)).ne'
      have hstep := hjStep_hjCycleMatrix hβ n
      have hfst : (hjStep (hjCycleMatrix β (n + 1))).1 = hjLetter β := by
        simpa using congrArg Prod.fst hstep
      have h0N := lowerLeft_hjCycleMatrix_nonneg (irrational_hjRotate hβ) n
      rw [wordRademacher_step h0 hz (congrArg Prod.snd hstep) h0N,
        hfst, ih (irrational_hjRotate hβ) h0N, Finset.sum_range_succ']
      simp_rw [hjPeriod_succ_left]
      rw [hjPeriod_zero]
      abel
theorem hjPeriod_add_of_hjPeriod_eq {β : ℝ} {ℓ : ℕ} (hℓ : hjPeriod β ℓ = β) (n : ℕ) :
    hjPeriod β (ℓ + n) = hjPeriod β n := by
  have hper : Function.IsPeriodicPt hjRotate ℓ β := hℓ
  change hjRotate^[ℓ + n] β = hjRotate^[n] β
  rw [Function.iterate_add_apply]
  exact (hper.apply_iterate n).eq
theorem hjPeriod_minimalPeriod (β : ℝ) :
    hjPeriod β (Function.minimalPeriod hjRotate β) = β :=
  Function.isPeriodicPt_minimalPeriod hjRotate β
theorem hjPeriod_mul_of_hjPeriod_eq {β : ℝ} {ℓ : ℕ} (hℓ : hjPeriod β ℓ = β) (k : ℕ) :
    hjPeriod β (ℓ * k) = β :=
  have hper : Function.IsPeriodicPt hjRotate ℓ β := hℓ
  (hper.mul_const k).eq
theorem hjCycleMatrix_mul_of_hjPeriod_eq {β : ℝ} {ℓ : ℕ} (hℓ : hjPeriod β ℓ = β) (k : ℕ) :
    hjCycleMatrix β (ℓ * k) = hjCycleMatrix β ℓ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show ℓ * (k + 1) = ℓ * k + ℓ by ring, hjCycleMatrix_add,
        hjPeriod_mul_of_hjPeriod_eq hℓ k, ih, pow_succ]
theorem flt_hjCycleMatrix_of_hjPeriod_eq {β : ℝ} (hβ : Irrational β) {ℓ : ℕ}
    (hℓ : hjPeriod β ℓ = β) :
    flt (hjCycleMatrix β ℓ : SL(2, ℤ)) β = β := by
  calc
    flt (hjCycleMatrix β ℓ : SL(2, ℤ)) β =
        flt (hjCycleMatrix β ℓ : SL(2, ℤ))
          (hjPeriod β ℓ) := congrArg _ hℓ.symm
    _ = β := flt_hjCycleMatrix hβ ℓ
theorem fltDenominator_hjCycleMatrix_of_hjPeriod_eq {β : ℝ} (hβ : Irrational β) {ℓ : ℕ}
    (hℓ : hjPeriod β ℓ = β) :
    fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) β =
      ∏ i ∈ Finset.range ℓ, hjPeriod β i := by
  calc
    fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) β =
        fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ))
          (hjPeriod β ℓ) := congrArg _ hℓ.symm
    _ = ∏ i ∈ Finset.range ℓ, hjPeriod β (i + 1) :=
      fltDenominator_hjCycleMatrix hβ ℓ
    _ = ∏ i ∈ Finset.range ℓ, hjPeriod β i := by
      have hzero : hjPeriod β 0 ≠ 0 := by
        rw [hjPeriod_zero]
        simpa using hβ.ne_int 0
      apply mul_right_cancel₀ hzero
      calc
        (∏ i ∈ Finset.range ℓ, hjPeriod β (i + 1)) * hjPeriod β 0 =
            ∏ i ∈ Finset.range (ℓ + 1), hjPeriod β i :=
          (Finset.prod_range_succ' (hjPeriod β) ℓ).symm
        _ = (∏ i ∈ Finset.range ℓ, hjPeriod β i) * hjPeriod β ℓ :=
          Finset.prod_range_succ (hjPeriod β) ℓ
        _ = (∏ i ∈ Finset.range ℓ, hjPeriod β i) * hjPeriod β 0 := by
          rw [hℓ, hjPeriod_zero]
theorem fltDenominator_hjCycleMatrix_pos_of_hjPeriod_eq {β : ℝ} (hβ : Irrational β) {ℓ : ℕ}
    (hℓ : hjPeriod β ℓ = β) :
    0 < fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) β := by
  have h := fltDenominator_hjCycleMatrix_pos hβ ℓ
  rwa [hℓ] at h
theorem IsHJCompanion.flt_hjCycleMatrix_of_eq {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    {ℓ : ℕ} (hℓ : x ℓ = x 0) :
    flt (hjCycleMatrix β ℓ : SL(2, ℤ)) (x 0) = x 0 := by
  have h := hx.flt_hjCycleMatrix ℓ
  rwa [hℓ] at h
theorem IsHJCompanion.fltDenominator_hjCycleMatrix_of_eq {β : ℝ} {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) {ℓ : ℕ} (hℓ : x ℓ = x 0) :
    fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) (x 0) =
      ∏ i ∈ Finset.range ℓ, x (i + 1) := by
  have h := hx.fltDenominator_hjCycleMatrix ℓ
  rwa [hℓ] at h
theorem inv_hjPeriod_succ (β : ℝ) (n : ℕ) :
    (hjPeriod β (n + 1))⁻¹ = (hjLetter (hjPeriod β n) : ℝ) - hjPeriod β n := by
  rw [hjPeriod_succ, hjRotate, inv_inv]
noncomputable def hjGamma (β : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (hjPeriod β n - 3 + (hjPeriod β n)⁻¹)
private theorem sum_inv_hjPeriod_eq_sum_hjLetter_sub {β : ℝ} {N : ℕ}
    (hN : hjPeriod β N = β) :
    ∑ n ∈ Finset.range N, (hjPeriod β n)⁻¹ =
      ∑ n ∈ Finset.range N, ((hjLetter (hjPeriod β n) : ℝ) - hjPeriod β n) := by
  cases N with
  | zero => simp
  | succ M =>
      rw [Finset.sum_range_succ']
      simp_rw [inv_hjPeriod_succ]
      rw [hjPeriod_zero, Finset.sum_range_succ]
      congr 1
      exact (congrArg Inv.inv hN).symm.trans (inv_hjPeriod_succ β M)
theorem hjGamma_eq_sum_hjLetters {β : ℝ} {N : ℕ} (hN : hjPeriod β N = β) :
    hjGamma β N = ∑ n ∈ Finset.range N, ((hjLetter (hjPeriod β n) : ℝ) - 3) := by
  unfold hjGamma
  rw [Finset.sum_add_distrib, sum_inv_hjPeriod_eq_sum_hjLetter_sub hN,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring
theorem hjGamma_eq_wordRademacher {β : ℝ} (hβ : Irrational β) {N : ℕ} (hN : hjPeriod β N = β)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    hjGamma β N = (wordRademacher (hjCycleMatrix β N) h0 : ℝ) := by
  rw [hjGamma_eq_sum_hjLetters hN, wordRademacher_hjCycleMatrix hβ N h0]
  push_cast
  rfl
end SIC
end

section
open scoped MatrixGroups
namespace SIC
def rowValue (v : Fin 2 → ℤ) (τ : ℝ) : ℝ := (v 0 : ℝ) * τ + (v 1 : ℝ)
@[simp] theorem rowValue_zero_one (τ : ℝ) : rowValue ![0, 1] τ = 1 := by
  simp [rowValue]
theorem rowValue_vecMul (v : Fin 2 → ℤ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℝ) :
    rowValue (Matrix.vecMul v M) τ =
      (v 0 : ℝ) * rowValue (M 0) τ + (v 1 : ℝ) * rowValue (M 1) τ := by
  simp only [rowValue, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  ring
theorem rowValue_vecMul_of_flt_eq_self (v : Fin 2 → ℤ) {M : (Matrix (Fin 2) (Fin 2) ℤ)}
    {τ : ℝ} (hden : fltDenominator M τ ≠ 0) (hfix : flt M τ = τ) :
    rowValue (Matrix.vecMul v M) τ = fltDenominator M τ * rowValue v τ := by
  have hnum : (M 0 0 : ℝ) * τ + (M 0 1 : ℝ) = fltDenominator M τ * τ := by
    have h := (div_eq_iff hden).mp hfix
    simpa [flt, mul_comm] using h
  simp only [rowValue, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  unfold fltDenominator at hnum ⊢
  linear_combination (v 0 : ℝ) * hnum
theorem rowValue_injective {τ : ℝ} (hτ : Irrational τ) :
    Function.Injective (fun v : Fin 2 → ℤ ↦ rowValue v τ) := by
  intro v w h
  have hrel : ((((v 0 - w 0 : ℤ) : ℚ) : ℝ) * τ) =
      (((w 1 - v 1 : ℤ) : ℚ) : ℝ) := by
    unfold rowValue at h
    push_cast at h ⊢
    linarith
  obtain ⟨h0, h1⟩ := ratCast_eq_zero_of_irrational_mul hτ hrel
  have hvw0 : v 0 = w 0 := by
    have : v 0 - w 0 = 0 := by exact_mod_cast h0
    omega
  have hvw1 : v 1 = w 1 := by
    have : w 1 - v 1 = 0 := by exact_mod_cast h1
    omega
  funext i
  fin_cases i
  · exact hvw0
  · exact hvw1
noncomputable def sailVertex (β : ℝ) (n : ℕ) : Fin 2 → ℤ :=
  (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) 1
@[simp] theorem sailVertex_zero (β : ℝ) : sailVertex β 0 = ![0, 1] := by
  funext i
  fin_cases i <;> simp [sailVertex, hjCycleMatrix_zero]
theorem hjCycleMatrix_inv_succ_apply (β : ℝ) (n : ℕ) :
    (((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) 0 = sailVertex β n ∧
      (((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) 1 =
        sailVertex β (n + 1) := by
  constructor
  · funext j
    exact hjCycleMatrix_inv_succ_apply_zero β n j
  · rfl
theorem rowValue_sailVertex {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x) (n : ℕ) :
    rowValue (sailVertex β n) (x 0) = (∏ i ∈ Finset.range n, x (i + 1))⁻¹ := by
  exact hx.fltDenominator_hjCycleMatrix_inv n
theorem rowValue_sailVertex_succ {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    rowValue (sailVertex β (n + 1)) β = rowValue (sailVertex β n) β / hjPeriod β (n + 1) := by
  have hs := rowValue_sailVertex (isHJCompanion_hjPeriod hβ) (n + 1)
  have hn := rowValue_sailVertex (isHJCompanion_hjPeriod hβ) n
  simp only [hjPeriod_zero, Finset.prod_range_succ] at hs hn
  rw [hs, hn]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring
theorem rowValue_sailVertex_succ_of_isHJCompanion {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (n : ℕ) :
    rowValue (sailVertex β (n + 1)) (x 0) = rowValue (sailVertex β n) (x 0) / x (n + 1) := by
  rw [rowValue_sailVertex hx, rowValue_sailVertex hx, Finset.prod_range_succ]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring
theorem rowValue_sailVertex_pos {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    0 < rowValue (sailVertex β n) β := by
  have hn := rowValue_sailVertex (isHJCompanion_hjPeriod hβ) n
  simp only [hjPeriod_zero] at hn
  rw [hn]
  exact inv_pos.mpr
    (Finset.prod_pos fun i _ ↦ lt_trans zero_lt_one (one_lt_hjPeriod_succ hβ i))
theorem rowValue_sailVertex_pos_of_isHJCompanion {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (hx01 : ∀ n, 0 < x n ∧ x n < 1) (n : ℕ) :
    0 < rowValue (sailVertex β n) (x 0) := by
  rw [rowValue_sailVertex hx]
  exact inv_pos.mpr (Finset.prod_pos fun i _ ↦ (hx01 (i + 1)).1)
theorem exists_rowValue_eq_sailVertex (β : ℝ) (w : Fin 2 → ℤ) (n : ℕ) :
    ∃ p q : ℤ, ∀ τ : ℝ, rowValue w τ =
      p * rowValue (sailVertex β n) τ + q * rowValue (sailVertex β (n + 1)) τ := by
  let A : SL(2, ℤ) := hjCycleMatrix β (n + 1)
  let u : Fin 2 → ℤ := Matrix.vecMul w (A : (Matrix (Fin 2) (Fin 2) ℤ))
  have hw : w = Matrix.vecMul u ((A⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  refine ⟨u 0, u 1, fun τ ↦ ?_⟩
  rw [hw, rowValue_vecMul, (hjCycleMatrix_inv_succ_apply β n).1,
    (hjCycleMatrix_inv_succ_apply β n).2]
private theorem not_lt_of_coords {a b c d t y : ℝ} (p q : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hbt : b * t = a) (hdy : d * y = c) (ht : 1 < t) (hy1 : y < 1)
    (h₁ : b ≤ p * a + q * b) (h₂ : p * a + q * b < a) (h₃ : 0 < p * c + q * d)
    (h₄ : p * c + q * d < d) : False := by
  have ha : 0 < a := hbt ▸ mul_pos hb (zero_lt_one.trans ht)
  have hbracket : 0 < a * d - b * c := by
    calc
      0 < b * d * (t - y) := mul_pos (mul_pos hb hd) (sub_pos.mpr (lt_trans hy1 ht))
      _ = a * d - b * c := by rw [← hbt, ← hdy]; ring
  have hp : 0 < (p : ℝ) := by
    apply pos_of_mul_pos_left _ hbracket.le
    nlinarith [mul_le_mul_of_nonneg_right h₁ hd.le, mul_lt_mul_of_pos_right h₄ hb]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by exact_mod_cast hp)
  have hq : q ≤ -1 := by
    by_contra hq
    have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (show 0 ≤ q by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) ha.le, mul_nonneg hq0 hb.le]
  have hleft : (p : ℝ) - 1 < -(q : ℝ) := by
    have haux : ((p : ℝ) - 1) * t < -(q : ℝ) := by
      apply lt_of_mul_lt_mul_left _ hb.le
      calc
        b * (((p : ℝ) - 1) * t) = ((p : ℝ) - 1) * a := by rw [← hbt]; ring
        _ < -(q : ℝ) * b := by linarith
        _ = b * -(q : ℝ) := by ring
    have hle : (p : ℝ) - 1 ≤ ((p : ℝ) - 1) * t := by
      simpa using mul_le_mul_of_nonneg_left ht.le (sub_nonneg.mpr hp1)
    exact lt_of_le_of_lt hle haux
  have hright : -(q : ℝ) < p := by
    have haux : -(q : ℝ) < (p : ℝ) * y := by
      apply lt_of_mul_lt_mul_left _ hd.le
      calc
        d * -(q : ℝ) < (p : ℝ) * c := by nlinarith
        _ = d * ((p : ℝ) * y) := by rw [← hdy]; ring
    exact lt_trans haux (mul_lt_of_lt_one_right hp hy1)
  have hleftInt : p - 1 < -q := by exact_mod_cast hleft
  have hrightInt : -q < p := by exact_mod_cast hright
  omega
theorem rowValue_sailVertex_le_of_isHJCompanion {β : ℝ} (hβ : Irrational β) {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (hx01 : ∀ n, 0 < x n ∧ x n < 1) (w : Fin 2 → ℤ) (n : ℕ)
    (h₁ : rowValue (sailVertex β (n + 1)) β ≤ rowValue w β)
    (h₂ : rowValue w β < rowValue (sailVertex β n) β) (h₃ : 0 < rowValue w (x 0)) :
    rowValue (sailVertex β (n + 1)) (x 0) ≤ rowValue w (x 0) := by
  obtain ⟨p, q, hpq⟩ := exists_rowValue_eq_sailVertex β w n
  rw [hpq] at h₁ h₂ h₃ ⊢
  by_contra hnot
  have hbt : rowValue (sailVertex β (n + 1)) β * hjPeriod β (n + 1) =
      rowValue (sailVertex β n) β := by
    rw [rowValue_sailVertex_succ hβ n]
    exact div_mul_cancel₀ _ (zero_lt_one.trans (one_lt_hjPeriod_succ hβ n)).ne'
  have hdy : rowValue (sailVertex β (n + 1)) (x 0) * x (n + 1) =
      rowValue (sailVertex β n) (x 0) := by
    rw [rowValue_sailVertex_succ_of_isHJCompanion hx n]
    exact div_mul_cancel₀ _ (hx01 (n + 1)).1.ne'
  exact not_lt_of_coords p q (rowValue_sailVertex_pos hβ (n + 1))
    (rowValue_sailVertex_pos_of_isHJCompanion hx hx01 (n + 1)) hbt hdy
    (one_lt_hjPeriod_succ hβ n) (hx01 (n + 1)).2 h₁ h₂ h₃ (lt_of_not_ge hnot)
theorem eq_zero_one_of_rowValue_le_one {β β' : ℝ} (hβ : 1 < β) (hβ'0 : 0 < β') (hβ'1 : β' < 1)
    (w : Fin 2 → ℤ) (h₁ : 0 < rowValue w β) (h₂ : rowValue w β ≤ 1) (h₃ : 0 < rowValue w β')
    (h₄ : rowValue w β' ≤ 1) : w = ![0, 1] := by
  let r := w 0
  let s := w 1
  have hr_cases : r = 0 ∨ 0 < r ∨ r < 0 := by omega
  rcases hr_cases with hr | hr | hr
  · have hs0 : (0 : ℝ) < s := by simpa [rowValue, r, s, hr] using h₁
    have hs1 : (s : ℝ) ≤ 1 := by simpa [rowValue, r, s, hr] using h₂
    have hs : s = 1 := by
      have hs0' : 0 < s := by exact_mod_cast hs0
      have hs1' : s ≤ 1 := by exact_mod_cast hs1
      omega
    funext i
    fin_cases i
    · simpa [r] using hr
    · simpa [s] using hs
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hlow : -(r : ℝ) < s := by
      dsimp only [rowValue] at h₃
      nlinarith [mul_lt_mul_of_pos_left hβ'1 hr0]
    have hhigh : (s : ℝ) < 1 - r := by
      dsimp only [rowValue] at h₂
      nlinarith [mul_lt_mul_of_pos_left hβ hr0]
    have hlow' : -r < s := by exact_mod_cast hlow
    have hhigh' : s < 1 - r := by exact_mod_cast hhigh
    omega
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast hr
    have hlow : -(r : ℝ) < s := by
      dsimp only [rowValue] at h₁
      nlinarith [mul_lt_mul_of_neg_left hβ hr0]
    have hhigh : (s : ℝ) < 1 - r := by
      dsimp only [rowValue] at h₄
      have hprodneg : (r : ℝ) * β' < 0 := mul_neg_of_neg_of_pos hr0 hβ'0
      have hprodgt : (r : ℝ) < (r : ℝ) * β' := by
        simpa using mul_lt_mul_of_neg_left hβ'1 hr0
      nlinarith
    have hlow' : -r < s := by exact_mod_cast hlow
    have hhigh' : s < 1 - r := by exact_mod_cast hhigh
    omega
theorem eq_row_one_of_rowValue_le {β β' : ℝ} (hβ : 1 < β) (hβ'0 : 0 < β') (hβ'1 : β' < 1)
    {N : SL(2, ℤ)} (hfix : flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hfix' : flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) β' = β')
    (hden : 0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hden' : 0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β') (u : Fin 2 → ℤ)
    (h₁ : 0 < rowValue u β)
    (h₂ : rowValue u β ≤ fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (h₃ : 0 < rowValue u β')
    (h₄ : rowValue u β' ≤ fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β') :
    u = (N : (Matrix (Fin 2) (Fin 2) ℤ)) 1 := by
  let u' := Matrix.vecMul u ((N⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
  have hden0 : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β ≠ 0 := ne_of_gt hden
  have hden0' : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β' ≠ 0 := ne_of_gt hden'
  have hinvfix := flt_inv_of_flt_eq_self hden0 hfix
  have hinvfix' := flt_inv_of_flt_eq_self hden0' hfix'
  have hmul := fltDenominator_inv_mul_self_of_flt_eq_self hden0 hfix
  have hmul' := fltDenominator_inv_mul_self_of_flt_eq_self hden0' hfix'
  have hinvden : 0 < fltDenominator
      ((N⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
    nlinarith
  have hinvden' : 0 < fltDenominator
      ((N⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β' := by
    nlinarith
  have huβ := rowValue_vecMul_of_flt_eq_self u (ne_of_gt hinvden) hinvfix
  have huβ' := rowValue_vecMul_of_flt_eq_self u (ne_of_gt hinvden') hinvfix'
  change rowValue u' β = _ at huβ
  change rowValue u' β' = _ at huβ'
  have hu' : u' = ![0, 1] := by
    apply eq_zero_one_of_rowValue_le_one hβ hβ'0 hβ'1
    · rw [huβ]
      exact mul_pos hinvden h₁
    · rw [huβ]
      nlinarith [mul_le_mul_of_nonneg_left h₂ hinvden.le]
    · rw [huβ']
      exact mul_pos hinvden' h₃
    · rw [huβ']
      nlinarith [mul_le_mul_of_nonneg_left h₄ hinvden'.le]
  have hu : u = Matrix.vecMul u' (N : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    calc
      u = Matrix.vecMul u (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := (Matrix.vecMul_one u).symm
      _ = Matrix.vecMul u (((N⁻¹ * N : SL(2, ℤ)) : SL(2, ℤ)) :
          (Matrix (Fin 2) (Fin 2) ℤ)) := by rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      _ = Matrix.vecMul u (((N⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) *
          (N : (Matrix (Fin 2) (Fin 2) ℤ))) := by rw [Matrix.SpecialLinearGroup.coe_mul]
      _ = Matrix.vecMul u' (N : (Matrix (Fin 2) (Fin 2) ℤ)) := by
        rw [Matrix.vecMul_vecMul]
  rw [hu, hu']
  funext j
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem eq_one_of_row_one_eq_zero_one_of_flt_eq_self {β : ℝ} {N : SL(2, ℤ)}
    (hrow : (N : (Matrix (Fin 2) (Fin 2) ℤ)) 1 = ![0, 1])
    (hfix : flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) β = β) : N = 1 := by
  have h10 : N 1 0 = 0 := congrFun hrow 0
  have h11 : N 1 1 = 1 := congrFun hrow 1
  have h00 : N 0 0 = 1 := by
    have hdet := N.2
    rw [Matrix.det_fin_two, h10, h11, mul_one, mul_zero, sub_zero] at hdet
    exact hdet
  have hN := eq_T_zpow_of_lowerLeft_eq_zero N h10 (by omega)
  have hk : N 0 1 = 0 := by
    rw [hN, flt_T_zpow] at hfix
    exact_mod_cast (by linarith : (N 0 1 : ℝ) = 0)
  rw [hN, hk, zpow_zero]
theorem exists_rowValue_sailVertex_le_of_lt {β : ℝ} {ℓ : ℕ} {θ : ℝ}
    (hlow : rowValue (sailVertex β ℓ) β < θ) (hhigh : θ < rowValue (sailVertex β 0) β) :
    ∃ n < ℓ, rowValue (sailVertex β (n + 1)) β ≤ θ ∧ θ < rowValue (sailVertex β n) β := by
  let p : ℕ → Prop := fun m ↦ rowValue (sailVertex β m) β ≤ θ
  have H : ∃ m, p m := ⟨ℓ, hlow.le⟩
  let m := Nat.find H
  have hmpos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    have := Nat.find_spec H
    change p m at this
    rw [hm0] at this
    exact (not_le_of_gt hhigh) this
  have hmle : m ≤ ℓ := Nat.find_min' H hlow.le
  have hpred : m - 1 < m := by omega
  refine ⟨m - 1, lt_of_lt_of_le hpred hmle, ?_, ?_⟩
  · have hspec : p m := by exact Nat.find_spec H
    simpa [p, show m - 1 + 1 = m by omega] using hspec
  · exact lt_of_not_ge (Nat.find_min H hpred)
theorem hjPeriod_eq_self_of_eq_add_intCast {β : ℝ} {ℓ : ℕ} (hℓpos : 0 < ℓ)
    (hℓ : hjPeriod β ℓ = β) {n : ℕ} {k : ℤ} (h : β = hjPeriod β n + k) : hjPeriod β n = β := by
  have hs : hjPeriod β (n + 1) = hjPeriod β 1 := by
    calc
      hjPeriod β (n + 1) = hjRotate (hjPeriod β n) := hjPeriod_succ β n
      _ = hjRotate (hjPeriod β n + k) := (hjRotate_add_intCast _ _).symm
      _ = hjRotate β := congrArg hjRotate h.symm
      _ = hjPeriod β 1 := by rw [hjPeriod_succ]; simp
  have hperiod := hjPeriod_add_of_hjPeriod_eq hℓ n
  calc
    hjPeriod β n = hjPeriod β (ℓ + n) := hperiod.symm
    _ = hjPeriod β ((n + 1) + (ℓ - 1)) := by
      rw [show ℓ + n = (n + 1) + (ℓ - 1) by omega]
    _ = hjPeriod (hjPeriod β (n + 1)) (ℓ - 1) := hjPeriod_add β _ _
    _ = hjPeriod (hjPeriod β 1) (ℓ - 1) := by rw [hs]
    _ = hjPeriod β (1 + (ℓ - 1)) := (hjPeriod_add β _ _).symm
    _ = hjPeriod β ℓ := by rw [show 1 + (ℓ - 1) = ℓ by omega]
    _ = β := hℓ
theorem hjPeriod_eq_self_of_row_one_eq_sailVertex {β : ℝ} (hβ : Irrational β) {ℓ : ℕ}
    (hℓpos : 0 < ℓ) (hℓ : hjPeriod β ℓ = β) {N : SL(2, ℤ)}
    (hfix : flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) β = β) {n : ℕ}
    (hrow : (N : (Matrix (Fin 2) (Fin 2) ℤ)) 1 = sailVertex β (n + 1)) :
    hjPeriod β (n + 1) = β := by
  let A : SL(2, ℤ) := (hjCycleMatrix β (n + 1))⁻¹
  obtain ⟨k, hNk⟩ := exists_T_zpow_mul_eq_of_row_one_eq (M := N) (N := A) hrow
  have hAfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = hjPeriod β (n + 1) := by
    simpa only [A, hjPeriod_zero] using
      (isHJCompanion_hjPeriod hβ).flt_hjCycleMatrix_inv (n + 1)
  refine hjPeriod_eq_self_of_eq_add_intCast hℓpos hℓ (k := k) ?_
  calc
    β = flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) β := hfix.symm
    _ = hjPeriod β (n + 1) + k := by
      rw [hNk, Matrix.SpecialLinearGroup.coe_mul,
        flt_mul _ _ β (fltDenominator_ne_zero_of_irrational hβ A),
        hAfix, flt_T_zpow]
theorem eq_one_of_flt_eq_self_of_isHJCompanion {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β)
    {x : ℕ → ℝ} (hx : IsHJCompanion β x) (hx01 : ∀ n, 0 < x n ∧ x n < 1)
    (hper : β ∈ Function.periodicPts hjRotate) {N : SL(2, ℤ)}
    (hfix : flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hfix' : flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) = x 0)
    (hden' : 0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0))
    (hlow : rowValue (sailVertex β (Function.minimalPeriod hjRotate β)) β <
      fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hhigh : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β ≤ 1) : N = 1 := by
  set ℓ := Function.minimalPeriod hjRotate β with hℓdef
  have hℓpos : 0 < ℓ := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hden : 0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β :=
    lt_trans (rowValue_sailVertex_pos hβ ℓ) hlow
  rcases hhigh.eq_or_lt with hone | hlt
  ·
    apply eq_one_of_row_one_eq_zero_one_of_flt_eq_self _ hfix
    apply rowValue_injective hβ
    change fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β = rowValue ![0, 1] β
    rw [rowValue_zero_one, hone]
  ·
    obtain ⟨n, hnℓ, hnlow, hnhigh⟩ := exists_rowValue_sailVertex_le_of_lt hlow
      (by simpa using hlt)
    have hrow : (N : (Matrix (Fin 2) (Fin 2) ℤ)) 1 = sailVertex β (n + 1) := by
      refine (eq_row_one_of_rowValue_le hβ1 (hx01 0).1 (hx01 0).2 hfix hfix' hden hden' _
        (rowValue_sailVertex_pos hβ (n + 1)) hnlow
        (rowValue_sailVertex_pos_of_isHJCompanion hx hx01 (n + 1)) ?_).symm
      exact rowValue_sailVertex_le_of_isHJCompanion hβ hx hx01 _ n hnlow hnhigh hden'
    have hper' : Function.IsPeriodicPt hjRotate (n + 1) β :=
      hjPeriod_eq_self_of_row_one_eq_sailVertex hβ hℓpos (hjPeriod_minimalPeriod β) hfix hrow
    have hnℓeq : n + 1 = ℓ := le_antisymm (by omega) (hper'.minimalPeriod_le (Nat.succ_pos n))
    have hvalue : rowValue (sailVertex β ℓ) β =
        fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
      rw [← hnℓeq, ← hrow]
      rfl
    exact absurd hvalue (ne_of_lt hlow)
theorem flt_hjCycleMatrix_apply_zero_of_isHJCompanion {β : ℝ} {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (hx01 : ∀ n, 0 < x n ∧ x n < 1) {ℓ : ℕ} (hxℓ : x ℓ = x 0) :
    flt (hjCycleMatrix β ℓ : SL(2, ℤ)) (x 0) = x 0 ∧
      0 < fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) (x 0) := by
  constructor
  · calc
      flt (hjCycleMatrix β ℓ : SL(2, ℤ)) (x 0) =
          flt (hjCycleMatrix β ℓ : SL(2, ℤ)) (x ℓ) := by
            rw [hxℓ]
      _ = x 0 := hx.flt_hjCycleMatrix ℓ
  · rw [← hxℓ, hx.fltDenominator_hjCycleMatrix]
    exact Finset.prod_pos fun i _ ↦ (hx01 (i + 1)).1
theorem one_lt_fltDenominator_hjCycleMatrix_of_hjPeriod_eq {β : ℝ} (hβ : Irrational β)
    (hβ1 : 1 < β) {ℓ : ℕ} (hℓpos : 0 < ℓ) (hℓ : hjPeriod β ℓ = β) :
    1 < fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) β := by
  rw [fltDenominator_hjCycleMatrix_of_hjPeriod_eq hβ hℓ]
  simpa only [Finset.prod_const_one] using
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => (zero_lt_one : (0 : ℝ) < 1))
      (fun i _ => one_lt_hjPeriod hβ hβ1 i) (Finset.nonempty_range_iff.mpr hℓpos.ne')
theorem rowValue_sailVertex_of_hjPeriod_eq {β : ℝ} (hβ : Irrational β) {ℓ : ℕ}
    (hℓ : hjPeriod β ℓ = β) :
    rowValue (sailVertex β ℓ) β =
      (fltDenominator (hjCycleMatrix β ℓ : SL(2, ℤ)) β)⁻¹ := by
  have hv := rowValue_sailVertex (isHJCompanion_hjPeriod hβ) ℓ
  have hprod := fltDenominator_hjCycleMatrix hβ ℓ
  rw [hjPeriod_zero] at hv
  rw [hℓ] at hprod
  rw [hv, hprod]
theorem exists_zpow_eq_of_flt_eq_self_of_isHJCompanion {β : ℝ} (hβ : Irrational β)
    (hβ1 : 1 < β) {x : ℕ → ℝ} (hx : IsHJCompanion β x) (hx01 : ∀ n, 0 < x n ∧ x n < 1)
    (hper : β ∈ Function.periodicPts hjRotate)
    (hxℓ : x (Function.minimalPeriod hjRotate β) = x 0) {M : SL(2, ℤ)}
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hfix' : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) = x 0)
    (hden : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hden' : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0)) :
    ∃ m : ℤ, M = hjCycleMatrix β (Function.minimalPeriod hjRotate β) ^ m := by
  set ℓ := Function.minimalPeriod hjRotate β with hℓdef
  set P : SL(2, ℤ) := hjCycleMatrix β ℓ with hPdef
  set ε := fltDenominator (P : (Matrix (Fin 2) (Fin 2) ℤ)) β with hεdef
  have hℓ : hjPeriod β ℓ = β := hjPeriod_minimalPeriod β
  have hPfix : flt (P : (Matrix (Fin 2) (Fin 2) ℤ)) β = β :=
    flt_hjCycleMatrix_of_hjPeriod_eq hβ hℓ
  obtain ⟨hPfix', hPden'⟩ := flt_hjCycleMatrix_apply_zero_of_isHJCompanion hx hx01 hxℓ
  have hε : 1 < ε := one_lt_fltDenominator_hjCycleMatrix_of_hjPeriod_eq hβ hβ1
    (Function.minimalPeriod_pos_of_mem_periodicPts hper) hℓ
  have hε0 : 0 < ε := zero_lt_one.trans hε
  obtain ⟨m, hm⟩ := exists_mem_Ioc_zpow hden hε
  have hpowden := fltDenominator_zpow_of_flt_eq_self hε0.ne' hPfix (-(m + 1))
  have hpowden' := fltDenominator_zpow_of_flt_eq_self hPden'.ne' hPfix' (-(m + 1))
  have hpowfix := flt_zpow_of_flt_eq_self hε0.ne' hPfix (-(m + 1))
  have hpowfix' := flt_zpow_of_flt_eq_self hPden'.ne' hPfix' (-(m + 1))
  have hpowden0 := hpowden ▸ zpow_ne_zero (-(m + 1)) hε0.ne'
  have hpowden0' := hpowden' ▸ zpow_ne_zero (-(m + 1)) hPden'.ne'
  have hNden : fltDenominator ((M * P ^ (-(m + 1)) : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β =
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β / ε ^ (m + 1) := by
    rw [Matrix.SpecialLinearGroup.coe_mul,
      fltDenominator_mul_of_flt_eq_self hpowfix hpowden0, hpowden, zpow_neg,
      div_eq_mul_inv]
  have hpowpos : 0 < ε ^ (m + 1) := zpow_pos hε0 _
  have hNone : M * P ^ (-(m + 1)) = 1 := by
    refine eq_one_of_flt_eq_self_of_isHJCompanion hβ hβ1 hx hx01 hper ?_ ?_ ?_ ?_ ?_
    · rw [Matrix.SpecialLinearGroup.coe_mul]
      exact flt_mul_of_flt_eq_self hfix hpowfix hpowden0
    · rw [Matrix.SpecialLinearGroup.coe_mul]
      exact flt_mul_of_flt_eq_self hfix' hpowfix' hpowden0'
    · rw [Matrix.SpecialLinearGroup.coe_mul,
        fltDenominator_mul_of_flt_eq_self hpowfix' hpowden0', hpowden']
      exact mul_pos hden' (zpow_pos hPden' _)
    · rw [rowValue_sailVertex_of_hjPeriod_eq hβ hℓ, hNden, lt_div_iff₀ hpowpos, ← hεdef,
        ← zpow_neg_one, ← zpow_add₀ hε0.ne', show -1 + (m + 1) = m by ring]
      exact hm.1
    · rw [hNden, div_le_one hpowpos]
      exact hm.2
  rw [zpow_neg] at hNone
  exact ⟨m + 1, mul_inv_eq_one.mp hNone⟩
end SIC
end

section
noncomputable section
open Complex Matrix Finset
open scoped MatrixGroups
namespace SIC
def fiducialDimOne : (Matrix (Fin 1) (Fin 1) ℂ) := 1
theorem fiducialDimOne_isFiducial : IsFiducial 1 fiducialDimOne := by
  have hproj : IsRankRHProjector 1 fiducialDimOne := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [fiducialDimOne]
  refine ⟨hproj, {
    isRankRHProjector := ?_
    equiangular := ?_
    distinct := ?_
  }⟩
  · intro p
    have hp : p = ((0, 0) : Fin 1 × Fin 1) := Subsingleton.elim _ _
    rw [hp, WHCovariantFamily_zero]
    exact hproj
  · refine ⟨0, ?_⟩
    intro p q hpq
    exact (hpq (Subsingleton.elim _ _)).elim
  · exact Function.injective_of_subsingleton _
private noncomputable def dimTwoInvSqrtThree : ℝ := Real.sqrt (1 / 3)
noncomputable def fiducialDimTwo : (Matrix (Fin 2) (Fin 2) ℂ) :=
  (2 : ℂ)⁻¹ •
    !![(1 : ℂ) + dimTwoInvSqrtThree,
        dimTwoInvSqrtThree * (1 - I);
       dimTwoInvSqrtThree * (1 + I),
        (1 : ℂ) - dimTwoInvSqrtThree]
private lemma dimTwoInvSqrtThree_nonneg : 0 ≤ dimTwoInvSqrtThree :=
  Real.sqrt_nonneg _
private lemma dimTwoInvSqrtThree_sq : dimTwoInvSqrtThree ^ 2 = (1 / 3 : ℝ) := by
  rw [dimTwoInvSqrtThree, Real.sq_sqrt]
  norm_num
private lemma norm_dimTwoInvSqrtThree :
    ‖(dimTwoInvSqrtThree : ℂ)‖ = (Real.sqrt 3)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg dimTwoInvSqrtThree_nonneg]
  rw [dimTwoInvSqrtThree, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
    Real.sqrt_inv]
private lemma fiducialDimTwo_hermitian : fiducialDimTwo.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [fiducialDimTwo, Matrix.conjTranspose_apply, dimTwoInvSqrtThree]
  ring
private lemma fiducialDimTwo_idempotent : fiducialDimTwo ^ 2 = fiducialDimTwo := by
  have hc : ((dimTwoInvSqrtThree : ℂ) ^ 2) = (1 / 3 : ℂ) := by
    calc
      ((dimTwoInvSqrtThree : ℂ) ^ 2) =
          ((dimTwoInvSqrtThree ^ 2 : ℝ) : ℂ) := by norm_num
      _ = (((1 / 3 : ℝ)) : ℂ) :=
        congrArg ((↑) : ℝ → ℂ) dimTwoInvSqrtThree_sq
      _ = (1 / 3 : ℂ) := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fiducialDimTwo, sq, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf at hc ⊢
  all_goals rw [Complex.I_sq, hc]
  all_goals ring
private lemma fiducialDimTwo_trace : fiducialDimTwo.trace = 1 := by
  simp [fiducialDimTwo, Matrix.trace, Fin.sum_univ_two]
  ring
private lemma fiducialDimTwo_rank_one : fiducialDimTwo.rank = 1 := by
  have h := trace_eq_rank_of_idempotent fiducialDimTwo fiducialDimTwo_idempotent
  rw [fiducialDimTwo_trace] at h
  exact_mod_cast h.symm
private lemma fiducialDimTwo_isRankOneHProjector :
    IsRankRHProjector 1 fiducialDimTwo :=
  ⟨⟨fiducialDimTwo_hermitian, fiducialDimTwo_idempotent⟩, fiducialDimTwo_rank_one⟩
private lemma omega_two : standardRoot 2 = -1 := by
  rw [standardRoot]
  norm_num
  ring_nf
  exact Complex.exp_pi_mul_I
private lemma xi_two : displacementPhase 2 = -I := by
  rw [displacementPhase]
  norm_num
  ring_nf
  rw [show (Real.pi : ℂ) * I * (1 / 2) = (Real.pi : ℂ) / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]
private lemma X_two : shiftOperator 2 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftOperator]
private lemma Z_two : phaseOperator 2 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseOperator, omega_two]
private lemma D_one_one_two :
    displacementOperator 2 ((1 : Fin 2), (1 : Fin 2)) = !![0, I; -I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [displacementOperator, X_two, Z_two, xi_two]
private lemma overlap_fiducialDimTwo_one_zero :
    overlap fiducialDimTwo ((1 : Fin 2), (0 : Fin 2)) = dimTwoInvSqrtThree := by
  rw [overlap, displacementOperator_one_zero, X_two]
  simp [fiducialDimTwo, Matrix.trace, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring
private lemma overlap_fiducialDimTwo_zero_one :
    overlap fiducialDimTwo ((0 : Fin 2), (1 : Fin 2)) = dimTwoInvSqrtThree := by
  rw [overlap, displacementOperator_zero_one, Z_two]
  simp [fiducialDimTwo, Matrix.trace, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring
private lemma overlap_fiducialDimTwo_one_one :
    overlap fiducialDimTwo ((1 : Fin 2), (1 : Fin 2)) = -dimTwoInvSqrtThree := by
  rw [overlap, D_one_one_two]
  simp [fiducialDimTwo, Matrix.trace, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring_nf
  rw [Complex.I_sq]
  ring
theorem fiducialDimTwo_isFiducial : IsFiducial 1 fiducialDimTwo := by
  apply (fiducial_condition 1 fiducialDimTwo fiducialDimTwo_isRankOneHProjector
    (by norm_num) (by norm_num)).2
  intro p hp
  rcases p with ⟨p₁, p₂⟩
  fin_cases p₁ <;> fin_cases p₂
  · exact (hp rfl).elim
  all_goals norm_num at hp ⊢
  · rw [overlap_fiducialDimTwo_zero_one, norm_dimTwoInvSqrtThree]
  · rw [overlap_fiducialDimTwo_one_zero, norm_dimTwoInvSqrtThree]
  · rw [overlap_fiducialDimTwo_one_one, norm_neg, norm_dimTwoInvSqrtThree]
def fiducialDimThree : (Matrix (Fin 3) (Fin 3) ℂ) := fun i j ↦
  if i = 0 then 0
  else if j = 0 then 0
  else if i = j then (1 / 2 : ℂ)
  else -(1 / 2 : ℂ)
private lemma fiducialDimThree_isRankOneHProjector :
    IsRankRHProjector 1 fiducialDimThree := by
  have hherm : fiducialDimThree.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fiducialDimThree, Matrix.conjTranspose_apply]
  have hidem : fiducialDimThree ^ 2 = fiducialDimThree := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fiducialDimThree, pow_two, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  refine ⟨⟨hherm, hidem⟩, ?_⟩
  have ht := trace_eq_rank_of_idempotent fiducialDimThree hidem
  have htrace : fiducialDimThree.trace = 1 := by
    simp [fiducialDimThree, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  rw [htrace] at ht
  exact_mod_cast ht.symm
private lemma sqrt_quarter :
    Real.sqrt ((((1 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) /
      (((3 : ℕ) : ℝ)^2 - 1)) = 1 / 2 := by
  have hroot : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [hroot]
private lemma dimThree_omega_star_sum :
    (starRingEnd ℂ) (standardRoot 3) + (starRingEnd ℂ) (standardRoot 3) ^ 2 = -1 := by
  have hw3 : standardRoot 3 ^ 3 = 1 := standardRoot_pow_d 3
  have hwne : standardRoot 3 ≠ 1 := (standardRoot_isPrimitiveRoot 3).ne_one (by norm_num)
  have hfac : (standardRoot 3 - 1) * (standardRoot 3 ^ 2 + standardRoot 3 + 1) = 0 := by
    calc
      (standardRoot 3 - 1) * (standardRoot 3 ^ 2 + standardRoot 3 + 1) =
          standardRoot 3 ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hw3
  have hpoly : standardRoot 3 ^ 2 + standardRoot 3 + 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact (hwne (sub_eq_zero.mp h)).elim
    · exact h
  have hstar := congrArg (starRingEnd ℂ) hpoly
  simp only [map_add, map_pow, map_one, map_zero] at hstar
  linear_combination hstar
private lemma dimThree_omega_star_mul_sum :
    (starRingEnd ℂ) (standardRoot 3) +
        (starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) = -1 := by
  simpa [pow_two] using dimThree_omega_star_sum
private lemma dimThree_omega_star_mul_four_sum :
    (starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) +
        (starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) *
          ((starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3)) = -1 := by
  have hz3 := congrArg (starRingEnd ℂ) (standardRoot_pow_d 3)
  simp only [map_pow, map_one] at hz3
  calc
    (starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) +
          (starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) *
            ((starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3)) =
        (starRingEnd ℂ) (standardRoot 3) ^ 2 + (starRingEnd ℂ) (standardRoot 3) ^ 4 := by
      ring
    _ = (starRingEnd ℂ) (standardRoot 3) ^ 2 + (starRingEnd ℂ) (standardRoot 3) := by
      rw [show (starRingEnd ℂ) (standardRoot 3) ^ 4 = (starRingEnd ℂ) (standardRoot 3) by
        calc
          (starRingEnd ℂ) (standardRoot 3) ^ 4 =
              (starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) ^ 3 := by
            ring
          _ = (starRingEnd ℂ) (standardRoot 3) := by rw [hz3, mul_one]]
    _ = -1 := by linear_combination dimThree_omega_star_sum
theorem fiducialDimThree_isFiducial : IsFiducial 1 fiducialDimThree := by
  apply (fiducial_condition 1 fiducialDimThree fiducialDimThree_isRankOneHProjector
    (by norm_num) (by norm_num)).2
  rintro ⟨a, b⟩ hp
  fin_cases a <;> fin_cases b
  · exact (hp rfl).elim
  all_goals rw [sqrt_quarter]
  · suffices
        ‖(2 : ℂ)⁻¹ * (starRingEnd ℂ) (standardRoot 3) +
            (2 : ℂ)⁻¹ *
              ((starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3))‖ =
          (2 : ℝ)⁻¹ by
      simpa [overlap, displacementOperator, fiducialDimThree, shiftOperator, phaseOperator,
        Matrix.trace,
        Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
        pow_two] using this
    rw [← mul_add, dimThree_omega_star_mul_sum]
    norm_num
  · suffices
        ‖(2 : ℂ)⁻¹ *
              ((starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3)) +
            (2 : ℂ)⁻¹ *
              ((starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3) *
                ((starRingEnd ℂ) (standardRoot 3) * (starRingEnd ℂ) (standardRoot 3)))‖ =
          (2 : ℝ)⁻¹ by
      simpa [overlap, displacementOperator, fiducialDimThree, shiftOperator, phaseOperator,
        Matrix.trace,
        Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
        pow_two] using this
    rw [← mul_add, dimThree_omega_star_mul_four_sum]
    norm_num
  all_goals simp [overlap, displacementOperator, fiducialDimThree, shiftOperator, phaseOperator,
    Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, pow_two]
end SIC
end
end
