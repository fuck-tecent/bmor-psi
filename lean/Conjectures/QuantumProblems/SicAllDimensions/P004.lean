import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Conjectures.QuantumProblems.SicAllDimensions.P001

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC
namespace RealQuadraticUnitData
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
def rankGridInt (T : RealQuadraticUnitData K) (j : ℕ+) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (m + 2) =>
      (T.dimensionInt (j : ℕ) - 1) * T.rankGridInt j (m + 1) - T.rankGridInt j m
@[simp]
lemma rankGridInt_zero (T : RealQuadraticUnitData K) (j : ℕ+) : T.rankGridInt j 0 = 0 :=
  rfl
@[simp]
lemma rankGridInt_one (T : RealQuadraticUnitData K) (j : ℕ+) : T.rankGridInt j 1 = 1 :=
  rfl
lemma rankGridInt_add_two (T : RealQuadraticUnitData K) (j : ℕ+) (m : ℕ) :
    T.rankGridInt j (m + 2) =
      (T.dimensionInt (j : ℕ) - 1) * T.rankGridInt j (m + 1) - T.rankGridInt j m :=
  rfl
private lemma dimensionInt_sub_one_cast (T : RealQuadraticUnitData K) (j : ℕ+) :
    ((T.dimensionInt (j : ℕ) - 1 : ℤ) : ℝ) =
      T.epsilonReal ^ (j : ℕ) + (T.epsilonReal ^ (j : ℕ))⁻¹ := by
  have h := T.dimensionInt_cast_eq_dimensionValue j
  rw [dimensionValue] at h
  push_cast
  rw [h]
  ring
lemma rankGridInt_mul_epsilonSub (T : RealQuadraticUnitData K) (j : ℕ+) (m : ℕ) :
    (T.rankGridInt j m : ℝ) *
        (T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹) =
      (T.epsilonReal ^ (j : ℕ)) ^ m - ((T.epsilonReal ^ (j : ℕ)) ^ m)⁻¹ := by
  have hx : (0 : ℝ) < T.epsilonReal ^ (j : ℕ) := T.epsilonReal_pow_pos j
  have hxne : T.epsilonReal ^ (j : ℕ) ≠ 0 := ne_of_gt hx
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
      have hs := T.dimensionInt_sub_one_cast j
      rw [rankGridInt_add_two, Int.cast_sub, Int.cast_mul, hs, sub_mul, mul_assoc, ih2, ih1]
      field_simp
      ring
private lemma epsilonSub_pos (T : RealQuadraticUnitData K) (j : ℕ+) :
    0 < T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ := by
  have hx : 1 < T.epsilonReal ^ (j : ℕ) := T.one_lt_epsilonReal_pow j
  have hinv : (T.epsilonReal ^ (j : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  linarith
lemma rankGridInt_pos (T : RealQuadraticUnitData K) (j : ℕ+) {m : ℕ} (hm : 0 < m) :
    0 < T.rankGridInt j m := by
  have hx : 1 < T.epsilonReal ^ (j : ℕ) := T.one_lt_epsilonReal_pow j
  have hpow : 1 < (T.epsilonReal ^ (j : ℕ)) ^ m := one_lt_pow₀ hx hm.ne'
  have hinv : ((T.epsilonReal ^ (j : ℕ)) ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  have hspec := T.rankGridInt_mul_epsilonSub j m
  have hsub := T.epsilonSub_pos j
  have hreal : (0 : ℝ) < (T.rankGridInt j m : ℝ) := by nlinarith
  exact_mod_cast hreal
def rankGrid (T : RealQuadraticUnitData K) (j m : ℕ+) : ℕ+ :=
  ⟨(T.rankGridInt j (m : ℕ)).toNat, by
    have h : 0 < T.rankGridInt j (m : ℕ) := T.rankGridInt_pos j m.property
    omega⟩
lemma rankGrid_coe_int (T : RealQuadraticUnitData K) (j m : ℕ+) :
    ((T.rankGrid j m : ℕ) : ℤ) = T.rankGridInt j (m : ℕ) := by
  have h : 0 < T.rankGridInt j (m : ℕ) := T.rankGridInt_pos j m.property
  change ((T.rankGridInt j (m : ℕ)).toNat : ℤ) = T.rankGridInt j (m : ℕ)
  omega
theorem canonicalConductor_mul_eq (T : RealQuadraticUnitData K) (j m : ℕ+) :
    (T.canonicalConductor (j * m) : ℕ) =
      (T.canonicalConductor j : ℕ) * (T.rankGrid j m : ℕ) := by
  have hsqrt : 0 < Real.sqrt (NumberField.discr K) :=
    Real.sqrt_pos.2 (by exact_mod_cast T.discr_pos)
  have hj := T.canonicalConductor_spec j
  have hjm := T.canonicalConductor_spec (j * m)
  change ((T.canonicalConductor j : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ at hj
  change ((T.canonicalConductor (j * m) : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ ((j * m : ℕ+) : ℕ) - (T.epsilonReal ^ ((j * m : ℕ+) : ℕ))⁻¹ at hjm
  have hpow : T.epsilonReal ^ ((j * m : ℕ+) : ℕ) = (T.epsilonReal ^ (j : ℕ)) ^ (m : ℕ) := by
    rw [← pow_mul]
    norm_cast
  have hgrid := T.rankGridInt_mul_epsilonSub j (m : ℕ)
  have hcast : ((T.rankGrid j m : ℕ) : ℝ) = (T.rankGridInt j (m : ℕ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℝ)) (T.rankGrid_coe_int j m)
  have hreal : ((T.canonicalConductor (j * m) : ℕ) : ℝ) =
      ((T.canonicalConductor j : ℕ) : ℝ) * ((T.rankGrid j m : ℕ) : ℝ) := by
    apply mul_right_cancel₀ (ne_of_gt hsqrt)
    calc ((T.canonicalConductor (j * m) : ℕ) : ℝ) * Real.sqrt (NumberField.discr K)
        = (T.epsilonReal ^ (j : ℕ)) ^ (m : ℕ) - ((T.epsilonReal ^ (j : ℕ)) ^ (m : ℕ))⁻¹ := by
          rw [hjm, hpow]
      _ = (T.rankGridInt j (m : ℕ) : ℝ) *
            (T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹) := hgrid.symm
      _ = (T.rankGridInt j (m : ℕ) : ℝ) *
            (((T.canonicalConductor j : ℕ) : ℝ) * Real.sqrt (NumberField.discr K)) := by
          rw [hj]
      _ = ((T.canonicalConductor j : ℕ) : ℝ) * ((T.rankGrid j m : ℕ) : ℝ) *
            Real.sqrt (NumberField.discr K) := by
          rw [hcast]; ring
  exact_mod_cast hreal
theorem canonicalConductor_dvd (T : RealQuadraticUnitData K) (j m : ℕ+) :
    (T.canonicalConductor j : ℕ) ∣ (T.canonicalConductor (j * m) : ℕ) :=
  ⟨(T.rankGrid j m : ℕ), T.canonicalConductor_mul_eq j m⟩
@[simp]
theorem rankGrid_one (T : RealQuadraticUnitData K) (j : ℕ+) : T.rankGrid j 1 = 1 := by
  have h : ((T.rankGrid j 1 : ℕ) : ℤ) = 1 := by
    rw [T.rankGrid_coe_int j 1]
    rfl
  apply Subtype.ext
  change (T.rankGrid j 1 : ℕ) = 1
  exact_mod_cast h
theorem rankGrid_two (T : RealQuadraticUnitData K) (j : ℕ+) :
    ((T.rankGrid j 2 : ℕ) : ℤ) = T.dimensionInt (j : ℕ) - 1 := by
  rw [T.rankGrid_coe_int j 2]
  change T.rankGridInt j (0 + 2) = _
  rw [rankGridInt_add_two]
  simp
def dimensionGrid (T : RealQuadraticUnitData K) (j m : ℕ+) : ℕ :=
  (T.rankGrid j (m + 1) : ℕ) + (T.rankGrid j m : ℕ)
lemma dimensionGrid_pos (T : RealQuadraticUnitData K) (j m : ℕ+) : 0 < T.dimensionGrid j m := by
  have h : 0 < (T.rankGrid j m : ℕ) := (T.rankGrid j m).property
  unfold dimensionGrid
  omega
theorem dimensionGrid_one (T : RealQuadraticUnitData K) (j : ℕ+) :
    T.dimensionGrid j 1 = T.canonicalDimension j := by
  have hdim := T.canonicalDimension_coe_int j
  have htwo := T.rankGrid_two j
  have : ((T.dimensionGrid j 1 : ℕ) : ℤ) = (T.canonicalDimension j : ℤ) := by
    unfold dimensionGrid
    push_cast
    rw [show ((1 : ℕ+) + 1) = (2 : ℕ+) from rfl, htwo, hdim]
    simp
  exact_mod_cast this
theorem rankGridInt_cassini (T : RealQuadraticUnitData K) (j : ℕ+) (m : ℕ) :
    T.rankGridInt j (m + 1) ^ 2 + T.rankGridInt j m ^ 2 -
        (T.dimensionInt (j : ℕ) - 1) * T.rankGridInt j (m + 1) *
          T.rankGridInt j m = 1 := by
  induction m with
  | zero => simp [rankGridInt]
  | succ m ih =>
      rw [rankGridInt_add_two]
      ring_nf at ih ⊢
      linear_combination ih
theorem dimensionGrid_equation (T : RealQuadraticUnitData K) (j m : ℕ+) :
    (T.canonicalDimension j + 1) * (T.rankGrid j m : ℕ) *
        (T.dimensionGrid j m - (T.rankGrid j m : ℕ)) =
      (T.dimensionGrid j m) ^ 2 - 1 := by
  have hcassini := T.rankGridInt_cassini j (m : ℕ)
  have hdim : (T.canonicalDimension j : ℤ) = T.dimensionInt (j : ℕ) :=
    Int.toNat_of_nonneg (le_of_lt (lt_trans (by norm_num) (T.dimensionInt_gt_three j)))
  have hr := T.rankGrid_coe_int j m
  have hrnext := T.rankGrid_coe_int j (m + 1)
  have hmnext : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := rfl
  have heq :
      ((T.canonicalDimension j + 1 : ℕ) : ℤ) * ((T.rankGrid j m : ℕ) : ℤ) *
          ((T.rankGrid j (m + 1) : ℕ) : ℤ) =
        (((T.rankGrid j (m + 1) : ℕ) : ℤ) + ((T.rankGrid j m : ℕ) : ℤ)) ^ 2 - 1 := by
    push_cast
    rw [hdim, hr, hrnext, hmnext]
    nlinarith [hcassini]
  unfold dimensionGrid
  rw [Nat.add_sub_cancel_right]
  have hsq : 1 ≤ ((T.rankGrid j (m + 1) : ℕ) + (T.rankGrid j m : ℕ)) ^ 2 := by
    exact Nat.one_le_pow _ _ (by positivity)
  zify [hsq]
  exact heq
theorem rankGridInt_lt_succ (T : RealQuadraticUnitData K) (j : ℕ+) (m : ℕ) :
    T.rankGridInt j m < T.rankGridInt j (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hpos : 0 < T.rankGridInt j (m + 1) := T.rankGridInt_pos j (by omega)
      have hcoef : (2 : ℤ) ≤ T.dimensionInt (j : ℕ) - 2 := by
        have := T.dimensionInt_gt_three j
        omega
      have hmul : 2 * T.rankGridInt j (m + 1) ≤
          (T.dimensionInt (j : ℕ) - 2) * T.rankGridInt j (m + 1) :=
        Int.mul_le_mul_of_nonneg_right hcoef hpos.le
      rw [show m + 1 + 1 = m + 2 by omega, T.rankGridInt_add_two j m]
      nlinarith
lemma epsilonAddInv_mul_rankGridInt (T : RealQuadraticUnitData K) (j m : ℕ+) :
    (T.epsilonReal ^ (j : ℕ) + (T.epsilonReal ^ (j : ℕ))⁻¹) *
        (T.rankGridInt j (m : ℕ) : ℝ) =
      (T.rankGridInt j ((m : ℕ) + 1) : ℝ) +
        (T.rankGridInt j ((m : ℕ) - 1) : ℝ) := by
  have hm : (m : ℕ) - 1 + 1 = (m : ℕ) := Nat.sub_add_cancel m.property
  have hrec := congrArg (fun z : ℤ ↦ (z : ℝ))
    (T.rankGridInt_add_two j ((m : ℕ) - 1))
  push_cast at hrec
  have hmnext : (m : ℕ) - 1 + 2 = (m : ℕ) + 1 := by omega
  rw [hm, hmnext] at hrec
  rw [← T.dimensionInt_sub_one_cast j]
  push_cast
  nlinarith
lemma epsilonPow_add_inv_eq_rankGridInt_sub (T : RealQuadraticUnitData K) (j m : ℕ+) :
    (T.epsilonReal ^ (j : ℕ)) ^ (m : ℕ) +
        ((T.epsilonReal ^ (j : ℕ)) ^ (m : ℕ))⁻¹ =
      (T.rankGridInt j ((m : ℕ) + 1) : ℝ) -
        (T.rankGridInt j ((m : ℕ) - 1) : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (m : ℕ) = k + 1 :=
    ⟨(m : ℕ) - 1, by symm; exact Nat.sub_add_cancel m.property⟩
  have hx : T.epsilonReal ^ (j : ℕ) ≠ 0 := ne_of_gt (T.epsilonReal_pow_pos j)
  have hsub : T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ ≠ 0 :=
    ne_of_gt (T.epsilonSub_pos j)
  apply mul_right_cancel₀ hsub
  rw [sub_mul, T.rankGridInt_mul_epsilonSub j ((m : ℕ) + 1),
    T.rankGridInt_mul_epsilonSub j ((m : ℕ) - 1)]
  rw [hk]
  simp only [Nat.add_sub_cancel]
  field_simp [hx, pow_succ]
  ring
theorem rankGridInt_add_add_one (T : RealQuadraticUnitData K) (j : ℕ+) (a b : ℕ) :
    T.rankGridInt j (a + b + 1) =
      T.rankGridInt j (a + 1) * T.rankGridInt j (b + 1) -
        T.rankGridInt j a * T.rankGridInt j b := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one =>
      have h2 : T.rankGridInt j 2 = T.dimensionInt (j : ℕ) - 1 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, rankGridInt_add_two]
        simp
      rw [show a + 1 + 1 = a + 2 from rfl, rankGridInt_add_two, h2, rankGridInt_one]
      ring
  | more b ih1 ih2 =>
      rw [show a + (b + 2) + 1 = a + b + 1 + 2 by omega,
        T.rankGridInt_add_two j (a + b + 1), show a + b + 1 + 1 = a + (b + 1) + 1 by omega,
        ih2, ih1, T.rankGridInt_add_two j (b + 1), T.rankGridInt_add_two j b]
      ring
theorem rankGridInt_two_mul_add_one (T : RealQuadraticUnitData K) (j : ℕ+) (m : ℕ) :
    T.rankGridInt j (2 * m + 1) =
      T.rankGridInt j (m + 1) ^ 2 - T.rankGridInt j m ^ 2 := by
  rw [show 2 * m + 1 = m + m + 1 by ring, T.rankGridInt_add_add_one j m m]
  ring
lemma dimensionGrid_coe_int (T : RealQuadraticUnitData K) (j m : ℕ+) :
    ((T.dimensionGrid j m : ℕ) : ℤ) =
      T.rankGridInt j ((m : ℕ) + 1) + T.rankGridInt j (m : ℕ) := by
  unfold dimensionGrid
  push_cast
  rw [T.rankGrid_coe_int j (m + 1), T.rankGrid_coe_int j m]
  rfl
theorem rankGridInt_two_mul_add_one_eq_mul_dimensionGrid (T : RealQuadraticUnitData K)
    (j m : ℕ+) :
    T.rankGridInt j (2 * (m : ℕ) + 1) =
      (T.rankGridInt j ((m : ℕ) + 1) - T.rankGridInt j (m : ℕ)) *
        (T.dimensionGrid j m : ℤ) := by
  rw [T.rankGridInt_two_mul_add_one j (m : ℕ), T.dimensionGrid_coe_int j m]
  ring
theorem rankGridInt_even_add_one_eq (T : RealQuadraticUnitData K)
    (j m : ℕ+) :
    T.rankGridInt j (2 * (m : ℕ)) + 1 =
      (T.dimensionGrid j m : ℤ) *
        (T.rankGridInt j (m : ℕ) - T.rankGridInt j ((m : ℕ) - 1)) := by
  let k := (m : ℕ) - 1
  have hk : (m : ℕ) = k + 1 := by
    dsimp [k]
    exact (Nat.sub_add_cancel m.property).symm
  have hadd := T.rankGridInt_add_add_one j (k + 1) k
  rw [show k + 1 + k + 1 = 2 * (m : ℕ) by omega] at hadd
  have hcas := T.rankGridInt_cassini j k
  have hrec := T.rankGridInt_add_two j k
  rw [T.dimensionGrid_coe_int j m]
  change T.rankGridInt j (2 * (m : ℕ)) + 1 =
      (T.rankGridInt j ((m : ℕ) + 1) + T.rankGridInt j (m : ℕ)) *
      (T.rankGridInt j (m : ℕ) - T.rankGridInt j ((m : ℕ) - 1))
  rw [hadd, hk]
  simp only [Nat.add_sub_cancel]
  linear_combination T.rankGridInt j k * hrec - hcas
theorem rankGridInt_prev_eq (T : RealQuadraticUnitData K) (j m : ℕ+) :
    T.rankGridInt j ((m : ℕ) - 1) =
      T.dimensionInt (j : ℕ) * T.rankGridInt j (m : ℕ) -
        (T.dimensionGrid j m : ℤ) := by
  have hrec := T.rankGridInt_add_two j ((m : ℕ) - 1)
  have hm : 0 < (m : ℕ) := m.property
  have hidx : ((m : ℕ) - 1) + 1 = (m : ℕ) := by omega
  have hidx' : ((m : ℕ) - 1) + 2 = (m : ℕ) + 1 := by omega
  rw [hidx, hidx'] at hrec
  rw [T.dimensionGrid_coe_int j m]
  linear_combination hrec
private lemma rankGridInt_scalar_part_aux (T : RealQuadraticUnitData K) (j : ℕ+) (k : ℕ) :
    (T.dimensionInt (j : ℕ) - 1) * T.rankGridInt j (2 * (k + 1) + 1) -
        2 * T.rankGridInt j (2 * (k + 1)) - 2 =
      (T.rankGridInt j (k + 2) + T.rankGridInt j (k + 1)) ^ 2 *
        (T.dimensionInt (j : ℕ) - 3) := by
  have hodd : T.rankGridInt j (2 * (k + 1) + 1) =
      T.rankGridInt j (k + 2) ^ 2 - T.rankGridInt j (k + 1) ^ 2 :=
    T.rankGridInt_two_mul_add_one j (k + 1)
  have heven : T.rankGridInt j (2 * (k + 1)) =
      T.rankGridInt j (k + 2) * T.rankGridInt j (k + 1) -
        T.rankGridInt j (k + 1) * T.rankGridInt j k := by
    have h := T.rankGridInt_add_add_one j (k + 1) k
    rwa [show k + 1 + k + 1 = 2 * (k + 1) by omega] at h
  have hstep := T.rankGridInt_add_two j k
  have hcassini : T.rankGridInt j (k + 2) ^ 2 + T.rankGridInt j (k + 1) ^ 2 -
      (T.dimensionInt (j : ℕ) - 1) * T.rankGridInt j (k + 2) * T.rankGridInt j (k + 1) = 1 :=
    T.rankGridInt_cassini j (k + 1)
  rw [hodd, heven]
  linear_combination (2 : ℤ) * hcassini + 2 * T.rankGridInt j (k + 1) * hstep
theorem rankGridInt_scalar_part (T : RealQuadraticUnitData K) (j m : ℕ+) :
    (T.dimensionInt (j : ℕ) - 1) * T.rankGridInt j (2 * (m : ℕ) + 1) -
        2 * T.rankGridInt j (2 * (m : ℕ)) - 2 =
      (T.dimensionGrid j m : ℤ) ^ 2 * (T.dimensionInt (j : ℕ) - 3) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (m : ℕ) = k + 1 := ⟨(m : ℕ) - 1, by have := m.pos; omega⟩
  rw [T.dimensionGrid_coe_int j m, hk]
  exact T.rankGridInt_scalar_part_aux j k
private lemma two_dvd_rankGridInt_sub (T : RealQuadraticUnitData K) (j : ℕ+)
    (hj : (2 : ℤ) ∣ T.dimensionInt (j : ℕ) - 1) (k : ℕ) :
    (2 : ℤ) ∣ T.rankGridInt j (k + 2) - T.rankGridInt j k := by
  obtain ⟨c, hc⟩ := hj
  refine ⟨c * T.rankGridInt j (k + 1) - T.rankGridInt j k, ?_⟩
  rw [rankGridInt_add_two, hc]
  ring
theorem rankGridInt_emod_two_of_two_dvd_sub_one (T : RealQuadraticUnitData K) (j : ℕ+)
    (hj : (2 : ℤ) ∣ T.dimensionInt (j : ℕ) - 1) (m : ℕ) :
    T.rankGridInt j m % 2 = (m : ℤ) % 2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 _ =>
      have hd := T.two_dvd_rankGridInt_sub j hj m
      have hm : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      omega
theorem dimensionGrid_emod_two_of_two_dvd_sub_one (T : RealQuadraticUnitData K) (j m : ℕ+)
    (hj : (2 : ℤ) ∣ T.dimensionInt (j : ℕ) - 1) :
    ((T.dimensionGrid j m : ℕ) : ℤ) % 2 = 1 := by
  rw [T.dimensionGrid_coe_int j m]
  have h1 := T.rankGridInt_emod_two_of_two_dvd_sub_one j hj ((m : ℕ) + 1)
  have h0 := T.rankGridInt_emod_two_of_two_dvd_sub_one j hj (m : ℕ)
  have hm : (((m : ℕ) + 1 : ℕ) : ℤ) = ((m : ℕ) : ℤ) + 1 := by push_cast; ring
  omega
lemma pow_succ_eq_rankGridInt_mul_sub {R : Type*} [CommRing R] (T : RealQuadraticUnitData K)
    (j : ℕ+) {z : R} (hz : z ^ 2 = ((T.dimensionInt (j : ℕ) - 1 : ℤ) : R) * z - 1) (n : ℕ) :
    z ^ (n + 1) = (T.rankGridInt j (n + 1) : R) * z - (T.rankGridInt j n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, T.rankGridInt_add_two j n]
      push_cast at hz ⊢
      linear_combination (T.rankGridInt j (n + 1) : R) * hz
theorem pow_two_mul_add_one_sub_one_eq_dimensionGrid_mul {R : Type*} [CommRing R]
    (T : RealQuadraticUnitData K) (j : ℕ+) {z : R}
    (hz : z ^ 2 = ((T.dimensionInt (j : ℕ) - 1 : ℤ) : R) * z - 1) (m : ℕ+) :
    z ^ (2 * (m : ℕ) + 1) - 1 =
      ((T.dimensionGrid j m : ℕ) : R) * (z ^ (m : ℕ) * (z - 1)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (m : ℕ) = k + 1 := ⟨(m : ℕ) - 1, by have := m.pos; omega⟩
  have hodd := T.pow_succ_eq_rankGridInt_mul_sub j hz (2 * (m : ℕ))
  have hm := T.pow_succ_eq_rankGridInt_mul_sub j hz k
  have hcoef1 := T.rankGridInt_two_mul_add_one_eq_mul_dimensionGrid j m
  have hcoef2 : T.rankGridInt j (2 * (m : ℕ)) + 1 =
      (T.dimensionGrid j m : ℤ) * (T.rankGridInt j (k + 1) - T.rankGridInt j k) := by
    have hadd := T.rankGridInt_add_add_one j (k + 1) k
    rw [show k + 1 + k + 1 = 2 * (m : ℕ) by omega] at hadd
    have hcas := T.rankGridInt_cassini j k
    have hrec := T.rankGridInt_add_two j k
    rw [T.dimensionGrid_coe_int j m, hadd, hk]
    linear_combination T.rankGridInt j k * hrec - hcas
  have hc1 := congrArg (Int.cast : ℤ → R) hcoef1
  have hc2 := congrArg (Int.cast : ℤ → R) hcoef2
  have hr := congrArg (Int.cast : ℤ → R) (T.rankGridInt_add_two j k)
  push_cast at hc1 hc2 hr hz
  rw [hk] at hc1 hc2 hodd ⊢
  rw [hodd, hm]
  linear_combination z * hc1 - hc2 -
    ((T.dimensionGrid j m : ℕ) : R) * (T.rankGridInt j (k + 1) : R) * hz +
    ((T.dimensionGrid j m : ℕ) : R) * z * hr
end RealQuadraticUnitData
end SIC
end
end

section
noncomputable section
namespace SIC
structure AdmissiblePair where
  d : ℕ
  r : ℕ
  rank_pos : 0 < r
  rank_lt : 2 * r < d - 1
  n_gt_four :
    let n := (d ^ 2 - 1) / (r * (d - r))
    4 < n
  equation :
    let n := (d ^ 2 - 1) / (r * (d - r))
    n * r * (d - r) = d ^ 2 - 1
namespace AdmissiblePair
def n (p : AdmissiblePair) : ℕ :=
  (p.d ^ 2 - 1) / (p.r * (p.d - p.r))
def ofN (d r n : ℕ) (hr : 0 < r) (hbound : 2 * r < d - 1)
    (hn4 : 4 < n) (hn : n * r * (d - r) = d ^ 2 - 1) : AdmissiblePair := by
  have hdr : 0 < d - r := by omega
  have hdenominator : 0 < r * (d - r) := Nat.mul_pos hr hdr
  have hn_eq : (d ^ 2 - 1) / (r * (d - r)) = n := by
    apply Nat.div_eq_of_eq_mul_left hdenominator
    simpa only [Nat.mul_assoc] using hn.symm
  refine ⟨d, r, hr, hbound, ?_, ?_⟩
  · simpa only [hn_eq] using hn4
  · simpa only [hn_eq] using hn
lemma n_unique (p : AdmissiblePair) (m : ℕ)
    (hm : m * p.r * (p.d - p.r) = p.d ^ 2 - 1) : m = p.n := by
  have hbound := p.rank_lt
  have hdr : 0 < p.d - p.r := by omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p.rank_pos hdr)
  simpa only [n, Nat.mul_assoc] using hm.trans p.equation.symm
lemma rank_lt_d (p : AdmissiblePair) : p.r < p.d := by
  have := p.rank_pos
  have := p.rank_lt
  omega
lemma three_lt_d (p : AdmissiblePair) : 3 < p.d := by
  have := p.rank_pos
  have := p.rank_lt
  omega
instance (p : AdmissiblePair) : NeZero p.d :=
  ⟨by have := p.three_lt_d; omega⟩
lemma four_lt_n (p : AdmissiblePair) : 4 < p.n :=
  p.n_gt_four
lemma equation_int (p : AdmissiblePair) :
    (p.n : ℤ) * (p.r : ℤ) * ((p.d : ℤ) - (p.r : ℤ)) = (p.d : ℤ) ^ 2 - 1 := by
  have h : p.n * p.r * (p.d - p.r) = p.d ^ 2 - 1 := p.equation
  have hrd : p.r ≤ p.d := p.rank_lt_d.le
  have hd : 1 ≤ p.d ^ 2 := Nat.one_le_pow _ _ (by have := p.three_lt_d; omega)
  zify [hrd, hd] at h
  exact h
theorem coprime_r_d (p : AdmissiblePair) : Nat.Coprime p.r p.d := by
  have hr : (Nat.gcd p.r p.d : ℤ) ∣ (p.r : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd : (Nat.gcd p.r p.d : ℤ) ∣ (p.d : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h1 : (Nat.gcd p.r p.d : ℤ) ∣ (p.d : ℤ) ^ 2 - 1 :=
    p.equation_int ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_left hr _) _
  have h2 : (Nat.gcd p.r p.d : ℤ) ∣ (p.d : ℤ) ^ 2 := Dvd.dvd.pow hd two_ne_zero
  have h3 : (Nat.gcd p.r p.d : ℤ) ∣ 1 := by simpa using dvd_sub h2 h1
  exact Nat.dvd_one.mp (by exact_mod_cast h3)
theorem coprime_n_d (p : AdmissiblePair) : Nat.Coprime p.n p.d := by
  have hn : (Nat.gcd p.n p.d : ℤ) ∣ (p.n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd : (Nat.gcd p.n p.d : ℤ) ∣ (p.d : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h1 : (Nat.gcd p.n p.d : ℤ) ∣ (p.d : ℤ) ^ 2 - 1 :=
    p.equation_int ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_right hn _) _
  have h2 : (Nat.gcd p.n p.d : ℤ) ∣ (p.d : ℤ) ^ 2 := Dvd.dvd.pow hd two_ne_zero
  have h3 : (Nat.gcd p.n p.d : ℤ) ∣ 1 := by simpa using dvd_sub h2 h1
  exact Nat.dvd_one.mp (by exact_mod_cast h3)
theorem odd_r_of_even_d (p : AdmissiblePair) (hd : Even p.d) : Odd p.r := by
  rcases Nat.even_or_odd p.r with hr | hr
  · exact absurd (p.coprime_r_d ▸ Nat.dvd_gcd hr.two_dvd hd.two_dvd) (by norm_num)
  · exact hr
theorem odd_n_of_even_d (p : AdmissiblePair) (hd : Even p.d) : Odd p.n := by
  rcases Nat.even_or_odd p.n with hn | hn
  · exact absurd (p.coprime_n_d ▸ Nat.dvd_gcd hn.two_dvd hd.two_dvd) (by norm_num)
  · exact hn
def rankOne (d : ℕ) (hd : d > 3) : AdmissiblePair := by
  apply ofN d 1 (d + 1) Nat.one_pos (by omega) (by omega)
  have h1 : 1 ≤ d := by omega
  have h2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (by omega)
  zify [h1, h2]
  ring
end AdmissiblePair
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
structure BinaryQF where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq
namespace BinaryQF
theorem ext {x y : BinaryQF} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

def eval (Q : BinaryQF) (x y : ℤ) : ℤ := Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2
@[simp]
lemma eval_neg (Q : BinaryQF) (x y : ℤ) : Q.eval (-x) (-y) = Q.eval x y := by
  simp only [eval]
  ring
def toQuadraticForm (Q : BinaryQF) : QuadraticForm ℤ (Fin 2 → ℤ) :=
  Q.a • QuadraticMap.proj 0 0 + Q.b • QuadraticMap.proj 0 1 +
    Q.c • QuadraticMap.proj 1 1
@[simp]
lemma toQuadraticForm_apply (Q : BinaryQF) (v : Fin 2 → ℤ) :
    Q.toQuadraticForm v = Q.eval (v 0) (v 1) := by
  simp [toQuadraticForm, eval, pow_two]
  ring
lemma toQuadraticForm_injective : Function.Injective toQuadraticForm := by
  intro Q Q' h
  have ha : Q.a = Q'.a := by
    simpa [eval] using DFunLike.congr_fun h ![(1 : ℤ), 0]
  have hc : Q.c = Q'.c := by
    simpa [eval] using DFunLike.congr_fun h ![(0 : ℤ), 1]
  have habc : Q.a + Q.b + Q.c = Q'.a + Q'.b + Q'.c := by
    simpa [eval] using DFunLike.congr_fun h ![(1 : ℤ), 1]
  have hb : Q.b = Q'.b := by omega
  cases Q
  cases Q'
  simp_all
def disc (Q : BinaryQF) : ℤ := discrim Q.a Q.b Q.c
lemma disc_eq_coefficients (Q : BinaryQF) : Q.disc = Q.b ^ 2 - 4 * Q.a * Q.c := by
  simp [disc, discrim]
lemma disc_cast_eq_coefficients (Q : BinaryQF) :
    (Q.disc : ℝ) = (Q.b : ℝ) ^ 2 - 4 * Q.a * Q.c := by
  rw [disc_eq_coefficients]; push_cast; ring
def twiceSQ (Q : BinaryQF) : (Matrix (Fin 2) (Fin 2) ℤ) :=
  !![-Q.b, -2 * Q.c; 2 * Q.a, Q.b]
lemma twiceSQ_injective : Function.Injective twiceSQ := by
  intro Q Q' h
  have hb := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 0 0) h
  have hc := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 0 1) h
  have ha := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 1 0) h
  simp [twiceSQ] at ha hb hc
  have ha' : Q.a = Q'.a := by omega
  have hc' : Q.c = Q'.c := by omega
  cases Q
  cases Q'
  simp_all
@[simp]
lemma twiceSQ_inj {Q Q' : BinaryQF} : Q.twiceSQ = Q'.twiceSQ ↔ Q = Q' :=
  twiceSQ_injective.eq_iff
def IsConductor (Q : BinaryQF) (Δ₀ : ℤ) (f : ℕ) : Prop :=
  IsFundamentalDiscriminant Δ₀ ∧ 0 < Δ₀ ∧ 0 < f ∧
    Q.disc = (f : ℤ) ^ 2 * Δ₀
lemma IsConductor.disc_eq {Q : BinaryQF} {Δ₀ : ℤ} {f : ℕ}
    (h : Q.IsConductor Δ₀ f) : Q.disc = (f : ℤ) ^ 2 * Δ₀ :=
  h.2.2.2
def IsPrimitive (Q : BinaryQF) : Prop :=
  Int.gcd (Int.gcd Q.a Q.b) Q.c = 1
def IsIndefinite (Q : BinaryQF) : Prop := 0 < Q.disc
def IsIrreducible (Q : BinaryQF) : Prop := ¬ IsSquare Q.disc
def IsAdmissible (Q : BinaryQF) : Prop :=
  Q.IsPrimitive ∧ Q.IsIndefinite ∧ Q.IsIrreducible
lemma IsAdmissible.isPrimitive {Q : BinaryQF} (hQ : Q.IsAdmissible) : Q.IsPrimitive :=
  hQ.1
lemma IsAdmissible.isIndefinite {Q : BinaryQF} (hQ : Q.IsAdmissible) : Q.IsIndefinite :=
  hQ.2.1
lemma IsAdmissible.isIrreducible {Q : BinaryQF} (hQ : Q.IsAdmissible) : Q.IsIrreducible :=
  hQ.2.2
lemma isAdmissible_of_disc {Q : BinaryQF} (hprim : Q.IsPrimitive) (hpos : 0 < Q.disc)
    (hnsq : ¬ IsSquare Q.disc) : Q.IsAdmissible :=
  ⟨hprim, hpos, hnsq⟩
lemma IsIndefinite.disc_pos {Q : BinaryQF} (hQ : Q.IsIndefinite) : 0 < Q.disc :=
  hQ
lemma IsAdmissible.disc_pos {Q : BinaryQF} (hQ : Q.IsAdmissible) : 0 < Q.disc :=
  hQ.isIndefinite.disc_pos
noncomputable def rootPlus (Q : BinaryQF) : ℝ :=
  (-Q.b + Real.sqrt Q.disc) / (2 * Q.a)
noncomputable def rootMinus (Q : BinaryQF) : ℝ :=
  (-Q.b - Real.sqrt Q.disc) / (2 * Q.a)
lemma two_mul_a_mul_rootPlus (Q : BinaryQF) (ha : Q.a ≠ 0) :
    2 * (Q.a : ℝ) * Q.rootPlus = -(Q.b : ℝ) + Real.sqrt Q.disc := by
  have ha' : (Q.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [rootPlus]
  field_simp
lemma IsIrreducible.a_ne_zero {Q : BinaryQF} (hQ : Q.IsIrreducible) : Q.a ≠ 0 := by
  intro ha
  apply hQ
  refine ⟨Q.b, ?_⟩
  simp [disc, discrim, ha, pow_two]
lemma IsAdmissible.a_ne_zero {Q : BinaryQF} (hQ : Q.IsAdmissible) : Q.a ≠ 0 :=
  hQ.isIrreducible.a_ne_zero
lemma IsIrreducible.rootPlus_irrational {Q : BinaryQF} (hQ : Q.IsIrreducible)
    (hdisc : 0 ≤ Q.disc) : Irrational Q.rootPlus := by
  have hsqrt : Irrational (Real.sqrt Q.disc) :=
    (irrational_sqrt_intCast_iff_of_nonneg hdisc).2 hQ
  have hden : (2 * Q.a : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hQ.a_ne_zero
  rw [rootPlus]
  simpa only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat] using
    (hsqrt.intCast_add (-Q.b)).div_intCast hden
lemma IsAdmissible.rootPlus_irrational {Q : BinaryQF} (hQ : Q.IsAdmissible) :
    Irrational Q.rootPlus :=
  hQ.isIrreducible.rootPlus_irrational hQ.disc_pos.le
lemma rootPlus_satisfies_quadratic_of_disc_nonneg (Q : BinaryQF)
    (ha : Q.a ≠ 0) (hdisc : 0 ≤ Q.disc) :
    Q.a * Q.rootPlus ^ 2 + Q.b * Q.rootPlus + Q.c = 0 := by
  have ha' : (Q.a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hdisc' : (0 : ℝ) ≤ Q.disc := by exact_mod_cast hdisc
  have hsqrt : discrim (Q.a : ℝ) Q.b Q.c =
      Real.sqrt Q.disc * Real.sqrt Q.disc := by
    calc
      _ = (Q.disc : ℝ) := by rw [discrim, disc_cast_eq_coefficients]
      _ = Real.sqrt Q.disc ^ 2 := (Real.sq_sqrt hdisc').symm
      _ = _ := pow_two _
  simpa only [pow_two] using
    (quadratic_eq_zero_iff ha' hsqrt Q.rootPlus).2 (Or.inl rfl)
lemma rootMinus_satisfies_quadratic_of_disc_nonneg (Q : BinaryQF)
    (ha : Q.a ≠ 0) (hdisc : 0 ≤ Q.disc) :
    Q.a * Q.rootMinus ^ 2 + Q.b * Q.rootMinus + Q.c = 0 := by
  have ha' : (Q.a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hdisc' : (0 : ℝ) ≤ Q.disc := by exact_mod_cast hdisc
  have hsqrt : discrim (Q.a : ℝ) Q.b Q.c =
      Real.sqrt Q.disc * Real.sqrt Q.disc := by
    calc
      _ = (Q.disc : ℝ) := by rw [discrim, disc_cast_eq_coefficients]
      _ = Real.sqrt Q.disc ^ 2 := (Real.sq_sqrt hdisc').symm
      _ = _ := pow_two _
  simpa only [pow_two] using
    (quadratic_eq_zero_iff ha' hsqrt Q.rootMinus).2 (Or.inr rfl)
lemma rootPlus_satisfies_quadratic (Q : BinaryQF) (hQ : Q.IsAdmissible) :
    Q.a * Q.rootPlus ^ 2 + Q.b * Q.rootPlus + Q.c = 0 :=
  rootPlus_satisfies_quadratic_of_disc_nonneg Q hQ.a_ne_zero hQ.disc_pos.le
lemma rootMinus_satisfies_quadratic (Q : BinaryQF) (hQ : Q.IsAdmissible) :
    Q.a * Q.rootMinus ^ 2 + Q.b * Q.rootMinus + Q.c = 0 :=
  rootMinus_satisfies_quadratic_of_disc_nonneg Q hQ.a_ne_zero hQ.disc_pos.le
lemma two_mul_a_mul_rootMinus (Q : BinaryQF) (ha : Q.a ≠ 0) :
    2 * (Q.a : ℝ) * Q.rootMinus = -(Q.b : ℝ) - Real.sqrt Q.disc := by
  have ha' : (Q.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [rootMinus]
  field_simp
lemma rootPlus_add_rootMinus {Q : BinaryQF} (ha : Q.a ≠ 0) :
    Q.rootPlus + Q.rootMinus = -(Q.b : ℝ) / Q.a := by
  have ha' : (Q.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  simp only [rootPlus, rootMinus]
  field_simp
  ring
lemma rootPlus_mul_rootMinus {Q : BinaryQF} (ha : Q.a ≠ 0) (hdisc : 0 ≤ Q.disc) :
    Q.rootPlus * Q.rootMinus = (Q.c : ℝ) / Q.a := by
  have ha' : (Q.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hs2 : Real.sqrt (Q.disc : ℝ) ^ 2 = (Q.disc : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hdisc)
  simp only [rootPlus, rootMinus]
  field_simp
  nlinarith [hs2, disc_cast_eq_coefficients Q]
lemma quadratic_factorization (Q : BinaryQF) (x : ℝ) (ha : Q.a ≠ 0) (hdisc : 0 ≤ Q.disc) :
    (Q.a : ℝ) * x ^ 2 + Q.b * x + Q.c = Q.a * (x - Q.rootPlus) * (x - Q.rootMinus) := by
  have ha' : (Q.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hsum := rootPlus_add_rootMinus ha
  have hprod := rootPlus_mul_rootMinus ha hdisc
  rw [eq_div_iff ha'] at hsum hprod
  linear_combination x * hsum - hprod
lemma eval_one_factorization (Q : BinaryQF) (x : ℤ) (ha : Q.a ≠ 0) (hdisc : 0 ≤ Q.disc) :
    (Q.eval x 1 : ℝ) = Q.a * ((x : ℝ) - Q.rootPlus) * ((x : ℝ) - Q.rootMinus) := by
  rw [← quadratic_factorization Q x ha hdisc]
  simp [eval]
lemma eq_of_rootPlus_eq_of_disc_eq {Q Q' : BinaryQF} (hQ : Q.IsIrreducible) (hdisc : 0 ≤ Q.disc)
    (ha : 0 < Q.a) (ha' : 0 < Q'.a) (hd : Q'.disc = Q.disc) (hρ : Q'.rootPlus = Q.rootPlus) :
    Q' = Q := by
  have hsqrt : Irrational (Real.sqrt Q.disc) :=
    (irrational_sqrt_intCast_iff_of_nonneg hdisc).2 hQ
  have h1 := two_mul_a_mul_rootPlus Q ha.ne'
  have h2 := two_mul_a_mul_rootPlus Q' ha'.ne'
  rw [hd, hρ] at h2
  have hlin : ((Q.a - Q'.a : ℤ) : ℝ) * Real.sqrt Q.disc =
      ((Q.a * Q'.b - Q'.a * Q.b : ℤ) : ℝ) := by
    push_cast
    linear_combination (Q'.a : ℝ) * h1 - (Q.a : ℝ) * h2
  have haa : Q.a = Q'.a := by
    by_contra hne
    exact (hsqrt.intCast_mul (sub_ne_zero.mpr hne))
      ⟨(Q.a * Q'.b - Q'.a * Q.b : ℤ), by rw [hlin]; push_cast; ring⟩
  have hbb : Q.b = Q'.b := by
    have h0 : (Q'.a * Q'.b - Q'.a * Q.b : ℤ) = 0 := by
      have := hlin
      rw [haa, sub_self, Int.cast_zero, zero_mul] at this
      exact_mod_cast this.symm
    have : Q'.a * (Q'.b - Q.b) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha'.ne'
    · linarith
  have hcc : Q.c = Q'.c := by
    rw [disc_eq_coefficients, disc_eq_coefficients, ← haa, ← hbb] at hd
    have : 4 * Q.a * (Q.c - Q'.c) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · linarith
  exact (BinaryQF.ext haa hbb hcc).symm
def sign (Q : BinaryQF) : ℤ := Int.sign Q.a
def signMatrix (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ :=
  let γ := M 1 0
  let δ := M 1 1
  if γ ≠ 0 then Int.sign γ else Int.sign δ
@[simp]
lemma signMatrix_of_lowerLeft_ne {M : (Matrix (Fin 2) (Fin 2) ℤ)} (h : M 1 0 ≠ 0) :
    signMatrix M = Int.sign (M 1 0) := by
  simp [signMatrix, h]
end BinaryQF
end SIC
end
end

section
noncomputable section
open scoped NumberField
namespace SIC
open NumberField NumberField.InfinitePlace
namespace RealQuadraticFieldData
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
noncomputable def selectedReal (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ) : ℝ :=
  realEmbeddingAt K F.place (u : K)
lemma selectedReal_inv (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ) :
    F.selectedReal u⁻¹ = (F.selectedReal u)⁻¹ := by
  unfold selectedReal
  rw [← zpow_neg_one u, NumberField.Units.coe_zpow, zpow_neg_one, map_inv₀]
lemma selectedReal_neg (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ) :
    F.selectedReal (-u) = -F.selectedReal u := by
  unfold selectedReal
  change (realEmbeddingAt K F.place) ((-(u : NumberField.RingOfIntegers K) :
    NumberField.RingOfIntegers K) : K) = _
  simp
lemma selectedReal_zpow (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ) (k : ℤ) :
    F.selectedReal (u ^ k) = F.selectedReal u ^ k := by
  unfold selectedReal
  rw [NumberField.Units.coe_zpow, map_zpow₀]
lemma selectedReal_pow (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ) (n : ℕ) :
    F.selectedReal (u ^ n) = F.selectedReal u ^ n := by
  unfold selectedReal
  rw [NumberField.Units.coe_pow, map_pow]
lemma selectedReal_injective (F : RealQuadraticFieldData K) :
    Function.Injective F.selectedReal := by
  intro u v huv
  apply NumberField.Units.coe_injective K
  apply (realEmbeddingAt K F.place).injective
  exact huv
noncomputable def rawReal (F : RealQuadraticFieldData K) : ℝ :=
  F.selectedReal F.rawFundamentalUnit
lemma rawReal_ne_zero (F : RealQuadraticFieldData K) : F.rawReal ≠ 0 := by
  exact map_ne_zero (realEmbeddingAt K F.place) |>.mpr
    (NumberField.Units.coe_ne_zero F.rawFundamentalUnit)
lemma abs_rawReal_ne_one (F : RealQuadraticFieldData K) : |F.rawReal| ≠ 1 := by
  intro h
  have hvalue : F.rawReal = 1 ∨ F.rawReal = -1 :=
    (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp h
  apply F.rawFundamentalUnit_not_mem_torsion
  rw [NumberField.Units.mem_torsion K]
  intro w
  rcases hvalue with hvalue | hvalue
  · have hu : F.rawFundamentalUnit = 1 := by
      apply F.selectedReal_injective
      simpa [rawReal, selectedReal] using hvalue
    simp [hu]
  · have hu : F.rawFundamentalUnit = -1 := by
      apply F.selectedReal_injective
      simpa [rawReal, selectedReal] using hvalue
    rw [hu]
    rw [← norm_embedding_of_isReal
      (NumberField.IsTotallyReal.isReal w) ((-1 : (NumberField.RingOfIntegers K)ˣ) : K)]
    simp
lemma selectedReal_eq_abs_rawReal_zpow_of_pos (F : RealQuadraticFieldData K)
    (x : (NumberField.RingOfIntegers K)ˣ) (k : ℤ)
    (hx : x = F.rawFundamentalUnit ^ k ∨ x = -(F.rawFundamentalUnit ^ k))
    (hpos : 0 < F.selectedReal x) :
    F.selectedReal x = |F.rawReal| ^ k := by
  rcases hx with rfl | rfl
  · have hpraw : F.selectedReal (F.rawFundamentalUnit ^ k) = F.rawReal ^ k := by
      rw [F.selectedReal_zpow]
      rfl
    rw [hpraw] at hpos
    rw [F.selectedReal_zpow]
    change F.rawReal ^ k = |F.rawReal| ^ k
    rw [← abs_of_pos hpos, abs_zpow]
  · have hpraw : F.selectedReal (-(F.rawFundamentalUnit ^ k)) = -(F.rawReal ^ k) := by
      rw [F.selectedReal_neg, F.selectedReal_zpow]
      rfl
    rw [hpraw] at hpos
    rw [F.selectedReal_neg, F.selectedReal_zpow]
    change -(F.rawReal ^ k) = |F.rawReal| ^ k
    rw [← abs_of_pos hpos, abs_neg, abs_zpow]
noncomputable def expansiveRaw (F : RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  if 1 < |F.rawReal| then F.rawFundamentalUnit else F.rawFundamentalUnit⁻¹
noncomputable def positiveRaw (F : RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  if 0 < F.selectedReal F.expansiveRaw then F.expansiveRaw else -F.expansiveRaw
lemma one_lt_abs_selectedReal_expansiveRaw (F : RealQuadraticFieldData K) :
    1 < |F.selectedReal F.expansiveRaw| := by
  by_cases h : 1 < |F.rawReal|
  · unfold expansiveRaw
    rw [ite_eq_left h]
    change 1 < |F.rawReal|
    exact h
  · have hpos : 0 < |F.rawReal| := abs_pos.mpr F.rawReal_ne_zero
    have hlt : |F.rawReal| < 1 :=
      lt_of_le_of_ne (le_of_not_gt h) F.abs_rawReal_ne_one
    unfold expansiveRaw
    rw [ite_eq_right h, F.selectedReal_inv, abs_inv]
    exact (one_lt_inv₀ hpos).mpr hlt
lemma selectedReal_positiveRaw_eq_abs (F : RealQuadraticFieldData K) :
    F.selectedReal F.positiveRaw = |F.selectedReal F.expansiveRaw| := by
  by_cases h : 0 < F.selectedReal F.expansiveRaw
  · unfold positiveRaw
    rw [ite_eq_left h]
    exact (abs_of_pos h).symm
  · have hne : F.selectedReal F.expansiveRaw ≠ 0 := by
      unfold selectedReal
      exact map_ne_zero (realEmbeddingAt K F.place) |>.mpr
        (NumberField.Units.coe_ne_zero F.expansiveRaw)
    have hneg : F.selectedReal F.expansiveRaw < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) hne
    unfold positiveRaw
    rw [ite_eq_right h, F.selectedReal_neg]
    exact (abs_of_neg hneg).symm
lemma one_lt_selectedReal_positiveRaw (F : RealQuadraticFieldData K) :
    1 < F.selectedReal F.positiveRaw := by
  rw [F.selectedReal_positiveRaw_eq_abs]
  exact F.one_lt_abs_selectedReal_expansiveRaw
lemma selectedReal_positiveRaw_eq (F : RealQuadraticFieldData K) :
    F.selectedReal F.positiveRaw =
      if 1 < |F.rawReal| then |F.rawReal| else |F.rawReal|⁻¹ := by
  rw [F.selectedReal_positiveRaw_eq_abs]
  by_cases h : 1 < |F.rawReal|
  · unfold expansiveRaw
    rw [ite_eq_left h, ite_eq_left h]
    rfl
  · unfold expansiveRaw
    rw [ite_eq_right h, ite_eq_right h, F.selectedReal_inv, abs_inv]
    rfl
lemma exists_eq_positiveRaw_pow (F : RealQuadraticFieldData K)
    (x : (NumberField.RingOfIntegers K)ˣ) (hx : 1 < F.selectedReal x) :
    ∃ n : ℕ, 0 < n ∧ x = F.positiveRaw ^ n := by
  obtain ⟨k, hk⟩ := F.exists_eq_rawFundamentalUnit_zpow_or_neg x
  have hxpos : 0 < F.selectedReal x := lt_trans Real.zero_lt_one hx
  have hxvalue : F.selectedReal x = |F.rawReal| ^ k :=
    F.selectedReal_eq_abs_rawReal_zpow_of_pos x k hk hxpos
  have hqpos : 0 < |F.rawReal| := abs_pos.mpr F.rawReal_ne_zero
  by_cases hq : 1 < |F.rawReal|
  · have hkpos : 0 < k := (one_lt_zpow_iff_right₀ hq).mp (hxvalue ▸ hx)
    obtain ⟨n, hkn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hkpos)
    have hn : 0 < n := by omega
    refine ⟨n, hn, F.selectedReal_injective ?_⟩
    rw [F.selectedReal_pow, F.selectedReal_positiveRaw_eq, ite_eq_left hq, hxvalue,
      hkn, zpow_natCast]
  · have hqne : |F.rawReal| ≠ 1 := F.abs_rawReal_ne_one
    have hqlt : |F.rawReal| < 1 := lt_of_le_of_ne (le_of_not_gt hq) hqne
    have hkneg : k < 0 :=
      (one_lt_zpow_iff_right_of_lt_one₀ hqpos hqlt).mp (hxvalue ▸ hx)
    obtain ⟨n, hnk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr (le_of_lt hkneg))
    have hn : 0 < n := by omega
    have hk_eq : k = -(n : ℤ) := by omega
    refine ⟨n, hn, F.selectedReal_injective ?_⟩
    rw [F.selectedReal_pow, F.selectedReal_positiveRaw_eq, ite_eq_right hq, hxvalue,
      hk_eq, zpow_neg, zpow_natCast, inv_pow]
lemma norm_positiveRaw_eq_one_or_neg_one (F : RealQuadraticFieldData K) :
    Algebra.norm ℚ (F.positiveRaw : K) = 1 ∨
      Algebra.norm ℚ (F.positiveRaw : K) = -1 :=
  (abs_eq (zero_le_one : (0 : ℚ) ≤ 1)).mp
    (NumberField.Units.norm K F.positiveRaw)
noncomputable def epsilon (F : RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  if Algebra.norm ℚ (F.positiveRaw : K) = 1 then F.positiveRaw else F.positiveRaw ^ 2
lemma epsilon_norm_eq_one (F : RealQuadraticFieldData K) :
    Algebra.norm ℚ (F.epsilon : K) = 1 := by
  by_cases hnorm : Algebra.norm ℚ (F.positiveRaw : K) = 1
  · simp [epsilon, hnorm]
  · have hnorm_neg : Algebra.norm ℚ (F.positiveRaw : K) = -1 :=
      F.norm_positiveRaw_eq_one_or_neg_one.resolve_left hnorm
    unfold epsilon
    rw [ite_eq_right hnorm]
    rw [show ((F.positiveRaw ^ 2 : (NumberField.RingOfIntegers K)ˣ) : K) =
      (F.positiveRaw : K) ^ 2 from NumberField.Units.coe_pow F.positiveRaw 2,
      map_pow, hnorm_neg]
    norm_num
lemma one_lt_selectedReal_epsilon (F : RealQuadraticFieldData K) :
    1 < F.selectedReal F.epsilon := by
  by_cases hnorm : Algebra.norm ℚ (F.positiveRaw : K) = 1
  · simpa [epsilon, hnorm] using F.one_lt_selectedReal_positiveRaw
  · unfold epsilon
    rw [ite_eq_right hnorm, F.selectedReal_pow]
    nlinarith [F.one_lt_selectedReal_positiveRaw]
lemma epsilon_minimal (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ)
    (hu_norm : Algebra.norm ℚ (u : K) = 1)
    (hu_gt_one : 1 < F.selectedReal u) :
    F.selectedReal F.epsilon ≤ F.selectedReal u := by
  obtain ⟨n, hn, hu⟩ := F.exists_eq_positiveRaw_pow u hu_gt_one
  have hbase : 1 ≤ F.selectedReal F.positiveRaw :=
    le_of_lt F.one_lt_selectedReal_positiveRaw
  by_cases hnorm : Algebra.norm ℚ (F.positiveRaw : K) = 1
  · rw [epsilon, ite_eq_left hnorm, hu, F.selectedReal_pow]
    simpa using pow_le_pow_right₀ hbase (show 1 ≤ n by omega)
  · have hn_ne_one : n ≠ 1 := by
      intro hn_one
      subst n
      simp only [pow_one] at hu
      subst u
      exact hnorm hu_norm
    have hn_two : 2 ≤ n := by omega
    rw [epsilon, ite_eq_right hnorm, hu, F.selectedReal_pow, F.selectedReal_pow]
    exact pow_le_pow_right₀ hbase hn_two
lemma epsilon_isFundamental (F : RealQuadraticFieldData K) :
    IsFundamentalPositiveNormUnit F.place F.epsilon := by
  refine ⟨F.epsilon_norm_eq_one, ?_, ?_⟩
  · exact F.one_lt_selectedReal_epsilon
  · intro u hu_norm hu_one
    exact F.epsilon_minimal u hu_norm hu_one
noncomputable def toRealQuadraticUnitData (F : RealQuadraticFieldData K) :
    RealQuadraticUnitData K where
  toRealQuadraticFieldData := F
  epsilon := F.epsilon
  epsilon_isFundamental := F.epsilon_isFundamental
end RealQuadraticFieldData
end SIC
end
end

section
noncomputable section
namespace SIC
abbrev RankOneDimension := {d : ℕ // 3 < d}
instance RankOneDimension.instNeZero (d : RankOneDimension) : NeZero (d : ℕ) :=
  ⟨(lt_trans (by decide : 0 < 3) d.property).ne'⟩
def rankOneRadicand (d : ℕ) : ℤ :=
  ((d : ℤ) + 1) * ((d : ℤ) - 3)
lemma rankOneRadicand_pos (d : ℕ) (hd : 3 < d) : 0 < rankOneRadicand d := by
  have h1 : (0 : ℤ) < (d : ℤ) + 1 := by omega
  have h2 : (0 : ℤ) < (d : ℤ) - 3 := by omega
  exact mul_pos h1 h2
lemma rankOneRadicand_not_square (d : ℕ) (hd : 3 < d) :
    ¬ IsSquare (rankOneRadicand d) := by
  intro ⟨r, hr⟩
  have hrr : r * r = (d : ℤ) ^ 2 - 2 * (d : ℤ) - 3 := by
    rw [rankOneRadicand] at hr
    nlinarith
  have hlo : ((d : ℤ) - 2) ^ 2 < r * r := by nlinarith
  have hhi : r * r < ((d : ℤ) - 1) ^ 2 := by nlinarith
  have hab1 : (d : ℤ) - 2 ≥ 0 := by omega
  have hab2 : |r| ≥ 0 := abs_nonneg r
  have h1 : (d : ℤ) - 2 < |r| := by
    nlinarith [sq_abs r]
  have h2 : |r| < (d : ℤ) - 1 := by
    nlinarith [sq_abs r, sq_abs ((d : ℤ) - 1)]
  omega
def rankOneRoot (d : ℕ) : ℝ :=
  ((d : ℝ) - 1 + Real.sqrt (rankOneRadicand d)) / 2
def rankOneConjugateRoot (d : ℕ) : ℝ :=
  ((d : ℝ) - 1 - Real.sqrt (rankOneRadicand d)) / 2
lemma rankOneRoot_satisfies_quadratic (d : ℕ) (hd : 3 < d) :
    rankOneRoot d ^ 2 - ((d : ℝ) - 1) * rankOneRoot d + 1 = 0 := by
  have hdisc : (0 : ℝ) ≤ rankOneRadicand d := by
    exact_mod_cast (le_of_lt (rankOneRadicand_pos d hd))
  have hsqrt := Real.sq_sqrt hdisc
  rw [rankOneRoot]
  have hcast : (rankOneRadicand d : ℝ) = ((d : ℝ) + 1) * ((d : ℝ) - 3) := by
    simp [rankOneRadicand]
  rw [hcast] at hsqrt
  rw [hcast]
  nlinarith
lemma one_lt_rankOneRoot (d : ℕ) (hd : 3 < d) : 1 < rankOneRoot d := by
  have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 0 ≤ Real.sqrt (rankOneRadicand d) := Real.sqrt_nonneg _
  rw [rankOneRoot]
  nlinarith
lemma rankOneRoot_add_conjugate (d : ℕ) :
    rankOneRoot d + rankOneConjugateRoot d = (d : ℝ) - 1 := by
  simp [rankOneRoot, rankOneConjugateRoot]
  ring
lemma rankOneRoot_mul_conjugate (d : ℕ) (hd : 3 < d) :
    rankOneRoot d * rankOneConjugateRoot d = 1 := by
  have hquad := rankOneRoot_satisfies_quadratic d hd
  have hsum := rankOneRoot_add_conjugate d
  linear_combination -hquad + rankOneRoot d * hsum
lemma rankOneConjugateRoot_eq_inv (d : ℕ) (hd : 3 < d) :
    rankOneConjugateRoot d = (rankOneRoot d)⁻¹ := by
  have hroot : rankOneRoot d ≠ 0 :=
    ne_of_gt (lt_trans Real.zero_lt_one (one_lt_rankOneRoot d hd))
  rw [inv_eq_one_div]
  apply (eq_div_iff hroot).2
  simpa [mul_comm] using rankOneRoot_mul_conjugate d hd
lemma inv_rankOneRoot (d : ℕ) (hd : 3 < d) :
    (rankOneRoot d)⁻¹ = (d : ℝ) - 1 - rankOneRoot d := by
  rw [← rankOneConjugateRoot_eq_inv d hd]
  simp [rankOneRoot, rankOneConjugateRoot]
  ring
lemma rankOneRoot_add_inv (d : ℕ) (hd : 3 < d) :
    rankOneRoot d + (rankOneRoot d)⁻¹ = (d : ℝ) - 1 := by
  rw [inv_rankOneRoot d hd]
  ring
namespace RealQuadraticUnitData
lemma exists_canonicalDimension_eq_of_rankOneUnit
    {d : ℕ} (hd : 3 < d) {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (T : RealQuadraticUnitData K)
    (u : (NumberField.RingOfIntegers K)ˣ)
    (hu_norm : Algebra.norm ℚ (u : K) = 1)
    (hu_root : realEmbeddingAt K T.place (u : K) = rankOneRoot d) :
    ∃ j : ℕ+, T.canonicalDimension j = d ∧ u = T.epsilon ^ (j : ℕ) := by
  have hu_one : 1 < realEmbeddingAt K T.place (u : K) := by
    rw [hu_root]
    exact one_lt_rankOneRoot d hd
  obtain ⟨j, hu⟩ := T.exists_eq_epsilon_pow u hu_norm hu_one
  have hroot : rankOneRoot d = T.epsilonReal ^ (j : ℕ) := by
    rw [← hu_root, hu, NumberField.Units.coe_pow, map_pow]
    rfl
  have hdim : T.IsDimensionTowerValue j d := by
    change (d : ℝ) = T.epsilonReal ^ (j : ℕ) +
      (T.epsilonReal ^ (j : ℕ))⁻¹ + 1
    rw [← hroot]
    linarith [rankOneRoot_add_inv d hd]
  exact ⟨j, (T.canonicalDimension_spec j).unique hdim, hu⟩
lemma exists_rankOneLevel_of_rankOneUnit
    {d : ℕ} (hd : 3 < d) {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (T : RealQuadraticUnitData K)
    (u : (NumberField.RingOfIntegers K)ˣ)
    (hu_norm : Algebra.norm ℚ (u : K) = 1)
    (hu_root : realEmbeddingAt K T.place (u : K) = rankOneRoot d) :
    ∃ L : T.RankOneLevel d, u = T.epsilon ^ (L.j : ℕ) := by
  obtain ⟨j, hj, hu⟩ :=
    T.exists_canonicalDimension_eq_of_rankOneUnit hd u hu_norm hu_root
  subst d
  exact ⟨T.canonicalRankOneLevel j, hu⟩
end RealQuadraticUnitData
end SIC
end
end

section
noncomputable section
open scoped NumberField Polynomial ComplexConjugate
namespace SIC
open Polynomial NumberField NumberField.InfinitePlace
def rankOnePolynomialInt (d : ℕ) : ℤ[X] :=
  X ^ 2 - C ((d : ℤ) - 1) * X + 1
def rankOnePolynomialRat (d : ℕ) : ℚ[X] :=
  X ^ 2 - C ((d : ℚ) - 1) * X + 1
lemma rankOnePolynomialInt_map (d : ℕ) :
    (rankOnePolynomialInt d).map (algebraMap ℤ ℚ) = rankOnePolynomialRat d := by
  simp [rankOnePolynomialInt, rankOnePolynomialRat]
lemma rankOnePolynomialInt_monic (d : ℕ) : (rankOnePolynomialInt d).Monic := by
  have h := Polynomial.isMonicOfDegree_sub_add_two ((d : ℤ) - 1) 1
  simpa [rankOnePolynomialInt] using h.monic
lemma rankOnePolynomialRat_monic (d : ℕ) : (rankOnePolynomialRat d).Monic := by
  have h := Polynomial.isMonicOfDegree_sub_add_two ((d : ℚ) - 1) 1
  simpa [rankOnePolynomialRat] using h.monic
@[simp]
lemma rankOnePolynomialRat_natDegree (d : ℕ) : (rankOnePolynomialRat d).natDegree = 2 := by
  have h := Polynomial.isMonicOfDegree_sub_add_two ((d : ℚ) - 1) 1
  simpa [rankOnePolynomialRat] using h.natDegree_eq
lemma rankOnePolynomial_discrim (d : ℕ) :
    discrim (1 : ℚ) (1 - d) 1 = (rankOneRadicand d : ℚ) := by
  norm_num [discrim, rankOneRadicand]
  ring
lemma rankOnePolynomialRat_not_isRoot (d : ℕ) (hd : 3 < d) (x : ℚ) :
    ¬ IsRoot (rankOnePolynomialRat d) x := by
  intro hx
  have hquad : (1 : ℚ) * (x * x) + (1 - d) * x + 1 = 0 := by
    have hx' : x * x - ((d : ℚ) - 1) * x + 1 = 0 := by
      simpa [IsRoot, rankOnePolynomialRat, pow_two] using hx
    linarith
  have hdisc : discrim (1 : ℚ) (1 - d) 1 = (2 * x + (1 - d)) ^ 2 :=
    by simpa using discrim_eq_sq_of_quadratic_eq_zero hquad
  have hsquare : IsSquare (rankOneRadicand d : ℚ) := by
    refine ⟨2 * x + (1 - d), ?_⟩
    calc
      (rankOneRadicand d : ℚ) = discrim (1 : ℚ) (1 - d) 1 :=
        (rankOnePolynomial_discrim d).symm
      _ = (2 * x + (1 - d)) ^ 2 := hdisc
      _ = (2 * x + (1 - d)) * (2 * x + (1 - d)) := pow_two _
  exact rankOneRadicand_not_square d hd (Rat.isSquare_intCast_iff.mp hsquare)
lemma rankOnePolynomialRat_irreducible (d : ℕ) (hd : 3 < d) :
    Irreducible (rankOnePolynomialRat d) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · exact rankOnePolynomialRat_not_isRoot d hd
abbrev RankOneField (d : RankOneDimension) :=
  AdjoinRoot (rankOnePolynomialRat d)
instance rankOnePolynomialRat_fact (d : RankOneDimension) :
    Fact (Irreducible (rankOnePolynomialRat d)) :=
  ⟨rankOnePolynomialRat_irreducible d d.property⟩
lemma rankOneField_finrank (d : RankOneDimension) :
    Module.finrank ℚ (RankOneField d) = 2 := by
  change Module.finrank ℚ (ℚ[X] ⧸ (Ideal.span {rankOnePolynomialRat d})) = 2
  rw [finrank_quotient_span_eq_natDegree]
  exact rankOnePolynomialRat_natDegree d
def rankOneFieldRoot (d : RankOneDimension) : RankOneField d :=
  AdjoinRoot.root (rankOnePolynomialRat d)
lemma rankOneFieldRoot_quadratic (d : RankOneDimension) :
    rankOneFieldRoot d ^ 2 -
        AdjoinRoot.of (rankOnePolynomialRat d) ((d : ℚ) - 1) * rankOneFieldRoot d + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (rankOnePolynomialRat d)
  rw [rankOnePolynomialRat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X, eval₂_one] at h
  exact h
lemma rankOneFieldRoot_isIntegral (d : RankOneDimension) :
    IsIntegral ℤ (rankOneFieldRoot d) := by
  refine ⟨rankOnePolynomialInt d, rankOnePolynomialInt_monic d, ?_⟩
  change eval₂ (algebraMap ℤ (RankOneField d)) (rankOneFieldRoot d)
    (rankOnePolynomialInt d) = 0
  rw [AdjoinRoot.algebraMap_eq' ℤ, ← eval₂_map, rankOnePolynomialInt_map]
  exact AdjoinRoot.eval₂_root (rankOnePolynomialRat d)
def rankOneRootInteger (d : RankOneDimension) :
    NumberField.RingOfIntegers (RankOneField d) :=
  ⟨rankOneFieldRoot d, rankOneFieldRoot_isIntegral d⟩
lemma rankOnePolynomialRat_eval_rankOneRoot (d : RankOneDimension) :
    eval₂ (algebraMap ℚ ℝ) (rankOneRoot d) (rankOnePolynomialRat d) = 0 := by
  rw [rankOnePolynomialRat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X, eval₂_one]
  norm_num
  exact rankOneRoot_satisfies_quadratic d d.property
def rankOneRealEmbedding (d : RankOneDimension) : RankOneField d →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (rankOneRoot d)
    (rankOnePolynomialRat_eval_rankOneRoot d)
def rankOneComplexEmbedding (d : RankOneDimension) : RankOneField d →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp (rankOneRealEmbedding d)).toRatAlgHom
@[simp]
lemma rankOneRealEmbedding_root (d : RankOneDimension) :
    rankOneRealEmbedding d (rankOneFieldRoot d) = rankOneRoot d := by
  exact AdjoinRoot.lift_root _
lemma rankOneFieldRoot_mul_sub (d : RankOneDimension) :
    rankOneFieldRoot d *
        (AdjoinRoot.of (rankOnePolynomialRat d) ((d : ℚ) - 1) - rankOneFieldRoot d) = 1 := by
  have h := rankOneFieldRoot_quadratic d
  calc
    rankOneFieldRoot d *
        (AdjoinRoot.of (rankOnePolynomialRat d) ((d : ℚ) - 1) - rankOneFieldRoot d) =
        AdjoinRoot.of (rankOnePolynomialRat d) ((d : ℚ) - 1) * rankOneFieldRoot d -
          rankOneFieldRoot d ^ 2 := by ring
    _ = 1 := by linear_combination -h
def rankOneRootIntegerInv (d : RankOneDimension) :
    NumberField.RingOfIntegers (RankOneField d) :=
  algebraMap ℤ (NumberField.RingOfIntegers (RankOneField d)) ((d : ℤ) - 1) -
    rankOneRootInteger d
lemma rankOneRootInteger_mul_inv (d : RankOneDimension) :
    rankOneRootInteger d * rankOneRootIntegerInv d = 1 := by
  apply Subtype.ext
  change rankOneFieldRoot d *
    (algebraMap ℤ (RankOneField d) ((d : ℤ) - 1) - rankOneFieldRoot d) = 1
  rw [AdjoinRoot.algebraMap_eq' ℤ]
  simpa using rankOneFieldRoot_mul_sub d
def rankOneRootUnit (d : RankOneDimension) :
    (NumberField.RingOfIntegers (RankOneField d))ˣ :=
  Units.mkOfMulEqOne (rankOneRootInteger d) (rankOneRootIntegerInv d)
    (rankOneRootInteger_mul_inv d)
lemma rankOneFieldRoot_minpoly (d : RankOneDimension) :
    minpoly ℚ (rankOneFieldRoot d) = rankOnePolynomialRat d := by
  symm
  apply minpoly.eq_of_irreducible_of_monic (rankOnePolynomialRat_irreducible d d.property)
  · rw [aeval_def]
    change eval₂ (AdjoinRoot.of (rankOnePolynomialRat d))
      (AdjoinRoot.root (rankOnePolynomialRat d)) (rankOnePolynomialRat d) = 0
    exact AdjoinRoot.eval₂_root (rankOnePolynomialRat d)
  · exact rankOnePolynomialRat_monic d
lemma rankOneFieldRoot_norm (d : RankOneDimension) :
    Algebra.norm ℚ (rankOneFieldRoot d) = 1 := by
  let pb := AdjoinRoot.powerBasis (rankOnePolynomialRat_monic d).ne_zero
  change Algebra.norm ℚ pb.gen = 1
  calc
    Algebra.norm ℚ pb.gen =
        (-1) ^ pb.dim * (minpoly ℚ pb.gen).coeff 0 :=
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    _ = 1 := by
      dsimp [pb]
      simp only [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim]
      change (-1 : ℚ) ^ (rankOnePolynomialRat d).natDegree *
        (minpoly ℚ (rankOneFieldRoot d)).coeff 0 = 1
      rw [rankOnePolynomialRat_natDegree, rankOneFieldRoot_minpoly]
      simp [rankOnePolynomialRat]
@[simp]
lemma rankOneRootUnit_coe (d : RankOneDimension) :
    ((rankOneRootUnit d : NumberField.RingOfIntegers (RankOneField d)) :
      RankOneField d) = rankOneFieldRoot d := by
  rfl
lemma rankOneRootUnit_norm (d : RankOneDimension) :
    Algebra.norm ℚ ((rankOneRootUnit d :
      NumberField.RingOfIntegers (RankOneField d)) : RankOneField d) = 1 := by
  rw [rankOneRootUnit_coe]
  exact rankOneFieldRoot_norm d
lemma eq_rankOneRoot_or_conjugate_of_complex_quadratic
    (d : RankOneDimension) (z : ℂ)
    (hz : z ^ 2 - ((d : ℂ) - 1) * z + 1 = 0) :
    z = (rankOneRoot d : ℂ) ∨ z = (rankOneConjugateRoot d : ℂ) := by
  have hsumReal := rankOneRoot_add_conjugate d
  have hsum := congrArg (fun x : ℝ ↦ (x : ℂ)) hsumReal
  have hprodReal := rankOneRoot_mul_conjugate d d.property
  have hprod := congrArg (fun x : ℝ ↦ (x : ℂ)) hprodReal
  have hfac :
      (z - (rankOneRoot d : ℂ)) * (z - (rankOneConjugateRoot d : ℂ)) = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one] at hsum
    simp only [Complex.ofReal_mul, Complex.ofReal_one] at hprod
    rw [mul_sub, sub_mul, sub_mul, hprod]
    linear_combination hz - z * hsum
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)
lemma rankOnePolynomialRat_aeval_complex (d : RankOneDimension) (z : ℂ) :
    aeval z (rankOnePolynomialRat d) = z ^ 2 - ((d : ℂ) - 1) * z + 1 := by
  simp [rankOnePolynomialRat]
lemma complexEmbedding_rankOneFieldRoot_real (d : RankOneDimension)
    (phi : RankOneField d →+* ℂ) :
    conj (phi (rankOneFieldRoot d)) = phi (rankOneFieldRoot d) := by
  have hz0 : phi (rankOneFieldRoot d) ^ 2 -
      ((d : ℂ) - 1) * phi (rankOneFieldRoot d) + 1 = 0 := by
    have hroot := AdjoinRoot.aeval_algHom_eq_zero
      (rankOnePolynomialRat d) phi.toRatAlgHom
    rw [rankOnePolynomialRat_aeval_complex] at hroot
    have happ : phi.toRatAlgHom (rankOneFieldRoot d) = phi (rankOneFieldRoot d) :=
      RingHom.toRatAlgHom_apply phi _
    erw [happ] at hroot
    exact hroot
  rcases eq_rankOneRoot_or_conjugate_of_complex_quadratic d _ hz0 with h | h
  · rw [h, Complex.conj_ofReal]
  · rw [h, Complex.conj_ofReal]
theorem rankOneField_isTotallyReal (d : RankOneDimension) :
    NumberField.IsTotallyReal (RankOneField d) where
  isReal v := by
    rw [NumberField.InfinitePlace.isReal_iff,
      NumberField.ComplexEmbedding.isReal_iff]
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · exact complexEmbedding_rankOneFieldRoot_real d v.embedding
noncomputable instance rankOneFieldTotallyReal (d : RankOneDimension) :
    NumberField.IsTotallyReal (RankOneField d) :=
  rankOneField_isTotallyReal d
def rankOneInfinitePlace (d : RankOneDimension) : InfinitePlace (RankOneField d) :=
  InfinitePlace.mk (rankOneComplexEmbedding d).toRingHom
lemma rankOneComplexEmbedding_isReal (d : RankOneDimension) :
    ComplexEmbedding.IsReal (rankOneComplexEmbedding d).toRingHom := by
  unfold rankOneComplexEmbedding
  rw [ComplexEmbedding.isReal_iff]
  apply AdjoinRoot.ringHom_ext
  · exact Subsingleton.elim _ _
  · erw [ComplexEmbedding.conjugate_coe_eq]
lemma realEmbeddingAt_rankOneInfinitePlace (d : RankOneDimension) :
    realEmbeddingAt (RankOneField d) (rankOneInfinitePlace d) =
      rankOneRealEmbedding d := by
  apply DFunLike.coe_injective
  funext x
  apply Complex.ofReal_injective
  unfold realEmbeddingAt rankOneInfinitePlace
  rw [InfinitePlace.embedding_of_isReal_apply]
  rw [InfinitePlace.embedding_mk_eq_of_isReal (rankOneComplexEmbedding_isReal d)]
  rfl
def rankOneRealQuadraticFieldData (d : RankOneDimension) :
    RealQuadraticFieldData (RankOneField d) where
  finrank_eq_two := rankOneField_finrank d
  place := rankOneInfinitePlace d
def rankOneRealQuadraticUnitData (d : RankOneDimension) :
    RealQuadraticUnitData (RankOneField d) :=
  (rankOneRealQuadraticFieldData d).toRealQuadraticUnitData
lemma realEmbeddingAt_rankOneRootUnit (d : RankOneDimension) :
    realEmbeddingAt (RankOneField d) (rankOneInfinitePlace d)
      ((rankOneRootUnit d : NumberField.RingOfIntegers (RankOneField d)) :
        RankOneField d) = rankOneRoot d := by
  rw [realEmbeddingAt_rankOneInfinitePlace, rankOneRootUnit_coe,
    rankOneRealEmbedding_root]
theorem exists_rankOneFieldLevel (d : RankOneDimension) :
    ∃ L : (rankOneRealQuadraticUnitData d).RankOneLevel d,
      rankOneRootUnit d =
        (rankOneRealQuadraticUnitData d).epsilon ^ (L.j : ℕ) := by
  apply RealQuadraticUnitData.exists_rankOneLevel_of_rankOneUnit d.property
    (rankOneRealQuadraticUnitData d) (rankOneRootUnit d)
    (rankOneRootUnit_norm d)
  exact realEmbeddingAt_rankOneRootUnit d
noncomputable def rankOneFieldLevel (d : RankOneDimension) :
    (rankOneRealQuadraticUnitData d).RankOneLevel d :=
  Classical.choose (exists_rankOneFieldLevel d)
lemma rankOneRootUnit_eq_epsilon_pow (d : RankOneDimension) :
    rankOneRootUnit d =
      (rankOneRealQuadraticUnitData d).epsilon ^ ((rankOneFieldLevel d).j : ℕ) :=
  Classical.choose_spec (exists_rankOneFieldLevel d)
end SIC
end
end

section
noncomputable section
namespace SIC
universe u
structure RankOneAdmissibleTriple where
  K : Type u
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  [totallyRealK : NumberField.IsTotallyReal K]
  tower : RealQuadraticUnitData K
  j : ℕ+
instance (T : RankOneAdmissibleTriple) : Field T.K := T.fieldK
instance (T : RankOneAdmissibleTriple) : NumberField T.K := T.numberFieldK
instance (T : RankOneAdmissibleTriple) : NumberField.IsTotallyReal T.K := T.totallyRealK
namespace RankOneAdmissibleTriple
noncomputable def dimension (T : RankOneAdmissibleTriple) : ℕ :=
  T.tower.canonicalDimension T.j
def rank (_T : RankOneAdmissibleTriple) : ℕ := 1
noncomputable def towerConductor (T : RankOneAdmissibleTriple) : ℕ+ :=
  T.tower.canonicalConductor T.j
def IsAssociatedPair (T : RankOneAdmissibleTriple) (p : AdmissiblePair) : Prop :=
  p.d = T.dimension ∧ p.r = T.rank
end RankOneAdmissibleTriple
structure BundledRankOneLevel (d : ℕ) where
  K : Type u
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  [totallyRealK : NumberField.IsTotallyReal K]
  tower : RealQuadraticUnitData K
  level : tower.RankOneLevel d
instance {d : ℕ} (T : BundledRankOneLevel d) : Field T.K := T.fieldK
instance {d : ℕ} (T : BundledRankOneLevel d) : NumberField T.K := T.numberFieldK
instance {d : ℕ} (T : BundledRankOneLevel d) : NumberField.IsTotallyReal T.K := T.totallyRealK
namespace BundledRankOneLevel
lemma three_lt {d : ℕ} (L : BundledRankOneLevel d) : 3 < d :=
  L.level.three_lt
def admissibleTriple {d : ℕ} (L : BundledRankOneLevel d) : RankOneAdmissibleTriple where
  K := L.K
  tower := L.tower
  j := L.level.j
@[simp]
lemma admissibleTriple_dimension {d : ℕ} (L : BundledRankOneLevel d) :
    L.admissibleTriple.dimension = d :=
  (L.tower.canonicalDimension_spec L.level.j).unique L.level.dimension_spec
@[simp]
lemma admissibleTriple_towerConductor {d : ℕ} (L : BundledRankOneLevel d) :
    L.admissibleTriple.towerConductor = L.level.f :=
  (L.tower.canonicalConductor_spec L.level.j).unique L.level.conductor_spec
lemma admissibleTriple_isAssociatedPair {d : ℕ} (L : BundledRankOneLevel d) :
    L.admissibleTriple.IsAssociatedPair (AdmissiblePair.rankOne d L.three_lt) :=
  ⟨L.admissibleTriple_dimension.symm, rfl⟩
end BundledRankOneLevel
noncomputable def rankOneBundledLevel (d : RankOneDimension) :
    BundledRankOneLevel.{0} d where
  K := RankOneField d
  tower := rankOneRealQuadraticUnitData d
  level := rankOneFieldLevel d
structure RankOneAdmissibleTuple where
  triple : RankOneAdmissibleTriple
  pair : AdmissiblePair
  Q : BinaryQF
  associated : triple.IsAssociatedPair pair
  form_admissible : Q.IsAdmissible
  formConductor : ℕ+
  formConductor_spec : Q.IsConductor (NumberField.discr triple.K) (formConductor : ℕ)
  formConductor_dvd : (formConductor : ℕ) ∣ (triple.towerConductor : ℕ)
namespace RankOneAdmissibleTuple
abbrev d (t : RankOneAdmissibleTuple) : ℕ :=
  t.pair.d
lemma d_eq_dimension (t : RankOneAdmissibleTuple) : t.d = t.triple.dimension :=
  t.associated.1
end RankOneAdmissibleTuple
end SIC
end
end

section
noncomputable section
open scoped NumberField
namespace SIC
universe u
structure AdmissibleTriple where
  K : Type u
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  [totallyRealK : NumberField.IsTotallyReal K]
  tower : RealQuadraticUnitData K
  j : ℕ+
  m : ℕ+
instance (T : AdmissibleTriple) : Field T.K := T.fieldK
instance (T : AdmissibleTriple) : NumberField T.K := T.numberFieldK
instance (T : AdmissibleTriple) : NumberField.IsTotallyReal T.K := T.totallyRealK
namespace AdmissibleTriple
noncomputable def dimension (T : AdmissibleTriple) : ℕ :=
  T.tower.dimensionGrid T.j T.m
noncomputable def rank (T : AdmissibleTriple) : ℕ :=
  (T.tower.rankGrid T.j T.m : ℕ)
noncomputable def towerDimension (T : AdmissibleTriple) : ℕ :=
  T.tower.canonicalDimension T.j
lemma three_lt_towerDimension (T : AdmissibleTriple) : 3 < T.towerDimension :=
  (T.tower.canonicalDimension_spec T.j).three_lt
noncomputable def towerConductor (T : AdmissibleTriple) : ℕ+ :=
  T.tower.canonicalConductor T.j
noncomputable def gridConductor (T : AdmissibleTriple) : ℕ+ :=
  T.tower.canonicalConductor (T.j * T.m)
lemma dimension_pos (T : AdmissibleTriple) : 0 < T.dimension :=
  T.tower.dimensionGrid_pos T.j T.m
lemma gridConductor_eq (T : AdmissibleTriple) :
    (T.gridConductor : ℕ) = (T.towerConductor : ℕ) * T.rank :=
  T.tower.canonicalConductor_mul_eq T.j T.m
lemma towerConductor_dvd_gridConductor (T : AdmissibleTriple) :
    (T.towerConductor : ℕ) ∣ (T.gridConductor : ℕ) :=
  T.tower.canonicalConductor_dvd T.j T.m
def IsAssociatedPair (T : AdmissibleTriple) (p : AdmissiblePair) : Prop :=
  p.d = T.dimension ∧ p.r = T.rank
lemma IsAssociatedPair.d_eq {T : AdmissibleTriple} {p : AdmissiblePair}
    (h : T.IsAssociatedPair p) : p.d = T.dimension :=
  h.1
lemma IsAssociatedPair.r_eq {T : AdmissibleTriple} {p : AdmissiblePair}
    (h : T.IsAssociatedPair p) : p.r = T.rank :=
  h.2
lemma IsAssociatedPair.n_eq {T : AdmissibleTriple} {p : AdmissiblePair}
    (h : T.IsAssociatedPair p) : p.n = T.towerDimension + 1 := by
  symm
  apply p.n_unique
  rw [h.d_eq, h.r_eq]
  exact T.tower.dimensionGrid_equation T.j T.m
end AdmissibleTriple
structure AdmissibleTuple where
  triple : AdmissibleTriple
  pair : AdmissiblePair
  Q : BinaryQF
  associated : triple.IsAssociatedPair pair
  form_admissible : Q.IsAdmissible
  formConductor : ℕ+
  formConductor_spec : Q.IsConductor (NumberField.discr triple.K) (formConductor : ℕ)
  formConductor_dvd : (formConductor : ℕ) ∣ (triple.towerConductor : ℕ)
namespace AdmissibleTuple
abbrev d (t : AdmissibleTuple) : ℕ :=
  t.pair.d
abbrev r (t : AdmissibleTuple) : ℕ :=
  t.pair.r
lemma d_eq_dimension (t : AdmissibleTuple) : t.d = t.triple.dimension :=
  t.associated.1
lemma r_eq_rank (t : AdmissibleTuple) : t.r = t.triple.rank :=
  t.associated.2
lemma pair_n_eq (t : AdmissibleTuple) :
    t.pair.n = t.triple.towerDimension + 1 :=
  t.associated.n_eq
lemma even_towerDimension_of_even_d (t : AdmissibleTuple) (hd : Even t.d) :
    Even t.triple.towerDimension := by
  rw [Nat.even_iff]
  have hn := Nat.odd_iff.mp (t.pair.odd_n_of_even_d hd)
  rw [t.pair_n_eq] at hn
  omega
lemma formConductor_dvd_gridConductor (t : AdmissibleTuple) :
    (t.formConductor : ℕ) ∣ (t.triple.gridConductor : ℕ) :=
  t.formConductor_dvd.trans t.triple.towerConductor_dvd_gridConductor
noncomputable def towerConductorRatio (t : AdmissibleTuple) : ℕ :=
  (t.triple.towerConductor : ℕ) / (t.formConductor : ℕ)
lemma towerConductorRatio_mul_formConductor (t : AdmissibleTuple) :
    t.towerConductorRatio * (t.formConductor : ℕ) = (t.triple.towerConductor : ℕ) :=
  Nat.div_mul_cancel t.formConductor_dvd
lemma towerConductorRatio_pos (t : AdmissibleTuple) : 0 < t.towerConductorRatio :=
  Nat.div_pos
    (Nat.le_of_dvd t.triple.towerConductor.property t.formConductor_dvd)
    t.formConductor.property
lemma towerConductorRatio_sq_mul_disc (t : AdmissibleTuple) :
    (t.towerConductorRatio : ℤ) ^ 2 * t.Q.disc =
      ((t.triple.towerDimension : ℤ) - 3) * ((t.triple.towerDimension : ℤ) + 1) := by
  have hdisc := t.triple.tower.canonicalConductor_sq_mul_discr t.triple.j
  change ((t.triple.towerConductor : ℕ) : ℤ) ^ 2 * NumberField.discr t.triple.K =
    ((t.triple.towerDimension : ℤ) - 3) * ((t.triple.towerDimension : ℤ) + 1) at hdisc
  have hf : (t.towerConductorRatio : ℤ) * ((t.formConductor : ℕ) : ℤ) =
      ((t.triple.towerConductor : ℕ) : ℤ) := by
    exact_mod_cast t.towerConductorRatio_mul_formConductor
  rw [t.formConductor_spec.disc_eq]
  linear_combination hdisc + NumberField.discr t.triple.K *
    ((t.towerConductorRatio : ℤ) * ((t.formConductor : ℕ) : ℤ) +
      ((t.triple.towerConductor : ℕ) : ℤ)) * hf
noncomputable def conductorRatio (t : AdmissibleTuple) : ℕ :=
  (t.triple.gridConductor : ℕ) / (t.formConductor : ℕ)
lemma conductorRatio_mul_formConductor (t : AdmissibleTuple) :
    t.conductorRatio * (t.formConductor : ℕ) = (t.triple.gridConductor : ℕ) :=
  Nat.div_mul_cancel t.formConductor_dvd_gridConductor
lemma conductorRatio_eq_rank_mul (t : AdmissibleTuple) :
    t.conductorRatio = t.triple.rank * t.towerConductorRatio := by
  refine Nat.eq_of_mul_eq_mul_right t.formConductor.property ?_
  calc t.conductorRatio * (t.formConductor : ℕ) = (t.triple.gridConductor : ℕ) :=
        t.conductorRatio_mul_formConductor
    _ = (t.triple.towerConductor : ℕ) * t.triple.rank := t.triple.gridConductor_eq
    _ = t.triple.rank * (t.towerConductorRatio * (t.formConductor : ℕ)) := by
        rw [t.towerConductorRatio_mul_formConductor]; ring
    _ = t.triple.rank * t.towerConductorRatio * (t.formConductor : ℕ) := by ring
lemma three_lt_d (t : AdmissibleTuple) : 3 < t.d :=
  t.pair.three_lt_d
instance (t : AdmissibleTuple) : NeZero t.d :=
  ⟨by have := t.three_lt_d; omega⟩
end AdmissibleTuple
namespace RankOneAdmissibleTriple
noncomputable def toAdmissibleTriple (T : RankOneAdmissibleTriple) : AdmissibleTriple where
  K := T.K
  tower := T.tower
  j := T.j
  m := 1
@[simp]
lemma toAdmissibleTriple_rank (T : RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.rank = T.rank := by
  change (T.tower.rankGrid T.j 1 : ℕ) = 1
  rw [T.tower.rankGrid_one T.j]
  rfl
@[simp]
lemma toAdmissibleTriple_dimension (T : RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.dimension = T.dimension :=
  T.tower.dimensionGrid_one T.j
@[simp]
lemma toAdmissibleTriple_towerDimension (T : RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.towerDimension = T.dimension :=
  rfl
@[simp]
lemma toAdmissibleTriple_gridConductor (T : RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.gridConductor = T.towerConductor := by
  change T.tower.canonicalConductor (T.j * 1) = T.tower.canonicalConductor T.j
  rw [mul_one]
lemma isAssociatedPair_iff (T : RankOneAdmissibleTriple) (p : AdmissiblePair) :
    T.toAdmissibleTriple.IsAssociatedPair p ↔ T.IsAssociatedPair p := by
  unfold AdmissibleTriple.IsAssociatedPair RankOneAdmissibleTriple.IsAssociatedPair
  rw [toAdmissibleTriple_dimension, toAdmissibleTriple_rank]
end RankOneAdmissibleTriple
namespace RankOneAdmissibleTuple
noncomputable def toAdmissibleTuple (t : RankOneAdmissibleTuple) : AdmissibleTuple where
  triple := t.triple.toAdmissibleTriple
  pair := t.pair
  Q := t.Q
  associated := (t.triple.isAssociatedPair_iff t.pair).2 t.associated
  form_admissible := t.form_admissible
  formConductor := t.formConductor
  formConductor_spec := t.formConductor_spec
  formConductor_dvd := t.formConductor_dvd
@[simp]
lemma toAdmissibleTuple_d (t : RankOneAdmissibleTuple) : t.toAdmissibleTuple.d = t.d :=
  rfl
@[simp]
lemma toAdmissibleTuple_Q (t : RankOneAdmissibleTuple) : t.toAdmissibleTuple.Q = t.Q :=
  rfl
@[simp]
lemma toAdmissibleTuple_conductorRatio (t : RankOneAdmissibleTuple) :
    t.toAdmissibleTuple.conductorRatio =
      (t.triple.towerConductor : ℕ) / (t.formConductor : ℕ) := by
  change ((t.triple.toAdmissibleTriple.gridConductor : ℕ)) / ((t.formConductor : ℕ)) = _
  rw [RankOneAdmissibleTriple.toAdmissibleTriple_gridConductor]
noncomputable abbrev conductorRatio (t : RankOneAdmissibleTuple) : ℕ :=
  (t.triple.towerConductor : ℕ) / (t.formConductor : ℕ)
lemma conductorRatio_mul_formConductor (t : RankOneAdmissibleTuple) :
    t.conductorRatio * (t.formConductor : ℕ) = (t.triple.towerConductor : ℕ) :=
  by
    have h := t.toAdmissibleTuple.conductorRatio_mul_formConductor
    change t.toAdmissibleTuple.conductorRatio * (t.formConductor : ℕ) =
      (t.triple.toAdmissibleTriple.gridConductor : ℕ) at h
    simpa using h
lemma conductorRatio_eq_one_iff (t : RankOneAdmissibleTuple) :
    t.conductorRatio = 1 ↔ (t.formConductor : ℕ) = (t.triple.towerConductor : ℕ) := by
  constructor
  · intro h
    have := t.conductorRatio_mul_formConductor
    rwa [h, one_mul] at this
  · intro h
    change (t.triple.towerConductor : ℕ) / (t.formConductor : ℕ) = 1
    rw [h]
    exact Nat.div_self t.triple.towerConductor.property
end RankOneAdmissibleTuple
end SIC
end
end
