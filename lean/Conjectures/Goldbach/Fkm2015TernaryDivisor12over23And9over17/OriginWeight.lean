import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Origin
import Mathlib.Tactic.FinCases

/-!
# The graded action of Frobenius at zero

The two raising operators generate all the needed basis vectors from the
constant except in degree one of the eight-dimensional family. For the
missing vector, test its image under both raising operators. Their joint
kernel is zero on weights zero and one.
-/

noncomputable section
namespace Dwork.FKM
open scoped Matrix

namespace Graded
variable {K : Type*} [Field K] {n : ℕ}
variable {q : K} {M X : Matrix (Fin n) (Fin n) K} {w : Fin n → ℕ}

private def e (i : Fin n) : Fin n → K := Pi.single i 1

private theorem mul_e (A : Matrix (Fin n) (Fin n) K) (j i : Fin n) :
    (A *ᵥ e j) i = A i j := by
  rw [e, Matrix.mulVec_single_one, Matrix.col_apply]

private theorem e_apply (j i : Fin n) : (e j i : K) = if i = j then 1 else 0 := by
  simp [e, Pi.single_apply]

private def Raises (w : Fin n → ℕ) (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, X i j ≠ 0 → w i = w j + 1

private def AtWeight (w : Fin n → ℕ) (q : K) (M : Matrix (Fin n) (Fin n) K)
    (t : ℕ) (v : Fin n → K) : Prop :=
  ∀ i, w i ≤ t → (M *ᵥ v) i = q^t * v i

variable {v u : Fin n → K} {t : ℕ}

private theorem AtWeight.sub (hv : AtWeight w q M t v) (hu : AtWeight w q M t u) :
    AtWeight w q M t (v - u) := by
  intro i hi
  rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, hv i hi, hu i hi, mul_sub]

private theorem AtWeight.smul (hv : AtWeight w q M t v) (a : K) :
    AtWeight w q M t (a • v) := by
  intro i hi
  rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, hv i hi, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

private theorem AtWeight.of_smul {a : K} (ha : a ≠ 0)
    (hv : AtWeight w q M t (a • v)) : AtWeight w q M t v := by
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hv.smul a⁻¹

private theorem AtWeight.raise (hv : AtWeight w q M t v)
    (hX : M * X = q • (X * M)) (hs : Raises w X) :
    AtWeight w q M (t+1) (X *ᵥ v) := by
  intro i hi
  rw [Matrix.mulVec_mulVec, hX, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply,
    smul_eq_mul, pow_succ', mul_assoc]
  congr 1
  change (∑ j, X i j * (M *ᵥ v) j) = q^t * ∑ j, X i j * v j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : X i j = 0
  · rw [hz, zero_mul, zero_mul, mul_zero]
  have hw := hs i j hz
  rw [hv j (by omega), mul_left_comm]

private theorem AtWeight.pull (hq : q ≠ 0) (hX : M * X = q • (X * M))
    (hv : AtWeight w q M (t+1) (X *ᵥ v)) (i : Fin n) (hi : w i ≤ t+1) :
    (X *ᵥ (M *ᵥ v - q^t • v)) i = 0 := by
  have h := hv i hi
  rw [Matrix.mulVec_mulVec, hX, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply,
    smul_eq_mul, pow_succ', mul_assoc] at h
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_eq_zero]
  exact mul_left_cancel₀ hq h

private theorem conclude (h : ∀ j, AtWeight w q M (w j) (e j)) :
    (∀ i j, i ≠ j → w i ≤ w j → M i j = 0) ∧ ∀ j, M j j = q ^ w j := by
  constructor
  · intro i j hne hw
    simpa only [mul_e, e_apply, ite_eq_right hne, mul_zero] using h j i hw
  · intro j
    simpa [mul_e, e_apply] using h j j le_rfl

private theorem raise₁₆ : Raises wt6 (X₁₆ K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [X₁₆, wt6]

private theorem raise₂₆ : Raises wt6 (X₂₆ K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [X₂₆, wt6]

private theorem raise₁₈ (l : K) : Raises wt8 (X₁₈ l) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [X₁₈, wt8]

private theorem raise₂₈ (l : K) : Raises wt8 (X₂₈ l) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [X₂₈, wt8]

end Graded

open Graded

theorem origin6 {K : Type*} [Field K] {q : K} {M : Matrix (Fin 6) (Fin 6) K}
    (h₀ : M 0 0 = 1) (h₁ : M * X₁₆ K = q • (X₁₆ K * M))
    (h₂ : M * X₂₆ K = q • (X₂₆ K * M)) :
    (∀ i j, i ≠ j → wt6 i ≤ wt6 j → M i j = 0) ∧ ∀ j, M j j = q ^ wt6 j := by
  have h0 : AtWeight wt6 q M 0 (e 0) := by
    intro i hi
    have he : i = 0 := by fin_cases i <;> first | rfl | exact absurd hi (by decide)
    simp [he, mul_e, h₀, e_apply]
  have h1 := h0.raise h₂ raise₂₆
  rw [show X₂₆ K *ᵥ e 0 = e 1 by
    ext i; fin_cases i <;> simp [mul_e, e_apply, X₂₆]] at h1
  have h2 := h1.raise h₂ raise₂₆
  rw [show X₂₆ K *ᵥ e 1 = e 2 by
    ext i; fin_cases i <;> simp [mul_e, e_apply, X₂₆]] at h2
  have h3 := (h0.raise h₁ raise₁₆).sub h1
  rw [show X₁₆ K *ᵥ e 0 - e 1 = e 3 by
    ext i; rw [Pi.sub_apply, mul_e]; fin_cases i <;> simp [e_apply, X₁₆]] at h3
  have h4 := h3.raise h₂ raise₂₆
  rw [show X₂₆ K *ᵥ e 3 = e 4 by
    ext i; fin_cases i <;> simp [mul_e, e_apply, X₂₆]] at h4
  have h5 := h4.raise h₂ raise₂₆
  rw [show X₂₆ K *ᵥ e 4 = e 5 by
    ext i; fin_cases i <;> simp [mul_e, e_apply, X₂₆]] at h5
  apply conclude
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

namespace Graded

private theorem pull8 {K : Type*} [Field K] {l q : K} {M : Matrix (Fin 8) (Fin 8) K}
    (hq : q ≠ 0) (h₁ : M * X₁₈ l = q • (X₁₈ l * M))
    (h₂ : M * X₂₈ l = q • (X₂₈ l * M)) {v : Fin 8 → K}
    (h₁v : AtWeight wt8 q M 2 (X₁₈ l *ᵥ v)) (h₂v : AtWeight wt8 q M 2 (X₂₈ l *ᵥ v)) :
    AtWeight wt8 q M 1 v := by
  let u := M *ᵥ v - q^1 • v
  have h0 : (X₁₈ l *ᵥ u) 1 = 0 := AtWeight.pull (t := 1) hq h₁ h₁v 1 (by decide)
  have h1 : (X₂₈ l *ᵥ u) 5 = 0 := AtWeight.pull (t := 1) hq h₂ h₂v 5 (by decide)
  have h2 : (X₁₈ l *ᵥ u) 6 = 0 := AtWeight.pull (t := 1) hq h₁ h₁v 6 (by decide)
  have h3 : (X₁₈ l *ᵥ u) 5 = 0 := AtWeight.pull (t := 1) hq h₁ h₁v 5 (by decide)
  simp [Matrix.mulVec, dotProduct, X₁₈, X₂₈, Fin.sum_univ_succ] at h0 h1 h2 h3
  intro i hi
  suffices u i = 0 by
    simpa only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using this
  fin_cases i <;> first | assumption | exact absurd hi (by decide)

end Graded

theorem origin8 {K : Type*} [Field K] {l q : K} {M : Matrix (Fin 8) (Fin 8) K}
    (hl : l ≠ 1) (hq : q ≠ 0) (h₀ : M 0 0 = 1)
    (h₁ : M * X₁₈ l = q • (X₁₈ l * M)) (h₂ : M * X₂₈ l = q • (X₂₈ l * M)) :
    (∀ i j, i ≠ j → wt8 i ≤ wt8 j → M i j = 0) ∧ ∀ j, M j j = q ^ wt8 j := by
  have h0 : AtWeight wt8 q M 0 (e 0) := by
    intro i hi
    have he : i = 0 := by fin_cases i <;> first | rfl | exact absurd hi (by decide)
    simp [he, mul_e, h₀, e_apply]
  have h13 := h0.raise h₁ (raise₁₈ _)
  have h23 := h0.raise h₂ (raise₂₈ _)
  rw [show X₁₈ l *ᵥ e 0 = e 1 + e 3 by
    ext i; rw [mul_e, Pi.add_apply]; fin_cases i <;> simp [e_apply, X₁₈]] at h13
  rw [show X₂₈ l *ᵥ e 0 = e 2 + e 3 by
    ext i; rw [mul_e, Pi.add_apply]; fin_cases i <;> simp [e_apply, X₂₈]] at h23
  have h3 : AtWeight wt8 q M 1 (e 3) := by
    apply pull8 hq h₁ h₂
    · have hv := h13.raise h₁ (raise₁₈ _)
      have hz : X₁₈ l *ᵥ e 1 = 0 := by
        ext i; rw [mul_e]; fin_cases i <;> simp [X₁₈]
      simpa only [Matrix.mulVec_add, hz, zero_add] using hv
    · have hv := h23.raise h₂ (raise₂₈ _)
      have hz : X₂₈ l *ᵥ e 2 = 0 := by
        ext i; rw [mul_e]; fin_cases i <;> simp [X₂₈]
      simpa only [Matrix.mulVec_add, hz, zero_add] using hv
  have h1 := h13.sub h3
  have h2 := h23.sub h3
  rw [add_sub_cancel_right] at h1 h2
  have h15 := h1.raise h₂ (raise₂₈ _)
  have h4' := h15.sub (h3.raise h₁ (raise₁₈ _))
  rw [show X₂₈ l *ᵥ e 1 - X₁₈ l *ᵥ e 3 = (1-l) • e 4 by
    ext i; rw [Pi.sub_apply,mul_e,mul_e,Pi.smul_apply]
    fin_cases i <;> simp [e_apply, X₁₈, X₂₈]] at h4'
  have h4 := AtWeight.of_smul (sub_ne_zero.mpr (Ne.symm hl)) h4'
  have h5 := h15.sub h4
  rw [show X₂₈ l *ᵥ e 1 - e 4 = e 5 by
    ext i; rw [Pi.sub_apply, mul_e]; fin_cases i <;> simp [e_apply, X₂₈]] at h5
  have h6 := (h2.raise h₁ (raise₁₈ _)).sub h4
  rw [show X₁₈ l *ᵥ e 2 - e 4 = e 6 by
    ext i; rw [Pi.sub_apply, mul_e]; fin_cases i <;> simp [e_apply, X₁₈]] at h6
  have h7 := h6.raise h₁ (raise₁₈ _)
  rw [show X₁₈ l *ᵥ e 6 = e 7 by
    ext i; rw [mul_e]; fin_cases i <;> simp [e_apply, X₁₈]] at h7
  apply conclude
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

end Dwork.FKM
