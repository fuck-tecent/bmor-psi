import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JDisk.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Reduction in the integration variable. A row starting at n is obtained
by moving the constant matrix N to N + n. All norms are entrywise suprema. -/

noncomputable section
namespace Dwork.Birch.JDisk
open scoped Matrix.Norms.Elementwise

variable {ι : Type*}

section Algebra
variable {R : Type*} [CommRing R] [DecidableEq ι]

def K (N : Matrix ι ι R) (i : ℕ) : Matrix ι ι R := (i : Matrix ι ι R) + N

@[simp] theorem K_zero (N : Matrix ι ι R) : K N 0 = N := by simp [K]

theorem K_succ (N : Matrix ι ι R) (i : ℕ) : K N (i+1) = K N i + 1 := by
  simp [K, add_right_comm]

theorem K_add (N : Matrix ι ι R) (i j : ℕ) : K (K N i) j = K N (i+j) := by
  simp only [K, Nat.cast_add, add_assoc, add_comm]

variable [Fintype ι]

def C (N J : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | i+1 => -(C N J i * K N i * J)

@[simp] theorem C_zero (N J : Matrix ι ι R) : C N J 0 = 1 := rfl

theorem C_succ (N J : Matrix ι ι R) (i : ℕ) :
    C N J (i+1) = -(C N J i * K N i * J) := rfl

theorem C_tail (N J : Matrix ι ι R) (n i : ℕ) :
    C (K N n) J (i+1) = -(K N n * J * C (K N (n+1)) J i) := by
  induction i with
  | zero => simp [C_succ]
  | succ i ih =>
    rw [C_succ _ _ (i+1), ih, C_succ _ _ i, K_add, K_add,
      show n + 1 + i = n + (i+1) by omega]
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]

theorem C_succ_factor (N J : Matrix ι ι R) (i : ℕ) :
    ∃ H, C N J (i+1) = N * H := by
  refine ⟨-(J * C (K N 1) J i), ?_⟩
  simpa only [K_zero, zero_add, mul_neg, mul_assoc] using C_tail N J 0 i

omit [Fintype ι] in
theorem K_map {S : Type*} [CommRing S] (f : R →+* S) (N : Matrix ι ι R) (i : ℕ) :
    (K N i).map f = K (N.map f) i := by
  ext j k
  by_cases h : j = k <;> simp [K, Matrix.natCast_apply,h]

theorem C_map {S : Type*} [CommRing S] (f : R →+* S) (N J : Matrix ι ι R) (i : ℕ) :
    (C N J i).map f = C (N.map f) (J.map f) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [C_succ, C_succ, Matrix.map_neg, Matrix.map_mul, Matrix.map_mul, ih, K_map]
    exact map_neg f

end Algebra

section Bounds
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [Fintype ι]

theorem norm_mat_mul_le (A B : Matrix ι ι R) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_apply_le_norm A)
    (Matrix.norm_apply_le_norm B) (norm_nonneg _) (norm_nonneg _))

theorem norm_mat_add_le (A B : Matrix ι ι R) : ‖A + B‖ ≤ max ‖A‖ ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B))

theorem norm_trace_le (A : Matrix ι ι R) : ‖A.trace‖ ≤ ‖A‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg A)
    (fun _ _ => Matrix.norm_apply_le_norm A)

omit [IsUltrametricDist R] in
theorem mat_complete [CompleteSpace R] : CompleteSpace (Matrix ι ι R) := by
  change CompleteSpace (ι → ι → R)
  infer_instance

theorem mat_ultra : IsUltrametricDist (Matrix ι ι R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_mat_add_le

variable [NormOneClass R] [DecidableEq ι]

omit [IsUltrametricDist R] in
theorem norm_mat_one_le : ‖(1 : Matrix ι ι R)‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem norm_K {N : Matrix ι ι R} (hN : ‖N‖ ≤ 1) (i : ℕ) : ‖K N i‖ ≤ 1 := by
  refine (norm_mat_add_le _ _).trans (max_le ?_ hN)
  refine (Matrix.norm_le_iff zero_le_one).mpr fun j k => ?_
  rw [Matrix.natCast_apply]
  exact IsUltrametricDist.norm_natCast_le_one R _

theorem norm_C {N J : Matrix ι ι R} {b : ℝ} (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ b)
    (i : ℕ) : ‖C N J i‖ ≤ b ^ i := by
  have hb := (norm_nonneg _).trans hJ
  induction i with
  | zero => rw [C_zero, pow_zero]; exact norm_mat_one_le
  | succ i ih =>
    rw [C_succ, norm_neg, pow_succ]
    refine (norm_mat_mul_le _ _).trans (mul_le_mul ?_ hJ (norm_nonneg _) (by positivity))
    exact (norm_mat_mul_le _ _).trans
      ((mul_le_mul ih (norm_K hN i) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

def U (N J : Matrix ι ι R) (T : ℕ → ℕ → Matrix ι ι R) (j : ℕ) :=
  ∑' i, C N J i * T i j

end Bounds
end Dwork.Birch.JDisk
