import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.MatrixRelations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixSplit.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! A graded splitting of the nine-dimensional connection.
The first six columns are (N₁+N₂)eᵢⱼ with 0 ≤ i ≤ 1.
The last three columns are representatives of the quotient, of degrees 0, 1, 2. -/

noncomputable section
namespace Dwork.Birch.Split

variable {R S : Type*} [CommRing R] [CommRing S]

def inc : Matrix I9 (Fin 6) R := Matrix.of fun i =>
  ![!![0,0,0,0,0,0; 1,0,0,0,0,0; 0,1,0,0,0,0],
    !![1,0,0,0,0,0; 0,1,0,1,0,0; 0,0,1,0,1,0],
    !![0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1]] i.1 i.2

def pr : Matrix (Fin 6) I9 R := Matrix.of fun i j =>
  ![!![0,0,0; 1,0,0; 0,0,0],
    !![0,0,0; 0,1,0; -1,0,0],
    !![0,0,0; 0,0,1; 0,-1,0],
    !![0,0,0; 0,0,0; 1,0,0],
    !![0,0,0; 0,0,0; 0,1,0],
    !![0,0,0; 0,0,0; 0,0,1]] i j.1 j.2

def quotient : Matrix (Fin 3) I9 R := Matrix.of fun i j =>
  ![!![1,0,0; 0,0,0; 0,0,0],
    !![0,1,0; -1,0,0; 0,0,0],
    !![0,0,1; 0,-1,0; 1,0,0]] i j.1 j.2

def lift3 : Matrix I9 (Fin 3) R :=
  Matrix.of fun i j => if i.1 = 0 ∧ i.2 = j then 1 else 0

def seed : Matrix I9 (Fin 6) R := Matrix.of fun i =>
  ![!![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0],
    !![0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1],
    !![0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0]] i.1 i.2

def wt9 (i : I9) : ℕ := i.1.val + i.2.val

def cut6 (M : Matrix I9 I9 R) : Matrix (Fin 6) (Fin 6) R := pr * M * inc
def cut3 (M : Matrix I9 I9 R) : Matrix (Fin 3) (Fin 3) R := quotient * M * lift3

set_option maxHeartbeats 2000000 in
lemma pr_inc (R : Type*) [CommRing R] :
    (pr : Matrix (Fin 6) I9 R) * inc (R := R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pr, inc, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.one_apply]

set_option maxHeartbeats 2000000 in
lemma quotient_lift3 (R : Type*) [CommRing R] :
    (quotient : Matrix (Fin 3) I9 R) * lift3 (R := R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quotient, lift3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Matrix.one_apply]

set_option maxHeartbeats 4000000 in
lemma split_id (R : Type*) [CommRing R] :
    (inc : Matrix I9 (Fin 6) R) * pr (R := R) + lift3 (R := R) * quotient (R := R) = 1 := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [inc, pr, quotient, lift3, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

set_option maxHeartbeats 2500000 in
lemma N9_seed (R : Type*) [CommRing R] :
    (N9 : Matrix I9 I9 R) * seed = inc := by
  apply Matrix.ext
  rintro ⟨a,b⟩ j
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    norm_num [N9, N1, N2, nil3, seed, inc, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.one_apply, Matrix.kroneckerMap_apply]

set_option maxHeartbeats 2500000 in
lemma quotient_N9 (R : Type*) [CommRing R] :
    (quotient : Matrix (Fin 3) I9 R) * N9 (R := R) = 0 := by
  apply Matrix.ext
  rintro i ⟨a,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [N9, N1, N2, nil3, quotient, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.one_apply, Matrix.kroneckerMap_apply]

lemma quotient_inc (R : Type*) [CommRing R] :
    (quotient : Matrix (Fin 3) I9 R) * inc (R := R) = 0 := by
  rw [← N9_seed, ← Matrix.mul_assoc, quotient_N9, Matrix.zero_mul]

lemma trace_split (M : Matrix I9 I9 R) :
    Matrix.trace M = Matrix.trace (cut6 M) + Matrix.trace (cut3 M) := by
  unfold cut6 cut3
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (quotient : Matrix (Fin 3) I9 R),
    ← Matrix.trace_add, ← Matrix.add_mul, split_id, Matrix.one_mul]

end Dwork.Birch.Split
