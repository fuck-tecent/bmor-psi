import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitRad

noncomputable section
namespace Goldbach.Splits
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

def forms (N x y : ℕ) : Fin 7 → ℕ :=
  ![N, x, y, 1, N-x, N-y, y-x+1]

def point (N x y : ℕ) : Fin 7 → ℚ := fun i => (forms N x y i : ℚ)

/-- Reference basis, archimedean basis, then four choices for finite places. -/
def idx : Fin 6 → Fin 4 → Fin 7 :=
  ![![0, 1, 2, 3],
    ![0, 1, 6, 3],
    ![0, 1, 2, 6],
    ![0, 1, 5, 6],
    ![0, 4, 2, 6],
    ![0, 4, 5, 6]]

def forward : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, -1, 1, 1; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 1, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, -1, 0; 0, -1, 1, 1],
    !![1, 0, 0, 0; 1, -1, 0, 0; 0, 0, 1, 0; 0, -1, 1, 1],
    !![1, 0, 0, 0; 1, -1, 0, 0; 1, 0, -1, 0; 0, -1, 1, 1]]

def backward : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, -1; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, -1, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, -1, 0; -1, 1, 1, 1],
    !![1, 0, 0, 0; 1, -1, 0, 0; 0, 0, 1, 0; 1, -1, -1, 1],
    !![1, 0, 0, 0; 1, -1, 0, 0; 1, 0, -1, 0; 0, -1, 1, 1]]

set_option maxHeartbeats 1600000 in
lemma inverse_left (j : Fin 6) : backward j * forward j = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  revert j i k
  decide

def units (j : Fin 6) : (Matrix (Fin 4) (Fin 4) ℤ)ˣ :=
  ⟨backward j, forward j, inverse_left j, mul_eq_one_comm.mp (inverse_left j)⟩

set_option maxHeartbeats 1600000 in
lemma basis_eq {N x y : ℕ} (hxy : x < y) (hy : y < N) (j : Fin 6) :
    ((units j).val.map (Int.castRingHom ℚ)).mulVec (point N x y ∘ idx j) =
      point N x y ∘ idx 0 := by
  have hx := (hxy.trans hy).le
  funext i
  fin_cases j <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, units, backward, point, forms,
      idx, Nat.cast_sub hx, Nat.cast_sub hy.le, Nat.cast_sub hxy.le] <;> ring

end Goldbach.Splits
