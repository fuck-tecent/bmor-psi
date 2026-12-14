import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm

/-!
The two finite sections in the last three positive coordinates. We write Z
for the scaled last variable, to distinguish it from the ambient space W.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace

def slot (i j k : ℕ) : Idx := ![0, 0, 0, i, j, k]

variable (p : ℕ) [Fact p.Prime]

def U : W p := dworkGamma p • var 3
def V : W p := dworkGamma p • var 4
def Z : W p := dworkGamma p • var 5

def Q : W p := Z p ^ 2 + Z p
def R (l : ℂ_[p]) : W p :=
  (1 - l) • (U p * V p * Z p) - l • (U p * V p)

def basis8 (l : ℂ_[p]) : Fin 8 → W p :=
  ![1, U p, V p, Z p, U p * V p, U p * Z p, V p * Z p, R p l]

def basis6 : Fin 6 → W p :=
  ![1, Z p, Q p, U p, U p * Z p, U p * Q p]

theorem slot_eq (i j k : ℕ) :
    slot i j k = Pi.single 3 i + Pi.single 4 j + Pi.single 5 k := by
  funext t
  fin_cases t <;> simp [slot]

theorem UVZ_mk (i j k : ℕ) :
    U p ^ i * V p ^ j * Z p ^ k = dworkGamma p ^ (i+j+k) • mk (slot i j k) := by
  simp only [U, V, Z, smul_pow, smul_mul_assoc, mul_smul_comm,
    smul_smul, var_pow, monomial_mul_monomial, mul_one, pow_add, slot_eq, mk]
  congr 1
  ring

theorem X_leibniz (h : Fin 6) (f g : W p) :
    X h (f * g) = eulerOp h f * g + f * X h g := X_mul h f g

theorem X_UVZ (h : Fin 6) (i j k : ℕ) :
    X h (U p ^ i * V p ^ j * Z p ^ k) =
      (slot i j k h : ℂ_[p]) • (U p ^ i * V p ^ j * Z p ^ k) +
      dworkGamma p • (var h * (U p ^ i * V p ^ j * Z p ^ k)) := by
  simp only [X, add_apply, smul_apply, mulLeftCLM_apply]
  congr 1
  rw [UVZ_mk, map_smul, mk, eulerOp_monomial, smul_comm]

theorem X_UVZ_mul (h : Fin 6) (i j k : ℕ) (v : W p) :
    X h ((U p ^ i * V p ^ j * Z p ^ k) * v) =
      (slot i j k h : ℂ_[p]) • (U p ^ i * V p ^ j * Z p ^ k * v) +
      (U p ^ i * V p ^ j * Z p ^ k) * X h v := by
  rw [X_leibniz, UVZ_mk, map_smul]
  simp only [mk, eulerOp_monomial, smul_mul_assoc]
  rw [smul_comm]

theorem X0_UVZ (i j k : ℕ) :
    X 0 (U p ^ i * V p ^ j * Z p ^ k) =
      dworkGamma p • (var 0 * (U p ^ i * V p ^ j * Z p ^ k)) := by
  simp [X_UVZ, slot]

theorem X1_UVZ (i j k : ℕ) :
    X 1 (U p ^ i * V p ^ j * Z p ^ k) =
      dworkGamma p • (var 1 * (U p ^ i * V p ^ j * Z p ^ k)) := by
  simp [X_UVZ, slot]

theorem X2_UVZ (i j k : ℕ) :
    X 2 (U p ^ i * V p ^ j * Z p ^ k) =
      dworkGamma p • (var 2 * (U p ^ i * V p ^ j * Z p ^ k)) := by
  simp [X_UVZ, slot]

theorem X3_UVZ (i j k : ℕ) :
    X 3 (U p ^ i * V p ^ j * Z p ^ k) =
      (i : ℂ_[p]) • (U p ^ i * V p ^ j * Z p ^ k) +
      U p * (U p ^ i * V p ^ j * Z p ^ k) := by
  rw [X_UVZ, show slot i j k 3 = i by rfl]
  rw [show U p = dworkGamma p • var 3 by rfl, smul_mul_assoc]

theorem X4_UVZ (i j k : ℕ) :
    X 4 (U p ^ i * V p ^ j * Z p ^ k) =
      (j : ℂ_[p]) • (U p ^ i * V p ^ j * Z p ^ k) +
      V p * (U p ^ i * V p ^ j * Z p ^ k) := by
  rw [X_UVZ, show slot i j k 4 = j by rfl]
  rw [show V p = dworkGamma p • var 4 by rfl, smul_mul_assoc]

theorem X5_UVZ (i j k : ℕ) :
    X 5 (U p ^ i * V p ^ j * Z p ^ k) =
      (k : ℂ_[p]) • (U p ^ i * V p ^ j * Z p ^ k) +
      Z p * (U p ^ i * V p ^ j * Z p ^ k) := by
  rw [X_UVZ, show slot i j k 5 = k by rfl]
  rw [show Z p = dworkGamma p • var 5 by rfl, smul_mul_assoc]

end Dwork.FKM
