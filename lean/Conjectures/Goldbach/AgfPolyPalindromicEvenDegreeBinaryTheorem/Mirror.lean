import Mathlib
open Polynomial
noncomputable section
namespace SesameMirror

def mirror (k : ℕ) (f : ℤ[X]) :=
  ∀ i : ℕ, i ≤ 2*k → f.coeff i = f.coeff (2*k-i)

def E (k : ℕ) : ℤ[X] := (X - C 1) ^ (2*k)
def F (k : ℕ) (a p : ℤ) := C a * E k + C p * X^k
def lift (k : ℕ) (a p v : ℤ) (R : ℤ[X]) := F k a p + C (p^2*v) * R

lemma ec (k : ℕ) (i : ℕ) : (E k).coeff i = (-1:ℤ)^(2*k-i) * ((2*k).choose i:ℤ) := by
  rw [E,sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]

lemma top (k : ℕ) : (E k).coeff (2*k) = 1 := by simp [ec]
lemma symmE (k : ℕ) : mirror k (E k) := by
  intro i hi
  rw [ec, ec, Nat.sub_sub_self hi, Nat.choose_symm hi]
  congr 1
  have e : ((-1:ℤ) ^ (2*k-i)) * (-1:ℤ)^i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi, pow_mul];simp
  have e' : ((-1:ℤ)^i) * (-1:ℤ)^i = 1 := by rw [← mul_pow];simp
  exact mul_right_cancel₀ (by simp : (-1:ℤ)^i ≠ 0) (e.trans e'.symm)

lemma mirror.add {k : ℕ} {f g : ℤ[X]} (hf : mirror k f) (hg : mirror k g) :
    mirror k (f+g) := by
  intro i hi; rw [coeff_add,coeff_add,hf i hi,hg i hi]

lemma mirror.sub {k : ℕ} {f g : ℤ[X]} (hf : mirror k f) (hg : mirror k g) :
    mirror k (f-g) := by
  intro i hi; rw [coeff_sub,coeff_sub,hf i hi,hg i hi]

lemma mirror.scale {k : ℕ} {f : ℤ[X]} (hf : mirror k f) (a : ℤ) :
    mirror k (C a * f) := by
  intro i hi; rw [coeff_C_mul,coeff_C_mul,hf i hi]

lemma symmF (k : ℕ) (a p : ℤ) : mirror k (F k a p) := by
  apply ((symmE k).scale a).add
  apply mirror.scale
  intro i hi
  rw [coeff_X_pow, coeff_X_pow]
  split_ifs <;> first | rfl | omega

lemma nF (k : ℕ) (a p : ℤ) : (F k a p).natDegree ≤ 2*k := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by rw [E,natDegree_pow,natDegree_X_sub_C, mul_one])
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

lemma lF {k : ℕ} (hk : 1 ≤ k) (a p : ℤ) : (F k a p).coeff (2*k) = a := by
  simp [F, top, coeff_X_pow,show 2*k ≠ k by omega]
end SesameMirror
