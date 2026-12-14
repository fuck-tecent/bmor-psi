import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixGrade

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixMap.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Naturality of the image and quotient and restrictions of endomorphisms. -/
noncomputable section
namespace Dwork.Birch.Split

variable {R S : Type*} [CommRing R] [CommRing S]

set_option maxHeartbeats 800000 in
lemma inc_map (f : R →+* S) :
    (inc : Matrix I9 (Fin 6) R).map f = inc := by
  apply Matrix.ext
  rintro ⟨a,b⟩ j
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [inc]

set_option maxHeartbeats 800000 in
lemma pr_map (f : R →+* S) :
    (pr : Matrix (Fin 6) I9 R).map f = pr := by
  apply Matrix.ext
  rintro i ⟨a,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pr]

lemma quotient_map (f : R →+* S) :
    (quotient : Matrix (Fin 3) I9 R).map f = quotient := by
  apply Matrix.ext
  rintro i ⟨a,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [quotient]

lemma lift3_map (f : R →+* S) :
    (lift3 : Matrix I9 (Fin 3) R).map f = lift3 := by
  ext i j
  simp [lift3, apply_ite f]

lemma cut6_map (f : R →+* S) (M : Matrix I9 I9 R) :
    (cut6 M).map f = cut6 (M.map f) := by
  simp only [cut6, Matrix.map_mul, inc_map, pr_map]

lemma cut3_map (f : R →+* S) (M : Matrix I9 I9 R) :
    (cut3 M).map f = cut3 (M.map f) := by
  simp only [cut3, Matrix.map_mul, lift3_map, quotient_map]

lemma cut6_one (R : Type*) [CommRing R] :
    cut6 (1 : Matrix I9 I9 R) = 1 := by
  rw [cut6, Matrix.mul_one, pr_inc]

lemma cut3_one (R : Type*) [CommRing R] :
    cut3 (1 : Matrix I9 I9 R) = 1 := by
  rw [cut3, Matrix.mul_one, quotient_lift3]

lemma inc_cut6 {M : Matrix I9 I9 R} (hm : quotient * M * inc = (0 : Matrix (Fin 3) (Fin 6) R)) :
    inc * cut6 M = M * inc := by
  calc
    _ = inc * pr * M * inc := by simp only [cut6, Matrix.mul_assoc]
    _ = (inc * pr + lift3 * quotient) * M * inc := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc lift3 quotient M,
        Matrix.mul_assoc lift3, hm, Matrix.mul_zero, add_zero]
    _ = _ := by rw [split_id, Matrix.one_mul]

lemma cut3_quotient {M : Matrix I9 I9 R}
    (hm : quotient * M * inc = (0 : Matrix (Fin 3) (Fin 6) R)) :
    cut3 M * quotient = quotient * M := by
  calc
    _ = quotient * M * (lift3 * quotient) := by rw [cut3, Matrix.mul_assoc _ lift3]
    _ = quotient * M * (inc * pr + lift3 * quotient) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc _ inc, hm, Matrix.zero_mul, zero_add]
    _ = _ := by rw [split_id, Matrix.mul_one]

lemma cut6_mul {A B : Matrix I9 I9 R}
    (hb : quotient * B * inc = (0 : Matrix (Fin 3) (Fin 6) R)) :
    cut6 (A * B) = cut6 A * cut6 B := by
  rw [cut6, Matrix.mul_assoc, Matrix.mul_assoc A, ← inc_cut6 hb]
  simp only [cut6, Matrix.mul_assoc]

lemma quotient_zero {M : Matrix I9 I9 R} {Z : Matrix (Fin 3) (Fin 3) R}
    (hm : quotient * M = Z * quotient) : quotient * M * inc = (0 : Matrix (Fin 3) (Fin 6) R) := by
  rw [hm, Matrix.mul_assoc, quotient_inc, Matrix.mul_zero]

lemma quotient_zero_of_comm {M : Matrix I9 I9 R} {t : R}
    (hm : M * N9 = t • (N9 * M)) : quotient * M * inc = (0 : Matrix (Fin 3) (Fin 6) R) := by
  rw [← N9_seed, ← Matrix.mul_assoc, Matrix.mul_assoc quotient, hm, Matrix.mul_smul,
    ← Matrix.mul_assoc, quotient_N9, Matrix.zero_mul, smul_zero, Matrix.zero_mul]

end Dwork.Birch.Split
