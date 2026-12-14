import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropCert

/-!
# Certified U6 Bounds (Part A: indices 0..63)
-/

namespace Maynard2019PrimesMissingDecimalDigit

namespace DropCert

lemma cert_U6_0 : sumPow2 cellU6 3 0 ≤ 306000 := by decide
lemma cert_U6_1 : sumPow2 cellU6 3 8 ≤ 3200000 := by decide
lemma cert_U6_2 : sumPow2 cellU6 3 16 ≤ 9170000 := by decide
lemma cert_U6_3a : sumPow2 cellU6 2 24 ≤ 5680000 := by decide
lemma cert_U6_3b : sumPow2 cellU6 2 28 ≤ 4940000 := by decide
lemma cert_U6_4a : sumPow2 cellU6 2 32 ≤ 4260000 := by decide
lemma cert_U6_4b : sumPow2 cellU6 2 36 ≤ 4700000 := by decide
lemma cert_U6_5a : sumPow2 cellU6 2 40 ≤ 5320000 := by decide
lemma cert_U6_5b : sumPow2 cellU6 2 44 ≤ 5450000 := by decide
lemma cert_U6_6a : sumPow2 cellU6 2 48 ≤ 5120000 := by decide
lemma cert_U6_6b : sumPow2 cellU6 2 52 ≤ 4530000 := by decide
lemma cert_U6_7a : sumPow2 cellU6 2 56 ≤ 3720000 := by decide
lemma cert_U6_7b : sumPow2 cellU6 2 60 ≤ 3020000 := by decide

lemma cert_U6_partA :
    sumPow2 cellU6 3 0 + sumPow2 cellU6 3 8 + sumPow2 cellU6 3 16 +
    sumPow2 cellU6 3 24 + sumPow2 cellU6 3 32 + sumPow2 cellU6 3 40 +
    sumPow2 cellU6 3 48 + sumPow2 cellU6 3 56 ≤ 59416000 := by
  have h0 := cert_U6_0; have h1 := cert_U6_1; have h2 := cert_U6_2
  have h3a := cert_U6_3a; have h3b := cert_U6_3b
  have h4a := cert_U6_4a; have h4b := cert_U6_4b
  have h5a := cert_U6_5a; have h5b := cert_U6_5b
  have h6a := cert_U6_6a; have h6b := cert_U6_6b
  have h7a := cert_U6_7a; have h7b := cert_U6_7b
  have s3 : sumPow2 cellU6 3 24 = sumPow2 cellU6 2 24 + sumPow2 cellU6 2 28 := by rw [sumPow2]; congr 2
  have s4 : sumPow2 cellU6 3 32 = sumPow2 cellU6 2 32 + sumPow2 cellU6 2 36 := by rw [sumPow2]; congr 2
  have s5 : sumPow2 cellU6 3 40 = sumPow2 cellU6 2 40 + sumPow2 cellU6 2 44 := by rw [sumPow2]; congr 2
  have s6 : sumPow2 cellU6 3 48 = sumPow2 cellU6 2 48 + sumPow2 cellU6 2 52 := by rw [sumPow2]; congr 2
  have s7 : sumPow2 cellU6 3 56 = sumPow2 cellU6 2 56 + sumPow2 cellU6 2 60 := by rw [sumPow2]; congr 2
  omega

end DropCert

end Maynard2019PrimesMissingDecimalDigit
