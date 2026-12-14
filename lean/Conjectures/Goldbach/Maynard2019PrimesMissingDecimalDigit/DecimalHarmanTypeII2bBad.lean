import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanTypeII2bCore

/-!
# Harman Type II Bounds (Part 2b Bad-Box Machinery for Terms 5, 6, 7)

Provides the bad-box classification (`term4sum_bad_cases`) and the 6 compact slot lemmas
(`term4sum_diag_slot_le`, `term4sum_str1_slot_le`, `term4sum_str2_slot_le`,
`term4sum_str3_slot_le`, `term4sum_str4_slot_le`, `term4sum_nearX_le`) that bound all
bad 4D boxes in `harmanTypeII4Sum C (base4Set idx C)`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset Filter

section Term4SumBadCases

/-- Strip implication from a failed `boxInTypeII` on a product of 2 primes. -/
lemma strip_of_fail_box2 {k M ja jb a b : ℕ} {C : HarmanCutoffs}
    (ha_u : (a : ℝ) ≤ (bucketEdge (10 ^ k) M ja : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (ha_l : (bucketEdge (10 ^ k) M (ja + 1) : ℝ) ≤ (a : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hb_u : (b : ℝ) ≤ (bucketEdge (10 ^ k) M jb : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hb_l : (bucketEdge (10 ^ k) M (jb + 1) : ℝ) ≤ (b : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hin : inTypeII C (a * b))
    (hfail : ¬ boxInTypeII C (bucketEdge (10 ^ k) M ja * bucketEdge (10 ^ k) M jb)
      (bucketEdge (10 ^ k) M (ja + 1) * bucketEdge (10 ^ k) M (jb + 1))) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    ∃ Z ∈ ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ),
      (Z : ℝ) / X ^ (2 * δ) ≤ ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) := by
  intro X δ
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX2 : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hpow : X ^ δ * X ^ δ = X ^ (2 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
  set L := bucketEdge (10 ^ k) M
  have hup : ((a * b : ℕ) : ℝ) ≤ ((L ja * L jb : ℕ) : ℝ) * X ^ (2 * δ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc (a : ℝ) * (b : ℝ) ≤ (L ja : ℝ) * X ^ δ * ((L jb : ℝ) * X ^ δ) :=
          mul_le_mul ha_u hb_u (Nat.cast_nonneg _) (by positivity)
      _ = (L ja : ℝ) * (L jb : ℝ) * (X ^ δ * X ^ δ) := by ring
      _ = (L ja : ℝ) * (L jb : ℝ) * X ^ (2 * δ) := by rw [hpow]
  have hdn : ((L (ja + 1) * L (jb + 1) : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) * X ^ (2 * δ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc (L (ja + 1) : ℝ) * (L (jb + 1) : ℝ) ≤ (a : ℝ) * X ^ δ * ((b : ℝ) * X ^ δ) :=
          mul_le_mul ha_l hb_l (Nat.cast_nonneg _) (by positivity)
      _ = (a : ℝ) * (b : ℝ) * (X ^ δ * X ^ δ) := by ring
      _ = (a : ℝ) * (b : ℝ) * X ^ (2 * δ) := by rw [hpow]
  rcases hin with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · by_cases h1 : L ja * L jb < C.z₂
    · refine ⟨C.z₂, by simp, (div_le_self (Nat.cast_nonneg _) hX2).trans (Nat.cast_le.mpr hlo),
        hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
    · have h2 : C.z₃ < L (ja + 1) * L (jb + 1) := by
        by_contra hle; exact hfail (Or.inl ⟨by omega, by omega⟩)
      refine ⟨C.z₃, by simp, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr h2.le).trans hdn),
        (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX2)⟩
  · by_cases h1 : L ja * L jb < C.z₅
    · refine ⟨C.z₅, by simp, (div_le_self (Nat.cast_nonneg _) hX2).trans (Nat.cast_le.mpr hlo),
        hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
    · have h2 : C.z₆ < L (ja + 1) * L (jb + 1) := by
        by_contra hle; exact hfail (Or.inr ⟨by omega, by omega⟩)
      refine ⟨C.z₆, by simp, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr h2.le).trans hdn),
        (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX2)⟩

/-- Strip implication from a failed `boxInTypeII` on a product of 3 primes. -/
lemma strip_of_fail_box3 {k M ja jb jc a b c : ℕ} {C : HarmanCutoffs}
    (ha_u : (a : ℝ) ≤ (bucketEdge (10 ^ k) M ja : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (ha_l : (bucketEdge (10 ^ k) M (ja + 1) : ℝ) ≤ (a : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hb_u : (b : ℝ) ≤ (bucketEdge (10 ^ k) M jb : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hb_l : (bucketEdge (10 ^ k) M (jb + 1) : ℝ) ≤ (b : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hc_u : (c : ℝ) ≤ (bucketEdge (10 ^ k) M jc : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hc_l : (bucketEdge (10 ^ k) M (jc + 1) : ℝ) ≤ (c : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hin : inTypeII C (a * b * c))
    (hfail : ¬ boxInTypeII C (bucketEdge (10 ^ k) M ja * bucketEdge (10 ^ k) M jb * bucketEdge (10 ^ k) M jc)
      (bucketEdge (10 ^ k) M (ja + 1) * bucketEdge (10 ^ k) M (jb + 1) * bucketEdge (10 ^ k) M (jc + 1))) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    ∃ Z ∈ ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ),
      (Z : ℝ) / X ^ (3 * δ) ≤ ((a * b * c : ℕ) : ℝ) ∧ ((a * b * c : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) := by
  intro X δ
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX3 : 1 ≤ X ^ (3 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hpow : X ^ δ * X ^ δ * X ^ δ = X ^ (3 * δ) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
  set L := bucketEdge (10 ^ k) M
  have hup : ((a * b * c : ℕ) : ℝ) ≤ ((L ja * L jb * L jc : ℕ) : ℝ) * X ^ (3 * δ) := by
    push_cast
    calc (a : ℝ) * (b : ℝ) * (c : ℝ)
        ≤ (L ja : ℝ) * X ^ δ * ((L jb : ℝ) * X ^ δ) * ((L jc : ℝ) * X ^ δ) :=
          mul_le_mul (mul_le_mul ha_u hb_u (Nat.cast_nonneg _) (by positivity)) hc_u (Nat.cast_nonneg _) (by positivity)
      _ = (L ja : ℝ) * (L jb : ℝ) * (L jc : ℝ) * (X ^ δ * X ^ δ * X ^ δ) := by ring
      _ = (L ja : ℝ) * (L jb : ℝ) * (L jc : ℝ) * X ^ (3 * δ) := by rw [hpow]
  have hdn : ((L (ja + 1) * L (jb + 1) * L (jc + 1) : ℕ) : ℝ) ≤ ((a * b * c : ℕ) : ℝ) * X ^ (3 * δ) := by
    push_cast
    calc (L (ja + 1) : ℝ) * (L (jb + 1) : ℝ) * (L (jc + 1) : ℝ)
        ≤ (a : ℝ) * X ^ δ * ((b : ℝ) * X ^ δ) * ((c : ℝ) * X ^ δ) :=
          mul_le_mul (mul_le_mul ha_l hb_l (Nat.cast_nonneg _) (by positivity)) hc_l (Nat.cast_nonneg _) (by positivity)
      _ = (a : ℝ) * (b : ℝ) * (c : ℝ) * (X ^ δ * X ^ δ * X ^ δ) := by ring
      _ = (a : ℝ) * (b : ℝ) * (c : ℝ) * X ^ (3 * δ) := by rw [hpow]
  rcases hin with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · by_cases h1 : L ja * L jb * L jc < C.z₂
    · refine ⟨C.z₂, by simp, (div_le_self (Nat.cast_nonneg _) hX3).trans (Nat.cast_le.mpr hlo),
        hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
    · have h2 : C.z₃ < L (ja + 1) * L (jb + 1) * L (jc + 1) := by
        by_contra hle; exact hfail (Or.inl ⟨by omega, by omega⟩)
      refine ⟨C.z₃, by simp, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr h2.le).trans hdn),
        (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX3)⟩
  · by_cases h1 : L ja * L jb * L jc < C.z₅
    · refine ⟨C.z₅, by simp, (div_le_self (Nat.cast_nonneg _) hX3).trans (Nat.cast_le.mpr hlo),
        hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
    · have h2 : C.z₆ < L (ja + 1) * L (jb + 1) * L (jc + 1) := by
        by_contra hle; exact hfail (Or.inr ⟨by omega, by omega⟩)
      refine ⟨C.z₆, by simp, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr h2.le).trans hdn),
        (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX3)⟩

/-- Strip implication from a failed `boxInTypeII` on a product of 4 primes. -/
lemma strip_of_fail_box4 {k M ja jb jc jd a b c d : ℕ} {C : HarmanCutoffs}
    (ha_u : (a : ℝ) ≤ (bucketEdge (10 ^ k) M ja : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (ha_l : (bucketEdge (10 ^ k) M (ja + 1) : ℝ) ≤ (a : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hb_u : (b : ℝ) ≤ (bucketEdge (10 ^ k) M jb : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hb_l : (bucketEdge (10 ^ k) M (jb + 1) : ℝ) ≤ (b : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hc_u : (c : ℝ) ≤ (bucketEdge (10 ^ k) M jc : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hc_l : (bucketEdge (10 ^ k) M (jc + 1) : ℝ) ≤ (c : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hd_u : (d : ℝ) ≤ (bucketEdge (10 ^ k) M jd : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hd_l : (bucketEdge (10 ^ k) M (jd + 1) : ℝ) ≤ (d : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)))
    (hin : inTypeII C (a * b * c * d))
    (hfail : ¬ boxInTypeII C
      (bucketEdge (10 ^ k) M ja * bucketEdge (10 ^ k) M jb * bucketEdge (10 ^ k) M jc * bucketEdge (10 ^ k) M jd)
      (bucketEdge (10 ^ k) M (ja + 1) * bucketEdge (10 ^ k) M (jb + 1) * bucketEdge (10 ^ k) M (jc + 1) * bucketEdge (10 ^ k) M (jd + 1))) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    ∃ Z ∈ ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ),
      (Z : ℝ) / X ^ (4 * δ) ≤ ((a * b * c * d : ℕ) : ℝ) ∧ ((a * b * c * d : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (4 * δ) := by
  intro X δ
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX4 : 1 ≤ X ^ (4 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hpow : X ^ δ * X ^ δ * X ^ δ * X ^ δ = X ^ (4 * δ) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
  set L := bucketEdge (10 ^ k) M
  have hup : ((a * b * c * d : ℕ) : ℝ) ≤ ((L ja * L jb * L jc * L jd : ℕ) : ℝ) * X ^ (4 * δ) := by
    push_cast
    calc (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)
        ≤ (L ja : ℝ) * X ^ δ * ((L jb : ℝ) * X ^ δ) * ((L jc : ℝ) * X ^ δ) * ((L jd : ℝ) * X ^ δ) :=
          mul_le_mul (mul_le_mul (mul_le_mul ha_u hb_u (Nat.cast_nonneg _) (by positivity))
            hc_u (Nat.cast_nonneg _) (by positivity)) hd_u (Nat.cast_nonneg _) (by positivity)
      _ = (L ja : ℝ) * (L jb : ℝ) * (L jc : ℝ) * (L jd : ℝ) * (X ^ δ * X ^ δ * X ^ δ * X ^ δ) := by ring
      _ = (L ja : ℝ) * (L jb : ℝ) * (L jc : ℝ) * (L jd : ℝ) * X ^ (4 * δ) := by rw [hpow]
  have hdn : ((L (ja + 1) * L (jb + 1) * L (jc + 1) * L (jd + 1) : ℕ) : ℝ) ≤ ((a * b * c * d : ℕ) : ℝ) * X ^ (4 * δ) := by
    push_cast
    calc (L (ja + 1) : ℝ) * (L (jb + 1) : ℝ) * (L (jc + 1) : ℝ) * (L (jd + 1) : ℝ)
        ≤ (a : ℝ) * X ^ δ * ((b : ℝ) * X ^ δ) * ((c : ℝ) * X ^ δ) * ((d : ℝ) * X ^ δ) :=
          mul_le_mul (mul_le_mul (mul_le_mul ha_l hb_l (Nat.cast_nonneg _) (by positivity))
            hc_l (Nat.cast_nonneg _) (by positivity)) hd_l (Nat.cast_nonneg _) (by positivity)
      _ = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * (X ^ δ * X ^ δ * X ^ δ * X ^ δ) := by ring
      _ = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * X ^ (4 * δ) := by rw [hpow]
  rcases hin with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · by_cases h1 : L ja * L jb * L jc * L jd < C.z₂
    · refine ⟨C.z₂, by simp, (div_le_self (Nat.cast_nonneg _) hX4).trans (Nat.cast_le.mpr hlo),
        hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
    · have h2 : C.z₃ < L (ja + 1) * L (jb + 1) * L (jc + 1) * L (jd + 1) := by
        by_contra hle; exact hfail (Or.inl ⟨by omega, by omega⟩)
      refine ⟨C.z₃, by simp, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr h2.le).trans hdn),
        (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX4)⟩
  · by_cases h1 : L ja * L jb * L jc * L jd < C.z₅
    · refine ⟨C.z₅, by simp, (div_le_self (Nat.cast_nonneg _) hX4).trans (Nat.cast_le.mpr hlo),
        hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
    · have h2 : C.z₆ < L (ja + 1) * L (jb + 1) * L (jc + 1) * L (jd + 1) := by
        by_contra hle; exact hfail (Or.inr ⟨by omega, by omega⟩)
      refine ⟨C.z₆, by simp, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr h2.le).trans hdn),
        (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX4)⟩

/-- Classification of bad 4D bucket quadruples in Terms 5, 6, 7. -/
lemma term4sum_bad_cases {idx : Fin 3} {k M jp jq jr js p q r s : ℕ} {C : HarmanCutoffs}
    (hCX : C.X = 10 ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((10 ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hpq : (p, q) ∈ base4Set idx C) (hr : r ∈ primeIco C.z₁ q) (hs : s ∈ primeIco C.z₁ r)
    (hnot4 : ¬ noTypeII4 C p q r s) (hpqrs2 : p * q * r * s * s < C.X)
    (hbp : p ∈ primeBucket (10 ^ k) M jp) (hbq : q ∈ primeBucket (10 ^ k) M jq)
    (hbr : r ∈ primeBucket (10 ^ k) M jr) (hbs : s ∈ primeBucket (10 ^ k) M js)
    (hbad : ¬ isGood4 idx C M jp jq jr js) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    let Z1 : Finset ℕ := {C.z₁, C.z₂, C.z₃, C.z₄}
    let Z4 : Finset ℕ := {C.z₂, C.z₃, C.z₅, C.z₆}
    (jp = jq ∨ jq = jr ∨ jr = js) ∨
    (∃ Z ∈ Z1, (Z : ℝ) / X ^ δ ≤ (p : ℝ) ∧ (p : ℝ) ≤ (Z : ℝ) * X ^ δ) ∨
    ((C.z₁ : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    ((C.z₁ : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    ((C.z₁ : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    ((C.z₆ : ℝ) / X ^ (3 * δ) ≤ ((p * q * q : ℕ) : ℝ) ∧ ((p * q * q : ℕ) : ℝ) ≤ (C.z₆ : ℝ)) ∨
    (X ≤ ((p * q * r * s : ℕ) : ℝ) * (s : ℝ) * X ^ (5 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((p * r : ℕ) : ℝ) ∧ ((p * r : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((p * s : ℕ) : ℝ) ∧ ((p * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((q * r : ℕ) : ℝ) ∧ ((q * r : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((q * s : ℕ) : ℝ) ∧ ((q * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((r * s : ℕ) : ℝ) ∧ ((r * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (3 * δ) ≤ ((p * q * r : ℕ) : ℝ) ∧ ((p * q * r : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (3 * δ) ≤ ((p * q * s : ℕ) : ℝ) ∧ ((p * q * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (3 * δ) ≤ ((p * r * s : ℕ) : ℝ) ∧ ((p * r * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (3 * δ) ≤ ((q * r * s : ℕ) : ℝ) ∧ ((q * r * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ)) ∨
    (∃ Z ∈ Z4, (Z : ℝ) / X ^ (4 * δ) ≤ ((p * q * r * s : ℕ) : ℝ) ∧ ((p * q * r * s : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (4 * δ)) := by
  intro X δ Z1 Z4
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX1N : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hM1 : 1 ≤ M := by omega
  have hXδ1 : 1 ≤ X ^ δ := Real.one_le_rpow hX1 (by positivity)
  have hX2δ1 : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hord : C.z₁ ≤ s ∧ s < r ∧ r < q ∧ q < p := by
    have hs' := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
    have hr' := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
    have hq_lt_p : q < p := by
      fin_cases idx <;> dsimp [base4Set, reg5Base, reg6Base, reg9Base] at hpq <;>
        exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp (Finset.mem_filter.mp hpq).1).2).1).2
    exact ⟨hs'.1, hs'.2, hr'.2, hq_lt_p⟩
  have hp_ge_z1 : C.z₁ ≤ p := by omega
  have hq_ge_z1 : C.z₁ ≤ q := by omega
  have hr_ge_z1 : C.z₁ ≤ r := by omega
  have hs_ge_z1 : C.z₁ ≤ s := hord.1
  have hp_b := primeBucket_bounds hM1 (bucketEdge_ge_2500_of_mem_z1 hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hp_ge_z1)) (mem_primeBucket.mp hbp).2.1) hgap hbp
  have hq_b := primeBucket_bounds hM1 (bucketEdge_ge_2500_of_mem_z1 hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hq_ge_z1)) (mem_primeBucket.mp hbq).2.1) hgap hbq
  have hr_b := primeBucket_bounds hM1 (bucketEdge_ge_2500_of_mem_z1 hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hr_ge_z1)) (mem_primeBucket.mp hbr).2.1) hgap hbr
  have hs_b := primeBucket_bounds hM1 (bucketEdge_ge_2500_of_mem_z1 hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hs_ge_z1)) (mem_primeBucket.mp hbs).2.1) hgap hbs
  set L := bucketEdge (10 ^ k) M
  by_cases h1 : L jp < C.z₁
  · right; left
    exact ⟨C.z₁, by simp [Z1], (div_le_self (Nat.cast_nonneg _) hXδ1).trans (Nat.cast_le.mpr hp_ge_z1),
      hp_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
  by_cases h2 : L jq < C.z₁
  · right; right; left
    exact ⟨Nat.cast_le.mpr hq_ge_z1, hq_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2.le) (by positivity))⟩
  by_cases h3 : L jr < C.z₁
  · right; right; right; left
    exact ⟨Nat.cast_le.mpr hr_ge_z1, hr_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h3.le) (by positivity))⟩
  by_cases h4 : L js < C.z₁
  · right; right; right; right; left
    exact ⟨Nat.cast_le.mpr hs_ge_z1, hs_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h4.le) (by positivity))⟩
  by_cases hdiag : jp = jq ∨ jq = jr ∨ jr = js
  · exact Or.inl hdiag
  have hlt_j : ∀ {a b ja jb : ℕ}, a < b → a ∈ primeBucket (10 ^ k) M ja → b ∈ primeBucket (10 ^ k) M jb →
      ja ≠ jb → ja < jb := by
    intro a b ja jb hab ha hb hne
    by_contra hge; push Not at hge
    have hgt : jb < ja := by omega
    have hle : bucketEdge (10 ^ k) M (jb + 1) ≤ bucketEdge (10 ^ k) M ja := bucketEdge_mono hX1N hM1 (by omega)
    have hb_lt := (mem_primeBucket.mp hb).2.1; have ha_lo := (mem_primeBucket.mp ha).1; omega
  have hjs_jr : js < jr := hlt_j hord.2.1 hbs hbr (fun h => hdiag (Or.inr (Or.inr h.symm)))
  have hjr_jq : jr < jq := hlt_j hord.2.2.1 hbr hbq (fun h => hdiag (Or.inr (Or.inl h.symm)))
  have hjq_jp : jq < jp := hlt_j hord.2.2.2 hbq hbp (fun h => hdiag (Or.inl h.symm))
  -- Check `base4BoxGood idx C M jp jq`!
  have hpow2 : X ^ δ * X ^ δ = X ^ (2 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
  have hpow3 : X ^ δ * X ^ δ * X ^ δ = X ^ (3 * δ) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
  by_cases hbase : ¬ base4BoxGood idx C M jp jq
  · have hpair_hi : ∀ Z ∈ Z4, p * q < Z → Z < L (jp + 1) * L (jq + 1) →
        ∃ Z' ∈ Z4, (Z' : ℝ) / X ^ (2 * δ) ≤ ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) ≤ (Z' : ℝ) * X ^ (2 * δ) := by
      intro Z hZ hlt hgt
      refine ⟨Z, hZ, ?_, (Nat.cast_le.mpr hlt.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX2δ1)⟩
      rw [div_le_iff₀ (by positivity), Nat.cast_mul]
      calc (Z : ℝ) ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) := by exact_mod_cast hgt.le
        _ ≤ (p : ℝ) * X ^ δ * ((q : ℝ) * X ^ δ) := mul_le_mul hp_b.2.2.1 hq_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
        _ = (p : ℝ) * (q : ℝ) * (X ^ δ * X ^ δ) := by ring
        _ = (p : ℝ) * (q : ℝ) * X ^ (2 * δ) := by rw [hpow2]
    have hpair_lo : ∀ Z ∈ Z4, Z ≤ p * q → L jp * L jq < Z →
        ∃ Z' ∈ Z4, (Z' : ℝ) / X ^ (2 * δ) ≤ ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) ≤ (Z' : ℝ) * X ^ (2 * δ) := by
      intro Z hZ hge hlt
      refine ⟨Z, hZ, (div_le_self (Nat.cast_nonneg _) hX2δ1).trans (Nat.cast_le.mpr hge), ?_⟩
      rw [Nat.cast_mul]
      calc (p : ℝ) * (q : ℝ) ≤ (L jp : ℝ) * X ^ δ * ((L jq : ℝ) * X ^ δ) :=
            mul_le_mul hp_b.2.2.2 hq_b.2.2.2 (Nat.cast_nonneg _) (by positivity)
        _ = ((L jp * L jq : ℕ) : ℝ) * (X ^ δ * X ^ δ) := by rw [Nat.cast_mul]; ring
        _ = ((L jp * L jq : ℕ) : ℝ) * X ^ (2 * δ) := by rw [hpow2]
        _ ≤ (Z : ℝ) * X ^ (2 * δ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (by positivity)
    have hpq2_hi : p * q * q < C.z₆ → C.z₆ < L (jp + 1) * L (jq + 1) * L (jq + 1) →
        (C.z₆ : ℝ) / X ^ (3 * δ) ≤ ((p * q * q : ℕ) : ℝ) ∧ ((p * q * q : ℕ) : ℝ) ≤ (C.z₆ : ℝ) := by
      intro hlt hgt
      refine ⟨?_, Nat.cast_le.mpr hlt.le⟩
      rw [div_le_iff₀ (by positivity)]; push_cast
      calc (C.z₆ : ℝ) ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) * (L (jq + 1) : ℝ) := by exact_mod_cast hgt.le
        _ ≤ (p : ℝ) * X ^ δ * ((q : ℝ) * X ^ δ) * ((q : ℝ) * X ^ δ) :=
            mul_le_mul (mul_le_mul hp_b.2.2.1 hq_b.2.2.1 (Nat.cast_nonneg _) (by positivity))
              hq_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
        _ = (p : ℝ) * (q : ℝ) * (q : ℝ) * (X ^ δ * X ^ δ * X ^ δ) := by ring
        _ = (p : ℝ) * (q : ℝ) * (q : ℝ) * X ^ (3 * δ) := by rw [hpow3]
    have hp_hi : ∀ Z ∈ Z1, p < Z → Z < L (jp + 1) →
        ∃ Z' ∈ Z1, (Z' : ℝ) / X ^ δ ≤ (p : ℝ) ∧ (p : ℝ) ≤ (Z' : ℝ) * X ^ δ := fun Z hZ hlt hgt =>
      ⟨Z, hZ, (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr hgt.le).trans hp_b.2.2.1),
        (Nat.cast_le.mpr hlt.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hXδ1)⟩
    have hp_lo : ∀ Z ∈ Z1, Z ≤ p → L jp < Z →
        ∃ Z' ∈ Z1, (Z' : ℝ) / X ^ δ ≤ (p : ℝ) ∧ (p : ℝ) ≤ (Z' : ℝ) * X ^ δ := fun Z hZ hge hlt =>
      ⟨Z, hZ, (div_le_self (Nat.cast_nonneg _) hXδ1).trans (Nat.cast_le.mpr hge),
        hp_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (by positivity))⟩
    fin_cases idx
    · dsimp [base4Set, reg5Base] at hpq; unfold base4BoxGood at hbase; dsimp only at hbase; rw [hCX] at hbase
      have hpq' := Finset.mem_filter.mp hpq
      have hp2 : p < C.z₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpq'.1).1).1).2
      by_cases ha : C.z₂ < L (jp + 1)
      · exact Or.inr (Or.inl (hp_hi C.z₂ (by simp [Z1]) hp2 ha))
      by_cases hb : L jp * L jq < C.z₃
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_lo C.z₃ (by simp [Z4]) hpq'.2.2.1 hb))))))))
      by_cases hc : C.z₅ < L (jp + 1) * L (jq + 1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_hi C.z₅ (by simp [Z4]) hpq'.2.2.2.1 hc))))))))
      have hd : C.z₆ < L (jp + 1) * L (jq + 1) * L (jq + 1) := by
        by_contra hle; exact hbase ⟨Nat.le_of_not_lt ha, Nat.le_of_not_lt hb, Nat.le_of_not_lt hc, Nat.le_of_not_lt hle⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpq2_hi hpq'.2.2.2.2 hd))))))
    · dsimp [base4Set, reg6Base] at hpq; unfold base4BoxGood at hbase; dsimp only at hbase; rw [hCX] at hbase
      have hpq' := Finset.mem_filter.mp hpq
      have hp2 : p < C.z₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpq'.1).1).1).2
      by_cases ha : C.z₂ < L (jp + 1)
      · exact Or.inr (Or.inl (hp_hi C.z₂ (by simp [Z1]) hp2 ha))
      have hb : C.z₂ < L (jp + 1) * L (jq + 1) := by
        by_contra hle; exact hbase ⟨Nat.le_of_not_lt ha, Nat.le_of_not_lt hle⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_hi C.z₂ (by simp [Z4]) hpq'.2.2 hb))))))))
    · dsimp [base4Set, reg9Base] at hpq; unfold base4BoxGood at hbase; dsimp only at hbase; rw [hCX] at hbase
      have hpq' := Finset.mem_filter.mp hpq
      have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpq'.1).1).1
      by_cases ha1 : L jp < C.z₃
      · exact Or.inr (Or.inl (hp_lo C.z₃ (by simp [Z1]) hp_ico.1 ha1))
      by_cases ha2 : C.z₄ < L (jp + 1)
      · exact Or.inr (Or.inl (hp_hi C.z₄ (by simp [Z1]) hp_ico.2 ha2))
      by_cases hb : L jp * L jq < C.z₃
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_lo C.z₃ (by simp [Z4]) hpq'.2.2.1 hb))))))))
      by_cases hc : C.z₅ < L (jp + 1) * L (jq + 1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_hi C.z₅ (by simp [Z4]) hpq'.2.2.2.1 hc))))))))
      have hd : C.z₆ < L (jp + 1) * L (jq + 1) * L (jq + 1) := by
        by_contra hle; exact hbase ⟨Nat.le_of_not_lt ha1, Nat.le_of_not_lt ha2, Nat.le_of_not_lt hb, Nat.le_of_not_lt hc, Nat.le_of_not_lt hle⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpq2_hi hpq'.2.2.2.2 hd))))))
  push Not at hbase
  -- Check `p * q * r * s^2` near `X`!
  by_cases hnear : 10 ^ k < L (jp + 1) * L (jq + 1) * L (jr + 1) * L (js + 1) * L (js + 1)
  · right; right; right; right; right; right; left
    have hpow5 : X ^ δ * X ^ δ * X ^ δ * X ^ δ * X ^ δ = X ^ (5 * δ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
    have hleR : X ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) * (L (jr + 1) : ℝ) * (L (js + 1) : ℝ) * (L (js + 1) : ℝ) := by
      dsimp [X]; exact_mod_cast hnear.le
    push_cast
    calc X ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) * (L (jr + 1) : ℝ) * (L (js + 1) : ℝ) * (L (js + 1) : ℝ) := hleR
      _ ≤ (p : ℝ) * X ^ δ * ((q : ℝ) * X ^ δ) * ((r : ℝ) * X ^ δ) * ((s : ℝ) * X ^ δ) * ((s : ℝ) * X ^ δ) :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hp_b.2.2.1 hq_b.2.2.1 (Nat.cast_nonneg _) (by positivity))
            hr_b.2.2.1 (Nat.cast_nonneg _) (by positivity)) hs_b.2.2.1 (Nat.cast_nonneg _) (by positivity))
            hs_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
      _ = (p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ) * (s : ℝ) * (X ^ δ * X ^ δ * X ^ δ * X ^ δ * X ^ δ) := by ring
      _ = (p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ) * (s : ℝ) * X ^ (5 * δ) := by rw [hpow5]
  -- Now ALL 11 `boxInTypeII` fail, while `¬ noTypeII4 C p q r s` holds!
  have hnot_boxes : ¬ (boxInTypeII C (L jp * L jq) (L (jp + 1) * L (jq + 1)) ∨
      boxInTypeII C (L jp * L jr) (L (jp + 1) * L (jr + 1)) ∨
      boxInTypeII C (L jp * L js) (L (jp + 1) * L (js + 1)) ∨
      boxInTypeII C (L jq * L jr) (L (jq + 1) * L (jr + 1)) ∨
      boxInTypeII C (L jq * L js) (L (jq + 1) * L (js + 1)) ∨
      boxInTypeII C (L jr * L js) (L (jr + 1) * L (js + 1)) ∨
      boxInTypeII C (L jp * L jq * L jr) (L (jp + 1) * L (jq + 1) * L (jr + 1)) ∨
      boxInTypeII C (L jp * L jq * L js) (L (jp + 1) * L (jq + 1) * L (js + 1)) ∨
      boxInTypeII C (L jp * L jr * L js) (L (jp + 1) * L (jr + 1) * L (js + 1)) ∨
      boxInTypeII C (L jq * L jr * L js) (L (jq + 1) * L (jr + 1) * L (js + 1)) ∨
      boxInTypeII C (L jp * L jq * L jr * L js) (L (jp + 1) * L (jq + 1) * L (jr + 1) * L (js + 1))) := by
    intro hc; apply hbad; unfold isGood4; rw [hCX]
    exact ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2, Nat.le_of_not_lt h3, Nat.le_of_not_lt h4,
      hjs_jr, hjr_jq, hjq_jp, hbase, Nat.le_of_not_lt hnear, hc⟩
  -- Extract which of the 11 subset products lies in `inTypeII C`!
  have hsome : inTypeII C (p * q) ∨ inTypeII C (p * r) ∨ inTypeII C (p * s) ∨
      inTypeII C (q * r) ∨ inTypeII C (q * s) ∨ inTypeII C (r * s) ∨
      inTypeII C (p * q * r) ∨ inTypeII C (p * q * s) ∨ inTypeII C (p * r * s) ∨
      inTypeII C (q * r * s) ∨ inTypeII C (p * q * r * s) := by
    by_contra hnone; push Not at hnone
    exact hnot4 hnone
  rcases hsome with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box2 hp_b.2.2.2 hp_b.2.2.1 hq_b.2.2.2 hq_b.2.2.1 h (fun hb => hnot_boxes (Or.inl hb))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box2 hp_b.2.2.2 hp_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 h (fun hb => hnot_boxes (Or.inr (Or.inl hb))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box2 hp_b.2.2.2 hp_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inl hb))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box2 hq_b.2.2.2 hq_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 h (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box2 hq_b.2.2.2 hq_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box2 hr_b.2.2.2 hr_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box3 hp_b.2.2.2 hp_b.2.2.1 hq_b.2.2.2 hq_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 h
        (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box3 hp_b.2.2.2 hp_b.2.2.1 hq_b.2.2.2 hq_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h
        (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box3 hp_b.2.2.2 hp_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h
        (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (strip_of_fail_box3 hq_b.2.2.2 hq_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h
        (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (strip_of_fail_box4 hp_b.2.2.2 hp_b.2.2.1 hq_b.2.2.2 hq_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 hs_b.2.2.2 hs_b.2.2.1 h
        (fun hb => hnot_boxes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))))))))))))))))))))))))

end Term4SumBadCases

section Term4SumSlots

/-- 4-tuple Slot A: same-bucket pair diagonal (`π₁ t, π₂ t ∈ primeBucket (10^k) M j`, `π₁ t * π₂ t ≤ D_max`,
other two primes collapsed via `collapse_2primes_sift_le`, `≤ 400 * B_pair`). -/
lemma term4sum_diag_slot_le {a₀ k M D_max z : ℕ} {B_pair : ℝ}
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) z,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)|)
    (hB_pair : ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j),
      ∑ x ∈ primeBucket (10 ^ k) M j, ∑ y ∈ primeBucket (10 ^ k) M j,
        (if x * y ≤ D_max then ∑ m ∈ siftSet (10 ^ k) (x * y) z, |decimalHarmanWeight a₀ k (x * y * m)| else 0) ≤ B_pair)
    (π₁ π₂ π₃ π₄ : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t * π₄ t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ∧
      π₁ t ∈ primeIco z (10 ^ k) ∧ π₂ t ∈ primeIco z (10 ^ k) ∧
      π₃ t ∈ primeIco z (10 ^ k) ∧ π₄ t ∈ primeIco z (10 ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t, π₄ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => ∃ j ∈ Finset.range M,
        z ≤ bucketEdge (10 ^ k) M j ∧ π₁ t ∈ primeBucket (10 ^ k) M j ∧ π₂ t ∈ primeBucket (10 ^ k) M j ∧
        π₁ t * π₂ t ≤ D_max), termVal t ≤ 400 * B_pair := by
  classical
  set P := primeIco z (10 ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => ∃ j ∈ Finset.range M,
    z ≤ bucketEdge (10 ^ k) M j ∧ π₁ t ∈ primeBucket (10 ^ k) M j ∧ π₂ t ∈ primeBucket (10 ^ k) M j ∧
    π₁ t * π₂ t ≤ D_max)
  set S_rhs := ((Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j)).sigma (fun j =>
    (primeBucket (10 ^ k) M j).sigma (fun a =>
      ((primeBucket (10 ^ k) M j).filter (fun b => a * b ≤ D_max)).sigma (fun b => P.sigma (fun _c => P))))
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j),
        ∑ a ∈ primeBucket (10 ^ k) M j, ∑ b ∈ primeBucket (10 ^ k) M j,
          (if a * b ≤ D_max then ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
            |decimalHarmanWeight a₀ k (a * b * c * d * m)| else 0) := by
    have hrhs : ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j),
          ∑ a ∈ primeBucket (10 ^ k) M j, ∑ b ∈ primeBucket (10 ^ k) M j,
            (if a * b ≤ D_max then ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
              |decimalHarmanWeight a₀ k (a * b * c * d * m)| else 0) =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2) z,
          |decimalHarmanWeight a₀ k (y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2 * m)| := by
      dsimp only [S_rhs]
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_sigma, Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [Finset.sum_sigma]
      · rfl
    rw [hrhs]
    let ψ : ℕ × ℕ × ℕ × ℕ → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun t =>
      ⟨if h : ∃ j ∈ Finset.range M, z ≤ bucketEdge (10 ^ k) M j ∧ π₁ t ∈ primeBucket (10 ^ k) M j ∧
          π₂ t ∈ primeBucket (10 ^ k) M j ∧ π₁ t * π₂ t ≤ D_max then Classical.choose h else 0,
        π₁ t, π₂ t, π₃ t, π₄ t⟩
    have hψ_mem : ∀ t ∈ F, ψ t ∈ S_rhs := by
      intro t ht; have ht' := Finset.mem_filter.mp ht; have hπt := hπ t ht'.1
      have hspec := Classical.choose_spec ht'.2
      dsimp only [ψ]; simp only [ht'.2, ↓reduceDIte]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1⟩,
        Finset.mem_sigma.mpr ⟨hspec.2.2.1,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hspec.2.2.2.1, hspec.2.2.2.2⟩,
            Finset.mem_sigma.mpr ⟨hπt.2.2.2.1, hπt.2.2.2.2⟩⟩⟩⟩
    have hψ_inj : Set.InjOn ψ (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq; dsimp only [ψ] at heq
      have h1 := eq_of_heq (Sigma.mk.inj heq).2; have e1 : π₁ t₁ = π₁ t₂ := congrArg Sigma.fst h1
      have h2 := eq_of_heq (Sigma.mk.inj h1).2; have e2 : π₂ t₁ = π₂ t₂ := congrArg Sigma.fst h2
      have h3 := eq_of_heq (Sigma.mk.inj h2).2; have e3 : π₃ t₁ = π₃ t₂ := congrArg Sigma.fst h3
      have e4 : π₄ t₁ = π₄ t₂ := eq_of_heq (Sigma.mk.inj h3).2
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3, e4])
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (10 ^ k) (π₁ t * π₂ t * π₃ t * π₄ t) z,
            |decimalHarmanWeight a₀ k (π₁ t * π₂ t * π₃ t * π₄ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hb := (Finset.mem_filter.mp ht).1; rw [(hπ t hb).1]; exact htv t hb
      _ = ∑ y ∈ F.image ψ, ∑ m ∈ siftSet (10 ^ k) (y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2) z,
            |decimalHarmanWeight a₀ k (y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hψ_inj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2) z,
            |decimalHarmanWeight a₀ k (y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hψ_mem)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j),
        ∑ a ∈ primeBucket (10 ^ k) M j, ∑ b ∈ primeBucket (10 ^ k) M j,
          (if a * b ≤ D_max then ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
            |decimalHarmanWeight a₀ k (a * b * c * d * m)| else 0) ≤
      400 * ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (10 ^ k) M j),
        ∑ a ∈ primeBucket (10 ^ k) M j, ∑ b ∈ primeBucket (10 ^ k) M j,
          (if a * b ≤ D_max then ∑ m ∈ siftSet (10 ^ k) (a * b) z,
            |decimalHarmanWeight a₀ k (a * b * m)| else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
    split_ifs
    · exact collapse_2primes_sift_le (Nat.mul_pos (mem_primeBucket.mp ha).2.2.one_le (mem_primeBucket.mp hb).2.2.one_le)
        hz20 P P hP_spec hP_spec (decimalHarmanWeight a₀ k)
    · norm_num
  exact h2.trans (mul_le_mul_of_nonneg_left hB_pair (by norm_num))

/-- 4-tuple Slot B: 1-prime strip (`π₁ t ∈ [lo, hi]`, `π₁ t ≤ D_max`, collapse 3 primes, `≤ 8000 * B_strip`). -/
lemma term4sum_str1_slot_le {a₀ k D_max z : ℕ} {B_strip lo hi : ℝ}
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) z,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)|)
    (hstrip : ∑ a ∈ (primeIco z (10 ^ k)).filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
      ∑ m ∈ siftSet (10 ^ k) a z, |decimalHarmanWeight a₀ k (a * m)| ≤ B_strip)
    (π₁ π₂ π₃ π₄ : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t * π₄ t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ∧
      π₁ t ∈ primeIco z (10 ^ k) ∧ π₂ t ∈ primeIco z (10 ^ k) ∧
      π₃ t ∈ primeIco z (10 ^ k) ∧ π₄ t ∈ primeIco z (10 ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t, π₄ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => π₁ t ≤ D_max ∧ lo ≤ (π₁ t : ℝ) ∧ (π₁ t : ℝ) ≤ hi),
      termVal t ≤ 8000 * B_strip := by
  classical
  set P := primeIco z (10 ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => π₁ t ≤ D_max ∧ lo ≤ (π₁ t : ℝ) ∧ (π₁ t : ℝ) ≤ hi)
  set S_rhs := ((P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi) ×ˢ P) ×ˢ P) ×ˢ P
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
          |decimalHarmanWeight a₀ k (a * b * c * d * m)| := by
    have hrhs : ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
          ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
            |decimalHarmanWeight a₀ k (a * b * c * d * m)| =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
          |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
      dsimp only [S_rhs]; rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hrhs]
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (((π₁ t, π₂ t), π₃ t), π₄ t)) (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      rcases Prod.mk.inj heq with ⟨h123, e4⟩; rcases Prod.mk.inj h123 with ⟨h12, e3⟩; rcases Prod.mk.inj h12 with ⟨e1, e2⟩
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3, e4])
    have hsub : F.image (fun t => (((π₁ t, π₂ t), π₃ t), π₄ t)) ⊆ S_rhs := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht; have hπt := hπ t ht'.1
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hπt.2.1, ht'.2⟩, hπt.2.2.1⟩, hπt.2.2.2.1⟩, hπt.2.2.2.2⟩
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (10 ^ k) (π₁ t * π₂ t * π₃ t * π₄ t) z,
            |decimalHarmanWeight a₀ k (π₁ t * π₂ t * π₃ t * π₄ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hb := (Finset.mem_filter.mp ht).1; rw [(hπ t hb).1]; exact htv t hb
      _ = ∑ y ∈ F.image (fun t => (((π₁ t, π₂ t), π₃ t), π₄ t)),
            ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
              |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
            |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
          |decimalHarmanWeight a₀ k (a * b * c * d * m)| ≤
      8000 * ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ m ∈ siftSet (10 ^ k) a z, |decimalHarmanWeight a₀ k (a * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha =>
      collapse_3primes_sift_le (hP_spec a (Finset.mem_filter.mp ha).1).1.one_le hz20 P P P hP_spec hP_spec hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

/-- 4-tuple Slot C: 2-prime strip (`π₁ t * π₂ t ≤ D_max`, `lo (π₁ t) ≤ π₂ t ≤ hi (π₁ t)`,
collapse 2 primes, `≤ 400 * B_strip`). -/
lemma term4sum_str2_slot_le {a₀ k D_max z : ℕ} {B_strip : ℝ} (lo hi : ℕ → ℝ)
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) z,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)|)
    (hstrip : ∑ a ∈ primeIco z (10 ^ k),
      ∑ b ∈ (primeIco z (10 ^ k)).filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ m ∈ siftSet (10 ^ k) (a * b) z, |decimalHarmanWeight a₀ k (a * b * m)| ≤ B_strip)
    (π₁ π₂ π₃ π₄ : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t * π₄ t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ∧
      π₁ t ∈ primeIco z (10 ^ k) ∧ π₂ t ∈ primeIco z (10 ^ k) ∧
      π₃ t ∈ primeIco z (10 ^ k) ∧ π₄ t ∈ primeIco z (10 ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t, π₄ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => π₁ t * π₂ t ≤ D_max ∧ lo (π₁ t) ≤ (π₂ t : ℝ) ∧ (π₂ t : ℝ) ≤ hi (π₁ t)),
      termVal t ≤ 400 * B_strip := by
  classical
  set P := primeIco z (10 ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => π₁ t * π₂ t ≤ D_max ∧ lo (π₁ t) ≤ (π₂ t : ℝ) ∧ (π₂ t : ℝ) ≤ hi (π₁ t))
  set S_rhs := ((P.sigma (fun a => P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a))) ×ˢ P) ×ˢ P
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
          |decimalHarmanWeight a₀ k (a * b * c * d * m)| := by
    have hrhs : ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
          ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
            |decimalHarmanWeight a₀ k (a * b * c * d * m)| =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
          |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
      dsimp only [S_rhs]; rw [Finset.sum_product, Finset.sum_product, Finset.sum_sigma]
    rw [hrhs]
    let ψ : ℕ × ℕ × ℕ × ℕ → ((Σ _ : ℕ, ℕ) × ℕ) × ℕ := fun t => ((⟨π₁ t, π₂ t⟩, π₃ t), π₄ t)
    have hinj : Set.InjOn ψ (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      rcases Prod.mk.inj heq with ⟨h123, e4⟩; rcases Prod.mk.inj h123 with ⟨h12, e3⟩
      have e1 : π₁ t₁ = π₁ t₂ := congrArg Sigma.fst h12
      have e2 : π₂ t₁ = π₂ t₂ := eq_of_heq (Sigma.mk.inj h12).2
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3, e4])
    have hsub : F.image ψ ⊆ S_rhs := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht; have hπt := hπ t ht'.1
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
        ⟨hπt.2.1, Finset.mem_filter.mpr ⟨hπt.2.2.1, ht'.2⟩⟩, hπt.2.2.2.1⟩, hπt.2.2.2.2⟩
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (10 ^ k) (π₁ t * π₂ t * π₃ t * π₄ t) z,
            |decimalHarmanWeight a₀ k (π₁ t * π₂ t * π₃ t * π₄ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hb := (Finset.mem_filter.mp ht).1; rw [(hπ t hb).1]; exact htv t hb
      _ = ∑ y ∈ F.image ψ, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
            |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
            |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ c ∈ P, ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z,
          |decimalHarmanWeight a₀ k (a * b * c * d * m)| ≤
      400 * ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ m ∈ siftSet (10 ^ k) (a * b) z, |decimalHarmanWeight a₀ k (a * b * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb =>
      collapse_2primes_sift_le (Nat.mul_pos (hP_spec a ha).1.one_le (hP_spec b (Finset.mem_filter.mp hb).1).1.one_le)
        hz20 P P hP_spec hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

/-- 4-tuple Slot D: 3-prime strip (`π₁ t * π₂ t * π₃ t ≤ D_max`, `lo (π₁ t, π₂ t) ≤ π₃ t ≤ hi (π₁ t, π₂ t)`,
collapse 1 prime, `≤ 20 * B_strip`). -/
lemma term4sum_str3_slot_le {a₀ k D_max z : ℕ} {B_strip : ℝ} (lo hi : ℕ × ℕ → ℝ)
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) z,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)|)
    (hstrip : ∑ a ∈ primeIco z (10 ^ k), ∑ b ∈ primeIco z (10 ^ k),
      ∑ c ∈ (primeIco z (10 ^ k)).filter (fun c => a * b * c ≤ D_max ∧ lo (a, b) ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi (a, b)),
        ∑ m ∈ siftSet (10 ^ k) (a * b * c) z, |decimalHarmanWeight a₀ k (a * b * c * m)| ≤ B_strip)
    (π₁ π₂ π₃ π₄ : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t * π₄ t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ∧
      π₁ t ∈ primeIco z (10 ^ k) ∧ π₂ t ∈ primeIco z (10 ^ k) ∧
      π₃ t ∈ primeIco z (10 ^ k) ∧ π₄ t ∈ primeIco z (10 ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t, π₄ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => π₁ t * π₂ t * π₃ t ≤ D_max ∧ lo (π₁ t, π₂ t) ≤ (π₃ t : ℝ) ∧
        (π₃ t : ℝ) ≤ hi (π₁ t, π₂ t)),
      termVal t ≤ 20 * B_strip := by
  classical
  set P := primeIco z (10 ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => π₁ t * π₂ t * π₃ t ≤ D_max ∧ lo (π₁ t, π₂ t) ≤ (π₃ t : ℝ) ∧ (π₃ t : ℝ) ≤ hi (π₁ t, π₂ t))
  set S_rhs := ((P ×ˢ P).sigma (fun ab => P.filter (fun c => ab.1 * ab.2 * c ≤ D_max ∧ lo ab ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi ab))) ×ˢ P
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P.filter (fun c => a * b * c ≤ D_max ∧ lo (a, b) ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi (a, b)),
        ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z, |decimalHarmanWeight a₀ k (a * b * c * d * m)| := by
    have hrhs : ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P.filter (fun c => a * b * c ≤ D_max ∧ lo (a, b) ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi (a, b)),
          ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z, |decimalHarmanWeight a₀ k (a * b * c * d * m)| =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
          |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
      dsimp only [S_rhs]; rw [Finset.sum_product, Finset.sum_sigma, Finset.sum_product]
    rw [hrhs]
    let ψ : ℕ × ℕ × ℕ × ℕ → (Σ _ : ℕ × ℕ, ℕ) × ℕ := fun t => (⟨(π₁ t, π₂ t), π₃ t⟩, π₄ t)
    have hinj : Set.InjOn ψ (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      rcases Prod.mk.inj heq with ⟨h123, e4⟩
      have h12 : (π₁ t₁, π₂ t₁) = (π₁ t₂, π₂ t₂) := congrArg Sigma.fst h123
      rcases Prod.mk.inj h12 with ⟨e1, e2⟩
      have e3 : π₃ t₁ = π₃ t₂ := eq_of_heq (Sigma.mk.inj h123).2
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3, e4])
    have hsub : F.image ψ ⊆ S_rhs := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht; have hπt := hπ t ht'.1
      exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨hπt.2.1, hπt.2.2.1⟩, Finset.mem_filter.mpr ⟨hπt.2.2.2.1, ht'.2⟩⟩, hπt.2.2.2.2⟩
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (10 ^ k) (π₁ t * π₂ t * π₃ t * π₄ t) z,
            |decimalHarmanWeight a₀ k (π₁ t * π₂ t * π₃ t * π₄ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hb := (Finset.mem_filter.mp ht).1; rw [(hπ t hb).1]; exact htv t hb
      _ = ∑ y ∈ F.image ψ, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
            |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
            |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P.filter (fun c => a * b * c ≤ D_max ∧ lo (a, b) ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi (a, b)),
        ∑ d ∈ P, ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z, |decimalHarmanWeight a₀ k (a * b * c * d * m)| ≤
      20 * ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P.filter (fun c => a * b * c ≤ D_max ∧ lo (a, b) ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi (a, b)),
        ∑ m ∈ siftSet (10 ^ k) (a * b * c) z, |decimalHarmanWeight a₀ k (a * b * c * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c hc =>
      collapse_1prime_sift_le (Nat.mul_pos (Nat.mul_pos (hP_spec a ha).1.one_le (hP_spec b hb).1.one_le)
        (hP_spec c (Finset.mem_filter.mp hc).1).1.one_le) hz20 P hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

/-- 4-tuple Slot E: 4-prime strip (`p * q * r * s ≤ D_max`, `lo ((p, q), r) ≤ s ≤ hi ((p, q), r)`, `≤ B_strip`). -/
lemma term4sum_str4_slot_le {a₀ k D_max z : ℕ} {B_strip : ℝ} (lo hi : (ℕ × ℕ) × ℕ → ℝ)
    (T_bad : Finset (ℕ × ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) z,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)|)
    (hT_P : ∀ t ∈ T_bad, t.1 ∈ primeIco z (10 ^ k) ∧ t.2.1 ∈ primeIco z (10 ^ k) ∧
      t.2.2.1 ∈ primeIco z (10 ^ k) ∧ t.2.2.2 ∈ primeIco z (10 ^ k))
    (hstrip : ∑ a ∈ primeIco z (10 ^ k), ∑ b ∈ primeIco z (10 ^ k), ∑ c ∈ primeIco z (10 ^ k),
      ∑ d ∈ (primeIco z (10 ^ k)).filter (fun d => a * b * c * d ≤ D_max ∧ lo ((a, b), c) ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi ((a, b), c)),
        ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z, |decimalHarmanWeight a₀ k (a * b * c * d * m)| ≤ B_strip) :
    ∑ t ∈ T_bad.filter (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ≤ D_max ∧
        lo ((t.1, t.2.1), t.2.2.1) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ hi ((t.1, t.2.1), t.2.2.1)),
      termVal t ≤ B_strip := by
  classical
  set P := primeIco z (10 ^ k)
  set F := T_bad.filter (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ≤ D_max ∧
    lo ((t.1, t.2.1), t.2.2.1) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ hi ((t.1, t.2.1), t.2.2.1))
  set S_rhs := ((P ×ˢ P) ×ˢ P).sigma (fun abc =>
    P.filter (fun d => abc.1.1 * abc.1.2 * abc.2 * d ≤ D_max ∧ lo abc ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi abc))
  have hrhs : ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P,
        ∑ d ∈ P.filter (fun d => a * b * c * d ≤ D_max ∧ lo ((a, b), c) ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi ((a, b), c)),
          ∑ m ∈ siftSet (10 ^ k) (a * b * c * d) z, |decimalHarmanWeight a₀ k (a * b * c * d * m)| =
      ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
        |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
    dsimp only [S_rhs]; rw [Finset.sum_sigma, Finset.sum_product, Finset.sum_product]
  refine le_trans ?_ (hrhs ▸ hstrip)
  let ψ : ℕ × ℕ × ℕ × ℕ → (Σ _ : (ℕ × ℕ) × ℕ, ℕ) := fun t => ⟨((t.1, t.2.1), t.2.2.1), t.2.2.2⟩
  have hinj : Set.InjOn ψ (F : Set _) := by
    intro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    dsimp only [ψ] at heq
    have h1 := congrArg Sigma.fst heq; rcases Prod.mk.inj h1 with ⟨h12, rfl⟩; rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
    have h2 : d₁ = d₂ := eq_of_heq (Sigma.mk.inj heq).2; subst h2; rfl
  have hsub : F.image ψ ⊆ S_rhs := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht; have hPt := hT_P t ht'.1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hPt.1, hPt.2.1⟩, hPt.2.2.1⟩,
      Finset.mem_filter.mpr ⟨hPt.2.2.2, ht'.2⟩⟩
  calc ∑ t ∈ F, termVal t
      ≤ ∑ t ∈ F, ∑ m ∈ siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) z,
          |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)| :=
        Finset.sum_le_sum fun t ht => htv t (Finset.mem_filter.mp ht).1
    _ = ∑ y ∈ F.image ψ, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
          |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (10 ^ k) (y.1.1.1 * y.1.1.2 * y.1.2 * y.2) z,
          |decimalHarmanWeight a₀ k (y.1.1.1 * y.1.1.2 * y.1.2 * y.2 * m)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- 4-tuple Slot F: near-`X` strip (`X ≤ p * q * r * s^2 * X^{5*δ}`) via `prime_of_near_X_sift`
and `collapse_3primes_sift_le` (`≤ 8000 * B_strip`). -/
lemma term4sum_nearX_le {a₀ k D_max z : ℕ} {B_strip δ : ℝ}
    (hXgt1 : (1 : ℝ) < ((10 ^ k : ℕ) : ℝ))
    (hz20 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (h5δ_le : 5 * δ ≤ (1 : ℝ) / 40) (h5δ_le2 : 5 * δ ≤ (1 : ℝ) / 100)
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (T_bad : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_bad : ∀ t ∈ T_bad, t.1 ∈ primeIco z (10 ^ k) ∧ t.2.1 ∈ primeIco z (10 ^ k) ∧
      t.2.2.1 ∈ primeIco z (10 ^ k) ∧ t.2.2.2 ∈ primeIco z (10 ^ k) ∧
      t.2.2.2 < t.2.2.1 ∧ t.2.2.1 < t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < 10 ^ k)
    (hstrip : ∑ s ∈ primeIco z (10 ^ k),
      ∑ p' ∈ (primeIco z (10 ^ k)).filter (fun p' => s * p' ≤ D_max ∧ (s : ℝ) ≤ (p' : ℝ) ∧
        (p' : ℝ) ≤ (s : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ (5 * δ)),
        ∑ m ∈ siftSet (10 ^ k) (s * p') z, |decimalHarmanWeight a₀ k (s * p' * m)| ≤ B_strip) :
    ∑ t ∈ T_bad.filter (fun t => ((10 ^ k : ℕ) : ℝ) ≤ ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ) * (t.2.2.2 : ℝ) *
        ((10 ^ k : ℕ) : ℝ) ^ (5 * δ)),
      ∑ n ∈ (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤ 8000 * B_strip := by
  classical
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set P := primeIco z (10 ^ k)
  have hXpos : 0 < X := by dsimp [X]; linarith
  have hX1 : 1 ≤ X := hXgt1.le
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => X ≤ ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ) * (t.2.2.2 : ℝ) * X ^ (5 * δ))
  set LHS_s := F.sigma (fun t => (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1)
  set RHS_s := P.sigma (fun s => (P.filter (fun p' => s * p' ≤ D_max ∧ (s : ℝ) ≤ (p' : ℝ) ∧
    (p' : ℝ) ≤ (s : ℝ) * X ^ (5 * δ))).sigma (fun p' =>
      P.sigma (fun p => P.sigma (fun q => P.sigma (fun r => siftSet (10 ^ k) (s * p' * p * q * r) z)))))
  have h1 : ∑ t ∈ F, ∑ n ∈ (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
        |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤
      ∑ s ∈ P, ∑ p' ∈ P.filter (fun p' => s * p' ≤ D_max ∧ (s : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (s : ℝ) * X ^ (5 * δ)),
        ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ m ∈ siftSet (10 ^ k) (s * p' * p * q * r) z,
          |decimalHarmanWeight a₀ k (s * p' * p * q * r * m)| := by
    have hrhs : ∑ s ∈ P, ∑ p' ∈ P.filter (fun p' => s * p' ≤ D_max ∧ (s : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (s : ℝ) * X ^ (5 * δ)),
          ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ m ∈ siftSet (10 ^ k) (s * p' * p * q * r) z,
            |decimalHarmanWeight a₀ k (s * p' * p * q * r * m)| =
        ∑ y ∈ RHS_s, |decimalHarmanWeight a₀ k (y.1 * y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2.1 * y.2.2.2.2.2)| := by
      dsimp only [RHS_s]
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_sigma]
    have hlhs : ∑ t ∈ F, ∑ n ∈ (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
          |decimalHarmanWeight a₀ k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| =
        ∑ y ∈ LHS_s, |decimalHarmanWeight a₀ k (y.1.1 * y.1.2.1 * y.1.2.2.1 * y.1.2.2.2 * y.2)| :=
      (Finset.sum_sigma F (fun t => (siftSet (10 ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1)
        (fun y => |decimalHarmanWeight a₀ k (y.1.1 * y.1.2.1 * y.1.2.2.1 * y.1.2.2.2 * y.2)|)).symm
    rw [hrhs, hlhs]
    let φ : (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
      fun y => ⟨y.1.2.2.2, y.2, y.1.1, y.1.2.1, y.1.2.2.1, 1⟩
    have hφ_mem : ∀ y ∈ LHS_s, φ y ∈ RHS_s := by
      intro ⟨⟨p, q, r, s⟩, n⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨ht, hn⟩
      have ht' := Finset.mem_filter.mp ht
      have hPt := hT_bad (p, q, r, s) ht'.1
      have hs20 : X ^ ((1 : ℝ) / 20) ≤ (s : ℝ) := hz20.trans (Nat.cast_le.mpr (hP_spec s hPt.2.2.2.1).2)
      have hpr := prime_of_near_X_sift hXgt1 hs20 h5δ_le ht'.2 hn
      have hn_s := mem_siftSet.mp (Finset.mem_erase.mp hn).2
      have hn_P : n ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨(hP_spec s hPt.2.2.2.1).2.trans (by exact_mod_cast hpr.2.1), hn_s.2.1⟩, hpr.1⟩
      have hsn_le : s * n ≤ D_max := by
        have hs5 : s ^ 5 ≤ 10 ^ k := by
          have hsr := hPt.2.2.2.2.1; have hrq := hPt.2.2.2.2.2.1; have hqp := hPt.2.2.2.2.2.2.1
          have hprod := hPt.2.2.2.2.2.2.2
          dsimp only at hsr hrq hqp hprod
          have h1' : s * s * s * s * s ≤ p * q * r * s * s :=
            Nat.mul_le_mul_right s (Nat.mul_le_mul_right s (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)))
          have hpow : s ^ 5 = s * s * s * s * s := by ring
          omega
        have hs_le5 : (s : ℝ) ≤ X ^ ((1 : ℝ) / 5) := by
          have hpow5 : (s : ℝ) ^ (5 : ℕ) ≤ (X ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 5)), ← Real.rpow_mul hXpos.le]; norm_num; dsimp [X]; exact_mod_cast hs5
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow5
        refine hle_Dmax ?_
        rw [Nat.cast_mul]
        calc (s : ℝ) * (n : ℝ) ≤ (s : ℝ) * ((s : ℝ) * X ^ (5 * δ)) := mul_le_mul_of_nonneg_left hpr.2.2 (Nat.cast_nonneg _)
          _ ≤ X ^ ((1 : ℝ) / 5) * (X ^ ((1 : ℝ) / 5) * X ^ ((1 : ℝ) / 100)) :=
              mul_le_mul hs_le5 (mul_le_mul hs_le5 (Real.rpow_le_rpow_of_exponent_le hX1 h5δ_le2) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = X ^ ((41 : ℝ) / 100) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          _ ≤ X ^ ((644 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have h1mem : 1 ∈ siftSet (10 ^ k) (s * n * p * q * r) z := by
        have hmul : s * n * p * q * r * 1 = p * q * r * s * n := by ring
        have h1X : 1 < 10 ^ k := by dsimp [X] at hXgt1; exact_mod_cast hXgt1
        exact mem_siftSet.mpr ⟨le_refl 1, h1X, hmul ▸ hn_s.2.2.1, isRough_one _⟩
      exact Finset.mem_sigma.mpr ⟨hPt.2.2.2.1, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hn_P, hsn_le, hpr.2.1, hpr.2.2⟩,
        Finset.mem_sigma.mpr ⟨hPt.1, Finset.mem_sigma.mpr ⟨hPt.2.1, Finset.mem_sigma.mpr ⟨hPt.2.2.1, h1mem⟩⟩⟩⟩⟩
    have hφ_inj : Set.InjOn φ (LHS_s : Set _) := by
      intro ⟨⟨p₁, q₁, r₁, s₁⟩, n₁⟩ _ ⟨⟨p₂, q₂, r₂, s₂⟩, n₂⟩ _ heq
      dsimp only [φ] at heq
      have es : s₁ = s₂ := congrArg Sigma.fst heq
      have h1 := eq_of_heq (Sigma.mk.inj heq).2; have en : n₁ = n₂ := congrArg Sigma.fst h1
      have h2 := eq_of_heq (Sigma.mk.inj h1).2; have ep : p₁ = p₂ := congrArg Sigma.fst h2
      have h3 := eq_of_heq (Sigma.mk.inj h2).2; have eq_q : q₁ = q₂ := congrArg Sigma.fst h3
      have h4 := eq_of_heq (Sigma.mk.inj h3).2; have er : r₁ = r₂ := congrArg Sigma.fst h4
      subst es; subst en; subst ep; subst eq_q; subst er; rfl
    calc ∑ y ∈ LHS_s, |decimalHarmanWeight a₀ k (y.1.1 * y.1.2.1 * y.1.2.2.1 * y.1.2.2.2 * y.2)|
        = ∑ z' ∈ LHS_s.image φ, |decimalHarmanWeight a₀ k (z'.1 * z'.2.1 * z'.2.2.1 * z'.2.2.2.1 * z'.2.2.2.2.1 * z'.2.2.2.2.2)| := by
          rw [Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
          refine Finset.sum_congr rfl fun ⟨⟨p, q, r, s⟩, n⟩ _ => by dsimp only [φ]; congr 2; ring
      _ ≤ ∑ z' ∈ RHS_s, |decimalHarmanWeight a₀ k (z'.1 * z'.2.1 * z'.2.2.1 * z'.2.2.2.1 * z'.2.2.2.2.1 * z'.2.2.2.2.2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) fun _ _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ s ∈ P, ∑ p' ∈ P.filter (fun p' => s * p' ≤ D_max ∧ (s : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (s : ℝ) * X ^ (5 * δ)),
        ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ m ∈ siftSet (10 ^ k) (s * p' * p * q * r) z,
          |decimalHarmanWeight a₀ k (s * p' * p * q * r * m)| ≤
      8000 * ∑ s ∈ P, ∑ p' ∈ P.filter (fun p' => s * p' ≤ D_max ∧ (s : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (s : ℝ) * X ^ (5 * δ)),
        ∑ m ∈ siftSet (10 ^ k) (s * p') z, |decimalHarmanWeight a₀ k (s * p' * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p' hp' =>
      collapse_3primes_sift_le (Nat.mul_pos (hP_spec s hs).1.one_le (hP_spec p' (Finset.mem_filter.mp hp').1).1.one_le)
        hz20 P P P hP_spec hP_spec hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

end Term4SumSlots

end Maynard2019PrimesMissingDecimalDigit
