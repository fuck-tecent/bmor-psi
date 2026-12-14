import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Three
import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.FourBoundary

namespace LargeBaseDigits.Sieving

open scoped BigOperators
open Finset Filter Maynard2019PrimesMissingDecimalDigit

section Term4SumBadAssemble

lemma term4sum_B_small (cfg : Profile) {k M : ℕ} {ε : ℝ} (hε : 0 < ε) (hM1 : 1 ≤ M) (hk1 : 1 ≤ k)
    (hM_eps : (10 : ℝ) ^ 26 / ε ≤ (M : ℝ)) (hk_big : (10 : ℝ) ^ 26 * (M : ℝ) / ε ≤ (k : ℝ)) :
    (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) *
        (cfg.mass k / (k : ℝ)) ≤ (ε / 1000000) * (cfg.mass k / (k : ℝ)) ∧
    128 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) *
        (6000 * (10 * ((2 : ℝ) / (M : ℝ)) + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        240 * cfg.mass k / (k : ℝ) ^ 3 ≤ (ε / 10000000) * (cfg.mass k / (k : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hM' : (10 : ℝ) ^ 26 ≤ ε * (M : ℝ) := by have h := (div_le_iff₀ hε).mp hM_eps; linarith
  have hkb : (10 : ℝ) ^ 26 * (M : ℝ) ≤ ε * (k : ℝ) := by have h := (div_le_iff₀ hε).mp hk_big; linarith
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hkpos.le hk1R
  have hεkk : ε * (k : ℝ) ≤ ε * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hkk hε.le
  have h10k : (10 : ℝ) ^ 26 ≤ ε * (k : ℝ) := (le_mul_of_one_le_right (by norm_num) hM1R).trans hkb
  have h10k2 : (10 : ℝ) ^ 26 ≤ ε * (k : ℝ) ^ 2 := h10k.trans hεkk
  have h10Mk2 : (10 : ℝ) ^ 26 * (M : ℝ) ≤ ε * (k : ℝ) ^ 2 := hkb.trans hεkk
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (cfg.pos k).le (Nat.cast_nonneg k))
    have h1 : 4 * (10 : ℝ) ^ 18 / (M : ℝ) ≤ ε / 3000000 := by rw [div_le_iff₀ hMpos]; nlinarith
    have h2 : 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 ≤ ε / 3000000 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 4 / (k : ℝ) ^ 2 ≤ ε / 3000000 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have hrew : 128 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) *
          (6000 * (10 * ((2 : ℝ) / (M : ℝ)) + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
          240 * cfg.mass k / (k : ℝ) ^ 3 =
        (16128 * (10 : ℝ) ^ 12 / (M : ℝ) + 768 * (10 : ℝ) ^ 12 / (k : ℝ) + 240 / (k : ℝ) ^ 2) *
          (cfg.mass k / (k : ℝ)) := by field_simp [hkpos.ne', hMpos.ne']; ring
    rw [hrew]; refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (cfg.pos k).le (Nat.cast_nonneg k))
    have h1 : 16128 * (10 : ℝ) ^ 12 / (M : ℝ) ≤ ε / 30000000 := by rw [div_le_iff₀ hMpos]; nlinarith
    have h2 : 768 * (10 : ℝ) ^ 12 / (k : ℝ) ≤ ε / 30000000 := by rw [div_le_iff₀ hkpos]; nlinarith
    have h3 : 240 / (k : ℝ) ^ 2 ≤ ε / 30000000 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

lemma le_sum18_of_any {x a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅) (h6 : 0 ≤ a₆)
    (h7 : 0 ≤ a₇) (h8 : 0 ≤ a₈) (h9 : 0 ≤ a₉) (h10 : 0 ≤ a₁₀) (h11 : 0 ≤ a₁₁) (h12 : 0 ≤ a₁₂)
    (h13 : 0 ≤ a₁₃) (h14 : 0 ≤ a₁₄) (h15 : 0 ≤ a₁₅) (h16 : 0 ≤ a₁₆) (h17 : 0 ≤ a₁₇) (h18 : 0 ≤ a₁₈)
    (hor : x ≤ a₁ ∨ x ≤ a₂ ∨ x ≤ a₃ ∨ x ≤ a₄ ∨ x ≤ a₅ ∨ x ≤ a₆ ∨ x ≤ a₇ ∨ x ≤ a₈ ∨ x ≤ a₉ ∨
      x ≤ a₁₀ ∨ x ≤ a₁₁ ∨ x ≤ a₁₂ ∨ x ≤ a₁₃ ∨ x ≤ a₁₄ ∨ x ≤ a₁₅ ∨ x ≤ a₁₆ ∨ x ≤ a₁₇ ∨ x ≤ a₁₈) :
    x ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + a₁₄ + a₁₅ + a₁₆ + a₁₇ + a₁₈ := by
  rcases hor with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> linarith

lemma term4sum_bad_cover (cfg : Profile) {idx : Fin 3} {k M D_max : ℕ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz2_hi : (C.z₂ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((3601 : ℝ) / 10000))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_hi : (C.z₅ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((5751 : ℝ) / 10000))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (j : ((ℕ × ℕ) × ℕ) × ℕ) (hjp : j.1.1.1 < M) (hjq : j.1.1.2 < M) (hjr : j.1.2 < M)
    (hj_bad : ¬ isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)
    (t : ℕ × ℕ × ℕ × ℕ)
    (htm : (t.1, t.2.1) ∈ base4Set idx C ∧ t.2.2.1 ∈ primeIco C.z₁ t.2.1 ∧
      t.2.2.2 ∈ primeIco C.z₁ t.2.2.1 ∧ ¬ noTypeII4 C t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < C.X)
    (hPt : t.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.2.2 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2.2 < t.2.2.1 ∧ t.2.2.1 < t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 * t.2.1 < C.z₅ ∧ t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < cfg.radix ^ k)
    (hb1 : t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1.1)
    (hb2 : t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1.2)
    (hb3 : t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2)
    (hb4 : t.2.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2) :
    let X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    let Z1 : Finset ℕ := {C.z₁, C.z₂, C.z₃, C.z₄}
    let Z4 : Finset ℕ := {C.z₂, C.z₃, C.z₅, C.z₆}
    ((∃ j' ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j' ∧
        t.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.1 * t.2.1 ≤ D_max) ∨
     (∃ j' ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j' ∧
        t.2.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.1 * t.2.2.1 ≤ D_max) ∨
     (∃ j' ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j' ∧
        t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.2.2 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.2.1 * t.2.2.2 ≤ D_max)) ∨
    (∃ Z ∈ Z1, t.1 ≤ D_max ∧ (Z : ℝ) / X ^ δ ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (Z : ℝ) * X ^ δ) ∨
    (t.2.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    (t.2.2.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    (t.2.2.2 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    (t.2.1 * t.1 ≤ D_max ∧ (C.z₆ : ℝ) / (X ^ (3 * δ) * ((t.2.1 : ℝ) * (t.2.1 : ℝ))) ≤ (t.1 : ℝ) ∧
        (t.1 : ℝ) ≤ (C.z₆ : ℝ) / ((t.2.1 : ℝ) * (t.2.1 : ℝ))) ∨
    (X ≤ ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ) * (t.2.2.2 : ℝ) * X ^ (5 * δ)) ∨
    (∃ Z ∈ Z4, t.1 * t.2.1 ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (t.1 : ℝ)) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.1 * t.2.2.1 ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (t.1 : ℝ)) ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.1 * t.2.2.2 ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (t.1 : ℝ)) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.2.1 * t.2.2.1 ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (t.2.1 : ℝ)) ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.2.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.2.1 * t.2.2.2 ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (t.2.1 : ℝ)) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.2.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.2.2.1 * t.2.2.2 ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (t.2.2.1 : ℝ)) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.2.2.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.1 * t.2.1 * t.2.2.1 ≤ D_max ∧ (Z : ℝ) / (X ^ (3 * δ) * ((t.1 : ℝ) * (t.2.1 : ℝ))) ≤ (t.2.2.1 : ℝ) ∧
        (t.2.2.1 : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) / ((t.1 : ℝ) * (t.2.1 : ℝ))) ∨
    (∃ Z ∈ Z4, t.1 * t.2.1 * t.2.2.2 ≤ D_max ∧ (Z : ℝ) / (X ^ (3 * δ) * ((t.1 : ℝ) * (t.2.1 : ℝ))) ≤ (t.2.2.2 : ℝ) ∧
        (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) / ((t.1 : ℝ) * (t.2.1 : ℝ))) ∨
    (∃ Z ∈ Z4, t.1 * t.2.2.1 * t.2.2.2 ≤ D_max ∧ (Z : ℝ) / (X ^ (3 * δ) * ((t.1 : ℝ) * (t.2.2.1 : ℝ))) ≤ (t.2.2.2 : ℝ) ∧
        (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) / ((t.1 : ℝ) * (t.2.2.1 : ℝ))) ∨
    (∃ Z ∈ Z4, t.2.1 * t.2.2.1 * t.2.2.2 ≤ D_max ∧ (Z : ℝ) / (X ^ (3 * δ) * ((t.2.1 : ℝ) * (t.2.2.1 : ℝ))) ≤ (t.2.2.2 : ℝ) ∧
        (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) / ((t.2.1 : ℝ) * (t.2.2.1 : ℝ))) ∨
    (∃ Z ∈ Z4, t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ≤ D_max ∧
        (Z : ℝ) / (X ^ (4 * δ) * ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ))) ≤ (t.2.2.2 : ℝ) ∧
        (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (4 * δ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ))) := by
  intro X δ Z1 Z4
  set P := primeIco C.z₁ (cfg.radix ^ k)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hM1 : 1 ≤ M := by omega
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ (2 : ℝ) / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM10000)
  have hXδ1 : 1 ≤ X ^ δ := Real.one_le_rpow hX1 hδ_nn
  have hP_spec : ∀ p ∈ P, p.Prime ∧ C.z₁ ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  have hp_pos : (0 : ℝ) < (t.1 : ℝ) := by exact_mod_cast (hP_spec t.1 hPt.1).1.pos
  have hq_pos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast (hP_spec t.2.1 hPt.2.1).1.pos
  have hr_pos : (0 : ℝ) < (t.2.2.1 : ℝ) := by exact_mod_cast (hP_spec t.2.2.1 hPt.2.2.1).1.pos
  have hpq_D : t.1 * t.2.1 ≤ D_max := hle_Dmax ((Nat.cast_le.mpr hPt.2.2.2.2.2.2.2.1.le).trans
    (hz5_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))))
  have hqr_D : t.2.1 * t.2.2.1 ≤ D_max := le_trans (Nat.mul_le_mul hPt.2.2.2.2.2.2.1.le hPt.2.2.2.2.2.1.le) hpq_D
  have hrs_D : t.2.2.1 * t.2.2.2 ≤ D_max := le_trans (Nat.mul_le_mul hPt.2.2.2.2.2.1.le hPt.2.2.2.2.1.le) hqr_D
  have hp_D : t.1 ≤ D_max := le_trans (Nat.le_mul_of_pos_right _ (hP_spec t.2.1 hPt.2.1).1.pos) hpq_D
  have hq_D : t.2.1 ≤ D_max := le_trans (Nat.le_mul_of_pos_left _ (hP_spec t.1 hPt.1).1.pos) hpq_D
  have hr_D : t.2.2.1 ≤ D_max := le_trans hPt.2.2.2.2.2.1.le hq_D
  have hs_D : t.2.2.2 ≤ D_max := le_trans hPt.2.2.2.2.1.le hr_D
  have h_z1_or : ∀ (x jx : ℕ), x ∈ P → x ∈ primeBucket (cfg.radix ^ k) M jx →
      C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jx ∨ ((C.z₁ : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) := by
    intro x jx hx hbx
    by_cases hle : C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jx
    · exact Or.inl hle
    · right
      have hxb := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
        (hz1_lo.trans (Nat.cast_le.mpr (hP_spec x hx).2)) (mem_primeBucket.mp hbx).2.1) hgap hbx
      exact ⟨Nat.cast_le.mpr (hP_spec x hx).2, hxb.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))⟩
  have hZ_D : ∀ Z ∈ Z4, ∀ (n : ℕ) (c : ℝ), c ≤ 4 * δ → (n : ℝ) ≤ (Z : ℝ) * X ^ c → n ≤ D_max := by
    intro Z hZ n c hc hn
    have hZ_le : (Z : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) := by
      simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl | rfl
      · exact hz2_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      · exact hz3_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      · exact hz5_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      · exact hz6_hi
    refine hle_Dmax (hn.trans ?_)
    calc (Z : ℝ) * X ^ c ≤ X ^ ((63991 : ℝ) / 100000) * X ^ ((8 : ℝ) / 10000) :=
          mul_le_mul hZ_le (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity) (by positivity)
      _ = X ^ ((64071 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ X ^ ((644 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have h2Z_mk : ∀ {a b : ℕ}, (0 : ℝ) < (a : ℝ) →
      (∃ Z ∈ Z4, (Z : ℝ) / X ^ (2 * δ) ≤ ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) →
      ∃ Z ∈ Z4, a * b ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (a : ℝ)) ≤ (b : ℝ) ∧ (b : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (a : ℝ) := by
    rintro a b hap ⟨Z, hZ, hlo, hhi⟩
    exact ⟨Z, hZ, hZ_D Z hZ (a * b) (2 * δ) (by linarith) hhi,
      (div_le_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, div_le_iff₀ (by positivity)] at hlo; linarith),
      (le_div_iff₀ hap).mpr (by rw [Nat.cast_mul] at hhi; linarith)⟩
  have h3Z_mk : ∀ {a b c : ℕ}, (0 : ℝ) < (a : ℝ) → (0 : ℝ) < (b : ℝ) →
      (∃ Z ∈ Z4, (Z : ℝ) / X ^ (3 * δ) ≤ ((a * b * c : ℕ) : ℝ) ∧ ((a * b * c : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ)) →
      ∃ Z ∈ Z4, a * b * c ≤ D_max ∧ (Z : ℝ) / (X ^ (3 * δ) * ((a : ℝ) * (b : ℝ))) ≤ (c : ℝ) ∧
        (c : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) / ((a : ℝ) * (b : ℝ)) := by
    rintro a b c hap hbp ⟨Z, hZ, hlo, hhi⟩
    exact ⟨Z, hZ, hZ_D Z hZ (a * b * c) (3 * δ) (by linarith) hhi,
      (div_le_iff₀ (by positivity)).mpr (by
        rw [Nat.cast_mul, Nat.cast_mul, div_le_iff₀ (by positivity)] at hlo
        have hrew : (c : ℝ) * (X ^ (3 * δ) * ((a : ℝ) * (b : ℝ))) = (a : ℝ) * (b : ℝ) * (c : ℝ) * X ^ (3 * δ) := by ring
        linarith),
      (le_div_iff₀ (mul_pos hap hbp)).mpr (by
        rw [Nat.cast_mul, Nat.cast_mul] at hhi
        have hrew : (c : ℝ) * ((a : ℝ) * (b : ℝ)) = (a : ℝ) * (b : ℝ) * (c : ℝ) := by ring
        linarith)⟩
  have hcases := term4sum_bad_cases cfg hCX hM10000 hX_100 hgap hz1_lo htm.1 htm.2.1 htm.2.2.1 htm.2.2.2.1 htm.2.2.2.2
    hb1 hb2 hb3 hb4 hj_bad
  rcases hcases with (h1 | h2 | h3) | ⟨Z, hZ, hlo, hhi⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨Z, hZ, hlo, hhi⟩
  · rcases h_z1_or t.1 j.1.1.1 hPt.1 hb1 with hge | hst
    · left; exact Or.inl ⟨j.1.1.1, Finset.mem_range.mpr hjp, hge, hb1, h1 ▸ hb2, hpq_D⟩
    · right; left; exact ⟨C.z₁, by simp [Z1], hp_D, (div_le_self (Nat.cast_nonneg _) hXδ1).trans hst.1, hst.2⟩
  · rcases h_z1_or t.2.1 j.1.1.2 hPt.2.1 hb2 with hge | hst
    · left; exact Or.inr (Or.inl ⟨j.1.1.2, Finset.mem_range.mpr hjq, hge, hb2, h2 ▸ hb3, hqr_D⟩)
    · right; right; left; exact ⟨hq_D, hst⟩
  · rcases h_z1_or t.2.2.1 j.1.2 hPt.2.2.1 hb3 with hge | hst
    · left; exact Or.inr (Or.inr ⟨j.1.2, Finset.mem_range.mpr hjr, hge, hb3, h3 ▸ hb4, hrs_D⟩)
    · right; right; right; left; exact ⟨hr_D, hst⟩
  · right; left; exact ⟨Z, hZ, hp_D, hlo, hhi⟩
  · right; right; left; exact ⟨hq_D, h⟩
  · right; right; right; left; exact ⟨hr_D, h⟩
  · right; right; right; right; left; exact ⟨hs_D, h⟩
  · right; right; right; right; right; left
    exact ⟨by rwa [mul_comm],
      (div_le_iff₀ (by positivity)).mpr (by
        rw [Nat.cast_mul, Nat.cast_mul, div_le_iff₀ (by positivity)] at h
        have hrew : (t.1 : ℝ) * (X ^ (3 * δ) * ((t.2.1 : ℝ) * (t.2.1 : ℝ))) = (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.1 : ℝ) * X ^ (3 * δ) := by ring
        linarith),
      (le_div_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, Nat.cast_mul] at h; rw [← mul_assoc]; exact h.2)⟩
  · right; right; right; right; right; right; left; exact h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2Z_mk hp_pos h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2Z_mk hp_pos h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2Z_mk hp_pos h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2Z_mk hq_pos h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2Z_mk hq_pos h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2Z_mk hr_pos h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h3Z_mk hp_pos hq_pos h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h3Z_mk hp_pos hq_pos h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h3Z_mk hp_pos hr_pos h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h3Z_mk hq_pos hr_pos h)))))))))))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))))))))))))
    exact ⟨Z, hZ, hZ_D Z hZ (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (4 * δ) le_rfl hhi,
      (div_le_iff₀ (by positivity)).mpr (by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_le_iff₀ (by positivity)] at hlo
        have hrew : (t.2.2.2 : ℝ) * (X ^ (4 * δ) * ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ))) =
            (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ) * X ^ (4 * δ) := by ring
        linarith),
      (le_div_iff₀ (by positivity)).mpr (by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hhi
        have hrew : (t.2.2.2 : ℝ) * ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ)) =
            (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ) := by ring
        linarith)⟩

lemma term4sum_bad_bd (cfg : Profile) {idx : Fin 3} {k M D_max : ℕ} {B_pair B_strip : ℝ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hz2_hi : (C.z₂ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((3601 : ℝ) / 10000))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_hi : (C.z₅ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((5751 : ℝ) / 10000))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (hBs_nn : 0 ≤ B_strip)
    (T4 : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT_mem : ∀ t ∈ T4, (t.1, t.2.1) ∈ base4Set idx C ∧ t.2.2.1 ∈ primeIco C.z₁ t.2.1 ∧
      t.2.2.2 ∈ primeIco C.z₁ t.2.2.1 ∧ ¬ noTypeII4 C t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < C.X)
    (hT_P : ∀ t ∈ T4, t.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.2.2 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2.2 < t.2.2.1 ∧ t.2.2.1 < t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 * t.2.1 < C.z₅ ∧ t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < cfg.radix ^ k)
    (hB_pair : ∑ j ∈ (Finset.range M).filter (fun j => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j),
      ∑ x ∈ primeBucket (cfg.radix ^ k) M j, ∑ y ∈ primeBucket (cfg.radix ^ k) M j,
        (if x * y ≤ D_max then ∑ m ∈ siftSet (cfg.radix ^ k) (x * y) C.z₁, |cfg.weight k (x * y * m)| else 0) ≤ B_pair)
    (hstrip1 : ∀ (lo hi c_exp : ℝ), 0 < lo → lo ≤ hi → 0 ≤ c_exp → c_exp ≤ 10 * ((2 : ℝ) / (M : ℝ)) →
      hi ≤ lo * ((cfg.radix ^ k : ℕ) : ℝ) ^ c_exp →
      ∑ a ∈ (primeIco C.z₁ (cfg.radix ^ k)).filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ m ∈ siftSet (cfg.radix ^ k) a C.z₁, |cfg.weight k (a * m)| ≤ B_strip)
    (hstrip2 : ∀ (lo hi : ℕ → ℝ) (c_exp : ℝ), 0 ≤ c_exp → c_exp ≤ 10 * ((2 : ℝ) / (M : ℝ)) →
      (∀ q ∈ primeIco C.z₁ (cfg.radix ^ k), 0 < lo q ∧ lo q ≤ hi q ∧ hi q ≤ lo q * ((cfg.radix ^ k : ℕ) : ℝ) ^ c_exp) →
      ∑ q ∈ primeIco C.z₁ (cfg.radix ^ k),
        ∑ p ∈ (primeIco C.z₁ (cfg.radix ^ k)).filter (fun p => q * p ≤ D_max ∧ lo q ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi q),
          ∑ m ∈ siftSet (cfg.radix ^ k) (q * p) C.z₁, |cfg.weight k (q * p * m)| ≤ B_strip)
    (hstrip3 : ∀ (lo hi : ℕ × ℕ → ℝ) (c_exp : ℝ), 0 ≤ c_exp → c_exp ≤ 10 * ((2 : ℝ) / (M : ℝ)) →
      (∀ x ∈ primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k),
        0 < lo x ∧ lo x ≤ hi x ∧ hi x ≤ lo x * ((cfg.radix ^ k : ℕ) : ℝ) ^ c_exp) →
      ∑ a ∈ primeIco C.z₁ (cfg.radix ^ k), ∑ b ∈ primeIco C.z₁ (cfg.radix ^ k),
        ∑ c ∈ (primeIco C.z₁ (cfg.radix ^ k)).filter (fun c => a * b * c ≤ D_max ∧ lo (a, b) ≤ (c : ℝ) ∧ (c : ℝ) ≤ hi (a, b)),
          ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) C.z₁, |cfg.weight k (a * b * c * m)| ≤ B_strip)
    (hstrip4 : ∀ (lo hi : (ℕ × ℕ) × ℕ → ℝ) (c_exp : ℝ), 0 ≤ c_exp → c_exp ≤ 10 * ((2 : ℝ) / (M : ℝ)) →
      (∀ x ∈ (primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k)) ×ˢ primeIco C.z₁ (cfg.radix ^ k),
        0 < lo x ∧ lo x ≤ hi x ∧ hi x ≤ lo x * ((cfg.radix ^ k : ℕ) : ℝ) ^ c_exp) →
      ∑ a ∈ primeIco C.z₁ (cfg.radix ^ k), ∑ b ∈ primeIco C.z₁ (cfg.radix ^ k), ∑ c ∈ primeIco C.z₁ (cfg.radix ^ k),
        ∑ d ∈ (primeIco C.z₁ (cfg.radix ^ k)).filter (fun d => a * b * c * d ≤ D_max ∧ lo ((a, b), c) ≤ (d : ℝ) ∧ (d : ℝ) ≤ hi ((a, b), c)),
          ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c * d) C.z₁, |cfg.weight k (a * b * c * d * m)| ≤ B_strip) :
    let J4 := ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M) ×ˢ Finset.range M
    let box4 : ((ℕ × ℕ) × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun j =>
      T4.filter (fun t => t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1.1 ∧
        t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1.2 ∧ t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2 ∧
        t.2.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2)
    |∑ j ∈ J4.filter (fun j => ¬ isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤
      1200 * B_pair + 80000 * B_strip := by
  classical
  intro J4 box4
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  set P := primeIco C.z₁ (cfg.radix ^ k)
  set δ : ℝ := (2 : ℝ) / (M : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX1N : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hM1 : 1 ≤ M := by omega
  have hXgt1 : 1 < X := by
    have h2 : X ^ ((1 : ℝ) / 100) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X)
    linarith only [hX_100, h2]
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ (2 : ℝ) / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM10000)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ C.z₁ ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  let termVal : ℕ × ℕ × ℕ × ℕ → ℝ := fun t =>
    ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
      |cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)|
  set T_bad := (J4.filter (fun j => ¬ isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)).biUnion box4
  have hbad_to_T : |∑ j ∈ J4.filter (fun j => ¬ isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)| ≤ ∑ t ∈ T_bad, termVal t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun, box4]
      rw [Finset.disjoint_left]; intro t ht₁ ht₂
      have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
      have ej1 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.1).1, (mem_primeBucket.mp h1.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.1).1, (mem_primeBucket.mp h2.1).2.1⟩
      have ej2 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.1).1, (mem_primeBucket.mp h1.2.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.1).1, (mem_primeBucket.mp h2.2.1).2.1⟩
      have ej3 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.2.1).1, (mem_primeBucket.mp h1.2.2.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.2.1).1, (mem_primeBucket.mp h2.2.2.1).2.1⟩
      have ej4 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.2.2).1, (mem_primeBucket.mp h1.2.2.2).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.2.2).1, (mem_primeBucket.mp h2.2.2.2).2.1⟩
      rcases j₁ with ⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩; rcases j₂ with ⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩
      dsimp only at ej1 ej2 ej3 ej4; subst ej1; subst ej2; subst ej3; subst ej4; exact hne rfl
  refine hbad_to_T.trans ?_
  have hTbad_all : ∀ t ∈ T_bad, t ∈ T4 := fun t ht => by
    rcases Finset.mem_biUnion.mp ht with ⟨_, _, hb⟩; exact (Finset.mem_filter.mp hb).1
  have hTbad_P : ∀ t ∈ T_bad, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2.1 ∈ P ∧ t.2.2.2 ∈ P := fun t ht =>
    let h := hT_P t (hTbad_all t ht); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have htv_z1 : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) C.z₁,
        |cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * m)| := fun t ht =>
    Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset 1 _).trans (siftSet_subset_of_le (hP_spec t.2.2.2 (hTbad_P t ht).2.2.2).2))
      (fun _ _ _ => abs_nonneg _)
  let Z1 : Finset ℕ := {C.z₁, C.z₂, C.z₃, C.z₄}
  let Z4 : Finset ℕ := {C.z₂, C.z₃, C.z₅, C.z₆}
  let D_pq : ℕ × ℕ × ℕ × ℕ → Prop := fun t => ∃ j ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j ∧
    t.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.1 * t.2.1 ≤ D_max
  let D_qr : ℕ × ℕ × ℕ × ℕ → Prop := fun t => ∃ j ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j ∧
    t.2.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.1 * t.2.2.1 ≤ D_max
  let D_rs : ℕ × ℕ × ℕ × ℕ → Prop := fun t => ∃ j ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j ∧
    t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.2.2 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.2.1 * t.2.2.2 ≤ D_max
  let S_pZ : ℕ → ℕ × ℕ × ℕ × ℕ → Prop := fun Z t => t.1 ≤ D_max ∧ (Z : ℝ) / X ^ δ ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (Z : ℝ) * X ^ δ
  let S_q1 : ℕ × ℕ × ℕ × ℕ → Prop := fun t => t.2.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ
  let S_r1 : ℕ × ℕ × ℕ × ℕ → Prop := fun t => t.2.2.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ
  let S_s1 : ℕ × ℕ × ℕ × ℕ → Prop := fun t => t.2.2.2 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ
  let S_pq26 : ℕ × ℕ × ℕ × ℕ → Prop := fun t => t.2.1 * t.1 ≤ D_max ∧
    (C.z₆ : ℝ) / (X ^ (3 * δ) * ((t.2.1 : ℝ) * (t.2.1 : ℝ))) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (C.z₆ : ℝ) / ((t.2.1 : ℝ) * (t.2.1 : ℝ))
  let S_nearX : ℕ × ℕ × ℕ × ℕ → Prop := fun t => X ≤ ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ) * (t.2.2.2 : ℝ) * X ^ (5 * δ)
  let S_2Z : (ℕ × ℕ × ℕ × ℕ → ℕ) → (ℕ × ℕ × ℕ × ℕ → ℕ) → ℕ → ℕ × ℕ × ℕ × ℕ → Prop := fun π₁ π₂ Z t =>
    π₁ t * π₂ t ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (π₁ t : ℝ)) ≤ (π₂ t : ℝ) ∧ (π₂ t : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (π₁ t : ℝ)
  let S_3Z : (ℕ × ℕ × ℕ × ℕ → ℕ) → (ℕ × ℕ × ℕ × ℕ → ℕ) → (ℕ × ℕ × ℕ × ℕ → ℕ) → ℕ → ℕ × ℕ × ℕ × ℕ → Prop := fun π₁ π₂ π₃ Z t =>
    π₁ t * π₂ t * π₃ t ≤ D_max ∧ (Z : ℝ) / (X ^ (3 * δ) * ((π₁ t : ℝ) * (π₂ t : ℝ))) ≤ (π₃ t : ℝ) ∧
      (π₃ t : ℝ) ≤ (Z : ℝ) * X ^ (3 * δ) / ((π₁ t : ℝ) * (π₂ t : ℝ))
  let S_4Z : ℕ → ℕ × ℕ × ℕ × ℕ → Prop := fun Z t =>
    t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ≤ D_max ∧
      (Z : ℝ) / (X ^ (4 * δ) * ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ))) ≤ (t.2.2.2 : ℝ) ∧
      (t.2.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (4 * δ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ))
  have hcov_pt : ∀ t ∈ T_bad,
      termVal t ≤
        ((if D_pq t then termVal t else 0) + (if D_qr t then termVal t else 0) + (if D_rs t then termVal t else 0)) +
        (∑ Z ∈ Z1, if S_pZ Z t then termVal t else 0) +
        (if S_q1 t then termVal t else 0) + (if S_r1 t then termVal t else 0) + (if S_s1 t then termVal t else 0) +
        (if S_pq26 t then termVal t else 0) + (if S_nearX t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_2Z (fun u => u.1) (fun u => u.2.1) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_2Z (fun u => u.1) (fun u => u.2.2.1) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_2Z (fun u => u.1) (fun u => u.2.2.2) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_2Z (fun u => u.2.1) (fun u => u.2.2.1) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_2Z (fun u => u.2.1) (fun u => u.2.2.2) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_2Z (fun u => u.2.2.1) (fun u => u.2.2.2) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_3Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.1) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_3Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.2) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_3Z (fun u => u.1) (fun u => u.2.2.1) (fun u => u.2.2.2) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_3Z (fun u => u.2.1) (fun u => u.2.2.1) (fun u => u.2.2.2) Z t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_4Z Z t then termVal t else 0) := by
    intro t ht
    have htv_nn : 0 ≤ termVal t := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn_ite : ∀ (P' : Prop) [Decidable P'], 0 ≤ if P' then termVal t else 0 := fun P' _ => by
      split_ifs <;> linarith only [htv_nn]
    have hite_self : ∀ {P' : Prop} [Decidable P'], P' → termVal t ≤ if P' then termVal t else 0 := fun hP' => by
      split_ifs; exact le_rfl
    have hsum_Z_le : ∀ {S : Finset ℕ} {P' : ℕ → Prop} [∀ Z, Decidable (P' Z)],
        (∃ Z ∈ S, P' Z) → termVal t ≤ ∑ Z ∈ S, if P' Z then termVal t else 0 := by
      rintro S P' _ ⟨Z, hZ, hPZ⟩
      exact (hite_self hPZ).trans (Finset.single_le_sum (f := fun Z' => if P' Z' then termVal t else 0) (fun _ _ => hnn_ite _) hZ)
    rcases Finset.mem_biUnion.mp ht with ⟨j, hj, hbox⟩
    have hj_rng := Finset.mem_product.mp (Finset.mem_filter.mp hj).1
    have hbox' := Finset.mem_filter.mp hbox
    have hcov := term4sum_bad_cover cfg hCX hM10000 hX_100 hgap hz1_lo hz2_hi hz3_hi hz5_hi hz6_hi hle_Dmax j
      (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hj_rng.1).1).1)
      (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hj_rng.1).1).2)
      (Finset.mem_range.mp (Finset.mem_product.mp hj_rng.1).2) (Finset.mem_filter.mp hj).2
      t (hT_mem t hbox'.1) (hT_P t hbox'.1) hbox'.2.1 hbox'.2.2.1 hbox'.2.2.2.1 hbox'.2.2.2.2
    refine le_sum18_of_any (by linarith only [hnn_ite (D_pq t), hnn_ite (D_qr t), hnn_ite (D_rs t)])
      (Finset.sum_nonneg fun _ _ => hnn_ite _) (hnn_ite _) (hnn_ite _) (hnn_ite _) (hnn_ite _) (hnn_ite _)
      (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _)
      (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _)
      (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _)
      (Finset.sum_nonneg fun _ _ => hnn_ite _) (Finset.sum_nonneg fun _ _ => hnn_ite _) ?_
    rcases hcov with (h | h | h) | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · left; linarith only [hite_self (P' := D_pq t) h, hnn_ite (D_qr t), hnn_ite (D_rs t)]
    · left; linarith only [hite_self (P' := D_qr t) h, hnn_ite (D_pq t), hnn_ite (D_rs t)]
    · left; linarith only [hite_self (P' := D_rs t) h, hnn_ite (D_pq t), hnn_ite (D_qr t)]
    · right; left; exact hsum_Z_le (P' := fun Z => S_pZ Z t) h
    · right; right; left; exact hite_self (P' := S_q1 t) h
    · right; right; right; left; exact hite_self (P' := S_r1 t) h
    · right; right; right; right; left; exact hite_self (P' := S_s1 t) h
    · right; right; right; right; right; left; exact hite_self (P' := S_pq26 t) h
    · right; right; right; right; right; right; left; exact hite_self (P' := S_nearX t) h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_2Z (fun u => u.1) (fun u => u.2.1) Z t) h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_2Z (fun u => u.1) (fun u => u.2.2.1) Z t) h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_2Z (fun u => u.1) (fun u => u.2.2.2) Z t) h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_2Z (fun u => u.2.1) (fun u => u.2.2.1) Z t) h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_2Z (fun u => u.2.1) (fun u => u.2.2.2) Z t) h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_2Z (fun u => u.2.2.1) (fun u => u.2.2.2) Z t) h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_3Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.1) Z t) h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_3Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.2) Z t) h)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_3Z (fun u => u.1) (fun u => u.2.2.1) (fun u => u.2.2.2) Z t) h))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsum_Z_le (P' := fun Z => S_3Z (fun u => u.2.1) (fun u => u.2.2.1) (fun u => u.2.2.2) Z t) h)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsum_Z_le (P' := fun Z => S_4Z Z t) h)))))))))))))))))
  have hsum_cov := Finset.sum_le_sum hcov_pt
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum_cov

  have hb_Dpq : ∑ t ∈ T_bad.filter D_pq, termVal t ≤ 400 * B_pair :=
    term4sum_diag_slot_le cfg hz1_20 T_bad termVal htv_z1 hB_pair (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
      (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simpa using h)
  have hb_Dqr : ∑ t ∈ T_bad.filter D_qr, termVal t ≤ 400 * B_pair :=
    term4sum_diag_slot_le cfg hz1_20 T_bad termVal htv_z1 hB_pair (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.1) (fun t => t.2.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2.2⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_Drs : ∑ t ∈ T_bad.filter D_rs, termVal t ≤ 400 * B_pair :=
    term4sum_diag_slot_le cfg hz1_20 T_bad termVal htv_z1 hB_pair (fun t => t.2.2.1) (fun t => t.2.2.2) (fun t => t.1) (fun t => t.2.1)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).1, (hTbad_P t ht).2.1⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hz1_pos : (0 : ℝ) < (C.z₁ : ℝ) := by exact_mod_cast (show 0 < C.z₁ by have := C.hz₁; omega)
  have hz2_pos : (0 : ℝ) < (C.z₂ : ℝ) := by exact_mod_cast (show 0 < C.z₂ by have := C.hz₁; have := C.h12; omega)
  have hz3_pos : (0 : ℝ) < (C.z₃ : ℝ) := by exact_mod_cast (show 0 < C.z₃ by have := C.hz₁; have := C.h12; have := C.h23; omega)
  have hz4_pos : (0 : ℝ) < (C.z₄ : ℝ) := by exact_mod_cast (show 0 < C.z₄ by have := C.hz₁; have := C.h12; have := C.h23; have := C.h34; omega)
  have hz5_pos : (0 : ℝ) < (C.z₅ : ℝ) := by exact_mod_cast (show 0 < C.z₅ by have := C.hz₁; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega)
  have hz6_pos : (0 : ℝ) < (C.z₆ : ℝ) := by exact_mod_cast (show 0 < C.z₆ by have := C.hz₁; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; omega)
  have hZ1_pos : ∀ Z ∈ Z1, (0 : ℝ) < (Z : ℝ) := fun Z hZ => by
    simp only [Z1, Finset.mem_insert, Finset.mem_singleton] at hZ; rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  have hZ4_pos : ∀ Z ∈ Z4, (0 : ℝ) < (Z : ℝ) := fun Z hZ => by
    simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at hZ; rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ∀ (a b c d : ℕ), (({a, b, c, d} : Finset ℕ).card : ℝ) ≤ 4 := fun a b c d => by
    exact_mod_cast (show ({a, b, c, d} : Finset ℕ).card ≤ 4 by
      calc ({a, b, c, d} : Finset ℕ).card ≤ ({b, c, d} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({c, d} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ((({d} : Finset ℕ).card + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp)
  have hXδ1 : 1 ≤ X ^ δ := Real.one_le_rpow hX1 hδ_nn
  have hX2δ1 : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hX3δ1 : 1 ≤ X ^ (3 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hX4δ1 : 1 ≤ X ^ (4 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hb_s1 := hstrip1 (C.z₁ : ℝ) ((C.z₁ : ℝ) * X ^ δ) δ hz1_pos (le_mul_of_one_le_right hz1_pos.le hXδ1)
    hδ_nn (by linarith) le_rfl
  have hb_pZ : ∑ t ∈ T_bad, ∑ Z ∈ Z1.filter (fun Z => S_pZ Z t), termVal t ≤ 32000 * B_strip := by
    have hrew : ∑ t ∈ T_bad, ∑ Z ∈ Z1.filter (fun Z => S_pZ Z t), termVal t =
        ∑ Z ∈ Z1, ∑ t ∈ T_bad.filter (S_pZ Z), termVal t := by
      calc ∑ t ∈ T_bad, ∑ Z ∈ Z1.filter (fun Z => S_pZ Z t), termVal t
          = ∑ t ∈ T_bad, ∑ Z ∈ Z1, (if S_pZ Z t then termVal t else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ Z ∈ Z1, ∑ t ∈ T_bad, (if S_pZ Z t then termVal t else 0) := Finset.sum_comm
        _ = ∑ Z ∈ Z1, ∑ t ∈ T_bad.filter (S_pZ Z), termVal t :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hrew]
    calc ∑ Z ∈ Z1, ∑ t ∈ T_bad.filter (S_pZ Z), termVal t
        ≤ ∑ _Z ∈ Z1, 8000 * B_strip := Finset.sum_le_sum fun Z hZ => by
          have hZp := hZ1_pos Z hZ
          have hpow : X ^ δ * X ^ δ = X ^ (2 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
          exact term4sum_str1_slot_le cfg hz1_20 T_bad termVal htv_z1
            (hstrip1 ((Z : ℝ) / X ^ δ) ((Z : ℝ) * X ^ δ) (2 * δ) (by positivity)
              ((div_le_self hZp.le hXδ1).trans (le_mul_of_one_le_right hZp.le hXδ1)) (by positivity) (by linarith only [hδ_nn])
              (le_of_eq (by rw [← hpow]; field_simp [(show X ^ δ ≠ 0 by positivity)])))
            (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
            (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simpa using h)
      _ = (Z1.card : ℝ) * (8000 * B_strip) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (8000 * B_strip) := mul_le_mul_of_nonneg_right (hcard4 _ _ _ _) (by positivity)
      _ = 32000 * B_strip := by ring
  have hb_q1 : ∑ t ∈ T_bad.filter S_q1, termVal t ≤ 8000 * B_strip :=
    term4sum_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s1 (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.2.2⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_r1 : ∑ t ∈ T_bad.filter S_r1, termVal t ≤ 8000 * B_strip :=
    term4sum_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s1 (fun t => t.2.2.1) (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.2⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_s1_slot : ∑ t ∈ T_bad.filter S_s1, termVal t ≤ 8000 * B_strip :=
    term4sum_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s1 (fun t => t.2.2.2) (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.2.2, (hTbad_P t ht).1, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.1⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_pq26 : ∑ t ∈ T_bad.filter S_pq26, termVal t ≤ 400 * B_strip :=
    term4sum_str2_slot_le cfg (fun q => (C.z₆ : ℝ) / (X ^ (3 * δ) * ((q : ℝ) * (q : ℝ))))
      (fun q => (C.z₆ : ℝ) / ((q : ℝ) * (q : ℝ))) hz1_20 T_bad termVal htv_z1
      (hstrip2 _ _ (3 * δ) (by positivity) (by linarith) fun q hq => by
        have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP_spec q hq).1.pos
        refine ⟨by positivity, ?_, le_of_eq (by field_simp [hqp.ne', (show X ^ (3 * δ) ≠ 0 by positivity)])⟩
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (q : ℝ) * (q : ℝ) ≤ X ^ (3 * δ) * ((q : ℝ) * (q : ℝ)) := le_mul_of_one_le_left (by positivity) hX3δ1
        exact mul_le_mul_of_nonneg_left h1 hz6_pos.le)
      (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.2.2⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_nearX : ∑ t ∈ T_bad.filter S_nearX, termVal t ≤ 8000 * B_strip :=
    term4sum_nearX_le cfg hXgt1 hz1_20 (by linarith) (by linarith) hle_Dmax T_bad
      (fun t ht => let h := hT_P t (hTbad_all t ht); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
      (hstrip2 (fun s => (s : ℝ)) (fun s => (s : ℝ) * X ^ (5 * δ)) (5 * δ) (by positivity) (by linarith) fun s hs =>
        ⟨by exact_mod_cast (hP_spec s hs).1.pos, le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hX1 (by positivity)), le_rfl⟩)

  have hb_2Z : ∀ (π₁ π₂ π₃ π₄ : ℕ × ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t * π₄ t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ∧
        π₁ t ∈ P ∧ π₂ t ∈ P ∧ π₃ t ∈ P ∧ π₄ t ∈ P) →
      Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t, π₄ t)) (T_bad : Set _) →
      ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_2Z π₁ π₂ Z t), termVal t ≤ 1600 * B_strip := by
    intro π₁ π₂ π₃ π₄ hπ hπ_inj
    have hrew : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_2Z π₁ π₂ Z t), termVal t =
        ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_2Z π₁ π₂ Z), termVal t := by
      calc ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_2Z π₁ π₂ Z t), termVal t
          = ∑ t ∈ T_bad, ∑ Z ∈ Z4, (if S_2Z π₁ π₂ Z t then termVal t else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad, (if S_2Z π₁ π₂ Z t then termVal t else 0) := Finset.sum_comm
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_2Z π₁ π₂ Z), termVal t :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hrew]
    calc ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_2Z π₁ π₂ Z), termVal t
        ≤ ∑ _Z ∈ Z4, 400 * B_strip := Finset.sum_le_sum fun Z hZ => by
          have hZp := hZ4_pos Z hZ
          have hpow : X ^ (2 * δ) * X ^ (2 * δ) = X ^ (4 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
          exact term4sum_str2_slot_le cfg (fun a => (Z : ℝ) / (X ^ (2 * δ) * (a : ℝ)))
            (fun a => (Z : ℝ) * X ^ (2 * δ) / (a : ℝ)) hz1_20 T_bad termVal htv_z1
            (hstrip2 (fun a => (Z : ℝ) / (X ^ (2 * δ) * (a : ℝ))) (fun a => (Z : ℝ) * X ^ (2 * δ) / (a : ℝ))
              (4 * δ) (by positivity) (by linarith only [hδ_nn]) fun a ha => by
              have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hP_spec a ha).1.pos
              refine ⟨by positivity, ?_, le_of_eq (by rw [← hpow]; field_simp [hap.ne', (show X ^ (2 * δ) ≠ 0 by positivity)])⟩
              rw [div_le_div_iff₀ (by positivity) hap]
              have h1 : (1 : ℝ) ≤ X ^ (2 * δ) * X ^ (2 * δ) := one_le_mul_of_one_le_of_one_le hX2δ1 hX2δ1
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hZp hap).le
              have h3 : (Z : ℝ) * (a : ℝ) * (X ^ (2 * δ) * X ^ (2 * δ)) =
                  (Z : ℝ) * X ^ (2 * δ) * (X ^ (2 * δ) * (a : ℝ)) := by ring
              linarith only [h2, h3])
            π₁ π₂ π₃ π₄ hπ hπ_inj
      _ = (Z4.card : ℝ) * (400 * B_strip) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (400 * B_strip) := mul_le_mul_of_nonneg_right (hcard4 _ _ _ _) (by positivity)
      _ = 1600 * B_strip := by ring

  have hb_3Z : ∀ (π₁ π₂ π₃ π₄ : ℕ × ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t * π₄ t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ∧
        π₁ t ∈ P ∧ π₂ t ∈ P ∧ π₃ t ∈ P ∧ π₄ t ∈ P) →
      Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t, π₄ t)) (T_bad : Set _) →
      ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_3Z π₁ π₂ π₃ Z t), termVal t ≤ 80 * B_strip := by
    intro π₁ π₂ π₃ π₄ hπ hπ_inj
    have hrew : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_3Z π₁ π₂ π₃ Z t), termVal t =
        ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_3Z π₁ π₂ π₃ Z), termVal t := by
      calc ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_3Z π₁ π₂ π₃ Z t), termVal t
          = ∑ t ∈ T_bad, ∑ Z ∈ Z4, (if S_3Z π₁ π₂ π₃ Z t then termVal t else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad, (if S_3Z π₁ π₂ π₃ Z t then termVal t else 0) := Finset.sum_comm
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_3Z π₁ π₂ π₃ Z), termVal t :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hrew]
    calc ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_3Z π₁ π₂ π₃ Z), termVal t
        ≤ ∑ _Z ∈ Z4, 20 * B_strip := Finset.sum_le_sum fun Z hZ => by
          have hZp := hZ4_pos Z hZ
          have hpow : X ^ (3 * δ) * X ^ (3 * δ) = X ^ (6 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
          exact term4sum_str3_slot_le cfg (fun ab => (Z : ℝ) / (X ^ (3 * δ) * ((ab.1 : ℝ) * (ab.2 : ℝ))))
            (fun ab => (Z : ℝ) * X ^ (3 * δ) / ((ab.1 : ℝ) * (ab.2 : ℝ))) hz1_20 T_bad termVal htv_z1
            (hstrip3 (fun ab => (Z : ℝ) / (X ^ (3 * δ) * ((ab.1 : ℝ) * (ab.2 : ℝ))))
              (fun ab => (Z : ℝ) * X ^ (3 * δ) / ((ab.1 : ℝ) * (ab.2 : ℝ))) (6 * δ) (by positivity) (by linarith only [hδ_nn]) fun ab hab => by
              have hap : (0 : ℝ) < (ab.1 : ℝ) := by exact_mod_cast (hP_spec ab.1 (Finset.mem_product.mp hab).1).1.pos
              have hbp : (0 : ℝ) < (ab.2 : ℝ) := by exact_mod_cast (hP_spec ab.2 (Finset.mem_product.mp hab).2).1.pos
              refine ⟨by positivity, ?_, le_of_eq (by rw [← hpow]; field_simp [hap.ne', hbp.ne', (show X ^ (3 * δ) ≠ 0 by positivity)])⟩
              rw [div_le_div_iff₀ (by positivity) (mul_pos hap hbp)]
              have h1 : (1 : ℝ) ≤ X ^ (3 * δ) * X ^ (3 * δ) := one_le_mul_of_one_le_of_one_le hX3δ1 hX3δ1
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hZp (mul_pos hap hbp)).le
              have h3 : (Z : ℝ) * ((ab.1 : ℝ) * (ab.2 : ℝ)) * (X ^ (3 * δ) * X ^ (3 * δ)) =
                  (Z : ℝ) * X ^ (3 * δ) * (X ^ (3 * δ) * ((ab.1 : ℝ) * (ab.2 : ℝ))) := by ring
              linarith only [h2, h3])
            π₁ π₂ π₃ π₄ hπ hπ_inj
      _ = (Z4.card : ℝ) * (20 * B_strip) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (20 * B_strip) := mul_le_mul_of_nonneg_right (hcard4 _ _ _ _) (by positivity)
      _ = 80 * B_strip := by ring

  have hb_4Z : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_4Z Z t), termVal t ≤ 4 * B_strip := by
    have hrew : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_4Z Z t), termVal t =
        ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_4Z Z), termVal t := by
      calc ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_4Z Z t), termVal t
          = ∑ t ∈ T_bad, ∑ Z ∈ Z4, (if S_4Z Z t then termVal t else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad, (if S_4Z Z t then termVal t else 0) := Finset.sum_comm
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_4Z Z), termVal t :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hrew]
    calc ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_4Z Z), termVal t
        ≤ ∑ _Z ∈ Z4, B_strip := Finset.sum_le_sum fun Z hZ => by
          have hZp := hZ4_pos Z hZ
          have hpow : X ^ (4 * δ) * X ^ (4 * δ) = X ^ (8 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
          exact term4sum_str4_slot_le cfg (fun abc => (Z : ℝ) / (X ^ (4 * δ) * ((abc.1.1 : ℝ) * (abc.1.2 : ℝ) * (abc.2 : ℝ))))
            (fun abc => (Z : ℝ) * X ^ (4 * δ) / ((abc.1.1 : ℝ) * (abc.1.2 : ℝ) * (abc.2 : ℝ))) T_bad termVal htv_z1 hTbad_P
            (hstrip4 (fun abc => (Z : ℝ) / (X ^ (4 * δ) * ((abc.1.1 : ℝ) * (abc.1.2 : ℝ) * (abc.2 : ℝ))))
              (fun abc => (Z : ℝ) * X ^ (4 * δ) / ((abc.1.1 : ℝ) * (abc.1.2 : ℝ) * (abc.2 : ℝ)))
              (8 * δ) (by positivity) (by linarith only [hδ_nn]) fun abc habc => by
              rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
              have hap : (0 : ℝ) < (abc.1.1 : ℝ) := by exact_mod_cast (hP_spec abc.1.1 (Finset.mem_product.mp hab).1).1.pos
              have hbp : (0 : ℝ) < (abc.1.2 : ℝ) := by exact_mod_cast (hP_spec abc.1.2 (Finset.mem_product.mp hab).2).1.pos
              have hcp : (0 : ℝ) < (abc.2 : ℝ) := by exact_mod_cast (hP_spec abc.2 hc).1.pos
              refine ⟨by positivity, ?_, le_of_eq (by rw [← hpow]; field_simp [hap.ne', hbp.ne', hcp.ne', (show X ^ (4 * δ) ≠ 0 by positivity)])⟩
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : (1 : ℝ) ≤ X ^ (4 * δ) * X ^ (4 * δ) := one_le_mul_of_one_le_of_one_le hX4δ1 hX4δ1
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hZp (mul_pos (mul_pos hap hbp) hcp)).le
              have h3 : (Z : ℝ) * ((abc.1.1 : ℝ) * (abc.1.2 : ℝ) * (abc.2 : ℝ)) * (X ^ (4 * δ) * X ^ (4 * δ)) =
                  (Z : ℝ) * X ^ (4 * δ) * (X ^ (4 * δ) * ((abc.1.1 : ℝ) * (abc.1.2 : ℝ) * (abc.2 : ℝ))) := by ring
              linarith only [h2, h3])
      _ = (Z4.card : ℝ) * B_strip := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * B_strip := mul_le_mul_of_nonneg_right (hcard4 _ _ _ _) hBs_nn
  have hb_2pq := hb_2Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.1) (fun u => u.2.2.2)
    (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simpa using h)
  have hb_2pr := hb_2Z (fun u => u.1) (fun u => u.2.2.1) (fun u => u.2.1) (fun u => u.2.2.2)
    (fun t ht => ⟨by ring, (hTbad_P t ht).1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.2⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_2ps := hb_2Z (fun u => u.1) (fun u => u.2.2.2) (fun u => u.2.1) (fun u => u.2.2.1)
    (fun t ht => ⟨by ring, (hTbad_P t ht).1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.1⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_2qr := hb_2Z (fun u => u.2.1) (fun u => u.2.2.1) (fun u => u.1) (fun u => u.2.2.2)
    (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2.2⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_2qs := hb_2Z (fun u => u.2.1) (fun u => u.2.2.2) (fun u => u.1) (fun u => u.2.2.1)
    (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).1, (hTbad_P t ht).2.2.1⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_2rs := hb_2Z (fun u => u.2.2.1) (fun u => u.2.2.2) (fun u => u.1) (fun u => u.2.1)
    (fun t ht => ⟨by ring, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).1, (hTbad_P t ht).2.1⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_3pqr := hb_3Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.1) (fun u => u.2.2.2)
    (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simpa using h)
  have hb_3pqs := hb_3Z (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2.2) (fun u => u.2.2.1)
    (fun t ht => ⟨by ring, (hTbad_P t ht).1, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).2.2.1⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_3prs := hb_3Z (fun u => u.1) (fun u => u.2.2.1) (fun u => u.2.2.2) (fun u => u.2.1)
    (fun t ht => ⟨by ring, (hTbad_P t ht).1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).2.1⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hb_3qrs := hb_3Z (fun u => u.2.1) (fun u => u.2.2.1) (fun u => u.2.2.2) (fun u => u.1)
    (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2.1, (hTbad_P t ht).2.2.2, (hTbad_P t ht).1⟩)
    (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  linarith only [hsum_cov, hb_Dpq, hb_Dqr, hb_Drs, hb_pZ, hb_q1, hb_r1, hb_s1_slot, hb_pq26, hb_nearX,
    hb_2pq, hb_2pr, hb_2ps, hb_2qr, hb_2qs, hb_2rs, hb_3pqr, hb_3pqs, hb_3prs, hb_3qrs, hb_4Z, hBs_nn]

end Term4SumBadAssemble

section Term4SumMain

set_option maxHeartbeats 480000 in
theorem eventually_harmanTypeII_4sum_le (cfg : Profile) (idx : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ cfg.radix ^ k),
      let C := maynardDecimalCutoffs (cfg.radix ^ k) hX
      |harmanTypeII4Sum C (base4Set idx C) (cfg.weight k)| ≤
        ε * (cfg.mass k / (k : ℝ)) := by
  classical
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max (Nat.ceil (10 ^ 26 / ε)) 10000 := ⟨_, rfl⟩
  have hM10000 : 10000 ≤ M := by rw [hM_eq]; exact le_max_right _ _
  have hM1 : 1 ≤ M := by omega
  have hM_eps : (10 : ℝ) ^ 26 / ε ≤ (M : ℝ) := by
    rw [hM_eq]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  clear hM_eq
  set ε_box : ℝ := ε / (10 * (M : ℝ) ^ 4)
  have hε_box : 0 < ε_box := by dsimp [ε_box]; positivity
  obtain ⟨K_cut, hK_cut500, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds cfg
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds cfg
  obtain ⟨K_sm, _, hK_sm⟩ := harmanWeight_small_d_sum_le cfg (ε := ε / 10) (C_w := 24) (by positivity) (by norm_num)
  obtain ⟨_, _, hK_pair_fn⟩ := prime_pair_same_bucket_brun_le cfg
  obtain ⟨K_pair, _, hK_pair⟩ := hK_pair_fn M hM1
  obtain ⟨K_pin, _, hK_pin⟩ := pinned_prime_strip_brun_le cfg
  obtain ⟨K_tII, _, hK_tII⟩ := typeII_uncoupled_siftSet_le cfg hε_box (C_w := 1) (C_mult := 500) (C_UV := 4096)
    le_rfl (by norm_num) (by norm_num)
  obtain ⟨K_gap, hK_gap⟩ := eventually_poly_le_pow10_rpow cfg (2 : ℝ) 0 (show (0 : ℝ) < 1 / (M : ℝ) by positivity)
  obtain ⟨K_100, hK_100⟩ := eventually_poly_le_pow10_rpow cfg (2 : ℝ) 0 (show (0 : ℝ) < 1 / 100 by norm_num)
  set K_k2 : ℕ := Nat.ceil (10 ^ 26 * (M : ℝ) / ε) + 500000
  set K_all : ℕ := max (max (max K_cut K_pi) (max K_sm K_pair))
    (max (max K_pin K_tII) (max (max K_gap K_100) K_k2))
  refine ⟨K_all, le_trans hK_cut500 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun k hk hX => ?_⟩
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_sm : K_sm ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pair : K_pair ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pin : K_pin ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_tII : K_tII ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_gap : K_gap ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hk_100 : K_100 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hk_k2 : K_k2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk500 : 500000 ≤ k := le_trans hK_cut500 hk_cut
  have hMass : 0 < cfg.mass k := cfg.pos k
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX1N : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hgap : (2 : ℝ) ≤ X ^ ((1 : ℝ) / (M : ℝ)) := by have h := hK_gap k hk_gap; rwa [pow_zero, mul_one] at h
  have hX_100 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 100) := by have h := hK_100 k hk_100; rwa [pow_zero, mul_one] at h
  obtain ⟨C, hC_eq⟩ : ∃ C : HarmanCutoffs, C = maynardDecimalCutoffs (cfg.radix ^ k) hX := ⟨_, rfl⟩
  have hcut := hK_cut k hk_cut hX
  dsimp only
  rw [← hC_eq] at hcut ⊢
  rcases hcut with ⟨_, _, _, hz1_20, hz1_lo, _, hz2_lo, hz2_hi, _, hz3_hi,
    hz5_lo, hz5_hi, _, hz6_hi, _, _, _, _⟩
  have hCX : C.X = cfg.radix ^ k := by rw [hC_eq]; rfl
  have hz1_2500 : X ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hz1_20
  have hz1_X : C.z₁ ≤ cfg.radix ^ k := by rw [← hCX]; exact le_trans C.h12 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X))))
  have hz2_sq : C.z₂ * C.z₂ ≤ C.X := by
    rw [hCX]; have hR : ((C.z₂ * C.z₂ : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_mul]
      calc (C.z₂ : ℝ) * (C.z₂ : ℝ) ≤ X ^ ((3601 : ℝ) / 10000) * X ^ ((3601 : ℝ) / 10000) :=
            mul_le_mul hz2_hi hz2_hi (Nat.cast_nonneg _) (by positivity)
        _ = X ^ ((7202 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ X := (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X)
    dsimp [X] at hR; exact_mod_cast hR
  have hsum_inv : ∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ) ≤ 4 := by
    have hpi := (hK_pi k hk_pi).2.1
    have hz1_eq : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
      rw [hC_eq]; dsimp [maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
    rwa [hz1_eq]
  clear hC_eq
  set P := primeIco C.z₁ (cfg.radix ^ k)
  set D_max : ℕ := ⌊X ^ ((6445 : ℝ) / 10000)⌋₊
  have hD_max : (D_max : ℝ) ≤ X ^ ((6445 : ℝ) / 10000) := Nat.floor_le (by positivity)
  have hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ X ^ ((644 : ℝ) / 1000) → n ≤ D_max := fun {n} hn =>
    Nat.le_floor (hn.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
  set δ : ℝ := (2 : ℝ) / (M : ℝ)
  obtain ⟨T4, hT4_eq⟩ : ∃ T : Finset (ℕ × ℕ × ℕ × ℕ), T =
      (((base4Set idx C).sigma (fun x => primeIco C.z₁ x.2)).sigma (fun y =>
        (primeIco C.z₁ y.2).filter (fun s => ¬ noTypeII4 C y.1.1 y.1.2 y.2 s ∧
          y.1.1 * y.1.2 * y.2 * s * s < C.X))).image (fun z => (z.1.1.1, z.1.1.2, z.1.2, z.2)) := ⟨_, rfl⟩
  have hT4_rew : harmanTypeII4Sum C (base4Set idx C) (cfg.weight k) =
      ∑ t ∈ T4, siftSum (cfg.weight k) (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 := by
    unfold harmanTypeII4Sum; symm; rw [hT4_eq]
    rw [Finset.sum_image (fun a _ b _ h => by
      rcases a with ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩; rcases b with ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)]
    rw [Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hCX]
  rw [hT4_rew]
  have hT4_iff : ∀ t, t ∈ T4 ↔ (t.1, t.2.1) ∈ base4Set idx C ∧ t.2.2.1 ∈ primeIco C.z₁ t.2.1 ∧
      t.2.2.2 ∈ primeIco C.z₁ t.2.2.1 ∧ ¬ noTypeII4 C t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < C.X := by
    intro ⟨p, q, r, s⟩; rw [hT4_eq]
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨p', q'⟩, r'⟩, s'⟩, ⟨⟨hpq, hr⟩, hs, hnot, hlt⟩, rfl, rfl, rfl, rfl⟩; exact ⟨hpq, hr, hs, hnot, hlt⟩
    · rintro ⟨hpq, hr, hs, hnot, hlt⟩; exact ⟨⟨⟨(p, q), r⟩, s⟩, ⟨⟨hpq, hr⟩, hs, hnot, hlt⟩, rfl, rfl, rfl, rfl⟩
  clear hT4_eq
  have hT4_P : ∀ t ∈ T4, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2.1 ∈ P ∧ t.2.2.2 ∈ P ∧
      t.2.2.2 < t.2.2.1 ∧ t.2.2.1 < t.2.1 ∧ t.2.1 < t.1 ∧ t.1 * t.2.1 < C.z₅ ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 < cfg.radix ^ k ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2 < cfg.radix ^ (k - k / 30000) := by
    intro t ht
    rcases (hT4_iff t).mp ht with ⟨hpq, hr, hs, _, hltX⟩
    rw [hCX] at hltX
    have hr' := Finset.mem_filter.mp hr; have hs' := Finset.mem_filter.mp hs
    have hsr : t.2.2.2 < t.2.2.1 := (Finset.mem_Ico.mp hs'.1).2
    have hrq : t.2.2.1 < t.2.1 := (Finset.mem_Ico.mp hr'.1).2
    have hs_ge : C.z₁ ≤ t.2.2.2 := (Finset.mem_Ico.mp hs'.1).1
    have hbase : t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.1 < t.1 ∧ t.1 * t.2.1 < C.z₅ := by
      fin_cases idx
      · dsimp [base4Set, reg5Base] at hpq; have h' := Finset.mem_filter.mp hpq
        rcases mem_pairSet.mp h'.1 with ⟨hp, hq⟩; have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
        have hpX : t.1 < cfg.radix ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp hp'.1).2 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 (hCX ▸ C.h6X)))))
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp'.1).1, hpX⟩, hp'.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq'.1).1, lt_trans (Finset.mem_Ico.mp hq'.1).2 hpX⟩, hq'.2⟩,
          (Finset.mem_Ico.mp hq'.1).2, h'.2.2.2.1⟩
      · dsimp [base4Set, reg6Base] at hpq; have h' := Finset.mem_filter.mp hpq
        rcases mem_pairSet.mp h'.1 with ⟨hp, hq⟩; have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
        have hpX : t.1 < cfg.radix ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp hp'.1).2 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 (hCX ▸ C.h6X)))))
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp'.1).1, hpX⟩, hp'.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq'.1).1, lt_trans (Finset.mem_Ico.mp hq'.1).2 hpX⟩, hq'.2⟩,
          (Finset.mem_Ico.mp hq'.1).2, lt_of_lt_of_le h'.2.2 (le_trans C.h23 (le_trans C.h34 C.h45))⟩
      · dsimp [base4Set, reg9Base] at hpq; have h' := Finset.mem_filter.mp hpq
        rcases mem_pairSet.mp h'.1 with ⟨hp, hq⟩; have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
        have hpX : t.1 < cfg.radix ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp hp'.1).2 (le_trans C.h45 (le_trans C.h56 (hCX ▸ C.h6X)))
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_trans (le_trans C.h12 C.h23) (Finset.mem_Ico.mp hp'.1).1, hpX⟩, hp'.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq'.1).1, lt_trans (Finset.mem_Ico.mp hq'.1).2 hpX⟩, hq'.2⟩,
          (Finset.mem_Ico.mp hq'.1).2, h'.2.2.2.1⟩
    have hqX : t.2.1 < cfg.radix ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hbase.2.1).1).2
    have hr_P : t.2.2.1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr'.1).1, lt_trans hrq hqX⟩, hr'.2⟩
    have hs_P : t.2.2.2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs_ge, lt_trans (lt_trans hsr hrq) hqX⟩, hs'.2⟩
    have hpqrs_sm : t.1 * t.2.1 * t.2.2.1 * t.2.2.2 < cfg.radix ^ (k - k / 30000) := by
      have h1 : ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ) * X ^ ((647 : ℝ) / 10000) ≤ X := by
        have hleR : ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * t.2.2.2 : ℕ) : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hltX.le
        rw [Nat.cast_mul] at hleR
        exact (mul_le_mul_of_nonneg_left (hz1_lo.trans (Nat.cast_le.mpr hs_ge)) (Nat.cast_nonneg _)).trans hleR
      have h2 : X = X ^ ((9353 : ℝ) / 10000) * X ^ ((647 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
      have h3 : ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ) ≤ X ^ ((9353 : ℝ) / 10000) := by
        conv_rhs at h1 => rw [h2]
        exact le_of_mul_le_mul_right h1 (by positivity)
      have h4 : X ^ ((9353 : ℝ) / 10000) < ((cfg.radix ^ (k - k / 30000) : ℕ) : ℝ) := by
        have hexp : (9353 : ℝ) / 10000 * (k : ℝ) < ((k - k / 30000 : ℕ) : ℝ) := by
          have hdiv : k / 30000 ≤ k := Nat.div_le_self k 30000
          have hmul : 30000 * ((k / 30000 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 30000
          rw [Nat.cast_sub hdiv]; linarith [show (500000 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk500]
        have hradix : (1 : ℝ) < (cfg.radix : ℝ) := by
          exact_mod_cast (show 1 < cfg.radix from lt_of_lt_of_le (by decide : 1 < 16) cfg.large)
        dsimp [X]
        rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg cfg.radix), mul_comm (k : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hradix hexp
      exact_mod_cast h3.trans_lt h4
    exact ⟨hbase.1, hbase.2.1, hr_P, hs_P, hsr, hrq, hbase.2.2.1, hbase.2.2.2, hltX, hpqrs_sm⟩
  have hsplit_n1 : ∑ t ∈ T4, siftSum (cfg.weight k) (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 =
      (∑ t ∈ T4, cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2)) +
      (∑ t ∈ T4, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t.1 * t.2.1 * t.2.2.1 * t.2.2.2 < cfg.radix ^ k :=
      (hT4_P t ht).2.2.2.2.2.2.2.2.2.trans_le (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 16) cfg.large) (Nat.sub_le k _))
    have h1mem : 1 ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 :=
      mem_siftSet.mpr ⟨le_refl 1, by omega, by simpa using hlt, isRough_one _⟩
    unfold siftSum; rw [← Finset.add_sum_erase _ _ h1mem, mul_one]
  rw [hsplit_n1]
  have hn1_bd := term4sum_n1_bd cfg P (fun p hp => (Finset.mem_filter.mp hp).2) T4
    (fun t ht => let h := hT4_P t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩) (hK_sm k hk_sm)
  set J4 := ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M) ×ˢ Finset.range M
  let box4 : ((ℕ × ℕ) × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun j =>
    T4.filter (fun t => t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1.1 ∧
      t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1.2 ∧ t.2.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2 ∧
      t.2.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2)
  have hpart_T : ∑ t ∈ T4, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n) =
      ∑ j ∈ J4, ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t; simp only [Finset.mem_biUnion, box4, J4, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ht
        have hPt := hT4_P t ht
        have hp' := Finset.mem_filter.mp hPt.1; have hq' := Finset.mem_filter.mp hPt.2.1
        have hr' := Finset.mem_filter.mp hPt.2.2.1; have hs' := Finset.mem_filter.mp hPt.2.2.2.1
        obtain ⟨jp, hjp, hp1, hp2⟩ := exists_unique_bucketEdge hX1N hM1 hp'.2.one_le (Finset.mem_Ico.mp hp'.1).2
        obtain ⟨jq, hjq, hq1, hq2⟩ := exists_unique_bucketEdge hX1N hM1 hq'.2.one_le (Finset.mem_Ico.mp hq'.1).2
        obtain ⟨jr, hjr, hr1, hr2⟩ := exists_unique_bucketEdge hX1N hM1 hr'.2.one_le (Finset.mem_Ico.mp hr'.1).2
        obtain ⟨js, hjs, hs1, hs2⟩ := exists_unique_bucketEdge hX1N hM1 hs'.2.one_le (Finset.mem_Ico.mp hs'.1).2
        exact ⟨(((jp, jq), jr), js), ⟨⟨⟨hjp, hjq⟩, hjr⟩, hjs⟩, ht, mem_primeBucket.mpr ⟨hp1, hp2, hp'.2⟩,
          mem_primeBucket.mpr ⟨hq1, hq2, hq'.2⟩, mem_primeBucket.mpr ⟨hr1, hr2, hr'.2⟩, mem_primeBucket.mpr ⟨hs1, hs2, hs'.2⟩⟩
      · rintro ⟨_, _, ht, _, _, _, _⟩; exact ht
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun, box4]
      rw [Finset.disjoint_left]; intro t ht₁ ht₂
      have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
      have ej1 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.1).1, (mem_primeBucket.mp h1.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.1).1, (mem_primeBucket.mp h2.1).2.1⟩
      have ej2 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.1).1, (mem_primeBucket.mp h1.2.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.1).1, (mem_primeBucket.mp h2.2.1).2.1⟩
      have ej3 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.2.1).1, (mem_primeBucket.mp h1.2.2.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.2.1).1, (mem_primeBucket.mp h2.2.2.1).2.1⟩
      have ej4 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.2.2).1, (mem_primeBucket.mp h1.2.2.2).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.2.2).1, (mem_primeBucket.mp h2.2.2.2).2.1⟩
      rcases j₁ with ⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩; rcases j₂ with ⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩
      dsimp only at ej1 ej2 ej3 ej4; subst ej1; subst ej2; subst ej3; subst ej4; exact hne rfl
  rw [hpart_T, sum_split_pred J4 (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)]
  have hgood_split : ∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n) =
      (∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.1.2,
          ∑ r ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ s ∈ primeBucket (cfg.radix ^ k) M j.2,
            ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r * s) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
              cfg.weight k (p * q * r * s * n)) +
      (∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
            siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_g : isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2 := (Finset.mem_filter.mp hj).2
    have hbox_eq : box4 j = (((primeBucket (cfg.radix ^ k) M j.1.1.1 ×ˢ primeBucket (cfg.radix ^ k) M j.1.1.2) ×ˢ
        primeBucket (cfg.radix ^ k) M j.1.2) ×ˢ primeBucket (cfg.radix ^ k) M j.2).image (fun y => (y.1.1.1, y.1.1.2, y.1.2, y.2)) := by
      ext ⟨p, q, r, s⟩
      simp only [box4, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hp, hq, hr, hs⟩; exact ⟨⟨⟨⟨p, q⟩, r⟩, s⟩, ⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨⟨⟨p', q'⟩, r'⟩, s'⟩, ⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨(hT4_iff (p', q', r', s')).mpr (mem_term4sum_of_isGood4 (hCX ▸ hX1N) hM1 hz2_sq hj_g
          (hCX ▸ hp) (hCX ▸ hq) (hCX ▸ hr) (hCX ▸ hs)), hp, hq, hr, hs⟩
    have hsum_box : ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n) =
        ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.1.2,
          ∑ r ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ s ∈ primeBucket (cfg.radix ^ k) M j.2,
            ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r * s) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
              cfg.weight k (p * q * r * s * n) := by
      rw [hbox_eq, Finset.sum_image (fun a _ b _ h => by
        rcases a with ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩; rcases b with ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl),
        Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [← hsum_box, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hts := mem_primeBucket.mp (Finset.mem_filter.mp ht).2.2.2.2
    have hsub_e : (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1 ⊆
        (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1 :=
      Finset.erase_subset_erase 1 (siftSet_subset_of_le hts.2.1.le)
    have heq_sd : ((siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1) \
          ((siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1) =
        (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
          siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1 := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [← Finset.sum_sdiff hsub_e, heq_sd, add_comm]
  rw [hgood_split]
  have hgood_off_bd : |∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
        ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.1.2,
          ∑ r ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ s ∈ primeBucket (cfg.radix ^ k) M j.2,
            ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r * s) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
              cfg.weight k (p * q * r * s * n)| ≤ (ε / 10) * (cfg.mass k / (k : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard_le : ((J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)).card : ℝ) ≤ (M : ℝ) ^ 4 := by
      have h1 : (J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)).card ≤ J4.card := Finset.card_filter_le _ _
      have h2 : J4.card = M * M * M * M := by simp [J4]
      exact_mod_cast (show (J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)).card ≤ M ^ 4 by
        have h4 : M ^ 4 = M * M * M * M := by ring
        rw [h4]; exact h1.trans h2.le)
    calc ∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
          |∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.1.2,
            ∑ r ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ s ∈ primeBucket (cfg.radix ^ k) M j.2,
              ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r * s) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
                cfg.weight k (p * q * r * s * n)|
        ≤ ∑ _j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2), ε_box * (cfg.mass k / (k : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_filter.mp hj
          rcases Finset.mem_product.mp hj'.1 with ⟨hjpqr, hjs⟩
          rcases Finset.mem_product.mp hjpqr with ⟨hjpq, hjr⟩
          rcases Finset.mem_product.mp hjpq with ⟨hjp, hjq⟩
          exact term4sum_good_box_le cfg hCX hM1 (Finset.mem_range.mp hjp) (Finset.mem_range.mp hjq)
            (Finset.mem_range.mp hjr) (Finset.mem_range.mp hjs)
            hz1_2500 hz1_20 hz2_lo hz3_hi hz5_lo hz6_hi hsum_inv hj'.2 (hK_tII k hk_tII)
      _ = ((J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2)).card : ℝ) * (ε_box * (cfg.mass k / (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ 4 * (ε_box * (cfg.mass k / (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity) (div_nonneg (cfg.pos k).le (Nat.cast_nonneg k)))
      _ = (ε / 10) * (cfg.mass k / (k : ℝ)) := by dsimp [ε_box]; field_simp [hMpos.ne']
  set B_pair : ℝ := (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) *
      (cfg.mass k / (k : ℝ))
  have hB_pair_le := hK_pair k hk_pair D_max C.z₁ hD_max hz1_2500
  set B_strip : ℝ := 128 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) *
      (6000 * (10 * δ + 1 / (M : ℝ)) + 6000 / (k : ℝ)) + 240 * cfg.mass k / (k : ℝ) ^ 3
  have hk_big : (10 : ℝ) ^ 26 * (M : ℝ) / ε ≤ (k : ℝ) := by
    have h1 : (K_k2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_k2
    have h2 : (10 : ℝ) ^ 26 * (M : ℝ) / ε ≤ (K_k2 : ℝ) := by
      dsimp [K_k2]; push_cast; linarith [Nat.le_ceil ((10 : ℝ) ^ 26 * (M : ℝ) / ε)]
    linarith
  obtain ⟨hB_pair_small, hB_strip_small⟩ := term4sum_B_small cfg hε hM1 (by omega : 1 ≤ k) hM_eps hk_big
  have hgood_diag_bd := term4sum_good_diag_bd cfg (idx := idx) hCX hM10000 hX_100 hgap hz1_lo hz1_20 hle_Dmax T4
    (fun t ht => let h := hT4_P t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
    hB_pair_le
  have hstrip_mono : ∀ (a b c_exp : ℝ), a ≤ 128 → b ≤ 240 → 0 ≤ a → 0 ≤ b → 0 ≤ c_exp → c_exp ≤ 10 * δ →
      a * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        b * cfg.mass k / (k : ℝ) ^ 3 ≤ B_strip := by
    intro a b c_exp ha hb hann hbnn hc hc10
    have h1 : a * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) ≤ 128 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have h2 : a * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) ≤
        128 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (10 * δ + 1 / (M : ℝ)) + 6000 / (k : ℝ)) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h3 : b * cfg.mass k / (k : ℝ) ^ 3 ≤ 240 * cfg.mass k / (k : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
    dsimp [B_strip]; linarith
  have hbad_bd := term4sum_bad_bd cfg (idx := idx) hCX hM10000 hX_100 hgap hz1_lo hz1_20 hz2_hi hz3_hi hz5_hi hz6_hi
    hle_Dmax (by positivity : 0 ≤ B_strip) T4 (fun t ht => (hT4_iff t).mp ht)
    (fun t ht => let h := hT4_P t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
    hB_pair_le
    (fun lo hi ce hlo hlh hc hc10 hhi =>
      (strip_1prime_brun_le cfg C.hz₁ hz1_X hlo hlh hc hD_max hz1_20 hgap hhi (hK_pin k hk_pin)).trans
        (hstrip_mono 2 40 ce (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc10))
    (fun lo hi ce hc hc10 hlh =>
      (strip_2prime_brun_le cfg lo hi C.hz₁ hz1_X hc hD_max hz1_20 hgap hsum_inv hlh (hK_pin k hk_pin)).trans
        (hstrip_mono 8 40 ce (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc10))
    (fun lo hi ce hc hc10 hlh =>
      (strip_3prime_brun_le cfg lo hi C.hz₁ hz1_X hc hD_max hz1_20 hgap hsum_inv hlh (hK_pin k hk_pin)).trans
        (hstrip_mono 32 80 ce (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc10))
    (fun lo hi ce hc hc10 hlh =>
      (strip_4prime_brun_le cfg lo hi C.hz₁ hz1_X hc hD_max hz1_20 hgap hsum_inv hlh (hK_pin k hk_pin)).trans
        (hstrip_mono 128 240 ce le_rfl le_rfl (by norm_num) (by norm_num) hc hc10))
  have htri : ∀ (a b c d : ℝ), |a + (b + c + d)| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    linarith [abs_add_le a (b + c + d), abs_add_le (b + c) d, abs_add_le b c]
  have hMassDiv_nonneg : 0 ≤ cfg.mass k / (k : ℝ) := div_nonneg (cfg.pos k).le (Nat.cast_nonneg k)
  have hfin := htri
    (∑ t ∈ T4, cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2))
    (∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
      ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.1.2,
        ∑ r ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ s ∈ primeBucket (cfg.radix ^ k) M j.2,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r * s) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
            cfg.weight k (p * q * r * s * n))
    (∑ j ∈ J4.filter (fun j => isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
      ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2 \
          siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n))
    (∑ j ∈ J4.filter (fun j => ¬ isGood4 idx C M j.1.1.1 j.1.1.2 j.1.2 j.2),
      ∑ t ∈ box4 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) t.2.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * n))
  linarith [hfin, hn1_bd, hgood_off_bd, hgood_diag_bd, hbad_bd, hB_pair_small, hB_strip_small,
    mul_nonneg hε.le hMassDiv_nonneg]

theorem eventually_harmanTypeIISum_le (cfg : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ cfg.radix ^ k),
      let C := maynardDecimalCutoffs (cfg.radix ^ k) hX
      |harmanTypeIISum C (cfg.weight k)| ≤
        ε * (cfg.mass k / (k : ℝ)) := by
  have hε7 : 0 < ε / 7 := by positivity
  obtain ⟨K₁, hK₁500, hK₁⟩ := eventually_harmanTypeII_term1_le cfg hε7
  obtain ⟨K₂, _, hK₂⟩ := eventually_harmanTypeII_pair_le cfg false hε7
  obtain ⟨K₃, _, hK₃⟩ := eventually_harmanTypeII_pair_le cfg true hε7
  obtain ⟨K₄, _, hK₄⟩ := eventually_harmanTypeII_term4_le cfg hε7
  obtain ⟨K₅, _, hK₅⟩ := eventually_harmanTypeII_4sum_le cfg ⟨0, by norm_num⟩ hε7
  obtain ⟨K₆, _, hK₆⟩ := eventually_harmanTypeII_4sum_le cfg ⟨1, by norm_num⟩ hε7
  obtain ⟨K₇, _, hK₇⟩ := eventually_harmanTypeII_4sum_le cfg ⟨2, by norm_num⟩ hε7
  set K_all := max (max (max K₁ K₂) (max K₃ K₄)) (max (max K₅ K₆) K₇)
  refine ⟨K_all, le_trans hK₁500 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun k hk hX => ?_⟩
  have h1 := hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)) hX
  have h2 := hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)) hX
  have h3 := hK₃ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)) hX
  have h4 := hK₄ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)) hX
  have h5 := hK₅ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)) hX
  have h6 := hK₆ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)) hX
  have h7 := hK₇ k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)) hX
  dsimp only [base4Set] at h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [↓reduceIte, Bool.false_eq_true] at h2 h3
  unfold harmanTypeIISum
  have htri7 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ),
      |-a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| := fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ => by
    have t1 := abs_add_le (-a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇
    have t2 := abs_add_le (-a₁ + a₂ + a₃ + a₄ + a₅) a₆
    have t3 := abs_add_le (-a₁ + a₂ + a₃ + a₄) a₅
    have t4 := abs_add_le (-a₁ + a₂ + a₃) a₄
    have t5 := abs_add_le (-a₁ + a₂) a₃
    have t6 := abs_add_le (-a₁) a₂
    rw [abs_neg] at t6
    linarith
  have hsum := htri7
    (∑ p ∈ primeIco (maynardDecimalCutoffs (cfg.radix ^ k) hX).z₂ (maynardDecimalCutoffs (cfg.radix ^ k) hX).z₃,
      siftSum (cfg.weight k) (maynardDecimalCutoffs (cfg.radix ^ k) hX).X p p)
    (∑ x ∈ (pairSet (maynardDecimalCutoffs (cfg.radix ^ k) hX) (maynardDecimalCutoffs (cfg.radix ^ k) hX).z₁
        (maynardDecimalCutoffs (cfg.radix ^ k) hX).z₂).filter (fun x =>
          x.1 * x.2 * x.2 < (maynardDecimalCutoffs (cfg.radix ^ k) hX).X ∧ inTypeII (maynardDecimalCutoffs (cfg.radix ^ k) hX) (x.1 * x.2)),
      siftSum (cfg.weight k) (maynardDecimalCutoffs (cfg.radix ^ k) hX).X (x.1 * x.2) x.2)
    (∑ x ∈ (pairSet (maynardDecimalCutoffs (cfg.radix ^ k) hX) (maynardDecimalCutoffs (cfg.radix ^ k) hX).z₃
        (maynardDecimalCutoffs (cfg.radix ^ k) hX).z₄).filter (fun x =>
          x.1 * x.2 * x.2 < (maynardDecimalCutoffs (cfg.radix ^ k) hX).X ∧ inTypeII (maynardDecimalCutoffs (cfg.radix ^ k) hX) (x.1 * x.2)),
      siftSum (cfg.weight k) (maynardDecimalCutoffs (cfg.radix ^ k) hX).X (x.1 * x.2) x.2)
    (∑ x ∈ reg2 (maynardDecimalCutoffs (cfg.radix ^ k) hX),
      ∑ r ∈ (primeIco x.2 (Nat.sqrt ((maynardDecimalCutoffs (cfg.radix ^ k) hX).X / (x.1 * x.2)) + 1)).filter
        (fun r => ¬ noTypeII3 (maynardDecimalCutoffs (cfg.radix ^ k) hX) x.1 x.2 r),
        siftSum (cfg.weight k) (maynardDecimalCutoffs (cfg.radix ^ k) hX).X (x.1 * x.2 * r) r)
    (harmanTypeII4Sum (maynardDecimalCutoffs (cfg.radix ^ k) hX) (reg5Base (maynardDecimalCutoffs (cfg.radix ^ k) hX)) (cfg.weight k))
    (harmanTypeII4Sum (maynardDecimalCutoffs (cfg.radix ^ k) hX) (reg6Base (maynardDecimalCutoffs (cfg.radix ^ k) hX)) (cfg.weight k))
    (harmanTypeII4Sum (maynardDecimalCutoffs (cfg.radix ^ k) hX) (reg9Base (maynardDecimalCutoffs (cfg.radix ^ k) hX)) (cfg.weight k))
  linarith

end Term4SumMain

end LargeBaseDigits.Sieving
