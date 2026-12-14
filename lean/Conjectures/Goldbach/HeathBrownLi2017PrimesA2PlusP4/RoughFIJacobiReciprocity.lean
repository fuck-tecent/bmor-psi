import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiSpin

/-!
# Exact 2-adic Factorization and Quadratic Reciprocity Swap

This module establishes the two exact algebraic identities on primary primitive Gaussian
integer pairs `(w₁, w₂)` powering both the Dispersion Type I extension (up to `X^(74/100)`)
and the Spin Type II bilinear bounds:

1. **Exact mod-8 factorization (`sqRoots_two_pow_card_eq_c8`)**:
   For every primary primitive pair `(w₁, w₂)` with `detIm w₁ w₂ ≠ 0`,
   `((sqRoots (2 ^ (e + 1)) (canonicalLam2 w₁ w₂)).card : ℝ)` equals the exact mod-8 sum
   `∑ z₈ ∈ z8EvenOdd, [Im(w₁ z₈) ≡ 1 mod 8] * [Im(w₂ z₈) ≡ 1 mod 8]`, which is `4` when
   `w₁.re ≡ w₂.re (mod 8)` and `w₁.im ≡ w₂.im (mod 4)`, and `0` otherwise.

2. **Exact Quadratic Reciprocity Swap (`jacobiSym_canonicalLam2_qOdd`, `jacobiSym_canonicalLam2_swap`)**:
   Whenever `w₁.re ≡ w₂.re (mod 8)`, for arbitrary `gcd(w₁.re, w₂.re)` and `d * r = q_odd`:
   `jacobiSym (canonicalLam2 w₁ w₂) d = quadrantSpinSign w₁ w₂ * gSpin w₁ * gSpin w₂ * jacobiSym (canonicalLam2 w₁ w₂) r`
   whenever `0 < dotRe w₁ w₂`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section TwoAdicFactorization

/-- The 16 residue classes `(x, y) ∈ (ZMod 8)²` with `x` even and `y` odd. -/
def z8EvenOdd : Finset (ZMod 8 × ZMod 8) :=
  (Finset.univ : Finset (ZMod 8 × ZMod 8)).filter (fun z => z.1.val % 2 = 0 ∧ z.2.val % 2 = 1)

/-- The congruence `Im(w * z₈) ≡ 1 (mod 8)`, i.e. `w.im * x + w.re * y ≡ 1 (mod 8)`. -/
def imMod8Pred (w : GaussianInt) (z : ZMod 8 × ZMod 8) : Prop :=
  (w.im : ZMod 8) * z.1 + (w.re : ZMod 8) * z.2 = 1

instance (w : GaussianInt) (z : ZMod 8 × ZMod 8) : Decidable (imMod8Pred w z) :=
  inferInstanceAs (Decidable ((w.im : ZMod 8) * z.1 + (w.re : ZMod 8) * z.2 = 1))

private lemma c8_zmod_check :
    ∀ (a₁ b₁ a₂ b₂ : ZMod 8),
      a₁.val % 2 = 1 → b₁.val % 2 = 0 → (a₁ + b₁).val % 4 = 1 →
      a₂.val % 2 = 1 → b₂.val % 2 = 0 → (a₂ + b₂).val % 4 = 1 →
      (z8EvenOdd.filter (fun z => b₁ * z.1 + a₁ * z.2 = 1 ∧ b₂ * z.1 + a₂ * z.2 = 1)).card =
        if a₁ = a₂ ∧ b₁.val % 4 = b₂.val % 4 then 4 else 0 := by
  decide

private lemma intCast_zmod8_val (n : ℤ) : ((n : ZMod 8).val : ℤ) = n % 8 := by
  have h1 : (n : ZMod 8) = ((n % 8).toNat : ZMod 8) := by
    have hnn : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
    have hto : ((n % 8).toNat : ℤ) = n % 8 := Int.toNat_of_nonneg hnn
    calc (n : ZMod 8) = ((n % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod n 8).symm
      _ = (((n % 8).toNat : ℤ) : ZMod 8) := by rw [hto]
      _ = ((n % 8).toNat : ZMod 8) := Int.cast_natCast _
  have hlt : (n % 8).toNat < 8 := by
    have hnn : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
    have hltz : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
    omega
  rw [h1, ZMod.val_natCast_of_lt hlt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num))

private lemma primary_zmod8_conds {w : GaussianInt} (hpri : IsPrimary w) :
    (w.re : ZMod 8).val % 2 = 1 ∧
    (w.im : ZMod 8).val % 2 = 0 ∧
    ((w.re : ZMod 8) + (w.im : ZMod 8)).val % 4 = 1 := by
  rcases hpri with ⟨hre, him, hsum⟩
  have hr : ((w.re : ZMod 8).val : ℤ) = w.re % 8 := intCast_zmod8_val w.re
  have hi : ((w.im : ZMod 8).val : ℤ) = w.im % 8 := intCast_zmod8_val w.im
  have hs : (((w.re : ZMod 8) + (w.im : ZMod 8)).val : ℤ) = (w.re + w.im) % 8 := by
    rw [← Int.cast_add]; exact intCast_zmod8_val (w.re + w.im)
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Exact mod-8 count for primary Gaussian integers `(w₁, w₂)`. -/
theorem c8_count_primary {w₁ w₂ : GaussianInt} (hpri₁ : IsPrimary w₁) (hpri₂ : IsPrimary w₂) :
    (∑ z ∈ z8EvenOdd,
      (if imMod8Pred w₁ z then (1 : ℝ) else 0) * (if imMod8Pred w₂ z then (1 : ℝ) else 0)) =
      if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 then (4 : ℝ) else 0 := by
  have hc1 := primary_zmod8_conds hpri₁
  have hc2 := primary_zmod8_conds hpri₂
  have hcard := c8_zmod_check (w₁.re : ZMod 8) (w₁.im : ZMod 8) (w₂.re : ZMod 8) (w₂.im : ZMod 8)
    hc1.1 hc1.2.1 hc1.2.2 hc2.1 hc2.2.1 hc2.2.2
  have hsum_card : (∑ z ∈ z8EvenOdd,
      (if imMod8Pred w₁ z then (1 : ℝ) else 0) * (if imMod8Pred w₂ z then (1 : ℝ) else 0)) =
      ((z8EvenOdd.filter (fun z =>
        (w₁.im : ZMod 8) * z.1 + (w₁.re : ZMod 8) * z.2 = 1 ∧
        (w₂.im : ZMod 8) * z.1 + (w₂.re : ZMod 8) * z.2 = 1)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold imMod8Pred
    by_cases h1 : (w₁.im : ZMod 8) * z.1 + (w₁.re : ZMod 8) * z.2 = 1 <;>
    by_cases h2 : (w₂.im : ZMod 8) * z.1 + (w₂.re : ZMod 8) * z.2 = 1 <;>
    simp [h1, h2]
  rw [hsum_card, hcard]
  have hmod4_iff : (w₁.im : ZMod 8).val % 4 = (w₂.im : ZMod 8).val % 4 ↔ w₁.im % 4 = w₂.im % 4 := by
    have h1 := intCast_zmod8_val w₁.im
    have h2 := intCast_zmod8_val w₂.im
    omega
  by_cases hcond : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4
  · have hcond' : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ (w₁.im : ZMod 8).val % 4 = (w₂.im : ZMod 8).val % 4 :=
      ⟨hcond.1, hmod4_iff.mpr hcond.2⟩
    simp [hcond, hcond']
  · have hcond' : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ (w₁.im : ZMod 8).val % 4 = (w₂.im : ZMod 8).val % 4) :=
      fun h => hcond ⟨h.1, hmod4_iff.mp h.2⟩
    simp [hcond, hcond']

private lemma detIm_even_of_primary {w₁ w₂ : GaussianInt} (hpri₁ : IsPrimary w₁) (hpri₂ : IsPrimary w₂) :
    (2 : ℤ) ∣ detIm w₁ w₂ := by
  rcases hpri₁ with ⟨_, him1, _⟩
  rcases hpri₂ with ⟨_, him2, _⟩
  unfold detIm
  have h1 : (2 : ℤ) ∣ w₁.im := Int.dvd_of_emod_eq_zero him1
  have h2 : (2 : ℤ) ∣ w₂.im := Int.dvd_of_emod_eq_zero him2
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma detIm_mod4_eq_sub_im {w₁ w₂ : GaussianInt} (hpri₁ : IsPrimary w₁) (hpri₂ : IsPrimary w₂) :
    (4 : ℤ) ∣ detIm w₁ w₂ ↔ w₁.im % 4 = w₂.im % 4 := by
  rcases hpri₁ with ⟨_, _, hs1⟩
  rcases hpri₂ with ⟨_, _, hs2⟩
  unfold detIm
  have h1 : w₁.im * w₂.re - w₁.re * w₂.im ≡ w₁.im * (1 - w₂.im) - (1 - w₁.im) * w₂.im [ZMOD 4] := by
    have hr1 : w₁.re ≡ 1 - w₁.im [ZMOD 4] := by rw [Int.ModEq]; omega
    have hr2 : w₂.re ≡ 1 - w₂.im [ZMOD 4] := by rw [Int.ModEq]; omega
    exact (hr2.mul_left w₁.im).sub (hr1.mul_right w₂.im)
  have hsimp : w₁.im * (1 - w₂.im) - (1 - w₁.im) * w₂.im = w₁.im - w₂.im := by ring
  rw [hsimp, Int.ModEq] at h1
  constructor
  · intro hdvd
    have h0 : (w₁.im * w₂.re - w₁.re * w₂.im) % 4 = 0 := Int.emod_eq_zero_of_dvd hdvd
    omega
  · intro heq
    exact Int.dvd_of_emod_eq_zero (by omega)

/-- **Exact 2-adic factorization**: for any primary primitive `w₁, w₂` with `detIm w₁ w₂ ≠ 0`,
`q = |detIm w₁ w₂|`, `e = q.factorization 2`, `lam₂ = canonicalLam2 w₁ w₂`,
`((sqRoots (2 ^ (e + 1)) lam₂).card : ℝ)` equals the mod-8 factorized sum over `z8EvenOdd`. -/
theorem sqRoots_two_pow_card_eq_c8 {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let e := q.factorization 2
    let lam₂ := canonicalLam2 w₁ w₂
    ((sqRoots (2 ^ (e + 1)) lam₂).card : ℝ) =
      ∑ z ∈ z8EvenOdd,
        (if imMod8Pred w₁ z then (1 : ℝ) else 0) * (if imMod8Pred w₂ z then (1 : ℝ) else 0) := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set e := q.factorization 2
  set lam₂ := canonicalLam2 w₁ w₂
  have hpri₁ : IsPrimary w₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
  have hpri₂ : IsPrimary w₂ := (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.1
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet
  dsimp only at hsp
  have hq_pos : 0 < q := by omega
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h2_dvd_q : 2 ∣ q := Int.natCast_dvd.mp (detIm_even_of_primary hpri₁ hpri₂)
  have he_ge1 : 1 ≤ e :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq_ne).mp h2_dvd_q
  have hcop_lam_q : Nat.Coprime lam₂ q := hsp.2.2.2.1
  have hodd_lam : Odd lam₂ := Nat.coprime_two_right.mp (hcop_lam_q.coprime_dvd_right h2_dvd_q)
  have hcong := hsp.2.2.2.2
  rw [sqRoots_two_pow_card hodd_lam, c8_count_primary hpri₁ hpri₂]
  have h4_iff : 4 ∣ q ↔ w₁.im % 4 = w₂.im % 4 := by
    rw [← detIm_mod4_eq_sub_im hpri₁ hpri₂]
    exact Int.natCast_dvd.symm
  have he_ge2_iff : 2 ≤ e ↔ 4 ∣ q := by
    have h22 : 2 ^ 2 = 4 := by norm_num
    rw [← h22, Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq_ne]
  by_cases him4 : w₁.im % 4 = w₂.im % 4
  · have h4q : 4 ∣ q := h4_iff.mpr him4
    have he2 : 2 ≤ e := he_ge2_iff.mpr h4q
    have h8_2q : (8 : ℤ) ∣ ((2 * q : ℕ) : ℤ) := by
      rcases h4q with ⟨t, ht⟩
      refine ⟨(t : ℤ), ?_⟩; push_cast [ht]; ring
    have h8_re : (8 : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) := dvd_trans h8_2q hcong.2.1
    have hre8_iff : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ↔ lam₂ % 8 = 1 := by
      have hmod8 : (w₂.re : ZMod 8) = ((lam₂ : ℤ) : ZMod 8) * (w₁.re : ZMod 8) := by
        have h0 : ((w₂.re - (lam₂ : ℤ) * w₁.re : ℤ) : ZMod 8) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8_re
        push_cast at h0
        exact sub_eq_zero.mp h0
      have hu : IsUnit (w₁.re : ZMod 8) := by
        have hodd1 : (w₁.re : ZMod 8).val % 2 = 1 := (primary_zmod8_conds hpri₁).1
        have hcop8 : Nat.Coprime (w₁.re : ZMod 8).val 8 := by
          have : Nat.Coprime (w₁.re : ZMod 8).val 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd1)
          have h8 : 8 = 2 ^ 3 := by norm_num
          rw [h8]; exact this.pow_right 3
        have hu' : IsUnit (((w₁.re : ZMod 8).val : ℕ) : ZMod 8) := (ZMod.isUnit_iff_coprime _ 8).mpr hcop8
        simpa [ZMod.natCast_zmod_val] using hu'
      constructor
      · intro hre_eq
        have h1 : (1 : ZMod 8) * (w₁.re : ZMod 8) = ((lam₂ : ℤ) : ZMod 8) * (w₁.re : ZMod 8) :=
          calc (1 : ZMod 8) * (w₁.re : ZMod 8) = (w₁.re : ZMod 8) := one_mul _
            _ = (w₂.re : ZMod 8) := hre_eq
            _ = ((lam₂ : ℤ) : ZMod 8) * (w₁.re : ZMod 8) := hmod8
        have hlam_z : ((lam₂ : ℕ) : ZMod 8) = 1 := by
          have := hu.mul_right_cancel h1
          simpa using this.symm
        have hval := congrArg ZMod.val hlam_z
        have hval1 : (1 : ZMod 8).val = 1 := by decide
        rw [ZMod.val_natCast, hval1] at hval
        exact hval
      · intro hlam1
        have hlam_z : ((lam₂ : ℤ) : ZMod 8) = 1 := by
          rw [Int.cast_natCast, ← ZMod.natCast_mod lam₂ 8, hlam1]; norm_num
        rw [hmod8, hlam_z, one_mul]
    have hlhs : (∑ j : Fin 4, twoPartWeight e j * chi2 j lam₂) =
        if lam₂ % 8 = 1 then (4 : ℝ) else 0 := by
      have he_eq : e = (e - 2) + 2 := by omega
      rw [he_eq, Fin.sum_univ_four]
      have hmod8 : lam₂ % 8 = 1 ∨ lam₂ % 8 = 3 ∨ lam₂ % 8 = 5 ∨ lam₂ % 8 = 7 := by
        rcases hodd_lam with ⟨k, hk⟩; omega
      rcases hmod8 with h | h | h | h
      · have h4 : lam₂ % 4 = 1 := by omega
        simp [twoPartWeight, chi2, h, h4]; norm_num
      · have h4 : lam₂ % 4 = 3 := by omega
        simp [twoPartWeight, chi2, h, h4]
      · have h4 : lam₂ % 4 = 1 := by omega
        simp [twoPartWeight, chi2, h, h4]
      · have h4 : lam₂ % 4 = 3 := by omega
        simp [twoPartWeight, chi2, h, h4]
    rw [hlhs]
    by_cases hre : (w₁.re : ZMod 8) = (w₂.re : ZMod 8)
    · have hl1 := hre8_iff.mp hre
      simp [him4, hre, hl1]
    · have hl1 : lam₂ % 8 ≠ 1 := fun h => hre (hre8_iff.mpr h)
      simp [him4, hre, hl1]
  · have hnot4 : ¬ (4 ∣ q) := fun h => him4 (h4_iff.mp h)
    have he_eq1 : e = 1 := by
      have hlt : ¬ (2 ≤ e) := fun h => hnot4 (he_ge2_iff.mp h)
      omega
    have h4_2q : (4 : ℤ) ∣ ((2 * q : ℕ) : ℤ) := by
      rcases h2_dvd_q with ⟨t, ht⟩
      refine ⟨(t : ℤ), ?_⟩; push_cast [ht]; ring
    have h4_re : (4 : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) := dvd_trans h4_2q hcong.2.1
    have hlam_mod4 : lam₂ % 4 = 3 := by
      rcases hpri₁ with ⟨hr1, hi1, hs1⟩
      rcases hpri₂ with ⟨hr2, hi2, hs2⟩
      have h4m : (w₂.re - (lam₂ : ℤ) * w₁.re) % 4 = 0 := Int.emod_eq_zero_of_dvd h4_re
      rcases hodd_lam with ⟨k, hk⟩
      have hre_diff : (w₂.re + w₁.re) % 4 = 0 := by omega
      have hprod : ((lam₂ + 1 : ℤ) * w₁.re) % 4 = 0 := by
        have : (lam₂ + 1 : ℤ) * w₁.re = (w₂.re + w₁.re) - (w₂.re - (lam₂ : ℤ) * w₁.re) := by ring
        rw [this]; omega
      have hmod2_1 : (lam₂ % 4 = 1) ∨ (lam₂ % 4 = 3) := by omega
      rcases hmod2_1 with h1 | h3
      · exfalso
        have hlam_eq : (lam₂ : ℤ) = 4 * ((lam₂ / 4 : ℕ) : ℤ) + 1 := by omega
        have h2w : (2 * w₁.re) % 4 = 0 := by
          have : (lam₂ + 1 : ℤ) * w₁.re = 2 * w₁.re + 4 * (((lam₂ / 4 : ℕ) : ℤ) * w₁.re) := by
            rw [hlam_eq]; ring
          rw [this, Int.add_mul_emod_self_left] at hprod
          exact hprod
        omega
      · exact h3
    have hlhs : (∑ j : Fin 4, twoPartWeight e j * chi2 j lam₂) = 0 := by
      rw [he_eq1, Fin.sum_univ_four]
      have hmod8 : lam₂ % 8 = 3 ∨ lam₂ % 8 = 7 := by omega
      rcases hmod8 with h | h <;> simp [twoPartWeight, chi2, h, hlam_mod4]
    rw [hlhs]
    simp [him4]

end TwoAdicFactorization

section QuadraticReciprocitySwap

/-- Sign factor in the exact quadratic reciprocity swap for `(canonicalLam2 w₁ w₂ / q_odd)`.
Note: `detIm w₁ w₂ = w₁.im * w₂.re - w₁.re * w₂.im = -(a₁ b₂ - b₁ a₂)`. -/
def quadRecipSign (w₁ w₂ : GaussianInt) : ℤ :=
  if (0 < w₁.re ↔ 0 < w₂.re) then 1
  else (if 0 < w₁.re then 1 else -1) * (if 0 < detIm w₁ w₂ then -1 else 1)

/-- Pure quadrant sign factor when `0 < dotRe w₁ w₂`: independent of `detIm w₁ w₂`! -/
def quadrantSpinSign (w₁ w₂ : GaussianInt) : ℤ :=
  if (0 < w₁.re ↔ 0 < w₂.re) then 1
  else if 0 < w₁.im then 1 else -1

lemma quadRecipSign_eq_quadrantSpinSign {w₁ w₂ : GaussianInt}
    (hpri₁ : IsPrimary w₁) (hpri₂ : IsPrimary w₂)
    (hdot : 0 < dotRe w₁ w₂) :
    quadRecipSign w₁ w₂ = quadrantSpinSign w₁ w₂ := by
  unfold quadRecipSign quadrantSpinSign
  have hre1_ne : w₁.re ≠ 0 := by rcases hpri₁ with ⟨h, _, _⟩; omega
  have hre2_ne : w₂.re ≠ 0 := by rcases hpri₂ with ⟨h, _, _⟩; omega
  by_cases hsame : (0 < w₁.re ↔ 0 < w₂.re)
  · simp [hsame]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hsame), ite_eq_right_iff.mpr (fun h => absurd h hsame)]
    unfold dotRe at hdot
    unfold detIm
    have hopp : (0 < w₁.re ∧ w₂.re < 0) ∨ (w₁.re < 0 ∧ 0 < w₂.re) := by omega
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hprod_neg : w₁.re * w₂.re < 0 := mul_neg_of_pos_of_neg h1 h2
      have hb_pos : 0 < w₁.im * w₂.im := by linarith
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), one_mul]
      by_cases hb1 : 0 < w₁.im
      · have hb2 : 0 < w₂.im := pos_of_mul_pos_right hb_pos hb1.le
        have hdet : ¬ (0 < w₁.im * w₂.re - w₁.re * w₂.im) := by nlinarith
        rw [ite_eq_right_iff.mpr (fun h => absurd h hdet), ite_eq_left_iff.mpr (fun h => absurd hb1 h)]
      · have hb1_neg : w₁.im < 0 := by
          have : w₁.im ≠ 0 := fun h => by rw [h, zero_mul] at hb_pos; omega
          omega
        have hb2_neg : w₂.im < 0 := by nlinarith
        have hdet : 0 < w₁.im * w₂.re - w₁.re * w₂.im := by nlinarith
        rw [ite_eq_left_iff.mpr (fun h => absurd hdet h), ite_eq_right_iff.mpr (fun h => absurd h hb1)]
    · have hprod_neg : w₁.re * w₂.re < 0 := mul_neg_of_neg_of_pos h1 h2
      have hb_pos : 0 < w₁.im * w₂.im := by linarith
      have h1not : ¬ (0 < w₁.re) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1not)]
      by_cases hb1 : 0 < w₁.im
      · have hb2 : 0 < w₂.im := pos_of_mul_pos_right hb_pos hb1.le
        have hdet : 0 < w₁.im * w₂.re - w₁.re * w₂.im := by nlinarith
        rw [ite_eq_left_iff.mpr (fun h => absurd hdet h), ite_eq_left_iff.mpr (fun h => absurd hb1 h)]; norm_num
      · have hb1_neg : w₁.im < 0 := by
          have : w₁.im ≠ 0 := fun h => by rw [h, zero_mul] at hb_pos; omega
          omega
        have hb2_neg : w₂.im < 0 := by nlinarith
        have hdet : ¬ (0 < w₁.im * w₂.re - w₁.re * w₂.im) := by nlinarith
        rw [ite_eq_right_iff.mpr (fun h => absurd h hdet), ite_eq_right_iff.mpr (fun h => absurd h hb1)]; norm_num

private lemma jacobiSym_mod_of_dvd {a b : ℤ} {n : ℕ} (hdvd : (n : ℤ) ∣ (a - b)) :
    jacobiSym a n = jacobiSym b n := by
  apply jacobiSym.mod_left'
  rcases hdvd with ⟨k, hk⟩
  have : a = b + (n : ℤ) * k := by linarith
  rw [this, Int.add_mul_emod_self_left]

private lemma jacobiSym_two_pow_odd {e n : ℕ} :
    jacobiSym ((2 : ℤ) ^ e) n = (jacobiSym 2 n) ^ e := by
  induction e with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, jacobiSym.mul_left, ih]

private lemma jacobiSym_neg_one_odd {n : ℕ} (hn : Odd n) :
    jacobiSym (-1 : ℤ) n = if n % 4 = 1 then 1 else -1 := by
  rw [jacobiSym.at_neg_one hn, ZMod.χ₄_nat_mod_four]
  rcases hn with ⟨k, rfl⟩
  have h1 : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
  rcases h1 with h | h <;> simp [h]

private lemma jacobiSym_two_odd {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [jacobiSym.at_two hn, ZMod.χ₈_nat_mod_eight]
  rcases hn with ⟨k, rfl⟩
  have h1 : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨ (2 * k + 1) % 8 = 5 ∨ (2 * k + 1) % 8 = 7 := by omega
  rcases h1 with h | h | h | h <;> simp [h]

private lemma jacobiSym_reciprocity_int_odd {a : ℤ} {n : ℕ}
    (ha_odd : Odd a.natAbs) (hn_odd : Odd n) :
    jacobiSym a n =
      (if 0 < a then (1 : ℤ) else if n % 4 = 1 then 1 else -1) *
      (if a.natAbs % 4 = 3 ∧ n % 4 = 3 then (-1 : ℤ) else 1) *
      jacobiSym (n : ℤ) a.natAbs := by
  have hqr : jacobiSym (a.natAbs : ℤ) n =
      (if a.natAbs % 4 = 3 ∧ n % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (n : ℤ) a.natAbs := by
    by_cases h3 : a.natAbs % 4 = 3 ∧ n % 4 = 3
    · rw [ite_eq_left_iff.mpr (fun h => absurd h3 h)]
      have hrec := jacobiSym.quadratic_reciprocity_three_mod_four h3.1 h3.2
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h3), one_mul]
      have ha13 : a.natAbs % 4 = 1 ∨ a.natAbs % 4 = 3 := by rcases ha_odd with ⟨k, hk⟩; omega
      have hn13 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn_odd with ⟨k, hk⟩; omega
      rcases ha13 with ha1 | ha3
      · exact jacobiSym.quadratic_reciprocity_one_mod_four ha1 hn_odd
      · rcases hn13 with hn1 | hn3
        · exact (jacobiSym.quadratic_reciprocity_one_mod_four hn1 ha_odd).symm
        · exact absurd ⟨ha3, hn3⟩ h3
  by_cases ha_pos : 0 < a
  · rw [ite_eq_left_iff.mpr (fun h => absurd ha_pos h), one_mul]
    have ha_eq : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha_pos.le).symm
    conv_lhs => rw [ha_eq]
    exact hqr
  · have ha_ne : a ≠ 0 := by intro h0; rw [h0] at ha_odd; simp at ha_odd
    have ha_neg : a < 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h ha_pos)]
    have ha_eq : a = (-1 : ℤ) * (a.natAbs : ℤ) := by
      have : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha_neg.le
      linarith
    conv_lhs => rw [ha_eq]
    rw [jacobiSym.mul_left, jacobiSym_neg_one_odd hn_odd, hqr, mul_assoc]

private lemma qr_sign_table :
    ∀ (p1 p2 pΔ b1 b2 bq : Bool),
      ((p1 == p2) → (b1 == b2)) →
      ((!(p1 == p2)) → (b1 != b2)) →
      (if p1 then (1 : ℤ) else if bq then 1 else -1) *
      (if !b1 && !bq then -1 else 1) *
      (if pΔ then (if b1 then 1 else -1) else 1) *
      ((if p2 then 1 else if b1 then 1 else -1) * (if !b2 && !b1 then -1 else 1)) *
      (if p2 then 1 else if bq then 1 else -1) *
      (if !b2 && !bq then -1 else 1) *
      (if pΔ then 1 else if b2 then 1 else -1) *
      (if p1 then 1 else if b2 then 1 else -1) =
      if (p1 == p2) then 1 else (if p1 then 1 else -1) * (if pΔ then 1 else -1) := by
  decide

/-- Coprime case of the quadratic reciprocity swap (`gcd(a₁', a₂') = 1`).
Here `Δ = a₁ * b₂ - b₁ * a₂`. -/
private lemma jacobiSym_re_prod_coprime_swap {a₁ b₁ a₂ b₂ : ℤ} {e q_odd : ℕ}
    (ha₁_odd : Odd a₁.natAbs) (ha₂_odd : Odd a₂.natAbs)
    (hmod8 : (a₁ : ZMod 8) = (a₂ : ZMod 8))
    (hcop_a : Nat.Coprime a₁.natAbs a₂.natAbs)
    (hq_odd : Odd q_odd)
    (hΔ_eq : (a₁ * b₂ - b₁ * a₂).natAbs = 2 ^ e * q_odd) :
    jacobiSym (a₁ * a₂) q_odd =
      (if (0 < a₁ ↔ 0 < a₂) then (1 : ℤ)
        else (if 0 < a₁ then 1 else -1) * (if 0 < a₁ * b₂ - b₁ * a₂ then 1 else -1)) *
      jacobiSym b₁ a₁.natAbs * jacobiSym b₂ a₂.natAbs := by
  set A₁ := a₁.natAbs
  set A₂ := a₂.natAbs
  set Δ := a₁ * b₂ - b₁ * a₂
  set sgnΔ : ℤ := if 0 < Δ then 1 else -1
  have ha1_ne : a₁ ≠ 0 := by
    intro h0; have : A₁ = 0 := by dsimp only [A₁]; rw [h0]; rfl
    rw [this] at ha₁_odd; simp at ha₁_odd
  have ha2_ne : a₂ ≠ 0 := by
    intro h0; have : A₂ = 0 := by dsimp only [A₂]; rw [h0]; rfl
    rw [this] at ha₂_odd; simp at ha₂_odd
  have hΔ_sgn : Δ = sgnΔ * ((2 : ℤ) ^ e * (q_odd : ℤ)) := by
    have hnat : (Δ.natAbs : ℤ) = (2 : ℤ) ^ e * (q_odd : ℤ) := by exact_mod_cast hΔ_eq
    by_cases hpos : 0 < Δ
    · dsimp only [sgnΔ]; rw [ite_eq_left_iff.mpr (fun h => absurd hpos h), one_mul, ← hnat, Int.natAbs_of_nonneg hpos.le]
    · dsimp only [sgnΔ]; rw [ite_eq_right_iff.mpr (fun h => absurd h hpos), ← hnat, Int.ofNat_natAbs_of_nonpos (by omega : Δ ≤ 0)]; ring
  have h8_dvd : (8 : ℤ) ∣ (a₁ - a₂) := by
    have h0 : ((a₁ - a₂ : ℤ) : ZMod 8) = 0 := by push_cast; rw [hmod8, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h0
  rw [jacobiSym.mul_left, jacobiSym_reciprocity_int_odd ha₁_odd hq_odd,
    jacobiSym_reciprocity_int_odd ha₂_odd hq_odd]
  have h2_sq1 : jacobiSym ((2 : ℤ) ^ e) A₁ ^ 2 = 1 := by
    rw [jacobiSym_two_pow_odd, jacobiSym_two_odd ha₁_odd]
    split_ifs
    · norm_num
    · rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2_sq2 : jacobiSym ((2 : ℤ) ^ e) A₂ ^ 2 = 1 := by
    rw [jacobiSym_two_pow_odd, jacobiSym_two_odd ha₂_odd]
    split_ifs
    · norm_num
    · rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hqA1 : jacobiSym (q_odd : ℤ) A₁ =
      jacobiSym ((2 : ℤ) ^ e) A₁ * jacobiSym (-sgnΔ) A₁ * jacobiSym b₁ A₁ * jacobiSym a₂ A₁ := by
    have hmod : (A₁ : ℤ) ∣ ((2 : ℤ) ^ e * (q_odd : ℤ) - (-sgnΔ * b₁ * a₂)) := by
      have hmul : (2 : ℤ) ^ e * (q_odd : ℤ) = sgnΔ * Δ := by
        have hs2 : sgnΔ * sgnΔ = 1 := by dsimp only [sgnΔ]; split_ifs <;> norm_num
        calc (2 : ℤ) ^ e * (q_odd : ℤ) = (sgnΔ * sgnΔ) * ((2 : ℤ) ^ e * (q_odd : ℤ)) := by rw [hs2, one_mul]
          _ = sgnΔ * Δ := by rw [hΔ_sgn]; ring
      rw [hmul]
      have : sgnΔ * Δ - (-sgnΔ * b₁ * a₂) = a₁ * (sgnΔ * b₂) := by dsimp only [Δ]; ring
      rw [this]
      exact dvd_mul_of_dvd_left Int.natAbs_dvd_self _
    have hj := jacobiSym_mod_of_dvd hmod
    rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left] at hj
    calc jacobiSym (q_odd : ℤ) A₁
        = jacobiSym ((2 : ℤ) ^ e) A₁ ^ 2 * jacobiSym (q_odd : ℤ) A₁ := by rw [h2_sq1, one_mul]
      _ = jacobiSym ((2 : ℤ) ^ e) A₁ * (jacobiSym ((2 : ℤ) ^ e) A₁ * jacobiSym (q_odd : ℤ) A₁) := by ring
      _ = jacobiSym ((2 : ℤ) ^ e) A₁ * (jacobiSym (-sgnΔ) A₁ * jacobiSym b₁ A₁ * jacobiSym a₂ A₁) := by rw [hj]
      _ = _ := by ring
  have hqA2 : jacobiSym (q_odd : ℤ) A₂ =
      jacobiSym ((2 : ℤ) ^ e) A₂ * jacobiSym sgnΔ A₂ * jacobiSym a₁ A₂ * jacobiSym b₂ A₂ := by
    have hmod : (A₂ : ℤ) ∣ ((2 : ℤ) ^ e * (q_odd : ℤ) - (sgnΔ * a₁ * b₂)) := by
      have hmul : (2 : ℤ) ^ e * (q_odd : ℤ) = sgnΔ * Δ := by
        have hs2 : sgnΔ * sgnΔ = 1 := by dsimp only [sgnΔ]; split_ifs <;> norm_num
        calc (2 : ℤ) ^ e * (q_odd : ℤ) = (sgnΔ * sgnΔ) * ((2 : ℤ) ^ e * (q_odd : ℤ)) := by rw [hs2, one_mul]
          _ = sgnΔ * Δ := by rw [hΔ_sgn]; ring
      rw [hmul]
      have : sgnΔ * Δ - sgnΔ * a₁ * b₂ = a₂ * (-sgnΔ * b₁) := by dsimp only [Δ]; ring
      rw [this]
      exact dvd_mul_of_dvd_left Int.natAbs_dvd_self _
    have hj := jacobiSym_mod_of_dvd hmod
    rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left] at hj
    calc jacobiSym (q_odd : ℤ) A₂
        = jacobiSym ((2 : ℤ) ^ e) A₂ ^ 2 * jacobiSym (q_odd : ℤ) A₂ := by rw [h2_sq2, one_mul]
      _ = jacobiSym ((2 : ℤ) ^ e) A₂ * (jacobiSym ((2 : ℤ) ^ e) A₂ * jacobiSym (q_odd : ℤ) A₂) := by ring
      _ = jacobiSym ((2 : ℤ) ^ e) A₂ * (jacobiSym sgnΔ A₂ * jacobiSym a₁ A₂ * jacobiSym b₂ A₂) := by rw [hj]
      _ = _ := by ring
  rw [hqA1, hqA2]
  have ha2A1 : jacobiSym a₂ A₁ =
      (if 0 < a₂ then (1 : ℤ) else if A₁ % 4 = 1 then 1 else -1) *
      (if A₂ % 4 = 3 ∧ A₁ % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (A₁ : ℤ) A₂ :=
    jacobiSym_reciprocity_int_odd ha₂_odd ha₁_odd
  have ha1A2 : jacobiSym a₁ A₂ =
      (if 0 < a₁ then (1 : ℤ) else if A₂ % 4 = 1 then 1 else -1) * jacobiSym (A₁ : ℤ) A₂ := by
    by_cases h1 : 0 < a₁
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), one_mul]
      have : a₁ = (A₁ : ℤ) := (Int.natAbs_of_nonneg h1.le).symm
      rw [this]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
      have : a₁ = (-1 : ℤ) * (A₁ : ℤ) := by
        have : (A₁ : ℤ) = -a₁ := Int.ofNat_natAbs_of_nonpos (by omega)
        linarith
      conv_lhs => rw [this]
      rw [jacobiSym.mul_left, jacobiSym_neg_one_odd ha₂_odd]
  have hA1A2_sq : jacobiSym (A₁ : ℤ) A₂ ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]; exact hcop_a
  have h2_cancel : jacobiSym ((2 : ℤ) ^ e) A₁ * jacobiSym ((2 : ℤ) ^ e) A₂ = 1 := by
    rw [jacobiSym_two_pow_odd, jacobiSym_two_pow_odd, ← mul_pow,
      jacobiSym_two_odd ha₁_odd, jacobiSym_two_odd ha₂_odd]
    have hA_mod8 : A₁ % 8 = A₂ % 8 ∨ (A₁ + A₂) % 8 = 0 := by
      have h1 : (A₁ : ℤ) = a₁ ∨ (A₁ : ℤ) = -a₁ := by
        by_cases h : 0 ≤ a₁
        · left; exact Int.natAbs_of_nonneg h
        · right; exact Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : (A₂ : ℤ) = a₂ ∨ (A₂ : ℤ) = -a₂ := by
        by_cases h : 0 ≤ a₂
        · left; exact Int.natAbs_of_nonneg h
        · right; exact Int.ofNat_natAbs_of_nonpos (by omega)
      rcases h8_dvd with ⟨k, hk⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have hmul1 : (if A₁ % 8 = 1 ∨ A₁ % 8 = 7 then (1 : ℤ) else -1) *
        (if A₂ % 8 = 1 ∨ A₂ % 8 = 7 then (1 : ℤ) else -1) = 1 := by
      have ha1_8 : A₁ % 8 = 1 ∨ A₁ % 8 = 3 ∨ A₁ % 8 = 5 ∨ A₁ % 8 = 7 := by rcases ha₁_odd with ⟨t, ht⟩; omega
      have ha2_8 : A₂ % 8 = 1 ∨ A₂ % 8 = 3 ∨ A₂ % 8 = 5 ∨ A₂ % 8 = 7 := by rcases ha₂_odd with ⟨t, ht⟩; omega
      rcases ha1_8 with h1 | h1 | h1 | h1 <;> rcases ha2_8 with h2 | h2 | h2 | h2 <;>
        (try omega) <;> simp [h1, h2]
    rw [hmul1, one_pow]
  have hsgn1 : jacobiSym (-sgnΔ) A₁ =
      (if 0 < Δ then (if A₁ % 4 = 1 then 1 else -1) else 1) := by
    dsimp only [sgnΔ]
    by_cases hpos : 0 < Δ
    · simp [hpos, jacobiSym_neg_one_odd ha₁_odd]
    · simp [hpos]
  have hsgn2 : jacobiSym sgnΔ A₂ =
      (if 0 < Δ then 1 else if A₂ % 4 = 1 then 1 else -1) := by
    dsimp only [sgnΔ]
    by_cases hpos : 0 < Δ
    · simp [hpos]
    · simp [hpos, jacobiSym_neg_one_odd ha₂_odd]
  rw [ha2A1, ha1A2, hsgn1, hsgn2]
  have hcomb : ∀ (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℤ),
      c₁ * c₂ * (jacobiSym ((2 : ℤ) ^ e) A₁ * c₃ * jacobiSym b₁ A₁ * (c₄ * jacobiSym (A₁ : ℤ) A₂)) *
      (c₅ * c₆ * (jacobiSym ((2 : ℤ) ^ e) A₂ * c₇ * (c₈ * jacobiSym (A₁ : ℤ) A₂) * jacobiSym b₂ A₂)) =
      (c₁ * c₂ * c₃ * c₄ * c₅ * c₆ * c₇ * c₈) *
        (jacobiSym ((2 : ℤ) ^ e) A₁ * jacobiSym ((2 : ℤ) ^ e) A₂) *
        jacobiSym (A₁ : ℤ) A₂ ^ 2 * jacobiSym b₁ A₁ * jacobiSym b₂ A₂ := by
    intros; ring
  rw [hcomb, h2_cancel, hA1A2_sq, mul_one, mul_one]
  congr 2
  -- Reduce to qr_sign_table via Bool conversion!
  have hA1_4 : A₁ % 4 = 1 ∨ A₁ % 4 = 3 := by rcases ha₁_odd with ⟨t, ht⟩; omega
  have hA2_4 : A₂ % 4 = 1 ∨ A₂ % 4 = 3 := by rcases ha₂_odd with ⟨t, ht⟩; omega
  have hq_4 : q_odd % 4 = 1 ∨ q_odd % 4 = 3 := by rcases hq_odd with ⟨t, ht⟩; omega
  set p1 : Bool := decide (0 < a₁)
  set p2 : Bool := decide (0 < a₂)
  set pΔ : Bool := decide (0 < Δ)
  set b1 : Bool := decide (A₁ % 4 = 1)
  set b2 : Bool := decide (A₂ % 4 = 1)
  set bq : Bool := decide (q_odd % 4 = 1)
  have hsame_b : (p1 == p2) → (b1 == b2) := by
    intro hs
    rcases h8_dvd with ⟨k, hk⟩
    have hiff : (0 < a₁ ↔ 0 < a₂) := by simpa [p1, p2] using hs
    have hmod : A₁ % 4 = A₂ % 4 := by
      by_cases h1 : 0 < a₁
      · have h2 : 0 < a₂ := hiff.mp h1
        have : (A₁ : ℤ) = a₁ := Int.natAbs_of_nonneg h1.le
        have : (A₂ : ℤ) = a₂ := Int.natAbs_of_nonneg h2.le
        omega
      · have h2 : ¬ (0 < a₂) := fun h => h1 (hiff.mpr h)
        have : (A₁ : ℤ) = -a₁ := Int.ofNat_natAbs_of_nonpos (by omega)
        have : (A₂ : ℤ) = -a₂ := Int.ofNat_natAbs_of_nonpos (by omega)
        omega
    simp [b1, b2, hmod]
  have hopp_b : (!(p1 == p2)) → (b1 != b2) := by
    intro ho
    rcases h8_dvd with ⟨k, hk⟩
    have hnot : ¬ (0 < a₁ ↔ 0 < a₂) := by simpa [p1, p2] using ho
    have hneq : A₁ % 4 ≠ A₂ % 4 := by
      by_cases h1 : 0 < a₁
      · have h2 : ¬ (0 < a₂) := fun h => hnot ⟨fun _ => h, fun _ => h1⟩
        have : (A₁ : ℤ) = a₁ := Int.natAbs_of_nonneg h1.le
        have : (A₂ : ℤ) = -a₂ := Int.ofNat_natAbs_of_nonpos (by omega)
        omega
      · have h2 : 0 < a₂ := by by_contra h2; exact hnot ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        have : (A₁ : ℤ) = -a₁ := Int.ofNat_natAbs_of_nonpos (by omega)
        have : (A₂ : ℤ) = a₂ := Int.natAbs_of_nonneg h2.le
        omega
    rcases hA1_4 with h1 | h1 <;> rcases hA2_4 with h2 | h2 <;> simp [b1, b2, h1, h2] at hneq ⊢
  have htab := qr_sign_table p1 p2 pΔ b1 b2 bq hsame_b hopp_b
  have hb1_3 : (a₁.natAbs % 4 = 3) ↔ (b1 = false) := by rcases hA1_4 with h | h <;> simp [b1, A₁, h]
  have hb2_3 : (a₂.natAbs % 4 = 3) ↔ (b2 = false) := by rcases hA2_4 with h | h <;> simp [b2, A₂, h]
  have hbq_3 : (q_odd % 4 = 3) ↔ (bq = false) := by rcases hq_4 with h | h <;> simp [bq, h]
  have htab' := htab
  simp only [p1, p2, pΔ, b1, b2, bq, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq] at htab'
  have h1_3 : (a₁.natAbs % 4 = 3) ↔ ¬ (A₁ % 4 = 1) := by
    have := hb1_3; simp only [b1, decide_eq_false_iff_not] at this; exact this
  have h2_3 : (a₂.natAbs % 4 = 3) ↔ ¬ (A₂ % 4 = 1) := by
    have := hb2_3; simp only [b2, decide_eq_false_iff_not] at this; exact this
  have hq_3 : (q_odd % 4 = 3) ↔ ¬ (q_odd % 4 = 1) := by
    have := hbq_3; simp only [bq, decide_eq_false_iff_not] at this; exact this
  have h1_3' : (A₁ % 4 = 3) ↔ ¬ (A₁ % 4 = 1) := h1_3
  have h2_3' : (A₂ % 4 = 3) ↔ ¬ (A₂ % 4 = 1) := h2_3
  simp only [h1_3, h2_3, h1_3', h2_3', hq_3]
  convert htab' using 1
  dsimp only [sgnΔ]
  by_cases hs : (0 < a₁ ↔ 0 < a₂) <;> by_cases h1 : 0 < a₁ <;> by_cases hΔ : 0 < Δ <;> simp [hs, h1, hΔ]

/-- For ANY odd prime `p ∣ q` (with `gaussPairCong2 q lam₂ w₁ w₂`):
- if `p ∤ w₁.re`, then `(lam₂ / p) = (w₁.re * w₂.re / p)`;
- if `p ∣ w₁.re`, then `p ∤ w₁.im` and `(lam₂ / p) = (w₁.im * w₂.im / p)`. -/
lemma jacobiSym_lam2_prime {q lam₂ p : ℕ} {w₁ w₂ : GaussianInt}
    (hp : Nat.Prime p) (hpq : p ∣ q)
    (hprim₁ : IsPrimitive w₁) (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    jacobiSym (lam₂ : ℤ) p =
      if (p : ℤ) ∣ w₁.re then jacobiSym (w₁.im * w₂.im) p else jacobiSym (w₁.re * w₂.re) p := by
  have hp_z_dvd_q : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hpq
  by_cases hpr : (p : ℤ) ∣ w₁.re
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpr h)]
    have hnot_im : ¬ (p : ℤ) ∣ w₁.im := by
      intro him
      have hd : p ∣ Int.gcd w₁.re w₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp hpr) (Int.natCast_dvd.mp him)
      rw [hprim₁] at hd; exact hp.not_dvd_one hd
    have hcop_im : Int.gcd w₁.im p = 1 := by
      have : Nat.Coprime w₁.im.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr (fun h => hnot_im (Int.natCast_dvd.mpr h))).symm
      simpa [Int.gcd_def] using this
    have hmod : (p : ℤ) ∣ (w₁.im * w₂.im - (lam₂ : ℤ) * (w₁.im ^ 2)) := by
      have : w₁.im * w₂.im - (lam₂ : ℤ) * (w₁.im ^ 2) = w₁.im * (w₂.im - (lam₂ : ℤ) * w₁.im) := by ring
      rw [this]; exact dvd_mul_of_dvd_right (dvd_trans hp_z_dvd_q hcong.2.2) _
    have hj := jacobiSym_mod_of_dvd hmod
    rw [jacobiSym.mul_left (lam₂ : ℤ) (w₁.im ^ 2), jacobiSym.sq_one' hcop_im, mul_one] at hj
    exact hj.symm
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpr)]
    have hcop_re : Int.gcd w₁.re p = 1 := by
      have : Nat.Coprime w₁.re.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr (fun h => hpr (Int.natCast_dvd.mpr h))).symm
      simpa [Int.gcd_def] using this
    have hp_2q : (p : ℤ) ∣ ((2 * q : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact dvd_mul_of_dvd_right hp_z_dvd_q _
    have hmod : (p : ℤ) ∣ (w₁.re * w₂.re - (lam₂ : ℤ) * (w₁.re ^ 2)) := by
      have : w₁.re * w₂.re - (lam₂ : ℤ) * (w₁.re ^ 2) = w₁.re * (w₂.re - (lam₂ : ℤ) * w₁.re) := by ring
      rw [this]; exact dvd_mul_of_dvd_right (dvd_trans hp_2q hcong.2.1) _
    have hj := jacobiSym_mod_of_dvd hmod
    rw [jacobiSym.mul_left (lam₂ : ℤ) (w₁.re ^ 2), jacobiSym.sq_one' hcop_re, mul_one] at hj
    exact hj.symm

/-- **Full Exact Quadratic Reciprocity Identity (for arbitrary `gcd(w₁.re, w₂.re)`)**:
for every `w₁, w₂ ∈ primaryPrimitiveSet M` with `detIm w₁ w₂ ≠ 0` and `w₁.re ≡ w₂.re (mod 8)`,
`jacobiSym (canonicalLam2 w₁ w₂) q_odd = quadRecipSign w₁ w₂ * gSpin w₁ * gSpin w₂`. -/
theorem jacobiSym_canonicalLam2_qOdd {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    (hre8 : (w₁.re : ZMod 8) = (w₂.re : ZMod 8)) :
    let q := (detIm w₁ w₂).natAbs
    let e := q.factorization 2
    let q_odd := q / 2 ^ e
    jacobiSym (canonicalLam2 w₁ w₂ : ℤ) q_odd = quadRecipSign w₁ w₂ * gSpin w₁ * gSpin w₂ := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set e := q.factorization 2
  set q_odd := q / 2 ^ e
  set lam₂ := canonicalLam2 w₁ w₂
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hpri₁ := hpp1.2.2.1
  have hpri₂ := hpp2.2.2.1
  have hprim₁ := hpp1.2.2.2
  have hprim₂ := hpp2.2.2.2
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet
  dsimp only at hsp
  have hq_pos : 1 ≤ q := hsp.1
  have hcong := hsp.2.2.2.2
  have h2e_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
  have hq_eq : q = 2 ^ e * q_odd := (Nat.mul_div_cancel' h2e_dvd).symm
  have hq_odd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hq_odd_odd : Odd q_odd := by
    have hnd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rw [Nat.odd_iff]; omega
  set A₁ := w₁.re.natAbs
  set A₂ := w₂.re.natAbs
  set g := Nat.gcd A₁ A₂
  have hA1_odd : Odd A₁ := by
    rcases hpri₁ with ⟨h, _, _⟩
    have : (A₁ : ℤ) % 2 = 1 := by omega
    rw [Nat.odd_iff]; omega
  have hA2_odd : Odd A₂ := by
    rcases hpri₂ with ⟨h, _, _⟩
    have : (A₂ : ℤ) % 2 = 1 := by omega
    rw [Nat.odd_iff]; omega
  have hg_odd : Odd g := hA1_odd.of_dvd_nat (Nat.gcd_dvd_left A₁ A₂)
  have hg_pos : 1 ≤ g := by rcases hg_odd with ⟨k, hk⟩; omega
  have hg_dvd_a1_0 : (g : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_left A₁ A₂)
  have hg_dvd_a2_0 : (g : ℤ) ∣ w₂.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_right A₁ A₂)
  rcases hg_dvd_a1_0 with ⟨a₁', ha1'⟩
  rcases hg_dvd_a2_0 with ⟨a₂', ha2'⟩
  have hg_dvd_a1 : (g : ℤ) ∣ w₁.re := ⟨a₁', ha1'⟩
  set A₁' := a₁'.natAbs
  set A₂' := a₂'.natAbs
  have hA1_eq : A₁ = g * A₁' := by
    have h1 := congrArg Int.natAbs ha1'
    simpa [Int.natAbs_mul] using h1
  have hA2_eq : A₂ = g * A₂' := by
    have h2 := congrArg Int.natAbs ha2'
    simpa [Int.natAbs_mul] using h2
  have hA1'_odd : Odd A₁' := hA1_odd.of_dvd_nat ⟨g, by rw [mul_comm]; exact hA1_eq⟩
  have hA2'_odd : Odd A₂' := hA2_odd.of_dvd_nat ⟨g, by rw [mul_comm]; exact hA2_eq⟩
  have hA1'_ne : A₁' ≠ 0 := by rcases hA1'_odd with ⟨k, hk⟩; omega
  have hA2'_ne : A₂' ≠ 0 := by rcases hA2'_odd with ⟨k, hk⟩; omega
  have hg_ne : g ≠ 0 := by omega
  have hcop_a' : Nat.Coprime A₁' A₂' := by
    have h1 : g * Nat.gcd A₁' A₂' = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hA1_eq, ← hA2_eq, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  -- Note detIm w₁ w₂ = w₁.im * w₂.re - w₁.re * w₂.im = -(g * (a₁' * w₂.im - w₁.im * a₂'))
  set Δ' := a₁' * w₂.im - w₁.im * a₂'
  have hΔ_fac : detIm w₁ w₂ = -((g : ℤ) * Δ') := by
    unfold detIm; rw [ha1', ha2']; dsimp only [Δ']; ring
  have hΔ'_ne : Δ' ≠ 0 := by intro h0; rw [h0, mul_zero, neg_zero] at hΔ_fac; exact hdet hΔ_fac
  have hg_dvd_q : g ∣ q := by
    have : (g : ℤ) ∣ detIm w₁ w₂ := ⟨-Δ', by rw [hΔ_fac]; ring⟩
    exact Int.natCast_dvd.mp this
  have hg_dvd_qodd : g ∣ q_odd := by
    have hcop2g : Nat.Coprime g (2 ^ e) := (Nat.coprime_two_right.mpr hg_odd).pow_right e
    exact hcop2g.dvd_of_dvd_mul_left (hq_eq ▸ hg_dvd_q)
  set q_odd' := q_odd / g
  have hqodd_eq : q_odd = g * q_odd' := (Nat.mul_div_cancel' hg_dvd_qodd).symm
  have hqodd'_odd : Odd q_odd' := hq_odd_odd.of_dvd_nat ⟨g, by rw [mul_comm]; exact hqodd_eq⟩
  have hqodd'_ne : q_odd' ≠ 0 := by rcases hqodd'_odd with ⟨k, hk⟩; omega
  have hΔ'_abs : Δ'.natAbs = 2 ^ e * q_odd' := by
    have h1 : g * Δ'.natAbs = g * (2 ^ e * q_odd') := by
      have h2 := congrArg Int.natAbs hΔ_fac
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h2
      calc g * Δ'.natAbs = q := h2.symm
        _ = 2 ^ e * (g * q_odd') := by rw [hq_eq, hqodd_eq]
        _ = g * (2 ^ e * q_odd') := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hsplit_jac : jacobiSym (lam₂ : ℤ) q_odd =
      jacobiSym (w₁.im * w₂.im) g * jacobiSym (a₁' * a₂') q_odd' := by
    rw [hqodd_eq, jacobiSym.mul_right' _ hg_ne hqodd'_ne]
    congr 1
    · have hall : ∀ (m : ℕ), 1 ≤ m → m ∣ g → jacobiSym (lam₂ : ℤ) m = jacobiSym (w₁.im * w₂.im) m := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm hmg
          by_cases hm1 : m = 1
          · subst hm1; simp
          · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
            set m' := m / p
            have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm).symm
            have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
            have hm'_lt : m' < m := by
              calc m' = 1 * m' := (one_mul m').symm
                _ < p * m' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
                _ = m := hmm'.symm
            have hpg : p ∣ g := dvd_trans hpm hmg
            have hp_re : (p : ℤ) ∣ w₁.re := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) hg_dvd_a1
            have hp_q : p ∣ q := dvd_trans hpg hg_dvd_q
            rw [hmm', jacobiSym.mul_right' _ hp.ne_zero (by omega),
              jacobiSym.mul_right' _ hp.ne_zero (by omega),
              jacobiSym_lam2_prime hp hp_q hprim₁ hcong,
              ite_eq_left_iff.mpr (fun h => absurd hp_re h),
              ih m' hm'_lt hm'_pos (dvd_trans ⟨p, by rw [mul_comm]; exact hmm'⟩ hmg)]
      exact hall g hg_pos dvd_rfl
    · have hall : ∀ (m : ℕ), 1 ≤ m → m ∣ q_odd' → jacobiSym (lam₂ : ℤ) m = jacobiSym (a₁' * a₂') m := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm hmq'
          by_cases hm1 : m = 1
          · subst hm1; simp
          · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
            set m' := m / p
            have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm).symm
            have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
            have hm'_lt : m' < m := by
              calc m' = 1 * m' := (one_mul m').symm
                _ < p * m' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
                _ = m := hmm'.symm
            have hpq' : p ∣ q_odd' := dvd_trans hpm hmq'
            have hq'q : q_odd' ∣ q_odd := ⟨g, by rw [mul_comm]; exact hqodd_eq⟩
            have hqq : q_odd ∣ q := ⟨2 ^ e, by rw [mul_comm]; exact hq_eq⟩
            have hp_q : p ∣ q := dvd_trans hpq' (dvd_trans hq'q hqq)
            have hp_step : jacobiSym (lam₂ : ℤ) p = jacobiSym (a₁' * a₂') p := by
              rw [jacobiSym_lam2_prime hp hp_q hprim₁ hcong]
              by_cases hpr : (p : ℤ) ∣ w₁.re
              · rw [ite_eq_left_iff.mpr (fun h => absurd hpr h)]
                have hp_Δ' : (p : ℤ) ∣ Δ' :=
                  Int.natCast_dvd.mpr (dvd_trans hpq' (by rw [hΔ'_abs]; exact dvd_mul_left _ _))
                have hnot_b1 : ¬ (p : ℤ) ∣ w₁.im := by
                  intro hb
                  have hd : p ∣ Int.gcd w₁.re w₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp hpr) (Int.natCast_dvd.mp hb)
                  rw [hprim₁] at hd; exact hp.not_dvd_one hd
                have hnot_a1' : ¬ (p : ℤ) ∣ a₁' := by
                  intro ha1p
                  have hba2 : (p : ℤ) ∣ w₁.im * a₂' := by
                    have : w₁.im * a₂' = a₁' * w₂.im - Δ' := by dsimp only [Δ']; ring
                    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left ha1p _) hp_Δ'
                  have ha2p : (p : ℤ) ∣ a₂' := by
                    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hba2 with h | h
                    · exact absurd h hnot_b1
                    · exact h
                  have hd : p ∣ Nat.gcd A₁' A₂' := Nat.dvd_gcd (Int.natCast_dvd.mp ha1p) (Int.natCast_dvd.mp ha2p)
                  rw [hcop_a'.gcd_eq_one] at hd; exact hp.not_dvd_one hd
                have hcop_b1 : Int.gcd w₁.im p = 1 := by
                  have : Nat.Coprime w₁.im.natAbs p :=
                    (hp.coprime_iff_not_dvd.mpr (fun h => hnot_b1 (Int.natCast_dvd.mpr h))).symm
                  simpa [Int.gcd_def] using this
                have hcop_a1' : Int.gcd a₁' p = 1 := by
                  have : Nat.Coprime A₁' p :=
                    (hp.coprime_iff_not_dvd.mpr (fun h => hnot_a1' (Int.natCast_dvd.mpr h))).symm
                  simpa [Int.gcd_def] using this
                have hmod : (p : ℤ) ∣ (a₁' ^ 2 * (w₁.im * w₂.im) - w₁.im ^ 2 * (a₁' * a₂')) := by
                  have : a₁' ^ 2 * (w₁.im * w₂.im) - w₁.im ^ 2 * (a₁' * a₂') = a₁' * w₁.im * Δ' := by
                    dsimp only [Δ']; ring
                  rw [this]; exact dvd_mul_of_dvd_right hp_Δ' _
                have hj := jacobiSym_mod_of_dvd hmod
                rw [jacobiSym.mul_left (a₁' ^ 2) (w₁.im * w₂.im),
                  jacobiSym.mul_left (w₁.im ^ 2) (a₁' * a₂'),
                  jacobiSym.sq_one' hcop_a1', jacobiSym.sq_one' hcop_b1, one_mul, one_mul] at hj
                exact hj
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hpr)]
                have hnot_g : ¬ (p : ℤ) ∣ (g : ℤ) := fun hg => hpr (dvd_trans hg hg_dvd_a1)
                have hcop_g : Int.gcd (g : ℤ) p = 1 := by
                  have : Nat.Coprime g p :=
                    (hp.coprime_iff_not_dvd.mpr (fun h => hnot_g (Int.natCast_dvd_natCast.mpr h))).symm
                  simpa [Int.gcd_def] using this
                have heq : w₁.re * w₂.re = (g : ℤ) ^ 2 * (a₁' * a₂') := by rw [ha1', ha2']; ring
                rw [heq, jacobiSym.mul_left, jacobiSym.sq_one' hcop_g, one_mul]
            rw [hmm', jacobiSym.mul_right' _ hp.ne_zero (by omega),
              jacobiSym.mul_right' _ hp.ne_zero (by omega), hp_step,
              ih m' hm'_lt hm'_pos (dvd_trans ⟨p, by rw [mul_comm]; exact hmm'⟩ hmq')]
      exact hall q_odd' (Nat.pos_of_ne_zero hqodd'_ne) dvd_rfl
  have hmod8' : (a₁' : ZMod 8) = (a₂' : ZMod 8) := by
    have hg_u : IsUnit ((g : ℤ) : ZMod 8) := by
      have hcop8 : Nat.Coprime g 8 := by
        have h8 : 8 = 2 ^ 3 := by norm_num
        rw [h8]; exact (Nat.coprime_two_right.mpr hg_odd).pow_right 3
      simpa using (ZMod.isUnit_iff_coprime g 8).mpr hcop8
    have heq : ((g : ℤ) : ZMod 8) * (a₁' : ZMod 8) = ((g : ℤ) : ZMod 8) * (a₂' : ZMod 8) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← ha1', ← ha2']; exact hre8
    exact hg_u.mul_left_cancel heq
  have hswap := jacobiSym_re_prod_coprime_swap hA1'_odd hA2'_odd hmod8' hcop_a' hqodd'_odd hΔ'_abs
  rw [hsplit_jac, hswap]
  have hs1 : (0 < a₁' ↔ 0 < w₁.re) := by rw [ha1']; exact (mul_pos_iff_of_pos_left (by omega : (0 : ℤ) < g)).symm
  have hs2 : (0 < a₂' ↔ 0 < w₂.re) := by rw [ha2']; exact (mul_pos_iff_of_pos_left (by omega : (0 : ℤ) < g)).symm
  have hsΔ : (0 < Δ' ↔ ¬ (0 < detIm w₁ w₂)) := by
    rw [hΔ_fac]
    have hgpos : (0 : ℤ) < (g : ℤ) := by omega
    constructor
    · intro h; nlinarith
    · intro h; by_contra hle; push_neg at hle
      have hlt : Δ' < 0 := lt_of_le_of_ne hle hΔ'_ne
      exact h (by nlinarith)
  have hsign_eq : (if (0 < a₁' ↔ 0 < a₂') then (1 : ℤ)
      else (if 0 < a₁' then 1 else -1) * (if 0 < Δ' then 1 else -1)) = quadRecipSign w₁ w₂ := by
    unfold quadRecipSign
    simp only [hs1, hs2, hsΔ]
    by_cases h : 0 < detIm w₁ w₂ <;> simp [h]
  rw [hsign_eq, jacobiSym.mul_left]
  unfold gSpin
  change jacobiSym w₁.im g * jacobiSym w₂.im g *
      (quadRecipSign w₁ w₂ * jacobiSym w₁.im A₁' * jacobiSym w₂.im A₂') =
      quadRecipSign w₁ w₂ * jacobiSym w₁.im A₁ * jacobiSym w₂.im A₂
  rw [hA1_eq, hA2_eq, jacobiSym.mul_right' _ hg_ne hA1'_ne, jacobiSym.mul_right' _ hg_ne hA2'_ne]
  ring

/-- **Exact Quadratic Reciprocity Swap for any divisor `d ∣ q_odd` (`r = q_odd / d`)**,
when `0 < dotRe w₁ w₂` and `w₁.re ≡ w₂.re (mod 8)`:
`jacobiSym (canonicalLam2 w₁ w₂) d = quadrantSpinSign w₁ w₂ * gSpin w₁ * gSpin w₂ * jacobiSym (canonicalLam2 w₁ w₂) r`. -/
theorem jacobiSym_canonicalLam2_swap {M d : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) (hdot : 0 < dotRe w₁ w₂)
    (hre8 : (w₁.re : ZMod 8) = (w₂.re : ZMod 8))
    (hd : d ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) :
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    let r := q_odd / d
    jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d =
      quadrantSpinSign w₁ w₂ * gSpin w₁ * gSpin w₂ * jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set e := q.factorization 2
  set q_odd := q / 2 ^ e
  set r := q_odd / d
  set lam₂ := canonicalLam2 w₁ w₂
  have hpri₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
  have hpri₂ := (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.1
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet
  dsimp only at hsp
  have hq_pos : 1 ≤ q := hsp.1
  have hq_odd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hq_odd_eq : q_odd = d * r := (Nat.mul_div_cancel' hd).symm
  have hd_ne : d ≠ 0 := by intro h0; rw [h0, zero_mul] at hq_odd_eq; omega
  have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_odd_eq; omega
  have hr_dvd_q : r ∣ q := by
    have h1 : r ∣ q_odd := ⟨d, by rw [mul_comm]; exact hq_odd_eq⟩
    exact dvd_trans h1 ⟨2 ^ e, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)).symm⟩
  have hcop_r : Nat.Coprime lam₂ r := hsp.2.2.2.1.coprime_dvd_right hr_dvd_q
  have hr_sq : jacobiSym (lam₂ : ℤ) r ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]; exact hcop_r
  have hfull : jacobiSym (lam₂ : ℤ) q_odd = quadrantSpinSign w₁ w₂ * gSpin w₁ * gSpin w₂ := by
    have h0 := jacobiSym_canonicalLam2_qOdd hw₁ hw₂ hdet hre8
    dsimp only at h0
    rw [quadRecipSign_eq_quadrantSpinSign hpri₁ hpri₂ hdot] at h0
    exact h0
  rw [hq_odd_eq, jacobiSym.mul_right' _ hd_ne hr_ne] at hfull
  calc jacobiSym (lam₂ : ℤ) d
      = jacobiSym (lam₂ : ℤ) d * jacobiSym (lam₂ : ℤ) r ^ 2 := by rw [hr_sq, mul_one]
    _ = (jacobiSym (lam₂ : ℤ) d * jacobiSym (lam₂ : ℤ) r) * jacobiSym (lam₂ : ℤ) r := by ring
    _ = quadrantSpinSign w₁ w₂ * gSpin w₁ * gSpin w₂ * jacobiSym (lam₂ : ℤ) r := by rw [hfull]

end QuadraticReciprocitySwap

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
