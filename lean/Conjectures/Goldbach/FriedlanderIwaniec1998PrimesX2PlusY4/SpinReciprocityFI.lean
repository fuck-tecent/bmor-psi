import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFI

/-!
# Large-`d` Spin Quadratic Reciprocity Reduction for Friedlander-Iwaniec 1998

This module connects the Friedlander-Iwaniec (1998) Gaussian spin symbol `gSpin` and Jacobi symbols
`(a / d)` for large odd divisors `d ∣ Δ = Im(star z₁ * z₂)` (`d > X^(2/3)`, writing `|Δ| = d * k`
with small complementary divisor `k < X^(1/3)`) back to small-modulus `k` bilinear forms bounded
by `QuadLargeSieveFI` and `JacobiSpin`.

Main exported results:
1. `gImDet`, `gImDet_eq`, `gImDet_antisymm`, `gImDet_sq_le_norm_mul`:
   the imaginary determinant `Δ(z₁, z₂) = (star z₁ * z₂).im = z₁.re * z₂.im - z₁.im * z₂.re`.
2. `spin_mul_jacobi_re_eq_jacobi_imDet` & `spin_mul_jacobi_re_eq_jacobi_imDet_symm`:
   the fundamental FI spin-determinant identities
   `jacobiSym z₁.re |z₂.re| = gSpin z₂ * jacobiSym Δ |z₂.re|` and
   `jacobiSym z₂.re |z₁.re| = gSpin z₁ * jacobiSym (-Δ) |z₁.re|`.
3. `jacobiSym_large_d_flip`, `jacobiSym_large_d_flip_2adic`,
   `spin_large_d_reciprocity_z2`, `spin_large_d_reciprocity_z1`:
   exact quadratic reciprocity flip replacing large `d` (`|Δ| = d * k`) by small `k` and `gSpin`.
4. `complementary_divisor_lt_cube_root`: for `0 < |Δ| ≤ X` and `X^(2/3) < d`, `k = |Δ| / d < X^(1/3)`.
5. `spin_large_d_bilinear_reduction_odd` & `spin_large_d_bilinear_reduction_sqf`:
   reduces large-`d` (`d ∣ Δ`, `|Δ| / d ≤ K`) bilinear forms `∑_a ∑_d α a * β d * (a / d)` to
   small-modulus `k ≤ K` sums and proves sharp Heath-Brown cancellation via `QuadLargeSieveFI`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-! ## Section 1: Imaginary determinant `Δ = Im(star z₁ * z₂)` and FI spin identities -/

/-- The imaginary determinant `Δ(z₁, z₂) = (star z₁ * z₂).im` of two Gaussian integers. -/
def gImDet (z₁ z₂ : GaussianInt) : ℤ :=
  (star z₁ * z₂).im

lemma gImDet_eq (z₁ z₂ : GaussianInt) :
    gImDet z₁ z₂ = z₁.re * z₂.im - z₁.im * z₂.re := by
  unfold gImDet
  rw [gmul_im]
  change z₁.re * z₂.im + (-z₁.im) * z₂.re = z₁.re * z₂.im - z₁.im * z₂.re
  ring

lemma gImDet_antisymm (z₁ z₂ : GaussianInt) :
    gImDet z₂ z₁ = -gImDet z₁ z₂ := by
  rw [gImDet_eq, gImDet_eq]; ring

lemma gImDet_sq_le_norm_mul (z₁ z₂ : GaussianInt) :
    gImDet z₁ z₂ ^ 2 ≤ z₁.norm * z₂.norm := by
  rw [gImDet_eq, gnorm_eq, gnorm_eq]
  nlinarith [sq_nonneg (z₁.re * z₂.re + z₁.im * z₂.im)]

/-- **FI Spin-Determinant Identity (in `z₂`)**:
for any primitive Gaussian integer `z₂` and any `z₁`,
`jacobiSym z₁.re z₂.re.natAbs = gSpin z₂ * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs`. -/
theorem spin_mul_jacobi_re_eq_jacobi_imDet {z₁ z₂ : GaussianInt} (hprim₂ : IsPrimitive z₂) :
    jacobiSym z₁.re z₂.re.natAbs = gSpin z₂ * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs := by
  have hmod : (z₂.im * z₁.re) % (z₂.re.natAbs : ℤ) = (gImDet z₁ z₂) % (z₂.re.natAbs : ℤ) := by
    rw [gImDet_eq]
    have hdvd : (z₂.re.natAbs : ℤ) ∣ z₁.im * z₂.re :=
      dvd_mul_of_dvd_right Int.natAbs_dvd_self z₁.im
    rcases hdvd with ⟨q, hq⟩
    have heq : z₂.im * z₁.re = (z₁.re * z₂.im - z₁.im * z₂.re) + (z₂.re.natAbs : ℤ) * q := by
      rw [← hq]; ring
    rw [heq, Int.add_mul_emod_self_left]
  have hj : jacobiSym (z₂.im * z₁.re) z₂.re.natAbs = jacobiSym (gImDet z₁ z₂) z₂.re.natAbs :=
    jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left] at hj
  have hsq : gSpin z₂ ^ 2 = 1 := gSpin_sq_eq_one hprim₂
  unfold gSpin at hsq ⊢
  calc jacobiSym z₁.re z₂.re.natAbs
      = 1 * jacobiSym z₁.re z₂.re.natAbs := (one_mul _).symm
    _ = jacobiSym z₂.im z₂.re.natAbs ^ 2 * jacobiSym z₁.re z₂.re.natAbs := by rw [hsq]
    _ = jacobiSym z₂.im z₂.re.natAbs * (jacobiSym z₂.im z₂.re.natAbs * jacobiSym z₁.re z₂.re.natAbs) := by ring
    _ = jacobiSym z₂.im z₂.re.natAbs * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs := by rw [hj]

/-- **FI Spin-Determinant Identity (in `z₁`)**:
for any primitive Gaussian integer `z₁` and any `z₂`,
`jacobiSym z₂.re z₁.re.natAbs = gSpin z₁ * jacobiSym (-gImDet z₁ z₂) z₁.re.natAbs`. -/
theorem spin_mul_jacobi_re_eq_jacobi_imDet_symm {z₁ z₂ : GaussianInt} (hprim₁ : IsPrimitive z₁) :
    jacobiSym z₂.re z₁.re.natAbs = gSpin z₁ * jacobiSym (-gImDet z₁ z₂) z₁.re.natAbs := by
  rw [← gImDet_antisymm z₁ z₂]
  exact spin_mul_jacobi_re_eq_jacobi_imDet hprim₁

/-- Corollary: `jacobiSym (gImDet z₁ z₂) z₂.re.natAbs = gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs`. -/
lemma jacobi_imDet_eq_spin_mul {z₁ z₂ : GaussianInt} (hprim₂ : IsPrimitive z₂) :
    jacobiSym (gImDet z₁ z₂) z₂.re.natAbs = gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs := by
  have h := spin_mul_jacobi_re_eq_jacobi_imDet (z₁ := z₁) hprim₂
  have hsq : gSpin z₂ ^ 2 = 1 := gSpin_sq_eq_one hprim₂
  calc jacobiSym (gImDet z₁ z₂) z₂.re.natAbs
      = 1 * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs := (one_mul _).symm
    _ = gSpin z₂ ^ 2 * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs := by rw [hsq]
    _ = gSpin z₂ * (gSpin z₂ * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs) := by ring
    _ = gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs := by rw [← h]

/-! ## Section 2: Large-`d` Quadratic Reciprocity Flip (`|Δ| = d * k`) -/

/-- Exact sign function for a nonzero integer `Δ`. -/
def intSign (Δ : ℤ) : ℤ := if 0 ≤ Δ then 1 else -1

lemma intSign_mul_natAbs (Δ : ℤ) : intSign Δ * (Δ.natAbs : ℤ) = Δ := by
  unfold intSign
  split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · push_neg at h
    have h1 := Int.ofNat_natAbs_of_nonpos h.le
    linarith

lemma intSign_sq (Δ : ℤ) : intSign Δ ^ 2 = 1 := by
  unfold intSign; split_ifs <;> norm_num

/-- **Pure Arithmetic Large-`d` Reciprocity Flip**:
for odd `a, d : ℕ`, any `Δ : ℤ`, and complementary divisor `k : ℕ` with `Δ.natAbs = d * k`
and `Nat.Coprime k a`:
`jacobiSym (a : ℤ) d = (if a % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * jacobiSym (intSign Δ) a * jacobiSym (k : ℤ) a * jacobiSym Δ a`. -/
theorem jacobiSym_large_d_flip {a d k : ℕ} {Δ : ℤ}
    (ha_odd : Odd a) (hd_odd : Odd d) (hfac : Δ.natAbs = d * k) (hcop_k : Nat.Coprime k a) :
    jacobiSym (a : ℤ) d =
      (if a % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) *
        jacobiSym (intSign Δ) a * jacobiSym (k : ℤ) a * jacobiSym Δ a := by
  have hrec : jacobiSym (a : ℤ) d =
      (if a % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (d : ℤ) a := by
    simpa [and_comm] using jacobiSym_reciprocity_mod4 hd_odd ha_odd
  have hk_sq : jacobiSym (k : ℤ) a ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_k)
  have hΔ_eq : Δ = intSign Δ * ((d : ℤ) * (k : ℤ)) := by
    have h1 : (Δ.natAbs : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hfac
    rw [← h1]; exact (intSign_mul_natAbs Δ).symm
  have hj_Δ : jacobiSym Δ a = jacobiSym (intSign Δ) a * jacobiSym (d : ℤ) a * jacobiSym (k : ℤ) a := by
    conv_lhs => rw [hΔ_eq]
    rw [jacobiSym.mul_left, jacobiSym.mul_left]; ring
  have hsgn_sq : jacobiSym (intSign Δ) a ^ 2 = 1 := by
    unfold intSign
    split_ifs
    · simp
    · exact jacobiSym.sq_one (by simp)
  rw [hrec, hj_Δ]
  calc (if a % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (d : ℤ) a
      = (if a % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) *
          (jacobiSym (intSign Δ) a ^ 2 * jacobiSym (k : ℤ) a ^ 2 * jacobiSym (d : ℤ) a) := by
        rw [hsgn_sq, hk_sq]; ring
    _ = _ := by ring

/-- **2-adic Large-`d` Reciprocity Flip**:
splits `k = 2 ^ v * k_odd` (`Odd k_odd`) and flips `jacobiSym (k_odd : ℤ) a` to `jacobiSym (a : ℤ) k_odd`,
reducing modulus `d` entirely to the small odd modulus `k_odd ≤ k`. -/
theorem jacobiSym_large_d_flip_2adic {a d k v k_odd : ℕ} {Δ : ℤ}
    (ha_odd : Odd a) (hd_odd : Odd d) (hk_odd : Odd k_odd)
    (hfac : Δ.natAbs = d * k) (hk_split : k = 2 ^ v * k_odd) (hcop_k : Nat.Coprime k a) :
    jacobiSym (a : ℤ) d =
      (if a % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) *
      (if k_odd % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1) *
      jacobiSym (intSign Δ) a * jacobiSym (2 : ℤ) a ^ v *
      jacobiSym Δ a * jacobiSym (a : ℤ) k_odd := by
  rw [jacobiSym_large_d_flip ha_odd hd_odd hfac hcop_k]
  have hk_cast : (k : ℤ) = (2 : ℤ) ^ v * (k_odd : ℤ) := by exact_mod_cast hk_split
  have h2pow : ∀ t : ℕ, jacobiSym ((2 : ℤ) ^ t) a = jacobiSym (2 : ℤ) a ^ t := fun t => by
    induction t with
    | zero => simp
    | succ n ih => rw [pow_succ, jacobiSym.mul_left, ih, pow_succ]
  have hjk : jacobiSym (k : ℤ) a = jacobiSym (2 : ℤ) a ^ v * jacobiSym (k_odd : ℤ) a := by
    rw [hk_cast, jacobiSym.mul_left, h2pow v]
  have hrec_k : jacobiSym (k_odd : ℤ) a =
      (if k_odd % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (a : ℤ) k_odd := by
    simpa [and_comm] using jacobiSym_reciprocity_mod4 ha_odd hk_odd
  rw [hjk, hrec_k]; ring

/-- **FI Spin Large-`d` Reciprocity Reduction (in `z₂`)**:
connects `(z₂.re.natAbs / d)` for odd `d ∣ gImDet z₁ z₂` (`|gImDet z₁ z₂| = d * k`)
directly to `gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs` times the small-modulus symbol `(k / |z₂.re|)`. -/
theorem spin_large_d_reciprocity_z2 {z₁ z₂ : GaussianInt} {d k : ℕ}
    (hprim₂ : IsPrimitive z₂) (hz2_odd : Odd z₂.re.natAbs) (hd_odd : Odd d)
    (hfac : (gImDet z₁ z₂).natAbs = d * k) (hcop_k : Nat.Coprime k z₂.re.natAbs) :
    jacobiSym (z₂.re.natAbs : ℤ) d =
      (if z₂.re.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) *
        jacobiSym (intSign (gImDet z₁ z₂)) z₂.re.natAbs *
        gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs *
        jacobiSym (k : ℤ) z₂.re.natAbs := by
  rw [jacobiSym_large_d_flip hz2_odd hd_odd hfac hcop_k, jacobi_imDet_eq_spin_mul hprim₂]
  ring

/-- **FI Spin Large-`d` Reciprocity Reduction (in `z₁`)**:
connects `(z₁.re.natAbs / d)` for odd `d ∣ gImDet z₁ z₂` (`|gImDet z₁ z₂| = d * k`)
directly to `gSpin z₁ * jacobiSym z₂.re z₁.re.natAbs` times the small-modulus symbol `(k / |z₁.re|)`. -/
theorem spin_large_d_reciprocity_z1 {z₁ z₂ : GaussianInt} {d k : ℕ}
    (hprim₁ : IsPrimitive z₁) (hz1_odd : Odd z₁.re.natAbs) (hd_odd : Odd d)
    (hfac : (gImDet z₁ z₂).natAbs = d * k) (hcop_k : Nat.Coprime k z₁.re.natAbs) :
    jacobiSym (z₁.re.natAbs : ℤ) d =
      (if z₁.re.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) *
        jacobiSym (intSign (gImDet z₁ z₂)) z₁.re.natAbs *
        jacobiSym (-1 : ℤ) z₁.re.natAbs *
        gSpin z₁ * jacobiSym z₂.re z₁.re.natAbs *
        jacobiSym (k : ℤ) z₁.re.natAbs := by
  rw [jacobiSym_large_d_flip hz1_odd hd_odd hfac hcop_k]
  have him : jacobiSym (gImDet z₁ z₂) z₁.re.natAbs =
      jacobiSym (-1 : ℤ) z₁.re.natAbs * gSpin z₁ * jacobiSym z₂.re z₁.re.natAbs := by
    have h1 := jacobi_imDet_eq_spin_mul (z₁ := z₂) hprim₁
    rw [gImDet_antisymm] at h1
    have hneg : jacobiSym (-gImDet z₁ z₂) z₁.re.natAbs =
        jacobiSym (-1 : ℤ) z₁.re.natAbs * jacobiSym (gImDet z₁ z₂) z₁.re.natAbs := by
      rw [show -gImDet z₁ z₂ = (-1 : ℤ) * gImDet z₁ z₂ by ring, jacobiSym.mul_left]
    have hm1sq : jacobiSym (-1 : ℤ) z₁.re.natAbs ^ 2 = 1 := jacobiSym.sq_one (by simp)
    calc jacobiSym (gImDet z₁ z₂) z₁.re.natAbs
        = jacobiSym (-1 : ℤ) z₁.re.natAbs ^ 2 * jacobiSym (gImDet z₁ z₂) z₁.re.natAbs := by
          rw [hm1sq, one_mul]
      _ = jacobiSym (-1 : ℤ) z₁.re.natAbs * (jacobiSym (-1 : ℤ) z₁.re.natAbs * jacobiSym (gImDet z₁ z₂) z₁.re.natAbs) := by ring
      _ = jacobiSym (-1 : ℤ) z₁.re.natAbs * jacobiSym (-gImDet z₁ z₂) z₁.re.natAbs := by rw [← hneg]
      _ = jacobiSym (-1 : ℤ) z₁.re.natAbs * (gSpin z₁ * jacobiSym z₂.re z₁.re.natAbs) := by rw [h1]
      _ = _ := by ring
  rw [him]; ring

/-- **Large-`d` to small-`k` threshold**:
if `0 < |Δ| ≤ X` and `X ^ (2 / 3) < d` with `|Δ| = d * k`, then `k < X ^ (1 / 3)`. -/
lemma complementary_divisor_lt_cube_root {Δ : ℤ} {d k : ℕ} {X : ℝ}
    (hX : 0 < X) (hΔ_le : (Δ.natAbs : ℝ) ≤ X) (hfac : Δ.natAbs = d * k)
    (hd_gt : X ^ ((2 : ℝ) / 3) < (d : ℝ)) :
    (k : ℝ) < X ^ ((1 : ℝ) / 3) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (by positivity) hd_gt
  have hmul : (d : ℝ) * (k : ℝ) ≤ X := by
    have hcast : (Δ.natAbs : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hfac
    linarith
  have hsplit : X = X ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hX]; norm_num
  by_contra hge
  push_neg at hge
  have h1 : X ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 3) < (d : ℝ) * (k : ℝ) :=
    calc X ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 3)
        < (d : ℝ) * X ^ ((1 : ℝ) / 3) := mul_lt_mul_of_pos_right hd_gt (by positivity)
      _ ≤ (d : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hge hd_pos.le
  linarith

/-! ## Section 3: Large-`d` Bilinear Cancellation via Small-Modulus `k` + `QuadLargeSieveFI` -/

/-- Helper: decompose a positive integer `k` into `2 ^ v * k_odd` with `Odd k_odd` and `k_odd ≤ k`. -/
lemma nat_pos_eq_two_pow_mul_odd {k : ℕ} (hk : 0 < k) :
    ∃ v k_odd : ℕ, Odd k_odd ∧ k = 2 ^ v * k_odd ∧ k_odd ≤ k := by
  refine ⟨k.factorization 2, k / 2 ^ (k.factorization 2), ?_, ?_, Nat.div_le_self _ _⟩
  · have hord := Nat.ordProj_dvd k 2
    have hnot2 : ¬ (2 ∣ k / 2 ^ (k.factorization 2)) :=
      Nat.not_dvd_ordCompl Nat.prime_two hk.ne'
    rw [Nat.odd_iff]
    omega
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)).symm

/-- **Large-`d` Bilinear Reduction (odd-factorized `Δ`)**:
for a fixed nonzero `Δ : ℤ` (`Odd Δ.natAbs`, or odd `d ∣ Δ.natAbs` with odd complementary divisor `k = |Δ| / d ≤ K`),
any bilinear form `∑_{a ∈ S_a} ∑_{d ∈ S_d} α a * β d * (a / d)` with `S_a ⊆ oddSqf A` and
`∀ d ∈ S_d, Odd d ∧ d ∣ Δ.natAbs ∧ Odd (Δ.natAbs / d) ∧ Δ.natAbs / d ≤ K`
reduces via quadratic reciprocity to a small-modulus `k ∈ oddPos K` sum and satisfies the
sharp Heath-Brown bound in `(A, K)` (completely independent of the large scale of `d`!). -/
theorem spin_large_d_bilinear_reduction_odd {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (A K : ℕ) (Δ : ℤ), 1 ≤ A → 1 ≤ K → Δ ≠ 0 →
      ∀ (S_a S_d : Finset ℕ),
        S_a ⊆ oddSqf A →
        (∀ d ∈ S_d, Odd d ∧ d ∣ Δ.natAbs ∧ Odd (Δ.natAbs / d) ∧ Δ.natAbs / d ≤ K) →
        (∀ a ∈ S_a, ∀ d ∈ S_d, Nat.Coprime (Δ.natAbs / d) a) →
      ∀ α β : ℕ → ℂ,
        ‖∑ a ∈ S_a, ∑ d ∈ S_d, α a * β d * (jacobiSym (a : ℤ) d : ℂ)‖ ≤
          C * (((A : ℝ) * (K : ℝ)) ^ ε) *
            (Real.sqrt (A : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (K : ℝ)) *
            Real.sqrt (∑ a ∈ S_a, ‖α a‖ ^ 2) * Real.sqrt (∑ d ∈ S_d, ‖β d‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hSO⟩ := heath_brown_oddSqf_odd_bilinear hε
  refine ⟨4 * C₀, by positivity, fun A K Δ hA hK hΔ S_a S_d hSa hSd hcop α β => ?_⟩
  have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  -- Split S_a and S_d by residue mod 4 to remove the quadratic reciprocity sign
  let Sa1 := S_a.filter (fun a => a % 4 = 1)
  let Sa3 := S_a.filter (fun a => a % 4 = 3)
  let Sd1 := S_d.filter (fun d => d % 4 = 1)
  let Sd3 := S_d.filter (fun d => d % 4 = 3)
  have hpart_a : ∀ F : ℕ → ℂ, (∑ a ∈ S_a, F a) = (∑ a ∈ Sa1, F a) + (∑ a ∈ Sa3, F a) := fun F => by
    have hdisj : Disjoint Sa1 Sa3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hunion : Sa1 ∪ Sa3 = S_a := by
      ext a; simp only [Sa1, Sa3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha
        have hodd : Odd a := by have h := hSa ha; simp only [oddSqf, Finset.mem_filter] at h; exact h.2.1
        have hmod : a % 4 = 1 ∨ a % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
        rcases hmod with h1 | h3
        · exact Or.inl ⟨ha, h1⟩
        · exact Or.inr ⟨ha, h3⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hpart_d : ∀ F : ℕ → ℂ, (∑ d ∈ S_d, F d) = (∑ d ∈ Sd1, F d) + (∑ d ∈ Sd3, F d) := fun F => by
    have hdisj : Disjoint Sd1 Sd3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hunion : Sd1 ∪ Sd3 = S_d := by
      ext d; simp only [Sd1, Sd3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hd
        have hodd : Odd d := (hSd d hd).1
        have hmod : d % 4 = 1 ∨ d % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
        rcases hmod with h1 | h3
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr ⟨hd, h3⟩
    rw [← hunion, Finset.sum_union hdisj]
  -- Bound each of the 4 mod-4 pairs via `jacobiSym_large_d_flip` + `heath_brown_oddSqf_odd_bilinear`
  have hpair : ∀ (Pa Pd : Finset ℕ) (ra rd : ℕ),
      Pa ⊆ S_a → Pd ⊆ S_d → (∀ a ∈ Pa, a % 4 = ra) → (∀ d ∈ Pd, d % 4 = rd) →
      ‖∑ a ∈ Pa, ∑ d ∈ Pd, α a * β d * (jacobiSym (a : ℤ) d : ℂ)‖ ≤
        C₀ * (((A : ℝ) * (K : ℝ)) ^ ε) *
          (Real.sqrt (A : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (K : ℝ)) *
          Real.sqrt (∑ a ∈ S_a, ‖α a‖ ^ 2) * Real.sqrt (∑ d ∈ S_d, ‖β d‖ ^ 2) := by
    intro Pa Pd ra rd hPa hPd hra hrd
    let sgn : ℂ := if ra = 3 ∧ rd = 3 then (-1 : ℂ) else 1
    let α' : ℕ → ℂ := fun a =>
      if a ∈ Pa then α a * (jacobiSym (intSign Δ) a : ℂ) * (jacobiSym Δ a : ℂ) else 0
    -- Map d ∈ Pd bijectively to k = Δ.natAbs / d ∈ oddPos K
    have himg_sub : Pd.image (fun d => Δ.natAbs / d) ⊆ oddPos K := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
      rcases hSd d (hPd hd) with ⟨_, hdvd, hk_odd, hk_le⟩
      have hk_ge1 : 1 ≤ Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk_ge1, hk_le⟩, hk_odd⟩
    have hinj : Set.InjOn (fun d => Δ.natAbs / d) ↑Pd := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ * (Δ.natAbs / d₁) = Δ.natAbs := Nat.mul_div_cancel' (hSd d₁ (hPd hd₁)).2.1
      have h2 : d₂ * (Δ.natAbs / d₂) = Δ.natAbs := Nat.mul_div_cancel' (hSd d₂ (hPd hd₂)).2.1
      have hk_pos : 0 < Δ.natAbs / d₁ := by rcases (hSd d₁ (hPd hd₁)).2.2.1 with ⟨t, ht⟩; omega
      dsimp only at heq
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hk_pos (h1.trans h2.symm)
    let β' : ℕ → ℂ := fun k =>
      if k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd then
        β (Δ.natAbs / k) * (if k % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1)
      else 0
    have hflip_sum :
        (∑ a ∈ Pa, ∑ d ∈ Pd, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) =
        sgn * ∑ a ∈ oddSqf A, ∑ k ∈ oddPos K, α' a * β' k * (jacobiSym (a : ℤ) k : ℂ) := by
      have hPa_sub : Pa ⊆ oddSqf A := hPa.trans hSa
      symm
      rw [Finset.mul_sum, ← Finset.sum_subset hPa_sub (fun a _ hnot => by simp [α', hnot])]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_odd : Odd a := by have h := hSa (hPa ha); simp only [oddSqf, Finset.mem_filter] at h; exact h.2.1
      rw [Finset.mul_sum, ← Finset.sum_subset himg_sub (fun k _ hnot => by
        have hnf : ¬ (k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd) := by
          rintro ⟨hkdvd, hdiv_mem⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨Δ.natAbs / k, hdiv_mem, ?_⟩
          have hd_pos : 0 < Δ.natAbs / k := by
            rcases (hSd _ (hPd hdiv_mem)).1 with ⟨t, ht⟩; omega
          have hmul : (Δ.natAbs / k) * k = Δ.natAbs := Nat.div_mul_cancel hkdvd
          exact Nat.div_eq_of_eq_mul_right hd_pos hmul.symm
        dsimp only [β']; rw [if_neg hnf]; simp)]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rcases hSd d (hPd hd) with ⟨hd_odd, hdvd, hk_odd, _⟩
      have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [α', β']
      rw [if_pos ha, if_pos ⟨hkdvd, hdiv_inv.symm ▸ hd⟩, hdiv_inv]
      dsimp only [sgn]
      have hflip := jacobiSym_large_d_flip ha_odd hd_odd hfac (hcop a (hPa ha) d (hPd hd))
      have hrec_k : jacobiSym ((Δ.natAbs / d : ℕ) : ℤ) a =
          (if (Δ.natAbs / d) % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (a : ℤ) (Δ.natAbs / d) := by
        simpa [and_comm] using jacobiSym_reciprocity_mod4 ha_odd hk_odd
      rw [hrec_k] at hflip
      have hcast_flip : (jacobiSym (a : ℤ) d : ℂ) =
          (if ra = 3 ∧ rd = 3 then (-1 : ℂ) else 1) *
          (jacobiSym (intSign Δ) a : ℂ) *
          ((if (Δ.natAbs / d) % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1) * (jacobiSym (a : ℤ) (Δ.natAbs / d) : ℂ)) *
          (jacobiSym Δ a : ℂ) := by
        rw [hflip, hra a ha, hrd d hd]; push_cast
        split_ifs <;> simp <;> ring
      rw [hcast_flip]; ring
    have hα'_le : (∑ a ∈ oddSqf A, ‖α' a‖ ^ 2) ≤ ∑ a ∈ S_a, ‖α a‖ ^ 2 := by
      have hPa_sub : Pa ⊆ oddSqf A := hPa.trans hSa
      rw [← Finset.sum_subset hPa_sub (fun a _ hnot => by simp [α', hnot])]
      refine (Finset.sum_le_sum (fun a ha => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPa (fun _ _ _ => sq_nonneg _))
      dsimp only [α']; rw [if_pos ha, norm_mul, norm_mul, mul_pow, mul_pow]
      have hj1 : ‖(jacobiSym (intSign Δ) a : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (intSign Δ) a with h | h | h <;> (rw [h]; norm_num)
      have hj2 : ‖(jacobiSym Δ a : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy Δ a with h | h | h <;> (rw [h]; norm_num)
      have h1 : ‖(jacobiSym (intSign Δ) a : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj1
      have h2 : ‖(jacobiSym Δ a : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj2
      calc ‖α a‖ ^ 2 * ‖(jacobiSym (intSign Δ) a : ℂ)‖ ^ 2 * ‖(jacobiSym Δ a : ℂ)‖ ^ 2
          ≤ ‖α a‖ ^ 2 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 (sq_nonneg _) (by positivity)
        _ = ‖α a‖ ^ 2 := by ring
    have hβ'_le : (∑ k ∈ oddPos K, ‖β' k‖ ^ 2) ≤ ∑ d ∈ S_d, ‖β d‖ ^ 2 := by
      rw [← Finset.sum_subset himg_sub (fun k _ hnot => by
        have hnf : ¬ (k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd) := by
          rintro ⟨hkdvd, hdiv_mem⟩; apply hnot
          refine Finset.mem_image.mpr ⟨Δ.natAbs / k, hdiv_mem, ?_⟩
          have hd_pos : 0 < Δ.natAbs / k := by rcases (hSd _ (hPd hdiv_mem)).1 with ⟨t, ht⟩; omega
          exact Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel hkdvd).symm
        dsimp only [β']; rw [if_neg hnf]; simp)]
      rw [Finset.sum_image hinj]
      refine (Finset.sum_le_sum (fun d hd => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPd (fun _ _ _ => sq_nonneg _))
      rcases hSd d (hPd hd) with ⟨hd_odd, hdvd, hk_odd, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [β']; rw [if_pos ⟨hkdvd, hdiv_inv.symm ▸ hd⟩, hdiv_inv, norm_mul, mul_pow]
      have hs : ‖if (Δ.natAbs / d) % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1‖ = 1 := by split_ifs <;> simp
      rw [hs]; ring_nf; exact le_rfl
    have hsgn : ‖sgn‖ = 1 := by dsimp only [sgn]; split_ifs <;> simp
    rw [hflip_sum, norm_mul, hsgn, one_mul]
    have hso := hSO A K hA hK α' β'
    refine hso.trans ?_
    have h1 := Real.sqrt_le_sqrt hα'_le
    have h2 := Real.sqrt_le_sqrt hβ'_le
    gcongr
  -- Combine the 4 mod-4 slices
  have h4split : (∑ a ∈ S_a, ∑ d ∈ S_d, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) =
      (∑ a ∈ Sa1, ∑ d ∈ Sd1, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) +
      (∑ a ∈ Sa1, ∑ d ∈ Sd3, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) +
      (∑ a ∈ Sa3, ∑ d ∈ Sd1, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) +
      (∑ a ∈ Sa3, ∑ d ∈ Sd3, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) := by
    rw [hpart_a (fun a => ∑ d ∈ S_d, α a * β d * (jacobiSym (a : ℤ) d : ℂ))]
    simp_rw [hpart_d (fun d => α _ * β d * (jacobiSym (_ : ℤ) d : ℂ)), Finset.sum_add_distrib]; ring
  have h11 := hpair Sa1 Sd1 1 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h13 := hpair Sa1 Sd3 1 3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h31 := hpair Sa3 Sd1 3 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h33 := hpair Sa3 Sd3 3 3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have htri4 : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := fun z₁ z₂ z₃ z₄ => by
    linarith [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  rw [h4split]
  refine (htri4 _ _ _ _).trans ?_
  linarith

/-- **Large-`d` Bilinear Reduction (squarefree `Δ.natAbs` sharp form)**:
when `k = Δ.natAbs / d` is odd and squarefree (`k ≤ K`, e.g., `d > X^(2/3)` and `|Δ| ≤ X` gives `K < X^(1/3)`),
achieves the full Heath-Brown `(√A + √K)` bound independent of `d`! -/
theorem spin_large_d_bilinear_reduction_sqf {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (A K : ℕ) (Δ : ℤ), 1 ≤ A → 1 ≤ K → Δ ≠ 0 →
      ∀ (S_a S_d : Finset ℕ),
        S_a ⊆ oddSqf A →
        (∀ d ∈ S_d, Odd d ∧ d ∣ Δ.natAbs ∧ Odd (Δ.natAbs / d) ∧ Squarefree (Δ.natAbs / d) ∧ Δ.natAbs / d ≤ K) →
        (∀ a ∈ S_a, ∀ d ∈ S_d, Nat.Coprime (Δ.natAbs / d) a) →
      ∀ α β : ℕ → ℂ,
        ‖∑ a ∈ S_a, ∑ d ∈ S_d, α a * β d * (jacobiSym (a : ℤ) d : ℂ)‖ ≤
          C * (((A : ℝ) * (K : ℝ)) ^ ε) * (Real.sqrt (A : ℝ) + Real.sqrt (K : ℝ)) *
            Real.sqrt (∑ a ∈ S_a, ‖α a‖ ^ 2) * Real.sqrt (∑ d ∈ S_d, ‖β d‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hHB⟩ := heath_brown_quad_large_sieve_bilinear hε
  refine ⟨4 * C₀, by positivity, fun A K Δ hA hK hΔ S_a S_d hSa hSd hcop α β => ?_⟩
  let Sa1 := S_a.filter (fun a => a % 4 = 1)
  let Sa3 := S_a.filter (fun a => a % 4 = 3)
  let Sd1 := S_d.filter (fun d => d % 4 = 1)
  let Sd3 := S_d.filter (fun d => d % 4 = 3)
  have hpart_a : ∀ F : ℕ → ℂ, (∑ a ∈ S_a, F a) = (∑ a ∈ Sa1, F a) + (∑ a ∈ Sa3, F a) := fun F => by
    have hdisj : Disjoint Sa1 Sa3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hunion : Sa1 ∪ Sa3 = S_a := by
      ext a; simp only [Sa1, Sa3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha
        have hodd : Odd a := by have h := hSa ha; simp only [oddSqf, Finset.mem_filter] at h; exact h.2.1
        have hmod : a % 4 = 1 ∨ a % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
        rcases hmod with h1 | h3
        · exact Or.inl ⟨ha, h1⟩
        · exact Or.inr ⟨ha, h3⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hpart_d : ∀ F : ℕ → ℂ, (∑ d ∈ S_d, F d) = (∑ d ∈ Sd1, F d) + (∑ d ∈ Sd3, F d) := fun F => by
    have hdisj : Disjoint Sd1 Sd3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hunion : Sd1 ∪ Sd3 = S_d := by
      ext d; simp only [Sd1, Sd3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hd
        have hodd : Odd d := (hSd d hd).1
        have hmod : d % 4 = 1 ∨ d % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
        rcases hmod with h1 | h3
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr ⟨hd, h3⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hpair : ∀ (Pa Pd : Finset ℕ) (ra rd : ℕ),
      Pa ⊆ S_a → Pd ⊆ S_d → (∀ a ∈ Pa, a % 4 = ra) → (∀ d ∈ Pd, d % 4 = rd) →
      ‖∑ a ∈ Pa, ∑ d ∈ Pd, α a * β d * (jacobiSym (a : ℤ) d : ℂ)‖ ≤
        C₀ * (((A : ℝ) * (K : ℝ)) ^ ε) * (Real.sqrt (A : ℝ) + Real.sqrt (K : ℝ)) *
          Real.sqrt (∑ a ∈ S_a, ‖α a‖ ^ 2) * Real.sqrt (∑ d ∈ S_d, ‖β d‖ ^ 2) := by
    intro Pa Pd ra rd hPa hPd hra hrd
    let sgn : ℂ := if ra = 3 ∧ rd = 3 then (-1 : ℂ) else 1
    let α' : ℕ → ℂ := fun a =>
      if a ∈ Pa then α a * (jacobiSym (intSign Δ) a : ℂ) * (jacobiSym Δ a : ℂ) else 0
    have himg_sub : Pd.image (fun d => Δ.natAbs / d) ⊆ oddSqf K := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
      rcases hSd d (hPd hd) with ⟨_, _, hk_odd, hk_sqf, hk_le⟩
      have hk_ge1 : 1 ≤ Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
      simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk_ge1, hk_le⟩, hk_odd, hk_sqf⟩
    have hinj : Set.InjOn (fun d => Δ.natAbs / d) ↑Pd := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ * (Δ.natAbs / d₁) = Δ.natAbs := Nat.mul_div_cancel' (hSd d₁ (hPd hd₁)).2.1
      have h2 : d₂ * (Δ.natAbs / d₂) = Δ.natAbs := Nat.mul_div_cancel' (hSd d₂ (hPd hd₂)).2.1
      have hk_pos : 0 < Δ.natAbs / d₁ := by rcases (hSd d₁ (hPd hd₁)).2.2.1 with ⟨t, ht⟩; omega
      dsimp only at heq
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hk_pos (h1.trans h2.symm)
    let β' : ℕ → ℂ := fun k =>
      if k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd then
        β (Δ.natAbs / k) * (if k % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1)
      else 0
    have hflip_sum :
        (∑ a ∈ Pa, ∑ d ∈ Pd, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) =
        sgn * ∑ a ∈ oddSqf A, ∑ k ∈ oddSqf K, α' a * β' k * (jacobiSym (a : ℤ) k : ℂ) := by
      have hPa_sub : Pa ⊆ oddSqf A := hPa.trans hSa
      symm
      rw [Finset.mul_sum, ← Finset.sum_subset hPa_sub (fun a _ hnot => by simp [α', hnot])]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_odd : Odd a := by have h := hSa (hPa ha); simp only [oddSqf, Finset.mem_filter] at h; exact h.2.1
      rw [Finset.mul_sum, ← Finset.sum_subset himg_sub (fun k _ hnot => by
        have hnf : ¬ (k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd) := by
          rintro ⟨hkdvd, hdiv_mem⟩; apply hnot
          refine Finset.mem_image.mpr ⟨Δ.natAbs / k, hdiv_mem, ?_⟩
          have hd_pos : 0 < Δ.natAbs / k := by rcases (hSd _ (hPd hdiv_mem)).1 with ⟨t, ht⟩; omega
          exact Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel hkdvd).symm
        dsimp only [β']; rw [if_neg hnf]; simp)]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rcases hSd d (hPd hd) with ⟨hd_odd, hdvd, hk_odd, _, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [α', β']
      rw [if_pos ha, if_pos ⟨hkdvd, hdiv_inv.symm ▸ hd⟩, hdiv_inv]
      dsimp only [sgn]
      have hflip := jacobiSym_large_d_flip ha_odd hd_odd hfac (hcop a (hPa ha) d (hPd hd))
      have hrec_k : jacobiSym ((Δ.natAbs / d : ℕ) : ℤ) a =
          (if (Δ.natAbs / d) % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (a : ℤ) (Δ.natAbs / d) := by
        simpa [and_comm] using jacobiSym_reciprocity_mod4 ha_odd hk_odd
      rw [hrec_k] at hflip
      have hcast_flip : (jacobiSym (a : ℤ) d : ℂ) =
          (if ra = 3 ∧ rd = 3 then (-1 : ℂ) else 1) *
          (jacobiSym (intSign Δ) a : ℂ) *
          ((if (Δ.natAbs / d) % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1) * (jacobiSym (a : ℤ) (Δ.natAbs / d) : ℂ)) *
          (jacobiSym Δ a : ℂ) := by
        rw [hflip, hra a ha, hrd d hd]; push_cast
        split_ifs <;> simp <;> ring
      rw [hcast_flip]; ring
    have hα'_le : (∑ a ∈ oddSqf A, ‖α' a‖ ^ 2) ≤ ∑ a ∈ S_a, ‖α a‖ ^ 2 := by
      have hPa_sub : Pa ⊆ oddSqf A := hPa.trans hSa
      rw [← Finset.sum_subset hPa_sub (fun a _ hnot => by simp [α', hnot])]
      refine (Finset.sum_le_sum (fun a ha => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPa (fun _ _ _ => sq_nonneg _))
      dsimp only [α']; rw [if_pos ha, norm_mul, norm_mul, mul_pow, mul_pow]
      have hj1 : ‖(jacobiSym (intSign Δ) a : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (intSign Δ) a with h | h | h <;> (rw [h]; norm_num)
      have hj2 : ‖(jacobiSym Δ a : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy Δ a with h | h | h <;> (rw [h]; norm_num)
      have h1 : ‖(jacobiSym (intSign Δ) a : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj1
      have h2 : ‖(jacobiSym Δ a : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj2
      calc ‖α a‖ ^ 2 * ‖(jacobiSym (intSign Δ) a : ℂ)‖ ^ 2 * ‖(jacobiSym Δ a : ℂ)‖ ^ 2
          ≤ ‖α a‖ ^ 2 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 (sq_nonneg _) (by positivity)
        _ = ‖α a‖ ^ 2 := by ring
    have hβ'_le : (∑ k ∈ oddSqf K, ‖β' k‖ ^ 2) ≤ ∑ d ∈ S_d, ‖β d‖ ^ 2 := by
      rw [← Finset.sum_subset himg_sub (fun k _ hnot => by
        have hnf : ¬ (k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd) := by
          rintro ⟨hkdvd, hdiv_mem⟩; apply hnot
          refine Finset.mem_image.mpr ⟨Δ.natAbs / k, hdiv_mem, ?_⟩
          have hd_pos : 0 < Δ.natAbs / k := by rcases (hSd _ (hPd hdiv_mem)).1 with ⟨t, ht⟩; omega
          exact Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel hkdvd).symm
        dsimp only [β']; rw [if_neg hnf]; simp)]
      rw [Finset.sum_image hinj]
      refine (Finset.sum_le_sum (fun d hd => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPd (fun _ _ _ => sq_nonneg _))
      rcases hSd d (hPd hd) with ⟨_, hdvd, hk_odd, _, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [β']; rw [if_pos ⟨hkdvd, hdiv_inv.symm ▸ hd⟩, hdiv_inv, norm_mul, mul_pow]
      have hs : ‖if (Δ.natAbs / d) % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1‖ = 1 := by split_ifs <;> simp
      rw [hs]; ring_nf; exact le_rfl
    have hsgn : ‖sgn‖ = 1 := by dsimp only [sgn]; split_ifs <;> simp
    rw [hflip_sum, norm_mul, hsgn, one_mul]
    have hhb := hHB A K hA hK α' β'
    refine hhb.trans ?_
    have h1 := Real.sqrt_le_sqrt hα'_le
    have h2 := Real.sqrt_le_sqrt hβ'_le
    gcongr
  have h4split : (∑ a ∈ S_a, ∑ d ∈ S_d, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) =
      (∑ a ∈ Sa1, ∑ d ∈ Sd1, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) +
      (∑ a ∈ Sa1, ∑ d ∈ Sd3, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) +
      (∑ a ∈ Sa3, ∑ d ∈ Sd1, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) +
      (∑ a ∈ Sa3, ∑ d ∈ Sd3, α a * β d * (jacobiSym (a : ℤ) d : ℂ)) := by
    rw [hpart_a (fun a => ∑ d ∈ S_d, α a * β d * (jacobiSym (a : ℤ) d : ℂ))]
    simp_rw [hpart_d (fun d => α _ * β d * (jacobiSym (_ : ℤ) d : ℂ)), Finset.sum_add_distrib]; ring
  have h11 := hpair Sa1 Sd1 1 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h13 := hpair Sa1 Sd3 1 3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h31 := hpair Sa3 Sd1 3 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h33 := hpair Sa3 Sd3 3 3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have htri4 : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := fun z₁ z₂ z₃ z₄ => by
    linarith [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  rw [h4split]
  refine (htri4 _ _ _ _).trans ?_
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
