import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLi
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LatticeMultiplicity

/-!
# Spin Reciprocity and Heath-Brown Bilinear Cancellation for Heath-Brown and Li (2017)

This module connects the Friedlander-Iwaniec Gaussian spin symbol `gSpin`, the 2D lattice
determinant `detIm w₁ w₂ = w₁.im * w₂.re - w₁.re * w₂.im`, quadratic reciprocity flips for
large odd divisors `d ∣ Δ`, and unconditional Heath-Brown (1995) bilinear cancellation bounds
from `QuadLargeSieveHBLi`.

Main exported results:
1. `gImDet`, `detIm_eq_gImDet_swap`, `detIm_eq_neg_gImDet`,
   `spin_mul_jacobi_re_eq_jacobi_imDet`, `jacobi_imDet_eq_spin_mul`, `jacobi_detIm_eq_spin_mul`:
   exact algebraic identities linking `(detIm w z / |w.re|)` to `gSpin w * (z.re / |w.re|)`.
2. `jacobiSym_large_d_flip`, `jacobiSym_large_d_flip_2adic`,
   `spin_large_d_reciprocity_z2`, `spin_large_d_reciprocity_z1`, `complementary_divisor_lt_cube_root`:
   quadratic reciprocity flip replacing large divisor `d` (`|Δ| = d * k`) by small `k` and `gSpin`.
3. `spin_large_d_bilinear_reduction_odd` and `spin_large_d_bilinear_reduction_sqf`:
   sharp Heath-Brown cancellation on large-`d` bilinear sums in terms of small complementary scale `K`.
4. `jacobi_bilinear_any_int_odd_linf` and `jacobi_bilinear_mod4_hb_bound`:
   unconditional Heath-Brown upgrade of `JacobiBilinearCancellation.jacobi_bilinear_mod4_abs_bound`
   achieving `((M * N)^ε) * (M * √N + √M * N)` across all scales `M, N ≥ 1` (eliminating the
   Pólya-Vinogradov `M^(3/2) * √N` barrier).
5. `gaussian_jacobi_re_bilinear_l2`, `primaryPrimitiveSet_jacobi_re_bilinear_l2`,
   `primaryPrimitiveSet_detIm_bilinear_l2`, `primaryPrimitiveSet_jacobi_re_bilinear_linf`, and
   `primaryPrimitiveSet_detIm_bilinear_linf`:
   unconditional power-saving L2 (`M^(1/2) * N^(3/8) + M^(3/8) * N^(1/2)`) and L-infinity
   (`M * N^(3/4) + M^(3/4) * N`) bilinear cancellation over `primaryPrimitiveSet M × primaryPrimitiveSet N`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Real Complex Finset

/-! ## Section 1: Imaginary Determinant `gImDet`, `detIm`, and Gaussian Spin Identities -/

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

/-- Relation to `LatticeMultiplicity.detIm`: `detIm w₁ w₂ = gImDet w₂ w₁`. -/
lemma detIm_eq_gImDet_swap (w₁ w₂ : GaussianInt) :
    detIm w₁ w₂ = gImDet w₂ w₁ := by
  unfold detIm
  rw [gImDet_eq]
  ring

/-- Relation to `LatticeMultiplicity.detIm`: `detIm w₁ w₂ = -gImDet w₁ w₂`. -/
lemma detIm_eq_neg_gImDet (w₁ w₂ : GaussianInt) :
    detIm w₁ w₂ = -gImDet w₁ w₂ := by
  rw [detIm_eq_gImDet_swap, gImDet_antisymm]

/-- **Spin-Determinant Identity (in `z₂`)**:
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

/-- **Spin-Determinant Identity (in `z₁`)**:
for any primitive Gaussian integer `z₁` and any `z₂`,
`jacobiSym z₂.re z₁.re.natAbs = gSpin z₁ * jacobiSym (-gImDet z₁ z₂) z₁.re.natAbs`. -/
theorem spin_mul_jacobi_re_eq_jacobi_imDet_symm {z₁ z₂ : GaussianInt} (hprim₁ : IsPrimitive z₁) :
    jacobiSym z₂.re z₁.re.natAbs = gSpin z₁ * jacobiSym (-gImDet z₁ z₂) z₁.re.natAbs := by
  rw [← gImDet_antisymm z₁ z₂]
  exact spin_mul_jacobi_re_eq_jacobi_imDet hprim₁

/-- Corollary for `gImDet`: `jacobiSym (gImDet z₁ z₂) z₂.re.natAbs = gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs`. -/
lemma jacobi_imDet_eq_spin_mul {z₁ z₂ : GaussianInt} (hprim₂ : IsPrimitive z₂) :
    jacobiSym (gImDet z₁ z₂) z₂.re.natAbs = gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs := by
  have h := spin_mul_jacobi_re_eq_jacobi_imDet (z₁ := z₁) hprim₂
  have hsq : gSpin z₂ ^ 2 = 1 := gSpin_sq_eq_one hprim₂
  calc jacobiSym (gImDet z₁ z₂) z₂.re.natAbs
      = 1 * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs := (one_mul _).symm
    _ = gSpin z₂ ^ 2 * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs := by rw [hsq]
    _ = gSpin z₂ * (gSpin z₂ * jacobiSym (gImDet z₁ z₂) z₂.re.natAbs) := by ring
    _ = gSpin z₂ * jacobiSym z₁.re z₂.re.natAbs := by rw [← h]

/-- Corollary for `detIm`: for any primitive `w` and any `z`,
`jacobiSym (detIm w z) w.re.natAbs = gSpin w * jacobiSym z.re w.re.natAbs`. -/
theorem jacobi_detIm_eq_spin_mul {w z : GaussianInt} (hprim : IsPrimitive w) :
    jacobiSym (detIm w z) w.re.natAbs = gSpin w * jacobiSym z.re w.re.natAbs := by
  rw [detIm_eq_gImDet_swap]
  exact jacobi_imDet_eq_spin_mul hprim

/-! ## Section 2: Large-`d` Quadratic Reciprocity Flip (`|Δ| = d * k`) -/

/-- Exact sign function for an integer `Δ`. -/
def intSign (Δ : ℤ) : ℤ := if 0 ≤ Δ then 1 else -1

lemma intSign_mul_natAbs (Δ : ℤ) : intSign Δ * (Δ.natAbs : ℤ) = Δ := by
  unfold intSign
  split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · have hlt : Δ < 0 := lt_of_not_ge h
    have h1 := Int.ofNat_natAbs_of_nonpos hlt.le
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

/-- **Spin Large-`d` Reciprocity Reduction (in `z₂`)**:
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

/-- **Spin Large-`d` Reciprocity Reduction (in `z₁`)**:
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
      _ = jacobiSym (-1 : ℤ) z₁.re.natAbs *
          (jacobiSym (-1 : ℤ) z₁.re.natAbs * jacobiSym (gImDet z₁ z₂) z₁.re.natAbs) := by ring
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
  by_contra hlt
  have hge : X ^ ((1 : ℝ) / 3) ≤ (k : ℝ) := le_of_not_gt hlt
  have h1 : X ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 3) < (d : ℝ) * (k : ℝ) :=
    calc X ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 3)
        < (d : ℝ) * X ^ ((1 : ℝ) / 3) := mul_lt_mul_of_pos_right hd_gt (by positivity)
      _ ≤ (d : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hge hd_pos.le
  linarith

/-! ## Section 3: Large-`d` Bilinear Cancellation via Small-Modulus `k` and `QuadLargeSieveHBLi` -/

/-- Decompose a positive integer `k` into `2 ^ v * k_odd` with `Odd k_odd` and `k_odd ≤ k`. -/
lemma nat_pos_eq_two_pow_mul_odd {k : ℕ} (hk : 0 < k) :
    ∃ v k_odd : ℕ, Odd k_odd ∧ k = 2 ^ v * k_odd ∧ k_odd ≤ k := by
  refine ⟨k.factorization 2, k / 2 ^ (k.factorization 2), ?_, ?_, Nat.div_le_self _ _⟩
  · have hnot2 : ¬ (2 ∣ k / 2 ^ (k.factorization 2)) :=
      Nat.not_dvd_ordCompl Nat.prime_two hk.ne'
    rw [Nat.odd_iff]
    omega
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)).symm

/-- **Large-`d` Bilinear Reduction (odd complementary divisor `k = |Δ| / d ≤ K`)**:
reduces via quadratic reciprocity to a small-modulus `k ∈ oddPos K` sum and satisfies the
sharp Heath-Brown bound in `(A, K)`, independent of the large scale of `d`. -/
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
  refine ⟨4 * C₀, by positivity, fun A K Δ hA hK _ S_a S_d hSa hSd hcop α β => ?_⟩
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
        C₀ * (((A : ℝ) * (K : ℝ)) ^ ε) *
          (Real.sqrt (A : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (K : ℝ)) *
          Real.sqrt (∑ a ∈ S_a, ‖α a‖ ^ 2) * Real.sqrt (∑ d ∈ S_d, ‖β d‖ ^ 2) := by
    intro Pa Pd ra rd hPa hPd hra hrd
    let sgn : ℂ := if ra = 3 ∧ rd = 3 then (-1 : ℂ) else 1
    let α' : ℕ → ℂ := fun a =>
      if a ∈ Pa then α a * (jacobiSym (intSign Δ) a : ℂ) * (jacobiSym Δ a : ℂ) else 0
    have himg_sub : Pd.image (fun d => Δ.natAbs / d) ⊆ oddPos K := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
      rcases hSd d (hPd hd) with ⟨_, _, hk_odd, hk_le⟩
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
      rw [Finset.mul_sum, ← Finset.sum_subset hPa_sub (fun a _ hnot => by
        dsimp only [α']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp)]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_odd : Odd a := by have h := hSa (hPa ha); simp only [oddSqf, Finset.mem_filter] at h; exact h.2.1
      rw [Finset.mul_sum, ← Finset.sum_subset himg_sub (fun k _ hnot => by
        have hnf : ¬ (k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd) := by
          rintro ⟨hkdvd, hdiv_mem⟩; apply hnot
          refine Finset.mem_image.mpr ⟨Δ.natAbs / k, hdiv_mem, ?_⟩
          have hd_pos : 0 < Δ.natAbs / k := by rcases (hSd _ (hPd hdiv_mem)).1 with ⟨t, ht⟩; omega
          exact Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel hkdvd).symm
        dsimp only [β']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnf)]; simp)]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rcases hSd d (hPd hd) with ⟨hd_odd, hdvd, hk_odd, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [α', β']
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_left_of_eq_true _ _ (eq_true (⟨hkdvd, hdiv_inv.symm ▸ hd⟩ : (Δ.natAbs / d) ∣ Δ.natAbs ∧ _)),
        hdiv_inv]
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
        split_ifs <;> simp
      rw [hcast_flip]; ring
    have hα'_le : (∑ a ∈ oddSqf A, ‖α' a‖ ^ 2) ≤ ∑ a ∈ S_a, ‖α a‖ ^ 2 := by
      have hPa_sub : Pa ⊆ oddSqf A := hPa.trans hSa
      rw [← Finset.sum_subset hPa_sub (fun a _ hnot => by
        dsimp only [α']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp)]
      refine (Finset.sum_le_sum (fun a ha => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPa (fun _ _ _ => sq_nonneg _))
      dsimp only [α']; rw [ite_eq_left_of_eq_true _ _ (eq_true ha), norm_mul, norm_mul, mul_pow, mul_pow]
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
        dsimp only [β']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnf)]; simp)]
      rw [Finset.sum_image hinj]
      refine (Finset.sum_le_sum (fun d hd => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPd (fun _ _ _ => sq_nonneg _))
      rcases hSd d (hPd hd) with ⟨_, hdvd, hk_odd, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [β']
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨hkdvd, hdiv_inv.symm ▸ hd⟩ : (Δ.natAbs / d) ∣ Δ.natAbs ∧ _)),
        hdiv_inv, norm_mul, mul_pow]
      have hs : ‖if (Δ.natAbs / d) % 4 = 3 ∧ ra = 3 then (-1 : ℂ) else 1‖ = 1 := by split_ifs <;> simp
      rw [hs]; ring_nf; exact le_rfl
    have hsgn : ‖sgn‖ = 1 := by dsimp only [sgn]; split_ifs <;> simp
    rw [hflip_sum, norm_mul, hsgn, one_mul]
    have hso := hSO A K hA hK α' β'
    refine hso.trans ?_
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

/-- **Large-`d` Bilinear Reduction (squarefree complementary divisor `k = |Δ| / d ≤ K`)**:
achieves the full Heath-Brown `(√A + √K)` bound independent of `d`. -/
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
  refine ⟨4 * C₀, by positivity, fun A K Δ hA hK _ S_a S_d hSa hSd hcop α β => ?_⟩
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
      rw [Finset.mul_sum, ← Finset.sum_subset hPa_sub (fun a _ hnot => by
        dsimp only [α']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp)]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_odd : Odd a := by have h := hSa (hPa ha); simp only [oddSqf, Finset.mem_filter] at h; exact h.2.1
      rw [Finset.mul_sum, ← Finset.sum_subset himg_sub (fun k _ hnot => by
        have hnf : ¬ (k ∣ Δ.natAbs ∧ Δ.natAbs / k ∈ Pd) := by
          rintro ⟨hkdvd, hdiv_mem⟩; apply hnot
          refine Finset.mem_image.mpr ⟨Δ.natAbs / k, hdiv_mem, ?_⟩
          have hd_pos : 0 < Δ.natAbs / k := by rcases (hSd _ (hPd hdiv_mem)).1 with ⟨t, ht⟩; omega
          exact Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel hkdvd).symm
        dsimp only [β']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnf)]; simp)]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rcases hSd d (hPd hd) with ⟨hd_odd, hdvd, hk_odd, _, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [α', β']
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_left_of_eq_true _ _ (eq_true (⟨hkdvd, hdiv_inv.symm ▸ hd⟩ : (Δ.natAbs / d) ∣ Δ.natAbs ∧ _)),
        hdiv_inv]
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
        split_ifs <;> simp
      rw [hcast_flip]; ring
    have hα'_le : (∑ a ∈ oddSqf A, ‖α' a‖ ^ 2) ≤ ∑ a ∈ S_a, ‖α a‖ ^ 2 := by
      have hPa_sub : Pa ⊆ oddSqf A := hPa.trans hSa
      rw [← Finset.sum_subset hPa_sub (fun a _ hnot => by
        dsimp only [α']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp)]
      refine (Finset.sum_le_sum (fun a ha => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPa (fun _ _ _ => sq_nonneg _))
      dsimp only [α']; rw [ite_eq_left_of_eq_true _ _ (eq_true ha), norm_mul, norm_mul, mul_pow, mul_pow]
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
        dsimp only [β']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnf)]; simp)]
      rw [Finset.sum_image hinj]
      refine (Finset.sum_le_sum (fun d hd => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hPd (fun _ _ _ => sq_nonneg _))
      rcases hSd d (hPd hd) with ⟨_, hdvd, hk_odd, _, _⟩
      have hfac : Δ.natAbs = d * (Δ.natAbs / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkdvd : (Δ.natAbs / d) ∣ Δ.natAbs := ⟨d, by rw [mul_comm]; exact hfac⟩
      have hdiv_inv : Δ.natAbs / (Δ.natAbs / d) = d := by
        have hk_pos : 0 < Δ.natAbs / d := by rcases hk_odd with ⟨t, ht⟩; omega
        exact Nat.div_eq_of_eq_mul_left hk_pos hfac
      dsimp only [β']
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨hkdvd, hdiv_inv.symm ▸ hd⟩ : (Δ.natAbs / d) ∣ Δ.natAbs ∧ _)),
        hdiv_inv, norm_mul, mul_pow]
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

/-! ## Section 4: Unconditional Heath-Brown Upgrade of `jacobi_bilinear_mod4_abs_bound` -/

/-- Bijection between `Finset.Icc 1 N` and pairs `(v, k)` with `v ∈ Finset.range (Nat.log 2 N + 1)`
and `k ∈ oddPos (N / 2 ^ v)` via `(v, k) ↦ 2 ^ v * k`. -/
lemma sum_Icc_two_pow_odd_split {α : Type*} [AddCommMonoid α] (N : ℕ) (F : ℕ → α) :
    (∑ n ∈ Finset.Icc 1 N, F n) =
      ∑ v ∈ Finset.range (Nat.log 2 N + 1), ∑ k ∈ oddPos (N / 2 ^ v), F (2 ^ v * k) := by
  have hsig : (∑ v ∈ Finset.range (Nat.log 2 N + 1), ∑ k ∈ oddPos (N / 2 ^ v), F (2 ^ v * k)) =
      ∑ p ∈ (Finset.range (Nat.log 2 N + 1)).sigma (fun v => oddPos (N / 2 ^ v)), F (2 ^ p.1 * p.2) :=
    (Finset.sum_sigma (Finset.range (Nat.log 2 N + 1)) (fun v => oddPos (N / 2 ^ v))
      (fun (p : Σ _v : ℕ, ℕ) => F (2 ^ p.1 * p.2))).symm
  rw [hsig]
  symm
  refine Finset.sum_bij (fun (p : Σ _v : ℕ, ℕ) _ => 2 ^ p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨v, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, oddPos, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨_, ⟨hk1, hk_le⟩, _⟩
    exact ⟨Nat.mul_pos (by positivity) hk1,
      (Nat.mul_le_mul_left (2 ^ v) hk_le).trans (Nat.mul_div_le N (2 ^ v))⟩
  · rintro ⟨v₁, k₁⟩ hp₁ ⟨v₂, k₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, oddPos, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    dsimp only at heq
    have hk1_ne : k₁ ≠ 0 := by omega
    have hk2_ne : k₂ ≠ 0 := by omega
    have hnot1 : ¬ (2 ∣ k₁) := by have := Nat.odd_iff.mp hp₁.2.2; omega
    have hnot2 : ¬ (2 ∣ k₂) := by have := Nat.odd_iff.mp hp₂.2.2; omega
    have hv_eq : v₁ = v₂ := by
      have hf1 : (2 ^ v₁ * k₁).factorization 2 = v₁ := by
        rw [Nat.factorization_mul (by positivity) hk1_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnot1, add_zero]
      have hf2 : (2 ^ v₂ * k₂).factorization 2 = v₂ := by
        rw [Nat.factorization_mul (by positivity) hk2_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
      rw [← hf1, ← hf2, heq]
    subst hv_eq
    have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ v₁) heq
    subst hk_eq; rfl
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn_le⟩
    set v := n.factorization 2
    set k := n / 2 ^ v
    have hdvd : 2 ^ v ∣ n := Nat.ordProj_dvd n 2
    have hmul : 2 ^ v * k = n := Nat.mul_div_cancel' hdvd
    have hv_le : v ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2) ((Nat.le_of_dvd hn1 hdvd).trans hn_le)
    have hk_odd : Odd k := by
      have hnot2 : ¬ (2 ∣ k) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      rw [Nat.odd_iff]; omega
    have hk1 : 1 ≤ k := by rcases hk_odd with ⟨t, ht⟩; omega
    have hk_le : k ≤ N / 2 ^ v := Nat.div_le_div_right hn_le
    refine ⟨⟨v, k⟩, ?_, hmul⟩
    simp only [Finset.mem_sigma, Finset.mem_range, oddPos, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨hk1, hk_le⟩, hk_odd⟩

/-- **Complex L-infinity Heath-Brown Bilinear Bound for Arbitrary Positive `n ≤ N` and Odd `m ≤ M`**:
decomposes `n = 2 ^ v * k` (`v ≤ log_2 N`, `k ∈ oddPos (N / 2 ^ v)`) and applies
`heath_brown_odd_bilinear_linf_general` to each 2-adic layer without reciprocity sign loss. -/
theorem jacobi_bilinear_any_int_odd_linf {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ∀ (S T : Finset ℕ), S ⊆ oddPos M → T ⊆ Finset.Icc 1 N →
      ∀ (a b : ℕ → ℂ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        (∀ m ∈ S, ‖a m‖ ≤ A) → (∀ n ∈ T, ‖b n‖ ≤ B) →
        ‖∑ m ∈ S, ∑ n ∈ T, a m * b n * (jacobiSym (n : ℤ) m : ℂ)‖ ≤
          C * A * B * (((M : ℝ) * (N : ℝ)) ^ ε) *
            ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hOdd⟩ := heath_brown_odd_bilinear_linf_general (ε := ε / 2) (by positivity)
  obtain ⟨C_log, hC_log_pos, hlog⟩ := nat_log2_add_one_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨C₀ * C_log, by positivity, fun M N hM hN S T hS hT a b A B hA hB ha hb => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  let aS : ℕ → ℂ := fun m => if m ∈ S then a m else 0
  let bT : ℕ → ℂ := fun n => if n ∈ T then b n else 0
  have hext : (∑ m ∈ S, ∑ n ∈ T, a m * b n * (jacobiSym (n : ℤ) m : ℂ)) =
      ∑ v ∈ Finset.range (Nat.log 2 N + 1),
        ∑ k ∈ oddPos (N / 2 ^ v), ∑ m ∈ oddPos M,
          bT (2 ^ v * k) * (aS m * (jacobiSym (2 : ℤ) m : ℂ) ^ v) * (jacobiSym (k : ℤ) m : ℂ) := by
    have h1 : (∑ m ∈ S, ∑ n ∈ T, a m * b n * (jacobiSym (n : ℤ) m : ℂ)) =
        ∑ m ∈ oddPos M, ∑ n ∈ Finset.Icc 1 N, aS m * bT n * (jacobiSym (n : ℤ) m : ℂ) := by
      symm
      rw [← Finset.sum_subset hS (fun m _ hnot => by
        dsimp only [aS]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp)]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [← Finset.sum_subset hT (fun n _ hnot => by
        dsimp only [bT]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp)]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      dsimp only [aS, bT]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hn)]
    rw [h1]
    simp_rw [sum_Icc_two_pow_odd_split N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m _ => ?_))
    have h2pow : ∀ t : ℕ, jacobiSym ((2 : ℤ) ^ t) m = jacobiSym (2 : ℤ) m ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, jacobiSym.mul_left, ih, pow_succ]
    have hcast : ((2 ^ v * k : ℕ) : ℤ) = (2 : ℤ) ^ v * (k : ℤ) := by push_cast; rfl
    rw [hcast, jacobiSym.mul_left, h2pow v]; push_cast; ring
  have hv_bd : ∀ v ∈ Finset.range (Nat.log 2 N + 1),
      ‖∑ k ∈ oddPos (N / 2 ^ v), ∑ m ∈ oddPos M,
          bT (2 ^ v * k) * (aS m * (jacobiSym (2 : ℤ) m : ℂ) ^ v) * (jacobiSym (k : ℤ) m : ℂ)‖ ≤
        C₀ * A * B * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by
    intro v hv
    have hv_le : v ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have h2v_le : 2 ^ v ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) hv_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hNv_ge1 : 1 ≤ N / 2 ^ v := Nat.div_pos h2v_le (by positivity)
    have hf_bd : ∀ k ∈ oddPos (N / 2 ^ v), ‖bT (2 ^ v * k)‖ ≤ B := fun k _ => by
      dsimp only [bT]
      by_cases hmem : 2 ^ v * k ∈ T
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]; exact hb _ hmem
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem), norm_zero]; exact hB
    have hg_bd : ∀ m ∈ oddPos M, ‖aS m * (jacobiSym (2 : ℤ) m : ℂ) ^ v‖ ≤ A := fun m _ => by
      dsimp only [aS]
      by_cases hmem : m ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem), norm_mul, norm_pow]
        have hj : ‖(jacobiSym (2 : ℤ) m : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy 2 m with h | h | h <;> (rw [h]; norm_num)
        exact (mul_le_mul (ha m hmem) (pow_le_one₀ (norm_nonneg _) hj) (by positivity) hA).trans_eq (mul_one A)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem), zero_mul, norm_zero]; exact hA
    have h1 := hOdd (N / 2 ^ v) M hNv_ge1 hM B A hB hA
      (fun k => bT (2 ^ v * k)) (fun m => aS m * (jacobiSym (2 : ℤ) m : ℂ) ^ v) hf_bd hg_bd
    refine h1.trans ?_
    have hNv_le : ((N / 2 ^ v : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N (2 ^ v)
    have hsqrt_Nv : Real.sqrt ((N / 2 ^ v : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNv_le
    have hrpow : (((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ)) ^ (ε / 2) ≤ ((M : ℝ) * (N : ℝ)) ^ (ε / 2) := by
      have hmul : ((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ) ≤ (M : ℝ) * (N : ℝ) := by nlinarith
      exact Real.rpow_le_rpow (by positivity) hmul (by positivity)
    have hsum_le : ((N / 2 ^ v : ℕ) : ℝ) * Real.sqrt (M : ℝ) + Real.sqrt ((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ) ≤
        (M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ) := by
      have ht1 : ((N / 2 ^ v : ℕ) : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) * (N : ℝ) := by
        calc ((N / 2 ^ v : ℕ) : ℝ) * Real.sqrt (M : ℝ) ≤ (N : ℝ) * Real.sqrt (M : ℝ) :=
              mul_le_mul_of_nonneg_right hNv_le (Real.sqrt_nonneg _)
          _ = Real.sqrt (M : ℝ) * (N : ℝ) := by ring
      have ht2 : Real.sqrt ((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ) ≤ (M : ℝ) * Real.sqrt (N : ℝ) := by
        calc Real.sqrt ((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ) ≤ Real.sqrt (N : ℝ) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right hsqrt_Nv hM_pos.le
          _ = (M : ℝ) * Real.sqrt (N : ℝ) := by ring
      linarith
    calc C₀ * B * A * (((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ)) ^ (ε / 2) *
          (((N / 2 ^ v : ℕ) : ℝ) * Real.sqrt (M : ℝ) + Real.sqrt ((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ))
        = C₀ * A * B * (((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ)) ^ (ε / 2) *
          (((N / 2 ^ v : ℕ) : ℝ) * Real.sqrt (M : ℝ) + Real.sqrt ((N / 2 ^ v : ℕ) : ℝ) * (M : ℝ)) := by ring
      _ ≤ C₀ * A * B * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by gcongr
  have hlog_bd : (Nat.log 2 N + 1 : ℝ) ≤ C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) := by
    have hN_le : N ≤ M * N := Nat.le_mul_of_pos_left N hM
    calc (Nat.log 2 N + 1 : ℝ) ≤ (Nat.log 2 (M * N) + 1 : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hN_le) 1
      _ ≤ C_log * (((M * N : ℕ) : ℝ) ^ (ε / 2)) := hlog (M * N) (Nat.mul_pos hM hN)
      _ = C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) := by push_cast; rfl
  have hrpow_comb : (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) =
      ((M : ℝ) * (N : ℝ)) ^ ε := by
    rw [← Real.rpow_add hMN_pos]; congr 1; ring
  rw [hext]
  calc ‖∑ v ∈ Finset.range (Nat.log 2 N + 1), _‖
      ≤ ∑ v ∈ Finset.range (Nat.log 2 N + 1),
          C₀ * A * B * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
            ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hv_bd)
    _ = (Nat.log 2 N + 1 : ℝ) * (C₀ * A * B * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) * (C₀ * A * B * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hlog_bd (by positivity)
    _ = (C₀ * C_log) * A * B * ((((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by ring
    _ = _ := by rw [hrpow_comb]

/-- **Unconditional Heath-Brown Upgrade of `jacobi_bilinear_mod4_abs_bound`**:
replaces the Pólya-Vinogradov `M^(3/4) * N + M^(3/2 + ε) * √N` bound by the symmetric square-root
saving bound `((M * N)^ε) * (M * √N + √M * N)` unconditionally for all `M, N ≥ 1` and all `r : ℕ`. -/
theorem jacobi_bilinear_mod4_hb_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N r : ℕ), 1 ≤ M → 1 ≤ N →
      ∀ (S : Finset ℕ), S ⊆ (Finset.Icc 1 M).filter Odd →
      ∀ (α β : ℕ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ m ∈ S, |α m| ≤ A) →
      (∀ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), |β n| ≤ B) →
        |∑ m ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r),
            α m * β n * (jacobiSym (n : ℤ) m : ℝ)| ≤
          C * A * B * (((M : ℝ) * (N : ℝ)) ^ ε) *
            ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hCpx⟩ := jacobi_bilinear_any_int_odd_linf hε
  refine ⟨C₀, hC₀_pos, fun M N r hM hN S hS α β A B hA hB hα hβ => ?_⟩
  set T := (Finset.Icc 1 N).filter (fun n => n % 4 = r)
  have hS_sub : S ⊆ oddPos M := by
    intro m hm
    have h1 := hS hm
    simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at h1 ⊢
    exact h1
  have hT_sub : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcast :
      ‖((∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ) : ℝ) : ℂ)‖ =
      |∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ)| := Complex.norm_real _
  rw [← hcast]
  have hpush :
      (((∑ m ∈ S, ∑ n ∈ T, α m * β n * (jacobiSym (n : ℤ) m : ℝ) : ℝ) : ℂ)) =
      ∑ m ∈ S, ∑ n ∈ T, (α m : ℂ) * (β n : ℂ) * (jacobiSym (n : ℤ) m : ℂ) := by
    push_cast; rfl
  rw [hpush]
  exact hCpx M N hM hN S T hS_sub hT_sub (fun m => (α m : ℂ)) (fun n => (β n : ℂ)) A B hA hB
    (fun m hm => by rw [Complex.norm_real]; exact hα m hm)
    (fun n hn => by rw [Complex.norm_real]; exact hβ n hn)

/-! ## Section 5: Gaussian Spin and `detIm` Bilinear Cancellation on `primaryPrimitiveSet` -/

/-- Every primary Gaussian integer has odd `w.re.natAbs`. -/
lemma odd_natAbs_re_of_isPrimary {w : GaussianInt} (hw : IsPrimary w) :
    Odd w.re.natAbs := by
  have hre : w.re % 2 = 1 := hw.1
  rw [Nat.odd_iff]
  rcases Int.natAbs_eq w.re with h | h
  · have : (w.re.natAbs : ℤ) % 2 = 1 := h ▸ hre
    omega
  · have : (-(w.re.natAbs : ℤ)) % 2 = 1 := h ▸ hre
    omega

/-- For `w ∈ primaryPrimitiveSet M` (`1 ≤ M`), `w.re.natAbs ∈ oddPos (Nat.sqrt (2 * M))`. -/
lemma mem_oddPos_re_of_primaryPrimitiveSet {M : ℕ} {w : GaussianInt}
    (hw : w ∈ primaryPrimitiveSet M) :
    w.re.natAbs ∈ oddPos (Nat.sqrt (2 * M)) := by
  rcases mem_primaryPrimitiveSet_iff.mp hw with ⟨_, hhi, hprim, _⟩
  have hodd : Odd w.re.natAbs := odd_natAbs_re_of_isPrimary hprim
  have hge1 : 1 ≤ w.re.natAbs := by rcases hodd with ⟨t, ht⟩; omega
  have hsq : w.re.natAbs ^ 2 ≤ 2 * M := by
    have h1 : (w.re.natAbs : ℤ) ^ 2 = w.re ^ 2 := Int.natAbs_sq w.re
    have h2 : w.re ^ 2 ≤ (2 * M : ℤ) := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg w.im]
    exact_mod_cast (h1.symm ▸ h2)
  have hle : w.re.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hge1, hle⟩, hodd⟩

/-- Fiber multiplicity of `w ↦ w.re.natAbs` on `primaryPrimitiveSet M` (`1 ≤ M`):
at most `6 * Nat.sqrt (2 * M)` elements have a given `w.re.natAbs = m`. -/
lemma card_fiber_re_primaryPrimitiveSet_le {M : ℕ} (hM : 1 ≤ M) (m : ℕ) :
    ((primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m)).card ≤ 6 * Nat.sqrt (2 * M) := by
  set R : ℕ := Nat.sqrt (2 * M)
  have hR_ge1 : 1 ≤ R := Nat.le_sqrt.mpr (by omega)
  set S := (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m)
  set B : Finset (ℤ × ℤ) := ({(m : ℤ), -(m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hmaps : ∀ w ∈ S, ((w.re, w.im) : ℤ × ℤ) ∈ B := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwM, hwm⟩
    rcases mem_primaryPrimitiveSet_iff.mp hwM with ⟨_, hhi, _, _⟩
    have him_sq : w.im.natAbs ^ 2 ≤ 2 * M := by
      have h1 : (w.im.natAbs : ℤ) ^ 2 = w.im ^ 2 := Int.natAbs_sq w.im
      have h2 : w.im ^ 2 ≤ (2 * M : ℤ) := by rw [gnorm_eq] at hhi; nlinarith [sq_nonneg w.re]
      exact_mod_cast (h1.symm ▸ h2)
    have him_le : w.im.natAbs ≤ R := Nat.le_sqrt.mpr (by simpa [sq] using him_sq)
    have hre_mem : w.re ∈ ({(m : ℤ), -(m : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq w.re with h | h
      · exact Or.inl (by rw [h, hwm])
      · exact Or.inr (by rw [h, hwm])
    have him_mem : w.im ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      simp only [Finset.mem_Icc]; constructor <;> omega
    exact Finset.mem_product.mpr ⟨hre_mem, him_mem⟩
  have hinj : Set.InjOn (fun w : GaussianInt => ((w.re, w.im) : ℤ × ℤ)) ↑S := by
    intro w₁ _ w₂ _ heq
    ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  have hle : S.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hcard1 : ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hcard2 : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]; omega
  have hB_card : B.card ≤ 2 * (2 * R + 1) := by
    dsimp only [B]
    rw [Finset.card_product, hcard2]
    exact Nat.mul_le_mul_right (2 * R + 1) hcard1
  omega

/-- **General Gaussian Signed Bilinear Bound (L2 fiber form)**:
for arbitrary finite sets `W, Z : Finset GaussianInt` with odd real parts bounded by `R_M, R_N`,
splits `z.re` by sign and applies `heath_brown_odd_bilinear_l2`. -/
theorem gaussian_jacobi_re_bilinear_l2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ R_M R_N : ℕ, 1 ≤ R_M → 1 ≤ R_N →
      ∀ (W Z : Finset GaussianInt),
        (∀ w ∈ W, Odd w.re.natAbs ∧ w.re.natAbs ≤ R_M) →
        (∀ z ∈ Z, Odd z.re.natAbs ∧ z.re.natAbs ≤ R_N) →
      ∀ α β : GaussianInt → ℂ,
        ‖∑ w ∈ W, ∑ z ∈ Z, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)‖ ≤
          C * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
            (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
              (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
            Real.sqrt (∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) *
            Real.sqrt (∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hHB⟩ := heath_brown_odd_bilinear_l2 hε
  refine ⟨2 * C₀, by positivity, fun R_M R_N hRM hRN W Z hW hZ α β => ?_⟩
  let Zpos := Z.filter (fun z => 0 ≤ z.re)
  let Zneg := Z.filter (fun z => z.re < 0)
  have hpart : ∀ w : GaussianInt,
      (∑ z ∈ Z, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      (∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) +
      (∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) := fun w => by
    have hdisj : Disjoint Zpos Zneg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : Zpos ∪ Zneg = Z := by
      ext z; simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz; by_cases h0 : 0 ≤ z.re
        · exact Or.inl ⟨hz, h0⟩
        · exact Or.inr ⟨hz, by omega⟩
    rw [← hunion, Finset.sum_union hdisj]
  let A_w (m : ℕ) : ℂ := ∑ w ∈ W.filter (fun w => w.re.natAbs = m), α w
  let B_pos (n : ℕ) : ℂ := ∑ z ∈ Zpos.filter (fun z => z.re.natAbs = n), β z
  let B_neg (n : ℕ) : ℂ := ∑ z ∈ Zneg.filter (fun z => z.re.natAbs = n), β z
  have hmaps_W : ∀ w ∈ W, w.re.natAbs ∈ oddPos R_M := fun w hw => by
    rcases hW w hw with ⟨hodd, hle⟩
    have hge1 : 1 ≤ w.re.natAbs := by rcases hodd with ⟨t, ht⟩; omega
    simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hge1, hle⟩, hodd⟩
  have hgroup_pos : (∑ w ∈ W, ∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      ∑ n ∈ oddPos R_N, ∑ m ∈ oddPos R_M, B_pos n * A_w m * (jacobiSym (n : ℤ) m : ℂ) := by
    have hmaps_Z : ∀ z ∈ Zpos, z.re.natAbs ∈ oddPos R_N := fun z hz => by
      rcases hZ z (Finset.mem_filter.mp hz).1 with ⟨hodd, hle⟩
      have hge1 : 1 ≤ z.re.natAbs := by rcases hodd with ⟨t, ht⟩; omega
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hge1, hle⟩, hodd⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
    calc ∑ m ∈ oddPos R_M, ∑ w ∈ W.filter (fun w => w.re.natAbs = m),
            ∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)
        = ∑ m ∈ oddPos R_M, ∑ z ∈ Zpos, A_w m * β z * (jacobiSym z.re m : ℂ) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          dsimp only [A_w]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [(Finset.mem_filter.mp hw).2]
      _ = ∑ z ∈ Zpos, ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) := Finset.sum_comm
      _ = ∑ n ∈ oddPos R_N, ∑ z ∈ Zpos.filter (fun z => z.re.natAbs = n),
            ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps_Z _).symm
      _ = _ := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp only [B_pos]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun z hz => ?_)
          have hz_nn : 0 ≤ z.re := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hn_eq : (n : ℤ) = z.re := by
            rw [← (Finset.mem_filter.mp hz).2]; exact Int.natAbs_of_nonneg hz_nn
          rw [hn_eq]; ring
  have hgroup_neg : (∑ w ∈ W, ∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      ∑ n ∈ oddPos R_N, ∑ m ∈ oddPos R_M,
        B_neg n * (A_w m * (jacobiSym (-1) m : ℂ)) * (jacobiSym (n : ℤ) m : ℂ) := by
    have hmaps_Z : ∀ z ∈ Zneg, z.re.natAbs ∈ oddPos R_N := fun z hz => by
      rcases hZ z (Finset.mem_filter.mp hz).1 with ⟨hodd, hle⟩
      have hge1 : 1 ≤ z.re.natAbs := by rcases hodd with ⟨t, ht⟩; omega
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hge1, hle⟩, hodd⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
    calc ∑ m ∈ oddPos R_M, ∑ w ∈ W.filter (fun w => w.re.natAbs = m),
            ∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)
        = ∑ m ∈ oddPos R_M, ∑ z ∈ Zneg, A_w m * β z * (jacobiSym z.re m : ℂ) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          dsimp only [A_w]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [(Finset.mem_filter.mp hw).2]
      _ = ∑ z ∈ Zneg, ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) := Finset.sum_comm
      _ = ∑ n ∈ oddPos R_N, ∑ z ∈ Zneg.filter (fun z => z.re.natAbs = n),
            ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps_Z _).symm
      _ = _ := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp only [B_neg]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun z hz => ?_)
          have hz_neg : z.re < 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hn_eq : z.re = (-1 : ℤ) * (n : ℤ) := by
            rw [← (Finset.mem_filter.mp hz).2]
            have := Int.ofNat_natAbs_of_nonpos hz_neg.le
            linarith
          rw [hn_eq, jacobiSym.mul_left]; push_cast; ring
  have hA_le : (∑ m ∈ oddPos R_M, ‖A_w m‖ ^ 2) ≤
      ∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2 :=
    Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  have hA_neg_le : (∑ m ∈ oddPos R_M, ‖A_w m * (jacobiSym (-1) m : ℂ)‖ ^ 2) ≤
      ∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2 := by
    refine (Finset.sum_le_sum (fun m _ => ?_)).trans hA_le
    rw [norm_mul, mul_pow]
    have hj : ‖(jacobiSym (-1) m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (-1) m with h | h | h <;> (rw [h]; norm_num)
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hj) (sq_nonneg _)).trans_eq (mul_one _)
  have hB_pos_le : (∑ n ∈ oddPos R_N, ‖B_pos n‖ ^ 2) ≤
      ∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2 := by
    refine Finset.sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzp, hzn⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzp).1, hzn⟩
  have hB_neg_le : (∑ n ∈ oddPos R_N, ‖B_neg n‖ ^ 2) ≤
      ∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2 := by
    refine Finset.sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzn', hzn⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzn').1, hzn⟩
  have h1 := hHB R_N R_M hRN hRM B_pos A_w
  have h2 := hHB R_N R_M hRN hRM B_neg (fun m => A_w m * (jacobiSym (-1) m : ℂ))
  have hsplit_all : (∑ w ∈ W, ∑ z ∈ Z, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      (∑ w ∈ W, ∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) +
      (∑ w ∈ W, ∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) := by
    simp_rw [hpart]; rw [Finset.sum_add_distrib]
  rw [hsplit_all, hgroup_pos, hgroup_neg]
  refine (norm_add_le _ _).trans ?_
  have hcomm_pref :
      C₀ * (((R_N : ℝ) * (R_M : ℝ)) ^ ε) *
        (Real.sqrt (R_N : ℝ) * (R_M : ℝ) ^ ((1 : ℝ) / 4) +
          (R_N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_M : ℝ)) =
      C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) := by
    rw [show (R_N : ℝ) * (R_M : ℝ) = (R_M : ℝ) * (R_N : ℝ) by ring]; ring
  have h1' : ‖∑ n ∈ oddPos R_N, ∑ m ∈ oddPos R_M, B_pos n * A_w m * (jacobiSym (n : ℤ) m : ℂ)‖ ≤
      C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
        Real.sqrt (∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) *
        Real.sqrt (∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2) := by
    refine h1.trans ?_
    rw [hcomm_pref]
    have ha := Real.sqrt_le_sqrt hA_le
    have hb := Real.sqrt_le_sqrt hB_pos_le
    have hP : 0 ≤ C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) := by positivity
    calc C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
          (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
          Real.sqrt (∑ n ∈ oddPos R_N, ‖B_pos n‖ ^ 2) * Real.sqrt (∑ m ∈ oddPos R_M, ‖A_w m‖ ^ 2)
        = (C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
          (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ))) *
          (Real.sqrt (∑ m ∈ oddPos R_M, ‖A_w m‖ ^ 2) * Real.sqrt (∑ n ∈ oddPos R_N, ‖B_pos n‖ ^ 2)) := by ring
      _ ≤ (C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
          (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ))) *
          (Real.sqrt (∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) *
            Real.sqrt (∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hP
      _ = _ := by ring
  have h2' : ‖∑ n ∈ oddPos R_N, ∑ m ∈ oddPos R_M,
      B_neg n * (A_w m * (jacobiSym (-1) m : ℂ)) * (jacobiSym (n : ℤ) m : ℂ)‖ ≤
      C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
        Real.sqrt (∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) *
        Real.sqrt (∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2) := by
    refine h2.trans ?_
    rw [hcomm_pref]
    have ha := Real.sqrt_le_sqrt hA_neg_le
    have hb := Real.sqrt_le_sqrt hB_neg_le
    have hP : 0 ≤ C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) := by positivity
    calc C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
          (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
          Real.sqrt (∑ n ∈ oddPos R_N, ‖B_neg n‖ ^ 2) *
          Real.sqrt (∑ m ∈ oddPos R_M, ‖A_w m * (jacobiSym (-1) m : ℂ)‖ ^ 2)
        = (C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
          (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ))) *
          (Real.sqrt (∑ m ∈ oddPos R_M, ‖A_w m * (jacobiSym (-1) m : ℂ)‖ ^ 2) *
            Real.sqrt (∑ n ∈ oddPos R_N, ‖B_neg n‖ ^ 2)) := by ring
      _ ≤ (C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
          (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ))) *
          (Real.sqrt (∑ m ∈ oddPos R_M, (∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) *
            Real.sqrt (∑ n ∈ oddPos R_N, (∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hP
      _ = _ := by ring
  linarith

/-- **Power-Saving L2 Bilinear Bound on `primaryPrimitiveSet M × primaryPrimitiveSet N` (Real-Part Jacobi)**:
achieves `((M * N)^ε) * (M^(1/2) * N^(3/8) + M^(3/8) * N^(1/2)) * ‖α‖₂ * ‖β‖₂`, saving
`(min M N)^(1/8)` over the trivial `M^(1/2) * N^(1/2) * ‖α‖₂ * ‖β‖₂` Cauchy-Schwarz bound. -/
theorem primaryPrimitiveSet_jacobi_re_bilinear_l2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ∀ α β : GaussianInt → ℂ,
        ‖∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
            α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)‖ ≤
          C * (((M : ℝ) * (N : ℝ)) ^ ε) *
            ((M : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 8) +
              (M : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2)) *
            Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) *
            Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hG⟩ := gaussian_jacobi_re_bilinear_l2 hε
  refine ⟨64 * C₀ * (4 : ℝ) ^ ε, by positivity, fun M N hM hN α β => ?_⟩
  set R_M := Nat.sqrt (2 * M)
  set R_N := Nat.sqrt (2 * N)
  have hRM_ge1 : 1 ≤ R_M := Nat.le_sqrt.mpr (by omega)
  have hRN_ge1 : 1 ≤ R_N := Nat.le_sqrt.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hW : ∀ w ∈ primaryPrimitiveSet M, Odd w.re.natAbs ∧ w.re.natAbs ≤ R_M := fun w hw => by
    have hm := mem_oddPos_re_of_primaryPrimitiveSet hw
    simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.2, hm.1.2⟩
  have hZ : ∀ z ∈ primaryPrimitiveSet N, Odd z.re.natAbs ∧ z.re.natAbs ≤ R_N := fun z hz => by
    have hn := mem_oddPos_re_of_primaryPrimitiveSet hz
    simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.2, hn.1.2⟩
  have hg := hG R_M R_N hRM_ge1 hRN_ge1 (primaryPrimitiveSet M) (primaryPrimitiveSet N) hW hZ α β
  refine hg.trans ?_
  have hRM_le : (R_M : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : R_M ^ 2 ≤ 2 * M := by simpa [sq] using Nat.sqrt_le (2 * M)
    have h1 : (R_M : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    have h2 : Real.sqrt (2 * (M : ℝ)) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (M : ℝ)]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    exact h1.trans h2
  have hRN_le : (R_N : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : R_N ^ 2 ≤ 2 * N := by simpa [sq] using Nat.sqrt_le (2 * N)
    have h1 : (R_N : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    have h2 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    exact h1.trans h2
  have hfib_M : Real.sqrt (∑ m ∈ oddPos R_M,
      (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) ≤
      4 * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) := by
    have hsum_le : (∑ m ∈ oddPos R_M,
        (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) ≤
        16 * (M : ℝ) ^ ((1 : ℝ) / 2) * ∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2 := by
      have hpt : ∀ m ∈ oddPos R_M,
          (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2 ≤
          16 * (M : ℝ) ^ ((1 : ℝ) / 2) *
            ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖ ^ 2 := fun m _ => by
        have hcs : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), (1 : ℝ) * ‖α w‖) ^ 2 ≤
            (((primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m)).card : ℝ) *
              ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖ ^ 2 := by
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
          simp [one_pow, Finset.sum_const, nsmul_eq_mul]
        simp_rw [one_mul] at hcs
        have hcard : (((primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m)).card : ℝ) ≤
            16 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
          have hc1 : (((primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m)).card : ℝ) ≤ 6 * (R_M : ℝ) := by
            exact_mod_cast card_fiber_re_primaryPrimitiveSet_le hM m
          linarith [hRM_le, show (0 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) by positivity]
        exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      calc _ ≤ ∑ m ∈ oddPos R_M, 16 * (M : ℝ) ^ ((1 : ℝ) / 2) *
              ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖ ^ 2 :=
            Finset.sum_le_sum hpt
        _ = 16 * (M : ℝ) ^ ((1 : ℝ) / 2) * ∑ m ∈ oddPos R_M,
              ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 16 * (M : ℝ) ^ ((1 : ℝ) / 2) * ∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2 := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ hw => mem_oddPos_re_of_primaryPrimitiveSet hw)]
    calc Real.sqrt _ ≤ Real.sqrt (16 * (M : ℝ) ^ ((1 : ℝ) / 2) * ∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt 16 * Real.sqrt ((M : ℝ) ^ ((1 : ℝ) / 2)) *
            Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 4 * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) := by
          have h16 : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hq : Real.sqrt ((M : ℝ) ^ ((1 : ℝ) / 2)) = (M : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; norm_num
          rw [h16, hq]
  have hfib_N : Real.sqrt (∑ n ∈ oddPos R_N,
      (∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2) ≤
      4 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by
    have hsum_le : (∑ n ∈ oddPos R_N,
        (∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2) ≤
        16 * (N : ℝ) ^ ((1 : ℝ) / 2) * ∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2 := by
      have hpt : ∀ n ∈ oddPos R_N,
          (∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2 ≤
          16 * (N : ℝ) ^ ((1 : ℝ) / 2) *
            ∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖ ^ 2 := fun n _ => by
        have hcs : (∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), (1 : ℝ) * ‖β z‖) ^ 2 ≤
            (((primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n)).card : ℝ) *
              ∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖ ^ 2 := by
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
          simp [one_pow, Finset.sum_const, nsmul_eq_mul]
        simp_rw [one_mul] at hcs
        have hcard : (((primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n)).card : ℝ) ≤
            16 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have hc1 : (((primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n)).card : ℝ) ≤ 6 * (R_N : ℝ) := by
            exact_mod_cast card_fiber_re_primaryPrimitiveSet_le hN n
          linarith [hRN_le, show (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) by positivity]
        exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      calc _ ≤ ∑ n ∈ oddPos R_N, 16 * (N : ℝ) ^ ((1 : ℝ) / 2) *
              ∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖ ^ 2 :=
            Finset.sum_le_sum hpt
        _ = 16 * (N : ℝ) ^ ((1 : ℝ) / 2) * ∑ n ∈ oddPos R_N,
              ∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 16 * (N : ℝ) ^ ((1 : ℝ) / 2) * ∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2 := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ hz => mem_oddPos_re_of_primaryPrimitiveSet hz)]
    calc Real.sqrt _ ≤ Real.sqrt (16 * (N : ℝ) ^ ((1 : ℝ) / 2) * ∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt 16 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) *
            Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 4 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by
          have h16 : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hq : Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
          rw [h16, hq]
  have hrpow_R : ((R_M : ℝ) * (R_N : ℝ)) ^ ε ≤ (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε) := by
    have hRM_2M : (R_M : ℝ) ≤ 2 * (M : ℝ) := by
      have : R_M ≤ 2 * M := Nat.sqrt_le_self (2 * M)
      exact_mod_cast this
    have hRN_2N : (R_N : ℝ) ≤ 2 * (N : ℝ) := by
      have : R_N ≤ 2 * N := Nat.sqrt_le_self (2 * N)
      exact_mod_cast this
    calc ((R_M : ℝ) * (R_N : ℝ)) ^ ε ≤ ((2 * (M : ℝ)) * (2 * (N : ℝ))) ^ ε :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul hRM_2M hRN_2N (by positivity) (by positivity)) hε.le
      _ = (4 * ((M : ℝ) * (N : ℝ))) ^ ε := by congr 1; ring
      _ = (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε) := Real.mul_rpow (by norm_num) (by positivity)
  have hsqrt_RM : Real.sqrt (R_M : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (R_M : ℝ) ≤ Real.sqrt (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hRM_le
      _ = Real.sqrt 2 * Real.sqrt ((M : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt ((M : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      _ = 2 * (M : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; norm_num
  have hsqrt_RN : Real.sqrt (R_N : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (R_N : ℝ) ≤ Real.sqrt (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hRN_le
      _ = Real.sqrt 2 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
  have hq_RM : (R_M : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 8) := by
    calc (R_M : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hRM_le (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * ((M : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * ((M : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) := by
          have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * (M : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hM_pos.le]; norm_num
  have hq_RN : (R_N : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 8) := by
    calc (R_N : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hRN_le (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) := by
          have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
  have hmain_term :
      (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
        (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
      (4 * (M : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) ≤
      64 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 8) +
        (M : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
    have ht1 : Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) ≤
        4 * (M : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 8) := by
      calc Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 4)) * (2 * (N : ℝ) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul hsqrt_RM hq_RN (by positivity) (by positivity)
        _ = _ := by ring
    have ht2 : (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ) ≤
        4 * (M : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)
          ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 8)) * (2 * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hq_RM hsqrt_RN (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have he1 : (M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have he2 : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have he3 : (M : ℝ) ^ ((1 : ℝ) / 8) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have he4 : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
          (4 * (M : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4))
        ≤ (4 * (M : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 8) +
            4 * (M : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
          (4 * (M : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = 64 * (((M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4)) *
              ((N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 4)) +
            ((M : ℝ) ^ ((1 : ℝ) / 8) * (M : ℝ) ^ ((1 : ℝ) / 4)) *
              ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4))) := by ring
      _ = _ := by rw [he1, he2, he3, he4]
  have hstep1 :
      C₀ * (((R_M : ℝ) * (R_N : ℝ)) ^ ε) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
        Real.sqrt (∑ m ∈ oddPos R_M, (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w.re.natAbs = m), ‖α w‖) ^ 2) *
        Real.sqrt (∑ n ∈ oddPos R_N, (∑ z ∈ (primaryPrimitiveSet N).filter (fun z => z.re.natAbs = n), ‖β z‖) ^ 2) ≤
      C₀ * ((4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε)) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
        (4 * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2)) *
        (4 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2)) := by
    gcongr
  refine hstep1.trans ?_
  calc C₀ * ((4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε)) *
        (Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
          (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
        (4 * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2)) *
        (4 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2))
      = (C₀ * (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε)) *
        ((Real.sqrt (R_M : ℝ) * (R_N : ℝ) ^ ((1 : ℝ) / 4) +
            (R_M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (R_N : ℝ)) *
          (4 * (M : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4))) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) *
        Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by ring
    _ ≤ (C₀ * (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε)) *
        (64 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 8) +
          (M : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2))) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) *
        Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **Power-Saving L2 Bilinear Bound on `primaryPrimitiveSet M × primaryPrimitiveSet N` (`detIm` Jacobi)**:
absorbs `gSpin w` via `jacobi_detIm_eq_spin_mul` and applies `primaryPrimitiveSet_jacobi_re_bilinear_l2`. -/
theorem primaryPrimitiveSet_detIm_bilinear_l2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ∀ α β : GaussianInt → ℂ,
        ‖∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
            α w * β z * (jacobiSym (detIm w z) w.re.natAbs : ℂ)‖ ≤
          C * (((M : ℝ) * (N : ℝ)) ^ ε) *
            ((M : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 8) +
              (M : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2)) *
            Real.sqrt (∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2) *
            Real.sqrt (∑ z ∈ primaryPrimitiveSet N, ‖β z‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hRe⟩ := primaryPrimitiveSet_jacobi_re_bilinear_l2 hε
  refine ⟨C₀, hC₀_pos, fun M N hM hN α β => ?_⟩
  let α' : GaussianInt → ℂ := fun w => α w * (gSpin w : ℂ)
  have heq :
      (∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
        α w * β z * (jacobiSym (detIm w z) w.re.natAbs : ℂ)) =
      ∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
        α' w * β z * (jacobiSym z.re w.re.natAbs : ℂ) := by
    refine Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl (fun z _ => ?_))
    have hprim : IsPrimitive w := (mem_primaryPrimitiveSet_iff.mp hw).2.2.2
    rw [jacobi_detIm_eq_spin_mul hprim]; dsimp only [α']; push_cast; ring
  have hnorm_eq : (∑ w ∈ primaryPrimitiveSet M, ‖α' w‖ ^ 2) =
      ∑ w ∈ primaryPrimitiveSet M, ‖α w‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have hprim : IsPrimitive w := (mem_primaryPrimitiveSet_iff.mp hw).2.2.2
    have hsq : gSpin w ^ 2 = 1 := gSpin_sq_eq_one hprim
    dsimp only [α']
    rw [norm_mul, mul_pow, Complex.norm_intCast]
    have h1 : (|(gSpin w : ℝ)| ^ 2) = 1 := by
      rw [sq_abs]
      exact_mod_cast hsq
    rw [h1, mul_one]
  rw [heq]
  have h := hRe M N hM hN α' β
  rwa [hnorm_eq] at h

/-- **Power-Saving L-infinity Bilinear Bound on `primaryPrimitiveSet M × primaryPrimitiveSet N` (Real-Part Jacobi)**:
when `‖α w‖ ≤ 1` and `‖β z‖ ≤ 1`, achieves `((M * N)^ε) * (M * N^(3/4) + M^(3/4) * N)`,
saving `(min M N)^(1/4)` over the trivial `O(M * N)` bound. -/
theorem primaryPrimitiveSet_jacobi_re_bilinear_linf {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ∀ α β : GaussianInt → ℂ,
        (∀ w ∈ primaryPrimitiveSet M, ‖α w‖ ≤ 1) →
        (∀ z ∈ primaryPrimitiveSet N, ‖β z‖ ≤ 1) →
        ‖∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
            α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)‖ ≤
          C * (((M : ℝ) * (N : ℝ)) ^ ε) *
            ((M : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) + (M : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hLinf⟩ := heath_brown_odd_bilinear_linf_general hε
  refine ⟨2048 * C₀ * (4 : ℝ) ^ ε, by positivity, fun M N hM hN α β hα hβ => ?_⟩
  set R_M := Nat.sqrt (2 * M)
  set R_N := Nat.sqrt (2 * N)
  have hRM_ge1 : 1 ≤ R_M := Nat.le_sqrt.mpr (by omega)
  have hRN_ge1 : 1 ≤ R_N := Nat.le_sqrt.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let W := primaryPrimitiveSet M
  let Z := primaryPrimitiveSet N
  let Zpos := Z.filter (fun z => 0 ≤ z.re)
  let Zneg := Z.filter (fun z => z.re < 0)
  have hpart : ∀ w : GaussianInt,
      (∑ z ∈ Z, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      (∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) +
      (∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) := fun w => by
    have hdisj : Disjoint Zpos Zneg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : Zpos ∪ Zneg = Z := by
      ext z; simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz; by_cases h0 : 0 ≤ z.re
        · exact Or.inl ⟨hz, h0⟩
        · exact Or.inr ⟨hz, by omega⟩
    rw [← hunion, Finset.sum_union hdisj]
  let A_w (m : ℕ) : ℂ := ∑ w ∈ W.filter (fun w => w.re.natAbs = m), α w
  let B_pos (n : ℕ) : ℂ := ∑ z ∈ Zpos.filter (fun z => z.re.natAbs = n), β z
  let B_neg (n : ℕ) : ℂ := ∑ z ∈ Zneg.filter (fun z => z.re.natAbs = n), β z
  have hmaps_W : ∀ w ∈ W, w.re.natAbs ∈ oddPos R_M := fun _ hw =>
    mem_oddPos_re_of_primaryPrimitiveSet hw
  have hgroup_pos : (∑ w ∈ W, ∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      ∑ n ∈ oddPos R_N, ∑ m ∈ oddPos R_M, B_pos n * A_w m * (jacobiSym (n : ℤ) m : ℂ) := by
    have hmaps_Z : ∀ z ∈ Zpos, z.re.natAbs ∈ oddPos R_N := fun _ hz =>
      mem_oddPos_re_of_primaryPrimitiveSet (Finset.mem_filter.mp hz).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
    calc ∑ m ∈ oddPos R_M, ∑ w ∈ W.filter (fun w => w.re.natAbs = m),
            ∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)
        = ∑ m ∈ oddPos R_M, ∑ z ∈ Zpos, A_w m * β z * (jacobiSym z.re m : ℂ) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          dsimp only [A_w]; rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ hw => by rw [(Finset.mem_filter.mp hw).2])
      _ = ∑ z ∈ Zpos, ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) := Finset.sum_comm
      _ = ∑ n ∈ oddPos R_N, ∑ z ∈ Zpos.filter (fun z => z.re.natAbs = n),
            ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps_Z _).symm
      _ = _ := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp only [B_pos]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun z hz => ?_)
          have hz_nn : 0 ≤ z.re := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hn_eq : (n : ℤ) = z.re := by
            rw [← (Finset.mem_filter.mp hz).2]; exact Int.natAbs_of_nonneg hz_nn
          rw [hn_eq]; ring
  have hgroup_neg : (∑ w ∈ W, ∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      ∑ n ∈ oddPos R_N, ∑ m ∈ oddPos R_M,
        B_neg n * (A_w m * (jacobiSym (-1) m : ℂ)) * (jacobiSym (n : ℤ) m : ℂ) := by
    have hmaps_Z : ∀ z ∈ Zneg, z.re.natAbs ∈ oddPos R_N := fun _ hz =>
      mem_oddPos_re_of_primaryPrimitiveSet (Finset.mem_filter.mp hz).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
    calc ∑ m ∈ oddPos R_M, ∑ w ∈ W.filter (fun w => w.re.natAbs = m),
            ∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)
        = ∑ m ∈ oddPos R_M, ∑ z ∈ Zneg, A_w m * β z * (jacobiSym z.re m : ℂ) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          dsimp only [A_w]; rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ hw => by rw [(Finset.mem_filter.mp hw).2])
      _ = ∑ z ∈ Zneg, ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) := Finset.sum_comm
      _ = ∑ n ∈ oddPos R_N, ∑ z ∈ Zneg.filter (fun z => z.re.natAbs = n),
            ∑ m ∈ oddPos R_M, A_w m * β z * (jacobiSym z.re m : ℂ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps_Z _).symm
      _ = _ := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp only [B_neg]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun z hz => ?_)
          have hz_neg : z.re < 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hn_eq : z.re = (-1 : ℤ) * (n : ℤ) := by
            rw [← (Finset.mem_filter.mp hz).2]
            have := Int.ofNat_natAbs_of_nonpos hz_neg.le
            linarith
          rw [hn_eq, jacobiSym.mul_left]; push_cast; ring
  have hRM_le : (R_M : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : R_M ^ 2 ≤ 2 * M := by simpa [sq] using Nat.sqrt_le (2 * M)
    have h1 : (R_M : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    refine h1.trans ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (M : ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by positivity)
  have hRN_le : (R_N : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : R_N ^ 2 ≤ 2 * N := by simpa [sq] using Nat.sqrt_le (2 * N)
    have h1 : (R_N : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    refine h1.trans ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by positivity)
  have hA_bd : ∀ m ∈ oddPos R_M, ‖A_w m‖ ≤ 16 * (M : ℝ) ^ ((1 : ℝ) / 2) := fun m _ => by
    calc ‖A_w m‖ ≤ ∑ w ∈ W.filter (fun w => w.re.natAbs = m), ‖α w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ W.filter (fun w => w.re.natAbs = m), (1 : ℝ) :=
          Finset.sum_le_sum (fun w hw => hα w (Finset.mem_filter.mp hw).1)
      _ = ((W.filter (fun w => w.re.natAbs = m)).card : ℝ) := by simp
      _ ≤ 6 * (R_M : ℝ) := by exact_mod_cast card_fiber_re_primaryPrimitiveSet_le hM m
      _ ≤ 16 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
          linarith [hRM_le, show (0 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) by positivity]
  have hA_neg_bd : ∀ m ∈ oddPos R_M, ‖A_w m * (jacobiSym (-1) m : ℂ)‖ ≤ 16 * (M : ℝ) ^ ((1 : ℝ) / 2) := fun m hm => by
    rw [norm_mul]
    have hj : ‖(jacobiSym (-1) m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (-1) m with h | h | h <;> (rw [h]; norm_num)
    exact (mul_le_mul (hA_bd m hm) hj (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hBp_bd : ∀ n ∈ oddPos R_N, ‖B_pos n‖ ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 2) := fun n _ => by
    have hsub : Zpos.filter (fun z => z.re.natAbs = n) ⊆ Z.filter (fun z => z.re.natAbs = n) := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hz1, hz2⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz1).1, hz2⟩
    calc ‖B_pos n‖ ≤ ∑ z ∈ Zpos.filter (fun z => z.re.natAbs = n), ‖β z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ _z ∈ Z.filter (fun z => z.re.natAbs = n), (1 : ℝ) :=
          Finset.sum_le_sum (fun z hz => hβ z (Finset.mem_filter.mp hz).1)
      _ = ((Z.filter (fun z => z.re.natAbs = n)).card : ℝ) := by simp
      _ ≤ 6 * (R_N : ℝ) := by exact_mod_cast card_fiber_re_primaryPrimitiveSet_le hN n
      _ ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          linarith [hRN_le, show (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) by positivity]
  have hBn_bd : ∀ n ∈ oddPos R_N, ‖B_neg n‖ ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 2) := fun n _ => by
    have hsub : Zneg.filter (fun z => z.re.natAbs = n) ⊆ Z.filter (fun z => z.re.natAbs = n) := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hz1, hz2⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz1).1, hz2⟩
    calc ‖B_neg n‖ ≤ ∑ z ∈ Zneg.filter (fun z => z.re.natAbs = n), ‖β z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z.filter (fun z => z.re.natAbs = n), ‖β z‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ _z ∈ Z.filter (fun z => z.re.natAbs = n), (1 : ℝ) :=
          Finset.sum_le_sum (fun z hz => hβ z (Finset.mem_filter.mp hz).1)
      _ = ((Z.filter (fun z => z.re.natAbs = n)).card : ℝ) := by simp
      _ ≤ 6 * (R_N : ℝ) := by exact_mod_cast card_fiber_re_primaryPrimitiveSet_le hN n
      _ ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          linarith [hRN_le, show (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) by positivity]
  have h1 := hLinf R_N R_M hRN_ge1 hRM_ge1 (16 * (N : ℝ) ^ ((1 : ℝ) / 2)) (16 * (M : ℝ) ^ ((1 : ℝ) / 2))
    (by positivity) (by positivity) B_pos A_w hBp_bd hA_bd
  have h2 := hLinf R_N R_M hRN_ge1 hRM_ge1 (16 * (N : ℝ) ^ ((1 : ℝ) / 2)) (16 * (M : ℝ) ^ ((1 : ℝ) / 2))
    (by positivity) (by positivity) B_neg (fun m => A_w m * (jacobiSym (-1) m : ℂ)) hBn_bd hA_neg_bd
  have hrpow_R : ((R_N : ℝ) * (R_M : ℝ)) ^ ε ≤ (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε) := by
    have hRM_2M : (R_M : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast Nat.sqrt_le_self (2 * M)
    have hRN_2N : (R_N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sqrt_le_self (2 * N)
    calc ((R_N : ℝ) * (R_M : ℝ)) ^ ε ≤ ((2 * (N : ℝ)) * (2 * (M : ℝ))) ^ ε :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul hRN_2N hRM_2M (by positivity) (by positivity)) hε.le
      _ = (4 * ((M : ℝ) * (N : ℝ))) ^ ε := by congr 1; ring
      _ = (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε) := Real.mul_rpow (by norm_num) (by positivity)
  have hsqrt_RM : Real.sqrt (R_M : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (R_M : ℝ) ≤ Real.sqrt (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hRM_le
      _ = Real.sqrt 2 * Real.sqrt ((M : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt ((M : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      _ = 2 * (M : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; norm_num
  have hsqrt_RN : Real.sqrt (R_N : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (R_N : ℝ) ≤ Real.sqrt (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hRN_le
      _ = Real.sqrt 2 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
  have hscale :
      C₀ * (16 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (16 * (M : ℝ) ^ ((1 : ℝ) / 2)) *
        (((R_N : ℝ) * (R_M : ℝ)) ^ ε) *
        ((R_N : ℝ) * Real.sqrt (R_M : ℝ) + Real.sqrt (R_N : ℝ) * (R_M : ℝ)) ≤
      1024 * C₀ * (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε) *
        ((M : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) + (M : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ)) := by
    have ht1 : (R_N : ℝ) * Real.sqrt (R_M : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (R_N : ℝ) * Real.sqrt (R_M : ℝ)
          ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (M : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hRN_le hsqrt_RM (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have ht2 : Real.sqrt (R_N : ℝ) * (R_M : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      calc Real.sqrt (R_N : ℝ) * (R_M : ℝ)
          ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 4)) * (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul hsqrt_RN hRM_le (by positivity) (by positivity)
        _ = _ := by ring
    have heM1 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have heM3 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have heN1 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have heN3 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hsum_R : (R_N : ℝ) * Real.sqrt (R_M : ℝ) + Real.sqrt (R_N : ℝ) * (R_M : ℝ) ≤
        4 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) +
          (N : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by linarith
    calc C₀ * (16 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (16 * (M : ℝ) ^ ((1 : ℝ) / 2)) *
          (((R_N : ℝ) * (R_M : ℝ)) ^ ε) *
          ((R_N : ℝ) * Real.sqrt (R_M : ℝ) + Real.sqrt (R_N : ℝ) * (R_M : ℝ))
        ≤ C₀ * (16 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (16 * (M : ℝ) ^ ((1 : ℝ) / 2)) *
          ((4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε)) *
          (4 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) +
            (N : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 2))) := by gcongr
      _ = 1024 * C₀ * (4 : ℝ) ^ ε * (((M : ℝ) * (N : ℝ)) ^ ε) *
          (((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) *
            ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) +
           ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4)) *
            ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2))) := by ring
      _ = _ := by rw [heM1, heM3, heN1, heN3]
  have hsplit_all : (∑ w ∈ W, ∑ z ∈ Z, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) =
      (∑ w ∈ W, ∑ z ∈ Zpos, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) +
      (∑ w ∈ W, ∑ z ∈ Zneg, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)) := by
    simp_rw [hpart]; rw [Finset.sum_add_distrib]
  change ‖∑ w ∈ W, ∑ z ∈ Z, α w * β z * (jacobiSym z.re w.re.natAbs : ℂ)‖ ≤ _
  rw [hsplit_all, hgroup_pos, hgroup_neg]
  refine (norm_add_le _ _).trans ?_
  have h1' := h1.trans hscale
  have h2' := h2.trans hscale
  linarith

/-- **Power-Saving L-infinity Bilinear Bound on `primaryPrimitiveSet M × primaryPrimitiveSet N` (`detIm` Jacobi)**:
absorbs `gSpin w` via `jacobi_detIm_eq_spin_mul` and applies `primaryPrimitiveSet_jacobi_re_bilinear_linf`. -/
theorem primaryPrimitiveSet_detIm_bilinear_linf {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      ∀ α β : GaussianInt → ℂ,
        (∀ w ∈ primaryPrimitiveSet M, ‖α w‖ ≤ 1) →
        (∀ z ∈ primaryPrimitiveSet N, ‖β z‖ ≤ 1) →
        ‖∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
            α w * β z * (jacobiSym (detIm w z) w.re.natAbs : ℂ)‖ ≤
          C * (((M : ℝ) * (N : ℝ)) ^ ε) *
            ((M : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) + (M : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hRe⟩ := primaryPrimitiveSet_jacobi_re_bilinear_linf hε
  refine ⟨C₀, hC₀_pos, fun M N hM hN α β hα hβ => ?_⟩
  let α' : GaussianInt → ℂ := fun w => α w * (gSpin w : ℂ)
  have heq :
      (∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
        α w * β z * (jacobiSym (detIm w z) w.re.natAbs : ℂ)) =
      ∑ w ∈ primaryPrimitiveSet M, ∑ z ∈ primaryPrimitiveSet N,
        α' w * β z * (jacobiSym z.re w.re.natAbs : ℂ) := by
    refine Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl (fun z _ => ?_))
    have hprim : IsPrimitive w := (mem_primaryPrimitiveSet_iff.mp hw).2.2.2
    rw [jacobi_detIm_eq_spin_mul hprim]; dsimp only [α']; push_cast; ring
  have hα' : ∀ w ∈ primaryPrimitiveSet M, ‖α' w‖ ≤ 1 := fun w hw => by
    have hprim : IsPrimitive w := (mem_primaryPrimitiveSet_iff.mp hw).2.2.2
    have hsq : gSpin w ^ 2 = 1 := gSpin_sq_eq_one hprim
    dsimp only [α']
    rw [norm_mul, Complex.norm_intCast]
    have hg1 : |(gSpin w : ℝ)| = 1 := by
      have hsqR : (gSpin w : ℝ) ^ 2 = 1 := by exact_mod_cast hsq
      have : |(gSpin w : ℝ)| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsqR]; norm_num
      nlinarith [abs_nonneg (gSpin w : ℝ)]
    rw [hg1, mul_one]
    exact hα w hw
  rw [heq]
  exact hRe M N hM hN α' β hα' hβ

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
