import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionLocalFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIFejerProfileFI

/-!
# Odd-Prime Local Dispersion Densities, Zero-Mean Property, and Polar Separation (FI 1998)

Extends `TypeIIDispersionLocalFI` with the exact odd-prime local evaluations at `p ∣ Δ`,
the exact zero-mean identity over primitive `z₂ (mod p^e)`, the exact primitivity equivalence
for `w * z`, and the polar-coordinate rank-1 integral separation for the continuous dispersion
main term:

1. `isPrimAt_gmul_iff`: for any prime `p` and `w, z : GaussianInt`,
   `(p ∣ (w * z).re ∧ p ∣ (w * z).im)` iff
   `(p ∣ w.re ∧ p ∣ w.im) ∨ (p ∣ z.norm ∧ p ∣ (w * z).im)`.
2. `exists_ratio_mod_p_of_dvd_gCross`, `jacobiSym_ratio_eq_re`, `jacobiSym_ratio_eq_im`:
   collinearity modulo `p` produces a unique unit `lam : (ZMod p)ˣ` with `(lam / p) = (z₁.re z₂.re / p)`.
3. `localS2_eval_of_dvd_norm`: when `p ∣ Δ` and `p ∣ z₁.norm`,
   `localS2 p e z₁ z₂ = (1 + jacobiSym (lam.val) p) * localS0 p e z₁ z₂` for all `e ≥ 1`.
4. `sqCountMod_eq_zero_of_exact_dvd` & `localS2_eval_of_exact_dvd`: when `p ∥ Δ`, `p ∤ z₁.norm`,
   and `e ≥ 2`, `(p + 1) * localS2 p e z₁ z₂ = p * (1 + jacobiSym (lam.val) p) * localS0 p e z₁ z₂`.
5. `sum_localS2Mod_eq_sum_localS0Mod`: for EVERY odd prime `p`, `e ≥ 1`, and primitive `u₁`,
   `∑_{u₂ prim} localS2Mod p e u₁ u₂ = ∑_{u₂ prim} localS0Mod p e u₁ u₂`.
6. `polarAngWeight`, `polarAngWeight_periodic`, `integral_polarAngWeight_sq_le`,
   `polarDispKernel_eq_integral`: exact rank-1 polar separation of the continuous main term
   with `L²` norm `≤ 2 * Real.log (2 / δ)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Exact Primitivity Equivalence for `w * z` at Prime `p` -/

/-- For any prime `p` and Gaussian integers `w, z`, `p` divides `w * z` iff either
`p` divides `w`, or `p` divides both `z.norm` and `(w * z).im`. -/
theorem prime_dvd_gmul_iff {p : ℕ} (hp : p.Prime) (w z : GaussianInt) :
    ((p : ℤ) ∣ (w * z).re ∧ (p : ℤ) ∣ (w * z).im) ↔
    ((p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im) ∨ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · rintro ⟨hre, him⟩
    by_cases hzn : (p : ℤ) ∣ z.norm
    · exact Or.inr ⟨hzn, him⟩
    · left
      have h1 : z.norm * w.re = (w * z).re * z.re + (w * z).im * z.im := by
        rw [gnorm_eq, gmul_re, gmul_im]; ring
      have h2 : z.norm * w.im = (w * z).im * z.re - (w * z).re * z.im := by
        rw [gnorm_eq, gmul_re, gmul_im]; ring
      have hdw1 : (p : ℤ) ∣ z.norm * w.re := by
        rw [h1]; exact dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
      have hdw2 : (p : ℤ) ∣ z.norm * w.im := by
        rw [h2]; exact dvd_sub (dvd_mul_of_dvd_left him _) (dvd_mul_of_dvd_left hre _)
      exact ⟨(hpZ.dvd_or_dvd hdw1).resolve_left hzn, (hpZ.dvd_or_dvd hdw2).resolve_left hzn⟩
  · rintro (⟨hw1, hw2⟩ | ⟨hzn, him⟩)
    · constructor
      · rw [gmul_re]; exact dvd_sub (dvd_mul_of_dvd_left hw1 _) (dvd_mul_of_dvd_left hw2 _)
      · rw [gmul_im]; exact dvd_add (dvd_mul_of_dvd_left hw1 _) (dvd_mul_of_dvd_left hw2 _)
    · refine ⟨?_, him⟩
      have hnorm : (w * z).re ^ 2 + (w * z).im ^ 2 = w.norm * z.norm := by
        rw [← gnorm_eq, Zsqrtd.norm_mul]
      have hdvd_sum : (p : ℤ) ∣ (w * z).re ^ 2 + (w * z).im ^ 2 := by
        rw [hnorm]; exact dvd_mul_of_dvd_right hzn _
      have hdvd_im2 : (p : ℤ) ∣ (w * z).im ^ 2 := dvd_pow him (by norm_num)
      have hdvd_re2 : (p : ℤ) ∣ (w * z).re ^ 2 := by
        have hsub : (w * z).re ^ 2 = ((w * z).re ^ 2 + (w * z).im ^ 2) - (w * z).im ^ 2 := by ring
        rw [hsub]; exact dvd_sub hdvd_sum hdvd_im2
      exact hpZ.dvd_of_dvd_pow hdvd_re2

/-- Modulo `p^e` version of `prime_dvd_gmul_iff`: if `p ∣ z.norm`, then `gMulModP p e w z`
is primitive mod `p` iff `¬ p ∣ (gMulModP p e w z).2.val`. -/
lemma isPrimModP_gMulModP_iff_of_dvd_norm {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z : GaussianInt} (hzn : (p : ℤ) ∣ z.norm)
    (w : ZMod (p ^ e) × ZMod (p ^ e)) :
    isPrimModP p e (gMulModP p e w z) ↔ ¬ p ∣ (gMulModP p e w z).2.val := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hprim him
    apply hprim
    refine ⟨?_, him⟩
    rw [p_dvd_zmod_val_iff he] at him ⊢
    set f := ZMod.castHom hdvd (ZMod p)
    have hzn0 : ((z.norm : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hzn
    have hsq : (f (gMulModP p e w z).1) ^ 2 + (f (gMulModP p e w z).2) ^ 2 =
        ((f w.1) ^ 2 + (f w.2) ^ 2) * ((z.norm : ℤ) : ZMod p) := by
      unfold gMulModP
      simp only [map_sub, map_add, map_mul, f, map_intCast, gnorm_eq, Int.cast_add, Int.cast_pow]
      ring
    rw [him, hzn0, mul_zero] at hsq
    have hsq0 : (f (gMulModP p e w z).1) ^ 2 = 0 := by simpa using hsq
    exact sq_eq_zero_iff.mp hsq0
  · intro hndvd hboth; exact hndvd hboth.2

/-- Modulo `p^e`: if `¬ p ∣ z.norm`, then `gMulModP p e w z` is primitive mod `p`
iff `w` is primitive mod `p`. -/
lemma isPrimModP_gMulModP_iff_of_not_dvd_norm {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z : GaussianInt} (hzn : ¬ (p : ℤ) ∣ z.norm)
    (w : ZMod (p ^ e) × ZMod (p ^ e)) :
    isPrimModP p e (gMulModP p e w z) ↔ isPrimModP p e w := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom hdvd (ZMod p)
  have hzn_ne : ((z.norm : ℤ) : ZMod p) ≠ 0 := by
    intro h0; exact hzn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  unfold isPrimModP
  rw [not_iff_not]
  simp only [p_dvd_zmod_val_iff he]
  constructor
  · rintro ⟨h1, h2⟩
    have hid1 : ((z.norm : ℤ) : ZMod p) * f w.1 =
        f (gMulModP p e w z).1 * (z.re : ZMod p) + f (gMulModP p e w z).2 * (z.im : ZMod p) := by
      unfold gMulModP
      simp only [map_sub, map_add, map_mul, f, map_intCast, gnorm_eq, Int.cast_add, Int.cast_pow]
      ring
    have hid2 : ((z.norm : ℤ) : ZMod p) * f w.2 =
        f (gMulModP p e w z).2 * (z.re : ZMod p) - f (gMulModP p e w z).1 * (z.im : ZMod p) := by
      unfold gMulModP
      simp only [map_sub, map_add, map_mul, f, map_intCast, gnorm_eq, Int.cast_add, Int.cast_pow]
      ring
    rw [h1, h2] at hid1 hid2
    simp only [zero_mul, sub_self] at hid1 hid2
    have h01 : ((z.norm : ℤ) : ZMod p) * f w.1 = 0 := by simpa using hid1
    exact ⟨(mul_eq_zero.mp h01).resolve_left hzn_ne, (mul_eq_zero.mp hid2).resolve_left hzn_ne⟩
  · rintro ⟨hw1, hw2⟩
    unfold gMulModP
    simp only [map_sub, map_add, map_mul, hw1, hw2, zero_mul, sub_self]
    exact ⟨trivial, by ring⟩

/-! ### Section 2: Collinear Ratio `λ ∈ (ZMod p)ˣ` and Exact `localS2` Evaluations -/

/-- When `z₁, z₂` are primitive mod `p` and `p ∣ gCross z₁ z₂`, there exists a unit
`lam : (ZMod p)ˣ` such that `z₂ ≡ lam * z₁ (mod p)` in both coordinates. -/
theorem exists_ratio_mod_p_of_dvd_gCross {p : ℕ} (hp : p.Prime) {z₁ z₂ : GaussianInt}
    (hz₁ : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im))
    (hz₂ : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im))
    (hdvd : (p : ℤ) ∣ gCross z₁ z₂) :
    ∃ lam : (ZMod p)ˣ,
      (z₂.re : ZMod p) = (lam : ZMod p) * (z₁.re : ZMod p) ∧
      (z₂.im : ZMod p) = (lam : ZMod p) * (z₁.im : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcross : (z₁.re : ZMod p) * (z₂.im : ZMod p) - (z₁.im : ZMod p) * (z₂.re : ZMod p) = 0 := by
    have h0 : ((gCross z₁ z₂ : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    unfold gCross at h0
    push_cast at h0
    exact h0
  by_cases hre1 : (z₁.re : ZMod p) ≠ 0
  · set lam0 : ZMod p := (z₂.re : ZMod p) * (z₁.re : ZMod p)⁻¹
    have hlam_re : (z₂.re : ZMod p) = lam0 * (z₁.re : ZMod p) := by
      dsimp only [lam0]; rw [mul_assoc, inv_mul_cancel₀ hre1, mul_one]
    have hlam_im : (z₂.im : ZMod p) = lam0 * (z₁.im : ZMod p) := by
      have h1 : (z₁.re : ZMod p) * (z₂.im : ZMod p) = (z₁.re : ZMod p) * (lam0 * (z₁.im : ZMod p)) := by
        have hc : (z₁.re : ZMod p) * (z₂.im : ZMod p) = (z₁.im : ZMod p) * (z₂.re : ZMod p) :=
          sub_eq_zero.mp hcross
        rw [hc, hlam_re]; ring
      exact mul_left_cancel₀ hre1 h1
    have hlam_ne : lam0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hlam_re hlam_im
      exact hz₂ ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hlam_re,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hlam_im⟩
    exact ⟨Units.mk0 lam0 hlam_ne, hlam_re, hlam_im⟩
  · push_neg at hre1
    have him1 : (z₁.im : ZMod p) ≠ 0 := by
      intro h0
      exact hz₁ ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0⟩
    set lam0 : ZMod p := (z₂.im : ZMod p) * (z₁.im : ZMod p)⁻¹
    have hlam_im : (z₂.im : ZMod p) = lam0 * (z₁.im : ZMod p) := by
      dsimp only [lam0]; rw [mul_assoc, inv_mul_cancel₀ him1, mul_one]
    have hre2 : (z₂.re : ZMod p) = 0 := by
      rw [hre1, zero_mul, zero_sub, neg_eq_zero] at hcross
      exact (mul_eq_zero.mp hcross).resolve_left him1
    have hlam_re : (z₂.re : ZMod p) = lam0 * (z₁.re : ZMod p) := by rw [hre1, hre2, mul_zero]
    have hlam_ne : lam0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hlam_im
      exact hz₂ ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre2,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hlam_im⟩
    exact ⟨Units.mk0 lam0 hlam_ne, hlam_re, hlam_im⟩

/-- Explicit Legendre symbol formula for the collinear ratio `lam` using the real coordinate. -/
lemma jacobiSym_ratio_eq_re {p : ℕ} (hp : p.Prime) {z₁ z₂ : GaussianInt} {lam : (ZMod p)ˣ}
    (hre : (z₂.re : ZMod p) = (lam : ZMod p) * (z₁.re : ZMod p))
    (hndvd : ¬ (p : ℤ) ∣ z₁.re) :
    jacobiSym ((lam : ZMod p).val : ℤ) p = jacobiSym (z₁.re * z₂.re) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (z₁.re * z₂.re : ℤ) ≡ ((lam : ZMod p).val : ℤ) * z₁.re ^ 2 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hre]; ring
  symm
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
  have hsq : jacobiSym (z₁.re ^ 2) p = 1 := by
    rw [sq, jacobiSym.mul_left]
    have hne : jacobiSym z₁.re p ≠ 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      intro h0
      rw [legendreSym.eq_zero_iff] at h0
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    rcases jacobiSym.trichotomy z₁.re p with h1 | h1 | h1
    · exact absurd h1 hne
    · rw [h1]; norm_num
    · rw [h1]; norm_num
  rw [hsq, mul_one]

/-- Explicit Legendre symbol formula for the collinear ratio `lam` using the imaginary coordinate. -/
lemma jacobiSym_ratio_eq_im {p : ℕ} (hp : p.Prime) {z₁ z₂ : GaussianInt} {lam : (ZMod p)ˣ}
    (him : (z₂.im : ZMod p) = (lam : ZMod p) * (z₁.im : ZMod p))
    (hndvd : ¬ (p : ℤ) ∣ z₁.im) :
    jacobiSym ((lam : ZMod p).val : ℤ) p = jacobiSym (z₁.im * z₂.im) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (z₁.im * z₂.im : ℤ) ≡ ((lam : ZMod p).val : ℤ) * z₁.im ^ 2 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, him]; ring
  symm
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
  have hsq : jacobiSym (z₁.im ^ 2) p = 1 := by
    rw [sq, jacobiSym.mul_left]
    have hne : jacobiSym z₁.im p ≠ 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      intro h0
      rw [legendreSym.eq_zero_iff] at h0
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    rcases jacobiSym.trichotomy z₁.im p with h1 | h1 | h1
    · exact absurd h1 hne
    · rw [h1]; norm_num
    · rw [h1]; norm_num
  rw [hsq, mul_one]

/-- Helper: when `z₂ ≡ lam * z₁ (mod p)` and `¬ p ∣ (gMulModP p e w z₁).2.val`,
the product of square-root counts factors pointwise as `(1 + (lam/p)) * sqCount(Im(w z₁))`. -/
private lemma sqCount_prod_eq_of_ratio {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt} {lam : (ZMod p)ˣ}
    (hlam : (z₂.re : ZMod p) = (lam : ZMod p) * (z₁.re : ZMod p) ∧
            (z₂.im : ZMod p) = (lam : ZMod p) * (z₁.im : ZMod p))
    {w : ZMod (p ^ e) × ZMod (p ^ e)} (hndvd1 : ¬ p ∣ (gMulModP p e w z₁).2.val) :
    (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
      (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ) =
    (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) *
      (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom hdvd (ZMod p)
  have him_rel : f (gMulModP p e w z₂).2 = (lam : ZMod p) * f (gMulModP p e w z₁).2 := by
    unfold gMulModP
    simp only [map_add, map_mul, f, map_intCast, hlam.1, hlam.2]
    ring
  have hndvd2 : ¬ p ∣ (gMulModP p e w z₂).2.val := by
    rw [p_dvd_zmod_val_iff he] at hndvd1 ⊢
    rw [him_rel]
    exact mul_ne_zero lam.ne_zero hndvd1
  rw [sqCountMod_unit_eq_one_add_jacobi hp hodd he hndvd1,
      sqCountMod_unit_eq_one_add_jacobi hp hodd he hndvd2]
  have hmod : ((gMulModP p e w z₂).2.val : ℤ) ≡
      ((lam : ZMod p).val : ℤ) * ((gMulModP p e w z₁).2.val : ℤ) [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hval : ∀ y : ZMod (p ^ e), ((y.val : ℕ) : ZMod p) = f y := fun y => by
      have h1 : (y.val : ZMod (p ^ e)) = y := ZMod.natCast_zmod_val y
      calc ((y.val : ℕ) : ZMod p) = f (y.val : ZMod (p ^ e)) := by simp [f]
        _ = f y := by rw [h1]
    rw [hval, hval, ZMod.natCast_zmod_val, him_rel, sub_self]
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
  set c₁ := jacobiSym ((gMulModP p e w z₁).2.val : ℤ) p
  set ε := jacobiSym ((lam : ZMod p).val : ℤ) p
  have hc1_sq : c₁ ^ 2 = 1 := by
    have hne : c₁ ≠ 0 := by
      dsimp only [c₁]
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      intro h0
      rw [legendreSym.eq_zero_iff] at h0
      apply hndvd1
      have hnat : ((gMulModP p e w z₁).2.val : ZMod p) = 0 := by exact_mod_cast h0
      exact (ZMod.natCast_eq_zero_iff _ _).mp hnat
    rcases jacobiSym.trichotomy ((gMulModP p e w z₁).2.val : ℤ) p with h1 | h1 | h1
    · exact absurd h1 hne
    · rw [show c₁ = 1 from h1]; norm_num
    · rw [show c₁ = -1 from h1]; norm_num
  calc (1 + c₁) * (1 + ε * c₁)
      = 1 + c₁ + ε * c₁ + ε * c₁ ^ 2 := by ring
    _ = 1 + c₁ + ε * c₁ + ε * 1 := by rw [hc1_sq]
    _ = (1 + ε) * (1 + c₁) := by ring

/-- **Exact Odd-Prime Local Evaluation (Split-Norm Case)**:
When `p ∣ Δ` (`z₂ ≡ lam * z₁ mod p`) and `p ∣ z₁.norm`, every valid `w` automatically has
`p ∤ Im(w z₁)`, so `localS2 p e z₁ z₂ = (1 + (lam / p)) * localS0 p e z₁ z₂` identically
for EVERY `e ≥ 1`! -/
theorem localS2_eval_of_dvd_norm {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt} {lam : (ZMod p)ˣ}
    (hz₁ : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im))
    (hzn : (p : ℤ) ∣ z₁.norm)
    (hlam : (z₂.re : ZMod p) = (lam : ZMod p) * (z₁.re : ZMod p) ∧
            (z₂.im : ZMod p) = (lam : ZMod p) * (z₁.im : ZMod p)) :
    localS2 p e z₁ z₂ = (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * localS0 p e z₁ z₂ := by
  have hpt : ∀ w ∈ validWModP' p e z₁ z₂,
      (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
        (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ) =
      (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) *
        (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) := by
    intro w hw
    have hprim1 : isPrimModP p e (gMulModP p e w z₁) := (Finset.mem_filter.mp hw).2.2.1
    have hndvd1 : ¬ p ∣ (gMulModP p e w z₁).2.val :=
      (isPrimModP_gMulModP_iff_of_dvd_norm hp he hzn w).mp hprim1
    exact sqCount_prod_eq_of_ratio hp hodd he hlam hndvd1
  calc localS2 p e z₁ z₂
      = ∑ w ∈ validWModP' p e z₁ z₂,
          (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) *
            (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) :=
        Finset.sum_congr rfl hpt
    _ = (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * localS1a p e z₁ z₂ := by
        rw [← Finset.mul_sum]; rfl
    _ = (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * localS0 p e z₁ z₂ := by
        rw [localS1a_eq_localS0 hp hodd he hz₁]

/-- When `e ≥ 2`, `p ∣ y.val`, and `¬ p ^ 2 ∣ y.val`, `y` has NO square roots mod `p^e`. -/
lemma sqCountMod_eq_zero_of_exact_dvd {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    [NeZero (p ^ e)] {y : ZMod (p ^ e)} (h1 : p ∣ y.val) (h2 : ¬ p ^ 2 ∣ y.val) :
    sqCountMod (p ^ e) y = 0 := by
  unfold sqCountMod
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hdvd2 : p ^ 2 ∣ p ^ e := pow_dvd_pow p he
  have hdvd1 : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hx_val : x.val ^ 2 % (p ^ e) = y.val := by
    have := congrArg ZMod.val hx
    rw [ZMod.val_mul] at this
    simpa [sq] using this
  have hpx2 : p ∣ x.val ^ 2 := by
    have hmod : (x.val ^ 2) % p = 0 := by
      rw [← Nat.mod_mod_of_dvd (x.val ^ 2) hdvd1, hx_val]
      exact Nat.mod_eq_zero_of_dvd h1
    exact Nat.dvd_of_mod_eq_zero hmod
  have hpx : p ∣ x.val := hp.dvd_of_dvd_pow hpx2
  have hp2x2 : p ^ 2 ∣ x.val ^ 2 := by
    rcases hpx with ⟨k, hk⟩
    exact ⟨k ^ 2, by rw [hk]; ring⟩
  apply h2
  have hmod2 : y.val % (p ^ 2) = 0 := by
    rw [← hx_val, Nat.mod_mod_of_dvd (x.val ^ 2) hdvd2]
    exact Nat.mod_eq_zero_of_dvd hp2x2
  exact Nat.dvd_of_mod_eq_zero hmod2

/-- Cardinality of `(ZMod (p^e))` elements divisible by `p` in `.val`. -/
private lemma card_zmod_dvd_p {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)] :
    (Finset.univ.filter (fun x : ZMod (p ^ e) => p ∣ x.val)).card = p ^ (e - 1) :=
  card_multiples_of_p hp he

/-- Cardinality of primitive pairs in `(ZMod (p^e))²`: equals `p^(2e-2) * (p^2 - 1)`. -/
lemma card_primPairs_mod_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)] :
    (Finset.univ.filter (isPrimModP p e)).card = p ^ (2 * e - 2) * (p ^ 2 - 1) := by
  set M := Finset.univ.filter (fun x : ZMod (p ^ e) => p ∣ x.val)
  have hM : M.card = p ^ (e - 1) := card_zmod_dvd_p hp he
  have hcomp : (Finset.univ.filter (fun w : ZMod (p ^ e) × ZMod (p ^ e) => ¬ isPrimModP p e w)) =
      M ×ˢ M := by
    ext ⟨x, y⟩
    simp [M, isPrimModP]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))))
    (p := isPrimModP p e)
  rw [hcomp, Finset.card_product, hM, Finset.card_univ, Fintype.card_prod, ZMod.card] at hsplit
  have hpe_eq : p ^ e * p ^ e = p ^ (2 * e - 2) * p ^ 2 := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hsub_eq : p ^ (e - 1) * p ^ (e - 1) = p ^ (2 * e - 2) * 1 := by
    rw [← pow_add, mul_one]
    congr 1; omega
  rw [hpe_eq, hsub_eq] at hsplit
  have hle : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hmul_sub : p ^ (2 * e - 2) * (p ^ 2 - 1) + p ^ (2 * e - 2) * 1 = p ^ (2 * e - 2) * p ^ 2 := by
    rw [← mul_add, Nat.sub_add_cancel hle]
  omega

/-- Cardinality of primitive `w ∈ (ZMod (p^e))²` satisfying `p ∣ (gMulModP p e w z).2.val`
when `z` is primitive mod `p`: equals `p^(2e-2) * (p - 1)`. -/
private lemma card_primPairs_im_dvd_p {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    {z : GaussianInt} (hz : ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im)) :
    ((Finset.univ.filter (isPrimModP p e)).filter
      (fun w => p ∣ (gMulModP p e w z).2.val)).card = p ^ (2 * e - 2) * (p - 1) := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom hdvd (ZMod p)
  have hfiber_card : ∀ c : ZMod p,
      (Finset.univ.filter (fun y : ZMod (p ^ e) => f y = c)).card = p ^ (e - 1) := by
    intro c
    obtain ⟨y₀, hy₀⟩ := ZMod.castHom_surjective hdvd c
    have hbij : (Finset.univ.filter (fun y : ZMod (p ^ e) => f y = c)).card =
        (Finset.univ.filter (fun y : ZMod (p ^ e) => p ∣ y.val)).card := by
      refine Finset.card_bij (fun y _ => y - y₀) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [p_dvd_zmod_val_iff he]
        change f (y - y₀) = 0
        rw [map_sub, hy.2, hy₀, sub_self]
      · intro y₁ _ y₂ _ h; exact sub_left_inj.mp h
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨y + y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y y₀⟩
        have hy0 : f y = 0 := (p_dvd_zmod_val_iff he y).mp hy.2
        rw [map_add, hy0, zero_add, hy₀]
    rw [hbij, card_zmod_dvd_p hp he]
  have hunit_card : (Finset.univ.filter (fun x : ZMod (p ^ e) => ¬ p ∣ x.val)).card =
      p ^ (e - 1) * (p - 1) := by
    have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (p ^ e))))
      (p := fun x => p ∣ x.val)
    rw [card_zmod_dvd_p hp he, Finset.card_univ, ZMod.card] at hsp
    have hpow : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have h1 : p ^ (e - 1) + p ^ (e - 1) * (p - 1) = p ^ (e - 1) * p := by
      calc p ^ (e - 1) + p ^ (e - 1) * (p - 1)
          = p ^ (e - 1) * (1 + (p - 1)) := by ring
        _ = p ^ (e - 1) * p := by rw [Nat.add_sub_cancel' hp.pos]
    omega
  -- Split into `¬ p ∣ z.re` (fiber over `w.1`) vs `¬ p ∣ z.im` (fiber over `w.2`).
  by_cases hre : ¬ (p : ℤ) ∣ z.re
  · have hre_ne : (z.re : ZMod p) ≠ 0 := fun h0 => hre ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    set r : ZMod p := -(z.im : ZMod p) * (z.re : ZMod p)⁻¹
    have hchar : ∀ w : ZMod (p ^ e) × ZMod (p ^ e),
        (isPrimModP p e w ∧ p ∣ (gMulModP p e w z).2.val) ↔
        (¬ p ∣ w.1.val ∧ f w.2 = r * f w.1) := by
      intro w
      have him_iff : p ∣ (gMulModP p e w z).2.val ↔ f w.2 = r * f w.1 := by
        rw [p_dvd_zmod_val_iff he]
        change f (w.1 * (z.im : ZMod (p ^ e)) + w.2 * (z.re : ZMod (p ^ e))) = 0 ↔ _
        simp only [map_add, map_mul, f, map_intCast]
        constructor
        · intro h0
          have h1 : f w.2 * (z.re : ZMod p) = -(f w.1 * (z.im : ZMod p)) :=
            eq_neg_of_add_eq_zero_right h0
          calc f w.2 = (f w.2 * (z.re : ZMod p)) * (z.re : ZMod p)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hre_ne, mul_one]
            _ = -(f w.1 * (z.im : ZMod p)) * (z.re : ZMod p)⁻¹ := by rw [h1]
            _ = r * f w.1 := by dsimp only [r]; ring
        · intro h2
          rw [h2]
          have : r * f w.1 * (z.re : ZMod p) = -(f w.1 * (z.im : ZMod p)) := by
            dsimp only [r]
            calc (-(z.im : ZMod p) * (z.re : ZMod p)⁻¹) * f w.1 * (z.re : ZMod p)
                = -(f w.1 * (z.im : ZMod p)) * ((z.re : ZMod p)⁻¹ * (z.re : ZMod p)) := by ring
              _ = -(f w.1 * (z.im : ZMod p)) := by rw [inv_mul_cancel₀ hre_ne, mul_one]
          rw [this]; ring
      rw [him_iff]
      constructor
      · rintro ⟨hprim, h2⟩
        refine ⟨?_, h2⟩
        intro hp1
        apply hprim
        refine ⟨hp1, ?_⟩
        rw [p_dvd_zmod_val_iff he] at hp1 ⊢
        change f w.2 = 0
        rw [h2, hp1, mul_zero]
      · rintro ⟨hnp1, h2⟩
        exact ⟨fun hboth => hnp1 hboth.1, h2⟩
    have hset : ((Finset.univ.filter (isPrimModP p e)).filter
        (fun w => p ∣ (gMulModP p e w z).2.val)) =
        ((Finset.univ.filter (fun x : ZMod (p ^ e) => ¬ p ∣ x.val)).sigma
          (fun x => Finset.univ.filter (fun y : ZMod (p ^ e) => f y = r * f x))).map
          ⟨fun a => (a.1, a.2), fun a b h => by
            cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, Function.Embedding.coeFn_mk]
      rw [hchar (x, y)]
      constructor
      · intro h; exact ⟨⟨x, y⟩, h, rfl⟩
      · rintro ⟨⟨x', y'⟩, h, heq⟩
        cases heq; exact h
    rw [hset, Finset.card_map, Finset.card_sigma]
    simp_rw [hfiber_card]
    rw [Finset.sum_const, smul_eq_mul, hunit_card]
    have hpow : p ^ (e - 1) * (p - 1) * p ^ (e - 1) = p ^ (2 * e - 2) * (p - 1) := by
      calc p ^ (e - 1) * (p - 1) * p ^ (e - 1)
          = (p ^ (e - 1) * p ^ (e - 1)) * (p - 1) := by ring
        _ = p ^ (2 * e - 2) * (p - 1) := by rw [← pow_add]; congr 2; omega
    exact hpow
  · have him : ¬ (p : ℤ) ∣ z.im := fun h => hz ⟨not_not.mp hre, h⟩
    have him_ne : (z.im : ZMod p) ≠ 0 := fun h0 => him ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    set r : ZMod p := -(z.re : ZMod p) * (z.im : ZMod p)⁻¹
    have hchar : ∀ w : ZMod (p ^ e) × ZMod (p ^ e),
        (isPrimModP p e w ∧ p ∣ (gMulModP p e w z).2.val) ↔
        (¬ p ∣ w.2.val ∧ f w.1 = r * f w.2) := by
      intro w
      have him_iff : p ∣ (gMulModP p e w z).2.val ↔ f w.1 = r * f w.2 := by
        rw [p_dvd_zmod_val_iff he]
        change f (w.1 * (z.im : ZMod (p ^ e)) + w.2 * (z.re : ZMod (p ^ e))) = 0 ↔ _
        simp only [map_add, map_mul, f, map_intCast]
        constructor
        · intro h0
          have h1 : f w.1 * (z.im : ZMod p) = -(f w.2 * (z.re : ZMod p)) :=
            eq_neg_of_add_eq_zero_left h0
          calc f w.1 = (f w.1 * (z.im : ZMod p)) * (z.im : ZMod p)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ him_ne, mul_one]
            _ = -(f w.2 * (z.re : ZMod p)) * (z.im : ZMod p)⁻¹ := by rw [h1]
            _ = r * f w.2 := by dsimp only [r]; ring
        · intro h2
          rw [h2]
          have : r * f w.2 * (z.im : ZMod p) = -(f w.2 * (z.re : ZMod p)) := by
            dsimp only [r]
            calc (-(z.re : ZMod p) * (z.im : ZMod p)⁻¹) * f w.2 * (z.im : ZMod p)
                = -(f w.2 * (z.re : ZMod p)) * ((z.im : ZMod p)⁻¹ * (z.im : ZMod p)) := by ring
              _ = -(f w.2 * (z.re : ZMod p)) := by rw [inv_mul_cancel₀ him_ne, mul_one]
          rw [this]; ring
      rw [him_iff]
      constructor
      · rintro ⟨hprim, h1⟩
        refine ⟨?_, h1⟩
        intro hp2
        apply hprim
        refine ⟨?_, hp2⟩
        rw [p_dvd_zmod_val_iff he] at hp2 ⊢
        change f w.1 = 0
        rw [h1, hp2, mul_zero]
      · rintro ⟨hnp2, h1⟩
        exact ⟨fun hboth => hnp2 hboth.2, h1⟩
    have hset : ((Finset.univ.filter (isPrimModP p e)).filter
        (fun w => p ∣ (gMulModP p e w z).2.val)) =
        ((Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val)).sigma
          (fun y => Finset.univ.filter (fun x : ZMod (p ^ e) => f x = r * f y))).map
          ⟨fun a => (a.2, a.1), fun a b h => by
            cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, Function.Embedding.coeFn_mk]
      rw [hchar (x, y)]
      constructor
      · intro h; exact ⟨⟨y, x⟩, h, rfl⟩
      · rintro ⟨⟨y', x'⟩, h, heq⟩
        cases heq; exact h
    rw [hset, Finset.card_map, Finset.card_sigma]
    simp_rw [hfiber_card]
    rw [Finset.sum_const, smul_eq_mul, hunit_card]
    have hpow : p ^ (e - 1) * (p - 1) * p ^ (e - 1) = p ^ (2 * e - 2) * (p - 1) := by
      calc p ^ (e - 1) * (p - 1) * p ^ (e - 1)
          = (p ^ (e - 1) * p ^ (e - 1)) * (p - 1) := by ring
        _ = p ^ (2 * e - 2) * (p - 1) := by rw [← pow_add]; congr 2; omega
    exact hpow

/-- **Exact Odd-Prime Local Evaluation (Exact-Divisibility Non-Split Case)**:
When `p ∥ Δ` (`z₂ ≡ lam * z₁ mod p` and `¬ p^2 ∣ Δ`), `p ∤ z₁.norm`, and `e ≥ 2`,
every `w` with `p ∣ Im(w z₁)` has `sqCount(Im₁) * sqCount(Im₂) = 0`, giving the exact identity
`(p + 1) * localS2 p e z₁ z₂ = p * (1 + (lam / p)) * localS0 p e z₁ z₂`. -/
theorem localS2_eval_of_exact_dvd {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 2 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt} {lam : (ZMod p)ˣ}
    (hz₁ : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im))
    (hzn : ¬ (p : ℤ) ∣ z₁.norm)
    (hlam : (z₂.re : ZMod p) = (lam : ZMod p) * (z₁.re : ZMod p) ∧
            (z₂.im : ZMod p) = (lam : ZMod p) * (z₁.im : ZMod p))
    (hndvd2 : ¬ ((p : ℤ) ^ 2 ∣ gCross z₁ z₂)) :
    ((p : ℤ) + 1) * localS2 p e z₁ z₂ =
      (p : ℤ) * (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * localS0 p e z₁ z₂ := by
  have he1 : 1 ≤ e := by omega
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hdvd2 : p ^ 2 ∣ p ^ e := pow_dvd_pow p he
  have : Fact p.Prime := ⟨hp⟩
  -- Since `p ∤ z₁.norm` and `z₂ ≡ lam * z₁ (mod p)`, also `p ∤ z₂.norm`.
  have hzn2 : ¬ (p : ℤ) ∣ z₂.norm := by
    intro h0
    apply hzn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 ⊢
    have hrel : ((z₂.norm : ℤ) : ZMod p) = (lam : ZMod p) ^ 2 * ((z₁.norm : ℤ) : ZMod p) := by
      simp only [gnorm_eq, Int.cast_add, Int.cast_pow, hlam.1, hlam.2]; ring
    rw [hrel] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 lam.ne_zero)
  -- Therefore `validWModP' p e z₁ z₂ = Finset.univ.filter (isPrimModP p e)`.
  have hV_eq : validWModP' p e z₁ z₂ = Finset.univ.filter (isPrimModP p e) := by
    ext w
    simp only [validWModP', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isPrimModP_gMulModP_iff_of_not_dvd_norm hp he1 hzn,
        isPrimModP_gMulModP_iff_of_not_dvd_norm hp he1 hzn2]
    tauto
  set V := validWModP' p e z₁ z₂
  set Wunit := V.filter (fun w => ¬ p ∣ (gMulModP p e w z₁).2.val)
  set Wmult := V.filter (fun w => p ∣ (gMulModP p e w z₁).2.val)
  have hsplit_sum : localS2 p e z₁ z₂ =
      (∑ w ∈ Wunit, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
        (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ)) +
      (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
        (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ)) := by
    unfold localS2
    rw [← Finset.sum_filter_add_sum_filter_not V (fun w => ¬ p ∣ (gMulModP p e w z₁).2.val)]
    congr 1
    apply Finset.sum_congr (by ext w; simp [Wmult]) (fun _ _ => rfl)
  -- On `Wmult`, every term is ZERO because `p² ∣ Im₁ ∧ p² ∣ Im₂` contradicts `isPrimModP w` and `p ∥ Δ`!
  have hmult_zero : (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
      (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwV, hp_im1⟩
    have hw_prim : isPrimModP p e w := (Finset.mem_filter.mp hwV).2.1
    set f := ZMod.castHom hdvd (ZMod p)
    have hp_im2 : p ∣ (gMulModP p e w z₂).2.val := by
      rw [p_dvd_zmod_val_iff he1] at hp_im1 ⊢
      have him_rel : f (gMulModP p e w z₂).2 = (lam : ZMod p) * f (gMulModP p e w z₁).2 := by
        unfold gMulModP
        simp only [map_add, map_mul, f, map_intCast, hlam.1, hlam.2]; ring
      change f (gMulModP p e w z₂).2 = 0
      rw [him_rel, hp_im1, mul_zero]
    by_cases hp2_1 : p ^ 2 ∣ (gMulModP p e w z₁).2.val
    · have hp2_2 : ¬ p ^ 2 ∣ (gMulModP p e w z₂).2.val := by
        intro hp2_2
        -- Cramer's rule in `ZMod (p^2)`: `Δ * w.1 = Im₂ * z₁.re - Im₁ * z₂.re ≡ 0`,
        -- `Δ * w.2 = Im₁ * z₂.im - Im₂ * z₁.im ≡ 0`!
        set g := ZMod.castHom hdvd2 (ZMod (p ^ 2))
        have hg1 : g (gMulModP p e w z₁).2 = 0 := by
          have hcast : ((gMulModP p e w z₁).2.val : ZMod (p ^ 2)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hp2_1
          calc g (gMulModP p e w z₁).2
              = g ((gMulModP p e w z₁).2.val : ZMod (p ^ e)) := by rw [ZMod.natCast_zmod_val]
            _ = ((gMulModP p e w z₁).2.val : ZMod (p ^ 2)) := by simp [g]
            _ = 0 := hcast
        have hg2 : g (gMulModP p e w z₂).2 = 0 := by
          have hcast : ((gMulModP p e w z₂).2.val : ZMod (p ^ 2)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hp2_2
          calc g (gMulModP p e w z₂).2
              = g ((gMulModP p e w z₂).2.val : ZMod (p ^ e)) := by rw [ZMod.natCast_zmod_val]
            _ = ((gMulModP p e w z₂).2.val : ZMod (p ^ 2)) := by simp [g]
            _ = 0 := hcast
        have hcr1 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 2)) * g w.1 = 0 := by
          have hid : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 2)) * g w.1 =
              g (gMulModP p e w z₂).2 * (z₁.re : ZMod (p ^ 2)) -
              g (gMulModP p e w z₁).2 * (z₂.re : ZMod (p ^ 2)) := by
            unfold gCross gMulModP
            simp only [map_add, map_mul, g, map_intCast, Int.cast_sub, Int.cast_mul]; ring
          rw [hid, hg1, hg2]; ring
        have hcr2 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 2)) * g w.2 = 0 := by
          have hid : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 2)) * g w.2 =
              g (gMulModP p e w z₁).2 * (z₂.im : ZMod (p ^ 2)) -
              g (gMulModP p e w z₂).2 * (z₁.im : ZMod (p ^ 2)) := by
            unfold gCross gMulModP
            simp only [map_add, map_mul, g, map_intCast, Int.cast_sub, Int.cast_mul]; ring
          rw [hid, hg1, hg2]; ring
        -- Since `p ∣ gCross z₁ z₂` and `¬ p^2 ∣ gCross z₁ z₂`, `p^2 ∣ Δ * x` implies `p ∣ x`!
        have hp_dvd_Δ : (p : ℤ) ∣ gCross z₁ z₂ := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          unfold gCross; push_cast; rw [hlam.1, hlam.2]; ring
        rcases hp_dvd_Δ with ⟨q, hq⟩
        have hnq : ¬ (p : ℤ) ∣ q := fun ⟨r, hr⟩ => hndvd2 ⟨r, by rw [hq, hr]; ring⟩
        have hstep : ∀ x : ZMod (p ^ e),
            ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 2)) * g x = 0 → p ∣ x.val := by
          intro x hx
          have hxZ : ((gCross z₁ z₂ * (x.val : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
            push_cast
            have hgx : ((x.val : ℕ) : ZMod (p ^ 2)) = g x := by
              calc ((x.val : ℕ) : ZMod (p ^ 2)) = g (x.val : ZMod (p ^ e)) := by simp [g]
                _ = g x := by rw [ZMod.natCast_zmod_val]
            simpa [hgx] using hx
          have hdvd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ * (x.val : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxZ
          rcases hdvd_p2 with ⟨t, ht⟩
          have hp_posZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hq_mul : q * (x.val : ℤ) = (p : ℤ) * t := by
            have h1 : (p : ℤ) * (q * (x.val : ℤ)) = (p : ℤ) * ((p : ℤ) * t) := by
              have : ((p ^ 2 : ℕ) : ℤ) * t = (p : ℤ) * ((p : ℤ) * t) := by push_cast; ring
              rw [← this, ← ht, hq]; ring
            exact mul_left_cancel₀ hp_posZ h1
          have hp_dvd_qx : (p : ℤ) ∣ q * (x.val : ℤ) := ⟨t, hq_mul⟩
          have hp_dvd_x : (p : ℤ) ∣ (x.val : ℤ) :=
            ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_qx).resolve_left hnq
          exact_mod_cast hp_dvd_x
        exact hw_prim ⟨hstep w.1 hcr1, hstep w.2 hcr2⟩
      rw [sqCountMod_eq_zero_of_exact_dvd hp he hp_im2 hp2_2]; simp
    · rw [sqCountMod_eq_zero_of_exact_dvd hp he hp_im1 hp2_1]; simp
  -- On `Wunit`, `sqCount(Im₁) * sqCount(Im₂) = (1 + (lam/p)) * sqCount(Im₁)`, and `∑_{Wunit} sqCount(Im₁) = |Wunit|`!
  have hunit_eval :
      (∑ w ∈ Wunit, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
        (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ)) =
      (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * (Wunit.card : ℤ) := by
    have hpt : ∀ w ∈ Wunit,
        (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
          (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ) =
        (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) *
          (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) := fun w hw =>
      sqCount_prod_eq_of_ratio hp hodd he1 hlam (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    congr 1
    -- Apply `sum_sqCountMod_eq_card_of_mod_p_invariant` to `Wunit`!
    refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he1 hz₁ Wunit ?_ ?_
    · intro t w hw
      rcases Finset.mem_filter.mp hw with ⟨hwV, hnd⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hV_eq, Finset.mem_filter] at hwV ⊢
        exact ⟨Finset.mem_univ _, (isPrimModP_unit_mul hp he1 t w).mpr hwV.2⟩
      · rw [gMulModP_unit_mul]
        intro hpd
        rw [p_dvd_zmod_val_iff he1] at hpd hnd
        have : ZMod.castHom hdvd (ZMod p) ((t : ZMod (p ^ e)) * (gMulModP p e w z₁).2) = 0 := hpd
        rw [map_mul] at this
        have ht_ne : ZMod.castHom hdvd (ZMod p) (t : ZMod (p ^ e)) ≠ 0 := by
          intro ht0
          have h1 := congrArg (ZMod.castHom hdvd (ZMod p)) t.mul_inv
          rw [map_mul, map_one, ht0, zero_mul] at h1
          exact zero_ne_one h1
        exact hnd ((mul_eq_zero.mp this).resolve_left ht_ne)
    · intro w w' h1 h2
      have hsame_prim : isPrimModP p e w ↔ isPrimModP p e w' := by
        simp only [isPrimModP, Nat.dvd_iff_mod_eq_zero, h1, h2]
      have hsame_im : p ∣ (gMulModP p e w z₁).2.val ↔ p ∣ (gMulModP p e w' z₁).2.val := by
        simp only [p_dvd_zmod_val_iff he1]
        have hf : ∀ a b : ZMod (p ^ e), a.val % p = b.val % p →
            ZMod.castHom hdvd (ZMod p) a = ZMod.castHom hdvd (ZMod p) b := by
          intro a b hab
          have ha : ZMod.castHom hdvd (ZMod p) a = (a.val : ZMod p) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val a]
            exact map_natCast (ZMod.castHom hdvd (ZMod p)) a.val
          have hb : ZMod.castHom hdvd (ZMod p) b = (b.val : ZMod p) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val b]
            exact map_natCast (ZMod.castHom hdvd (ZMod p)) b.val
          rw [ha, hb, ZMod.natCast_eq_natCast_iff']
          exact hab
        have hfw1 := hf w.1 w'.1 h1
        have hfw2 := hf w.2 w'.2 h2
        unfold gMulModP
        simp only [map_add, map_mul, hfw1, hfw2]
      simp only [Wunit, Finset.mem_filter, hV_eq, Finset.mem_univ, true_and, hsame_prim, hsame_im]
  -- Exact cardinality ratio: `(p + 1) * Wunit.card = p * V.card`!
  have hcard_ratio : ((p : ℤ) + 1) * (Wunit.card : ℤ) = (p : ℤ) * (V.card : ℤ) := by
    have hV_card : V.card = p ^ (2 * e - 2) * (p ^ 2 - 1) := by
      rw [hV_eq]; exact card_primPairs_mod_pow hp he1
    have hWmult_card : Wmult.card = p ^ (2 * e - 2) * (p - 1) := by
      change (V.filter (fun w => p ∣ (gMulModP p e w z₁).2.val)).card = _
      rw [hV_eq]; exact card_primPairs_im_dvd_p hp he1 hz₁
    have hcard_split : Wunit.card + Wmult.card = V.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := V)
        (p := fun w => ¬ p ∣ (gMulModP p e w z₁).2.val)
      have h2 : V.filter (fun w => ¬ ¬ p ∣ (gMulModP p e w z₁).2.val) = Wmult := by
        ext w; simp [Wmult]
      rw [h2] at h1; exact h1
    have hV_Z : (V.card : ℤ) = ((p ^ (2 * e - 2) : ℕ) : ℤ) * ((p : ℤ) ^ 2 - 1) := by
      rw [hV_card, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 p hp.pos)]; push_cast; ring
    have hM_Z : (Wmult.card : ℤ) = ((p ^ (2 * e - 2) : ℕ) : ℤ) * ((p : ℤ) - 1) := by
      rw [hWmult_card, Nat.cast_mul, Nat.cast_sub hp.pos]; push_cast; ring
    have hsp_Z : (Wunit.card : ℤ) + (Wmult.card : ℤ) = (V.card : ℤ) := by exact_mod_cast hcard_split
    nlinarith
  rw [hsplit_sum, hmult_zero, hunit_eval]
  have hS0 : localS0 p e z₁ z₂ = (V.card : ℤ) := rfl
  rw [hS0]
  calc ((p : ℤ) + 1) * ((1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * (Wunit.card : ℤ) + 0)
      = (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * (((p : ℤ) + 1) * (Wunit.card : ℤ)) := by ring
    _ = (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * ((p : ℤ) * (V.card : ℤ)) := by rw [hcard_ratio]
    _ = (p : ℤ) * (1 + jacobiSym ((lam : ZMod p).val : ℤ) p) * (V.card : ℤ) := by ring

/-! ### Section 3: Exact Zero-Mean Identity over Primitive `z₂ (mod p^e)` -/

/-- Multiplication in `(ZMod (p^e))[i]` on two `ZMod (p^e) × ZMod (p^e)` pairs. -/
def gMulModPair (p e : ℕ) (w u : ZMod (p ^ e) × ZMod (p ^ e)) :
    ZMod (p ^ e) × ZMod (p ^ e) :=
  (w.1 * u.1 - w.2 * u.2, w.1 * u.2 + w.2 * u.1)

/-- Valid `w ∈ (ZMod (p^e))²` for a pair of residue classes `u₁, u₂ ∈ (ZMod (p^e))²`. -/
noncomputable def validWModPair (p e : ℕ) [NeZero (p ^ e)] (u₁ u₂ : ZMod (p ^ e) × ZMod (p ^ e)) :
    Finset (ZMod (p ^ e) × ZMod (p ^ e)) :=
  Finset.univ.filter (fun w =>
    isPrimModP p e w ∧
    isPrimModP p e (gMulModPair p e w u₁) ∧
    isPrimModP p e (gMulModPair p e w u₂))

/-- Local `S₀` count as a function of residue classes `u₁, u₂ ∈ (ZMod (p^e))²`. -/
noncomputable def localS0Mod (p e : ℕ) [NeZero (p ^ e)] (u₁ u₂ : ZMod (p ^ e) × ZMod (p ^ e)) : ℤ :=
  ((validWModPair p e u₁ u₂).card : ℤ)

/-- Local `S₂` count as a function of residue classes `u₁, u₂ ∈ (ZMod (p^e))²`. -/
noncomputable def localS2Mod (p e : ℕ) [NeZero (p ^ e)] (u₁ u₂ : ZMod (p ^ e) × ZMod (p ^ e)) : ℤ :=
  ∑ w ∈ validWModPair p e u₁ u₂,
    (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
      (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)

/-- Reduction of `z : GaussianInt` to `ZMod (p^e) × ZMod (p^e)`. -/
def zToModPair (p e : ℕ) (z : GaussianInt) : ZMod (p ^ e) × ZMod (p ^ e) :=
  ((z.re : ZMod (p ^ e)), (z.im : ZMod (p ^ e)))

lemma gMulModPair_zToModPair (p e : ℕ) (w : ZMod (p ^ e) × ZMod (p ^ e)) (z : GaussianInt) :
    gMulModPair p e w (zToModPair p e z) = gMulModP p e w z := rfl

lemma localS0_eq_localS0Mod (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) :
    localS0 p e z₁ z₂ = localS0Mod p e (zToModPair p e z₁) (zToModPair p e z₂) := rfl

lemma localS2_eq_localS2Mod (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) :
    localS2 p e z₁ z₂ = localS2Mod p e (zToModPair p e z₁) (zToModPair p e z₂) := rfl

lemma gMulModPair_comm (p e : ℕ) (w u : ZMod (p ^ e) × ZMod (p ^ e)) :
    gMulModPair p e w u = gMulModPair p e u w := by
  unfold gMulModPair
  ext <;> ring

/-- Lifting a primitive pair `u ∈ (ZMod (p^e))²` to a `GaussianInt` primitive mod `p`. -/
private lemma lift_primPair {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (u : ZMod (p ^ e) × ZMod (p ^ e)) (hu : isPrimModP p e u) :
    ∃ z : GaussianInt, zToModPair p e z = u ∧ ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
  refine ⟨⟨(u.1.val : ℤ), (u.2.val : ℤ)⟩, ?_, ?_⟩
  · unfold zToModPair
    ext <;> simp
  · rintro ⟨h1, h2⟩
    exact hu ⟨Int.natCast_dvd_natCast.mp h1, Int.natCast_dvd_natCast.mp h2⟩

/-- **Exact Zero-Mean Theorem**:
For EVERY odd prime `p`, EVERY `e ≥ 1`, and EVERY primitive `u₁ ∈ (ZMod (p^e))²`,
summing `localS2Mod p e u₁ u₂` over all primitive `u₂ ∈ (ZMod (p^e))²` equals
summing `localS0Mod p e u₁ u₂` over all primitive `u₂`!
Consequently `localS2Mod - localS0Mod` has zero principal-character component mod `p^e`. -/
theorem sum_localS2Mod_eq_sum_localS0Mod {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (u₁ : ZMod (p ^ e) × ZMod (p ^ e)) (hu₁ : isPrimModP p e u₁) :
    (∑ u₂ ∈ Finset.univ.filter (isPrimModP p e), localS2Mod p e u₁ u₂) =
    ∑ u₂ ∈ Finset.univ.filter (isPrimModP p e), localS0Mod p e u₁ u₂ := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  set P := Finset.univ.filter (isPrimModP p e)
  set W₁ := Finset.univ.filter (fun w : ZMod (p ^ e) × ZMod (p ^ e) =>
    isPrimModP p e w ∧ isPrimModP p e (gMulModPair p e w u₁))
  let U : (ZMod (p ^ e) × ZMod (p ^ e)) → Finset (ZMod (p ^ e) × ZMod (p ^ e)) :=
    fun w => P.filter (fun u₂ => isPrimModP p e (gMulModPair p e w u₂))
  -- Step 1: Swap sums over `u₂ ∈ P` and `w ∈ validWModPair`.
  have hswap2 : (∑ u₂ ∈ P, localS2Mod p e u₁ u₂) =
      ∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
        (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) := by
    unfold localS2Mod
    simp_rw [Finset.mul_sum]
    have hlhs : (∑ u₂ ∈ P, ∑ w ∈ validWModPair p e u₁ u₂,
        (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
          (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) =
        ∑ u₂ ∈ P, ∑ w ∈ W₁,
          if isPrimModP p e (gMulModPair p e w u₂) then
            (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
              (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)
          else 0 := by
      apply Finset.sum_congr rfl; intro u₂ _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext w; simp [validWModPair, W₁, and_assoc]
    rw [hlhs, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [← Finset.sum_filter]
  have hswap0 : (∑ u₂ ∈ P, localS0Mod p e u₁ u₂) =
      ∑ w ∈ W₁, ((U w).card : ℤ) := by
    unfold localS0Mod
    have hlhs : (∑ u₂ ∈ P, ((validWModPair p e u₁ u₂).card : ℤ)) =
        ∑ u₂ ∈ P, ∑ w ∈ W₁,
          if isPrimModP p e (gMulModPair p e w u₂) then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro u₂ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [validWModPair, W₁, and_assoc]
    rw [hlhs, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Helper: `isPrimModP p e (gMulModPair p e a b)` depends only on `a mod p` and `b mod p`.
  have hprim_modp : ∀ (a a' b b' : ZMod (p ^ e) × ZMod (p ^ e)),
      a.1.val % p = a'.1.val % p → a.2.val % p = a'.2.val % p →
      b.1.val % p = b'.1.val % p → b.2.val % p = b'.2.val % p →
      (isPrimModP p e (gMulModPair p e a b) ↔ isPrimModP p e (gMulModPair p e a' b')) := by
    intro a a' b b' ha1 ha2 hb1 hb2
    have hf : ∀ x y : ZMod (p ^ e), x.val % p = y.val % p →
        ZMod.castHom hdvd (ZMod p) x = ZMod.castHom hdvd (ZMod p) y := by
      intro x y hxy
      have hx : ZMod.castHom hdvd (ZMod p) x = (x.val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast (ZMod.castHom hdvd (ZMod p)) x.val
      have hy : ZMod.castHom hdvd (ZMod p) y = (y.val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        exact map_natCast (ZMod.castHom hdvd (ZMod p)) y.val
      rw [hx, hy, ZMod.natCast_eq_natCast_iff']; exact hxy
    simp only [isPrimModP, p_dvd_zmod_val_iff he, gMulModPair, map_sub, map_add, map_mul,
      hf a.1 a'.1 ha1, hf a.2 a'.2 ha2, hf b.1 b'.1 hb1, hf b.2 b'.2 hb2]
  have hprim_unit_mul : ∀ (t : (ZMod (p ^ e))ˣ) (a b : ZMod (p ^ e) × ZMod (p ^ e)),
      isPrimModP p e (gMulModPair p e ((t : ZMod (p ^ e)) * a.1, (t : ZMod (p ^ e)) * a.2) b) ↔
      isPrimModP p e (gMulModPair p e a b) := by
    intro t a b
    have heq : gMulModPair p e ((t : ZMod (p ^ e)) * a.1, (t : ZMod (p ^ e)) * a.2) b =
        ((t : ZMod (p ^ e)) * (gMulModPair p e a b).1,
         (t : ZMod (p ^ e)) * (gMulModPair p e a b).2) := by
      unfold gMulModPair; ext <;> ring
    rw [heq]
    exact isPrimModP_unit_mul hp he t (gMulModPair p e a b)
  -- Step 2: For every `w ∈ W₁`, `∑_{u₂ ∈ U w} sqCount(Im(w * u₂)) = (U w).card`!
  have hinner : ∀ w ∈ W₁,
      (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) = ((U w).card : ℤ) := by
    intro w hw
    have hw_prim : isPrimModP p e w := (Finset.mem_filter.mp hw).2.1
    obtain ⟨zw, hzw_eq, hzw_prim⟩ := lift_primPair hp he w hw_prim
    have hrew : (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) =
        ∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModP p e u₂ zw).2 : ℤ) := by
      apply Finset.sum_congr rfl; intro u₂ _
      rw [gMulModPair_comm, ← hzw_eq, gMulModPair_zToModPair]
    rw [hrew]
    refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he hzw_prim (U w) ?_ ?_
    · intro t u₂ hu₂
      rcases Finset.mem_filter.mp hu₂ with ⟨hu₂P, hwu₂⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isPrimModP_unit_mul hp he t u₂).mpr (Finset.mem_filter.mp hu₂P).2⟩, ?_⟩
      rw [gMulModPair_comm] at hwu₂ ⊢
      exact (hprim_unit_mul t u₂ w).mpr hwu₂
    · intro u u' h1 h2
      have hp1 : isPrimModP p e u ↔ isPrimModP p e u' := by
        simp only [isPrimModP, Nat.dvd_iff_mod_eq_zero, h1, h2]
      have hp2 : isPrimModP p e (gMulModPair p e w u) ↔ isPrimModP p e (gMulModPair p e w u') :=
        hprim_modp w w u u' rfl rfl h1 h2
      simp only [U, P, Finset.mem_filter, Finset.mem_univ, true_and, hp1, hp2]
  rw [hswap2, hswap0]
  have hstep2 : (∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
      (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ))) =
      ∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) * ((U w).card : ℤ) :=
    Finset.sum_congr rfl (fun w hw => by rw [hinner w hw])
  rw [hstep2]
  -- Step 3: Fiber `w ∈ W₁` by `n = (U w).card ∈ Finset.range ((p^e)^2 + 1)`!
  obtain ⟨z₁, hz₁_eq, hz₁_prim⟩ := lift_primPair hp he u₁ hu₁
  set N := (p ^ e) ^ 2 + 1
  have hcard_lt : ∀ w ∈ W₁, (U w).card ∈ Finset.range N := fun w _ => by
    rw [Finset.mem_range]
    have hle : (U w).card ≤ Fintype.card (ZMod (p ^ e) × ZMod (p ^ e)) := Finset.card_le_univ _
    rw [Fintype.card_prod, ZMod.card] at hle
    have : p ^ e * p ^ e = (p ^ e) ^ 2 := by ring
    omega
  have hfiber_lhs : (∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) * ((U w).card : ℤ)) =
      ∑ n ∈ Finset.range N, (n : ℤ) *
        (∑ w ∈ W₁.filter (fun w => (U w).card = n),
          (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcard_lt]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w hw
    have hn : (U w).card = n := (Finset.mem_filter.mp hw).2
    rw [hn, ← hz₁_eq, gMulModPair_zToModPair, mul_comm]
  have hfiber_rhs : (∑ w ∈ W₁, ((U w).card : ℤ)) =
      ∑ n ∈ Finset.range N, (n : ℤ) * ((W₁.filter (fun w => (U w).card = n)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcard_lt]
    apply Finset.sum_congr rfl; intro n _
    have hcongr : (∑ w ∈ W₁.filter (fun w => (U w).card = n), ((U w).card : ℤ)) =
        ∑ _w ∈ W₁.filter (fun w => (U w).card = n), (n : ℤ) :=
      Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfiber_lhs, hfiber_rhs]
  apply Finset.sum_congr rfl; intro n _
  congr 1
  -- Apply `sum_sqCountMod_eq_card_of_mod_p_invariant` to `W₁.filter (fun w => (U w).card = n)`!
  refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he hz₁_prim
    (W₁.filter (fun w => (U w).card = n)) ?_ ?_
  · intro t w hw
    rcases Finset.mem_filter.mp hw with ⟨hw1, hcard⟩
    rcases Finset.mem_filter.mp hw1 with ⟨_, hw_prim, hwu1⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPrimModP_unit_mul hp he t w).mpr hw_prim,
      (hprim_unit_mul t w u₁).mpr hwu1⟩, ?_⟩
    have hUeq : U ((t : ZMod (p ^ e)) * w.1, (t : ZMod (p ^ e)) * w.2) = U w := by
      ext u₂
      simp only [U, Finset.mem_filter]
      exact and_congr_right (fun _ => hprim_unit_mul t w u₂)
    rw [hUeq, hcard]
  · intro w w' h1 h2
    have hUeq : U w = U w' := by
      ext u₂
      simp only [U, Finset.mem_filter]
      exact and_congr_right (fun _ => hprim_modp w w' u₂ u₂ h1 h2 rfl rfl)
    have hp1 : isPrimModP p e w ↔ isPrimModP p e w' := by
      simp only [isPrimModP, Nat.dvd_iff_mod_eq_zero, h1, h2]
    have hp2 : isPrimModP p e (gMulModPair p e w u₁) ↔ isPrimModP p e (gMulModPair p e w' u₁) :=
      hprim_modp w w' u₁ u₁ h1 h2 rfl rfl
    simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and, hp1, hp2, hUeq]

/-! ### Section 4: Polar-Coordinate Angular Weight and Exact Rank-1 Separation -/

/-- Exact `2π`-periodic polar angular weight: `1 / √(sin θ)` when `cos θ > 0` and `sin θ ≥ δ`,
else `0`. In polar coordinates `w = r e^{i φ}`, this matches the exact first-quadrant angular
sector `0 < Re(w z) ∧ δ |w||z| ≤ Im(w z)` with `θ = φ + arg z`. -/
noncomputable def polarAngWeight (δ θ : ℝ) : ℝ :=
  if 0 < Real.cos θ ∧ δ ≤ Real.sin θ then 1 / Real.sqrt (Real.sin θ) else 0

lemma polarAngWeight_nonneg (δ θ : ℝ) : 0 ≤ polarAngWeight δ θ := by
  unfold polarAngWeight
  split_ifs
  · positivity
  · exact le_rfl

lemma polarAngWeight_le {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    polarAngWeight δ θ ≤ 1 / Real.sqrt δ := by
  unfold polarAngWeight
  split_ifs with h
  · exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt h.2)
  · positivity

lemma polarAngWeight_periodic (δ : ℝ) :
    Function.Periodic (polarAngWeight δ) (2 * Real.pi) := by
  intro θ
  unfold polarAngWeight
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma polarAngWeight_eq_on_Icc {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    polarAngWeight δ θ =
      if Real.arcsin δ ≤ θ ∧ θ < Real.pi / 2 then 1 / Real.sqrt (Real.sin θ) else 0 := by
  unfold polarAngWeight
  have hcond : (0 < Real.cos θ ∧ δ ≤ Real.sin θ) ↔ (Real.arcsin δ ≤ θ ∧ θ < Real.pi / 2) := by
    constructor
    · rintro ⟨hcos, hsin⟩
      have hlt_pi2 : θ < Real.pi / 2 := by
        by_contra hge
        push_neg at hge
        by_cases hle3 : θ ≤ Real.pi + Real.pi / 2
        · have hcos_le : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge hle3
          linarith
        · have hsin_le : Real.sin θ ≤ 0 := by
            have h2 : 0 ≤ 2 * Real.pi - θ := by linarith
            have h3 : 2 * Real.pi - θ ≤ Real.pi := by linarith [Real.pi_pos]
            have hs := Real.sin_nonneg_of_nonneg_of_le_pi h2 h3
            rw [Real.sin_two_pi_sub] at hs
            linarith
          linarith
      refine ⟨?_, hlt_pi2⟩
      rw [← Real.arcsin_sin (by linarith [Real.pi_pos]) hlt_pi2.le]
      exact Real.arcsin_le_arcsin hsin
    · rintro ⟨hlo, hhi⟩
      have hpos : 0 < θ := lt_of_lt_of_le (by rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by linarith) hδ (by linarith)) hlo
      refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩, ?_⟩
      have hsin_le : Real.sin (Real.arcsin δ) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.arcsin_nonneg.mpr hδ.le, Real.pi_pos]) hhi.le hlo
      rwa [Real.sin_arcsin (by linarith) hδ1] at hsin_le
  by_cases h : 0 < Real.cos θ ∧ δ ≤ Real.sin θ
  · rw [if_pos h, if_pos (hcond.mp h)]
  · rw [if_neg h, if_neg (mt hcond.mpr h)]

private lemma intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hbd : ∀ x, ‖f x‖ ≤ C) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  have h1 : MeasureTheory.IntegrableOn f (Set.Ioc a b) MeasureTheory.volume :=
    MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall hbd)
  have h2 : MeasureTheory.IntegrableOn f (Set.Ioc b a) MeasureTheory.volume :=
    MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall hbd)
  exact ⟨h1, h2⟩

private lemma measurable_polarAngWeight (δ : ℝ) : Measurable (polarAngWeight δ) := by
  unfold polarAngWeight
  have hs : MeasurableSet {θ : ℝ | 0 < Real.cos θ ∧ δ ≤ Real.sin θ} :=
    (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
      Real.continuous_cos.measurable).inter
    (measurableSet_le (measurable_const : Measurable (fun _ : ℝ => δ))
      Real.continuous_sin.measurable)
  exact Measurable.ite hs
    (measurable_const.div (Real.continuous_sqrt.measurable.comp Real.continuous_sin.measurable))
    measurable_const

/-- `L²` bound on `polarAngWeight δ`: for any shift `θ₀` and `0 < δ ≤ 1 / 2`,
`∫ φ in 0..(2π), (polarAngWeight δ (φ + θ₀))² ≤ 2 * log (2 / δ)`. -/
theorem integral_polarAngWeight_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (θ₀ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (polarAngWeight δ (φ + θ₀)) ^ 2 ≤
      2 * Real.log (2 / δ) := by
  -- Shift by `θ₀` using `2π`-periodicity of `polarAngWeight δ ^ 2`.
  have hper : Function.Periodic (fun t => (polarAngWeight δ t) ^ 2) (2 * Real.pi) :=
    fun t => by dsimp only; rw [polarAngWeight_periodic δ t]
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), (polarAngWeight δ (φ + θ₀)) ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (polarAngWeight δ θ) ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => (polarAngWeight δ t) ^ 2) θ₀]
    simpa [zero_add, add_comm] using hper.intervalIntegral_add_eq θ₀ 0
  rw [hshift]
  set a := Real.arcsin δ
  have ha_ge : δ ≤ a := by
    have h1 : Real.sin δ ≤ δ := Real.sin_le hδ0.le
    calc δ = Real.arcsin (Real.sin δ) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm
      _ ≤ Real.arcsin δ := Real.arcsin_le_arcsin h1
  have ha_pos : 0 < a := lt_of_lt_of_le hδ0 ha_ge
  have ha_lt : a < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) (by linarith) le_rfl
  have hpi2_lt : Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
  -- Define an explicit upper envelope `U θ = if a ≤ θ ∧ θ < π/2 then (π / 2) / θ else 0`.
  -- Notice `(polarAngWeight δ θ)² ≤ (π / 2) / θ` on `[a, π/2)` and `0` elsewhere on `[0, 2π]`!
  have hle_pt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (polarAngWeight δ θ) ^ 2 ≤
        if a ≤ θ ∧ θ < Real.pi / 2 then (Real.pi / 2) / θ else 0 := by
    intro θ ⟨hθ0, hθ2⟩
    rw [polarAngWeight_eq_on_Icc hδ0 (by linarith) hθ0 hθ2]
    split_ifs with h
    · have hθpos : 0 < θ := lt_of_lt_of_le ha_pos h.1
      have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθpos.le h.2.le
      have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin_ge
      rw [div_pow, one_pow, Real.sq_sqrt hsin_pos.le]
      rw [div_le_div_iff₀ hsin_pos hθpos]
      have : (Real.pi / 2) * ((2 / Real.pi) * θ) = θ := by field_simp [Real.pi_ne_zero]
      nlinarith [Real.pi_pos]
    · norm_num
  have hint_lhs : IntervalIntegrable (fun θ => (polarAngWeight δ θ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) := by
    refine intervalIntegrable_of_measurable_bound (C := (1 / Real.sqrt δ) ^ 2)
      ((measurable_polarAngWeight δ).pow_const 2) (fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (polarAngWeight_nonneg δ θ) (polarAngWeight_le hδ0 θ) 2
  set g : ℝ → ℝ := fun θ => if a ≤ θ ∧ θ < Real.pi / 2 then (Real.pi / 2) / θ else 0
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := by
    have hs_g : MeasurableSet {θ : ℝ | a ≤ θ ∧ θ < Real.pi / 2} :=
      (measurableSet_le (measurable_const : Measurable (fun _ : ℝ => a)) measurable_id).inter
      (measurableSet_lt measurable_id (measurable_const : Measurable (fun _ : ℝ => Real.pi / 2)))
    have hmeas_g : Measurable g :=
      Measurable.ite hs_g (measurable_const.div measurable_id) measurable_const
    refine intervalIntegrable_of_measurable_bound (C := (Real.pi / 2) / a) hmeas_g (fun θ => ?_)
    dsimp only [g]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [lt_of_lt_of_le ha_pos h.1, Real.pi_pos])]
      exact div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) ha_pos h.1
    · simp; positivity [Real.pi_pos, ha_pos]
  have hstep1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (polarAngWeight δ θ) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
    intervalIntegral.integral_mono_on (by positivity [Real.pi_pos]) hint_lhs hint_g hle_pt
  -- Compute `∫_0^{2π} g θ dθ = ∫_a^{π/2} (π/2)/θ dθ = (π/2) * log((π/2)/a)`!
  have hg_split1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      (∫ θ in (0 : ℝ)..a, g θ) + (∫ θ in a..(2 * Real.pi), g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))))
      (hint_g.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩)) Set.right_mem_uIcc))).symm
  have hg_split2 : ∫ θ in a..(2 * Real.pi), g θ =
      (∫ θ in a..(Real.pi / 2), g θ) + (∫ θ in (Real.pi / 2)..(2 * Real.pi), g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩))))
      (hint_g.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩))
        Set.right_mem_uIcc))).symm
  have hg_zero1 : ∫ θ in (0 : ℝ)..a, g θ = 0 := by
    have h1 : ∫ θ in (0 : ℝ)..a, g θ = ∫ θ in (0 : ℝ)..a, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_of_le ha_pos.le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton a)] with θ hne hmem
      have hneq : θ ≠ a := hne
      exact if_neg (fun h => hneq (le_antisymm hmem.2 h.1))
    rw [h1, intervalIntegral.integral_zero]
  have hg_zero2 : ∫ θ in (Real.pi / 2)..(2 * Real.pi), g θ = 0 := by
    have h1 : ∫ θ in (Real.pi / 2)..(2 * Real.pi), g θ =
        ∫ θ in (Real.pi / 2)..(2 * Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le hpi2_lt.le] at hθ
      exact if_neg (fun h => by linarith [h.2, hθ.1])
    rw [h1, intervalIntegral.integral_zero]
  have hg_mid : ∫ θ in a..(Real.pi / 2), g θ =
      (Real.pi / 2) * Real.log ((Real.pi / 2) / a) := by
    have h1 : ∫ θ in a..(Real.pi / 2), g θ =
        ∫ θ in a..(Real.pi / 2), (Real.pi / 2) * θ⁻¹ := by
      rw [intervalIntegral.integral_of_le ha_lt.le, intervalIntegral.integral_of_le ha_lt.le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (Real.pi / 2))]
        with θ hne hmem
      have hneq : θ ≠ Real.pi / 2 := hne
      dsimp only [g]
      rw [if_pos ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hneq⟩, div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ha_pos (by positivity [Real.pi_pos])]
  have hlog_le : (Real.pi / 2) * Real.log ((Real.pi / 2) / a) ≤ 2 * Real.log (2 / δ) := by
    have hratio_le : (Real.pi / 2) / a ≤ 2 / δ := by
      rw [div_le_div_iff₀ ha_pos hδ0]
      nlinarith [Real.pi_lt_four]
    have hratio_ge : 1 ≤ (Real.pi / 2) / a := by
      rw [one_le_div ha_pos]; exact ha_lt.le
    have hlog1 : 0 ≤ Real.log ((Real.pi / 2) / a) := Real.log_nonneg hratio_ge
    have hlog2 : Real.log ((Real.pi / 2) / a) ≤ Real.log (2 / δ) :=
      Real.log_le_log (by positivity [Real.pi_pos, ha_pos]) hratio_le
    nlinarith [Real.pi_lt_four]
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), (polarAngWeight δ θ) ^ 2
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hstep1
    _ = (Real.pi / 2) * Real.log ((Real.pi / 2) / a) := by
        rw [hg_split1, hg_split2, hg_zero1, hg_zero2, hg_mid]; ring
    _ ≤ 2 * Real.log (2 / δ) := hlog_le

/-- `L¹` bound on `polarAngWeight δ`: for any shift `θ₀` and `0 < δ ≤ 1`,
`∫ φ in 0..(2π), polarAngWeight δ (φ + θ₀) ≤ 4`. -/
theorem integral_polarAngWeight_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (θ₀ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), polarAngWeight δ (φ + θ₀) ≤ 4 := by
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), polarAngWeight δ (φ + θ₀) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAngWeight δ θ := by
    rw [intervalIntegral.integral_comp_add_right (polarAngWeight δ) θ₀]
    simpa [zero_add, add_comm] using (polarAngWeight_periodic δ).intervalIntegral_add_eq θ₀ 0
  rw [hshift]
  set a := Real.arcsin δ
  have ha_ge : δ ≤ a := by
    have h1 : Real.sin δ ≤ δ := Real.sin_le hδ0.le
    calc δ = Real.arcsin (Real.sin δ) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])).symm
      _ ≤ Real.arcsin δ := Real.arcsin_le_arcsin h1
  have ha_pos : 0 < a := lt_of_lt_of_le hδ0 ha_ge
  have ha_le : a ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two δ
  have hpi2_lt : Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
  set g : ℝ → ℝ := fun θ => if a ≤ θ ∧ θ < Real.pi / 2 then Real.sqrt (Real.pi / 2) / Real.sqrt θ else 0
  have hle_pt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), polarAngWeight δ θ ≤ g θ := by
    intro θ ⟨hθ0, hθ2⟩
    rw [polarAngWeight_eq_on_Icc hδ0 hδ1 hθ0 hθ2]
    dsimp only [g]
    split_ifs with h
    · have hθpos : 0 < θ := lt_of_lt_of_le ha_pos h.1
      have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθpos.le h.2.le
      have hsq : Real.sqrt ((2 / Real.pi) * θ) ≤ Real.sqrt (Real.sin θ) := Real.sqrt_le_sqrt hsin_ge
      have hle1 : 1 / Real.sqrt (Real.sin θ) ≤ 1 / Real.sqrt ((2 / Real.pi) * θ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq
      have hrew : 1 / Real.sqrt ((2 / Real.pi) * θ) =
          Real.sqrt (Real.pi / 2) / Real.sqrt θ := by
        rw [Real.sqrt_mul (by positivity)]
        have hinv : 1 / Real.sqrt (2 / Real.pi) = Real.sqrt (Real.pi / 2) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_div Real.pi_pos.le]
          field_simp
        calc 1 / (Real.sqrt (2 / Real.pi) * Real.sqrt θ)
            = (1 / Real.sqrt (2 / Real.pi)) / Real.sqrt θ := by ring
          _ = Real.sqrt (Real.pi / 2) / Real.sqrt θ := by rw [hinv]
      linarith
    · exact le_rfl
  have hint_lhs : IntervalIntegrable (polarAngWeight δ) MeasureTheory.volume 0 (2 * Real.pi) := by
    refine intervalIntegrable_of_measurable_bound (C := 1 / Real.sqrt δ)
      (measurable_polarAngWeight δ) (fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (polarAngWeight_nonneg δ θ)]
    exact polarAngWeight_le hδ0 θ
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := by
    have hs_g : MeasurableSet {θ : ℝ | a ≤ θ ∧ θ < Real.pi / 2} :=
      (measurableSet_le (measurable_const : Measurable (fun _ : ℝ => a)) measurable_id).inter
      (measurableSet_lt measurable_id (measurable_const : Measurable (fun _ : ℝ => Real.pi / 2)))
    have hmeas_g : Measurable g :=
      Measurable.ite hs_g
        (measurable_const.div Real.continuous_sqrt.measurable) measurable_const
    refine intervalIntegrable_of_measurable_bound (C := Real.sqrt (Real.pi / 2) / Real.sqrt a)
      hmeas_g (fun θ => ?_)
    dsimp only [g]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos])]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr ha_pos)
        (Real.sqrt_le_sqrt h.1)
    · simp; positivity
  have hstep1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAngWeight δ θ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
    intervalIntegral.integral_mono_on (by positivity [Real.pi_pos]) hint_lhs hint_g hle_pt
  have hg_split1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      (∫ θ in (0 : ℝ)..a, g θ) + (∫ θ in a..(2 * Real.pi), g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))))
      (hint_g.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩)) Set.right_mem_uIcc))).symm
  have hg_split2 : ∫ θ in a..(2 * Real.pi), g θ =
      (∫ θ in a..(Real.pi / 2), g θ) + (∫ θ in (Real.pi / 2)..(2 * Real.pi), g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩))))
      (hint_g.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩))
        Set.right_mem_uIcc))).symm
  have hg_zero1 : ∫ θ in (0 : ℝ)..a, g θ = 0 := by
    have h1 : ∫ θ in (0 : ℝ)..a, g θ = ∫ θ in (0 : ℝ)..a, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_of_le ha_pos.le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton a)] with θ hne hmem
      have hneq : θ ≠ a := hne
      exact if_neg (fun h => hneq (le_antisymm hmem.2 h.1))
    rw [h1, intervalIntegral.integral_zero]
  have hg_zero2 : ∫ θ in (Real.pi / 2)..(2 * Real.pi), g θ = 0 := by
    have h1 : ∫ θ in (Real.pi / 2)..(2 * Real.pi), g θ =
        ∫ θ in (Real.pi / 2)..(2 * Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le hpi2_lt.le] at hθ
      exact if_neg (fun h => by linarith [h.2, hθ.1])
    rw [h1, intervalIntegral.integral_zero]
  have hg_mid : ∫ θ in a..(Real.pi / 2), g θ ≤ Real.pi := by
    have h1 : ∫ θ in a..(Real.pi / 2), g θ =
        ∫ θ in a..(Real.pi / 2), Real.sqrt (Real.pi / 2) * θ ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le ha_le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (Real.pi / 2))]
        with θ hne hmem
      have hneq : θ ≠ Real.pi / 2 := hne
      dsimp only [g]
      rw [if_pos ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hneq⟩,
          Real.rpow_neg (lt_of_lt_of_le ha_pos hmem.1.le).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul]
    have hint_rpow : ∫ θ in a..(Real.pi / 2), θ ^ (-(1 / 2 : ℝ)) =
        ((Real.pi / 2) ^ (-(1 / 2 : ℝ) + 1) - a ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) :=
      integral_rpow (Or.inl (by norm_num))
    rw [hint_rpow]
    have hpow : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
    rw [hpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have ha_sq_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hmul : Real.sqrt (Real.pi / 2) * ((Real.sqrt (Real.pi / 2) - Real.sqrt a) / (1 / 2)) ≤
        2 * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) := by
      have : Real.sqrt (Real.pi / 2) * ((Real.sqrt (Real.pi / 2) - Real.sqrt a) / (1 / 2)) =
          2 * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) -
          2 * (Real.sqrt (Real.pi / 2) * Real.sqrt a) := by ring
      rw [this]
      nlinarith [Real.sqrt_nonneg (Real.pi / 2)]
    rw [Real.mul_self_sqrt (by positivity [Real.pi_pos])] at hmul
    linarith
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAngWeight δ θ
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hstep1
    _ = ∫ θ in a..(Real.pi / 2), g θ := by rw [hg_split1, hg_split2, hg_zero1, hg_zero2]; ring
    _ ≤ Real.pi := hg_mid
    _ ≤ 4 := Real.pi_lt_four.le

/-- Canonical embedding `ℤ[i] → ℂ`. -/
def gToComplex (z : GaussianInt) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩

/-- Continuous polar-separated dispersion kernel for a pair `(z₁, z₂)`:
`polarDispKernel δ z₁ z₂ = (|z₁| * |z₂|)^(-1/2) * ∫_0^{2π} polarAngWeight δ (φ + arg z₁) * polarAngWeight δ (φ + arg z₂) dφ`.
Already expressed directly as a positive integral of rank-1 products! -/
noncomputable def polarDispKernel (δ : ℝ) (z₁ z₂ : GaussianInt) : ℝ :=
  (∫ φ in (0 : ℝ)..(2 * Real.pi),
    polarAngWeight δ (φ + Complex.arg (gToComplex z₁)) *
    polarAngWeight δ (φ + Complex.arg (gToComplex z₂))) /
  Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))

lemma polarDispKernel_eq_rank1_integral (δ : ℝ) (z₁ z₂ : GaussianInt)
    (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    polarDispKernel δ z₁ z₂ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (polarAngWeight δ (φ + Complex.arg (gToComplex z₁)) / Real.sqrt (Real.sqrt (z₁.norm : ℝ))) *
        (polarAngWeight δ (φ + Complex.arg (gToComplex z₂)) / Real.sqrt (Real.sqrt (z₂.norm : ℝ))) := by
  unfold polarDispKernel
  have hmul : ∀ φ : ℝ,
      (polarAngWeight δ (φ + Complex.arg (gToComplex z₁)) / Real.sqrt (Real.sqrt (z₁.norm : ℝ))) *
      (polarAngWeight δ (φ + Complex.arg (gToComplex z₂)) / Real.sqrt (Real.sqrt (z₂.norm : ℝ))) =
      (polarAngWeight δ (φ + Complex.arg (gToComplex z₁)) *
       polarAngWeight δ (φ + Complex.arg (gToComplex z₂))) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := fun φ => by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
    ring
  simp_rw [hmul, intervalIntegral.integral_div]

private lemma intervalIntegral_finset_sum_real {ι : Type*} (S : Finset ι)
    (F : ι → ℝ → ℝ) (a b : ℝ)
    (hint : ∀ i ∈ S, IntervalIntegrable (F i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ S, F i x) = ∑ i ∈ S, ∫ x in a..b, F i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hFi : IntervalIntegrable (F i) MeasureTheory.volume a b := hint i (Finset.mem_insert_self i s)
    have hFs : ∀ j ∈ s, IntervalIntegrable (F j) MeasureTheory.volume a b :=
      fun j hj => hint j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, F j x) MeasureTheory.volume a b := by
      have : (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, F j := by funext x; simp
      rw [this]
      exact IntervalIntegrable.sum s (fun j hj => hFs j hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hFi hsum_int, ih hFs]

/-- Uniform `L²` norm bound of the polar-separated test function
`f_φ(z) = α(z.norm) * polarAngWeight δ (φ + arg z) / (z.norm)^(1/4)` integrated over `φ ∈ [0, 2π]`:
`∫_0^{2π} (∑_{z ∈ S} f_φ(z)^2) dφ ≤ 2 * log (2 / δ) * ∑_{z ∈ S} α(z)^2 / √(z.norm)`. -/
theorem integral_polar_l2_norm_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (S : Finset GaussianInt) (α : GaussianInt → ℝ)
    (hpos : ∀ z ∈ S, 0 < z.norm) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (∑ z ∈ S, (α z * polarAngWeight δ (φ + Complex.arg (gToComplex z)) /
        Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2) ≤
      2 * Real.log (2 / δ) * ∑ z ∈ S, (α z) ^ 2 / Real.sqrt (z.norm : ℝ) := by
  have hint_z : ∀ z ∈ S,
      IntervalIntegrable
        (fun φ => (α z * polarAngWeight δ (φ + Complex.arg (gToComplex z)) /
          Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) := by
    intro z _
    have hmeas : Measurable (fun φ => (α z * polarAngWeight δ (φ + Complex.arg (gToComplex z)) /
        Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2) :=
      ((measurable_const.mul ((measurable_polarAngWeight δ).comp (measurable_id.add measurable_const))).div_const _).pow_const 2
    refine intervalIntegrable_of_measurable_bound
      (C := (|α z| * (1 / Real.sqrt δ) / Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2) hmeas (fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_div, abs_mul, abs_of_nonneg (polarAngWeight_nonneg _ _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (polarAngWeight_le hδ0 _) (abs_nonneg _))
      (Real.sqrt_nonneg _)
  rw [intervalIntegral_finset_sum_real S _ 0 (2 * Real.pi) hint_z, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hzn : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hpos z hz
  have hrew : ∀ φ : ℝ,
      (α z * polarAngWeight δ (φ + Complex.arg (gToComplex z)) / Real.sqrt (Real.sqrt (z.norm : ℝ))) ^ 2 =
      ((α z) ^ 2 / Real.sqrt (z.norm : ℝ)) * (polarAngWeight δ (φ + Complex.arg (gToComplex z))) ^ 2 := fun φ => by
    rw [div_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  rw [mul_comm (2 * Real.log (2 / δ))]
  exact mul_le_mul_of_nonneg_left (integral_polarAngWeight_sq_le hδ0 hδ2 _) (by positivity)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
