import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicThetaLocalAdditiveGauss :
    (∀ (p : OAI.CubicFirstMoment.Eisenstein) (hp : OAI.CubicFirstMoment.primaryPrime p) (h : OAI.CubicFirstMoment.Eisenstein),
      IsCoprime p h →
      let G := fun k : ℕ => tsum (fun y : OAI.CubicFirstMoment.Residues p =>
        (OAI.CubicFirstMoment.cubicResidueChar p hp y)^k *
          OAI.CubicFirstMoment.residueAddChar p hp.2.ne_zero (Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus p) h * y))
      G 1 = star (OAI.CubicFirstMoment.cubicSymbol p h) * (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ) * OAI.CubicFirstMoment.gauss p ∧
        G 2 = star (G 1) ∧ ‖G 1‖ = Real.sqrt (OAI.CubicFirstMoment.norm p) ∧ G 1 * G 2 = (OAI.CubicFirstMoment.norm p : ℂ)) := by
  intro p hp h hcop G
  letI : Finite (OAI.CubicFirstMoment.Residues p) := OAI.CubicFirstMoment.finite_residues hp.2.ne_zero
  letI : Fintype (OAI.CubicFirstMoment.Residues p) := Fintype.ofFinite _
  let χ := OAI.CubicFirstMoment.cubicResidueChar p hp
  let ψ := (OAI.CubicFirstMoment.residueAddChar p hp.2.ne_zero).mulShift (Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus p) h)
  have gauss_eq (k : ℕ) (hk : k ≠ 0) : G k = gaussSum (χ ^ k) ψ := by
    simp only [G, χ, ψ, tsum_fintype, gaussSum, MulChar.pow_apply' _ hk, AddChar.mulShift_apply]
  have one : G 1 =
      star (OAI.CubicFirstMoment.cubicSymbol p h) * (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ) * OAI.CubicFirstMoment.gauss p := by
    rw [gauss_eq 1 (by decide), pow_one]
    obtain ⟨u, hu⟩ := OAI.CubicFirstMoment.residue_isUnit_of_isCoprime hcop
    dsimp only [χ, ψ]
    rw [← hu, gaussSum_mulShift_eq, ← MulChar.star_apply', hu, OAI.CubicFirstMoment.cubicResidueChar_mk,
      ← OAI.CubicFirstMoment.cubicSymbol_prime hp]
    have hn : gaussSum (OAI.CubicFirstMoment.cubicResidueChar p hp) (OAI.CubicFirstMoment.residueAddChar p hp.2.ne_zero) =
        (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ) * OAI.CubicFirstMoment.gauss p := by
      rw [OAI.CubicFirstMoment.gauss_prime hp, OAI.CubicFirstMoment.gaussAtPrime_eq_gaussSum hp]
      have hs : (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (OAI.CubicFirstMoment.norm_nonneg p)
          (Ne.symm ((OAI.CubicFirstMoment.norm_eq_zero_iff).not.mpr hp.2.ne_zero)))).ne'
      rw [mul_inv_cancel_left₀ hs]
    rw [hn]
    ring
  have two : G 2 = star (G 1) := by
    have hinv : χ ^ 2 = χ⁻¹ := by
      apply eq_inv_iff_mul_eq_one.mpr
      rw [← pow_succ]
      exact OAI.CubicFirstMoment.cubicResidueChar_cube hp
    have hminus : χ (-1) = 1 := by
      change OAI.CubicFirstMoment.cubicResidueChar p hp (-1) = 1
      have he : Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus p) (-1) = (-1 : OAI.CubicFirstMoment.Residues p) := by simp
      rw [← he, OAI.CubicFirstMoment.cubicResidueChar_mk, OAI.CubicFirstMoment.cubicSymbolAtPrime_neg_one hp]
    rw [gauss_eq 2 (by decide), gauss_eq 1 (by decide), pow_one, hinv]
    simpa only [hminus, one_mul, starRingEnd_apply] using gaussSum_inv_eq_conj χ ψ
  have norm_one : ‖G 1‖ = Real.sqrt (OAI.CubicFirstMoment.norm p) := by
    rw [one, norm_mul, norm_mul, norm_star, OAI.CubicFirstMoment.norm_cubicSymbol_of_isCoprime hp.1 hcop,
      OAI.CubicFirstMoment.gauss_prime hp, OAI.CubicFirstMoment.norm_gaussAtPrime hp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul, mul_one]
  refine ⟨one, two, norm_one, ?_⟩
  rw [two, Complex.star_def, Complex.mul_conj', norm_one, ← Complex.ofReal_pow,
    Real.sq_sqrt (OAI.CubicFirstMoment.norm_nonneg p)]
