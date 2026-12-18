import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RationalPhaseGlobal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDifferencing
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Mathlib.Analysis.Complex.Norm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCollision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DistinctProductError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedQuadraticSieve

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWeylBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem quadratic_weyl_bound (α β : ℝ) (a : ℤ) (r N : ℕ)
    (hr : 2 ≤ r) (hcop : a.natAbs.Coprime r)
    (happrox : |2 * α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ j ∈ Finset.range N, realQuadraticPhase α β j‖ ^ 2 ≤
      64 * ((N : ℝ) / r + 1) * ((N : ℝ) + r * (1 + Real.log r)) := by
  by_cases hN : N = 0
  · subst N
    have hl : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let w := fun h : ℕ => ‖∑ j ∈ Finset.range (N - h), realAdditivePhase (2 * α * h) ^ j‖
  have hs : (∑ h ∈ Finset.range N, w (h + 1)) ≤ ∑ h ∈ Finset.range (N + 1), w h := by
    rw [Finset.sum_range_succ']
    have hw0 : 0 ≤ w 0 := norm_nonneg _
    linarith
  have hd : ‖∑ j ∈ Finset.range N, realQuadraticPhase α β j‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.range N, w (h + 1) := by
    simpa only [w, Nat.cast_add, Nat.cast_one] using quadratic_differencing_bound α β N
  have hg := rational_phase_global_bound (2 * α) a r N (N + 1) (fun h => N - h)
    hr hcop happrox (fun h _ => Nat.sub_le _ _)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  let A := (N : ℝ) / r + 1
  let B := (N : ℝ) + r * (1 + Real.log r)
  have hA : 1 ≤ A := by
    have hh : 0 ≤ (N : ℝ) / r := by positivity
    dsimp [A]
    linarith
  have hB : (N : ℝ) ≤ B := by
    have hh : 0 ≤ (r : ℝ) * (1 + Real.log r) := by positivity
    dsimp [B]
    linarith
  have hB0 : 0 ≤ B := (Nat.cast_nonneg N).trans hB
  have hcoef : 4 * ((N + 1 : ℕ) : ℝ) / r + 1 ≤ 8 * A := by
    have hh : ((N : ℝ) + 1) / r ≤ 2 * ((N : ℝ) / r) := by
      calc
        _ ≤ (2 * (N : ℝ)) / r := div_le_div_of_nonneg_right (by linarith) hrR.le
        _ = _ := by ring
    dsimp [A]
    push_cast
    rw [mul_div_assoc]
    nlinarith
  have hg' : (∑ h ∈ Finset.range (N + 1), w h) ≤ 16 * A * B := by
    apply hg.trans
    have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 2 * B by positivity)
    simpa only [B] using hm.trans_eq (by ring)
  have hNB : (N : ℝ) ≤ A * B := by
    have hh := mul_le_mul_of_nonneg_right hA hB0
    nlinarith
  have hAB : 0 ≤ A * B := by positivity
  dsimp [A, B] at hg' hNB hAB ⊢
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelEigenvalueBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complex_diagonal_quadratic (d : ι → ℝ) (u : ι → ℂ) :
    star u ⬝ᵥ ((Matrix.diagonal (fun s => (d s : ℂ))) *ᵥ u) =
      ((∑ s, d s * ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro s _
  rw [show star (u s) * ((d s : ℂ) * u s) = (d s : ℂ) * (star (u s) * u s) by ring,
    Complex.star_def, Complex.conj_mul']

omit [DecidableEq ι] in
 theorem complex_self_quadratic (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ s, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro s _
  simpa only [Complex.star_def] using Complex.conj_mul' (u s)

 theorem kernel_eigenvalue_bound (h k : ι → ι → ℝ)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (hskew : ∀ i j, h i j = -h j i) (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t))
    (B μ : ℝ) (hrow : ∀ s, (∑ r, h r s ^ 2) + 2 * ∑ r, |h s r * k s r| ≤ B)
    (u : ι → ℂ) (hu : 0 < ∑ s, ‖u s‖ ^ 2)
    (heig : imaginaryKernelMatrix h *ᵥ u = (μ : ℂ) • u) : μ ^ 2 ≤ B := by
  let A := imaginaryKernelMatrix h
  let D := Matrix.diagonal (fun s => ((∑ r, k r s : ℝ) : ℂ))
  let V : Matrix ι ι ℂ := Matrix.of (fun s t => ((h s t * k s t : ℝ) : ℂ))
  have hA : A.IsHermitian := imaginaryKernelMatrix_hermitian h hskew
  have hcomm := hermitian_eigenvector_commutator hA D u μ heig
  have hsq : star u ⬝ᵥ ((A * A) *ᵥ u) =
      ((μ ^ 2 * ∑ s, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul, dotProduct_smul,
      complex_self_quadratic]
    push_cast
    simp only [smul_eq_mul, pow_two]
  have hidentity := imaginaryKernelMatrix_square h k hdiag kdiag hskew kskew htriple
  change A * A = Matrix.diagonal (fun s => ((∑ r, h r s ^ 2 : ℝ) : ℂ)) -
    Complex.I • (D * A - A * D) + (2 : ℂ) • V at hidentity
  rw [hidentity, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, hcomm, smul_zero, sub_zero, smul_mulVec, dotProduct_smul,
    complex_diagonal_quadratic] at hsq
  have hreal := congrArg Complex.re hsq
  have htwo (z : ℂ) : ((2 : ℂ) • z).re = 2 * z.re := by simp [smul_eq_mul, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, htwo] at hreal
  have hsym : ∀ s t, h s t * k s t = h t s * k t s := by
    intro s t
    rw [hskew s t, kskew s t]
    ring
  have hv := real_symmetric_quadratic_upper (fun s t => h s t * k s t) hsym u
  have hvr : (star u ⬝ᵥ (V *ᵥ u)).re ≤
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |h s t * k s t| :=
    (Complex.re_le_norm _).trans hv
  have hsum : (∑ s, (∑ r, h r s ^ 2) * ‖u s‖ ^ 2) +
      2 * (∑ s, ‖u s‖ ^ 2 * ∑ r, |h s r * k s r|) ≤
        B * ∑ s, ‖u s‖ ^ 2 := by
    calc
      _ = ∑ s, ‖u s‖ ^ 2 * ((∑ r, h r s ^ 2) + 2 * ∑ r, |h s r * k s r|) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro s _
          ring
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ ≤ ∑ s, ‖u s‖ ^ 2 * B := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hrow s) (sq_nonneg _))
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hfinal : μ ^ 2 * (∑ s, ‖u s‖ ^ 2) ≤ B * (∑ s, ‖u s‖ ^ 2) := by
    nlinarith
  exact (mul_le_mul_iff_left₀ hu).mp hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticAmplificationCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def primeSubsetCoefficient (P : Finset ℕ) (k : ℕ)
    (c : ℂ) (e : ℕ → ℂ) (s : ℕ) : ℂ :=
  if s ∈ primeSubsetProducts P k then c * ∏ p ∈ s.primeFactors, e p else 0

theorem primeSubsetCoefficient_norm_le (P : Finset ℕ) (k : ℕ) (c : ℂ) (e : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, ‖e p‖ ≤ 1) (s : ℕ) :
    ‖primeSubsetCoefficient P k c e s‖ ≤ ‖c‖ := by
  unfold primeSubsetCoefficient
  split_ifs with hs
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hs
    have hQP := (Finset.mem_powersetCard.mp hQ).1
    rw [Nat.primeFactors_prod (fun p hp => hP p (hQP hp)), norm_mul]
    have hprod : ‖∏ p ∈ Q, e p‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun p _ => norm_nonneg (e p)) (fun p hp => he p (hQP hp))
    simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg c)
  · simp

theorem primeSubsetCoefficient_energy_le (P : Finset ℕ) (k N : ℕ) (c : ℂ) (e : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, ‖e p‖ ≤ 1) :
    quadraticSieveEnergy N (primeSubsetCoefficient P k c e) ≤
      (P.card.choose k : ℝ) * ‖c‖ ^ 2 := by
  let T := primeSubsetProducts P k
  let R := oddSquarefreeRange N
  let f := fun s => ‖primeSubsetCoefficient P k c e s‖ ^ 2
  have hrestrict : (∑ s ∈ R ∩ T, f s) = ∑ s ∈ R, f s := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro s hs hst
    have hn : s ∉ T := fun ht => hst (Finset.mem_inter.mpr ⟨hs, ht⟩)
    change s ∉ primeSubsetProducts P k at hn
    simp [f, primeSubsetCoefficient, hn]
  calc
    _ = ∑ s ∈ R ∩ T, f s := hrestrict.symm
    _ ≤ ∑ s ∈ T, f s :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun s _ _ => sq_nonneg _)
    _ ≤ (T.card : ℝ) * ‖c‖ ^ 2 := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul T f (‖c‖ ^ 2) (fun s _ =>
          pow_le_pow_left₀ (norm_nonneg _) (primeSubsetCoefficient_norm_le P k c e hP he s) 2))
    _ = _ := by rw [show T.card = P.card.choose k from primeSubsetProducts_card P k hP]

theorem amplification_numeric_budget (J k : ℕ) (hJ : 0 < J) :
    (J.choose k : ℝ) * ((k.factorial : ℝ) / (J : ℝ) ^ k) ^ 2 ≤
      (k.factorial : ℝ) / (J : ℝ) ^ k := by
  have hp : (0 : ℝ) < (J : ℝ) ^ k := pow_pos (by exact_mod_cast hJ) k
  have hF : (0 : ℝ) ≤ k.factorial := by positivity
  have hchoose : (k.factorial : ℝ) * (J.choose k : ℝ) ≤ (J : ℝ) ^ k := by
    exact_mod_cast (show k.factorial * J.choose k ≤ J ^ k by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow J k)
  have hr : ((k.factorial : ℝ) * (J.choose k : ℝ)) / (J : ℝ) ^ k ≤ 1 :=
    (div_le_one hp).mpr hchoose
  calc
    _ = ((k.factorial : ℝ) / (J : ℝ) ^ k) *
      (((k.factorial : ℝ) * (J.choose k : ℝ)) / (J : ℝ) ^ k) := by ring
    _ ≤ ((k.factorial : ℝ) / (J : ℝ) ^ k) * 1 :=
      mul_le_mul_of_nonneg_left hr (div_nonneg hF hp.le)
    _ = _ := mul_one _


theorem quadratic_amplification_energy (P : Finset ℕ) (k N : ℕ) (e : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, ‖e p‖ ≤ 1) (hcard : 0 < P.card) :
    quadraticSieveEnergy N (primeSubsetCoefficient P k
      (((k.factorial : ℝ) / (P.card : ℝ) ^ k : ℝ) : ℂ) e) ≤
        (k.factorial : ℝ) / (P.card : ℝ) ^ k := by
  have hc : 0 ≤ (k.factorial : ℝ) / (P.card : ℝ) ^ k := by positivity
  have h := primeSubsetCoefficient_energy_le P k N
    (((k.factorial : ℝ) / (P.card : ℝ) ^ k : ℝ) : ℂ) e hP he
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at h
  exact h.trans (amplification_numeric_budget P.card k hcard)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticAmplificationIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem jacobi_product_right (u : ℤ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p ≠ 0) :
    jacobiSym u (∏ p ∈ Q, p) = ∏ p ∈ Q, jacobiSym u p := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    have hpn := hQ p (Finset.mem_insert_self _ _)
    have hQn : ∀ q ∈ Q, q ≠ 0 := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, jacobiSym.mul_right' u hpn
      (Finset.prod_ne_zero_iff.mpr hQn), ih hQn, Finset.prod_insert hp]

theorem subset_product_sum_subtype (P : Finset ℕ) (k : ℕ) (y : ℕ → ℂ) :
    (∑ Q ∈ (Finset.univ : Finset P).powersetCard k, ∏ p ∈ Q, y p) =
      ∑ Q ∈ P.powersetCard k, ∏ p ∈ Q, y p := by
  let f : P ↪ ℕ := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset P).map f = P := by ext p; simp [f]
  have h := congrArg (fun R : Finset ℕ => ∑ Q ∈ R.powersetCard k, ∏ p ∈ Q, y p) hmap
  simp only [Finset.powersetCard_map, Finset.sum_map] at h
  change (∑ Q ∈ (Finset.univ : Finset P).powersetCard k, ∏ p ∈ Q.map f, y p) = _ at h
  simpa [f] using h

theorem quadratic_amplification_identity (P : Finset ℕ) (k Z : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p) (hZ : ∀ p ∈ P, p ≤ Z)
    (c : ℂ) (e : ℕ → ℂ) (u : ℤ) :
    quadraticTransposeSum (Z ^ k) (primeSubsetCoefficient P k c e) u =
      c * ∑ Q ∈ P.powersetCard k, ∏ p ∈ Q, e p * (jacobiSym u p : ℂ) := by
  let f : ℕ → ℂ := fun s => primeSubsetCoefficient P k c e s * (jacobiSym u s : ℂ)
  have hsub := primeSubsetProducts_mem_range P k Z hP hodd hZ
  have hs : (∑ s ∈ primeSubsetProducts P k, f s) =
      ∑ s ∈ oddSquarefreeRange (Z ^ k), f s := by
    apply Finset.sum_subset hsub
    intro s _ hs
    simp [f, primeSubsetCoefficient, hs]
  change (∑ s ∈ oddSquarefreeRange (Z ^ k), f s) = _
  rw [← hs]
  unfold primeSubsetProducts
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro Q hQ
    have hQP := (Finset.mem_powersetCard.mp hQ).1
    have hprime : ∀ p ∈ Q, p.Prime := fun p hp => hP p (hQP hp)
    have hmem : (∏ p ∈ Q, p) ∈ primeSubsetProducts P k :=
      Finset.mem_image.mpr ⟨Q, hQ, rfl⟩
    dsimp only [f]
    simp only [primeSubsetCoefficient, hmem, ite_true]
    rw [Nat.primeFactors_prod hprime,
      jacobi_product_right u Q (fun p hp => (hprime p hp).ne_zero), Int.cast_prod,
      Finset.prod_mul_distrib, mul_assoc]
  · intro Q hQ R hR heq
    exact primeSubset_product_injective P hP
      (Finset.mem_powersetCard.mp hQ).1 (Finset.mem_powersetCard.mp hR).1 heq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticAmplificationBias.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def quadraticPrimeMean (P : Finset ℕ) (e : ℕ → ℂ) (u : ℤ) : ℂ :=
  (∑ p ∈ P, e p * (jacobiSym u p : ℂ)) / (P.card : ℂ)

noncomputable def quadraticAmplifiedCoefficients (P : Finset ℕ) (k : ℕ)
    (e : ℕ → ℂ) : ℕ → ℂ :=
  primeSubsetCoefficient P k (((k.factorial : ℝ) / (P.card : ℝ) ^ k : ℝ) : ℂ) e

theorem norm_jacobi_complex_le (u : ℤ) (p : ℕ) : ‖(jacobiSym u p : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy u p with h | h | h <;> simp [h]

theorem quadraticAmplifiedCoefficients_identity (P : Finset ℕ) (k Z : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p) (hZ : ∀ p ∈ P, p ≤ Z)
    (e : ℕ → ℂ) (u : ℤ) :
    quadraticTransposeSum (Z ^ k) (quadraticAmplifiedCoefficients P k e) u =
      (∑ f : Fin k ↪ P, ∏ i, e (f i) * (jacobiSym u (f i) : ℂ)) / (P.card : ℂ) ^ k := by
  unfold quadraticAmplifiedCoefficients
  rw [quadratic_amplification_identity P k Z hP hodd hZ]
  have h := distinct_tuple_sum k (fun p : P => e p * (jacobiSym u p : ℂ))
  rw [subset_product_sum_subtype P k (fun p : ℕ => e p * (jacobiSym u p : ℂ))] at h
  rw [h]
  push_cast
  ring

theorem quadratic_amplification_error (P : Finset ℕ) (k Z : ℕ) (hk : 1 ≤ k)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p) (hZ : ∀ p ∈ P, p ≤ Z)
    (e : ℕ → ℂ) (he : ∀ p ∈ P, ‖e p‖ ≤ 1) (hcard : 0 < P.card) (u : ℤ) :
    ‖quadraticPrimeMean P e u ^ k -
      quadraticTransposeSum (Z ^ k) (quadraticAmplifiedCoefficients P k e) u‖ ≤
        (k : ℝ) ^ 2 / P.card := by
  rw [quadraticAmplifiedCoefficients_identity P k Z hP hodd hZ]
  have hy (p : P) : ‖e p * (jacobiSym u p : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (he p p.property) (norm_jacobi_complex_le u p)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have h := normalized_distinct_product_error k hk
    (fun p : P => e p * (jacobiSym u p : ℂ)) hy (by simpa using hcard)
  rw [Finset.sum_coe_sort P (fun p : ℕ => e p * (jacobiSym u p : ℂ))] at h
  simpa only [quadraticPrimeMean, Fintype.card_coe] using h

theorem quadratic_amplification_lower (P : Finset ℕ) (k Z : ℕ) (hk : 1 ≤ k)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p) (hZ : ∀ p ∈ P, p ≤ Z)
    (e : ℕ → ℂ) (he : ∀ p ∈ P, ‖e p‖ ≤ 1) (hcard : 0 < P.card)
    (u : ℤ) (c : ℝ) (hc : 0 ≤ c) (hbias : c ≤ ‖quadraticPrimeMean P e u‖) :
    c ^ k - (k : ℝ) ^ 2 / P.card ≤
      ‖quadraticTransposeSum (Z ^ k) (quadraticAmplifiedCoefficients P k e) u‖ := by
  have herr := quadratic_amplification_error P k Z hk hP hodd hZ e he hcard u
  have hpow := pow_le_pow_left₀ hc hbias k
  have ht := norm_add_le
    (quadraticPrimeMean P e u ^ k - quadraticTransposeSum (Z ^ k) (quadraticAmplifiedCoefficients P k e) u)
    (quadraticTransposeSum (Z ^ k) (quadraticAmplifiedCoefficients P k e) u)
  rw [sub_add_cancel, norm_pow] at ht
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticKernelBias.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem jacobi_kernel_eq {u x : ℤ} {t p : ℕ} (hp : p.Prime) (hpt : ¬p ∣ t)
    (hx : u * (t : ℤ) ^ 2 = x) : jacobiSym x p = jacobiSym u p := by
  have hc : (t : ℤ).gcd p = 1 := by
    simpa using ((hp.coprime_iff_not_dvd.mpr hpt).symm : t.Coprime p)
  rw [← hx, jacobiSym.mul_left, jacobiSym.sq_one' hc, mul_one]

theorem quadratic_kernel_mean_error (P : Finset ℕ) (e : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, ‖e p‖ ≤ 1)
    (u x : ℤ) (t : ℕ) (hx : u * (t : ℤ) ^ 2 = x) :
    ‖quadraticPrimeMean P e x - quadraticPrimeMean P e u‖ ≤
      2 * ((P.filter fun p => p ∣ t).card : ℝ) / P.card := by
  unfold quadraticPrimeMean
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div]
  have hsum : ‖∑ p ∈ P, (e p * (jacobiSym x p : ℂ) - e p * (jacobiSym u p : ℂ))‖ ≤
      2 * ((P.filter fun p => p ∣ t).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, ‖e p * (jacobiSym x p : ℂ) - e p * (jacobiSym u p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P, if p ∣ t then (2 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        split_ifs with hpt
        · have hxnorm : ‖e p * (jacobiSym x p : ℂ)‖ ≤ 1 := by
            rw [norm_mul]
            exact (mul_le_mul (he p hp) (norm_jacobi_complex_le x p) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hunorm : ‖e p * (jacobiSym u p : ℂ)‖ ≤ 1 := by
            rw [norm_mul]
            exact (mul_le_mul (he p hp) (norm_jacobi_complex_le u p) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          exact (norm_sub_le _ _).trans (by linarith)
        · rw [jacobi_kernel_eq (hP p hp) hpt hx, sub_self, norm_zero]
      _ = _ := by rw [← Finset.sum_filter]; simp; ring
  have hden : ‖(P.card : ℂ)‖ = (P.card : ℝ) := by simp
  rw [hden]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

theorem prime_divisors_card_log_le (P : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (hP : ∀ p ∈ P, p.Prime) (L : ℝ) (hL : ∀ p ∈ P, L ≤ Real.log (p : ℝ)) :
    ((P.filter fun p => p ∣ t).card : ℝ) * L ≤ Real.log (t : ℝ) := by
  calc
    _ = ∑ _p ∈ P.filter (fun p => p ∣ t), L := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p ∣ t), Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hL p (Finset.mem_filter.mp hp).1
    _ ≤ _ := sum_log_prime_divisors_le _ ht
      (fun p hp => hP p (Finset.mem_filter.mp hp).1)
      (fun _ hp => (Finset.mem_filter.mp hp).2)

theorem quadratic_kernel_bias_lower (P : Finset ℕ) (e : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, ‖e p‖ ≤ 1)
    (u x : ℤ) (t : ℕ) (hx : u * (t : ℤ) ^ 2 = x)
    (c E : ℝ) (hbias : c + E ≤ ‖quadraticPrimeMean P e x‖)
    (hloss : 2 * ((P.filter fun p => p ∣ t).card : ℝ) / P.card ≤ E) :
    c ≤ ‖quadraticPrimeMean P e u‖ := by
  have herr := (quadratic_kernel_mean_error P e hP he u x t hx).trans hloss
  have ht := norm_add_le (quadraticPrimeMean P e x - quadraticPrimeMean P e u)
    (quadraticPrimeMean P e u)
  rw [sub_add_cancel] at ht
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSplitMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem jacobi_ne_zero_of_prime_not_dvd (d : ℤ) {p : ℕ} (hp : p.Prime)
    (hpd : ¬p ∣ d.natAbs) : jacobiSym d p ≠ 0 := by
  apply jacobiSym.ne_zero
  rw [Int.gcd_eq_natAbs]
  exact (hp.coprime_iff_not_dvd.mpr hpd).symm


theorem quadratic_split_mass_bound (P : Finset ℕ) (d : ℤ) (D Q : ℕ)
    (hdD : d.natAbs ∣ D) (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (L B T E : ℝ)
    (htotal : L ≤ ∑ p ∈ P, w p)
    (hsigned : -B ≤ ∑ p ∈ P, w p * (jacobiSym d p : ℝ))
    (htail : (∑ p ∈ P.filter (fun p => Q < p), w p) ≤ T)
    (hdiv : (∑ p ∈ P.filter (fun p => p ∣ D), w p) ≤ E) :
    (L - B) / 2 - T - E ≤
      ∑ p ∈ P.filter (fun p => p ≤ Q ∧ ¬p ∣ D ∧ jacobiSym d p = 1), w p := by
  have hp (p : ℕ) (hp : p ∈ P) :
      w p * (1 + (jacobiSym d p : ℝ)) ≤
        2 * (if p ≤ Q ∧ ¬p ∣ D ∧ jacobiSym d p = 1 then w p else 0) +
        2 * (if Q < p then w p else 0) + 2 * (if p ∣ D then w p else 0) := by
    have hn := hw p hp
    rcases jacobiSym.trichotomy d p with hz | ho | hm
    · have hpd : p ∣ D := by
        by_contra hnD
        have hnd : ¬p ∣ d.natAbs := fun h => hnD (dvd_trans h hdD)
        exact jacobi_ne_zero_of_prime_not_dvd d (hP p hp) hnd hz
      simp only [hz, Int.cast_zero, add_zero, mul_one, hpd, ite_true]
      split_ifs <;> linarith
    · by_cases hq : p ≤ Q <;> by_cases hd : p ∣ D <;>
        simp [ho, hq, hd, show Q < p ↔ ¬p ≤ Q by omega] <;> linarith
    · simp only [hm, Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero]
      positivity
  have hh := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hh
  have hid : (∑ p ∈ P, w p * (1 + (jacobiSym d p : ℝ))) =
      (∑ p ∈ P, w p) + ∑ p ∈ P, w p * (jacobiSym d p : ℝ) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
  rw [hid] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticKernelCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem quadratic_biased_kernel_count (sieve : PublishedQuadraticLargeSieve)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (k Z M : ℕ) (e : ℕ → ℂ)
      (U : Finset ℤ) (c : ℝ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, ‖e p‖ ≤ 1) → 0 < P.card → 1 ≤ k → 1 ≤ Z → 1 ≤ M →
      0 ≤ c → 0 < c ^ k - (k : ℝ) ^ 2 / P.card →
      U ⊆ signedSquarefreeRange M →
      (∀ u ∈ U, c ≤ ‖quadraticPrimeMean P e u‖) →
      (U.card : ℝ) ≤ C * ((M : ℝ) * Z ^ k) ^ ε * ((M : ℝ) + Z ^ k) *
        ((k.factorial : ℝ) / (P.card : ℝ) ^ k) /
          (c ^ k - (k : ℝ) ^ 2 / P.card) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := quadratic_kernel_count sieve ε hε
  refine ⟨C, hC, ?_⟩
  intro P k Z M e U c hP hodd hZ he hcard hk hZ1 hM hc hpos hU hbias
  have htest (u : ℤ) (hu : u ∈ U) :=
    quadratic_amplification_lower P k Z hk hP hodd hZ e he hcard u c hc (hbias u hu)
  have hb := hbound M (Z ^ k) (quadraticAmplifiedCoefficients P k e) U
    (c ^ k - (k : ℝ) ^ 2 / P.card) hM (Nat.one_le_pow _ _ hZ1) hpos hU htest
  have henergy := quadratic_amplification_energy P k (Z ^ k) e hP he hcard
  change quadraticSieveEnergy (Z ^ k) (quadraticAmplifiedCoefficients P k e) ≤ _ at henergy
  apply hb.trans
  have hfactor : 0 ≤ C * ((M : ℝ) * (Z ^ k : ℕ)) ^ ε * ((M : ℝ) + (Z ^ k : ℕ)) := by
    positivity
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left henergy hfactor)
    (sq_nonneg (c ^ k - (k : ℝ) ^ 2 / P.card))
  simpa only [Nat.cast_pow] using h


theorem affine_kernel_image_subset (S : Finset ℤ) (X m : ℕ) (h : ℤ)
    (kernel : ℤ → ℤ) (root : ℤ → ℕ)
    (hX : ∀ x ∈ S, |x| ≤ X)
    (hkernel : ∀ x ∈ S, kernel x ≠ 0 ∧ 0 < root x ∧ Squarefree (kernel x).natAbs ∧
      kernel x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h) :
    S.image kernel ⊆ signedSquarefreeRange (m * X + h.natAbs) := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hu, ht, hsf, heq⟩ := hkernel x hx
  exact affine_kernel_mem_range hu ht hsf heq (hX x hx)

end Ostmann

end OAI

end
