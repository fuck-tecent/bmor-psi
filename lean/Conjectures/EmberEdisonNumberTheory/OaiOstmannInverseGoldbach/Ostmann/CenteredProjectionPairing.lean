import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseKernelMeans
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Mathlib.Analysis.InnerProductSpace.PiL2

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/CenteredResidueProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem centeredSupportProjection_sub {α : Type*}
    (S : Finset α) (f g : α → ℂ) :
    centeredSupportProjection S (fun x => f x - g x) =
      fun x => centeredSupportProjection S f x - centeredSupportProjection S g x := by
  funext x
  unfold centeredSupportProjection finiteSupportMean
  rw [Finset.sum_sub_distrib, mul_sub]
  split_ifs <;> ring

theorem centeredSupportProjection_const_mul {α : Type*}
    (S : Finset α) (a : ℂ) (f : α → ℂ) :
    centeredSupportProjection S (fun x => a * f x) =
      fun x => a * centeredSupportProjection S f x := by
  funext x
  unfold centeredSupportProjection finiteSupportMean
  rw [← Finset.mul_sum]
  split_ifs <;> ring

theorem centeredSupportProjection_constant_on {α : Type*}
    (S : Finset α) (f : α → ℂ) (c : ℂ) (hf : ∀ x ∈ S, f x = c) :
    centeredSupportProjection S f = fun _ => 0 := by
  by_cases hs : S.Nonempty
  · have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    have hm : finiteSupportMean S f = c := by
      unfold finiteSupportMean
      rw [Finset.sum_congr rfl hf]
      simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    funext x
    by_cases hx : x ∈ S
    · simp only [centeredSupportProjection, ite_eq_left hx, hf x hx, hm, sub_self]
    · exact ite_eq_right hx
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    funext x
    simp only [centeredSupportProjection, Finset.notMem_empty, ite_false]

theorem centeredSupportProjection_residue_zero {p : ℕ}
    (S : Finset (ZMod p)) :
    centeredSupportProjection S (normalizedResidueIndicator S) = fun _ => 0 := by
  apply centeredSupportProjection_constant_on S _
    (((1 - (S.card : ℝ) / p) / Real.sqrt (residueVariance S) : ℝ) : ℂ)
  intro x hx
  simp only [normalizedResidueIndicator, centeredDensity, ite_eq_left hx]

theorem centeredSupportProjection_compl_residue_zero {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) :
    centeredSupportProjection (Finset.univ \ S) (normalizedResidueIndicator S) = fun _ => 0 := by
  apply centeredSupportProjection_constant_on _ _
    (((-(S.card : ℝ) / p) / Real.sqrt (residueVariance S) : ℝ) : ℂ)
  intro x hx
  have hn := (Finset.mem_sdiff.mp hx).2
  simp only [normalizedResidueIndicator, centeredDensity, ite_eq_right hn, zero_sub, neg_div]


theorem centered_residue_projection_energy_le {p : ℕ} [NeZero p]
    (S E T : Finset (ZMod p)) (ε : ℝ)
    (hT : centeredSupportProjection T (normalizedResidueIndicator S) = fun _ => 0)
    (herr : (∑ x, ‖normalizedResidueIndicator S x -
      finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2) ≤ ε ^ 2 * p) :
    (∑ x, ‖centeredSupportProjection T
      (finiteSpectralProjection E (normalizedResidueIndicator S)) x‖ ^ 2) ≤ ε ^ 2 * p := by
  have he := centeredSupportProjection_sub T
    (finiteSpectralProjection E (normalizedResidueIndicator S)) (normalizedResidueIndicator S)
  rw [hT] at he
  simp only [sub_zero] at he
  change centeredSupportProjection T
    (fun x => finiteSpectralProjection E (normalizedResidueIndicator S) x - normalizedResidueIndicator S x) =
      centeredSupportProjection T (finiteSpectralProjection E (normalizedResidueIndicator S)) at he
  rw [← he]
  apply (centeredSupportProjection_energy_le T _).trans
  simpa only [norm_sub_rev] using herr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ResidueProjectionSides.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem centered_spectral_affine_energy {p : ℕ} [NeZero p]
    (E T : Finset (ZMod p)) (hE : 0 ∉ E) (f : ZMod p → ℂ) (a c : ℂ) :
    (∑ x, ‖centeredSupportProjection T
      (finiteSpectralProjection E (fun x => a * f x + c)) x‖ ^ 2) =
      ‖a‖ ^ 2 * ∑ x, ‖centeredSupportProjection T (finiteSpectralProjection E f) x‖ ^ 2 := by
  rw [finiteSpectralProjection_affine E hE, centeredSupportProjection_const_mul]
  simp only [norm_mul, mul_pow, Finset.mul_sum]

theorem residue_uniform_coefficient_sq {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) :
    (Real.sqrt (residueVariance S) / S.card) ^ 2 ≤ 2 / (p : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hps : (p : ℝ) ≤ 3 * S.card := by
    rw [residueDensity, le_div_iff₀ hp] at hlo
    linarith
  have hv : residueVariance S = (S.card : ℝ) * (p - S.card) / (p : ℝ) ^ 2 := by
    unfold residueVariance residueDensity
    field_simp
  rw [div_pow, Real.sq_sqrt (residueVariance_pos S hS hSp).le, hv]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).mpr
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hps)]

theorem residue_compl_coefficient_sq {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (hhi : residueDensity S ≤ 2 / 3) :
    (-Real.sqrt (residueVariance S) / ((p : ℝ) - S.card)) ^ 2 ≤ 2 / (p : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hs : (0 : ℝ) < (p : ℝ) - S.card := sub_pos.mpr (by exact_mod_cast hSp)
  have hps : 3 * (S.card : ℝ) ≤ 2 * p := by
    rw [residueDensity, div_le_iff₀ hp] at hhi
    linarith
  have hv : residueVariance S = (S.card : ℝ) * (p - S.card) / (p : ℝ) ^ 2 := by
    unfold residueVariance residueDensity
    field_simp
  rw [div_pow, neg_sq, Real.sq_sqrt (residueVariance_pos S hS hSp).le, hv]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).mpr
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hps)]


theorem residueProjection_side_energy {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3)
    (ε : ℝ)
    (herr : (∑ x, ‖normalizedResidueIndicator S x -
      finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2) ≤ ε ^ 2 * p) :
    (∑ x, ‖centeredSupportProjection (Finset.univ \ S)
      (finiteSpectralProjection E (uniformResidueVector S)) x‖ ^ 2) ≤ 2 * ε ^ 2 / p ∧
    (∑ x, ‖centeredSupportProjection S
      (finiteSpectralProjection E (uniformResidueVector (Finset.univ \ S))) x‖ ^ 2) ≤ 2 * ε ^ 2 / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hbound (T : Finset (ZMod p)) (a c : ℝ)
      (hT : centeredSupportProjection T (normalizedResidueIndicator S) = fun _ => 0)
      (ha : a ^ 2 ≤ 2 / (p : ℝ) ^ 2) :
      (∑ x, ‖centeredSupportProjection T (finiteSpectralProjection E
        (fun x => (a : ℂ) * normalizedResidueIndicator S x + (c : ℂ))) x‖ ^ 2) ≤
          2 * ε ^ 2 / p := by
    rw [centered_spectral_affine_energy E T hE]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ a ^ 2 * (ε ^ 2 * p) := mul_le_mul_of_nonneg_left
        (centered_residue_projection_energy_le S E T ε hT herr) (sq_nonneg _)
      _ ≤ (2 / (p : ℝ) ^ 2) * (ε ^ 2 * p) :=
        mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg _) hp.le)
      _ = _ := by field_simp
  constructor
  · have he := funext (uniformResidueVector_affine S hS hSp)
    rw [he]
    exact hbound _ _ _ (centeredSupportProjection_compl_residue_zero S)
      (residue_uniform_coefficient_sq S hS hSp hlo)
  · have he := funext (uniformResidueVector_compl_affine S hS hSp)
    rw [he]
    exact hbound _ _ _ (centeredSupportProjection_residue_zero S)
      (residue_compl_coefficient_sq S hS hSp hhi)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ResidueVectorNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open WithLp
open scoped Classical BigOperators ComplexConjugate

noncomputable def residueVectorNorm {p : ℕ} [NeZero p] (f : ZMod p → ℂ) : ℝ :=
  ‖(toLp 2 f : EuclideanSpace ℂ (ZMod p))‖

theorem residueVectorNorm_nonneg {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    0 ≤ residueVectorNorm f := norm_nonneg _

theorem residueVectorNorm_sq {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    residueVectorNorm f ^ 2 = ∑ x, ‖f x‖ ^ 2 := EuclideanSpace.norm_sq_eq _

theorem residueVectorNorm_add_le {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) :
    residueVectorNorm (fun x => f x + g x) ≤ residueVectorNorm f + residueVectorNorm g := by
  change ‖(toLp 2 f : EuclideanSpace ℂ (ZMod p)) + toLp 2 g‖ ≤ _
  exact norm_add_le _ _

theorem residueVectorNorm_smul {p : ℕ} [NeZero p] (a : ℂ) (f : ZMod p → ℂ) :
    residueVectorNorm (fun x => a * f x) = ‖a‖ * residueVectorNorm f := by
  change ‖a • (toLp 2 f : EuclideanSpace ℂ (ZMod p))‖ = _
  exact norm_smul _ _

theorem residueVectorNorm_le_iff {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
    (B : ℝ) (hB : 0 ≤ B) :
    residueVectorNorm f ≤ B ↔ (∑ x, ‖f x‖ ^ 2) ≤ B ^ 2 := by
  rw [← residueVectorNorm_sq]
  exact (sq_le_sq₀ (residueVectorNorm_nonneg f) hB).symm

theorem residueVectorNorm_inner_le {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) :
    ‖∑ x, conj (f x) * g x‖ ≤ residueVectorNorm f * residueVectorNorm g := by
  calc
    _ ≤ ∑ x, ‖conj (f x) * g x‖ := norm_sum_le _ _
    _ = ∑ x, ‖f x‖ * ‖g x‖ := by simp only [norm_mul, Complex.norm_conj]
    _ ≤ _ := by
      simpa only [residueVectorNorm, EuclideanSpace.norm_eq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖f x‖) (fun x => ‖g x‖)

theorem residueVectorNorm_raw_le {p : ℕ} [NeZero p]
    (k f : ZMod p → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hk : ∀ a, ‖(p : ℂ) * additiveFourier k a‖ ≤ B) :
    residueVectorNorm (rawAdditiveKernelAction k f) ≤ B * residueVectorNorm f := by
  apply (residueVectorNorm_le_iff _ _ (mul_nonneg hB (residueVectorNorm_nonneg _))).mpr
  rw [mul_pow, residueVectorNorm_sq]
  exact rawAdditiveKernelAction_energy_le k f B hk

theorem residueVectorNorm_centered_le {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (f : ZMod p → ℂ) :
    residueVectorNorm (centeredSupportProjection S f) ≤ residueVectorNorm f := by
  apply (residueVectorNorm_le_iff _ _ (residueVectorNorm_nonneg _)).mpr
  rw [residueVectorNorm_sq]
  exact centeredSupportProjection_energy_le S f

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ResidueKernelNormBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem uniformResidueVector_energy {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (∑ x, ‖uniformResidueVector S x‖ ^ 2) = (S.card : ℝ)⁻¹ := by
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have he (x : ZMod p) : ‖uniformResidueVector S x‖ ^ 2 =
      if x ∈ S then ((S.card : ℝ)⁻¹) ^ 2 else 0 := by
    by_cases hx : x ∈ S <;> simp [uniformResidueVector, hx]
  simp_rw [he]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem uniformResidueVector_norm_le {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hcard : (p : ℝ) / 3 ≤ S.card) :
    residueVectorNorm (uniformResidueVector S) ≤ 2 / Real.sqrt (p : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply (residueVectorNorm_le_iff _ _ (by positivity)).mpr
  rw [uniformResidueVector_energy S hS, div_pow, Real.sq_sqrt hp.le]
  norm_num
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hs hp).mpr
  linarith

theorem residueVectorNorm_cross_projection_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (hST : Disjoint S T) (f : ZMod p → ℂ) :
    residueVectorNorm (centeredSupportProjection S
      (finiteSpectralProjection E (centeredSupportProjection T f))) ≤
      (1 / 2 : ℝ) * residueVectorNorm f := by
  apply (residueVectorNorm_le_iff _ _ (by positivity [residueVectorNorm_nonneg f])).mpr
  rw [mul_pow, residueVectorNorm_sq]
  convert centeredSupportProjection_spectral_energy S T E hST f using 1
  norm_num

theorem residueVectorNorm_cross_kernel_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (hST : Disjoint S T) (t : ℝ) (ht : 0 ≤ t)
    (f : ZMod p → ℂ) :
    residueVectorNorm (centeredSupportProjection S
      (rawAdditiveKernelAction (sparseAdditiveKernel E t) (centeredSupportProjection T f))) ≤
      (t / 2) * residueVectorNorm f := by
  have he : rawAdditiveKernelAction (sparseAdditiveKernel E t) (centeredSupportProjection T f) =
      fun x => (t : ℂ) * finiteSpectralProjection E (centeredSupportProjection T f) x := by
    funext x
    exact sparseAdditiveKernel_action E t _ x
  rw [he, centeredSupportProjection_const_mul, residueVectorNorm_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hh := mul_le_mul_of_nonneg_left (residueVectorNorm_cross_projection_le S T E hST f) ht
  convert hh using 1
  ring

theorem residueVectorNorm_square_kernel_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (t ε : ℝ) (hε : 0 ≤ ε) (hE : (E.card : ℝ) ≤ ε * p)
    (f : ZMod p → ℂ) :
    residueVectorNorm (centeredSupportProjection S
      (rawAdditiveKernelAction (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x)
        (centeredSupportProjection T f))) ≤ (t ^ 2 * ε) * residueVectorNorm f := by
  apply (residueVectorNorm_centered_le _ _).trans
  apply (residueVectorNorm_raw_le _ _ _ (mul_nonneg (sq_nonneg _) hε)
    (sparseAdditiveKernel_square_multiplier_le E t ε hE)).trans
  exact mul_le_mul_of_nonneg_left (residueVectorNorm_centered_le T f) (mul_nonneg (sq_nonneg _) hε)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/BalancedKernelBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem balanced_uniform_norms {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3) :
    residueVectorNorm (uniformResidueVector S) ≤ 2 / Real.sqrt (p : ℝ) ∧
      residueVectorNorm (uniformResidueVector (Finset.univ \ S)) ≤ 2 / Real.sqrt (p : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hScard : (p : ℝ) / 3 ≤ S.card := by
    rw [residueDensity, le_div_iff₀ hp] at hlo
    linarith
  have hTcard : ((Finset.univ \ S).card : ℝ) = (p : ℝ) - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card,
      Nat.cast_sub hSp.le]
  have hT : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card]
    omega
  refine ⟨uniformResidueVector_norm_le S hS hScard, uniformResidueVector_norm_le _ hT ?_⟩
  rw [hTcard]
  rw [residueDensity, div_le_iff₀ hp] at hhi
  linarith

theorem residue_side_norm_of_energy {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (henergy : (∑ x, ‖f x‖ ^ 2) ≤ 2 * ε ^ 2 / p) :
    residueVectorNorm f ≤ 2 * ε / Real.sqrt (p : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (residueVectorNorm_le_iff _ _ (by positivity)).mpr
  apply henergy.trans
  rw [div_pow, Real.sq_sqrt hp.le, mul_pow]
  apply (div_le_div_iff_of_pos_right hp).mpr
  nlinarith [sq_nonneg ε]

theorem residueProjection_side_norms {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : (∑ x, ‖normalizedResidueIndicator S x -
      finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2) ≤ ε ^ 2 * p) :
    residueVectorNorm (centeredSupportProjection (Finset.univ \ S)
      (finiteSpectralProjection E (uniformResidueVector S))) ≤ 2 * ε / Real.sqrt (p : ℝ) ∧
    residueVectorNorm (centeredSupportProjection S
      (finiteSpectralProjection E (uniformResidueVector (Finset.univ \ S)))) ≤
        2 * ε / Real.sqrt (p : ℝ) := by
  obtain ⟨ha, hb⟩ := residueProjection_side_energy S E hS hSp hE hlo hhi ε herr
  exact ⟨residue_side_norm_of_energy _ ε hε ha, residue_side_norm_of_energy _ ε hε hb⟩


theorem squareKernel_scalar_norm_le {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3)
    (t ε : ℝ) (hε : 0 ≤ ε) (hE : (E.card : ℝ) ≤ ε * p) :
    ‖residueKernelScalar S (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x)‖ ≤
      4 * t ^ 2 * ε / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨ha, hb⟩ := balanced_uniform_norms S hS hSp hlo hhi
  unfold residueKernelScalar
  apply (residueVectorNorm_inner_le _ _).trans
  have hraw := residueVectorNorm_raw_le
    (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x)
    (uniformResidueVector (Finset.univ \ S)) (t ^ 2 * ε) (mul_nonneg (sq_nonneg _) hε)
    (sparseAdditiveKernel_square_multiplier_le E t ε hE)
  calc
    _ ≤ (2 / Real.sqrt (p : ℝ)) * ((t ^ 2 * ε) * (2 / Real.sqrt (p : ℝ))) :=
      mul_le_mul ha (hraw.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (residueVectorNorm_nonneg _) (by positivity)
    _ = _ := by
      have hs := Real.sq_sqrt hp.le
      field_simp
      rw [hs]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/CenteredProjectionPairing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem centeredSupportProjection_pairing {α : Type*} [Fintype α]
    (S : Finset α) (f g : α → ℂ) :
    (∑ x, conj (f x) * centeredSupportProjection S g x) =
      ∑ x, conj (centeredSupportProjection S f x) * g x := by
  have hm : (∑ x ∈ S, conj (f x)) * finiteSupportMean S g =
      conj (finiteSupportMean S f) * ∑ x ∈ S, g x := by
    simp only [finiteSupportMean, map_mul, map_inv₀, map_natCast, map_sum]
    ring
  simp only [centeredSupportProjection, mul_zero, apply_ite, map_zero,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [mul_sub, map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [hm]

theorem rawAdditiveKernelAction_selfAdjoint {p : ℕ} [NeZero p]
    (k : ZMod p → ℂ) (hk : ∀ a, conj ((p : ℂ) * additiveFourier k a) =
      (p : ℂ) * additiveFourier k a) (f g : ZMod p → ℂ) :
    (∑ x, conj (f x) * rawAdditiveKernelAction k g x) =
      ∑ x, conj (rawAdditiveKernelAction k f x) * g x := by
  rw [densityFourier_inner f (rawAdditiveKernelAction k g),
    densityFourier_inner (rawAdditiveKernelAction k f) g]
  simp_rw [rawAdditiveKernelAction_fourier]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, hk]
  ring

end Ostmann

end OAI

end
