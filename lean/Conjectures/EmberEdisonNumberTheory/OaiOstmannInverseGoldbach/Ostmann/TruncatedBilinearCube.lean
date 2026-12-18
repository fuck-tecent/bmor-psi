import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/NaturalResidueAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def unitReducedResidueEquiv (q : ℕ) [NeZero q] :
    (ZMod q)ˣ ≃ {a : ℕ // a ∈ reducedResidues q} where
  toFun u := ⟨(u : ZMod q).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  left_inv u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv a := by
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)

theorem sum_reducedResidues_eq_units (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    (∑ a ∈ reducedResidues q, f a) = ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  rw [← Finset.sum_coe_sort]
  exact ((unitReducedResidueEquiv q).sum_comp (fun a => f a.val)).symm

theorem sum_range_eq_zmod (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range q, f a) = ∑ a : ZMod q, f a.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/FiniteSpectralProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem densityFourier_sub {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (b : ZMod p) :
    densityFourier (fun x => f x - g x) b = densityFourier f b - densityFourier g b := by
  simp only [densityFourier, additiveFourier_sub, mul_sub]

theorem densityFourier_const_mul {p : ℕ} [NeZero p]
    (c : ℂ) (f : ZMod p → ℂ) (b : ZMod p) :
    densityFourier (fun x => c * f x) b = c * densityFourier f b := by
  simp only [densityFourier, additiveFourier_const_mul]
  ring

theorem densityFourierInverse_fourier {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (x : ZMod p) :
    densityFourierInverse (densityFourier f) x = f x := by
  change densityFourier (densityFourier f) (-x) = f x
  rw [densityFourier_twice, neg_neg]

noncomputable def finiteSpectralProjection {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) : ZMod p → ℂ :=
  densityFourierInverse (fun b => if b ∈ E then densityFourier f b else 0)

theorem finiteSpectralProjection_fourier {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) (b : ZMod p) :
    densityFourier (finiteSpectralProjection E f) b =
      if b ∈ E then densityFourier f b else 0 := densityFourier_inverse _ _

theorem finiteSpectralProjection_energy {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) :
    (∑ x, ‖finiteSpectralProjection E f x‖ ^ 2) =
      ∑ b ∈ E, ‖densityFourier f b‖ ^ 2 := by
  rw [finiteSpectralProjection, densityFourierInverse_energy]
  simp only [apply_ite, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_mem, Finset.univ_inter]

theorem finiteSpectralProjection_energy_le {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) :
    (∑ x, ‖finiteSpectralProjection E f x‖ ^ 2) ≤ ∑ x, ‖f x‖ ^ 2 := by
  rw [finiteSpectralProjection_energy, ← densityFourier_energy f]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

theorem finiteSpectralProjection_residual_energy {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) :
    (∑ x, ‖f x - finiteSpectralProjection E f x‖ ^ 2) =
      ∑ b ∈ Finset.univ \ E, ‖densityFourier f b‖ ^ 2 := by
  rw [← densityFourier_energy (fun x => f x - finiteSpectralProjection E f x)]
  simp_rw [densityFourier_sub, finiteSpectralProjection_fourier]
  have hE : Finset.univ \ E = Finset.univ.filter (fun b => b ∉ E) := by
    ext b
    simp
  rw [hE, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b ∈ E <;> simp [hb]


theorem finiteSpectralProjection_half_energy {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) :
    (∑ x, ‖finiteSpectralProjection E f x - (1 / 2 : ℂ) * f x‖ ^ 2) =
      (1 / 4 : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  rw [← densityFourier_energy (fun x => finiteSpectralProjection E f x - (1 / 2 : ℂ) * f x),
    ← densityFourier_energy f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [densityFourier_sub, finiteSpectralProjection_fourier, densityFourier_const_mul]
  by_cases hb : b ∈ E
  · rw [ite_eq_left hb]
    have he : densityFourier f b - (1 / 2 : ℂ) * densityFourier f b =
        (1 / 2 : ℂ) * densityFourier f b := by ring
    rw [he, norm_mul, mul_pow]
    norm_num
  · rw [ite_eq_right hb, zero_sub, norm_neg, norm_mul, mul_pow]
    norm_num

theorem finiteSpectralProjection_idempotent {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) :
    finiteSpectralProjection E (finiteSpectralProjection E f) = finiteSpectralProjection E f := by
  unfold finiteSpectralProjection
  congr 1
  funext b
  rw [densityFourier_inverse]
  by_cases hb : b ∈ E <;> simp [hb]

theorem finiteSpectralProjection_constant {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (c : ℂ) (x : ZMod p) :
    finiteSpectralProjection E (fun _ => c) x = 0 := by
  have he : (fun b : ZMod p => if b ∈ E then densityFourier (fun _ => c) b else 0) =
      fun _ => 0 := by
    funext b
    simp only [densityFourier, additiveFourier_const]
    by_cases hb : b = 0
    · subst b
      simp only [ite_eq_right hE]
    · simp only [ite_eq_right hb, mul_zero, ite_self]
  rw [finiteSpectralProjection, he]
  simp only [densityFourierInverse, densityFourier, additiveFourier_apply, zero_mul,
    Finset.sum_const_zero, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/CenteredSupportProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def finiteSupportMean {α : Type*} (S : Finset α) (f : α → ℂ) : ℂ :=
  (S.card : ℂ)⁻¹ * ∑ x ∈ S, f x

noncomputable def centeredSupportProjection {α : Type*}
    (S : Finset α) (f : α → ℂ) (x : α) : ℂ :=
  if x ∈ S then f x - finiteSupportMean S f else 0

theorem finiteSupportMean_spec {α : Type*} (S : Finset α) (f : α → ℂ) :
    (S.card : ℂ) * finiteSupportMean S f = ∑ x ∈ S, f x := by
  by_cases hs : S.card = 0
  · have he : S = ∅ := Finset.card_eq_zero.mp hs
    simp [he, finiteSupportMean]
  · unfold finiteSupportMean
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hs), one_mul]

theorem centered_support_energy {α : Type*} (S : Finset α) (f : α → ℂ) (c : ℂ)
    (hc : ∑ x ∈ S, f x = (S.card : ℂ) * c) :
    (∑ x ∈ S, ‖f x - c‖ ^ 2) = (∑ x ∈ S, ‖f x‖ ^ 2) - S.card * ‖c‖ ^ 2 := by
  have hr := congrArg Complex.re hc
  have hi := congrArg Complex.im hc
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hr hi
  have he (x : α) : ‖f x - c‖ ^ 2 = ‖f x‖ ^ 2 -
      2 * (f x).re * c.re - 2 * (f x).im * c.im + ‖c‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hr, hi, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem centeredSupportProjection_energy {α : Type*} [Fintype α]
    (S : Finset α) (f : α → ℂ) :
    (∑ x, ‖centeredSupportProjection S f x‖ ^ 2) =
      (∑ x ∈ S, ‖f x‖ ^ 2) - S.card * ‖finiteSupportMean S f‖ ^ 2 := by
  calc
    _ = ∑ x ∈ S, ‖f x - finiteSupportMean S f‖ ^ 2 := by
      simp only [centeredSupportProjection, apply_ite, norm_zero, ite_pow,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_mem, Finset.univ_inter]
    _ = _ := centered_support_energy S f _ (finiteSupportMean_spec S f).symm

theorem centeredSupportProjection_energy_le {α : Type*} [Fintype α]
    (S : Finset α) (f : α → ℂ) :
    (∑ x, ‖centeredSupportProjection S f x‖ ^ 2) ≤ ∑ x, ‖f x‖ ^ 2 := by
  rw [centeredSupportProjection_energy]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans
    (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))

theorem centeredSupportProjection_eq_of_eqOn {α : Type*}
    (S : Finset α) (f g : α → ℂ) (h : ∀ x ∈ S, f x = g x) :
    centeredSupportProjection S f = centeredSupportProjection S g := by
  have hm : finiteSupportMean S f = finiteSupportMean S g := by
    unfold finiteSupportMean
    rw [Finset.sum_congr rfl h]
  funext x
  by_cases hx : x ∈ S
  · simp only [centeredSupportProjection, ite_eq_left hx, h x hx, hm]
  · simp only [centeredSupportProjection, ite_eq_right hx]

theorem centeredSupportProjection_disjoint {α : Type*}
    (S T : Finset α) (h : Disjoint S T) (f : α → ℂ) (x : α) (hx : x ∈ S) :
    centeredSupportProjection T f x = 0 := by
  exact ite_eq_right (fun ht => Finset.disjoint_left.mp h hx ht)


theorem centeredSupportProjection_spectral_energy {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (hST : Disjoint S T) (f : ZMod p → ℂ) :
    (∑ x, ‖centeredSupportProjection S
      (finiteSpectralProjection E (centeredSupportProjection T f)) x‖ ^ 2) ≤
      (1 / 4 : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  let g := centeredSupportProjection T f
  have he : centeredSupportProjection S (finiteSpectralProjection E g) =
      centeredSupportProjection S (fun x => finiteSpectralProjection E g x - (1 / 2 : ℂ) * g x) := by
    apply centeredSupportProjection_eq_of_eqOn
    intro x hx
    rw [show g x = 0 from centeredSupportProjection_disjoint S T hST f x hx]
    simp
  rw [he]
  calc
    _ ≤ ∑ x, ‖finiteSpectralProjection E g x - (1 / 2 : ℂ) * g x‖ ^ 2 :=
      centeredSupportProjection_energy_le S _
    _ = (1 / 4 : ℝ) * ∑ x, ‖g x‖ ^ 2 := finiteSpectralProjection_half_energy E g
    _ ≤ _ := mul_le_mul_of_nonneg_left (centeredSupportProjection_energy_le T f) (by norm_num)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/SpectralProjectionPairing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem densityFourier_conj_reflect {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (b : ZMod p) :
    densityFourier (fun x => conj (f x)) b = conj (densityFourier f (-b)) := by
  simp only [densityFourier, additiveFourier_conj, map_mul, Complex.conj_ofReal]

theorem densityFourier_inner {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) :
    (∑ x, conj (f x) * g x) = ∑ b, conj (densityFourier f b) * densityFourier g b := by
  have he := densityFourier_pairing (fun x => conj (f x)) (densityFourier g)
  simpa only [densityFourierInverse_fourier, densityFourier_conj_reflect, neg_neg] using he

theorem finiteSpectralProjection_pairing {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f g : ZMod p → ℂ) :
    (∑ x, conj (f x) * finiteSpectralProjection E g x) =
      ∑ b ∈ E, conj (densityFourier f b) * densityFourier g b := by
  rw [densityFourier_inner]
  simp only [finiteSpectralProjection_fourier, mul_ite, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem finiteSpectralProjection_selfAdjoint {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f g : ZMod p → ℂ) :
    (∑ x, conj (f x) * finiteSpectralProjection E g x) =
      ∑ x, conj (finiteSpectralProjection E f x) * g x := by
  rw [finiteSpectralProjection_pairing, densityFourier_inner]
  simp only [finiteSpectralProjection_fourier, apply_ite, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

theorem finiteSpectralProjection_self_pairing {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (f : ZMod p → ℂ) :
    (∑ x, conj (f x) * finiteSpectralProjection E f x) =
      ((∑ x, ‖finiteSpectralProjection E f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [finiteSpectralProjection_pairing, finiteSpectralProjection_energy, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/SpectralProjectionAffine.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem densityFourier_affine {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a c : ℂ) (b : ZMod p) :
    densityFourier (fun x => a * f x + c) b =
      a * densityFourier f b + densityFourier (fun _ => c) b := by
  simp only [densityFourier, additiveFourier_apply, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_assoc]
  ring

theorem finiteSpectralProjection_affine {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (f : ZMod p → ℂ) (a c : ℂ) :
    finiteSpectralProjection E (fun x => a * f x + c) =
      fun x => a * finiteSpectralProjection E f x := by
  have he : densityFourier (finiteSpectralProjection E (fun x => a * f x + c)) =
      densityFourier (fun x => a * finiteSpectralProjection E f x) := by
    funext b
    rw [finiteSpectralProjection_fourier, densityFourier_affine,
      densityFourier_const_mul, finiteSpectralProjection_fourier]
    by_cases hb : b ∈ E
    · have hb0 : b ≠ 0 := by intro h; subst b; exact hE hb
      simp only [ite_eq_left hb, densityFourier, additiveFourier_const,
        ite_eq_right hb0, mul_zero, add_zero]
    · simp only [ite_eq_right hb, mul_zero]
  have hh := congrArg (fun g => fun x => densityFourierInverse g x) he
  simpa only [densityFourierInverse_fourier] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ResidueProjectionScalar.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def uniformResidueVector {p : ℕ} (S : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  (((if x ∈ S then 1 else 0) / (S.card : ℝ) : ℝ) : ℂ)

theorem uniformResidueVector_affine {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (x : ZMod p) :
    uniformResidueVector S x =
      ((Real.sqrt (residueVariance S) / S.card : ℝ) : ℂ) * normalizedResidueIndicator S x +
        ((1 / (p : ℝ) : ℝ) : ℂ) := by
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hv : Real.sqrt (residueVariance S) ≠ 0 :=
    (Real.sqrt_pos.mpr (residueVariance_pos S hS hSp)).ne'
  unfold uniformResidueVector normalizedResidueIndicator centeredDensity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  field_simp
  ring

theorem uniformResidueVector_compl_affine {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (x : ZMod p) :
    uniformResidueVector (Finset.univ \ S) x =
      ((-Real.sqrt (residueVariance S) / ((p : ℝ) - S.card) : ℝ) : ℂ) *
        normalizedResidueIndicator S x + ((1 / (p : ℝ) : ℝ) : ℂ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd : (p : ℝ) - S.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hSp.ne')
  have hv : Real.sqrt (residueVariance S) ≠ 0 :=
    (Real.sqrt_pos.mpr (residueVariance_pos S hS hSp)).ne'
  have hc : ((Finset.univ \ S).card : ℝ) = (p : ℝ) - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card,
      Nat.cast_sub hSp.le]
  unfold uniformResidueVector normalizedResidueIndicator centeredDensity
  rw [hc]
  have he : (if x ∈ Finset.univ \ S then (1 : ℝ) else 0) =
      1 - (if x ∈ S then 1 else 0) := by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [he]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  field_simp
  ring

theorem finiteSpectralProjection_affine_pairing {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (f : ZMod p → ℂ) (a b c d : ℂ) :
    (∑ x, conj (a * f x + c) *
      finiteSpectralProjection E (fun x => b * f x + d) x) =
      conj a * b * ((∑ x, ‖finiteSpectralProjection E f x‖ ^ 2 : ℝ) : ℂ) := by
  have he := finiteSpectralProjection_selfAdjoint E (fun x => a * f x + c)
    (finiteSpectralProjection E (fun x => b * f x + d))
  rw [finiteSpectralProjection_idempotent] at he
  rw [he, finiteSpectralProjection_affine E hE, finiteSpectralProjection_affine E hE]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul]
  have hn : conj (finiteSpectralProjection E f x) * finiteSpectralProjection E f x =
      ((‖finiteSpectralProjection E f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  calc
    _ = conj a * b * (conj (finiteSpectralProjection E f x) * finiteSpectralProjection E f x) := by ring
    _ = _ := by rw [hn]


theorem residueProjection_scalar {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E) :
    (∑ x, conj (uniformResidueVector S x) *
      finiteSpectralProjection E (uniformResidueVector (Finset.univ \ S)) x) =
      -((p : ℂ) ^ 2)⁻¹ *
        ((∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2 : ℝ) : ℂ) := by
  have hleft : uniformResidueVector S = fun x =>
      ((Real.sqrt (residueVariance S) / S.card : ℝ) : ℂ) * normalizedResidueIndicator S x +
        ((1 / (p : ℝ) : ℝ) : ℂ) := funext (uniformResidueVector_affine S hS hSp)
  have hright : uniformResidueVector (Finset.univ \ S) = fun x =>
      ((-Real.sqrt (residueVariance S) / ((p : ℝ) - S.card) : ℝ) : ℂ) *
        normalizedResidueIndicator S x + ((1 / (p : ℝ) : ℝ) : ℂ) :=
    funext (uniformResidueVector_compl_affine S hS hSp)
  rw [hleft, hright]
  rw [finiteSpectralProjection_affine_pairing E hE]
  congr 1
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hd : (p : ℝ) - S.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hSp.ne')
  have hv := Real.sq_sqrt (residueVariance_pos S hS hSp).le
  have he : (Real.sqrt (residueVariance S) / S.card) *
      (-Real.sqrt (residueVariance S) / ((p : ℝ) - S.card)) = -((p : ℝ) ^ 2)⁻¹ := by
    rw [div_mul_div_comm, mul_neg, ← pow_two, hv]
    unfold residueVariance residueDensity
    field_simp
  rw [he]
  push_cast
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/BilinearCube.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev BilinearCube (n : ℕ) := Fin n → Bool × Bool

def cubeDegree {n : ℕ} (t : BilinearCube n) (b : Bool) : ℕ :=
  ∑ i, if (if b then (t i).2 else (t i).1) then 1 else 0

theorem cubeDegree_le {n : ℕ} (t : BilinearCube n) (b : Bool) : cubeDegree t b ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (by intro i _; split_ifs <;> omega)
    _ = n := by simp

noncomputable def cubeCoefficient {n : ℕ} {E : Type*} [AddCommMonoid E]
    (A : BilinearCube n → E) (i j : ℕ) : E :=
  ∑ t ∈ Finset.univ.filter (fun t => (cubeDegree t false, cubeDegree t true) = (i, j)), A t

theorem cubeCoefficient_polynomial {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A : BilinearCube n → E) (u v : ℂ) :
    finitePolynomial₂ (cubeCoefficient A) (n + 1) u v =
      ∑ t : BilinearCube n, (u ^ cubeDegree t false * v ^ cubeDegree t true) • A t := by
  unfold finitePolynomial₂ finitePolynomial cubeCoefficient
  simp_rw [Finset.smul_sum, smul_smul]
  calc
    _ = ∑ d ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        ∑ t ∈ Finset.univ.filter (fun t => (cubeDegree t false, cubeDegree t true) = d),
          (u ^ cubeDegree t false * v ^ cubeDegree t true) • A t := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t ht
      have he := (Finset.mem_filter.mp ht).2
      have h₁ : cubeDegree t false = i := congrArg Prod.fst he
      have h₂ : cubeDegree t true = j := congrArg Prod.snd he
      rw [h₁, h₂]
    _ = _ := by
      apply Finset.sum_fiberwise_of_maps_to
      intro t _
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (cubeDegree_le t false)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (cubeDegree_le t true))⟩

theorem cube_power_product {n : ℕ} (t : BilinearCube n) (b : Bool) (u : ℂ) :
    (∏ i, if (if b then (t i).2 else (t i).1) then u else 1) = u ^ cubeDegree t b := by
  unfold cubeDegree
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem bilinear_product_expansion {n : ℕ}
    (W : Fin n → Bool × Bool → ℂ) (u v : ℂ) :
    (∏ i, (W i (false, false) + u * W i (true, false) +
      v * W i (false, true) + u * v * W i (true, true))) =
      finitePolynomial₂ (cubeCoefficient (fun t => ∏ i, W i (t i))) (n + 1) u v := by
  rw [cubeCoefficient_polynomial]
  have hl (i : Fin n) : (W i (false, false) + u * W i (true, false) +
      v * W i (false, true) + u * v * W i (true, true)) =
      ∑ b : Bool × Bool, (if b.1 then u else 1) * (if b.2 then v else 1) * W i b := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
    ring
  simp_rw [hl]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h₁ : (∏ i, if (t i).1 then u else 1) = u ^ cubeDegree t false := by
    simpa only [Bool.false_eq_true, ite_false] using cube_power_product t false u
  have h₂ : (∏ i, if (t i).2 then v else 1) = v ^ cubeDegree t true := by
    simpa only [ite_true] using cube_power_product t true v
  rw [h₁, h₂]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/BilinearCubeSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def cubeSupport {n : ℕ} (t : BilinearCube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (t i).1 = true ∨ (t i).2 = true)

theorem cubeSupport_card_le {n : ℕ} (t : BilinearCube n) :
    (cubeSupport t).card ≤ cubeDegree t false + cubeDegree t true := by
  simp only [cubeSupport, Finset.card_eq_sum_ones, Finset.sum_filter, cubeDegree,
    Bool.false_eq_true, ite_false, ite_true, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases (t i).1 <;> cases (t i).2 <;> simp

theorem cubeProduct_eq_zero_of_many_coordinates {n : ℕ}
    (W : Fin n → Bool × Bool → ℂ) (Q : Finset (Fin n))
    (hW : ∀ i ∈ Q, W i (false, false) = 0) (t : BilinearCube n)
    (hQ : cubeDegree t false + cubeDegree t true < Q.card) :
    (∏ i, W i (t i)) = 0 := by
  have hnot : ¬ Q ⊆ cubeSupport t := by
    intro hsub
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans (cubeSupport_card_le t))) hQ
  obtain ⟨i, hi, hti⟩ := Finset.not_subset.mp hnot
  have ht : t i = (false, false) := by
    rcases hh : t i with ⟨a, b⟩
    cases a <;> cases b <;> simp_all [cubeSupport]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [ht]
  exact hW i hi

theorem cubeCoefficient_eq_zero_of_many_coordinates {n : ℕ}
    (W : Fin n → Bool × Bool → ℂ) (Q : Finset (Fin n))
    (hW : ∀ i ∈ Q, W i (false, false) = 0) (j k : ℕ) (hQ : j + k < Q.card) :
    cubeCoefficient (fun t => ∏ i, W i (t i)) j k = 0 := by
  unfold cubeCoefficient
  apply Finset.sum_eq_zero
  intro t ht
  have hd := (Finset.mem_filter.mp ht).2
  have h₁ : cubeDegree t false = j := congrArg Prod.fst hd
  have h₂ : cubeDegree t true = k := congrArg Prod.snd hd
  apply cubeProduct_eq_zero_of_many_coordinates W Q hW t
  simpa only [h₁, h₂] using hQ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ElementaryPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def elementaryCoefficient {n : ℕ} (b : Fin n → ℂ) (j : ℕ) : ℂ :=
  ∑ I ∈ Finset.univ.powerset.filter (fun I : Finset (Fin n) => I.card = j), ∏ i ∈ I, b i

theorem elementaryCoefficient_polynomial {n : ℕ} (b : Fin n → ℂ) (u : ℂ) :
    finitePolynomial (elementaryCoefficient b) (n + 1) u = ∏ i, (1 + u * b i) := by
  unfold finitePolynomial elementaryCoefficient
  simp_rw [smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        ∑ I ∈ Finset.univ.powerset.filter (fun I : Finset (Fin n) => I.card = j),
          u ^ I.card * ∏ i ∈ I, b i := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro I hI
      rw [(Finset.mem_filter.mp hI).2]
    _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, u ^ I.card * ∏ i ∈ I, b i := by
      apply Finset.sum_fiberwise_of_maps_to
      intro I hI
      apply Finset.mem_range.mpr
      have hh := Finset.card_le_card (Finset.mem_powerset.mp hI)
      simpa only [Finset.card_univ, Fintype.card_fin] using Nat.lt_succ_of_le hh
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem elementaryCoefficient_product {n : ℕ} (b : Fin n → ℂ) (u v : ℂ) :
    finitePolynomial₂ (fun i j => elementaryCoefficient b i * elementaryCoefficient b j)
      (n + 1) u v = (∏ i, (1 + u * b i)) * ∏ i, (1 + v * b i) := by
  rw [← elementaryCoefficient_polynomial b u, ← elementaryCoefficient_polynomial b v]
  unfold finitePolynomial₂ finitePolynomial
  simp only [smul_eq_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def elementaryTruncation {n : ℕ} (b : Fin n → ℂ) (K : ℕ) : ℂ :=
  ∑ I ∈ Finset.univ.powerset.filter (fun I : Finset (Fin n) => I.card ≤ K), ∏ i ∈ I, b i

theorem elementaryTruncation_eq {n : ℕ} (b : Fin n → ℂ) (K : ℕ) :
    (∑ i ∈ Finset.range (n + 1), if i ≤ K then elementaryCoefficient b i else 0) =
      elementaryTruncation b K := by
  rw [← Finset.sum_filter]
  unfold elementaryCoefficient elementaryTruncation
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range]
    constructor
    · rintro ⟨hI, _, hK⟩
      exact ⟨hI, hK⟩
    · rintro ⟨hI, hK⟩
      have hh : I.card ≤ n := by simpa using Finset.card_le_card hI
      exact ⟨hI, Nat.lt_succ_of_le hh, hK⟩
  · intro I _
    rfl

theorem elementaryTruncation_square {n : ℕ} (b : Fin n → ℂ) (K : ℕ) :
    rectangularPolynomialSum (fun i j => elementaryCoefficient b i * elementaryCoefficient b j)
      (n + 1) K = elementaryTruncation b K ^ 2 := by
  rw [pow_two, ← elementaryTruncation_eq b K]
  unfold rectangularPolynomialSum
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ≤ K <;> by_cases hj : j ≤ K <;> simp [hi, hj]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/TruncatedBilinearCube.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem cubeCoefficient_truncation {n : ℕ} (A : BilinearCube n → ℂ) (K : ℕ) :
    rectangularPolynomialSum (cubeCoefficient A) (n + 1) K =
      ∑ v ∈ (Finset.univ : Finset (BilinearCube n)).filter
        (fun v => cubeDegree v false ≤ K ∧ cubeDegree v true ≤ K), A v := by
  let B : BilinearCube n → ℂ := fun v =>
    if cubeDegree v false ≤ K ∧ cubeDegree v true ≤ K then A v else 0
  have hc (j k : ℕ) : cubeCoefficient B j k =
      if j ≤ K ∧ k ≤ K then cubeCoefficient A j k else 0 := by
    unfold cubeCoefficient
    calc
      _ = ∑ v ∈ (Finset.univ : Finset (BilinearCube n)).filter
          (fun v => (cubeDegree v false, cubeDegree v true) = (j, k)),
          if j ≤ K ∧ k ≤ K then A v else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        have he := (Finset.mem_filter.mp hv).2
        have hj : cubeDegree v false = j := congrArg Prod.fst he
        have hk : cubeDegree v true = k := congrArg Prod.snd he
        dsimp only [B]
        simp only [hj, hk]
      _ = _ := by by_cases h : j ≤ K ∧ k ≤ K <;> simp [h]
  have hh := cubeCoefficient_polynomial B 1 1
  simp only [finitePolynomial₂, finitePolynomial, hc, one_pow, one_mul,
    smul_eq_mul] at hh
  simpa only [rectangularPolynomialSum, B, Finset.sum_filter] using hh

noncomputable def subsetPairFactor (b : ℂ) : Bool × Bool → ℂ
  | (false, false) => 1
  | (true, false) => b
  | (false, true) => b
  | (true, true) => b ^ 2

theorem subsetPair_cubeCoefficient {n : ℕ} (b : Fin n → ℂ)
    (j k : ℕ) (hj : j < n + 1) (hk : k < n + 1) :
    cubeCoefficient (fun v => ∏ i, subsetPairFactor (b i) (v i)) j k =
      elementaryCoefficient b j * elementaryCoefficient b k := by
  apply finitePolynomial₂_coefficient_unique (N := n + 1) _ _ _ j k hj hk
  intro u v
  rw [← bilinear_product_expansion, elementaryCoefficient_product, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [subsetPairFactor]
  ring

theorem elementaryTruncation_square_cube {n : ℕ} (b : Fin n → ℂ) (K : ℕ) :
    elementaryTruncation b K ^ 2 =
      ∑ v ∈ (Finset.univ : Finset (BilinearCube n)).filter
        (fun v => cubeDegree v false ≤ K ∧ cubeDegree v true ≤ K),
          ∏ i, subsetPairFactor (b i) (v i) := by
  rw [← cubeCoefficient_truncation, ← elementaryTruncation_square]
  unfold rectangularPolynomialSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : j ≤ K ∧ k ≤ K
  · simp only [h]
    exact (subsetPair_cubeCoefficient b j k (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hk)).symm
  · simp only [h, ite_false]

end Ostmann

end OAI

end
