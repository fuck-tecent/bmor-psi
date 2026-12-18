import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P004

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC
theorem exists_isGalois_ringHom_complex {H : Type*} [Field H] [NumberField H] (ψ : H →+* ℂ)
    {z : ℂ} (hz : IsAlgebraic ℚ z) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra H L) (_ : IsGalois H L)
      (ι : L →+* ℂ), ι.comp (algebraMap H L) = ψ ∧ z ∈ ι.range := by
  let : Algebra H ℂ := ψ.toAlgebra
  have : IsScalarTower ℚ H ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    exact congrArg (fun f : ℚ →+* ℂ => f x)
      (RingHom.ext_rat (algebraMap ℚ ℂ) ((algebraMap H ℂ).comp (algebraMap ℚ H)))
  have hzH : IsAlgebraic H z := hz.tower_top H
  let f : Polynomial H := minpoly H z
  let L : IntermediateField H ℂ := IntermediateField.adjoin H (f.rootSet ℂ)
  have : f.IsSplittingField H L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional H L := Polynomial.IsSplittingField.finiteDimensional L f
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois H L :=
    IsGalois.of_separable_splitting_field (minpoly.irreducible hzH.isIntegral).separable
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, L.val.toRingHom, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    rfl
  · have hzroot : z ∈ f.rootSet ℂ := by
      apply Polynomial.mem_rootSet.mpr
      exact ⟨minpoly.ne_zero hzH.isIntegral, minpoly.aeval H z⟩
    exact ⟨⟨z, IntermediateField.subset_adjoin H (f.rootSet ℂ) hzroot⟩, rfl⟩
end SIC
end
end

section
noncomputable section
namespace SIC
open BinaryQF
def conductorOneForm (Δ₀ : ℤ) : BinaryQF :=
  ⟨1, -Δ₀, (Δ₀ ^ 2 - Δ₀) / 4⟩
@[simp]
lemma conductorOneForm_a (Δ : ℤ) : (conductorOneForm Δ).a = 1 := rfl
lemma disc_conductorOneForm_of_emod_four {Δ : ℤ} (h : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    (conductorOneForm Δ).disc = Δ := by
  have hdvd : (4 : ℤ) ∣ Δ ^ 2 - Δ := by
    rcases h with h4 | h4
    · obtain ⟨k, hk⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
      exact ⟨k * (Δ - 1), by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ : (4 : ℤ) ∣ Δ - 1 := ⟨Δ / 4, by omega⟩
      exact ⟨Δ * k, by rw [show Δ ^ 2 - Δ = Δ * (Δ - 1) by ring, hk]; ring⟩
  obtain ⟨k, hk⟩ := hdvd
  simp only [conductorOneForm, BinaryQF.disc, discrim]
  rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith [hk]
lemma disc_conductorOneForm {Δ₀ : ℤ} (h : IsFundamentalDiscriminant Δ₀) :
    (conductorOneForm Δ₀).disc = Δ₀ :=
  disc_conductorOneForm_of_emod_four h.emod_four
lemma isConductor_conductorOneForm {Δ₀ : ℤ} (h : IsFundamentalDiscriminant Δ₀) (hpos : 0 < Δ₀) :
    (conductorOneForm Δ₀).IsConductor Δ₀ 1 :=
  ⟨h, hpos, Nat.one_pos, by rw [disc_conductorOneForm h]; ring⟩
lemma isAdmissible_conductorOneForm {Δ₀ : ℤ} (h : IsFundamentalDiscriminant Δ₀) (hpos : 0 < Δ₀)
    (hnsq : ¬ IsSquare Δ₀) : (conductorOneForm Δ₀).IsAdmissible :=
  isAdmissible_of_disc (by simp [conductorOneForm, BinaryQF.IsPrimitive])
    (by rwa [disc_conductorOneForm h]) (by rwa [disc_conductorOneForm h])
lemma rootPlus_conductorOneForm_of_emod_four {Δ : ℤ} (h : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    (conductorOneForm Δ).rootPlus = ((Δ : ℝ) + Real.sqrt Δ) / 2 := by
  rw [BinaryQF.rootPlus, disc_conductorOneForm_of_emod_four h]
  simp only [conductorOneForm]
  push_cast
  ring
lemma rootPlus_conductorOneForm {Δ₀ : ℤ} (h : IsFundamentalDiscriminant Δ₀) :
    (conductorOneForm Δ₀).rootPlus = ((Δ₀ : ℝ) + Real.sqrt Δ₀) / 2 :=
  rootPlus_conductorOneForm_of_emod_four h.emod_four
end SIC
end
end

section
noncomputable section
namespace SIC
namespace RealQuadraticFieldData
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (F : RealQuadraticFieldData K)
private noncomputable def gen : NumberField.RingOfIntegers K :=
  quadraticIntegralGenerator F.finrank_eq_two
private noncomputable def genTrace : ℤ :=
  Algebra.trace ℤ (NumberField.RingOfIntegers K) F.gen
private noncomputable def genSign : ℤ :=
  if realEmbeddingAt K F.otherPlace (F.gen : K) < realEmbeddingAt K F.place (F.gen : K)
    then 1 else -1
private theorem realEmbeddingAt_otherPlace_gen_ne :
    realEmbeddingAt K F.otherPlace (F.gen : K) ≠ realEmbeddingAt K F.place (F.gen : K) := by
  intro hgen
  have h_integer : ∀ x : NumberField.RingOfIntegers K,
      realEmbeddingAt K F.otherPlace (x : K) = realEmbeddingAt K F.place (x : K) := by
    intro x
    obtain ⟨a, b, hx⟩ :=
      exists_int_add_mul_quadraticIntegralGenerator F.finrank_eq_two x
    change (x : K) = (a : K) + (b : K) * (F.gen : K) at hx
    rw [hx]
    simp only [map_add, map_mul, map_intCast, hgen]
  have h_embedding : realEmbeddingAt K F.otherPlace = realEmbeddingAt K F.place := by
    apply RingHom.ext
    intro y
    obtain ⟨x, z, hz, hxyz⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) y
    rw [← hxyz, map_div₀, map_div₀, h_integer x, h_integer z]
  exact F.otherPlace_ne_place (realEmbeddingAt_injective h_embedding)
private theorem genSign_mul_self : F.genSign * F.genSign = 1 := by
  unfold genSign; split <;> norm_num
private theorem discr_cast_eq :
    ((NumberField.discr K : ℤ) : ℝ) =
      ((Algebra.trace ℚ K (F.gen : K) : ℚ) : ℝ) ^ 2 -
        4 * ((Algebra.norm ℚ (F.gen : K) : ℚ) : ℝ) := by
  have h := congrArg (fun z : ℤ ↦ (z : ℚ))
    (quadratic_discr_eq_trace_sq_sub_four_norm F.finrank_eq_two)
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at h
  rw [Algebra.coe_trace_int, Algebra.coe_norm_int] at h
  exact_mod_cast h
private theorem realEmbeddingAt_place_gen :
    realEmbeddingAt K F.place (F.gen : K) =
      ((F.genTrace : ℝ) + (F.genSign : ℝ) * Real.sqrt (NumberField.discr K)) / 2 := by
  have hne := F.realEmbeddingAt_otherPlace_gen_ne
  have hsum := F.add_realEmbeddingAt_otherPlace_eq_trace (F.gen : K)
  have hsq := F.sub_sq_realEmbeddingAt_otherPlace_eq (F.gen : K)
  rw [← F.discr_cast_eq] at hsq
  have htrace : (F.genTrace : ℝ) =
      ((Algebra.trace ℚ K (F.gen : K) : ℚ) : ℝ) := by
    exact_mod_cast Algebra.coe_trace_int F.gen
  have hsqrt : Real.sqrt (NumberField.discr K) =
      |realEmbeddingAt K F.place (F.gen : K) -
        realEmbeddingAt K F.otherPlace (F.gen : K)| := by
    rw [← hsq]
    exact Real.sqrt_sq_eq_abs _
  unfold genSign
  split
  · rename_i hlt
    simp only [Int.cast_one, one_mul]
    rw [hsqrt, abs_of_pos (sub_pos.mpr hlt)]
    linarith
  · rename_i hnot
    simp only [Int.cast_neg, Int.cast_one, neg_mul]
    have hlt : realEmbeddingAt K F.place (F.gen : K) <
        realEmbeddingAt K F.otherPlace (F.gen : K) :=
      lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
    rw [hsqrt, abs_of_neg (sub_neg.mpr hlt)]
    linarith
private theorem two_dvd_discr_sub_genSign_mul_genTrace :
    (2 : ℤ) ∣ NumberField.discr K - F.genSign * F.genTrace := by
  rw [quadratic_discr_eq_trace_sq_sub_four_norm F.finrank_eq_two]
  change 2 ∣ F.genTrace ^ 2 -
    4 * Algebra.norm ℤ F.gen - F.genSign * F.genTrace
  unfold genSign
  split
  · obtain ⟨k, hk⟩ := (Int.even_mul_pred_self F.genTrace).two_dvd
    exact ⟨k - 2 * Algebra.norm ℤ F.gen, by linear_combination hk⟩
  · obtain ⟨k, hk⟩ := (Int.even_mul_succ_self F.genTrace).two_dvd
    exact ⟨k - 2 * Algebra.norm ℤ F.gen, by linear_combination hk⟩
private theorem cast_ediv_two_of_two_dvd {a : ℤ} (h : (2 : ℤ) ∣ a) :
    ((a / 2 : ℤ) : ℝ) = (a : ℝ) / 2 := by
  obtain ⟨k, rfl⟩ := h
  norm_num
def conductorOneElement : K :=
  (F.genSign : K) * (F.gen : K) +
    (((NumberField.discr K - F.genSign * F.genTrace) / 2 : ℤ) : K)
theorem realEmbeddingAt_place_conductorOneElement :
    realEmbeddingAt K F.place F.conductorOneElement =
      (conductorOneForm (NumberField.discr K)).rootPlus := by
  rw [rootPlus_conductorOneForm F.discr_fundamental]
  unfold conductorOneElement
  simp only [map_add, map_mul, map_intCast]
  rw [F.realEmbeddingAt_place_gen]
  have hshift := cast_ediv_two_of_two_dvd
    F.two_dvd_discr_sub_genSign_mul_genTrace
  push_cast at hshift
  rw [hshift]
  have hsign : (F.genSign : ℝ) * (F.genSign : ℝ) = 1 := by
    exact_mod_cast F.genSign_mul_self
  calc
    _ = (((NumberField.discr K : ℤ) : ℝ) +
        ((F.genSign : ℝ) * (F.genSign : ℝ)) *
          Real.sqrt (NumberField.discr K)) / 2 := by ring
    _ = _ := by rw [hsign, one_mul]
theorem exists_map_realEmbeddingAt_ne_of_switchesSqrt {g : ComplexGaloisAutomorphism}
    (hg : SwitchesSqrt g (NumberField.discr K)) :
    ∃ x : K, g ((realEmbeddingAt K F.place x : ℝ) : ℂ) ≠
      ((realEmbeddingAt K F.place x : ℝ) : ℂ) := by
  refine ⟨F.conductorOneElement, ?_⟩
  rw [F.realEmbeddingAt_place_conductorOneElement,
    rootPlus_conductorOneForm F.discr_fundamental]
  push_cast
  change g ((Real.sqrt (NumberField.discr K) : ℝ) : ℂ) =
    -((Real.sqrt (NumberField.discr K) : ℝ) : ℂ) at hg
  rw [map_div₀, map_add, map_intCast, map_ofNat, hg]
  have hsqrt : ((Real.sqrt (NumberField.discr K) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast F.discr_pos)))
  intro heq
  apply hsqrt
  have hnum : (NumberField.discr K : ℂ) - Real.sqrt (NumberField.discr K) =
      (NumberField.discr K : ℂ) + Real.sqrt (NumberField.discr K) :=
    (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp heq
  linear_combination -hnum / 2
def rootPlusElement (Q : BinaryQF) (f : ℕ) : K :=
  (-(Q.b : K) + (f : K) * (2 * F.conductorOneElement - (NumberField.discr K : K))) /
    (2 * (Q.a : K))
lemma sqrt_conductor_mul (F : RealQuadraticFieldData K) (f : ℕ) :
    Real.sqrt (((f : ℤ) ^ 2 * NumberField.discr K : ℤ) : ℝ) =
      (f : ℝ) * Real.sqrt (NumberField.discr K) := by
  push_cast
  rw [Real.sqrt_mul' _ (le_of_lt (by exact_mod_cast F.discr_pos)),
    Real.sqrt_sq (by positivity)]
theorem realEmbeddingAt_place_rootPlusElement {Q : BinaryQF} {f : ℕ}
    (hQ : Q.disc = (f : ℤ) ^ 2 * NumberField.discr K) :
    realEmbeddingAt K F.place (F.rootPlusElement Q f) = Q.rootPlus := by
  unfold rootPlusElement BinaryQF.rootPlus
  simp only [map_div₀, map_add, map_sub, map_mul, map_neg, map_natCast, map_intCast,
    map_ofNat]
  rw [F.realEmbeddingAt_place_conductorOneElement, hQ, F.sqrt_conductor_mul f,
    rootPlus_conductorOneForm F.discr_fundamental]
  ring
end RealQuadraticFieldData
end SIC
end
end
