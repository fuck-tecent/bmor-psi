import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseKernelMeans
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Mathlib.Data.Fin.Tuple.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/LocalSparseKernelContraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem local_sparse_kernel_contraction {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (hp : (100 : ℝ) ≤ p)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖ ≤ ε ^ 2) :
    let E := largeTransformSpectrum (normalizedResidueTransform S)
    let T := Finset.univ \ S
    let U := sparseKernelUnitFactor p ((E.card : ℝ) / p)
    0 < U ∧
      ((U : ℝ) : ℂ) = ((p : ℂ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase 0,
        (1 + localSparseKernel E x) ^ 2 ∧
      ∀ (z : ℂ) (f : ZMod p → ℂ),
        ‖localSparseScalar S E * z + ∑ x, conj (localSparseSide T S E x) * f x‖ ^ 2 +
          residueVectorNorm (fun x => z * localSparseSide S T E x + localSparseLower S T E f x) ^ 2 ≤
            (U * (1 - (8 / 5) / p)) ^ 2 * (‖z‖ ^ 2 + residueVectorNorm f ^ 2) := by
  intro E T U
  have hp0 : (0 : ℝ) < p := by linarith
  have hpNat : 1 < p := by
    have hh : (1 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
    exact_mod_cast hh
  obtain ⟨hz, hn, hc, _hconst, he, herr⟩ := sparse_residue_projection S hS hSp ε hε (by linarith) hL1
  have hratio : (E.card : ℝ) / p ≤ ε := (div_le_iff₀ hp0).mpr hc
  have hratio0 : 0 ≤ (E.card : ℝ) / p := by positivity
  have hU := sparseKernelUnitFactor_lower p ((E.card : ℝ) / p) ε (by linarith)
    hratio0 hratio hε (by linarith)
  refine ⟨sparseKernelUnitFactor_positive p _ ε hp hratio0 hratio hε hεsmall, ?_, ?_⟩
  · exact sparseKernelUnitFactor_mean E hz hn hpNat
  · intro z f
    let a₁ := residueKernelScalar S (localSparseKernel E)
    let a₂ := residueKernelScalar S (localSparseSquare E)
    have ha0 := residueKernelScalar_sparse_lower S E hS hSp hz (17 / 20) (by norm_num)
    have ha1 := residueKernelScalar_sparse_re_le S E hS hSp hz (17 / 20) ε (by norm_num) he
    change a₁.re ≤ -(17 / 20 * (1 - ε ^ 2)) / p at ha1
    have ha2 := squareKernel_scalar_norm_le S E hS hSp hlo hhi (17 / 20) ε hε hc
    change ‖a₂‖ ≤ _ at ha2
    norm_num at ha2
    have har : a₁ = (a₁.re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im, a₁, localSparseKernel] using residueKernelScalar_sparse_real S E hS hSp hz (17 / 20)
    have haeq : localSparseScalar S E = ((1 + 2 * a₁.re : ℝ) : ℂ) + a₂ := by
      change 1 + 2 * a₁ + a₂ = _
      rw [har]
      push_cast
      rfl
    have has := sparse_scalar_norm_bounds p ε a₁.re a₂ hp hε hεsmall ha0 (by
      convert ha1 using 1
      ring) ha2
    rw [← haeq] at has
    obtain ⟨hproj₁, hproj₂⟩ := residueProjection_side_norms S E hS hSp hz hlo hhi ε hε herr
    obtain ⟨hu₁, hu₂⟩ := balanced_uniform_norms S hS hSp hlo hhi
    have hrow := localSparseSide_norm_le T S E ε hε hc hproj₁ hu₁
    have hcol := localSparseSide_norm_le S T E ε hε hc hproj₂ hu₂
    have hST : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro x hx hxT
      exact (Finset.mem_sdiff.mp hxT).2 hx
    have hC := localSparseLower_norm_le S T E hST ε hε hεsmall hc
    have hblock := residue_block_energy (localSparseScalar S E)
      (localSparseSide T S E) (localSparseSide S T E) (localSparseLower S T E)
      ‖localSparseScalar S E‖ (9 / 10) (6 * ε / Real.sqrt (p : ℝ))
      (norm_nonneg _) (by norm_num) (by linarith [has.1]) le_rfl hrow hcol hC z f
    have hM := sparse_kernel_numeric_margin p ε ‖localSparseScalar S E‖ U hp hε hεsmall has.2 hU
    apply hblock.trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) hM 2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/FiniteTensorKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

universe u v

theorem kernel_energy_reindex {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : α → β → ℂ) (A : ℝ)
    (hM : ∀ f : β → ℂ, (∑ x, ‖∑ y, M x y * f y‖ ^ 2) ≤ A ^ 2 * ∑ y, ‖f y‖ ^ 2)
    (e : γ ≃ α) (d : δ ≃ β) (f : δ → ℂ) :
    (∑ x, ‖∑ y, M (e x) (d y) * f y‖ ^ 2) ≤ A ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  have hi (x : γ) : (∑ y, M (e x) (d y) * f y) =
      ∑ y, M (e x) y * f (d.symm y) := by
    exact Fintype.sum_equiv d _ _ (by intro y; simp)
  simp_rw [hi]
  rw [e.sum_comp (fun x => ‖∑ y, M x y * f (d.symm y)‖ ^ 2)]
  convert hM (fun y => f (d.symm y)) using 1
  rw [d.symm.sum_comp (fun y => ‖f y‖ ^ 2)]

noncomputable def finiteTensorKernel {ι : Type*} [Fintype ι]
    {α : ι → Type u} {β : ι → Type v} (M : ∀ i, α i → β i → ℂ)
    (x : ∀ i, α i) (y : ∀ i, β i) : ℂ := ∏ i, M i (x i) (y i)

theorem finiteTensorKernel_energy_le {n : ℕ}
    (α : Fin n → Type u) (β : Fin n → Type v)
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (M : ∀ i, α i → β i → ℂ) (A : Fin n → ℝ)
    (hM : ∀ i (f : β i → ℂ), (∑ x, ‖∑ y, M i x y * f y‖ ^ 2) ≤ A i ^ 2 * ∑ y, ‖f y‖ ^ 2)
    (f : (∀ i, β i) → ℂ) :
    (∑ x, ‖∑ y, finiteTensorKernel M x y * f y‖ ^ 2) ≤
      (∏ i, A i) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  induction n with
  | zero => simp [finiteTensorKernel]
  | succ n ih =>
    have ht := tensorKernel_energy_le (M 0)
      (finiteTensorKernel (fun i : Fin n => M i.succ)) (A 0) (∏ i : Fin n, A i.succ)
      (hM 0) (ih (fun i => α i.succ) (fun i => β i.succ)
        (fun i => M i.succ) (fun i => A i.succ) (fun i => hM i.succ))
    have hr := kernel_energy_reindex _ _ ht (Fin.consEquiv α).symm
      (Fin.consEquiv β).symm f
    simpa only [finiteTensorKernel, Fin.prod_univ_succ, tensorKernel,
      Fin.consEquiv_symm_apply, Fin.tail] using hr

theorem finiteTensorKernel_pairing {ι : Type*} [Fintype ι]
    {α : ι → Type u} {β : ι → Type v}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (M : ∀ i, α i → β i → ℂ) (a : ∀ i, α i → ℂ) (b : ∀ i, β i → ℂ) :
    (∑ x, conj (∏ i, a i (x i)) * ∑ y, finiteTensorKernel M x y * ∏ i, b i (y i)) =
      ∏ i, ∑ x, conj (a i x) * ∑ y, M i x y * b i y := by
  have hi (x : ∀ i, α i) :
      (∑ y, finiteTensorKernel M x y * ∏ i, b i (y i)) =
        ∏ i, ∑ y, M i (x i) y * b i y := by
    simp only [finiteTensorKernel, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y => M i (x i) y * b i y)).symm
  simp only [hi, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => conj (a i x) * ∑ y, M i x y * b i y)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/CenteredRamanujanKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem centeredPoint_pairing {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (a b : ZMod p) (ha : a ∈ S) (hb : b ∈ S) :
    (∑ x, conj (centeredSupportProjection S (residuePointVector a) x) *
      centeredSupportProjection S (residuePointVector b) x) =
        (if a = b then 1 else 0) - (S.card : ℂ)⁻¹ := by
  rw [centeredSupportProjection_pairing_range]
  simp [centeredSupportProjection, residuePointVector, finiteSupportMean, ha, hb, eq_comm]

theorem nonzero_character_difference_sum {p : ℕ} [NeZero p] (a b : ZMod p) :
    (∑ h ∈ Finset.univ.erase 0, ZMod.stdAddChar (h * (a - b))) =
      (if a = b then (p : ℂ) else 0) - 1 := by
  have he := Finset.sum_erase_add Finset.univ (fun h => ZMod.stdAddChar (h * (a - b)))
    (Finset.mem_univ (0 : ZMod p))
  rw [AddChar.sum_mulShift (a - b) (ZMod.isPrimitive_stdAddChar p)] at he
  simp only [zero_mul, AddChar.map_zero_eq_one, ZMod.card, sub_eq_zero] at he
  by_cases hab : a = b <;> simpa only [hab, ite_true, ite_false, Nat.cast_zero] using
    eq_sub_of_add_eq he

theorem centeredRamanujanKernel {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (a b : ZMod p) (ha : a ∈ S) (hb : b ∈ S) :
    (∑ h ∈ Finset.univ.erase 0, ZMod.stdAddChar (h * (a - b))) =
      ((p : ℂ) / S.card - 1) + p *
        ∑ x, conj (centeredSupportProjection S (residuePointVector a) x) *
          centeredSupportProjection S (residuePointVector b) x := by
  rw [nonzero_character_difference_sum, centeredPoint_pairing S a b ha hb]
  split_ifs <;> ring

end Ostmann

end OAI

end
