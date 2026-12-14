import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Pi

-- Seesaw.FlatColon
section

/-!
# Cancelling a scalar modulo an ideal on a flat module

Express a single ideal multiple as a finite sum, then use the equational
criterion for flatness on the resulting relation. This does not require the
ideal, or the module, to be finitely generated.
-/

namespace MerelFD.Seesaw

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Flat R M]

/-- The inverse image of `I M` under multiplication by `a` is `(I : a) M`. -/
theorem mem_colon_smul_top (I : Ideal R) (a : R) (x : M) :
    a • x ∈ I • (⊤ : Submodule R M) ↔ x ∈ (I.colon (Ideal.span {a})) • (⊤ : Submodule R M) := by
  constructor
  · intro hx
    have hs : a • x ∈ I • Submodule.span R (Set.range (id : M → M)) := by
      simpa using hx
    obtain ⟨c, hc, he⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I id _).mp hs
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.support] at he
    let u : Option c.support → R := fun i => Option.elim i a (fun j => -c j.val)
    let v : Option c.support → M := fun i => Option.elim i x Subtype.val
    have hrel : ∑ i, u i • v i = 0 := by
      simp only [Fintype.sum_option, u, v, Option.elim_none, Option.elim_some, neg_smul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
      exact he.symm
    obtain ⟨k, b, y, hv, hu⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    change v none ∈ _
    rw [hv none]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
    have hj := hu j
    simp only [Fintype.sum_option, u, Option.elim_none, Option.elim_some, neg_mul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hj
    rw [Ideal.mem_colon_span_singleton, mul_comm, hj]
    exact Submodule.sum_mem I fun i _ => I.mul_mem_right _ (hc i.val)
  · intro hx
    refine Submodule.smul_induction_on (p := fun y => a • y ∈ I • (⊤ : Submodule R M))
      hx ?_ ?_
    · intro r hr m hm
      rw [smul_comm, ← mul_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_colon_span_singleton.mp hr) hm
    · intro m n hm hn
      rw [smul_add]
      exact Submodule.add_mem _ hm hn

/-- Scalars outside a prime act injectively modulo its extension. -/
theorem mem_prime_smul_top (p : Ideal R) [hp : p.IsPrime] {a : R} (ha : a ∉ p)
    {x : M} (hx : a • x ∈ p • (⊤ : Submodule R M)) : x ∈ p • (⊤ : Submodule R M) := by
  have h : p.colon (Ideal.span {a}) = p := by
    refine le_antisymm (fun r hr => ?_) Ideal.le_colon
    exact (hp.mem_or_mem (Ideal.mem_colon_span_singleton.mp hr)).resolve_right ha
  rw [mem_colon_smul_top, h] at hx
  exact hx

end MerelFD.Seesaw

end

-- Seesaw.FibreTest
section

/-!
# Testing a linear map on its residue-field fibres

Tensoring with the residue field first reduces modulo the prime and then
inverts all nonzero elements of the quotient. We clear denominators in the
quotient and, for a flat source, cancel the resulting scalar.
-/

namespace MerelFD.Seesaw

open TensorProduct
open scoped nonZeroDivisors

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

section Fractions

variable [IsDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

private theorem exists_smul_zero (x : M) (hx : (1 : K) ⊗ₜ[R] x = 0) :
    ∃ a : R, a ≠ 0 ∧ a • x = 0 := by
  obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff R⁰ (TensorProduct.mk R K M 1)
    (m := x)).mp hx
  exact ⟨a.val, nonZeroDivisors.coe_ne_zero a, ha⟩

/-- A lift over the fraction field gives a lift of a nonzero multiple over
the original domain. This works even when the target has torsion. -/
theorem exists_smul_of_lTensor (f : M →ₗ[R] N) (y : N)
    (hy : ∃ z, f.lTensor K z = 1 ⊗ₜ[R] y) :
    ∃ a : R, a ≠ 0 ∧ ∃ x, f x = a • y := by
  obtain ⟨z, hz⟩ := hy
  have hq : (1 : K) ⊗ₜ[R] (LinearMap.range f).mkQ y = 0 := by
    rw [← LinearMap.lTensor_tmul, ← hz, ← LinearMap.lTensor_comp_apply,
      LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  obtain ⟨a, ha, h⟩ := exists_smul_zero K _ hq
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact ⟨a, ha, h⟩

/-- Right-tensor version of the same clearing of denominators. -/
theorem exists_smul_of_rTensor (f : M →ₗ[R] N) (y : N)
    (hy : ∃ z, f.rTensor K z = y ⊗ₜ[R] 1) :
    ∃ a : R, a ≠ 0 ∧ ∃ x, f x = a • y := by
  obtain ⟨z, hz⟩ := hy
  apply exists_smul_of_lTensor K f y
  exact ⟨TensorProduct.comm R M K z, by rw [LinearMap.lTensor_comm, hz, TensorProduct.comm_tmul]⟩

end Fractions

theorem exists_smul_mem_prime_of_fibre_zero (p : Ideal R) [p.IsPrime] (x : M)
    (hx : (1 : p.ResidueField) ⊗ₜ[R] x = 0) :
    ∃ a : R, a ∉ p ∧ a • x ∈ p • (⊤ : Submodule R M) := by
  have he := congrArg (AlgebraTensorModule.cancelBaseChange R (R ⧸ p) p.ResidueField
    p.ResidueField M).symm hx
  rw [AlgebraTensorModule.cancelBaseChange_symm_tmul, map_zero] at he
  obtain ⟨c, hc, h⟩ := exists_smul_zero p.ResidueField _ he
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨a, fun ha => hc (Ideal.Quotient.eq_zero_iff_mem.mpr ha), ?_⟩
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
  have hq := congrArg (quotTensorEquivQuotSMul M p) h
  rwa [quotTensorEquivQuotSMul_mk_tmul, map_zero, Submodule.Quotient.mk_eq_zero] at hq

theorem fibre_zero_of_mem_prime (p : Ideal R) [p.IsPrime] (x : M)
    (hx : x ∈ p • (⊤ : Submodule R M)) : (1 : p.ResidueField) ⊗ₜ[R] x = 0 := by
  have hq : (1 : R ⧸ p) ⊗ₜ[R] x = 0 := by
    apply (quotTensorEquivQuotSMul M p).injective
    rwa [map_zero, quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]
  apply (AlgebraTensorModule.cancelBaseChange R (R ⧸ p) p.ResidueField p.ResidueField M).symm.injective
  rw [AlgebraTensorModule.cancelBaseChange_symm_tmul, hq, tmul_zero, map_zero]

variable [Module.Flat R M]

/-- For a flat module the kernel of the fibre map is exactly the
submodule generated by the prime. -/
theorem fibre_zero_iff_mem_prime (p : Ideal R) [p.IsPrime] (x : M) :
    (1 : p.ResidueField) ⊗ₜ[R] x = 0 ↔ x ∈ p • (⊤ : Submodule R M) := by
  refine ⟨fun hx => ?_, fibre_zero_of_mem_prime p x⟩
  obtain ⟨a, ha, h⟩ := exists_smul_mem_prime_of_fibre_zero p x hx
  exact mem_prime_smul_top p ha h

/-- Injectivity on one fibre detects membership modulo that prime.
No flatness of the target is used. -/
theorem mem_prime_of_fibre_injective_at (f : M →ₗ[R] N) (p : Ideal R) [p.IsPrime]
    (hf : Function.Injective (f.lTensor p.ResidueField)) (x : M)
    (hx : f x ∈ p • (⊤ : Submodule R N)) : x ∈ p • (⊤ : Submodule R M) := by
  apply (fibre_zero_iff_mem_prime p x).mp
  apply hf
  rw [map_zero, LinearMap.lTensor_tmul]
  exact fibre_zero_of_mem_prime p _ hx

/-- The prime-ideal test obtained by applying fibre injectivity at each prime. -/
theorem mem_prime_of_fibre_injective (f : M →ₗ[R] N)
    (hf : ∀ (p : Ideal R) [p.IsPrime], Function.Injective (f.lTensor p.ResidueField)) :
    ∀ (p : Ideal R) (_ : p.IsPrime) (x : M),
      f x ∈ p • (⊤ : Submodule R N) → x ∈ p • (⊤ : Submodule R M) := by
  intro p hp x hx
  exact mem_prime_of_fibre_injective_at f p (hf p) x hx

end MerelFD.Seesaw

end

-- Seesaw.Saturation
section

/-! Descent of a prescribed value through a map with fibrewise trivial kernel.
Neither module needs to be finite over the parameter ring. -/

namespace MerelFD.Seesaw

open scoped Pointwise

variable {R M N : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N]
  (f : M →ₗ[R] N)
  (hp : ∀ (p : Ideal R) [p.IsPrime] (x : M),
    f x ∈ p • (⊤ : Submodule R N) → x ∈ p • (⊤ : Submodule R M))

include hp

/-- Testing injectivity modulo primes suffices for testing it modulo arbitrary ideals. -/
theorem reflect_ideal (I : Ideal R) (x : M) (hx : f x ∈ I • (⊤ : Submodule R N)) :
    x ∈ I • (⊤ : Submodule R M) := by
  induction I using IsNoetherian.induction generalizing x with | hgt I ih =>
  change Ideal R at I
  by_cases hi : I.IsPrime
  · exact hp I x hx
  rcases Ideal.not_isPrime_iff.mp hi with h | ⟨a, ha, b, hb, hab⟩
  · subst I
    simp
  have ha' : I < I ⊔ Ideal.span {a} := by
    refine lt_of_le_of_ne le_sup_left fun e => ha ?_
    rw [e]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a))
  have hb' : I < I.colon (Ideal.span {a}) := by
    refine lt_of_le_of_ne Ideal.le_colon fun e => hb ?_
    rw [e, Ideal.mem_colon_span_singleton, mul_comm]
    exact hab
  have h := ih _ ha' x (by rw [Submodule.sup_smul]; exact Submodule.mem_sup_left hx)
  rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hv
  refine Submodule.add_mem _ hu ((mem_colon_smul_top I a z).mpr (ih _ hb' z ?_))
  rw [← mem_colon_smul_top]
  rw [map_add, map_smul] at hx
  have hu' : f u ∈ I • (⊤ : Submodule R N) := Submodule.smul_top_le_comap_smul_top I f hu
  exact (Submodule.add_mem_iff_right _ hu').mp hx

/-- A solution with a common nonzero denominator descends uniquely. -/
theorem descend_multiple [IsDomain R] (y : N) {a : R} (ha : a ≠ 0)
    (x : M) (hx : f x = a • y) : ∃! z, f z = y := by
  have h := reflect_ideal f hp (Ideal.span {a}) x
    (by rw [hx]; exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
  rw [Submodule.ideal_span_singleton_smul] at h
  obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp h
  rw [map_smul, smul_right_inj ha] at hx
  refine ⟨z, hx, fun w hw => sub_eq_zero.mp ?_⟩
  have hw' := reflect_ideal f hp ⊥ (w - z) (by rw [map_sub, hw, hx, sub_self]; exact zero_mem _)
  simpa using hw'

end MerelFD.Seesaw

end

-- Seesaw.NormalizedSection
section

/-! Unique extension of a normalized solution over an integral affine base. -/

namespace MerelFD.Seesaw

open TensorProduct

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    [AddCommGroup N] [Module R N] [Module.Flat R N]
    (f : M →ₗ[R] N)
    (hf : ∀ (p : Ideal R) [p.IsPrime], Function.Injective (f.lTensor p.ResidueField))

include hf in
/-- A prescribed right hand side with a generic lift has a unique integral lift
provided that the homogeneous equations have only the zero solution on every fibre. -/
theorem normalized_lift (y : N)
    (hy : ∃ z, f.lTensor (⊥ : Ideal R).ResidueField z = 1 ⊗ₜ[R] y) :
    ∃! x, f x = y := by
  obtain ⟨a, ha, x, hx⟩ := exists_smul_of_lTensor (⊥ : Ideal R).ResidueField f y hy
  exact descend_multiple f (fun p _ => mem_prime_of_fibre_injective_at f p (hf p)) y ha x hx

end MerelFD.Seesaw

end

-- Seesaw.FlatCharts
section

/-!
# Finite products of flat chart modules

Finite products are linearly equivalent to direct sums. For algebras the
imported equivalence `Algebra.TensorProduct.piRight R K K A` carries a
pure tensor to the family of its component tensors.
-/

namespace MerelFD.Seesaw

/-- A finite product of flat modules is flat. -/
theorem flat_charts {ι : Type*} [Finite ι] {R : Type*} [CommRing R]
    (A : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, Module.Flat R (A i)] : Module.Flat R (∀ i, A i) := by
  let _ := Fintype.ofFinite ι
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := A)).symm

/-- Binary products of flat modules, also when the two modules are in
different universes. -/
theorem flat_pair {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N] :
    Module.Flat R (M × N) := by
  apply Module.Flat.iff_rTensor_injectiveₛ.mpr
  intro P _ _ Q x y h
  have he : (TensorProduct.prodRight R R P M N).toLinearMap.comp
      (Q.subtype.rTensor (M × N)) =
      (LinearMap.prodMap (Q.subtype.rTensor M) (Q.subtype.rTensor N)).comp
        (TensorProduct.prodRight R R Q M N).toLinearMap := by
    ext <;> simp
  have h' := congrArg (TensorProduct.prodRight R R P M N).toLinearMap h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, he] at h'
  apply (TensorProduct.prodRight R R Q M N).injective
  exact Prod.ext
    ((Module.Flat.iff_rTensor_injectiveₛ.mp ‹Module.Flat R M› Q) (congrArg Prod.fst h'))
    ((Module.Flat.iff_rTensor_injectiveₛ.mp ‹Module.Flat R N› Q) (congrArg Prod.snd h'))

end MerelFD.Seesaw

end
