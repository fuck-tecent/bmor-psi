import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.Ring.Units
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P053
import Conjectures.QuantumProblems.SicAllDimensions.P057
import Conjectures.QuantumProblems.SicAllDimensions.P058
import Conjectures.QuantumProblems.SicAllDimensions.P060
import Conjectures.QuantumProblems.SicAllDimensions.P062
import Conjectures.QuantumProblems.SicAllDimensions.P063

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace
namespace SIC.FinitePlace
variable {K : Type*} [Field K] [NumberField K]
private theorem rootsOfUnity_le_unitGroup (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : n ≠ 0) : rootsOfUnity n (v.adicCompletion K) ≤ unitGroup v := by
  intro x hx
  apply (unitsValuation_eq_one_iff v).mp
  have hpow : unitsValuation v x ^ n = 1 := by
    rw [← map_pow, (mem_rootsOfUnity n x).mp hx, map_one]
  exact (pow_eq_one_iff_left hn).mp hpow
theorem card_unitGroup_powerQuotient (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : 0 < n) :
    (Nat.card (unitGroup v ⧸
      (powMonoidHom n : unitGroup v →* unitGroup v).range) : ℝ) =
      Nat.card (rootsOfUnity n (v.adicCompletion K)) / ‖(n : v.adicCompletion K)‖ := by
  obtain ⟨H, hH, hinj, hindex⟩ := exists_unitSubgroup_powerIndex v hn
  have : H.FiniteIndex := hH
  have hker : Nat.card (powMonoidHom n : H →* H).ker = 1 := by
    rw [MonoidHom.ker_eq_bot _ hinj]
    simp
  have h := SIC.index_pow_mul_card_ker_of_finiteIndex H n
  rw [hker, mul_one, Nat.card_congr
    (powKerEquivRootsOfUnity n (unitGroup v) (rootsOfUnity_le_unitGroup v hn.ne'))] at h
  change ((powMonoidHom (α := unitGroup v) n).range.index : ℝ) = _
  rw [h, Nat.cast_mul, hindex]
  ring
theorem index_units_pow (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (powMonoidHom (α := (v.adicCompletion K)ˣ) n).range.index =
      (powMonoidHom (α := unitGroup v) n).range.index * n := by
  have hprod : (powMonoidHom (α := unitGroup v × Multiplicative ℤ) n).range =
      (powMonoidHom (α := unitGroup v) n).range.prod
        (powMonoidHom (α := Multiplicative ℤ) n).range := by
    exact MonoidHom.range_prodMap (powMonoidHom (α := unitGroup v) n)
      (powMonoidHom (α := Multiplicative ℤ) n)
  rw [← MulEquiv.map_range_powMonoidHom (unitsEquivUnitGroupProd v).symm n,
    Subgroup.index_map_equiv, hprod, Subgroup.index_prod]
  congr 1
  change (nsmulAddMonoidHom (α := ℤ) n).range.index = n
  simpa using AddSubgroup.index_range_nsmul ℤ n
theorem card_units_powerQuotient (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : 0 < n) :
    (Nat.card ((v.adicCompletion K)ˣ ⧸
      (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) : ℝ) =
      n * Nat.card (rootsOfUnity n (v.adicCompletion K)) / ‖(n : v.adicCompletion K)‖ := by
  change ((powMonoidHom (α := (v.adicCompletion K)ˣ) n).range.index : ℝ) = _
  rw [index_units_pow, Nat.cast_mul]
  change (Nat.card (unitGroup v ⧸ (powMonoidHom n).range) : ℝ) * n = _
  rw [card_unitGroup_powerQuotient v hn]
  ring
end SIC.FinitePlace
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.FinitePlace SIC.InfinitePlace SIC.LiesOverCompat Pointwise
namespace SIC
private theorem algEquiv_fixes_root_of_exists_root {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} {ζ a : F} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    {x : E} (hx : x ^ n = algebraMap F E a) (ha : ∃ y : F, y ^ n = a)
    (σ : E ≃ₐ[F] E) : σ x = x := by
  obtain ⟨y, hy⟩ := ha
  have hxy : x ^ n = (algebraMap F E y) ^ n := by rw [← map_pow, hy, hx]
  obtain ⟨i, _, hi⟩ := exists_base_mul_of_pow_eq hζ hn hxy
  rw [hi, map_mul, σ.commutes, σ.commutes]
private theorem subgroup_eq_bot_of_fixes_radicals {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {n : ℕ} (B : Subgroup Kˣ)
    (hgen : IntermediateField.adjoin K {x : L | ∃ b : B,
      x ^ n = algebraMap K L (b.val : K)} = ⊤) (H : Subgroup (L ≃ₐ[K] L))
    (hfix : ∀ σ : H, ∀ b : B, ∀ x : L,
      x ^ n = algebraMap K L (b.val : K) → (σ : L ≃ₐ[K] L) x = x) : H = ⊥ := by
  have hle : IntermediateField.adjoin K {x : L | ∃ b : B,
      x ^ n = algebraMap K L (b.val : K)} ≤ IntermediateField.fixedField H := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨b, hx⟩
    exact (IntermediateField.mem_fixedField_iff H x).mpr fun σ hσ => hfix ⟨σ, hσ⟩ b x hx
  have htop : IntermediateField.fixedField H = ⊤ := top_unique (hgen ▸ hle)
  rw [← IntermediateField.fixingSubgroup_fixedField H, htop,
    IntermediateField.fixingSubgroup_top]
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
theorem exists_root_of_finrank_eq_one (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (h : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1)
    {n : ℕ} {a : K} (ha : ∃ x : L, x ^ n = algebraMap K L a) :
    ∃ x : v.adicCompletion K, x ^ n = algebraMap K _ a := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2
    (algebraMap L (w.adicCompletion L) x)
  refine ⟨y, ?_⟩
  apply (algebraMap (v.adicCompletion K) (w.adicCompletion L)).injective
  rw [map_pow, hy, ← map_pow, hx]
  exact (IsScalarTower.algebraMap_apply K L (w.adicCompletion L) a).symm.trans
    (IsScalarTower.algebraMap_apply K (v.adicCompletion K) (w.adicCompletion L) a)
theorem decomposition_fixes_root
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] {n : ℕ} {ζ a : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (σ : MulAction.stabilizer (L ≃ₐ[K] L) w)
    {x : L} (hx : x ^ n = algebraMap K L a)
    (ha : ∃ y : v.adicCompletion K, y ^ n = algebraMap K _ a) :
    (σ : L ≃ₐ[K] L) x = x := by
  apply (algebraMap L (w.adicCompletion L)).injective
  rw [← decompositionHom_algebraMap v w σ]
  apply algEquiv_fixes_root_of_exists_root
    (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective) hn _ ha
    (decompositionHom v w σ)
  rw [← map_pow, hx, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
theorem frobenius_fixes_root [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] {n : ℕ} {ζ a : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    {g : L ≃ₐ[K] L} (hg : IsFrobeniusAt K L g v.asIdeal w.asIdeal)
    {x : L} (hx : x ^ n = algebraMap K L a)
    (ha : ∃ y : v.adicCompletion K, y ^ n = algebraMap K _ a) : g x = x := by
  have hD : g ∈ MulAction.stabilizer (L ≃ₐ[K] L) w := by
    rw [stabilizer_eq_stabilizer_asIdeal]
    exact hg.isArithFrobAt.mem_stabilizer
  exact decomposition_fixes_root v w hζ hn ⟨g, hD⟩ hx ha
theorem finrank_eq_one_of_local_roots [IsGalois K L]
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (B : Subgroup Kˣ)
    (hgen : IntermediateField.adjoin K {x : L | ∃ b : B,
      x ^ n = algebraMap K L (b.val : K)} = ⊤)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (hlocal : ∀ b : B, ∃ y : v.adicCompletion K,
      y ^ n = algebraMap K _ (b.val : K)) :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1 := by
  rw [finrank_eq_card_stabilizer v w,
    subgroup_eq_bot_of_fixes_radicals B hgen _
      (fun σ b _ hx => decomposition_fixes_root v w hζ hn σ hx (hlocal b)), Subgroup.card_bot]
end FinitePlace
namespace InfinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
omit [NumberField K] [NumberField L] in
theorem decomposition_fixes_root
    (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
    {n : ℕ} {ζ a : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (σ : MulAction.stabilizer (L ≃ₐ[K] L) w)
    {x : L} (hx : x ^ n = algebraMap K L a)
    (ha : ∃ y : v.Completion, y ^ n = algebraMap K _ a) :
    (σ : L ≃ₐ[K] L) x = x := by
  apply (algebraMap L w.Completion).injective
  rw [← decompositionHom_algebraMap v w σ]
  apply algEquiv_fixes_root_of_exists_root
    (hζ.map_of_injective (algebraMap K v.Completion).injective) hn _ ha
    (decompositionHom v w σ)
  rw [← map_pow, hx, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
theorem finrank_eq_one_of_local_roots [IsGalois K L]
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (B : Subgroup Kˣ)
    (hgen : IntermediateField.adjoin K {x : L | ∃ b : B,
      x ^ n = algebraMap K L (b.val : K)} = ⊤)
    (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
    (hlocal : ∀ b : B, ∃ y : v.Completion,
      y ^ n = algebraMap K _ (b.val : K)) :
    Module.finrank v.Completion w.Completion = 1 := by
  rw [finrank_eq_card_stabilizer v w,
    subgroup_eq_bot_of_fixes_radicals B hgen _
      (fun σ b _ hx => decomposition_fixes_root v w hζ hn σ hx (hlocal b)), Subgroup.card_bot]
end InfinitePlace
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.FinitePlace Pointwise IsMulCommutative
namespace SIC
private theorem span_ofMul_closure {G : Type*} [CommGroup G] (p : ℕ)
    [Module (ZMod p) (Additive G)] (s : Set G) :
    (Submodule.span (ZMod p) (Additive.ofMul '' s)).toAddSubgroup.toSubgroup =
      Subgroup.closure s := by
  apply le_antisymm
  · have hle : Submodule.span (ZMod p) (Additive.ofMul '' s) ≤
        (Subgroup.closure s).toAddSubgroup.toZModSubmodule p := by
      apply Submodule.span_le.mpr
      rintro x ⟨g, hg, rfl⟩
      change g ∈ Subgroup.closure s
      exact Subgroup.subset_closure hg
    intro g hg
    exact hle hg
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    change Additive.ofMul g ∈ Submodule.span (ZMod p) (Additive.ofMul '' s)
    exact Submodule.subset_span ⟨g, hg, rfl⟩
private theorem exists_basis_subset {G : Type*} [CommGroup G] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) (Additive G)] (A : Set G) (hA : Subgroup.closure A = ⊤) :
    ∃ b ⊆ Additive.ofMul '' A, Submodule.span (ZMod p) b = ⊤ ∧
      LinearIndependent (ZMod p) (fun x : b => x.val) := by
  have hspan : Submodule.span (ZMod p) (Additive.ofMul '' A) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x.toMul ∈
        (Submodule.span (ZMod p) (Additive.ofMul '' A)).toAddSubgroup.toSubgroup := by
      rw [span_ofMul_closure p A, hA]
      trivial
    exact hx
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent (ZMod p) (Additive.ofMul '' A)
  exact ⟨b, hb, hsp.trans hspan, hli⟩
private theorem basis_group_properties {G ι : Type*} [CommGroup G] [Finite G]
    [Fintype ι] (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive G)]
    (B : Module.Basis ι (ZMod p) (Additive G)) :
    let g : ι → G := fun i => (B i).toMul
    Subgroup.closure (Set.range g) = ⊤ ∧ p ^ Fintype.card ι = Nat.card G := by
  let g : ι → G := fun i => (B i).toMul
  have hgimage : Additive.ofMul '' Set.range g = Set.range B := by
    simp only [← Set.range_comp, g, Function.comp_def, ofMul_toMul]
  refine ⟨?_, ?_⟩
  · rw [← span_ofMul_closure p (Set.range g), hgimage, B.span_eq]
    rfl
  · let : Fintype (Additive G) := Fintype.ofFinite _
    calc
      p ^ Fintype.card ι = Nat.card (Additive G) := by
        simpa only [Nat.card_eq_fintype_card, ZMod.card] using (Module.card_fintype B).symm
      _ = Nat.card G := Nat.card_congr Additive.toMul
variable {K M : Type*} [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] [IsAbelianGalois K M]
private theorem relative_frobenius_generates (L : IntermediateField K M)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K M ⊆ S) :
    Subgroup.closure {g : M ≃ₐ[L] M | ∃ w : HeightOneSpectrum (𝓞 M),
      FinitePlace.below (K := K) w ∉ S ∧
        IsFrobeniusAt L M g (FinitePlace.below (K := L) w).asIdeal w.asIdeal} = ⊤ := by
  have hram := FinitePlace.ramificationIdx_above_eq_one (L := L) S hS
  simpa only [FinitePlace.mem_placesAbove, FinitePlace.below_below] using
    closure_frobenius_outside_eq_top (K := L) (L := M) (FinitePlace.placesAbove S) hram
private theorem split_of_relative_frobenius (L : IntermediateField K M)
    (w : HeightOneSpectrum (𝓞 M)) (g : M ≃ₐ[L] M)
    (h : IsFrobeniusAt K M (g.restrictScalars K) (FinitePlace.below (K := K) w).asIdeal w.asIdeal)
    (hram : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Module.finrank ((FinitePlace.below (K := K) (FinitePlace.below (K := L) w)).adicCompletion K)
      ((FinitePlace.below (K := L) w).adicCompletion L) = 1 := by
  let v := FinitePlace.below (K := L) w
  have hres : (g.restrictScalars K).restrictNormal L = 1 := by
    apply (AlgEquiv.restrictNormal_eq_one_iff L _).mpr
    intro x hx
    exact g.commutes ⟨x, hx⟩
  have hf := h.restrictNormal L
  rw [hres] at hf
  apply FinitePlace.finrank_eq_one_of_isFrobeniusAt_one
  · exact ramificationIdx_below_eq_one v.asIdeal w.asIdeal hram
  · simpa only [FinitePlace.below, HeightOneSpectrum.under_asIdeal, Ideal.under_under,
      Ideal.under] using hf
structure FrobeniusBasis (p : ℕ) (L : IntermediateField K M)
    (S : Finset (HeightOneSpectrum (𝓞 K))) where
  primes : Finset (HeightOneSpectrum (𝓞 M))
  frobenius : primes → (M ≃ₐ[L] M)
  generates : Subgroup.closure (Set.range frobenius) = ⊤
  card : p ^ primes.card = Module.finrank L M
  below_injective : Function.Injective (fun w : primes => FinitePlace.below (K := K) w.val)
  outside : ∀ w : primes, FinitePlace.below (K := K) w.val ∉ S
  isFrobenius_base : ∀ w, IsFrobeniusAt K M ((frobenius w).restrictScalars K)
    (FinitePlace.below (K := K) w.val).asIdeal w.val.asIdeal
  split : ∀ w : primes,
    Module.finrank
      ((FinitePlace.below (K := K) (FinitePlace.below (K := L) w.val)).adicCompletion K)
      ((FinitePlace.below (K := L) w.val).adicCompletion L) = 1
omit [IsAbelianGalois K M] in
def FrobeniusBasis.basePrimes {p : ℕ} {L : IntermediateField K M}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (B : FrobeniusBasis p L S) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact B.primes.image (FinitePlace.below (K := K))
omit [IsAbelianGalois K M] in
theorem FrobeniusBasis.mem_basePrimes {p : ℕ} {L : IntermediateField K M}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (B : FrobeniusBasis p L S)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ B.basePrimes ↔ ∃ w : B.primes, FinitePlace.below (K := K) w.val = v := by
  classical
  simp only [basePrimes, Finset.mem_image, Subtype.exists, exists_prop]
omit [IsAbelianGalois K M] in
theorem FrobeniusBasis.card_basePrimes {p : ℕ} {L : IntermediateField K M}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (B : FrobeniusBasis p L S) :
    B.basePrimes.card = B.primes.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro x hx y hy hxy
  exact congrArg Subtype.val (B.below_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
omit [IsAbelianGalois K M] in
theorem FrobeniusBasis.disjoint_basePrimes {p : ℕ} {L : IntermediateField K M}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (B : FrobeniusBasis p L S) :
    Disjoint B.basePrimes S := by
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨w, rfl⟩ := (B.mem_basePrimes v).mp hv
  exact B.outside w
omit [IsAbelianGalois K M] in
theorem FrobeniusBasis.split_of_mem_basePrimes {p : ℕ} {L : IntermediateField K M}
    [IsGalois K L] {S : Finset (HeightOneSpectrum (𝓞 K))} (B : FrobeniusBasis p L S)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ B.basePrimes)
    (w : FinitePlace.PrimeAbove (L := L) v) :
    Module.finrank (v.adicCompletion K)
      ((FinitePlace.PrimeAbove.place v w).adicCompletion L) = 1 := by
  obtain ⟨u, hu⟩ := (B.mem_basePrimes v).mp hv
  have hbelow : FinitePlace.below (K := K) (FinitePlace.below (K := L) u.val) = v :=
    (FinitePlace.below_below (K := K) (L := L) u.val).trans hu
  clear hu
  subst v
  let w₀ := FinitePlace.below (K := L) u.val
  obtain ⟨σ, hσ⟩ := FinitePlace.exists_smul_eq (FinitePlace.below (K := K) w₀) w₀
    (FinitePlace.PrimeAbove.place _ w)
  rw [← (FinitePlace.completionAlgEquiv σ (FinitePlace.below (K := K) w₀) w₀
    (FinitePlace.PrimeAbove.place _ w) hσ).toLinearEquiv.finrank_eq]
  exact B.split u
private theorem basis_of_frobenius (p : ℕ) [Fact p.Prime] (L : IntermediateField K M)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K M ⊆ S)
    {ι : Type*} [Finite ι] [Module (ZMod p) (Additive (M ≃ₐ[L] M))]
    (B : Module.Basis ι (ZMod p) (Additive (M ≃ₐ[L] M)))
    (w : ι → HeightOneSpectrum (𝓞 M)) (hwout : ∀ i, FinitePlace.below (K := K) (w i) ∉ S)
    (hwabs : ∀ i, IsFrobeniusAt K M ((B i).toMul.restrictScalars K)
      (FinitePlace.below (K := K) (w i)).asIdeal (w i).asIdeal) :
    Nonempty (FrobeniusBasis p L S) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  have hinj : Function.Injective (fun i => FinitePlace.below (K := K) (w i)) := by
    intro i j hij
    change FinitePlace.below (K := K) (w i) = FinitePlace.below (K := K) (w j) at hij
    have hsame := (hwabs i).eq_of_same_base (by simpa only [hij] using hwabs j)
      (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS (w i) (hwout i))
    exact B.injective (AlgEquiv.restrictScalars_injective K hsame)
  let T := Finset.univ.image w
  let e : ι ≃ T := Equiv.ofBijective (fun i => ⟨w i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => hinj (congrArg (FinitePlace.below (K := K)) (congrArg Subtype.val h)), by
      rintro ⟨u, hu⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨i, rfl⟩⟩
  let g : T → (M ≃ₐ[L] M) := fun u => (B (e.symm u)).toMul
  have hprops := basis_group_properties p (B.reindex e)
  have heq : (fun u => ((B.reindex e) u).toMul) = g := by
    ext u
    simp only [Module.Basis.reindex_apply, g]
  rw [heq] at hprops
  refine ⟨⟨T, g, hprops.1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Fintype.card_coe, IsGalois.card_aut_eq_finrank] using hprops.2
  · intro u v huv
    apply e.symm.injective
    apply hinj
    have hu : w (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
    have hv : w (e.symm v) = v.val := congrArg Subtype.val (e.apply_symm_apply v)
    simpa only [hu, hv] using huv
  · intro u
    exact congrArg Subtype.val (e.apply_symm_apply u) ▸ hwout (e.symm u)
  · intro u
    exact congrArg Subtype.val (e.apply_symm_apply u) ▸ hwabs (e.symm u)
  · intro u
    have he : w (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
    exact split_of_relative_frobenius L u.val (g u) (he ▸ hwabs (e.symm u))
      (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS u.val
        (he ▸ hwout (e.symm u)))
theorem nonempty_frobeniusBasis (p : ℕ) [Fact p.Prime]
    (hp : ∀ σ : M ≃ₐ[K] M, σ ^ p = 1) (L : IntermediateField K M)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K M ⊆ S) :
    Nonempty (FrobeniusBasis p L S) := by
  classical
  let G := M ≃ₐ[L] M
  have hpow (g : G) : g ^ p = 1 := by
    apply AlgEquiv.restrictScalarsHom_injective K
    simpa only [map_pow, map_one, AlgEquiv.restrictScalarsHom_apply] using hp (g.restrictScalars K)
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (n := p) (G := Additive G)
    (fun x => congrArg (Additive.ofMul : G → Additive G) (hpow x.toMul))
  let A : Set G := {g | ∃ w : HeightOneSpectrum (𝓞 M),
    FinitePlace.below (K := K) w ∉ S ∧
      IsFrobeniusAt L M g (FinitePlace.below (K := L) w).asIdeal w.asIdeal}
  have hA : Subgroup.closure A = ⊤ := relative_frobenius_generates L S hS
  obtain ⟨b, hb, hsp, hli⟩ := exists_basis_subset p A hA
  let B : Module.Basis b (ZMod p) (Additive G) := Module.Basis.mk hli (by simpa using hsp.ge)
  have hmem (i : b) : i.val.toMul ∈ A := by
    obtain ⟨g, hg, he⟩ := hb i.property
    simpa [← he] using hg
  choose w hwout hwrel using hmem
  have hwabs (i : b) : IsFrobeniusAt K M (i.val.toMul.restrictScalars K)
      (FinitePlace.below (K := K) (w i)).asIdeal (w i).asIdeal := by
    exact (hwrel i).restrictScalars_of_ne_one p hp L
      (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS (w i) (hwout i))
      (hli.ne_zero i)
  apply basis_of_frobenius p L S hS B w hwout
  simpa only [B, Module.Basis.mk_apply] using hwabs
theorem FrobeniusBasis.isPower_iff {p : ℕ} {L : IntermediateField K M}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (B : FrobeniusBasis p L S)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (a : K)
    (ha : ∃ x : M, x ^ p = algebraMap K M a) :
    (∃ x : L, x ^ p = algebraMap K L a) ↔
      ∀ v ∈ B.basePrimes, ∃ x : v.adicCompletion K,
        x ^ p = algebraMap K (v.adicCompletion K) a := by
  constructor
  · intro h v hv
    obtain ⟨w, rfl⟩ := (B.mem_basePrimes v).mp hv
    have hroot := FinitePlace.exists_root_of_finrank_eq_one
      (FinitePlace.below (K := K) (FinitePlace.below (K := L) w.val))
      (FinitePlace.below (K := L) w.val) (B.split w) h
    exact (FinitePlace.below_below (K := K) (L := L) w.val) ▸ hroot
  · intro h
    obtain ⟨x, hx⟩ := ha
    have hfix : Subgroup.closure (Set.range B.frobenius) ≤
        MulAction.stabilizer (M ≃ₐ[L] M) x := by
      apply (Subgroup.closure_le _).mpr
      rintro g ⟨w, rfl⟩
      exact FinitePlace.frobenius_fixes_root (FinitePlace.below (K := K) w.val) w.val hζ hp
        (B.isFrobenius_base w) hx (h _ ((B.mem_basePrimes _).mpr ⟨w, rfl⟩))
    rw [B.generates] at hfix
    obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) x).mpr
      (fun g => hfix (Subgroup.mem_top g))
    refine ⟨y, ?_⟩
    apply (algebraMap L M).injective
    rw [map_pow, hy, hx]
    exact IsScalarTower.algebraMap_apply K L M a
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
private theorem eq_one_of_pow_eq_one_of_sub_mem {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) {n : ℕ} {u : R} (hu : u ^ n = 1)
    (hn : (n : R) ∉ I) (h : u - 1 ∈ I) : u = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range n, u ^ i = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, hu, sub_self]
  have huq : Ideal.Quotient.mk I u = 1 := by
    simpa only [map_one] using (Ideal.Quotient.mk_eq_mk_iff_sub_mem u 1).2 h
  have hnq := congrArg (Ideal.Quotient.mk I) hs
  simp only [map_sum, map_pow, huq, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, map_zero] at hnq
  exact hn (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_natCast] using hnq))
variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
private theorem inertia_factor_sub_mem (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[K] L) (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[K] L))
    {x : L} (hx : w.valuation L x = 1) (u : 𝓞 L) (hu : σ x = (u : L) * x) :
    u - 1 ∈ w.asIdeal := by
  obtain ⟨a, d, hxd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx.le
  change x * ((d : 𝓞 L) : L) = (a : L) at hxd
  have hd : w.intValuation (d : 𝓞 L) = 1 :=
    (w.intValuation_eq_one_iff_mem_primeCompl d).2 d.property
  have ha : a ∉ w.asIdeal := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mp
    rw [← w.valuation_of_algebraMap (K := L)]
    change w.valuation L (a : L) = 1
    rw [← hxd, map_mul, hx]
    change 1 * w.valuation L (algebraMap (𝓞 L) L (d : 𝓞 L)) = 1
    rw [w.valuation_of_algebraMap, hd, one_mul]
  have heq : (σ • a) * (d : 𝓞 L) = u * a * (σ • (d : 𝓞 L)) := by
    apply RingOfIntegers.coe_injective
    change σ (a : L) * ((d : 𝓞 L) : L) = (u : L) * (a : L) * σ ((d : 𝓞 L) : L)
    rw [← hxd, map_mul, hu]
    ring
  let q := Ideal.Quotient.mk w.asIdeal
  have hred (b : 𝓞 L) : q (σ • b) = q b :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hσ b)
  have heq' := congrArg q heq
  simp only [map_mul, hred] at heq'
  have hdq : q (d : 𝓞 L) ≠ 0 := fun h =>
    d.property (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have haq : q a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have huq : q u = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero haq hdq)
    simpa only [one_mul, mul_assoc] using heq'.symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, huq, sub_self]
theorem inertia_fixes_unit_radical (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[K] L) (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[K] L))
    {n : ℕ} (hnw : (n : 𝓞 L) ∉ w.asIdeal)
    {a : K} {x : L} (hpow : x ^ n = algebraMap K L a)
    (hx : w.valuation L x = 1) : σ x = x := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro h
    apply hnw
    simp [h])
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hratio : (σ x / x) ^ n = 1 := by
    rw [div_pow, ← map_pow, hpow, σ.commutes, ← hpow, div_self (pow_ne_zero _ hx0)]
  let u : 𝓞 L := ⟨σ x / x, IsIntegral.of_pow hn (hratio ▸ isIntegral_one)⟩
  have hu : σ x = (u : L) * x := (div_mul_cancel₀ _ hx0).symm
  have hueq : u = 1 := eq_one_of_pow_eq_one_of_sub_mem w.asIdeal
    (RingOfIntegers.coe_injective hratio) hnw (inertia_factor_sub_mem w σ hσ hx u hu)
  simpa [hueq] using hu
variable [NumberField K]
theorem ramificationIdx_kummerExtension_eq_one {n : ℕ}
    (B : Subgroup Kˣ) (hB : B.FG)
    (v : HeightOneSpectrum (𝓞 K)) (hunit : ∀ b : B, v.valuation K (b.val : K) = 1)
    (hnv : (n : 𝓞 K) ∉ v.asIdeal)
    (w : HeightOneSpectrum (𝓞 (kummerExtension K n B))) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hn0 : n ≠ 0 := by
    intro h
    apply hnv
    simp [h]
  have : NeZero n := ⟨hn0⟩
  let M := kummerExtension K n B
  let : FiniteDimensional K M := kummerExtension_finiteDimensional (NeZero.pos n) hB
  let : NumberField M := NumberField.of_module_finite K M
  let : Normal K M := kummerExtension_normal (n := n)
  let : IsGalois K M := ⟨⟩
  have hnw : (n : 𝓞 M) ∉ w.asIdeal := by
    simpa only [map_natCast] using
      (not_congr (Ideal.mem_of_liesOver w.asIdeal v.asIdeal (n : 𝓞 K))).mp hnv
  have hinertia : w.asIdeal.inertia (M ≃ₐ[K] M) = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    apply AlgEquiv.coe_toAlgHom_injective
    apply kummerExtension_algHom_ext
    intro b x hx
    apply inertia_fixes_unit_radical w σ hσ hnw hx
    apply (pow_eq_one_iff_left (NeZero.ne n)).mp
    rw [← map_pow, hx, ← v.valuation_liesOver M w, hunit, one_pow]
  exact ramificationIdx_eq_one_of_inertia_eq_bot v.ne_bot w.asIdeal hinertia
variable {M : Type*} [Field M] [NumberField M] [Algebra K M]
theorem ramificationIdx_eq_one_of_isCyclotomicExtension {n : ℕ}
    [IsCyclotomicExtension {n} K M] (v : HeightOneSpectrum (𝓞 K))
    (hnv : (n : 𝓞 K) ∉ v.asIdeal) (w : HeightOneSpectrum (𝓞 M))
    [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hn0 : n ≠ 0 := by
    intro h
    apply hnv
    simp [h]
  have : NeZero n := ⟨hn0⟩
  let _ : IsGalois K M := IsCyclotomicExtension.isGalois {n} K M
  have hnw : (n : 𝓞 M) ∉ w.asIdeal := by
    simpa only [map_natCast] using
      (not_congr (Ideal.mem_of_liesOver w.asIdeal v.asIdeal (n : 𝓞 K))).mp hnv
  have hinertia : w.asIdeal.inertia (M ≃ₐ[K] M) = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {n} K M
    intro m hm hm0
    have hmn : m = n := Set.mem_singleton_iff.mp hm
    subst m
    obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K M
      (Set.mem_singleton n) (NeZero.ne n)
    refine ⟨ζ, hζ, ?_⟩
    apply inertia_fixes_unit_radical w σ hσ hnw (a := (1 : K))
    · simpa using hζ.pow_eq_one
    · apply (pow_eq_one_iff_left (NeZero.ne n)).mp
      rw [← map_pow, hζ.pow_eq_one, map_one]
  exact ramificationIdx_eq_one_of_inertia_eq_bot v.ne_bot w.asIdeal hinertia
variable {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
omit [NumberField K] in
theorem IsCyclotomicExtension.ramificationIdx_eq_one_of_below [NumberField Ω]
    {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} L Ω]
    (w : HeightOneSpectrum (𝓞 Ω))
    (hL : (FinitePlace.below (K := L) w).asIdeal.ramificationIdx (𝓞 K) = 1)
    (hM : (M : 𝓞 K) ∉ (FinitePlace.below (K := K) w).asIdeal) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let v := FinitePlace.below (K := L) w
  have hMv : (M : 𝓞 L) ∉ v.asIdeal := by
    have hMK : (M : 𝓞 K) ∉ (FinitePlace.below (K := K) v).asIdeal := by
      simpa only [v, FinitePlace.below_below] using hM
    simpa only [map_natCast] using
      (not_congr (Ideal.mem_of_liesOver v.asIdeal
        (FinitePlace.below (K := K) v).asIdeal (M : 𝓞 K))).mp hMK
  have hΩ := ramificationIdx_eq_one_of_isCyclotomicExtension v hMv w
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) (S := 𝓞 L) (T := 𝓞 Ω)
    (q := v.asIdeal) (r := w.asIdeal), hL, hΩ, one_mul]
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors WithZero SIC.FinitePlace
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
theorem sUnitsValuationLinear_eq_log (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sUnits (L := L) S) (w : FinitePlace.placesAbove (L := L) S) :
    sUnitsValuationLinear (L := L) S (Additive.ofMul x) w =
      WithZero.log (w.1.valuation L (x.1 : L)) := by
  rw [sUnitsValuationLinear_apply, sUnitsValuation_apply]
  have hv := FinitePlace.coe_unitsValuation w.1
    (finiteComponent L w.1 (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x.1))
  rw [finiteComponent_unitEmbedding] at hv
  change ((FinitePlace.unitsValuation w.1 _) : ℤᵐ⁰) =
    Valued.v ((x.1 : L) : w.1.adicCompletion L) at hv
  rw [w.1.valuedAdicCompletion_eq_valuation'] at hv
  exact congrArg WithZero.log hv
theorem sUnitsValuationLinear_eq_neg_count (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sUnits (L := L) S) (w : FinitePlace.placesAbove (L := L) S) :
    sUnitsValuationLinear (L := L) S (Additive.ofMul x) w =
      -FractionalIdeal.count L w.1 (FractionalIdeal.spanSingleton (𝓞 L)⁰ (x.1 : L)) := by
  rw [sUnitsValuationLinear_eq_log,
    FractionalIdeal.count_spanSingleton w.1 (x.1 : L) x.1.ne_zero]
  simp
private theorem valuation_eq_one_of_count_zero (w : HeightOneSpectrum (𝓞 L))
    (x : Lˣ) (h : FractionalIdeal.count L w
      (FractionalIdeal.spanSingleton (𝓞 L)⁰ (x : L)) = 0) :
    w.valuation L (x : L) = 1 := by
  rw [FractionalIdeal.count_spanSingleton w (x : L) x.ne_zero] at h
  have hlog : WithZero.log (w.valuation L (x : L)) = 0 := by omega
  have hv : w.valuation L (x : L) ≠ 0 := by
    exact (Valuation.ne_zero_iff (w.valuation L)).2 x.ne_zero
  calc
    w.valuation L (x : L) = WithZero.exp (WithZero.log (w.valuation L (x : L))) :=
      (WithZero.exp_log hv).symm
    _ = 1 := by rw [hlog, WithZero.exp_zero]
private def supportedExponents (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : FinitePlace.placesAbove (L := L) S → ℤ) :
    HeightOneSpectrum (𝓞 L) →₀ ℤ := by
  classical
  exact Finsupp.onFinset (FinitePlace.placesAbove (L := L) S)
    (fun w => if hw : w ∈ FinitePlace.placesAbove (L := L) S then -f ⟨w, hw⟩ else 0)
    (by
      intro w hw
      by_cases h : w ∈ FinitePlace.placesAbove (L := L) S
      · exact h
      · simp only [dite_eq_right h] at hw
        exact (hw rfl).elim)
@[simp] private theorem supportedExponents_inside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : FinitePlace.placesAbove (L := L) S → ℤ)
    (w : FinitePlace.placesAbove (L := L) S) :
    supportedExponents (L := L) S f w.1 = -f w := by
  classical
  simp only [supportedExponents, Finsupp.onFinset_apply, dite_eq_left w.2]
@[simp] private theorem supportedExponents_outside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : FinitePlace.placesAbove (L := L) S → ℤ)
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w ∉ FinitePlace.placesAbove (L := L) S) :
    supportedExponents (L := L) S f w = 0 := by
  classical
  simp only [supportedExponents, Finsupp.onFinset_apply, dite_eq_right hw]
private theorem classNumber_smul_mem_valuation_range
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : FinitePlace.placesAbove (L := L) S → ℤ) :
    (NumberField.classNumber L : ℤ) • f ∈
      (sUnitsValuationLinear (L := L) S).range := by
  classical
  let e := supportedExponents (L := L) S f
  let J₀ : FractionalIdeal (𝓞 L)⁰ L := e.prod (fun w n => (w.asIdeal :
    FractionalIdeal (𝓞 L)⁰ L) ^ n)
  have hJ₀ : J₀ ≠ 0 := by
    classical
    dsimp [J₀, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr (by
      intro w hw
      exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot))
  obtain ⟨x, hx0, hx⟩ :=
    FractionalIdeal.exists_classGroupCard_power_generator J₀ hJ₀
  let xUnit : Lˣ := Units.mk0 x hx0
  have hcount (w : HeightOneSpectrum (𝓞 L)) :
      FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ x) =
        (NumberField.classNumber L : ℤ) * e w := by
    rw [← hx, FractionalIdeal.count_pow]
    rw [Nat.card_eq_fintype_card]
    change (NumberField.classNumber L : ℤ) *
      FractionalIdeal.count L w J₀ = _
    rw [show J₀ = e.prod (fun w n => (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ n) from rfl,
      FractionalIdeal.count_finsuppProd]
  have hxS : xUnit ∈ sUnits (L := L) S := by
    apply mem_sUnits_of_valuation S
    intro w hw
    apply valuation_eq_one_of_count_zero w xUnit
    change FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ x) = 0
    rw [hcount, supportedExponents_outside S f w]
    · simp
    · simpa only [FinitePlace.mem_placesAbove] using hw
  refine ⟨Additive.ofMul (⟨xUnit, hxS⟩ : sUnits (L := L) S), ?_⟩
  funext w
  rw [sUnitsValuationLinear_eq_neg_count, show (xUnit : L) = x from rfl,
    hcount, supportedExponents_inside]
  simp
theorem finite_sUnitsValuation_cokernel (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite ((FinitePlace.placesAbove (L := L) S → ℤ) ⧸
      (sUnitsValuationLinear (L := L) S).range) := by
  classical
  apply Module.finite_of_fg_torsion
  intro q
  induction q using Quotient.inductionOn' with
  | _ f =>
    refine ⟨⟨(NumberField.classNumber L : ℤ), ?_⟩, ?_⟩
    · apply mem_nonZeroDivisors_iff_ne_zero.mpr
      exact_mod_cast NumberField.classNumber_ne_zero L
    change Submodule.Quotient.mk ((NumberField.classNumber L : ℤ) • f) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2
      (classNumber_smul_mem_valuation_range S f)
theorem finrank_sUnits (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module.finrank ℤ (Additive (sUnits (L := L) S)) =
      (FinitePlace.placesAbove (L := L) S).card + Units.rank L := by
  let V := sUnitsValuationLinear (L := L) S
  have : V.range.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mpr
      (finite_sUnitsValuation_cokernel (L := L) S)
  have hrange : Module.finrank ℤ V.range = (FinitePlace.placesAbove (L := L) S).card := by
    have h := AddSubgroup.finrank_eq_of_finiteIndex V.range.toAddSubgroup
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using! h
  let U := Additive (sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))))
  let eU : U ≃ₗ[ℤ] Additive (𝓞 L)ˣ :=
    (sUnitsEmptyEquiv (K := K) (L := L)).toAdditive.toIntLinearEquiv
  have h := V.ker.finrank_quotient_add_finrank
  rw [V.quotKerEquivRange.finrank_eq, hrange,
    (exact_emptySUnitsLinear_sUnitsValuationLinear (L := L) S).linearMap_ker_eq,
    (emptySUnitsLinear (L := L) S).finrank_range_of_inj (emptySUnitsLinear_injective (L := L) S),
    eU.finrank_eq, Units.finrank_eq] at h
  exact h.symm
omit [NumberField K] in
def sUnitsPowKerEquivRoots {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (hn : n ≠ 0) :
    (powMonoidHom (α := sUnits (L := L) S) n).ker ≃ rootsOfUnity n L :=
  by
  have hH : rootsOfUnity n L ≤ sUnits (L := L) S := by
    intro x hx
    apply (pow_mem_sUnits_iff S x hn).1
    exact (mem_rootsOfUnity n x).mp hx ▸ (sUnits S).one_mem
  exact powKerEquivRootsOfUnity n (sUnits (L := L) S) hH
theorem card_sUnits_powerQuotient {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card (sUnits (K := K) (L := K) S ⧸
      (powMonoidHom n : sUnits (K := K) (L := K) S →*
        sUnits (K := K) (L := K) S).range) =
      n ^ (S.card + Nat.card (InfinitePlace K)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcard : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  change (powMonoidHom (α := sUnits (K := K) (L := K) S) n).range.index = _
  rw [index_range_pow_eq_card_ker_mul_pow n hn.ne',
    Nat.card_congr (sUnitsPowKerEquivRoots S n hn.ne'),
    hζ.card_rootsOfUnity, finrank_sUnits, FinitePlace.placesAbove_self, ← pow_succ']
  congr 1
  rw [Units.rank, Nat.card_eq_fintype_card]
  omega
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC.IdeleGroup
variable (K : Type*) [Field K] [NumberField K]
def sUnitKummer (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K (AlgebraicClosure K) :=
  kummerExtension K n (sUnits (K := K) (L := K) S)
variable {K}
instance sUnitKummer_finiteDimensional (n : ℕ) [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : FiniteDimensional K (sUnitKummer K n S) :=
  kummerExtension_finiteDimensional (NeZero.pos n) (sUnits_fg (L := K) S)
instance sUnitKummer_numberField (n : ℕ) [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : NumberField (sUnitKummer K n S) :=
  NumberField.of_module_finite K _
theorem exists_root_sUnitKummer {n : ℕ} (hn : 0 < n)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (b : sUnits (K := K) (L := K) S) :
    ∃ x : sUnitKummer K n S, x ^ n = algebraMap K _ (b.val : K) :=
  exists_root_kummerExtension hn b
theorem sUnitKummer_isAbelianGalois {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsAbelianGalois K (sUnitKummer K n S) :=
  kummerExtension_isAbelianGalois hζ hn
theorem sUnitKummer_aut_pow {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : Gal((sUnitKummer K n S)/K)) : σ ^ n = 1 :=
  kummerExtension_aut_pow hζ hn σ
theorem finrank_sUnitKummer {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module.finrank K (sUnitKummer K n S) =
      Nat.card (sUnits (K := K) (L := K) S ⧸
        (powMonoidHom n : sUnits (K := K) (L := K) S →* sUnits (K := K) (L := K) S).range) := by
  rw [sUnitKummer, kummerExtension_finrank hζ hn (sUnits_fg S), sUnits_power_comap S hn.ne']
theorem ramificationIdx_sUnitKummer {n : ℕ} [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (hnv : (n : 𝓞 K) ∉ v.asIdeal)
    (w : HeightOneSpectrum (𝓞 (sUnitKummer K n S))) [hvw : w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  refine @ramificationIdx_kummerExtension_eq_one K _ _ n
    (sUnits (K := K) (L := K) S) (sUnits_fg S) v ?_ hnv w ?_
  · intro b
    apply sUnits_valuation_eq_one S b v
    simpa only [FinitePlace.below_self] using hv
  · exact hvw
theorem finrank_sUnitKummer_eq_pow {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module.finrank K (sUnitKummer K n S) = n ^ (S.card + Nat.card (InfinitePlace K)) := by
  rw [finrank_sUnitKummer hζ hn, card_sUnits_powerQuotient hζ hn]
theorem exists_le_sUnitKummer (n : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [IsGalois K E] [IsCyclic (E ≃ₐ[K] E)] (hdegree : Module.finrank K E = n)
    (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S ∧ E ≤ sUnitKummer K n S := by
  classical
  have hζ' : (primitiveRoots (Module.finrank K E) K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots Module.finrank_pos).2 (hdegree ▸ hζ)⟩
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K E hζ'
  have hα' : IntermediateField.adjoin K {(α : AlgebraicClosure K)} = E := by
    simpa only [IntermediateField.adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
      using! congrArg (IntermediateField.map E.val) hα
  by_cases ha0 : a = 0
  · have hα0 : α = 0 := eq_zero_of_pow_eq_zero (by rw [← ha, ha0, map_zero])
    refine ⟨S₀, Finset.Subset.refl S₀, ?_⟩
    rw [← hα', hα0, ZeroMemClass.coe_zero, IntermediateField.adjoin_zero]
    exact bot_le
  · let u : Kˣ := Units.mk0 a ha0
    obtain ⟨T, hT⟩ := exists_mem_sUnits (K := K) u
    refine ⟨S₀ ∪ T, Finset.subset_union_left, ?_⟩
    rw [← hα', IntermediateField.adjoin_simple_le_iff]
    apply root_mem_kummerExtension
      ⟨u, sUnits_mono (L := K) Finset.subset_union_right hT⟩
    simpa only [map_pow, hdegree, AlgHom.commutes] using! congrArg E.val ha.symm
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace
namespace SIC
variable {K : Type*} [Field K] [NumberField K]
theorem FrobeniusBasis.isPower_sUnit_iff {p : ℕ} [NeZero p]
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {L : IntermediateField K (IdeleGroup.sUnitKummer K p S)}
    (B : FrobeniusBasis p L S) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (a : IdeleGroup.sUnits (K := K) (L := K) S) :
    (∃ x : L, x ^ p = algebraMap K L (a.val : K)) ↔
      ∀ v ∈ B.basePrimes, ∃ x : v.adicCompletion K,
        x ^ p = algebraMap K (v.adicCompletion K) (a.val : K) := by
  have : IsAbelianGalois K (IdeleGroup.sUnitKummer K p S) :=
    IdeleGroup.sUnitKummer_isAbelianGalois hζ (NeZero.pos p) S
  exact B.isPower_iff hζ (NeZero.pos p) (a.val : K)
    (IdeleGroup.exists_root_sUnitKummer (NeZero.pos p) S a)
end SIC
namespace SIC.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
theorem exists_frobeniusBasis_sUnitKummer (p : ℕ) [Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (L : IntermediateField K (sUnitKummer K p S)) :
    Nonempty (FrobeniusBasis p L S) := by
  let : IsAbelianGalois K (sUnitKummer K p S) :=
    sUnitKummer_isAbelianGalois hζ (NeZero.pos p) S
  apply nonempty_frobeniusBasis p (sUnitKummer_aut_pow hζ (NeZero.pos p) S) L S
  apply (FinitePlace.ramifiedSet_subset_iff S).mpr
  intro w hw
  exact ramificationIdx_sUnitKummer S (FinitePlace.below (K := K) w) hw
    (fun hp => hw (hS _ hp)) w
def sUnitCompletion (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    sUnits (K := K) (L := K) S →* FinitePlace.unitGroup v :=
  ((Units.map (algebraMap K (v.adicCompletion K) : K →* _)).comp
    (sUnits (K := K) (L := K) S).subtype).codRestrict _ fun a ↦ by
      exact (FinitePlace.units_map_mem_unitGroup_iff v a.val).mpr
        (sUnits_valuation_eq_one S a v (by simpa only [FinitePlace.below_self] using hv))
@[simp] theorem sUnitCompletion_coe (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (a : sUnits (K := K) (L := K) S) :
    (sUnitCompletion S v hv a).val =
      Units.map (algebraMap K (v.adicCompletion K) : K →* _) a.val := rfl
def sUnitsToLocalPowers (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T) :
    sUnits (K := K) (L := K) S →*
      ∀ v : T, FinitePlace.unitGroup v.val ⧸
        (powMonoidHom n : FinitePlace.unitGroup v.val →* FinitePlace.unitGroup v.val).range :=
  MonoidHom.pi fun v : T ↦
    (QuotientGroup.mk' (powMonoidHom (α := FinitePlace.unitGroup v.val) n).range).comp
    (sUnitCompletion S v.val (Finset.disjoint_left.mp hST.symm v.property))
@[simp] theorem sUnitsToLocalPowers_apply (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T) (a : sUnits (K := K) (L := K) S) (v : T) :
    sUnitsToLocalPowers n S T hST a v =
      QuotientGroup.mk (sUnitCompletion S v.val
        (Finset.disjoint_left.mp hST.symm v.property) a) := rfl
private theorem localPowerClass_eq_iff (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : 0 < n) (a b : FinitePlace.unitGroup v) :
    (QuotientGroup.mk a : FinitePlace.unitGroup v ⧸ (powMonoidHom n).range) =
      QuotientGroup.mk b ↔
      ∃ z : (v.adicCompletion K)ˣ, a.val = b.val * z ^ n := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.val, ?_⟩
    have hz' : z.val ^ n = a.val / b.val := congrArg Subtype.val hz
    rw [hz', mul_comm, div_mul_cancel]
  · rintro ⟨z, hz⟩
    have hunit : z ∈ FinitePlace.unitGroup v := by
      rw [← FinitePlace.unitsValuation_eq_one_iff]
      apply (pow_eq_one_iff_left hn.ne').mp
      rw [← map_pow, ← div_eq_iff_eq_mul'.mpr hz, map_div,
        (FinitePlace.unitsValuation_eq_one_iff v).mpr a.property,
        (FinitePlace.unitsValuation_eq_one_iff v).mpr b.property, div_self']
    exact ⟨⟨z, hunit⟩, Subtype.ext (div_eq_iff_eq_mul'.mpr hz).symm⟩
theorem sUnitsToLocalPowers_representatives (n : ℕ)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (h : Function.Surjective (sUnitsToLocalPowers n S T hST))
    (u : (v : T) → FinitePlace.unitGroup v.val) :
    ∃ a : sUnits (K := K) (L := K) S, ∀ v : T,
      ∃ z : (v.val.adicCompletion K)ˣ,
        Units.map (algebraMap K (v.val.adicCompletion K) : K →* _) a.val =
          (u v).val * z ^ n := by
  obtain ⟨a, ha⟩ := h (fun v => QuotientGroup.mk (u v))
  refine ⟨a, fun v => ?_⟩
  have heq : (QuotientGroup.mk (sUnitCompletion S v.val
      (Finset.disjoint_left.mp hST.symm v.property) a) :
      FinitePlace.unitGroup v.val ⧸ (powMonoidHom n).range) = QuotientGroup.mk (u v) := by
    simpa only [sUnitsToLocalPowers_apply] using congrFun ha v
  rw [QuotientGroup.eq_iff_div_mem] at heq
  obtain ⟨z, hz⟩ := heq
  refine ⟨z.val, ?_⟩
  have hz' : z.val ^ n =
      (sUnitCompletion S v.val (Finset.disjoint_left.mp hST.symm v.property) a).val /
        (u v).val := congrArg Subtype.val hz
  rw [sUnitCompletion_coe] at hz'
  rw [hz', mul_comm, div_mul_cancel]
private theorem sUnitsToLocalPowers_eq_one_iff {n : ℕ} (hn : 0 < n)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (a : sUnits (K := K) (L := K) S) :
    sUnitsToLocalPowers n S T hST a = 1 ↔
      ∀ v ∈ T, ∃ x : v.adicCompletion K,
        x ^ n = algebraMap K (v.adicCompletion K) (a.val : K) := by
  constructor
  · intro h v hv
    obtain ⟨z, hz⟩ := (localPowerClass_eq_iff v hn _ 1).mp (congrFun h ⟨v, hv⟩)
    exact ⟨z, by simpa using congrArg Units.val hz.symm⟩
  · intro h
    apply funext
    intro v
    obtain ⟨x, hx⟩ := h v.val v.property
    have hx0 : x ≠ 0 := by
      intro hx0
      apply a.val.ne_zero
      apply (algebraMap K (v.val.adicCompletion K)).injective
      simpa [hx0, hn.ne'] using hx.symm
    apply (localPowerClass_eq_iff v.val hn _ 1).mpr
    refine ⟨Units.mk0 x hx0, Units.ext ?_⟩
    simpa using hx.symm
private theorem ker_frobeniusLocalization {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {S : Finset (HeightOneSpectrum (𝓞 K))}
    {L : IntermediateField K (sUnitKummer K p S)} (B : FrobeniusBasis p L S) :
    (sUnitsToLocalPowers p S B.basePrimes B.disjoint_basePrimes.symm).ker =
      (kummerRadicands K p L).comap (sUnits (K := K) (L := K) S).subtype := by
  ext a
  exact (sUnitsToLocalPowers_eq_one_iff (NeZero.pos p) S B.basePrimes
    B.disjoint_basePrimes.symm a).trans (B.isPower_sUnit_iff hζ a).symm
private theorem card_localUnitPowerClasses {n : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (n : 𝓞 K) ∉ v.asIdeal) :
    Nat.card ((v : T) → FinitePlace.unitGroup v.val ⧸
      (powMonoidHom n : FinitePlace.unitGroup v.val →* FinitePlace.unitGroup v.val).range) =
      n ^ T.card := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcard (v : T) : Nat.card (FinitePlace.unitGroup v.val ⧸
      (powMonoidHom n : FinitePlace.unitGroup v.val →* FinitePlace.unitGroup v.val).range) = n := by
    have hnorm : ‖(n : v.val.adicCompletion K)‖ = 1 := by
      simpa using (NumberField.FinitePlace.norm_eq_one_iff_notMem K v.val
        (n : 𝓞 K)).mpr (hT v.val v.property)
    have heq := FinitePlace.card_unitGroup_powerQuotient v.val hn
    rw [(hζ.map_of_injective (algebraMap K (v.val.adicCompletion K)).injective).card_rootsOfUnity,
      hnorm, div_one] at heq
    exact_mod_cast heq
  rw [Nat.card_pi]
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
end SIC.IdeleGroup
namespace SIC
variable {K : Type*} [Field K] [NumberField K]
theorem FrobeniusBasis.sUnitsToLocalPowers_surjective {p : ℕ} [NeZero p]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    {L : IntermediateField K (IdeleGroup.sUnitKummer K p S)}
    (B : FrobeniusBasis p L S) :
    Function.Surjective (IdeleGroup.sUnitsToLocalPowers p S B.basePrimes
      B.disjoint_basePrimes.symm) := by
  let U := (v : B.basePrimes) → FinitePlace.unitGroup v.val ⧸
    (powMonoidHom p : FinitePlace.unitGroup v.val →* FinitePlace.unitGroup v.val).range
  let f : IdeleGroup.sUnits (K := K) (L := K) S →* U :=
    IdeleGroup.sUnitsToLocalPowers p S B.basePrimes B.disjoint_basePrimes.symm
  have hcard : Nat.card U = p ^ B.primes.card := by
    dsimp only [U]
    rw [IdeleGroup.card_localUnitPowerClasses hζ (NeZero.pos p) B.basePrimes
      (fun v hv hpv ↦ Finset.disjoint_left.mp B.disjoint_basePrimes hv (hS v hpv)),
      B.card_basePrimes]
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ (NeZero.ne p)))
  let H := MonoidHom.range (G := IdeleGroup.sUnits (K := K) (L := K) S) (N := U) f
  have hrange : H = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top H).mp
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange
      (G := IdeleGroup.sUnits (K := K) (L := K) S) (H := U) f).toEquiv]
    change Nat.card (_ ⧸ (IdeleGroup.sUnitsToLocalPowers p S B.basePrimes
      B.disjoint_basePrimes.symm).ker) = _
    rw [IdeleGroup.ker_frobeniusLocalization hζ B]
    exact (kummerExtension_finrank_relative hζ (NeZero.pos p)
      (IdeleGroup.sUnits_fg S) L).symm.trans (B.card.symm.trans hcard.symm)
  exact (MonoidHom.range_eq_top (G := IdeleGroup.sUnits (K := K) (L := K) S)
    (N := U) (f := f)).mp hrange
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.InfinitePlace SIC.LiesOverCompat
namespace SIC.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
private def localPowerSubgroup (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
  sSubgroup (K := K) (L := K) S ⊓ ⨅ v : T,
    (powMonoidHom n : (v.val.adicCompletion K)ˣ →* _).range.comap
      (finiteComponent K v.val)
private theorem mem_localPowerSubgroup (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ localPowerSubgroup n S T ↔ x ∈ sSubgroup (K := K) (L := K) S ∧
      ∀ v : T, ∃ y : (v.val.adicCompletion K)ˣ, y ^ n = finiteComponent K v.val x := by
  simp only [localPowerSubgroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply]
private theorem sSubgroup_le_principal_sup_localPower
    (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hlocal : Function.Surjective (sUnitsToLocalPowers n S T hST)) :
    sSubgroup (K := K) (L := K) S ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ localPowerSubgroup n S T := by
  intro x hx
  have hu (v : T) : finiteComponent K v.val x ∈ FinitePlace.unitGroup v.val :=
    (mem_sSubgroup S x).mp hx v.val (by
      simpa only [FinitePlace.below_self] using
        fun hv => Finset.disjoint_left.mp hST hv v.property)
  obtain ⟨a, ha⟩ := sUnitsToLocalPowers_representatives n S T hST hlocal
    (fun v => ⟨finiteComponent K v.val x, hu v⟩)
  let p := NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a.val
  have hp : p ∈ sSubgroup (K := K) (L := K) S := a.property
  have hd : p⁻¹ * x ∈ localPowerSubgroup n S T := by
    apply (mem_localPowerSubgroup n S T _).mpr
    refine ⟨(sSubgroup (K := K) (L := K) S).mul_mem
      ((sSubgroup (K := K) (L := K) S).inv_mem hp) hx, fun v => ?_⟩
    obtain ⟨z, hz⟩ := ha v
    refine ⟨z⁻¹, ?_⟩
    simp only [map_mul, map_inv, p, finiteComponent_unitEmbedding, hz, inv_pow]
    group
  have hp' : p ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K := ⟨a.val, rfl⟩
  simpa only [mul_inv_cancel_left] using
    (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ localPowerSubgroup n S T).mul_mem
      (Subgroup.mem_sup_left hp') (Subgroup.mem_sup_right hd)
private theorem principal_sup_localPower_eq_top
    (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (hlocal : Function.Surjective (sUnitsToLocalPowers n S T hST)) :
    NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ localPowerSubgroup n S T = ⊤ := by
  apply top_unique
  rw [← sSubgroup_sup_principal S hclass]
  exact sup_le (sSubgroup_le_principal_sup_localPower n S T hST hlocal) le_sup_left
open scoped Classical in
private theorem localPowerSubgroup_le_freePowerSubgroup
    (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    localPowerSubgroup n S T ≤ freePowerSubgroup n (S ∪ T) Set.univ (↑S) := by
  classical
  intro x hx
  obtain ⟨hxS, hxT⟩ := (mem_localPowerSubgroup n S T x).1 hx
  apply (mem_freePowerSubgroup n (S ∪ T) Set.univ ↑S x).2
  refine ⟨sSubgroup_mono (L := K) Finset.subset_union_left hxS, ?_, ?_⟩
  · intro v hv
    exact (hv (Set.mem_univ v)).elim
  · intro v hv hvS
    exact hxT ⟨v, (Finset.mem_union.mp hv).resolve_left hvS⟩
open scoped Classical in
theorem exists_pow_eq_of_local {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (hlocal : Function.Surjective (sUnitsToLocalPowers n S T hST))
    (b : Kˣ)
    (hi : ∀ v : InfinitePlace K, ∃ x : v.Completion, x ^ n = algebraMap K _ (b : K))
    (hf : ∀ v ∈ S, ∃ x : v.adicCompletion K, x ^ n = algebraMap K _ (b : K))
    (hu : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S ∪ T →
      v.valuation K (b : K) = 1) :
    ∃ x : K, x ^ n = (b : K) := by
  let B := Subgroup.zpowers b
  have hB : B.FG :=
    (Subgroup.fg_iff _).mpr ⟨{b}, (Subgroup.zpowers_eq_closure b).symm, Set.finite_singleton _⟩
  let M := kummerExtension K n B
  let : FiniteDimensional K M := kummerExtension_finiteDimensional hn hB
  let : NumberField M := NumberField.of_module_finite K M
  let : IsGalois K M := kummerExtension_isGalois hζ hn
  let : IsCyclic Gal(M/K) := kummerExtension_isCyclic_zpowers hζ hn b
  let : NeZero n := ⟨hn.ne'⟩
  have hnorm : localPowerSubgroup n S T ≤ (norm (K := K) (L := M)).range := by
    apply (localPowerSubgroup_le_freePowerSubgroup n S T).trans
    apply freePowerSubgroup_le_range_norm n (S ∪ T) Set.univ (↑S)
      (kummerExtension_finrank_zpowers_dvd hζ hn b)
    · intro v _ w
      apply SIC.InfinitePlace.finrank_eq_one_of_local_roots hζ hn B
        (kummerExtension_adjoin_radicals_eq_top n B) v w.val
      intro c
      exact (Subgroup.zpowers_le.mpr (show b ∈ kummerRadicands K n v.Completion from hi v))
        c.property
    · intro v hv hvS w
      apply FinitePlace.finrank_eq_one_of_local_roots hζ hn B
        (kummerExtension_adjoin_radicals_eq_top n B) v (FinitePlace.PrimeAbove.place v w)
      intro c
      exact (Subgroup.zpowers_le.mpr
        (show b ∈ kummerRadicands K n (v.adicCompletion K) from hf v hvS)) c.property
    · intro v hv w
      apply ramificationIdx_kummerExtension_eq_one B hB v _
        (fun hn => hv (Finset.mem_union_left T (hnS v hn))) (FinitePlace.PrimeAbove.place v w)
      rintro ⟨c, hc⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
      simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, hu v hv, one_zpow]
  have hd : Module.finrank K M = 1 := by
    have htop : NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := M)).range = ⊤ := by
      apply top_unique
      rw [← principal_sup_localPower_eq_top n S T hST hclass hlocal]
      exact sup_le_sup_left hnorm _
    have hfirst := firstInequality (K := K) (L := M)
    rw [htop] at hfirst
    exact Nat.le_antisymm (by simpa using hfirst) (Nat.succ_le_of_lt Module.finrank_pos)
  obtain ⟨r, hr⟩ := exists_root_kummerExtension (B := B) hn ⟨b, Subgroup.mem_zpowers b⟩
  obtain ⟨x, hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).surjective r
  refine ⟨x, (algebraMap K M).injective ?_⟩
  rw [map_pow, hx, hr]
end SIC.IdeleGroup
end
end

section
noncomputable section
open NumberField
namespace SIC.InfinitePlace
private theorem real_pow_mem_of_pos {n : ℕ} (hn : 0 < n) (x : ℝˣ) (hx : 0 < (x : ℝ)) :
    x ∈ (powMonoidHom n : ℝˣ →* ℝˣ).range := by
  let y : ℝ := (x : ℝ) ^ (n : ℝ)⁻¹
  refine ⟨Units.mk0 y (Real.rpow_pos_of_pos hx _).ne', Units.ext ?_⟩
  exact Real.rpow_inv_natCast_pow hx.le hn.ne'
private theorem real_pow_range_even {n : ℕ} (hn : 0 < n) (heven : Even n) (x : ℝˣ) :
    x ∈ (powMonoidHom n : ℝˣ →* ℝˣ).range ↔ 0 < (x : ℝ) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact heven.pow_pos y.ne_zero
  · exact real_pow_mem_of_pos hn x
private theorem real_power_index {n : ℕ} (hn : 0 < n) :
    (powMonoidHom n : ℝˣ →* ℝˣ).range.index = if Even n then 2 else 1 := by
  split_ifs with heven
  · have hpos : (powMonoidHom n : ℝˣ →* ℝˣ).range = Units.posSubgroup ℝ := by
      ext x
      exact real_pow_range_even hn heven x
    rw [hpos]
    exact Units.index_posSubgroup ℝ
  · apply Subgroup.index_eq_one.mpr
    apply MonoidHom.range_eq_top_of_surjective
    intro x
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx
    · have hneg : 0 < ((-x : ℝˣ) : ℝ) := neg_pos.mpr hx
      obtain ⟨y, hy⟩ := real_pow_mem_of_pos hn (-x) hneg
      refine ⟨-y, ?_⟩
      change (-y) ^ n = x
      rw [(Nat.not_even_iff_odd.mp heven).neg_pow, show y ^ n = -x from hy, neg_neg]
    · exact real_pow_mem_of_pos hn x hx
private theorem real_roots_card {n : ℕ} (hn : 0 < n) :
    Nat.card (rootsOfUnity n ℝ) = if Even n then 2 else 1 := by
  split_ifs with heven
  · have heq : rootsOfUnity n ℝ = rootsOfUnity 2 ℝ := by
      ext x
      simp only [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
        pow_eq_one_iff_of_ne_zero hn.ne', pow_eq_one_iff_of_ne_zero (by decide : 2 ≠ 0),
        heven, even_two, and_true]
    rw [heq]
    exact (IsPrimitiveRoot.neg_one (R := ℝ) 0 (by decide)).card_rootsOfUnity
  · have heq : rootsOfUnity n ℝ = ⊥ := by
      ext x
      simp only [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
        pow_eq_one_iff_of_ne_zero hn.ne', heven, and_false, or_false, Subgroup.mem_bot]
    rw [heq]
    exact Nat.card_unique
private theorem complex_power_index {n : ℕ} (hn : 0 < n) :
    (powMonoidHom n : ℂˣ →* ℂˣ).range.index = 1 := by
  apply Subgroup.index_eq_one.mpr
  apply MonoidHom.range_eq_top_of_surjective
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
  have hy0 : y ≠ 0 := by
    intro h
    simp only [h, zero_pow hn.ne'] at hy
    exact x.ne_zero hy.symm
  exact ⟨Units.mk0 y hy0, Units.ext hy⟩
variable {K : Type*} [Field K]
theorem card_units_powerQuotient (v : NumberField.InfinitePlace K)
    {n : ℕ} (hn : 0 < n) :
    (Nat.card (v.Completionˣ ⧸
      (powMonoidHom n : v.Completionˣ →* v.Completionˣ).range) : ℝ) =
      n * Nat.card (rootsOfUnity n v.Completion) / (n : ℝ) ^ v.mult := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change ((powMonoidHom n : v.Completionˣ →* v.Completionˣ).range.index : ℝ) = _
  rcases v.isReal_or_isComplex with hv | hv
  · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv
    have hi := Subgroup.index_map_equiv
      (powMonoidHom n : v.Completionˣ →* v.Completionˣ).range (Units.mapEquiv e.toMulEquiv)
    rw [MulEquiv.map_range_powMonoidHom] at hi
    rw [← hi, real_power_index hn,
      Nat.card_congr (e.toMulEquiv.restrictRootsOfUnity n).toEquiv,
      real_roots_card hn, hv.mult_eq_one, pow_one]
    apply (eq_div_iff hnR).2
    ring
  · let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
    have hi := Subgroup.index_map_equiv
      (powMonoidHom n : v.Completionˣ →* v.Completionˣ).range (Units.mapEquiv e.toMulEquiv)
    rw [MulEquiv.map_range_powMonoidHom] at hi
    rw [← hi, complex_power_index hn,
      Nat.card_congr (e.toMulEquiv.restrictRootsOfUnity n).toEquiv,
      Complex.card_rootsOfUnity, hv.mult_eq_two]
    norm_num only [Nat.cast_one]
    apply (eq_div_iff (pow_ne_zero 2 hnR)).2
    ring
end SIC.InfinitePlace
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.InfinitePlace SIC.LiesOverCompat
namespace SIC.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical in
private theorem selectedComponents_sSubgroup_surjective (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective ((selectedComponents S).comp
      (sSubgroup (K := K) (L := K) (S ∪ T)).subtype) := by
  intro x
  refine ⟨⟨selectedSection S x, ?_⟩, selectedComponents_section S x⟩
  apply (mem_sSubgroup _ _).2
  intro v hv
  rw [finiteComponent_selectedSection_of_notMem]
  · exact (FinitePlace.unitGroup v).one_mem
  · intro hs
    exact hv (by simpa only [FinitePlace.below_self] using Finset.mem_union_left T hs)
open scoped Classical in
private theorem relIndex_powerSubgroup_eq_prod (n : ℕ)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (powerSubgroup n S T).relIndex (sSubgroup (K := K) (L := K) (S ∪ T)) =
      (∏ v : InfinitePlace K, (powMonoidHom n : v.Completionˣ →* v.Completionˣ).range.index) *
      ∏ v : S, (powMonoidHom n : (v.1.adicCompletion K)ˣ →*
        (v.1.adicCompletion K)ˣ).range.index := by
  rw [powerSubgroup, Subgroup.inf_relIndex_left]
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_comap,
    Subgroup.index_comap_of_surjective _ (selectedComponents_sSubgroup_surjective S T)]
  have hp : (powMonoidHom n : InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ) →*
      InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ)).range =
      (powMonoidHom (α := InfiniteLocalIdele K) n).range.prod
        (powMonoidHom (α := ∀ v : S, (v.1.adicCompletion K)ˣ) n).range :=
    MonoidHom.range_prodMap (powMonoidHom (α := InfiniteLocalIdele K) n)
      (powMonoidHom (α := ∀ v : S, (v.1.adicCompletion K)ˣ) n)
  rw [hp, Subgroup.index_prod]
  simp only [Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.mulEquivPiModRangePowMonoidHom
      (fun v : InfinitePlace K => v.Completionˣ) n).toEquiv,
    Nat.card_congr (QuotientGroup.mulEquivPiModRangePowMonoidHom
      (fun v : S => (v.1.adicCompletion K)ˣ) n).toEquiv, Nat.card_pi]
private theorem prod_local_norm_natCast {n : ℕ} (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (∏ v : InfinitePlace K, (n : ℝ) ^ v.mult) *
      (∏ v ∈ S, ‖(n : v.adicCompletion K)‖) = 1 := by
  have h := NumberField.prod_abs_eq_one (K := K) (x := (n : K))
    (Nat.cast_ne_zero.mpr hn.ne')
  simp only [InfinitePlace.map_natCast] at h
  rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply, map_natCast] at h
  rw [finprod_eq_prod_of_mulSupport_subset _ ?_] at h
  · exact h
  · intro v hv
    apply hS v
    by_contra hvn
    apply hv
    simpa only [map_natCast] using
      (NumberField.FinitePlace.norm_eq_one_iff_notMem K v (n : 𝓞 K)).2 hvn
open scoped Classical in
theorem relIndex_powerSubgroup {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (powerSubgroup n S T).relIndex (sSubgroup (K := K) (L := K) (S ∪ T)) =
      n ^ (2 * (S.card + Nat.card (InfinitePlace K))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hi (v : InfinitePlace K) :
      ((powMonoidHom n : v.Completionˣ →* v.Completionˣ).range.index : ℝ) =
        (n : ℝ) * n / (n : ℝ) ^ v.mult := by
    change (Nat.card (v.Completionˣ ⧸ (powMonoidHom n).range) : ℝ) = _
    rw [SIC.InfinitePlace.card_units_powerQuotient v hn,
      (hζ.map_of_injective (algebraMap K v.Completion).injective).card_rootsOfUnity]
  have hf (v : S) :
      ((powMonoidHom n : (v.1.adicCompletion K)ˣ →* (v.1.adicCompletion K)ˣ).range.index : ℝ) =
        (n : ℝ) * n / ‖(n : v.1.adicCompletion K)‖ := by
    change (Nat.card ((v.1.adicCompletion K)ˣ ⧸ (powMonoidHom n).range) : ℝ) = _
    rw [FinitePlace.card_units_powerQuotient v.1 hn,
      (hζ.map_of_injective (algebraMap K (v.1.adicCompletion K)).injective).card_rootsOfUnity]
  rw [relIndex_powerSubgroup_eq_prod]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_prod]
  simp_rw [hi, hf, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [div_mul_div_comm, Finset.prod_coe_sort S (fun v => ‖(n : v.adicCompletion K)‖),
    prod_local_norm_natCast hn S hS, div_one,
    ← pow_add, ← pow_two, ← pow_mul, Nat.card_eq_fintype_card, Nat.add_comm]
open scoped Classical in
theorem powerSubgroup_comap_sUnits {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (hlocal : Function.Surjective (sUnitsToLocalPowers n S T hST)) :
    (powerSubgroup n S T).comap
        ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K).comp
          (sUnits (K := K) (L := K) (S ∪ T)).subtype) =
      (powMonoidHom n : sUnits (K := K) (L := K) (S ∪ T) →*
        sUnits (K := K) (L := K) (S ∪ T)).range := by
  ext a
  constructor
  · intro ha
    have hpow := (mem_powerSubgroup n S T
      (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a.val)).mp ha
    obtain ⟨x, hx⟩ := exists_pow_eq_of_local hζ hn S T hST hnS hclass hlocal a.val
      (fun v => by
        obtain ⟨y, hy⟩ := hpow.2.1 v
        exact ⟨y.val, by simpa only [Units.val_pow_eq_pow_val, infiniteComponent_unitEmbedding,
          Units.coe_map, MonoidHom.coe_coe] using congrArg Units.val hy⟩)
      (fun v hv => by
        obtain ⟨y, hy⟩ := hpow.2.2 v hv
        exact ⟨y.val, by simpa only [Units.val_pow_eq_pow_val, finiteComponent_unitEmbedding,
          Units.coe_map, MonoidHom.coe_coe] using congrArg Units.val hy⟩)
      (fun v hv => sUnits_valuation_eq_one (S ∪ T) a v (by simpa using hv))
    rw [← sUnits_power_comap (S ∪ T) hn.ne']
    refine ⟨Units.mk0 x ((pow_ne_zero_iff hn.ne').mp (by rw [hx]; exact a.val.ne_zero)), ?_⟩
    exact Units.ext hx
  · rintro ⟨b, rfl⟩
    change NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (b.val ^ n) ∈ powerSubgroup n S T
    rw [map_pow]
    exact pow_mem_powerSubgroup n S T b.property
open scoped Classical in
theorem relIndex_powerSubgroup_principal {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (hlocal : Function.Surjective (sUnitsToLocalPowers n S T hST)) :
    ((powerSubgroup n S T).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)).relIndex
      (sUnits (K := K) (L := K) (S ∪ T)) =
        n ^ ((S ∪ T).card + Nat.card (InfinitePlace K)) := by
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_comap,
    powerSubgroup_comap_sUnits hζ hn S T hST hnS hclass hlocal, Subgroup.index_eq_card,
    card_sUnits_powerQuotient hζ hn]
theorem index_powerSubgroup_sup_principal_mul {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (hlocal : Function.Surjective (sUnitsToLocalPowers n S T hST)) :
    (powerSubgroup n S T ⊔ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).index *
        n ^ T.card = n ^ (S.card + Nat.card (InfinitePlace K)) := by
  classical
  let A := sSubgroup (K := K) (L := K) (S ∪ T)
  let E := powerSubgroup n S T
  let C := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  have hcover : A ⊔ C = ⊤ := by
    apply top_unique
    rw [← sSubgroup_sup_principal S hclass]
    exact sup_le_sup_right (sSubgroup_mono (L := K) Finset.subset_union_left) _
  have hprincipal : (E ⊓ C).relIndex (A ⊓ C) =
      n ^ ((S ∪ T).card + Nat.card (InfinitePlace K)) := by
    change (E ⊓ (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K).range).relIndex
      (A ⊓ (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K).range) = _
    rw [SIC.Subgroup.relIndex_inf_range]
    exact relIndex_powerSubgroup_principal hζ hn S T hST hnS hclass hlocal
  have hidx := SIC.Subgroup.relIndex_sup_mul_inf A E C (powerSubgroup_le_sSubgroup n S T)
  rw [hcover, Subgroup.relIndex_top_right, hprincipal,
    relIndex_powerSubgroup hζ hn S T hnS] at hidx
  have hcancel : (E ⊔ C).index * n ^ T.card *
      n ^ (S.card + Nat.card (InfinitePlace K)) =
      n ^ (S.card + Nat.card (InfinitePlace K)) *
        n ^ (S.card + Nat.card (InfinitePlace K)) := by
    calc
      _ = (E ⊔ C).index * n ^ ((S ∪ T).card + Nat.card (InfinitePlace K)) := by
        have hexp : T.card + (S.card + Nat.card (InfinitePlace K)) =
            S.card + T.card + Nat.card (InfinitePlace K) := by omega
        rw [Finset.card_union_of_disjoint hST, mul_assoc, ← pow_add, hexp]
      _ = n ^ (2 * (S.card + Nat.card (InfinitePlace K))) := hidx
      _ = _ := by rw [two_mul, pow_add]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hn _) hcancel
theorem index_powerSubgroup_sup_principal {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S)) :
    (powerSubgroup n S ∅ ⊔ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).index =
      n ^ (S.card + Nat.card (InfinitePlace K)) := by
  classical
  simpa using index_powerSubgroup_sup_principal_mul hζ hn S ∅
    (Finset.disjoint_empty_right S) hnS hclass
          (fun _ => ⟨1, Subsingleton.elim _ _⟩)
end SIC.IdeleGroup
end
end
