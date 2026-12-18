import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Frobenius
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P044
import Conjectures.QuantumProblems.SicAllDimensions.P052
import Conjectures.QuantumProblems.SicAllDimensions.P054
import Conjectures.QuantumProblems.SicAllDimensions.P057
import Conjectures.QuantumProblems.SicAllDimensions.P059

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.LiesOverCompat SIC.FinitePlace SIC.InfinitePlace
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
private def chosenInfinite
    (wi : ∀ v : InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v)
    (v : InfinitePlace K) :
    {w : InfinitePlace L // InfinitePlace.below (K := K) w = v} := by
  refine ⟨(wi v).1, ?_⟩
  exact InfinitePlace.below_eq_of_liesOver v (wi v).1
omit [NumberField K] [NumberField L] in
private theorem chosenInfinite_transitive [IsGalois K L]
    (wi : ∀ v : InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v)
    (v : InfinitePlace K) (y : InfinitePlace L)
    (hy : InfinitePlace.below (K := K) y = v) :
    ∃ σ : L ≃ₐ[K] L, σ • (chosenInfinite (L := L) wi v).1 = y := by
  let : y.LiesOver v := by rw [← hy]; infer_instance
  exact InfinitePlace.exists_smul_eq v (wi v).1 y
private theorem herbrandQuotient_infinitePermutation [IsGalois K L]
    (wi : ∀ v : InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v) :
    Representation.herbrandQuotient
      (SIC.Representation.permutation (k := ℤ) (G := L ≃ₐ[K] L) (X := InfinitePlace L)) =
      ∏ v : InfinitePlace K,
        (Module.finrank v.Completion (wi v).1.Completion : ℚ) := by
  classical
  calc
    _ = ∏ v : InfinitePlace K,
        (Nat.card (MulAction.stabilizer (L ≃ₐ[K] L)
          (chosenInfinite (L := L) wi v).1) : ℚ) := by
      exact Representation.herbrandQuotient_permutation_grouped
        (InfinitePlace.below (K := K)) (InfinitePlace.below_smul (L := L))
        (chosenInfinite (L := L) wi) (chosenInfinite_transitive (L := L) wi)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      exact_mod_cast (InfinitePlace.finrank_eq_card_stabilizer v (wi v).1).symm
private theorem hasHerbrandQuotient_infinitePermutation [IsGalois K L] :
    Representation.HasHerbrandQuotient
      (SIC.Representation.permutation (k := ℤ) (G := L ≃ₐ[K] L)
        (X := InfinitePlace L)) := by
  classical
  let wi : ∀ v : InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v :=
    fun _ => Classical.choice inferInstance
  exact Representation.hasHerbrandQuotient_permutation_grouped
    (InfinitePlace.below (K := K)) (InfinitePlace.below_smul (L := L))
    (chosenInfinite (L := L) wi) (chosenInfinite_transitive (L := L) wi)
private theorem herbrandQuotient_augmentedLog_eq_permutation [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    Representation.herbrandQuotient
      ((ordinaryUnitsRep (K := K) (L := L)).prod
        (Representation.trivial ℤ (L ≃ₐ[K] L) ℤ)) =
      Representation.herbrandQuotient
        (SIC.Representation.permutation (k := ℤ) (G := L ≃ₐ[K] L)
          (X := InfinitePlace L)) := by
  classical
  let A := augmentedLog (K := K) (L := L)
  let M := A.range
  have hdisc : DiscreteTopology M.toSubmodule := by
    change DiscreteTopology (LinearMap.range (augmentedLog (K := K) (L := L)).toLinearMap)
    infer_instance
  have hz : IsZLattice ℝ M.toSubmodule := by
    change IsZLattice ℝ (LinearMap.range (augmentedLog (K := K) (L := L)).toLinearMap)
    infer_instance
  let F := Representation.IntertwiningMap.rangeRestrict A
  have hker : Finite (LinearMap.ker F.toLinearMap) := by
    rw [show F.toLinearMap.ker = A.toLinearMap.ker from
      A.toLinearMap.ker_rangeRestrict]
    infer_instance
  have hcoker : Finite (M.toSubmodule ⧸ F.toLinearMap.range) := by
    rw [LinearMap.range_eq_top.mpr (Representation.IntertwiningMap.rangeRestrict_surjective A)]
    infer_instance
  exact (Representation.herbrandQuotient_eq_of_finite_ker_coker F hker hcoker).trans
    (Representation.herbrandQuotient_eq_permutation_of_isZLattice M)
theorem hasHerbrandQuotient_ordinaryUnits [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    Representation.HasHerbrandQuotient (ordinaryUnitsRep (K := K) (L := L)) := by
  have hn : Representation.herbrandQuotient
      ((ordinaryUnitsRep (K := K) (L := L)).prod
        (Representation.trivial ℤ (L ≃ₐ[K] L) ℤ)) ≠ 0 := by
    rw [herbrandQuotient_augmentedLog_eq_permutation (L := L),
      ← Representation.hasHerbrandQuotient_iff_ne_zero]
    exact hasHerbrandQuotient_infinitePermutation (L := L)
  rw [Representation.herbrandQuotient_prod, Representation.herbrandQuotient_trivial] at hn
  exact (Representation.hasHerbrandQuotient_iff_ne_zero _).2 (mul_ne_zero_iff.mp hn).1
theorem herbrandQuotient_ordinaryUnits [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (wi : ∀ v : InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v) :
    (Module.finrank K L : ℚ) *
      Representation.herbrandQuotient (ordinaryUnitsRep (K := K) (L := L)) =
      ∏ v : InfinitePlace K,
        (Module.finrank v.Completion (wi v).1.Completion : ℚ) := by
  classical
  calc
    _ = (Fintype.card (L ≃ₐ[K] L) : ℚ) *
        Representation.herbrandQuotient (ordinaryUnitsRep (K := K) (L := L)) := by
      rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
    _ = Representation.herbrandQuotient
        ((ordinaryUnitsRep (K := K) (L := L)).prod
          (Representation.trivial ℤ (L ≃ₐ[K] L) ℤ)) := by
      rw [← Representation.herbrandQuotient_trivial (G := L ≃ₐ[K] L),
        mul_comm, ← Representation.herbrandQuotient_prod]
    _ = Representation.herbrandQuotient
        (SIC.Representation.permutation (k := ℤ) (G := L ≃ₐ[K] L)
          (X := InfinitePlace L)) := herbrandQuotient_augmentedLog_eq_permutation (L := L)
    _ = _ := herbrandQuotient_infinitePermutation (L := L) wi
end SIC.IdeleGroup
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField WithZero SIC.FinitePlace
namespace SIC
namespace FinitePlace
section Galois
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  [IsGalois K L]
theorem smul_mem_unitGroup (σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
    {x : (w.adicCompletion L)ˣ} (hx : x ∈ unitGroup w) : σ • x ∈ unitGroup w := by
  rw [mem_unitGroup_iff_valued] at hx ⊢
  change Valued.v (σ (x : w.adicCompletion L)) = 1
  rw [valued_algEquiv_apply v w σ]
  exact hx
theorem unitsValuation_smul (σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
    (x : (w.adicCompletion L)ˣ) : unitsValuation w (σ • x) = unitsValuation w x := by
  apply WithZero.coe_injective
  simp only [coe_unitsValuation]
  change Valued.v (σ (x : w.adicCompletion L)) = Valued.v (x : w.adicCompletion L)
  exact valued_algEquiv_apply v w σ _
def unitGroupSubrep :
    Subrepresentation (Representation.ofMulDistribMulAction
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) (w.adicCompletion L)ˣ) :=
  Representation.subgroupSubrep (unitGroup w) fun σ _ hx ↦ smul_mem_unitGroup v w σ hx
@[simp]
theorem mem_unitGroupSubrep (x : Additive (w.adicCompletion L)ˣ) :
    x ∈ unitGroupSubrep v w ↔ x.toMul ∈ unitGroup w := by
  exact Representation.mem_subgroupSubrep x
def unitsValuationHom :
    (Representation.ofMulDistribMulAction
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
        (w.adicCompletion L)ˣ).IntertwiningMap
      (Representation.trivial ℤ
        (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) ℤ) where
  toFun x := Multiplicative.toAdd (unitsValuation w x.toMul)
  map_add' x y := by
    simp only [toMul_add, map_mul, toAdd_mul]
  map_smul' n x := by
    simp only [toMul_zsmul, map_zpow, toAdd_zpow, RingHom.id_apply]
  isIntertwining' σ := by
    ext x
    simp only [LinearMap.comp_apply, Representation.ofMulDistribMulAction_apply_apply,
      Representation.trivial_apply]
    exact congrArg Multiplicative.toAdd (unitsValuation_smul v w σ x.toMul)
@[simp]
theorem unitsValuationHom_apply (x : Additive (w.adicCompletion L)ˣ) :
    unitsValuationHom v w x = Multiplicative.toAdd (unitsValuation w x.toMul) := by
  rfl
theorem unitsValuationHom_surjective : Function.Surjective (unitsValuationHom v w) := by
  intro n
  obtain ⟨x, hx⟩ := unitsValuation_surjective w (Multiplicative.ofAdd n)
  refine ⟨Additive.ofMul x, ?_⟩
  change (unitsValuation w x).toAdd = n
  rw [hx]
  rfl
theorem exact_unitGroupSubrep_unitsValuationHom :
    Function.Exact (Representation.Subrepresentation.subtype (unitGroupSubrep v w))
      (unitsValuationHom v w) := by
  intro x
  have hker : unitsValuationHom v w x = 0 ↔ x ∈ unitGroupSubrep v w := by
    rw [unitsValuationHom_apply, mem_unitGroupSubrep]
    change (unitsValuation w x.toMul).toAdd = (1 : Multiplicative ℤ).toAdd ↔
      x.toMul ∈ unitGroup w
    exact (Multiplicative.toAdd.injective.eq_iff).trans (unitsValuation_eq_one_iff w)
  rw [hker]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property
end Galois
end FinitePlace
end SIC
end
end

section
noncomputable section
namespace SIC
namespace Representation
variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
structure IsCompleteFiltration (F : ℕ → Subgroup M) : Prop where
  antitone : Antitone F
  iInf_eq_bot : ⨅ i, F i = ⊥
  exists_prod : ∀ x : ℕ → M, (∀ i, x i ∈ F i) →
    ∃ y, ∀ n, y / ∏ i ∈ Finset.range n, x i ∈ F n
theorem IsCompleteFiltration.of_isCompact [TopologicalSpace M] [ContinuousMul M]
    {F : ℕ → Subgroup M} (hanti : Antitone F)
    (hclosed : ∀ n, IsClosed (F n : Set M)) (hcompact : IsCompact (F 0 : Set M))
    (hsep : ⨅ n, F n = ⊥) : IsCompleteFiltration F := by
  refine ⟨hanti, hsep, ?_⟩
  intro x hx
  let p : ℕ → M := fun n => ∏ i ∈ Finset.range n, x i
  have hp : ∀ n, p n ∈ F 0 := by
    intro n
    apply Subgroup.prod_mem
    intro i hi
    exact hanti (Nat.zero_le i) (hx i)
  let s : ℕ → Set M := fun n => {y | y / p n ∈ F n}
  have hsclosed : ∀ n, IsClosed (s n) := by
    intro n
    have hset : s n = (fun y : M => y * (p n)⁻¹) ⁻¹' (F n : Set M) := by
      ext y
      simp [s, div_eq_mul_inv]
    rw [hset]
    exact (hclosed n).preimage (continuous_mul_const (p n)⁻¹)
  have hsnonempty : ∀ n, (s n).Nonempty := by
    intro n
    exact ⟨p n, by simp [s]⟩
  have hsnested : ∀ n, s (n + 1) ⊆ s n := by
    intro n y hy
    change y / p n ∈ F n
    have hpnext : p (n + 1) = p n * x n := by simp [p, Finset.prod_range_succ]
    have hy' : y / p (n + 1) ∈ F (n + 1) := hy
    have hyle : y / p (n + 1) ∈ F n := hanti (Nat.le_succ n) hy'
    have hxn : x n ∈ F n := hx n
    convert (F n).mul_mem hyle hxn using 1
    rw [hpnext]
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm]
  have hs0 : s 0 = (F 0 : Set M) := by
    ext y
    simp [s, p]
  have hscompact : IsCompact (s 0) := hs0 ▸ hcompact
  obtain ⟨y, hy⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      hsnested hsnonempty hscompact hsclosed
  exact ⟨y, fun n => Set.mem_iInter.mp hy n⟩
variable [Fintype G]
private theorem eq_of_div_mem_all {F : ℕ → Subgroup M} (hF : IsCompleteFiltration F)
    {a b : M} (h : ∀ n, a / b ∈ F n) : a = b := by
  have hab : a / b ∈ ⨅ n, F n := Subgroup.mem_iInf.mpr h
  rw [hF.iInf_eq_bot] at hab
  exact div_eq_one.mp (Subgroup.mem_bot.mp hab)
private theorem mulNorm_mem_filtration {F : ℕ → Subgroup M}
    (hstable : ∀ i (g : G), ∀ x ∈ F i, g • x ∈ F i)
    (i : ℕ) {x : M} (hx : x ∈ F i) : mulNorm G M x ∈ F i := by
  rw [mulNorm_apply]
  exact (F i).prod_mem (fun g _ => hstable i g x hx)
private theorem prod_smul_div_prod_range (y : ℕ → G → M) (n : ℕ) :
    (∏ g, g • (∏ i ∈ Finset.range n, y i g) / (∏ i ∈ Finset.range n, y i g)) =
      ∏ i ∈ Finset.range n, ∏ g, g • y i g / y i g := by
  simp_rw [Finset.smul_prod', ← Finset.prod_div_distrib]
  exact Finset.prod_comm
private theorem prod_smul_div_limit_mem {F : ℕ → Subgroup M}
    (hstable : ∀ i (g : G), ∀ x ∈ F i, g • x ∈ F i)
    (y : ℕ → G → M) (Y : G → M)
    (hY : ∀ g n, Y g / ∏ i ∈ Finset.range n, y i g ∈ F n) (n : ℕ) :
    (∏ g, g • Y g / Y g) /
      (∏ g, g • (∏ i ∈ Finset.range n, y i g) /
        (∏ i ∈ Finset.range n, y i g)) ∈ F n := by
  rw [← Finset.prod_div_distrib]
  apply (F n).prod_mem
  intro g _
  have hp := hY g n
  have hgp := hstable n g _ hp
  have hterm : (g • Y g / Y g) /
      (g • (∏ i ∈ Finset.range n, y i g) /
        (∏ i ∈ Finset.range n, y i g)) =
      (g • (Y g / ∏ i ∈ Finset.range n, y i g)) /
        (Y g / ∏ i ∈ Finset.range n, y i g) := by
    rw [smul_div']
    simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  rw [hterm]
  exact (F n).div_mem hgp hp
theorem exists_mulNorm_eq_of_isCompleteFiltration {F : ℕ → Subgroup M}
    (hF : IsCompleteFiltration F) (hstable : ∀ i (g : G), ∀ x ∈ F i, g • x ∈ F i)
    (hstep : ∀ i, ∀ x ∈ F i, (∀ g : G, g • x = x) →
      ∃ y ∈ F i, x / mulNorm G M y ∈ F (i + 1))
    {x : M} (hx : x ∈ F 0) (hfix : ∀ g : G, g • x = x) :
    ∃ y ∈ F 0, mulNorm G M y = x := by
  let S (i : ℕ) := {z : M // z ∈ F i ∧ ∀ g : G, g • z = z}
  let step (i : ℕ) (z : S i) :
      {y : M // y ∈ F i ∧ z.1 / mulNorm G M y ∈ F (i + 1)} :=
    ⟨Classical.choose (hstep i z.1 z.2.1 z.2.2),
      Classical.choose_spec (hstep i z.1 z.2.1 z.2.2)⟩
  let next (i : ℕ) (z : S i) : S (i + 1) :=
    ⟨z.1 / mulNorm G M (step i z).1, (step i z).2.2, by
      intro g
      rw [smul_div', z.2.2 g, smul_mulNorm]⟩
  let z : (i : ℕ) → S i := Nat.rec ⟨x, hx, hfix⟩ (fun i zi => next i zi)
  let y (i : ℕ) : M := (step i (z i)).1
  have hy (i : ℕ) : y i ∈ F i := (step i (z i)).2.1
  have hzsucc (i : ℕ) : (z (i + 1)).1 = (z i).1 / mulNorm G M (y i) := rfl
  have hprefix (n : ℕ) :
      (z n).1 = x / mulNorm G M (∏ i ∈ Finset.range n, y i) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [hzsucc, ih, Finset.prod_range_succ, map_mul]
      simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
      ac_rfl
  obtain ⟨Y, hY⟩ := hF.exists_prod y hy
  have hY0 : Y ∈ F 0 := by simpa using hY 0
  refine ⟨Y, hY0, ?_⟩
  apply (eq_of_div_mem_all hF ?_).symm
  intro n
  have hres : x / mulNorm G M (∏ i ∈ Finset.range n, y i) ∈ F n := by
    rw [← hprefix n]
    exact (z n).2.1
  have htail : mulNorm G M (Y / ∏ i ∈ Finset.range n, y i) ∈ F n :=
    mulNorm_mem_filtration hstable n (hY n)
  have heq : x / mulNorm G M Y =
      (x / mulNorm G M (∏ i ∈ Finset.range n, y i)) /
        mulNorm G M (Y / ∏ i ∈ Finset.range n, y i) := by
    rw [map_div]
    exact (div_div_div_cancel_right x (mulNorm G M Y)
      (mulNorm G M (∏ i ∈ Finset.range n, y i))).symm
  rw [heq]
  exact (F n).div_mem hres htail
private theorem exists_prod_smul_div_corrections {F : ℕ → Subgroup M}
    (hstep : ∀ i, ∀ x ∈ F i, mulNorm G M x = 1 →
      ∃ y : G → M, (∀ g, y g ∈ F i) ∧ x / ∏ g, g • y g / y g ∈ F (i + 1))
    {x : M} (hx : x ∈ F 0) (hnorm : mulNorm G M x = 1) :
    ∃ y : ℕ → G → M, (∀ i g, y i g ∈ F i) ∧
      ∀ n, x / ∏ i ∈ Finset.range n, ∏ g, g • y i g / y i g ∈ F n := by
  let S (i : ℕ) := {z : M // z ∈ F i ∧ mulNorm G M z = 1}
  let step (i : ℕ) (z : S i) :
      {y : G → M // (∀ g, y g ∈ F i) ∧
        z.1 / ∏ g, g • y g / y g ∈ F (i + 1)} :=
    ⟨Classical.choose (hstep i z.1 z.2.1 z.2.2),
      Classical.choose_spec (hstep i z.1 z.2.1 z.2.2)⟩
  let next (i : ℕ) (z : S i) : S (i + 1) :=
    ⟨z.1 / ∏ g, g • (step i z).1 g / (step i z).1 g, (step i z).2.2, by
      rw [map_div, z.2.2, mulNorm_prod_smul_div]
      simp⟩
  let z : (i : ℕ) → S i := Nat.rec ⟨x, hx, hnorm⟩ (fun i zi => next i zi)
  let y (i : ℕ) : G → M := (step i (z i)).1
  let b (i : ℕ) : M := ∏ g, g • y i g / y i g
  have hy (i : ℕ) (g : G) : y i g ∈ F i := (step i (z i)).2.1 g
  have hzsucc (i : ℕ) : (z (i + 1)).1 = (z i).1 / b i := rfl
  have hprefix (n : ℕ) : (z n).1 = x / ∏ i ∈ Finset.range n, b i := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [hzsucc, ih, Finset.prod_range_succ]
      simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
      ac_rfl
  refine ⟨y, hy, ?_⟩
  intro n
  change x / ∏ i ∈ Finset.range n, b i ∈ F n
  rw [← hprefix n]
  exact (z n).2.1
theorem exists_prod_smul_div_eq_of_isCompleteFiltration {F : ℕ → Subgroup M}
    (hF : IsCompleteFiltration F) (hstable : ∀ i (g : G), ∀ x ∈ F i, g • x ∈ F i)
    (hstep : ∀ i, ∀ x ∈ F i, mulNorm G M x = 1 →
      ∃ y : G → M, (∀ g, y g ∈ F i) ∧ x / ∏ g, g • y g / y g ∈ F (i + 1))
    {x : M} (hx : x ∈ F 0) (hnorm : mulNorm G M x = 1) :
    ∃ y : G → M, (∀ g, y g ∈ F 0) ∧ x = ∏ g, g • y g / y g := by
  obtain ⟨y, hy, hcorrect⟩ := exists_prod_smul_div_corrections hstep hx hnorm
  have hlimit (g : G) :
      ∃ Y : M, ∀ n, Y / ∏ i ∈ Finset.range n, y i g ∈ F n :=
    hF.exists_prod (fun i => y i g) (fun i => hy i g)
  choose Y hY using hlimit
  have hY0 (g : G) : Y g ∈ F 0 := by simpa using hY g 0
  let B : M := ∏ g, g • Y g / Y g
  let P (n : ℕ) : M :=
    ∏ g, g • (∏ i ∈ Finset.range n, y i g) / (∏ i ∈ Finset.range n, y i g)
  refine ⟨Y, hY0, ?_⟩
  apply eq_of_div_mem_all hF
  intro n
  change x / B ∈ F n
  have hres : x / P n ∈ F n := by
    dsimp [P]
    rw [prod_smul_div_prod_range]
    exact hcorrect n
  have htail : B / P n ∈ F n := prod_smul_div_limit_mem hstable y Y hY n
  have heq : x / B = (x / P n) / (B / P n) :=
    (div_div_div_cancel_right x B (P n)).symm
  rw [heq]
  exact (F n).div_mem hres htail
theorem subsingleton_tateZero_of_isCompleteFiltration {F : ℕ → Subgroup M}
    (hF : IsCompleteFiltration F) (hstable : ∀ i (g : G), ∀ x ∈ F i, g • x ∈ F i)
    (hstep : ∀ i, ∀ x ∈ F i, (∀ g : G, g • x = x) →
      ∃ y ∈ F i, x / mulNorm G M y ∈ F (i + 1)) :
    Subsingleton (TateZero (subgroupSubrep (F 0) (hstable 0)).toRepresentation) := by
  exact (subsingleton_tateZero_subgroupSubrep_iff (F 0) (hstable 0)).2
    (fun x hx hfix => exists_mulNorm_eq_of_isCompleteFiltration hF hstable hstep hx hfix)
theorem subsingleton_tateNegOne_of_isCompleteFiltration {F : ℕ → Subgroup M}
    (hF : IsCompleteFiltration F) (hstable : ∀ i (g : G), ∀ x ∈ F i, g • x ∈ F i)
    (hstep : ∀ i, ∀ x ∈ F i, mulNorm G M x = 1 →
      ∃ y : G → M, (∀ g, y g ∈ F i) ∧ x / ∏ g, g • y g / y g ∈ F (i + 1)) :
    Subsingleton (TateNegOne (subgroupSubrep (F 0) (hstable 0)).toRepresentation) := by
  exact (subsingleton_tateNegOne_subgroupSubrep_iff (F 0) (hstable 0)).2
    (fun x hx hnorm => exists_prod_smul_div_eq_of_isCompleteFiltration hF hstable hstep hx hnorm)
end Representation
end SIC
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField WithZero SIC.FinitePlace
namespace SIC
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  [IsGalois K L]
private abbrev localBase := v.adicCompletion K
private abbrev localExtension := w.adicCompletion L
private abbrev localGalois := localExtension w ≃ₐ[localBase v] localExtension w
private def normalBasisLattice : AddSubgroup (localExtension w) :=
  { carrier := {x | ∀ σ : localGalois v w,
      ‖(IsGalois.normalBasis (localBase v) (localExtension w)).repr x σ‖ ≤ 1}
    zero_mem' := by simp, add_mem' := by
      intro x y hx hy σ
      rw [map_add, Finsupp.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx σ) (hy σ))
    neg_mem' := by
      intro x hx σ
      simpa using hx σ }
private theorem isClopen_baseIntegers : IsClopen {a : localBase v | ‖a‖ ≤ 1} := by
  convert Valued.isClopen_valuationSubring (localBase v) using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact Valued.toNormedField.norm_le_one_iff
private theorem normalBasisLattice_isClopen :
    IsClopen (normalBasisLattice v w : Set (localExtension w)) := by
  let b := IsGalois.normalBasis (localBase v) (localExtension w)
  have hc : Continuous b.equivFun := continuous_equivFun_basis b
  have hset : (normalBasisLattice v w : Set (localExtension w)) =
      ⋂ σ : localGalois v w, {x : localExtension w | ‖b.repr x σ‖ ≤ 1} := by
    ext x
    simp [normalBasisLattice, b]
  rw [hset]
  constructor
  · apply isClosed_iInter
    intro σ
    exact (isClopen_baseIntegers v).isClosed.preimage ((continuous_apply σ).comp hc)
  · apply isOpen_iInter_of_finite
    intro σ
    exact (isClopen_baseIntegers v).isOpen.preimage ((continuous_apply σ).comp hc)
private theorem normalBasisLattice_isOpen :
    IsOpen (normalBasisLattice v w : Set (localExtension w)) :=
  (normalBasisLattice_isClopen v w).isOpen
private theorem isCompact_baseIntegers : IsCompact {a : localBase v | ‖a‖ ≤ 1} := by
  convert isCompact_adicCompletionIntegers v using 1
  ext a
  simpa only [Set.mem_ofPred_eq, SetLike.mem_coe,
    HeightOneSpectrum.mem_adicCompletionIntegers] using
    (Valued.toNormedField.norm_le_one_iff (x := a))
private theorem normalBasisLattice_isCompact :
    IsCompact (normalBasisLattice v w : Set (localExtension w)) := by
  let b := IsGalois.normalBasis (localBase v) (localExtension w)
  have hci : Continuous b.equivFun.symm :=
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hpi : IsCompact (Set.pi Set.univ (fun _ : localGalois v w =>
      {a : localBase v | ‖a‖ ≤ 1})) :=
    isCompact_univ_pi fun _ => isCompact_baseIntegers v
  have himg : Set.image b.equivFun.symm
      (Set.pi Set.univ (fun _ : localGalois v w => {a : localBase v | ‖a‖ ≤ 1})) =
      (normalBasisLattice v w : Set (localExtension w)) := by
    rw [b.equivFun.image_symm_eq_preimage]
    ext x
    simp [normalBasisLattice, b]
  rw [← himg]
  exact hpi.image hci
private theorem normalBasisLattice_stable (τ : localGalois v w) (x : localExtension w)
    (hx : x ∈ normalBasisLattice v w) :
    τ x ∈ normalBasisLattice v w := by
  intro σ
  rw [normalBasis_repr_algEquiv]
  exact hx _
private theorem normalBasisLattice_smul (c : localBase v) (hc : ‖c‖ ≤ 1) (x : localExtension w)
    (hx : x ∈ normalBasisLattice v w) : c • x ∈ normalBasisLattice v w := by
  intro σ
  change ‖(IsGalois.normalBasis (localBase v) (localExtension w)).repr (c • x) σ‖ ≤ 1
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_mul hc (hx σ) (norm_nonneg _) (by norm_num)).trans (by simp)
private theorem ul_unitSubgroup_le_unitGroup
    (D : UnitLattice (localExtension w)) (i : ℕ) :
    D.unitSubgroup i ≤ unitGroup w := by
  intro x hx
  have hnormx : ‖(x : localExtension w)‖ = 1 :=
    D.unitSubgroup_norm_eq_one i hx
  exact (mem_unitGroup_iff_norm_eq_one w x).mpr hnormx
private theorem ul_scaledLevel_stable (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (σ : localGalois v w) (x : localExtension w) (hx : x ∈ D.scaledLevel i) :
    σ x ∈ D.scaledLevel i := by
  rcases (D.mem_level i x).mp hx with ⟨a, ha, rfl⟩
  apply (D.mem_level i _).mpr
  have ha' : a ∈ normalBasisLattice v w := hA ▸ ha
  have hσa : σ a ∈ D.A := hA.symm ▸ normalBasisLattice_stable v w σ a ha'
  refine ⟨σ a, hσa, ?_⟩
  simp [map_mul, map_pow, hπfix]
private theorem ul_unitSubgroup_stable (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (σ : localGalois v w) (x : (localExtension w)ˣ)
    (hx : x ∈ D.unitSubgroup i) : σ • x ∈ D.unitSubgroup i := by
  have h := ul_scaledLevel_stable v w D hA hπfix i σ ((x : localExtension w) - 1) hx
  change ((σ • x : (localExtension w)ˣ) : localExtension w) - 1 ∈ D.scaledLevel i
  simpa [AlgEquiv.smul_units_def] using h
private theorem normalBasisLattice_fixed_sum (m : localExtension w)
    (hm : m ∈ normalBasisLattice v w)
    (hfix : ∀ σ : localGalois v w, σ m = m) :
    ∃ m₀ ∈ normalBasisLattice v w, ∑ σ : localGalois v w, σ m₀ = m := by
  classical
  let b := IsGalois.normalBasis (localBase v) (localExtension w)
  let c := b.repr m 1
  let m₀ := c • b 1
  have hc : ‖c‖ ≤ 1 := hm 1
  have hm₀ : m₀ ∈ normalBasisLattice v w := by
    intro σ
    change ‖b.repr (c • b 1) σ‖ ≤ 1
    rw [map_smul, Finsupp.smul_apply, b.repr_self_apply]
    split_ifs <;> simp [hc]
  refine ⟨m₀, hm₀, ?_⟩
  have hcoords : ∀ σ : localGalois v w, b.repr m σ = c := by
    intro σ
    have h := normalBasis_repr_algEquiv σ m σ
    simpa [hfix σ] using h
  calc
    ∑ σ : localGalois v w, σ m₀ = ∑ σ : localGalois v w, c • b σ := by
      apply Finset.sum_congr rfl
      intro σ hσ
      change σ.toLinearMap (c • b 1) = c • b σ
      rw [map_smul, σ.toLinearMap_apply, algEquiv_normalBasis σ 1, mul_one]
    _ = m := by
      conv_rhs => rw [← b.sum_repr m]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [hcoords σ]
private theorem normalBasisLattice_single_mem (c : localBase v) (hc : ‖c‖ ≤ 1)
    (τ : localGalois v w) :
    c • (IsGalois.normalBasis (localBase v) (localExtension w)) τ ∈ normalBasisLattice v w := by
  classical
  intro σ
  let b := IsGalois.normalBasis (localBase v) (localExtension w)
  change ‖b.repr (c • b τ) σ‖ ≤ 1
  rw [map_smul, Finsupp.smul_apply, b.repr_self_apply]
  split_ifs <;> simp [hc]
private theorem normalBasisLattice_augmentation (π : localBase v) (m : localExtension w)
    (hm : m ∈ normalBasisLattice v w)
    (hNorm : ∃ a ∈ normalBasisLattice v w,
      (algebraMap (localBase v) (localExtension w) π) * a = ∑ σ : localGalois v w, σ m) :
    ∃ y : localGalois v w → localExtension w,
      (∀ σ, y σ ∈ normalBasisLattice v w) ∧
      ∃ a ∈ normalBasisLattice v w,
        (algebraMap (localBase v) (localExtension w) π) * a =
          m - ∑ σ : localGalois v w, (σ (y σ) - y σ) := by
  classical
  let b := IsGalois.normalBasis (localBase v) (localExtension w)
  let c : localGalois v w → localBase v := fun σ => b.repr m σ
  let y : localGalois v w → localExtension w := fun σ => c σ • b 1
  have hy : ∀ σ, y σ ∈ normalBasisLattice v w := by
    intro σ
    exact normalBasisLattice_single_mem v w (c σ) (hm σ) 1
  obtain ⟨a, ha, hnorm⟩ := hNorm
  have hsum : (∑ σ : localGalois v w, c σ) = π * b.repr a 1 := by
    rw [← normalBasis_repr_sum_algEquiv m]
    rw [← hnorm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply]
    rfl
  let a₀ : localExtension w := (b.repr a 1) • b 1
  have ha₀ : a₀ ∈ normalBasisLattice v w :=
    normalBasisLattice_single_mem v w (b.repr a 1) (ha 1) 1
  refine ⟨y, hy, a₀, ha₀, ?_⟩
  have hσy : ∑ σ : localGalois v w, σ (y σ) = m := by
    conv_rhs => rw [← b.sum_repr m]
    apply Finset.sum_congr rfl
    intro σ hσ
    change σ.toLinearMap (c σ • b 1) = c σ • b σ
    rw [map_smul, σ.toLinearMap_apply, algEquiv_normalBasis σ 1, mul_one]
  have hY : ∑ σ : localGalois v w, y σ = (∑ σ : localGalois v w, c σ) • b 1 := by
    simp [y, Finset.sum_smul]
  rw [Finset.sum_sub_distrib, hσy]
  have hsub : m - (m - ∑ σ : localGalois v w, y σ) = ∑ σ : localGalois v w, y σ := by abel
  rw [hsub]
  rw [hY, hsum]
  simp [a₀, Algebra.smul_def, mul_assoc]
omit [IsGalois K L] in
private theorem ul_fixed_level_rep (D : UnitLattice (localExtension w))
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (x : (localExtension w)ˣ) (hx : x ∈ D.unitSubgroup i)
    (hfixed : ∀ σ : localGalois v w, σ • x = x) :
    ∃ m ∈ D.A, D.π ^ (D.k + 1 + i) * m = (x : localExtension w) - 1 ∧
      ∀ σ : localGalois v w, σ m = m := by
  obtain ⟨m, hm, heq⟩ := (D.mem_level i ((x : localExtension w) - 1)).mp hx
  refine ⟨m, hm, heq, ?_⟩
  intro σ
  have hfx : σ ((x : localExtension w) - 1) = (x : localExtension w) - 1 := by
    have h := congrArg (fun u : (localExtension w)ˣ => (u : localExtension w)) (hfixed σ)
    simpa [AlgEquiv.smul_units_def] using congrArg (fun u : localExtension w => u - 1) h
  have h : D.π ^ (D.k + 1 + i) * σ m = D.π ^ (D.k + 1 + i) * m := by
    calc
      D.π ^ (D.k + 1 + i) * σ m = σ (D.π ^ (D.k + 1 + i) * m) := by
        simp [hπfix]
      _ = D.π ^ (D.k + 1 + i) * m := by rw [heq, hfx]
  exact mul_left_cancel₀ (pow_ne_zero _ D.π_ne) h
private theorem ul_norm_oneAdd_mod (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (a : localExtension w) (ha : a ∈ D.scaledLevel i) :
    (((Representation.mulNorm (localGalois v w) (localExtension w)ˣ)
      (D.oneAdd i a ha) : (localExtension w)ˣ) : localExtension w) - 1 -
      ∑ σ : localGalois v w, σ a ∈ D.scaledLevel (i + 1) := by
  have hfa : ∀ σ : localGalois v w, σ a ∈ D.scaledLevel i := by
    intro σ
    exact ul_scaledLevel_stable v w D hA hπfix i σ a ha
  convert prod_one_add_mod (D.scaledLevel i) (D.scaledLevel (i + 1))
    (D.scaledLevel_antitone (Nat.le_succ i)) (fun a ha b hb => D.mul_level i ha hb)
    Finset.univ (fun σ : localGalois v w => σ a) (fun σ _ => hfa σ) using 1
  simp [Representation.mulNorm_apply, D.oneAdd_val,
    AlgEquiv.smul_units_def, map_add]
private theorem ul_zero_step (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (x : (localExtension w)ˣ) (hx : x ∈ D.unitSubgroup i)
    (hfixed : ∀ σ : localGalois v w, σ • x = x) :
    ∃ y ∈ D.unitSubgroup i,
      x / (Representation.mulNorm (localGalois v w) (localExtension w)ˣ) y ∈
        D.unitSubgroup (i + 1) := by
  classical
  let A := D.A
  let B := D.scaledLevel i
  let C := D.scaledLevel (i + 1)
  let F := D.unitSubgroup
  have hCB : C ≤ B := D.scaledLevel_antitone (Nat.le_succ i)
  have hBC : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ C :=
    fun a ha b hb => D.mul_level i ha hb
  obtain ⟨m, hm, heq, hfixm⟩ := ul_fixed_level_rep v w D hπfix i x hx hfixed
  have hm' : m ∈ normalBasisLattice v w := hA ▸ hm
  obtain ⟨m₀, hm₀, hsum⟩ := normalBasisLattice_fixed_sum v w m hm' hfixm
  have hm₀' : m₀ ∈ A := by simpa only [A, hA] using hm₀
  let a₀ : localExtension w := D.π ^ (D.k + 1 + i) * m₀
  have ha₀ : a₀ ∈ B := (D.mem_level i _).mpr ⟨m₀, hm₀', rfl⟩
  let y : (localExtension w)ˣ := D.oneAdd i a₀ ha₀
  have hy : y ∈ F i := D.oneAdd_mem i a₀ ha₀
  have hsum' : (∑ σ : localGalois v w, σ a₀) = (x : localExtension w) - 1 := by
    calc
      ∑ σ : localGalois v w, σ a₀ = D.π ^ (D.k + 1 + i) * ∑ σ : localGalois v w, σ m₀ := by
        simp [a₀, hπfix, Finset.mul_sum]
      _ = (x : localExtension w) - 1 := by rw [hsum, heq]
  have hlin : (((Representation.mulNorm (localGalois v w) (localExtension w)ˣ) y :
      (localExtension w)ˣ) : localExtension w) - 1 -
      (∑ σ : localGalois v w, σ a₀) ∈ C := ul_norm_oneAdd_mod v w D hA hπfix i a₀ ha₀
  have hdiff : (x : localExtension w) -
      ((Representation.mulNorm (localGalois v w) (localExtension w)ˣ) y :
        (localExtension w)ˣ) ∈ C := by
    convert C.neg_mem hlin using 1; rw [hsum']; ring
  have hnormV : (Representation.mulNorm (localGalois v w) (localExtension w)ˣ) y ∈ F i := by
    rw [Representation.mulNorm_apply]
    apply Subgroup.prod_mem
    intro σ _
    exact ul_unitSubgroup_stable v w D hA hπfix i σ y hy
  have hzin : (((Representation.mulNorm (localGalois v w) (localExtension w)ˣ) y)⁻¹ :
      (localExtension w)ˣ) ∈ F i :=
    (F i).inv_mem hnormV
  refine ⟨y, hy, ?_⟩
  exact div_mod_of_sub_mem B C hCB hBC x _ hzin hdiff
private theorem ul_norm_one_trace (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (x : (localExtension w)ˣ) (hx : x ∈ D.unitSubgroup i)
    (hNormOne : (Representation.mulNorm (localGalois v w) (localExtension w)ˣ) x = 1) :
    (∑ σ : localGalois v w, σ ((x : localExtension w) - 1)) ∈ D.scaledLevel (i + 1) := by
  have hfa : ∀ σ : localGalois v w, σ ((x : localExtension w) - 1) ∈ D.scaledLevel i := by
    intro σ
    exact ul_scaledLevel_stable v w D hA hπfix i σ _ hx
  have hlin : (((Representation.mulNorm (localGalois v w) (localExtension w)ˣ) x :
      (localExtension w)ˣ) : localExtension w) - 1 -
      (∑ σ : localGalois v w, σ ((x : localExtension w) - 1)) ∈ D.scaledLevel (i + 1) := by
    convert prod_units_mod (D.scaledLevel i) (D.scaledLevel (i + 1))
      (D.scaledLevel_antitone (Nat.le_succ i)) (fun a ha b hb => D.mul_level i ha hb)
      Finset.univ (fun σ : localGalois v w => σ • x) (fun σ _ => by
        simpa [AlgEquiv.smul_units_def] using hfa σ) using 1
    simp [Representation.mulNorm_apply, AlgEquiv.smul_units_def, map_sub]
  have h := (D.scaledLevel (i + 1)).neg_mem hlin
  simpa [hNormOne] using h
omit [IsGalois K L] in
private theorem ul_trace_scale (D : UnitLattice (localExtension w))
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (x m : localExtension w)
    (heq : D.π ^ (D.k + 1 + i) * m = x)
    (htrace : (∑ σ : localGalois v w, σ x) ∈ D.scaledLevel (i + 1)) :
    ∃ a ∈ D.A, D.π * a = ∑ σ : localGalois v w, σ m := by
  have hsum : D.π ^ (D.k + 1 + i) * (∑ σ : localGalois v w, σ m) =
      ∑ σ : localGalois v w, σ x := by
    rw [← heq]
    simp [hπfix, Finset.mul_sum]
  obtain ⟨a, ha, haeq⟩ := (D.mem_level (i + 1) _).mp htrace
  refine ⟨a, ha, ?_⟩
  have h : D.π ^ (D.k + 1 + i) * (D.π * a) =
      D.π ^ (D.k + 1 + i) * (∑ σ : localGalois v w, σ m) := by
    rw [hsum, ← haeq]
    rw [show D.k + 1 + (i + 1) = (D.k + 1 + i) + 1 by omega, pow_succ]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ D.π_ne) h
private theorem ul_coboundary_term_mod (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (σ : localGalois v w) (b : localExtension w)
    (hb : b ∈ D.scaledLevel i) (y : (localExtension w)ˣ)
    (hy : y ∈ D.unitSubgroup i) (hval : (y : localExtension w) = 1 + b) :
    ((((σ • y) / y : (localExtension w)ˣ) : localExtension w) - 1) - (σ b - b) ∈
      D.scaledLevel (i + 1) := by
  have hσb := ul_scaledLevel_stable v w D hA hπfix i σ b hb
  have h := div_unit_linear_mod (D.scaledLevel i) (D.scaledLevel (i + 1))
    (fun a ha c hc => D.mul_level i ha hc) (σ • y) y
    (by simpa [AlgEquiv.smul_units_def, hval] using hσb)
    hy ((D.unitSubgroup i).inv_mem hy)
  convert h using 1
  simp [hval, AlgEquiv.smul_units_def, map_add]
private theorem ul_coboundary_product_mod (D : UnitLattice (localExtension w))
    (hA : D.A = normalBasisLattice v w)
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (b : localGalois v w → localExtension w)
    (hb : ∀ σ, b σ ∈ D.scaledLevel i) (y : localGalois v w → (localExtension w)ˣ)
    (hy : ∀ σ, y σ ∈ D.unitSubgroup i)
    (hval : ∀ σ, (y σ : localExtension w) = 1 + b σ) :
    let z := ∏ σ : localGalois v w, (σ • y σ) / y σ
    z ∈ D.unitSubgroup i ∧
      (z : localExtension w) - 1 - ∑ σ, (σ (b σ) - b σ) ∈ D.scaledLevel (i + 1) := by
  classical
  intro z
  let B := D.scaledLevel i
  let C := D.scaledLevel (i + 1)
  let F := D.unitSubgroup
  have hz : z ∈ F i := by
    apply Subgroup.prod_mem
    intro σ _
    exact (F i).div_mem (ul_unitSubgroup_stable v w D hA hπfix i σ (y σ) (hy σ)) (hy σ)
  have hp := prod_units_mod B C (D.scaledLevel_antitone (Nat.le_succ i))
    (fun a ha c hc => D.mul_level i ha hc) Finset.univ
    (fun σ : localGalois v w => (σ • y σ) / y σ)
    (fun σ _ => (F i).div_mem
      (ul_unitSubgroup_stable v w D hA hπfix i σ (y σ) (hy σ)) (hy σ))
  have hs : (Finset.univ.sum (fun σ : localGalois v w =>
      ((((σ • y σ) / y σ : (localExtension w)ˣ) : localExtension w) - 1) -
        (σ (b σ) - b σ))) ∈ C :=
    C.sum_mem (fun σ _ => ul_coboundary_term_mod v w D hA hπfix i σ (b σ)
      (hb σ) (y σ) (hy σ) (hval σ))
  refine ⟨hz, ?_⟩
  convert C.add_mem hp hs using 1
  simp only [Finset.sum_sub_distrib]
  ring
omit [IsGalois K L] in
private theorem ul_scaled_augmentation_mod (D : UnitLattice (localExtension w))
    (hπfix : ∀ σ : localGalois v w, σ D.π = D.π)
    (i : ℕ) (x : (localExtension w)ˣ) (m a : localExtension w)
    (mY : localGalois v w → localExtension w) (ha : a ∈ D.A)
    (heq : D.π ^ (D.k + 1 + i) * m = (x : localExtension w) - 1)
    (hres : D.π * a = m - ∑ σ, (σ (mY σ) - mY σ)) :
    (x : localExtension w) - 1 -
      ∑ σ : localGalois v w,
        (σ (D.π ^ (D.k + 1 + i) * mY σ) - D.π ^ (D.k + 1 + i) * mY σ) ∈
          D.scaledLevel (i + 1) := by
  have hresB : D.π ^ (D.k + 1 + i) * (D.π * a) ∈ D.scaledLevel (i + 1) := by
    apply (D.mem_level (i + 1) _).mpr
    refine ⟨a, ha, ?_⟩
    rw [show D.k + 1 + (i + 1) = (D.k + 1 + i) + 1 by omega, pow_succ]
    ring
  convert hresB using 1
  rw [← heq]
  calc
    D.π ^ (D.k + 1 + i) * m -
        ∑ σ : localGalois v w,
          (σ (D.π ^ (D.k + 1 + i) * mY σ) - D.π ^ (D.k + 1 + i) * mY σ) =
        D.π ^ (D.k + 1 + i) * (m - ∑ σ, (σ (mY σ) - mY σ)) := by
          simp [hπfix, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    _ = D.π ^ (D.k + 1 + i) * (D.π * a) := by rw [← hres]
private theorem ul_negOne_step (πK : localBase v)
    (D : UnitLattice (localExtension w))
    (hπ : D.π = algebraMap (localBase v) (localExtension w) πK)
    (hA : D.A = normalBasisLattice v w)
    (i : ℕ) (x : (localExtension w)ˣ) (hx : x ∈ D.unitSubgroup i)
    (hNormOne : (Representation.mulNorm (localGalois v w) (localExtension w)ˣ) x = 1) :
    ∃ y : localGalois v w → (localExtension w)ˣ,
      (∀ σ, y σ ∈ D.unitSubgroup i) ∧
      x / ∏ σ, (σ • y σ) / y σ ∈ D.unitSubgroup (i + 1) := by
  classical
  let A := D.A
  let B := D.scaledLevel i
  let C := D.scaledLevel (i + 1)
  let F := D.unitSubgroup
  have hπfix : ∀ σ : localGalois v w, σ D.π = D.π := by
    intro σ
    rw [hπ]
    exact AlgEquiv.commutes σ πK
  have hCB : C ≤ B := D.scaledLevel_antitone (Nat.le_succ i)
  have hBC : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ C :=
    fun a ha b hb => D.mul_level i ha hb
  obtain ⟨m, hm, heq⟩ := (D.mem_level i ((x : localExtension w) - 1)).mp hx
  have htrace := ul_norm_one_trace v w D hA hπfix i x hx hNormOne
  have hsumM : ∃ a ∈ A, D.π * a = ∑ σ : localGalois v w, σ m :=
    ul_trace_scale v w D hπfix i ((x : localExtension w) - 1) m heq htrace
  have hm' : m ∈ normalBasisLattice v w := hA ▸ hm
  have hsumM' : ∃ a ∈ normalBasisLattice v w,
      (algebraMap (localBase v) (localExtension w) πK) * a =
        ∑ σ : localGalois v w, σ m := by
    simpa only [← hπ, ← hA] using hsumM
  obtain ⟨mY, hmY, a, ha, hres⟩ :=
    normalBasisLattice_augmentation v w πK m hm' hsumM'
  have hmY' : ∀ σ, mY σ ∈ A := fun σ => by simpa only [A, hA] using hmY σ
  have ha' : a ∈ A := by simpa only [A, hA] using ha
  rw [← hπ] at hres
  let b : localGalois v w → localExtension w := fun σ => D.π ^ (D.k + 1 + i) * mY σ
  have hb : ∀ σ, b σ ∈ B := by
    intro σ
    exact (D.mem_level i _).mpr ⟨mY σ, hmY' σ, rfl⟩
  let y : localGalois v w → (localExtension w)ˣ := fun σ => D.oneAdd i (b σ) (hb σ)
  have hy : ∀ σ, y σ ∈ F i := fun σ => D.oneAdd_mem i (b σ) (hb σ)
  have hval : ∀ σ, (y σ : localExtension w) = 1 + b σ :=
    fun σ => D.oneAdd_val i (b σ) (hb σ)
  let z : (localExtension w)ˣ := ∏ σ : localGalois v w, (σ • y σ) / y σ
  obtain ⟨hzV, hprodlin⟩ := ul_coboundary_product_mod v w D hA hπfix i b hb y hy hval
  have hxlin : (x : localExtension w) - 1 -
      ∑ σ : localGalois v w, (σ (b σ) - b σ) ∈ C := by
    simpa only [b] using ul_scaled_augmentation_mod v w D hπfix i x m a mY ha' heq hres
  have hdiff : (x : localExtension w) - (z : localExtension w) ∈ C := by
    have h := C.sub_mem hxlin hprodlin
    convert h using 1; ring
  refine ⟨y, hy, ?_⟩
  exact div_mod_of_sub_mem B C hCB hBC x z ((F i).inv_mem hzV) hdiff
theorem exists_unitSubgroup_tateTrivial :
    ∃ (V : Subgroup (w.adicCompletion L)ˣ)
      (hV : ∀ σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L,
        ∀ x ∈ V, σ • x ∈ V),
      V ≤ unitGroup w ∧ IsOpen (V : Set (w.adicCompletion L)ˣ) ∧
        (V.subgroupOf (unitGroup w)).FiniteIndex ∧
        Subsingleton
          (Representation.TateZero (Representation.subgroupSubrep V hV).toRepresentation) ∧
        Subsingleton
          (Representation.TateNegOne (Representation.subgroupSubrep V hV).toRepresentation) := by
  obtain ⟨πK, hπK0, hπK1⟩ := NormedField.exists_norm_lt_one (localBase v)
  let π : localExtension w := algebraMap (localBase v) (localExtension w) πK
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) :=
    mul_pos (w.asIdeal.ramificationIdx_pos _) (w.asIdeal.inertiaDeg_pos _)
  have hπnorm : ‖π‖ = ‖πK‖ ^
      (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) :=
    completionMap_norm v w πK
  have hπpos : 0 < ‖π‖ := by rw [hπnorm]; positivity
  have hπ1 : ‖π‖ < 1 := by
    rw [hπnorm]
    exact pow_lt_one₀ hπK0.le hπK1 he.ne'
  let A := normalBasisLattice v w
  have hπA : ∀ a ∈ A, π * a ∈ A := by
    intro a ha
    simpa only [Algebra.smul_def] using normalBasisLattice_smul v w πK hπK1.le a ha
  let D : UnitLattice (localExtension w) := UnitLattice.ofCompactOpen π hπpos hπ1 A
    (normalBasisLattice_isCompact v w) (normalBasisLattice_isOpen v w) hπA
  have hA : D.A = normalBasisLattice v w := by
    simp [D, UnitLattice.ofCompactOpen, A]
  have hπ : D.π = π := rfl
  have hπfix : ∀ σ : localGalois v w, σ D.π = D.π := by
    intro σ
    exact AlgEquiv.commutes σ πK
  let F := D.unitSubgroup
  have hstable : ∀ i (σ : localGalois v w), ∀ x ∈ F i, σ • x ∈ F i := by
    intro i σ x hx
    exact ul_unitSubgroup_stable v w D hA hπfix i σ x hx
  have hVU : F 0 ≤ unitGroup w := ul_unitSubgroup_le_unitGroup w D 0
  have hcompact : IsCompact (F 0 : Set (localExtension w)ˣ) :=
    (isCompact_unitGroup w).of_isClosed_subset (D.unitSubgroup_isClosed 0) hVU
  have hcomplete : Representation.IsCompleteFiltration F :=
    Representation.IsCompleteFiltration.of_isCompact (F := F)
      D.unitSubgroup_antitone D.unitSubgroup_isClosed hcompact D.unitSubgroup_separated
  have h0 : Subsingleton (Representation.TateZero
      (Representation.subgroupSubrep (F 0) (hstable 0)).toRepresentation) :=
    Representation.subsingleton_tateZero_of_isCompleteFiltration hcomplete hstable
      (ul_zero_step v w D hA hπfix)
  have h1 : Subsingleton (Representation.TateNegOne
      (Representation.subgroupSubrep (F 0) (hstable 0)).toRepresentation) :=
    Representation.subsingleton_tateNegOne_of_isCompleteFiltration hcomplete hstable
      (ul_negOne_step v w πK D hπ hA)
  exact ⟨F 0, hstable 0, hVU, D.unitSubgroup_isOpen 0,
    finiteIndex_subgroupOf_unitGroup w (V := F 0) (D.unitSubgroup_isOpen 0), h0, h1⟩
theorem hasHerbrandQuotient_unitGroupSubrep
    [IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)] :
    Representation.HasHerbrandQuotient (unitGroupSubrep v w).toRepresentation := by
  obtain ⟨V, hV, hVU, _hopen, hindex, h₀, h₁⟩ := exists_unitSubgroup_tateTrivial v w
  exact (Representation.hasHerbrandQuotient_subgroupSubrep_iff hV
    (fun σ _ hx => smul_mem_unitGroup v w σ hx) hVU hindex).mp
    (Representation.hasHerbrandQuotient_of_subsingleton _ h₀ h₁)
theorem herbrandQuotient_unitGroupSubrep
    [IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)] :
    Representation.herbrandQuotient (unitGroupSubrep v w).toRepresentation = 1 := by
  obtain ⟨V, hV, hVU, _hopen, hindex, h₀, h₁⟩ := exists_unitSubgroup_tateTrivial v w
  calc
    Representation.herbrandQuotient (unitGroupSubrep v w).toRepresentation =
        Representation.herbrandQuotient (Representation.subgroupSubrep V hV).toRepresentation :=
      (Representation.herbrandQuotient_subgroupSubrep_eq hV
        (fun σ _ hx => smul_mem_unitGroup v w σ hx) hVU hindex).symm
    _ = 1 := Representation.herbrandQuotient_eq_one_of_subsingleton _ h₀ h₁
end FinitePlace
end SIC
end
end

section
noncomputable section
open NumberField
namespace SIC
universe u
theorem ramificationIdx_below_eq_one {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (q : Ideal S) (r : Ideal T) [r.LiesOver q] [Module.Flat S T]
    (h : r.ramificationIdx R = 1) : q.ramificationIdx R = 1 :=
  Nat.eq_one_of_dvd_one (h ▸ Ideal.ramificationIdx_below_dvd q r)
theorem ramificationIdx_above_eq_one {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (q : Ideal S) (r : Ideal T) [r.LiesOver q] [Module.Flat S T]
    (h : r.ramificationIdx R = 1) : r.ramificationIdx S = 1 :=
  Nat.eq_one_of_dvd_one (h ▸ Ideal.ramificationIdx_above_dvd q r)
variable {K : Type u} [Field K] [NumberField K]
theorem inertia_eq_bot_of_ramificationIdx_eq_one {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : p ≠ ⊥) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    [𝔓.LiesOver p] (h : 𝔓.ramificationIdx (𝓞 K) = 1) : 𝔓.inertia (L ≃ₐ[K] L) = ⊥ := by
  have : p.IsPrime := Ideal.isPrime_of_liesOver 𝔓 p
  have : p.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot p hp
  have : Finite ((𝓞 K) ⧸ p) := inferInstance
  have : Finite p.ResidueField := inferInstance
  have : PerfectField p.ResidueField := PerfectField.ofFinite
  apply Subgroup.eq_bot_of_card_eq
  calc
    Nat.card ↑(𝔓.inertia (L ≃ₐ[K] L)) = p.ramificationIdxIn (𝓞 L) :=
      Ideal.card_inertia_eq_ramificationIdxIn p 𝔓
    _ = 𝔓.ramificationIdx (𝓞 K) :=
      Ideal.ramificationIdxIn_eq_ramificationIdx p 𝔓 (L ≃ₐ[K] L)
    _ = 1 := h
theorem ramificationIdx_eq_one_of_inertia_eq_bot {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : p ≠ ⊥) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    [𝔓.LiesOver p] (h : 𝔓.inertia (L ≃ₐ[K] L) = ⊥) : 𝔓.ramificationIdx (𝓞 K) = 1 := by
  have : p.IsPrime := Ideal.isPrime_of_liesOver 𝔓 p
  have : p.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot p hp
  have : Finite ((𝓞 K) ⧸ p) := inferInstance
  have : Finite p.ResidueField := inferInstance
  have : PerfectField p.ResidueField := PerfectField.ofFinite
  calc
    𝔓.ramificationIdx (𝓞 K) = p.ramificationIdxIn (𝓞 L) :=
      (Ideal.ramificationIdxIn_eq_ramificationIdx p 𝔓 (L ≃ₐ[K] L)).symm
    _ = Nat.card ↑(𝔓.inertia (L ≃ₐ[K] L)) :=
      (Ideal.card_inertia_eq_ramificationIdxIn p 𝔓).symm
    _ = 1 := by rw [h, Subgroup.card_bot]
end SIC
end
end

section
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain
namespace SIC
universe u v
def IsFrobeniusAt
    (K : Type u) (H : Type v) [Field K] [NumberField K] [Field H]
    [Algebra K H] (g : H ≃ₐ[K] H)
    (p : Ideal (NumberField.RingOfIntegers K))
    (P : Ideal (NumberField.RingOfIntegers H)) : Prop :=
  P.IsPrime ∧ Ideal.comap (algebraMap _ _) P = p ∧
    ∀ x : NumberField.RingOfIntegers H,
      NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv x - x ^ Ideal.absNorm p ∈ P
theorem IsFrobeniusAt.isPrime {K H : Type*} [Field K] [NumberField K] [Field H]
    [Algebra K H] {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) : Q.IsPrime := hg.1
theorem IsFrobeniusAt.liesOver {K H : Type*} [Field K] [NumberField K] [Field H]
    [Algebra K H] {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) : Q.LiesOver p := ⟨hg.2.1.symm⟩
theorem IsFrobeniusAt.sub_mem {K H : Type*} [Field K] [NumberField K] [Field H]
    [Algebra K H] {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) (x : 𝓞 H) :
    RingOfIntegers.mapRingEquiv g.toRingEquiv x - x ^ Ideal.absNorm p ∈ Q := hg.2.2 x
theorem IsFrobeniusAt.intro {K H : Type*} [Field K] [NumberField K] [Field H]
    [Algebra K H] {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hprime : Q.IsPrime) (hover : Q.LiesOver p)
    (hsub : ∀ x : 𝓞 H,
      RingOfIntegers.mapRingEquiv g.toRingEquiv x - x ^ Ideal.absNorm p ∈ Q) :
    IsFrobeniusAt K H g p Q := ⟨hprime, hover.1.symm, hsub⟩
variable {K : Type u} [Field K] [NumberField K] {H : Type v} [Field H] [NumberField H]
  [Algebra K H]
omit [NumberField H] in
private lemma frobenius_absNorm_ne_zero {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)}
    {Q : Ideal (𝓞 H)} [Q.IsPrime]
    (hFrob : ∀ x : 𝓞 H, RingOfIntegers.mapRingEquiv g.toRingEquiv x -
      x ^ Ideal.absNorm p ∈ Q) :
    Ideal.absNorm p ≠ 0 := by
  intro hzero
  have hnegone : -(1 : 𝓞 H) ∈ Q := by
    simpa only [hzero, pow_zero, map_zero, zero_sub] using hFrob 0
  exact (inferInstance : Q.IsPrime).ne_top
    ((Ideal.eq_top_iff_one Q).mpr (by simpa using Q.neg_mem hnegone))
omit [NumberField H] in
theorem IsFrobeniusAt.ne_bot {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)}
    {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q) : p ≠ ⊥ := by
  have : Q.IsPrime := hg.isPrime
  exact Ideal.absNorm_eq_zero_iff.not.mp (frobenius_absNorm_ne_zero hg.sub_mem)
omit [NumberField H] in
theorem IsFrobeniusAt.isArithFrobAt_mapAlgEquiv {g : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) :
    (RingOfIntegers.mapAlgEquiv g).toAlgHom.IsArithFrobAt Q := by
  have : Q.LiesOver p := hg.liesOver
  intro x
  change RingOfIntegers.mapRingEquiv g.toRingEquiv x -
    x ^ Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K)) ∈ Q
  rw [← Ideal.over_def Q p]
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hg.sub_mem x
theorem isFrobeniusAt_iff_isArithFrobAt [IsGalois K H] {g : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} [Q.IsPrime] [Q.LiesOver p] :
    IsFrobeniusAt K H g p Q ↔ IsArithFrobAt (𝓞 K) g Q := by
  have hnorm : Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K)) = Ideal.absNorm p := by
    rw [← Ideal.over_def Q p, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  constructor
  · intro hg x
    change g • x - x ^ Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K)) ∈ Q
    rw [hnorm]
    exact hg.sub_mem x
  · intro hg
    refine ⟨inferInstance, (Ideal.over_def Q p).symm, fun x ↦ ?_⟩
    have hx := hg x
    change g • x - x ^ Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K)) ∈ Q at hx
    rwa [hnorm] at hx
theorem IsFrobeniusAt.isArithFrobAt [IsGalois K H] {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)}
    {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q) : IsArithFrobAt (𝓞 K) g Q := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  exact isFrobeniusAt_iff_isArithFrobAt.mp hg
theorem IsFrobeniusAt.eq_of_ramificationIdx_eq_one {g g' : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q)
    (hg' : IsFrobeniusAt K H g' p Q) (hunr : Q.ramificationIdx (𝓞 K) = 1) : g = g' := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  let _ : Algebra.IsUnramifiedAt (𝓞 K) Q := Ideal.ramificationIdx_eq_one_iff.mp hunr
  have hrestr := hg.isArithFrobAt_mapAlgEquiv.eq_of_isUnramifiedAt
    hg'.isArithFrobAt_mapAlgEquiv
    Q.primeCompl_le_nonZeroDivisors
  have hring : g.toRingEquiv.toRingHom = g'.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 H)
    intro x
    exact congrArg Subtype.val (DFunLike.congr_fun hrestr x)
  ext x
  exact DFunLike.congr_fun hring x
omit [NumberField H] in
theorem IsFrobeniusAt.apply_of_pow_eq_one {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)}
    {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q) {n : ℕ} {ζ : H}
    (hζ : ζ ^ n = 1) (hn : (n : 𝓞 K) ∉ p) : g ζ = ζ ^ Ideal.absNorm p := by
  have hn0 : n ≠ 0 := by
    intro h
    apply hn
    simp [h]
  let z : 𝓞 H := ⟨ζ, IsIntegral.of_pow (Nat.pos_of_ne_zero hn0)
    (hζ ▸ isIntegral_one)⟩
  have hz : z ^ n = 1 := RingOfIntegers.coe_injective hζ
  have hnQ : (n : 𝓞 H) ∉ Q := by
    intro h
    apply hn
    rw [← hg.liesOver.1.symm]
    change algebraMap (𝓞 K) (𝓞 H) (n : 𝓞 K) ∈ Q
    simpa using h
  have h := hg.isArithFrobAt_mapAlgEquiv.apply_of_pow_eq_one hz hnQ
  have h' := congrArg Subtype.val h
  change g ζ = ζ ^ Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K)) at h'
  have : Q.LiesOver p := hg.liesOver
  have hnorm : Nat.card ((𝓞 K) ⧸ Q.under (𝓞 K)) = Ideal.absNorm p := by
    rw [← Ideal.over_def Q p, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rwa [hnorm] at h'
theorem exists_isFrobeniusAt [IsGalois K H]
    (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver p] (hp : p ≠ ⊥) :
    ∃ g : H ≃ₐ[K] H, IsFrobeniusAt K H g p Q := by
  have : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp Q)
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (H ≃ₐ[K] H) Q
  exact ⟨g, isFrobeniusAt_iff_isArithFrobAt.mpr hg⟩
def decompositionResidueEquiv [IsGalois K H] (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 H))
    [Q.IsPrime] [Q.LiesOver p] (hp : p ≠ ⊥) (hunr : Q.ramificationIdx (𝓞 K) = 1) :
    MulAction.stabilizer (H ≃ₐ[K] H) Q ≃* ((𝓞 H) ⧸ Q) ≃ₐ[(𝓞 K) ⧸ p] ((𝓞 H) ⧸ Q) :=
  MulEquiv.ofBijective (Ideal.Quotient.stabilizerHom Q p (H ≃ₐ[K] H)) ⟨by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (Subgroup.map_eq_bot_iff_of_injective _
      (MulAction.stabilizer (H ≃ₐ[K] H) Q).subtype_injective).mp
    rw [Ideal.Quotient.map_ker_stabilizer_subtype]
    exact inertia_eq_bot_of_ramificationIdx_eq_one hp Q hunr,
    Ideal.Quotient.stabilizerHom_surjective (H ≃ₐ[K] H) p Q⟩
@[simp] theorem decompositionResidueEquiv_apply_mk [IsGalois K H]
    (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver p]
    (hp : p ≠ ⊥) (hunr : Q.ramificationIdx (𝓞 K) = 1)
    (g : MulAction.stabilizer (H ≃ₐ[K] H) Q) (x : 𝓞 H) :
    decompositionResidueEquiv p Q hp hunr g (Ideal.Quotient.mk Q x) =
      Ideal.Quotient.mk Q ((g : H ≃ₐ[K] H) • x) := rfl
theorem IsFrobeniusAt.zpowers_eq_decomposition [IsGalois K H]
    {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q)
    (hunr : Q.ramificationIdx (𝓞 K) = 1) :
    Subgroup.zpowers g = MulAction.stabilizer (H ≃ₐ[K] H) Q := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  have hp := hg.ne_bot
  have : p.IsPrime := Ideal.isPrime_of_liesOver Q p
  have : p.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot p hp
  have : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp Q)
  let _ := Ideal.Quotient.field p
  let _ := Ideal.Quotient.field Q
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ p)
  let e := decompositionResidueEquiv p Q hp hunr
  have hgD := hg.isArithFrobAt.mem_stabilizer
  let gD : MulAction.stabilizer (H ≃ₐ[K] H) Q := ⟨g, hgD⟩
  have heq : e gD = FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ p) ((𝓞 H) ⧸ Q) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [decompositionResidueEquiv_apply_mk,
      FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ← map_pow, Ideal.Quotient.eq]
    change RingOfIntegers.mapRingEquiv g.toRingEquiv x -
      x ^ Fintype.card ((𝓞 K) ⧸ p) ∈ Q
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      using hg.sub_mem x
  apply le_antisymm (Subgroup.zpowers_le.mpr hgD)
  intro τ hτ
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    ((𝓞 K) ⧸ p) ((𝓞 H) ⧸ Q)).2 (e ⟨τ, hτ⟩)
  have he : gD ^ (n : ℕ) = ⟨τ, hτ⟩ := e.injective (by rw [map_pow, heq]; exact hn)
  have he' : g ^ (n : ℕ) = τ := congrArg Subtype.val he
  rw [← he']
  exact Subgroup.npow_mem_zpowers g n
theorem IsFrobeniusAt.orderOf_eq_inertiaDeg [IsGalois K H]
    {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q)
    (hunr : Q.ramificationIdx (𝓞 K) = 1) : orderOf g = Q.inertiaDeg (𝓞 K) := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  have hp := hg.ne_bot
  have : p.IsPrime := Ideal.isPrime_of_liesOver Q p
  have hdec := hg.zpowers_eq_decomposition hunr
  have hI : Q.inertia (H ≃ₐ[K] H) = ⊥ :=
    inertia_eq_bot_of_ramificationIdx_eq_one hp Q hunr
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank
    (G := H ≃ₐ[K] H) p Q
  rw [← hdec, Nat.card_zpowers, hI, Subgroup.card_bot, one_mul] at hcard
  exact hcard
omit [NumberField H] in
theorem IsFrobeniusAt.map_semilinear {K₂ H₂ : Type*} [Field K₂] [NumberField K₂]
    [Field H₂] [Algebra K₂ H₂] (eK : 𝓞 K ≃+* 𝓞 K₂) (eH : 𝓞 H ≃+* 𝓞 H₂)
    (hbase : eH.symm.toRingHom.comp (algebraMap (𝓞 K₂) (𝓞 H₂)) =
      (algebraMap (𝓞 K) (𝓞 H)).comp eK.symm.toRingHom)
    {g : H ≃ₐ[K] H} {g₂ : H₂ ≃ₐ[K₂] H₂}
    (hconj : ∀ y : 𝓞 H₂,
      eH.symm (RingOfIntegers.mapRingEquiv g₂.toRingEquiv y) =
        RingOfIntegers.mapRingEquiv g.toRingEquiv (eH.symm y))
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q) :
    IsFrobeniusAt K₂ H₂ g₂ (p.map eK) (Q.map eH) := by
  have hnorm : Ideal.absNorm (p.map eK) = Ideal.absNorm p := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv p (p.map eK) eK rfl).toEquiv).symm
  have : Q.IsPrime := hg.isPrime
  refine ⟨Ideal.map_isPrime_of_equiv eH, ?_, ?_⟩
  · rw [show Q.map eH = Q.comap eH.symm from Ideal.map_comap_of_equiv eH]
    change (Q.comap eH.symm.toRingHom).comap (algebraMap (𝓞 K₂) (𝓞 H₂)) = p.map eK
    rw [Ideal.comap_comap, hbase, ← Ideal.comap_comap, hg.2.1]
    exact (Ideal.map_comap_of_equiv eK).symm
  · intro y
    rw [show Q.map eH = Q.comap eH.symm from Ideal.map_comap_of_equiv eH,
      Ideal.mem_comap, map_sub, map_pow, hnorm, hconj]
    exact hg.sub_mem (eH.symm y)
omit [NumberField H] in
theorem IsFrobeniusAt.conj {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) (τ : H ≃ₐ[K] H) :
    IsFrobeniusAt K H (τ * g * τ⁻¹) p (τ • Q) := by
  let e := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hbase : e.symm.toRingHom.comp (algebraMap (𝓞 K) (𝓞 H)) =
      (algebraMap (𝓞 K) (𝓞 H)).comp (RingEquiv.refl (𝓞 K)).symm.toRingHom := by
    ext x
    exact τ.symm.commutes (x : K)
  have hconj (y : 𝓞 H) :
      e.symm (RingOfIntegers.mapRingEquiv (τ.autCongr g).toRingEquiv y) =
        RingOfIntegers.mapRingEquiv g.toRingEquiv (e.symm y) := by
    apply RingOfIntegers.ext
    change τ.symm ((τ.autCongr g) (y : H)) = g (τ.symm (y : H))
    simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  have h := hg.map_semilinear (RingEquiv.refl (𝓞 K)) e hbase hconj
  have hpid : p.map (RingEquiv.refl (𝓞 K)) = p := by
    change p.map (RingHom.id (𝓞 K)) = p
    exact Ideal.map_id p
  rw [hpid] at h
  exact h
omit [NumberField H] in
theorem closure_isFrobeniusAt_normal
    (P : HeightOneSpectrum (𝓞 K) → Prop) :
    (Subgroup.closure {g : H ≃ₐ[K] H | ∃ w : HeightOneSpectrum (𝓞 H),
      P (FinitePlace.below (K := K) w) ∧
        IsFrobeniusAt K H g (FinitePlace.below (K := K) w).asIdeal w.asIdeal}).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [Subgroup.le_normalizer_closure_iff]
  rintro τ _ g ⟨w, hw, hg⟩
  have hbelow : FinitePlace.below (K := K) (τ • w) = FinitePlace.below (K := K) w :=
    FinitePlace.below_eq_of_liesOver (FinitePlace.below (K := K) w) (τ • w)
  apply Subgroup.subset_closure
  refine ⟨τ • w, by simpa only [hbelow] using hw, ?_⟩
  rw [hbelow, FinitePlace.asIdeal_smul]
  exact hg.conj τ
variable {F E L : Type*} [Field F] [Field E] [Field L] [NumberField E] [NumberField L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Normal F E]
omit [NumberField E] [NumberField L] in
def conjugateOver (τ : L ≃ₐ[F] L) (g : L ≃ₐ[E] L) : L ≃ₐ[E] L :=
  AlgEquiv.ofRingEquiv
    (f := τ.toRingEquiv.symm.trans (g.toRingEquiv.trans τ.toRingEquiv)) (by
      intro x
      let σ := τ.restrictNormal E
      obtain ⟨y, rfl⟩ := σ.surjective x
      change τ (g (τ.symm (algebraMap E L (σ y)))) = algebraMap E L (σ y)
      rw [AlgEquiv.restrictNormal_commutes τ E y, τ.symm_apply_apply,
        g.commutes])
omit [NumberField E] [NumberField L] in
theorem conjugateOver_restrictScalars (τ : L ≃ₐ[F] L) (g : L ≃ₐ[E] L) :
    (conjugateOver τ g).restrictScalars F = τ * g.restrictScalars F * τ⁻¹ := by
  ext x
  rfl
omit [NumberField L] in
theorem IsFrobeniusAt.map_restrictNormal (τ : L ≃ₐ[F] L)
    {g : L ≃ₐ[E] L} {p : Ideal (𝓞 E)} {Q : Ideal (𝓞 L)}
    (hg : IsFrobeniusAt E L g p Q) :
    IsFrobeniusAt E L (conjugateOver τ g)
      (p.map (RingOfIntegers.mapRingEquiv (τ.restrictNormal E).toRingEquiv))
      (Q.map (RingOfIntegers.mapRingEquiv τ.toRingEquiv)) := by
  let eE := RingOfIntegers.mapRingEquiv (τ.restrictNormal E).toRingEquiv
  let eL := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hbase : eL.symm.toRingHom.comp (algebraMap (𝓞 E) (𝓞 L)) =
      (algebraMap (𝓞 E) (𝓞 L)).comp eE.symm.toRingHom :=
    FinitePlace.integers_restrictNormal_commutes_symm τ
  have hconj (y : 𝓞 L) :
      eL.symm (RingOfIntegers.mapRingEquiv (conjugateOver τ g).toRingEquiv y) =
        RingOfIntegers.mapRingEquiv g.toRingEquiv (eL.symm y) := by
    apply RingOfIntegers.ext
    change τ.symm (τ (g (τ.symm (y : L)))) = g (τ.symm (y : L))
    rw [τ.symm_apply_apply]
  exact hg.map_semilinear eE eL hbase hconj
open scoped IsMulCommutative in
theorem IsFrobeniusAt.eq_of_same_base [IsGalois K H] [IsMulCommutative (H ≃ₐ[K] H)]
    {g g' : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q Q' : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) (hg' : IsFrobeniusAt K H g' p Q')
    (hunr : Q.ramificationIdx (𝓞 K) = 1) : g = g' := by
  have : Q.IsPrime := hg.isPrime
  have : Q'.IsPrime := hg'.isPrime
  have : Q.LiesOver p := hg.liesOver
  have : Q'.LiesOver p := hg'.liesOver
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p Q' Q (H ≃ₐ[K] H)
  have hconj : IsFrobeniusAt K H g' p Q := by
    simpa only [hσ, mul_comm σ g', mul_assoc, mul_inv_cancel, mul_one] using hg'.conj σ
  exact hg.eq_of_ramificationIdx_eq_one hconj hunr
end SIC
end
end

section
noncomputable section
namespace SIC
private abbrev TopRepMulAction := Representation.ofMulDistribMulAction
namespace Representation
private theorem semidirect_pow_left {G M : Type*} [Group G] [CommGroup M]
    [MulDistribMulAction G M] (σ : G) (x : M) (n : ℕ) :
    ((⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^ n).left =
      ∏ i ∈ Finset.range n, σ ^ i • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : ((⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^ n).right =
        σ ^ n := by
      change SemidirectProduct.rightHom
        ((⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^ n) = σ ^ n
      rw [map_pow]
      rfl
    rw [pow_succ, SemidirectProduct.mul_left, ih, Finset.prod_range_succ, hr]
    rfl
private theorem cyclic_prod_range_eq_norm {G M : Type*} [Group G] [Fintype G]
    [CommGroup M] [MulDistribMulAction G M] (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (x : M) :
    (∏ i ∈ Finset.range (Fintype.card G), σ ^ i • x) = ∏ g : G, g • x := by
  classical
  have ho : orderOf σ = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, Nat.card_eq_fintype_card]
  have himg : Finset.image (fun i : ℕ => σ ^ i) (Finset.range (Fintype.card G)) =
      Finset.univ := by
    simpa only [Nat.card_eq_fintype_card] using IsCyclic.image_range_card hσ
  calc
    _ = ∏ g ∈ Finset.image (fun i : ℕ => σ ^ i) (Finset.range (Fintype.card G)),
        g • x := by
      symm
      apply Finset.prod_image
      intro a ha b hb hab
      exact pow_injOn_Iio_orderOf (by simpa [ho] using Finset.mem_range.mp ha)
        (by simpa [ho] using Finset.mem_range.mp hb) hab
    _ = _ := by rw [himg]
private theorem cyclic_semidirect_pow_card_eq_one {G M : Type*} [Group G] [Fintype G]
    [CommGroup M] [MulDistribMulAction G M] (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (x : M)
    (hx : (∏ g : G, g • x) = 1) :
    (⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^ Fintype.card G = 1 := by
  have ho : orderOf σ = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, Nat.card_eq_fintype_card]
  apply SemidirectProduct.ext
  · change ((⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^
      Fintype.card G).left = 1
    rw [semidirect_pow_left, cyclic_prod_range_eq_norm σ hσ x, hx]
  · change SemidirectProduct.rightHom
      ((⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^ Fintype.card G) = 1
    rw [map_pow]
    change σ ^ Fintype.card G = 1
    rw [← ho, pow_orderOf_eq_one]
private theorem cyclic_semidirect_lift {G M : Type*} [Group G] [Fintype G]
    [CommGroup M] [MulDistribMulAction G M] (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (x : M)
    (ht : (⟨x, σ⟩ : M ⋊[MulDistribMulAction.toMulAut G M] G) ^ Fintype.card G = 1) :
    ∃ F : G →* M ⋊[MulDistribMulAction.toMulAut G M] G,
      F σ = ⟨x, σ⟩ ∧ SemidirectProduct.rightHom.comp F = MonoidHom.id G := by
  let t : M ⋊[MulDistribMulAction.toMulAut G M] G := ⟨x, σ⟩
  have ho : orderOf σ = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, Nat.card_eq_fintype_card]
  have hd : orderOf t ∣ orderOf σ := by
    rw [ho]
    exact orderOf_dvd_of_pow_eq_one ht
  let F : G →* M ⋊[MulDistribMulAction.toMulAut G M] G :=
    monoidHomOfForallMemZpowers hσ hd
  have hF : F σ = t := monoidHomOfForallMemZpowers_apply_gen hσ hd
  refine ⟨F, hF, ?_⟩
  apply (MonoidHom.eq_iff_eq_on_generator hσ _ _).2
  change (F σ).right = σ
  rw [hF]
private theorem cyclic_cocycle_of_norm_one {G M : Type*} [Group G] [Fintype G]
    [CommGroup M] [MulDistribMulAction G M] (σ : G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (x : M)
    (hx : (∏ g : G, g • x) = 1) :
    ∃ f : G → M, groupCohomology.IsMulCocycle₁ f ∧ f σ = x := by
  obtain ⟨F, hFσ, hright⟩ := cyclic_semidirect_lift σ hσ x
    (cyclic_semidirect_pow_card_eq_one σ hσ x hx)
  let f : G → M := fun g => (F g).left
  refine ⟨f, ?_, ?_⟩
  · intro g h
    change (F (g * h)).left = g • (F h).left * (F g).left
    rw [map_mul, SemidirectProduct.mul_left]
    have hrg : (F g).right = g :=
      congrArg (fun q : G →* G => q g) hright
    rw [hrg]
    change (F g).left * g • (F h).left = g • (F h).left * (F g).left
    exact mul_comm _ _
  · simpa [f] using congrArg SemidirectProduct.left hFσ
section Units
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
theorem unitsMap_algebraMap_norm [IsGalois K L] (x : Lˣ) :
    Units.map (algebraMap K L : K →* L) (Units.map (Algebra.norm K : L →* K) x) =
      mulNorm (L ≃ₐ[K] L) Lˣ x := by
  apply Units.ext
  simp only [Units.coe_map, mulNorm_apply, Units.coe_prod, AlgEquiv.smul_units_def]
  exact Algebra.norm_eq_prod_automorphisms (K := K) (x : L)
def tateZeroUnitsEquiv [IsGalois K L] :
    TateZero (TopRepMulAction (L ≃ₐ[K] L) Lˣ) ≃+
      Additive (Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) :=
  tateZeroEquivOfFixed (Units.map (algebraMap K L : K →* L))
    (Units.map_injective (algebraMap K L).injective) range_unitsMap_algebraMap
    (Units.map (Algebra.norm K : L →* K)) unitsMap_algebraMap_norm
theorem subsingleton_tateNegOne_units [IsCyclic (L ≃ₐ[K] L)] :
    Subsingleton
      (TateNegOne (TopRepMulAction (L ≃ₐ[K] L) Lˣ)) := by
  let ρ := TopRepMulAction (L ≃ₐ[K] L) Lˣ
  have hzero (z : TateNegOne ρ) : z = 0 := by
    refine Submodule.Quotient.induction_on (augmentationSubmodule ρ) z ?_
    intro x
    apply (TateNegOne.mk_eq_zero_iff ρ x).2
    rw [mem_coinvariantsKer_ofMulDistribMulAction]
    obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
    have hx : mulNorm (L ≃ₐ[K] L) Lˣ x.val.toMul = 1 := by
      have h := x.property
      change ρ.norm x.val = 0 at h
      rw [norm_ofMulDistribMulAction] at h
      exact congrArg Additive.toMul h
    obtain ⟨f, hf, hfσ⟩ := cyclic_cocycle_of_norm_one σ hσ x.val.toMul
      (by simpa only [mulNorm_apply] using hx)
    obtain ⟨c, hc⟩ :=
      groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
    apply Subgroup.subset_closure
    exact ⟨σ, c, (hc σ).trans hfσ⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
theorem herbrandQuotient_units [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    herbrandQuotient (TopRepMulAction (L ≃ₐ[K] L) Lˣ) =
      Nat.card (Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) := by
  rw [herbrandQuotient_eq_card_tateZero _ subsingleton_tateNegOne_units]
  exact_mod_cast Nat.card_congr (tateZeroUnitsEquiv (K := K) (L := L)).toEquiv
end Units
end Representation
end SIC
end
end
