import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P044
import Conjectures.QuantumProblems.SicAllDimensions.P052
import Conjectures.QuantumProblems.SicAllDimensions.P053
import Conjectures.QuantumProblems.SicAllDimensions.P058
import Conjectures.QuantumProblems.SicAllDimensions.P061
import Conjectures.QuantumProblems.SicAllDimensions.P062

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped IsMulCommutative
namespace SIC
private theorem autToPow_eq_one_of_fix {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {M : ℕ} [NeZero M] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ M) (h : Ω ≃ₐ[K] Ω) (hfix : h ζ = ζ) :
    hζ.autToPow K h = 1 := by
  apply Units.ext
  apply ZMod.val_injective M
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  calc
    ζ ^ (hζ.autToPow K h : ZMod M).val = h ζ := hζ.autToPow_spec K h
    _ = ζ := hfix
    _ = ζ ^ ((1 : (ZMod M)ˣ) : ZMod M).val := by
      simpa only [map_one, AlgEquiv.one_apply] using
        (hζ.autToPow_spec K (1 : Ω ≃ₐ[K] Ω)).symm
variable {K L Ω : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field Ω] [NumberField Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
private theorem aut_zpow_eq_one_of_finrank_dvd [IsGalois K L]
    (a : L ≃ₐ[K] L) (i : ℤ) (hi : (Module.finrank K L : ℤ) ∣ i) : a ^ i = 1 := by
  rcases hi with ⟨m, rfl⟩
  rw [zpow_mul, zpow_natCast]
  have hcard : a ^ Module.finrank K L = 1 := by
    rw [← IsGalois.card_aut_eq_finrank K L]
    exact pow_card_eq_one'
  simp [hcard]
private theorem auxiliary_group_fixes_L [IsGalois K L] [IsAbelianGalois K Ω]
    {M : ℕ} [NeZero M] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    (g : Ω ≃ₐ[K] Ω) (t : (ZMod M)ˣ) (hgχ : hζ.autToPow K g = t)
    (p : HeightOneSpectrum (𝓞 K))
    (hM : (M : 𝓞 K) ∉ p.asIdeal)
    (hind : IsIndependentResidue (Module.finrank K L) (Ideal.absNorm p.asIdeal) t)
    (h : Ω ≃ₐ[K] Ω) (hH : h ∈ Subgroup.closure {g, frobeniusAt Ω p})
    (hζfix : h ζ = ζ) : h.restrictNormal L = 1 := by
  have hχ : hζ.autToPow K h = 1 := autToPow_eq_one_of_fix hζ h hζfix
  obtain ⟨i, j, hij⟩ := (Subgroup.mem_closure_pair.mp hH)
  let φ := frobeniusAt Ω p
  have hχφ : ((hζ.autToPow K φ : (ZMod M)ˣ) : ZMod M) =
      Ideal.absNorm p.asIdeal := autToPow_frobeniusAt hζ p hM
  have hprod : t ^ i * (hζ.autToPow K φ) ^ j = 1 := by
    have hmap := congrArg (hζ.autToPow K) hij
    simpa only [map_mul, map_zpow, hgχ, hχ] using hmap
  have hind' : (Module.finrank K L : ℤ) ∣ j ∧
      (Module.finrank K L : ℤ) ∣ i :=
    hind (hζ.autToPow K φ) hχφ j i (by simpa only [mul_comm] using hprod)
  change (AlgEquiv.restrictNormalHom L) h = 1
  rw [← hij, map_mul, map_zpow, map_zpow]
  change (g.restrictNormal L) ^ i * (φ.restrictNormal L) ^ j = 1
  rw [aut_zpow_eq_one_of_finrank_dvd _ _ hind'.2,
    aut_zpow_eq_one_of_finrank_dvd _ _ hind'.1, one_mul]
private theorem auxiliary_fixedField_contains_L [IsGalois K L] [IsAbelianGalois K Ω]
    {M : ℕ} [NeZero M] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    (g : Ω ≃ₐ[K] Ω) (t : (ZMod M)ˣ) (hgχ : hζ.autToPow K g = t)
    (p : HeightOneSpectrum (𝓞 K))
    (hM : (M : 𝓞 K) ∉ p.asIdeal)
    (hind : IsIndependentResidue (Module.finrank K L) (Ideal.absNorm p.asIdeal) t) :
    (IsScalarTower.toAlgHom K L Ω).fieldRange ≤
      IntermediateField.fixedField (Subgroup.closure {g, frobeniusAt Ω p}) ⊔
        IntermediateField.adjoin K {ζ} := by
  let H := Subgroup.closure {g, frobeniusAt Ω p}
  let E := IntermediateField.fixedField H
  let F := (IsScalarTower.toAlgHom K L Ω).fieldRange
  have hsub : (E ⊔ IntermediateField.adjoin K {ζ}).fixingSubgroup ≤
      F.fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    intro h hh
    have hH : h ∈ H := by
      have hhE : h ∈ (IntermediateField.fixedField H).fixingSubgroup := hh.1
      rw [IntermediateField.fixingSubgroup_fixedField] at hhE
      exact hhE
    have hζfix : h ζ = ζ :=
      (IntermediateField.mem_fixingSubgroup_iff _ h).mp hh.2 ζ
        (IntermediateField.subset_adjoin K {ζ} (by simp))
    have hres := auxiliary_group_fixes_L hζ g t hgχ p hM hind h hH hζfix
    rw [← AlgEquiv.ker_restrictNormalHom L]
    exact (MonoidHom.mem_ker).mpr hres
  have hle := (IntermediateField.le_iff_le
    (E ⊔ IntermediateField.adjoin K {ζ}).fixingSubgroup F).mpr hsub
  simpa only [IsGalois.fixedField_fixingSubgroup] using hle
theorem exists_auxiliaryFields [IsGalois K L] [IsAbelianGalois K Ω] {M : ℕ} [NeZero M]
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    (hsurj : Function.Surjective fun g : Ω ≃ₐ[K] Ω ↦ (g.restrictNormal L, hζ.autToPow K g))
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hM : ∀ p ∈ T, (M : 𝓞 K) ∉ p.asIdeal) (t : (ZMod M)ˣ)
    (hind : ∀ p ∈ T, IsIndependentResidue (Module.finrank K L) (Ideal.absNorm p.asIdeal) t)
    (σ : L ≃ₐ[K] L) :
    ∃ (E : HeightOneSpectrum (𝓞 K) → IntermediateField K Ω) (g : Ω ≃ₐ[K] Ω),
      g.restrictNormal L = σ ∧ (∀ p ∈ T, g ∈ (E p).fixingSubgroup) ∧
      (∀ p ∈ T, (IsScalarTower.toAlgHom K L Ω).fieldRange ≤
        E p ⊔ IntermediateField.adjoin K {ζ}) ∧
      ∀ p ∈ T, ∀ P : HeightOneSpectrum (𝓞 (E p)), P.asIdeal.LiesOver p.asIdeal →
        P.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  obtain ⟨g, hg⟩ := hsurj (σ, t)
  have hgL : g.restrictNormal L = σ := congrArg Prod.fst hg
  have hgχ : hζ.autToPow K g = t := congrArg Prod.snd hg
  let H (p : HeightOneSpectrum (𝓞 K)) : Subgroup (Ω ≃ₐ[K] Ω) :=
    Subgroup.closure {g, frobeniusAt Ω p}
  let E (p : HeightOneSpectrum (𝓞 K)) : IntermediateField K Ω :=
    IntermediateField.fixedField (H p)
  refine ⟨E, g, hgL, ?_, ?_, ?_⟩
  · intro p hp
    change g ∈ (IntermediateField.fixedField (H p)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.subset_closure (by simp)
  · intro p hp
    exact auxiliary_fixedField_contains_L hζ g t hgχ p (hM p hp) (hind p hp)
  · intro p hp P hP
    let φ := frobeniusAt Ω p
    have hφE : φ ∈ (E p).fixingSubgroup := by
      change φ ∈ (IntermediateField.fixedField (H p)).fixingSubgroup
      rw [IntermediateField.fixingSubgroup_fixedField]
      exact Subgroup.subset_closure (by simp [φ])
    let Q := FinitePlace.PrimeAbove.place (L := Ω) P (Classical.arbitrary _)
    have : P.asIdeal.LiesOver p.asIdeal := hP
    have : Q.asIdeal.LiesOver p.asIdeal :=
      Ideal.LiesOver.trans Q.asIdeal P.asIdeal p.asIdeal
    have hsplit := (isFrobeniusAt_frobeniusAt p Q.asIdeal).inertiaDeg_eq_one_of_mem_fixingSubgroup
      (E p) hφE
    simpa only [← Ideal.LiesOver.over (P := Q.asIdeal) (p := P.asIdeal)] using hsplit
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
theorem norm_ofFractionalIdeal_mem_congruentSubgroup (m : Ideal (𝓞 K))
    {A : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hA : A ∈ FractionalIdeal.primeTo L
      (FinitePlace.placesAbove (K := K) (L := L) (FinitePlace.modulusSupport m))) :
    norm (K := K) (L := L) (ofFractionalIdeal A) ∈ congruentSubgroup Set.univ m := by
  refine (mem_congruentSubgroup_univ_iff m _).mpr ⟨?_, ?_⟩
  · intro v hv
    rw [infiniteComponent_norm_apply]
    simp_rw [infiniteComponent_ofFractionalIdeal]
    simp
  · intro v hv
    rw [finiteComponent_norm_apply]
    apply Subgroup.prod_mem
    intro w _
    let q := FinitePlace.PrimeAbove.place v w
    have hq : q ∈ FinitePlace.placesAbove (K := K) (L := L)
        (FinitePlace.modulusSupport m) :=
      (FinitePlace.mem_placesAbove _ q).mpr
        (FinitePlace.PrimeAbove.below_place v w ▸ FinitePlace.mem_modulusSupport.mpr hv)
    have hcount := (FractionalIdeal.mem_primeTo_iff.mp hA) q hq
    rw [finiteComponent_ofFractionalIdeal, hcount, zpow_zero, map_one]
    exact one_mem _
private theorem localNorm_mem_ray_of_below (m : Ideal (𝓞 K))
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (u : (w.adicCompletion L)ˣ)
    (h : FinitePlace.localNorm (FinitePlace.below (K := K) w) w u ∈
      FinitePlace.rayUnitGroup m (FinitePlace.below (K := K) w)) :
    FinitePlace.localNorm v w u ∈ FinitePlace.rayUnitGroup m v := by
  have e : FinitePlace.below (K := K) w = v := FinitePlace.below_eq_of_liesOver v w
  cases e
  exact h
omit [NumberField K] [NumberField L] in
private theorem localNorm_pos_of_below (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] (u : w.Completionˣ) (hv : v.IsReal)
    (h : ∀ hw : (InfinitePlace.below (K := K) w).IsReal,
      0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        ((InfinitePlace.localNorm (InfinitePlace.below (K := K) w) w u :
          (InfinitePlace.below (K := K) w).Completionˣ) :
          (InfinitePlace.below (K := K) w).Completion)) :
    0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
      ((InfinitePlace.localNorm v w u : v.Completionˣ) : v.Completion) := by
  have e : InfinitePlace.below (K := K) w = v :=
    InfinitePlace.below_eq_of_liesOver v w
  cases e
  exact h hv
private theorem isOpen_imp_mem {X : Type*} [TopologicalSpace X] (P : Prop)
    {s : Set X} (hs : IsOpen s) : IsOpen {x | P → x ∈ s} := by
  by_cases h : P
  · simp only [h, true_implies]
    exact hs
  · simp [h]
private def jointSupport (m : Ideal (𝓞 K)) (m' : Ideal (𝓞 L)) :
    Finset (HeightOneSpectrum (𝓞 L)) := by
  classical
  exact FinitePlace.placesAbove (K := K) (L := L) (FinitePlace.modulusSupport m) ∪
    FinitePlace.modulusSupport m'
private def jointInfiniteNeighborhood (w : InfinitePlace L)
    (z : NumberField.IdeleGroup (𝓞 L) L) : Set w.Completionˣ :=
  {u | ∀ hw : (InfinitePlace.below (K := K) w).IsReal,
    0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (((InfinitePlace.localNorm (InfinitePlace.below (K := K) w) w)
        (u * infiniteComponent L w z) :
        (InfinitePlace.below (K := K) w).Completionˣ) :
        (InfinitePlace.below (K := K) w).Completion)} ∩
  {u | ∀ hw : w.IsReal,
    0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((u * infiniteComponent L w z : w.Completionˣ) : w.Completion)}
private def jointFiniteNeighborhood (m : Ideal (𝓞 K)) (m' : Ideal (𝓞 L))
    (z : NumberField.IdeleGroup (𝓞 L) L) (w : jointSupport m m') :
    Set (w.1.adicCompletion L)ˣ :=
  {u | w.1 ∈ FinitePlace.placesAbove (K := K) (L := L) (FinitePlace.modulusSupport m) →
    FinitePlace.localNorm (FinitePlace.below (K := K) w.1) w.1
      (u * finiteComponent L w.1 z) ∈
        FinitePlace.rayUnitGroup m (FinitePlace.below (K := K) w.1)} ∩
  {u | w.1 ∈ FinitePlace.modulusSupport m' →
    u * finiteComponent L w.1 z ∈ FinitePlace.rayUnitGroup m' w.1}
omit [NumberField K] in
private theorem isOpen_jointInfiniteNeighborhood (w : InfinitePlace L)
    (z : NumberField.IdeleGroup (𝓞 L) L) :
    IsOpen (jointInfiniteNeighborhood (K := K) w z) := by
  have hnorm := (InfinitePlace.isOpen_positiveUnitGroup
    (InfinitePlace.below (K := K) w)).preimage
      ((InfinitePlace.continuous_localNorm _ _).comp
        (continuous_id.mul_const (infiniteComponent L w z)))
  have hself := (InfinitePlace.isOpen_positiveUnitGroup w).preimage
    (continuous_id.mul_const (infiniteComponent L w z))
  exact hnorm.inter hself
private theorem isOpen_jointFiniteNeighborhood (m : Ideal (𝓞 K)) (m' : Ideal (𝓞 L))
    (z : NumberField.IdeleGroup (𝓞 L) L) (w : jointSupport m m') :
    IsOpen (jointFiniteNeighborhood m m' z w) := by
  have hnorm := isOpen_imp_mem
    (w.1 ∈ FinitePlace.placesAbove (K := K) (L := L) (FinitePlace.modulusSupport m))
    ((FinitePlace.isOpen_rayUnitGroup m (FinitePlace.below (K := K) w.1)).preimage
      ((FinitePlace.continuous_localNorm _ _).comp
        (continuous_id.mul_const (finiteComponent L w.1 z))))
  have hself := isOpen_imp_mem (w.1 ∈ FinitePlace.modulusSupport m')
    ((FinitePlace.isOpen_rayUnitGroup m' w.1).preimage
      (continuous_id.mul_const (finiteComponent L w.1 z)))
  exact hnorm.inter hself
omit [NumberField K] in
private theorem jointInfiniteNeighborhood_nonempty (w : InfinitePlace L)
    (z : NumberField.IdeleGroup (𝓞 L) L) :
    (jointInfiniteNeighborhood (K := K) w z).Nonempty := by
  refine ⟨(infiniteComponent L w z)⁻¹, ?_, ?_⟩
  · intro hw
    simp
  · intro hw
    simp
private theorem jointFiniteNeighborhood_nonempty (m : Ideal (𝓞 K)) (m' : Ideal (𝓞 L))
    (z : NumberField.IdeleGroup (𝓞 L) L) (w : jointSupport m m') :
    (jointFiniteNeighborhood m m' z w).Nonempty := by
  refine ⟨(finiteComponent L w.1 z)⁻¹, ?_, ?_⟩
  · intro _
    simp
  · intro _
    simp
private theorem exists_joint_local_conditions (m : Ideal (𝓞 K)) (m' : Ideal (𝓞 L))
    (z : NumberField.IdeleGroup (𝓞 L) L) :
    ∃ b : Lˣ, (∀ w : InfinitePlace L,
      Units.map (algebraMap L w.Completion : L →* w.Completion) b ∈
        jointInfiniteNeighborhood (K := K) w z) ∧
      ∀ w : jointSupport m m',
        Units.map (algebraMap L (w.1.adicCompletion L) : L →* w.1.adicCompletion L) b ∈
          jointFiniteNeighborhood m m' z w := by
  exact exists_units_map_mem_of_isOpen (jointSupport m m')
    (fun w => isOpen_jointInfiniteNeighborhood w z)
    (fun w => isOpen_jointFiniteNeighborhood m m' z w)
    (fun w => jointInfiniteNeighborhood_nonempty w z)
    (fun w => jointFiniteNeighborhood_nonempty m m' z w)
theorem exists_mul_mem_congruentSubgroup_norm_mem (m : Ideal (𝓞 K)) (m' : Ideal (𝓞 L))
    (z : NumberField.IdeleGroup (𝓞 L) L) :
    ∃ b : Lˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b * z ∈ congruentSubgroup Set.univ m' ∧
      norm (K := K) (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b * z) ∈
        congruentSubgroup Set.univ m := by
  classical
  obtain ⟨b, hbI, hbF⟩ := exists_joint_local_conditions (K := K) (L := L) m m' z
  refine ⟨b, (mem_congruentSubgroup_univ_iff m' _).mpr ⟨?_, ?_⟩,
    (mem_congruentSubgroup_univ_iff m _).mpr ⟨?_, ?_⟩⟩
  · intro w hw
    have hbw := (hbI w).2 hw
    rw [map_mul, infiniteComponent_unitEmbedding, Units.val_mul]
    exact hbw
  · intro w hw
    have hwS : w ∈ FinitePlace.modulusSupport m' := FinitePlace.mem_modulusSupport.mpr hw
    have hwU : w ∈ jointSupport m m' := Finset.mem_union.mpr (Or.inr hwS)
    have hbw := (hbF ⟨w, hwU⟩).2 hwS
    rw [map_mul, finiteComponent_unitEmbedding]
    exact hbw
  · intro v hv
    rw [infiniteComponent_norm_apply]
    rw [Units.coe_prod, map_prod]
    apply Finset.prod_pos
    intro w _
    have : w.1.LiesOver v := w.2
    have hw := (hbI w.1).1
    rw [map_mul, infiniteComponent_unitEmbedding]
    exact localNorm_pos_of_below v w.1 _ hv hw
  · intro v hv
    rw [finiteComponent_norm_apply]
    apply Subgroup.prod_mem
    intro w _
    let q := FinitePlace.PrimeAbove.place v w
    have hbelow : FinitePlace.below (K := K) q = v :=
      FinitePlace.PrimeAbove.below_place v w
    have hqT : q ∈ FinitePlace.placesAbove (K := K) (L := L)
        (FinitePlace.modulusSupport m) :=
      (FinitePlace.mem_placesAbove _ q).mpr
        (hbelow ▸ FinitePlace.mem_modulusSupport.mpr hv)
    have hqU : q ∈ jointSupport m m' := Finset.mem_union.mpr (Or.inl hqT)
    have hw := (hbF ⟨q, hqU⟩).1 hqT
    rw [map_mul, finiteComponent_unitEmbedding]
    exact localNorm_mem_ray_of_below m v q _ hw
theorem exists_norm_mul_mem_congruentSubgroup (m : Ideal (𝓞 K))
    (z : NumberField.IdeleGroup (𝓞 L) L) :
    ∃ b : Lˣ, norm (K := K) (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b * z) ∈
      congruentSubgroup Set.univ m := by
  obtain ⟨b, _, hb⟩ := exists_mul_mem_congruentSubgroup_norm_mem (K := K) (L := L) m ⊤ z
  exact ⟨b, hb⟩
theorem relIndex_congruentSubgroup_inf (m : Ideal (𝓞 K)) :
    (congruentSubgroup Set.univ m ⊓ (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)).relIndex (congruentSubgroup Set.univ m) =
      Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (IdeleClassGroup.norm (K := K) (L := L)).range) := by
  let H := congruentSubgroup Set.univ m
  let C := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (norm (K := K) (L := L)).range
  have hsup : H ⊔ C = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨a, ha⟩ := exists_unitEmbedding_mul_mem_congruentSubgroup Set.univ m x
    have hp : (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹ ∈ C :=
      (le_sup_left : NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ≤ C)
        (show (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹ ∈
        NumberField.IdeleGroup.principalSubgroup (𝓞 K) K from
          ⟨a⁻¹, by simp⟩)
    exact Subgroup.mem_sup.mpr ⟨_, ha, _, hp, by simp [mul_assoc, mul_comm]⟩
  change (H ⊓ C).relIndex H = _
  rw [inf_comm, Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right H C,
    hsup, Subgroup.relIndex_top_right, Subgroup.index_eq_card]
  exact Nat.card_congr (IdeleClassGroup.normResidueEquiv (K := K) (L := L)).toEquiv
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.InfinitePlace SIC.LiesOverCompat
namespace SIC.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
def freePowerSubgroup (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
  sSubgroup (K := K) (L := K) S ⊓
    ((⨅ v : InfinitePlace K, ⨅ (_ : v ∉ I),
        (powMonoidHom n : v.Completionˣ →* v.Completionˣ).range.comap (infiniteComponent K v)) ⊓
      ⨅ v ∈ S, ⨅ (_ : v ∉ T),
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range.comap
          (finiteComponent K v))
theorem mem_freePowerSubgroup (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ freePowerSubgroup n S I T ↔
      x ∈ sSubgroup (K := K) (L := K) S ∧
        (∀ v ∉ I, ∃ y : v.Completionˣ, y ^ n = infiniteComponent K v x) ∧
          ∀ v ∈ S, v ∉ T → ∃ y : (v.adicCompletion K)ˣ, y ^ n = finiteComponent K v x := by
  simp only [freePowerSubgroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply]
theorem freePowerSubgroup_le_sSubgroup (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    freePowerSubgroup n S I T ≤ sSubgroup (K := K) (L := K) S :=
  inf_le_left
theorem fg_comap_freePowerSubgroup (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    ((freePowerSubgroup n S I T).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)).FG := by
  let B := (freePowerSubgroup n S I T).comap
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)
  have hle : B ≤ sUnits (K := K) (L := K) S :=
    Subgroup.comap_mono (freePowerSubgroup_le_sSubgroup n S I T)
  let f : Additive B →ₗ[ℤ] Additive (sUnits (K := K) (L := K) S) :=
    ((Subgroup.inclusion hle).toAdditive).toIntLinearMap
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun x : Additive (sUnits (K := K) (L := K) S) => x.toMul.1) h
  have hfinite : Module.Finite ℤ (Additive B) := Module.Finite.of_injective f hf
  exact (Group.fg_iff_subgroup_fg B).1
    (GroupFG.iff_add_fg.2 (Module.Finite.iff_addGroup_fg.1 hfinite))
open scoped Classical in
def powerSubgroup (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
  sSubgroup (K := K) (L := K) (S ∪ T) ⊓
    (powMonoidHom n :
      InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ) →*
      InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ)).range.comap
        (selectedComponents S)
open scoped Classical in
theorem mem_powerSubgroup (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ powerSubgroup n S T ↔
      (∀ v, v ∉ S ∪ T → finiteComponent K v x ∈ FinitePlace.unitGroup v) ∧
      (∀ v, ∃ y : v.Completionˣ, y ^ n = infiniteComponent K v x) ∧
      (∀ v ∈ S, ∃ y : (v.adicCompletion K)ˣ, y ^ n = finiteComponent K v x) := by
  classical
  simp only [powerSubgroup, Subgroup.mem_inf, mem_sSubgroup, FinitePlace.below_self,
    Subgroup.mem_comap, MonoidHom.mem_range]
  constructor
  · rintro ⟨hu, ⟨y, hy⟩⟩
    refine ⟨hu, fun v => ⟨y.1 v, ?_⟩, fun v hv => ⟨y.2 ⟨v, hv⟩, ?_⟩⟩
    · exact congrArg (fun z => z.1 v) hy
    · exact congrArg (fun z => z.2 ⟨v, hv⟩) hy
  · rintro ⟨hu, hi, hf⟩
    choose yi hyi using hi
    choose yf hyf using fun v : S => hf v.1 v.2
    refine ⟨hu, ⟨(yi, yf), ?_⟩⟩
    exact Prod.ext (funext hyi) (funext hyf)
open scoped Classical in
theorem powerSubgroup_le_sSubgroup (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    powerSubgroup n S T ≤ sSubgroup (K := K) (L := K) (S ∪ T) :=
  inf_le_left
open scoped Classical in
theorem pow_mem_powerSubgroup (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    {x : NumberField.IdeleGroup (𝓞 K) K}
    (hx : x ∈ sSubgroup (K := K) (L := K) (S ∪ T)) :
    x ^ n ∈ powerSubgroup n S T := by
  refine ⟨(sSubgroup (K := K) (L := K) (S ∪ T)).pow_mem hx n, ?_⟩
  exact ⟨selectedComponents S x, (map_pow (selectedComponents S) x n).symm⟩
theorem freePowerSubgroup_le_range_norm {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (hdegree : Module.finrank K L ∣ n)
    (hi : ∀ v ∈ I, ∀ w : SIC.InfinitePlace.PlaceAbove (L := L) v,
      Module.finrank v.Completion w.val.Completion = 1)
    (hf : ∀ v ∈ S, v ∈ T → ∀ w : FinitePlace.PrimeAbove (L := L) v,
      Module.finrank (v.adicCompletion K)
        ((FinitePlace.PrimeAbove.place v w).adicCompletion L) = 1)
    (hu : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ w : FinitePlace.PrimeAbove (L := L) v,
        (FinitePlace.PrimeAbove.place v w).asIdeal.ramificationIdx (𝓞 K) = 1) :
    freePowerSubgroup n S I T ≤ (norm (K := K) (L := L)).range := by
  classical
  let wi : ∀ v : InfinitePlace K, SIC.InfinitePlace.PlaceAbove (L := L) v :=
    fun _ => Classical.choice inferInstance
  let wf : ∀ v : HeightOneSpectrum (𝓞 K), FinitePlace.PrimeAbove (L := L) v :=
    fun _ => Classical.choice inferInstance
  intro x hx
  obtain ⟨hxS, hxI, hxT⟩ := (mem_freePowerSubgroup n S I T x).1 hx
  apply (mem_range_norm_iff wi wf x).2
  constructor
  · intro v
    by_cases hv : v ∈ I
    · exact SIC.InfinitePlace.localNorm_surjective_of_finrank_eq_one v (wi v).1
        (hi v hv (wi v)) (infiniteComponent K v x)
    · obtain ⟨y, hy⟩ := hxI v hv
      rw [← hy]
      exact SIC.InfinitePlace.pow_mem_range_localNorm v (wi v).1
        ((SIC.InfinitePlace.finrank_dvd_finrank v (wi v).1).trans hdegree) y
  · intro v
    by_cases hvS : v ∈ S
    · by_cases hvT : v ∈ T
      · exact FinitePlace.localNorm_surjective_of_finrank_eq_one v
          (FinitePlace.PrimeAbove.place v (wf v)) (hf v hvS hvT (wf v))
          (finiteComponent K v x)
      · obtain ⟨y, hy⟩ := hxT v hvS hvT
        rw [← hy]
        exact FinitePlace.pow_mem_range_localNorm v
          (FinitePlace.PrimeAbove.place v (wf v))
          ((FinitePlace.finrank_dvd_finrank v
            (FinitePlace.PrimeAbove.place v (wf v))).trans hdegree) y
    · exact FinitePlace.unitGroup_le_range_localNorm v
        (FinitePlace.PrimeAbove.place v (wf v)) (hu v hvS (wf v))
          ((mem_sSubgroup (K := K) (L := K) S x).1 hxS v
            (by simpa only [FinitePlace.below_self] using hvS))
open scoped Classical in
theorem powerSubgroup_eq_freePowerSubgroup (n : ℕ)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    powerSubgroup n S T = freePowerSubgroup n (S ∪ T) ∅ (↑T \ ↑S) := by
  ext x
  classical
  rw [mem_powerSubgroup, mem_freePowerSubgroup]
  simp only [mem_sSubgroup, FinitePlace.below_self, Set.mem_sdiff, Set.mem_empty_iff_false,
    not_false_eq_true, true_imp_iff, Finset.mem_coe]
  constructor
  · rintro ⟨hu, hi, hf⟩
    refine ⟨hu, fun v => hi v, ?_⟩
    intro v hv hnot
    exact hf v (by
      by_contra hs
      exact hnot ⟨(Finset.mem_union.mp hv).resolve_left hs, hs⟩)
  · rintro ⟨hu, hi, hf⟩
    refine ⟨hu, hi, ?_⟩
    intro v hv
    exact hf v (Finset.mem_union_left T hv) (by simp [hv])
open scoped Classical in
theorem powerSubgroup_le_range_norm {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (n : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hdegree : Module.finrank K L ∣ n)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ w : FinitePlace.PrimeAbove (L := L) v,
        (FinitePlace.PrimeAbove.place v w).asIdeal.ramificationIdx (𝓞 K) = 1)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ T →
      ∀ w : FinitePlace.PrimeAbove (L := L) v,
        Module.finrank (v.adicCompletion K)
          ((FinitePlace.PrimeAbove.place v w).adicCompletion L) = 1) :
    powerSubgroup n S T ≤ (norm (K := K) (L := L)).range := by
  rw [powerSubgroup_eq_freePowerSubgroup]
  apply freePowerSubgroup_le_range_norm n (S ∪ T) ∅ (↑T \ ↑S) hdegree
  · simp
  · intro v _ hv w
    exact hsplit v hv.1 w
  · intro v hv w
    exact hunram v (fun hs => hv (Finset.mem_union_left T hs)) w
def awayUnitSubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
  awaySubgroup S ⊓ sSubgroup (K := K) (L := K) S
theorem mem_awayUnitSubgroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ awayUnitSubgroup S ↔
      (∀ v, infiniteComponent K v x = 1) ∧ (∀ v ∈ S, finiteComponent K v x = 1) ∧
        ∀ v ∉ S, finiteComponent K v x ∈ FinitePlace.unitGroup v := by
  simp only [awayUnitSubgroup, Subgroup.mem_inf, mem_awaySubgroup, mem_sSubgroup,
    FinitePlace.below_self, and_assoc]
theorem awayUnitSubgroup_eq_freePowerSubgroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    awayUnitSubgroup S = freePowerSubgroup 0 S ∅ ∅ := by
  ext x
  simp [mem_awayUnitSubgroup, mem_freePowerSubgroup, mem_sSubgroup,
    FinitePlace.below_self, eq_comm]
  tauto
theorem awayUnitSubgroup_anti {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    awayUnitSubgroup T ≤ awayUnitSubgroup S := by
  intro x hx
  obtain ⟨hi, hf, hu⟩ := (mem_awayUnitSubgroup T x).1 hx
  apply (mem_awayUnitSubgroup S x).2
  refine ⟨hi, fun v hv ↦ hf v (h hv), fun v hv ↦ ?_⟩
  by_cases hT : v ∈ T
  · rw [hf v hT]
    exact (FinitePlace.unitGroup v).one_mem
  · exact hu v hT
theorem powerSubgroup_le_pow_sup (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    powerSubgroup n S ∅ ≤
      (powMonoidHom n : NumberField.IdeleGroup (𝓞 K) K →* NumberField.IdeleGroup (𝓞 K) K).range ⊔
        awayUnitSubgroup S := by
  classical
  intro b hb
  obtain ⟨hu, ⟨y, hy⟩⟩ := hb
  let c := selectedSection S y
  have hselected : selectedComponents S (c ^ n) = selectedComponents S b := by
    rw [map_pow, selectedComponents_section]
    exact hy
  have hker : (c ^ n)⁻¹ * b ∈ awaySubgroup S := by
    change selectedComponents S ((c ^ n)⁻¹ * b) = 1
    rw [map_mul, map_inv, hselected, inv_mul_cancel]
  have haway : (c ^ n)⁻¹ * b ∈ awayUnitSubgroup S := by
    obtain ⟨hi, hf⟩ := (mem_awaySubgroup S _).1 hker
    apply (mem_awayUnitSubgroup S _).2
    refine ⟨hi, hf, fun v hv ↦ ?_⟩
    rw [map_mul, map_inv, map_pow,
      finiteComponent_selectedSection_of_notMem S y v hv]
    simpa only [one_pow, inv_one, one_mul] using
      (mem_sSubgroup (K := K) (L := K) (S ∪ ∅) b).1 hu v (by
        simpa only [Finset.union_empty, FinitePlace.below_self] using hv)
  have hpow : c ^ n ∈ (powMonoidHom n : NumberField.IdeleGroup (𝓞 K) K →*
      NumberField.IdeleGroup (𝓞 K) K).range := ⟨c, rfl⟩
  have hmul := ((powMonoidHom n : NumberField.IdeleGroup (𝓞 K) K →*
      NumberField.IdeleGroup (𝓞 K) K).range ⊔ awayUnitSubgroup S).mul_mem
        (Subgroup.mem_sup_left hpow) (Subgroup.mem_sup_right haway)
  convert hmul using 1
  group
theorem awayUnitSubgroup_le_range_norm {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S) :
    awayUnitSubgroup S ≤ (norm (K := K) (L := L)).range := by
  rw [awayUnitSubgroup_eq_freePowerSubgroup]
  apply freePowerSubgroup_le_range_norm 0 S ∅ ∅ (dvd_zero _)
  · simp
  · simp
  · intro v hv w
    exact FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS
      (FinitePlace.PrimeAbove.place v w)
      (by simpa only [FinitePlace.PrimeAbove.below_place] using hv)
theorem map_awayUnitSubgroup_le_range_norm {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S) :
    (awayUnitSubgroup S).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range := by
  calc
    (awayUnitSubgroup S).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤
      ((norm (K := K) (L := L)).range).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) :=
          Subgroup.map_mono (awayUnitSubgroup_le_range_norm S hS)
    _ = (IdeleClassGroup.norm (K := K) (L := L)).range :=
      IdeleClassGroup.map_mk_range_norm
theorem map_powerSubgroup_le {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 K)))
    {H : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hpow : ∀ x : NumberField.IdeleClassGroup (𝓞 K) K, x ^ n ∈ H)
    (haway : (awayUnitSubgroup S).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤ H) :
    (powerSubgroup n S ∅).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤ H := by
  let q : NumberField.IdeleGroup (𝓞 K) K →*
      NumberField.IdeleClassGroup (𝓞 K) K :=
    QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
  have hpowrange :
      ((powMonoidHom n : NumberField.IdeleGroup (𝓞 K) K →*
        NumberField.IdeleGroup (𝓞 K) K).range).map q ≤ H := by
    rintro z ⟨a, ⟨b, rfl⟩, rfl⟩
    simpa only [powMonoidHom_apply, map_pow] using hpow (q b)
  have hsup :
      ((powMonoidHom n : NumberField.IdeleGroup (𝓞 K) K →*
        NumberField.IdeleGroup (𝓞 K) K).range ⊔ awayUnitSubgroup S).map q ≤ H := by
    rw [Subgroup.map_sup]
    exact sup_le hpowrange haway
  change (powerSubgroup n S ∅).map q ≤ H
  intro z hz
  obtain ⟨b, hb, rfl⟩ := (Subgroup.mem_map).1 hz
  exact hsup ((Subgroup.mem_map).2 ⟨b, (powerSubgroup_le_pow_sup n S) hb, rfl⟩)
theorem map_norm_awayUnitSubgroup_le {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (awayUnitSubgroup (K := L) (FinitePlace.placesAbove (L := L) S)).map
      (norm (K := K) (L := L)) ≤ awayUnitSubgroup S := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hi, hf, hu⟩ := (mem_awayUnitSubgroup
    (K := L) (FinitePlace.placesAbove (L := L) S) y).1 hy
  apply (mem_awayUnitSubgroup S _).2
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [infiniteComponent_norm_apply]
    apply Finset.prod_eq_one
    intro w _
    rw [hi w.1, map_one]
  · rw [finiteComponent_norm_apply]
    apply Finset.prod_eq_one
    intro w _
    rw [hf _ ((FinitePlace.mem_placesAbove S _).2 (by
      simpa only [FinitePlace.PrimeAbove.below_place] using hv)), map_one]
  · rw [finiteComponent_norm_apply]
    apply (FinitePlace.unitGroup v).prod_mem
    intro w _
    apply (FinitePlace.localNorm_mem_unitGroup_iff v _).2
    apply hu
    rw [FinitePlace.mem_placesAbove, FinitePlace.PrimeAbove.below_place]
    exact hv
theorem freePowerSubgroup_empty (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    freePowerSubgroup n S ∅ ∅ = powerSubgroup n S ∅ := by
  ext x
  simp [mem_freePowerSubgroup, mem_powerSubgroup, mem_sSubgroup, FinitePlace.below_self]
theorem freePowerSubgroup_univ (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    freePowerSubgroup n S Set.univ Set.univ = sSubgroup (K := K) (L := K) S := by
  ext x
  simp [mem_freePowerSubgroup]
theorem freePowerSubgroup_inf (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I I' : Set (InfinitePlace K)) (T T' : Set (HeightOneSpectrum (𝓞 K))) :
    freePowerSubgroup n S I T ⊓ freePowerSubgroup n S I' T' =
      freePowerSubgroup n S (I ∩ I') (T ∩ T') := by
  ext x
  simp only [Subgroup.mem_inf, mem_freePowerSubgroup]
  constructor
  · rintro ⟨⟨hu, hi, hf⟩, ⟨_, hi', hf'⟩⟩
    refine ⟨hu, fun v hv ↦ ?_, fun v hS hv ↦ ?_⟩
    · rcases not_and_or.mp hv with h | h
      · exact hi v h
      · exact hi' v h
    · rcases not_and_or.mp hv with h | h
      · exact hf v hS h
      · exact hf' v hS h
  · rintro ⟨hu, hi, hf⟩
    refine ⟨⟨hu, fun v hv ↦ hi v ?_, fun v hS hv ↦ hf v hS ?_⟩,
      ⟨hu, fun v hv ↦ hi v ?_, fun v hS hv ↦ hf v hS ?_⟩⟩ <;>
      simp_all
private def selectedFreePart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) : NumberField.IdeleGroup (𝓞 K) K := by
  classical
  exact selectedSection S
    ((fun v ↦ if v ∈ I then infiniteComponent K v x else 1),
      fun v : S ↦ if v.1 ∈ T then finiteComponent K v.1 x else 1)
open scoped Classical in
private theorem selectedComponents_selectedFreePart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    selectedComponents S (selectedFreePart S I T x) =
      ((fun v ↦ if v ∈ I then infiniteComponent K v x else 1),
        fun v : S ↦ if v.1 ∈ T then finiteComponent K v.1 x else 1) := by
  classical
  exact selectedComponents_section S _
open scoped Classical in
private theorem infiniteComponent_selectedFreePart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) (v : InfinitePlace K) :
    infiniteComponent K v (selectedFreePart S I T x) =
      if v ∈ I then infiniteComponent K v x else 1 := by
  exact congrArg (fun c : InfiniteLocalIdele K ×
      (∀ w : S, (w.1.adicCompletion K)ˣ) ↦ c.1 v)
    (selectedComponents_selectedFreePart S I T x)
open scoped Classical in
private theorem finiteComponent_selectedFreePart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) :
    finiteComponent K v (selectedFreePart S I T x) =
      if v ∈ T then finiteComponent K v x else 1 := by
  exact congrArg (fun c : InfiniteLocalIdele K ×
      (∀ w : S, (w.1.adicCompletion K)ˣ) ↦ c.2 ⟨v, hv⟩)
    (selectedComponents_selectedFreePart S I T x)
private theorem finiteComponent_selectedFreePart_of_notMem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ S) : finiteComponent K v (selectedFreePart S I T x) = 1 := by
  unfold selectedFreePart
  exact finiteComponent_selectedSection_of_notMem S _ v hv
private theorem selectedFreePart_split (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I I' : Set (InfinitePlace K)) (T T' : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K)
    (hx : x ∈ freePowerSubgroup n S (I ∪ I') (T ∪ T')) :
    selectedFreePart S I T x ∈ freePowerSubgroup n S I T ∧
      (selectedFreePart S I T x)⁻¹ * x ∈ freePowerSubgroup n S I' T' := by
  classical
  obtain ⟨hu, hi, hf⟩ := (mem_freePowerSubgroup n S (I ∪ I') (T ∪ T') x).1 hx
  have hpart : selectedFreePart S I T x ∈ freePowerSubgroup n S I T := by
    apply (mem_freePowerSubgroup n S I T _).2
    refine ⟨?_, ?_, ?_⟩
    · apply (mem_sSubgroup (K := K) (L := K) S _).2
      intro v hv
      have hv' : v ∉ S := by simpa only [FinitePlace.below_self] using hv
      rw [finiteComponent_selectedFreePart_of_notMem S I T x v hv']
      exact (FinitePlace.unitGroup v).one_mem
    · intro v hv
      refine ⟨1, ?_⟩
      rw [infiniteComponent_selectedFreePart]
      simp [hv]
    · intro v hvS hvT
      refine ⟨1, ?_⟩
      rw [finiteComponent_selectedFreePart S I T x v hvS]
      simp [hvT]
  refine ⟨hpart, (mem_freePowerSubgroup n S I' T' _).2 ⟨?_, ?_, ?_⟩⟩
  · exact (sSubgroup (K := K) (L := K) S).mul_mem
      ((sSubgroup (K := K) (L := K) S).inv_mem
        ((freePowerSubgroup_le_sSubgroup n S I T) hpart)) hu
  · intro v hvI'
    by_cases hvI : v ∈ I
    · refine ⟨1, ?_⟩
      rw [map_mul, map_inv, infiniteComponent_selectedFreePart]
      simp [hvI]
    · have hnone : v ∉ I ∪ I' := by simp [hvI, hvI']
      obtain ⟨y, hy⟩ := hi v hnone
      refine ⟨y, ?_⟩
      rw [map_mul, map_inv, infiniteComponent_selectedFreePart]
      simpa [hvI] using hy
  · intro v hvS hvT'
    by_cases hvT : v ∈ T
    · refine ⟨1, ?_⟩
      rw [map_mul, map_inv, finiteComponent_selectedFreePart S I T x v hvS]
      simp [hvT]
    · have hnone : v ∉ T ∪ T' := by simp [hvT, hvT']
      obtain ⟨y, hy⟩ := hf v hvS hnone
      refine ⟨y, ?_⟩
      rw [map_mul, map_inv, finiteComponent_selectedFreePart S I T x v hvS]
      simpa [hvT] using hy
theorem freePowerSubgroup_sup (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I I' : Set (InfinitePlace K)) (T T' : Set (HeightOneSpectrum (𝓞 K))) :
    freePowerSubgroup n S I T ⊔ freePowerSubgroup n S I' T' =
      freePowerSubgroup n S (I ∪ I') (T ∪ T') := by
  have hleft : freePowerSubgroup n S I T ≤
      freePowerSubgroup n S (I ∪ I') (T ∪ T') := by
    intro x hx
    obtain ⟨hu, hi, hf⟩ := (mem_freePowerSubgroup n S I T x).1 hx
    exact (mem_freePowerSubgroup n S (I ∪ I') (T ∪ T') x).2
      ⟨hu, fun v hv ↦ hi v (fun h ↦ hv (Or.inl h)),
        fun v hS hv ↦ hf v hS (fun h ↦ hv (Or.inl h))⟩
  have hright : freePowerSubgroup n S I' T' ≤
      freePowerSubgroup n S (I ∪ I') (T ∪ T') := by
    intro x hx
    obtain ⟨hu, hi, hf⟩ := (mem_freePowerSubgroup n S I' T' x).1 hx
    exact (mem_freePowerSubgroup n S (I ∪ I') (T ∪ T') x).2
      ⟨hu, fun v hv ↦ hi v (fun h ↦ hv (Or.inr h)),
        fun v hS hv ↦ hf v hS (fun h ↦ hv (Or.inr h))⟩
  apply le_antisymm (sup_le hleft hright)
  intro x hx
  obtain ⟨hfirst, hsecond⟩ := selectedFreePart_split n S I I' T T' x hx
  have h := (freePowerSubgroup n S I T ⊔ freePowerSubgroup n S I' T').mul_mem
    (Subgroup.mem_sup_left hfirst) (Subgroup.mem_sup_right hsecond)
  convert h using 1
  group
open scoped Classical in
private theorem selectedFreePart_eq_prod (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    selectedFreePart S I T x =
      (∏ v : InfinitePlace K, NumberField.IdeleGroup.ofCompletion (𝓞 K) K v
        (if v ∈ I then infiniteComponent K v x else 1)) *
      ∏ v : S, NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v.1
        (if v.1 ∈ T then finiteComponent K v.1 x else 1) := by
  classical
  apply ext K
  · intro v
    rw [infiniteComponent_selectedFreePart, map_mul, map_prod, map_prod]
    simp only [infiniteComponent_ofAdicCompletion, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single v]
    · exact (infiniteComponent_ofCompletion_self K v _).symm
    · intro w _ hw
      exact infiniteComponent_ofCompletion_of_ne K v w (Ne.symm hw) _
    · simp
  · intro v
    by_cases hv : v ∈ S
    · rw [finiteComponent_selectedFreePart S I T x v hv, map_mul, map_prod, map_prod]
      simp only [finiteComponent_ofCompletion, Finset.prod_const_one, one_mul]
      rw [Finset.prod_eq_single ⟨v, hv⟩]
      · exact (finiteComponent_ofAdicCompletion_self K v _).symm
      · intro w _ hw
        exact finiteComponent_ofAdicCompletion_of_ne K w.1 v
          (fun h ↦ hw (Subtype.ext h.symm)) _
      · simp
    · rw [finiteComponent_selectedFreePart_of_notMem S I T x v hv,
        map_mul, map_prod, map_prod]
      simp only [finiteComponent_ofCompletion, Finset.prod_const_one, one_mul]
      symm
      apply Finset.prod_eq_one
      intro w _
      exact finiteComponent_ofAdicCompletion_of_ne K w.1 v
        (fun h ↦ hv (h ▸ w.2)) _
private theorem selectedFreePart_class_mem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K)
    {H : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hinf : ∀ v ∈ I, (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v).range ≤ H)
    (hfin : ∀ v ∈ S, v ∈ T →
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤ H) :
    (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K))
      (selectedFreePart S I T x) ∈ H := by
  classical
  let q : NumberField.IdeleGroup (𝓞 K) K →*
      NumberField.IdeleClassGroup (𝓞 K) K :=
    QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
  change q (selectedFreePart S I T x) ∈ H
  rw [selectedFreePart_eq_prod, map_mul, map_prod, map_prod]
  apply H.mul_mem
  · apply H.prod_mem (t := Finset.univ)
      (f := fun v : InfinitePlace K ↦ q (NumberField.IdeleGroup.ofCompletion (𝓞 K) K v
        (if v ∈ I then infiniteComponent K v x else 1)))
    intro v _
    by_cases hv : v ∈ I
    · exact hinf v hv ⟨_, rfl⟩
    · simp [hv]
  · apply H.prod_mem (t := Finset.univ)
      (f := fun v : S ↦ q (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v.1
        (if v.1 ∈ T then finiteComponent K v.1 x else 1)))
    intro v _
    by_cases hv : v.1 ∈ T
    · exact hfin v.1 v.2 hv ⟨_, rfl⟩
    · simp [hv]
theorem map_freePowerSubgroup_le {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    {H : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hpow : ∀ x : NumberField.IdeleClassGroup (𝓞 K) K, x ^ n ∈ H)
    (haway : (awayUnitSubgroup S).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤ H)
    (hinf : ∀ v ∈ I, (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v).range ≤ H)
    (hfin : ∀ v ∈ S, v ∈ T →
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤ H) :
    (freePowerSubgroup n S I T).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤ H := by
  classical
  let q : NumberField.IdeleGroup (𝓞 K) K →*
      NumberField.IdeleClassGroup (𝓞 K) K :=
    QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
  change (freePowerSubgroup n S I T).map q ≤ H
  rintro z ⟨x, hx, rfl⟩
  have hsplit := selectedFreePart_split n S I ∅ T ∅ x (by simpa using hx)
  have hrest : (selectedFreePart S I T x)⁻¹ * x ∈ powerSubgroup n S ∅ := by
    rw [← freePowerSubgroup_empty n S]
    exact hsplit.2
  have hfirst : q (selectedFreePart S I T x) ∈ H :=
    selectedFreePart_class_mem S I T x hinf hfin
  have hsecond : q ((selectedFreePart S I T x)⁻¹ * x) ∈ H :=
    (map_powerSubgroup_le S hpow haway)
      ((Subgroup.mem_map).2 ⟨_, hrest, rfl⟩)
  have hmul := H.mul_mem hfirst hsecond
  convert hmul using 1
  rw [← map_mul]
  congr 1
  group
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace
namespace SIC.FinitePlace
variable {K : Type*} [Field K] [NumberField K]
theorem mem_completion_maximalIdeal_iff_norm_lt_one (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletionIntegers K) :
    a ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔
      ‖(a : v.adicCompletion K)‖ < 1 :=
  (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).trans
    Valued.toNormedField.norm_lt_one_iff.symm
private def completionResidueMap (v : HeightOneSpectrum (𝓞 K)) :
    𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
private theorem ker_completionResidueMap (v : HeightOneSpectrum (𝓞 K)) :
    RingHom.ker (completionResidueMap v) = v.asIdeal := by
  ext a
  change IsLocalRing.residue (v.adicCompletionIntegers K)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a) = 0 ↔ a ∈ v.asIdeal
  rw [IsLocalRing.residue_eq_zero_iff, mem_completion_maximalIdeal_iff_norm_lt_one,
    Valued.toNormedField.norm_lt_one_iff]
  change Valued.v (a : v.adicCompletion K) < 1 ↔ _
  rw [v.valuedAdicCompletion_eq_valuation' (a : K), v.valuation_lt_one_iff_mem]
private theorem completionResidueMap_surjective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (completionResidueMap v) := by
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := v.adicCompletionIntegers K) y
  have ha : ‖(a : v.adicCompletion K)‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr a.property
  obtain ⟨c, hc⟩ := exists_integral_approx v ha
  refine ⟨c, ?_⟩
  change IsLocalRing.residue (v.adicCompletionIntegers K)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K) c) =
      IsLocalRing.residue (v.adicCompletionIntegers K) a
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    mem_completion_maximalIdeal_iff_norm_lt_one]
  have ht : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  change ‖algebraMap (𝓞 K) (v.adicCompletion K) c - (a : v.adicCompletion K)‖ < 1
  rw [norm_sub_rev]
  exact hc.trans ht
def completionResidueEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_completionResidueMap v).symm).trans
    ((completionResidueMap v).quotientKerEquivOfSurjective (completionResidueMap_surjective v))
theorem card_completionResidue (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Ideal.absNorm v.asIdeal := by
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [← Nat.card_congr (completionResidueEquiv v).toEquiv]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
private theorem norm_completion_uniformizer (v : HeightOneSpectrum (𝓞 K))
    (ϖ : v.adicCompletionIntegers K)
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    ‖(ϖ : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  rw [NumberField.FinitePlace.norm_def, hϖ,
    WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v)
      WithZero.exp_ne_zero]
  change ((Ideal.absNorm v.asIdeal : NNReal) ^ (-1 : ℤ) : ℝ) = _
  simp
theorem card_quotient_span_eq_norm_inv (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletionIntegers K) (ha : a ≠ 0) :
    (Nat.card (v.adicCompletionIntegers K ⧸ Ideal.span {a}) : ℝ) =
      ‖(a : v.adicCompletion K)‖⁻¹ := by
  obtain ⟨ϖ, hϖ, hval⟩ := exists_completion_uniformizer v
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hmax : IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ≠ ⊥ := by
    rw [hϖ.maximalIdeal_eq, ne_eq, Ideal.span_singleton_eq_bot]
    exact hϖ.ne_zero
  have hunit : ‖((u : v.adicCompletionIntegers K) : v.adicCompletion K)‖ = 1 := by
    rw [NumberField.FinitePlace.norm_def]
    have hu := (HeightOneSpectrum.adicCompletionIntegers.integers K v)
      |>.isUnit_iff_valuation_eq_one.mp u.isUnit
    change Valued.v (((u : v.adicCompletionIntegers K) : v.adicCompletion K)) = 1 at hu
    rw [hu, map_one, NNReal.coe_one]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq]
  change ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ m).cardQuot : ℝ) = _
  rw [cardQuot_pow_of_prime hmax, Nat.cast_pow]
  change (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) : ℝ) ^ m = _
  rw [card_completionResidue]
  change _ = ‖((u : v.adicCompletionIntegers K) : v.adicCompletion K) *
    (ϖ : v.adicCompletion K) ^ m‖⁻¹
  rw [norm_mul, norm_pow, hunit, one_mul, norm_completion_uniformizer v ϖ hval,
    ← inv_pow, inv_inv]
end SIC.FinitePlace
end
end

section
noncomputable section
open Filter Metric Set
open NumberField IsDedekindDomain
open scoped Topology SIC.FinitePlace
namespace SIC.FinitePlace
variable {K : Type*} [Field K] [NumberField K]
private def unitBall (v : HeightOneSpectrum (𝓞 K)) (r : ℝ) (hr : 0 ≤ r) :
    Subgroup (unitGroup v) where
  carrier := {x | ‖((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1‖ ≤ r}
  one_mem' := by simpa using hr
  mul_mem' {x y} hx hy := by
    have hny : ‖((y : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 :=
      (mem_unitGroup_iff_norm_eq_one v _).mp y.property
    change ‖(x : (v.adicCompletion K)ˣ).val * (y : (v.adicCompletion K)ˣ).val - 1‖ ≤ r
    rw [show (x : (v.adicCompletion K)ˣ).val * (y : (v.adicCompletion K)ˣ).val - 1 =
      ((x : (v.adicCompletion K)ˣ).val - 1) * (y : (v.adicCompletion K)ˣ).val +
        ((y : (v.adicCompletion K)ˣ).val - 1) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    simpa only [norm_mul, hny, mul_one] using max_le hx hy
  inv_mem' {x} hx := by
    have hnx : ‖((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 :=
      (mem_unitGroup_iff_norm_eq_one v _).mp x.property
    change ‖((x.val⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1‖ ≤ r
    rw [Units.val_inv_eq_inv_val]
    rw [show (x.val.val)⁻¹ - 1 = -(x.val.val - 1) / x.val.val by field_simp; ring]
    change ‖x.val.val - 1‖ ≤ r at hx
    simpa only [norm_div, norm_neg, hnx, div_one] using hx
private theorem unitBall_finiteIndex (v : HeightOneSpectrum (𝓞 K)) {r : ℝ} (hr : 0 < r) :
    (unitBall v r hr.le).FiniteIndex := by
  have : CompactSpace (unitGroup v) := isCompact_iff_compactSpace.mp (isCompact_unitGroup v)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Subgroup.quotient_finite_of_isOpen
  change IsOpen ((fun x : unitGroup v => (x.val : v.adicCompletion K)) ⁻¹' closedBall 1 r)
  exact (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage
    (Units.continuous_val.comp continuous_subtype_val)
private def unitBallOf (v : HeightOneSpectrum (𝓞 K)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (x : v.adicCompletion K) (hx : ‖x - 1‖ ≤ r) :
    unitBall v r hr0 := by
  have hn : ‖x‖ = 1 := by
    have h : (1 : v.adicCompletion K) + (x - 1) = x := by ring
    rw [← h]
    exact norm_one_add_of_norm_lt_one (hx.trans_lt hr1)
  let u : (v.adicCompletion K)ˣ := Units.mk0 x (by intro h; simp [h] at hn)
  exact ⟨⟨u, (mem_unitGroup_iff_norm_eq_one v u).mpr hn⟩, hx⟩
private def unitBallCoord (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletion K) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) :
    unitBall v ‖a‖ (norm_nonneg a) ≃ v.adicCompletionIntegers K := by
  let f : unitBall v ‖a‖ (norm_nonneg a) → v.adicCompletionIntegers K := fun x =>
    ⟨(x.val.val.val - 1) / a, by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      apply Valued.toNormedField.norm_le_one_iff.mp
      rw [norm_div, div_le_one (norm_pos_iff.mpr ha0)]
      exact x.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    have hh := congrArg Subtype.val hxy
    change (x.val.val.val - 1) / a = (y.val.val.val - 1) / a at hh
    exact sub_left_injective ((div_left_inj' ha0).mp hh)
  · intro y
    have hy : ‖(y : v.adicCompletion K)‖ ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.mpr y.property
    have hsmall : ‖a * y‖ ≤ ‖a‖ := by
      simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left hy (norm_nonneg a)
    refine ⟨unitBallOf v (norm_nonneg a) ha1 (1 + a * y) (by simpa using hsmall), ?_⟩
    apply Subtype.ext
    change (1 + a * y - 1) / a = y
    simp [ha0]
private theorem mem_pow_range_iff (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr1 : r < 1)
    (hnorm : ∀ x ∈ closedBall (1 : v.adicCompletion K) r,
      ∀ y ∈ closedBall (1 : v.adicCompletion K) r,
        ‖x ^ n - y ^ n‖ = ‖(n : v.adicCompletion K)‖ * ‖x - y‖)
    (hbij : BijOn (fun x : v.adicCompletion K => x ^ n) (closedBall 1 r)
      (closedBall 1 (‖(n : v.adicCompletion K)‖ * r)))
    {a : v.adicCompletion K} (ha : ‖a‖ ≤ r)
    (x : unitBall v ‖a‖ (norm_nonneg a)) :
    x ∈ (powMonoidHom (α := unitBall v ‖a‖ (norm_nonneg a)) n).range ↔
      ‖x.val.val.val - 1‖ ≤ ‖(n : v.adicCompletion K)‖ * ‖a‖ := by
  have hnn : 0 < ‖(n : v.adicCompletion K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn)
  have h1 : (1 : v.adicCompletion K) ∈ closedBall 1 r :=
    mem_closedBall_self ((norm_nonneg a).trans ha)
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y.val.val.val ∈ closedBall 1 r := by
      exact (mem_closedBall_iff_norm).mpr (y.property.trans ha)
    have heq := hnorm y.val.val.val hy 1 h1
    simp only [one_pow] at heq
    change ‖y.val.val.val ^ n - 1‖ ≤ _
    rw [heq]
    exact mul_le_mul_of_nonneg_left y.property hnn.le
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hbij.surjOn ((mem_closedBall_iff_norm).mpr
      (hx.trans (mul_le_mul_of_nonneg_left ha hnn.le)))
    change y ^ n = x.val.val.val at hyx
    have hynorm : ‖y - 1‖ ≤ ‖a‖ := by
      apply (mul_le_mul_iff_right₀ hnn).mp
      have heq := hnorm y hy 1 h1
      rw [one_pow, hyx] at heq
      rw [← heq]
      exact hx
    refine ⟨unitBallOf v (norm_nonneg a) (ha.trans_lt hr1) y hynorm, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact hyx
private theorem mem_span_iff_norm (v : HeightOneSpectrum (𝓞 K))
    (a x : v.adicCompletionIntegers K) :
    x ∈ Ideal.span {a} ↔ ‖(x : v.adicCompletion K)‖ ≤ ‖(a : v.adicCompletion K)‖ := by
  rw [Ideal.mem_span_singleton,
    (HeightOneSpectrum.adicCompletionIntegers.integers K v).dvd_iff_le]
  exact Valued.toNormedField.norm_le_iff.symm
private theorem card_unitBall_power (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr1 : r < 1)
    (hnorm : ∀ x ∈ closedBall (1 : v.adicCompletion K) r,
      ∀ y ∈ closedBall (1 : v.adicCompletion K) r,
        ‖x ^ n - y ^ n‖ = ‖(n : v.adicCompletion K)‖ * ‖x - y‖)
    (hbij : BijOn (fun x : v.adicCompletion K => x ^ n) (closedBall 1 r)
      (closedBall 1 (‖(n : v.adicCompletion K)‖ * r)))
    {a : v.adicCompletion K} (ha0 : a ≠ 0) (ha : ‖a‖ ≤ r) :
    Nat.card (unitBall v ‖a‖ (norm_nonneg a) ⧸ (powMonoidHom n).range) =
      Nat.card (v.adicCompletionIntegers K ⧸ Ideal.span {(n : v.adicCompletionIntegers K)}) := by
  let e := unitBallCoord v a ha0 (ha.trans_lt hr1)
  apply Nat.card_congr (Quotient.congr e ?_)
  intro x y
  rw [QuotientGroup.leftRel_apply,
    mem_pow_range_iff v hn hr1 hnorm hbij ha, Submodule.quotientRel_def,
    mem_span_iff_norm]
  have hnx : ‖x.val.val.val‖ = 1 :=
    (mem_unitGroup_iff_norm_eq_one v _).mp x.val.property
  change ‖((x⁻¹ * y).val.val.val) - 1‖ ≤ _ ↔
    ‖(x.val.val.val - 1) / a - (y.val.val.val - 1) / a‖ ≤ ‖(n : v.adicCompletion K)‖
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [show (x.val.val.val)⁻¹ * y.val.val.val - 1 =
    (y.val.val.val - x.val.val.val) / x.val.val.val by field_simp,
    norm_div, hnx, div_one, ← sub_div]
  rw [show x.val.val.val - 1 - (y.val.val.val - 1) = x.val.val.val - y.val.val.val by ring]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr ha0), norm_sub_rev]
private theorem unitBall_pow_injective (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} {r : ℝ}
    (hbij : BijOn (fun x : v.adicCompletion K => x ^ n) (closedBall 1 r)
      (closedBall 1 (‖(n : v.adicCompletion K)‖ * r)))
    {a : v.adicCompletion K} (ha : ‖a‖ ≤ r) :
    Function.Injective (powMonoidHom n : unitBall v ‖a‖ (norm_nonneg a) →*
      unitBall v ‖a‖ (norm_nonneg a)) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  apply hbij.injOn
  · exact mem_closedBall_iff_norm.mpr (x.property.trans ha)
  · exact mem_closedBall_iff_norm.mpr (y.property.trans ha)
  · exact congrArg (fun z : unitBall v ‖a‖ (norm_nonneg a) => z.val.val.val) hxy
private theorem index_unitBall_power (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr1 : r < 1)
    (hnorm : ∀ x ∈ closedBall (1 : v.adicCompletion K) r,
      ∀ y ∈ closedBall (1 : v.adicCompletion K) r,
        ‖x ^ n - y ^ n‖ = ‖(n : v.adicCompletion K)‖ * ‖x - y‖)
    (hbij : BijOn (fun x : v.adicCompletion K => x ^ n) (closedBall 1 r)
      (closedBall 1 (‖(n : v.adicCompletion K)‖ * r)))
    {a : v.adicCompletion K} (ha0 : a ≠ 0) (ha : ‖a‖ ≤ r) :
    ((powMonoidHom (α := unitBall v ‖a‖ (norm_nonneg a)) n).range.index : ℝ) =
      ‖(n : v.adicCompletion K)‖⁻¹ := by
  change (Nat.card (unitBall v ‖a‖ (norm_nonneg a) ⧸ (powMonoidHom n).range) : ℝ) = _
  rw [card_unitBall_power v hn hr1 hnorm hbij ha0 ha]
  exact card_quotient_span_eq_norm_inv v n (Nat.cast_ne_zero.mpr hn)
private theorem exists_small_pow_bijOn {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharZero F] {n : ℕ} (hn : n ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ x ∈ closedBall (1 : F) r, ∀ y ∈ closedBall (1 : F) r,
        ‖x ^ n - y ^ n‖ = ‖(n : F)‖ * ‖x - y‖) ∧
      BijOn (fun x : F => x ^ n) (closedBall 1 r) (closedBall 1 (‖(n : F)‖ * r)) := by
  have hd : HasStrictDerivAt (fun x : F => x ^ n) (n : F) 1 := by
    simpa only [one_pow, mul_one] using hasStrictDerivAt_pow n (1 : F)
  simpa only [one_pow] using SIC.exists_closedBall_bijOn hd (Nat.cast_ne_zero.mpr hn)
theorem exists_unitSubgroup_powerIndex (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} (hn : 0 < n) :
    ∃ H : Subgroup (unitGroup v), H.FiniteIndex ∧
      Function.Injective (powMonoidHom n : H →* H) ∧
      ((powMonoidHom n : H →* H).range.index : ℝ) = ‖(n : v.adicCompletion K)‖⁻¹ := by
  obtain ⟨r, hr, hr1, hnorm, hbij⟩ :=
    exists_small_pow_bijOn (F := v.adicCompletion K) hn.ne'
  obtain ⟨a, ha0, har⟩ := NormedField.exists_norm_lt (v.adicCompletion K) hr
  exact ⟨unitBall v ‖a‖ (norm_nonneg a), unitBall_finiteIndex v ha0,
    unitBall_pow_injective v hbij har.le,
    index_unitBall_power v hn.ne' hr1 hnorm hbij (norm_pos_iff.mp ha0) har.le⟩
end SIC.FinitePlace
end
end

section
noncomputable section
namespace SIC
def powKerEquivRootsOfUnity {M : Type*} [CommMonoid M] (n : ℕ)
    (H : Subgroup Mˣ) (hH : rootsOfUnity n M ≤ H) :
    (powMonoidHom n : H →* H).ker ≃ rootsOfUnity n M where
  toFun x := ⟨x.val.val, by
    rw [rootsOfUnity_eq_ker]
    exact congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, hH x.property⟩, by
    apply Subtype.ext
    exact (mem_rootsOfUnity n x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
namespace Subgroup
theorem eq_of_le_of_relIndex_eq {G : Type*} [Group G] (A B H : Subgroup G)
    (hAB : A ≤ B) (hBH : B ≤ H) (heq : A.relIndex H = B.relIndex H)
    (hH : B.relIndex H ≠ 0) : A = B := by
  have hm := Subgroup.relIndex_mul_relIndex A B H hAB hBH
  have hone : A.relIndex B = 1 := Nat.mul_right_cancel (Nat.pos_of_ne_zero hH) (by
    rw [hm, heq, one_mul])
  exact le_antisymm hAB (Subgroup.relIndex_eq_one.mp hone)
theorem eq_of_le_of_index_eq {G : Type*} [Group G] (A B : Subgroup G)
    (hAB : A ≤ B) (heq : A.index = B.index) (hB : B.index ≠ 0) : A = B := by
  apply eq_of_le_of_relIndex_eq A B ⊤ hAB le_top
  · simpa only [Subgroup.relIndex_top_right] using heq
  · simpa only [Subgroup.relIndex_top_right] using hB
theorem relIndex_sup_mul_inf {G : Type*} [CommGroup G]
    (A B C : Subgroup G) (hBA : B ≤ A) :
    (B ⊔ C).relIndex (A ⊔ C) * (B ⊓ C).relIndex (A ⊓ C) = B.relIndex A := by
  have hmod : (B ⊔ C) ⊓ A = (A ⊓ C) ⊔ B := by
    rw [inf_comm, sup_comm B C, ← inf_sup_assoc_of_le C hBA]
  have hleft : B.relIndex ((B ⊔ C) ⊓ A) = (B ⊓ C).relIndex (A ⊓ C) := by
    rw [hmod, Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right,
      ← inf_assoc, inf_of_le_left hBA]
  have hright : (B ⊔ C).relIndex A = (B ⊔ C).relIndex (A ⊔ C) := by
    rw [← Subgroup.relIndex_sup_right A (B ⊔ C), ← sup_assoc, sup_eq_left.mpr hBA]
  simpa only [hleft, hright, inf_sup_self, mul_comm] using
    Subgroup.relIndex_inf_mul_relIndex B (B ⊔ C) A
theorem relIndex_inf_range {G H : Type*} [Group G] [Group H]
    (A B : Subgroup G) (f : H →* G) :
    (B ⊓ f.range).relIndex (A ⊓ f.range) = (B.comap f).relIndex (A.comap f) := by
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, inf_comm f.range A]
  rw [← Subgroup.inf_relIndex_right B (A ⊓ f.range),
    ← Subgroup.inf_relIndex_right (B ⊓ f.range) (A ⊓ f.range)]
  congr 1
  simp [inf_left_comm, inf_comm]
private theorem relIndex_mul_relIndex_of_complementary {G' : Type*} [CommGroup G']
    {E B₁ B₂ G : Subgroup G'} (hinf : B₁ ⊓ B₂ = E) (hsup : B₁ ⊔ B₂ = G) :
    B₁.relIndex G * B₂.relIndex G = E.relIndex G := by
  calc
    _ = B₂.relIndex G * B₁.relIndex G := mul_comm _ _
    _ = E.relIndex B₁ * B₁.relIndex G := by
      congr 1
      rw [← hinf, ← hsup, Subgroup.inf_relIndex_left, Subgroup.relIndex_sup_right]
    _ = E.relIndex G := Subgroup.relIndex_mul_relIndex E B₁ G
      (hinf ▸ inf_le_left) (hsup ▸ le_sup_left)
private theorem index_sup_mul_index_sup_of_complementary {G' : Type*} [CommGroup G']
    {P G E B₁ B₂ : Subgroup G'} (hinf : B₁ ⊓ B₂ = E) (hsup : B₁ ⊔ B₂ = G)
    (htop : P ⊔ G = ⊤) {s : ℕ} (hs : s ≠ 0) (hG : E.relIndex G = s ^ 2)
    (hP : (E ⊓ P).relIndex (G ⊓ P) = s) :
    (P ⊔ B₁).index * (P ⊔ B₂).index =
      (E ⊓ P).relIndex (B₂ ⊓ P) * (E ⊓ P).relIndex (B₁ ⊓ P) := by
  let a₁ := (P ⊔ B₁).index
  let a₂ := (P ⊔ B₂).index
  let c₁ := (B₁ ⊓ P).relIndex (G ⊓ P)
  let c₂ := (B₂ ⊓ P).relIndex (G ⊓ P)
  let d₁ := (E ⊓ P).relIndex (B₁ ⊓ P)
  let d₂ := (E ⊓ P).relIndex (B₂ ⊓ P)
  have hA₁ : a₁ * c₁ = B₁.relIndex G := by
    simpa only [a₁, c₁, sup_comm B₁ P, sup_comm G P, htop,
      Subgroup.relIndex_top_right] using
      relIndex_sup_mul_inf G B₁ P (hsup ▸ le_sup_left)
  have hA₂ : a₂ * c₂ = B₂.relIndex G := by
    simpa only [a₂, c₂, sup_comm B₂ P, sup_comm G P, htop,
      Subgroup.relIndex_top_right] using
      relIndex_sup_mul_inf G B₂ P (hsup ▸ le_sup_right)
  have hC₁ : d₁ * c₁ = s := by
    exact (Subgroup.relIndex_mul_relIndex (E ⊓ P) (B₁ ⊓ P) (G ⊓ P)
      (inf_le_inf (hinf ▸ inf_le_left) le_rfl)
      (inf_le_inf (hsup ▸ le_sup_left) le_rfl)).trans hP
  have hC₂ : d₂ * c₂ = s := by
    exact (Subgroup.relIndex_mul_relIndex (E ⊓ P) (B₂ ⊓ P) (G ⊓ P)
      (inf_le_inf (hinf ▸ inf_le_right) le_rfl)
      (inf_le_inf (hsup ▸ le_sup_right) le_rfl)).trans hP
  have hc₁ : c₁ ≠ 0 := right_ne_zero_of_mul (by rw [hC₁]; exact hs)
  have hc₂ : c₂ ≠ 0 := right_ne_zero_of_mul (by rw [hC₂]; exact hs)
  change a₁ * a₂ = d₂ * d₁
  apply Nat.mul_right_cancel (Nat.pos_of_ne_zero (mul_ne_zero hc₁ hc₂))
  calc
    a₁ * a₂ * (c₁ * c₂) = (a₁ * c₁) * (a₂ * c₂) := by ac_rfl
    _ = s ^ 2 := by
      rw [hA₁, hA₂, relIndex_mul_relIndex_of_complementary hinf hsup, hG]
    _ = (d₁ * c₁) * (d₂ * c₂) := by rw [hC₁, hC₂, pow_two]
    _ = d₂ * d₁ * (c₁ * c₂) := by ac_rfl
theorem eq_sup_of_complementary {G' : Type*} [CommGroup G']
    {P G E B₁ B₂ N₁ N₂ : Subgroup G'} (hinf : B₁ ⊓ B₂ = E) (hsup : B₁ ⊔ B₂ = G)
    (htop : P ⊔ G = ⊤) {s : ℕ} (hs : s ≠ 0) (hG : E.relIndex G = s ^ 2)
    (hP : (E ⊓ P).relIndex (G ⊓ P) = s) (h₁ : P ⊔ B₁ ≤ N₁) (h₂ : P ⊔ B₂ ≤ N₂)
    (hN₁ : N₁.index = (E ⊓ P).relIndex (B₂ ⊓ P))
    (hN₂ : N₂.index = (E ⊓ P).relIndex (B₁ ⊓ P)) :
    N₁ = P ⊔ B₁ := by
  have hprod := index_sup_mul_index_sup_of_complementary hinf hsup htop hs hG hP
  have hd₁ : (E ⊓ P).relIndex (B₁ ⊓ P) ≠ 0 :=
    left_ne_zero_of_mul (by
      rw [Subgroup.relIndex_mul_relIndex (E ⊓ P) (B₁ ⊓ P) (G ⊓ P)
        (inf_le_inf (hinf ▸ inf_le_left) le_rfl)
        (inf_le_inf (hsup ▸ le_sup_left) le_rfl), hP]
      exact hs)
  have hd₂ : (E ⊓ P).relIndex (B₂ ⊓ P) ≠ 0 :=
    left_ne_zero_of_mul (by
      rw [Subgroup.relIndex_mul_relIndex (E ⊓ P) (B₂ ⊓ P) (G ⊓ P)
        (inf_le_inf (hinf ▸ inf_le_right) le_rfl)
        (inf_le_inf (hsup ▸ le_sup_right) le_rfl), hP]
      exact hs)
  have ⟨ha₁, ha₂⟩ := mul_ne_zero_iff.mp (show
    (P ⊔ B₁).index * (P ⊔ B₂).index ≠ 0 by
      rw [hprod]; exact mul_ne_zero hd₂ hd₁)
  have hle₁ : (E ⊓ P).relIndex (B₂ ⊓ P) ≤ (P ⊔ B₁).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero ha₁) (hN₁ ▸ Subgroup.index_dvd_of_le h₁)
  have hle₂ : (E ⊓ P).relIndex (B₁ ⊓ P) ≤ (P ⊔ B₂).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero ha₂) (hN₂ ▸ Subgroup.index_dvd_of_le h₂)
  have heq : N₁.index = (P ⊔ B₁).index := by
    rw [hN₁]
    apply le_antisymm hle₁
    by_contra h
    have hlt : (E ⊓ P).relIndex (B₂ ⊓ P) < (P ⊔ B₁).index := Nat.lt_of_not_ge h
    have hstrict := Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hd₁)
    have hweak := Nat.mul_le_mul_left (P ⊔ B₁).index hle₂
    rw [hprod] at hweak
    omega
  exact (eq_of_le_of_index_eq (P ⊔ B₁) N₁ h₁ heq.symm (hN₁ ▸ hd₂)).symm
end Subgroup
variable {M : Type*} [AddCommGroup M]
private def nsmulTorsionKerEquiv (n : ℕ) (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := Submodule.torsion ℤ M) n).ker ≃
      (nsmulAddMonoidHom (α := M) n).ker where
  toFun x := ⟨x.1.1, congrArg Subtype.val x.2⟩
  invFun x := ⟨⟨x.1, ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Int.natCast_ne_zero.mpr hn)⟩, by
      change (n : ℤ) • (x : M) = 0
      rw [natCast_zsmul]
      exact x.2⟩⟩, Subtype.ext x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem index_range_nsmul_eq_card_ker_mul_pow [Module.Finite ℤ M] (n : ℕ) (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := M) n).range.index =
      Nat.card (nsmulAddMonoidHom (α := M) n).ker * n ^ Module.finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  let F := M ⧸ T
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let e : (T × F) ≃ₗ[ℤ] M :=
    lequivProdOfRightSplitExact T.injective_subtype
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hs
  have hp : (nsmulAddMonoidHom (α := T × F) n) =
      (nsmulAddMonoidHom (α := T) n).prodMap (nsmulAddMonoidHom (α := F) n) := rfl
  calc
    _ = (nsmulAddMonoidHom (α := T × F) n).range.index := by
      simpa only [AddEquiv.map_range_nsmulAddMonoidHom] using
        AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := T × F) n).range e.toAddEquiv
    _ = Nat.card (nsmulAddMonoidHom (α := T) n).ker * n ^ Module.finrank ℤ F := by
      rw [hp, AddMonoidHom.range_prodMap, AddSubgroup.index_prod,
        AddSubgroup.index_range, AddSubgroup.index_range_nsmul]
    _ = _ := by
      rw [Nat.card_congr (nsmulTorsionKerEquiv (M := M) n hn),
        finrank_quotient_eq_of_le_torsion (le_refl T)]
theorem index_range_pow_eq_card_ker_mul_pow {G : Type*} [CommGroup G]
    [Module.Finite ℤ (Additive G)] (n : ℕ) (hn : n ≠ 0) :
    (powMonoidHom (α := G) n).range.index =
      Nat.card (powMonoidHom (α := G) n).ker * n ^ Module.finrank ℤ (Additive G) := by
  have h := index_range_nsmul_eq_card_ker_mul_pow (M := Additive G) n hn
  change (powMonoidHom (α := G) n).toAdditive.range.index =
    Nat.card (powMonoidHom (α := G) n).toAdditive.ker * _ at h
  rw [MonoidHom.coe_toAdditive_range, Subgroup.index_toAddSubgroup,
    MonoidHom.coe_toAdditive_ker] at h
  exact h
private theorem index_pow_eq_mul_relIndex {G : Type*} [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] (n : ℕ) :
    (powMonoidHom n : G →* G).range.index =
      (powMonoidHom n : H →* H).range.index * H.relIndex (powMonoidHom n : G →* G).ker := by
  let f := powMonoidHom (α := G) n
  have hle : H.map f ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact H.pow_mem hx n
  have hmap := Subgroup.relIndex_mul_index hle
  rw [Subgroup.relIndex, H.subgroupOf_map_powMonoidHom_eq_range n, H.index_map f] at hmap
  have hi := Subgroup.relIndex_mul_index (show H ≤ H ⊔ f.ker from le_sup_left)
  rw [Subgroup.relIndex_sup_left] at hi
  have hz : (H ⊔ f.ker).index ≠ 0 := (Subgroup.finiteIndex_of_le le_sup_left).index_ne_zero
  apply mul_left_cancel₀ hz
  rw [← hmap, ← hi]
  ac_rfl
theorem index_pow_mul_card_ker_of_finiteIndex {G : Type*} [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] (n : ℕ) :
    (powMonoidHom n : G →* G).range.index *
      Nat.card (powMonoidHom n : H →* H).ker =
        (powMonoidHom n : H →* H).range.index *
          Nat.card (powMonoidHom n : G →* G).ker := by
  let f := powMonoidHom (α := G) n
  let e : H.subgroupOf f.ker ≃ (powMonoidHom n : H →* H).ker :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, Subtype.ext x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := (H.subgroupOf f.ker).card_mul_index
  rw [Nat.card_congr e] at hcard
  change Nat.card (powMonoidHom n : H →* H).ker * H.relIndex f.ker = Nat.card f.ker at hcard
  rw [index_pow_eq_mul_relIndex H n, mul_assoc, mul_comm (H.relIndex f.ker), hcard]
end SIC
end
end
