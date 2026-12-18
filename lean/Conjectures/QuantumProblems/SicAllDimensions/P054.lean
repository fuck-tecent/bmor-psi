import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Conjectures.QuantumProblems.SicAllDimensions.P052
import Conjectures.QuantumProblems.SicAllDimensions.P053

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Filter IsDedekindDomain NumberField
open scoped BigOperators NumberField NumberField.AdeleRing SIC.LiesOverCompat
  RestrictedProduct SIC.FinitePlace SIC.InfinitePlace
namespace SIC
namespace FiniteIdeleNorm
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
private def atPrimeAbove (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : FinitePlace.PrimeAbove (L := L) v) :
    FiniteLocalIdele L →* (v.adicCompletion K)ˣ :=
  (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)).comp
    (RestrictedProduct.evalMonoidHom
      (fun u : HeightOneSpectrum (NumberField.RingOfIntegers L) ↦ (u.adicCompletion L)ˣ)
      (FinitePlace.PrimeAbove.place v w))
private def component (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    FiniteLocalIdele L →* (v.adicCompletion K)ˣ :=
  ∏ w : FinitePlace.PrimeAbove (L := L) v, atPrimeAbove v w
@[simp]
private theorem component_apply
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : FiniteLocalIdele L) :
    component (K := K) (L := L) v x =
      ∏ w : FinitePlace.PrimeAbove (L := L) v,
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)
          (x (FinitePlace.PrimeAbove.place v w)) := by
  simp [component, atPrimeAbove]
def map : FiniteLocalIdele L →* FiniteLocalIdele K where
  toFun x := ⟨fun v ↦ component (K := K) (L := L) v x, by
    rw [Filter.eventually_cofinite]
    let bad : Set (HeightOneSpectrum (NumberField.RingOfIntegers L)) :=
      {w | x w ∉ (Submonoid.ofClass (w.adicCompletionIntegers L)).units}
    have hbad : bad.Finite := by
      rw [← Filter.eventually_cofinite]
      exact x.2
    refine (hbad.image (FinitePlace.below (K := K) (L := L))).subset ?_
    intro v hv
    change ¬component (K := K) (L := L) v x ∈
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units at hv
    by_contra hnotImage
    apply hv
    rw [component_apply]
    exact Submonoid.prod_mem _ fun w _ ↦
      FinitePlace.localNorm_mem_integral_units v (FinitePlace.PrimeAbove.place v w) (by
        by_contra hw
        apply hnotImage
        refine ⟨FinitePlace.PrimeAbove.place v w, hw, ?_⟩
        exact FinitePlace.PrimeAbove.below_place v w)⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    exact (component (K := K) (L := L) v).map_one
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro v
    exact (component (K := K) (L := L) v).map_mul x y
@[simp]
theorem map_apply (x : FiniteLocalIdele L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    map (K := K) (L := L) x v =
      ∏ w : FinitePlace.PrimeAbove (L := L) v,
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)
          (x (FinitePlace.PrimeAbove.place v w)) := by
  exact component_apply v x
section Tower
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
theorem map_map (x : FiniteLocalIdele M) :
    map (K := K) (L := L) (map (K := L) (L := M) x) = map (K := K) (L := M) x := by
  apply RestrictedProduct.ext
  intro v
  let e := FinitePlace.PrimeAbove.sigmaEquiv (K := K) (L := L) (M := M) v
  simp only [map_apply]
  simp_rw [map_prod]
  calc
    _ = ∏ p : (Σ w : FinitePlace.PrimeAbove (L := L) v,
          FinitePlace.PrimeAbove (K := L) (L := M)
            (FinitePlace.PrimeAbove.place v w)),
          FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v (e p))
            (x (FinitePlace.PrimeAbove.place v (e p))) := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro w _
      apply Finset.prod_congr rfl
      intro u _
      let w' := FinitePlace.PrimeAbove.place v w
      let u' := FinitePlace.PrimeAbove.place w' u
      let _ : u'.asIdeal.LiesOver v.asIdeal :=
        Ideal.LiesOver.trans u'.asIdeal w'.asIdeal v.asIdeal
      change FinitePlace.localNorm v w' (FinitePlace.localNorm w' u' (x u')) =
        FinitePlace.localNorm v u' (x u')
      exact FinitePlace.localNorm_trans v w' u' (x u')
    _ = _ := Equiv.prod_comp e (fun w : FinitePlace.PrimeAbove (L := M) v ↦
      FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)
        (x (FinitePlace.PrimeAbove.place v w)))
end Tower
end FiniteIdeleNorm
namespace InfiniteIdeleNorm
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
private def atPlaceAbove (v : NumberField.InfinitePlace K)
    (w : InfinitePlace.PlaceAbove (L := L) v) :
    InfiniteLocalIdele L →* v.Completionˣ := by
  exact
    (SIC.InfinitePlace.localNorm v w.1).comp
      (Pi.evalMonoidHom (fun u : NumberField.InfinitePlace L ↦ u.Completionˣ) w.1)
private def component (v : NumberField.InfinitePlace K) :
    InfiniteLocalIdele L →* v.Completionˣ := by
  exact ∏ w : InfinitePlace.PlaceAbove (L := L) v, atPlaceAbove v w
omit [NumberField K] in
@[simp]
private theorem component_apply (v : NumberField.InfinitePlace K)
    (x : InfiniteLocalIdele L) :
    component (K := K) (L := L) v x =
      ∏ w : InfinitePlace.PlaceAbove (L := L) v,
        SIC.InfinitePlace.localNorm v w.1 (x w.1) := by
  simp [component, atPlaceAbove]
def map : InfiniteLocalIdele L →* InfiniteLocalIdele K := by
  exact
    { toFun := fun x v ↦ component (K := K) (L := L) v x
      map_one' := by
        funext v
        exact (component (K := K) (L := L) v).map_one
      map_mul' := by
        intro x y
        funext v
        exact (component (K := K) (L := L) v).map_mul x y }
omit [NumberField K] in
@[simp]
theorem map_apply (x : InfiniteLocalIdele L)
    (v : NumberField.InfinitePlace K) :
    map (K := K) (L := L) x v =
      ∏ w : InfinitePlace.PlaceAbove (L := L) v,
        SIC.InfinitePlace.localNorm v w.1 (x w.1) := by
  exact component_apply v x
section Tower
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
omit [NumberField K] in
theorem map_map (x : InfiniteLocalIdele M) :
    map (K := K) (L := L) (map (K := L) (L := M) x) = map (K := K) (L := M) x := by
  funext v
  let e := InfinitePlace.PlaceAbove.sigmaEquiv (K := K) (L := L) (M := M) v
  simp only [map_apply]
  calc
    _ = ∏ w : InfinitePlace.PlaceAbove (L := L) v,
          ∏ u : InfinitePlace.PlaceAbove (K := L) (L := M) w.1,
            InfinitePlace.localNorm v w.1
              (InfinitePlace.localNorm w.1 u.1 (x u.1)) := by
      apply Finset.prod_congr rfl
      intro w _
      exact map_prod (InfinitePlace.localNorm v w.1) _ Finset.univ
    _ = ∏ p : (Σ w : InfinitePlace.PlaceAbove (L := L) v,
          InfinitePlace.PlaceAbove (K := L) (L := M) w.1),
          InfinitePlace.localNorm v (e p).1 (x (e p).1) := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro w _
      apply Finset.prod_congr rfl
      intro u _
      have _ : u.1.LiesOver v := InfinitePlace.liesOver_trans v w.1 u.1
      change InfinitePlace.localNorm v w.1
          (InfinitePlace.localNorm w.1 u.1 (x u.1)) =
        InfinitePlace.localNorm v u.1 (x u.1)
      exact InfinitePlace.localNorm_trans v w.1 u.1 (x u.1)
    _ = _ := Equiv.prod_comp e (fun w : InfinitePlace.PlaceAbove (L := M) v ↦
      InfinitePlace.localNorm v w.1 (x w.1))
end Tower
end InfiniteIdeleNorm
namespace IdeleGroup
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
def norm :
    NumberField.IdeleGroup (NumberField.RingOfIntegers L) L →*
      NumberField.IdeleGroup (NumberField.RingOfIntegers K) K :=
  mapComponents (InfiniteIdeleNorm.map (K := K) (L := L)) (FiniteIdeleNorm.map (K := K) (L := L))
@[simp]
theorem infiniteComponent_norm_apply
    (x : NumberField.IdeleGroup (NumberField.RingOfIntegers L) L)
    (v : NumberField.InfinitePlace K) :
    infiniteComponent K v (norm (K := K) (L := L) x) =
      ∏ w : InfinitePlace.PlaceAbove (L := L) v,
        SIC.InfinitePlace.localNorm v w.1 (infiniteComponent L w.1 x) := by
  change infiniteComponent K v
    (mapComponents (InfiniteIdeleNorm.map (K := K) (L := L))
      (FiniteIdeleNorm.map (K := K) (L := L)) x) = _
  rw [infiniteComponent_mapComponents]
  exact InfiniteIdeleNorm.map_apply (componentsContinuousEquiv L x).1 v
@[simp]
theorem finiteComponent_norm_apply
    (x : NumberField.IdeleGroup (NumberField.RingOfIntegers L) L)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    finiteComponent K v (norm (K := K) (L := L) x) =
      ∏ w : FinitePlace.PrimeAbove (L := L) v,
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)
          (finiteComponent L (FinitePlace.PrimeAbove.place v w) x) := by
  change finiteComponent K v
    (mapComponents (InfiniteIdeleNorm.map (K := K) (L := L))
      (FiniteIdeleNorm.map (K := K) (L := L)) x) = _
  rw [finiteComponent_mapComponents]
  exact FiniteIdeleNorm.map_apply (componentsContinuousEquiv L x).2 v
theorem norm_unitEmbedding (x : Lˣ) :
    norm (K := K) (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x) =
      NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (Algebra.norm K (S := L)) x) := by
  apply IdeleGroup.ext K
  · intro v
    rw [infiniteComponent_norm_apply]
    simp only [infiniteComponent_unitEmbedding]
    apply Units.ext
    simp only [Units.coe_prod, SIC.InfinitePlace.localNorm_val, Units.coe_map]
    exact (SIC.InfinitePlace.algebraMap_norm_eq_prod v (x : L)).symm
  · intro v
    rw [finiteComponent_norm_apply]
    simp only [finiteComponent_unitEmbedding]
    apply Units.ext
    simp only [Units.coe_prod, SIC.FinitePlace.localNorm_val, Units.coe_map]
    exact (SIC.FinitePlace.algebraMap_norm_eq_prod v (x : L)).symm
theorem norm_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (x : (w.adicCompletion L)ˣ) :
    norm (K := K) (L := L) (NumberField.IdeleGroup.ofAdicCompletion (𝓞 L) L w x) =
      NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v (FinitePlace.localNorm v w x) := by
  classical
  apply ext K
  · intro u
    rw [infiniteComponent_norm_apply]
    simp only [infiniteComponent_ofAdicCompletion,
      map_one, Finset.prod_const_one]
  · intro u
    by_cases hu : u = v
    · subst u
      rw [finiteComponent_norm_apply]
      calc
        _ = FinitePlace.localNorm v w x := by
          rw [Finset.prod_eq_single (FinitePlace.PrimeAbove.mk v w)]
          · change FinitePlace.localNorm v w
              (finiteComponent L w (NumberField.IdeleGroup.ofAdicCompletion (𝓞 L) L w x)) =
                FinitePlace.localNorm v w x
            rw [finiteComponent_ofAdicCompletion_self]
          · intro q _ hq
            have hne : FinitePlace.PrimeAbove.place v q ≠ w := by
              intro heq
              exact hq (FinitePlace.PrimeAbove.place_injective v (by simpa using heq))
            rw [finiteComponent_ofAdicCompletion_of_ne L w _ hne x]
            exact (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v q)).map_one
          · simp
        _ = _ := (finiteComponent_ofAdicCompletion_self K v _).symm
    · rw [finiteComponent_norm_apply,
        finiteComponent_ofAdicCompletion_of_ne K v u hu (FinitePlace.localNorm v w x)]
      apply Finset.prod_eq_one
      intro q _
      have hne : FinitePlace.PrimeAbove.place u q ≠ w := by
        intro heq
        have hb : FinitePlace.below (K := K) w = u := by
          rw [← heq]
          exact FinitePlace.PrimeAbove.below_place u q
        exact hu (hb.symm.trans (FinitePlace.below_eq_of_liesOver v w))
      rw [finiteComponent_ofAdicCompletion_of_ne L w _ hne x]
      exact (FinitePlace.localNorm u (FinitePlace.PrimeAbove.place u q)).map_one
theorem norm_ofCompletion (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (x : w.Completionˣ) :
    norm (K := K) (L := L) (NumberField.IdeleGroup.ofCompletion (𝓞 L) L w x) =
      NumberField.IdeleGroup.ofCompletion (𝓞 K) K v (InfinitePlace.localNorm v w x) := by
  classical
  apply ext K
  · intro u
    by_cases hu : u = v
    · subst u
      rw [infiniteComponent_norm_apply]
      calc
        _ = InfinitePlace.localNorm v w x := by
          rw [Finset.prod_eq_single
            (⟨w, show w ∈ v.placesOver L from (inferInstance : w.LiesOver v)⟩ :
              InfinitePlace.PlaceAbove (L := L) v)]
          · change InfinitePlace.localNorm v w
              (infiniteComponent L w (NumberField.IdeleGroup.ofCompletion (𝓞 L) L w x)) =
                InfinitePlace.localNorm v w x
            rw [infiniteComponent_ofCompletion_self]
          · intro q _ hq
            have hne : q.1 ≠ w := by
              intro heq
              exact hq (Subtype.ext heq)
            rw [infiniteComponent_ofCompletion_of_ne L q.1 w hne x]
            exact (InfinitePlace.localNorm v q.1).map_one
          · simp
        _ = _ := (infiniteComponent_ofCompletion_self K v _).symm
    · rw [infiniteComponent_norm_apply,
        infiniteComponent_ofCompletion_of_ne K u v hu (InfinitePlace.localNorm v w x)]
      apply Finset.prod_eq_one
      intro q _
      have hne : q.1 ≠ w := by
        intro heq
        have hb : InfinitePlace.below (K := K) w = u := by
          rw [← heq]
          exact InfinitePlace.below_eq_of_liesOver u q.1
        exact hu (hb.symm.trans (InfinitePlace.below_eq_of_liesOver v w))
      rw [infiniteComponent_ofCompletion_of_ne L q.1 w hne x]
      exact (InfinitePlace.localNorm u q.1).map_one
  · intro u
    rw [finiteComponent_norm_apply]
    simp only [finiteComponent_ofCompletion,
      map_one, Finset.prod_const_one]
theorem principalSubgroup_le_comap_norm :
    NumberField.IdeleGroup.principalSubgroup (𝓞 L) L ≤
      (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).comap (norm (K := K) (L := L)) := by
  rintro y ⟨x, rfl⟩
  exact ⟨Units.map (Algebra.norm K (S := L)) x, (norm_unitEmbedding x).symm⟩
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
theorem norm_norm (x : NumberField.IdeleGroup (𝓞 M) M) :
    norm (K := K) (L := L) (norm (K := L) (L := M) x) = norm (K := K) (L := M) x := by
  rw [show norm (K := K) (L := L) (norm (K := L) (L := M) x) =
    mapComponents (InfiniteIdeleNorm.map (K := K) (L := L))
      (FiniteIdeleNorm.map (K := K) (L := L))
      (mapComponents (InfiniteIdeleNorm.map (K := L) (L := M))
        (FiniteIdeleNorm.map (K := L) (L := M)) x) from rfl,
    mapComponents_mapComponents]
  apply (componentsEquiv K).injective
  simp only [componentsEquiv_mapComponents, MonoidHom.comp_apply]
  exact Prod.ext
    (InfiniteIdeleNorm.map_map (K := K) (L := L) (componentsContinuousEquiv M x).1)
    (FiniteIdeleNorm.map_map (K := K) (L := L) (componentsContinuousEquiv M x).2)
omit [Algebra L M] [IsScalarTower K L M] in
theorem range_norm_le_of_algHom (f : L →ₐ[K] M) :
    (norm (K := K) (L := M)).range ≤ (norm (K := K) (L := L)).range := by
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have _ : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  rintro y ⟨x, rfl⟩
  exact ⟨norm (K := L) (L := M) x, norm_norm (K := K) (L := L) x⟩
end IdeleGroup
namespace IdeleClassGroup
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
def norm :
    NumberField.IdeleClassGroup (𝓞 L) L →* NumberField.IdeleClassGroup (𝓞 K) K :=
  QuotientGroup.map _ _ (IdeleGroup.norm (K := K) (L := L))
    IdeleGroup.principalSubgroup_le_comap_norm
@[simp]
theorem norm_mk (x : NumberField.IdeleGroup (𝓞 L) L) :
    norm (K := K) (L := L) (x : NumberField.IdeleClassGroup (𝓞 L) L) =
      (IdeleGroup.norm (K := K) (L := L) x : NumberField.IdeleClassGroup (𝓞 K) K) :=
  rfl
theorem map_mk_range_norm :
    ((IdeleGroup.norm (K := K) (L := L)).range).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) =
      (norm (K := K) (L := L)).range := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
    exact ⟨(y : NumberField.IdeleClassGroup (𝓞 L) L), (norm_mk y).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨IdeleGroup.norm (K := K) (L := L) x, ⟨x, rfl⟩, norm_mk x⟩
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
theorem norm_norm (x : NumberField.IdeleClassGroup (𝓞 M) M) :
    norm (K := K) (L := L) (norm (K := L) (L := M) x) = norm (K := K) (L := M) x := by
  refine QuotientGroup.induction_on x ?_
  intro y
  simp only [norm_mk, IdeleGroup.norm_norm]
omit [Algebra L M] [IsScalarTower K L M] in
theorem range_norm_le_of_algHom (f : L →ₐ[K] M) :
    (norm (K := K) (L := M)).range ≤ (norm (K := K) (L := L)).range := by
  rw [← map_mk_range_norm (K := K) (L := M), ← map_mk_range_norm (K := K) (L := L)]
  exact Subgroup.map_mono (IdeleGroup.range_norm_le_of_algHom f)
theorem norm_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (x : (w.adicCompletion L)ˣ) :
    norm (K := K) (L := L) (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 L) L w x) =
      NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (FinitePlace.localNorm v w x) := by
  change norm (K := K) (L := L)
    ((NumberField.IdeleGroup.ofAdicCompletion (𝓞 L) L w x) :
      NumberField.IdeleClassGroup (𝓞 L) L) = _
  rw [norm_mk, IdeleGroup.norm_ofAdicCompletion v w x]
  rfl
theorem norm_ofCompletion (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (x : w.Completionˣ) :
    norm (K := K) (L := L) (NumberField.IdeleClassGroup.ofCompletion (𝓞 L) L w x) =
      NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v (InfinitePlace.localNorm v w x) := by
  change norm (K := K) (L := L)
    ((NumberField.IdeleGroup.ofCompletion (𝓞 L) L w x) :
      NumberField.IdeleClassGroup (𝓞 L) L) = _
  rw [norm_mk, IdeleGroup.norm_ofCompletion v w x]
  rfl
theorem range_ofAdicCompletion_le_range_norm (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (h : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤
      (norm (K := K) (L := L)).range := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := FinitePlace.localNorm_surjective_of_finrank_eq_one v w h x
  refine ⟨NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 L) L w y, ?_⟩
  rw [norm_ofAdicCompletion v w y, hy]
theorem range_ofCompletion_le_range_norm (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] (h : Module.finrank v.Completion w.Completion = 1) :
    (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v).range ≤
      (norm (K := K) (L := L)).range := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := InfinitePlace.localNorm_surjective_of_finrank_eq_one v w h x
  refine ⟨NumberField.IdeleClassGroup.ofCompletion (𝓞 L) L w y, ?_⟩
  rw [norm_ofCompletion v w y, hy]
end IdeleClassGroup
end SIC
end
end

section
noncomputable section
open Filter IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing SIC.LiesOverCompat RestrictedProduct
  SIC.FinitePlace SIC.InfinitePlace
namespace SIC
namespace IdeleGroup
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
private def finiteInclusion : FiniteLocalIdele K →* FiniteLocalIdele L :=
  RestrictedProduct.mapAlongMonoidHom
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ)
    (fun w : HeightOneSpectrum (𝓞 L) ↦ (w.adicCompletion L)ˣ)
    (FinitePlace.below (K := K) (L := L)) FinitePlace.tendsto_below_cofinite
    (fun w ↦ Units.map (FinitePlace.completionMap (FinitePlace.below w) w).toMonoidHom)
    (Filter.Eventually.of_forall fun w _ hx ↦
      (FinitePlace.units_map_completionMap_mem_iff (FinitePlace.below w) w).2 hx)
private def infiniteInclusion : InfiniteLocalIdele K →* InfiniteLocalIdele L :=
  MonoidHom.pi fun w ↦
    (Units.map (SIC.LiesOverCompat.completionMap (v := InfinitePlace.below (K := K) w)
      (w := w)).toMonoidHom).comp
      (Pi.evalMonoidHom _ (InfinitePlace.below (K := K) w))
def inclusion :
    NumberField.IdeleGroup (𝓞 K) K →* NumberField.IdeleGroup (𝓞 L) L :=
  mapComponents infiniteInclusion finiteInclusion
theorem finiteComponent_inclusion (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (x : NumberField.IdeleGroup (𝓞 K) K) :
    finiteComponent L w (inclusion x) =
      Units.map (FinitePlace.completionMap v w : v.adicCompletion K →* w.adicCompletion L)
        (finiteComponent K v x) := by
  have hv := FinitePlace.below_eq_of_liesOver v w
  subst v
  change finiteComponent L w (mapComponents infiniteInclusion finiteInclusion x) = _
  rw [finiteComponent_mapComponents]
  exact RestrictedProduct.mapAlongMonoidHom_apply _ _ _ _ _ _ _ _
theorem infiniteComponent_inclusion (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    infiniteComponent L w (inclusion x) =
      Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w) :
        v.Completion →* w.Completion) (infiniteComponent K v x) := by
  have hv := InfinitePlace.below_eq_of_liesOver v w
  subst v
  change infiniteComponent L w (mapComponents infiniteInclusion finiteInclusion x) = _
  rw [infiniteComponent_mapComponents]
  rfl
theorem inclusion_injective : Function.Injective (inclusion (K := K) (L := L)) := by
  classical
  intro x y h
  apply ext K
  · intro v
    let w := (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1
    apply Units.map_injective (SIC.LiesOverCompat.completionMap (v := v) (w := w)).injective
    have hc := congrArg (infiniteComponent L w) h
    rwa [infiniteComponent_inclusion v w, infiniteComponent_inclusion v w] at hc
  · intro v
    let w := FinitePlace.PrimeAbove.place v
      (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))
    apply Units.map_injective (FinitePlace.completionMap v w).injective
    have hc := congrArg (finiteComponent L w) h
    rwa [finiteComponent_inclusion v w, finiteComponent_inclusion v w] at hc
@[simp]
theorem inclusion_unitEmbedding (x : Kˣ) :
    inclusion (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x) =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (Units.map (algebraMap K L) x) := by
  apply ext L
  · intro w
    let v := InfinitePlace.below (K := K) w
    rw [infiniteComponent_inclusion v w, infiniteComponent_unitEmbedding,
      infiniteComponent_unitEmbedding]
    apply Units.ext
    change SIC.LiesOverCompat.completionMap (algebraMap K v.Completion (x : K)) =
      algebraMap L w.Completion (algebraMap K L (x : K))
    calc
      _ = algebraMap K w.Completion (x : K) :=
        (IsScalarTower.algebraMap_apply K v.Completion w.Completion (x : K)).symm
      _ = _ := IsScalarTower.algebraMap_apply K L w.Completion (x : K)
  · intro w
    let v := FinitePlace.below (K := K) w
    rw [finiteComponent_inclusion v w, finiteComponent_unitEmbedding,
      finiteComponent_unitEmbedding]
    apply Units.ext
    exact FinitePlace.completionMap_algebraMap v w (x : K)
theorem principalSubgroup_le_comap_inclusion :
    NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ≤
      (NumberField.IdeleGroup.principalSubgroup (𝓞 L) L).comap (inclusion (K := K) (L := L)) := by
  intro y hy
  obtain ⟨x, hx⟩ := hy
  change ∃ z : Lˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 L) L z =
    inclusion (K := K) (L := L) y
  refine ⟨Units.map (algebraMap K L) x, ?_⟩
  rw [← hx]
  exact (inclusion_unitEmbedding (K := K) (L := L) x).symm
@[simp]
theorem norm_inclusion (x : NumberField.IdeleGroup (𝓞 K) K) :
    norm (K := K) (L := L) (inclusion x) = x ^ Module.finrank K L := by
  apply ext K
  · intro v
    calc
      infiniteComponent K v (norm (K := K) (L := L) (inclusion x)) =
          ∏ w : InfinitePlace.PlaceAbove (L := L) v,
            (infiniteComponent K v x) ^ Module.finrank v.Completion w.1.Completion := by
        rw [infiniteComponent_norm_apply]
        apply Finset.prod_congr rfl
        intro w _
        rw [infiniteComponent_inclusion v w.1 x, InfinitePlace.localNorm_principal]
      _ = infiniteComponent K v (x ^ Module.finrank K L) := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_finrank_placeAbove]
        exact (map_pow (infiniteComponent K v) x (Module.finrank K L)).symm
  · intro v
    calc
      finiteComponent K v (norm (K := K) (L := L) (inclusion x)) =
          ∏ w : FinitePlace.PrimeAbove (L := L) v,
            (finiteComponent K v x) ^
              Module.finrank (v.adicCompletion K)
                ((FinitePlace.PrimeAbove.place v w).adicCompletion L) := by
        rw [finiteComponent_norm_apply]
        apply Finset.prod_congr rfl
        intro w _
        rw [finiteComponent_inclusion v (FinitePlace.PrimeAbove.place v w) x,
          FinitePlace.localNorm_principal]
      _ = finiteComponent K v (x ^ Module.finrank K L) := by
        rw [Finset.prod_pow_eq_pow_sum, FinitePlace.sum_finrank_primeAbove]
        exact (map_pow (finiteComponent K v) x (Module.finrank K L)).symm
end IdeleGroup
namespace IdeleClassGroup
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
def inclusion :
    NumberField.IdeleClassGroup (𝓞 K) K →* NumberField.IdeleClassGroup (𝓞 L) L :=
  QuotientGroup.map _ _ (IdeleGroup.inclusion (K := K) (L := L))
    IdeleGroup.principalSubgroup_le_comap_inclusion
@[simp]
theorem inclusion_mk (x : NumberField.IdeleGroup (𝓞 K) K) :
    inclusion (L := L) (x : NumberField.IdeleClassGroup (𝓞 K) K) =
      (IdeleGroup.inclusion (L := L) x : NumberField.IdeleClassGroup (𝓞 L) L) :=
  rfl
@[simp]
theorem norm_inclusion (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    norm (K := K) (L := L) (inclusion x) = x ^ Module.finrank K L := by
  refine Quotient.inductionOn x ?_
  intro y
  simp only [inclusion_mk, norm_mk, IdeleGroup.norm_inclusion]
  exact QuotientGroup.mk_pow
    (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) y (Module.finrank K L)
end IdeleClassGroup
end SIC
end
end

section
noncomputable section
open Filter IsDedekindDomain
open scoped BigOperators nonZeroDivisors
namespace SIC
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
theorem FractionalIdeal.count_spanSingleton
    (v : HeightOneSpectrum R) (x : K) (hx : x ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) =
      -WithZero.log (v.valuation K x) := by
  symm
  obtain ⟨n, d, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
  have hn : n ≠ 0 := by
    intro hn
    apply hx
    rw [hn, IsFractionRing.mk'_eq_div, map_zero, zero_div]
  have hspan : FractionalIdeal.spanSingleton R⁰ (IsLocalization.mk' K n d) =
      FractionalIdeal.spanSingleton R⁰ ((algebraMap R K) (d : R))⁻¹ *
        (Ideal.span {n} : Ideal R) := by
    rw [FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congrArg (FractionalIdeal.spanSingleton R⁰)
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv]
    exact mul_comm _ _
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) hspan]
  rw [v.valuation_of_mk', v.intValuation_if_neg hn,
    v.intValuation_if_neg (nonZeroDivisors.ne_zero d.property), ← WithZero.exp_sub,
    WithZero.log_exp]
  ring
variable (K) in
def primeFractionalIdeal (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
@[simp]
theorem coe_primeFractionalIdeal (v : HeightOneSpectrum R) :
    ((primeFractionalIdeal K v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal :=
  rfl
private theorem FractionalIdeal.finprod_prime_factorization
    (J : (FractionalIdeal R⁰ K)ˣ) :
    (∏ᶠ v : HeightOneSpectrum R,
      primeFractionalIdeal K v ^ FractionalIdeal.count K v
        (J : FractionalIdeal R⁰ K)) = J := by
  apply Units.ext
  change (Units.coeHom (FractionalIdeal R⁰ K))
    (∏ᶠ v : HeightOneSpectrum R,
      primeFractionalIdeal K v ^ FractionalIdeal.count K v
        (J : FractionalIdeal R⁰ K)) = (J : FractionalIdeal R⁰ K)
  rw [(Units.coeHom (FractionalIdeal R⁰ K)).map_finprod_of_injective
    Units.coeHom_injective]
  simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val,
    coe_primeFractionalIdeal] using
    FractionalIdeal.finprod_heightOneSpectrum_factorization' K J.ne_zero
theorem FractionalIdeal.ext_count {A B : FractionalIdeal R⁰ K}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, FractionalIdeal.count K v A =
      FractionalIdeal.count K v B) : A = B := by
  calc
    A = ∏ᶠ v : HeightOneSpectrum R,
        (v.asIdeal : FractionalIdeal R⁰ K) ^ FractionalIdeal.count K v A :=
      (FractionalIdeal.finprod_heightOneSpectrum_factorization' K hA).symm
    _ = ∏ᶠ v : HeightOneSpectrum R,
        (v.asIdeal : FractionalIdeal R⁰ K) ^ FractionalIdeal.count K v B := by
      apply finprod_congr
      intro v
      rw [h v]
    _ = B := FractionalIdeal.finprod_heightOneSpectrum_factorization' K hB
theorem FractionalIdeal.monoidHom_ext {G : Type*} [Monoid G]
    {f g : (FractionalIdeal R⁰ K)ˣ →* G}
    (h : ∀ v : HeightOneSpectrum R, f (primeFractionalIdeal K v) = g (primeFractionalIdeal K v)) :
    f = g := by
  apply MonoidHom.eq_of_eqOn_dense (s := Set.range (primeFractionalIdeal K))
  · apply eq_top_iff.mpr
    intro J _
    rw [← FractionalIdeal.finprod_prime_factorization J]
    apply finprod_induction (fun J ↦ J ∈ Subgroup.closure (Set.range (primeFractionalIdeal K)))
    · exact Subgroup.one_mem _
    · intro a b ha hb
      exact Subgroup.mul_mem _ ha hb
    · intro v
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self v)) _
  · exact Set.forall_mem_range.mpr h
variable (K) in
def FractionalIdeal.liftPrimes {G : Type*} [CommGroup G]
    (S : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → G) :
    (FractionalIdeal R⁰ K)ˣ →* G := by
  have hfinite (J : (FractionalIdeal R⁰ K)ˣ) :
      Function.HasFiniteMulSupport (fun v : HeightOneSpectrum R ↦
        f v ^ FractionalIdeal.count K v (J : FractionalIdeal R⁰ K)) := by
    have hfin : {v : HeightOneSpectrum R |
        FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) ≠ 0}.Finite := by
      simpa only [Filter.eventually_cofinite] using
        (FractionalIdeal.finite_factors (J : FractionalIdeal R⁰ K))
    apply hfin.subset
    intro v hv
    change f v ^ FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) ≠ 1 at hv
    simp only [Set.mem_ofPred_eq]
    intro hz
    exact hv (by simp [hz])
  refine {
    toFun J := ∏ᶠ (v : HeightOneSpectrum R) (_ : v ∉ S),
      f v ^ FractionalIdeal.count K v (J : FractionalIdeal R⁰ K)
    map_one' := by simp [FractionalIdeal.count_one]
    map_mul' := ?_ }
  intro J J'
  simp_rw [Units.val_mul, FractionalIdeal.count_mul K _ J.ne_zero J'.ne_zero, zpow_add]
  exact finprod_mem_mul_distrib' (s := {v | v ∉ S})
    ((hfinite J).inter_of_right _) ((hfinite J').inter_of_right _)
@[simp]
theorem FractionalIdeal.liftPrimes_primeFractionalIdeal_of_notMem {G : Type*}
    [CommGroup G] (S : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → G)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    FractionalIdeal.liftPrimes K S f (primeFractionalIdeal K v) = f v := by
  change (∏ᶠ (w : HeightOneSpectrum R) (_ : w ∉ S),
    f w ^ FractionalIdeal.count K w (v.asIdeal : FractionalIdeal R⁰ K)) = f v
  rw [finprod_cond_eq_prod_of_cond_iff (t := {v}) (fun w ↦
    f w ^ FractionalIdeal.count K w (v.asIdeal : FractionalIdeal R⁰ K))]
  · simp [FractionalIdeal.count_self]
  · intro w hw
    by_cases h : w = v
    · subst w
      simp [hv]
    · exfalso
      apply hw
      simp [FractionalIdeal.count_maximal_coprime K w (Ne.symm h)]
@[simp]
theorem FractionalIdeal.liftPrimes_primeFractionalIdeal_of_mem {G : Type*}
    [CommGroup G] (S : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → G)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    FractionalIdeal.liftPrimes K S f (primeFractionalIdeal K v) = 1 := by
  change (∏ᶠ (w : HeightOneSpectrum R) (_ : w ∉ S),
    f w ^ FractionalIdeal.count K w (v.asIdeal : FractionalIdeal R⁰ K)) = 1
  apply finprod_mem_eq_one_of_forall_eq_one (s := {w | w ∉ S})
  intro w hw
  have h : v ≠ w := by
    intro heq
    exact hw (heq ▸ hv)
  rw [FractionalIdeal.count_maximal_coprime K w h, zpow_zero]
variable (K) in
def FractionalIdeal.primeTo (S : Finset (HeightOneSpectrum R)) :
    Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {J | ∀ v ∈ S, FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) = 0}
  one_mem' := fun v _ ↦ by simp [FractionalIdeal.count_one]
  mul_mem' := fun {J J'} hJ hJ' v hv ↦ by
    rw [Units.val_mul, FractionalIdeal.count_mul K v J.ne_zero J'.ne_zero, hJ v hv, hJ' v hv, add_zero]
  inv_mem' := fun {J} hJ v hv ↦ by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hJ v hv, neg_zero]
theorem FractionalIdeal.mem_primeTo_iff {S : Finset (HeightOneSpectrum R)}
    {J : (FractionalIdeal R⁰ K)ˣ} :
    J ∈ FractionalIdeal.primeTo K S ↔
      ∀ v ∈ S, FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) = 0 :=
  Iff.rfl
theorem FractionalIdeal.primeTo_anti : Antitone (FractionalIdeal.primeTo (R := R) K) := by
  intro S S' h J hJ v hv
  exact hJ v (h hv)
theorem FractionalIdeal.liftPrimes_eq_of_mem_primeTo {G : Type*} [CommGroup G]
    {S S' : Finset (HeightOneSpectrum R)} (hSS' : S ⊆ S')
    (f : HeightOneSpectrum R → G) {J : (FractionalIdeal R⁰ K)ˣ}
    (hJ : J ∈ FractionalIdeal.primeTo K S') :
    FractionalIdeal.liftPrimes K S f J = FractionalIdeal.liftPrimes K S' f J := by
  change (∏ᶠ (v : HeightOneSpectrum R) (_ : v ∉ S),
      f v ^ FractionalIdeal.count K v (J : FractionalIdeal R⁰ K)) =
    (∏ᶠ (v : HeightOneSpectrum R) (_ : v ∉ S'),
      f v ^ FractionalIdeal.count K v (J : FractionalIdeal R⁰ K))
  apply finprod_mem_inter_mulSupport_eq' _ {v | v ∉ S} {v | v ∉ S'}
  intro v hv
  change f v ^ FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) ≠ 1 at hv
  constructor
  · intro hvS
    by_contra hvS'
    have hz := (FractionalIdeal.mem_primeTo_iff.mp hJ) v (not_not.mp hvS')
    exact hv (by simp [hz])
  · intro hvS' hvS
    exact hvS' (hSS' hvS)
theorem primeFractionalIdeal_mem_primeTo {S : Finset (HeightOneSpectrum R)}
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    primeFractionalIdeal K v ∈ FractionalIdeal.primeTo K S := by
  intro w hw
  have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
  rw [coe_primeFractionalIdeal, FractionalIdeal.count_maximal_coprime K w hvw]
theorem FractionalIdeal.exists_finset_mem_closure (J : (FractionalIdeal R⁰ K)ˣ) :
    ∃ T : Finset (HeightOneSpectrum R),
      (∀ v ∈ T, FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) ≠ 0) ∧
        J ∈ Subgroup.closure (primeFractionalIdeal K '' (T : Set (HeightOneSpectrum R))) := by
  classical
  have hfinite : {v : HeightOneSpectrum R |
      FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) ≠ 0}.Finite := by
    simpa only [Filter.eventually_cofinite] using
      (FractionalIdeal.finite_factors (J : FractionalIdeal R⁰ K))
  let T := hfinite.toFinset
  refine ⟨T, ?_, ?_⟩
  · intro v hv
    exact hfinite.mem_toFinset.mp hv
  · rw [← FractionalIdeal.finprod_prime_factorization J]
    apply finprod_induction
      (fun A : (FractionalIdeal R⁰ K)ˣ ↦
        A ∈ Subgroup.closure (primeFractionalIdeal K '' (T : Set (HeightOneSpectrum R))))
    · exact Subgroup.one_mem _
    · intro a b ha hb
      exact Subgroup.mul_mem _ ha hb
    · intro v
      by_cases hv : v ∈ T
      · exact Subgroup.zpow_mem _
          (Subgroup.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hv))) _
      · have hz : FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) = 0 := by
          by_contra h
          exact hv (hfinite.mem_toFinset.mpr h)
        simp [hz]
def FractionalIdeal.countHom (v : HeightOneSpectrum R) :
    (FractionalIdeal R⁰ K)ˣ →* Multiplicative ℤ where
  toFun J := Multiplicative.ofAdd (FractionalIdeal.count K v (J : FractionalIdeal R⁰ K))
  map_one' := by
    change Multiplicative.ofAdd (FractionalIdeal.count K v (1 : FractionalIdeal R⁰ K)) =
      Multiplicative.ofAdd 0
    rw [FractionalIdeal.count_one]
  map_mul' I J := by
    change Multiplicative.ofAdd (FractionalIdeal.count K v
      ((I * J : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)) =
        Multiplicative.ofAdd (FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) +
          FractionalIdeal.count K v (J : FractionalIdeal R⁰ K))
    rw [Units.val_mul, FractionalIdeal.count_mul K v I.ne_zero J.ne_zero]
theorem FractionalIdeal.pow_injective_of_ne_zero (n : ℕ) (hn : n ≠ 0)
    {A B : FractionalIdeal R⁰ K} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : A ^ n = B ^ n) : A = B := by
  have hc (v : HeightOneSpectrum R) :
      FractionalIdeal.count K v A = FractionalIdeal.count K v B := by
    have hv := congrArg (FractionalIdeal.count K v) h
    rw [FractionalIdeal.count_pow, FractionalIdeal.count_pow] at hv
    exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0) hv
  exact FractionalIdeal.ext_count hA hB hc
theorem FractionalIdeal.exists_classGroupCard_power_generator [Finite (ClassGroup R)]
    (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ I ^ Nat.card (ClassGroup R) = FractionalIdeal.spanSingleton R⁰ a := by
  let : Fintype (ClassGroup R) := Fintype.ofFinite _
  let J : (FractionalIdeal R⁰ K)ˣ := Units.mk0 I hI
  have hclass : ClassGroup.mk K (J ^ Nat.card (ClassGroup R)) = 1 := by
    rw [map_pow, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hp : ((J ^ Nat.card (ClassGroup R) : (FractionalIdeal R⁰ K)ˣ) :
      Submodule R K).IsPrincipal := ClassGroup.mk_eq_one_iff.mp hclass
  let _ : Submodule.IsPrincipal ((J ^ Nat.card (ClassGroup R) :
    (FractionalIdeal R⁰ K)ˣ) : Submodule R K) := hp
  let a : K := Submodule.IsPrincipal.generator ((J ^ Nat.card (ClassGroup R) :
    (FractionalIdeal R⁰ K)ˣ) : Submodule R K)
  have ha : I ^ Nat.card (ClassGroup R) = FractionalIdeal.spanSingleton R⁰ a := by
    apply Subtype.coe_injective
    simpa [a, J, FractionalIdeal.coe_spanSingleton, Units.val_pow_eq_pow_val] using
      (Submodule.IsPrincipal.span_singleton_generator
        ((J ^ Nat.card (ClassGroup R) : (FractionalIdeal R⁰ K)ˣ) : Submodule R K)).symm
  have ha0 : a ≠ 0 := by
    intro hz
    have hpow : I ^ Nat.card (ClassGroup R) ≠ 0 := pow_ne_zero _ hI
    apply hpow
    simpa [hz] using ha
  exact ⟨a, ha0, ha⟩
theorem Ideal.exists_classGroupCard_power_generator [Finite (ClassGroup R)]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ a : R, a ≠ 0 ∧ I ^ Nat.card (ClassGroup R) = Ideal.span {a} := by
  let : Fintype (ClassGroup R) := Fintype.ofFinite _
  let h := Nat.card (ClassGroup R)
  let J : (FractionalIdeal R⁰ K)ˣ :=
    Units.mk0 (I : FractionalIdeal R⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
  have hJpow : ((J ^ h : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      (I ^ h : FractionalIdeal R⁰ K) := by
    rw [Units.val_pow_eq_pow_val]
    rfl
  have hclass : ClassGroup.mk K (J ^ h) = 1 := by
    dsimp [h]
    rw [map_pow, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hsub : (((I ^ h : Ideal R) : FractionalIdeal R⁰ K) : Submodule R K).IsPrincipal := by
    simpa only [FractionalIdeal.coeIdeal_pow, ← hJpow] using
      (ClassGroup.mk_eq_one_iff.mp hclass)
  have hprincipal : Submodule.IsPrincipal (I ^ h : Ideal R) :=
    (IsFractionRing.coeSubmodule_isPrincipal R K).mp hsub
  let _ : Submodule.IsPrincipal (I ^ h : Ideal R) := hprincipal
  let a : R := Submodule.IsPrincipal.generator (I ^ h : Ideal R)
  have ha : I ^ h = Ideal.span {a} := by
    simpa only [a] using
      (Submodule.IsPrincipal.span_singleton_generator (I ^ h : Ideal R)).symm
  have ha0 : a ≠ 0 := by
    intro hz
    have hpow : I ^ h ≠ ⊥ := by
      rw [← (FractionalIdeal.coeIdeal_ne_zero (K := K))]
      rw [FractionalIdeal.coeIdeal_pow]
      exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
    apply hpow
    simpa [hz] using ha
  exact ⟨a, ha0, ha⟩
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField WithZero Multiplicative
open scoped SIC.FinitePlace WithZeroTopology
namespace SIC
namespace FinitePlace
section Places
variable {L L' L'' : Type*} [Field L] [Field L'] [Field L''] [NumberField L] [NumberField L']
  [NumberField L'']
def mapEquiv (σ : L ≃+* L') : HeightOneSpectrum (𝓞 L) ≃ HeightOneSpectrum (𝓞 L') :=
  HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv σ)
omit [NumberField L] [NumberField L'] in
theorem mapEquiv_asIdeal (σ : L ≃+* L') (w : HeightOneSpectrum (𝓞 L)) :
    (mapEquiv σ w).asIdeal = w.asIdeal.map (NumberField.RingOfIntegers.mapRingEquiv σ) := by
  change Ideal.comap (NumberField.RingOfIntegers.mapRingEquiv σ).symm w.asIdeal = _
  exact (Ideal.map_comap_of_equiv (NumberField.RingOfIntegers.mapRingEquiv σ)).symm
omit [NumberField L] [NumberField L'] in
@[simp]
theorem mapEquiv_symm (σ : L ≃+* L') : (mapEquiv σ).symm = mapEquiv σ.symm := by
  apply Equiv.ext
  intro w
  apply HeightOneSpectrum.ext
  rfl
omit [NumberField L] [NumberField L'] [NumberField L''] in
theorem mapEquiv_trans (σ : L ≃+* L') (τ : L' ≃+* L'') (w : HeightOneSpectrum (𝓞 L)) :
    mapEquiv (σ.trans τ) w = mapEquiv τ (mapEquiv σ w) := by
  apply HeightOneSpectrum.ext
  rfl
omit [NumberField L] in
@[simp]
theorem mapEquiv_refl (w : HeightOneSpectrum (𝓞 L)) : mapEquiv (RingEquiv.refl L) w = w := by
  apply HeightOneSpectrum.ext
  rfl
omit [NumberField L] [NumberField L'] in
theorem multiplicity_mapEquiv (σ : L ≃+* L') (I J : Ideal (𝓞 L)) :
    multiplicity (I.map (NumberField.RingOfIntegers.mapRingEquiv σ))
      (J.map (NumberField.RingOfIntegers.mapRingEquiv σ)) = multiplicity I J := by
  let e := NumberField.RingOfIntegers.mapRingEquiv σ
  let f : Ideal (𝓞 L) ≃* Ideal (𝓞 L') :=
    { e.idealComapOrderIso.symm.toEquiv with
      map_mul' := Ideal.map_mul e }
  exact multiplicity_map_eq f
private theorem intValuation_mapEquiv (σ : L ≃+* L') (w : HeightOneSpectrum (𝓞 L))
    (r : 𝓞 L) :
    (mapEquiv σ w).intValuation (NumberField.RingOfIntegers.mapRingEquiv σ r) =
      w.intValuation r := by
  let e := NumberField.RingOfIntegers.mapRingEquiv σ
  by_cases hr : r = 0
  · subst r
    simp
  have hr' : e r ≠ 0 := by simpa using hr
  rw [(mapEquiv σ w).intValuation_eq_exp_neg_multiplicity hr',
    w.intValuation_eq_exp_neg_multiplicity hr]
  congr 1
  have hs : Ideal.span {e r} = (Ideal.span {r}).map e := by
    simp only [Ideal.map_span, Set.image_singleton]
  rw [mapEquiv_asIdeal, hs]
  rw [multiplicity_mapEquiv]
theorem valuation_mapEquiv (σ : L ≃+* L') (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    (mapEquiv σ w).valuation L' (σ x) = w.valuation L x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀ σ, Valuation.map_div, Valuation.map_div]
  rw [← NumberField.RingOfIntegers.mapRingEquiv_apply σ a,
    ← NumberField.RingOfIntegers.mapRingEquiv_apply σ b,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  rw [intValuation_mapEquiv, intValuation_mapEquiv]
end Places
section Completion
variable {L L' L'' : Type*} [Field L] [Field L'] [Field L''] [NumberField L] [NumberField L']
  [NumberField L''] (σ : L ≃+* L') (w : HeightOneSpectrum (𝓞 L))
  (w' : HeightOneSpectrum (𝓞 L')) (h : mapEquiv σ w = w')
private theorem continuous_congr_of_valuation_eq {F F' : Type*} [Field F] [Field F']
    (v : Valuation F ℤᵐ⁰) (v' : Valuation F' ℤᵐ⁰) (e : F ≃+* F')
    (he : ∀ x, v' (e x) = v x) : Continuous (WithVal.congr v v' e) := by
  let f := WithVal.congr v v' e
  have hf (z : WithVal v) : (Valued.v (f z) : ℤᵐ⁰) = Valued.v z := he z.ofVal
  refine (uniformContinuous_of_continuousAt_zero f ?_).continuous
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  obtain ⟨y, hy⟩ :=
    (MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v : Valuation (WithVal v') ℤᵐ⁰))) γ.1
  let x := f.symm y
  have hxy : (Valued.v x : ℤᵐ⁰) = Valued.v y := by
    simpa [x] using (hf (f.symm y)).symm
  have hy0 : (Valued.v y : ℤᵐ⁰) ≠ 0 := by
    intro hy0
    have h0 : Valued.v.restrict y = 0 :=
      ((Valued.v : Valuation (WithVal v') ℤᵐ⁰).restrict_eq_zero_iff).2 hy0
    exact γ.ne_zero (hy.symm.trans h0)
  have hx0 : Valued.v.restrict x ≠ 0 := by
    intro h0
    exact hy0 (hxy ▸ ((Valued.v : Valuation (WithVal v) ℤᵐ⁰).restrict_eq_zero_iff).1 h0)
  refine ⟨Units.mk0 (Valued.v.restrict x) hx0, ?_⟩
  intro z hz
  change Valued.v.restrict (f z) < γ.1
  rw [← hy]
  apply ((Valued.v : Valuation (WithVal v') ℤᵐ⁰).restrict_lt_iff).2
  have hz' : (Valued.v z : ℤᵐ⁰) < Valued.v x := by
    exact ((Valued.v : Valuation (WithVal v) ℤᵐ⁰).restrict_lt_iff).1 hz
  rw [hf z, ← hxy]
  exact hz'
include h in
theorem continuous_withValCongr :
    Continuous (WithVal.congr (w.valuation L) (w'.valuation L') σ) := by
  apply continuous_congr_of_valuation_eq
  intro x
  rw [← h]
  exact valuation_mapEquiv σ w x
include h in
theorem continuous_withValCongr_symm :
    Continuous (WithVal.congr (w.valuation L) (w'.valuation L') σ).symm := by
  change Continuous (WithVal.congr (w'.valuation L') (w.valuation L) σ.symm)
  apply continuous_congr_of_valuation_eq
  intro x
  have heq : mapEquiv σ.symm w' = w := by
    rw [← h, ← mapEquiv_symm, Equiv.symm_apply_apply]
  rw [← heq]
  exact valuation_mapEquiv σ.symm w' x
def completionEquiv : w.adicCompletion L ≃+* w'.adicCompletion L' :=
  ((HeightOneSpectrum.adicCompletion.equiv L w).trans
    (UniformSpace.Completion.mapRingEquiv _ (continuous_withValCongr σ w w' h)
      (continuous_withValCongr_symm σ w w' h))).trans
    (HeightOneSpectrum.adicCompletion.equiv L' w').symm
theorem continuous_completionEquiv : Continuous (completionEquiv σ w w' h) := by
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L' w').comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion L w)
@[simp]
theorem completionEquiv_algebraMap (x : L) :
    completionEquiv σ w w' h (algebraMap L (w.adicCompletion L) x) =
      algebraMap L' (w'.adicCompletion L') (σ x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  change (UniformSpace.Completion.mapRingHom
    (WithVal.congr (w.valuation L) (w'.valuation L') σ).toRingHom
    (continuous_withValCongr σ w w' h)) (x : (w.valuation L).Completion) =
      (σ x : (w'.valuation L').Completion)
  exact UniformSpace.Completion.mapRingHom_coe _ _
theorem completionEquiv_symm :
    (completionEquiv σ w w' h).symm =
      completionEquiv σ.symm w' w (by rw [← h, ← mapEquiv_symm, Equiv.symm_apply_apply]) := by
  rfl
theorem completionEquiv_trans (τ : L' ≃+* L'') (w'' : HeightOneSpectrum (𝓞 L''))
    (h' : mapEquiv τ w' = w'') :
    (completionEquiv σ w w' h).trans (completionEquiv τ w' w'' h') =
      completionEquiv (σ.trans τ) w w'' (by rw [mapEquiv_trans, h, h']) := by
  apply RingEquiv.ext
  intro x
  have heq :
      (fun y : w.adicCompletion L =>
        completionEquiv τ w' w'' h' (completionEquiv σ w w' h y)) =
      (fun y => completionEquiv (σ.trans τ) w w'' (by rw [mapEquiv_trans, h, h']) y) := by
    apply SIC.FinitePlace.funext_completion w
    · exact (continuous_completionEquiv τ w' w'' h').comp
        (continuous_completionEquiv σ w w' h)
    · exact continuous_completionEquiv (σ.trans τ) w w'' _
    · intro a
      simp only [completionEquiv_algebraMap]
      rfl
  exact congrFun heq x
@[simp]
theorem completionEquiv_refl :
    completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w) = RingEquiv.refl _ := by
  apply RingEquiv.ext
  intro x
  have heq :
      (fun y : w.adicCompletion L =>
        completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w) y) = id := by
    apply SIC.FinitePlace.funext_completion w
    · exact continuous_completionEquiv (RingEquiv.refl L) w w _
    · exact continuous_id
    · intro a
      simp only [completionEquiv_algebraMap, RingEquiv.refl_apply,
        id_eq]
  exact congrFun heq x
@[simp]
theorem valued_completionEquiv (x : w.adicCompletion L) :
    Valued.v (completionEquiv σ w w' h x) = Valued.v x := by
  have hv : Continuous (Valued.v : w.adicCompletion L → ℤᵐ⁰) :=
    Valued.continuous_valuation_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective L w)
  have hv' : Continuous (Valued.v : w'.adicCompletion L' → ℤᵐ⁰) :=
    Valued.continuous_valuation_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective L' w')
  have heq :
      (fun y : w.adicCompletion L =>
        (Valued.v (completionEquiv σ w w' h y) : ℤᵐ⁰)) =
      (fun y => (Valued.v y : ℤᵐ⁰)) := by
    apply SIC.FinitePlace.funext_completion w
    · exact hv'.comp (continuous_completionEquiv σ w w' h)
    · exact hv
    · intro a
      simp only [completionEquiv_algebraMap]
      change Valued.v (σ a : w'.adicCompletion L') = Valued.v (a : w.adicCompletion L)
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      rw [← h]
      exact valuation_mapEquiv σ w a
  exact congrFun heq x
theorem units_map_completionEquiv_mem {x : (w.adicCompletion L)ˣ}
    (hx : x ∈ (Submonoid.ofClass (w.adicCompletionIntegers L)).units) :
    Units.map (completionEquiv σ w w' h : w.adicCompletion L →* w'.adicCompletion L') x ∈
      (Submonoid.ofClass (w'.adicCompletionIntegers L')).units := by
  apply HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
  rw [Units.coe_map]
  change Valued.v (completionEquiv σ w w' h (x : w.adicCompletion L)) = 1
  rw [valued_completionEquiv]
  exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hx
end Completion
section Algebra
variable {K L L' : Type*} [Field K] [Field L] [Field L'] [NumberField K] [NumberField L]
  [NumberField L'] [Algebra K L] [Algebra K L'] (σ : L ≃ₐ[K] L')
  (v : HeightOneSpectrum (𝓞 K))
omit [NumberField K] [NumberField L] [NumberField L'] in
theorem liesOver_mapEquiv (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    (mapEquiv σ.toRingEquiv w).asIdeal.LiesOver v.asIdeal := by
  exact Ideal.LiesOver.of_eq_map_equiv v.asIdeal
    (NumberField.RingOfIntegers.mapAlgEquiv σ) (mapEquiv_asIdeal σ.toRingEquiv w)
def PrimeAbove.mapEquiv : PrimeAbove (L := L) v ≃ PrimeAbove (L := L') v where
  toFun w :=
    haveI := liesOver_mapEquiv σ v (PrimeAbove.place v w)
    PrimeAbove.mk v (FinitePlace.mapEquiv σ.toRingEquiv (PrimeAbove.place v w))
  invFun w' :=
    haveI := liesOver_mapEquiv σ.symm v (PrimeAbove.place v w')
    PrimeAbove.mk v (FinitePlace.mapEquiv σ.symm.toRingEquiv (PrimeAbove.place v w'))
  left_inv w := by
    apply (PrimeAbove.place_injective v)
    simpa only [PrimeAbove.place_mk, AlgEquiv.symm_toRingEquiv, ← mapEquiv_symm] using
      (FinitePlace.mapEquiv σ.toRingEquiv).symm_apply_apply (PrimeAbove.place v w)
  right_inv w' := by
    apply (PrimeAbove.place_injective v)
    simpa only [PrimeAbove.place_mk, AlgEquiv.symm_toRingEquiv, ← mapEquiv_symm] using
      (FinitePlace.mapEquiv σ.toRingEquiv).apply_symm_apply (PrimeAbove.place v w')
variable (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
  [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
  (h : FinitePlace.mapEquiv σ.toRingEquiv w = w')
@[simp]
theorem completionEquiv_completionMap (a : v.adicCompletion K) :
    completionEquiv σ.toRingEquiv w w' h (completionMap v w a) = completionMap v w' a := by
  have heq :
      (fun y : v.adicCompletion K =>
        completionEquiv σ.toRingEquiv w w' h (completionMap v w y)) =
      (fun y => completionMap v w' y) := by
    apply SIC.FinitePlace.funext_completion v
    · exact (continuous_completionEquiv σ.toRingEquiv w w' h).comp
        (continuous_completionMap v w)
    · exact continuous_completionMap v w'
    · intro x
      simp only [completionMap_algebraMap,
        completionEquiv_algebraMap]
      exact congrArg (algebraMap L' (w'.adicCompletion L')) (σ.commutes x)
  exact congrFun heq a
def completionAlgEquiv : w.adicCompletion L ≃ₐ[v.adicCompletion K] w'.adicCompletion L' :=
  AlgEquiv.ofRingEquiv (f := completionEquiv σ.toRingEquiv w w' h)
    (completionEquiv_completionMap σ v w w' h)
@[simp]
theorem localNorm_completionEquiv (x : (w.adicCompletion L)ˣ) :
    localNorm v w'
        (Units.map (completionEquiv σ.toRingEquiv w w' h :
          w.adicCompletion L →* w'.adicCompletion L') x) =
      localNorm v w x := by
  apply Units.ext
  rw [localNorm_val, localNorm_val, Units.coe_map]
  exact Algebra.norm_eq_of_algEquiv (completionAlgEquiv σ v w w' h) x
end Algebra
section Action
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
instance instMulActionHeightOneSpectrum : MulAction (L ≃ₐ[K] L) (HeightOneSpectrum (𝓞 L)) where
  smul σ w := mapEquiv σ.toRingEquiv w
  one_smul w := by
    apply HeightOneSpectrum.ext
    rfl
  mul_smul σ τ w := by
    apply HeightOneSpectrum.ext
    rfl
theorem smul_def (σ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) :
    σ • w = mapEquiv σ.toRingEquiv w :=
  rfl
open scoped Pointwise in
@[simp] theorem asIdeal_smul (σ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) :
    (σ • w).asIdeal = σ • w.asIdeal := by
  rw [smul_def, mapEquiv_asIdeal, Ideal.pointwise_smul_def]
  rfl
open scoped Pointwise in
theorem stabilizer_eq_stabilizer_asIdeal (w : HeightOneSpectrum (𝓞 L)) :
    MulAction.stabilizer (L ≃ₐ[K] L) w = MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff, HeightOneSpectrum.ext_iff, asIdeal_smul]
instance liesOver_smul (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    (σ • w).asIdeal.LiesOver v.asIdeal :=
  liesOver_mapEquiv σ v w
theorem completionEquiv_mul [NumberField L] (σ τ : L ≃ₐ[K] L)
    {w w' w'' : HeightOneSpectrum (𝓞 L)} (hτ : τ • w = w') (hσ : σ • w' = w'')
    (y : w.adicCompletion L) :
    completionEquiv (σ * τ).toRingEquiv w w'' (by rw [← smul_def, mul_smul, hτ, hσ]) y =
      completionEquiv σ.toRingEquiv w' w'' hσ (completionEquiv τ.toRingEquiv w w' hτ y) := by
  have heq := completionEquiv_trans τ.toRingEquiv w w' hτ σ.toRingEquiv w'' hσ
  have hmul : (σ * τ).toRingEquiv = τ.toRingEquiv.trans σ.toRingEquiv := by
    ext a
    rfl
  simpa only [hmul, RingEquiv.trans_apply] using
    congrArg (fun e : w.adicCompletion L ≃+* w''.adicCompletion L ↦ e y) heq.symm
variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
instance PrimeAbove.mulAction : MulAction (L ≃ₐ[K] L) (PrimeAbove (L := L) v) where
  smul σ w := PrimeAbove.mapEquiv σ v w
  one_smul w := by
    apply PrimeAbove.place_injective v
    change FinitePlace.mapEquiv (1 : L ≃ₐ[K] L).toRingEquiv
      (PrimeAbove.place v w) = _
    exact mapEquiv_refl (PrimeAbove.place v w)
  mul_smul σ τ w := by
    apply PrimeAbove.place_injective v
    change FinitePlace.mapEquiv (σ * τ).toRingEquiv (PrimeAbove.place v w) =
      FinitePlace.mapEquiv σ.toRingEquiv
        (FinitePlace.mapEquiv τ.toRingEquiv (PrimeAbove.place v w))
    exact mapEquiv_trans τ.toRingEquiv σ.toRingEquiv (PrimeAbove.place v w)
omit [NumberField K] [NumberField L] in
@[simp] theorem PrimeAbove.place_smul (σ : L ≃ₐ[K] L) (w : PrimeAbove (L := L) v) :
    PrimeAbove.place v (σ • w) = σ • PrimeAbove.place v w := by
  rfl
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.mapEquiv_place_eq_of_smul_eq (σ : L ≃ₐ[K] L)
    (w w' : PrimeAbove (L := L) v) (h : σ • w = w') :
    FinitePlace.mapEquiv σ.toRingEquiv (PrimeAbove.place v w) = PrimeAbove.place v w' := by
  simpa only [PrimeAbove.place_smul, smul_def] using congrArg (PrimeAbove.place v) h
end Action
section Ramification
variable {F E L : Type*} [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Normal F E]
theorem integers_restrictNormal_commutes (τ : L ≃ₐ[F] L) :
    (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom.comp
        (algebraMap (𝓞 E) (𝓞 L)) =
      (algebraMap (𝓞 E) (𝓞 L)).comp
        (NumberField.RingOfIntegers.mapRingEquiv
          (τ.restrictNormal E).toRingEquiv).toRingHom := by
  ext x
  change τ (algebraMap E L (x : E)) =
    algebraMap E L ((τ.restrictNormal E) (x : E))
  exact (AlgEquiv.restrictNormal_commutes τ E (x : E)).symm
theorem integers_restrictNormal_commutes_symm (τ : L ≃ₐ[F] L) :
    (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv).symm.toRingHom.comp
        (algebraMap (𝓞 E) (𝓞 L)) =
      (algebraMap (𝓞 E) (𝓞 L)).comp
        (NumberField.RingOfIntegers.mapRingEquiv
          (τ.restrictNormal E).toRingEquiv).symm.toRingHom := by
  ext x
  change τ.symm (algebraMap E L (x : E)) =
    algebraMap E L ((τ.restrictNormal E).symm (x : E))
  apply τ.injective
  rw [τ.apply_symm_apply, ← AlgEquiv.restrictNormal_commutes τ E,
    AlgEquiv.apply_symm_apply]
theorem below_mapEquiv_restrictNormal (τ : L ≃ₐ[F] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    below (K := E) (mapEquiv τ.toRingEquiv w) =
      mapEquiv (τ.restrictNormal E).toRingEquiv (below (K := E) w) := by
  let eL := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
  let eE := NumberField.RingOfIntegers.mapRingEquiv (τ.restrictNormal E).toRingEquiv
  have hs : eL.symm.toRingHom.comp (algebraMap (𝓞 E) (𝓞 L)) =
      (algebraMap (𝓞 E) (𝓞 L)).comp eE.symm.toRingHom :=
    integers_restrictNormal_commutes_symm τ
  apply HeightOneSpectrum.ext
  rw [mapEquiv_asIdeal]
  change ((mapEquiv τ.toRingEquiv w).asIdeal).comap (algebraMap (𝓞 E) (𝓞 L)) =
    (w.asIdeal.comap (algebraMap (𝓞 E) (𝓞 L))).map eE
  rw [mapEquiv_asIdeal]
  change (w.asIdeal.map (eL : 𝓞 L →+* 𝓞 L)).comap
      (algebraMap (𝓞 E) (𝓞 L)) =
    (w.asIdeal.comap (algebraMap (𝓞 E) (𝓞 L))).map
      (eE : 𝓞 E →+* 𝓞 E)
  rw [Ideal.map_comap_of_equiv eL, Ideal.map_comap_of_equiv eE]
  change Ideal.comap (algebraMap (𝓞 E) (𝓞 L))
      (Ideal.comap eL.symm.toRingHom w.asIdeal) =
    Ideal.comap eE.symm.toRingHom
      (Ideal.comap (algebraMap (𝓞 E) (𝓞 L)) w.asIdeal)
  rw [Ideal.comap_comap, Ideal.comap_comap, hs]
theorem extendedPrime_mapEquiv (τ : L ≃ₐ[F] L)
    (v : HeightOneSpectrum (𝓞 E)) :
    ((mapEquiv (τ.restrictNormal E).toRingEquiv v).asIdeal).map
        (algebraMap (𝓞 E) (𝓞 L)) =
      (v.asIdeal.map (algebraMap (𝓞 E) (𝓞 L))).map
        (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv) := by
  let eE := NumberField.RingOfIntegers.mapRingEquiv (τ.restrictNormal E).toRingEquiv
  let eL := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
  rw [mapEquiv_asIdeal]
  change Ideal.map (algebraMap (𝓞 E) (𝓞 L))
      (Ideal.map eE.toRingHom v.asIdeal) =
    Ideal.map eL.toRingHom
      (Ideal.map (algebraMap (𝓞 E) (𝓞 L)) v.asIdeal)
  rw [Ideal.map_map, Ideal.map_map, ← integers_restrictNormal_commutes τ]
variable [NumberField L]
theorem ramificationIdx_mapEquiv (τ : L ≃ₐ[F] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (mapEquiv τ.toRingEquiv w).asIdeal.ramificationIdx (𝓞 E) =
      w.asIdeal.ramificationIdx (𝓞 E) := by
  let v := below (K := E) w
  let σ := τ.restrictNormal E
  let eL := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hover : (mapEquiv τ.toRingEquiv w).asIdeal.LiesOver
      (mapEquiv σ.toRingEquiv v).asIdeal := by
    constructor
    exact (congrArg HeightOneSpectrum.asIdeal
      (below_mapEquiv_restrictNormal τ w)).symm
  have hp : v.asIdeal.map (algebraMap (𝓞 E) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot v.ne_bot
  have hp' : (mapEquiv σ.toRingEquiv v).asIdeal.map
      (algebraMap (𝓞 E) (𝓞 L)) ≠ ⊥ := by
    rw [extendedPrime_mapEquiv]
    exact fun h ↦ hp ((Ideal.map_eq_bot_iff_of_injective eL.injective).mp h)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hp',
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hp,
    extendedPrime_mapEquiv, mapEquiv_asIdeal]
  exact multiplicity_mapEquiv τ.toRingEquiv w.asIdeal
    (v.asIdeal.map (algebraMap (𝓞 E) (𝓞 L)))
variable [NumberField E]
theorem mapEquiv_mem_ramifiedSet_iff (τ : L ≃ₐ[F] L) (v : HeightOneSpectrum (𝓞 E)) :
    mapEquiv (τ.restrictNormal E).toRingEquiv v ∈ ramifiedSet E L ↔ v ∈ ramifiedSet E L := by
  constructor
  · intro hv
    obtain ⟨w', hw', hram⟩ := mem_ramifiedSet.mp hv
    let w := (mapEquiv τ.toRingEquiv).symm w'
    have hmap : mapEquiv τ.toRingEquiv w = w' := Equiv.apply_symm_apply _ _
    have hbelow : below (K := E) w = v := by
      apply (mapEquiv (τ.restrictNormal E).toRingEquiv).injective
      rw [← below_mapEquiv_restrictNormal τ w, hmap, hw']
    have hr : w.asIdeal.ramificationIdx (𝓞 E) ≠ 1 := by
      rw [← ramificationIdx_mapEquiv τ w, hmap]
      exact hram
    exact mem_ramifiedSet.mpr ⟨w, hbelow, hr⟩
  · intro hv
    obtain ⟨w, hw, hram⟩ := mem_ramifiedSet.mp hv
    apply mem_ramifiedSet.mpr
    refine ⟨mapEquiv τ.toRingEquiv w, ?_, ?_⟩
    · rw [below_mapEquiv_restrictNormal τ w, hw]
    · rw [ramificationIdx_mapEquiv]
      exact hram
end Ramification
end FinitePlace
end SIC
end
end

section
noncomputable section
open Filter IsDedekindDomain NumberField
open scoped BigOperators nonZeroDivisors NumberField NumberField.AdeleRing RestrictedProduct
namespace SIC
universe u
namespace FiniteAdeleRing
variable {K : Type u} [Field K] [NumberField K]
private theorem valued_ne_zero
    (x : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) : Valued.v (x.1 v) ≠ 0 := by
  exact (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) _)).2
    ((RestrictedProduct.unitsEquiv _ x v).ne_zero)
private theorem hasFiniteMulSupport_primePower
    (x : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v (x.1 v)))).HasFiniteMulSupport := by
  apply (IsDedekindDomain.FiniteAdeleRing.hasFiniteMulSupport_valued x).subset
  intro v hv
  rw [Function.mem_mulSupport] at hv ⊢
  intro hval
  apply hv
  rw [hval, WithZero.log_one, neg_zero, zpow_zero]
def toFractionalIdeal :
    (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ →*
      (FractionalIdeal (𝓞 K)⁰ K)ˣ := by
  refine
    { toFun := fun x ↦ Units.mk0
        (∏ᶠ v : HeightOneSpectrum (𝓞 K),
          (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
            (-WithZero.log (Valued.v (x.1 v))))
        (finprod_ne_zero fun v ↦
          zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))
      map_one' := ?_
      map_mul' := ?_ }
  · apply Units.ext
    change (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v ((1 :
          (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ).1 v)))) =
      (1 : FractionalIdeal (𝓞 K)⁰ K)
    calc
      _ = ∏ᶠ _v : HeightOneSpectrum (𝓞 K),
          (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        apply finprod_congr
        intro v
        change (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (-WithZero.log (Valued.v (1 : v.adicCompletion K))) = 1
        rw [map_one, WithZero.log_one, neg_zero, zpow_zero]
      _ = 1 := finprod_one
  · intro x y
    apply Units.ext
    change (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v ((x * y).1 v)))) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (-WithZero.log (Valued.v (x.1 v)))) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (-WithZero.log (Valued.v (y.1 v)))
    rw [← finprod_mul_distrib (hasFiniteMulSupport_primePower x)
      (hasFiniteMulSupport_primePower y)]
    apply finprod_congr
    intro v
    change (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v (x.1 v * y.1 v))) = _
    rw [map_mul, WithZero.log_mul (valued_ne_zero x v) (valued_ne_zero y v)]
    rw [neg_add, zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]
@[simp]
theorem coe_toFractionalIdeal (x :
    (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ) :
    ((toFractionalIdeal x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (-WithZero.log (Valued.v (x.1 v))) := by
  rfl
end FiniteAdeleRing
namespace IdeleGroup
variable {K : Type u} [Field K] [NumberField K]
def toFractionalIdeal :
    NumberField.IdeleGroup (𝓞 K) K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ := by
  exact FiniteAdeleRing.toFractionalIdeal.comp <| Units.map <|
    MonoidHom.snd (NumberField.InfiniteAdeleRing K)
      (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)
@[simp]
theorem coe_toFractionalIdeal (x : NumberField.IdeleGroup (𝓞 K) K) :
    ((toFractionalIdeal x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (-WithZero.log (Valued.v
            ((finiteComponent K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K))) := by
  rw [toFractionalIdeal, MonoidHom.comp_apply, FiniteAdeleRing.coe_toFractionalIdeal]
  rfl
theorem coe_toFractionalIdeal_unitEmbedding (x : Kˣ) :
    ((toFractionalIdeal (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x) :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by
  rw [coe_toFractionalIdeal]
  calc
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          FractionalIdeal.count K v
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) := by
      apply finprod_congr
      intro v
      congr 1
      rw [finiteComponent_unitEmbedding]
      change -WithZero.log (Valued.v ((x : K) : v.adicCompletion K)) = _
      rw [v.valuedAdicCompletion_eq_valuation']
      exact (FractionalIdeal.count_spanSingleton v (x : K) x.ne_zero).symm
    _ = _ := FractionalIdeal.finprod_heightOneSpectrum_factorization' K
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
theorem toFractionalIdeal_unitEmbedding (x : Kˣ) :
    toFractionalIdeal (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x) =
      toPrincipalIdeal (𝓞 K) K x := by
  apply Units.ext
  rw [coe_toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal]
theorem count_toFractionalIdeal (x : NumberField.IdeleGroup (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
        ((toFractionalIdeal x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      -WithZero.log (Valued.v
        ((finiteComponent K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K)) := by
  rw [coe_toFractionalIdeal]
  apply FractionalIdeal.count_finprod
  filter_upwards [((componentsEquiv K x).2).2] with w hw
  have hw' : Valued.v
      ((finiteComponent K w x : (w.adicCompletion K)ˣ) : w.adicCompletion K) = 1 :=
    IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hw
  rw [hw', WithZero.log_one, neg_zero]
theorem toFractionalIdeal_eq_one_iff (x : NumberField.IdeleGroup (𝓞 K) K) :
    toFractionalIdeal x = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        Valued.v ((finiteComponent K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
  constructor
  · intro hx v
    have hcount := count_toFractionalIdeal x v
    rw [hx, Units.val_one, FractionalIdeal.count_one] at hcount
    have hlog : WithZero.log (Valued.v
        ((finiteComponent K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K)) = 0 := by
      omega
    have hne : Valued.v
        ((finiteComponent K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K) ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) _)).2
        (finiteComponent K v x).ne_zero
    calc
      _ = WithZero.exp (WithZero.log
          (Valued.v ((finiteComponent K v x : (v.adicCompletion K)ˣ) :
            v.adicCompletion K))) := (WithZero.exp_log hne).symm
      _ = 1 := by rw [hlog, WithZero.exp_zero]
  · intro hx
    apply Units.ext
    rw [coe_toFractionalIdeal]
    calc
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (-WithZero.log (Valued.v
            ((finiteComponent K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K)))) =
          ∏ᶠ _v : HeightOneSpectrum (𝓞 K), (1 : FractionalIdeal (𝓞 K)⁰ K) := by
            apply finprod_congr
            intro v
            rw [hx v, WithZero.log_one, neg_zero, zpow_zero]
      _ = 1 := finprod_one
def idealClass : NumberField.IdeleGroup (𝓞 K) K →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp toFractionalIdeal
@[simp]
theorem idealClass_unitEmbedding (x : Kˣ) :
    idealClass (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x) = 1 := by
  rw [idealClass, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff]
  exact ⟨x, coe_toFractionalIdeal_unitEmbedding x⟩
theorem coe_toFractionalIdeal_ofAdicCompletion
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    ((toFractionalIdeal (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x) :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v (x : v.adicCompletion K))) := by
  rw [coe_toFractionalIdeal]
  calc
    _ = (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v
          ((finiteComponent K v
            (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x) :
              (v.adicCompletion K)ˣ) : v.adicCompletion K))) := by
      apply finprod_eq_single
      intro w hw
      rw [finiteComponent_ofAdicCompletion_of_ne K v w hw x, Units.val_one,
        map_one, WithZero.log_one, neg_zero, zpow_zero]
    _ = _ := by rw [finiteComponent_ofAdicCompletion_self K]
theorem coe_toFractionalIdeal_ofAdicCompletion_uniformizer
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    ((toFractionalIdeal (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x) :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [coe_toFractionalIdeal_ofAdicCompletion, hx, WithZero.log_exp, neg_neg, zpow_one]
end IdeleGroup
namespace IdeleGroup
variable {K : Type u} [Field K] [NumberField K]
private def finiteLocalOfFractionalIdeal :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* FiniteLocalIdele K where
  toFun J := ⟨fun v ↦ FinitePlace.uniformizer v ^
      FractionalIdeal.count K v ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K),
    by
      filter_upwards [FractionalIdeal.finite_factors (J : FractionalIdeal (𝓞 K)⁰ K)]
        with v hv
      simp [hv]⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    change FinitePlace.uniformizer v ^
      FractionalIdeal.count K v (1 : FractionalIdeal (𝓞 K)⁰ K) = 1
    rw [FractionalIdeal.count_one, zpow_zero]
  map_mul' := by
    intro J J'
    apply RestrictedProduct.ext
    intro v
    change FinitePlace.uniformizer v ^
        FractionalIdeal.count K v ((J * J' : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) =
      FinitePlace.uniformizer v ^ FractionalIdeal.count K v
          (J : FractionalIdeal (𝓞 K)⁰ K) *
        FinitePlace.uniformizer v ^ FractionalIdeal.count K v
          (J' : FractionalIdeal (𝓞 K)⁰ K)
    rw [Units.val_mul, FractionalIdeal.count_mul K v J.ne_zero J'.ne_zero, zpow_add]
def ofFractionalIdeal :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* NumberField.IdeleGroup (𝓞 K) K :=
  (componentsEquiv K).symm.toMonoidHom.comp
    ((MonoidHom.inr (InfiniteLocalIdele K) (FiniteLocalIdele K)).comp
      finiteLocalOfFractionalIdeal)
@[simp]
theorem finiteComponent_ofFractionalIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent K v (ofFractionalIdeal J) =
      FinitePlace.uniformizer v ^
        FractionalIdeal.count K v ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
  rfl
@[simp]
theorem infiniteComponent_ofFractionalIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (w : InfinitePlace K) : infiniteComponent K w (ofFractionalIdeal J) = 1 := by
  simp [ofFractionalIdeal, infiniteComponent_apply]
@[simp]
theorem toFractionalIdeal_ofFractionalIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    toFractionalIdeal (ofFractionalIdeal J) = J := by
  apply Units.ext
  rw [coe_toFractionalIdeal]
  calc
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v
          ((finiteComponent K v (ofFractionalIdeal J) : (v.adicCompletion K)ˣ) :
            v.adicCompletion K)))) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K) := by
      apply finprod_congr
      intro v
      congr 1
      rw [finiteComponent_ofFractionalIdeal]
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, FinitePlace.valued_uniformizer,
        WithZero.log_zpow,
        WithZero.log_exp]
      simp
    _ = J := FractionalIdeal.finprod_heightOneSpectrum_factorization' K J.ne_zero
end IdeleGroup
namespace IdeleClassGroup
variable {K : Type u} [Field K] [NumberField K]
def idealClass : NumberField.IdeleClassGroup (𝓞 K) K →* ClassGroup (𝓞 K) := by
  apply QuotientGroup.lift (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
    IdeleGroup.idealClass
  rintro y ⟨x, rfl⟩
  exact IdeleGroup.idealClass_unitEmbedding x
end IdeleClassGroup
end SIC
open FractionalIdeal
namespace SIC
variable {K K' : Type*} [Field K] [Field K'] [NumberField K] [NumberField K']
namespace FractionalIdeal
def congr (σ : K ≃+* K') : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (FractionalIdeal (𝓞 K')⁰ K')ˣ :=
  liftPrimes K ∅ (fun v ↦ primeFractionalIdeal K' (FinitePlace.mapEquiv σ v))
@[simp]
theorem congr_primeFractionalIdeal (σ : K ≃+* K') (v : HeightOneSpectrum (𝓞 K)) :
    congr σ (primeFractionalIdeal K v) = primeFractionalIdeal K' (FinitePlace.mapEquiv σ v) :=
  liftPrimes_primeFractionalIdeal_of_notMem ∅ _ (Finset.notMem_empty v)
theorem count_congr (σ : K ≃+* K') (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    count K' (FinitePlace.mapEquiv σ v)
        (congr σ J : FractionalIdeal (𝓞 K')⁰ K') =
      count K v (J : FractionalIdeal (𝓞 K)⁰ K) := by
  have heq : (countHom (K := K') (FinitePlace.mapEquiv σ v)).comp (congr σ) =
      countHom (K := K) v := by
    apply monoidHom_ext
    intro w
    change Multiplicative.ofAdd
        (count K' (FinitePlace.mapEquiv σ v)
          (congr σ (primeFractionalIdeal K w) : FractionalIdeal (𝓞 K')⁰ K')) =
      Multiplicative.ofAdd (count K v (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K))
    rw [congr_primeFractionalIdeal]
    congr 1
    change count K' (FinitePlace.mapEquiv σ v)
      ((FinitePlace.mapEquiv σ w).asIdeal : FractionalIdeal (𝓞 K')⁰ K') =
        count K v (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    by_cases h : w = v
    · subst w
      rw [count_self, count_self]
    · have h' : FinitePlace.mapEquiv σ w ≠ FinitePlace.mapEquiv σ v :=
        fun he ↦ h ((FinitePlace.mapEquiv σ).injective he)
      rw [count_maximal_coprime K' _ h', count_maximal_coprime K _ h]
  exact Multiplicative.ofAdd.injective (congrArg (fun f :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Multiplicative ℤ ↦ f J) heq)
end FractionalIdeal
end SIC
end
end
