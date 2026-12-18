import Mathlib.NumberTheory.RamificationInertia.Galois
import Conjectures.QuantumProblems.SicAllDimensions.P053
import Conjectures.QuantumProblems.SicAllDimensions.P054
import Conjectures.QuantumProblems.SicAllDimensions.P055
import Conjectures.QuantumProblems.SicAllDimensions.P056

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace Pointwise
namespace SIC
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
def completionFamily : PermutedAlgebraFamily K (v.adicCompletion K) L
    (PrimeAbove (L := L) v) (fun i => (PrimeAbove.place v i).adicCompletion L) where
  map σ i j h := completionAlgEquiv σ v (PrimeAbove.place v i) (PrimeAbove.place v j)
    (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ i j h)
  map_one := by
    intro i
    apply AlgEquiv.ext
    intro x
    change completionEquiv (RingEquiv.refl L) (PrimeAbove.place v i)
      (PrimeAbove.place v i) (mapEquiv_refl _) x = x
    rw [completionEquiv_refl]
    rfl
  map_mul := by
    intro σ τ i j l hij hjl
    apply AlgEquiv.ext
    intro x
    exact completionEquiv_mul σ τ
      (PrimeAbove.mapEquiv_place_eq_of_smul_eq v τ i j hij)
      (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ j l hjl) x
  map_algebraMap := by
    intro σ i j h x
    exact completionEquiv_algebraMap σ.toRingEquiv (PrimeAbove.place v i)
      (PrimeAbove.place v j) (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ i j h) x
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.stabilizer_eq (i : PrimeAbove (L := L) v) :
    MulAction.stabilizer (L ≃ₐ[K] L) i =
      MulAction.stabilizer (L ≃ₐ[K] L) (PrimeAbove.place v i) := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    simpa only [PrimeAbove.place_smul] using congrArg (PrimeAbove.place v) h
  · intro h
    apply PrimeAbove.place_injective v
    simpa only [PrimeAbove.place_smul] using h
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.stabilizer_mk :
    MulAction.stabilizer (L ≃ₐ[K] L) (PrimeAbove.mk v w) =
      MulAction.stabilizer (L ≃ₐ[K] L) w := by
  simpa only [PrimeAbove.place_mk] using
    (PrimeAbove.stabilizer_eq v (PrimeAbove.mk v w))
def decompositionHom :
    MulAction.stabilizer (L ≃ₐ[K] L) w →*
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
  ((completionFamily (L := L) v).fiber (PrimeAbove.mk v w)).comp
    (MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm).toMonoidHom
@[simp]
theorem decompositionHom_algebraMap (σ : MulAction.stabilizer (L ≃ₐ[K] L) w) (x : L) :
    decompositionHom v w σ (algebraMap L (w.adicCompletion L) x) =
      algebraMap L (w.adicCompletion L) ((σ : L ≃ₐ[K] L) x) := by
  exact (completionFamily (L := L) v).fiber_algebraMap (PrimeAbove.mk v w)
    ((MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm) σ) x
variable [IsGalois K L]
theorem exists_smul_eq (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver v.asIdeal] :
    ∃ σ : L ≃ₐ[K] L, σ • w = w' := by
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal w'.asIdeal
    (L ≃ₐ[K] L)
  exact ⟨σ, HeightOneSpectrum.ext (by rw [SIC.FinitePlace.asIdeal_smul, hσ])⟩
theorem PrimeAbove.exists_smul_eq
    (i j : PrimeAbove (L := L) v) : ∃ σ : L ≃ₐ[K] L, σ • i = j := by
  obtain ⟨σ, hσ⟩ := SIC.FinitePlace.exists_smul_eq v (PrimeAbove.place v i)
    (PrimeAbove.place v j)
  exact ⟨σ, (PrimeAbove.place_injective v) (by
    simpa only [PrimeAbove.place_smul] using hσ)⟩
theorem finrank_eq_card_stabilizer :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w) := by
  have h := (completionFamily (L := L) v).finrank_eq_card_stabilizer
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)
  convert h using 1
  · rfl
  · rw [PrimeAbove.stabilizer_eq]
    rfl
theorem finrank_dvd_finrank :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) ∣ Module.finrank K L := by
  have h := (completionFamily (L := L) v).finrank_dvd_finrank
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)
  convert h using 1
  rfl
theorem finrank_eq_ramificationIdx_mul_inertiaDeg :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) := by
  have : v.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot _ v.ne_bot
  have : Finite ((𝓞 K) ⧸ v.asIdeal) := inferInstance
  have : Finite v.asIdeal.ResidueField := inferInstance
  have : PerfectField v.asIdeal.ResidueField := PerfectField.ofFinite
  calc
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
        Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w) :=
      finrank_eq_card_stabilizer v w
    _ = Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) := by
      rw [stabilizer_eq_stabilizer_asIdeal (K := K) w]
    _ = v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) :=
      Ideal.card_stabilizer_eq (G := L ≃ₐ[K] L) v.asIdeal w.asIdeal
    _ = w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) := by
      rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (L ≃ₐ[K] L),
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (L ≃ₐ[K] L)]
theorem decompositionHom_bijective : Function.Bijective (decompositionHom v w) :=
  ((completionFamily (L := L) v).fiber_bijective
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)).comp
      (MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm).bijective
def decompositionEquiv :
    MulAction.stabilizer (L ≃ₐ[K] L) w ≃*
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
  (MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm).trans
    ((completionFamily (L := L) v).decompositionEquiv
      (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w))
instance isGalois_adicCompletion : IsGalois (v.adicCompletion K) (w.adicCompletion L) :=
  (completionFamily (L := L) v).isGalois
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)
theorem valued_algEquiv_apply
    (σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
    (x : w.adicCompletion L) : Valued.v (σ x) = Valued.v x := by
  obtain ⟨τ, rfl⟩ := (decompositionHom_bijective v w).2 σ
  exact valued_completionEquiv (τ : L ≃ₐ[K] L).toRingEquiv w w
    (MulAction.mem_stabilizer_iff.mp τ.2) x
theorem mem_range_completionMap_iff (x : w.adicCompletion L) :
    x ∈ (completionMap v w).range ↔
      ∀ σ : MulAction.stabilizer (L ≃ₐ[K] L) w, decompositionHom v w σ x = x :=
  by
    exact (completionFamily (L := L) v).mem_range_algebraMap_iff_reindex
      (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)
      (MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm) x
theorem prod_completionEquiv_eq_completionMap_norm (w' : HeightOneSpectrum (𝓞 L))
    [w'.asIdeal.LiesOver v.asIdeal] [Fintype {σ : L ≃ₐ[K] L // σ • w' = w}]
    (y : w'.adicCompletion L) :
    ∏ σ : {σ : L ≃ₐ[K] L // σ • w' = w},
        completionEquiv (σ : L ≃ₐ[K] L).toRingEquiv w' w σ.2 y =
      completionMap v w (Algebra.norm (v.adicCompletion K) y) := by
  let _ : Fintype {σ : L ≃ₐ[K] L // σ • PrimeAbove.mk v w' = PrimeAbove.mk v w} :=
    Fintype.ofFinite _
  let e : {σ : L ≃ₐ[K] L // σ • w' = w} ≃
      {σ : L ≃ₐ[K] L // σ • PrimeAbove.mk v w' = PrimeAbove.mk v w} :=
    Equiv.subtypeEquivRight (fun σ => by
      constructor
      · intro h
        apply PrimeAbove.place_injective v
        simpa only [PrimeAbove.place_smul, PrimeAbove.place_mk] using h
      · intro h
        have hh := congrArg (PrimeAbove.place v) h
        simpa only [PrimeAbove.place_smul, PrimeAbove.place_mk] using hh)
  have hreindex :
      (∏ σ : {σ : L ≃ₐ[K] L // σ • w' = w},
        completionEquiv (σ : L ≃ₐ[K] L).toRingEquiv w' w σ.2 y) =
      (∏ σ : {σ : L ≃ₐ[K] L // σ • PrimeAbove.mk v w' = PrimeAbove.mk v w},
        (completionFamily (L := L) v).map σ (PrimeAbove.mk v w') (PrimeAbove.mk v w)
          σ.2 y) := by
    apply Fintype.prod_equiv e _ _
    intro σ
    rfl
  have hprod := (completionFamily (L := L) v).prod_map_eq_algebraMap_norm
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v)
    (PrimeAbove.mk v w') (PrimeAbove.mk v w) y
  exact hreindex.trans hprod
def PrimeAbove.decompositionEquiv (w : PrimeAbove (L := L) v) :
    MulAction.stabilizer (L ≃ₐ[K] L) w ≃*
      ((PrimeAbove.place v w).adicCompletion L ≃ₐ[v.adicCompletion K]
        (PrimeAbove.place v w).adicCompletion L) :=
  (completionFamily (L := L) v).decompositionEquiv
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) w
instance PrimeAbove.isCyclic [IsCyclic (L ≃ₐ[K] L)]
    (w : PrimeAbove (L := L) v) :
    IsCyclic ((PrimeAbove.place v w).adicCompletion L ≃ₐ[v.adicCompletion K]
      (PrimeAbove.place v w).adicCompletion L) :=
  isCyclic_of_surjective (PrimeAbove.decompositionEquiv v w).toMonoidHom
    (PrimeAbove.decompositionEquiv v w).surjective
end FinitePlace
end SIC
end
end

section
noncomputable section
open NumberField
open scoped SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC
namespace InfinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
def completionFamily : PermutedAlgebraFamily K v.Completion L (PlaceAbove (L := L) v)
    (fun i => i.1.Completion) where
  map σ i j h := completionAlgEquiv σ v i.1 j.1
    (PlaceAbove.mapEquiv_coe_eq_of_smul_eq v σ i j h)
  map_one := by
    intro i
    apply AlgEquiv.ext
    intro x
    change completionEquiv (RingEquiv.refl L) i.1 i.1 (mapEquiv_refl _) x = x
    rw [completionEquiv_refl]
    rfl
  map_mul := by
    intro σ τ i j l hij hjl
    apply AlgEquiv.ext
    intro x
    exact completionEquiv_mul σ τ
      (PlaceAbove.mapEquiv_coe_eq_of_smul_eq v τ i j hij)
      (PlaceAbove.mapEquiv_coe_eq_of_smul_eq v σ j l hjl) x
  map_algebraMap := by
    intro σ i j h x
    exact completionEquiv_algebraMap σ.toRingEquiv i.1 j.1
      (PlaceAbove.mapEquiv_coe_eq_of_smul_eq v σ i j h) x
omit [NumberField K] [NumberField L] in
theorem PlaceAbove.stabilizer_eq (i : PlaceAbove (L := L) v) :
    MulAction.stabilizer (L ≃ₐ[K] L) i = MulAction.stabilizer (L ≃ₐ[K] L) i.1 := by
  ext σ
  change (σ • i = i) ↔ (σ • i.1 = i.1)
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
omit [NumberField K] [NumberField L] in
theorem PlaceAbove.stabilizer_mk :
    MulAction.stabilizer (L ≃ₐ[K] L)
      (⟨w, show w.LiesOver v from inferInstance⟩ : PlaceAbove (L := L) v) =
      MulAction.stabilizer (L ≃ₐ[K] L) w :=
  PlaceAbove.stabilizer_eq v ⟨w, show w.LiesOver v from inferInstance⟩
def decompositionHom :
    MulAction.stabilizer (L ≃ₐ[K] L) w →* (w.Completion ≃ₐ[v.Completion] w.Completion) :=
  ((completionFamily (L := L) v).fiber
    (⟨w, show w.LiesOver v from inferInstance⟩ : PlaceAbove (L := L) v)).comp
    (MulEquiv.subgroupCongr (PlaceAbove.stabilizer_mk v w).symm).toMonoidHom
omit [NumberField K] [NumberField L] in
@[simp]
theorem decompositionHom_algebraMap (σ : MulAction.stabilizer (L ≃ₐ[K] L) w) (x : L) :
    decompositionHom v w σ (algebraMap L w.Completion x) =
      algebraMap L w.Completion ((σ : L ≃ₐ[K] L) x) := by
  exact (completionFamily (L := L) v).fiber_algebraMap
    (⟨w, show w.LiesOver v from inferInstance⟩ : PlaceAbove (L := L) v)
    ((MulEquiv.subgroupCongr (PlaceAbove.stabilizer_mk v w).symm) σ) x
omit [NumberField K] [NumberField L] in
theorem decompositionHom_injective : Function.Injective (decompositionHom v w) := by
  exact ((completionFamily (L := L) v).fiber_injective
    (⟨w, show w.LiesOver v from inferInstance⟩ : PlaceAbove (L := L) v)).comp
      (MulEquiv.subgroupCongr (PlaceAbove.stabilizer_mk v w).symm).injective
variable [IsGalois K L]
omit [NumberField K] [NumberField L] in
theorem exists_smul_eq (w' : NumberField.InfinitePlace L) [w'.LiesOver v] :
    ∃ σ : L ≃ₐ[K] L, σ • w = w' := by
  apply NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
  rw [NumberField.InfinitePlace.LiesOver.comap_eq w v,
    NumberField.InfinitePlace.LiesOver.comap_eq w' v]
omit [NumberField K] [NumberField L] in
theorem PlaceAbove.exists_smul_eq (i j : PlaceAbove (L := L) v) :
    ∃ σ : L ≃ₐ[K] L, σ • i = j := by
  obtain ⟨σ, hσ⟩ := SIC.InfinitePlace.exists_smul_eq v i.1 j.1
  exact ⟨σ, Subtype.ext hσ⟩
omit [NumberField K] [NumberField L] in
theorem finrank_eq_card_stabilizer :
    Module.finrank v.Completion w.Completion = Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w) := by
  classical
  rw [NumberField.InfinitePlace.card_stabilizer]
  rcases w.isUnramified_or_isRamified K with hw | hw
  · simp only [hw, ↓reduceIte, hw.finrank_eq_one v]
  · simp only [show ¬w.IsUnramified K from hw, ↓reduceIte, hw.finrank_eq_two v]
theorem finrank_dvd_finrank :
    Module.finrank v.Completion w.Completion ∣ Module.finrank K L := by
  have h := (completionFamily (L := L) v).finrank_dvd_finrank
    (PlaceAbove.exists_smul_eq v) (sum_finrank_placeAbove v)
    (⟨w, show w.LiesOver v from inferInstance⟩ : PlaceAbove (L := L) v)
  convert h using 1
omit [NumberField K] [NumberField L] in
theorem decompositionHom_bijective : Function.Bijective (decompositionHom v w) :=
  bijective_of_injective_of_card_eq_finrank (decompositionHom v w)
    (decompositionHom_injective v w) (finrank_eq_card_stabilizer v w).symm
instance isGalois_completion : IsGalois v.Completion w.Completion :=
  isGalois_of_injective_of_card_eq_finrank (decompositionHom v w)
    (decompositionHom_injective v w) (finrank_eq_card_stabilizer v w).symm
omit [NumberField K] [NumberField L] in
theorem mem_range_completionMap_iff (x : w.Completion) :
    x ∈ (SIC.LiesOverCompat.completionMap (v := v) (w := w)).range ↔
      ∀ σ : MulAction.stabilizer (L ≃ₐ[K] L) w, decompositionHom v w σ x = x :=
  mem_range_algebraMap_iff_of_surjective (decompositionHom v w)
    (decompositionHom_bijective v w).2 x
theorem prod_completionEquiv_eq_completionMap_norm (w' : NumberField.InfinitePlace L)
    [w'.LiesOver v] [Fintype {σ : L ≃ₐ[K] L // σ • w' = w}] (y : w'.Completion) :
    ∏ σ : {σ : L ≃ₐ[K] L // σ • w' = w},
        completionEquiv (σ : L ≃ₐ[K] L).toRingEquiv w' w σ.2 y =
      SIC.LiesOverCompat.completionMap (v := v) (w := w) (Algebra.norm v.Completion y) := by
  let i : PlaceAbove (L := L) v := ⟨w', show w'.LiesOver v from inferInstance⟩
  let j : PlaceAbove (L := L) v := ⟨w, show w.LiesOver v from inferInstance⟩
  let _ : Fintype {σ : L ≃ₐ[K] L // σ • i = j} := Fintype.ofFinite _
  let e : {σ : L ≃ₐ[K] L // σ • w' = w} ≃ {σ : L ≃ₐ[K] L // σ • i = j} :=
    Equiv.subtypeEquivRight (fun σ => by
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  have hreindex :
      (∏ σ : {σ : L ≃ₐ[K] L // σ • w' = w},
        completionEquiv (σ : L ≃ₐ[K] L).toRingEquiv w' w σ.2 y) =
      (∏ σ : {σ : L ≃ₐ[K] L // σ • i = j},
        (completionFamily (L := L) v).map σ i j σ.2 y) := by
    apply Fintype.prod_equiv e _ _
    intro σ
    rfl
  have hprod := (completionFamily (L := L) v).prod_map_eq_algebraMap_norm
    (PlaceAbove.exists_smul_eq v) (sum_finrank_placeAbove v) i j y
  exact hreindex.trans hprod
omit [NumberField K] [NumberField L] in
def PlaceAbove.decompositionEquiv (w : PlaceAbove (L := L) v) :
    MulAction.stabilizer (L ≃ₐ[K] L) w ≃*
      (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) := by
  have hcard : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w) =
      Module.finrank v.Completion w.1.Completion := by
    rw [PlaceAbove.stabilizer_eq v w]
    exact (finrank_eq_card_stabilizer v w.1).symm
  exact MulEquiv.ofBijective ((completionFamily (L := L) v).fiber w)
    (bijective_of_injective_of_card_eq_finrank _
      ((completionFamily (L := L) v).fiber_injective w) hcard)
end InfinitePlace
section DecompositionField
variable {K H : Type*} [Field K] [Field H] [Algebra K H]
theorem isReal_comp_algebraMap_fixedField_stabilizer [IsGalois K H] (φ : H →+* ℂ)
    (hK : ComplexEmbedding.IsReal (φ.comp (algebraMap K H))) :
    ComplexEmbedding.IsReal (φ.comp (algebraMap
      (IntermediateField.fixedField (MulAction.stabilizer (H ≃ₐ[K] H) (InfinitePlace.mk φ)))
        H)) := by
  by_cases hφ : ComplexEmbedding.IsReal φ
  · exact hφ.comp _
  · have hwComplex : (InfinitePlace.mk φ).IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp fun hwReal ↦
        hφ (InfinitePlace.isReal_mk_iff.mp hwReal)
    have hwBase : ((InfinitePlace.mk φ).comap (algebraMap K H)).IsReal := by
      rw [InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
      exact hK
    have hwRam : InfinitePlace.IsRamified K (InfinitePlace.mk φ) :=
      InfinitePlace.isRamified_iff.mpr ⟨hwComplex, hwBase⟩
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_isConj_of_isRamified hwRam
    have hσmem : σ ∈ MulAction.stabilizer (H ≃ₐ[K] H) (InfinitePlace.mk φ) :=
      (InfinitePlace.mem_stabilizer_mk_iff φ σ).mpr (.inr hσ)
    rw [ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq]
    have hfix : σ (algebraMap _ H x) = algebraMap _ H x :=
      IntermediateField.mem_fixedField_iff _ _ |>.mp x.property σ hσmem
    change star (φ (algebraMap _ H x)) = φ (algebraMap _ H x)
    rw [← hσ.eq, hfix]
theorem InfinitePlace.isUnramified_fixedField_stabilizer [IsGalois K H]
    (v : InfinitePlace K) (w : InfinitePlace H) [w.LiesOver v] :
    (InfinitePlace.below
      (K := IntermediateField.fixedField
        (MulAction.stabilizer (H ≃ₐ[K] H) w)) w).IsUnramified K := by
  let S := MulAction.stabilizer (H ≃ₐ[K] H) w
  let E := IntermediateField.fixedField S
  let u := InfinitePlace.below (K := E) w
  have hu : u.LiesOver v := InfinitePlace.liesOver_below_of_liesOver (L := E) v w
  rcases v.isReal_or_isComplex with hv | hv
  · have hwK : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap K H)) := by
      rw [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk,
        InfinitePlace.mk_embedding, InfinitePlace.LiesOver.comap_eq w v]
      exact hv
    have huReal : u.IsReal := by
      change (w.comap (algebraMap E H)).IsReal
      rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk,
        InfinitePlace.isReal_mk_iff]
      have hh := isReal_comp_algebraMap_fixedField_stabilizer w.embedding hwK
      rw [InfinitePlace.mk_embedding w] at hh
      exact hh
    exact InfinitePlace.isUnramified_iff.mpr (.inl huReal)
  · apply InfinitePlace.isUnramified_iff.mpr
    right
    rwa [InfinitePlace.LiesOver.comap_eq u v]
end DecompositionField
end SIC
end
end

section
noncomputable section
open Filter IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing SIC.LiesOverCompat RestrictedProduct nonZeroDivisors
  SIC.FinitePlace SIC.InfinitePlace
namespace SIC
namespace IdeleGroup
variable {L L' L'' : Type*} [Field L] [Field L'] [Field L''] [NumberField L] [NumberField L']
  [NumberField L'']
private def finiteCongrHom (σ : L ≃+* L') : FiniteLocalIdele L →* FiniteLocalIdele L' :=
  RestrictedProduct.mapAlongMonoidHom
    (fun w : HeightOneSpectrum (𝓞 L) ↦ (w.adicCompletion L)ˣ)
    (fun w' : HeightOneSpectrum (𝓞 L') ↦ (w'.adicCompletion L')ˣ)
    (FinitePlace.mapEquiv σ).symm (FinitePlace.mapEquiv σ).symm.injective.tendsto_cofinite
    (fun w' ↦ Units.map (FinitePlace.completionEquiv σ ((FinitePlace.mapEquiv σ).symm w') w'
      (Equiv.apply_symm_apply _ _)).toMonoidHom)
    (Filter.Eventually.of_forall fun w' _ hx ↦
      FinitePlace.units_map_completionEquiv_mem σ _ w' (Equiv.apply_symm_apply _ _) hx)
private theorem continuous_finiteCongrHom (σ : L ≃+* L') :
    Continuous (finiteCongrHom σ) := by
  unfold finiteCongrHom
  apply RestrictedProduct.mapAlong_continuous
  · exact (FinitePlace.mapEquiv σ).symm.injective.tendsto_cofinite
  · exact Filter.Eventually.of_forall fun w' _ hx ↦
      FinitePlace.units_map_completionEquiv_mem σ _ w' (Equiv.apply_symm_apply _ _) hx
  · intro w'
    exact Units.continuous_map
      (FinitePlace.continuous_completionEquiv σ _ w' (Equiv.apply_symm_apply _ _))
private def infiniteCongrHom (σ : L ≃+* L') : InfiniteLocalIdele L →* InfiniteLocalIdele L' :=
  MonoidHom.pi fun w' ↦
    (Units.map (InfinitePlace.completionEquiv σ ((InfinitePlace.mapEquiv σ).symm w') w'
      (Equiv.apply_symm_apply _ _)).toMonoidHom).comp
      (Pi.evalMonoidHom _ ((InfinitePlace.mapEquiv σ).symm w'))
private def congrHom (σ : L ≃+* L') :
    NumberField.IdeleGroup (𝓞 L) L →* NumberField.IdeleGroup (𝓞 L') L' :=
  mapComponents (infiniteCongrHom σ) (finiteCongrHom σ)
private theorem finiteComponent_congrHom (σ : L ≃+* L')
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (h : FinitePlace.mapEquiv σ w = w') (x : NumberField.IdeleGroup (𝓞 L) L) :
    finiteComponent L' w' (congrHom σ x) =
      Units.map (FinitePlace.completionEquiv σ w w' h :
        w.adicCompletion L →* w'.adicCompletion L')
        (finiteComponent L w x) := by
  subst w'
  change finiteComponent L' (FinitePlace.mapEquiv σ w)
    (mapComponents (infiniteCongrHom σ) (finiteCongrHom σ) x) = _
  rw [finiteComponent_mapComponents]
  change ((finiteCongrHom σ) (componentsContinuousEquiv L x).2)
    (FinitePlace.mapEquiv σ w) = _
  simp only [finiteCongrHom, RestrictedProduct.mapAlongMonoidHom_apply]
  have aux (u : HeightOneSpectrum (𝓞 L))
      (hu : FinitePlace.mapEquiv σ u = FinitePlace.mapEquiv σ w) (e : u = w) :
      (Units.map (FinitePlace.completionEquiv σ u _ hu).toMonoidHom)
        ((componentsContinuousEquiv L x).2 u) =
      Units.map (FinitePlace.completionEquiv σ w _ rfl :
        w.adicCompletion L →* (FinitePlace.mapEquiv σ w).adicCompletion L')
        (finiteComponent L w x) := by
    subst u
    rfl
  exact aux _ (Equiv.apply_symm_apply _ _) (Equiv.symm_apply_apply _ _)
private theorem infiniteComponent_congrHom (σ : L ≃+* L')
    (w : InfinitePlace L) (w' : InfinitePlace L')
    (h : InfinitePlace.mapEquiv σ w = w')
    (x : NumberField.IdeleGroup (𝓞 L) L) :
    infiniteComponent L' w' (congrHom σ x) =
      Units.map (InfinitePlace.completionEquiv σ w w' h :
        w.Completion →* w'.Completion)
        (infiniteComponent L w x) := by
  subst w'
  change infiniteComponent L' (InfinitePlace.mapEquiv σ w)
    (mapComponents (infiniteCongrHom σ) (finiteCongrHom σ) x) = _
  rw [infiniteComponent_mapComponents]
  change ((infiniteCongrHom σ) (componentsContinuousEquiv L x).1)
    (InfinitePlace.mapEquiv σ w) = _
  change Units.map (InfinitePlace.completionEquiv σ
    ((InfinitePlace.mapEquiv σ).symm (InfinitePlace.mapEquiv σ w))
    (InfinitePlace.mapEquiv σ w) (Equiv.apply_symm_apply _ _)).toMonoidHom
    ((componentsContinuousEquiv L x).1
      ((InfinitePlace.mapEquiv σ).symm (InfinitePlace.mapEquiv σ w))) = _
  have aux (u : InfinitePlace L)
      (hu : InfinitePlace.mapEquiv σ u = InfinitePlace.mapEquiv σ w) (e : u = w) :
      (Units.map (InfinitePlace.completionEquiv σ u _ hu).toMonoidHom)
        ((componentsContinuousEquiv L x).1 u) =
      Units.map (InfinitePlace.completionEquiv σ w _ rfl :
        w.Completion →* (InfinitePlace.mapEquiv σ w).Completion)
        (infiniteComponent L w x) := by
    subst u
    rfl
  exact aux _ (Equiv.apply_symm_apply _ _) (Equiv.symm_apply_apply _ _)
private theorem continuous_congrHom (σ : L ≃+* L') : Continuous (congrHom σ) := by
  have hinfinite : Continuous (infiniteCongrHom σ) := by
    apply continuous_pi
    intro w'
    exact (Units.continuous_map
      (InfinitePlace.isometry_completionEquiv σ _ w' (Equiv.apply_symm_apply _ _)).continuous).comp
      (continuous_apply _)
  exact continuous_mapComponents hinfinite (continuous_finiteCongrHom σ)
private theorem congrHom_left_inv (σ : L ≃+* L') (x : NumberField.IdeleGroup (𝓞 L) L) :
    congrHom σ.symm (congrHom σ x) = x := by
  apply ext L
  · intro w
    have hw : InfinitePlace.mapEquiv σ.symm (InfinitePlace.mapEquiv σ w) = w := by
      rw [← InfinitePlace.mapEquiv_symm]
      exact Equiv.symm_apply_apply _ _
    rw [infiniteComponent_congrHom σ.symm (InfinitePlace.mapEquiv σ w) w hw,
      infiniteComponent_congrHom σ w (InfinitePlace.mapEquiv σ w) rfl]
    rw [← InfinitePlace.completionEquiv_symm σ w (InfinitePlace.mapEquiv σ w) rfl]
    apply Units.ext
    exact (InfinitePlace.completionEquiv σ w (InfinitePlace.mapEquiv σ w) rfl).symm_apply_apply _
  · intro w
    have hw : FinitePlace.mapEquiv σ.symm (FinitePlace.mapEquiv σ w) = w := by
      rw [← FinitePlace.mapEquiv_symm]
      exact Equiv.symm_apply_apply _ _
    rw [finiteComponent_congrHom σ.symm (FinitePlace.mapEquiv σ w) w hw,
      finiteComponent_congrHom σ w (FinitePlace.mapEquiv σ w) rfl]
    rw [← FinitePlace.completionEquiv_symm σ w (FinitePlace.mapEquiv σ w) rfl]
    apply Units.ext
    exact (FinitePlace.completionEquiv σ w (FinitePlace.mapEquiv σ w) rfl).symm_apply_apply _
def congr (σ : L ≃+* L') :
    NumberField.IdeleGroup (𝓞 L) L ≃ₜ* NumberField.IdeleGroup (𝓞 L') L' where
  toFun := congrHom σ
  invFun := congrHom σ.symm
  left_inv x := congrHom_left_inv σ x
  right_inv x := congrHom_left_inv σ.symm x
  map_mul' := map_mul (congrHom σ)
  continuous_toFun := by
    exact continuous_congrHom σ
  continuous_invFun := by
    exact continuous_congrHom σ.symm
theorem finiteComponent_congr (σ : L ≃+* L') (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) (h : FinitePlace.mapEquiv σ w = w')
    (x : NumberField.IdeleGroup (𝓞 L) L) :
    finiteComponent L' w' (congr σ x) =
      Units.map (FinitePlace.completionEquiv σ w w' h :
        w.adicCompletion L →* w'.adicCompletion L') (finiteComponent L w x) := by
  subst w'
  exact finiteComponent_congrHom σ w _ rfl x
theorem infiniteComponent_congr (σ : L ≃+* L') (w : InfinitePlace L) (w' : InfinitePlace L')
    (h : InfinitePlace.mapEquiv σ w = w') (x : NumberField.IdeleGroup (𝓞 L) L) :
    infiniteComponent L' w' (congr σ x) =
      Units.map (InfinitePlace.completionEquiv σ w w' h : w.Completion →* w'.Completion)
        (infiniteComponent L w x) := by
  subst w'
  exact infiniteComponent_congrHom σ w _ rfl x
@[simp]
theorem congr_unitEmbedding (σ : L ≃+* L') (x : Lˣ) :
    congr σ (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x) =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L') L' (Units.map (σ : L →* L') x) := by
  apply ext L'
  · intro w'
    let w := (InfinitePlace.mapEquiv σ).symm w'
    have hw : InfinitePlace.mapEquiv σ w = w' := Equiv.apply_symm_apply _ _
    rw [← hw, infiniteComponent_congr σ w (InfinitePlace.mapEquiv σ w) rfl,
      infiniteComponent_unitEmbedding, infiniteComponent_unitEmbedding]
    apply Units.ext
    exact InfinitePlace.completionEquiv_algebraMap σ w _ rfl x
  · intro w'
    let w := (FinitePlace.mapEquiv σ).symm w'
    have hw : FinitePlace.mapEquiv σ w = w' := Equiv.apply_symm_apply _ _
    rw [← hw, finiteComponent_congr σ w (FinitePlace.mapEquiv σ w) rfl,
      finiteComponent_unitEmbedding, finiteComponent_unitEmbedding]
    apply Units.ext
    exact FinitePlace.completionEquiv_algebraMap σ w _ rfl x
theorem map_principalSubgroup_congr (σ : L ≃+* L') :
    (NumberField.IdeleGroup.principalSubgroup (𝓞 L) L).map (congr σ).toMulEquiv.toMonoidHom =
      NumberField.IdeleGroup.principalSubgroup (𝓞 L') L' := by
  ext y
  constructor
  · rintro ⟨z, ⟨u, rfl⟩, rfl⟩
    exact ⟨Units.map (σ : L →* L') u, (congr_unitEmbedding σ u).symm⟩
  · rintro ⟨u, rfl⟩
    let v := Units.map (σ.symm : L' →* L) u
    refine ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 L) L v, ⟨v, rfl⟩, ?_⟩
    change congr σ (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L v) = _
    rw [congr_unitEmbedding]
    congr 1
    apply Units.ext
    exact σ.apply_symm_apply _
@[simp]
theorem congr_trans (σ : L ≃+* L') (τ : L' ≃+* L'') :
    (congr σ).trans (congr τ) = congr (σ.trans τ) := by
  apply ContinuousMulEquiv.ext
  intro x
  apply ext L''
  · intro w''
    let w' := (InfinitePlace.mapEquiv τ).symm w''
    let w := (InfinitePlace.mapEquiv σ).symm w'
    have hσ : InfinitePlace.mapEquiv σ w = w' := Equiv.apply_symm_apply _ _
    have hτ : InfinitePlace.mapEquiv τ w' = w'' := Equiv.apply_symm_apply _ _
    have hστ : InfinitePlace.mapEquiv (σ.trans τ) w = w'' := by
      rw [InfinitePlace.mapEquiv_trans, hσ, hτ]
    change infiniteComponent L'' w'' (congr τ (congr σ x)) =
      infiniteComponent L'' w'' (congr (σ.trans τ) x)
    rw [infiniteComponent_congr τ w' w'' hτ,
      infiniteComponent_congr σ w w' hσ,
      infiniteComponent_congr (σ.trans τ) w w'' hστ]
    apply Units.ext
    exact congrArg (fun e => e (infiniteComponent L w x).val)
      (InfinitePlace.completionEquiv_trans σ w w' hσ τ w'' hτ)
  · intro w''
    let w' := (FinitePlace.mapEquiv τ).symm w''
    let w := (FinitePlace.mapEquiv σ).symm w'
    have hσ : FinitePlace.mapEquiv σ w = w' := Equiv.apply_symm_apply _ _
    have hτ : FinitePlace.mapEquiv τ w' = w'' := Equiv.apply_symm_apply _ _
    have hστ : FinitePlace.mapEquiv (σ.trans τ) w = w'' := by
      rw [FinitePlace.mapEquiv_trans, hσ, hτ]
    change finiteComponent L'' w'' (congr τ (congr σ x)) =
      finiteComponent L'' w'' (congr (σ.trans τ) x)
    rw [finiteComponent_congr τ w' w'' hτ,
      finiteComponent_congr σ w w' hσ,
      finiteComponent_congr (σ.trans τ) w w'' hστ]
    apply Units.ext
    exact congrArg (fun e => e (finiteComponent L w x).val)
      (FinitePlace.completionEquiv_trans σ w w' hσ τ w'' hτ)
@[simp]
theorem congr_refl : congr (RingEquiv.refl L) = ContinuousMulEquiv.refl _ := by
  apply ContinuousMulEquiv.ext
  intro x
  apply ext L
  · intro w
    change infiniteComponent L w (congr (RingEquiv.refl L) x) = infiniteComponent L w x
    rw [infiniteComponent_congr (RingEquiv.refl L) w w (InfinitePlace.mapEquiv_refl w)]
    rw [InfinitePlace.completionEquiv_refl]
    rfl
  · intro w
    change finiteComponent L w (congr (RingEquiv.refl L) x) = finiteComponent L w x
    rw [finiteComponent_congr (RingEquiv.refl L) w w (FinitePlace.mapEquiv_refl w)]
    rw [FinitePlace.completionEquiv_refl]
    rfl
section Algebra
variable {K : Type*} [Field K] [Algebra K L] [Algebra K L']
instance instMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) (NumberField.IdeleGroup (𝓞 L) L) where
  smul σ x := congr σ.toRingEquiv x
  one_smul x := by
    change congr (RingEquiv.refl L) x = x
    rw [congr_refl]
    rfl
  mul_smul σ τ x := by
    have h : (σ * τ).toRingEquiv = τ.toRingEquiv.trans σ.toRingEquiv := by
      ext a
      exact AlgEquiv.mul_apply σ τ a
    change congr (σ * τ).toRingEquiv x = congr σ.toRingEquiv (congr τ.toRingEquiv x)
    rw [h, ← congr_trans]
    rfl
  smul_mul σ x y := map_mul (congr σ.toRingEquiv) x y
  smul_one σ := map_one (congr σ.toRingEquiv)
theorem smul_def (σ : L ≃ₐ[K] L) (x : NumberField.IdeleGroup (𝓞 L) L) :
    σ • x = congr σ.toRingEquiv x :=
  rfl
theorem smul_unitEmbedding (σ : L ≃ₐ[K] L) (x : Lˣ) :
    σ • NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (σ • x) := by
  rw [smul_def, congr_unitEmbedding, AlgEquiv.smul_units_def]
  rfl
variable [NumberField K]
private theorem infiniteComponent_norm_congr (σ : L ≃ₐ[K] L')
    (x : NumberField.IdeleGroup (𝓞 L) L) (v : InfinitePlace K) :
    infiniteComponent K v (norm (K := K) (L := L') (congr σ.toRingEquiv x)) =
      infiniteComponent K v (norm (K := K) (L := L) x) := by
  rw [infiniteComponent_norm_apply, infiniteComponent_norm_apply]
  let e := InfinitePlace.PlaceAbove.mapEquiv σ v
  calc
    (∏ w' : InfinitePlace.PlaceAbove (L := L') v,
        InfinitePlace.localNorm v w'.1
          (infiniteComponent L' w'.1 (congr σ.toRingEquiv x))) =
      ∏ w : InfinitePlace.PlaceAbove (L := L) v,
        InfinitePlace.localNorm v (e w).1
          (infiniteComponent L' (e w).1 (congr σ.toRingEquiv x)) := by
            exact (Equiv.prod_comp e _).symm
    _ = ∏ w : InfinitePlace.PlaceAbove (L := L) v,
        InfinitePlace.localNorm v w.1 (infiniteComponent L w.1 x) := by
          apply Finset.prod_congr rfl
          intro w _
          let : w.1.LiesOver v := w.2
          let : (InfinitePlace.mapEquiv σ.toRingEquiv w.1).LiesOver v :=
            InfinitePlace.liesOver_mapEquiv σ v w.1
          change InfinitePlace.localNorm v (InfinitePlace.mapEquiv σ.toRingEquiv w.1)
            (infiniteComponent L' (InfinitePlace.mapEquiv σ.toRingEquiv w.1)
              (congr σ.toRingEquiv x)) = _
          rw [infiniteComponent_congr σ.toRingEquiv w.1 _ rfl]
          exact InfinitePlace.localNorm_completionEquiv σ v w.1 _ rfl _
private theorem finiteComponent_norm_congr (σ : L ≃ₐ[K] L')
    (x : NumberField.IdeleGroup (𝓞 L) L) (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent K v (norm (K := K) (L := L') (congr σ.toRingEquiv x)) =
      finiteComponent K v (norm (K := K) (L := L) x) := by
  rw [finiteComponent_norm_apply, finiteComponent_norm_apply]
  let e := FinitePlace.PrimeAbove.mapEquiv σ v
  calc
    (∏ w' : FinitePlace.PrimeAbove (L := L') v,
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w')
          (finiteComponent L' (FinitePlace.PrimeAbove.place v w')
            (congr σ.toRingEquiv x))) =
      ∏ w : FinitePlace.PrimeAbove (L := L) v,
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v (e w))
          (finiteComponent L' (FinitePlace.PrimeAbove.place v (e w))
            (congr σ.toRingEquiv x)) := by
            exact (Equiv.prod_comp e _).symm
    _ = ∏ w : FinitePlace.PrimeAbove (L := L) v,
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)
          (finiteComponent L (FinitePlace.PrimeAbove.place v w) x) := by
          apply Finset.prod_congr rfl
          intro w _
          let : (FinitePlace.PrimeAbove.place v w).asIdeal.LiesOver v.asIdeal :=
            FinitePlace.PrimeAbove.place_liesOver v w
          let : (FinitePlace.mapEquiv σ.toRingEquiv
              (FinitePlace.PrimeAbove.place v w)).asIdeal.LiesOver v.asIdeal :=
            FinitePlace.liesOver_mapEquiv σ v (FinitePlace.PrimeAbove.place v w)
          change FinitePlace.localNorm v
            (FinitePlace.mapEquiv σ.toRingEquiv (FinitePlace.PrimeAbove.place v w))
            (finiteComponent L'
              (FinitePlace.mapEquiv σ.toRingEquiv (FinitePlace.PrimeAbove.place v w))
              (congr σ.toRingEquiv x)) = _
          rw [finiteComponent_congr σ.toRingEquiv (FinitePlace.PrimeAbove.place v w) _ rfl]
          exact FinitePlace.localNorm_completionEquiv σ v _ _ rfl _
@[simp]
theorem norm_congr (σ : L ≃ₐ[K] L') (x : NumberField.IdeleGroup (𝓞 L) L) :
    norm (K := K) (L := L') (congr σ.toRingEquiv x) = norm (K := K) (L := L) x := by
  apply ext K
  · exact infiniteComponent_norm_congr σ x
  · exact finiteComponent_norm_congr σ x
@[simp]
theorem congr_inclusion (σ : L ≃ₐ[K] L') (x : NumberField.IdeleGroup (𝓞 K) K) :
    congr σ.toRingEquiv (inclusion (L := L) x) = inclusion (L := L') x := by
  apply ext L'
  · intro w'
    let v := InfinitePlace.below (K := K) w'
    let w := InfinitePlace.mapEquiv σ.symm.toRingEquiv w'
    have : w'.LiesOver v := InfinitePlace.liesOver_below w'
    have : w.LiesOver v := InfinitePlace.liesOver_mapEquiv σ.symm v w'
    have hw : InfinitePlace.mapEquiv σ.toRingEquiv w = w' := by
      change InfinitePlace.mapEquiv σ.toRingEquiv
        (InfinitePlace.mapEquiv σ.symm.toRingEquiv w') = w'
      rw [AlgEquiv.symm_toRingEquiv, ← InfinitePlace.mapEquiv_symm]
      exact Equiv.apply_symm_apply _ _
    rw [infiniteComponent_congr σ.toRingEquiv w w' hw,
      infiniteComponent_inclusion v w, infiniteComponent_inclusion v w']
    apply Units.ext
    exact InfinitePlace.completionEquiv_completionMap σ v w w' hw
      (infiniteComponent K v x).val
  · intro w'
    let v := FinitePlace.below (K := K) w'
    let w := FinitePlace.mapEquiv σ.symm.toRingEquiv w'
    have : w'.asIdeal.LiesOver v.asIdeal := FinitePlace.liesOver_below w'
    have : w.asIdeal.LiesOver v.asIdeal := FinitePlace.liesOver_mapEquiv σ.symm v w'
    have hw : FinitePlace.mapEquiv σ.toRingEquiv w = w' := by
      change FinitePlace.mapEquiv σ.toRingEquiv
        (FinitePlace.mapEquiv σ.symm.toRingEquiv w') = w'
      rw [AlgEquiv.symm_toRingEquiv, ← FinitePlace.mapEquiv_symm]
      exact Equiv.apply_symm_apply _ _
    rw [finiteComponent_congr σ.toRingEquiv w w' hw,
      finiteComponent_inclusion v w, finiteComponent_inclusion v w']
    apply Units.ext
    exact FinitePlace.completionEquiv_completionMap σ v w w' hw
      (finiteComponent K v x).val
private theorem finiteComponent_inclusion_norm [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    finiteComponent L w (inclusion (K := K) (L := L) (norm (K := K) (L := L) x)) =
      ∏ σ : L ≃ₐ[K] L, finiteComponent L w (σ • x) := by
  classical
  rw [finiteComponent_inclusion v w, finiteComponent_norm_apply, map_prod]
  calc
    (∏ w' : FinitePlace.PrimeAbove (L := L) v,
      Units.map (FinitePlace.completionMap v w :
        v.adicCompletion K →* w.adicCompletion L)
        (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w')
          (finiteComponent L (FinitePlace.PrimeAbove.place v w') x))) =
        ∏ w' : FinitePlace.PrimeAbove (L := L) v,
          ∏ σ : {σ : L ≃ₐ[K] L // σ • FinitePlace.PrimeAbove.place v w' = w},
            finiteComponent L w (σ.1 • x) := by
      apply Finset.prod_congr rfl
      intro w' _
      calc
        _ = ∏ σ : {σ : L ≃ₐ[K] L //
              σ • FinitePlace.PrimeAbove.place v w' = w},
            Units.map (FinitePlace.completionEquiv σ.1.toRingEquiv
              (FinitePlace.PrimeAbove.place v w') w σ.2 :
                (FinitePlace.PrimeAbove.place v w').adicCompletion L →*
                  w.adicCompletion L)
              (finiteComponent L (FinitePlace.PrimeAbove.place v w') x) := by
          apply Units.ext
          simp only [Units.coe_prod, Units.coe_map, FinitePlace.localNorm_val]
          convert
            (FinitePlace.prod_completionEquiv_eq_completionMap_norm v w
              (FinitePlace.PrimeAbove.place v w')
              (finiteComponent L (FinitePlace.PrimeAbove.place v w') x).val).symm using 1 <;> rfl
        _ = _ := by
          apply Finset.prod_congr rfl
          intro σ _
          rw [smul_def, finiteComponent_congr σ.1.toRingEquiv
            (FinitePlace.PrimeAbove.place v w') w σ.2]
    _ = ∏ σ : L ≃ₐ[K] L, finiteComponent L w (σ • x) := by
      symm
      apply prod_eq_prod_prod_smul_eq (FinitePlace.PrimeAbove.place (L := L) v)
        (FinitePlace.PrimeAbove.place_injective v)
      intro σ
      refine ⟨⟨(σ⁻¹ • w).asIdeal, (σ⁻¹ • w).isPrime, inferInstance⟩, ?_⟩
      exact smul_inv_smul σ w
private theorem infiniteComponent_inclusion_norm [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L) (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] :
    infiniteComponent L w (inclusion (K := K) (L := L) (norm (K := K) (L := L) x)) =
      ∏ σ : L ≃ₐ[K] L, infiniteComponent L w (σ • x) := by
  classical
  rw [infiniteComponent_inclusion v w, infiniteComponent_norm_apply, map_prod]
  calc
    (∏ w' : InfinitePlace.PlaceAbove (L := L) v,
      Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w) :
        v.Completion →* w.Completion)
        (InfinitePlace.localNorm v w'.1 (infiniteComponent L w'.1 x))) =
        ∏ w' : InfinitePlace.PlaceAbove (L := L) v,
          ∏ σ : {σ : L ≃ₐ[K] L // σ • w'.1 = w},
            infiniteComponent L w (σ.1 • x) := by
      apply Finset.prod_congr rfl
      intro w' _
      calc
        _ = ∏ σ : {σ : L ≃ₐ[K] L // σ • w'.1 = w},
            Units.map (InfinitePlace.completionEquiv σ.1.toRingEquiv w'.1 w σ.2 :
              w'.1.Completion →* w.Completion) (infiniteComponent L w'.1 x) := by
          apply Units.ext
          simp only [Units.coe_prod, Units.coe_map, InfinitePlace.localNorm_val]
          convert
            (InfinitePlace.prod_completionEquiv_eq_completionMap_norm v w w'.1
              (infiniteComponent L w'.1 x).val).symm using 1 <;> rfl
        _ = _ := by
          apply Finset.prod_congr rfl
          intro σ _
          rw [smul_def, infiniteComponent_congr σ.1.toRingEquiv w'.1 w σ.2]
    _ = ∏ σ : L ≃ₐ[K] L, infiniteComponent L w (σ • x) := by
      symm
      apply prod_eq_prod_prod_smul_eq (fun w' : InfinitePlace.PlaceAbove (L := L) v ↦ w'.1)
        Subtype.coe_injective
      intro σ
      refine ⟨⟨σ⁻¹ • w,
        show (σ⁻¹ • w) ∈ v.placesOver L from
          (inferInstance : (σ⁻¹ • w).LiesOver v)⟩, ?_⟩
      exact smul_inv_smul σ w
theorem inclusion_norm [IsGalois K L] (x : NumberField.IdeleGroup (𝓞 L) L) :
    inclusion (K := K) (L := L) (norm (K := K) (L := L) x) = ∏ σ : L ≃ₐ[K] L, σ • x := by
  apply ext L
  · intro w
    let v := InfinitePlace.below (K := K) w
    let : w.LiesOver v := InfinitePlace.liesOver_below w
    rw [infiniteComponent_inclusion_norm x v w, map_prod]
  · intro w
    let v := FinitePlace.below (K := K) w
    let : w.asIdeal.LiesOver v.asIdeal := FinitePlace.liesOver_below w
    rw [finiteComponent_inclusion_norm x v w, map_prod]
end Algebra
end IdeleGroup
namespace IdeleClassGroup
variable {L L' L'' : Type*} [Field L] [Field L'] [Field L''] [NumberField L] [NumberField L']
  [NumberField L'']
def congr (σ : L ≃+* L') :
    NumberField.IdeleClassGroup (𝓞 L) L ≃* NumberField.IdeleClassGroup (𝓞 L') L' :=
  QuotientGroup.congr _ _ (IdeleGroup.congr σ).toMulEquiv (IdeleGroup.map_principalSubgroup_congr σ)
@[simp]
theorem congr_mk (σ : L ≃+* L') (x : NumberField.IdeleGroup (𝓞 L) L) :
    congr σ (x : NumberField.IdeleClassGroup (𝓞 L) L) =
      (IdeleGroup.congr σ x : NumberField.IdeleClassGroup (𝓞 L') L') :=
  rfl
@[simp]
theorem congr_trans (σ : L ≃+* L') (τ : L' ≃+* L'') :
    (congr σ).trans (congr τ) = congr (σ.trans τ) := by
  apply MulEquiv.ext
  intro x
  refine QuotientGroup.induction_on x ?_
  intro y
  simp only [MulEquiv.trans_apply, congr_mk]
  rw [← IdeleGroup.congr_trans]
  rfl
section Algebra
variable {K : Type*} [Field K] [Algebra K L] [Algebra K L']
instance instMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) (NumberField.IdeleClassGroup (𝓞 L) L) where
  smul σ x := congr σ.toRingEquiv x
  one_smul x := by
    refine QuotientGroup.induction_on x ?_
    intro y
    change congr (RingEquiv.refl L) (y : NumberField.IdeleClassGroup (𝓞 L) L) = _
    rw [congr_mk, IdeleGroup.congr_refl]
    rfl
  mul_smul σ τ x := by
    have h : (σ * τ).toRingEquiv = τ.toRingEquiv.trans σ.toRingEquiv := by
      ext a
      exact AlgEquiv.mul_apply σ τ a
    change congr (σ * τ).toRingEquiv x = congr σ.toRingEquiv (congr τ.toRingEquiv x)
    rw [h, ← congr_trans]
    rfl
  smul_mul σ x y := map_mul (congr σ.toRingEquiv) x y
  smul_one σ := map_one (congr σ.toRingEquiv)
theorem smul_def (σ : L ≃ₐ[K] L) (x : NumberField.IdeleClassGroup (𝓞 L) L) :
    σ • x = congr σ.toRingEquiv x :=
  rfl
@[simp]
theorem smul_mk (σ : L ≃ₐ[K] L) (x : NumberField.IdeleGroup (𝓞 L) L) :
    σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) =
      ((σ • x : NumberField.IdeleGroup (𝓞 L) L) : NumberField.IdeleClassGroup (𝓞 L) L) :=
  rfl
def mkHom : NumberField.IdeleGroup (𝓞 L) L →*[L ≃ₐ[K] L] NumberField.IdeleClassGroup (𝓞 L) L where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_smul' σ x := by
    exact (smul_mk σ x).symm
variable [NumberField K]
@[simp]
theorem norm_congr (σ : L ≃ₐ[K] L') (x : NumberField.IdeleClassGroup (𝓞 L) L) :
    norm (K := K) (L := L') (congr σ.toRingEquiv x) = norm (K := K) (L := L) x := by
  refine QuotientGroup.induction_on x ?_
  intro y
  simp only [congr_mk, norm_mk, IdeleGroup.norm_congr]
@[simp]
theorem norm_smul (σ : L ≃ₐ[K] L)
    (x : NumberField.IdeleClassGroup (𝓞 L) L) :
    norm (K := K) (L := L) (σ • x) = norm (K := K) (L := L) x := by
  exact norm_congr σ x
theorem smul_mem_comap_norm
    (U : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K))
    (σ : L ≃ₐ[K] L) {x : NumberField.IdeleClassGroup (𝓞 L) L}
    (hx : x ∈ U.comap (norm (K := K) (L := L))) :
    σ • x ∈ U.comap (norm (K := K) (L := L)) := by
  simpa only [Subgroup.mem_comap, norm_smul] using hx
theorem range_norm_congr (σ : L ≃ₐ[K] L') :
    (norm (K := K) (L := L)).range = (norm (K := K) (L := L')).range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨congr σ.toRingEquiv y, norm_congr σ y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨congr σ.symm.toRingEquiv y, norm_congr σ.symm y⟩
@[simp]
theorem congr_inclusion (σ : L ≃ₐ[K] L') (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    congr σ.toRingEquiv (inclusion (L := L) x) = inclusion (L := L') x := by
  refine QuotientGroup.induction_on x ?_
  intro y
  simp only [inclusion_mk, congr_mk, IdeleGroup.congr_inclusion]
theorem inclusion_norm [IsGalois K L] (x : NumberField.IdeleClassGroup (𝓞 L) L) :
    inclusion (K := K) (L := L) (norm (K := K) (L := L) x) = ∏ σ : L ≃ₐ[K] L, σ • x := by
  refine QuotientGroup.induction_on x ?_
  intro y
  simp only [norm_mk, inclusion_mk, smul_mk]
  rw [← QuotientGroup.mk_prod, IdeleGroup.inclusion_norm]
end Algebra
end IdeleClassGroup
variable {K K' : Type*} [Field K] [Field K'] [NumberField K] [NumberField K']
theorem IdeleGroup.toFractionalIdeal_congr (σ : K ≃+* K') (y : NumberField.IdeleGroup (𝓞 K) K) :
    IdeleGroup.toFractionalIdeal (IdeleGroup.congr σ y) =
      FractionalIdeal.congr σ (IdeleGroup.toFractionalIdeal y) := by
  have hcount (w : HeightOneSpectrum (𝓞 K')) :
      FractionalIdeal.count K' w
          (IdeleGroup.toFractionalIdeal (IdeleGroup.congr σ y) :
            FractionalIdeal (𝓞 K')⁰ K') =
        FractionalIdeal.count K' w
          (FractionalIdeal.congr σ (IdeleGroup.toFractionalIdeal y) :
            FractionalIdeal (𝓞 K')⁰ K') := by
    obtain ⟨v, rfl⟩ := (FinitePlace.mapEquiv σ).surjective w
    rw [IdeleGroup.count_toFractionalIdeal, FractionalIdeal.count_congr,
      IdeleGroup.count_toFractionalIdeal,
      IdeleGroup.finiteComponent_congr σ v (FinitePlace.mapEquiv σ v) rfl y]
    change -WithZero.log (Valued.v
      (FinitePlace.completionEquiv σ v (FinitePlace.mapEquiv σ v) rfl
        ((IdeleGroup.finiteComponent K v y : (v.adicCompletion K)ˣ) :
          v.adicCompletion K))) = _
    rw [FinitePlace.valued_completionEquiv]
  apply Units.ext
  exact FractionalIdeal.ext_count
    (IdeleGroup.toFractionalIdeal (IdeleGroup.congr σ y)).ne_zero
    (FractionalIdeal.congr σ (IdeleGroup.toFractionalIdeal y)).ne_zero hcount
end SIC
end
end

section
noncomputable section
namespace SIC
namespace Representation
section Multiplicative
variable {G M N : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M] [CommGroup N]
  [MulDistribMulAction G N]
variable (G M) in
def mulNorm [Fintype G] : M →* M where
  toFun x := ∏ g : G, g • x
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib, smul_mul']
theorem mulNorm_apply [Fintype G] (x : M) : mulNorm G M x = ∏ g : G, g • x :=
  rfl
@[simp]
theorem norm_ofMulDistribMulAction [Fintype G] (x : Additive M) :
    (Representation.ofMulDistribMulAction G M).norm x =
      Additive.ofMul (mulNorm G M x.toMul) := by
  simp [mulNorm, Representation.norm]
theorem mem_invariants_ofMulDistribMulAction (x : Additive M) :
    x ∈ (Representation.ofMulDistribMulAction G M).invariants ↔
      x.toMul ∈ FixedPoints.subgroup G M := by
  simp only [Representation.mem_invariants, FixedPoints.mem_subgroup,
    Representation.ofMulDistribMulAction_apply_apply]
  constructor
  · intro h g
    exact congrArg Additive.toMul (h g)
  · intro h g
    exact congrArg Additive.ofMul (h g)
theorem smul_mulNorm [Fintype G] (g : G) (x : M) : g • mulNorm G M x = mulNorm G M x := by
  simpa only [mulNorm_apply] using Finset.smul_prod_perm x g
theorem mulNorm_smul [Fintype G] (g : G) (x : M) : mulNorm G M (g • x) = mulNorm G M x := by
  simp only [mulNorm_apply, smul_smul]
  exact Finset.prod_bijective (· * g) (Group.mulRight_bijective g) (by simp)
    (fun _ _ => rfl)
theorem mulNorm_prod_smul_div [Fintype G] (y : G → M) :
    mulNorm G M (∏ g, g • y g / y g) = 1 := by
  rw [map_prod]
  simp [map_div, mulNorm_smul]
variable (G M) in
def augmentationSubgroup : Subgroup M :=
  Subgroup.closure {y | ∃ (g : G) (x : M), g • x / x = y}
theorem mem_coinvariantsKer_ofMulDistribMulAction (x : Additive M) :
    x ∈ Representation.Coinvariants.ker
        (Representation.ofMulDistribMulAction G M) ↔
      x.toMul ∈ augmentationSubgroup G M := by
  change x ∈ Submodule.span ℤ
      (Set.range fun gv : G × Additive M =>
        (Representation.ofMulDistribMulAction G M) gv.1 gv.2 - gv.2) ↔
      x ∈ (augmentationSubgroup G M).toAddSubgroup
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
  rw [augmentationSubgroup, Subgroup.toAddSubgroup_closure]
  have hsets :
      (Set.range fun gv : G × Additive M =>
        (Representation.ofMulDistribMulAction G M) gv.1 gv.2 - gv.2) =
      (Additive.toMul ⁻¹' {y : M | ∃ (g : G) (z : M), g • z / z = y}) := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨g, z⟩, rfl⟩
      exact ⟨g, z.toMul, rfl⟩
    · rintro ⟨g, z, rfl⟩
      exact ⟨(g, Additive.ofMul z), rfl⟩
  rw [hsets]
theorem mem_augmentationSubgroup_iff [Fintype G] (x : M) :
    x ∈ augmentationSubgroup G M ↔ ∃ y : G → M, x = ∏ g, g • y g / y g := by
  change (Additive.ofMul x).toMul ∈ augmentationSubgroup G M ↔ _
  rw [← mem_coinvariantsKer_ofMulDistribMulAction (G := G) (M := M)
    (Additive.ofMul x), mem_coinvariantsKer_iff_exists_sum]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun g => (y g).toMul, (congrArg Additive.toMul hy).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun g => Additive.ofMul (y g), congrArg Additive.ofMul hy.symm⟩
def ofMulDistribMulActionHom (f : M →*[G] N) :
    (Representation.ofMulDistribMulAction G M).IntertwiningMap
      (Representation.ofMulDistribMulAction G N) where
  toFun x := Additive.ofMul (f x.toMul)
  map_add' x y := by
    simp [map_mul]
  map_smul' n x := by
    simp [map_zpow]
  isIntertwining' g := by
    ext x
    exact congrArg Additive.ofMul (map_smul f g x.toMul)
end Multiplicative
section Stable
variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
def subgroupSubrep (H : Subgroup M) (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H) :
    Subrepresentation (Representation.ofMulDistribMulAction G M) where
  toSubmodule := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup H)
  apply_mem_toSubmodule g x hx := hH g x.toMul hx
@[simp]
theorem mem_subgroupSubrep {H : Subgroup M} {hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H}
    (x : Additive M) : x ∈ subgroupSubrep H hH ↔ x.toMul ∈ H := Iff.rfl
theorem subgroupSubrep_mono {H H' : Subgroup M} {hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H}
    {hH' : ∀ g : G, ∀ x ∈ H', g • x ∈ H'} (h : H ≤ H') :
    subgroupSubrep H hH ≤ subgroupSubrep H' hH' := by
  intro x hx
  exact (mem_subgroupSubrep x).2 (h ((mem_subgroupSubrep x).1 hx))
variable [Fintype G]
private theorem subgroupSubrep_norm (H : Subgroup M)
    (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H)
    (y : (subgroupSubrep H hH).toSubmodule) :
    (((subgroupSubrep H hH).toRepresentation.norm y : Additive M).toMul) =
      mulNorm G M (y.val.toMul) := by
  let W := subgroupSubrep H hH
  have hn := IntertwiningMap.map_norm (Subrepresentation.subtype W) y
  simp only [Subrepresentation.subtype_apply, norm_ofMulDistribMulAction] at hn
  exact congrArg Additive.toMul hn
private theorem subgroupSubrep_sum_toMul (H : Subgroup M)
    (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H)
    (y : G → (subgroupSubrep H hH).toSubmodule) :
    ((∑ g : G, ((subgroupSubrep H hH).toRepresentation g (y g) - y g) :
      (subgroupSubrep H hH).toSubmodule) : Additive M).toMul =
      ∏ g : G, (g • (y g).val.toMul) / (y g).val.toMul := by
  simp only [Submodule.coe_sum, Submodule.coe_sub]
  rfl
private theorem subgroupSubrep_mem_coinvariantsKer_iff (H : Subgroup M)
    (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H)
    (x : (subgroupSubrep H hH).toSubmodule) :
    x ∈ Representation.Coinvariants.ker
        (subgroupSubrep H hH).toRepresentation ↔
      ∃ y : G → M, (∀ g, y g ∈ H) ∧
        x.val.toMul = ∏ g : G, g • y g / y g := by
  let W := subgroupSubrep H hH
  rw [mem_coinvariantsKer_iff_exists_sum W.toRepresentation x]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun g => (y g).val.toMul, ?_, ?_⟩
    · intro g
      exact (mem_subgroupSubrep (y g).val).1 (y g).property
    · have hy' := congrArg (fun z : W.toSubmodule => z.val.toMul) hy
      rw [subgroupSubrep_sum_toMul H hH] at hy'
      exact hy'.symm
  · rintro ⟨y, hy, hx⟩
    let v : G → W.toSubmodule := fun g =>
      ⟨Additive.ofMul (y g), (mem_subgroupSubrep _).2 (hy g)⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    change ((∑ g : G, (W.toRepresentation g (v g) - v g) : W.toSubmodule) :
      Additive M).toMul = x.val.toMul
    rw [subgroupSubrep_sum_toMul H hH]
    exact hx.symm
theorem subsingleton_tateZero_subgroupSubrep_iff (H : Subgroup M)
    (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H) :
    Subsingleton (TateZero (subgroupSubrep H hH).toRepresentation) ↔
      ∀ x ∈ H, (∀ g : G, g • x = x) → ∃ y ∈ H, mulNorm G M y = x := by
  let W := subgroupSubrep H hH
  constructor
  · intro hs x hx hfix
    let v : W.toSubmodule := ⟨Additive.ofMul x, (mem_subgroupSubrep _).2 hx⟩
    have hv : v ∈ W.toRepresentation.invariants := by
      apply (W.toRepresentation.mem_invariants v).2
      intro g
      apply Subtype.ext
      exact congrArg Additive.ofMul (hfix g)
    let z : W.toRepresentation.invariants := ⟨v, hv⟩
    have hz : (Submodule.Quotient.mk z : TateZero W.toRepresentation) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := (TateZero.mk_eq_zero_iff W.toRepresentation z).1 hz
    refine ⟨y.val.toMul, (mem_subgroupSubrep y.val).1 y.property, ?_⟩
    have hn := subgroupSubrep_norm H hH y
    rw [hy] at hn
    exact hn.symm
  · intro h
    have hzero (z : TateZero W.toRepresentation) : z = 0 := by
      refine Submodule.Quotient.induction_on (normSubmodule W.toRepresentation) z ?_
      intro v
      let x : M := v.val.val.toMul
      have hx : x ∈ H := (mem_subgroupSubrep v.val.val).1 v.val.property
      have hfix (g : G) : g • x = x := by
        have hg := (W.toRepresentation.mem_invariants v.val).1 v.property g
        exact congrArg (fun w : W.toSubmodule => w.val.toMul) hg
      obtain ⟨y, hyH, hy⟩ := h x hx hfix
      apply (TateZero.mk_eq_zero_iff W.toRepresentation v).2
      let yy : W.toSubmodule :=
        ⟨Additive.ofMul y, (mem_subgroupSubrep _).2 hyH⟩
      refine ⟨yy, ?_⟩
      apply Subtype.ext
      apply Additive.toMul.injective
      exact (subgroupSubrep_norm H hH yy).trans hy
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
theorem subsingleton_tateNegOne_subgroupSubrep_iff (H : Subgroup M)
    (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H) :
    Subsingleton (TateNegOne (subgroupSubrep H hH).toRepresentation) ↔
      ∀ x ∈ H, mulNorm G M x = 1 → ∃ y : G → M, (∀ g, y g ∈ H) ∧ x = ∏ g, g • y g / y g := by
  let W := subgroupSubrep H hH
  constructor
  · intro hs x hx hnorm
    let v : W.toSubmodule := ⟨Additive.ofMul x, (mem_subgroupSubrep _).2 hx⟩
    have hv : v ∈ LinearMap.ker W.toRepresentation.norm := by
      change W.toRepresentation.norm v = 0
      apply Subtype.ext
      apply Additive.toMul.injective
      exact (subgroupSubrep_norm H hH v).trans hnorm
    let z : LinearMap.ker W.toRepresentation.norm := ⟨v, hv⟩
    have hz : (Submodule.Quotient.mk z : TateNegOne W.toRepresentation) = 0 :=
      Subsingleton.elim _ _
    have ha := (TateNegOne.mk_eq_zero_iff W.toRepresentation z).1 hz
    obtain ⟨y, hy, hxy⟩ := (subgroupSubrep_mem_coinvariantsKer_iff H hH v).1 ha
    exact ⟨y, hy, hxy⟩
  · intro h
    have hzero (z : TateNegOne W.toRepresentation) : z = 0 := by
      refine Submodule.Quotient.induction_on (augmentationSubmodule W.toRepresentation) z ?_
      intro v
      let x : M := v.val.val.toMul
      have hx : x ∈ H := (mem_subgroupSubrep v.val.val).1 v.val.property
      have hnorm : mulNorm G M x = 1 := by
        have hn := subgroupSubrep_norm H hH v.val
        rw [LinearMap.mem_ker.mp v.property] at hn
        exact hn.symm
      obtain ⟨y, hy, hxy⟩ := h x hx hnorm
      apply (TateNegOne.mk_eq_zero_iff W.toRepresentation v).2
      exact (subgroupSubrep_mem_coinvariantsKer_iff H hH v.val).2 ⟨y, hy, hxy⟩
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
omit [Fintype G] in
private theorem finiteCoker_subgroupSubrepInclusion {V H : Subgroup M}
    (hV : ∀ g : G, ∀ x ∈ V, g • x ∈ V) (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H)
    (hle : V ≤ H) (hfin : (V.subgroupOf H).FiniteIndex) :
    Finite ((subgroupSubrep H hH).toSubmodule ⧸
      LinearMap.range (Subrepresentation.inclusion
        (subgroupSubrep_mono (hH := hV) (hH' := hH) hle)).toLinearMap) := by
  let W := subgroupSubrep V hV
  let U := subgroupSubrep H hH
  let inc : W.toRepresentation.IntertwiningMap U.toRepresentation :=
    Subrepresentation.inclusion (subgroupSubrep_mono (hH := hV) (hH' := hH) hle)
  let C := U.toSubmodule ⧸ LinearMap.range inc.toLinearMap
  let φ : H →* Multiplicative C := {
    toFun u := Multiplicative.ofAdd (Submodule.Quotient.mk
      (⟨Additive.ofMul (u : M), by
        change (u : M) ∈ H
        exact u.property⟩ : U.toSubmodule))
    map_one' := by rfl
    map_mul' := by intros; rfl }
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range inc.toLinearMap) c
    let u : H := ⟨x.val.toMul, x.property⟩
    exact ⟨u, rfl⟩
  have hker : V.subgroupOf H ≤ φ.ker := by
    intro x hx
    change φ x = 1
    change (Submodule.Quotient.mk (⟨Additive.ofMul (x : M), _⟩ : U.toSubmodule) : C) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let y : W.toSubmodule := ⟨Additive.ofMul (x : M), hx⟩
    exact ⟨y, rfl⟩
  have hq : Finite (H ⧸ φ.ker) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp
      (@Subgroup.finiteIndex_of_le _ _ _ _ hfin hker)
  have hfinite : Finite (Multiplicative C) :=
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).finite_iff.mp hq
  exact hfinite
theorem herbrandQuotient_subgroupSubrep_eq [IsCyclic G] {V H : Subgroup M}
    (hV : ∀ g : G, ∀ x ∈ V, g • x ∈ V) (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H) (hle : V ≤ H)
    (hfin : (V.subgroupOf H).FiniteIndex) :
    herbrandQuotient (subgroupSubrep V hV).toRepresentation =
      herbrandQuotient (subgroupSubrep H hH).toRepresentation := by
  let hle' := subgroupSubrep_mono (hH := hV) (hH' := hH) hle
  exact herbrandQuotient_eq_of_injective_of_finite_coker
    (Subrepresentation.inclusion hle') (Subrepresentation.inclusion_injective hle')
    (finiteCoker_subgroupSubrepInclusion hV hH hle hfin)
theorem hasHerbrandQuotient_subgroupSubrep_iff [IsCyclic G] {V H : Subgroup M}
    (hV : ∀ g : G, ∀ x ∈ V, g • x ∈ V) (hH : ∀ g : G, ∀ x ∈ H, g • x ∈ H) (hle : V ≤ H)
    (hfin : (V.subgroupOf H).FiniteIndex) :
    HasHerbrandQuotient (subgroupSubrep V hV).toRepresentation ↔
      HasHerbrandQuotient (subgroupSubrep H hH).toRepresentation :=
  hasHerbrandQuotient_iff_of_eq' (herbrandQuotient_subgroupSubrep_eq hV hH hle hfin)
end Stable
section NormResidues
variable {G M B : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
  [CommGroup B]
private def fixedAddEquiv (i : B →* M) (hi : Function.Injective i)
    (hrange : i.range = FixedPoints.subgroup G M) :
    Additive B ≃+ (Representation.ofMulDistribMulAction G M).invariants := by
  let j : Additive B →+ (Representation.ofMulDistribMulAction G M).invariants := {
    toFun := fun b => ⟨Additive.ofMul (i b.toMul), by
      rw [mem_invariants_ofMulDistribMulAction]
      rw [← hrange]
      exact ⟨b.toMul, rfl⟩⟩
    map_zero' := by
      apply Subtype.ext
      simp
    map_add' := by
      intro b c
      apply Subtype.ext
      simp [map_mul]
  }
  apply AddEquiv.ofBijective j
  constructor
  · intro b c h
    apply Additive.toMul.injective
    apply hi
    exact congrArg Additive.toMul (congrArg Subtype.val h)
  · intro z
    have hz : z.val.toMul ∈ FixedPoints.subgroup G M :=
      (mem_invariants_ofMulDistribMulAction z.val).1 z.property
    rw [← hrange] at hz
    obtain ⟨b, hb⟩ := hz
    refine ⟨Additive.ofMul b, ?_⟩
    apply Subtype.ext
    exact congrArg Additive.ofMul hb
omit [Fintype G] in
private theorem fixedAddEquiv_apply (i : B →* M) (hi : Function.Injective i)
    (hrange : i.range = FixedPoints.subgroup G M) (b : B) :
    ((fixedAddEquiv i hi hrange (Additive.ofMul b) :
      (Representation.ofMulDistribMulAction G M).invariants) : Additive M) =
      Additive.ofMul (i b) := rfl
private theorem fixedAddEquiv_map_range (i : B →* M) (hi : Function.Injective i)
    (hrange : i.range = FixedPoints.subgroup G M) (ν : M →* B)
    (hν : ∀ x, i (ν x) = mulNorm G M x) :
    AddSubgroup.map (fixedAddEquiv i hi hrange : Additive B →+
      (Representation.ofMulDistribMulAction G M).invariants)
      ν.range.toAddSubgroup =
      (normSubmodule (Representation.ofMulDistribMulAction G M)).toAddSubgroup := by
  let ρ := Representation.ofMulDistribMulAction G M
  have hnorm (z : ρ.invariants) :
      z ∈ normSubmodule ρ ↔
        ∃ x : M, fixedAddEquiv i hi hrange (Additive.ofMul (ν x)) = z := by
    change (z : Additive M) ∈ LinearMap.range ρ.norm ↔ _
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v.toMul, ?_⟩
      apply Subtype.ext
      rw [fixedAddEquiv_apply, hν, ← norm_ofMulDistribMulAction]
      exact hv
    · rintro ⟨x, hx⟩
      refine ⟨Additive.ofMul x, ?_⟩
      have h := congrArg Subtype.val hx
      rw [fixedAddEquiv_apply, hν] at h
      rw [norm_ofMulDistribMulAction]
      exact h
  ext z
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    change b.toMul ∈ ν.range at hb
    obtain ⟨x, hx⟩ := hb
    have hb' : b = Additive.ofMul (ν x) :=
      (congrArg Additive.ofMul hx).symm
    subst b
    exact (hnorm _).2 ⟨x, rfl⟩
  · intro hz
    obtain ⟨x, hx⟩ := (hnorm z).1 hz
    exact ⟨Additive.ofMul (ν x), ⟨x, rfl⟩, hx⟩
private def fixedQuotientEquiv (i : B →* M) (hi : Function.Injective i)
    (hrange : i.range = FixedPoints.subgroup G M) (ν : M →* B)
    (hν : ∀ x, i (ν x) = mulNorm G M x) :
    (Additive B ⧸ ν.range.toAddSubgroup) ≃+
      TateZero (Representation.ofMulDistribMulAction G M) :=
  QuotientAddGroup.congr ν.range.toAddSubgroup
    (normSubmodule (Representation.ofMulDistribMulAction G M)).toAddSubgroup
    (fixedAddEquiv i hi hrange) (fixedAddEquiv_map_range i hi hrange ν hν)
private def additiveQuotientEquiv (ν : M →* B) :
    (Additive B ⧸ ν.range.toAddSubgroup) ≃+ Additive (B ⧸ ν.range) := by
  let φ : Additive B →+ Additive (B ⧸ ν.range) :=
    (QuotientGroup.mk' ν.range).toAdditive
  have hker : φ.ker = ν.range.toAddSubgroup := by
    ext b
    simp [φ]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective ν.range b.toMul
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
def tateZeroEquivOfFixed (i : B →* M) (hi : Function.Injective i)
    (hrange : i.range = FixedPoints.subgroup G M) (ν : M →* B)
    (hν : ∀ x, i (ν x) = mulNorm G M x) :
    TateZero (Representation.ofMulDistribMulAction G M) ≃+ Additive (B ⧸ ν.range) :=
  (fixedQuotientEquiv i hi hrange ν hν).symm.trans (additiveQuotientEquiv ν)
end NormResidues
end Representation
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing SIC.LiesOverCompat
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
def sSubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 L) L) := by
  refine {
    carrier := {x | ∀ w, FinitePlace.below (K := K) w ∉ S →
      finiteComponent L w x ∈ FinitePlace.unitGroup w}
    one_mem' := by
      intro w _
      simp
    mul_mem' := by
      intro x y hx hy w hw
      rw [map_mul]
      exact (FinitePlace.unitGroup w).mul_mem (hx w hw) (hy w hw)
    inv_mem' := by
      intro x hx w hw
      rw [map_inv]
      exact (FinitePlace.unitGroup w).inv_mem (hx w hw) }
omit [NumberField K] in
theorem mem_sSubgroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 L) L) :
    x ∈ sSubgroup (L := L) S ↔ ∀ w, FinitePlace.below (K := K) w ∉ S →
      finiteComponent L w x ∈ FinitePlace.unitGroup w := by
  rfl
omit [NumberField K] in
theorem sSubgroup_mono {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    sSubgroup (L := L) S ≤ sSubgroup (L := L) T := by
  intro x hx
  rw [mem_sSubgroup] at hx ⊢
  exact fun w hw ↦ hx w (fun hs ↦ hw (h hs))
omit [NumberField K] in
theorem exists_mem_sSubgroup (x : NumberField.IdeleGroup (𝓞 L) L) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), x ∈ sSubgroup (L := L) S := by
  classical
  have hfinite :
      {w : HeightOneSpectrum (𝓞 L) |
        finiteComponent L w x ∉ FinitePlace.unitGroup w}.Finite := by
    rw [← Filter.eventually_cofinite]
    filter_upwards [((componentsEquiv L x).2).2] with w hw
    rw [finiteComponent_apply]
    exact hw
  let S := (hfinite.image (FinitePlace.below (K := K))).toFinset
  refine ⟨S, (mem_sSubgroup S x).2 ?_⟩
  intro w hw
  by_contra hunit
  apply hw
  have hmem : FinitePlace.below (K := K) w ∈
      (FinitePlace.below (K := K)) ''
        {w | finiteComponent L w x ∉ FinitePlace.unitGroup w} :=
    ⟨w, hunit, rfl⟩
  simpa only [S, Set.Finite.mem_toFinset] using hmem
omit [NumberField K] in
theorem smul_mem_sSubgroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (g : L ≃ₐ[K] L) (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : x ∈ sSubgroup (L := L) S) : g • x ∈ sSubgroup (L := L) S := by
  rw [mem_sSubgroup] at hx ⊢
  intro w' hw'
  let v := FinitePlace.below (K := K) w'
  let w := (FinitePlace.mapEquiv g.toRingEquiv).symm w'
  let _ : w'.asIdeal.LiesOver v.asIdeal := FinitePlace.liesOver_below w'
  let _ : w.asIdeal.LiesOver v.asIdeal := FinitePlace.liesOver_mapEquiv g.symm v w'
  have hw : FinitePlace.mapEquiv g.toRingEquiv w = w' := by
    change FinitePlace.mapEquiv g.toRingEquiv
      (FinitePlace.mapEquiv g.symm.toRingEquiv w') = w'
    rw [AlgEquiv.symm_toRingEquiv, ← FinitePlace.mapEquiv_symm]
    exact Equiv.apply_symm_apply _ _
  rw [smul_def, finiteComponent_congr g.toRingEquiv w w' hw]
  apply FinitePlace.units_map_completionEquiv_mem g.toRingEquiv w w' hw
  exact hx w (by rw [FinitePlace.below_eq_of_liesOver v w]; exact hw')
abbrev sSubrep (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  Representation.subgroupSubrep (sSubgroup (L := L) S) (smul_mem_sSubgroup S)
abbrev SComponents (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (∀ v : NumberField.InfinitePlace K, ∀ w : InfinitePlace.PlaceAbove (L := L) v,
    w.1.Completionˣ) ×
  ((∀ v : S, ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
    ((FinitePlace.PrimeAbove.place v.1 w).adicCompletion L)ˣ) ×
  (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
    FinitePlace.unitGroup (FinitePlace.PrimeAbove.place v.1 w)))
private def insideComponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (w : HeightOneSpectrum (𝓞 L))
    (hw : FinitePlace.below (K := K) w ∈ S) : (w.adicCompletion L)ˣ := by
  exact c.2.1 ⟨FinitePlace.below (K := K) w, hw⟩
    (FinitePlace.PrimeAbove.mk (FinitePlace.below (K := K) w) w)
private def outsideComponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (w : HeightOneSpectrum (𝓞 L))
    (hw : FinitePlace.below (K := K) w ∉ S) : FinitePlace.unitGroup w := by
  exact c.2.2 ⟨FinitePlace.below (K := K) w, hw⟩
    (FinitePlace.PrimeAbove.mk (FinitePlace.below (K := K) w) w)
private def finitePart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) : FiniteLocalIdele L := by
  classical
  let f : ∀ w : HeightOneSpectrum (𝓞 L), (w.adicCompletion L)ˣ := fun w ↦
    if h : FinitePlace.below (K := K) w ∈ S then insideComponent S c w h
    else (outsideComponent S c w h).1
  refine ⟨f, ?_⟩
  have hS : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, v ∉ S := by
    rw [Filter.eventually_cofinite]
    convert S.finite_toSet using 1
    ext v
    simp
  filter_upwards [(FinitePlace.tendsto_below_cofinite (K := K) (L := L)).eventually hS]
    with w hw
  change f w ∈ FinitePlace.unitGroup w
  have hf : f w = (outsideComponent S c w hw).1 := by
    exact dite_eq_right hw
  rw [hf]
  exact (outsideComponent S c w hw).property
private theorem finitePart_outside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (w : HeightOneSpectrum (𝓞 L))
    (hw : FinitePlace.below (K := K) w ∉ S) :
    finitePart S c w = (outsideComponent S c w hw).1 := by
  classical
  exact dite_eq_right hw
private theorem finitePart_inside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (w : HeightOneSpectrum (𝓞 L))
    (hw : FinitePlace.below (K := K) w ∈ S) :
    finitePart S c w = insideComponent S c w hw := by
  classical
  exact dite_eq_left hw
omit [NumberField K] in
private theorem insideComponent_place (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (v : S)
    (w : FinitePlace.PrimeAbove (L := L) v.1)
    (h : FinitePlace.below (K := K) (FinitePlace.PrimeAbove.place v.1 w) ∈ S) :
    insideComponent S c (FinitePlace.PrimeAbove.place v.1 w) h = c.2.1 v w := by
  unfold insideComponent
  rw! [FinitePlace.PrimeAbove.below_place]
  rfl
omit [NumberField K] in
private theorem outsideComponent_place (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})
    (w : FinitePlace.PrimeAbove (L := L) v.1)
    (h : FinitePlace.below (K := K) (FinitePlace.PrimeAbove.place v.1 w) ∉ S) :
    outsideComponent S c (FinitePlace.PrimeAbove.place v.1 w) h = c.2.2 v w := by
  unfold outsideComponent
  rw! [FinitePlace.PrimeAbove.below_place]
  rfl
private def toCoordinates (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sSubgroup (L := L) S) : SComponents (L := L) S :=
  (fun _ w ↦ infiniteComponent L w.1 x.1,
    (fun v w ↦ finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1,
      fun v w ↦ ⟨finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1,
        (mem_sSubgroup S x.1).1 x.2 _ (by
          simpa only [FinitePlace.PrimeAbove.below_place] using v.2)⟩))
private def fromCoordinates (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) : sSubgroup (L := L) S := by
  let y : NumberField.IdeleGroup (𝓞 L) L :=
    (componentsEquiv L).symm
      (fun w ↦ c.1 (InfinitePlace.below (K := K) w) ⟨w,
        show w ∈ (InfinitePlace.below (K := K) w).placesOver L from
          (inferInstance : w.LiesOver (InfinitePlace.below (K := K) w))⟩,
        finitePart S c)
  refine ⟨y, (mem_sSubgroup S y).2 ?_⟩
  intro w hw
  change finitePart S c w ∈ FinitePlace.unitGroup w
  rw [finitePart_outside S c w hw]
  exact (outsideComponent S c w hw).property
private theorem infiniteComponent_fromCoordinates (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (w : NumberField.InfinitePlace L) :
    infiniteComponent L w (fromCoordinates S c).1 =
      c.1 (InfinitePlace.below (K := K) w) ⟨w,
        show w ∈ (InfinitePlace.below (K := K) w).placesOver L from
          (inferInstance : w.LiesOver (InfinitePlace.below (K := K) w))⟩ := by
  simp only [fromCoordinates, infiniteComponent_apply, MulEquiv.apply_symm_apply]
private theorem finiteComponent_fromCoordinates (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) (w : HeightOneSpectrum (𝓞 L)) :
    finiteComponent L w (fromCoordinates S c).1 = finitePart S c w := by
  simp only [fromCoordinates, finiteComponent_apply, MulEquiv.apply_symm_apply]
private theorem from_to (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sSubgroup (L := L) S) : fromCoordinates S (toCoordinates S x) = x := by
  apply Subtype.ext
  apply ext L
  · intro w
    rw [infiniteComponent_fromCoordinates]
    rfl
  · intro w
    rw [finiteComponent_fromCoordinates]
    by_cases hw : FinitePlace.below (K := K) w ∈ S
    · rw [finitePart_inside S _ w hw]
      rfl
    · rw [finitePart_outside S _ w hw]
      rfl
private theorem to_from (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : SComponents (L := L) S) : toCoordinates S (fromCoordinates S c) = c := by
  apply Prod.ext
  · funext v w
    change infiniteComponent L w.1 (fromCoordinates S c).1 = c.1 v w
    rw [infiniteComponent_fromCoordinates]
    let _ : w.1.LiesOver v := w.2
    rw! [InfinitePlace.below_eq_of_liesOver v w.1]
    rfl
  · apply Prod.ext
    · funext v w
      change finiteComponent L (FinitePlace.PrimeAbove.place v.1 w)
        (fromCoordinates S c).1 = c.2.1 v w
      rw [finiteComponent_fromCoordinates]
      have hw : FinitePlace.below (K := K) (FinitePlace.PrimeAbove.place v.1 w) ∈ S :=
        by simpa only [FinitePlace.PrimeAbove.below_place] using v.2
      rw [finitePart_inside S c _ hw, insideComponent_place S c v w hw]
    · funext v w
      apply Subtype.ext
      change finiteComponent L (FinitePlace.PrimeAbove.place v.1 w)
        (fromCoordinates S c).1 = (c.2.2 v w).1
      rw [finiteComponent_fromCoordinates]
      have hw : FinitePlace.below (K := K) (FinitePlace.PrimeAbove.place v.1 w) ∉ S :=
        by simpa only [FinitePlace.PrimeAbove.below_place] using v.2
      rw [finitePart_outside S c _ hw, outsideComponent_place S c v w hw]
omit [NumberField K] in
private theorem toCoordinates_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x y : sSubgroup (L := L) S) :
    toCoordinates S (x * y) = toCoordinates S x * toCoordinates S y := by
  ext v w <;> simp [toCoordinates, map_mul]
def sComponentsEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sSubgroup (L := L) S ≃* SComponents (L := L) S := by
  exact {
    toFun := toCoordinates S
    invFun := fromCoordinates S
    left_inv := from_to S
    right_inv := to_from S
    map_mul' := toCoordinates_mul S }
@[simp]
theorem sComponentsEquiv_infinite (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sSubgroup (L := L) S) (v : NumberField.InfinitePlace K)
    (w : InfinitePlace.PlaceAbove (L := L) v) :
    (sComponentsEquiv S x).1 v w = infiniteComponent L w.1 x.1 := rfl
@[simp]
theorem sComponentsEquiv_inside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sSubgroup (L := L) S) (v : S)
    (w : FinitePlace.PrimeAbove (L := L) v.1) :
    (sComponentsEquiv S x).2.1 v w =
      finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1 := rfl
@[simp]
theorem sComponentsEquiv_outside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sSubgroup (L := L) S)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})
    (w : FinitePlace.PrimeAbove (L := L) v.1) :
    ((sComponentsEquiv S x).2.2 v w).1 =
      finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1 := rfl
end SIC.IdeleGroup
end
end
