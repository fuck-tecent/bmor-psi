import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.DedekindDomain.Factorization
import Conjectures.QuantumProblems.SicAllDimensions.P065
import Conjectures.QuantumProblems.SicAllDimensions.P066

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

universe tsumU tsumV
private abbrev setTsumSubtype {A : Type tsumU} {B : Type tsumV} [AddCommMonoid A] [TopologicalSpace A] (s : Set B) (f : B → A) := @tsum_subtype A B _ _ s f

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC.IdeleGroup
variable (K : Type*) [Field K] [NumberField K]
def freePowerKummer (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K (AlgebraicClosure K) :=
  kummerExtension K n
    ((freePowerSubgroup n S I T).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K))
variable {K}
instance freePowerKummer_finiteDimensional (n : ℕ) [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Set (InfinitePlace K))
    (T : Set (HeightOneSpectrum (𝓞 K))) : FiniteDimensional K (freePowerKummer K n S I T) :=
  kummerExtension_finiteDimensional (NeZero.pos n) (fg_comap_freePowerSubgroup n S I T)
instance freePowerKummer_numberField (n : ℕ) [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Set (InfinitePlace K))
    (T : Set (HeightOneSpectrum (𝓞 K))) : NumberField (freePowerKummer K n S I T) :=
  NumberField.of_module_finite K _
theorem freePowerKummer_isAbelianGalois {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Set (InfinitePlace K))
    (T : Set (HeightOneSpectrum (𝓞 K))) : IsAbelianGalois K (freePowerKummer K n S I T) :=
  kummerExtension_isAbelianGalois hζ (NeZero.pos n)
theorem freePowerKummer_aut_pow {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Set (InfinitePlace K))
    (T : Set (HeightOneSpectrum (𝓞 K))) (σ : Gal((freePowerKummer K n S I T)/K)) :
    σ ^ n = 1 :=
  kummerExtension_aut_pow hζ (NeZero.pos n) σ
theorem finrank_freePowerKummer {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    Module.finrank K (freePowerKummer K n S I T) =
      ((powerSubgroup n S ∅).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)).relIndex
        ((freePowerSubgroup n S I T).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)) := by
  classical
  let B : Subgroup Kˣ := (freePowerSubgroup n S I T).comap
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)
  let E : Subgroup Kˣ := (powerSubgroup n S ∅).comap
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)
  have hle : B ≤ sUnits (K := K) (L := K) S :=
    Subgroup.comap_mono (freePowerSubgroup_le_sSubgroup n S I T)
  have hpow : ((powMonoidHom n : Kˣ →* Kˣ).range).comap B.subtype =
      E.comap B.subtype := by
    ext x
    have hxS : (x.1 : Kˣ) ∈ sUnits (K := K) (L := K) S := hle x.2
    have hxE : (x.1 : Kˣ) ∈ E ↔
        (⟨x.1, hxS⟩ : sUnits (K := K) (L := K) S) ∈
          (powMonoidHom n : sUnits (K := K) (L := K) S →*
            sUnits (K := K) (L := K) S).range := by
      let a : sUnits (K := K) (L := K) (S ∪ ∅) := ⟨x.1, by simpa using hxS⟩
      have hm : a ∈ (powerSubgroup n S ∅).comap
          ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K).comp
            (sUnits (K := K) (L := K) (S ∪ ∅)).subtype) ↔
          a ∈ (powMonoidHom n : sUnits (K := K) (L := K) (S ∪ ∅) →*
            sUnits (K := K) (L := K) (S ∪ ∅)).range := by
        rw [powerSubgroup_comap_sUnits hζ (NeZero.pos n) S ∅
          (Finset.disjoint_empty_right S) hnS hclass
          (fun _ => ⟨1, Subsingleton.elim _ _⟩)]
      simpa [a, E] using hm
    change (x.1 : Kˣ) ∈ (powMonoidHom n : Kˣ →* Kˣ).range ↔ (x.1 : Kˣ) ∈ E
    exact (Iff.of_eq (congrArg
      (fun H : Subgroup (sUnits (K := K) (L := K) S) =>
        (⟨x.1, hxS⟩ : sUnits (K := K) (L := K) S) ∈ H)
      (sUnits_power_comap (K := K) (L := K) S (NeZero.ne n)))).trans hxE.symm
  rw [freePowerKummer, kummerExtension_finrank hζ (NeZero.pos n)
    (fg_comap_freePowerSubgroup n S I T)]
  change Nat.card (B ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range).comap B.subtype) = E.relIndex B
  rw [hpow, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.index_eq_card]
theorem ramificationIdx_freePowerKummer {n : ℕ} [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (w : HeightOneSpectrum (𝓞 (freePowerKummer K n S I T)))
    (hw : FinitePlace.below (K := K) w ∉ S) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  refine @ramificationIdx_kummerExtension_eq_one K _ _ n
    ((freePowerSubgroup n S I T).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K))
    (fg_comap_freePowerSubgroup n S I T) (FinitePlace.below (K := K) w) ?_ ?_ w
    (FinitePlace.liesOver_below w)
  · intro b
    have hbS : (b.val : Kˣ) ∈ sUnits (K := K) (L := K) S :=
      (Subgroup.comap_mono (freePowerSubgroup_le_sSubgroup n S I T)) b.property
    exact sUnits_valuation_eq_one S ⟨b.val, hbS⟩ _ hw
  · exact fun hn => hw (hnS _ hn)
theorem finrank_adicCompletion_freePowerKummer {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    {v : HeightOneSpectrum (𝓞 K)} (hvS : v ∈ S) (hvT : v ∉ T)
    (w : HeightOneSpectrum (𝓞 (freePowerKummer K n S I T))) [w.asIdeal.LiesOver v.asIdeal] :
    Module.finrank (v.adicCompletion K) (w.adicCompletion (freePowerKummer K n S I T)) = 1 := by
  let B := (freePowerSubgroup n S I T).comap
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)
  let M := freePowerKummer K n S I T
  let : IsAbelianGalois K M :=
    freePowerKummer_isAbelianGalois hζ S I T
  have hgen : IntermediateField.adjoin K {x : M | ∃ b : B,
      x ^ n = algebraMap K M (b.val : K)} = ⊤ :=
    kummerExtension_adjoin_radicals_eq_top n B
  apply FinitePlace.finrank_eq_one_of_local_roots hζ (NeZero.pos n) B
    hgen v w
  intro b
  obtain ⟨y, hy⟩ := ((mem_freePowerSubgroup n S I T
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K b.val)).mp b.property).2.2 v hvS hvT
  exact ⟨y.val, by simpa only [Units.val_pow_eq_pow_val, finiteComponent_unitEmbedding,
    Units.coe_map, MonoidHom.coe_coe] using congrArg Units.val hy⟩
theorem finrank_completion_freePowerKummer {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    {v : InfinitePlace K} (hv : v ∉ I) (w : InfinitePlace (freePowerKummer K n S I T))
    [w.LiesOver v] :
    Module.finrank v.Completion w.Completion = 1 := by
  let B := (freePowerSubgroup n S I T).comap
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)
  let M := freePowerKummer K n S I T
  let : IsAbelianGalois K M :=
    freePowerKummer_isAbelianGalois hζ S I T
  have hgen : IntermediateField.adjoin K {x : M | ∃ b : B,
      x ^ n = algebraMap K M (b.val : K)} = ⊤ :=
    kummerExtension_adjoin_radicals_eq_top n B
  apply InfinitePlace.finrank_eq_one_of_local_roots hζ (NeZero.pos n) B
    hgen v w
  intro b
  obtain ⟨y, hy⟩ := ((mem_freePowerSubgroup n S I T
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K b.val)).mp b.property).2.1 v hv
  exact ⟨y.val, by simpa only [Units.val_pow_eq_pow_val, infiniteComponent_unitEmbedding,
    Units.coe_map, MonoidHom.coe_coe] using congrArg Units.val hy⟩
private theorem map_freePowerSubgroup_le_range_norm {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    (freePowerSubgroup n S I T).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤
        (IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S Iᶜ Tᶜ)).range := by
  classical
  let M := freePowerKummer K n S Iᶜ Tᶜ
  let _ : IsAbelianGalois K M := freePowerKummer_isAbelianGalois hζ S Iᶜ Tᶜ
  apply map_freePowerSubgroup_le S I T
  · intro x
    exact IdeleClassGroup.pow_mem_range_norm
      (freePowerKummer_aut_pow hζ S Iᶜ Tᶜ) x
  · exact map_awayUnitSubgroup_le_range_norm S
      ((FinitePlace.ramifiedSet_subset_iff S).mpr
        (fun w hw => ramificationIdx_freePowerKummer S hnS Iᶜ Tᶜ w hw))
  · intro v hv
    let w : InfinitePlace.PlaceAbove (L := M) v := Classical.choice inferInstance
    apply IdeleClassGroup.range_ofCompletion_le_range_norm v w.val
    exact finrank_completion_freePowerKummer hζ S Iᶜ Tᶜ (by simpa using hv) w.val
  · intro v hvS hvT
    let w : FinitePlace.PrimeAbove (L := M) v := Classical.choice inferInstance
    apply IdeleClassGroup.range_ofAdicCompletion_le_range_norm v
      (FinitePlace.PrimeAbove.place v w)
    exact finrank_adicCompletion_freePowerKummer hζ S Iᶜ Tᶜ
      hvS (by simpa using hvT) (FinitePlace.PrimeAbove.place v w)
private theorem freePowerSubgroup_complementary (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Set (InfinitePlace K))
    (T : Set (HeightOneSpectrum (𝓞 K))) :
    freePowerSubgroup n S I T ⊓ freePowerSubgroup n S Iᶜ Tᶜ = powerSubgroup n S ∅ ∧
      freePowerSubgroup n S I T ⊔ freePowerSubgroup n S Iᶜ Tᶜ =
        sSubgroup (K := K) (L := K) S := by
  constructor
  · rw [freePowerSubgroup_inf, Set.inter_compl_self, Set.inter_compl_self,
      freePowerSubgroup_empty]
  · rw [freePowerSubgroup_sup, Set.union_compl_self, Set.union_compl_self,
      freePowerSubgroup_univ]
private theorem freePowerSubgroup_complementary_indices {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S)) :
    (powerSubgroup n S ∅).relIndex (sSubgroup (K := K) (L := K) S) =
        (n ^ (S.card + Nat.card (InfinitePlace K))) ^ 2 ∧
      ((powerSubgroup n S ∅) ⊓ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).relIndex
        ((sSubgroup (K := K) (L := K) S) ⊓
          NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) =
        n ^ (S.card + Nat.card (InfinitePlace K)) := by
  classical
  constructor
  · have h := relIndex_powerSubgroup hζ (NeZero.pos n) S ∅ hnS
    simp only [Finset.union_empty] at h
    rw [h, ← pow_mul]
    congr 1
    omega
  · change (powerSubgroup n S ∅ ⊓
        (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K).range).relIndex
      (sSubgroup (K := K) (L := K) S ⊓
        (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K).range) = _
    rw [SIC.Subgroup.relIndex_inf_range]
    simpa [sUnits] using relIndex_powerSubgroup_principal hζ (NeZero.pos n)
      S ∅ (Finset.disjoint_empty_right S) hnS hclass
          (fun _ => ⟨1, Subsingleton.elim _ _⟩)
private theorem sup_freePowerSubgroup_le_norm_comap {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ freePowerSubgroup n S I T ≤
      ((IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S Iᶜ Tᶜ)).range).comap
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) := by
  let P := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  let q := QuotientGroup.mk' P
  apply sup_le
  · intro x hx
    change q x ∈ (IdeleClassGroup.norm (K := K)
      (L := freePowerKummer K n S Iᶜ Tᶜ)).range
    have hqx : q x = 1 := by
      have hm : q x ∈ P.map q := ⟨x, hx, rfl⟩
      simpa only [q, QuotientGroup.map_mk'_self, Subgroup.mem_bot] using hm
    rw [hqx]
    exact Subgroup.one_mem _
  · intro x hx
    exact map_freePowerSubgroup_le_range_norm hζ S hnS I T ⟨x, hx, rfl⟩
private theorem index_comap_norm_freePowerKummer {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    (((IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S I T)).range).comap
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K))).index =
        ((powerSubgroup n S ∅) ⊓ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).relIndex
          ((freePowerSubgroup n S I T) ⊓
            NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) := by
  let _ : IsAbelianGalois K (freePowerKummer K n S I T) :=
    freePowerKummer_isAbelianGalois hζ S I T
  calc
    _ = (IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S I T)).range.index :=
      Subgroup.index_comap_of_surjective _ QuotientGroup.mk_surjective
    _ = Module.finrank K (freePowerKummer K n S I T) := IdeleClassGroup.index_range_norm
    _ = _ := by
      rw [finrank_freePowerKummer hζ S hnS hclass I T]
      exact (SIC.Subgroup.relIndex_inf_range (freePowerSubgroup n S I T)
        (powerSubgroup n S ∅) (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)).symm
theorem range_norm_freePowerKummer {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K))) :
    (IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S Iᶜ Tᶜ)).range =
      (freePowerSubgroup n S I T).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) := by
  classical
  let P := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  let q := QuotientGroup.mk' P
  let G := sSubgroup (K := K) (L := K) S
  let E := powerSubgroup n S ∅
  let B₁ := freePowerSubgroup n S I T
  let B₂ := freePowerSubgroup n S Iᶜ Tᶜ
  let H₁ := (IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S Iᶜ Tᶜ)).range
  let H₂ := (IdeleClassGroup.norm (K := K) (L := freePowerKummer K n S I T)).range
  let N₁ := H₁.comap q
  let N₂ := H₂.comap q
  let s := n ^ (S.card + Nat.card (InfinitePlace K))
  obtain ⟨hinf, hsup⟩ := freePowerSubgroup_complementary n S I T
  obtain ⟨hG, hP⟩ := freePowerSubgroup_complementary_indices hζ S hnS hclass
  have htop : P ⊔ G = ⊤ := by
    rw [sup_comm]
    exact sSubgroup_sup_principal S hclass
  have h₁ : P ⊔ B₁ ≤ N₁ := sup_freePowerSubgroup_le_norm_comap hζ S hnS I T
  have h₂ : P ⊔ B₂ ≤ N₂ := by
    have h := sup_freePowerSubgroup_le_norm_comap hζ S hnS Iᶜ Tᶜ
    rw [compl_compl I, compl_compl T] at h
    exact h
  have hN₁ : N₁.index = (E ⊓ P).relIndex (B₂ ⊓ P) :=
    index_comap_norm_freePowerKummer hζ S hnS hclass Iᶜ Tᶜ
  have hN₂ : N₂.index = (E ⊓ P).relIndex (B₁ ⊓ P) :=
    index_comap_norm_freePowerKummer hζ S hnS hclass I T
  have hN := SIC.Subgroup.eq_sup_of_complementary hinf hsup htop
    (pow_ne_zero _ (NeZero.ne n)) hG hP h₁ h₂ hN₁ hN₂
  have hm := congrArg (fun A : Subgroup (NumberField.IdeleGroup (𝓞 K) K) => A.map q) hN
  change (H₁.comap q).map q = (P ⊔ B₁).map q at hm
  rw [Subgroup.map_comap_eq, QuotientGroup.range_mk' P, top_inf_eq,
    Subgroup.map_sup, QuotientGroup.map_mk'_self P, bot_sup_eq] at hm
  exact hm
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
private theorem exists_splitting_kummer_support {n : ℕ} [NeZero n]
    (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S ∧
      FinitePlace.ramifiedSet K L ⊆ S ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) ∧
      Function.Surjective (IdeleGroup.sIdealClass (K := K) (L := K) S) := by
  classical
  obtain ⟨S, hS, hnS, hclass⟩ :=
    IdeleGroup.exists_support_sIdealClass (K := K) (L := K) n
      (S₀ ∪ FinitePlace.ramifiedSet K L)
  refine ⟨S, Finset.subset_union_left.trans hS,
    Finset.subset_union_right.trans hS, ?_, ?_⟩
  · intro v hv
    simpa only [FinitePlace.placesAbove_self] using hnS v hv
  · rw [FinitePlace.placesAbove_self] at hclass
    exact hclass
private theorem nonempty_algHom_freePowerKummer {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) [IsAbelianGalois K L]
    (hexp : ∀ σ : L ≃ₐ[K] L, σ ^ n = 1)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hram : FinitePlace.ramifiedSet K L ⊆ S)
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (IdeleGroup.sIdealClass (K := K) (L := K) S))
    (I : Set (InfinitePlace K)) (T : Set (HeightOneSpectrum (𝓞 K)))
    (hinf : ∀ v ∈ I, (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v).range ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (hfin : ∀ v ∈ S, v ∈ T →
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤
        (IdeleClassGroup.norm (K := K) (L := L)).range) :
    Nonempty (L →ₐ[K] IdeleGroup.freePowerKummer K n S Iᶜ Tᶜ) := by
  let M := IdeleGroup.freePowerKummer K n S Iᶜ Tᶜ
  have : IsAbelianGalois K M :=
    IdeleGroup.freePowerKummer_isAbelianGalois hζ S Iᶜ Tᶜ
  apply nonempty_algHom_of_range_norm_le (K := K) (L := L) (M := M)
  rw [show (IdeleClassGroup.norm (K := K) (L := M)).range =
    (IdeleGroup.freePowerSubgroup n S I T).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) by
    simpa only [M] using IdeleGroup.range_norm_freePowerKummer hζ S hnS hclass I T]
  exact IdeleGroup.map_freePowerSubgroup_le S I T
    (IdeleClassGroup.pow_mem_range_norm hexp)
    (IdeleGroup.map_awayUnitSubgroup_le_range_norm S hram) hinf hfin
theorem FinitePlace.finrank_eq_one_of_pow_eq_one {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) [IsAbelianGalois K L] (hexp : ∀ σ : L ≃ₐ[K] L, σ ^ n = 1)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1 := by
  classical
  obtain ⟨S, hSv, hram, hnS, hclass⟩ :=
    exists_splitting_kummer_support (K := K) (L := L) (n := n) {v}
  have hvS : v ∈ S := hSv (Finset.mem_singleton_self v)
  let M := IdeleGroup.freePowerKummer K n S (∅ : Set (InfinitePlace K))ᶜ
    ({v} : Set (HeightOneSpectrum (𝓞 K)))ᶜ
  let _ : IsAbelianGalois K M :=
    IdeleGroup.freePowerKummer_isAbelianGalois hζ S (∅ : Set (InfinitePlace K))ᶜ {v}ᶜ
  obtain ⟨f⟩ := nonempty_algHom_freePowerKummer hζ hexp S hram hnS hclass
    ∅ {v} (by intro t ht; simp at ht) (by intro t _ ht; rcases ht with rfl; exact hv)
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let u₀ : FinitePlace.PrimeAbove (L := M) w := Classical.choice inferInstance
  let u := FinitePlace.PrimeAbove.place w u₀
  let _ : u.asIdeal.LiesOver w.asIdeal := FinitePlace.PrimeAbove.place_liesOver w u₀
  have _ : u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  have hu : Module.finrank (v.adicCompletion K) (u.adicCompletion M) = 1 :=
    IdeleGroup.finrank_adicCompletion_freePowerKummer hζ S
      (∅ : Set (InfinitePlace K))ᶜ {v}ᶜ hvS
      (by simp) u
  exact Nat.eq_one_of_mul_eq_one_right
    ((FinitePlace.finrank_mul_finrank v w u).trans hu)
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.LiesOverCompat SIC.InfinitePlace IntermediateField
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
private def cyclotomicRestrict [IsGalois K L] (p : ℕ) [Fact p.Prime] :
    (CyclotomicField p L ≃ₐ[CyclotomicBaseChange.base p K L] CyclotomicField p L) →*
      (L ≃ₐ[K] L) :=
  (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
omit [NumberField K] in
private theorem cyclotomicRestrict_injective [IsGalois K L] (p : ℕ) [Fact p.Prime] :
    Function.Injective (cyclotomicRestrict (K := K) (L := L) p) := by
  let E := CyclotomicBaseChange.base p K L
  let M := CyclotomicField p L
  let ζ := IsCyclotomicExtension.zeta p L M
  intro σ τ h
  have hL : (σ.restrictScalars K).restrictNormal L =
      (τ.restrictScalars K).restrictNormal L := h
  apply AlgEquiv.restrictScalars_injective K
  apply SIC.IsPrimitiveRoot.algEquiv_ext (IsCyclotomicExtension.zeta_spec p L M) hL
  have he : algebraMap E M (CyclotomicBaseChange.primitiveRoot p K L) = ζ :=
    CyclotomicBaseChange.algebraMap_primitiveRoot p K L
  change σ ζ = τ ζ
  rw [← he, σ.commutes, τ.commutes]
private theorem cyclotomic_exponent [IsGalois K L] (p : ℕ) [Fact p.Prime]
    (hdegree : Module.finrank K L = p) :
    ∀ σ : CyclotomicField p L ≃ₐ[CyclotomicBaseChange.base p K L] CyclotomicField p L,
      σ ^ p = 1 := by
  intro σ
  have hcard : Nat.card
      (CyclotomicField p L ≃ₐ[CyclotomicBaseChange.base p K L] CyclotomicField p L) = p := by
    rw [IsGalois.card_aut_eq_finrank, CyclotomicBaseChange.finrank_extension p K L hdegree]
  exact (congrArg (fun n => σ ^ n) hcard.symm).trans pow_card_eq_one'
private theorem cyclotomic_local_norm [IsAbelianGalois K L]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    (hv : (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (w' : HeightOneSpectrum (𝓞 (CyclotomicBaseChange.base p K L)))
    [w'.asIdeal.LiesOver v.asIdeal] :
    (NumberField.IdeleClassGroup.ofAdicCompletion
      (𝓞 (CyclotomicBaseChange.base p K L)) (CyclotomicBaseChange.base p K L) w').range ≤
      (IdeleClassGroup.norm (K := CyclotomicBaseChange.base p K L)
        (L := CyclotomicField p L)).range := by
  let E := CyclotomicBaseChange.base p K L
  let M := CyclotomicField p L
  have : IsAbelianGalois K M :=
    isAbelianGalois_of_isCyclotomicExtension (K := K) (L := L) (Ω := M) (M := p)
  have : IsAbelianGalois E M := IsAbelianGalois.tower_top K E M
  rintro x ⟨t, rfl⟩
  apply comap_norm_range_norm_le_of_injective E
    (cyclotomicRestrict_injective (K := K) (L := L) p)
  change IdeleClassGroup.norm (K := K) (L := E) _ ∈
    (IdeleClassGroup.norm (K := K) (L := L)).range
  rw [IdeleClassGroup.norm_ofAdicCompletion v w']
  exact hv ⟨_, rfl⟩
private theorem cyclotomic_local_descent [IsGalois K L] (p : ℕ) [Fact p.Prime]
    (hdegree : Module.finrank K L = p) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (u : HeightOneSpectrum (𝓞 (CyclotomicField p L))) [u.asIdeal.LiesOver w.asIdeal]
    (w' : HeightOneSpectrum (𝓞 (CyclotomicBaseChange.base p K L)))
    [u.asIdeal.LiesOver w'.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
    (hsplit : Module.finrank (w'.adicCompletion (CyclotomicBaseChange.base p K L))
      (u.adicCompletion (CyclotomicField p L)) = 1) :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1 := by
  let E := CyclotomicBaseChange.base p K L
  have hmulL := FinitePlace.finrank_mul_finrank v w u
  have hmulE := FinitePlace.finrank_mul_finrank v w' u
  rw [hsplit, mul_one] at hmulE
  have hlocaldiv : Module.finrank (v.adicCompletion K) (w.adicCompletion L) ∣
      Module.finrank (v.adicCompletion K) (w'.adicCompletion E) := by
    rw [hmulE]
    exact dvd_of_mul_right_eq _ hmulL
  have hdivbase : Module.finrank (v.adicCompletion K) (w.adicCompletion L) ∣
      Module.finrank K E :=
    hlocaldiv.trans (FinitePlace.finrank_dvd_finrank v w')
  have hdivp : Module.finrank (v.adicCompletion K) (w.adicCompletion L) ∣ p :=
    hdegree ▸ FinitePlace.finrank_dvd_finrank v w
  have hcoprime : p.Coprime (Module.finrank K E) :=
    CyclotomicBaseChange.coprime_finrank_base p K L
  exact (hcoprime.of_dvd_left hdivp).eq_one_of_dvd hdivbase
theorem FinitePlace.finrank_eq_one_of_finrank_prime [IsGalois K L]
    (hp : (Module.finrank K L).Prime) (v : HeightOneSpectrum (𝓞 K))
    (hv : (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1 := by
  let p := Module.finrank K L
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (L ≃ₐ[K] L) = p := IsGalois.card_aut_eq_finrank K L
  have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card (p := p) hcard
  have : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  let E := CyclotomicBaseChange.base p K L
  let M := CyclotomicField p L
  have : IsAbelianGalois K M :=
    isAbelianGalois_of_isCyclotomicExtension (K := K) (L := L) (Ω := M) (M := p)
  have : IsAbelianGalois E M := IsAbelianGalois.tower_top K E M
  let uAbove : FinitePlace.PrimeAbove (L := M) w :=
    Classical.arbitrary _
  let u := FinitePlace.PrimeAbove.place w uAbove
  have huw : u.asIdeal.LiesOver w.asIdeal := FinitePlace.PrimeAbove.place_liesOver w uAbove
  have huv : u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  let w' := FinitePlace.below (K := E) u
  have hw'over : w'.asIdeal.LiesOver v.asIdeal :=
    FinitePlace.liesOver_below_of_liesOver (L := E) v u
  have hsplit : Module.finrank (w'.adicCompletion E) (u.adicCompletion M) = 1 :=
    FinitePlace.finrank_eq_one_of_pow_eq_one
      (CyclotomicBaseChange.primitiveRoot_spec p K L)
      (cyclotomic_exponent p rfl) w' (cyclotomic_local_norm p v hv w') u
  exact cyclotomic_local_descent p rfl v w u w' hsplit
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
theorem FinitePlace.ramificationIdx_eq_one_of_finrank_prime [IsGalois K L]
    (hp : (Module.finrank K L).Prime) (v : HeightOneSpectrum (𝓞 K))
    (hv : (FinitePlace.unitGroup v).map (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let e := w.asIdeal.ramificationIdx (𝓞 K)
  let f := w.asIdeal.inertiaDeg (𝓞 K)
  have hdegree : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = e * f :=
    FinitePlace.finrank_eq_ramificationIdx_mul_inertiaDeg v w
  have hdiv : e * f ∣ Module.finrank K L := by
    rw [← hdegree]
    exact FinitePlace.finrank_dvd_finrank v w
  by_cases hf : f = 1
  · obtain ⟨π, hπ⟩ := FinitePlace.exists_valued_eq_exp_neg_one w
    let y := FinitePlace.localNorm v w π
    have hy : Valued.v (y : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
      rw [FinitePlace.valued_localNorm]
      change Valued.v (π : w.adicCompletion L) ^ f = _
      rw [hf, pow_one]
      exact hπ
    let H := (IdeleClassGroup.norm (K := K) (L := L)).range.comap
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v)
    have hU : FinitePlace.unitGroup v ≤ H :=
      Subgroup.map_le_iff_le_comap.mp hv
    have hyH : y ∈ H := by
      change NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v y ∈
        (IdeleClassGroup.norm (K := K) (L := L)).range
      exact ⟨NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 L) L w π,
        IdeleClassGroup.norm_ofAdicCompletion v w π⟩
    have htop := FinitePlace.eq_top_of_unitGroup_le v hU hy hyH
    have hfull : (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v).range ≤
        (IdeleClassGroup.norm (K := K) (L := L)).range := by
      rw [← Subgroup.map_top, ← htop]
      exact Subgroup.map_le_iff_le_comap.mpr le_rfl
    have hlocal := FinitePlace.finrank_eq_one_of_finrank_prime hp v hfull w
    exact Nat.eq_one_of_mul_eq_one_right (hdegree ▸ hlocal)
  · have hfdiv : f ∣ Module.finrank K L :=
      (show f ∣ e * f from ⟨e, by simp [Nat.mul_comm]⟩).trans hdiv
    have hfeq : f = Module.finrank K L :=
      (hp.eq_one_or_self_of_dvd f hfdiv).resolve_left hf
    have hprod : e * f = Module.finrank K L := by
      rcases hp.eq_one_or_self_of_dvd (e * f) hdiv with h | h
      · have : f = 1 := Nat.eq_one_of_mul_eq_one_left h
        exact (hf this).elim
      · exact h
    exact (Nat.mul_eq_right (b := Module.finrank K L) hp.ne_zero).mp
      (by simpa [hfeq] using hprod)
private theorem map_comap_localNorm_le_range_norm [IsAbelianGalois K L]
    (E : IntermediateField K L) (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {H : Subgroup (v.adicCompletion K)ˣ}
    (hH : H.map (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range) :
    (H.comap (FinitePlace.localNorm v w)).map
        (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 E) E w) ≤
      (IdeleClassGroup.norm (K := E) (L := L)).range := by
  rintro y ⟨x, hx, rfl⟩
  apply comap_norm_range_norm_le E
  change IdeleClassGroup.norm (K := K) (L := E) _ ∈
    (IdeleClassGroup.norm (K := K) (L := L)).range
  rw [IdeleClassGroup.norm_ofAdicCompletion v w]
  exact hH ⟨FinitePlace.localNorm v w x, hx, rfl⟩
private theorem FinitePlace.ramificationIdx_eq_one_of_prime_tower
    [IsAbelianGalois K L] (E : IntermediateField K L)
    (hp : (Module.finrank E L).Prime) (v : HeightOneSpectrum (𝓞 K))
    (u : HeightOneSpectrum (𝓞 E)) [u.asIdeal.LiesOver v.asIdeal]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver u.asIdeal]
    (hv : (FinitePlace.unitGroup v).map
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (hbase : u.asIdeal.ramificationIdx (𝓞 K) = 1) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hunit : (FinitePlace.unitGroup v).comap (FinitePlace.localNorm v u) =
      FinitePlace.unitGroup u := by
    ext x
    exact FinitePlace.localNorm_mem_unitGroup_iff v u
  have hvL : (FinitePlace.unitGroup u).map
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 E) E u) ≤
      (IdeleClassGroup.norm (K := E) (L := L)).range := by
    rw [← hunit]
    exact map_comap_localNorm_le_range_norm E v u hv
  have htop := FinitePlace.ramificationIdx_eq_one_of_finrank_prime hp u hvL w
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) (S := 𝓞 E) (T := 𝓞 L)
    (q := u.asIdeal) (r := w.asIdeal), hbase, htop, one_mul]
theorem FinitePlace.ramificationIdx_eq_one_of_map_le_range_norm [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hv : (FinitePlace.unitGroup v).map (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  classical
  apply (IsAbelianGalois.induction_finrank_prime (K := K)
    (P := fun F [Field F] [Algebra K F] [FiniteDimensional K F] =>
      letI : NumberField F := NumberField.of_module_finite K F
      ∀ (v : HeightOneSpectrum (𝓞 K)),
        (FinitePlace.unitGroup v).map
          (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
            (IdeleClassGroup.norm (K := K) (L := F)).range →
        ∀ (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal],
          w.asIdeal.ramificationIdx (𝓞 K) = 1)
    ?_ ?_ L) v hv w
  · intro F _ _ _ _
    refine (letI : NumberField F := NumberField.of_module_finite K F; ?_)
    intro hone v _ w _
    have hlocal : Module.finrank (v.adicCompletion K) (w.adicCompletion F) = 1 :=
      Nat.eq_one_of_dvd_one (by
        simpa only [hone] using FinitePlace.finrank_dvd_finrank v w)
    have hdegree := FinitePlace.finrank_eq_ramificationIdx_mul_inertiaDeg v w
    rw [hlocal] at hdegree
    exact Nat.eq_one_of_mul_eq_one_right hdegree.symm
  · intro F _ _ _ _
    refine (letI : NumberField F := NumberField.of_module_finite K F; ?_)
    intro E hp ih v hv w _
    let u : HeightOneSpectrum (𝓞 E) := FinitePlace.below (K := E) w
    have hu : u.asIdeal.LiesOver v.asIdeal :=
      FinitePlace.liesOver_below_of_liesOver (L := E) v w
    have hvE : (FinitePlace.unitGroup v).map
        (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
        (IdeleClassGroup.norm (K := K) (L := E)).range :=
      hv.trans (IdeleClassGroup.range_norm_le_of_algHom E.val)
    have hbase : u.asIdeal.ramificationIdx (𝓞 K) = 1 := ih v hvE u
    exact FinitePlace.ramificationIdx_eq_one_of_prime_tower E hp v u w hv hbase
end SIC
end
end

section
noncomputable section
namespace SIC
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.LiesOverCompat SIC.InfinitePlace
universe u
variable {K : Type u} [Field K] [NumberField K]
theorem awayUnitSubgroup_le_rayIdeleSubgroup (P : Set (InfinitePlace K))
    (m : Ideal (𝓞 K)) :
    IdeleGroup.awayUnitSubgroup (FinitePlace.modulusSupport m) ≤
      IdeleGroup.raySubgroup P m := by
  intro x hx
  obtain ⟨hinf, hsupport, hunit⟩ :=
    (IdeleGroup.mem_awayUnitSubgroup (FinitePlace.modulusSupport m) x).mp hx
  apply (IdeleGroup.mem_raySubgroup_iff P m x).mpr
  constructor
  · intro w
    rw [hinf w]
    exact (InfinitePlace.rayUnitGroup P w).one_mem
  · intro v
    by_cases hv : v ∈ FinitePlace.modulusSupport m
    · rw [hsupport v hv]
      exact (FinitePlace.rayUnitGroup m v).one_mem
    · rw [FinitePlace.rayUnitGroup_eq_of_exponent_eq_zero
        (by simpa using (FinitePlace.mem_modulusSupport).not.mp hv)]
      exact hunit v hv
private theorem map_unitGroup_le_rayIdeleClassSubgroup (P : Set (InfinitePlace K))
    (m : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) (hv : IsCoprime v.asIdeal m) :
    (FinitePlace.unitGroup v).map (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) ≤
      IdeleClassGroup.raySubgroup P m := by
  rintro c ⟨x, hx, rfl⟩
  change (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x :
    NumberField.IdeleClassGroup (𝓞 K) K) ∈ _
  apply (IdeleClassGroup.mem_raySubgroup_iff P m _).mpr
  refine ⟨NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x, ?_, rfl⟩
  apply (IdeleGroup.mem_raySubgroup_iff P m _).mpr
  constructor
  · intro w
    rw [IdeleGroup.infiniteComponent_ofAdicCompletion]
    exact (InfinitePlace.rayUnitGroup P w).one_mem
  · intro w
    by_cases hw : w = v
    · subst w
      rw [IdeleGroup.finiteComponent_ofAdicCompletion_self,
        FinitePlace.rayUnitGroup_eq_of_exponent_eq_zero
          (FinitePlace.modulusExponent_eq_zero_of_isCoprime v hv)]
      exact hx
    · rw [IdeleGroup.finiteComponent_ofAdicCompletion_of_ne K v w hw]
      exact (FinitePlace.rayUnitGroup m w).one_mem
theorem rayNorm_ramificationIdx_one (P : Set (InfinitePlace K))
    (m : Ideal (𝓞 K)) {H : Type*} [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup P m)
    (v : HeightOneSpectrum (𝓞 K)) (hv : IsCoprime v.asIdeal m)
    (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  apply FinitePlace.ramificationIdx_eq_one_of_map_le_range_norm v
    (by simpa only [hU] using map_unitGroup_le_rayIdeleClassSubgroup P m v hv) w
theorem rayNorm_notMem_ramifiedSet (P : Set (InfinitePlace K))
    (m : Ideal (𝓞 K)) {H : Type*} [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup P m)
    (I : RayIdeal K m) (hI : I.1.IsPrime) :
    (⟨I.1, hI, RayIdeal.ne_bot I⟩ : HeightOneSpectrum (𝓞 K)) ∉
      FinitePlace.ramifiedSet K H := by
  intro hv
  obtain ⟨w, hbelow, hram⟩ := FinitePlace.mem_ramifiedSet.mp hv
  let v : HeightOneSpectrum (𝓞 K) := ⟨I.1, hI, RayIdeal.ne_bot I⟩
  have : w.asIdeal.LiesOver v.asIdeal :=
    ⟨congrArg HeightOneSpectrum.asIdeal hbelow.symm⟩
  exact hram (rayNorm_ramificationIdx_one P m hU v (RayIdeal.isCoprime I) w)
end SIC
end
end

section
noncomputable section
namespace SIC
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
universe u
variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
def HasSignedRayGenerator (m : Ideal (𝓞 K)) (ε : InfinitePlace K → ℤˣ) (I : Ideal (𝓞 K)) :
    Prop :=
  ∃ α : 𝓞 K, I = Ideal.span {α} ∧ α - 1 ∈ m ∧
    ∀ w : InfinitePlace K, 0 < (ε w : ℝ) * realEmbeddingAt K w (α : K)
def signIdele (ε : InfinitePlace K → ℤˣ) : NumberField.IdeleGroup (𝓞 K) K :=
  ∏ w, NumberField.IdeleGroup.ofCompletion (𝓞 K) K w
    (Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w))
def signIdeleClass (ε : InfinitePlace K → ℤˣ) : NumberField.IdeleClassGroup (𝓞 K) K :=
  (signIdele ε : NumberField.IdeleClassGroup (𝓞 K) K)
omit [NumberField.IsTotallyReal K] in
theorem signIdeleClass_mul (s t : InfinitePlace K → ℤˣ) :
    signIdeleClass (s * t) = signIdeleClass s * signIdeleClass t := by
  have hid : signIdele (s * t) = signIdele s * signIdele t := by
    classical
    simp only [signIdele, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  change (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) (signIdele (s * t)) = _
  rw [hid, map_mul]
  rfl
omit [NumberField.IsTotallyReal K] in
private theorem signIdele_finiteComponent (ε : InfinitePlace K → ℤˣ)
    (v : HeightOneSpectrum (𝓞 K)) : IdeleGroup.finiteComponent K v (signIdele ε) = 1 := by
  rw [signIdele, map_prod]
  simp only [IdeleGroup.finiteComponent_ofCompletion, Finset.prod_const_one]
omit [NumberField.IsTotallyReal K] in
private theorem signIdele_infiniteComponent (ε : InfinitePlace K → ℤˣ)
    (w : InfinitePlace K) : IdeleGroup.infiniteComponent K w (signIdele ε) =
      Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w) := by
  classical
  rw [signIdele, map_prod]
  rw [Finset.prod_eq_single w]
  · exact IdeleGroup.infiniteComponent_ofCompletion_self K w _
  · intro v _ hv
    exact IdeleGroup.infiniteComponent_ofCompletion_of_ne K w v (Ne.symm hv) _
  · simp
omit [NumberField.IsTotallyReal K] in
private theorem signIdele_toFractionalIdeal (ε : InfinitePlace K → ℤˣ) :
    IdeleGroup.toFractionalIdeal (signIdele ε) = 1 := by
  apply (IdeleGroup.toFractionalIdeal_eq_one_iff _).mpr
  intro v
  rw [signIdele_finiteComponent]
  simp
omit [NumberField K] in
private theorem InfinitePlace.real_sign (w : InfinitePlace K) (e : ℤˣ) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (NumberField.IsTotallyReal.isReal w)
      ((Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) e :
        w.Completionˣ) : w.Completion) = (e : ℝ) := by
  change (InfinitePlace.Completion.extensionEmbeddingOfIsReal
    (NumberField.IsTotallyReal.isReal w)) ((e : ℤ) : w.Completion) = ((e : ℤ) : ℝ)
  exact map_intCast _ _
private theorem InfinitePlace.unitEmbedding_mul_sign_positive_iff
    (w : InfinitePlace K) (e : ℤˣ) (c : Kˣ) :
    Units.map (algebraMap K w.Completion) c *
        Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) e ∈
      InfinitePlace.positiveUnitGroup w ↔
        0 < (e : ℝ) * realEmbeddingAt K w (c : K) := by
  let hw := NumberField.IsTotallyReal.isReal w
  have hval : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (((Units.map (algebraMap K w.Completion) c) *
        Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) e :
          w.Completionˣ) : w.Completion) =
      (e : ℝ) * realEmbeddingAt K w (c : K) := by
    rw [Units.val_mul, map_mul, InfinitePlace.extensionEmbeddingOfIsReal_units_map,
      InfinitePlace.real_sign, mul_comm]
  rw [InfinitePlace.mem_positiveUnitGroup_iff]
  exact ⟨fun h ↦ hval ▸ h hw, fun h _ ↦ hval.symm ▸ h⟩
omit [NumberField.IsTotallyReal K] in
theorem signIdeleClass_sq_mem (ε : InfinitePlace K → ℤˣ) (m : Ideal (𝓞 K)) :
    signIdeleClass ε ^ 2 ∈ IdeleClassGroup.raySubgroup Set.univ m := by
  have hs : signIdele ε ^ 2 = 1 := by
    change (∏ w, NumberField.IdeleGroup.ofCompletion (𝓞 K) K w
      (Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w))) ^ 2 = 1
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro w _
    change (NumberField.IdeleGroup.ofCompletion (𝓞 K) K w
      (Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w))) ^ 2 = 1
    rw [← map_pow, ← map_pow, Int.units_sq, map_one, map_one]
  change (signIdele ε : NumberField.IdeleClassGroup (𝓞 K) K) ^ 2 ∈ _
  rw [← QuotientGroup.mk_pow, hs, QuotientGroup.mk_one]
  exact (IdeleClassGroup.raySubgroup Set.univ m).one_mem
omit [NumberField K] in
private theorem InfinitePlace.positiveUnitGroup_finiteIndex (w : InfinitePlace K) :
    (InfinitePlace.positiveUnitGroup w).FiniteIndex := by
  let hw := NumberField.IsTotallyReal.isReal w
  have hreal : (Units.posSubgroup ℝ).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Units.index_posSubgroup]
    decide
  let f : w.Completionˣ →* ℝˣ :=
    Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).toMonoidHom
  have heq : InfinitePlace.positiveUnitGroup w =
      (Units.posSubgroup ℝ).comap f := by
    ext x
    simp only [InfinitePlace.mem_positiveUnitGroup_iff, Subgroup.mem_comap,
      Units.mem_posSubgroup]
    exact ⟨fun h ↦ h hw, fun h _ ↦ h⟩
  rw [heq]
  let : (Units.posSubgroup ℝ).FiniteIndex := hreal
  infer_instance
private theorem IdeleGroup.raySubgroup_univ_isFiniteRelIndex
    (v : InfinitePlace K) (m : Ideal (𝓞 K)) :
    (IdeleGroup.raySubgroup (Set.univ : Set (InfinitePlace K)) m).IsFiniteRelIndex
      (IdeleGroup.raySubgroup (InfinitePlace.raySupport v) m) := by
  let V := IdeleGroup.raySubgroup (InfinitePlace.raySupport v) m
  let f : V →* v.Completionˣ :=
    (IdeleGroup.infiniteComponent K v).comp V.subtype
  have heq : (IdeleGroup.raySubgroup Set.univ m).subgroupOf V =
      (InfinitePlace.positiveUnitGroup v).comap f := by
    ext x
    constructor
    · intro hx
      change (IdeleGroup.infiniteComponent K v) (x : NumberField.IdeleGroup (𝓞 K) K) ∈
        InfinitePlace.positiveUnitGroup v
      simpa only [InfinitePlace.rayUnitGroup_univ] using
        ((IdeleGroup.mem_raySubgroup_iff Set.univ m x).mp hx).1 v
    · intro hx
      apply (IdeleGroup.mem_raySubgroup_iff Set.univ m x).mpr
      refine ⟨?_, ((IdeleGroup.mem_raySubgroup_iff _ m x).mp x.property).2⟩
      intro w
      rw [InfinitePlace.rayUnitGroup_univ]
      by_cases hw : w = v
      · subst w
        exact hx
      · have h := ((IdeleGroup.mem_raySubgroup_iff _ m x).mp x.property).1 w
        simpa [InfinitePlace.raySupport, hw] using h
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, heq]
  have hpositive := InfinitePlace.positiveUnitGroup_finiteIndex v
  let : (InfinitePlace.positiveUnitGroup v).FiniteIndex := hpositive
  infer_instance
theorem IdeleClassGroup.raySubgroup_univ_finiteIndex (F : RealQuadraticFieldData K)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    (IdeleClassGroup.raySubgroup (Set.univ : Set (InfinitePlace K)) m).FiniteIndex := by
  let q := QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
  have hrel := (IdeleGroup.raySubgroup_univ_isFiniteRelIndex F.place m).map q
  change (IdeleClassGroup.raySubgroup Set.univ m).IsFiniteRelIndex
    (IdeleClassGroup.raySubgroup (InfinitePlace.raySupport F.place) m) at hrel
  have hselected := IdeleClassGroup.raySubgroup_finiteIndex F hm
  exact Subgroup.isFiniteRelIndex_top_iff.mp
    (hrel.trans (Subgroup.isFiniteRelIndex_top_iff.mpr hselected))
theorem exists_narrowRayClassField (F : RealQuadraticFieldData K) {m : Ideal (𝓞 K)}
    (hm : m ≠ ⊥) :
    ∃ (H : IntermediateField K (AlgebraicClosure K)) (_ : NumberField H), IsAbelianGalois K H ∧
      (IdeleClassGroup.norm (K := K) (L := H)).range =
        IdeleClassGroup.raySubgroup Set.univ m := by
  let U := IdeleClassGroup.raySubgroup Set.univ m
  have : U.FiniteIndex := IdeleClassGroup.raySubgroup_univ_finiteIndex F hm
  have hS : IdeleGroup.awayUnitSubgroup (FinitePlace.modulusSupport m) ≤
      U.comap (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) :=
    (awayUnitSubgroup_le_rayIdeleSubgroup Set.univ m).trans
      (Subgroup.le_comap_map _ _)
  exact exists_intermediateField_range_norm_eq U (FinitePlace.modulusSupport m) hS
omit [NumberField.IsTotallyReal K] in
private theorem integral_generator_of_ray_idele_relation {m : Ideal (𝓞 K)}
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (π : (v.adicCompletion K)ˣ)
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (u : NumberField.IdeleGroup (𝓞 K) K) (hu : u ∈ IdeleGroup.raySubgroup Set.univ m)
    (c : Kˣ) (hrel : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c =
      u⁻¹ * (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
        (signIdele ε)⁻¹)) :
    ∃ α : 𝓞 K, v.asIdeal = Ideal.span {α} ∧ (c : K) = (α : K) := by
  have huideal : IdeleGroup.toFractionalIdeal u = 1 :=
    ((IdeleGroup.finite_ray_iff_congruent_and_ideal m u).mp
      ((IdeleGroup.mem_raySubgroup_iff Set.univ m u).mp hu).2).2
  have hprincipal : IdeleGroup.toFractionalIdeal
      (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c) =
        IdeleGroup.toFractionalIdeal
          (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π) := by
    rw [hrel]
    simp only [map_mul, map_inv, huideal, signIdele_toFractionalIdeal, inv_one,
      one_mul, mul_one]
  have hfrac : FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) =
      ((v.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := congrArg (fun z : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
      (z : FractionalIdeal (𝓞 K)⁰ K)) hprincipal
    simpa only [IdeleGroup.coe_toFractionalIdeal_unitEmbedding,
      IdeleGroup.coe_toFractionalIdeal_ofAdicCompletion_uniformizer v π hπ] using h
  have hc_mem : (c : K) ∈
      ((v.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hfrac]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨α, _, hα⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hc_mem
  refine ⟨α, ?_, hα.symm⟩
  apply FractionalIdeal.coeIdeal_injective (K := K)
  calc
    ((v.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) := hfrac.symm
    _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) := by rw [← hα]
    _ = ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.coeIdeal_span_singleton α).symm
private theorem signed_sign_of_ray_idele_relation {m : Ideal (𝓞 K)}
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (π : (v.adicCompletion K)ˣ)
    (u : NumberField.IdeleGroup (𝓞 K) K) (hu : u ∈ IdeleGroup.raySubgroup Set.univ m)
    (c : Kˣ) (hrel : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c =
      u⁻¹ * (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
        (signIdele ε)⁻¹)) (w : InfinitePlace K) :
    0 < (ε w : ℝ) * realEmbeddingAt K w (c : K) := by
  have huinf : IdeleGroup.infiniteComponent K w u ∈
      InfinitePlace.positiveUnitGroup w := by
    simpa only [InfinitePlace.rayUnitGroup_univ] using
      ((IdeleGroup.mem_raySubgroup_iff Set.univ m u).mp hu).1 w
  have hcomponent : Units.map (algebraMap K w.Completion) c *
      Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w) =
      (IdeleGroup.infiniteComponent K w u)⁻¹ := by
    have h := congrArg (IdeleGroup.infiniteComponent K w) hrel
    simp only [IdeleGroup.infiniteComponent_unitEmbedding, map_mul, map_inv,
      IdeleGroup.infiniteComponent_ofAdicCompletion,
      signIdele_infiniteComponent, one_mul] at h
    calc
      _ = ((IdeleGroup.infiniteComponent K w u)⁻¹ *
          (Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w))⁻¹) *
            Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w) := by
              rw [h]
      _ = _ := by group
  exact (InfinitePlace.unitEmbedding_mul_sign_positive_iff w (ε w) c).mp
    (hcomponent ▸ (InfinitePlace.positiveUnitGroup w).inv_mem huinf)
omit [NumberField.IsTotallyReal K] in
private theorem modulus_prime_ne_coprime_prime {m : Ideal (𝓞 K)}
    {v q : HeightOneSpectrum (𝓞 K)} (hv : IsCoprime v.asIdeal m)
    (hq : FinitePlace.modulusExponent m q ≠ 0) : q ≠ v := by
  intro h
  subst q
  exact hq (FinitePlace.modulusExponent_eq_zero_of_isCoprime v hv)
private theorem signedGenerator_of_ray_idele_relation {m : Ideal (𝓞 K)}
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsCoprime v.asIdeal m) (π : (v.adicCompletion K)ˣ)
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (u : NumberField.IdeleGroup (𝓞 K) K) (hu : u ∈ IdeleGroup.raySubgroup Set.univ m)
    (c : Kˣ) (hrel : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c =
      u⁻¹ * (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
        (signIdele ε)⁻¹)) : HasSignedRayGenerator m ε v.asIdeal := by
  have hm : m ≠ ⊥ := by
    intro h
    have htop : v.asIdeal = ⊤ := by
      simpa [h] using (Ideal.isCoprime_iff_sup_eq.mp hv)
    exact v.isPrime.ne_top htop
  obtain ⟨α, hideal, hcα⟩ :=
    integral_generator_of_ray_idele_relation ε π hπ u hu c hrel
  have hfin (q : HeightOneSpectrum (𝓞 K)) (hq : FinitePlace.modulusExponent m q ≠ 0) :
      Units.map (algebraMap K (q.adicCompletion K)) c ∈ FinitePlace.rayUnitGroup m q := by
    have hqv : q ≠ v := modulus_prime_ne_coprime_prime hv hq
    have hcomponent : Units.map (algebraMap K (q.adicCompletion K)) c =
        (IdeleGroup.finiteComponent K q u)⁻¹ := by
      have h := congrArg (IdeleGroup.finiteComponent K q) hrel
      simpa only [IdeleGroup.finiteComponent_unitEmbedding, map_mul, map_inv,
        IdeleGroup.finiteComponent_ofAdicCompletion_of_ne K v q hqv,
        signIdele_finiteComponent, inv_one, mul_one] using h
    rw [hcomponent]
    exact (FinitePlace.rayUnitGroup m q).inv_mem
      (((IdeleGroup.mem_raySubgroup_iff Set.univ m u).mp hu).2 q)
  refine ⟨α, hideal,
    FinitePlace.sub_mem_of_units_map_mem_rayUnitGroup hm (by simpa using hcα) hfin, ?_⟩
  intro w
  simpa only [hcα] using signed_sign_of_ray_idele_relation ε π u hu c hrel w
omit [NumberField.IsTotallyReal K] in
private theorem signedGenerator_idele_finiteComponent {m : Ideal (𝓞 K)}
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsCoprime v.asIdeal m) (π : (v.adicCompletion K)ˣ)
    {α : 𝓞 K} (hcong : α - 1 ∈ m) (c : Kˣ) (hcα : (c : K) = (α : K))
    (q : HeightOneSpectrum (𝓞 K)) (hq : FinitePlace.modulusExponent m q ≠ 0) :
    IdeleGroup.finiteComponent K q
      ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ *
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
          (signIdele ε)⁻¹)) ∈ FinitePlace.rayUnitGroup m q := by
  have hqv : q ≠ v := modulus_prime_ne_coprime_prime hv hq
  have hcfin : Units.map (algebraMap K (q.adicCompletion K)) c ∈
      FinitePlace.rayUnitGroup m q :=
    FinitePlace.units_map_mem_rayUnitGroup_of_sub_one_mem hcα hcong hq
  have hcomponent : IdeleGroup.finiteComponent K q
      ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ *
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
          (signIdele ε)⁻¹)) =
        (Units.map (algebraMap K (q.adicCompletion K)) c)⁻¹ := by
    simp only [map_mul, map_inv, IdeleGroup.finiteComponent_unitEmbedding,
      IdeleGroup.finiteComponent_ofAdicCompletion_of_ne K v q hqv,
      signIdele_finiteComponent, inv_one, mul_one]
  rw [hcomponent]
  exact (FinitePlace.rayUnitGroup m q).inv_mem hcfin
private theorem signedGenerator_idele_infiniteComponent
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (π : (v.adicCompletion K)ˣ) {α : 𝓞 K}
    (hpos : ∀ w : InfinitePlace K, 0 < (ε w : ℝ) * realEmbeddingAt K w (α : K))
    (c : Kˣ) (hcα : (c : K) = (α : K)) (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent K w
      ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ *
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
          (signIdele ε)⁻¹)) ∈ InfinitePlace.rayUnitGroup Set.univ w := by
  have hcpos : Units.map (algebraMap K w.Completion) c *
      Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w) ∈
        InfinitePlace.positiveUnitGroup w :=
    (InfinitePlace.unitEmbedding_mul_sign_positive_iff w (ε w) c).mpr
      (by simpa only [hcα] using hpos w)
  have hcomponent : IdeleGroup.infiniteComponent K w
      ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ *
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
          (signIdele ε)⁻¹)) =
        (Units.map (algebraMap K w.Completion) c *
          Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w))⁻¹ := by
    simp only [map_mul, map_inv, IdeleGroup.infiniteComponent_unitEmbedding,
      IdeleGroup.infiniteComponent_ofAdicCompletion, signIdele_infiniteComponent,
      one_mul, mul_inv_rev]
    exact mul_comm _ _
  rw [InfinitePlace.rayUnitGroup_univ, hcomponent]
  exact (InfinitePlace.positiveUnitGroup w).inv_mem hcpos
private theorem signedGenerator_idele_mem_raySubgroup {m : Ideal (𝓞 K)}
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsCoprime v.asIdeal m) (π : (v.adicCompletion K)ˣ)
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (α : 𝓞 K) (hgen : v.asIdeal = Ideal.span {α}) (hcong : α - 1 ∈ m)
    (hpos : ∀ w : InfinitePlace K, 0 < (ε w : ℝ) * realEmbeddingAt K w (α : K))
    (c : Kˣ) (hcα : (c : K) = (α : K)) :
    (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ *
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π * (signIdele ε)⁻¹) ∈
        IdeleGroup.raySubgroup Set.univ m := by
  let p := NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π
  let s := signIdele ε
  let u := (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ * (p * s⁻¹)
  have hprincipal : IdeleGroup.toFractionalIdeal
      (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c) =
        IdeleGroup.toFractionalIdeal p := by
    apply Units.ext
    simp only [p, IdeleGroup.coe_toFractionalIdeal_unitEmbedding,
      IdeleGroup.coe_toFractionalIdeal_ofAdicCompletion_uniformizer v π hπ,
      hcα, FractionalIdeal.coeIdeal_span_singleton, hgen]
  have huideal : IdeleGroup.toFractionalIdeal u = 1 := by
    simp only [u, map_mul, map_inv, hprincipal]
    simp only [s, signIdele_toFractionalIdeal, inv_one, mul_one, inv_mul_cancel]
  change u ∈ IdeleGroup.raySubgroup Set.univ m
  apply (IdeleGroup.mem_raySubgroup_iff Set.univ m u).mpr
  refine ⟨fun w => signedGenerator_idele_infiniteComponent ε π hpos c hcα w, ?_⟩
  exact (IdeleGroup.finite_ray_iff_congruent_and_ideal m u).mpr
    ⟨fun q hq => signedGenerator_idele_finiteComponent ε hv π hcong c hcα q hq, huideal⟩
private theorem ray_idele_relation_of_signedGenerator {m : Ideal (𝓞 K)}
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsCoprime v.asIdeal m) (π : (v.adicCompletion K)ˣ)
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (h : HasSignedRayGenerator m ε v.asIdeal) :
    ∃ u ∈ IdeleGroup.raySubgroup Set.univ m,
      (u : NumberField.IdeleClassGroup (𝓞 K) K) =
        ((NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π *
          (signIdele ε)⁻¹ : NumberField.IdeleGroup (𝓞 K) K) :
            NumberField.IdeleClassGroup (𝓞 K) K) := by
  obtain ⟨α, hgen, hcong, hpos⟩ := h
  have hα0 : α ≠ 0 := by
    intro h
    have hbot : v.asIdeal = ⊥ := by simpa [h] using hgen
    exact v.ne_bot hbot
  let c : Kˣ := Units.mk0 (α : K) (RingOfIntegers.coe_ne_zero_iff.mpr hα0)
  have hcα : (c : K) = (α : K) := rfl
  let p := NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π
  let s := signIdele ε
  let u := (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c)⁻¹ * (p * s⁻¹)
  have huray : u ∈ IdeleGroup.raySubgroup Set.univ m :=
    signedGenerator_idele_mem_raySubgroup ε hv π hπ α hgen hcong hpos c hcα
  refine ⟨u, huray, ?_⟩
  change (u : NumberField.IdeleClassGroup (𝓞 K) K) =
    ((p * s⁻¹ : NumberField.IdeleGroup (𝓞 K) K) : NumberField.IdeleClassGroup (𝓞 K) K)
  simp only [u, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    IdeleClassGroup.coe_unitEmbedding, inv_one]
  change (1 : NumberField.IdeleClassGroup (𝓞 K) K) *
      ((p : NumberField.IdeleClassGroup (𝓞 K) K) *
        (s : NumberField.IdeleClassGroup (𝓞 K) K)⁻¹) =
      ((p : NumberField.IdeleClassGroup (𝓞 K) K) *
        (s : NumberField.IdeleClassGroup (𝓞 K) K)⁻¹)
  exact one_mul ((p : NumberField.IdeleClassGroup (𝓞 K) K) *
    (s : NumberField.IdeleClassGroup (𝓞 K) K)⁻¹)
private theorem uniformizer_mul_sign_inv_mem_raySubgroup_iff
    {m : Ideal (𝓞 K)} (ε : InfinitePlace K → ℤˣ)
    {v : HeightOneSpectrum (𝓞 K)} (hv : IsCoprime v.asIdeal m)
    (π : (v.adicCompletion K)ˣ)
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π *
      (signIdeleClass ε)⁻¹ ∈ IdeleClassGroup.raySubgroup Set.univ m ↔
        HasSignedRayGenerator m ε v.asIdeal := by
  let p := NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v π
  let s := signIdele ε
  have hclass : (p * s⁻¹ : NumberField.IdeleGroup (𝓞 K) K) =
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π) *
        (signIdeleClass ε)⁻¹ := by
    rfl
  constructor
  · intro h
    obtain ⟨u, hu, huclass⟩ :=
      (IdeleClassGroup.mem_raySubgroup_iff Set.univ m _).mp (hclass ▸ h)
    have hp : u⁻¹ * (p * s⁻¹) ∈
        NumberField.IdeleGroup.principalSubgroup (𝓞 K) K :=
      QuotientGroup.eq.mp huclass
    obtain ⟨c, hc⟩ := hp
    exact signedGenerator_of_ray_idele_relation ε hv π hπ u hu c hc
  · intro h
    obtain ⟨u, hu, huclass⟩ := ray_idele_relation_of_signedGenerator ε hv π hπ h
    apply (IdeleClassGroup.mem_raySubgroup_iff Set.univ m _).mpr
    exact ⟨u, hu, huclass.trans hclass⟩
theorem isFrobeniusAt_globalArtin_signIdeleClass_iff {H : Type*} [Field H] [NumberField H]
    [Algebra K H] [IsAbelianGalois K H] {m : Ideal (𝓞 K)}
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ m)
    (ε : InfinitePlace K → ℤˣ) {v : HeightOneSpectrum (𝓞 K)} (hv : IsCoprime v.asIdeal m)
    (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] :
    IsFrobeniusAt K H (globalArtin H (signIdeleClass ε)) v.asIdeal w.asIdeal ↔
      HasSignedRayGenerator m ε v.asIdeal := by
  have hunr : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    rayNorm_ramificationIdx_one Set.univ m hU v hv w
  let I : RayIdeal K m := ⟨v.asIdeal, v.ne_bot, hv⟩
  have hnot : v ∉ FinitePlace.ramifiedSet K H := by
    simpa only [I] using rayNorm_notMem_ramifiedSet Set.univ m hU I v.isPrime
  obtain ⟨π, hπ⟩ := FinitePlace.exists_valued_eq_exp_neg_one v
  have hFrob : globalArtin H
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π) = frobeniusAt H v :=
    globalArtin_ofAdicCompletion v hnot π hπ
  constructor
  · intro h
    have heq := hFrob.trans (h.eq_frobeniusAt hunr).symm
    have hker : NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π *
        (signIdeleClass ε)⁻¹ ∈ (globalArtin H).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
    rw [ker_globalArtin (K := K) (L := H), hU] at hker
    exact (uniformizer_mul_sign_inv_mem_raySubgroup_iff ε hv π hπ).mp hker
  · intro h
    have hker := (uniformizer_mul_sign_inv_mem_raySubgroup_iff ε hv π hπ).mpr h
    rw [← hU, ← ker_globalArtin (K := K) (L := H), MonoidHom.mem_ker,
      map_mul, map_inv] at hker
    have heq : globalArtin H (signIdeleClass ε) = frobeniusAt H v := by
      rw [← (mul_inv_eq_one.mp hker), hFrob]
    rw [heq]
    exact isFrobeniusAt_frobeniusAt v w.asIdeal
theorem isFrobeniusAt_one_iff_hasSignedRayGenerator {H : Type*} [Field H] [NumberField H]
    [Algebra K H] [IsAbelianGalois K H] {m : Ideal (𝓞 K)}
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ m)
    {v : HeightOneSpectrum (𝓞 K)} (hv : IsCoprime v.asIdeal m)
    (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] :
    IsFrobeniusAt K H 1 v.asIdeal w.asIdeal ↔ HasSignedRayGenerator m 1 v.asIdeal := by
  have hsign : signIdeleClass (1 : InfinitePlace K → ℤˣ) = 1 := by
    simp [signIdeleClass, signIdele]
  simpa only [hsign, map_one] using
    (isFrobeniusAt_globalArtin_signIdeleClass_iff hU
      (1 : InfinitePlace K → ℤˣ) hv w)
end SIC
end
end

section
namespace SIC
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Ideal NumberField.InfinitePlace NumberField.Units nonZeroDivisors
open Filter Finset Asymptotics
open scoped Topology
variable (K : Type*) [Field K] [NumberField K]
private theorem norm_count_lseries {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  let f : ℕ → ℝ := fun n ↦ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hlim : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      atTop
      (𝓝 ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
        classNumber K) / (torsionOrder K * Real.sqrt |discr K|))) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa [f] using hlim)
  exact LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ ↦ Nat.cast_nonneg _)
    zero_le_one (by simpa using hs)
private theorem norm_count_term {s : ℝ} (hs : 1 < s) (n : ℕ) :
    LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
      (s : ℂ) n =
      (((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) *
        (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term_zero, Real.zero_rpow (by linarith : -s ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ)),
      Complex.ofReal_neg, Complex.ofReal_natCast]
private theorem norm_fiber_sum (s : ℝ) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (Ideal.absNorm I.1 : ℝ) ^ (-s)) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
  simp only [show ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
    (Ideal.absNorm I.1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) from fun I ↦ by rw [I.property]]
  simp
private theorem norm_count_real_summable {s : ℝ} (hs : 1 < s) : Summable (fun n : ℕ ↦
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s)) := by
  apply Complex.summable_ofReal.mp
  exact (norm_count_lseries K hs).congr (norm_count_term K hs)
theorem summable_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  let g : Ideal (𝓞 K) → ℝ := fun I ↦ (Ideal.absNorm I : ℝ) ^ (-s)
  have hpart : Summable g ↔
      (∀ n : ℕ, Summable fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ↦ g I.1) ∧
      Summable (fun n : ℕ ↦ ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, g I.1) := by
    refine summable_partition (s := fun n => {I : Ideal (𝓞 K) | Ideal.absNorm I = n}) ?_ ?_
    · intro I; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · intro I
      exact ⟨Ideal.absNorm I, rfl, fun n hn ↦ hn.symm⟩
  apply hpart.mpr
  constructor
  · intro n
    exact (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).summable g
  · exact (norm_count_real_summable K hs).congr (fun n ↦ (norm_fiber_sum K s n).symm)
theorem summable_absNorm_rpow_heightOneSpectrum {s : ℝ} (hs : 1 < s) :
    Summable fun p : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  simpa only [Function.comp_def] using
    (summable_absNorm_rpow K hs).comp_injective HeightOneSpectrum.asIdeal_injective
theorem dedekindZeta_ofReal {s : ℝ} (hs : 1 < s) :
    dedekindZeta K s = ((∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ) := by
  have hsum := summable_absNorm_rpow K hs
  have hfib := hsum.hasSum.tsum_fiberwise Ideal.absNorm
  calc
    dedekindZeta K s =
        ∑' n : ℕ, (((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) *
          (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
      unfold dedekindZeta LSeries
      exact tsum_congr (norm_count_term K hs)
    _ = (((∑' n : ℕ, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) *
          (n : ℝ) ^ (-s)) : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
    _ = ((∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ) := by
      congr 1
      rw [← hfib.tsum_eq]
      exact tsum_congr (fun n ↦ (norm_fiber_sum K s n).symm)
variable {P : Type*}
private def supported (F : Finset P) : Set (Multiset P) :=
  {m | ∀ p ∈ m, p ∈ F}
private def splitAt [DecidableEq P] (F : Finset P) (p : P) (hp : p ∉ F) :
    supported (insert p F) ≃ ℕ × supported F where
  toFun m := (m.1.count p, ⟨m.1.filter (p ≠ ·), by
    intro q hq
    obtain ⟨hm, hne⟩ := Multiset.mem_filter.mp hq
    exact (Finset.mem_insert.mp (m.2 q hm)).resolve_left (fun h => hne h.symm)⟩)
  invFun x := ⟨Multiset.replicate x.1 p + x.2.1, by
    intro q hq
    obtain hq | hq := Multiset.mem_add.mp hq
    · have : q = p := (Multiset.mem_replicate.mp hq).2
      simp [this]
    · exact Finset.mem_insert_of_mem (x.2.2 q hq)⟩
  left_inv := by
    intro m
    apply Subtype.ext
    change Multiset.replicate (Multiset.count p m.1) p +
      Multiset.filter (p ≠ ·) m.1 = m.1
    rw [← Multiset.filter_eq m.1 p]
    exact Multiset.filter_add_not (Eq p) m.1
  right_inv := by
    intro x
    apply Prod.ext
    · simp [Multiset.count_add, Multiset.count_eq_zero.mpr (by
        intro h
        exact hp (x.2.2 p h))]
    · apply Subtype.ext
      change Multiset.filter (p ≠ ·) (Multiset.replicate x.1 p + x.2.1) = x.2.1
      rw [Multiset.filter_add]
      have hrest : Multiset.filter (p ≠ ·) x.2.1 = x.2.1 := by
        apply Multiset.filter_eq_self.mpr
        intro q hq hqp
        exact hp (hqp ▸ x.2.2 q hq)
      have hrep : Multiset.filter (p ≠ ·) (Multiset.replicate x.1 p) = 0 := by
        rw [← Multiset.filter_false (Multiset.replicate x.1 p)]
        apply Multiset.filter_congr
        intro a ha
        simp [(Multiset.mem_replicate.mp ha).2]
      simp only [hrep, hrest, zero_add]
private def weight (w : P → ℝ) (m : Multiset P) : ℝ := (m.map w).prod
private theorem weight_add (w : P → ℝ) (m n : Multiset P) :
    weight w (m + n) = weight w m * weight w n := by
  simp [weight, Multiset.map_add, Multiset.prod_add]
private theorem weight_replicate (w : P → ℝ) (k : ℕ) (p : P) :
    weight w (Multiset.replicate k p) = w p ^ k := by
  simp [weight, Multiset.map_replicate, Multiset.prod_replicate]
private theorem weight_split [DecidableEq P] (w : P → ℝ) (F : Finset P) (p : P)
    (hp : p ∉ F) (x : ℕ × supported F) :
    weight w ((splitAt F p hp).symm x).1 = w p ^ x.1 * weight w x.2.1 := by
  change weight w (Multiset.replicate x.1 p + x.2.1) = _
  rw [weight_add, weight_replicate]
private theorem supported_summable (w : P → ℝ)
    (hsum : Summable (weight w)) (F : Finset P) :
    Summable fun m : supported F => weight w m.1 :=
  hsum.comp_injective Subtype.val_injective
private theorem supported_empty (w : P → ℝ) :
    (∑' m : supported (∅ : Finset P), weight w m.1) = 1 := by
  let m0 : supported (∅ : Finset P) := ⟨0, by simp [supported]⟩
  have hsub : ∀ m : supported (∅ : Finset P), m = m0 := by
    intro m
    apply Subtype.ext
    rcases Multiset.empty_or_exists_mem m.1 with h | ⟨p, hp⟩
    · exact h
    · simpa using m.2 p hp
  rw [tsum_eq_single m0 (fun m hm => (hm (hsub m)).elim)]
  simp [m0, weight]
private theorem supported_product (w : P → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p < 1)
    (hsum : Summable (weight w)) (F : Finset P) :
    (∑' m : supported F, weight w m.1) = ∏ p ∈ F, (1 - w p)⁻¹ := by
  classical
  induction F using Finset.induction with
  | empty => simpa using supported_empty w
  | @insert p F hp ih =>
    let e := splitAt F p hp
    have he : (∑' m : supported (insert p F), weight w m.1) =
        ∑' x : ℕ × supported F, w p ^ x.1 * weight w x.2.1 := by
      rw [← e.symm.tsum_eq (fun m : supported (insert p F) => weight w m.1)]
      exact tsum_congr (fun x => weight_split w F p hp x)
    have hprod : Summable (fun x : ℕ × supported F => w p ^ x.1 * weight w x.2.1) := by
      have h := (supported_summable w hsum (insert p F)).comp_injective e.symm.injective
      exact h.congr (fun x => weight_split w F p hp x)
    rw [he, ← (summable_geometric_of_lt_one (hw0 p) (hw1 p)).tsum_mul_tsum
      (supported_summable w hsum F) hprod, tsum_geometric_of_lt_one (hw0 p) (hw1 p), ih]
    simp [hp, mul_comm]
private theorem weight_nonneg (w : P → ℝ) (hw0 : ∀ p, 0 ≤ w p) (m : Multiset P) :
    0 ≤ weight w m := by
  induction m using Multiset.induction with
  | empty => simp [weight]
  | cons p m ih => simpa [weight] using mul_nonneg (hw0 p) ih
private theorem supported_tsum_le (w : P → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hsum : Summable (weight w)) (F : Finset P) :
    (∑' m : supported F, weight w m.1) ≤ ∑' m : Multiset P, weight w m := by
  rw [setTsumSubtype]
  apply (hsum.indicator (supported F)).tsum_le_tsum _ hsum
  intro m
  by_cases hm : m ∈ supported F
  · simp [Set.indicator_of_mem hm]
  · simp [Set.indicator_of_notMem hm, weight_nonneg w hw0 m]
private theorem finite_sum_le_supported_tsum [DecidableEq P] (w : P → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hsum : Summable (weight w)) (M : Finset (Multiset P)) :
    ∑ m ∈ M, weight w m ≤
      ∑' m : supported (M.biUnion Multiset.toFinset), weight w m.1 := by
  let F : Finset P := M.biUnion Multiset.toFinset
  have hM : ∀ m ∈ M, m ∈ supported F := by
    intro m hm p hp
    exact Finset.mem_biUnion.mpr ⟨m, hm, Multiset.mem_toFinset.mpr hp⟩
  calc
    ∑ m ∈ M, weight w m = ∑ m ∈ M, (supported F).indicator (weight w) m := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Set.indicator_of_mem (hM m hm)]
    _ ≤ ∑' m : Multiset P, (supported F).indicator (weight w) m := by
      apply (hsum.indicator (supported F)).sum_le_tsum M
      intro m hm
      by_cases h : m ∈ supported F
      · simp [Set.indicator_of_mem h, weight_nonneg w hw0 m]
      · simp [Set.indicator_of_notMem h]
    _ = ∑' m : supported F, weight w m.1 := (setTsumSubtype _ _).symm
private theorem supported_tsum_mono (w : P → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hsum : Summable (weight w)) {F G : Finset P} (hFG : F ⊆ G) :
    (∑' m : supported F, weight w m.1) ≤ ∑' m : supported G, weight w m.1 := by
  rw [setTsumSubtype, setTsumSubtype]
  apply (hsum.indicator (supported F)).tsum_le_tsum _ (hsum.indicator (supported G))
  intro m
  by_cases hF : m ∈ supported F
  · have hG : m ∈ supported G := fun p hp => hFG (hF p hp)
    simp [Set.indicator_of_mem hF, Set.indicator_of_mem hG]
  · rw [Set.indicator_of_notMem hF]
    by_cases hG : m ∈ supported G
    · simp [Set.indicator_of_mem hG, weight_nonneg w hw0 m]
    · simp [Set.indicator_of_notMem hG]
private theorem supported_tsum_isLUB (w : P → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hsum : Summable (weight w)) :
    IsLUB (Set.range (fun F : Finset P => ∑' m : supported F, weight w m.1))
      (∑' m : Multiset P, weight w m) := by
  classical
  apply (isLUB_iff_le_iff).mpr
  intro c
  constructor
  · intro hc a ha
    obtain ⟨F, rfl⟩ := ha
    exact (supported_tsum_le w hw0 hsum F).trans hc
  · intro hc
    apply hsum.tsum_le_of_sum_le
    intro M
    change (∀ a ∈ Set.range (fun F : Finset P =>
      ∑' m : supported F, weight w m.1), a ≤ c) at hc
    exact (finite_sum_le_supported_tsum w hw0 hsum M).trans
      (hc _ ⟨M.biUnion Multiset.toFinset, rfl⟩)
private theorem hasProd_weight (w : P → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p < 1)
    (hsum : Summable (weight w)) :
    HasProd (fun p => (1 - w p)⁻¹) (∑' m : Multiset P, weight w m) := by
  classical
  have hlim := tendsto_atTop_isLUB
    (fun F G hFG => supported_tsum_mono w hw0 hsum hFG)
    (supported_tsum_isLUB w hw0 hsum)
  change Filter.Tendsto (fun F : Finset P => ∏ p ∈ F, (1 - w p)⁻¹)
    Filter.atTop (nhds (∑' m : Multiset P, weight w m))
  convert hlim using 1
  ext F
  exact (supported_product w hw0 hw1 hsum F).symm
private def primeProd (m : Multiset (HeightOneSpectrum (𝓞 K))) : Ideal (𝓞 K) :=
  (m.map fun p => p.asIdeal).prod
private theorem primeProd_factors (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    normalizedFactors (primeProd K m) = m.map fun p => p.asIdeal := by
  unfold primeProd
  apply normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hp
  exact v.prime
omit [NumberField K] in
private theorem primeProd_ne_zero (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    primeProd K m ≠ 0 := by
  unfold primeProd
  apply Multiset.prod_ne_zero
  simp [HeightOneSpectrum.ne_bot]
private theorem primeProd_injective : Function.Injective (primeProd K) := by
  intro m n h
  have h' : Multiset.map (fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal) m =
      Multiset.map (fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal) n := by
    rw [← primeProd_factors K m, ← primeProd_factors K n, h]
  exact Multiset.map_injective HeightOneSpectrum.asIdeal_injective h'
private noncomputable def primeMultisetOfIdeal (I : {I : Ideal (𝓞 K) // I ≠ 0}) :
    Multiset (HeightOneSpectrum (𝓞 K)) :=
  (normalizedFactors I.1).pmap
    (fun _ hp => HeightOneSpectrum.ofPrime hp)
    (fun p hp => prime_of_normalized_factor p hp)
private theorem primeMultisetOfIdeal_map (I : {I : Ideal (𝓞 K) // I ≠ 0}) :
    (primeMultisetOfIdeal K I).map (fun p => p.asIdeal) = normalizedFactors I.1 := by
  unfold primeMultisetOfIdeal
  rw [Multiset.map_pmap]
  simp [HeightOneSpectrum.ofPrime, Multiset.pmap_eq_map]
private theorem primeProd_primeMultisetOfIdeal (I : {I : Ideal (𝓞 K) // I ≠ 0}) :
    primeProd K (primeMultisetOfIdeal K I) = I.1 := by
  unfold primeProd
  rw [primeMultisetOfIdeal_map, Ideal.prod_normalizedFactors_eq_self I.2]
private noncomputable def primeEquiv : Multiset (HeightOneSpectrum (𝓞 K)) ≃
    {I : Ideal (𝓞 K) // I ≠ 0} where
  toFun m := ⟨primeProd K m, primeProd_ne_zero K m⟩
  invFun := primeMultisetOfIdeal K
  left_inv := by
    intro m
    apply primeProd_injective K
    exact primeProd_primeMultisetOfIdeal K ⟨primeProd K m, primeProd_ne_zero K m⟩
  right_inv := by
    intro I
    apply Subtype.ext
    exact primeProd_primeMultisetOfIdeal K I
private theorem primeProd_weight (s : ℝ) (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    (Ideal.absNorm (primeProd K m) : ℝ) ^ (-s) =
      (m.map (fun p => (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))).prod := by
  induction m using Multiset.induction with
  | empty => simp [primeProd]
  | cons p m ih =>
    have hp : (0 : ℝ) ≤ Ideal.absNorm p.asIdeal := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ Ideal.absNorm (primeProd K m) := Nat.cast_nonneg _
    simp only [primeProd, Multiset.map_cons, Multiset.prod_cons]
    rw [map_mul, Nat.cast_mul, Real.mul_rpow hp (by simpa only [primeProd] using hm)]
    rw [show (Multiset.map (fun p => p.asIdeal) m).prod = primeProd K m from rfl, ih]
private theorem prime_weight_nonneg (s : ℝ)
    (p : HeightOneSpectrum (𝓞 K)) :
    0 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _
private theorem prime_weight_lt_one {s : ℝ} (hs : 1 < s)
    (p : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p) (by linarith)
private theorem prime_weight_summable {s : ℝ} (hs : 1 < s) :
    Summable (weight (fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))) := by
  have h := (summable_absNorm_rpow K hs).comp_injective
    (Subtype.val_injective : Function.Injective
      (fun I : {I : Ideal (𝓞 K) // I ≠ 0} => I.1))
  have h' := h.comp_injective (primeEquiv K).injective
  exact h'.congr (fun m => primeProd_weight K s m)
private theorem prime_weight_tsum {s : ℝ} (hs : 1 < s) :
    (∑' m : Multiset (HeightOneSpectrum (𝓞 K)),
      weight (fun p => (Ideal.absNorm p.asIdeal : ℝ) ^ (-s)) m) =
      ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) := by
  calc
    _ = ∑' I : {I : Ideal (𝓞 K) // I ≠ 0}, (Ideal.absNorm I.1 : ℝ) ^ (-s) := by
      rw [← (primeEquiv K).tsum_eq
        (fun I : {I : Ideal (𝓞 K) // I ≠ 0} => (Ideal.absNorm I.1 : ℝ) ^ (-s))]
      exact tsum_congr (fun m => (primeProd_weight K s m).symm)
    _ = ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) := by
      apply tsum_subtype_eq_of_support_subset
        (s := {I : Ideal (𝓞 K) | I ≠ 0})
        (f := fun I => (Ideal.absNorm I : ℝ) ^ (-s))
      intro I hI
      by_contra hI0
      have heq : I = 0 := by simpa using hI0
      subst I
      exact hI (by simp [Ideal.absNorm_bot, Real.zero_rpow (by linarith : -s ≠ 0)])
theorem hasProd_inv_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    HasProd (fun 𝔭 : HeightOneSpectrum (𝓞 K) => (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))⁻¹)
      (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) := by
  classical
  rw [← prime_weight_tsum K hs]
  exact hasProd_weight _ (prime_weight_nonneg K s) (prime_weight_lt_one K hs)
    (prime_weight_summable K hs)
end SIC
end
