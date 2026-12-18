import Mathlib.NumberTheory.NumberField.ClassNumber
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P053
import Conjectures.QuantumProblems.SicAllDimensions.P061
import Conjectures.QuantumProblems.SicAllDimensions.P062
import Conjectures.QuantumProblems.SicAllDimensions.P065

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]
theorem globalArtin_mem_fixingSubgroup_iff (E : IntermediateField K L)
    (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    globalArtin L x ∈ E.fixingSubgroup ↔
      x ∈ (IdeleClassGroup.norm (K := K) (L := E)).range := by
  rw [← ker_globalArtin (K := K) (L := E), MonoidHom.mem_ker,
    ← globalArtin_restrictNormal (L := L) E x,
    AlgEquiv.restrictNormal_eq_one_iff, IntermediateField.mem_fixingSubgroup_iff]
theorem range_norm_le_range_norm_iff {E₁ E₂ : IntermediateField K L} :
    (IdeleClassGroup.norm (K := K) (L := E₁)).range ≤
        (IdeleClassGroup.norm (K := K) (L := E₂)).range ↔ E₂ ≤ E₁ := by
  constructor
  · intro hnorm
    have hfix : E₁.fixingSubgroup ≤ E₂.fixingSubgroup := by
      intro σ hσ
      obtain ⟨x, rfl⟩ := globalArtin_surjective (K := K) (L := L) σ
      exact (globalArtin_mem_fixingSubgroup_iff E₂ x).mpr
        (hnorm ((globalArtin_mem_fixingSubgroup_iff E₁ x).mp hσ))
    have hle := (IntermediateField.le_iff_le E₁.fixingSubgroup E₂).mpr hfix
    simpa only [IsGalois.fixedField_fixingSubgroup] using hle
  · intro hE
    exact IdeleClassGroup.range_norm_le_of_algHom (IntermediateField.inclusion hE)
theorem range_norm_fixedField {U : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hU : (IdeleClassGroup.norm (K := K) (L := L)).range ≤ U) :
    (IdeleClassGroup.norm (K := K)
      (L := IntermediateField.fixedField (U.map (globalArtin L)))).range = U := by
  have hker : (globalArtin L).ker ≤ U := by
    rw [ker_globalArtin (K := K) (L := L)]
    exact hU
  ext x
  calc
    x ∈ (IdeleClassGroup.norm (K := K)
        (L := IntermediateField.fixedField (U.map (globalArtin L)))).range ↔
        globalArtin L x ∈
          (IntermediateField.fixedField (U.map (globalArtin L))).fixingSubgroup :=
      (globalArtin_mem_fixingSubgroup_iff _ x).symm
    _ ↔ globalArtin L x ∈ U.map (globalArtin L) := by
      rw [IntermediateField.fixingSubgroup_fixedField]
    _ ↔ x ∈ U := by
      change x ∈ (U.map (globalArtin L)).comap (globalArtin L) ↔ x ∈ U
      rw [Subgroup.comap_map_eq_self hker]
theorem comap_norm_range_norm_le_of_injective {M : Type*} [Field M] [NumberField M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsAbelianGalois K M]
    (E : IntermediateField K M)
    (hinj : Function.Injective (fun σ : M ≃ₐ[E] M ↦
      (σ.restrictScalars K).restrictNormal L)) :
    (IdeleClassGroup.norm (K := K) (L := L)).range.comap
      (IdeleClassGroup.norm (K := K) (L := E)) ≤
      (IdeleClassGroup.norm (K := E) (L := M)).range := by
  have : IsAbelianGalois E M := IsAbelianGalois.tower_top K E M
  intro x hx
  rw [← ker_globalArtin (K := E) (L := M), MonoidHom.mem_ker]
  apply hinj
  have hone : ((1 : M ≃ₐ[E] M).restrictScalars K).restrictNormal L = 1 := by
    let r : (M ≃ₐ[E] M) →* (M ≃ₐ[K] M) := AlgEquiv.restrictScalarsHom K
    let s : (M ≃ₐ[K] M) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
    change (s.comp r) 1 = 1
    exact map_one _
  change ((globalArtin (K := E) M x).restrictScalars K).restrictNormal L =
    ((1 : M ≃ₐ[E] M).restrictScalars K).restrictNormal L
  rw [hone]
  rw [restrictScalars_globalArtin E, globalArtin_restrictNormal L]
  rw [← ker_globalArtin (K := K) (L := L)] at hx
  exact (MonoidHom.mem_ker).mp hx
theorem comap_norm_range_norm_le (E : IntermediateField K L) :
    (IdeleClassGroup.norm (K := K) (L := L)).range.comap
      (IdeleClassGroup.norm (K := K) (L := E)) ≤
      (IdeleClassGroup.norm (K := E) (L := L)).range := by
  apply comap_norm_range_norm_le_of_injective E
  intro σ τ h
  apply AlgEquiv.restrictScalars_injective K
  apply AlgEquiv.ext
  intro x
  have hx := congrArg (fun g : L ≃ₐ[K] L => g x) h
  calc
    (σ.restrictScalars K) x = ((σ.restrictScalars K).restrictNormal L) x := by
      simpa only [Algebra.algebraMap_self_apply] using
        (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x).symm
    _ = ((τ.restrictScalars K).restrictNormal L) x := hx
    _ = (τ.restrictScalars K) x := by
      simpa only [Algebra.algebraMap_self_apply] using
        AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L x
theorem nonempty_algHom_of_range_norm_le {M : Type*} [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M]
    (h : (IdeleClassGroup.norm (K := K) (L := M)).range ≤
      (IdeleClassGroup.norm (K := K) (L := L)).range) :
    Nonempty (L →ₐ[K] M) := by
  let fL : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let fM : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L₀ := fL.fieldRange
  let M₀ := fM.fieldRange
  let C := L₀ ⊔ M₀
  let eL : L ≃ₐ[K] L₀ := fL.equivFieldRange
  let eM : M ≃ₐ[K] M₀ := fM.equivFieldRange
  have : FiniteDimensional K L₀ := eL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K M₀ := eM.toLinearEquiv.finiteDimensional
  have : IsAbelianGalois K L₀ := IsAbelianGalois.of_algHom eL.symm.toAlgHom
  have : IsAbelianGalois K M₀ := IsAbelianGalois.of_algHom eM.symm.toAlgHom
  have : FiniteDimensional K C := IntermediateField.finiteDimensional_sup L₀ M₀
  have : NumberField C := NumberField.of_module_finite K C
  have : IsAbelianGalois K C := IsAbelianGalois.sup L₀ M₀
  let E_L : IntermediateField K C := IntermediateField.restrict (show L₀ ≤ C from le_sup_left)
  let E_M : IntermediateField K C := IntermediateField.restrict (show M₀ ≤ C from le_sup_right)
  let eLC : L ≃ₐ[K] E_L := eL.trans
    (IntermediateField.restrictAlgEquiv (show L₀ ≤ C from le_sup_left))
  let eMC : M ≃ₐ[K] E_M := eM.trans
    (IntermediateField.restrictAlgEquiv (show M₀ ≤ C from le_sup_right))
  have hnorm : (IdeleClassGroup.norm (K := K) (L := E_M)).range ≤
      (IdeleClassGroup.norm (K := K) (L := E_L)).range := by
    calc
      _ = (IdeleClassGroup.norm (K := K) (L := M)).range :=
        (IdeleClassGroup.range_norm_congr eMC).symm
      _ ≤ (IdeleClassGroup.norm (K := K) (L := L)).range := h
      _ = _ := IdeleClassGroup.range_norm_congr eLC
  have hfields : E_L ≤ E_M := (range_norm_le_range_norm_iff
    (E₁ := E_M) (E₂ := E_L)).mp hnorm
  exact ⟨eMC.symm.toAlgHom.comp ((IntermediateField.inclusion hfields).comp eLC.toAlgHom)⟩
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
theorem isAbelianGalois_of_ker_norm_le {F E N : Type*} [Field F] [Field E] [Field N]
    [NumberField F] [NumberField E] [NumberField N] [Algebra F E] [Algebra E N] [Algebra F N]
    [IsScalarTower F E N] [IsGalois F N] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    [IsAbelianGalois E N]
    (h : (IdeleClassGroup.norm (K := F) (L := E)).ker ≤
      (IdeleClassGroup.norm (K := E) (L := N)).range) :
    IsAbelianGalois F N := by
  classical
  let f : (N ≃ₐ[F] N) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have hker : f.ker ≤ Subgroup.center (N ≃ₐ[F] N) := by
    intro α hα
    rw [Subgroup.mem_center_iff]
    intro τ
    have hfix : ∀ x : E, α (algebraMap E N x) = algebraMap E N x := by
      intro x
      have hr : α.restrictNormal E = 1 := by
        change (AlgEquiv.restrictNormalHom E) α = 1 at hα
        exact hα
      simpa [hr] using (α.restrictNormal_commutes E x).symm
    let g : N ≃ₐ[E] N := { α with commutes' := hfix }
    obtain ⟨b, hb⟩ := globalArtin_surjective (K := E) (L := N) g
    have hdiff : (τ.restrictNormal E • b) * b⁻¹ ∈
        (IdeleClassGroup.norm (K := F) (L := E)).ker := by
      change IdeleClassGroup.norm (K := F) (L := E) ((τ.restrictNormal E • b) * b⁻¹) = 1
      rw [map_mul, map_inv]
      simp only [IdeleClassGroup.norm_smul, mul_inv_cancel]
    have heq : globalArtin N (τ.restrictNormal E • b) = globalArtin N b := by
      have hm : (τ.restrictNormal E • b) * b⁻¹ ∈ (globalArtin N).ker := by
        rw [ker_globalArtin (K := E) (L := N)]
        exact h hdiff
      change globalArtin N ((τ.restrictNormal E • b) * b⁻¹) = 1 at hm
      rw [map_mul, map_inv, mul_inv_eq_one] at hm
      exact hm
    have hc := globalArtin_restrictNormal_smul (F := F) (E := E) (L := N) τ b
    rw [heq, hb] at hc
    have hg : g.restrictScalars F = α := AlgEquiv.ext fun _ => rfl
    rw [hg] at hc
    calc
      τ * α = (τ * α * τ⁻¹) * τ := by group
      _ = α * τ := by rw [← hc]
  exact { is_comm.comm := (f.isMulCommutative_of_isCyclic_of_ker_le_center hker).is_comm.comm }
theorem isGalois_fixedField_map_globalArtin {K F N : Type*} [Field K] [Field F] [Field N]
    [NumberField F] [NumberField N] [Algebra K F] [Algebra F N] [Algebra K N]
    [IsScalarTower K F N] [IsGalois K N] [IsGalois K F] [IsAbelianGalois F N]
    {V : Subgroup (NumberField.IdeleClassGroup (𝓞 F) F)}
    (hV : ∀ σ : F ≃ₐ[K] F, ∀ x ∈ V, σ • x ∈ V) :
    IsGalois K (IntermediateField.fixedField (V.map (globalArtin (K := F) N))) := by
  classical
  let H : Subgroup (N ≃ₐ[F] N) := V.map (globalArtin N)
  let j : (N ≃ₐ[F] N) →* (N ≃ₐ[K] N) := AlgEquiv.restrictScalarsHom K
  let H' : Subgroup (N ≃ₐ[K] N) := H.map j
  have hn : H'.Normal := ⟨by
    intro g hg τ
    obtain ⟨a, ha, rfl⟩ := hg
    obtain ⟨x, hx, rfl⟩ := ha
    refine ⟨globalArtin N (τ.restrictNormal F • x),
      ⟨τ.restrictNormal F • x, hV _ _ hx, rfl⟩, ?_⟩
    exact globalArtin_restrictNormal_smul (F := K) (E := F) (L := N) τ x⟩
  have hfield : (IntermediateField.fixedField H).restrictScalars K =
      IntermediateField.fixedField H' := by
    apply IntermediateField.ext
    intro x
    simp only [IntermediateField.mem_restrictScalars, IntermediateField.mem_fixedField_iff]
    constructor
    · intro hx g hg
      obtain ⟨a, ha, rfl⟩ := hg
      exact hx a ha
    · intro hx a ha
      exact hx (j a) (Subgroup.mem_map_of_mem j ha)
  have hG : IsGalois K (IntermediateField.fixedField H') :=
    IsGalois.of_fixedField_normal_subgroup (hn := hn) H'
  change IsGalois K ((IntermediateField.fixedField H).restrictScalars K)
  rw [hfield]
  exact hG
theorem exists_range_norm_eq_of_isCyclic {K F E N : Type*} [Field K] [Field F] [Field E]
    [Field N] [NumberField F] [NumberField E] [NumberField N] [Algebra K F] [Algebra F E]
    [Algebra E N] [Algebra F N] [Algebra K N] [IsScalarTower F E N] [IsScalarTower K F N]
    [IsGalois K N] [IsGalois K F] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [IsAbelianGalois E N]
    {W : Subgroup (NumberField.IdeleClassGroup (𝓞 F) F)}
    (hW : ∀ σ : F ≃ₐ[K] F, ∀ x ∈ W, σ • x ∈ W)
    (hN : (IdeleClassGroup.norm (K := E) (L := N)).range =
      W.comap (IdeleClassGroup.norm (K := F) (L := E))) :
    ∃ M : IntermediateField F N, IsAbelianGalois F M ∧ IsGalois K M ∧
      (IdeleClassGroup.norm (K := F) (L := M)).range = W := by
  classical
  have hker : (IdeleClassGroup.norm (K := F) (L := E)).ker ≤
      (IdeleClassGroup.norm (K := E) (L := N)).range := by
    intro x hx
    rw [hN]
    change IdeleClassGroup.norm (K := F) (L := E) x ∈ W
    change IdeleClassGroup.norm (K := F) (L := E) x = 1 at hx
    rw [hx]
    exact W.one_mem
  have hA : IsAbelianGalois F N := by
    have : IsGalois F N := IsGalois.tower_top_of_isGalois K F N
    exact isAbelianGalois_of_ker_norm_le hker
  have hNW : (IdeleClassGroup.norm (K := F) (L := N)).range ≤ W := by
    rintro _ ⟨x, rfl⟩
    have hx : IdeleClassGroup.norm (K := E) (L := N) x ∈
        (IdeleClassGroup.norm (K := E) (L := N)).range := ⟨x, rfl⟩
    rw [hN] at hx
    change IdeleClassGroup.norm (K := F) (L := E)
      (IdeleClassGroup.norm (K := E) (L := N) x) ∈ W at hx
    simpa only [IdeleClassGroup.norm_norm] using hx
  let M : IntermediateField F N :=
    IntermediateField.fixedField (W.map (globalArtin N))
  refine ⟨M, ?_, ?_, ?_⟩
  · exact IsAbelianGalois.tower_bot F M N
  · exact isGalois_fixedField_map_globalArtin hW
  · exact range_norm_fixedField hNW
private theorem descent_of_finrank_one {K F N : Type*} [Field K] [Field F] [Field N]
    [NumberField K] [NumberField F] [NumberField N] [Algebra K F] [Algebra F N] [Algebra K N]
    [IsScalarTower K F N] [IsAbelianGalois K F] [IsGalois K N] [IsAbelianGalois F N]
    {W : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hdegree : Module.finrank K F = 1)
    (hN : (IdeleClassGroup.norm (K := F) (L := N)).range =
      W.comap (IdeleClassGroup.norm (K := K) (L := F))) :
    ∃ M : IntermediateField K N, IsAbelianGalois K M ∧
      (IdeleClassGroup.norm (K := K) (L := M)).range = W := by
  classical
  have hcard : Nat.card (F ≃ₐ[K] F) = 1 := by
    rw [IsGalois.card_aut_eq_finrank, hdegree]
  have hcyc : IsCyclic (F ≃ₐ[K] F) :=
    @isCyclic_of_subsingleton _ _ (Nat.card_eq_one_iff_unique.mp hcard).1
  have hstab : ∀ σ : K ≃ₐ[K] K, ∀ x ∈ W, σ • x ∈ W := by
    intro σ x hx
    have hσ : σ = 1 := Subsingleton.elim σ 1
    simpa only [hσ, one_smul] using hx
  obtain ⟨M, hM, _, hnorm⟩ :=
    exists_range_norm_eq_of_isCyclic (K := K) (F := K) (E := F) (N := N) hstab hN
  exact ⟨M, hM, hnorm⟩
private theorem descent_cyclic_step {K F N : Type*} [Field K] [Field F] [Field N]
    [NumberField K] [NumberField F] [NumberField N] [Algebra K F] [Algebra F N] [Algebra K N]
    [IsScalarTower K F N] [IsAbelianGalois K F] [IsGalois K N] [IsAbelianGalois F N]
    (F₁ : IntermediateField K F) [IsCyclic (F ≃ₐ[F₁] F)]
    {W : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hN : (IdeleClassGroup.norm (K := F) (L := N)).range =
      W.comap (IdeleClassGroup.norm (K := K) (L := F))) :
    ∃ M₁ : IntermediateField F₁ N, IsAbelianGalois F₁ M₁ ∧ IsGalois K M₁ ∧
      (IdeleClassGroup.norm (K := F₁) (L := M₁)).range =
        W.comap (IdeleClassGroup.norm (K := K) (L := F₁)) := by
  let W₁ : Subgroup (NumberField.IdeleClassGroup (𝓞 F₁) F₁) :=
    W.comap (IdeleClassGroup.norm (K := K) (L := F₁))
  have hstab : ∀ σ : F₁ ≃ₐ[K] F₁, ∀ x ∈ W₁, σ • x ∈ W₁ := by
    intro σ x hx
    exact IdeleClassGroup.smul_mem_comap_norm W σ hx
  have hN₁ : (IdeleClassGroup.norm (K := F) (L := N)).range =
      W₁.comap (IdeleClassGroup.norm (K := F₁) (L := F)) := by
    rw [hN]
    ext x
    change IdeleClassGroup.norm (K := K) (L := F) x ∈ W ↔
      IdeleClassGroup.norm (K := K) (L := F₁)
        (IdeleClassGroup.norm (K := F₁) (L := F) x) ∈ W
    rw [IdeleClassGroup.norm_norm]
  exact exists_range_norm_eq_of_isCyclic (K := K) (F := F₁) (E := F) (N := N) hstab hN₁
universe uN in
theorem exists_range_norm_eq_of_isAbelianGalois {K F : Type*} {N : Type uN}
    [Field K] [Field F] [Field N]
    [NumberField K] [NumberField F] [NumberField N] [Algebra K F] [Algebra F N] [Algebra K N]
    [IsScalarTower K F N] [IsAbelianGalois K F] [IsGalois K N] [IsAbelianGalois F N]
    {W : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)}
    (hN : (IdeleClassGroup.norm (K := F) (L := N)).range =
      W.comap (IdeleClassGroup.norm (K := K) (L := F))) :
    ∃ M : IntermediateField K N, IsAbelianGalois K M ∧
      (IdeleClassGroup.norm (K := K) (L := M)).range = W := by
  classical
  apply (IsAbelianGalois.induction_finrank_prime (K := K)
    (P := fun E [Field E] [Algebra K E] [FiniteDimensional K E] =>
      letI : NumberField E := NumberField.of_module_finite K E
      ∀ (N : Type uN) [Field N] [NumberField N] [Algebra E N] [Algebra K N]
        [IsScalarTower K E N] [IsGalois K N] [IsAbelianGalois E N],
        (IdeleClassGroup.norm (K := E) (L := N)).range =
          W.comap (IdeleClassGroup.norm (K := K) (L := E)) →
        ∃ M : IntermediateField K N, IsAbelianGalois K M ∧
          (IdeleClassGroup.norm (K := K) (L := M)).range = W)
    ?_ ?_ F) N hN
  · intro E _ _ _ _
    refine (letI : NumberField E := NumberField.of_module_finite K E; ?_)
    intro hone N _ _ _ _ _ _ _ hN
    exact descent_of_finrank_one hone hN
  · intro E _ _ _ _ F₁ hp ih
    refine (letI : NumberField E := NumberField.of_module_finite K E; ?_)
    intro N _ _ _ _ _ _ _ hN
    have hcard : Nat.card (E ≃ₐ[F₁] E) = Module.finrank F₁ E :=
      IsGalois.card_aut_eq_finrank F₁ E
    have hcyc : IsCyclic (E ≃ₐ[F₁] E) :=
      @isCyclic_of_prime_card _ _ _ ⟨hp⟩ hcard
    obtain ⟨M₁, hA₁, hG₁, hnorm₁⟩ := descent_cyclic_step F₁ hN
    obtain ⟨M₂, hA₂, hnorm₂⟩ := ih M₁ hnorm₁
    let f : M₁ →ₐ[K] N := (IsScalarTower.toAlgHom F₁ M₁ N).restrictScalars K
    let M : IntermediateField K N := M₂.map f
    have hAM : IsAbelianGalois K M :=
      IsAbelianGalois.of_algHom (M₂.equivMap f).symm.toAlgHom
    have hnorm : (IdeleClassGroup.norm (K := K) (L := M)).range = W :=
      (IdeleClassGroup.range_norm_congr (M₂.equivMap f)).symm.trans hnorm₂
    exact ⟨M, hAM, hnorm⟩
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
private theorem map_powerSubgroup_le_range_norm {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (powerSubgroup n S ∅).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) ≤
      (IdeleClassGroup.norm (K := K) (L := sUnitKummer K n S)).range := by
  let _ : IsAbelianGalois K (sUnitKummer K n S) :=
    sUnitKummer_isAbelianGalois hζ (NeZero.pos n) S
  have hram : FinitePlace.ramifiedSet K (sUnitKummer K n S) ⊆ S := by
    apply (FinitePlace.ramifiedSet_subset_iff S).mpr
    intro w hw
    let _ : w.asIdeal.LiesOver (FinitePlace.below (K := K) w).asIdeal :=
      FinitePlace.liesOver_below w
    exact ramificationIdx_sUnitKummer S (FinitePlace.below (K := K) w) hw
      (fun hp => hw (hnS _ hp)) w
  exact map_powerSubgroup_le S
    (IdeleClassGroup.pow_mem_range_norm (sUnitKummer_aut_pow hζ (NeZero.pos n) S))
    (map_awayUnitSubgroup_le_range_norm S hram)
theorem range_norm_sUnitKummer {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hnS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S)) :
    (IdeleClassGroup.norm (K := K) (L := sUnitKummer K n S)).range =
      (powerSubgroup n S ∅).map
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)) := by
  let _ : IsAbelianGalois K (sUnitKummer K n S) :=
    sUnitKummer_isAbelianGalois hζ (NeZero.pos n) S
  let q := QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
  let A := (powerSubgroup n S ∅).map q
  let N := (IdeleClassGroup.norm (K := K) (L := sUnitKummer K n S)).range
  have hAN : A ≤ N := map_powerSubgroup_le_range_norm hζ S hnS
  have hAindex : A.index = n ^ (S.card + Nat.card (InfinitePlace K)) := by
    change ((powerSubgroup n S ∅).map q).index = _
    rw [Subgroup.index_map, QuotientGroup.ker_mk', QuotientGroup.range_mk',
      Subgroup.index_top, mul_one]
    exact index_powerSubgroup_sup_principal hζ (NeZero.pos n) S hnS hclass
  have hNindex : N.index = n ^ (S.card + Nat.card (InfinitePlace K)) := by
    change (IdeleClassGroup.norm (K := K) (L := sUnitKummer K n S)).range.index = _
    rw [IdeleClassGroup.index_range_norm, finrank_sUnitKummer_eq_pow hζ (NeZero.pos n) S]
  exact (SIC.Subgroup.eq_of_le_of_index_eq A N hAN (hAindex.trans hNindex.symm)
    (hNindex.symm ▸ ne_of_gt (pow_pos (NeZero.pos n) _))).symm
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
variable {K : Type*} [Field K] [NumberField K]
private theorem isGalois_sUnitKummer_placesAbove {F : Type*} [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (n : ℕ) [NeZero n]
    (S₁ : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGalois K (IdeleGroup.sUnitKummer F n (FinitePlace.placesAbove (L := F) S₁)) := by
  have hD : ∀ σ : F ≃ₐ[K] F, ∀ d ∈ IdeleGroup.sUnits (K := F) (L := F)
      (FinitePlace.placesAbove (L := F) S₁),
      σ • d ∈ IdeleGroup.sUnits (K := F) (L := F)
        (FinitePlace.placesAbove (L := F) S₁) := by
    intro σ d hd
    rw [IdeleGroup.sUnits_placesAbove (K := K) (L := F) S₁] at hd ⊢
    exact IdeleGroup.smul_mem_sUnits S₁ σ d hd
  exact isGalois_iff.mpr ⟨inferInstance,
    kummerExtension_normal_of_smul_mem (K := K) (n := n) hD⟩
private theorem powerSubgroup_map_le_norm_comap {F : Type*} [Field F] [NumberField F]
    [Algebra K F] (U : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)) [U.FiniteIndex]
    (S S₁ : Finset (HeightOneSpectrum (𝓞 K))) (hSS₁ : S ⊆ S₁)
    (hS : IdeleGroup.awayUnitSubgroup S ≤
      U.comap (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K))) :
    (IdeleGroup.powerSubgroup U.index (FinitePlace.placesAbove (L := F) S₁) ∅).map
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)) ≤
      U.comap (IdeleClassGroup.norm (K := K) (L := F)) := by
  apply IdeleGroup.map_powerSubgroup_le (FinitePlace.placesAbove (L := F) S₁)
  · intro x
    change IdeleClassGroup.norm (K := K) (L := F) (x ^ U.index) ∈ U
    rw [map_pow]
    exact U.pow_index_mem _
  · rintro x ⟨d, hd, rfl⟩
    change IdeleClassGroup.norm (K := K) (L := F)
      (d : NumberField.IdeleClassGroup (𝓞 F) F) ∈ U
    rw [IdeleClassGroup.norm_mk]
    apply hS
    exact IdeleGroup.awayUnitSubgroup_anti hSS₁
      (IdeleGroup.map_norm_awayUnitSubgroup_le S₁ ⟨d, hd, rfl⟩)
private theorem exists_fieldRange_norm (M : Type*) [Field M] [NumberField M] [Algebra K M]
    (hM : IsAbelianGalois K M)
    (U : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K))
    (hU : (IdeleClassGroup.norm (K := K) (L := M)).range = U) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : NumberField E),
      IsAbelianGalois K E ∧ (IdeleClassGroup.norm (K := K) (L := E)).range = U := by
  let f : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E := f.fieldRange
  let e : M ≃ₐ[K] E := f.equivFieldRange
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  have : NumberField E := NumberField.of_module_finite K E
  have : IsAbelianGalois K E := IsAbelianGalois.of_algHom e.symm.toAlgHom
  exact ⟨E, inferInstance, inferInstance, (IdeleClassGroup.range_norm_congr e).symm.trans hU⟩
theorem exists_intermediateField_range_norm_eq
    (U : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K)) [U.FiniteIndex]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : IdeleGroup.awayUnitSubgroup S ≤
      U.comap (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K))) :
    ∃ (M : IntermediateField K (AlgebraicClosure K)) (_ : NumberField M),
      IsAbelianGalois K M ∧ (IdeleClassGroup.norm (K := K) (L := M)).range = U := by
  let n := U.index
  have : NeZero n := ⟨Subgroup.FiniteIndex.index_ne_zero⟩
  let F := CyclotomicField n K
  have : IsAbelianGalois K F := IsCyclotomicExtension.isAbelianGalois {n} K F
  let ζ := IsCyclotomicExtension.zeta n K F
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n K F
  obtain ⟨S₁, hSS₁, hnS, hclass⟩ :=
    IdeleGroup.exists_support_sIdealClass (K := K) (L := F) n S
  let S' := FinitePlace.placesAbove (L := F) S₁
  let M' := IdeleGroup.sUnitKummer F n S'
  have : IsAbelianGalois F M' :=
    IdeleGroup.sUnitKummer_isAbelianGalois hζ (NeZero.pos n) S'
  have : IsGalois K M' := isGalois_sUnitKummer_placesAbove n S₁
  let V := U.comap (IdeleClassGroup.norm (K := K) (L := F))
  have hM' : (IdeleClassGroup.norm (K := F) (L := M')).range ≤ V := by
    rw [IdeleGroup.range_norm_sUnitKummer hζ S' hnS hclass]
    exact powerSubgroup_map_le_norm_comap U S S₁ hSS₁ hS
  let M'' := IntermediateField.fixedField (V.map (globalArtin (K := F) M'))
  have hM'' : (IdeleClassGroup.norm (K := F) (L := M'')).range = V :=
    range_norm_fixedField hM'
  have : IsGalois K M'' := isGalois_fixedField_map_globalArtin
    (fun σ x hx => IdeleClassGroup.smul_mem_comap_norm U σ hx)
  obtain ⟨M, hM, hUM⟩ := exists_range_norm_eq_of_isAbelianGalois (F := F)
    (N := M'') (W := U) hM''
  exact exists_fieldRange_norm M hM U hUM
end SIC
end
end

section
noncomputable section
open NumberField
namespace SIC
def rayIdeals (K : Type*) [Field K] (m : Ideal (NumberField.RingOfIntegers K)) :
    Submonoid (Ideal (NumberField.RingOfIntegers K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  one_mem' := ⟨by rw [Ideal.one_eq_top]; exact top_ne_bot,
    by rw [Ideal.one_eq_top]; exact isCoprime_top_left⟩
  mul_mem' {I J} hI hJ :=
    ⟨by rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hI.1, hJ.1⟩, hI.2.mul_left hJ.2⟩
abbrev RayIdeal (K : Type*) [Field K] (m : Ideal (NumberField.RingOfIntegers K)) : Type _ :=
  rayIdeals K m
section RayIdealAPI
variable {K : Type*} [Field K] {m : Ideal (NumberField.RingOfIntegers K)}
theorem RayIdeal.ne_bot (I : RayIdeal K m) : (I : Ideal (NumberField.RingOfIntegers K)) ≠ ⊥ :=
  I.2.1
theorem RayIdeal.isCoprime (I : RayIdeal K m) :
    IsCoprime (I : Ideal (NumberField.RingOfIntegers K)) m :=
  I.2.2
@[simp] theorem RayIdeal.coe_one :
    ((1 : RayIdeal K m) : Ideal (NumberField.RingOfIntegers K)) = ⊤ :=
  Ideal.one_eq_top
end RayIdealAPI
theorem RayIdeal.coe_eq_top_of_modulus_bot
    {K : Type*} [Field K]
    (I : RayIdeal K (⊥ : Ideal (NumberField.RingOfIntegers K))) :
    (I : Ideal (NumberField.RingOfIntegers K)) = ⊤ := by
  simpa only [sup_bot_eq] using
    (Ideal.isCoprime_iff_sup_eq.mp I.isCoprime)
theorem RayIdeal.eq_one_of_modulus_bot
    {K : Type*} [Field K]
    (I : RayIdeal K (⊥ : Ideal (NumberField.RingOfIntegers K))) : I = 1 := by
  apply Subtype.ext
  rw [RayIdeal.coe_one]
  exact I.coe_eq_top_of_modulus_bot
section RayCongruent
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  {F : RealQuadraticFieldData K} {m : Ideal (NumberField.RingOfIntegers K)}
variable (F m) in
structure RayCongruent (a b : NumberField.RingOfIntegers K) : Prop where
  isCoprime : IsCoprime (Ideal.span {a}) m
  sub_mem : a - b ∈ m
  pos : ∀ w : InfinitePlace K, w ≠ F.place →
    0 < realEmbeddingAt K w (a : K) * realEmbeddingAt K w (b : K)
theorem RayCongruent.isCoprime_right {a b : NumberField.RingOfIntegers K}
    (h : RayCongruent F m a b) : IsCoprime (Ideal.span {b}) m := by
  apply isCoprime_span_singleton_of_sub_mem h.isCoprime
  simpa only [neg_sub] using m.neg_mem h.sub_mem
theorem RayCongruent.ne_zero_left {a b : NumberField.RingOfIntegers K}
    (h : RayCongruent F m a b) : a ≠ 0 := by
  obtain ⟨w, hw⟩ := F.exists_ne_place
  intro ha
  simpa only [ha, map_zero, zero_mul, lt_self_iff_false] using h.pos w hw
theorem RayCongruent.ne_zero_right {a b : NumberField.RingOfIntegers K}
    (h : RayCongruent F m a b) : b ≠ 0 := by
  obtain ⟨w, hw⟩ := F.exists_ne_place
  intro hb
  simpa only [hb, map_zero, mul_zero, lt_self_iff_false] using h.pos w hw
protected theorem RayCongruent.refl {a : NumberField.RingOfIntegers K} (ha : a ≠ 0)
    (hcop : IsCoprime (Ideal.span {a}) m) : RayCongruent F m a a := by
  refine ⟨hcop, by simp only [sub_self, Submodule.zero_mem], fun w _ => ?_⟩
  exact mul_self_pos.mpr (realEmbeddingAt_coe_ne_zero ha w)
protected theorem RayCongruent.one : RayCongruent F m 1 1 :=
  RayCongruent.refl one_ne_zero isCoprime_span_singleton_one
protected theorem RayCongruent.symm {a b : NumberField.RingOfIntegers K}
    (h : RayCongruent F m a b) : RayCongruent F m b a := by
  refine ⟨h.isCoprime_right, ?_, fun w hw => ?_⟩
  · simpa only [neg_sub] using m.neg_mem h.sub_mem
  · simpa only [mul_comm] using h.pos w hw
protected theorem RayCongruent.mul {a b a' b' : NumberField.RingOfIntegers K}
    (h : RayCongruent F m a b) (h' : RayCongruent F m a' b') :
    RayCongruent F m (a * a') (b * b') := by
  refine ⟨?_, m.mul_sub_mul_mem h.sub_mem h'.sub_mem, fun w hw => ?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton]
    exact h.isCoprime.mul_left h'.isCoprime
  · simpa only [map_mul, mul_mul_mul_comm] using mul_pos (h.pos w hw) (h'.pos w hw)
theorem RayCongruent.exists_common_normalizer {a b : NumberField.RingOfIntegers K}
    (h : RayCongruent F m a b) :
    ∃ c : NumberField.RingOfIntegers K,
      c ≠ 0 ∧ a * c - 1 ∈ m ∧ b * c - 1 ∈ m ∧
        RayCongruent F m (a * c) (b * c) := by
  by_cases hm : m = ⊤
  · subst m
    exact ⟨1, one_ne_zero, by simp, by simp, h.mul RayCongruent.one⟩
  obtain ⟨c, hac⟩ := exists_mul_sub_one_mem_of_isCoprime_span_singleton h.isCoprime
  have hc0 : c ≠ 0 := by
    intro hc
    apply hm
    rw [Ideal.eq_top_iff_one]
    simpa only [hc, mul_zero, zero_sub, neg_neg] using m.neg_mem hac
  have hbc : b * c - 1 ∈ m := by
    have habc : (a - b) * c ∈ m := m.mul_mem_right c h.sub_mem
    convert m.sub_mem hac habc using 1
    ring
  have hcCop : IsCoprime (Ideal.span {c}) m := by
    have hacCop : IsCoprime (Ideal.span {a * c}) m :=
      isCoprime_span_singleton_of_sub_mem isCoprime_span_singleton_one hac
    rw [← Ideal.span_singleton_mul_span_singleton] at hacCop
    exact hacCop.of_mul_left_right
  exact ⟨c, hc0, hac, hbc, h.mul (RayCongruent.refl hc0 hcCop)⟩
end RayCongruent
def RayIdeal.IsEquivalent
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (F : RealQuadraticFieldData K) (m : Ideal (NumberField.RingOfIntegers K))
    (I J : RayIdeal K m) : Prop :=
  ∃ a b : NumberField.RingOfIntegers K, RayCongruent F m a b ∧
    (I : Ideal (NumberField.RingOfIntegers K)) * Ideal.span {b} =
      (J : Ideal (NumberField.RingOfIntegers K)) * Ideal.span {a}
section IsEquivalent
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  {F : RealQuadraticFieldData K} {m : Ideal (NumberField.RingOfIntegers K)}
protected theorem RayIdeal.IsEquivalent.refl (I : RayIdeal K m) : I.IsEquivalent F m I :=
  ⟨1, 1, RayCongruent.one, rfl⟩
protected theorem RayIdeal.IsEquivalent.symm {I J : RayIdeal K m} (h : I.IsEquivalent F m J) :
    J.IsEquivalent F m I := by
  obtain ⟨a, b, hab, heq⟩ := h
  exact ⟨b, a, hab.symm, heq.symm⟩
protected theorem RayIdeal.IsEquivalent.trans {I J L : RayIdeal K m}
    (h₁ : I.IsEquivalent F m J) (h₂ : J.IsEquivalent F m L) : I.IsEquivalent F m L := by
  obtain ⟨a, b, hab, hIJ⟩ := h₁
  obtain ⟨a', b', hab', hJL⟩ := h₂
  refine ⟨a * a', b * b', hab.mul hab', ?_⟩
  simp only [← Ideal.span_singleton_mul_span_singleton]
  calc
    I.1 * (Ideal.span {b} * Ideal.span {b'}) =
        (I.1 * Ideal.span {b}) * Ideal.span {b'} := (mul_assoc _ _ _).symm
    _ = (J.1 * Ideal.span {a}) * Ideal.span {b'} := by rw [hIJ]
    _ = (J.1 * Ideal.span {b'}) * Ideal.span {a} := by ac_rfl
    _ = (L.1 * Ideal.span {a'}) * Ideal.span {a} := by rw [hJL]
    _ = L.1 * (Ideal.span {a} * Ideal.span {a'}) := by ac_rfl
protected theorem RayIdeal.IsEquivalent.mul {I I' J J' : RayIdeal K m}
    (h : I.IsEquivalent F m I') (h' : J.IsEquivalent F m J') :
    (I * J).IsEquivalent F m (I' * J') := by
  obtain ⟨a, b, hab, hII'⟩ := h
  obtain ⟨a', b', hab', hJJ'⟩ := h'
  refine ⟨a * a', b * b', hab.mul hab', ?_⟩
  simp only [Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton]
  rw [mul_mul_mul_comm I.1 J.1, hII', hJJ', mul_mul_mul_comm]
end IsEquivalent
structure RayClassGroupPresentation
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (F : RealQuadraticFieldData K) (m : Ideal (NumberField.RingOfIntegers K))
    (Class : Type*) [CommGroup Class] where
  classOf : RayIdeal K m → Class
  classOf_mul : ∀ I J, classOf (I * J) = classOf I * classOf J
  classOf_surjective : Function.Surjective classOf
  class_eq_iff : ∀ I J, classOf I = classOf J ↔ I.IsEquivalent F m J
section UnitClass
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  {F : RealQuadraticFieldData K} {m : Ideal (NumberField.RingOfIntegers K)}
  {Class : Type*} [CommGroup Class] (P : RayClassGroupPresentation F m Class)
def RayClassGroupPresentation.classHom : RayIdeal K m →* Class :=
  MonoidHom.mk' P.classOf P.classOf_mul
theorem RayClassGroupPresentation.classOf_one : P.classOf 1 = 1 :=
  P.classHom.map_one
end UnitClass
theorem RayClassGroupPresentation.eq_one_of_modulus_bot
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {F : RealQuadraticFieldData K} {Class : Type*} [CommGroup Class]
    (P : RayClassGroupPresentation F ⊥ Class) (A : Class) : A = 1 := by
  obtain ⟨I, rfl⟩ := P.classOf_surjective A
  rw [I.eq_one_of_modulus_bot, P.classOf_one]
theorem RayClassGroupPresentation.subsingleton_of_modulus_bot
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {F : RealQuadraticFieldData K} {Class : Type*} [CommGroup Class]
    (P : RayClassGroupPresentation F ⊥ Class) : Subsingleton Class := by
  constructor
  intro A B
  exact (P.eq_one_of_modulus_bot A).trans (P.eq_one_of_modulus_bot B).symm
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  {m : Ideal (NumberField.RingOfIntegers K)}
lemma cosetGenerator_ne_zero (F : RealQuadraticFieldData K)
    {γ₀ : NumberField.RingOfIntegers K}
    (hpos : ∀ w : InfinitePlace K, w ≠ F.place → 0 < realEmbeddingAt K w (γ₀ : K)) :
    γ₀ ≠ 0 := by
  obtain ⟨w, hw⟩ := F.exists_ne_place
  intro hzero
  simpa only [hzero, map_zero, lt_self_iff_false] using hpos w hw
end SIC
end
end

section
noncomputable section
open NumberField
namespace SIC
universe u
variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (F : RealQuadraticFieldData K) {m : Ideal (NumberField.RingOfIntegers K)}
variable (m) in
def rayClassCon : Con (RayIdeal K m) where
  r := RayIdeal.IsEquivalent F m
  iseqv := ⟨RayIdeal.IsEquivalent.refl, RayIdeal.IsEquivalent.symm, RayIdeal.IsEquivalent.trans⟩
  mul' := RayIdeal.IsEquivalent.mul
theorem exists_natCast_mem_forall_pos_add (N : Ideal (NumberField.RingOfIntegers K))
    (hN : N ≠ ⊥) (i : NumberField.RingOfIntegers K) :
    ∃ t : ℕ, (t : NumberField.RingOfIntegers K) ∈ N ∧
      ∀ w : InfinitePlace K,
        0 < realEmbeddingAt K w ((i + t : NumberField.RingOfIntegers K) : K) := by
  let n := Ideal.absNorm N
  have hn : 0 < n := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hN)
  obtain ⟨M, hM⟩ := Finite.exists_le
    (fun w : InfinitePlace K ↦ -realEmbeddingAt K w (i : K))
  obtain ⟨k, hk⟩ := exists_nat_gt M
  refine ⟨k * n, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact N.mul_mem_left (k : NumberField.RingOfIntegers K) (Ideal.absNorm_mem N)
  · intro w
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hw := (hM w).trans_lt hk
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    nlinarith
theorem RayIdeal.exists_mem_sub_one_mem_forall_pos (I : RayIdeal K m) :
    ∃ α : NumberField.RingOfIntegers K, α ∈ I.1 ∧ α - 1 ∈ m ∧
      ∀ w : InfinitePlace K, 0 < realEmbeddingAt K w (α : K) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.mp I.2.2
  by_cases hm : m = ⊥
  · have hj0 : j = 0 := by simpa only [hm, Ideal.mem_bot] using hj
    have hi1 : i = 1 := by simpa only [hj0, add_zero] using hij
    refine ⟨1, hi1 ▸ hi, ?_, ?_⟩
    · simp
    · intro w
      simp only [map_one, zero_lt_one]
  · have hN : I.1 * m ≠ ⊥ := fun h ↦ hm ((Ideal.mul_eq_bot.mp h).resolve_left I.2.1)
    obtain ⟨t, ht, hpos⟩ := exists_natCast_mem_forall_pos_add (I.1 * m) hN i
    refine ⟨i + t, I.1.add_mem hi (Ideal.mul_le_left ht), ?_, hpos⟩
    have hi' : i - 1 ∈ m := by
      rw [← hij, sub_add_cancel_left]
      exact m.neg_mem hj
    convert m.add_mem hi' (Ideal.mul_le_right ht) using 1
    ring
theorem RayIdeal.exists_mul_isEquivalent_one (I : RayIdeal K m) :
    ∃ J : RayIdeal K m, (I * J).IsEquivalent F m 1 := by
  obtain ⟨α, hαI, hαm, hαpos⟩ := I.exists_mem_sub_one_mem_forall_pos
  have hα0 : α ≠ 0 := cosetGenerator_ne_zero F (fun w _ ↦ hαpos w)
  have h1 : IsCoprime (Ideal.span {1}) m := isCoprime_span_singleton_one
  have hαcop := isCoprime_span_singleton_of_sub_mem h1 hαm
  obtain ⟨J₀, hJ₀⟩ := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem I.1).mpr hαI)
  have hJ0 : J₀ ≠ ⊥ := by
    intro h
    apply hα0
    apply Ideal.span_singleton_eq_bot.mp
    rw [hJ₀, h, Ideal.mul_bot]
  have hJcop : IsCoprime J₀ m := (hJ₀ ▸ hαcop).of_mul_left_right
  refine ⟨⟨J₀, hJ0, hJcop⟩, α, 1, ⟨hαcop, hαm, ?_⟩, ?_⟩
  · intro w _
    simpa only [map_one, mul_one] using hαpos w
  · rw [Submonoid.coe_mul, RayIdeal.coe_one, Ideal.span_singleton_one,
      Ideal.mul_top, Ideal.top_mul]
    exact hJ₀.symm
theorem isUnit_rayClassCon_quotient (A : (rayClassCon F m).Quotient) : IsUnit A := by
  induction A using Con.induction_on with
  | H I =>
    obtain ⟨J, hJ⟩ := I.exists_mul_isEquivalent_one F
    apply IsUnit.of_mul_eq_one (J : (rayClassCon F m).Quotient)
    rw [← Con.coe_mul, ← Con.coe_one]
    exact (Con.eq (rayClassCon F m)).mpr hJ
variable (m) in
def RayClassQuotient : Type u := (rayClassCon F m).Quotient
instance RayClassQuotient.instCommGroup : CommGroup (RayClassQuotient F m) :=
  commGroupOfIsUnit (M := (rayClassCon F m).Quotient) (isUnit_rayClassCon_quotient F)
variable (m) in
def RayClassQuotient.mk (I : RayIdeal K m) : RayClassQuotient F m :=
  (rayClassCon F m).mk' I
theorem RayClassQuotient.mk_mul (I J : RayIdeal K m) :
    RayClassQuotient.mk F m (I * J) = RayClassQuotient.mk F m I * RayClassQuotient.mk F m J :=
  map_mul (rayClassCon F m).mk' I J
theorem RayClassQuotient.mk_surjective : Function.Surjective (RayClassQuotient.mk F m) :=
  Con.mk'_surjective (c := rayClassCon F m)
theorem RayClassQuotient.mk_eq_mk (I J : RayIdeal K m) :
    RayClassQuotient.mk F m I = RayClassQuotient.mk F m J ↔ I.IsEquivalent F m J :=
  Con.eq (rayClassCon F m)
private noncomputable def rayIdealOrdinaryClass (I : RayIdeal K m) :
    ClassGroup (NumberField.RingOfIntegers K) :=
  ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.ne_bot⟩
private noncomputable def rayIdealClassRepresentative
    (c : ClassGroup (NumberField.RingOfIntegers K)) : RayIdeal K m :=
  by
    classical
    exact if h : ∃ I : RayIdeal K m, rayIdealOrdinaryClass I = c then h.choose else 1
omit [NumberField.IsTotallyReal K] in
private theorem rayIdealOrdinaryClass_classRepresentative (I : RayIdeal K m) :
    rayIdealOrdinaryClass
        (rayIdealClassRepresentative (m := m) (rayIdealOrdinaryClass I)) =
      rayIdealOrdinaryClass I := by
  classical
  rw [rayIdealClassRepresentative, dite_eq_left ⟨I, rfl⟩]
  exact (Classical.choose_spec (⟨I, rfl⟩ :
    ∃ J : RayIdeal K m, rayIdealOrdinaryClass J = rayIdealOrdinaryClass I))
private structure RayClassFiniteWitness (I : RayIdeal K m) where
  a : NumberField.RingOfIntegers K
  b : NumberField.RingOfIntegers K
  a_ne_zero : a ≠ 0
  b_ne_zero : b ≠ 0
  a_isCoprime : IsCoprime (Ideal.span {a}) m
  b_isCoprime : IsCoprime (Ideal.span {b}) m
  ideal_eq : Ideal.span {a} * I.1 =
    Ideal.span {b} *
      (rayIdealClassRepresentative (m := m) (rayIdealOrdinaryClass I)).1
private noncomputable def rayClassFiniteWitness (I : RayIdeal K m) :
    RayClassFiniteWitness I :=
  Classical.choice <| by
    let J := rayIdealClassRepresentative (m := m) (rayIdealOrdinaryClass I)
    obtain ⟨a, b, ha, hb, hacop, hbcop, hab⟩ :=
      exists_isCoprime_generators_mul_eq_of_class_eq I.ne_bot J.ne_bot I.isCoprime J.isCoprime
        (rayIdealOrdinaryClass_classRepresentative I).symm
    exact ⟨⟨a, b, ha, hb, hacop, hbcop, hab⟩⟩
private noncomputable def rayClassRepresentative (A : RayClassQuotient F m) : RayIdeal K m :=
  Function.surjInv (RayClassQuotient.mk_surjective F) A
private theorem rayClassRepresentative_mk (A : RayClassQuotient F m) :
    RayClassQuotient.mk F m (rayClassRepresentative F A) = A :=
  Function.rightInverse_surjInv (RayClassQuotient.mk_surjective F) A
private abbrev RayClassFiniteCode :=
  ClassGroup (NumberField.RingOfIntegers K) ×
    (NumberField.RingOfIntegers K ⧸ m) ×
    (NumberField.RingOfIntegers K ⧸ m) ×
    (InfinitePlace K → Bool) × (InfinitePlace K → Bool)
private def rayClassGeneratorSigns (a : NumberField.RingOfIntegers K) : InfinitePlace K → Bool :=
  fun w ↦ decide (0 < realEmbeddingAt K w (a : K))
private noncomputable def rayClassFiniteCode (A : RayClassQuotient F m) :
    RayClassFiniteCode (K := K) (m := m) :=
  let I := rayClassRepresentative F A
  let h := rayClassFiniteWitness I
  (rayIdealOrdinaryClass I, Ideal.Quotient.mk m h.a, Ideal.Quotient.mk m h.b,
    rayClassGeneratorSigns h.a, rayClassGeneratorSigns h.b)
private theorem mul_pos_of_pos_decide_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : decide (0 < x) = decide (0 < y)) : 0 < x * y := by
  have hpos : 0 < x ↔ 0 < y := decide_eq_decide.mp hxy
  rw [mul_pos_iff]
  by_cases hxpos : 0 < x
  · exact Or.inl ⟨hxpos, hpos.mp hxpos⟩
  · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp hxpos) hx,
      lt_of_le_of_ne (not_lt.mp (hpos.not.mp hxpos)) hy⟩
variable (m) in
def rayClassQuotientPresentation : RayClassGroupPresentation F m (RayClassQuotient F m) where
  classOf := RayClassQuotient.mk F m
  classOf_mul := RayClassQuotient.mk_mul F
  classOf_surjective := RayClassQuotient.mk_surjective F
  class_eq_iff := RayClassQuotient.mk_eq_mk F
private theorem rayClassFiniteCode_injective :
    Function.Injective (rayClassFiniteCode (m := m) F) := by
  intro A B hcode
  let I := rayClassRepresentative F A
  let J := rayClassRepresentative F B
  let hI := rayClassFiniteWitness I
  let hJ := rayClassFiniteWitness J
  have hclass : rayIdealOrdinaryClass I = rayIdealOrdinaryClass J :=
    congrArg (fun c : RayClassFiniteCode (K := K) (m := m) ↦ c.1) hcode
  have ha : Ideal.Quotient.mk m hI.a = Ideal.Quotient.mk m hJ.a :=
    congrArg (fun c : RayClassFiniteCode (K := K) (m := m) ↦ c.2.1) hcode
  have hb : Ideal.Quotient.mk m hI.b = Ideal.Quotient.mk m hJ.b :=
    congrArg (fun c : RayClassFiniteCode (K := K) (m := m) ↦ c.2.2.1) hcode
  have hsignA : rayClassGeneratorSigns hI.a = rayClassGeneratorSigns hJ.a :=
    congrArg (fun c : RayClassFiniteCode (K := K) (m := m) ↦ c.2.2.2.1) hcode
  have hsignB : rayClassGeneratorSigns hI.b = rayClassGeneratorSigns hJ.b :=
    congrArg (fun c : RayClassFiniteCode (K := K) (m := m) ↦ c.2.2.2.2) hcode
  rw [← rayClassRepresentative_mk F A, ← rayClassRepresentative_mk F B]
  apply (RayClassQuotient.mk_eq_mk F I J).mpr
  refine ⟨hJ.a * hI.b, hI.a * hJ.b, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton]
    exact hJ.a_isCoprime.mul_left hI.b_isCoprime
  · have ha' : hJ.a - hI.a ∈ m := by
      simpa only [neg_sub] using
        m.neg_mem ((Ideal.Quotient.mk_eq_mk_iff_sub_mem hI.a hJ.a).mp ha)
    exact m.mul_sub_mul_mem ha'
      ((Ideal.Quotient.mk_eq_mk_iff_sub_mem hI.b hJ.b).mp hb)
  · intro w _
    have haI : realEmbeddingAt K w (hI.a : K) ≠ 0 :=
      realEmbeddingAt_coe_ne_zero hI.a_ne_zero w
    have haJ : realEmbeddingAt K w (hJ.a : K) ≠ 0 :=
      realEmbeddingAt_coe_ne_zero hJ.a_ne_zero w
    have hbI : realEmbeddingAt K w (hI.b : K) ≠ 0 :=
      realEmbeddingAt_coe_ne_zero hI.b_ne_zero w
    have hbJ : realEmbeddingAt K w (hJ.b : K) ≠ 0 :=
      realEmbeddingAt_coe_ne_zero hJ.b_ne_zero w
    have hapos : 0 < realEmbeddingAt K w (hJ.a : K) *
        realEmbeddingAt K w (hI.a : K) :=
      mul_pos_of_pos_decide_eq haJ haI (congrFun hsignA w).symm
    have hbpos : 0 < realEmbeddingAt K w (hI.b : K) *
        realEmbeddingAt K w (hJ.b : K) :=
      mul_pos_of_pos_decide_eq hbI hbJ (congrFun hsignB w)
    simpa only [map_mul, mul_mul_mul_comm] using mul_pos hapos hbpos
  · simp only [← Ideal.span_singleton_mul_span_singleton]
    calc
      I.1 * (Ideal.span {hI.a} * Ideal.span {hJ.b}) =
          (Ideal.span {hI.a} * I.1) * Ideal.span {hJ.b} := by ac_rfl
      _ = (Ideal.span {hI.b} *
            (rayIdealClassRepresentative (m := m) (rayIdealOrdinaryClass I)).1) *
            Ideal.span {hJ.b} := by rw [hI.ideal_eq]
      _ = (Ideal.span {hJ.b} *
            (rayIdealClassRepresentative (m := m) (rayIdealOrdinaryClass J)).1) *
            Ideal.span {hI.b} := by rw [hclass]; ac_rfl
      _ = (Ideal.span {hJ.a} * J.1) * Ideal.span {hI.b} := by rw [hJ.ideal_eq]
      _ = J.1 * (Ideal.span {hJ.a} * Ideal.span {hI.b}) := by ac_rfl
noncomputable instance RayClassQuotient.instFinite : Finite (RayClassQuotient F m) := by
  by_cases hm : m = ⊥
  · subst m
    apply Finite.of_injective (fun _ : RayClassQuotient F ⊥ ↦ ())
    intro A B _
    exact @Subsingleton.elim _
      (rayClassQuotientPresentation F ⊥).subsingleton_of_modulus_bot A B
  · let _ : NeZero m := ⟨hm⟩
    exact Finite.of_injective (rayClassFiniteCode F) (rayClassFiniteCode_injective F)
end SIC
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors
namespace SIC
universe u
variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (F : RealQuadraticFieldData K) {m : Ideal (𝓞 K)}
theorem RayCongruent.unitEmbedding_mem_congruent
    {a b : 𝓞 K} (h : RayCongruent F m a b) {c : Kˣ} (hc : (c : K) * b = a) :
    NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c ∈
      IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m := by
  obtain ⟨d, hd, had, hbd, _⟩ := h.exists_common_normalizer
  have had0 : (a * d : 𝓞 K) ≠ 0 := mul_ne_zero h.ne_zero_left hd
  have hbd0 : (b * d : 𝓞 K) ≠ 0 := mul_ne_zero h.ne_zero_right hd
  let ua : Kˣ := Units.mk0 ((a * d : 𝓞 K) : K)
    (RingOfIntegers.coe_eq_zero_iff.not.mpr had0)
  let ub : Kˣ := Units.mk0 ((b * d : 𝓞 K) : K)
    (RingOfIntegers.coe_eq_zero_iff.not.mpr hbd0)
  have hcu : c = ua * ub⁻¹ := by
    have hmul : c * ub = ua := by
      apply Units.ext
      change (c : K) * ((b * d : 𝓞 K) : K) = ((a * d : 𝓞 K) : K)
      simp only [map_mul]
      calc
        (c : K) * ((b : K) * (d : K)) =
            ((c : K) * (b : K)) * (d : K) := by ring
        _ = (a : K) * (d : K) := by rw [hc]
    calc
      c = (c * ub) * ub⁻¹ := by simp
      _ = ua * ub⁻¹ := by rw [hmul]
  apply (IdeleGroup.mem_congruentSubgroup_iff (InfinitePlace.raySupport F.place) m _).mpr
  constructor
  · intro w
    rw [IdeleGroup.infiniteComponent_unitEmbedding,
      InfinitePlace.units_map_mem_rayUnitGroup_iff]
    by_cases hw : w = F.place
    · exact Or.inl (by simp [InfinitePlace.raySupport, hw])
    · right
      have hpos := h.pos w hw
      have hcb := congrArg (realEmbeddingAt K w) hc
      simp only [map_mul] at hcb
      rw [← hcb, mul_assoc] at hpos
      have hbnonneg : 0 ≤ realEmbeddingAt K w (b : K) *
          realEmbeddingAt K w (b : K) := mul_self_nonneg _
      exact pos_of_mul_pos_left hpos hbnonneg
  · intro v hv
    rw [IdeleGroup.finiteComponent_unitEmbedding, hcu, map_mul, map_inv]
    have hua : Units.map (algebraMap K (v.adicCompletion K)) ua ∈
        FinitePlace.rayUnitGroup m v :=
      FinitePlace.units_map_mem_rayUnitGroup_of_sub_one_mem (by simp [ua]) had hv
    have hub : Units.map (algebraMap K (v.adicCompletion K)) ub ∈
        FinitePlace.rayUnitGroup m v :=
      FinitePlace.units_map_mem_rayUnitGroup_of_sub_one_mem (by simp [ub]) hbd hv
    exact (FinitePlace.rayUnitGroup m v).mul_mem hua
      ((FinitePlace.rayUnitGroup m v).inv_mem hub)
private theorem RayIdeal.exists_congruent_unitEmbedding_of_isEquivalent
    {I J : RayIdeal K m} (h : I.IsEquivalent F m J) :
    ∃ c : Kˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c ∈
        IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m ∧
      ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) *
          ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  obtain ⟨a, b, hab, hIJ⟩ := h
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_eq_zero_iff.not.mpr hab.ne_zero_left
  have hb0 : (b : K) ≠ 0 := RingOfIntegers.coe_eq_zero_iff.not.mpr hab.ne_zero_right
  let ua : Kˣ := Units.mk0 (a : K) ha0
  let ub : Kˣ := Units.mk0 (b : K) hb0
  let c : Kˣ := ua * ub⁻¹
  have hc : (c : K) * b = a := by
    change ((ua : K) * (ub : K)⁻¹) * (b : K) = (a : K)
    simp [ua, ub, hb0]
  refine ⟨c, hab.unitEmbedding_mem_congruent F hc, ?_⟩
  have hfrac :
      ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) =
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) := by
    simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] using
      congrArg (fun L : Ideal (𝓞 K) ↦ (L : FractionalIdeal (𝓞 K)⁰ K)) hIJ
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) := by
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton, hc]
  rw [hspan] at hfrac
  have hmul :
      ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) =
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) *
          ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) := by
    calc
      _ = _ := hfrac
      _ = _ := by ac_rfl
  exact mul_right_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0) hmul
theorem RayIdeal.isEquivalent_of_unitEmbedding_mem (hm : m ≠ ⊥) {I J : RayIdeal K m} {c : Kˣ}
    (hc : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c ∈
      IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m)
    (hIJ : ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    I.IsEquivalent F m J := by
  obtain ⟨b, hbJ, hbm, hbpos⟩ := J.exists_mem_sub_one_mem_forall_pos
  have hcbmem : (c : K) * (b : K) ∈
      ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hIJ]
    exact FractionalIdeal.mem_singleton_mul.mpr
      ⟨(b : K), FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hbJ, rfl⟩
  obtain ⟨a, haI, haeq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hcbmem
  have hca : (c : K) * (b : K) = (a : K) := haeq.symm
  have hfin (v : HeightOneSpectrum (𝓞 K))
      (hv : FinitePlace.modulusExponent m v ≠ 0) :
      Units.map (algebraMap K (v.adicCompletion K)) c ∈ FinitePlace.rayUnitGroup m v := by
    have hcv := ((IdeleGroup.mem_congruentSubgroup_iff
      (InfinitePlace.raySupport F.place) m _).mp hc).2 v hv
    simpa only [IdeleGroup.finiteComponent_unitEmbedding] using hcv
  have habm : a - b ∈ m :=
    FinitePlace.sub_mem_of_units_map_mem_rayUnitGroup hm hca hfin
  have ham : a - 1 ∈ m := by
    convert m.add_mem habm hbm using 1; ring
  have hacop : IsCoprime (Ideal.span {a}) m :=
    isCoprime_span_singleton_of_sub_mem isCoprime_span_singleton_one ham
  have hpos : ∀ w : InfinitePlace K, w ≠ F.place →
      0 < realEmbeddingAt K w (a : K) * realEmbeddingAt K w (b : K) := by
    intro w hw
    have hcp : 0 < realEmbeddingAt K w (c : K) := by
      have hcw := ((IdeleGroup.mem_congruentSubgroup_iff
        (InfinitePlace.raySupport F.place) m _).mp hc).1 w
      exact ((InfinitePlace.units_map_mem_rayUnitGroup_iff
        (InfinitePlace.raySupport F.place) w c).mp
        (by simpa only [IdeleGroup.infiniteComponent_unitEmbedding] using hcw)).resolve_left
          (by simpa [InfinitePlace.raySupport] using hw)
    rw [← hca, map_mul]
    exact mul_pos (mul_pos hcp (hbpos w)) (hbpos w)
  refine ⟨a, b, ⟨hacop, habm, hpos⟩, ?_⟩
  apply FractionalIdeal.coeIdeal_injective (K := K)
  simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
  calc
    ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) =
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) := by rw [hIJ]
    _ = ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c : K) * b) := by
      rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
      ac_rfl
    _ = ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) := by rw [hca]
def RayIdeal.toFractionalIdeal : RayIdeal K m →* (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  toFun I := Units.mk0 ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr I.ne_bot)
  map_one' := by
    apply Units.ext
    simp only [RayIdeal.coe_one, FractionalIdeal.coeIdeal_top, Units.val_mk0, Units.val_one]
  map_mul' := by
    intro I J
    apply Units.ext
    simp only [Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul, Units.val_mk0, Units.val_mul]
omit [NumberField.IsTotallyReal K] in
@[simp]
theorem RayIdeal.coe_toFractionalIdeal (I : RayIdeal K m) :
    ((RayIdeal.toFractionalIdeal I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) = ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl
def RayIdeal.idele : RayIdeal K m →* NumberField.IdeleGroup (𝓞 K) K :=
  IdeleGroup.ofFractionalIdeal.comp RayIdeal.toFractionalIdeal
omit [NumberField.IsTotallyReal K] in
@[simp]
theorem RayIdeal.toFractionalIdeal_idele (I : RayIdeal K m) :
    IdeleGroup.toFractionalIdeal (RayIdeal.idele I) = RayIdeal.toFractionalIdeal I := by
  exact IdeleGroup.toFractionalIdeal_ofFractionalIdeal _
omit [NumberField.IsTotallyReal K] in
private theorem RayIdeal.count_eq_zero_of_modulusExponent_ne_zero
    (I : RayIdeal K m) (v : HeightOneSpectrum (𝓞 K))
    (hv : FinitePlace.modulusExponent m v ≠ 0) :
    FractionalIdeal.count K v ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have hnot : ¬v.asIdeal ∣ (I : Ideal (𝓞 K)) :=
    FinitePlace.not_dvd_of_isCoprime I.isCoprime hv
  rw [FractionalIdeal.count_coe K v I.ne_bot]
  exact_mod_cast not_not.mp
    ((Associates.count_ne_zero_iff_dvd I.ne_bot v.irreducible).not.mpr hnot)
theorem RayIdeal.idele_mem_congruent (I : RayIdeal K m) :
    RayIdeal.idele I ∈ IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m := by
  apply IdeleGroup.ofFractionalIdeal_mem_congruentSubgroup
    (InfinitePlace.raySupport F.place) m
  apply FractionalIdeal.mem_primeTo_iff.mpr
  intro v hv
  simpa only [RayIdeal.coe_toFractionalIdeal] using
    I.count_eq_zero_of_modulusExponent_ne_zero v (FinitePlace.mem_modulusSupport.mp hv)
variable (m) in
abbrev RayIdeleClassQuotient : Type u :=
  NumberField.IdeleClassGroup (𝓞 K) K ⧸
    IdeleClassGroup.raySubgroup (InfinitePlace.raySupport F.place) m
def RayIdeleClassQuotient.mk (m : Ideal (𝓞 K)) :
    NumberField.IdeleGroup (𝓞 K) K →* RayIdeleClassQuotient F m :=
  (QuotientGroup.mk' (IdeleClassGroup.raySubgroup (InfinitePlace.raySupport F.place) m)).comp
    (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K))
@[simp]
theorem RayIdeleClassQuotient.mk_apply (x : NumberField.IdeleGroup (𝓞 K) K) :
    RayIdeleClassQuotient.mk F m x =
      ((x : NumberField.IdeleClassGroup (𝓞 K) K) : RayIdeleClassQuotient F m) :=
  rfl
@[simp]
theorem RayIdeleClassQuotient.mk_unitEmbedding (c : Kˣ) :
    RayIdeleClassQuotient.mk F m (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c) = 1 := by
  rw [RayIdeleClassQuotient.mk_apply, IdeleClassGroup.coe_unitEmbedding]
  rfl
def RayIdeal.ideleClass : RayIdeal K m →* RayIdeleClassQuotient F m :=
  (RayIdeleClassQuotient.mk F m).comp RayIdeal.idele
private theorem congruent_ideleClass_eq_of_toFractionalIdeal_eq
    {x y : NumberField.IdeleGroup (𝓞 K) K}
    (hx : x ∈ IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m)
    (hy : y ∈ IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m)
    (hxy : IdeleGroup.toFractionalIdeal x = IdeleGroup.toFractionalIdeal y) :
    RayIdeleClassQuotient.mk F m x = RayIdeleClassQuotient.mk F m y := by
  apply QuotientGroup.eq.mpr
  apply (IdeleClassGroup.mem_raySubgroup_iff (InfinitePlace.raySupport F.place) m _).mpr
  refine ⟨x⁻¹ * y, ?_, ?_⟩
  · have hray := IdeleGroup.mul_inv_mem_raySubgroup
      (InfinitePlace.raySupport F.place) m hy hx hxy.symm
    simpa only [mul_comm] using hray
  · simp
theorem RayIdeal.ideleClass_eq_of_isEquivalent {I J : RayIdeal K m}
    (h : I.IsEquivalent F m J) : RayIdeal.ideleClass F I = RayIdeal.ideleClass F J := by
  obtain ⟨c, hc, hIJ⟩ := I.exists_congruent_unitEmbedding_of_isEquivalent F h
  have hideal : IdeleGroup.toFractionalIdeal (RayIdeal.idele I) =
      IdeleGroup.toFractionalIdeal
        (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c * RayIdeal.idele J) := by
    apply Units.ext
    simpa only [map_mul, RayIdeal.toFractionalIdeal_idele,
      RayIdeal.coe_toFractionalIdeal, IdeleGroup.coe_toFractionalIdeal_unitEmbedding,
      Units.val_mul] using hIJ
  have hclass := congruent_ideleClass_eq_of_toFractionalIdeal_eq F
    (RayIdeal.idele_mem_congruent F I)
    ((IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m).mul_mem hc
      (RayIdeal.idele_mem_congruent F J)) hideal
  simpa only [RayIdeal.ideleClass, MonoidHom.comp_apply, map_mul,
    RayIdeleClassQuotient.mk_unitEmbedding, one_mul] using hclass
def RayClassQuotient.toIdeleClassQuotient (m : Ideal (𝓞 K)) :
    RayClassQuotient F m →* RayIdeleClassQuotient F m :=
  Con.lift (rayClassCon F m) (RayIdeal.ideleClass F) fun _ _ h ↦
    RayIdeal.ideleClass_eq_of_isEquivalent F h
@[simp]
theorem RayClassQuotient.toIdeleClassQuotient_mk (I : RayIdeal K m) :
    RayClassQuotient.toIdeleClassQuotient F m (RayClassQuotient.mk F m I) =
      RayIdeal.ideleClass F I :=
  rfl
omit [NumberField.IsTotallyReal K] in
private theorem RayIdeal.fractional_eq_of_principal_idele_relation
    (I J : RayIdeal K m) {u : NumberField.IdeleGroup (𝓞 K) K}
    (hu : IdeleGroup.toFractionalIdeal u = 1) {c : Kˣ}
    (hc : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c =
      u⁻¹ * ((RayIdeal.idele I)⁻¹ * RayIdeal.idele J)) :
    ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c⁻¹ : Kˣ) : K) *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hfrac : IdeleGroup.toFractionalIdeal
      (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c) =
      (RayIdeal.toFractionalIdeal I)⁻¹ * RayIdeal.toFractionalIdeal J := by
    rw [hc]
    simp only [map_mul, map_inv, hu, inv_one, one_mul,
      RayIdeal.toFractionalIdeal_idele]
  have hfrac' : RayIdeal.toFractionalIdeal I =
      IdeleGroup.toFractionalIdeal
        (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c⁻¹) *
        RayIdeal.toFractionalIdeal J := by
    rw [map_inv, map_inv, hfrac]
    simp [mul_inv_rev, mul_comm]
  have h := congrArg (fun z : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
    (z : FractionalIdeal (𝓞 K)⁰ K)) hfrac'
  simpa only [RayIdeal.coe_toFractionalIdeal, Units.val_mul,
    IdeleGroup.coe_toFractionalIdeal_unitEmbedding] using h
private theorem RayIdeal.isEquivalent_of_ray_idele_relation (hm : m ≠ ⊥)
    (I J : RayIdeal K m) {u : NumberField.IdeleGroup (𝓞 K) K}
    (hu : u ∈ IdeleGroup.raySubgroup (InfinitePlace.raySupport F.place) m)
    {c : Kˣ} (hceq : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c =
      u⁻¹ * ((RayIdeal.idele I)⁻¹ * RayIdeal.idele J)) :
    I.IsEquivalent F m J := by
  have hccong : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c ∈
      IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m := by
    rw [hceq]
    exact (IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m).mul_mem
      ((IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m).inv_mem
        (IdeleGroup.raySubgroup_le_congruentSubgroup (InfinitePlace.raySupport F.place) m hu))
      ((IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m).mul_mem
        ((IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m).inv_mem
          (RayIdeal.idele_mem_congruent F I))
        (RayIdeal.idele_mem_congruent F J))
  have huideal : IdeleGroup.toFractionalIdeal u = 1 := by
    have hker : u ∈ IdeleGroup.congruentSubgroup
        (InfinitePlace.raySupport F.place) m ⊓ IdeleGroup.toFractionalIdeal.ker := by
      rw [IdeleGroup.congruentSubgroup_inf_ker_toFractionalIdeal]
      exact hu
    exact MonoidHom.mem_ker.mp hker.2
  have hIJ := RayIdeal.fractional_eq_of_principal_idele_relation I J huideal hceq
  have hrel : I.IsEquivalent F m J := by
    apply RayIdeal.isEquivalent_of_unitEmbedding_mem F hm (I := I) (J := J) (c := c⁻¹)
    · simpa only [map_inv] using (IdeleGroup.congruentSubgroup
        (InfinitePlace.raySupport F.place) m).inv_mem hccong
    · exact hIJ
  exact hrel
theorem RayClassQuotient.toIdeleClassQuotient_injective (hm : m ≠ ⊥) :
    Function.Injective (RayClassQuotient.toIdeleClassQuotient F m) := by
  intro A B h
  obtain ⟨I, rfl⟩ := RayClassQuotient.mk_surjective F A
  obtain ⟨J, rfl⟩ := RayClassQuotient.mk_surjective F B
  rw [RayClassQuotient.toIdeleClassQuotient_mk,
    RayClassQuotient.toIdeleClassQuotient_mk] at h
  have hray := QuotientGroup.eq.mp h
  obtain ⟨u, hu, huclass⟩ :=
    (IdeleClassGroup.mem_raySubgroup_iff (InfinitePlace.raySupport F.place) m _).mp hray
  have hclass : (u : NumberField.IdeleClassGroup (𝓞 K) K) =
      ((RayIdeal.idele I)⁻¹ * RayIdeal.idele J :
        NumberField.IdeleGroup (𝓞 K) K) := by
    simpa only [RayIdeal.ideleClass, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using huclass
  have hp : u⁻¹ * ((RayIdeal.idele I)⁻¹ * RayIdeal.idele J) ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K := QuotientGroup.eq.mp hclass
  obtain ⟨c, hc⟩ := hp
  have hceq : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c =
      u⁻¹ * ((RayIdeal.idele I)⁻¹ * RayIdeal.idele J) := hc
  exact (RayClassQuotient.mk_eq_mk F I J).mpr
    (RayIdeal.isEquivalent_of_ray_idele_relation F hm I J hu hceq)
private theorem ofFractionalIdeal_ideleClass_mem_range (hm : m ≠ ⊥)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m)) :
    RayIdeleClassQuotient.mk F m (IdeleGroup.ofFractionalIdeal J) ∈
        (RayClassQuotient.toIdeleClassQuotient F m).range := by
  let f := RayClassQuotient.toIdeleClassQuotient F m
  let q := (RayIdeleClassQuotient.mk F m).comp IdeleGroup.ofFractionalIdeal
  obtain ⟨T, hT, hclosure⟩ := FractionalIdeal.exists_finset_mem_closure J
  have hgen : (primeFractionalIdeal K '' (T : Set (HeightOneSpectrum (𝓞 K)))) ⊆
      (f.range.comap q : Set _) := by
    rintro _ ⟨v, hv, rfl⟩
    have hvS : v ∉ FinitePlace.modulusSupport m := by
      intro hvS
      exact hT v hv ((FractionalIdeal.mem_primeTo_iff.mp hJ) v hvS)
    let I : RayIdeal K m := ⟨v.asIdeal, v.ne_bot,
      (FinitePlace.isCoprime_iff_modulusExponent_eq_zero hm v).mpr
        (by simpa using (FinitePlace.mem_modulusSupport).not.mp hvS)⟩
    exact ⟨RayClassQuotient.mk F m I, rfl⟩
  exact ((Subgroup.closure_le _).mpr hgen) hclosure
theorem RayClassQuotient.toIdeleClassQuotient_surjective (hm : m ≠ ⊥) :
    Function.Surjective (RayClassQuotient.toIdeleClassQuotient F m) := by
  intro z
  obtain ⟨c, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleClassGroup.raySubgroup (InfinitePlace.raySupport F.place) m) z
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) c
  obtain ⟨a, hy⟩ := IdeleGroup.exists_unitEmbedding_mul_mem_congruentSubgroup
    (InfinitePlace.raySupport F.place) m x
  let y := NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a * x
  let J := IdeleGroup.toFractionalIdeal y
  have hcount (v : HeightOneSpectrum (𝓞 K))
      (hv : FinitePlace.modulusExponent m v ≠ 0) :
      FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
    IdeleGroup.count_toFractionalIdeal_eq_zero_of_finite_ray m
      ((IdeleGroup.mem_congruentSubgroup_iff (InfinitePlace.raySupport F.place) m _).mp hy).2
      v hv
  have hJprime : J ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m) :=
    FractionalIdeal.mem_primeTo_iff.mpr (fun v hv ↦
      hcount v (FinitePlace.mem_modulusSupport.mp hv))
  have hJmem : IdeleGroup.ofFractionalIdeal J ∈
      IdeleGroup.congruentSubgroup (InfinitePlace.raySupport F.place) m :=
    IdeleGroup.ofFractionalIdeal_mem_congruentSubgroup
      (InfinitePlace.raySupport F.place) m hJprime
  have hsame := congruent_ideleClass_eq_of_toFractionalIdeal_eq F hy hJmem
    (by simp only [y, J, IdeleGroup.toFractionalIdeal_ofFractionalIdeal])
  have hrange := ofFractionalIdeal_ideleClass_mem_range F hm J hJprime
  have hxy : RayIdeleClassQuotient.mk F m x = RayIdeleClassQuotient.mk F m y := by
    simp only [y, map_mul, RayIdeleClassQuotient.mk_unitEmbedding, one_mul]
  rw [← hsame, ← hxy] at hrange
  exact (MonoidHom.mem_range).mp hrange
variable (m) in
def RayClassQuotient.ideleClassEquiv (hm : m ≠ ⊥) :
    RayIdeleClassQuotient F m ≃* RayClassQuotient F m :=
  (MulEquiv.ofBijective (RayClassQuotient.toIdeleClassQuotient F m)
    ⟨RayClassQuotient.toIdeleClassQuotient_injective F hm,
      RayClassQuotient.toIdeleClassQuotient_surjective F hm⟩).symm
theorem RayIdeleClassQuotient.instFinite (hm : m ≠ ⊥) :
    Finite (RayIdeleClassQuotient F m) := by
  exact Finite.of_equiv (RayClassQuotient F m)
    (RayClassQuotient.ideleClassEquiv F m hm).symm.toEquiv
theorem IdeleClassGroup.raySubgroup_finiteIndex (hm : m ≠ ⊥) :
    (IdeleClassGroup.raySubgroup (InfinitePlace.raySupport F.place) m).FiniteIndex := by
  let : Finite (RayIdeleClassQuotient F m) := RayIdeleClassQuotient.instFinite F hm
  exact Subgroup.finiteIndex_of_finite_quotient
end SIC
end
end

section
namespace SIC
open NumberField IsDedekindDomain
namespace FinitePlace
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
def SplitsCompletely (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L
variable {L}
theorem splitsCompletely_iff [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    SplitsCompletely L v ↔
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (𝓞 L) (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (L ≃ₐ[K] L),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (L ≃ₐ[K] L),
    IsGalois.card_aut_eq_finrank K L] at hfund
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  constructor
  · intro hs
    unfold SplitsCompletely at hs
    rw [← hs] at hfund hn
    have hprod : w.asIdeal.ramificationIdx (𝓞 K) *
        w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hn
      simpa only [mul_one] using hfund
    constructor
    · exact Nat.eq_one_of_mul_eq_one_left (by simpa [mul_comm] using hprod)
    · exact Nat.eq_one_of_mul_eq_one_left hprod
  · rintro ⟨he, hf⟩
    unfold SplitsCompletely
    simpa only [he, hf, one_mul, mul_one] using hfund
theorem SplitsCompletely.absNorm_eq [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    (hv : SplitsCompletely L v) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal := by
  have hf := ((splitsCompletely_iff v w).mp hv).2
  simpa only [hf, pow_one] using (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
end FinitePlace
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
theorem IsFrobeniusAt.eq_one_iff_splitsCompletely [IsGalois K L] {g : L ≃ₐ[K] L}
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hg : IsFrobeniusAt K L g v.asIdeal w.asIdeal)
    (hw : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    g = 1 ↔ FinitePlace.SplitsCompletely L v := by
  let : w.asIdeal.LiesOver v.asIdeal := hg.liesOver
  calc
    g = 1 ↔ orderOf g = 1 := orderOf_eq_one_iff.symm
    _ ↔ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by rw [hg.orderOf_eq_inertiaDeg hw]
    _ ↔ FinitePlace.SplitsCompletely L v := by rw [FinitePlace.splitsCompletely_iff v w, hw]; simp
theorem IsFrobeniusAt.restrictNormal_eq_one_iff_splitsCompletely [IsGalois K L]
    (E : IntermediateField K L) [IsGalois K E] {g : L ≃ₐ[K] L}
    {v : HeightOneSpectrum (𝓞 K)} {Q : HeightOneSpectrum (𝓞 L)}
    (hg : IsFrobeniusAt K L g v.asIdeal Q.asIdeal)
    (hQ : Q.asIdeal.ramificationIdx (𝓞 K) = 1) :
    g.restrictNormal E = 1 ↔ FinitePlace.SplitsCompletely E v := by
  let w := FinitePlace.below (K := E) Q
  have hFrob : IsFrobeniusAt K E (g.restrictNormal E) v.asIdeal w.asIdeal := by
    simpa only [w, FinitePlace.below, HeightOneSpectrum.under_asIdeal, Ideal.under]
      using hg.restrictNormal E
  have hwram : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    ramificationIdx_below_eq_one w.asIdeal Q.asIdeal hQ
  exact hFrob.eq_one_iff_splitsCompletely hwram
theorem FinitePlace.splitsCompletely_subextension [IsGalois K L]
    (E : IntermediateField K L) [IsGalois K E]
    (v : HeightOneSpectrum (𝓞 K)) (hv : FinitePlace.SplitsCompletely L v) :
    FinitePlace.SplitsCompletely E v := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (FinitePlace.PrimeAbove (L := L) v))
  let Q := FinitePlace.PrimeAbove.place v q
  have hQram : Q.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    ((FinitePlace.splitsCompletely_iff v Q).mp hv).1
  obtain ⟨g, hg⟩ :=
    exists_isFrobeniusAt (K := K) (H := L) v.asIdeal Q.asIdeal v.ne_bot
  have hg1 : g = 1 := (hg.eq_one_iff_splitsCompletely hQram).mpr hv
  apply (hg.restrictNormal_eq_one_iff_splitsCompletely E hQram).mp
  rw [hg1]
  exact (AlgEquiv.restrictNormal_eq_one_iff E 1).mpr (fun _ _ => rfl)
end SIC
end
