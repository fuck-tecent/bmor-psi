import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P053
import Conjectures.QuantumProblems.SicAllDimensions.P054
import Conjectures.QuantumProblems.SicAllDimensions.P057
import Conjectures.QuantumProblems.SicAllDimensions.P060
import Conjectures.QuantumProblems.SicAllDimensions.P061

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.FinitePlace
namespace SIC.FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
theorem localNorm_mem_unitGroup_iff {x : (w.adicCompletion L)ˣ} :
    localNorm v w x ∈ unitGroup v ↔ x ∈ unitGroup w := by
  exact localNorm_mem_integral_units_iff v w
theorem map_localNorm_unitGroup_eq_inf :
    (unitGroup w).map (localNorm v w) = (localNorm v w).range ⊓ unitGroup v := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, (localNorm_mem_unitGroup_iff v w).mpr hy⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, (localNorm_mem_unitGroup_iff v w).mp hy, rfl⟩
theorem isClosed_range_localNorm :
    IsClosed ((localNorm v w).range : Set (v.adicCompletion K)ˣ) := by
  have hc : IsClosed (((localNorm v w).range ⊓ unitGroup v :
      Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ) := by
    rw [← map_localNorm_unitGroup_eq_inf v w, Subgroup.coe_map]
    exact ((isCompact_unitGroup w).image (continuous_localNorm v w)).isClosed
  apply (localNorm v w).range.isClosed_of_isLocallyClosedAt (localNorm v w).range.one_mem
  exact ⟨unitGroup v, (isOpen_unitGroup v).mem_nhds (unitGroup v).one_mem,
    _, hc, by ext x; simp only [Subgroup.coe_inf, Set.mem_inter_iff]; tauto⟩
theorem isOpen_range_localNorm_of_finiteIndex [(localNorm v w).range.FiniteIndex] :
    IsOpen ((localNorm v w).range : Set (v.adicCompletion K)ˣ) := by
  exact (localNorm v w).range.isOpen_of_isClosed_of_finiteIndex (isClosed_range_localNorm v w)
theorem isOpen_range_localNorm [IsGalois K L]
    [IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)] :
    IsOpen ((localNorm v w).range : Set (v.adicCompletion K)ˣ) := by
  have : (localNorm v w).range.FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    change Nat.card ((v.adicCompletion K)ˣ ⧸ (localNorm v w).range) ≠ 0
    rw [card_quotient_range_localNorm]
    exact Module.finrank_pos.ne'
  exact isOpen_range_localNorm_of_finiteIndex v w
end SIC.FinitePlace
namespace SIC.InfinitePlace
open scoped SIC.LiesOverCompat SIC.InfinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
omit [NumberField K] [NumberField L] in
theorem isOpen_range_localNorm :
    IsOpen ((localNorm v w).range : Set v.Completionˣ) := by
  rcases w.isUnramified_or_isRamified K with hw | hw
  · rw [(localNorm v w).range_eq_top_of_surjective
      (localNorm_surjective_of_unramified v w hw)]
    exact isOpen_univ
  · have hset : ((localNorm v w).range : Set v.Completionˣ) =
        {x : v.Completionˣ | 0 <
          NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
            (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw)
            (x : v.Completion)} := by
      ext x
      exact mem_range_localNorm_iff_pos v w hw x
    rw [hset]
    exact isOpen_lt continuous_const
      ((NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw)).continuous.comp
        Units.continuous_val)
end SIC.InfinitePlace
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.FinitePlace SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC.IdeleGroup
private theorem prod_map_mulSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, MulOneClass (M i)] {N : Type*} [CommMonoid N]
    (f : ∀ i, M i →* N) (i : ι) (x : M i) :
    (∏ j, f j (Pi.mulSingle i x j)) = f i x := by
  simp_rw [Pi.apply_mulSingle (fun i ↦ f i) (fun i ↦ map_one _),
    Fintype.prod_pi_mulSingle']
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]
private theorem infiniteComponent_norm_mem
    (v : InfinitePlace K) (w : SIC.InfinitePlace.PlaceAbove (L := L) v)
    (x : NumberField.IdeleGroup (𝓞 L) L) :
    infiniteComponent K v (norm (K := K) (L := L) x) ∈
      (SIC.InfinitePlace.localNorm v w.1).range := by
  rw [infiniteComponent_norm_apply]
  apply Subgroup.prod_mem
  intro w' _
  obtain ⟨σ, hσ⟩ := SIC.InfinitePlace.exists_smul_eq v w'.1 w.1
  refine ⟨Units.map (SIC.InfinitePlace.completionEquiv σ.toRingEquiv w'.1 w.1 hσ)
    (infiniteComponent L w'.1 x), ?_⟩
  exact SIC.InfinitePlace.localNorm_completionEquiv σ v w'.1 w.1 hσ _
private theorem finiteComponent_norm_mem
    (v : HeightOneSpectrum (𝓞 K)) (w : FinitePlace.PrimeAbove (L := L) v)
    (x : NumberField.IdeleGroup (𝓞 L) L) :
    finiteComponent K v (norm (K := K) (L := L) x) ∈
      (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)).range := by
  rw [finiteComponent_norm_apply]
  apply Subgroup.prod_mem
  intro w' _
  obtain ⟨σ, hσ⟩ := FinitePlace.PrimeAbove.exists_smul_eq v w' w
  have hp : FinitePlace.mapEquiv σ.toRingEquiv (FinitePlace.PrimeAbove.place v w') =
      FinitePlace.PrimeAbove.place v w := by
    simpa only [FinitePlace.PrimeAbove.place_smul, FinitePlace.smul_def] using
      congrArg (FinitePlace.PrimeAbove.place v) hσ
  exact ⟨Units.map (FinitePlace.completionEquiv σ.toRingEquiv
    (FinitePlace.PrimeAbove.place v w') (FinitePlace.PrimeAbove.place v w) hp)
      (finiteComponent L (FinitePlace.PrimeAbove.place v w') x),
    FinitePlace.localNorm_completionEquiv σ v
      (FinitePlace.PrimeAbove.place v w') (FinitePlace.PrimeAbove.place v w) hp
      (finiteComponent L (FinitePlace.PrimeAbove.place v w') x)⟩
omit [IsGalois K L] in
private theorem exists_norm_preimage
    (wi : ∀ v : InfinitePlace K, SIC.InfinitePlace.PlaceAbove (L := L) v)
    (wf : ∀ v : HeightOneSpectrum (𝓞 K), FinitePlace.PrimeAbove (L := L) v)
    (x : NumberField.IdeleGroup (𝓞 K) K)
    (hi : ∀ v, infiniteComponent K v x ∈ (SIC.InfinitePlace.localNorm v (wi v).1).range)
    (hf : ∀ v, finiteComponent K v x ∈
      (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v (wf v))).range) :
    x ∈ (norm (K := K) (L := L)).range := by
  classical
  choose yi hyi using hi
  choose yf hyf using hf
  obtain ⟨S, hS⟩ := exists_mem_sSubgroup (K := K) (L := K) x
  have hu (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      yf v ∈ FinitePlace.unitGroup (FinitePlace.PrimeAbove.place v (wf v)) := by
    apply (FinitePlace.localNorm_mem_unitGroup_iff v _).mp
    rw [hyf]
    exact hS v (by simpa only [FinitePlace.below_self] using hv)
  let c : SComponents (L := L) S :=
    (fun v ↦ Pi.mulSingle (wi v) (yi v),
      (fun v ↦ Pi.mulSingle (wf v.1) (yf v.1),
        fun v ↦ Pi.mulSingle (wf v.1) ⟨yf v.1, hu v.1 v.2⟩))
  let y := (sComponentsEquiv (L := L) S).symm c
  have hy : sComponentsEquiv S y = c := MulEquiv.apply_symm_apply _ _
  refine ⟨y.1, ext K ?_ ?_⟩
  · intro v
    rw [infiniteComponent_norm_apply]
    simp_rw [← sComponentsEquiv_infinite S y v, hy]
    dsimp only [c]
    exact (prod_map_mulSingle (fun w : SIC.InfinitePlace.PlaceAbove (L := L) v ↦
      SIC.InfinitePlace.localNorm v w.1) (wi v) (yi v)).trans (hyi v)
  · intro v
    rw [finiteComponent_norm_apply]
    by_cases hv : v ∈ S
    · simp_rw [← sComponentsEquiv_inside S y ⟨v, hv⟩, hy]
      dsimp only [c]
      exact (prod_map_mulSingle (fun w : FinitePlace.PrimeAbove (L := L) v ↦
        FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w))
        (wf v) (yf v)).trans (hyf v)
    · simp_rw [← sComponentsEquiv_outside S y ⟨v, hv⟩, hy]
      dsimp only [c]
      exact (prod_map_mulSingle (fun w : FinitePlace.PrimeAbove (L := L) v ↦
        (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v w)).comp
          (FinitePlace.unitGroup (FinitePlace.PrimeAbove.place v w)).subtype)
        (wf v) ⟨yf v, hu v hv⟩).trans (hyf v)
theorem mem_range_norm_iff
    (wi : ∀ v : InfinitePlace K, SIC.InfinitePlace.PlaceAbove (L := L) v)
    (wf : ∀ v : HeightOneSpectrum (𝓞 K), FinitePlace.PrimeAbove (L := L) v)
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ (norm (K := K) (L := L)).range ↔
      (∀ v, infiniteComponent K v x ∈ (SIC.InfinitePlace.localNorm v (wi v).1).range) ∧
      (∀ v, finiteComponent K v x ∈
        (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v (wf v))).range) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun v ↦ infiniteComponent_norm_mem v (wi v) y,
      fun v ↦ finiteComponent_norm_mem v (wf v) y⟩
  · rintro ⟨hi, hf⟩
    exact exists_norm_preimage wi wf x hi hf
private theorem isOpen_local_norm_conditions [IsCyclic (L ≃ₐ[K] L)]
    (wi : ∀ v : InfinitePlace K, SIC.InfinitePlace.PlaceAbove (L := L) v)
    (wf : ∀ v : HeightOneSpectrum (𝓞 K), FinitePlace.PrimeAbove (L := L) v)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpen {x : NumberField.IdeleGroup (𝓞 K) K |
      (∀ v, infiniteComponent K v x ∈ (SIC.InfinitePlace.localNorm v (wi v).1).range) ∧
      (∀ v : S, finiteComponent K v.1 x ∈
        (FinitePlace.localNorm v.1 (FinitePlace.PrimeAbove.place v.1 (wf v.1))).range) ∧
      (∀ v, v ∉ S → finiteComponent K v x ∈ FinitePlace.unitGroup v)} := by
  have hi : IsOpen {x : NumberField.IdeleGroup (𝓞 K) K |
      ∀ v, infiniteComponent K v x ∈ (SIC.InfinitePlace.localNorm v (wi v).1).range} := by
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro v
    exact (SIC.InfinitePlace.isOpen_range_localNorm v (wi v).1).preimage
      ((continuous_apply v).comp ((componentsContinuousEquiv K).continuous.fst))
  have hf : IsOpen {x : NumberField.IdeleGroup (𝓞 K) K |
      ∀ v : S, finiteComponent K v.1 x ∈
        (FinitePlace.localNorm v.1 (FinitePlace.PrimeAbove.place v.1 (wf v.1))).range} := by
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro v
    exact (FinitePlace.isOpen_range_localNorm v.1
      (FinitePlace.PrimeAbove.place v.1 (wf v.1))).preimage
      ((RestrictedProduct.continuous_eval v.1).comp
        ((componentsContinuousEquiv K).continuous.snd))
  have hu : IsOpen {x : NumberField.IdeleGroup (𝓞 K) K |
      ∀ v, v ∉ S → finiteComponent K v x ∈ FinitePlace.unitGroup v} := by
    exact (RestrictedProduct.isOpen_forall_imp_mem
      (fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.isOpen_unitGroup v)).preimage
          ((componentsContinuousEquiv K).continuous.snd)
  exact hi.inter (hf.inter hu)
theorem isOpen_range_norm [IsCyclic (L ≃ₐ[K] L)] :
    IsOpen ((norm (K := K) (L := L)).range : Set (NumberField.IdeleGroup (𝓞 K) K)) := by
  classical
  let wi (v : InfinitePlace K) : SIC.InfinitePlace.PlaceAbove (L := L) v :=
    Classical.choice inferInstance
  let wf (v : HeightOneSpectrum (𝓞 K)) : FinitePlace.PrimeAbove (L := L) v :=
    Classical.choice inferInstance
  let S := FinitePlace.ramifiedSet K L
  apply Subgroup.isOpen_of_mem_nhds
  apply Filter.mem_of_superset ((isOpen_local_norm_conditions wi wf S).mem_nhds (x := 1) ?_)
  · intro x hx
    apply (mem_range_norm_iff wi wf x).mpr
    refine ⟨hx.1, fun v ↦ ?_⟩
    by_cases hv : v ∈ S
    · exact hx.2.1 ⟨v, hv⟩
    · have hram := FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet (K := K)
        (FinitePlace.PrimeAbove.place v (wf v)) (by
        simpa only [FinitePlace.PrimeAbove.below_place] using hv)
      have hunit := hx.2.2 v hv
      exact FinitePlace.unitGroup_le_range_localNorm v
        (FinitePlace.PrimeAbove.place v (wf v)) hram hunit
  · exact ⟨fun v ↦ by simp, fun v ↦ by simp, fun v _ ↦ by simp⟩
theorem isOpen_principal_sup_range_norm [IsCyclic (L ≃ₐ[K] L)] :
    IsOpen (↑(NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
      (norm (K := K) (L := L)).range) : Set (NumberField.IdeleGroup (𝓞 K) K)) := by
  exact Subgroup.isOpen_mono le_sup_right (isOpen_range_norm (K := K) (L := L))
end SIC.IdeleGroup
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]
open scoped Classical in
theorem exists_raySubgroup_le_range_norm [IsCyclic (L ≃ₐ[K] L)]
    (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ v ∈ T, FinitePlace.modulusExponent m v ≠ 0) ∧
      raySubgroup Set.univ m ≤ (norm (K := K) (L := L)).range ∧
      FinitePlace.modulusSupport m ⊆ T ∪ FinitePlace.ramifiedSet K L := by
  classical
  let wi (v : InfinitePlace K) : SIC.InfinitePlace.PlaceAbove (L := L) v :=
    Classical.choice inferInstance
  let wf (v : HeightOneSpectrum (𝓞 K)) : FinitePlace.PrimeAbove (L := L) v :=
    Classical.choice inferInstance
  let S := T ∪ FinitePlace.ramifiedSet K L
  have hlocal (v : HeightOneSpectrum (𝓞 K)) :
      ∃ n, (FinitePlace.higherUnitGroup v n : Set (v.adicCompletion K)ˣ) ⊆
        (FinitePlace.localNorm v (FinitePlace.PrimeAbove.place v (wf v))).range := by
    apply FinitePlace.exists_higherUnitGroup_subset v
    exact (FinitePlace.isOpen_range_localNorm v
      (FinitePlace.PrimeAbove.place v (wf v))).mem_nhds (one_mem _)
  choose n hn using hlocal
  obtain ⟨m, hm, hlarge, hsupport⟩ := FinitePlace.exists_lt_modulusExponent S n
  refine ⟨m, hm, ?_, ?_, hsupport⟩
  · intro v hv
    have hvS : v ∈ S := Finset.mem_union_left _ hv
    exact Nat.ne_of_gt ((Nat.zero_le (n v)).trans_lt (hlarge v hvS))
  · intro x hx
    have hxpos := ((mem_raySubgroup_univ_iff m x).mp hx).1
    apply (mem_range_norm_iff wi wf x).mpr
    refine ⟨?_, ?_⟩
    · intro v
      rcases (wi v).1.isUnramified_or_isRamified K with hw | hw
      · exact SIC.InfinitePlace.localNorm_surjective_of_unramified v (wi v).1 hw _
      · rw [SIC.InfinitePlace.mem_range_localNorm_iff_pos v (wi v).1 hw]
        simpa only [NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal_apply] using
          (hxpos v (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under
            (wi v).1 v hw))
    · intro v
      by_cases hv : v ∈ S
      · have hlevel : n v ≤ FinitePlace.modulusExponent m v :=
          (hlarge v hv).le
        exact hn v ((FinitePlace.higherUnitGroup_anti v hlevel) (hx.2 v))
      · have hv₀ : v ∉ FinitePlace.ramifiedSet K L :=
          fun hv₀ ↦ hv (Finset.mem_union_right T hv₀)
        have hram := FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet (K := K)
          (FinitePlace.PrimeAbove.place v (wf v)) (by
          simpa only [FinitePlace.PrimeAbove.below_place] using hv₀)
        have hunit := FinitePlace.rayUnitGroup_le_unitGroup m v (hx.2 v)
        exact FinitePlace.unitGroup_le_range_localNorm v
          (FinitePlace.PrimeAbove.place v (wf v)) hram hunit
end SIC.IdeleGroup
end
end

section
noncomputable section
open scoped Pointwise
open NumberField
namespace SIC
universe u v
variable {K : Type u} [Field K] [NumberField K] {H : Type v} [Field H] [NumberField H]
  [Algebra K H]
omit [NumberField H] in
theorem IsFrobeniusAt.pow_smul_sub_mem {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) (k : ℕ) (x : 𝓞 H) :
    (g ^ k) • x - x ^ (Ideal.absNorm p ^ k) ∈ Q := by
  have hpowCongr {a b : 𝓞 H} (hab : a - b ∈ Q) (n : ℕ) : a ^ n - b ^ n ∈ Q := by
    rw [← Ideal.Quotient.eq]
    simpa only [map_pow] using congrArg (fun z : (𝓞 H) ⧸ Q ↦ z ^ n)
      (Ideal.Quotient.eq.mpr hab)
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_smul, pow_succ]
      have hfirst := hg.sub_mem ((g ^ k) • x)
      have hsecond := hpowCongr ih (Ideal.absNorm p)
      rw [pow_mul]
      change g • (g ^ k) • x - _ ∈ Q at hfirst
      simpa only [sub_add_sub_cancel] using Q.add_mem hfirst hsecond
private lemma pow_absNorm_sub_mem (E : IntermediateField K H) (P : Ideal (𝓞 E))
    [P.IsPrime] (hP0 : P ≠ ⊥) (x : 𝓞 E) : x ^ Ideal.absNorm P - x ∈ P := by
  have : P.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot P hP0
  let _ : Field ((𝓞 E) ⧸ P) := Ideal.Quotient.field P
  have : Finite ((𝓞 E) ⧸ P) := inferInstance
  let _ : Fintype ((𝓞 E) ⧸ P) := Fintype.ofFinite _
  rw [← Ideal.Quotient.eq]
  simpa only [map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card] using FiniteField.pow_card (Ideal.Quotient.mk P x)
private lemma frobenius_pow_sub_mem {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)}
    {Q : Ideal (𝓞 H)} [Q.IsPrime] [Q.LiesOver p]
    (hg : IsFrobeniusAt K H g p Q) (E : IntermediateField K H)
    (hP0 : Q.comap (algebraMap (𝓞 E) (𝓞 H)) ≠ ⊥) (x : 𝓞 E) :
    (g ^ (Q.comap (algebraMap (𝓞 E) (𝓞 H))).inertiaDeg (𝓞 K)) •
        algebraMap (𝓞 E) (𝓞 H) x - algebraMap (𝓞 E) (𝓞 H) x ∈ Q := by
  let P := Q.comap (algebraMap (𝓞 E) (𝓞 H))
  have hnorm : Ideal.absNorm p ^ P.inertiaDeg (𝓞 K) = Ideal.absNorm P :=
    Ideal.absNorm_pow_inertiaDeg p P
  have h₁ := hg.pow_smul_sub_mem (P.inertiaDeg (𝓞 K))
    (algebraMap (𝓞 E) (𝓞 H) x)
  have h₂ : algebraMap (𝓞 E) (𝓞 H) (x ^ Ideal.absNorm P - x) ∈ Q :=
    pow_absNorm_sub_mem E P hP0 x
  rw [map_sub, map_pow, ← hnorm] at h₂
  simpa only [P, sub_add_sub_cancel] using Q.add_mem h₁ h₂
omit [NumberField K] [NumberField H] in
private lemma restrictNormal_mem_inertia (E : IntermediateField K H) [IsGalois K E]
    {Q : Ideal (𝓞 H)} (τ : H ≃ₐ[K] H)
    (hmod : ∀ x : 𝓞 E, τ • algebraMap (𝓞 E) (𝓞 H) x -
      algebraMap (𝓞 E) (𝓞 H) x ∈ Q) :
    τ.restrictNormal E ∈
      (Q.comap (algebraMap (𝓞 E) (𝓞 H))).inertia (E ≃ₐ[K] E) := by
  rw [AddSubgroup.mem_inertia]
  intro x
  change algebraMap (𝓞 E) (𝓞 H) (τ.restrictNormal E • x - x) ∈ Q
  rw [map_sub]
  have heq : algebraMap (𝓞 E) (𝓞 H) (τ.restrictNormal E • x) =
      τ • algebraMap (𝓞 E) (𝓞 H) x := by
    apply RingOfIntegers.ext
    change algebraMap E H (τ.restrictNormal E x) = τ (algebraMap E H x)
    exact AlgEquiv.restrictNormal_commutes τ E x
  rw [heq]
  exact hmod x
theorem IsFrobeniusAt.pow_inertiaDeg_mem_fixingSubgroup
    {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q)
    (E : IntermediateField K H) [IsGalois K E]
    (hunr : (Q.comap (algebraMap (𝓞 E) (𝓞 H))).ramificationIdx (𝓞 K) = 1) :
    g ^ (Q.comap (algebraMap (𝓞 E) (𝓞 H))).inertiaDeg (𝓞 K) ∈ E.fixingSubgroup := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  have hp := hg.ne_bot
  let 𝔓 := Q.comap (algebraMap (𝓞 E) (𝓞 H))
  have hP0 : 𝔓 ≠ ⊥ := by
    intro hP
    apply hp
    rw [Ideal.over_def 𝔓 p, hP]
    exact Ideal.under_bot (𝓞 K) (𝓞 E)
  have hσinertia := restrictNormal_mem_inertia E (g ^ 𝔓.inertiaDeg (𝓞 K))
    (frobenius_pow_sub_mem hg E hP0)
  have hσone : (g ^ 𝔓.inertiaDeg (𝓞 K)).restrictNormal E = 1 := by
    rw [inertia_eq_bot_of_ramificationIdx_eq_one hp 𝔓 hunr] at hσinertia
    exact hσinertia
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    ((AlgEquiv.restrictNormal_eq_one_iff E _).mp hσone)
theorem IsFrobeniusAt.pow_restrictScalars {g : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q)
    (E : IntermediateField K H) {τ : H ≃ₐ[E] H}
    (hτ : τ.restrictScalars K =
      g ^ (Q.under (𝓞 E)).inertiaDeg (𝓞 K)) :
    IsFrobeniusAt E H τ (Q.under (𝓞 E)) Q := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  refine IsFrobeniusAt.intro inferInstance inferInstance ?_
  intro x
  have hiter := hg.pow_smul_sub_mem ((Q.under (𝓞 E)).inertiaDeg (𝓞 K)) x
  have hnorm := Ideal.absNorm_pow_inertiaDeg p (Q.under (𝓞 E))
  change (τ.restrictScalars K) • x - x ^ Ideal.absNorm (Q.under (𝓞 E)) ∈ Q
  simpa only [hτ, hnorm] using hiter
theorem IsFrobeniusAt.exists_pow_restrictScalars {g : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q)
    (E : IntermediateField K H) [IsGalois K E]
    (hunr : (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = 1) :
    ∃ τ : H ≃ₐ[E] H,
      τ.restrictScalars K = g ^ (Q.under (𝓞 E)).inertiaDeg (𝓞 K) ∧
      IsFrobeniusAt E H τ (Q.under (𝓞 E)) Q := by
  have hfix := hg.pow_inertiaDeg_mem_fixingSubgroup E hunr
  let τ : H ≃ₐ[E] H := E.fixingSubgroupEquiv ⟨_, hfix⟩
  refine ⟨τ, rfl, ?_⟩
  exact hg.pow_restrictScalars E rfl
omit [NumberField H] in
private lemma frobenius_fixed_pow_sub_mem {g : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q)
    (E : IntermediateField K H) (hgE : g ∈ E.fixingSubgroup) (x : 𝓞 E) :
    x ^ Ideal.absNorm p - x ∈ Q.comap (algebraMap (𝓞 E) (𝓞 H)) := by
  have hfix : g • algebraMap (𝓞 E) (𝓞 H) x = algebraMap (𝓞 E) (𝓞 H) x := by
    apply RingOfIntegers.ext
    change g ((x : E) : H) = ((x : E) : H)
    exact (IntermediateField.mem_fixingSubgroup_iff E g).mp hgE _ (x : E).property
  change algebraMap (𝓞 E) (𝓞 H) (x ^ Ideal.absNorm p - x) ∈ Q
  rw [map_sub, map_pow]
  have hF := hg.sub_mem (algebraMap (𝓞 E) (𝓞 H) x)
  change g • algebraMap (𝓞 E) (𝓞 H) x -
    (algebraMap (𝓞 E) (𝓞 H) x) ^ Ideal.absNorm p ∈ Q at hF
  rw [hfix] at hF
  simpa only [neg_sub] using Q.neg_mem hF
omit [NumberField K] [NumberField H] in
private lemma finiteField_card_le_of_pow_eq (F : Type*) [Field F] [Fintype F]
    (q : ℕ) (hq : 1 < q) (hpow : ∀ x : F, x ^ q = x) : Fintype.card F ≤ q := by
  let A : Polynomial F := Polynomial.X ^ q - Polynomial.X
  have hroots : (Finset.univ : Finset F).val ⊆ A.roots := by
    intro y _
    apply (Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq)).2
    change Polynomial.eval y (Polynomial.X ^ q - Polynomial.X) = 0
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      using hpow y
  calc
    Fintype.card F = (Finset.univ : Finset F).card := by simp
    _ ≤ A.natDegree := Polynomial.card_le_degree_of_subset_roots hroots
    _ = q := Polynomial.natDegree_X_pow_sub_X hq
theorem IsFrobeniusAt.inertiaDeg_eq_one_of_mem_fixingSubgroup {g : H ≃ₐ[K] H}
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} (hg : IsFrobeniusAt K H g p Q)
    (E : IntermediateField K H) (hgE : g ∈ E.fixingSubgroup) :
    (Q.comap (algebraMap (𝓞 E) (𝓞 H))).inertiaDeg (𝓞 K) = 1 := by
  have : Q.IsPrime := hg.isPrime
  have : Q.LiesOver p := hg.liesOver
  have hp0 := hg.ne_bot
  let P := Q.comap (algebraMap (𝓞 E) (𝓞 H))
  have : P.IsPrime := inferInstance
  have : P.LiesOver p := by
    constructor
    change p = P.comap (algebraMap (𝓞 K) (𝓞 E))
    dsimp [P]
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) (𝓞 H)]
    exact hg.liesOver.1.symm.symm
  have hP0 : P ≠ ⊥ := by
    intro hP
    apply hp0
    rw [Ideal.over_def P p, hP]
    exact Ideal.under_bot (𝓞 K) (𝓞 E)
  have : p.IsPrime := Ideal.isPrime_of_liesOver P p
  have : p.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot p hp0
  let _ : Field ((𝓞 K) ⧸ p) := Ideal.Quotient.field p
  let _ : Fintype ((𝓞 K) ⧸ p) := Fintype.ofFinite _
  have hq : 1 < Ideal.absNorm p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have : P.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot P hP0
  let _ : Field ((𝓞 E) ⧸ P) := Ideal.Quotient.field P
  let _ : Fintype ((𝓞 E) ⧸ P) := Fintype.ofFinite _
  have hpow (y : (𝓞 E) ⧸ P) : y ^ Ideal.absNorm p = y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simpa only [map_pow] using Ideal.Quotient.eq.mpr
      (frobenius_fixed_pow_sub_mem hg E hgE x)
  have hcard : Fintype.card ((𝓞 E) ⧸ P) ≤ Ideal.absNorm p :=
    finiteField_card_le_of_pow_eq _ _ hq hpow
  have hnorm : Ideal.absNorm p ^ P.inertiaDeg (𝓞 K) = Ideal.absNorm P :=
    Ideal.absNorm_pow_inertiaDeg p P
  have hpow_le : Ideal.absNorm p ^ P.inertiaDeg (𝓞 K) ≤ Ideal.absNorm p := by
    rw [hnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact hcard
  apply Nat.le_antisymm
  · exact (Nat.pow_le_pow_iff_right hq).mp (by simpa only [pow_one] using hpow_le)
  · exact Ideal.inertiaDeg_pos P (𝓞 K)
omit [NumberField H] in
theorem IsFrobeniusAt.restrictNormal
    {g : H ≃ₐ[K] H} {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    (hg : IsFrobeniusAt K H g p Q) (E : Type*) [Field E] [Algebra K E] [Algebra E H]
    [IsScalarTower K E H] [Normal K E] :
    IsFrobeniusAt K E (g.restrictNormal E) p
      (Ideal.comap (algebraMap (𝓞 E) (𝓞 H)) Q) := by
  have : Q.IsPrime := hg.isPrime
  refine ⟨inferInstance, ?_, fun x ↦ ?_⟩
  · rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) (𝓞 H)]
    exact hg.liesOver.1.symm
  · change algebraMap (𝓞 E) (𝓞 H) (g.restrictNormal E • x - x ^ p.absNorm) ∈ Q
    rw [map_sub, map_pow]
    have heq : algebraMap (𝓞 E) (𝓞 H) (g.restrictNormal E • x) =
        g • algebraMap (𝓞 E) (𝓞 H) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes g E x)
    rw [heq]
    exact hg.sub_mem (algebraMap (𝓞 E) (𝓞 H) x)
private theorem zpowers_eq_decomposition_of_ne_one [IsGalois K H]
    (n : ℕ) [Fact n.Prime] (hn : ∀ σ : H ≃ₐ[K] H, σ ^ n = 1)
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} [Q.IsPrime] [Q.LiesOver p]
    (hp : p ≠ ⊥) (hunr : Q.ramificationIdx (𝓞 K) = 1)
    {g : H ≃ₐ[K] H} (hg : g ∈ MulAction.stabilizer (H ≃ₐ[K] H) Q) (hg1 : g ≠ 1) :
    Subgroup.zpowers g = MulAction.stabilizer (H ≃ₐ[K] H) Q := by
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAt p Q hp
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg)
  rw [← hτ.zpowers_eq_decomposition hunr, Nat.card_zpowers, Nat.card_zpowers,
    orderOf_eq_prime (hn g) hg1]
  exact Nat.le_of_dvd (Fact.out : n.Prime).pos (orderOf_dvd_of_pow_eq_one (hn τ))
theorem IsFrobeniusAt.inertiaDeg_eq_one_of_ne_one [IsGalois K H]
    (n : ℕ) [Fact n.Prime] (hn : ∀ σ : H ≃ₐ[K] H, σ ^ n = 1)
    (E : IntermediateField K H) [IsGalois K E]
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} [Q.LiesOver p]
    {g : H ≃ₐ[E] H}
    (hg : IsFrobeniusAt E H g (Q.under (𝓞 E)) Q)
    (hunr : Q.ramificationIdx (𝓞 K) = 1) (hg1 : g ≠ 1) :
    (Q.under (𝓞 E)).inertiaDeg (𝓞 K) = 1 := by
  have : Q.IsPrime := hg.isPrime
  let P := Q.under (𝓞 E)
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hg.ne_bot Q
  have hp : p ≠ ⊥ := by
    rw [Ideal.over_def Q p]
    exact Ideal.under_ne_bot (𝓞 K) hQ
  have hgD : g.restrictScalars K ∈ MulAction.stabilizer (H ≃ₐ[K] H) Q :=
    hg.isArithFrobAt.mem_stabilizer
  have hz := zpowers_eq_decomposition_of_ne_one n hn hp hunr hgD
    (fun h => hg1 ((AlgEquiv.restrictScalarsHom_injective K) h))
  have hfix : MulAction.stabilizer (H ≃ₐ[K] H) Q ≤ E.fixingSubgroup := by
    rw [← hz]
    apply Subgroup.zpowers_le.mpr
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact g.commutes ⟨x, hx⟩
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAt p Q hp
  have hres : τ.restrictNormal E = 1 := (AlgEquiv.restrictNormal_eq_one_iff E τ).mpr
    ((IntermediateField.mem_fixingSubgroup_iff E τ).mp (hfix hτ.isArithFrobAt.mem_stabilizer))
  have hP : IsFrobeniusAt K E 1 p P := by
    simpa only [hres] using hτ.restrictNormal E
  have hPram : P.ramificationIdx (𝓞 K) = 1 :=
    ramificationIdx_below_eq_one P Q hunr
  have hD : MulAction.stabilizer (E ≃ₐ[K] E) P = ⊥ := by
    rw [← hP.zpowers_eq_decomposition hPram, Subgroup.zpowers_one_eq_bot]
  have : p.IsPrime := Ideal.isPrime_of_liesOver Q p
  have : p.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot p hp
  have : Finite p.ResidueField := inferInstance
  have : PerfectField p.ResidueField := PerfectField.ofFinite
  have hI := inertia_eq_bot_of_ramificationIdx_eq_one hp P hPram
  have hc := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := E ≃ₐ[K] E) p P
  simpa only [hD, hI, Subgroup.card_bot, one_mul] using hc.symm
theorem IsFrobeniusAt.restrictScalars_of_inertiaDeg_eq_one
    (E : IntermediateField K H) {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)}
    [Q.LiesOver p] {g : H ≃ₐ[E] H}
    (hg : IsFrobeniusAt E H g (Q.under (𝓞 E)) Q)
    (hf : (Q.under (𝓞 E)).inertiaDeg (𝓞 K) = 1) :
    IsFrobeniusAt K H (g.restrictScalars K) p Q := by
  have : Q.IsPrime := hg.isPrime
  refine ⟨inferInstance, (Ideal.over_def Q p).symm, ?_⟩
  have hnorm := Ideal.absNorm_pow_inertiaDeg p (Q.under (𝓞 E))
  rw [hf, pow_one] at hnorm
  intro x
  simpa only [AlgEquiv.toRingEquiv_restrictScalars, hnorm] using hg.sub_mem x
theorem IsFrobeniusAt.restrictScalars_of_ne_one [IsGalois K H]
    (n : ℕ) [Fact n.Prime] (hn : ∀ σ : H ≃ₐ[K] H, σ ^ n = 1)
    (E : IntermediateField K H) [IsGalois K E]
    {p : Ideal (𝓞 K)} {Q : Ideal (𝓞 H)} [Q.LiesOver p]
    {g : H ≃ₐ[E] H} (hg : IsFrobeniusAt E H g (Q.under (𝓞 E)) Q)
    (hunr : Q.ramificationIdx (𝓞 K) = 1) (hg1 : g ≠ 1) :
    IsFrobeniusAt K H (g.restrictScalars K) p Q := by
  have : Q.IsPrime := hg.isPrime
  exact hg.restrictScalars_of_inertiaDeg_eq_one E
    (hg.inertiaDeg_eq_one_of_ne_one n hn E (p := p) hunr hg1)
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.FinitePlace Pointwise
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [Group.IsSolvable (L ≃ₐ[K] L)]
theorem finrank_eq_one_of_dense_norm
    (D : Subgroup (NumberField.IdeleGroup (𝓞 K) K))
    (hD : D ≤ (norm (K := K) (L := L)).range)
    (hdense : Dense (↑(NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ D) :
      Set (NumberField.IdeleGroup (𝓞 K) K))) :
    Module.finrank K L = 1 := by
  by_contra hdegree
  obtain ⟨E, hgal, hcyclic, hE⟩ := SIC.exists_cyclic_subextension hdegree
  have hDE : D ≤ (norm (K := K) (L := E)).range := by
    intro x hx
    obtain ⟨y, rfl⟩ := hD hx
    exact ⟨norm (K := E) (L := L) y, norm_norm y⟩
  let U : Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
    NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (norm (K := K) (L := E)).range
  have hUdense : Dense (U : Set (NumberField.IdeleGroup (𝓞 K) K)) :=
    hdense.mono (sup_le_sup_left hDE _)
  have hUclosed : IsClosed (U : Set (NumberField.IdeleGroup (𝓞 K) K)) :=
    U.isClosed_of_isOpen (isOpen_principal_sup_range_norm (K := K) (L := E))
  have hUtop : U = ⊤ :=
    Subgroup.coe_eq_univ.mp (hUclosed.closure_eq.symm.trans hUdense.closure_eq)
  have hfirst := firstInequality (K := K) (L := E)
  change Module.finrank K E ≤ U.index at hfirst
  rw [hUtop, Subgroup.index_top] at hfirst
  exact hE (Nat.le_antisymm hfirst (Nat.succ_le_of_lt Module.finrank_pos))
omit [Group.IsSolvable (L ≃ₐ[K] L)] in
private theorem awaySubgroup_le_range_norm (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hsplit : ∀ v, v ∉ S → ∀ w : FinitePlace.PrimeAbove (L := L) v,
      Module.finrank (v.adicCompletion K)
        ((FinitePlace.PrimeAbove.place v w).adicCompletion L) = 1) :
    awaySubgroup S ≤ (norm (K := K) (L := L)).range := by
  classical
  let wi (v : InfinitePlace K) : SIC.InfinitePlace.PlaceAbove (L := L) v :=
    Classical.choice inferInstance
  let wf (v : HeightOneSpectrum (𝓞 K)) : FinitePlace.PrimeAbove (L := L) v :=
    Classical.choice inferInstance
  intro x hx
  obtain ⟨hi, hf⟩ := (mem_awaySubgroup S x).mp hx
  apply (mem_range_norm_iff wi wf x).mpr
  constructor
  · intro v
    rw [hi v]
    exact Subgroup.one_mem _
  · intro v
    by_cases hv : v ∈ S
    · rw [hf v hv]
      exact Subgroup.one_mem _
    · refine ⟨Units.map (FinitePlace.completionMap v (FinitePlace.PrimeAbove.place v (wf v)))
        (finiteComponent K v x), ?_⟩
      rw [FinitePlace.localNorm_principal, hsplit v hv (wf v), pow_one]
end SIC.IdeleGroup
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [Group.IsSolvable (L ≃ₐ[K] L)]
theorem finrank_eq_one_of_eventually_split
    (hsplit : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ w : FinitePlace.PrimeAbove (L := L) v,
        Module.finrank (v.adicCompletion K)
          ((FinitePlace.PrimeAbove.place v w).adicCompletion L) = 1) :
    Module.finrank K L = 1 := by
  classical
  let S := (Filter.eventually_cofinite.mp hsplit).toFinset
  apply IdeleGroup.finrank_eq_one_of_dense_norm (IdeleGroup.awaySubgroup S)
    (IdeleGroup.awaySubgroup_le_range_norm S ?_)
    (IdeleGroup.dense_principal_sup_awaySubgroup S)
  intro v hv
  simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv
end SIC
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [Group.IsSolvable (L ≃ₐ[K] L)]
omit [IsGalois K L] [Group.IsSolvable (L ≃ₐ[K] L)] in
private def frobeniusOutside (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (L ≃ₐ[K] L) :=
  {g | ∃ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := K) w ∉ S ∧
    IsFrobeniusAt K L g (FinitePlace.below (K := K) w).asIdeal w.asIdeal}
omit [Group.IsSolvable (L ≃ₐ[K] L)] in
private theorem fixedField_splits_outside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (H : Subgroup (L ≃ₐ[K] L)) [H.Normal]
    (hH : frobeniusOutside (K := K) (L := L) S ⊆ (H : Set (L ≃ₐ[K] L)))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S)
    (p : FinitePlace.PrimeAbove (L := IntermediateField.fixedField H) v) :
    Module.finrank (v.adicCompletion K) ((FinitePlace.PrimeAbove.place v p).adicCompletion
      (IntermediateField.fixedField H)) = 1 := by
  let E := IntermediateField.fixedField H
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  let w := FinitePlace.PrimeAbove.place v p
  obtain ⟨q⟩ := (inferInstance : Nonempty (FinitePlace.PrimeAbove (L := L) w))
  let Q := FinitePlace.PrimeAbove.place w q
  have : Q.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q.asIdeal w.asIdeal v.asIdeal
  have hbelow : FinitePlace.below (K := K) Q = v := FinitePlace.below_eq_of_liesOver v Q
  have hout : FinitePlace.below (K := K) Q ∉ S := by rwa [hbelow]
  obtain ⟨g, hg⟩ := exists_isFrobeniusAt (K := K) (H := L) v.asIdeal Q.asIdeal v.ne_bot
  have hgH : g ∈ H := hH ⟨Q, hout, by simpa only [hbelow] using hg⟩
  have hres : g.restrictNormal E = 1 := (AlgEquiv.restrictNormal_eq_one_iff E g).mpr
    (fun x hx => (IntermediateField.mem_fixedField_iff H x).mp hx g hgH)
  have hQw : Q.asIdeal.comap (algebraMap (𝓞 E) (𝓞 L)) = w.asIdeal :=
    (Ideal.over_def Q.asIdeal w.asIdeal).symm
  have hFrob := hg.restrictNormal E
  rw [hres, hQw] at hFrob
  have hwram : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    ramificationIdx_below_eq_one w.asIdeal Q.asIdeal
      (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS Q hout)
  exact FinitePlace.finrank_eq_one_of_isFrobeniusAt_one v w hwram hFrob
theorem closure_frobenius_outside_eq_top (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S) :
    Subgroup.closure {g : L ≃ₐ[K] L | ∃ w : HeightOneSpectrum (𝓞 L),
      FinitePlace.below (K := K) w ∉ S ∧
        IsFrobeniusAt K L g (FinitePlace.below (K := K) w).asIdeal w.asIdeal} = ⊤ := by
  let H := Subgroup.closure (frobeniusOutside (K := K) (L := L) S)
  have : H.Normal := closure_isFrobeniusAt_normal (K := K) (H := L) (fun v => v ∉ S)
  let E := IntermediateField.fixedField H
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  have : Group.IsSolvable (E ≃ₐ[K] E) :=
    Group.isSolvable_of_surjective (IsGalois.normalAutEquivQuotient H).surjective
  have hdegree : Module.finrank K E = 1 :=
    finrank_eq_one_of_eventually_split (K := K) (L := E)
      (S.eventually_cofinite_notMem.mono fun v hv p =>
        fixedField_splits_outside S hS H Subgroup.subset_closure v hv p)
  have hE : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp hdegree
  change H = ⊤
  rw [← IntermediateField.fixingSubgroup_fixedField H]
  change E.fixingSubgroup = ⊤
  rw [hE, IntermediateField.fixingSubgroup_bot]
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
namespace FractionalIdeal
variable (K) in
def relNorm : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  IdeleGroup.toFractionalIdeal.comp
    ((IdeleGroup.norm (K := K) (L := L)).comp IdeleGroup.ofFractionalIdeal)
end FractionalIdeal
private theorem IdeleGroup.toFractionalIdeal_norm_eq_one
    (u : NumberField.IdeleGroup (𝓞 L) L)
    (hu : IdeleGroup.toFractionalIdeal u = 1) :
    IdeleGroup.toFractionalIdeal (IdeleGroup.norm (K := K) (L := L) u) = 1 := by
  apply (IdeleGroup.toFractionalIdeal_eq_one_iff _).2
  intro v
  apply (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one).mp
  rw [IdeleGroup.finiteComponent_norm_apply]
  apply Subgroup.prod_mem
  intro w _
  apply SIC.FinitePlace.localNorm_mem_integral_units
  exact (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one).mpr
    ((IdeleGroup.toFractionalIdeal_eq_one_iff u).mp hu _)
theorem IdeleGroup.toFractionalIdeal_norm (x : NumberField.IdeleGroup (𝓞 L) L) :
    IdeleGroup.toFractionalIdeal (IdeleGroup.norm (K := K) (L := L) x) =
      FractionalIdeal.relNorm K (IdeleGroup.toFractionalIdeal x) := by
  let J := IdeleGroup.toFractionalIdeal x
  let u := (IdeleGroup.ofFractionalIdeal J)⁻¹ * x
  have hu : IdeleGroup.toFractionalIdeal u = 1 := by
    simp [u, J]
  have hx : IdeleGroup.ofFractionalIdeal J * u = x := by simp [u]
  change IdeleGroup.toFractionalIdeal (IdeleGroup.norm (K := K) (L := L) x) =
    FractionalIdeal.relNorm K J
  rw [← hx, map_mul, map_mul, IdeleGroup.toFractionalIdeal_norm_eq_one u hu, mul_one]
  rfl
namespace FractionalIdeal
theorem relNorm_toPrincipalIdeal (a : Lˣ) :
    relNorm K (toPrincipalIdeal (𝓞 L) L a) =
      toPrincipalIdeal (𝓞 K) K (Units.map (Algebra.norm K : L →* K) a) := by
  calc
    _ = relNorm K (IdeleGroup.toFractionalIdeal
        (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a)) := by
          rw [IdeleGroup.toFractionalIdeal_unitEmbedding]
    _ = IdeleGroup.toFractionalIdeal (IdeleGroup.norm (K := K) (L := L)
        (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a)) :=
          (IdeleGroup.toFractionalIdeal_norm _).symm
    _ = IdeleGroup.toFractionalIdeal
        (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K
          (Units.map (Algebra.norm K : L →* K) a)) := by
            rw [IdeleGroup.norm_unitEmbedding]
    _ = _ := IdeleGroup.toFractionalIdeal_unitEmbedding _
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
theorem relNorm_relNorm (J : (FractionalIdeal (𝓞 M)⁰ M)ˣ) :
    relNorm K (relNorm L J) = relNorm K J := by
  let x := IdeleGroup.ofFractionalIdeal J
  change relNorm K (IdeleGroup.toFractionalIdeal
    (IdeleGroup.norm (K := L) (L := M) x)) = relNorm K J
  rw [← IdeleGroup.toFractionalIdeal_norm,
    IdeleGroup.norm_norm (K := K) (L := L) (M := M) x]
  rfl
private theorem relNorm_coeIdeal_pow_eq (I : Ideal (𝓞 L)) (hI : I ≠ ⊥)
    (a : 𝓞 L) (ha0 : a ≠ 0)
    (ha : I ^ NumberField.classNumber L = Ideal.span {a}) :
    ((relNorm K (Units.mk0 (I : FractionalIdeal (𝓞 L)⁰ L)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hI)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) ^ NumberField.classNumber L =
      (Ideal.relNorm (𝓞 K) I : FractionalIdeal (𝓞 K)⁰ K) ^ NumberField.classNumber L := by
  let h := NumberField.classNumber L
  let J : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (I : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
  have haL : (a : L) ≠ 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.not.mpr ha0
  let ua : Lˣ := Units.mk0 (a : L) haL
  have hprincipal : J ^ h = toPrincipalIdeal (𝓞 L) L ua := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_toPrincipalIdeal]
    change (I : FractionalIdeal (𝓞 L)⁰ L) ^ h =
      FractionalIdeal.spanSingleton (𝓞 L)⁰ (a : L)
    rw [← FractionalIdeal.coeIdeal_pow, ha, FractionalIdeal.coeIdeal_span_singleton]
  calc
    _ = ((relNorm K (J ^ h) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by rw [map_pow, Units.val_pow_eq_pow_val]
    _ = (toPrincipalIdeal (𝓞 K) K (Units.map (Algebra.norm K : L →* K) ua) :
        FractionalIdeal (𝓞 K)⁰ K) := by rw [hprincipal, relNorm_toPrincipalIdeal]
    _ = (Ideal.relNorm (𝓞 K) (I ^ h) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [ha]
      simp only [coe_toPrincipalIdeal, Units.coe_map, Ideal.relNorm_singleton,
        FractionalIdeal.coeIdeal_span_singleton]
      change FractionalIdeal.spanSingleton (𝓞 K)⁰ (Algebra.norm K (a : L)) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰
          (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 L) a))
      rw [Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := L) (B := 𝓞 L)]
    _ = (Ideal.relNorm (𝓞 K) I : FractionalIdeal (𝓞 K)⁰ K) ^ h := by
      rw [map_pow, FractionalIdeal.coeIdeal_pow]
theorem coe_relNorm_coeIdeal (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    ((relNorm K (Units.mk0 (I : FractionalIdeal (𝓞 L)⁰ L)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hI)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = (Ideal.relNorm (𝓞 K) I : FractionalIdeal (𝓞 K)⁰ K) := by
  let h := NumberField.classNumber L
  have hh : h ≠ 0 := NumberField.classNumber_ne_zero L
  obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 L, a ≠ 0 ∧
      I ^ NumberField.classNumber L = Ideal.span {a} := by
    simpa only [NumberField.classNumber, Nat.card_eq_fintype_card] using
      (Ideal.exists_classGroupCard_power_generator L I hI)
  have hpow := relNorm_coeIdeal_pow_eq (K := K) I hI a ha0 ha
  have hnorm_ne : (Ideal.relNorm (𝓞 K) I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr
      ((Ideal.relNorm_eq_bot_iff).not.mpr hI)
  exact FractionalIdeal.pow_injective_of_ne_zero h hh
    (relNorm K (Units.mk0 (I : FractionalIdeal (𝓞 L)⁰ L)
      (FractionalIdeal.coeIdeal_ne_zero.mpr hI))).ne_zero hnorm_ne hpow
theorem relNorm_primeFractionalIdeal (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    relNorm K (primeFractionalIdeal L w) =
      primeFractionalIdeal K v ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  have h := coe_relNorm_coeIdeal (K := K) w.asIdeal w.ne_bot
  rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal v.asIdeal] at h
  apply Units.ext
  simpa only [primeFractionalIdeal, Units.val_pow_eq_pow_val, Units.val_mk0,
    FractionalIdeal.coeIdeal_pow] using h
theorem relNorm_mem_primeTo (S : Finset (HeightOneSpectrum (𝓞 K)))
    {J : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hJ : J ∈ primeTo L (FinitePlace.placesAbove (K := K) (L := L) S)) :
    relNorm K J ∈ primeTo K S := by
  obtain ⟨T, hT, hclosure⟩ := exists_finset_mem_closure J
  have hTaway : ∀ w ∈ T, w ∉ FinitePlace.placesAbove (K := K) (L := L) S := by
    intro w hwT hwS
    exact hT w hwT ((mem_primeTo_iff.mp hJ) w hwS)
  have hsub : (primeFractionalIdeal L '' (T : Set (HeightOneSpectrum (𝓞 L)))) ⊆
      ↑((primeTo K S).comap (relNorm (L := L) K)) := by
    rintro x ⟨w, hwT, rfl⟩
    apply (Subgroup.mem_comap).2
    have hw : FinitePlace.below (K := K) w ∉ S := by
      intro hw
      exact hTaway w hwT ((FinitePlace.mem_placesAbove S w).2 hw)
    rw [relNorm_primeFractionalIdeal (FinitePlace.below (K := K) w) w]
    exact (primeTo K S).pow_mem (primeFractionalIdeal_mem_primeTo (K := K) hw) _
  have hle : Subgroup.closure (primeFractionalIdeal L ''
      (T : Set (HeightOneSpectrum (𝓞 L)))) ≤
      (primeTo K S).comap (relNorm (L := L) K) :=
    (Subgroup.closure_le _).2 hsub
  exact hle hclosure
end FractionalIdeal
private theorem FinitePlace.neg_log_valued_localNorm (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (x : (w.adicCompletion L)ˣ) :
    -WithZero.log (Valued.v
      ((FinitePlace.localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K)) =
      -WithZero.log (Valued.v (x : w.adicCompletion L)) *
        (w.asIdeal.inertiaDeg (𝓞 K) : ℤ) := by
  let n := -WithZero.log (Valued.v (x : w.adicCompletion L))
  have hfrac : IdeleGroup.toFractionalIdeal
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 L) L w x) =
      primeFractionalIdeal L w ^ n := by
    apply Units.ext
    simpa only [n, Units.val_zpow_eq_zpow_val, coe_primeFractionalIdeal] using
      IdeleGroup.coe_toFractionalIdeal_ofAdicCompletion w x
  calc
    _ = FractionalIdeal.count K v
        ((IdeleGroup.toFractionalIdeal
          (IdeleGroup.norm (K := K) (L := L)
            (NumberField.IdeleGroup.ofAdicCompletion (𝓞 L) L w x)) :
              (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [IdeleGroup.norm_ofAdicCompletion v w x,
            IdeleGroup.count_toFractionalIdeal,
            IdeleGroup.finiteComponent_ofAdicCompletion_self]
    _ = FractionalIdeal.count K v
        (((primeFractionalIdeal K v ^ w.asIdeal.inertiaDeg (𝓞 K)) ^ n :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [IdeleGroup.toFractionalIdeal_norm, hfrac, map_zpow,
            FractionalIdeal.relNorm_primeFractionalIdeal v w]
    _ = _ := by
          rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
            coe_primeFractionalIdeal, FractionalIdeal.count_zpow,
            FractionalIdeal.count_pow_self]
theorem FinitePlace.valued_localNorm (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (x : (w.adicCompletion L)ˣ) :
    Valued.v ((FinitePlace.localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      Valued.v (x : w.adicCompletion L) ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  have hlog : WithZero.log (Valued.v
      ((FinitePlace.localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K)) =
      (w.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        WithZero.log (Valued.v (x : w.adicCompletion L)) := by
    linear_combination -(FinitePlace.neg_log_valued_localNorm v w x)
  have hv : Valued.v
      ((FinitePlace.localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K) ≠ 0 :=
    (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) _)).2
      (FinitePlace.localNorm v w x).ne_zero
  have hw : Valued.v (x : w.adicCompletion L) ≠ 0 :=
    (Valuation.ne_zero_iff (Valued.v : Valuation (w.adicCompletion L) _)).2 x.ne_zero
  calc
    _ = WithZero.exp (WithZero.log (Valued.v
        ((FinitePlace.localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K))) :=
          (WithZero.exp_log hv).symm
    _ = WithZero.exp (w.asIdeal.inertiaDeg (𝓞 K) •
        WithZero.log (Valued.v (x : w.adicCompletion L))) := by
          rw [hlog, nsmul_eq_mul]
    _ = _ := by rw [WithZero.exp_nsmul, WithZero.exp_log hw]
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors IsMulCommutative
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]
variable (L) in
def frobeniusAt (v : HeightOneSpectrum (𝓞 K)) : L ≃ₐ[K] L :=
  arithFrobAt (𝓞 K) (L ≃ₐ[K] L)
    (FinitePlace.PrimeAbove.place (L := L) v (Classical.arbitrary _)).asIdeal
theorem isFrobeniusAt_frobeniusAt (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    IsFrobeniusAt K L (frobeniusAt L v) v.asIdeal Q := by
  let Q₀ := (FinitePlace.PrimeAbove.place (L := L) v (Classical.arbitrary _)).asIdeal
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  have : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q hQ
  have : Finite ((𝓞 L) ⧸ Q) := inferInstance
  have hunder : Q₀.under (𝓞 K) = Q.under (𝓞 K) := by
    rw [← Ideal.over_def Q₀ v.asIdeal, ← Ideal.over_def Q v.asIdeal]
  have heq : arithFrobAt (𝓞 K) (L ≃ₐ[K] L) Q₀ =
      arithFrobAt (𝓞 K) (L ≃ₐ[K] L) Q :=
    isConj_iff_eq.mp (isConj_arithFrobAt (𝓞 K) (L ≃ₐ[K] L) Q₀ Q hunder)
  rw [frobeniusAt, heq]
  exact isFrobeniusAt_iff_isArithFrobAt.mpr
    (IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) Q)
theorem IsFrobeniusAt.eq_frobeniusAt {v : HeightOneSpectrum (𝓞 K)} {g : L ≃ₐ[K] L}
    {Q : Ideal (𝓞 L)} (hg : IsFrobeniusAt K L g v.asIdeal Q)
    (hunr : Q.ramificationIdx (𝓞 K) = 1) : g = frobeniusAt L v := by
  have : Q.IsPrime := hg.1
  have : Q.LiesOver v.asIdeal := ⟨hg.2.1.symm⟩
  exact hg.eq_of_ramificationIdx_eq_one (isFrobeniusAt_frobeniusAt v Q) hunr
variable (L) in
def artinMap (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L) :=
  FractionalIdeal.liftPrimes K S (frobeniusAt L)
@[simp]
theorem artinMap_primeFractionalIdeal_of_notMem {S : Finset (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    artinMap L S (primeFractionalIdeal K v) = frobeniusAt L v := by
  exact FractionalIdeal.liftPrimes_primeFractionalIdeal_of_notMem S (frobeniusAt L) hv
@[simp]
theorem artinMap_primeFractionalIdeal_of_mem {S : Finset (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    artinMap L S (primeFractionalIdeal K v) = 1 := by
  exact FractionalIdeal.liftPrimes_primeFractionalIdeal_of_mem S (frobeniusAt L) hv
theorem closure_frobeniusAt_eq_top (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S) :
    Subgroup.closure {g : L ≃ₐ[K] L | ∃ v ∉ S, frobeniusAt L v = g} = ⊤ := by
  have hgen := closure_frobenius_outside_eq_top (K := K) (L := L) S hS
  apply eq_top_iff.mpr
  rw [← hgen, Subgroup.closure_le]
  rintro g ⟨w, hw, hgw⟩
  apply Subgroup.subset_closure
  exact ⟨FinitePlace.below (K := K) w, hw,
    (hgw.eq_frobeniusAt
      (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS w hw)).symm⟩
theorem exists_mem_primeTo_artinMap_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (g : L ≃ₐ[K] L) :
    ∃ J ∈ FractionalIdeal.primeTo K S, artinMap L S J = g := by
  let A : FractionalIdeal.primeTo K S →* (L ≃ₐ[K] L) :=
    (artinMap L S).comp (FractionalIdeal.primeTo K S).subtype
  have hgen := closure_frobeniusAt_eq_top (L := L) S hS
  have hsub : {g : L ≃ₐ[K] L | ∃ v ∉ S, frobeniusAt L v = g} ⊆ A.range := by
    rintro g ⟨v, hv, rfl⟩
    exact ⟨⟨primeFractionalIdeal K v, primeFractionalIdeal_mem_primeTo hv⟩,
      artinMap_primeFractionalIdeal_of_notMem hv⟩
  have hsurj : Function.Surjective A := by
    apply MonoidHom.range_eq_top.mp
    apply eq_top_iff.mpr
    rw [← hgen, Subgroup.closure_le]
    exact hsub
  obtain ⟨⟨J, hJ⟩, hAJ⟩ := hsurj g
  exact ⟨J, hJ, hAJ⟩
theorem artinMap_eq_of_mem_primeTo {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S')
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hJ : J ∈ FractionalIdeal.primeTo K S') :
    artinMap L S J = artinMap L S' J := by
  exact FractionalIdeal.liftPrimes_eq_of_mem_primeTo hSS' (frobeniusAt L) hJ
theorem frobeniusAt_restrictNormal (v : HeightOneSpectrum (𝓞 K))
    (hv : ∀ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := K) w = v →
      w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsAbelianGalois K E] :
    (frobeniusAt L v).restrictNormal E = frobeniusAt E v := by
  let w := FinitePlace.PrimeAbove.place (L := L) v (Classical.arbitrary _)
  have hw : FinitePlace.below (K := K) w = v :=
    FinitePlace.PrimeAbove.below_place v (Classical.arbitrary _)
  let P := w.asIdeal.comap (algebraMap (𝓞 E) (𝓞 L))
  have hP : IsFrobeniusAt K E ((frobeniusAt L v).restrictNormal E) v.asIdeal P :=
    (isFrobeniusAt_frobeniusAt v w.asIdeal).restrictNormal E
  have hPram : P.ramificationIdx (𝓞 K) = 1 :=
    ramificationIdx_below_eq_one P w.asIdeal (hv w hw)
  exact hP.eq_frobeniusAt hPram
theorem artinMap_restrictNormal (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsAbelianGalois K E] (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (artinMap L S J).restrictNormal E = artinMap E S J := by
  have hhom : (AlgEquiv.restrictNormalHom E).comp (artinMap L S) = artinMap E S := by
    apply FractionalIdeal.monoidHom_ext
    intro v
    change (artinMap L S (primeFractionalIdeal K v)).restrictNormal E =
      artinMap E S (primeFractionalIdeal K v)
    by_cases hv : v ∈ S
    · simp only [artinMap_primeFractionalIdeal_of_mem hv]
      exact (AlgEquiv.restrictNormalHom E).map_one
    · rw [artinMap_primeFractionalIdeal_of_notMem hv,
        artinMap_primeFractionalIdeal_of_notMem hv]
      exact frobeniusAt_restrictNormal v (fun w hw ↦
        FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS w (hw ▸ hv)) E
  exact congrArg (fun f : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (E ≃ₐ[K] E) => f J) hhom
theorem artinMap_eq_one_iff_mem_fixingSubgroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (E : IntermediateField K L) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    artinMap E S J = 1 ↔ artinMap L S J ∈ E.fixingSubgroup := by
  rw [← artinMap_restrictNormal S hS E J,
    AlgEquiv.restrictNormal_eq_one_iff, IntermediateField.mem_fixingSubgroup_iff]
private theorem frobeniusAt_pow_restrictScalars (E : IntermediateField K L)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] (u : HeightOneSpectrum (𝓞 L))
    [u.asIdeal.LiesOver w.asIdeal] (hunr : u.asIdeal.ramificationIdx (𝓞 K) = 1) :
    frobeniusAt L v ^ w.asIdeal.inertiaDeg (𝓞 K) =
      (frobeniusAt L w).restrictScalars K := by
  have : u.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  have hFrob := isFrobeniusAt_frobeniusAt v u.asIdeal
  have hP : u.asIdeal.comap (algebraMap (𝓞 E) (𝓞 L)) = w.asIdeal :=
    (Ideal.over_def u.asIdeal w.asIdeal).symm
  have hwram : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    ramificationIdx_below_eq_one w.asIdeal u.asIdeal hunr
  obtain ⟨τ, hτ, hτFrob⟩ := hFrob.exists_pow_restrictScalars E (by simpa only [hP] using hwram)
  have hτFrob' : IsFrobeniusAt E L τ w.asIdeal u.asIdeal := by
    simpa only [Ideal.under, hP] using hτFrob
  have huram : u.asIdeal.ramificationIdx (𝓞 E) = 1 :=
    ramificationIdx_above_eq_one w.asIdeal u.asIdeal hunr
  simpa only [Ideal.under, hP] using hτ.symm.trans
    (congrArg (fun σ : L ≃ₐ[E] L => σ.restrictScalars K)
      (hτFrob'.eq_frobeniusAt huram))
theorem artinMap_restrictScalars (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (E : IntermediateField K L) (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    (artinMap L (FinitePlace.placesAbove (K := K) (L := E) S) J).restrictScalars K =
      artinMap L S (FractionalIdeal.relNorm K J) := by
  have hhom : (AlgEquiv.restrictScalarsHom K).comp
        (artinMap L (FinitePlace.placesAbove (K := K) (L := E) S)) =
      (artinMap L S).comp (FractionalIdeal.relNorm K) := by
    apply FractionalIdeal.monoidHom_ext
    intro w
    let v := FinitePlace.below (K := K) w
    have hmem : w ∈ FinitePlace.placesAbove (K := K) (L := E) S ↔ v ∈ S :=
      FinitePlace.mem_placesAbove S w
    change (artinMap L (FinitePlace.placesAbove (K := K) (L := E) S)
        (primeFractionalIdeal E w)).restrictScalars K =
      artinMap L S (FractionalIdeal.relNorm K (primeFractionalIdeal E w))
    by_cases hv : v ∈ S
    · have hw : w ∈ FinitePlace.placesAbove (K := K) (L := E) S := hmem.mpr hv
      rw [artinMap_primeFractionalIdeal_of_mem hw,
        FractionalIdeal.relNorm_primeFractionalIdeal v w, map_pow,
        artinMap_primeFractionalIdeal_of_mem hv, one_pow]
      exact (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[E] L) →* (L ≃ₐ[K] L)).map_one
    · have hw : w ∉ FinitePlace.placesAbove (K := K) (L := E) S :=
        fun h => hv (hmem.mp h)
      rw [artinMap_primeFractionalIdeal_of_notMem hw,
        FractionalIdeal.relNorm_primeFractionalIdeal v w, map_pow,
        artinMap_primeFractionalIdeal_of_notMem hv]
      let u := FinitePlace.PrimeAbove.place (L := L) w (Classical.arbitrary _)
      have hu : FinitePlace.below (K := E) u = w :=
        FinitePlace.PrimeAbove.below_place w (Classical.arbitrary _)
      have huK : FinitePlace.below (K := K) u = v := by
        rw [← FinitePlace.below_below (K := K) (L := E) u, hu]
      exact (frobeniusAt_pow_restrictScalars E v w u
        (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS u (huK ▸ hv))).symm
  exact congrArg (fun f : (FractionalIdeal (𝓞 E)⁰ E)ˣ →* (L ≃ₐ[K] L) => f J) hhom
theorem artinMap_relNorm (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (J : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    artinMap L S (FractionalIdeal.relNorm K J) = 1 := by
  have hhom : (artinMap L S).comp (FractionalIdeal.relNorm K) =
      (1 : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (L ≃ₐ[K] L)) := by
    apply FractionalIdeal.monoidHom_ext
    intro w
    let v := FinitePlace.below (K := K) w
    change artinMap L S (FractionalIdeal.relNorm K (primeFractionalIdeal L w)) = 1
    rw [FractionalIdeal.relNorm_primeFractionalIdeal v w, map_pow]
    by_cases hv : v ∈ S
    · rw [artinMap_primeFractionalIdeal_of_mem hv, one_pow]
    · rw [artinMap_primeFractionalIdeal_of_notMem hv]
      have hFrob := isFrobeniusAt_frobeniusAt v w.asIdeal
      have horder := hFrob.orderOf_eq_inertiaDeg
        (FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS w hv)
      rw [← horder, pow_orderOf_eq_one]
  exact congrArg (fun f : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (L ≃ₐ[K] L) => f J) hhom
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC
variable {K : Type*} [Field K] [NumberField K]
variable (K) in
def normCharacter (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (ZMod n)ˣ :=
  FractionalIdeal.liftPrimes K S (fun v ↦
    if h : (Ideal.absNorm v.asIdeal).Coprime n then ZMod.unitOfCoprime _ h else 1)
theorem normCharacter_primeFractionalIdeal (n : ℕ) {S : Finset (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) (hcop : (Ideal.absNorm v.asIdeal).Coprime n) :
    normCharacter K n S (primeFractionalIdeal K v) = ZMod.unitOfCoprime _ hcop := by
  change FractionalIdeal.liftPrimes K S (fun w : HeightOneSpectrum (𝓞 K) ↦
    if h : (Ideal.absNorm w.asIdeal).Coprime n then ZMod.unitOfCoprime _ h else 1)
      (primeFractionalIdeal K v) = ZMod.unitOfCoprime _ hcop
  rw [FractionalIdeal.liftPrimes_primeFractionalIdeal_of_notMem (K := K) S _ hv]
  split_ifs
  rfl
@[simp]
theorem normCharacter_primeFractionalIdeal_of_mem (n : ℕ)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    normCharacter K n S (primeFractionalIdeal K v) = 1 := by
  exact FractionalIdeal.liftPrimes_primeFractionalIdeal_of_mem (K := K) S _ hv
private theorem norm_pos_of_unitEmbedding_mem_congruent (m : Ideal (𝓞 K)) (a : Kˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈
      IdeleGroup.congruentSubgroup Set.univ m) :
    0 < Algebra.norm ℚ (a : K) := by
  have hreal (ψ : K →+* ℝ) : 0 < ψ (a : K) := by
    let φ : K →+* ℂ := Complex.ofRealHom.comp ψ
    have hφ : NumberField.ComplexEmbedding.IsReal φ := by
      apply NumberField.ComplexEmbedding.isReal_iff.mpr
      ext x
      simp [φ, NumberField.ComplexEmbedding.conjugate_coe_eq]
    let w : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk φ
    have hw : w.IsReal := NumberField.InfinitePlace.isReal_mk_iff.mpr hφ
    have hpos := ((IdeleGroup.mem_congruentSubgroup_univ_iff m _).mp ha).1 w hw
    rw [IdeleGroup.infiniteComponent_unitEmbedding] at hpos
    have heq : NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (algebraMap K w.Completion (a : K)) = ψ (a : K) := by
      apply Complex.ofReal_injective
      rw [NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
      simp only [NumberField.InfinitePlace.Completion.algebraMap_apply,
        NumberField.InfinitePlace.Completion.extensionEmbedding_coe]
      rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal hφ]
      rfl
    simp only [Units.coe_map] at hpos
    change 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (algebraMap K w.Completion (a : K)) at hpos
    rwa [heq] at hpos
  exact norm_pos_of_forall_realEmbedding_pos a.ne_zero hreal
private theorem natAbs_eq_mod_of_pos_ratio (n : ℕ) (x y : ℤ) (q : ℚ) (hq : 0 < q)
    (hxy : (x : ℚ) = q * (y : ℚ)) (hmod : (x : ZMod n) = (y : ZMod n)) :
    ((x.natAbs : ℕ) : ZMod n) = ((y.natAbs : ℕ) : ZMod n) := by
  by_cases hy : 0 ≤ y
  · have hxQ : (0 : ℚ) ≤ (x : ℚ) := by
      rw [hxy]
      exact mul_nonneg hq.le (by exact_mod_cast hy)
    have hx : 0 ≤ x := by exact_mod_cast hxQ
    have hxabs := congrArg (fun z : ℤ => (z : ZMod n)) (Int.natAbs_of_nonneg hx)
    have hyabs := congrArg (fun z : ℤ => (z : ZMod n)) (Int.natAbs_of_nonneg hy)
    simpa only [Int.cast_natCast] using hxabs.trans (hmod.trans hyabs.symm)
  · have hyneg : y < 0 := lt_of_not_ge hy
    have hxQ : (x : ℚ) < 0 := by
      rw [hxy]
      exact mul_neg_of_pos_of_neg hq (by exact_mod_cast hyneg)
    have hxneg : x < 0 := by exact_mod_cast hxQ
    have hxabsInt : ((x.natAbs : ℕ) : ℤ) = -x := by
      simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (neg_nonneg.mpr hxneg.le)
    have hyabsInt : ((y.natAbs : ℕ) : ℤ) = -y := by
      simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (neg_nonneg.mpr hyneg.le)
    have hxabs := congrArg (fun z : ℤ => (z : ZMod n)) hxabsInt
    have hyabs := congrArg (fun z : ℤ => (z : ZMod n)) hyabsInt
    have hxabs' : ((x.natAbs : ℕ) : ZMod n) = -(x : ZMod n) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using hxabs
    have hyabs' : ((y.natAbs : ℕ) : ZMod n) = -(y : ZMod n) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using hyabs
    rw [hxabs', hyabs', hmod]
private theorem normCharacter_integral_of_coprime (n : ℕ) (m : Ideal (𝓞 K))
    (hm0 : m ≠ ⊥) (hm : m ≤ Ideal.span {(n : 𝓞 K)})
    (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥) (hIm : IsCoprime I m) :
    ((normCharacter K n (FinitePlace.modulusSupport m)
        (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr hI0)) : (ZMod n)ˣ) : ZMod n) =
      Ideal.absNorm I := by
  let P : Ideal (𝓞 K) → Prop := fun I => ∀ (hI0 : I ≠ ⊥) (_ : IsCoprime I m),
    ((normCharacter K n (FinitePlace.modulusSupport m)
        (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr hI0)) : (ZMod n)ˣ) : ZMod n) =
      Ideal.absNorm I
  suffices hP : P I from hP hI0 hIm
  refine induction_on_prime_coprime m P ?_ ?_ I hI0 hIm
  · intro hJ0 _
    have htop : (Units.mk0 ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hJ0)) = 1 := by
      apply Units.ext
      simp
    rw [htop, map_one]
    simp
  · intro J Q hQ0 hQprime hQcop hJ0 hJcop ih hQJ0 _
    let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQprime, hQ0⟩
    have hv : v ∉ FinitePlace.modulusSupport m := by
      intro hv
      have hqzero := (FinitePlace.isCoprime_iff_modulusExponent_eq_zero hm0 v).mp hQcop
      exact (FinitePlace.mem_modulusSupport.mp hv) hqzero
    have hn : (n : 𝓞 K) ∉ v.asIdeal := by
      intro hn
      apply hv
      exact FinitePlace.mem_modulusSupport_of_le hm0
        (hm.trans ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hn))
    have hQN := (absNorm_coprime_iff_natCast_notMem v).mpr hn
    have hmul : (Units.mk0 ((Q * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hQJ0)) =
        (primeFractionalIdeal K v) *
          Units.mk0 (J : FractionalIdeal (𝓞 K)⁰ K)
            (FractionalIdeal.coeIdeal_ne_zero.mpr hJ0) := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, coe_primeFractionalIdeal,
        FractionalIdeal.coeIdeal_mul]
      rfl
    rw [hmul, map_mul, normCharacter_primeFractionalIdeal n hv hQN]
    simp only [Units.val_mul, ZMod.coe_unitOfCoprime, Ideal.absNorm.map_mul,
      Nat.cast_mul]
    exact congrArg ((Ideal.absNorm Q : ZMod n) * ·) (ih hJ0 hJcop)
private theorem normCharacter_span_singleton_eq_absNorm (n : ℕ) (m : Ideal (𝓞 K))
    (hm0 : m ≠ ⊥) (hm : m ≤ Ideal.span {(n : 𝓞 K)})
    (α : 𝓞 K) (hα0 : α ≠ 0) (hαcop : IsCoprime (Ideal.span {α}) m) :
    ((normCharacter K n (FinitePlace.modulusSupport m)
        (Units.mk0 ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr (by simpa using hα0))) : (ZMod n)ˣ) : ZMod n) =
      (Algebra.norm ℤ α).natAbs := by
  simpa only [Ideal.absNorm_span_singleton] using
    normCharacter_integral_of_coprime n m hm0 hm (Ideal.span {α}) (by simpa using hα0) hαcop
private theorem exists_integral_ratio_of_congruent (m : Ideal (𝓞 K)) (hm0 : m ≠ ⊥)
    (a : Kˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈
      IdeleGroup.congruentSubgroup Set.univ m) :
    ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧ (a : K) * (β : K) = (α : K) ∧
      α - β ∈ m ∧ IsCoprime (Ideal.span {α}) m ∧ IsCoprime (Ideal.span {β}) m := by
  have hlocal (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∈ FinitePlace.modulusSupport m) : v.valuation K (a : K) = 1 := by
    have hvexp := FinitePlace.mem_modulusSupport.mp hv
    have hunit := ((IdeleGroup.mem_congruentSubgroup_univ_iff m _).mp ha).2 v hvexp
    rw [IdeleGroup.finiteComponent_unitEmbedding] at hunit
    exact ((FinitePlace.units_map_mem_higherUnitGroup_iff v _ a).mp hunit).1
  obtain ⟨α, β, hβ0, hab, hβcop⟩ :=
    exists_integral_ratio_coprime_modulus m hm0 a (fun v hv =>
      (hlocal v (FinitePlace.mem_modulusSupport_of_le hm0 hv)).le)
  have hsub : α - β ∈ m := by
    apply FinitePlace.sub_mem_of_units_map_mem_rayUnitGroup hm0 hab
    intro v hv
    have hunit := ((IdeleGroup.mem_congruentSubgroup_univ_iff m _).mp ha).2 v hv
    simpa only [IdeleGroup.finiteComponent_unitEmbedding] using hunit
  have hα0 : α ≠ 0 := by
    intro hzero
    have hβK : (β : K) ≠ 0 := (map_ne_zero_iff _
      (IsFractionRing.injective (𝓞 K) K)).mpr hβ0
    have hαK : (α : K) = 0 := by simp [hzero]
    rw [hαK] at hab
    exact (mul_ne_zero a.ne_zero hβK) hab
  exact ⟨α, β, hα0, hβ0, hab, hsub,
    isCoprime_span_singleton_of_sub_mem hβcop hsub, hβcop⟩
private theorem natAbs_norm_congruent_of_ratio (n : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≤ Ideal.span {(n : 𝓞 K)}) (a : Kˣ) (α β : 𝓞 K)
    (hab : (a : K) * (β : K) = (α : K)) (hsub : α - β ∈ m)
    (hpos : 0 < Algebra.norm ℚ (a : K)) :
    (((Algebra.norm ℤ α).natAbs : ℕ) : ZMod n) =
      (((Algebra.norm ℤ β).natAbs : ℕ) : ZMod n) := by
  have hnorm : (Algebra.norm ℤ α : ZMod n) = (Algebra.norm ℤ β : ZMod n) :=
    norm_eq_mod_of_sub_mem_span n α β (hm hsub)
  have hratioNorm : (Algebra.norm ℤ α : ℚ) =
      Algebra.norm ℚ (a : K) * (Algebra.norm ℤ β : ℚ) := by
    calc
      (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := Algebra.coe_norm_int α
      _ = Algebra.norm ℚ ((a : K) * (β : K)) := by rw [hab]
      _ = Algebra.norm ℚ (a : K) * Algebra.norm ℚ (β : K) := map_mul _ _ _
      _ = Algebra.norm ℚ (a : K) * (Algebra.norm ℤ β : ℚ) := by
        rw [Algebra.coe_norm_int β]
  exact natAbs_eq_mod_of_pos_ratio n _ _ _ hpos hratioNorm hnorm
theorem normCharacter_toPrincipalIdeal_eq_one (n : ℕ) (m : Ideal (𝓞 K)) (hm0 : m ≠ ⊥)
    (hm : m ≤ Ideal.span {(n : 𝓞 K)}) (a : Kˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈
      IdeleGroup.congruentSubgroup Set.univ m) :
    normCharacter K n (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 K) K a) = 1 := by
  obtain ⟨α, β, hα0, hβ0, hab, hsub, hαcop, hβcop⟩ :=
    exists_integral_ratio_of_congruent m hm0 a ha
  have hαideal0 : Ideal.span {α} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα0
  have hβideal0 : Ideal.span {β} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hβ0
  have hAbs := natAbs_norm_congruent_of_ratio n m hm a α β hab hsub
    (norm_pos_of_unitEmbedding_mem_congruent m a ha)
  have hUnits : normCharacter K n (FinitePlace.modulusSupport m)
        (Units.mk0 ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr hαideal0)) =
      normCharacter K n (FinitePlace.modulusSupport m)
        (Units.mk0 ((Ideal.span {β} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr hβideal0)) := by
    apply Units.ext
    simpa only [normCharacter_span_singleton_eq_absNorm n m hm0 hm α hα0 hαcop,
      normCharacter_span_singleton_eq_absNorm n m hm0 hm β hβ0 hβcop] using hAbs
  have hprincipal : toPrincipalIdeal (𝓞 K) K a *
      Units.mk0 ((Ideal.span {β} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hβideal0) =
      Units.mk0 ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hαideal0) := by
    apply Units.ext
    simp only [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0,
      FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    exact congrArg (FractionalIdeal.spanSingleton (𝓞 K)⁰) hab
  have hprod := congrArg (normCharacter K n (FinitePlace.modulusSupport m)) hprincipal
  rw [map_mul, hUnits] at hprod
  exact mul_right_cancel (hprod.trans (one_mul _).symm)
variable {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
theorem autToPow_frobeniusAt {n : ℕ} [NeZero n] {ζ : M} (hζ : IsPrimitiveRoot ζ n)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (n : 𝓞 K) ∉ v.asIdeal) :
    ((hζ.autToPow K (frobeniusAt M v) : (ZMod n)ˣ) : ZMod n) = Ideal.absNorm v.asIdeal := by
  have hpow : ζ ^ (hζ.autToPow K (frobeniusAt M v) : ZMod n).val =
      ζ ^ Ideal.absNorm v.asIdeal := by
    rw [hζ.autToPow_spec K]
    exact (isFrobeniusAt_frobeniusAt v
      (FinitePlace.PrimeAbove.place (L := M) v
        (Classical.arbitrary _)).asIdeal).apply_of_pow_eq_one hζ.pow_eq_one hv
  have hmodpow : ζ ^ (Ideal.absNorm v.asIdeal % n) =
      ζ ^ Ideal.absNorm v.asIdeal := by
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  have heq := hζ.pow_inj (ZMod.val_lt _)
    (Nat.mod_lt _ (NeZero.pos n)) (hpow.trans hmodpow.symm)
  have hmod : (((hζ.autToPow K (frobeniusAt M v) : ZMod n)).val : ZMod n) =
      (Ideal.absNorm v.asIdeal : ZMod n) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ n).mpr
    rw [heq]
    exact Nat.mod_modEq _ _
  simpa only [ZMod.natCast_zmod_val] using hmod
theorem artinMap_apply_of_isPrimitiveRoot {n : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    artinMap M S J ζ = ζ ^ ((normCharacter K n S J : (ZMod n)ˣ) : ZMod n).val := by
  by_cases hn0 : n = 0
  · subst n
    have hSall (v : HeightOneSpectrum (𝓞 K)) : v ∈ S := hS v (by simp)
    have hArt : artinMap M S = 1 := by
      apply FractionalIdeal.monoidHom_ext
      intro v
      exact artinMap_primeFractionalIdeal_of_mem (hSall v)
    have hNorm : normCharacter K 0 S = 1 := by
      apply FractionalIdeal.monoidHom_ext
      intro v
      exact normCharacter_primeFractionalIdeal_of_mem 0 (hSall v)
    simp [hArt, hNorm]
  have : NeZero n := ⟨hn0⟩
  have hhom : (hζ.autToPow K).comp (artinMap M S) = normCharacter K n S := by
    apply FractionalIdeal.monoidHom_ext
    intro v
    by_cases hv : v ∈ S
    · simp only [MonoidHom.comp_apply, artinMap_primeFractionalIdeal_of_mem hv,
        map_one, normCharacter_primeFractionalIdeal_of_mem n hv]
    have hn : (n : 𝓞 K) ∉ v.asIdeal := fun h => hv (hS v h)
    have hcop := (absNorm_coprime_iff_natCast_notMem v).mpr hn
    rw [MonoidHom.comp_apply, artinMap_primeFractionalIdeal_of_notMem hv,
      normCharacter_primeFractionalIdeal n hv hcop]
    apply Units.ext
    change (hζ.autToPow K (frobeniusAt M v) : ZMod n) =
      (ZMod.unitOfCoprime (Ideal.absNorm v.asIdeal) hcop : ZMod n)
    simpa only [ZMod.coe_unitOfCoprime] using autToPow_frobeniusAt hζ v hn
  have h := congrArg (fun f : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (ZMod n)ˣ => f J) hhom
  change hζ.autToPow K (artinMap M S J) = normCharacter K n S J at h
  rw [← h, hζ.autToPow_spec K]
theorem IsCyclotomicExtension.artinMap_toPrincipalIdeal_eq_one (n : ℕ)
    [IsCyclotomicExtension {n} K M] (m : Ideal (𝓞 K)) (hm0 : m ≠ ⊥)
    (hm : m ≤ Ideal.span {(n : 𝓞 K)}) (a : Kˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈
      IdeleGroup.congruentSubgroup Set.univ m) :
    artinMap M (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 K) K a) = 1 := by
  have hn : n ≠ 0 := by
    intro hzero
    subst n
    exact hm0 (le_bot_iff.mp (by simpa using hm))
  let : NeZero n := ⟨hn⟩
  have hS (v : HeightOneSpectrum (𝓞 K)) (hn : (n : 𝓞 K) ∈ v.asIdeal) :
      v ∈ FinitePlace.modulusSupport m := by
    exact FinitePlace.mem_modulusSupport_of_le hm0
      (hm.trans ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hn))
  apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {n} K M
  intro t ht ht0
  have htn : t = n := Set.mem_singleton_iff.mp ht
  subst t
  let ζ := IsCyclotomicExtension.zeta n K M
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n K M
  refine ⟨ζ, hζ, ?_⟩
  rw [artinMap_apply_of_isPrimitiveRoot hζ _ hS,
    normCharacter_toPrincipalIdeal_eq_one n m hm0 hm a ha]
  change ζ ^ (1 : ZMod n).val = ζ
  rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by simp, ZMod.val_natCast,
    hζ.eq_orderOf, pow_mod_orderOf, pow_one]
theorem artinMap_principal_eq_one_of_le_adjoin {E Ω : Type*}
    [Field E] [NumberField E] [Field Ω] [NumberField Ω] [Algebra E Ω]
    [IsAbelianGalois E Ω] {M : ℕ} [NeZero M] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ M) (m : Ideal (𝓞 E)) (hm0 : m ≠ ⊥)
    (hmM : m ≤ Ideal.span {(M : 𝓞 E)})
    (hram : FinitePlace.ramifiedSet E Ω ⊆ FinitePlace.modulusSupport m)
    (T : IntermediateField E Ω) (hTC : T ≤ IntermediateField.adjoin E {ζ})
    (a : Eˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 E) E a ∈
      IdeleGroup.congruentSubgroup Set.univ m) :
    artinMap T (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 E) E a) = 1 := by
  let C : IntermediateField E Ω := IntermediateField.adjoin E {ζ}
  let _ : IsCyclotomicExtension {M} E C :=
    hζ.intermediateField_adjoin_isCyclotomicExtension E
  exact (artinMap_eq_one_iff_mem_fixingSubgroup
    (FinitePlace.modulusSupport m) hram T _).mpr
      (IntermediateField.fixingSubgroup_le hTC
        ((artinMap_eq_one_iff_mem_fixingSubgroup
          (FinitePlace.modulusSupport m) hram C _).mp
          (IsCyclotomicExtension.artinMap_toPrincipalIdeal_eq_one M m hm0 hmM a ha)))
end SIC
end
end
