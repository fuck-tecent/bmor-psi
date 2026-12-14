import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Arith/Local/Place.lean -/
section

/- # The place of a p-adic embedding

Relates the completion, degree and residue field. Two embeddings have
the same place iff they are related by pre- and post-composition with Galois. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]

section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)

/- Place of a number field at ι. -/
def pPlace : PPlace K p := PPlace.ofEmb (emb K ι)

/- Place of a number field at ι. -/
def finPlace : FinPlace K := (pPlace K ι).val

@[simp]
theorem val_pPlace : (pPlace K ι).val = finPlace K ι := rfl

@[simp]
theorem resPrime_finPlace : ((finPlace K ι).resPrime : ℕ) = p :=
  (pPlace K ι).prop

@[simp]
theorem abv_finPlace (x : K) : (finPlace K ι).abv x = ‖emb K ι x‖ :=
  PPlace.abv_ofHom p (emb K ι) x

variable (p) in
theorem pPlace_surjective : Function.Surjective (pPlace K (p := p)) := by
  intro v
  obtain ⟨ι, h⟩ := emb_surjective _ _ v.embedding
  exact ⟨ι, by rw [pPlace, h, v.ofEmb_embedding]⟩

theorem exists_finPlace (v : FinPlace K) :
    ∃ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v := by
  obtain ⟨ι, h⟩ := pPlace_surjective K v.resPrime ⟨v, rfl⟩
  exact ⟨ι, congrArg Subtype.val h⟩

theorem pPlace_eq_iff : pPlace K ι = pPlace K ι' ↔ SamePlace K ι ι' := by
  simp only [pPlace, PPlace.ofEmb, PPlace.ofHom_eq_iff, PPlace.abv_ofHom, samePlace_iff]

theorem finPlace_eq_iff : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι' := by
  rw [← pPlace_eq_iff, Subtype.ext_iff]
  rfl

variable {K L} in
theorem comap_pPlace [NumberField L] (h : K ≤ L) :
    (pPlace L ι).comap (inclusion h).toRingHom = pPlace K ι :=
  PPlace.comap_ofHom _ _

variable {K L} in
theorem comap_finPlace [NumberField L] (h : K ≤ L) :
    (finPlace L ι).comap (inclusion h).toRingHom = finPlace K ι :=
  congrArg Subtype.val (comap_pPlace ι h)

theorem ofHom_toLocal : PPlace.ofHom p (toLocal K ι) = pPlace K ι :=
  (PPlace.ofHom_eq_iff ..).mpr fun x => (abv_finPlace K ι x).symm

/- The completion is the local field. -/
def completionEquiv : (pPlace K ι).place.Completion ≃ₐ[ℚ_[p]] localField K ι :=
  let f := (pPlace K ι).extension _ (ofHom_toLocal K ι)
  AlgEquiv.ofBijective f ⟨f.injective, fun x =>
    (denseRange_toLocal K ι).induction_on x
      (isometry_algHom f).isClosedEmbedding.isClosed_range
      fun _ => ⟨_, PPlace.extension_apply ..⟩⟩

@[simp]
theorem completionEquiv_apply (x : K) :
    completionEquiv K ι (algebraMap K _ x) = toLocal K ι x :=
  PPlace.extension_apply ..

theorem isometry_completionEquiv : Isometry (completionEquiv K ι) :=
  isometry_algHom (completionEquiv K ι).toAlgHom

@[simp]
theorem norm_completionEquiv (x) : ‖completionEquiv K ι x‖ = ‖x‖ :=
  (isometry_completionEquiv K ι).norm_map_of_map_zero (map_zero _) x

theorem finrank_localField : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).deg := by
  rw [← (completionEquiv K ι).toLinearEquiv.finrank_eq, PPlace.finrank, val_pPlace]

theorem resCard_eq_absNorm : resCard K ι = (finPlace K ι).asIdeal.absNorm :=
  (card_res_congr (completionEquiv K ι).toRingEquiv (isometry_completionEquiv K ι)).symm.trans
    (pPlace K ι).card_res

theorem resDeg_eq_f : resDeg K ι = (finPlace K ι).f := by
  rw [resDeg, resCard_eq_absNorm, FinPlace.absNorm_eq,
    resPrime_finPlace, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem finrank_localField_eq : Module.finrank ℚ_[p] (localField K ι) =
    (finPlace K ι).e * resDeg K ι := by
  rw [finrank_localField, resDeg_eq_f]
  rfl

theorem resDeg_le_finrank_localField :
    resDeg K ι ≤ Module.finrank ℚ_[p] (localField K ι) := by
  rw [finrank_localField_eq]
  exact Nat.le_mul_of_pos_left _ (finPlace K ι).e_pos

theorem resDeg_le_finrank : resDeg K ι ≤ Module.finrank ℚ K :=
  (resDeg_le_finrank_localField ..).trans (finrank_localField_le ..)

theorem localField_eq_bot_iff : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1 := by
  rw [← finrank_localField, IntermediateField.finrank_eq_one_iff]

theorem samePlace_iff_orbit_emb :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∀ x, g (emb K ι x) = emb K ι' x :=
  (pPlace_eq_iff ..).symm.trans (PPlace.ofHom_eq_iff_exists_aut ..)

end

variable {K} {ι ι' : qbar →+* Qpbar p}

theorem SamePlace.exists_post_eq (h : SamePlace K ι ι') :
    ∃ g : GQp p, ∀ x : qbar, (x : ℂ) ∈ K → g (ι x) = ι' x := by
  suffices (Set.univ ∩ ⋂ x : qPart K, {g : GQp p | g (ι x) = ι' x}).Nonempty by
    obtain ⟨g, _, hg⟩ := this
    exact ⟨g, fun x hx => Set.mem_iInter.mp hg ⟨x, hx⟩⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x; exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro s
    let S := (fun x : qPart K => ((x : qbar) : ℂ)) '' (s : Set (qPart K))
    have hS : S.Finite := s.finite_toSet.image _
    let L := adjoin ℚ S
    have le : L ≤ K := adjoin_le_iff.mpr <| by rintro _ ⟨x, -, rfl⟩; exact x.prop
    have : Finite S := hS
    have : FiniteDimensional ℚ L := finiteDimensional_adjoin <| by
      rintro _ ⟨x, -, rfl⟩
      exact (mem_algebraicClosure_iff.mp (x : qbar).prop).isIntegral
    have : NumberField L := NumberField.of_module_finite ℚ _
    obtain ⟨g, hg⟩ := (samePlace_iff_orbit_emb L ..).mp (h.of_le le)
    exact ⟨g, trivial, Set.mem_iInter₂.mpr fun x hx =>
      hg ⟨_, subset_adjoin ℚ S ⟨x, hx, rfl⟩⟩⟩

theorem samePlace_pre (ι : qbar →+* Qpbar p) (σ : GK K) :
    SamePlace K ι (ι.comp (σ : GQ).toRingHom) := by
  intro x hx
  change ‖ι x‖ = ‖ι ((σ : GQ) x)‖
  rw [(mem_GK K).mp σ.prop x hx]

theorem samePlace_post (K) (ι : qbar →+* Qpbar p) (g : GQp p) :
    SamePlace K ι (g.toRingHom.comp ι) :=
  fun x _ => (norm_gqp_apply g (ι x)).symm

theorem samePlace_iff_orbit :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    obtain ⟨σ, hσ⟩ := exists_gq_comp (g.toRingHom.comp ι) ι'
    refine ⟨g, ⟨σ, (mem_GK K).mpr fun x hx => ι.injective (g.injective ?_)⟩, hσ⟩
    exact (DFunLike.congr_fun hσ x).trans (hg x hx).symm
  · rintro ⟨g, σ, rfl⟩
    exact (samePlace_pre ι σ).trans (samePlace_post K _ g)

variable (K) (ι : qbar →+* Qpbar p)

theorem mem_range_resQ (σ : GQ) :
    σ ∈ (resQ ι).range ↔ ∀ x : qbar, ‖ι (σ x)‖ = ‖ι x‖ := by
  constructor
  · rintro ⟨g, rfl⟩ x
    rw [resQ_apply, norm_gqp_apply]
  · intro h
    have : SamePlace ⊤ ι (ι.comp σ.toRingHom) := fun x _ => (h x).symm
    obtain ⟨g, hg⟩ := this.exists_post_eq
    exact ⟨g, AlgEquiv.ext fun x => ι.injective ((resQ_apply ..).trans (hg x mem_top))⟩

theorem mem_range_resK (σ : GK K) :
    σ ∈ (resK K ι).range ↔ ∀ x : qbar, ‖ι ((σ : GQ) x)‖ = ‖ι x‖ := by
  rw [← mem_range_resQ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, (mem_localGal K ι).mpr (hg.symm ▸ σ.prop)⟩, Subtype.ext hg⟩

/- ### Invariance of local fields and groups under change of embedding -/

theorem localField_pre (σ : GK K) :
    localField K (ι.comp (σ : GQ).toRingHom) = localField K ι := by
  apply eq_of_forall_ge_iff
  intro F
  simp only [localField_le]
  apply forall₂_congr
  intro x hx
  change ι ((σ : GQ) x) ∈ F ↔ _
  rw [(mem_GK K).mp σ.prop x hx]

theorem localField_post (g : GQp p) :
    localField K (g.toRingHom.comp ι) = (localField K ι).map g.toAlgHom := by
  refine eq_of_forall_ge_iff fun F => ?_
  rw [map_le_iff_le_comap, localField_le, localField_le]
  rfl

theorem localGal_pre (σ : GK K) :
    localGal K (ι.comp (σ : GQ).toRingHom) = localGal K ι := by
  rw [← fixingSubgroup_localField, localField_pre, fixingSubgroup_localField]

theorem localInertia_pre (σ : GK K) :
    localInertia K (ι.comp (σ : GQ).toRingHom) = localInertia K ι := by
  simp only [localInertia, localGal_pre]

theorem mem_localGal_post (g h : GQp p) :
    h ∈ localGal K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localGal K ι := by
  simp only [mem_localGal, resQ_post]

theorem mem_localInertia_post (g h : GQp p) :
    h ∈ localInertia K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localInertia K ι := by
  rw [mem_localInertia, mem_localInertia, mem_localGal_post]
  exact and_congr (Subgroup.mem_normalizer_iff''.mp (by rw [Subgroup.normalizer_eq_top]; trivial) h) Iff.rfl

theorem resCard_pre (σ : GK K) :
    resCard K (ι.comp (σ : GQ).toRingHom) = resCard K ι := by
  simp only [resCard, localField_pre]

theorem resCard_post (g : GQp p) : resCard K (g.toRingHom.comp ι) = resCard K ι := by
  simp only [resCard, localField_post]
  let e := (localField K ι).equivMap g.toAlgHom
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).symm

theorem isGeoFrobAt_pre (σ : GK K) (g : GQp p) :
    IsGeoFrobAt K (ι.comp (σ : GQ).toRingHom) g ↔ IsGeoFrobAt K ι g := by
  simp only [IsGeoFrobAt, localGal_pre, resCard_pre]

theorem isGeoFrobAt_post (g h : GQp p) :
    IsGeoFrobAt K (g.toRingHom.comp ι) h ↔ IsGeoFrobAt K ι (g⁻¹ * h * g) := by
  simp only [IsGeoFrobAt, mem_localGal_post, resCard_post]
  refine and_congr Iff.rfl ⟨fun hh => ?_, fun hh => ?_⟩
  · simpa only [inv_inv] using hh.conj g⁻¹
  · simpa [← mul_assoc] using hh.conj g

theorem isGeoFrobK_pre (σ τ : GK K) :
    IsGeoFrobK K (ι.comp (σ : GQ).toRingHom) τ ↔
    IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  simp only [IsGeoFrobK, isGeoFrobAt_pre, resQ_pre]
  refine exists_congr fun g => and_congr Iff.rfl ?_
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  rfl

theorem isGeoFrobK_post (g : GQp p) (σ : GK K) :
    IsGeoFrobK K (g.toRingHom.comp ι) σ ↔ IsGeoFrobK K ι σ := by
  simp only [IsGeoFrobK, isGeoFrobAt_post, resQ_post]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨_, hh⟩
  · rintro ⟨h, hh⟩; exact ⟨g * h * g⁻¹, by simpa [← mul_assoc]⟩

variable {K ι}

theorem SamePlace.resCard_eq (h : SamePlace K ι ι') : resCard K ι = resCard K ι' := by
  obtain ⟨_, _, rfl⟩ := samePlace_iff_orbit.mp h
  rw [resCard_post, resCard_pre]

theorem SamePlace.isGeoFrobK (h : SamePlace K ι ι') :
    ∃ σ : GK K, ∀ τ, IsGeoFrobK K ι' τ ↔ IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  obtain ⟨_, σ, rfl⟩ := samePlace_iff_orbit.mp h
  exact ⟨σ, fun τ => (isGeoFrobK_post ..).trans (isGeoFrobK_pre ..)⟩

/- ### Density of algebraic numbers -/

theorem denseRange_qbar_cp (f : qbar →+* ℂ_[p]) : DenseRange f := by
  let S := f.fieldRange
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    rw [map_ratCast]
    exact S.le_topologicalClosure ⟨r, map_ratCast f r⟩
  let F : IntermediateField ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  have hc : IsClosed (F : Set ℂ_[p]) := S.isClosed_topologicalClosure
  let := (f.codRestrict F (fun x => S.le_topologicalClosure ⟨x, rfl⟩)).toAlgebra
  have : CompleteSpace F := hc.completeSpace_coe
  have : IsAlgClosed F := IsAlgClosed.of_denseRange (K := qbar) (L := F) <| by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.prop
  intro x
  change x ∈ F
  refine UniformSpace.Completion.denseRange_coe.induction_on x hc fun y => ?_
  let g := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  change g y ∈ F
  have h : g y ∈ algebraicClosure F ℂ_[p] :=
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsAlgebraic.isAlgebraic y).algHom g).tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F ℂ_[p]), mem_bot] at h
  obtain ⟨z, hz⟩ := h
  exact hz ▸ z.prop

variable (K ι)

theorem denseRange_qbar : DenseRange ι := by
  intro x
  rw [UniformSpace.Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact denseRange_qbar_cp ((algebraMap (Qpbar p) ℂ_[p]).comp ι) _

theorem resQ_injective : Function.Injective (resQ ι) := by
  intro g h e
  refine AlgEquiv.ext fun x => (denseRange_qbar ι).induction_on x
    (isClosed_eq (continuous_const_smul g) (continuous_const_smul h)) ?_
  show ∀ x : qbar, g (ι x) = h (ι x)
  intro x; rw [← resQ_apply, ← resQ_apply, e]

theorem resK_injective : Function.Injective (resK K ι) :=
  fun _ _ h => Subtype.ext (resQ_injective ι (congrArg Subtype.val h))

theorem isClosedEmbedding_resQ : Topology.IsClosedEmbedding (resQ ι) :=
  (continuous_resQ ι).isClosedEmbedding (resQ_injective ι)

theorem isClosedEmbedding_resK : Topology.IsClosedEmbedding (resK K ι) :=
  (continuous_resK K ι).isClosedEmbedding (resK_injective K ι)

end OAI.NumberTheory.Transcendence.Arith.Local

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/Frob.lean -/
section

/- # Inertia and Frobenius

We prove existence of geometric Frobenius and the fact that it
generates the decomposition group modulo inertia. The key input
is surjectivity onto the residue Galois group, via lifting roots
of unity and infinite Galois theory; we also compute the index
after passage to the residue Galois group.

See headers `Local.Basic`, `Local.Action` for scoped instances. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology

/- ### Residue action -/

variable (p : ℕ) [Fact p.Prime]

theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))

abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))

/- Residue action as a homomorphism. -/
def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)

theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x

theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl

-- Cache to avoid potentially expensive topology instance searches.
scoped instance : T2Space (ResidueGal p) := krullTopology_t2

scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩

scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩

variable {p}

theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl

variable (F : IntermediateField ℚ_[p] (Qpbar p))

/- The residue field of F, as an intermediate field. -/
def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange

theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl

/- Equivalence between `res F` and its image. -/
def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _

theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩

theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm

theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq

variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos

variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩

theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]

/- ### Frobenius existence -/

theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x

variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)

theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩

variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)

/- ### Frobenius generation -/

open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (Polynomial.X_pow_sub_X_ne_zero Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x

variable {K ι}

/- Frobenius together with inertia topologically generates the
local Galois group: a closed subgroup containing both also contains
that group. -/
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h

theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩

theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)

theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩

theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')

/- ### Changing Frobenius at a fixed place -/

theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩

theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩

variable {ι' : qbar →+* Qpbar p}

theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g

theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm

/- ### Base change -/

theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)

section BaseChange

variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}

theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)

theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)

theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩

theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)

theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]

theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩

theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩

theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩

theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)

theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _

end BaseChange

/- ### Inertia index -/

theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz

theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]

section
variable (K) [NumberField K] (ι)

theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]

theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]

theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]

theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]

variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]

theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]

theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩

end

/- ### Good primes -/

open NumberField

variable (p K) [NumberField K]

theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]

theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)

theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)

theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)

omit [NumberField K] in
theorem eventually_resK_mem {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)

end OAI.NumberTheory.Transcendence.Arith.Local

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/GalLift.lean -/
section

/- # Local data under lifts -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GalLift

open Arith Local

variable {K L : IntermediateField ℚ ℂ} {σ : GQ} {i : K →+* L} {p : ℕ} [Fact p.Prime]
  (ι : qbar →+* Qpbar p)

section Algebraic

variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]

lemma localGal_le (h : GalLift σ i) :
    localGal L ι ≤ localGal K (ι.comp σ.toRingHom) := by
  intro g hg
  rw [mem_localGal, resQ_pre]
  exact h.pull_mem ⟨_,hg⟩

lemma pull_resK (h : GalLift σ i) (g : localGal L ι) :
    h.pull (resK L ι g) =
      resK K (ι.comp σ.toRingHom) (Subgroup.inclusion (h.localGal_le ι) g) := by
  ext : 1
  simp only [coe_pull, coe_resK, resQ_pre, Subgroup.coe_inclusion]

end Algebraic

variable [NumberField K] [NumberField L]

lemma comap_finPlace (h : GalLift σ i) :
    (finPlace L ι).comap i = finPlace K (ι.comp σ.toRingHom) := by
  apply FinPlace.abv_injective
  apply AbsoluteValue.ext
  intro x
  rw [FinPlace.abv_comap, abv_finPlace, abv_finPlace]
  change ‖ι (inclAlg L (i x))‖ = _
  rw [h]
  rfl

end OAI.NumberTheory.Transcendence.GalLift

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/CycBridge.lean -/
section

/- # Compatibility of the finite, adelic and p-adic cyclotomic characters -/

section

namespace OAI.NumberTheory.Transcendence.Arith.Local

lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..

lemma proj_cycHat (p : Nat.Primes) (g : GQ) :
    ZHat.proj p (cycHat g) = cycQ p.val g := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, ZHat.proj_apply, ← ZHat.mod_prime_pow, mod_cycHat]

lemma cycHat_apply (g : GQ) (p : Nat.Primes) :
    (cycHat g).val p = cycQ p.val g :=
  proj_cycHat p g

end OAI.NumberTheory.Transcendence.Arith.Local

end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/Unramified.lean -/
section

/- # Unramified extensions

For an intermediate field, lying in the inertia-fixed field is equivalent
to having all nonzero norms in integral powers of p. For finite extensions
it is equivalent to having degree equal to the residue degree.

We also discuss Frobenius on roots of unity, the maximal unramified
extension (including its completion), and monogenicity.

See headers `Local.Basic`, `Local.Action` for scoped instances. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/- ### Roots of unity -/

namespace IsGeoFrob

variable {g : GQp p} {q : ℕ}

theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)

theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)

theorem cp (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(g • x) ^ q - x‖ < 1 := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  refine hd.induction_on (p := fun y => ‖(g • (y : ℂ_[p])) ^ q - y‖ < 1)
    ⟨x, hx⟩ ?_ ?_
  · simp only [← dist_zero_right]
    change IsClosed ((fun y : integers ℂ_[p] => (g • (y : ℂ_[p])) ^ q - y) ⁻¹' Metric.ball 0 1)
    exact (IsUltrametricDist.isClosed_ball ..).preimage (((continuous_subtype_val.const_smul g).pow q).sub continuous_subtype_val)
  · intro y
    change ‖(g • ι y) ^ q - ι y‖ < _
    rw [← algebraMap_gqp_apply, ← map_pow, ← map_sub, norm_algebraMap']
    exact hg _ y.prop

theorem cp_inv (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ • x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg.cp (g⁻¹ • x) (by simpa)

theorem root_cp (hg : IsGeoFrob g q) {x : ℂ_[p]} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ • x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← smul_pow', hx, smul_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.cp_inv x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)

end IsGeoFrob

theorem root_mem_unram {x : Qpbar p} {n : ℕ} (hn : ¬ p ∣ n) (hx : x ^ n = 1) :
    x ∈ unram p :=
  (mem_unram p).mpr fun g hg => by
    simpa using (isGeoFrob_one.mpr ((inertia p).inv_mem hg)).root hn hx

/- ### Monogenicity -/

section Norm

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

theorem UnramNorm.dvd_of_lt_one (h : UnramNorm p K) {x : integers K} (hx : ‖x‖ < 1) :
    (p : integers K) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq, mem_maximalIdeal_iff_norm]

variable [FiniteDimensional ℚ_[p] K]

/- In an unramified extension, the integers are generated by one root of unity. -/
theorem UnramNorm.exists_generator (h : UnramNorm p K) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ Algebra.adjoin ℤ_[p] {z} = ⊤ := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (res K)ˣ)
  obtain ⟨n, z, hn, hz, he⟩ := exists_teich_res p a.ne_zero
  let S := Algebra.adjoin ℤ_[p] {z}
  refine ⟨n, z, hn, hz, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  intro x _
  obtain ⟨y, hy, he⟩ : ∃ y ∈ S, residue _ y = residue _ x := by
    by_cases hx : residue _ x = 0
    · exact ⟨0, S.zero_mem, by rw [hx, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ hx)
    refine ⟨z ^ k, S.pow_mem (Algebra.self_mem_adjoin_singleton ℤ_[p] _) _, ?_⟩
    rw [map_pow, he]
    exact congrArg Units.val hk
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel ..⟩
  obtain ⟨b, hb⟩ := h.dvd_of_lt_one (residue_eq_iff_norm.mp he.symm)
  rw [hb, ← map_natCast (algebraMap ℤ_[p] (integers K)), ← Algebra.smul_def]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

end Norm

section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]

variable (p) in
/- Any finite set of integers in an algebraic extension belongs to
the integers of a finite extension. -/
theorem exists_finite_int_cover
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ F : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] F ∧
      S ⊆ Set.range (algebraMap (integers F) (integers K)) := by
  let T := Subtype.val '' S
  let F := adjoin ℚ_[p] T
  have : Finite T := hS.image _
  refine ⟨F, finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  intro x hx
  exact ⟨⟨⟨x, subset_adjoin ℚ_[p] T ⟨x, hx, rfl⟩⟩, x.prop⟩, rfl⟩

theorem UnramNorm.exists_adjoin_cover (h : UnramNorm p K)
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ S ⊆ Algebra.adjoin ℤ_[p] {z} := by
  obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p S hS
  obtain ⟨n, z, hn, hz, he⟩ := (h.of_extension (K := F)).exists_generator
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers F) (integers K)
  refine ⟨n, f z, hn, by rw [← map_pow, hz, map_one], ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs hx
  have hl : ⊤ ≤ (Algebra.adjoin ℤ_[p] {f z}).comap f := by
    rw [← he]
    exact Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (f z))
  exact hl (show y ∈ (⊤ : Subalgebra ℤ_[p] (integers F)) by trivial)

end

/- ### Unramified norm characterization -/

variable {F : IntermediateField ℚ_[p] (Qpbar p)}

theorem UnramNorm.le_unram (h : UnramNorm p F) : F ≤ unram p := by
  let i := IsScalarTower.toAlgHom ℤ_[p] (integers F) (Qpbar p)
  let U := ((unram p).toSubalgebra.restrictScalars ℤ_[p]).comap i
  have hu (x : integers F) : i x ∈ unram p := by
    obtain ⟨n, z, hn, hz, hs⟩ := h.exists_adjoin_cover {x} (Set.finite_singleton x)
    have le : Algebra.adjoin ℤ_[p] {z} ≤ U := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      change i z ∈ unram p
      exact root_mem_unram hn (by rw [← map_pow, hz, map_one])
    exact le (hs rfl)
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (integers F) (⟨x, hx⟩ : F)
  have he' : i a / i b = x := congrArg Subtype.val he
  rw [← he']
  exact (unram p).div_mem (hu a) (hu b)

theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..

theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']

variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))

theorem unramNorm_iff : UnramNorm p F ↔ F ≤ unram p := by
  refine ⟨UnramNorm.le_unram, fun h => ?_⟩
  let := inclusionAlgebra h
  exact (unramNorm_unram p).of_extension

theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]

theorem eventually_localField_le_unram (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localField K ι ≤ unram p :=
  (eventually_inertia_le K).mono fun _ h ι => (localField_le_unram ..).mpr (h ι)

theorem eventually_mem_unram (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, ι x ∈ unram p := by
  let K := ℚ⟮(x : ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp x.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  exact (eventually_localField_le_unram K).mono fun _ h ι =>
    h ι (emb_mem_localField K ι x (mem_adjoin_simple_self ℚ (x : ℂ)))

omit [Fact p.Prime] in
theorem UnramNorm.le_zpow {K : Type*} [NormedField K] (h : UnramNorm p K)
    (hp : 1 < p) {x : K} (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n := by
  obtain rfl | h0 := eq_or_ne x 0
  · rw [norm_zero]
    positivity
  obtain ⟨m, hm⟩ := h x h0
  have hp : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [hm, zpow_lt_zpow_iff_right₀ hp] at hx
  rw [hm, zpow_le_zpow_iff_right₀ hp]
  omega

theorem norm_le_zpow_of_mem_unram {x : Qpbar p} (h : x ∈ unram p)
    (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n :=
  (unramNorm_unram p).le_zpow (Fact.out : p.Prime).one_lt (x := ⟨x, h⟩) n hx

/- ### Galois -/

/- The residue Galois group is commutative. -/
theorem residueAction_comm (g h : GQp p) :
    residueAction p g * residueAction p h = residueAction p h * residueAction p g := by
  obtain ⟨f, hf⟩ := exists_geoFrob p
  let ρ := residueAction p
  have hcomm : Commute (ρ f) (ρ h) := by
    have hh := hf.inv_mul_mem_inertia (hf.conj h)
    rw [← ker_residueAction, MonoidHom.mem_ker] at hh
    change ρ _ = 1 at hh
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv,
      inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at hh
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_residueAction p).mul continuous_const)
    (continuous_const.mul (continuous_residueAction p))) (unram_factor_dense hf g)
  rintro _ ⟨n, i, hi, rfl⟩
  rw [← ker_residueAction, MonoidHom.mem_ker] at hi
  change residueAction p (_ * _) * _ = _ * residueAction p (_ * _)
  rw [map_mul, map_pow, hi, mul_one]
  exact hcomm.pow_left n

theorem isGalois_of_le_unram (h : F ≤ unram p) : IsGalois ℚ_[p] F := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ⟨fun g hg σ => ?_⟩
  have hm : g⁻¹ * (σ * g * σ⁻¹) ∈ inertia p := by
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, residueAction_comm σ g, mul_inv_cancel_right, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (σ * _ * _)]
  exact mul_mem hg (le_unram_iff.mp h hm)

/- ### Residue fields -/

variable (p)

theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x

instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm

instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)

theorem surjective_res_unram_cp :
    Function.Surjective (algebraMap (res (unram p)) (res ℂ_[p])) := by
  rw [IsScalarTower.algebraMap_eq _ (res (Qpbar p)), RingHom.coe_comp]
  exact Function.Surjective.comp
    (surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
      UniformSpace.Completion.denseRange_coe)
    (surjective_res_unram p)

theorem surjective_res_completedUnram :
    Function.Surjective (algebraMap (res (completedUnram p)) (res ℂ_[p])) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_res_unram_cp p x
  exact ⟨_, (IsScalarTower.algebraMap_apply _ (res (completedUnram p)) _ y).symm⟩

/- ### DVRs -/

instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr

theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)

instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr

/- ### Frobenius on unramified integers -/

variable {p} {q : ℕ} {g : GQp p}

theorem IsGeoFrob.dvd_unram (hg : IsGeoFrob g q) (x : integers (unram p)) :
    (p : integers (unram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_unram p).dvd_of_lt_one (hg.inv_apply x x.prop)

theorem IsGeoFrob.dvd_completedUnram (hg : IsGeoFrob g q) (x : integers (completedUnram p)) :
    (p : integers (completedUnram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_completedUnram p).dvd_of_lt_one (hg.cp_inv x x.prop)

theorem smul_unram_of_mem_inertia (hg : g ∈ inertia p) (x : unram p) :
    g • x = x := Subtype.ext ((mem_unram p).mp x.prop g hg)

theorem smul_completedUnram_of_mem_inertia (hg : g ∈ inertia p)
    (x : completedUnram p) : g • x = x := by
  refine (denseRange_completed (unram p)).induction_on x
    (isClosed_eq (continuous_const_smul g) continuous_id) fun y => ?_
  rw [← algebraMap_completed_smul, smul_unram_of_mem_inertia hg]

theorem smul_unram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (unram p)) : g • x = x :=
  Subtype.ext (smul_unram_of_mem_inertia hg x)

theorem smul_completedUnram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (completedUnram p)) : g • x = x :=
  Subtype.ext (smul_completedUnram_of_mem_inertia hg x)

end OAI.NumberTheory.Transcendence.Arith.Local

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/ModCyc.lean -/
section

/- # Complete splitting and cyclotomic characters

This file relates complete splitting to Galois groups and embeddings;
computes cyclotomic characters on Frobenius and inertia; and proves
surjectivity results, including for the p-adic character on local inertia.
See headers of `Local.Basic` and `Local.Action` for scoped instances. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/- ### Complete splitting -/

section Split

variable (K : Type*) [Field K] [NumberField K]

variable (p) in
theorem splitsCompletely_iff_degree :
    SplitsCompletely K p ↔ ∀ v : PPlace K p, v.val.deg = 1 := by
  have hp := (Fact.out : p.Prime)
  simp only [FinPlace.deg, mul_eq_one]
  constructor
  · intro h v
    exact h.2 _ (by infer_instance) ((v.val.prime_mem_iff _ hp).mpr v.prop)
  · intro h
    refine ⟨hp, fun P hP hpP => ?_⟩
    have hne : P ≠ ⊥ := by
      rintro rfl; simp [hp.ne_zero] at hpP
    let w : FinPlace K := ⟨P, hP, hne⟩
    exact h ⟨w, (w.prime_mem_iff _ hp).mp hpP⟩

variable {K}

theorem degree_one_iff (σ : K →+* Qpbar p) :
    (PPlace.ofEmb σ).val.deg = 1 ↔
      ∀ x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p)) := by
  rw [← PPlace.card_fiber _ (Qpbar p), Nat.card_eq_one_iff_unique]
  simp only [IntermediateField.mem_bot, InfiniteGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro ⟨⟨h⟩, -⟩ x g
    have he := (PPlace.ofHom_eq_iff_exists_aut σ (g.toRingHom.comp σ)).mpr ⟨g, fun _ => rfl⟩
    exact DFunLike.congr_fun (congrArg Subtype.val (h ⟨_, he.symm⟩ ⟨σ, rfl⟩)) x
  · intro h
    have he (τ : K →+* Qpbar p) (e : PPlace.ofEmb τ = PPlace.ofEmb σ) : σ = τ := by
      obtain ⟨g, hg⟩ := (PPlace.ofHom_eq_iff_exists_aut σ τ).mp e.symm
      exact RingHom.ext fun x => (h x g).symm.trans (hg x)
    exact ⟨⟨fun a b => Subtype.ext ((he _ a.prop).symm.trans (he _ b.prop))⟩, ⟨σ, rfl⟩⟩

omit [NumberField K] in
theorem factor_qp (σ : K →+* Qpbar p)
    (h : ∀ x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p))) :
    ∃ j, (algebraMap ℚ_[p] (Qpbar p)).comp j = σ := by
  let e := botEquiv ℚ_[p] (Qpbar p)
  let f := σ.codRestrict _ h
  refine ⟨e.toRingHom.comp f, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply (f x))

theorem splitsCompletely_iff_mem_bot :
    SplitsCompletely K p ↔
      ∀ (σ : K →+* Qpbar p) x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p)) := by
  simp_rw [splitsCompletely_iff_degree, ← degree_one_iff]
  exact ⟨fun h _ => h _, fun h v => by simpa using h v.embedding⟩

theorem SplitsCompletely.factor (hs : SplitsCompletely K p)
    (σ : K →+* Qpbar p) : ∃ j, (algebraMap ℚ_[p] (Qpbar p)).comp j = σ :=
  factor_qp σ (splitsCompletely_iff_mem_bot.mp hs σ)

theorem SplitsCompletely.exists_emb (hs : SplitsCompletely K p) :
    Nonempty (K →+* ℚ_[p]) := by
  obtain ⟨j, _⟩ := hs.factor (Classical.arbitrary _)
  exact ⟨j⟩

theorem splitsCompletely_of_emb [Normal ℚ K] (j : K →+* ℚ_[p]) :
    SplitsCompletely K p := by
  let := ((algebraMap ℚ_[p] (Qpbar p)).comp j).toAlgebra
  refine splitsCompletely_iff_mem_bot.mpr fun σ x => IntermediateField.mem_bot.mpr ?_
  exact ⟨j _, σ.toRatAlgHom.restrictNormal_commutes K x⟩

theorem SplitsCompletely.of_hom {L : Type*} [Field L] [NumberField L]
    (hs : SplitsCompletely L p) (f : K →+* L) : SplitsCompletely K p := by
  refine splitsCompletely_iff_mem_bot.mpr fun σ x => ?_
  let := f.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let τ : L →ₐ[K] Qpbar p := IsAlgClosed.lift
  exact (τ.commutes x) ▸ splitsCompletely_iff_mem_bot.mp hs τ.toRingHom (f x)

end Split

section Split

variable (K : IntermediateField ℚ ℂ) [NumberField K]

variable (p) in
theorem splitsCompletely_iff_localField :
    SplitsCompletely K p ↔ ∀ ι : qbar →+* Qpbar p, localField K ι = ⊥ := by
  simp_rw [splitsCompletely_iff_degree, (pPlace_surjective K p).forall, localField_eq_bot_iff,
    val_pPlace]

variable (p) in
theorem exists_emb_iff :
    Nonempty (K →+* ℚ_[p]) ↔ ∃ ι : qbar →+* Qpbar p, localField K ι = ⊥ := by
  simp_rw [eq_bot_iff, localField_le_emb]
  constructor
  · rintro ⟨j⟩
    obtain ⟨ι, hi⟩ := emb_surjective p K ((algebraMap ℚ_[p] (Qpbar p)).comp j)
    exact ⟨ι, fun x => by rw [hi]; exact IntermediateField.mem_bot.mpr ⟨j x, rfl⟩⟩
  · rintro ⟨ι, h⟩
    obtain ⟨j, _⟩ := factor_qp _ h
    exact ⟨j⟩

variable {K}

theorem SplitsCompletely.localField_eq_bot (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p) :
    localField K ι = ⊥ :=
  (splitsCompletely_iff_localField ..).mp hs ι

theorem SplitsCompletely.localGal_eq_top (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p) :
    localGal K ι = ⊤ :=
  (Local.localField_eq_bot ..).mp (hs.localField_eq_bot ι)

theorem SplitsCompletely.resQ_mem (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p)
    (g : GQp p) : resQ ι g ∈ GK K := by
  rw [← mem_localGal, hs.localGal_eq_top]; trivial

theorem SplitsCompletely.sup {L : IntermediateField ℚ ℂ} [NumberField L]
    (hs : SplitsCompletely K p) (hs' : SplitsCompletely L p) :
    SplitsCompletely (K ⊔ L : IntermediateField ℚ ℂ) p :=
  (splitsCompletely_iff_localField ..).mpr fun ι => by
    rw [localField_sup, hs.localField_eq_bot, hs'.localField_eq_bot, sup_bot_eq]

end Split

/- ### Global cyclotomic characters -/

theorem continuous_modCyc (n : ℕ) : Continuous (modCyc n) :=
  (isLocallyConstant_modCyc n).continuous

theorem modCyc_eq_iff {n : ℕ} [NeZero n] {z : qbar} (hz : IsPrimitiveRoot z n)
    (σ : GQ) (u : (ZMod n)ˣ) :
    modCyc n σ = u ↔ σ z = z ^ u.val.val := by
  rw [modCyc_spec σ hz.pow_eq_one]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

theorem modCyc_surjective (n : ℕ) [NeZero n] : Function.Surjective (modCyc n) := by
  intro u
  have hn := NeZero.pos n
  have hz := isPrimitiveRoot_tateRoot n
  have hz' := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have h : IsConjRoot ℚ (tateRoot n ^ u.val.val) (tateRoot n) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hz' hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hz hn)
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  exact ⟨σ, (modCyc_eq_iff hz ..).mpr hσ⟩

theorem cycHat_surjective : Function.Surjective cycHat := by
  intro u
  let s (m : ℕ+) := {σ | ZHat.mod m (cycHat σ) = ZHat.mod m u}
  have hc (m : ℕ+) : IsClosed (s m) :=
    isClosed_eq ((ZHat.continuous_mod _).comp (Units.continuous_val.comp continuous_cycHat)) continuous_const
  have hne (m : ℕ+) : (s m).Nonempty := by
    obtain ⟨σ, hσ⟩ := modCyc_surjective m (Units.map (ZHat.mod m).toMonoidHom u)
    exact ⟨σ, (mod_cycHat ..).trans (congrArg Units.val hσ)⟩
  obtain ⟨σ, hσ⟩ := ZHat.exists_all_pnat s hc hne (fun _ _ h _ => ZHat.mod_eq_of_dvd h)
  exact ⟨σ, Units.ext (ZHat.eq_of_mod fun m _ => hσ ⟨m, NeZero.pos m⟩)⟩

private theorem cyclo_isOpen {G H : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H]
    {f : G →* H} (hc : Continuous f) (hs : Function.Surjective f) : IsOpenMap f :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)).isOpenMap

theorem isOpenMap_cycHat : IsOpenMap cycHat :=
  cyclo_isOpen continuous_cycHat cycHat_surjective

/- ### Inertia surjectivity at p -/

theorem exists_inertia_of_primitive {n : ℕ} {x y : Qpbar p}
    (hx : IsPrimitiveRoot x (p ^ n)) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ g ∈ inertia p, g x = y := by
  cases n with
  | zero =>
      have hx' : x = 1 := by simpa using hx.pow_eq_one
      have hy' : y = 1 := by simpa using hy.pow_eq_one
      exact ⟨1, one_mem _, hx'.trans hy'.symm⟩
  | succ n =>
      have hn := norm_p p (unram p)
      have hd := unramNorm_unram p
      have h : IsConjRoot (unram p) y x :=
        (hy.ultra_minpoly hn hd).trans (hx.ultra_minpoly hn hd).symm
      obtain ⟨g, hg⟩ := h.exists_algEquiv
      refine ⟨g.restrictScalars ℚ_[p], ?_, hg⟩
      rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => g.commutes ⟨z, hz⟩

variable (ι : qbar →+* Qpbar p)

theorem modCyc_inertia_surjective (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    ∃ g ∈ inertia p, modCyc (p ^ n) (resQ ι g) = u := by
  have hz := isPrimitiveRoot_tateRoot (p ^ n)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨g, hg, he⟩ := exists_inertia_of_primitive hz'
    (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  refine ⟨g, hg, (modCyc_eq_iff hz ..).mpr (ι.injective ?_)⟩
  rw [resQ_apply, he, map_pow]

theorem modCyc_inertia_prime_surjective (u : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, modCyc p (resQ ι g) = u := by
  have h := modCyc_inertia_surjective ι 1
  rw [pow_one] at h
  exact h u

instance inertiaCompactSpace : CompactSpace (inertia p) :=
  isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

variable (p)

theorem cyc_inertia_surjective (u : ℤ_[p]ˣ) :
    ∃ g ∈ inertia p, cyc p g = u := by
  let i : qbar →+* Qpbar p := Classical.arbitrary _
  let s (n : ℕ) :=
    {g : inertia p | (modCyc (p ^ n) (resQ i g)).val = PadicInt.toZModPow n u.val}
  have hc (n : ℕ) : IsClosed (s n) :=
    isClosed_eq (Units.continuous_val.comp
      ((continuous_modCyc _).comp ((continuous_resQ i).comp continuous_subtype_val))) continuous_const
  have hd (n : ℕ) : s (n + 1) ⊆ s n := by
    intro g hg
    simp only [s, Set.mem_ofPred] at hg ⊢
    rw [← cast_modCyc (pow_dvd_pow p (Nat.le_succ n)), hg,
      PadicInt.cast_toZModPow _ _ (Nat.le_succ n)]
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨g, hg, he⟩ := modCyc_inertia_surjective i n
      (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    exact ⟨⟨g, hg⟩, congrArg Units.val he⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc
  refine ⟨g, g.prop, Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
  rw [← cycQ_resQ i, cycQ_toZModPow]
  exact Set.mem_iInter.mp hg n

theorem cyc_surjective : Function.Surjective (cyc p) := by
  intro u
  obtain ⟨g, _, h⟩ := cyc_inertia_surjective p u
  exact ⟨g, h⟩

theorem cycQ_surjective : Function.Surjective (cycQ p) := by
  intro u
  obtain ⟨g, rfl⟩ := cyc_surjective p u
  exact ⟨_, cycQ_resQ (Classical.arbitrary _) g⟩

theorem isOpenMap_cyc : IsOpenMap (cyc p) :=
  cyclo_isOpen (continuous_cyc p) (cyc_surjective p)

theorem isOpenMap_cycQ : IsOpenMap (cycQ p) :=
  cyclo_isOpen (continuous_cycQ p) (cycQ_surjective p)

theorem isOpenMap_cyc_inertia : IsOpenMap (fun g : inertia p => cyc p g) := by
  refine cyclo_isOpen (f := (cyc p).comp (inertia p).subtype)
    ((continuous_cyc p).comp continuous_subtype_val) fun u => ?_
  obtain ⟨g, hg, he⟩ := cyc_inertia_surjective p u
  exact ⟨⟨g, hg⟩, he⟩

variable {p}

/- ### Evaluation away from p -/

namespace IsGeoFrob

variable {q : ℕ} {g : GQp p} {n : ℕ}

theorem modCyc_inv (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι (g⁻¹))).val = q := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  apply injective_tateChar
  rw [← gal_tateRoot, tateChar_natCast]
  apply ι.injective
  rw [resQ_apply, map_pow]
  exact hg.root hn (by rw [← map_pow, tateRoot_pow, map_one])

theorem modCyc_mul (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι g)).val * q = 1 := by
  rw [← hg.modCyc_inv ι hn, map_inv, map_inv]
  exact Units.mul_inv _

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem cycQ_inv (hg : IsGeoFrob g q) (hne : p ≠ ℓ) :
    (cycQ ℓ (resQ ι (g⁻¹))).val = q := by
  have hp := (Fact.out : p.Prime)
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, map_natCast]
  exact hg.modCyc_inv ι (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp
    (hp.dvd_of_dvd_pow h)))

theorem cycQ_mul (hg : IsGeoFrob g q) (hne : p ≠ ℓ) :
    (cycQ ℓ (resQ ι g)).val * q = 1 := by
  rw [← hg.cycQ_inv ι hne, map_inv, map_inv]
  exact Units.mul_inv _

end IsGeoFrob

theorem modCyc_inertia {g : GQp p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ p ∣ n) : modCyc n (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).modCyc_mul ι hn)

theorem cycQ_inertia {g : GQp p} (hg : g ∈ inertia p)
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : p ≠ ℓ) : cycQ ℓ (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).cycQ_mul ι hne)

variable {ι} {K : IntermediateField ℚ ℂ}

namespace IsGeoFrobK

variable {σ : GK K} {n : ℕ}

theorem modCyc_inv (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.modCyc_inv ι hn

theorem modCyc_mul (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n σ).val * resCard K ι = 1 := by
  rw [← h.modCyc_inv hn, map_inv]
  exact Units.mul_inv _

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem cycQ_inv (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    (cycQ ℓ ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.cycQ_inv ι hne

theorem cycQ_mul (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    (cycQ ℓ σ).val * resCard K ι = 1 := by
  rw [← h.cycQ_inv hne, map_inv]
  exact Units.mul_inv _

theorem cycQ_coe (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    ((cycQ ℓ σ).val : ℚ_[ℓ]) = (resCard K ι : ℚ_[ℓ])⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa using congrArg (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) (h.cycQ_mul hne)

end IsGeoFrobK

/- ### Kernels -/

theorem ker_cycHat_le_modCyc (n : ℕ) : cycHat.ker ≤ (modCyc n).ker := by
  intro σ h
  rw [MonoidHom.mem_ker] at h ⊢
  obtain rfl | hn := eq_or_ne n 0
  · simp [modCyc]
  have : NeZero n := ⟨hn⟩
  exact Units.ext (by rw [← mod_cycHat, h, Units.val_one, map_one, Units.val_one])

theorem ker_modCyc_le {m n : ℕ} [NeZero n] (h : m ∣ n) :
    (modCyc n).ker ≤ (modCyc m).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  exact Units.ext (by rw [← cast_modCyc h, hσ, Units.val_one, ZMod.cast_one h, Units.val_one])

theorem ker_cycHat_le_cycQ (p : ℕ) [Fact p.Prime] :
    cycHat.ker ≤ (cycQ p).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  let P : Nat.Primes := ⟨p, Fact.out⟩
  change cycQ P σ = 1
  exact Units.ext (by rw [← proj_cycHat, hσ, Units.val_one, map_one, Units.val_one])

theorem ker_cycHat_le_iff {H : Subgroup GQ} (hH : IsOpen (H : Set GQ)) :
    cycHat.ker ≤ H ↔ ∃ n : ℕ, n ≠ 0 ∧ (modCyc n).ker ≤ H := by
  constructor
  · intro h
    by_contra! h'
    let s (n : ℕ+) := {σ | modCyc n σ = 1 ∧ σ ∉ H}
    have hc (n : ℕ+) : IsClosed (s n) :=
      (isClosed_eq (continuous_modCyc _) continuous_const).inter hH.isClosed_compl
    have hne (n : ℕ+) : (s n).Nonempty := by
      obtain ⟨σ, hσ, hn⟩ := Set.not_subset.mp (h' n (NeZero.ne _))
      exact ⟨σ, hσ, hn⟩
    obtain ⟨σ, hσ⟩ := ZHat.exists_all_pnat s hc hne
      (fun _ _ d _ he => ⟨ker_modCyc_le d he.1, he.2⟩)
    refine (hσ 1).2 (h (MonoidHom.mem_ker.mpr (Units.ext
      (ZHat.eq_of_mod fun n _ => ?_))))
    have hm : modCyc n σ = 1 := (hσ ⟨n, NeZero.pos n⟩).1
    rw [mod_cycHat, hm, Units.val_one, Units.val_one, map_one]
  · rintro ⟨n, _, hn⟩
    exact (ker_cycHat_le_modCyc n).trans hn

/- The 2-primary Kronecker–Weber theorem for finite abelian
quotients, in kernel form. Assembly node. -/
class KWTwo : Prop where
  kernel (H : Subgroup GQ) (op : IsOpen (H : Set GQ))
    (comm : ∀ x y, x * y * x⁻¹ * y⁻¹ ∈ H)
    (n : ℕ) (ex : ∀ x, x ^ (2 ^ n : ℕ) ∈ H) :
    ∃ m : ℕ, m ≠ 0 ∧ (modCyc m).ker ≤ H

end OAI.NumberTheory.Transcendence.Arith.Local

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/Pointed.lean -/
section

/- # Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

def decompAt : Subgroup (GK K) := (resK K ι).range

def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)

theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩

/- An arithmetic Frobenius, once existence of Frobenius is proved. -/
def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)

theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩

theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩

theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed

instance : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact

theorem isClosed_inertiaAt : IsClosed (inertiaAt K ι : Set (GK K)) :=
  (((isClosed_inertia p).preimage continuous_subtype_val).isCompact.image
    (continuous_resK K ι)).isClosed

instance : CompactSpace (inertiaAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaAt K ι).isCompact

variable {K} [NumberField K] (v : FinPlace K)

/- Fix a point over v. -/
def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose

@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec

abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)

abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)

abbrev arithFrob : GK K := arithFrobAt K (pointAt v)

end Arith

end OAI.NumberTheory.Transcendence

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/PointedFrob.lean -/
section

/- # Conjugacy and pointed Frobenius
Specify `arithFrobAt`; generation; conjugacy package allowing a change of
point above a given place. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith

open Local

variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}

theorem arithFrobAt_spec (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹ := by
  obtain ⟨g,hg,h⟩ := exists_geoFrobAt K ι
  rw [arithFrobAt, map_inv, inv_inv, isGeoFrobK_iff]
  refine ⟨_, ?_, rfl⟩
  exact Classical.epsilon_spec (p := fun g : localGal K ι => IsGeoFrob (g : GQp p) (resCard K ι))
    ⟨⟨g,hg⟩, h⟩

namespace Local.IsGeoFrobK

variable {g : GK K} (h : IsGeoFrobK K ι g)
include h

lemma mem_decompAt : g ∈ decompAt K ι := by
  obtain ⟨t,-,rfl⟩ := (isGeoFrobK_iff ..).mp h
  exact ⟨_,rfl⟩

lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl

lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]

lemma decompAt_le [NumberField K] {H : Subgroup (GK K)} (hH : IsClosed (H : Set (GK K)))
    (hi : inertiaAt K ι ≤ H) (hg : g ∈ H) : decompAt K ι ≤ H :=
  h.range_le H hH (fun _ ht => hi ⟨_,ht,rfl⟩) hg

end Local.IsGeoFrobK

/- Conjugation by σ from pointed data ι to κ. -/
def ConjFrob (ι : qbar →+* Qpbar p) (κ : qbar →+* Qpbar q) (σ : GK K) : Prop :=
  ∀ g, IsGeoFrobK K ι g ↔ IsGeoFrobK K κ (MulAut.conj σ g)

variable [NumberField K]

theorem exists_conjFrob (h : finPlace K ι = finPlace K κ) :
    ∃ σ : GK K, ConjFrob ι κ σ := by
  have : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  exact ((finPlace_eq_iff ..).mp h.symm).isGeoFrobK

variable (K ι) in
theorem conjFrob_pointAt :
    ∃ σ : GK K, ConjFrob ι (pointAt (finPlace K ι)) σ :=
  exists_conjFrob (finPlace_pointAt _).symm

namespace ConjFrob

variable {σ : GK K} (h : ConjFrob ι κ σ)
include h

omit [NumberField K] in
lemma symm : ConjFrob κ ι σ⁻¹ := by
  intro g
  rw [h _, map_inv, MulAut.apply_inv_self]

omit [NumberField K] in
lemma arith (g : GK K) :
    IsGeoFrobK K ι g⁻¹ ↔ IsGeoFrobK K κ (MulAut.conj σ g)⁻¹ := by
  rw [h _, map_inv]

lemma inertia (t : GK K) :
    t ∈ inertiaAt K ι ↔ MulAut.conj σ t ∈ inertiaAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  rw [hg.inertiaAt_iff, h _, map_mul, ← ((h g).mp hg).inertiaAt_iff]

private lemma decomp_one_way {t : GK K} (ht : t ∈ decompAt K ι) :
    MulAut.conj σ t ∈ decompAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  refine hg.decompAt_le (H := (decompAt K κ).comap (MulAut.conj σ)) ?_ ?_ ?_ ht
  · exact (isClosed_decompAt ..).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · exact fun t ht => inertiaAt_le_decompAt K κ ((h.inertia t).mp ht)
  · exact ((h g).mp hg).mem_decompAt

lemma decomp (t : GK K) :
    t ∈ decompAt K ι ↔ MulAut.conj σ t ∈ decompAt K κ :=
  ⟨h.decomp_one_way, fun ht => by
    simpa only [map_inv, MulAut.inv_apply_self] using h.symm.decomp_one_way ht⟩

end ConjFrob

omit [NumberField K] in
private lemma normal_test (N : Subgroup (GK K)) [N.Normal]
    {A B : Subgroup (GK K)} {σ : GK K}
    (h : ∀ g, g ∈ A ↔ MulAut.conj σ g ∈ B) : A ≤ N ↔ B ≤ N := by
  have hn : ∀ g, g ∈ N ↔ MulAut.conj σ g ∈ N := by
    exact Subgroup.mem_normalizer_iff.mp (by simp [Subgroup.normalizer_eq_top])
  constructor
  · intro le g hg
    obtain ⟨t,rfl⟩ := (MulAut.conj σ).surjective g
    exact (hn _).mp (le ((h _).mpr hg))
  exact fun le g hg => (hn _).mpr (le ((h _).mp hg))

variable (ι)

lemma decompGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    decompGroup (finPlace K ι) ≤ N ↔ decompAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.decomp).symm

lemma inertiaGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    inertiaGroup (finPlace K ι) ≤ N ↔ inertiaAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.inertia).symm

end Arith

end OAI.NumberTheory.Transcendence

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/GlobalPlace.lean -/
section

/- # Places of the algebraic closure

When working at p-adic places of the algebraic closure, we usually use
embeddings. Here we make explicit the relation with normalized
absolute values, decomposition and inertia groups.

Normalization: value `1/p` at `p`. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable {p : ℕ} [Fact p.Prime]

/- All places of the algebraic closure above p arise from embeddings. -/
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_emb_abv {w : AbsoluteValue qbar ℝ} (hw : IsNonarchimedean w)
    (hp : w p = (p : ℝ)⁻¹) :
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖ := by
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let s (x : qbar) : Set GQ := {σ | w x = ‖ι (σ x)‖}
  suffices (Set.univ ∩ ⋂ x, s x).Nonempty by
    obtain ⟨σ,-,hσ⟩ := this
    exact ⟨ι.comp σ.toRingHom, Set.mem_iInter.mp hσ⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x
    apply isClosed_eq continuous_const
    exact continuous_iff_continuousAt.mpr fun σ =>
      continuousAt_const (y := ‖ι (σ x)‖) |>.congr <| by
        filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ]
          with τ hτ using (congrArg (fun z => ‖ι z‖) hτ.symm)
  intro t
  let B := adjoin ℚ (t : Set qbar)
  have : FiniteDimensional ℚ B :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField B := NumberField.of_module_finite ℚ B
  let f := B.val.toRingHom
  let wB := w.comp f.injective
  have hwB : IsNonarchimedean wB := by
    intro x y
    change w (f (x+y)) ≤ max (w (f x)) (w (f y))
    rw [map_add]; apply hw
  have hpB : wB p = (p : ℝ)⁻¹ := by
    change w (f p) = (p : ℝ)⁻¹
    rw [map_natCast]; exact hp
  obtain ⟨v,hv⟩ := PPlace.exists_abv_eq hwB Fact.out hpB
  let := v.embedding.toAlgebra
  let g : qbar →ₐ[B] Qpbar p := IsAlgClosed.lift
  obtain ⟨σ,hσ⟩ := exists_gq_comp ι g.toRingHom
  refine ⟨σ, Set.mem_univ _, Set.mem_iInter₂.mpr ?_⟩
  intro x hx
  let y : B := ⟨x, subset_adjoin _ _ hx⟩
  change wB y = ‖(ι.comp σ.toRingHom) x‖
  rw [← hv, hσ, ← v.norm_embedding]
  exact congrArg norm (g.commutes y).symm

variable (ι : qbar →+* Qpbar p)

/- Conversely. -/
theorem exists_abv_of_emb :
    ∃ w : AbsoluteValue qbar ℝ, IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹ ∧ ∀ x, w x = ‖ι x‖ := by
  refine ⟨(NormedField.toAbsoluteValue _).comp ι.injective, ?_, ?_, fun _ => rfl⟩
  · intro x y; change ‖ι (x+y)‖ ≤ _; rw [map_add]; exact IsUltrametricDist.norm_add_le_max ..
  · change ‖ι p‖ = _; rw [map_natCast]; exact norm_p p _

/- Under `resQ` (which is injective with range exactly the
decomposition group by `resQ_injective`, `mem_range_resQ`),
inertia agrees precisely with inertia for this absolute value:
the elements of the decomposition group acting trivially on the
residue field. -/
theorem mem_inertia_iff_global (g : GQp p) :
    g ∈ inertia p ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι (resQ ι g x - x)‖ < 1 := by
  simp only [mem_inertia_iff_norm, map_sub, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        ((isometry_algHom g.toAlgHom).continuous.sub continuous_id)

end OAI.NumberTheory.Transcendence.Arith.Local

end

end

/- OAI/NumberTheory/Transcendence/Arith/Local/Coverage.lean -/
section

/- # Summary: place and Galois conventions

Corroboration results to help check the finite place conventions in
particular in paper 1. Includes:
* GK/localGal are the actual absolute Galois groups
  of the subfield of ℂ / the completion formed via ι;
* every finite place (prime; normalization compatible with ℚₚ)
  arises; equality = SamePlace; similarly for places (normalized
  valuations) of the algebraic closure; extensions of embeddings,
  change of embeddings;
* decomposition, inertia, Frobenius (geometric; all lifts);
* residue cardinality, degree, unramifiedness. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

/- Claims for each embedding. -/
structure PlaceIdentification (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  place : (finPlace K ι).resPrime.val = p
  norm (x : K) : (finPlace K ι).abv x = ‖ι (inclQbar K x)‖
  equality (ι') : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι'
  orbit (ι') : SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι'
  completion : CompleteSpace (localField K ι) ∧ DenseRange (toLocal K ι) ∧
    ∀ x : K, (toLocal K ι x : Qpbar p) = ι (inclQbar K x)
  residue : resCard K ι = (finPlace K ι).asIdeal.absNorm ∧ resDeg K ι = (finPlace K ι).f
  degree : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).e * resDeg K ι
  degreeOne : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1
  unram : localField K ι ≤ Local.unram p ↔ (finPlace K ι).e = 1
  localGalois :
    IsAlgClosure (localField K ι) (Qpbar p) ∧
    ∃ e : localGal K ι ≃ₜ* Gal(Qpbar p/localField K ι), ∀ g x, e g x = (g : GQp p) x
  restriction : Topology.IsClosedEmbedding (resK K ι) ∧
    ∀ g x, ι ((resK K ι g : GQ) x) = (g : GQp p) (ι x)
  decomposition (σ : GK K) :
    σ ∈ decompAt K ι ↔ ∀ x, ‖ι ((σ : GQ) x)‖ = ‖ι x‖
  inertia (σ : GK K) :
    σ ∈ inertiaAt K ι ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x - x)‖ < 1
  frobenius (σ : GK K) :
    IsGeoFrobK K ι σ ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x ^ resCard K ι - x)‖ < 1
  exists_frobenius : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  frobenius_coset (σ : GK K) : IsGeoFrobK K ι σ →
    ∀ τ, IsGeoFrobK K ι τ ↔ σ⁻¹ * τ ∈ inertiaAt K ι

/- Claims at each rational prime. -/
structure PlaceCoverageAt (p : ℕ) [Fact p.Prime] : Prop where
  closure (w : AbsoluteValue qbar ℝ) :
    (IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹) ↔
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖
  cp (f : qbar →+* ℂ_[p]) :
    ∃ ι : qbar →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp ι = f
  extend (K : IntermediateField ℚ ℂ) [NumberField K] (i : K →+* Qpbar p) :
    ∃ ι : qbar →+* Qpbar p, ι.comp (inclQbar K).toRingHom = i
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinPlace K) :
    v.resPrime.val = p → ∃ ι : qbar →+* Qpbar p, finPlace K ι = v
  abv (K : IntermediateField ℚ ℂ) [NumberField K] (w : AbsoluteValue K ℝ) :
    IsNonarchimedean w → w p = (p : ℝ)⁻¹ → ∃ v : PPlace K p, v.val.abv = w
  identify (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    PlaceIdentification K ι
  maxUnram (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F

set_option synthInstance.maxHeartbeats 200000 in
structure PlaceCoverage : Prop where
  globalGalois (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    letI := qbAlg K
    IsAlgClosure K qbar ∧
    ∃ e : GK K ≃ₜ* Gal(qbar/K), ∀ g x, e g x = (g : GQ) x
  place (p : ℕ) [Fact p.Prime] : PlaceCoverageAt p

-- In particular `decompAt` above is by definition the range of resK,
-- and inertiaAt is the image of local inertia.

variable (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

/- Krull topology upgrade of a Galois group isomorphism given by identity. -/
private theorem gal {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A C] [Algebra B C]
    [Algebra.IsAlgebraic A C] [Algebra.IsAlgebraic B C] [IsAlgClosed C]
    {H : Subgroup Gal(C/A)}
    (e : H ≃* Gal(C/B)) (he : ∀ g x, e g x = (g : Gal(C/A)) x) :
    IsAlgClosure B C ∧ ∃ e : H ≃ₜ* Gal(C/B), ∀ g x, e g x = (g : Gal(C/A)) x := by
  refine ⟨⟨inferInstance,inferInstance⟩, ⟨e, ?_, ?_⟩, he⟩
  · change Continuous e
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [he]
      exact continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [Function.comp_apply, ← he, e.apply_symm_apply]
      exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ

private theorem frob_iff (g : GQp p) (q : ℕ) :
    IsGeoFrob g q ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((resQ ι g) x ^ q - x)‖ < 1 := by
  simp only [map_sub, map_pow, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        (((isometry_algHom g.toAlgHom).continuous.pow q).sub continuous_id)

theorem placeIdentification [NumberField K] : PlaceIdentification K ι where
  place := resPrime_finPlace ..
  norm := abv_finPlace K ι
  equality _ := finPlace_eq_iff ..
  orbit _ := samePlace_iff_orbit
  completion := ⟨inferInstance,denseRange_toLocal K ι,coe_toLocal K ι⟩
  residue := ⟨resCard_eq_absNorm ..,resDeg_eq_f ..⟩
  degree := finrank_localField_eq ..
  degreeOne := localField_eq_bot_iff ..
  unram := by rw [localField_le_unram, inertia_le_localGal_iff]
  localGalois := by
    rw [← fixingSubgroup_localField]
    exact gal (fixingSubgroupEquiv _) (fun _ _ => rfl)
  restriction := ⟨isClosedEmbedding_resK .., fun _ _ => resQ_apply ..⟩
  decomposition := mem_range_resK K ι
  inertia σ := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,(mem_inertia_iff_global ι g).mp hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,(mem_inertia_iff_global ι g).mpr h,rfl⟩
  frobenius σ := by
    rw [isGeoFrobK_iff]
    simp_rw [frob_iff ι]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,h,rfl⟩
  exists_frobenius := arithFrobAt_spec ..
  frobenius_coset _ h := h.iff_inv_mul_mem

theorem placeCoverage : PlaceCoverage where
  globalGalois K h := by
    let := qbAlg K
    have := qbAlg_alg (K := K)
    exact gal (GKEquiv K) fun _ _ => rfl
  place p hp := {
    closure w := by
      constructor
      · rintro ⟨hn,hw⟩; exact exists_emb_abv hn hw
      · rintro ⟨ι,h⟩
        obtain ⟨w',hna,hw,e⟩ := exists_abv_of_emb ι
        have : w = w' := DFunLike.ext _ _ fun x => (h x).trans (e x).symm
        exact this.symm ▸ And.intro hna hw
    cp := exists_qpbar_comp
    extend K _ := emb_surjective p K
    finite K _ v hv := by
      obtain ⟨ι,h⟩ := pPlace_surjective K p ⟨v,hv⟩
      exact ⟨ι,congrArg Subtype.val h⟩
    abv _ _ _ hw := PPlace.exists_abv_eq hw Fact.out
    identify K _ ι := placeIdentification K ι
    maxUnram _ _ := le_unram_iff_finrank_res
  }

end OAI.NumberTheory.Transcendence.Arith.Local

end

end
