import Conjectures.Erdos.P269.Part11
noncomputable section
/- Inlined local module SourcePolarityFrames. -/
section






/-! Active row coordinates for a compact polyhedron with simple vertices. -/

open scoped BigOperators Topology
open Set Filter

namespace Erdos269Proof

section Frame

variable {R E : Type*} [AddCommGroup E] [Module ℝ E]

def sourceRowMap (rows : R → E →ₗ[ℝ] ℝ) (I : Finset R) : E →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi (fun i : I => rows i)

theorem sourceRowMap_apply (rows : R → E →ₗ[ℝ] ℝ) (I : Finset R) (x : E) (i : I) :
    sourceRowMap rows I x i = rows i x := rfl

theorem sourceRowMap_basis_subset [DecidableEq R] (rows : R → E →ₗ[ℝ] ℝ) (I : Finset R)
    (hinj : Function.Injective (sourceRowMap rows I)) :
    ∃ J ⊆ I, Function.Bijective (sourceRowMap rows J) := by
  classical
  let candidates := I.powerset.filter (fun J => Function.Injective (sourceRowMap rows J))
  have hc : candidates.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl I), hinj⟩⟩
  obtain ⟨J, hJ, hmin⟩ := candidates.exists_min_image Finset.card hc
  have hJI := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  have hJinj := (Finset.mem_filter.mp hJ).2
  refine ⟨J, hJI, hJinj, ?_⟩
  by_contra hsurj
  have hproper : (sourceRowMap rows J).range < ⊤ := lt_top_iff_ne_top.mpr
    (fun h => hsurj (LinearMap.range_eq_top.mp h))
  obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hproper inferInstance
  have hvanish (x : E) : f (sourceRowMap rows J x) = 0 := by
    have hm : f (sourceRowMap rows J x) ∈ (sourceRowMap rows J).range.map f :=
      Submodule.mem_map.mpr ⟨_, LinearMap.mem_range_self _ _, rfl⟩
    simpa [hzero] using hm
  obtain ⟨j, hj⟩ : ∃ j : J, f (Pi.single j 1) ≠ 0 := by
    by_contra! hall
    apply hf
    apply LinearMap.ext
    intro x
    change f x = 0
    have hrep : x = ∑ i : J, x i • Pi.single i (1 : ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    conv_lhs => rw [hrep]
    simp [hall, map_sum]
  have herase : Function.Injective (sourceRowMap rows (J.erase j.val)) := by
    intro x y hxy
    have heq (i : J) (hne : i ≠ j) : rows i x = rows i y := by
      have hmem : i.val ∈ J.erase j.val := Finset.mem_erase.mpr
        ⟨fun h => hne (Subtype.ext h), i.property⟩
      exact congrFun hxy ⟨i.val, hmem⟩
    have hrep : sourceRowMap rows J x - sourceRowMap rows J y =
        (rows j x - rows j y) • Pi.single j (1 : ℝ) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [sourceRowMap_apply]
      · simp [sourceRowMap_apply, hi, heq i hi]
    have hz := congrArg f hrep
    simp only [map_sub, hvanish, sub_self, map_smul, smul_eq_mul] at hz
    have hjxy := sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hj)
    apply hJinj
    funext i
    by_cases hi : i = j
    · subst i
      exact hjxy
    · exact heq i hi
  have hm : J.erase j.val ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hJI), herase⟩
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem j.property)) (hmin _ hm)

noncomputable def sourceApex (rows : R → E →ₗ[ℝ] ℝ) (bound : R → ℝ)
    (I : Finset R) : E := by
  classical
  exact if h : Function.Bijective (sourceRowMap rows I) then
    (LinearEquiv.ofBijective (sourceRowMap rows I) h).symm (fun i => bound i) else 0

noncomputable def sourceRay [DecidableEq R] (rows : R → E →ₗ[ℝ] ℝ)
    (I : Finset R) (i : R) : E := by
  classical
  exact if h : Function.Bijective (sourceRowMap rows I) then
    if hi : i ∈ I then (LinearEquiv.ofBijective (sourceRowMap rows I) h).symm
      (Pi.single ⟨i, hi⟩ (-1 : ℝ)) else 0 else 0

theorem sourceApex_tight (rows : R → E →ₗ[ℝ] ℝ) (bound : R → ℝ)
    (I : Finset R) (hI : Function.Bijective (sourceRowMap rows I)) {i : R} (hi : i ∈ I) :
    rows i (sourceApex rows bound I) = bound i := by
  unfold sourceApex
  rw [dite_eq_left hI]
  exact congrFun ((LinearEquiv.ofBijective (sourceRowMap rows I) hI).apply_symm_apply _) ⟨i, hi⟩

theorem sourceRay_eval [DecidableEq R] (rows : R → E →ₗ[ℝ] ℝ)
    (I : Finset R) (hI : Function.Bijective (sourceRowMap rows I)) {i j : R}
    (hi : i ∈ I) (hj : j ∈ I) : rows j (sourceRay rows I i) = if j = i then -1 else 0 := by
  classical
  unfold sourceRay
  rw [dite_eq_left hI, dite_eq_left hi]
  have hs := congrFun ((LinearEquiv.ofBijective (sourceRowMap rows I) hI).apply_symm_apply
    (Pi.single (⟨i, hi⟩ : I) (-1))) ⟨j, hj⟩
  change rows j _ = _ at hs
  simpa [Pi.single_apply, Subtype.ext_iff] using hs

theorem sourceRay_decomposition [DecidableEq R] (rows : R → E →ₗ[ℝ] ℝ)
    (bound : R → ℝ) (I : Finset R) (hI : Function.Bijective (sourceRowMap rows I)) (x : E) :
    x - sourceApex rows bound I = ∑ i ∈ I, (bound i - rows i x) • sourceRay rows I i := by
  classical
  apply hI.injective
  funext j
  change rows j.val _ = rows j.val _
  rw [map_sub, sourceApex_tight rows bound I hI j.property, map_sum,
    Finset.sum_eq_single_of_mem j.val j.property]
  · simp [sourceRay_eval rows I hI j.property j.property]
  · intro i hi hne
    simp [sourceRay_eval rows I hI hi j.property, Ne.symm hne]

end Frame

section Polyhedron

variable {R E : Type*} [Fintype R] [DecidableEq R]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceRegion (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) : Set E :=
  {x | ∀ i, rows i x ≤ bound i}

def sourceFace (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) (J : Finset R) : Set E :=
  {x ∈ sourceRegion rows bound | ∀ j ∈ J, rows j x = bound j}

noncomputable def sourceTight (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) (x : E) : Finset R := by
  classical
  exact Finset.univ.filter (fun i => rows i x = bound i)

omit [DecidableEq R] in
theorem mem_sourceTight (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) (x : E) (i : R) :
    i ∈ sourceTight rows bound x ↔ rows i x = bound i := by
  classical simp [sourceTight]

noncomputable def sourceVertices (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) : Finset (Finset R) := by
  classical
  exact (Finset.univ : Finset R).powerset.filter (fun I =>
    Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I) ∧
      sourceApex (fun i => (rows i).toLinearMap) bound I ∈ sourceRegion rows bound)

omit [DecidableEq R] in
theorem mem_sourceVertices (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) (I : Finset R) :
    I ∈ sourceVertices rows bound ↔
      Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I) ∧
        sourceApex (fun i => (rows i).toLinearMap) bound I ∈ sourceRegion rows bound := by
  classical simp [sourceVertices]

def sourceSimple (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) : Prop :=
  ∀ I ∈ sourceVertices rows bound,
    sourceTight rows bound (sourceApex (fun i => (rows i).toLinearMap) bound I) = I

omit [Fintype R] [DecidableEq R] in
theorem sourceRegion_isClosed (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ) :
    IsClosed (sourceRegion rows bound) := by
  rw [show sourceRegion rows bound = ⋂ i, {x | rows i x ≤ bound i} by ext x; simp [sourceRegion]]
  exact isClosed_iInter (fun i => isClosed_le (rows i).continuous continuous_const)

omit [Fintype R] [DecidableEq R] in
theorem sourceFace_isCompact (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (hc : IsCompact (sourceRegion rows bound)) (J : Finset R) :
    IsCompact (sourceFace rows bound J) := by
  rw [show sourceFace rows bound J = sourceRegion rows bound ∩
    ⋂ i : J, {x | rows i x = bound i} by ext x; simp [sourceFace, Subtype.forall]]
  exact hc.inter_right (isClosed_iInter (fun i => isClosed_eq (rows i).continuous continuous_const))

omit [DecidableEq R] in
theorem sourceRegion_eventually_line (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    {x : E} (hx : x ∈ sourceRegion rows bound) (d : E)
    (hd : ∀ i ∈ sourceTight rows bound x, rows i d ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ sourceRegion rows bound := by
  have hrow (i : R) : ∀ᶠ t : ℝ in 𝓝[>] 0, rows i (x + t • d) ≤ bound i := by
    by_cases hi : i ∈ sourceTight rows bound x
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp only [map_add, map_smul, smul_eq_mul, (mem_sourceTight rows bound x i).mp hi]
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht'.le (hd i hi)]
    · have hlt : rows i x < bound i := lt_of_le_of_ne (hx i)
        (fun h => hi ((mem_sourceTight rows bound x i).mpr h))
      have hcont : Continuous (fun t : ℝ => rows i (x + t • d)) := by fun_prop
      have he : ∀ᶠ t : ℝ in 𝓝 0, rows i (x + t • d) < bound i :=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      exact (he.filter_mono nhdsWithin_le_nhds).mono (fun _ => le_of_lt)
  exact (Filter.eventually_all.mpr hrow).mono fun _ h => h

end Polyhedron

end Erdos269Proof

end

/- Inlined local module SourcePolarityFaces. -/
section



/-! Every nonempty tight-row face has a unique height-minimizing active basis. -/

open scoped BigOperators Topology
open Set Filter

namespace Erdos269Proof

variable {R E : Type*} [Fintype R] [DecidableEq R]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sourceFace_minimum_basis (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (hc : IsCompact (sourceRegion rows bound)) (simple : sourceSimple rows bound)
    (J : Finset R) (hne : (sourceFace rows bound J).Nonempty) (height : E →L[ℝ] ℝ) :
    ∃ I ∈ sourceVertices rows bound, J ⊆ I ∧
      IsMinOn height (sourceFace rows bound J)
        (sourceApex (fun i => (rows i).toLinearMap) bound I) := by
  classical
  let face := sourceFace rows bound J
  have hcface : IsCompact face := sourceFace_isCompact rows bound hc J
  obtain ⟨z, hz, hmin⟩ := hcface.exists_isMinOn hne height.continuous.continuousOn
  let mins := face ∩ {x | height x = height z}
  have hcmins : IsCompact mins := hcface.inter_right (isClosed_eq height.continuous continuous_const)
  have hnmins : mins.Nonempty := ⟨z, hz, rfl⟩
  obtain ⟨x, hxe⟩ := hcmins.extremePoints_nonempty hnmins
  have hx : x ∈ mins := hxe.1
  have hxface : x ∈ sourceFace rows bound J := hx.1
  have hxtight : J ⊆ sourceTight rows bound x := fun i hi =>
    (mem_sourceTight rows bound x i).mpr (hxface.2 i hi)
  have hxopt : IsMinOn height face x := by
    rw [isMinOn_iff]
    intro w hw
    exact hx.2.le.trans ((isMinOn_iff.mp hmin) w hw)
  let linearRows := fun i => (rows i).toLinearMap
  have hinj : Function.Injective (sourceRowMap linearRows (sourceTight rows bound x)) := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro d hd
    rw [Submodule.mem_bot]
    have hkill (i : R) (hi : i ∈ sourceTight rows bound x) : rows i d = 0 :=
      congrFun (LinearMap.mem_ker.mp hd) ⟨i, hi⟩
    have hface (v : E) (hv : ∀ i ∈ sourceTight rows bound x, rows i v = 0) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ face := by
      filter_upwards [sourceRegion_eventually_line rows bound hxface.1 v (fun i hi => (hv i hi).le)]
        with t ht
      exact ⟨ht, fun i hi => by simp [hxface.2 i hi, hv i (hxtight hi)]⟩
    have hev := (hface d hkill).and
      (hface (-d) (fun i hi => by simp [hkill i hi])) |>.and eventually_mem_nhdsWithin
    obtain ⟨t, ⟨htp, htm⟩, ht⟩ := hev.exists
    have htpos : 0 < t := ht
    rw [smul_neg, ← sub_eq_add_neg] at htm
    have h1 := (isMinOn_iff.mp hxopt) _ htp
    have h2 := (isMinOn_iff.mp hxopt) _ htm
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1 h2
    have hstep : t * height d = 0 := by linarith
    have hleft : x - t • d ∈ mins := ⟨htm, by
      change height (x - t • d) = height z
      simp only [map_sub, map_smul, smul_eq_mul, hstep, sub_zero]
      exact hx.2⟩
    have hright : x + t • d ∈ mins := ⟨htp, by
      change height (x + t • d) = height z
      simp only [map_add, map_smul, smul_eq_mul, hstep, add_zero]
      exact hx.2⟩
    letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have hsame := (mem_extremePoints_iff_left.mp hxe).2 _ hleft _ hright
      (mem_openSegment_sub_add (𝕜 := ℝ) x (t • d))
    exact (smul_eq_zero.mp (sub_eq_self.mp hsame)).resolve_left htpos.ne'
  obtain ⟨I, hItight, hI⟩ := sourceRowMap_basis_subset linearRows (sourceTight rows bound x) hinj
  have hapex : sourceApex linearRows bound I = x := by
    apply hI.injective
    funext i
    exact (sourceApex_tight linearRows bound I hI i.property).trans
      ((mem_sourceTight rows bound x i).mp (hItight i.property)).symm
  have hvertex : I ∈ sourceVertices rows bound := (mem_sourceVertices rows bound I).mpr
    ⟨hI, hapex.symm ▸ hxface.1⟩
  have htight_eq := simple I hvertex
  change sourceTight rows bound (sourceApex linearRows bound I) = I at htight_eq
  rw [hapex] at htight_eq
  have hJI : J ⊆ I := htight_eq ▸ hxtight
  refine ⟨I, hvertex, hJI, ?_⟩
  rwa [hapex]

theorem sourceFace_unique_minimum (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (I J : Finset R) (hI : I ∈ sourceVertices rows bound)
    (height : E →L[ℝ] ℝ)
    (hpos : ∀ i ∈ I \ J, 0 < height (sourceRay (fun r => (rows r).toLinearMap) I i)) :
    ∀ x ∈ sourceFace rows bound J,
      x ≠ sourceApex (fun i => (rows i).toLinearMap) bound I →
      height (sourceApex (fun i => (rows i).toLinearMap) bound I) < height x := by
  classical
  let linearRows := fun i => (rows i).toLinearMap
  let apex := sourceApex linearRows bound I
  have hframe := ((mem_sourceVertices rows bound I).mp hI).1
  intro x hx hne
  have hcoeff (i : R) (hi : i ∈ I) : 0 ≤ (bound i - rows i x) * height (sourceRay linearRows I i) := by
    by_cases hj : i ∈ J
    · rw [hx.2 i hj, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.mpr (hx.1 i)) (hpos i (Finset.mem_sdiff.mpr ⟨hi, hj⟩)).le
  obtain ⟨i, hi, hstrict⟩ : ∃ i ∈ I, rows i x < bound i := by
    by_contra! hn
    apply hne
    apply hframe.injective
    funext i
    exact ((hx.1 i).antisymm (hn i i.property)).trans
      (sourceApex_tight linearRows bound I hframe i.property).symm
  have hnot : i ∉ J := fun h => hstrict.ne (hx.2 i h)
  have hp : 0 < (bound i - rows i x) * height (sourceRay linearRows I i) :=
    mul_pos (sub_pos.mpr hstrict) (hpos i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩))
  have hs := congrArg height (sourceRay_decomposition linearRows bound I hframe x)
  simp only [map_sub, map_sum, map_smul, smul_eq_mul] at hs
  have hsum := Finset.sum_pos' hcoeff ⟨i, hi, hp⟩
  change height apex < height x
  exact sub_pos.mp (hs.symm ▸ hsum)

theorem sourceFace_minimum_ray_positive (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (simple : sourceSimple rows bound) {I J : Finset R} (hI : I ∈ sourceVertices rows bound)
    (height : E →L[ℝ] ℝ)
    (hgeneric : ∀ i ∈ I, height (sourceRay (fun r => (rows r).toLinearMap) I i) ≠ 0)
    (hmin : IsMinOn height (sourceFace rows bound J)
      (sourceApex (fun i => (rows i).toLinearMap) bound I)) (hJI : J ⊆ I) :
    ∀ i ∈ I \ J, 0 < height (sourceRay (fun r => (rows r).toLinearMap) I i) := by
  classical
  let linearRows := fun i => (rows i).toLinearMap
  let apex := sourceApex linearRows bound I
  obtain ⟨hframe, hregion⟩ := (mem_sourceVertices rows bound I).mp hI
  intro i hi
  obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp hi
  let ray := sourceRay linearRows I i
  have hlocal : ∀ᶠ t : ℝ in 𝓝[>] 0, apex + t • ray ∈ sourceRegion rows bound := by
    apply sourceRegion_eventually_line rows bound hregion
    intro j hj
    change j ∈ sourceTight rows bound (sourceApex linearRows bound I) at hj
    rw [simple I hI] at hj
    change linearRows j (sourceRay linearRows I i) ≤ 0
    rw [sourceRay_eval linearRows I hframe hiI hj]
    split_ifs <;> norm_num
  obtain ⟨t, ht, hpos⟩ := (hlocal.and eventually_mem_nhdsWithin).exists
  have hpos' : 0 < t := hpos
  have hface : apex + t • ray ∈ sourceFace rows bound J := by
    refine ⟨ht, fun j hj => ?_⟩
    have hjI := hJI hj
    have hjne : j ≠ i := fun h => hiJ (h ▸ hj)
    simp only [map_add, map_smul, smul_eq_mul]
    change linearRows j apex + t * linearRows j ray = bound j
    simp [apex, ray, sourceApex_tight linearRows bound I hframe hjI,
      sourceRay_eval linearRows I hframe hiI hjI, hjne]
  have hheight := (isMinOn_iff.mp hmin) _ hface
  change height apex ≤ height (apex + t • ray) at hheight
  simp only [map_add, map_smul, smul_eq_mul] at hheight
  have hn : 0 ≤ t * height ray := by linarith
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hn hpos') (hgeneric i hiI).symm

theorem minimizingBases_card_face (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (hc : IsCompact (sourceRegion rows bound)) (simple : sourceSimple rows bound)
    (height : E →L[ℝ] ℝ) (hgeneric : ∀ I ∈ sourceVertices rows bound, ∀ i ∈ I,
      height (sourceRay (fun r => (rows r).toLinearMap) I i) ≠ 0) (J : Finset R) :
    ((minimizingBases (sourceVertices rows bound)
      (fun I i => 0 < height (sourceRay (fun r => (rows r).toLinearMap) I i)) J).card : ℤ) =
      predicateBit (sourceFace rows bound J).Nonempty := by
  classical
  let linearRows := fun i => (rows i).toLinearMap
  let regionVertices := sourceVertices rows bound
  let method := fun I i => 0 < height (sourceRay linearRows I i)
  have mem_minimum (I : Finset R) : I ∈ minimizingBases regionVertices method J ↔
      I ∈ regionVertices ∧ J ⊆ I ∧ ∀ i ∈ I \ J, method I i := by simp [minimizingBases]
  have apex_face (I : Finset R) (hI : I ∈ regionVertices) (hsub : J ⊆ I) :
      sourceApex linearRows bound I ∈ sourceFace rows bound J := by
    obtain ⟨hframe, hregion⟩ := (mem_sourceVertices rows bound I).mp hI
    exact ⟨hregion, fun i hi => sourceApex_tight linearRows bound I hframe (hsub hi)⟩
  by_cases hne : (sourceFace rows bound J).Nonempty
  · obtain ⟨I, hI, hJI, hmin⟩ := sourceFace_minimum_basis rows bound hc simple J hne height
    have hpos := sourceFace_minimum_ray_positive rows bound simple hI height (hgeneric I hI) hmin hJI
    have heq : minimizingBases regionVertices method J = {I} := by
      ext K
      rw [mem_minimum, Finset.mem_singleton]
      constructor
      · rintro ⟨hK, hJK, hposK⟩
        have heq : sourceApex linearRows bound I = sourceApex linearRows bound K := by
          by_contra hdiff
          have hs := sourceFace_unique_minimum rows bound K J hK height hposK
            _ (apex_face I hI hJI) hdiff
          exact (not_lt_of_ge ((isMinOn_iff.mp hmin) _ (apex_face K hK hJK))) hs
        rw [← simple K hK, ← simple I hI, heq]
      · rintro rfl
        exact ⟨hI, hJI, hpos⟩
    change ((minimizingBases regionVertices method J).card : ℤ) = _
    simp [heq, predicateBit, hne]
  · have hempty : minimizingBases regionVertices method J = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨hvertex, hJI, _⟩ := (mem_minimum I).mp hI
      exact hne ⟨_, apex_face I hvertex hJI⟩
    change ((minimizingBases regionVertices method J).card : ℤ) = _
    simp [hempty, predicateBit, hne]

end Erdos269Proof

end

/- Inlined local module SourcePolarityIdentity. -/
section



/-! Pointwise polarized cone identity for compact real source polyhedra. -/

open scoped BigOperators Topology
open Set Filter

namespace Erdos269Proof

variable {R E : Type*} [Fintype R] [DecidableEq R]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceHeightGeneric (rows : R → E →L[ℝ] ℝ) (height : E →L[ℝ] ℝ) : Prop :=
  ∀ I : Finset R, Function.Bijective (sourceRowMap (fun r => (rows r).toLinearMap) I) →
    ∀ i ∈ I, height (sourceRay (fun r => (rows r).toLinearMap) I i) ≠ 0

theorem sourceHeight_exists (rows : R → E →L[ℝ] ℝ) :
    ∃ height, sourceHeightGeneric rows height := by
  classical
  let linearRows := fun i => (rows i).toLinearMap
  let RayIndex := {p : Finset R × R //
    Function.Bijective (sourceRowMap linearRows p.1) ∧ p.2 ∈ p.1}
  let f (p : RayIndex) : Module.Dual ℝ (E →L[ℝ] ℝ) :=
    { toFun := fun height => height (sourceRay linearRows p.val.1 p.val.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf (p : RayIndex) : ∃ height, f p height ≠ 0 := by
    refine ⟨rows p.val.2, ?_⟩
    change linearRows p.val.2 (sourceRay linearRows p.val.1 p.val.2) ≠ 0
    rw [sourceRay_eval linearRows p.val.1 p.property.1 p.property.2 p.property.2]
    simp
  obtain ⟨height, hheight⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  exact ⟨height, fun I hi i hii => hheight ⟨(I, i), hi, hii⟩⟩

theorem sourceHeight_separates (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (height : E →L[ℝ] ℝ) (hgeneric : sourceHeightGeneric rows height) (x : E)
    (hout : x ∉ sourceRegion rows bound) :
    ∃ h : E →L[ℝ] ℝ, sourceHeightGeneric rows h ∧
      ∀ I ∈ sourceVertices rows bound,
        h x < h (sourceApex (fun i => (rows i).toLinearMap) bound I) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, bound j < rows j x := by simpa [sourceRegion, not_le] using hout
  let linearRows := fun i => (rows i).toLinearMap
  let varied (t : ℝ) : E →L[ℝ] ℝ := -rows j + t • height
  have hvalue (t : ℝ) (y : E) : varied t y = -rows j y + t * height y := by
    simp [varied]
  have hnonzero (I : Finset R) (i : R)
      (hI : Function.Bijective (sourceRowMap linearRows I)) (hi : i ∈ I) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, varied t (sourceRay linearRows I i) ≠ 0 := by
    let y := sourceRay linearRows I i
    by_cases hz : rows j y = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      change varied t y ≠ 0
      rw [hvalue, hz, neg_zero, zero_add]
      exact mul_ne_zero ht'.ne' (hgeneric I hI i hi)
    · have hcont : Continuous (fun t : ℝ => -rows j y + t * height y) := by fun_prop
      have he : ∀ᶠ t : ℝ in 𝓝 0, -rows j y + t * height y ≠ 0 :=
        hcont.continuousAt.eventually_ne (by simpa using hz)
      exact (he.filter_mono nhdsWithin_le_nhds).mono (fun t ht => by simpa [hvalue] using ht)
  have hgen : ∀ᶠ t : ℝ in 𝓝[>] 0, sourceHeightGeneric rows (varied t) := by
    apply Filter.eventually_all.mpr
    intro I
    by_cases hI : Function.Bijective (sourceRowMap linearRows I)
    · exact ((Filter.eventually_all_finset I).mpr fun i hi => hnonzero I i hI hi).mono
        (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hI h))
  have hapex (I : Finset R) (hI : I ∈ sourceVertices rows bound) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, varied t x < varied t (sourceApex linearRows bound I) := by
    let y := sourceApex linearRows bound I
    have hy := ((mem_sourceVertices rows bound I).mp hI).2 j
    have hsep : -rows j x < -rows j y := by linarith
    have hxcont : Continuous (fun t : ℝ => -rows j x + t * height x) := by fun_prop
    have hycont : Continuous (fun t : ℝ => -rows j y + t * height y) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, -rows j x + t * height x < -rows j y + t * height y :=
      hxcont.continuousAt.eventually_lt hycont.continuousAt (by simpa using hsep)
    exact (he.filter_mono nhdsWithin_le_nhds).mono (fun t ht => by simpa [hvalue] using ht)
  obtain ⟨t, htgen, htsep⟩ :=
    (hgen.and ((Filter.eventually_all_finset (sourceVertices rows bound)).mpr hapex)).exists
  exact ⟨varied t, htgen, htsep⟩

theorem polarizedBasis_zero_below (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (height : E →L[ℝ] ℝ)
    (I : Finset R) (hI : I ∈ sourceVertices rows bound) (x : E)
    (hbelow : height x < height (sourceApex (fun i => (rows i).toLinearMap) bound I)) :
    polarizedBasis I (fun i => 0 < height (sourceRay (fun r => (rows r).toLinearMap) I i))
      (fun i => rows i x ≤ bound i) = 0 := by
  classical
  let linearRows := fun i => (rows i).toLinearMap
  have hframe := ((mem_sourceVertices rows bound I).mp hI).1
  by_contra hn
  have hcoeff (i : R) (hi : i ∈ I) : 0 ≤ (bound i - rows i x) * height (sourceRay linearRows I i) := by
    have hrow : polarizedRow (0 < height (sourceRay linearRows I i)) (rows i x ≤ bound i) ≠ 0 :=
      fun h => hn (Finset.prod_eq_zero hi h)
    by_cases hpos : 0 < height (sourceRay linearRows I i)
    · have hins : rows i x ≤ bound i := by
        by_contra h
        exact hrow (by simp [polarizedRow, predicateBit, hpos, h])
      exact mul_nonneg (sub_nonneg.mpr hins) hpos.le
    · have hins : ¬ rows i x ≤ bound i := by
        intro h
        exact hrow (by simp [polarizedRow, predicateBit, hpos, h])
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (lt_of_not_ge hins).le) (le_of_not_gt hpos)
  have hs := congrArg height (sourceRay_decomposition linearRows bound I hframe x)
  simp only [map_sub, map_sum, map_smul, smul_eq_mul] at hs
  have hn' : 0 ≤ height x - height (sourceApex linearRows bound I) := by
    rw [hs]
    exact Finset.sum_nonneg hcoeff
  exact not_lt_of_ge (sub_nonneg.mp hn') hbelow

theorem source_polarized_indicator (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (hc : IsCompact (sourceRegion rows bound)) (simple : sourceSimple rows bound)
    (height : E →L[ℝ] ℝ) (hgeneric : sourceHeightGeneric rows height) (x : E) :
    polarizedSum (sourceVertices rows bound)
      (fun I i => 0 < height (sourceRay (fun r => (rows r).toLinearMap) I i))
      (fun i => rows i x ≤ bound i) = predicateBit (x ∈ sourceRegion rows bound) := by
  classical
  let linearRows := fun i => (rows i).toLinearMap
  let vertices := sourceVertices rows bound
  let positive (h : E →L[ℝ] ℝ) (I : Finset R) (i : R) := 0 < h (sourceRay linearRows I i)
  have hcard (h : E →L[ℝ] ℝ) (hh : sourceHeightGeneric rows h) (J : Finset R) :
      ((minimizingBases vertices (positive h) J).card : ℤ) =
        predicateBit (sourceFace rows bound J).Nonempty :=
    minimizingBases_card_face rows bound hc simple h
      (fun I hI => hh I ((mem_sourceVertices rows bound I).mp hI).1) J
  change polarizedSum vertices (positive height) _ = _
  by_cases hx : x ∈ sourceRegion rows bound
  · simp only [predicateBit, ite_eq_left hx]
    rw [polarizedSum_expand, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
    · have hne : (sourceFace rows bound ∅).Nonempty := ⟨x, hx, by simp⟩
      rw [hcard height hgeneric]
      simp [predicateBit, hne]
    · intro J hJ hJempty
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJempty
      have hz : predicateBit (rows i x ≤ bound i) - 1 = 0 := by simp [predicateBit, hx i]
      rw [Finset.prod_eq_zero hi hz, zero_mul]
  · obtain ⟨h, hh, hsep⟩ := sourceHeight_separates rows bound height hgeneric x hx
    have hsame : polarizedSum vertices (positive height) (fun i => rows i x ≤ bound i) =
        polarizedSum vertices (positive h) (fun i => rows i x ≤ bound i) := by
      apply polarizedSum_objective_independent
      intro J
      exact_mod_cast (hcard height hgeneric J).trans (hcard h hh J).symm
    rw [hsame]
    simp only [predicateBit, ite_eq_right hx, polarizedSum]
    exact Finset.sum_eq_zero (fun I hI => polarizedBasis_zero_below rows bound h I hI x (hsep I hI))

end Erdos269Proof

end

/- Inlined local module GridPerturbation. -/
section







/-! Finite Cartesian choices for the quantitative chamber perturbations. -/

namespace Erdos269Proof

theorem cartesian_bad_card_le {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
    (coordinate : J) (bad : (J → A) → Prop) [DecidablePred bad]
    (hone : ∀ x y, (∀ j, j ≠ coordinate → x j = y j) → bad x → bad y → x = y) :
    (Finset.univ.filter bad).card ≤ Fintype.card A ^ (Fintype.card J - 1) := by
  classical
  let restrict : {x : J → A // bad x} → ({j : J // j ≠ coordinate} → A) :=
    fun x j => x.val j.val
  have hinjective : Function.Injective restrict := by
    intro x y hxy
    apply Subtype.ext
    apply hone x.val y.val
    · intro j hj
      exact congrFun hxy ⟨j, hj⟩
    · exact x.property
    · exact y.property
  have hcard := Fintype.card_le_of_injective restrict hinjective
  have hremaining : Fintype.card {j : J // j ≠ coordinate} = Fintype.card J - 1 := by
    simpa only [Fintype.card_unique] using
      (Fintype.card_subtype_compl (fun j : J => j = coordinate))
  simpa only [Fintype.card_subtype, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, hremaining] using hcard

theorem simultaneous_cartesian_avoidance {T J A : Type*}
    [Fintype J] [Nonempty J] [Fintype A]
    (tests : Finset T) (coordinate : T → J) (bad : T → (J → A) → Prop)
    (hsize : tests.card < Fintype.card A)
    (hone : ∀ t ∈ tests, ∀ x y,
      (∀ j, j ≠ coordinate t → x j = y j) → bad t x → bad t y → x = y) :
    ∃ x : J → A, ∀ t ∈ tests, ¬ bad t x := by
  classical
  let candidates : Finset (J → A) := Finset.univ
  let excluded := tests.biUnion (fun t => candidates.filter (bad t))
  have hcard : excluded.card ≤ tests.card * Fintype.card A ^ (Fintype.card J - 1) := by
    apply Finset.card_biUnion_le_card_mul
    intro t ht
    exact cartesian_bad_card_le (coordinate t) (bad t) (hone t ht)
  have hA : 0 < Fintype.card A := lt_of_le_of_lt (Nat.zero_le _) hsize
  have hJ : 0 < Fintype.card J := Fintype.card_pos
  have htotal : candidates.card = Fintype.card A * Fintype.card A ^ (Fintype.card J - 1) := by
    simp only [candidates, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_succ']
    congr 1
    omega
  have hlt : excluded.card < candidates.card := by
    rw [htotal]
    exact hcard.trans_lt (Nat.mul_lt_mul_of_pos_right hsize (pow_pos hA _))
  have hnot : ¬ candidates ⊆ excluded := by
    intro hsubset
    exact (Nat.not_lt_of_ge (Finset.card_le_card hsubset)) hlt
  obtain ⟨x, hx, hgood⟩ := Finset.not_subset.mp hnot
  refine ⟨x, ?_⟩
  intro t ht hbad
  exact hgood (Finset.mem_biUnion.mpr
    ⟨t, ht, Finset.mem_filter.mpr ⟨hx, hbad⟩⟩)

theorem separated_grid_bad_unique {J A : Type*} (coordinate : J)
    (position : A → ℝ) (test : (J → A) → ℝ) {spacing : ℝ}
    (hspacing : 0 < spacing)
    (hseparated : ∀ a b, a ≠ b → spacing ≤ |position a - position b|)
    (hdifference : ∀ x y, (∀ j, j ≠ coordinate → x j = y j) →
      test x - test y = position (x coordinate) - position (y coordinate))
    (x y : J → A) (hsame : ∀ j, j ≠ coordinate → x j = y j)
    (hx : |test x| < spacing / 3) (hy : |test y| < spacing / 3) : x = y := by
  have hclose : |position (x coordinate) - position (y coordinate)| < spacing := by
    rw [← hdifference x y hsame]
    have htriangle := abs_sub (test x) (test y)
    linarith
  have hcoordinate : x coordinate = y coordinate := by
    by_contra hne
    exact (not_lt_of_ge (hseparated _ _ hne)) hclose
  funext j
  by_cases hj : j = coordinate
  · simpa only [hj] using hcoordinate
  · exact hsame j hj

theorem simultaneous_grid_separation {T J A : Type*}
    [Fintype J] [Nonempty J] [Fintype A]
    (tests : Finset T) (coordinate : T → J)
    (position : T → A → ℝ) (test : T → (J → A) → ℝ) {spacing : ℝ}
    (hspacing : 0 < spacing) (hsize : tests.card < Fintype.card A)
    (hseparated : ∀ t ∈ tests, ∀ a b, a ≠ b → spacing ≤ |position t a - position t b|)
    (hdifference : ∀ t ∈ tests, ∀ x y,
      (∀ j, j ≠ coordinate t → x j = y j) →
      test t x - test t y =
        position t (x (coordinate t)) - position t (y (coordinate t))) :
    ∃ x : J → A, ∀ t ∈ tests, spacing / 3 ≤ |test t x| := by
  obtain ⟨x, hx⟩ := simultaneous_cartesian_avoidance tests coordinate
    (fun t x => |test t x| < spacing / 3) hsize
    (fun t ht x y hsame hxt hyt => separated_grid_bad_unique (coordinate t)
      (position t) (test t) hspacing (hseparated t ht) (hdifference t ht)
      x y hsame hxt hyt)
  exact ⟨x, fun t ht => le_of_not_gt (hx t ht)⟩

end Erdos269Proof

end

/- Inlined local module ChamberPerturbation. -/
section



/-! Affine chamber guards and uniform margins over all prospective labels. -/

namespace Erdos269Proof

theorem unused_coordinate_affine_difference {J A : Type*} [DecidableEq J]
    (active : Finset J) (unused : J) (hunused : unused ∉ active)
    (position : J → A → ℝ) (weights : J → ℝ) (offsetTerm : ℝ)
    (x y : J → A) (hsame : ∀ j, j ≠ unused → x j = y j) :
    (offsetTerm + position unused (x unused) - ∑ j ∈ active, weights j * position j (x j)) -
        (offsetTerm + position unused (y unused) - ∑ j ∈ active, weights j * position j (y j)) =
      position unused (x unused) - position unused (y unused) := by
  have hsum : (∑ j ∈ active, weights j * position j (x j)) =
      ∑ j ∈ active, weights j * position j (y j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ unused := by
      intro h
      exact hunused (h ▸ hj)
    rw [hsame j hjne]
  rw [hsum]
  ring

theorem affine_chamber_grid {T J A : Type*}
    [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
    (tests : Finset T) (unused : T → J) (active : T → Finset J)
    (position : J → A → ℝ) (weights : T → J → ℝ) (offsetTerm : T → ℝ)
    {spacing : ℝ} (hspacing : 0 < spacing) (hsize : tests.card < Fintype.card A)
    (hunused : ∀ t ∈ tests, unused t ∉ active t)
    (hseparated : ∀ j a b, a ≠ b → spacing ≤ |position j a - position j b|) :
    ∃ x : J → A, ∀ t ∈ tests,
      spacing / 3 ≤ |offsetTerm t + position (unused t) (x (unused t)) -
        ∑ j ∈ active t, weights t j * position j (x j)| := by
  exact simultaneous_grid_separation tests unused
    (fun t => position (unused t))
    (fun t x => offsetTerm t + position (unused t) (x (unused t)) -
      ∑ j ∈ active t, weights t j * position j (x j))
    hspacing hsize (fun t _ => hseparated (unused t))
    (fun t ht x y hsame => unused_coordinate_affine_difference
      (active t) (unused t) (hunused t ht) position (weights t) (offsetTerm t) x y hsame)

theorem perturbation_preserves_nonzero_sign {raw shift gap : ℝ}
    (hgap : 0 < gap) (hraw : gap ≤ |raw|) (hshift : |shift| ≤ gap / 2) :
    (0 < raw + shift ↔ 0 < raw) ∧ (raw + shift < 0 ↔ raw < 0) := by
  have hs := abs_le.mp hshift
  rcases le_total 0 raw with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hraw
    constructor <;> constructor <;> intro h <;> linarith
  · rw [abs_of_nonpos hnonpos] at hraw
    constructor <;> constructor <;> intro h <;> linarith

theorem uniform_perturbed_margin {L : Type*} (raw : L → ℝ) {shift gap floor : ℝ}
    (hraw : ∀ label, raw label = 0 ∨ gap ≤ |raw label|)
    (hsmall : |shift| ≤ gap / 2) (hshift : floor ≤ |shift|) :
    ∀ label, min floor (gap / 2) ≤ |raw label + shift| := by
  intro label
  rcases hraw label with hzero | hnonzero
  · rw [hzero, zero_add]
    exact (min_le_left _ _).trans hshift
  · have htriangle := abs_sub_le (raw label + shift) 0 shift
    have heq : raw label + shift - shift = raw label := by ring
    rw [heq] at htriangle
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    exact (min_le_right _ _).trans (by linarith)

theorem approximation_preserves_margin {value approximation margin : ℝ}
    (hvalue : margin ≤ |value|) (herror : |value - approximation| ≤ margin / 2) :
    margin / 2 ≤ |approximation| := by
  have htriangle := abs_sub_le value approximation 0
  simp only [sub_zero] at htriangle
  linarith

theorem uniform_perturbation_then_approximation {L : Type*}
    (raw approximation : L → ℝ) {shift gap floor : ℝ}
    (hraw : ∀ label, raw label = 0 ∨ gap ≤ |raw label|)
    (hsmall : |shift| ≤ gap / 2) (hshift : floor ≤ |shift|)
    (herror : ∀ label, |raw label + shift - approximation label| ≤
      min floor (gap / 2) / 2) :
    ∀ label, min floor (gap / 2) / 2 ≤ |approximation label| := by
  intro label
  exact approximation_preserves_margin
    (uniform_perturbed_margin raw hraw hsmall hshift label) (herror label)

end Erdos269Proof

end

/- Inlined local module SourcePolarityPerturbation. -/
section



/-! Restoring the exact strict and weak gates after perturbing the bounds. -/

open scoped BigOperators

namespace Erdos269Proof

theorem sourcePerturbation_exact_gate (tag : GateBoundary) {b v e gap : ℝ}
    (hgap : 0 < gap) (hclose : |e| ≤ gap / 2) (hsep : b - v = 0 ∨ gap ≤ |b - v|)
    (hsign : match tag with | .strict => e < 0 | .weak => 0 < e) :
    upperCondition tag b v ↔ v ≤ b + e := by
  obtain h | h := hsep
  · have hb : b = v := sub_eq_zero.mp h
    subst b
    cases tag <;> simp [upperCondition] at hsign ⊢ <;> linarith
  · have hshift := perturbation_preserves_nonzero_sign hgap h hclose
    have hne : b - v ≠ 0 := by
      intro he
      simp [he] at h
      linarith
    obtain hn | hp := lt_or_gt_of_ne hne
    · have hs := hshift.2.mpr hn
      have hv : b < v := sub_neg.mp hn
      have hve : b + e < v := by linarith
      cases tag <;> simp [upperCondition, not_le_of_gt hv, not_lt_of_ge hv.le, not_le_of_gt hve]
    · have hs := hshift.1.mpr hp
      have hv : v < b := sub_pos.mp hp
      have hve : v ≤ b + e := by linarith
      cases tag <;> simp [upperCondition, hv, hv.le, hve]

variable {R E : Type*} [Fintype R] [DecidableEq R]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def sourceSlack (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (I : Finset R) (i : R) : ℝ :=
  bound i - rows i (sourceApex (fun j => (rows j).toLinearMap) bound I)

omit [Fintype R] [DecidableEq R] in
theorem sourceApex_add_bounds (rows : R → E →L[ℝ] ℝ) (a b : R → ℝ) (I : Finset R)
    (hI : Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I)) :
    sourceApex (fun j => (rows j).toLinearMap) (a + b) I =
      sourceApex (fun j => (rows j).toLinearMap) a I +
      sourceApex (fun j => (rows j).toLinearMap) b I := by
  let linearRows := fun j => (rows j).toLinearMap
  apply hI.injective
  funext j
  change linearRows j _ = linearRows j _
  rw [map_add, sourceApex_tight linearRows _ I hI j.property,
    sourceApex_tight linearRows _ I hI j.property, sourceApex_tight linearRows _ I hI j.property]
  rfl

theorem sourceSlack_add_bounds (rows : R → E →L[ℝ] ℝ) (a b : R → ℝ) (I : Finset R)
    (hI : Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I)) (i : R) :
    sourceSlack rows (a + b) I i = sourceSlack rows a I i + sourceSlack rows b I i := by
  simp only [sourceSlack, Pi.add_apply, sourceApex_add_bounds rows a b I hI, map_add]
  ring

theorem sourceSimple_of_unused_slack (rows : R → E →L[ℝ] ℝ) (bound : R → ℝ)
    (hreg : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ i ∉ I, sourceSlack rows bound I i ≠ 0) : sourceSimple rows bound := by
  classical
  intro I hI
  have hb := ((mem_sourceVertices rows bound I).mp hI).1
  ext i
  rw [mem_sourceTight]
  constructor
  · intro h
    by_contra hi
    exact hreg I hb i hi (sub_eq_zero.mpr h.symm)
  · intro hi
    exact sourceApex_tight _ _ I hb hi

theorem sourcePerturbation_unused_slack {raw shift gap : ℝ} (hgap : 0 < gap)
    (hsep : raw = 0 ∨ gap ≤ |raw|) (hclose : |shift| ≤ gap / 2) (hshift : shift ≠ 0) :
    raw + shift ≠ 0 ∧ (0 < raw + shift ↔ if raw = 0 then 0 < shift else 0 < raw) := by
  classical
  obtain h | h := hsep
  · simp [h, hshift]
  · have hra : raw ≠ 0 := by
      intro hzero
      simp [hzero] at h
      linarith
    have hs := perturbation_preserves_nonzero_sign hgap h hclose
    refine ⟨?_, by simpa only [ite_eq_right hra] using hs.1⟩
    intro he
    obtain hn | hp := lt_or_gt_of_ne hra
    · have := hs.2.mpr hn
      linarith
    · have := hs.1.mpr hp
      linarith

theorem sourceSlack_row_expansion (rows : R → E →L[ℝ] ℝ) (e : R → ℝ)
    (I : Finset R) (hI : Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I))
    (j : R) : sourceSlack rows e I j =
      e j - ∑ i ∈ I, (-(rows j) (sourceRay (fun k => (rows k).toLinearMap) I i)) * e i := by
  have h := congrArg (rows j) (sourceRay_decomposition (fun k => (rows k).toLinearMap) e I hI (0 : E))
  simp only [map_zero, zero_sub, sub_zero, map_neg, map_sum, map_smul, smul_eq_mul] at h
  unfold sourceSlack
  rw [← neg_neg (rows j (sourceApex (fun k => (rows k).toLinearMap) e I)), h, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem sourcePerturbation_rational_grid [Nonempty R] (rows : R → E →L[ℝ] ℝ)
    (tag : R → GateBoundary) {gap : ℝ} (hgap : 0 < gap) :
    ∃ e : R → ℚ, (∀ j, |(e j : ℝ)| ≤ gap / 2) ∧
      (∀ j, match tag j with | .strict => (e j : ℝ) < 0 | .weak => 0 < (e j : ℝ)) ∧
      ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
        ∀ j ∉ I, 0 < |sourceSlack rows (fun i => (e i : ℝ)) I j| ∧
          |sourceSlack rows (fun i => (e i : ℝ)) I j| ≤ gap / 2 := by
  classical
  let linearRows := fun j => (rows j).toLinearMap
  let tests : Finset (Finset R × R) := Finset.univ.filter (fun p =>
    Function.Bijective (sourceRowMap linearRows p.1) ∧ p.2 ∉ p.1)
  let weight (p : Finset R × R) (i : R) := -(rows p.2) (sourceRay linearRows p.1 i)
  let W := ∑ p ∈ tests, ∑ i ∈ p.1, |weight p i|
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  let C : ℝ := W + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let N := tests.card + 1
  have hN : 0 < (N : ℝ) := by positivity
  let δ := gap / (2 * C)
  have hδ : 0 < δ := by positivity
  have hδC : δ * C = gap / 2 := by dsimp [δ]; field_simp [hC.ne']
  have hδsmall : δ ≤ gap / 2 := by dsimp [C] at hδC; nlinarith
  obtain ⟨q, hq, hqmax⟩ := exists_rat_btwn (show 0 < δ / (N : ℝ) by positivity)
  let position (i : R) (a : Fin N) : ℚ := match tag i with
    | .strict => -(q * ((a.val : ℚ) + 1))
    | .weak => q * ((a.val : ℚ) + 1)
  have habs (i : R) (a : Fin N) : |(position i a : ℝ)| = (q : ℝ) * ((a.val : ℝ) + 1) := by
    have hnonneg : 0 ≤ (q : ℝ) * ((a.val : ℝ) + 1) := by positivity
    unfold position
    cases tag i <;> simp [abs_of_nonneg hnonneg]
  have hlocal (i : R) (a : Fin N) : |(position i a : ℝ)| ≤ δ := by
    rw [habs]
    have ha : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    exact (mul_le_mul_of_nonneg_left ha hq.le).trans
      (by simpa only [div_mul_cancel₀ _ hN.ne'] using (mul_lt_mul_of_pos_right hqmax hN).le)
  have hsep (i : R) (a b : Fin N) (hne : a ≠ b) : (q : ℝ) ≤ |(position i a : ℝ) - (position i b : ℝ)| := by
    have hb : 1 ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
      have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
      obtain h | h := lt_or_gt_of_ne hv
      · have hr : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hr : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have he : |(position i a : ℝ) - (position i b : ℝ)| = (q : ℝ) * |(a.val : ℝ) - (b.val : ℝ)| := by
      unfold position
      cases tag i <;> push_cast <;>
        first
        | rw [show -(q : ℝ) * (↑a.val + 1) - (-(q : ℝ) * (↑b.val + 1)) =
                -((q : ℝ) * (↑a.val - ↑b.val)) by ring, abs_neg, abs_mul, abs_of_pos hq]
        | rw [show -((q : ℝ) * (↑a.val + 1)) - -((q : ℝ) * (↑b.val + 1)) =
                -((q : ℝ) * (↑a.val - ↑b.val)) by ring, abs_neg, abs_mul, abs_of_pos hq]
        | rw [show (q : ℝ) * (↑a.val + 1) - (q : ℝ) * (↑b.val + 1) =
                (q : ℝ) * (↑a.val - ↑b.val) by ring, abs_mul, abs_of_pos hq]
    rw [he]
    simpa using (mul_le_mul_of_nonneg_left hb hq.le)
  obtain ⟨x, hx⟩ := affine_chamber_grid tests Prod.snd Prod.fst
    (fun i a => (position i a : ℝ)) weight (fun _ => 0) hq
    (by simp [N]) (fun p hp => (Finset.mem_filter.mp hp).2.2) hsep
  let e := fun i => position i (x i)
  refine ⟨e, fun j => (hlocal j (x j)).trans hδsmall, ?_, ?_⟩
  · intro j
    have hp : 0 < (q : ℝ) * (((x j).val : ℝ) + 1) := by positivity
    unfold e position
    cases tag j <;> push_cast <;> linarith
  · intro I hI j hj
    have ht : (I, j) ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hj⟩
    have hs := hx (I, j) ht
    simp only [zero_add] at hs
    rw [sourceSlack_row_expansion rows _ I hI j]
    refine ⟨(show 0 < (q : ℝ) / 3 by positivity).trans_le hs, ?_⟩
    have hsum : |∑ i ∈ I, weight (I, j) i * (e i : ℝ)| ≤ δ * ∑ i ∈ I, |weight (I, j) i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        rw [abs_mul, mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hlocal i (x i)) (abs_nonneg _))
    have htot : (∑ i ∈ I, |weight (I, j) i|) ≤ W :=
      Finset.single_le_sum (fun (p : Finset R × R) _ =>
        show 0 ≤ ∑ i ∈ p.1, |weight p i| from Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ht
    change |(e j : ℝ) - ∑ i ∈ I, weight (I, j) i * (e i : ℝ)| ≤ _
    calc
      _ ≤ |(e j : ℝ)| + |∑ i ∈ I, weight (I, j) i * (e i : ℝ)| := abs_sub _ _
      _ ≤ δ + δ * (∑ i ∈ I, |weight (I, j) i|) := add_le_add (hlocal j (x j)) hsum
      _ ≤ δ + δ * W := add_le_add le_rfl (mul_le_mul_of_nonneg_left htot hδ.le)
      _ = gap / 2 := by dsimp [C] at hδC; linarith

end Erdos269Proof

end

/- Inlined local module SourcePolarityClips. -/
section



/-! An exact shared clip for every active basis at a packet corner. -/

open scoped BigOperators

namespace Erdos269Proof

theorem polarizedRow_of_upperGate (positive : Prop) [Decidable positive]
    (tag : GateBoundary) (b value : ℝ) :
    polarizedRow positive (upperCondition tag b value) =
      if positive then upperGate tag b value else upperGate tag b value - 1 := by
  classical
  by_cases h : positive <;> simp [polarizedRow, upperGate, h]

theorem finite_polarized_source_align {A G R : Type*} [AddCommGroup G] [Fintype R]
    (B : Finset G) (shifts : A → G) (packets : Finset (Finset A)) (S : Finset A)
    (hS : S ∈ packets) (mask : Prop) (vertices : Finset (Finset R))
    (positive : Finset R → R → Prop) (inside : G → R → Prop)
    (hpolar : ∀ z ∈ finiteAlignedClip B shifts S packets,
      polarizedSum vertices positive (inside z) = predicateBit (∀ i, inside z i))
    (hcap : ∀ z ∈ finiteAlignedClip B shifts S packets, (∀ i, inside z i) → z ∈ B) :
    predicateBit mask * (∑ z ∈ B, predicateBit (∀ i, inside z i)) =
      ∑ I ∈ vertices, predicateBit mask * (∑ z ∈ commonSourceClip B shifts packets,
        polarizedBasis I (positive I) (inside (z + ∑ a ∈ S, shifts a))) := by
  classical
  have hsubset := original_subset_finiteAlignedClip B shifts hS
  have hzero (z : G) (hz : z ∈ finiteAlignedClip B shifts S packets) (hnot : z ∉ B) :
      predicateBit (∀ i, inside z i) = 0 := by
    have h : ¬ ∀ i, inside z i := fun hin => hnot (hcap z hz hin)
    simp only [predicateBit, ite_eq_right h]
  rw [Finset.sum_subset hsubset hzero]
  rw [finite_aligned_sum]
  have hmem (z : G) (hz : z ∈ commonSourceClip B shifts packets) :
      z + ∑ a ∈ S, shifts a ∈ finiteAlignedClip B shifts S packets := by
    change z + ∑ a ∈ S, shifts a ∈ (commonSourceClip B shifts packets).image _
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have hreplace : (∑ z ∈ commonSourceClip B shifts packets,
        predicateBit (∀ i, inside (z + ∑ a ∈ S, shifts a) i)) =
      ∑ z ∈ commonSourceClip B shifts packets,
        polarizedSum vertices positive (inside (z + ∑ a ∈ S, shifts a)) :=
    Finset.sum_congr rfl (fun z hz => (hpolar _ (hmem z hz)).symm)
  rw [hreplace]
  unfold polarizedSum
  rw [Finset.sum_comm, Finset.mul_sum]

theorem alignedSourceRawBound {A G : Type*} [AddCommGroup G] [Module ℤ G]
    (normal : G →ₗ[ℤ] ℝ) (base own m : ℝ) (S : Finset A)
    (ownOffset : A → ℝ) (reindex : A → G) (z : G) (scale : ℤ) (hscale : (scale : ℝ) = m)
    (tag : GateBoundary) :
    upperCondition tag (base + m * ∑ a ∈ S, own * ownOffset a)
      (normal (z + ∑ a ∈ S, scale • reindex a)) ↔
    upperCondition tag (base + m * ∑ a ∈ S, (own * ownOffset a - normal (reindex a))) (normal z) := by
  have hv : normal (z + ∑ a ∈ S, scale • reindex a) =
      normal z + m * ∑ a ∈ S, normal (reindex a) := by
    simp [map_sum, map_smul, zsmul_eq_mul, hscale, Finset.mul_sum]
  rw [hv]
  simp only [Finset.sum_sub_distrib, mul_sub]
  cases tag <;> simp only [upperCondition] <;> constructor <;> intro h <;> linarith

end Erdos269Proof

end

/- Inlined local module SourcePolarityPacket. -/
section





/-! A shared active-basis program on every reindexed corner of a clipped source packet. -/

open scoped BigOperators
open Set

namespace Erdos269Proof

theorem sourceRegion_isCompact_of_coordinate_rows {R N : Type*} [Fintype N]
    (rows : R → (N → ℝ) →L[ℝ] ℝ) (bound : R → ℝ) (upper lower : N → R)
    (hupper : ∀ j x, rows (upper j) x = x j) (hlower : ∀ j x, rows (lower j) x = -x j) :
    IsCompact (sourceRegion rows bound) := by
  refine (isCompact_Icc (a := fun j => -bound (lower j)) (b := fun j => bound (upper j))).of_isClosed_subset
    (sourceRegion_isClosed rows bound) ?_
  intro x hx
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hl := hx (lower j)
    rw [hlower] at hl
    linarith
  · simpa only [hupper] using hx (upper j)

section Packet

variable {A G R E : Type*} [AddCommGroup G]
variable [Fintype R] [DecidableEq R] [Nonempty R]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem perturbed_source_vertices_stable (rows : R → E →L[ℝ] ℝ) (a b e : R → ℝ)
    {gap : ℝ} (hgap : 0 < gap)
    (hmargina : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, sourceSlack rows a I j = 0 ∨ gap ≤ |sourceSlack rows a I j|)
    (hmarginb : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, sourceSlack rows b I j = 0 ∨ gap ≤ |sourceSlack rows b I j|)
    (he : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, 0 < |sourceSlack rows e I j| ∧ |sourceSlack rows e I j| ≤ gap / 2)
    (hstable : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, (sourceSlack rows a I j = 0 ↔ sourceSlack rows b I j = 0) ∧
        (0 < sourceSlack rows a I j ↔ 0 < sourceSlack rows b I j)) :
    sourceVertices rows (a + e) = sourceVertices rows (b + e) := by
  classical
  ext I
  simp only [mem_sourceVertices]
  refine and_congr_right fun hi => ?_
  change (∀ j, rows j (sourceApex (fun j => (rows j).toLinearMap) (a + e) I) ≤ (a + e) j) ↔
    (∀ j, rows j (sourceApex (fun j => (rows j).toLinearMap) (b + e) I) ≤ (b + e) j)
  apply forall_congr'
  intro j
  by_cases hj : j ∈ I
  · have ha := sourceApex_tight (fun i => (rows i).toLinearMap) (a + e) I hi hj
    have hb := sourceApex_tight (fun i => (rows i).toLinearMap) (b + e) I hi hj
    change rows j _ = _ at ha hb
    simp only [ha, hb, le_refl]
  · suffices h : (0 ≤ sourceSlack rows (a + e) I j ↔ 0 ≤ sourceSlack rows (b + e) I j) by
      simpa only [sourceSlack, sub_nonneg] using h
    rw [sourceSlack_add_bounds rows a e I hi j, sourceSlack_add_bounds rows b e I hi j]
    obtain ⟨hpos, hclose⟩ := he I hi j hj
    have hne : sourceSlack rows e I j ≠ 0 := abs_pos.mp hpos
    obtain ⟨hnea, hpa⟩ := sourcePerturbation_unused_slack hgap (hmargina I hi j hj) hclose hne
    obtain ⟨hneb, hpb⟩ := sourcePerturbation_unused_slack hgap (hmarginb I hi j hj) hclose hne
    have ha : 0 ≤ sourceSlack rows a I j + sourceSlack rows e I j ↔
        0 < sourceSlack rows a I j + sourceSlack rows e I j :=
      ⟨fun h => lt_of_le_of_ne h hnea.symm, le_of_lt⟩
    have hb : 0 ≤ sourceSlack rows b I j + sourceSlack rows e I j ↔
        0 < sourceSlack rows b I j + sourceSlack rows e I j :=
      ⟨fun h => lt_of_le_of_ne h hneb.symm, le_of_lt⟩
    rw [ha, hb, hpa, hpb]
    obtain ⟨hz, hp⟩ := hstable I hi j hj
    by_cases h : sourceSlack rows a I j = 0
    · simp [h, hz.mp h]
    · have hn : sourceSlack rows b I j ≠ 0 := fun h' => h (hz.mpr h')
      simpa only [ite_eq_right h, ite_eq_right hn] using hp

theorem clipped_perturbed_source_packet (rows : R → E →L[ℝ] ℝ) (tag : R → GateBoundary)
    (origin : G → E) (raw : Finset A → R → ℝ) (reference : Finset A)
    (B : Finset G) (shifts : A → G) (packets : Finset (Finset A))
    (href : reference ∈ packets) (mask : Finset A → Prop)
    {gap : ℝ} (hgap : 0 < gap)
    (hgate : ∀ S ∈ packets, ∀ z ∈ finiteAlignedClip B shifts S packets, ∀ j,
      raw S j - rows j (origin z) = 0 ∨ gap ≤ |raw S j - rows j (origin z)|)
    (hvertex : ∀ S ∈ packets, ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, sourceSlack rows (raw S) I j = 0 ∨ gap ≤ |sourceSlack rows (raw S) I j|)
    (hstable : ∀ S ∈ packets, ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, (sourceSlack rows (raw S) I j = 0 ↔ sourceSlack rows (raw reference) I j = 0) ∧
        (0 < sourceSlack rows (raw S) I j ↔ 0 < sourceSlack rows (raw reference) I j))
    (hcompact : ∀ S ∈ packets, ∀ e : R → ℚ, (∀ j, |(e j : ℝ)| ≤ gap / 2) →
      IsCompact (sourceRegion rows (raw S + fun j => (e j : ℝ))))
    (hcap : ∀ S ∈ packets, ∀ z ∈ finiteAlignedClip B shifts S packets,
      (∀ j, upperCondition (tag j) (raw S j) (rows j (origin z))) → z ∈ B) :
    ∃ (vertices : Finset (Finset R)) (positive : Finset R → R → Prop),
      ∀ S ∈ packets,
        predicateBit (mask S) * (∑ z ∈ B, predicateBit (∀ j, upperCondition (tag j) (raw S j)
          (rows j (origin z)))) =
        ∑ I ∈ vertices, predicateBit (mask S) * (∑ z ∈ commonSourceClip B shifts packets,
          polarizedBasis I (positive I) (fun j => upperCondition (tag j) (raw S j)
            (rows j (origin (z + ∑ a ∈ S, shifts a))))) := by
  classical
  obtain ⟨e, he, hetag, heslack⟩ := sourcePerturbation_rational_grid rows tag hgap
  obtain ⟨height, hheight⟩ := sourceHeight_exists rows
  let eReal := fun j => (e j : ℝ)
  let positive (I : Finset R) (i : R) := 0 < height (sourceRay (fun j => (rows j).toLinearMap) I i)
  let vertices := sourceVertices rows (raw reference + eReal)
  refine ⟨vertices, positive, ?_⟩
  intro S hS
  have hsame : sourceVertices rows (raw S + eReal) = vertices :=
    perturbed_source_vertices_stable rows (raw S) (raw reference) eReal hgap (hvertex S hS)
      (hvertex reference href) heslack (hstable S hS)
  have hs : sourceSimple rows (raw S + eReal) := by
    apply sourceSimple_of_unused_slack
    intro I hI j hj
    rw [sourceSlack_add_bounds rows _ _ I hI j]
    obtain ⟨hpos, hclose⟩ := heslack I hI j hj
    exact (sourcePerturbation_unused_slack hgap (hvertex S hS I hI j hj) hclose (abs_pos.mp hpos)).1
  apply finite_polarized_source_align B shifts packets S hS (mask S) vertices positive _ _ (hcap S hS)
  intro z hz
  have hrows (j : R) : upperCondition (tag j) (raw S j) (rows j (origin z)) ↔
      rows j (origin z) ≤ (raw S + eReal) j :=
    sourcePerturbation_exact_gate (tag j) hgap (he j) (hgate S hS z hz j) (hetag j)
  have hpoly := source_polarized_indicator rows (raw S + eReal) (hcompact S hS e he) hs height hheight (origin z)
  rw [hsame] at hpoly
  calc
    _ = polarizedSum vertices positive (fun j => rows j (origin z) ≤ (raw S + eReal) j) :=
      congrArg (polarizedSum vertices positive) (funext fun j => propext (hrows j))
    _ = predicateBit (origin z ∈ sourceRegion rows (raw S + eReal)) := hpoly
    _ = _ := congrArg predicateBit (propext (forall_congr' fun j => (hrows j).symm))

end Packet

end Erdos269Proof

end

/- Inlined local module SourcePolarityMargins. -/
section


/-! The auxiliary perturbation can use a finite minimum of real slacks. -/

open scoped BigOperators

namespace Erdos269Proof

theorem finite_source_positive_gap (tests : Finset ℝ) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ v ∈ tests, v = 0 ∨ gap ≤ |v| := by
  classical
  let positive := (tests.image abs).filter (fun v => 0 < v)
  let values := insert (1 : ℝ) positive
  obtain ⟨gap, hgap, hmin⟩ := values.exists_min_image id ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨gap, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hgap with heq | hm
    · simp [heq]
    · exact (Finset.mem_filter.mp hm).2
  · intro v hv
    by_cases hn : v = 0
    · exact Or.inl hn
    · apply Or.inr
      exact hmin |v| (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, abs_pos.mpr hn⟩))

theorem clipped_source_has_uniform_finite_gap {L A G R E : Type*} [AddCommGroup G]
    [Fintype R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (origin : G → E)
    (labels : Finset L) (raw : L → Finset A → R → ℝ)
    (B : L → Finset G) (shifts : L → A → G) (packets : Finset (Finset A)) :
    ∃ gap : ℝ, 0 < gap ∧
      (∀ l ∈ labels, ∀ S ∈ packets, ∀ z ∈ finiteAlignedClip (B l) (shifts l) S packets, ∀ j,
        raw l S j - rows j (origin z) = 0 ∨ gap ≤ |raw l S j - rows j (origin z)|) ∧
      ∀ l ∈ labels, ∀ S ∈ packets, ∀ I j,
        sourceSlack rows (raw l S) I j = 0 ∨ gap ≤ |sourceSlack rows (raw l S) I j| := by
  classical
  let gateTests := labels.biUnion fun l => packets.biUnion fun S =>
    (finiteAlignedClip (B l) (shifts l) S packets).biUnion fun z =>
      (Finset.univ : Finset R).image fun j => raw l S j - rows j (origin z)
  let slackTests := labels.biUnion fun l => packets.biUnion fun S =>
    (Finset.univ : Finset (Finset R × R)).image fun p => sourceSlack rows (raw l S) p.1 p.2
  obtain ⟨gap, hgap, hsep⟩ := finite_source_positive_gap (gateTests ∪ slackTests)
  refine ⟨gap, hgap, ?_, ?_⟩
  · intro l hl S hS z hz j
    exact hsep _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl,
      Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩⟩))
  · intro l hl S hS I j
    exact hsep _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl,
      Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_image.mpr ⟨(I, j), Finset.mem_univ _, rfl⟩⟩⟩))

theorem clipped_source_uniform_finite_packet {L A G R E : Type*} [AddCommGroup G]
    [Fintype R] [DecidableEq R] [Nonempty R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (tag : R → GateBoundary) (origin : G → E)
    (labels : Finset L) (raw : L → Finset A → R → ℝ) (reference : Finset A)
    (B : L → Finset G) (shifts : L → A → G) (packets : Finset (Finset A))
    (href : reference ∈ packets) (mask : L → Finset A → Prop)
    (hstable : ∀ l ∈ labels, ∀ S ∈ packets, ∀ I,
      Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, (sourceSlack rows (raw l S) I j = 0 ↔ sourceSlack rows (raw l reference) I j = 0) ∧
        (0 < sourceSlack rows (raw l S) I j ↔ 0 < sourceSlack rows (raw l reference) I j))
    (hcompact : ∀ bound : R → ℝ, IsCompact (sourceRegion rows bound))
    (hcap : ∀ l ∈ labels, ∀ S ∈ packets, ∀ z ∈ finiteAlignedClip (B l) (shifts l) S packets,
      (∀ j, upperCondition (tag j) (raw l S j) (rows j (origin z))) → z ∈ B l) :
    ∃ (e : R → ℚ) (height : E →L[ℝ] ℝ), sourceHeightGeneric rows height ∧
      ∀ l ∈ labels, ∀ S ∈ packets,
        predicateBit (mask l S) * (∑ z ∈ B l, predicateBit (∀ j, upperCondition (tag j) (raw l S j)
          (rows j (origin z)))) =
        ∑ I ∈ sourceVertices rows (raw l reference + fun j => (e j : ℝ)),
          predicateBit (mask l S) * (∑ z ∈ commonSourceClip (B l) (shifts l) packets,
            polarizedBasis I (fun j => 0 < height (sourceRay (fun r => (rows r).toLinearMap) I j))
              (fun j => upperCondition (tag j) (raw l S j)
                (rows j (origin (z + ∑ a ∈ S, shifts l a))))) := by
  classical
  obtain ⟨gap, hgap, hgate, hvertex⟩ :=
    clipped_source_has_uniform_finite_gap rows origin labels raw B shifts packets
  obtain ⟨e, he, hetag, heslack⟩ := sourcePerturbation_rational_grid rows tag hgap
  obtain ⟨height, hheight⟩ := sourceHeight_exists rows
  let eReal := fun j => (e j : ℝ)
  let positive (I : Finset R) (i : R) := 0 < height (sourceRay (fun j => (rows j).toLinearMap) I i)
  refine ⟨e, height, hheight, ?_⟩
  intro l hl S hS
  let vertices := sourceVertices rows (raw l reference + eReal)
  have hsame : sourceVertices rows (raw l S + eReal) = vertices :=
    perturbed_source_vertices_stable rows (raw l S) (raw l reference) eReal hgap
      (fun I _ j _ => hvertex l hl S hS I j) (fun I _ j _ => hvertex l hl reference href I j)
      heslack (hstable l hl S hS)
  have hs : sourceSimple rows (raw l S + eReal) := by
    apply sourceSimple_of_unused_slack
    intro I hI j hj
    rw [sourceSlack_add_bounds rows _ _ I hI j]
    obtain ⟨hpos, hclose⟩ := heslack I hI j hj
    exact (sourcePerturbation_unused_slack hgap (hvertex l hl S hS I j) hclose (abs_pos.mp hpos)).1
  apply finite_polarized_source_align (B l) (shifts l) packets S hS (mask l S) vertices positive _ _
    (hcap l hl S hS)
  intro z hz
  have hrows (j : R) : upperCondition (tag j) (raw l S j) (rows j (origin z)) ↔
      rows j (origin z) ≤ (raw l S + eReal) j :=
    sourcePerturbation_exact_gate (tag j) hgap (he j) (hgate l hl S hS z hz j) (hetag j)
  have hpoly := source_polarized_indicator rows (raw l S + eReal) (hcompact _) hs height hheight (origin z)
  rw [hsame] at hpoly
  calc
    _ = polarizedSum vertices positive (fun j => rows j (origin z) ≤ (raw l S + eReal) j) :=
      congrArg (polarizedSum vertices positive) (funext fun j => propext (hrows j))
    _ = predicateBit (origin z ∈ sourceRegion rows (raw l S + eReal)) := hpoly
    _ = _ := congrArg predicateBit (propext (forall_congr' fun j => (hrows j).symm))

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberRows. -/
section



/-! The chamber forms used by the exact active-basis tests. -/

open scoped BigOperators

namespace Erdos269Proof

structure SourceChamberForm (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  time : ℝ
  phase : P →L[ℝ] ℝ
  own : ℝ
  scale : ℝ

namespace SourceChamberForm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def horizontal (g : SourceChamberForm P) (t : ℝ) (y : P) : ℝ := g.time * t + g.phase y

def value (g : SourceChamberForm P) (t : ℝ) (y : P) (h s : ℝ) : ℝ :=
  g.horizontal t y + g.own * h + g.scale * s

def timeAmplitude (g : SourceChamberForm P) (T : ℝ) : ℝ := |g.time| * T

noncomputable def phaseAmplitude (g : SourceChamberForm P) (W : ℝ) : ℝ := ‖g.phase‖ * W

def clear (g : SourceChamberForm P) (T W V : ℝ) (A : ℕ) (t : ℝ) (y : P) (m : ℝ) : Prop :=
  g.own ≠ 0 →
    (g.timeAmplitude T ≤ |g.own| / 32 ∧ g.phaseAmplitude W ≤ |g.own| / 32) ∨
    2 * |g.own| * V < |g.horizontal t y + g.scale * ((A : ℝ) * m)|

theorem horizontal_bound (g : SourceChamberForm P) {t T W : ℝ} {y : P}
    (ht : |t| ≤ T) (hy : ‖y‖ ≤ W) :
    |g.horizontal t y| ≤ g.timeAmplitude T + g.phaseAmplitude W := by
  unfold horizontal timeAmplitude phaseAmplitude
  calc
    _ ≤ |g.time * t| + |g.phase y| := abs_add_le _ _
    _ ≤ |g.time| * T + ‖g.phase‖ * W := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      · exact (by simpa only [Real.norm_eq_abs] using g.phase.le_opNorm y :
          |g.phase y| ≤ ‖g.phase‖ * ‖y‖).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

theorem stable (g : SourceChamberForm P) {T W V m M t h : ℝ} {y : P} {A : ℕ}
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hA : 1 ≤ A) (hm : 1 ≤ m) (hmM : m ≤ M)
    (hlower : -V ≤ h) (hupper : h ≤ -1) (ht : |t| ≤ T) (hy : ‖y‖ ≤ W)
    (hamplifier : g.own ≠ 0 → (A : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (A : ℝ) * |g.scale|) (hclear : g.clear T W V A t y m) :
    sourceChamberAgrees (g.value t y h ((A : ℝ) * m)) (g.value t y (-1) ((A : ℝ) * m)) :=
  sourceChamber_agrees_at_label hV hM (by exact_mod_cast hA) hm hmM hlower hupper
    (g.horizontal_bound ht hy) hamplifier hclear

end SourceChamberForm

section Chart

variable {R P E : Type*} [Fintype R] [DecidableEq R]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def sourceUnusedWeight (rows : R → E →L[ℝ] ℝ) (I : Finset R) (j i : R) : ℝ :=
  -(rows j) (sourceRay (fun k => (rows k).toLinearMap) I i)

noncomputable def sourceVertexGuard (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (I : Finset R) (j : R) : SourceChamberForm P where
  time := (f j).time - ∑ i ∈ I, sourceUnusedWeight rows I j i * (f i).time
  phase := (f j).phase - ∑ i ∈ I, sourceUnusedWeight rows I j i • (f i).phase
  own := (f j).own - ∑ i ∈ I, sourceUnusedWeight rows I j i * (f i).own
  scale := (f j).scale - ∑ i ∈ I, sourceUnusedWeight rows I j i * (f i).scale

theorem sourceVertexGuard_value (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (I : Finset R) (j : R) (hI : Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I))
    (t : ℝ) (y : P) (h s : ℝ) :
    sourceSlack rows (fun i => (f i).value t y h s) I j =
      (sourceVertexGuard rows f I j).value t y h s := by
  rw [sourceSlack_row_expansion rows _ I hI j]
  simp only [SourceChamberForm.value, SourceChamberForm.horizontal, sourceVertexGuard,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, sourceUnusedWeight]
  simp only [← mul_assoc]
  ring

noncomputable def sourceVertexGuards (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P) :
    Finset (SourceChamberForm P) := by
  classical
  exact ((Finset.univ : Finset (Finset R × R)).filter (fun p =>
    Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) p.1) ∧ p.2 ∉ p.1)).image
    (fun p => sourceVertexGuard rows f p.1 p.2)

theorem sourceVertexGuard_mem (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (I : Finset R) (j : R) (hI : Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I))
    (hj : j ∉ I) : sourceVertexGuard rows f I j ∈ sourceVertexGuards rows f := by
  classical
  unfold sourceVertexGuards
  exact Finset.mem_image.mpr ⟨(I, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hj⟩, rfl⟩

theorem sourceVertexGuards_card (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P) :
    (sourceVertexGuards rows f).card ≤ 2 ^ Fintype.card R * Fintype.card R := by
  classical
  unfold sourceVertexGuards
  apply Finset.card_image_le.trans
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
  simp [Fintype.card_finset]

theorem sourceVertexGuards_stable (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    {guards : Finset (SourceChamberForm P)} (hincl : sourceVertexGuards rows f ⊆ guards)
    {T W V m M t h : ℝ} {y : P} {A : ℕ}
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hA : 1 ≤ A) (hm : 1 ≤ m) (hmM : m ≤ M)
    (hlower : -V ≤ h) (hupper : h ≤ -1) (ht : |t| ≤ T) (hy : ‖y‖ ≤ W)
    (hamp : ∀ g ∈ guards, g.own ≠ 0 → (A : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (A : ℝ) * |g.scale|)
    (hclear : ∀ g ∈ guards, g.clear T W V A t y m) :
    ∀ I, Function.Bijective (sourceRowMap (fun i => (rows i).toLinearMap) I) → ∀ j ∉ I,
      sourceChamberAgrees
        (sourceSlack rows (fun i => (f i).value t y h ((A : ℝ) * m)) I j)
        (sourceSlack rows (fun i => (f i).value t y (-1) ((A : ℝ) * m)) I j) := by
  intro I hI j hj
  rw [sourceVertexGuard_value rows f I j hI, sourceVertexGuard_value rows f I j hI]
  have hg := hincl (sourceVertexGuard_mem rows f I j hI hj)
  exact (sourceVertexGuard rows f I j).stable hV hM hA hm hmM hlower hupper ht hy (hamp _ hg) (hclear _ hg)

end Chart

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberPacket. -/
section


/-! Chamber selection and the polarity table on each surviving actual label. -/

open scoped BigOperators

namespace Erdos269Proof

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem sourceChamber_forms_choices (guards : Finset (SourceChamberForm P))
    {time phase V M K : ℝ} (htime : 0 < time) (hphase : 0 < phase)
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (base : ℕ) (hbase : 128 * M * V ≤ (base : ℝ)) :
    let q := 2048 * V * K
    ∃ (T W : ℝ) (A : ℕ),
      (time / q ^ guards.card ≤ T ∧ T ≤ time) ∧
      (phase / q ^ guards.card ≤ W ∧ W ≤ phase) ∧
      (1 ≤ A ∧ A ≤ base ^ guards.card) ∧
      ∀ g ∈ guards, g.own ≠ 0 →
        (g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude T) ∧
        (g.phaseAmplitude W ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude W) ∧
        ((A : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨ 4 * |g.own| * V ≤ (A : ℝ) * |g.scale|) := by
  simpa only [SourceChamberForm.timeAmplitude, SourceChamberForm.phaseAmplitude,
    abs_of_nonneg (norm_nonneg _)] using
    sourceChamber_common_choices guards SourceChamberForm.own SourceChamberForm.scale
      SourceChamberForm.time (fun g => ‖g.phase‖) htime hphase hV hM hK base hbase

theorem sourceChamber_forms_choices_bounded (guards : Finset (SourceChamberForm P))
    {time phase V M K : ℝ} (htime : 0 < time) (hphase : 0 < phase)
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    let q := 2048 * V * K
    ∃ (T W : ℝ) (A : ℕ),
      (time / q ^ guards.card ≤ T ∧ T ≤ time) ∧
      (phase / q ^ guards.card ≤ W ∧ W ≤ phase) ∧
      (1 ≤ A ∧ (A : ℝ) ≤ (129 * M * V) ^ guards.card) ∧
      ∀ g ∈ guards, g.own ≠ 0 →
        (g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude T) ∧
        (g.phaseAmplitude W ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude W) ∧
        ((A : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨ 4 * |g.own| * V ≤ (A : ℝ) * |g.scale|) := by
  let base : ℕ := ⌈128 * M * V⌉₊
  have hbase : 128 * M * V ≤ (base : ℝ) := Nat.le_ceil _
  have hbaseupper : (base : ℝ) ≤ 129 * M * V := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 128 * M * V by positivity)
    change (base : ℝ) < 128 * M * V + 1 at h
    have hmV : 1 ≤ M * V := one_le_mul_of_one_le_of_one_le hM hV
    linarith
  obtain ⟨T, W, A, hT, hW, ⟨hA, hAcap⟩, hchoices⟩ :=
    sourceChamber_forms_choices guards htime hphase hV hM hK base hbase
  have hAr : (A : ℝ) ≤ (base : ℝ) ^ guards.card := by exact_mod_cast hAcap
  exact ⟨T, W, A, hT, hW, ⟨hA, hAr.trans (pow_le_pow_left₀ (by positivity) hbaseupper _)⟩, hchoices⟩

theorem sourceChamber_nonsmall_has_thin_slab (g : SourceChamberForm P) {T W V K : ℝ}
    (hV : 1 ≤ V) (hK : 1 ≤ K) (hb : g.own ≠ 0)
    (hT : g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude T)
    (hW : g.phaseAmplitude W ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude W)
    (hn : ¬ (g.timeAmplitude T ≤ |g.own| / 32 ∧ g.phaseAmplitude W ≤ |g.own| / 32)) :
    let amplitude := max (g.timeAmplitude T) (g.phaseAmplitude W)
    0 < amplitude ∧ 2 * |g.own| * V / amplitude ≤ 1 / (32 * K) := by
  apply sourceChamber_slab_relative_width hb hV hK
  rcases hT with hT | hT
  · rcases hW with hW | hW
    · exact False.elim (hn ⟨hT, hW⟩)
    · exact hW.trans (le_max_right _ _)
  · exact hT.trans (le_max_left _ _)

theorem sourceChamber_clear_or_thin_slab (g : SourceChamberForm P) {T W V K t m : ℝ} {y : P} {A : ℕ}
    (hV : 1 ≤ V) (hK : 1 ≤ K)
    (hchoices : g.own ≠ 0 →
      (g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude T) ∧
      (g.phaseAmplitude W ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude W)) :
    g.clear T W V A t y m ∨
      (|g.horizontal t y + g.scale * ((A : ℝ) * m)| ≤ 2 * |g.own| * V ∧
        0 < max (g.timeAmplitude T) (g.phaseAmplitude W) ∧
        2 * |g.own| * V / max (g.timeAmplitude T) (g.phaseAmplitude W) ≤ 1 / (32 * K)) := by
  by_cases h : g.clear T W V A t y m
  · exact Or.inl h
  · right
    classical
    have hbad : g.own ≠ 0 ∧
        ¬ (g.timeAmplitude T ≤ |g.own| / 32 ∧ g.phaseAmplitude W ≤ |g.own| / 32) ∧
        |g.horizontal t y + g.scale * ((A : ℝ) * m)| ≤ 2 * |g.own| * V := by
      simpa only [SourceChamberForm.clear, not_imp, not_or, not_lt] using h
    exact ⟨hbad.2.2, sourceChamber_nonsmall_has_thin_slab g hV hK hbad.1
      (hchoices hbad.1).1 (hchoices hbad.1).2 hbad.2.1⟩

/-- Comparing actual packet corners uses a shared reference offset of `-1`. -/
theorem sourceVertexGuards_at_actual_labels {L A R E : Type*}
    [Fintype R] [DecidableEq R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (guards : Finset (SourceChamberForm P)) (hincl : sourceVertexGuards rows f ⊆ guards)
    (labels : Finset L) (packets : Finset (Finset A)) (reference : Finset A) (href : reference ∈ packets)
    (time : L → ℝ) (phase : L → P) (m : L → ℤ) (h : L → Finset A → ℤ)
    {T W V M : ℝ} {amp : ℕ} (hV : 1 ≤ V) (hM : 1 ≤ M) (hamp : 1 ≤ amp)
    (hTube : ∀ l ∈ labels, |time l| ≤ T ∧ ‖phase l‖ ≤ W)
    (hsuffix : ∀ l ∈ labels, 1 ≤ (m l : ℝ) ∧ (m l : ℝ) ≤ M)
    (hleft : ∀ l ∈ labels, ∀ S ∈ packets, -V ≤ (h l S : ℝ) ∧ (h l S : ℝ) ≤ -1)
    (hscale : ∀ g ∈ guards, g.own ≠ 0 → (amp : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (amp : ℝ) * |g.scale|)
    (hclear : ∀ l ∈ labels, ∀ g ∈ guards, g.clear T W V amp (time l) (phase l) (m l)) :
    let raw := fun l S i => (f i).value (time l) (phase l) (h l S) ((amp : ℝ) * (m l : ℝ))
    ∀ l ∈ labels, ∀ S ∈ packets, ∀ I,
      Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, sourceChamberAgrees (sourceSlack rows (raw l S) I j)
        (sourceSlack rows (raw l reference) I j) := by
  intro raw l hl S hS I hI j hj
  have hfixed (Q : Finset A) (hQ : Q ∈ packets) :=
    sourceVertexGuards_stable rows f hincl hV hM hamp (hsuffix l hl).1 (hsuffix l hl).2
      (hleft l hl Q hQ).1 (hleft l hl Q hQ).2 (hTube l hl).1 (hTube l hl).2
      hscale (hclear l hl) I hI j hj
  exact ⟨(hfixed S hS).1.trans (hfixed reference href).1.symm,
    (hfixed S hS).2.trans (hfixed reference href).2.symm⟩

noncomputable def sourceChamberDeletedAt {L : Type*} (samples : Finset L)
    (time : L → ℝ) (phase : L → P) (m : L → ℤ) (T W V : ℝ) (amp : ℕ)
    (g : SourceChamberForm P) (q : ℤ) : Finset L := by
  classical
  exact samples.filter (fun l => m l = q ∧ ¬ g.clear T W V amp (time l) (phase l) q)

theorem sourceChamber_bad_count_from_mesh {L : Type*} (samples : Finset L)
    (guards : Finset (SourceChamberForm P)) (multipliers : Finset ℤ)
    (time : L → ℝ) (phase : L → P) (m : L → ℤ) (T W V : ℝ) (amp : ℕ)
    (hactual : ∀ l ∈ samples, m l ∈ multipliers) (N : ℕ)
    (hmesh : ∀ g ∈ guards, ∀ q ∈ multipliers,
      (sourceChamberDeletedAt samples time phase m T W V amp g q).card ≤ N) :
    ((by classical exact samples.filter (fun l => ∃ g ∈ guards,
      ¬ g.clear T W V amp (time l) (phase l) (m l))) : Finset L).card ≤ guards.card * multipliers.card * N := by
  classical
  let deleted := (guards ×ˢ multipliers).biUnion fun p =>
    sourceChamberDeletedAt samples time phase m T W V amp p.1 p.2
  have hs : (samples.filter (fun l => ∃ g ∈ guards, ¬ g.clear T W V amp (time l) (phase l) (m l))) ⊆ deleted := by
    intro l hl
    obtain ⟨hsample, g, hg, hbad⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_biUnion.mpr ⟨(g, m l), Finset.mem_product.mpr ⟨hg, hactual l hsample⟩,
      Finset.mem_filter.mpr ⟨hsample, rfl, hbad⟩⟩
  refine (Finset.card_le_card hs).trans ?_
  have hc := Finset.card_biUnion_le_card_mul (guards ×ˢ multipliers)
    (fun p => sourceChamberDeletedAt samples time phase m T W V amp p.1 p.2) N
    (fun p hp => hmesh p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
  simpa only [Finset.card_product] using hc

noncomputable def sourceChamberSurvivors {L : Type*} (samples : Finset L)
    (guards : Finset (SourceChamberForm P)) (time : L → ℝ) (phase : L → P) (m : L → ℤ)
    (T W V : ℝ) (amp : ℕ) : Finset L := by
  classical
  exact samples.filter (fun l => ∀ g ∈ guards, g.clear T W V amp (time l) (phase l) (m l))

theorem mem_sourceChamberSurvivors {L : Type*} (samples : Finset L)
    (guards : Finset (SourceChamberForm P)) (time : L → ℝ) (phase : L → P) (m : L → ℤ)
    (T W V : ℝ) (amp : ℕ) (l : L) :
    l ∈ sourceChamberSurvivors samples guards time phase m T W V amp ↔ l ∈ samples ∧
      ∀ g ∈ guards, g.clear T W V amp (time l) (phase l) (m l) := by
  classical
  simp [sourceChamberSurvivors]

theorem sourceChamberSurvivors_card_from_mesh {L : Type*} (samples : Finset L)
    (guards : Finset (SourceChamberForm P)) (multipliers : Finset ℤ)
    (time : L → ℝ) (phase : L → P) (m : L → ℤ) (T W V : ℝ) (amp : ℕ)
    (hactual : ∀ l ∈ samples, m l ∈ multipliers) (N : ℕ)
    (hmesh : ∀ g ∈ guards, ∀ q ∈ multipliers,
      (sourceChamberDeletedAt samples time phase m T W V amp g q).card ≤ N) :
    samples.card - guards.card * multipliers.card * N ≤
      (sourceChamberSurvivors samples guards time phase m T W V amp).card := by
  classical
  let good := fun l => ∀ g ∈ guards, g.clear T W V amp (time l) (phase l) (m l)
  have hcard := Finset.card_filter_add_card_filter_not (s := samples) good
  have hbad : (samples.filter (fun l => ¬ good l)).card ≤ guards.card * multipliers.card * N := by
    simpa only [good, not_forall, not_imp, exists_prop] using
      sourceChamber_bad_count_from_mesh samples guards multipliers time phase m T W V amp hactual N hmesh
  change samples.card - guards.card * multipliers.card * N ≤ (samples.filter good).card
  omega

theorem sourceChamberAgrees.pure_gate (tag : GateBoundary) {x y : ℝ}
    (h : sourceChamberAgrees x y) : upperCondition tag x 0 ↔ upperCondition tag y 0 := by
  cases tag with
  | strict => exact h.2
  | weak =>
    change 0 ≤ x ↔ 0 ≤ y
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
    exact or_congr (by simpa only [eq_comm] using h.1) h.2

def sourceChamberPacketBounds {L A R : Type*} (f : R → SourceChamberForm P)
    (time : L → ℝ) (phase : L → P) (m : L → ℤ) (h : L → Finset A → ℤ) (amp : ℕ)
    (l : L) (S : Finset A) (i : R) : ℝ :=
  (f i).value (time l) (phase l) (h l S) ((amp : ℝ) * (m l : ℝ))

theorem clipped_source_chamber_packet {L A G R E : Type*} [AddCommGroup G]
    [Fintype R] [DecidableEq R] [Nonempty R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (f : R → SourceChamberForm P)
    (guards : Finset (SourceChamberForm P)) (hincl : sourceVertexGuards rows f ⊆ guards)
    (labels : Finset L) (packets : Finset (Finset A)) (reference : Finset A) (href : reference ∈ packets)
    (time : L → ℝ) (phase : L → P) (m : L → ℤ) (h : L → Finset A → ℤ)
    {T W V M : ℝ} {amp : ℕ} (hV : 1 ≤ V) (hM : 1 ≤ M) (hamp : 1 ≤ amp)
    (hTube : ∀ l ∈ labels, |time l| ≤ T ∧ ‖phase l‖ ≤ W)
    (hsuffix : ∀ l ∈ labels, 1 ≤ (m l : ℝ) ∧ (m l : ℝ) ≤ M)
    (hleft : ∀ l ∈ labels, ∀ S ∈ packets, -V ≤ (h l S : ℝ) ∧ (h l S : ℝ) ≤ -1)
    (hscale : ∀ g ∈ guards, g.own ≠ 0 → (amp : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (amp : ℝ) * |g.scale|)
    (hclear : ∀ l ∈ labels, ∀ g ∈ guards, g.clear T W V amp (time l) (phase l) (m l))
    (tag : R → GateBoundary) (origin : G → E) (B : L → Finset G) (shifts : L → A → G)
    (mask : L → Finset A → Prop)
    (hcompact : ∀ bound : R → ℝ, IsCompact (sourceRegion rows bound))
    (hcap : ∀ l ∈ labels, ∀ S ∈ packets, ∀ z ∈ finiteAlignedClip (B l) (shifts l) S packets,
      (∀ j, upperCondition (tag j) (sourceChamberPacketBounds f time phase m h amp l S j)
        (rows j (origin z))) → z ∈ B l) :
    let raw := sourceChamberPacketBounds f time phase m h amp
    ∃ (e : R → ℚ) (height : E →L[ℝ] ℝ), sourceHeightGeneric rows height ∧
      ∀ l ∈ labels, ∀ S ∈ packets,
        predicateBit (mask l S) * (∑ z ∈ B l, predicateBit (∀ j, upperCondition (tag j) (raw l S j)
          (rows j (origin z)))) =
        ∑ I ∈ sourceVertices rows (raw l reference + fun j => (e j : ℝ)),
          predicateBit (mask l S) * (∑ z ∈ commonSourceClip (B l) (shifts l) packets,
            polarizedBasis I (fun j => 0 < height (sourceRay (fun r => (rows r).toLinearMap) I j))
              (fun j => upperCondition (tag j) (raw l S j)
                (rows j (origin (z + ∑ a ∈ S, shifts l a))))) := by
  exact clipped_source_uniform_finite_packet rows tag origin labels
    (sourceChamberPacketBounds f time phase m h amp) reference B shifts packets href mask
    (sourceVertexGuards_at_actual_labels rows f guards hincl labels packets reference href
      time phase m h hV hM hamp hTube hsuffix hleft hscale hclear) hcompact hcap

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberPhysicalCoordinates. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Identify the actual chamber form in the normalized physical time and phase coordinates. -/

open MeasureTheory
open scoped Pointwise BigOperators

namespace Erdos269Proof

section Normalized

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def sourceChamberNormalizedForm (g : SourceChamberForm P) (T W : ℝ) :
    WithLp 2 (ℝ × P) →L[ℝ] ℝ :=
  (g.time * T) • WithLp.fstL 2 ℝ ℝ P + W • g.phase.comp (WithLp.sndL 2 ℝ ℝ P)

theorem sourceChamberNormalizedForm_apply (g : SourceChamberForm P) (T W : ℝ)
    (x : WithLp 2 (ℝ × P)) :
    sourceChamberNormalizedForm g T W x = (g.time * T) * x.fst + W * g.phase x.snd := rfl

theorem sourceChamberNormalizedForm_amplitude (g : SourceChamberForm P) {T W : ℝ}
    (hT : 0 ≤ T) (hW : 0 ≤ W) :
    max (g.timeAmplitude T) (g.phaseAmplitude W) ≤ ‖sourceChamberNormalizedForm g T W‖ := by
  apply max_le
  · have h := (sourceChamberNormalizedForm g T W).le_opNorm (WithLp.toLp 2 ((1 : ℝ), (0 : P)))
    rw [WithLp.norm_toLp_fst, norm_one, mul_one, sourceChamberNormalizedForm_apply] at h
    simpa [SourceChamberForm.timeAmplitude, Real.norm_eq_abs, abs_mul, abs_of_nonneg hT] using h
  · have h : ‖W • g.phase‖ ≤ ‖sourceChamberNormalizedForm g T W‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      have h := (sourceChamberNormalizedForm g T W).le_opNorm (WithLp.toLp 2 ((0 : ℝ), y))
      rw [WithLp.norm_toLp_snd, sourceChamberNormalizedForm_apply] at h
      simpa [smul_eq_mul] using h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hW, mul_comm] at h
    exact h

omit [NormedSpace ℝ P] in
theorem chamber_time_phase_unit_body_norm {x : WithLp 2 (ℝ × P)}
    (hx : x ∈ meshTimePhaseBody (Metric.closedBall (0 : P) 1)) : ‖x‖ ≤ 2 := by
  have ht : ‖x.fst‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  have hp : ‖x.snd‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.2
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg x.fst, norm_nonneg x.snd]

end Normalized

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def sourceChamberPhaseCoordinate (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) :
    E →ₗ[ℝ] t.toLinearMap.ker :=
  kernelProjection t.toLinearMap (meshTimeSection u) (meshTimeSection_right_inverse t u hu)

theorem sourceChamber_mesh_form_actual (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (g : SourceChamberForm t.toLinearMap.ker) {T W : ℝ} (hT : 0 < T) (hW : 0 < W) (x : E) :
    sourceChamberNormalizedForm g T W (meshNormalizedCoordinates t u hu hT.ne' hW.ne' x) =
      g.horizontal (t x) (sourceChamberPhaseCoordinate t u hu x) := by
  let e := meshNormalizedCoordinates t u hu hT.ne' hW.ne'
  have hphase : (e x).snd = W⁻¹ • sourceChamberPhaseCoordinate t u hu x := by
    apply Subtype.ext
    rw [meshNormalizedCoordinates_snd]
    rfl
  change sourceChamberNormalizedForm g T W (e x) = _
  rw [sourceChamberNormalizedForm_apply, meshNormalizedCoordinates_fst, hphase]
  simp only [SourceChamberForm.horizontal, map_smul, smul_eq_mul]
  field_simp [hT.ne', hW.ne']

def sourceChamberPhysicalTube (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (c : E) (T W : ℝ) : Set E :=
  {x | |t (x - c)| ≤ T ∧ ‖sourceChamberPhaseCoordinate t u hu (x - c)‖ ≤ W}

def sourceChamberScaledBody (P : Type*) [NormedAddCommGroup P] (T W : ℝ) :
    Set (WithLp 2 (ℝ × P)) :=
  (WithLp.ofLp : WithLp 2 (ℝ × P) → ℝ × P) ⁻¹'
    (Metric.closedBall (0 : ℝ) T ×ˢ Metric.closedBall (0 : P) W)

theorem sourceChamber_scaled_body_unit (P : Type*) [NormedAddCommGroup P] :
    sourceChamberScaledBody P 1 1 = meshTimePhaseBody (Metric.closedBall (0 : P) 1) := rfl

theorem sourceChamber_actual_tube_coordinates (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (c : E) {T W T₀ W₀ : ℝ} (hT₀ : 0 < T₀) (hW₀ : 0 < W₀) (x : E) :
    let e := meshNormalizedCoordinates t u hu hT₀.ne' hW₀.ne'
    e x ∈ e c +ᵥ sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀) ↔
      x ∈ sourceChamberPhysicalTube t u hu c T W := by
  dsimp only
  let e := meshNormalizedCoordinates t u hu hT₀.ne' hW₀.ne'
  have he : e x ∈ e c +ᵥ sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀) ↔
      e (x - c) ∈ sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀) := by
    constructor
    · rintro ⟨y, hy, heq⟩
      change e c + y = e x at heq
      rw [map_sub, ← heq, add_sub_cancel_left]
      exact hy
    · intro h
      refine ⟨e (x - c), h, ?_⟩
      change e c + e (x - c) = e x
      simp [sub_eq_add_neg, ← map_add]
  rw [he]
  have hphase : (e (x - c)).snd = W₀⁻¹ • sourceChamberPhaseCoordinate t u hu (x - c) := by
    apply Subtype.ext
    rw [meshNormalizedCoordinates_snd]
    rfl
  have htime : (e (x - c)).fst = T₀⁻¹ * t (x - c) :=
    meshNormalizedCoordinates_fst t u hu hT₀.ne' hW₀.ne' (x - c)
  change (e (x - c)).fst ∈ Metric.closedBall 0 (T / T₀) ∧
      (e (x - c)).snd ∈ Metric.closedBall 0 (W / W₀) ↔ _
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs, htime,
    abs_mul, abs_of_pos (inv_pos.mpr hT₀), hphase, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW₀), sourceChamberPhysicalTube,
    Set.mem_ofPred_eq]
  rw [mul_comm T₀⁻¹, mul_comm W₀⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff_of_pos_right hT₀, div_le_div_iff_of_pos_right hW₀]

end Physical

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberTubeVolume. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The reference-time tube volume and its transfer to prospective final radii. -/

open MeasureTheory
open scoped Pointwise ENNReal BigOperators

namespace Erdos269Proof

noncomputable def sourceChamberUnitPhaseVolume (d : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem sourceChamberUnitPhaseVolume_pos (d : ℕ) : 0 < sourceChamberUnitPhaseVolume d := by
  apply ENNReal.toReal_pos
  · exact (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
  · exact (isCompact_closedBall _ _).measure_lt_top.ne

theorem sourceChamber_unit_phase_volume {P : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] :
    volume.real (Metric.closedBall (0 : P) 1) = sourceChamberUnitPhaseVolume (Module.finrank ℝ P) := by
  let e := (stdOrthonormalBasis ℝ P).repr
  have he : e ⁻¹' (Metric.closedBall 0 1) = Metric.closedBall (0 : P) 1 := by
    ext x
    simp
  exact he ▸ e.measurePreserving.measureReal_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet

theorem sourceChamber_scaled_body_volume {P : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (c : WithLp 2 (ℝ × P))
    {T W : ℝ} (hT : 0 ≤ T) (hW : 0 < W) :
    volume.real (c +ᵥ sourceChamberScaledBody P T W) =
      (2 * T) * W ^ Module.finrank ℝ P * sourceChamberUnitPhaseVolume (Module.finrank ℝ P) := by
  have hball : W • Metric.closedBall (0 : P) 1 = Metric.closedBall (0 : P) W := by
    rw [smul_unitClosedBall, Real.norm_eq_abs, abs_of_pos hW]
  have h := mesh_time_phase_volume c (B := Metric.closedBall (0 : P) 1)
    Metric.isClosed_closedBall.measurableSet hT hW
  simpa only [hball, sourceChamberScaledBody, sourceChamber_unit_phase_volume] using h

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

noncomputable def sourceChamberTubePopulation (Γ : Submodule ℤ E) (t : E →L[ℝ] ℝ)
    (u : E) (hu : t u = 1) (c : E) (T W : ℝ) : ℝ :=
  volume.real (sourceChamberPhysicalTube t u hu c T W) / ZLattice.covolume Γ

theorem sourceChamber_tube_population_in_coordinates (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c : E)
    {T W T₀ W₀ : ℝ} (hT : 0 < T) (hW : 0 < W) (hT₀ : 0 < T₀) (hW₀ : 0 < W₀) :
    let e := meshNormalizedCoordinates t u hu hT₀.ne' hW₀.ne'
    let d := Module.finrank ℝ t.toLinearMap.ker
    sourceChamberTubePopulation Γ t u hu c T W =
      ((2 * (T / T₀)) * (W / W₀) ^ d * sourceChamberUnitPhaseVolume d) /
        ZLattice.covolume (ZLattice.comap ℝ Γ e.symm.toLinearMap) := by
  let e := meshNormalizedCoordinates t u hu hT₀.ne' hW₀.ne'
  let S := e c +ᵥ sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀)
  have hbody : MeasurableSet (sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀)) :=
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet).preimage
      (WithLp.volume_preserving_ofLp ℝ t.toLinearMap.ker).measurable
  have htranslate : S = (fun y => y - e c) ⁻¹'
      sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀) := by
    ext y
    constructor
    · rintro ⟨z, hz, heq⟩
      change e c + z = y at heq
      change y - e c ∈ sourceChamberScaledBody t.toLinearMap.ker (T / T₀) (W / W₀)
      rw [← heq, add_sub_cancel_left]
      exact hz
    · intro hy
      refine ⟨y - e c, hy, ?_⟩
      change e c + (y - e c) = y
      abel
  have hS : MeasurableSet S := by
    rw [htranslate]
    exact hbody.preimage (measurable_id.sub measurable_const)
  have hphys : e.symm '' S = sourceChamberPhysicalTube t u hu c T W := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply (sourceChamber_actual_tube_coordinates t u hu c hT₀ hW₀ (e.symm y)).mp
      rw [e.apply_symm_apply]
      exact hy
    · intro hx
      exact ⟨e x, (sourceChamber_actual_tube_coordinates t u hu c hT₀ hW₀ x).mpr hx, e.symm_apply_apply x⟩
  have hratio := normalized_volume_linear_coordinates Γ (Module.Free.chooseBasis ℤ Γ) e.symm hS
  rw [hphys] at hratio
  unfold sourceChamberTubePopulation
  rw [hratio, sourceChamber_scaled_body_volume (e c) (div_nonneg hT.le hT₀.le) (div_pos hW hW₀)]

theorem sourceChamber_tube_population_transfer (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c cFinal : E)
    {T W TFinal WFinal : ℝ} (hT : 0 < T) (hW : 0 < W) (hTF : 0 < TFinal) (hWF : 0 < WFinal) :
    sourceChamberTubePopulation Γ t u hu c T W =
      (T / TFinal) * (W / WFinal) ^ Module.finrank ℝ t.toLinearMap.ker *
        sourceChamberTubePopulation Γ t u hu cFinal TFinal WFinal := by
  rw [sourceChamber_tube_population_in_coordinates Γ t u hu c hT hW hTF hWF,
    sourceChamber_tube_population_in_coordinates Γ t u hu cFinal hTF hWF hTF hWF]
  simp only [div_self hTF.ne', div_self hWF.ne', one_pow, mul_one]
  ring

end Physical

end Erdos269Proof

end

/- Inlined local module SpectralMeshSlab. -/
section



/-! A volume bound for lattice points in a translated body cut by an affine slab. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

theorem translated_basis_lattice_slab_count {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [Fintype ι]
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    {B : Set E} (hconv : Convex ℝ B) (hB : Metric.closedBall 0 1 ⊆ B)
    (hbounded : Bornology.IsBounded B) (c : E)
    (f : E →L[ℝ] ℝ) (z w : ℝ)
    (points : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x ∈ points, (x : E) ∈ c +ᵥ B)
    (hslab : ∀ x ∈ points, |f (x : E) - z| ≤ w) :
    let η := (Fintype.card ι : ℝ) * δ
    (points.card : ℝ) * ZLattice.covolume (Submodule.span ℤ (Set.range basis)) ≤
      volume.real ((c +ᵥ ((1 + η) • B)) ∩ {x : E | |f x - z| ≤ w + ‖f‖ * η}) := by
  dsimp only
  let L := Submodule.span ℤ (Set.range basis)
  let D := ZSpan.fundamentalDomain basis
  let η := (Fintype.card ι : ℝ) * δ
  let S := (c +ᵥ ((1 + η) • B)) ∩ {x : E | |f x - z| ≤ w + ‖f‖ * η}
  have hη : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ.le
  let : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  have hF : IsAddFundamentalDomain L D volume := ZSpan.isAddFundamentalDomain basis volume
  have hpack : (points.card : ℝ≥0∞) * volume D ≤ volume S := by
    apply finite_fundamental_packing volume hF points
    intro x hx y hy
    obtain ⟨d, hd, rfl⟩ := hy
    have hnorm := mesh_fundamentalDomain_norm_le basis hshort hd
    have hd' : d ∈ η • B := by
      rcases hη.eq_or_lt with hzero | hpos
      · have hd0 : d = 0 := norm_le_zero_iff.mp (hnorm.trans_eq hzero.symm)
        exact ⟨0, hB (by simp), by simp [hd0]⟩
      · exact mesh_norm_mem_dilate hB hpos hnorm
    constructor
    · obtain ⟨x', hx', hxeq⟩ := hpoints x hx
      have hsum := convex_dilate_add hconv zero_le_one hη (by linarith : 0 < 1 + η)
        (by simpa only [one_smul] using hx' : x' ∈ (1 : ℝ) • B) hd'
      refine ⟨x' + d, hsum, ?_⟩
      change c + x' = (x : E) at hxeq
      change c + (x' + d) = (x : E) + d
      rw [← add_assoc, hxeq]
    · change |f ((x : E) + d) - z| ≤ w + ‖f‖ * η
      rw [show f ((x : E) + d) - z = (f (x : E) - z) + f d by rw [map_add]; ring]
      apply (abs_add_le _ _).trans
      apply add_le_add (hslab x hx)
      rw [← Real.norm_eq_abs]
      exact (f.le_opNorm d).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hbounded' : Bornology.IsBounded S :=
    ((hbounded.smul₀ (1 + η)).vadd c).subset Set.inter_subset_left
  have hreal := ENNReal.toReal_mono hbounded'.measure_lt_top.ne hpack
  have hcov : (volume D).toReal = ZLattice.covolume L :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF).symm
  have hreal' : (points.card : ℝ) * (volume D).toReal ≤ volume.real S := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hreal
  rw [hcov] at hreal'
  exact hreal'

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingBoxes. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Translated forcing boxes in the same time and phase coordinates as the source slabs. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem forcing_translated_lattice_box_mesh
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) {T P : ℝ} (hT : 0 < T) (hP : 0 < P)
    (basis : Module.Basis (Fin (Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)))) ℝ
      (WithLp 2 (ℝ × t.toLinearMap.ker)))
    (hspan : Submodule.span ℤ (Set.range basis) = ZLattice.comap ℝ Γ
      (meshNormalizedCoordinates t u hu hT.ne' hP.ne').symm.toLinearMap)
    {δ : ℝ} (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    (hsmall : (Module.finrank ℝ E : ℝ) * δ ≤ 1) (c : E) :
    ∃ points : Finset Γ,
      (∀ x : Γ, x ∈ points ↔ (x : E) ∈ sourceChamberPhysicalTube t u hu c T P) ∧
      (1 - (Module.finrank ℝ E : ℝ) * δ) ^ Module.finrank ℝ E *
          sourceChamberTubePopulation Γ t u hu c T P ≤ (points.card : ℝ) ∧
      (points.card : ℝ) ≤ (1 + (Module.finrank ℝ E : ℝ) * δ) ^ Module.finrank ℝ E *
        sourceChamberTubePopulation Γ t u hu c T P := by
  let e := meshNormalizedCoordinates t u hu hT.ne' hP.ne'
  let B := meshTimePhaseBody (Metric.closedBall (0 : t.toLinearMap.ker) 1)
  have hfin := e.toLinearEquiv.finrank_eq.symm
  have hsmall' : (Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) : ℝ) * δ ≤ 1 := by
    rw [hfin]
    exact hsmall
  have htMeas : MeasurableSet (Metric.closedBall (0 : ℝ) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hpMeas : MeasurableSet (Metric.closedBall (0 : t.toLinearMap.ker) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hmeas : MeasurableSet B := (htMeas.prod hpMeas).preimage
    (WithLp.volume_preserving_ofLp ℝ t.toLinearMap.ker).measurable
  obtain ⟨points, hp, hlow, hupp⟩ := physical_lattice_translated_mesh Γ e.symm basis hspan
    hδ hshort (meshTimePhaseBody_convex (convex_closedBall _ _))
    (closedBall_subset_meshTimePhaseBody (by intro x hx; exact hx))
    (meshTimePhaseBody_bounded Metric.isBounded_closedBall) hmeas (e c) hsmall'
  have hactual (c' x : E) : x ∈ e.symm '' (e c' +ᵥ B) ↔
      x ∈ sourceChamberPhysicalTube t u hu c' T P := by
    have hgeom := sourceChamber_actual_tube_coordinates t u hu c'
      (T := T) (W := P) hT hP x
    have hgeom' : e x ∈ e c' +ᵥ B ↔ x ∈ sourceChamberPhysicalTube t u hu c' T P := by
      simpa only [div_self hT.ne', div_self hP.ne', sourceChamber_scaled_body_unit] using hgeom
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply hgeom'.mp
      simpa only [e.apply_symm_apply] using hy
    · exact fun hx => ⟨e x, hgeom'.mpr hx, e.symm_apply_apply x⟩
  have hV₀ : e.symm '' B = sourceChamberPhysicalTube t u hu 0 T P := by
    ext x
    simpa only [map_zero, zero_vadd] using hactual 0 x
  have hV : volume.real (e.symm '' B) / ZLattice.covolume Γ =
      sourceChamberTubePopulation Γ t u hu c T P := by
    rw [hV₀]
    change sourceChamberTubePopulation Γ t u hu 0 T P = _
    simpa only [div_self hT.ne', div_self hP.ne', one_pow, one_mul] using
      sourceChamber_tube_population_transfer Γ t u hu 0 c hT hP hT hP
  change _ * (volume.real (e.symm '' B) / ZLattice.covolume Γ) ≤ (points.card : ℝ) at hlow
  change (points.card : ℝ) ≤ _ * (volume.real (e.symm '' B) / ZLattice.covolume Γ) at hupp
  rw [hV, hfin] at hlow hupp
  exact ⟨points, fun x => (hp x).trans (hactual c x), hlow, hupp⟩

theorem forcing_cell_box_volume_scales
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c₀ c₁ c₂ : E)
    {Y a : ℝ} (hY : 0 < Y) :
    let d := Module.finrank ℝ t.toLinearMap.ker
    let T₀ := Y ^ (1 - 2 * a)
    let ρ := Y ^ (-10 * a)
    let B₀ := sourceChamberTubePopulation Γ t u hu c₀ T₀ ρ
    sourceChamberTubePopulation Γ t u hu c₁ (2 * T₀) (2 * ρ) = (2 : ℝ) ^ (d + 1) * B₀ ∧
      sourceChamberTubePopulation Γ t u hu c₂ (Y ^ (1 - 3 * a)) (2 * ρ) =
        (2 : ℝ) ^ d * (B₀ * Y ^ (-a)) := by
  dsimp only
  let T₀ := Y ^ (1 - 2 * a)
  let ρ := Y ^ (-10 * a)
  have hT₀ : 0 < T₀ := Real.rpow_pos_of_pos hY _
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hY _
  have hratio : Y ^ (1 - 3 * a) / T₀ = Y ^ (-a) := by
    rw [show 1 - 3 * a = (1 - 2 * a) + -a by ring, Real.rpow_add hY]
    change T₀ * Y ^ (-a) / T₀ = _
    rw [mul_comm, mul_div_cancel_right₀ _ hT₀.ne']
  constructor
  · rw [sourceChamber_tube_population_transfer Γ t u hu c₁ c₀ (by positivity)
      (by positivity) hT₀ hρ]
    rw [mul_div_cancel_right₀ _ hT₀.ne', mul_div_cancel_right₀ _ hρ.ne', pow_succ]
    ring
  · rw [sourceChamber_tube_population_transfer Γ t u hu c₂ c₀
      (Real.rpow_pos_of_pos hY _) (by positivity) hT₀ hρ,
      hratio, mul_div_cancel_right₀ _ hρ.ne']
    ring

end

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Uniform arithmetic budgets for forcing populations, exclusions and additive energy. -/

namespace Erdos269Proof

open Filter

theorem eventually_mul_rpow_lt_mul (C c : ℝ) (hc : 0 < c) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ Y : ℝ in atTop, C * Y ^ p < c * Y ^ q := by
  filter_upwards [eventually_const_mul_rpow_lt (C / c) hpq] with Y h
  have h' : C * Y ^ p / c < Y ^ q := by
    convert h using 1
    ring
  simpa only [mul_comm (Y ^ q)] using (div_lt_iff₀ hc).mp h'

theorem eventually_forcing_deletion_fraction {d : ℕ} {p ξ β Cbad cB cFav : ℝ}
    (hcB : 0 < cB) (hcFav : 0 < cFav) (hmargin : (d : ℝ) * β + ξ < p) :
    ∀ᶠ Y : ℝ in atTop, ∀ T w b Γ D : ℝ,
      0 < T → 0 < w → 0 < Γ →
      cB * w * Y ^ (-β) ≤ b →
      D ≤ Cbad * (T * w ^ d / Γ) * Y ^ (-p + ξ) →
      D < (cFav / 2) * (T * b ^ d / Γ) := by
  have hC : 0 < (cFav / 2) * cB ^ d := mul_pos (half_pos hcFav) (pow_pos hcB _)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_mul_rpow_lt_mul Cbad ((cFav / 2) * cB ^ d) hC
      (show -p + ξ < -(β * (d : ℝ)) by linarith [hmargin])] with Y hY hpow
  intro T w b Γ D hT hw hΓ hb hD
  have hN : 0 < T * w ^ d / Γ := div_pos (mul_pos hT (pow_pos hw _)) hΓ
  have hpow' := mul_lt_mul_of_pos_right hpow hN
  have hrad : 0 ≤ cB * w * Y ^ (-β) :=
    mul_nonneg (mul_nonneg hcB.le hw.le) (Real.rpow_nonneg hY.le _)
  calc
    D ≤ Cbad * (T * w ^ d / Γ) * Y ^ (-p + ξ) := hD
    _ = (Cbad * Y ^ (-p + ξ)) * (T * w ^ d / Γ) := by ring
    _ < (((cFav / 2) * cB ^ d) * Y ^ (-(β * (d : ℝ)))) * (T * w ^ d / Γ) := hpow'
    _ = (cFav / 2) * (T * (cB * w * Y ^ (-β)) ^ d / Γ) := by
      rw [show -(β * (d : ℝ)) = -β * (d : ℝ) by ring, Real.rpow_mul hY.le,
        Real.rpow_natCast, mul_pow, mul_pow]
      ring
    _ ≤ (cFav / 2) * (T * b ^ d / Γ) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrad hb _) hT.le)
        hΓ.le) (div_nonneg hcFav.le (by norm_num))

theorem eventually_forcing_block_variation_small {a θ ω β C cT cW cB : ℝ}
    (hcT : 0 < cT) (hcW : 0 < cW) (hcB : 0 < cB) (hm : θ + ω + β < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ T w b : ℝ,
      cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-a - ω) ≤ w →
      cB * w * Y ^ (-β) ≤ b → C * (Y ^ (1 - 2 * a) / T) < b := by
  have hc : 0 < cT * cB * cW := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_mul_rpow_lt_mul C (cT * cB * cW) hc
      (show 1 - 2 * a < (1 - θ) + (-a - ω) + -β by linarith)] with Y hY hscale
  intro T w b hT hw hb
  have hp : ∀ t : ℝ, 0 < Y ^ t := Real.rpow_pos_of_pos hY
  have hT₀ : 0 < T := (mul_pos hcT (hp _)).trans_le hT
  have hw₀ : 0 < w := (mul_pos hcW (hp _)).trans_le hw
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hT₀).mpr
  calc
    (C * Y ^ (1 - 2 * a)) <
        (cT * cB * cW) * Y ^ ((1 - θ) + (-a - ω) + -β) := hscale
    _ = (cT * Y ^ (1 - θ)) * (cB * (cW * Y ^ (-a - ω)) * Y ^ (-β)) := by
      rw [Real.rpow_add hY, Real.rpow_add hY]; ring
    _ ≤ T * b := mul_le_mul hT
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hcB.le) (hp _).le).trans hb)
      (mul_nonneg (mul_nonneg hcB.le (mul_nonneg hcW.le (hp _).le)) (hp _).le) hT₀.le
    _ = b * T := mul_comm _ _

theorem eventually_forcing_cell_mass {d : ℕ} {a γ CΓ M : ℝ}
    (_hCΓ : 0 < CΓ) (hm : 1 - (10 * (d : ℝ) + 3) * a - γ > 0) :
    ∀ᶠ Y : ℝ in atTop, ∀ Γ : ℝ, 0 < Γ → Γ ≤ CΓ * Y ^ γ →
      M < (Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Γ) * Y ^ (-a) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_const_mul_rpow_lt (M * CΓ)
      (show γ < 1 - (10 * (d : ℝ) + 3) * a by linarith)] with Y hY hgrowth
  intro Γ hΓ hΓub
  by_cases hM : M < 0
  · exact hM.trans_le (by positivity)
  · have hM₀ := le_of_not_gt hM
    rw [← forcing_short_edge_scale hY d]
    apply (lt_div_iff₀ hΓ).mpr
    calc
      _ ≤ M * (CΓ * Y ^ γ) := mul_le_mul_of_nonneg_left hΓub hM₀
      _ = (M * CΓ) * Y ^ γ := by ring
      _ < Y ^ (1 - (10 * (d : ℝ) + 3) * a) := hgrowth
      _ = Y ^ (1 - 3 * a) * (Y ^ (-10 * a)) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
        congr 1
        ring

theorem eventually_forcing_profile_square {a k CK M : ℝ}
    (hCK : 0 < CK) (hm : 2 * k < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ℝ, 0 ≤ K → K ≤ CK * Y ^ k →
      M * K ^ 2 * Y ^ (-a) < 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_const_mul_rpow_lt (M * CK ^ 2) hm] with Y hY hpow
  intro K hK hKub
  have hY₀ (t : ℝ) := Real.rpow_pos_of_pos hY t
  by_cases hM : M < 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hM.le (sq_nonneg K))
      (hY₀ _).le).trans_lt zero_lt_one
  · have hM₀ := le_of_not_gt hM
    calc
      _ ≤ M * (CK * Y ^ k) ^ 2 * Y ^ (-a) := by gcongr
      _ = ((M * CK ^ 2) * Y ^ (2 * k)) * Y ^ (-a) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hY.le k 2]
        simp only [Nat.cast_ofNat]
        rw [mul_comm k 2]
        ring
      _ < Y ^ a * Y ^ (-a) := mul_lt_mul_of_pos_right hpow (hY₀ _)
      _ = 1 := by rw [← Real.rpow_add hY, add_neg_cancel, Real.rpow_zero]

end Erdos269Proof

end

/- Inlined local module ForcingParallelogram. -/
section



/-! The finite additive-energy step in the forcing sample. -/

namespace Erdos269Proof

open scoped Pointwise

theorem exists_parallelogram_outside_bad {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Q : Finset G) (bad : Finset ((G × G) × G × G))
    (hcount : (Q + Q).card * bad.card < Q.card ^ 4) :
    ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, ∃ d ∈ Q,
      a + c = b + d ∧ ((a, b), c, d) ∉ bad := by
  have henergy : bad.card < Q.addEnergy Q := by
    have he := Finset.le_card_add_mul_addEnergy Q Q
    have he' : Q.card ^ 4 ≤ (Q + Q).card * Q.addEnergy Q := by
      convert he using 1
      ring
    by_contra h
    have hle := Nat.mul_le_mul_left (Q + Q).card (Nat.le_of_not_gt h)
    exact (Nat.not_lt_of_ge (he'.trans hle)) hcount
  have hnot : ¬ ((Q ×ˢ Q) ×ˢ Q ×ˢ Q).filter
      (fun x => x.1.1 + x.2.1 = x.1.2 + x.2.2) ⊆ bad := by
    intro hs
    have hc := Finset.card_le_card hs
    exact (Nat.not_le_of_gt henergy) hc
  obtain ⟨x, hx, hxb⟩ := Finset.not_subset.mp hnot
  obtain ⟨hxQ, heq⟩ := Finset.mem_filter.mp hx
  have hxQ' : x.1.1 ∈ Q ∧ x.1.2 ∈ Q ∧ x.2.1 ∈ Q ∧ x.2.2 ∈ Q := by
    simpa only [Finset.mem_product, and_assoc] using hxQ
  exact ⟨x.1.1, hxQ'.1, x.1.2, hxQ'.2.1, x.2.1, hxQ'.2.2.1,
    x.2.2, hxQ'.2.2.2, heq, hxb⟩

end Erdos269Proof

end

/- Inlined local module ForcingSampleGeometry. -/
section



/-! Finite selection of four distinct observations with long positive time edges. -/

namespace Erdos269Proof

open scoped Pointwise

private theorem orient_forcing_parallelogram {G : Type*} [AddCommGroup G]
    (time : G →+ ℝ) (Q : Finset G) {m : ℝ} {a b c d : G}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hadd : a + c = b + d)
    (hab : m < |time b - time a|) (had : m < |time d - time a|)
    (hab' : a ≠ b) (hac : a ≠ c) (had' : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ x₀ ∈ Q, ∃ x₁ ∈ Q, ∃ x₂ ∈ Q, ∃ x₃ ∈ Q,
      x₀ + x₃ = x₁ + x₂ ∧ m < time x₁ - time x₀ ∧ m < time x₂ - time x₀ ∧
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have ht : time a + time c = time b + time d := by simpa using congrArg time hadd
  by_cases hbpos : 0 ≤ time b - time a
  · rw [abs_of_nonneg hbpos] at hab
    by_cases hdpos : 0 ≤ time d - time a
    · rw [abs_of_nonneg hdpos] at had
      exact ⟨a, ha, b, hb, d, hd, c, hc, hadd, hab, had, hab', had', hac, hbd, hbc, hcd.symm⟩
    · rw [abs_of_nonpos (le_of_not_ge hdpos)] at had
      exact ⟨d, hd, c, hc, a, ha, b, hb, by simpa [add_comm] using hadd.symm,
        by linarith, by linarith, hcd.symm, had'.symm, hbd.symm, hac.symm, hbc.symm, hab'⟩
  · rw [abs_of_nonpos (le_of_not_ge hbpos)] at hab
    by_cases hdpos : 0 ≤ time d - time a
    · rw [abs_of_nonneg hdpos] at had
      exact ⟨b, hb, a, ha, c, hc, d, hd, hadd.symm,
        by linarith, by linarith, hab'.symm, hbc, hbd, hac, had', hcd⟩
    · rw [abs_of_nonpos (le_of_not_ge hdpos)] at had
      exact ⟨c, hc, d, hd, b, hb, a, ha, by simpa [add_comm] using hadd,
        by linarith, by linarith, hcd, hbc.symm, hac.symm, hbd.symm, had'.symm, hab'.symm⟩

theorem exists_long_forcing_parallelogram {G : Type*} [AddCommGroup G] [DecidableEq G]
    (time : G →+ ℝ) (Q short : Finset G) {m : ℝ} (hm : 0 ≤ m)
    (hshort : ∀ a ∈ Q, ∀ b ∈ Q, |time b - time a| ≤ m → b - a ∈ short)
    (henergy : (Q + Q).card * (2 * Q.card ^ 2 * (short.card + 1)) < Q.card ^ 4) :
    ∃ x₀ ∈ Q, ∃ x₁ ∈ Q, ∃ x₂ ∈ Q, ∃ x₃ ∈ Q,
      x₀ + x₃ = x₁ + x₂ ∧ m < time x₁ - time x₀ ∧ m < time x₂ - time x₀ ∧
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  classical
  let all := ((Q ×ˢ Q) ×ˢ Q ×ˢ Q).filter
    (fun u => u.1.1 + u.2.1 = u.1.2 + u.2.2)
  have all_mem {u : (G × G) × G × G} (hu : u ∈ all) :
      u.1.1 ∈ Q ∧ u.1.2 ∈ Q ∧ u.2.1 ∈ Q ∧ u.2.2 ∈ Q ∧
        u.1.1 + u.2.1 = u.1.2 + u.2.2 := by
    simpa [all, and_assoc] using hu
  let bad₁ := all.filter (fun u => |time u.1.2 - time u.1.1| ≤ m)
  let bad₂ := all.filter (fun u => |time u.2.2 - time u.1.1| ≤ m)
  let bad₃ := all.filter (fun u => u.1.1 = u.2.1)
  let bad₄ := all.filter (fun u => u.1.2 = u.2.2)
  have hb₁ : bad₁.card ≤ Q.card ^ 2 * short.card := by
    rw [pow_two, ← Finset.card_product, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun u => ((u.1.1, u.2.2), u.1.2 - u.1.1))
    · intro u hu
      obtain ⟨h, he⟩ := Finset.mem_filter.mp hu
      obtain ⟨h₀, h₁, h₂, h₃, _⟩ := all_mem h
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h₀, h₃⟩, hshort _ h₀ _ h₁ he⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ hu ⟨⟨a', b'⟩, c', d'⟩ hv e
      obtain ⟨_, _, _, _, h⟩ := all_mem (Finset.mem_filter.mp hu).1
      obtain ⟨_, _, _, _, h'⟩ := all_mem (Finset.mem_filter.mp hv).1
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, eb⟩ := e
      have eb' := sub_left_inj.mp eb
      subst b'
      have ec : c = c' := add_left_cancel (h.trans h'.symm)
      rw [ec]
  have hb₂ : bad₂.card ≤ Q.card ^ 2 * short.card := by
    rw [pow_two, ← Finset.card_product, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun u => ((u.1.1, u.1.2), u.2.2 - u.1.1))
    · intro u hu
      obtain ⟨h, he⟩ := Finset.mem_filter.mp hu
      obtain ⟨h₀, h₁, h₂, h₃, _⟩ := all_mem h
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h₀, h₁⟩, hshort _ h₀ _ h₃ he⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ hu ⟨⟨a', b'⟩, c', d'⟩ hv e
      obtain ⟨_, _, _, _, h⟩ := all_mem (Finset.mem_filter.mp hu).1
      obtain ⟨_, _, _, _, h'⟩ := all_mem (Finset.mem_filter.mp hv).1
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, ed⟩ := e
      have ed' := sub_left_inj.mp ed
      subst d'
      have ec : c = c' := add_left_cancel (h.trans h'.symm)
      rw [ec]
  have hb₃ : bad₃.card ≤ Q.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun u => u.1)
    · intro u hu
      obtain ⟨h₀, h₁, _, _, _⟩ := all_mem (Finset.mem_filter.mp hu).1
      exact Finset.mem_product.mpr ⟨h₀, h₁⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ hu ⟨⟨a', b'⟩, c', d'⟩ hv e
      obtain ⟨hu', hac⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv', hac'⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, _, _, _, h⟩ := all_mem hu'
      obtain ⟨_, _, _, _, h'⟩ := all_mem hv'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have ec : c = c' := hac.symm.trans hac'
      have ed : d = d' := add_left_cancel (h.symm.trans ((congrArg (a + ·) ec).trans h'))
      rw [ec, ed]
  have hb₄ : bad₄.card ≤ Q.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun u => u.1)
    · intro u hu
      obtain ⟨h₀, h₁, _, _, _⟩ := all_mem (Finset.mem_filter.mp hu).1
      exact Finset.mem_product.mpr ⟨h₀, h₁⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ hu ⟨⟨a', b'⟩, c', d'⟩ hv e
      obtain ⟨hu', hbd⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv', hbd'⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, _, _, _, h⟩ := all_mem hu'
      obtain ⟨_, _, _, _, h'⟩ := all_mem hv'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have ed : d = d' := hbd.symm.trans hbd'
      have ec : c = c' := add_left_cancel (h.trans ((congrArg (b + ·) ed).trans h'.symm))
      rw [ec, ed]
  have hbad : (bad₁ ∪ bad₂ ∪ bad₃ ∪ bad₄).card ≤ 2 * Q.card ^ 2 * (short.card + 1) := by
    calc
      _ ≤ (bad₁ ∪ bad₂ ∪ bad₃).card + bad₄.card := Finset.card_union_le _ _
      _ ≤ ((bad₁ ∪ bad₂).card + bad₃.card) + bad₄.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((bad₁.card + bad₂.card) + bad₃.card) + bad₄.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ ((Q.card ^ 2 * short.card + Q.card ^ 2 * short.card) + Q.card ^ 2) + Q.card ^ 2 :=
        (add_le_add) (add_le_add (add_le_add hb₁ hb₂) hb₃) hb₄
      _ = _ := by ring
  have hcount := (Nat.mul_le_mul_left (Q + Q).card hbad).trans_lt henergy
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h, hnot⟩ :=
    exists_parallelogram_outside_bad Q _ hcount
  have hall : ((a, b), c, d) ∈ all := by simp [all, ha, hb, hc, hd, h]
  have hn : ((a, b), c, d) ∉ bad₁ ∧ ((a, b), c, d) ∉ bad₂ ∧
      ((a, b), c, d) ∉ bad₃ ∧ ((a, b), c, d) ∉ bad₄ := by
    simpa [Finset.mem_union, not_or, and_assoc] using hnot
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
  have ht₁ : m < |time b - time a| := by simpa [bad₁, hall] using h₁
  have ht₂ : m < |time d - time a| := by simpa [bad₂, hall] using h₂
  have hac : a ≠ c := by simpa [bad₃, hall] using h₃
  have hbd : b ≠ d := by simpa [bad₄, hall] using h₄
  have hab : a ≠ b := by
    rintro rfl
    exact ht₁.not_ge (by simpa using hm)
  have had : a ≠ d := by
    rintro rfl
    exact ht₂.not_ge (by simpa using hm)
  have hbc : b ≠ c := by
    rintro rfl
    apply had
    apply add_right_cancel (b := b)
    simpa [add_comm] using h
  have hcd : c ≠ d := by
    rintro rfl
    exact hab (add_right_cancel h)
  exact orient_forcing_parallelogram time Q ha hb hc hd h ht₁ ht₂ hab hac had hbc hbd hcd

theorem exists_same_profile_long_forcing_parallelogram
    {G profileType : Type*} [AddCommGroup G] [DecidableEq G] [Fintype profileType]
    [Nonempty profileType] (time : G →+ ℝ) (profile : G → profileType) (A short : Finset G)
    {m : ℝ} (hm : 0 ≤ m) {n : ℕ} (hn : 0 < n)
    (hpopulation : Fintype.card profileType * n ≤ A.card)
    (hshort : ∀ a ∈ A, ∀ b ∈ A, |time b - time a| ≤ m → b - a ∈ short)
    (henergy : (A + A).card * (2 * (short.card + 1)) < n ^ 2) :
    ∃ x₀ ∈ A, ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
      x₀ + x₃ = x₁ + x₂ ∧ m < time x₁ - time x₀ ∧ m < time x₂ - time x₀ ∧
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      profile x₀ = profile x₁ ∧ profile x₀ = profile x₂ ∧ profile x₀ = profile x₃ := by
  classical
  obtain ⟨color, -, hcolor⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := A) (f := profile) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by simpa using hpopulation)
  let Q := A.filter fun a => profile a = color
  have hQ : n ≤ Q.card := hcolor
  have hQsub : Q ⊆ A := Finset.filter_subset _ _
  have hsum : (Q + Q).card ≤ (A + A).card := Finset.card_le_card (Finset.add_subset_add hQsub hQsub)
  have hpower : n ^ 2 ≤ Q.card ^ 2 := by gcongr
  have hsmall : (Q + Q).card * (2 * (short.card + 1)) < Q.card ^ 2 :=
    ((Nat.mul_le_mul_right _ hsum).trans_lt henergy).trans_le hpower
  have hpositive : 0 < Q.card ^ 2 := pow_pos (hn.trans_le hQ) _
  have hbig : (Q + Q).card * (2 * Q.card ^ 2 * (short.card + 1)) < Q.card ^ 4 := by
    calc
      _ = ((Q + Q).card * (2 * (short.card + 1))) * Q.card ^ 2 := by ring
      _ < Q.card ^ 2 * Q.card ^ 2 := Nat.mul_lt_mul_of_pos_right hsmall hpositive
      _ = _ := by ring
  obtain ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, hadd, ht₁, ht₂, hx₁, hx₂, hx₃, h₁₂, h₁₃, h₂₃⟩ :=
    exists_long_forcing_parallelogram time Q short hm
      (fun a ha b hb => hshort a (hQsub ha) b (hQsub hb)) hbig
  obtain ⟨ha₀, hc₀⟩ := Finset.mem_filter.mp h₀
  obtain ⟨ha₁, hc₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨ha₂, hc₂⟩ := Finset.mem_filter.mp h₂
  obtain ⟨ha₃, hc₃⟩ := Finset.mem_filter.mp h₃
  exact ⟨x₀, ha₀, x₁, ha₁, x₂, ha₂, x₃, ha₃, hadd, ht₁, ht₂, hx₁, hx₂, hx₃, h₁₂, h₁₃, h₂₃,
    hc₀.trans hc₁.symm, hc₀.trans hc₂.symm, hc₀.trans hc₃.symm⟩

end Erdos269Proof

end

/- Inlined local module ForcingSamplePopulation. -/
section



/-! Finite population bounds after deleting only the actual labeled supports. -/

namespace Erdos269Proof

open scoped Pointwise

theorem exists_surviving_forcing_cell {G Label Cell : Type*}
    [DecidableEq G] [DecidableEq Cell] [Fintype Cell] [Nonempty Cell]
    (favorable : Finset G) (actualLabels : Finset Label) (excluded : Label → Finset G)
    (cell : G → Cell) {n : ℕ}
    (hpop : Fintype.card Cell * n + ∑ l ∈ actualLabels, (excluded l).card ≤ favorable.card) :
    ∃ c : Cell, n ≤ ((favorable \ actualLabels.biUnion excluded).filter (fun x => cell x = c)).card := by
  classical
  let bad := actualLabels.biUnion excluded
  let surviving := favorable \ bad
  have hbad : bad.card ≤ ∑ l ∈ actualLabels, (excluded l).card := Finset.card_biUnion_le
  have hcard : surviving.card + (favorable ∩ bad).card = favorable.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hinter : (favorable ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
  have hsurv : Fintype.card Cell * n ≤ surviving.card := by omega
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := surviving) (f := cell) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by simpa using hsurv)
  exact ⟨c, hc⟩

theorem forcing_cell_geometry_of_containing_boxes {G V : Type*}
    [AddCommGroup G] [DecidableEq G] [SeminormedAddCommGroup V]
    (time : G →+ ℝ) (phase : G →+ V) (cell doubled short : Finset G)
    {t T ρ m : ℝ} {y : V}
    (hcell : ∀ x ∈ cell, |time x - t| ≤ T ∧ ‖phase x - y‖ ≤ ρ)
    (hdoubled : ∀ x, |time x - 2 * t| ≤ 2 * T → ‖phase x - (y + y)‖ ≤ 2 * ρ → x ∈ doubled)
    (hshort : ∀ x, |time x| ≤ m → ‖phase x‖ ≤ 2 * ρ → x ∈ short) :
    (cell + cell).card ≤ doubled.card ∧
      ∀ x ∈ cell, ∀ y ∈ cell, |time y - time x| ≤ m → y - x ∈ short := by
  refine ⟨Finset.card_le_card ?_, ?_⟩
  · intro z hz
    obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := Finset.mem_add.mp hz
    apply hdoubled
    · rw [map_add, show time x₁ + time x₂ - 2 * t = (time x₁ - t) + (time x₂ - t) by ring]
      exact (abs_add_le _ _).trans (by linarith [(hcell _ h₁).1, (hcell _ h₂).1])
    · rw [map_add, show phase x₁ + phase x₂ - (y + y) =
        (phase x₁ - y) + (phase x₂ - y) by abel]
      exact (norm_add_le _ _).trans (by linarith [(hcell _ h₁).2, (hcell _ h₂).2])
  · intro x₁ h₁ x₂ h₂ ht
    apply hshort
    · simpa using ht
    · rw [map_sub, show phase x₂ - phase x₁ = (phase x₂ - y) - (phase x₁ - y) by abel]
      exact (norm_sub_le _ _).trans (by linarith [(hcell _ h₁).2, (hcell _ h₂).2])

end Erdos269Proof

end
