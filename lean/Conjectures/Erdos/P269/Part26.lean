import Conjectures.Erdos.P269.Part25
noncomputable section
/- Inlined local module MainFilterInitialRootArithmetic. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Initial crossing arithmetic in the exact integer-fiber chart type. -/
namespace Erdos269Proof

open scoped BigOperators

theorem sourceRootStageGate_raw_value_on_fiber {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)} {k : ℕ}
    (sectionMap : p.range →ₗ[ℤ] L) (hsection : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : (Z × ℤ) →ₗ[ℤ] ℝ) {D : ℤ} (hD0 : D ≠ 0)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) (boundary : GateBoundary)
    (x : X) (h m : ℤ) (c : Fin k → ℤ) (hm : ((x,h),m) ∈ p.range) :
    let parameter : p.range := ⟨((x,h),m),hm⟩
    let lift := ((integerFiberCoordinates p.rangeRestrict sectionMap hsection parameter basis).symm c : L)
    let gate := sourceRootStageGate sectionMap basis raw D hD boundary
    sourceRowValue gate.row gate.base gate.own gate.scale x c h m = raw (lift : Z × ℤ) := by
  let fit := sourceRootSectionRow sectionMap raw D hD
  let parameter : p.range := ⟨((x,h),m),hm⟩
  have hparam : ((x,h),m) =
      ((x,0),0) + h • ((0,1),(0 : ℤ)) + m • ((0,0),(1 : ℤ)) := by
    simp [Prod.smul_mk]
  have hfit := congrArg fit hparam
  rw [map_add, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hfit
  have hsectionValue := sourceRootSectionRow_exact sectionMap raw hD0 hD parameter
  change fit ((x,h),m) = raw (sectionMap parameter : Z × ℤ) at hsectionValue
  dsimp only
  rw [integerFiberCoordinates_inverse]
  let pull := raw.comp L.subtype
  change _ = pull (sectionMap parameter + ∑ j, c j • (basis j : L))
  rw [map_add, map_sum]
  simp only [sourceRootStageGate, sourceRowValue, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, map_zsmul, zsmul_eq_mul, pull, LinearMap.comp_apply,
    Submodule.subtype_apply]
  change _ - -fit ((x,0),0) - -fit ((0,1),0) * (h : ℝ) -
    -fit ((0,0),1) * (m : ℝ) = raw (sectionMap parameter : Z × ℤ) + _
  rw [← hsectionValue, hfit]
  simp only [mul_comm (raw _)]
  ring

theorem sourceRootStageChart_mem_fiber {X Z ρ : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} (p : L →ₗ[ℤ] ((X × ℤ) × ℤ))
    (sectionMap : p.range →ₗ[ℤ] L) (hsection : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : ρ → (Z × ℤ) →ₗ[ℤ] ℝ) (boundary : ρ → GateBoundary)
    (labels : List ρ) (clip : Finset L) (D : ℤ)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (x : X) (h m : ℤ) (c : Fin k → ℤ) (hm : ((x,h),m) ∈ p.range) :
    c ∈ (sourceRootStageChart p sectionMap hsection basis raw boundary labels clip D hD).points x h m ↔
      ((integerFiberCoordinates p.rangeRestrict sectionMap hsection ⟨((x,h),m),hm⟩ basis).symm c : L) ∈ clip := by
  classical
  let e := integerFiberCoordinates p.rangeRestrict sectionMap hsection
    (⟨((x,h),m),hm⟩ : p.range) basis
  simp only [sourceRootStageChart, dite_eq_left hm]
  change c ∈ Finset.map e.toEmbedding _ ↔ (e.symm c : L) ∈ clip
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z,hz,hzc⟩
    have heq : z = e.symm c := e.injective (hzc.trans (e.apply_symm_apply c).symm)
    rw [← heq]
    exact Finset.mem_subtype.mp hz
  · intro hz
    exact ⟨e.symm c, Finset.mem_subtype.mpr hz, e.apply_symm_apply c⟩

theorem sourceRootAugmentProjection_fiber_tuple {J X : Type*} [AddCommGroup X]
    {L : Submodule ℤ ((((J → ℤ) × ℤ) × X) × ℤ)}
    (own : X →ₗ[ℤ] ℤ) (a : L) (x : X) (h m : ℤ)
    (ha : sourceRootAugmentProjection L (sourceRootOwnProjection own) a = ((x,h),m)) :
    let z := (a : ((((J → ℤ) × ℤ) × X) × ℤ)).1.1.1
    (a : ((((J → ℤ) × ℤ) × X) × ℤ)) = (((z,own x + h),x),m) := by
  rcases a with ⟨⟨⟨⟨z,n⟩,y⟩,m'⟩,_⟩
  change ((y,n - own y),m') = ((x,h),m) at ha
  have hx := congrArg (fun v : (X × ℤ) × ℤ => v.1.1) ha
  have hn := congrArg (fun v : (X × ℤ) × ℤ => v.1.2) ha
  have hm := congrArg Prod.snd ha
  change y = x at hx
  change n - own y = h at hn
  change m' = m at hm
  subst y
  subst m'
  have hn' : n = own x + h := by omega
  simp only [hn']

theorem mainInitialRoot_crossing_log_gate {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    (logs : ι → ℝ) (i : ι)
    {L : Submodule ℤ (((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ)}
    (own : X →ₗ[ℤ] ℤ)
    {k : ℕ} (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L
      (sourceRootOwnProjection own)).rangeRestrict.ker)
    (box : {j : ι // j ≠ i} → MainFilterAxis)
    (d : {j : ι // j ≠ i} → ℤ) (e f D : ℤ)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    (label : SourceRootCrossingRow {j : ι // j ≠ i})
    (hlabel : label = .logLower ∨ label = .logUpper) :
    let code := fun (a : ((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ) =>
      mainRootCrossingLogValue logs i d a.1.1.1 e f a.1.1.2 a.2 label
    (sourceRootStageLogData sectionMap basis code D hD (sourceRootCrossingBoundary box label)).gate logs =
      sourceRootStageGate sectionMap basis
        (sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X label)
        D hD (sourceRootCrossingBoundary box label) := by
  dsimp only
  apply sourceRootStageLogData_gate
  intro a
  rcases a with ⟨⟨⟨z,n⟩,x⟩,m⟩
  have h := mainRootCrossingRaw_value logs i box d z e f n m x label
  rcases hlabel with rfl | rfl <;>
    simpa only [mainRootCrossingAxisValue, Int.cast_zero, zero_add] using h

theorem sourceRootStageLogData_common_height {X Z P : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (code : (Z × ℤ) → P → ℤ) {D : ℤ} (hD0 : 0 < D)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) (tag : GateBoundary)
    (x : X) {B : ℝ}
    (hbasis : ∀ t j, |(code ((basis j : L) : Z × ℤ) t : ℝ)| ≤ B)
    (hsection : ∀ v ∈ [((x,0), (0 : ℤ)), (((0 : X),1),0), (((0 : X),0),1)],
      ∀ t, |(code (sectionMap ⟨D • v,hD v⟩ : Z × ℤ) t : ℝ)| ≤ B) :
    let data := sourceRootStageLogData sectionMap basis code D hD tag
    (∀ t j, |(data.row t j : ℝ)| ≤ B) ∧
    ∀ t, (|(data.base x t : ℝ)| ≤ B ∧ (((data.base x t).den : ℤ) ∣ D)) ∧
      (|(data.own t : ℝ)| ≤ B ∧ (((data.own t).den : ℤ) ∣ D)) ∧
      (|(data.scale t : ℝ)| ≤ B ∧ (((data.scale t).den : ℤ) ∣ D)) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hDreal : 0 < (D : ℝ) := zero_lt_one.trans_le hD1
  have hdivide (n : ℤ) (hn : |(n : ℝ)| ≤ B) :
      let q : ℚ := -((n : ℚ) / (D : ℚ))
      |(q : ℝ)| ≤ B ∧ ((q.den : ℤ) ∣ D) := by
    dsimp only
    constructor
    · rw [Rat.cast_neg, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_neg, abs_div,
        abs_of_pos hDreal]
      exact (div_le_self (abs_nonneg _) hD1).trans hn
    · rw [show -((n : ℚ) / (D : ℚ)) = Rat.divInt (-n) D by rw [Rat.divInt_eq_div, Int.cast_neg, neg_div]]
      exact Rat.den_dvd _ _
  dsimp only [sourceRootStageLogData, Pi.neg_apply]
  exact ⟨hbasis, fun t => ⟨hdivide _ (hsection ((x,0),0) (by simp) t),
    hdivide _ (hsection ((0,1),0) (by simp) t), hdivide _ (hsection ((0,0),1) (by simp) t)⟩⟩






end Erdos269Proof

end

/- Inlined local module SourceRootHorizontal. -/
section



/-! The horizontal subgroup used in the root period bound. -/

namespace Erdos269Proof

open MeasureTheory

theorem sourceRoot_dense_horizontal_index {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (Γ M : Submodule ℤ F) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hsub : M ≤ Γ) {B : Set F} (hconvex : Convex ℝ B) (hzero : (0 : F) ∈ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (points : Finset M) (hpoints : ∀ x ∈ points, (x : F) ∈ B)
    (hspan : Submodule.span ℝ ((fun x : M => (x : F)) '' (points : Set M)) = ⊤)
    {A : ℝ} (hA : 0 < A) (hV : 0 < volume.real B)
    (hdense : volume.real B / (A * ZLattice.covolume Γ) ≤ points.card) :
    (M.toAddSubgroup.relIndex Γ.toAddSubgroup : ℝ) ≤
      (2 + Module.finrank ℝ F : ℝ) ^ Module.finrank ℝ F * A := by
  let : DiscreteTopology M := discrete_sublattice M Γ hsub
  let : IsZLattice ℝ M := ⟨witness_lattice_spans M
    (by rintro _ ⟨x, _, rfl⟩; exact x.property) hspan⟩
  have hBodySpan : Submodule.span ℝ (B ∩ (M : Set F)) = ⊤ := by
    apply top_le_iff.mp
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hpoints x hx, x.property⟩
  have hcount := intrinsic_lattice_count_spanning_body M hconvex hzero hsym
    hbounded hBodySpan points hpoints
  apply dense_projection_index_bound M Γ hsub hV (by positivity) hA hdense
  simpa only [mul_div_assoc] using hcount

theorem sourceRoot_horizontal_group_index {F : Type*} [AddCommGroup F]
    (Γ : Submodule ℤ F) (H : Submodule ℤ (Γ × ℤ)) :
    let U := H.comap (LinearMap.inl ℤ Γ ℤ)
    let M := U.map Γ.subtype
    M.toAddSubgroup.relIndex Γ.toAddSubgroup = U.toAddSubgroup.index := by
  dsimp only
  let U := H.comap (LinearMap.inl ℤ Γ ℤ)
  let Γcast : Γ →+ F := Γ.subtype.toAddMonoidHom
  have heq : (⊤ : AddSubgroup Γ).map Γcast = Γ.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  change (U.toAddSubgroup.map Γcast).relIndex Γ.toAddSubgroup = _
  rw [← heq, AddSubgroup.relIndex_map_map_of_injective _ _ Γ.injective_subtype,
    AddSubgroup.relIndex_top_right]

end Erdos269Proof

end

/- Inlined local module MainFilterInitialRootClipped. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Preserve the actual root count in the homogeneous ambient used by clipped recursion. -/
namespace Erdos269Proof

open scoped BigOperators

theorem sourceRootStageChart_explicit_ambient {X Z ρ τ : Type*}
    [AddCommGroup X] [AddCommGroup Z] {L : Submodule ℤ (Z × ℤ)} {k : ℕ}
    (p : L →ₗ[ℤ] ((X × ℤ) × ℤ))
    (sectionMap : p.range →ₗ[ℤ] L) (hsection : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : ρ → (Z × ℤ) →ₗ[ℤ] ℝ) (tag : ρ → GateBoundary) (labels : List ρ)
    (clipRaw : τ → (Z × ℤ) →ₗ[ℤ] ℝ) (clipTag : τ → GateBoundary) (clipLabels : List τ)
    (clip : Finset L) {D : ℤ} (hD0 : D ≠ 0)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (low high : Fin k → ℤ) (x : X) (h m : ℤ)
    (hcap : ∀ a : L, p a = ((x,h),m) →
      (a ∈ clip ↔ ∀ l ∈ clipLabels, upperCondition (clipTag l) 0 (clipRaw l (a : Z × ℤ))))
    (hbox : (sourceRootStageChart p sectionMap hsection basis raw tag labels clip D hD).points x h m ⊆
      sourceStageIntegerBox low high m) :
    let chart := sourceRootStageChart p sectionMap hsection basis raw tag labels clip D hD
    let cap := clipLabels.map fun l => sourceRootStageGate sectionMap basis (clipRaw l) D hD (clipTag l)
    let next : SourceStageRawChart X k := ⟨chart.gates ++ cap, chart.masks,
      fun _ _ m => sourceStageIntegerBox low high m⟩
    next.count x h m = chart.count x h m ∧
      ∀ z, z ∈ next.points x h m ↔ ∀ g ∈ sourceStageBoxGates low high, g.holds x z h m := by
  classical
  dsimp only
  let chart := sourceRootStageChart p sectionMap hsection basis raw tag labels clip D hD
  let cap := clipLabels.map fun l => sourceRootStageGate sectionMap basis (clipRaw l) D hD (clipTag l)
  refine ⟨?_, fun z => (sourceStage_box_gates_hold low high z x h m).symm⟩
  by_cases hm : ((x,h),m) ∈ p.range
  · symm
    apply chart.explicit_clip_count
    intro c
    let v : p.range := ⟨((x,h),m),hm⟩
    let e := integerFiberCoordinates p.rangeRestrict sectionMap hsection v basis
    let a : L := (e.symm c : L)
    have ha : p a = ((x,h),m) := congrArg Subtype.val (e.symm c).property
    have hmem : c ∈ chart.points x h m ↔ a ∈ clip :=
      sourceRootStageChart_mem_fiber p sectionMap hsection basis raw tag labels clip D hD x h m c hm
    have hholds : a ∈ clip ↔ ∀ g ∈ cap, g.holds x c h m := by
      rw [hcap a ha]
      simp only [cap, List.forall_mem_map]
      apply forall_congr'
      intro l
      apply forall_congr'
      intro _
      have he := sourceRootStageGate_raw_value_on_fiber sectionMap hsection basis (clipRaw l) hD0 hD
        (clipTag l) x h m c hm
      dsimp only at he
      exact (congrArg (upperCondition (clipTag l) 0) he).symm.to_iff
    exact ⟨fun hc => ⟨hbox hc, hholds.mp (hmem.mp hc)⟩, fun hc => hmem.mpr (hholds.mpr hc.2)⟩
  · have hmask : sourceStageMaskValue chart.masks x h m = 0 := by
      simp only [chart, sourceRootStageChart, sourceStageMaskValue, List.forall_mem_singleton,
        predicateBit, ite_eq_right hm]
    change SourceStageRawChart.count ⟨chart.gates ++ cap, chart.masks,
      fun _ _ m => sourceStageIntegerBox low high m⟩ x h m = chart.count x h m
    simp only [SourceStageRawChart.count, hmask, zero_mul]

theorem sourceRootStageChart_range_mask_period {X Z ρ : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} (p : L →ₗ[ℤ] ((X × ℤ) × ℤ))
    (sectionMap : p.range →ₗ[ℤ] L) (hsection : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : ρ → (Z × ℤ) →ₗ[ℤ] ℝ) (tag : ρ → GateBoundary) (labels : List ρ)
    (clip : Finset L) (D : ℤ) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    {Q : ℕ} (hQ : (((0 : X), (Q : ℤ)), (0 : ℤ)) ∈ p.range) :
    (sourceRootStageChart p sectionMap hsection basis raw tag labels clip D hD).masks.HasOwnPeriod Q := by
  intro g hg x h m d hd
  simp only [sourceRootStageChart, List.mem_singleton] at hg
  subst g
  obtain ⟨e,rfl⟩ := hd
  have hshift : (((0 : X),(Q : ℤ) * e),(0 : ℤ)) ∈ p.range := by
    rw [mul_comm (Q : ℤ) e]
    simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id] using p.range.smul_mem e hQ
  have heq : ((x,h + (Q : ℤ) * e),m) = ((x,h),m) + (((0 : X),(Q : ℤ) * e),(0 : ℤ)) := by simp
  change ((x,h + (Q : ℤ) * e),m) ∈ p.range ↔ ((x,h),m) ∈ p.range
  rw [heq]
  constructor
  · intro ha
    simpa only [add_sub_cancel_right] using p.range.sub_mem ha hshift
  · intro ha
    exact p.range.add_mem ha hshift

theorem sourceRootStageGate_lattice_linear_base {F Z J : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [AddCommGroup Z] [Fintype J]
    (Γ : Submodule ℤ F) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (b : Module.Basis J ℤ Γ)
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} {p : L →ₗ[ℤ] ((Γ × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (raw : (Z × ℤ) →ₗ[ℤ] ℝ) (D : ℤ) (hD : ∀ v : (Γ × ℤ) × ℤ, D • v ∈ p.range)
    (boundary : GateBoundary) :
    (sourceRootStageGate sectionMap basis raw D hD boundary).HasLinearBase (fun x : Γ => (x : F)) := by
  let embed := (LinearMap.inl ℤ (Γ × ℤ) ℤ).comp (LinearMap.inl ℤ Γ ℤ)
  let u := -(sourceRootSectionRow sectionMap raw D hD).comp embed
  let bR := b.ofZLatticeBasis ℝ Γ
  let A := bR.constr ℝ (fun j => u (b j))
  have hlinear : u = (A.restrictScalars ℤ).comp Γ.subtype := by
    apply b.ext
    intro j
    change u (b j) = A ((b j : Γ) : F)
    rw [← b.ofZLatticeBasis_apply ℝ Γ j]
    exact (bR.constr_basis ℝ (fun j => u (b j)) j).symm
  exact ⟨A, fun x => LinearMap.congr_fun hlinear x⟩





end Erdos269Proof

end

/- Inlined local module SourceRootInitialClip. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A uniform homogeneous clip for the augmented original crossing fibers. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def sourceRootOriginalCapRow {J X : Type*} [AddCommGroup X] (B : ℤ)
    (tag : J × Bool) : ((((J → ℤ) × ℤ) × X) × ℤ) →ₗ[ℤ] ℝ := by
  let src := (LinearMap.fst ℤ (J → ℤ) ℤ).comp
    ((LinearMap.fst ℤ ((J → ℤ) × ℤ) X).comp (LinearMap.fst ℤ (((J → ℤ) × ℤ) × X) ℤ))
  let z := ((LinearMap.proj tag.1).comp src).smulRight
    (if tag.2 then (1 : ℝ) else -1)
  let m := (LinearMap.snd ℤ (((J → ℤ) × ℤ) × X) ℤ).smulRight (B : ℝ)
  exact z - m

theorem sourceRootOriginalCapRow_holds {J X : Type*} [Fintype J] [AddCommGroup X]
    (B : ℤ) (z : J → ℤ) (n : ℤ) (x : X) (m : ℤ) :
    (∀ l : J × Bool, upperCondition .weak 0 (sourceRootOriginalCapRow B l (((z,n),x),m))) ↔
      ∀ j, |z j| ≤ B * m := by
  have hpos (j : J) : upperCondition .weak 0
      (sourceRootOriginalCapRow B (j,true) (((z,n),x),m)) ↔ z j ≤ B * m := by
    simp only [upperCondition, sourceRootOriginalCapRow, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      zsmul_eq_mul, if_true, mul_one, sub_nonpos]
    exact_mod_cast (show (z j ≤ m * B) ↔ z j ≤ B * m by rw [mul_comm m B])
  have hneg (j : J) : upperCondition .weak 0
      (sourceRootOriginalCapRow B (j,false) (((z,n),x),m)) ↔ -(B * m) ≤ z j := by
    simp only [upperCondition, sourceRootOriginalCapRow, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      zsmul_eq_mul, Bool.false_eq_true, if_false, mul_neg, mul_one, sub_nonpos]
    exact_mod_cast (show (-z j ≤ m * B) ↔ -(B * m) ≤ z j by rw [neg_le, mul_comm m B])
  constructor
  · intro h j
    exact abs_le.mpr ⟨(hneg j).mp (h (j,false)), (hpos j).mp (h (j,true))⟩
  · intro h l
    rcases l with ⟨j,b⟩
    cases b
    · exact (hneg j).mpr (abs_le.mp (h j)).1
    · exact (hpos j).mpr (abs_le.mp (h j)).2

theorem sourceRoot_uniform_homogeneous_clip {J X : Type*} [Fintype J] [AddCommGroup X]
    (L : Submodule ℤ ((((J → ℤ) × ℤ) × X) × ℤ)) (own : X →ₗ[ℤ] ℤ)
    (bases : Finset X) (labels : Finset (ℤ × ℤ)) {B Mcap : ℤ}
    (hB : 0 ≤ B) (hlabels : ∀ a ∈ labels, 0 ≤ a.2 ∧ a.2 ≤ Mcap) :
    ∃ clip : Finset L,
      ∀ x ∈ bases, ∀ a ∈ labels, ∀ v : L,
      sourceRootAugmentProjection L (sourceRootOwnProjection own) v = ((x,a.1),a.2) →
      (v ∈ clip ↔ ∀ j, |(v : ((((J → ℤ) × ℤ) × X) × ℤ)).1.1.1 j| ≤ B * a.2) := by
  classical
  let box := Fintype.piFinset (fun _ : J => Finset.Icc (-(B * Mcap)) (B * Mcap))
  let encode (w : X × ((ℤ × ℤ) × (J → ℤ))) : ((((J → ℤ) × ℤ) × X) × ℤ) :=
    (((w.2.2, own w.1 + w.2.1.1), w.1), w.2.1.2)
  let candidates := (bases ×ˢ (labels ×ˢ box)).image encode
  let cap : ((((J → ℤ) × ℤ) × X) × ℤ) → Prop := fun w => ∀ j, |w.1.1.1 j| ≤ B * w.2
  let clip := (candidates.filter cap).subtype (fun v => v ∈ L)
  refine ⟨clip, ?_⟩
  intro x hx a ha v hProj
  have hTuple := sourceRootAugmentProjection_fiber_tuple own v x a.1 a.2 hProj
  have hM : (v : ((((J → ℤ) × ℤ) × X) × ℤ)).2 = a.2 := congrArg Prod.snd hTuple
  simp only [clip, Finset.mem_subtype, Finset.mem_filter]
  constructor
  · intro h
    simpa only [cap, hM] using h.2
  · intro h
    refine ⟨Finset.mem_image.mpr ?_, by simpa only [cap, hM] using h⟩
    refine ⟨(x, a, (v : ((((J → ℤ) × ℤ) × X) × ℤ)).1.1.1), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨ha, Fintype.mem_piFinset.mpr ?_⟩⟩
      intro j
      have hj := (h j).trans (mul_le_mul_of_nonneg_left (hlabels a ha).2 hB)
      exact Finset.mem_Icc.mpr (abs_le.mp hj)
    · exact hTuple.symm

end Erdos269Proof

end

/- Inlined local module SourceRootInitialChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The original augmented crossing has an exact homogeneous chart for source recursion. -/
namespace Erdos269Proof

open scoped Classical

theorem sourceRoot_chart_homogeneous_box {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (bases : Finset X) (labels : Finset (ℤ × ℤ))
    (hlabels : ∀ a ∈ labels, 0 < a.2) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ x ∈ bases, ∀ a ∈ labels,
      chart.points x a.1 a.2 ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) a.2 := by
  classical
  let samples := (bases ×ˢ labels).biUnion (fun w => chart.points w.1 w.2.1 w.2.2)
  let B := ∑ z ∈ samples, ∑ j, |z j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  refine ⟨B, hB, ?_⟩
  intro x hx a ha z hz
  have hzS : z ∈ samples :=
    Finset.mem_biUnion.mpr ⟨(x,a), Finset.mem_product.mpr ⟨hx,ha⟩, hz⟩
  apply (mem_sourceStageIntegerBox _ _ _ _).mpr
  intro j
  have hJ := (Finset.single_le_sum (fun l _ => abs_nonneg (z l)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun w _ => Finset.sum_nonneg (fun l _ => abs_nonneg (w l))) hzS)
  have hm : 1 ≤ a.2 := by have := hlabels a ha; omega
  have hcap : |z j| ≤ a.2 * B :=
    hJ.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hB)
  have hf := abs_le.mp hcap
  simpa only [mul_neg] using hf

noncomputable def sourceRootOriginalRows (J : Type*) [Fintype J] : List (SourceRootCrossingRow J) :=
  [.logLower, .logUpper] ++ (Finset.univ.toList.map SourceRootCrossingRow.axisLower) ++
    (Finset.univ.toList.map SourceRootCrossingRow.axisUpper)

theorem sourceRootOriginalRows_mem {J : Type*} [Fintype J] (a : SourceRootCrossingRow J) :
    a ∈ sourceRootOriginalRows J := by cases a <;> simp [sourceRootOriginalRows]

noncomputable def sourceRootInitialGates {X J : Type*} [AddCommGroup X] [Fintype J]
    {L : Submodule ℤ ((((J → ℤ) × ℤ) × X) × ℤ)} (own : X →ₗ[ℤ] ℤ)
    {k : ℕ} (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L
      (sourceRootOwnProjection own)).rangeRestrict.ker)
    (period : J → ℝ) (box : J → MainFilterAxis) (ownPeriod θ : ℝ) (d : J → ℤ) (e B D : ℤ)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range) :
    List (SourceStageGate X k) := by
  classical
  exact (sourceRootOriginalRows J).map (fun l => sourceRootStageGate sectionMap basis
    (sourceRootCrossingRaw period box ownPeriod θ d e X l) D hD (sourceRootCrossingBoundary box l)) ++
      ((Finset.univ : Finset (J × Bool)).toList.map fun l =>
        sourceRootStageGate sectionMap basis (sourceRootOriginalCapRow B l) D hD .weak)


theorem sourceRoot_initial_periodic_chart_with_box {E J : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {L : Submodule ℤ ((((J → ℤ) × ℤ) × Γ) × ℤ)} (own : Γ →ₗ[ℤ] ℤ)
    {k : ℕ} (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (hsection : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.comp sectionMap =
      LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L
      (sourceRootOwnProjection own)).rangeRestrict.ker)
    {D : ℤ} (hD0 : D ≠ 0) (hD : ∀ v : (Γ × ℤ) × ℤ,
      D • v ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    {q : ℕ} (hq : 0 < q) (hqMem : (((0 : Γ),(q : ℤ)),(0 : ℤ)) ∈
      (sourceRootAugmentProjection L (sourceRootOwnProjection own (ι := J))).range)
    (period : J → ℝ) (box : J → MainFilterAxis) (ownPeriod θ : ℝ) (d : J → ℤ) (e : ℤ)
    (bases : Finset Γ) (labels : Finset (ℤ × ℤ)) (B K : ℤ)
    (clip : Finset L)
    (hclip : ∀ x ∈ bases, ∀ a ∈ labels, ∀ v : L,
      sourceRootAugmentProjection L (sourceRootOwnProjection own) v = ((x,a.1),a.2) →
      (v ∈ clip ↔ ∀ j, |(v : ((((J → ℤ) × ℤ) × Γ) × ℤ)).1.1.1 j| ≤ B * a.2))
    (hbox :
      let early := sourceRootStageChart (sourceRootAugmentProjection L (sourceRootOwnProjection own))
        sectionMap hsection basis (sourceRootCrossingRaw period box ownPeriod θ d e Γ)
        (sourceRootCrossingBoundary box) (sourceRootOriginalRows J) clip D hD
      ∀ x ∈ bases, ∀ a ∈ labels,
        early.points x a.1 a.2 ⊆ sourceStageIntegerBox (fun _ => -K) (fun _ => K) a.2)
    (hinclude : ∀ x ∈ bases, ∀ a ∈ labels,
      ∀ z ∈ mainCrossingSet period box ownPeriod θ d e a.2 (own x + a.1),
      ((((z, own x + a.1), x), a.2) ∈ L) ∧ ∀ j, |z j| ≤ B * a.2) :
    ∃ chart : SourceStageRawChart Γ k,
      chart.gates.length = 2 + 4 * Fintype.card J ∧
      chart.gates = sourceRootInitialGates own sectionMap basis period box ownPeriod θ d e B D hD ∧
      (∃ data : SourceStageContinuedData chart (fun x : Γ => (x : E)),
        data.frozen = [] ∧ data.period = q ∧ data.low = (fun _ => -K) ∧ data.high = (fun _ => K) ∧
        data.integrality = [fun x h m => ((x,h),m) ∈
          (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range]) ∧
      ∀ x ∈ bases, ∀ a ∈ labels, chart.count x a.1 a.2 =
        ((mainCrossingSet period box ownPeriod θ d e a.2 (own x + a.1)).ncard : ℤ) := by
  classical
  let p := sourceRootAugmentProjection L (sourceRootOwnProjection own)
  let raw := sourceRootCrossingRaw period box ownPeriod θ d e Γ
  let tag := sourceRootCrossingBoundary box
  let rows := sourceRootOriginalRows J
  let caps := (Finset.univ : Finset (J × Bool)).toList
  let capRaw := sourceRootOriginalCapRow (J := J) (X := Γ) B
  let capTag : J × Bool → GateBoundary := fun _ => .weak
  let early := sourceRootStageChart p sectionMap hsection basis raw tag rows clip D hD
  let appended := caps.map fun l => sourceRootStageGate sectionMap basis (capRaw l) D hD (capTag l)
  let chart : SourceStageRawChart Γ k :=
    ⟨early.gates ++ appended, early.masks, fun _ _ m => sourceStageIntegerBox (fun _ => -K) (fun _ => K) m⟩
  let : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Γ)
  let basisΓ := Module.Free.chooseBasis ℤ Γ
  have hlinear (g : SourceStageGate Γ k) (hg : g ∈ chart.gates) :
      g.HasLinearBase (fun x : Γ => (x : E)) := by
    change g ∈ rows.map (fun l => sourceRootStageGate sectionMap basis (raw l) D hD (tag l)) ++ appended at hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
      exact sourceRootStageGate_lattice_linear_base Γ basisΓ sectionMap basis (raw l) D hD (tag l)
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
      exact sourceRootStageGate_lattice_linear_base Γ basisΓ sectionMap basis (capRaw l) D hD (capTag l)
  let data : SourceStageContinuedData chart (fun x : Γ => (x : E)) :=
    ⟨fun _ => -K, fun _ => K, fun _ _ _ => rfl, hlinear, early.masks, [], rfl, q, hq,
      sourceRootStageChart_range_mask_period p sectionMap hsection basis raw tag rows clip D hD hqMem⟩
  have hgateLength : chart.gates.length = 2 + 4 * Fintype.card J := by
    change (rows.map (fun l => sourceRootStageGate sectionMap basis (raw l) D hD (tag l)) ++
      appended).length = _
    simp [rows, caps, appended, sourceRootOriginalRows, Fintype.card_prod] <;> omega
  refine ⟨chart, hgateLength, rfl, ⟨data,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  intro x hx a ha
  have heq := sourceRootStageChart_explicit_ambient p sectionMap hsection basis raw tag rows capRaw capTag caps
    clip hD0 hD (fun _ => -K) (fun _ => K) x a.1 a.2 (by
      intro v hv
      have hTuple := sourceRootAugmentProjection_fiber_tuple own v x a.1 a.2 hv
      rw [hclip x hx a ha v hv]
      simp only [caps, Finset.mem_toList, Finset.mem_univ, forall_true_left]
      rw [hTuple]
      exact (sourceRootOriginalCapRow_holds B _ _ _ _).symm) (hbox x hx a ha)
  apply heq.1.trans
  apply sourceRoot_staged_crossing_count own sectionMap hsection basis period box ownPeriod θ d e
    rows sourceRootOriginalRows_mem clip hD0 hD x a.1 a.2
  intro z hz
  obtain ⟨hmem,hboxMem⟩ := hinclude x hx a ha z hz
  let v : L := ⟨(((z,own x+a.1),x),a.2),hmem⟩
  have hP : p v = ((x,a.1),a.2) := by
    simp only [p, v, sourceRootAugmentProjection_apply, sourceRootOwnProjection_apply, add_sub_cancel_left]
  exact ⟨v,(hclip x hx a ha v hP).mpr hboxMem,rfl⟩

theorem sourceRoot_initial_periodic_chart {E J : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {L : Submodule ℤ ((((J → ℤ) × ℤ) × Γ) × ℤ)} (own : Γ →ₗ[ℤ] ℤ)
    {k : ℕ} (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (hsection : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.comp sectionMap =
      LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L
      (sourceRootOwnProjection own)).rangeRestrict.ker)
    {D : ℤ} (hD0 : D ≠ 0) (hD : ∀ v : (Γ × ℤ) × ℤ,
      D • v ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    {q : ℕ} (hq : 0 < q) (hqMem : (((0 : Γ),(q : ℤ)),(0 : ℤ)) ∈
      (sourceRootAugmentProjection L (sourceRootOwnProjection own (ι := J))).range)
    (period : J → ℝ) (box : J → MainFilterAxis) (ownPeriod θ : ℝ) (d : J → ℤ) (e : ℤ)
    (bases : Finset Γ) (labels : Finset (ℤ × ℤ)) {B MaxM : ℤ} (hB : 0 ≤ B)
    (hlabels : ∀ a ∈ labels, 0 < a.2 ∧ a.2 ≤ MaxM)
    (hinclude : ∀ x ∈ bases, ∀ a ∈ labels,
      ∀ z ∈ mainCrossingSet period box ownPeriod θ d e a.2 (own x + a.1),
      ((((z, own x + a.1), x), a.2) ∈ L) ∧ ∀ j, |z j| ≤ B * a.2) :
    ∃ chart : SourceStageRawChart Γ k,
      chart.gates.length = 2 + 4 * Fintype.card J ∧
      (∃ data : SourceStageContinuedData chart (fun x : Γ => (x : E)),
        data.frozen = [] ∧ data.period = q ∧ data.integrality = [fun x h m => ((x,h),m) ∈
          (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range]) ∧
      ∀ x ∈ bases, ∀ a ∈ labels, chart.count x a.1 a.2 =
        ((mainCrossingSet period box ownPeriod θ d e a.2 (own x + a.1)).ncard : ℤ) := by
  classical
  obtain ⟨clip,hclip⟩ := sourceRoot_uniform_homogeneous_clip L own bases labels hB
    (fun a ha => ⟨(hlabels a ha).1.le, (hlabels a ha).2⟩)
  let early := sourceRootStageChart (sourceRootAugmentProjection L (sourceRootOwnProjection own))
    sectionMap hsection basis (sourceRootCrossingRaw period box ownPeriod θ d e Γ)
    (sourceRootCrossingBoundary box) (sourceRootOriginalRows J) clip D hD
  obtain ⟨K,_,hbox⟩ := sourceRoot_chart_homogeneous_box early bases labels (fun a ha => (hlabels a ha).1)
  obtain ⟨chart,hGate,_,⟨data,hFrozen,hperiod,_,_,hMask⟩,hExact⟩ := sourceRoot_initial_periodic_chart_with_box
    Γ own sectionMap hsection basis hD0 hD hq hqMem period box ownPeriod θ d e bases labels B K
    clip hclip hbox hinclude
  exact ⟨chart,hGate,⟨data,hFrozen,hperiod,hMask⟩,hExact⟩

end Erdos269Proof

end

/- Inlined local module SourceRootInitialSection. -/
section


/-! An integral section and finite integer basis for one augmented root projection. -/
namespace Erdos269Proof

structure SourceRootInitialSection {Z P : Type*} [AddCommGroup Z] [AddCommGroup P]
    {L : Submodule ℤ Z} (projection : L →ₗ[ℤ] P) where
  rank : ℕ
  sectionMap : projection.range →ₗ[ℤ] L
  sectionRight : projection.rangeRestrict.comp sectionMap = LinearMap.id
  basis : Module.Basis (Fin rank) ℤ projection.rangeRestrict.ker

theorem sourceRoot_initial_section_exists {Z P : Type*} [AddCommGroup Z] [AddCommGroup P]
    [Module.Free ℤ Z] [Module.Finite ℤ Z] [Module.Free ℤ P] [Module.Finite ℤ P]
    (L : Submodule ℤ Z) (projection : L →ₗ[ℤ] P) :
    Nonempty (SourceRootInitialSection projection) := by
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Z)
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ P)
  obtain ⟨_, basisL⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ Z) L
  obtain ⟨_, basisP⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ P) projection.range
  let : Module.Free ℤ projection.range := Module.Free.of_basis basisP
  obtain ⟨sectionMap, hsection⟩ := integer_source_section projection.rangeRestrict
    (LinearMap.surjective_rangeRestrict projection)
  obtain ⟨rank, basis⟩ := Submodule.basisOfPid basisL projection.rangeRestrict.ker
  exact ⟨⟨rank, sectionMap, hsection, basis⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceRootFixedSlice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Actual occupied crossings at one fixed offset and multiplier determine the horizontal subgroup. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def sourceRootFixedLabelOccupied {ι X : Type*} [Fintype ι] [AddCommGroup X]
    (bases : Finset X) (own : X →ₗ[ℤ] ℤ)
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e h m : ℤ) : Finset X :=
  by classical exact bases.filter fun x => (mainCrossingSet period box ownPeriod θ d e m (own x + h)).Nonempty

theorem mem_sourceRootFixedLabelOccupied {ι X : Type*} [Fintype ι] [AddCommGroup X]
    {bases : Finset X} {own : X →ₗ[ℤ] ℤ}
    {period : ι → ℝ} {box : ι → MainFilterAxis} {ownPeriod θ : ℝ}
    {d : ι → ℤ} {e h m : ℤ} {x : X} :
    x ∈ sourceRootFixedLabelOccupied bases own period box ownPeriod θ d e h m ↔
      x ∈ bases ∧ (mainCrossingSet period box ownPeriod θ d e m (own x + h)).Nonempty := by
  classical
  exact Finset.mem_filter

theorem sourceRoot_fixed_slice_mesh_index (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
    (v : SourceStageProspectiveTube Γ time direction hdir)
    (H : Submodule ℤ (Γ × ℤ)) (points : Finset Γ) (hpoints : points ⊆ v.bases)
    (anchor : Γ) (ha : anchor ∈ v.bases)
    (horiz : ∀ x ∈ points, (x - anchor, (0 : ℤ)) ∈ H)
    {A : ℝ} (hA : 0 < A) (hdense : v.nominalPopulation / A ≤ points.card)
    (hmesh : v.ε * (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
      Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * A < 1) :
    let D := (H.comap (LinearMap.inl ℤ Γ ℤ)).toAddSubgroup.index
    (Submodule.span ℝ ((fun x : Γ => (x : E) - anchor) '' (points : Set Γ)) = ⊤) ∧
      0 < D ∧ (D : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ)^Module.finrank ℝ E * ((2 : ℝ)^Module.finrank ℝ E * A) := by
  classical
  letI : NormedSpace ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) := inferInstance
  let C := SourceStageProspectiveTube.unitBody time
  obtain ⟨hC, hball, hsym, hbounded, hmeasure⟩ :=
    sourceStage_timePhaseBody_closedBall_geometry (F := time.toLinearMap.ker)
  let e := v.coordinates
  obtain ⟨hT, hz, hs, hb, _, hpos, hvol⟩ :=
    sourceStage_spectral_difference_body e hC hball hsym hbounded hmeasure
  have hN : 0 < v.nominalPopulation := div_pos hpos (ZLattice.covolume_pos Γ)
  have hsp : v.ε * (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
      Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * v.nominalPopulation < points.card := by
    refine lt_of_lt_of_le ?_ hdense
    apply (lt_div_iff₀ hA).mpr
    have hm := mul_lt_mul_of_pos_right hmesh hN
    simpa only [one_mul, mul_right_comm (v.ε *
      (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
        Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)))] using hm
  have hSpan := sourceStage_spectral_anchor_spans Γ e v.basis v.basisSpan v.εpos v.basisShort hC hball
    hbounded hmeasure (e v.center) anchor points (fun x hx => v.mem_normalized x (hpoints hx)) hsp
  refine ⟨hSpan, ?_⟩
  let U := H.comap (LinearMap.inl ℤ Γ ℤ)
  let M := U.map Γ.subtype
  have hsub : M ≤ Γ := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hx
    exact hy ▸ y.property
  letI : DiscreteTopology M := discrete_sublattice M Γ hsub
  let pts := points.attach.image (fun x : points =>
    (⟨((x.1 - anchor : Γ) : E), ⟨x.1 - anchor, horiz x.1 x.2, rfl⟩⟩ : M))
  have hcard : pts.card = points.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg (fun x : M => (x : E)) h)
  have hset : (fun x : M => (x : E)) '' (pts : Set M) =
      (fun x : Γ => (x : E) - anchor) '' (points : Set Γ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hmsp : Submodule.span ℝ ((fun x : M => (x : E)) '' (pts : Set M)) = ⊤ := by rw [hset]; exact hSpan
  letI : IsZLattice ℝ M := ⟨witness_lattice_spans M (by rintro _ ⟨x, _, rfl⟩; exact x.property) hmsp⟩
  have hD := lattice_relative_index_pos M Γ hsub
  have hD' : M.toAddSubgroup.relIndex Γ.toAddSubgroup = U.toAddSubgroup.index :=
    sourceRoot_horizontal_group_index Γ H
  rw [← hD']
  refine ⟨hD, sourceRoot_dense_horizontal_index Γ M hsub hT hz hs hb pts ?_ hmsp
    (mul_pos (pow_pos (by norm_num) _) hA) (by rw [hvol]; positivity) ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact sourceStage_spectral_difference_mem e hC hsym (e v.center) (x.1 : E) (anchor : E)
      (v.mem_normalized _ (hpoints x.2)) (v.mem_normalized _ ha)
  · rw [hcard, hvol]
    have hpow : ((2 : ℝ)^ Module.finrank ℝ E) ≠ 0 := by positivity
    have heq : ((2 : ℝ)^Module.finrank ℝ E * volume.real (e.symm '' C)) /
          ((2 : ℝ)^Module.finrank ℝ E * A * ZLattice.covolume Γ) = v.nominalPopulation / A := by
      change _ = (volume.real (e.symm '' C) / ZLattice.covolume Γ) / A
      field_simp [hpow, hA.ne', (ZLattice.covolume_pos Γ).ne'] <;> ring
    exact heq.trans_le hdense

end Erdos269Proof

end

/- Inlined local module SourceRootRank. -/
section



/-! Rank of the retained integral source and the original fixed-base fiber. -/

namespace Erdos269Proof

theorem sourceRoot_surjective_pure_own {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] (F × ℝ))
    (hhorizontal : ∀ x : F, (x, (0 : ℝ)) ∈ p.range)
    (hvertical : ∃ y : E, (p y).2 ≠ 0) :
    Function.Surjective p := by
  obtain ⟨y, hy⟩ := hvertical
  rintro ⟨x, h⟩
  let scale : ℝ := h / (p y).2
  obtain ⟨v, hv⟩ := hhorizontal (x - scale • (p y).1)
  refine ⟨v + scale • y, ?_⟩
  rw [map_add, map_smul, hv]
  apply Prod.ext
  · change x - scale • (p y).1 + scale • (p y).1 = x
    exact sub_add_cancel _ _
  · change 0 + scale * (p y).2 = h
    rw [zero_add, div_mul_cancel₀ _ hy]

theorem sourceRoot_dense_source_rank {E F O : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup O] [Module ℝ O]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ O]
    (ordinary : E →ₗ[ℝ] O) (hordinary : Function.Injective ordinary)
    (p : E →ₗ[ℝ] (F × ℝ)) (hhorizontal : ∀ x : F, (x, (0 : ℝ)) ∈ p.range)
    (hvertical : ∃ y : E, (p y).2 ≠ 0) :
    Module.finrank ℝ p.ker + Module.finrank ℝ F + 1 ≤ Module.finrank ℝ O := by
  have hdim := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr (sourceRoot_surjective_pure_own p hhorizontal hvertical),
    finrank_top, Module.finrank_prod, Module.finrank_self] at hdim
  have hord := LinearMap.finrank_le_finrank_of_injective hordinary
  omega

theorem sourceRoot_original_fiber_rank {E F O : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup O] [Module ℝ O]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ O]
    (ordinary : E →ₗ[ℝ] O) (hordinary : Function.Injective ordinary)
    (p : E →ₗ[ℝ] F) (hp : Function.Surjective p) :
    Module.finrank ℝ p.ker + Module.finrank ℝ F ≤ Module.finrank ℝ O := by
  have hdim := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at hdim
  have hord := LinearMap.finrank_le_finrank_of_injective hordinary
  omega

theorem sourceRoot_coordinate_projection {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} (f : E →ₗ[ℝ] (Fin r → ℝ))
    (hf : Function.Injective f) :
    ∃ pick : Fin (Module.finrank ℝ E) → Fin r,
      Function.Injective (fun x : E => fun i => f x (pick i)) := by
  classical
  let standard := (Pi.basisFun ℝ (Fin r)).dualBasis
  let rows : Fin r → Module.Dual ℝ E := fun i => f.dualMap (standard i)
  have hspan : Submodule.span ℝ (Set.range rows) = ⊤ := by
    rw [show Set.range rows = f.dualMap '' Set.range standard from
      Set.range_comp _ _, ← Submodule.map_span, standard.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective hf)]
  let b := Module.Basis.ofSpan hspan.ge
  let := FiniteDimensional.fintypeBasisIndex b
  let b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (Module.Dual ℝ E) :=
    b.reindex (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq (K := ℝ) (V := E)]
    exact (Module.finrank_eq_card_basis b).symm))
  have hb (i : Fin (Module.finrank ℝ E)) : b' i ∈ Set.range rows := by
    apply Module.Basis.ofSpan_subset hspan.ge
    change b' i ∈ Set.range b
    rw [← show Set.range b' = Set.range b from Module.Basis.range_reindex _ _]
    exact Set.mem_range_self i
  choose pick hp using hb
  refine ⟨pick, ?_⟩
  intro x y heq
  have hr (i : Fin (Module.finrank ℝ E)) : b' i x = b' i y := by
    rw [← hp i]
    change standard (pick i) (f x) = standard (pick i) (f y)
    simpa only [standard, Module.Basis.dualBasis_apply, Pi.basisFun_repr] using congrFun heq i
  have hEval : Module.Dual.eval ℝ E x = Module.Dual.eval ℝ E y := by
    apply b'.ext
    intro i
    exact hr i
  exact Module.eval_apply_injective ℝ hEval

/-- A fixed base fiber only needs as many ordinary coordinates as the
dimension of its real difference space. -/
theorem sourceRoot_original_fiber_count {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} (f : E →ₗ[ℝ] (Fin r → ℝ))
    (hf : Function.Injective f) (points : Finset (Fin r → ℤ)) (cap : Finset ℤ)
    (hcaps : ∀ z ∈ points, ∀ j, z j ∈ cap)
    (hdiff : ∀ z ∈ points, ∀ z' ∈ points, ∃ y : E,
      ∀ i, f y i = (z i : ℝ) - (z' i : ℝ)) :
    points.card ≤ cap.card ^ Module.finrank ℝ E := by
  obtain ⟨pick, hp⟩ := sourceRoot_coordinate_projection f hf
  let target := Fintype.piFinset (fun _ : Fin (Module.finrank ℝ E) => cap)
  have hcard := Finset.card_le_card_of_injOn (s := points) (t := target) (fun z i => z (pick i))
    (fun z hz => Fintype.mem_piFinset.mpr (fun i => hcaps z hz (pick i)))
    (by
      intro z hz z' hz' heq
      obtain ⟨y, hy⟩ := hdiff z hz z' hz'
      have hzero : y = 0 := by
        apply hp
        funext i
        change f y (pick i) = f 0 (pick i)
        rw [hy, map_zero]
        have hi := congrFun heq i
        simp only [hi, sub_self, Pi.zero_apply]
      funext i
      have he := hy i
      rw [hzero, map_zero, Pi.zero_apply] at he
      exact_mod_cast sub_eq_zero.mp he.symm)
  simpa [target] using hcard

end Erdos269Proof

end

/- Inlined local module SourceRootReduction. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Density comparisons and the count supported on actual sparse labels. -/

namespace Erdos269Proof

theorem sourceRoot_injective_of_kernel_comparison {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) {n A K C Q δ : ℝ}
    (hn : 0 < n) (hK : 0 < K)
    (hLarge : 2 ≤ Module.finrank ℝ f.ker → n * K ≤ A * K * (C * δ))
    (hwidth : A * (C * δ) < n)
    (hLine : Module.finrank ℝ f.ker = 1 → ∃ B g : ℝ, 0 < B ∧ 0 < g ∧
      n * K ≤ A * K * (C / B) ∧ n * K ≤ A * K * (Q / g) ∧
      (B ≤ A * C / n → g ≤ A * Q / n → False)) :
    Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  by_contra hNonzero
  by_cases hOne : Module.finrank ℝ f.ker = 1
  · obtain ⟨B, g, hB, hg, hBCount, hgCount, hForbid⟩ := hLine hOne
    have cancelProtected (z : ℝ) (hz : n * K ≤ A * K * z) : n ≤ A * z := by
      apply (mul_le_mul_iff_of_pos_right hK).mp
      simpa only [mul_right_comm A] using hz
    have hBound (b width : ℝ) (hb : 0 < b) (hcount : n * K ≤ A * K * (width / b)) :
        b ≤ A * width / n := by
      have hcount' := cancelProtected _ hcount
      rw [← mul_div_assoc] at hcount'
      have hc := (le_div_iff₀ hb).mp hcount'
      exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm b] using hc)
    exact hForbid (hBound B C hB hBCount) (hBound g Q hg hgCount)
  · have hdim : 2 ≤ Module.finrank ℝ f.ker := by omega
    have hUpper := hLarge hdim
    rw [mul_right_comm A] at hUpper
    exact (not_lt_of_ge ((mul_le_mul_iff_of_pos_right hK).mp hUpper)) hwidth

/-- A fixed exponent margin turns simultaneous upper bounds for the height
and gap of an integral pure line into a contradiction. -/
theorem sourceRoot_line_power_contradiction {Y β a κ C₁ C₂ c B g : ℝ}
    (hY : 0 < Y) (hB : 0 < B) (hκ : 0 ≤ κ)
    (hC : 0 < C₁) (hc : 0 < c)
    (hheight : B ≤ C₁ * Y ^ β) (hgap : g ≤ C₂ * Y ^ (-a + β))
    (harithmetic : c / B ^ κ ≤ g)
    (hmargin : C₂ * Y ^ (-a + (κ + 1) * β) < c / C₁ ^ κ) :
    False := by
  have hdenPos : 0 < B ^ κ := Real.rpow_pos_of_pos hB _
  have hDen : B ^ κ ≤ (C₁ * Y ^ β) ^ κ := Real.rpow_le_rpow hB.le hheight hκ
  have hLower : c ≤ g * B ^ κ := (div_le_iff₀ hdenPos).mp harithmetic
  have hg : 0 ≤ g := (div_nonneg hc.le hdenPos.le).trans harithmetic
  have hUpper := mul_le_mul hgap hDen hdenPos.le
    (hg.trans hgap)
  have hGapDen : c ≤ (C₂ * Y ^ (-a + β)) * (C₁ * Y ^ β) ^ κ :=
    hLower.trans hUpper
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hY.le _),
    ← Real.rpow_mul hY.le] at hGapDen
  have hEq : (C₂ * Y ^ (-a + β)) * (C₁ ^ κ * Y ^ (β * κ)) =
      C₂ * Y ^ (-a + (κ + 1) * β) * C₁ ^ κ := by
    rw [show -a + (κ + 1) * β = (-a + β) + β * κ by ring,
      Real.rpow_add hY (-a + β) (β * κ)]
    ring
  rw [hEq] at hGapDen
  exact (not_lt_of_ge hGapDen) ((lt_div_iff₀ (Real.rpow_pos_of_pos hC _)).mp hmargin)

theorem sourceRoot_sparse_union_bound {J X : Type*} [DecidableEq X]
    (actual : Finset J) (support : J → Finset X) (C : ℝ)
    (hsparse : ∀ j ∈ actual, (support j).card ≤ C) :
    ((actual.biUnion support).card : ℝ) ≤ actual.card * C := by
  calc
    ((actual.biUnion support).card : ℝ) ≤ ∑ j ∈ actual, ((support j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ actual, C := Finset.sum_le_sum hsparse
    _ = _ := by simp

theorem sourceRootMask_fixed_base_periodic {Z X : Type*} [AddCommGroup Z] [AddCommGroup X]
    (L : Submodule ℤ (Z × ℤ)) (pureOwn : Z →ₗ[ℤ] (X × ℤ)) {q d : ℤ}
    (hq : ((0, q), (0 : ℤ)) ∈ (sourceRootAugmentProjection L pureOwn).range)
    (hd : q ∣ d) (x : X) (h m : ℤ) :
    ((x, h + d), m) ∈ (sourceRootAugmentProjection L pureOwn).range ↔
      ((x, h), m) ∈ (sourceRootAugmentProjection L pureOwn).range := by
  obtain ⟨u, rfl⟩ := hd
  let H := (sourceRootAugmentProjection L pureOwn).range
  have hm : ((0, q * u), (0 : ℤ)) ∈ H := by
    have hp := H.smul_mem u hq
    change (u • ((0, q), (0 : ℤ))) ∈ H at hp
    simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id, mul_comm] using hp
  have heq : ((x, h + q * u), m) = ((x, h), m) + ((0, q * u), (0 : ℤ)) := by
    simp only [Prod.mk_add_mk, add_zero]
  rw [heq]
  exact ⟨fun hsum => (H.add_mem_iff_left hm).mp hsum, fun hbase => H.add_mem hbase hm⟩

/-- A common complete long label gives a fixed short ratio or a genuine
period of the exact augmented chart mask. -/
theorem sourceRoot_ratio_or_periodic_mask {Z X E : Type*} [AddCommGroup Z] [AddCommGroup X]
    [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (reference : E)
    (pureOwn : Z →ₗ[ℤ] (X × ℤ)) {D : ℕ}
    (hD : D = ((((V.restrictScalars ℤ).comap j).map pureOwn).comap
      (LinearMap.inl ℤ X ℤ)).toAddSubgroup.index)
    (hD0 : 0 < D) {M U : ℤ} (hM : 0 < M) (hU : 0 < U) :
    (∀ {a b : Z} {x x' : X} {A μ μ' u u' c : ℤ},
      A ≠ 0 → 0 ≤ μ → 0 ≤ μ' → μ < 2 * M → μ' < 2 * M → |u| ≤ U → |u'| ≤ U →
      pureOwn a = (x, u + μ * c) → pureOwn b = (x', u' + μ' * c) →
      j ((A * μ') • a - (A * μ) • b) ∈ V → μ' * u = μ * u') ∨
    ∃ q : ℤ, 0 < q ∧ q ≤ (D : ℤ) * (4 * M * U) ∧
      ∀ d : ℤ, q ∣ d → ∀ (x : X) (h m : ℤ),
        ((x, h + d), m) ∈
            (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range ↔
          ((x, h), m) ∈
            (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range := by
  let H := ((V.restrictScalars ℤ).comap j).map pureOwn
  rcases sourceRoot_period_or_ratio H D hD hD0 hM hU with hratio | ⟨q, hq, hbound, hperiod⟩
  · left
    intro a b x x' A μ μ' u u' c hA hμ0 hμ'0 hμ hμ' hu hu' ha hb hc
    have hv := sourceRootSpan_short_ratio V j hA hc
    have hmem : (μ' • x - μ • x', μ' * (u + μ * c) - μ * (u' + μ' * c)) ∈ H := by
      refine ⟨μ' • a - μ • b, hv, ?_⟩
      simp only [map_sub, map_smul, ha, hb, Prod.smul_mk, Prod.mk_sub_mk,
        zsmul_eq_mul, Int.cast_id]
    exact hratio hμ0 hμ'0 hμ hμ' hu hu' hmem
  · right
    refine ⟨q, hq, hbound, fun e he x h m => ?_⟩
    exact sourceRootMask_fixed_base_periodic _ pureOwn
      (sourceRootMask_period_from_vertical V j reference pureOwn hperiod) he x h m

end Erdos269Proof

end

/- Inlined local module SourceRootInitialLift. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! A common fixed-label anchor in the original, signed crossing family. -/
namespace Erdos269Proof

open MeasureTheory

noncomputable def sourceRootFixedWitness {ι X : Type*} [AddCommGroup X] (own : X →ₗ[ℤ] ℤ)
    (h : ℤ) (x : X) (z : ι → ℤ) : ((ι → ℤ) × ℤ) × X :=
  ((z, own x + h), x)

theorem sourceRootFixedWitness_projection {ι X : Type*} [AddCommGroup X]
    (own : X →ₗ[ℤ] ℤ) (h : ℤ) (x : X) (z : ι → ℤ) :
    sourceRootOwnProjection own (sourceRootFixedWitness own h x z) = (x, h) := by
  rw [sourceRootFixedWitness, sourceRootOwnProjection_apply, add_sub_cancel_left]

theorem sourceRoot_uniform_crossing_lift {ι X E ρ S : Type*}
    [Fintype ι] [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
    (own : X →ₗ[ℤ] ℤ) (period : ι → ℝ) (box : ι → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : ι → ℤ) (e : ℤ) (bases : Finset X) (labels : Finset (ℤ × ℤ))
    (j : (((ι → ℤ) × ℤ) × X) →ₗ[ℤ] E)
    (row : ρ → E →ₗ[ℝ] ℝ) (origin scaled physical protectedRadius : ρ → ℝ)
    (hscaled : ∀ l, 0 ≤ scaled l) (hphysical : ∀ l, 0 ≤ physical l)
    (hprotectedRadius : ∀ l, 0 ≤ protectedRadius l)
    {cap : ℝ} (hcap : 1 ≤ cap)
    (hlabels : ∀ a ∈ labels, 0 < a.2 ∧ (a.2 : ℝ) ≤ cap)
    (hrows : ∀ a ∈ labels, ∀ x ∈ bases, ∀ z ∈ mainCrossingSet period box ownPeriod θ d e
      a.2 (own x + a.1), ∀ l,
      |row l (j (sourceRootFixedWitness own a.1 x z)) - (a.2 : ℝ) * origin l| ≤
        (a.2 : ℝ) * scaled l + physical l)
    (zeroOwn : Finset S) (protect : S → (((ι → ℤ) × ℤ) × X))
    (hprotect : Function.Injective protect)
    (hprotectOwn : ∀ y ∈ zeroOwn, sourceRootOwnProjection own (protect y) = 0)
    (hprotectRows : ∀ y ∈ zeroOwn, j (protect y) ∈ sourceRootBody row protectedRadius)
    {label : ℤ × ℤ} (hl : label ∈ labels)
    (points : Finset X)
    (hpoints : points ⊆ sourceRootFixedLabelOccupied bases own period box ownPeriod θ d e
      label.1 label.2) (hn : points.Nonempty) :
    let B := sourceRootBody row (fun l => 2 * cap ^ 2 * scaled l + 2 * cap * physical l +
      protectedRadius l)
    let V := sourceRootSpan j B
    let H := ((V.restrictScalars ℤ).comap j).map (sourceRootOwnProjection own)
    ∃ anchor ∈ points, ∃ z₀ ∈ mainCrossingSet period box ownPeriod θ d e label.2 (own anchor + label.1),
      (∀ x ∈ points, (x - anchor, (0 : ℤ)) ∈ H) ∧
      (∃ latticePoints : Finset (((ι → ℤ) × ℤ) × X),
        latticePoints.card = points.card * zeroOwn.card ∧ ∀ q ∈ latticePoints, j q ∈ B) ∧
      (∀ a ∈ labels, ∀ x ∈ bases, ∀ z ∈ mainCrossingSet period box ownPeriod θ d e
        a.2 (own x + a.1), j (label.2 • sourceRootFixedWitness own a.1 x z -
          a.2 • sourceRootFixedWitness own label.1 anchor z₀) ∈ V) := by
  classical
  dsimp only
  obtain ⟨anchor, ha⟩ := hn
  have occupied (x : X) (hx : x ∈ points) := mem_sourceRootFixedLabelOccupied.mp (hpoints hx)
  choose liftZ hlift using fun x : points => (occupied x.1 x.2).2
  let lift (x : X) : ((ι → ℤ) × ℤ) × X :=
    if hx : x ∈ points then sourceRootFixedWitness own label.1 x (liftZ ⟨x, hx⟩) else 0
  let z₀ := liftZ ⟨anchor, ha⟩
  let ref := sourceRootFixedWitness own label.1 anchor z₀
  let R := fun l => 2 * cap ^ 2 * scaled l + 2 * cap * physical l + protectedRadius l
  let B := sourceRootBody row R
  let V := sourceRootSpan j B
  have href := hrows label hl anchor (occupied anchor ha).1 z₀ (hlift ⟨anchor, ha⟩)
  have hlPos : 0 < (label.2 : ℝ) := by exact_mod_cast (hlabels label hl).1
  have hzero := sourceRootBody_zero row hprotectedRadius
  have same (x : X) (hx : x ∈ points) (q : ((ι → ℤ) × ℤ) × X)
      (hq : j q ∈ sourceRootBody row protectedRadius) : j (lift x - ref + q) ∈ B := by
    have hactual := hrows label hl x (occupied x hx).1 (liftZ ⟨x, hx⟩) (hlift ⟨x, hx⟩)
    have h := (sourceRoot_uniform_enlargement row origin scaled physical protectedRadius
      hscaled hphysical hcap hlPos.le hlPos.le (hlabels label hl).2 (hlabels label hl).2
      hactual href hq).2 rfl
    simpa only [lift, dif_pos hx, map_add, map_sub] using h
  have hliftProj (x : X) (hx : x ∈ points) :
      sourceRootOwnProjection own (lift x) = (x, label.1) := by
    simp only [lift, dif_pos hx, sourceRootFixedWitness_projection]
  refine ⟨anchor, ha, z₀, hlift ⟨anchor, ha⟩, ?_, ?_, ?_⟩
  · intro x hx
    have h := same x hx 0 (by simpa only [map_zero] using hzero)
    refine ⟨lift x - ref, sourceRootSpan_mem j (by simpa only [add_zero] using h), ?_⟩
    rw [map_sub, hliftProj x hx]
    simp only [ref, sourceRootFixedWitness_projection, Prod.mk_sub_mk, sub_self]
  · let pure := (LinearMap.snd ℤ ((ι → ℤ) × ℤ) X).toAddMonoidHom
    refine sourceRoot_protected_count j B pure points zeroOwn lift protect ref ?_ ?_ hprotect ?_
    · intro x hx
      exact congrArg Prod.fst (hliftProj x hx)
    · intro y hy
      exact congrArg Prod.fst (hprotectOwn y hy)
    · intro x hx y hy
      exact same x hx _ (hprotectRows y hy)
  · intro a ha' x hx z hz
    have haPos : 0 < (a.2 : ℝ) := by exact_mod_cast (hlabels a ha').1
    have h := (sourceRoot_uniform_enlargement row origin scaled physical protectedRadius
      hscaled hphysical hcap haPos.le hlPos.le (hlabels a ha').2 (hlabels label hl).2
      (hrows a ha' x hx z hz) href hzero).1
    apply sourceRootSpan_mem j
    simpa only [map_sub, map_smul, ← Int.cast_smul_eq_zsmul ℝ, add_zero] using h

end Erdos269Proof

end

/- Inlined local module SourceRootGrid. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A single denominator for the homogeneous extension of the haveted image. -/

namespace Erdos269Proof

theorem sourceRoot_projected_image_grid {X : Type*} [AddCommGroup X]
    (H : Submodule ℤ ((X × ℤ) × ℤ)) {D q m₀ : ℤ} {x₀ : X} {h₀ : ℤ}
    (hHorizontal : ∀ x : X, ((D • x, 0), 0) ∈ H)
    (hPeriod : ((0, q), 0) ∈ H)
    (hReference : ((x₀, h₀), m₀) ∈ H) :
    ∀ v : (X × ℤ) × ℤ, (D * q * m₀) • v ∈ H := by
  have hPure (x : X) (h : ℤ) : (D * q) • ((x, h), (0 : ℤ)) ∈ H := by
    have hx := H.smul_mem q (hHorizontal x)
    have hh := H.smul_mem (D * h) hPeriod
    have hv := H.add_mem hx hh
    change q • ((D • x, (0 : ℤ)), (0 : ℤ)) +
      (D * h) • ((0, q), (0 : ℤ)) ∈ H at hv
    simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id, Prod.mk_add_mk,
      (add_zero), zero_add, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hv
  have hScale : ((0, 0), D * q * m₀) ∈ H := by
    have hv := H.sub_mem (H.smul_mem (D * q) hReference) (hPure x₀ h₀)
    change (D * q) • ((x₀, h₀), m₀) - (D * q) • ((x₀, h₀), (0 : ℤ)) ∈ H at hv
    simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id, Prod.mk_sub_mk,
      sub_zero, sub_self, Prod.zero_eq_mk, mul_assoc] using hv
  rintro ⟨⟨x, h⟩, m⟩
  have hv := H.add_mem (H.smul_mem m₀ (hPure x h)) (H.smul_mem m hScale)
  change m₀ • ((D * q) • ((x, h), (0 : ℤ))) + m • ((0, 0), D * q * m₀) ∈ H at hv
  simpa only [Prod.smul_mk, zsmul_eq_mul, Int.cast_id, Prod.mk_add_mk, smul_zero,
    (add_zero), zero_add, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hv

theorem sourceRoot_augmented_grid_of_period {X Z E : Type*} [AddCommGroup X]
    [AddCommGroup Z] [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (pureOwn : Z →ₗ[ℤ] (X × ℤ))
    (a₀ : Z) {m₀ q : ℤ} (hm₀ : m₀ ≠ 0)
    (hq : (0, q) ∈ ((V.restrictScalars ℤ).comap j).map pureOwn) :
    let H := ((V.restrictScalars ℤ).comap j).map pureOwn
    let D := (H.comap (LinearMap.inl ℤ X ℤ)).toAddSubgroup.index
    let L := sourceRootAffineLattice V j ((m₀ : ℝ)⁻¹ • j a₀)
    ∀ v : (X × ℤ) × ℤ, ((D : ℤ) * q * m₀) • v ∈
      (sourceRootAugmentProjection L pureOwn).range := by
  dsimp only
  let H := ((V.restrictScalars ℤ).comap j).map pureOwn
  let M := H.comap (LinearMap.inl ℤ X ℤ)
  let D := M.toAddSubgroup.index
  let ref := (m₀ : ℝ)⁻¹ • j a₀
  let L := sourceRootAffineLattice V j ref
  have hHoriz (x : X) : ((((D : ℤ) • x), 0), 0) ∈
      (sourceRootAugmentProjection L pureOwn).range := by
    have hD : (D : ℤ) • x ∈ M.toAddSubgroup := by
      simpa only [natCast_zsmul] using M.toAddSubgroup.nsmul_index_mem x
    have hDx : ((D : ℤ) • x, (0 : ℤ)) ∈ H := hD
    obtain ⟨z, hz, heq⟩ := hDx
    have hzL : (z, (0 : ℤ)) ∈ L := by
      rw [sourceRootAffineLattice_mem, zero_smul, sub_zero]
      exact hz
    exact ⟨⟨(z, 0), hzL⟩, by simp only [sourceRootAugmentProjection_apply, heq]⟩
  have hAugPeriod := sourceRootMask_period_from_vertical V j ref pureOwn hq
  have hRef : (a₀, m₀) ∈ L :=
    sourceRootAffineLattice_of_cross V j hm₀ (by simp)
  have hAugRef : (pureOwn a₀, m₀) ∈ (sourceRootAugmentProjection L pureOwn).range :=
    ⟨⟨(a₀, m₀), hRef⟩, rfl⟩
  exact sourceRoot_projected_image_grid (sourceRootAugmentProjection L pureOwn).range
    hHoriz hAugPeriod hAugRef

end Erdos269Proof

end

/- Inlined local module SourceRootIntegerRank. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Retained integer source rank bounded by the dimension of the real fiber. -/

namespace Erdos269Proof

open Matrix

theorem sourceRoot_integer_basis_rank_bound {Z : Type*} [AddCommGroup Z] {n k : ℕ}
    (basis : Module.Basis (Fin k) ℤ Z)
    (encode : Z →ₗ[ℤ] (Fin n → ℤ)) (hencode : Function.Injective encode)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : ∀ j, integerEuclideanCast n (encode (basis j)) ∈ V) :
    k ≤ Module.finrank ℝ V := by
  let map := encode.comp basis.equivFun.symm.toLinearMap
  let A := LinearMap.toMatrix' map
  have hA : ∀ x, A *ᵥ x = map x := LinearMap.toMatrix'_mulVec map
  have hAinj : Function.Injective A.mulVec := by
    intro x y hxy
    apply basis.equivFun.symm.injective
    apply hencode
    change map x = map y
    simpa only [hA] using hxy
  have hcol (j : Fin k) : A.col j = encode (basis j) := by
    calc
      A.col j = A *ᵥ Pi.single j 1 := (Matrix.mulVec_single_one A j).symm
      _ = encode (basis j) := by
        rw [hA]
        change encode (basis.equivFun.symm (Pi.single j 1)) = encode (basis j)
        rw [Module.Basis.equivFun_symm_apply]
        simp [Pi.single_apply]
  have hsub : integerColumnSpace A ≤ V := by
    rw [integerColumnSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change integerEuclideanCast n (A.col j) ∈ V
    rw [hcol]
    exact hV j
  rw [← integerColumnSpace_finrank A hAinj]
  exact Submodule.finrank_mono hsub

theorem sourceRoot_retained_integer_rank {Z F O : Type*}
    [AddCommGroup Z] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup O] [Module ℝ O] [FiniteDimensional ℝ F] [FiniteDimensional ℝ O]
    {n k : ℕ} (basis : Module.Basis (Fin k) ℤ Z)
    (encode : Z →ₗ[ℤ] (Fin n → ℤ)) (hencode : Function.Injective encode)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (ordinary : V →ₗ[ℝ] O) (hordinary : Function.Injective ordinary)
    (pureOwn : V →ₗ[ℝ] (F × ℝ))
    (horizontal : ∀ x : F, (x, (0 : ℝ)) ∈ pureOwn.range)
    (vertical : ∃ y : V, (pureOwn y).2 ≠ 0)
    (hkernel : ∀ j, integerEuclideanCast n (encode (basis j)) ∈
      pureOwn.ker.map V.subtype) :
    k + Module.finrank ℝ F + 1 ≤ Module.finrank ℝ O := by
  have hr := sourceRoot_integer_basis_rank_bound basis encode hencode
    (pureOwn.ker.map V.subtype) hkernel
  rw [Submodule.finrank_map_subtype_eq] at hr
  exact (Nat.add_le_add_right (Nat.add_le_add_right hr _) _).trans
    (sourceRoot_dense_source_rank ordinary hordinary pureOwn horizontal vertical)

end Erdos269Proof

end

/- Inlined local module SourceRootChartRank. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual augmented root chart uses at most r - s - 1 source coordinates. -/

namespace Erdos269Proof

theorem sourceRoot_augmented_chart_rank {X F O : Type*}
    [AddCommGroup X] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup O] [Module ℝ O] [FiniteDimensional ℝ O] {n k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (reference : EuclideanSpace ℝ (Fin n))
    (pureOwn : (Fin n → ℤ) →ₗ[ℤ] (X × ℤ))
    (p : V →ₗ[ℝ] (F × ℝ)) (pureOwnCast : (X × ℤ) →ₗ[ℤ] (F × ℝ))
    (hcompatible : ∀ z : Fin n → ℤ, ∀ hz : integerEuclideanCast n z ∈ V,
      p ⟨integerEuclideanCast n z, hz⟩ = pureOwnCast (pureOwn z))
    (ordinary : V →ₗ[ℝ] O) (hOrdinary : Function.Injective ordinary)
    (horizontal : ∀ x : F, (x, (0 : ℝ)) ∈ p.range)
    (vertical : ∃ y : V, (p y).2 ≠ 0) :
    let L := sourceRootAffineLattice V (integerEuclideanCast n) reference
    let Q := (sourceRootAugmentProjection L pureOwn).rangeRestrict
    ∀ _basis : Module.Basis (Fin k) ℤ Q.ker,
      k + Module.finrank ℝ F + 1 ≤ Module.finrank ℝ O := by
  dsimp only
  let L := sourceRootAffineLattice V (integerEuclideanCast n) reference
  let Q := sourceRootAugmentProjection L pureOwn
  let K := Q.rangeRestrict.ker
  intro basis
  let encode : K →ₗ[ℤ] (Fin n → ℤ) :=
    (LinearMap.fst ℤ (Fin n → ℤ) ℤ).comp (L.subtype.comp K.subtype)
  have hzero (v : K) : Q (v : L) = 0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.mp v.property)
  have hmult (v : K) : ((v : L) : (Fin n → ℤ) × ℤ).2 = 0 :=
    congrArg Prod.snd (hzero v)
  have hOwn (v : K) : pureOwn (encode v) = 0 :=
    congrArg Prod.fst (hzero v)
  have hInjective : Function.Injective encode := by
    intro v w heq
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext heq ((hmult v).trans (hmult w).symm)
  apply sourceRoot_retained_integer_rank basis encode hInjective V ordinary hOrdinary
    p horizontal vertical
  intro i
  let v : K := basis i
  have hv : integerEuclideanCast n (encode v) ∈ V := by
    have hm := ((v : L).property)
    have h := (sourceRootAffineLattice_mem V (integerEuclideanCast n) reference _ _).mp hm
    rw [hmult v, zero_smul, sub_zero] at h
    exact h
  let vV : V := ⟨integerEuclideanCast n (encode v), hv⟩
  have hvk : vV ∈ p.ker := by
    rw [LinearMap.mem_ker, hcompatible, hOwn, map_zero]
  exact ⟨vV, hvk, rfl⟩

end Erdos269Proof

end

/- Inlined local module SourceRootInitialRank. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The same occupied slice gives pure span and the rank bounds of the original counts. -/
namespace Erdos269Proof

theorem sourceRoot_horizontal_range_of_span {E F X : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup X]
    (p : E →ₗ[ℝ] (F × ℝ)) (cast : X →ₗ[ℤ] F)
    (H : Submodule ℤ (X × ℤ))
    (hcompat : ∀ x : X, (x, (0 : ℤ)) ∈ H → (cast x, (0 : ℝ)) ∈ p.range)
    (points : Finset X) (anchor : X)
    (hspan : Submodule.span ℝ ((fun x : X => cast x - cast anchor) '' (points : Set X)) = ⊤)
    (horiz : ∀ x ∈ points, (x - anchor, (0 : ℤ)) ∈ H) :
    ∀ y : F, (y, (0 : ℝ)) ∈ p.range := by
  have hle : Submodule.span ℝ ((fun x : X => cast x - cast anchor) '' (points : Set X)) ≤
      p.range.comap (LinearMap.inl ℝ F ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change (cast x - cast anchor, (0 : ℝ)) ∈ p.range
    rw [← map_sub]
    exact hcompat _ (horiz x hx)
  intro y
  rw [hspan] at hle
  exact hle (show y ∈ (⊤ : Submodule ℝ F) from trivial)

theorem sourceRoot_period_with_augmented_grid {E Z X : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [AddCommGroup X]
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (pureOwn : Z →ₗ[ℤ] (X × ℤ))
    (anchor : Z) {m₀ M U : ℤ} (hm₀ : 0 < m₀) (hM : 0 < M) (hU : 0 < U) :
    let H := ((V.restrictScalars ℤ).comap j).map pureOwn
    let D := (H.comap (LinearMap.inl ℤ X ℤ)).toAddSubgroup.index
    let L := sourceRootAffineLattice V j ((m₀ : ℝ)⁻¹ • j anchor)
    0 < D →
    (∀ {a b : Z} {x x' : X} {A μ μ' u u' c : ℤ},
      A ≠ 0 → 0 ≤ μ → 0 ≤ μ' → μ < 2 * M → μ' < 2 * M → |u| ≤ U → |u'| ≤ U →
      pureOwn a = (x, u + μ * c) → pureOwn b = (x', u' + μ' * c) →
      j ((A * μ') • a - (A * μ) • b) ∈ V → μ' * u = μ * u') ∨
    ∃ q : ℤ, 0 < q ∧ q ≤ (D : ℤ) * (4 * M * U) ∧ (0, q) ∈ H ∧
      ∀ v : (X × ℤ) × ℤ, ((D : ℤ) * q * m₀) • v ∈ (sourceRootAugmentProjection L pureOwn).range := by
  dsimp only
  intro hD
  let H := ((V.restrictScalars ℤ).comap j).map pureOwn
  let D := (H.comap (LinearMap.inl ℤ X ℤ)).toAddSubgroup.index
  rcases sourceRoot_period_or_ratio H D rfl hD hM hU with hratio | ⟨q, hq, hqcap, hqmem⟩
  · left
    intro a b x x' A μ μ' u u' c hA hμ₀ hμ'₀ hμ hμ' hu hu' ha hb hcross
    have hv := sourceRootSpan_short_ratio V j hA hcross
    have hmem : (μ' • x - μ • x', μ' * (u + μ * c) - μ * (u' + μ' * c)) ∈ H := by
      refine ⟨μ' • a - μ • b, hv, ?_⟩
      simp only [map_sub, map_smul, ha, hb, Prod.smul_mk, Prod.mk_sub_mk, zsmul_eq_mul, Int.cast_id]
    exact hratio hμ₀ hμ'₀ hμ hμ' hu hu' hmem
  · exact Or.inr ⟨q, hq, hqcap, hqmem, sourceRoot_augmented_grid_of_period V j pureOwn anchor hm₀.ne' hqmem⟩

theorem sourceRoot_original_fiber_ncard {ι X E F : Type*}
    [Fintype ι] [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (j : (((ι → ℤ) × ℤ) × X) →ₗ[ℤ] E) {r : ℕ}
    (ordinary : V →ₗ[ℝ] (Fin r → ℝ)) (hord : Function.Injective ordinary)
    (pure : V →ₗ[ℝ] F) (hpure : Function.Surjective pure)
    (signed : (ι → ℤ) → ℤ → Fin r → ℤ)
    (hsigned : ∀ n, Function.Injective (fun z => signed z n))
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ) (d : ι → ℤ)
    (e m n : ℤ) (x : X) (cap : Finset ℤ) (hcapPos : 0 < cap.card)
    (hperiod : ∀ l, 0 < period l)
    (hcap : ∀ z ∈ mainCrossingSet period box ownPeriod θ d e m n, ∀ l, signed z n l ∈ cap)
    (hdiff : ∀ z ∈ mainCrossingSet period box ownPeriod θ d e m n,
      ∀ z' ∈ mainCrossingSet period box ownPeriod θ d e m n,
      ∃ hv : j (((z, n), x) - ((z', n), x)) ∈ V,
        let y : V := ⟨j (((z, n), x) - ((z', n), x)), hv⟩
        pure y = 0 ∧ ∀ l, ordinary y l = (signed z n l : ℝ) - (signed z' n l : ℝ)) :
    (mainCrossingSet period box ownPeriod θ d e m n).ncard ≤
      cap.card ^ (r - Module.finrank ℝ F) := by
  classical
  let C := mainCrossingSet period box ownPeriod θ d e m n
  have hfin : C.Finite := (main_source_finite period hperiod box m
    (ownPeriod * (n : ℝ) + (m : ℝ) *
      max (θ + mainLogRow period d) (θ + ownPeriod * e))).subset
    (fun z hz => ⟨hz.1, by linarith [hz.2.2]⟩)
  let points := hfin.toFinset.image (fun z => signed z n)
  have hcard : points.card = C.ncard := by
    rw [Finset.card_image_of_injective _ (hsigned n), Set.ncard_eq_toFinset_card _ hfin]
  have hcount := sourceRoot_original_fiber_count (ordinary.comp pure.ker.subtype)
    (hord.comp Subtype.coe_injective) points cap
    (by
      intro z hz l
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact hcap a (hfin.mem_toFinset.mp ha) l)
    (by
      intro z hz z' hz'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨hV, hzero, hf⟩ := hdiff a (hfin.mem_toFinset.mp ha) b (hfin.mem_toFinset.mp hb)
      exact ⟨⟨⟨_, hV⟩, LinearMap.mem_ker.mpr hzero⟩, hf⟩)
  have hrank := sourceRoot_original_fiber_rank ordinary hord pure hpure
  rw [Module.finrank_fin_fun] at hrank
  rw [← hcard]
  exact hcount.trans (Nat.pow_le_pow_right hcapPos (by omega))

end Erdos269Proof

end

/- Inlined local module SourceRootAugmentedRank. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bound the integer inverse fiber of the exact augmented root lattice. -/
namespace Erdos269Proof




theorem sourceRoot_discrete_rank_bound {Z E : Type*} [AddCommGroup Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (basis : Module.Basis (Fin k) ℤ Z) (f : Z →ₗ[ℤ] E)
    (hf : Function.Injective f) (J : Submodule ℤ E) [DiscreteTopology J]
    (hJ : ∀ x, f x ∈ J) : k ≤ Module.finrank ℝ E := by
  let S := Submodule.span ℝ (J : Set E)
  let J₀ := J.comap (S.subtype.restrictScalars ℤ)
  let : DiscreteTopology J₀ := ZLattice.comap_discreteTopology ℝ J
    S.subtype.continuous_of_finiteDimensional S.injective_subtype
  let : IsZLattice ℝ J₀ := ⟨lattice_in_witness_span J (J : Set E) (by exact fun _ h => h)⟩
  let : Module.Finite ℤ J₀ := ZLattice.module_finite ℝ J₀
  let g : Z →ₗ[ℤ] J₀ :=
    (f.codRestrict (S.restrictScalars ℤ) (fun x => Submodule.subset_span (hJ x))).codRestrict
      J₀ hJ
  have hG : Function.Injective g := fun a b h =>
    hf (congrArg (fun x : J₀ => ((x : S) : E)) h)
  have h := LinearMap.finrank_le_finrank_of_injective hG
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin, ZLattice.rank ℝ J₀] at h
  exact h.trans (Submodule.finrank_le S)

theorem sourceRoot_augmented_signed_rank {r k : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))
    (reference : WithLp 2 (EuclideanSpace ℝ (Fin r) × W))
    (hOrdinary : Function.Injective (horizontalProjection V))
    (hHorizontal : ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range)
    {q : ℤ} (hq : 0 < q)
    (hPeriod : (0, q) ∈ ((V.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
      (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))) :
    let L := sourceRootAffineLattice V (sourceRootSignedLift i W) reference
    let Q := sourceRootAugmentProjection L (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))
    ∀ basis : Module.Basis (Fin k) ℤ Q.rangeRestrict.ker,
      k + Module.finrank ℝ W + 1 ≤ r := by
  dsimp only
  let j := sourceRootSignedLift i W
  let L := sourceRootAffineLattice V j reference
  let own := sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W)
  let Q := sourceRootAugmentProjection L own
  let K := Q.rangeRestrict.ker
  let p := SourceRootOwnReal.projection i W V
  letI : NormedSpace ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) :=
    WithLp.instProdNormedSpace 2 ℝ (EuclideanSpace ℝ (Fin r)) W
  letI normedV : NormedAddCommGroup V := Submodule.normedAddCommGroup V
  letI : @NormedSpace ℝ V _ normedV.toSeminormedAddCommGroup :=
    ⟨fun a x => norm_smul_le a (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W))⟩
  intro basis
  have hVertical : ∃ y : V, (p y).2 ≠ 0 := by
    obtain ⟨⟨⟨z, n⟩, x⟩, hV, hqOwn⟩ := hPeriod
    refine ⟨⟨j ((z, n), x), hV⟩, ?_⟩
    rw [SourceRootOwnReal.projection_compatible i W V z n x hV]
    change ((own ((z, n), x)).2 : ℝ) ≠ 0
    rw [hqOwn]
    exact_mod_cast hq.ne'
  have hz (u : K) : Q (u : L) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.property)
  have hm (u : K) : ((u : L).1).2 = 0 := congrArg Prod.snd (hz u)
  have hp (u : K) : own ((u : L).1).1 = 0 := congrArg Prod.fst (hz u)
  let cut := (LinearMap.fst ℤ _ ℤ).comp (L.subtype.comp K.subtype)
  have hV (u : K) : j (cut u) ∈ V := by
    have ha := (sourceRootAffineLattice_mem V j reference _ _).mp (u : L).property
    rw [hm u, zero_smul, sub_zero] at ha
    exact ha
  let intoV : K →ₗ[ℤ] V := (j.comp cut).codRestrict (V.restrictScalars ℤ) hV
  have hp0 (u : K) : p (intoV u) = 0 := by
    rcases u with ⟨⟨⟨⟨⟨z, n⟩, x⟩, m⟩, hg⟩, hu⟩
    have he := hp ⟨⟨(((z, n), x), m), hg⟩, hu⟩
    change own ((z, n), x) = 0 at he
    have hx : x = 0 := congrArg Prod.fst he
    change SourceRootOwnReal.projection i W V ⟨sourceRootSignedLift i W ((z, n), x), _⟩ = 0
    apply (SourceRootOwnReal.projection_compatible i W V z n x _).trans
    change ((x : W), ((own ((z, n), x)).2 : ℝ)) = 0
    rw [he, hx]
    simp
  let f : K →ₗ[ℤ] p.ker := intoV.codRestrict (p.ker.restrictScalars ℤ) (fun u => LinearMap.mem_ker.mpr (hp0 u))
  have hf : Function.Injective f := by
    intro a b he
    have hcast := congrArg (fun u : p.ker => (((u : V) : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))) he
    have hcut : cut a = cut b := sourceRootSignedLift_injective i W hcast
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hcut ((hm a).trans (hm b).symm)
  let J := (sourceRootIntegralLattice W V).comap (p.ker.subtype.restrictScalars ℤ)
  let : DiscreteTopology (sourceRootIntegralLattice W V : Set V) :=
    sourceRootIntegralLattice_discrete W V
  let : DiscreteTopology J := DiscreteTopology.preimage_of_continuous_injective
    (sourceRootIntegralLattice W V : Set V) (f := fun x : p.ker => (x : V))
    continuous_subtype_val Subtype.coe_injective
  letI normedKer : NormedAddCommGroup p.ker := Submodule.normedAddCommGroup p.ker
  letI : @NormedSpace ℝ p.ker _ normedKer.toSeminormedAddCommGroup :=
    ⟨fun a x => norm_smul_le a (x : V)⟩
  have hJ (u : K) : f u ∈ J := by
    rcases u with ⟨⟨⟨⟨⟨z, n⟩, x⟩, m⟩, hg⟩, hu⟩
    exact sourceRoot_signed_lift_integral i W z n x
  have hk := sourceRoot_discrete_rank_bound basis f hf J hJ
  have hr := sourceRoot_dense_source_rank (horizontalProjection V) hOrdinary p hHorizontal hVertical
  rw [finrank_euclideanSpace_fin] at hr
  omega

end Erdos269Proof

end

/- Inlined local module SourceRootFixedAnchor. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The anchored root uses the same complete label for its sample and exact affine chart. -/
namespace Erdos269Proof

open MeasureTheory


theorem sourceRoot_fixed_slice_anchor {ι E F ρ S : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module ℝ F]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (direction : E) (ht : t direction = 1)
    (tube : SourceStageProspectiveTube Γ t direction ht) (bases : Finset Γ)
    (htube : tube.bases ⊆ bases)
    (own : Γ →ₗ[ℤ] ℤ) (period : ι → ℝ) (box : ι → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : ι → ℤ) (e : ℤ) (labels : Finset (ℤ × ℤ))
    (j : (((ι → ℤ) × ℤ) × Γ) →ₗ[ℤ] F)
    (row : ρ → F →ₗ[ℝ] ℝ) (origin scaled physical protectedRadius : ρ → ℝ)
    (hscaled : ∀ l, 0 ≤ scaled l) (hphysical : ∀ l, 0 ≤ physical l)
    (hprotectedRadius : ∀ l, 0 ≤ protectedRadius l)
    {cap : ℝ} (hcap : 1 ≤ cap)
    (hlabels : ∀ a ∈ labels, 0 < a.2 ∧ (a.2 : ℝ) ≤ cap)
    (hrows : ∀ a ∈ labels, ∀ x ∈ bases, ∀ z ∈ mainCrossingSet period box ownPeriod θ d e
      a.2 (own x + a.1), ∀ l,
      |row l (j (sourceRootFixedWitness own a.1 x z)) - (a.2 : ℝ) * origin l| ≤
        (a.2 : ℝ) * scaled l + physical l)
    (zeroOwn : Finset S) (protect : S → (((ι → ℤ) × ℤ) × Γ))
    (hprotect : Function.Injective protect)
    (hprotectOwn : ∀ y ∈ zeroOwn, sourceRootOwnProjection own (protect y) = 0)
    (hprotectRows : ∀ y ∈ zeroOwn, j (protect y) ∈ sourceRootBody row protectedRadius)
    {label : ℤ × ℤ} (hl : label ∈ labels)
    {A : ℝ} (hA : 0 < A)
    (hdense : tube.nominalPopulation / A ≤
      (sourceRootFixedLabelOccupied tube.bases own period box ownPeriod θ d e label.1 label.2).card)
    (hmesh : tube.ε * (2 + (Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) : ℝ) * tube.ε) ^
      Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) * A < 1) :
    let points := sourceRootFixedLabelOccupied tube.bases own period box ownPeriod θ d e label.1 label.2
    let B := sourceRootBody row (fun l => 2 * cap ^ 2 * scaled l + 2 * cap * physical l + protectedRadius l)
    let V := sourceRootSpan j B
    let H := ((V.restrictScalars ℤ).comap j).map (sourceRootOwnProjection own)
    let D := (H.comap (LinearMap.inl ℤ Γ ℤ)).toAddSubgroup.index
    0 < D ∧ (D : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      ((2 : ℝ) ^ Module.finrank ℝ E * A) ∧
    ∃ anchor ∈ points, ∃ z₀ ∈ mainCrossingSet period box ownPeriod θ d e label.2 (own anchor + label.1),
      (Submodule.span ℝ ((fun x : Γ => (x : E) - anchor) '' (points : Set Γ)) = ⊤) ∧
      (∀ x ∈ points, (x - anchor, (0 : ℤ)) ∈ H) ∧
      (∃ latticePoints : Finset (((ι → ℤ) × ℤ) × Γ),
        latticePoints.card = points.card * zeroOwn.card ∧ ∀ q ∈ latticePoints, j q ∈ B) ∧
      ∀ a ∈ labels, ∀ x ∈ bases, ∀ z ∈ mainCrossingSet period box ownPeriod θ d e a.2 (own x + a.1),
        (sourceRootFixedWitness own a.1 x z, a.2) ∈ sourceRootAffineLattice V j
          ((label.2 : ℝ)⁻¹ • j (sourceRootFixedWitness own label.1 anchor z₀)) := by
  classical
  dsimp only
  let points := sourceRootFixedLabelOccupied tube.bases own period box ownPeriod θ d e label.1 label.2
  let B := sourceRootBody row (fun l => 2 * cap ^ 2 * scaled l + 2 * cap * physical l + protectedRadius l)
  let V := sourceRootSpan j B
  let H := ((V.restrictScalars ℤ).comap j).map (sourceRootOwnProjection own)
  have hN : 0 < tube.nominalPopulation := by
    obtain ⟨hc, hball, hs, hb, hm⟩ :=
      sourceStage_timePhaseBody_closedBall_geometry (F := t.toLinearMap.ker)
    obtain ⟨_, _, _, _, _, hpos, _⟩ :=
      sourceStage_spectral_difference_body tube.coordinates hc hball hs hb hm
    exact div_pos hpos (ZLattice.covolume_pos Γ)
  have hpts : points.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (div_pos hN hA).trans_le hdense)
  have hOcc : points ⊆ sourceRootFixedLabelOccupied bases own period box ownPeriod θ d e label.1 label.2 :=
    fun x hx => by
      have h := mem_sourceRootFixedLabelOccupied.mp hx
      exact mem_sourceRootFixedLabelOccupied.mpr ⟨htube h.1, h.2⟩
  obtain ⟨anchor, ha, z₀, hz₀, horiz, hsample, hcross⟩ :=
    sourceRoot_uniform_crossing_lift own period box ownPeriod θ d e bases labels j row origin scaled physical
      protectedRadius hscaled hphysical hprotectedRadius hcap hlabels hrows zeroOwn protect hprotect hprotectOwn
      hprotectRows hl points hOcc hpts
  have hb (x : Γ) (hx : x ∈ points) : x ∈ tube.bases :=
    (mem_sourceRootFixedLabelOccupied.mp hx).1
  have hm₀ : label.2 ≠ 0 := (hlabels label hl).1.ne'
  obtain ⟨hspan, hD, hbound⟩ := sourceRoot_fixed_slice_mesh_index Γ t direction ht tube H points hb
    anchor (hb anchor ha) horiz hA hdense hmesh
  refine ⟨hD, hbound, anchor, ha, z₀, hz₀, hspan, horiz, hsample, ?_⟩
  intro a ha' x hx z hz
  exact sourceRootAffineLattice_of_cross V j hm₀ (hcross a ha' x hx z hz)

theorem sourceRoot_affine_cross_scaled {Z E : Type*} [AddCommGroup Z] [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (reference : E) {a b : Z} {m m' : ℤ}
    (ha : (a, m) ∈ sourceRootAffineLattice V j reference)
    (hb : (b, m') ∈ sourceRootAffineLattice V j reference) :
    j (m' • a - m • b) ∈ V := by
  have h := V.sub_mem
    (V.smul_mem (m' : ℝ) ((sourceRootAffineLattice_mem V j reference a m).mp ha))
    (V.smul_mem (m : ℝ) ((sourceRootAffineLattice_mem V j reference b m').mp hb))
  rw [smul_sub, smul_sub, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
    smul_smul, smul_smul, mul_comm (m : ℝ) (m' : ℝ), sub_sub_sub_cancel_right] at h
  simpa only [map_sub, map_smul, ← Int.cast_smul_eq_zsmul ℝ] using h

theorem sourceRoot_affine_same_label_difference {Z E : Type*}
    [AddCommGroup Z] [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (reference : E) {a b : Z} {m : ℤ}
    (ha : (a, m) ∈ sourceRootAffineLattice V j reference)
    (hb : (b, m) ∈ sourceRootAffineLattice V j reference) : j (a - b) ∈ V := by
  have h := V.sub_mem ((sourceRootAffineLattice_mem V j reference a m).mp ha)
    ((sourceRootAffineLattice_mem V j reference b m).mp hb)
  simpa only [sub_sub_sub_cancel_right, map_sub] using h

end Erdos269Proof

end

/- Inlined local module SourceRootOriginalFiber. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Original fibers in the signed lift carry the dimension bound from the fixed slice. -/
namespace Erdos269Proof




theorem sourceRoot_signed_horizontal_range {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))
    (points : Finset (witnessIntegerLattice W)) (anchor : witnessIntegerLattice W)
    (hspan : Submodule.span ℝ ((fun x : witnessIntegerLattice W => (x : W) - (anchor : W)) ''
      (points : Set (witnessIntegerLattice W))) = ⊤)
    (horiz : ∀ x ∈ points, (x - anchor, (0 : ℤ)) ∈
      ((V.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
        (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))) :
    ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range := by
  apply sourceRoot_horizontal_range_of_span (SourceRootOwnReal.projection i W V)
    (witnessIntegerLattice W).subtype _ ?_ points anchor hspan horiz
  intro x hx
  obtain ⟨⟨⟨z, n⟩, x₀⟩, hV, hEq⟩ := hx
  have hV' : sourceRootSignedLift i W ((z, n), x₀) ∈ V := hV
  refine ⟨⟨_, hV'⟩, ?_⟩
  have hxEq := congrArg Prod.fst hEq
  have hzero := congrArg Prod.snd hEq
  change x₀ = x at hxEq
  rw [SourceRootOwnReal.projection_compatible i W V z n x₀ hV', hzero, hxEq, Int.cast_zero]
  rfl

theorem sourceRoot_signed_original_fiber_count {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))
    (hord : Function.Injective (horizontalProjection V))
    (hHorizontal : ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range)
    (period : Fin r → ℝ) (hperiod : ∀ j, 0 < period j)
    (box : MainComplement (Fin r) i → MainFilterAxis) (θ : ℝ)
    (d : MainComplement (Fin r) i → ℤ) (e m n : ℤ) (x : witnessIntegerLattice W)
    (reference : WithLp 2 (EuclideanSpace ℝ (Fin r) × W))
    (cap : Finset ℤ) (hCap : 0 < cap.card) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let C := mainCrossingSet (fun j : MainComplement (Fin r) i => period j) box (period i) θ d e m n
    (∀ z ∈ C, ∀ j, mainSignedOrdinaryLift i z n j ∈ cap) →
    (∀ z ∈ C, (((z, n), x), m) ∈ sourceRootAffineLattice V (sourceRootSignedLift i W) reference) →
      C.ncard ≤ cap.card ^ (r - Module.finrank ℝ W) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  dsimp only
  intro hCapMem hAffine
  let ordinary := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap.comp (horizontalProjection V)
  have hOrdinary : Function.Injective ordinary := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).injective.comp hord
  have hPure : Function.Surjective (verticalProjection V) := by
    intro y
    obtain ⟨a, ha⟩ := hHorizontal y
    exact ⟨a, congrArg Prod.fst ha⟩
  apply sourceRoot_original_fiber_ncard V (sourceRootSignedLift i W) ordinary hOrdinary
    (verticalProjection V) hPure (mainSignedOrdinaryLift i)
    (by
      intro n z z' hz
      have hpair : ((z, n) : (MainComplement (Fin r) i → ℤ) × ℤ) = (z', n) :=
        main_signed_ordinary_lift_injective i hz
      exact congrArg Prod.fst hpair)
    _ box _ θ d e m n x cap hCap (fun j => hperiod j) hCapMem
  intro z hz z' hz'
  have h := sourceRoot_affine_same_label_difference V (sourceRootSignedLift i W) reference
    (hAffine z hz) (hAffine z' hz')
  refine ⟨h, ?_, ?_⟩
  · change (sourceRootSignedLift i W (((z, n), x) - ((z', n), x))).snd = 0
    rw [map_sub]
    change (x : W) - (x : W) = 0
    exact sub_self _
  · intro l
    change (sourceRootSignedLift i W (((z, n), x) - ((z', n), x))).fst l = _
    rw [map_sub]
    rfl

end Erdos269Proof

end

/- Inlined local module SourceRootRetainedChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! A periodic initial root yields the literal terminal or continued source chart. -/
namespace Erdos269Proof

open scoped Classical

structure SourceRootRetainedChart {X E : Type*} [AddCommGroup E] [Module ℝ E]
    (embed : X → E) (domain : SourceStageDomain X) (original : X → ℤ → ℤ → ℤ) (bound : ℕ) where
  rank : ℕ
  raw : SourceStageRawChart X rank
  data : SourceStageContinuedData raw embed
  frozen_empty : data.frozen = []
  rank_le : rank ≤ bound
  exact_count : ∀ x h m, domain x h m → raw.count x h m = original x h m

namespace SourceRootRetainedChart

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {embed : X → E} {domain : SourceStageDomain X} {original : X → ℤ → ℤ → ℤ} {bound : ℕ}
    (root : SourceRootRetainedChart embed domain original bound)

def terminalChart : SourceStageRawChart X root.rank :=
  ⟨root.raw.gates ++ sourceStageBoxGates root.data.low root.data.high, root.raw.masks, root.raw.points⟩

theorem terminalChart_count (x : X) (h m : ℤ) : root.terminalChart.count x h m = root.raw.count x h m := by
  have hbox : root.raw.points = fun x h m => sourceStageIntegerBox root.data.low root.data.high m := by
    funext x h m
    exact root.data.points x h m
  have h := sourceStage_count_append_box_gates root.raw.gates root.raw.masks root.data.low root.data.high x h m
  conv_rhs => rw [show root.raw = ⟨root.raw.gates, root.raw.masks, root.raw.points⟩ from rfl, hbox]
  simpa only [terminalChart, hbox] using h

def recursive : RecursiveSourceChart X :=
  if small : root.rank ≤ 1 then .terminal root.rank small (fun _ _ => root.terminalChart)
  else .continued root.rank root.raw

theorem recursive_exact (x : X) (h m : ℤ) (hx : domain x h m) :
    root.recursive.count x h m = original x h m := by
  unfold recursive
  split
  · exact (root.terminalChart_count x h m).trans (root.exact_count x h m hx)
  · exact root.exact_count x h m hx

theorem recursive_rank {k : ℕ} {C : SourceStageRawChart X k}
    (h : root.recursive = .continued k C) : 1 < k ∧ k ≤ bound := by
  unfold recursive at h
  split at h
  · cases h
  · cases h
    exact ⟨lt_of_not_ge (by assumption), root.rank_le⟩

end SourceRootRetainedChart



theorem sourceRoot_signed_periodic_initial_chart {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))
    (hOrdinary : Function.Injective (horizontalProjection V))
    (hHorizontal : ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range)
    (anchor : ((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W)
    {m₀ q : ℤ} (hm₀ : 0 < m₀) (hq : 0 < q)
    (period : MainComplement (Fin r) i → ℝ) (box : MainComplement (Fin r) i → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : MainComplement (Fin r) i → ℤ) (e : ℤ)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    {B MaxM : ℤ} (hB : 0 ≤ B) (hlabels : ∀ a ∈ labels, 0 < a.2 ∧ a.2 ≤ MaxM) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let j := sourceRootSignedLift i W
    let own := SourceRootOwnReal.integerOwn i W
    let pureOwn := sourceRootOwnProjection (ι := MainComplement (Fin r) i) own
    let H := ((V.restrictScalars ℤ).comap j).map pureOwn
    let D := (H.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index
    let reference := (m₀ : ℝ)⁻¹ • j anchor
    let L := sourceRootAffineLattice V j reference
    let crossing x h m := mainCrossingSet period box ownPeriod θ d e m (own x + h)
    0 < D → (0,q) ∈ H →
    (∀ x ∈ bases, ∀ a ∈ labels, ∀ z ∈ crossing x a.1 a.2,
      ((((z, own x + a.1), x), a.2) ∈ L) ∧ ∀ k, |z k| ≤ B * a.2) →
    ∃ root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
      (fun x h m => x ∈ bases ∧ (h,m) ∈ labels)
      (fun x h m => ((crossing x h m).ncard : ℤ)) (r - Module.finrank ℝ W - 1),
      root.data.period = q.toNat ∧
      root.raw.gates.length = 2 + 4 * Fintype.card (MainComplement (Fin r) i) ∧
      root.data.integrality = [fun x h m => ((x,h),m) ∈ (sourceRootAugmentProjection L pureOwn).range] := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  dsimp only
  let Γ := witnessIntegerLattice W
  let j := sourceRootSignedLift i W
  let own := SourceRootOwnReal.integerOwn i W
  let pureOwn := sourceRootOwnProjection (ι := MainComplement (Fin r) i) own
  let H := ((V.restrictScalars ℤ).comap j).map pureOwn
  let D := (H.comap (LinearMap.inl ℤ Γ ℤ)).toAddSubgroup.index
  let reference := (m₀ : ℝ)⁻¹ • j anchor
  let L := sourceRootAffineLattice V j reference
  let p := sourceRootAugmentProjection L pureOwn
  intro hD hperiod hinclude
  have hgrid := sourceRoot_augmented_grid_of_period V j pureOwn anchor hm₀.ne' hperiod
  have hD0 : (D : ℤ) * q * m₀ ≠ 0 := by positivity
  have hqnat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hqpos : 0 < q.toNat := by omega
  have hPeriodAug : (((0 : Γ), (q.toNat : ℤ)), (0 : ℤ)) ∈ p.range := by
    rw [hqnat]
    exact sourceRootMask_period_from_vertical V j reference pureOwn hperiod
  let : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  obtain ⟨S⟩ := sourceRoot_initial_section_exists L p
  have hRank := sourceRoot_augmented_signed_rank i W V reference hOrdinary hHorizontal hq hperiod S.basis
  obtain ⟨raw, hGate, ⟨data,hFrozen,hperiodData,hMask⟩, hExact⟩ := sourceRoot_initial_periodic_chart Γ own
    S.sectionMap S.sectionRight S.basis hD0 hgrid hqpos hPeriodAug period box ownPeriod θ d e bases labels
    hB hlabels hinclude
  exact ⟨⟨S.rank,raw,data,hFrozen,by omega,fun x h m hx => hExact x hx.1 (h,m) hx.2⟩,
    hperiodData,hGate,hMask⟩

end Erdos269Proof

end

/- Inlined local module MainFilterInitialRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The exact initial multirow roster and the common guards for omitted terms. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

def initialCount (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (x : witnessIntegerLattice W) (h m : ℤ) : ℤ :=
  (G.initialTermCrossing i a m (SourceRootOwnReal.integerOwn i W x + h)).ncard

inductive InitialChoice (domain : SourceStageDomain (witnessIntegerLattice W)) (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) where
  | sparse (early : ¬mainRowTerminal (mainFundedChartBand a.2.1))
  | ratio (early : ¬mainRowTerminal (mainFundedChartBand a.2.1))
  | originalTerminal (terminal : mainRowTerminal (mainFundedChartBand a.2.1))
  | retained (early : ¬mainRowTerminal (mainFundedChartBand a.2.1))
      (root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
        domain (G.initialCount i a) (r - Module.finrank ℝ W - 1))

namespace InitialChoice

variable {G} {domain : SourceStageDomain (witnessIntegerLattice W)} {i : Fin r}
    {a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i}

def entry (choice : G.InitialChoice domain i a) :
    Option (ℤ × RecursiveSourceChart (witnessIntegerLattice W)) :=
  match choice with
  | .retained _ root => some ((-1 : ℤ)^G.physical.reversed.length * a.1 * G.initialTermSign i a, root.recursive)
  | _ => none

def survives (choice : G.InitialChoice domain i a) (x : witnessIntegerLattice W) (h m : ℤ) : Prop :=
  match choice with
  | .retained .. => True
  | _ => G.initialTermResidual i a m (SourceRootOwnReal.integerOwn i W x + h) = 0

theorem entry_exact (choice : G.InitialChoice domain i a) (x : witnessIntegerLattice W) (h m : ℤ)
    (hx : domain x h m) (hs : choice.survives x h m) :
    (choice.entry.map (fun t => t.1 * t.2.count x h m)).getD 0 =
      (-1 : ℤ)^G.physical.reversed.length * a.1 *
        G.initialTermResidual i a m (SourceRootOwnReal.integerOwn i W x + h) := by
  cases choice with
  | sparse early | ratio early | originalTerminal early =>
    simp only [survives] at hs
    rw [hs, mul_zero]
    rfl
  | retained early root =>
    simp only [entry, Option.map_some, Option.getD_some, root.recursive_exact _ _ _ hx,
      initialTermResidual, ite_eq_right early, initialCount]
    ring

end InitialChoice

variable
  (domain : SourceStageDomain (witnessIntegerLattice W))
  (choices : ∀ i a, G.InitialChoice domain i a)

def initialSourceRoster (i : Fin r) : RecursiveSourceRoster (witnessIntegerLattice W) :=
  (G.initialTerms i).filterMap fun a => (choices i a).entry

def initialSourceGuard (x : witnessIntegerLattice W) (m : ℤ) : Prop :=
  ∀ i, ∀ a ∈ G.initialTerms i, ∀ h, domain x h m → (choices i a).survives x h m

def initialSourceState (outer : Set (witnessIntegerLattice W)) :
    SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W) :=
  ⟨G.initialSourceRoster domain choices, outer, G.initialSourceGuard domain choices,
    G.initialSourceGuard domain choices⟩

theorem initialSourceState_continued (outer : Set (witnessIntegerLattice W))
    (i : Fin r) (w : ℤ) (k : ℕ) (raw : SourceStageRawChart (witnessIntegerLattice W) k)
    (hm : (w,.continued k raw) ∈ (G.initialSourceState domain choices outer).roster i) :
    1 < k ∧ k ≤ r - Module.finrank ℝ W - 1 ∧
      ∃ data : SourceStageContinuedData raw (fun x : witnessIntegerLattice W => (x : W)), data.frozen = [] := by
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hm
  cases hc : choices i a with
  | sparse early | ratio early | originalTerminal early =>
    simp [InitialChoice.entry, hc] at ha
  | retained early root =>
    have hPair : some ((-1 : ℤ)^G.physical.reversed.length * a.1 * G.initialTermSign i a, root.recursive) =
        some (w, .continued k raw) := by simpa only [hc, InitialChoice.entry] using ha
    have he : root.recursive = .continued k raw := congrArg Prod.snd (Option.some.inj hPair)
    have hRank := root.recursive_rank he
    refine ⟨hRank.1,hRank.2,?_⟩
    unfold SourceRootRetainedChart.recursive at he
    split at he
    · cases he
    · cases he
      exact ⟨root.data, root.frozen_empty⟩

private theorem list_filterMap_weighted_sum {U Z : Type*} (L : List U) (resolve : U → Option Z)
    (f : Z → ℤ) (F : U → ℤ)
    (h : ∀ a ∈ L, ((resolve a).map f).getD 0 = F a) :
    ((L.filterMap resolve).map f).sum = (L.map F).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have hL := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    cases he : resolve a with
    | none => simpa [he, ← ha] using hL
    | some t => simpa [he, ← ha] using congrArg (f t + ·) hL

theorem initialSourceRoster_exact (i : Fin r) (x : witnessIntegerLattice W) (h m : ℤ)
    (hx : domain x h m) (hGuard : G.initialSourceGuard domain choices x m) :
    recursiveSourceRosterCount (G.initialSourceRoster domain choices i) x h m =
      ((G.initialTerms i).map (fun a => (-1 : ℤ)^G.physical.reversed.length * a.1 *
        G.initialTermResidual i a m (SourceRootOwnReal.integerOwn i W x + h))).sum := by
  exact list_filterMap_weighted_sum _ _ _ _ (fun a ha => (choices i a).entry_exact x h m hx (hGuard i a ha h hx))

def initialSourceDrift (i : Fin r) (m : ℤ) : ℤ :=
  ((G.initialTerms i).map (fun a => (-1 : ℤ)^G.physical.reversed.length * a.1 *
    G.initialRowDrift i a.2.1 m)).sum

private theorem list_sum_splitting {T : Type*} (L : List T) (f g h : T → ℤ)
    (hexact : ∀ t ∈ L, f t = g t + h t) :
    (L.map f).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, hexact x List.mem_cons_self,
      ih (fun t ht => hexact t (List.mem_cons_of_mem _ ht))]
    ring

theorem initialSourceState_exact (hP : ∀ q ∈ P, q.Prime) (hA : 0 ≤ A) (hY : 0 < Y)
    (outer : Set (witnessIntegerLattice W)) (i : Fin r) (x : witnessIntegerLattice W) (h m : ℤ)
    (hm : 0 < m) (hx : domain x h m) (hg : (G.initialSourceState domain choices outer).guard x m) :
    let n := SourceRootOwnReal.integerOwn i W x + h
    let period := mainRowPeriods (fun j => (p j : ℕ))
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    (∀ a ∈ G.initialTerms i, mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j)
      (period i) bands (mainFundedBandCap A Y γ ε bands) ((G.returns i a.2.1).clock i) m
      (n + m * G.initialTermLogOffset i a)) →
    (∀ a ∈ G.initialTerms i, mainRowTerminal (mainFundedChartBand a.2.1) →
      (m : ℝ) * (4 * Y ^ (-b)) / period (G.literalArcFree i a.2.1) < 1) →
    mainRosterOperator (fun e => e i) m G.physical.word
      (forcingSmoothOwnCount (P.erase (p i : ℕ)) (p i : ℕ)) n =
      G.initialSourceDrift i m + recursiveSourceRosterCount ((G.initialSourceState domain choices outer).roster i) x h m := by
  dsimp only
  intro hCut hSmall
  let n := SourceRootOwnReal.integerOwn i W x + h
  rw [G.reflected_exact i m hm n, forcing_main_roster_at_actual_labels, ← List.sum_map_mul_left]
  change ((G.initialTerms i).map (fun a => (-1 : ℤ)^G.physical.reversed.length *
    (a.1 * mainPrimeRowError (fun j => (p j : ℕ)) G.returns i a.2.1 m
      (n - m * G.literalReflection i + m * a.2.2)))).sum =
    G.initialSourceDrift i m + recursiveSourceRosterCount (G.initialSourceRoster domain choices i) x h m
  rw [G.initialSourceRoster_exact domain choices i x h m hx hg]
  apply list_sum_splitting
  intro a ha
  rw [show n - m * G.literalReflection i + m * a.2.2 = n + m * G.initialTermLogOffset i a by
    unfold initialTermLogOffset
    ring, G.initialTermError_exact hP hA hY i a m n hm.le (hCut a ha) (hSmall a ha)]
  ring

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module SourceRootDenseChoice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A single dense root gives original fiber bounds and an exact short-ratio or periodic outcome. -/
namespace Erdos269Proof

open scoped Classical



theorem sourceRoot_dense_initial_choice {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))
    (hOrdinary : Function.Injective (horizontalProjection V))
    (hHorizontal : ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range)
    (anchor : ((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W)
    {m₀ M U : ℤ} (hm₀ : 0 < m₀) (hM : 0 < M) (hU : 0 < U)
    (period : Fin r → ℝ) (hpos : ∀ j, 0 < period j)
    (box : MainComplement (Fin r) i → MainFilterAxis) (θ : ℝ) (d : MainComplement (Fin r) i → ℤ) (e : ℤ)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (cap : Finset ℤ) (hCap : 0 < cap.card) {B MaxM : ℤ} (hB : 0 ≤ B)
    (hlabels : ∀ a ∈ labels, 0 < a.2 ∧ a.2 ≤ MaxM) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let j := sourceRootSignedLift i W
    let own := SourceRootOwnReal.integerOwn i W
    let pureOwn := sourceRootOwnProjection (ι := MainComplement (Fin r) i) own
    let H := ((V.restrictScalars ℤ).comap j).map pureOwn
    let D := (H.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index
    let reference := (m₀ : ℝ)⁻¹ • j anchor
    let L := sourceRootAffineLattice V j reference
    let C x h m := mainCrossingSet (fun a : MainComplement (Fin r) i => period a)
      box (period i) θ d e m (own x + h)
    0 < D →
    (∀ x ∈ bases, ∀ a ∈ labels, ∀ z ∈ C x a.1 a.2,
      (sourceRootFixedWitness own a.1 x z, a.2) ∈ L ∧
      (∀ k, |z k| ≤ B * a.2) ∧
      ∀ k, mainSignedOrdinaryLift i z (own x + a.1) k ∈ cap) →
    (∀ x ∈ bases, ∀ a ∈ labels, (C x a.1 a.2).ncard ≤ cap.card ^ (r - Module.finrank ℝ W)) ∧
    ((∀ x ∈ bases, ∀ x' ∈ bases, ∀ {A c u u' μ μ' : ℤ}, A ≠ 0 →
      0 ≤ μ → 0 ≤ μ' → μ < 2 * M → μ' < 2 * M → |u| ≤ U → |u'| ≤ U →
      (u + μ * c,A * μ) ∈ labels → (u' + μ' * c,A * μ') ∈ labels →
      (C x (u + μ * c) (A * μ)).Nonempty → (C x' (u' + μ' * c) (A * μ')).Nonempty →
      μ' * u = μ * u') ∨
    ∃ q : ℤ, 0 < q ∧ q ≤ (D : ℤ) * (4 * M * U) ∧
      ∃ root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
        (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) (fun x h m => ((C x h m).ncard : ℤ))
        (r - Module.finrank ℝ W - 1),
        root.data.period = q.toNat ∧
        root.raw.gates.length = 2 + 4 * Fintype.card (MainComplement (Fin r) i) ∧
        root.data.integrality = [fun x h m => ((x,h),m) ∈ (sourceRootAugmentProjection L pureOwn).range] ∧
        (0,q) ∈ H) := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  dsimp only
  let j := sourceRootSignedLift i W
  let own := SourceRootOwnReal.integerOwn i W
  let pureOwn := sourceRootOwnProjection (ι := MainComplement (Fin r) i) own
  let reference := (m₀ : ℝ)⁻¹ • j anchor
  intro hD hinclude
  refine ⟨?_, ?_⟩
  · intro x hx a ha
    apply sourceRoot_signed_original_fiber_count i W V hOrdinary hHorizontal period hpos
      box θ d e a.2 (own x+a.1) x reference cap hCap
    · intro z hz
      exact (hinclude x hx a ha z hz).2.2
    · intro z hz
      exact (hinclude x hx a ha z hz).1
  rcases sourceRoot_period_with_augmented_grid V j pureOwn anchor hm₀ hM hU hD with
    hratio | ⟨q,hq,hqcap,hqmem,_⟩
  · left
    intro x hx x' hx' A c u u' μ μ' hA hμ hμ' hμM hμ'M hu hu' ha hb hC hC'
    obtain ⟨z,hz⟩ := hC
    obtain ⟨z',hz'⟩ := hC'
    exact hratio hA hμ hμ' hμM hμ'M hu hu'
      (sourceRootFixedWitness_projection own _ x z) (sourceRootFixedWitness_projection own _ x' z')
      (sourceRoot_affine_cross_scaled V j reference
        (hinclude x hx _ ha z hz).1 (hinclude x' hx' _ hb z' hz').1)
  · refine Or.inr ⟨q,hq,hqcap,?_⟩
    obtain ⟨root,hPer,hGates,hMask⟩ := sourceRoot_signed_periodic_initial_chart i W V hOrdinary hHorizontal anchor hm₀ hq
      (fun a : MainComplement (Fin r) i => period a) box (period i) θ d e bases labels hB hlabels
      hD hqmem (fun x hx a ha z hz => ⟨(hinclude x hx a ha z hz).1,(hinclude x hx a ha z hz).2.1⟩)
    exact ⟨root,hPer,hGates,hMask,hqmem⟩

end Erdos269Proof

end

/- Inlined local module SourceRootKernel. -/
section


/-! Intrinsic fiber volumes for the broad reference-time and narrow phase rows. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

/-- In the lattice coordinate of a kernel line, the coefficient of a cap
is its value on the primitive integral generator. -/
theorem sourceRoot_line_normalized_volume {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℤ E) [DiscreteTopology K] [IsZLattice ℝ K]
    (b : Module.Basis (Fin 1) ℤ K) {C : Set E} (hC : MeasurableSet C)
    (row : E →ₗ[ℝ] ℝ) {radius offset : ℝ} (hradius : 0 ≤ radius)
    (hrow : row (b 0 : E) ≠ 0) (hcap : ∀ x ∈ C, |row x + offset| ≤ radius) :
    volume C / ENNReal.ofReal (ZLattice.covolume K) ≤
      ENNReal.ofReal (2 * radius / |row (b 0 : E)|) := by
  let bR := b.ofZLatticeBasis ℝ K
  let A : Set ℝ := {t | |row (b 0 : E) * t + offset| ≤ radius}
  let ev := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hA : MeasurableSet A := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have hsub : bR.equivFun '' C ⊆ ev ⁻¹' A := by
    rintro _ ⟨x, hx, rfl⟩
    have hxRepr : (bR.repr x 0) • bR 0 = x := by
      simpa only [Fin.sum_univ_one] using bR.sum_repr x
    have hvalue := congrArg row hxRepr
    change |row (b 0 : E) * bR.repr x 0 + offset| ≤ radius
    simp only [map_smul, smul_eq_mul] at hvalue
    have hbR : bR 0 = (b 0 : E) := Module.Basis.ofZLatticeBasis_apply ℝ K b 0
    rw [hbR] at hvalue
    rw [mul_comm, hvalue]
    exact hcap x hx
  have hpres : MeasurePreserving ev volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  rw [← ZLattice.volume_image_eq_volume_div_covolume' K b hC.nullMeasurableSet]
  calc
    volume (bR.equivFun '' C) ≤ volume (ev ⁻¹' A) := measure_mono hsub
    _ = volume A := hpres.measure_preimage hA.nullMeasurableSet
    _ = _ := real_affine_slab_volume hrow hradius offset

/-- A cover by narrow time bins bounds the intrinsic volume in every translated fiber. -/
theorem sourceRoot_fiber_volume_from_time_bins {E F G ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →ₗ[ℝ] F) (embed : f.ker →ₗᵢ[ℝ] G)
    (time : E →ₗ[ℝ] ℝ) (phase : E →ₗ[ℝ] G) (direction : G)
    (hsplit : ∀ y : f.ker, embed y = time (y : E) • direction + phase (y : E))
    (z : E) {C : Set E} {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hdir : ‖direction‖ ≤ R) (hphase : ∀ x ∈ C, ‖phase x‖ ≤ δ)
    (bins : Finset ι) (center : ι → ℝ)
    (hcover : ∀ x ∈ C, ∃ j ∈ bins, |time x - center j| ≤ δ) :
    volume {y : f.ker | z + y ∈ C} ≤
      ENNReal.ofReal ((bins.card : ℝ) * ((4 * R + 4) * δ) ^ Module.finrank ℝ f.ker) := by
  classical
  let S : ι → Set f.ker := fun j => {y | z + y ∈ C ∧ |time (z + y) - center j| ≤ δ}
  have hcover' : {y : f.ker | z + y ∈ C} ⊆ ⋃ j ∈ bins, S j := by
    intro y hy
    obtain ⟨j, hj, hcap⟩ := hcover _ hy
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hy, hcap⟩
  have hsmall (j : ι) : volume (S j) ≤
      ENNReal.ofReal (((4 * R + 4) * δ) ^ Module.finrank ℝ f.ker) := by
    by_cases hj : (S j).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hj
      have hsub : S j ⊆ Metric.closedBall y₀ ((2 * R + 2) * δ) := by
        intro y hy
        have htime : |time ((y - y₀ : f.ker) : E)| ≤ 2 * δ := by
          have heq : time ((y - y₀ : f.ker) : E) =
              (time (z + y) - center j) - (time (z + y₀) - center j) := by
            simp only [Submodule.coe_sub, map_add, map_sub]
            ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith [hy.2, hy₀.2])
        have hp : ‖phase ((y - y₀ : f.ker) : E)‖ ≤ 2 * δ := by
          have heq : phase ((y - y₀ : f.ker) : E) = phase (z + y) - phase (z + y₀) := by
            simp only [Submodule.coe_sub, map_add, map_sub]
            abel
          rw [heq]
          exact (norm_sub_le _ _).trans (by linarith [hphase _ hy.1, hphase _ hy₀.1])
        rw [Metric.mem_closedBall, dist_eq_norm, ← embed.norm_map, hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hmul := mul_le_mul htime hdir (norm_nonneg _) (by positivity : 0 ≤ 2 * δ)
        linarith
      exact (measure_mono hsub).trans (by
        have hball := small_ball_volume_bound y₀
          (show 0 ≤ (2 * R + 2) * δ by positivity)
        have heq : 2 * ((2 * R + 2) * δ) = (4 * R + 4) * δ := by ring
        simpa only [heq] using hball)
    · simp only [Set.not_nonempty_iff_eq_empty.mp hj, measure_empty, zero_le]
  refine (measure_mono hcover').trans ((measure_biUnion_finset_le bins S).trans ?_)
  calc
    ∑ j ∈ bins, volume (S j) ≤
        ∑ _j ∈ bins, ENNReal.ofReal (((4 * R + 4) * δ) ^ Module.finrank ℝ f.ker) :=
      Finset.sum_le_sum (fun j _ => hsmall j)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem sourceRoot_time_bins {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ bins : Finset ℤ, (bins.card : ℝ) * δ ≤ 2 * B + 2 * δ ∧
      ∀ t : ℝ, |t| ≤ B → ∃ j ∈ bins, |t - (j : ℝ) * δ| ≤ δ := by
  let lo : ℤ := ⌊-B / δ⌋
  let hi : ℤ := ⌊B / δ⌋
  let bins := Finset.Icc lo hi
  have horder : lo ≤ hi := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hcard : (bins.card : ℤ) = hi + 1 - lo :=
    Int.card_Icc_of_le lo hi (by omega)
  have hcardR : (bins.card : ℝ) = (hi : ℝ) + 1 - lo := by exact_mod_cast hcard
  refine ⟨bins, ?_, ?_⟩
  · have hlo : -B / δ < (lo : ℝ) + 1 := Int.lt_floor_add_one _
    have hhi : (hi : ℝ) ≤ B / δ := Int.floor_le _
    have hlo' : -B < ((lo : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hlo
    have hhi' : (hi : ℝ) * δ ≤ B := (le_div_iff₀ hδ).mp hhi
    rw [hcardR]
    nlinarith
  · intro t ht
    let j : ℤ := ⌊t / δ⌋
    have hleft := Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp ht).1 hδ.le)
    have hright := Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp ht).2 hδ.le)
    refine ⟨j, Finset.mem_Icc.mpr ⟨hleft, hright⟩, ?_⟩
    have h₁ : (j : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Int.floor_le _)
    have h₂ : t < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith

theorem sourceRoot_kernel_fiber_volume {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →ₗ[ℝ] F) (embed : f.ker →ₗᵢ[ℝ] G)
    (time : E →ₗ[ℝ] ℝ) (phase : E →ₗ[ℝ] G) (direction : G)
    (hsplit : ∀ y : f.ker, embed y = time (y : E) • direction + phase (y : E))
    (z : E) {C : Set E} {δ R B : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hdir : ‖direction‖ ≤ R) (hphase : ∀ x ∈ C, ‖phase x‖ ≤ δ)
    (htime : ∀ x ∈ C, |time x| ≤ B) {k : ℕ}
    (hrank : Module.finrank ℝ f.ker = k + 1) :
    volume {y : f.ker | z + y ∈ C} ≤
      ENNReal.ofReal ((2 * B + 2 * δ) * (4 * R + 4) ^ (k + 1) * δ ^ k) := by
  obtain ⟨bins, hcount, hbin⟩ := sourceRoot_time_bins hB hδ
  apply (sourceRoot_fiber_volume_from_time_bins f embed time phase direction hsplit z
    hδ.le hR hdir hphase bins (fun j : ℤ => (j : ℝ) * δ)
    (fun x hx => hbin (time x) (htime x hx))).trans
  apply ENNReal.ofReal_le_ofReal
  rw [hrank, mul_pow, pow_succ δ]
  calc
    (bins.card : ℝ) * ((4 * R + 4) ^ (k + 1) * (δ ^ k * δ)) =
        ((bins.card : ℝ) * δ) * (4 * R + 4) ^ (k + 1) * δ ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity)

end Erdos269Proof

end

/- Inlined local module SourceRootDense. -/
section



/-! Using normalized affine fiber estimates in the root lift count. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem sourceRoot_projection_count_from_normalized_fibers {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {C O : ℝ} (hC : 0 ≤ C)
    (hordinary : volume.real T / ZLattice.covolume M ≤ O)
    (hfiber : ∀ z : E, volume {y : f.ker | z + y ∈ B} /
      ENNReal.ofReal (ZLattice.covolume (L.comap (f.ker.subtype.restrictScalars ℤ))) ≤
        ENNReal.ofReal C) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E * (O * C) := by
  let K := L.comap (f.ker.subtype.restrictScalars ℤ)
  let : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    f.ker.subtype.continuous_of_finiteDimensional (by exact Subtype.coe_injective)
  let : IsZLattice ℝ K := by
    obtain ⟨s, hs, hsection⟩ := exists_lattice_preserving_real_section L M f hmap hsurj
    exact ⟨kernel_lattice_spans L M f s hs hmap hsection⟩
  let cov := ZLattice.covolume K
  have hcov : 0 < cov := ZLattice.covolume_pos K
  have hreal (z : E) : volume {y : f.ker | z + y ∈ B} ≤ ENNReal.ofReal (C * cov) := by
    rw [ENNReal.ofReal_mul hC]
    apply (ENNReal.div_le_iff (by simp [hcov]) ENNReal.ofReal_ne_top).mp
    exact hfiber z
  have h := sourceRoot_normalized_projection_comparison L M f hmap hsurj hconvex hzero
    hsymmetric hbounded hB hspan points hpoints hT hTfinite hsupport
    (mul_nonneg hC hcov.le) hreal hordinary
  change (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (O * ((C * cov) / cov)) at h
  simpa only [mul_div_cancel_right₀ _ hcov.ne'] using h

theorem sourceRoot_observed_line_cap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℤ E) [DiscreteTopology K] [IsZLattice ℝ K]
    (b : Module.Basis (Fin 1) ℤ K) {C : Set E} (hC : MeasurableSet C)
    (row : E →ₗ[ℝ] ℝ) {radius offset density : ℝ} (hradius : 0 ≤ radius)
    (hcap : ∀ x ∈ C, |row x + offset| ≤ radius) (hdensity : 0 < density)
    (hlower : ENNReal.ofReal density ≤ volume C / ENNReal.ofReal (ZLattice.covolume K)) :
    |row (b 0 : E)| ≤ 2 * radius / density := by
  by_cases hrow : row (b 0 : E) = 0
  · rw [hrow, abs_zero]
    positivity
  · have h := hlower.trans (sourceRoot_line_normalized_volume K b hC row hradius hrow hcap)
    have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ 2 * radius / |row (b 0 : E)|)).mp h
    apply (le_div_iff₀ hdensity).mpr
    simpa only [mul_comm |row (b 0 : E)|] using
      (le_div_iff₀ (abs_pos.mpr hrow)).mp h'

end Erdos269Proof

end
