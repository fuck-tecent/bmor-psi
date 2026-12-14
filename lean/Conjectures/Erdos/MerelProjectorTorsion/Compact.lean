import Mathlib

namespace MPTLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} (U : Ultrafilter I)

abbrev Ultra := Germ (U : Filter I) ℂ

def ubRaw (x : Ultra U) : Prop := ∃ C : ℝ, Germ.LiftPred (fun a : ℂ => ‖a‖ ≤ C) x

set_option maxHeartbeats 1500000 in
lemma ubRaw_mk (f : I → ℂ) :
    ubRaw U (f : Ultra U) ↔ ∃ C : ℝ, ∀ᶠ n in U, ‖f n‖ ≤ C := Iff.rfl

def bounded : ValuationSubring (Ultra U) :=
  ValuationSubring.ofSubring (Subring.closure {x : Ultra U | ubRaw U x}) (by
    intro x
    refine Germ.inductionOn x ?_
    intro f
    rcases U.em (fun i => ‖f i‖ ≤ 1) with h|h
    · exact Or.inl (Subring.subset_closure ((ubRaw_mk U f).mpr ⟨1,h⟩))
    · refine Or.inr (Subring.subset_closure ((ubRaw_mk U f⁻¹).mpr ⟨1,h.mono fun i hi => ?_⟩))
      change ‖(f i)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (lt_of_not_ge hi).le)

def ub (x : Ultra U) : Prop := x ∈ bounded U

set_option maxHeartbeats 1500000 in
lemma ub_iff {x : Ultra U} : ub U x ↔ ubRaw U x := by
  refine ⟨fun h => ?_, fun h => Subring.subset_closure h⟩
  change x ∈ Subring.closure {z : Ultra U | ubRaw U z} at h
  refine Subring.closure_induction (p := fun z _ => ubRaw U z)
    (fun _ hz => hz) ?_ ?_ ?_ ?_ ?_ h
  · exact ⟨0,Germ.liftPred_const (p := fun a : ℂ => ‖a‖ ≤ 0) (x := (0:ℂ)) norm_zero.le⟩
  · exact ⟨1,Germ.liftPred_const (p := fun a : ℂ => ‖a‖ ≤ 1) (x := (1:ℂ)) norm_one.le⟩
  · intro x y _ _
    refine Germ.inductionOn₂ x y ?_
    intro f g hf hg
    obtain ⟨a,ha⟩ := (ubRaw_mk U f).mp hf
    obtain ⟨b,hb⟩ := (ubRaw_mk U g).mp hg
    exact (ubRaw_mk U (f+g)).mpr ⟨a+b,(ha.and hb).mono fun i hi =>
      (norm_add_le (f i) (g i)).trans (add_le_add hi.1 hi.2)⟩
  · intro x _
    refine Germ.inductionOn x ?_
    intro f hf
    obtain ⟨a,ha⟩ := (ubRaw_mk U f).mp hf
    exact (ubRaw_mk U (-f)).mpr ⟨a,ha.mono fun i hi => by
      change ‖-f i‖ ≤ a
      rwa [norm_neg]⟩
  · intro x y _ _
    refine Germ.inductionOn₂ x y ?_
    intro f g hf hg
    obtain ⟨a,ha⟩ := (ubRaw_mk U f).mp hf
    obtain ⟨b,hb⟩ := (ubRaw_mk U g).mp hg
    refine (ubRaw_mk U (f*g)).mpr ⟨a*b,(ha.and hb).mono fun i hi => ?_⟩
    change ‖f i * g i‖ ≤ a*b
    rw [norm_mul]
    exact mul_le_mul hi.1 hi.2 (norm_nonneg _) ((norm_nonneg _).trans hi.1)

set_option maxHeartbeats 1500000 in
lemma ub_mk (f : I → ℂ) :
    ub U (f : Ultra U) ↔ ∃ C : ℝ, ∀ᶠ n in U, ‖f n‖ ≤ C :=
  (ub_iff U).trans (ubRaw_mk U f)

def incl : ℂ →+* bounded U where
  toFun x := ⟨Germ.const x, (ub_iff U).mpr ⟨‖x‖,Germ.liftPred_const (p := fun a : ℂ => ‖a‖ ≤ ‖x‖) (x := x) le_rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev C := CommRingCat.of ℂ
abbrev S (I : Type) := CommRingCat.of (I → ℂ)

def diag (I : Type) : C ⟶ S I :=
  CommRingCat.ofHom ({
    toFun := fun x _ => x
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl } : ℂ →+* (I → ℂ))

def ev (i : I) : S I ⟶ C :=
  CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => ℂ) i)

def quot : S I ⟶ CommRingCat.of (Ultra U) :=
  CommRingCat.ofHom (Germ.coeRingHom (U : Filter I))

def inclusion : CommRingCat.of (bounded U) ⟶ CommRingCat.of (Ultra U) :=
  CommRingCat.ofHom (algebraMap (bounded U) (Ultra U))

def embed : C ⟶ CommRingCat.of (bounded U) := CommRingCat.ofHom (incl U)

set_option maxHeartbeats 1500000 in
lemma bounded_limit (f : I → ℂ) (hf : ub U (f : Ultra U)) :
    ∃ z : ℂ, Tendsto f U (𝓝 z) := by
  obtain ⟨r,hr⟩ := (ub_mk U f).mp hf
  have h : Metric.closedBall (0 : ℂ) r ∈ U.map f := by
    change ∀ᶠ i in U, f i ∈ Metric.closedBall (0 : ℂ) r
    exact hr.mono fun i hi => by simpa only [Metric.mem_closedBall, dist_zero_right] using hi
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) r).ultrafilter_le_nhds' _ h
  exact ⟨z,hz⟩

set_option maxHeartbeats 1500000 in
lemma hom_limit {B : CommRingCat.{0}} (β : B ⟶ S I)
    (hβ : ∀ z : B, ub U (quot U (β z))) :
    ∃ b : B ⟶ C, ∀ z : B, Tendsto (fun i => β z i) U (𝓝 (b z)) := by
  choose w hw using fun z => bounded_limit U (β z) (hβ z)
  let ρ : B →+* ℂ :=
    { toFun := w
      map_zero' := by
        apply tendsto_nhds_unique (hw 0)
        rw [map_zero]
        exact tendsto_const_nhds
      map_one' := by
        apply tendsto_nhds_unique (hw 1)
        rw [map_one]
        exact tendsto_const_nhds
      map_add' := by
        intro z t
        apply tendsto_nhds_unique (hw (z+t))
        rw [map_add]
        exact (hw z).add (hw t)
      map_mul' := by
        intro z t
        apply tendsto_nhds_unique (hw (z*t))
        rw [map_mul]
        exact (hw z).mul (hw t) }
  exact ⟨CommRingCat.ofHom ρ,hw⟩

variable {K : CommRingCat.{0}} (κ : K ⟶ C) (X : Over (Spec K))

abbrev Pt := Over.mk (Spec.map κ) ⟶ X

set_option maxHeartbeats 1500000 in
lemma liftToAffine {R B : CommRingCat.{0}} {X : Scheme.{0}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (u : Spec R ⟶ X)
    (hu : Set.range u ⊆ Set.range j) : ∃ a : B ⟶ R, Spec.map a ≫ j = u := by
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j u hu)
  exact ⟨a,by rw [ha, IsOpenImmersion.lift_fac]⟩

set_option maxHeartbeats 1500000 in
lemma series_lift [QuasiCompact X.hom] (x : I → Pt κ X) :
    ∃ y : Spec (S I) ⟶ X.left, y ≫ X.hom = Spec.map (κ ≫ diag I) ∧
    ∀ᶠ i in U, Spec.map (ev i) ≫ y = (x i).left := by
  classical
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let z : Spec (C) := Classical.arbitrary _
  let t : I → X.left := fun n => (x n).left z
  let L := U.map t
  let A := X.left.affineOpenCover
  let B := A.X (A.idx L.lim)
  let j : Spec B ⟶ X.left := A.f (A.idx L.lim)
  have _ : IsOpenImmersion j := by unfold j; infer_instance
  have hj : ∀ᶠ n in U, t n ∈ Set.range j :=
    L.le_nhds_lim (j.isOpenMap.isOpen_range.mem_nhds (A.covers L.lim))
  obtain ⟨s,hs⟩ := Spec.map_surjective (j ≫ X.hom)
  have p (n : I) (hn : t n ∈ Set.range j) :
      ∃ b : B ⟶ C, Spec.map b ≫ j = (x n).left ∧ s ≫ b = κ := by
    obtain ⟨b,hb⟩ := liftToAffine j (x n).left (by
      rintro _ ⟨a,rfl⟩
      rw [Subsingleton.elim a z]
      exact hn)
    refine ⟨b,hb,Spec.map_inj.mp ?_⟩
    rw [Spec.map_comp,hs,← Category.assoc,hb]
    exact Over.w (x n)
  obtain ⟨n₀,hn₀⟩ := hj.exists
  have h (n : I) : ∃ b : B ⟶ C, s ≫ b = κ ∧
      (t n ∈ Set.range j → Spec.map b ≫ j = (x n).left) := by
    by_cases hn : t n ∈ Set.range j
    · obtain ⟨b,hb,hw⟩ := p n hn
      exact ⟨b,hw,fun _ => hb⟩
    · obtain ⟨b,_,hw⟩ := p n₀ hn₀
      exact ⟨b,hw,fun ht => (hn ht).elim⟩
  choose b hw hb using h
  let q : B ⟶ S I := CommRingCat.ofHom (RingHom.pi fun n => (b n).hom)
  have hq : s ≫ q = (κ ≫ diag I) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => funext fun n => ?_)
    exact congrArg (fun m : K ⟶ C => m a) (hw n)
  have hbase : (Spec.map q ≫ j) ≫ X.hom = Spec.map (κ ≫ diag I) := by
    rw [Category.assoc,← hs,← Spec.map_comp,hq]
  refine ⟨_,hbase,hj.mono fun n hn => ?_⟩
  have he : q ≫ ev n = b n := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  rw [← Spec.map_comp_assoc,he,hb n hn]

set_option maxHeartbeats 1500000 in
lemma proper_lift [IsProper X.hom] (y : Spec (S I) ⟶ X.left)
    (hy : y ≫ X.hom = Spec.map (κ ≫ diag I)) :
    ∃ z : Spec (CommRingCat.of (bounded U)) ⟶ X.left,
      Spec.map (inclusion U) ≫ z = Spec.map (quot U) ≫ y := by
  have hu : UniversallyClosed X.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hu
  have hd : diag I ≫ quot U = embed U ≫ inclusion U :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  let s : ValuativeCommSq X.hom := {
    R := bounded U
    K := Ultra U
    i₁ := Spec.map (quot U) ≫ y
    i₂ := Spec.map (κ ≫ embed U)
    commSq := ⟨by
      change (Spec.map (quot U) ≫ y) ≫ X.hom =
        Spec.map (inclusion U) ≫ Spec.map (κ ≫ embed U)
      rw [Category.assoc,hy,← Spec.map_comp,← Spec.map_comp,
        Category.assoc,hd,Category.assoc]⟩ }
  have hl : s.commSq.HasLift := hu.1 s
  exact ⟨s.commSq.lift,s.commSq.fac_left⟩

set_option maxHeartbeats 1500000 in
lemma choose_chart (z : Spec (CommRingCat.of (bounded U)) ⟶ X.left) :
    ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ X.left), IsOpenImmersion j ∧
      ∃ α : B ⟶ CommRingCat.of (bounded U), Spec.map α ≫ j = z := by
  let p := IsLocalRing.closedPoint (bounded U)
  let A := X.left.affineOpenCover
  let j := A.f (A.idx (z p))
  have h : Set.range z ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    exact (IsLocalRing.specializes_closedPoint b).mem_open
      (j.isOpenMap.isOpen_range.preimage z.continuous) (A.covers (z p))
  exact ⟨_,j,inferInstance,liftToAffine j z h⟩

set_option maxHeartbeats 1500000 in
lemma open_reindex (W : Set (Spec (S I))) (hw : IsOpen W)
    (hp : Spec.map (quot U) (⊥ : PrimeSpectrum (Ultra U)) ∈ W) :
    ∃ r : S I ⟶ S I, (r ≫ quot U = quot U) ∧
      (∀ᶠ i in U, r ≫ ev i = ev i) ∧ Set.range (Spec.map r) ⊆ W := by
  classical
  obtain ⟨_,⟨f,rfl⟩,hf,hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := I → ℂ)).isOpen_iff.mp hw _ hp
  have hn : (f : Ultra U) ≠ 0 := by
    intro h
    apply hf
    change quot U f ∈ (⊥ : Ideal (Ultra U))
    exact Ideal.mem_bot.mpr h
  have hh : ∀ᶠ i in U, f i ≠ 0 :=
    (U.em fun i => f i = 0).resolve_left fun he => hn (Germ.coe_eq.mpr he)
  obtain ⟨a,ha⟩ := hh.exists
  let σ : I → I := fun i => if f i ≠ 0 then i else a
  have hσ : ∀ᶠ i in U, σ i = i := hh.mono fun i hi => by simp [σ,hi]
  let r : S I ⟶ S I := CommRingCat.ofHom (RingHom.pi fun i => (ev (σ i)).hom)
  refine ⟨r,CommRingCat.hom_ext (RingHom.ext fun b => ?_),?_,?_⟩
  · exact Germ.coe_eq.mpr (hσ.mono fun i hi => congrArg b hi)
  · refine hσ.mono fun i hi => CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    exact congrArg b hi
  · rintro _ ⟨t,rfl⟩
    apply hsub
    change r f ∉ t.asIdeal
    have hu : IsUnit (r f) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨fun i => (f (σ i))⁻¹,funext fun i => ?_⟩
      change f (σ i) * (f (σ i))⁻¹ = 1
      apply mul_inv_cancel₀
      by_cases h : f i ≠ 0
      · simpa only [show σ i = i by simp [σ,h]] using h
      · simpa only [show σ i = a by simp [σ,h]] using ha
    exact fun ht => t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)

set_option maxHeartbeats 1500000 in
lemma affine_reindex {B : CommRingCat.{0}} (j : Spec B ⟶ X.left)
    [IsOpenImmersion j] (α : B ⟶ CommRingCat.of (bounded U))
    (y : Spec (S I) ⟶ X.left)
    (hy : Spec.map (quot U) ≫ y = Spec.map (inclusion U) ≫ Spec.map α ≫ j) :
    ∃ β : B ⟶ S I, (β ≫ quot U = α ≫ inclusion U) ∧
      ∀ᶠ i in U, Spec.map (β ≫ ev i) ≫ j = Spec.map (ev i) ≫ y := by
  let p : Spec (CommRingCat.of (Ultra U)) := (⊥ : PrimeSpectrum (Ultra U))
  have hp : Spec.map (quot U) p ∈ y ⁻¹' Set.range j := by
    refine ⟨Spec.map α (Spec.map (inclusion U) p),?_⟩
    exact congrArg (fun g : Spec (CommRingCat.of (Ultra U)) ⟶ X.left => g p) hy.symm
  obtain ⟨r,hr,hi,hw⟩ := open_reindex U _ (j.isOpenMap.isOpen_range.preimage y.continuous) hp
  have h : Set.range (Spec.map r ≫ y) ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact hw ⟨x,rfl⟩
  obtain ⟨β,hβ⟩ := liftToAffine j _ h
  refine ⟨β,Spec.map_inj.mp ?_,hi.mono fun i hi' => ?_⟩
  · rw [← cancel_mono j,Spec.map_comp,Spec.map_comp,Category.assoc,hβ,
      ← Spec.map_comp_assoc,hr,hy,Category.assoc]
  · rw [Spec.map_comp,Category.assoc,hβ,← Spec.map_comp_assoc,hi']

set_option maxHeartbeats 1500000 in
lemma compact [IsProper X.hom] (x : I → Pt κ X) :
    ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ X.left), IsOpenImmersion j ∧
      ∃ (b : I → (B ⟶ C)) (b₀ : B ⟶ C),
      (∀ᶠ i in U, Spec.map (b i) ≫ j = (x i).left) ∧
      (∀ z : B, Tendsto (fun i => b i z) U (𝓝 (b₀ z))) ∧
      (Spec.map b₀ ≫ j) ≫ X.hom = Spec.map κ := by
  obtain ⟨y,hy,hx⟩ := series_lift U κ X x
  obtain ⟨z,hz⟩ := proper_lift U κ X y hy
  obtain ⟨B,j,hj,α,rfl⟩ := choose_chart U X z
  obtain ⟨β,hβ,hβ'⟩ := affine_reindex U X j α y hz.symm
  have hu (t : B) : ub U (quot U (β t)) := by
    change ub U ((β ≫ quot U) t)
    rw [hβ]
    exact (α t).property
  obtain ⟨b₀,hb₀⟩ := hom_limit U β hu
  let b := fun i => β ≫ ev i
  have hb : ∀ᶠ i in U, Spec.map (b i) ≫ j = (x i).left :=
    (hβ'.and hx).mono fun _ h => h.1.trans h.2
  refine ⟨B,j,hj,b,b₀,hb,hb₀,?_⟩
  obtain ⟨s,hs⟩ := Spec.map_surjective (j ≫ X.hom)
  rw [Category.assoc,← hs,← Spec.map_comp]
  apply congrArg Spec.map
  refine CommRingCat.hom_ext (RingHom.ext fun t => ?_)
  have h : ∀ᶠ i in U, b i (s t) = κ t := by
    refine hb.mono fun i hi => ?_
    have e : s ≫ b i = κ := by
      apply Spec.map_inj.mp
      rw [Spec.map_comp,hs,← Category.assoc,hi]
      exact Over.w (x i)
    exact congrArg (fun m : K ⟶ C => m t) e
  have hlim : Tendsto (fun i => b i (s t)) U (𝓝 (κ t)) :=
    tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm)
  exact tendsto_nhds_unique (hb₀ (s t)) hlim

end
end MPTLocalCompact

namespace MPTLocalCompact

open Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Topology

noncomputable section

variable {I : Type} (U : Ultrafilter I) {K R T : CommRingCat.{0}} (κ : K ⟶ C)
  (X : Over (Spec K))

def asSchemeHom {Y Z : Over (Spec K)} (a : Y ⟶ Z) : Y.left ⟶ Z.left := a.left

abbrev test (r : K ⟶ R) := Over.mk (Spec.map r)

def link (r : K ⟶ R) (t : K ⟶ T) (g : R ⟶ T) (h : r ≫ g = t) :
    test t ⟶ test r := Over.homMk (Spec.map g) (by
  change Spec.map g ≫ Spec.map r = Spec.map t
  rw [← Spec.map_comp,h])

abbrev obs (i : I) := link (κ ≫ diag I) κ (ev i)
  (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
abbrev generic := link (κ ≫ diag I) (κ ≫ diag I ≫ quot U) (quot U)
  (Category.assoc _ _ _)
abbrev fromIntegral := link (κ ≫ embed U) (κ ≫ diag I ≫ quot U) (inclusion U)
  (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

/-- An affine product of copies of the ground field has a dense set
of the obvious coordinate evaluations. -/
lemma evals_dense {A : Set (Spec (S I))} (hc : IsClosed A)
    (ha : ∀ i : I, Set.range (Spec.map (ev i)) ⊆ A) :
    ∀ p : Spec (S I), p ∈ A := by
  obtain ⟨J,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus A).mp hc
  intro p
  refine (PrimeSpectrum.mem_zeroLocus (R := S I) p J).mpr ?_
  intro f hf
  have hz : f = 0 := by
    funext i
    let x : Spec C := (⊥ : PrimeSpectrum ℂ)
    have hm := ha i (show Spec.map (ev i) x ∈ Set.range (Spec.map (ev i)) from ⟨x,rfl⟩)
    have hfi := (PrimeSpectrum.mem_zeroLocus (R := S I) (Spec.map (ev i) x) J).mp hm hf
    change f i ∈ (⊥ : Ideal ℂ) at hfi
    exact Ideal.mem_bot.mp hfi
  rw [hz]
  exact Ideal.zero_mem _

set_option maxHeartbeats 1500000 in
lemma exact_series [IsSeparated X.hom]
    (y z : test (κ ≫ diag I) ⟶ X) (h : ∀ i : I, obs κ i ≫ y = obs κ i ≫ z) :
    y = z := by
  let e := equalizer.ι y z
  have hu (i : I) : Set.range (Spec.map (ev i)) ⊆ Set.range e.left := by
    let u := equalizer.lift (obs κ i) (h i)
    have he : u ≫ e = obs κ i := equalizer.lift_ι _ _
    rintro _ ⟨x,rfl⟩
    refine ⟨u.left x,?_⟩
    change (u ≫ e).left x = _
    rw [he]
    rfl
  have hs : Surjective e.left :=
    ⟨evals_dense (Scheme.Hom.isClosedEmbedding e.left).isClosed_range hu⟩
  have hred : AlgebraicGeometry.IsReduced (test (κ ≫ diag I)).left := by
    change AlgebraicGeometry.IsReduced (Spec (S I))
    infer_instance
  have := isIso_of_isClosedImmersion_of_surjective e.left
  apply Over.OverMorphism.ext
  rw [← cancel_epi e.left]
  exact congrArg asSchemeHom (equalizer.condition y z)

set_option maxHeartbeats 1500000 in
lemma generic_ext [IsSeparated X.hom]
    (y z : test (κ ≫ diag I) ⟶ X) (h : ∀ᶠ i in U, obs κ i ≫ y = obs κ i ≫ z) :
    generic U κ ≫ y = generic U κ ≫ z := by
  classical
  obtain ⟨a,ha⟩ := h.exists
  let σ : I → I := fun i => if obs κ i ≫ y = obs κ i ≫ z then i else a
  let r : S I ⟶ S I := CommRingCat.ofHom (RingHom.pi fun i => (ev (σ i)).hom)
  let R := link (κ ≫ diag I) (κ ≫ diag I) r
    (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have ho (i : I) : obs κ i ≫ R = obs κ (σ i) := by
    apply Over.OverMorphism.ext
    change Spec.map (ev i) ≫ Spec.map r = Spec.map (ev (σ i))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have he : R ≫ y = R ≫ z := by
    apply exact_series κ X
    intro i
    rw [← Category.assoc,← Category.assoc,ho]
    by_cases hi : obs κ i ≫ y = obs κ i ≫ z
    · simpa only [show σ i = i by simp [σ,hi]] using hi
    · simpa only [show σ i = a by simp [σ,hi]] using ha
  have hg : generic U κ ≫ R = generic U κ := by
    apply Over.OverMorphism.ext
    change Spec.map (quot U) ≫ Spec.map r = Spec.map (quot U)
    rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f => ?_))
    exact Germ.coe_eq.mpr (h.mono fun i hi => congrArg f (show σ i = i by simp [σ,hi]))
  calc
    generic U κ ≫ y = (generic U κ ≫ R) ≫ y := by rw [hg]
    _ = (generic U κ ≫ R) ≫ z := by rw [Category.assoc,he,Category.assoc]
    _ = generic U κ ≫ z := by rw [hg]

set_option maxHeartbeats 1500000 in
lemma integral_ext [IsSeparated X.hom]
    (u v : test (κ ≫ embed U) ⟶ X)
    (h : fromIntegral U κ ≫ u = fromIntegral U κ ≫ v) : u = v := by
  let s : ValuativeCommSq X.hom := {
    R := bounded U
    K := Ultra U
    i₁ := Spec.map (inclusion U) ≫ u.left
    i₂ := Spec.map (κ ≫ embed U)
    commSq := ⟨by
      change (Spec.map (inclusion U) ≫ u.left) ≫ X.hom = _
      exact (Category.assoc _ _ _).trans (congrArg (fun t => Spec.map (inclusion U) ≫ t) (Over.w u))⟩ }
  have hu : Subsingleton s.commSq.LiftStruct := IsSeparated.valuativeCriterion X.hom s
  let a : s.commSq.LiftStruct := ⟨u.left,rfl,Over.w u⟩
  let b : s.commSq.LiftStruct :=
    ⟨v.left,congrArg asSchemeHom h.symm,Over.w v⟩
  apply Over.OverMorphism.ext
  exact congrArg (fun t : s.commSq.LiftStruct => t.l) (hu.elim a b)

variable [IsProper X.hom]

set_option maxHeartbeats 1500000 in
lemma realize_exists (x : I → Pt κ X) :
    ∃ u : test (κ ≫ embed U) ⟶ X,
    ∃ y : test (κ ≫ diag I) ⟶ X,
    fromIntegral U κ ≫ u = generic U κ ≫ y ∧
    ∀ᶠ i in U, obs κ i ≫ y = x i := by
  obtain ⟨y,hy,hx⟩ := series_lift U κ X x
  have hu : UniversallyClosed X.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hu
  let a : test (κ ≫ diag I) ⟶ X := Over.homMk y hy
  let s : ValuativeCommSq X.hom := {
    R := bounded U
    K := Ultra U
    i₁ := (generic U κ ≫ a).left
    i₂ := Spec.map (κ ≫ embed U)
    commSq := ⟨(Over.w (generic U κ ≫ a)).trans (Over.w (fromIntegral U κ)).symm⟩ }
  have hl : s.commSq.HasLift := hu.1 s
  refine ⟨Over.homMk s.commSq.lift s.commSq.fac_right,a,
    Over.OverMorphism.ext s.commSq.fac_left,hx.mono fun _ e => Over.OverMorphism.ext e⟩

def realize (x : I → Pt κ X) : test (κ ≫ embed U) ⟶ X :=
  (realize_exists U κ X x).choose

set_option maxHeartbeats 1500000 in
lemma realize_spec (x : I → Pt κ X) :
    ∃ y : test (κ ≫ diag I) ⟶ X,
    fromIntegral U κ ≫ realize U κ X x = generic U κ ≫ y ∧
    ∀ᶠ i in U, obs κ i ≫ y = x i :=
  (realize_exists U κ X x).choose_spec

set_option maxHeartbeats 1500000 in
lemma realize_unique (x : I → Pt κ X)
    (u : test (κ ≫ embed U) ⟶ X) (y : test (κ ≫ diag I) ⟶ X)
    (hu : fromIntegral U κ ≫ u = generic U κ ≫ y)
    (hx : ∀ᶠ i in U, obs κ i ≫ y = x i) : realize U κ X x = u := by
  obtain ⟨z,hz,hz'⟩ := realize_spec U κ X x
  apply integral_ext U κ X
  rw [hz,hu]
  exact generic_ext U κ X z y ((hz'.and hx).mono fun _ hi => hi.1.trans hi.2.symm)

variable (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
  (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) =
    @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))

include hG in
set_option maxHeartbeats 1500000 in
lemma realize_add (x y : I → Pt κ X) :
    let _ := G (test κ)
    let _ := G (test (κ ≫ embed U))
    realize U κ X (fun i => x i + y i) = realize U κ X x + realize U κ X y := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  obtain ⟨s,hs,hs'⟩ := realize_spec U κ X x
  obtain ⟨t,ht,ht'⟩ := realize_spec U κ X y
  have hadd {Y Z : Over (Spec K)} (f : Y ⟶ Z) (a b : Z ⟶ X) :
      f ≫ (a + b) = f ≫ a + f ≫ b := hG Y Z f a b
  apply realize_unique U κ X _ _ (s + t)
  · rw [hadd,hadd,hs,ht]
  · filter_upwards [hs',ht'] with i hi hj
    rw [hadd,hi,hj]

end
end MPTLocalCompact

namespace MPTLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} (U : Ultrafilter I)

set_option maxHeartbeats 1500000 in
lemma represent (z : bounded U) : ∃ f : I → ℂ, quot U f = z.val := by
  refine Germ.inductionOn z.val ?_
  exact fun f => ⟨f,rfl⟩

def reprU (z : bounded U) : I → ℂ := (represent U z).choose

set_option maxHeartbeats 1500000 in
lemma reprU_spec (z : bounded U) : quot U (reprU U z) = z.val :=
  (represent U z).choose_spec

set_option maxHeartbeats 1500000 in
lemma reprU_limit (z : bounded U) : ∃ t : ℂ, Tendsto (reprU U z) U (𝓝 t) := by
  apply bounded_limit U
  change ub U (quot U (reprU U z))
  rw [reprU_spec]
  exact z.property

def st (z : bounded U) : ℂ := (reprU_limit U z).choose

set_option maxHeartbeats 1500000 in
lemma st_limit (z : bounded U) (f : I → ℂ) (h : quot U f = z.val) :
    Tendsto f U (𝓝 (st U z)) := by
  refine ((reprU_limit U z).choose_spec).congr' ?_
  exact Germ.coe_eq.mp ((reprU_spec U z).trans h.symm)

def standard : CommRingCat.of (bounded U) ⟶ C :=
  CommRingCat.ofHom ({
    toFun := st U
    map_zero' := tendsto_nhds_unique (st_limit U 0 (fun _ => 0) rfl) tendsto_const_nhds
    map_one' := tendsto_nhds_unique (st_limit U 1 (fun _ => 1) rfl) tendsto_const_nhds
    map_add' := by
      intro x y
      have h : quot U (reprU U x + reprU U y) = (x+y : bounded U).val := by
        rw [map_add,reprU_spec,reprU_spec]
        rfl
      exact tendsto_nhds_unique (st_limit U (x+y) _ h)
        (((reprU_limit U x).choose_spec).add (reprU_limit U y).choose_spec)
    map_mul' := by
      intro x y
      have h : quot U (reprU U x * reprU U y) = (x*y : bounded U).val := by
        rw [map_mul,reprU_spec,reprU_spec]
        rfl
      exact tendsto_nhds_unique (st_limit U (x*y) _ h)
        (((reprU_limit U x).choose_spec).mul (reprU_limit U y).choose_spec) } : bounded U →+* ℂ)

set_option maxHeartbeats 1500000 in
lemma std_const (z : ℂ) : standard U (embed U z) = z :=
  tendsto_nhds_unique (st_limit U (embed U z) (fun _ => z) rfl) tendsto_const_nhds

set_option maxHeartbeats 1500000 in
lemma std_loc : IsLocalHom (standard U).hom :=
  IsLocalHom.of_surjective _ fun z => ⟨embed U z,std_const U z⟩

variable {K : CommRingCat.{0}} (κ : K ⟶ C) (X : Over (Spec K))

def residue := link (κ ≫ embed U) κ (standard U)
  (CommRingCat.hom_ext (RingHom.ext fun t => std_const U (κ t)))

def limPt [IsProper X.hom] (x : I → Pt κ X) : Pt κ X :=
  residue U κ ≫ realize U κ X x

set_option maxHeartbeats 1500000 in
lemma affine_above {B : CommRingCat.{0}} (j : Spec B ⟶ X.left)
    [IsOpenImmersion j] (u : test (κ ≫ embed U) ⟶ X)
    (b : B ⟶ C) (h : Spec.map b ≫ j = (residue U κ ≫ u).left) :
    ∃ α : B ⟶ CommRingCat.of (bounded U), Spec.map α ≫ j = u.left ∧
      α ≫ standard U = b := by
  have _ : IsLocalHom (standard U).hom := std_loc U
  have hz : u.left (IsLocalRing.closedPoint (bounded U)) ∈ Set.range j := by
    let t := IsLocalRing.closedPoint ℂ
    refine ⟨Spec.map b t,?_⟩
    change (Spec.map b ≫ j) t = _
    rw [h]
    change u.left (Spec.map (standard U) (IsLocalRing.closedPoint ℂ)) = _
    rw [Spec_closedPoint]
  obtain ⟨α,hα⟩ := liftToAffine j u.left (by
    rintro _ ⟨z,rfl⟩
    exact (IsLocalRing.specializes_closedPoint z).mem_open
      (j.isOpenMap.isOpen_range.preimage u.left.continuous) hz)
  refine ⟨α,hα,Spec.map_inj.mp ?_⟩
  rw [← cancel_mono j,Spec.map_comp,Category.assoc,hα,h]
  rfl

set_option maxHeartbeats 1500000 in
lemma coordinates [IsProper X.hom] (x : I → Pt κ X)
    {B : CommRingCat.{0}} (j : Spec B ⟶ X.left) [IsOpenImmersion j]
    (b : B ⟶ C) (h : Spec.map b ≫ j = (limPt U κ X x).left) :
    ∃ (α : B ⟶ CommRingCat.of (bounded U)) (β : B ⟶ S I),
      Spec.map α ≫ j = (realize U κ X x).left ∧
      α ≫ standard U = b ∧
      β ≫ quot U = α ≫ inclusion U ∧
      (∀ᶠ i in U, Spec.map (β ≫ ev i) ≫ j = (x i).left) ∧
      (∀ t : B, Tendsto (fun i => β t i) U (𝓝 (b t))) := by
  obtain ⟨α,hα,hb⟩ := affine_above U κ X j (realize U κ X x) b h
  obtain ⟨y,hy,he⟩ := realize_spec U κ X x
  have hg : Spec.map (quot U) ≫ y.left = Spec.map (inclusion U) ≫ Spec.map α ≫ j := by
    rw [hα]
    exact congrArg asSchemeHom hy.symm
  obtain ⟨β,hβ,hi⟩ := affine_reindex U X j α y.left hg
  refine ⟨α,β,hα,hb,hβ,?_,?_⟩
  · filter_upwards [hi,he] with i ha hc
    exact ha.trans (congrArg asSchemeHom hc)
  · intro t
    rw [← hb]
    exact st_limit U (α t) (β t) (congrArg (fun g : B ⟶ CommRingCat.of (Ultra U) => g t) hβ)

end
end MPTLocalCompact
