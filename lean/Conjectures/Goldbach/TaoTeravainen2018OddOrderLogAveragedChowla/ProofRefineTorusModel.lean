import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofArbitraryCosetOrbitStatistics
import Mathlib.GroupTheory.QuotientGroup.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofFiniteCharacterQuotient
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRebasedCornerProjections
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSynchronizedCommutators

section

namespace OddLogChowla

open Set Function Filter Topology

noncomputable section

variable {B ι : Type*} [Group B] [TopologicalSpace B] [Fintype ι]

/-- Every compact subgroup of a group embedded continuously and
injectively in a finite torus has connected identity neighborhoods. -/
theorem embedded_torus_subgroup_neighborhoods (p : B →* (ι → Circle))
    (hp : Continuous p) (hinj : Injective p) (R : Subgroup B) [CompactSpace R]
    (O : Set R) (hO : O ∈ 𝓝 1) :
    ∃ W : Set R, W ∈ 𝓝 1 ∧ IsPreconnected W ∧ W ⊆ O := by
  let f := p.comp R.subtype
  let S := f.range
  have hf : Continuous f := hp.comp continuous_subtype_val
  have hS : IsClosed (S : Set (ι → Circle)) := (isCompact_range hf).isClosed
  let E₀ : R ≃ S := Equiv.ofBijective f.rangeRestrict ⟨fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)),
    f.rangeRestrict_surjective⟩
  let E : R ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := E₀) (hf.subtype_mk _)
  have h1 : E 1 = 1 := map_one f.rangeRestrict
  have h1' : E.symm 1 = 1 := E.injective (by rw [E.apply_symm_apply,h1])
  have hO' : E.symm ⁻¹' O ∈ 𝓝 1 := E.symm.continuous.continuousAt.preimage_mem_nhds (h1'.symm ▸ hO)
  obtain ⟨W,hW,hc,hsub⟩ := closed_torus_connected_neighborhoods S hS hO'
  refine ⟨E.symm '' W,?_,hc.image _ E.symm.continuous.continuousOn,image_subset_iff.mpr hsub⟩
  have him : E.symm '' W = E ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change E (E.symm y) ∈ W
      rwa [E.apply_symm_apply]
    · intro hx
      exact ⟨E x,hx,E.symm_apply_apply _⟩
  rw [him]
  exact E.continuous.continuousAt.preimage_mem_nhds (h1.symm ▸ hW)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory

noncomputable section

/-- The finite toral quotient data used by orbit estimates. The time
and starting point are chosen after the presentation, which permits
different signed times on the factors of a product. -/
structure ToralCosetPresentation where
  H : Type
  [groupH : Group H]
  [topH : TopologicalSpace H]
  [topGroupH : IsTopologicalGroup H]
  [hausdorffH : T2Space H]
  [countH : SecondCountableTopology H]
  [measH : MeasurableSpace H]
  [borelH : BorelSpace H]
  B : Type
  [groupB : CommGroup B]
  [metricB : MetricSpace B]
  [topGroupB : IsTopologicalGroup B]
  [compactB : CompactSpace B]
  [measB : MeasurableSpace B]
  [borelB : BorelSpace B]
  I : Type
  [finI : Fintype I]
  J : Type
  [finJ : Fintype J]
  embed : B →* (J → Circle)
  embed_continuous : Continuous embed
  embed_injective : Injective embed
  p : H →* B
  projection_continuous : Continuous p
  local_section : HasLocalGroupSection p
  j : B → H
  section_measurable : Measurable j
  section_right : RightInverse j p
  e : p.ker →* (I → Circle)
  evaluation_continuous : Continuous e
  z : (I → Circle) →* p.ker
  vertical_left : LeftInverse e z
  vertical_continuous : Continuous z
  central : ∀ v, (z v).val ∈ Subgroup.center H
  derived : commutator H ≤ (p.ker.subtype.comp z).range
  compact_cosets : CompactSpace (H ⧸ liftOriginLattice p e)

instance ToralCosetPresentation.groupHInstance :
    (self : ToralCosetPresentation) → Group self.H := @ToralCosetPresentation.groupH
instance ToralCosetPresentation.topHInstance :
    (self : ToralCosetPresentation) → TopologicalSpace self.H := @ToralCosetPresentation.topH
instance ToralCosetPresentation.topGroupHInstance :
    ∀ (self : ToralCosetPresentation), IsTopologicalGroup self.H := @ToralCosetPresentation.topGroupH
instance ToralCosetPresentation.hausdorffHInstance :
    ∀ (self : ToralCosetPresentation), T2Space self.H := @ToralCosetPresentation.hausdorffH
instance ToralCosetPresentation.countHInstance :
    ∀ (self : ToralCosetPresentation), SecondCountableTopology self.H := @ToralCosetPresentation.countH
instance ToralCosetPresentation.measHInstance :
    (self : ToralCosetPresentation) → MeasurableSpace self.H := @ToralCosetPresentation.measH
instance ToralCosetPresentation.borelHInstance :
    ∀ (self : ToralCosetPresentation), BorelSpace self.H := @ToralCosetPresentation.borelH
instance ToralCosetPresentation.groupBInstance :
    (self : ToralCosetPresentation) → CommGroup self.B := @ToralCosetPresentation.groupB
instance ToralCosetPresentation.metricBInstance :
    (self : ToralCosetPresentation) → MetricSpace self.B := @ToralCosetPresentation.metricB
instance ToralCosetPresentation.topGroupBInstance :
    ∀ (self : ToralCosetPresentation), IsTopologicalGroup self.B := @ToralCosetPresentation.topGroupB
instance ToralCosetPresentation.compactBInstance :
    ∀ (self : ToralCosetPresentation), CompactSpace self.B := @ToralCosetPresentation.compactB
instance ToralCosetPresentation.measBInstance :
    (self : ToralCosetPresentation) → MeasurableSpace self.B := @ToralCosetPresentation.measB
instance ToralCosetPresentation.borelBInstance :
    ∀ (self : ToralCosetPresentation), BorelSpace self.B := @ToralCosetPresentation.borelB
instance ToralCosetPresentation.finIInstance :
    (self : ToralCosetPresentation) → Fintype self.I := @ToralCosetPresentation.finI
instance ToralCosetPresentation.finJInstance :
    (self : ToralCosetPresentation) → Fintype self.J := @ToralCosetPresentation.finJ

namespace ToralCosetPresentation

abbrev Q (M : ToralCosetPresentation) := M.H ⧸ liftOriginLattice M.p M.e

theorem orbit_statistics (M : ToralCosetPresentation) (τ : M.H) (x : M.Q) (F : C(M.Q,ℂ)) :
    IntegerDilationCancellation (fun n : ℕ => (F ((τ^n)⁻¹ • x)).re) ∧
      ∀ d : ℕ, 0 < d → HasIntegerMean (fun n : ℕ => (F ((τ^(d*n))⁻¹ • x)).re) := by
  let : IsClosed (liftOriginLattice M.p M.e : Set M.H) := liftOriginLattice_closed M.p M.e M.projection_continuous M.evaluation_continuous
  let : CompactSpace M.Q := M.compact_cosets
  let : MeasurableSpace M.Q := borel M.Q
  let : BorelSpace M.Q := ⟨rfl⟩
  apply arbitrary_coset_orbit_statistics M.p M.e M.z M.projection_continuous M.local_section M.evaluation_continuous
    M.vertical_left M.vertical_continuous M.central M.j M.section_measurable M.section_right M.derived τ _ x F
  let R := (Subgroup.zpowers (M.p τ)).topologicalClosure
  let : CompactSpace R := isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  exact embedded_torus_subgroup_neighborhoods M.embed M.embed_continuous M.embed_injective R

end ToralCosetPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology

noncomputable section

variable {G H B D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

def productCosetHomeomorph (A : Subgroup G) (B : Subgroup H) :
    (G × H) ⧸ A.prod B ≃ₜ (G ⧸ A) × (H ⧸ B) where
  toEquiv := QuotientGroup.prodEquiv A B
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk (QuotientGroup.continuous_mk.comp continuous_snd))
  continuous_invFun := by
    rw [←(QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    exact QuotientGroup.continuous_mk

theorem productCosetHomeomorph_smul (A : Subgroup G) (B : Subgroup H) (g : G × H) (x : (G × H) ⧸ A.prod B) :
    productCosetHomeomorph A B (g • x) =
      (g.1 • (productCosetHomeomorph A B x).1,g.2 • (productCosetHomeomorph A B x).2) := by
  induction x using Quotient.inductionOn' with | _ h => rfl

theorem coset_chart_of_product_lattice (A : Subgroup G) (B : Subgroup H) (L : Subgroup (G × H)) (hL : L = A.prod B) :
    ∃ E : (G × H) ⧸ L ≃ₜ (G ⧸ A) × (H ⧸ B), ∀ (g : G × H) x, E (g • x) = (g.1 • (E x).1,g.2 • (E x).2) := by
  subst L
  exact ⟨productCosetHomeomorph A B,productCosetHomeomorph_smul A B⟩

variable [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem HasLocalGroupSection.prod (p : G →* B) (q : H →* D) (hp : HasLocalGroupSection p) (hq : HasLocalGroupSection q) :
    HasLocalGroupSection (p.prodMap q) := by
  obtain ⟨U,hU,s,hs,h1,hr⟩ := hp
  obtain ⟨V,hV,t,ht,h2,ht'⟩ := hq
  let W := U ×ˢ V
  have hW : W ∈ 𝓝 (1 : B × D) := prod_mem_nhds hU hV
  let a (w : W) : U := ⟨w.val.1,w.property.1⟩
  let b (w : W) : V := ⟨w.val.2,w.property.2⟩
  exact ⟨W,hW,fun w => (s (a w),t (b w)),
    (hs.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (ht.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)),Prod.ext h1 h2,
    fun w => Prod.ext (hr (a w)) (ht' (b w))⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

noncomputable section

variable {ι κ : Type*}

def joinCircleCoordinates : ((ι → Circle) × (κ → Circle)) →* (ι ⊕ κ → Circle) where
  toFun v := Sum.elim v.1 v.2
  map_one' := funext fun i => by cases i <;> rfl
  map_mul' v w := funext fun i => by cases i <;> rfl

theorem joinCircleCoordinates_continuous : Continuous (joinCircleCoordinates (ι := ι) (κ := κ)) :=
  continuous_pi fun i => by
    cases i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd

theorem joinCircleCoordinates_injective : Injective (joinCircleCoordinates (ι := ι) (κ := κ)) :=
  fun _ _ he => Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun i => congrFun he (.inr i))

namespace ToralCosetPresentation

variable (M N : ToralCosetPresentation)

abbrev productProjection := M.p.prodMap N.p

def productKernelFst : (productProjection M N).ker →* M.p.ker where
  toFun k := ⟨k.val.1,congrArg Prod.fst k.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def productKernelSnd : (productProjection M N).ker →* N.p.ker where
  toFun k := ⟨k.val.2,congrArg Prod.snd k.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def productEvaluation : (productProjection M N).ker →* (M.I ⊕ N.I → Circle) :=
  joinCircleCoordinates.comp ((M.e.comp (productKernelFst M N)).prod (N.e.comp (productKernelSnd M N)))

theorem productEvaluation_continuous : Continuous (productEvaluation M N) :=
  joinCircleCoordinates_continuous.comp ((M.evaluation_continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
    (N.evaluation_continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))

def productVertical : (M.I ⊕ N.I → Circle) →* (productProjection M N).ker where
  toFun v :=
    let a := M.z (fun i => v (.inl i))
    let b := N.z (fun i => v (.inr i))
    ⟨(a.val,b.val),Prod.ext a.property b.property⟩
  map_one' := Subtype.ext (Prod.ext (congrArg (fun k : M.p.ker => k.val) (map_one M.z))
    (congrArg (fun k : N.p.ker => k.val) (map_one N.z)))
  map_mul' _ _ := Subtype.ext (Prod.ext (congrArg (fun k : M.p.ker => k.val) (map_mul M.z _ _))
    (congrArg (fun k : N.p.ker => k.val) (map_mul N.z _ _)))

theorem productVertical_continuous : Continuous (productVertical M N) :=
  (((continuous_subtype_val.comp M.vertical_continuous).comp (continuous_pi fun i => continuous_apply (Sum.inl i : M.I ⊕ N.I))).prodMk
    ((continuous_subtype_val.comp N.vertical_continuous).comp (continuous_pi fun i => continuous_apply (Sum.inr i : M.I ⊕ N.I)))).subtype_mk _

theorem productVertical_left : LeftInverse (productEvaluation M N) (productVertical M N) := by
  intro v
  funext i
  cases i with
  | inl i => exact congrFun (M.vertical_left (fun j => v (.inl j))) i
  | inr i => exact congrFun (N.vertical_left (fun j => v (.inr j))) i

theorem productVertical_central (v : M.I ⊕ N.I → Circle) : (productVertical M N v).val ∈ Subgroup.center (M.H × N.H) :=
  Subgroup.mem_center_iff.mpr fun h => Prod.ext
    (Subgroup.mem_center_iff.mp (M.central (fun i => v (.inl i))) h.1)
    (Subgroup.mem_center_iff.mp (N.central (fun i => v (.inr i))) h.2)

theorem productVertical_derived : commutator (M.H × N.H) ≤
    ((productProjection M N).ker.subtype.comp (productVertical M N)).range := by
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  obtain ⟨v,hv⟩ := M.derived (Subgroup.commutator_mem_commutator (Subgroup.mem_top g.1) (Subgroup.mem_top h.1))
  obtain ⟨w,hw⟩ := N.derived (Subgroup.commutator_mem_commutator (Subgroup.mem_top g.2) (Subgroup.mem_top h.2))
  exact ⟨joinCircleCoordinates (v,w),Prod.ext hv hw⟩

theorem product_lattice_eq : liftOriginLattice (productProjection M N) (productEvaluation M N) =
    (liftOriginLattice M.p M.e).prod (liftOriginLattice N.p N.e) := by
  ext g
  constructor
  · rintro ⟨k,hk,rfl⟩
    have he : productEvaluation M N k = 1 := hk
    exact ⟨⟨productKernelFst M N k,funext fun i => congrFun he (.inl i),rfl⟩,
      ⟨productKernelSnd M N k,funext fun i => congrFun he (.inr i),rfl⟩⟩
  · rintro ⟨⟨a,ha,hav⟩,⟨b,hb,hbv⟩⟩
    let k : (productProjection M N).ker := ⟨(a.val,b.val),Prod.ext a.property b.property⟩
    refine ⟨k,?_,Prod.ext hav hbv⟩
    change productEvaluation M N k = 1
    funext i
    cases i with
    | inl i => exact congrFun (show M.e a = 1 from ha) i
    | inr i => exact congrFun (show N.e b = 1 from hb) i

end ToralCosetPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla.ToralCosetPresentation

open Function Set

noncomputable section

variable (M N : ToralCosetPresentation)

abbrev product : ToralCosetPresentation where
  H := M.H × N.H
  B := M.B × N.B
  I := M.I ⊕ N.I
  J := M.J ⊕ N.J
  embed := joinCircleCoordinates.comp (M.embed.prodMap N.embed)
  embed_continuous := joinCircleCoordinates_continuous.comp (M.embed_continuous.prodMap N.embed_continuous)
  embed_injective := joinCircleCoordinates_injective.comp (M.embed_injective.prodMap N.embed_injective)
  p := productProjection M N
  projection_continuous := M.projection_continuous.prodMap N.projection_continuous
  local_section := M.local_section.prod M.p N.p N.local_section
  j := Prod.map M.j N.j
  section_measurable := M.section_measurable.prodMap N.section_measurable
  section_right := fun y => Prod.ext (M.section_right y.1) (N.section_right y.2)
  e := productEvaluation M N
  evaluation_continuous := productEvaluation_continuous M N
  z := productVertical M N
  vertical_left := productVertical_left M N
  vertical_continuous := productVertical_continuous M N
  central := productVertical_central M N
  derived := productVertical_derived M N
  compact_cosets := by
    let : CompactSpace M.Q := M.compact_cosets
    let : CompactSpace N.Q := N.compact_cosets
    obtain ⟨E,_⟩ := coset_chart_of_product_lattice _ _ _ (product_lattice_eq M N)
    exact E.symm.surjective.compactSpace E.symm.continuous

/-- The product presentation retains both original starting points and
the exact action of each factor. -/
theorem product_chart : ∃ E : (M.product N).Q ≃ₜ (M.Q × N.Q), ∀ (g : M.H × N.H) x,
    E (g • x) = (g.1 • (E x).1,g.2 • (E x).2) :=
  coset_chart_of_product_lattice _ _ _ (product_lattice_eq M N)

end

end OddLogChowla.ToralCosetPresentation

end

section

namespace OddLogChowla

open MeasureTheory Function Set

noncomputable section

variable {G Y ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MetricSpace Y] [CompactSpace Y] [Finite ι]

/-- Simultaneous uniform approximation by continuous functions on a single
finite-character quotient of the fiber. Averaging over its kernel preserves
the original supremum bound. The base coordinate is a parameter. -/
theorem vertical_finite_character_approximation (f : ι → C(Y × G,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (b : ι → C(Y × FiniteCharacterImage F,ℂ)),
      (∀ i y g, ‖b i (y,finiteCharacterProjection F g) - f i (y,g)‖ < ε) ∧
      (∀ i p, ‖b i p‖ ≤ ‖f i‖) := by
  classical
  borelize G
  let τ (u : G) (p : Y × G) : Y × G := (p.1,u*p.2)
  obtain ⟨F,hF⟩ := finite_kernel_uniform_orbits f τ (by dsimp [uncurry,τ]; fun_prop)
    (fun x => by simp [τ]) (half_pos hε)
  let N := (finiteCharacterMap F).ker
  let : CompactSpace N := isCompact_iff_compactSpace.mp
    ((isClosed_eq (finiteCharacterMap_continuous F) continuous_const).isCompact)
  let γ := compactHaarProbability N
  let A (i : ι) (p : Y × G) := ∫ u : N, f i (p.1,(u:G)*p.2) ∂γ
  have hA (i : ι) : Continuous (A i) := by
    have h : Continuous (uncurry (fun (p : Y × G) (u : N) => f i (p.1,(u:G)*p.2))) := by
      unfold uncurry
      fun_prop
    simpa only [A,Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := γ) h (isCompact_univ : IsCompact (univ : Set N))
  have hinv (i : ι) (y : Y) (g : G) (a : N) : A i (y,(a:G)*g) = A i (y,g) := by
    simpa only [A,Subgroup.coe_mul,mul_assoc] using integral_mul_right_eq_self (μ := γ)
      (fun u : N => f i (y,(u:G)*g)) a
  let π := finiteCharacterProjection F
  have hπ : Surjective π := (finiteCharacterMap F).rangeRestrict_surjective
  let s := surjInv hπ
  have hs := rightInverse_surjInv hπ
  have he (i : ι) (y : Y) (g : G) : A i (y,s (π g)) = A i (y,g) := by
    have hh : finiteCharacterMap F (s (π g)) = finiteCharacterMap F g := congrArg Subtype.val (hs (π g))
    let a : N := ⟨s (π g)/g,by change finiteCharacterMap F _ = 1; rw [map_div,hh,div_self']⟩
    simpa [a] using hinv i y g a
  let p : Y × G → Y × FiniteCharacterImage F := Prod.map id π
  have hq : Topology.IsQuotientMap p := .of_surjective_continuous (Surjective.prodMap surjective_id hπ)
    (continuous_id.prodMap (finiteCharacterProjection_continuous F))
  let b (i : ι) : C(Y × FiniteCharacterImage F,ℂ) := ⟨fun z => A i (z.1,s z.2),by
    apply hq.continuous_iff.mpr
    convert hA i using 1
    funext z
    exact he i z.1 z.2⟩
  refine ⟨F,b,?_,?_⟩
  · intro i y g
    change ‖A i (y,s (π g)) - f i (y,g)‖ < ε
    rw [he]
    have hint : Integrable (fun u : N => f i (y,(u:G)*g)) γ := by
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      fun_prop
    have hid : A i (y,g) - f i (y,g) = ∫ u : N, (f i (y,(u:G)*g) - f i (y,g)) ∂γ := by
      simp [A,integral_sub hint (integrable_const _)]
    rw [hid]
    have hh := norm_integral_le_of_norm_le_const (μ := γ) (f := fun u : N => f i (y,(u:G)*g) - f i (y,g))
      (ae_of_all _ fun u => (hF u.val u.property i (y,g)).le)
    exact (by simpa using hh : ‖∫ u : N, (f i (y,(u:G)*g) - f i (y,g)) ∂γ‖ ≤ ε/2).trans_lt (half_lt_self hε)
  · intro i z
    change ‖∫ u : N, f i (z.1,(u:G)*s z.2) ∂γ‖ ≤ ‖f i‖
    simpa using norm_integral_le_of_norm_le_const (μ := γ) (f := fun u : N => f i (z.1,(u:G)*s z.2))
      (ae_of_all _ fun u => (f i).norm_coe_le_norm _)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {G Y ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MetricSpace Y] [CompactSpace Y] [Finite ι]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y]

/-- One finite vertical quotient approximates a whole family of bounded
measurable observations, with continuous unit-disk readouts and any prescribed
positive L¹ error for each observation. -/
theorem measurable_vertical_character_approximation (ν : Measure (Y × G)) [IsProbabilityMeasure ν]
    (f : ι → Y × G → ℂ) (hf : ∀ i, AEStronglyMeasurable (f i) ν)
    (hb : ∀ i, ∀ᵐ x ∂ν, ‖f i x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (b : ι → C(Y × FiniteCharacterImage F,ℂ)),
      (∀ i p, ‖b i p‖ ≤ 1) ∧ ∀ i,
        (∫ z, ‖f i z - b i (z.1,finiteCharacterProjection F z.2)‖ ∂ν) < ε := by
  choose g hg herr using fun i => continuous_disk_approximation ν (hf i) (hb i) (show 0 < ε/3 by positivity)
  obtain ⟨F,b,ha,hb'⟩ := vertical_finite_character_approximation g (show 0 < ε/3 by positivity)
  refine ⟨F,b,fun i z => (hb' i z).trans (hg i),fun i => ?_⟩
  let B (z : Y × G) := b i (z.1,finiteCharacterProjection F z.2)
  have hB : Continuous B := (b i).continuous.comp (continuous_fst.prodMk ((finiteCharacterProjection_continuous F).comp continuous_snd))
  have hBi := hB.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)
  have hfi : Integrable (f i) ν := memLp_one_iff_integrable.mp (MemLp.of_bound (hf i) 1 (hb i))
  have hgi := (g i).continuous.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)
  have herr' : (∫ z, ‖g i z - B z‖ ∂ν) ≤ ε/3 := by
    have h := integral_mono_ae (hgi.sub hBi).norm (integrable_const (μ := ν) (ε/3))
      (ae_of_all _ fun z => by
        change ‖g i z - B z‖ ≤ ε/3
        rw [norm_sub_rev]
        exact (ha i z.1 z.2).le)
    simpa using h
  calc
    _ ≤ ∫ z, ‖f i z - g i z‖ + ‖g i z - B z‖ ∂ν :=
      integral_mono_ae (hfi.sub hBi).norm ((hfi.sub hgi).norm.add (hgi.sub hBi).norm)
        (ae_of_all _ fun z => by simpa only [Pi.sub_apply,dist_eq_norm] using dist_triangle (f i z) (g i z) (B z))
    _ = _ := integral_add (hfi.sub hgi).norm (hgi.sub hBi).norm
    _ < ε := by linarith [herr i]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}
  {A : AbelianQuadraticCover T S} {M : KroneckerRotationModel T} (L : QuadraticTorusModel A M)

/-- Add prescribed base characters while retaining the torus, its gauge, and
the strict rotation cocycle pulled back by coordinate restriction. -/
def QuadraticTorusModel.enlarge (J : Finset (ContinuousMonoidHom M.Group Circle)) : QuadraticTorusModel A M := by
  classical
  let B := L.base ∪ J
  let i : L.base ⊆ B := Finset.subset_union_left
  let q := finiteCharacterRestriction i
  let τ := haarRotation (finiteCharacterProjection B M.generator)
  let D : StrictFactorCocycle τ (inferInstance : MeasurableSpace (FiniteCharacterImage B)) (Fin L.dim → Circle) := {
    val := fun k y => L.cocycle.val k (q y)
    measurable := fun k => (L.cocycle.measurable k).comp (finiteCharacterRestriction_continuous i).measurable
    add := fun k l y => by
      rw [L.cocycle.add]
      change L.cocycle.val l ((finiteCharacterProjection L.base M.generator)^k*q y)*_ =
        L.cocycle.val l (q ((finiteCharacterProjection B M.generator)^k*y))*_
      rw [map_mul,map_zpow]
      rfl }
  exact ⟨L.dim,L.coordinates,L.onto,B,L.gauge,L.measurable_gauge,D,L.equation⟩

/-- A finite family of continuous readouts before the gauge can again be
read continuously in some enlarged model, with arbitrarily small L¹ error.
The gauged readout on the entire base is measurable, so it is approximated
after changing coordinates. -/
theorem QuadraticTorusModel.approximate_readouts {ι : Type*} [Finite ι]
    (F : Finset (ContinuousMonoidHom A.Fiber Circle))
    (σ : ContinuousMonoidHom (Fin L.dim → Circle) (FiniteCharacterImage F))
    (hσ : ∀ v, σ (tupleCharacterMap L.coordinates v) = finiteCharacterProjection F v)
    (b : ι → C(M.Group × FiniteCharacterImage F,ℂ)) (hb : ∀ i z, ‖b i z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset (ContinuousMonoidHom M.Group Circle))
      (c : ι → C(FiniteCharacterImage (L.enlarge J).base × (Fin (L.enlarge J).dim → Circle),ℂ)),
      (∀ i z, ‖c i z‖ ≤ 1) ∧ ∀ i, (∫ z, ‖b i (M.code z.1,finiteCharacterProjection F z.2) -
        c i ((L.enlarge J).factorMap z)‖ ∂μ.prod (compactHaarProbability A.Fiber)) < ε := by
  classical
  let ρ := μ.prod (compactHaarProbability A.Fiber)
  let p (z : X × A.Fiber) := (L.gauge (M.code z.1)*tupleCharacterMap L.coordinates z.2,M.code z.1)
  have hp : Measurable p := (((L.measurable_gauge.comp M.projects.measurable).comp measurable_fst).mul
    ((tupleCharacterMap L.coordinates).continuous.measurable.comp measurable_snd)).prodMk (M.projects.measurable.comp measurable_fst)
  let η := ρ.map p
  let : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let w (i : ι) (u : (Fin L.dim → Circle) × M.Group) := b i (u.2,σ ((L.gauge u.2)⁻¹*u.1))
  have hw (i : ι) : Measurable (w i) := (b i).continuous.measurable.comp
    (measurable_snd.prodMk (σ.continuous.measurable.comp ((L.measurable_gauge.comp measurable_snd).inv.mul measurable_fst)))
  obtain ⟨J,v,hv,he⟩ := measurable_vertical_character_approximation η w (fun i => (hw i).aestronglyMeasurable)
    (fun i => ae_of_all _ (fun u => hb i _)) hε
  let B := L.base ∪ J
  let j : J ⊆ B := Finset.subset_union_right
  let q := finiteCharacterRestriction j
  let c (i : ι) : C(FiniteCharacterImage B × (Fin L.dim → Circle),ℂ) :=
    ⟨fun z => v i (z.2,q z.1),(v i).continuous.comp (continuous_snd.prodMk ((finiteCharacterRestriction_continuous j).comp continuous_fst))⟩
  refine ⟨J,c,fun i z => hv i _,fun i => ?_⟩
  let e (u : (Fin L.dim → Circle) × M.Group) := ‖w i u - v i (u.1,finiteCharacterProjection J u.2)‖
  have hem : Measurable e := ((hw i).sub ((v i).continuous.measurable.comp
    (measurable_fst.prodMk ((finiteCharacterProjection_continuous J).measurable.comp measurable_snd)))).norm
  calc
    _ = ∫ z, e (p z) ∂ρ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by
        change ‖b i (M.code z.1,finiteCharacterProjection F z.2) - v i ((p z).1,q (finiteCharacterProjection B (M.code z.1)))‖ =
          ‖b i (M.code z.1,σ ((L.gauge (M.code z.1))⁻¹*(L.gauge (M.code z.1)*tupleCharacterMap L.coordinates z.2))) -
          v i ((p z).1,finiteCharacterProjection J (M.code z.1))‖
        rw [inv_mul_cancel_left,hσ]; rfl)
    _ = ∫ u, e u ∂η := (integral_map hp.aemeasurable hem.aestronglyMeasurable).symm
    _ < ε := he i

end

end OddLogChowla

end
