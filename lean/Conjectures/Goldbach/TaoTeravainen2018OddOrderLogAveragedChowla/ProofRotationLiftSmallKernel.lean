import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofLocallyCompactRotationLift
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareTypeRootInduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStationaryPairPowers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTowerFiniteStage

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G H : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

/-- Translate a single local continuous section across a compact base.
A finite cover and compact parameter space give one Borel section
everywhere, without requiring any global continuous section. -/
theorem borel_lift_of_local_section (p : H →* G) (hp : Surjective p) (θ : G → H)
    (V : Set G) (hV : IsOpen V) (h1 : 1 ∈ V) (hθ : ∀ s ∈ V, ContinuousAt θ s ∧ p (θ s) = s) :
    ∃ j : G → H, Measurable j ∧ RightInverse j p := by
  classical
  obtain ⟨K,hK,h1K,hKV⟩ := exists_compact_subset hV h1
  let U (g : G) := (fun y : G => g⁻¹*y) ⁻¹' interior K
  have ho (g : G) : IsOpen (U g) := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hc : (univ : Set G) ⊆ ⋃ g, U g := fun y _ => mem_iUnion.mpr ⟨y,by
    change y⁻¹*y ∈ interior K
    rwa [inv_mul_cancel]⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let D : Type _ := F × K
  let r (z : D) := z.1.val*z.2.val
  have hr : Surjective r := by
    intro y
    obtain ⟨g,hg⟩ := mem_iUnion.mp (hF (mem_univ y))
    obtain ⟨hgF,hgy⟩ := mem_iUnion.mp hg
    exact ⟨(⟨g,hgF⟩,⟨g⁻¹*y,interior_subset hgy⟩),mul_inv_cancel_left _ _⟩
  let : Nonempty D := ⟨(hr 1).choose⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hrc : Continuous r := (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨s,hs,hrs⟩ := exists_borel_section_of_compact hrc hr
  choose b hb using hp
  let v (z : D) := b z.1.val * θ z.2.val
  have hθK : Continuous (fun z : K => θ z.val) := continuousOn_iff_continuous_domRestrict.mp (fun x hx => (hθ x (hKV hx)).1.continuousWithinAt)
  have hv : Continuous v := ((continuous_of_discreteTopology (f := fun i : F => b i.val)).comp continuous_fst).mul (hθK.comp continuous_snd)
  refine ⟨v ∘ s,hv.measurable.comp hs,fun y => ?_⟩
  change p (b (s y).1.val * θ (s y).2.val) = y
  rw [map_mul,hb,(hθ _ (hKV (s y).2.property)).2]
  exact hrs y

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)

/-- The actual time is a lift, with commutation constant one. -/
def scalarTimeLift : rotationLiftGroup a f := ⟨(⟨f,a⟩,1),by
  change _ = verticalPhase G Circle 1 * _
  rw [map_one,one_mul]⟩

theorem lift_phase_product (g h : rotationLiftGroup a f) :
    (g*h).val.1.left =ᵐ[compactHaarProbability G] fun x => g.val.1.left x * h.val.1.left (g.val.1.right*x) :=
  (AEEqFun.coeFn_mul _ _).trans ((EventuallyEq.rfl (f := (g.val.1.left : G → Circle))).mul (haarPhaseAction_ae G Circle _ _))

/-- The difference between doing time after a lift and the section
at the next base point lies in the kernel. The multiplication convention
is the right motion action. -/
def liftSectionIncrement (j : G → rotationLiftGroup a f) (hj : RightInverse j (liftBase a f)) (y : G) :
    scalarLiftKernel a f := ⟨j y * scalarTimeLift a f * (j (y*a))⁻¹,by
  change liftBase a f (j y * scalarTimeLift a f * (j (y*a))⁻¹) = 1
  rw [map_mul,map_mul,map_inv,hj,hj]
  exact mul_inv_cancel _⟩

/-- For a Borel section there is a joint representative such that almost
every origin separately intertwines time for almost every base parameter.
Only the generator equation is used to select the origin. -/
theorem lift_section_time_equation (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (j : G → rotationLiftGroup a f) (hj : RightInverse j (liftBase a f))
    (hm : @Measurable G (rotationLiftGroup a f) _ (borel _) j) :
    ∃ J : G × G → Circle, Measurable J ∧
      (∀ y : G, (fun x => J (y,x)) =ᵐ[compactHaarProbability G] (j y).val.1.left) ∧
      ∀ᵐ x₀ ∂compactHaarProbability G, ∀ᵐ y ∂compactHaarProbability G,
        J (y,x₀)*f (y*x₀) = kernelEvaluation a f hE x₀ (liftSectionIncrement a f j hj y)*J (y*a,x₀) := by
  borelize ↥(rotationLiftGroup a f)
  borelize (HaarPhase G Circle)
  let μ := compactHaarProbability G
  let b (y : G) := (j y).val.1.left
  have hb : Measurable b := ((continuous_circleMotion_left G).comp
    (continuous_fst.comp continuous_subtype_val)).measurable.comp hm
  obtain ⟨J,hJ,he⟩ := joint_circle_phase_representative μ b hb
  let k := liftSectionIncrement a f j hj
  have hk : Measurable k := ((hm.mul measurable_const).mul ((hm.comp (measurable_mul_const a)).inv)).subtype_mk
  have hfixed (y : G) : ∀ᵐ x ∂μ, J (y,x)*f (y*x) = kernelEvaluation a f hE x (k y)*J (y*a,x) := by
    have hprod : j y * scalarTimeLift a f = (k y).val * j (y*a) := (inv_mul_cancel_right _ _).symm
    have hright := lift_phase_product a f (k y).val (j (y*a))
    have hleft := lift_phase_product a f (j y) (scalarTimeLift a f)
    rw [hprod] at hleft
    have hbase : (j y).val.1.right = y := hj y
    have hkernel : (k y).val.val.1.right = 1 := (k y).property
    filter_upwards [hleft,hright,he y,he (y*a),kernelContinuousPhase_ae a f hE (k y)] with x hl hr h₁ h₂ hc
    change J (y,x) = (j y).val.1.left x at h₁
    change J (y*a,x) = (j (y*a)).val.1.left x at h₂
    change kernelEvaluation a f hE x (k y) = (k y).val.val.1.left x at hc
    change _ = (j y).val.1.left x * f ((j y).val.1.right*x) at hl
    simpa only [hbase,hkernel,one_mul,h₁,h₂,hc] using hl.symm.trans hr
  refine ⟨J,hJ,he,?_⟩
  apply (Measure.ae_ae_comm (μ := μ) (ν := μ) (p := fun y x => J (y,x)*f (y*x) =
    kernelEvaluation a f hE x (k y)*J (y*a,x)) (measurableSet_eq_fun
    (hJ.mul (f.measurable.comp (measurable_fst.mul measurable_snd)))
    (((continuous_kernelEvaluation a f hE).measurable.comp ((hk.comp measurable_fst).prodMk measurable_snd)).mul
      (hJ.comp ((measurable_fst.mul measurable_const).prodMk measurable_snd))))).mp
  exact ae_of_all _ hfixed

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype ι] (a : G) (f : ι → HaarPhase G Circle)

/-- The joint lift group keeps an explicit copy of the base so that
the empty vertical tuple also gives the correct group. -/
def synchronizedLifts : Subgroup (G × ((i : ι) → rotationLiftGroup a (f i))) where
  carrier := {z | ∀ i, liftBase a (f i) (z.2 i) = z.1}
  one_mem' := fun _ => map_one _
  mul_mem' := fun {_ _} hx hy i => (map_mul _ _ _).trans (congrArg₂ (·*·) (hx i) (hy i))
  inv_mem' := fun {_} hx i => (map_inv _ _).trans (congrArg Inv.inv (hx i))

omit [Fintype ι] in
theorem synchronizedLifts_isClosed : IsClosed (synchronizedLifts a f : Set (G × ((i : ι) → rotationLiftGroup a (f i)))) := by
  change IsClosed {z : G × ((i : ι) → rotationLiftGroup a (f i)) | ∀ i, liftBase a (f i) (z.2 i) = z.1}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq ((continuous_liftBase a (f i)).comp ((continuous_apply i).comp continuous_snd)) continuous_fst

theorem synchronizedLifts_locally_compact (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (hs : ∀ i, Surjective (liftBase a (f i))) : LocallyCompactSpace (synchronizedLifts a f) := by
  let (i : ι) : LocallyCompactSpace (rotationLiftGroup a (f i)) := scalar_lift_locally_compact a _ hE (hs i)
  exact (synchronizedLifts_isClosed a f).locallyCompactSpace

abbrev synchronizedBase : synchronizedLifts a f →* G := (MonoidHom.fst _ _).comp (synchronizedLifts a f).subtype

abbrev synchronizedCoordinate (i : ι) : synchronizedLifts a f →* rotationLiftGroup a (f i) :=
  (Pi.evalMonoidHom (fun i => rotationLiftGroup a (f i)) i).comp ((MonoidHom.snd _ _).comp (synchronizedLifts a f).subtype)

def synchronizedVertical : (ι → Circle) →* synchronizedLifts a f where
  toFun z := ⟨(1,fun i => liftVertical a (f i) (z i)),fun _ => rfl⟩
  map_one' := Subtype.ext (Prod.ext rfl (funext (fun _ => map_one _)))
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm (funext (fun _ => map_mul _ _ _)))

omit [Fintype ι] in
theorem synchronizedVertical_central (z : ι → Circle) (g : synchronizedLifts a f) : Commute (synchronizedVertical a f z) g := by
  apply Subtype.ext
  exact Prod.ext ((one_mul _).trans (mul_one _).symm) (funext fun i => (liftVertical_commute a (f i) (z i) (g.val.2 i)).eq)

omit [Fintype ι] in
theorem continuous_synchronizedVertical : Continuous (synchronizedVertical a f) :=
  (continuous_const.prodMk (continuous_pi fun i => (continuous_liftVertical a (f i)).comp (continuous_apply i))).subtype_mk _

def synchronizedTime : synchronizedLifts a f := ⟨(a,fun i => scalarTimeLift a (f i)),fun _ => rfl⟩

/-- Borel scalar sections assemble to one measurable section of the
synchronized group. This construction also works for dimension zero. -/
theorem synchronized_borel_section (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (hs : ∀ i, Surjective (liftBase a (f i))) :
    ∃ j : G → synchronizedLifts a f, @Measurable G (synchronizedLifts a f) _ (borel _) j ∧ RightInverse j (synchronizedBase a f) := by
  classical
  let (i : ι) : MeasurableSpace (rotationLiftGroup a (f i)) := borel _
  let (i : ι) : BorelSpace (rotationLiftGroup a (f i)) := ⟨rfl⟩
  have hex (i : ι) := exists_continuous_local_lift a (f i) hE (hs i)
  choose θ V hV h1 _ hθ using hex
  choose s hm hr using fun i => borel_lift_of_local_section (liftBase a (f i)) (hs i) (θ i) (V i) (hV i) (h1 i) (hθ i)
  let j (y : G) : synchronizedLifts a f := ⟨(y,fun i => s i y),fun i => hr i y⟩
  refine ⟨j,?_,fun _ => rfl⟩
  have h : Measurable (fun y => (y,fun i => s i y)) := measurable_id.prodMk (Measurable.of_eval hm)
  rw [←BorelSpace.measurable_eq (α := ↥(synchronizedLifts a f))]
  exact h.subtype_mk

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype ι] (a : G) (f : ι → HaarPhase G Circle)

omit [Fintype ι] in
/-- The genuine vertical torus is connected and lies in the identity
component of the synchronized lift group. -/
theorem synchronizedVertical_in_component : (synchronizedVertical a f).range ≤
    Subgroup.connectedComponentOfOne (synchronizedLifts a f) :=
  (isPreconnected_range (continuous_synchronizedVertical a f)).subset_connectedComponent ⟨1,map_one _⟩

/-- A connected base neighborhood lifts by the actual local sections.
Every sufficiently small displacement of such a lift is vertical, so
the identity component of the synchronized group is open. -/
theorem synchronized_component_open (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (hs : ∀ i, Surjective (liftBase a (f i)))
    (hb : ∀ O : Set G, O ∈ 𝓝 1 → ∃ C : Set G, C ∈ 𝓝 1 ∧ IsPreconnected C ∧ C ⊆ O) :
    IsOpen (Subgroup.connectedComponentOfOne (synchronizedLifts a f) : Set (synchronizedLifts a f)) := by
  classical
  let H : Type _ := synchronizedLifts a f
  let p := synchronizedBase a f
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  choose θ V hO h1 hθ1 hθ using fun i => exists_continuous_local_lift a (f i) hE (hs i)
  let O := ⋂ i, V i
  obtain ⟨C,hCn,hCc,hCO⟩ := hb O ((isOpen_iInter_of_finite hO).mem_nhds (mem_iInter.mpr h1))
  let β (y : C) : H := ⟨(y.val,fun i => θ i y.val),fun i => (hθ i _ (mem_iInter.mp (hCO y.property) i)).2⟩
  have hβ : Continuous β := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.prodMk
    apply continuous_pi
    intro i
    exact continuous_iff_continuousAt.mpr fun y =>
      ((hθ i y.val (mem_iInter.mp (hCO y.property) i)).1.comp continuous_subtype_val.continuousAt)
  let y₁ : C := ⟨1,mem_of_mem_nhds hCn⟩
  have hβ₁ : β y₁ = 1 := Subtype.ext (Prod.ext rfl (funext hθ1))
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc
  have hβC : range β ⊆ connectedComponent (1:H) :=
    (isPreconnected_range hβ).subset_connectedComponent ⟨y₁,hβ₁⟩
  let δ (i : ι) (h : H) := synchronizedCoordinate a f i h*(θ i (p h))⁻¹
  have hδ₁ (i : ι) : δ i 1 = 1 := by simp only [δ,map_one,hθ1,inv_one,mul_one]
  have hδ (i : ι) : ContinuousAt (δ i) 1 := by
    have hi : Continuous (synchronizedCoordinate a f i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    have ht : ContinuousAt (θ i) (p 1) := (map_one p).symm ▸ (hθ i 1 (h1 i)).1
    exact hi.continuousAt.mul ((ht.comp hp.continuousAt).inv)
  have hn (i : ι) : ∀ᶠ h : H in 𝓝 1, liftMean a (f i) (δ i h) ≠ 0 :=
    ((continuous_liftMean a (f i)).continuousAt.comp (hδ i)).eventually_ne (by rw [Function.comp_apply,hδ₁,liftMean_one]; exact one_ne_zero)
  have hpc : ∀ᶠ h : H in 𝓝 1, p h ∈ C := hp.continuousAt.preimage_mem_nhds ((map_one p).symm ▸ hCn)
  apply Subgroup.isOpen_of_mem_nhds (g := (1:H))
  filter_upwards [hpc,Filter.eventually_all.mpr hn] with h hc hn'
  let s := β ⟨p h,hc⟩
  have hd (i : ι) : liftBase a (f i) (δ i h) = 1 := by
    change liftBase a (f i) (_*(θ i (p h))⁻¹) = 1
    rw [map_mul,map_inv,(hθ i _ (mem_iInter.mp (hCO hc) i)).2]
    have hh : liftBase a (f i) (synchronizedCoordinate a f i h) = p h := h.property i
    rw [hh,mul_inv_cancel]
  choose v hv using fun i => lift_eq_vertical_of_nonzero_mean a (f i) hE (δ i h) (hd i) (hn' i)
  have he : h*s⁻¹ = synchronizedVertical a f v := by
    apply Subtype.ext
    exact Prod.ext (mul_inv_cancel _) (funext hv)
  have ht : synchronizedVertical a f v*s = h := by rw [←he,inv_mul_cancel_right]
  rw [←ht]
  exact (Subgroup.connectedComponentOfOne H).mul_mem (synchronizedVertical_in_component a f ⟨v,rfl⟩)
    (hβC ⟨⟨p h,hc⟩,rfl⟩)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [SecondCountableTopology H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [mB : MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (p : H →* B) (e : p.ker →* V) (z : V →* p.ker)
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]
  [MeasurableSpace.CountablySeparated (H ⧸ liftOriginLattice p e)]

/-- The measurable gauge identity at time one yields a measured
conjugacy at every integer time. The same isomorphism intertwines the
whole central fiber action pointwise. -/
theorem coset_cocycle_conjugacy (hz : LeftInverse e z) (hzc : Continuous z) (he : Continuous e)
    (hc : ∀ u (g : H), Commute (z u).val g)
    (j : B → H) (hj : Measurable j) (hr : RightInverse j p) (τ : H) (a x₀ : B) (ha : p τ = a)
    (D : StrictFactorCocycle (haarRotation a) mB V) (w : B → V) (hw : Measurable w)
    (h : ∀ᵐ y ∂compactHaarProbability B, w y*D.val 1 (y*x₀) =
      e (liftCosetIncrement p j hr τ y)*w (y*a)) :
    let ρ := (compactHaarProbability B).prod (compactHaarProbability V)
    let T := D.groupLift (compactHaarProbability V)
    ∃ (E : (B × V) ≃ᵐ (H ⧸ liftOriginLattice p e)) (ν : Measure (H ⧸ liftOriginLattice p e)),
      MeasurePreserving E ρ ν ∧ (∀ g : H, MeasurePreserving (fun q => g • q) ν ν) ∧
      (∀ᵐ r ∂ρ, ∀ k : ℤ, E (T.shift k r) = (τ⁻¹)^k • E r) ∧
      (∀ (r : B × V) (v : V), E (r.1,r.2*v) = (z v).val⁻¹ • E r) := by
  let ρ := (compactHaarProbability B).prod (compactHaarProbability V)
  let T := D.groupLift (compactHaarProbability V)
  let π := liftCosetCoordinates p e z j
  let ν := ρ.map π
  obtain ⟨F,hF⟩ := liftCoset_measurable_equiv p e z hz hzc j hj hr
  have hπ : Measurable π := measurable_liftCosetCoordinates p e z hzc j hj
  have hFπ : (F : (B × V) → _) = π := funext hF
  have hFμ : MeasurePreserving F ρ ν := ⟨F.measurable,by rw [hFπ]⟩
  have hν (g : H) : MeasurePreserving (fun q : H ⧸ liftOriginLattice p e => g • q) ν ν := by
    simpa only [inv_inv] using liftCoset_invariant p e z hz hzc he j hj hr g⁻¹
  let S := skewOriginChange x₀ w hw
  let E := S.symm.trans F
  have hS : MeasurePreserving S ρ ρ := skewOriginChange_preserves x₀ w hw
  let U : StationaryIntAction (H ⧸ liftOriginLattice p e) ν := {
    shift k q := (τ⁻¹)^k • q
    shift_zero := fun _ => by simp
    shift_add := fun _ _ _ => by rw [zpow_add,mul_smul]
    preserves := fun k => hν _ }
  have hES (r : B × V) : E (S r) = π r := by
    change F (S.symm (S r)) = π r
    rw [S.symm_apply_apply,hFπ]
  have hfst : MeasurePreserving Prod.fst ρ (compactHaarProbability B) := measurePreserving_fst
  have ht : ∀ᵐ r ∂ρ, E (T.shift 1 (S r)) = U.shift 1 (E (S r)) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae h] with r hr'
    let k := e (liftCosetIncrement p j hr τ r.1)
    have H₁ : T.shift 1 (S r) = S (r.1*a,r.2*k) := by
      apply Prod.ext
      · change a^((1:ℤ))*(r.1*x₀) = (r.1*a)*x₀
        rw [zpow_one]
        ac_rfl
      · change D.val 1 (r.1*x₀)*(r.2*w r.1) = (r.2*k)*w (r.1*a)
        change w r.1*D.val 1 (r.1*x₀) = k*w (r.1*a) at hr'
        calc
          _ = r.2*(w r.1*D.val 1 (r.1*x₀)) := by ac_rfl
          _ = _ := by rw [hr']; ac_rfl
    rw [H₁,hES,hES]
    change π (r.1*a,r.2*k) = (τ⁻¹)^((1:ℤ)) • π r
    rw [zpow_one,liftCosetCoordinates_translation p e z hz j hr τ r.1 r.2,ha]
  have ht' : ∀ᵐ r ∂ρ, E (T.shift 1 r) = U.shift 1 (E r) := by
    filter_upwards [(MeasurePreserving.symm S hS).quasiMeasurePreserving.ae ht] with r hr'
    simpa only [S.apply_symm_apply] using hr'
  refine ⟨E,ν,hFμ.comp (MeasurePreserving.symm S hS),hν,T.intertwines_all_of_one U E ht',?_⟩
  intro r v
  let x := r.1*x₀⁻¹
  let b := r.2/w x
  change F (x,(r.2*v)/w x) = (z v).val⁻¹ • F (x,b)
  rw [hFπ]
  have heq : (r.2*v)/w x = b*v := by simp only [b,div_eq_mul_inv]; ac_rfl
  rw [heq]
  have hk : (z (b*v)).val*j x = ((z b).val*j x)*(z v).val := by
    rw [map_mul,Subgroup.coe_mul,mul_assoc,(hc v (j x)).eq,mul_assoc]
  change QuotientGroup.mk (((z (b*v)).val*j x)⁻¹) = _
  rw [hk,mul_inv_rev]
  rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter Topology
open scoped Topology

noncomputable section

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype ι] (a : G) (f : ι → HaarPhase G Circle)
  (hE : Ergodic (fun x => a*x) (compactHaarProbability G))

abbrev synchronizedKernel := (synchronizedBase a f).ker

def kernelCoordinate (i : ι) : synchronizedKernel a f →* scalarLiftKernel a (f i) :=
  ((synchronizedCoordinate a f i).comp (synchronizedKernel a f).subtype).codRestrict _ (fun k =>
    (k.val.property i).trans k.property)

omit [Fintype ι] in
theorem continuous_kernelCoordinate (i : ι) : Continuous (kernelCoordinate a f i) :=
  ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

def synchronizedEvaluation (x : G) : synchronizedKernel a f →* (ι → Circle) :=
  MonoidHom.pi (fun i => (kernelEvaluation a (f i) hE x).comp (kernelCoordinate a f i))

omit [Fintype ι] in
set_option maxHeartbeats 1200000 in
theorem continuous_synchronizedEvaluation (x : G) : Continuous (synchronizedEvaluation a f hE x) := by
  apply continuous_pi
  intro i
  let u : scalarLiftKernel a (f i) → scalarLiftKernel a (f i) × G := fun k => (k,x)
  have hu : Continuous u := continuous_id.prodMk continuous_const
  have h := (continuous_kernelEvaluation a (f i) hE).comp hu
  exact h.comp (continuous_kernelCoordinate a f i)

def synchronizedKernelVertical : (ι → Circle) →* synchronizedKernel a f := (synchronizedVertical a f).codRestrict _ (fun _ => rfl)

omit [Fintype ι] in
theorem synchronizedEvaluation_vertical (x : G) : LeftInverse (synchronizedEvaluation a f hE x) (synchronizedKernelVertical a f) :=
  fun z => funext fun i => kernelEvaluation_vertical a (f i) hE x (z i)

def synchronizedLattice (x : G) : Subgroup (synchronizedLifts a f) :=
  liftOriginLattice (synchronizedBase a f) (synchronizedEvaluation a f hE x)

omit [Fintype ι] in
theorem synchronizedLattice_closed (x : G) : IsClosed (synchronizedLattice a f hE x : Set (synchronizedLifts a f)) :=
  liftOriginLattice_closed _ _ (continuous_fst.comp continuous_subtype_val) (continuous_synchronizedEvaluation a f hE x)

theorem synchronizedLattice_discrete (x : G) : DiscreteTopology (synchronizedLattice a f hE x) := by
  let E := synchronizedEvaluation a f hE x
  let φ (i : ι) (k : E.ker) : scalarKernelLattice a (f i) hE x := ⟨kernelCoordinate a f i k.val,congrFun k.property i⟩
  have hc (i : ι) : Continuous (φ i) := ((continuous_kernelCoordinate a f i).comp continuous_subtype_val).subtype_mk _
  let (i : ι) : DiscreteTopology (scalarKernelLattice a (f i) hE x) := scalarKernelLattice_discrete a (f i) hE x
  have : DiscreteTopology E.ker := by
    apply discreteTopology_of_isOpen_singleton_one
    have hEq : ({1} : Set E.ker) = ⋂ i, (φ i) ⁻¹' {1} := by
      ext k
      simp only [mem_singleton_iff,mem_iInter,mem_preimage]
      constructor
      · rintro rfl i
        rfl
      · intro h
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext k.val.property (funext (fun i => congrArg (fun u : scalarKernelLattice a (f i) hE x => u.val.val) (h i)))
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (hc i)
  exact liftOriginLattice_discrete _ E

theorem synchronizedCoset_compact (hs : ∀ i, Surjective (liftBase a (f i))) (x : G) :
    CompactSpace (synchronizedLifts a f ⧸ synchronizedLattice a f hE x) := by
  let : LocallyCompactSpace (synchronizedLifts a f) := synchronizedLifts_locally_compact a f hE hs
  let p := synchronizedBase a f
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  obtain ⟨_,_,hr⟩ := synchronized_borel_section a f hE hs
  exact liftCoset_compact p _ (synchronizedKernelVertical a f) (synchronizedEvaluation_vertical a f hE x)
    ((continuous_synchronizedVertical a f).subtype_mk _) hr.surjective (p.isOpenMap_of_sigmaCompact hr.surjective hp)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype ι] (a : G) (f : ι → HaarPhase G Circle)
  (hE : Ergodic (fun x => a*x) (compactHaarProbability G))

/-- One origin and one measurable torus gauge compare the actual time
action with the action on the lattice cosets, simultaneously for all the
vertical coordinates. No common point is chosen for uncountably many
elements of the acting group. -/
theorem synchronized_time_gauge (j : G → synchronizedLifts a f) (hj : RightInverse j (synchronizedBase a f))
    (hm : @Measurable G (synchronizedLifts a f) _ (borel _) j) :
    ∃ (x₀ : G) (w : G → ι → Circle), Measurable w ∧ ∀ᵐ y ∂compactHaarProbability G,
      w y * (fun i => f i (y*x₀)) = synchronizedEvaluation a f hE x₀
        (liftCosetIncrement (synchronizedBase a f) j hj (synchronizedTime a f) y) * w (y*a) := by
  classical
  let (i : ι) : MeasurableSpace (rotationLiftGroup a (f i)) := borel _
  let (i : ι) : BorelSpace (rotationLiftGroup a (f i)) := ⟨rfl⟩
  borelize ↥(synchronizedLifts a f)
  let b (i : ι) (y : G) := synchronizedCoordinate a f i (j y)
  have hb (i : ι) : Measurable (b i) := by
    have hc : Continuous (synchronizedCoordinate a f i) := (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact hc.measurable.comp hm
  have hr (i : ι) : RightInverse (b i) (liftBase a (f i)) := fun y => ((j y).property i).trans (hj y)
  choose J hJ _ hi using fun i => lift_section_time_equation a (f i) hE (b i) (hr i) (hb i)
  obtain ⟨x₀,h₀⟩ := (ae_all_iff.mpr hi).exists
  let w (y : G) (i : ι) := J i (y,x₀)
  refine ⟨x₀,w,Measurable.of_eval (fun i => (hJ i).comp (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [ae_all_iff.mpr h₀] with y hy
  exact funext fun i => hy i

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise Real

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)

/-- Over a common kernel of finitely many characters of the base, the actual
scalar CL projection has a continuous homomorphic section taking values in
any prescribed identity neighborhood. -/
theorem finite_kernel_small_lift (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (hsur : Surjective (liftBase a f)) {O : Set (rotationLiftGroup a f)} (hO : O ∈ 𝓝 1) :
    ∃ (F : Finset (ContinuousMonoidHom G Circle))
      (φ : ContinuousMonoidHom (finiteCharacterMap F).ker (rotationLiftGroup a f)),
      ∀ u, liftBase a f (φ u) = u.val ∧ φ u ∈ O := by
  let j : ContinuousMonoidHom Circle (rotationLiftGroup a f) :=
    ⟨liftVertical a f,continuous_liftVertical a f⟩
  exact finite_kernel_scalar_section (liftBase a f) j (liftVertical_injective a f) (fun _ => rfl)
    (liftVertical_commute a f) (liftMean a f) (continuous_liftMean a f) (liftMean_one a f)
    (lift_kernel_scalar a f hE) (exists_continuous_local_lift a f hE hsur) hO

end

end OddLogChowla

end
