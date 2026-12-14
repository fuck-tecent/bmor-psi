import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Mathlib.Topology.LocalAtTarget
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Covering.Quotient

section

namespace OddLogChowla

open MeasureTheory Function Set

noncomputable section

variable (G : Type*) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The strong topology on circle motions records the multiplier in L² and the
base translation in the original compact group. -/
instance circleMotionMetric : MetricSpace (HaarPhaseMotion G Circle) :=
  MetricSpace.induced SemidirectProduct.equivProd SemidirectProduct.equivProd.injective inferInstance

theorem circleMotion_isometry :
    Isometry (SemidirectProduct.equivProd : HaarPhaseMotion G Circle ≃ HaarPhase G Circle × G) := fun _ _ => rfl

instance circleMotion_complete : CompleteSpace (HaarPhaseMotion G Circle) := by
  apply (completeSpace_iff_isComplete_range (circleMotion_isometry G).isUniformInducing).mpr
  rw [Equiv.range_eq_univ]
  exact isComplete_univ

instance circleMotion_secondCountable : SecondCountableTopology (HaarPhaseMotion G Circle) :=
  (circleMotion_isometry G).isEmbedding.isInducing.secondCountableTopology

theorem continuous_circleMotion_left : Continuous (SemidirectProduct.left : HaarPhaseMotion G Circle → HaarPhase G Circle) :=
  continuous_fst.comp (circleMotion_isometry G).continuous

theorem continuous_circleMotion_right : Continuous (SemidirectProduct.right : HaarPhaseMotion G Circle → G) :=
  continuous_snd.comp (circleMotion_isometry G).continuous

instance circleMotion_topologicalGroup : IsTopologicalGroup (HaarPhaseMotion G Circle) where
  continuous_mul := by
    let L := continuous_circleMotion_left G
    let R := continuous_circleMotion_right G
    apply (circleMotion_isometry G).isEmbedding.isInducing.continuous_iff.mpr
    exact ((L.comp continuous_fst).mul (continuous_circlePhase_translation.comp ((R.comp continuous_fst).prodMk (L.comp continuous_snd)))).prodMk
      ((R.comp continuous_fst).mul (R.comp continuous_snd))
  continuous_inv := by
    let L := continuous_circleMotion_left G
    let R := continuous_circleMotion_right G
    apply (circleMotion_isometry G).isEmbedding.isInducing.continuous_iff.mpr
    exact (continuous_circlePhase_translation.comp (R.inv.prodMk L.inv)).prodMk R.inv

theorem continuous_verticalPhase : Continuous (verticalPhase G Circle) := by
  apply (circleMotion_isometry G).isEmbedding.isInducing.continuous_iff.mpr
  exact (continuous_circlePhaseConst (compactHaarProbability G)).prodMk continuous_const

variable {G} (a : G) (f : HaarPhase G Circle)

/-- The commutation equation is closed in the strong motion topology. -/
theorem rotationLiftGroup_isClosed : IsClosed (rotationLiftGroup a f : Set (HaarPhaseMotion G Circle × Circle)) := by
  let F : HaarPhaseMotion G Circle := ⟨f,a⟩
  change IsClosed {p : HaarPhaseMotion G Circle × Circle | p.1 * F = verticalPhase G Circle p.2 * (F * p.1)}
  exact isClosed_eq (continuous_fst.mul continuous_const) (((continuous_verticalPhase G).comp continuous_snd).mul (continuous_const.mul continuous_fst))

instance rotationLiftGroup_complete : CompleteSpace (rotationLiftGroup a f) :=
  (rotationLiftGroup_isClosed a f).completeSpace_coe

theorem continuous_rotationLiftParameters : Continuous (rotationLiftParameters a f) :=
  ((continuous_circleMotion_right G).comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)

abbrev liftBase : rotationLiftGroup a f →* G := (MonoidHom.fst G Circle).comp (rotationLiftParameters a f)

def liftMean (h : rotationLiftGroup a f) : ℂ := circlePhaseMean (compactHaarProbability G) h.val.1.left

theorem continuous_liftMean : Continuous (liftMean a f) :=
  (continuous_circlePhaseMean _).comp ((continuous_circleMotion_left G).comp (continuous_fst.comp continuous_subtype_val))

theorem liftMean_one : liftMean a f 1 = 1 := circlePhaseMean_one _

theorem continuous_liftBase : Continuous (liftBase a f) := continuous_fst.comp (continuous_rotationLiftParameters a f)

/-- The central circle inside the actual CL group. -/
def liftVertical : Circle →* rotationLiftGroup a f where
  toFun c := ⟨(verticalPhase G Circle c,1),by
    change verticalPhase G Circle c * _ = verticalPhase G Circle 1 * (_ * verticalPhase G Circle c)
    rw [map_one,one_mul]
    exact (verticalPhase_commute G Circle c _).eq⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' c d := Subtype.ext (Prod.ext (map_mul _ c d) (one_mul _).symm)

theorem continuous_liftVertical : Continuous (liftVertical a f) :=
  ((continuous_verticalPhase G).prodMk continuous_const).subtype_mk _

theorem liftVertical_commute (c : Circle) (h : rotationLiftGroup a f) : Commute (liftVertical a f c) h := by
  apply Subtype.ext
  exact Prod.ext (verticalPhase_commute G Circle c h.val.1).eq (mul_comm _ _)

theorem liftMean_vertical_mul (c : Circle) (h : rotationLiftGroup a f) :
    liftMean a f (liftVertical a f c * h) = (c:ℂ)*liftMean a f h := by
  change circlePhaseMean _ (AEEqFun.const G c * haarPhaseAction G Circle 1 h.val.1.left) = _
  simp only [map_one,MulAut.one_apply,circlePhaseMean_const_mul,liftMean]

theorem liftVertical_injective : Injective (liftVertical a f) := by
  intro c d h
  have he := congrArg (fun k => liftMean a f (k*1)) h
  change liftMean a f (liftVertical a f c * 1) = liftMean a f (liftVertical a f d * 1) at he
  rw [liftMean_vertical_mul,liftMean_vertical_mul,liftMean_one,mul_one,mul_one] at he
  exact Circle.ext he

/-- Any lift over the identity with nonzero mean lies in the constant circle. -/
theorem lift_eq_vertical_of_nonzero_mean
    (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) (h : rotationLiftGroup a f)
    (hp : liftBase a f h = 1) (hm : liftMean a f h ≠ 0) : ∃ d, h = liftVertical a f d := by
  rcases h with ⟨⟨⟨b,s⟩,c⟩,hh⟩
  change s = 1 at hp
  subst s
  have he := (rotationLiftGroup_mem_iff a 1 f b c).mp hh
  simp only [map_one,MulAut.one_apply] at he
  let d : HaarPhase G Circle := AEEqFun.const G c
  have hb : haarPhaseAction G Circle a b = d⁻¹ * b := by
    calc
      _ = (d*f)⁻¹*(d*(f*haarPhaseAction G Circle a b)) := by group
      _ = _ := by
        rw [←he,mul_inv_rev]
        calc
          _ = (f⁻¹*f)*(d⁻¹*b) := by ac_rfl
          _ = _ := by simp
  have hbc : (AEEqFun.const G c⁻¹ : HaarPhase G Circle) = d⁻¹ := rfl
  obtain ⟨hc,k,hk⟩ := circlePhase_eigen_const_of_mean_ne_zero a hE b c⁻¹ (hbc ▸ hb) hm
  have hc' : c = 1 := inv_eq_one.mp hc
  subst c
  obtain rfl := hk
  exact ⟨k,rfl⟩

/-- Polar direction of a nonzero mean. The chosen value at zero is one. -/
def meanDirection (z : ℂ) : Circle := Circle.exp (Complex.arg z)

theorem norm_mul_meanDirection (z : ℂ) : (‖z‖:ℂ)*(meanDirection z:ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

theorem meanDirection_one : meanDirection 1 = 1 := by simp [meanDirection]

theorem meanDirection_circle_mul (c : Circle) {z : ℂ} (hz : z ≠ 0) :
    meanDirection ((c:ℂ)*z) = c*meanDirection z := by
  apply Circle.ext
  apply mul_left_cancel₀ (a := (‖z‖:ℂ)) (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  have h := norm_mul_meanDirection ((c:ℂ)*z)
  rw [norm_mul,Circle.norm_coe,one_mul] at h
  rw [h,Circle.coe_mul,mul_left_comm, norm_mul_meanDirection]

theorem continuousAt_meanDirection {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContinuousAt meanDirection z :=
  Circle.exp.continuous.continuousAt.comp (Complex.continuousAt_arg hz)

def normalizeLift (h : rotationLiftGroup a f) : rotationLiftGroup a f :=
  liftVertical a f (meanDirection (liftMean a f h))⁻¹*h

theorem normalizeLift_one : normalizeLift a f 1 = 1 := by
  simp [normalizeLift,liftMean_one,meanDirection_one]

theorem liftBase_normalize (h : rotationLiftGroup a f) : liftBase a f (normalizeLift a f h) = liftBase a f h := by
  change (1:G)*h.val.1.right = h.val.1.right
  exact one_mul _

theorem liftMean_normalize (h : rotationLiftGroup a f) :
    liftMean a f (normalizeLift a f h) = (‖liftMean a f h‖:ℂ) := by
  rw [normalizeLift,liftMean_vertical_mul,Circle.coe_inv]
  have he := norm_mul_meanDirection (liftMean a f h)
  conv_lhs => rhs; rw [←he]
  rw [mul_left_comm,inv_mul_cancel₀ (Circle.coe_ne_zero _),mul_one]

theorem normalizeLift_vertical (c : Circle) (h : rotationLiftGroup a f) (hm : liftMean a f h ≠ 0) :
    normalizeLift a f (liftVertical a f c*h) = normalizeLift a f h := by
  simp only [normalizeLift,liftMean_vertical_mul,meanDirection_circle_mul c hm,mul_inv_rev,map_mul,map_inv]
  group

theorem continuousAt_normalizeLift (h : rotationLiftGroup a f) (hm : liftMean a f h ∈ Complex.slitPlane) :
    ContinuousAt (normalizeLift a f) h :=
  ((continuous_liftVertical a f).continuousAt.comp ((continuousAt_meanDirection hm).comp (continuous_liftMean a f).continuousAt).inv).mul continuousAt_id

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology MeasureTheory

noncomputable section

/-- The phase direction is continuous at every nonzero complex number.
The norm formula also covers the negative real half-axis. -/
theorem continuousAt_meanDirection_of_ne {z : ℂ} (hz : z ≠ 0) : ContinuousAt meanDirection z := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have he : (fun t : ℂ => (meanDirection t : ℂ)) =ᶠ[𝓝 z] fun t => t/(‖t‖ : ℂ) := by
    filter_upwards [eventually_ne_nhds hz] with t ht
    apply (eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr ht : (‖t‖ : ℂ) ≠ 0)).mpr
    rw [mul_comm,norm_mul_meanDirection]
  exact (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hz)).congr he.symm

variable {U X : Type} [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U]
  [MeasurableSpace U] [BorelSpace U] [TopologicalSpace X] [T2Space X] [NormalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X]
  [MulAction U X] [ContinuousSMul U X]

/-- A character on any free orbit extends to a continuous equivariant
complex-valued function on the whole compact space. Haar averaging the
Tietze extension normalizes its value at the specified point. -/
theorem free_orbit_character_chart (x : X) (hfree : Injective (fun u : U => u • x))
    (χ : ContinuousMonoidHom U Circle) : ∃ F : C(X,ℂ), F x = 1 ∧ ∀ u y, F (u • y) = (χ u : ℂ)*F y := by
  have hE : IsClosedEmbedding (fun u : U => u • x) := (continuous_id.smul continuous_const).isClosedEmbedding hfree
  let ψ : C(U,ℂ) := ⟨fun u => (χ u : ℂ),continuous_subtype_val.comp χ.continuous⟩
  obtain ⟨f,hf⟩ := ψ.exists_extension' hE
  let m := compactHaarProbability U
  let g (y : X) (u : U) := (χ u : ℂ)⁻¹ * f (u • y)
  have hg : Continuous g.uncurry := by
    have hχ : Continuous (fun z : X × U => (((χ z.2)⁻¹ : Circle) : ℂ)) :=
      continuous_subtype_val.comp ((χ.continuous.comp continuous_snd).inv)
    exact hχ.mul (f.continuous.comp (continuous_snd.smul continuous_fst))
  let F (y : X) := ∫ u, g y u ∂m
  have hF : Continuous F := by
    simpa only [Measure.restrict_univ] using (continuous_parametric_integral_of_continuous (μ := m) hg (s := univ) isCompact_univ)
  refine ⟨⟨F,hF⟩,?_,?_⟩
  · have hv (u : U) : g x u = 1 := by
      change (χ u : ℂ)⁻¹ * f (u • x) = 1
      rw [show f (u • x) = (χ u : ℂ) from congrFun hf u,inv_mul_cancel₀ (Circle.coe_ne_zero _)]
    change (∫ u, g x u ∂m) = 1
    simp [hv]
  · intro u y
    have hs (v : U) : g (u • y) v = (χ u : ℂ)*g y (v*u) := by
      change (χ v : ℂ)⁻¹*f (v • u • y) = (χ u : ℂ)*((χ (v*u) : ℂ)⁻¹*f ((v*u) • y))
      rw [map_mul,Circle.coe_mul,mul_inv_rev,mul_smul,←mul_assoc,←mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul]
    change (∫ v, g (u • y) v ∂m) = (χ u : ℂ)*(∫ v, g y v ∂m)
    simp_rw [hs]
    rw [integral_const_mul,integral_mul_right_eq_self]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

noncomputable section

/-- An actual group coordinate on an invariant open neighborhood of an
orbit, equal to the identity at the chosen point and equivariant there. -/
structure OrbitLocalGauge (U : Type) {X : Type} [Group U] [TopologicalSpace U] [TopologicalSpace X]
    [MulAction U X] (x : X) where
  domain : Set X
  isOpen_domain : IsOpen domain
  mem_domain : x ∈ domain
  stable : ∀ (u : U) (y : X), y ∈ domain → u • y ∈ domain
  gauge : C(domain,U)
  normalized : gauge ⟨x,mem_domain⟩ = 1
  equivariant : ∀ u (y : domain), gauge ⟨u • y.val,stable u y.val y.property⟩ = u*gauge y

variable {U X d : Type} [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U]
  [MeasurableSpace U] [BorelSpace U] [TopologicalSpace X] [T2Space X] [NormalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X]
  [MulAction U X] [ContinuousSMul U X] [Fintype d]

/-- Tietze extension and Haar averaging supply the ambient torus phases.
The equivariant subgroup retraction makes them genuine coordinates in
the acting group on a whole invariant open neighborhood. -/
theorem free_torus_local_gauge (i : U →* (d → Circle)) (hi : Continuous i) (hinj : Injective i)
    (x : X) (hf : Injective (fun u : U => u • x)) : Nonempty (OrbitLocalGauge U x) := by
  classical
  let χ (k : d) : ContinuousMonoidHom U Circle := ⟨(Pi.evalMonoidHom _ k).comp i,(continuous_apply k).comp hi⟩
  choose F h1 hF using fun k => free_orbit_character_chart x hf (χ k)
  obtain ⟨R⟩ := closed_torus_fiber_retraction i hi hinj
  let W := {z : X | ∀ k, F k z ≠ 0}
  have hW : IsOpen W := by
    have he : W = ⋂ k, {z | F k z ≠ 0} := by
      ext z
      simp only [W,mem_ofPred_eq,mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite (fun k => isOpen_ne_fun (F k).continuous continuous_const)
  have hx : x ∈ W := fun k => (h1 k).symm ▸ one_ne_zero
  have hstable (u : U) (z : W) : u • z.val ∈ W := fun k => (hF k u z.val) ▸ mul_ne_zero (Circle.coe_ne_zero _) (z.property k)
  let b (z : W) (k : d) := meanDirection (F k z.val)
  have hb : Continuous b := continuous_pi (fun k => continuous_iff_continuousAt.mpr (fun z =>
    ContinuousAt.comp (f := fun t : W => F k t.val) (x := z) (continuousAt_meanDirection_of_ne (z.property k))
      ((F k).continuous.comp continuous_subtype_val).continuousAt))
  have hbx : b ⟨x,hx⟩ = 1 := funext (fun k => (congrArg meanDirection (h1 k)).trans meanDirection_one)
  have hbg (u : U) (z : W) : b ⟨u • z.val,hstable u z⟩ = i u*b z := by
    funext k
    exact (congrArg meanDirection (hF k u z.val)).trans (meanDirection_circle_mul _ (z.property k))
  let D := {z : X | ∃ hz : z ∈ W, b ⟨z,hz⟩ ∈ R.domain}
  have hD : IsOpen D := by
    have he : D = Subtype.val '' (b ⁻¹' R.domain) := by
      ext z
      exact ⟨fun ⟨hz,hr⟩ => ⟨⟨z,hz⟩,hr,rfl⟩,fun ⟨y,hy,h⟩ => h ▸ ⟨y.property,hy⟩⟩
    rw [he]
    exact hW.isOpenMap_subtype_val _ (R.isOpen_domain.preimage hb)
  have hxD : x ∈ D := ⟨hx,hbx.symm ▸ R.one_mem⟩
  have hsD (u : U) (z : X) (hz : z ∈ D) : u • z ∈ D :=
    ⟨hstable u ⟨z,hz.choose⟩, (hbg u ⟨z,hz.choose⟩).symm ▸ R.stable u _ hz.choose_spec⟩
  let t (z : D) : W := ⟨z.val,z.property.choose⟩
  let v (z : D) : R.domain := ⟨b (t z),z.property.choose_spec⟩
  have hv : Continuous v := (hb.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  refine ⟨⟨D,hD,hxD,hsD,R.retract.comp ⟨v,hv⟩,?_,?_⟩⟩
  · exact (congrArg R.retract (Subtype.ext hbx)).trans R.normalized
  · intro u z
    exact (congrArg R.retract (Subtype.ext (hbg u (t z)))).trans (R.equivariant u (v z))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology

noncomputable section

variable {U X Y : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction U X] [ContinuousSMul U X]

omit [IsTopologicalGroup U] in
/-- If the fibers of a quotient map are single group orbits, the map is
open. Saturating each open set amounts to taking open translates. -/
theorem open_quotient_of_orbit_fibers (p : X → Y) (hq : IsQuotientMap p)
    (hf : ∀ y z : X, p y = p z ↔ ∃ u : U, u • y = z) : IsOpenQuotientMap p := by
  refine ⟨hq.surjective,hq.continuous,fun D hD => hq.isOpen_preimage.mp ?_⟩
  have he : p ⁻¹' (p '' D) = ⋃ u : U, (fun z : X => u • z) ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨y,hy,hp⟩
      obtain ⟨u,hu⟩ := (hf z y).mp hp.symm
      exact mem_iUnion.mpr ⟨u,show u • z ∈ D from hu.symm ▸ hy⟩
    · intro h
      obtain ⟨u,hu⟩ := mem_iUnion.mp h
      exact ⟨u • z,hu,((hf z _).mpr ⟨u,rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion (fun u => hD.preimage (continuous_const_smul u))

/-- A genuine equivariant group coordinate makes the entire invariant
neighborhood a product over the original base. Both coordinate maps are
continuous, and the first coordinate is exactly the given projection. -/
theorem OrbitLocalGauge.local_product {x : X} (A : OrbitLocalGauge U x) (p : X → Y) (hp : IsOpenQuotientMap p)
    (hf : ∀ y z : X, p y = p z ↔ ∃ u : U, u • y = z) :
    ∃ e : A.domain ≃ₜ ((p '' A.domain) × U), ∀ z, (e z).1.val = p z.val := by
  let V := p '' A.domain
  let q : C(A.domain,V) := ⟨fun z => ⟨p z.val,mem_image_of_mem p z.property⟩,
    (hp.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hq : IsQuotientMap q := by
    apply IsOpenMap.isQuotientMap _ q.continuous
    · intro y
      obtain ⟨z,hz,he⟩ := y.property
      exact ⟨⟨z,hz⟩,Subtype.ext he⟩
    · intro O hO
      have he : q '' O = Subtype.val ⁻¹' (p '' (Subtype.val '' O)) := by
        ext y
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact ⟨z.val,⟨z,hz,rfl⟩,rfl⟩
        · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
          exact ⟨z,hz,Subtype.ext he⟩
      rw [he]
      exact (hp.isOpenMap _ (A.isOpen_domain.isOpenMap_subtype_val _ hO)).preimage continuous_subtype_val
  let mv (u : U) (z : A.domain) : A.domain := ⟨u • z.val,A.stable u z.val z.property⟩
  have hmv : Continuous (fun uz : U × A.domain => mv uz.1 uz.2) :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hqmv (u : U) (z : A.domain) : q (mv u z) = q z :=
    Subtype.ext (((hf z.val _).mpr ⟨u,rfl⟩).symm)
  let n : C(A.domain,A.domain) := ⟨fun z => mv (A.gauge z)⁻¹ z,hmv.comp (A.gauge.continuous.inv.prodMk continuous_id)⟩
  have hn : Function.FactorsThrough n q := by
    intro z w h
    obtain ⟨u,hu⟩ := (hf z.val w.val).mp (congrArg Subtype.val h)
    have he : mv u z = w := Subtype.ext hu
    rw [←he]
    apply Subtype.ext
    change (A.gauge z)⁻¹ • z.val = (A.gauge (mv u z))⁻¹ • (u • z.val)
    rw [A.equivariant,mul_inv_rev,mul_smul,inv_smul_smul]
  let s := hq.lift n hn
  have hs (z : A.domain) : s (q z) = n z := ContinuousMap.congr_fun (hq.lift_comp n hn) z
  have hqs (y : V) : q (s y) = y := by
    obtain ⟨z,rfl⟩ := hq.surjective y
    rw [hs]
    exact hqmv _ _
  have hgs (y : V) : A.gauge (s y) = 1 := by
    obtain ⟨z,rfl⟩ := hq.surjective y
    rw [hs]
    exact (A.equivariant _ z).trans (inv_mul_cancel _)
  let e : A.domain ≃ₜ (V × U) := {
    toFun z := (q z,A.gauge z)
    invFun v := mv v.2 (s v.1)
    left_inv := fun z => by
      change mv (A.gauge z) (s (q z)) = z
      rw [hs]
      exact Subtype.ext (smul_inv_smul (A.gauge z) z.val)
    right_inv := fun ⟨y,u⟩ => Prod.ext ((hqmv u (s y)).trans (hqs y))
      ((A.equivariant u (s y)).trans (by rw [hgs,mul_one]))
    continuous_toFun := q.continuous.prodMk A.gauge.continuous
    continuous_invFun := hmv.comp (continuous_snd.prodMk (s.continuous.comp continuous_fst)) }
  exact ⟨e,fun _ => rfl⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology

noncomputable section

variable {d : Type*} [Fintype d]

private def angleForm (k : d → ℤ) (x : d → ℝ) := ∑ i, (k i : ℝ)*x i

private def torusTangent (K : Finset (d → ℤ)) : Submodule ℝ (d → ℝ) := {
  carrier := {x | ∀ k ∈ K, angleForm k x = 0}, add_mem' := fun {x y} hx hy k hk => by
    change angleForm k (x+y) = 0
    calc
      _ = angleForm k x + angleForm k y := by simp [angleForm,mul_add,Finset.sum_add_distrib]
      _ = 0 := by rw [hx k hk,hy k hk,add_zero]
  zero_mem' := fun _ _ => by simp [angleForm]
  smul_mem' := fun t x hx k hk => by
    calc
      angleForm k (t • x) = t*angleForm k x := by
        simp only [angleForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hx k hk,mul_zero] }

private theorem exp_angleForm (k : d → ℤ) (x : d → ℝ) :
    Circle.exp (angleForm k x) = ∏ i, Circle.exp (x i) ^ k i := by
  have h := congrArg Additive.toMul (map_sum Circle.expHom (fun i => (k i : ℝ)*x i) Finset.univ)
  rw [toMul_sum] at h
  change Circle.exp (angleForm k x) = ∏ i, Circle.exp ((k i : ℝ)*x i) at h
  simpa only [Circle.exp_intCast_mul] using h

/-- The real joint nullspace of the finitely many annihilating frequencies
parametrizes an identity neighborhood by exponentiation. In particular,
every identity neighborhood in a closed subgroup of a finite torus
contains a connected neighborhood of the identity. -/
theorem closed_torus_connected_neighborhoods (U : Subgroup (d → Circle)) (hU : IsClosed (U : Set (d → Circle)))
    {O : Set U} (hO : O ∈ 𝓝 1) : ∃ C : Set U, C ∈ 𝓝 1 ∧ IsPreconnected C ∧ C ⊆ O := by
  classical
  obtain ⟨K,hK⟩ := closed_torus_finite_equations U hU
  let W := torusTangent K
  let e (x : W) : U := ⟨fun i => Circle.exp (x.val i),(hK _).mpr fun k hk => by
    rw [←exp_angleForm,x.property k hk,Circle.exp_zero]⟩
  have he : Continuous e := (continuous_pi fun i => Circle.exp.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  have he₀ : e 0 = 1 := Subtype.ext (funext (fun _ => Circle.exp_zero))
  have ho : e ⁻¹' O ∈ 𝓝 (0:W) := he.continuousAt.preimage_mem_nhds (he₀.symm ▸ hO)
  obtain ⟨r,hr,hro⟩ := Metric.mem_nhds_iff.mp ho
  let ℓ (z : U) (i : d) : ℝ := Complex.arg (z.val i)
  have hℓ₀ : ℓ 1 = 0 := funext fun _ => Complex.arg_one
  have hℓ : ContinuousAt ℓ 1 := by
    apply continuousAt_pi.mpr
    intro i
    have hm : Continuous (fun z : U => (z.val i : ℂ)) := continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    have hs : ((↑((1 : U).val i)) : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
    exact ContinuousAt.comp (f := fun z : U => (z.val i : ℂ)) (x := 1) (Complex.continuousAt_arg hs) hm.continuousAt
  have hw (k : K) : ∀ᶠ z : U in 𝓝 1, angleForm k.val (ℓ z) = 0 := by
    have hlin : Continuous (angleForm k.val) := continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
    have h0 : angleForm k.val (ℓ 1) = 0 := by simp [hℓ₀,angleForm]
    have hsmall : ∀ᶠ z : U in 𝓝 1, angleForm k.val (ℓ z) ∈ Ioo (-Real.pi) Real.pi :=
      (hlin.continuousAt.comp hℓ).preimage_mem_nhds (by
        change Ioo (-Real.pi) Real.pi ∈ 𝓝 (angleForm k.val (ℓ 1))
        rw [h0]
        exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
    filter_upwards [hsmall] with z hz
    have h1 : Circle.exp (angleForm k.val (ℓ z)) = 1 := by
      simp only [exp_angleForm,ℓ,Circle.exp_arg]
      exact (hK z.val).mp z.property k.val k.property
    have harg := Circle.arg_exp hz.1 hz.2.le
    rw [h1] at harg
    exact harg.symm.trans Complex.arg_one
  have hnear : ∀ᶠ z : U in 𝓝 1, ℓ z ∈ W :=
    (Filter.eventually_all.mpr hw).mono (fun _ hz k hk => hz ⟨k,hk⟩)
  have hball : ∀ᶠ z : U in 𝓝 1, ℓ z ∈ Metric.ball 0 r :=
    hℓ.preimage_mem_nhds (hℓ₀.symm ▸ Metric.ball_mem_nhds 0 hr)
  refine ⟨e '' Metric.ball 0 r,?_,(convex_ball (0:W) r).isPreconnected.image e he.continuousOn,image_subset_iff.mpr hro⟩
  filter_upwards [hnear,hball] with z hw' hdist
  exact ⟨⟨ℓ z,hw'⟩,hdist,Subtype.ext (funext (fun i => Circle.exp_arg (z.val i)))⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology

noncomputable section

/-- Connected neighborhoods of the identity give them at every point
of a topological group by left translation. -/
theorem locallyConnected_of_one_basis {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (h : ∀ O : Set U, O ∈ 𝓝 1 → ∃ V ∈ 𝓝 1, IsPreconnected V ∧ V ⊆ O) : LocallyConnectedSpace U := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x O hO
  let f := Homeomorph.mulLeft x
  have h1 : f 1 = x := mul_one x
  obtain ⟨V,hV,hc,hs⟩ := h (f ⁻¹' O) (f.continuous.continuousAt.preimage_mem_nhds (h1.symm ▸ hO))
  exact ⟨f '' V,h1 ▸ f.isOpenMap.image_mem_nhds hV,hc.image _ f.continuous.continuousOn,image_subset_iff.mpr hs⟩

/-- Every compact group continuously embedded in a finite torus is
locally connected, including at each of its disconnected components. -/
theorem locallyConnected_of_torus_embedding {d U : Type} [Fintype d] [Group U] [TopologicalSpace U] [CompactSpace U]
    (i : U →* (d → Circle)) (hi : Continuous i) (hinj : Injective i) : LocallyConnectedSpace U := by
  let R := i.range
  let e₀ : U ≃ R := Equiv.ofBijective i.rangeRestrict ⟨fun _ _ h => hinj (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  let e : U ≃ₜ R := Continuous.homeoOfEquivCompactToT2 (f := e₀) (hi.subtype_mk _)
  let _ : LocallyConnectedSpace R := locallyConnected_of_one_basis (fun O hO =>
    closed_torus_connected_neighborhoods R (isCompact_range hi).isClosed hO)
  exact e.isOpenEmbedding.locallyConnectedSpace

/-- Local connectivity can be checked on an open neighborhood of each
point, and therefore transported using concrete neighborhood products. -/
theorem locallyConnected_of_open_neighborhoods {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ LocallyConnectedSpace V) : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x O hO
  obtain ⟨D,hD,hx,hL⟩ := h x
  obtain ⟨V,hV,hc,hs⟩ := locallyConnectedSpace_iff_connected_subsets.mp hL (⟨x,hx⟩ : D) (Subtype.val ⁻¹' O)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  exact ⟨Subtype.val '' V,hD.isOpenMap_subtype_val.image_mem_nhds hV,hc.image _ continuous_subtype_val.continuousOn,image_subset_iff.mpr hs⟩

/-- In a compact principal extension by a group embedded in a finite
torus, the topology of the base lifts to local connectivity upstairs. -/
theorem locallyConnected_principal_torus_extension {d U X Y : Type} [Fintype d]
    [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [FirstCountableTopology X] [MulAction U X] [ContinuousSMul U X]
    [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y] (i : U →* (d → Circle)) (hi : Continuous i) (hinj : Injective i)
    (p : X → Y) (hp : Continuous p) (hs : Surjective p) (hf : ∀ y z : X, p y = p z ↔ ∃ u : U, u • y = z)
    (hfree : ∀ x : X, Injective (fun u : U => u • x)) : LocallyConnectedSpace X := by
  let _ : LocallyConnectedSpace U := locallyConnected_of_torus_embedding i hi hinj
  have hq := open_quotient_of_orbit_fibers p (IsQuotientMap.of_surjective_continuous hs hp) hf
  apply locallyConnected_of_open_neighborhoods
  intro x
  obtain ⟨A⟩ := free_torus_local_gauge i hi hinj x (hfree x)
  obtain ⟨e,_⟩ := A.local_product p hq hf
  let _ : LocallyConnectedSpace (p '' A.domain) := (hq.isOpenMap _ A.isOpen_domain).locallyConnectedSpace
  exact ⟨A.domain,A.isOpen_domain,A.mem_domain,e.isOpenEmbedding.locallyConnectedSpace⟩

/-- A discrete stabilizer lifts local connectivity of its coset space
back to the acting group via the quotient covering. -/
theorem locallyConnected_of_discrete_cosets {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Λ : Subgroup G) [DiscreteTopology Λ] [LocallyConnectedSpace (G ⧸ Λ)] : LocallyConnectedSpace G := by
  have h := (Λ.isQuotientCoveringMap (isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap.isLocalHomeomorph
  apply locallyConnected_of_open_neighborhoods
  intro g
  obtain ⟨e,hg,_⟩ := h g
  let _ : LocallyConnectedSpace e.target := e.open_target.locallyConnectedSpace
  exact ⟨e.source,e.open_source,hg,e.toHomeomorphSourceTarget.isOpenEmbedding.locallyConnectedSpace⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology MulAction

noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- On an actual compact orbit the Baire open mapping theorem gives the orbit topology
on the quotient by the stabilizer at the specified point. -/
def compactOrbitCosetHomeomorph (x : X) (hc : IsCompact (orbit G x)) :
    (G ⧸ stabilizer G x) ≃ₜ orbit G x := by
  let O := orbit G x
  let : CompactSpace O := isCompact_iff_compactSpace.mp hc
  let _ : ContinuousSMul G O := ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let y : O := ⟨x,mem_orbit_self x⟩
  let e := (orbitEquivQuotientStabilizer G x).symm
  let q : G → G ⧸ stabilizer G x := QuotientGroup.mk
  apply e.toHomeomorphOfContinuousOpen
  · exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      ((continuous_id.smul (continuous_const (y := x))).subtype_mk _)
  · intro V hV
    have he : e '' V = (fun g : G => g • y) '' (q ⁻¹' V) := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective v
        exact ⟨g,hv,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        exact ⟨q g,hg,rfl⟩
    rw [he]
    exact isOpenMap_smul_of_sigmaCompact y _ (hV.preimage QuotientGroup.continuous_mk)

theorem compactOrbitCosetHomeomorph_apply (x : X) (hc : IsCompact (orbit G x)) (z : G ⧸ stabilizer G x) :
    (compactOrbitCosetHomeomorph x hc z).val = ofQuotientStabilizer G x z := rfl

variable [BaireSpace X] [IsPretransitive G X]

/-- Every orbit of an open subgroup is clopen in a transitive Baire space. -/
theorem isClopen_open_subgroup_orbit (P : Subgroup G) (hP : IsOpen (P : Set G)) (x : X) :
    IsClopen (orbit P x) := by
  have ho (y : X) : IsOpen (orbit P y) := by
    have he : (fun g : G => g • y) '' (P : Set G) = orbit P y := by
      ext z
      exact ⟨fun ⟨g,hg,hz⟩ => ⟨⟨g,hg⟩,hz⟩,fun ⟨g,hz⟩ => ⟨g.val,g.property,hz⟩⟩
    exact he ▸ isOpenMap_smul_of_sigmaCompact y _ hP
  refine ⟨isOpen_compl_iff.mp ?_,ho x⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  refine ⟨orbit P y,?_,ho y,mem_orbit_self y⟩
  intro z hz hzx
  exact hy (orbit_eq_iff.mp ((orbit_eq_iff.mpr hz).symm.trans (orbit_eq_iff.mpr hzx)))

/-- A closed overgroup of the full stabilizer has closed orbit in a transitive Baire space. -/
theorem isClosed_subgroup_orbit_of_stabilizer_le (P : Subgroup G) (hP : IsClosed (P : Set G))
    (x : X) (hs : stabilizer G x ≤ P) : IsClosed (orbit P x) := by
  have hm : IsQuotientMap (fun g : G => g • x) :=
    (isOpenMap_smul_of_sigmaCompact x).isQuotientMap (continuous_id.smul continuous_const) (fun y => exists_smul_eq G x y)
  apply hm.isClosed_preimage.mp
  have he : (fun g : G => g • x) ⁻¹' orbit P x = (P : Set G) := by
    ext g
    constructor
    · rintro ⟨p,hp⟩
      change p.val • x = g • x at hp
      have hl : p.val⁻¹*g ∈ stabilizer G x := by
        change (p.val⁻¹*g) • x = x
        rw [mul_smul,←hp,inv_smul_smul]
      exact (mul_inv_cancel_left p.val g) ▸ P.mul_mem p.property (hs hl)
    · intro hg
      exact ⟨⟨g,hg⟩,rfl⟩
  rwa [he]

end

end OddLogChowla

end
