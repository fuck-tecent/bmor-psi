import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticFiniteBaseCocycles
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompatibleTorusStages
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftSmallKernel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeProjection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactFiberUniqueErgodicity
import Mathlib.GroupTheory.Abelianization.Defs

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- A finite-coordinate skew factor of the actual quadratic cover. Its
vertical Haar group is the entire torus in the displayed coordinates. -/
structure QuadraticTorusModel (A : AbelianQuadraticCover T S) (M : KroneckerRotationModel T) where
  dim : ℕ
  coordinates : Fin dim → ContinuousMonoidHom A.Fiber Circle
  onto : Surjective (tupleCharacterMap coordinates)
  base : Finset (ContinuousMonoidHom M.Group Circle)
  gauge : M.Group → Fin dim → Circle
  measurable_gauge : Measurable gauge
  cocycle : StrictFactorCocycle (haarRotation (finiteCharacterProjection base M.generator))
    (inferInstance : MeasurableSpace (FiniteCharacterImage base)) (Fin dim → Circle)
  equation : ∀ᵐ x ∂compactHaarProbability M.Group, ∀ k : ℤ, ∀ i,
    cocycle.val k (finiteCharacterProjection base x) i =
      coordinates i (A.cocycle.val k (M.readout x)) * gauge (M.generator^k*x) i / gauge x i

variable {A : AbelianQuadraticCover T S} {M : KroneckerRotationModel T} (L : QuadraticTorusModel A M)

def QuadraticTorusModel.factorMap (z : X × A.Fiber) :
    FiniteCharacterImage L.base × (Fin L.dim → Circle) :=
  (finiteCharacterProjection L.base (M.code z.1),L.gauge (M.code z.1)*tupleCharacterMap L.coordinates z.2)

theorem QuadraticTorusModel.preserves : MeasurePreserving L.factorMap (μ.prod (compactHaarProbability A.Fiber))
    ((compactHaarProbability (FiniteCharacterImage L.base)).prod (compactHaarProbability (Fin L.dim → Circle))) :=
  gauged_projection_preserves_haar ((finiteCharacterProjection_haar L.base).comp M.projects)
    (tupleCharacterMap L.coordinates) L.onto (L.gauge ∘ M.code) (L.measurable_gauge.comp M.projects.measurable)

abbrev QuadraticTorusModel.system := L.cocycle.groupLift (compactHaarProbability (Fin L.dim → Circle))

theorem QuadraticTorusModel.intertwines : ∀ᵐ z ∂μ.prod (compactHaarProbability A.Fiber), ∀ k : ℤ,
    L.factorMap ((A.cocycle.groupLift (compactHaarProbability A.Fiber)).shift k z) =
      L.system.shift k (L.factorMap z) := by
  have hp : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae M.time,hp.quasiMeasurePreserving.ae M.decode,
    hp.quasiMeasurePreserving.ae (M.projects.quasiMeasurePreserving.ae L.equation)] with z ht hd he
  intro k
  have heq (i : Fin L.dim) := he k i
  change M.readout (M.code z.1) = z.1 at hd
  apply Prod.ext
  · change finiteCharacterProjection L.base (M.code (T.shift k z.1)) =
      (finiteCharacterProjection L.base M.generator)^k * finiteCharacterProjection L.base (M.code z.1)
    rw [ht,map_mul,map_zpow]
  · apply funext
    intro i
    change L.gauge (M.code (T.shift k z.1)) i * L.coordinates i (A.cocycle.val k z.1*z.2) =
      L.cocycle.val k (finiteCharacterProjection L.base (M.code z.1)) i *
      (L.gauge (M.code z.1) i * L.coordinates i z.2)
    have hi := heq i
    change L.cocycle.val k (finiteCharacterProjection L.base (M.code z.1)) i =
      L.coordinates i (A.cocycle.val k (M.readout (M.code z.1))) *
        L.gauge (M.generator^k*M.code z.1) i / L.gauge (M.code z.1) i at hi
    rw [hi,hd,ht,map_mul,←mul_assoc (_ / _) (L.gauge (M.code z.1) i) _,div_mul_cancel]
    ac_rfl

theorem QuadraticTorusModel.ergodic : Ergodic (L.system.shift 1)
    ((compactHaarProbability (FiniteCharacterImage L.base)).prod (compactHaarProbability (Fin L.dim → Circle))) :=
  ergodic_ae_factor L.preserves A.ergodic (L.system.preserves 1).measurable (L.intertwines.mono (fun _ h => h 1))

/-- Order two passes along the same Haar-preserving factor map. -/
theorem QuadraticTorusModel.order : cornerFactor 3 L.system =
    (inferInstance : MeasurableSpace (FiniteCharacterImage L.base × (Fin L.dim → Circle))) := by
  apply cornerFactor_eq_of_measurable_ae_factor _ _ 2 L.preserves (fun k => L.intertwines.mono (fun _ h => h k))
  rw [A.order]
  exact L.preserves.measurable

/-- Every finite list of original vertical tests can be recovered from the
true torus coordinates in some model, through a continuous homomorphism. -/
theorem AbelianQuadraticCover.exists_refining_torus_model (A : AbelianQuadraticCover T S) :
    ∃ M : KroneckerRotationModel T, ∀ F : Finset (ContinuousMonoidHom A.Fiber Circle),
      ∃ (L : QuadraticTorusModel A M) (σ : ContinuousMonoidHom (Fin L.dim → Circle) (FiniteCharacterImage F)),
        ∀ v, σ (tupleCharacterMap L.coordinates v) = finiteCharacterProjection F v := by
  obtain ⟨M,hM⟩ := A.finite_base_character_cocycles
  refine ⟨M,?_⟩
  intro F
  obtain ⟨n,b,σ,hb,hσ⟩ := A.full_torus_coordinates F
  obtain ⟨J,h,D,hh,he⟩ := hM n (fun i => (b i).toMonoidHom) (fun i => (b i).continuous)
  exact ⟨⟨n,b,hb,J,h,hh,D,he⟩,σ,hσ⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A transfer with nonzero mean for a multiplier on a quotient is
invariant under each kernel translation. Ergodicity makes the ratio
constant and translation-invariance of the integral determines the constant. -/
private theorem kernel_invariant_transfer (a u : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (d w : G → Circle) (hw : Measurable w) (hu : ∀ x, d (u*x) = d x)
    (hstep : ∀ᵐ x ∂compactHaarProbability G, w (a*x) = d x*w x)
    (hn : (∫ x, (w x : ℂ) ∂compactHaarProbability G) ≠ 0) :
    ∀ᵐ x ∂compactHaarProbability G, w (u*x) = w x := by
  let μ := compactHaarProbability G
  let e (x : G) := w (u*x)/w x
  have he : Measurable e := (hw.comp (measurable_const_mul u)).div hw
  have hi : e ∘ (fun x => a*x) =ᵐ[μ] e := by
    filter_upwards [hstep,(measurePreserving_mul_left μ u).quasiMeasurePreserving.ae hstep] with x hx hy
    change w (a*(u*x)) = d (u*x)*w (u*x) at hy
    change w (u*(a*x))/w (a*x) = w (u*x)/w x
    rw [mul_left_comm u a,hy,hx,hu,mul_div_mul_left_eq_div]
  obtain ⟨t,ht⟩ := hE.ae_eq_const_of_ae_eq_comp₀ he.nullMeasurable hi
  have hmul : ∀ᵐ x ∂μ, w (u*x) = t*w x := ht.mono fun x hx => eq_mul_of_div_eq hx
  have hc : (t : ℂ) * (∫ x, (w x : ℂ) ∂μ) = 1*(∫ x, (w x : ℂ) ∂μ) := by
    rw [one_mul,←integral_const_mul]
    calc
      _ = ∫ x, (w (u*x) : ℂ) ∂μ := integral_congr_ae (hmul.mono fun x hx => by
        change (t : ℂ) * (w x : ℂ) = (w (u*x) : ℂ)
        exact (congrArg Subtype.val hx).symm)
      _ = _ := integral_mul_left_eq_self (μ := μ) (fun x => (w x : ℂ)) u
  have ht1 : t = 1 := Circle.ext (mul_right_cancel₀ hn hc)
  simpa only [ht1,one_mul] using hmul

/-- A scalar multiplier on a finite-character quotient that is a
quasi-coboundary upstairs is already a quasi-coboundary downstairs.
An ambient Fourier twist can change the eigenvalue, as required. -/
theorem finite_base_quasi_coboundary (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (F : Finset (ContinuousMonoidHom G Circle)) (d : FiniteCharacterImage F → Circle) (hd : Measurable d)
    (c : Circle) (b : G → Circle) (hb : Measurable b)
    (h : ∀ᵐ x ∂compactHaarProbability G, d (finiteCharacterProjection F x) = c*(b (a*x)/b x)) :
    ∃ (c' : Circle) (b' : FiniteCharacterImage F → Circle), Measurable b' ∧
      ∀ᵐ y ∂compactHaarProbability (FiniteCharacterImage F), d y = c'*(b' (finiteCharacterProjection F a*y)/b' y) := by
  let μ := compactHaarProbability G
  let π := finiteCharacterProjection F
  obtain ⟨χ,hχ⟩ := nonzero_phase_coefficient b hb
  let w (x : G) := b x / χ x
  let c' := c*χ a
  let q (x : G) := d (π x)/c'
  have hw := hb.div χ.continuous.measurable
  have hr : ∀ᵐ x ∂μ, d (π x) = c' * (w (a*x)/w x) := by
    filter_upwards [h] with x hx
    rw [hx]
    change c*(b (a*x)/b x) = (c*χ a)*((b (a*x)/χ (a*x))/(b x/χ x))
    rw [div_div_div_comm,map_mul,mul_div_cancel_right, mul_assoc,mul_div_cancel]
  have hstep : ∀ᵐ x ∂μ, w (a*x) = q x*w x := hr.mono fun x hx => by
    change w (a*x) = d (π x)/c'*w x
    rw [hx,mul_div_cancel_left,div_mul_cancel]
  have hfix (u : (finiteCharacterMap F).ker) : ∀ᵐ x ∂μ, w (u.val*x) = w x := by
    apply kernel_invariant_transfer a u.val hE q w hw _ hstep hχ
    intro x
    have hπ : π u.val = 1 := Subtype.ext u.property
    simp only [q,map_mul,hπ,one_mul]
  obtain ⟨b',hb',he⟩ := descend_finite_character_phase F w hw hfix
  refine ⟨c',b',hb',?_⟩
  apply ae_eq_of_comp_cover (finiteCharacterProjection_haar F) hd (measurable_const.mul ((hb'.comp
    (measurable_const_mul (π a))).div hb'))
  filter_upwards [hr,he,(measurePreserving_mul_left μ a).quasiMeasurePreserving.ae he] with x hx hy hz
  change b' (π (a*x)) = w (a*x) at hz
  change d (π x) = c'*(b' (π a*π x)/b' (π x))
  rw [←map_mul,hz,hy]
  exact hx

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A change of fiber coordinates preserves the scalar CL equation. -/
theorem HasScalarDifference.gauge {a u : G} {f : G → Circle} (hCL : HasScalarDifference a f u)
    (h : G → Circle) (hh : Measurable h) :
    HasScalarDifference a (fun x => f x*h (a*x)/h x) u := by
  obtain ⟨c,b,hb,he⟩ := hCL
  let B (x : G) := b x*(h (u*x)/h x)
  refine ⟨c,B,hb.mul ((hh.comp (measurable_const_mul u)).div hh),?_⟩
  filter_upwards [he] with x hx
  change f (u*x)/f x = c*(b (a*x)/b x) at hx
  change (f (u*x)*h (a*(u*x))/h (u*x))/(f x*h (a*x)/h x) = c*(B (a*x)/B x)
  rw [div_div_div_comm,mul_div_mul_comm,hx,mul_left_comm a u]
  simp only [B,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm]

/-- All translation equations descend to the finite base after a gauge
change. The transfer and scalar are allowed to depend on the translation. -/
theorem finite_base_scalar_differences (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (F : Finset (ContinuousMonoidHom G Circle)) (f h : G → Circle) (hh : Measurable h)
    (d : FiniteCharacterImage F → Circle) (hd : Measurable d) (hCL : ∀ u, HasScalarDifference a f u)
    (he : ∀ᵐ x ∂compactHaarProbability G, d (finiteCharacterProjection F x) = f x*h (a*x)/h x)
    (s : FiniteCharacterImage F) : HasScalarDifference (finiteCharacterProjection F a) d s := by
  let π := finiteCharacterProjection F
  obtain ⟨u,rfl⟩ := (finiteCharacterMap F).rangeRestrict_surjective s
  have he' : (fun x => f x*h (a*x)/h x) =ᵐ[compactHaarProbability G] d ∘ π := he.mono fun _ hx => hx.symm
  obtain ⟨c,b,hb,hb'⟩ := ((hCL u).gauge h hh).congr_ae he'
  apply finite_base_quasi_coboundary a hE F (rotationDifference d (π u)) ((hd.comp (measurable_const_mul _)).div hd) c b hb
  filter_upwards [hb'] with x hx
  change d (π u*π x)/d (π x) = _
  rw [←map_mul]
  exact hx

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}
  {A : AbelianQuadraticCover T S} {M : KroneckerRotationModel T} (L : QuadraticTorusModel A M)

/-- The true finite torus model satisfies the scalar CL equation over its
own finite-dimensional base in every vertical direction of its coordinates. -/
theorem QuadraticTorusModel.coordinate_cl (i : Fin L.dim) (s : FiniteCharacterImage L.base) :
    HasScalarDifference (finiteCharacterProjection L.base M.generator) (fun y => L.cocycle.val 1 y i) s := by
  let ξ := compactHaarProbability A.Fiber
  have hp : MeasurePreserving Prod.fst (μ.prod ξ) μ := measurePreserving_fst
  have hT := ergodic_ae_factor hp A.ergodic (T.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  have hE : Ergodic (fun x => M.generator*x) (compactHaarProbability M.Group) := by
    simpa only [haarRotation,zpow_one] using M.rotation_ergodic hT
  apply finite_base_scalar_differences M.generator hE L.base
    (fun x => L.coordinates i (A.cocycle.val 1 (M.readout x))) (fun x => L.gauge x i)
    ((measurable_pi_apply i).comp L.measurable_gauge) _ ((measurable_pi_apply i).comp (L.cocycle.measurable 1))
    (A.character_conze_lesigne_on M (L.coordinates i).toMonoidHom (L.coordinates i).continuous)
  exact L.equation.mono fun x hx => by simpa only [zpow_one,Function.comp_apply] using hx 1 i

/-- Above each translation one torus transfer solves all coordinate
equations at once, giving an actual element of the two-step lift group. -/
theorem QuadraticTorusModel.lifts_onto :
    Surjective ((MonoidHom.fst _ _).comp (rotationLiftParameters (finiteCharacterProjection L.base M.generator)
      (AEEqFun.mk (L.cocycle.val 1) (L.cocycle.measurable 1).stronglyMeasurable.aestronglyMeasurable))) := by
  intro s
  choose c b hb he using fun i => L.coordinate_cl i s
  let B (x : FiniteCharacterImage L.base) (i : Fin L.dim) := b i x
  have hB : Measurable B := Measurable.of_eval hb
  let a := finiteCharacterProjection L.base M.generator
  have h : ∀ᵐ x ∂compactHaarProbability (FiniteCharacterImage L.base),
      L.cocycle.val 1 (s*x)/L.cocycle.val 1 x = c*(B (a*x)/B x) :=
    (ae_all_iff.mpr he).mono fun _ hx => funext hx
  exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae a s _ B (L.cocycle.measurable 1) hB c h⟩,rfl⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

private theorem probability_of_cover {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} {φ : X → Y} (h : MeasurePreserving φ μ ν) :
    IsProbabilityMeasure ν := h.map_eq ▸ (inferInstance : IsProbabilityMeasure (μ.map φ))

private theorem countablySeparated_cosets {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SecondCountableTopology L] (Γ : Subgroup L) (hΓ : IsClosed (Γ : Set L)) :
    @MeasurableSpace.CountablySeparated (L ⧸ Γ) (borel _) := by
  let : IsClosed (Γ : Set L) := hΓ
  borelize (L ⧸ Γ)
  infer_instance

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [mG : MeasurableSpace G] [BorelSpace G] [Fintype ι]
  {a : G} (D : StrictFactorCocycle (haarRotation a) mG (ι → Circle))

abbrev strictCoordinatePhase (i : ι) : HaarPhase G Circle :=
  AEEqFun.mk (fun y => D.val 1 y i) (((measurable_pi_apply i).comp (D.measurable 1)).stronglyMeasurable.aestronglyMeasurable)

abbrev strictLiftGroup := synchronizedLifts a (strictCoordinatePhase D)

variable (hE : Ergodic (fun x => a*x) (compactHaarProbability G))

/-- A torus-valued CL extension is measurably conjugate to one actual
translation of a compact homogeneous space. Its time and vertical
translations are elements of a fixed, explicit locally compact group. -/
theorem strict_toral_homogeneous_presentation
    (hCL : ∀ i s, HasScalarDifference a (fun y => D.val 1 y i) s) :
    let f := strictCoordinatePhase D
    let H := strictLiftGroup D
    let T := D.groupLift (compactHaarProbability (ι → Circle))
    let ρ := (compactHaarProbability G).prod (compactHaarProbability (ι → Circle))
    LocallyCompactSpace H ∧ ∃ x₀ : G,
      let Γ := synchronizedLattice a f hE x₀
      let Q := H ⧸ Γ
      letI : MeasurableSpace Q := borel Q
      IsClosed (Γ : Set H) ∧ DiscreteTopology Γ ∧ CompactSpace Q ∧
      ∃ (E : (G × (ι → Circle)) ≃ᵐ Q) (ν : Measure Q), IsProbabilityMeasure ν ∧
        MeasurePreserving E ρ ν ∧ (∀ g : H, MeasurePreserving (fun q : Q => g • q) ν ν) ∧
        (∀ᵐ r ∂ρ, ∀ k : ℤ, E (T.shift k r) = (synchronizedTime a f)⁻¹^k • E r) ∧
        (∀ (r : G × (ι → Circle)) (v : ι → Circle), E (r.1,r.2*v) = (synchronizedVertical a f v)⁻¹ • E r) := by
  let f := strictCoordinatePhase D
  have hf (i : ι) : (f i : G → Circle) =ᵐ[compactHaarProbability G] fun y => D.val 1 y i := AEEqFun.coeFn_mk _ _
  have hs (i : ι) : Surjective (liftBase a (f i)) := by
    intro s
    obtain ⟨c,b,hb,he⟩ := hCL i s
    exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae a s _ b ((measurable_pi_apply i).comp (D.measurable 1)) hb c he⟩,rfl⟩
  refine ⟨synchronizedLifts_locally_compact a f hE hs,?_⟩
  obtain ⟨j,hj,hr⟩ := synchronized_borel_section a f hE hs
  obtain ⟨x₀,w,hw,h⟩ := synchronized_time_gauge a f hE j hr hj
  let Γ := synchronizedLattice a f hE x₀
  let Q := strictLiftGroup D ⧸ Γ
  let : IsClosed (Γ : Set (strictLiftGroup D)) := synchronizedLattice_closed a f hE x₀
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  borelize ↥(strictLiftGroup D)
  let τ := synchronizedTime a f
  let p := synchronizedBase a f
  let e := synchronizedEvaluation a f hE x₀
  let z := synchronizedKernelVertical a f
  let Q' := ↥(synchronizedLifts a f) ⧸ liftOriginLattice p e
  let : IsClosed (liftOriginLattice p e : Set (synchronizedLifts a f)) := synchronizedLattice_closed a f hE x₀
  let : MeasurableSpace Q' := borel Q'
  let : BorelSpace Q' := ⟨rfl⟩
  let : MeasurableSpace.CountablySeparated Q' := countablySeparated_cosets (liftOriginLattice p e)
    (synchronizedLattice_closed a f hE x₀)
  have he : ∀ᵐ y ∂compactHaarProbability G, w y*D.val 1 (y*x₀) = e (liftCosetIncrement p j hr τ y)*w (y*a) := by
    filter_upwards [h,(measurePreserving_mul_right (compactHaarProbability G) x₀).quasiMeasurePreserving.ae (ae_all_iff.mpr hf)]
      with y hy hy'
    have eq : (fun i => f i (y*x₀)) = D.val 1 (y*x₀) := funext hy'
    rwa [eq] at hy
  obtain ⟨E,ν,hEν,hinv,ht,hv⟩ := coset_cocycle_conjugacy p e z (synchronizedEvaluation_vertical a f hE x₀)
    ((continuous_synchronizedVertical a f).subtype_mk _) (continuous_synchronizedEvaluation a f hE x₀)
    (synchronizedVertical_central a f) j hj hr τ a x₀ rfl D w hw he
  have hν : IsProbabilityMeasure ν := probability_of_cover hEν
  exact ⟨x₀,synchronizedLattice_closed a f hE x₀,synchronizedLattice_discrete a f hE x₀,
    synchronizedCoset_compact a f hE hs x₀,E,ν,hν,hEν,hinv,ht,hv⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- A continuous group character trivial on the point stabilizer
descends to a genuine continuous eigenfunction of every translation. -/
def cosetCharacter (Γ : Subgroup H) (χ : ContinuousMonoidHom H Circle) (hχ : ∀ g ∈ Γ, χ g = 1) :
    C(H ⧸ Γ,Circle) where
  toFun q := Quotient.liftOn' q χ (fun x y h => by
    have he := hχ (x⁻¹*y) ((QuotientGroup.leftRel_apply.mp h))
    rwa [map_mul,map_inv,inv_mul_eq_one] at he)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr χ.continuous

theorem cosetCharacter_smul (Γ : Subgroup H) (χ : ContinuousMonoidHom H Circle)
    (hχ : ∀ g ∈ Γ, χ g = 1) (g : H) (q : H ⧸ Γ) :
    cosetCharacter Γ χ hχ (g • q) = χ g * cosetCharacter Γ χ hχ q := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  exact map_mul χ g x

variable {B V : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [mB : MeasurableSpace B] [BorelSpace B] [CommGroup V] [MetricSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [MeasurableSpace V] [BorelSpace V] {a : B}
  (D : StrictFactorCocycle (haarRotation a) mB V)

/-- A horizontal character of any homogeneous presentation restricts to
a quasi-coboundary character of the original vertical cocycle. The
vertical equivariance holds pointwise, so the transfer is legitimately
read at the single fiber point one. -/
theorem vertical_character_is_quasi (Γ : Subgroup H) [MeasurableSpace (H ⧸ Γ)] [BorelSpace (H ⧸ Γ)]
    (φ : B × V → H ⧸ Γ) (hm : Measurable φ) (g : H) (z : ContinuousMonoidHom V H)
    (ht : ∀ᵐ r ∂(compactHaarProbability B).prod (compactHaarProbability V),
      φ ((D.groupLift (compactHaarProbability V)).shift 1 r) = g • φ r)
    (hv : ∀ (r : B × V) (v : V), φ (r.1,r.2*v) = (z v)⁻¹ • φ r)
    (χ : ContinuousMonoidHom H Circle) (hχ : ∀ s ∈ Γ, χ s = 1) :
    ∃ b : B → Circle, Measurable b ∧ ∀ᵐ y ∂compactHaarProbability B,
      (χ.comp z) (D.val 1 y) = (χ g)⁻¹ * (b (a*y)/b y) := by
  let ψ := χ.comp z
  let F := cosetCharacter Γ χ hχ
  let b (y : B) := F (φ (y,1))
  have hfib (y : B) (v : V) : F (φ (y,v)) = (ψ v)⁻¹*b y := by
    have h := hv (y,1) v
    change φ (y,1*v) = (z v)⁻¹ • φ (y,1) at h
    rw [one_mul] at h
    rw [h,cosetCharacter_smul,map_inv]
    rfl
  refine ⟨b,F.continuous.measurable.comp (hm.comp (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with y hy
  obtain ⟨v,heq⟩ := hy.exists
  have he := congrArg F heq
  change F (φ (a^((1:ℤ))*y,D.val 1 y*v)) = F (g • φ (y,v)) at he
  rw [zpow_one,cosetCharacter_smul,hfib,hfib,map_mul,mul_inv_rev] at he
  have he' : (ψ (D.val 1 y))⁻¹*b (a*y) = χ g*b y := by
    apply mul_left_cancel (a := (ψ v)⁻¹)
    calc
      _ = ((ψ v)⁻¹*(ψ (D.val 1 y))⁻¹)*b (a*y) := (mul_assoc _ _ _).symm
      _ = _ := by rw [he]; ac_rfl
  calc
    ψ (D.val 1 y) = b (a*y)/(χ g*b y) := by
      rw [←he']
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_inv_cancel_left]
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ac_rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [mB : MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {a : B} (D : StrictFactorCocycle (haarRotation a) mB V)

/-- If the original cocycle has no nontrivial vertical quasi-eigencharacter,
its homogeneous presentation has closed commutator equal to the entire
vertical group. The proof applies equally to a reduced presentation. -/
theorem homogeneous_derived_eq_vertical (Γ : Subgroup H) (hΓ : IsClosed (Γ : Set H)) [CompactSpace (H ⧸ Γ)]
    [MeasurableSpace (H ⧸ Γ)] [BorelSpace (H ⧸ Γ)] (z : ContinuousMonoidHom V H)
    (hcom : commutator H ≤ z.toMonoidHom.range) (hdis : Disjoint z.toMonoidHom.range Γ)
    (φ : B × V → H ⧸ Γ) (hm : Measurable φ) (g : H)
    (ht : ∀ᵐ r ∂(compactHaarProbability B).prod (compactHaarProbability V),
      φ ((D.groupLift (compactHaarProbability V)).shift 1 r) = g • φ r)
    (hv : ∀ (r : B × V) (v : V), φ (r.1,r.2*v) = (z v)⁻¹ • φ r)
    (hrig : ∀ (ψ : ContinuousMonoidHom V Circle) (c : Circle) (b : B → Circle), Measurable b →
      (∀ᵐ y ∂compactHaarProbability B, ψ (D.val 1 y) = c*(b (a*y)/b y)) → ψ = 1) :
    (commutator H).topologicalClosure = z.toMonoidHom.range := by
  let C := (commutator H).topologicalClosure
  let V₀ := z.toMonoidHom.range
  have hV : IsCompact (V₀ : Set H) := isCompact_range z.continuous
  have hCV : C ≤ V₀ := Subgroup.topologicalClosure_minimal _ hcom hV.isClosed
  have hC : IsCompact (C : Set H) := hV.of_isClosed_subset (commutator H).isClosed_topologicalClosure hCV
  refine le_antisymm hCV ?_
  intro k hk
  by_contra h
  obtain ⟨χ,hχ,hkχ⟩ := horizontal_character_of_vertical_gap Γ C V₀ hΓ hC
    (commutator H).le_topologicalClosure hCV hdis hk h
  obtain ⟨b,hb,he⟩ := vertical_character_is_quasi D Γ φ hm g z ht hv χ hχ
  have he' := hrig (χ.comp z) (χ g)⁻¹ b hb he
  obtain ⟨v,rfl⟩ := hk
  exact hkχ (DFunLike.congr_fun he' v)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [hHaus : T2Space H] [hCount : SecondCountableTopology H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [mB : MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {a : B} (D : StrictFactorCocycle (haarRotation a) mB V)

include hHaus hCount in
/-- The derived group of every open reduction that contains both the
time and the vertical torus has the same closed vertical group. This
avoids introducing extra lattice directions from the ambient lift group. -/
theorem open_reduced_derived_eq_vertical (Γ K : Subgroup H) (hΓ : IsClosed (Γ : Set H)) (hK : IsOpen (K : Set H))
    [CompactSpace (H ⧸ Γ)] [MeasurableSpace (H ⧸ Γ)] [BorelSpace (H ⧸ Γ)] (z : ContinuousMonoidHom V H)
    (hcom : commutator H ≤ z.toMonoidHom.range) (hdis : Disjoint z.toMonoidHom.range Γ) (hVK : z.toMonoidHom.range ≤ K)
    (φ : B × V → H ⧸ Γ) (hm : Measurable φ) (g : K) (law : Measure (H ⧸ Γ)) [IsProbabilityMeasure law]
    (hinv : ∀ h : H, MeasurePreserving (fun q : H ⧸ Γ => h • q) law law) (hE : Ergodic (fun q : H ⧸ Γ => g.val • q) law)
    (ht : ∀ᵐ r ∂(compactHaarProbability B).prod (compactHaarProbability V),
      φ ((D.groupLift (compactHaarProbability V)).shift 1 r) = g.val • φ r)
    (hv : ∀ (r : B × V) (v : V), φ (r.1,r.2*v) = (z v)⁻¹ • φ r)
    (hrig : ∀ (ψ : ContinuousMonoidHom V Circle) (c : Circle) (b : B → Circle), Measurable b →
      (∀ᵐ y ∂compactHaarProbability B, ψ (D.val 1 y) = c*(b (a*y)/b y)) → ψ = 1) :
    (commutator K).topologicalClosure = z.toMonoidHom.range.subgroupOf K := by
  let : SecondCountableTopology K := (Topology.IsInducing.subtypeVal (t := (K : Set H))).secondCountableTopology
  let Γ' := Γ.subgroupOf K
  let Q' := K ⧸ Γ'
  let : MulAction.IsPretransitive K (H ⧸ Γ) := open_subgroup_transitive_of_ergodic Γ K hK law hinv g hE
  let e := reducedCosetHomeomorph K Γ hK
  let : CompactSpace Q' := e.symm.surjective.compactSpace e.symm.continuous
  borelize Q'
  let z' : ContinuousMonoidHom V K := ⟨z.toMonoidHom.codRestrict K (fun v => hVK ⟨v,rfl⟩),z.continuous.subtype_mk _⟩
  have hrange : z'.toMonoidHom.range = z.toMonoidHom.range.subgroupOf K := by
    ext k
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,Subtype.ext hv⟩
  have hc : commutator K ≤ z'.toMonoidHom.range := by
    rw [hrange]
    intro k hk
    apply hcom
    have h : k.val ∈ (commutator K).map K.subtype := ⟨k,hk,rfl⟩
    rw [map_commutator_eq] at h
    exact Subgroup.commutator_mono le_top le_top h
  have hd : Disjoint z'.toMonoidHom.range Γ' := by
    rw [hrange]
    exact Subgroup.disjoint_def.mpr (fun {k} hv hγ => Subtype.ext (Subgroup.disjoint_def.mp hdis hv hγ))
  rw [←hrange]
  apply homogeneous_derived_eq_vertical D Γ' (hΓ.preimage continuous_subtype_val) z' hc hd (e.symm ∘ φ)
    (e.symm.continuous.measurable.comp hm) g _ _ hrig
  · filter_upwards [ht] with r hr
    change e.symm _ = _
    rw [hr,reducedCosetHomeomorph_symm_smul]
    rfl
  · intro r v
    change e.symm _ = _
    rw [hv]
    exact reducedCosetHomeomorph_symm_smul K Γ hK (z' v)⁻¹ (φ r)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))

include hE

/-- The kernel of both abelian parameters consists of genuine constant
fiber rotations. Ergodicity forces the phase in the kernel to be constant. -/
theorem lift_eq_vertical_of_parameters (f : HaarPhase G Circle) (k : rotationLiftGroup a f)
    (hk : rotationLiftParameters a f k = 1) : ∃ d, liftVertical a f d = k := by
  obtain ⟨⟨⟨b,s⟩,c⟩,hm⟩ := k
  change (s,c) = (1,1) at hk
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
  have h := (rotationLiftGroup_mem_iff a 1 f b 1).mp hm
  have h' : b*f = f*haarPhaseAction G Circle a b := by
    change b * haarPhaseAction G Circle 1 f = 1 * (f * haarPhaseAction G Circle a b) at h
    simpa using h
  have he : haarPhaseAction G Circle a b = b := mul_left_cancel (h'.symm.trans (mul_comm b f))
  have hi := (haarPhaseAction_ae G Circle a b).symm
  rw [he] at hi
  obtain ⟨d,hd⟩ := hE.ae_eq_const_of_ae_eq_comp₀ b.measurable.nullMeasurable hi
  have hb : b = AEEqFun.const G d := AEEqFun.ext (hd.trans (AEEqFun.coeFn_const G d).symm)
  subst b
  exact ⟨d,rfl⟩

/-- Every commutator of the synchronized group acts as a constant
vertical translation in the very same torus coordinates. -/
theorem synchronized_commutator_vertical (f : ι → HaarPhase G Circle) :
    commutator (synchronizedLifts a f) ≤ (synchronizedVertical a f).range := by
  intro k hk
  have hb := Group.Abelianization.commutator_le_ker (synchronizedBase a f) hk
  have hi (i : ι) : rotationLiftParameters a (f i) (synchronizedCoordinate a f i k) = 1 :=
    Group.Abelianization.commutator_le_ker ((rotationLiftParameters a (f i)).comp (synchronizedCoordinate a f i)) hk
  choose d hd using fun i => lift_eq_vertical_of_parameters a hE (f i) _ (hi i)
  refine ⟨d,Subtype.ext (Prod.ext ?_ (funext hd))⟩
  exact (show synchronizedBase a f k = 1 from hb).symm

theorem synchronized_closed_commutator_vertical [Fintype ι] (f : ι → HaarPhase G Circle) :
    (commutator (synchronizedLifts a f)).topologicalClosure ≤ (synchronizedVertical a f).range := by
  apply Subgroup.topologicalClosure_minimal _ (synchronized_commutator_vertical a hE f)
  exact (isCompact_range (continuous_synchronizedVertical a f)).isClosed

end

end OddLogChowla

end
