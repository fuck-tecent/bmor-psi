import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentPhaseDescent

section

namespace OddLogChowla

open MeasureTheory Set Function Filter
open scoped ComplexConjugate

noncomputable section

variable {X : Type*} [MeasurableSpace X]

def weightedSquareMode (μ : Measure (SquareVertices X)) (J : UnitObservation (SquareVertices X))
    (f : X → Circle) (a b c d : Bool) : ℂ :=
  ∫ z, (J z : ℂ) * (squareCharacterMode f a b c d z : ℂ) ∂μ

theorem integrable_weightedSquareMode (μ : Measure (SquareVertices X)) [IsFiniteMeasure μ]
    (J : UnitObservation (SquareVertices X)) {f : X → Circle} (hf : Measurable f) (a b c d : Bool) :
    Integrable (fun z => (J z : ℂ) * (squareCharacterMode f a b c d z : ℂ)) μ := by
  apply (integrable_const (c := (1 : ℝ))).mono'
    (((Complex.continuous_ofReal.measurable.comp J.measurable).mul
      (measurable_subtype_coe.comp (measurable_squareCharacterMode hf a b c d))).aestronglyMeasurable)
  filter_upwards with z
  change ‖(J z : ℂ) * (squareCharacterMode f a b c d z : ℂ)‖ ≤ 1
  simpa only [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs] using J.unit z

private theorem sum_signed (z : Circle) : (∑ b : Bool, (signedCircle b z : ℂ)) = (2:ℂ)*(z:ℂ).re := by
  rw [Fintype.sum_bool]
  change (z:ℂ) + (↑(z⁻¹):ℂ) = _
  rw [Circle.coe_inv_eq_conj,Complex.add_conj]
  push_cast
  rfl

omit [MeasurableSpace X] in
/-- Expand the real tensor on the four vertices in all sixteen circle modes. -/
theorem real_square_sum (f : X → Circle) (z : SquareVertices X) :
    (∑ i : Bool × Bool × Bool × Bool, (squareCharacterMode f i.1 i.2.1 i.2.2.1 i.2.2.2 z : ℂ)) =
      16 * ((f z.1.1 : ℂ).re * (f z.1.2 : ℂ).re * (f z.2.1 : ℂ).re * (f z.2.2 : ℂ).re : ℝ) := by
  calc
    _ = (∑ a : Bool, (signedCircle a (f z.1.1) : ℂ)) * (∑ b : Bool, (signedCircle b (f z.1.2) : ℂ)) *
        (∑ c : Bool, (signedCircle c (f z.2.1) : ℂ)) * (∑ d : Bool, (signedCircle d (f z.2.2) : ℂ)) := by
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,squareCharacterMode,Circle.coe_mul]
      ring
    _ = _ := by simp only [sum_signed,Complex.ofReal_mul]; ring

theorem some_weightedSquareMode (μ : Measure (SquareVertices X)) [IsFiniteMeasure μ]
    (J : UnitObservation (SquareVertices X)) {f : X → Circle} (hf : Measurable f)
    (hn : (∫ z, ((f z.1.1 : ℂ).re * (f z.1.2 : ℂ).re * (f z.2.1 : ℂ).re * (f z.2.2 : ℂ).re) * J z ∂μ) ≠ 0) :
    ∃ a b c d, weightedSquareMode μ J f a b c d ≠ 0 := by
  classical
  by_contra! h
  let F (i : Bool × Bool × Bool × Bool) (z : SquareVertices X) :=
    (J z : ℂ) * (squareCharacterMode f i.1 i.2.1 i.2.2.1 i.2.2.2 z : ℂ)
  have hz : (∫ z, ∑ i, F i z ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => integrable_weightedSquareMode μ J hf i.1 i.2.1 i.2.2.1 i.2.2.2)]
    exact Finset.sum_eq_zero (fun i _ => h _ _ _ _)
  let v (z : SquareVertices X) := (f z.1.1 : ℂ).re * (f z.1.2 : ℂ).re * (f z.2.1 : ℂ).re * (f z.2.2 : ℂ).re * J z
  have he (z : SquareVertices X) : (∑ i, F i z) = (16:ℂ) * (v z : ℂ) := by
    dsimp only [F]
    rw [←Finset.mul_sum,real_square_sum]
    dsimp only [v]
    push_cast
    ring
  simp_rw [he] at hz
  rw [integral_const_mul,integral_complex_ofReal] at hz
  exact hn (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num)))

theorem complementary_square_modes (μ : Measure (SquareVertices X)) (J : UnitObservation (SquareVertices X))
    (f : X → Circle) (a b c d : Bool) :
    weightedSquareMode μ J f (!a) (!b) (!c) (!d) = conj (weightedSquareMode μ J f a b c d) := by
  have flip (e : Bool) (w : Circle) : signedCircle (!e) w = (signedCircle e w)⁻¹ := by cases e <;> simp [signedCircle]
  unfold weightedSquareMode
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp only [squareCharacterMode,flip,Circle.coe_mul,Circle.coe_inv_eq_conj,map_mul,Complex.conj_ofReal]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped ComplexConjugate

noncomputable section

private theorem tree_signs : ∀ a b c d : Bool, a ≠ c → a ≠ b → b ≠ d →
    (a = true ∧ b = false ∧ c = false ∧ d = true) ∨
    (a = false ∧ b = true ∧ c = true ∧ d = false) := by decide

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

/-- The alternating character has a nonzero pairing with an invariant
real observable on the actual extension square. For characters of order
at most two all sixteen modes agree. For the other characters, the
three vertical edges annihilate every mode except the conjugate pair. -/
theorem AbelianQuadraticCover.character_witness (A : AbelianQuadraticCover S R)
    (χ : A.Fiber →* Circle) (hc : Continuous χ) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates 2 E
    ∃ J : UnitObservation P.cube.Space, (∀ k z, J (P.cube.diagonal.shift k z) = J z) ∧
      weightedSquareMode P.cube.measure J (fun x : Y × A.Fiber => χ x.2) true false false true ≠ 0 := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates 2 E
  let ρ : Measure (SquareVertices (Y × A.Fiber)) := P.cube.measure
  let f (x : Y × A.Fiber) := χ x.2
  have hf : Measurable f := hc.measurable.comp measurable_snd
  obtain ⟨J,hJ,hpair⟩ := exists_real_square_witness E A.order (realFiberCharacter χ hc) (realFiberCharacter_nonzero χ hc)
  refine ⟨J,hJ,?_⟩
  have hn : (∫ z, ((f z.1.1 : ℂ).re * (f z.1.2 : ℂ).re * (f z.2.1 : ℂ).re * (f z.2.2 : ℂ).re) * J z ∂ρ) ≠ 0 := by
    intro hz
    apply hpair
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans hz
    change (f z.1.1 : ℂ).re * (f z.1.2 : ℂ).re * ((f z.2.1 : ℂ).re * (f z.2.2 : ℂ).re) * J z = _
    rw [←mul_assoc]
  have : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure P.cube.measure)
  obtain ⟨a,b,c,d,hnz⟩ := some_weightedSquareMode ρ J hf hn
  by_cases horder : ∃ g, (χ g)^2 ≠ 1
  · obtain ⟨g,hg⟩ := horder
    let L := fiberLeft (Y := Y) g
    have hL : Measurable L := measurable_fst.prodMk (measurable_const.mul measurable_snd)
    have hLf (x : Y × A.Fiber) : f (L x) = χ g * f x := map_mul χ _ _
    have hfixed (V : SquareVertices (Y × A.Fiber) → SquareVertices (Y × A.Fiber)) (hV : Measurable V)
        (hhalf : MeasurePreserving (Prod.map V id) (thirdCubeLaw E) (thirdCubeLaw E)) :
        MeasurePreserving V ρ ρ ∧ J.val ∘ V =ᵐ[ρ] J.val := by
      have he : ρ = parallelogramLaw E := ergodic_second_cube_eq E A.ergodic
      rw [he]
      obtain ⟨hp,hi⟩ := fixed_of_preserving_half E.diagonal.cubeStep hV hhalf
      refine ⟨hp,?_⟩
      have h := hi (fun z => (J z : ℂ)) (Complex.continuous_ofReal.measurable.comp J.measurable)
        (ae_of_all _ (fun z => congrArg Complex.ofReal (hJ 1 z)))
      filter_upwards [h] with z hz
      exact Complex.ofReal_injective hz
    obtain ⟨hcol,hrow,hcol'⟩ := A.edges g
    obtain ⟨hc₀,hcJ⟩ := hfixed (firstColumn L) ((hL.prodMap measurable_id).prodMap (hL.prodMap measurable_id)) hcol
    obtain ⟨hr₀,hrJ⟩ := hfixed (firstRow L) ((hL.prodMap hL).prodMap measurable_id) hrow
    obtain ⟨hc₁,hcJ'⟩ := hfixed (secondColumn L) ((measurable_id.prodMap hL).prodMap (measurable_id.prodMap hL)) hcol'
    have hac : a ≠ c := by
      rintro rfl
      exact hnz (weighted_mode_vanishes hc₀ J.val J.measurable hcJ _ (measurable_squareCharacterMode hf _ _ _ _) _
        (signed_square_ne hg a) (squareCharacterMode_firstColumn hLf _ _ _ _))
    have hab : a ≠ b := by
      rintro rfl
      exact hnz (weighted_mode_vanishes hr₀ J.val J.measurable hrJ _ (measurable_squareCharacterMode hf _ _ _ _) _
        (signed_square_ne hg a) (squareCharacterMode_firstRow hLf _ _ _ _))
    have hbd : b ≠ d := by
      rintro rfl
      exact hnz (weighted_mode_vanishes hc₁ J.val J.measurable hcJ' _ (measurable_squareCharacterMode hf _ _ _ _) _
        (signed_square_ne hg b) (squareCharacterMode_secondColumn hLf _ _ _ _))
    change weightedSquareMode ρ J f true false false true ≠ 0
    intro hzero
    have hconj : weightedSquareMode ρ J f false true true false = 0 :=
      (complementary_square_modes ρ J f true false false true).trans (by rw [hzero,map_zero])
    rcases tree_signs a b c d hac hab hbd with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact hnz hzero
    · exact hnz hconj
  · have hsign (e : Bool) (x : Y × A.Fiber) : signedCircle e (f x) = f x := by
      have he : f x ^ 2 = 1 := not_not.mp (fun h => horder ⟨x.2,h⟩)
      cases e
      · exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using he)
      · rfl
    change weightedSquareMode ρ J f true false false true ≠ 0
    have he : weightedSquareMode ρ J f a b c d = weightedSquareMode ρ J f true false false true := by
      unfold weightedSquareMode squareCharacterMode
      simp only [hsign]
    exact he ▸ hnz

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

private theorem alternating_product (a b c d u v w t : Circle) :
    (a*u) * (b*v)⁻¹ * (c*w)⁻¹ * (d*t) = ((a*d)/(b*c)) * (u*v⁻¹*w⁻¹*t) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

/-- On the base parallelogram of every actual abelian quadratic cover,
each continuous character of the vertical cocycle is of type two.
The transfer works on a common conull set for all signed times. -/
theorem AbelianQuadraticCover.character_type_two (A : AbelianQuadraticCover S R)
    (χ : A.Fiber →* Circle) (hc : Continuous χ) :
    let Q := fullCubeCoordinates 2 S
    ∃ g : SquareVertices Y → Circle, Measurable g ∧ ∀ᵐ y ∂Q.cube.measure, ∀ k : ℤ,
      g (Q.cube.diagonal.shift k y) = fourVertexDerivative (A.cocycle.mapHom χ hc.measurable) k y * g y := by
  let ξ := compactHaarProbability A.Fiber
  let E := A.cocycle.groupLift ξ
  let P := fullCubeCoordinates 2 E
  let Q := fullCubeCoordinates 2 S
  let C := A.cocycle.mapHom χ hc.measurable
  let ρ : Measure (SquareVertices (Y × A.Fiber)) := P.cube.measure
  have : IsProbabilityMeasure ρ := P.cube.probability
  let π (z : SquareVertices (Y × A.Fiber)) : SquareVertices Y := ((z.1.1.1,z.1.2.1),(z.2.1.1,z.2.2.1))
  let f (x : Y × A.Fiber) := χ x.2
  let Ψ := squareCharacterMode f true false false true
  have hf : Measurable f := hc.measurable.comp measurable_snd
  have hΨ : Measurable Ψ := measurable_squareCharacterMode hf _ _ _ _
  have hp : MeasurePreserving Prod.fst (η.prod ξ) η := measurePreserving_fst
  let F := fullCubeCoordinateFactor (T := E) (S := S) (hp := hp) (fun _ _ => rfl) 2
  have hπ : MeasurePreserving π P.cube.measure Q.cube.measure := F.preserves
  have hbase := ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  have htime (k : ℤ) (z : P.cube.Space) :
      Ψ (P.cube.diagonal.shift k z) = fourVertexDerivative C k (π z) * Ψ z := by
    change χ (A.cocycle.val k z.1.1.1 * z.1.1.2) * (χ (A.cocycle.val k z.1.2.1 * z.1.2.2))⁻¹ *
      (χ (A.cocycle.val k z.2.1.1 * z.2.1.2))⁻¹ * χ (A.cocycle.val k z.2.2.1 * z.2.2.2) =
      ((χ (A.cocycle.val k z.1.1.1) * χ (A.cocycle.val k z.2.2.1)) /
        (χ (A.cocycle.val k z.1.2.1) * χ (A.cocycle.val k z.2.1.1))) *
      (χ z.1.1.2 * (χ z.1.2.2)⁻¹ * (χ z.2.1.2)⁻¹ * χ z.2.2.2)
    simp only [map_mul]
    exact alternating_product _ _ _ _ _ _ _ _
  obtain ⟨J,hJ,hn⟩ := A.character_witness χ hc
  let u (z : P.cube.Space) := (J z : ℂ) * (Ψ z : ℂ)
  have hu : Measurable u := (Complex.continuous_ofReal.measurable.comp J.measurable).mul (measurable_subtype_coe.comp hΨ)
  have hi : Integrable u P.cube.measure := integrable_weightedSquareMode ρ J hf _ _ _ _
  have hcov (k : ℤ) : ∀ᵐ z ∂P.cube.measure, u (P.cube.diagonal.shift k z) =
      ((fourVertexDerivative C k (π z) : Circle) : ℂ) * u z := by
    apply ae_of_all
    intro z
    dsimp only [u]
    rw [hJ,htime,Circle.coe_mul]
    ring
  obtain ⟨b,hb,hbne,hbtime⟩ := conditional_phase_transfer P.cube.diagonal Q.cube.diagonal hπ F.time
    (fourVertexDerivative C) (measurable_fourVertexDerivative C) u hu hi hn hcov
  obtain ⟨s,v,hs,hspos,hstable,hv,hlocal⟩ :=
    local_circle_of_complex_transfer (fourVertexDerivative C 1) b hb hbne (hbtime 1)
  obtain ⟨g,hg,hstep⟩ := fourVertex_transfer_of_local S hbase C hs hspos hstable v hv hlocal
  exact ⟨g,hg,C.squareDerivative.transfer_all_times g hstep⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ}

theorem KroneckerRotationModel.rotation_ergodic (M : KroneckerRotationModel T) (hE : Ergodic (T.shift 1) μ) :
    Ergodic ((haarRotation M.generator).shift 1) (compactHaarProbability M.Group) :=
  ergodic_ae_factor M.projects hE ((haarRotation M.generator).preserves 1).measurable (M.time.mono fun _ hx => hx 1)

theorem KroneckerRotationModel.readout_time (M : KroneckerRotationModel T) (k : ℤ) :
    M.readout ∘ (haarRotation M.generator).shift k =ᵐ[compactHaarProbability M.Group] T.shift k ∘ M.readout :=
  inverse_ae_intertwines M.projects M.lifts.measurable M.decode (T.preserves k)
    ((haarRotation M.generator).preserves k).measurable (M.time.mono fun _ hx => hx k)

def rotationDifference {G : Type*} [Group G] (f : G → Circle) (s x : G) := f (s*x) / f x

private theorem difference_ratio (a b c d : Circle) : (a*d)/(b*c) = (d/c)/(b/a) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

/-- Express the full four-vertex coboundary on rotation coordinates.
For almost every increment, the resulting kernel on two independent
Haar base points intertwines the twisted one-step factors. -/
theorem KroneckerRotationModel.character_pairs (M : KroneckerRotationModel T) (hE : Ergodic (T.shift 1) μ)
    (C : StrictFactorCocycle T mX Circle) (g : SquareVertices X → Circle) (hg : Measurable g)
    (ht : ∀ᵐ z ∂(fullCubeCoordinates 2 T).cube.measure,
      g ((fullCubeCoordinates 2 T).cube.diagonal.shift 1 z) = fourVertexDerivative C 1 z * g z) :
    let H := compactHaarProbability M.Group
    let φ := C.val 1 ∘ M.readout
    ∃ W : M.Group × M.Group × M.Group → Circle, Measurable W ∧
      ∀ᵐ s ∂H, ∀ᵐ z ∂H.prod H, W (s,M.generator*z.1,M.generator*z.2) =
        (rotationDifference φ s z.2 / rotationDifference φ s z.1) * W (s,z.1,z.2) := by
  let H := compactHaarProbability M.Group
  let a := M.generator
  let R := haarRotation a
  let P := fullCubeCoordinates 2 R
  let Q := fullCubeCoordinates 2 T
  let F := fullCubeCoordinateFactorAE (T := R) (S := T) (hp := M.lifts) (fun k => M.readout_time k) 2
  let V := rotationSquare (G := M.Group)
  let W := g ∘ F.full ∘ V
  have hV : MeasurePreserving V (H.prod (H.prod H)) P.cube.measure := rotationSquare_preserves a (M.rotation_ergodic hE)
  have hv (z : M.Group × M.Group × M.Group) :
      V (z.1,a*z.2.1,a*z.2.2) = P.cube.diagonal.shift 1 (V z) := by
    change ((a*z.2.1,z.1*(a*z.2.1)),(a*z.2.2,z.1*(a*z.2.2))) =
      ((a^(1:ℤ)*z.2.1,a^(1:ℤ)*(z.1*z.2.1)),(a^(1:ℤ)*z.2.2,a^(1:ℤ)*(z.1*z.2.2)))
    simp only [zpow_one,mul_left_comm z.1 a]
  have hratio (z : M.Group × M.Group × M.Group) :
      fourVertexDerivative C 1 (F.full (V z)) =
        rotationDifference (C.val 1 ∘ M.readout) z.1 z.2.2 / rotationDifference (C.val 1 ∘ M.readout) z.1 z.2.1 :=
    difference_ratio _ _ _ _
  refine ⟨W,hg.comp (F.preserves.measurable.comp hV.measurable),?_⟩
  apply Measure.ae_ae_of_ae_prod (μ := H) (ν := H.prod H) (p := fun z : M.Group × M.Group × M.Group =>
    W (z.1,a*z.2.1,a*z.2.2) =
      (rotationDifference (C.val 1 ∘ M.readout) z.1 z.2.2 / rotationDifference (C.val 1 ∘ M.readout) z.1 z.2.1) * W z)
  filter_upwards [hV.quasiMeasurePreserving.ae (F.time_ae 1),
    (F.preserves.comp hV).quasiMeasurePreserving.ae ht] with z hz he
  change g (F.full (V (z.1,a*z.2.1,a*z.2.2))) = _ * g (F.full (V z))
  rw [hv,hz]
  exact he.trans (congrArg (fun u => u * g (F.full (V z))) (hratio z))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The one-step Conze–Lesigne equation for a specified translation of
a circle observable on an abelian rotation. The constant can vary
with the translation. -/
def HasScalarDifference (a : G) (f : G → Circle) (s : G) : Prop :=
  ∃ (c : Circle) (b : G → Circle), Measurable b ∧ ∀ᵐ x ∂compactHaarProbability G,
    rotationDifference f s x = c * (b (a*x)/b x)

private theorem transfer_quotient {B : Type*} [CommGroup B] (c d v w b u : B) :
    (d*(v/w))/(c*(b/u)) = (d/c)*((v/b)/(w/u)) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,mul_left_comm,mul_comm]

/-- A Haar-conull set of good translations gives every translation:
write any fixed s as (s*t)/t with both t and s*t good. No simultaneous
choice or continuity of the separate transfer functions is needed. -/
theorem scalar_difference_everywhere (a : G) (f : G → Circle)
    (h : ∀ᵐ s ∂compactHaarProbability G, HasScalarDifference a f s) :
    ∀ s, HasScalarDifference a f s := by
  intro s
  let ξ := compactHaarProbability G
  have hs : ∀ᵐ t ∂ξ, HasScalarDifference a f (s*t) := (measurePreserving_mul_left ξ s).quasiMeasurePreserving.ae h
  obtain ⟨t,h₁,h₂⟩ := (h.and hs).exists
  obtain ⟨c,b,hb,ht⟩ := h₁
  obtain ⟨d,v,hv,hst⟩ := h₂
  let u (x : G) := x/t
  have hu : MeasurePreserving u ξ ξ := by simpa only [u,div_eq_mul_inv] using measurePreserving_mul_right ξ t⁻¹
  refine ⟨d/c,fun x => v (u x)/b (u x),(hv.comp hu.measurable).div (hb.comp hu.measurable),?_⟩
  filter_upwards [hu.quasiMeasurePreserving.ae ht,hu.quasiMeasurePreserving.ae hst] with x hx hy
  have hr : rotationDifference f s x =
      rotationDifference f (s*t) (u x) / rotationDifference f t (u x) := by
    have htx : t*u x = x := by simp [u,div_eq_mul_inv,mul_assoc,mul_comm]
    change f (s*x) / f x = (f ((s*t)*u x)/f (u x))/(f (t*u x)/f (u x))
    rw [mul_assoc,htx,div_div_div_cancel_right]
  have ha : u (a*x) = a*u x := by simp only [u,div_eq_mul_inv,mul_assoc]
  change rotationDifference f s x = d/c*((v (u (a*x))/b (u (a*x)))/(v (u x)/b (u x)))
  rw [hr,hx,hy,ha]
  exact transfer_quotient _ _ _ _ _ _

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A measurable circle phase is cohomologous to a constant under the
specified base rotation. -/
def rotationQuasiCoboundary (a : G) (f : G → Circle) : Prop :=
  ∃ (d : Circle) (h : G → Circle), Measurable h ∧ ∀ᵐ x ∂compactHaarProbability G, f x = d*(h (a*x)/h x)

private theorem divide_transfers {B : Type*} [CommGroup B] (u v d e c : B) (h : u/v=c*(d/e)) :
    u/d = c*(v/e) := by
  rw [div_eq_iff_eq_mul] at h
  rw [h]
  simp only [div_eq_mul_inv]
  calc
    _ = (d*d⁻¹)*(c*(v*e⁻¹)) := by ac_rfl
    _ = _ := by simp

/-- If a positive power of the cocycle is a quasi-coboundary, the same
power of every admissible CL constant is a genuine eigenvalue of the base. -/
theorem power_cl_constant_is_eigenvalue (a s : G) (f b : G → Circle) (c : Circle) (hb : Measurable b)
    {n : ℕ} (hpow : rotationQuasiCoboundary a (fun x => f x^n))
    (hcl : ∀ᵐ x ∂compactHaarProbability G, f (s*x)/f x = c*(b (a*x)/b x)) :
    c^n ∈ phaseEigenvalues (fun x : G => a*x) (compactHaarProbability G) := by
  obtain ⟨d,h,hm,ht⟩ := hpow
  let V (x : G) := h (s*x)/h x
  have hV : Measurable V := (hm.comp (measurable_const_mul s)).div hm
  refine ⟨fun x => V x/b x^n,hV.div (hb.pow_const _),?_⟩
  filter_upwards [ht,(measurePreserving_mul_left (compactHaarProbability G) s).quasiMeasurePreserving.ae ht,hcl] with x hx hs hc
  change f x ^ n = _ at hx
  change f (s*x)^n = _ at hs
  have he : (f (s*x)/f x)^n = V (a*x)/V x := by
    rw [div_pow,hx,hs,mul_div_mul_left_eq_div]
    change h (a*(s*x))/h (s*x)/(h (a*x)/h x) = h (s*(a*x))/h (a*x)/(h (s*x)/h x)
    rw [mul_left_comm s a,div_div_div_comm]
  rw [hc,mul_pow,div_pow] at he
  exact divide_transfers _ _ _ _ _ he.symm

/-- A single countable set of candidate eigenvalues works for every
translation and every choice of its measurable CL transfer. -/
theorem countable_cl_constants_of_power (a : G) (f : G → Circle) {n : ℕ} (hn : 0 < n)
    (hp : rotationQuasiCoboundary a fun x => f x^n) :
    ∃ Λ : Set Circle, Λ.Countable ∧ ∀ (s : G) (b : G → Circle) (c : Circle), Measurable b →
      (∀ᵐ x ∂compactHaarProbability G, f (s*x)/f x = c*(b (a*x)/b x)) → c ∈ Λ := by
  refine ⟨_,countable_circle_power_preimage (phaseEigenvalues_countable (measurePreserving_mul_left (compactHaarProbability G) a)) hn,?_⟩
  exact fun s b c hb ht => power_cl_constant_is_eigenvalue a s f b c hb hp ht

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The exact pairs of base translation and central constant of the CL lifts. -/
def clParameterRange (a : G) {f : G → Circle} (hf : Measurable f) : Subgroup (G × Circle) :=
  (rotationLiftParameters a (AEEqFun.mk f hf.stronglyMeasurable.aestronglyMeasurable)).range

theorem clParameterRange_iff (a s : G) {f : G → Circle} (hf : Measurable f) (c : Circle) :
    (s,c) ∈ clParameterRange a hf ↔ ∃ b : G → Circle, Measurable b ∧ ∀ᵐ x ∂compactHaarProbability G,
      f (s*x)/f x = c*(b (a*x)/b x) := by
  constructor
  · rintro ⟨⟨⟨⟨b,t⟩,d⟩,hm⟩,he⟩
    change (t,d) = (s,c) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨b,b.stronglyMeasurable.measurable,?_⟩
    let F : HaarPhase G Circle := AEEqFun.mk f hf.stronglyMeasurable.aestronglyMeasurable
    let B : HaarPhase G Circle := AEEqFun.mk (b : G → Circle) b.aestronglyMeasurable
    have hB : B = b := b.mk_coeFn
    have h' : B * haarPhaseAction G Circle t F = AEEqFun.const G d * (F * haarPhaseAction G Circle a B) := by
      rw [hB]
      exact (rotationLiftGroup_mem_iff a _ _ b _).mp hm
    have hreal : ∀ᵐ x ∂compactHaarProbability G, b x * f (t*x) = d*(f x*b (a*x)) := AEEqFun.mk_eq_mk.mp h'
    filter_upwards [hreal] with x heq
    apply (div_eq_iff_eq_mul).mpr
    calc
      f (t*x) = (b x)⁻¹*(b x*f (t*x)) := by group
      _ = (b x)⁻¹*(d*(f x*b (a*x))) := by rw [heq]
      _ = d*(b (a*x)/b x)*f x := by simp only [div_eq_mul_inv]; ac_rfl
  · rintro ⟨b,hb,ht⟩
    exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae _ _ f b hf hb c ht⟩,rfl⟩

theorem measurableSet_clParameterRange (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {f : G → Circle} (hf : Measurable f) (c : Circle) : MeasurableSet {s | (s,c) ∈ clParameterRange a hf} := by
  let q (z : G × G) := (f (z.1*z.2)/f z.2)/c
  have hq : Measurable q := ((hf.comp (measurable_fst.mul measurable_snd)).div (hf.comp measurable_snd)).div measurable_const
  let T := haarRotation a
  have he : Ergodic (T.shift 1) (compactHaarProbability G) := by simpa only [T,haarRotation,zpow_one] using hE
  have hh (s : G) : (s,c) ∈ clParameterRange a hf ↔ HasInvariantPhase (T.shift 1) (fun x => q (s,x)) (compactHaarProbability G) := by
    rw [clParameterRange_iff]
    constructor
    · rintro ⟨b,hb,ht⟩
      refine ⟨b,hb,ht.mono fun x hx => ?_⟩
      simp only [T,haarRotation,zpow_one,q,hx,mul_div_cancel_left,div_mul_cancel]
    · rintro ⟨b,hb,ht⟩
      refine ⟨b,hb,ht.mono fun x hx => ?_⟩
      change b (a^(1:ℤ)*x) = (f (s*x)/f x/c)*b x at hx
      rw [zpow_one] at hx
      rw [hx,mul_div_cancel_right,mul_comm c,div_mul_cancel]
  simp_rw [hh]
  exact measurableSet_invariantPhase T he q hq

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- With a countable obstruction set, one scalar slice of the lift group
is Haar-conull. Dividing two lifts in that same slice removes the scalar
for every prescribed translation, including individual exceptional points. -/
theorem pure_differences_of_quasi_power (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {f : G → Circle} (hf : Measurable f) (hcl : ∀ s, HasScalarDifference a f s)
    {n : ℕ} (hn : 0 < n) (hp : rotationQuasiCoboundary a fun x => f x^n) :
    ∀ s, HasInvariantPhase (fun x => a*x) (rotationDifference f s) (compactHaarProbability G) := by
  let H := compactHaarProbability G
  let L := clParameterRange a hf
  obtain ⟨Λ,hcnt,hΛ⟩ := countable_cl_constants_of_power a f hn hp
  let : Countable Λ := hcnt
  have ha : (a,1) ∈ L := (clParameterRange_iff a a hf 1).mpr ⟨f,hf,ae_of_all _ fun x => by simp⟩
  have hstab (s : G) (c : Circle) : (a*s,c) ∈ L ↔ (s,c) ∈ L := by
    constructor
    · intro h
      simpa using L.mul_mem (L.inv_mem ha) h
    · intro h
      simpa using L.mul_mem ha h
  obtain ⟨c,hslice⟩ : ∃ c : Λ, ∀ᵐ s ∂H, (s,(c:Circle)) ∈ L := by
    by_contra hnone
    have hz (c : Λ) : ∀ᵐ s ∂H, (s,(c:Circle)) ∉ L := by
      let A := {s : G | (s,(c:Circle)) ∈ L}
      have hm : MeasurableSet A := measurableSet_clParameterRange a hE hf c
      have hi : (fun x => a*x) ⁻¹' A =ᵐ[H] A := ae_of_all _ fun x => hstab x c
      have hor := hE.toPreErgodic.measure_self_or_compl_eq_zero hm.nullMeasurableSet hi
      exact measure_eq_zero_iff_ae_notMem.mp (hor.resolve_right (fun e => hnone ⟨c,mem_ae_iff.mpr e⟩))
    obtain ⟨s,hs⟩ := (ae_all_iff.mpr hz).exists
    obtain ⟨d,b,hb,ht⟩ := hcl s
    exact hs ⟨d,hΛ s b d hb ht⟩ ((clParameterRange_iff a s hf d).mpr ⟨b,hb,ht⟩)
  intro s
  obtain ⟨t,ht,hst⟩ := (hslice.and ((measurePreserving_mul_left H s).quasiMeasurePreserving.ae hslice)).exists
  have h : (s,1) ∈ L := by
    have e := L.div_mem hst ht
    simpa using e
  obtain ⟨b,hb,ht⟩ := (clParameterRange_iff a s hf 1).mp h
  exact ⟨b,hb,ht.mono fun x hx => div_eq_iff_eq_mul.mp (by simpa only [rotationDifference,one_mul] using hx.symm)⟩

end

end OddLogChowla

end
