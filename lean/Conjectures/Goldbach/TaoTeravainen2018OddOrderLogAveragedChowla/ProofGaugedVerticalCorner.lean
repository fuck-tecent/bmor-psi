import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The phase of the n-th iterate of a circle skew rotation, as a
homomorphism in the generator multiplier. -/
def rotationTimePhase (a : G) : ℕ → HaarPhase G Circle →* HaarPhase G Circle
  | 0 => 1
  | n+1 => MonoidHom.id _ * ((haarPhaseAction G Circle a).toMonoidHom.comp (rotationTimePhase a n))

theorem rotationTimePhase_one (a : G) (f : HaarPhase G Circle) : rotationTimePhase a 1 f = f := by
  change f * haarPhaseAction G Circle a 1 = f
  rw [map_one,mul_one]

theorem rotationTimePhase_motion (a : G) (f : HaarPhase G Circle) (n : ℕ) :
    ((⟨f,a⟩ : HaarPhaseMotion G Circle)^n).left = rotationTimePhase a n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',SemidirectProduct.mul_left,ih]
    rfl

theorem rotationPhaseDerivative_translation (s a : G) (f : HaarPhase G Circle) :
    rotationPhaseDerivative s (haarPhaseAction G Circle a f) =
      haarPhaseAction G Circle a (rotationPhaseDerivative s f) := by
  change haarPhaseAction G Circle s (haarPhaseAction G Circle a f) / _ =
    haarPhaseAction G Circle a (haarPhaseAction G Circle s f / f)
  rw [map_div]
  congr 1
  have he := congrArg (fun g : MulAut (HaarPhase G Circle) => g f)
    ((map_mul (haarPhaseAction G Circle) s a).symm.trans ((congrArg _ (mul_comm s a)).trans (map_mul _ a s)))
  exact he

theorem rotationTimePhase_derivative (a s : G) (n : ℕ) (f : HaarPhase G Circle) :
    rotationTimePhase a n (rotationPhaseDerivative s f) = rotationPhaseDerivative s (rotationTimePhase a n f) := by
  induction n with
  | zero => exact (map_one _).symm
  | succ n ih =>
    change rotationPhaseDerivative s f * haarPhaseAction G Circle a (rotationTimePhase a n (rotationPhaseDerivative s f)) =
      rotationPhaseDerivative s (f * haarPhaseAction G Circle a (rotationTimePhase a n f))
    rw [map_mul,rotationPhaseDerivative_translation,ih]

theorem isometry_haarPhaseAction (s : G) : Isometry (haarPhaseAction G Circle s) := by
  apply Isometry.of_dist_eq
  intro f g
  let μ := compactHaarProbability G
  change dist (circlePhaseVector μ (haarPhaseAction G Circle s f)) (circlePhaseVector μ (haarPhaseAction G Circle s g)) =
    dist (circlePhaseVector μ f) (circlePhaseVector μ g)
  rw [circlePhaseVector_translation,circlePhaseVector_translation,dist_smul]

theorem circlePhaseVector_one_norm {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ‖circlePhaseVector μ 1‖ = 1 := by
  have h := congrArg Complex.re (circlePhaseMean_one μ)
  change (inner ℂ (circlePhaseVector μ 1) (circlePhaseVector μ 1)).re = 1 at h
  rw [← RCLike.re_to_complex,inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (circlePhaseVector μ 1)]

/-- Uniform control of the positive iterates gives a nonzero invariant
vector, even if the individual errors do not tend to zero. -/
theorem unitary_fixed_of_near_iterates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : E ≃ₗᵢ[ℂ] E) (v : E) {r : ℝ} (hr : r < ‖v‖) (h : ∀ n : ℕ, dist (U^[n] v) v ≤ r) :
    ∃ w : E, w ≠ 0 ∧ U w = w := by
  let w := (unitaryFixedSpace U).starProjection v
  have hm : w ∈ Metric.closedBall v r := by
    apply Metric.isClosed_closedBall.mem_of_tendsto (unitaryMean_tendsto U v)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change dist (birkhoffAverage ℂ U id n v) v ≤ r
    have hc := congrFun (birkhoffAverage_const ℂ U v (n := n) (by exact_mod_cast hn.ne')) v
    rw [dist_eq_norm]
    calc
      _ = ‖birkhoffAverage ℂ U (id - fun _ => v) n v‖ := by rw [birkhoffAverage_sub_apply,hc]
      _ ≤ ‖(n : ℂ)⁻¹‖ * ∑ i ∈ Finset.range n, ‖U^[i] v - v‖ := by
        rw [birkhoffAverage,norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖(n : ℂ)⁻¹‖ * ∑ _i ∈ Finset.range n, r :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by simpa only [dist_eq_norm] using h i) (norm_nonneg _)
      _ = r := by simp [hn.ne']
  refine ⟨w,fun hz => ?_,(unitaryFixedSpace U).starProjection_apply_mem v⟩
  change dist w v ≤ r at hm
  rw [hz,dist_zero_left] at hm
  exact hr.not_ge hm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem affine_phase_const_of_near_one (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {b : HaarPhase G Circle} (hb : b ∈ rotationAffinePhases a) (hd : dist 1 b < 1) :
    ∃ t : Circle, b = scalarPhaseHom G t := by
  let μ := compactHaarProbability G
  let V := circlePhaseVector μ
  have hbound : ‖circlePhaseMean μ 1 - circlePhaseMean μ b‖ ≤ dist 1 b := by
    change ‖inner ℂ (V 1) (V 1) - inner ℂ (V 1) (V b)‖ ≤ dist (V 1) (V b)
    rw [←inner_sub_right,dist_eq_norm]
    simpa only [V,circlePhaseVector_one_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (V 1) (V 1 - V b)
  have hm : circlePhaseMean μ b ≠ 0 := by
    intro hz
    rw [circlePhaseMean_one,hz,sub_zero,norm_one] at hbound
    exact hd.not_ge hbound
  obtain ⟨c,hc⟩ := hb
  change AEEqFun.const G c = haarPhaseAction G Circle a b / b at hc
  exact (circlePhase_eigen_const_of_mean_ne_zero a hE b c (div_eq_iff_eq_mul.mp hc.symm) hm).2

theorem scalarPhase_mem_affine (a : G) (c : Circle) : scalarPhaseHom G c ∈ rotationAffinePhases a := by
  refine ⟨1,?_⟩
  change 1 = haarPhaseAction G Circle a (AEEqFun.const G c) / AEEqFun.const G c
  rw [haarPhaseAction_const,div_self']

theorem affine_phase_const_of_near_scalar (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {b : HaarPhase G Circle} (hb : b ∈ rotationAffinePhases a) (c : Circle) (hd : dist b (scalarPhaseHom G c) < 1) :
    ∃ t : Circle, b = scalarPhaseHom G t := by
  let v := scalarPhaseHom G c
  have hdist : dist 1 (b/v) < 1 := by
    calc
      dist 1 (b/v) = dist v b := by simpa only [div_self'] using dist_div_right v b v
      _ = dist b v := dist_comm _ _
      _ < 1 := hd
  obtain ⟨s,hs⟩ := affine_phase_const_of_near_one a hE ((rotationAffinePhases a).div_mem hb (scalarPhase_mem_affine a c)) hdist
  exact ⟨s*c,(div_eq_iff_eq_mul.mp hs).trans (map_mul _ _ _).symm⟩

/-- A uniformly small circle-valued time cocycle is a genuine circle
coboundary. Apply the mean ergodic theorem to the inverse twist. -/
theorem rotation_phase_of_small_iterates (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (b : HaarPhase G Circle) (h : ∀ n, dist (rotationTimePhase a n b) 1 ≤ 1/4) :
    HasInvariantPhase (fun x => a*x) b (compactHaarProbability G) := by
  let μ := compactHaarProbability G
  let T := haarRotation a
  let p : HaarPhaseMotion G Circle := ⟨b⁻¹,a⟩
  let v := circlePhaseVector μ 1
  obtain ⟨U,hU⟩ := exists_twisted_unitary T (fun x => (b x)⁻¹) b.measurable.inv
  have hU' (w : Lp ℂ 2 μ) : U w = circleMotionOperator p w := by
    apply Lp.ext
    filter_upwards [hU w,circleMotionOperator_apply p w,AEEqFun.coeFn_inv b] with x hx hy h'i
    simpa only [T,haarRotation,zpow_one,p,h'i,Pi.inv_apply] using hx.trans (by simpa only [T,haarRotation,zpow_one,p,h'i,Pi.inv_apply] using hy.symm)
  have hit (n : ℕ) : U^[n] v = circlePhaseVector μ (rotationTimePhase a n b⁻¹) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,hU',circleMotionOperator_vector]
      rfl
  have hnear (n : ℕ) : dist (U^[n] v) v ≤ 1/4 := by
    rw [hit]
    change dist (rotationTimePhase a n b⁻¹) 1 ≤ 1/4
    rw [map_inv]
    have hh := dist_inv_inv (rotationTimePhase a n b) (1 : HaarPhase G Circle)
    rw [inv_one] at hh
    exact hh.le.trans (h n)
  have hn : (1/4 : ℝ) < ‖v‖ := by change _ < ‖circlePhaseVector μ 1‖; rw [circlePhaseVector_one_norm]; norm_num
  apply (invariantPhase_iff_fixed hE b U (fun w => by simpa only [T,haarRotation,zpow_one] using hU w)).mpr
  exact unitary_fixed_of_near_iterates U v hn hnear

/-- Near-constancy of every time product makes every translation
difference a coboundary, hence the generator a quasi-coboundary. -/
theorem quasi_of_time_phases_near_constants (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (b : HaarPhase G Circle) (h : ∀ n, ∃ c : Circle, dist (rotationTimePhase a n b) (scalarPhaseHom G c) < 1/20) :
    rotationQuasiCoboundary a b := by
  apply quasi_of_pure_rotation_differences a hE b.measurable
  intro s
  have hsmall (n : ℕ) : dist (rotationTimePhase a n (rotationPhaseDerivative s b)) 1 ≤ 1/4 := by
    rw [rotationTimePhase_derivative]
    let w := rotationTimePhase a n b
    obtain ⟨c,hc⟩ := h n
    let C := scalarPhaseHom G c
    have hi : dist (haarPhaseAction G Circle s w) C = dist w C := by
      have hC : haarPhaseAction G Circle s C = C := haarPhaseAction_const G Circle s c
      simpa only [hC] using (isometry_haarPhaseAction s).dist_eq w C
    change dist (haarPhaseAction G Circle s w / w) 1 ≤ 1/4
    have hd := dist_div_right (haarPhaseAction G Circle s w) w w
    rw [div_self'] at hd
    rw [hd]
    have ht := dist_triangle (haarPhaseAction G Circle s w) C w
    rw [hi,dist_comm C w] at ht
    change dist w C < 1/20 at hc
    linarith
  obtain ⟨g,hg,hgt⟩ := rotation_phase_of_small_iterates a hE _ hsmall
  refine ⟨g,hg,?_⟩
  filter_upwards [hgt,AEEqFun.coeFn_div (haarPhaseAction G Circle s b) b,haarPhaseAction_ae G Circle s b] with x hx hdiv hs
  change g (a*x) = (haarPhaseAction G Circle s b / b) x * g x at hx
  simpa only [hdiv,Pi.div_apply,hs,rotationDifference] using hx

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function Set

noncomputable section

private theorem fixed_of_nearby_fixed_in_extension {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F)
    (L : E →ₗᵢ[ℂ] F) (hL : ∀ x, L (U x) = V (L x)) (x : E) (w : F)
    (hw : V w = w) (hnear : 2*dist (L x) w < ‖x‖) : ∃ v, v ≠ 0 ∧ U v = v := by
  apply unitary_fixed_of_near_iterates U x hnear
  intro n
  have hcomm : Semiconj L U V := hL
  have hd (j : ℕ) : dist (V^[j] (L x)) w = dist (L x) w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      calc
        _ = dist (V (V^[j] (L x))) (V w) := by rw [hw,Function.iterate_succ_apply']
        _ = _ := (V.dist_map _ _).trans ih
  calc
    dist (U^[n] x) x = dist (V^[n] (L x)) (L x) := by rw [←L.dist_map, hcomm.iterate_right n x]
    _ ≤ dist (V^[n] (L x)) w + dist w (L x) := dist_triangle _ _ _
    _ = 2*dist (L x) w := by
      rw [hd n,dist_comm w,two_mul]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

/-- A coboundary whose transfer is L²-close to one upstairs descends to
a genuine coboundary downstairs. The proof embeds the twisted Koopman
operator into the upstairs operator through the measured factor map. -/
theorem invariantPhase_of_near_factor_transfer (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    {p : X → Y} (hp : MeasurePreserving p μ η) (ht : p ∘ T.shift 1 =ᵐ[μ] S.shift 1 ∘ p)
    (hS : Ergodic (S.shift 1) η) (q : Y → Circle) (hq : Measurable q)
    (b : X →ₘ[μ] Circle) (hnear : dist b 1 < 1/2)
    (he : ∀ᵐ x ∂μ, b (T.shift 1 x) = q (p x)*b x) : HasInvariantPhase (S.shift 1) q η := by
  let L := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) p hp
  obtain ⟨U,hU⟩ := exists_twisted_unitary S (fun x => (q x)⁻¹) hq.inv
  obtain ⟨V,hV⟩ := exists_twisted_unitary T (fun x => (q (p x))⁻¹) (hq.comp hp.measurable).inv
  let w := circlePhaseVector μ b
  let x := circlePhaseVector η 1
  have hL (g : Lp ℂ 2 η) : L (U g) = V (L g) := by
    apply Lp.ext
    filter_upwards [pullComplex_apply hp (U g),hp.quasiMeasurePreserving.ae (hU g),
      hV (L g),(T.preserves 1).quasiMeasurePreserving.ae (pullComplex_apply hp g),ht] with z h₁ h₂ h₃ h₄ h₅
    change L (U g) z = U g (p z) at h₁
    change L g (T.shift 1 z) = g (p (T.shift 1 z)) at h₄
    change p (T.shift 1 z) = S.shift 1 (p z) at h₅
    rw [h₁,h₂,h₃,h₄,h₅]
  have hw : V w = w := by
    apply Lp.ext
    filter_upwards [hV w,circlePhaseVector_apply μ b,
      (T.preserves 1).quasiMeasurePreserving.ae (circlePhaseVector_apply μ b),he] with z h₁ h₂ h₃ h₄
    change w z = (b z:ℂ) at h₂
    change w (T.shift 1 z) = (b (T.shift 1 z):ℂ) at h₃
    simp only [h₁,h₂,h₃,h₄,Circle.coe_inv,Circle.coe_mul,inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  have h1 : L x = circlePhaseVector μ 1 := by
    apply Lp.ext
    filter_upwards [pullComplex_apply hp x,hp.quasiMeasurePreserving.ae (circlePhaseVector_apply η 1),
      circlePhaseVector_apply μ 1] with z h₁ h₂ h₃
    change L x z = x (p z) at h₁
    simp only [AEEqFun.coeFn_one_eq,Circle.coe_one] at h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  apply (invariantPhase_iff_fixed hS q U hU).mpr
  apply fixed_of_nearby_fixed_in_extension U V L hL x w hw
  rw [h1,show ‖x‖ = 1 from circlePhaseVector_one_norm η, (circlePhaseVector_isometry μ).dist_eq,dist_comm]
  linarith

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter TopologicalSpace

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

def HasCountableTypeTwoClasses (T : StationaryIntAction X μ) : Prop :=
  ∃ D : Set (X → Circle), D.Countable ∧ (∀ r ∈ D, Measurable r) ∧
    ∀ q : X → Circle, Measurable q → HasCubePhase T 2 q →
      ∃ r ∈ D, HasCubePhase T 1 (fun x => q x/r x)

omit [StandardBorelSpace X] in
private theorem type_one_of_close_factor_transfers (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    {p : X → Y} (hp : MeasurePreserving p μ η) (ht : p ∘ T.shift 1 =ᵐ[μ] S.shift 1 ∘ p)
    (hS : Ergodic (S.shift 1) η) (q r : Y → Circle) (hq : Measurable q) (hr : Measurable r)
    (f : X → Circle) (c d : Circle) (b g : X →ₘ[μ] Circle) (hnear : dist b g < 1/2)
    (hb : ∀ᵐ x ∂μ, q (p x)/f x = c*(b (T.shift 1 x)/b x))
    (hg : ∀ᵐ x ∂μ, r (p x)/f x = d*(g (T.shift 1 x)/g x)) :
    HasCubePhase S 1 (fun y => q y/r y) := by
  let Q (y : Y) := (q y/r y)/(c/d)
  have hd : dist (b/g) 1 = dist b g := by
    rw [←circlePhase_dist_mul_left μ g (b/g) 1,mul_comm g (b/g),div_mul_cancel,mul_one]
  have he : ∀ᵐ x ∂μ, (b/g) (T.shift 1 x) = Q (p x)*(b/g) x := by
    filter_upwards [hb,hg,AEEqFun.coeFn_div b g,(T.preserves 1).quasiMeasurePreserving.ae (AEEqFun.coeFn_div b g)]
      with x hq' hr' h₀ h₁
    have h := congrArg₂ (· / ·) hq' hr'
    rw [div_div_div_cancel_right,mul_div_mul_comm,div_div_div_comm (b (T.shift 1 x))] at h
    change (b/g) (T.shift 1 x) = b (T.shift 1 x)/g (T.shift 1 x) at h₁
    change (b/g) x = b x/g x at h₀
    rw [h₀,h₁]
    apply (div_eq_iff_eq_mul).mp
    change _ = (q (p x)/r (p x))/(c/d)
    rw [h,mul_div_cancel_left]
  obtain ⟨a,ha,hA⟩ := invariantPhase_of_near_factor_transfer T S hp ht hS Q
    ((hq.div hr).div measurable_const) (b/g) (by rwa [hd]) he
  apply (hasCubePhase_one_iff_quasi S hS _ (hq.div hr)).mpr
  refine ⟨c/d,a,ha,hA.mono fun y hy => ?_⟩
  rw [div_eq_iff_eq_mul.mpr hy]
  change q y/r y = (c/d)*((q y/r y)/(c/d))
  rw [mul_comm,div_mul_cancel]

/-- Countability modulo quasi-coboundaries descends through an ergodic
factor. For each upstairs class, nearby transfer functions already give
the same downstairs class, and their L² metric is separable. -/
theorem countable_type_two_classes_of_factor (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    {p : X → Y} (hp : MeasurePreserving p μ η) (ht : ∀ n, p ∘ T.shift n =ᵐ[μ] S.shift n ∘ p)
    (hT : Ergodic (T.shift 1) μ) (hS : Ergodic (S.shift 1) η)
    (hcount : HasCountableTypeTwoClasses T) : HasCountableTypeTwoClasses S := by
  classical
  obtain ⟨D,hD,hDm,hDr⟩ := hcount
  have : Countable D := hD.to_subtype
  let I := {q : Y → Circle // Measurable q ∧ HasCubePhase S 2 q}
  have hex (i : I) : ∃ (r : D) (c : Circle) (b : X →ₘ[μ] Circle),
      ∀ᵐ x ∂μ, i.val (p x)/r.val x = c*(b (T.shift 1 x)/b x) := by
    obtain ⟨r,hr,hR⟩ := hDr (i.val ∘ p) (i.property.1.comp hp.measurable)
      (hasCubePhase_pullback_ae T S 2 p hp ht _ i.property.2)
    obtain ⟨c,b,hb,he⟩ := (hasCubePhase_one_iff_quasi T hT _ ((i.property.1.comp hp.measurable).div (hDm r hr))).mp hR
    let B : X →ₘ[μ] Circle := AEEqFun.mk b hb.aestronglyMeasurable
    have hB : (B : X → Circle) =ᵐ[μ] b := AEEqFun.coeFn_mk _ _
    refine ⟨⟨r,hr⟩,c,B,?_⟩
    filter_upwards [he,hB,(T.preserves 1).quasiMeasurePreserving.ae hB] with x hx hx₀ hx₁
    rw [hx₀,hx₁]
    exact hx
  choose r c b hb using hex
  let v := denseSeq (X →ₘ[μ] Circle)
  have hidx (i : I) : ∃ n, dist (b i) (v n) < 1/4 := by
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq (X →ₘ[μ] Circle) (b i)) _ (by norm_num : (0:ℝ)<1/4)
    exact ⟨n,hn⟩
  choose n hn using hidx
  let tag (i : I) := (r i,n i)
  let J := range tag
  choose repr hrepr using fun j : J => j.property
  let F (j : J) := (repr j).val
  refine ⟨range F,countable_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (repr j).property.1
  · intro q hq hqt
    let i : I := ⟨q,hq,hqt⟩
    let j : J := ⟨tag i,mem_range_self _⟩
    have hc : tag (repr j) = tag i := hrepr j
    have hr : r (repr j) = r i := congrArg Prod.fst hc
    have hi : n (repr j) = n i := congrArg Prod.snd hc
    have hd : dist (b i) (b (repr j)) < 1/2 := by
      have h₁ := hn i
      have h₂ := hn (repr j)
      rw [hi,dist_comm] at h₂
      linarith [dist_triangle (b i) (v (n i)) (b (repr j))]
    have h' := hb (repr j)
    rw [hr] at h'
    exact ⟨F j,mem_range_self _,type_one_of_close_factor_transfers T S hp (ht 1) hS q (F j)
      hq (repr j).property.1 (r i).val (c i) (c (repr j)) (b i) (b (repr j)) hd (hb i) h'⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

theorem cube_root_puncture_multiplier (T : StationaryIntAction X μ) (f : X → Circle) (hf : Measurable f)
    (d : ℕ) : ∃ b : (fullCubeCoordinates d T).Other → Circle, Measurable b ∧
      ∀ z, f ((fullCubeCoordinates d T).cube.origin z) =
        circleCubeMode T d f z * b ((fullCubeCoordinates d T).puncture z) := by
  induction d with
  | zero => exact ⟨fun _ => 1,measurable_const,fun x => (mul_one (f x)).symm⟩
  | succ d ih =>
    obtain ⟨b,hb,he⟩ := ih
    let P := fullCubeCoordinates d T
    refine ⟨fun z => circleCubeMode T d f z.2 * b z.1,
      ((circleCubeMode_measurable T d hf).comp measurable_snd).mul (hb.comp measurable_fst),?_⟩
    intro z
    change f (P.cube.origin z.1) = (circleCubeMode T d f z.1/circleCubeMode T d f z.2) *
      (circleCubeMode T d f z.2*b (P.puncture z.1))
    rw [←mul_assoc,div_mul_cancel]
    exact he z.1

/-- The base at the root and the puncture jointly recover the vertical
phase whenever its multiplier has type k. The base can have any order. -/
theorem circle_root_readout_over_base (E : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (k : ℕ) (p : X → Y) (hp : MeasurePreserving p μ η) (ht : ∀ n x, p (E.shift n x) = S.shift n (p x))
    (f : X → Circle) (hf : Measurable f) (q : Y → Circle) (hc : ∀ x, f (E.shift 1 x) = q (p x)*f x)
    (htype : HasCubePhase S k q) :
    let V := fullCubeCoordinates (k+1) E
    ∃ b : Y × V.Other → Circle, Measurable b ∧
      ∀ᵐ z ∂V.cube.measure, f (V.cube.origin z) = b (p (V.cube.origin z),V.puncture z) := by
  let V := fullCubeCoordinates (k+1) E
  let j (z : V.cube.Space) := (p (V.cube.origin z),V.puncture z)
  let m := (inferInstance : MeasurableSpace (Y × V.Other)).comap j
  let : MeasurableSpace V.cube.Space := V.cube.spaceMeasurable
  have hj : Measurable[m] j := Measurable.of_comap_le le_rfl
  have hpu : Measurable[m] V.puncture := measurable_snd.comp hj
  have hfull : Measurable[m] (fullCubeFactorMap E S p (k+1)) :=
    @measurable_projected_cube_of_root _ _ _ _ _ _ _ _ _ _ E S p hp.measurable _ m (k+1) id (measurable_fst.comp hj) hpu
  obtain ⟨F,hF,hmode⟩ := cube_mode_from_base_type E k p hp ht f hf q hc htype
  obtain ⟨b,hb,hroot⟩ := cube_root_puncture_multiplier E f hf (k+1)
  let π := fullCubeFactorMap E S p k
  have hm : Measurable[m] (fun z : V.cube.Space => (F (π z.1)/F (π z.2))*b (V.puncture z)) :=
    ((hF.comp (measurable_fst.comp hfull)).div (hF.comp (measurable_snd.comp hfull))).mul (hb.comp hpu)
  obtain ⟨r,hr,he⟩ := hm.exists_eq_measurable_comp
  refine ⟨r,hr,?_⟩
  filter_upwards [hmode] with z hz
  rw [hroot,hz]
  exact congrFun he z

/-- Given a readout of a nonzero real root from its base point and the
puncture, some bounded base weight has nonzero corner projection. -/
theorem exists_base_weight_corner_projection (E : StationaryIntAction X μ) (k : ℕ)
    (p : X → Y) (hp : Measurable p) (f : UnitObservation X) (hn : ¬ f.val =ᵐ[μ] 0)
    (r : UnitObservation (Y × (fullCubeCoordinates (k+1) E).Other))
    (hr : let V := fullCubeCoordinates (k+1) E
      ∀ᵐ z ∂V.cube.measure, f (V.cube.origin z) = r (p (V.cube.origin z),V.puncture z)) :
    ∃ a : UnitObservation Y, ¬ (cornerProjection (k+1) E (f.mul (a.pullback p hp))).val =ᵐ[μ] 0 := by
  let V := fullCubeCoordinates (k+1) E
  let j (z : V.cube.Space) := (p (V.cube.origin z),V.puncture z)
  have hj : Measurable j := (hp.comp V.cube.preserves.measurable).prodMk V.measurable
  have hmp : MeasurePreserving j V.cube.measure (V.cube.measure.map j) := ⟨hj,rfl⟩
  let : IsProbabilityMeasure (V.cube.measure.map j) := (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr inferInstance
  by_contra! h
  have ht := (determinesTests_all (X := Y)).tensor (determinesTests_all (X := V.Other))
  have h0 : r.val =ᵐ[V.cube.measure.map j] 0 := by
    apply ht
    intro ab
    let a := ab.1
    let b := ab.2
    have hh := cubeMoment_zero_puncture_pairings E k (f.mul (a.pullback p hp))
      ((cubeMoment_zero_iff_cornerProjection k E _).mpr (h a)) b
    calc
      _ = observationPairing V.cube.measure (r.pullback j hj) ((a.tensor b).pullback j hj) :=
        (observationPairing_pullback hmp r (a.tensor b)).symm
      _ = observationPairing V.cube.measure ((f.mul (a.pullback p hp)).pullback V.cube.origin V.cube.preserves.measurable)
        (b.pullback V.puncture V.measurable) := by
          apply integral_congr_ae
          filter_upwards [hr] with z hz
          change r (j z)*(a (p (V.cube.origin z))*b (V.puncture z)) =
            (f (V.cube.origin z)*a (p (V.cube.origin z)))*b (V.puncture z)
          rw [hz,mul_assoc]
      _ = 0 := hh
  apply hn
  apply ae_eq_of_comp_cover V.cube.preserves f.measurable measurable_const
  filter_upwards [hr,hmp.quasiMeasurePreserving.ae h0] with z hz hz0
  exact hz.trans hz0

theorem exists_weighted_vertical_projection (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY Circle)
    (k : ℕ) (ht : HasCubePhase S k (D.val 1)) :
    let E := D.groupLift (compactHaarProbability Circle)
    let f := realFiberCharacter (Y := Y) (MonoidHom.id Circle) continuous_id
    ∃ a : UnitObservation Y, ¬ (cornerProjection (k+1) E (f.mul (a.pullback Prod.fst measurable_fst))).val
      =ᵐ[η.prod (compactHaarProbability Circle)] 0 := by
  let E := D.groupLift (compactHaarProbability Circle)
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability Circle)) η := measurePreserving_fst
  obtain ⟨r,hr,he⟩ := circle_root_readout_over_base E S k Prod.fst hp (fun _ _ => rfl) Prod.snd measurable_snd
    (D.val 1) (fun _ => rfl) ht
  exact exists_base_weight_corner_projection E k Prod.fst measurable_fst _
    (realFiberCharacter_nonzero (MonoidHom.id Circle) continuous_id)
    (realPartObservation (circleObservation r hr)) (he.mono fun _ hx => congrArg (fun v : Circle => (v : ℂ).re) hx)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Set Filter

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν) (d : ℕ)
  {p : X → Y} (hp : MeasurePreserving p μ ν) (ht : ∀ k, p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p)

include hp ht

/-- The conditional expectation onto a positive corner factor commutes with
pullback under an arbitrary almost-everywhere factor map. -/
theorem cornerProjection_pullback (f : UnitObservation Y) :
    (cornerProjection (d+1) T (f.pullback p hp.measurable)).val =ᵐ[μ]
      (cornerProjection (d+1) S f).val ∘ p := by
  let g := cornerProjection (d+1) S f
  let u := f.pullback p hp.measurable
  let v := g.pullback p hp.measurable
  have hg : Measurable[cornerFactor (d+1) S] g.val := f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hv : Measurable[cornerFactor (d+1) T] v.val := hg.comp (measurable_cornerFactor_map_ae (T := T) (S := S) hp ht (d+1))
  have hfix := condExp_ae_eq_integral_condExpKernel (μ := μ) (cornerFactor_le (d+1) T) v.integrable
  rw [condExp_of_stronglyMeasurable (cornerFactor_le _ T) hv.stronglyMeasurable v.integrable] at hfix
  have hz := (cubeMoment_zero_iff_cornerProjection d T ((f.halfDiff g).pullback p hp.measurable)).mp
    ((cubeMoment_pullback_ae_factor (hp := hp) ht (d+1) (f.halfDiff g)).trans
      ((realHostKraPower_eq_cubeMoment d S (f.halfDiff g)).symm.trans (cornerProjection_residual d S f)))
  filter_upwards [hz,hfix] with x hx hy
  let κ := condExpKernel μ (cornerFactor (d+1) T) x
  change (∫ y, (u y-v y)/2 ∂κ) = 0 at hx
  change v x = ∫ y, v y ∂κ at hy
  change (∫ y, u y ∂κ) = v x
  rw [integral_div,integral_sub u.integrable v.integrable,←hy] at hx
  linarith

/-- An ambient event downstairs belongs to its corner factor if its
preimage does. This identifies the intersection with the base field. -/
theorem measurableSet_cornerFactor_of_preimage (s : Set Y) (hs : MeasurableSet s)
    (ha : MeasurableSet[cornerFactor (d+1) T] (p ⁻¹' s)) :
    MeasurableSet[cornerFactor (d+1) S] s := by
  let f := UnitObservation.indicatorOne s hs
  let u := f.pullback p hp.measurable
  let g := cornerProjection (d+1) S f
  have hu : Measurable[cornerFactor (d+1) T] u.val := by
    have hi : u.val = (p ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases h : p x ∈ s <;> simp [u,f,UnitObservation.pullback,UnitObservation.indicatorOne,h]
    rw [hi]
    exact measurable_const.indicator ha
  have hfix := condExp_ae_eq_integral_condExpKernel (μ := μ) (cornerFactor_le (d+1) T) u.integrable
  rw [condExp_of_stronglyMeasurable (cornerFactor_le _ T) hu.stronglyMeasurable u.integrable] at hfix
  have he : f.val =ᵐ[ν] g.val := ae_eq_of_comp_cover hp f.measurable g.measurable
    (hfix.trans (cornerProjection_pullback T S d hp ht f))
  have hg : Measurable[cornerFactor (d+1) S] g.val := f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  apply measurableSet_cornerFactor_of_ae S (d+1) hs (hg (measurableSet_singleton (1:ℝ)))
  filter_upwards [he] with y hy
  change y ∈ s ↔ g y = 1
  rw [←hy]
  by_cases h : y ∈ s <;> simp [f,UnitObservation.indicatorOne,h]

theorem measurable_cornerFactor_of_comp {V : Type*} [MeasurableSpace V] {f : Y → V} (hf : Measurable f)
    (h : Measurable[cornerFactor (d+1) T] (f ∘ p)) : Measurable[cornerFactor (d+1) S] f :=
  fun _ htm => measurableSet_cornerFactor_of_preimage T S d hp ht _ (hf htm) (h htm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set ProbabilityTheory

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

private def imagPartObservation (f : ComplexUnitObservation X) : UnitObservation X where
  val x := (f x).im
  measurable := Complex.continuous_im.measurable.comp f.measurable
  unit x := (Complex.abs_im_le_norm _).trans (f.bound x)

theorem complex_corner_projection_pullback (T : StationaryIntAction X μ) (S : StationaryIntAction Y η) (k : ℕ)
    {p : X → Y} (hp : MeasurePreserving p μ η) (ht : ∀ n, p ∘ T.shift n =ᵐ[μ] S.shift n ∘ p)
    (f : ComplexUnitObservation Y) :
    let u : ComplexUnitObservation X := ⟨f.val ∘ p,f.measurable.comp hp.measurable,fun x => f.bound (p x)⟩
    (u.conditioned μ (cornerFactor_le (k+1) T)).val =ᵐ[μ]
      (f.conditioned η (cornerFactor_le (k+1) S)).val ∘ p := by
  let u : ComplexUnitObservation X := ⟨f.val ∘ p,f.measurable.comp hp.measurable,fun x => f.bound (p x)⟩
  filter_upwards [cornerProjection_pullback T S k hp ht (realPartObservation f),
    cornerProjection_pullback T S k hp ht (imagPartObservation f)] with x hr hi
  let κ := condExpKernel μ (cornerFactor (k+1) T) x
  let ι := condExpKernel η (cornerFactor (k+1) S) (p x)
  change (∫ z, u z ∂κ) = ∫ z, f z ∂ι
  apply Complex.ext
  · exact (integral_re (u.integrable (μ := κ))).symm.trans (hr.trans (integral_re (f.integrable (μ := ι))))
  · exact (integral_im (u.integrable (μ := κ))).symm.trans (hi.trans (integral_im (f.integrable (μ := ι))))

/-- The type condition produces a nonzero weight in the first vertical
Fourier mode of the corner factor, even for nonergodic circle extensions. -/
theorem exists_vertical_corner_coefficient (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY Circle)
    (k : ℕ) (ht : HasCubePhase S k (D.val 1)) :
    let E := D.groupLift (compactHaarProbability Circle)
    ∃ b : Y → ℂ, Measurable b ∧ ¬ b =ᵐ[η] 0 ∧
      Measurable[cornerFactor (k+1) E] (fun z : Y × Circle => b z.1*(z.2:ℂ)) := by
  let H := compactHaarProbability Circle
  let γ := η.prod H
  let E := D.groupLift H
  obtain ⟨a,ha⟩ := exists_weighted_vertical_projection S D k ht
  let f := a.toComplex.tensor (circleObservation (id : Circle → Circle) measurable_id)
  let W := f.conditioned γ (cornerFactor_le (k+1) E)
  have hW : Measurable[cornerFactor (k+1) E] W.val := f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hcov (s : Circle) : ∀ᵐ z ∂γ, W (fiberRight s z) = W z*(s:ℂ) := by
    have hs := measurePreserving_fiberRight (η := η) s
    have hc (j : ℤ) : fiberRight s ∘ E.shift j =ᵐ[γ] E.shift j ∘ fiberRight s :=
      ae_of_all _ fun z => Prod.ext rfl (mul_assoc _ _ _)
    filter_upwards [complex_corner_projection_pullback E E k hs hc f] with z hz
    let κ := condExpKernel γ (cornerFactor (k+1) E) z
    have hv (y : Y × Circle) : f (fiberRight s y) = f y * (s:ℂ) := by
      change (a y.1:ℂ)*(↑(y.2*s):ℂ) = ((a y.1:ℂ)*(y.2:ℂ))*(s:ℂ)
      rw [Circle.coe_mul,mul_assoc]
    change (∫ y, f (fiberRight s y) ∂κ) = W (fiberRight s z) at hz
    rw [←hz]
    change (∫ y, f (fiberRight s y) ∂κ) = (∫ y, f y ∂κ)*(s:ℂ)
    simp_rw [hv]
    exact integral_mul_const _ _
  let R (z : Y × Circle) := W z/(z.2:ℂ)
  have hR : Measurable R := W.measurable.div (measurable_subtype_coe.comp measurable_snd)
  have hfix (s : Circle) : ∀ᵐ z ∂γ, R (fiberRight s z) = R z := by
    filter_upwards [hcov s] with z hz
    change W (fiberRight s z)/(↑(z.2*s):ℂ) = W z/(z.2:ℂ)
    rw [hz,Circle.coe_mul,mul_div_mul_right _ _ (Circle.coe_ne_zero s)]
  obtain ⟨b,hb,he⟩ := exists_base_of_right_invariant R hR hfix
  have hrep : W.val =ᵐ[γ] fun z => b z.1*(z.2:ℂ) :=
    he.mono fun z hz => (div_eq_iff (Circle.coe_ne_zero z.2)).mp hz
  refine ⟨b,hb,?_,measurable_cornerFactor_of_ae E (k+1)
    ((hb.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)) hW hrep.symm⟩
  intro hz
  have hπ : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  apply ha
  filter_upwards [hrep,hπ.quasiMeasurePreserving.ae hz] with z hzW hzb
  change b z.1 = 0 at hzb
  rw [hzb,zero_mul] at hzW
  let κ := condExpKernel γ (cornerFactor (k+1) E) z
  have hr := congrArg Complex.re hzW
  change (∫ y, f y ∂κ).re = (0:ℂ).re at hr
  have hr' := (integral_re (f.integrable (μ := κ))).trans hr
  change (∫ y : Y × Circle, (y.2:ℂ).re*a y.1 ∂κ) = 0
  change (∫ y : Y × Circle, ((a y.1:ℂ)*(y.2:ℂ)).re ∂κ) = 0 at hr'
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,mul_comm] using hr'

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  {η : Measure Y} [IsProbabilityMeasure η]

omit [StandardBorelSpace Y] in
private theorem ae_orbit_meets_support (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η)
    (b : Y → ℂ) (hb : Measurable b) (hn : ¬ b =ᵐ[η] 0) :
    ∀ᵐ y ∂η, ∃ n : ℕ, b (S.shift (n:ℤ) y) ≠ 0 := by
  let U := ⋃ n : ℕ, {y | b (S.shift (n:ℤ) y) ≠ 0}
  have hm : MeasurableSet U := MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (hb.comp (S.preserves (n:ℤ)).measurable) measurable_const).compl
  have hsub : S.shift 1 ⁻¹' U ≤ᵐ[η] U := by
    apply ae_of_all
    intro y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change b (S.shift ((n+1:ℕ):ℤ) y) ≠ 0
    change b (S.shift (n:ℤ) (S.shift 1 y)) ≠ 0 at hn
    simpa only [Nat.cast_add,Nat.cast_one,S.shift_add] using hn
  rcases hE.ae_empty_or_univ_of_preimage_ae_le hm.nullMeasurableSet hsub with h|h
  · exfalso
    apply hn
    filter_upwards [h] with y hy
    by_contra hn
    change b y ≠ 0 at hn
    have hyU : y ∈ U := mem_iUnion.mpr ⟨0,by change b (S.shift (0:ℤ) y) ≠ 0; rwa [S.shift_zero]⟩
    exact (hy.mp hyU : False).elim
  · exact h.mono fun y hy => mem_iUnion.mp (hy.mpr (mem_univ y))

/-- Choose the first nonzero time translate in the first Fourier mode.
Its polar part is a unit vertical coordinate measurable in the corner
factor, including when the original circle extension is nonergodic. -/
theorem exists_gauged_vertical_corner (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η)
    (D : StrictFactorCocycle S mY Circle) (k : ℕ) (ht : HasCubePhase S k (D.val 1)) :
    let E := D.groupLift (compactHaarProbability Circle)
    ∃ c : Y → Circle, Measurable c ∧
      Measurable[cornerFactor (k+1) E] (fun z : Y × Circle => c z.1*z.2) := by
  classical
  let E := D.groupLift (compactHaarProbability Circle)
  let γ := η.prod (compactHaarProbability Circle)
  obtain ⟨b,hb,hn,hB⟩ := exists_vertical_corner_coefficient S D k ht
  let u (n : ℕ) (y : Y) := b (S.shift n y)*(D.val n y:ℂ)
  have hu (n : ℕ) : Measurable (u n) := (hb.comp (S.preserves _).measurable).mul
    (measurable_subtype_coe.comp (D.measurable _))
  have hZ (n : ℕ) : Measurable[cornerFactor (k+1) E] (fun z : Y × Circle => u n z.1*(z.2:ℂ)) := by
    have h := hB.comp (cornerFactor_invariant (k+1) E (n:ℤ))
    change Measurable[cornerFactor (k+1) E] (fun z : Y × Circle => b (S.shift n z.1)*(↑(D.val n z.1*z.2):ℂ)) at h
    simpa only [u,Circle.coe_mul,mul_assoc] using h
  let V (n : ℕ) := {y : Y | u n y ≠ 0}
  let U := ⋃ n, V n
  let P (n : ℕ) (y : Y) := y ∈ V n ∨ y ∉ U
  have hV (n : ℕ) : MeasurableSet (V n) := (measurableSet_eq_fun (hu n) measurable_const).compl
  have hVZ (n : ℕ) : MeasurableSet[cornerFactor (k+1) E] (Prod.fst ⁻¹' V n : Set (Y × Circle)) := by
    have he : (Prod.fst ⁻¹' V n : Set (Y × Circle)) = {z | u n z.1*(z.2:ℂ) ≠ 0} := by
      ext z
      change u n z.1 ≠ 0 ↔ u n z.1*(z.2:ℂ) ≠ 0
      simp only [ne_eq,mul_eq_zero,Circle.coe_ne_zero,or_false]
    rw [he]
    exact (measurableSet_eq_fun (hZ n) measurable_const).compl
  have hUZ : MeasurableSet[cornerFactor (k+1) E] (Prod.fst ⁻¹' U : Set (Y × Circle)) := by
    change MeasurableSet[cornerFactor (k+1) E] (Prod.fst ⁻¹' ⋃ n, V n)
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion hVZ
  have total (y : Y) : ∃ n, P n y := by
    by_cases h : y ∈ U
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  let i (y : Y) := Nat.find (total y)
  let c (y : Y) := meanDirection (u (i y) y)
  have hdir : Measurable meanDirection := Circle.exp.continuous.measurable.comp Complex.measurable_arg
  have hc : Measurable c := hdir.comp (Measurable.find hu
    (fun n => (hV n).union (MeasurableSet.iUnion hV).compl) total)
  have hphase : Measurable[cornerFactor (k+1) E]
      (fun z : Y × Circle => meanDirection (u (i z.1) z.1*(z.2:ℂ))) := by
    apply hdir.comp
    exact Measurable.find (p := fun n (z : Y × Circle) => P n z.1) hZ
      (fun n => (hVZ n).union hUZ.compl) (fun z => total z.1)
  have hcover : ∀ᵐ y ∂η, y ∈ U := (ae_orbit_meets_support S hE b hb hn).mono fun y hy => by
    obtain ⟨n,hn⟩ := hy
    exact mem_iUnion.mpr ⟨n,mul_ne_zero hn (Circle.coe_ne_zero _)⟩
  have hπ : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  refine ⟨c,hc,measurable_cornerFactor_of_ae E (k+1) ((hc.comp measurable_fst).mul measurable_snd) hphase ?_⟩
  filter_upwards [hπ.quasiMeasurePreserving.ae hcover] with z hz
  have hne : u (i z.1) z.1 ≠ 0 := (Nat.find_spec (total z.1)).resolve_right (not_not.mpr hz)
  change meanDirection (u (i z.1) z.1)*z.2 = meanDirection (u (i z.1) z.1*(z.2:ℂ))
  rw [mul_comm (u _ _),meanDirection_circle_mul _ hne,mul_comm]

end

end OddLogChowla

end
