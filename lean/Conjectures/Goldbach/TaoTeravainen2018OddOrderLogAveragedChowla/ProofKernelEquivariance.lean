import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRecoverableFactor

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {X Y : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace Y]

def UnitObservation.tensor (u : UnitObservation X) (v : UnitObservation Y) : UnitObservation (X × Y) :=
  (u.pullback Prod.fst measurable_fst).mul (v.pullback Prod.snd measurable_snd)

theorem observationPairing_sq_le_self (μ : Measure X) [IsProbabilityMeasure μ] (u v : UnitObservation X) :
    |observationPairing μ u v|^2 ≤ observationPairing μ u u := by
  have hu := boundedReal_memLp_two (μ := μ) u.measurable.aestronglyMeasurable u.unit
  have hv := boundedReal_memLp_two (μ := μ) v.measurable.aestronglyMeasurable v.unit
  let U := hu.toLp u.val
  let V := hv.toLp v.val
  have hV : ‖V‖ ≤ 1 := boundedReal_toLp_norm_le_one hv v.unit
  have h : |inner ℝ U V| ≤ ‖U‖ := (abs_real_inner_le_norm U V).trans (mul_le_of_le_one_right (norm_nonneg _) hV)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [←real_inner_self_eq_norm_sq U,realInner_toLp hu hu,realInner_toLp hu hv] at hsq

/-- Schwarz on a relatively independent pair bounds the mixed integral by the
pure left-face energy. It holds for an arbitrary conditioning sigma-algebra. -/
theorem relativeSquare_schwarz [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ mX) (u v : UnitObservation X) :
    |∫ z, (u.tensor v) z ∂relativeSquare μ hm|^2 ≤ ∫ z, u.squareTensor z ∂relativeSquare μ hm := by
  have he (a b : UnitObservation X) : (∫ z, (a.tensor b) z ∂relativeSquare μ hm) =
      observationPairing μ (a.conditioned μ hm) (b.conditioned μ hm) := by
    rw [show (∫ z, (a.tensor b) z ∂relativeSquare μ hm) = _ from
      integral_relativeSquare_mul μ hm a.integrable b.integrable (a.tensor b).integrable]
    exact integral_congr_ae ((condExp_ae_eq_integral_condExpKernel hm a.integrable).mul
      (condExp_ae_eq_integral_condExpKernel hm b.integrable))
  change |∫ z, (u.tensor v) z ∂relativeSquare μ hm|^2 ≤ ∫ z, (u.tensor u) z ∂relativeSquare μ hm
  rw [he,he]
  exact observationPairing_sq_le_self μ _ _

/-- Jensen's inequality for the dyadic powers used in the cube induction. -/
theorem windowMean_abs_dyadic {N : ℕ} (hN : 0 < N) (d : ℕ) (f : ℕ → ℝ) :
    |windowMean N f|^(2^d) ≤ windowMean N (fun n => |f n|^(2^d)) := by
  induction d with
  | zero => simpa only [pow_zero,pow_one,Real.norm_eq_abs] using windowMean_norm_le N f
  | succ d ih =>
    let u (n : ℕ) := |f n|^(2^d)
    have hn : 0 ≤ windowMean N u := windowMean_nonneg _ fun _ => by dsimp [u]; positivity
    have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
    have hs := windowMean_norm_sq_le hN u
    simp only [Real.norm_eq_abs,abs_of_nonneg hn,abs_of_nonneg (hu _)] at hs
    simp only [pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans hs

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter
open scoped Topology

noncomputable section

universe u

/-- A separate bounded real observation at every vertex of a binary cube. -/
inductive CubeTest (X : Type u) [MeasurableSpace X] : ℕ → Type u where
  | leaf (f : UnitObservation X) : CubeTest X 0
  | fork {d : ℕ} (left right : CubeTest X d) : CubeTest X (d+1)

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {d : ℕ}

def CubeTest.first : {d : ℕ} → CubeTest X d → UnitObservation X
  | 0, .leaf f => f
  | _+1, .fork left _ => left.first

def CubeTest.lagged (T : StationaryIntAction X μ) (p : ℕ) : {d : ℕ} → CubeTest X d → CubeTest X d
  | 0, .leaf f => .leaf (f.lag T p)
  | _+1, .fork left right => .fork (left.lagged T p) (right.lagged T p)

theorem CubeTest.first_lagged (T : StationaryIntAction X μ) (p : ℕ) (F : CubeTest X d) :
    (F.lagged T p).first = F.first.lag T p := by
  induction F with
  | leaf => rfl
  | fork _ _ ih _ => exact ih

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

def CubeTest.read (T : StationaryIntAction X μ) : {d : ℕ} → CubeTest X d → UnitObservation (fullCubeCoordinates d T).cube.Space
  | 0, .leaf f => f
  | _+1, .fork left right => (left.read T).tensor (right.read T)

theorem CubeTest.read_lagged (T : StationaryIntAction X μ) (p : ℕ) (F : CubeTest X d)
    (z : (fullCubeCoordinates d T).cube.Space) :
    (F.lagged T p).read T z = F.read T z * F.read T ((fullCubeCoordinates d T).cube.diagonal.shift p z) := by
  induction F with
  | leaf => rfl
  | @fork d left right ihl ihr =>
    let S := (fullCubeCoordinates d T).cube.diagonal
    change (left.lagged T p).read T z.1 * (right.lagged T p).read T z.2 =
      (left.read T z.1 * right.read T z.2) * (left.read T (S.shift p z.1) * right.read T (S.shift p z.2))
    rw [ihl,ihr]
    ring

/-- Weak Gowers–Cauchy–Schwarz. A mixed integral of a unit tensor is controlled
by the cube power of its distinguished vertex, even without ergodicity. -/
theorem mixedCube_dyadic (d : ℕ) (T : StationaryIntAction X μ) (F : CubeTest X (d+1)) :
    |∫ z, F.read T z ∂(fullCubeCoordinates (d+1) T).cube.measure|^(2^(d+1)) ≤ cubeMoment (d+1) T F.first := by
  induction d with
  | zero =>
    cases F with
    | fork left right =>
      cases left with | leaf f =>
        cases right with | leaf g =>
          exact relativeSquare_schwarz μ (MeasurableSpace.invariants_le (T.shift 1)) f g
  | succ d ih =>
    cases F with
    | fork left right =>
      let P := fullCubeCoordinates (d+1) T
      let l := left.read T
      let r := right.read T
      let ρ := P.step.cube.measure
      let e := ∫ z, l.squareTensor z ∂ρ
      let a (p : ℕ) := ∫ z, l z*l (P.cube.diagonal.shift p z) ∂P.cube.measure
      have hsq : |∫ z, (l.tensor r) z ∂ρ|^2 ≤ e := relativeSquare_schwarz P.cube.measure _ l r
      have he : 0 ≤ e := (sq_nonneg _).trans hsq
      have ha : Tendsto (fun K => windowMean K a) atTop (𝓝 e) := tendsto_relativeSquare_product P.cube.diagonal l l
      have hp (p : ℕ) : |a p|^(2^(d+1)) ≤ cubeMoment (d+1) T (left.first.lag T p) := by
        have hi := ih (left.lagged T p)
        rw [CubeTest.first_lagged] at hi
        simpa only [CubeTest.read_lagged] using hi
      have hav : ∀ᶠ K : ℕ in atTop, |windowMean K a|^(2^(d+1)) ≤
          windowMean K (fun p => cubeMoment (d+1) T (left.first.lag T p)) := by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
        exact (windowMean_abs_dyadic hK (d+1) a).trans (windowMean_mono K fun p _ => hp p)
      have hlim := le_of_tendsto_of_tendsto ((ha.abs).pow (2^(d+1)))
        (tendsto_cubeMoment_derivative (d+1) T left.first) hav
      rw [abs_of_nonneg he] at hlim
      change |∫ z, (l.tensor r) z ∂ρ|^(2^(d+1+1)) ≤ _
      rw [pow_succ' 2 (d+1),pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) hsq _).trans hlim

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

def UnitObservation.zero : UnitObservation X := ⟨fun _ => 0,measurable_const,by simp⟩

def UnitObservation.one : UnitObservation X := ⟨fun _ => 1,measurable_const,by simp⟩

theorem observationPairing_zero_left {ρ : Measure X} {H : UnitObservation X} (h : H.val =ᵐ[ρ] 0)
    (a : UnitObservation X) : observationPairing ρ H a = 0 := by
  calc
    _ = observationPairing ρ .zero a := observationPairing_congr h EventuallyEq.rfl
    _ = 0 := by simp [observationPairing,UnitObservation.zero]

theorem ae_zero_of_self_pairing (ρ : Measure X) [IsProbabilityMeasure ρ] {H : UnitObservation X}
    (h : observationPairing ρ H H = 0) : H.val =ᵐ[ρ] 0 := by
  apply observations_ae_eq_of_pairings ρ H UnitObservation.zero
  · simpa [observationPairing,UnitObservation.zero] using h
  · simp [observationPairing,UnitObservation.zero]

/-- A family detects every bounded density for every probability law on its space. -/
def DeterminesTests {ι : Type*} (A : ι → UnitObservation X) : Prop :=
  ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] (H : UnitObservation X),
    (∀ i, observationPairing ρ H (A i) = 0) → H.val =ᵐ[ρ] 0

theorem determinesTests_all : DeterminesTests (id : UnitObservation X → UnitObservation X) :=
  fun ρ _ H h => ae_zero_of_self_pairing ρ (h H)

/-- A determining family can test against a density on any extension, through a
measurable projection. Disintegration handles measures singular across the coordinates. -/
theorem DeterminesTests.extend_pullback {ι : Type*} {A : ι → UnitObservation X} (hA : DeterminesTests A)
    [StandardBorelSpace Ω] [Nonempty Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (p : Ω → X) (hp : Measurable p) (H : UnitObservation Ω)
    (h : ∀ i, observationPairing ρ H ((A i).pullback p hp) = 0) (a : UnitObservation X) :
    observationPairing ρ H (a.pullback p hp) = 0 := by
  have hpres : MeasurePreserving p ρ (ρ.map p) := ⟨hp,rfl⟩
  rw [observationPairing_conditional hpres]
  apply observationPairing_zero_left
  apply hA
  intro i
  exact (observationPairing_conditional hpres H (A i)).symm.trans (h i)

/-- Tensor products of determining families detect all bounded densities, without
any independence assumption on the two coordinates. -/
theorem DeterminesTests.tensor {ι κ : Type*} {A : ι → UnitObservation X} {B : κ → UnitObservation Y}
    [StandardBorelSpace X] [StandardBorelSpace Y] (hA : DeterminesTests A) (hB : DeterminesTests B) :
    DeterminesTests (fun ij : ι × κ => (A ij.1).tensor (B ij.2)) := by
  intro ρ _ H h
  let : Nonempty (X × Y) := nonempty_of_isProbabilityMeasure ρ
  let L (a : UnitObservation X) := a.pullback Prod.fst (measurable_fst (β := Y))
  let R (b : UnitObservation Y) := b.pullback Prod.snd (measurable_snd (α := X))
  have hL (a : UnitObservation X) (b : UnitObservation Y) :
      observationPairing ρ (H.mul (L a)) (R b) = observationPairing ρ H (a.tensor b) := by
    exact integral_congr_ae (ae_of_all _ fun z => mul_assoc (H z) (a z.1) (b z.2))
  have hR (a : UnitObservation X) (b : UnitObservation Y) :
      observationPairing ρ (H.mul (R b)) (L a) = observationPairing ρ H (a.tensor b) := by
    exact integral_congr_ae (ae_of_all _ fun z => by change (H z*b z.2)*a z.1 = H z*(a z.1*b z.2); ring)
  have h1 (i : ι) (b : UnitObservation Y) : observationPairing ρ (H.mul (L (A i))) (R b) = 0 :=
    hB.extend_pullback ρ Prod.snd measurable_snd _ (fun j => (hL (A i) (B j)).trans (h (i,j))) b
  have h2 (a : UnitObservation X) (b : UnitObservation Y) : observationPairing ρ (H.mul (R b)) (L a) = 0 :=
    hA.extend_pullback ρ Prod.fst measurable_fst _ (fun i => ((hR (A i) b).trans (hL (A i) b).symm).trans (h1 i b)) a
  apply ae_zero_of_rectangle_tests ρ H
  intro a b
  exact ((hL a b).trans (hR a b).symm).trans (h2 a b)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

universe u

/-- Separate tests on all cube vertices except the origin. -/
inductive PunctureTest (X : Type u) [MeasurableSpace X] : ℕ → Type u where
  | empty : PunctureTest X 0
  | extend {d : ℕ} (left : PunctureTest X d) (right : CubeTest X d) : PunctureTest X (d+1)

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {d : ℕ}

def PunctureTest.fill (f : UnitObservation X) : {d : ℕ} → PunctureTest X d → CubeTest X d
  | 0, .empty => .leaf f
  | _+1, .extend left right => .fork (left.fill f) right

theorem PunctureTest.first_fill (f : UnitObservation X) (F : PunctureTest X d) : (F.fill f).first = f := by
  induction F with
  | empty => rfl
  | extend _ _ ih => exact ih

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

def PunctureTest.read (T : StationaryIntAction X μ) : {d : ℕ} → PunctureTest X d → UnitObservation (fullCubeCoordinates d T).Other
  | 0, .empty => .one
  | _+1, .extend left right => (left.read T).tensor (right.read T)

theorem PunctureTest.read_fill (T : StationaryIntAction X μ) (f : UnitObservation X) (F : PunctureTest X d)
    (z : (fullCubeCoordinates d T).cube.Space) : (F.fill f).read T z =
      f ((fullCubeCoordinates d T).cube.origin z) * F.read T ((fullCubeCoordinates d T).puncture z) := by
  induction F with
  | empty => exact (mul_one _).symm
  | @extend d left right ih =>
    let P := fullCubeCoordinates d T
    change (left.fill f).read T z.1 * right.read T z.2 =
      f (P.cube.origin z.1) * (left.read T (P.puncture z.1) * right.read T z.2)
    rw [ih,mul_assoc]

theorem determinesTests_cube (T : StationaryIntAction X μ) (d : ℕ) :
    DeterminesTests (CubeTest.read T (d := d)) := by
  induction d with
  | zero => exact fun ρ _ H h => ae_zero_of_self_pairing ρ (h (.leaf H))
  | succ d ih =>
    intro ρ hρ H h
    have hdet := ih.tensor ih
    exact @hdet ρ hρ H fun ij => h (.fork ij.1 ij.2)

private theorem determines_unit_origin : DeterminesTests (fun _ : Unit => (UnitObservation.one : UnitObservation PUnit.{u+1})) := by
    intro ρ _ H h
    have he : observationPairing ρ H UnitObservation.one = H PUnit.unit := by
      calc
        _ = ∫ _ : PUnit, H PUnit.unit ∂ρ := integral_congr_ae (ae_of_all _ fun x => by cases x; exact mul_one _)
        _ = _ := by simp
    have hz := he.symm.trans (h ())
    exact ae_of_all _ fun x => by cases x; exact hz

theorem determinesTests_puncture (T : StationaryIntAction X μ) (d : ℕ) :
    DeterminesTests (PunctureTest.read T (d := d)) := by
  induction d with
  | zero =>
    intro ρ hρ H h
    exact @determines_unit_origin ρ hρ H (fun _ => h .empty)
  | succ d ih =>
    intro ρ hρ H h
    have hdet := ih.tensor (determinesTests_cube T d)
    exact @hdet ρ hρ H fun ij => h (.extend ij.1 ij.2)

/-- If the cube power is zero, the origin observation is orthogonal to all bounded
tests on the actual puncture, including non-tensor tests. -/
theorem cubeMoment_zero_puncture_pairings (T : StationaryIntAction X μ) (d : ℕ) (f : UnitObservation X)
    (hf : cubeMoment (d+1) T f = 0) (b : UnitObservation (fullCubeCoordinates (d+1) T).Other) :
    let P := fullCubeCoordinates (d+1) T
    observationPairing P.cube.measure (f.pullback P.cube.origin P.cube.preserves.measurable)
      (b.pullback P.puncture P.measurable) = 0 := by
  let P := fullCubeCoordinates (d+1) T
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  apply (determinesTests_puncture T (d+1)).extend_pullback P.cube.measure P.puncture P.measurable
  intro F
  have hi := mixedCube_dyadic d T (F.fill f)
  rw [F.first_fill,hf] at hi
  have hz := (pow_eq_zero_iff (by positivity : 2^(d+1) ≠ 0)).mp (le_antisymm hi (by positivity))
  change (∫ z, f (P.cube.origin z)*F.read T (P.puncture z) ∂P.cube.measure) = 0
  exact (integral_congr_ae (ae_of_all _ fun z => (F.read_fill T f z).symm)).trans (abs_eq_zero.mp hz)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

theorem observationPairing_indicator (μ : Measure X) (f : UnitObservation X) {s : Set X} (hs : MeasurableSet s) :
    observationPairing μ f (.indicatorOne s hs) = ∫ x in s, f x ∂μ := by
  rw [←integral_indicator hs]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ s <;> simp [UnitObservation.indicatorOne,h])

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

theorem observationPairing_conditioned (hm : m ≤ mX) (f g : UnitObservation X) (hg : Measurable[m] g.val) :
    observationPairing μ f g = observationPairing μ (f.conditioned μ hm) g := by
  change (∫ x, (f.val*g.val) x ∂μ) = _
  rw [←integral_condExp hm (f := f.val*g.val)]
  have h := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable (μ := μ) (show Integrable (f.val*g.val) μ from (f.mul g).integrable) f.integrable
  exact integral_congr_ae (h.trans ((condExp_ae_eq_integral_condExpKernel hm f.integrable).mul EventuallyEq.rfl))

theorem exists_recoverable_cubeDual (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    ∃ D : UnitObservation X, Measurable[cornerFactor d T] D.val ∧ cubeMoment d T f = observationPairing μ f D := by
  let P := fullCubeCoordinates d T
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let H := (P.otherProduct f).pullback P.puncture P.measurable
  let D := H.conditionalOn P.cube.measure P.cube.origin
  obtain ⟨b,hb⟩ := P.recoverable_mean (P.otherProduct f)
  refine ⟨D,measurable_recoverableField (b := b) hb,?_⟩
  rw [cubeMoment_eq_full_coordinates]
  calc
    _ = ∫ z, f (P.cube.origin z) * H z ∂P.cube.measure := integral_congr_ae (ae_of_all _ (P.product_eq f))
    _ = _ := integral_mul_conditionalOn _ _ _ P.cube.preserves f H

/-- The Host–Kra kernel theorem for every positive order on any standard Borel
probability system. The sigma-algebra consists of events at the distinguished
vertex that are recoverable from the other vertices. -/
theorem cubeMoment_zero_iff_cornerProjection (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    cubeMoment (d+1) T f = 0 ↔ (cornerProjection (d+1) T f).val =ᵐ[μ] 0 := by
  let P := fullCubeCoordinates (d+1) T
  let hm := cornerFactor_le (d+1) T
  constructor
  · intro hf
    have hset (s : Set X) (hs : MeasurableSet[cornerFactor (d+1) T] s) : ∫ x in s, f x ∂μ = 0 := by
      obtain ⟨hs,t,ht,he⟩ := hs
      let u := UnitObservation.indicatorOne s hs
      let v := UnitObservation.indicatorOne t ht
      have huv : (u.pullback P.cube.origin P.cube.preserves.measurable).val =ᵐ[P.cube.measure]
          (v.pullback P.puncture P.measurable).val := by
        filter_upwards [he] with z hz
        change (P.cube.origin z ∈ s ↔ P.puncture z ∈ t) at hz
        by_cases hx : P.cube.origin z ∈ s
        · simp [UnitObservation.pullback,u,v,UnitObservation.indicatorOne,hx,hz.mp hx]
        · simp [UnitObservation.pullback,u,v,UnitObservation.indicatorOne,hx,mt hz.mpr hx]
      calc
        _ = observationPairing μ f u := (observationPairing_indicator μ f hs).symm
        _ = observationPairing P.cube.measure (f.pullback P.cube.origin P.cube.preserves.measurable)
            (u.pullback P.cube.origin P.cube.preserves.measurable) := (observationPairing_pullback P.cube.preserves f u).symm
        _ = _ := (observationPairing_congr EventuallyEq.rfl huv).trans (cubeMoment_zero_puncture_pairings T d f hf v)
    have hz : (fun _ : X => (0:ℝ)) =ᵐ[μ] μ[f.val | cornerFactor (d+1) T] :=
      ae_eq_condExp_of_forall_setIntegral_eq hm f.integrable (fun _ _ _ => integrable_const 0)
        (fun s hs _ => by rw [integral_zero,hset s hs]) stronglyMeasurable_const.aestronglyMeasurable
    exact (condExp_ae_eq_integral_condExpKernel hm f.integrable).symm.trans hz.symm
  · intro hf
    obtain ⟨D,hD,he⟩ := exists_recoverable_cubeDual (d+1) T f
    exact (he.trans (observationPairing_conditioned hm f D hD)).trans (observationPairing_zero_left hf D)

theorem realHostKraPower_zero_iff_cornerProjection (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    realHostKraPower T (d+1) f = 0 ↔ (cornerProjection (d+1) T f).val =ᵐ[μ] 0 := by
  rw [realHostKraPower_eq_cubeMoment]
  exact cubeMoment_zero_iff_cornerProjection d T f

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure X} {ρ : Measure Ω}

theorem observations_ae_eq_of_all_pairings [IsProbabilityMeasure μ] (u v : UnitObservation X)
    (h : ∀ a, observationPairing μ u a = observationPairing μ v a) : u.val =ᵐ[μ] v.val :=
  observations_ae_eq_of_pairings μ u v ((h u).trans (observationPairing_comm μ v u)) (h v).symm

/-- Conditional means commute with every signed time on an equivariant probability extension. -/
theorem conditionalOn_shift [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (S : StationaryIntAction Ω ρ) (T : StationaryIntAction X μ) {p : Ω → X} (hp : MeasurePreserving p ρ μ)
    (hcomm : ∀ k z, p (S.shift k z) = T.shift k (p z)) (H : UnitObservation Ω) (k : ℤ) :
    ((H.pullback (S.shift k) (S.preserves k).measurable).conditionalOn ρ p).val =ᵐ[μ]
      (H.conditionalOn ρ p).val ∘ T.shift k := by
  let D := H.conditionalOn ρ p
  let Dk := D.pullback (T.shift k) (T.preserves k).measurable
  apply observations_ae_eq_of_all_pairings _ Dk
  intro a
  let b := a.pullback (T.shift (-k)) (T.preserves (-k)).measurable
  have hback (x : X) : T.shift (-k) (T.shift k x) = x := by rw [←T.shift_add,neg_add_cancel,T.shift_zero]
  have hb : b.pullback (T.shift k) (T.preserves k).measurable = a :=
    UnitObservation.ext fun x => congrArg a.val (hback x)
  have hb' : (b.pullback p hp.measurable).pullback (S.shift k) (S.preserves k).measurable = a.pullback p hp.measurable := by
    apply UnitObservation.ext
    intro z
    change a (T.shift (-k) (p (S.shift k z))) = a (p z)
    rw [hcomm,hback]
  calc
    _ = observationPairing ρ (H.pullback (S.shift k) (S.preserves k).measurable) (a.pullback p hp.measurable) :=
      (observationPairing_conditional hp _ _).symm
    _ = observationPairing ρ H (b.pullback p hp.measurable) := by rw [←hb']; exact observationPairing_pullback (S.preserves k) _ _
    _ = observationPairing μ D b := observationPairing_conditional hp H b
    _ = _ := by rw [←hb]; exact (observationPairing_pullback (T.preserves k) _ _).symm

/-- The origin–puncture joining is relatively independent over the recoverable
field: replacing any origin test by its conditional expectation preserves its pairing
with every test on the other vertices. -/
theorem corner_joining_relatively_independent [StandardBorelSpace X] [IsProbabilityMeasure μ]
    {T : StationaryIntAction X μ} (P : CubeCoordinates T) (a : UnitObservation X) (b : UnitObservation P.Other) :
    let hm := recoverableField_le P.cube.measure P.cube.origin P.puncture
    observationPairing P.cube.measure (a.pullback P.cube.origin P.cube.preserves.measurable) (b.pullback P.puncture P.measurable) =
      observationPairing P.cube.measure ((a.conditioned μ hm).pullback P.cube.origin P.cube.preserves.measurable)
        (b.pullback P.puncture P.measurable) := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let H := b.pullback P.puncture P.measurable
  let D := H.conditionalOn P.cube.measure P.cube.origin
  let hm := recoverableField_le P.cube.measure P.cube.origin P.puncture
  obtain ⟨v,hv⟩ := P.recoverable_mean b
  have hD : Measurable[recoverableField P.cube.measure P.cube.origin P.puncture] D.val :=
    measurable_recoverableField (b := v) hv
  have he (w : UnitObservation X) : observationPairing P.cube.measure (w.pullback P.cube.origin P.cube.preserves.measurable) H =
      observationPairing μ w D := integral_mul_conditionalOn _ _ _ P.cube.preserves w H
  exact ((he a).trans (observationPairing_conditioned hm a D hD)).trans (he (a.conditioned μ hm)).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

theorem UnitObservation.conditioned_invariant [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) (f : UnitObservation X) (k : ℤ) (x : X) :
    let J := f.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))
    J (T.shift k x) = J x := by
  let J := f.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))
  have hJ : Measurable[MeasurableSpace.invariants (T.shift 1)] J.val :=
    f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  let s := J.val ⁻¹' {J x}
  have he := T.preimage_invariant k s (hJ (measurableSet_singleton (J x)))
  have hx : x ∈ T.shift k ⁻¹' s := by rw [he]; exact rfl
  exact hx

theorem integral_tensor_eq_conditioned_right [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hm : m ≤ mX) (a b : UnitObservation X) :
    (∫ z, (a.tensor b) z ∂relativeSquare μ hm) = observationPairing μ a (b.conditioned μ hm) := by
  have hb : Measurable[m] (b.conditioned μ hm).val := b.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  rw [observationPairing_conditioned hm a _ hb]
  refine (integral_relativeSquare_mul μ hm a.integrable b.integrable (a.tensor b).integrable).trans ?_
  exact integral_congr_ae ((condExp_ae_eq_integral_condExpKernel hm a.integrable).mul
    (condExp_ae_eq_integral_condExpKernel hm b.integrable))

variable {T : StationaryIntAction X μ} (P : CubeCoordinates T)

/-- The conditional mean of a puncture test, read at the origin. -/
def CubeCoordinates.originDual (b : UnitObservation P.Other) : UnitObservation X := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  exact (b.pullback P.puncture P.measurable).conditionalOn P.cube.measure P.cube.origin

/-- A bounded relative kernel sends a function on the puncture to a function on the origin. -/
def CubeCoordinates.crossKernel (J : UnitObservation P.cube.Space) (g : UnitObservation P.Other) : UnitObservation X := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  exact (J.mul (g.pullback P.puncture P.measurable)).conditionalOn P.cube.measure P.cube.origin

theorem CubeCoordinates.pairing_crossKernel (J : UnitObservation P.cube.Space) (g : UnitObservation P.Other)
    (a : UnitObservation X) :
    observationPairing μ a (P.crossKernel J g) =
      ∫ z, a (P.cube.origin z)*(J z*g (P.puncture z)) ∂P.cube.measure := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  exact (integral_mul_conditionalOn _ _ _ P.cube.preserves a (J.mul (g.pullback P.puncture P.measurable))).symm

variable [IsProbabilityMeasure μ]

/-- The next cube dual is the image of the first half's punctured test under an
invariant relative kernel. The weight is the invariant projection of the test
on the entire second half. The two half-tests may be chosen independently. -/
theorem CubeCoordinates.originDual_step (g : UnitObservation P.Other) (v : UnitObservation P.cube.Space) :
    (P.step.originDual (g.tensor v)).val =ᵐ[μ]
      (P.crossKernel (v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))) g).val := by
  let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let : Nonempty P.step.cube.Space := nonempty_of_isProbabilityMeasure P.step.cube.measure
  apply observations_ae_eq_of_all_pairings
  intro a
  rw [observationPairing_comm _ _ a,observationPairing_comm _ (P.crossKernel _ _) a]
  let L := (a.pullback P.cube.origin P.cube.preserves.measurable).mul (g.pullback P.puncture P.measurable)
  calc
    _ = ∫ z, a (P.step.cube.origin z)*(g.tensor v) (P.step.puncture z) ∂P.step.cube.measure :=
      (integral_mul_conditionalOn _ _ _ P.step.cube.preserves a ((g.tensor v).pullback _ P.step.measurable)).symm
    _ = ∫ z, (L.tensor v) z ∂P.step.cube.measure := integral_congr_ae (ae_of_all _ fun z => (mul_assoc _ _ _).symm)
    _ = observationPairing P.cube.measure L J := integral_tensor_eq_conditioned_right _ L v
    _ = ∫ z, a (P.cube.origin z)*(J z*g (P.puncture z)) ∂P.cube.measure :=
      integral_congr_ae (ae_of_all _ fun z => by change (a _ * g _)*J z = a _*(J z*g _); ring)
    _ = _ := (P.pairing_crossKernel J g a).symm

/-- In particular this gives the mixed-kernel formula for the usual dual product at
every positive order; at order three the source is the two-dimensional puncture. -/
theorem CubeCoordinates.dual_product_step (f : UnitObservation X) :
    (P.step.originDual (P.step.otherProduct f)).val =ᵐ[μ]
      (P.crossKernel ((P.whole f).conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1)))
        (P.otherProduct f)).val := P.originDual_step _ _

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {T : StationaryIntAction X μ}
variable (P : CubeCoordinates T)

/-- The conditional mean of an arbitrary bounded puncture test is a recoverable function. -/
theorem CubeCoordinates.originDual_measurable (b : UnitObservation P.Other) :
    Measurable[recoverableField P.cube.measure P.cube.origin P.puncture] (P.originDual b).val := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  obtain ⟨v,hv⟩ := P.recoverable_mean b
  exact measurable_recoverableField (b := v) hv

variable [IsProbabilityMeasure μ]

/-- An invariant relative kernel intertwines the puncture and origin actions at
every positive and negative time. -/
theorem CubeCoordinates.crossKernel_intertwines (J : UnitObservation P.cube.Space)
    (g : UnitObservation P.Other) (k : ℤ) (hJ : J.val ∘ P.cube.diagonal.shift k =ᵐ[P.cube.measure] J.val) :
    (P.crossKernel J (g.pullback (P.diagonal k) (P.diagonal_measurable k))).val =ᵐ[μ]
      (P.crossKernel J g).val ∘ T.shift k := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let H := J.mul (g.pullback P.puncture P.measurable)
  let B := H.pullback (P.cube.diagonal.shift k) (P.cube.diagonal.preserves k).measurable
  let C := J.mul ((g.pullback (P.diagonal k) (P.diagonal_measurable k)).pullback P.puncture P.measurable)
  have hCB : C.val =ᵐ[P.cube.measure] B.val := by
    filter_upwards [hJ] with z hz
    change J z * g (P.diagonal k (P.puncture z)) =
      J (P.cube.diagonal.shift k z) * g (P.puncture (P.cube.diagonal.shift k z))
    rw [P.diagonal_comm]
    exact congrArg (fun h => h * _) hz.symm
  have he : (C.conditionalOn P.cube.measure P.cube.origin).val =ᵐ[μ] (B.conditionalOn P.cube.measure P.cube.origin).val := by
    apply observations_ae_eq_of_all_pairings
    intro a
    rw [←observationPairing_conditional P.cube.preserves C a,←observationPairing_conditional P.cube.preserves B a]
    exact observationPairing_congr hCB EventuallyEq.rfl
  exact he.trans (conditionalOn_shift P.cube.diagonal T P.cube.preserves P.origin_comm H k)

/-- For a separated kernel, its output is an origin generator times a coefficient
on the recoverable factor. This is the finite-rank calculation used in relative compactness. -/
theorem CubeCoordinates.crossKernel_separated (a : UnitObservation X) (b g : UnitObservation P.Other) :
    let J := (a.pullback P.cube.origin P.cube.preserves.measurable).mul (b.pullback P.puncture P.measurable)
    (P.crossKernel J g).val =ᵐ[μ] (a.mul (P.originDual (b.mul g))).val := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let J := (a.pullback P.cube.origin P.cube.preserves.measurable).mul (b.pullback P.puncture P.measurable)
  let D := P.originDual (b.mul g)
  apply observations_ae_eq_of_all_pairings
  intro v
  calc
    _ = observationPairing μ v (P.crossKernel J g) := observationPairing_comm _ _ _
    _ = _ := P.pairing_crossKernel J g v
    _ = ∫ z, (v.mul a) (P.cube.origin z) * (b.mul g) (P.puncture z) ∂P.cube.measure := by
      exact integral_congr_ae (ae_of_all _ fun z => by change v _*((a _*b _)*g _) = (v _*a _)*(b _*g _); ring)
    _ = observationPairing μ (v.mul a) D :=
      integral_mul_conditionalOn _ _ _ P.cube.preserves (v.mul a) ((b.mul g).pullback P.puncture P.measurable)
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by change (v x*a x)*D x = (a x*D x)*v x; ring)

variable [StandardBorelSpace X]

/-- Splitting off the origin is a measurable isomorphism onto the full product
of the origin space and the remaining coordinates, before choosing a joining measure. -/
def fullCubeSplit (d : ℕ) (T : StationaryIntAction X μ) :
    (fullCubeCoordinates d T).cube.Space ≃ᵐ X × (fullCubeCoordinates d T).Other :=
  match d with
  | 0 => MeasurableEquiv.prodPUnit.symm
  | k+1 => (((fullCubeSplit k T).prodCongr (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc

theorem fullCubeSplit_apply (d : ℕ) (T : StationaryIntAction X μ) (z : (fullCubeCoordinates d T).cube.Space) :
    fullCubeSplit d T z = ((fullCubeCoordinates d T).cube.origin z,(fullCubeCoordinates d T).puncture z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih z.1
    exact congrArg (fun q : X × (fullCubeCoordinates d T).Other => (q.1,q.2,z.2)) h

end

end OddLogChowla

end
