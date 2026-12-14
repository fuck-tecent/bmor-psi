import Mathlib
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchProfile
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section PartOuterBaryAxis

open Finset

namespace ChenTriangle.Bary

noncomputable section

def blend (t a b : ℝ) : ℝ := (1-t)*a+t*b

theorem blend_sq (t a b c : ℝ) :
    blend t ((a-c)^2) ((b-c)^2) = (blend t a b-c)^2+t*(1-t)*(b-a)^2 := by
  unfold blend
  ring

theorem blend_le {t a b A B : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha : a ≤ A) (hb : b ≤ B) :
    blend t a b ≤ blend t A B :=
  by exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left hb ht₀)

structure Axis where
  support : Finset ℝ
  weight : ℝ → ℝ
  nonnegative : ∀ t ∈ support, 0 ≤ weight t
  normalized : (∑ t ∈ support, weight t) = 1
  in_unit : ∀ t ∈ support, t ∈ Set.Icc 0 1

def Axis.average (A : Axis) (f : ℝ → ℝ) : ℝ := ∑ t ∈ A.support, A.weight t*f t

def Axis.mean (A : Axis) : ℝ := A.average id

def Axis.variance (A : Axis) : ℝ := A.average (fun t => (t-A.mean)^2)

def Axis.VarianceBound (A : Axis) (r : ℝ) : Prop := A.variance ≤ r*A.mean*(1-A.mean)

theorem Axis.average_congr (A : Axis) {f g : ℝ → ℝ} (h : ∀ t ∈ A.support, f t = g t) :
    A.average f = A.average g := by
  exact sum_congr rfl (fun t ht => congrArg (fun z => A.weight t*z) (h t ht))

theorem Axis.average_mono (A : Axis) {f g : ℝ → ℝ} (h : ∀ t ∈ A.support, f t ≤ g t) :
    A.average f ≤ A.average g :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (A.nonnegative t ht)

theorem Axis.average_const (A : Axis) (c : ℝ) : A.average (fun _ => c) = c := by
  unfold Axis.average
  rw [← sum_mul,A.normalized,one_mul]

theorem Axis.average_add (A : Axis) (f g : ℝ → ℝ) :
    A.average (fun t => f t+g t) = A.average f+A.average g := by
  simp only [Axis.average,mul_add,sum_add_distrib]

theorem Axis.average_sub (A : Axis) (f g : ℝ → ℝ) :
    A.average (fun t => f t-g t) = A.average f-A.average g := by
  simp only [Axis.average,mul_sub,sum_sub_distrib]

theorem Axis.average_mul (A : Axis) (c : ℝ) (f : ℝ → ℝ) :
    A.average (fun t => c*f t) = c*A.average f := by
  unfold Axis.average
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Axis.average_nonneg (A : Axis) {f : ℝ → ℝ} (h : ∀ t ∈ A.support, 0 ≤ f t) :
    0 ≤ A.average f := by
  rw [← A.average_const 0]
  exact A.average_mono h

theorem Axis.mean_in_unit (A : Axis) : A.mean ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact A.average_nonneg (fun t ht => (A.in_unit t ht).1)
  · rw [← A.average_const 1]
    exact A.average_mono (fun t ht => (A.in_unit t ht).2)

theorem Axis.variance_nonneg (A : Axis) : 0 ≤ A.variance :=
  A.average_nonneg (fun _ _ => sq_nonneg _)

theorem Axis.average_centered (A : Axis) : A.average (fun t => t-A.mean) = 0 := by
  rw [A.average_sub (fun t => t) (fun _ => A.mean),A.average_const]
  exact sub_self _

theorem Axis.average_blend (A : Axis) (a b : ℝ) :
    A.average (fun t => blend t a b) = blend A.mean a b := by
  have h : A.average (fun t => blend t a b) = A.average (fun t => a+(b-a)*t) :=
    A.average_congr (fun t _ => by unfold blend; ring)
  rw [h,A.average_add (fun _ => a) (fun t => (b-a)*t),A.average_const,A.average_mul]
  change a+(b-a)*A.mean = blend A.mean a b
  unfold blend
  ring

theorem Axis.average_sq_blend (A : Axis) (a b c : ℝ) :
    A.average (fun t => (blend t a b-c)^2) = (blend A.mean a b-c)^2+A.variance*(b-a)^2 := by
  let m := blend A.mean a b-c
  let d := b-a
  have h : A.average (fun t => (blend t a b-c)^2) =
      A.average (fun t => m^2+(2*m*d)*(t-A.mean)+d^2*(t-A.mean)^2) :=
    A.average_congr (fun t _ => by unfold m d blend; ring)
  rw [h, A.average_add (fun t => m^2+(2*m*d)*(t-A.mean)) (fun t => d^2*(t-A.mean)^2),
    A.average_add (fun _ => m^2) (fun t => (2*m*d)*(t-A.mean)), A.average_const,
    A.average_mul, A.average_centered, mul_zero, add_zero, A.average_mul]
  change m^2+d^2*A.variance = _
  unfold m d
  ring

end
end ChenTriangle.Bary

end PartOuterBaryAxis

section PartOuterBaryGrid

open Finset

namespace ChenTriangle.Bary

noncomputable section

abbrev Coordinate : ℕ → Type
  | 0 => Unit
  | n+1 => ℝ × Coordinate n

abbrev Vertex : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Vertex n

inductive Grid : ℕ → Type
  | empty : Grid 0
  | add {n : ℕ} : Axis → Grid n → Grid (n+1)

def Grid.nodes : {n : ℕ} → Grid n → Finset (Coordinate n)
  | 0, .empty => {()}
  | _+1, .add A G => A.support ×ˢ G.nodes

def Grid.weight : {n : ℕ} → Grid n → Coordinate n → ℝ
  | 0, .empty, _ => 1
  | _+1, .add A G, x => A.weight x.1 * G.weight x.2

def Grid.mean : {n : ℕ} → Grid n → Coordinate n
  | 0, .empty => ()
  | _+1, .add A G => (A.mean,G.mean)

def Grid.VarianceBounds : {n : ℕ} → Grid n → ℝ → Prop
  | 0, .empty, _ => True
  | _+1, .add A G, r => A.VarianceBound r ∧ G.VarianceBounds r

def Grid.average : {n : ℕ} → Grid n → (Coordinate n → ℝ) → ℝ
  | 0, .empty, f => f ()
  | _+1, .add A G, f => G.average (fun s => A.average (fun t => f (t,s)))

theorem Grid.weight_nonneg {n : ℕ} (G : Grid n) : ∀ x ∈ G.nodes, 0 ≤ G.weight x := by
  induction G with
  | empty => intro _ _; exact zero_le_one
  | add A G ih =>
    rintro ⟨t,s⟩ h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    exact mul_nonneg (A.nonnegative t ht) (ih s hs)

theorem Grid.average_eq_sum {n : ℕ} (G : Grid n) (f : Coordinate n → ℝ) :
    G.average f = ∑ x ∈ G.nodes, G.weight x*f x := by
  induction G with
  | empty =>
    change f () = ∑ x ∈ ({()} : Finset Unit), (1:ℝ)*f x
    simp only [sum_singleton,one_mul]
  | @add n A G ih =>
    change G.average (fun s => A.average (fun t => f (t,s))) =
      ∑ x ∈ A.support ×ˢ G.nodes, (A.weight x.1*G.weight x.2)*f x
    rw [ih,sum_product]
    simp only [Axis.average,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro s _
    ring

theorem Grid.average_congr {n : ℕ} (G : Grid n) {f g : Coordinate n → ℝ}
    (h : ∀ x ∈ G.nodes, f x = g x) : G.average f = G.average g := by
  simp only [G.average_eq_sum]
  exact sum_congr rfl fun x hx => congrArg (fun u => G.weight x*u) (h x hx)

theorem Grid.average_mono {n : ℕ} (G : Grid n) {f g : Coordinate n → ℝ}
    (h : ∀ x ∈ G.nodes, f x ≤ g x) : G.average f ≤ G.average g := by
  simp only [G.average_eq_sum]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (G.weight_nonneg x hx)

theorem Grid.average_const {n : ℕ} (G : Grid n) (c : ℝ) : G.average (fun _ => c) = c := by
  induction G with
  | empty => rfl
  | add A G ih => simp only [Grid.average,A.average_const,ih]

theorem Grid.weight_sum {n : ℕ} (G : Grid n) : (∑ x ∈ G.nodes, G.weight x) = 1 := by
  simpa only [G.average_eq_sum,mul_one] using G.average_const 1

theorem Grid.average_nonneg {n : ℕ} (G : Grid n) {f : Coordinate n → ℝ}
    (h : ∀ x ∈ G.nodes, 0 ≤ f x) : 0 ≤ G.average f := by
  rw [← G.average_const 0]
  exact G.average_mono h

theorem Grid.average_add {n : ℕ} (G : Grid n) (f g : Coordinate n → ℝ) :
    G.average (fun t => f t+g t) = G.average f+G.average g := by
  simp only [G.average_eq_sum,mul_add,sum_add_distrib]

theorem Grid.average_sub {n : ℕ} (G : Grid n) (f g : Coordinate n → ℝ) :
    G.average (fun t => f t-g t) = G.average f-G.average g := by
  simp only [G.average_eq_sum,mul_sub,sum_sub_distrib]

theorem Grid.average_mul {n : ℕ} (G : Grid n) (c : ℝ) (f : Coordinate n → ℝ) :
    G.average (fun t => c*f t) = c*G.average f := by
  simp only [G.average_eq_sum,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

def interpolate : (n : ℕ) → (Vertex n → ℝ) → Coordinate n → ℝ
  | 0, f, _ => f ()
  | n+1, f, x => blend x.1 (interpolate n (fun v => f (false,v)) x.2)
      (interpolate n (fun v => f (true,v)) x.2)

def UnitCoordinate : {n : ℕ} → Coordinate n → Prop
  | 0, _ => True
  | _+1, x => x.1 ∈ Set.Icc 0 1 ∧ UnitCoordinate x.2

theorem interpolate_sq_le {n : ℕ} {x : Coordinate n} (hx : UnitCoordinate x)
    (f : Vertex n → ℝ) (c : ℝ) :
    (interpolate n f x-c)^2 ≤ interpolate n (fun v => (f v-c)^2) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let l := fun v : Vertex n => f (false,v)
    let r := fun v : Vertex n => f (true,v)
    obtain ⟨⟨h₀,h₁⟩,hx⟩ := hx
    change (blend x.1 (interpolate n l x.2) (interpolate n r x.2)-c)^2 ≤
      blend x.1 (interpolate n (fun v => (l v-c)^2) x.2)
        (interpolate n (fun v => (r v-c)^2) x.2)
    refine le_trans ?_ (blend_le h₀ h₁ (ih hx l) (ih hx r))
    rw [blend_sq]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁)) (sq_nonneg _))

theorem interpolate_lin (n : ℕ) (a b : ℝ) (f g : Vertex n → ℝ) (x : Coordinate n) :
    interpolate n (fun v => a*f v+b*g v) x = a*interpolate n f x+b*interpolate n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [interpolate,ih]
    unfold blend
    ring

theorem interpolate_add (n : ℕ) (f g : Vertex n → ℝ) (x : Coordinate n) :
    interpolate n (fun v => f v+g v) x = interpolate n f x+interpolate n g x := by
  simpa only [one_mul] using interpolate_lin n 1 1 f g x

theorem interpolate_mul (n : ℕ) (a : ℝ) (f : Vertex n → ℝ) (x : Coordinate n) :
    interpolate n (fun v => a*f v) x = a*interpolate n f x := by
  simpa only [zero_mul,add_zero] using interpolate_lin n a 0 f f x

theorem interpolate_sub (n : ℕ) (f g : Vertex n → ℝ) (x : Coordinate n) :
    interpolate n (fun v => f v-g v) x = interpolate n f x-interpolate n g x := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using interpolate_lin n 1 (-1) f g x

theorem interpolate_blend (n : ℕ) (t : ℝ) (f g : Vertex n → ℝ) (x : Coordinate n) :
    interpolate n (fun v => blend t (f v) (g v)) x = blend t (interpolate n f x) (interpolate n g x) :=
  interpolate_lin n (1-t) t f g x

set_option maxHeartbeats 800000 in
theorem Grid.average_interpolate {n : ℕ} (G : Grid n) (f : Vertex n → ℝ) :
    G.average (interpolate n f) = interpolate n f G.mean := by
  induction G with
  | empty => rfl
  | @add n A G ih =>
    let l := fun v : Vertex n => f (false,v)
    let r := fun v : Vertex n => f (true,v)
    change G.average (fun s => A.average (fun t => blend t (interpolate n l s) (interpolate n r s))) =
      blend A.mean (interpolate n l G.mean) (interpolate n r G.mean)
    let g := fun v : Vertex n => blend A.mean (l v) (r v)
    calc
      _ = G.average (fun s => blend A.mean (interpolate n l s) (interpolate n r s)) :=
        G.average_congr fun s _ => A.average_blend (interpolate n l s) (interpolate n r s)
      _ = G.average (interpolate n g) := G.average_congr fun s _ =>
        (interpolate_blend n A.mean l r s).symm
      _ = interpolate n g G.mean := ih g
      _ = _ := interpolate_blend n A.mean l r G.mean

theorem Grid.mean_unit {n : ℕ} (G : Grid n) : UnitCoordinate G.mean := by
  induction G with
  | empty => trivial
  | add A G ih => exact ⟨A.mean_in_unit,ih⟩

theorem Grid.interpolate_sq_le {n : ℕ} (G : Grid n) (f : Vertex n → ℝ) (c : ℝ) :
    (interpolate n f G.mean-c)^2 ≤ interpolate n (fun v => (f v-c)^2) G.mean :=
  ChenTriangle.Bary.interpolate_sq_le G.mean_unit f c

end
end ChenTriangle.Bary

end PartOuterBaryGrid

section PartOuterBaryLaw

open MeasureTheory Set
open scoped ENNReal

namespace ChenTriangle.Bary

noncomputable section

/-- A finitely supported or continuous probability law carried by the unit interval. -/
structure AxisLaw where
  measure : Measure ℝ
  probability : IsProbabilityMeasure measure
  unit_ae : ∀ᵐ t : ℝ ∂measure, t ∈ Icc (0:ℝ) 1

instance (A : AxisLaw) : IsProbabilityMeasure A.measure := A.probability

def AxisLaw.average (A : AxisLaw) (f : ℝ → ℝ) : ℝ := ∫ t, f t ∂A.measure

def AxisLaw.mean (A : AxisLaw) : ℝ := A.average id

def AxisLaw.variance (A : AxisLaw) : ℝ := A.average (fun t => (t-A.mean)^2)

def AxisLaw.VarianceBound (A : AxisLaw) (r : ℝ) : Prop := A.variance ≤ r*A.mean*(1-A.mean)

theorem AxisLaw.measure_restrict (A : AxisLaw) : A.measure.restrict (Icc 0 1) = A.measure :=
  Measure.restrict_eq_self_of_ae_mem A.unit_ae

theorem AxisLaw.integrable_id (A : AxisLaw) : Integrable (id : ℝ → ℝ) A.measure := by
  rw [← A.measure_restrict]
  exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc

theorem AxisLaw.integrable_continuousOn (A : AxisLaw) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Integrable f A.measure := by
  rw [← A.measure_restrict]
  exact hf.integrableOn_compact isCompact_Icc

theorem AxisLaw.mean_in_unit (A : AxisLaw) : A.mean ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae ?_,?_⟩
  · filter_upwards [A.unit_ae] with t ht using ht.1
  · have h := integral_mono_ae A.integrable_id (integrable_const (1:ℝ))
      (show (id : ℝ → ℝ) ≤ᵐ[A.measure] (fun _ => 1) by
        filter_upwards [A.unit_ae] with t ht using ht.2)
    simpa only [AxisLaw.mean,AxisLaw.average,integral_const,probReal_univ,one_smul] using h

theorem AxisLaw.average_blend (A : AxisLaw) (a b : ℝ) :
    A.average (fun t => blend t a b) = blend A.mean a b := by
  have he : (fun t : ℝ => blend t a b) = fun t => a+(b-a)*id t := by funext t; unfold blend; simp only [id_eq]; ring
  rw [AxisLaw.average,he,integral_add (integrable_const a) (A.integrable_id.const_mul _),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  change a+(b-a)*A.mean = _
  unfold blend
  ring

theorem AxisLaw.average_sq_blend (A : AxisLaw) (a b c : ℝ) :
    A.average (fun t => (blend t a b-c)^2) = (blend A.mean a b-c)^2+A.variance*(b-a)^2 := by
  let m := blend A.mean a b-c
  let d := b-a
  let x := fun t : ℝ => id t-A.mean
  let y := fun t : ℝ => (t-A.mean)^2
  have hx : Integrable x A.measure := A.integrable_id.sub (integrable_const _)
  have hy : Integrable y A.measure := A.integrable_continuousOn (by unfold y; fun_prop)
  have hmx : (∫ t, x t ∂A.measure) = 0 := by
    unfold x
    rw [integral_sub A.integrable_id (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    exact sub_self A.mean
  have h : (fun t : ℝ => (blend t a b-c)^2) = fun t => m^2+(2*m*d)*x t+d^2*y t := by
    funext t
    unfold x y m d blend
    simp only [id_eq]
    ring
  have hl : Integrable (fun t => m^2+(2*m*d)*x t) A.measure := (integrable_const _).add (hx.const_mul _)
  have hr : Integrable (fun t => d^2*y t) A.measure := hy.const_mul _
  have hi : (∫ t, m^2+(2*m*d)*x t ∂A.measure) = m^2 := by
    rw [integral_add (f := fun _ => m^2) (g := fun t => (2*m*d)*x t)
      (integrable_const _) (hx.const_mul _),integral_const_mul,hmx,mul_zero,add_zero,
      integral_const,probReal_univ,one_smul]
  calc
    _ = ∫ t, m^2+(2*m*d)*x t+d^2*y t ∂A.measure := by rw [AxisLaw.average,h]
    _ = (∫ t, m^2+(2*m*d)*x t ∂A.measure)+(∫ t, d^2*y t ∂A.measure) := integral_add hl hr
    _ = _ := by
      rw [hi,integral_const_mul]
      change m^2+d^2*A.variance = _
      unfold m d
      ring

def coordinateMeasurable : (n : ℕ) → MeasurableSpace (Coordinate n)
  | 0 => ⊤
  | n+1 => by
    letI : MeasurableSpace (Coordinate n) := coordinateMeasurable n
    exact (inferInstance : MeasurableSpace (ℝ × Coordinate n))

instance (n : ℕ) : MeasurableSpace (Coordinate n) := coordinateMeasurable n

def coordinateTopology : (n : ℕ) → TopologicalSpace (Coordinate n)
  | 0 => ⊥
  | n+1 => by
    letI : TopologicalSpace (Coordinate n) := coordinateTopology n
    exact (inferInstance : TopologicalSpace (ℝ × Coordinate n))

instance (n : ℕ) : TopologicalSpace (Coordinate n) := coordinateTopology n

theorem coordinateSecondCountable (n : ℕ) : SecondCountableTopology (Coordinate n) := by
  induction n with
  | zero => change SecondCountableTopology Unit; infer_instance
  | succ n ih =>
    letI : SecondCountableTopology (Coordinate n) := ih
    change SecondCountableTopology (ℝ × Coordinate n)
    infer_instance

theorem coordinateBorel (n : ℕ) : BorelSpace (Coordinate n) := by
  induction n with
  | zero => change BorelSpace Unit; infer_instance
  | succ n ih =>
    letI : BorelSpace (Coordinate n) := ih
    letI : SecondCountableTopology (Coordinate n) := coordinateSecondCountable n
    change BorelSpace (ℝ × Coordinate n)
    infer_instance

instance (n : ℕ) : BorelSpace (Coordinate n) := coordinateBorel n

theorem coordinateT2 (n : ℕ) : T2Space (Coordinate n) := by
  induction n with
  | zero => change T2Space Unit; infer_instance
  | succ n ih =>
    letI : T2Space (Coordinate n) := ih
    change T2Space (ℝ × Coordinate n)
    infer_instance

instance (n : ℕ) : T2Space (Coordinate n) := coordinateT2 n

def unitBox (n : ℕ) : Set (Coordinate n) := {x | UnitCoordinate x}

theorem unitBox_compact (n : ℕ) : IsCompact (unitBox n) := by
  induction n with
  | zero =>
    change IsCompact (Set.univ : Set Unit)
    exact Set.toFinite _ |>.isCompact
  | succ n ih => exact isCompact_Icc.prod ih

theorem interpolate_continuous (n : ℕ) (f : Vertex n → ℝ) : Continuous (interpolate n f) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun x : ℝ × Coordinate n =>
      blend x.1 (interpolate n (fun v => f (false,v)) x.2) (interpolate n (fun v => f (true,v)) x.2))
    unfold blend
    exact ((continuous_const.sub continuous_fst).mul ((ih _).comp continuous_snd)).add
      (continuous_fst.mul ((ih _).comp continuous_snd))

inductive LawGrid : ℕ → Type
  | empty : LawGrid 0
  | add {n : ℕ} : AxisLaw → LawGrid n → LawGrid (n+1)

def LawGrid.measure : {n : ℕ} → LawGrid n → Measure (Coordinate n)
  | 0, .empty => Measure.dirac ()
  | _+1, .add A G => A.measure.prod G.measure

theorem LawGrid.probability : {n : ℕ} → (G : LawGrid n) → IsProbabilityMeasure G.measure
  | 0, .empty => Measure.dirac.isProbabilityMeasure
  | _+1, .add A G => by
    letI : IsProbabilityMeasure G.measure := G.probability
    change IsProbabilityMeasure (A.measure.prod G.measure)
    infer_instance

instance {n : ℕ} (G : LawGrid n) : IsProbabilityMeasure G.measure := G.probability

def LawGrid.mean : {n : ℕ} → LawGrid n → Coordinate n
  | 0, .empty => ()
  | _+1, .add A G => (A.mean,G.mean)

def LawGrid.VarianceBounds : {n : ℕ} → LawGrid n → ℝ → Prop
  | 0, .empty, _ => True
  | _+1, .add A G, r => A.VarianceBound r ∧ G.VarianceBounds r

theorem LawGrid.mean_unit {n : ℕ} (G : LawGrid n) : UnitCoordinate G.mean := by
  induction G with
  | empty => trivial
  | add A G ih => exact ⟨A.mean_in_unit,ih⟩

theorem LawGrid.unit_ae {n : ℕ} (G : LawGrid n) : ∀ᵐ x ∂G.measure, x ∈ unitBox n := by
  induction G with
  | empty => exact Filter.Eventually.of_forall (fun _ => trivial)
  | @add n A G ih =>
    change ∀ᵐ x ∂A.measure.prod G.measure, x ∈ Icc (0:ℝ) 1 ×ˢ unitBox n
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Icc.prod (unitBox_compact n).isClosed.measurableSet)).mpr
    filter_upwards [A.unit_ae] with a ha
    filter_upwards [ih] with x hx
    exact ⟨ha,hx⟩

theorem LawGrid.measure_restrict {n : ℕ} (G : LawGrid n) :
    G.measure.restrict (unitBox n) = G.measure := Measure.restrict_eq_self_of_ae_mem G.unit_ae

theorem LawGrid.integrable_continuousOn {n : ℕ} (G : LawGrid n) {f : Coordinate n → ℝ}
    (hf : ContinuousOn f (unitBox n)) : Integrable f G.measure := by
  rw [← G.measure_restrict]
  exact hf.integrableOn_compact (unitBox_compact n)

theorem LawGrid.memLp_two_of_continuousOn {n : ℕ} (G : LawGrid n) {f : Coordinate n → ℝ}
    (hf : ContinuousOn f (unitBox n)) : MemLp f 2 G.measure :=
  (memLp_two_iff_integrable_sq (G.integrable_continuousOn hf).aestronglyMeasurable).mpr
    (G.integrable_continuousOn (hf.pow 2))

def LawGrid.average {n : ℕ} (G : LawGrid n) (f : Coordinate n → ℝ) : ℝ := ∫ x, f x ∂G.measure

theorem LawGrid.average_add_axis {n : ℕ} (A : AxisLaw) (G : LawGrid n) (f : Coordinate (n+1) → ℝ)
    (hf : ContinuousOn f (unitBox (n+1))) :
    (LawGrid.add A G).average f = G.average (fun s => A.average (fun t => f (t,s))) := by
  have h := (LawGrid.add A G).integrable_continuousOn hf
  exact integral_prod_symm f h

end
end ChenTriangle.Bary

end PartOuterBaryLaw

section PartSieveEndpointLaw

open MeasureTheory Set
open scoped ENNReal

namespace ChenTriangle

noncomputable def endpointLaw (M : Measure ℝ) [IsFiniteMeasure M]
    {W m : ℝ} (hM : ∀ᵐ x ∂M, x ∈ Icc (0:ℝ) 1) (hW : 0 < W)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) : Bary.AxisLaw where
  measure := ENNReal.ofReal (1/W) • endpointExtend M W m
  probability := by
    apply isProbabilityMeasure_iff_real.mpr
    have h₁ := endpointExtend_mass (integrable_const (1:ℝ) (μ:=M)) hl hr
    rw [← show (∫ _, (1:ℝ) ∂(ENNReal.ofReal (1/W) • endpointExtend M W m)) =
        (ENNReal.ofReal (1/W) • endpointExtend M W m).real univ by simp]
    rw [integral_smul_measure,smul_eq_mul, ENNReal.toReal_ofReal (by positivity),h₁]
    field_simp
  unit_ae := by
    rw [ae_iff]
    change (ENNReal.ofReal (1/W) • endpointExtend M W m) (Icc (0:ℝ) 1)ᶜ = 0
    simp only [smul_apply,smul_eq_mul,endpointExtend_compl_unit M W m (ae_iff.mp hM),mul_zero]

theorem endpointLaw_average_ge (M : Measure ℝ) [IsFiniteMeasure M]
    {W m : ℝ} (hM : ∀ᵐ x ∂M, x ∈ Icc (0:ℝ) 1) (hW : 0 < W)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m)
    {f : ℝ → ℝ} (hf : Integrable f M) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) :
    (∫ x, f x ∂M) ≤ W*(endpointLaw M hM hW hl hr).average f := by
  have h := endpointExtend_integral_le hf hl hr h0 h1
  change _ ≤ W*(∫ x, f x ∂(ENNReal.ofReal (1/W) • endpointExtend M W m))
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc,mul_one_div_cancel hW.ne',one_mul]
  exact h

theorem endpointLaw_mean (M : Measure ℝ) [IsFiniteMeasure M]
    {W m : ℝ} (hM : ∀ᵐ x ∂M, x ∈ Icc (0:ℝ) 1) (hW : 0 < W)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (endpointLaw M hM hW hl hr).mean = m := by
  have hI : Integrable (fun x : ℝ => x) M := by
    rw [← Measure.restrict_eq_self_of_ae_mem hM]
    exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  change (∫ x, x ∂(ENNReal.ofReal (1/W) • endpointExtend M W m)) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    endpointExtend_moment hI hl hr, ← mul_assoc, one_div_mul_cancel hW.ne',one_mul]

theorem endpointLaw_varianceBound (M : Measure ℝ) [IsFiniteMeasure M]
    {W m r : ℝ} (hM : ∀ᵐ x ∂M, x ∈ Icc (0:ℝ) 1) (hW : 0 < W)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m)
    (hq : (1-r)*(W*m*(1-m)) ≤ ∫ x, x*(1-x) ∂M) :
    (endpointLaw M hM hW hl hr).VarianceBound r := by
  have hI : Integrable (fun x : ℝ => x) M := by
    rw [← Measure.restrict_eq_self_of_ae_mem hM]
    exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hc : Continuous (fun x : ℝ => x*(1-x)) := by fun_prop
  have hQ : Integrable (fun x : ℝ => x*(1-x)) M := by
    rw [← Measure.restrict_eq_self_of_ae_mem hM]
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hv := endpointExtend_variance_le (integrable_const (1:ℝ) (μ:=M)) hI hQ hl hr hq
  dsimp only [Bary.AxisLaw.VarianceBound,Bary.AxisLaw.variance]
  rw [endpointLaw_mean M hM hW hl hr]
  change (∫ x, (x-m)^2 ∂(ENNReal.ofReal (1/W) • endpointExtend M W m)) ≤ r*m*(1-m)
  rw [integral_smul_measure,smul_eq_mul, ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div]
  exact (div_le_iff₀ hW).mpr (by nlinarith only [hv])

end ChenTriangle

end PartSieveEndpointLaw

section PartSieveUWeight

open MeasureTheory Set intervalIntegral

namespace ChenTriangle

noncomputable def uWeight (stage : ℕ) (u : ℝ) : ℝ :=
  match stage with
  | 0 => fourthJHigh u+fourthJLow u
  | 1 => fourthJHigh u
  | 2 => fourthJLow u
  | 3 => marginalU u-fourthJHigh u-fourthJLow u
  | _ => 0

def uRowLo (r : Price.Row) : ℚ := (r.lo:ℚ)/r.den
def uRowHi (r : Price.Row) : ℚ := (r.hi:ℚ)/r.den
def uRowWeight (r : Price.Row) : ℚ := (r.mass:ℚ)/10^14
def uRowMean (r : Price.Row) : ℚ := (r.center:ℚ)/65536
def uRowRatio (r : Price.Row) : ℚ := (r.ratio:ℚ)/1000

noncomputable def uNorm (r : Price.Row) (u : ℝ) : ℝ :=
  (u-(uRowLo r:ℝ))/((uRowHi r:ℝ)-(uRowLo r:ℝ))

noncomputable def uMeasure (r : Price.Row) : Measure ℝ :=
  Measure.map (uNorm r) ((volume.restrict (Icc (uRowLo r:ℝ) (uRowHi r:ℝ))).withDensity
    (fun u => ENNReal.ofReal (uWeight r.stage u)))

def uRowBounds (r : Price.Row) : Prop :=
  let W := (uRowWeight r:ℝ)
  let m := (uRowMean r:ℝ)
  let q := (uRowRatio r:ℝ)
  let lo := (uRowLo r:ℝ)
  let hi := (uRowHi r:ℝ)
  0 < lo ∧ lo < hi ∧ hi ≤ 1/3 ∧ 0 < W ∧ 0 < m ∧ m < 1 ∧ 0 ≤ q ∧
  (∫ u in lo..hi, uNorm r u * uWeight r.stage u) ≤ W*m ∧
  (∫ u in lo..hi, (1-uNorm r u) * uWeight r.stage u) ≤ W*(1-m) ∧
  W*(1-q)*m*(1-m) ≤ ∫ u in lo..hi, uNorm r u*(1-uNorm r u)*uWeight r.stage u

theorem uWeight_nonneg (stage : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3) :
    0≤uWeight stage u := by
  have hhigh : 0≤fourthJHigh u := by unfold fourthJHigh; positivity
  have hlow : 0≤fourthJLow u := by unfold fourthJLow; positivity
  cases stage with
  | zero => exact add_nonneg hhigh hlow
  | succ n =>
    cases n with
    | zero => exact hhigh
    | succ n =>
      cases n with
      | zero => exact hlow
      | succ n =>
        cases n with
        | zero => exact fourthWeight_base_nonneg hu hu'
        | succ n => exact le_refl 0

end ChenTriangle

end PartSieveUWeight

section PartSieveUArithmetic

open Real Finset

namespace ChenTriangle

abbrev RationalBounds := ℚ × ℚ

def rBoundsAdd (x y : RationalBounds) : RationalBounds := (x.1+y.1,x.2+y.2)
def rBoundsSub (x y : RationalBounds) : RationalBounds := (x.1-y.2,x.2-y.1)
def rBoundsMul (a : ℚ) (x : RationalBounds) : RationalBounds :=
  if 0≤a then (a*x.1,a*x.2) else (a*x.2,a*x.1)

def RationalBounds.Covers (p : RationalBounds) (x : ℝ) : Prop :=
  (p.1:ℝ)≤x ∧ x≤(p.2:ℝ)

theorem rBounds_add {a b : RationalBounds} {x y : ℝ} (ha : a.Covers x) (hb : b.Covers y) :
    (rBoundsAdd a b).Covers (x+y) := by
  unfold RationalBounds.Covers rBoundsAdd
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem rBounds_sub {a b : RationalBounds} {x y : ℝ} (ha : a.Covers x) (hb : b.Covers y) :
    (rBoundsSub a b).Covers (x-y) := by
  unfold RationalBounds.Covers rBoundsSub
  push_cast
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

theorem rBounds_mul (c : ℚ) {a : RationalBounds} {x : ℝ} (h : a.Covers x) :
    (rBoundsMul c a).Covers ((c:ℝ)*x) := by
  unfold rBoundsMul RationalBounds.Covers
  split
  · rename_i hc
    have hc' : 0≤(c:ℝ) := by exact_mod_cast hc
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h.1 hc',mul_le_mul_of_nonneg_left h.2 hc'⟩
  · rename_i hc
    have hc' : (c:ℝ)≤0 := by exact_mod_cast le_of_not_ge hc
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left h.2 hc',mul_le_mul_of_nonpos_left h.1 hc'⟩

def rationalLogSeries (x : ℚ) : ℚ :=
  2*∑ i ∈ range 12, x^(2*i+1)/((2*i+1:ℕ):ℚ)

def rationalLog (q : ℚ) : RationalBounds :=
  let x := (q-1)/(q+1)
  let v := rationalLogSeries x
  (v,v+2*x^25/(1-x*x))

theorem rationalLog_covers {q : ℚ} (hq : 1≤q) :
    (rationalLog q).Covers (Real.log (q:ℝ)) := by
  let x := ((q:ℝ)-1)/((q:ℝ)+1)
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hpos : 0<(q:ℝ)+1 := by linarith
  have hx : 0≤x := div_nonneg (by linarith) hpos.le
  have hx' : x<1 := (div_lt_one hpos).mpr (by linarith)
  have hrat : (1+x)/(1-x)=(q:ℝ) := by
    have h0 : 1-x≠0 := by linarith
    dsimp [x] at h0 ⊢
    field_simp
    <;> ring
  have h₁ := Real.sum_range_le_log_div hx hx' 12
  have h₂ := Real.log_div_le_sum_range_add hx hx' 12
  rw [hrat] at h₁ h₂
  unfold RationalBounds.Covers rationalLog rationalLogSeries
  push_cast
  push_cast at h₁ h₂
  change (2*(∑ i ∈ range 12, x^(2*i+1)/(2*(i:ℝ)+1))) ≤ Real.log (q:ℝ) ∧
    Real.log (q:ℝ) ≤ 2*(∑ i ∈ range 12, x^(2*i+1)/(2*(i:ℝ)+1))+
      2*x^25/(1-x*x)
  constructor
  · linarith
  · have h₃ : Real.log (q:ℝ) ≤ 2*(∑ i ∈ range 12,
        x^(2*i+1)/(2*(i:ℝ)+1))+2*(x^25/(1-x^2)) := by linarith
    simpa [pow_two,mul_div_assoc] using h₃

end ChenTriangle

end PartSieveUArithmetic

section PartSieveUFourth

open Set Real MeasureTheory intervalIntegral

namespace ChenTriangle

def liftUV (u : ℚ) : ℚ := u/(1-u)

def fourthCoeffs (stage : ℕ) (a : ℚ) : ℚ × ℚ × ℚ :=
  if 1/5 ≤ a then
    if stage=1 then (0,27/2,-27/8)
    else if stage=2 then (0,0,27/80) else (0,27/2,-243/80)
  else (135,-54,27/5)

def fourthMomentPoly (A B C a b : ℚ) :
    RationalBounds × RationalBounds × RationalBounds :=
  let y := liftUV a
  let z := liftUV b
  let d₁ := z-y
  let d₂ := (z^2-y^2)/2
  let d₃ := (z^3-y^3)/3
  let p₀ := (B+C)*d₁+(A+B)*d₂+A*d₃
  let p₁ := C*d₁+B*d₂+A*d₃
  let p₂ := A*d₃+(B-A)*d₂+(C-B+A)*d₁
  (rBoundsAdd (p₀,p₀) (rBoundsMul C (rationalLog (z/y))),
    (p₁,p₁),
    rBoundsAdd (p₂,p₂) (rBoundsMul (-(C-B+A)) (rationalLog ((1+z)/(1+y)))))

def fourthMomentBounds (stage : ℕ) (a b : ℚ) : RationalBounds × RationalBounds × RationalBounds :=
  if b≤1/6 ∨ (stage=1 ∧ b≤1/5) then ((0,0),(0,0),(0,0)) else
  let (A,B,C) := fourthCoeffs stage a
  fourthMomentPoly A B C a b

set_option maxHeartbeats 1000000 in
theorem fourth_weight_continuous {a b : ℝ} (ha : 0 < a) (hb : b≤1/3) :
    ContinuousOn fourthJHigh (Icc a b) ∧ ContinuousOn fourthJLow (Icc a b) := by
  have hc : ContinuousOn (fun u : ℝ => u/(1-u)) (Icc a b) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) (fun x hx => by
      have h := hx.2.trans hb
      exact (show 0 < 1-x by linarith).ne')
  have hr : ContinuousOn (fun u : ℝ => u*(1-u)^2) (Icc a b) :=
    by fun_prop
  have hn (x : ℝ) (hx : x∈Icc a b) : x*(1-x)^2 ≠ 0 := by
    have h := hx.2.trans hb
    have h' := ha.trans_le hx.1
    exact mul_ne_zero h'.ne' (pow_ne_zero _ (show 0 < 1-x by linarith).ne')
  unfold fourthJHigh fourthJLow
  constructor
  · have hmax : ContinuousOn (fun u : ℝ => max 0 (u/(1-u)-1/4)) (Icc a b) :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (hc.sub continuousOn_const))
    exact (continuousOn_const.mul hmax).div hr hn
  · have hmin : ContinuousOn (fun u : ℝ => min (1/4) (u/(1-u))) (Icc a b) :=
      continuous_min.comp_continuousOn (continuousOn_const.prodMk hc)
    have hmax : ContinuousOn (fun u : ℝ => max 0 (min (1/4) (u/(1-u))-1/5)) (Icc a b) :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (hmin.sub continuousOn_const))
    exact (continuousOn_const.mul (hmax.pow 2)).div hr hn

theorem uWeight_continuous (stage : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b≤1/3) :
    ContinuousOn (uWeight stage) (Icc a b) := by
  obtain ⟨hh,hl⟩ := fourth_weight_continuous ha hb
  have hM : ContinuousOn marginalU (Icc a b) := by
    unfold marginalU
    exact marginalZ_continuousOn.mono fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  rcases stage with _|_|_|_|n
  · exact hh.add hl
  · exact hh
  · exact hl
  · exact (hM.sub hh).sub hl
  · exact continuousOn_const

def FourthRegion (a b : ℚ) : Prop :=
  b≤1/6 ∨ (1/6≤a ∧ b≤1/5) ∨ 1/5≤a

theorem liftUV_mono {a b : ℚ} (hab : a ≤ b) (hb : b < 1) :
    liftUV a ≤ liftUV b := by
  unfold liftUV
  apply (div_le_div_iff₀ (sub_pos.mpr (hab.trans_lt hb)) (sub_pos.mpr hb)).2
  linarith

set_option maxHeartbeats 1000000 in
theorem fourthMomentPoly_sound (A B C a b : ℚ) (ha : 0<a) (hab : a≤b) (hb : b<1) :
    let q := fourthMomentPoly A B C a b
    let f := fun u : ℝ => ((A:ℝ)*(u/(1-u))^2+(B:ℝ)*(u/(1-u))+(C:ℝ))/(u*(1-u)^2)
    q.1.Covers (∫ u in (a:ℝ)..(b:ℝ), f u) ∧
      q.2.1.Covers (∫ u in (a:ℝ)..(b:ℝ), u*f u) ∧
      q.2.2.Covers (∫ u in (a:ℝ)..(b:ℝ), u^2*f u) := by
  let y := liftUV a
  let z := liftUV b
  have hy : 0<y := div_pos ha (sub_pos.mpr (hab.trans_lt hb))
  have hyz : y≤z := liftUV_mono hab hb
  have hY : 0<(y:ℝ) := by exact_mod_cast hy
  have hZ : 0<(z:ℝ) := by exact_mod_cast hy.trans_le hyz
  have hy₁ : 1≤z/y := (le_div_iff₀ hy).2 (by simpa using hyz)
  have hy₂ : 1≤(1+z)/(1+y) :=
    (le_div_iff₀ (show 0<1+y by linarith)).2 (by linarith)
  have hlog₀ := rationalLog_covers hy₁
  have hlog₂ := rationalLog_covers hy₂
  rw [Rat.cast_div,Real.log_div hZ.ne' hY.ne'] at hlog₀
  push_cast at hlog₂
  rw [Real.log_div (by linarith : 1+(z:ℝ)≠0) (by linarith : 1+(y:ℝ)≠0)] at hlog₂
  have hA : 0<(a:ℝ) := by exact_mod_cast ha
  have hB : (a:ℝ)≤b := by exact_mod_cast hab
  have hC : (b:ℝ)<1 := by exact_mod_cast hb
  have hI (i : Fin 3) :
      (∫ u in (a:ℝ)..(b:ℝ),
        u^i.val*(((A:ℝ)*(u/(1-u))^2+(B:ℝ)*(u/(1-u))+(C:ℝ))/(u*(1-u)^2))) =
      fourthMomentPrimitive (A:ℝ) (B:ℝ) (C:ℝ) i (z:ℝ) -
        fourthMomentPrimitive (A:ℝ) (B:ℝ) (C:ℝ) i (y:ℝ) := by
    have h := fourthMoment_integral (A:ℝ) (B:ℝ) (C:ℝ) i hA hB hC
    rw [show (z:ℝ)=(b:ℝ)/(1-b) by push_cast [z,liftUV]; rfl,
      show (y:ℝ)=(a:ℝ)/(1-a) by push_cast [y,liftUV]; rfl, ← h]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp
    ring
  have hcast₀ {x : ℚ} : RationalBounds.Covers (x,x) (x:ℝ) := ⟨le_rfl,le_rfl⟩
  dsimp only [fourthMomentPoly]
  let d₁ := z-y
  let d₂ := (z^2-y^2)/2
  let d₃ := (z^3-y^3)/3
  refine ⟨?_,?_,?_⟩
  · have h := rBounds_add (hcast₀ (x:=(B+C)*d₁+(A+B)*d₂+A*d₃)) (rBounds_mul C hlog₀)
    have hi := hI 0
    norm_num [fourthMomentPrimitive] at hi
    rw [hi]
    convert h using 1
    push_cast [d₁,d₂,d₃]
    ring
  · have hi := hI 1
    norm_num [fourthMomentPrimitive] at hi
    rw [hi]
    apply And.intro <;> push_cast <;> dsimp [y,z] <;> ring_nf <;> rfl
  · have h := rBounds_add (hcast₀ (x:=A*d₃+(B-A)*d₂+(C-B+A)*d₁)) (rBounds_mul (-(C-B+A)) hlog₂)
    have hi := hI 2
    norm_num [fourthMomentPrimitive] at hi
    rw [hi]
    convert h using 1
    push_cast [d₁,d₂,d₃]
    ring

theorem fourth_zero {stage : ℕ} (hs : stage≤2) {a b : ℚ}
    (hz : b≤1/6 ∨ (stage=1 ∧ b≤1/5))
    {u : ℝ} (hu : u ∈ Icc (a:ℝ) (b:ℝ)) : uWeight stage u=0 := by
  have h₁ : 0<1-u := by
    rcases hz with h|⟨_,h⟩
    · have h : (b:ℝ)≤1/6 := by simpa using (Rat.cast_le (K:=ℝ)).2 h
      linarith [hu.2]
    · have h : (b:ℝ)≤1/5 := by simpa using (Rat.cast_le (K:=ℝ)).2 h
      linarith [hu.2]
  rcases hz with hb|⟨hs',hb⟩
  · have hb' : (b:ℝ)≤1/6 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
    have hy : u/(1-u)≤1/5 := (div_le_iff₀ h₁).2 (by linarith [hu.2])
    have hy' : u/(1-u)≤1/4 := by linarith
    have hh : fourthJHigh u=0 := by
      rw [fourthJHigh,max_eq_left (sub_nonpos.mpr hy'),mul_zero,zero_div]
    have hl : fourthJLow u=0 := by
      rw [fourthJLow,min_eq_right hy',max_eq_left (sub_nonpos.mpr hy),zero_pow (by decide),mul_zero,zero_div]
    interval_cases stage <;> simp [uWeight,hh,hl]
  · have hb' : (b:ℝ)≤1/5 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
    have hy : u/(1-u)≤1/4 := (div_le_iff₀ h₁).2 (by linarith [hu.2])
    rw [hs']; change fourthJHigh u=0
    rw [fourthJHigh,max_eq_left (sub_nonpos.mpr hy),mul_zero,zero_div]

set_option maxHeartbeats 1000000 in
theorem fourth_piece {stage : ℕ} (hs : stage≤2) {a b : ℚ} (hb : b<1)
    (hreg : FourthRegion a b) (hz : ¬(b≤1/6 ∨ (stage=1 ∧ b≤1/5)))
    {u : ℝ} (hu : u ∈ Icc (a:ℝ) (b:ℝ)) :
    let (A,B,C) := fourthCoeffs stage a
    let y := u/(1-u)
    uWeight stage u = ((A:ℝ)*y^2+(B:ℝ)*y+(C:ℝ))/(u*(1-u)^2) := by
  have hb' : (b:ℝ)<1 := by exact_mod_cast hb
  have hu₁ : 0<1-u := by linarith [hu.2]
  let y := u/(1-u)
  by_cases h : 1/5≤a
  · have ha' : (1/5:ℝ)≤a := by simpa using (Rat.cast_le (K:=ℝ)).2 h
    have hY : 1/4≤y := (le_div_iff₀ hu₁).2 (by linarith [hu.1])
    have hY' : 0≤y-1/4 := sub_nonneg.mpr hY
    have hh : fourthJHigh u=(27/2)*(y-1/4)/(u*(1-u)^2) := by
      unfold fourthJHigh
      rw [show u/(1-u)=y from rfl,max_eq_right hY']
    have hl : fourthJLow u=(27/80)/(u*(1-u)^2) := by
      unfold fourthJLow
      rw [show u/(1-u)=y from rfl,min_eq_left hY]
      norm_num
    interval_cases stage <;> simp only [fourthCoeffs,if_pos h,uWeight,hh,hl]
      <;> norm_num <;> try rw [← add_div]
    all_goals ring
  · rcases hreg with hz'|⟨ha,hb₂⟩|ha
    · exact (hz (Or.inl hz')).elim
    · have hstage : stage≠1 := fun h => hz (Or.inr ⟨h,hb₂⟩)
      have ha' : (1/6:ℝ)≤a := by simpa using (Rat.cast_le (K:=ℝ)).2 ha
      have hb₂' : (b:ℝ)≤1/5 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb₂
      have hY : 1/5≤y := (le_div_iff₀ hu₁).2 (by linarith [hu.1])
      have hY' : y≤1/4 := (div_le_iff₀ hu₁).2 (by linarith [hu.2])
      have hh : fourthJHigh u=0 := by
        rw [fourthJHigh,max_eq_left (show u/(1-u)-1/4≤0 from sub_nonpos.mpr hY'),mul_zero,zero_div]
      have hl : fourthJLow u=135*(y-1/5)^2/(u*(1-u)^2) := by
        unfold fourthJLow
        rw [show u/(1-u)=y from rfl,min_eq_right hY',max_eq_right (sub_nonneg.mpr hY)]
      have hf : ¬ (1/5:ℚ)≤a := h
      interval_cases stage
      · simp only [fourthCoeffs,if_neg hf,uWeight,hh,hl,zero_add]
        norm_num
        ring
      · exact (hstage rfl).elim
      · simp only [fourthCoeffs,if_neg hf,uWeight,hl]
        norm_num
        ring
    · exact (h ha).elim

theorem fourthMomentBounds_sound {stage : ℕ} (hs : stage≤2)
    {a b : ℚ} (ha : 0<a) (hab : a≤b) (hb : b<1) (hreg : FourthRegion a b) :
    let q := fourthMomentBounds stage a b
    q.1.Covers (∫ u in (a:ℝ)..(b:ℝ), uWeight stage u) ∧
      q.2.1.Covers (∫ u in (a:ℝ)..(b:ℝ), u*uWeight stage u) ∧
      q.2.2.Covers (∫ u in (a:ℝ)..(b:ℝ), u^2*uWeight stage u) := by
  have hAB : (a:ℝ)≤b := by exact_mod_cast hab
  by_cases hz : b≤1/6 ∨ (stage=1 ∧ b≤1/5)
  · have h (f : ℝ → ℝ) : (∫ u in (a:ℝ)..(b:ℝ), f u*uWeight stage u) = 0 := by
      calc
        _ = ∫ u in (a:ℝ)..(b:ℝ), (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hAB] at hu
          simp only [fourth_zero hs hz hu,mul_zero]
        _ = 0 := by simp
    have h₀ : (∫ u in (a:ℝ)..(b:ℝ), uWeight stage u)=0 := by
      simpa only [one_mul] using h (fun _ => 1)
    dsimp only
    rw [fourthMomentBounds,if_pos hz,h₀,h (fun u => u),h (fun u => u^2)]
    norm_num [RationalBounds.Covers]
  · rcases hh : fourthCoeffs stage a with ⟨A,B,C⟩
    have h (f : ℝ → ℝ) :
        (∫ u in (a:ℝ)..(b:ℝ), f u*uWeight stage u) =
          ∫ u in (a:ℝ)..(b:ℝ),
            f u*(((A:ℝ)*(u/(1-u))^2+(B:ℝ)*(u/(1-u))+(C:ℝ))/(u*(1-u)^2)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hAB] at hu
      have h := fourth_piece hs hb hreg hz hu
      rw [hh] at h
      exact congrArg (f u * ·) h
    have h₀ := h (fun _ => 1)
    simp only [one_mul] at h₀
    simpa only [fourthMomentBounds,if_neg hz,hh,← h₀,
      ← h (fun u => u),← h (fun u => u^2)] using fourthMomentPoly_sound A B C a b ha hab hb

end ChenTriangle

end PartSieveUFourth

section PartSieveTaylorPoly

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

def polyValue {R : Type*} [Semiring R] (a : List R) (x : R) : R :=
  a.foldr (fun c t => c+x*t) 0

def polyShift {R : Type*} [Semiring R] (a : List R) (x : R) : R :=
  x*polyValue a x

theorem polyValue_nil {R : Type*} [Semiring R] (x : R) : polyValue [] x = 0 := rfl

theorem polyValue_cons {R : Type*} [Semiring R] (a : R) (as : List R) (x : R) :
    polyValue (a::as) x = a+x*polyValue as x := rfl

noncomputable def antiderivCoeffs (n : ℕ) (a : List ℝ) : List ℝ :=
  (a.zipIdx n).map (fun a => a.1/(a.2:ℝ))

private theorem antideriv_cons (n : ℕ) (x : ℝ) (xs : List ℝ) :
    antiderivCoeffs n (x::xs) = (x/n)::antiderivCoeffs (n+1) xs := by
  simp [antiderivCoeffs,List.zipIdx_cons]

theorem antideriv_hasDerivAt (a : List ℝ) (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun t => t^n*polyValue (antiderivCoeffs n a) t)
      (x^(n-1)*polyValue a x) x := by
  induction a generalizing n with
  | nil =>
    simp only [antiderivCoeffs,List.zipIdx_nil,List.map_nil,polyValue_nil,mul_zero]
    exact hasDerivAt_const _ _
  | cons c cs ih =>
    have h₁ := (hasDerivAt_id x).pow n
    have h₂ := h₁.mul_const (c/(n:ℝ))
    have h₃ := ih (n+1) (by omega)
    have hₙ : n ≠ 0 := by omega
    have hₙ' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hₙ
    convert h₂.add h₃ using 1
    · funext t
      simp only [antideriv_cons,polyValue_cons,Pi.add_apply,Pi.pow_apply,id_eq,pow_succ]
      ring
    · simp only [id_eq,Nat.add_sub_cancel,polyValue_cons]
      field_simp
      have he : x^n = x^(n-1)*x := by
        nth_rw 1 [show n=(n-1)+1 by omega]
        rw [pow_succ]
      rw [he]
      ring

theorem polyIntegral (a : List ℝ) (x : ℝ) :
    (∫ t in 0..x, polyValue a t) = x*polyValue (antiderivCoeffs 1 a) x := by
  have hc {a : List ℝ} : Continuous (fun t => polyValue a t) := by
    induction a with
    | nil => exact continuous_const
    | cons d ds ih =>
      simp only [polyValue_cons]
      exact continuous_const.add (continuous_id.mul ih)
  have h (t : ℝ) : HasDerivAt
      (fun t => t*polyValue (antiderivCoeffs 1 a) t) (polyValue a t) t := by
    have hh := antideriv_hasDerivAt a 1 (by decide) t
    simpa only [pow_one,Nat.sub_self,pow_zero,one_mul] using hh
  convert integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable 0 x) using 1
  ring

noncomputable def quotientCoeffs (base : ℝ) : List ℝ → ℝ → List ℝ
  | [], _ => []
  | q::qs, d =>
      let z := (q-d)/base
      z::quotientCoeffs base qs z

noncomputable def quotientLast (base : ℝ) : List ℝ → ℝ → ℝ
  | [], d => d
  | q::qs,d => quotientLast base qs ((q-d)/base)

theorem quotient_error (base x : ℝ) (qs : List ℝ) (d : ℝ) (h : base ≠ 0) :
    (base+x)*polyValue (quotientCoeffs base qs d) x =
      polyValue qs x-d + x^qs.length * (quotientLast base qs d) := by
  induction qs generalizing d with
  | nil => simp [quotientCoeffs,quotientLast,polyValue]
  | cons q qs ih =>
    let z := (q-d)/base
    have hz : base*z=q-d := by dsimp [z]; field_simp
    have hh := ih z
    change (base+x)*(z+x*polyValue (quotientCoeffs base qs z) x) =
      q+x*polyValue qs x-d+x^(qs.length+1)*quotientLast base qs z
    rw [pow_succ]
    linear_combination x*hh+hz

end ChenTriangle

end PartSieveTaylorPoly

section PartSieveTaylorPanel

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

def taylorWidth : ℚ := 1/4

structure TaylorPanel where
  coeff : List ℚ
  err : ℚ
deriving Inhabited

def panelPoint (i : ℕ) : ℚ := 1 + (i:ℚ)/4

def TaylorPanel.covers (p : TaylorPanel) (f : ℝ → ℝ) (i : ℕ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) (1/4), |f ((panelPoint i:ℝ)+x) -
    polyValue (p.coeff.map (fun t : ℚ => (t:ℝ))) x| ≤ (p.err:ℝ)

noncomputable def scaledF (s : ℝ) := s*buchstabF 2 s
noncomputable def scaledf (s : ℝ) := s*buchstabf 2 s

theorem scaled_delay {a b : ℝ} (ha : 2≤a) (hab : a≤b) :
    scaledF b-scaledF a = ∫ t in (a-1)..(b-1), scaledf t/t ∧
    scaledf b-scaledf a = ∫ t in (a-1)..(b-1), scaledF t/t := by
  have hF := buchstabF_integral_eq 2 ha hab
  have hf := buchstabf_integral_eq 2 ha hab
  rw [intervalIntegral.integral_comp_sub_right] at hF hf
  have hq {f : ℝ → ℝ} :
      (∫ t in (a-1)..(b-1), t*f t/t) = ∫ t in (a-1)..(b-1), f t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (sub_le_sub_right hab 1)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    field_simp
  exact ⟨by simpa [scaledF,scaledf,hq] using hF,by simpa [scaledF,scaledf,hq] using hf⟩

private theorem polyValue_map_rat (L : List ℚ) (x : ℚ) :
    polyValue (L.map (fun t : ℚ => (t:ℝ))) (x:ℝ) =
      ((polyValue L x:ℚ):ℝ) := by
  induction L with
  | nil => simp [polyValue]
  | cons h t ih => simp only [List.map_cons,polyValue_cons,Rat.cast_add,Rat.cast_mul,ih]

theorem TaylorPanel.at_rat {p : TaylorPanel} {f : ℝ → ℝ} {i : ℕ}
    (h : p.covers f i) {x : ℚ} (hx : 0≤x) (hx' : x≤1/4) :
    |f (((panelPoint i+x:ℚ):ℝ)) - ((polyValue p.coeff x:ℚ):ℝ)| ≤ (p.err:ℝ) := by
  rw [Rat.cast_add,← polyValue_map_rat]
  have hx'' : (x:ℝ) ≤ (((1/4:ℚ):ℝ)) := by exact_mod_cast hx'
  exact h (x:ℝ) ⟨by exact_mod_cast hx,by simpa using hx''⟩

end ChenTriangle

end PartSieveTaylorPanel

section PartSieveTaylorStep

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

/-- An exact quotient polynomial and a bounded signed remainder give a
whole continued delay panel using only arithmetic enclosure constants. -/
theorem taylor_step {a A eStart ePrev r : ℝ}
    {prev : ℝ → ℝ} {value : ℝ → ℝ}
    (coeff divs : List ℝ) (ha : 0<a)
    (heStart : |value 0-A|≤eStart)
    (hePrev : ∀ x∈Icc (0:ℝ) (1/4), |prev (a+x)-polyValue coeff x|≤ePrev)
    (hq : ∀ x, polyValue coeff x = (a+x)*polyValue divs x+r*x^divs.length)
    (hi : ∀ x∈Icc (0:ℝ) (1/4), IntervalIntegrable (fun t => prev (a+t)/(a+t)) volume 0 x)
    (hv : ∀ x∈Icc (0:ℝ) (1/4), value x-value 0 =
      ∫ t in (0:ℝ)..x, prev (a+t)/(a+t))
    {x : ℝ} (hx : x∈Icc (0:ℝ) (1/4)) :
    |value x-(A+x*polyValue (antiderivCoeffs 1 divs) x)| ≤
      eStart+ePrev*x/a+|r| *x^(divs.length+1)/((divs.length+1:ℕ)*a) := by
  have hpa : IntervalIntegrable (fun t => polyValue divs t) volume 0 x := by
    have hc {a : List ℝ} : Continuous (fun t => polyValue a t) := by
      induction a with
      | nil => exact continuous_const
      | cons d ds ih =>
        simp only [polyValue_cons]
        exact continuous_const.add (continuous_id.mul ih)
    exact hc.intervalIntegrable _ _
  have hdiff := (hi x hx).sub hpa
  have hq' (t : ℝ) (ht : t∈Icc (0:ℝ) x) :
      |prev (a+t)/(a+t)-polyValue divs t| ≤ ePrev/a + |r| *t^divs.length/a := by
    have ht' : t∈Icc (0:ℝ) (1/4) := ⟨ht.1,ht.2.trans hx.2⟩
    have hpos : 0<a+t := add_pos_of_pos_of_nonneg ha ht.1
    have hdiv : prev (a+t)/(a+t)-polyValue divs t =
      (prev (a+t)-polyValue coeff t+r*t^divs.length)/(a+t) := by
      rw [hq t]
      field_simp
      ring
    have he : 0≤ePrev := (abs_nonneg _).trans (hePrev t ht')
    rw [hdiv,abs_div,abs_of_pos hpos]
    have hs := (abs_add_le (prev (a+t)-polyValue coeff t) (r*t^divs.length)).trans
      (add_le_add (hePrev t ht') (by rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]))
    calc
      _ ≤ (ePrev+|r| *t^divs.length)/(a+t) := div_le_div_of_nonneg_right hs hpos.le
      _ ≤ (ePrev+|r| *t^divs.length)/a :=
        div_le_div_of_nonneg_left (add_nonneg he (mul_nonneg (abs_nonneg _)
          (pow_nonneg ht.1 _))) ha (by linarith [ht.1])
      _ = _ := add_div _ _ _
  have hmono : (∫ t in (0:ℝ)..x, |prev (a+t)/(a+t)-polyValue divs t|) ≤
      ∫ t in (0:ℝ)..x, ePrev/a+|r| *t^divs.length/a := by
    apply intervalIntegral.integral_mono_on hx.1 hdiff.abs _ hq'
    apply Continuous.intervalIntegrable
    fun_prop
  have hpow : (∫ t in (0:ℝ)..x, ePrev/a+|r| *t^divs.length/a) =
      ePrev*x/a+|r| *x^(divs.length+1)/((divs.length+1:ℕ)*a) := by
    have hi' : IntervalIntegrable (fun t => |r| *t^divs.length/a) volume 0 x := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_add intervalIntegrable_const hi',
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul,integral_pow]
    push_cast
    simp only [sub_zero]
    have hn : ((divs.length:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring
  have hh : |∫ t in (0:ℝ)..x, prev (a+t)/(a+t)-polyValue divs t| ≤
      ePrev*x/a+|r| *x^(divs.length+1)/((divs.length+1:ℕ)*a) := by
    have hh' := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t =>
      prev (a+t)/(a+t)-polyValue divs t) hx.1
    exact hh'.trans (hpow ▸ hmono)
  rw [intervalIntegral.integral_sub (hi x hx) hpa, ← hv x hx, polyIntegral] at hh
  have h := (abs_add_le (value 0-A)
    (value x-value 0-x*polyValue (antiderivCoeffs 1 divs) x)).trans (add_le_add heStart hh)
  convert h using 1
  · congr 1
    ring
  · ring

end ChenTriangle

end PartSieveTaylorStep

section PartSieveTaylorRounded

open MeasureTheory intervalIntegral Set

namespace ChenTriangle

def ratTranslate (L : List ℚ) : List ℝ := L.map (fun t => (t:ℝ))

def hornerError (L M : List ℚ) (x : ℚ) : ℚ :=
  polyValue ((L.zip M).map (fun p => |p.1-p.2|)) x

theorem hornerError_bound (L M : List ℚ) (h : L.length=M.length) {x b : ℝ}
    {r : ℚ} (hx : 0≤x) (hxb : x≤b) (hb : b=(r:ℝ)) :
    |polyValue (ratTranslate L) x-polyValue (ratTranslate M) x| ≤
      (hornerError L M r:ℝ) := by
  subst b
  induction L generalizing M with
  | nil =>
    have hm : M=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [hm,ratTranslate,polyValue,hornerError]
  | cons a as ih =>
    cases M with
    | nil => simp at h
    | cons c cs =>
      have hl : as.length=cs.length := by simpa using h
      have hi := ih cs hl
      unfold hornerError at hi ⊢
      simp only [List.zip_cons_cons,List.map_cons,polyValue_cons,
        Rat.cast_add,Rat.cast_abs,Rat.cast_sub,Rat.cast_mul]
      change |((a:ℝ)+x*polyValue (ratTranslate as) x)-
        ((c:ℝ)+x*polyValue (ratTranslate cs) x)| ≤
          |(a:ℝ)-c|+(r:ℝ)*(hornerError as cs r:ℝ)
      have hh : (((a:ℝ)+x*polyValue (ratTranslate as) x)-
        ((c:ℝ)+x*polyValue (ratTranslate cs) x)) =
          ((a:ℝ)-c) + x*(polyValue (ratTranslate as) x-polyValue (ratTranslate cs) x) := by ring
      rw [hh]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hx]
      exact add_le_add_right ((mul_le_mul_of_nonneg_left hi hx).trans
        (mul_le_mul_of_nonneg_right hxb ((abs_nonneg _).trans hi))) _

def ratQuotient (base : ℚ) : List ℚ → ℚ → List ℚ
  | [], _ => []
  | q::qs,d => let z := (q-d)/base; z::ratQuotient base qs z

def ratQuotientLast (base : ℚ) : List ℚ → ℚ → ℚ
  | [], d => d
  | q::qs,d => ratQuotientLast base qs ((q-d)/base)

theorem ratQuotient_eq (base : ℚ) (q : List ℚ) (d : ℚ) :
    ratTranslate (ratQuotient base q d) = quotientCoeffs (base:ℝ) (ratTranslate q) (d:ℝ) := by
  induction q generalizing d with
  | nil => rfl
  | cons q qs ih =>
    let z := (q-d)/base
    change (z:ℝ)::ratTranslate (ratQuotient base qs z) =
      ((q:ℝ)-(d:ℝ))/(base:ℝ)::quotientCoeffs (base:ℝ) (ratTranslate qs)
        (((q:ℝ)-(d:ℝ))/(base:ℝ))
    have hz : (z:ℝ)=((q:ℝ)-(d:ℝ))/(base:ℝ) := by simp [z]
    rw [ih z,hz]

theorem ratQuotientLast_eq (base : ℚ) (q : List ℚ) (d : ℚ) :
    (ratQuotientLast base q d:ℝ) = quotientLast (base:ℝ) (ratTranslate q) (d:ℝ) := by
  induction q generalizing d with
  | nil => rfl
  | cons q qs ih =>
    let z := (q-d)/base
    change (ratQuotientLast base qs z:ℝ) =
      quotientLast (base:ℝ) (ratTranslate qs) (((q:ℝ)-(d:ℝ))/(base:ℝ))
    have hz : (z:ℝ)=((q:ℝ)-(d:ℝ))/(base:ℝ) := by simp [z]
    rw [ih z,hz]

def ratAntideriv (n : ℕ) (a : List ℚ) : List ℚ :=
  (a.zipIdx n).map (fun a => a.1/(a.2:ℚ))

theorem ratAntideriv_eq (n : ℕ) (a : List ℚ) :
    ratTranslate (ratAntideriv n a) = antiderivCoeffs n (ratTranslate a) := by
  induction a generalizing n with
  | nil => rfl
  | cons a tail ih =>
    change ((a/(n:ℚ):ℚ):ℝ)::ratTranslate (ratAntideriv (n+1) tail) =
      ((a:ℝ)/(n:ℝ))::antiderivCoeffs (n+1) (ratTranslate tail)
    rw [Rat.cast_div,Rat.cast_natCast,ih]

theorem rpoly_cons (P : List ℚ) (c : ℚ) (x : ℝ) :
    polyValue (ratTranslate (c::P)) x=(c:ℝ)+x*polyValue (ratTranslate P) x := rfl

end ChenTriangle

end PartSieveTaylorRounded

section PartSieveTaylorCompare

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

theorem scaledF_cont :
    ContinuousOn scaledF (Ioi 0) :=
  continuousOn_id.mul (buchstabF_continuousOn 2)

theorem scaledf_cont :
    ContinuousOn scaledf (Ioi 0) :=
  continuousOn_id.mul (buchstabf_continuousOn 2)

theorem scaled_delay_shift (i : ℕ) (hi : 4 ≤ i) {x : ℝ} (hx : 0 ≤ x) :
    scaledF ((panelPoint i:ℝ)+x)-scaledF (panelPoint i:ℝ) =
      (∫ t in (0:ℝ)..x, scaledf ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t)) ∧
    scaledf ((panelPoint i:ℝ)+x)-scaledf (panelPoint i:ℝ) =
      (∫ t in (0:ℝ)..x, scaledF ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t)) := by
  have hp : (panelPoint (i-4):ℝ)=(panelPoint i:ℝ)-1 := by
    unfold panelPoint
    push_cast [Nat.cast_sub hi]
    ring
  have h₂ : 2 ≤ (panelPoint i:ℝ) := by
    unfold panelPoint
    push_cast
    have hcast : (4:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have h := scaled_delay h₂ (show (panelPoint i:ℝ) ≤ (panelPoint i:ℝ)+x by linarith)
  have hshift (J : ℝ → ℝ) :
      (∫ t in (0:ℝ)..x, J ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t)) =
      ∫ t in ((panelPoint i:ℝ)-1)..((panelPoint i:ℝ)+x-1), J t/t := by
    let b := (panelPoint (i-4):ℝ)
    let K (x : ℝ) := J x/x
    change (∫ t in (0:ℝ)..x, K (b+t)) = _
    have ht : b=(panelPoint i:ℝ)-1 := hp
    rw [intervalIntegral.integral_comp_add_left]
    rw [ht]
    simp only [add_zero]
    congr 1
    ring
  exact ⟨h.1.trans (hshift scaledf).symm,h.2.trans (hshift scaledF).symm⟩

theorem panel_pos (i : ℕ) : 0<(panelPoint i:ℝ) := by
  unfold panelPoint
  push_cast
  positivity

theorem panel_div_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (i : ℕ) {x : ℝ} (hx : 0≤x) :
    IntervalIntegrable (fun t => f ((panelPoint i:ℝ)+t)/((panelPoint i:ℝ)+t)) volume 0 x := by
  have hp (t : ℝ) (ht : t∈Icc 0 x) : 0<(panelPoint i:ℝ)+t := by
    exact add_pos_of_pos_of_nonneg (panel_pos _) ht.1
  have hc : ContinuousOn (fun t : ℝ => (panelPoint i:ℝ)+t) (Icc 0 x) :=
    continuousOn_const.add continuousOn_id
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  exact (hf.comp hc (fun t ht => hp t ht)).div hc (fun t ht => (hp t ht).ne')

theorem panel_succ (i : ℕ) : (panelPoint (i+1):ℝ)=(panelPoint i:ℝ)+(1:ℝ)/4 := by
  unfold panelPoint
  push_cast
  ring

end ChenTriangle

end PartSieveTaylorCompare

section PartSieveTaylorCertificate

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

def quarter : ℚ := 1/4

def polyIncrement (T P : TaylorPanel) (a : ℚ) : List ℚ × ℚ :=
  let d := ratQuotient a P.coeff.dropLast 0
  ((polyValue T.coeff quarter)::ratAntideriv 1 d,
    P.coeff.getLastD 0-ratQuotientLast a P.coeff.dropLast 0)

def TaylorStepCheck (T P N : TaylorPanel) (a : ℚ) : Prop :=
  let (poly,r) := polyIncrement T P a
  N.coeff.length=poly.length ∧
  T.err+P.err*quarter/a+|r| *quarter^(poly.length)/((poly.length:ℚ)*a) +
    hornerError N.coeff poly quarter ≤ N.err

theorem polyValue_dropLast (p : List ℝ) (x : ℝ) :
    polyValue p x = polyValue p.dropLast x+x^(p.dropLast.length)*p.getLastD 0 := by
  induction p with
  | nil => simp [polyValue]
  | cons a t ih =>
    cases t with
    | nil => simp [polyValue]
    | cons b bs =>
      rw [List.dropLast_cons_cons]
      change a+x*polyValue (b::bs) x =
        a+x*polyValue (b::bs).dropLast x +
          x^((b::bs).dropLast.length+1)*(a::b::bs).getLastD 0
      rw [ih,pow_succ]
      simp only [List.getLastD,List.getLast_cons_cons]
      ring

theorem rat_quotient_length (a d : ℚ) (L : List ℚ) :
    (ratQuotient a L d).length=L.length := by
  induction L generalizing d with
  | nil => rfl
  | cons c tail ih => simp [ratQuotient,ih]

theorem translate_dropLast (L : List ℚ) :
    (ratTranslate L).dropLast=ratTranslate L.dropLast := by
  induction L with
  | nil => rfl
  | cons c tail ih =>
    cases tail with
    | nil => rfl
    | cons b bs =>
      change ((c:ℝ)::(b:ℝ)::ratTranslate bs).dropLast =
        ratTranslate ((c::b::bs).dropLast)
      rw [List.dropLast_cons_cons,List.dropLast_cons_cons]
      change (c:ℝ)::(ratTranslate (b::bs)).dropLast =
        (c:ℝ)::ratTranslate (b::bs).dropLast
      rw [ih]

theorem translate_last (L : List ℚ) :
    (ratTranslate L).getLastD 0 = (L.getLastD 0:ℝ) := by
  induction L with
  | nil => simp [ratTranslate]
  | cons c tail ih =>
    cases tail with
    | nil => simp [ratTranslate]
    | cons b bs => simpa [ratTranslate,List.getLastD] using ih

theorem ratTranslate_map (L : List ℚ) : ratTranslate L = L.map (fun t : ℚ => (t:ℝ)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (a:ℝ)::ratTranslate L = (a:ℝ)::L.map (fun t : ℚ => (t:ℝ))
    rw [ih]

set_option maxHeartbeats 2000000 in
theorem TaylorPanel.step {T P N : TaylorPanel} {i : ℕ} (hi : 4 ≤ i)
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (ht : T.covers f (i-1)) (hp : P.covers g (i-4))
    (he : ∀ x : ℝ, 0 ≤ x → f ((panelPoint i:ℝ)+x)-f (panelPoint i:ℝ) =
      ∫ t in (0:ℝ)..x, g ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t))
    (hc : TaylorStepCheck T P N (panelPoint (i-4))) :
    N.covers f i := by
  intro x hx
  let a := panelPoint (i-4)
  let d := ratQuotient a P.coeff.dropLast 0
  let r := P.coeff.getLastD 0-ratQuotientLast a P.coeff.dropLast 0
  let A := polyValue T.coeff quarter
  have hstart : |f (panelPoint i:ℝ)-(A:ℝ)|≤(T.err:ℝ) := by
    have hh := TaylorPanel.at_rat ht (x:=quarter) (by norm_num [quarter]) le_rfl
    have hi' : i-1+1=i := by omega
    have hp := panel_succ (i-1)
    rw [hi'] at hp
    rw [Rat.cast_add] at hh
    change |f ((panelPoint (i-1):ℝ)+(quarter:ℝ))-(A:ℝ)|≤_ at hh
    have hq : (quarter:ℝ)=1/4 := by norm_num [quarter]
    rwa [hq,← hp] at hh
  have hcₐ : 0<(a:ℝ) := panel_pos _
  have hq (x : ℝ) : polyValue (ratTranslate P.coeff) x =
      ((a:ℝ)+x)*polyValue (ratTranslate d) x+(r:ℝ)*x^(ratTranslate d).length := by
    have hh := quotient_error (a:ℝ) x (ratTranslate P.coeff.dropLast) 0 hcₐ.ne'
    have hc := ratQuotient_eq a P.coeff.dropLast 0
    simp only [Rat.cast_zero] at hc
    rw [← hc] at hh
    have hh' := polyValue_dropLast (ratTranslate P.coeff) x
    rw [translate_dropLast,translate_last] at hh'
    have hl : (ratTranslate d).length = (ratTranslate P.coeff.dropLast).length := by
      simp [ratTranslate,d,rat_quotient_length]
    unfold r
    rw [Rat.cast_sub,ratQuotientLast_eq,Rat.cast_zero,hl]
    change ((a:ℝ)+x)*polyValue (ratTranslate d) x = _ at hh
    linear_combination hh' - hh
  have ht0 := taylor_step (A:=(A:ℝ)) (eStart:=(T.err:ℝ)) (ePrev:=(P.err:ℝ))
    (r:=(r:ℝ)) (prev:=g) (value:=fun y => f ((panelPoint i:ℝ)+y))
    (ratTranslate P.coeff) (ratTranslate d) hcₐ
    (by simpa only [add_zero] using hstart) (fun y hy => by
      simpa only [ratTranslate_map] using hp y hy) hq
    (fun y hy => panel_div_integrable hg _ hy.1) (fun y hy => by
      simpa only [add_zero] using he y hy.1) hx
  let c := (A::ratAntideriv 1 d)
  have hc' : N.coeff.length=c.length := hc.1
  have hn : c.length=(ratTranslate d).length+1 := by
    simp [c,ratAntideriv,ratTranslate,add_comm]
  have hb : ((quarter:ℚ):ℝ)=1/4 := by norm_num [quarter]
  have hx' : x≤(quarter:ℝ) := hb.symm ▸ hx.2
  have hcErr := hornerError_bound N.coeff c hc' hx.1 hx' rfl
  have ePrev : 0≤(P.err:ℝ) :=
    (abs_nonneg _).trans (hp 0 (by norm_num))
  have hlinear : (P.err:ℝ)*x/(a:ℝ) ≤ (P.err:ℝ)*(quarter:ℝ)/(a:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' ePrev) hcₐ.le
  have hpw := pow_le_pow_left₀ hx.1 hx' c.length
  have htail : |(r:ℝ)| *x^c.length/((c.length:ℝ)*(a:ℝ)) ≤
      |(r:ℝ)| *(quarter:ℝ)^c.length/((c.length:ℝ)*(a:ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hcₐ.le)
  have htranslate : polyValue (ratTranslate c) x =
      (A:ℝ)+x*polyValue (antiderivCoeffs 1 (ratTranslate d)) x := by
    change (A:ℝ)+x*polyValue (ratTranslate (ratAntideriv 1 d)) x = _
    rw [ratAntideriv_eq]
  have hid : |f ((panelPoint i:ℝ)+x)-polyValue (ratTranslate c) x| ≤
      (T.err:ℝ)+(P.err:ℝ)*x/(a:ℝ) +
      |(r:ℝ)| *x^c.length/((c.length:ℝ)*(a:ℝ)) := by
    rw [htranslate,hn]
    exact ht0
  have hsigned : |polyValue (ratTranslate c) x-polyValue (ratTranslate N.coeff) x| ≤
      (hornerError N.coeff c quarter:ℝ) := by
    rwa [abs_sub_comm]
  have ht := (abs_sub_le (f ((panelPoint i:ℝ)+x)) (polyValue (ratTranslate c) x)
    (polyValue (ratTranslate N.coeff) x)).trans (add_le_add hid hsigned)
  have hc0 : (T.err:ℝ)+(P.err:ℝ)*(quarter:ℝ)/(a:ℝ) +
      |(r:ℝ)| *(quarter:ℝ)^c.length/((c.length:ℝ)*(a:ℝ)) +
      (hornerError N.coeff c quarter:ℝ) ≤ (N.err:ℝ) := by
    have he := hc.2
    change T.err+P.err*quarter/a+|r| *quarter^c.length/((c.length:ℚ)*a) +
      hornerError N.coeff c quarter ≤ N.err at he
    exact_mod_cast he
  simpa only [ratTranslate_map] using ht.trans
    ((add_le_add (add_le_add (add_le_add_right hlinear _) htail) le_rfl).trans hc0)

end ChenTriangle

end PartSieveTaylorCertificate

section PartSieveTaylorTable

open Set BuchstabSwitching

namespace ChenTriangle

def defaultUpPanel (k : ℕ) : TaylorPanel := ⟨2::List.replicate k 0,0⟩
def defaultLowPanel (k : ℕ) : TaylorPanel := ⟨List.replicate (k+1) 0,0⟩

structure TaylorTable where
  degree : ℕ
  up : Array TaylorPanel
  low : Array TaylorPanel

def TaylorTable.upper (T : TaylorTable) (i : ℕ) : TaylorPanel :=
  if i < 4 then defaultUpPanel T.degree else T.up[i-4]?.getD (defaultUpPanel T.degree)

def TaylorTable.lower (T : TaylorTable) (i : ℕ) : TaylorPanel :=
  if i<4 then defaultLowPanel T.degree else T.low[i-4]?.getD (defaultLowPanel T.degree)

def TaylorTable.Check (T : TaylorTable) (i : ℕ) : Prop :=
  TaylorStepCheck (T.upper (i-1)) (T.lower (i-4)) (T.upper i) (panelPoint (i-4)) ∧
  TaylorStepCheck (T.lower (i-1)) (T.upper (i-4)) (T.lower i) (panelPoint (i-4))

instance (T : TaylorTable) (i : ℕ) : Decidable (T.Check i) := by
  unfold TaylorTable.Check TaylorStepCheck
  infer_instance

def TaylorTable.check (T : TaylorTable) (n : ℕ) : Bool :=
  (List.range n).all fun i => if 4 ≤ i then decide (T.Check i) else true

theorem scaledF_seed {i : ℕ} (hi : i<4) (d : ℕ) :
    (defaultUpPanel d).covers scaledF i := by
  intro x hx
  have hi' : (i:ℝ)≤3 := by exact_mod_cast (show i≤3 by omega)
  have hpos : 0<(panelPoint i:ℝ)+x := add_pos_of_pos_of_nonneg (panel_pos _) hx.1
  have hle : (panelPoint i:ℝ)+x≤2 := by
    unfold panelPoint
    push_cast
    linarith [hx.2]
  unfold defaultUpPanel scaledF
  rw [buchstabF_on_zero_three 2 hpos (by linarith)]
  have hz (n : ℕ) : polyValue (List.replicate n (0:ℝ)) x=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,polyValue_cons,ih]
  simp only [List.map_cons,List.map_replicate,Rat.cast_ofNat,Rat.cast_zero,polyValue_cons,hz,
    mul_zero,add_zero]
  rw [mul_div_cancel₀ _ hpos.ne',sub_self,abs_zero]

theorem scaledf_seed {i : ℕ} (hi : i<4) (d : ℕ) :
    (defaultLowPanel d).covers scaledf i := by
  intro x hx
  have hi' : (i:ℝ)≤3 := by exact_mod_cast (show i≤3 by omega)
  have hle : (panelPoint i:ℝ)+x≤2 := by
    unfold panelPoint
    push_cast
    linarith [hx.2]
  unfold defaultLowPanel scaledf
  rw [buchstabf_le_two 2 hle]
  have hz (n : ℕ) : polyValue (List.replicate n (0:ℝ)) x=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,polyValue_cons,ih]
  simp [hz]

theorem TaylorTable.checked {T : TaylorTable} {n : ℕ} (h : T.check n=true)
    {i : ℕ} (hi : i < n) : (T.upper i).covers scaledF i ∧ (T.lower i).covers scaledf i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi₀ : i<4
    · simp only [TaylorTable.upper,TaylorTable.lower,hi₀,ite_true]
      exact ⟨scaledF_seed hi₀ _,scaledf_seed hi₀ _⟩
    · have hi₄ : 4 ≤ i := by omega
      have he := List.all_eq_true.mp h i (List.mem_range.mpr hi)
      simp only [hi₄,ite_true,decide_eq_true_eq] at he
      have h₁ := ih (i-1) (by omega) (by omega)
      have h₄ := ih (i-4) (by omega) (by omega)
      exact ⟨TaylorPanel.step hi₄ scaledf_cont h₁.1 h₄.2
        (fun x hx => (scaled_delay_shift i hi₄ hx).1) he.1,
        TaylorPanel.step hi₄ scaledF_cont h₁.2 h₄.1
        (fun x hx => (scaled_delay_shift i hi₄ hx).2) he.2⟩

end ChenTriangle

end PartSieveTaylorTable

section PartSieveTaylorData

namespace ChenTriangle

def TaylorScale : ℚ := 1000000000000000000
private def panel (c : List ℤ) (e : ℕ) : TaylorPanel :=
  ⟨c.map (fun x => (x:ℚ)/TaylorScale),(e:ℚ)/TaylorScale⟩

def certifiedTaylor : TaylorTable :=
  ⟨16, #[
  panel [2000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] 0,
  panel [2000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] 0,
  panel [2000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] 0,
  panel [2000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] 0,
  panel [2000000000000000000,0,500000000000000000,-333333333333333334,208333333333333333,-133333333333333334,88888888888888888,-61904761904761905,44940476190476190,-33862433862433863,26349206349206349,-21067821067821068,17231842231842231,-14363414363414364,12163233591805020,-10438080438080439,9059516872016872] 1318152,
  panel [2026743760957420136,198349823387946200,311477817024900844,-187104538377748399,100294105385175391,-53864570803617918,29658878075414043,-16846641383226514,9880284347445231,-5974583445904290,3715440568485172,-2368858269286939,1543537179877843,-1024809992519686,691438465234253,-472979617794696,327387329965686] 2109498,
  panel [2093220587412617807,324372086484263396,201792249369813987,-113070525757876323,53674244147115983,-25076992694978350,11870657372948887,-5742158626894907,2845864997498003,-1445401358117328,751564887800006,-399416540406058,216519519020938,-119470523070598,66960396859947,-38048023935454,21880203177532] 2811151,
  panel [2185346659599561703,406993300314606942,133793425916824711,-72014238070126956,30948666218083038,-12880420744643354,5380175854851619,-2279802440394938,983762190555929,-432815073906278,194142894462518,-88722270458571,41261138350362,-19500773040275,9352454789195,-4544875666920,2234744028409] 3448456,
  panel [2294441353917255068,462098120371404630,89650313271432561,-47700069615873903,18869461848412920,-7115189826243446,2670886062845401,-1011126176685988,387917753914365,-151107575233887,59799865162758,-24039731867503,9811540545373,-4062271556697,1704513769380,-724055573490,311038417062] 4032605,
  panel [2414891071161705539,499033979208301770,59977678412398018,-32562689335623272,12016594728677298,-4158498465847440,1422005348490781,-487962533364001,169017246793403,-59239237074670,21031306571781,-7565281054047,2756907626633,-1017359136810,379943417600,-143497197918,54765461068] 4571814,
  panel [2542932577391015185,523594703926466671,39486470867647618,-22759327784313833,7924617858543440,-2542769796238501,800468999104404,-251761115426930,79658646203671,-25432037131092,8204073040058,-2675642867548,882335209898,-294158795285,99112416331,-33734343839,11592513108] 5072507,
  panel [2675972196856547034,539520486227008818,25033632139429127,-16204326154447640,5377938442342904,-1613564053229042,471605066906466,-137155256150054,40010114634147,-11748547740645,3478464175210,-1039274437752,313441952039,-95430969572,29326949964,-9094388698,2844808853] 5539821,
  panel [2812183266987183931,549306144332635649,14670065291753877,-11704270141218239,7209982750243851,-3833971858690746,1908997909518047,-937967381420992,469679597163469,-244596148883260,134038460212060,-77663279956705,47543544276031,-30615580501096,20609795514117,-14409473077504,10400717147033] 5986297,
  panel [2950268637972490579,554832150709019981,8091919317759464,-6400707000336679,3798183095157141,-1884926820546259,851625362964649,-370547384675404,160507749428318,-70664932910168,32043279190061,-15086034657113,7402395162807,-3787220187171,2016269682593,-1113111197824,634589416262] 6415692,
  panel [3089395592970965438,557882975755769045,4464449913251623,-3557600394458127,2074360173505861,-981688067598089,412135689671286,-163419812561198,63431536250673,-24627865138199,9698535978067,-3909344268609,1622147186488,-694954617285,307641416928,-140596681853,66202759378] 6832370,
  panel [3229097013340052956,559560788053284281,2441928544554263,-1987319177359129,1159000376744857,-532579395236613,211329162182130,-77807556717487,27661225191249,-9718372014044,3423989087803,-1221500827423,444118731931,-165256763115,63079167470,-24719801756,9942519987] 7239217,
  panel [3369112833506458302,560472283137748462,1313805534156530,-1104442555453447,655367915811391,-297564270443514,113160715473555,-39220635017121,12964891181025,-4193400509637,1348028148288,-435120936364,142012158535,-47088822602,15912943797,-5490663651,1935910604] 7638324,
  panel [3509298055078976381,560957853443743916,690648605620031,-604419875928987,371142372870082,-169731229799985,62646556949397,-20666371779257,6424518766441,-1936873910979,576037461784,-170856561136,50915953149,-15323409041,4674096326,-1448541932,456770539] 8031231,
  panel [3649572538063289709,561210064997502090,353278482873854,-322292505551362,207952377421472,-98093178421242,35586682853233,-11281660056484,3328295766154,-944233473226,262508315850,-72367120029,19938550942,-5520536219,1542051669,-435761707,124812085] 8419089,
  panel [3789892822964295470,561337546275666506,176088824661439,-165905532880743,113334795593655,-57015508868835,20615660608310,-6337282990488,1788099211014,-481046781445,126034226008,-32576734848,8377589548,-2156040895,557607979,-145359894,38277840] 8802760,
  panel [3930236014517524869,561400564017239945,86340781683070,-82540692769237,58362495220360,-33054171966317,15971616620517,-6950317097555,2850194826585,-1142189652723,460474025033,-191203567591,83298881492,-38563153226,19089648577,-10103517375,5689599073] 9182917,
  panel [4070590461336035868,561431343051162745,41967039297312,-40660765250046,28876320039394,-16192144760915,7604214927757,-3151463126948,1205902903834,-441640246979,159111310814,-57607099129,21317619273,-8169715602,3273127931,-1378361167,611050764] 9560088,
  panel [4210950383380812190,561446230898338004,20158364057432,-19901155639064,14324169536314,-8050772219210,3728442918007,-1495635583680,544102921463,-186368050012,61804557253,-20261977259,6672968819,-2235618357,769409659,-273962086,101378024] 9934697,
  panel [4351312938965922350,561453336165206992,9537267505478,-9621721420817,7066845465598,-4023559356033,1861511986936,-732630669419,256928556034,-83584668713,25985186917,-7887687866,2375433068,-718520177,220400289,-69071972,22238549] 10307089,
  panel [4491676742836032979,561456673589023269,4437999670460,-4575533487113,3443064980629,-2003588631647,937555221665,-366708094718,125439237749,-39217191426,11577195628,-3302328708,925431517,-257968669,72217691,-20456402,5897354] 10677549,
  panel [4632041128816688507,561458215658363136,2032631329178,-2135728375621,1647001353142,-985586288096,472053863362,-185996929858,62758716366,-19045531834,5392558841,-1461202208,385726145,-100490829,26091089,-6802416,1791523] 11046312,
  panel [4772405781975878880,561458917689104248,918698298585,-979553237075,770918717464,-474907443699,235231626733,-94843374359,31941986061,-9497958707,2601386123,-675381899,169502351,-41697231,10157270,-2469230,602693] 11413576,
  panel [4912770556110998023,561459233509514820,410960813098,-443339126739,353632979293,-222696018713,114551655266,-48207280187,16428683611,-4832700457,1290447744,-323360500,77732010,-18199979,4195998,-960347,219568] 11779510,
  panel [5053135384435413714,561459374212584504,182098477083,-198876572430,160249534693,-101859559673,53524675687,-24167441928,9711231302,-3588138813,1255936247,-427756474,145240236,-50277116,18113025,-6912412,2830312] 12144258,
  panel [5193500236800498814,561459436275229334,79818939378,-88401214374,72158555052,-46294038585,24382358213,-10920325600,4296100469,-1531302963,508961634,-161794381,50280569,-15569857,4886386,-1577858,531028] 12507942,
  panel [5333865099718727579,561459463341308556,34575066651,-38843061708,32186884448,-20938867790,11134548820,-4994561590,1945702810,-677776461,217189775,-65669971,19142305,-5476850,1561791,-449820,132372] 12870670,
  panel [5474229967215796296,561459475006056316,14803089296,-16852327325,14179111721,-9376639307,5061807888,-2292775895,893367660,-307454207,96090700,-27994651,7772428,-2093964,555590,-147000,39197] 13232534,
  panel [5614594836676524519,561459479976984684,6270973302,-7222075525,6160760756,-4141996074,2277060794,-1048491619,412430451,-141659210,43616361,-12369336,3307525,-849827,213008,-52729,13022] 13593615,
  panel [5754959706970379864,561459482074215129,2631969950,-3061888735,2641969437,-1801913154,1008890358,-474286017,189943617,-65781771,20146932,-5612181,1458379,-360811,86359,-20252,4700] 13953984,
  panel [5895324577614370297,561459482951210785,1095297753,-1286507508,1120811000,-772865276,439242111,-210873626,86551603,-30553852,9403212,-2595618,660763,-158664,36567,-8199,1807] 14313704,
  panel [6035689448404246418,561459483314846870,451903811,-536134974,471538679,-328028925,188253119,-91779960,38662290,-14077421,4403942,-1215887,305597,-71727,16029,-3462,730] 14672830,
  panel [6176054319254387520,561459483464301117,184759464,-221478235,196840620,-138249552,79946720,-39230179,16750749,-6369447,2205989,-711414,218234,-64999,19174,-5715,1755] 15031411,
  panel [6316419190129200924,561459483525164808,74846272,-90623769,81421529,-57825095,33779655,-16695679,7142122,-2699766,920440,-288909,85177,-24038,6608,-1799,492] 15389492,
  panel [6456784061014022932,561459483549727981,30056700,-36728095,33340820,-23950505,14159158,-7075468,3050256,-1155106,391267,-120817,34668,-9417,2461,-629,159] 15747111,
  panel [6597148931902869510,561459483559558048,11974265,-14753242,13517291,-9813704,5872350,-2972730,1297011,-495230,168000,-51494,14523,-3839,966,-236,56] 16104304,
  panel [6737513802793321382,561459483563462004,4735929,-5878947,5431170,-3979576,2407352,-1234542,546376,-211395,72335,-22189,6203,-1610,394,-93,21] 16461103,
  panel [6877878673684408869,561459483565001624,1860653,-2325475,2165146,-1599280,976182,-506203,227203,-89331,31019,-9599,2682,-689,165,-38,8] 16817536,
  panel [7018243544575746336,561459483565604964,726783,-913230,856938,-637893,392342,-205183,93136,-37197,13160,-4140,1165,-299,70,-16,3] 17173630,
  panel [7158608415467181540,561459483565840214,282886,-356003,336674,-252671,156604,-82472,37712,-15229,5488,-1767,506,-131,30,-7,1] 17529407,
  panel [7298973286358654813,561459483565931807,110369,-137798,131238,-99332,62095,-32957,15162,-6154,2237,-741,226,-66,17,-5,1] 17884890,
  panel [7439338157250142938,561459483565967731,43769,-53025,50755,-38728,24426,-13084,6069,-2479,902,-298,89,-26,6,-2,0] 18240097,
  panel [7579703028141636943,561459483565982213,18182,-20343,19486,-14976,9525,-5150,2412,-994,364,-121,36,-11,2,-1,0] 18595047,
  panel [7720067899033133378,561459483565988464,8360,-7829,7435,-5747,3682,-2009,950,-396,146,-49,14,-5,1,-1,0] 18949756,
  panel [7860432769924630918,561459483565991547,4560,-3064,2824,-2191,1412,-777,370,-156,58,-20,5,-2,0,-1,0] 19304238,
  panel [8000797640816129051,561459483565993394,3049,-1255,1071,-831,538,-298,143,-61,23,-8,2,-1,0,-1,0] 19658508,
  panel [8141162511707627573,561459483565994736,2406,-568,408,-313,203,-114,54,-24,8,-4,0,-1,0,-1,0] 20012579,
  panel [8281527382599126399,561459483565995853,2094,-305,158,-118,76,-44,20,-9,3,-2,0,-1,0,-1,0] 20366462
  ], #[
  panel [0,2000000000000000000,-1000000000000000000,666666666666666666,-500000000000000000,400000000000000000,-333333333333333334,285714285714285714,-250000000000000000,222222222222222222,-200000000000000000,181818181818181818,-166666666666666667,153846153846153846,-142857142857142858,133333333333333333,-125000000000000000] 6847961,
  panel [446287102622878951,1600000000000000000,-640000000000000000,341333333333333333,-204800000000000000,131072000000000000,-87381333333333334,59918628571428571,-41943040000000000,29826161777777777,-21474836480000000,15618062894545454,-11453246122666667,8457781752123076,-6282923587291429,4691249611844266,-3518437208883200] 7002164,
  panel [810930216210658490,1333333333333333333,-444444444444444445,197530864197530864,-98765432098765433,52674897119341563,-29263831732967536,16722189561695734,-9754610577655846,5780509971944204,-3468305983166523,2102003626161528,-1284557771543157,790497090180404,-489355341540251,304487768069488,-190304855043431] 7009115,
  panel [1119231575865169092,1142857142857142857,-326530612244897960,124392614188532555,-53311120366513953,24370797881834949,-11605141848492834,5684151109465877,-2842075554732939,1443593932562762,-742419736746564,385672590517695,-202018975985460,106559459860462,-56541754211674,30155602246226,-16154786917622] 7009622,
  panel [1386294361114213892,1000000000000000000,-250000000000000000,83333333333333333,-31250000000000000,12500000000000000,-5208333333333334,2232142857142857,-976562500000000,434027777777777,-195312500000000,88778409090909,-40690104166667,18780048076923,-8719308035715,4069010416666,-1907348632813] 7009675,
  panel [1621860432426980754,888888888888888888,-197530864197530865,58527663465935070,-19509221155311691,6936611966333045,-2569115543086314,978710683080500,-380609710086862,150364329910858,-60145731964344,24301305844179,-9900532010592,4061756722293,-1676280552058,695346006779,-289727502825] 7009683,
  panel [1832581463742633349,800000000000000000,-160000000000000000,42666666666666666,-12800000000000000,4096000000000000,-1365333333333334,468114285714285,-163840000000000,58254222222222,-20971520000000,7626007272727,-2796202666667,1032444061538,-383479222858,143165576533,-53687091200] 7009685,
  panel [2023201823351283068,727272727272727272,-132231404958677686,32056098171800651,-8742572228672905,2543293739250299,-770695072500091,240216645974054,-76432569173563,24705476904585,-8085428805138,2672869026491,-890956342164,299062268698,-100982064756,34272700765,-11683875261] 7009686,
  panel [2197224577330542599,666666666666666666,-111111111111111112,80246913580246913,-47839506172839507,26646090534979423,-14809099222679470,8463975439284081,-5048024582489604,3160173068533074,-2076799715974385,1427794045725763,-1021487654744569,756146002276334,-576031247452541,449503801247568,-357929947016542] 7136410,
  panel [2358036640513334923,623613464909975426,-65425175618773728,45366991616661363,-24861962555979423,12291812652867266,-5914032516305347,2863431787834994,-1418871688387365,725854969386124,-384839328319367,211575772074932,-120415173387467,70734183681122,-42733063304930,26455412338528,-16727130824474] 7299308,
  panel [2510473390900960704,598063024975033659,-39098705498681467,26665681939731135,-13790540826933553,6219223283134296,-2674909957649993,1139596617095870,-489976248091643,214783332769242,-96527181515444,44593161115699,-21189078873304,10346999241771,-5183296188034,2657648447474,-1391299118707] 7500149,
  panel [2657913743253100337,582759109226549787,-23435441188259047,16059049626074915,-8012759129890114,3359984146007652,-1319126287763628,506473660245081,-194170602070351,75174133544258,-29583527354790,11878258618434,-4875180339142,2046426716308,-878177530520,384834492737,-171956550967] 7730053,
  panel [2802361415688742314,573610338479313767,-13939027263488643,9794030649867487,-4817635097842273,1907000111989100,-693757932757873,244051202121165,-84983893485443,29660802827719,-10451370017085,3734399212127,-1356627566686,501751372030,-189018560592,72512893627,-28308577780] 7982093,
  panel [2945028730579655563,568209663802754244,-8138315834641468,5980730202484780,-2970875290769272,1124710394906088,-383609821191290,125165185735748,-40121142162184,12810101544859,-4106591787728,1328282875915,-434831229199,144341762479,-48635328556,16640596350,-5780972694] 8251025,
  panel [3086655357486261497,565096128309114485,-4611269375849758,3608074786618306,-1865752896898264,683894642050510,-220823815055225,67473393315420,-20113190795414,5939856112764,-1753127603244,519906041868,-155455728299,46971007683,-14361617384,4447037921,-1394998787] 8532833,
  panel [3227690891085082413,563362567759273059,-2509692792869921,2108983700011857,-1185856697604380,426162746642544,-131381676717255,37891582773232,-10589377251650,2917546962510,-800136219016,219709595509,-60632982252,16858910754,-4730779089,1341162908,-384366215] 8824404,
  panel [3368403384103439670,562436653397436786,-1313050906480114,1153077806980940,-758175178108053,409707338507042,-196083618374199,88157131993235,-38876682634341,17348734627515,-8014695210618,3894280223967,-2008339373673,1102209488616,-642061483616,394648750463,-254115054181] 9123730,
  panel [3508945894069767161,561955931042379157,-678455269843732,599925705234725,-390499243620994,204197335986328,-92251222237394,38234903303102,-15195040661837,5969694703132,-2369374956922,965143355138,-407977961328,180192391190,-83397568336,40429658911,-20470905733] 9429242,
  panel [3649400500839197026,561708289631084625,-347755806846871,312724941026991,-204353418979051,105155412706256,-45680761549375,17823902830325,-6549707553943,2339983771357,-830685801463,297609818060,-108834125262,40953240414,-15939568087,6433883274,-2694374216] 9739806,
  panel [3789810019115147197,561582089276530948,-175765323760580,161939663308720,-107527746403709,55273438690771,-23447727208420,8745727339941,-3022340176024,1001738098539,-325808954799,105645512028,-34544948692,11487065100,-3907933037,1365683825,-491359339] 10054556,
  panel [3930196715123162885,561518805584409717,-87210203888438,82679218996300,-56353342185098,29359376151726,-12343365311171,4457640650966,-1467169157790,457448971172,-138507354170,41410631666,-12369970621,3723741102,-1136874488,353657629,-112453418] 10372821,
  panel [4070572063523132739,561487688812636220,-42386829511385,41355854114282,-29139497530874,15606411615794,-6607021010106,2338027040229,-740651221218,219550729532,-62605287629,17484950371,-4842546870,1341864807,-374487447,105780486,-30352493] 10694072,
  panel [4210941882668281861,561472698163583032,-20202551236996,20188901812710,-14725354268827,8210885984516,-3567887393432,1252615543160,-385576324205,109622330936,-29705145411,7826010768,-2031451776,524449375,-135586573,35284755,-9279164] 11017885,
  panel [4351309059698739860,561465603402117847,-9485713070470,9632604977895,-7214938807942,4213171876308,-1927935018528,681127422634,-205651387944,56515396124,-14662005135,3672111479,-900863718,218666144,-52896305,12821296,-3126661] 11343915,
  panel [4491674993700676037,561462287788217838,-4408840784136,4531355392920,-3433384248143,2059886634655,-1032228693800,452346709863,-180656144047,68181650459,-25083207241,9237741525,-3485937195,1375056349,-575906998,258593776,-124843072] 11671878,
  panel [4632040349270642008,561460753287729085,-2028292176989,2116028673622,-1620994871411,975456538621,-484354654116,207100351772,-79330441196,28207608174,-9593223732,3198038221,-1066500225,361969463,-126850430,46427898,-17886032] 12001538,
  panel [4772405438401122728,561460051117441625,-921347940242,977824886129,-761154343249,463167650914,-230369121640,97345859958,-36284276724,12361142744,-3968244463,1230145477,-375484195,114654145,-35486879,11255341,-3689936] 12332696,
  panel [4912770406302992767,561459734060119012,-412767413679,445711928294,-353511522765,218861717591,-110061676215,46486304962,-17065077487,5640848400,-1733578121,508163848,-144919250,40838352,-11515381,3282714,-954135] 12665184,
  panel [5053135319792862162,561459592854504122,-182454092554,200121160648,-161746780284,102251302544,-52392607175,22355551155,-8174952388,2650539678,-788400607,221150019,-59739364,15791383,-4136221,1084373,-286891] 12998860,
  panel [5193500209186489949,561459530765659212,-79703472490,88567202996,-72770605595,46983849103,-24656677447,10735825593,-3956783470,1271555341,-369570060,100146109,-25886964,6492957,-1600860,391944,-96073] 13333598,
  panel [5333865088036502466,561459503761868103,-34474868463,38731295510,-32227856577,21172473971,-11387643404,5101806506,-1919941470,618320494,-177209920,46775244,-11665781,2800829,-656370,151736,-34892] 13669293,
  panel [5474229962319756991,561459492126971202,-14778140365,16781603574,-14105255357,9372662873,-5134463488,2373198958,-925995328,302687571,-86364442,22380178,-5424214,1255583,-281817,62029,-13506] 14005853,
  panel [5614594834643011177,561459487159490412,-6274828107,7209190122,-6125115078,4105555444,-2266432165,1065448709,-439244207,163273888,-56195598,18362547,-5830968,1839417,-588806,195231,-68340] 14343195,
  panel [5754959706132939292,561459485059513385,-2636988328,3066411388,-2637849961,1788323349,-995237033,468784253,-191916424,70047229,-23370033,7298889,-2180921,635772,-184054,53788,-16113] 14681249,
  panel [5895324577272143806,561459484180918692,-1096821587,1290130169,-1124038217,772274469,-435091933,206693239,-84755451,30687092,-10041688,3039298,-869318,239466,-64586,17305,-4668] 15019952,
  panel [6035689448265249020,561459483817004748,-451843510,536983805,-473417404,329698078,-188463756,90733925,-37537351,13603036,-4409042,1307050,-362156,95607,-24446,6139,-1533] 15359249,
  panel [6176054319198082045,561459483667652451,-184533389,221334669,-197151989,138987374,-80615550,39439344,-16557088,6054301,-1961480,574828,-155771,39821,-9768,2331,-549] 15699091,
  panel [6316419190106268274,561459483606866328,-74763474,90455183,-81298886,57895901,-34006385,16904929,-7227080,2685748,-877596,256522,-68569,17119,-4066,931,-209] 16039434,
  panel [6456784061004457094,561459483582320980,-30052867,36679475,-33251094,23882197,-14163116,7132255,-3104755,1178726,-392023,115354,-30671,7537,-1746,387,-84] 16380239,
  panel [6597148931898622521,561459483572488038,-11983311,14755672,-13497721,9777294,-5843650,2967641,-1308762,507828,-173469,51912,-13853,3376,-769,166,-35] 16721469,
  panel [6737513802791181689,561459483568580683,-4739981,5886043,-5434918,3974187,-2395765,1224952,-543237,213097,-75340,24457,-7428,2149,-604,167,-47] 17063094,
  panel [6877878673683104713,561459483567040082,-1861124,2327956,-2169059,1601738,-975316,503257,-224650,88289,-31062,9947,-2951,824,-221,57,-15] 17405084,
  panel [7018243544574777668,561459483566436776,-726470,913322,-858002,639527,-393452,205215,-92522,36622,-12911,4113,-1204,328,-86,21,-6] 17747414,
  panel [7158608415466352916,561459483566201660,-282707,355735,-336606,252999,-157145,82859,-37796,15124,-5374,1715,-500,134,-34,8,-2] 18090060,
  panel [7298973286357890118,561459483566110115,-110338,137683,-131084,99258,-62165,33099,-15274,6190,-2226,716,-209,55,-14,3,-1] 18433001,
  panel [7439338157249412473,561459483566074193,-43779,53012,-50705,38660,-24389,13090,-6101,2503,-914,297,-88,23,-6,1,-1] 18776218,
  panel [7579703028140928947,561459483566059706,-18190,20350,-19486,14958,-9503,5135,-2412,999,-370,122,-37,9,-3,0,-1] 19119693,
  panel [7720067899032442991,561459483566053454,-8363,7832,-7442,5748,-3679,2001,-946,394,-148,49,-16,4,-2,0,-1] 19463408,
  panel [7860432769923955929,561459483566050370,-4561,3063,-2827,2192,-1415,775,-370,154,-59,19,-7,1,-1,0,-1] 19807351,
  panel [8000797640815468275,561459483566048523,-3049,1254,-1072,830,-540,298,-144,60,-23,7,-3,0,-1,0,-1] 20151505,
  panel [8141162511706980231,561459483566047180,-2407,567,-409,312,-205,113,-56,23,-9,3,-1,0,-1,0,-1] 20495859,
  panel [8281527382598491883,561459483566046063,-2095,304,-159,117,-77,43,-22,9,-4,1,-1,0,-1,0,-1] 20840402
  ]⟩

set_option maxHeartbeats 10000000 in
theorem certifiedTaylor_ok : certifiedTaylor.check 56 = true := by decide +kernel

end ChenTriangle

end PartSieveTaylorData

section PartSieveUTaylor

open BuchstabSwitching

namespace ChenTriangle

def taylorIndex (h : ℚ) : ℕ := (4*(h-1)).floor.toNat

def TaylorPanel.bounds (p : TaylorPanel) (x : ℚ) : RationalBounds :=
  let y := polyValue p.coeff x
  (y-p.err,y+p.err)

theorem TaylorPanel.bounds_sound {p : TaylorPanel} {f : ℝ → ℝ} {i : ℕ}
    (h : p.covers f i) {x : ℚ} (hx : 0≤x) (hx' : x≤1/4) :
    (p.bounds x).Covers (f (((panelPoint i+x:ℚ):ℝ))) := by
  have h' := abs_le.mp (TaylorPanel.at_rat h hx hx')
  unfold RationalBounds.Covers TaylorPanel.bounds
  push_cast at h' ⊢
  exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

theorem taylorIndex_offset {h : ℚ} (hh : 1≤h) :
    0≤h-panelPoint (taylorIndex h) ∧ h-panelPoint (taylorIndex h)≤1/4 := by
  let a := 4*(h-1)
  have ha : 0≤a := by dsimp [a]; linarith
  have h₁ : ((a.floor:ℤ):ℚ) ≤ a := Int.floor_le a
  have h₂ : a < ((a.floor:ℤ):ℚ)+1 := Int.lt_floor_add_one a
  have ha' : 0≤a.floor := Int.floor_nonneg.mpr ha
  have hc : ((taylorIndex h:ℕ):ℚ)=((a.floor:ℤ):ℚ) := by
    unfold taylorIndex
    change (a.floor.toNat:ℚ)=_
    exact_mod_cast Int.toNat_of_nonneg ha'
  unfold panelPoint
  rw [hc]
  dsimp [a] at h₁ h₂
  constructor <;> linarith

def taylorPoint (upper : Bool) (h : ℚ) : RationalBounds :=
  let i := taylorIndex h
  let p := if upper then certifiedTaylor.upper i else certifiedTaylor.lower i
  p.bounds (h-panelPoint i)

theorem taylorPoint_upper {h : ℚ} (hh : 1≤h) (hI : taylorIndex h < 56) :
    (taylorPoint true h).Covers (scaledF (h:ℝ)) := by
  have hc := (TaylorTable.checked certifiedTaylor_ok hI).1
  obtain ⟨ha,hb⟩ := taylorIndex_offset hh
  have he := TaylorPanel.bounds_sound hc ha hb
  rw [show panelPoint (taylorIndex h)+(h-panelPoint (taylorIndex h))=h by ring] at he
  exact he

theorem taylorPoint_lower {h : ℚ} (hh : 1≤h) (hI : taylorIndex h < 56) :
    (taylorPoint false h).Covers (scaledf (h:ℝ)) := by
  have hc := (TaylorTable.checked certifiedTaylor_ok hI).2
  obtain ⟨ha,hb⟩ := taylorIndex_offset hh
  have he := TaylorPanel.bounds_sound hc ha hb
  rw [show panelPoint (taylorIndex h)+(h-panelPoint (taylorIndex h))=h by ring] at he
  exact he

def uTaylorEndpoint (u : ℚ) : RationalBounds × RationalBounds :=
  let h := 1/u-1
  let f := rBoundsMul (1/h) (taylorPoint false h)
  (f,rBoundsSub (rBoundsMul (h+1) f) (taylorPoint true (h+1)))

theorem uTaylorEndpoint_sound {u : ℚ} (hu : 0 < u) (hu' : u≤1/3)
    (hI : taylorIndex (1/u) < 56) :
    (uTaylorEndpoint u).1.Covers (buchstabf 2 (1/(u:ℝ)-1)) ∧
      (uTaylorEndpoint u).2.Covers (marginalG (1/(u:ℝ)-1)) := by
  let h := 1/u-1
  have hh : 2≤h := by
    have h₁ := (le_div_iff₀ hu).mpr (show 3*u≤1 by linarith)
    dsimp [h]; linarith
  have hh' : 0<(h:ℝ) := by exact_mod_cast (show 0<h by linarith)
  have hI' : taylorIndex h < 56 := by
    have he : (4*(h-1):ℚ)≤4*(1/u-1) := by unfold h; linarith
    have hle : taylorIndex h≤taylorIndex (1/u) :=
      Int.toNat_le_toNat (Int.floor_mono he)
    exact hle.trans_lt hI
  have hI'' : taylorIndex (h+1) < 56 := by
    simpa [h] using hI
  have hE : (h:ℝ)=1/(u:ℝ)-1 := by unfold h; push_cast; rfl
  have hL := rBounds_mul (1/h) (taylorPoint_lower (by linarith [hh]) hI')
  have hU := taylorPoint_upper (show 1≤h+1 by linarith) hI''
  have hcat : (↑(1/h):ℝ)*scaledf (h:ℝ) = buchstabf 2 (h:ℝ) := by
    unfold scaledf
    push_cast
    field_simp
  rw [hcat] at hL
  have hB := rBounds_sub (rBounds_mul (h+1) hL) hU
  have hc' : (↑(h+1):ℝ) * buchstabf 2 (h:ℝ) - scaledF (↑(h+1):ℝ) =
      marginalG (h:ℝ) := by
    unfold marginalG scaledF
    push_cast
    ring
  rw [hc'] at hB
  have he : (uTaylorEndpoint u).1 = rBoundsMul (1/h) (taylorPoint false h) := rfl
  have he' : (uTaylorEndpoint u).2 =
      rBoundsSub (rBoundsMul (h+1) (rBoundsMul (1/h) (taylorPoint false h)))
        (taylorPoint true (h+1)) := rfl
  rw [he,he',← hE]
  exact ⟨hL,hB⟩

end ChenTriangle

end PartSieveUTaylor

section PartSieveUMomentDefs

open MeasureTheory intervalIntegral Set Finset

namespace ChenTriangle

def uBaseMoments (a b : ℚ) : RationalBounds × RationalBounds :=
  let (fa,ga) := uTaylorEndpoint a
  let (fb,gb) := uTaylorEndpoint b
  (rBoundsSub ga gb,rBoundsSub fa fb)

def uBoxMoments (stage : ℕ) (a b : ℚ) : RationalBounds × RationalBounds :=
  let (m,f,_) := fourthMomentBounds (if stage=3 then 0 else stage) a b
  if stage=3 then
    let (M,F) := uBaseMoments a b
    (rBoundsSub M m,rBoundsSub F f)
  else (m,f)

def uCrossBound (r : Price.Row) : ℚ :=
  let a := uRowLo r
  let b := uRowHi r
  let w := b-a
  if r.stage=3 then
    ∑ j ∈ Finset.range 8,
      let l := (j:ℚ)/8
      let h := ((j+1:ℕ):ℚ)/8
      let (m,f) := uBoxMoments 3 (a+w*l) (a+w*h)
      let c := 1-l-h
      let d := l*h
      let v := rBoundsAdd (rBoundsMul (c/w) f) (rBoundsMul (d-c*a/w) m)
      max 0 v.1
  else
    let (m,f,q) := fourthMomentBounds r.stage a b
    max 0 (rBoundsMul (1/(w*w))
      (rBoundsSub (rBoundsSub (rBoundsMul (a+b) f) q) (rBoundsMul (a*b) m))).1

def uRowCheck (r : Price.Row) : Prop :=
  let a := uRowLo r
  let b := uRowHi r
  let w := b-a
  let m := uRowMean r
  let W := uRowWeight r
  let q := uRowRatio r
  let (mass,first) := uBoxMoments r.stage a b
  1/14≤a ∧ a<b ∧ b≤1/3 ∧ 0 < W ∧ 0 < m ∧ m < 1 ∧ 0≤q ∧ q≤1 ∧
  r.stage ≤ 3 ∧ FourthRegion a b ∧
  (rBoundsMul (1/w) (rBoundsSub first (rBoundsMul a mass))).2≤W*m ∧
  (rBoundsMul (1/w) (rBoundsSub (rBoundsMul b mass) first)).2≤W*(1-m) ∧
  W*(1-q)*m*(1-m)≤uCrossBound r

instance (r : Price.Row) : Decidable (uRowCheck r) := by
  unfold uRowCheck FourthRegion
  infer_instance

end ChenTriangle

end PartSieveUMomentDefs

section PartSieveUMomentRows

open MeasureTheory intervalIntegral Set Finset

namespace ChenTriangle

theorem uTaylorEndpoint_index {a : ℚ} (ha : 1/14≤a) :
    taylorIndex (1/a) < 56 := by
  have ha' : 0<a := by linarith
  have h₁ : 1/a≤14 := (div_le_iff₀ ha').2 (by linarith)
  have h₂ : (4*(1/a-1):ℚ).floor≤52 := by
    apply Int.floor_le_floor (b:=(52:ℚ))
    linarith
  unfold taylorIndex
  omega

theorem uBaseMoments_sound {a b : ℚ} (ha : 1/14≤a) (hab : a≤b) (hb : b≤1/3) :
    (uBaseMoments a b).1.Covers (∫ u in (a:ℝ)..(b:ℝ), marginalU u) ∧
      (uBaseMoments a b).2.Covers (∫ u in (a:ℝ)..(b:ℝ), u*marginalU u) := by
  have h₁ : 0<a := by linarith
  have h₂ : 0<b := h₁.trans_le hab
  have hA : 0<(a:ℝ) := by exact_mod_cast h₁
  have hB : (a:ℝ)≤b := by exact_mod_cast hab
  have hC : (b:ℝ)≤1/3 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
  have hlo := uTaylorEndpoint_sound h₁ (hab.trans hb) (uTaylorEndpoint_index ha)
  have hhi := uTaylorEndpoint_sound h₂ hb (uTaylorEndpoint_index (ha.trans hab))
  rw [marginal_u_mass hA hB hC,marginal_u_first hA hB hC]
  exact ⟨rBounds_sub hlo.2 hhi.2,rBounds_sub hlo.1 hhi.1⟩

theorem uWeight_integrable {stage : ℕ} {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1/3)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun u => f u*uWeight stage u) volume a b :=
  (hf.continuousOn.mul (uWeight_continuous stage ha hb)).intervalIntegrable_of_Icc hab

theorem uBoxMoments_sound {stage : ℕ} (hs : stage≤3) {a b : ℚ}
    (ha : 1/14≤a) (hab : a≤b) (hb : b≤1/3) (hr : FourthRegion a b) :
    (uBoxMoments stage a b).1.Covers (∫ u in (a:ℝ)..(b:ℝ), uWeight stage u) ∧
      (uBoxMoments stage a b).2.Covers (∫ u in (a:ℝ)..(b:ℝ), u*uWeight stage u) := by
  have h₁ : 0<a := by linarith
  have h₂ : b<1 := by linarith
  by_cases h : stage=3
  · subst stage
    have hA : 0<(a:ℝ) := by exact_mod_cast h₁
    have hB : (a:ℝ)≤b := by exact_mod_cast hab
    have hC : (b:ℝ)≤1/3 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
    obtain ⟨h₀,h₁'⟩ := uBaseMoments_sound ha hab hb
    have hJ := fourthMomentBounds_sound (stage:=0) (by decide) h₁ hab h₂ hr
    have hm : ContinuousOn marginalU (Icc (a:ℝ) (b:ℝ)) := by
      unfold marginalU
      exact marginalZ_continuousOn.mono (fun u hu => ⟨hA.trans_le hu.1,hu.2.trans hC⟩)
    have he (g : ℝ→ℝ) (hg : Continuous g) :
        (∫ u in (a:ℝ)..(b:ℝ), g u*uWeight 3 u) =
          (∫ u in (a:ℝ)..(b:ℝ), g u*marginalU u) -
          (∫ u in (a:ℝ)..(b:ℝ), g u*uWeight 0 u) := by
      have hi : IntervalIntegrable (fun u => g u*marginalU u) volume (a:ℝ) (b:ℝ) :=
        (hg.continuousOn.mul hm).intervalIntegrable_of_Icc hB
      rw [← intervalIntegral.integral_sub hi (uWeight_integrable (stage:=0) hA hB hC hg)]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [uWeight]
      ring
    have he₀ := he (fun _ => 1) continuous_const
    have he₁ := he id continuous_id
    simp only [one_mul,id_eq] at he₀ he₁
    rw [he₀,he₁]
    exact ⟨rBounds_sub h₀ hJ.1,rBounds_sub h₁' hJ.2.1⟩
  · have hS : stage≤2 := by omega
    have q := fourthMomentBounds_sound hS h₁ hab h₂ hr
    simpa only [uBoxMoments,if_neg h] using ⟨q.1,q.2.1⟩

theorem affine_u_integral {stage : ℕ} {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1/3)
    (c d : ℝ) :
    (∫ u in a..b, (c*u+d)*uWeight stage u) =
      c*(∫ u in a..b, u*uWeight stage u) + d*(∫ u in a..b, uWeight stage u) := by
  have h₁ : IntervalIntegrable (fun u => u*uWeight stage u) volume a b :=
    uWeight_integrable (stage:=stage) ha hab hb continuous_id
  have h₀ : IntervalIntegrable (uWeight stage) volume a b := by
    simpa only [one_mul] using uWeight_integrable (stage:=stage) ha hab hb
      (continuous_const (y:=(1:ℝ)))
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,← integral_add (h₁.const_mul _) (h₀.const_mul _)]
  apply intervalIntegral.integral_congr
  intro u hu
  simp only [id_eq]
  ring

theorem quadratic_u_integral {stage : ℕ} {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hb : b≤1/3) (c d e : ℝ) :
    (∫ u in a..b, (c*u+d+e*u^2)*uWeight stage u) =
      c*(∫ u in a..b, u*uWeight stage u) + d*(∫ u in a..b, uWeight stage u) +
      e*(∫ u in a..b, u^2*uWeight stage u) := by
  have h₁ := uWeight_integrable (stage:=stage) ha hab hb
    (f:=fun u => c*u+d) (by fun_prop)
  have h₂ := uWeight_integrable (stage:=stage) ha hab hb (f:=fun u => u^2) (by fun_prop)
  rw [← affine_u_integral ha hab hb,← intervalIntegral.integral_const_mul,
    ← integral_add h₁ (h₂.const_mul _)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  ring

theorem FourthRegion.subinterval {a b l h : ℚ} (H : FourthRegion a b)
    (hl : a≤l) (hh : h≤b) : FourthRegion l h := by
  rcases H with h₀|⟨h₁,h₂⟩|h₃
  · exact Or.inl (hh.trans h₀)
  · exact Or.inr (Or.inl ⟨h₁.trans hl,hh.trans h₂⟩)
  · exact Or.inr (Or.inr (h₃.trans hl))

theorem uCross_secant {a b l h : ℚ} (ha : 1/14≤a) (hab : a<b) (hb : b≤1/3)
    (hr : FourthRegion a b) (hl : 0≤l) (hlh : l≤h) (hh : h≤1) :
    let w := b-a
    let A := a+w*l
    let B := a+w*h
    let (m,f) := uBoxMoments 3 A B
    let c := 1-l-h
    let d := l*h
    let v := rBoundsAdd (rBoundsMul (c/w) f) (rBoundsMul (d-c*a/w) m)
    (max 0 v.1:ℝ) ≤ ∫ u in (A:ℝ)..(B:ℝ),
      ((u-(a:ℝ))/((b:ℝ)-a))*(1-(u-(a:ℝ))/((b:ℝ)-a))*uWeight 3 u := by
  let w := b-a
  let A := a+w*l
  let B := a+w*h
  let c := 1-l-h
  let d := l*h
  have hw : 0<w := sub_pos.mpr hab
  have hA : a≤A := by dsimp [A]; linarith [mul_nonneg hw.le hl]
  have hAB : A≤B := add_le_add_right (mul_le_mul_of_nonneg_left hlh hw.le) a
  have hB : B≤b := by
    have h := mul_le_mul_of_nonneg_left hh hw.le
    dsimp [B,w] at h ⊢
    linarith
  have ho : 0<(A:ℝ) := by exact_mod_cast (show 0<A by linarith)
  have ho' : (A:ℝ)≤B := by exact_mod_cast hAB
  have ho'' : (B:ℝ)≤1/3 := by
    simpa using (Rat.cast_le (K:=ℝ)).2 (hB.trans hb)
  have hw' : 0<(w:ℝ) := by exact_mod_cast hw
  obtain ⟨hm,hf⟩ := uBoxMoments_sound (stage:=3) (by decide)
    (ha.trans hA) hAB (hB.trans hb) (hr.subinterval hA hB)
  have hi := rBounds_add (rBounds_mul (c/w) hf) (rBounds_mul (d-c*a/w) hm)
  have h₀ (u : ℝ) (hu : u ∈ Icc (A:ℝ) (B:ℝ)) :
      (l:ℝ) ≤ (u-(a:ℝ))/(w:ℝ) ∧ (u-(a:ℝ))/(w:ℝ) ≤ (h:ℝ) := by
    constructor
    · apply (le_div_iff₀ hw').2
      have hA' := hu.1
      simp only [A,Rat.cast_add,Rat.cast_mul] at hA'
      linarith
    · apply (div_le_iff₀ hw').2
      have hB' := hu.2
      simp only [B,Rat.cast_add,Rat.cast_mul] at hB'
      linarith
  have hf₀ : Continuous (fun u : ℝ => ((c/w:ℚ):ℝ)*u+((d-c*a/w:ℚ):ℝ)) := by fun_prop
  have hf₁ : Continuous (fun u : ℝ => ((u-(a:ℝ))/(w:ℝ))*(1-(u-(a:ℝ))/(w:ℝ))) := by
    fun_prop
  have hi₀ := uWeight_integrable (stage:=3) ho ho' ho'' hf₀
  have hi₁ := uWeight_integrable (stage:=3) ho ho' ho'' hf₁
  have hm₁ := intervalIntegral.integral_mono_on ho' hi₀ hi₁ (fun u hu => by
    obtain ⟨h₁,h₂⟩ := h₀ u hu
    let x := (u-(a:ℝ))/(w:ℝ)
    apply mul_le_mul_of_nonneg_right _ (uWeight_nonneg 3 (ho.trans_le hu.1) (hu.2.trans ho''))
    have hp := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    change 0≤(x-(l:ℝ))*((h:ℝ)-x) at hp
    have he : ((↑(c/w):ℝ)*u+↑(d-c*a/w)) = (c:ℝ)*x+d := by
      dsimp [x]
      push_cast
      field_simp
      ring
    rw [he]
    change (c:ℝ)*x+d ≤ x*(1-x)
    simp only [c,d,Rat.cast_sub,Rat.cast_mul,Rat.cast_one] 
    nlinarith only [hp])
  rw [affine_u_integral ho ho' ho''] at hm₁
  have hm₂ := intervalIntegral.integral_nonneg (μ:=volume) ho' fun u hu => by
    obtain ⟨h₁,h₂⟩ := h₀ u hu
    have hL : 0 ≤ (l:ℝ) := by exact_mod_cast hl
    have hH : (h:ℝ)≤1 := by exact_mod_cast hh
    change 0≤((u-(a:ℝ))/(w:ℝ))*(1-(u-(a:ℝ))/(w:ℝ))*uWeight 3 u
    exact mul_nonneg (mul_nonneg (hL.trans h₁) (sub_nonneg.mpr (h₂.trans hH)))
      (uWeight_nonneg 3 (ho.trans_le hu.1) (hu.2.trans ho''))
  have he : (w:ℝ)=(b:ℝ)-a := Rat.cast_sub ..
  simp only [Rat.cast_max,Rat.cast_zero]
  rw [← he]
  exact max_le hm₂ (hi.1.trans hm₁)

set_option maxHeartbeats 1000000 in
theorem uCrossBound_sound (r : Price.Row) (ha : 1/14≤uRowLo r) (hab : uRowLo r<uRowHi r)
    (hb : uRowHi r≤1/3) (hs : r.stage≤3) (hr : FourthRegion (uRowLo r) (uRowHi r)) :
    (uCrossBound r:ℝ) ≤ ∫ u in (uRowLo r:ℝ)..(uRowHi r:ℝ),
      uNorm r u*(1-uNorm r u)*uWeight r.stage u := by
  let a := uRowLo r
  let b := uRowHi r
  let w := b-a
  have h₀ : 0<a := by linarith
  have hA : 0<(a:ℝ) := by exact_mod_cast h₀
  have hAB : (a:ℝ)<b := by exact_mod_cast hab
  have hB : (b:ℝ)≤1/3 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
  have hW : (w:ℝ)=(b:ℝ)-a := Rat.cast_sub ..
  have hw : 0<w := sub_pos.mpr hab
  have hz : 0<(w:ℝ) := by exact_mod_cast hw
  have hf (u : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) : 0≤uNorm r u ∧ uNorm r u≤1 := by
    change 0≤(u-(a:ℝ))/((b:ℝ)-a) ∧ (u-(a:ℝ))/((b:ℝ)-a)≤1
    exact ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hAB.le),
      (div_le_one (sub_pos.mpr hAB)).2 (by linarith [hu.2])⟩
  by_cases h : r.stage=3
  · let cut := fun j : ℕ => a+w*((j:ℚ)/8)
    have hcut₀ : cut 0=a := by simp [cut]
    have hcut₈ : cut 8=b := by simp [cut,w]
    have hc (j : ℕ) (hj : j<8) :
        a≤cut j ∧ cut j≤cut (j+1) ∧ cut (j+1)≤b := by
      have hj' : ((j+1:ℕ):ℚ)≤8 := by exact_mod_cast (show j+1≤8 by omega)
      have hj'' : (j:ℚ)≤((j+1:ℕ):ℚ) := by push_cast; linarith
      refine ⟨by dsimp [cut]; linarith [mul_nonneg hw.le (by positivity : 0≤(j:ℚ)/8)],
        ?_,?_⟩
      · exact add_le_add_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hj'' (by norm_num)) hw.le) a
      ·
        have hh : ((j+1:ℕ):ℚ)/8≤1 := by linarith
        have hm := mul_le_mul_of_nonneg_left hh hw.le
        dsimp [cut,w] at hm ⊢
        linarith
    have hi (j : ℕ) (hj : j<8) : IntervalIntegrable
        (fun u => uNorm r u*(1-uNorm r u)*uWeight 3 u) volume (cut j:ℝ) (cut (j+1):ℝ) :=
      uWeight_integrable (by exact_mod_cast (h₀.trans_le (hc j hj).1))
        (by exact_mod_cast (hc j hj).2.1)
        (by simpa using (Rat.cast_le (K:=ℝ)).2 ((hc j hj).2.2.trans hb))
        (f:=fun u => uNorm r u*(1-uNorm r u)) (by unfold uNorm; fun_prop)
    have he := sum_integral_adjacent_intervals hi
    simp only [hcut₀,hcut₈] at he
    rw [uCrossBound,if_pos h,Rat.cast_sum,h,← he]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact uCross_secant ha hab hb hr (by positivity) (by push_cast; linarith)
      (by
        have hh : ((j+1:ℕ):ℚ)≤8 := by exact_mod_cast (show j+1≤8 by omega)
        linarith)
  · have hS : r.stage≤2 := by omega
    have hi := fourthMomentBounds_sound hS h₀ hab.le (by linarith : b<1) hr
    have h₁ := rBounds_mul (1/(w*w))
      (rBounds_sub (rBounds_sub (rBounds_mul (a+b) hi.2.1) hi.2.2) (rBounds_mul (a*b) hi.1))
    have hE : (∫ u in (a:ℝ)..(b:ℝ), uNorm r u*(1-uNorm r u)*uWeight r.stage u) =
      (1/((w:ℝ)*(w:ℝ)))*(((a:ℝ)+b)*(∫ u in (a:ℝ)..(b:ℝ), u*uWeight r.stage u) -
        (∫ u in (a:ℝ)..(b:ℝ), u^2*uWeight r.stage u) -
        (a:ℝ)*(b:ℝ)*(∫ u in (a:ℝ)..(b:ℝ), uWeight r.stage u)) := by
      have he := quadratic_u_integral (stage:=r.stage) hA hAB.le hB ((a:ℝ)+b) (-((a:ℝ)*b)) (-1)
      have he' : (∫ u in (a:ℝ)..(b:ℝ), (((a:ℝ)+b)*u+(-((a:ℝ)*b))+(-1)*u^2)*uWeight r.stage u) =
          ((a:ℝ)+b)*(∫ u in (a:ℝ)..(b:ℝ), u*uWeight r.stage u) -
          (∫ u in (a:ℝ)..(b:ℝ), u^2*uWeight r.stage u) -
          (a:ℝ)*(b:ℝ)*(∫ u in (a:ℝ)..(b:ℝ), uWeight r.stage u) := by linarith only [he]
      rw [← he',← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      change ((u-(a:ℝ))/((b:ℝ)-a))*(1-(u-(a:ℝ))/((b:ℝ)-a))*_ = _
      rw [← hW]
      have hw₀ := hz.ne'
      field_simp
      rw [hW]
      ring
    have hp := intervalIntegral.integral_nonneg (μ:=volume) hAB.le fun u hu =>
      mul_nonneg (mul_nonneg (hf u hu).1 (sub_nonneg.mpr (hf u hu).2))
        (uWeight_nonneg r.stage (hA.trans_le hu.1) (hu.2.trans hB))
    rw [uCrossBound,if_neg h,Rat.cast_max,Rat.cast_zero]
    apply max_le hp
    rw [hE]
    have h₂ := h₁.1
    push_cast at h₂
    exact h₂

set_option maxHeartbeats 1000000 in
theorem uRowCheck_sound (r : Price.Row) (hc : uRowCheck r) : uRowBounds r := by
  let a := uRowLo r
  let b := uRowHi r
  let w := b-a
  let m := uRowMean r
  let W := uRowWeight r
  let q := uRowRatio r
  obtain ⟨ha,hab,hb,hW,hm,hm',hq,_,hs,hr,hf,hg,hh⟩ := hc
  have h₀ : 0<a := by linarith
  have hA : 0<(a:ℝ) := by exact_mod_cast h₀
  have hAB : (a:ℝ)<b := by exact_mod_cast hab
  have hB : (b:ℝ)≤1/3 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
  have hw : (w:ℝ)=(b:ℝ)-a := Rat.cast_sub ..
  have hw₀ : 0<(w:ℝ) := by linarith
  obtain ⟨hM,hF⟩ := uBoxMoments_sound hs ha hab.le hb hr
  have hfi := rBounds_mul (1/w) (rBounds_sub hF (rBounds_mul a hM))
  have hgi := rBounds_mul (1/w) (rBounds_sub (rBounds_mul b hM) hF)
  have hfeq : (∫ u in (a:ℝ)..(b:ℝ), uNorm r u*uWeight r.stage u) =
      (1/(w:ℝ))*((∫ u in (a:ℝ)..(b:ℝ), u*uWeight r.stage u) -
        (a:ℝ)*(∫ u in (a:ℝ)..(b:ℝ), uWeight r.stage u)) := by
    have h := affine_u_integral (stage:=r.stage) hA hAB.le hB (1/(w:ℝ)) (-(a:ℝ)/w)
    have he : (∫ u in (a:ℝ)..(b:ℝ), uNorm r u*uWeight r.stage u) =
        ∫ u in (a:ℝ)..(b:ℝ), ((1/(w:ℝ))*u+(-(a:ℝ)/w))*uWeight r.stage u := by
      apply intervalIntegral.integral_congr
      intro u _
      change ((u-(a:ℝ))/((b:ℝ)-a))*_ = _
      rw [← hw]
      ring
    rw [he,h]
    ring
  have hgeq : (∫ u in (a:ℝ)..(b:ℝ), (1-uNorm r u)*uWeight r.stage u) =
      (1/(w:ℝ))*((b:ℝ)*(∫ u in (a:ℝ)..(b:ℝ), uWeight r.stage u) -
        (∫ u in (a:ℝ)..(b:ℝ), u*uWeight r.stage u)) := by
    have h := affine_u_integral (stage:=r.stage) hA hAB.le hB (-1/(w:ℝ)) ((b:ℝ)/w)
    have he : (∫ u in (a:ℝ)..(b:ℝ), (1-uNorm r u)*uWeight r.stage u) =
        ∫ u in (a:ℝ)..(b:ℝ), ((-1/(w:ℝ))*u+((b:ℝ)/w))*uWeight r.stage u := by
      apply intervalIntegral.integral_congr
      intro u _
      change (1-(u-(a:ℝ))/((b:ℝ)-a))*_ = _
      rw [← hw]
      have hh := hw₀.ne'
      field_simp
      rw [hw]
      ring
    rw [he,h]
    ring
  have hfu := hfi.2.trans ((Rat.cast_le (K:=ℝ)).2 hf)
  have hgu := hgi.2.trans ((Rat.cast_le (K:=ℝ)).2 hg)
  have hhu := ((Rat.cast_le (K:=ℝ)).2 hh).trans (uCrossBound_sound r ha hab hb hs hr)
  have hq' : 0≤(q:ℝ) := by exact_mod_cast hq
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast hm
  have hm₁ : (m:ℝ)<1 := by exact_mod_cast hm'
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  refine ⟨hA,hAB,hB,hW',hm₀,hm₁,hq',?_,?_,?_⟩
  · rw [hfeq]
    push_cast at hfu
    exact hfu
  · rw [hgeq]
    push_cast at hgu
    exact hgu
  · push_cast at hhu
    exact hhu

end ChenTriangle

end PartSieveUMomentRows

section PartSieveUMomentCheck

namespace ChenTriangle

def uRowsBlock (i : ℕ) : List Price.Row := (uRows.drop (8*i)).take 8

def uRowsBlockOK (i : ℕ) : Bool := (uRowsBlock i).all fun r => decide (uRowCheck r)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem uRowsBlocks : uRows = (List.range 20).flatMap uRowsBlock := by rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock0 : uRowsBlockOK 0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock1 : uRowsBlockOK 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock2 : uRowsBlockOK 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock3 : uRowsBlockOK 3 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock4 : uRowsBlockOK 4 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock5 : uRowsBlockOK 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock6 : uRowsBlockOK 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock7 : uRowsBlockOK 7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock8 : uRowsBlockOK 8 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock9 : uRowsBlockOK 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock10 : uRowsBlockOK 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock11 : uRowsBlockOK 11 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock12 : uRowsBlockOK 12 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock13 : uRowsBlockOK 13 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock14 : uRowsBlockOK 14 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock15 : uRowsBlockOK 15 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock16 : uRowsBlockOK 16 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock17 : uRowsBlockOK 17 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock18 : uRowsBlockOK 18 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem uBlock19 : uRowsBlockOK 19 = true := by decide +kernel

theorem uRowsChecked (r : Price.Row) (hr : r ∈ uRows) : uRowCheck r := by
  rw [uRowsBlocks,List.mem_flatMap] at hr
  obtain ⟨i,hi,hr⟩ := hr
  have hi' := List.mem_range.1 hi
  have h : uRowsBlockOK i=true := by
    interval_cases i
    · exact uBlock0
    · exact uBlock1
    · exact uBlock2
    · exact uBlock3
    · exact uBlock4
    · exact uBlock5
    · exact uBlock6
    · exact uBlock7
    · exact uBlock8
    · exact uBlock9
    · exact uBlock10
    · exact uBlock11
    · exact uBlock12
    · exact uBlock13
    · exact uBlock14
    · exact uBlock15
    · exact uBlock16
    · exact uBlock17
    · exact uBlock18
    · exact uBlock19
  exact of_decide_eq_true (List.all_eq_true.1 h r hr)

end ChenTriangle

end PartSieveUMomentCheck

section PartSieveUMoments

namespace ChenTriangle

theorem uRows_momentBounds (r : Price.Row) (hr : r ∈ uRows) : uRowBounds r :=
  uRowCheck_sound r (uRowsChecked r hr)

end ChenTriangle

end PartSieveUMoments
