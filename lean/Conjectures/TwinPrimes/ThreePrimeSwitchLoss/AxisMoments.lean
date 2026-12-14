import Mathlib
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveMarginal
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.RowData

section PartOuterBaryAxis

open Finset

namespace Tri.Bary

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
end Tri.Bary

end PartOuterBaryAxis

section PartOuterBaryGrid

open Finset

namespace Tri.Bary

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
  Tri.Bary.interpolate_sq_le G.mean_unit f c

end
end Tri.Bary

end PartOuterBaryGrid

section PartOuterBaryLaw

open MeasureTheory Set
open scoped ENNReal

namespace Tri.Bary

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
end Tri.Bary

end PartOuterBaryLaw

section PartSieveEndpointLaw

open MeasureTheory Set
open scoped ENNReal

namespace Tri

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

end Tri

end PartSieveEndpointLaw

section PartSieveUWeight

open MeasureTheory Set intervalIntegral

namespace Tri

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

end Tri

end PartSieveUWeight
