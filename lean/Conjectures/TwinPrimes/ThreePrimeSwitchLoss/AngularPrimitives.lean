import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AngularTaylor

section PartAngleTaylorCell

namespace Tri.Angle

open Set MeasureTheory

noncomputable section

private def orthant (x y z : ℝ) : Set (ℝ × ℝ) :=
  {p | x ≤ p.1 ∧ y ≤ p.2 ∧ z ≤ 1-p.1-p.2}

private def planeWeight (p : ℝ × ℝ) : ℝ := angleWeight p.1 p.2 (1-p.1-p.2)

private theorem orthant_measurable (x y z : ℝ) : MeasurableSet (orthant x y z) := by
  change MeasurableSet
    ({p : ℝ × ℝ | x ≤ p.1} ∩ ({p : ℝ × ℝ | y ≤ p.2} ∩ {p : ℝ × ℝ | z ≤ 1-p.1-p.2}))
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_const ((measurable_const.sub measurable_fst).sub measurable_snd)))

private theorem jointWeight_orthant (x y z : ℝ) :
    jointWeight (bandFlag (Ici x)) (bandFlag (Ici y)) (bandFlag (Ici z)) =
      (orthant x y z).indicator planeWeight := by
  funext p
  by_cases h₁ : x ≤ p.1 <;> by_cases h₂ : y ≤ p.2 <;> by_cases h₃ : z ≤ 1-p.1-p.2 <;>
    simp [jointWeight, bandFlag, orthant, planeWeight, h₁, h₂, h₃]

theorem integrable_jointWeight_orthant (x y z : ℝ) :
    Integrable (jointWeight (bandFlag (Ici x)) (bandFlag (Ici y)) (bandFlag (Ici z)))
      (volume.prod volume) := by
  rw [jointWeight_orthant]
  apply IntegrableOn.integrable_indicator _ (orthant_measurable x y z)
  have hw : Continuous planeWeight := by
    unfold planeWeight angleWeight moment
    fun_prop
  apply (hw.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc x (1-y-z) ×ˢ Icc y (1-x-z)))).mono_set
  intro p hp
  change x ≤ p.1 ∧ y ≤ p.2 ∧ z ≤ 1-p.1-p.2 at hp
  exact ⟨⟨hp.1, by linarith only [hp.2.1, hp.2.2]⟩,
    ⟨hp.2.1, by linarith only [hp.1, hp.2.2]⟩⟩

private theorem angularForm_orthant_integral (x y z : ℝ) :
    angularForm (bandFlag (Ici x)) (bandFlag (Ici y)) (bandFlag (Ici z)) =
      ∫ a in Icc x (1-y-z), ∫ b in Icc y (1-a-z), angleWeight a b (1-a-b) := by
  unfold angularForm
  rw [integral_prod _ (integrable_jointWeight_orthant x y z), ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ Icc x (1-y-z)
  · rw [indicator_of_mem ha, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with b
    have he : (z ≤ 1-a-b) ↔ (b ≤ 1-a-z) := by constructor <;> intro hh <;> linarith
    by_cases hb : y ≤ b <;> by_cases hba : b ≤ 1-a-z <;>
      simp [jointWeight, bandFlag, mem_Icc, ha.1, hb, he, hba]
  · rw [indicator_of_notMem ha]
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with b
        by_cases h₁ : x ≤ a <;> by_cases h₂ : y ≤ b <;> by_cases h₃ : z ≤ 1-a-b <;>
          simp [jointWeight, bandFlag, h₁, h₂, h₃]
        exact False.elim (ha ⟨h₁, by linarith only [h₂, h₃]⟩)
      _ = 0 := integral_zero _ _

private theorem integral_quadratic (a b c w : ℝ) :
    (∫ v in 0..w, a+b*v+c*v^2) = a*w+b*w^2/2+c*w^3/3 := by
  have h₀ : IntervalIntegrable (fun v : ℝ => a+b*v) volume 0 w := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₁ : IntervalIntegrable (fun v : ℝ => c*v^2) volume 0 w := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₂ : IntervalIntegrable (fun v : ℝ => b*v) volume 0 w := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add h₀ h₁, intervalIntegral.integral_add intervalIntegrable_const h₂,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  simp only [smul_eq_mul]
  ring

private theorem integral_cubic (b c e d : ℝ) :
    (∫ w in 0..d, b*w+c*w^2+e*w^3) = b*d^2/2+c*d^3/3+e*d^4/4 := by
  have h₀ : IntervalIntegrable (fun w : ℝ => b*w+c*w^2) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₁ : IntervalIntegrable (fun w : ℝ => e*w^3) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₂ : IntervalIntegrable (fun w : ℝ => b*w) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₃ : IntervalIntegrable (fun w : ℝ => c*w^2) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add h₀ h₁, intervalIntegral.integral_add h₂ h₃]
  rw [intervalIntegral.integral_const_mul b (fun x : ℝ => x), integral_id]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  ring

private theorem orthant_row_integral (a y z : ℝ) :
    let w := 1-a-y-z
    (∫ b in y..1-a-z, angleWeight a b (1-a-b)) =
      angleWeight a y (z+w)*w+(10*(y-z-w))*w^2/2+10*w^3/3 := by
  dsimp only
  let w := 1-a-y-z
  calc
    _ = ∫ v in 0..w, angleWeight a (y+v) (1-a-(y+v)) := by
      rw [intervalIntegral.integral_comp_add_left (fun b => angleWeight a b (1-a-b))]
      rw [add_zero, show y+w = 1-a-z by dsimp [w]; ring]
    _ = ∫ v in 0..w, angleWeight a y (z+w)+10*(y-z-w)*v+10*v^2 := by
      apply intervalIntegral.integral_congr
      intro v _
      unfold angleWeight moment
      dsimp [w]
      ring
    _ = _ := integral_quadratic _ _ _ _

theorem angularForm_orthant_mass (x y z : ℝ) :
    (27/6)*angularForm (bandFlag (Ici x)) (bandFlag (Ici y)) (bandFlag (Ici z)) =
      angleMass x y z := by
  rw [angularForm_orthant_integral]
  unfold angleMass
  rcases le_total x (1-y-z) with h | h
  · let d := 1-x-y-z
    have hd : 0 ≤ d := by dsimp [d]; linarith
    rw [max_eq_right hd, ← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]
    rw [← intervalIntegral.integral_of_le h]
    have hrow : (∫ a in x..1-y-z, ∫ b in Icc y (1-a-z), angleWeight a b (1-a-b)) =
        ∫ a in x..1-y-z, angleWeight (x+d) y z*(1-y-z-a)+
          (10*(z-x-d)+5*(y-z))*(1-y-z-a)^2+(25/3)*(1-y-z-a)^3 := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [Set.uIcc_of_le h] at ha
      have hb : y ≤ 1-a-z := by linarith only [ha.2]
      dsimp only
      rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)), ← intervalIntegral.integral_of_le hb]
      rw [orthant_row_integral]
      unfold angleWeight moment
      dsimp [d]
      ring
    rw [hrow, intervalIntegral.integral_comp_sub_left (fun w =>
      angleWeight (x+d) y z*w+(10*(z-x-d)+5*(y-z))*w^2+(25/3)*w^3)]
    rw [sub_self, show 1-y-z-x = d by dsimp [d]; ring, integral_cubic]
    unfold angleWeight moment
    dsimp [d]
    ring
  · have hd : 1-x-y-z ≤ 0 := by linarith
    rw [max_eq_left hd]
    have hzero : volume (Icc x (1-y-z)) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    rw [Measure.restrict_eq_zero.mpr hzero]
    simp

end
end Tri.Angle

end PartAngleTaylorCell

section PartAngleBands

namespace Tri.Angle
open Finset

variable {ι : Type*} (I : Finset ι) (b : ι → ℕ) (e : ι → ℤ)

/-- Signed cumulative count of endpoints up to the given coordinate.
An interval [l,u) contributes +1 at l and -1 at u. -/
def packet (n : ℕ) : ℤ := ∑ i ∈ I, if b i ≤ n then e i else 0

def packetWeight (p : Triple) : ℤ :=
  packet I b e p.1 * packet I b e p.2.1 * packet I b e p.2.2

/-- All endpoint triples, with repeated endpoints retained as indexed entries. -/
def bandNumer (N : ℕ) : ℤ :=
  ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
    e i * e j * e k * (tailNumer N (b i,b j,b k):ℤ)

private theorem expand_packet (p : Triple) (F : ℤ) :
    packetWeight I b e p * F =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I,
        (e i * e j * e k) * (if above p (b i,b j,b k) then F else 0) := by
  unfold packetWeight packet
  rw [sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hi : b i ≤ p.1
  · by_cases hj : b j ≤ p.2.1
    · by_cases hk : b k ≤ p.2.2 <;> simp [above,hi,hj,hk]
    simp [above,hj]
  simp [above,hi]

private theorem weight_tail {N : ℕ} (hn : 0 < N) (p : Triple) :
    4 * (∑ q ∈ tri N, if above q p then (pointNumer N q:ℤ) else 0) =
      3 * (tailNumer N p:ℤ) := by
  exact_mod_cast sum_pointNumer hn p

/-- Integer endpoint convolution. All divisions are postponed until the end. -/
theorem packet_convolution {N : ℕ} (hn : 0 < N) :
    4*(∑ p ∈ tri N, packetWeight I b e p * (pointNumer N p:ℤ)) =
      3*bandNumer I b e N := by
  simp_rw [expand_packet I b e]
  unfold bandNumer
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,mul_left_comm,weight_tail hn,mul_left_comm]

/-- Exact normalized formula, with the 1/6 symmetry factor included. -/
theorem packet_normalized {N : ℕ} (hn : 0 < N) :
    (∑ p ∈ tri N, (packetWeight I b e p:ℝ) * cost N p)/(6*(N:ℝ)^2) =
      (bandNumer I b e N:ℝ)/(8*(N:ℝ)^4) := by
  have hh := congrArg (fun z : ℤ => (z:ℝ)) (packet_convolution I b e hn)
  push_cast at hh
  simp_rw [cast_pointNumer hn,mul_left_comm (packetWeight I b e _ : ℝ) ((N:ℝ)^2)] at hh
  rw [← mul_sum] at hh
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  field_simp
  linarith

end Tri.Angle

end PartAngleBands

section PartAngleIntervals

namespace Tri.Angle
open Finset

variable {ι : Type*} (I : Finset ι) (l r : ι → ℕ)

def nodes : Finset ℕ := I.biUnion (fun i => Ico (l i) (r i))

abbrev hit (p : Triple) (S : Finset ℕ) := p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S

def edges : Finset (ι × Bool) := I ×ˢ univ

def endpoint (a : ι × Bool) := if a.2 then r a.1 else l a.1

def polarity (a : ι × Bool) : ℤ := if a.2 then -1 else 1

def intervalNumer (N : ℕ) : ℤ := bandNumer (edges I) (endpoint l r) polarity N

def UniqueHit : Prop := ∀ (x : ℕ) (i j : ι), i ∈ I → j ∈ I →
  x ∈ Ico (l i) (r i) → x ∈ Ico (l j) (r j) → i=j

/-- Every nonempty disjoint interval contributes just two signed endpoints. -/
theorem packet_nodes (hle : ∀ i ∈ I, l i ≤ r i) (hd : UniqueHit I l r) (x : ℕ) :
    packet (edges I) (endpoint l r) polarity x =
      if x ∈ nodes I l r then 1 else 0 := by
  classical
  unfold packet edges nodes
  rw [sum_product]
  have h (i : ι) (hi : i ∈ I) :
      (∑ t : Bool, if endpoint l r (i,t) ≤ x then polarity (i,t) else 0) =
      if x ∈ Ico (l i) (r i) then (1:ℤ) else 0 := by
    have h₀ := hle i hi
    rw [Fintype.sum_bool]
    simp only [endpoint,polarity,mem_Ico,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> omega
  rw [sum_congr rfl h]
  by_cases hx : x ∈ I.biUnion (fun i => Ico (l i) (r i))
  · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    rw [ite_eq_left hx,sum_eq_single_of_mem i hi,ite_eq_left hxi]
    intro j hj hji
    apply ite_eq_right
    exact fun hxj => hji (hd x j i hj hi hxj hxi)
  rw [ite_eq_right hx]
  exact sum_eq_zero fun i hi => ite_eq_right (fun hxi => hx (mem_biUnion.mpr ⟨i,hi,hxi⟩))

theorem packet_hit (hle : ∀ i ∈ I, l i ≤ r i) (hd : UniqueHit I l r) (p : Triple) :
    packetWeight (edges I) (endpoint l r) polarity p =
      if hit p (nodes I l r) then 1 else 0 := by
  unfold packetWeight
  simp_rw [packet_nodes I l r hle hd]
  by_cases h₁ : p.1 ∈ nodes I l r
  · by_cases h₂ : p.2.1 ∈ nodes I l r
    · by_cases h₃ : p.2.2 ∈ nodes I l r <;> simp [hit,h₁,h₂,h₃]
    simp [hit,h₂]
  simp [hit,h₁]

theorem intervals_integer {N : ℕ} (hn : 0 < N)
    (hle : ∀ i ∈ I, l i ≤ r i) (hd : UniqueHit I l r) :
    4*(∑ p ∈ (tri N).filter (fun p => hit p (nodes I l r)), (pointNumer N p:ℤ)) =
      3*intervalNumer I l r N := by
  rw [sum_filter,intervalNumer,←packet_convolution _ _ _ hn]
  simp_rw [packet_hit I l r hle hd,ite_mul,one_mul,zero_mul]

theorem intervals_normalized {N : ℕ} (hn : 0 < N)
    (hle : ∀ i ∈ I, l i ≤ r i) (hd : UniqueHit I l r) :
    (∑ p ∈ (tri N).filter (fun p => hit p (nodes I l r)), cost N p)/(6*(N:ℝ)^2) =
      (intervalNumer I l r N:ℝ)/(8*(N:ℝ)^4) := by
  rw [sum_filter,intervalNumer,←packet_normalized _ _ _ hn]
  simp_rw [packet_hit I l r hle hd]
  simp only [apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul]

end Tri.Angle

end PartAngleIntervals

section PartAngleTaylorFormula

namespace Tri.Angle

open Set MeasureTheory Finset

noncomputable section

variable {ι : Type*}

/-- The sign of an endpoint in the inclusion-exclusion formula. -/
def endpointSign (e : ι × Bool) : ℝ := -motionSign e

theorem endpointSign_eq_polarity (e : ι × Bool) :
    endpointSign e = (polarity e : ℝ) := by
  rcases e with ⟨i, b⟩
  cases b <;> norm_num [endpointSign, motionSign, polarity]

theorem realEdges_eq_edges (I : Finset ι) : realEdges I = edges I := rfl

theorem bandFlag_signed_endpoints {I : Finset ι} {l r : ι → ℝ}
    (ho : ∀ i ∈ I, l i ≤ r i) (hd : RealUniqueHit I l r) (x : ℝ) :
    bandFlag (realBands I l r) x =
      ∑ e ∈ realEdges I, endpointSign e*bandFlag (Ici (realEndpoint l r e)) x := by
  rw [bandFlag_eq_sum hd]
  let F := fun e : ι × Bool => endpointSign e*bandFlag (Ici (realEndpoint l r e)) x
  calc
    _ = ∑ i ∈ I, ∑ b : Bool, F (i,b) := by
      apply sum_congr rfl
      intro i hi
      rw [bandFlag_Ico (ho i hi), Fintype.sum_bool]
      simp [F, endpointSign, motionSign, realEndpoint]
      ring
    _ = _ := (Finset.sum_product (s := I) (t := Finset.univ) (f := F)).symm

/-- The angular mass as the signed sum used by the exact integer pricing code. -/
def endpointAngle (I : Finset ι) (l r : ι → ℝ) : ℝ :=
  ∑ e ∈ realEdges I, ∑ f ∈ realEdges I, ∑ g ∈ realEdges I,
    endpointSign e*endpointSign f*endpointSign g*
      angleMass (realEndpoint l r e) (realEndpoint l r f) (realEndpoint l r g)

theorem bandAngle_eq_endpointAngle {I : Finset ι} {l r : ι → ℝ}
    (ho : ∀ i ∈ I, l i ≤ r i) (hd : RealUniqueHit I l r) :
    bandAngle (realBands I l r) = endpointAngle I l r := by
  let B := bandFlag (realBands I l r)
  let S := realEdges I
  let E := fun e => bandFlag (Ici (realEndpoint l r e))
  let C : ι × Bool → ℝ := endpointSign
  let X := fun e f g p => C e*C f*C g*jointWeight (E e) (E f) (E g) p
  have hX (e f g : ι × Bool) : Integrable (X e f g) (volume.prod volume) :=
    (integrable_jointWeight_orthant _ _ _).const_mul _
  have hp (p : ℝ × ℝ) : jointWeight B B B p = ∑ e ∈ S, ∑ f ∈ S, ∑ g ∈ S, X e f g p := by
    have hb (t : ℝ) : B t = ∑ e ∈ S, C e*E e t := bandFlag_signed_endpoints ho hd t
    have hs : (∑ e ∈ S, ∑ f ∈ S, ∑ g ∈ S, X e f g p) =
        ∑ g ∈ S, ∑ f ∈ S, ∑ e ∈ S, X e f g p := by
      calc
        _ = ∑ e ∈ S, ∑ g ∈ S, ∑ f ∈ S, X e f g p :=
          sum_congr rfl fun _ _ => sum_comm
        _ = ∑ g ∈ S, ∑ e ∈ S, ∑ f ∈ S, X e f g p := sum_comm
        _ = _ := sum_congr rfl fun _ _ => sum_comm
    rw [hs]
    unfold jointWeight
    rw [hb p.1, hb p.2, hb (1-p.1-p.2)]
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro g _
    dsimp [X, jointWeight]
    ring
  unfold bandAngle angularForm endpointAngle
  change (27/6)*(∫ p, jointWeight B B B p ∂(volume.prod volume)) =
    ∑ e ∈ S, ∑ f ∈ S, ∑ g ∈ S, C e*C f*C g*
      angleMass (realEndpoint l r e) (realEndpoint l r f) (realEndpoint l r g)
  simp_rw [hp]
  rw [integral_finsetSum S (fun e _ => integrable_finsetSum S fun f _ =>
    integrable_finsetSum S fun g _ => hX e f g), mul_sum]
  apply sum_congr rfl
  intro e _
  rw [integral_finsetSum S (fun f _ => integrable_finsetSum S fun g _ => hX e f g), mul_sum]
  apply sum_congr rfl
  intro f _
  rw [integral_finsetSum S (fun g _ => hX e f g), mul_sum]
  apply sum_congr rfl
  intro g _
  rw [← angularForm_orthant_mass]
  dsimp only [X, angularForm, E]
  rw [integral_const_mul]
  ring

private theorem continuous_angleMass : Continuous (fun p : ℝ × ℝ × ℝ =>
    angleMass p.1 p.2.1 p.2.2) := by
  unfold angleMass moment
  fun_prop

private theorem realEndpoint_continuousOn {X : Type*} [TopologicalSpace X] {Q : Set X}
    {I : Finset ι} {l r : X → ι → ℝ}
    (hl : ∀ i ∈ I, ContinuousOn (fun x => l x i) Q)
    (hr : ∀ i ∈ I, ContinuousOn (fun x => r x i) Q)
    (e : ι × Bool) (he : e ∈ realEdges I) :
    ContinuousOn (fun x => realEndpoint (l x) (r x) e) Q := by
  have hi : e.1 ∈ I := (Finset.mem_product.mp he).1
  rcases e with ⟨i, b⟩
  cases b
  · exact hl i hi
  · exact hr i hi

private theorem angleMass_continuousOn {X : Type*} [TopologicalSpace X] {Q : Set X}
    {a b c : X → ℝ} (ha : ContinuousOn a Q) (hb : ContinuousOn b Q)
    (hc : ContinuousOn c Q) :
    ContinuousOn (fun x => angleMass (a x) (b x) (c x)) Q := by
  have hp : ContinuousOn (fun x => (a x,b x,c x)) Q := ha.prodMk (hb.prodMk hc)
  exact Continuous.comp_continuousOn'
    (g := fun p : ℝ × ℝ × ℝ => angleMass p.1 p.2.1 p.2.2)
    (f := fun x => (a x,b x,c x)) continuous_angleMass hp

theorem continuousOn_endpointAngle {X : Type*} [TopologicalSpace X] {Q : Set X}
    (I : Finset ι) (l r : X → ι → ℝ)
    (hl : ∀ i ∈ I, ContinuousOn (fun x => l x i) Q)
    (hr : ∀ i ∈ I, ContinuousOn (fun x => r x i) Q) :
    ContinuousOn (fun x => endpointAngle I (l x) (r x)) Q := by
  let E (e : ι × Bool) (x : X) := realEndpoint (l x) (r x) e
  have hE (e : ι × Bool) (he : e ∈ realEdges I) : ContinuousOn (E e) Q :=
    realEndpoint_continuousOn hl hr e he
  let T (e f g : ι × Bool) (x : X) :=
    endpointSign e*endpointSign f*endpointSign g*angleMass (E e x) (E f x) (E g x)
  have hT (e f g : ι × Bool) (he : e ∈ realEdges I) (hf : f ∈ realEdges I)
      (hg : g ∈ realEdges I) : ContinuousOn (T e f g) Q :=
    continuousOn_const.mul (angleMass_continuousOn (hE e he) (hE f hf) (hE g hg))
  change ContinuousOn (fun x => ∑ e ∈ realEdges I, ∑ f ∈ realEdges I,
    ∑ g ∈ realEdges I, T e f g x) Q
  exact continuousOn_finsetSum (realEdges I) fun e he =>
    continuousOn_finsetSum (realEdges I) fun f hf =>
      continuousOn_finsetSum (realEdges I) fun g hg => hT e f g he hf hg

theorem continuousOn_bandAngle {X : Type*} [TopologicalSpace X] {Q : Set X}
    (I : Finset ι) (l r : X → ι → ℝ)
    (hl : ∀ i ∈ I, ContinuousOn (fun x => l x i) Q)
    (hr : ∀ i ∈ I, ContinuousOn (fun x => r x i) Q)
    (hQ : ∀ x ∈ Q, AdmissibleBands I (l x) (r x)) :
    ContinuousOn (fun x => bandAngle (realBands I (l x) (r x))) Q :=
  (continuousOn_endpointAngle I l r hl hr).congr fun x hx =>
    bandAngle_eq_endpointAngle (hQ x hx).ordered (hQ x hx).unique_hit

end
end Tri.Angle

end PartAngleTaylorFormula

section PartAngleMesh

namespace Tri.Angle

private theorem product_lipschitz {a b c d A B C D : ℝ} (ha : |a-c| ≤ A)
    (hb : |b-d| ≤ B) (hc : |c| ≤ C) (hd : |b| ≤ D) :
    |a*b-c*d| ≤ A*D+C*B := by
  have h₁ := mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ := mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  exact (abs_add_le _ _).trans (by simpa only [abs_mul] using add_le_add h₁ h₂)

private theorem square_distance {X x δ : ℝ}
    (hX : 0 ≤ X) (hx : x ∈ sourceBand) (hδ : δ ≤ 1) (he : |X-x| ≤ δ) :
    (X-1/3)^2 ≤ 4 ∧ |(X-1/3)^2 - (x-1/3)^2| ≤ 4*δ := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hX₁ := (abs_le.mp he).2
  have hm : |X-1/3| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  have hn : |x-1/3| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  constructor
  · nlinarith [abs_le.mp hm]
  rw [sq,sq]
  have ht : |X-1/3-(x-1/3)| ≤ δ := by simpa only [sub_sub_sub_cancel_right] using he
  exact (product_lipschitz ht ht hn hm).trans (by linarith)

private noncomputable def multiplier (t m h : ℝ) := 1+5*(m-t^2/6+t*h/2)

private theorem multiplier_change {t u m v δ h : ℝ}
    (ht : |t| ≤ 5) (hu : |u| ≤ 2) (hm : 0 ≤ m) (hm' : m ≤ 12)
    (hh : 0 ≤ h) (hh₁ : h ≤ δ) (hδ : δ ≤ 1)
    (hd : |t-u| ≤ 3*δ) (he : |m-v| ≤ 12*δ) :
    |multiplier t m h| ≤ 100 ∧ |multiplier t m h - multiplier u v 0| ≤ 90*δ := by
  have hq : |t^2-u^2| ≤ 3*δ*5+2*(3*δ) := by
    rw [sq,sq]
    exact product_lipschitz hd hd hu ht
  have hth : |t*h| ≤ 5*δ := by
    rw [abs_mul,abs_of_nonneg hh]
    exact mul_le_mul ht hh₁ hh (by norm_num)
  have ht₂ : t^2 ≤ 25 := by nlinarith [abs_le.mp ht]
  unfold multiplier
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hth,hm,hm',ht₂,sq_nonneg t,hδ]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hth,abs_le.mp hq,abs_le.mp he]

private theorem max_pair_change {t u δ h : ℝ}
    (ht : t ≤ 1) (hu : u ≤ 1) (hh : 0 ≤ h) (hh₁ : h ≤ δ)
    (hδ : δ ≤ 1) (hd : |t-u| ≤ 3*δ) :
    |max 0 (t+h)*max 0 (t+2*h) - max 0 u * max 0 u| ≤ 17*δ := by
  have h₁ : |max 0 (t+h)-max 0 u| ≤ 4*δ := by
    rw [max_comm 0,max_comm 0 u]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.mpr (by
      constructor <;> linarith [abs_le.mp hd]))
  have h₂ : |max 0 (t+2*h)-max 0 u| ≤ 5*δ := by
    rw [max_comm 0,max_comm 0 u]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.mpr (by
      constructor <;> linarith [abs_le.mp hd]))
  have h₃ : |max 0 u| ≤ 1 := by rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one hu
  have h₄ : |max 0 (t+2*h)| ≤ 3 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith)
  exact (product_lipschitz h₁ h₂ h₃ h₄).trans (by linarith)

/-- Simultaneous rounding in all three endpoints, with a mesh correction. -/
theorem cell_near {x y z X Y Z h δ : ℝ}
    (hx : x ∈ sourceBand) (hy : y ∈ sourceBand) (hz : z ∈ sourceBand)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hh : 0 ≤ h) (hh₁ : h ≤ δ) (hδ : δ ≤ 1)
    (ex : |X-x| ≤ δ) (ey : |Y-y| ≤ δ) (ez : |Z-z| ≤ δ) :
    |cell h X Y Z - angleMass x y z| ≤ 5000*δ := by
  let t := 1-X-Y-Z
  let u := 1-x-y-z
  have ht : t ≤ 1 := by unfold t; linarith
  have hu : u ≤ 1 := by unfold u; linarith [hx.1,hy.1,hz.1]
  have ha : |t| ≤ 5 := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ex,abs_le.mp ey,abs_le.mp ez,hx.2,hy.2,hz.2]
  have hb : |u| ≤ 2 := by unfold u; rw [abs_le]; constructor <;> linarith [hx.1,hy.1,hz.1,hx.2,hy.2,hz.2]
  have hd : |t-u| ≤ 3*δ := by
    unfold t u
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ex,abs_le.mp ey,abs_le.mp ez]
  obtain ⟨h₁,d₁⟩ := square_distance hX hx hδ ex
  obtain ⟨h₂,d₂⟩ := square_distance hY hy hδ ey
  obtain ⟨h₃,d₃⟩ := square_distance hZ hz hδ ez
  have hm : 0 ≤ moment X Y Z := by unfold moment; positivity
  have hm' : moment X Y Z ≤ 12 := by unfold moment; linarith only [h₁,h₂,h₃]
  have he : |moment X Y Z-moment x y z| ≤ 12*δ := by
    unfold moment
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp d₁,abs_le.mp d₂,abs_le.mp d₃]
  obtain ⟨hw,dw⟩ := multiplier_change ha hb hm hm' hh hh₁ hδ hd he
  have dp := max_pair_change ht hu hh hh₁ hδ hd
  have hp : |max 0 u*max 0 u| ≤ 1 := by
    have hle : max 0 u ≤ 1 := max_le zero_le_one hu
    have hge := le_max_left 0 u
    rw [abs_of_nonneg (mul_nonneg hge hge)]
    nlinarith
  have d := product_lipschitz dp dw hp hw
  rw [← cell_zero]
  unfold cell
  simp only [add_zero, mul_zero, zero_div]
  unfold multiplier t u at d
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp d,hh,hh₁]

end Tri.Angle

end PartAngleMesh

section PartAnglePad

namespace Tri.Angle

open Finset

noncomputable section

variable {ι : Type*}

def meshLeft (n : ℕ) (θ x : ℝ) : ℕ := ⌊(x-θ)*n⌋₊
def meshRight (n : ℕ) (θ x : ℝ) : ℕ := ⌊(x+θ)*n⌋₊ + 1

def meshBands (I : Finset ι) (l r : ι → ℝ) (n : ℕ) (θ : ℝ) :=
  nodes I (meshLeft n θ ∘ l) (meshRight n θ ∘ r)

def Near (I : Finset ι) (l r : ι → ℝ) (θ x : ℝ) :=
  ∃ i ∈ I, l i-θ ≤ x ∧ x ≤ r i+θ

variable {I : Finset ι} {l r : ι → ℝ} {n : ℕ} {θ : ℝ}

theorem mesh_ordered (ho : ∀ i ∈ I, l i ≤ r i) (ht : 0 ≤ θ)
    (i : ι) (hi : i ∈ I) :
    meshLeft n θ (l i) ≤ meshRight n θ (r i) :=
  Nat.le_succ_of_le (Nat.floor_le_floor
    (mul_le_mul_of_nonneg_right (by linarith only [ht,ho i hi]) (Nat.cast_nonneg _)))

theorem Near.mem_mesh {j : ℕ} (h : Near I l r θ ((j:ℝ)/n)) (hn : 0 < n) :
    j ∈ meshBands I l r n θ := by
  obtain ⟨i,hi,ha,hb⟩ := h
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr
    ⟨Nat.floor_le_of_le ((le_div_iff₀ hp).mp ha), Nat.lt_succ_of_le
      (Nat.le_floor ((div_le_iff₀ hp).mp hb))⟩⟩

private theorem left_error {x : ℝ} (hx : x ∈ sourceBand) (hn : 0 < n)
    (ht : 0 ≤ θ) : |(meshLeft n θ x:ℝ)/n-x| ≤ θ+1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlo : x-θ < (meshLeft n θ x:ℝ)/n+1/(n:ℝ) := by
    rw [← add_div,lt_div_iff₀ hp]
    exact Nat.lt_floor_add_one _
  have hhi : (meshLeft n θ x:ℝ)/n ≤ x := by
    rcases le_total 0 (x-θ) with hk|hk
    · exact ((div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hk hp.le))).trans (by linarith)
    · rw [meshLeft,Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk hp.le),
        Nat.cast_zero,zero_div]
      exact le_trans (by norm_num) hx.1
  rw [abs_le]
  constructor <;> linarith [show 0 < 1/(n:ℝ) by positivity]

private theorem right_error {x : ℝ} (hx : x ∈ sourceBand) (hn : 0 < n)
    (ht : 0 ≤ θ) : |(meshRight n θ x:ℝ)/n-x| ≤ θ+1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlo : x+θ < (meshRight n θ x:ℝ)/n := by
    rw [lt_div_iff₀ hp]
    exact Nat.lt_succ_floor _
  have hhi : (meshRight n θ x:ℝ)/n ≤ (x+θ)+1/(n:ℝ) := by
    rw [meshRight,Nat.cast_add,Nat.cast_one,add_div]
    exact add_le_add_left ((div_le_iff₀ hp).mpr
      (Nat.floor_le (mul_nonneg (by linarith only [hx.1,ht]) hp.le))) _
  rw [abs_le]
  constructor <;> linarith [show 0 < 1/(n:ℝ) by positivity]

theorem endpoint_close (ha : AdmissibleBands I l r) (hn : 0 < n) (ht : 0 ≤ θ)
    {e : ι × Bool} (he : e ∈ edges I) :
    realEndpoint l r e ∈ sourceBand ∧
      |(endpoint (meshLeft n θ ∘ l) (meshRight n θ ∘ r) e:ℝ)/n -
        realEndpoint l r e| ≤ θ+1/(n:ℝ) := by
  obtain ⟨hi,_⟩ := mem_product.mp he
  rcases e with ⟨i,b⟩
  cases b
  · exact ⟨ha.left_mem i hi,left_error (ha.left_mem i hi) hn ht⟩
  · exact ⟨ha.right_mem i hi,right_error (ha.right_mem i hi) hn ht⟩

end
end Tri.Angle

end PartAnglePad

section PartAnglePadMass

namespace Tri.Angle

open Finset

noncomputable section

variable {ι : Type*} {I : Finset ι} {l r : ι → ℝ} {n : ℕ} {θ : ℝ}

def meshNumer (I : Finset ι) (l r : ι → ℝ) (n : ℕ) (θ : ℝ) :=
  intervalNumer I (meshLeft n θ ∘ l) (meshRight n θ ∘ r) n

def meshError (n m : ℕ) (θ : ℝ) : ℝ :=
  5000*(2*(m:ℝ))^3*(θ+1/(n:ℝ))

private theorem sign_abs (e : ι × Bool) : |endpointSign e| = 1 := by
  rcases e with ⟨i,b⟩
  cases b <;> norm_num [endpointSign,motionSign]

private theorem triple_error (ha : AdmissibleBands I l r)
    (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ) ≤ 1)
    {e f g : ι × Bool} (he : e ∈ edges I) (hf : f ∈ edges I) (hg : g ∈ edges I) :
    let J := endpoint (meshLeft n θ ∘ l) (meshRight n θ ∘ r)
    let L := realEndpoint l r
    let w := endpointSign e * endpointSign f * endpointSign g
    |w * ((tailNumer n (J e,J f,J g):ℝ)/(8*(n:ℝ)^4)) -
      w * angleMass (L e) (L f) (L g)| ≤ 5000*(θ+1/(n:ℝ)) := by
  obtain ⟨ha₁,h₁⟩ := endpoint_close ha hn ht he
  obtain ⟨ha₂,h₂⟩ := endpoint_close ha hn ht hf
  obtain ⟨ha₃,h₃⟩ := endpoint_close ha hn ht hg
  dsimp only
  rw [tail_cell hn,← mul_sub, abs_mul,abs_mul,abs_mul,sign_abs,sign_abs,sign_abs,
    one_mul,one_mul,one_mul]
  exact cell_near ha₁ ha₂ ha₃ (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith only [ht]) hu h₁ h₂ h₃

private theorem edge_card (I : Finset ι) : (edges I).card = 2*I.card := by
  simp [edges,card_product,mul_comm]

theorem mesh_error (ha : AdmissibleBands I l r)
    (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ) ≤ 1) :
    |(meshNumer I l r n θ:ℝ)/(8*(n:ℝ)^4) - bandAngle (realBands I l r)| ≤
      meshError n I.card θ := by
  let J := endpoint (meshLeft n θ ∘ l) (meshRight n θ ∘ r)
  let L := realEndpoint l r
  let w := fun e f g : ι × Bool => endpointSign e * endpointSign f * endpointSign g
  let F := fun e f g => w e f g * ((tailNumer n (J e,J f,J g):ℝ)/(8*(n:ℝ)^4))
  let T := fun e f g => w e f g * angleMass (L e) (L f) (L g)
  let D := 5000*(θ+1/(n:ℝ))
  have hN : (meshNumer I l r n θ:ℝ)/(8*(n:ℝ)^4) =
      ∑ e ∈ edges I, ∑ f ∈ edges I, ∑ g ∈ edges I, F e f g := by
    simp only [meshNumer,intervalNumer,bandNumer,Int.cast_sum,Int.cast_mul,
      Int.cast_natCast,sum_div,F,w,J,endpointSign_eq_polarity,mul_div_assoc]
  have hA : bandAngle (realBands I l r) =
      ∑ e ∈ edges I, ∑ f ∈ edges I, ∑ g ∈ edges I, T e f g :=
    bandAngle_eq_endpointAngle ha.ordered ha.unique_hit
  rw [hN,hA,← sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ edges I, ∑ f ∈ edges I, ∑ _g ∈ edges I, D := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf => ?_)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
      exact triple_error ha hn ht hu he hf hg
    _ = _ := by
      simp only [sum_const,edge_card,nsmul_eq_mul,D,meshError,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem mesh_error_le (ha : AdmissibleBands I l r)
    (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ) ≤ 1) :
    (meshNumer I l r n θ:ℝ)/(8*(n:ℝ)^4) ≤
      bandAngle (realBands I l r) + meshError n I.card θ := by
  linarith only [abs_le.mp (mesh_error ha hn ht hu)]

end
end Tri.Angle

end PartAnglePadMass
