import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AngularPrimitives
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowFailures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StripPayment
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AngularTaylor
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.Measures

section PartAngleTaylorPrice

namespace Tri.Price

open Tri.Angle Finset MeasureTheory

noncomputable section

private theorem reorder_endpoint_sums {ι : Type*} (I : Finset ι)
    (F : (ι × Bool) → (ι × Bool) → (ι × Bool) → ℝ) :
    (∑ e ∈ realEdges I, ∑ f ∈ realEdges I, ∑ g ∈ realEdges I, F e f g) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        F (i,a) (j,b) (k,c) := by
  simp only [realEdges_eq_edges, edges, sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset Bool)) (t := I)]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ a : Bool, ∑ k ∈ I, ∑ b : Bool, ∑ c : Bool, F (i,a) (j,b) (k,c) :=
      sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

private theorem mixed_as_signed {ι : Type*} (n : ℕ) (s : ι → Band)
    (i j k : ι) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      endpointSign (i,a)*endpointSign (j,b)*endpointSign (k,c)*
        angleMass (realEndpoint (fun t => (s t).1/n) (fun t => (s t).2/n) (i,a))
          (realEndpoint (fun t => (s t).1/n) (fun t => (s t).2/n) (j,b))
          (realEndpoint (fun t => (s t).1/n) (fun t => (s t).2/n) (k,c))) =
      mixed n (s i) (s j) (s k) := by
  simp only [Fintype.sum_bool, endpointSign, motionSign, realEndpoint, Bool.false_eq_true,
    ↓reduceIte, neg_neg, one_mul, neg_mul, mul_one, mul_neg, mixed, M]
  ring

private theorem total_eq_sum_index (s : Bands) (f : Band → ℝ) :
    total s f = ∑ i : Fin s.length, f (s.get i) := by
  unfold total
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

def leftEndpoint (n : ℕ) (s : Bands) (i : Fin s.length) : ℝ := (s.get i).1/n

def rightEndpoint (n : ℕ) (s : Bands) (i : Fin s.length) : ℝ := (s.get i).2/n

/-- The angular integral at the list of normalized endpoint coordinates. -/
theorem bandAngle_eq_angleCube (n : ℕ) (s : Bands)
    (ho : ∀ i : Fin s.length, leftEndpoint n s i ≤ rightEndpoint n s i)
    (hd : RealUniqueHit univ (leftEndpoint n s) (rightEndpoint n s)) :
    bandAngle (realBands Finset.univ (leftEndpoint n s) (rightEndpoint n s)) =
      angleCube n s := by
  rw [bandAngle_eq_endpointAngle (fun i _ => ho i) hd, endpointAngle, reorder_endpoint_sums]
  unfold angleCube
  simp only [total_eq_sum_index]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact mixed_as_signed n s.get i j k

private theorem total_map_eq_sum_index {α : Type*} (s : List α) (b : α → Band)
    (f : Band → ℝ) :
    total (s.map b) f = ∑ i : Fin s.length, f (b (s.get i)) := by
  unfold total
  rw [List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem bandAngle_eq_angleCube_map {α : Type*} (n : ℕ) (s : List α) (b : α → Band)
    (ho : ∀ i : Fin s.length, ((b (s.get i)).1 : ℝ)/n ≤ (b (s.get i)).2/n)
    (hd : RealUniqueHit univ (fun i => ((b (s.get i)).1:ℝ)/n)
      (fun i => ((b (s.get i)).2:ℝ)/n)) :
    bandAngle (realBands Finset.univ (fun i => ((b (s.get i)).1:ℝ)/n)
      (fun i => ((b (s.get i)).2:ℝ)/n)) = angleCube n (s.map b) := by
  rw [bandAngle_eq_endpointAngle (fun i _ => ho i) hd, endpointAngle, reorder_endpoint_sums]
  unfold angleCube
  simp only [total_map_eq_sum_index]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact mixed_as_signed n (fun t => b (s.get t)) i j k

theorem scaled_bandAngle_le_angleSum {n : ℕ} (hn : 0 < n) (s : Bands)
    (ho : ∀ i : Fin s.length, leftEndpoint n s i ≤ rightEndpoint n s i)
    (hd : RealUniqueHit univ (leftEndpoint n s) (rightEndpoint n s)) :
    8*(n : ℝ)^4*bandAngle (realBands Finset.univ (leftEndpoint n s) (rightEndpoint n s)) ≤
      angleSum n s := by
  rw [bandAngle_eq_angleCube n s ho hd]
  exact angleSum_bound hn s

end
end Tri.Price

end PartAngleTaylorPrice

section PartOuterBaryAngle

open MeasureTheory Filter Finset Real Tri.Bary

namespace Tri.Angle

noncomputable section

theorem angle_integral_endpoint_bounds {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (I : Finset ι) (l₀ r₀ : ι → ℝ) (l r : Ω → ι → ℝ) (σ : ι × Bool → ℝ)
    {len : ℝ} (hLen : 0 ≤ len) (h₀ : AdmissibleBands I l₀ r₀)
    (h : ∀ᵐ ω ∂μ, AdmissibleBands I (l ω) (r ω))
    (hLen₀ : volume.real (realBands I l₀ r₀) ≤ len)
    (hLen₁ : ∀ᵐ ω ∂μ, volume.real (realBands I (l ω) (r ω)) ≤ len)
    (hALp : MemLp (fun ω => bandAngle (realBands I (l ω) (r ω))) 2 μ)
    (hLp : ∀ e ∈ realEdges I, MemLp (fun ω => endpointJump l₀ r₀ (l ω) (r ω) e) 2 μ)
    (hσ : ∀ e ∈ realEdges I, 0 ≤ σ e)
    (hmean : ∀ e ∈ realEdges I, expectation μ (fun ω => endpointJump l₀ r₀ (l ω) (r ω) e) = 0)
    (hvar : ∀ e ∈ realEdges I,
      expectation μ (fun ω => (endpointJump l₀ r₀ (l ω) (r ω) e)^2) ≤ (σ e)^2) :
    let A := fun ω => bandAngle (realBands I (l ω) (r ω))
    let B := bandAngle (realBands I l₀ r₀)
    let S := realEdges I
    expectation μ A ≤ B+(27/2)*((107/100)*(∑ e ∈ S, σ e)^2+
      (((107/100 : ℝ)*(I.card : ℝ)+41/200)/2)*(∑ e ∈ S, (σ e)^2)) ∧
    sqrt (expectation μ (fun ω => (A ω-B)^2)) ≤ (27/2)*(107/100)*len*(∑ e ∈ S, σ e) := by
  dsimp only
  let A := fun ω => bandAngle (realBands I (l ω) (r ω))
  let B := bandAngle (realBands I l₀ r₀)
  let S := realEdges I
  let d := fun ω => endpointJump l₀ r₀ (l ω) (r ω)
  let C : ℝ := (27/2)*(107/100)
  let D : ℝ := (27/2)*(((107/100:ℝ)*I.card+41/200)/2)
  let M : ℝ := C*len
  have hT : ∀ᵐ ω ∂μ, A ω-B-(∑ i ∈ S, angleSlope I l₀ r₀ i*d ω i) ≤
      C*(∑ i ∈ S, |d ω i|)^2+D*(∑ i ∈ S, (d ω i)^2) := by
    filter_upwards [h,hLen₁] with ω hw hL
    have hx := (angular_endpoint_bounds h₀ hw hLen hLen₀ hL).1
    refine hx.trans_eq ?_
    change (27/2:ℝ)*((107/100)*(∑ i ∈ S, |d ω i|)^2+
      (((107/100:ℝ)*I.card+41/200)/2)*(∑ i ∈ S, (d ω i)^2)) = _
    unfold C D
    ring
  have hLip : ∀ᵐ ω ∂μ, |A ω-B| ≤ ∑ i ∈ S, M * |d ω i| := by
    filter_upwards [h,hLen₁] with ω hw hL
    have hx := (angular_endpoint_bounds h₀ hw hLen hLen₀ hL).2
    refine hx.trans_eq ?_
    rw [← mul_sum]
  constructor
  · refine (integral_mean_of_endpoint_bounds S d σ (angleSlope I l₀ r₀) A
      (show 0 ≤ C by unfold C; norm_num) (show 0 ≤ D by unfold D; positivity)
      (hALp.integrable (by norm_num)) hLp hσ hmean hvar hT).trans_eq ?_
    unfold C D B S
    ring
  · refine (integral_rms_of_endpoint_bounds S d σ (fun _ => M) A B hALp hLp hσ
      (fun _ _ => mul_nonneg (by unfold C; norm_num) hLen) hvar hLip).trans_eq ?_
    rw [← mul_sum]

end
end Tri.Angle

end PartOuterBaryAngle

section PartAngleTaylorCharge

namespace Tri.Price

open Tri.Angle Tri.Bary MeasureTheory Finset

noncomputable section

def lowerMean (N : ℕ) (xs : Estimates) (i : Fin xs.length) : ℝ := (xs.get i).1.mean/N

def upperMean (N : ℕ) (xs : Estimates) (i : Fin xs.length) : ℝ := (xs.get i).2.mean/N

def angleSigma (N : ℕ) (xs : Estimates) (e : Fin xs.length × Bool) : ℝ :=
  if e.2 then (xs.get e.1).2.sigma/N else (xs.get e.1).1.sigma/N

private theorem price_angle_sums_acc (xs : Estimates) (p q : ℕ) :
    xs.foldl (fun t ab =>
      (t.1+(ab.1.sigma+ab.2.sigma), t.2+(ab.1.sigma*ab.1.sigma+ab.2.sigma*ab.2.sigma))) (p,q) =
      (p+(xs.map (fun ab => ab.1.sigma+ab.2.sigma)).sum,
        q+(xs.map (fun ab => ab.1.sigma*ab.1.sigma+ab.2.sigma*ab.2.sigma)).sum) := by
  induction xs generalizing p q with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem angleSums_eq_map (xs : Estimates) :
    angleSums xs =
      ((xs.map (fun ab => ab.1.sigma+ab.2.sigma)).sum,
        (xs.map (fun ab => ab.1.sigma*ab.1.sigma+ab.2.sigma*ab.2.sigma)).sum) := by
  simpa only [angleSums, Nat.add_eq, Nat.mul_eq, zero_add] using price_angle_sums_acc xs 0 0

private theorem list_map_sum_index {α M : Type*} [AddCommMonoid M] (s : List α) (f : α → M) :
    (s.map f).sum = ∑ i : Fin s.length, f (s.get i) := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem angleSigma_nonneg (N : ℕ) (xs : Estimates) (e : Fin xs.length × Bool) :
    0 ≤ angleSigma N xs e := by
  unfold angleSigma
  split <;> positivity

theorem sum_angleSigma (N : ℕ) (xs : Estimates) :
    (∑ e ∈ realEdges (univ : Finset (Fin xs.length)), angleSigma N xs e) = spread N xs := by
  rw [realEdges_eq_edges, edges, sum_product, spread, angleSums_eq_map, list_map_sum_index]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [angleSigma, add_div, add_comm]

theorem sum_angleSigma_sq (N : ℕ) (xs : Estimates) :
    (∑ e ∈ realEdges (univ : Finset (Fin xs.length)), (angleSigma N xs e)^2) = squares N xs := by
  rw [realEdges_eq_edges, edges, sum_product, squares, angleSums_eq_map,
    list_map_sum_index xs (fun ab : End × End => ab.1.sigma*ab.1.sigma+ab.2.sigma*ab.2.sigma)]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [angleSigma, add_div, pow_two, add_comm, div_mul_div_comm]

theorem angles_integral_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (U : ℕ) (xs : Estimates)
    (l r : Ω → Fin xs.length → ℝ)
    (h₀ : AdmissibleBands univ (lowerMean N xs) (upperMean N xs))
    (h : ∀ᵐ ω ∂μ, AdmissibleBands univ (l ω) (r ω))
    (hLen₀ : volume.real (realBands univ (lowerMean N xs) (upperMean N xs)) ≤ (U : ℝ)/N)
    (hLen : ∀ᵐ ω ∂μ, volume.real (realBands univ (l ω) (r ω)) ≤ (U : ℝ)/N)
    (hA : MemLp (fun ω => bandAngle (realBands univ (l ω) (r ω))) 2 μ)
    (hLp : ∀ e ∈ realEdges univ, MemLp
      (fun ω => endpointJump (lowerMean N xs) (upperMean N xs) (l ω) (r ω) e) 2 μ)
    (hmean : ∀ e ∈ realEdges univ, expectation μ
      (fun ω => endpointJump (lowerMean N xs) (upperMean N xs) (l ω) (r ω) e) = 0)
    (hvar : ∀ e ∈ realEdges univ, expectation μ
      (fun ω => (endpointJump (lowerMean N xs) (upperMean N xs) (l ω) (r ω) e)^2) ≤
        (angleSigma N xs e)^2) :
    let A := fun ω => bandAngle (realBands univ (l ω) (r ω))
    let B := bandAngle (realBands univ (lowerMean N xs) (upperMean N xs))
    expectation μ A ≤ ((angles N U xs).1 : ℝ)/unit ∧
      Real.sqrt (expectation μ (fun ω => (A ω-B)^2)) ≤ ((angles N U xs).2 : ℝ)/unit := by
  have hband : bandAngle (realBands univ (lowerMean N xs) (upperMean N xs)) =
      angleCube N (angleTerms xs) :=
    bandAngle_eq_angleCube_map N xs (fun ab => (ab.1.mean, ab.2.mean))
      (fun i => h₀.ordered i (mem_univ i)) h₀.unique_hit
  have hreal := angle_integral_endpoint_bounds univ (lowerMean N xs) (upperMean N xs) l r
    (angleSigma N xs) (show (0 : ℝ) ≤ U/N by positivity) h₀ h hLen₀ hLen hA hLp
    (fun e _ => angleSigma_nonneg N xs e) hmean hvar
  dsimp only at hreal ⊢
  rw [sum_angleSigma, sum_angleSigma_sq, card_univ, Fintype.card_fin] at hreal
  constructor
  · apply hreal.1.trans
    rw [hband]
    exact angles_mean_ge hN U xs
  · exact hreal.2.trans (angles_rms_ge hN U xs)

end
end Tri.Price

end PartAngleTaylorCharge

section PartPriceAngleWindows

namespace Tri.Price

open MeasureTheory Filter Finset Real Tri.Bary Tri.Angle LayerBox

noncomputable section

def angleWindow (T : List Span) (x : EndpointCoordinate) : ℝ :=
  bandAngle (evaluated T (pointOfCoordinate x))

private theorem interp_width (T : List Span) (s : Point) :
    (T.map (fun I => interp I.b s-interp I.a s)).sum =
      interp (fun v => (T.map (fun I => I.b v-I.a v)).sum) s := by
  induction T with
  | nil => simp [interp_const]
  | cons t T ih => simp only [List.map_cons,List.sum_cons,interp_add,interp_sub,ih]

private theorem evaluated_length {b : Box} {high : Values} {D T : List Span}
    (g : Geometric b high D T) (hb : Valid b) {n : ℕ} (h : n = T.length)
    (s : Point) (hs : UnitPoint s) :
    volume.real (realBands (univ : Finset (Fin n))
      (fun i => interp (T.get (i.cast h)).a s) (fun i => interp (T.get (i.cast h)).b s)) ≤
      ((vmax (lengthWord (tBands (frame b)))*b.weight:ℕ):ℝ)/b.full := by
  have ha := evaluated_admissible g h s hs
  rw [volume_realBands_eq ha.ordered ha.unique_hit]
  have hc := g.tRead.width_bound hb (by
    intro I hI
    exact ⟨(g.tBounds I hI).2.1,fun j => ((g.tBounds I hI).2.2 j).trans (by norm_num [angleHigh])⟩) g.tChain
  calc
    _ = ∑ i : Fin T.length, (interp (T.get i).b s-interp (T.get i).a s) :=
      Fintype.sum_equiv (finCongr h) _ _ (fun _ => rfl)
    _ = (T.map (fun I => interp I.b s-interp I.a s)).sum :=
      fin_sum_get T (fun I => interp I.b s-interp I.a s)
    _ = interp (fun v => (T.map (fun I => I.b v-I.a v)).sum) s := interp_width T s
    _ ≤ _ := by
      rw [← interp_const (((vmax (lengthWord (tBands (frame b)))*b.weight:ℕ):ℝ)/b.full) s]
      exact interp_mono hs hc

private theorem evaluation_eq {T : List Span} {n : ℕ} (h : n = T.length) (s : Point) :
    realBands (univ : Finset (Fin n)) (fun i => interp (T.get (i.cast h)).a s)
      (fun i => interp (T.get (i.cast h)).b s) = evaluated T s := by
  ext t
  rw [evaluated,mem_realBands,mem_realBands]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i.cast h,mem_univ _,hi⟩
  · rintro ⟨i,_,hi⟩
    exact ⟨i.cast h.symm,mem_univ _,by rwa [show (i.cast h.symm).cast h = i from Fin.ext rfl]⟩

private theorem EndBound.jump_mean {b : Box} {d : End} {f : Values} (h : EndBound b d f)
    (law : VarianceBox) (hcenter : law.center = b.mean) :
    expectation law.law.measure (fun x => endpointFn f x-(d.mean:ℝ)/b.full) = 0 := by
  let hProb : IsProbabilityMeasure law.law.measure := law.law.probability
  unfold expectation
  rw [integral_sub (f := endpointFn f) (g := fun _ => (d.mean:ℝ)/b.full)
    ((law.endpoint_memLp f).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  change law.law.average (endpointFn f)-(d.mean:ℝ)/b.full = 0
  rw [law.endpoint_mean,h.endpoint_mean law hcenter,sub_self]

private theorem EndBound.jump_variance {b : Box} {d : End} {f : Values} (h : EndBound b d f)
    (law : VarianceBox) (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000) :
    expectation law.law.measure (fun x => (endpointFn f x-(d.mean:ℝ)/b.full)^2) ≤ ((d.sigma:ℝ)/b.full)^2 := by
  rw [← h.endpoint_mean law hcenter]
  exact (law.endpoint_variance f).trans (h.endpoint_variance law hcenter hfactor)

set_option maxHeartbeats 500000 in
private theorem angleWindow_moments_of_estimates {b : Box} (hb : Valid b) (law : VarianceBox)
    (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000)
    {high : Values} {D T : List Span} (g : Geometric b high D T) {es : Estimates}
    (hE : List.Forall₂ (BandBound b) es T) :
    let Q := angles b.full (vmax (lengthWord (tBands (frame b)))*b.weight) es
    JointMoments law.law.measure (angleWindow T) Q.1 Q.2 := by
  intro Q
  let hProb : IsProbabilityMeasure law.law.measure := law.law.probability
  let U := vmax (lengthWord (tBands (frame b)))*b.weight
  let f (i : Fin es.length) := T.get (i.cast hE.length_eq)
  let l (x : EndpointCoordinate) (i : Fin es.length) := endpointFn (f i).a x
  let r (x : EndpointCoordinate) (i : Fin es.length) := endpointFn (f i).b x
  have hPair (i : Fin es.length) : BandBound b (es.get i) (f i) := by
    have h := BandBound.get hE (i.cast hE.length_eq)
    rwa [show (i.cast hE.length_eq).cast hE.length_eq.symm = i from Fin.ext rfl] at h
  have hm₁ : lowerMean b.full es = fun i => law.endpointMean (f i).a :=
    funext (fun i => ((hPair i).1.endpoint_mean law hcenter).symm)
  have hm₂ : upperMean b.full es = fun i => law.endpointMean (f i).b :=
    funext (fun i => ((hPair i).2.endpoint_mean law hcenter).symm)
  have hu₀ : UnitPoint law.center := layerLawMean_unit law.kLaw law.pLaw law.uLaw law.vLaw
  have ha₀ : AdmissibleBands univ (lowerMean b.full es) (upperMean b.full es) := by
    rw [hm₁,hm₂]
    exact evaluated_admissible g hE.length_eq law.center hu₀
  have hw₀ : volume.real (realBands univ (lowerMean b.full es) (upperMean b.full es)) ≤ (U:ℝ)/b.full := by
    rw [hm₁,hm₂]
    exact evaluated_length g hb hE.length_eq law.center hu₀
  have ha : ∀ᵐ x ∂law.law.measure, AdmissibleBands univ (l x) (r x) := by
    filter_upwards [layerLaw_unit law.kLaw law.pLaw law.uLaw law.vLaw] with x hx
    exact evaluated_admissible g hE.length_eq _ hx
  have hw : ∀ᵐ x ∂law.law.measure, volume.real (realBands univ (l x) (r x)) ≤ (U:ℝ)/b.full := by
    filter_upwards [layerLaw_unit law.kLaw law.pLaw law.uLaw law.vLaw] with x hx
    exact evaluated_length g hb hE.length_eq _ hx
  have hp : MemLp (fun x => bandAngle (realBands univ (l x) (r x))) 2 law.law.measure := by
    apply law.law.memLp_two_of_continuousOn
    apply continuousOn_bandAngle univ l r
      (fun i _ => (endpointFn_continuous (f i).a).continuousOn)
      (fun i _ => (endpointFn_continuous (f i).b).continuousOn)
    intro x hx
    exact evaluated_admissible g hE.length_eq _ ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩
  have hLp : ∀ e ∈ realEdges univ, MemLp
      (fun x => endpointJump (lowerMean b.full es) (upperMean b.full es) (l x) (r x) e) 2 law.law.measure := by
    rintro ⟨i,c⟩ _
    cases c
    · exact (law.endpoint_memLp (f i).a).sub (memLp_const _)
    · exact (law.endpoint_memLp (f i).b).sub (memLp_const _)
  have hmean : ∀ e ∈ realEdges univ, expectation law.law.measure
      (fun x => endpointJump (lowerMean b.full es) (upperMean b.full es) (l x) (r x) e) = 0 := by
    rintro ⟨i,c⟩ _
    cases c
    · exact (hPair i).1.jump_mean law hcenter
    · exact (hPair i).2.jump_mean law hcenter
  have hvar : ∀ e ∈ realEdges univ, expectation law.law.measure
      (fun x => (endpointJump (lowerMean b.full es) (upperMean b.full es) (l x) (r x) e)^2) ≤
          (angleSigma b.full es e)^2 := by
    rintro ⟨i,c⟩ _
    cases c
    · exact (hPair i).1.jump_variance law hcenter hfactor
    · exact (hPair i).2.jump_variance law hcenter hfactor
  have hA : (fun x => bandAngle (realBands univ (l x) (r x))) = angleWindow T := by
    funext x
    exact congrArg bandAngle (evaluation_eq hE.length_eq (pointOfCoordinate x))
  obtain ⟨hM,hS⟩ := angles_integral_bounds hb.full_pos U es l r ha₀ ha hw₀ hw hp hLp hmean hvar
  rw [hA] at hp hM
  let C := bandAngle (realBands univ (lowerMean b.full es) (upperMean b.full es))
  have hShift : (fun x => (bandAngle (realBands univ (l x) (r x))-C)^2) =
      (fun x => (angleWindow T x-C)^2) :=
    congrArg (fun F : EndpointCoordinate → ℝ => fun x => (F x-C)^2) hA
  rw [hShift] at hS
  refine ⟨hp,Eventually.of_forall (fun x => bandAngle_nonneg (evaluated T (pointOfCoordinate x))),hM,⟨C,hS⟩⟩

theorem angleWindow_moments {b : Box} (hb : Valid b) (law : VarianceBox)
    (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000)
    {high : Values} {D T : List Span} (g : Geometric b high D T) (hc : b.row.center ≤ 65536) :
    let Q := angles b.full (vmax (lengthWord (tBands (frame b)))*b.weight)
      (estimates (frame b) b.variance (tBands (frame b)))
    JointMoments law.law.measure (angleWindow T) Q.1 Q.2 := by
  apply angleWindow_moments_of_estimates hb law hcenter hfactor g
  apply g.tRead.estimates hb hc
  intro I hI i
  have hv := g.t_bound I hI i
  have hu : I.b i ≤ 1 := hv.2.2.trans (by norm_num)
  exact ⟨hv.2.1.trans hu,hu⟩

end
end Tri.Price

end PartPriceAngleWindows

section PartPriceJointWindows

namespace Tri.Price

open MeasureTheory Tri.Bary LayerBox

noncomputable section

set_option maxHeartbeats 1000000 in
theorem Geometric.joint_average {b : Box} {high : Values} {D T : List Span}
    (g : Geometric b high D T) (hb : Valid b) (law : VarianceBox)
    (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000)
    (hc : b.row.center ≤ 65536) (hR : b.dTop < b.lo.p/2) :
    expectation law.law.measure (fun x => angleWindow T x*stripWindow b D x) ≤
      (joint (frame b) b.full b.variance b.rNumer (dBands (frame b)) (tBands (frame b)):ℝ)/(unit:ℝ)^2 := by
  let hProb : IsProbabilityMeasure law.law.measure := law.law.probability
  have hA := angleWindow_moments hb law hcenter hfactor g hc
  have hB := stripWindow_moments hb law hcenter hfactor g hc hR
  exact JointMoments.joint (frame b) b.full b.variance b.rNumer
    (dBands (frame b)) (tBands (frame b)) hA hB

end
end Tri.Price

end PartPriceJointWindows

section PartPriceWindowCell

namespace Tri.Price

open MeasureTheory Filter Tri.Bary LayerBox
open scoped ENNReal

noncomputable section

theorem Valid.subdiv_pos {b : Box} (hb : Valid b) : 0 < b.subdiv := by
  unfold Box.subdiv
  split
  · exact Nat.mul_pos hb.npos hb.npos
  · exact hb.npos

theorem normalized_unit_of_map_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (law : VarianceBox) {transport : X → EndpointCoordinate} (hmap : AEMeasurable transport ν)
    {mass : ℝ≥0∞} (hν : Measure.map transport ν ≤ mass • law.law.measure) :
    ∀ᵐ x ∂ν, UnitPoint (pointOfCoordinate (transport x)) :=
  ae_of_ae_map hmap ((layerLaw_unit law.kLaw law.pLaw law.uLaw law.vLaw).filter_mono
    (Measure.absolutelyContinuous_of_le_smul hν).ae_le)

set_option maxHeartbeats 1000000 in
theorem Geometric.checkedCell_of_dominates {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {b : Box} {high : Values} {D T : List Span} (g : Geometric b high D T) (hb : Valid b)
    (hδ : 0 < b.delta) (hcheck : checkedCell b < whole) (hc : b.row.center ≤ 65536)
    (law : VarianceBox) (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000)
    {transport : X → EndpointCoordinate} (hmap : AEMeasurable transport ν)
    (hν : Measure.map transport ν ≤ ENNReal.ofReal b.paymentMass • law.law.measure)
    {f : X → ℝ} (hfm : AEStronglyMeasurable f ν) (hf₀ : 0 ≤ᵐ[ν] f)
    (hempty : D = [] ∨ T = [] → f =ᵐ[ν] (fun _ => 0))
    (hpay : b.dTop < b.lo.p/2 →
      ∀ᵐ x ∂ν, f x ≤ angleWindow T (transport x)*stripWindow b D (transport x)) :
    Integrable f ν ∧ (whole:ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ (checkedCell b:ℝ≥0∞) := by
  by_cases he : D = [] ∨ T = []
  · refine ⟨(integrable_zero _ _ _).congr (hempty he).symm,?_⟩
    rw [lintegral_congr_ae ((hempty he).mono fun x hx => show ENNReal.ofReal (f x) = 0 by simp [hx]),
      lintegral_zero,mul_zero]
    exact zero_le
  obtain ⟨hd,ht⟩ := not_or.mp he
  obtain ⟨hR,hEq⟩ := g.checked hb hcheck hd ht
  let W : EndpointCoordinate → ℝ := fun y => angleWindow T y*stripWindow b D y
  have hA := angleWindow_moments hb law hcenter hfactor g hc
  have hB := stripWindow_moments hb law hcenter hfactor g hc hR
  have hWi : Integrable W law.law.measure := hA.memLp.integrable_mul hB.memLp
  have hW₀ : 0 ≤ᵐ[law.law.measure] W := by
    filter_upwards [hA.nonneg,hB.nonneg] with x hx hy
    exact mul_nonneg hx hy
  have hWtransport : Integrable (fun x => W (transport x)) ν :=
    ((hWi.smul_measure ENNReal.ofReal_ne_top).mono_measure hν).comp_aemeasurable hmap
  have hfi : Integrable f ν := hWtransport.mono_nonneg hfm hf₀ (hpay hR)
  have hI := b.cellLIntegral_map_of_mean hb.subdiv_pos hδ
    (joint (frame b) b.full b.variance b.rNumer (dBands (frame b)) (tBands (frame b)))
    hWi hW₀ (g.joint_average hb law hcenter hfactor hc hR) hmap hν
    ((hpay hR).mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  exact ⟨hfi,hEq ▸ hI⟩

end
end Tri.Price

end PartPriceWindowCell
