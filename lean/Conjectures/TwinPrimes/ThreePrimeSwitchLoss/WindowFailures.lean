import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AngularPrimitives
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.TriangleSymmetry
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.FrameGeometry
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveLayer
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AngularTaylor
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowLists

section PartAnglePadGrid

namespace Tri.Angle

open Finset

noncomputable section

variable {ι : Type*} (I : Finset ι) (l r : ι → ℕ)

/-- Cumulative endpoint count, retaining overlaps. -/
theorem packet_count (hle : ∀ i ∈ I, l i ≤ r i) (x : ℕ) :
    packet (edges I) (endpoint l r) polarity x =
      ∑ i ∈ I, if x ∈ Ico (l i) (r i) then 1 else 0 := by
  unfold packet edges
  rw [sum_product]
  refine sum_congr rfl fun i hi => ?_
  have h := hle i hi
  rw [Fintype.sum_bool]
  simp only [endpoint,polarity,mem_Ico,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> omega

theorem packet_nonneg (hle : ∀ i ∈ I, l i ≤ r i) (x : ℕ) :
    0 ≤ packet (edges I) (endpoint l r) polarity x := by
  rw [packet_count I l r hle]
  exact sum_nonneg fun i _ => by split <;> norm_num

theorem packet_pos (hle : ∀ i ∈ I, l i ≤ r i) {x : ℕ} (hx : x ∈ nodes I l r) :
    0 < packet (edges I) (endpoint l r) polarity x := by
  rw [packet_count I l r hle]
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  refine sum_pos' (fun j _ => by split <;> norm_num) ⟨i,hi,?_⟩
  rw [ite_eq_left he]
  norm_num

theorem packet_weight_nonneg (hle : ∀ i ∈ I, l i ≤ r i) (p : Triple) :
    0 ≤ (packetWeight (edges I) (endpoint l r) polarity p:ℝ) := by
  have h : 0 ≤ packetWeight (edges I) (endpoint l r) polarity p :=
    mul_nonneg (mul_nonneg (packet_nonneg I l r hle _) (packet_nonneg I l r hle _))
      (packet_nonneg I l r hle _)
  exact_mod_cast h

theorem packet_weight_ge_one (hle : ∀ i ∈ I, l i ≤ r i) {p : Triple}
    (hp : hit p (nodes I l r)) :
    1 ≤ (packetWeight (edges I) (endpoint l r) polarity p:ℝ) := by
  have h : 0 < packetWeight (edges I) (endpoint l r) polarity p :=
    mul_pos (mul_pos (packet_pos I l r hle hp.1) (packet_pos I l r hle hp.2.1))
      (packet_pos I l r hle hp.2.2)
  exact_mod_cast (show (1:ℤ) ≤ _ from h)

theorem cost_nonneg (n : ℕ) (p : Triple) : 0 ≤ cost n p := by
  unfold cost major moment
  positivity

end
end Tri.Angle

namespace TripleSwitch

open Finset Tri.Angle

noncomputable section

variable {ι : Type*}

/-- Any score supported on the covered nodes is bounded by the full packet.
Expanded integer intervals may overlap. -/
theorem triangle_packet_le (I : Finset ι) (l r : ι → ℕ) {n : ℕ} (hn : 0 < n)
    (hle : ∀ i ∈ I, l i ≤ r i) (f : PrimeTriple → ℝ)
    (hmax : ∀ p ∈ allTriangleIndices n, f p ≤ 1)
    (hsupp : ∀ p ∈ allTriangleIndices n, 0 < f p → hit p (nodes I l r)) :
    (∑ p ∈ allTriangleIndices n, f p * trianglePolyMass n p)/6 ≤
      (intervalNumer I l r n:ℝ)/(8*(n:ℝ)^4) := by
  simp only [trianglePolyMass,← mul_div_assoc,← sum_div,div_div]
  rw [intervalNumer,← packet_normalized _ _ _ hn,mul_comm ((n:ℝ)^2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (sum_le_sum (s:=allTriangleIndices n)
    (g:=fun p => (packetWeight (edges I) (endpoint l r) polarity p:ℝ)*cost n p) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro p hp
    apply mul_le_mul_of_nonneg_right _ (cost_nonneg n p)
    rcases le_or_gt (f p) 0 with h|h
    · exact h.trans (packet_weight_nonneg I l r hle p)
    exact (hmax p hp).trans (packet_weight_ge_one I l r hle (hsupp p hp h))
  · exact fun p _ _ => mul_nonneg (packet_weight_nonneg I l r hle _) (cost_nonneg n p)

def nearTriple (I : Finset ι) (l r : ι → ℝ) (n : ℕ) (θ : ℝ) (p : PrimeTriple) : Prop :=
  Near I l r θ (nodeExponent n p.1) ∧ Near I l r θ (nodeExponent n p.2.1) ∧
    Near I l r θ (nodeExponent n p.2.2)

/-- Uniformly in all admissible interval endpoints, including touching endpoints. -/
theorem triangle_near_le {I : Finset ι} {l r : ι → ℝ}
    {n : ℕ} {θ : ℝ} (ha : AdmissibleBands I l r)
    (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ) ≤ 1)
    (f : PrimeTriple → ℝ)
    (hmax : ∀ p ∈ allTriangleIndices n, f p ≤ 1)
    (hsupp : ∀ p ∈ allTriangleIndices n, 0 < f p → nearTriple I l r n θ p) :
    (∑ p ∈ allTriangleIndices n, f p * trianglePolyMass n p)/6 ≤
      bandAngle (realBands I l r) + meshError n I.card θ := by
  refine le_trans ?_ (mesh_error_le ha hn ht hu)
  refine triangle_packet_le I (meshLeft n θ ∘ l) (meshRight n θ ∘ r) hn
    (mesh_ordered ha.ordered ht) f hmax ?_
  intro p hp h
  obtain ⟨h₁,h₂,h₃⟩ := hsupp p hp h
  exact ⟨h₁.mem_mesh (j:=p.1) hn,h₂.mem_mesh (j:=p.2.1) hn,h₃.mem_mesh (j:=p.2.2) hn⟩

end
end TripleSwitch

end PartAnglePadGrid

section PartPackWindowsGeometry

namespace Tri.Price
open LayerBox LayerPolicy

noncomputable section

def Box.atPoint (b : Box) (s : Point) : Point := coord b.lo b.hi s

/-- Pointwise residual event after the selected third or fourth tests.
At stage zero the level is the safety threshold p+3z. -/
def Charged (b : Box) (s : Point) (d a₁ a₂ a₃ : ℝ) : Prop :=
  let r := b.atPoint s
  let x := r.p/2+d
  let y := r.p/2-d
  let z := third r
  0 ≤ d ∧ x < 5/24 ∧ z < y ∧
    a₁ ∈ Set.Ico (2/7:ℝ) (3/7) ∧ a₂ ∈ Set.Ico (2/7:ℝ) (3/7) ∧
    a₃ ∈ Set.Ico (2/7:ℝ) (3/7) ∧
    rectThird x y z a₁ a₂ a₃ < b.L r ∧
    (b.late = true → rectFourth x y z (b.W r) a₁ a₂ a₃ < b.L r)

/-- The band outputs, their vertex ordering and the complete residual
cover. The same lists serve every barycentric coordinate. -/
structure Geometric (b : Box) (high : Values) (D T : List Span) : Prop where
  highWord : Win.Word b.scale (dBands (frame b)).1 high
  highLe : ∀ i, high i ≤ 1
  dRead : Win.Reads b.scale (dBands (frame b)).2 D
  tRead : Win.Reads b.scale (tBands (frame b)) T
  dBounds : ∀ I ∈ D, 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ high
  tBounds : ∀ I ∈ T, angleLow ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ angleHigh
  dChain : D.Pairwise (fun I J => I.b ≤ J.a)
  tChain : T.Pairwise (fun I J => I.b ≤ J.a)
  cover : ∀ {s d a₁ a₂ a₃}, UnitPoint s → Charged b s d a₁ a₂ a₃ →
    d ∈ evaluated D s ∧ a₁ ∈ evaluated T s ∧ a₂ ∈ evaluated T s ∧ a₃ ∈ evaluated T s

variable {b : Box}

theorem Valid.bound_L (h : Valid b) {s : Point} (hs : UnitPoint s) :
    b.L (b.atPoint s) ≤ 5/8 := by
  let c : Win.Site := ⟨b.lo,b.hi,b.L,b.W⟩
  have hin : c.Input (frame b) := h.input
  rw [Box.atPoint,b.L_affine b.lo b.hi s]
  have he : interp (fun i => b.L (corner b.lo b.hi i)) s ≤ interp (fun _ => 5/8) s :=
    interp_mono hs (fun i => (hin.bounds i).2.1)
  simpa only [interp_const] using he

theorem Valid.geometric_windows (h : Valid b) :
    ∃ (high : Values) (D T : List Span), Geometric b high D T := by
  obtain ⟨j,high,he,hw,h₀,ds,hchainD,hgoodD,hd⟩ := h.dBands_ok
  obtain ⟨ts,hchainT,hgoodT,ht⟩ := h.tBands_ok
  refine ⟨high,liveGaps 0 high ds,liveGaps angleLow angleHigh ts,hw,h₀,hd,ht,
    hchainD.bounds.1,hchainT.bounds.1,hchainD.bounds.2,hchainT.bounds.2,?_⟩
  intro s d a₁ a₂ a₃ hs hcharged
  let r := b.atPoint s
  let x := r.p/2+d
  let y := r.p/2-d
  have hp : x+y=(coord b.lo b.hi s).p := by
    change r.p/2+d+(r.p/2-d) = r.p
    ring
  have hr : x-(x+y)/2 = d := by dsimp only [x,y]; ring
  obtain ⟨hd₀,hx,hz,h₁,h₂,h₃,hC,hF⟩ := hcharged
  have hy : y ≤ x := by dsimp only [x,y]; linarith
  have hL := h.bound_L hs
  have hl : 4/7 < b.L r := (rectThird_spec _ _ _ _ _ _).1.1.trans_lt hC
  have h₄ : b.late = true →
      ¬ FourthTest (b.L r) x y (third r) (b.W r) a₁ a₂ a₃ :=
    fun hlate hpass => (hF hlate).not_ge ((rectFourth_level_iff hC hL).mpr hpass)
  obtain ⟨hs₀,hs₁,hs₂,hs₃⟩ := LayerRect.fail_iff.mp
    (show ¬ LayerRect (b.L r) x y (third r) a₁ a₂ a₃ from
      fun hpass => hC.not_ge ((rectThird_level_iff hl hL).mpr hpass))
  have hf (hlate : b.late = true) := FourthTest.fail_iff.mp (h₄ hlate)
  have hd' := d_cover_ico j b.L_affine b.W_affine hs hgoodD
    (high := high) (fun i => by rw [he]; exact le_max_right _ _)
    hp hL hx hy hz hs₀ (fun hlate => (hf hlate).1)
  rw [hr] at hd'
  exact ⟨hd',t_cover_ico b.L_affine b.W_affine hs hgoodT hp hL hx.le hy hs₀ h₁ hs₁
      (fun hlate => (hf hlate).2.1),
    t_cover_ico b.L_affine b.W_affine hs hgoodT hp hL hx.le hy hs₀ h₂ hs₂
      (fun hlate => (hf hlate).2.2.1),
    t_cover_ico b.L_affine b.W_affine hs hgoodT hp hL hx.le hy hs₀ h₃ hs₃
      (fun hlate => (hf hlate).2.2.2)⟩

end
end Tri.Price

end PartPackWindowsGeometry

section PartAnglePadWindows

namespace Tri.Price

open Finset Tri.Angle LayerBox

theorem evaluated_admissible {b : Box} {high : Values} {D T : List Span}
    (g : Geometric b high D T) {n : ℕ} (h : n = T.length) (s : Point) (hs : UnitPoint s) :
    AdmissibleBands (univ : Finset (Fin n))
      (fun i => interp (T.get (i.cast h)).a s) (fun i => interp (T.get (i.cast h)).b s) := by
  have hLo (i : Fin n) := (g.tBounds _ (List.get_mem _ (i.cast h))).1
  have hMid (i : Fin n) := (g.tBounds _ (List.get_mem _ (i.cast h))).2.1
  have hHi (i : Fin n) := (g.tBounds _ (List.get_mem _ (i.cast h))).2.2
  have blo {f : Values} (hf : ∀ i, 2/7 ≤ f i) : 2/7 ≤ interp f s := by
    rw [← interp_const (2/7 : ℝ) s]
    exact interp_mono hs hf
  have bhi {f : Values} (hf : ∀ i, f i ≤ 3/7) : interp f s ≤ 3/7 := by
    rw [← interp_const (3/7 : ℝ) s]
    exact interp_mono hs hf
  refine ⟨fun i _ => ⟨blo (hLo i),bhi (fun j => (hMid i j).trans (hHi i j))⟩,
    fun i _ => ⟨blo (fun j => (hLo i j).trans (hMid i j)),bhi (hHi i)⟩,
    fun i _ => interp_mono hs (hMid i),realUniqueHit_of_ordered ?_⟩
  intro i _ j _ hij
  apply interp_mono hs
  exact List.Pairwise.rel_getElem_of_lt (i.cast h).isLt (j.cast h).isLt g.tChain hij

end Tri.Price

end PartAnglePadWindows

section PartPriceAngleProof

namespace Tri.Price
noncomputable section

def total (s : Bands) (f : Band → ℝ) : ℝ := (s.map f).sum

theorem total_nil (f : Band → ℝ) : total [] f = 0 := rfl

theorem total_cons (a : Band) (s : Bands) (f : Band → ℝ) :
    total (a :: s) f = f a + total s f := by simp [total]

theorem total_add (s : Bands) (f g : Band → ℝ) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => simp [total_nil]
  | cons a s ih => simp only [total_cons,ih]; ring

theorem onceSum_bound {n : ℕ} (hn : 0 < n) (a b : Band) (s : Bands) :
    8 * (n:ℝ)^4 * total s (mixed n a b) ≤ onceSum n a b s := by
  induction s with
  | nil => simp [total_nil, onceSum]
  | cons c s ih =>
    rw [total_cons, onceSum, Nat.add_eq, Nat.cast_add, mul_add]
    exact add_le_add (triple_bound hn a b c) ih

def pairMass (n : ℕ) (a : Band) (s : Bands) : ℝ :=
  total s (mixed n a a) + total s (fun b => total s (mixed n a b))

theorem pairMass_cons (n : ℕ) (a b : Band) (t : Bands) :
    pairMass n a (b::t) = mixed n a a b + mixed n b b a +
      2*total t (mixed n a b) + pairMass n a t := by
  simp only [pairMass,total_cons]
  rw [total_add t (fun c => mixed n a c b) (fun c => total t (mixed n a c))]
  rw [show (fun c => mixed n a c b) = mixed n a b by funext c; exact mixed_swap ..]
  rw [← mixed_cycle n b b a]
  ring

theorem pairSum_bound {n : ℕ} (hn : 0 < n) (a : Band) (s : Bands) :
    8 * (n:ℝ)^4 * pairMass n a s ≤ pairSum n a s := by
  induction s with
  | nil => simp [total_nil, pairMass,pairSum]
  | cons b t ih =>
    rw [pairMass_cons, pairSum]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [twice_bound hn a b, twice_bound hn b a, onceSum_bound hn a b t, ih]

def angleCube (n : ℕ) (s : Bands) : ℝ :=
  total s (fun a => total s (fun b => total s (mixed n a b)))

theorem angleCube_cons (n : ℕ) (a : Band) (t : Bands) :
    angleCube n (a::t) = mixed n a a a + 3 * pairMass n a t + angleCube n t := by
  simp only [angleCube, pairMass, total_cons]
  simp only [total_add]
  have h₁ : (fun b => mixed n a b a) = mixed n a a := by
    funext b
    exact mixed_swap ..
  have h₂ : (fun b => mixed n b a a) = mixed n a a := by
    funext b
    rw [mixed_comm n b a a, mixed_swap n a b a]
  have h₃ : (fun b => total t (mixed n b a)) = (fun b => total t (mixed n a b)) := by
    funext b
    rw [show mixed n b a = mixed n a b by funext c; exact mixed_comm ..]
  have h₄ : (fun b => total t (fun c => mixed n b c a)) =
      (fun b => total t (mixed n a b)) := by
    funext b
    rw [show (fun c => mixed n b c a) = mixed n a b by funext c; exact mixed_cycle ..]
  rw [h₁, h₂, h₃, h₄]
  ring

theorem angleSum_bound {n : ℕ} (hn : 0 < n) (s : Bands) :
    8 * (n:ℝ)^4 * angleCube n s ≤ angleSum n s := by
  induction s with
  | nil => simp [total_nil, angleCube,angleSum]
  | cons a t ih =>
    rw [angleCube_cons,angleSum]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [diag_bound hn a, pairSum_bound hn a t, ih]

end
end Tri.Price

end PartPriceAngleProof

section PartPriceEstimates

namespace Tri.Price
open Simd

theorem rootStep_pos {a v : ℕ} (ha : 0 < a) : 0 < rootStep v a := by
  unfold rootStep ceilRatio
  simp only [Nat.mul_eq, Nat.add_eq]
  have hv : 0 < a*a+v := by positivity
  exact Nat.div_pos (by omega) (by omega)

theorem rootStep_ge (v a : ℕ) (ha : 0 < a) : v ≤ (rootStep v a)^2 := by
  have h : (v:ℝ) ≤ (rootStep v a:ℝ)^2 := by
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have he : ((a:ℝ)*a+v)/(2*a) ≤ (rootStep v a : ℝ) := by
      simpa only [rootStep,Nat.mul_eq,Nat.add_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        (ceilRatio_ge (a := a*a+v) (d := 2*a) (by positivity))
    have := (div_le_iff₀ (by positivity : (0:ℝ)<2*a)).mp he
    nlinarith only [this, sq_nonneg ((rootStep v a:ℝ)-a)]
  exact_mod_cast h

theorem rad_ge (v n : ℕ) : v ≤ (rad v n)^2 := by
  unfold rad
  split
  next h => simp [Nat.eq_of_beq_eq_true h]
  next => exact rootStep_ge _ _ (rootStep_pos (rootStep_pos (Nat.succ_pos _)))

theorem endEstimate_mean (f : Frame) (V X : ℕ) :
    (endEstimate f V X).mean = firstMoment width 40 X f.w₁ := rfl

theorem endEstimate_ge (f : Frame) (V X : ℕ) :
    let s := (firstMoment width 40 X f.w₁ : ℝ)
    let q := (secondMoment width 40 X f.w₂ : ℝ)
    V / 1000 * (q * f.weight - s^2) ≤ ((endEstimate f V X).sigma:ℝ)^2 := by
  let s := firstMoment width 40 X f.w₁
  let q := secondMoment width 40 X f.w₂
  let v := q * f.weight - s*s
  let m := ceilRatio (V*v) 1000
  have hr : (m:ℝ) ≤ (rad m (f.scale*f.weight):ℝ)^2 := by exact_mod_cast rad_ge m (f.scale*f.weight)
  have hv : (q:ℝ) * f.weight - (s:ℝ)^2 ≤ (v:ℝ) := by
    simpa only [Nat.cast_mul,pow_two] using nat_sub_bound (q*f.weight) (s*s)
  have hm : (V:ℝ)*v/1000 ≤ (m:ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (ceilRatio_ge (a := V*v) (d := 1000) (by norm_num))
  refine le_trans ?_ (hm.trans hr)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by norm_num)

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

theorem at_unit {a d : ℕ} (hd : 0 < d) :
    (a:ℝ)/d ≤ (ceilRatio (unit*a) d : ℝ) / unit := by
  rw [le_div_iff₀ unit_pos, div_mul_eq_mul_div, mul_comm]
  simpa only [Nat.cast_mul] using ceilRatio_ge (a := unit*a) hd

theorem angleMean_ge {N : ℕ} (hN : 0 < N) (xs : Estimates) :
    angleCube N (angleTerms xs) ≤
      (ceilRatio (unit * angleSum N (angleTerms xs)) (8*(N*N*(N*N))) : ℝ) / unit := by
  refine le_trans ?_ (at_unit (by positivity))
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  convert angleSum_bound hN (angleTerms xs) using 1
  ring

noncomputable def spread (N : ℕ) (xs : Estimates) : ℝ :=
  ((angleSums xs).1:ℝ)/N

noncomputable def squares (N : ℕ) (xs : Estimates) : ℝ :=
  ((angleSums xs).2:ℝ)/(N:ℝ)^2

noncomputable def angleError (N : ℕ) (xs : Estimates) : ℝ :=
  27/2 * (107/100 * (spread N xs)^2 +
   (107/100*(xs.length:ℝ)+41/200)/2 * squares N xs)

theorem angleError_ge {N : ℕ} (hN : 0 < N) (xs : Estimates) :
    angleError N xs ≤
      (ceilRatio (unit * 27 * (2140*((angleSums xs).1*(angleSums xs).1) +
      (205+1070*xs.length)*(angleSums xs).2)) (4000*(N*N)) : ℝ) / unit := by
  rw [mul_assoc unit]
  refine le_trans ?_ (at_unit (by positivity))
  unfold angleError spread squares
  push_cast
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  exact le_of_eq (by field_simp; ring)

theorem angles_mean_ge {N : ℕ} (hN : 0 < N) (U : ℕ) (xs : Estimates) :
    angleCube N (angleTerms xs) + angleError N xs ≤
      ((angles N U xs).1:ℝ) / unit := by
  simpa only [angles,Nat.mul_eq,Nat.add_eq,Nat.cast_add,add_div] using
    by exact add_le_add (angleMean_ge hN xs) (angleError_ge hN xs)

theorem angles_rms_ge {N : ℕ} (hN : 0 < N) (U : ℕ) (xs : Estimates) :
    27/2 * (107/100) * ((U:ℝ)/N) * spread N xs ≤
      ((angles N U xs).2:ℝ) / unit := by
  simp only [angles,Nat.mul_eq,Nat.add_eq]
  rw [mul_assoc unit, mul_assoc unit]
  refine le_trans ?_ (at_unit (by positivity))
  unfold spread
  push_cast
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  exact le_of_eq (by field_simp; ring)

end Tri.Price

end PartPriceEstimates

section PartSimdEstimates

namespace Tri.Price

open Simd LayerBox

namespace Valid

variable {b : Box} (hb : Valid b)
    (hc : b.row.center ≤ 65536) {x : Vertex → ℕ} (hx : Fit x)
    {f : Vertex → ℝ} (hf : ∀ i, (x i:ℝ)/b.scale = f i)

include hb hc hx hf

theorem end_mean :
    ((endEstimate (frame b) b.variance (vec x)).mean : ℝ) / b.full =
      interp f b.mean :=
  hb.mean_real hc hx hf

theorem end_sigma :
    (b.variance:ℝ)/1000 * interp (fun i => (f i-interp f b.mean)^2) b.mean ≤
      ((endEstimate (frame b) b.variance (vec x)).sigma:ℝ)^2 / (b.full:ℝ)^2 := by
  rw [← hb.var_real hc hx hf,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (endEstimate_ge _ _ _) (sq_nonneg _)

end Valid
end Tri.Price

end PartSimdEstimates

section PartSimdReads

namespace Tri.Price
open Simd LayerBox

def EndBound (b : Box) (a : End) (f : Values) : Prop :=
  (a.mean:ℝ)/b.full = interp f b.mean ∧
    (b.variance:ℝ)/1000 * interp (fun i => (f i - interp f b.mean)^2) b.mean ≤
    (a.sigma:ℝ)^2 / (b.full:ℝ)^2

def BandBound (b : Box) (e : End × End) (I : Span) : Prop :=
  EndBound b e.1 I.a ∧ EndBound b e.2 I.b

theorem Valid.scale_ok {b : Box} (hb : Valid b) : Win.ScaleOK b.scale :=
  ⟨hb.pos,hb.size,Valid.dvd⟩

namespace Win

variable {b : Box} {X : ℕ} {f : Values} {bs : Bands} {ws : List Span}

theorem Word.fit (hw : Word b.scale X f) (hb : Valid b) (hf : ∀ i, f i ≤ 1) :
    ∃ v, X = vec v ∧ Fit v ∧ ∀ i, (v i:ℝ)/b.scale = f i := by
  obtain ⟨v,he,_,hv⟩ := hw
  refine ⟨v,he,fun i => ?_,hv⟩
  have h₁ : (v i:ℝ)/b.scale ≤ 1 := (hv i).le.trans (hf i)
  have h₂ : v i ≤ b.scale := by exact_mod_cast (div_le_one hb.scale_ok.real).mp h₁
  exact h₂.trans hb.size

theorem Word.end_bound (hw : Word b.scale X f) (hb : Valid b)
    (hc : b.row.center ≤ 65536) (hf : ∀ i, f i ≤ 1) :
    EndBound b (endEstimate (frame b) b.variance X) f := by
  obtain ⟨v,rfl,hv,he⟩ := hw.fit hb hf
  exact ⟨hb.end_mean hc hv he,hb.end_sigma hc hv he⟩

theorem Word.high (hw : Word b.scale X f) (hb : Valid b)
    (hf : ∀ i, f i ≤ 1) (i : Vertex) :
    f i ≤ ((vmax X * b.weight : ℕ):ℝ) / b.full := by
  obtain ⟨v,rfl,hv,he⟩ := hw.fit hb hf
  have hp : 0 < (b.weight : ℝ) := by exact_mod_cast b.weight_pos
  rw [Box.full,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hp.ne',← he]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le_vmax hv i) (Nat.cast_nonneg _)

theorem Reads.estimates (hr : Reads b.scale bs ws) (hb : Valid b)
    (hc : b.row.center ≤ 65536)
    (hs : ∀ I ∈ ws, ∀ i, I.a i ≤ 1 ∧ I.b i ≤ 1) :
    List.Forall₂ (BandBound b) (Price.estimates (frame b) b.variance bs) ws := by
  unfold Reads at hr
  unfold Price.estimates
  induction hr with
  | nil => exact List.Forall₂.nil
  | cons h _ ih =>
    have h₀ := hs _ List.mem_cons_self
    exact List.Forall₂.cons
      ⟨h.1.end_bound hb hc (fun i => (h₀ i).1),h.2.end_bound hb hc (fun i => (h₀ i).2)⟩
      (ih (fun I hI => hs I (List.mem_cons_of_mem _ hI)))

private theorem length_word_cons (u : ℕ × ℕ) (bs : Bands) :
    lengthWord (u::bs) = u.2-u.1 + lengthWord bs := by
  let op (t : ℕ) (x : ℕ × ℕ) := t + (x.2-x.1)
  have aux (a : ℕ) : bs.foldl op a = a + bs.foldl op 0 := by
    induction bs generalizing a with
    | nil => simp
    | cons v vs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih,ih (op 0 v)]
      simp only [op,zero_add,add_assoc]
  change bs.foldl op (0+(u.2-u.1)) = u.2-u.1 + bs.foldl op 0
  rw [zero_add,aux]

private theorem sum_width_le (i : Vertex) {a : ℝ} (ha : a ≤ 1)
    (hu : ∀ I ∈ ws, a ≤ I.a i ∧ I.b i ≤ 1)
    (hp : ws.Pairwise (fun I J => I.b ≤ J.a)) :
    (ws.map (fun I => I.b i - I.a i)).sum ≤ 1-a := by
  induction ws generalizing a with
  | nil => simp [ha]
  | cons u us ih =>
    obtain ⟨hl,hh⟩ := hu u List.mem_cons_self
    obtain ⟨hp,hp'⟩ := List.pairwise_cons.mp hp
    have ht := ih hh (fun I hI => ⟨hp I hI i,(hu I (List.mem_cons_of_mem _ hI)).2⟩) hp'
    rw [List.map_cons,List.sum_cons]
    linarith

theorem Reads.length_word (hr : Reads b.scale bs ws) (hb : Valid b)
    (hu : ∀ I ∈ ws, I.a ≤ I.b ∧ ∀ i, I.b i ≤ 1)
    (hp : ws.Pairwise (fun I J => I.b ≤ J.a)) :
    Word b.scale (lengthWord bs) (fun i => (ws.map (fun I => I.b i - I.a i)).sum) ∧
      ∀ i, (ws.map (fun I => I.b i - I.a i)).sum ≤ 1 := by
  unfold Reads at hr
  induction hr with
  | nil => exact ⟨(Word.zero _).eq (by simp),fun _ => by simp⟩
  | @cons u I vs ts h ht ih =>
    obtain ⟨hI,hbI⟩ := hu I List.mem_cons_self
    obtain ⟨ho,hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨hz,_⟩ := ih (fun J hj => hu J (List.mem_cons_of_mem _ hj)) hp
    have hle (i : Vertex) :
        I.b i-I.a i + (ts.map (fun J => J.b i-J.a i)).sum ≤ 1 := by
      have h₀ := h.1.nonneg i
      have h₁ := sum_width_le (ws:=ts) i (hbI i)
        (fun J hj => ⟨ho J hj i,(hu J (List.mem_cons_of_mem _ hj)).2 i⟩) hp
      linarith
    simp only [length_word_cons,List.map_cons,List.sum_cons]
    exact ⟨(h.2.sub h.1 hb.scale_ok hI).add hz hb.scale_ok
      (fun i => (hle i).trans (by norm_num)),hle⟩

theorem Reads.width_bound (hr : Reads b.scale bs ws) (hb : Valid b)
    (hu : ∀ I ∈ ws, I.a ≤ I.b ∧ ∀ i, I.b i ≤ 1)
    (hp : ws.Pairwise (fun I J => I.b ≤ J.a)) (i : Vertex) :
    (ws.map (fun I => I.b i-I.a i)).sum ≤
      ((vmax (lengthWord bs) * b.weight : ℕ):ℝ) / b.full := by
  obtain ⟨hw,hh⟩ := hr.length_word hb hu hp
  exact hw.high hb hh i

end Win
end Tri.Price

end PartSimdReads

section PartPackWindowsChecked

namespace Tri.Price
open LayerBox

noncomputable section

def Box.dTop (b : Box) : ℝ :=
  ((vmax (dBands (frame b)).1*b.weight:ℕ):ℝ)/b.full

variable {b : Box} {high : Values} {D T : List Span}

theorem Valid.radius (h : Valid b) : (b.rNumer:ℝ)/b.full = b.lo.p/2 := by
  have hn : 0 < (b.n:ℝ) := Nat.cast_pos.mpr h.npos
  have hd : 0 < (b.row.den:ℝ) := Nat.cast_pos.mpr h.den
  have hw : 0 < (b.weight:ℝ) := Nat.cast_pos.mpr b.weight_pos
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  simp only [Box.rNumer,Box.full,Box.scale,Box.lo,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem Valid.lo_small (h : Valid b) : b.lo.p/2 ≤ 1 := by
  change ((b.p₀:ℝ)/scale)/2 ≤ 1
  have hl : b.p₀ ≤ 2*scale := by
    have hh := h.kp
    have h₁ := h.ordP
    unfold budget at hh
    unfold scale
    omega
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ hs,one_mul]
  exact_mod_cast hl

theorem Valid.lo_le (h : Valid b) {s : Point} (hs : UnitPoint s) :
    b.lo.p ≤ (b.atPoint s).p := by
  have hp : b.lo.p ≤ b.hi.p :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h.ordP) (Nat.cast_nonneg _)
  change b.lo.p ≤ edge s.p b.lo.p b.hi.p
  unfold edge
  linarith [mul_le_mul_of_nonneg_left hp hs.2.1.1]

private theorem pos_of_reads {N : ℕ} {bs : Bands} {Is : List Span}
    (hh : Win.Reads N bs Is) (h : Is ≠ []) : bs.isEmpty = false := by
  unfold Win.Reads at hh
  cases hh with
  | nil => contradiction
  | cons => rfl

theorem Geometric.d_positive (g : Geometric b high D T) (hd : D ≠ []) :
    (dBands (frame b)).2.isEmpty = false := by
  exact pos_of_reads g.dRead hd

theorem Geometric.t_positive (g : Geometric b high D T) (ht : T ≠ []) :
    (tBands (frame b)).isEmpty = false := by
  exact pos_of_reads g.tRead ht

theorem Geometric.noCharge (g : Geometric b high D T) (he : D=[] ∨ T=[])
    {s : Point} (hs : UnitPoint s) {d a₁ a₂ a₃ : ℝ} : ¬ Charged b s d a₁ a₂ a₃ := by
  intro hc
  obtain ⟨hd,ht,_⟩ := g.cover hs hc
  rw [mem_evaluated] at hd ht
  rcases he with h|h
  · simp [h] at hd
  · simp [h] at ht

theorem Geometric.checked (g : Geometric b high D T) (hb : Valid b)
    (hc : checkedCell b < whole) (hd : D ≠ []) (ht : T ≠ []) :
    b.dTop < b.lo.p/2 ∧ checkedCell b = b.multiply
      (joint (frame b) b.full b.variance b.rNumer (dBands (frame b)) (tBands (frame b))) := by
  have hde := g.d_positive hd
  have hte := g.t_positive ht
  simp only [checkedCell,hde,hte,Bool.false_eq_true,ite_false] at hc ⊢
  split at hc
  · exact False.elim ((lt_irrefl _) hc)
  rename_i hn
  rw [ite_eq_right hn]
  refine ⟨?_,rfl⟩
  have hv : vmax (dBands (frame b)).1*b.weight < b.rNumer :=
    lt_of_not_ge (fun h => hn (Nat.ble_eq.mpr h))
  unfold Box.dTop
  rw [← hb.radius]
  exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hb.full_pos)).mpr (Nat.cast_lt.mpr hv)

theorem Geometric.d_bound (g : Geometric b high D T) (hb : Valid b)
    (I : Span) (hI : I ∈ D) (i : Vertex) :
    0 ≤ I.a i ∧ I.a i ≤ I.b i ∧ I.b i ≤ b.dTop := by
  obtain ⟨ha,hm,hh⟩ := g.dBounds I hI
  exact ⟨ha i,hm i,(hh i).trans (g.highWord.high hb g.highLe i)⟩

theorem Geometric.t_bound (g : Geometric b high D T)
    (I : Span) (hI : I ∈ T) (i : Vertex) :
    2/7 ≤ I.a i ∧ I.a i ≤ I.b i ∧ I.b i ≤ 3/7 := by
  obtain ⟨ha,hm,hh⟩ := g.tBounds I hI
  exact ⟨ha i,hm i,hh i⟩

end
end Tri.Price

end PartPackWindowsChecked

section PartPackWindowsBoundary

namespace Tri.Price
open LayerBox LayerPolicy MeasureTheory

noncomputable section

/-- The closed facets use the same strict level tests as the charged event. -/
def ClosedCharge (b : Box) (s : Point) (d a₁ a₂ a₃ : ℝ) : Prop :=
  let r := b.atPoint s
  let x := r.p/2+d
  let y := r.p/2-d
  let z := third r
  0 ≤ d ∧ x ≤ 5/24 ∧ z ≤ y ∧ a₁ ∈ Angle.sourceBand ∧
    a₂ ∈ Angle.sourceBand ∧ a₃ ∈ Angle.sourceBand ∧
    rectThird x y z a₁ a₂ a₃ < b.L r ∧
    (b.late = true → rectFourth x y z (b.W r) a₁ a₂ a₃ < b.L r)

variable {b : Box} {s : Point} {d a₁ a₂ a₃ : ℝ}

theorem Charged.closed (h : Charged b s d a₁ a₂ a₃) : ClosedCharge b s d a₁ a₂ a₃ := by
  obtain ⟨h₀,hx,hz,h₁,h₂,h₃,hrest⟩ := h
  exact ⟨h₀,hx.le,hz.le,Set.Ico_subset_Icc_self h₁,Set.Ico_subset_Icc_self h₂,
    Set.Ico_subset_Icc_self h₃,hrest⟩

theorem ClosedCharge.open_facets (h : ClosedCharge b s d a₁ a₂ a₃)
    (hx : d ≠ 5/24-(b.atPoint s).p/2)
    (hz : d ≠ (b.atPoint s).p/2-third (b.atPoint s))
    (h₁ : a₁ ≠ 3/7) (h₂ : a₂ ≠ 3/7) (h₃ : a₃ ≠ 3/7) :
    Charged b s d a₁ a₂ a₃ := by
  obtain ⟨h₀,hu,hv,ha,hb,hc,hrest⟩ := h
  exact ⟨h₀,hu.lt_of_ne (fun he => hx (by linarith)),
    hv.lt_of_ne (fun he => hz (by linarith)),
    ⟨ha.1,ha.2.lt_of_ne h₁⟩,⟨hb.1,hb.2.lt_of_ne h₂⟩,⟨hc.1,hc.2.lt_of_ne h₃⟩,hrest⟩

/-- At fixed outer coordinates only two d-values and three lines in the
source plane were removed. This holds for arbitrary atomless marginals. -/
theorem charge_ae (b : Box) (s : Point)
    (μ ν τ : Measure ℝ) [NullSingletonClass μ] [NullSingletonClass ν] [NullSingletonClass τ] :
    ∀ᵐ d ∂μ, ∀ᵐ a₁ ∂ν, ∀ᵐ a₂ ∂τ,
      ClosedCharge b s d a₁ a₂ (1-a₁-a₂) ↔ Charged b s d a₁ a₂ (1-a₁-a₂) := by
  filter_upwards [μ.ae_ne (5/24-(b.atPoint s).p/2),
    μ.ae_ne ((b.atPoint s).p/2-third (b.atPoint s))] with d hx hz
  filter_upwards [ν.ae_ne (3/7)] with a₁ h₁
  filter_upwards [τ.ae_ne (3/7),τ.ae_ne (1-a₁-3/7)] with a₂ h₂ h₃
  exact ⟨fun h => h.open_facets hx hz h₁ h₂ (fun he => h₃ (by linarith)),Charged.closed⟩

theorem Geometric.cover_ae {high : Values} {D T : List Span}
    (g : Geometric b high D T) (hs : UnitPoint s)
    (μ ν τ : Measure ℝ) [NullSingletonClass μ] [NullSingletonClass ν] [NullSingletonClass τ] :
    ∀ᵐ d ∂μ, ∀ᵐ a₁ ∂ν, ∀ᵐ a₂ ∂τ, ClosedCharge b s d a₁ a₂ (1-a₁-a₂) →
      d ∈ evaluated D s ∧ a₁ ∈ evaluated T s ∧ a₂ ∈ evaluated T s ∧
        1-a₁-a₂ ∈ evaluated T s := by
  filter_upwards [charge_ae b s μ ν τ] with d hd
  filter_upwards [hd] with a₁ h₁
  filter_upwards [h₁] with a₂ h₂
  exact fun h => g.cover hs (h₂.mp h)

theorem level_failure {x y z w a c d L : ℝ} {late : Bool} (hL : L ≤ 5/8) :
    (rectThird x y z a c d < L ∧ (late = true → rectFourth x y z w a c d < L)) ↔
    (4/7 < L ∧ ¬ LayerRect L x y z a c d ∧ (late = true → ¬ FourthTest L x y z w a c d)) := by
  constructor
  · rintro ⟨h₃,h₄⟩
    have hl := (rectThird_spec x y z a c d).1.1.trans_lt h₃
    exact ⟨hl,fun h => h₃.not_ge ((rectThird_level_iff hl hL).mpr h),
      fun hlate h => (h₄ hlate).not_ge ((rectFourth_level_iff h₃ hL).mpr h)⟩
  · rintro ⟨hl,h₃,h₄⟩
    have hc : rectThird x y z a c d < L :=
      lt_of_not_ge (fun h => h₃ ((rectThird_level_iff hl hL).mp h))
    exact ⟨hc,fun hlate => lt_of_not_ge (fun h => h₄ hlate ((rectFourth_level_iff hc hL).mp h))⟩

end
end Tri.Price

end PartPackWindowsBoundary

section PartAnglePadCharge

namespace Tri.Price

open Finset Angle LayerBox TripleSwitch

noncomputable section

/-- Normalized, symmetrized mass with an arbitrary angular test. -/
def gridMass (n : ℕ) (f : PrimeTriple → ℝ) :=
  (∑ p ∈ allTriangleIndices n, f p * trianglePolyMass n p)/6

theorem gridMass_add (n : ℕ) (f g : PrimeTriple → ℝ) :
    gridMass n (fun p => f p + g p) = gridMass n f + gridMass n g := by
  simp only [gridMass,add_mul,sum_add_distrib,add_div]

theorem gridMass_nonpos {n : ℕ} {f : PrimeTriple → ℝ}
    (h : ∀ p ∈ allTriangleIndices n, f p ≤ 0) : gridMass n f ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun p hp => ?_) (by norm_num)
  exact mul_nonpos_of_nonpos_of_nonneg (h p hp) (div_nonneg (cost_nonneg n p) (sq_nonneg _))

def Witness (b : Box) (s : Point) (d θ : ℝ) (n : ℕ) (p : PrimeTriple) : Prop :=
  ∃ a₁ a₂ a₃, |nodeExponent n p.1 - a₁| ≤ θ ∧
    |nodeExponent n p.2.1 - a₂| ≤ θ ∧ |nodeExponent n p.2.2 - a₃| ≤ θ ∧
    Charged b s d a₁ a₂ a₃

def ClosedWitness (b : Box) (s : Point) (d θ : ℝ) (n : ℕ) (p : PrimeTriple) : Prop :=
  ∃ a₁ a₂ a₃, |nodeExponent n p.1 - a₁| ≤ θ ∧
    |nodeExponent n p.2.1 - a₂| ≤ θ ∧ |nodeExponent n p.2.2 - a₃| ≤ θ ∧
    ClosedCharge b s d a₁ a₂ a₃

private theorem near_of_mem {ι : Type*} {I : Finset ι} {l r : ι → ℝ} {x a θ : ℝ}
    (ha : a ∈ realBands I l r) (hx : |x-a| ≤ θ) : Near I l r θ x := by
  obtain ⟨i,hi,h₁,h₂⟩ := mem_realBands.mp ha
  exact ⟨i,hi,by linarith [abs_le.mp hx],by linarith [abs_le.mp hx]⟩

variable {b : Box} {high : Values} {D T : List Span} {s : Point} {d θ : ℝ} {n : ℕ}

theorem Geometric.grid_le (g : Geometric b high D T) (hs : UnitPoint s)
    (hn : 0 < n) (ht : 0 ≤ θ) (hu : θ+1/(n:ℝ) ≤ 1)
    (f : PrimeTriple → ℝ) (hmax : ∀ p ∈ allTriangleIndices n, f p ≤ 1)
    (hsupp : ∀ p ∈ allTriangleIndices n, 0 < f p → Witness b s d θ n p) :
    gridMass n f ≤ (evaluated D s).indicator
      (fun _ => bandAngle (evaluated T s) + meshError n T.length θ) d := by
  by_cases hd : d ∈ evaluated D s
  · rw [Set.indicator_of_mem hd]
    have hA := evaluated_admissible g rfl s hs
    have h := triangle_near_le hA hn ht hu f hmax
    simp only [card_univ,Fintype.card_fin] at h
    apply h
    intro p hp hfp
    obtain ⟨a₁,a₂,a₃,e₁,e₂,e₃,H⟩ := hsupp p hp hfp
    obtain ⟨_,h₁,h₂,h₃⟩ := g.cover hs H
    exact ⟨near_of_mem h₁ e₁,near_of_mem h₂ e₂,near_of_mem h₃ e₃⟩
  rw [Set.indicator_of_notMem hd]
  refine gridMass_nonpos fun p hp => le_of_not_gt fun hfp => ?_
  obtain ⟨a₁,a₂,a₃,_,_,_,H⟩ := hsupp p hp hfp
  exact hd (g.cover hs H).1

end
end Tri.Price

end PartAnglePadCharge
