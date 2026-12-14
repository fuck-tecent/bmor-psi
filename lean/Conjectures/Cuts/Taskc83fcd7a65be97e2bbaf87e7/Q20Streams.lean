import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck

/-! Split the initial part of the histogram into three subsequences.
The bounds n ≤ 2^24, w ≥ 24 keep each multiplicity and its first
moment below 2^(3*w) - 1. Adapted from the four-way statistics of
wanyank, Task0ad539d62a93ecfbfe274a9d, commit be18a54a4, under Apache-2.0. -/

namespace QuadAP.Q20Three

open Finset PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.ScalarLayers PrimePowerAP.ClassProduct

def lane3 (w n r x : ℕ) := slice (3*w) n (w*r) w x

def step (w len x u : ℕ) {α : Type} (next : ℕ → ℕ → α) : ℕ → ℕ → ℕ → α
  | 0, t, s => next t s
  | r+1, t, s =>
    force (Nat.mod (lane3 w len r x) (u*u)) fun z =>
    force (Nat.mod z u) fun hits =>
    step w len x u next r (t+hits) (s+r*hits+3*(z/u))

def read3 (w n x : ℕ) {α : Type} (next : ℕ → ℕ → α) :=
  force (trim w n x) fun z => step w ((n+2)/3) z ((1 <<< (3*w))-1) next 3 0 0

theorem lane3_eq {w n r : ℕ} (hw : 0<w) (hr : r<3) (f : ℕ→ℕ) (hf : Fits w (3*n) f) :
    lane3 w n r (packed w (3*n) f) = packed (3*w) n (fun j => f (3*j+r)) := by
  let g := fun j => packed w 3 (fun v => f (3*j+v))
  have blockfit (i : ℕ) (hi : i<n) : Fits w 3 (fun v => f (3*i+v)) :=
    fun v hv => hf _ (by omega)
  have gf : Fits (3*w) n g := fun i hi => (show g i < 2^(w*3) from packed_lt w 3 _ (blockfit i hi)).trans_eq
    (by rw [Nat.mul_comm w 3])
  have packs : packed (3*w) n g = packed w (3*n) f := by
    rw [Nat.mul_comm 3 w]; exact nest w 3 n f
  rw [← packs, lane3, slice_eq (by omega) _ _ _ gf (by nlinarith only [Nat.succ_le_of_lt hr,hw])]
  apply pack_congr
  intro i hi
  exact lane_word w 3 _ (blockfit i hi) hr

def stat (w m x r : ℕ) := stats (3*w) (lane3 w m r x)
def hits (w m x i : ℕ) := ∑ r ∈ range i, (stat w m x r).1
def weights (w m x i : ℕ) := ∑ r ∈ range i, (r*(stat w m x r).1+3*(stat w m x r).2)

theorem step_eq {α : Type} (w m x : ℕ) (next : ℕ→ℕ→α) (i t s : ℕ) :
    step w m x ((1 <<< (3*w))-1) next i t s=next (t+hits w m x i) (s+weights w m x i) := by
  induction i generalizing t s with
  | zero => simp [step,hits,weights]
  | succ i ih =>
    rw [step,force_eq,force_eq,ih]
    simp only [hits,weights,sum_range_succ,stat,stats]
    congr 1 <;> omega

theorem low {w n len : ℕ} (hw : 24≤w) (up : w≤26) (hn : n≤len) (short : len≤2^24)
    (offset : ℕ) (f : ℕ→ℕ) (fit : Fits w len f) :
    offset * hits w ((n+2)/3) (trim w n (packed w len f)) 3 +
        weights w ((n+2)/3) (trim w n (packed w len f)) 3 = moment offset f n := by
  let m := (n+2)/3
  let g := fun i => if i<n then f i else 0
  have nm : n≤3*m := by dsimp [m]; omega
  have mcap : m≤5592406 := by dsimp [m]; omega
  have gsmall (i : ℕ) : g i < 2^w := by
    dsimp [g]; split_ifs with h
    · exact fit i (h.trans_le hn)
    · exact Nat.two_pow_pos _
  have pad : packed w (3*m) g = packed w n f := padded w n _ f nm
  have hM : 2^72 ≤ 2^(3*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW : 2^w ≤ 2^26 := Nat.pow_le_pow_right (by decide) up
  have readr {r : ℕ} (hr : r<3) : stat w m (packed w (3*m) g) r =
      (total (fun i => g (3*i+r)) m,total (fun i => i*g (3*i+r)) m) := by
    rw [stat,lane3_eq (by omega) hr _ (fun i _ => gsmall i)]
    apply stats_eq
    · have le := total_cap (n:=m) (L:=2^26) (fun i _ => (gsmall (3*i+r)).le.trans hW)
      have cap := le.trans (Nat.mul_le_mul_right _ mcap)
      omega
    · have le := total_cap (n:=m) (L:=5592406*2^26)
        (fun i hi => Nat.mul_le_mul (hi.le.trans mcap) ((gsmall (3*i+r)).le.trans hW))
      have cap := le.trans (Nat.mul_le_mul_right _ mcap)
      omega
  rw [cut_zero f fit hn, ← pad]
  simp only [hits, weights, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ r ∈ range 3, ∑ j ∈ range m, (offset+(3*j+r))*g (3*j+r) := by
      apply sum_congr rfl
      intro r hr
      rw [readr (mem_range.mp hr)]
      simp only [total,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ i ∈ range (3*m), (offset+i)*g i := by rw [regroup 3 m,Finset.sum_comm]
    _ = moment offset f n := by
      obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le nm
      rw [ed,sum_range_add]
      have zero : (∑ i ∈ range d, (offset+(n+i))*g (n+i))=0 :=
        sum_eq_zero fun i _ => by simp [g]
      rw [zero,add_zero]
      exact sum_congr rfl fun i hi => by simp only [g,mem_range.mp hi,ite_true]

theorem read3_eq {w n len : ℕ} (hw : 24≤w) (up : w≤26) (hn : n≤len) (short : len≤2^24)
    (f : ℕ→ℕ) (fit : Fits w len f) {α : Type} (next : ℕ→ℕ→α) :
    read3 w n (packed w len f) next = next (total f n) (moment 0 f n) := by
  rw [read3, force_eq, step_eq, Nat.zero_add, Nat.zero_add]
  have a := low hw up hn short 0 f fit
  have b := low hw up hn short 1 f fit
  rw [zero_mul,zero_add] at a
  rw [a]
  simp only [moment,zero_add] at a
  simp only [one_mul,moment,add_mul,sum_add_distrib] at b
  apply congrArg (fun t => next t (moment 0 f n))
  unfold total
  omega


theorem agree {w n len : ℕ} (hw : 24≤w) (up : w≤26) (hn : n≤len) (short : len≤2^24)
    (f : ℕ→ℕ) (fit : Fits w len f) {α : Type} (next : ℕ→ℕ→α) :
    read3 w n (packed w len f) next =
      PrimePowerAP.JointMoments.withStats w n (packed w len f) next := by
  have h := lowMoment_eq hw up hn short 0 f fit
  rw [PrimePowerAP.JointMoments.low_eq, zero_mul, zero_add] at h
  rw [read3_eq hw up hn short _ fit, PrimePowerAP.JointMoments.withStats_eq,
    PrimePowerAP.JointMoments.hits_eq hw up hn short _ fit, h]
  rfl

end QuadAP.Q20Three

/-! Compute the bit planes of the lane number in descending order. Each plane is
the exclusive disjunction of the preceding plane and its one-block translate.
The packed arithmetic follows wanyank, Task0ad539d62a93ecfbfe274a9d, commit
be18a54a4, under Apache-2.0. -/

namespace QuadAP.Q20Plane

open PrimePowerAP.WordOps PrimePowerAP.MomentWords

def plane (d w : ℕ) := mask (2*w) (2^d) w <<< w

theorem plane_bit {i j w : ℕ} (hw : 0 < w) (hj : j < 2*w) (d : ℕ) :
    (plane d w).testBit (2*w*i+j) = decide (i < 2^d ∧ w ≤ j) := by
  let f := fun _ : ℕ => (2^w-1) <<< w
  have fit : Fits (2*w) (2^d) f := by
    intro _ _
    unfold f
    rw [Nat.shiftLeft_eq, two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      (Nat.two_pow_pos _)
  have eq : plane d w = packed (2*w) (2^d) f := by
    unfold plane f
    simp only [mask_eq _ _ _ (by omega : 0 < 2*w), Nat.shiftLeft_eq, pack_scale]
  rw [eq]
  by_cases hi : i < 2^d
  · rw [packed, word_testBit f fit hi hj]
    simp [f, hi, Nat.testBit_two_pow_sub_one, show j-w < w by omega]
  · have hu : 2*w * 2^d ≤ 2*w*i+j :=
      (Nat.mul_le_mul_left _ (not_lt.mp hi)).trans (Nat.le_add_right _ _)
    rw [packed, high_bit f fit hu]
    simp [hi]

theorem plane_step {w : ℕ} (hw : 0 < w) (d : ℕ) :
    plane (d+1) w = plane d (2*w) ^^^ (plane d (2*w) >>> w) := by
  apply Nat.eq_of_testBit_eq
  intro t
  let i := t / (2*(2*w))
  let j := t % (2*(2*w))
  have hj : j < 2*(2*w) := Nat.mod_lt _ (by omega)
  have ht : 2*(2*w)*i+j = t := Nat.div_add_mod t _
  have low : (plane (d+1) w).testBit (2*(2*w)*i+j) =
      decide (i < 2^d ∧ ((w ≤ j ∧ j < 2*w) ∨ 3*w ≤ j)) := by
    by_cases h : j < 2*w
    · rw [show 2*(2*w)*i+j = 2*w*(2*i)+j by ring, plane_bit hw h, pow_succ]
      apply decide_eq_decide.mpr
      omega
    · have e : 2*(2*w)*i+j = 2*w*(2*i+1)+(j-2*w) := by
        rw [Nat.mul_add, Nat.mul_one, show 2*w*(2*i) = 2*(2*w)*i by ring]
        omega
      rw [e, plane_bit hw (by omega), pow_succ]
      apply decide_eq_decide.mpr
      omega
  have high : (plane d (2*w)).testBit (w+(2*(2*w)*i+j)) =
      decide (i < 2^d ∧ (w ≤ j ∧ j < 3*w)) := by
    by_cases h : j < 3*w
    · rw [show w+(2*(2*w)*i+j) = 2*(2*w)*i+(w+j) by ring,
        plane_bit (by omega) (by omega)]
      apply decide_eq_decide.mpr
      omega
    · have e : w+(2*(2*w)*i+j) = 2*(2*w)*(i+1)+(j-3*w) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [e, plane_bit (by omega) (by omega)]
      apply decide_eq_decide.mpr
      omega
  rw [← ht, low, Nat.testBit_xor, Nat.testBit_shiftRight, high, plane_bit (by omega) hj]
  by_cases hi : i < 2^d
  · by_cases h1 : w ≤ j
    · by_cases h2 : 2*w ≤ j
      · by_cases h3 : 3*w ≤ j
        · simp [hi, h1, h2, h3, not_lt.mpr h3]
        · simp [hi, h1, h2, h3, not_lt.mpr h2, not_le.mp h3]
      · simp [hi, h1, h2, show ¬3*w ≤ j by omega, show j < 3*w by omega, not_le.mp h2]
    · simp [hi, h1, show ¬2*w ≤ j by omega, show ¬3*w ≤ j by omega]
  · simp [hi]

theorem blend {w : ℕ} (hw : 0 < w) (d x : ℕ) :
    x &&& plane d w = upperDigits d w x := by
  rw [upperDigits_ok _ _ _ hw, PrimePowerAP.LaneTools.slice, Nat.one_shiftLeft, plane]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : w ≤ j
  · simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le,
      h, decide_true, Bool.true_and, Nat.add_sub_of_le h]
  · simp [h]

private theorem base (w : ℕ) (hw : 0 < w) :
    ((1 <<< w) - 1) <<< w = plane 0 w := by
  rw [plane, pow_zero, mask_eq _ _ _ (by omega)]
  simp [packed, PrimePowerAP.Packing.word, Nat.one_shiftLeft]

def planes : ℕ → ℕ → ℕ
  | 0, w => ((1 <<< w)-1) <<< w
  | d+1, w => let upper := planes d (2*w); upper ^^^ (upper >>> w)

theorem planes_eq (d w : ℕ) (hw : 0 < w) : planes d w = plane d w := by
  induction d generalizing w with
  | zero => exact base w hw
  | succ d ih => rw [planes, ih _ (by omega), plane_step hw]

def direct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, w, x => 2 * direct d (2*w) x + (x &&& planes d w)

theorem direct_eq (d w x : ℕ) (hw : 0 < w) : direct d w x = fast d w x := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => rw [direct, ih _ (by omega), planes_eq _ _ hw, blend hw, fast]

end QuadAP.Q20Plane

/-!
Four simultaneous arithmetic progressions of cumulative moments. This uses
the packing arithmetic and initial statistics of wanyank, Task0ad539d62a93ecfbfe274a9d,
commit be18a54a4, under Apache-2.0.  Each group of four entries contributes one
increment to the initial sum. The other three phases add just their missing entries.
-/
namespace QuadAP.Q20Streams

open Finset PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.ClassProduct
open PrimePowerAP.NodeMoments PrimePowerAP.JointMoments PrimePowerAP.MomentWords
open PrimePowerAP.ScalarLayers

def stride (s r : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := f (s + 4*i + r)

def diff (s : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  stride s 0 f i + stride s 1 f i + stride s 2 f i + stride s 3 f i

theorem total_step (f : ℕ → ℕ) (n : ℕ) : total f (n + 1) = total f n + f n := by
  exact sum_range_succ _ _

theorem total_diff (f : ℕ → ℕ) (s i : ℕ) :
    total f s + total (diff s f) i = total f (s + 4*i) := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [total_step, ← Nat.add_assoc, ih, show s+4*(i+1)=s+4*i+1+1+1+1 by omega]
    rw [total_step, total_step, total_step, total_step]
    unfold diff stride
    rw [Nat.add_zero]
    omega

def samples (W n s : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  packed W n (fun i => total f (s + 4*i + min r 3))

def scan (W n base b₀ b₁ b₂ b₃ : ℕ) {α : Type} (next : (ℕ → ℕ) → α) : α :=
  force (b₀+b₁+b₂+b₃) fun jumps =>
  force (ones W n * base + (prefixW W n jumps - jumps)) fun p₀ =>
  force (p₀ + b₀) fun p₁ =>
  force (p₁ + b₁) fun p₂ =>
  force (p₂ + b₂) fun p₃ =>
  next fun r => if r = 0 then p₀ else if r = 1 then p₁ else if r = 2 then p₂ else p₃

private theorem drop_last {W n : ℕ} (hw : 0 < W) (f : ℕ → ℕ)
    (hs : total f n < 2^W - 1) :
    prefixW W n (packed W n f) - packed W n f = packed W n (total f) := by
  rw [prefix_eq hw f n hs]
  have h : packed W n (cumulative f) = packed W n (total f) + packed W n f :=
    (pack_congr W n (fun i _ => total_step f i)).trans (pack_add W n (total f) f).symm
  rw [h, Nat.add_sub_cancel]

theorem scan_eq {W n s : ℕ} (hw : 0 < W) (f : ℕ → ℕ)
    (hs : total f (s + 4*n) < 2^W - 1) {α : Type} (next : (ℕ → ℕ) → α) :
    scan W n (total f s) (packed W n (stride s 0 f)) (packed W n (stride s 1 f))
      (packed W n (stride s 2 f)) (packed W n (stride s 3 f)) next = next (samples W n s f) := by
  have small : total (diff s f) n < 2^W - 1 := by rw [← total_diff] at hs; omega
  have jump : packed W n (stride s 0 f) + packed W n (stride s 1 f) +
      packed W n (stride s 2 f) + packed W n (stride s 3 f) = packed W n (diff s f) := by
    rw [pack_add, pack_add, pack_add]
    rfl
  have base : ones W n * total f s + (prefixW W n (packed W n (diff s f)) -
      packed W n (diff s f)) = samples W n s f 0 := by
    rw [drop_last hw _ small, constant_eq _ _ _ hw, pack_add]
    exact pack_congr W n fun i _ => total_diff f s i
  have add (r : ℕ) (hr : r < 3) :
      samples W n s f r + packed W n (stride s r f) = samples W n s f (r+1) := by
    unfold samples
    rw [min_eq_left hr.le, min_eq_left (show r+1 ≤ 3 by omega), pack_add]
    exact pack_congr W n fun i _ => (total_step f (s + 4*i + r)).symm
  unfold scan
  simp only [force_eq, jump, base, add 0 (by decide), add 1 (by decide), add 2 (by decide)]
  apply congrArg next
  funext r
  split_ifs with h0 h1 h2
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · simp only [samples, min_eq_right (by omega : 3 ≤ r), min_self]

def weightedRow (o : ℕ) (f : ℕ → ℕ) (i : ℕ) := (o+i)*f i

def weightedWord (W d a x : ℕ) := a*x + 4*fast d W x

theorem weightedWord_eq {W n d s : ℕ} (hw : 0 < W) (hn : n ≤ 2^d)
    (o r : ℕ) (f : ℕ → ℕ) (fit : Fits W n (stride s r f)) :
    weightedWord W d (o+s+r) (packed W n (stride s r f)) =
      packed W n (stride s r (weightedRow o f)) := by
  rw [weightedWord, fast_ok hw hn _ fit, scale_pack, scale_pack, pack_add]
  apply pack_congr
  intro i _
  unfold stride weightedRow
  ring

/-- Two adjacent 26-bit counts fit in 48 bits each even after multiplication
by their common group index.  One index multiplication handles both rows. -/
def weightedPair (W d a tag x y : ℕ) {α : Type} (next : ℕ → ℕ → α) : α :=
  force (Q20Plane.direct d W (x + y * 2^48)) fun z =>
  force (a*x + 4*(z &&& tag)) fun v =>
  force ((a+1)*y + 4*((z >>> 48) &&& tag)) (next v)

theorem weightedPair_eq {W n d : ℕ} (hw : 96 ≤ W) (hn : n ≤ 2^d) (hn' : n ≤ 2^22)
    (a : ℕ) (f g : ℕ → ℕ) (hf : Fits 26 n f) (hg : Fits 26 n g)
    {α : Type} (next : ℕ → ℕ → α) :
    weightedPair W d a (mask W n 48) (packed W n f) (packed W n g) next =
      next (weightedWord W d a (packed W n f)) (weightedWord W d (a+1) (packed W n g)) := by
  have wp : 0 < W := by omega
  have top : 2^(2*48) ≤ 2^W := Nat.pow_le_pow_right (by decide) hw
  have loose (x : ℕ → ℕ) (hx : Fits 26 n x) : Fits W n x := fun i hi =>
    (hx i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have pair : Fits W n (fun i => f i + g i * 2^48) := fun i hi =>
    (pair_bound (by decide) (hf i hi) (hg i hi)).trans_le top
  have val (x : ℕ → ℕ) (hx : Fits 26 n x) (i : ℕ) (hi : i < n) : i*x i < 2^48 := by
    exact (Nat.mul_le_mul_left i (hx i hi).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (hi.trans_le hn') (Nat.two_pow_pos 26))
  let z := fun i => i*f i + (i*g i)*2^48
  have hz : Fits W n z := fun i hi =>
    (pair_bound (le_refl 48) (val f hf i hi) (val g hg i hi)).trans_le top
  have eq : fast d W (packed W n f + packed W n g * 2^48) = packed W n z := by
    rw [pack_scale, pack_add, fast_ok wp hn _ pair]
    exact pack_congr _ _ fun i _ => by simp only [z, Nat.mul_add, Nat.mul_assoc]
  have lo : (packed W n z &&& mask W n 48) = fast d W (packed W n f) := by
    have h := slice_eq wp 0 48 z hz (by omega)
    rw [PrimePowerAP.LaneTools.slice, Nat.shiftRight_zero] at h
    rw [h, fast_ok wp hn f (loose _ hf)]
    apply pack_congr
    intro i hi
    rw [Nat.shiftRight_zero]
    unfold z
    rw [add_right_mod, small_mod (val f hf i hi)]
  have hi : ((packed W n z >>> 48) &&& mask W n 48) = fast d W (packed W n g) := by
    change PrimePowerAP.LaneTools.slice W n 48 48 (packed W n z) = _
    rw [slice_eq wp _ _ z hz (by omega), fast_ok wp hn g (loose _ hg)]
    apply pack_congr
    intro i hi
    unfold z
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 48),
      Nat.div_eq_of_lt (val f hf i hi), Nat.zero_add, small_mod (val g hg i hi)]
  rw [weightedPair, Q20Plane.direct_eq _ _ _ wp, force_eq, eq, lo, hi, force_eq, force_eq]
  rfl

def streams (w d n s o x : ℕ) {α : Type} (next : (ℕ → ℕ) → (ℕ → ℕ) → α) : α :=
  let W := 4*w
  Q20Three.read3 w s x fun hits₀ wt₀ =>
  force (cut w (4*n) s x) fun block =>
  force (stripe w n 0 block) fun b₀ =>
  force (stripe w n 1 block) fun b₁ =>
  force (stripe w n 2 block) fun b₂ =>
  force (stripe w n 3 block) fun b₃ =>
  scan W n hits₀ b₀ b₁ b₂ b₃ fun counts =>
  force (mask W n 48) fun tag =>
  weightedPair W d (o+s+0) tag b₀ b₁ fun c₀ c₁ =>
  weightedPair W d (o+s+2) tag b₂ b₃ fun c₂ c₃ =>
  scan W n (o*hits₀ + wt₀) c₀ c₁ c₂ c₃ (next counts)

private theorem base_moment (s o : ℕ) (f : ℕ → ℕ) :
    o * total f s + moment 0 f s = total (weightedRow o f) s := by
  simp only [total, weightedRow, moment, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul]

private theorem sample_small {w len k : ℕ} (fw : 24 ≤ w) (wf : w ≤ 26) (hk : k ≤ len)
    (cap : len ≤ 2^24) (f : ℕ → ℕ) (fit : Fits w len f) (o : ℕ) (ho : o ≤ 2^25) :
    total f k < 2^(4*w)-1 ∧ total (weightedRow o f) k < 2^(4*w)-1 := by
  have raw := total_cap (n:=k) (f:=f) (L:=2^26)
    (fun i hi => (fit i (hi.trans_le hk)).le.trans (Nat.pow_le_pow_right (by decide) wf))
  have hi := raw.trans (Nat.mul_le_mul_right _ (hk.trans cap))
  have hw : total (weightedRow o f) k ≤ rowCap := moment_bound f wf fit ho hk cap
  have large : 2^96 ≤ 2^(4*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have num : rowCap < 2^96-1 := by decide
  omega

theorem streams_eq {w d n s o len : ℕ} (fw : 24 ≤ w) (wf : w ≤ 26)
    (ho : o ≤ 2^25) (lim : s+4*n ≤ len) (cap : len ≤ 2^24) (hd : n ≤ 2^d)
    (f : ℕ → ℕ) (fit : Fits w len f) {α : Type} (next : (ℕ → ℕ) → (ℕ → ℕ) → α) :
    streams w d n s o (packed w len f) next =
      next (samples (4*w) n s f) (samples (4*w) n s (weightedRow o f)) := by
  have hw : 0 < 4*w := by omega
  have part (r : ℕ) (hr : r < 4) :
      stripe w n r (cut w (4*n) s (packed w len f)) = packed (4*w) n (stride s r f) := by
    rw [cut_eq _ fit lim, stripe_eq (by omega) hr _ (fun i hi => fit _ (by omega))]
    exact pack_congr _ _ fun i _ => congrArg f (Nat.add_assoc s (4*i) r).symm
  have wt (r : ℕ) (hr : r < 4) :
      weightedWord (4*w) d (o+s+r) (packed (4*w) n (stride s r f)) =
        packed (4*w) n (stride s r (weightedRow o f)) :=
    weightedWord_eq hw hd o r f fun i hi =>
      (fit (s+4*i+r) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have ok (r : ℕ) (hr : r < 4) : Fits 26 n (stride s r f) := fun i hi =>
    (fit (s+4*i+r) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) wf)
  have bound : n ≤ 2^22 := by omega
  have hw' : 96 ≤ 4*w := by omega
  obtain ⟨h₁, h₂⟩ := sample_small fw wf lim cap f fit o ho
  unfold streams
  dsimp only
  rw [Q20Three.read3_eq fw wf (by omega) cap _ fit]
  simp only [force_eq, part 0 (by decide), part 1 (by decide), part 2 (by decide), part 3 (by decide),
    weightedPair_eq hw' hd bound _ _ _ (ok 0 (by decide)) (ok 1 (by decide)),
    weightedPair_eq hw' hd bound _ _ _ (ok 2 (by decide)) (ok 3 (by decide)),
    wt 1 (by decide),
    wt 0 (by decide), wt 2 (by decide), wt 3 (by decide), base_moment]
  rw [scan_eq hw f h₁, scan_eq hw _ h₂]

/-- Pick the phase, raise the row offset by the bonus, then keep the requested lanes. -/
def emit (W n : ℕ) (counts moments : ℕ → ℕ) (t bonus : ℕ) : ℕ :=
  cut W n (t / 4) (moments (t % 4) + bonus * counts (t % 4))

private theorem add_bonus (o b : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    total (weightedRow o f) k + b * total f k = moment (o+b) f k := by
  simp only [total, weightedRow, moment, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem emit_eq {w n s o b t len : ℕ} (fw : 24 ≤ w) (wf : w ≤ 26)
    (ho : o+b ≤ 2^25) (lim : s+4*(n+2) ≤ len) (cap : len ≤ 2^24) (ht : t < 12)
    (f : ℕ → ℕ) (fit : Fits w len f) :
    emit (4*w) n (samples (4*w) (n+2) s f) (samples (4*w) (n+2) s (weightedRow o f)) t b =
      packed (4*w) n (fun i => moment (o+b) f (s + 4*i + t)) := by
  have large : 2^96 ≤ 2^(4*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have fit' : Fits (4*w) (n+2) (fun i => moment (o+b) f (s + 4*i + t % 4)) := by
    intro i hi
    exact (moment_bound f wf fit ho (by omega) cap).trans_lt
      ((by decide : rowCap < 2^96).trans_le large)
  simp only [emit, samples, min_eq_left (show t % 4 ≤ 3 by omega), scale_pack, pack_add, add_bonus]
  rw [cut_eq _ fit' (by omega)]
  exact pack_congr _ _ fun i _ => congrArg (moment (o+b) f) (by omega)

end QuadAP.Q20Streams
