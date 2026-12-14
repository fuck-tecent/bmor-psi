import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Grid
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0A
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0B
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac1A
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac1B
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac2A
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac2B
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac3A
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac3B

noncomputable section
namespace Even4AP.Q12Checks
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.Registers PrimePowerAP.NodeMoments PrimePowerAP.CellPages PrimePowerAP.KnotGrid
open PrimePowerAP.CubicEnvelope PrimePowerAP.Thresholds PrimePowerAP.Boxes PrimePowerAP.TileEdges
open Even4AP.NodeCertEven Even4AP.CellCheckEven Even4AP.AnalyticTail Even4AP.PeriodEven
open Even4AP.Q12Mesh Even4AP.Q12Reg Even4AP.Q12BlocksB
open Even4AP.Q12Fac0A Even4AP.Q12Fac0B
open PrimePowerAP.Edges PrimePowerAP.FiniteBand PrimePowerAP.MomentWords
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private theorem hq12 : Even4AP.Good 12 := by simp [Even4AP.Good]

-- ============================================================================
-- 2. O(log N) Quadratic Bias Word + Walsh-Hadamard H_4 Joint Class Gates
-- ============================================================================
def tri (i : ℕ) : ℕ := i * (i - 1) / 2

theorem tri_succ (i : ℕ) : tri (i + 1) = tri i + i := by
  cases i with
  | zero => decide
  | succ i =>
    simp only [tri, Nat.succ_sub_one]
    rw [show (i + 1 + 1) * (i + 1) = (i + 1) * i + 2 * (i + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

def triWord (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let n := 1 <<< k
    let t := triWord w k
    let r := ramp w k
    let hi := t + n * r + ones w n * (n * (n - 1) / 2)
    t + (hi <<< (w * n))

theorem triWord_eq (w k : ℕ) (hw : 0 < w) : triWord w k = packed w (2 ^ k) tri := by
  induction k with
  | zero => simp [triWord, packed, word, tri]
  | succ k ih =>
    let n := 2 ^ k
    have h2 : 2 ^ (k + 1) = n + n := by dsimp [n]; rw [pow_succ, Nat.mul_two]
    have hhi (i : ℕ) : tri (n + i) = tri i + n * i + n * (n - 1) / 2 := by
      induction i with
      | zero => simp [tri]
      | succ i ihi => rw [← Nat.add_assoc, tri_succ, tri_succ, ihi]; ring
    rw [triWord, Nat.one_shiftLeft]
    change triWord w k + ((triWord w k + n * ramp w k + ones w n * tri n) <<< (w * n)) = _
    rw [ih, ramp_eq w k hw, constant_eq w n (tri n) hw, scale_pack, pack_add, pack_add]
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ n), h2]
    have hcongr : packed w n (fun i => tri i + n * id i + tri n) = packed w n (fun i => tri (n + i)) :=
      pack_congr _ _ fun i _ => by dsimp [id]; exact (hhi i).symm
    rw [hcongr]
    exact (Packing.split (2 ^ w) n n tri).symm

private def constSum12 (o M : ℕ) : ℕ := o * M + tri M

theorem constSum12_step (o M : ℕ) : constSum12 o (M + 4) = constSum12 o M + 4 * o + 4 * M + 6 := by
  change o * (M + 4) + tri ((((M + 1) + 1) + 1) + 1) = o * M + tri M + 4 * o + 4 * M + 6
  simp only [tri_succ]
  ring

theorem constSum12_affine (o s i : ℕ) (hs : 1 ≤ s) :
    constSum12 o (s + 4 * i) = (o * s + s * (s - 1) / 2) + (4 * o + 4 * s + 6) * i + 16 * tri i := by
  induction i with
  | zero => simp [constSum12, tri]
  | succ i ih =>
    rw [show s + 4 * (i + 1) = (s + 4 * i) + 4 by ring, constSum12_step, ih, tri_succ]; ring

noncomputable def natRow12 (k a j : ℕ) (upper : Bool) : ℕ :=
  ∑ t ∈ range (j + 1 - NodeMoments.delta upper k),
    (t + NodeMoments.beta upper k) * count 12 HistTile.bound (logBin (Even4AP.rate 12)) k a t

def positive12 (f : Fin 7 → ℕ) := 840 * f 0 + 280 * f 2 + 168 * f 4 + 120 * f 6
def negative12 (f : Fin 7 → ℕ) := 420 * f 1 + 210 * f 3 + 140 * f 5
def part12 (minus : Bool) (f : Fin 7 → ℕ) := if minus then negative12 f else positive12 f

noncomputable def atNode12 (a i : ℕ) (upper minus : Bool) : ℕ :=
  part12 minus fun m => natRow12 (m.val + 1) a (Even4AP.nodeBin 12 i) (upper.xor minus)

private theorem expand12 (v : ℕ → Boxes.Box) :
    let b := Boxes.sum (Finset.range 7) (fun m => Boxes.times (ShortInt.coeff m) (v (m + 1)))
    b.lo = 840 * (v 1).lo + 280 * (v 3).lo + 168 * (v 5).lo + 120 * (v 7).lo -
      (420 * (v 2).hi + 210 * (v 4).hi + 140 * (v 6).hi) ∧
    b.hi = 840 * (v 1).hi + 280 * (v 3).hi + 168 * (v 5).hi + 120 * (v 7).hi -
      (420 * (v 2).lo + 210 * (v 4).lo + 140 * (v 6).lo) := by
  norm_num [Boxes.sum, Finset.sum_range_succ, ShortInt.coeff, Boxes.times] <;> constructor <;> ring

private theorem natRow12_lo {k a j : ℕ} (h : k ≤ j) :
    ((natRow12 k a j false : ℕ) : ℤ) = (ShortInt.row (Even4AP.rate 12) 12 HistTile.bound k a j).lo := by
  have eqn : (range (j + 1)).filter (fun i => i + k ≤ j) = range (j + 1 - k) := by
    ext i; simp only [mem_range, mem_filter]; omega
  simp only [natRow12, NodeMoments.delta, NodeMoments.beta, Bool.false_eq_true, ite_false, Nat.add_zero, ShortInt.row, eqn]

private theorem natRow12_hi (k a j : ℕ) :
    ((natRow12 k a j true : ℕ) : ℤ) = (ShortInt.row (Even4AP.rate 12) 12 HistTile.bound k a j).hi := by
  simp only [natRow12, NodeMoments.delta, NodeMoments.beta, ite_true, Nat.sub_zero, ShortInt.row]

theorem signed12 (a i : ℕ) (u : Bool) :
    (atNode12 a i u false : ℤ) - (atNode12 a i u true : ℤ) =
    if u then (ShortInt.shortBox (Even4AP.rate 12) 12 HistTile.bound a (Even4AP.nodeBin 12 i)).hi
    else (ShortInt.shortBox (Even4AP.rate 12) 12 HistTile.bound a (Even4AP.nodeBin 12 i)).lo := by
  have big : 7 ≤ Even4AP.nodeBin 12 i := by unfold Even4AP.nodeBin; rw [show Even4AP.startBin 12 = 28973225 by decide]; omega
  have low (m : Fin 7) := natRow12_lo (k := m.val + 1) (a := a) (j := Even4AP.nodeBin 12 i) (by omega)
  have up (m : Fin 7) := natRow12_hi (m.val + 1) a (Even4AP.nodeBin 12 i)
  have eqn := expand12 (ShortInt.row (Even4AP.rate 12) 12 HistTile.bound · a (Even4AP.nodeBin 12 i))
  cases u <;> simp only [atNode12, part12, ite_false, ite_true, Bool.false_eq_true, positive12, negative12,
    Bool.xor_self, Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, up] <;> first | exact eqn.1.symm | exact eqn.2.symm

private theorem shifted_sum12 {k c : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4) (n d : ℕ)
    (h : k * Even4AP.baseBin 12 ≤ n) :
    (∑ i ∈ range n, (i + d) * count 12 HistTile.bound (logBin (Even4AP.rate 12)) k (res12 c) i) =
      moment (k * Even4AP.baseBin 12 + d) (convPoly12 k c).coeff (n - k * Even4AP.baseBin 12) := by
  let b := k * Even4AP.baseBin 12
  have z : ∑ i ∈ range b, (i + d) * count 12 HistTile.bound (logBin (Even4AP.rate 12)) k (res12 c) i = 0 :=
    sum_eq_zero fun i hi => by rw [count12_below (mem_range.mp hi), Nat.mul_zero]
  conv_lhs => rw [show n = b + (n - b) by dsimp [b]; omega, sum_range_add, z, zero_add]
  apply sum_congr rfl; intro i _
  dsimp only [b]; rw [convPoly12_coeff k c hc i]; ring

theorem row_spec12 {k c : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4) (i : ℕ) (upper : Bool) :
    moment (offset12 k upper) (convPoly12 k c).coeff (cut0_12 k upper + 4 * i) =
      natRow12 k (res12 c) (Even4AP.nodeBin 12 i) upper := by
  have hbase7 : 7 * Even4AP.baseBin 12 + 7 ≤ Even4AP.startBin 12 := by decide
  have hk_mul : k * Even4AP.baseBin 12 ≤ 7 * Even4AP.baseBin 12 := Nat.mul_le_mul_right _ hk7
  have hdel : NodeMoments.delta upper k ≤ k := by cases upper <;> simp [NodeMoments.delta]
  have enough : k * Even4AP.baseBin 12 ≤ Even4AP.nodeBin 12 i + 1 - NodeMoments.delta upper k := by
    unfold Even4AP.nodeBin; omega
  rw [natRow12, shifted_sum12 hk hk7 hc _ _ enough]
  have he : cut0_12 k upper + 4 * i = Even4AP.nodeBin 12 i + 1 - NodeMoments.delta upper k - k * Even4AP.baseBin 12 := by
    unfold cut0_12 Even4AP.nodeBin; omega
  rw [he]; rfl

theorem wh_coeff_id (k c i : ℕ) (hk : 1 ≤ k) (hc : c < 4) :
    ((F0Poly k).coeff i : ℤ) +
      sign12 1 c * (Even4AP.Q12Fac1A.fZ k).coeff i +
      sign12 2 c * (Even4AP.Q12Fac2A.fZ k).coeff i +
      sign12 3 c * (Even4AP.Q12Fac3A.fZ k).coeff i =
    4 * ((convPoly12 k c).coeff i : ℤ) := by
  have he0 := F0Poly_eq k hk
  have he1 := Even4AP.Q12Fac1A.fZ_eq k hk
  have he2 := Even4AP.Q12Fac2A.fZ_eq k hk
  have he3 := Even4AP.Q12Fac3A.fZ_eq k hk
  have hc0 : (F0Poly k).coeff i = ∑ d ∈ range 4, (convPoly12 k d).coeff i := by rw [he0, finsetSum_coeff]
  have hz1 : (Even4AP.Q12Fac1A.fZ k).coeff i = ∑ d ∈ range 4, sign12 1 d * ((convPoly12 k d).coeff i : ℤ) := by
    rw [he1, finsetSum_coeff]; apply sum_congr rfl; intro d _; simp [coeff_C_mul, coeff_map]
  have hz2 : (Even4AP.Q12Fac2A.fZ k).coeff i = ∑ d ∈ range 4, sign12 2 d * ((convPoly12 k d).coeff i : ℤ) := by
    rw [he2, finsetSum_coeff]; apply sum_congr rfl; intro d _; simp [coeff_C_mul, coeff_map]
  have hz3 : (Even4AP.Q12Fac3A.fZ k).coeff i = ∑ d ∈ range 4, sign12 3 d * ((convPoly12 k d).coeff i : ℤ) := by
    rw [he3, finsetSum_coeff]; apply sum_congr rfl; intro d _; simp [coeff_C_mul, coeff_map]
  rw [hc0, hz1, hz2, hz3]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    simp [Finset.sum_range_succ, sign12] <;> ring

-- Pre-compute (u=false/true, minus=false/true) moment words per class c ∈ 0..3
def biasCoeffs (minus upper : Bool) : ℕ × ℕ × ℕ :=
  let s2 := cut0_12 2 upper; let o2 := offset12 2 upper
  let s3 := cut0_12 3 upper; let o3 := offset12 3 upper
  let s4 := cut0_12 4 upper; let o4 := offset12 4 upper
  let s5 := cut0_12 5 upper; let o5 := offset12 5 upper
  let s6 := cut0_12 6 upper; let o6 := offset12 6 upper
  let s7 := cut0_12 7 upper; let o7 := offset12 7 upper
  if minus then
    let w0 := 131072 * (420 * (o2 * s2 + s2 * (s2 - 1) / 2) + 210 * (o4 * s4 + s4 * (s4 - 1) / 2) + 140 * (o6 * s6 + s6 * (s6 - 1) / 2))
    let w1 := 131072 * (420 * (4 * o2 + 4 * s2 + 6) + 210 * (4 * o4 + 4 * s4 + 6) + 140 * (4 * o6 + 4 * s6 + 6))
    let w2 := 131072 * (420 * 16 + 210 * 16 + 140 * 16)
    (w0, w1, w2)
  else
    let w0 := 131072 * (280 * (o3 * s3 + s3 * (s3 - 1) / 2) + 168 * (o5 * s5 + s5 * (s5 - 1) / 2) + 120 * (o7 * s7 + s7 * (s7 - 1) / 2))
    let w1 := 131072 * (280 * (4 * o3 + 4 * s3 + 6) + 168 * (4 * o5 + 4 * s5 + 6) + 120 * (4 * o7 + 4 * s7 + 6))
    let w2 := 131072 * (280 * 16 + 168 * 16 + 120 * 16)
    (w0, w1, w2)

def biasWord (minus upper : Bool) : ℕ :=
  let n := CELLS12 + 1
  let c := biasCoeffs minus upper
  let r := cut 96 n 0 (ramp 96 20)
  let t := cut 96 n 0 (triWord 96 20)
  ones 96 n * c.1 + r * c.2.1 + t * c.2.2

private theorem biasWord_eval (minus upper : Bool) (i : ℕ) :
    (let c := biasCoeffs minus upper; c.1 + c.2.1 * i + c.2.2 * tri i) =
    if minus then
      420 * (131072 * constSum12 (offset12 2 upper) (cut0_12 2 upper + 4 * i)) +
      210 * (131072 * constSum12 (offset12 4 upper) (cut0_12 4 upper + 4 * i)) +
      140 * (131072 * constSum12 (offset12 6 upper) (cut0_12 6 upper + 4 * i))
    else
      280 * (131072 * constSum12 (offset12 3 upper) (cut0_12 3 upper + 4 * i)) +
      168 * (131072 * constSum12 (offset12 5 upper) (cut0_12 5 upper + 4 * i)) +
      120 * (131072 * constSum12 (offset12 7 upper) (cut0_12 7 upper + 4 * i)) := by
  have hc2 := constSum12_affine (offset12 2 upper) (cut0_12 2 upper) i (by cases upper <;> decide)
  have hc3 := constSum12_affine (offset12 3 upper) (cut0_12 3 upper) i (by cases upper <;> decide)
  have hc4 := constSum12_affine (offset12 4 upper) (cut0_12 4 upper) i (by cases upper <;> decide)
  have hc5 := constSum12_affine (offset12 5 upper) (cut0_12 5 upper) i (by cases upper <;> decide)
  have hc6 := constSum12_affine (offset12 6 upper) (cut0_12 6 upper) i (by cases upper <;> decide)
  have hc7 := constSum12_affine (offset12 7 upper) (cut0_12 7 upper) i (by cases upper <;> decide)
  cases minus <;> dsimp only [biasCoeffs] <;> simp only [ite_true, ite_false, Bool.false_eq_true, hc2, hc3, hc4, hc5, hc6, hc7] <;> ring

private theorem biasWord_eq (minus upper : Bool) :
    biasWord minus upper = packed 96 (CELLS12 + 1) (fun i => let c := biasCoeffs minus upper; c.1 + c.2.1 * i + c.2.2 * tri i) := by
  have hr : cut 96 (CELLS12 + 1) 0 (ramp 96 20) = packed 96 (CELLS12 + 1) id := by
    rw [ramp_eq 96 20 (by decide), cut_eq _ (fun i hi => by dsimp [id]; omega) (by decide : 0 + (CELLS12 + 1) ≤ 2 ^ 20)]
    simp only [Nat.zero_add]
  have ht : cut 96 (CELLS12 + 1) 0 (triWord 96 20) = packed 96 (CELLS12 + 1) tri := by
    have hfit : Fits 96 (2 ^ 20) tri := by
      intro i hi
      have hm := Nat.mul_le_mul hi.le ((Nat.sub_le i 1).trans hi.le)
      exact (Nat.div_le_self (i * (i - 1)) 2).trans_lt (hm.trans_lt (by decide))
    rw [triWord_eq 96 20 (by decide), cut_eq _ hfit (by decide : 0 + (CELLS12 + 1) ≤ 2 ^ 20)]
    simp only [Nat.zero_add]
  rw [biasWord, hr, ht, constant_eq 96 (CELLS12 + 1) _ (by decide), pack_scale, pack_scale, pack_add, pack_add]
  apply pack_congr; intro i _; dsimp [id]; ring

private def selectLayer12 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    (k : ℕ) → 1 ≤ k → k ≤ 7 → S k
  | 0, h, _ => False.elim (by omega)
  | 1, _, _ => b1
  | 2, _, _ => b2
  | 3, _, _ => b3
  | 4, _, _ => b4
  | 5, _, _ => b5
  | 6, _, _ => b6
  | 7, _, _ => b7
  | n + 8, _, h => False.elim (by omega)

private noncomputable def layer1 := selectLayer12 Even4AP.Q12Fac1A.SignedLayer
    Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private noncomputable def layer2 := selectLayer12 Even4AP.Q12Fac2A.SignedLayer
    Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private noncomputable def layer3 := selectLayer12 Even4AP.Q12Fac3A.SignedLayer
    Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private noncomputable def gPoly12 (p k j : ℕ) : ℕ :=
  match p with
  | 0 => (F0Poly k).coeff j
  | 1 => if h : 1 ≤ k ∧ k ≤ 7 then
      let b := layer1 k h.1 h.2
      b.fp j + 131072 - b.fn j
    else 0
  | 2 => if h : 1 ≤ k ∧ k ≤ 7 then
      let b := layer2 k h.1 h.2
      b.fp j + 131072 - b.fn j
    else 0
  | 3 => if h : 1 ≤ k ∧ k ≤ 7 then
      let b := layer3 k h.1 h.2
      b.fp j + 131072 - b.fn j
    else 0
  | _ => 0

private structure MomentData12 (k : ℕ) (u : Bool) (f : ℕ → ℕ) where
  val : ℕ
  sound : val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 k u) f (cut0_12 k u + 4 * i))

private def makeMoment12 (k : ℕ) (u : Bool) (f : ℕ → ℕ) (v : ℕ)
    (hv : v = packed 96 (CELLS12 + 1) (fun i => moment (offset12 k u) f (cut0_12 k u + 4 * i))) :
    MomentData12 k u f := ⟨v, hv⟩

private def selectMoment12 (S : ℕ → Type) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    (k : ℕ) → 2 ≤ k → k ≤ 7 → S k
  | 0, h, _ => False.elim (by omega)
  | 1, h, _ => False.elim (by omega)
  | 2, _, _ => b2
  | 3, _, _ => b3
  | 4, _, _ => b4
  | 5, _, _ => b5
  | 6, _, _ => b6
  | 7, _, _ => b7
  | n + 8, _, h => False.elim (by omega)

private theorem selectLayerAt1 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 1 (by decide) (by decide) = b1 := rfl

private theorem selectLayerAt2 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 2 (by decide) (by decide) = b2 := rfl

private theorem selectLayerAt3 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 3 (by decide) (by decide) = b3 := rfl

private theorem selectLayerAt4 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 4 (by decide) (by decide) = b4 := rfl

private theorem selectLayerAt5 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 5 (by decide) (by decide) = b5 := rfl

private theorem selectLayerAt6 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 6 (by decide) (by decide) = b6 := rfl

private theorem selectLayerAt7 (S : ℕ → Type) (b1 : S 1) (b2 : S 2) (b3 : S 3) (b4 : S 4) (b5 : S 5) (b6 : S 6) (b7 : S 7) :
    selectLayer12 S b1 b2 b3 b4 b5 b6 b7 7 (by decide) (by decide) = b7 := rfl

private theorem gFun1 (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (b : Even4AP.Q12Fac1A.SignedLayer k) (hb : layer1 k hk hk7 = b) :
    gPoly12 1 k = (fun j => b.fp j + 131072 - b.fn j) := by
  funext j
  simp only [gPoly12, dif_pos (And.intro hk hk7)]
  rw [hb]

private def fromLayer1 (k : ℕ) (u : Bool) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (b : Even4AP.Q12Fac1A.SignedLayer k) (hb : layer1 k hk hk7 = b) (v : ℕ)
    (hv : v = packed 96 (CELLS12 + 1) (fun i => moment (offset12 k u)
      (fun j => b.fp j + 131072 - b.fn j) (cut0_12 k u + 4 * i))) : MomentData12 k u (gPoly12 1 k) := by
  refine ⟨v, ?_⟩
  rw [gFun1 k hk hk7 b hb]
  exact hv

private theorem layer1At1 : layer1 1 (by decide) (by decide) = Even4AP.Q12Fac1A.b1 :=
  selectLayerAt1 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem layer1At2 : layer1 2 (by decide) (by decide) = Even4AP.Q12Fac1A.b2 :=
  selectLayerAt2 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem layer1At3 : layer1 3 (by decide) (by decide) = Even4AP.Q12Fac1A.b3 :=
  selectLayerAt3 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem layer1At4 : layer1 4 (by decide) (by decide) = Even4AP.Q12Fac1B.b4 :=
  selectLayerAt4 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem layer1At5 : layer1 5 (by decide) (by decide) = Even4AP.Q12Fac1B.b5 :=
  selectLayerAt5 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem layer1At6 : layer1 6 (by decide) (by decide) = Even4AP.Q12Fac1B.b6 :=
  selectLayerAt6 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem layer1At7 : layer1 7 (by decide) (by decide) = Even4AP.Q12Fac1B.b7 :=
  selectLayerAt7 Even4AP.Q12Fac1A.SignedLayer Even4AP.Q12Fac1A.b1 Even4AP.Q12Fac1A.b2 Even4AP.Q12Fac1A.b3
    Even4AP.Q12Fac1B.b4 Even4AP.Q12Fac1B.b5 Even4AP.Q12Fac1B.b6 Even4AP.Q12Fac1B.b7

private theorem gFun2 (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (b : Even4AP.Q12Fac2A.SignedLayer k) (hb : layer2 k hk hk7 = b) :
    gPoly12 2 k = (fun j => b.fp j + 131072 - b.fn j) := by
  funext j
  simp only [gPoly12, dif_pos (And.intro hk hk7)]
  rw [hb]

private def fromLayer2 (k : ℕ) (u : Bool) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (b : Even4AP.Q12Fac2A.SignedLayer k) (hb : layer2 k hk hk7 = b) (v : ℕ)
    (hv : v = packed 96 (CELLS12 + 1) (fun i => moment (offset12 k u)
      (fun j => b.fp j + 131072 - b.fn j) (cut0_12 k u + 4 * i))) : MomentData12 k u (gPoly12 2 k) := by
  refine ⟨v, ?_⟩
  rw [gFun2 k hk hk7 b hb]
  exact hv

private theorem layer2At1 : layer2 1 (by decide) (by decide) = Even4AP.Q12Fac2A.b1 :=
  selectLayerAt1 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem layer2At2 : layer2 2 (by decide) (by decide) = Even4AP.Q12Fac2A.b2 :=
  selectLayerAt2 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem layer2At3 : layer2 3 (by decide) (by decide) = Even4AP.Q12Fac2A.b3 :=
  selectLayerAt3 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem layer2At4 : layer2 4 (by decide) (by decide) = Even4AP.Q12Fac2B.b4 :=
  selectLayerAt4 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem layer2At5 : layer2 5 (by decide) (by decide) = Even4AP.Q12Fac2B.b5 :=
  selectLayerAt5 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem layer2At6 : layer2 6 (by decide) (by decide) = Even4AP.Q12Fac2B.b6 :=
  selectLayerAt6 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem layer2At7 : layer2 7 (by decide) (by decide) = Even4AP.Q12Fac2B.b7 :=
  selectLayerAt7 Even4AP.Q12Fac2A.SignedLayer Even4AP.Q12Fac2A.b1 Even4AP.Q12Fac2A.b2 Even4AP.Q12Fac2A.b3
    Even4AP.Q12Fac2B.b4 Even4AP.Q12Fac2B.b5 Even4AP.Q12Fac2B.b6 Even4AP.Q12Fac2B.b7

private theorem gFun3 (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (b : Even4AP.Q12Fac3A.SignedLayer k) (hb : layer3 k hk hk7 = b) :
    gPoly12 3 k = (fun j => b.fp j + 131072 - b.fn j) := by
  funext j
  simp only [gPoly12, dif_pos (And.intro hk hk7)]
  rw [hb]

private def fromLayer3 (k : ℕ) (u : Bool) (hk : 1 ≤ k) (hk7 : k ≤ 7)
    (b : Even4AP.Q12Fac3A.SignedLayer k) (hb : layer3 k hk hk7 = b) (v : ℕ)
    (hv : v = packed 96 (CELLS12 + 1) (fun i => moment (offset12 k u)
      (fun j => b.fp j + 131072 - b.fn j) (cut0_12 k u + 4 * i))) : MomentData12 k u (gPoly12 3 k) := by
  refine ⟨v, ?_⟩
  rw [gFun3 k hk hk7 b hb]
  exact hv

private theorem layer3At1 : layer3 1 (by decide) (by decide) = Even4AP.Q12Fac3A.b1 :=
  selectLayerAt1 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private theorem layer3At2 : layer3 2 (by decide) (by decide) = Even4AP.Q12Fac3A.b2 :=
  selectLayerAt2 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private theorem layer3At3 : layer3 3 (by decide) (by decide) = Even4AP.Q12Fac3A.b3 :=
  selectLayerAt3 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private theorem layer3At4 : layer3 4 (by decide) (by decide) = Even4AP.Q12Fac3B.b4 :=
  selectLayerAt4 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private theorem layer3At5 : layer3 5 (by decide) (by decide) = Even4AP.Q12Fac3B.b5 :=
  selectLayerAt5 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private theorem layer3At6 : layer3 6 (by decide) (by decide) = Even4AP.Q12Fac3B.b6 :=
  selectLayerAt6 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private theorem layer3At7 : layer3 7 (by decide) (by decide) = Even4AP.Q12Fac3B.b7 :=
  selectLayerAt7 Even4AP.Q12Fac3A.SignedLayer Even4AP.Q12Fac3A.b1 Even4AP.Q12Fac3A.b2 Even4AP.Q12Fac3A.b3
    Even4AP.Q12Fac3B.b4 Even4AP.Q12Fac3B.b5 Even4AP.Q12Fac3B.b6 Even4AP.Q12Fac3B.b7

private noncomputable def moment0K2 : (u : Bool) → MomentData12 2 u (gPoly12 0 2)
  | false => makeMoment12 2 false (F0Poly 2).coeff
      m0_2_lo.val m0_2_lo_eq
  | true => makeMoment12 2 true (F0Poly 2).coeff
      m0_2_hi.val m0_2_hi_eq

private noncomputable def moment0K3 : (u : Bool) → MomentData12 3 u (gPoly12 0 3)
  | false => makeMoment12 3 false (F0Poly 3).coeff
      m0_3_lo.val m0_3_lo_eq
  | true => makeMoment12 3 true (F0Poly 3).coeff
      m0_3_hi.val m0_3_hi_eq

private noncomputable def moment0K4 : (u : Bool) → MomentData12 4 u (gPoly12 0 4)
  | false => makeMoment12 4 false (F0Poly 4).coeff
      m0_4_lo.val m0_4_lo_eq
  | true => makeMoment12 4 true (F0Poly 4).coeff
      m0_4_hi.val m0_4_hi_eq

private noncomputable def moment0K5 : (u : Bool) → MomentData12 5 u (gPoly12 0 5)
  | false => makeMoment12 5 false (F0Poly 5).coeff
      m0_5_lo.val m0_5_lo_eq
  | true => makeMoment12 5 true (F0Poly 5).coeff
      m0_5_hi.val m0_5_hi_eq

private noncomputable def moment0K6 : (u : Bool) → MomentData12 6 u (gPoly12 0 6)
  | false => makeMoment12 6 false (F0Poly 6).coeff
      m0_6_lo.val m0_6_lo_eq
  | true => makeMoment12 6 true (F0Poly 6).coeff
      m0_6_hi.val m0_6_hi_eq

private noncomputable def moment0K7 : (u : Bool) → MomentData12 7 u (gPoly12 0 7)
  | false => makeMoment12 7 false (F0Poly 7).coeff
      m0_7_lo.val m0_7_lo_eq
  | true => makeMoment12 7 true (F0Poly 7).coeff
      m0_7_hi.val m0_7_hi_eq

private noncomputable def moment1K2 : (u : Bool) → MomentData12 2 u (gPoly12 1 2)
  | false => fromLayer1 2 false (by decide) (by decide) Even4AP.Q12Fac1A.b2 layer1At2
      Even4AP.Q12Fac1A.m1_2_lo.val Even4AP.Q12Fac1A.m1_2_lo_eq
  | true => fromLayer1 2 true (by decide) (by decide) Even4AP.Q12Fac1A.b2 layer1At2
      Even4AP.Q12Fac1A.m1_2_hi.val Even4AP.Q12Fac1A.m1_2_hi_eq

private noncomputable def moment1K3 : (u : Bool) → MomentData12 3 u (gPoly12 1 3)
  | false => fromLayer1 3 false (by decide) (by decide) Even4AP.Q12Fac1A.b3 layer1At3
      Even4AP.Q12Fac1A.m1_3_lo.val Even4AP.Q12Fac1A.m1_3_lo_eq
  | true => fromLayer1 3 true (by decide) (by decide) Even4AP.Q12Fac1A.b3 layer1At3
      Even4AP.Q12Fac1A.m1_3_hi.val Even4AP.Q12Fac1A.m1_3_hi_eq

private noncomputable def moment1K4 : (u : Bool) → MomentData12 4 u (gPoly12 1 4)
  | false => fromLayer1 4 false (by decide) (by decide) Even4AP.Q12Fac1B.b4 layer1At4
      Even4AP.Q12Fac1B.m1_4_lo.val Even4AP.Q12Fac1B.m1_4_lo_eq
  | true => fromLayer1 4 true (by decide) (by decide) Even4AP.Q12Fac1B.b4 layer1At4
      Even4AP.Q12Fac1B.m1_4_hi.val Even4AP.Q12Fac1B.m1_4_hi_eq

private noncomputable def moment1K5 : (u : Bool) → MomentData12 5 u (gPoly12 1 5)
  | false => fromLayer1 5 false (by decide) (by decide) Even4AP.Q12Fac1B.b5 layer1At5
      Even4AP.Q12Fac1B.m1_5_lo.val Even4AP.Q12Fac1B.m1_5_lo_eq
  | true => fromLayer1 5 true (by decide) (by decide) Even4AP.Q12Fac1B.b5 layer1At5
      Even4AP.Q12Fac1B.m1_5_hi.val Even4AP.Q12Fac1B.m1_5_hi_eq

private noncomputable def moment1K6 : (u : Bool) → MomentData12 6 u (gPoly12 1 6)
  | false => fromLayer1 6 false (by decide) (by decide) Even4AP.Q12Fac1B.b6 layer1At6
      Even4AP.Q12Fac1B.m1_6_lo.val Even4AP.Q12Fac1B.m1_6_lo_eq
  | true => fromLayer1 6 true (by decide) (by decide) Even4AP.Q12Fac1B.b6 layer1At6
      Even4AP.Q12Fac1B.m1_6_hi.val Even4AP.Q12Fac1B.m1_6_hi_eq

private noncomputable def moment1K7 : (u : Bool) → MomentData12 7 u (gPoly12 1 7)
  | false => fromLayer1 7 false (by decide) (by decide) Even4AP.Q12Fac1B.b7 layer1At7
      Even4AP.Q12Fac1B.m1_7_lo.val Even4AP.Q12Fac1B.m1_7_lo_eq
  | true => fromLayer1 7 true (by decide) (by decide) Even4AP.Q12Fac1B.b7 layer1At7
      Even4AP.Q12Fac1B.m1_7_hi.val Even4AP.Q12Fac1B.m1_7_hi_eq

private noncomputable def moment2K2 : (u : Bool) → MomentData12 2 u (gPoly12 2 2)
  | false => fromLayer2 2 false (by decide) (by decide) Even4AP.Q12Fac2A.b2 layer2At2
      Even4AP.Q12Fac2A.m2_2_lo.val Even4AP.Q12Fac2A.m2_2_lo_eq
  | true => fromLayer2 2 true (by decide) (by decide) Even4AP.Q12Fac2A.b2 layer2At2
      Even4AP.Q12Fac2A.m2_2_hi.val Even4AP.Q12Fac2A.m2_2_hi_eq

private noncomputable def moment2K3 : (u : Bool) → MomentData12 3 u (gPoly12 2 3)
  | false => fromLayer2 3 false (by decide) (by decide) Even4AP.Q12Fac2A.b3 layer2At3
      Even4AP.Q12Fac2A.m2_3_lo.val Even4AP.Q12Fac2A.m2_3_lo_eq
  | true => fromLayer2 3 true (by decide) (by decide) Even4AP.Q12Fac2A.b3 layer2At3
      Even4AP.Q12Fac2A.m2_3_hi.val Even4AP.Q12Fac2A.m2_3_hi_eq

private noncomputable def moment2K4 : (u : Bool) → MomentData12 4 u (gPoly12 2 4)
  | false => fromLayer2 4 false (by decide) (by decide) Even4AP.Q12Fac2B.b4 layer2At4
      Even4AP.Q12Fac2B.m2_4_lo.val Even4AP.Q12Fac2B.m2_4_lo_eq
  | true => fromLayer2 4 true (by decide) (by decide) Even4AP.Q12Fac2B.b4 layer2At4
      Even4AP.Q12Fac2B.m2_4_hi.val Even4AP.Q12Fac2B.m2_4_hi_eq

private noncomputable def moment2K5 : (u : Bool) → MomentData12 5 u (gPoly12 2 5)
  | false => fromLayer2 5 false (by decide) (by decide) Even4AP.Q12Fac2B.b5 layer2At5
      Even4AP.Q12Fac2B.m2_5_lo.val Even4AP.Q12Fac2B.m2_5_lo_eq
  | true => fromLayer2 5 true (by decide) (by decide) Even4AP.Q12Fac2B.b5 layer2At5
      Even4AP.Q12Fac2B.m2_5_hi.val Even4AP.Q12Fac2B.m2_5_hi_eq

private noncomputable def moment2K6 : (u : Bool) → MomentData12 6 u (gPoly12 2 6)
  | false => fromLayer2 6 false (by decide) (by decide) Even4AP.Q12Fac2B.b6 layer2At6
      Even4AP.Q12Fac2B.m2_6_lo.val Even4AP.Q12Fac2B.m2_6_lo_eq
  | true => fromLayer2 6 true (by decide) (by decide) Even4AP.Q12Fac2B.b6 layer2At6
      Even4AP.Q12Fac2B.m2_6_hi.val Even4AP.Q12Fac2B.m2_6_hi_eq

private noncomputable def moment2K7 : (u : Bool) → MomentData12 7 u (gPoly12 2 7)
  | false => fromLayer2 7 false (by decide) (by decide) Even4AP.Q12Fac2B.b7 layer2At7
      Even4AP.Q12Fac2B.m2_7_lo.val Even4AP.Q12Fac2B.m2_7_lo_eq
  | true => fromLayer2 7 true (by decide) (by decide) Even4AP.Q12Fac2B.b7 layer2At7
      Even4AP.Q12Fac2B.m2_7_hi.val Even4AP.Q12Fac2B.m2_7_hi_eq

private noncomputable def moment3K2 : (u : Bool) → MomentData12 2 u (gPoly12 3 2)
  | false => fromLayer3 2 false (by decide) (by decide) Even4AP.Q12Fac3A.b2 layer3At2
      Even4AP.Q12Fac3A.m3_2_lo.val Even4AP.Q12Fac3A.m3_2_lo_eq
  | true => fromLayer3 2 true (by decide) (by decide) Even4AP.Q12Fac3A.b2 layer3At2
      Even4AP.Q12Fac3A.m3_2_hi.val Even4AP.Q12Fac3A.m3_2_hi_eq

private noncomputable def moment3K3 : (u : Bool) → MomentData12 3 u (gPoly12 3 3)
  | false => fromLayer3 3 false (by decide) (by decide) Even4AP.Q12Fac3A.b3 layer3At3
      Even4AP.Q12Fac3A.m3_3_lo.val Even4AP.Q12Fac3A.m3_3_lo_eq
  | true => fromLayer3 3 true (by decide) (by decide) Even4AP.Q12Fac3A.b3 layer3At3
      Even4AP.Q12Fac3A.m3_3_hi.val Even4AP.Q12Fac3A.m3_3_hi_eq

private noncomputable def moment3K4 : (u : Bool) → MomentData12 4 u (gPoly12 3 4)
  | false => fromLayer3 4 false (by decide) (by decide) Even4AP.Q12Fac3B.b4 layer3At4
      Even4AP.Q12Fac3B.m3_4_lo.val Even4AP.Q12Fac3B.m3_4_lo_eq
  | true => fromLayer3 4 true (by decide) (by decide) Even4AP.Q12Fac3B.b4 layer3At4
      Even4AP.Q12Fac3B.m3_4_hi.val Even4AP.Q12Fac3B.m3_4_hi_eq

private noncomputable def moment3K5 : (u : Bool) → MomentData12 5 u (gPoly12 3 5)
  | false => fromLayer3 5 false (by decide) (by decide) Even4AP.Q12Fac3B.b5 layer3At5
      Even4AP.Q12Fac3B.m3_5_lo.val Even4AP.Q12Fac3B.m3_5_lo_eq
  | true => fromLayer3 5 true (by decide) (by decide) Even4AP.Q12Fac3B.b5 layer3At5
      Even4AP.Q12Fac3B.m3_5_hi.val Even4AP.Q12Fac3B.m3_5_hi_eq

private noncomputable def moment3K6 : (u : Bool) → MomentData12 6 u (gPoly12 3 6)
  | false => fromLayer3 6 false (by decide) (by decide) Even4AP.Q12Fac3B.b6 layer3At6
      Even4AP.Q12Fac3B.m3_6_lo.val Even4AP.Q12Fac3B.m3_6_lo_eq
  | true => fromLayer3 6 true (by decide) (by decide) Even4AP.Q12Fac3B.b6 layer3At6
      Even4AP.Q12Fac3B.m3_6_hi.val Even4AP.Q12Fac3B.m3_6_hi_eq

private noncomputable def moment3K7 : (u : Bool) → MomentData12 7 u (gPoly12 3 7)
  | false => fromLayer3 7 false (by decide) (by decide) Even4AP.Q12Fac3B.b7 layer3At7
      Even4AP.Q12Fac3B.m3_7_lo.val Even4AP.Q12Fac3B.m3_7_lo_eq
  | true => fromLayer3 7 true (by decide) (by decide) Even4AP.Q12Fac3B.b7 layer3At7
      Even4AP.Q12Fac3B.m3_7_hi.val Even4AP.Q12Fac3B.m3_7_hi_eq

private noncomputable def momentTable12 : (p : ℕ) → p ≤ 3 → (k : ℕ) → 2 ≤ k → k ≤ 7 →
    (u : Bool) → MomentData12 k u (gPoly12 p k)
  | 0, _ => selectMoment12 (fun k => (u : Bool) → MomentData12 k u (gPoly12 0 k))
      moment0K2 moment0K3 moment0K4 moment0K5 moment0K6 moment0K7
  | 1, _ => selectMoment12 (fun k => (u : Bool) → MomentData12 k u (gPoly12 1 k))
      moment1K2 moment1K3 moment1K4 moment1K5 moment1K6 moment1K7
  | 2, _ => selectMoment12 (fun k => (u : Bool) → MomentData12 k u (gPoly12 2 k))
      moment2K2 moment2K3 moment2K4 moment2K5 moment2K6 moment2K7
  | 3, _ => selectMoment12 (fun k => (u : Bool) → MomentData12 k u (gPoly12 3 k))
      moment3K2 moment3K3 moment3K4 moment3K5 moment3K6 moment3K7
  | n + 4, h => False.elim (by omega)

def mWord (p k : ℕ) (u : Bool) : ℕ :=
  if hp : p ≤ 3 then
    if hk : 2 ≤ k ∧ k ≤ 7 then (momentTable12 p hp k hk.1 hk.2 u).val else 0
  else 0

def m1Scalars (u : Bool) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let b1 := 131072 * constSum12 (offset12 1 u) N12
  if u then (m0_1_hi.val, Even4AP.Q12Fac1A.m1_1_hi.val, Even4AP.Q12Fac2A.m2_1_hi.val, Even4AP.Q12Fac3A.m3_1_hi.val, b1)
  else (m0_1_lo.val, Even4AP.Q12Fac1A.m1_1_lo.val, Even4AP.Q12Fac2A.m2_1_lo.val, Even4AP.Q12Fac3A.m3_1_lo.val, b1)

private def scalarEval12 (c v0 v1 v2 v3 b1 : ℕ) : ℕ :=
  match c with
  | 0 => v0 + v1 + v2 + v3 - 3 * b1
  | 1 => v0 + v2 + b1 - (v1 + v3)
  | 2 => v0 + v1 + b1 - (v2 + v3)
  | _ => v0 + v3 + b1 - (v1 + v2)

private def scalarTuple12 (c : ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  scalarEval12 c v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2

def k1Scalar (c : ℕ) (u : Bool) : ℕ := scalarTuple12 c (m1Scalars u)

private def weighted12 (minus : Bool) (w : ℕ → ℕ) : ℕ :=
  if minus then 420 * w 2 + 210 * w 4 + 140 * w 6
  else 280 * w 3 + 168 * w 5 + 120 * w 7

private def characterPos12 (c : ℕ) (w : ℕ → ℕ) : ℕ :=
  match c with
  | 0 => w 0 + w 1 + w 2 + w 3
  | 1 => w 0 + w 2
  | 2 => w 0 + w 1
  | _ => w 0 + w 3

private def characterNeg12 (c : ℕ) (w : ℕ → ℕ) : ℕ :=
  match c with
  | 0 => 0
  | 1 => w 1 + w 3
  | 2 => w 2 + w 3
  | _ => w 1 + w 2

private def mixPos12 (c : ℕ) (minus : Bool) (w : ℕ → ℕ → ℕ) (b first : ℕ) : ℕ :=
  (if minus then 0 else first) + weighted12 minus (fun k => characterPos12 c (w · k)) +
    (if c = 0 then 0 else b)

private def mixNeg12 (c : ℕ) (minus : Bool) (w : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  weighted12 minus (fun k => characterNeg12 c (w · k)) + (if c = 0 then 3 * b else 0)

def aggPos (c : ℕ) (u minus : Bool) : ℕ :=
  let t := u.xor minus
  mixPos12 c minus (fun p k => mWord p k t) (biasWord minus t)
    (ones 96 (CELLS12 + 1) * (840 * k1Scalar c t))

def aggNeg (c : ℕ) (u minus : Bool) : ℕ :=
  let t := u.xor minus
  mixNeg12 c minus (fun p k => mWord p k t) (biasWord minus t)

def agg12 (c : ℕ) (u minus : Bool) : ℕ := (aggPos c u minus - aggNeg c u minus) >>> 2

theorem natRow12_le {k c i : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4) (hi : i ≤ CELLS12) (u : Bool) :
    natRow12 k (res12 c) (Even4AP.nodeBin 12 i) u ≤ 2 ^ 74 := by
  rw [← row_spec12 hk hk7 hc i u]
  have hconv : ∀ j, (convPoly12 k c).coeff j ≤ (F0Poly k).coeff j := fun j => by
    rw [F0Poly_eq k hk, finsetSum_coeff]
    exact single_le_sum (f := fun d => (convPoly12 k d).coeff j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hc)
  have hfit24 : ∀ j < len12 k, (F0Poly k).coeff j < 2 ^ 24 := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun j hj => (s1_fits10 j hj).trans (by decide)
    · exact s2.fits24
    · exact s3.fits24
    · exact s4.fits24
    · exact s5.fits24
    · exact s6.fits24
    · exact s7.fits24
  have hlen25 : len12 k ≤ 2 ^ 25 := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hoff_len : offset12 k u + len12 k ≤ 2 ^ 25 := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases u <;> decide
  have hbd_prefix (N : ℕ) (hN : N ≤ len12 k) : moment (offset12 k u) (convPoly12 k c).coeff N ≤ 2 ^ 74 := by
    unfold moment
    have hterm : ∀ j ∈ range N, (offset12 k u + j) * (convPoly12 k c).coeff j ≤ 2 ^ 25 * 2 ^ 24 := fun j hj => by
      have hjL : j < len12 k := (mem_range.mp hj).trans_le hN
      exact Nat.mul_le_mul (by omega) ((hconv j).trans (hfit24 j hjL).le)
    calc ∑ j ∈ range N, (offset12 k u + j) * (convPoly12 k c).coeff j
        ≤ ∑ _j ∈ range N, 2 ^ 25 * 2 ^ 24 := sum_le_sum hterm
      _ = N * (2 ^ 25 * 2 ^ 24) := by simp
      _ ≤ 2 ^ 25 * (2 ^ 25 * 2 ^ 24) := Nat.mul_le_mul_right _ (hN.trans hlen25)
      _ = 2 ^ 74 := by norm_num
  by_cases hk1 : k = 1
  · subst hk1
    have hle : N12 ≤ cut0_12 1 u + 4 * i := by
      have h0 : N12 ≤ cut0_12 1 u := by cases u <;> decide
      omega
    unfold moment
    rw [show cut0_12 1 u + 4 * i = N12 + (cut0_12 1 u + 4 * i - N12) by omega, sum_range_add]
    have hz : ∑ j ∈ range (cut0_12 1 u + 4 * i - N12), (offset12 1 u + (N12 + j)) * (convPoly12 1 c).coeff (N12 + j) = 0 :=
      sum_eq_zero fun j _ => by
        have hc0 : (convPoly12 1 c).coeff (N12 + j) ≤ 0 := (hconv _).trans (F0Poly1_deg _ (by omega)).le
        rw [Nat.le_zero.mp hc0, Nat.mul_zero]
    rw [hz, Nat.add_zero]
    exact hbd_prefix N12 (by decide)
  · have hlast : cut0_12 k u + 4 * CELLS12 ≤ len12 k := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases u <;> decide
    have hlim : cut0_12 k u + 4 * i ≤ len12 k := by omega
    exact hbd_prefix _ hlim

theorem atNode12_le {c i : ℕ} (hc : c < 4) (hi : i ≤ CELLS12) (u minus : Bool) :
    atNode12 (res12 c) i u minus ≤ 1408 * 2 ^ 74 := by
  have hrow (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) := natRow12_le hk hk7 hc hi (u.xor minus)
  cases minus <;> simp only [atNode12, part12, positive12, negative12, ite_true, ite_false, Bool.false_eq_true]
  · have h1 := hrow 1 (by decide) (by decide)
    have h3 := hrow 3 (by decide) (by decide)
    have h5 := hrow 5 (by decide) (by decide)
    have h7 := hrow 7 (by decide) (by decide)
    dsimp; omega
  · have h2 := hrow 2 (by decide) (by decide)
    have h4 := hrow 4 (by decide) (by decide)
    have h6 := hrow 6 (by decide) (by decide)
    dsimp; omega

private theorem constSum12_eq_sum (o M : ℕ) : constSum12 o M = ∑ j ∈ range M, (o + j) := by
  exact (Even4AP.Q12Mesh.constSum12 o M).symm


private noncomputable def zPoly12 (p k j : ℕ) : ℤ :=
  match p with
  | 0 => ((F0Poly k).coeff j : ℤ)
  | 1 => (Even4AP.Q12Fac1A.fZ k).coeff j
  | 2 => (Even4AP.Q12Fac2A.fZ k).coeff j
  | _ => (Even4AP.Q12Fac3A.fZ k).coeff j

private theorem offsetCoeff1 {k j : ℕ} (b : Even4AP.Q12Fac1A.SignedLayer k) (hj : j < len12 k) :
    ((b.fp j + 131072 - b.fn j : ℕ) : ℤ) = (Even4AP.Q12Fac1A.fZ k).coeff j + 131072 := by
  have hn := b.hn j hj
  have hd := b.diff j hj
  omega

private theorem offsetCoeff2 {k j : ℕ} (b : Even4AP.Q12Fac2A.SignedLayer k) (hj : j < len12 k) :
    ((b.fp j + 131072 - b.fn j : ℕ) : ℤ) = (Even4AP.Q12Fac2A.fZ k).coeff j + 131072 := by
  have hn := b.hn j hj
  have hd := b.diff j hj
  omega

private theorem offsetCoeff3 {k j : ℕ} (b : Even4AP.Q12Fac3A.SignedLayer k) (hj : j < len12 k) :
    ((b.fp j + 131072 - b.fn j : ℕ) : ℤ) = (Even4AP.Q12Fac3A.fZ k).coeff j + 131072 := by
  have hn := b.hn j hj
  have hd := b.diff j hj
  omega

private theorem gPoly12_eq_z {p k j : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hj : j < len12 k) :
    (gPoly12 p k j : ℤ) = zPoly12 p k j + 131072 := by
  have h : 1 ≤ k ∧ k ≤ 7 := ⟨hk, hk7⟩
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl <;>
    simp only [gPoly12, zPoly12, dif_pos h]
  · exact offsetCoeff1 (layer1 k hk hk7) hj
  · exact offsetCoeff2 (layer2 k hk hk7) hj
  · exact offsetCoeff3 (layer3 k hk hk7) hj

private theorem moment_signed_eq {p k M o : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) (hk : 1 ≤ k) (hk7 : k ≤ 7) (hM : M ≤ len12 k) :
    ((moment o (gPoly12 p k) M : ℕ) : ℤ) =
      (∑ j ∈ range M, ((o + j : ℕ) : ℤ) * zPoly12 p k j) + (131072 * constSum12 o M : ℤ) := by
  unfold moment
  rw [constSum12_eq_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj
  rw [gPoly12_eq_z hp hp3 hk hk7 ((Finset.mem_range.mp hj).trans_le hM)]
  ring

private theorem mWord_eq {p k : ℕ} (hp : p ≤ 3) (hk : 2 ≤ k) (hk7 : k ≤ 7) (u : Bool) :
    mWord p k u = packed 96 (CELLS12 + 1) (fun i => moment (offset12 k u) (gPoly12 p k) (cut0_12 k u + 4 * i)) := by
  have h : 2 ≤ k ∧ k ≤ 7 := ⟨hk, hk7⟩
  rw [mWord, dif_pos hp, dif_pos h]
  exact (momentTable12 p hp k hk hk7 u).sound

private theorem layer_wh_eq {k c M : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) (hc : c < 4) (hM : M ≤ len12 k) (u : Bool) :
    let o := offset12 k u
    let b := 131072 * constSum12 o M
    let m0 := moment o (gPoly12 0 k) M
    let m1 := moment o (gPoly12 1 k) M
    let m2 := moment o (gPoly12 2 k) M
    let m3 := moment o (gPoly12 3 k) M
    (match c with | 0 => m0 + m1 + m2 + m3 | 1 => m0 + m2 + b | 2 => m0 + m1 + b | _ => m0 + m3 + b) =
      (match c with | 0 => 3 * b | 1 => m1 + m3 | 2 => m2 + m3 | _ => m1 + m2) +
        4 * moment o (convPoly12 k c).coeff M :=
  by
  intro o b m0 m1 m2 m3
  have e1 := moment_signed_eq (p := 1) (k := k) (M := M) (o := o) (by decide) (by decide) hk hk7 hM
  have e2 := moment_signed_eq (p := 2) (k := k) (M := M) (o := o) (by decide) (by decide) hk hk7 hM
  have e3 := moment_signed_eq (p := 3) (k := k) (M := M) (o := o) (by decide) (by decide) hk hk7 hM
  have e0 : (m0 : ℤ) = ∑ j ∈ range M, ((o + j : ℕ) : ℤ) * zPoly12 0 k j := by
    dsimp only [m0, gPoly12, zPoly12]; unfold moment; push_cast <;> rfl
  have hsum : ((m0 : ℤ) + sign12 1 c * ((m1 : ℤ) - b) + sign12 2 c * ((m2 : ℤ) - b) + sign12 3 c * ((m3 : ℤ) - b)) =
      4 * (moment o (convPoly12 k c).coeff M : ℤ) := by
    have hcast : (b : ℤ) = 131072 * (constSum12 o M : ℤ) := by
      dsimp only [b]
      push_cast <;> rfl
    rw [e0, e1, e2, e3, hcast]
    simp only [add_sub_cancel_right]
    unfold moment
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hw := wh_coeff_id k c j hk hc
    change ((o : ℤ) + j) * ((F0Poly k).coeff j : ℤ) +
        sign12 1 c * (((o : ℤ) + j) * (Even4AP.Q12Fac1A.fZ k).coeff j) +
        sign12 2 c * (((o : ℤ) + j) * (Even4AP.Q12Fac2A.fZ k).coeff j) +
        sign12 3 c * (((o : ℤ) + j) * (Even4AP.Q12Fac3A.fZ k).coeff j) =
      4 * (((o : ℤ) + j) * ((convPoly12 k c).coeff j : ℤ))
    linear_combination ((o : ℤ) + j) * hw
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    norm_num [sign12] at hsum ⊢ <;> omega

section OneMoment

private theorem gFun0 (k : ℕ) : gPoly12 0 k = (F0Poly k).coeff := rfl

private theorem tupleFromMoments12 (F : (ℕ → ℕ) → ℕ) (v0 v1 v2 v3 b : ℕ)
    (e0 : v0 = F (F0Poly 1).coeff)
    (e1 : v1 = F (fun j => Even4AP.Q12Fac1A.b1.fp j + 131072 - Even4AP.Q12Fac1A.b1.fn j))
    (e2 : v2 = F (fun j => Even4AP.Q12Fac2A.b1.fp j + 131072 - Even4AP.Q12Fac2A.b1.fn j))
    (e3 : v3 = F (fun j => Even4AP.Q12Fac3A.b1.fp j + 131072 - Even4AP.Q12Fac3A.b1.fn j)) :
    (v0, v1, v2, v3, b) = (F (gPoly12 0 1), F (gPoly12 1 1), F (gPoly12 2 1), F (gPoly12 3 1), b) := by
  have h0 := e0.trans (congrArg F (gFun0 1).symm)
  have h1 := e1.trans (congrArg F (gFun1 1 (by decide) (by decide) Even4AP.Q12Fac1A.b1 layer1At1).symm)
  have h2 := e2.trans (congrArg F (gFun2 1 (by decide) (by decide) Even4AP.Q12Fac2A.b1 layer2At1).symm)
  have h3 := e3.trans (congrArg F (gFun3 1 (by decide) (by decide) Even4AP.Q12Fac3A.b1 layer3At1).symm)
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 rfl)))

private theorem k1Data12_eq (u : Bool) :
    m1Scalars u = (moment (offset12 1 u) (gPoly12 0 1) N12,
      moment (offset12 1 u) (gPoly12 1 1) N12, moment (offset12 1 u) (gPoly12 2 1) N12,
      moment (offset12 1 u) (gPoly12 3 1) N12, 131072 * constSum12 (offset12 1 u) N12) := by
  have h0 (t : Bool) : moment1FromChunks 10 (offset12 1 t) s1.val =
      moment (offset12 1 t) (F0Poly 1).coeff N12 :=
    moment1FromChunks_eq 10 (offset12 1 t) (by decide) (by decide) (F0Poly 1).coeff s1_fits10 s1.val s1_eq
  cases u
  · exact tupleFromMoments12 (fun f => moment (offset12 1 false) f N12) m0_1_lo.val
      Even4AP.Q12Fac1A.m1_1_lo.val Even4AP.Q12Fac2A.m2_1_lo.val Even4AP.Q12Fac3A.m3_1_lo.val
      (131072 * constSum12 (offset12 1 false) N12) (m0_1_lo.property.trans (h0 false))
      Even4AP.Q12Fac1A.m1_1_lo_eq Even4AP.Q12Fac2A.m2_1_lo_eq Even4AP.Q12Fac3A.m3_1_lo_eq
  · exact tupleFromMoments12 (fun f => moment (offset12 1 true) f N12) m0_1_hi.val
      Even4AP.Q12Fac1A.m1_1_hi.val Even4AP.Q12Fac2A.m2_1_hi.val Even4AP.Q12Fac3A.m3_1_hi.val
      (131072 * constSum12 (offset12 1 true) N12) (m0_1_hi.property.trans (h0 true))
      Even4AP.Q12Fac1A.m1_1_hi_eq Even4AP.Q12Fac2A.m2_1_hi_eq Even4AP.Q12Fac3A.m3_1_hi_eq

private theorem scalarFromBalance12 (c v0 v1 v2 v3 b t : ℕ) (hc : c < 4)
    (h : (match c with | 0 => v0 + v1 + v2 + v3 | 1 => v0 + v2 + b | 2 => v0 + v1 + b | _ => v0 + v3 + b) =
      (match c with | 0 => 3 * b | 1 => v1 + v3 | 2 => v2 + v3 | _ => v1 + v2) + 4 * t) :
    scalarEval12 c v0 v1 v2 v3 b = 4 * t := by
  have cancel (p n t : ℕ) (hp : p = n + 4 * t) : p - n = 4 * t := by omega
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    exact cancel _ _ _ h

private theorem applyScalar12 (c : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) (v0 v1 v2 v3 b raw row : ℕ)
    (hs : s = (v0, v1, v2, v3, b)) (hv : scalarEval12 c v0 v1 v2 v3 b = 4 * raw)
    (hr : raw = row) : scalarTuple12 c s = 4 * row := by
  subst s
  exact hv.trans (congrArg (4 * ·) hr)

private theorem k1Scalar_eq {c i : ℕ} (hc : c < 4) (u : Bool) :
    k1Scalar c u = 4 * natRow12 1 (res12 c) (Even4AP.nodeBin 12 i) u := by
  have hrow := row_spec12 (k := 1) (c := c) (by decide) (by decide) hc i u
  have hle : N12 ≤ cut0_12 1 u + 4 * i := by
    have h0 : N12 ≤ cut0_12 1 u := by cases u <;> decide
    omega
  have hconv : ∀ j, (convPoly12 1 c).coeff j ≤ (F0Poly 1).coeff j := fun j => by
    rw [F0Poly_eq 1 (by decide), finsetSum_coeff]
    exact single_le_sum (f := fun d => (convPoly12 1 d).coeff j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hc)
  have hmom : moment (offset12 1 u) (convPoly12 1 c).coeff (cut0_12 1 u + 4 * i) =
      moment (offset12 1 u) (convPoly12 1 c).coeff N12 := by
    unfold moment
    rw [show cut0_12 1 u + 4 * i = N12 + (cut0_12 1 u + 4 * i - N12) by omega, sum_range_add]
    have hz : ∑ j ∈ range (cut0_12 1 u + 4 * i - N12), (offset12 1 u + (N12 + j)) * (convPoly12 1 c).coeff (N12 + j) = 0 :=
      sum_eq_zero fun j _ => by
        have hc0 : (convPoly12 1 c).coeff (N12 + j) ≤ 0 := (hconv _).trans (F0Poly1_deg _ (by omega)).le
        rw [Nat.le_zero.mp hc0, Nat.mul_zero]
    rw [hz, Nat.add_zero]
  let o := offset12 1 u
  let v (p : ℕ) := moment o (gPoly12 p 1) N12
  have weighted := scalarFromBalance12 c (v 0) (v 1) (v 2) (v 3) (131072 * constSum12 o N12)
    (moment o (convPoly12 1 c).coeff N12) hc
    (layer_wh_eq (k := 1) (c := c) (M := N12) (by decide) (by decide) hc (by decide) u)
  exact applyScalar12 c (m1Scalars u) (v 0) (v 1) (v 2) (v 3) (131072 * constSum12 o N12)
    (moment o (convPoly12 1 c).coeff N12) (natRow12 1 (res12 c) (Even4AP.nodeBin 12 i) u)
    (k1Data12_eq u) weighted (hmom.symm.trans hrow)

end OneMoment

private def layerBalance12 (c : ℕ) (v : ℕ → ℕ) (b r : ℕ) : Prop :=
  (match c with
    | 0 => v 0 + v 1 + v 2 + v 3
    | 1 => v 0 + v 2 + b
    | 2 => v 0 + v 1 + b
    | _ => v 0 + v 3 + b) =
  (match c with | 0 => 3 * b | 1 => v 1 + v 3 | 2 => v 2 + v 3 | _ => v 1 + v 2) + 4 * r

private theorem mixPoint12 (c : ℕ) (hc : c < 4) (minus : Bool) (v : ℕ → ℕ → ℕ) (b r : ℕ → ℕ)
    (h : ∀ k, 2 ≤ k → k ≤ 7 → layerBalance12 c (v · k) (b k) (r k)) :
    mixPos12 c minus v (weighted12 minus b) (840 * (4 * r 1)) =
    mixNeg12 c minus v (weighted12 minus b) + 4 * part12 minus (fun m => r (m.val + 1)) := by
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  clear h
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> cases minus <;>
    norm_num [mixPos12, mixNeg12, weighted12, characterPos12, characterNeg12, part12,
      positive12, negative12, layerBalance12] at h2 h3 h4 h5 h6 h7 ⊢ <;> omega

private theorem mixPacked12 (n c : ℕ) (hc : c < 4) (minus : Bool)
    (words : ℕ → ℕ → ℕ) (b first : ℕ) (v : ℕ → ℕ → ℕ → ℕ) (bias firstAt : ℕ → ℕ)
    (hw : ∀ p k, p ≤ 3 → 2 ≤ k → k ≤ 7 → words p k = packed 96 n (v p k))
    (hb : b = packed 96 n bias) (hf : first = packed 96 n firstAt) :
    mixPos12 c minus words b first =
        packed 96 n (fun i => mixPos12 c minus (fun p k => v p k i) (bias i) (firstAt i)) ∧
      mixNeg12 c minus words b =
        packed 96 n (fun i => mixNeg12 c minus (fun p k => v p k i) (bias i)) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> cases minus <;>
    simp (disch := decide) [mixPos12, mixNeg12, weighted12, characterPos12, characterNeg12,
      hw, hb, hf, scale_pack, pack_add]

section AggregateWords

theorem agg12_eq {c : ℕ} (hc : c < 4) (u minus : Bool) :
    agg12 c u minus = packed 96 (CELLS12 + 1) (fun i => atNode12 (res12 c) i u minus) := by
  let t := u.xor minus
  let cutAt (k i : ℕ) := cut0_12 k t + 4 * i
  let val (p k i : ℕ) := moment (offset12 k t) (gPoly12 p k) (cutAt k i)
  let b (k i : ℕ) := 131072 * constSum12 (offset12 k t) (cutAt k i)
  let row (k i : ℕ) := natRow12 k (res12 c) (Even4AP.nodeBin 12 i) t
  let biasAt (i : ℕ) := weighted12 minus (b · i)
  let firstAt (i : ℕ) := 840 * (4 * row 1 i)
  let posAt (i : ℕ) := mixPos12 c minus (fun p k => val p k i) (biasAt i) (firstAt i)
  let negAt (i : ℕ) := mixNeg12 c minus (fun p k => val p k i) (biasAt i)
  have hlen (k i : ℕ) (hk : 2 ≤ k) (hk7 : k ≤ 7) (hi : i < CELLS12 + 1) : cutAt k i ≤ len12 k := by
    have hlast : cut0_12 k t + 4 * CELLS12 ≤ len12 k := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases t <;> decide
    dsimp only [cutAt]
    omega
  have hw (p k : ℕ) (hp : p ≤ 3) (hk : 2 ≤ k) (hk7 : k ≤ 7) :
      mWord p k t = packed 96 (CELLS12 + 1) (val p k) := mWord_eq hp hk hk7 t
  have hb : biasWord minus t = packed 96 (CELLS12 + 1) biasAt :=
    (biasWord_eq minus t).trans (pack_congr 96 _ fun i _ => biasWord_eval minus t i)
  have hf : ones 96 (CELLS12 + 1) * (840 * k1Scalar c t) = packed 96 (CELLS12 + 1) firstAt :=
    (constant_eq 96 (CELLS12 + 1) _ (by decide)).trans
      (pack_congr 96 _ fun i _ => congrArg (840 * ·) (k1Scalar_eq (i := i) hc t))
  have packs : aggPos c u minus = packed 96 (CELLS12 + 1) posAt ∧
      aggNeg c u minus = packed 96 (CELLS12 + 1) negAt :=
    mixPacked12 _ c hc minus (fun p k => mWord p k t) _ _ val biasAt firstAt hw hb hf
  have diff (i : ℕ) (hi : i < CELLS12 + 1) :
      negAt i ≤ posAt i ∧ posAt i - negAt i = 4 * atNode12 (res12 c) i u minus := by
    have lanes (k : ℕ) (hk : 2 ≤ k) (hk7 : k ≤ 7) :
        layerBalance12 c (fun p => val p k i) (b k i) (row k i) := by
      have hbefore : layerBalance12 c (fun p => val p k i) (b k i)
          (moment (offset12 k t) (convPoly12 k c).coeff (cutAt k i)) := by
        have e := layer_wh_eq (k := k) (c := c) (by omega) hk7 hc (hlen k i hk hk7 hi) t
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact e
      exact (congrArg (layerBalance12 c (fun p => val p k i) (b k i))
        (row_spec12 (k := k) (by omega) hk7 hc i t)).mp hbefore
    have balance : posAt i = negAt i + 4 * atNode12 (res12 c) i u minus :=
      mixPoint12 c hc minus (fun p k => val p k i) (b · i) (row · i) lanes
    have cancel (p n r : ℕ) (he : p = n + 4 * r) : n ≤ p ∧ p - n = 4 * r := by omega
    exact cancel _ _ _ balance
  have wp : aggPos c u minus - aggNeg c u minus = packed 96 (CELLS12 + 1) (fun i => posAt i - negAt i) :=
    (congrArg₂ Nat.sub packs.1 packs.2).trans (pack_sub _ _ _ _ fun i hi => (diff i hi).1)
  have divisible (i : ℕ) (hi : i < CELLS12 + 1) : 4 ∣ posAt i - negAt i :=
    ⟨atNode12 (res12 c) i u minus, (diff i hi).2⟩
  have quarter (p n r : ℕ) (h : p - n = 4 * r) : (p - n) / 4 = r := by omega
  exact (congrArg (fun w : ℕ => w >>> 2) wp).trans
    ((div4_packed _ _ divisible).trans (pack_congr 96 _ fun i hi => quarter _ _ _ (diff i hi).2))

end AggregateWords

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def ones12C : {v : ℕ // v = ones 96 (CELLS12 + 1)} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def biasC : {v : ℕ // v = ones 96 CELLS12 * bias} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bwFF : {v : ℕ // v = biasWord false false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bwFT : {v : ℕ // v = biasWord false true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bwTF : {v : ℕ // v = biasWord true false} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bwTT : {v : ℕ // v = biasWord true true} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private noncomputable def bwCache (minus upper : Bool) : ℕ :=
  match minus, upper with
  | false, false => bwFF.val
  | false, true => bwFT.val
  | true, false => bwTF.val
  | true, true => bwTT.val

private theorem bwCache_eq (minus upper : Bool) : bwCache minus upper = biasWord minus upper := by
  cases minus <;> cases upper
  · exact bwFF.property
  · exact bwFT.property
  · exact bwTF.property
  · exact bwTT.property

private def agg12Fast (c : ℕ) (u minus : Bool) : ℕ :=
  let t := u.xor minus
  let w := fun p k => mWord p k t
  let b := bwCache minus t
  let first := ones12C.val * (840 * k1Scalar c t)
  (mixPos12 c minus w b first - mixNeg12 c minus w b) >>> 2

private theorem agg12Fast_eq (c : ℕ) (u minus : Bool) : agg12Fast c u minus = agg12 c u minus := by
  simp only [agg12Fast, agg12, aggPos, aggNeg, bwCache_eq, ones12C.property]

def checkClass12 (c : ℕ) (g : Grid12) : Bool :=
  let b := ones 96 CELLS12 * bias
  pageTest 96 CELLS12 (g.lo + cut 96 CELLS12 0 (agg12 c false true)) (b + cut 96 CELLS12 0 (agg12 c false false)) &&
  pageTest 96 CELLS12 (b + cut 96 CELLS12 1 (agg12 c true false)) (g.hi + cut 96 CELLS12 1 (agg12 c true true))

private def checkClass12Fast (c : ℕ) : Bool :=
  let b := biasC.val
  pageTest 96 CELLS12 (gridLo.val + cut 96 CELLS12 0 (agg12Fast c false true)) (b + cut 96 CELLS12 0 (agg12Fast c false false)) &&
  pageTest 96 CELLS12 (b + cut 96 CELLS12 1 (agg12Fast c true false)) (gridHi.val + cut 96 CELLS12 1 (agg12Fast c true true))

private theorem checkClass12Fast_eq (c : ℕ) : checkClass12Fast c = checkClass12 c grid12 := by
  have hlo : gridLo.val = grid12.lo := rfl
  have hhi : gridHi.val = grid12.hi := rfl
  simp only [checkClass12Fast, checkClass12, agg12Fast_eq, biasC.property, hlo, hhi]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate0 : {_u : PUnit.{1} // checkClass12Fast 0 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate1 : {_u : PUnit.{1} // checkClass12Fast 1 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate2 : {_u : PUnit.{1} // checkClass12Fast 2 = true} := ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gate3 : {_u : PUnit.{1} // checkClass12Fast 3 = true} := ⟨(), by decide +kernel⟩

theorem all_checked12 {c : ℕ} (hc : c < 4) {i : ℕ} (hi : i < CELLS12) : checked12 (res12 c) i := by
  have hok : checkClass12 c grid12 = true := by
    rw [← checkClass12Fast_eq]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
    · exact gate0.2
    · exact gate1.2
    · exact gate2.2
    · exact gate3.2
  have hfit (u m : Bool) : Fits 96 (CELLS12 + 1) (fun j => atNode12 (res12 c) j u m) := fun j hj =>
    lt_of_le_of_lt (atNode12_le hc (by omega) u m) (by decide)
  have hclip (s : ℕ) (hs : s ≤ 1) (u m : Bool) :
      cut 96 CELLS12 s (agg12 c u m) = packed 96 CELLS12 (fun j => atNode12 (res12 c) (s + j) u m) := by
    rw [agg12_eq hc u m, cut_eq _ (hfit u m) (by omega)]
  simp only [checkClass12, Bool.and_eq_true_iff] at hok
  obtain ⟨hL, hR⟩ := hok
  simp only [pageTest, beq_iff_eq, Nat.one_shiftLeft] at hL hR
  have gridLow (g : Grid12) : g.lo = packed 96 CELLS12 (level K12 false) := g.lo_eq
  have gridHigh (g : Grid12) : g.hi = packed 96 CELLS12 (level K12 true) := g.hi_eq
  rw [gridLow grid12, hclip 0 (by decide) false false, hclip 0 (by decide) false true,
    constant_eq 96 CELLS12 bias (by decide), pack_add, pack_add] at hL
  rw [gridHigh grid12, hclip 1 (by decide) true true, hclip 1 (by decide) true false,
    constant_eq 96 CELLS12 bias (by decide), pack_add, pack_add] at hR
  simp only [Nat.zero_add] at hL
  have hbdL1 : ∀ j < CELLS12, level K12 false j + atNode12 (res12 c) j false true < 2 ^ (96 - 1) := fun j hj => by
    have h1 := bounded K12 false j; have h2 := atNode12_le hc hj.le false true
    exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) (by decide : limit + 1408 * 2 ^ 74 ≤ 2 ^ (96 - 1))
  have hbdL2 : ∀ j < CELLS12, bias + atNode12 (res12 c) j false false < 2 ^ (96 - 1) := fun j hj => by
    have h2 := atNode12_le hc hj.le false false
    exact lt_of_le_of_lt (Nat.add_le_add_left h2 bias) (by decide : bias + 1408 * 2 ^ 74 < 2 ^ (96 - 1))
  have hbdR1 : ∀ j < CELLS12, bias + atNode12 (res12 c) (1 + j) true false < 2 ^ (96 - 1) := fun j hj => by
    have h2 := atNode12_le (i := 1 + j) hc (by omega) true false
    exact lt_of_le_of_lt (Nat.add_le_add_left h2 bias) (by decide : bias + 1408 * 2 ^ 74 < 2 ^ (96 - 1))
  have hbdR2 : ∀ j < CELLS12, level K12 true j + atNode12 (res12 c) (1 + j) true true < 2 ^ (96 - 1) := fun j hj => by
    have h1 := bounded K12 true j; have h2 := atNode12_le (i := 1 + j) hc (by omega) true true
    exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) (by decide : limit + 1408 * 2 ^ 74 ≤ 2 ^ (96 - 1))
  have hleL := tagged_le (by decide : 0 < 96) _ _ hbdL1 hbdL2 hL hi
  have hleR := tagged_le (by decide : 0 < 96) _ _ hbdR1 hbdR2 hR hi
  have hsL := signed12 (res12 c) i false
  have hsR := signed12 (res12 c) (i + 1) true
  simp only [Bool.false_eq_true, ite_false] at hsL
  simp only [ite_true] at hsR
  rw [show 1 + i = i + 1 by omega] at hleR
  refine (grid12.cert i hi).valid (res12 c) ?_ ?_
  · change (level K12 false i : ℤ) - bias ≤ (ShortInt.shortBox (Even4AP.rate 12) 12 HistTile.bound (res12 c) (Even4AP.nodeBin 12 i)).lo
    rw [← hsL]; omega
  · change (ShortInt.shortBox (Even4AP.rate 12) 12 HistTile.bound (res12 c) (Even4AP.nodeBin 12 (i + 1))).hi ≤ (level K12 true i : ℤ) - bias
    rw [← hsR]; omega

private theorem compareBounds12 {h D r C l u lo hi v w L : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo - D * L ≤ D * v) (wu : D * w ≤ hi)
    (t1 : (u * D - h * lo) * C ≤ D * h * l * r) (t2 : (h * hi - l * D) * C ≤ D * h * l * r) :
    u / h - (l * r) / C - L ≤ v ∧ w ≤ l / h + (l * r) / C := by
  have pos : 0 < h * C * D := by positivity
  have l1 := mul_le_mul_of_nonneg_left vl (show 0 ≤ h * C by positivity)
  have l2 := mul_le_mul_of_nonneg_left wu (show 0 ≤ h * C by positivity)
  have eq1 : (u / h - (l * r) / C - L) * (h * C * D) = D * C * u - D * h * l * r - h * C * D * L := by
    field_simp
  have eq2 : (l / h + (l * r) / C) * (h * C * D) = D * C * l + D * h * l * r := by
    field_simp
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [eq1]
    have hstep1 : D * C * u - D * h * l * r ≤ h * C * lo := by linarith only [t1]
    linarith only [hstep1, l1]
  · apply le_of_mul_le_mul_right _ pos
    rw [eq2]
    have hstep2 : h * C * hi ≤ D * C * l + D * h * l * r := by linarith only [t2]
    linarith only [hstep2, l2]

private theorem cell12 {a i : ℕ} (ha : a < 12) (hc : a.Coprime 12) (ok : checked12 a i) :
    let l := node12 i
    let u := node12 (i + 1)
    let budget := (l : ℝ) / ((Even4AP.slabDen l : ℝ) * Real.log (u : ℝ))
    2 ≤ l ∧ (u : ℝ) / (12 : ℕ).totient - budget - Real.log (l : ℝ) ≤ psi 12 a l ∧
      psi 12 a u ≤ (l : ℝ) / (12 : ℕ).totient + budget := by
  obtain ⟨hl3, hlu, hu12, tt⟩ := ok
  let l := node12 i
  let u := node12 (i + 1)
  let j := logBin (Even4AP.rate 12) u
  change 3 ≤ l at hl3
  change l ≤ u at hlu
  change u ≤ 12000000000000 at hu12
  have err := Even4AP.uniform_bounds 12 hq12
  have lowB := (NodeCertEven.soundEven hq12 ha hc hl3 (hlu.trans hu12) err).1
  have upB := (NodeCertEven.soundEven hq12 ha hc (hl3.trans hlu) hu12 err).2
  have lp : ((boxEven 12 a l).lo : ℝ) - (den 12 : ℝ) * Real.log (l : ℝ) ≤ (den 12 : ℝ) * psi 12 a l := lowB
  have up : (den 12 : ℝ) * psi 12 a u ≤ ((boxEven 12 a u).hi : ℝ) := upB
  have hp : (0 : ℝ) < (12 : ℕ).totient := by exact_mod_cast (by decide : 0 < (12 : ℕ).totient)
  have dp : (0 : ℝ) < den 12 := by exact_mod_cast (by decide : 0 < den 12)
  have rp : (0 : ℝ) < (Even4AP.rate 12 : ℕ) := by exact_mod_cast (by decide : 0 < (Even4AP.rate 12 : ℕ))
  have hsd_pos : (0 : ℝ) < Even4AP.slabDen l := by exact_mod_cast Even4AP.slabDen_pos l
  have cp : (0 : ℝ) < (Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1) := by positivity
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have upperLog : ((Even4AP.rate 12 : ℕ) : ℝ) * Real.log (u : ℝ) ≤ (j : ℝ) + 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ rp).1 (logBin_bounds (Even4AP.rate 12) (n := u) (by omega)).2).le
  have budget : (l : ℝ) * (Even4AP.rate 12 : ℕ) / ((Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1)) ≤
      (l : ℝ) / ((Even4AP.slabDen l : ℝ) * Real.log (u : ℝ)) := by
    rw [div_le_div_iff₀ cp (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left upperLog (show 0 ≤ (l : ℝ) * (Even4AP.slabDen l : ℝ) by positivity)
    linarith only [hmul]
  simp only [testEven, Bool.and_eq_true_iff, decide_eq_true_eq] at tt
  have lh : ((u : ℝ) * den 12 - ((12 : ℕ).totient : ℝ) * (boxEven 12 a l).lo) * ((Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1)) ≤
      (den 12 : ℝ) * (12 : ℕ).totient * l * (Even4AP.rate 12 : ℕ) := by exact_mod_cast tt.1
  have uh : (((12 : ℕ).totient : ℝ) * (boxEven 12 a u).hi - (l : ℝ) * den 12) * ((Even4AP.slabDen l : ℝ) * ((j : ℝ) + 1)) ≤
      (den 12 : ℝ) * (12 : ℕ).totient * l * (Even4AP.rate 12 : ℕ) := by exact_mod_cast tt.2
  obtain ⟨h1, h2⟩ := compareBounds12 hp dp cp lp up lh uh
  exact ⟨by omega, by linarith only [h1, budget], by linarith only [h2, budget]⟩

private theorem bracket12 (n : ℕ) (lo : node12 0 ≤ n) (hi : n ≤ node12 CELLS12) :
    ∃ i < CELLS12, node12 i ≤ n ∧ n ≤ node12 (i + 1) := by
  suffices h : ∀ k : ℕ, 0 < k → n ≤ node12 k → ∃ i < k, node12 i ≤ n ∧ n ≤ node12 (i + 1) from h CELLS12 (by decide) hi
  intro k hc hn
  induction k with
  | zero => exact absurd hc (by omega)
  | succ m ih =>
    by_cases hm0 : m = 0
    · exact ⟨0, by omega, by simpa only [hm0] using lo, by simpa only [hm0] using hn⟩
    · have hp : 0 < m := by omega
      by_cases hnm : n ≤ node12 m
      · obtain ⟨i, hlt, h1, h2⟩ := ih hp hnm; exact ⟨i, by omega, h1, h2⟩
      · exact ⟨m, by omega, by omega, hn⟩

theorem bound12 {a n : ℕ} (ha : a < 12) (hc : a.Coprime 12) (hn : 1000000000000 ≤ n) :
    |∑ x11 ∈ Finset.range (n + 1) with Nat.mod x11 12 = Nat.mod a 12 ∧ Nat.Prime x11, Real.log (x11 : ℝ) -
        (n : ℝ) / ((12 : ℕ).totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        (Real.log 4 * Real.sqrt (n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  by_cases hlow : n ≤ Even4AP.threshold 12
  · have hmod : (a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11) := by
      have hcd : Nat.gcd a 12 = 1 := hc
      interval_cases a <;> simp_all (config := {decide := true})
    have hres : ∃ c < 4, res12 c = a := by
      rcases hmod with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
    obtain ⟨c, hc4, hrc⟩ := hres
    have hend := endpoints12
    have hcc : Even4AP.cellCount 12 = CELLS12 := by decide
    rw [hcc] at hend
    obtain ⟨i, hi, hln, hnu⟩ := bracket12 n (hend.1.trans hn) (hlow.trans hend.2.1)
    have hok : checked12 a i := by rw [← hrc]; exact all_checked12 hc4 hi
    obtain ⟨hl2, hlo, hup⟩ := cell12 ha hc hok
    have hsd_pos : (0 : ℝ) < Even4AP.slabDen n := by exact_mod_cast Even4AP.slabDen_pos n
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsd_anti : (Even4AP.slabDen n : ℝ) ≤ (Even4AP.slabDen (node12 i) : ℝ) := by
      exact_mod_cast Even4AP.slabDen_antitone hln
    have hsd_node : (0 : ℝ) < Even4AP.slabDen (node12 i) := hsd_pos.trans_le hsd_anti
    have hbi := interpolateEven (Even4AP.slabDen (node12 i) : ℝ) hsd_node 12 a (node12 i) n (node12 (i + 1)) hl2 hln hnu hlo hup
    have hdiv : (n : ℝ) / ((Even4AP.slabDen (node12 i) : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / ((Even4AP.slabDen n : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (mul_le_mul_of_nonneg_right hsd_anti hlogn.le)
    have hb : |psi 12 a n - (n : ℝ) / ((12 : ℕ).totient : ℝ)| ≤ (n : ℝ) / ((Even4AP.slabDen n : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ) :=
      hbi.trans (by linarith only [hdiv])
    have hpsi_eq : psiAP (n : ℝ) 12 a = psi 12 a n := by
      unfold psiAP psi
      rw [Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter]
      have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp only [ArithmeticFunction.map_zero, ite_self, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : Nat.ModEq 12 k a ↔ Nat.mod k 12 = Nat.mod a 12 := Iff.rfl
      simp [heq]
    have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
    have hpsi : |psiAP (n : ℝ) 12 a - (n : ℝ) / ((12 : ℕ).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
      rw [hpsi_eq]
      exact hb.trans (by linarith only [AnalyticTail.slabDen_le_psi_budget (n := n) hn])
    exact AnalyticTail.theta_of_psi_strong hGRH hn hpsi
  · exact AnalyticTail.high_theta hq12 hc (by omega)

end Even4AP.Q12Checks
end
