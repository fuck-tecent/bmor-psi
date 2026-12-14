import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0B
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac1B
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac2B
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac3B
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Streams

/-!
Packed Walsh histograms at strict cuts for modulus 12.
Adapted under Apache-2.0 from the following published proofs.
* 1t1b5i7, Taskdb224990207d55f40b279c8c, 97e63d23f, Walsh layers and inversion
* wanyank, Task0ad539d62a93ecfbfe274a9d, be18a54a4, packed moment and lane sums
* albertlong007, Task2ad0eab4fc1ead57a1ac07f4, 0ef147177, Sources100 and Sources105,
  sampling and moment streaming

The four component histograms use their original channel widths for cumulative sums.
Only the short final interval is widened to 24 bits. The inverse Walsh transform
applies to the compressed words because the two cumulative moments and all the
remaining bin counts are linear in the channel.
-/

namespace QuadAP.Q12Word

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments

abbrev N : ℕ := 603610
def index (p i : ℕ) : ℕ := 26558790 + p + 4 * i
abbrev full : ℕ := 31575342
def block : ℕ := 2097152

def extractChunk (x w r : ℕ) : ℕ :=
  (x >>> (w * block * r)) &&& ((1 <<< (w * block)) - 1)

theorem padZeros {w n m : ℕ} (h : n ≤ m) (f : ℕ → ℕ)
    (zero : ∀ i, n ≤ i → i < m → f i = 0) : packed w n f = packed w m f := by
  have e : m = n + (m-n) := by omega
  conv_rhs => rw [e]
  rw [packed, packed, Packing.split]
  have tail : word (2^w) (m-n) (fun i => f (n+i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    dsimp only
    rw [zero (n+i) (by omega) (by omega), zero_mul]
  rw [tail, mul_zero, add_zero]

end QuadAP.Q12Word


namespace QuadAP.Q12Word
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.ClassProduct
open PrimePowerAP.FastConvolution

-- Only the two cumulative moments and the last 2,414,448 bins are needed by the gates.
abbrev first : ℕ := 26558782
abbrev tailSize : ℕ := 2414448
abbrev edge : ℕ := 28973230

/-- Moment and sample formulas adapted from Task2ad0eab4fc1ead57a1ac07f4,
    Sources100 and Sources105. -/
def wideMoment (w n offset x : ℕ) :=
  let l := n/2
  let h := n-l
  lowMoment w l offset (cut w l 0 x) +
    lowMoment w h (offset+l) (cut w h l x)

theorem wideMoment_eq {w n len : ℕ} (hw : 24 ≤ w) (up : w ≤ 26) (hn : n ≤ len)
    (cap : n ≤ 2^25) (offset : ℕ) (f : ℕ → ℕ) (fit : Fits w len f) :
    wideMoment w n offset (packed w len f) = moment offset f n := by
  let l := n/2
  let h := n-l
  have eqn : l+h=n := by dsimp [l,h]; omega
  have lc : l ≤ 2^24 := by dsimp [l]; omega
  have hc : h ≤ 2^24 := by dsimp [l,h]; omega
  change lowMoment w l offset (cut w l 0 _) + lowMoment w h (offset+l) (cut w h l _) = _
  rw [cut_eq (s:=0) f fit (show 0+l ≤ len by omega),
      cut_eq (s:=l) f fit (show l+h ≤ len by omega)]
  simp only [Nat.zero_add]
  rw [lowMoment_eq hw up le_rfl lc offset f (fun i hi => fit i (by omega)),
      lowMoment_eq hw up le_rfl hc (offset+l) (fun i => f (l+i)) (fun i hi => fit (l+i) (by omega))]
  unfold moment
  conv_rhs => rw [← eqn, sum_range_add]
  simp only [Nat.add_assoc]

def streamLowMoment (w n offset x : ℕ) :=
  strict (ScalarLayers.trim w n x) fun word =>
    strict (mask (4*w) ((n+3)/4) w) fun lanes =>
      strict ((1 <<< (4*w))-1) fun period =>
        sumWords (fun _ => 1) (fun r =>
          strict (Nat.mod ((word >>> (w*r)) &&& lanes) (period*period)) fun v =>
            (offset+r)*(Nat.mod v period)+4*(v/period)) 4 0

theorem streamLowMoment_eq (w n offset x : ℕ) :
    streamLowMoment w n offset x=lowMoment w n offset x := by
  simp only [streamLowMoment,strict_eq,sumWords_eq,Nat.add_zero,ClassProduct.weighted,one_mul,
    lowMoment,stripe,LaneTools.slice,stats]

def streamDelta (w d n start offset x : ℕ) :=
  strict (cut w (4*n) start x) fun word =>
    strict (mask (4*w) n w) fun lanes =>
      strict (word &&& lanes) fun a =>
        strict ((word >>> w) &&& lanes) fun b =>
          strict ((word >>> (w*2)) &&& lanes) fun c =>
            strict ((word >>> (w*3)) &&& lanes) fun e =>
              strict (a+b+c+e) fun counts =>
                (offset+start)*counts+4*fast d (4*w) counts+(b+2*c+3*e)

theorem streamDelta_eq (w d n start offset x : ℕ) :
    streamDelta w d n start offset x=deltaWord w d n start offset x := by
  simp only [streamDelta,strict_eq,deltaWord,stripe,LaneTools.slice,sum_range_succ,sum_range_zero,
    Nat.mul_zero,Nat.mul_one,Nat.shiftRight_zero,Nat.zero_add,Nat.zero_mul,Nat.one_mul]

def streamSampleWord (w d n start offset x : ℕ) :=
  strict (streamLowMoment w start offset x) fun low =>
    strict (streamDelta w d n start offset x) fun increments =>
      ones (4*w) (n+1)*low+((prefixW (4*w) n increments) <<< (4*w))

theorem streamSampleWord_eq (w d n start offset x : ℕ) :
    streamSampleWord w d n start offset x=NodeMoments.sampleWord w d n start offset x := by
  simp only [streamSampleWord,strict_eq,streamLowMoment_eq,streamDelta_eq,NodeMoments.sampleWord]

def prefixMoment (o x : ℕ) :=
  let l := first/2
  strict (streamLowMoment 24 l o (cut 24 l 0 x)) fun low =>
    low + streamLowMoment 24 (first-l) (o+l) (cut 24 (first-l) l x)

theorem prefixMoment_eq {o : ℕ} {f : ℕ → ℕ} (hf : Fits 24 edge f) :
    prefixMoment o (packed 24 edge f) = moment o f first := by
  simp only [prefixMoment, strict_eq, streamLowMoment_eq]
  exact wideMoment_eq (by decide) (by decide) (by decide) (by decide) o f hf

theorem moment_le {o n : ℕ} {f : ℕ → ℕ} (hf : Fits 24 edge f)
    (hn : n ≤ edge) (ho : o ≤ 7) : moment o f n ≤ rowCap := by
  calc
    _ ≤ ∑ _i ∈ range n, (7 + edge) * 2^24 :=
      sum_le_sum fun i hi => Nat.mul_le_mul (Nat.add_le_add ho ((mem_range.mp hi).le.trans hn))
        (hf i ((mem_range.mp hi).trans_le hn)).le
    _ = n * ((7 + edge) * 2^24) := by simp
    _ ≤ edge * ((7 + edge) * 2^24) := Nat.mul_le_mul_right _ hn
    _ ≤ rowCap := by decide

def bundle (k x : ℕ) : ℕ :=
  strict x fun y =>
    prefixMoment 0 y + ((prefixMoment k y + (cut 24 tailSize first y <<< 96)) <<< 96)

def headMoment (b : ℕ) (u : Bool) : ℕ :=
  (if u then b >>> 96 else b) % 2^96

theorem bundle_spec {k : ℕ} {f : ℕ → ℕ} (hk : k ≤ 7) (hf : Fits 24 edge f) (u : Bool) :
    let b := bundle k (packed 24 edge f)
    headMoment b u = moment (if u then k else 0) f first ∧
    b >>> 192 = packed 24 tailSize (fun i => f (first+i)) := by
  have small : rowCap < 2^96 := by decide
  have h0 := (moment_le hf (by decide : first ≤ edge) (by decide : 0 ≤ 7)).trans_lt small
  have h1 := (moment_le hf (by decide : first ≤ edge) hk).trans_lt small
  have div (a b : ℕ) (h : a < 2^96) : (a + (b <<< 96)) >>> 96 = b := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt h, zero_add]
  have rem (a b : ℕ) (h : a < 2^96) : (a + (b <<< 96)) % 2^96 = a := by
    rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  dsimp only [bundle, headMoment]
  rw [strict_eq, prefixMoment_eq hf, prefixMoment_eq hf, cut_eq f hf (by decide : first + tailSize ≤ edge)]
  constructor
  · cases u
    · exact rem _ _ h0
    · rw [ite_eq_left rfl, div _ _ h0, rem _ _ h1, ite_eq_left rfl]
  · rw [show (192:ℕ) = 96 + 96 by decide, Nat.shiftRight_add, div _ _ h0, div _ _ h1]

def fromBundle (k p : ℕ) (u : Bool) (b : ℕ) : ℕ :=
  ones 96 N * headMoment b u +
    streamSampleWord 24 20 (N-1) (if u then 8+p else 9+p-k)
      (first + if u then k else 0) (b >>> 192)

theorem fromBundle_eq {k p : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) (hu : k ≤ 7) (hp : p < 4)
    (hf : Fits 24 edge f) (u : Bool) :
    fromBundle k p u (bundle k (packed 24 edge f)) =
    packed 96 N (fun i => Strict.moment k (index p i) f u) := by
  let off := if u then k else 0
  let n := if u then 8+p else 9+p-k
  obtain ⟨low,tail⟩ := bundle_spec hu hf u
  have o : first + off ≤ 2^25 := by unfold off first; split <;> omega
  have room : n + 4 * (N-1) ≤ tailSize := by unfold n N tailSize; split <;> omega
  have fits : Fits 24 tailSize (fun i => f (first+i)) :=
    fun i hi => hf _ (by unfold edge first; unfold tailSize at hi; omega)
  rw [fromBundle, low, streamSampleWord_eq, tail, samples_eq (by decide) (by decide) o
    room (by decide) (by decide) _ fits, constant_eq 96 N _ (by decide)]
  change packed 96 N (fun _ => moment off f first) +
    packed 96 N (fun i => moment (first+off) (fun j => f (first+j)) (n+4*i)) = _
  rw [pack_add]
  apply pack_congr
  intro i _
  have hx : (if u then index p i else index p i + 1 - k) = first + (n + 4*i) := by
    unfold index first n
    cases u <;> simp only [ite_false, ite_true, Bool.false_eq_true] <;> omega
  rw [Strict.moment, hx, sum_range_add]
  unfold moment
  apply congrArg₂ Nat.add
  · apply sum_congr rfl; intro j _; rw [Nat.add_comm off j]
  · apply sum_congr rfl; intro j _
    change (first+off+j) * f (first+j) = (first+j+off)*f (first+j)
    rw [Nat.add_right_comm]

end QuadAP.Q12Word

namespace QuadAP.Q12Word

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.BinTransfer PrimePowerAP.NodeMoments
open PrimePowerAP.Packing PrimePowerAP.MomentWords

noncomputable abbrev counts (k a : ℕ) : ℕ → ℕ := count 12 (10^9) (logBin 1048576) k a

structure WordCert (c : ℕ) (m : Fin 7) where
  data : ℕ
  fit : Fits 24 edge (counts (m.val+1) c)
  eq : data = bundle (m.val+1) (packed 24 edge (counts (m.val+1) c))

def saveWord (x : ℕ) (cache : {v : ℕ // v = x} := by
    refine ⟨?v, ?e⟩
    case e => conv => rhs; whnf) : {v : ℕ // v = x} := cache

def piece (p : ℕ) (u : Bool) {c : ℕ} {m : Fin 7} (cert : WordCert c m) :=
  fromBundle (m.val+1) p u cert.data

noncomputable def values (a p : ℕ) (u : Bool) (i : ℕ) (m : Fin 7) :=
  Strict.natRow 1048576 12 (10^9) (m.val+1) a (index p i) u

theorem piece_eq {c p : ℕ} (hp : p < 4) (u : Bool)
    {m : Fin 7} (cert : WordCert c m) :
    piece p u cert = packed 96 N (fun i => values c p u i m) := by
  rw [piece, cert.eq]
  exact fromBundle_eq (Nat.le_add_left 1 _) m.isLt hp cert.fit u

theorem values_le {c p i : ℕ} (hp : p < 4) (hi : i < N) (u : Bool)
    {m : Fin 7} (cert : WordCert c m) : values c p u i m ≤ rowCap := by
  let off := if u then m.val+1 else 0
  let n := if u then index p i else index p i + 1 - (m.val+1)
  have hn : n ≤ edge := by
    unfold n index edge
    unfold N at hi
    split <;> omega
  have ho : off ≤ 7 := by unfold off; split <;> omega
  have bound := moment_le cert.fit hn ho
  simpa only [moment, Nat.add_comm off, off, n, values, Strict.natRow, Strict.moment, counts] using bound

def combined {a : ℕ} (cert : (m : Fin 7) → WordCert a m) (p : ℕ) (u minus : Bool) :=
  Strict.part minus (fun m => piece p (u.xor minus) (cert m))

noncomputable def realSide (a p : ℕ) (u minus : Bool) (i : ℕ) :=
  Strict.part minus (values a p (u.xor minus) i)

theorem combined_eq {a p : ℕ} (hp : p < 4) (u minus : Bool)
    (cert : (m : Fin 7) → WordCert a m) :
    combined cert p u minus = packed 96 N (realSide a p u minus) := by
  cases minus <;>
    simp only [combined, Strict.part, Bool.false_eq_true, ite_true, ite_false,
      piece_eq hp, scale_pack, pack_add] <;>
    apply pack_congr <;> intro i _ <;> rfl

theorem realSide_le {a p i : ℕ} (hp : p < 4) (hi : i < N) (u minus : Bool)
    (cert : (m : Fin 7) → WordCert a m) :
    realSide a p u minus i ≤ 1408 * rowCap := by
  have bound (m : Fin 7) := values_le hp hi (u.xor minus) (cert m)
  have h₀ := bound 0
  have h₁ := bound 1
  have h₂ := bound 2
  have h₃ := bound 3
  have h₄ := bound 4
  have h₅ := bound 5
  have h₆ := bound 6
  unfold realSide Strict.part
  split <;> omega

theorem realSide_sub (a p : ℕ) (u : Bool) (i : ℕ) :
    (realSide a p u false i : ℤ) - realSide a p u true i =
      Strict.side 1048576 12 (10^9) a (index p i) u := by
  cases u <;> rfl

end QuadAP.Q12Word

namespace QuadAP.Q12Word

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.FastConvolution PrimePowerAP.ClassProduct

-- Read the recorded chunks at the original width.  The last chunk can be shorter.
def chunkWord (x w slots : ℕ) := x &&& ((1 <<< (w*block*slots))-1)

private theorem min_join {a b t : ℕ} (h : a ≤ t) : min t (a+b) = a + min b (t-a) := by omega

theorem chunkWord_eq {x w n slots : ℕ} (f : ℕ → ℕ)
    (eq : ∀ r < slots, extractChunk x w r = packed w (min block (n-r*block))
      (fun i => f (r*block+i))) (hn : n ≤ slots * block) :
    chunkWord x w slots = packed w n f := by
  suffices build : ∀ m ≤ slots, chunkWord x w m = packed w (min n (m*block)) f by
    simpa only [min_eq_left hn] using build slots le_rfl
  intro m
  induction m with
  | zero => intro _; simp [chunkWord, packed, word]
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have short := eq m hm
    simp only [chunkWord, extractChunk, Nat.shiftRight_eq_div_pow,
      Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod] at h short ⊢
    rw [Nat.mul_succ (w*block) m, pow_add, Nat.mod_mul, h, short, Nat.succ_mul m block]
    by_cases le : m*block ≤ n
    · rw [min_eq_right le,
        min_join le,
        Nat.mul_assoc w block m, Nat.mul_comm block m, pow_mul 2 w (m*block)]
      exact (Packing.split _ _ _ _).symm
    · have hn₀ : n ≤ m * block := (lt_of_not_ge le).le
      rw [min_eq_left hn₀, min_eq_left (hn₀.trans (Nat.le_add_right _ block)),
        Nat.sub_eq_zero_of_le hn₀]
      simp [packed, word]

def fill (b n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < b then 0 else if i-b < n then f (i-b) else 0

theorem fit_fill {w n : ℕ} {f : ℕ → ℕ} (fit : Fits w n f) (b m : ℕ) :
    Fits w m (fill b n f) := by
  intro i _
  unfold fill
  split_ifs with _ h
  · exact Nat.two_pow_pos _
  · exact fit _ h
  · exact Nat.two_pow_pos _

def place (w b len x : ℕ) := ScalarLayers.trim w len (x <<< (w*b))

theorem place_eq {w n : ℕ} {f : ℕ → ℕ} (fit : Fits w n f) (b len : ℕ) :
    place w b len (packed w n f) = packed w len (fill b n f) := by
  have shift : packed w n f <<< (w*b) = packed w (b+n) (fill b n f) := by
    have zero : word (2^w) b (fill b n f) = 0 :=
      sum_eq_zero (fun i hi => by simp [fill, mem_range.mp hi])
    have whole := Packing.split (2^w) b n (fill b n f)
    rw [zero, zero_add] at whole
    have copy : word (2^w) n (fun j => fill b n f (b+j)) = packed w n f :=
      pack_congr _ _ (fun j hj => by simp [fill, hj])
    rw [copy] at whole
    rw [Nat.shiftLeft_eq, Nat.mul_comm, pow_mul]
    exact whole.symm
  rw [place, shift]
  by_cases le : b+n ≤ len
  · rw [padZeros le (fill b n f) (by
      intro i h _
      unfold fill
      rw [ite_eq_right (by omega : ¬i < b), ite_eq_right (by omega : ¬i-b < n)])]
    exact cut_zero _ (fit_fill fit b len) le_rfl
  exact cut_zero _ (fit_fill fit b (b+n)) (le_of_not_ge le)


-- Extract a window in the original bin coordinates. The rows with an
-- origin after the window start must be padded on the left.
def window (w b x : ℕ) :=
  if first ≤ b then place w (b-first) tailSize x else cut w tailSize (first-b) x

private theorem window_eq {w n : ℕ} {f : ℕ → ℕ} (fit : Fits w n f) (b : ℕ) :
    window w b (packed w n f) = packed w tailSize (fun i => fill b n f (first+i)) := by
  rw [window]
  split
  · rw [place_eq fit]
    apply pack_congr
    intro i _
    have eq : i-(b-first) = first+i-b := by omega
    have lt : i < b-first ↔ first+i < b := by omega
    simp only [fill, eq, lt]
  · let m := n + (first-b) + tailSize
    let g := fun i => if i < n then f i else 0
    have le : n ≤ m := by unfold m; omega
    have good : Fits w m g := by
      intro i _
      dsimp only [g]
      split
      · exact fit i ‹_›
      exact Nat.two_pow_pos _
    rw [← padded w n m f le, cut_eq g good (by unfold m; omega : first-b+tailSize ≤ m)]
    apply pack_congr
    intro i _
    have e : first-b+i = first+i-b := by omega
    simp only [g, fill, ite_eq_right (show ¬first+i < b by omega), e]

-- Ignore bins to the left of the first nonzero source bin when accumulating.
private theorem moment_fill (b n o : ℕ) (f : ℕ → ℕ) :
    moment o (fill b n f) first = ∑ i ∈ range (min (first-b) n), (o+(b+i))*f i := by
  unfold moment
  by_cases le : b ≤ first
  · conv_lhs => rw [show first = b+(first-b) by omega, sum_range_add]
    have zero : (∑ i ∈ range b, (o+i)*fill b n f i) = 0 :=
      sum_eq_zero (fun i hi => by simp [fill, mem_range.mp hi])
    rw [zero, zero_add]
    have ht : (∑ i ∈ range (min (first-b) n), (o+(b+i))*fill b n f (b+i)) =
        ∑ i ∈ range (first-b), (o+(b+i))*fill b n f (b+i) := by
      apply sum_subset (range_mono (min_le_left _ _))
      intro i hi hn
      rw [mem_range] at hi hn
      simp [fill, show ¬i < n by omega]
    rw [← ht]
    apply sum_congr rfl
    intro i hi
    simp [fill, lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)]
  · rw [Nat.sub_eq_zero_of_le (by omega : first ≤ b), min_eq_left (Nat.zero_le _), sum_range_zero]
    exact sum_eq_zero fun i hi => by
      simp [fill, (mem_range.mp hi).trans (lt_of_not_ge le)]

-- Generalization of the four-lane moment sums of PrimePowerAP.MomentWords.
-- Use eight lanes for the 10-bit principal input and four for the other rows.
private theorem slot_exact {w n d r : ℕ} (hw : 0 < w) (hr : r < d)
    (f : ℕ → ℕ) (hf : Fits w (d*n) f) :
    slice (d*w) n (w*r) w (packed w (d*n) f) =
      packed (d*w) n (fun i => f (d*i+r)) := by
  let g := fun j => packed w d (fun v => f (d*j+v))
  have bf (i : ℕ) (hi : i<n) : Fits w d (fun v => f (d*i+v)) := by
    intro v hv
    have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at this
    exact hf _ (by omega)
  have gf : Fits (d*w) n g := fun i hi => (show g i < 2^(w*d) from
    packed_lt w d _ (bf i hi)).trans_eq (by rw [Nat.mul_comm w d])
  have packs : packed (d*w) n g = packed w (d*n) f := by
    rw [Nat.mul_comm d w]
    exact nest w d n f
  have h : w*r + w ≤ d*w := by
    rw [Nat.mul_comm d w, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  rw [← packs, slice_eq (by omega) _ _ _ gf h]
  apply pack_congr
  intro i hi
  exact lane_word w d _ (bf i hi) hr

def lanes (w : ℕ) := if w = 10 then 8 else 4
def size (w t : ℕ) := if w = 10 then (t+7)/8 else (t+3)/4
def Allowed (w : ℕ) := w = 10 ∨ w = 18 ∨ w = 24

def front (w k b t x : ℕ) : ℕ :=
  let d := lanes w
  let n := size w t
  strict (ScalarLayers.trim w t x) fun z =>
    strict (mask (d*w) n w) fun m =>
      strict ((1 <<< (d*w))-1) fun period =>
        sumWords (fun _ => 1) (fun r =>
          strict (Nat.mod ((z >>> (w*r)) &&& m) (period*period)) fun v =>
            let a := Nat.mod v period
            let s := (b+r)*a+d*(v/period)
            s + ((s+k*a) <<< 96)) d 0

theorem front_eq {w k b n : ℕ} (ok : Allowed w) (f : ℕ → ℕ) (fit : Fits w n f) :
    front w k b (min (first-b) n) (packed w n f) =
      moment 0 (fill b n f) first + (moment k (fill b n f) first <<< 96) := by
  let d := lanes w
  let t := min (first-b) n
  let m := size w t
  have ht : t ≤ first := by unfold t; omega
  have tn : t ≤ n := min_le_right _ _
  have hw : 0 < w := by rcases ok with rfl | rfl | rfl <;> decide
  have cap : m ≤ 2^23 := by
    unfold first at ht
    unfold m size
    split <;> omega
  have room : t ≤ d*m := by
    unfold m d lanes size
    split <;> omega
  have big : 2^72 ≤ 2^(d*w) := by rcases ok with rfl | rfl | rfl <;> decide
  have top : 2^w ≤ 2^24 := by rcases ok with rfl | rfl | rfl <;> decide
  let g := fun i => if i < t then f i else 0
  have small (i : ℕ) : g i < 2^w := by
    dsimp [g]
    split
    · exact fit i (lt_of_lt_of_le ‹_› tn)
    · exact Nat.two_pow_pos _
  have read {r : ℕ} (hr : r < d) : stats (d*w) (slice (d*w) m (w*r) w (packed w (d*m) g)) =
      (total (fun i => g (d*i+r)) m, total (fun i => i*g (d*i+r)) m) := by
    rw [slot_exact hw hr _ (fun i _ => small i)]
    apply stats_eq
    · have h := (total_cap (n:=m) (L:=2^24)
        (fun i _ => (small (d*i+r)).le.trans top)).trans (Nat.mul_le_mul_right _ cap)
      omega
    · have h := (total_cap (n:=m) (L:=2^23*2^24)
        (fun i hi => Nat.mul_le_mul (hi.le.trans cap) ((small (d*i+r)).le.trans top))).trans
        (Nat.mul_le_mul_right _ cap)
      omega
  let formula := fun i => (b+i)*g i + (((k+(b+i))*g i) <<< 96)
  have prefix_eq : front w k b t (packed w n f) = ∑ i ∈ range (d*m), formula i := by
    simp only [front, strict_eq, sumWords_eq, ClassProduct.weighted, one_mul, add_zero]
    rw [cut_zero f fit tn, ← padded w t _ f room, regroup d m, sum_comm]
    apply sum_congr rfl
    intro r hr
    let v := stats (d*w) (slice (d*w) m (w*r) w (packed w (d*m) g))
    change (b+r)*v.1+d*v.2 + (((b+r)*v.1+d*v.2+k*v.1) <<< 96) = _
    unfold v
    rw [read (mem_range.mp hr)]
    simp only [total, mul_sum, ← sum_add_distrib, Nat.shiftLeft_eq, sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [formula]
    rw [Nat.shiftLeft_eq]
    ring
  rw [prefix_eq, show d*m = t + (d*m-t) by omega, sum_range_add]
  have hz : (∑ j ∈ range (d*m-t), formula (t+j)) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [formula, g]
  rw [hz, add_zero, moment_fill, moment_fill]
  simp only [ Nat.shiftLeft_eq, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [formula, g, mem_range.mp hi, ite_true, zero_add, Nat.shiftLeft_eq]

end QuadAP.Q12Word

namespace QuadAP.Q12Word

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords PrimePowerAP.FastConvolution

def widenTail (w y : ℕ) :=
  if w = 24 then y else spread 22 w 24 y 22

private theorem widenTail_eq {w : ℕ} (ok : Allowed w)
    {f : ℕ → ℕ} (fit : Fits w tailSize f) :
    widenTail w (packed w tailSize f) = packed 24 tailSize f := by
  by_cases eq : w = 24
  · subst w
    exact ite_eq_left rfl
  have lo : 0 < w := by rcases ok with rfl | rfl | rfl <;> decide
  have hi : w ≤ 24 := by rcases ok with rfl | rfl | rfl <;> decide
  let g := fun i => if i < tailSize then f i else 0
  have good : Fits w (2^22) g := by
    intro i _
    unfold g
    split
    · exact fit i ‹_›
    · exact Nat.two_pow_pos _
  have same (a) : packed a (2^22) g = packed a tailSize f := padded a _ _ _ (by decide)
  rw [widenTail, ite_eq_right eq, ← same w, spread_eq lo hi 22 g good, same]

def compress (w k b n x : ℕ) :=
  strict x fun y => front w k b (min (first-b) n) y + (widenTail w (window w b y) <<< 192)

def score (k : ℕ) (f : ℕ → ℕ) :=
  moment 0 f first + moment k f first * 2^96 +
    packed 24 tailSize (fun i => f (first+i)) * 2^192

theorem compress_eq {w k b n : ℕ} (ok : Allowed w) {f : ℕ → ℕ} (hf : Fits w n f) :
    compress w k b n (packed w n f) = score k (fill b n f) := by
  have fit : Fits w tailSize (fun i => fill b n f (first+i)) :=
    fun i hi => fit_fill hf b edge _ (by unfold edge first; unfold tailSize at hi; omega)
  rw [compress, strict_eq, front_eq ok f hf, window_eq hf, widenTail_eq ok fit,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rfl

theorem bundle_eq {k : ℕ} {f : ℕ → ℕ} (hf : Fits 24 edge f) :
    bundle k (packed 24 edge f) = score k f := by
  rw [bundle, strict_eq, prefixMoment_eq hf, prefixMoment_eq hf,
    cut_eq f hf (by decide : first + tailSize ≤ edge), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [score, show 2^(192:ℕ) = (2:ℕ)^96 * 2^96 by decide, add_mul, ← mul_assoc, add_assoc]

private theorem score_mul (k a : ℕ) (f : ℕ → ℕ) :
    a * score k f = score k (fun i => a * f i) := by
  have h (o) : a * moment o f first = moment o (fun i => a*f i) first := by
    simp only [moment, mul_sum]
    exact sum_congr rfl fun i _ => Nat.mul_left_comm _ _ _
  unfold score
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, h, h, scale_pack]

private theorem score_add (k : ℕ) (f g : ℕ → ℕ) :
    score k f + score k g = score k (fun i => f i + g i) := by
  have h (o) : moment o (fun i => f i + g i) first = moment o f first + moment o g first := by
    simp only [moment, mul_add, sum_add_distrib]
  unfold score
  rw [h, h, ← pack_add, add_mul, add_mul]
  exact (show ∀ a b c d e f : ℕ, a+b+c+(d+e+f) = (a+d)+(b+e)+(c+f) by intros; omega) _ _ _ _ _ _

private theorem recover {k : ℕ} {a b f : ℕ → ℕ}
    (eq : ∀ i < edge, (a i : ℤ) - b i = 4 * f i) :
    (score k a - score k b) / 4 = score k f := by
  have h : score k a = 4 * score k f + score k b := by
    rw [score_mul, score_add]
    have congr (i : ℕ) (hi : i < edge) : a i = 4 * f i + b i := by
      have := eq i hi
      omega
    have hM (o : ℕ) : moment o a first = moment o (fun i => 4 * f i + b i) first := by
      apply sum_congr rfl
      intro i hi
      have le := (mem_range.mp hi).trans_le (by decide : first ≤ edge)
      simp only [congr i le]
    have hP : packed 24 tailSize (fun i => a (first+i)) =
        packed 24 tailSize (fun i => 4 * f (first+i) + b (first+i)) :=
      pack_congr _ _ fun i hi => congr _ (by unfold tailSize at hi; unfold first edge; omega)
    rw [score, hM, hM, hP]
    rfl
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

def invWalsh (c t a b d e : ℕ) : ℕ :=
  if c = 0 then (a + b + d + e - 3 * t) / 4
  else if c = 1 then (a + d + t - (b + e)) / 4
  else if c = 2 then (a + b + t - (d + e)) / 4
  else (a + e + t - (b + d)) / 4

def sign (p c : ℕ) : ℤ := if (p &&& c) = 0 ∨ (p &&& c) = 3 then 1 else -1

theorem invWalsh_eq {k c : ℕ} (hc : c < 4) (z a b d e f : ℕ → ℕ)
    (eq : ∀ i < edge, (a i : ℤ) +
      sign 1 c * (b i - (z i : ℤ)) + sign 2 c * (d i - (z i : ℤ)) +
      sign 3 c * (e i - (z i : ℤ)) = 4 * f i) :
    invWalsh c (score k z) (score k a) (score k b) (score k d) (score k e) =
      score k f := by
  unfold invWalsh
  interval_cases c <;> simp only [show ¬(1:ℕ) = 0 by decide, show ¬(2:ℕ) = 0 by decide,
    show ¬(2:ℕ) = 1 by decide, show ¬(3:ℕ) = 0 by decide, show ¬(3:ℕ) = 1 by decide,
    show ¬(3:ℕ) = 2 by decide, ite_false, ite_true, score_add, score_mul] <;>
    apply recover <;> intro i hi <;> have h := eq i hi <;> norm_num [sign] at h ⊢ <;> omega

end QuadAP.Q12Word

namespace QuadAP.Q12Word
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps

structure Plain (n : ℕ) (f : ℕ → ℕ) where
  width : ℕ
  ok : Allowed width
  data : ℕ
  eq : data = packed width n f
  fit : Fits width n f

def plain {n slots w : ℕ} {f : ℕ → ℕ} (x : ℕ) (ok : Allowed w)
    (hf : Fits w n f) (hn : n ≤ slots * block)
    (chunks : ∀ r < slots, extractChunk x w r = packed w (min block (n - r*block))
      (fun j => f (r*block + j))) : Plain n f where
  width := w
  ok := ok
  data := chunkWord x w slots
  eq := chunkWord_eq f chunks hn
  fit := hf

structure Shifted (n : ℕ) (z : ℕ → ℤ) where
  val : ℕ → ℕ
  words : Plain n val
  shift : ∀ i < n, (val i : ℤ) - 131072 = z i

def shifted {n slots : ℕ} {z : ℕ → ℤ} (x : ℕ) (fp fn : ℕ → ℕ)
    (hp : ∀ i < n, fp i < 131072) (hn : ∀ i < n, fn i ≤ 131072)
    (hd : ∀ i < n, (fp i : ℤ) - (fn i : ℤ) = z i)
    (limit : n ≤ slots * block)
    (chunks : ∀ r < slots, extractChunk x 18 r = packed 18 (min block (n - r*block))
      (fun j => fp (r*block + j) + 131072 - fn (r*block + j))) : Shifted n z where
  val i := fp i + 131072 - fn i
  words := plain (w := 18) x (Or.inr (Or.inl rfl)) (by
    intro i hi
    have := hp i hi
    dsimp only
    omega) limit chunks
  shift i hi := by
    have h := hn i hi
    have d := hd i hi
    omega

def Plain.value {n : ℕ} {f : ℕ → ℕ} (a : Plain n f) (k b : ℕ) :=
  compress a.width k b n a.data

theorem Plain.value_eq {n : ℕ} {f : ℕ → ℕ} (a : Plain n f) (k b : ℕ) :
    a.value k b = score k (fill b n f) := by
  rw [Plain.value, a.eq, compress_eq a.ok a.fit]

def level (n : ℕ) : Plain n (fun _ => 131072) :=
  ⟨24, Or.inr (Or.inr rfl), ones 24 n * 131072,
    constant_eq _ _ _ (by decide), fun _ _ => by decide⟩

def Record (k b n : ℕ) (f : ℕ → ℕ) := {v : ℕ // v = score k (fill b n f)}

def save {k b n : ℕ} {f : ℕ → ℕ} (a : Plain n f)
    (memo : {v : ℕ // v = a.value k b}) : Record k b n f :=
  ⟨memo.val, memo.property.trans (a.value_eq k b)⟩

noncomputable def toCert {n b c : ℕ} {f : ℕ → ℕ} {g h t : ℕ → ℤ}
    (m : Fin 7) (a : ℕ) (hc : c < 4) (main : Plain n f)
    (one : Shifted n g) (two : Shifted n h) (three : Shifted n t)
    (low : ∀ i < b, counts (m.val+1) a i = 0)
    (high : ∀ i, b+n ≤ i → i < edge → counts (m.val+1) a i = 0)
    (dom : ∀ j, counts (m.val+1) a (b+j) ≤ f j)
    (id : ∀ j, (f j : ℤ) + sign 1 c * g j + sign 2 c * h j + sign 3 c * t j =
      4 * counts (m.val+1) a (b+j))
    (baseline : Record (m.val+1) b n (fun _ => 131072))
    (dc : Record (m.val+1) b n f)
    (pos : Record (m.val+1) b n one.val)
    (mid : Record (m.val+1) b n two.val)
    (last : Record (m.val+1) b n three.val) : WordCert a m := by
  let hist := counts (m.val+1) a
  have width : main.width ≤ 24 := by rcases main.ok with e | e | e <;> omega
  have fit : Fits 24 edge hist := by
    intro i hi
    by_cases lt : i < b
    · rw [show hist i = 0 from low i lt]
      exact Nat.two_pow_pos _
    by_cases le : b+n ≤ i
    · rw [show hist i = 0 from high i le hi]
      exact Nat.two_pow_pos _
    rw [show i = b + (i-b) by omega]
    exact (dom _).trans_lt ((main.fit _ (by omega)).trans_le
      (Nat.pow_le_pow_right (by decide) width))
  refine ⟨invWalsh c baseline.val dc.val pos.val mid.val last.val, fit, ?_⟩
  rw [baseline.property, dc.property, pos.property, mid.property, last.property,
    bundle_eq fit]
  apply invWalsh_eq hc
  intro i hi
  by_cases l : i < b
  · simp only [hist, fill, ite_eq_left l, low i l]
    simp
  by_cases u : i-b < n
  · simp only [fill, ite_eq_right l, ite_eq_left u, Nat.cast_ofNat]
    rw [one.shift _ u, two.shift _ u, three.shift _ u]
    have hh := id (i-b)
    rw [Nat.add_sub_of_le (by omega : b ≤ i)] at hh
    exact hh
  · simp only [hist, fill, ite_eq_right l, ite_eq_right u, high i (by omega) hi]
    simp

end QuadAP.Q12Word


namespace QuadAP.Q12Word

open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.MomentWords

-- The bias is constant throughout a channel, so no cumulative scan is needed.
private def biasAt (x i : ℕ) : ℕ := if i < x then 131072 else 0
private def initial (o x : ℕ) : ℕ :=
  let n := min first x
  (n*o + n*(n-1)/2)*131072

private theorem initial_eq (x o : ℕ) : initial o x = moment o (biasAt x) first := by
  let n := min first x
  have eq : moment o (biasAt x) first = ∑ i ∈ range n, (o+i) * biasAt x i := by
    symm
    exact sum_subset (range_mono (min_le_left _ _)) (by
      intro i hi hn
      rw [mem_range] at hi hn
      simp [biasAt, show ¬i < x by omega])
  rw [eq]
  have zero : ∀ i ∈ range n, (o+i) * biasAt x i = (o+i) * 131072 := by
    intro i hi
    have h := mem_range.mp hi
    rw [biasAt, ite_eq_left (lt_of_lt_of_le h (min_le_right _ _))]
  rw [sum_congr rfl zero, ← sum_mul, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, sum_range_id]
  rfl

private def initialScore (k x : ℕ) : ℕ :=
  initial 0 x + initial k x * 2^96 + ones 24 (min tailSize (x-first)) * 131072 * 2^192

private theorem initialScore_eq (k x : ℕ) : initialScore k x = score k (biasAt x) := by
  rw [initialScore, score, initial_eq, initial_eq, constant_eq _ _ _ (by decide),
    ← padded _ _ tailSize _ (min_le_left _ _)]
  apply congrArg (fun z : ℕ => moment 0 (biasAt x) first + moment k (biasAt x) first * 2^96 + z * 2^192)
  apply pack_congr
  intro i hi
  unfold biasAt
  split_ifs <;> omega

def bias (k b n : ℕ) : Record k b n (fun _ => 131072) :=
  ⟨initialScore k (b+n) - initialScore k b, by
    have h : biasAt (b+n) = fun i => biasAt b i + fill b n (fun _ => 131072) i := by
      funext i
      simp only [biasAt, fill]
      split_ifs <;> omega
    rw [initialScore_eq, initialScore_eq, h, ← score_add, Nat.add_sub_cancel_left]⟩

end QuadAP.Q12Word


namespace QuadAP.Q12Word

open QuadAP.Q20Streams PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.ClassProduct
open PrimePowerAP.NodeMoments PrimePowerAP.Packing

-- Compute the four phases and the two endpoint conventions from one scan.
def scanPiece {a : ℕ} {m : Fin 7} (cert : WordCert a m) {α : Type}
    (next : (ℕ → Bool → ℕ) → α) : α :=
  force cert.data fun y =>
  streams 24 20 (N+2) 0 first (y >>> 192) fun cnt mom =>
  next fun p u =>
    if p < 4 then
      ones 96 N * headMoment y u +
        emit (4*24) N cnt mom (if u then 8+p else 9+p-(m.val+1)) (if u then m.val+1 else 0)
    else piece p u cert

theorem scanPiece_eq {a : ℕ} {m : Fin 7} (cert : WordCert a m) {α : Type}
    (next : (ℕ → Bool → ℕ) → α) :
    scanPiece cert next = next (fun p u => piece p u cert) := by
  let g := fun i => counts (m.val+1) a (first+i)
  have fit : Fits 24 tailSize g :=
    fun i hi => cert.fit _ (by unfold edge first; unfold tailSize at hi; omega)
  have tail : cert.data >>> 192 = packed 24 tailSize g := by
    rw [cert.eq]
    exact (bundle_spec (k:=m.val+1) m.isLt cert.fit false).2
  have lim : 0+4*(N+2) ≤ tailSize := by decide
  have cap : tailSize ≤ 2^24 := by decide
  rw [scanPiece, force_eq, tail, streams_eq (by decide) (by decide) (by decide)
      lim cap (by decide) _ fit]
  apply congrArg next
  funext p u
  by_cases hp : p < 4
  · rw [ite_eq_left hp]
    let off := if u then m.val+1 else 0
    let t := if u then 8+p else 9+p-(m.val+1)
    have o : first+off ≤ 2^25 := by unfold off first; split <;> omega
    have ht : t < 12 := by unfold t; split <;> omega
    have room : t+4*(N-1) ≤ tailSize := by unfold N tailSize; omega
    rw [emit_eq (by decide) (by decide) o lim cap ht _ fit,
      piece, fromBundle, streamSampleWord_eq, tail,
      samples_eq (by decide) (by decide) o room cap (by decide) _ fit,
      show N-1+1=N by decide]
    apply congrArg (fun z : ℕ => ones 96 N * headMoment cert.data u + z)
    apply pack_congr
    intro i _
    rw [Nat.zero_add, Nat.add_comm (4*i)]
  · rw [ite_eq_right hp]

def runBank {a : ℕ} (cert : (m : Fin 7) → WordCert a m) {α : Type}
    (next : (ℕ → Bool → Bool → ℕ) → α) : α :=
  scanPiece (cert 0) fun r₀ =>
  scanPiece (cert 1) fun r₁ =>
  scanPiece (cert 2) fun r₂ =>
  scanPiece (cert 3) fun r₃ =>
  scanPiece (cert 4) fun r₄ =>
  scanPiece (cert 5) fun r₅ =>
  scanPiece (cert 6) fun r₆ =>
  next fun p u minus =>
    let v := u.xor minus
    if minus then 420*r₁ p v + 210*r₃ p v + 140*r₅ p v
    else 840*r₀ p v + 280*r₂ p v + 168*r₄ p v + 120*r₆ p v

theorem runBank_eq {a : ℕ} (cert : (m : Fin 7) → WordCert a m) {α : Type}
    (next : (ℕ → Bool → Bool → ℕ) → α) :
    runBank cert next = next (combined cert) := by
  rw [runBank, scanPiece_eq, scanPiece_eq, scanPiece_eq, scanPiece_eq,
    scanPiece_eq, scanPiece_eq, scanPiece_eq]
  rfl

end QuadAP.Q12Word


noncomputable section
namespace QuadAP.Q12Word

open Finset Polynomial PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.WordOps
open PrimePowerAP.NodeMoments Even4AP.Q12Mesh Even4AP.Q12Fac0A Even4AP.Q12Fac0B

-- Inputs are the four certified Walsh layers of Taskdb224990207d55f40b279c8c.
private def mainLayer (k : ℕ) (cap : len12 k ≤ nC k * block) (l : Layer0 k) :
    Plain (len12 k) (F0Poly k).coeff :=
  plain (w := 24) l.packed24 (Or.inr (Or.inr rfl)) l.fits24 cap l.eq

private def mainRows : (m : Fin 7) → Plain (len12 (m.val+1)) (F0Poly (m.val+1)).coeff
  | ⟨0, _⟩ => plain (w := 10) s1.val (Or.inl rfl) s1_fits10
      (by decide : N12 ≤ 9 * block) s1_eq
  | ⟨1, _⟩ => mainLayer 2 (by decide) s2
  | ⟨2, _⟩ => mainLayer 3 (by decide) s3
  | ⟨3, _⟩ => mainLayer 4 (by decide) s4
  | ⟨4, _⟩ => mainLayer 5 (by decide) s5
  | ⟨5, _⟩ => mainLayer 6 (by decide) s6
  | ⟨6, _⟩ => mainLayer 7 (by decide) s7

private def layer1 (k : ℕ) (cap : len12 k ≤ nC k * block) (l : Even4AP.Q12Fac1A.SignedLayer k) :
    Shifted (len12 k) (Even4AP.Q12Fac1A.fZ k).coeff :=
  shifted l.packed18 l.fp l.fn l.hp l.hn l.diff cap l.eq

private def rows1 : (m : Fin 7) → Shifted (len12 (m.val+1)) (Even4AP.Q12Fac1A.fZ (m.val+1)).coeff
  | ⟨0, _⟩ => layer1 1 (by decide) Even4AP.Q12Fac1A.b1
  | ⟨1, _⟩ => layer1 2 (by decide) Even4AP.Q12Fac1A.b2
  | ⟨2, _⟩ => layer1 3 (by decide) Even4AP.Q12Fac1A.b3
  | ⟨3, _⟩ => layer1 4 (by decide) Even4AP.Q12Fac1B.b4
  | ⟨4, _⟩ => layer1 5 (by decide) Even4AP.Q12Fac1B.b5
  | ⟨5, _⟩ => layer1 6 (by decide) Even4AP.Q12Fac1B.b6
  | ⟨6, _⟩ => layer1 7 (by decide) Even4AP.Q12Fac1B.b7

private def layer2 (k : ℕ) (cap : len12 k ≤ nC k * block) (l : Even4AP.Q12Fac2A.SignedLayer k) :
    Shifted (len12 k) (Even4AP.Q12Fac2A.fZ k).coeff :=
  shifted l.packed18 l.fp l.fn l.hp l.hn l.diff cap l.eq

private def rows2 : (m : Fin 7) → Shifted (len12 (m.val+1)) (Even4AP.Q12Fac2A.fZ (m.val+1)).coeff
  | ⟨0, _⟩ => layer2 1 (by decide) Even4AP.Q12Fac2A.b1
  | ⟨1, _⟩ => layer2 2 (by decide) Even4AP.Q12Fac2A.b2
  | ⟨2, _⟩ => layer2 3 (by decide) Even4AP.Q12Fac2A.b3
  | ⟨3, _⟩ => layer2 4 (by decide) Even4AP.Q12Fac2B.b4
  | ⟨4, _⟩ => layer2 5 (by decide) Even4AP.Q12Fac2B.b5
  | ⟨5, _⟩ => layer2 6 (by decide) Even4AP.Q12Fac2B.b6
  | ⟨6, _⟩ => layer2 7 (by decide) Even4AP.Q12Fac2B.b7

private def layer3 (k : ℕ) (cap : len12 k ≤ nC k * block) (l : Even4AP.Q12Fac3A.SignedLayer k) :
    Shifted (len12 k) (Even4AP.Q12Fac3A.fZ k).coeff :=
  shifted l.packed18 l.fp l.fn l.hp l.hn l.diff cap l.eq

private def rows3 : (m : Fin 7) → Shifted (len12 (m.val+1)) (Even4AP.Q12Fac3A.fZ (m.val+1)).coeff
  | ⟨0, _⟩ => layer3 1 (by decide) Even4AP.Q12Fac3A.b1
  | ⟨1, _⟩ => layer3 2 (by decide) Even4AP.Q12Fac3A.b2
  | ⟨2, _⟩ => layer3 3 (by decide) Even4AP.Q12Fac3A.b3
  | ⟨3, _⟩ => layer3 4 (by decide) Even4AP.Q12Fac3B.b4
  | ⟨4, _⟩ => layer3 5 (by decide) Even4AP.Q12Fac3B.b5
  | ⟨5, _⟩ => layer3 6 (by decide) Even4AP.Q12Fac3B.b6
  | ⟨6, _⟩ => layer3 7 (by decide) Even4AP.Q12Fac3B.b7

private abbrev Memo (m : Fin 7) {f : ℕ → ℕ} (_x : Plain (len12 (m.val+1)) f) :=
  Record (m.val+1) ((m.val+1)*Even4AP.baseBin 12) (len12 (m.val+1)) f

private def material (m : Fin 7) {f : ℕ → ℕ} (x : Plain (len12 (m.val+1)) f)
    (v : {v : ℕ // v = x.value (m.val+1) ((m.val+1)*Even4AP.baseBin 12)}) : Memo m x :=
  save x v


-- Inversion formula adapted from 1t1b5i7, Q12Checks.wh_coeff_id.
private theorem class_recovery (k c i : ℕ) (hk : 1 ≤ k) (hc : c < 4) :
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
    rw [he1, finsetSum_coeff]; apply sum_congr rfl; intro d _; simp [coeff_map]
  have hz2 : (Even4AP.Q12Fac2A.fZ k).coeff i = ∑ d ∈ range 4, sign12 2 d * ((convPoly12 k d).coeff i : ℤ) := by
    rw [he2, finsetSum_coeff]; apply sum_congr rfl; intro d _; simp [coeff_map]
  have hz3 : (Even4AP.Q12Fac3A.fZ k).coeff i = ∑ d ∈ range 4, sign12 3 d * ((convPoly12 k d).coeff i : ℤ) := by
    rw [he3, finsetSum_coeff]; apply sum_congr rfl; intro d _; simp [coeff_map]
  rw [hc0, hz1, hz2, hz3]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    simp [Finset.sum_range_succ, sign12] <;> ring

private def raw (c : Fin 4) (m : Fin 7)
    (bias : Memo m (level (len12 (m.val + 1))))
    (z0 : Memo m (mainRows m))
    (z1 : Memo m (rows1 m).words)
    (z2 : Memo m (rows2 m).words)
    (z3 : Memo m (rows3 m).words) : WordCert (res12 c.val) m := by
  let k := m.val + 1
  let b := k * Even4AP.baseBin 12
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hcoeff (j : ℕ) :
      (convPoly12 k c.val).coeff j = counts k (res12 c.val) (b+j) :=
    convPoly12_coeff k c.val c.isLt j
  have dom (j : ℕ) : counts k (res12 c.val) (b+j) ≤ (F0Poly k).coeff j := by
    rw [← hcoeff, F0Poly_eq k hk, finsetSum_coeff]
    exact single_le_sum (f := fun r => (convPoly12 k r).coeff j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr c.isLt)
  have low (i : ℕ) (hi : i < b) : counts k (res12 c.val) i = 0 :=
    count12_below (k := k) hi
  have high (i : ℕ) (hi : b + len12 k ≤ i) (he : i < edge) : counts k (res12 c.val) i = 0 := by
    by_cases h : k = 1
    · have le : b + N12 ≤ i := by simpa only [len12, ite_eq_left h.le] using hi
      have d := dom (i-b)
      have z : (F0Poly k).coeff (i-b) = 0 := by
        rw [h]
        exact F0Poly1_deg _ (by omega)
      rw [Nat.add_sub_of_le (by omega : b ≤ i), z] at d
      exact Nat.eq_zero_of_le_zero d
    · have hk1 : ¬k ≤ 1 := by omega
      have start : Even4AP.nodeBin 12 CELLS12 + 1 = full := by decide
      rw [len12, ite_eq_right hk1, span12, start] at hi
      change b + (full-b) ≤ i at hi
      unfold full at hi
      unfold edge at he
      omega
  refine toCert (b := b) m (res12 c.val) c.isLt (mainRows m)
    (rows1 m) (rows2 m) (rows3 m) low high dom ?_ bias z0 z1 z2 z3
  intro j
  exact (class_recovery k c.val j hk c.isLt).trans
    (by rw [hcoeff])


private def disk0 (m : Fin 7) : Memo m (level (len12 (m.val+1))) :=
  bias (m.val+1) ((m.val+1)*Even4AP.baseBin 12) (len12 (m.val+1))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel10 : Memo 0 (mainRows 0) :=
  material 0 (mainRows 0) (saveWord ((mainRows 0).value 1 (1*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel11 : Memo 1 (mainRows 1) :=
  material 1 (mainRows 1) (saveWord ((mainRows 1).value 2 (2*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel12 : Memo 2 (mainRows 2) :=
  material 2 (mainRows 2) (saveWord ((mainRows 2).value 3 (3*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel13 : Memo 3 (mainRows 3) :=
  material 3 (mainRows 3) (saveWord ((mainRows 3).value 4 (4*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel14 : Memo 4 (mainRows 4) :=
  material 4 (mainRows 4) (saveWord ((mainRows 4).value 5 (5*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel15 : Memo 5 (mainRows 5) :=
  material 5 (mainRows 5) (saveWord ((mainRows 5).value 6 (6*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel16 : Memo 6 (mainRows 6) :=
  material 6 (mainRows 6) (saveWord ((mainRows 6).value 7 (7*Even4AP.baseBin 12)))

private def disk1 : (m : Fin 7) → Memo m (mainRows m)
  | ⟨0, _⟩ => channel10
  | ⟨1, _⟩ => channel11
  | ⟨2, _⟩ => channel12
  | ⟨3, _⟩ => channel13
  | ⟨4, _⟩ => channel14
  | ⟨5, _⟩ => channel15
  | ⟨6, _⟩ => channel16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel20 : Memo 0 (rows1 0).words :=
  material 0 (rows1 0).words (saveWord ((rows1 0).words.value 1 (1*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel21 : Memo 1 (rows1 1).words :=
  material 1 (rows1 1).words (saveWord ((rows1 1).words.value 2 (2*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel22 : Memo 2 (rows1 2).words :=
  material 2 (rows1 2).words (saveWord ((rows1 2).words.value 3 (3*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel23 : Memo 3 (rows1 3).words :=
  material 3 (rows1 3).words (saveWord ((rows1 3).words.value 4 (4*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel24 : Memo 4 (rows1 4).words :=
  material 4 (rows1 4).words (saveWord ((rows1 4).words.value 5 (5*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel25 : Memo 5 (rows1 5).words :=
  material 5 (rows1 5).words (saveWord ((rows1 5).words.value 6 (6*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel26 : Memo 6 (rows1 6).words :=
  material 6 (rows1 6).words (saveWord ((rows1 6).words.value 7 (7*Even4AP.baseBin 12)))

private def disk2 : (m : Fin 7) → Memo m (rows1 m).words
  | ⟨0, _⟩ => channel20
  | ⟨1, _⟩ => channel21
  | ⟨2, _⟩ => channel22
  | ⟨3, _⟩ => channel23
  | ⟨4, _⟩ => channel24
  | ⟨5, _⟩ => channel25
  | ⟨6, _⟩ => channel26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel30 : Memo 0 (rows2 0).words :=
  material 0 (rows2 0).words (saveWord ((rows2 0).words.value 1 (1*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel31 : Memo 1 (rows2 1).words :=
  material 1 (rows2 1).words (saveWord ((rows2 1).words.value 2 (2*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel32 : Memo 2 (rows2 2).words :=
  material 2 (rows2 2).words (saveWord ((rows2 2).words.value 3 (3*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel33 : Memo 3 (rows2 3).words :=
  material 3 (rows2 3).words (saveWord ((rows2 3).words.value 4 (4*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel34 : Memo 4 (rows2 4).words :=
  material 4 (rows2 4).words (saveWord ((rows2 4).words.value 5 (5*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel35 : Memo 5 (rows2 5).words :=
  material 5 (rows2 5).words (saveWord ((rows2 5).words.value 6 (6*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel36 : Memo 6 (rows2 6).words :=
  material 6 (rows2 6).words (saveWord ((rows2 6).words.value 7 (7*Even4AP.baseBin 12)))

private def disk3 : (m : Fin 7) → Memo m (rows2 m).words
  | ⟨0, _⟩ => channel30
  | ⟨1, _⟩ => channel31
  | ⟨2, _⟩ => channel32
  | ⟨3, _⟩ => channel33
  | ⟨4, _⟩ => channel34
  | ⟨5, _⟩ => channel35
  | ⟨6, _⟩ => channel36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel40 : Memo 0 (rows3 0).words :=
  material 0 (rows3 0).words (saveWord ((rows3 0).words.value 1 (1*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel41 : Memo 1 (rows3 1).words :=
  material 1 (rows3 1).words (saveWord ((rows3 1).words.value 2 (2*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel42 : Memo 2 (rows3 2).words :=
  material 2 (rows3 2).words (saveWord ((rows3 2).words.value 3 (3*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel43 : Memo 3 (rows3 3).words :=
  material 3 (rows3 3).words (saveWord ((rows3 3).words.value 4 (4*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel44 : Memo 4 (rows3 4).words :=
  material 4 (rows3 4).words (saveWord ((rows3 4).words.value 5 (5*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel45 : Memo 5 (rows3 5).words :=
  material 5 (rows3 5).words (saveWord ((rows3 5).words.value 6 (6*Even4AP.baseBin 12)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def channel46 : Memo 6 (rows3 6).words :=
  material 6 (rows3 6).words (saveWord ((rows3 6).words.value 7 (7*Even4AP.baseBin 12)))

private def disk4 : (m : Fin 7) → Memo m (rows3 m).words
  | ⟨0, _⟩ => channel40
  | ⟨1, _⟩ => channel41
  | ⟨2, _⟩ => channel42
  | ⟨3, _⟩ => channel43
  | ⟨4, _⟩ => channel44
  | ⟨5, _⟩ => channel45
  | ⟨6, _⟩ => channel46

private def bank (c : Fin 4) (m : Fin 7) : WordCert (res12 c.val) m :=
  raw c m (disk0 m) (disk1 m) (disk2 m) (disk3 m) (disk4 m)


def word12 (c p : ℕ) (u minus : Bool) : ℕ :=
  if h : c < 4 then combined (bank ⟨c,h⟩) p u minus else 0

def side12 (c p : ℕ) (u minus : Bool) (i : ℕ) : ℕ :=
  realSide (res12 c) p u minus i

theorem word12_eq {c p : ℕ} (hc : c < 4) (hp : p < 4) (u minus : Bool) :
    word12 c p u minus = packed 96 N (side12 c p u minus) := by
  rw [word12, dite_eq_left hc]
  exact combined_eq hp u minus (bank ⟨c,hc⟩)

theorem side12_le {c p i : ℕ} (hc : c < 4) (hp : p < 4) (hi : i < N)
    (u minus : Bool) :
    side12 c p u minus i ≤ 1408 * rowCap :=
  realSide_le hp hi u minus (bank ⟨c,hc⟩)

theorem side12_fits {c p : ℕ} (hc : c < 4) (hp : p < 4) (u minus : Bool) :
    Fits 96 N (side12 c p u minus) := by
  intro i hi
  exact (side12_le hc hp hi u minus).trans_lt (by decide)

theorem side12_sub (c p : ℕ) (u : Bool) (i : ℕ) :
    (side12 c p u false i : ℤ) - side12 c p u true i =
      Strict.side 1048576 12 (10^9) (res12 c) (index p i) u :=
  realSide_sub (res12 c) p u i


def run (c : ℕ) {α : Type} (next : (ℕ → Bool → Bool → ℕ) → α) : α :=
  if h : c < 4 then runBank (bank ⟨c,h⟩) next else next (word12 c)

theorem run_eq {c : ℕ} (hc : c < 4) {α : Type} (next : (ℕ → Bool → Bool → ℕ) → α) :
    run c next = next (word12 c) := by
  rw [run, dite_eq_left hc, runBank_eq]
  apply congrArg next
  funext p u minus
  rw [word12, dite_eq_left hc]

end QuadAP.Q12Word
end
