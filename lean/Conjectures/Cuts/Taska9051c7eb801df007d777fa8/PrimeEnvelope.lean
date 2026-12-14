import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeGeometry
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers3
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers5
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers11
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers17
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers37
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers43
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Registers47
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeRegisters
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

section
section
/- Arithmetic of the seven short sums. The two pages include both boundary
   nodes, so the neighbouring cells can use opposite ends of each box. -/
namespace AP3361.PrimeMoments

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.WordOps PrimePowerAP.Packing
open AP3361.PrimeGeometry

abbrev bias : ℕ := 1237940039285380274899124224

noncomputable def target (q a i : ℕ) (u : Bool) : ℤ :=
  let b := ShortInt.shortBox (rate q) q bound a (nodeBin q i)
  if u then b.hi else b.lo

structure Page (q a w s n : ℕ) where
  data : Bool → ℕ
  vals : Bool → ℕ → ℕ
  packed_eq : ∀ u, data u = packed (4*w) (n+1) (vals u)
  small : ∀ u i, i ≤ n → vals u i < 2^91
  correct : ∀ u i, i ≤ n → (vals u i : ℤ) - bias = target q a (s+i) u

def span (q k : ℕ) := nodeBin q (cellCount q) + 1 - k * baseBin q

noncomputable def counts (q a k i : ℕ) :=
  BinTransfer.count q bound (logBin (rate q)) k a (k * baseBin q + i)

structure Certified (q a k w x : ℕ) : Prop where
  fit : Fits w (span q k) (counts q a k)
  eq : x = packed w (span q k) (counts q a k)

open Finset PrimePowerAP.AtomTuples PrimePowerAP.MomentWords PrimePowerAP.LaneTools
open PrimePowerAP.NodeMoments (beta delta inc deltaWord)
open private PrimePowerAP.NodeMoments.delta_eq PrimePowerAP.NodeMoments.sum_inc
  PrimePowerAP.SignedRows.expand from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

def first (q k s : ℕ) (u : Bool) := nodeBin q s + 1 - (k * baseBin q + delta u k)
def origin (q k : ℕ) (u : Bool) := k * baseBin q + beta u k
noncomputable def row (q a k s : ℕ) (u : Bool) :=
  moment (origin q k u) (counts q a k) (first q k s u)

theorem sizes (q : ℕ) {k : ℕ} (hk : k ≤ 7) (u : Bool) :
    k * baseBin q + k ≤ startBin q ∧ span q k ≤ 2^26 ∧ origin q k u ≤ 2^26 := by
  have geo : 7 * baseBin q + 7 ≤ startBin q ∧
      startBin q + 4 * cellCount q + 1 ≤ 2^26 := by
    unfold baseBin startBin cellCount
    cases level q <;> decide
  have mul := Nat.mul_le_mul_right (baseBin q) hk
  have sub : beta u k ≤ k := by cases u <;> simp [beta]
  unfold span nodeBin origin
  omega

theorem first_add (q : ℕ) {k : ℕ} (hk : k ≤ 7) (u : Bool) (s i : ℕ) :
    first q k (s+i) u = first q k s u + 4*i := by
  have base := (sizes q hk u).1
  have le : delta u k ≤ k := by cases u <;> simp [delta]
  unfold first nodeBin
  omega

theorem fits_page {q k s n : ℕ} (hk : k ≤ 7) (u : Bool) (hp : s+n ≤ cellCount q) :
    first q k s u + 4*n ≤ span q k := by
  rw [← first_add q hk u]
  unfold first span nodeBin
  omega

theorem zero_below {q a k i : ℕ} (hi : i < k * baseBin q) :
    BinTransfer.count q bound (logBin (rate q)) k a i = 0 := by
  classical
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  apply ite_eq_right
  rintro ⟨eqn, _⟩
  have h : k * baseBin q ≤ index (logBin (rate q)) t := by
    have m := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (atom_bounds q (t i)).1)
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, index] using m
  omega

theorem row_spec (q a : ℕ) {k : ℕ} (hk : k ≤ 7) (i : ℕ) (u : Bool) :
    (row q a k i u : ℤ) =
      if u then (ShortInt.row (rate q) q bound k a (nodeBin q i)).hi
      else (ShortInt.row (rate q) q bound k a (nodeBin q i)).lo := by
  let f := BinTransfer.count q bound (logBin (rate q)) k a
  let b := k * baseBin q
  let j := nodeBin q i
  have short : delta u k ≤ k := by cases u <;> simp [delta]
  have low : b + delta u k ≤ j := by
    have h := (sizes q hk u).1
    unfold b j nodeBin
    omega
  have pre : (∑ i ∈ range b, (i + beta u k) * f i) = 0 := by
    apply sum_eq_zero
    intro t ht
    rw [show f t = 0 from zero_below (mem_range.mp ht), mul_zero]
  have e : row q a k i u = ∑ t ∈ range (j + 1 - delta u k), (t + beta u k) * f t := by
    rw [show j + 1 - delta u k = b + first q k i u by change j + 1 - _ = b + (j + 1 - (b + _)); omega,
      sum_range_add, pre, zero_add]
    unfold row moment
    apply sum_congr rfl
    intro t _
    change (b + beta u k + t) * f (b+t) = (b+t + beta u k) * f (b+t)
    rw [Nat.add_right_comm]
  have filter : (range (j+1)).filter (fun t => t+k ≤ j) = range (j+1-k) := by
    ext t
    simp only [mem_range, mem_filter]
    omega
  rw [e]
  cases u
  · simp only [delta, beta, Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [← filter]
    rfl
  · simp only [delta, beta, ite_true, Nat.sub_zero]
    rfl

/- Each initial interval is processed by 4-way folded sums modulo (2^(4w)-1)^2.
   Splitting into pieces avoids materialising a mask for the full input. -/
def prefixMoment (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, n, o, x =>
    let m := min n (2^22)
    lowMoment w m o (cut w m 0 x) + prefixMoment w d (n-m) (o+m) (x >>> (w*m))

theorem prefix_correct {w : ℕ} (wl : 24 ≤ w) (wh : w ≤ 26) (d : ℕ)
    {len n : ℕ} (o : ℕ) (f : ℕ → ℕ) (fit : Fits w len f)
    (inRange : n ≤ len) (fuel : n ≤ d * 2^22) :
    prefixMoment w d n o (packed w len f) = moment o f n := by
  induction d generalizing len n o f with
  | zero =>
    have z : n = 0 := by omega
    simp [z, prefixMoment, moment]
  | succ d ih =>
    let m := min n (2^22)
    have mn : m ≤ n := min_le_left _ _
    have mm : m ≤ 2^22 := min_le_right _ _
    have lf : Fits w m f := fun i hi => fit i (by omega)
    have rf : Fits w (len-m) (fun i => f (m+i)) := fun i hi => fit _ (by omega)
    have left : cut w m 0 (packed w len f) = packed w m f := by
      simpa only [zero_add] using cut_eq (s := 0) (len := m) f fit (by omega)
    have right := (split_word w m (len-m) f lf).2
    rw [show m+(len-m)=len by omega] at right
    rw [prefixMoment]
    change lowMoment w m o (cut w m 0 (packed w len f)) +
      prefixMoment w d (n-m) (o+m) (packed w len f >>> (w*m)) = _
    rw [left, right, lowMoment_eq wl wh le_rfl (by omega) o f lf, ih _ _ rf (by omega) (by omega)]
    unfold moment
    conv_rhs => rw [show n=m+(n-m) by omega, sum_range_add]
    simp only [Nat.add_assoc]

abbrev rowCap : ℕ := 2^79

theorem moment_bound {len n o w : ℕ} (wh : w ≤ 26) (f : ℕ → ℕ) (fit : Fits w len f)
    (ol : o ≤ 2^26) (nl : n ≤ len) (cap : len ≤ 2^26) : moment o f n ≤ rowCap := by
  have val (i : ℕ) (hi : i < n) : (o+i)*f i ≤ (2^26+2^26)*2^26 :=
    Nat.mul_le_mul (Nat.add_le_add ol (hi.le.trans (nl.trans cap)))
      ((fit i (hi.trans_le nl)).le.trans (Nat.pow_le_pow_right (by decide) wh))
  exact ((total_cap val).trans (Nat.mul_le_mul_right _ (nl.trans cap))).trans (by decide)

/-- A row of n+1 moments uses a single initial value and 4n consecutive
    coefficients. Each subsequent page can reuse the previous last value. -/
def stream (w d n start offset x initial : ℕ) :=
  let deltas := deltaWord w d n start offset x
  ones (4*w) (n+1) * initial + (prefixW (4*w) n deltas <<< (4*w))

theorem stream_eq {w d n len s o : ℕ} (wl : 24 ≤ w) (wh : w ≤ 26) (ol : o ≤ 2^26)
    (lim : s+4*n ≤ len) (cap : len ≤ 2^26) (size : n ≤ 2^d)
    (f : ℕ → ℕ) (fit : Fits w len f) :
    stream w d n s o (packed w len f) (moment o f s) =
      packed (4*w) (n+1) (fun i => moment o f (s+4*i)) := by
  have dword := PrimePowerAP.NodeMoments.delta_eq wl wh lim size f fit (offset := o)
  have bound := moment_bound wh f fit ol lim cap
  have totalBound : total (inc s o f) n < 2^(4*w)-1 := by
    have h := PrimePowerAP.NodeMoments.sum_inc f s o n
    have large : 2^96 ≤ 2^(4*w) := Nat.pow_le_pow_right (by decide) (by omega)
    have : rowCap < 2^96-1 := by decide
    omega
  rw [stream, dword, WordOps.prefix_eq (by omega) _ _ totalBound, constant_eq _ _ _ (by omega)]
  have shifted : packed (4*w) n (cumulative (inc s o f)) <<< (4*w) =
      packed (4*w) (n+1) (total (inc s o f)) := by
    rw [show n+1 = 1+n by omega]
    change _ = word (2^(4*w)) (1+n) _
    rw [Packing.split]
    simp only [word, sum_range_one, total, range_zero, sum_empty, zero_mul, zero_add, pow_one,
      Nat.shiftLeft_eq, cumulative, Nat.add_comm 1, Nat.mul_comm (2^(4*w))]
  rw [shifted, pack_add]
  exact pack_congr _ _ fun i _ => PrimePowerAP.NodeMoments.sum_inc f s o i

def Source (q a w : ℕ) (x : Fin 7 → ℕ) : Prop := ∀ m, Certified q a (m.val+1) w (x m)

def Heads (q a s : ℕ) (z : Fin 7 → Bool → ℕ) : Prop :=
  ∀ m u, z m u = row q a (m.val+1) s u

def initial (q w s : ℕ) (x : Fin 7 → ℕ) (m : Fin 7) (u : Bool) :=
  prefixMoment w 16 (first q (m.val+1) s u) (origin q (m.val+1) u) (x m)

theorem initial_eq {q a w s : ℕ} {x : Fin 7 → ℕ} (wl : 24 ≤ w) (wh : w ≤ 26)
    (hs : s ≤ cellCount q) (src : Source q a w x) : Heads q a s (initial q w s x) := by
  intro m u
  have hk : m.val + 1 ≤ 7 := by omega
  have dim := sizes q hk u
  have le : first q (m.val+1) s u ≤ span q (m.val+1) := by
    simpa using fits_page hk u (show s+0 ≤ cellCount q by simpa using hs)
  rw [initial, (src m).eq]
  exact prefix_correct wl wh 16 _ _ (src m).fit le (le.trans (dim.2.1.trans (by decide)))

structure Rows (q a w s n : ℕ) where
  data : Fin 7 → Bool → ℕ
  eq : ∀ m u, data m u = packed (4*w) (n+1) (fun i => row q a (m.val+1) (s+i) u)
  small : ∀ (m : Fin 7) (u : Bool) (i : ℕ), i ≤ n → row q a (m.val+1) (s+i) u ≤ rowCap

def streams (q w s n d : ℕ) (x : Fin 7 → ℕ) (z : Fin 7 → Bool → ℕ) (m : Fin 7) (u : Bool) :=
  stream w d n (first q (m.val+1) s u) (origin q (m.val+1) u) (x m) (z m u)

def fromHeads {q a w s n d : ℕ} {x : Fin 7 → ℕ} {z : Fin 7 → Bool → ℕ}
    (wl : 24 ≤ w) (wh : w ≤ 26) (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d)
    (src : Source q a w x) (hz : Heads q a s z) : Rows q a w s n where
  data := streams q w s n d x z
  eq m u := by
    have hk : m.val + 1 ≤ 7 := by omega
    obtain ⟨_, cap, ol⟩ := sizes q hk u
    rw [streams, (src m).eq, hz m u, row, stream_eq wl wh ol (fits_page hk u hp) cap hd _ (src m).fit]
    exact pack_congr _ _ fun i _ => by rw [row, first_add q hk]
  small m u i hi := by
    have hk : m.val + 1 ≤ 7 := by omega
    obtain ⟨_, cap, ol⟩ := sizes q hk u
    have h := fits_page hk u hp
    rw [row, first_add q hk]
    exact moment_bound wh _ (src m).fit ol (by omega) cap

def Rows.next {q a w s n : ℕ} (r : Rows q a w s n) (m : Fin 7) (u : Bool) :=
  lane (4*w) n (r.data m u)

theorem Rows.next_eq {q a w s n : ℕ} (r : Rows q a w s n) (wl : 24 ≤ w) :
    Heads q a (s+n) r.next := by
  have big : rowCap < 2^(4*w) := lt_of_lt_of_le (by decide : rowCap < 2^96)
    (Nat.pow_le_pow_right (by decide) (by omega))
  intro m u
  rw [Rows.next, r.eq]
  exact lane_word _ _ _ (fun i hi => (r.small m u i (by omega)).trans_lt big) (Nat.lt_succ_self n)

open PrimePowerAP.SignedRows (part positive negative)

def combine (data : Fin 7 → Bool → ℕ) (u minus : Bool) :=
  part minus fun m => data m (u.xor minus)

noncomputable def amount (q a i : ℕ) (u minus : Bool) :=
  part minus fun m => row q a (m.val+1) i (u.xor minus)

theorem combine_eq {q a w s n : ℕ} (r : Rows q a w s n) (u minus : Bool) :
    combine r.data u minus = packed (4*w) (n+1) (fun i => amount q a (s+i) u minus) := by
  unfold combine
  simp_rw [r.eq]
  cases minus <;> simp only [amount, part, positive, negative, Bool.false_eq_true, ite_false,
    ite_true, scale_pack, pack_add]

theorem amount_lt {q a w s n : ℕ} (r : Rows q a w s n) (u minus : Bool)
    {i : ℕ} (hi : i ≤ n) : amount q a (s+i) u minus < bias := by
  have each (m : Fin 7) := r.small m (u.xor minus) i hi
  have a₁ := each 0
  have a₂ := each 1
  have a₃ := each 2
  have a₄ := each 3
  have a₅ := each 4
  have a₆ := each 5
  have a₇ := each 6
  cases minus <;> simp only [part, amount, Bool.false_eq_true, ite_false, ite_true,
    positive, negative, rowCap, bias] at * <;> omega

theorem signed (q a i : ℕ) (u : Bool) :
    (amount q a i u false : ℤ) - amount q a i u true = target q a i u := by
  let b := fun k => ShortInt.row (rate q) q bound k a (nodeBin q i)
  have low (m : Fin 7) : (row q a (m.val+1) i false : ℤ) = (b (m.val+1)).lo :=
    row_spec q a (by omega) i false
  have high (m : Fin 7) : (row q a (m.val+1) i true : ℤ) = (b (m.val+1)).hi :=
    row_spec q a (by omega) i true
  have eqn := PrimePowerAP.SignedRows.expand b
  cases u <;> simp only [target, amount, part, positive, negative, Bool.false_eq_true,
    ite_false, ite_true, Bool.xor_self, Bool.xor_false, Bool.false_xor,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, low, high] <;>
    first | exact eqn.1.symm | exact eqn.2.symm

def biased (w n : ℕ) (data : Fin 7 → Bool → ℕ) (u : Bool) :=
  ones (4*w) (n+1) * bias + combine data u false - combine data u true

noncomputable def Rows.toPage {q a w s n : ℕ} (r : Rows q a w s n) (wl : 24 ≤ w) :
    Page q a w s n where
  data := biased w n r.data
  vals u i := bias + amount q a (s+i) u false - amount q a (s+i) u true
  packed_eq u := by
    rw [biased, combine_eq r, combine_eq r, constant_eq _ _ _ (by omega), pack_add]
    apply pack_sub
    intro i hi
    exact (amount_lt r u true (show i ≤ n by omega)).le.trans (Nat.le_add_right _ _)
  small u i hi := by
    have pos := amount_lt r u false hi
    unfold bias at *
    omega
  correct u i hi := by
    have neg := amount_lt r u true hi
    rw [Nat.cast_sub (neg.le.trans (Nat.le_add_right _ _)), Nat.cast_add, ← signed]
    ring

/-- Direct entry for certified shifted count words. For a sequence of pages,
    use initial_eq once and then Rows.next_eq at each shared endpoint. -/
noncomputable def page {q a w s n d : ℕ} {x : Fin 7 → ℕ} (wl : 24 ≤ w) (wh : w ≤ 26)
    (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d) (src : Source q a w x) : Page q a w s n :=
  (fromHeads wl wh hp hd src (initial_eq wl wh (by omega) src)).toPage wl

/- Each count block has at most 2^24 lanes. This is independent of the
   number of cells requested by the final comparison. -/
abbrev block : ℕ := 16777216

structure CertifiedSlice (q a k w s len x : ℕ) : Prop where
  fit : Fits w len (fun i => counts q a k (s+i))
  eq : x = packed w len (fun i => counts q a k (s+i))

theorem CertifiedSlice.cut {q a k w s len x : ℕ} (h : CertifiedSlice q a k w s len x)
    (i n : ℕ) (hl : i+n ≤ len) :
    CertifiedSlice q a k w (s+i) n (LaneTools.cut w n i x) where
  fit t ht := by
    change counts q a k (s+i+t) < 2^w
    rw [Nat.add_assoc]
    exact h.fit (i+t) (by omega)
  eq := by
    rw [h.eq, LaneTools.cut_eq _ h.fit hl]
    simp only [Nat.add_assoc]

theorem CertifiedSlice.append {q a k w s l n x y : ℕ} (left : CertifiedSlice q a k w s l x)
    (right : CertifiedSlice q a k w (s+l) n y) :
    CertifiedSlice q a k w s (l+n) (x + (y <<< (w*l))) where
  fit i hi := by
    by_cases lt : i < l
    · exact left.fit i lt
    · have h := right.fit (i-l) (by omega)
      change counts q a k (s+l+(i-l)) < _ at h
      rwa [show s+l+(i-l)=s+i by omega] at h
  eq := by
    rw [left.eq, right.eq, Nat.shiftLeft_eq, pow_mul]
    unfold packed
    rw [Packing.split, Nat.mul_comm _ ((2^w)^l)]
    simp only [Nat.add_assoc]

def Segments (q a k w : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ d, d*block < span q k →
    CertifiedSlice q a k w (d*block) (min block (span q k - d*block)) (x d)

theorem Segments.fit {q a k w : ℕ} {x : ℕ → ℕ} (src : Segments q a k w x) :
    Fits w (span q k) (counts q a k) := by
  intro i hi
  have h := src (i/block) (by unfold block at *; omega)
  have t := h.fit (i - i/block*block) (by unfold block at *; omega)
  change counts q a k (i/block*block + (i - i/block*block)) < _ at t
  rwa [Nat.add_sub_of_le (Nat.div_mul_le_self i block)] at t

def window (w s n : ℕ) (x : ℕ → ℕ) :=
  let j := s / block
  let i := s - j * block
  let l := block - i
  if n = 0 then 0
  else if n ≤ l then cut w n i (x j)
  else cut w l i (x j) + (cut w (n-l) 0 (x (j+1)) <<< (w*l))

theorem Segments.window_ok {q a k w : ℕ} {x : ℕ → ℕ} (src : Segments q a k w x)
    (s n : ℕ) (hn : n ≤ block) (hs : s+n ≤ span q k) :
    CertifiedSlice q a k w s n (window w s n x) := by
  by_cases hz : n=0
  · subst n
    exact ⟨fun i hi => by omega, by simp [window, packed, word]⟩
  let j := s/block
  let i := s-j*block
  let l := block-i
  have eq : j*block+i=s := by unfold i j block; omega
  have ii : i < block := by unfold i j block; omega
  have step : s+l=(j+1)*block := by unfold l i j block; omega
  have cur := src j (by omega)
  by_cases h : n ≤ l
  · have c := cur.cut i n (by unfold l at h; omega)
    rw [eq] at c
    simpa only [window, hz, h, ite_false, ite_true, j, i, l] using c
  · have c := cur.cut i l (by unfold l; omega)
    rw [eq] at c
    have d := (src (j+1) (by omega)).cut 0 (n-l) (by omega)
    rw [Nat.add_zero, ← step] at d
    have p := c.append d
    rw [Nat.add_sub_of_le (le_of_not_ge h)] at p
    change CertifiedSlice q a k w s n
      (if n = 0 then 0 else if n ≤ l then cut w n i (x j)
       else cut w l i (x j) + (cut w (n-l) 0 (x (j+1)) <<< (w*l)))
    rwa [ite_eq_right hz, ite_eq_right h]

def headPieces (w o n : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    let prev := headPieces w o n x d
    if d*block < n then
      prev + lowMoment w (min block (n-d*block)) (o+d*block) (x d)
    else prev

theorem headPieces_eq {q a k w n : ℕ} {x : ℕ → ℕ} (wl : 24 ≤ w) (wh : w ≤ 26)
    (src : Segments q a k w x) (lim : n ≤ span q k) (o d : ℕ) :
    headPieces w o n x d = moment o (counts q a k) (min n (d*block)) := by
  induction d with
  | zero => simp [headPieces, moment]
  | succ d ih =>
    rw [headPieces, ih]
    by_cases h : d*block < n
    · have ss := src d (h.trans_le lim)
      have m : min block (n-d*block) ≤ min block (span q k-d*block) := by omega
      have dim : min n ((d+1)*block) = d*block + min block (n-d*block) := by
        rw [Nat.succ_mul]; omega
      rw [ite_eq_left h, min_eq_right h.le, ss.eq, lowMoment_eq wl wh m
        ((min_le_left _ _).trans (by decide : block ≤ 2^24)) _ _ ss.fit, dim]
      unfold moment
      rw [sum_range_add]
      simp only [Nat.add_assoc]
    · rw [ite_eq_right h, Nat.succ_mul, min_eq_left (by omega), min_eq_left (by omega)]

def BlockSource (q a w : ℕ) (x : Fin 7 → ℕ → ℕ) : Prop :=
  ∀ m, Segments q a (m.val+1) w (x m)

def blockHeads (q w s : ℕ) (x : Fin 7 → ℕ → ℕ) (m : Fin 7) (u : Bool) :=
  headPieces w (origin q (m.val+1) u) (first q (m.val+1) s u) (x m) 4

theorem blockHeads_eq {q a w s : ℕ} {x : Fin 7 → ℕ → ℕ} (wl : 24 ≤ w) (wh : w ≤ 26)
    (hs : s ≤ cellCount q) (src : BlockSource q a w x) : Heads q a s (blockHeads q w s x) := by
  intro m u
  have hk : m.val+1 ≤ 7 := by omega
  have le : first q (m.val+1) s u ≤ span q (m.val+1) := by
    simpa using fits_page hk u (show s+0 ≤ cellCount q by simpa using hs)
  have cap : first q (m.val+1) s u ≤ 4*block :=
    le.trans ((sizes q hk u).2.1.trans (by decide))
  rw [blockHeads, headPieces_eq wl wh (src m) le, min_eq_left cap]
  rfl

private theorem stream_cut (w d n s o x z : ℕ) :
    stream w d n 0 (o+s) (cut w (4*n) s x) z = stream w d n s o x z := by
  have id : cut w (4*n) 0 (cut w (4*n) s x) = cut w (4*n) s x := by
    simp only [cut, Nat.mul_zero, Nat.shiftRight_zero, Nat.and_assoc, Nat.and_self]
  simp only [stream, deltaWord, id, Nat.add_zero]

def blockStreams (q w s n d : ℕ) (x : Fin 7 → ℕ → ℕ) (z : Fin 7 → Bool → ℕ)
    (m : Fin 7) (u : Bool) :=
  let i := first q (m.val+1) s u
  stream w d n 0 (origin q (m.val+1) u + i) (window w i (4*n) (x m)) (z m u)

theorem window_size {q s n : ℕ} (hp : s+n ≤ cellCount q) : 4*n ≤ block := by
  have lim : 4 * cellCount q ≤ block := by unfold cellCount; cases level q <;> decide
  omega

def fromBlocks {q a w s n d : ℕ} {x : Fin 7 → ℕ → ℕ} {z : Fin 7 → Bool → ℕ}
    (wl : 24 ≤ w) (wh : w ≤ 26) (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d)
    (src : BlockSource q a w x) (hz : Heads q a s z) : Rows q a w s n where
  data := blockStreams q w s n d x z
  eq m u := by
    have hk : m.val + 1 ≤ 7 := by omega
    obtain ⟨_, cap, ol⟩ := sizes q hk u
    have fit := (src m).fit
    have lim := fits_page hk u hp
    have slice := ((src m).window_ok _ _ (window_size hp) lim).eq
    rw [← LaneTools.cut_eq _ fit lim] at slice
    rw [blockStreams, slice, hz m u, stream_cut, row,
      stream_eq wl wh ol lim cap hd _ fit]
    exact pack_congr _ _ fun i _ => by rw [row, first_add q hk]
  small m u i hi := by
    have hk : m.val + 1 ≤ 7 := by omega
    obtain ⟨_, cap, ol⟩ := sizes q hk u
    have h := fits_page hk u hp
    rw [row, first_add q hk]
    exact moment_bound wh _ (src m).fit ol (by omega) cap

noncomputable def blockPage {q a w s n d : ℕ} {x : Fin 7 → ℕ → ℕ}
    (wl : 24 ≤ w) (wh : w ≤ 26) (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d)
    (src : BlockSource q a w x) : Page q a w s n :=
  (fromBlocks wl wh hp hd src (blockHeads_eq wl wh (by omega) src)).toPage wl

end AP3361.PrimeMoments
end

section
namespace AP3361.PrimeRegisters
open PrimeGeometry
open PrimePowerAP.Registers (Reg empty)

def data : ℕ → ℕ → Reg
  | 3 => Q3.table.data
  | 5 => Q5.table.data
  | 7 => Q11.table.data
  | 11 => Q11.table.data
  | 13 => Q11.table.data
  | 17 => Q17.table.data
  | 19 => Q17.table.data
  | 23 => Q17.table.data
  | 29 => Q37.table.data
  | 31 => Q37.table.data
  | 37 => Q37.table.data
  | 41 => Q37.table.data
  | 43 => Q43.table.data
  | 47 => Q47.table.data
  | _ => fun _ => empty

def table (q : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime) :
    Table (rate q) q 11001 where
  data := data q
  correct n hn := by
    have listed : ∀ q ∈ Finset.Icc 3 51, Nat.Prime q → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by decide +kernel
    rcases listed q (Finset.mem_Icc.mpr ⟨h3, h51⟩) hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3.table.correct n hn
    · exact Q5.table.correct n hn
    · exact (Q11.table.transfer (r := 7) (by decide) (by decide)).correct n hn
    · exact Q11.table.correct n hn
    · exact (Q11.table.transfer (r := 13) (by decide) (by decide)).correct n hn
    · exact Q17.table.correct n hn
    · exact (Q17.table.transfer (r := 19) (by decide) (by decide)).correct n hn
    · exact (Q17.table.transfer (r := 23) (by decide) (by decide)).correct n hn
    · exact (Q37.table.transfer (r := 29) (by decide) (by decide)).correct n hn
    · exact (Q37.table.transfer (r := 31) (by decide) (by decide)).correct n hn
    · exact Q37.table.correct n hn
    · exact (Q37.table.transfer (r := 41) (by decide) (by decide)).correct n hn
    · exact Q43.table.correct n hn
    · exact Q47.table.correct n hn

end AP3361.PrimeRegisters
end

section
namespace AP3361.PrimeGate

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimeGeometry PrimeMoments PrimeBox
open private PrimePowerAP.Thresholds.test_mono
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck

/-- One pair of thresholds is shared by all reduced classes of the same modulus. -/
def Certificate (q i lo hi : ℕ) : Prop :=
  ∀ a, (lo : ℤ) - bias ≤ target q a i false →
    target q a (i+1) true ≤ (hi : ℤ) - bias →
    checked (rate q) q a (node q i) (node q (i+1))

def offset (q x j : ℕ) : Boxes.Box :=
  let r := PrimeRegisters.data q (x / cap)
  enclosure q j r.nz ⟨0, 0⟩ (Registers.centerUse (rate q) cap x j (capBin q) r)

def verify (q i lo hi : ℕ) : Bool :=
  let l := node q i
  let u := node q (i+1)
  let jl := nodeBin q i
  let ju := nodeBin q (i+1)
  CellCheck.test q.totient (den (rate q) q) (rate q : ℕ) ju l u
    ((fac q : ℤ) * ((lo : ℤ) - bias) + (offset q l jl).lo)
    ((fac q : ℤ) * ((hi : ℤ) - bias) + (offset q u ju).hi)

theorem verify_ok {q i lo hi : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (hi' : i < cellCount q) (h : verify q i lo hi = true) : Certificate q i lo hi := by
  intro a low high
  have hleft := node_bounds hi'.le
  have hright := node_bounds (show i+1 ≤ cellCount q from hi')
  have hl := logBin_node hi'.le
  have hr := logBin_node (show i+1 ≤ cellCount q from hi')
  have hb := (pin_constants q).2.1
  let t := PrimeRegisters.table q h3 h51 hp
  have lim (n : ℕ) (hn : n ≤ ceiling) : n / cap ≤ 11001 := Nat.div_le_div_right hn
  have l := (PrimeRegisters.splitBox (a := a) t (lim _ hleft.2) hl hb).1
  have u := (PrimeRegisters.splitBox (a := a) t (lim _ hright.2) hr hb).2
  refine ⟨(by omega), (node_mono (Nat.lt_succ_self _) hi').le, hright.2, ?_⟩
  rw [hr, l, u]
  have jf : (0 : ℤ) ≤ fac q := Int.natCast_nonneg _
  have jh : (0 : ℤ) ≤ q.totient := Int.natCast_nonneg _
  have jk : (0 : ℤ) ≤ 3361 * ((nodeBin q (i+1) : ℤ) + 1) := by positivity
  exact PrimePowerAP.Thresholds.test_mono jf jh jk low high h

def gate (w n x y lo hi : ℕ) : Bool :=
  CellPages.pageTest (4*w) n lo (cut (4*w) n 0 x) &&
  CellPages.pageTest (4*w) n (cut (4*w) n 1 y) hi

private theorem tag_ok {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2^(w-1)) (hg : ∀ i < n, g i < 2^(w-1))
    (h : CellPages.pageTest w n (packed w n f) (packed w n g) = true)
    {i : ℕ} (hi : i < n) : f i ≤ g i := by
  simp only [CellPages.pageTest, beq_iff_eq, Nat.one_shiftLeft] at h
  exact tagged_le hw f g hf hg h hi

theorem page_ok {q a w s n lo hi : ℕ} (p : Page q a w s n) (hw : 24 ≤ w)
    (f g : ℕ → ℕ) (lf : lo = packed (4*w) n f) (ug : hi = packed (4*w) n g)
    (hf : ∀ i < n, f i < 2^91) (hg : ∀ i < n, g i < 2^91)
    (cert : ∀ i < n, Certificate q (s+i) (f i) (g i))
    (ok : gate w n (p.data false) (p.data true) lo hi = true)
    {i : ℕ} (hi' : i < n) : checked (rate q) q a (node q (s+i)) (node q (s+i+1)) := by
  have wp : 0 < 4*w := by omega
  have wide : 2^91 ≤ 2^(4*w-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have fit (u : Bool) : Fits (4*w) (n+1) (p.vals u) :=
    fun i h => (p.small u i (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [gate, lf, ug, p.packed_eq, p.packed_eq, cut_eq _ (fit false) (by omega),
    cut_eq _ (fit true) (by omega), Bool.and_eq_true_iff] at ok
  have l := tag_ok wp f (fun j => p.vals false (0+j))
    (fun j hj => (hf j hj).trans_le wide)
    (fun j hj => (p.small false _ (by omega)).trans_le wide) ok.1 hi'
  have u := tag_ok wp (fun j => p.vals true (1+j)) g
    (fun j hj => (p.small true _ (by omega)).trans_le wide)
    (fun j hj => (hg j hj).trans_le wide) ok.2 hi'
  simp only [Nat.zero_add, Nat.add_comm 1] at l u
  apply cert i hi' a
  · rw [← p.correct false i hi'.le]
    omega
  · rw [Nat.add_assoc, ← p.correct true (i+1) hi']
    omega

def thresholds (w p n : ℕ) (K : ℕ → ℕ) (u : Bool) : ℕ :=
  cut (4*w) n 0 (KnotGrid.prefixWords (4*w) K u 15 p ((n+63)/64))

theorem thresholds_eq {w p n : ℕ} (hw : 24 ≤ w) (hn : n ≤ 64 * 2^15)
    (K : ℕ → ℕ) (u : Bool) :
    thresholds w p n K u = packed (4*w) n (fun j => KnotGrid.level K u (64*p+j)) := by
  have fit : Fits (4*w) (64*((n+63)/64)) (fun j => KnotGrid.level K u (64*p+j)) := by
    intro j _
    exact (KnotGrid.bounded K u _).trans_le
      (show 2^91 ≤ 2^(4*w) from Nat.pow_le_pow_right (by decide) (by omega))
  rw [thresholds, KnotGrid.prefixWords_eq (by omega) K u 15 p _ (by omega),
    cut_eq _ fit (by omega)]
  simp

theorem check_knots {q a w b n : ℕ} (p : Page q a w (64*b) n) (hw : 24 ≤ w)
    (hn : n ≤ 64 * 2^15) (K : ℕ → ℕ)
    (cert : ∀ j < n, Certificate q (64*b+j) (KnotGrid.level K false (64*b+j))
      (KnotGrid.level K true (64*b+j)))
    (ok : gate w n (p.data false) (p.data true) (thresholds w b n K false)
      (thresholds w b n K true) = true)
    {i : ℕ} (hi : i < n) :
    checked (rate q) q a (node q (64*b+i)) (node q (64*b+i+1)) :=
  page_ok p hw _ _ (thresholds_eq hw hn K false) (thresholds_eq hw hn K true)
    (fun _ _ => KnotGrid.bounded K false _) (fun _ _ => KnotGrid.bounded K true _) cert ok hi

end AP3361.PrimeGate
end

/- Adapt the affine bounds and the cubic margin calculation in
   PrimePowerAP.CellCheck to upper-rounded nodes and the unit-only registers. -/
namespace AP3361.PrimeEnvelope

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Boxes
open PrimePowerAP.Registers (Reg centerUse)
open PrimePowerAP.CubicEnvelope (Line val Coeff coefficients polynomial lower lower_le Quad)
open PrimePowerAP.RangeEnvelope (shortLine shortLine_eq)
open PrimeGeometry PrimeGate PrimeBox PrimeMoments

def downStep (q x : ℕ) := ((x-2)*((TileEdges.quick (seed q) 4).1-scale))/scale
def upStep (q x : ℕ) := (x*((TileEdges.quick (seed q) 4).2-scale))/scale+1
noncomputable def y (q s i : ℕ) := Real.exp (((nodeBin q (s+i):ℕ):ℝ)/((rate q:ℕ):ℝ))

private theorem step_y (q s k : ℕ) :
    y q s (k+1)=y q s k*Real.exp (4/((rate q:ℕ):ℝ)) := by
  have idx : nodeBin q (s+(k+1)) = nodeBin q (s+k)+4 := by unfold nodeBin; ring
  rw [y,idx,Nat.cast_add,Nat.cast_ofNat,add_div,Real.exp_add]; rfl

private theorem mono_y (q s : ℕ) : Monotone (y q s) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show nodeBin q (s+a)≤nodeBin q (s+b) by unfold nodeBin; omega)
private theorem near {q s i : ℕ} (h : s+i ≤ cellCount q) :
    y q s i ≤ (node q (s+i):ℝ) ∧ (node q (s+i):ℝ) ≤ y q s i+2 := by
  obtain ⟨a,b⟩ := node_close h
  have lo : ⌈y q s i⌉₊ ≤ node q (s+i) := a
  have up : node q (s+i) ≤ ⌈y q s i⌉₊ + 1 := b
  have u := Nat.ceil_lt_add_one (show 0 ≤ y q s i from (Real.exp_pos _).le)
  have v : (node q (s+i) : ℝ) ≤ (⌈y q s i⌉₊ : ℝ) + 1 := by exact_mod_cast up
  exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast lo), by linarith⟩

private theorem upper_cast (a d : ℕ) (hd : 0<d) :
    (a:ℝ)/d ≤ ((a/d+1 : ℕ):ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a/d))).le

private theorem rate_steps {q : ℕ} (l u : ℕ) :
    (downStep q l:ℝ) ≤ ((l-2:ℕ):ℝ)*(Real.exp (4/((rate q:ℕ):ℝ))-1) ∧
    (u:ℝ)*(Real.exp (4/((rate q:ℕ):ℝ))-1) ≤ (upStep q u:ℝ) := by
  let p := atIndex (seed q) 4
  have cv := atIndex_covers (seed_ok q) 4
  have pl : scale≤p.1 := by
    dsimp [p, seed]
    cases PrimeGeometry.level q <;> decide +kernel
  have ph : scale≤p.2 := by
    have h : (p.1:ℝ)≤p.2 := cv.1.trans cv.2
    exact pl.trans (by exact_mod_cast h)
  have sp : (0:ℝ)<scale := by norm_num
  have lo : (((p.1-scale:ℕ):ℝ)/scale) ≤ Real.exp (4/((rate q:ℕ):ℝ))-1 := by
    rw [Nat.cast_sub pl,div_le_iff₀ sp]
    linarith only [cv.1]
  have hi : Real.exp (4/((rate q:ℕ):ℝ))-1 ≤ (((p.2-scale:ℕ):ℝ)/scale) := by
    rw [Nat.cast_sub ph,le_div_iff₀ sp]
    linarith only [cv.2]
  rw [downStep,upStep,TileEdges.quick_eq]
  constructor
  · calc
      _ ≤ ((((l-2)*(p.1-scale):ℕ):ℝ)/scale) := Nat.cast_div_le
      _ = ((l-2:ℕ):ℝ)*(((p.1-scale:ℕ):ℝ)/scale) := by rw [Nat.cast_mul,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)
  · calc
      _ ≤ (u:ℝ)*(((p.2-scale:ℕ):ℝ)/scale) := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = (((u*(p.2-scale):ℕ):ℝ)/scale) := by rw [Nat.cast_mul,mul_div_assoc]
      _ ≤ _ := upper_cast _ _ (by decide)

theorem bounds {q s n : ℕ} (hstop : s+n ≤ cellCount q) (k : ℕ) (hk : k≤n) :
    node q s-2 + k*downStep q (node q s) ≤ node q (s+k) ∧
    node q (s+k) ≤ node q s+2+k*upStep q (node q (s+n)) := by
  let x := node q s
  let z := node q (s+n)
  let d := downStep q x
  let e := upStep q z
  have start := near (s:=s) (i:=0) (q:=q) (by omega)
  simp only [Nat.add_zero] at start
  have finish := near (s:=s) (i:=n) (q:=q) hstop
  have xp : 2 ≤ x :=
    (show 2 ≤ 999990000000 by decide).trans (node_bounds (show s ≤ cellCount q by omega)).1
  have beg : ((x-2:ℕ):ℝ) ≤ y q s 0 := by
    rw [Nat.cast_sub xp, Nat.cast_ofNat]
    have h : (x:ℝ) ≤ y q s 0+2 := start.2
    linarith only [h]
  have steps := rate_steps (q:=q) x z
  have monot := mono_y q s
  have nonneg : 0 ≤ Real.exp (4/((rate q:ℕ):ℝ))-1 := by
    apply sub_nonneg.mpr; apply Real.one_le_exp; positivity
  have walk (i : ℕ) (hi : i≤n) :
      ((x-2:ℕ):ℝ)+(i:ℝ)*d ≤ y q s i ∧ y q s i ≤ (x:ℝ)+(i:ℝ)*e := by
    induction i with
    | zero => simpa using And.intro beg start.1
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have small := beg.trans (monot (Nat.zero_le i))
      have large : y q s i≤(z:ℝ) := (monot (by omega : i≤n)).trans finish.1
      have dl := steps.1.trans (mul_le_mul_of_nonneg_right small nonneg)
      have du := (mul_le_mul_of_nonneg_right large nonneg).trans steps.2
      rw [step_y]
      push_cast
      change (d:ℝ) ≤ _ at dl
      change _ ≤ (e:ℝ) at du
      constructor <;> linarith only [a,b,dl,du]
  have w := walk k hk
  have good := near (s:=s) (i:=k) (q:=q) (by omega)
  constructor
  · exact_mod_cast w.1.trans good.1
  · have b := good.2.trans (add_le_add_left w.2 2)
    have h : (node q (s+k):ℝ) ≤ (x:ℝ)+2+k*(e:ℝ) := by linarith only [b]
    exact_mod_cast h

def baseline (q : ℕ) (s : Reg) (upper : Bool) : ℤ :=
  let r : ℤ := (rate q : ℕ)
  let j : ℤ := capBin q
  let b := sub ⟨j,j+1⟩ (point r)
  let offsets := times ((cap:ℤ)*Center.F) (add (times s.mass b) ⟨s.ll,s.lu⟩)
  if upper then offsets.lo else offsets.hi

def model (q : ℕ) (s : Reg) (upper : Bool) (x j sh : ℤ) :=
  let r : ℤ := (rate q : ℕ)
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := allowance q
  if upper then f*sh+840*h*(x*(s.iu*(j+1-r))-baseline q s true)+840*f*(s.nz*d+13)*(j+1)
    else f*sh+840*h*(x*(s.il*(j-r))-baseline q s false)-840*f*s.nz*d*(j+1)

theorem model_eq {q x j : ℕ} (s : Reg) (which : Bool) (sh : ℤ)
    (eqn : PrimeRegisters.data q (x/cap)=s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model q s which x j sh = (fac q:ℤ)*sh+
    (if which then (offset q x j).hi else (offset q x j).lo) := by
  have pos : (0:ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0:ℤ) ≤ (cap:ℤ)*Center.F := by decide
  cases which <;>
    simp only [model,offset,eqn,enclosure,centerUse,baseline,sub,add,neg,point,posProd,times,
      il,iu,cp,pos,ite_true,ite_false,Bool.false_eq_true,mul_zero,zero_add] <;> ring

theorem model_mono {q : ℕ} (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((rate q : ℕ):ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model q s upper x j sh ≤ model q s upper y j sh := by
  have h : (0:ℤ) ≤ 840*Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j+1-((rate q:ℕ):ℤ) by omega))
  cases upper <;> simp only [model,Bool.false_eq_true,ite_false,ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baseline q s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baseline q s true)) h]

def margin (q : ℕ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) :=
  let d : ℤ := den (rate q) q
  let h : ℤ := q.totient
  let r : ℤ := (rate q : ℕ)
  let j := start+4*i
  let cost := 3361*(j+5)
  let budget := d*h*val l i*r
  if upper then budget-(h*model q s true (val u i) (j+4) (val short i)-val l i*d)*cost
    else budget-(val u i*d-h*model q s false (val l i) j (val short i))*cost
theorem margin_poly (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start i : ℤ) :
    polynomial (coefficients (margin q s upper l u sh start)) i=6*margin q s upper l u sh start i := by
  cases upper <;> simp only [polynomial,coefficients,margin,model,val,Bool.false_eq_true,ite_false,ite_true] <;> ring
def nodeTerms (q : ℕ) (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := fac q
  let H : ℤ := 840*Rank.numerator
  let R : ℤ := (rate q:ℕ)
  let offset : ℤ := if upper then start+5 else start+1
  let j := if upper then start+5-R else start-R
  let w := H*(if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840*f*(s.nz*(allowance q:ℤ)+13) else -(840*f*s.nz*(allowance q))
  ⟨f*sh.first+w*x.first*j-H*baseline q s upper+correction*offset,
   f*sh.step+w*(4*x.first+x.step*j)+4*correction,
   4*w*x.step⟩

def coefficientsAt (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := den (rate q) q
  let h : ℤ := q.totient
  let budget := d*h*((rate q:ℕ):ℤ)
  let j := start+5
  let v := nodeTerms q s upper (if upper then u else l) sh start
  let r := if upper then (⟨h*v.a-l.first*d,h*v.b-l.step*d,h*v.c⟩ : Quad)
    else ⟨u.first*d-h*v.a,u.step*d-h*v.b,-(h*v.c)⟩
  ⟨6*(budget*l.first-3361*j*r.a),
   6*(budget*l.step-3361*(j*r.b+4*r.a)),
   -(6*3361*(j*r.c+4*r.b)),
   -(6*3361*4*r.c)⟩

theorem coefficientsAt_eq (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (j : ℤ) :
    coefficientsAt q s upper l u sh j=coefficients (margin q s upper l u sh j) := by
  cases upper <;>
    simp only [coefficientsAt,nodeTerms,coefficients,margin,model,val,ite_true,ite_false,Bool.false_eq_true] <;>
    congr 1 <;> ring

def test (q : ℕ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAt q s upper l u sh start) n)

theorem test_ok {q n i : ℕ} (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : test q s u l h sh j n=true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ margin q s u l h sh j i := by
  obtain ⟨small,big,v⟩ := of_decide_eq_true ok
  rw [coefficientsAt_eq] at v
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [margin_poly] at z
  exact ⟨small,big,by omega⟩

def first (q s : ℕ) := node q s-2
def last (q s n : ℕ) := node q s+2+n*upStep q (node q (s+n))
def lowerLine (q s : ℕ) : Line := ⟨first q s,downStep q (node q s)⟩
def upperLine (q s n : ℕ) : Line :=
  let e := upStep q (node q (s+n))
  ⟨(node q s:ℤ)+2+e,e⟩

def tests {q : ℕ} (K : ℕ→ℕ) (s n : ℕ) :=
  let lo := first q s
  let up := last q s n
  let start := lo/cap
  let stop := up/cap
  decide (Nat.mod s 64+n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 11002000000000 ∧ (rate q:ℕ) ≤ nodeBin q s) &&
    (List.range (stop+1-start)).all (fun i =>
      let v := PrimeRegisters.data q (start+i)
      test q v false (lowerLine q s) (upperLine q s n) (shortLine K s false) (nodeBin q s) (n-1) &&
      test q v true (lowerLine q s) (upperLine q s n) (shortLine K s true) (nodeBin q s) (n-1))

private theorem extremal {h d r k l u x y lo actL actU hi : ℤ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (lx : l ≤ x) (yu : y ≤ u) (lb : lo ≤ actL) (ub : actU ≤ hi)
    (a : 0 ≤ d*h*l*r-(u*d-h*lo)*k) (b : 0 ≤ d*h*l*r-(h*hi-l*d)*k) :
    (y*d-h*actL)*k ≤ d*h*x*r ∧ (h*actU-x*d)*k ≤ d*h*x*r := by
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx (mul_nonneg hd hh)) hr
  have riskL := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_right yu hd) (mul_le_mul_of_nonneg_left lb hh)) hk
  have riskU := mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left ub hh) (mul_le_mul_of_nonneg_right lx hd)) hk
  exact ⟨riskL.trans ((sub_nonneg.mp a).trans cost),riskU.trans ((sub_nonneg.mp b).trans cost)⟩

theorem tests_ok {q s n i : ℕ} (K : ℕ → ℕ) (hstop : s+n ≤ cellCount q)
    (ok : tests (q:=q) K s n = true) (hi : i<n) :
    verify q (s+i) (KnotGrid.level K false (s+i)) (KnotGrid.level K true (s+i)) = true := by
  simp only [tests,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨inside,ge,top,jb⟩,table⟩ := ok
  let x := node q (s+i)
  let y := node q (s+(i+1))
  let jl := nodeBin q (s+i)
  let ju := nodeBin q (s+(i+1))
  have point (k : ℕ) (hk : k ≤ n) := bounds hstop k hk
  have left := point i hi.le
  have right := point (i+1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : first q s ≤ node q (s+k) ∧ node q (s+k) ≤ last q s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1,edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i+1) hi
  have select (z : ℕ) (hz : first q s ≤ z ∧ z ≤ last q s n) :=
    List.all_eq_true.mp table (z/cap-first q s/cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c:=cap) hz.1
      have high := Nat.div_le_div_right (c:=cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : first q s/cap ≤ x/cap := Nat.div_le_div_right A.1
  have qU : first q s/cap ≤ y/cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL,Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU,Bool.and_eq_true_iff] at testU
  obtain ⟨la,lb,lo⟩ := test_ok _ _ _ _ _ _ (by omega : i ≤ n-1) testL.1
  obtain ⟨ua,ub,up⟩ := test_ok _ _ _ _ _ _ (by omega : i ≤ n-1) testU.2
  have ix : (nodeBin q s:ℤ)+4*i=(jl:ℤ) := by dsimp [jl,nodeBin]; ring
  have ux : (jl:ℤ)+4=(ju:ℤ) := by dsimp [jl,ju,nodeBin]; ring
  have cost : (jl:ℤ)+5=(ju:ℤ)+1 := by omega
  simp only [margin,ite_true,Bool.false_eq_true,ite_false,ix,ux,cost,shortLine_eq _ _ inside hi] at lo up
  have lower : val (lowerLine q s) i ≤ (x:ℤ) := by
    simpa only [lowerLine,first,val,Nat.cast_add,Nat.cast_mul,mul_comm (i:ℤ)] using (Int.ofNat_le.mpr left.1)
  have upper : (y:ℤ) ≤ val (upperLine q s n) i := by
    have z := Int.ofNat_le.mpr right.2
    push_cast at z
    dsimp [upperLine,val,y]; linarith only [z]
  have rl : ((rate q:ℕ):ℤ) ≤ jl := by
    exact_mod_cast jb.trans (show nodeBin q s ≤ jl by dsimp [jl,nodeBin]; omega)
  have ru : ((rate q:ℕ):ℤ) ≤ ju := by omega
  have l := model_mono (PrimeRegisters.data q (x/cap)) false _ _ _ ((KnotGrid.level K false (s+i):ℤ)-bias) lower rl la lb
  have u := model_mono (PrimeRegisters.data q (y/cap)) true _ _ _ ((KnotGrid.level K true (s+i):ℤ)-bias) upper ru ua ub
  rw [model_eq _ false _ rfl la lb] at l
  rw [model_eq _ true _ rfl ua ub] at u
  have finals := extremal (h:=(q.totient:ℤ)) (d:=(den (rate q) q:ℤ)) (r:=((rate q:ℕ):ℤ)) (k:=3361*((ju:ℤ)+1))
    (by positivity) (by positivity) (by positivity) (by positivity) lower upper l u lo up
  rw [verify, CellCheck.test, decide_eq_true_eq]
  rw [Nat.add_assoc s i 1]
  exact finals


def blockLength (q p : ℕ) := min 64 (cellCount q - 64*p)

def run (q : ℕ) (K : ℕ → ℕ) (p count : ℕ) : Bool :=
  (List.range count).all fun i => tests (q:=q) K (64*(p+i)) (blockLength q (p+i))

abbrev Valid (q : ℕ) (K : ℕ → ℕ) (p count : ℕ) :=
  ∀ b, p ≤ b → b < p+count → tests (q:=q) K (64*b) (blockLength q b) = true

theorem run_ok {q p count : ℕ} {K : ℕ → ℕ}
    (ok : run q K p count = true) : Valid q K p count := by
  intro b lo hi
  have h := List.all_eq_true.mp ok (b-p) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using h

theorem append {q p l r : ℕ} {K : ℕ → ℕ} (a : Valid q K p l) (b : Valid q K (p+l) r) :
    Valid q K p (l+r) := by
  intro i lo hi
  by_cases h : i < p+l
  · exact a i lo h
  · exact b i (by omega) (by omega)

theorem certify {q p count i : ℕ} {K : ℕ → ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (valid : Valid q K p count) (lo : 64*p ≤ i) (hi : i < 64*(p+count)) (hc : i < cellCount q) :
    Certificate q i (KnotGrid.level K false i) (KnotGrid.level K true i) := by
  have ok := valid (i/64) (by omega) (by omega)
  have hs : 64*(i/64) + blockLength q (i/64) ≤ cellCount q := by unfold blockLength; omega
  have hn : i % 64 < blockLength q (i/64) := by unfold blockLength; omega
  have h := tests_ok K hs ok hn
  rw [Nat.div_add_mod] at h
  exact verify_ok h3 h51 hp hc h

theorem checked_page {q a w p b count n : ℕ} {K : ℕ → ℕ}
    (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime) (v : Valid q K p count)
    (pg : Page q a w (64*b) n) (hw : 24 ≤ w) (hs : p ≤ b)
    (hu : 64*b+n ≤ 64*(p+count)) (hend : 64*b+n ≤ cellCount q) (hn : n ≤ 64*2^15)
    (ok : gate w n (pg.data false) (pg.data true) (thresholds w b n K false)
      (thresholds w b n K true) = true)
    {i : ℕ} (hi : i < n) :
    checked (rate q) q a (node q (64*b+i)) (node q (64*b+i+1)) :=
  check_knots pg hw hn K
    (fun j hj => certify h3 h51 hp v (by omega) (by omega) (by omega)) ok hi

def distinctRows (q start n : ℕ) (f : Reg → Bool) :=
  (List.range n).all fun i =>
    if i = 0 ∨ 11001 < start+i ∨ (start+i).Coprime LogShort.wheel then
      f (PrimeRegisters.data q (start+i))
    else true

private theorem previous {q d : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (within : d+1 ≤ 11001) (inactive : ¬(d+1).Coprime LogShort.wheel) :
    PrimeRegisters.data q (d+1) = PrimeRegisters.data q d := by
  let t := PrimeRegisters.table q h3 h51 hp
  change t.data (d+1) = t.data d
  have hz : PrimeRegisters.weight q (d+1) = 0 :=
    ite_eq_right (fun h => inactive h.1)
  rw [t.correct _ within, t.correct _ (by omega), PrimeRegisters.state_succ,
    hz, Registers.no_change]

theorem distinctRows_eq {q : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (start n : ℕ) (f : Reg → Bool) :
    distinctRows q start n f = (List.range n).all (fun i => f (PrimeRegisters.data q (start+i))) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro ok
    have accepted (i : ℕ) (hi : i < n) := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    have go (i : ℕ) (hi : i < n) : f (PrimeRegisters.data q (start+i)) = true := by
      induction i with
      | zero => simpa using accepted 0 hi
      | succ i ih =>
        by_cases h : i+1 = 0 ∨ 11001 < start+(i+1) ∨ (start+(i+1)).Coprime LogShort.wheel
        · simpa only [ite_eq_left h] using accepted (i+1) hi
        · have cap : start+i+1 ≤ 11001 := by
            by_contra! bad
            exact h (Or.inr (Or.inl bad))
          have inactive : ¬(start+i+1).Coprime LogShort.wheel := fun e => h (Or.inr (Or.inr e))
          exact (congrArg f (previous h3 h51 hp cap inactive)).trans (ih (by omega))
    exact List.all_eq_true.mpr (fun i hi => go i (List.mem_range.mp hi))
  · intro ok
    apply List.all_eq_true.mpr
    intro i hi
    split
    · exact List.all_eq_true.mp ok i hi
    · rfl

def sparse (q : ℕ) (K : ℕ → ℕ) (s n : ℕ) :=
  let lo := first q s
  let up := last q s n
  let start := lo/cap
  let stop := up/cap
  decide (Nat.mod s 64+n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 11002000000000 ∧ (rate q : ℕ) ≤ nodeBin q s) &&
    distinctRows q start (stop+1-start) (fun v =>
      test q v false (lowerLine q s) (upperLine q s n) (shortLine K s false) (nodeBin q s) (n-1) &&
      test q v true (lowerLine q s) (upperLine q s n) (shortLine K s true) (nodeBin q s) (n-1))

theorem sparse_eq {q : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (K : ℕ → ℕ) (s n : ℕ) : sparse q K s n = tests (q:=q) K s n := by
  simp only [sparse, tests, distinctRows_eq h3 h51 hp]

def fast (q : ℕ) (K : ℕ → ℕ) (p count : ℕ) : Bool :=
  (List.range count).all fun i => sparse q K (64*(p+i)) (blockLength q (p+i))

theorem fast_ok {q p count : ℕ} {K : ℕ → ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (ok : fast q K p count = true) : Valid q K p count := by
  apply run_ok
  simpa only [run, fast, sparse_eq h3 h51 hp] using ok

/-- Decode two nearly parallel bounds. Every decoded line is checked by the cubic tests. -/
def decode (z : ℕ) : ℕ :=
  let l := 140737488355328 - (z &&& 268435455)
  let r := l + ((z >>> 28) &&& 65535)
  let d := 768 + ((z >>> 44) &&& 1023)
  let e := d + ((z >>> 54) &&& 3) - 1
  l + (d <<< 47) + (r <<< 58) + (e <<< 105)

def join (cut : ℕ) (K L : ℕ → ℕ) (i : ℕ) : ℕ := bif Nat.blt i cut then K i else L i

private theorem at_block {b : ℕ} {K L : ℕ → ℕ} (h : K b = L b) (q n : ℕ) :
    tests (q:=q) K (64*b) n = tests (q:=q) L (64*b) n := by
  have e : 64*b/64 = b := by omega
  simp only [tests, shortLine, KnotGrid.level, e, h]

theorem join_ok {q p l r : ℕ} {K L : ℕ → ℕ} (a : Valid q K p l) (b : Valid q L (p+l) r) :
    Valid q (join (p+l) K L) p (l+r) := by
  intro i lo hi
  by_cases h : i < p+l
  · have e : join (p+l) K L i = K i := by simp [join, Nat.blt_eq.mpr h]
    rw [at_block e]
    exact a i lo h
  · have e : join (p+l) K L i = L i := by
      have bad : Nat.blt i (p+l) = false := Bool.eq_false_iff.mpr fun a => h (Nat.blt_eq.mp a)
      simp [join, bad]
    rw [at_block e]
    exact b i (by omega) (by omega)

end AP3361.PrimeEnvelope
end

section
section
namespace AP3361.PrimeMomentCache

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools
open AP3361.PrimeGeometry AP3361.PrimeCyclic AP3361.PrimeMoments
open AP3361.PrimeLayers (width Layer ScalarFit lanes_fit)
open AP3361.PrimePages (Paged)

theorem width_ok (q : ℕ) : 24 ≤ width q ∧ width q ≤ 26 := by
  unfold width
  split_ifs <;> decide

def length (q k j : ℕ) := min block (span q k - j*block)

structure Column (q a k : ℕ) where
  data : ℕ → ℕ
  correct : Segments q a k (width q) data

private theorem fits {q k : ℕ} (fit : ScalarFit q k) (c j : ℕ) :
    Fits (width q) (length q k j) (fun i => counts q (res q c) k (j*block+i)) := by
  intro i hi
  apply lanes_fit fit c
  change j*block+i < span q k
  unfold length at hi
  omega

/-- The fourth block can occur only at order one. Its entire support is
    beyond the factor cap, so this branch never asks for a very large shift. -/
theorem end_zero {q a k j : ℕ} (hk : 1 ≤ k) (hj : 3 ≤ j) (live : j*block < span q k) :
    packed (width q) (length q k j) (fun i => counts q a k (j*block+i)) = 0 := by
  have geo : span q 2 ≤ 3*block ∧ capBin q < baseBin q + 3*block := by
    unfold span nodeBin startBin cellCount capBin baseBin
    cases level q <;> decide
  have eq : k = 1 := by
    by_contra hn
    have h : span q k ≤ span q 2 := PrimeLayers.span_mono q (by omega)
    unfold block at *
    omega
  subst k
  apply Finset.sum_eq_zero
  intro i _
  have hi : capBin q < baseBin q + (j*block+i) := by unfold block at *; omega
  have z : counts q a 1 (j*block+i) = 0 := by
    simpa only [counts, hist, one_mul] using past_cap (a := a) hi
  change counts q a 1 (j*block+i) * (2^width q)^i = 0
  rw [z, zero_mul]

def fromLayer {q c k : ℕ} (hq : Allowed q) (hc : c < size q) (hk : 1 ≤ k)
    (fit : ScalarFit q k) (t : Layer q k) : Column q (res q c) k where
  data j := if j < 3 then cut (width q) (length q k j) (j*block) (t.data c) else 0
  correct j live := by
    refine ⟨fits fit c j, ?_⟩
    dsimp only
    split_ifs with hj
    · apply t.cut_eq hq hc fit
      change j*block + length q k j ≤ span q k
      unfold length
      omega
    · exact (end_zero hk (Nat.le_of_not_gt hj) live).symm

def fromPaged {q c k : ℕ} (hq : Allowed q) (hc : c < size q) (hk : 1 ≤ k)
    (fit : ScalarFit q k) (t : Paged q k) : Column q (res q c) k where
  data j := if j < 3 then t.takePage c j (length q k j) else 0
  correct j live := by
    refine ⟨fits fit c j, ?_⟩
    dsimp only
    split_ifs with hj
    · have le : PrimePages.page*j + length q k j ≤ PrimeLayers.span q k := by
        change block*j + length q k j ≤ span q k
        rw [Nat.mul_comm block]
        unfold length
        omega
      rw [t.page_eq (n := length q k j) hq hc fit hj (min_le_left _ _) le]
      change packed (width q) (length q k j) (fun i => counts q (res q c) k (block*j+i)) = _
      rw [Nat.mul_comm block]
      rfl
    · exact (end_zero hk (Nat.le_of_not_gt hj) live).symm

def Column.cache {q a k : ℕ} (t : Column q a k) (f : ℕ → ℕ)
    (ok : ∀ j, j*block < span q k → f j = t.data j) : Column q a k where
  data := f
  correct j hj := by rw [ok j hj]; exact t.correct j hj

structure Family (q a : ℕ) where
  data : Fin 7 → ℕ → ℕ
  correct : BlockSource q a (width q) data

def seven {α : Type} (a b c d e f g : α) (m : Fin 7) : α :=
  match m.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

def family {q a : ℕ} (r1 : Column q a 1) (r2 : Column q a 2) (r3 : Column q a 3)
    (r4 : Column q a 4) (r5 : Column q a 5) (r6 : Column q a 6) (r7 : Column q a 7) :
    Family q a where
  data := seven r1.data r2.data r3.data r4.data r5.data r6.data r7.data
  correct := by
    intro m
    fin_cases m
    · exact r1.correct
    · exact r2.correct
    · exact r3.correct
    · exact r4.correct
    · exact r5.correct
    · exact r6.correct
    · exact r7.correct

def Family.residue {q a : ℕ} (hq : Allowed q) (ha : a < q) (hc : a.Coprime q)
    (f : Family q (res q (locate q a))) : Family q a where
  data := f.data
  correct := by
    have eq := (locate_spec hq ha hc).2
    exact Eq.mp (congrArg (fun b => BlockSource q b (width q) f.data) eq) f.correct

structure Cursor (q a s : ℕ) where
  data : Fin 7 → Bool → ℕ
  correct : Heads q a s data

def Family.start {q a s : ℕ} (f : Family q a) (hs : s ≤ cellCount q) : Cursor q a s :=
  ⟨blockHeads q (width q) s f.data, blockHeads_eq (width_ok q).1 (width_ok q).2 hs f.correct⟩

def Cursor.cache {q a s : ℕ} (z : Cursor q a s) (f : Fin 7 → Bool → ℕ)
    (ok : ∀ m u, f m u = z.data m u) : Cursor q a s :=
  ⟨f, fun m u => (ok m u).trans (z.correct m u)⟩

def Family.run {q a s n d : ℕ} (f : Family q a) (z : Cursor q a s)
    (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d) :
    Rows q a (width q) s n :=
  fromBlocks (width_ok q).1 (width_ok q).2 hp hd f.correct z.correct

def cacheRows {q a w s n : ℕ} (r : Rows q a w s n) (f : Fin 7 → Bool → ℕ)
    (ok : ∀ m u, f m u = r.data m u) : Rows q a w s n :=
  ⟨f, fun m u => (ok m u).trans (r.eq m u), r.small⟩

def advance {q a s n : ℕ} (r : Rows q a (width q) s n) : Cursor q a (s+n) :=
  ⟨r.next, r.next_eq (width_ok q).1⟩

noncomputable def finish {q a s n : ℕ} (r : Rows q a (width q) s n) :
    Page q a (width q) s n :=
  r.toPage (width_ok q).1

end AP3361.PrimeMomentCache
end

namespace AP3361.PrimeTerminal

open PrimeCyclic PrimeGeometry PrimeGate
open PrimeLayers (width)
open PrimeMoments (Rows biased)
open PrimeMomentCache (width_ok)

/-- A run of consecutive cells, including both end nodes. -/
def Interval (q a s n : ℕ) : Prop :=
  ∀ i < n, PrimeBox.checked (rate q) q a (node q (s+i)) (node q (s+i+1))

def All (q : ℕ) : Prop :=
  ∀ c < size q, Interval q (res q c) 0 (covered q)

theorem append {q a s l r : ℕ} (left : Interval q a s l)
    (right : Interval q a (s+l) r) : Interval q a s (l+r) := by
  intro i hi
  by_cases h : i < l
  · exact left i h
  · have cell := right (i-l) (by omega)
    rwa [show s+l+(i-l) = s+i by omega] at cell

abbrev Threshold (q b n : ℕ) (K : ℕ → ℕ) (u : Bool) :=
  {v : ℕ // v = Nat.mul (thresholds (width q) b n K u) 1}

def cachedTest {q a b n : ℕ} (lo hi : ℕ) (r : Rows q a (width q) (64*b) n) : Bool :=
  let w := width q
  gate w n (biased w n r.data false) (biased w n r.data true) lo hi

def test {q a b n : ℕ} (K : ℕ → ℕ) (r : Rows q a (width q) (64*b) n) : Bool :=
  cachedTest (b := b) (thresholds (width q) b n K false) (thresholds (width q) b n K true) r

theorem certify {q a b n count : ℕ} {K : ℕ → ℕ} (hq : Allowed q)
    (valid : PrimeEnvelope.Valid q K 0 count) (r : Rows q a (width q) (64*b) n)
    (hu : 64*b+n ≤ 64*count) (hend : 64*b+n ≤ cellCount q) (hn : n ≤ 64*2^15)
    (ok : test (b := b) K r = true) : Interval q a (64*b) n := by
  intro i hi
  exact PrimeEnvelope.checked_page (b := b) hq.1 hq.2.1 hq.2.2 valid (PrimeMomentCache.finish r)
    (width_ok q).1 (Nat.zero_le _) (by simpa only [Nat.zero_add] using hu) hend hn ok hi

/-- The two threshold words depend only on the mesh and are shared by all classes. -/
theorem certify_cached {q a b n count : ℕ} {K : ℕ → ℕ} (hq : Allowed q)
    (valid : PrimeEnvelope.Valid q K 0 count) (r : Rows q a (width q) (64*b) n)
    (hu : 64*b+n ≤ 64*count) (hend : 64*b+n ≤ cellCount q) (hn : n ≤ 64*2^15)
    (lo : Threshold q b n K false) (hi : Threshold q b n K true)
    (ok : cachedTest (b := b) lo.val hi.val r = true) : Interval q a (64*b) n := by
  apply certify (b := b) hq valid r hu hend hn
  rw [test, ← lo.property.trans (Nat.mul_one _), ← hi.property.trans (Nat.mul_one _)]
  exact ok

theorem finish {q a n : ℕ} (hq : Allowed q) (all : All q) (ha : a < q) (hc : a.Coprime q)
    (hn : 10^12 ≤ n) (hu : n ≤ PrimeGeometry.splitPoint q) :
    |PrimePowerAP.FiniteBand.psi q a n - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  obtain ⟨hl, eq⟩ := locate_spec hq ha hc
  have cells := all _ hl
  rw [eq] at cells
  have pos : 0 < covered q := by
    unfold covered
    split
    · decide
    · exact (layout q).2.1
  exact PrimeBox.fromGrid (R := rate q) hq.1 hq.2.1 hq.2.2 ha hc hn hu (node q) (covered q)
    pos (endpoints q).2.1 (covered_end q) (by simpa only [Interval, Nat.zero_add] using cells)

end AP3361.PrimeTerminal
end

section
namespace AP3361.Knots23
open PrimeEnvelope

def K (b : ℕ) : ℕ :=
  let i := b - 0
  let word : ℕ := (bif Nat.blt i 1216 then (bif Nat.blt i 576 then (bif Nat.blt i 256 then (bif Nat.blt i 128 then (bif Nat.blt i 64 then 0x4f401b901675f84f401b801673024f401bb016700a4f401ba0166d114f401bd0166a164f401bb016671a4f401ba016641f4f401b901661254f401b80165e2c4f401b60165b334f401b6016583c4f401b401655454f401b2016524e4f401b10164f594f401b50164c614f401b301649684f401b7016466d4f401b601643724f401b501640784f401b30163d7e4f401b20163a864f401b1016378e4f401af01634974f401ae01631a14f401ad0162eac4f401b00162bb64f401af01628be4f401ae01625c74f401ac01622d04f401ac0161fdb4f401aa0161ce64f401ae01619f14f401ad01616f94f401b001614014f401ae01611064f401ad0160e0c4f401ac0160b134f401ab016081b4f401aa01605244f401a8016022d4f401a6015ff374f401a5015fc424f401a4015f94e4f401a8015f65a4f401a7015f3634f401ab015f06c4f401a9015ed724f401a8015ea794f401a6015e7804f401a5015e4894f401a3015e1924f401a7015de9c4f401a6015dba24f401a5015d8aa4f401a4015d5b24f401a7015d2ba4f401a5015cfbf4f401a5015ccc64f401a4015c9cd4f401a2015c6d44f401a1015c3dd4f4019f015c0e64f4019f015bdf14f4019d015bafc else 0x4f401dd01735154f401db01732174f401da0172f1a4f401d80172c1e4f401dc01729224f401db01726234f401d901723254f401d801720284f401d70171d2c4f401d60171a304f401d901717324f401d701714334f401d701711364f401d50170e394f401d40170b3d4f401d701708414f401d601705424f401d501702444f401d4016ff474f401d2016fc4a4f401d1016f94f4f401cf016f6544f401ce016f35a4f401d1016f05d4f401d0016ed604f401cf016ea644f401cd016e7694f401cc016e46f4f401d0016e1744f401cf016de774f401cd016db7a4f401cc016d87f4f401ca016d5844f401c9016d28a4f401cd016cf8e4f401cb016cc914f401ca016c9954f401ce016c69a4f401ca016c39b4f401cc016c09c4f401cd016bd9b4f401cc016ba9a4f401c9016b79a4f401ca016b4984f401ca016b1964f401cb016ae954f401ca016ab944f401c9016a8934f401c9016a5944f401c7016a2954f401c60169f974f401c40169c9a4f401c3016999e4f401c201696a34f401c101693a84f401bf01690ae4f401be0168db54f401bd0168abd4f401bc01687c64f401ba01684cf4f401bd01681d84f401bc0167edf4f401bb0167be64f401ba01678ef) else (bif Nat.blt i 192 then 0x4f401f0017f7684f401f1017f45a4f401f0017f14c4f401f1017ee404f401ed017eb324f401ed017e8224f401ee017e5144f401ee017e2064f401ee017def94f401ee017dbed4f401ef017d8e24f401ea017d5d44f401eb017d2c64f401eb017cfb94f401ec017ccad4f401eb017c9a14f401e9017c6954f401e8017c3864f401e9017c0794f401e9017bd6c4f401e9017ba604f401e6017b7544f401e5017b4454f401e6017b1384f401e7017ae2b4f401e7017ab1f4f401e7017a8134f401e7017a5094f401e7017a1ff4f401e80179ef74f401e40179bec4f401e401798e04f401e501795d64f401e501792cc4f401e60178fc34f401e50178cba4f401e601789b34f401e201786aa4f401e301783a04f401e201780964f401e30177d8e4f401e30177a864f401e3017777f4f401e401774794f401e401771744f401e40176e6f4f401e00176b684f401dd01768614f401dd01765564f401dd017624c4f401de0175f434f401de0175c3b4f401de01759334f401de017562c4f401de01753264f401df01750214f401df0174d1d4f401e00174a1a4f401e001747174f401e001744154f401e001741144f401e00173e134f401df0173b134f401de0173813 else 0x4f40207018bbe14f40208018b8ca4f40209018b5b44f40209018b29e4f40205018af854f40201018ac6b4f40201018a94f4f40202018a6344f40201018a3194f40202018a0004f402020189ce74f4020201899cf4f4020301896b94f4020301893a24f40203018908d4f402040188d794f402030188a654f4020401887534f4020501884414f4020501881304f402010187e1c4f402010187b084f4020101877f54f4020201874e34f4020201871d24f402020186ec14f402030186bb24f4020301868a34f401ff01865924f401fe01862804f401ff0185f704f402000185c604f4020001859514f4020001856434f4020001853354f4020101850294f402010184d1d4f402010184a124f401fd01847054f401fd01843f74f401fd01840ea4f401fe0183dde4f401fe0183ad34f401fa01837c54f401f701834b74f401f701831a54f401f80182e954f401f80182b854f401f801828764f401f401825674f401f401822554f401f50181f444f401f50181c344f401f501819244f401f201816164f401f101813034f401f20180ff24f401f20180ce24f401ee01809cf4f401ef01806bc4f401ef01803a94f401f001800984f401f0017fd874f401f0017fa77)) else (bif Nat.blt i 384 then (bif Nat.blt i 320 then 0x4f40226019802c4f402260197d104f4022701979f54f4022701976db4f4022301973bf4f4022301970a24f402230196d854f402230196a6a4f4022401967504f4022401964364f40224019611d4f402240195e054f402240195aee4f4022501957d84f4022501954c34f4022501951ae4f402260194e9b4f402260194b884f4022601948764f4022601945654f4022601942544f402270193f454f402260193c364f4022701939294f40227019361c4f4022801933104f4022801930054f402280192cfa4f4022801929f14f4022801926e84f4022401923dd4f4022501920d24f402250191dc74f402250191abd4f4022101917b44f4022101914a74f4021d01911994f4021e0190e8a4f4021e0190b7b4f4021f019086e4f4021f01905614f4021f01902554f4021f018ff494f4021f018fc3f4f4021f018f9354f4021c018f62c4f4021c018f3204f4021c018f0144f40218018ed094f40218018e9fb4f40215018e6ec4f40215018e3db4f40215018e0ca4f40212018ddba4f40211018daa64f40212018d7944f40212018d4834f40212018d1724f4020e018ce604f4020f018cb4d4f4020b018c8364f4020b018c5204f4020b018c20a4f4020c018bef6 else 0x4f4024e01a48444f4024a01a45294f4024601a420c4f4024601a3eec4f4024601a3bcd4f4024201a38ad4f3024601a356c4f3024401a324a8f3022201a2f294f4024301a2c2b4f4024401a290d4f3023e01a25cb4f3024201a22ab8f3021e01a1f894f4024001a1c8b8f3021b01a194a4f3024001a162a4f3023e01a13074f3023d01a0fe64f3024001a0cc34f3024401a099f4f3024201a06774f3024001a03504f3024401a00294f30242019fcff4f30241019f9d74f30240019f6af4f3023e019f3884f3023d019f0624f3023b019ed3c4f3023a019ea184f30238019e6f44f30237019e3d24f30239019e0af4f30238019dd8a4f30236019da654f30236019d7424f30234019d41f4f30233019d0fd8f3020f019cddb4f3022f019cabb4f30232019c7984f30231019c4754f3022f019c1538f3020d019be324f4022e019bb334f4022e019b8144f4022e019b4f64f4022e019b1d94f4022f019aebd4f4022f019aba24f4022f019a8874f40230019a56e4f4022c019a2534f4022b0199f364f4022c0199c1b4f4022c01999004f4022c01995e64f4022c01992cd4f402290198fb34f402290198c974f40229019897c4f4022901986624f402260198349) else (bif Nat.blt i 448 then 0x4f4027401b0e454f4027401b0b2b4f4027501b08134f4027101b04fb4f4027101b01e04f4027101afec54f4027101afbab4f4027101af8934f4027101af57b4f4027201af2644f4027201aef4e4f4026e01aec384f4026e01ae91f4f4026e01ae6074f4026e01ae2f04f4026e01adfd94f4026f01adcc44f4026b01ad9ac4f4026b01ad6944f4026b01ad37c4f4026b01ad0664f4026b01acd504f4026b01aca3b4f4026c01ac7274f4026c01ac4144f4026801ac0ff4f4026801abde94f4026801abad34f4026801ab7bf4f4026901ab4ac4f4026801ab1994f4026901aae884f4026901aab774f4026501aa8654f4026501aa5514f4026501aa23e4f4026501a9f2c4f4026101a9c194f4026201a99054f4026201a95f14f4025e01a92db4f4025a01a8fc34f4025a01a8ca94f4025a01a898f4f4025601a86744f4025301a83584f4025301a80384f4025301a7d194f4025301a79fa4f4025301a76dd4f4025301a73c04f4025401a70a54f4024f01a6d894f4025001a6a6b4f4025001a674d4f4025101a64314f4025101a61154f4025101a5dfa4f4025101a5ae04f4025101a57c64f4025101a54ae4f4024d01a51934f4024e01a4e784f4024d01a4b5d else (bif Nat.blt i 512 then 0x4f402ae01bd1e04f402af01bced94f402af01bcbd24f402af01bc8cc4f402af01bc5c74f402af01bc2c34f402af01bbfc04f402ab01bbcbb4f402ac01bb9b54f402ab01bb6af4f402ab01bb3ab4f402ab01bb0a74f402ac01bada54f402a801baaa14f402a701ba79b4f402a801ba4974f402a801ba1934f402a401b9e8d4f402a001b9b854f402a001b987b4f402a001b95714f402a001b92684f4029c01b8f5e4f4029c01b8c524f4029801b89484f4029801b86394f4029501b83294f4029501b80184f4029401b7d074f4029501b79f84f4029101b76e54f4029101b73d34f4028d01b70c04f4028d01b6dab4f4028e01b6a974f4028d01b67834f4028e01b64714f4028e01b615f4f4028e01b5e4e4f4028e01b5b3e4f4028e01b582f4f4028a01b551f4f4028a01b520d4f4028a01b4efc4f4028601b4be94f4028601b48d54f4028601b45c24f4028701b42b04f4028601b3f9e4f4028301b3c8c4f4028201b39774f4028301b36644f4027f01b334e4f4028001b30384f4027f01b2d224f4027f01b2a0e4f4027f01b26fa4f4027c01b23e54f4027b01b20ce4f4027c01b1db94f4027c01b1aa44f4027801b178d4f4027801b14764f4027401b115f else 0x4f402e101c937f4f402e001c90804f402e001c8d7e4f402df01c8a7c4f402db01c877b4f402dc01c84784f402dc01c81754f402dd01c7e734f402d801c7b6e4f402d801c78694f402d901c75654f402d801c72614f402d501c6f5f4f402d401c6c584f402d401c69534f402d401c664e4f402d501c634b4f402d501c60484f402d001c5d454f402d101c5a404f402cc01c57374f402cc01c542e4f402cd01c51274f402cd01c4e204f402cd01c4b1a4f402cd01c48154f402cc01c45104f402c901c420a4f402c801c3f024f402c901c3bfc4f402c901c38f74f402c901c35f24f402c901c32ee4f402c501c2fe84f402c101c2cdf4f402c101c29d54f402bd01c26cb4f402bd01c23be4f402bd01c20b24f402bd01c1da64f402bd01c1a9c4f402bd01c17924f402bd01c14894f402bd01c11814f402bd01c0e7a4f402be01c0b744f402bd01c086e4f402be01c056a4f402be01c02664f402be01bff634f402be01bfc614f402ba01bf95e4f402b601bf6584f402b601bf34f4f402b601bf0474f402b201bed3d4f402b201bea324f402b201be7284f402ae01be41f4f402ae01be1124f402af01bde074f402af01bdafc4f402af01bd7f24f402af01bd4e9)))) else (bif Nat.blt i 896 then (bif Nat.blt i 704 then (bif Nat.blt i 640 then 0x4f4030e01d53534f4031001d50534f4030f01d4d514f4030b01d4a504f4030c01d474d4f4030c01d444a4f4030c01d41474f4030c01d3e454f4030b01d3b434f4030a01d38424f4030901d35424f4030501d32434f4030801d2f444f4030701d2c424f4030601d29404f4030501d26404f4030501d23414f4030301d20424f4030101d1d444f4030001d1a474f402fe01d174b4f4030101d144e4f402ff01d114f4f402fe01d0e514f402fc01d0b544f402fa01d08574f402fd01d05584f402fd01d02594f402fa01cff5a4f402f901cfc5d4f402f701cf9604f402f501cf6644f402f801cf3684f402f701cf0694f402f601ced6c4f402f301cea6e4f402f201ce7724f402f101ce4774f402f401ce17a4f402f201cde7c4f402f001cdb7e4f402ef01cd8824f402ed01cd5864f402eb01cd28b4f402ea01ccf914f402ec01ccc954f402ee01cc9964f402ea01cc6964f402ec01cc3944f402ec01cc0914f402eb01cbd8f4f402e701cba8b4f402e801cb7874f402e801cb4834f402e801cb1804f402e801cae7e4f402e701cab7c4f402e601ca87a4f402e501ca57a4f402e401ca27a4f402e401c9f7c4f402e001c9c7e4f402e201c997f4f402e201c967f else 0x4f4033501e10374f4033801e0d474f4033701e0a544f4033501e07614f4033301e046f4f4033101e017e4f4033501dfe8a4f4033301dfb964f4033101df8a34f4033401df5ad4f4033201df2b74f4033101defc24f4032e01deccd4f4032d01de9da4f4032b01de6e74f4032a01de3f64f4032801de1054f4032601dde154f4032501ddb264f4032301dd8374f4032601dd5484f4032901dd2554f4032701dcf604f4032601dcc6c4f4032401dc9794f4032201dc6864f4032101dc3954f4031f01dc0a44f4031d01dbdb44f4031c01dbac54f4031e01db7d24f4032201db4dd4f4032001db1e74f4031e01daef24f4031d01dabfe4f4031b01da90b4f4031901da6184f4031801da3274f4031601da0364f4031401d9d464f4031701d9a564f4031501d97634f4031401d94714f4031701d91804f4031501d8e8b4f4031301d8b974f4031201d88a44f4031501d85ae4f4031301d82b84f4031201d7fc34f4031001d7ccf4f4030e01d79db4f4030d01d76e94f4031001d73f54f4030f01d71004f4030d01d6e0b4f4030b01d6b174f4030901d68244f4030801d65324f4030b01d623d4f4030e01d5f444f4030c01d5c4b4f4031001d59514f4031201d5653) else (bif Nat.blt i 768 then 0x4f5036801ec8cb4f5036301ec5f94f5036001ec3244f5035f01ec04b4f5035e01ebd724f5035f01eba9b4f5035e01eb7c44f5035f01eb4ef4f5035a01eb2194f5035a01eaf404f5035a01eac684f5035901ea9914f5035a01ea6bb4f5035501ea3e44f5035101ea1094f5035001e9e2c4f5034d01e9b4f4f4034b01e984c4f4034e01e956b4f4034c01e92874f4034a01e8fa44f4034901e8cc28f4032601e89e14f4034501e87014f4034801e841f4f4034701e813c4f4034501e7e5a4f4034801e7b764f4034701e78914f4034501e75ac4f4034301e72c84f4034201e6fe64f4034401e6d014f4034201e6a1b4f4034001e67364f4033f01e64524f4033d01e616f4f4033c01e5e8d4f4033a01e5bab4f4033d01e58c84f4033b01e55e34f4033a01e53004f4033801e501d4f4033701e4d3b4f4033901e4a574f4033c01e47704f4033a01e44874f4033501e419d4f4033301e3ebb4f4033101e3bd94f4033401e38f64f4033301e36124f4033101e332e4f4033401e30494f4033301e2d634f4033101e2a7d4f4032f01e27984f4033201e24b24f4033001e21ca4f4033301e1ee24f4033601e1bf64f4033501e19084f4033801e16194f4033701e1328 else (bif Nat.blt i 832 then 0x4f503ae01f7b164f503ad01f785a4f503ae01f759a4f503ae01f72db4f503a901f701c4f503ac01f6d5e4f503a801f6a9c4f503a401f67d64f503a401f650d4f503a401f62464f503a401f5f7f4f503a301f5cb94f503a301f59f44f503a301f572f4f5039f01f546c4f5039e01f51a44f5039f01f4ede4f5039e01f4c184f5039a01f49514f5039901f46884f5039901f43c04f5039501f40f74f5039501f3e2c4f5039001f3b5e4f5039001f38904f5039001f35c34f5039001f32f74f5038f01f302b4f5039001f2d614f5038f01f2a974f5038f01f27ce4f5038f01f25064f5038e01f223e4f5038f01f1f784f5038a01f1caf4f5038a01f19e64f5038a01f171d4f5038a01f14554f5038a01f118e4f5038901f0ec74f5038901f0c024f5038901f093d4f5038501f06794f5038401f03b14f5038401f00ea4f5038401efe244f5037f01efb5d4f5037f01ef8944f5037f01ef5cc4f5037f01ef3044f5037f01ef03e4f5037b01eed764f5037701eeaaa4f5037601ee7dc4f5037201ee50d4f5037101ee23c4f5037201edf6d4f5036d01edc9b4f5036901ed9c54f5036801ed6ee4f5036901ed4194f5036801ed1444f5036801ece704f5036801ecb9d else 0x4f603dc02026924f603db02024004f603d7020216d4f603d70201ed84f603d20201c404f603d102019a84f603cd02017104f603c902014744f603c802011d54f503c40200f134f503c70200c724f503c502009d04f503c8020072f4f503c502004894f503c402001e54f503c201fff424f503c001ffc9f4f503bf01ff9fd4f503bd01ff75c4f503c001ff4b74f503be01ff2134f503c101fef6e4f503c001fecc74f503c301fea1e4f503c001fe7734f503bf01fe4ca4f503c601fe21c4f503c501fdf6b4f503c301fdcbb4f503c601fda094f503c501fd7564f503c201fd4a34f503c001fd1f14f503bf01fcf404f503bd01fcc904f503bb01fc9e04f503ba01fc7324f503b801fc4844f503b601fc1d74f503b901fbf274f503bc01fbc734f503ba01fb9bf4f503b801fb70c4f503b601fb4594f503b501fb1a84f503b801faef54f503b601fac404f503b901fa9894f503b701fa6d14f503ba01fa41a4f503b801fa15f4f503b701f9ea64f503b601f9be94f503b401f99314f503b201f96794f503b101f93c34f503b301f91094f503b401f8e504f503b701f8b924f503b601f88d14f503b401f86104f503b301f83504f503b201f80924f503b101f7dd4))) else (bif Nat.blt i 1024 then (bif Nat.blt i 960 then 0x4f60425020c7cb4f60423020c5524f6042a020c2d64f60428020c0554f60426020bdd54f60422020bb534f60422020b8cc4f60425020b64b4f60423020b3c94f60422020b1484f60421020aec44f60421020ac414f6041f020a9be4f6041c020a73a4f6041b020a4b44f6041b020a2304f6041b0209fac4f6041a0209d294f604190209aa64f6041802098234f6041502095a24f60415020931d4f6041402090994f604140208e164f604120208b924f60410020890e4f6040f02086914f6040e02084154f6040b02081994f6040a0207f1e4f604080207ca44f604060207a2a4f6040702077ae4f6040a02075314f6040802072b04f6040702070314f604070206daf4f604060206b2c4f6040202068aa4f6040202066254f6040102063a04f60402020611d4f604010205e9a4f603fc0205c164f603fc02059904f603fb020570a4f603f702054824f603f202051f94f603f20204f6d4f603f10204ce14f603f20204a574f603f102047cd4f603f002045434f603ec02042ba4f603eb020402d4f603ec0203da24f603e70203b144f603e602038854f603e102035f64f603e202033654f603e202030d44f603e10202e434f603e10202bb44f603dc0202925 else 0x4f7046b02162d44f70466021608e4f704620215e444f704610215bf64f7045c02159a64f7045b02157554f7045b02155054f7045702152b34f7045602150604f704510214e0b4f704510214bb54f70448021495b4f7044702146fc8f60421021447a4f6044302142194f604420213fb84f604450213d564f604430213af14f60446021388d4f6044402136254f6044202133be4f6044002131584f604430212eee4f604460212c834f6044a0212a134f6044702127a14f6044602125314f6044402122c14f60446021204e4f604440211ddb4f604430211b694f6044102118f84f6043f02116874f6044202114154f6044002111a14f6043e0210f2e4f604390210cba4f604360210a4c4f6043902107dd4f6043c021056c4f6043a02102f84f6043802100854f60436020fe124f6043a020fb9c4f60437020f9264f60436020f6b14f60434020f43d4f60432020f1c94f60430020ef564f60433020ece14f60436020ea674f60434020e7ed4f60432020e5744f60431020e2fc4f60434020e0844f60432020de084f6042f020db8d4f6042e020d9134f6042c020d69a4f6042a020d4214f60428020d1a94f60426020cf324f60424020ccbc4f60428020ca45) else (bif Nat.blt i 1088 then 0x4f804a0021edc44f8049f021ebab4f8049a021e9904f80499021e7744f80499021e5594f80499021e3424f80498021e1284f80497021df0e4f80497021dcf64f80497021dade4f8049a021d8cd4f80496021d6ba4f80496021d4a44f80491021d28a4f8048f021d0704f8048b021ce544f8048a021cc374f8048a021ca1b4f80484021c7fb4f80484021c5dc4f70480021c3994f70483021c1774f70486021bf534f70484021bd2c4f70482021bb064f70480021b8e14f7047e021b6bc4f70481021b4974f7047f021b26f4f7047e021b0484f7047b021ae214f70479021abfb4f70478021a9d64f7047a021a7af4f7047d021a5834f70481021a3564f7047e021a1254f704810219ef54f704840219cc04f704830219a894f7048002198514f7047f021961b4f7047d02193e54f7047c02191aa4f7047a0218f764f704780218d424f7047b0218b0e4f7047902188d74f7047702186a14f70475021846b4f7047302182364f7047202180024f704750217dca4f704770217b904f7047602179554f70474021771a4f7047702174de4f7047502172a04f7047302170624f7046e0216e264f704710216be54f7047102169a14f70470021675e4f7046b021651a else (bif Nat.blt i 1152 then 0x4f804e50226cc14f804e70226ade4f804e502268fa4f804e402267174f804e202265344f804e5022634f4f804e202261684f804e60225f804f804e40225d964f804de0225bad4f804dc02259c94f804df02257e34f804dd02255fc4f804db02254154f804de022522b4f804e0022503e4f804df0224e504f804dd0224c634f804db0224a764f804d902248894f804dc022469a4f804df02244a84f804dd02242b54f804db02240c14f804de0223ecc4f804dc0223cd54f804da0223adf4f804dc02238e84f804e002236ec4f804de02234ef4f804dc02232f24f804da02230f64f804d80222efb4f804d60222d004f804d40222b064f804d2022290c4f804d002227134f804d2022251b4f804d4022231d4f804d0022211d4f804d20221f1c4f804cc0221d184f804cc0221b114f804c702219074f804c702216fd4f804c602214f34f804c502212ea4f804c402210e14f804bf0220ed54f804be0220cc94f804be0220abe4f804bd02208b34f804b802206a64f804b702204984f804b7022028b4f804b2022007d4f804b2021fe6d4f804b1021fc5d4f804ac021fa4c4f804ab021f8384f804a6021f6244f804a6021f40e4f804a1021f1f74f804a0021efdd else 0x4f90547022e0b64f90545022df044f90543022dd524f90546022db9f4f90545022d9ea4f90542022d8354f90540022d6814f90548022d4ca4f90545022d30e4f90547022d14c4f90547022cf894f90545022cdc54f90544022cc024f90542022ca3f4f9053e022c87b4f9053d022c6bf4f9053e022c5014f9053d022c3414f9053b022c1814f90537022bfbd4f90536022bdf64f90535022bc2f4f90530022ba654f9052a022b89a4f9052a022b6cc4f90529022b4ff4f90529022b3324f90523022b1644f90522022af944f9051d022adc04f9051c022abec4f90517022aa144f90517022a83d4f90516022a6664f90511022a4904f9050b022a2b34f90507022a0d54f805090229ed14f805070229cef8f804e20229b0d8f804e1022992c4f90503022976f4f9050702295974f9050602293bd4f9050602291e44f90505022900e4f905050228e364f905040228c5e4f905030228a874f9050702288b74f9050202286e44f904fd022850b4f904fd02283324f904fc02281594f904f60227f7e4f904f50227da24f904f40227bc64f904f302279eb4f904f302278114f904f202276374f904f2022745e4f904ec02272814f904eb02270a48f804c40226ea1))))) else (bif Nat.blt i 1856 then (bif Nat.blt i 1536 then (bif Nat.blt i 1344 then (bif Nat.blt i 1280 then 0x4fa059902344664fa059702342f84fa0595023418b4fa0593023401e4fa05910233eb24fa058f0233d464fa058d0233bdb4fa05950233a6c4fa059302338f94fa059902337804fa059b02336034fa059a02334834fa059802333044fa059702331814fa05950232ffe4fa05940232e7b4fa058e0232cf94fa058e0232b754fa059002329f44fa058f02328744fa058d02326f44fa058b02325744fa058502323f54fa058902322774fa058402320f44fa05840231f6f4fa05830231de94fa05800231c624fa05830231ae24fa057f02319624fa057c02317dd4fa057a02316554fa057a02314ce4fa057802313474fa057802311c14fa056f02310364fa056d0230ea74fa056c0230d194fa05680230b8b4fa056202309f64fa056102308604fa056002306cb4fa055b02305374fa055a023039e4fa055402302024fa055402300664fa0552022feca4fa0552022fd384fa054d022fb9b4fa054d022f9fd4f90546022f8394f90549022f6984f9054c022f4f44f9054a022f34e4f9054d022f1a54f9054b022effb4f9054e022ee4f4f9054c022eca14f90553022eaef4f90552022e93a4f90550022e7854f9054d022e5d04f9054b022e41c4f9054a022e269 else 0x4fc05fa02393934fc05fa023928c4fc05f8023917f4fc05f302390744fc05f20238f644fc05ec0238e504fc05e60238d3b4fc05e50238c234fc05e40238b0c4fc05e202389f44fc05dd02388dc4fc05d802387c04fb05d4023867d4fb05d6023855a4fb05d402384374fb05d202383144fb05d502381f04fb05d302380c94fb05d10237fa24fb05cf0237e7c4fb05cd0237d574fb05d00237c2e4fb05d30237b044fb05d002379d64fb05d302378a74fb05d202377764fb05d402376444fb05d3023750f4fb05d502373d84fb05d8023729d4fb05d502371604fb05d602370214fb05d10236edd4fb05d00236da14fb05cf0236c664fb05d00236b284fb05ce02369e94fb05ca02368ab4fb05ca02367654fb05c8023661e4fb05c302364d74fb05c1023638c4fb05c5023624b4fb05c402361064fb05bb0235fbd4fb05b90235e6f4fb05b90235d234fb05b90235bdd4fb05b70235a914fb05ae02359424fb05ad02357ee4fb05a702356984fb05a1023553f4fb059d02353e18fa0578023525d4fb059b02351214fa05950234f9d4fa05990234e3b4fa059b0234cd74fa059a0234b704fa05980234a094fa059602348a34fa0598023473a4fa059602345d0) else (bif Nat.blt i 1408 then 0x4fd0651023cc074fd064f023cb5c4fd064d023cab14fd0650023ca024fd0652023c94f4fd0651023c89c4fd064e023c7e94fd0656023c7324fd0654023c6764fd064f023c5b84fd0650023c4f14fd064a023c4264fd0645023c3584fd0643023c2874fd0641023c1b64fd0645023c0ef4fd0643023c0234fd063e023bf554fd063d023be864fd0637023bdb44fd0632023bcdf4fd0630023bc074fd062f023bb304fd0632023ba604fd062d023b98b4fd062c023b8b54fd0626023b7de4fd0620023b7018fc05f8023b5fe4fc061c023b51c4fc061b023b43a4fc0619023b3584fc0617023b2764fc0615023b18d4fc0613023b0ac4fc0616023afcb4fc0618023aee24fc0617023adf94fc0615023ad104fc0613023ac284fc0610023ab3f4fc0614023aa544fc0617023a9674fc0619023a8764fc0617023a7814fc0615023a68d4fc0613023a5994fc0616023a4a44fc0614023a3ac4fc0612023a2b54fc0613023a1b64fc0613023a0bb4fc06150239fbe4fc06130239ebf4fc06110239dc04fc06100239cc24fc060e0239bc44fc060a0239ac64fc060b02399c74fc060802398c54fc060302397bf4fc060202396b64fc060102395ad4fc05fb02394a0 else (bif Nat.blt i 1472 then 0x4ff06b4023ebc54ff06b2023eb6a4ff06ac023eb0c4ff06aa023eaad4ff06a9023ea4f4ff06a8023e9f14ff06b0023e9a24ff06b4023e9544ff06ae023e9014ff06ad023e8ad4ff06b0023e8604ff06ae023e8114ff06a8023e7c04ff069e023e7694ff069d023e70d4ff069b023e6b14ff0699023e6554ff0694023e5f84ff068e023e5984fe0693023e5144fe0695023e4af4fe0698023e4444fe0696023e3d74fe0694023e36a4fe0692023e2fd4fe0694023e28e4fe0693023e21e4fe0690023e1ad4fe0693023e13a4fe0696023e0c54fe0695023e0484fe0693023dfcf4fe0691023df574fe0691023dedc4fe0693023de5f4fe0691023ddde4fe0690023dd5e4fe068a023dcdd4fe068d023dc5d4fe0682023dbd64fe0681023db494fe0680023dabc4fe067e023da2f4fe067d023d9a34fe067a023d9164fe0675023d8894fe0673023d7f84fe066a023d7634fe0669023d6ca4fe0662023d62d4fe065c023d58e4fd065c023d4ca4fd065f023d4284fd0662023d37e4fd0660023d2d44fd065e023d22a4fd0660023d17d4fd065e023d0cf4fd065d023d0224fd065b023cf754fd0658023cec84fd065b023ce1b4fd0659023cd6a4fd0657023ccb9 else 0x5000721023f2295000724023f23d5000722023f2505000720023f264500071e023f2775000721023f2885000720023f293500071d023f2a25000725023f2ad5000723023f2b35000725023f2b75000724023f2b9500071d023f2ba5000719023f2c1500071e023f2c6500071d023f2c45000717023f2c25000717023f2bd5000716023f2b75000712023f2b1500070f023f2ae500070d023f2a3500070b023f2995000709023f28f5000708023f2855000701023f27750006ff023f26950006fa023f25950006f4023f24650006f2023f22f50006ec023f21750006ea023f1fc50006e9023f1e150006e3023f1c950006e1023f1a950006dc023f18a50006df023f17050006dd023f15150006db023f13250006da023f11450006d8023f0f550006db023f0dd50006da023f0c450006d4023f0a750006cd023f0894ff06c9023f0454ff06cc023f0234ff06cf023efff4ff06cd023efd84ff06cf023efb14ff06d3023ef844ff06d0023ef544ff06d3023ef244ff06d6023eeed4ff06d9023eeb44ff06d7023ee774ff06d4023ee3b4ff06d4023edf84ff06cf023edb34ff06c8023ed674ff06c8023ed1a4ff06c2023eccc4ff06bc023ec774ff06b6023ec20))) else (bif Nat.blt i 1664 then (bif Nat.blt i 1600 then 0x50207a0023dc36502079e023dcc3502079a023dd4e502079a023dddb5020798023de685020797023def15020795023df7e5020793023e00b5020791023e0985020798023e1215020793023e1a55020793023e2225020794023e2a15020792023e320502078d023e39f502078e023e41c502078c023e4975020785023e50e5020783023e5845020782023e6035020780023e679502077a023e6ec5020778023e75d5020772023e7cc5020771023e83e502076f023e8ab5020764023e911502075e023e974501075c023e9b0501075e023ea0d5010762023ea645010760023eaba501075c023eb0f5010760023eb64501075d023ebb5501075c023ec07501075a023ec595010759023eca9501075b023ecfa5010759023ed48501075c023ed925010759023edda501075c023ee1f501075a023ee635010757023eea85010759023eeeb5010755023ef295010755023ef695010750023efa9501074d023efe4501074b023f01b5010749023f0525010747023f0895010746023f0c1501073f023f0f65010735023f127501072f023f150501072d023f1755010727023f1975010725023f1b75010724023f1d8500071d023f1d35000721023f1f2500071f023f20e else 0x504080c023a880504080f023a999504080d023aab05040806023abc65040809023ace25040806023adf85040809023af0d5040807023b01f504080a023b1315040808023b23e5040802023b34b50407ff023b45c5040808023b5695040806023b6715040808023b7775040805023b87650407ff023b96c50407f8023ba5e50407f2023bb4c50407f0023bc3850407ee023bd2350407e8023be0c50407dd023beee50307de023bfa950307dc023c08650307df023c16250307dd023c23a50307df023c30d50307e2023c3df50307e5023c4ad50307e8023c57650307e8023c63750307e3023c6f850307e5023c7b750307df023c87250307d8023c92950307d6023c9db50307d3023ca8d50307d5023cb4850307d5023cc0150307d3023ccb850307cd023cd6d50307c7023ce1e50307c4023cecb50307be023cf7850307bc023d02150307bf023d0d250307bc023d17f50307bb023d22d50307b8023d2da50307bb023d39150307b5023d44050307b2023d4ed50307b1023d59b50307ab023d64b50307a8023d6f350307a6023d79c503079c023d8439020776023d8be5020797023d95e502079a023d9fa50207a1023da8e50207a4023db1d50207a2023dba9) else (bif Nat.blt i 1728 then 0x50708940235066507088d023520990608630235384506088a0235522506088d02356bc506088f0235851506088d02359e3506088b0235b7550608890235d0650608860235e9750608800236028506088302361bb50608860236348506088402364d45060886023665f506088402367e65060885023696b50608840236aed506087f0236c6e506087c0236df1506087a0236f71506087902370e9506087a0237265506087402373e1506086d0237555506086602376c450608640237831506085d023799d506085b0237b0550608580237c6c506085b0237dd950608580237f45506085102380ae506084702382115050847023834c505084b02384a7505084802385ff50508460238757505084402388af50508460238a0250508440238b5550508470238ca5505084a0238df350508430238f3b50508470239089505084502391d2505084702393185050846023945850508440239597505084102396d6505083b023980d50508390239942505083b0239a7e50508380239bb750508370239cf150508310239e2a50508320239f67505082c023a09c5050825023a1cc505081a023a2f95050818023a41f5050815023a544505080e023a66690407e5023a762 else (bif Nat.blt i 1792 then 0x50a091c022cef550a0919022d159509090d022d3945090915022d5f15090918022d8475090911022da99509090f022dcf25090912022df495090915022e19c5090912022e3ea5090915022e6365090913022e87f5090913022eac25090914022ed00509090d022ef35509090e022f173509090c022f3ac5090901022f5df50908f6022f80850908ee022fa2950808ea022fc2450808ee022fe3c50808eb023005650808e9023027050808ed023048950808ea023069d50808e402308b150808e10230ac950808e00230ce250808de0230efa50808e0023110f50808de023132250808e1023153150808e4023173e50808e4023194450808e20231b4650808e30231d4850808e10231f4650808de023214350808db023234050808d7023253d50808d0023273250808c5023292250808c20232b0a50808c00232cf350808b50232ed650708b2023309050708b5023326b50708b2023344450708b1023361e50708b302337f450708bb02339c350708be0233b8c50708b30233d4a50708b20233f1950708b002340e750708b202342b450708b0023447d50708b3023463e50708ad02347f550708b002349b150708a40234b68507089d0234d1650708960234ec0 else 0x50c09b5022205950c09b8022236a50c09b6022267750c09b9022297f50c09b60222c8550c09b40222f8850c09b2022328650c09ab022357c50c09a5022386d50c09a10223b6150c099e0223e4c50c099b022413750c0998022442650c098c022470c90b095f02249c650b098a0224ca650b09880224f8050b098b022525750b0989022552c50b0987022580050b09890225ad050b098c0225d9a50b098a022606350b0984022632c50b098702265f650b098602268bb50b097f0226b8050b09790226e4950b0972022711750b097002273eb50b097302276bb50b0971022798950b09740227c5550b09720227f1e50b097302281e550b097002284a350b0970022876550b09690228a2650b09660228ce750b09660228fa050b0967022925c50b0961022951b50b095e02297d550b09570229a8a50b094f0229d3550b09430229fdc50b093d022a27d50a0940022a4f750a0943022a78f50a0946022aa2250a0949022acaf50a0947022af3b50a094a022b1c250a0947022b44450a0945022b6c450a093e022b93a50a093b022bbab50a0934022be1a50a092d022c08650a0925022c2eb50a0922022c54c50a0925022c7b750a0926022ca2250a0924022cc8c)))) else (bif Nat.blt i 2176 then (bif Nat.blt i 1984 then (bif Nat.blt i 1920 then 0x50f0a49021405650f0a47021443050f0a45021480950f0a3b0214bdd5100a3c0214fe490f0a1402153a050f0a35021577f50f0a390215b5b50f0a3b0215f3250f0a3e021630250f0a3c02166d050f0a3a0216a9e50f0a3d0216e5f50f0a3c021722650f0a3502175ec50f0a3602179b650f0a370217d7a50f0a35021813a50f0a3202184f950f0a2d02188bc50f0a290218c7c50f0a29021903750f0a2102193eb50f0a19021979a50f0a110219b4350f0a050219ee550e0a06021a25f50e0a0a021a5fa50e0a07021a99050e0a0b021ad2350e0a0e021b0b050e0a10021b43950e0a0e021b7bb50e0a0c021bb3d50e0a0c021bebf50e0a05021c23c50e0a01021c5af50e09fa021c92050e09f7021cc8e50e09f4021d00050e09e8021d36590d09bb021d69f50d09e0021d9fe50d09e3021dd5850d09e6021e0af50d09e3021e40150d09e2021e75350d09e4021eaa350d09e2021edee50d09e4021f13550d09e5021f47550d09da021f7ad50d09d3021fada50d09d0021fe0650d09cc022013050d09ca022045b50d09c1022078050d09ba0220aa450d09b70220dc350d09b902210ef50d09b7022141290c098b022170c50c09af0221a2a50c09b30221d46 else 0x5130b060202d885130b0202032495130b00020370a5130afa0203bc95130af502040835130aed02045325130ae902049e15130ae60204e8e5130ae502053425130ae302057f45130ad70205c9f5130acf02061415120acc02065bb5120acf0206a575120acc0206eef5120acf02073865120acd02078185120ad50207ca35120ad602081245120ad2020859f5120acd0208a1a5120ac90208e8e5120abc02092fb5120ab402097649110a860209b9e9110a840209ffe5120a9d020a47f5110aab020a8bc5110aa4020ad115110aa2020b16c5110aa1020b5c75110aa2020ba1d5110aa2020be715110aa0020c2c45110aa3020c7135110aa6020cb5f5110aa7020cfa55110a9d020d3e25110a99020d8135110a91020dc415110a89020e0695110a85020e48e5110a7f020e8b65100a7a020ecaf9100a54020f0cc5100a77020f4ea5100a79020f9065100a78020fd1e5100a7602101355100a7802105495100a77021095a5100a790210d675100a7c02111705100a7a02115755100a7402119785100a740211d795100a68021216b5100a6002125565100a5a021293e5100a510212d2550f0a5002130df50f0a4e02134bc90f0a22021389890f0a1f0213c77) else (bif Nat.blt i 2048 then 0x5170b9d01ede775170b9d01ee41e5170b9b01ee9c85170b9b01eef725170b9c01ef5205170b8e01efac39160b6501f003c5160b8901f05da5160b8d01f0b765160b8f01f11085160b8d01f16935160b8a01f1c215160b9001f21ab5160b9201f27335160b8b01f2cb55160b8b01f32355160b8801f37b05160b8101f3d275160b8201f42a45160b7901f481f5160b7001f4d8d5160b6801f52f55160b5f01f58579150b3101f5d905150b5d01f62ef5150b6501f68475150b6701f6d935150b6601f72dc5150b6401f78215150b6001f7d5f5150b5a01f82985150b5f01f87dc5150b5a01f8d1f5150b5701f925e5150b5401f97965150b5001f9ccb5150b4301fa1fe5150b3a01fa7275150b3601fac4b5150b2d01fb16b5140b2c01fb6655140b2b01fbb7e5140b2901fc09a5140b2301fc5b25140b2601fcad05140b2301fcfe85140b2701fd4fd5140b2501fda0f5140b2801fdf1b5140b2601fe4265140b2501fe9265140b2501fee2a5140b2201ff32b5140b1b01ff8225140b1801ffd145140b15020020f5140b0c02006fd5140b040200be65140afb02010c95130af802015835130afb0201a605130afe0201f345130b0602024005130b0502028c6 else (bif Nat.blt i 2112 then 0x51b0c6b01d528f51b0c6201d594051b0c5d01d5fec51b0c5901d669c51b0c5001d6d4551b0c4701d73e651a0c4401d7a5f51a0c4401d80f951a0c4101d879451a0c3f01d8e2e51a0c3f01d94c151a0c4101d9b5351a0c3f01da1e451a0c3d01da87451a0c3f01daf0251a0c3f01db58351a0c3c01dbc0451a0c3801dc28151a0c3501dc90451a0c3101dcf7f51a0c2c01dd5f051a0c1f01ddc5d51a0c1701de2c251a0c1201de9285190c0f01def615190c1101df5bb5190c1101dfc085190c1001e025e5190c0e01e08b35190c1101e0f045190c1701e154e5190c1401e1b915190c0f01e21d15190c0e01e280e5190c0101e2e435190bfd01e34705190bf501e3a9f5190beb01e40c25180be401e46bb5180be801e4cd75180be501e52f05180bee01e59055180beb01e5f125180bed01e65175180be901e6b115180bdf01e70ff5180bda01e76ea5180bd301e7cd45180bca01e82b79170b9f01e886d5170bc201e8e4f5170bca01e942a5170bd101e99fc5170bcf01e9fc75170bcd01ea5915170bce01eab555170bcc01eb1105170bc501eb6c75170bc401ebc805170bc001ec2355170bb301ec7e45170bae01ecd8c5170ba901ed3335170ba101ed8d7 else 0x51f0d2201b81cf51f0d2201b89a251f0d2301b917451f0d2601b994251f0d2401ba10c51f0d2301ba8d551f0d1e01bb09751f0d1c01bb85b51f0d1c01bc01851f0d1201bc7ce51f0d0501bcf7951f0d0001bd71e91e0ccb01bde9651e0cf901be63551e0cfc01bedca51e0cf701bf55b51e0cf401bfcef51e0cfc01c047c51e0cf501c0bfe51e0cf301c137251e0cef01c1ae451e0cea01c225251e0ce501c29c451e0cdc01c312f51e0cd201c389351d0cce01c3fcc51d0cd001c472751d0cd401c4e7b51d0cd201c55cc51d0cd101c5d1651d0ccb01c646451d0cc901c6bb551d0ccf01c72ff51d0cca01c7a4151d0cc501c817c51d0cb701c88a851d0cb101c8fce51d0caa01c96f491c0c8001c9ded51c0ca301ca50b51c0ca701cac2251c0ca601cb33951c0ca801cba4c51c0ca201cc15751c0ca001cc86951c0ca301ccf7651c0ca501cd67951c0ca001cdd7c51c0ca101ce47e51c0c9c01ceb7d51c0c9901cf28051c0c9401cf98251c0c9001d008051c0c8d01d077c51c0c8301d0e6d51c0c7a01d155651c0c7101d1c3851b0c6901d22f151b0c6c01d29cc51b0c6d01d30a251b0c6e01d377551b0c6c01d3e4651b0c6f01d451551b0c6f01d4bda))) else (bif Nat.blt i 2304 then (bif Nat.blt i 2240 then 0x5250df001966b85250def0196fdc5240de601978d45240dea01981ed5240de90198b065240de6019941c5240df40199d2d5240dee019a6305240de7019af345240de3019b82c5240dd4019c1175240dcf019c9fa5230dc4019d2b25230dcc019db8d5230dc7019e4625230dc4019ed395230dc8019f6095230dc7019fed85230dc901a07a35230dc301a10675230dbd01a191c5230db301a21c55230da901a2a695220da001a32e15220da801a3b7d5220dab01a44105220dac01a4c9c5220dab01a551e5220da201a5d915220d9901a65fb5220d9301a6e629210d5d01a769a5220d8401a7f215210d7d01a875b5210d8a01a8fb55210d8401a98065210d8701aa0585210d8d01aa8a45210d8501ab0e65210d8201ab9265210d7f01ac15b5210d7501ac9885210d7401ad1b95210d6b01ad9ea5210d6101ae20d9200d3301aea065200d5a01af2235200d5801afa345200d5801b024c5200d5b01b0a605200d5901b12705200d5301b1a7e5200d4d01b228f5200d5001b2aa15200d4e01b32aa5200d5101b3ab65200d4b01b42b95200d4401b4ab45200d3a01b529e5200d3501b5a845200d3501b62725200d2f01b6a5991f0cf901b721091f0cf801b79f2 else 0x52a0ed9016f56952a0edc016fffb52a0ed70170a8452a0ed801714fe52a0ed20171f6f52a0ebe01729d75290eb8017340f5290ebb0173e685290ec401748b85290ec101752fe5290ebe0175d3b5290eb8017676b5290eae01771995290ea80177bc05290ea101785e45290e9301790085280e9b01799ff5280e9f017a4135280ea2017ae225280ea1017b8275280e9d017c2285280e9b017cc2c5280e8e017d6285280e88017e0125280e87017ea005280e86017f3f25280e7c017fddf5280e7101807c19270e4201811795270e6d0181b555270e6c01825285270e6f0182efb5270e7101838c45270e6e01842865270e6b0184c405270e6801855f85270e620185fae5270e5701869585270e4d01872fd5260e430187c755260e4b018860f5260e490188fa35260e4c01899345260e4c018a2bc5260e4c018ac405260e40018b5ba5260e43018bf445260e40018c8c85260e3b018d2455260e32018dbb85260e28018e5235260e22018ee885260e17018f7eb5250e1701901255250e1f0190a7d5250e1e01913c85250e180191d135250e1601926645250e1c0192fad5250e1701938ed5250e1001942255250e050194b525250df901954755250df60195d99) else (bif Nat.blt i 2368 then 0x5300fcc01424a05300fcd014309c5300fc30143c8a5300fae014486c52f0fad014542252f0fab0145fff52f0fa90146bd952f0fae01477ac52f0fa8014837c52f0fa60148f4e52f0faa0149b1852f0fa0014a6dc52f0f9f014b2ac52f0fa0014be7852f0f9f014ca3b52f0f99014d5f952f0f93014e1ae52f0f84014ed5a52f0f79014f8fa52f0f73015049d52e0f73015101452e0f760151bab52e0f79015273d52e0f7a01532c552e0f720153e4952e0f7101549c552e0f6e015553f52e0f5f01560ac52e0f580156c1052d0f4a015774752d0f5301582a252d0f520158df552d0f55015994652d0f58015a48d52d0f50015afc952d0f4f015baff52d0f40015c62d52d0f30015d14f92c0f04015dc4452c0f2a015e76352c0f33015f27852c0f2d015fd8852c0f31016089952c0f2d01613a152c0f2f0161ea252c0f25016299652c0f1a016348352c0f100163f6792b0eda0164a1e52b0f0e01654fc52b0f120165fcc52b0f120166a9652b0f0f016755752b0f0d016801952b0f090168ad952b0f03016959752b0f04016a05c52b0efc016ab1e52b0ef5016b5d352b0ee9016c07b52b0ee3016cb2152b0ed9016d5c352a0ed6016e03a52a0eda016ead6 else (bif Nat.blt i 2432 then 0x53710be010f14553610b0010febc53610b80110c5753610bd01119e753610bf011277253610b801134f253610b1011426753610ae0114fd9536109f0115d46935106a0116a7d535109301177dc5351097011853553510a0011928453510960119fc8535108d011ad015351081011ba28535107a011c7495351075011d46e5351070011e190535106a011eeae535106d011fbd8934103a01208d3534106001215f05341064012230d53410620123022534106a0123d2d53410660124a3053410600125730534104f012641f5341048012710153410410127de4533103e0128a9b5331046012976f5331040012a43b533103e012b10c5331043012bdd55331040012ca975331039012d7585331037012e4185331030012f0d15331020012fd8253310130130a225321014013169953210170132331532101d0132fc1532101c0133c46532101201348c3532100901355395320ffd013619e5310ff30136dd55310ff70137a2a5310ff601386825310ffa01392d55310ff80139f205310ff6013ab6a5310ff2013b7af5310fed013c3f35310fe0013d0255310fd4013dc489300fa4013e83f5300fce013f45f5300fd201400705300fcc0140c815300fd00141895 else 0x539113c00fa3a9539112100fb1d6539111800fbffa93810e600fcdf2538110900fdc0e538110900fea2a538110c00ff84153811100100649538110b0101454538110a01022605381101010306253810fa0103e5453810f20104c3b53810e70105a2953710e301067e053710ec01075b853710ef010838653710ec010914a53710e60109f0b53710e2010acd053710df010ba9053710d9010c84a53710cd010d5f553710c6010e3a1))))))
  decode (word >>> (56*(i &&& 63)))

private theorem check {s n : ℕ} (ok : fast 23 K s n = true) : Valid 23 K s n :=
  fast_ok (by decide) (by decide) (by decide) ok

private theorem v0_32 : Valid 23 K 0 32 := check (by decide +kernel)
private theorem v32_64 : Valid 23 K 32 32 := check (by decide +kernel)
private theorem v0_64 : Valid 23 K 0 64 := PrimeEnvelope.append v0_32 v32_64
private theorem v64_96 : Valid 23 K 64 32 := check (by decide +kernel)
private theorem v96_128 : Valid 23 K 96 32 := check (by decide +kernel)
private theorem v64_128 : Valid 23 K 64 64 := PrimeEnvelope.append v64_96 v96_128
private theorem v0_128 : Valid 23 K 0 128 := PrimeEnvelope.append v0_64 v64_128
private theorem v128_160 : Valid 23 K 128 32 := check (by decide +kernel)
private theorem v160_192 : Valid 23 K 160 32 := check (by decide +kernel)
private theorem v128_192 : Valid 23 K 128 64 := PrimeEnvelope.append v128_160 v160_192
private theorem v192_224 : Valid 23 K 192 32 := check (by decide +kernel)
private theorem v224_256 : Valid 23 K 224 32 := check (by decide +kernel)
private theorem v256_288 : Valid 23 K 256 32 := check (by decide +kernel)
private theorem v224_288 : Valid 23 K 224 64 := PrimeEnvelope.append v224_256 v256_288
private theorem v192_288 : Valid 23 K 192 96 := PrimeEnvelope.append v192_224 v224_288
private theorem v128_288 : Valid 23 K 128 160 := PrimeEnvelope.append v128_192 v192_288
private theorem v0_288 : Valid 23 K 0 288 := PrimeEnvelope.append v0_128 v128_288
private theorem v288_320 : Valid 23 K 288 32 := check (by decide +kernel)
private theorem v320_352 : Valid 23 K 320 32 := check (by decide +kernel)
private theorem v288_352 : Valid 23 K 288 64 := PrimeEnvelope.append v288_320 v320_352
private theorem v352_384 : Valid 23 K 352 32 := check (by decide +kernel)
private theorem v384_416 : Valid 23 K 384 32 := check (by decide +kernel)
private theorem v416_448 : Valid 23 K 416 32 := check (by decide +kernel)
private theorem v384_448 : Valid 23 K 384 64 := PrimeEnvelope.append v384_416 v416_448
private theorem v352_448 : Valid 23 K 352 96 := PrimeEnvelope.append v352_384 v384_448
private theorem v288_448 : Valid 23 K 288 160 := PrimeEnvelope.append v288_352 v352_448
private theorem v448_480 : Valid 23 K 448 32 := check (by decide +kernel)
private theorem v480_512 : Valid 23 K 480 32 := check (by decide +kernel)
private theorem v448_512 : Valid 23 K 448 64 := PrimeEnvelope.append v448_480 v480_512
private theorem v512_544 : Valid 23 K 512 32 := check (by decide +kernel)
private theorem v544_576 : Valid 23 K 544 32 := check (by decide +kernel)
private theorem v576_608 : Valid 23 K 576 32 := check (by decide +kernel)
private theorem v544_608 : Valid 23 K 544 64 := PrimeEnvelope.append v544_576 v576_608
private theorem v512_608 : Valid 23 K 512 96 := PrimeEnvelope.append v512_544 v544_608
private theorem v448_608 : Valid 23 K 448 160 := PrimeEnvelope.append v448_512 v512_608
private theorem v288_608 : Valid 23 K 288 320 := PrimeEnvelope.append v288_448 v448_608
private theorem v0_608 : Valid 23 K 0 608 := PrimeEnvelope.append v0_288 v288_608
private theorem v608_640 : Valid 23 K 608 32 := check (by decide +kernel)
private theorem v640_672 : Valid 23 K 640 32 := check (by decide +kernel)
private theorem v608_672 : Valid 23 K 608 64 := PrimeEnvelope.append v608_640 v640_672
private theorem v672_704 : Valid 23 K 672 32 := check (by decide +kernel)
private theorem v704_736 : Valid 23 K 704 32 := check (by decide +kernel)
private theorem v672_736 : Valid 23 K 672 64 := PrimeEnvelope.append v672_704 v704_736
private theorem v608_736 : Valid 23 K 608 128 := PrimeEnvelope.append v608_672 v672_736
private theorem v736_768 : Valid 23 K 736 32 := check (by decide +kernel)
private theorem v768_800 : Valid 23 K 768 32 := check (by decide +kernel)
private theorem v736_800 : Valid 23 K 736 64 := PrimeEnvelope.append v736_768 v768_800
private theorem v800_832 : Valid 23 K 800 32 := check (by decide +kernel)
private theorem v832_864 : Valid 23 K 832 32 := check (by decide +kernel)
private theorem v864_896 : Valid 23 K 864 32 := check (by decide +kernel)
private theorem v832_896 : Valid 23 K 832 64 := PrimeEnvelope.append v832_864 v864_896
private theorem v800_896 : Valid 23 K 800 96 := PrimeEnvelope.append v800_832 v832_896
private theorem v736_896 : Valid 23 K 736 160 := PrimeEnvelope.append v736_800 v800_896
private theorem v608_896 : Valid 23 K 608 288 := PrimeEnvelope.append v608_736 v736_896
private theorem v896_928 : Valid 23 K 896 32 := check (by decide +kernel)
private theorem v928_960 : Valid 23 K 928 32 := check (by decide +kernel)
private theorem v896_960 : Valid 23 K 896 64 := PrimeEnvelope.append v896_928 v928_960
private theorem v960_992 : Valid 23 K 960 32 := check (by decide +kernel)
private theorem v992_1024 : Valid 23 K 992 32 := check (by decide +kernel)
private theorem v1024_1056 : Valid 23 K 1024 32 := check (by decide +kernel)
private theorem v992_1056 : Valid 23 K 992 64 := PrimeEnvelope.append v992_1024 v1024_1056
private theorem v960_1056 : Valid 23 K 960 96 := PrimeEnvelope.append v960_992 v992_1056
private theorem v896_1056 : Valid 23 K 896 160 := PrimeEnvelope.append v896_960 v960_1056
private theorem v1056_1088 : Valid 23 K 1056 32 := check (by decide +kernel)
private theorem v1088_1120 : Valid 23 K 1088 32 := check (by decide +kernel)
private theorem v1056_1120 : Valid 23 K 1056 64 := PrimeEnvelope.append v1056_1088 v1088_1120
private theorem v1120_1152 : Valid 23 K 1120 32 := check (by decide +kernel)
private theorem v1152_1184 : Valid 23 K 1152 32 := check (by decide +kernel)
private theorem v1184_1216 : Valid 23 K 1184 32 := check (by decide +kernel)
private theorem v1152_1216 : Valid 23 K 1152 64 := PrimeEnvelope.append v1152_1184 v1184_1216
private theorem v1120_1216 : Valid 23 K 1120 96 := PrimeEnvelope.append v1120_1152 v1152_1216
private theorem v1056_1216 : Valid 23 K 1056 160 := PrimeEnvelope.append v1056_1120 v1120_1216
private theorem v896_1216 : Valid 23 K 896 320 := PrimeEnvelope.append v896_1056 v1056_1216
private theorem v608_1216 : Valid 23 K 608 608 := PrimeEnvelope.append v608_896 v896_1216
private theorem v0_1216 : Valid 23 K 0 1216 := PrimeEnvelope.append v0_608 v608_1216
private theorem v1216_1248 : Valid 23 K 1216 32 := check (by decide +kernel)
private theorem v1248_1280 : Valid 23 K 1248 32 := check (by decide +kernel)
private theorem v1216_1280 : Valid 23 K 1216 64 := PrimeEnvelope.append v1216_1248 v1248_1280
private theorem v1280_1312 : Valid 23 K 1280 32 := check (by decide +kernel)
private theorem v1312_1344 : Valid 23 K 1312 32 := check (by decide +kernel)
private theorem v1280_1344 : Valid 23 K 1280 64 := PrimeEnvelope.append v1280_1312 v1312_1344
private theorem v1216_1344 : Valid 23 K 1216 128 := PrimeEnvelope.append v1216_1280 v1280_1344
private theorem v1344_1376 : Valid 23 K 1344 32 := check (by decide +kernel)
private theorem v1376_1408 : Valid 23 K 1376 32 := check (by decide +kernel)
private theorem v1344_1408 : Valid 23 K 1344 64 := PrimeEnvelope.append v1344_1376 v1376_1408
private theorem v1408_1440 : Valid 23 K 1408 32 := check (by decide +kernel)
private theorem v1440_1472 : Valid 23 K 1440 32 := check (by decide +kernel)
private theorem v1472_1504 : Valid 23 K 1472 32 := check (by decide +kernel)
private theorem v1440_1504 : Valid 23 K 1440 64 := PrimeEnvelope.append v1440_1472 v1472_1504
private theorem v1408_1504 : Valid 23 K 1408 96 := PrimeEnvelope.append v1408_1440 v1440_1504
private theorem v1344_1504 : Valid 23 K 1344 160 := PrimeEnvelope.append v1344_1408 v1408_1504
private theorem v1216_1504 : Valid 23 K 1216 288 := PrimeEnvelope.append v1216_1344 v1344_1504
private theorem v1504_1536 : Valid 23 K 1504 32 := check (by decide +kernel)
private theorem v1536_1568 : Valid 23 K 1536 32 := check (by decide +kernel)
private theorem v1504_1568 : Valid 23 K 1504 64 := PrimeEnvelope.append v1504_1536 v1536_1568
private theorem v1568_1600 : Valid 23 K 1568 32 := check (by decide +kernel)
private theorem v1600_1632 : Valid 23 K 1600 32 := check (by decide +kernel)
private theorem v1632_1664 : Valid 23 K 1632 32 := check (by decide +kernel)
private theorem v1600_1664 : Valid 23 K 1600 64 := PrimeEnvelope.append v1600_1632 v1632_1664
private theorem v1568_1664 : Valid 23 K 1568 96 := PrimeEnvelope.append v1568_1600 v1600_1664
private theorem v1504_1664 : Valid 23 K 1504 160 := PrimeEnvelope.append v1504_1568 v1568_1664
private theorem v1664_1696 : Valid 23 K 1664 32 := check (by decide +kernel)
private theorem v1696_1728 : Valid 23 K 1696 32 := check (by decide +kernel)
private theorem v1664_1728 : Valid 23 K 1664 64 := PrimeEnvelope.append v1664_1696 v1696_1728
private theorem v1728_1760 : Valid 23 K 1728 32 := check (by decide +kernel)
private theorem v1760_1792 : Valid 23 K 1760 32 := check (by decide +kernel)
private theorem v1792_1824 : Valid 23 K 1792 32 := check (by decide +kernel)
private theorem v1760_1824 : Valid 23 K 1760 64 := PrimeEnvelope.append v1760_1792 v1792_1824
private theorem v1728_1824 : Valid 23 K 1728 96 := PrimeEnvelope.append v1728_1760 v1760_1824
private theorem v1664_1824 : Valid 23 K 1664 160 := PrimeEnvelope.append v1664_1728 v1728_1824
private theorem v1504_1824 : Valid 23 K 1504 320 := PrimeEnvelope.append v1504_1664 v1664_1824
private theorem v1216_1824 : Valid 23 K 1216 608 := PrimeEnvelope.append v1216_1504 v1504_1824
private theorem v1824_1856 : Valid 23 K 1824 32 := check (by decide +kernel)
private theorem v1856_1888 : Valid 23 K 1856 32 := check (by decide +kernel)
private theorem v1824_1888 : Valid 23 K 1824 64 := PrimeEnvelope.append v1824_1856 v1856_1888
private theorem v1888_1920 : Valid 23 K 1888 32 := check (by decide +kernel)
private theorem v1920_1952 : Valid 23 K 1920 32 := check (by decide +kernel)
private theorem v1952_1984 : Valid 23 K 1952 32 := check (by decide +kernel)
private theorem v1920_1984 : Valid 23 K 1920 64 := PrimeEnvelope.append v1920_1952 v1952_1984
private theorem v1888_1984 : Valid 23 K 1888 96 := PrimeEnvelope.append v1888_1920 v1920_1984
private theorem v1824_1984 : Valid 23 K 1824 160 := PrimeEnvelope.append v1824_1888 v1888_1984
private theorem v1984_2016 : Valid 23 K 1984 32 := check (by decide +kernel)
private theorem v2016_2048 : Valid 23 K 2016 32 := check (by decide +kernel)
private theorem v1984_2048 : Valid 23 K 1984 64 := PrimeEnvelope.append v1984_2016 v2016_2048
private theorem v2048_2080 : Valid 23 K 2048 32 := check (by decide +kernel)
private theorem v2080_2112 : Valid 23 K 2080 32 := check (by decide +kernel)
private theorem v2112_2144 : Valid 23 K 2112 32 := check (by decide +kernel)
private theorem v2080_2144 : Valid 23 K 2080 64 := PrimeEnvelope.append v2080_2112 v2112_2144
private theorem v2048_2144 : Valid 23 K 2048 96 := PrimeEnvelope.append v2048_2080 v2080_2144
private theorem v1984_2144 : Valid 23 K 1984 160 := PrimeEnvelope.append v1984_2048 v2048_2144
private theorem v1824_2144 : Valid 23 K 1824 320 := PrimeEnvelope.append v1824_1984 v1984_2144
private theorem v2144_2176 : Valid 23 K 2144 32 := check (by decide +kernel)
private theorem v2176_2208 : Valid 23 K 2176 32 := check (by decide +kernel)
private theorem v2144_2208 : Valid 23 K 2144 64 := PrimeEnvelope.append v2144_2176 v2176_2208
private theorem v2208_2240 : Valid 23 K 2208 32 := check (by decide +kernel)
private theorem v2240_2272 : Valid 23 K 2240 32 := check (by decide +kernel)
private theorem v2272_2304 : Valid 23 K 2272 32 := check (by decide +kernel)
private theorem v2240_2304 : Valid 23 K 2240 64 := PrimeEnvelope.append v2240_2272 v2272_2304
private theorem v2208_2304 : Valid 23 K 2208 96 := PrimeEnvelope.append v2208_2240 v2240_2304
private theorem v2144_2304 : Valid 23 K 2144 160 := PrimeEnvelope.append v2144_2208 v2208_2304
private theorem v2304_2336 : Valid 23 K 2304 32 := check (by decide +kernel)
private theorem v2336_2368 : Valid 23 K 2336 32 := check (by decide +kernel)
private theorem v2304_2368 : Valid 23 K 2304 64 := PrimeEnvelope.append v2304_2336 v2336_2368
private theorem v2368_2400 : Valid 23 K 2368 32 := check (by decide +kernel)
private theorem v2400_2432 : Valid 23 K 2400 32 := check (by decide +kernel)
private theorem v2432_2456 : Valid 23 K 2432 24 := check (by decide +kernel)
private theorem v2400_2456 : Valid 23 K 2400 56 := PrimeEnvelope.append v2400_2432 v2432_2456
private theorem v2368_2456 : Valid 23 K 2368 88 := PrimeEnvelope.append v2368_2400 v2400_2456
private theorem v2304_2456 : Valid 23 K 2304 152 := PrimeEnvelope.append v2304_2368 v2368_2456
private theorem v2144_2456 : Valid 23 K 2144 312 := PrimeEnvelope.append v2144_2304 v2304_2456
private theorem v1824_2456 : Valid 23 K 1824 632 := PrimeEnvelope.append v1824_2144 v2144_2456
private theorem v1216_2456 : Valid 23 K 1216 1240 := PrimeEnvelope.append v1216_1824 v1824_2456
theorem valid : Valid 23 K 0 2456 := PrimeEnvelope.append v0_1216 v1216_2456

end AP3361.Knots23
end

section
namespace AP3361.JoinedPrefix

open PrimePowerAP PrimePowerAP.WordOps
open PrimePowerAP.SignedRows (part positive negative)

theorem prefix_eq {w n : ℕ} (wl : 24 ≤ w) (neg : Bool) (x : Fin 7 → ℕ)
    (hx : ∀ m, ∃ f : ℕ → ℕ, x m = packed (4*w) n f ∧ total f n ≤ PrimeMoments.rowCap) :
    prefixW (4*w) n (SignedRows.part neg x) =
      SignedRows.part neg (fun m => prefixW (4*w) n (x m)) := by
  choose f hxw hcap using hx
  have wp : 0 < 4*w := by omega
  have large : 2^96 ≤ (2:ℕ)^(4*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have packed_part (g : Fin 7 → ℕ → ℕ) :
      part neg (fun m => packed (4*w) n (g m)) =
        packed (4*w) n (fun i => part neg (fun m => g m i)) := by
    cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false,
      ite_true, scale_pack, pack_add]
  have total_part (k : ℕ) :
      total (fun i => part neg (fun m => f m i)) k =
        part neg (fun m => total (f m) k) := by
    cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false,
      ite_true, total, Finset.sum_add_distrib, ← Finset.mul_sum]
  have small : total (fun i => part neg (fun m => f m i)) n < 2^(4*w)-1 := by
    rw [total_part]
    have h₀ := hcap 0
    have h₁ := hcap 1
    have h₂ := hcap 2
    have h₃ := hcap 3
    have h₄ := hcap 4
    have h₅ := hcap 5
    have h₆ := hcap 6
    cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false,
      ite_true, PrimeMoments.rowCap] at * <;> omega
  have row (m : Fin 7) :
      prefixW (4*w) n (x m) = packed (4*w) n (cumulative (f m)) := by
    rw [hxw]
    exact WordOps.prefix_eq wp _ _ ((hcap m).trans_lt (by unfold PrimeMoments.rowCap; omega))
  simp_rw [row]
  rw [funext hxw, packed_part, WordOps.prefix_eq wp _ _ small, packed_part]
  exact pack_congr _ _ (fun i _ => total_part (i+1))

end AP3361.JoinedPrefix

namespace AP3361.JoinedDelta

open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.MomentWords (stripe stripe_eq fast_ok)
open PrimePowerAP.SignedRows (part positive negative)

/-- Counts and the part of the first moment independent of the lane index.
    The window starts at its first coefficient, with absolute offset `o`. -/
def row (w n o x : ℕ) : ℕ × ℕ :=
  let get := fun r => stripe w n r x
  let c := get 0 + get 1 + get 2 + get 3
  (c, o*c + (get 1 + 2*get 2 + 3*get 3))

/-- Combine all rows of a given sign before multiplying by the lane index. -/
def delta (w d n : ℕ) (neg : Bool) (o x : Fin 7 → ℕ) : ℕ :=
  let p := fun m => row w n (o m) (x m)
  part neg (fun m => (p m).2) +
    4 * MomentWords.fast d (4*w) (part neg (fun m => (p m).1))

private theorem row_delta {w n : ℕ} (d o : ℕ) (f : ℕ → ℕ) (hf : Fits w (4*n) f) :
    NodeMoments.deltaWord w d n 0 o (packed w (4*n) f) =
      (row w n o (packed w (4*n) f)).2 +
        4 * MomentWords.fast d (4*w) (row w n o (packed w (4*n) f)).1 := by
  have cut0 : cut w (4*n) 0 (packed w (4*n) f) = packed w (4*n) f := by
    simpa only [Nat.zero_add] using cut_eq (s := 0) (len := 4*n) f hf (by omega)
  simp only [NodeMoments.deltaWord, cut0, row, sum_range_succ, range_zero, sum_empty,
    Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.one_mul]
  exact Nat.add_right_comm _ _ _

private theorem row_count {w n : ℕ} (hw : 0 < w) (o : ℕ) (f : ℕ → ℕ)
    (hf : Fits w (4*n) f) :
    (row w n o (packed w (4*n) f)).1 =
      packed (4*w) n (fun i => ∑ r ∈ range 4, f (4*i+r)) := by
  have h (r : ℕ) (hr : r ∈ range 4) :
      stripe w n r (packed w (4*n) f) = packed (4*w) n (fun i => f (4*i+r)) :=
    stripe_eq hw (mem_range.mp hr) f hf
  rw [← NodeMoments.pack_sum (range 4) (4*w) n (fun r i => f (4*i+r)),
    ← sum_congr rfl h]
  simp only [row, sum_range_succ, range_zero, sum_empty, Nat.zero_add]

private theorem part_pack (neg : Bool) (w n : ℕ) (f : Fin 7 → ℕ → ℕ) :
    part neg (fun m => packed w n (f m)) =
      packed w n (fun i => part neg (fun m => f m i)) := by
  cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false, ite_true,
    scale_pack, pack_add]

private theorem part_mul (neg : Bool) (k : ℕ) (f : Fin 7 → ℕ) :
    k * part neg f = part neg (fun m => k * f m) := by
  cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false, ite_true] <;>
    ring

private theorem part_add (neg : Bool) (b c : Fin 7 → ℕ) :
    part neg b + 4 * part neg c = part neg (fun m => b m + 4 * c m) := by
  cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false, ite_true] <;>
    ring

private theorem fast_part {w d n : ℕ} (hwl : 24 ≤ w) (hd : n ≤ 2^d) (neg : Bool)
    (f : Fin 7 → ℕ → ℕ) (small : ∀ m i, i < n → f m i ≤ 4*2^26) :
    MomentWords.fast d (4*w) (part neg (fun m => packed (4*w) n (f m))) =
      part neg (fun m => MomentWords.fast d (4*w) (packed (4*w) n (f m))) := by
  have hw : 0 < 4*w := by omega
  have large : 2^96 ≤ 2^(4*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have each (m : Fin 7) : Fits (4*w) n (f m) := by
    intro i hi
    exact (small m i hi).trans_lt ((by decide : 4*2^26 < 2^96).trans_le large)
  have joined : Fits (4*w) n (fun i => part neg (fun m => f m i)) := by
    intro i hi
    have h0 := small 0 i hi
    have h1 := small 1 i hi
    have h2 := small 2 i hi
    have h3 := small 3 i hi
    have h4 := small 4 i hi
    have h5 := small 5 i hi
    have h6 := small 6 i hi
    cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false, ite_true] <;>
      omega
  rw [part_pack, fast_ok hw hd _ joined]
  simp_rw [fun m => fast_ok hw hd (f m) (each m)]
  rw [part_pack]
  exact pack_congr _ _ fun i _ => part_mul neg i (fun m => f m i)

theorem delta_eq {w d n : ℕ} (neg : Bool) (o x : Fin 7 → ℕ)
    (hwl : 24 ≤ w) (hwh : w ≤ 26) (hd : n ≤ 2^d)
    (hx : ∀ m, ∃ f : ℕ → ℕ, Fits w (4*n) f ∧ x m = packed w (4*n) f) :
    delta w d n neg o x =
      SignedRows.part neg (fun m => NodeMoments.deltaWord w d n 0 (o m) (x m)) := by
  choose f fit eq using hx
  let p := fun m => row w n (o m) (x m)
  let F := fun (m : Fin 7) (i : ℕ) => ∑ r ∈ range 4, f m (4*i+r)
  have c (m : Fin 7) : (p m).1 = packed (4*w) n (F m) := by
    dsimp only [p]
    rw [eq m]
    exact row_count (by omega) (o m) (f m) (fit m)
  have small (m : Fin 7) (i : ℕ) (hi : i < n) : F m i ≤ 4*2^26 := by
    have each (r : ℕ) (hr : r < 4) : f m (4*i+r) ≤ 2^26 :=
      (fit m _ (by omega)).le.trans (Nat.pow_le_pow_right (by decide) hwh)
    exact total_cap (n := 4) each
  have e (m : Fin 7) : NodeMoments.deltaWord w d n 0 (o m) (x m) =
      (p m).2 + 4 * MomentWords.fast d (4*w) (p m).1 := by
    dsimp only [p]
    rw [eq m]
    exact row_delta d (o m) (f m) (fit m)
  change part neg (fun m => (p m).2) +
    4 * MomentWords.fast d (4*w) (part neg (fun m => (p m).1)) = _
  simp_rw [e, c]
  rw [fast_part hwl hd neg F small]
  exact part_add neg _ _

end AP3361.JoinedDelta

namespace AP3361.JoinedRows

open PrimeGeometry PrimeMoments PrimeMomentCache
open PrimeLayers (width)
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.NodeMoments (deltaWord inc)
open PrimePowerAP.SignedRows (part positive negative)
open private PrimePowerAP.NodeMoments.delta_eq PrimePowerAP.NodeMoments.sum_inc from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

/- A slice of 4n counts supplies the n consecutive increments after the
   initial moment. The bound on their sum follows by telescoping. -/
private theorem increments {q a k w n d s : ℕ} {x : ℕ → ℕ}
    (wl : 24 ≤ w) (wh : w ≤ 26) (hk : k ≤ 7) (u : Bool)
    (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d) (src : Segments q a k w x) :
    ∃ g : ℕ → ℕ, deltaWord w d n 0 (origin q k u + first q k s u)
        (window w (first q k s u) (4*n) x) = packed (4*w) n g ∧
      total g n ≤ rowCap := by
  let i := first q k s u
  let o := origin q k u
  let f := counts q a k
  have fit := src.fit
  have lim : i + 4*n ≤ span q k := fits_page hk u hp
  obtain ⟨_, cap, ol⟩ := sizes q hk u
  have slice := (src.window_ok _ _ (window_size hp) lim).eq
  rw [← cut_eq _ fit lim] at slice
  refine ⟨inc i o f, ?_, ?_⟩
  · rw [slice, ← PrimePowerAP.NodeMoments.delta_eq wl wh lim hd f fit (offset := o)]
    have twice : cut w (4*n) 0 (cut w (4*n) i (packed w (span q k) f)) =
        cut w (4*n) i (packed w (span q k) f) := by
      simp only [cut, Nat.mul_zero, Nat.shiftRight_zero, Nat.and_assoc, Nat.and_self]
    simp only [deltaWord, twice, Nat.add_zero, i, o, f]
  · have bound := moment_bound wh f fit ol lim cap
    exact (Nat.le_add_left _ _).trans ((PrimePowerAP.NodeMoments.sum_inc f i o n).le.trans bound)

private theorem distribute (w n : ℕ) (neg : Bool) (h y : Fin 7 → ℕ) :
    ones (4*w) (n+1) * part neg h + (part neg y <<< (4*w)) =
      part neg (fun m => ones (4*w) (n+1) * h m + (y m <<< (4*w))) := by
  cases neg <;> simp only [part, positive, negative, Bool.false_eq_true, ite_false,
    ite_true, Nat.shiftLeft_eq] <;> ring

def group (q w s n d : ℕ) (x : Fin 7 → ℕ → ℕ) (z : Fin 7 → Bool → ℕ) (u neg : Bool) :=
  let v := u.xor neg
  let i := fun m : Fin 7 => first q (m.val+1) s v
  let o := fun m : Fin 7 => origin q (m.val+1) v + i m
  let t := fun m : Fin 7 => window w (i m) (4*n) (x m)
  ones (4*w) (n+1) * part neg (fun m => z m v) +
    (prefixW (4*w) n (JoinedDelta.delta w d n neg o t) <<< (4*w))

theorem group_eq {q a w s n d : ℕ} {x : Fin 7 → ℕ → ℕ} (z : Fin 7 → Bool → ℕ)
    (wl : 24 ≤ w) (wh : w ≤ 26) (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d)
    (src : BlockSource q a w x) (u neg : Bool) :
    group q w s n d x z u neg = combine (blockStreams q w s n d x z) u neg := by
  let v := u.xor neg
  let i := fun m : Fin 7 => first q (m.val+1) s v
  let o := fun m : Fin 7 => origin q (m.val+1) v + i m
  let t := fun m : Fin 7 => window w (i m) (4*n) (x m)
  have packedT (m : Fin 7) : ∃ f : ℕ → ℕ, Fits w (4*n) f ∧ t m = packed w (4*n) f := by
    have hk : m.val+1 ≤ 7 := by omega
    have slice := (src m).window_ok _ _ (window_size hp) (fits_page hk v hp)
    exact ⟨_, slice.fit, slice.eq⟩
  have good (m : Fin 7) := increments wl wh (show m.val+1 ≤ 7 by omega) v hp hd (src m)
  change ones (4*w) (n+1) * part neg (fun m => z m v) +
    (prefixW (4*w) n (JoinedDelta.delta w d n neg o t) <<< (4*w)) = _
  rw [JoinedDelta.delta_eq neg o t wl wh hd packedT,
    JoinedPrefix.prefix_eq wl neg _ good, distribute]
  rfl

def signedPage {q a s : ℕ} (f : Family q a) (z : Cursor q a s) (n d : ℕ) (u : Bool) :=
  let sums := group q (width q) s n d f.data z.data u
  ones (4 * width q) (n+1) * bias + sums false - sums true

theorem signedPage_eq {q a s n d : ℕ} (f : Family q a) (z : Cursor q a s)
    (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d) (u : Bool) :
    signedPage f z n d u = biased (width q) n (f.run z hp hd).data u := by
  obtain ⟨wl,wh⟩ := width_ok q
  unfold signedPage
  simp only [group_eq z.data wl wh hp hd f.correct]
  rfl

def lower {q a : ℕ} (f : Family q a) (n d lo : ℕ) :=
  CellPages.pageTest (4*width q) n lo
    (cut (4*width q) n 0 (signedPage f (f.start (s := 0) (Nat.zero_le _)) n d false))

def upper {q a : ℕ} (f : Family q a) (n d hi : ℕ) :=
  CellPages.pageTest (4*width q) n
    (cut (4*width q) n 1 (signedPage f (f.start (s := 0) (Nat.zero_le _)) n d true)) hi

theorem both {q a n d lo hi : ℕ} (f : Family q a)
    (hp : 0+n ≤ cellCount q) (hd : n ≤ 2^d)
    (hl : lower f n d lo = true) (hu : upper f n d hi = true) :
    PrimeTerminal.cachedTest (b := 0) lo hi
      (f.run (f.start (s := 0) (Nat.zero_le _)) hp hd) = true := by
  unfold lower at hl
  unfold upper at hu
  rw [signedPage_eq _ _ hp hd] at hl hu
  exact Bool.and_eq_true_iff.mpr ⟨hl,hu⟩

end AP3361.JoinedRows
end

section
namespace AP3361.GroupedPage

open PrimeGeometry PrimeMoments PrimeMomentCache
open PrimeLayers (width)
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps

/-- The two signed parts at the lower and upper boundaries of a page. -/
structure Header (q a s : ℕ) where
  data : Bool → Bool → ℕ
  valid : ∀ u neg, data u neg = amount q a s u neg

private theorem cursor_amount {q a s : ℕ} (z : Cursor q a s) (u neg : Bool) :
    combine z.data u neg = amount q a s u neg := by
  unfold combine amount
  exact congrArg (SignedRows.part neg) (funext fun m => z.correct m (u.xor neg))

def initial {q a : ℕ} (f : Family q a) : Header q a 0 :=
  let z := f.start (s := 0) (Nat.zero_le _)
  ⟨combine z.data, cursor_amount z⟩

def group {q a s : ℕ} (f : Family q a) (h : Header q a s) (n d : ℕ) (u neg : Bool) : ℕ :=
  let w := width q
  let v := u.xor neg
  let i := fun m : Fin 7 => first q (m.val+1) s v
  let o := fun m : Fin 7 => origin q (m.val+1) v + i m
  let t := fun m : Fin 7 => window w (i m) (4*n) (f.data m)
  ones (4*w) (n+1) * h.data u neg +
    (prefixW (4*w) n (JoinedDelta.delta w d n neg o t) <<< (4*w))

theorem group_eq {q a s n d : ℕ} (f : Family q a) (h : Header q a s)
    (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d) (u neg : Bool) :
    group f h n d u neg =
      combine (f.run (f.start (s := s) (by omega)) hp hd).data u neg := by
  let z := f.start (s := s) (by omega)
  unfold group
  rw [h.valid, ← cursor_amount z]
  exact JoinedRows.group_eq z.data (width_ok q).1 (width_ok q).2 hp hd f.correct u neg

theorem lane_eq {q a s n d : ℕ} (f : Family q a) (h : Header q a s)
    (hp : s+n ≤ cellCount q) (hd : n ≤ 2^d) (u neg : Bool) :
    lane (4*width q) n (group f h n d u neg) = amount q a (s+n) u neg := by
  let r := f.run (f.start (s := s) (by omega)) hp hd
  have wl := (width_ok q).1
  have big : bias ≤ 2^(4*width q) :=
    (by decide : bias ≤ 2^96).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [group_eq f h hp hd, combine_eq]
  exact lane_word (4*width q) (n+1) (fun i => amount q a (s+i) u neg)
    (fun i hi => (amount_lt r u neg (show i ≤ n by omega)).trans_le big) (Nat.lt_succ_self n)

end AP3361.GroupedPage

namespace AP3361.GroupedGate

open PrimeCyclic PrimeGeometry PrimeMoments PrimeMomentCache PrimeTerminal GroupedPage
open PrimeLayers (width)
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def ofCursor {q a s : ℕ} (z : Cursor q a s) : Header q a s where
  data := combine z.data
  valid u neg := by
    unfold combine amount
    exact congrArg (SignedRows.part neg) (funext fun m => z.correct m (u.xor neg))

def side {q a s : ℕ} (f : Family q a) (h : Header q a s) (n d bound : ℕ) (u : Bool) :=
  let pos := group f h n d u false
  let neg := group f h n d u true
  let w := 4 * width q
  let v := ones w (n+1) * bias + pos - neg
  let ok := if u then CellPages.pageTest w n (cut w n 1 v) bound
            else CellPages.pageTest w n bound (cut w n 0 v)
  (ok, lane w n pos, lane w n neg)

theorem finishPage {q a b n d count : ℕ} {K : ℕ → ℕ} (hq : Allowed q)
    (valid : PrimeEnvelope.Valid q K 0 count) (f : Family q a) (h : Header q a (64*b))
    (hc : 64*b+n ≤ 64*count) (hp : 64*b+n ≤ cellCount q) (hn : n ≤ 64*2^15)
    (hd : n ≤ 2^d) (lo : Threshold q b n K false) (hi : Threshold q b n K true)
    (hl : (side f h n d lo.val false).1 = true)
    (hu : (side f h n d hi.val true).1 = true) : Interval q a (64*b) n := by
  refine certify_cached (b := b) hq valid (f.run (f.start (s := 64*b) (by omega)) hp hd)
    hc hp hn lo hi ?_
  unfold side at hl hu
  simp only [group_eq f h hp hd] at hl hu
  exact Bool.and_eq_true_iff.mpr ⟨hl,hu⟩

structure Step (q a s n : ℕ) where
  next : Header q a (s+n)
  checked : Interval q a s n

def step {q a b n d count : ℕ} {K : ℕ → ℕ} (hq : Allowed q)
    (valid : PrimeEnvelope.Valid q K 0 count) (f : Family q a) (h : Header q a (64*b))
    (hc : 64*b+n ≤ 64*count) (hp : 64*b+n ≤ cellCount q) (hn : n ≤ 64*2^15)
    (hd : n ≤ 2^d) (lo : Threshold q b n K false) (hi : Threshold q b n K true)
    (l₀ l₁ u₀ u₁ : ℕ)
    (hl : side f h n d lo.val false = (true, l₀, l₁))
    (hu : side f h n d hi.val true = (true, u₀, u₁)) : Step q a (64*b) n where
  next := {
    data := fun u neg => if u then (if neg then u₁ else u₀) else (if neg then l₁ else l₀)
    valid := by
      intro u neg
      cases u <;> cases neg
      · exact (congrArg (fun t => t.2.1) hl).symm.trans (lane_eq f h hp hd false false)
      · exact (congrArg (fun t => t.2.2) hl).symm.trans (lane_eq f h hp hd false true)
      · exact (congrArg (fun t => t.2.1) hu).symm.trans (lane_eq f h hp hd true false)
      · exact (congrArg (fun t => t.2.2) hu).symm.trans (lane_eq f h hp hd true true)
  }
  checked := finishPage hq valid f h hc hp hn hd lo hi (congrArg Prod.fst hl) (congrArg Prod.fst hu)

end AP3361.GroupedGate
end
