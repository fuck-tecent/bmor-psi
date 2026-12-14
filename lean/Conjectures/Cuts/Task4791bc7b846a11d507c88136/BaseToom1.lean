import Mathlib

namespace Cyclo43
namespace Words
open Finset
def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b ^ i
theorem split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b ^ n) b]
    omega
private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b)
    (val : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) :
    (word b n f / b ^ i) % b = f i := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound b i f hb (fun j hj => val j (by omega))
  have v := val i hi
  have bp : 0 < b ^ i := Nat.pow_pos hb
  rw [eq, split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, split]
  simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one, pow_one,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]
def lane (w i x : ℕ) : ℕ := (x >>> (w * i)) % (2 ^ w)
theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi
theorem lane_shift_mask {w k s i x mask : ℕ} (hs : k + s ≤ w) (hm : lane w i mask = 2 ^ k - 1) :
    lane w i ((x >>> s) &&& mask) = ((lane w i x) >>> s) % (2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bit := congrArg (fun z : ℕ => z.testBit j) hm
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at bit
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : j < k
  · have jw : j < w := by omega
    have jsw : s + j < w := by omega
    simp [hj, jw, jsw] at bit ⊢
    rw [bit]
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  · by_cases jw : j < w
    · simp [hj, jw] at bit ⊢
      simp [bit]
    · simp [hj, jw]
abbrev packed (w n : ℕ) (f : ℕ → ℕ) : ℕ := word (2 ^ w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i < 2 ^ w
def ones (w n : ℕ) : ℕ := ((1 <<< (w * n)) - 1) / ((1 <<< w) - 1)
def mask (w n k : ℕ) : ℕ := ones w n * ((1 <<< k) - 1)
def slice (w n s k x : ℕ) : ℕ := (x >>> s) &&& mask w n k
theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i * a) := by
  simp only [packed, word, Finset.sum_mul, mul_right_comm (f _) _ a]
theorem scale_pack (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    a * packed w n f = packed w n (fun i => a * f i) := by
  rw [Nat.mul_comm, pack_scale]; simp only [Nat.mul_comm]
theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i + g i) := by
  simp [packed, word, add_mul, Finset.sum_add_distrib]
theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]
theorem pack_congr (w n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : packed w n f = packed w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1) * (2 ^ w - 1) = (2 ^ w) ^ j - 1 := by
    induction j with
    | zero => simp [packed, word]
    | succ j ih =>
      change (∑ i ∈ range (j + 1), 1 * (2 ^ w) ^ i) * (2 ^ w - 1) = _
      rw [sum_range_succ, Nat.add_mul, one_mul]
      change packed w j (fun _ => 1) * (2 ^ w - 1) + _ = _
      rw [ih, pow_succ, Nat.mul_sub, Nat.mul_one]
      have h : 0 < (2 ^ w) ^ j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2 ^ w) ^ j) (Nat.two_pow_pos w)
      omega
  rw [ones, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← step, Nat.mul_div_cancel _ pos]
theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n * v = packed w n (fun _ => v) := by
  rw [ones_eq w n wp, pack_scale]; simp only [one_mul]
theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k = packed w n (fun _ => 2 ^ k - 1) := by
  rw [mask, Nat.one_shiftLeft, constant_eq _ _ _ wp]
theorem packed_lt (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2 ^ (w * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit
theorem extWord {w n x : ℕ} {f : ℕ → ℕ} (wp : 0 < w) (whole : x < (2 ^ w) ^ n)
    (fit : Fits w n f) (he : ∀ i < n, lane w i x = f i) : x = packed w n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live : j / w < n
  · have bit := congrArg (fun z : ℕ => z.testBit (j % w)) ((he _ live).trans (lane_word w n f fit live).symm)
    have hb : j % w < w := Nat.mod_lt _ wp
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true, Bool.true_and,
      Nat.div_add_mod] using bit
  · have jb : w * n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_not_lt live)
    have cap : (2 ^ w) ^ n ≤ 2 ^ j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap),
      Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le cap)]
theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (hks : k + s ≤ w) :
    slice w n s k (packed w n f) = packed w n (fun i => ((f i) >>> s) % (2 ^ k)) := by
  have subrad : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have mf (i : ℕ) (_ : i < n) : 2 ^ k - 1 < 2 ^ w := by have := Nat.two_pow_pos k; omega
  apply extWord wp
  · unfold slice
    exact Nat.lt_of_le_of_lt Nat.and_le_right
      (by rw [mask_eq _ _ _ wp]; exact word_bound _ _ _ (Nat.two_pow_pos w) mf)
  · intro i _; exact (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le subrad
  · intro i hi
    rw [slice, lane_shift_mask hks (by rw [mask_eq _ _ _ wp]; exact lane_word w n _ mf hi),
      lane_word w n _ fit hi]
theorem low_lanes (w m x : ℕ) (wp : 0 < w) :
    x % (1 <<< (w * m)) = packed w m (fun t => lane w t x) := by
  apply extWord wp
  · rw [Nat.one_shiftLeft, ← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro i hi
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.one_shiftLeft]
    by_cases hj : j < w
    · have hb : w * i + j < w * m := by
        have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at this; omega
      simp [hj, hb]
    · simp [hj]
theorem lane_shr (w t c x : ℕ) : lane w t (x >>> (w * c)) = lane w (t + c) x := by
  simp only [lane, ← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]
theorem lane_shl (w a j value : ℕ) (hw : 0 < w) :
    lane w j (value <<< (w * a)) = if a ≤ j then lane w (j - a) value else 0 := by
  split <;> rename_i h
  · have addr : w * j = w * a + w * (j - a) := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
    simp only [lane, addr, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
  · apply Nat.eq_of_testBit_eq
    intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases live : b < w
    · have hstep := Nat.mul_le_mul_left w (Nat.lt_of_not_ge h)
      have below : ¬ w * a ≤ w * j + b := by rw [Nat.mul_succ] at hstep; omega
      simp [live, below]
    · simp [live]
theorem lane_packed (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (t : ℕ) :
    lane w t (packed w n f) = if t < n then f t else 0 := by
  split <;> rename_i h
  · exact lane_word w n f fit h
  · have big : packed w n f < 2 ^ (w * t) :=
      (packed_lt w n f fit).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))
    simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt big, Nat.zero_mod]
theorem padded (w n l : ℕ) (f : ℕ → ℕ) (hn : n ≤ l) :
    packed w l (fun i => if i < n then f i else 0) = packed w n f := by
  let z := fun i => if i < n then f i else 0
  have low : packed w n z = packed w n f := by
    apply sum_congr rfl; intro i hi; simp only [z, mem_range.mp hi, ite_true]
  have high : packed w (l - n) (fun j => z (n + j)) = 0 := by
    apply sum_eq_zero; intro j _; simp only [z, show ¬ n + j < n by omega, ite_false, zero_mul]
  change word (2 ^ w) n z = _ at low
  change word (2 ^ w) (l - n) (fun j => z (n + j)) = 0 at high
  calc
    packed w l z = packed w (n + (l - n)) z := congrArg (fun k => packed w k z) (by omega)
    _ = _ := (Words.split _ _ _ _).trans (by rw [low, high, Nat.mul_zero, Nat.add_zero])
theorem pairs (w m : ℕ) (f : ℕ → ℕ) :
    packed w (2 * m) f = packed (2 * w) m (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) := by
  induction m with
  | zero => simp [packed, word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed, word, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2 ^ w) ^ (2 * m) = (2 ^ (2 * w)) ^ m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ, sq]; ring
theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2 ^ h) (hy : y < 2 ^ h) :
    x + y * 2 ^ w < 2 ^ (2 * w) := by
  have he : 2 ^ h ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul, pow_add]; omega
theorem read_pair {h w x y : ℕ} (hw : h ≤ w) (hx : x < 2 ^ h) (hy : y < 2 ^ h) :
    ((x + y * 2 ^ w) >>> 0) % (2 ^ h) = x ∧ ((x + y * 2 ^ w) >>> w) % (2 ^ h) = y := by
  have hi : x < 2 ^ w := hx.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have dvd := pow_dvd_pow (2 : ℕ) hw
  have m : (x + y * 2 ^ w) % (2 ^ h) = x := by
    calc
      _ = ((x + y * 2 ^ w) % (2 ^ w)) % (2 ^ h) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = x := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hx]
  simp only [Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mod_eq_of_lt hy, m, true_and]
def evens (w m x : ℕ) : ℕ := x &&& mask (2 * w) m w
def odds (w m x : ℕ) : ℕ := (x >>> w) &&& mask (2 * w) m w
theorem evens_eq {w m : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 * m) f) :
    evens w m (packed w (2 * m) f) = packed (2 * w) m (fun i => f (2 * i)) := by
  let g := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have lo (i : ℕ) (hi : i < m) := fit (2 * i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2 * i + 1) (by omega)
  have cap : Fits (2 * w) m g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
  have e := slice_eq (w := 2 * w) (n := m) (by omega) 0 w g cap (by omega)
  rw [slice, Nat.shiftRight_zero] at e
  rw [evens, pairs, e]
  exact pack_congr _ _ fun i hi => (read_pair le_rfl (lo i hi) (up i hi)).1
theorem odds_eq {w m : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 * m) f) :
    odds w m (packed w (2 * m) f) = packed (2 * w) m (fun i => f (2 * i + 1)) := by
  let g := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have lo (i : ℕ) (hi : i < m) := fit (2 * i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2 * i + 1) (by omega)
  have cap : Fits (2 * w) m g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
  have e := slice_eq (w := 2 * w) (n := m) (by omega) w w g cap (by omega)
  rw [odds, pairs]
  exact e.trans (pack_congr _ _ fun i hi => (read_pair le_rfl (lo i hi) (up i hi)).2)
end Words
namespace CycloToom
open Finset Polynomial
open scoped Polynomial
structure CycloSpec where
  d : ℕ
  pts : List (ℤ × ℤ)
  phiCoeffs : List ℤ
  combMat : List (List ℤ)
  sh : ℕ
  dOdd : ℕ
def evalRow (d : ℕ) (pt : ℤ × ℤ) : List ℤ :=
  (List.range d).map (fun a => pt.1 ^ a * pt.2 ^ (d - 1 - a))
def prodRow (d : ℕ) (pts : List (ℤ × ℤ)) (j : ℕ) : List ℤ :=
  pts.map (fun pt => pt.1 ^ j * pt.2 ^ (2 * d - 2 - j))
def basisVec (d : ℕ) : List ℤ :=
  (List.range d).map (fun r => if r = 0 then 1 else 0)
def shiftReduce (d : ℕ) (phi v : List ℤ) : List ℤ :=
  (List.range d).map (fun r => (if r = 0 then 0 else v.getD (r - 1) 0) - phi.getD r 0 * v.getD (d - 1) 0)
def redCol (d : ℕ) (phi : List ℤ) : ℕ → List ℤ
  | 0 => basisVec d
  | j + 1 => shiftReduce d phi (redCol d phi j)
def redColsAux (d : ℕ) (phi : List ℤ) : ℕ → List ℤ → List (List ℤ)
  | 0, _ => []
  | n + 1, cur => cur :: redColsAux d phi n (shiftReduce d phi cur)
def redCols (d : ℕ) (phi : List ℤ) (m : ℕ) : List (List ℤ) :=
  redColsAux d phi m (basisVec d)
def listDotZ : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDotZ xs ys
def validSpec (S : CycloSpec) : Bool :=
  let m := 2 * S.d - 1
  let D : ℤ := ((2 ^ S.sh * S.dOdd : ℕ) : ℤ)
  let rcols := redCols S.d S.phiCoeffs m
  decide (0 < S.d ∧ 0 < S.dOdd ∧ S.dOdd % 2 = 1 ∧
    S.pts.length = m ∧ S.phiCoeffs.length = S.d ∧ S.combMat.length = S.d) &&
  S.combMat.all (fun row => decide (row.length = m)) &&
  (List.range m).all (fun j =>
    let prow := prodRow S.d S.pts j
    let rcol := rcols.getD j []
    (List.range S.d).all (fun r =>
      decide (listDotZ (S.combMat.getD r []) prow = D * rcol.getD r 0)))
def powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModFuel m fuel acc' ((b * b) % m) (e / 2)
def invTwoPowMod (dOdd M2 : ℕ) : ℕ :=
  powModFuel dOdd (Nat.log2 M2 + 1) (1 % dOdd) ((dOdd + 1) / 2) M2
def exactDivOdd (M2 sh dOdd inv2M2 x : ℕ) : ℕ :=
  if dOdd = 1 then x >>> sh
  else
    let rem := x % dOdd
    let need := if rem = 0 then 0 else dOdd - rem
    let k := (need * inv2M2) % dOdd
    ((x + (k <<< M2)) / dOdd) >>> sh
def dotPN : List ℤ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, p, n => (p, n)
  | _, [], p, n => (p, n)
  | c :: cs, v :: vs, p, n =>
    if c = 0 then dotPN cs vs p n
    else if 0 < c then
      let p' := if c = 1 then p + v else p + c.toNat * v
      dotPN cs vs p' n
    else
      let n' := if c = -1 then n + v else n + (-c).toNat * v
      dotPN cs vs p n'
def dotSignedMod (M2 mask2 : ℕ) (cs : List ℤ) (vs : List ℕ) : ℕ :=
  let pn := dotPN cs vs 0 0
  let pm := pn.1 &&& mask2
  let nm := pn.2 &&& mask2
  if nm ≤ pm then pm - nm else (1 <<< M2) + pm - nm
def evalVec (M2 mask2 d : ℕ) (pts : List (ℤ × ℤ)) (A : List ℕ) : List ℕ :=
  pts.map (fun pt => dotSignedMod M2 mask2 (evalRow d pt) A)
def interpDiv (M2 mask2 sh dOdd inv2M2 : ℕ) (mat : List (List ℤ)) (cs : List ℕ) : List ℕ :=
  mat.map (fun row => exactDivOdd M2 sh dOdd inv2M2 (dotSignedMod M2 mask2 row cs))
def cycloMul (S : CycloSpec) (M : ℕ) (A B : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  let mask2 := (1 <<< M2) - 1
  let inv := if S.dOdd = 1 then 0 else invTwoPowMod S.dOdd M2
  let evA := evalVec M2 mask2 S.d S.pts A
  let evB := evalVec M2 mask2 S.d S.pts B
  let cs := List.zipWith (fun a b => (a * b) &&& mask2) evA evB
  interpDiv M2 mask2 S.sh S.dOdd inv S.combMat cs
def cycloSq (S : CycloSpec) (M : ℕ) (A : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  let mask2 := (1 <<< M2) - 1
  let inv := if S.dOdd = 1 then 0 else invTwoPowMod S.dOdd M2
  let evA := evalVec M2 mask2 S.d S.pts A
  let cs := evA.map (fun a => (a * a) &&& mask2)
  interpDiv M2 mask2 S.sh S.dOdd inv S.combMat cs
def trimVec (M : ℕ) (A : List ℕ) : List ℕ :=
  let maskM := (1 <<< M) - 1
  A.map (fun x => x &&& maskM)
structure Tower7 where
  p1 : List ℕ
  p2 : List ℕ
  p3 : List ℕ
  p4 : List ℕ
  p5 : List ℕ
  p6 : List ℕ
  p7 : List ℕ
  deriving DecidableEq
def buildTower7 (S : CycloSpec) (prec : ℕ → ℕ) (A : List ℕ) : Tower7 :=
  let a1 := trimVec (prec 1) A
  let a2 := cycloSq S (prec 2) (trimVec (prec 2) a1)
  let a3 := cycloMul S (prec 3) (trimVec (prec 3) a1) (trimVec (prec 3) a2)
  let a4 := cycloSq S (prec 4) (trimVec (prec 4) a2)
  let a5 := cycloMul S (prec 5) (trimVec (prec 5) a2) (trimVec (prec 5) a3)
  let a6 := cycloSq S (prec 6) (trimVec (prec 6) a3)
  let a7 := cycloMul S (prec 7) (trimVec (prec 7) a3) (trimVec (prec 7) a4)
  ⟨a1, a2, a3, a4, a5, a6, a7⟩
def evalSigned (cs : List ℤ) (vs : List ℕ) : Bool × ℕ :=
  let pn := dotPN cs vs 0 0
  if pn.2 ≤ pn.1 then (false, pn.1 - pn.2) else (true, pn.2 - pn.1)
def dotSignedProd : List ℤ → List (Bool × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], _, p, n => (p, n)
  | _, [], p, n => (p, n)
  | c :: cs, (neg, v) :: vs, p, n =>
    if c = 0 then dotSignedProd cs vs p n
    else if 0 < c then
      let prod := if c = 1 then v else c.toNat * v
      if neg then dotSignedProd cs vs p (n + prod)
      else dotSignedProd cs vs (p + prod) n
    else
      let prod := if c = -1 then v else (-c).toNat * v
      if neg then dotSignedProd cs vs (p + prod) n
      else dotSignedProd cs vs p (n + prod)
def interpSignedDiv (M2 mask2 sh dOdd inv2M2 : ℕ) (mat : List (List ℤ))
    (cs : List (Bool × ℕ)) : List ℕ :=
  mat.map (fun row =>
    let pn := dotSignedProd row cs 0 0
    let pm := pn.1 &&& mask2
    let nm := pn.2 &&& mask2
    let val := if nm ≤ pm then pm - nm else (1 <<< M2) + pm - nm
    exactDivOdd M2 sh dOdd inv2M2 val)
def cycloMulSM (S : CycloSpec) (M : ℕ) (A B : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  let mask2 := (1 <<< M2) - 1
  let inv := if S.dOdd = 1 then 0 else invTwoPowMod S.dOdd M2
  let rows := S.pts.map (evalRow S.d)
  let evA := rows.map (fun r => evalSigned r A)
  let evB := rows.map (fun r => evalSigned r B)
  let cs := List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB
  interpSignedDiv M2 mask2 S.sh S.dOdd inv S.combMat cs
def cycloSqSM (S : CycloSpec) (M : ℕ) (A : List ℕ) : List ℕ :=
  let M2 := M + S.sh
  let mask2 := (1 <<< M2) - 1
  let inv := if S.dOdd = 1 then 0 else invTwoPowMod S.dOdd M2
  let rows := S.pts.map (evalRow S.d)
  let evA := rows.map (fun r => evalSigned r A)
  let cs := evA.map (fun a => (false, (a.2 * a.2) &&& mask2))
  interpSignedDiv M2 mask2 S.sh S.dOdd inv S.combMat cs
def buildTower7SM (S : CycloSpec) (prec : ℕ → ℕ) (A : List ℕ) : Tower7 :=
  let a1 := A
  let a2 := cycloSqSM S (prec 2) a1
  let a3 := cycloMulSM S (prec 3) a1 (trimVec (prec 3) a2)
  let a4 := cycloSqSM S (prec 4) (trimVec (prec 4) a2)
  let a5 := cycloMulSM S (prec 5) (trimVec (prec 5) a2) (trimVec (prec 5) a3)
  let a6 := cycloSqSM S (prec 6) (trimVec (prec 6) a3)
  let a7 := cycloMulSM S (prec 7) (trimVec (prec 7) a3) (trimVec (prec 7) a4)
  ⟨a1, a2, a3, a4, a5, a6, a7⟩
def Tower7.level (T : Tower7) : ℕ → List ℕ
  | 1 => T.p1
  | 2 => T.p2
  | 3 => T.p3
  | 4 => T.p4
  | 5 => T.p5
  | 6 => T.p6
  | 7 => T.p7
  | _ => []
def Dec7 (prec : ℕ → ℕ) : Prop :=
  prec 7 ≤ prec 6 ∧ prec 6 ≤ prec 5 ∧ prec 5 ≤ prec 4 ∧
  prec 4 ≤ prec 3 ∧ prec 3 ≤ prec 2 ∧ prec 2 ≤ prec 1
private theorem powModFuel_spec (m : ℕ) :
    ∀ (fuel acc b e : ℕ), e < 2 ^ fuel → powModFuel m fuel acc b e ≡ acc * b ^ e [MOD m]
  | 0, acc, b, e, he => by
    have hz : e = 0 := by omega
    subst hz
    simp [powModFuel]
    exact Nat.ModEq.rfl
  | fuel + 1, acc, b, e, he => by
    unfold powModFuel
    by_cases hz : e = 0
    · subst hz; simp; exact Nat.ModEq.rfl
    · simp only [hz, ite_false]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have ih := powModFuel_spec m fuel
        (if e % 2 = 1 then (acc * b) % m else acc) ((b * b) % m) (e / 2) hdiv
      have hsq : ((b * b) % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq (b * b) m).pow (e / 2)
      have hpow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      by_cases hp : e % 2 = 1
      · simp only [hp, ite_true] at ih ⊢
        have heq : 2 * (e / 2) + 1 = e := by omega
        have hstep : ((acc * b) % m) * ((b * b) % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
          calc
            ((acc * b) % m) * ((b * b) % m) ^ (e / 2)
              ≡ (acc * b) * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
            _ = acc * (b ^ (2 * (e / 2)) * b) := by rw [hpow]; ring
            _ = acc * b ^ e := by rw [← pow_succ, heq]
        exact ih.trans hstep
      · simp only [hp, ite_false] at ih ⊢
        have heq : 2 * (e / 2) = e := by omega
        have hstep : acc * ((b * b) % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
          calc
            acc * ((b * b) % m) ^ (e / 2)
              ≡ acc * (b * b) ^ (e / 2) [MOD m] := Nat.ModEq.mul_left acc hsq
            _ = acc * b ^ e := by rw [hpow, heq]
        exact ih.trans hstep
theorem invTwoPowMod_spec {dOdd : ℕ} (hodd : dOdd % 2 = 1) (M2 : ℕ) :
    2 ^ M2 * invTwoPowMod dOdd M2 ≡ 1 [MOD dOdd] := by
  have hlt : M2 < 2 ^ (Nat.log2 M2 + 1) := by
    by_cases h0 : M2 = 0
    · subst h0; decide
    · exact Nat.lt_log2_self
  have h1 : powModFuel dOdd (Nat.log2 M2 + 1) (1 % dOdd) ((dOdd + 1) / 2) M2 ≡
      (1 % dOdd) * ((dOdd + 1) / 2) ^ M2 [MOD dOdd] := powModFuel_spec dOdd _ _ _ _ hlt
  have h2 : 2 * ((dOdd + 1) / 2) ≡ 1 [MOD dOdd] := by
    have heq : 2 * ((dOdd + 1) / 2) = dOdd + 1 := by omega
    rw [heq]
    change (dOdd + 1) % dOdd = 1 % dOdd
    rw [Nat.add_mod_left]
  calc
    2 ^ M2 * invTwoPowMod dOdd M2
      ≡ 2 ^ M2 * ((1 % dOdd) * ((dOdd + 1) / 2) ^ M2) [MOD dOdd] := h1.mul_left _
    _ ≡ 2 ^ M2 * (1 * ((dOdd + 1) / 2) ^ M2) [MOD dOdd] :=
        ((Nat.mod_modEq 1 dOdd).mul_right _).mul_left _
    _ = (2 * ((dOdd + 1) / 2)) ^ M2 := by rw [one_mul, mul_pow]
    _ ≡ 1 ^ M2 [MOD dOdd] := h2.pow M2
    _ = 1 := one_pow M2
private theorem shift_div_exact {M sh Q : ℕ} {Y : ℤ}
    (hQlt : Q < 2 ^ (M + sh)) (hQmod : (Q : ℤ) ≡ (2 ^ sh : ℤ) * Y [ZMOD (2 ^ (M + sh) : ℤ)]) :
    Q >>> sh < 2 ^ M ∧ ((Q >>> sh : ℕ) : ℤ) ≡ Y [ZMOD (2 ^ M : ℤ)] := by
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : Q / 2 ^ sh < 2 ^ M := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr
    rwa [← pow_add]
  refine ⟨hlt, ?_⟩
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hQmod.symm
  have hpow : (2 : ℤ) ^ (M + sh) = 2 ^ sh * 2 ^ M := by rw [pow_add, mul_comm]
  rw [hpow] at ht
  have hdvdZ : ((2 ^ sh : ℕ) : ℤ) ∣ (Q : ℤ) := by
    refine ⟨Y + 2 ^ M * t, ?_⟩
    push_cast
    linarith only [ht]
  have hdvdN : 2 ^ sh ∣ Q := Int.ofNat_dvd.mp hdvdZ
  have hQeq : (Q : ℤ) = (2 ^ sh : ℤ) * ((Q / 2 ^ sh : ℕ) : ℤ) := by
    have := Nat.mul_div_cancel' hdvdN
    exact_mod_cast this.symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-t, ?_⟩
  have hpos : (2 : ℤ) ^ sh ≠ 0 := pow_ne_zero sh (by norm_num)
  apply mul_left_cancel₀ hpos
  linarith only [ht, hQeq]
theorem exactDivOdd_spec {M sh dOdd inv2M2 x : ℕ} {Y : ℤ}
    (hd : 0 < dOdd) (hodd : dOdd % 2 = 1)
    (hinv : dOdd ≠ 1 → 2 ^ (M + sh) * inv2M2 ≡ 1 [MOD dOdd])
    (hx : x < 2 ^ (M + sh))
    (hY : (x : ℤ) ≡ ((2 ^ sh * dOdd : ℕ) : ℤ) * Y [ZMOD (2 ^ (M + sh) : ℤ)]) :
    exactDivOdd (M + sh) sh dOdd inv2M2 x < 2 ^ M ∧
      ((exactDivOdd (M + sh) sh dOdd inv2M2 x : ℕ) : ℤ) ≡ Y [ZMOD (2 ^ M : ℤ)] := by
  unfold exactDivOdd
  by_cases h1 : dOdd = 1
  · subst h1
    simp only [ite_true]
    simp only [Nat.mul_one, Nat.cast_pow, Nat.cast_ofNat] at hY
    exact shift_div_exact hx hY
  · simp only [h1, ite_false]
    set M2 := M + sh
    set rem := x % dOdd
    set need := if rem = 0 then 0 else dOdd - rem
    set k := (need * inv2M2) % dOdd
    have hklt : k < dOdd := Nat.mod_lt _ hd
    have hnum_lt : x + (k <<< M2) < dOdd * 2 ^ M2 := by
      rw [Nat.shiftLeft_eq]
      have hkle : k ≤ dOdd - 1 := by omega
      have h1' : k * 2 ^ M2 ≤ (dOdd - 1) * 2 ^ M2 := Nat.mul_le_mul_right _ hkle
      have h2' : (dOdd - 1) * 2 ^ M2 + 2 ^ M2 = dOdd * 2 ^ M2 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hd]
      omega
    have hdiv_dOdd : dOdd ∣ x + (k <<< M2) := by
      rw [Nat.shiftLeft_eq, ← Nat.modEq_zero_iff_dvd]
      have hneed : rem + need ≡ 0 [MOD dOdd] := by
        dsimp [need, rem]
        split_ifs with hr0
        · simp [hr0]; exact Nat.ModEq.rfl
        · have hrl : x % dOdd < dOdd := Nat.mod_lt x hd
          rw [Nat.add_sub_cancel' hrl.le]
          exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      have hmod1 : x + k * 2 ^ M2 ≡ rem + (need * inv2M2) * 2 ^ M2 [MOD dOdd] :=
        (Nat.mod_modEq x dOdd).symm.add ((Nat.mod_modEq (need * inv2M2) dOdd).mul_right _)
      have hmod2 : rem + (need * inv2M2) * 2 ^ M2 ≡ rem + need * 1 [MOD dOdd] := by
        rw [show (need * inv2M2) * 2 ^ M2 = need * (2 ^ M2 * inv2M2) by ring]
        exact Nat.ModEq.add_left rem ((hinv h1).mul_left need)
      rw [mul_one] at hmod2
      exact (hmod1.trans hmod2).trans hneed
    set Q := (x + (k <<< M2)) / dOdd
    have hQlt : Q < 2 ^ M2 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hnum_lt)
    have hQmul : dOdd * Q = x + k * 2 ^ M2 := by
      rw [← Nat.shiftLeft_eq]
      exact Nat.mul_div_cancel' hdiv_dOdd
    have hcopN : dOdd.Coprime (2 ^ M2) := by
      have hc2 : dOdd.Coprime 2 := by
        rw [Nat.coprime_two_right, Nat.odd_iff]
        exact hodd
      exact hc2.pow_right M2
    have hcopZ : IsCoprime (dOdd : ℤ) (2 ^ M2 : ℤ) := by
      exact_mod_cast hcopN.isCoprime
    have hQmod : (Q : ℤ) ≡ (2 ^ sh : ℤ) * Y [ZMOD (2 ^ M2 : ℤ)] := by
      have hm1 : (dOdd : ℤ) * (Q : ℤ) ≡ (x : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
        have hcast : (dOdd : ℤ) * (Q : ℤ) = (x : ℤ) + (k : ℤ) * (2 ^ M2 : ℤ) := by exact_mod_cast hQmul
        rw [hcast]
        exact Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by ring⟩
      have hm2 : (dOdd : ℤ) * (Q : ℤ) ≡ (dOdd : ℤ) * ((2 ^ sh : ℤ) * Y) [ZMOD (2 ^ M2 : ℤ)] := by
        refine hm1.trans ?_
        simpa [Nat.cast_mul, Nat.cast_pow, mul_comm, mul_left_comm, mul_assoc] using hY
      have hdvd : (2 ^ M2 : ℤ) ∣ (dOdd : ℤ) * ((2 ^ sh : ℤ) * Y - (Q : ℤ)) := by
        have := Int.modEq_iff_dvd.mp hm2
        rwa [← mul_sub] at this
      exact Int.modEq_iff_dvd.mpr (hcopZ.symm.dvd_of_dvd_mul_left hdvd)
    exact shift_div_exact hQlt hQmod
def listDotNatZ : List ℤ → List ℕ → ℤ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c * (v : ℤ) + listDotNatZ cs vs
private theorem dotPN_spec : ∀ (cs : List ℤ) (vs : List ℕ) (p n : ℕ),
    ((dotPN cs vs p n).1 : ℤ) - ((dotPN cs vs p n).2 : ℤ) =
      (p : ℤ) - (n : ℤ) + listDotNatZ cs vs
  | [], _, p, n => by simp [dotPN, listDotNatZ]
  | _ :: _, [], p, n => by simp [dotPN, listDotNatZ]
  | c :: cs, v :: vs, p, n => by
    unfold dotPN listDotNatZ
    by_cases hc0 : c = 0
    · simp only [hc0, ite_true, zero_mul, zero_add]
      exact dotPN_spec cs vs p n
    · simp only [hc0, ite_false]
      by_cases hpos : 0 < c
      · simp only [hpos, ite_true]
        rw [dotPN_spec cs vs _ n]
        by_cases hc1 : c = 1
        · subst hc1; simp only [ite_true, Nat.cast_add]; ring
        · simp only [hc1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hpos.le]; ring
      · simp only [hpos, ite_false]
        rw [dotPN_spec cs vs p _]
        have hneg : 0 ≤ -c := by omega
        by_cases hcm1 : c = -1
        · subst hcm1; simp only [ite_true, Nat.cast_add]; ring
        · simp only [hcm1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hneg]; ring
theorem dotSignedMod_spec (M2 : ℕ) (cs : List ℤ) (vs : List ℕ) :
    let val := dotSignedMod M2 ((1 <<< M2) - 1) cs vs
    val < 2 ^ M2 ∧ (val : ℤ) ≡ listDotNatZ cs vs [ZMOD (2 ^ M2 : ℤ)] := by
  dsimp only [dotSignedMod]
  set pn := dotPN cs vs 0 0
  have hpm : pn.1 &&& ((1 <<< M2) - 1) = pn.1 % (2 ^ M2) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hnm : pn.2 &&& ((1 <<< M2) - 1) = pn.2 % (2 ^ M2) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rw [hpm, hnm, Nat.one_shiftLeft]
  have hplt : pn.1 % 2 ^ M2 < 2 ^ M2 := Nat.mod_lt _ (Nat.two_pow_pos M2)
  have hnlt : pn.2 % 2 ^ M2 < 2 ^ M2 := Nat.mod_lt _ (Nat.two_pow_pos M2)
  have hpn : (pn.1 : ℤ) - (pn.2 : ℤ) = listDotNatZ cs vs := by
    have := dotPN_spec cs vs 0 0
    simpa [pn] using this
  have hpmZ : ((pn.1 % 2 ^ M2 : ℕ) : ℤ) ≡ (pn.1 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    have := Nat.mod_modEq pn.1 (2 ^ M2)
    exact_mod_cast this
  have hnmZ : ((pn.2 % 2 ^ M2 : ℕ) : ℤ) ≡ (pn.2 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    have := Nat.mod_modEq pn.2 (2 ^ M2)
    exact_mod_cast this
  by_cases hle : pn.2 % 2 ^ M2 ≤ pn.1 % 2 ^ M2
  · simp only [hle, ite_true]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hle, ← hpn]
    exact hpmZ.sub hnmZ
  · simp only [hle, ite_false]
    refine ⟨by omega, ?_⟩
    have hle2 : pn.2 % 2 ^ M2 ≤ 2 ^ M2 + pn.1 % 2 ^ M2 := by omega
    rw [Nat.cast_sub hle2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← hpn]
    have hadd : (2 ^ M2 : ℤ) + ((pn.1 % 2 ^ M2 : ℕ) : ℤ) ≡ ((pn.1 % 2 ^ M2 : ℕ) : ℤ) [ZMOD (2 ^ M2 : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    exact (hadd.trans hpmZ).sub hnmZ
private theorem listDotZ_eq_sum : ∀ (xs ys : List ℤ), xs.length = ys.length →
    listDotZ xs ys = ∑ i ∈ range xs.length, xs.getD i 0 * ys.getD i 0
  | [], [], _ => by simp [listDotZ]
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    have ih := listDotZ_eq_sum xs ys (Nat.succ.inj h)
    rw [listDotZ, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
private theorem listDotNatZ_eq_sum : ∀ (cs : List ℤ) (vs : List ℕ), cs.length = vs.length →
    listDotNatZ cs vs = ∑ i ∈ range cs.length, cs.getD i 0 * (vs.getD i 0 : ℤ)
  | [], [], _ => by simp [listDotNatZ]
  | c :: cs, v :: vs, h => by
    simp only [List.length_cons] at h
    have ih := listDotNatZ_eq_sum cs vs (Nat.succ.inj h)
    rw [listDotNatZ, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
private theorem intModEq_of_eq {n a b : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ Int.ModEq.rfl
private theorem redColsAux_getD (d : ℕ) (phi : List ℤ) :
    ∀ (n k j : ℕ), j < n → (redColsAux d phi n (redCol d phi k)).getD j [] = redCol d phi (k + j)
  | 0, _, _, hj => by omega
  | n + 1, k, 0, _ => by simp [redColsAux]
  | n + 1, k, j + 1, hj => by
    simp only [redColsAux, List.getD_cons_succ]
    change (redColsAux d phi n (redCol d phi (k + 1))).getD j [] = _
    rw [redColsAux_getD d phi n (k + 1) j (by omega)]
    congr 1; omega
private theorem redCols_getD (d : ℕ) (phi : List ℤ) {m j : ℕ} (hj : j < m) :
    (redCols d phi m).getD j [] = redCol d phi j := by
  simpa [redCols, redCol] using redColsAux_getD d phi m 0 j hj
private theorem list_getD_map {α β : Type*} (f : α → β) (l : List α) (d1 : α) (d2 : β)
    (i : ℕ) (hi : i < l.length) : (l.map f).getD i d2 = f (l.getD i d1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i (by simpa using hi)
private theorem list_getD_range (n i : ℕ) (hi : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]
private theorem list_getD_zipWith {α β γ : Type*} (f : α → β → γ) (xs : List α) (ys : List β)
    (da : α) (db : β) (dc : γ) (i : ℕ) (h1 : i < xs.length) (h2 : i < ys.length) :
    (List.zipWith f xs ys).getD i dc = f (xs.getD i da) (ys.getD i db) := by
  induction xs generalizing ys i with
  | nil => simp at h1
  | cons x xs ih =>
    cases ys with
    | nil => simp at h2
    | cons y ys =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih ys i (by simpa using h1) (by simpa using h2)
theorem validSpec_unpack {S : CycloSpec} (hv : validSpec S = true) :
    0 < S.d ∧ 0 < S.dOdd ∧ S.dOdd % 2 = 1 ∧
    S.pts.length = 2 * S.d - 1 ∧ S.phiCoeffs.length = S.d ∧ S.combMat.length = S.d ∧
    (∀ r < S.d, (S.combMat.getD r []).length = 2 * S.d - 1) ∧
    (∀ r < S.d, ∀ j < 2 * S.d - 1,
      ∑ t ∈ range (2 * S.d - 1),
        (S.combMat.getD r []).getD t 0 *
          ((S.pts.getD t (0, 0)).1 ^ j * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - j)) =
      ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) * (redCol S.d S.phiCoeffs j).getD r 0) := by
  unfold validSpec at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨hd, hdOdd, hodd, hpts, hphi, hcomb⟩, hrows⟩, hmat⟩ := hv
  have hrowLen : ∀ r < S.d, (S.combMat.getD r []).length = 2 * S.d - 1 := by
    intro r hr
    have hmem : S.combMat.getD r [] ∈ S.combMat := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hrows _ hmem
  refine ⟨hd, hdOdd, hodd, hpts, hphi, hcomb, hrowLen, ?_⟩
  intro r hr j hj
  have h1 := hmat j (List.mem_range.mpr hj) r (List.mem_range.mpr hr)
  rw [redCols_getD S.d S.phiCoeffs hj] at h1
  have hlen : (S.combMat.getD r []).length = (prodRow S.d S.pts j).length := by
    rw [hrowLen r hr, prodRow, List.length_map, hpts]
  rw [listDotZ_eq_sum _ _ hlen, hrowLen r hr] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < S.pts.length := by rw [hpts]; exact mem_range.mp ht
  rw [prodRow, list_getD_map _ _ (0, 0) 0 t ht']
theorem cycloMul_coord_modEq {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A B : List ℕ} (hA : A.length = S.d) (hB : B.length = S.d) :
    (cycloMul S M A B).length = S.d ∧
    ∀ r < S.d,
      (cycloMul S M A B).getD r 0 < 2 ^ M ∧
      (((cycloMul S M A B).getD r 0 : ℕ) : ℤ) ≡
        ∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)
        [ZMOD (2 ^ M : ℤ)] := by
  obtain ⟨hd, hdOdd, hodd, hpts, hphi, hcomb, hrowLen, hmat⟩ := validSpec_unpack hv
  set m := 2 * S.d - 1
  set M2 := M + S.sh
  set mask2 := (1 <<< M2) - 1
  set inv := if S.dOdd = 1 then 0 else invTwoPowMod S.dOdd M2
  set evA := evalVec M2 mask2 S.d S.pts A
  set evB := evalVec M2 mask2 S.d S.pts B
  set cs := List.zipWith (fun a b => (a * b) &&& mask2) evA evB
  have hcsLen : cs.length = m := by
    simp [cs, evA, evB, evalVec, hpts]
  have hevA : ∀ t < m, ((evA.getD t 0 : ℕ) : ℤ) ≡
      ∑ a ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ a * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - a)) *
        (A.getD a 0 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    intro t ht
    have ht' : t < S.pts.length := by omega
    have hg : evA.getD t 0 = dotSignedMod M2 mask2 (evalRow S.d (S.pts.getD t (0, 0))) A :=
      list_getD_map _ _ (0, 0) 0 t ht'
    rw [hg]
    have hdot := (dotSignedMod_spec M2 (evalRow S.d (S.pts.getD t (0, 0))) A).2
    have hlen : (evalRow S.d (S.pts.getD t (0, 0))).length = A.length := by
      simp [evalRow, hA]
    rw [listDotNatZ_eq_sum _ _ hlen] at hdot
    simp only [evalRow, List.length_map, List.length_range] at hdot
    refine hdot.trans (intModEq_of_eq ?_)
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < S.d := mem_range.mp ha
    rw [list_getD_map _ _ 0 0 a (by simpa using ha'), list_getD_range S.d a ha']
  have hevB : ∀ t < m, ((evB.getD t 0 : ℕ) : ℤ) ≡
      ∑ b ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ b * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - b)) *
        (B.getD b 0 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    intro t ht
    have ht' : t < S.pts.length := by omega
    have hg : evB.getD t 0 = dotSignedMod M2 mask2 (evalRow S.d (S.pts.getD t (0, 0))) B :=
      list_getD_map _ _ (0, 0) 0 t ht'
    rw [hg]
    have hdot := (dotSignedMod_spec M2 (evalRow S.d (S.pts.getD t (0, 0))) B).2
    have hlen : (evalRow S.d (S.pts.getD t (0, 0))).length = B.length := by
      simp [evalRow, hB]
    rw [listDotNatZ_eq_sum _ _ hlen] at hdot
    simp only [evalRow, List.length_map, List.length_range] at hdot
    refine hdot.trans (intModEq_of_eq ?_)
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < S.d := mem_range.mp hb
    rw [list_getD_map _ _ 0 0 b (by simpa using hb'), list_getD_range S.d b hb']
  have hcs : ∀ t < m, ((cs.getD t 0 : ℕ) : ℤ) ≡
      ∑ a ∈ range S.d, ∑ b ∈ range S.d,
        ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) *
          ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) [ZMOD (2 ^ M2 : ℤ)] := by
    intro t ht
    have hg : cs.getD t 0 = (evA.getD t 0 * evB.getD t 0) &&& mask2 :=
      list_getD_zipWith _ _ _ 0 0 0 t (by simp [evA, evalVec, hpts, m]; omega)
        (by simp [evB, evalVec, hpts, m]; omega)
    rw [hg]
    have hland : (evA.getD t 0 * evB.getD t 0) &&& mask2 = (evA.getD t 0 * evB.getD t 0) % 2 ^ M2 := by
      dsimp [mask2]; rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    rw [hland]
    have hmod : (((evA.getD t 0 * evB.getD t 0) % 2 ^ M2 : ℕ) : ℤ) ≡
        ((evA.getD t 0 : ℕ) : ℤ) * ((evB.getD t 0 : ℕ) : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
      have := Nat.mod_modEq (evA.getD t 0 * evB.getD t 0) (2 ^ M2)
      exact_mod_cast this
    refine (hmod.trans ((hevA t ht).mul (hevB t ht))).trans (intModEq_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a < S.d := mem_range.mp ha
    have hb' : b < S.d := mem_range.mp hb
    have hexp : S.d - 1 - a + (S.d - 1 - b) = 2 * S.d - 2 - (a + b) := by omega
    rw [pow_add, ← hexp, pow_add]
    ring
  refine ⟨by simp [cycloMul, interpDiv, hcomb], ?_⟩
  intro r hr
  have hout : (cycloMul S M A B).getD r 0 =
      exactDivOdd M2 S.sh S.dOdd inv (dotSignedMod M2 mask2 (S.combMat.getD r []) cs) := by
    change (interpDiv M2 mask2 S.sh S.dOdd inv S.combMat cs).getD r 0 = _
    exact list_getD_map _ _ [] 0 r (by omega)
  rw [hout]
  have hinvSpec : S.dOdd ≠ 1 → 2 ^ M2 * inv ≡ 1 [MOD S.dOdd] := by
    intro hne; dsimp [inv]; rw [ite_eq_right hne]; exact invTwoPowMod_spec hodd M2
  obtain ⟨hxlt, hxmod⟩ := dotSignedMod_spec M2 (S.combMat.getD r []) cs
  have hdotEq : listDotNatZ (S.combMat.getD r []) cs =
      ∑ t ∈ range m, (S.combMat.getD r []).getD t 0 * (cs.getD t 0 : ℤ) := by
    rw [listDotNatZ_eq_sum _ _ (by rw [hrowLen r hr, hcsLen]), hrowLen r hr]
  have hsumMod : (∑ t ∈ range m, (S.combMat.getD r []).getD t 0 * (cs.getD t 0 : ℤ)) ≡
      ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) *
        (∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ))
      [ZMOD (2 ^ M2 : ℤ)] := by
    have hstep : (∑ t ∈ range m, (S.combMat.getD r []).getD t 0 * (cs.getD t 0 : ℤ)) ≡
        ∑ t ∈ range m, (S.combMat.getD r []).getD t 0 *
          (∑ a ∈ range S.d, ∑ b ∈ range S.d,
            ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) *
              ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ))) [ZMOD (2 ^ M2 : ℤ)] :=
      Int.ModEq.sum fun t ht => (hcs t (mem_range.mp ht)).mul_left _
    refine hstep.trans (intModEq_of_eq ?_)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a + b < 2 * S.d - 1 := by
      have := mem_range.mp ha; have := mem_range.mp hb; omega
    have hmab := hmat r hr (a + b) hab
    calc
      ∑ t ∈ range m, (S.combMat.getD r []).getD t 0 *
          ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b)) *
            ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)))
        = (∑ t ∈ range m, (S.combMat.getD r []).getD t 0 *
            ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b)))) *
            ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) * (redCol S.d S.phiCoeffs (a + b)).getD r 0 *
            ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) := by rw [hmab]
      _ = ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) *
            ((redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) := by ring
  exact exactDivOdd_spec hdOdd hodd hinvSpec hxlt (hxmod.trans (hdotEq ▸ hsumMod))
theorem cycloSq_eq_mul (S : CycloSpec) (M : ℕ) (A : List ℕ) :
    cycloSq S M A = cycloMul S M A A := by
  unfold cycloSq cycloMul
  dsimp only
  have hzip : ∀ (l : List ℕ) (f : ℕ → ℕ → ℕ), List.zipWith f l l = l.map (fun a => f a a) := by
    intro l f; induction l with
    | nil => rfl
    | cons x xs ih => simp
  rw [hzip]
noncomputable def phiPoly (S : CycloSpec) : ℤ[X] :=
  X ^ S.d + ∑ r ∈ range S.d, C (S.phiCoeffs.getD r 0) * X ^ r
private theorem phiPoly_tail_deg (S : CycloSpec) :
    (∑ r ∈ range S.d, C (S.phiCoeffs.getD r 0) * X ^ r).degree < (X ^ S.d : ℤ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe S.d)).mpr fun r hr => ?_
  exact (Polynomial.degree_C_mul_X_pow_le r _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hr))
theorem phiPoly_monic (S : CycloSpec) : (phiPoly S).Monic :=
  (Polynomial.monic_X_pow S.d).add_of_left (phiPoly_tail_deg S)
theorem phiPoly_natDegree (S : CycloSpec) : (phiPoly S).natDegree = S.d := by
  unfold phiPoly
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (phiPoly_tail_deg S), Polynomial.natDegree_X_pow]
noncomputable def phiMod (S : CycloSpec) (M : ℕ) : (ZMod (2 ^ M))[X] :=
  (phiPoly S).map (Int.castRingHom (ZMod (2 ^ M)))
theorem phiMod_monic (S : CycloSpec) (M : ℕ) : (phiMod S M).Monic :=
  (phiPoly_monic S).map _
theorem phiMod_natDegree (S : CycloSpec) {M : ℕ} (hM : 0 < M) : (phiMod S M).natDegree = S.d := by
  have : Fact (1 < 2 ^ M) := ⟨Nat.one_lt_two_pow hM.ne'⟩
  have h := (phiPoly_monic S).natDegree_map (Int.castRingHom (ZMod (2 ^ M)))
  rw [phiMod, h, phiPoly_natDegree]
abbrev CycloRing (S : CycloSpec) (M : ℕ) := (ZMod (2 ^ M))[X] ⧸ Ideal.span ({phiMod S M} : Set _)
noncomputable def polyVec (d : ℕ) (v : List ℕ) : ℤ[X] :=
  ∑ r ∈ range d, C (v.getD r 0 : ℤ) * X ^ r
noncomputable def polyVecZ (d : ℕ) (v : List ℤ) : ℤ[X] :=
  ∑ r ∈ range d, C (v.getD r 0) * X ^ r
noncomputable def toCyclo (S : CycloSpec) (M : ℕ) (v : List ℕ) : CycloRing S M :=
  Ideal.Quotient.mk (Ideal.span ({phiMod S M} : Set _))
    ((polyVec S.d v).map (Int.castRingHom (ZMod (2 ^ M))))
theorem redCol_mod_phi (S : CycloSpec) (hd : 0 < S.d) (j : ℕ) :
    Ideal.Quotient.mk (Ideal.span ({phiPoly S} : Set _)) (X ^ j) =
      Ideal.Quotient.mk (Ideal.span ({phiPoly S} : Set _)) (polyVecZ S.d (redCol S.d S.phiCoeffs j)) := by
  let I := Ideal.span ({phiPoly S} : Set ℤ[X])
  let mk := Ideal.Quotient.mk I
  have hphi0 : mk (phiPoly S) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hXd : mk (X ^ S.d) = -mk (∑ r ∈ range S.d, C (S.phiCoeffs.getD r 0) * X ^ r) := by
    have h := hphi0
    unfold phiPoly at h
    rw [map_add] at h
    exact eq_neg_of_add_eq_zero_left h
  induction j with
  | zero =>
    rw [pow_zero]
    have h0 : polyVecZ S.d (redCol S.d S.phiCoeffs 0) = 1 := by
      unfold polyVecZ redCol basisVec
      rw [Finset.sum_eq_single 0]
      · rw [list_getD_map _ _ 0 0 0 (by simpa using hd), list_getD_range S.d 0 hd]
        simp
      · intro r hr hne
        have hr' : r < S.d := mem_range.mp hr
        rw [list_getD_map _ _ 0 0 r (by simpa using hr'), list_getD_range S.d r hr']
        simp [hne]
      · intro h; exact absurd (mem_range.mpr hd) h
    rw [h0]
  | succ j ih =>
    have hmul : mk (X ^ (j + 1)) = mk X * mk (polyVecZ S.d (redCol S.d S.phiCoeffs j)) := by
      rw [pow_succ', map_mul, ih]
    rw [hmul, ← map_mul]
    set v := redCol S.d S.phiCoeffs j
    have hstep : X * polyVecZ S.d v =
        (∑ r ∈ range S.d, C (if r = 0 then 0 else v.getD (r - 1) 0) * X ^ r) +
          C (v.getD (S.d - 1) 0) * X ^ S.d := by
      unfold polyVecZ
      rw [Finset.mul_sum]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [hk, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [ite_true, map_zero, zero_mul, add_zero, Nat.succ_sub_one]
      have hsub : ∀ i ∈ range k, X * (C (v.getD i 0) * X ^ i) =
          C (if i + 1 = 0 then 0 else v.getD (i + 1 - 1) 0) * X ^ (i + 1) := by
        intro i _; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel, pow_succ']; ring
      rw [Finset.sum_congr rfl hsub]
      congr 1
      rw [pow_succ']
      ring
    have hrhs : polyVecZ S.d (shiftReduce S.d S.phiCoeffs v) =
        (∑ r ∈ range S.d, C (if r = 0 then 0 else v.getD (r - 1) 0) * X ^ r) -
          C (v.getD (S.d - 1) 0) * (∑ r ∈ range S.d, C (S.phiCoeffs.getD r 0) * X ^ r) := by
      unfold polyVecZ shiftReduce
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < S.d := mem_range.mp hr
      rw [list_getD_map _ _ 0 0 r (by simpa using hr'), list_getD_range S.d r hr', map_sub, map_mul,
        sub_mul]
      ring
    change mk (X * polyVecZ S.d v) = mk (polyVecZ S.d (shiftReduce S.d S.phiCoeffs v))
    rw [hstep, hrhs, map_add, map_mul, hXd, map_sub, map_mul]
    ring
theorem toCyclo_mul {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A B : List ℕ} (hA : A.length = S.d) (hB : B.length = S.d) :
    toCyclo S M (cycloMul S M A B) = toCyclo S M A * toCyclo S M B := by
  have hd := (validSpec_unpack hv).1
  obtain ⟨_, hcoord⟩ := cycloMul_coord_modEq hv M hA hB
  let f : ℤ →+* ZMod (2 ^ M) := Int.castRingHom (ZMod (2 ^ M))
  let F : ℤ[X] →+* (ZMod (2 ^ M))[X] := Polynomial.mapRingHom f
  let mkM := Ideal.Quotient.mk (Ideal.span ({phiMod S M} : Set _))
  let qHom : ℤ[X] ⧸ Ideal.span ({phiPoly S} : Set _) →+* CycloRing S M :=
    Ideal.Quotient.lift (Ideal.span ({phiPoly S} : Set _)) (mkM.comp F) (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨g, rfl⟩ := hp
      simp only [RingHom.comp_apply, map_mul]
      have h0 : mkM (F (phiPoly S)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul])
  have hqRed : ∀ j, mkM (F (X ^ j)) = mkM (F (polyVecZ S.d (redCol S.d S.phiCoeffs j))) := fun j => by
    have := congrArg qHom (redCol_mod_phi S hd j)
    simpa [qHom] using this
  have hLHS : toCyclo S M (cycloMul S M A B) =
      mkM (F (∑ r ∈ range S.d, C (∑ a ∈ range S.d, ∑ b ∈ range S.d,
        (redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) * X ^ r)) := by
    unfold toCyclo polyVec
    congr 1
    simp only [F, Polynomial.coe_mapRingHom, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 2
    have hm := (hcoord r (mem_range.mp hr)).2
    have hzm : (((cycloMul S M A B).getD r 0 : ℕ) : ZMod (2 ^ M)) =
        ((∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ) : ℤ) :
          ZMod (2 ^ M)) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ M)).mpr (by exact_mod_cast hm)
      simpa using this
    simpa [f] using hzm
  rw [hLHS]
  unfold toCyclo polyVec
  rw [← map_mul, ← Polynomial.map_mul]
  change mkM (F _) = mkM (F ((∑ a ∈ range S.d, C (A.getD a 0 : ℤ) * X ^ a) *
    (∑ b ∈ range S.d, C (B.getD b 0 : ℤ) * X ^ b)))
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  have hswap : ∀ a ∈ range S.d, ∀ b ∈ range S.d,
      mkM (F (C (A.getD a 0 : ℤ) * X ^ a * (C (B.getD b 0 : ℤ) * X ^ b))) =
        ∑ r ∈ range S.d, mkM (F (C ((redCol S.d S.phiCoeffs (a + b)).getD r 0 *
          (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) * X ^ r)) := by
    intro a _ b _
    have h1 : C (A.getD a 0 : ℤ) * X ^ a * (C (B.getD b 0 : ℤ) * X ^ b) =
        C ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) * X ^ (a + b) := by
      rw [map_mul, pow_add]; ring
    rw [h1, map_mul, map_mul, hqRed (a + b), ← map_mul, ← map_mul]
    unfold polyVecZ
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hswap a ha b hb]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    simp only [map_sum, Finset.sum_mul]
theorem toCyclo_sq {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A : List ℕ} (hA : A.length = S.d) :
    toCyclo S M (cycloSq S M A) = toCyclo S M A * toCyclo S M A := by
  rw [cycloSq_eq_mul]; exact toCyclo_mul hv M hA hA
theorem trimVec_length (M : ℕ) (A : List ℕ) : (trimVec M A).length = A.length := by
  simp [trimVec]
theorem toCyclo_trim (S : CycloSpec) (M : ℕ) {A : List ℕ} (hA : A.length = S.d) :
    toCyclo S M (trimVec M A) = toCyclo S M A := by
  unfold toCyclo polyVec
  congr 1
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < A.length := by rw [hA]; exact mem_range.mp hr
  congr 2
  unfold trimVec
  rw [list_getD_map _ _ 0 0 r hr', Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hm := Nat.mod_modEq (A.getD r 0) (2 ^ M)
  have hzm : (((A.getD r 0 % 2 ^ M : ℕ) : ℤ) : ZMod (2 ^ M)) = ((A.getD r 0 : ℤ) : ZMod (2 ^ M)) := by
    exact (ZMod.intCast_eq_intCast_iff _ _ (2 ^ M)).mpr (by exact_mod_cast hm)
  simpa using hzm
noncomputable def reduceCyclo (S : CycloSpec) {M1 M2 : ℕ} (h : M2 ≤ M1) :
    CycloRing S M1 →+* CycloRing S M2 :=
  let redZ : ZMod (2 ^ M1) →+* ZMod (2 ^ M2) := ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ M2))
  let redP : (ZMod (2 ^ M1))[X] →+* (ZMod (2 ^ M2))[X] := Polynomial.mapRingHom redZ
  Ideal.Quotient.lift (Ideal.span ({phiMod S M1} : Set _))
    ((Ideal.Quotient.mk (Ideal.span ({phiMod S M2} : Set _))).comp redP) (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨g, rfl⟩ := hp
      simp only [RingHom.comp_apply, map_mul]
      have hphi : redP (phiMod S M1) = phiMod S M2 := by
        simp only [redP, phiMod, Polynomial.coe_mapRingHom, Polynomial.map_map]
        congr 1
        ext
        simp [redZ]
      rw [hphi]
      have h0 : Ideal.Quotient.mk (Ideal.span ({phiMod S M2} : Set _)) (phiMod S M2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul])
theorem reduceCyclo_toCyclo (S : CycloSpec) {M1 M2 : ℕ} (h : M2 ≤ M1) (v : List ℕ) :
    reduceCyclo S h (toCyclo S M1 v) = toCyclo S M2 v := by
  unfold reduceCyclo toCyclo
  simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_map]
  congr 2
  ext
  simp
theorem toCyclo_tower7 {S : CycloSpec} (hv : validSpec S = true) {prec : ℕ → ℕ} (hdec : Dec7 prec)
    {A : List ℕ} (hA : A.length = S.d) :
    ∀ k, 1 ≤ k → k ≤ 7 →
      ((buildTower7 S prec A).level k).length = S.d ∧
      toCyclo S (prec k) ((buildTower7 S prec A).level k) = (toCyclo S (prec k) A) ^ k := by
  obtain ⟨h76, h65, h54, h43, h32, h21⟩ := hdec
  set a1 := trimVec (prec 1) A
  set a2 := cycloSq S (prec 2) (trimVec (prec 2) a1)
  set a3 := cycloMul S (prec 3) (trimVec (prec 3) a1) (trimVec (prec 3) a2)
  set a4 := cycloSq S (prec 4) (trimVec (prec 4) a2)
  set a5 := cycloMul S (prec 5) (trimVec (prec 5) a2) (trimVec (prec 5) a3)
  set a6 := cycloSq S (prec 6) (trimVec (prec 6) a3)
  set a7 := cycloMul S (prec 7) (trimVec (prec 7) a3) (trimVec (prec 7) a4)
  have la1 : a1.length = S.d := (trimVec_length _ _).trans hA
  have la2 : a2.length = S.d := by
    rw [show a2 = cycloMul S (prec 2) (trimVec (prec 2) a1) (trimVec (prec 2) a1) from cycloSq_eq_mul ..]
    exact (cycloMul_coord_modEq hv _ ((trimVec_length _ _).trans la1) ((trimVec_length _ _).trans la1)).1
  have la3 : a3.length = S.d :=
    (cycloMul_coord_modEq hv _ ((trimVec_length _ _).trans la1) ((trimVec_length _ _).trans la2)).1
  have la4 : a4.length = S.d := by
    rw [show a4 = cycloMul S (prec 4) (trimVec (prec 4) a2) (trimVec (prec 4) a2) from cycloSq_eq_mul ..]
    exact (cycloMul_coord_modEq hv _ ((trimVec_length _ _).trans la2) ((trimVec_length _ _).trans la2)).1
  have la5 : a5.length = S.d :=
    (cycloMul_coord_modEq hv _ ((trimVec_length _ _).trans la2) ((trimVec_length _ _).trans la3)).1
  have la6 : a6.length = S.d := by
    rw [show a6 = cycloMul S (prec 6) (trimVec (prec 6) a3) (trimVec (prec 6) a3) from cycloSq_eq_mul ..]
    exact (cycloMul_coord_modEq hv _ ((trimVec_length _ _).trans la3) ((trimVec_length _ _).trans la3)).1
  have la7 : a7.length = S.d :=
    (cycloMul_coord_modEq hv _ ((trimVec_length _ _).trans la3) ((trimVec_length _ _).trans la4)).1
  have c1 : toCyclo S (prec 1) a1 = toCyclo S (prec 1) A := toCyclo_trim S (prec 1) hA
  have redA1 (m : ℕ) (hm : prec m ≤ prec 1) : toCyclo S (prec m) a1 = toCyclo S (prec m) A := by
    have := congrArg (reduceCyclo S hm) c1
    simpa only [reduceCyclo_toCyclo] using this
  have c2 : toCyclo S (prec 2) a2 = (toCyclo S (prec 2) A) ^ 2 := by
    rw [show a2 = cycloSq S (prec 2) (trimVec (prec 2) a1) from rfl,
      toCyclo_sq hv _ ((trimVec_length _ _).trans la1), toCyclo_trim S _ la1, redA1 2 h21, sq]
  have redA2 (m : ℕ) (hm : prec m ≤ prec 2) : toCyclo S (prec m) a2 = (toCyclo S (prec m) A) ^ 2 := by
    have := congrArg (reduceCyclo S hm) c2
    simpa only [reduceCyclo_toCyclo, map_pow] using this
  have c3 : toCyclo S (prec 3) a3 = (toCyclo S (prec 3) A) ^ 3 := by
    rw [show a3 = cycloMul S (prec 3) (trimVec (prec 3) a1) (trimVec (prec 3) a2) from rfl,
      toCyclo_mul hv _ ((trimVec_length _ _).trans la1) ((trimVec_length _ _).trans la2),
      toCyclo_trim S _ la1, toCyclo_trim S _ la2, redA1 3 (h32.trans h21), redA2 3 h32]
    ring
  have redA3 (m : ℕ) (hm : prec m ≤ prec 3) : toCyclo S (prec m) a3 = (toCyclo S (prec m) A) ^ 3 := by
    have := congrArg (reduceCyclo S hm) c3
    simpa only [reduceCyclo_toCyclo, map_pow] using this
  have c4 : toCyclo S (prec 4) a4 = (toCyclo S (prec 4) A) ^ 4 := by
    rw [show a4 = cycloSq S (prec 4) (trimVec (prec 4) a2) from rfl,
      toCyclo_sq hv _ ((trimVec_length _ _).trans la2), toCyclo_trim S _ la2,
      redA2 4 (h43.trans h32)]
    ring
  have redA4 (m : ℕ) (hm : prec m ≤ prec 4) : toCyclo S (prec m) a4 = (toCyclo S (prec m) A) ^ 4 := by
    have := congrArg (reduceCyclo S hm) c4
    simpa only [reduceCyclo_toCyclo, map_pow] using this
  have c5 : toCyclo S (prec 5) a5 = (toCyclo S (prec 5) A) ^ 5 := by
    rw [show a5 = cycloMul S (prec 5) (trimVec (prec 5) a2) (trimVec (prec 5) a3) from rfl,
      toCyclo_mul hv _ ((trimVec_length _ _).trans la2) ((trimVec_length _ _).trans la3),
      toCyclo_trim S _ la2, toCyclo_trim S _ la3, redA2 5 (h54.trans (h43.trans h32)),
      redA3 5 (h54.trans h43)]
    ring
  have c6 : toCyclo S (prec 6) a6 = (toCyclo S (prec 6) A) ^ 6 := by
    rw [show a6 = cycloSq S (prec 6) (trimVec (prec 6) a3) from rfl,
      toCyclo_sq hv _ ((trimVec_length _ _).trans la3), toCyclo_trim S _ la3,
      redA3 6 (h65.trans (h54.trans h43))]
    ring
  have c7 : toCyclo S (prec 7) a7 = (toCyclo S (prec 7) A) ^ 7 := by
    rw [show a7 = cycloMul S (prec 7) (trimVec (prec 7) a3) (trimVec (prec 7) a4) from rfl,
      toCyclo_mul hv _ ((trimVec_length _ _).trans la3) ((trimVec_length _ _).trans la4),
      toCyclo_trim S _ la3, toCyclo_trim S _ la4, redA3 7 (h76.trans (h65.trans (h54.trans h43))),
      redA4 7 (h76.trans (h65.trans h54))]
    ring
  intro k hk1 hk7
  interval_cases k
  · exact ⟨la1, by simpa [buildTower7, Tower7.level] using c1⟩
  · exact ⟨la2, by simpa [buildTower7, Tower7.level] using c2⟩
  · exact ⟨la3, by simpa [buildTower7, Tower7.level] using c3⟩
  · exact ⟨la4, by simpa [buildTower7, Tower7.level] using c4⟩
  · exact ⟨la5, by simpa [buildTower7, Tower7.level] using c5⟩
  · exact ⟨la6, by simpa [buildTower7, Tower7.level] using c6⟩
  · exact ⟨la7, by simpa [buildTower7, Tower7.level] using c7⟩
theorem monic_quotient_eq {S : CycloSpec} (M : ℕ) {P Q : (ZMod (2 ^ M))[X]}
    (hP : ∀ i, S.d ≤ i → P.coeff i = 0) (hQ : ∀ i, S.d ≤ i → Q.coeff i = 0)
    (heq : Ideal.Quotient.mk (Ideal.span ({phiMod S M} : Set _)) P =
           Ideal.Quotient.mk (Ideal.span ({phiMod S M} : Set _)) Q) : P = Q := by
  by_cases hM : M = 0
  · subst hM
    ext i
    have : Subsingleton (ZMod (2 ^ 0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hmem : P - Q ∈ Ideal.span ({phiMod S M} : Set _) := Ideal.Quotient.eq.mp heq
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hg0 : g = 0 := by
    by_contra hne
    have hm := phiMod_monic S M
    have hdeg : (phiMod S M * g).natDegree = (phiMod S M).natDegree + g.natDegree :=
      hm.natDegree_mul' hne
    rw [phiMod_natDegree S hMpos] at hdeg
    have hcoeff : (P - Q).coeff (S.d + g.natDegree) = 0 := by
      rw [Polynomial.coeff_sub, hP _ (Nat.le_add_right _ _), hQ _ (Nat.le_add_right _ _), sub_zero]
    rw [hg, ← hdeg] at hcoeff
    have hgnz : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hmulnz : (phiMod S M).leadingCoeff * g.leadingCoeff ≠ 0 := by
      rw [hm.leadingCoeff, one_mul]; exact hgnz
    have hlc : (phiMod S M * g).leadingCoeff = g.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul' hmulnz, hm.leadingCoeff, one_mul]
    rw [Polynomial.leadingCoeff] at hlc
    rw [hcoeff] at hlc
    exact hgnz hlc.symm
  rw [hg0, mul_zero] at hg
  exact sub_eq_zero.mp hg
theorem tower7_coord_modEq {S : CycloSpec} (hv : validSpec S = true) {prec : ℕ → ℕ} (hdec : Dec7 prec)
    {A : List ℕ} (hA : A.length = S.d) (AZ : ℤ[X])
    (hAZ_deg : ∀ i, S.d ≤ i → AZ.coeff i = 0)
    (hAZ : ∀ r < S.d, (A.getD r 0 : ℤ) ≡ AZ.coeff r [ZMOD (2 ^ (prec 1) : ℤ)])
    (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (RZ : ℤ[X])
    (hRZ_deg : ∀ i, S.d ≤ i → RZ.coeff i = 0)
    (hRZ : Ideal.Quotient.mk (Ideal.span ({phiPoly S} : Set _)) (AZ ^ k) =
           Ideal.Quotient.mk (Ideal.span ({phiPoly S} : Set _)) RZ) :
    ∀ r < S.d, (((buildTower7 S prec A).level k).getD r 0 : ℤ) ≡ RZ.coeff r [ZMOD (2 ^ (prec k) : ℤ)] := by
  have hk_le : prec k ≤ prec 1 := by
    obtain ⟨h76, h65, h54, h43, h32, h21⟩ := hdec
    interval_cases k <;> omega
  have hpow := (toCyclo_tower7 hv hdec hA k hk1 hk7).2
  let f : ℤ →+* ZMod (2 ^ (prec k)) := Int.castRingHom (ZMod (2 ^ (prec k)))
  let F : ℤ[X] →+* (ZMod (2 ^ (prec k)))[X] := Polynomial.mapRingHom f
  let mkM := Ideal.Quotient.mk (Ideal.span ({phiMod S (prec k)} : Set _))
  have hAeq : F (polyVec S.d A) = F AZ := by
    ext i
    simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    by_cases hi : i < S.d
    · unfold polyVec
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]
      simp only [mem_range.mpr hi, ite_true]
      have hm := (hAZ i hi).of_dvd (pow_dvd_pow (2 : ℤ) hk_le)
      exact (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (prec k))).mpr (by exact_mod_cast hm)
    · unfold polyVec
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]
      simp only [mem_range, hi, ite_false, hAZ_deg i (Nat.le_of_not_lt hi)]
  have hRZ_mod : mkM (F (AZ ^ k)) = mkM (F RZ) := by
    have hmem : AZ ^ k - RZ ∈ Ideal.span ({phiPoly S} : Set _) := Ideal.Quotient.eq.mp hRZ
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨F g, ?_⟩
    rw [← map_sub, hg, map_mul]
    rfl
  have hQeq : mkM (F (polyVec S.d ((buildTower7 S prec A).level k))) = mkM (F RZ) := by
    change toCyclo S (prec k) ((buildTower7 S prec A).level k) = _
    rw [hpow]
    unfold toCyclo
    change (mkM (F (polyVec S.d A))) ^ k = mkM (F RZ)
    rw [hAeq, ← map_pow, ← map_pow, hRZ_mod]
  have hPeq : F (polyVec S.d ((buildTower7 S prec A).level k)) = F RZ := by
    refine monic_quotient_eq (prec k) ?_ ?_ hQeq
    · intro i hi
      simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map, polyVec,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]
      simp [mem_range, show ¬ i < S.d by omega]
    · intro i hi
      simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hRZ_deg i hi, map_zero]
  intro r hr
  have hc := congrArg (fun p : (ZMod (2 ^ (prec k)))[X] => p.coeff r) hPeq
  simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map, polyVec,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_ite_eq (range S.d) r] at hc
  simp only [mem_range.mpr hr, ite_true] at hc
  have hz := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (prec k))).mp hc
  exact_mod_cast hz
def smVal (x : Bool × ℕ) : ℤ :=
  if x.1 then -(x.2 : ℤ) else (x.2 : ℤ)
def listDotSMZ : List ℤ → List (Bool × ℕ) → ℤ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c * smVal v + listDotSMZ cs vs
private theorem listDotSMZ_eq_sum : ∀ (cs : List ℤ) (vs : List (Bool × ℕ)),
    cs.length = vs.length →
    listDotSMZ cs vs = ∑ i ∈ range cs.length, cs.getD i 0 * smVal (vs.getD i (false, 0))
  | [], [], _ => by simp [listDotSMZ]
  | c :: cs, v :: vs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [listDotSMZ, listDotSMZ_eq_sum cs vs hlen, List.length_cons, Finset.sum_range_succ']
    simp [List.getD]
    ring
theorem evalSigned_spec (cs : List ℤ) (vs : List ℕ) :
    smVal (evalSigned cs vs) = listDotNatZ cs vs := by
  unfold evalSigned smVal
  set pn := dotPN cs vs 0 0
  have hpn : (pn.1 : ℤ) - (pn.2 : ℤ) = listDotNatZ cs vs := by
    have := dotPN_spec cs vs 0 0
    simpa [pn] using this
  by_cases hle : pn.2 ≤ pn.1
  · simp only [hle, ite_true, Bool.false_eq_true, ite_false]
    rw [Nat.cast_sub hle, hpn]
  · simp only [hle, ite_false, ite_true]
    have hlt : pn.1 ≤ pn.2 := by omega
    rw [Nat.cast_sub hlt]
    linarith
private theorem dotSignedProd_spec : ∀ (cs : List ℤ) (vs : List (Bool × ℕ)) (p n : ℕ),
    ((dotSignedProd cs vs p n).1 : ℤ) - ((dotSignedProd cs vs p n).2 : ℤ) =
      (p : ℤ) - (n : ℤ) + listDotSMZ cs vs
  | [], _, p, n => by simp [dotSignedProd, listDotSMZ]
  | _ :: _, [], p, n => by simp [dotSignedProd, listDotSMZ]
  | c :: cs, (neg, v) :: vs, p, n => by
    unfold dotSignedProd listDotSMZ
    by_cases hc0 : c = 0
    · simp only [hc0, ite_true, zero_mul, zero_add]
      exact dotSignedProd_spec cs vs p n
    · simp only [hc0, ite_false]
      by_cases hpos : 0 < c
      · simp only [hpos, ite_true]
        cases neg
        · simp only [Bool.false_eq_true, ite_false, smVal]
          rw [dotSignedProd_spec cs vs _ n]
          by_cases hc1 : c = 1
          · subst hc1; simp only [ite_true, Nat.cast_add]; ring
          · simp only [hc1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hpos.le]; ring
        · simp only [ite_true, smVal]
          rw [dotSignedProd_spec cs vs p _]
          by_cases hc1 : c = 1
          · subst hc1; simp only [ite_true, Nat.cast_add]; ring
          · simp only [hc1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hpos.le]; ring
      · simp only [hpos, ite_false]
        have hneg : 0 ≤ -c := by omega
        cases neg
        · simp only [Bool.false_eq_true, ite_false, smVal]
          rw [dotSignedProd_spec cs vs p _]
          by_cases hcm1 : c = -1
          · subst hcm1; simp only [ite_true, Nat.cast_add]; ring
          · simp only [hcm1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hneg]; ring
        · simp only [ite_true, smVal]
          rw [dotSignedProd_spec cs vs _ n]
          by_cases hcm1 : c = -1
          · subst hcm1; simp only [ite_true, Nat.cast_add]; ring
          · simp only [hcm1, ite_false, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hneg]; ring
private theorem dotSignedProd_mod_spec (M2 : ℕ) (cs : List ℤ) (vs : List (Bool × ℕ)) :
    let pn := dotSignedProd cs vs 0 0
    let pm := pn.1 &&& ((1 <<< M2) - 1)
    let nm := pn.2 &&& ((1 <<< M2) - 1)
    let val := if nm ≤ pm then pm - nm else (1 <<< M2) + pm - nm
    val < 2 ^ M2 ∧ (val : ℤ) ≡ listDotSMZ cs vs [ZMOD (2 ^ M2 : ℤ)] := by
  dsimp only
  set pn := dotSignedProd cs vs 0 0
  have hpm : pn.1 &&& ((1 <<< M2) - 1) = pn.1 % (2 ^ M2) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hnm : pn.2 &&& ((1 <<< M2) - 1) = pn.2 % (2 ^ M2) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rw [hpm, hnm, Nat.one_shiftLeft]
  have hplt : pn.1 % 2 ^ M2 < 2 ^ M2 := Nat.mod_lt _ (Nat.two_pow_pos M2)
  have hnlt : pn.2 % 2 ^ M2 < 2 ^ M2 := Nat.mod_lt _ (Nat.two_pow_pos M2)
  have hpn : (pn.1 : ℤ) - (pn.2 : ℤ) = listDotSMZ cs vs := by
    have := dotSignedProd_spec cs vs 0 0
    simpa [pn] using this
  have hpmZ : ((pn.1 % 2 ^ M2 : ℕ) : ℤ) ≡ (pn.1 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    have := Nat.mod_modEq pn.1 (2 ^ M2)
    exact_mod_cast this
  have hnmZ : ((pn.2 % 2 ^ M2 : ℕ) : ℤ) ≡ (pn.2 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    have := Nat.mod_modEq pn.2 (2 ^ M2)
    exact_mod_cast this
  by_cases hle : pn.2 % 2 ^ M2 ≤ pn.1 % 2 ^ M2
  · simp only [hle, ite_true]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hle, ← hpn]
    exact hpmZ.sub hnmZ
  · simp only [hle, ite_false]
    refine ⟨by omega, ?_⟩
    have hle2 : pn.2 % 2 ^ M2 ≤ 2 ^ M2 + pn.1 % 2 ^ M2 := by omega
    rw [Nat.cast_sub hle2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← hpn]
    have hstep : (2 : ℤ) ^ M2 + ((pn.1 % 2 ^ M2 : ℕ) : ℤ) - ((pn.2 % 2 ^ M2 : ℕ) : ℤ) ≡
        ((pn.1 % 2 ^ M2 : ℕ) : ℤ) - ((pn.2 % 2 ^ M2 : ℕ) : ℤ) [ZMOD (2 ^ M2 : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    exact hstep.trans (hpmZ.sub hnmZ)
private theorem smMul_modEq (M2 : ℕ) (a b : Bool × ℕ) :
    smVal (a.1 != b.1, (a.2 * b.2) &&& ((1 <<< M2) - 1)) ≡ smVal a * smVal b [ZMOD (2 ^ M2 : ℤ)] := by
  have hland : (a.2 * b.2) &&& ((1 <<< M2) - 1) = (a.2 * b.2) % 2 ^ M2 := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : (((a.2 * b.2) % 2 ^ M2 : ℕ) : ℤ) ≡ (a.2 : ℤ) * (b.2 : ℤ) [ZMOD (2 ^ M2 : ℤ)] := by
    have := Nat.mod_modEq (a.2 * b.2) (2 ^ M2)
    exact_mod_cast this
  rcases a with ⟨sa, va⟩
  rcases b with ⟨sb, vb⟩
  rw [hland]
  cases sa <;> cases sb <;> simp only [smVal, bne_self_eq_false, Bool.false_bne, Bool.bne_false,
    Bool.false_eq_true, ite_true, ite_false]
  · exact hmod
  · simpa only [mul_neg] using hmod.neg
  · simpa only [neg_mul] using hmod.neg
  · simpa only [neg_mul_neg] using hmod
theorem cycloMulSM_coord_modEq {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A B : List ℕ} (hA : A.length = S.d) (hB : B.length = S.d) :
    (cycloMulSM S M A B).length = S.d ∧
    ∀ r < S.d, (cycloMulSM S M A B).getD r 0 < 2 ^ M ∧
      (((cycloMulSM S M A B).getD r 0 : ℕ) : ℤ) ≡
        ∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)
        [ZMOD (2 ^ M : ℤ)] := by
  obtain ⟨hd, hdOdd, hodd, hpts, hphi, hcomb, hrowLen, hmat⟩ := validSpec_unpack hv
  set m := 2 * S.d - 1
  set M2 := M + S.sh
  set mask2 := (1 <<< M2) - 1
  set inv := if S.dOdd = 1 then 0 else invTwoPowMod S.dOdd M2
  set rows := S.pts.map (evalRow S.d)
  set evA := rows.map (fun r => evalSigned r A)
  set evB := rows.map (fun r => evalSigned r B)
  set cs := List.zipWith (fun a b => (a.1 != b.1, (a.2 * b.2) &&& mask2)) evA evB
  have hrowsLen : rows.length = m := by simp [rows, hpts, m]
  have hevALen : evA.length = m := by simp [evA, hrowsLen]
  have hevBLen : evB.length = m := by simp [evB, hrowsLen]
  have hcsLen : cs.length = m := by simp [cs, hevALen, hevBLen]
  have hevA : ∀ t < m, smVal (evA.getD t (false, 0)) =
      ∑ a ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ a * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - a)) *
        (A.getD a 0 : ℤ) := by
    intro t ht
    have ht' : t < S.pts.length := by omega
    have hrow : rows.getD t [] = evalRow S.d (S.pts.getD t (0, 0)) :=
      list_getD_map _ _ (0, 0) [] t ht'
    have hg : evA.getD t (false, 0) = evalSigned (evalRow S.d (S.pts.getD t (0, 0))) A := by
      rw [← hrow]
      exact list_getD_map _ _ [] (false, 0) t (by omega)
    rw [hg, evalSigned_spec]
    have hlen : (evalRow S.d (S.pts.getD t (0, 0))).length = A.length := by
      simp [evalRow, hA]
    rw [listDotNatZ_eq_sum _ _ hlen]
    simp only [evalRow, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < S.d := mem_range.mp ha
    rw [list_getD_map _ _ 0 0 a (by simpa using ha'), list_getD_range S.d a ha']
  have hevB : ∀ t < m, smVal (evB.getD t (false, 0)) =
      ∑ b ∈ range S.d, ((S.pts.getD t (0, 0)).1 ^ b * (S.pts.getD t (0, 0)).2 ^ (S.d - 1 - b)) *
        (B.getD b 0 : ℤ) := by
    intro t ht
    have ht' : t < S.pts.length := by omega
    have hrow : rows.getD t [] = evalRow S.d (S.pts.getD t (0, 0)) :=
      list_getD_map _ _ (0, 0) [] t ht'
    have hg : evB.getD t (false, 0) = evalSigned (evalRow S.d (S.pts.getD t (0, 0))) B := by
      rw [← hrow]
      exact list_getD_map _ _ [] (false, 0) t (by omega)
    rw [hg, evalSigned_spec]
    have hlen : (evalRow S.d (S.pts.getD t (0, 0))).length = B.length := by
      simp [evalRow, hB]
    rw [listDotNatZ_eq_sum _ _ hlen]
    simp only [evalRow, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < S.d := mem_range.mp hb
    rw [list_getD_map _ _ 0 0 b (by simpa using hb'), list_getD_range S.d b hb']
  have hcs : ∀ t < m, smVal (cs.getD t (false, 0)) ≡
      ∑ a ∈ range S.d, ∑ b ∈ range S.d,
        ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) *
          ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) [ZMOD (2 ^ M2 : ℤ)] := by
    intro t ht
    have hg : cs.getD t (false, 0) =
        ((evA.getD t (false, 0)).1 != (evB.getD t (false, 0)).1,
          ((evA.getD t (false, 0)).2 * (evB.getD t (false, 0)).2) &&& mask2) :=
      list_getD_zipWith _ _ _ (false, 0) (false, 0) (false, 0) t (by omega) (by omega)
    rw [hg]
    refine (smMul_modEq M2 (evA.getD t (false, 0)) (evB.getD t (false, 0))).trans ?_
    rw [hevA t ht, hevB t ht]
    refine intModEq_of_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a < S.d := mem_range.mp ha
    have hb' : b < S.d := mem_range.mp hb
    have hexp : S.d - 1 - a + (S.d - 1 - b) = 2 * S.d - 2 - (a + b) := by omega
    rw [pow_add, ← hexp, pow_add]
    ring
  refine ⟨by simp [cycloMulSM, interpSignedDiv, hcomb], ?_⟩
  intro r hr
  have hout : (cycloMulSM S M A B).getD r 0 =
      exactDivOdd M2 S.sh S.dOdd inv
        (let pn := dotSignedProd (S.combMat.getD r []) cs 0 0
         let pm := pn.1 &&& mask2
         let nm := pn.2 &&& mask2
         if nm ≤ pm then pm - nm else (1 <<< M2) + pm - nm) := by
    change (interpSignedDiv M2 mask2 S.sh S.dOdd inv S.combMat cs).getD r 0 = _
    exact list_getD_map _ _ [] 0 r (by omega)
  rw [hout]
  have hinvSpec : S.dOdd ≠ 1 → 2 ^ M2 * inv ≡ 1 [MOD S.dOdd] := by
    intro hne; dsimp [inv]; rw [ite_eq_right hne]; exact invTwoPowMod_spec hodd M2
  obtain ⟨hxlt, hxmod⟩ := dotSignedProd_mod_spec M2 (S.combMat.getD r []) cs
  have hdotEq : listDotSMZ (S.combMat.getD r []) cs =
      ∑ t ∈ range m, (S.combMat.getD r []).getD t 0 * smVal (cs.getD t (false, 0)) := by
    rw [listDotSMZ_eq_sum _ _ (by rw [hrowLen r hr, hcsLen]), hrowLen r hr]
  have hsumMod : (∑ t ∈ range m, (S.combMat.getD r []).getD t 0 * smVal (cs.getD t (false, 0))) ≡
      ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) *
        (∑ a ∈ range S.d, ∑ b ∈ range S.d,
          (redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ))
      [ZMOD (2 ^ M2 : ℤ)] := by
    have hstep : (∑ t ∈ range m, (S.combMat.getD r []).getD t 0 * smVal (cs.getD t (false, 0))) ≡
        ∑ t ∈ range m, (S.combMat.getD r []).getD t 0 *
          (∑ a ∈ range S.d, ∑ b ∈ range S.d,
            ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b))) *
              ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ))) [ZMOD (2 ^ M2 : ℤ)] :=
      Int.ModEq.sum fun t ht => (hcs t (mem_range.mp ht)).mul_left _
    refine hstep.trans (intModEq_of_eq ?_)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a + b < 2 * S.d - 1 := by
      have := mem_range.mp ha; have := mem_range.mp hb; omega
    have hmab := hmat r hr (a + b) hab
    calc
      ∑ t ∈ range m, (S.combMat.getD r []).getD t 0 *
          ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b)) *
            ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)))
        = (∑ t ∈ range m, (S.combMat.getD r []).getD t 0 *
            ((S.pts.getD t (0, 0)).1 ^ (a + b) * (S.pts.getD t (0, 0)).2 ^ (2 * S.d - 2 - (a + b)))) *
            ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) * (redCol S.d S.phiCoeffs (a + b)).getD r 0 *
            ((A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) := by rw [hmab]
      _ = ((2 ^ S.sh * S.dOdd : ℕ) : ℤ) *
            ((redCol S.d S.phiCoeffs (a + b)).getD r 0 * (A.getD a 0 : ℤ) * (B.getD b 0 : ℤ)) := by ring
  exact exactDivOdd_spec hdOdd hodd hinvSpec hxlt (hxmod.trans (hdotEq ▸ hsumMod))
theorem cycloSqSM_eq_mulSM (S : CycloSpec) (M : ℕ) (A : List ℕ) :
    cycloSqSM S M A = cycloMulSM S M A A := by
  unfold cycloSqSM cycloMulSM
  dsimp only
  have hzip : ∀ (l : List (Bool × ℕ)) (f : Bool × ℕ → Bool × ℕ → Bool × ℕ),
      List.zipWith f l l = l.map (fun a => f a a) := by
    intro l f; induction l with
    | nil => rfl
    | cons x xs ih => simp
  rw [hzip]
  have hbne : ∀ a : Bool × ℕ, (a.1 != a.1) = false := fun a => by cases a.1 <;> rfl
  simp only [hbne]
theorem cycloMulSM_eq_cycloMul {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A B : List ℕ} (hA : A.length = S.d) (hB : B.length = S.d) :
    cycloMulSM S M A B = cycloMul S M A B := by
  obtain ⟨hlSM, hcSM⟩ := cycloMulSM_coord_modEq hv M hA hB
  obtain ⟨hl, hc⟩ := cycloMul_coord_modEq hv M hA hB
  refine List.ext_getElem (hlSM.trans hl.symm) fun r hr1 hr2 => ?_
  have hr : r < S.d := hlSM ▸ hr1
  obtain ⟨hlt1, hmod1⟩ := hcSM r hr
  obtain ⟨hlt2, hmod2⟩ := hc r hr
  have hg1 : (cycloMulSM S M A B).getD r 0 = (cycloMulSM S M A B)[r] := by
    simp [List.getD, hr1]
  have hg2 : (cycloMul S M A B).getD r 0 = (cycloMul S M A B)[r] := by
    simp [List.getD, hr2]
  rw [hg1] at hlt1 hmod1
  rw [hg2] at hlt2 hmod2
  have heqMod : ((cycloMulSM S M A B)[r] : ℤ) ≡ ((cycloMul S M A B)[r] : ℤ) [ZMOD (2 ^ M : ℤ)] :=
    hmod1.trans hmod2.symm
  have hnatMod : (cycloMulSM S M A B)[r] ≡ (cycloMul S M A B)[r] [MOD 2 ^ M] := by
    exact_mod_cast heqMod
  change (cycloMulSM S M A B)[r] % 2 ^ M = (cycloMul S M A B)[r] % 2 ^ M at hnatMod
  rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnatMod
theorem toCyclo_mulSM {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A B : List ℕ} (hA : A.length = S.d) (hB : B.length = S.d) :
    toCyclo S M (cycloMulSM S M A B) = toCyclo S M A * toCyclo S M B := by
  rw [cycloMulSM_eq_cycloMul hv M hA hB]
  exact toCyclo_mul hv M hA hB
theorem toCyclo_sqSM {S : CycloSpec} (hv : validSpec S = true) (M : ℕ)
    {A : List ℕ} (hA : A.length = S.d) :
    toCyclo S M (cycloSqSM S M A) = toCyclo S M A * toCyclo S M A := by
  rw [cycloSqSM_eq_mulSM]
  exact toCyclo_mulSM hv M hA hA
theorem toCyclo_tower7SM {S : CycloSpec} (hv : validSpec S = true) {prec : ℕ → ℕ} (hdec : Dec7 prec)
    {A : List ℕ} (hA : A.length = S.d) :
    ∀ k, 1 ≤ k → k ≤ 7 →
      ((buildTower7SM S prec A).level k).length = S.d ∧
      toCyclo S (prec k) ((buildTower7SM S prec A).level k) = (toCyclo S (prec k) A) ^ k := by
  obtain ⟨h76, h65, h54, h43, h32, h21⟩ := hdec
  set a1 := A
  set a2 := cycloSqSM S (prec 2) a1
  set a3 := cycloMulSM S (prec 3) a1 (trimVec (prec 3) a2)
  set a4 := cycloSqSM S (prec 4) (trimVec (prec 4) a2)
  set a5 := cycloMulSM S (prec 5) (trimVec (prec 5) a2) (trimVec (prec 5) a3)
  set a6 := cycloSqSM S (prec 6) (trimVec (prec 6) a3)
  set a7 := cycloMulSM S (prec 7) (trimVec (prec 7) a3) (trimVec (prec 7) a4)
  have la1 : a1.length = S.d := hA
  have la2 : a2.length = S.d := by
    rw [show a2 = cycloMulSM S (prec 2) a1 a1 from cycloSqSM_eq_mulSM ..]
    exact (cycloMulSM_coord_modEq hv _ la1 la1).1
  have la3 : a3.length = S.d :=
    (cycloMulSM_coord_modEq hv _ la1 ((trimVec_length _ _).trans la2)).1
  have la4 : a4.length = S.d := by
    rw [show a4 = cycloMulSM S (prec 4) (trimVec (prec 4) a2) (trimVec (prec 4) a2) from cycloSqSM_eq_mulSM ..]
    exact (cycloMulSM_coord_modEq hv _ ((trimVec_length _ _).trans la2) ((trimVec_length _ _).trans la2)).1
  have la5 : a5.length = S.d :=
    (cycloMulSM_coord_modEq hv _ ((trimVec_length _ _).trans la2) ((trimVec_length _ _).trans la3)).1
  have la6 : a6.length = S.d := by
    rw [show a6 = cycloMulSM S (prec 6) (trimVec (prec 6) a3) (trimVec (prec 6) a3) from cycloSqSM_eq_mulSM ..]
    exact (cycloMulSM_coord_modEq hv _ ((trimVec_length _ _).trans la3) ((trimVec_length _ _).trans la3)).1
  have la7 : a7.length = S.d :=
    (cycloMulSM_coord_modEq hv _ ((trimVec_length _ _).trans la3) ((trimVec_length _ _).trans la4)).1
  have c1 : toCyclo S (prec 1) a1 = toCyclo S (prec 1) A := rfl
  have c2 : toCyclo S (prec 2) a2 = (toCyclo S (prec 2) A) ^ 2 := by
    rw [show a2 = cycloSqSM S (prec 2) a1 from rfl, toCyclo_sqSM hv _ la1, sq]
  have redA2 (m : ℕ) (hm : prec m ≤ prec 2) : toCyclo S (prec m) a2 = (toCyclo S (prec m) A) ^ 2 := by
    have := congrArg (reduceCyclo S hm) c2
    simpa only [reduceCyclo_toCyclo, map_pow] using this
  have c3 : toCyclo S (prec 3) a3 = (toCyclo S (prec 3) A) ^ 3 := by
    rw [show a3 = cycloMulSM S (prec 3) a1 (trimVec (prec 3) a2) from rfl,
      toCyclo_mulSM hv _ la1 ((trimVec_length _ _).trans la2),
      toCyclo_trim S _ la2, redA2 3 h32]
    ring
  have redA3 (m : ℕ) (hm : prec m ≤ prec 3) : toCyclo S (prec m) a3 = (toCyclo S (prec m) A) ^ 3 := by
    have := congrArg (reduceCyclo S hm) c3
    simpa only [reduceCyclo_toCyclo, map_pow] using this
  have c4 : toCyclo S (prec 4) a4 = (toCyclo S (prec 4) A) ^ 4 := by
    rw [show a4 = cycloSqSM S (prec 4) (trimVec (prec 4) a2) from rfl,
      toCyclo_sqSM hv _ ((trimVec_length _ _).trans la2), toCyclo_trim S _ la2,
      redA2 4 (h43.trans h32)]
    ring
  have redA4 (m : ℕ) (hm : prec m ≤ prec 4) : toCyclo S (prec m) a4 = (toCyclo S (prec m) A) ^ 4 := by
    have := congrArg (reduceCyclo S hm) c4
    simpa only [reduceCyclo_toCyclo, map_pow] using this
  have c5 : toCyclo S (prec 5) a5 = (toCyclo S (prec 5) A) ^ 5 := by
    rw [show a5 = cycloMulSM S (prec 5) (trimVec (prec 5) a2) (trimVec (prec 5) a3) from rfl,
      toCyclo_mulSM hv _ ((trimVec_length _ _).trans la2) ((trimVec_length _ _).trans la3),
      toCyclo_trim S _ la2, toCyclo_trim S _ la3, redA2 5 (h54.trans (h43.trans h32)),
      redA3 5 (h54.trans h43)]
    ring
  have c6 : toCyclo S (prec 6) a6 = (toCyclo S (prec 6) A) ^ 6 := by
    rw [show a6 = cycloSqSM S (prec 6) (trimVec (prec 6) a3) from rfl,
      toCyclo_sqSM hv _ ((trimVec_length _ _).trans la3), toCyclo_trim S _ la3,
      redA3 6 (h65.trans (h54.trans h43))]
    ring
  have c7 : toCyclo S (prec 7) a7 = (toCyclo S (prec 7) A) ^ 7 := by
    rw [show a7 = cycloMulSM S (prec 7) (trimVec (prec 7) a3) (trimVec (prec 7) a4) from rfl,
      toCyclo_mulSM hv _ ((trimVec_length _ _).trans la3) ((trimVec_length _ _).trans la4),
      toCyclo_trim S _ la3, toCyclo_trim S _ la4, redA3 7 (h76.trans (h65.trans (h54.trans h43))),
      redA4 7 (h76.trans (h65.trans h54))]
    ring
  intro k hk1 hk7
  interval_cases k
  · exact ⟨la1, by simp [buildTower7SM, Tower7.level]⟩
  · exact ⟨la2, by simpa [buildTower7SM, Tower7.level] using c2⟩
  · exact ⟨la3, by simpa [buildTower7SM, Tower7.level] using c3⟩
  · exact ⟨la4, by simpa [buildTower7SM, Tower7.level] using c4⟩
  · exact ⟨la5, by simpa [buildTower7SM, Tower7.level] using c5⟩
  · exact ⟨la6, by simpa [buildTower7SM, Tower7.level] using c6⟩
  · exact ⟨la7, by simpa [buildTower7SM, Tower7.level] using c7⟩
theorem tower7SM_coord_modEq {S : CycloSpec} (hv : validSpec S = true) {prec : ℕ → ℕ} (hdec : Dec7 prec)
    {A : List ℕ} (hA : A.length = S.d) (AZ : ℤ[X])
    (hAZ_deg : ∀ i, S.d ≤ i → AZ.coeff i = 0)
    (hAZ : ∀ r < S.d, (A.getD r 0 : ℤ) ≡ AZ.coeff r [ZMOD (2 ^ (prec 1) : ℤ)])
    (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (RZ : ℤ[X])
    (hRZ_deg : ∀ i, S.d ≤ i → RZ.coeff i = 0)
    (hRZ : Ideal.Quotient.mk (Ideal.span ({phiPoly S} : Set _)) (AZ ^ k) =
           Ideal.Quotient.mk (Ideal.span ({phiPoly S} : Set _)) RZ) :
    ∀ r < S.d, (((buildTower7SM S prec A).level k).getD r 0 : ℤ) ≡ RZ.coeff r [ZMOD (2 ^ (prec k) : ℤ)] := by
  have hk_le : prec k ≤ prec 1 := by
    obtain ⟨h76, h65, h54, h43, h32, h21⟩ := hdec
    interval_cases k <;> omega
  have hpow := (toCyclo_tower7SM hv hdec hA k hk1 hk7).2
  let f : ℤ →+* ZMod (2 ^ (prec k)) := Int.castRingHom (ZMod (2 ^ (prec k)))
  let F : ℤ[X] →+* (ZMod (2 ^ (prec k)))[X] := Polynomial.mapRingHom f
  let mkM := Ideal.Quotient.mk (Ideal.span ({phiMod S (prec k)} : Set _))
  have hAeq : F (polyVec S.d A) = F AZ := by
    ext i
    simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    by_cases hi : i < S.d
    · unfold polyVec
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]
      simp only [mem_range.mpr hi, ite_true]
      have hm := (hAZ i hi).of_dvd (pow_dvd_pow (2 : ℤ) hk_le)
      exact (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (prec k))).mpr (by exact_mod_cast hm)
    · unfold polyVec
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]
      simp only [mem_range, hi, ite_false, hAZ_deg i (Nat.le_of_not_lt hi)]
  have hRZ_mod : mkM (F (AZ ^ k)) = mkM (F RZ) := by
    have hmem : AZ ^ k - RZ ∈ Ideal.span ({phiPoly S} : Set _) := Ideal.Quotient.eq.mp hRZ
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨F g, ?_⟩
    rw [← map_sub, hg, map_mul]
    rfl
  have hQeq : mkM (F (polyVec S.d ((buildTower7SM S prec A).level k))) = mkM (F RZ) := by
    change toCyclo S (prec k) ((buildTower7SM S prec A).level k) = _
    rw [hpow]
    unfold toCyclo
    change (mkM (F (polyVec S.d A))) ^ k = mkM (F RZ)
    rw [hAeq, ← map_pow, ← map_pow, hRZ_mod]
  have hPeq : F (polyVec S.d ((buildTower7SM S prec A).level k)) = F RZ := by
    refine monic_quotient_eq (prec k) ?_ ?_ hQeq
    · intro i hi
      simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map, polyVec,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range S.d) i]
      simp [mem_range, show ¬ i < S.d by omega]
    · intro i hi
      simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hRZ_deg i hi, map_zero]
  intro r hr
  have hc := congrArg (fun p : (ZMod (2 ^ (prec k)))[X] => p.coeff r) hPeq
  simp only [F, Polynomial.coe_mapRingHom, Polynomial.coeff_map, polyVec,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_ite_eq (range S.d) r] at hc
  simp only [mem_range.mpr hr, ite_true] at hc
  have hz := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (prec k))).mp hc
  exact_mod_cast hz
end CycloToom
end Cyclo43
