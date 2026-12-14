import Conjectures.LonelyRunner.Grid443WindowCountAndPhaseReflection
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

namespace Grid443Cert

/-! ### Part 1: Fast Kernel-Evaluable Base-128 SIMD Verifier -/

def powFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n == 0 then 1
    else
      let half := powFuel fuel b (n / 2)
      if n % 2 == 0 then half * half else half * half * b

def B443 : ℕ := powFuel 10 128 443
def MASK443 : ℕ := B443 - 1
def B43 : ℕ := powFuel 10 128 43
def B42 : ℕ := powFuel 10 128 42
def MASK42 : ℕ := B42 - 1
def ALL_ONES : ℕ := (B443 - 1) / 127
def W43 : ℕ := (B43 - 1) / 127
def TOP_MASK : ℕ := 64 * ALL_ONES
def SH443 : ℕ := 7 * 443
def SH42 : ℕ := 7 * 42
def SH442 : ℕ := 7 * 442

def rot (m r : ℕ) : ℕ :=
  let r' := r % 443
  if r' == 0 then m
  else ((m <<< (7 * r')) &&& MASK443) ||| (m >>> (7 * (443 - r')))

def winVec (f : ℕ) : ℕ :=
  let f2 := f ||| ((f &&& MASK42) <<< SH443)
  ((f2 * W43) >>> SH42) &&& MASK443

def popcnt (f : ℕ) : ℕ :=
  ((f * ALL_ONES) >>> SH442) &&& 127

def allGe (q w : ℕ) : Bool :=
  (((q + (64 - w) * ALL_ONES) &&& TOP_MASK) == TOP_MASK)

def findW (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => if allGe q (w + 1) then w + 1 else findW q w

def mkStripAux (step : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, pos, acc =>
    mkStripAux step k ((pos + step) % 443) (acc ||| (1 <<< (7 * pos)))

def mkStrip (step len : ℕ) : ℕ :=
  mkStripAux (step % 443) len 0 0

def maskNotA : ℕ := ALL_ONES - W43
def AB_VEC : ℕ := winVec (mkStrip 133 43)
def AC_VEC : ℕ := winVec (mkStrip 165 43)

def minSlotAux (vec : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, cur => cur
  | k + 1, pos, cur =>
    let v := (vec >>> (7 * pos)) &&& 127
    let cur' := if v < cur then v else cur
    minSlotAux vec k ((pos + 1) % 443) cur'

def minSlot (vec start len : ℕ) : ℕ :=
  minSlotAux vec len (start % 443) 43

structure DirData where
  d : ℕ
  dA : ℕ
  cB : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b5 : ℕ
  cC : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  c12 : ℕ

def mkDirData (d : ℕ) : DirData :=
  let cB := (d * 10) % 443
  let cC := (d * 196) % 443
  { d := d
    dA := mkStrip d 43
    cB := cB
    b1 := mkStrip cB 43, b2 := mkStrip cB 42, b3 := mkStrip cB 41, b5 := mkStrip cB 39
    cC := cC
    c1 := mkStrip cC 43, c2 := mkStrip cC 42, c3 := mkStrip cC 41, c4 := mkStrip cC 40,
    c5 := mkStrip cC 39, c6 := mkStrip cC 38, c7 := mkStrip cC 37, c8 := mkStrip cC 36,
    c9 := mkStrip cC 35, c10 := mkStrip cC 34, c11 := mkStrip cC 33, c12 := mkStrip cC 32 }

def DirData.getB (dd : DirData) : ℕ → ℕ
  | 1 => dd.b1 | 2 => dd.b2 | 3 => dd.b3 | 5 => dd.b5 | ds => mkStrip dd.cB (44 - ds)

def DirData.getC (dd : DirData) : ℕ → ℕ
  | 1 => dd.c1 | 2 => dd.c2 | 3 => dd.c3 | 4 => dd.c4 | 5 => dd.c5 | 6 => dd.c6
  | 7 => dd.c7 | 8 => dd.c8 | 9 => dd.c9 | 10 => dd.c10 | 11 => dd.c11 | 12 => dd.c12
  | dt => mkStrip dd.cC (44 - dt)

def baseDir1 : DirData := mkDirData 1

def blocksData : List (List DirData) :=
  [ [mkDirData 161, mkDirData 121],
    [mkDirData 154, mkDirData 135],
    [mkDirData 200, mkDirData 43],
    [mkDirData 20,  mkDirData 40],
    [mkDirData 21,  mkDirData 42],
    [mkDirData 91,  mkDirData 182],
    [mkDirData 68],
    [mkDirData 69],
    [mkDirData 116],
    [mkDirData 173],
    [mkDirData 196],
    [mkDirData 202],
    [mkDirData 205] ]

structure RowDir where
  dAB : ℕ
  dd : DirData

def mkRowBlocks (sHi ds : ℕ) : List (List RowDir) :=
  blocksData.map fun blk => blk.map fun dd =>
    { dAB := dd.dA ||| rot (dd.getB ds) (sHi * dd.cB), dd := dd }

def checkRowBlocks (tHi dt budget : ℕ) : List (List RowDir) → ℕ → Bool
  | [], _ => true
  | blk :: rest, defic =>
    let w := blk.foldl (fun cap rd =>
      let f := rd.dAB ||| rot (rd.dd.getC dt) (tHi * rd.dd.cC)
      findW (winVec f) cap) 8
    let defic' := defic + (8 - w)
    if defic' <= budget then
      checkRowBlocks tHi dt budget rest defic'
    else false

def checkRowLeaf (mAB bMinNotA : ℕ) (rowBlks : List (List RowDir)) (t0 dt : ℕ) : Bool :=
  let tHi := (t0 + dt - 1) % 443
  let mAC := minSlot AC_VEC t0 dt
  let cMin := rot (baseDir1.getC dt) (tHi * 196)
  let bcOutA := popcnt (bMinNotA &&& cMin)
  let dropLb := mAB + mAC + bcOutA
  if dropLb < 4 then false
  else checkRowBlocks tHi dt (dropLb - 4) rowBlks 0

def checkFullBlocks (sHi ds tHi dt budget : ℕ) : List (List DirData) → ℕ → Bool
  | [], _ => true
  | blk :: rest, defic =>
    let w := blk.foldl (fun cap dd =>
      let f := dd.dA ||| rot (dd.getB ds) (sHi * dd.cB) ||| rot (dd.getC dt) (tHi * dd.cC)
      findW (winVec f) cap) 8
    let defic' := defic + (8 - w)
    if defic' <= budget then
      checkFullBlocks sHi ds tHi dt budget rest defic'
    else false

def checkFullBox (s0 ds t0 dt : ℕ) : Bool :=
  let sHi := (s0 + ds - 1) % 443
  let tHi := (t0 + dt - 1) % 443
  let mAB := minSlot AB_VEC s0 ds
  let mAC := minSlot AC_VEC t0 dt
  let bMin := rot (baseDir1.getB ds) (sHi * 10)
  let cMin := rot (baseDir1.getC dt) (tHi * 196)
  let bcOutA := popcnt ((bMin &&& cMin) &&& maskNotA)
  let dropLb := mAB + mAC + bcOutA
  if dropLb < 4 then false
  else checkFullBlocks sHi ds tHi dt (dropLb - 4) blocksData 0

inductive SubTree
  | leaf
  | splitS (h : ℕ) (l r : SubTree)
  | splitT (h : ℕ) (l r : SubTree)

def checkSub (s0 ds t0 dt : ℕ) : SubTree → Bool
  | .leaf => checkFullBox s0 ds t0 dt
  | .splitS h l r =>
    h > 0 && h < ds && checkSub s0 h t0 dt l && checkSub ((s0 + h) % 443) (ds - h) t0 dt r
  | .splitT h l r =>
    h > 0 && h < dt && checkSub s0 ds t0 h l && checkSub s0 ds ((t0 + h) % 443) (dt - h) r

inductive RowItem
  | row (dt : ℕ)
  | sub (dt : ℕ) (tr : SubTree)

def checkStripItems (s0 ds mAB bMinNotA : ℕ) (rowBlks : List (List RowDir)) :
    ℕ → List RowItem → Bool
  | tOff, [] => tOff >= 443
  | tOff, (.row dt) :: rest =>
    dt > 0 && dt <= 12 &&
    checkRowLeaf mAB bMinNotA rowBlks tOff dt &&
    checkStripItems s0 ds mAB bMinNotA rowBlks (tOff + dt) rest
  | tOff, (.sub dt tr) :: rest =>
    dt > 0 && dt <= 12 &&
    checkSub s0 ds tOff dt tr &&
    checkStripItems s0 ds mAB bMinNotA rowBlks (tOff + dt) rest

def checkStrip (s0 ds : ℕ) (items : List RowItem) : Bool :=
  let sHi := (s0 + ds - 1) % 443
  let mAB := minSlot AB_VEC s0 ds
  let bMinNotA := rot (baseDir1.getB ds) (sHi * 10) &&& maskNotA
  let rowBlks := mkRowBlocks sHi ds
  checkStripItems s0 ds mAB bMinNotA rowBlks 0 items

def checkChunk (sOffTarget : ℕ) : ℕ → List (ℕ × ℕ × List RowItem) → Bool
  | sOff, [] => sOff == sOffTarget
  | sOff, (s0, ds, items) :: rest =>
    (s0 == (114 + sOff) % 443) && ds > 0 && ds <= 5 &&
    checkStrip s0 ds items &&
    checkChunk sOffTarget (sOff + ds) rest

/-! ### Part 2: Base-128 Encoding Soundness Lemmas -/

private def enc (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, f i * 128 ^ i

private lemma powFuel_eq : ∀ fuel b n, n < 2 ^ fuel → powFuel fuel b n = b ^ n
  | 0, b, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | fuel + 1, b, n, hn => by
    unfold powFuel
    by_cases h0 : n = 0
    · subst h0; simp
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powFuel_eq fuel b (n / 2) hhalf]
      by_cases hev : n % 2 = 0
      · have hevb : (n % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hevb, ↓reduceIte]
        rw [← pow_add]
        congr 1; omega
      · have hevb : (n % 2 == 0) = false := beq_false_of_ne hev
        simp only [hevb, Bool.false_eq_true, ↓reduceIte]
        rw [← pow_add, ← pow_succ]
        congr 1; omega

private lemma B443_eq : B443 = 128 ^ 443 := powFuel_eq 10 128 443 (by norm_num)
private lemma B43_eq : B43 = 128 ^ 43 := powFuel_eq 10 128 43 (by norm_num)
private lemma B42_eq : B42 = 128 ^ 42 := powFuel_eq 10 128 42 (by norm_num)

private lemma two_pow_seven_mul (k : ℕ) : 2 ^ (7 * k) = 128 ^ k := by
  rw [pow_mul]
  norm_num

private lemma geom_128 (N : ℕ) :
    (∑ i ∈ Finset.range N, 128 ^ i) * 127 + 1 = 128 ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm (128 ^ n * 127) 1, ← add_assoc, ih]
    ring

private lemma enc_ones_eq (N : ℕ) :
    enc (fun _ => 1) N = (128 ^ N - 1) / 127 := by
  unfold enc
  simp only [one_mul]
  have h := geom_128 N
  have h1 : 128 ^ N - 1 = (∑ i ∈ Finset.range N, 128 ^ i) * 127 := by omega
  rw [h1, Nat.mul_div_cancel _ (by norm_num : 0 < 127)]

private lemma ALL_ONES_eq : ALL_ONES = enc (fun _ => 1) 443 := by
  rw [enc_ones_eq, ALL_ONES, B443_eq]

private lemma W43_eq : W43 = enc (fun _ => 1) 43 := by
  rw [enc_ones_eq, W43, B43_eq]

private lemma TOP_MASK_eq : TOP_MASK = enc (fun _ => 64) 443 := by
  rw [TOP_MASK, ALL_ONES_eq, enc, enc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma enc_congr {f g : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, f i = g i) :
    enc f N = enc g N := by
  unfold enc
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

private lemma enc_lt {f : ℕ → ℕ} {N : ℕ} (hf : ∀ i < N, f i < 128) :
    enc f N < 128 ^ N := by
  induction N with
  | zero => simp [enc]
  | succ n ih =>
    unfold enc at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf n (by omega)
    have h3 : (f n + 1) * 128 ^ n ≤ 128 * 128 ^ n :=
      Nat.mul_le_mul_right _ h2
    rw [pow_succ']
    linarith

private lemma enc_split (f : ℕ → ℕ) {k N : ℕ} (hk : k ≤ N) :
    enc f N = enc f k + enc (fun j => f (k + j)) (N - k) * 128 ^ k := by
  unfold enc
  have hN : N = k + (N - k) := by omega
  conv_lhs => rw [hN]
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

private lemma enc_div_pow {f : ℕ → ℕ} {k N : ℕ} (hf : ∀ i < N, f i < 128) (hk : k ≤ N) :
    enc f N / 128 ^ k = enc (fun j => f (k + j)) (N - k) := by
  rw [enc_split f hk, Nat.add_mul_div_right _ _ (by positivity)]
  have hlt : enc f k < 128 ^ k := enc_lt (fun i hi => hf i (by omega))
  rw [Nat.div_eq_of_lt hlt, zero_add]

private lemma enc_mod_pow {f : ℕ → ℕ} {k N : ℕ} (hf : ∀ i < N, f i < 128) (hk : k ≤ N) :
    enc f N % 128 ^ k = enc f k := by
  rw [enc_split f hk, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (enc_lt (fun i hi => hf i (by omega)))

private lemma slot_enc {f : ℕ → ℕ} {N k : ℕ} (hf : ∀ i < N, f i < 128) (hk : k < N) :
    (enc f N / 128 ^ k) % 128 = f k := by
  rw [enc_div_pow hf (by omega)]
  have h1 : 1 ≤ N - k := by omega
  have hmod := enc_mod_pow (f := fun j => f (k + j)) (k := 1) (N := N - k)
    (fun j hj => hf (k + j) (by omega)) h1
  simpa [enc] using hmod

private lemma testBit_enc {f : ℕ → ℕ} {N : ℕ} (hf : ∀ i < N, f i < 128) (b : ℕ) :
    (enc f N).testBit b = if b / 7 < N then (f (b / 7)).testBit (b % 7) else false := by
  set k := b / 7
  set r := b % 7
  have hb : b = 7 * k + r := by omega
  have hr : r < 7 := Nat.mod_lt b (by norm_num)
  rw [hb]
  have hdiv := Nat.testBit_div_two_pow (x := enc f N) (n := 7 * k) (i := r)
  rw [add_comm] at hdiv
  rw [← hdiv, two_pow_seven_mul]
  split_ifs with hk
  · have hmod : ((enc f N / 128 ^ k) % 2 ^ 7).testBit r = (enc f N / 128 ^ k).testBit r := by
      rw [Nat.testBit_mod_two_pow]
      simp [hr]
    rw [← hmod]
    have h27 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [h27, slot_enc hf hk]
  · have hge : 128 ^ N ≤ 128 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : enc f N < 128 ^ k := lt_of_lt_of_le (enc_lt hf) hge
    rw [Nat.div_eq_of_lt hlt, Nat.zero_testBit]

private lemma testBit_zero_one {x r : ℕ} (hx : x ≤ 1) :
    x.testBit r = (r == 0 && x == 1) := by
  interval_cases x
  · simp
  · cases r with
    | zero => simp
    | succ n => simp [Nat.testBit_succ]

private lemma enc_lor {f g : ℕ → ℕ} {N : ℕ} (hf : ∀ i < N, f i ≤ 1) (hg : ∀ i < N, g i ≤ 1) :
    enc f N ||| enc g N = enc (fun i => if f i = 1 ∨ g i = 1 then 1 else 0) N := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or, testBit_enc (fun i hi => by have := hf i hi; omega),
    testBit_enc (fun i hi => by have := hg i hi; omega),
    testBit_enc (fun i _ => by split_ifs <;> omega)]
  by_cases hk : b / 7 < N
  · simp only [hk, ↓reduceIte]
    rw [testBit_zero_one (hf _ hk), testBit_zero_one (hg _ hk),
      testBit_zero_one (by split_ifs <;> omega)]
    have h1 := hf (b / 7) hk
    have h2 := hg (b / 7) hk
    cases (b % 7 == 0) <;> interval_cases (f (b / 7)) <;> interval_cases (g (b / 7)) <;> simp
  · simp only [hk, ↓reduceIte, Bool.or_false]

private lemma enc_land {f g : ℕ → ℕ} {N : ℕ} (hf : ∀ i < N, f i ≤ 1) (hg : ∀ i < N, g i ≤ 1) :
    enc f N &&& enc g N = enc (fun i => if f i = 1 ∧ g i = 1 then 1 else 0) N := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, testBit_enc (fun i hi => by have := hf i hi; omega),
    testBit_enc (fun i hi => by have := hg i hi; omega),
    testBit_enc (fun i _ => by split_ifs <;> omega)]
  by_cases hk : b / 7 < N
  · simp only [hk, ↓reduceIte]
    rw [testBit_zero_one (hf _ hk), testBit_zero_one (hg _ hk),
      testBit_zero_one (by split_ifs <;> omega)]
    have h1 := hf (b / 7) hk
    have h2 := hg (b / 7) hk
    cases (b % 7 == 0) <;> interval_cases (f (b / 7)) <;> interval_cases (g (b / 7)) <;> simp
  · simp only [hk, ↓reduceIte, Bool.and_false]

private lemma enc_add (f g : ℕ → ℕ) (N : ℕ) :
    enc f N + enc g N = enc (fun i => f i + g i) N := by
  unfold enc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma enc_sub {f g : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, g i ≤ f i) :
    enc f N - enc g N = enc (fun i => f i - g i) N := by
  apply Nat.sub_eq_of_eq_add
  rw [enc_add]
  refine enc_congr fun i hi => ?_
  have := h i hi; omega

private lemma enc_mul (f g : ℕ → ℕ) (M K : ℕ) :
    enc f M * enc g K =
      enc (fun m => ∑ j ∈ Finset.range K, if j ≤ m ∧ m - j < M then f (m - j) * g j else 0)
        (M + K) := by
  unfold enc
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 :
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range K, f i * 128 ^ i * (g j * 128 ^ j) =
      ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M, f i * g j * 128 ^ (i + j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring
  rw [h1]
  have h2 :
      ∑ m ∈ Finset.range (M + K),
        (∑ j ∈ Finset.range K, if j ≤ m ∧ m - j < M then f (m - j) * g j else 0) * 128 ^ m =
      ∑ j ∈ Finset.range K,
        ∑ m ∈ Finset.range (M + K),
          if j ≤ m ∧ m - j < M then f (m - j) * g j * 128 ^ m else 0 := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    exact Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < K := Finset.mem_range.mp hj
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun i => i + j) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : i < M := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro m hm
    obtain ⟨_, hm2, hm3⟩ := Finset.mem_filter.mp hm
    exact ⟨m - j, Finset.mem_range.mpr hm3, by dsimp only; omega⟩
  · intro i _; simp

/-! ### Part 3: Operations on Encoded Sets in ZMod 443 -/

private lemma and_128_pow_sub_one (x k : ℕ) :
    x &&& (128 ^ k - 1) = x % 128 ^ k := by
  rw [← two_pow_seven_mul k]
  exact Nat.and_two_pow_sub_one_eq_mod x (7 * k)

private lemma shiftLeft_seven_mul (x k : ℕ) :
    x <<< (7 * k) = x * 128 ^ k := by
  rw [Nat.shiftLeft_eq, two_pow_seven_mul]

private lemma shiftRight_seven_mul (x k : ℕ) :
    x >>> (7 * k) = x / 128 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, two_pow_seven_mul]

private lemma enc_rot {f : ℕ → ℕ} (hf : ∀ i < 443, f i < 128) (r : ℕ) :
    rot (enc f 443) r = enc (fun i => f ((i + 443 - r % 443) % 443)) 443 := by
  unfold rot
  set r' := r % 443
  have hr' : r' < 443 := Nat.mod_lt r (by norm_num)
  by_cases h0 : r' = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    refine enc_congr fun i hi => ?_
    congr 1; omega
  · have h0b : (r' == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro b
    have hmask : MASK443 = 128 ^ 443 - 1 := by rw [MASK443, B443_eq]
    rw [Nat.testBit_or, hmask, and_128_pow_sub_one, shiftLeft_seven_mul, shiftRight_seven_mul]
    rw [testBit_enc (fun i _ => hf _ (Nat.mod_lt _ (by norm_num)))]
    have hlow : (enc f 443 * 128 ^ r') % 128 ^ 443 =
        enc (fun i => if r' ≤ i then f (i - r') else 0) 443 := by
      have hmul : enc f 443 * 128 ^ r' =
          enc (fun i => if r' ≤ i then f (i - r') else 0) (443 + r') := by
        have hsp := enc_split (fun i => if r' ≤ i then f (i - r') else 0) (k := r') (N := 443 + r') (by omega)
        have hz : enc (fun i => if r' ≤ i then f (i - r') else 0) r' = 0 := by
          unfold enc
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          simp [show ¬(r' ≤ i) by omega]
        rw [hsp, hz, zero_add]
        have hlen : 443 + r' - r' = 443 := by omega
        rw [hlen]
        exact congrArg (· * 128 ^ r') (enc_congr fun i _ => by simp)
      rw [hmul]
      exact enc_mod_pow (fun i hi => by split_ifs <;> [exact hf _ (by omega); norm_num]) (by omega)
    have hhi : enc f 443 / 128 ^ (443 - r') = enc (fun i => f (443 - r' + i)) r' := by
      have hdiv := enc_div_pow hf (k := 443 - r') (by omega)
      have hlen : 443 - (443 - r') = r' := by omega
      rwa [hlen] at hdiv
    rw [hlow, hhi,
      testBit_enc (fun i hi => by split_ifs <;> [exact hf _ (by omega); norm_num]),
      testBit_enc (fun i hi => hf _ (by omega))]
    by_cases hk : b / 7 < 443
    · simp only [hk, ↓reduceIte]
      by_cases hkr : b / 7 < r'
      · have hnr : ¬(r' ≤ b / 7) := by omega
        have hmod : (b / 7 + 443 - r') % 443 = 443 - r' + b / 7 := by omega
        simp [hkr, hnr, hmod]
      · have hrk : r' ≤ b / 7 := by omega
        have hmod : (b / 7 + 443 - r') % 443 = b / 7 - r' := by omega
        simp [hkr, hrk, hmod]
    · have hkr : ¬(b / 7 < r') := by omega
      simp [hk, hkr]

private lemma winVec_enc {f : ℕ → ℕ} (hf : ∀ i < 443, f i ≤ 1) :
    winVec (enc f 443) =
      enc (fun v => ∑ r ∈ Finset.range 43, f ((v + r) % 443)) 443 := by
  unfold winVec
  have hmask42 : MASK42 = 128 ^ 42 - 1 := by rw [MASK42, B42_eq]
  have hmask443 : MASK443 = 128 ^ 443 - 1 := by rw [MASK443, B443_eq]
  have hf2 : enc f 443 ||| ((enc f 443 &&& MASK42) <<< SH443) =
      enc (fun i => f (i % 443)) 485 := by
    rw [hmask42, and_128_pow_sub_one,
      enc_mod_pow (fun i hi => by have := hf i hi; omega) (by omega),
      show SH443 = 7 * 443 from rfl, shiftLeft_seven_mul]
    apply Nat.eq_of_testBit_eq
    intro b
    have hshift : enc f 42 * 128 ^ 443 =
        enc (fun i => if 443 ≤ i then f (i - 443) else 0) 485 := by
      have hsp := enc_split (fun i => if 443 ≤ i then f (i - 443) else 0) (k := 443) (N := 485) (by omega)
      have hz : enc (fun i => if 443 ≤ i then f (i - 443) else 0) 443 = 0 := by
        unfold enc; refine Finset.sum_eq_zero fun i hi => ?_
        simp [show ¬(443 ≤ i) by have := Finset.mem_range.mp hi; omega]
      rw [hsp, hz, zero_add]
      have hlen : 485 - 443 = 42 := rfl
      rw [hlen]
      exact congrArg (· * 128 ^ 443) (enc_congr fun i _ => by simp)
    have hlt_sh : ∀ i < 485, (if 443 ≤ i then f (i - 443) else 0) < 128 := by
      intro i hi; split_ifs
      · have := hf (i - 443) (by omega); omega
      · norm_num
    rw [hshift, Nat.testBit_or,
      testBit_enc (fun i hi => by have := hf i hi; omega),
      testBit_enc hlt_sh,
      testBit_enc (fun i _ => by have := hf (i % 443) (Nat.mod_lt i (by norm_num)); omega)]
    by_cases hk1 : b / 7 < 443
    · have hk2 : b / 7 < 485 := by omega
      have hnr : ¬(443 ≤ b / 7) := by omega
      have hmod : b / 7 % 443 = b / 7 := Nat.mod_eq_of_lt hk1
      simp [hk1, hk2, hnr, hmod]
    · by_cases hk2 : b / 7 < 485
      · have hr : 443 ≤ b / 7 := by omega
        have hmod : b / 7 % 443 = b / 7 - 443 := by omega
        simp [hk1, hk2, hr, hmod]
      · simp [hk1, hk2]
  dsimp only
  rw [hf2, W43_eq, enc_mul, show SH42 = 7 * 42 from rfl, shiftRight_seven_mul,
    hmask443, and_128_pow_sub_one]
  set h : ℕ → ℕ := fun m =>
    ∑ j ∈ Finset.range 43, if j ≤ m ∧ m - j < 485 then f ((m - j) % 443) * 1 else 0
  have hh_lt : ∀ m < 485 + 43, h m < 128 := by
    intro m _
    calc h m ≤ ∑ _j ∈ Finset.range 43, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · have := hf ((m - j) % 443) (Nat.mod_lt (m - j) (by norm_num)); omega
          · omega
      _ = 43 := by simp
      _ < 128 := by norm_num
  rw [enc_div_pow hh_lt (by omega),
    enc_mod_pow (fun j hj => hh_lt (42 + j) (by omega)) (by omega)]
  refine enc_congr fun v hv => ?_
  dsimp only [h]
  refine Finset.sum_nbij (fun j => 42 - j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    exact ⟨42 - r, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcond : j ≤ 42 + v ∧ 42 + v - j < 485 := by omega
    simp only [hcond, and_self, ↓reduceIte, mul_one]
    congr 2; omega

private lemma popcnt_enc {f : ℕ → ℕ} (_hf : ∀ i < 443, f i ≤ 1)
    (hsum : ∑ i ∈ Finset.range 443, f i < 128) :
    popcnt (enc f 443) = ∑ i ∈ Finset.range 443, f i := by
  unfold popcnt
  rw [ALL_ONES_eq, enc_mul, show SH442 = 7 * 442 from rfl, shiftRight_seven_mul]
  have h127 : (127 : ℕ) = 128 ^ 1 - 1 := by norm_num
  rw [h127, and_128_pow_sub_one, pow_one]
  set h : ℕ → ℕ := fun m =>
    ∑ j ∈ Finset.range 443, if j ≤ m ∧ m - j < 443 then f (m - j) * 1 else 0
  have hh_lt : ∀ m < 443 + 443, h m < 128 := by
    intro m _
    have hle : h m ≤ ∑ i ∈ Finset.range 443, f i := by
      dsimp only [h]
      have hmul1 : ∀ j ∈ Finset.range 443,
          (if j ≤ m ∧ m - j < 443 then f (m - j) * 1 else 0) =
          (if j ≤ m ∧ m - j < 443 then f (m - j) else 0) := by
        intro j _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hmul1, ← Finset.sum_filter]
      set S := (Finset.range 443).filter (fun j => j ≤ m ∧ m - j < 443)
      have hsub : S.image (fun j => m - j) ⊆ Finset.range 443 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.2
      have hinj : Set.InjOn (fun j => m - j) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' := (Finset.mem_filter.mp ha).2.1
        have hb' := (Finset.mem_filter.mp hb).2.1
        omega
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  rw [slot_enc hh_lt (by omega)]
  dsimp only [h]
  refine Finset.sum_nbij (fun j => 442 - j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨442 - i, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcond : j ≤ 442 ∧ 442 - j < 443 := by omega
    simp [hcond]

private lemma allGe_sound {c : ℕ → ℕ} {w : ℕ} (hc : ∀ i < 443, c i ≤ 43) (hw : w ≤ 8)
    (hok : allGe (enc c 443) w = true) :
    ∀ i < 443, w ≤ c i := by
  unfold allGe at hok
  rw [beq_iff_eq] at hok
  have hmul : (64 - w) * ALL_ONES = enc (fun _ => 64 - w) 443 := by
    rw [ALL_ONES_eq, enc, enc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul, enc_add, TOP_MASK_eq] at hok
  intro i hi
  have hbit := congrArg (fun n => n.testBit (7 * i + 6)) hok
  rw [Nat.testBit_and] at hbit
  have hlt1 : ∀ k < 443, c k + (64 - w) < 128 := by
    intro k hk; have := hc k hk; omega
  have hlt2 : ∀ k < 443, (64 : ℕ) < 128 := fun _ _ => by norm_num
  rw [testBit_enc hlt1, testBit_enc hlt2] at hbit
  have hdiv : (7 * i + 6) / 7 = i := by omega
  have hmod : (7 * i + 6) % 7 = 6 := by omega
  rw [hdiv, hmod] at hbit
  simp only [hi, ↓reduceIte] at hbit
  have h64 : (64 : ℕ).testBit 6 = true := by decide
  rw [h64, Bool.and_true] at hbit
  have hci := hc i hi
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hdiv64 : (c i + (64 - w)) / 2 ^ 6 % 2 = 1 := of_decide_eq_true hbit
  have h26 : (2 : ℕ) ^ 6 = 64 := by norm_num
  rw [h26] at hdiv64
  omega

private lemma findW_le (q : ℕ) : ∀ cap, findW q cap ≤ cap
  | 0 => le_refl 0
  | cap + 1 => by
    unfold findW
    split_ifs
    · exact le_refl _
    · exact (findW_le q cap).trans (Nat.le_succ _)

private lemma findW_sound {c : ℕ → ℕ} (hc : ∀ i < 443, c i ≤ 43) :
    ∀ cap, cap ≤ 8 → ∀ i < 443, findW (enc c 443) cap ≤ c i
  | 0, _, _, _ => by simp [findW]
  | cap + 1, hcap, i, hi => by
    unfold findW
    split_ifs with h
    · exact allGe_sound hc hcap h i hi
    · exact findW_sound hc cap (by omega) i hi

private lemma minSlotAux_le {vec : ℕ} {c : ℕ → ℕ} (hvec : vec = enc c 443)
    (hc : ∀ i < 443, c i < 128) :
    ∀ len start cur, start < 443 →
      (∀ k < len, minSlotAux vec len start cur ≤ c ((start + k) % 443)) ∧
      minSlotAux vec len start cur ≤ cur
  | 0, _, cur, _ => ⟨fun _ hk => by omega, le_refl _⟩
  | len + 1, start, cur, hst => by
    unfold minSlotAux
    have hslot : (vec >>> (7 * start)) &&& 127 = c start := by
      rw [hvec, Nat.shiftRight_eq_div_pow, two_pow_seven_mul,
        show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        show (2 : ℕ) ^ 7 = 128 by norm_num]
      exact slot_enc hc hst
    rw [hslot]
    set cur' := if c start < cur then c start else cur
    have hcur1 : cur' ≤ c start := by dsimp [cur']; split_ifs <;> omega
    have hcur2 : cur' ≤ cur := by dsimp [cur']; split_ifs <;> omega
    obtain ⟨ih1, ih2⟩ := minSlotAux_le hvec hc len ((start + 1) % 443) cur' (Nat.mod_lt _ (by norm_num))
    refine ⟨?_, ih2.trans hcur2⟩
    intro k hk
    cases k with
    | zero =>
      have hmod : (start + 0) % 443 = start := by omega
      rw [hmod]
      exact ih2.trans hcur1
    | succ k' =>
      have h1 := ih1 k' (by omega)
      have hmod : ((start + 1) % 443 + k') % 443 = (start + (k' + 1)) % 443 := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rwa [hmod] at h1

private lemma minSlot_le {vec : ℕ} {c : ℕ → ℕ} (hvec : vec = enc c 443)
    (hc : ∀ i < 443, c i < 128) (start len k : ℕ) (hk : k < len) :
    minSlot vec start len ≤ c ((start + k) % 443) := by
  unfold minSlot
  have h := (minSlotAux_le hvec hc len (start % 443) 43 (Nat.mod_lt _ (by norm_num))).1 k hk
  rwa [Nat.mod_add_mod] at h

/-! ### Part 4: Connecting `enc` to `Finset (ZMod 443)` -/

private def S443 (d v : ZMod 443) : Finset (ZMod 443) :=
  Finset.univ.filter (fun x => (d * x - v).val < 43)

private def U443 (s t : ZMod 443) : Finset (ZMod 443) :=
  S443 1 0 ∪ S443 133 s ∪ S443 165 t

private def ind (E : Finset (ZMod 443)) (i : ℕ) : ℕ :=
  if (i : ZMod 443) ∈ E then 1 else 0

private lemma ind_le_one (E : Finset (ZMod 443)) (i : ℕ) : ind E i ≤ 1 := by
  unfold ind; split_ifs <;> omega

private lemma ind_lt_128 (E : Finset (ZMod 443)) (i : ℕ) : ind E i < 128 := by
  have := ind_le_one E i; omega

private lemma enc_ind_union (E1 E2 : Finset (ZMod 443)) :
    enc (ind E1) 443 ||| enc (ind E2) 443 = enc (ind (E1 ∪ E2)) 443 := by
  rw [enc_lor (fun i _ => ind_le_one E1 i) (fun i _ => ind_le_one E2 i)]
  refine enc_congr fun i _ => ?_
  simp only [ind, Finset.mem_union]
  split_ifs <;> simp_all

private lemma enc_ind_inter (E1 E2 : Finset (ZMod 443)) :
    enc (ind E1) 443 &&& enc (ind E2) 443 = enc (ind (E1 ∩ E2)) 443 := by
  rw [enc_land (fun i _ => ind_le_one E1 i) (fun i _ => ind_le_one E2 i)]
  refine enc_congr fun i _ => ?_
  simp only [ind, Finset.mem_inter]
  split_ifs <;> simp_all

private lemma maskNotA_eq : maskNotA = enc (ind (Finset.univ \ S443 1 0)) 443 := by
  unfold maskNotA
  rw [ALL_ONES_eq, W43_eq]
  have hW : enc (fun _ => 1) 43 = enc (ind (S443 1 0)) 443 := by
    have hsp := enc_split (ind (S443 1 0)) (k := 43) (N := 443) (by omega)
    have hlo : enc (ind (S443 1 0)) 43 = enc (fun _ => 1) 43 := by
      refine enc_congr fun i hi => ?_
      simp only [ind, S443, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, sub_zero]
      have hv : ((i : ZMod 443)).val = i := ZMod.val_natCast_of_lt (by omega)
      simp [hv, hi]
    have hhi : enc (fun j => ind (S443 1 0) (43 + j)) (443 - 43) = 0 := by
      unfold enc
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hv : (((43 + j : ℕ) : ZMod 443)).val = 43 + j := ZMod.val_natCast_of_lt (by omega)
      have hnot : ¬(((43 + j : ℕ) : ZMod 443) ∈ S443 1 0) := by
        simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, sub_zero]
        rw [hv]; omega
      simp only [ind, hnot, ↓reduceIte, zero_mul]
    rw [hsp, hlo, hhi, zero_mul, add_zero]
  rw [hW, enc_sub (fun i _ => ind_le_one _ i)]
  refine enc_congr fun i _ => ?_
  simp only [ind, Finset.mem_sdiff, Finset.mem_univ, true_and]
  split_ifs <;> omega

private lemma enc_ind_sdiffA (E : Finset (ZMod 443)) :
    enc (ind E) 443 &&& maskNotA = enc (ind (E \ S443 1 0)) 443 := by
  rw [maskNotA_eq, enc_ind_inter]
  congr 2; ext x; simp

private lemma enc_ind_rot (E : Finset (ZMod 443)) (r : ℕ) :
    rot (enc (ind E) 443) r = enc (ind (E.image (· + (r : ZMod 443)))) 443 := by
  rw [enc_rot (fun i _ => ind_lt_128 E i)]
  refine enc_congr fun i hi => ?_
  simp only [ind, Finset.mem_image]
  have hcast : (((i + 443 - r % 443) % 443 : ℕ) : ZMod 443) = (i : ZMod 443) - (r : ZMod 443) := by
    have hr : r % 443 < 443 := Nat.mod_lt r (by norm_num)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
    rw [Nat.cast_add, ZMod.natCast_self 443, add_zero, ZMod.natCast_mod]
  have heq : (((i + 443 - r % 443) % 443 : ℕ) : ZMod 443) ∈ E ↔
      ∃ a ∈ E, a + (r : ZMod 443) = (i : ZMod 443) := by
    rw [hcast]
    constructor
    · intro h; exact ⟨(i : ZMod 443) - (r : ZMod 443), h, sub_add_cancel _ _⟩
    · rintro ⟨a, ha, he⟩; rw [← he, add_sub_cancel_right]; exact ha
  by_cases h : (((i + 443 - r % 443) % 443 : ℕ) : ZMod 443) ∈ E
  · simp only [h, ↓reduceIte, heq.mp h]
  · simp only [h, ↓reduceIte, show ¬∃ a ∈ E, a + (r : ZMod 443) = (i : ZMod 443) from mt heq.mpr h]

private lemma sum_ind_eq_card (E : Finset (ZMod 443)) :
    ∑ i ∈ Finset.range 443, ind E i = E.card := by
  have h1 : ∑ i ∈ Finset.range 443, ind E i = ∑ x : ZMod 443, if x ∈ E then 1 else 0 := by
    refine Finset.sum_nbij (fun i => (i : ZMod 443)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h1 := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h1
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro i _; rfl
  rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

private lemma popcnt_ind (E : Finset (ZMod 443)) (hcard : E.card < 128) :
    popcnt (enc (ind E) 443) = E.card := by
  rw [popcnt_enc (fun i _ => ind_le_one E i) (by rwa [sum_ind_eq_card]), sum_ind_eq_card]

private lemma winVec_ind (E : Finset (ZMod 443)) :
    winVec (enc (ind E) 443) = enc (fun v => (E ∩ S443 1 (v : ZMod 443)).card) 443 := by
  rw [winVec_enc (fun i _ => ind_le_one E i)]
  refine enc_congr fun v hv => ?_
  have hcard : (E ∩ S443 1 (v : ZMod 443)).card =
      ∑ r ∈ Finset.range 43, if ((v + r : ℕ) : ZMod 443) ∈ E then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun x _ => (x - (v : ZMod 443)).val) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxE, hxS⟩ := Finset.mem_inter.mp hx
      have hlt : (x - (v : ZMod 443)).val < 43 := by
        simpa [S443] using hxS
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      have heq : ((v + (x - (v : ZMod 443)).val : ℕ) : ZMod 443) = x := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rwa [heq]
    · intro x _ y _ hxy
      have h1 : x - (v : ZMod 443) = y - (v : ZMod 443) := by
        rw [← ZMod.natCast_zmod_val (x - (v : ZMod 443)),
          ← ZMod.natCast_zmod_val (y - (v : ZMod 443)), hxy]
      exact sub_left_inj.mp h1
    · intro r hr
      obtain ⟨hr43, hrE⟩ := Finset.mem_filter.mp hr
      have hr43' := Finset.mem_range.mp hr43
      refine ⟨((v + r : ℕ) : ZMod 443), Finset.mem_inter.mpr ⟨hrE, ?_⟩, ?_⟩
      · simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
        have hsub : ((v + r : ℕ) : ZMod 443) - (v : ZMod 443) = (r : ZMod 443) := by push_cast; ring
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]; exact hr43'
      · have hsub : ((v + r : ℕ) : ZMod 443) - (v : ZMod 443) = (r : ZMod 443) := by push_cast; ring
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  rw [hcard]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [ind, ZMod.natCast_mod]

private lemma single_bit_enc (pos : ℕ) (hpos : pos < 443) :
    1 <<< (7 * pos) = enc (ind {(pos : ZMod 443)}) 443 := by
  rw [Nat.shiftLeft_eq, one_mul, two_pow_seven_mul]
  unfold enc
  rw [Finset.sum_eq_single pos]
  · simp [ind]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    have hneZ : (i : ZMod 443) ≠ (pos : ZMod 443) := by
      intro heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hpos] at hv
      exact hne hv
    simp [ind, hneZ]
  · intro h; exact (h (Finset.mem_range.mpr hpos)).elim

private lemma mkStripAux_eq (step : ℕ) :
    ∀ len pos acc E, pos < 443 → acc = enc (ind E) 443 →
      mkStripAux step len pos acc =
        enc (ind (E ∪ (Finset.range len).image (fun r => ((pos + r * step : ℕ) : ZMod 443)))) 443
  | 0, pos, acc, E, _, hacc => by
    simp [mkStripAux, hacc]
  | len + 1, pos, acc, E, hpos, hacc => by
    unfold mkStripAux
    have h1 : acc ||| (1 <<< (7 * pos)) = enc (ind (E ∪ {(pos : ZMod 443)})) 443 := by
      rw [hacc, single_bit_enc pos hpos, enc_ind_union]
    rw [mkStripAux_eq step len ((pos + step) % 443) (acc ||| (1 <<< (7 * pos)))
      (E ∪ {(pos : ZMod 443)}) (Nat.mod_lt _ (by norm_num)) h1]
    congr 2
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ((hx | rfl) | ⟨r, hr, rfl⟩)
      · exact .inl hx
      · exact .inr ⟨0, by omega, by simp⟩
      · refine .inr ⟨r + 1, by omega, ?_⟩
        push_cast; rw [ZMod.natCast_mod]; push_cast; ring
    · rintro (hx | ⟨r, hr, rfl⟩)
      · exact .inl (.inl hx)
      · cases r with
        | zero => exact .inl (.inr (by simp))
        | succ r' =>
          refine .inr ⟨r', by omega, ?_⟩
          push_cast; rw [ZMod.natCast_mod]; push_cast; ring

private lemma mkStrip_eq (step len : ℕ) :
    mkStrip step len =
      enc (ind ((Finset.range len).image (fun (r : ℕ) => (r : ZMod 443) * (step : ZMod 443)))) 443 := by
  unfold mkStrip
  have h0 : (0 : ℕ) = enc (ind ∅) 443 := by simp [enc, ind]
  rw [mkStripAux_eq (step % 443) len 0 0 ∅ (by norm_num) h0]
  congr 2
  ext x
  simp only [Finset.empty_union, Finset.mem_image, Finset.mem_range, zero_add]
  constructor <;> (rintro ⟨r, hr, rfl⟩; refine ⟨r, hr, ?_⟩; push_cast; rw [ZMod.natCast_mod])

/-! ### Part 5: Box Soundness & Cardinality Identity -/

private lemma card_S443 {d : ZMod 443} (hd : d ≠ 0) (v : ZMod 443) :
    (S443 d v).card = 43 := by
  have : Fact (Nat.Prime 443) := ⟨by norm_num⟩
  rw [← Finset.card_range 43]
  refine Finset.card_bij (fun x _ => (d * x - v).val) ?_ ?_ ?_
  · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro x _ y _ hxy
    have h1 : d * x - v = d * y - v := by
      rw [← ZMod.natCast_zmod_val (d * x - v), ← ZMod.natCast_zmod_val (d * y - v), hxy]
    exact mul_left_cancel₀ hd (sub_left_inj.mp h1)
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    refine ⟨d⁻¹ * (v + (r : ZMod 443)), ?_, ?_⟩
    · simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : d * (d⁻¹ * (v + (r : ZMod 443))) - v = (r : ZMod 443) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel_left]
      rw [heq, ZMod.val_natCast_of_lt (by omega)]; exact hr'
    · have heq : d * (d⁻¹ * (v + (r : ZMod 443))) - v = (r : ZMod 443) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel_left]
      rw [heq, ZMod.val_natCast_of_lt (by omega)]

private lemma card_U443_drop (s t : ZMod 443) :
    129 - (U443 s t).card =
      (S443 1 0 ∩ S443 133 s).card + (S443 1 0 ∩ S443 165 t).card +
      ((S443 133 s \ S443 1 0) ∩ (S443 165 t \ S443 1 0)).card := by
  set A := S443 1 0
  set B := S443 133 s
  set C := S443 165 t
  have hA : A.card = 43 := card_S443 (by decide) 0
  have hB : B.card = 43 := card_S443 (by decide) s
  have hC : C.card = 43 := card_S443 (by decide) t
  have hU : U443 s t = A ∪ ((B \ A) ∪ (C \ A)) := by
    ext x
    simp only [U443, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxA : x ∈ A
    · simp [hxA, A]
    · simp [hxA, A, B, C]
  have hdisj : Disjoint A ((B \ A) ∪ (C \ A)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxBC
    simp only [Finset.mem_union, Finset.mem_sdiff] at hxBC
    rcases hxBC with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h hxA
  have h1 : (U443 s t).card = A.card + ((B \ A) ∪ (C \ A)).card := by
    rw [hU, Finset.card_union_of_disjoint hdisj]
  have h2 := Finset.card_union_add_card_inter (B \ A) (C \ A)
  have h3 := Finset.card_sdiff_add_card_inter B A
  have h4 := Finset.card_sdiff_add_card_inter C A
  rw [Finset.inter_comm] at h3 h4
  omega

private lemma card_inter_image_mul (E : Finset (ZMod 443)) {d : ZMod 443} (hd : d ≠ 0) (v : ZMod 443) :
    (E.image (fun x => d * x) ∩ S443 1 v).card = (E ∩ S443 d v).card := by
  have : Fact (Nat.Prime 443) := ⟨by norm_num⟩
  symm
  refine Finset.card_bij (fun x _ => d * x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxE, hxS⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hxE, rfl⟩, ?_⟩
    simpa [S443] using hxS
  · intro x _ y _ hxy
    exact mul_left_cancel₀ hd hxy
  · intro y hy
    obtain ⟨hyImg, hyS⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hyImg
    exact ⟨x, Finset.mem_inter.mpr ⟨hxE, by simpa [S443] using hyS⟩, rfl⟩

private lemma strip_dA_eq (d : ℕ) :
    (Finset.range 43).image (fun (r : ℕ) => (r : ZMod 443) * (d : ZMod 443)) =
      (S443 1 0).image (fun x => (d : ZMod 443) * x) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range, S443, Finset.mem_filter,
    Finset.mem_univ, true_and, one_mul, sub_zero]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r : ZMod 443), ?_, mul_comm _ _⟩
    rwa [ZMod.val_natCast_of_lt (by omega)]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, by rw [ZMod.natCast_zmod_val, mul_comm]⟩

private lemma AB_VEC_eq :
    AB_VEC = enc (fun s => (S443 1 0 ∩ S443 133 (s : ZMod 443)).card) 443 := by
  unfold AB_VEC
  rw [mkStrip_eq, winVec_ind]
  refine enc_congr fun s _ => ?_
  rw [strip_dA_eq 133, card_inter_image_mul _ (by decide)]
  rfl

private lemma AC_VEC_eq :
    AC_VEC = enc (fun t => (S443 1 0 ∩ S443 165 (t : ZMod 443)).card) 443 := by
  unfold AC_VEC
  rw [mkStrip_eq, winVec_ind]
  refine enc_congr fun t _ => ?_
  rw [strip_dA_eq 165, card_inter_image_mul _ (by decide)]
  rfl

private def BminSet (sHi len : ℕ) : Finset (ZMod 443) :=
  ((Finset.range len).image (fun (r : ℕ) => (r : ZMod 443) * (10 : ZMod 443))).image
    (· + ((sHi * 10 : ℕ) : ZMod 443))

private def CminSet (tHi len : ℕ) : Finset (ZMod 443) :=
  ((Finset.range len).image (fun (r : ℕ) => (r : ZMod 443) * (196 : ZMod 443))).image
    (· + ((tHi * 196 : ℕ) : ZMod 443))

private lemma BminSet_subset {s0 ds k : ℕ} (hds1 : 1 ≤ ds) (hds : ds ≤ 43) (hk : k < ds) :
    BminSet ((s0 + ds - 1) % 443) (44 - ds) ⊆ S443 133 ((s0 + k : ℕ) : ZMod 443) := by
  intro x hx
  simp only [BminSet, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨y, ⟨r, hr, rfl⟩, rfl⟩
  simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and]
  have h133_10 : (133 : ZMod 443) * 10 = 1 := by decide
  have hcalc : (133 : ZMod 443) * ((r : ZMod 443) * 10 + (((s0 + ds - 1) % 443 * 10 : ℕ) : ZMod 443)) -
      ((s0 + k : ℕ) : ZMod 443) = ((r + (ds - 1 - k) : ℕ) : ZMod 443) := by
    push_cast
    rw [ZMod.natCast_mod]
    have hsub : ((s0 + ds - 1 : ℕ) : ZMod 443) = (s0 : ZMod 443) + (ds : ZMod 443) - 1 := by
      have : s0 + ds ≥ 1 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hsub2 : ((ds - 1 - k : ℕ) : ZMod 443) = (ds : ZMod 443) - 1 - (k : ZMod 443) := by
      have : ds - 1 ≥ k := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hds1]; push_cast; ring
    rw [hsub, hsub2]
    linear_combination (r + s0 + ds - 1) * h133_10
  rw [hcalc, ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma CminSet_subset {t0 dt k : ℕ} (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43) (hk : k < dt) :
    CminSet ((t0 + dt - 1) % 443) (44 - dt) ⊆ S443 165 ((t0 + k : ℕ) : ZMod 443) := by
  intro x hx
  simp only [CminSet, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨y, ⟨r, hr, rfl⟩, rfl⟩
  simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and]
  have h165_196 : (165 : ZMod 443) * 196 = 1 := by decide
  have hcalc : (165 : ZMod 443) * ((r : ZMod 443) * 196 + (((t0 + dt - 1) % 443 * 196 : ℕ) : ZMod 443)) -
      ((t0 + k : ℕ) : ZMod 443) = ((r + (dt - 1 - k) : ℕ) : ZMod 443) := by
    push_cast
    rw [ZMod.natCast_mod]
    have hsub : ((t0 + dt - 1 : ℕ) : ZMod 443) = (t0 : ZMod 443) + (dt : ZMod 443) - 1 := by
      have : t0 + dt ≥ 1 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hsub2 : ((dt - 1 - k : ℕ) : ZMod 443) = (dt : ZMod 443) - 1 - (k : ZMod 443) := by
      have : dt - 1 ≥ k := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hdt1]; push_cast; ring
    rw [hsub, hsub2]
    linear_combination (r + t0 + dt - 1) * h165_196
  rw [hcalc, ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma DirData_getB_eq (d ds : ℕ) (hds1 : 1 ≤ ds) (hds : ds ≤ 43) :
    (mkDirData d).getB ds = mkStrip ((d * 10) % 443) (44 - ds) := by
  unfold DirData.getB mkDirData
  match ds with
  | 1 | 2 | 3 | 5 => rfl
  | 0 => omega
  | 4 => rfl
  | ds + 6 => rfl

private lemma DirData_getC_eq (d dt : ℕ) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43) :
    (mkDirData d).getC dt = mkStrip ((d * 196) % 443) (44 - dt) := by
  unfold DirData.getC mkDirData
  match dt with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | 0 => omega
  | dt + 13 => rfl

private lemma rot_getB_eq (d sHi ds : ℕ) (hds1 : 1 ≤ ds) (hds : ds ≤ 43) :
    rot ((mkDirData d).getB ds) (sHi * (mkDirData d).cB) =
      enc (ind ((BminSet sHi (44 - ds)).image (fun x => (d : ZMod 443) * x))) 443 := by
  rw [DirData_getB_eq d ds hds1 hds, mkStrip_eq, enc_ind_rot]
  congr 2
  ext y
  simp only [BminSet, Finset.mem_image, Finset.mem_range, mkDirData]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨(r : ZMod 443) * 10 + ((sHi * 10 : ℕ) : ZMod 443),
      ⟨(r : ZMod 443) * 10, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
    push_cast; rw [ZMod.natCast_mod]; push_cast; ring
  · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(r : ZMod 443) * (((d * 10) % 443 : ℕ) : ZMod 443), ⟨r, hr, rfl⟩, ?_⟩
    push_cast; rw [ZMod.natCast_mod]; push_cast; ring

private lemma rot_getC_eq (d tHi dt : ℕ) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43) :
    rot ((mkDirData d).getC dt) (tHi * (mkDirData d).cC) =
      enc (ind ((CminSet tHi (44 - dt)).image (fun x => (d : ZMod 443) * x))) 443 := by
  rw [DirData_getC_eq d dt hdt1 hdt, mkStrip_eq, enc_ind_rot]
  congr 2
  ext y
  simp only [CminSet, Finset.mem_image, Finset.mem_range, mkDirData]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨(r : ZMod 443) * 196 + ((tHi * 196 : ℕ) : ZMod 443),
      ⟨(r : ZMod 443) * 196, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
    push_cast; rw [ZMod.natCast_mod]; push_cast; ring
  · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(r : ZMod 443) * (((d * 196) % 443 : ℕ) : ZMod 443), ⟨r, hr, rfl⟩, ?_⟩
    push_cast; rw [ZMod.natCast_mod]; push_cast; ring

private lemma baseDir1_getB_rot (sHi ds : ℕ) (hds1 : 1 ≤ ds) (hds : ds ≤ 43) :
    rot (baseDir1.getB ds) (sHi * 10) = enc (ind (BminSet sHi (44 - ds))) 443 := by
  have h := rot_getB_eq 1 sHi ds hds1 hds
  have hcB : (mkDirData 1).cB = 10 := by decide
  rw [hcB] at h
  unfold baseDir1
  rw [h]
  congr 2; ext x; simp

private lemma baseDir1_getC_rot (tHi dt : ℕ) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43) :
    rot (baseDir1.getC dt) (tHi * 196) = enc (ind (CminSet tHi (44 - dt))) 443 := by
  have h := rot_getC_eq 1 tHi dt hdt1 hdt
  have hcC : (mkDirData 1).cC = 196 := by decide
  rw [hcC] at h
  unfold baseDir1
  rw [h]
  congr 2; ext x; simp

private lemma dAB_or_dC_eq (d sHi ds tHi dt : ℕ)
    (hds1 : 1 ≤ ds) (hds : ds ≤ 43) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43) :
    (mkDirData d).dA ||| rot ((mkDirData d).getB ds) (sHi * (mkDirData d).cB) |||
        rot ((mkDirData d).getC dt) (tHi * (mkDirData d).cC) =
      enc (ind ((S443 1 0 ∪ BminSet sHi (44 - ds) ∪ CminSet tHi (44 - dt)).image
        (fun x => (d : ZMod 443) * x))) 443 := by
  have hdA : (mkDirData d).dA = enc (ind ((S443 1 0).image (fun x => (d : ZMod 443) * x))) 443 := by
    unfold mkDirData
    rw [mkStrip_eq, strip_dA_eq]
  rw [hdA, rot_getB_eq d sHi ds hds1 hds, rot_getC_eq d tHi dt hdt1 hdt,
    enc_ind_union, enc_ind_union, Finset.image_union, Finset.image_union]

private lemma foldl_dir_sound {sHi ds tHi dt : ℕ}
    (hds1 : 1 ≤ ds) (hds : ds ≤ 43) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43)
    (Umin : Finset (ZMod 443))
    (hUmin : Umin = S443 1 0 ∪ BminSet sHi (44 - ds) ∪ CminSet tHi (44 - dt)) :
    ∀ (dsList : List ℕ) (cap : ℕ), cap ≤ 8 →
      (∀ d ∈ dsList, (d : ZMod 443) ≠ 0) →
      let w := (dsList.map mkDirData).foldl (fun cap dd =>
        let f := dd.dA ||| rot (dd.getB ds) (sHi * dd.cB) ||| rot (dd.getC dt) (tHi * dd.cC)
        findW (winVec f) cap) cap
      w ≤ cap ∧ ∀ d ∈ dsList, ∀ v : ZMod 443, w ≤ (Umin ∩ S443 (d : ZMod 443) v).card
  | [], cap, _, _ => ⟨le_refl _, fun _ h => by simp at h⟩
  | d :: rest, cap, hcap, hnz => by
    simp only [List.map_cons, List.foldl_cons]
    set f := (mkDirData d).dA ||| rot ((mkDirData d).getB ds) (sHi * (mkDirData d).cB) |||
      rot ((mkDirData d).getC dt) (tHi * (mkDirData d).cC)
    set cap' := findW (winVec f) cap
    have hcap'_le : cap' ≤ cap := findW_le (winVec f) cap
    have hnz_d : (d : ZMod 443) ≠ 0 := hnz d (by simp)
    have hnz_rest : ∀ d' ∈ rest, (d' : ZMod 443) ≠ 0 := fun d' hd' => hnz d' (by simp [hd'])
    obtain ⟨ih1, ih2⟩ := foldl_dir_sound hds1 hds hdt1 hdt Umin hUmin rest cap'
      (hcap'_le.trans hcap) hnz_rest
    refine ⟨ih1.trans hcap'_le, ?_⟩
    intro d' hd' v
    rcases List.mem_cons.mp hd' with hd_eq | hmem
    · rw [hd_eq]
      refine ih1.trans ?_
      have hf : f = enc (ind (Umin.image (fun x => (d : ZMod 443) * x))) 443 := by
        rw [hUmin]; exact dAB_or_dC_eq d sHi ds tHi dt hds1 hds hdt1 hdt
      have hw : winVec f =
          enc (fun r => (Umin.image (fun x => (d : ZMod 443) * x) ∩ S443 1 (r : ZMod 443)).card) 443 := by
        rw [hf, winVec_ind]
      have hle43 : ∀ (r : ℕ), r < 443 →
          (Umin.image (fun x => (d : ZMod 443) * x) ∩ S443 1 (r : ZMod 443)).card ≤ 43 := by
        intro r _
        calc (Umin.image (fun x => (d : ZMod 443) * x) ∩ S443 1 (r : ZMod 443)).card
            ≤ (S443 1 (r : ZMod 443)).card := Finset.card_le_card Finset.inter_subset_right
          _ = 43 := card_S443 (by decide) _
      have hbound := findW_sound hle43 cap hcap v.val v.val_lt
      rw [← hw] at hbound
      rw [ZMod.natCast_zmod_val, card_inter_image_mul Umin hnz_d v] at hbound
      exact hbound
    · exact ih2 d' hmem v

private def blocksNat : List (List ℕ) :=
  [[161, 121], [154, 135], [200, 43], [20, 40], [21, 42], [91, 182],
   [68], [69], [116], [173], [196], [202], [205]]

private lemma blocksData_eq : blocksData = blocksNat.map (List.map mkDirData) := rfl

private lemma checkFullBlocks_sound {sHi ds tHi dt : ℕ}
    (hds1 : 1 ≤ ds) (hds : ds ≤ 43) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43)
    (Umin : Finset (ZMod 443))
    (hUmin : Umin = S443 1 0 ∪ BminSet sHi (44 - ds) ∪ CminSet tHi (44 - dt)) :
    ∀ (blks : List (List ℕ)) (budget defic : ℕ),
      defic ≤ budget →
      (∀ blk ∈ blks, ∀ d ∈ blk, (d : ZMod 443) ≠ 0) →
      checkFullBlocks sHi ds tHi dt budget (blks.map (List.map mkDirData)) defic = true →
      ∃ (ws : List ℕ) (hlen : ws.length = blks.length),
        (∀ (j : ℕ) (hj : j < blks.length),
          ∀ d ∈ blks[j], ∀ v : ZMod 443,
            ws[j]'(hlen ▸ hj) ≤ (Umin ∩ S443 (d : ZMod 443) v).card) ∧
        defic + (ws.map (fun w => 8 - w)).sum ≤ budget
  | [], budget, defic, hdb, _, _ =>
    ⟨[], rfl, fun j hj => by simp at hj, by simpa using hdb⟩
  | blk :: rest, budget, defic, _, hnz, hok => by
    simp only [List.map_cons, checkFullBlocks] at hok
    set w := (blk.map mkDirData).foldl (fun cap dd =>
      let f := dd.dA ||| rot (dd.getB ds) (sHi * dd.cB) ||| rot (dd.getC dt) (tHi * dd.cC)
      findW (winVec f) cap) 8
    have hle : defic + (8 - w) ≤ budget := by
      by_contra hlt
      have hbf : decide (defic + (8 - w) ≤ budget) = false := decide_eq_false hlt
      simp [hbf] at hok
    have hok_rest : checkFullBlocks sHi ds tHi dt budget (rest.map (List.map mkDirData))
        (defic + (8 - w)) = true := by
      have hbt : decide (defic + (8 - w) ≤ budget) = true := decide_eq_true hle
      simpa [hbt] using hok
    have hblk_nz : ∀ d ∈ blk, (d : ZMod 443) ≠ 0 := fun d hd => hnz blk (by simp) d hd
    have hrest_nz : ∀ b ∈ rest, ∀ d ∈ b, (d : ZMod 443) ≠ 0 :=
      fun b hb d hd => hnz b (by simp [hb]) d hd
    obtain ⟨_, hw_bound⟩ := foldl_dir_sound hds1 hds hdt1 hdt Umin hUmin blk 8 (le_refl 8) hblk_nz
    obtain ⟨ws_rest, hlen_rest, hbd_rest, hsum_rest⟩ :=
      checkFullBlocks_sound hds1 hds hdt1 hdt Umin hUmin rest budget (defic + (8 - w))
        hle hrest_nz hok_rest
    refine ⟨w :: ws_rest, by simp [hlen_rest], ?_, ?_⟩
    · intro j hj d hd v
      cases j with
      | zero => exact hw_bound d hd v
      | succ j' => exact hbd_rest j' (by simpa using hj) d hd v
    · simp only [List.map_cons, List.sum_cons]
      omega

private lemma checkRowBlocks_eq_checkFullBlocks (sHi ds tHi dt budget : ℕ) :
    ∀ (blks : List (List DirData)) (defic : ℕ),
      checkRowBlocks tHi dt budget
        (blks.map fun blk => blk.map fun dd =>
          { dAB := dd.dA ||| rot (dd.getB ds) (sHi * dd.cB), dd := dd }) defic =
      checkFullBlocks sHi ds tHi dt budget blks defic
  | [], _ => rfl
  | blk :: rest, defic => by
    simp only [List.map_cons, checkRowBlocks, checkFullBlocks, List.foldl_map]
    rw [checkRowBlocks_eq_checkFullBlocks sHi ds tHi dt budget rest]

private lemma checkRowLeaf_eq_checkFullBox (s0 ds t0 dt : ℕ) :
    let sHi := (s0 + ds - 1) % 443
    checkRowLeaf (minSlot AB_VEC s0 ds) (rot (baseDir1.getB ds) (sHi * 10) &&& maskNotA)
      (mkRowBlocks sHi ds) t0 dt = checkFullBox s0 ds t0 dt := by
  dsimp only [checkRowLeaf, checkFullBox, mkRowBlocks]
  have hand : (rot (baseDir1.getB ds) ((s0 + ds - 1) % 443 * 10) &&& maskNotA) &&&
      rot (baseDir1.getC dt) ((t0 + dt - 1) % 443 * 196) =
      (rot (baseDir1.getB ds) ((s0 + ds - 1) % 443 * 10) &&&
      rot (baseDir1.getC dt) ((t0 + dt - 1) % 443 * 196)) &&& maskNotA := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [Nat.testBit_and]
    cases (rot (baseDir1.getB ds) ((s0 + ds - 1) % 443 * 10)).testBit b <;>
      cases maskNotA.testBit b <;> cases (rot (baseDir1.getC dt) ((t0 + dt - 1) % 443 * 196)).testBit b <;> rfl
  rw [hand, checkRowBlocks_eq_checkFullBlocks]

/-! ### Part 6: Top-level Soundness Theorem -/

private def Blocks443 : Fin 13 → Finset (ZMod 443) :=
  ![{161,121},{154,135},{200,43},{20,40},{21,42},{91,182},
    {68},{69},{116},{173},{196},{202},{205}]

private def Goal443 (s t : ZMod 443) : Prop :=
  ∃ w : Fin 13 → ℕ,
    (∀ j, ∀ d ∈ Blocks443 j, ∀ v : ZMod 443, w j ≤ (U443 s t ∩ S443 d v).card) ∧
    76 + (∑ j, (8 - w j)) ≤ (129 - (U443 s t).card) + 72

private lemma blocksNat_nz : ∀ blk ∈ blocksNat, ∀ d ∈ blk, (d : ZMod 443) ≠ 0 := by
  decide

private lemma ite_false_eq_true {p : Prop} [Decidable p] {b : Bool}
    (h : (if p then false else b) = true) : ¬p ∧ b = true := by
  by_cases hp : p
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private lemma mem_B443_imp (j : Fin 13) (d : ZMod 443) (hd : d ∈ Blocks443 j) :
    ∃ dNat ∈ blocksNat[j.val]'(by simp [blocksNat]), d = (dNat : ZMod 443) := by
  fin_cases j
  · change d ∈ ({161, 121} : Finset (ZMod 443)) at hd
    rcases Finset.mem_insert.mp hd with rfl | h2
    · exact ⟨161, by decide, rfl⟩
    · rw [Finset.mem_singleton.mp h2]; exact ⟨121, by decide, rfl⟩
  · change d ∈ ({154, 135} : Finset (ZMod 443)) at hd
    rcases Finset.mem_insert.mp hd with rfl | h2
    · exact ⟨154, by decide, rfl⟩
    · rw [Finset.mem_singleton.mp h2]; exact ⟨135, by decide, rfl⟩
  · change d ∈ ({200, 43} : Finset (ZMod 443)) at hd
    rcases Finset.mem_insert.mp hd with rfl | h2
    · exact ⟨200, by decide, rfl⟩
    · rw [Finset.mem_singleton.mp h2]; exact ⟨43, by decide, rfl⟩
  · change d ∈ ({20, 40} : Finset (ZMod 443)) at hd
    rcases Finset.mem_insert.mp hd with rfl | h2
    · exact ⟨20, by decide, rfl⟩
    · rw [Finset.mem_singleton.mp h2]; exact ⟨40, by decide, rfl⟩
  · change d ∈ ({21, 42} : Finset (ZMod 443)) at hd
    rcases Finset.mem_insert.mp hd with rfl | h2
    · exact ⟨21, by decide, rfl⟩
    · rw [Finset.mem_singleton.mp h2]; exact ⟨42, by decide, rfl⟩
  · change d ∈ ({91, 182} : Finset (ZMod 443)) at hd
    rcases Finset.mem_insert.mp hd with rfl | h2
    · exact ⟨91, by decide, rfl⟩
    · rw [Finset.mem_singleton.mp h2]; exact ⟨182, by decide, rfl⟩
  · change d ∈ ({68} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨68, by decide, rfl⟩
  · change d ∈ ({69} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨69, by decide, rfl⟩
  · change d ∈ ({116} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨116, by decide, rfl⟩
  · change d ∈ ({173} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨173, by decide, rfl⟩
  · change d ∈ ({196} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨196, by decide, rfl⟩
  · change d ∈ ({202} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨202, by decide, rfl⟩
  · change d ∈ ({205} : Finset (ZMod 443)) at hd
    rw [Finset.mem_singleton.mp hd]; exact ⟨205, by decide, rfl⟩

private lemma sum_fin_getD_eq_list_sum :
    ∀ (n : ℕ) (ws : List ℕ), ws.length = n →
      (∑ j : Fin n, (8 - ws.getD j.val 0)) = (ws.map (fun w => 8 - w)).sum
  | 0, [], _ => by simp
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, [], hlen => by simp at hlen
  | n + 1, w :: rest, hlen => by
    have hrest : rest.length = n := by simpa using hlen
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    exact sum_fin_getD_eq_list_sum n rest hrest

private lemma getD_eq_getElem : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
    l.getD i 0 = l[i]'hi
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, hi => getD_eq_getElem rest i (by simpa using hi)

private lemma checkFullBox_sound {s0 ds t0 dt : ℕ}
    (hds1 : 1 ≤ ds) (hds : ds ≤ 43) (hdt1 : 1 ≤ dt) (hdt : dt ≤ 43)
    (hok : checkFullBox s0 ds t0 dt = true) :
    ∀ ks < ds, ∀ kt < dt, Goal443 ((s0 + ks : ℕ) : ZMod 443) ((t0 + kt : ℕ) : ZMod 443) := by
  unfold checkFullBox at hok
  set sHi := (s0 + ds - 1) % 443
  set tHi := (t0 + dt - 1) % 443
  set mAB := minSlot AB_VEC s0 ds
  set mAC := minSlot AC_VEC t0 dt
  set bMin := rot (baseDir1.getB ds) (sHi * 10)
  set cMin := rot (baseDir1.getC dt) (tHi * 196)
  set bcOutA := popcnt ((bMin &&& cMin) &&& maskNotA)
  set dropLb := mAB + mAC + bcOutA
  dsimp only at hok
  obtain ⟨hdrop4', hblks_ok0⟩ := ite_false_eq_true hok
  have hdrop4 : 4 ≤ dropLb := by
    change ¬(dropLb < 4) at hdrop4'
    omega
  have hblks_ok : checkFullBlocks sHi ds tHi dt (dropLb - 4)
      (blocksNat.map (List.map mkDirData)) 0 = true := by
    rwa [← blocksData_eq]
  set Umin := S443 1 0 ∪ BminSet sHi (44 - ds) ∪ CminSet tHi (44 - dt)
  obtain ⟨ws, hws_len, hws_bd, hws_sum⟩ :=
    checkFullBlocks_sound hds1 hds hdt1 hdt Umin rfl blocksNat (dropLb - 4) 0
      (Nat.zero_le _) blocksNat_nz hblks_ok
  have hlen13 : ws.length = 13 := by simpa [blocksNat] using hws_len
  have hbcOutA : bcOutA = ((BminSet sHi (44 - ds) \ S443 1 0) ∩
      (CminSet tHi (44 - dt) \ S443 1 0)).card := by
    dsimp only [bcOutA, bMin, cMin]
    rw [baseDir1_getB_rot sHi ds hds1 hds, baseDir1_getC_rot tHi dt hdt1 hdt,
      enc_ind_inter, enc_ind_sdiffA]
    have hset : (BminSet sHi (44 - ds) ∩ CminSet tHi (44 - dt)) \ S443 1 0 =
        (BminSet sHi (44 - ds) \ S443 1 0) ∩ (CminSet tHi (44 - dt) \ S443 1 0) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hset]
    refine popcnt_ind _ ?_
    have hsub : (BminSet sHi (44 - ds) \ S443 1 0) ∩ (CminSet tHi (44 - dt) \ S443 1 0) ⊆
        BminSet sHi (44 - ds) :=
      Finset.inter_subset_left.trans Finset.sdiff_subset
    have hcardB : (BminSet sHi (44 - ds)).card ≤ 44 - ds := by
      unfold BminSet
      calc (((Finset.range (44 - ds)).image _).image _).card
          ≤ ((Finset.range (44 - ds)).image _).card := Finset.card_image_le
        _ ≤ (Finset.range (44 - ds)).card := Finset.card_image_le
        _ = 44 - ds := Finset.card_range _
    have := Finset.card_le_card hsub
    omega
  intro ks hks kt hkt
  set s : ZMod 443 := ((s0 + ks : ℕ) : ZMod 443)
  set t : ZMod 443 := ((t0 + kt : ℕ) : ZMod 443)
  have hBsub : BminSet sHi (44 - ds) ⊆ S443 133 s := BminSet_subset hds1 hds hks
  have hCsub : CminSet tHi (44 - dt) ⊆ S443 165 t := CminSet_subset hdt1 hdt hkt
  have hUsub : Umin ⊆ U443 s t := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact hBsub.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact hCsub.trans Finset.subset_union_right
  have hmAB_le : mAB ≤ (S443 1 0 ∩ S443 133 s).card := by
    have hlt128 : ∀ (i : ℕ), i < 443 → (S443 1 0 ∩ S443 133 (i : ZMod 443)).card < 128 := by
      intro i _
      have hle : (S443 1 0 ∩ S443 133 (i : ZMod 443)).card ≤ (S443 1 0).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h43 : (S443 1 0).card = 43 := card_S443 (by decide) 0
      omega
    have h1 := minSlot_le AB_VEC_eq hlt128 s0 ds ks hks
    simpa [s, ZMod.natCast_mod] using h1
  have hmAC_le : mAC ≤ (S443 1 0 ∩ S443 165 t).card := by
    have hlt128 : ∀ (i : ℕ), i < 443 → (S443 1 0 ∩ S443 165 (i : ZMod 443)).card < 128 := by
      intro i _
      have hle : (S443 1 0 ∩ S443 165 (i : ZMod 443)).card ≤ (S443 1 0).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h43 : (S443 1 0).card = 43 := card_S443 (by decide) 0
      omega
    have h1 := minSlot_le AC_VEC_eq hlt128 t0 dt kt hkt
    simpa [t, ZMod.natCast_mod] using h1
  have hbc_le : bcOutA ≤ ((S443 133 s \ S443 1 0) ∩ (S443 165 t \ S443 1 0)).card := by
    rw [hbcOutA]
    exact Finset.card_le_card (Finset.inter_subset_inter
      (Finset.sdiff_subset_sdiff hBsub (Finset.Subset.refl _))
      (Finset.sdiff_subset_sdiff hCsub (Finset.Subset.refl _)))
  have hdrop_le : dropLb ≤ 129 - (U443 s t).card := by
    rw [card_U443_drop s t]
    dsimp only [dropLb]
    omega
  refine ⟨fun j => ws.getD j.val 0, ?_, ?_⟩
  · intro j d hd v
    obtain ⟨dNat, hdNat, rfl⟩ := mem_B443_imp j d hd
    have hj_len : j.val < blocksNat.length := by simp [blocksNat]
    have hj_ws : j.val < ws.length := by omega
    dsimp only
    rw [getD_eq_getElem _ _ hj_ws]
    have h1 := hws_bd j.val hj_len dNat hdNat v
    exact h1.trans (Finset.card_le_card (Finset.inter_subset_inter_right hUsub))
  · dsimp only
    rw [sum_fin_getD_eq_list_sum 13 ws hlen13]
    omega

private lemma checkSub_sound :
    ∀ (tr : SubTree) (s0 ds t0 dt : ℕ),
      1 ≤ ds → ds ≤ 43 → 1 ≤ dt → dt ≤ 43 →
      checkSub s0 ds t0 dt tr = true →
      ∀ ks < ds, ∀ kt < dt, Goal443 ((s0 + ks : ℕ) : ZMod 443) ((t0 + kt : ℕ) : ZMod 443)
  | .leaf, s0, ds, t0, dt, hds1, hds, hdt1, hdt, hok =>
    checkFullBox_sound hds1 hds hdt1 hdt hok
  | .splitS h l r, s0, ds, t0, dt, hds1, hds, hdt1, hdt, hok => by
    simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hh0, hhlt⟩, hokL⟩, hokR⟩ := hok
    intro ks hks kt hkt
    by_cases hkl : ks < h
    · exact checkSub_sound l s0 h t0 dt (by omega) (by omega) hdt1 hdt hokL ks hkl kt hkt
    · have h1 := checkSub_sound r ((s0 + h) % 443) (ds - h) t0 dt
        (by omega) (by omega) hdt1 hdt hokR (ks - h) (by omega) kt hkt
      have hcast : (((s0 + h) % 443 + (ks - h) : ℕ) : ZMod 443) = ((s0 + ks : ℕ) : ZMod 443) := by
        push_cast; rw [ZMod.natCast_mod]; push_cast
        have : ((ks - h : ℕ) : ZMod 443) = (ks : ZMod 443) - (h : ZMod 443) := Nat.cast_sub (by omega)
        rw [this]; ring
      rwa [hcast] at h1
  | .splitT h l r, s0, ds, t0, dt, hds1, hds, hdt1, hdt, hok => by
    simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hh0, hhlt⟩, hokL⟩, hokR⟩ := hok
    intro ks hks kt hkt
    by_cases hkl : kt < h
    · exact checkSub_sound l s0 ds t0 h hds1 hds (by omega) (by omega) hokL ks hks kt hkl
    · have h1 := checkSub_sound r s0 ds ((t0 + h) % 443) (dt - h)
        hds1 hds (by omega) (by omega) hokR ks hks (kt - h) (by omega)
      have hcast : (((t0 + h) % 443 + (kt - h) : ℕ) : ZMod 443) = ((t0 + kt : ℕ) : ZMod 443) := by
        push_cast; rw [ZMod.natCast_mod]; push_cast
        have : ((kt - h : ℕ) : ZMod 443) = (kt : ZMod 443) - (h : ZMod 443) := Nat.cast_sub (by omega)
        rw [this]; ring
      rwa [hcast] at h1

private lemma checkStripItems_sound (s0 ds : ℕ) (hds1 : 1 ≤ ds) (hds : ds ≤ 43) :
    ∀ (items : List RowItem) (tOff : ℕ),
      let sHi := (s0 + ds - 1) % 443
      checkStripItems s0 ds (minSlot AB_VEC s0 ds)
        (rot (baseDir1.getB ds) (sHi * 10) &&& maskNotA) (mkRowBlocks sHi ds) tOff items = true →
      ∀ ks < ds, ∀ t : ℕ, tOff ≤ t → t < 443 →
        Goal443 ((s0 + ks : ℕ) : ZMod 443) (t : ZMod 443)
  | [], tOff, hok, _, _, t, ht1, ht2 => by
    simp only [checkStripItems, decide_eq_true_eq] at hok
    omega
  | (.row dt) :: rest, tOff, hok, ks, hks, t, ht1, ht2 => by
    simp only [checkStripItems, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hdt0, hdt12⟩, hleaf⟩, hrest⟩ := hok
    by_cases hlt : t < tOff + dt
    · rw [checkRowLeaf_eq_checkFullBox] at hleaf
      have h1 := checkFullBox_sound hds1 hds (by omega) (by omega) hleaf ks hks (t - tOff) (by omega)
      have hteq : tOff + (t - tOff) = t := by omega
      rwa [hteq] at h1
    · exact checkStripItems_sound s0 ds hds1 hds rest (tOff + dt) hrest ks hks t (by omega) ht2
  | (.sub dt tr) :: rest, tOff, hok, ks, hks, t, ht1, ht2 => by
    simp only [checkStripItems, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hdt0, hdt12⟩, hsub⟩, hrest⟩ := hok
    by_cases hlt : t < tOff + dt
    · have h1 := checkSub_sound tr s0 ds tOff dt hds1 hds (by omega) (by omega) hsub ks hks (t - tOff) (by omega)
      have hteq : tOff + (t - tOff) = t := by omega
      rwa [hteq] at h1
    · exact checkStripItems_sound s0 ds hds1 hds rest (tOff + dt) hrest ks hks t (by omega) ht2

private lemma checkChunk_sound (sOffTarget : ℕ) :
    ∀ (ch : List (ℕ × ℕ × List RowItem)) (sOff : ℕ),
      checkChunk sOffTarget sOff ch = true →
      ∀ k, sOff ≤ k → k < sOffTarget → ∀ t : ZMod 443,
        Goal443 ((114 + k : ℕ) : ZMod 443) t
  | [], sOff, hok, k, hk1, hk2, _ => by
    simp only [checkChunk, beq_iff_eq] at hok
    omega
  | (s0, ds, items) :: rest, sOff, hok, k, hk1, hk2, t => by
    simp only [checkChunk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hs0, hds0⟩, hds5⟩, hstrip⟩, hrest⟩ := hok
    by_cases hlt : k < sOff + ds
    · have h1 := checkStripItems_sound s0 ds (by omega) (by omega) items 0 hstrip
        (k - sOff) (by omega) t.val (Nat.zero_le _) t.val_lt
      rw [ZMod.natCast_zmod_val] at h1
      have hseq : ((s0 + (k - sOff) : ℕ) : ZMod 443) = ((114 + k : ℕ) : ZMod 443) := by
        rw [hs0]; push_cast; rw [ZMod.natCast_mod]; push_cast
        have : ((k - sOff : ℕ) : ZMod 443) = (k : ZMod 443) - (sOff : ZMod 443) := Nat.cast_sub (by omega)
        rw [this]; ring
      rwa [hseq] at h1
    · exact checkChunk_sound sOffTarget rest (sOff + ds) hrest k (by omega) hk2 t

private lemma goal443_reflect {s t : ZMod 443}
    (h : Goal443 (42 * 132 - s) (42 * 164 - t)) : Goal443 s t := by
  have href := Conjectures.LonelyRunner.Grid443WindowCountAndPhaseReflection s t
  obtain ⟨hcard, hdir⟩ := href
  obtain ⟨w, hw_bd, hw_sum⟩ := h
  refine ⟨w, ?_, ?_⟩
  · intro j d hd v
    obtain ⟨dNat, hdNat, rfl⟩ := mem_B443_imp j d hd
    have hdnz : (dNat : ZMod 443) ≠ 0 :=
      blocksNat_nz _ (List.getElem_mem _) dNat hdNat
    have heq := (hdir (dNat : ZMod 443) hdnz v).2
    change (U443 s t ∩ S443 (dNat : ZMod 443) v).card =
      (U443 (42 * 132 - s) (42 * 164 - t) ∩ S443 (dNat : ZMod 443) (42 * ((dNat : ZMod 443) - 1) - v)).card at heq
    rw [heq]
    exact hw_bd j (dNat : ZMod 443) hd (42 * ((dNat : ZMod 443) - 1) - v)
  · change (U443 s t).card = (U443 (42 * 132 - s) (42 * 164 - t)).card at hcard
    rw [hcard]
    exact hw_sum

private lemma goal443_of_half
    (hhalf : ∀ k < 222, ∀ t : ZMod 443, Goal443 ((114 + k : ℕ) : ZMod 443) t) :
    ∀ s t : ZMod 443, Goal443 s t := by
  intro s t
  set k := (s - 114).val
  have hk : k < 443 := (s - 114).val_lt
  by_cases hlt : k < 222
  · have hs : ((114 + k : ℕ) : ZMod 443) = s := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [← hs]
    exact hhalf k hlt t
  · apply goal443_reflect
    have h42 : (42 : ZMod 443) * 132 = 228 := by decide
    have h228 : (228 : ZMod 443) = 114 + 114 := by decide
    have hs : 42 * 132 - s = ((114 + (443 - k) : ℕ) : ZMod 443) := by
      rw [h42, h228]
      have hsub : ((443 - k : ℕ) : ZMod 443) = -(s - 114) := by
        rw [Nat.cast_sub (by omega)]
        have h443 : ((443 : ℕ) : ZMod 443) = 0 := ZMod.natCast_self 443
        rw [h443, ZMod.natCast_zmod_val, zero_sub]
      push_cast; rw [hsub]; ring
    rw [hs]
    exact hhalf (443 - k) (by omega) (42 * 164 - t)

theorem main_of_half
    (hhalf : ∀ k < 222, ∀ t : ZMod 443, Goal443 ((114 + k : ℕ) : ZMod 443) t) :
    (by
      classical
      exact
        let S : ZMod 443 → ZMod 443 → Finset (ZMod 443) := fun d v =>
          Finset.univ.filter (fun x => (d * x - v).val < 43)
        let U := fun s t => S 1 0 ∪ S 133 s ∪ S 165 t
        let B : Fin 13 → Finset (ZMod 443) :=
          ![{161,121},{154,135},{200,43},{20,40},{21,42},{91,182},
            {68},{69},{116},{173},{196},{202},{205}]
        ∀ s t : ZMod 443, ∃ w : Fin 13 → ℕ,
          (∀ j, ∀ d ∈ B j, ∀ v : ZMod 443, w j ≤ (U s t ∩ S d v).card) ∧
          76 + (∑ j, (8 - w j)) ≤ (129 - (U s t).card) + 72) := by
  classical
  intro S U B s t
  have hS : ∀ d v, S d v = S443 d v := fun d v => by ext x; simp [S, S443]
  have hU : U s t = U443 s t := by ext x; simp [U, U443, hS]
  have hB : ∀ j, B j = Blocks443 j := fun j => by
    fin_cases j <;> (ext x; simp [B, Blocks443])
  obtain ⟨w, hw1, hw2⟩ := goal443_of_half hhalf s t
  refine ⟨w, ?_, ?_⟩
  · intro j d hd v
    rw [hB j] at hd
    have hEq : (U s t ∩ S d v).card = (U443 s t ∩ S443 d v).card :=
      congrArg Finset.card (by ext x; simp [hU, hS])
    rw [hEq]
    exact hw1 j d hd v
  · rw [hU]
    exact hw2

/-! ### Part 7: Kernel-Checked Certificate Chunks -/

private def chunk_0 : List (ℕ × ℕ × List RowItem) := [
  (114, 5, [.row 5, .row 3, .row 1, .row 3, .row 7, .row 6, .row 8, .row 7, .row 8, .row 9, .row 10, .row 7, .row 7, .row 5, .row 5, .row 6, .row 7, .row 5, .row 5, .row 4, .row 4, .row 5, .row 6, .row 7, .row 7, .row 8, .row 6, .row 8, .row 9, .row 10, .row 7, .row 7, .row 5, .row 4, .row 6, .row 2, .row 1, .row 2, .row 2, .row 2, .row 5, .row 3, .row 2, .row 3, .row 3, .row 5, .row 7, .row 6, .row 9, .row 7, .row 5, .row 4, .row 2, .row 4, .row 3, .row 3, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 4, .row 4, .row 5, .row 8, .row 4, .row 2, .row 3, .row 1, .row 2, .row 3, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 2, .row 1, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 3, .row 2, .row 5, .row 9, .row 5, .row 6, .row 3, .row 5, .row 6, .row 2, .row 4, .row 9, .row 8, .row 7, .row 8, .row 4]),
  (119, 5, [.row 6, .row 2, .row 2, .row 4, .row 8, .row 5, .row 4, .row 6, .row 6, .row 7, .row 5, .row 6, .row 4, .row 3, .row 2, .row 6, .row 6, .row 6, .row 5, .row 7, .row 6, .row 3, .row 4, .row 3, .row 4, .row 4, .row 3, .row 2, .row 3, .row 4, .row 9, .row 7, .row 7, .row 5, .row 8, .row 9, .row 9, .row 7, .row 5, .row 8, .row 6, .row 7, .row 5, .row 4, .row 4, .row 3, .row 3, .row 8, .row 5, .row 5, .row 6, .row 6, .row 7, .row 2, .row 4, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 3, .row 3, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 5, .row 5, .row 6, .row 2, .row 2, .row 1, .row 1, .row 1, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 2, .row 1, .row 3, .row 4, .row 2, .row 1, .row 1, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 5, .row 5, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 2, .row 2, .row 1, .row 3, .row 5, .row 2, .row 2, .row 3, .row 3, .row 6, .row 9, .row 5, .row 5, .row 7, .row 2]),
  (124, 5, [.row 5, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 5, .row 3, .row 3, .row 4, .row 2, .row 1, .row 4, .row 4, .row 8, .row 7, .row 7, .row 7, .row 6, .row 7, .row 4, .row 4, .row 4, .row 7, .row 6, .row 6, .row 3, .row 4, .row 4, .row 6, .row 4, .row 4, .row 7, .row 5, .row 8, .row 4, .row 7, .row 6, .row 9, .row 9, .row 8, .row 5, .row 5, .row 3, .row 5, .row 5, .row 4, .row 4, .row 4, .row 3, .row 3, .row 8, .row 8, .row 7, .row 4, .row 8, .row 4, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 1, .row 1, .row 2, .row 1, .row 2, .row 6, .row 6, .row 7, .row 5, .row 3, .row 1, .row 2, .row 3, .row 3, .row 2, .row 1, .row 3, .row 6, .row 1, .row 1, .row 2, .row 6, .row 4, .row 7, .row 8, .row 4, .row 6, .row 4, .row 6, .row 5, .row 5, .row 6, .row 8, .row 4, .row 6, .row 7, .row 3, .row 2]),
  (129, 5, [.row 8, .row 6, .row 6, .row 5, .row 6, .row 8, .row 9, .row 10, .row 10, .row 9, .row 10, .row 10, .row 10, .row 7, .row 6, .row 8, .row 6, .row 6, .row 9, .row 9, .row 10, .row 6, .row 7, .row 9, .row 10, .row 10, .row 9, .row 9, .row 7, .row 4, .row 10, .row 9, .row 6, .row 5, .row 10, .row 6, .row 7, .row 5, .row 9, .row 9, .row 9, .row 4, .row 4, .row 4, .row 5, .row 7, .row 6, .row 10, .row 9, .row 7, .row 7, .row 8, .row 8, .row 10, .row 10, .row 8, .row 9, .row 3]),
  (134, 5, [.row 10, .row 10, .row 10, .row 10, .row 10, .row 10, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 10, .row 12, .row 12, .row 10, .row 12, .row 12, .row 10, .row 8, .row 12, .row 12, .row 8, .row 8, .row 12, .row 10, .row 6, .row 7, .row 9, .row 9, .row 12, .row 12, .row 12, .row 10, .row 10, .row 12, .row 9, .row 7])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_0 : checkChunk 25 0 chunk_0 = true := by decide

private def chunk_1 : List (ℕ × ℕ × List RowItem) := [
  (139, 5, [.row 8, .row 6, .row 6, .row 5, .row 8, .row 7, .row 8, .row 9, .row 6, .row 8, .row 6, .row 10, .row 10, .row 12, .row 10, .row 8, .row 7, .row 10, .row 10, .row 9, .row 10, .row 8, .row 6, .row 7, .row 12, .row 10, .row 9, .row 7, .row 12, .row 9, .row 5, .row 8, .row 9, .row 8, .row 7, .row 6, .row 7, .row 9, .row 10, .row 8, .row 9, .row 10, .row 10, .row 10, .row 10, .row 7, .row 7, .row 7, .row 12, .row 9, .row 7, .row 9, .row 6]),
  (144, 5, [.row 10, .row 10, .row 4, .row 6, .row 7, .row 3, .row 3, .row 5, .row 3, .row 6, .row 4, .row 4, .row 5, .row 5, .row 8, .row 6, .row 5, .row 7, .row 6, .row 3, .row 6, .row 7, .row 4, .row 5, .row 6, .row 8, .row 6, .row 7, .row 4, .row 7, .row 4, .row 5, .row 1, .row 3, .row 1, .row 1, .row 2, .row 5, .row 5, .row 7, .row 4, .row 2, .row 5, .row 4, .row 4, .row 3, .row 3, .row 4, .row 3, .row 9, .row 4, .row 7, .row 6, .row 9, .row 4, .row 2, .row 4, .row 2, .row 3, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 2, .row 4, .row 3, .row 1, .row 4, .row 3, .row 6, .row 8, .row 6, .row 8, .row 9, .row 6, .row 7, .row 9, .row 7, .row 7, .row 9, .row 3, .row 3, .row 4, .row 5, .row 1, .row 1, .row 3, .row 5, .row 6, .row 2, .row 4, .row 3, .row 6, .row 6]),
  (149, 5, [.row 8, .row 8, .row 7, .row 7, .row 3, .row 5, .row 3, .row 4, .row 3, .row 4, .row 4, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 2, .row 4, .row 4, .row 1, .row 8, .row 4, .row 5, .row 5, .row 8, .row 5, .row 4, .row 5, .row 6, .row 4, .row 6, .row 6, .row 5, .row 6, .row 4, .row 6, .row 4, .row 4, .row 4, .row 3, .row 4, .row 4, .row 3, .row 3, .row 5, .row 5, .row 5, .row 3, .row 2, .row 2, .row 3, .row 6, .row 3, .row 1, .row 3, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 2, .row 1, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 7, .row 3, .row 1, .row 2, .row 1, .row 3, .row 1, .row 3, .row 2, .row 3, .row 5, .row 5, .row 2, .row 4, .row 5, .row 6, .row 7, .row 8, .row 5, .row 7, .row 7, .row 6, .row 7, .row 5, .row 4, .row 6, .row 3, .row 7, .row 4, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 2, .row 1, .row 5, .row 4, .row 5, .row 3, .row 4, .row 4, .row 7, .row 4]),
  (154, 5, [.row 12, .row 9, .row 8, .row 4, .row 4, .row 5, .row 4, .row 6, .row 5, .row 4, .row 4, .row 4, .row 3, .row 5, .row 7, .row 6, .row 7, .row 6, .row 4, .row 4, .row 9, .row 6, .row 9, .row 10, .row 6, .row 4, .row 8, .row 8, .row 3, .row 5, .row 4, .row 4, .row 5, .row 6, .row 6, .row 6, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 4, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 3, .row 2, .row 5, .row 7, .row 5, .row 7, .row 7, .row 6, .row 2, .row 1, .row 4, .row 4, .row 1, .row 3, .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf .leaf) .leaf) .leaf), .row 4, .row 2, .row 2, .row 2, .row 2, .row 4, .row 6, .row 12, .row 8, .row 5, .row 5, .row 5, .row 4, .row 7, .row 6, .row 7, .row 9, .row 8, .row 4, .row 3, .row 2, .row 2, .row 1, .row 2, .row 2, .row 4, .row 2, .row 2, .row 2, .row 1, .row 1, .row 2, .row 6, .row 4, .row 3, .row 6, .row 5, .row 1]),
  (159, 5, [.row 10, .row 10, .row 8, .row 4, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 2, .row 3, .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 3, .row 3, .row 6, .row 10, .row 10, .row 7, .row 6, .row 8, .row 7, .row 5, .row 8, .row 9, .row 6, .row 6, .row 3, .row 4, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 2, .row 2, .row 4, .row 2, .row 3, .row 1, .row 1, .row 3, .row 3, .row 7, .row 4, .row 5, .row 5, .row 7, .row 1, .row 5, .row 3, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 3, .row 4, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 6, .row 9, .row 6, .row 4, .row 3, .row 5, .row 2, .row 6, .row 5, .row 7, .row 3, .row 3, .row 8, .row 9, .row 8, .row 8, .row 6, .row 4, .row 9, .row 10, .row 10, .row 6, .row 4, .row 5, .row 2, .row 4, .row 7, .row 8, .row 7, .row 2, .row 5, .row 9])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_1 : checkChunk 50 25 chunk_1 = true := by decide

private def chunk_2 : List (ℕ × ℕ × List RowItem) := [
  (164, 5, [.row 9, .row 10, .row 9, .row 8, .row 2, .row 7, .row 3, .row 2, .row 5, .row 2, .row 5, .row 3, .row 3, .row 7, .row 7, .row 8, .row 8, .row 9, .row 4, .row 10, .row 10, .row 9, .row 9, .row 6, .row 6, .row 6, .row 5, .row 4, .row 6, .row 2, .row 3, .row 5, .row 5, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) (.splitS 1 .leaf .leaf))), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 6, .row 5, .row 3, .row 4, .row 3, .row 6, .row 6, .row 7, .row 9, .row 7, .row 6, .row 2, .row 2, .row 2, .row 6, .row 5, .row 5, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 3, .row 5, .row 6, .row 6, .row 6, .row 6, .row 4, .row 7, .row 4, .row 5, .row 4, .row 9, .row 7, .row 7, .row 6, .row 6, .row 2, .row 1, .row 2, .row 3, .row 6, .row 5, .row 6, .row 6, .row 6, .row 7, .row 2]),
  (169, 5, [.row 9, .row 7, .row 4, .row 7, .row 3, .row 3, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 5, .row 3, .row 10, .row 10, .row 5, .row 8, .row 6, .row 4, .row 7, .row 6, .row 7, .row 8, .row 5, .row 6, .row 3, .row 6, .row 2, .row 2, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 2, .row 1, .row 2, .row 3, .row 6, .row 8, .row 7, .row 7, .row 4, .row 3, .row 3, .row 3, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 1, .row 3, .row 6, .row 6, .row 6, .row 7, .row 7, .row 3, .row 6, .row 5, .row 6, .row 5, .row 4, .row 4, .row 3, .row 7, .row 10, .row 8, .row 5, .row 7, .row 4, .row 7, .row 6, .row 9, .row 8, .row 8, .row 6, .row 4, .row 3, .row 7, .row 5, .row 6, .row 4, .row 7, .row 9, .row 3]),
  (174, 5, [.row 9, .row 7, .row 8, .row 10, .row 8, .row 8, .row 9, .row 7, .row 7, .row 9, .row 8, .row 7, .row 10, .row 7, .row 8, .row 7, .row 6, .row 6, .row 6, .row 8, .row 9, .row 9, .row 7, .row 7, .row 6, .row 6, .row 7, .row 8, .row 7, .row 9, .row 6, .row 10, .row 10, .row 9, .row 10, .row 5, .row 9, .row 9, .row 8, .row 10, .row 8, .row 6, .row 7, .row 12, .row 10, .row 10, .row 10, .row 10, .row 8, .row 5, .row 8, .row 6, .row 8, .row 12, .row 7]),
  (179, 5, [.row 12, .row 10, .row 10, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 12, .row 9, .row 8, .row 12, .row 10, .row 12, .row 10, .row 12, .row 12, .row 12, .row 12, .row 12, .row 10, .row 12, .row 12, .row 12, .row 12, .row 12, .row 10, .row 9, .row 12, .row 12, .row 12, .row 12, .row 10, .row 12, .row 12, .row 12, .row 12, .row 11]),
  (184, 5, [.row 9, .row 7, .row 6, .row 9, .row 10, .row 10, .row 9, .row 12, .row 8, .row 8, .row 6, .row 6, .row 9, .row 6, .row 6, .row 6, .row 5, .row 6, .row 8, .row 8, .row 8, .row 7, .row 7, .row 8, .row 10, .row 8, .row 8, .row 7, .row 6, .row 6, .row 6, .row 9, .row 9, .row 9, .row 10, .row 8, .row 9, .row 8, .row 6, .row 6, .row 8, .row 9, .row 10, .row 9, .row 9, .row 9, .row 9, .row 10, .row 10, .row 9, .row 10, .row 10, .row 9, .row 10, .row 3])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_2 : checkChunk 75 50 chunk_2 = true := by decide

private def chunk_3 : List (ℕ × ℕ × List RowItem) := [
  (189, 5, [.row 7, .row 2, .row 1, .row 1, .row 2, .row 6, .row 4, .row 8, .row 6, .row 9, .row 6, .row 5, .row 5, .row 9, .row 4, .row 5, .row 6, .row 9, .row 5, .row 4, .row 4, .row 2, .row 2, .row 3, .row 4, .row 1, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 1, .row 1, .row 1, .row 2, .row 6, .row 5, .row 8, .row 5, .row 4, .row 4, .row 3, .row 2, .row 2, .row 2, .row 2, .row 3, .row 4, .row 5, .row 5, .row 9, .row 7, .row 8, .row 3, .row 1, .row 2, .row 2, .row 3, .row 1, .row 2, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 2, .row 2, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 2, .row 3, .row 4, .row 6, .row 10, .row 9, .row 5, .row 4, .row 3, .row 6, .row 7, .row 5, .row 7, .row 6, .row 9, .row 5, .row 4, .row 7, .row 4, .row 3, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 1, .row 1, .row 4, .row 6, .row 8, .row 7, .row 10, .row 7, .row 7, .row 7, .row 5, .row 6, .row 4]),
  (194, 5, [.row 5, .row 2, .row 1, .row 2, .row 6, .row 4, .row 8, .row 9, .row 9, .row 6, .row 3, .row 4, .row 3, .row 6, .row 2, .row 4, .row 5, .row 2, .row 3, .row 2, .row 4, .row 7, .row 4, .row 2, .row 4, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 4, .row 4, .row 3, .row 4, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 3, .row 2, .row 5, .row 4, .row 8, .row 8, .row 7, .row 5, .row 1, .row 2, .row 3, .row 3, .row 5, .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 3, .row 1, .row 2, .row 1, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 8, .row 3, .row 2, .row 1, .row 2, .row 3, .row 1, .row 2, .row 1, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 4, .row 4, .row 5, .row 6, .row 9, .row 6, .row 5, .row 4, .row 9, .row 4, .row 9, .row 8, .row 9, .row 9, .row 4, .row 2, .row 2, .row 3, .row 4, .row 1, .row 2, .row 5, .row 2, .row 2, .row 4, .row 4, .row 4, .row 5, .row 8, .row 6, .row 5, .row 5, .row 4, .row 6, .row 6, .row 4, .row 7, .row 7, .row 4]),
  (199, 5, [.row 8, .row 8, .row 5, .row 10, .row 7, .row 7, .row 10, .row 1, .row 2, .row 4, .row 4, .row 7, .row 6, .row 9, .row 6, .row 5, .row 4, .row 6, .row 4, .row 2, .row 4, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf (.splitS 1 .leaf .leaf))), .row 4, .row 1, .row 2, .row 1, .row 1, .row 3, .row 5, .row 6, .row 6, .row 6, .row 1, .row 3, .row 3, .row 4, .row 2, .row 3, .row 3, .row 3, .row 2, .row 3, .row 4, .row 5, .row 7, .row 6, .row 7, .row 5, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 1, .row 2, .row 3, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 1, .row 1, .row 3, .row 3, .row 3, .row 9, .row 10, .row 10, .row 8, .row 6, .row 10, .row 10, .row 9, .row 5, .row 5, .row 4, .row 3, .row 2, .row 2, .row 4, .row 5, .row 6, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 9, .row 8, .row 9, .row 8, .row 6, .row 7, .row 8, .row 7]),
  (204, 5, [.row 5, .row 4, .row 3, .row 1, .row 2, .row 4, .row 5, .row 9, .row 9, .row 9, .row 6, .row 4, .row 3, .row 5, .row 4, .row 2, .row 5, .row 9, .row 8, .row 6, .row 4, .row 2, .row 4, .row 2, .row 4, .row 3, .row 2, .row 4, .row 3, .row 1, .row 2, .row 1, .row 1, .row 2, .row 8, .row 6, .row 9, .row 7, .row 4, .row 3, .row 2, .row 4, .row 3, .row 4, .row 6, .row 5, .row 8, .row 4, .row 8, .row 3, .row 3, .row 1, .row 3, .row 5, .row 3, .row 7, .row 4, .row 5, .row 3, .row 4, .row 9, .row 10, .row 7, .row 5, .row 6, .row 4, .row 2, .row 4, .row 5, .row 6, .row 3, .row 5, .row 7, .row 4, .row 4, .row 4, .row 3, .row 2, .row 3, .row 6, .row 5, .row 4, .row 3, .row 4, .row 5, .row 7, .row 8, .row 7, .row 9, .row 8, .row 5, .row 5, .row 5, .row 3, .row 3, .row 3]),
  (209, 5, [.row 3, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 3, .row 4, .row 5, .row 9, .row 8, .row 7, .row 10, .row 4, .row 9, .row 6, .row 5, .row 7, .row 10, .row 5, .row 3, .row 3, .row 2, .row 4, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 3, .row 1, .row 2, .row 1, .row 3, .row 7, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 2, .row 4, .row 4, .row 5, .row 6, .row 2, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 1, .row 3, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 4, .row 3, .row 4, .row 4, .row 5, .row 1, .row 2, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 5, .row 4, .row 3, .row 3, .row 7, .row 3, .row 8, .row 9, .row 10, .row 7, .row 6, .row 4, .row 4, .row 5, .row 10, .row 10, .row 4, .row 3, .row 3, .row 4, .row 3, .row 2, .row 2, .row 2, .row 6, .row 5, .row 5, .row 7, .row 5, .row 9, .row 10, .row 12, .row 9, .row 4, .row 4, .row 5, .row 3, .row 2, .row 4])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_3 : checkChunk 100 75 chunk_3 = true := by decide

private def chunk_4 : List (ℕ × ℕ × List RowItem) := [
  (214, 5, [.row 5, .row 4, .row 7, .row 7, .row 8, .row 9, .row 7, .row 7, .row 6, .row 7, .row 7, .row 8, .row 9, .row 7, .row 2, .row 3, .row 4, .row 2, .row 2, .row 5, .row 4, .row 4, .row 4, .row 4, .row 3, .row 5, .row 7, .row 7, .row 7, .row 8, .row 6, .row 3, .row 3, .row 2, .row 5, .row 4, .row 2, .row 5, .row 7, .row 7, .row 4, .row 6, .row 2, .row 1, .row 2, .row 3, .row 6, .row 2, .row 3, .row 4, .row 2, .row 1, .row 5, .row 3, .row 3, .row 7, .row 9, .row 5, .row 5, .row 7, .row 4, .row 3, .row 3, .row 4, .row 5, .row 6, .row 5, .row 4, .row 7, .row 3, .row 4, .row 5, .row 4, .row 9, .row 5, .row 6, .row 7, .row 4, .row 6, .row 5, .row 10, .row 8, .row 9, .row 5, .row 5, .row 7, .row 4, .row 3]),
  (219, 5, [.row 10, .row 9, .row 6, .row 10, .row 7, .row 12, .row 7, .row 10, .row 8, .row 9, .row 6, .row 9, .row 8, .row 10, .row 10, .row 10, .row 10, .row 7, .row 9, .row 9, .row 7, .row 9, .row 10, .row 10, .row 10, .row 5, .row 6, .row 7, .row 9, .row 8, .row 9, .row 8, .row 5, .row 7, .row 10, .row 6, .row 10, .row 10, .row 8, .row 7, .row 5, .row 6, .row 5, .row 6, .row 9, .row 8, .row 10, .row 8, .row 7, .row 6, .row 9, .row 8, .row 9, .row 10]),
  (224, 5, [.row 10, .row 10, .row 8, .row 10, .row 12, .row 10, .row 8, .row 6, .row 6, .row 9, .row 10, .row 10, .row 10, .row 9, .row 10, .row 9, .row 12, .row 12, .row 8, .row 10, .row 9, .row 9, .row 10, .row 10, .row 10, .row 12, .row 10, .row 9, .row 10, .row 10, .row 10, .row 9, .row 10, .row 9, .row 12, .row 10, .row 12, .row 9, .row 10, .row 8, .row 9, .row 6, .row 9, .row 10, .row 7, .row 12, .row 3]),
  (229, 5, [.row 8, .row 12, .row 5, .row 9, .row 8, .row 7, .row 5, .row 6, .row 6, .row 6, .row 7, .row 4, .row 10, .row 10, .row 7, .row 5, .row 6, .row 5, .row 7, .row 10, .row 9, .row 12, .row 6, .row 7, .row 6, .row 6, .row 6, .row 8, .row 9, .row 8, .row 7, .row 9, .row 5, .row 7, .row 8, .row 8, .row 5, .row 7, .row 4, .row 7, .row 3, .row 5, .row 6, .row 6, .row 9, .row 7, .row 7, .row 8, .row 7, .row 7, .row 7, .row 7, .row 3, .row 3, .row 6, .row 3, .row 5, .row 3, .row 6, .row 5, .row 4, .row 7, .row 10, .row 7, .row 10, .row 5]),
  (234, 5, [.row 3, .row 4, .row 4, .row 5, .row 4, .row 3, .row 7, .row 9, .row 7, .row 2, .row 1, .row 1, .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf (.splitT 1 .leaf .leaf)) .leaf) (.splitT 2 (.splitS 1 (.splitT 1 .leaf .leaf) (.splitS 1 (.splitT 1 .leaf .leaf) (.splitT 1 .leaf .leaf))) .leaf)), .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 (.splitS 1 .leaf (.splitS 1 .leaf .leaf)) (.splitS 1 .leaf .leaf))), .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 1, .row 2, .row 1, .row 3, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 5, .row 6, .row 8, .row 4, .row 4, .row 3, .row 3, .row 2, .row 1, .row 1, .row 1, .row 1, .row 2, .row 3, .row 5, .row 5, .row 7, .row 10, .row 10, .row 4, .row 2, .row 3, .row 3, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) .leaf), .row 1, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 5, .row 6, .row 8, .row 7, .row 9, .row 8, .row 6, .row 5, .row 6, .row 9, .row 5, .row 3, .row 6, .row 3, .row 2, .row 4, .row 4, .row 2, .row 4, .row 5, .row 6, .row 2, .row 4, .row 6, .row 7, .row 6, .row 6, .row 6, .row 7, .row 7, .row 3, .row 3, .row 4, .row 2, .row 4, .row 3, .row 3, .row 1, .row 3, .row 2, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) (.splitS 1 .leaf .leaf))), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 3, .row 2, .row 3, .row 7, .row 5, .row 6, .row 7, .row 2])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_4 : checkChunk 125 100 chunk_4 = true := by decide

private def chunk_5 : List (ℕ × ℕ × List RowItem) := [
  (239, 5, [.row 3, .row 4, .row 3, .row 6, .row 4, .row 3, .row 6, .row 9, .row 8, .row 4, .row 1, .row 3, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 2, .row 2, .row 2, .row 1, .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf (.splitT 1 .leaf .leaf)) .leaf) (.splitT 2 (.splitS 1 (.splitT 1 .leaf .leaf) (.splitS 1 (.splitT 1 .leaf .leaf) (.splitT 1 .leaf .leaf))) .leaf)), .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 2, .row 4, .row 5, .row 6, .row 6, .row 7, .row 4, .row 5, .row 3, .row 3, .row 4, .row 4, .row 2, .row 4, .row 5, .row 4, .row 3, .row 2, .row 4, .row 5, .row 3, .row 3, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 2, .row 2, .row 3, .row 4, .row 6, .row 6, .row 5, .row 6, .row 8, .row 8, .row 6, .row 5, .row 8, .row 9, .row 9, .row 8, .row 5, .row 3, .row 5, .row 3, .row 2, .row 1, .row 1, .row 1, .row 2, .row 3, .row 3, .row 4, .row 3, .row 6, .row 3, .row 1, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 4, .row 8, .row 4, .row 6, .row 5, .row 6, .row 4, .row 6, .row 2, .row 3, .row 3, .row 2, .row 2, .row 4, .row 4, .row 3, .row 5, .row 1, .row 1, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 2, .row 2, .row 4, .row 1, .row 3, .row 6, .row 7, .row 4, .row 8, .row 4]),
  (244, 5, [.row 4, .row 3, .row 1, .row 6, .row 6, .row 7, .row 9, .row 7, .row 3, .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf (.splitS 1 .leaf .leaf))), .row 1, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 7, .row 9, .row 5, .row 2, .row 4, .row 3, .row 4, .row 3, .row 3, .row 2, .row 6, .row 6, .row 9, .row 5, .row 6, .row 5, .row 1, .row 1, .row 2, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 4, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 3, .row 4, .row 5, .row 8, .row 9, .row 7, .row 6, .row 5, .row 8, .row 10, .row 6, .row 5, .row 6, .row 4, .row 3, .row 3, .row 2, .row 3, .row 1, .row 2, .row 2, .row 1, .row 1, .row 3, .row 4, .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 4, .row 7, .row 9, .row 7, .row 9, .row 5, .row 6, .row 3, .row 2, .row 3, .row 3, .row 2, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) (.splitS 1 .leaf .leaf))), .row 4, .row 1, .row 1, .row 1, .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf .leaf) .leaf) (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 1, .row 2, .row 4, .row 5, .row 8, .row 8, .row 6, .row 3, .row 3]),
  (249, 5, [.row 5, .row 4, .row 5, .row 5, .row 3, .row 5, .row 7, .row 4, .row 8, .row 3, .row 1, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 4, .row 2, .row 1, .row 3, .row 2, .row 1, .row 1, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf (.splitS 1 .leaf (.splitS 1 .leaf .leaf)))), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 3, .row 6, .row 6, .row 5, .row 7, .row 6, .row 6, .row 3, .row 3, .row 2, .row 3, .row 5, .row 7, .row 6, .row 6, .row 7, .row 4, .row 3, .row 3, .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf .leaf) .leaf) (.splitT 2 .leaf .leaf)), .row 4, .row 8, .row 5, .row 3, .row 5, .row 5, .row 6, .row 8, .row 7, .row 7, .row 5, .row 6, .row 4, .row 7, .row 3, .row 7, .row 5, .row 6, .row 4, .row 3, .row 5, .row 3, .row 5, .row 3, .row 5, .row 4, .row 6, .row 4, .row 4, .row 5, .row 8, .row 6, .row 8, .row 9, .row 7, .row 4, .row 1, .row 1, .row 2, .row 2, .row 4, .row 4, .row 2, .row 1, .row 1, .row 2, .row 2, .row 4, .row 2, .row 2, .row 2, .row 1, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 7, .row 8, .row 9, .row 8, .row 3]),
  (254, 5, [.row 6, .row 4, .row 7, .row 3, .row 5, .row 5, .row 4, .row 7, .row 4, .row 3, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 (.splitT 1 .leaf .leaf) .leaf) .leaf) (.splitT 2 (.splitS 1 .leaf (.splitS 1 .leaf .leaf)) (.splitS 1 .leaf .leaf))), .row 2, .row 1, .row 2, .row 1, .row 3, .sub 4 (.splitS 2 (.splitT 2 .leaf (.splitS 1 .leaf .leaf)) (.splitT 2 .leaf (.splitS 1 .leaf .leaf))), .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf .leaf) (.splitS 1 .leaf .leaf)) (.splitT 2 (.splitS 1 .leaf .leaf) (.splitS 1 .leaf .leaf))), .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 1, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 5, .row 4, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 4, .row 4, .row 6, .row 5, .row 3, .row 3, .row 1, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 3, .row 6, .row 5, .row 4, .row 3, .row 5, .row 3, .row 5, .row 3, .row 1, .row 1, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 4, .row 3, .row 2, .row 5, .row 3, .row 7, .row 6, .row 12, .row 10, .row 6, .row 5, .row 7, .row 7, .row 9, .row 8, .row 6, .row 3, .row 3, .row 3, .row 5, .row 3, .row 3, .row 3, .row 6, .row 3, .row 4, .row 3, .row 3, .row 4, .row 4, .row 7, .row 8, .row 7, .row 8, .row 9, .row 6, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 2, .row 4, .row 1, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 1, .row 1, .row 1, .row 2, .row 1, .row 1, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 (.splitT 1 .leaf .leaf) (.splitT 1 .leaf .leaf)) .leaf) (.splitT 2 (.splitS 1 .leaf (.splitS 1 .leaf .leaf)) .leaf)), .row 1, .row 6, .row 6, .row 7, .row 4, .row 7, .row 5]),
  (259, 5, [.row 6, .row 8, .row 5, .row 3, .row 6, .row 6, .row 7, .row 6, .row 3, .row 4, .row 3, .row 4, .row 4, .row 6, .row 4, .row 6, .row 5, .row 9, .row 7, .row 7, .row 6, .row 8, .row 4, .row 3, .row 6, .row 8, .row 6, .row 4, .row 6, .row 4, .row 7, .row 2, .row 4, .row 8, .row 3, .row 6, .row 2, .row 1, .row 4, .row 3, .row 4, .row 6, .row 6, .row 7, .row 8, .row 10, .row 6, .row 6, .row 8, .row 7, .row 6, .row 4, .row 3, .row 5, .row 7, .row 8, .row 6, .row 5, .row 5, .row 6, .row 8, .row 8, .row 9, .row 8, .row 9, .row 6, .row 6, .row 5, .row 3, .row 4, .row 4, .row 3, .row 4, .row 3, .row 8, .row 8, .row 7, .row 6, .row 7])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_5 : checkChunk 150 125 chunk_5 = true := by decide

private def chunk_6 : List (ℕ × ℕ × List RowItem) := [
  (264, 5, [.row 8, .row 6, .row 6, .row 8, .row 6, .row 8, .row 8, .row 5, .row 5, .row 6, .row 9, .row 10, .row 12, .row 9, .row 9, .row 8, .row 10, .row 9, .row 8, .row 8, .row 10, .row 6, .row 5, .row 8, .row 7, .row 5, .row 9, .row 12, .row 8, .row 9, .row 12, .row 10, .row 9, .row 6, .row 7, .row 5, .row 7, .row 8, .row 6, .row 7, .row 6, .row 10, .row 7, .row 10, .row 8, .row 6, .row 10, .row 5, .row 6, .row 6, .row 7, .row 9, .row 9, .row 8, .row 7, .row 6, .row 9]),
  (269, 5, [.row 12, .row 10, .row 9, .row 10, .row 10, .row 10, .row 12, .row 10, .row 10, .row 12, .row 10, .row 12, .row 12, .row 10, .row 9, .row 12, .row 12, .row 10, .row 12, .row 12, .row 10, .row 10, .row 12, .row 10, .row 9, .row 12, .row 12, .row 12, .row 12, .row 12, .row 10, .row 10, .row 10, .row 12, .row 12, .row 10, .row 10, .row 12, .row 10, .row 12, .row 8]),
  (274, 5, [.row 8, .row 7, .row 8, .row 8, .row 10, .row 7, .row 6, .row 4, .row 3, .row 6, .row 4, .row 4, .row 7, .row 10, .row 8, .row 6, .row 8, .row 1, .row 4, .row 4, .row 4, .row 3, .row 6, .row 6, .row 7, .row 7, .row 10, .row 8, .row 9, .row 4, .row 8, .row 4, .row 7, .row 7, .row 7, .row 6, .row 10, .row 5, .row 7, .row 6, .row 10, .row 8, .row 6, .row 9, .row 9, .row 9, .row 6, .row 6, .row 10, .row 7, .row 7, .row 8, .row 9, .row 10, .row 8, .row 6, .row 5, .row 8, .row 5, .row 10, .row 6, .row 7, .row 7, .row 9, .row 4]),
  (279, 5, [.row 5, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 (.splitS 1 .leaf .leaf) .leaf)), .row 4, .row 2, .row 3, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 4, .row 4, .row 6, .row 5, .row 3, .row 5, .row 3, .row 6, .row 6, .row 5, .row 7, .row 7, .row 3, .row 7, .row 4, .row 2, .row 6, .row 3, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 1, .row 3, .row 1, .row 1, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 4, .row 5, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 6, .row 9, .row 9, .row 10, .row 5, .row 7, .row 3, .row 4, .row 3, .row 5, .row 4, .row 7, .row 5, .row 4, .row 5, .row 2, .row 7, .row 6, .row 10, .row 8, .row 6, .row 8, .row 9, .row 10, .row 10, .row 6, .row 3, .row 7, .row 2, .row 3, .row 3, .row 2, .row 2, .row 2, .row 2, .row 4, .row 2, .row 3, .row 2, .row 3, .row 5, .row 7, .row 6, .row 7, .row 5, .row 2, .row 2, .row 3, .row 4, .row 4, .row 5, .row 6, .row 10, .row 10, .row 5, .row 1, .row 1, .row 2, .row 1]),
  (284, 5, [.row 3, .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 4, .row 4, .row 4, .row 4, .row 3, .row 2, .row 4, .row 6, .row 4, .row 4, .row 3, .row 4, .row 4, .row 1, .row 4, .row 4, .row 4, .row 4, .row 6, .row 5, .row 7, .row 9, .row 4, .row 7, .row 3, .row 3, .row 2, .row 1, .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 4, .row 4, .row 6, .row 2, .row 3, .sub 4 (.splitS 2 .leaf .leaf), .row 8, .row 8, .row 7, .row 8, .row 4, .row 7, .row 4, .row 5, .row 6, .row 4, .row 6, .row 3, .row 3, .row 4, .row 4, .row 4, .row 3, .row 7, .row 6, .row 6, .row 7, .row 5, .row 4, .row 5, .row 4, .row 6, .row 7, .row 7, .row 5, .row 5, .row 5, .row 6, .row 2, .row 7, .row 6, .row 4, .row 3, .row 1, .row 1, .row 2, .row 2, .row 6, .row 3, .row 5, .row 5, .row 3, .row 5, .row 5, .row 6, .row 2, .row 3, .row 3, .row 5, .row 6, .row 5, .row 5, .row 6, .row 5, .row 4, .row 2, .row 2, .row 2, .row 1])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_6 : checkChunk 175 150 chunk_6 = true := by decide

private def chunk_7 : List (ℕ × ℕ × List RowItem) := [
  (289, 5, [.row 2, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 5, .row 2, .row 1, .row 4, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 3, .row 4, .row 7, .row 10, .row 6, .row 5, .row 6, .row 3, .row 4, .row 9, .row 9, .row 10, .row 7, .row 4, .row 3, .row 2, .row 1, .row 2, .row 2, .row 4, .row 1, .row 2, .row 5, .row 6, .row 6, .row 4, .row 8, .row 10, .row 8, .row 8, .row 8, .row 6, .row 6, .row 6, .row 3, .row 5, .row 5, .row 6, .row 5, .row 9, .row 4, .row 7, .row 8, .row 7, .row 4, .row 6, .row 10, .row 8, .row 8, .row 6, .row 3, .row 6, .row 5, .row 4, .row 3, .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 2, .row 1, .row 1, .row 3, .row 3, .row 8, .row 8, .row 9, .row 6, .row 7, .row 4, .row 3, .row 7, .row 7, .row 9, .row 7, .row 7, .row 4, .row 2]),
  (294, 5, [.row 3, .row 4, .row 4, .row 4, .row 5, .row 3, .row 4, .row 3, .row 4, .row 9, .row 7, .row 6, .row 3, .row 5, .row 6, .row 3, .row 4, .row 8, .row 8, .row 5, .row 8, .row 5, .row 4, .row 3, .row 3, .row 1, .row 2, .row 5, .row 5, .row 7, .row 4, .row 5, .row 5, .row 8, .row 7, .row 5, .row 6, .row 5, .row 7, .row 5, .row 5, .row 7, .row 4, .row 7, .row 6, .row 4, .row 5, .row 8, .row 6, .row 8, .row 8, .row 6, .row 5, .row 8, .row 6, .row 7, .row 10, .row 7, .row 5, .row 6, .row 6, .row 5, .row 4, .row 4, .row 4, .row 3, .row 3, .row 9, .row 5, .row 4, .row 6, .row 6, .row 6, .row 3, .row 4, .row 2, .row 5, .row 6, .row 5, .row 8, .row 5, .row 7, .row 4, .row 2, .row 1]),
  (299, 5, [.row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 3, .row 3, .row 4, .row 5, .row 7, .row 5, .row 8, .row 10, .row 8, .row 10, .row 4, .row 7, .row 9, .row 6, .row 9, .row 7, .row 3, .row 4, .row 2, .sub 4 (.splitS 2 .leaf (.splitT 2 .leaf .leaf)), .row 2, .row 2, .row 2, .row 1, .row 2, .row 3, .row 4, .row 2, .row 8, .row 6, .row 9, .row 8, .row 8, .row 8, .row 7, .row 6, .row 6, .row 7, .row 5, .row 6, .row 3, .row 4, .row 5, .row 4, .row 5, .row 10, .row 7, .row 8, .row 4, .row 9, .row 10, .row 10, .row 9, .row 6, .row 4, .row 2, .row 4, .row 3, .row 4, .row 2, .row 2, .row 6, .row 2, .row 2, .row 1, .row 3, .row 7, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 5, .row 6, .row 7, .row 6, .row 3, .row 3, .row 2, .row 4, .row 6, .row 3, .row 7, .row 5, .row 7, .row 5, .row 4, .row 2]),
  (304, 5, [.row 7, .row 6, .row 7, .row 8, .row 5, .row 9, .row 9, .row 7, .row 7, .row 6, .row 6, .row 8, .row 9, .row 10, .row 9, .row 9, .row 10, .row 6, .row 8, .row 9, .row 9, .row 10, .row 10, .row 9, .row 6, .row 7, .row 9, .row 7, .row 4, .row 7, .row 8, .row 8, .row 9, .row 7, .row 7, .row 5, .row 6, .row 4, .row 10, .row 9, .row 8, .row 9, .row 7, .row 4, .row 3, .row 4, .row 4, .row 4, .row 3, .row 3, .row 12, .row 6, .row 6, .row 8, .row 6, .row 5, .row 2, .row 4, .row 5, .row 3, .row 7, .row 6, .row 7, .row 8, .row 3]),
  (309, 5, [.row 8, .row 8, .row 10, .row 10, .row 12, .row 9, .row 7, .row 9, .row 10, .row 10, .row 9, .row 9, .row 8, .row 6, .row 10, .row 10, .row 10, .row 10, .row 9, .row 9, .row 6, .row 8, .row 8, .row 10, .row 9, .row 12, .row 10, .row 7, .row 9, .row 9, .row 6, .row 10, .row 9, .row 7, .row 6, .row 8, .row 9, .row 12, .row 7, .row 9, .row 12, .row 9, .row 9, .row 9, .row 8, .row 10, .row 10, .row 10, .row 10, .row 2])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_7 : checkChunk 200 175 chunk_7 = true := by decide

private def chunk_8 : List (ℕ × ℕ × List RowItem) := [
  (314, 5, [.row 10, .row 10, .row 9, .row 9, .row 10, .row 9, .row 10, .row 10, .row 12, .row 10, .row 10, .row 10, .row 12, .row 9, .row 12, .row 10, .row 9, .row 6, .row 7, .row 9, .row 8, .row 9, .row 10, .row 9, .row 10, .row 10, .row 12, .row 12, .row 10, .row 8, .row 6, .row 6, .row 12, .row 10, .row 10, .row 12, .row 12, .row 10, .row 10, .row 10, .row 9, .row 12, .row 10, .row 9, .row 8, .row 6]),
  (319, 5, [.row 9, .row 6, .row 7, .row 8, .row 9, .row 10, .row 10, .row 7, .row 7, .row 7, .row 8, .row 9, .row 10, .row 10, .row 9, .row 9, .row 9, .row 7, .row 8, .row 9, .row 7, .row 8, .row 4, .row 9, .row 8, .row 10, .row 7, .row 6, .row 9, .row 9, .row 8, .row 9, .row 4, .row 9, .row 5, .row 3, .row 3, .row 7, .row 3, .row 2, .row 8, .row 5, .row 8, .row 5, .row 4, .row 4, .row 4, .row 2, .row 1, .row 2, .row 4, .row 7, .row 9, .row 9, .row 8, .row 7, .row 5, .row 5, .row 4, .row 3, .row 6, .row 6, .row 8, .row 8, .row 9, .row 4]),
  (324, 5, [.row 8, .row 7, .row 6, .row 7, .row 10, .row 4, .row 8, .row 9, .row 4, .row 4, .row 3, .row 4, .row 3, .row 5, .row 6, .row 5, .row 5, .row 8, .row 8, .row 8, .row 10, .row 9, .row 5, .row 8, .row 5, .row 3, .row 3, .row 5, .row 3, .row 2, .row 3, .row 6, .row 4, .row 7, .row 7, .row 10, .row 8, .row 4, .row 5, .row 5, .row 8, .row 10, .row 10, .row 4, .row 3, .row 6, .row 5, .row 4, .row 2, .row 1, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 2, .row 3, .row 3, .row 5, .row 6, .row 5, .row 5, .row 4, .row 1, .row 1, .row 4, .row 4, .row 1, .row 2, .row 3, .row 3, .row 3, .row 2, .row 3, .row 5, .row 7, .row 2, .row 4, .sub 4 (.splitS 2 .leaf .leaf), .row 7, .row 2, .sub 4 (.splitS 2 (.splitT 2 .leaf .leaf) (.splitT 2 .leaf .leaf)), .row 1, .row 3, .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .sub 4 (.splitS 2 .leaf .leaf), .row 1, .row 2, .row 2, .row 2, .sub 4 (.splitS 2 .leaf .leaf), .row 3, .row 4, .row 6, .row 7, .row 6]),
  (329, 5, [.row 6, .row 5, .row 9, .row 5, .row 12, .row 10, .row 5, .row 7, .row 5, .row 2, .row 3, .row 3, .row 5, .row 5, .row 6, .row 5, .row 5, .row 6, .row 8, .row 7, .row 5, .row 7, .row 5, .row 7, .row 4, .row 5, .row 7, .row 6, .row 5, .row 2, .row 1, .row 2, .row 4, .row 4, .row 2, .row 5, .row 6, .row 6, .row 8, .row 9, .row 4, .row 6, .row 5, .row 8, .row 8, .row 8, .row 5, .row 5, .row 6, .row 3, .row 7, .row 3, .row 4, .row 2, .row 2, .row 1, .row 1, .row 1, .row 4, .row 6, .row 4, .row 5, .row 6, .row 7, .row 5, .row 3, .row 4, .row 3, .row 7, .row 7, .row 8, .row 4, .row 4, .row 5, .row 5, .row 2, .row 1, .row 1, .sub 4 (.splitS 2 (.splitT 2 (.splitS 1 .leaf .leaf) .leaf) (.splitT 2 .leaf .leaf)), .row 2, .row 2, .row 1, .row 2, .row 3, .row 5, .row 6, .row 5, .row 6, .row 9, .row 8, .row 1]),
  (334, 2, [.row 10, .row 10, .row 8, .row 12, .row 12, .row 10, .row 9, .row 8, .row 10, .row 10, .row 8, .row 10, .row 12, .row 10, .row 12, .row 10, .row 10, .row 7, .row 6, .row 10, .row 12, .row 12, .row 7, .row 12, .row 12, .row 10, .row 9, .row 12, .row 12, .row 5, .row 6, .row 12, .row 12, .row 9, .row 8, .row 10, .row 12, .row 12, .row 8, .row 8, .row 8, .row 9, .row 12, .row 12, .row 8])
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
private theorem ok_chunk_8 : checkChunk 222 200 chunk_8 = true := by decide

private theorem half_all : ∀ k < 222, ∀ t : ZMod 443, Goal443 ((114 + k : ℕ) : ZMod 443) t := by
  intro k hk t
  by_cases h0 : k < 25
  · exact checkChunk_sound 25 chunk_0 0 ok_chunk_0 k (by omega) h0 t
  by_cases h1 : k < 50
  · exact checkChunk_sound 50 chunk_1 25 ok_chunk_1 k (by omega) h1 t
  by_cases h2 : k < 75
  · exact checkChunk_sound 75 chunk_2 50 ok_chunk_2 k (by omega) h2 t
  by_cases h3 : k < 100
  · exact checkChunk_sound 100 chunk_3 75 ok_chunk_3 k (by omega) h3 t
  by_cases h4 : k < 125
  · exact checkChunk_sound 125 chunk_4 100 ok_chunk_4 k (by omega) h4 t
  by_cases h5 : k < 150
  · exact checkChunk_sound 150 chunk_5 125 ok_chunk_5 k (by omega) h5 t
  by_cases h6 : k < 175
  · exact checkChunk_sound 175 chunk_6 150 ok_chunk_6 k (by omega) h6 t
  by_cases h7 : k < 200
  · exact checkChunk_sound 200 chunk_7 175 ok_chunk_7 k (by omega) h7 t
  exact checkChunk_sound 222 chunk_8 200 ok_chunk_8 k (by omega) hk t

end Grid443Cert

theorem Conjectures.LonelyRunner.Grid443ThirteenBlockCertificate : (by
  classical
  exact
    let S : ZMod 443 → ZMod 443 → Finset (ZMod 443) := fun d v =>
      Finset.univ.filter (fun x => (d * x - v).val < 43)
    let U := fun s t => S 1 0 ∪ S 133 s ∪ S 165 t
    let B : Fin 13 → Finset (ZMod 443) :=
      ![{161,121},{154,135},{200,43},{20,40},{21,42},{91,182},
        {68},{69},{116},{173},{196},{202},{205}]
    ∀ s t : ZMod 443, ∃ w : Fin 13 → ℕ,
      (∀ j, ∀ d ∈ B j, ∀ v : ZMod 443, w j ≤ (U s t ∩ S d v).card) ∧
      76 + (∑ j, (8 - w j)) ≤ (129 - (U s t).card) + 72) := by
  exact Grid443Cert.main_of_half Grid443Cert.half_all
