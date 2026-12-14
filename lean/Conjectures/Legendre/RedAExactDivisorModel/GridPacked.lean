import Conjectures.Legendre.RichertWeightFloor.GridPacked
import Conjectures.Legendre.RichertWeightFloor.GridSlope
import Conjectures.Legendre.RichertWeightFloor.ProfileInit

section PartGridBase

section GridLayoutPart

namespace LegendreFloor.RedGrid

export LegendreFloor.Grid (S Q top cap jump step halfStep scale avg upEnd loEnd init passes)
def T : ℕ := 10^10
def K : ℕ := 2400
def M : ℕ := 300
def H : ℕ := 1200
def J : ℕ := 240
def N : ℕ := H + M*J

abbrev Vec := ℕ → ℕ

def slot (i j : ℕ) : ℕ := i + j*M
def row (d : ℕ) : ℕ := (d / M) - 3
def col (d : ℕ) : ℕ := d - row d * M
def inside (i j : ℕ) : Prop := i < H ∧ j ≤ J ∧ (j = 0 ∨ 3*M ≤ i)

def startVal (i j : ℕ) : ℕ :=
  init K (Sieve.readyCell K i j 5) (Sieve.readyCell K i j 12)

def first (d : ℕ) : ℕ := startVal (col d) (row d)

def leftVal (k : ℕ) (X Y : Vec) (d : ℕ) : ℕ :=
  if col d + k < H then
    avg k (X (d+(k-1))) (X (d+k)) (Y (d+(k-1))) (Y (d+k))
  else top K

def rightVal (k : ℕ) (X Y : Vec) (d : ℕ) : ℕ :=
  let q := (k-1)/2
  let x := d + q*M
  let y := d + (q+1)*M
  if 3*M ≤ d ∧ y < N then
    if d < H then avg k (X y) (X y) (Y y) (Y y)
    else avg k (X x) (X y) (Y x) (Y y)
  else top K

def slopeVal (c k : ℕ) (X Y : Vec) (d : ℕ) : ℕ :=
  min c (min (leftVal k X Y d) (rightVal k X Y d))

def slopes (k : ℕ) (U L : Vec) : ℕ → Vec × Vec
  | 0 => (fun _ => cap K (k-1), fun _ => top K)
  | r+1 =>
    let Z := slopes k U L r
    (slopeVal (cap K (k-1)) k L Z.2, slopeVal (top K) k U Z.1)

def advance (k : ℕ) (U L : Vec) : Vec × Vec :=
  let Z := slopes k U L (passes k)
  (fun d => upEnd K k (U d) (Z.1 d), fun d => loEnd K k (L d) (Z.2 d))

def run : ℕ → Vec × Vec
  | 0 => (first,first)
  | r+1 =>
    let A := run r
    advance (r+3) A.1 A.2

end LegendreFloor.RedGrid

end GridLayoutPart

section GridIndexPart

namespace LegendreFloor.RedGrid

theorem inside.slot_lt {i j : ℕ} (h : inside i j) : slot i j < N := by
  simp only [inside, slot, N, H, M, J] at *
  omega

theorem inside.row_slot {i j : ℕ} (h : inside i j) : row (slot i j) = j := by
  simp only [inside, row, slot, H, M, J] at *
  omega

theorem inside.col_slot {i j : ℕ} (h : inside i j) : col (slot i j) = i := by
  rw [col, h.row_slot, slot]
  omega

theorem inside_at {d : ℕ} (hd : d < N) : inside (col d) (row d) := by
  simp only [inside, col, row, N, H, M, J] at *
  omega

theorem slot_col_row {d : ℕ} : slot (col d) (row d) = d := by
  simp only [slot, col, row, M]
  omega

theorem inside.left_neighbors {i j k : ℕ} (h : inside i j) (hk : i + k < H) :
    inside (i + (k - 1)) j ∧ inside (i + k) j := by
  simp only [inside, H, M, J] at *
  omega

theorem inside.right_neighbors {i j k : ℕ} (h : inside i j)
    (hd : 3 * M ≤ slot i j ∧ slot i j + ((k - 1) / 2 + 1) * M < N) :
    inside i (j + (k - 1) / 2) ∧ inside i (j + ((k - 1) / 2 + 1)) := by
  simp only [inside, slot, N, H, M, J] at *
  omega

theorem slot_add_col (i j k : ℕ) : slot (i + k) j = slot i j + k := by
  unfold slot
  omega

theorem slot_add_row (i j k : ℕ) : slot i (j + k) = slot i j + k * M := by
  simp only [slot, M]
  omega

theorem leftVal_indices_lt {d k : ℕ} (hd : d < N) (hk : col d + k < H) :
    d + (k - 1) < N ∧ d + k < N := by
  have h := (inside_at hd).left_neighbors hk
  simpa only [slot_add_col, slot_col_row] using And.intro h.1.slot_lt h.2.slot_lt

theorem rightVal_indices_lt {d k : ℕ} (h : 3 * M ≤ d ∧ d + ((k - 1) / 2 + 1) * M < N) :
    d + (k - 1) / 2 * M < N ∧ d + ((k - 1) / 2 + 1) * M < N := by
  simp only [M] at *
  omega

theorem leftVal_congr {X Y X' Y' : Vec} {d : ℕ} (hd : d < N) (k : ℕ)
    (hX : ∀ e < N, X e = X' e) (hY : ∀ e < N, Y e = Y' e) :
    leftVal k X Y d = leftVal k X' Y' d := by
  unfold leftVal
  by_cases hk : col d + k < H
  · obtain ⟨hl, hr⟩ := leftVal_indices_lt hd hk
    simp only [ite_eq_left hk, hX _ hl, hX _ hr, hY _ hl, hY _ hr]
  · simp only [ite_eq_right hk]

theorem rightVal_congr {X Y X' Y' : Vec} (d k : ℕ)
    (hX : ∀ e < N, X e = X' e) (hY : ∀ e < N, Y e = Y' e) :
    rightVal k X Y d = rightVal k X' Y' d := by
  unfold rightVal
  dsimp only
  by_cases hk : 3 * M ≤ d ∧ d + ((k - 1) / 2 + 1) * M < N
  · obtain ⟨hl, hr⟩ := rightVal_indices_lt hk
    simp only [ite_eq_left hk, hX _ hl, hX _ hr, hY _ hl, hY _ hr]
  · simp only [ite_eq_right hk]

end LegendreFloor.RedGrid

end GridIndexPart

section GridLocalPart

open Set

namespace LegendreFloor.RedGrid

open Sieve

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}

theorem left_cells {d k : ℕ} (hd : d < N) (h : AtCell K (col d) (row d) P)
    (hk : 3 ≤ k) (hv : col d+k < H) {t : ℝ}
    (ht : t ∈ Icc (((k-1:ℕ):ℝ)/K) ((k:ℝ)/K)) :
    let Q := addPrime P t
    AtCell K (col (d+(k-1))) (row (d+(k-1))) Q ∨
      AtCell K (col (d+k)) (row (d+k)) Q := by
  have hinside := (inside_at hd).left_neighbors hv
  have hl : col d+k-1 = col d+(k-1) := by omega
  have hslot0 : slot (col d+(k-1)) (row d) = d+(k-1) := by rw [slot_add_col,slot_col_row]
  have hslot1 : slot (col d+k) (row d) = d+k := by rw [slot_add_col,slot_col_row]
  rcases h.left (by decide : 0 < K) hk ht with h0 | h1
  · left
    rw [← hslot0,hinside.1.col_slot,hinside.1.row_slot]
    simpa only [hl] using h0
  · right
    rw [← hslot1,hinside.2.col_slot,hinside.2.row_slot]
    exact h1

theorem right_cells {d k : ℕ} (hd : d < N) (h : AtCell K (col d) (row d) P)
    (hk : 3 ≤ k) (hv : 3*M ≤ d ∧ d+((k-1)/2+1)*M < N) {t : ℝ}
    (ht : t ∈ Icc (((k-1:ℕ):ℝ)/K) ((k:ℝ)/K)) :
    let Q := addPrime P t
    let q := (k-1)/2
    let x := if d < H then d+(q+1)*M else d+q*M
    let y := d+(q+1)*M
    AtCell K (col x) (row x) Q ∨ AtCell K (col y) (row y) Q := by
  let q := (k-1)/2
  let x := if d < H then d+(q+1)*M else d+q*M
  let y := d+(q+1)*M
  change AtCell K (col x) (row x) (addPrime P t) ∨ AtCell K (col y) (row y) (addPrime P t)
  have hinside := (inside_at hd).right_neighbors (by simpa only [slot_col_row] using hv)
  have hslot0 : slot (col d) (row d+q) = d+q*M := by rw [slot_add_row,slot_col_row]
  have hslot1 : slot (col d) (row d+(q+1)) = y := by rw [slot_add_row,slot_col_row]
  have hR := h.right (by decide : 0 < K) hk ht
  have second (h1 : AtCell K (col d) (row d+(q+1)) (addPrime P t)) :
      AtCell K (col y) (row y) (addPrime P t) := by
    rwa [← hslot1,hinside.2.col_slot,hinside.2.row_slot]
  by_cases hzero : d < H
  · right
    have hz : row d = 0 := by simp only [row,H,M] at *; omega
    exact second (by simpa only [hz,zero_add] using hR.1 hz)
  · have hz : 0 < row d := by simp only [row,H,M] at *; omega
    rcases hR.2 hz with h0 | h1
    · left
      have hx : x = d+q*M := by simp [x,hzero]
      rwa [hx,← hslot0,hinside.1.col_slot,hinside.1.row_slot]
    · right
      exact second (by simpa only [← Nat.add_assoc] using h1)

end
end LegendreFloor.RedGrid

end GridLocalPart

end PartGridBase

section PartGridPacked

section GridSeedPart

namespace LegendreFloor.RedGrid

open Pack

private def seedBlock : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 0 then 0 else first a
  | depth+1, a, n =>
    if n ≤ 1 then
      if n = 0 then 0 else first a
    else
      let k := n / 2
      glue 65 k (seedBlock depth a k) (seedBlock depth (a+k) (n-k))

def seed : ℕ := seedBlock 17 0 N

theorem first_le_top (d : ℕ) : first d ≤ top K := by
  unfold first startVal init
  split
  · decide
  · split
    · decide
    · exact le_rfl

private theorem holds_seedLeaf (a n : ℕ) (hn : n ≤ 1) :
    Holds 65 n (if n = 0 then 0 else first a) (fun i => first (a+i)) := by
  have hword : first a < 2^65 := (first_le_top a).trans_lt (by decide)
  interval_cases n
  · simp [Holds]
  · simpa [Holds] using hword

private theorem holds_seedBlock (depth a n : ℕ) (hn : n ≤ 2^depth) :
    Holds 65 n (seedBlock depth a n) (fun i => first (a+i)) := by
  induction depth generalizing a n with
  | zero =>
    simpa only [seedBlock] using holds_seedLeaf a n (by simpa using hn)
  | succ depth ih =>
    rw [seedBlock]
    split
    next hsmall => exact holds_seedLeaf a n hsmall
    next =>
      let k := n / 2
      have hk₀ : k ≤ n := Nat.div_le_self _ _
      have hn' : n ≤ 2^depth * 2 := by simpa only [pow_succ] using hn
      have hk : k ≤ 2^depth := by dsimp [k]; omega
      have hl : n-k ≤ 2^depth := by dsimp [k]; omega
      have hg := (ih a k hk).glue (ih (a+k) (n-k) hl)
      have hh := hg.congr (g := fun i => first (a+i)) (by
        intro i hi
        split
        · rfl
        · congr 1
          omega)
      simpa only [Nat.add_sub_of_le hk₀] using hh

theorem holds_seed : Holds 65 N seed first := by
  simpa only [seed, zero_add] using holds_seedBlock 17 0 N (by decide)

end LegendreFloor.RedGrid

end GridSeedPart

section GridPackedPart

namespace LegendreFloor.RedGrid

open Pack

def br (x : ℕ) : ℕ := x * ones 65 N

def vmul (p x : ℕ) : ℕ :=
  (((p*x) >>> 25) &&& br ((1 <<< 40)-1)) + ones 65 N

def vmin (x y : ℕ) : ℕ := pmin 65 41 N x y
def vmax (x y : ℕ) : ℕ := pmax 65 41 N x y

def maskLo (n : ℕ) : ℕ := (1 <<< (65*n))-1

def leftBits (k : ℕ) : ℕ :=
  glue 65 H (maskLo (H-k)) (maskLo (M-k) * ones (65*M) J)

def rightBits (k : ℕ) : ℕ :=
  (maskLo (N - (3*M + ((k-1)/2+1)*M))) <<< (65*(3*M))

def chooseBits (m x y : ℕ) : ℕ :=
  x ||| ((m ^^^ maskLo N) &&& y)

def leftMax (k x : ℕ) : ℕ :=
  vmax (x >>> (65*(k-1))) (x >>> (65*k))

def rightMax (k x : ℕ) : ℕ :=
  let z := (k-1)/2
  let x₁ := x >>> (65*(z*M))
  let x₂ := x >>> (65*((z+1)*M))
  vmax ((maskLo H ^^^ maskLo N) &&& x₁) x₂

def vSlope (c k x p : ℕ) : ℕ :=
  let l := leftMax k x + vmul (halfStep k) (leftMax k p)
  let r := rightMax k x + vmul (halfStep k) (rightMax k p)
  vmin (br c) (vmin (chooseBits (leftBits k) l (br (top K)))
    (chooseBits (rightBits k) r (br (top K))))

def vFirstSlope (k u : ℕ) : ℕ :=
  let a := br (scale (halfStep k) (cap K (k - 1)))
  let left := chooseBits (leftBits k) (leftMax k u + a) (br (top K))
  let right := chooseBits (rightBits k) (rightMax k u + a) (br (top K))
  vmin (br (top K)) (vmin left right)

def vSlopes (k u l : ℕ) : ℕ → ℕ × ℕ
  | 0 => (br (cap K (k-1)), br (top K))
  | r+1 =>
    let z := vSlopes k u l r
    if r % 2 = 0 then
      (z.1, if r = 0 then vFirstSlope k u else vSlope (top K) k u z.1)
    else
      (vSlope (cap K (k-1)) k l z.2,z.2)

def vAdvance (k u l : ℕ) : ℕ × ℕ :=
  let z := vSlopes k u l (passes k)
  (vmin (br (top K)) (u + vmin (br (jump K k)) (vmul (step k) z.1)),
   vmin (br (cap K k)) (l + vmul (step k) z.2))

def vRun (seed : ℕ) : ℕ → ℕ × ℕ
  | 0 => (seed,seed)
  | r+1 =>
    let z := vRun seed r
    vAdvance (r+3) z.1 z.2

end LegendreFloor.RedGrid

end GridPackedPart

end PartGridPacked

section PartGridLate

namespace LegendreFloor.RedGrid

def lateLeft (k : ℕ) (X P : Vec) (i : ℕ) : ℕ :=
  if i+k < H then
    avg k (X (i+(k-1))) (X (i+k)) (P (i+(k-1))) (P (i+k))
  else top K

def lateFixed (k : ℕ) (U : Vec) (i : ℕ) : ℕ :=
  if 3*M ≤ i ∧ (k+1)/2 ≤ J then
    min (top K) (U (i+((k+1)/2)*M) + (8*S-S*K/k))
  else top K

def lateSlopeUp (k : ℕ) (L P : Vec) (i : ℕ) : ℕ :=
  min (cap K (k-1)) (lateLeft k L P i)

def lateSlopeLo (k : ℕ) (U P F : Vec) (i : ℕ) : ℕ :=
  min (lateFixed k F i) (lateLeft k U P i)

def lateSlopes (k : ℕ) (U L F : Vec) : ℕ → Vec × Vec
  | 0 => (fun _ => cap K (k-1), fun _ => top K)
  | r+1 =>
    let Z := lateSlopes k U L F r
    (lateSlopeUp k L Z.2, lateSlopeLo k U Z.1 F)

def lateAdvance (k : ℕ) (U L F : Vec) : Vec × Vec :=
  let Z := lateSlopes k U L F (passes k)
  (fun i => upEnd K k (U i) (Z.1 i), fun i => loEnd K k (L i) (Z.2 i))

def lateRun (F G : Vec) : ℕ → Vec × Vec
  | 0 => (F,G)
  | r+1 =>
    let Z := lateRun F G r
    lateAdvance (M+r+1) Z.1 Z.2 F

def lateLast (F G : Vec) : Vec × Vec :=
  let Z := lateRun F G (K/5-M)
  let k := K/5+1
  (Z.2,(lateSlopes k Z.1 Z.2 F (passes k)).2)

def lateVal (L P : Vec) (i : ℕ) : ℕ :=
  if P i < top K then L i + P i / 2000 + 1 else cap K (K/5)

end LegendreFloor.RedGrid

end PartGridLate

section PartGridLatePackWords

namespace LegendreFloor.RedGrid

open Pack

/-- Broadcast a single word to a packed vector of length `n`. -/
def lateBr (n x : ℕ) : ℕ := x * ones 65 n

def lateVmul (n p x : ℕ) : ℕ :=
  (((p * x) >>> 25) &&& lateBr n ((1 <<< 40) - 1)) + ones 65 n

def lateVmin (n x y : ℕ) : ℕ := pmin 65 41 n x y

def lateVmax (n x y : ℕ) : ℕ := pmax 65 41 n x y

def lateMaskLo (n : ℕ) : ℕ := (1 <<< (65 * n)) - 1

def lateChoose (n m x y : ℕ) : ℕ :=
  (m &&& x) ||| ((m ^^^ lateMaskLo n) &&& y)

theorem holds_lateBr {n a : ℕ} (ha : a < 2^65) :
    Holds 65 n (lateBr n a) (fun _ => a) := by
  exact ((holds_ones (by decide : 0 < 65) n).const_mul a
    (fun _ _ => by simpa only [mul_one] using ha)).congr (fun _ _ => Nat.mul_one _)

theorem holds_lateVmin {n x y : ℕ} {f g : ℕ → ℕ} (hx : Holds 65 n x f) (hy : Holds 65 n y g)
    (hf : ∀ i < n, f i < 2^41) (hg : ∀ i < n, g i < 2^41) :
    Holds 65 n (lateVmin n x y) (fun i => min (f i) (g i)) :=
  hx.pmin hy (by decide : 0 < 41) (by decide) hf hg

theorem holds_lateVmax {n x y : ℕ} {f g : ℕ → ℕ} (hx : Holds 65 n x f) (hy : Holds 65 n y g)
    (hf : ∀ i < n, f i < 2^41) (hg : ∀ i < n, g i < 2^41) :
    Holds 65 n (lateVmax n x y) (fun i => max (f i) (g i)) :=
  hx.pmax hy (by decide : 0 < 41) (by decide) hf hg

theorem holds_lateVmul {n p x : ℕ} {f : ℕ → ℕ} (hx : Holds 65 n x f) (hp : p < 2^25)
    (hf : ∀ i < n, f i < 2^40) :
    Holds 65 n (lateVmul n p x) (fun i => (p * f i) / 2^25 + 1) := by
  have hprod (i : ℕ) (hi : i < n) : p * f i < 2^65 :=
    (Nat.mul_le_mul_left _ (hf i hi).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hp (by decide))
  have hm := hx.const_mul p hprod
  have hh := hm.shr (by decide) (by decide : 25 ≤ 65)
  have h (i : ℕ) (hi : i < n) : ((p * f i) >>> 25) + 1 < 2^65 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hdiv : (p * f i) / 2^25 < 2^40 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (hprod i hi)
    exact (Nat.succ_le_of_lt hdiv).trans_lt (by decide)
  exact (hh.add (holds_ones (by decide : 0 < 65) n) h).congr
    (fun i _ => by rw [Nat.shiftRight_eq_div_pow])

theorem holds_lateMaskLo {a n : ℕ} (ha : a ≤ n) :
    Holds 65 n (lateMaskLo a) (fun i => if i < a then 2 ^ 65 - 1 else 0) := by
  apply of_digits
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.mul_le_mul_left 65 ha)
    simp only [lateMaskLo, Nat.shiftLeft_eq, one_mul]
    have hp := Nat.two_pow_pos (65 * a)
    omega
  · intro i _
    apply Nat.eq_of_testBit_eq
    intro j
    change (((lateMaskLo a) >>> (65 * i)) % (2 ^ 65)).testBit j =
      (if i < a then 2 ^ 65 - 1 else 0).testBit j
    simp only [lateMaskLo, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < a
    · rw [ite_eq_left hi, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 65
      · have hbit : 65 * i + j < 65 * a := by omega
        simp [hj, hbit]
      · simp [hj]
    · rw [ite_eq_right hi, Nat.zero_testBit]
      have hbit : ¬65 * i + j < 65 * a := by omega
      simp [hbit]

theorem holds_lateChoose {n m x y : ℕ} {f g : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hm : Holds 65 n m (fun i => if P i then 2 ^ 65 - 1 else 0))
    (hx : Holds 65 n x f) (hy : Holds 65 n y g) :
    Holds 65 n (lateChoose n m x y) (fun i => if P i then f i else g i) := by
  apply ((hm.band hx).bor ((hm.bxor (holds_lateMaskLo le_rfl)).band hy)).congr
  intro i hi
  by_cases hp : P i
  · simp only [hp, hi, ite_eq_left, Nat.xor_self, Nat.zero_and, Nat.or_zero]
    rw [Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hx.1 i hi)]
  · rw [ite_eq_right hp, ite_eq_left hi, ite_eq_right hp, Nat.zero_and, Nat.zero_xor, Nat.zero_or,
      Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hy.1 i hi)]

end LegendreFloor.RedGrid

end PartGridLatePackWords

section PartGridLatePackSide

namespace LegendreFloor.RedGrid

open Pack

theorem late_top_fit : top K < (2 : ℕ) ^ 40 := by decide

theorem late_two_top_fit : top K + top K < (2 : ℕ) ^ 41 := by decide

theorem late_cap_fit (k : ℕ) : cap K k ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S * K + 1 ≤ top K by decide)

theorem late_jump_fit (k : ℕ) : jump K k ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S * K + 1 ≤ top K by decide)

theorem late_scale_le {p x : ℕ} (hp : p < Q) (hx : x ≤ top K) : scale p x ≤ top K := by
  unfold scale
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (show 0 < Q by decide), Nat.mul_comm (top K)]
  exact (Nat.mul_le_mul_left p hx).trans_lt
    (Nat.mul_lt_mul_of_pos_right hp (show 0 < top K by decide))

theorem late_step_lt {k : ℕ} (hk : 3 ≤ k) : step k < Q := by
  let i := k - 1
  have hi : 2 ≤ i := by dsimp [i]; omega
  have hd : 0 < 6 * i * (i+1) * (2*i+1) := by
    have : 0 < i := by omega
    positivity
  have h : Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) < Q-1 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj]
    norm_num [LegendreFloor.Grid.Q]
    ring_nf
    omega
  change Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) + 1 < Q
  exact (Nat.succ_lt_succ h).trans_le (show Q - 1 + 1 ≤ Q by decide)

theorem late_halfStep_lt {k : ℕ} (hk : 3 ≤ k) : halfStep k < Q := by
  have h := late_step_lt hk
  have hQ : 3 ≤ Q := by decide
  unfold LegendreFloor.Grid.halfStep
  omega

def lateLeftAt (k : ℕ) (X : Vec) (i : ℕ) : ℕ :=
  max (if i + (k - 1) < H then X (i + (k - 1)) else 0)
    (if i + k < H then X (i + k) else 0)

def vLateLeftMax (k x : ℕ) : ℕ :=
  lateVmax H (x >>> (65 * (k - 1))) (x >>> (65 * k))

def vLateLeft (k x p : ℕ) : ℕ :=
  lateChoose H (lateMaskLo (H - k))
    (vLateLeftMax k x + lateVmul H (halfStep k) (vLateLeftMax k p)) (lateBr H (top K))

def vLateFixed (k u : ℕ) : ℕ :=
  let j := (k + 1) / 2
  if j ≤ J then
    let x := sectionBits 65 (j * M) H u
    let y := lateVmin H (lateBr H (top K)) (x + lateBr H (8 * S - S * K / k))
    lateChoose H (lateMaskLo (3 * M)) (lateBr H (top K)) y
  else lateBr H (top K)

private theorem lateDrop_le {X : Vec} (hX : ∀ i < H, X i ≤ top K) (i t : ℕ) :
    (if i + t < H then X (i + t) else 0) ≤ top K := by
  split
  · exact hX _ (by assumption)
  · exact Nat.zero_le _

theorem lateLeftAt_le {X : Vec} (hX : ∀ i < H, X i ≤ top K) (k i : ℕ) :
    lateLeftAt k X i ≤ top K :=
  max_le (lateDrop_le hX i (k - 1)) (lateDrop_le hX i k)

theorem holds_vLateLeftMax {k x : ℕ} {X : Vec} (hx : Holds 65 H x X)
    (hX : ∀ i < H, X i ≤ top K) : Holds 65 H (vLateLeftMax k x) (lateLeftAt k X) :=
  holds_lateVmax (hx.drop (k - 1)) (hx.drop k)
    (fun i _ => (lateDrop_le hX i (k - 1)).trans_lt (late_top_fit.trans_le (by decide)))
    (fun i _ => (lateDrop_le hX i k).trans_lt (late_top_fit.trans_le (by decide)))

theorem lateLeft_lt {k : ℕ} {X P : Vec} (hk : 3 ≤ k) (hX : ∀ i < H, X i ≤ top K)
    (hP : ∀ i < H, P i ≤ top K) (i : ℕ) : lateLeft k X P i < 2 ^ 41 := by
  by_cases ha : i + k < H
  · have hb : i + (k - 1) < H := by omega
    rw [lateLeft, ite_eq_left ha, LegendreFloor.Grid.avg]
    exact (Nat.add_le_add (max_le (hX _ hb) (hX _ ha))
      (late_scale_le (late_halfStep_lt hk) (max_le (hP _ hb) (hP _ ha)))).trans_lt late_two_top_fit
  · rw [lateLeft, ite_eq_right ha]
    exact late_top_fit.trans_le (by decide)

theorem holds_vLateLeft {k x p : ℕ} {X P : Vec} (hk : 3 ≤ k) (hx : Holds 65 H x X)
    (hp : Holds 65 H p P) (hX : ∀ i < H, X i ≤ top K) (hP : ∀ i < H, P i ≤ top K) :
    Holds 65 H (vLateLeft k x p) (lateLeft k X P) := by
  have hstep := late_halfStep_lt hk
  have hmul : Holds 65 H (lateVmul H (halfStep k) (vLateLeftMax k p))
      (fun i => scale (halfStep k) (lateLeftAt k P i)) :=
    holds_lateVmul (holds_vLateLeftMax hp hP) hstep (fun i _ => (lateLeftAt_le hP k i).trans_lt late_top_fit)
  have hadd := (holds_vLateLeftMax (k := k) hx hX).add hmul
    (fun i _ => ((Nat.add_le_add (lateLeftAt_le hX k i)
      (late_scale_le hstep (lateLeftAt_le hP k i))).trans_lt late_two_top_fit).trans_le (by decide))
  have ht : top K < 2 ^ 65 := late_top_fit.trans_le (by decide)
  have hm : Holds 65 H (lateMaskLo (H - k))
      (fun i => if i + k < H then 2 ^ 65 - 1 else 0) := by
    apply (holds_lateMaskLo (Nat.sub_le H k)).congr
    intro i _
    have heq : i < H - k ↔ i + k < H := by omega
    simp only [heq]
  apply (holds_lateChoose hm hadd (holds_lateBr ht)).congr
  intro i _
  by_cases h : i + k < H
  · have h' : i + (k - 1) < H := by omega
    simp only [lateLeftAt, lateLeft, LegendreFloor.Grid.avg, ite_eq_left h, ite_eq_left h']
  · simp only [lateLeft, ite_eq_right h]

theorem lateFixed_le (k : ℕ) (U : Vec) (i : ℕ) : lateFixed k U i ≤ top K := by
  unfold lateFixed
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem holds_vLateFixed {k u : ℕ} {U : Vec} (hu : Holds 65 N u U)
    (hU : ∀ i < N, U i ≤ top K) :
    Holds 65 H (vLateFixed k u) (lateFixed k U) := by
  let j := (k + 1) / 2
  have ht : top K < 2 ^ 65 := late_top_fit.trans_le (by decide)
  have hb : Holds 65 H (lateBr H (top K)) (fun _ => top K) := holds_lateBr ht
  by_cases hj : j ≤ J
  · have hslice : j * M + H ≤ N := by
      unfold N
      exact (Nat.add_comm _ _).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right M hj) _)
    let s := 8 * S - S * K / k
    have hs : s ≤ top K := (Nat.sub_le _ _).trans (by decide)
    have hsum (i : ℕ) (hi : i < H) : U (j * M + i) + s < 2 ^ 41 :=
      (Nat.add_le_add (hU _ ((Nat.add_lt_add_left hi _).trans_le hslice)) hs).trans_lt late_two_top_fit
    have ha := (hu.slice (j * M) H hslice).add (holds_lateBr (n := H) (hs.trans_lt ht))
      (fun i hi => (hsum i hi).trans_le (by decide))
    have hy := holds_lateVmin hb ha
      (fun _ _ => late_top_fit.trans_le (by decide)) hsum
    have hm : Holds 65 H (lateMaskLo (3 * M))
        (fun i => if i < 3 * M then 2 ^ 65 - 1 else 0) := holds_lateMaskLo (by decide)
    unfold vLateFixed
    rw [ite_eq_left hj]
    apply (holds_lateChoose hm hb hy).congr
    intro i _
    have hj' : (k + 1) / 2 ≤ J := hj
    by_cases hi : i < 3 * M
    · simp [lateFixed, hi, Nat.not_le_of_lt hi]
    · simp [lateFixed, hi, hj', Nat.le_of_not_gt hi, Nat.add_comm, j, s]
  · have hj' : ¬ (k + 1) / 2 ≤ J := hj
    unfold vLateFixed
    rw [ite_eq_right hj']
    apply hb.congr
    intro i _
    simp [lateFixed, hj']

end LegendreFloor.RedGrid

end PartGridLatePackSide

section PartGridLatePackSlopes

namespace LegendreFloor.RedGrid

open Pack

def vLateSlopeUp (k l p : ℕ) : ℕ :=
  lateVmin H (lateBr H (cap K (k - 1))) (vLateLeft k l p)

def vLateSlopeLo (k u p fixed : ℕ) : ℕ :=
  lateVmin H fixed (vLateLeft k u p)

def vLateSlopes (k u l f : ℕ) : ℕ × ℕ :=
  let fixed := vLateFixed k f
  let b₁ := vLateSlopeLo k u (lateBr H (cap K (k - 1))) fixed
  let w₂ := vLateSlopeUp k l b₁
  (w₂, vLateSlopeLo k u w₂ fixed)

theorem lateSlopeUp_le (k : ℕ) (L P : Vec) (i : ℕ) :
    lateSlopeUp k L P i ≤ top K := (min_le_left _ _).trans (late_cap_fit _)

theorem lateSlopeLo_le (k : ℕ) (U P F : Vec) (i : ℕ) :
    lateSlopeLo k U P F i ≤ top K := (min_le_left _ _).trans (lateFixed_le _ _ _)

theorem lateSlopes_le (k : ℕ) (U L F : Vec) (r i : ℕ) :
    (lateSlopes k U L F r).1 i ≤ top K ∧ (lateSlopes k U L F r).2 i ≤ top K := by
  cases r with
  | zero => exact ⟨late_cap_fit _, le_rfl⟩
  | succ r => exact ⟨lateSlopeUp_le _ _ _ _, lateSlopeLo_le _ _ _ _ _⟩

theorem holds_vLateSlopeUp {k l p : ℕ} {L P : Vec} (hk : 3 ≤ k) (hl : Holds 65 H l L)
    (hp : Holds 65 H p P) (hL : ∀ i < H, L i ≤ top K) (hP : ∀ i < H, P i ≤ top K) :
    Holds 65 H (vLateSlopeUp k l p) (lateSlopeUp k L P) := by
  have hcap : cap K (k - 1) < 2 ^ 41 :=
    (late_cap_fit _).trans_lt (late_top_fit.trans_le (by decide))
  exact holds_lateVmin (holds_lateBr (hcap.trans_le (by decide)))
    (holds_vLateLeft hk hl hp hL hP) (fun _ _ => hcap) (fun i _ => lateLeft_lt hk hL hP i)

theorem holds_vLateSlopeLo {k u p fixed : ℕ} {U P F : Vec} (hk : 3 ≤ k) (hu : Holds 65 H u U)
    (hp : Holds 65 H p P) (hf : Holds 65 H fixed (lateFixed k F))
    (hU : ∀ i < H, U i ≤ top K) (hP : ∀ i < H, P i ≤ top K) :
    Holds 65 H (vLateSlopeLo k u p fixed) (lateSlopeLo k U P F) :=
  holds_lateVmin hf (holds_vLateLeft hk hu hp hU hP)
    (fun i _ => (lateFixed_le k F i).trans_lt (late_top_fit.trans_le (by decide)))
    (fun i _ => lateLeft_lt hk hU hP i)

private theorem late_halfStep_ge {k : ℕ} (hk : M + 1 ≤ k) (hk' : k ≤ K / 5 + 1) :
    32000 ≤ halfStep k := by
  let i := k - 1
  have hi : 0 < i := by dsimp [i]; unfold M at hk; omega
  have hi' : i ≤ 480 := by dsimp [i]; unfold K at hk'; omega
  have hd : 0 < 6 * i * (i + 1) * (2 * i + 1) := by positivity
  have hstep : 64000 ≤ Q * (12 * i * (i + 1) + 1) / (6 * i * (i + 1) * (2 * i + 1)) := by
    apply (Nat.le_div_iff_mul_le hd).2
    have hiQ : 64000 * (2 * i + 1) ≤ 2 * Q := by
      norm_num [LegendreFloor.Grid.Q]
      omega
    calc
      _ = (6 * i * (i + 1)) * (64000 * (2 * i + 1)) := by ring
      _ ≤ (6 * i * (i + 1)) * (2 * Q) := Nat.mul_le_mul_left _ hiQ
      _ = Q * (12 * i * (i + 1)) := by ring
      _ ≤ Q * (12 * i * (i + 1) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  change 32000 ≤ (Q * (12 * i * (i + 1) + 1) / (6 * i * (i + 1) * (2 * i + 1)) + 1) / 2 + 1
  omega

private theorem lateSlopeUp_const {k : ℕ} (hk : M + 1 ≤ k) (hk' : k ≤ K / 5 + 1) (L : Vec) :
    lateSlopeUp k L (fun _ => top K) = fun _ => cap K (k - 1) := by
  funext i
  have hcap : cap K (k - 1) ≤ cap K M := by
    unfold LegendreFloor.Grid.cap
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by decide)) 1
  have hscale : cap K M ≤ scale (halfStep k) (top K) := by
    apply (show cap K M ≤ scale 32000 (top K) by decide).trans
    unfold LegendreFloor.Grid.scale
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ (late_halfStep_ge hk hk'))) _
  unfold lateSlopeUp lateLeft
  by_cases h : i + k < H
  · rw [ite_eq_left h, LegendreFloor.Grid.avg, max_self, min_eq_left]
    exact (hcap.trans hscale).trans (Nat.le_add_left _ _)
  · rw [ite_eq_right h, min_eq_left (late_cap_fit _)]

theorem lateSlopes_three {k : ℕ} (hk : M + 1 ≤ k) (hk' : k ≤ K / 5 + 1)
    (U L F : Vec) :
    let b₁ := lateSlopeLo k U (fun _ => cap K (k - 1)) F
    let w₂ := lateSlopeUp k L b₁
    lateSlopes k U L F (passes k) = (w₂, lateSlopeLo k U w₂ F) := by
  have hp : passes k = 3 := by
    unfold LegendreFloor.Grid.passes M at *
    split_ifs <;> omega
  rw [hp]
  simp only [lateSlopes, lateSlopeUp_const hk hk' L]

theorem holds_vLateSlopes {k u l f : ℕ} {U L F : Vec} (hk : M + 1 ≤ k) (hk' : k ≤ K / 5 + 1)
    (hu : Holds 65 H u U) (hl : Holds 65 H l L) (hf : Holds 65 N f F)
    (hU : ∀ i < H, U i ≤ top K) (hL : ∀ i < H, L i ≤ top K) (hF : ∀ i < N, F i ≤ top K) :
    Holds 65 H (vLateSlopes k u l f).1 (lateSlopes k U L F (passes k)).1 ∧
      Holds 65 H (vLateSlopes k u l f).2 (lateSlopes k U L F (passes k)).2 := by
  have hk₃ : 3 ≤ k := by unfold M at hk; omega
  have hfixed := holds_vLateFixed (k := k) hf hF
  have hinit := holds_lateBr (n := H) ((late_cap_fit (k - 1)).trans_lt (late_top_fit.trans_le (by decide)))
  have h₁ := holds_vLateSlopeLo hk₃ hu hinit hfixed hU (fun _ _ => late_cap_fit _)
  have h₂ := holds_vLateSlopeUp hk₃ hl h₁ hL (fun i _ => lateSlopeLo_le _ _ _ _ i)
  have h₃ := holds_vLateSlopeLo hk₃ hu h₂ hfixed hU (fun i _ => lateSlopeUp_le _ _ _ i)
  rw [lateSlopes_three hk hk']
  exact ⟨h₂, h₃⟩

end LegendreFloor.RedGrid

end PartGridLatePackSlopes

section PartGridLatePack

namespace LegendreFloor.RedGrid

open Pack

def vLateAdvance (k u l f : ℕ) : ℕ × ℕ :=
  let z := vLateSlopes k u l f
  (lateVmin H (lateBr H (top K))
      (u + lateVmin H (lateBr H (jump K k)) (lateVmul H (step k) z.1)),
   lateVmin H (lateBr H (cap K k)) (l + lateVmul H (step k) z.2))

def vLateRun (f g : ℕ) : ℕ → ℕ × ℕ
  | 0 => (sectionBits 65 0 H f, sectionBits 65 0 H g)
  | r + 1 =>
    let z := vLateRun f g r
    vLateAdvance (M + r + 1) z.1 z.2 f

/-- Packed lower endpoint and final lower slope for the first grid row. -/
def vLateLast (f g : ℕ) : ℕ × ℕ :=
  let z := vLateRun f g (K / 5 - M)
  let k := K / 5 + 1
  (z.2, (vLateSlopes k z.1 z.2 f).2)

private theorem top_lt_41 : top K < (2 : ℕ) ^ 41 := late_top_fit.trans_le (by decide)
private theorem word_le_65 : (2 : ℕ) ^ 41 ≤ 2 ^ 65 := by decide

theorem lateAdvance_le (k : ℕ) (U L F : Vec) (i : ℕ) :
    (lateAdvance k U L F).1 i ≤ top K ∧ (lateAdvance k U L F).2 i ≤ top K :=
  ⟨min_le_left _ _, (min_le_left _ _).trans (late_cap_fit k)⟩

theorem lateRun_le {F G : Vec} (hF : ∀ i < H, F i ≤ top K) (hG : ∀ i < H, G i ≤ top K)
    (r i : ℕ) (hi : i < H) :
    (lateRun F G r).1 i ≤ top K ∧ (lateRun F G r).2 i ≤ top K := by
  cases r with
  | zero => exact ⟨hF i hi, hG i hi⟩
  | succ r => exact lateAdvance_le _ _ _ _ _

theorem holds_vLateAdvance {k u l f : ℕ} {U L F : Vec} (hk : M + 1 ≤ k) (hk' : k ≤ K / 5 + 1)
    (hu : Holds 65 H u U) (hl : Holds 65 H l L) (hf : Holds 65 N f F)
    (hU : ∀ i < H, U i ≤ top K) (hL : ∀ i < H, L i ≤ top K) (hF : ∀ i < N, F i ≤ top K) :
    Holds 65 H (vLateAdvance k u l f).1 (lateAdvance k U L F).1 ∧
      Holds 65 H (vLateAdvance k u l f).2 (lateAdvance k U L F).2 := by
  have hk₃ : 3 ≤ k := by unfold M at hk; omega
  have hstep := late_step_lt hk₃
  obtain ⟨hw, hb⟩ := holds_vLateSlopes hk hk' hu hl hf hU hL hF
  let Z := lateSlopes k U L F (passes k)
  have hw_le (i : ℕ) : Z.1 i ≤ top K := (lateSlopes_le k U L F (passes k) i).1
  have hb_le (i : ℕ) : Z.2 i ≤ top K := (lateSlopes_le k U L F (passes k) i).2
  have hmul_w : Holds 65 H (lateVmul H (step k) (vLateSlopes k u l f).1)
      (fun i => scale (step k) (Z.1 i)) :=
    holds_lateVmul hw hstep (fun i _ => (hw_le i).trans_lt late_top_fit)
  have hmul_b : Holds 65 H (lateVmul H (step k) (vLateSlopes k u l f).2)
      (fun i => scale (step k) (Z.2 i)) :=
    holds_lateVmul hb hstep (fun i _ => (hb_le i).trans_lt late_top_fit)
  have hj41 : jump K k < 2 ^ 41 := (late_jump_fit k).trans_lt top_lt_41
  have hc41 : cap K k < 2 ^ 41 := (late_cap_fit k).trans_lt top_lt_41
  have hJ := holds_lateVmin (holds_lateBr (hj41.trans_le word_le_65)) hmul_w
    (fun _ _ => hj41) (fun i _ => (late_scale_le hstep (hw_le i)).trans_lt top_lt_41)
  have hup (i : ℕ) (hi : i < H) : U i + min (jump K k) (scale (step k) (Z.1 i)) < 2 ^ 41 :=
    (Nat.add_le_add (hU i hi) ((min_le_left _ _).trans (late_jump_fit k))).trans_lt late_two_top_fit
  have hlo (i : ℕ) (hi : i < H) : L i + scale (step k) (Z.2 i) < 2 ^ 41 :=
    (Nat.add_le_add (hL i hi) (late_scale_le hstep (hb_le i))).trans_lt late_two_top_fit
  have hsum_u := hu.add hJ (fun i hi => (hup i hi).trans_le word_le_65)
  have hsum_l := hl.add hmul_b (fun i hi => (hlo i hi).trans_le word_le_65)
  exact ⟨holds_lateVmin (holds_lateBr (top_lt_41.trans_le word_le_65)) hsum_u
    (fun _ _ => top_lt_41) hup,
    holds_lateVmin (holds_lateBr (hc41.trans_le word_le_65)) hsum_l (fun _ _ => hc41) hlo⟩

theorem holds_vLateRun {f g : ℕ} {F G : Vec} (hf : Holds 65 N f F) (hg : Holds 65 N g G)
    (hF : ∀ i < N, F i ≤ top K) (hG : ∀ i < H, G i ≤ top K) {r : ℕ} (hr : r ≤ K / 5 - M) :
    Holds 65 H (vLateRun f g r).1 (lateRun F G r).1 ∧
      Holds 65 H (vLateRun f g r).2 (lateRun F G r).2 := by
  have hH : 0 + H ≤ N := by decide
  have hF' : ∀ i < H, F i ≤ top K := fun i hi => hF i (hi.trans_le (by decide))
  induction r with
  | zero =>
    exact ⟨(hf.slice 0 H hH).congr (fun _ _ => by simp only [Nat.zero_add, lateRun]),
      (hg.slice 0 H hH).congr (fun _ _ => by simp only [Nat.zero_add, lateRun])⟩
  | succ r ih =>
    obtain ⟨hu, hl⟩ := ih (by omega)
    have hk : M + 1 ≤ M + r + 1 := by omega
    have hk' : M + r + 1 ≤ K / 5 + 1 := by
      simp only [K, M] at *
      omega
    exact holds_vLateAdvance hk hk' hu hl hf
      (fun i hi => (lateRun_le hF' hG r i hi).1) (fun i hi => (lateRun_le hF' hG r i hi).2) hF

theorem holds_vLateLast {f g : ℕ} {F G : Vec} (hf : Holds 65 N f F) (hg : Holds 65 N g G)
    (hF : ∀ i < N, F i ≤ top K) (hG : ∀ i < H, G i ≤ top K) :
    Holds 65 H (vLateLast f g).1 (lateLast F G).1 ∧
      Holds 65 H (vLateLast f g).2 (lateLast F G).2 := by
  obtain ⟨hu, hl⟩ := holds_vLateRun hf hg hF hG (r := K / 5 - M) le_rfl
  have hF' : ∀ i < H, F i ≤ top K := fun i hi => hF i (hi.trans_le (by decide))
  have hs := holds_vLateSlopes (k := K / 5 + 1) (by decide) le_rfl hu hl hf
    (fun i hi => (lateRun_le hF' hG (K / 5 - M) i hi).1)
    (fun i hi => (lateRun_le hF' hG (K / 5 - M) i hi).2) hF
  exact ⟨hl, hs.2⟩

end LegendreFloor.RedGrid

end PartGridLatePack

section PartGridVAdvance

section GridVArithPart

namespace LegendreFloor.RedGrid
open Pack

theorem holds_br {a : ℕ} (ha : a < 2^65) : Holds 65 N (br a) (fun _ => a) := by
  have h := (holds_ones (show 0 < 65 by decide) N).const_mul a (fun _ _ => by simpa using ha)
  exact h.congr (fun _ _ => Nat.mul_one _)

theorem holds_vmin {x y : ℕ} {f g : Vec} (hx : Holds 65 N x f) (hy : Holds 65 N y g)
    (hf : ∀ i < N, f i < 2^41) (hg : ∀ i < N, g i < 2^41) :
    Holds 65 N (vmin x y) (fun i => min (f i) (g i)) :=
  hx.pmin hy (by decide : 0 < 41) (by decide) hf hg

theorem holds_vmax {x y : ℕ} {f g : Vec} (hx : Holds 65 N x f) (hy : Holds 65 N y g)
    (hf : ∀ i < N, f i < 2^41) (hg : ∀ i < N, g i < 2^41) :
    Holds 65 N (vmax x y) (fun i => max (f i) (g i)) :=
  hx.pmax hy (by decide : 0 < 41) (by decide) hf hg

theorem two_top : top K + top K < 2^41 := by decide

theorem scale_le {p x : ℕ} (hp : p < Q) (hx : x ≤ top K) : scale p x ≤ top K := by
  unfold scale
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (show 0 < Q by decide), Nat.mul_comm (top K)]
  exact (Nat.mul_le_mul_left p hx).trans_lt
    (Nat.mul_lt_mul_of_pos_right hp (show 0 < top K by decide))

theorem holds_vmul {p x : ℕ} {f : Vec} (hx : Holds 65 N x f) (hp : p < Q)
    (hf : ∀ i < N, f i ≤ top K) :
    Holds 65 N (vmul p x) (fun i => scale p (f i)) := by
  have hm := hx.const_mul p (fun i hi => (Nat.mul_le_mul hp.le (hf i hi)).trans_lt
    (show Q * top K < 2^65 by decide))
  have hh := hm.shr (by decide) (by decide : 25 ≤ 65)
  have h : ∀ i < N, ((p * f i) >>> 25) + 1 < 2^65 := by
    intro i hi
    rw [Nat.shiftRight_eq_div_pow]
    exact (scale_le hp (hf i hi)).trans_lt (show top K < 2^65 by decide)
  exact (hh.add (holds_ones (show 0 < 65 by decide) N) h).congr
    (fun i _ => by simp only [Nat.shiftRight_eq_div_pow, scale, Q])

theorem step_lt {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ M) : step k < Q := by
  let i := k - 1
  have hi : 2 ≤ i ∧ i < M := by dsimp [i]; omega
  have hd : 0 < 6*i*(i+1)*(2*i+1) := by
    have : 0 < i := by omega
    positivity
  have h : Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) < Q-1 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi.1
    rw [hj]
    norm_num [Q]
    ring_nf
    omega
  change Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) + 1 < Q
  exact (Nat.succ_lt_succ h).trans_le (show Q - 1 + 1 ≤ Q by decide)

theorem halfStep_lt {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ M) : halfStep k < Q := by
  have h := step_lt hk hk'
  have hQ : 3 ≤ Q := by decide
  unfold halfStep
  omega

end LegendreFloor.RedGrid

end GridVArithPart

section GridShiftPart

namespace LegendreFloor.RedGrid

open Pack

def leftAt (k : ℕ) (f : Vec) (i : ℕ) : ℕ :=
  max (if i + (k - 1) < N then f (i + (k - 1)) else 0)
    (if i + k < N then f (i + k) else 0)

def rightAt (k : ℕ) (f : Vec) (i : ℕ) : ℕ :=
  let q := (k - 1) / 2
  max (if H ≤ i ∧ i + q * M < N then f (i + q * M) else 0)
    (if i + (q + 1) * M < N then f (i + (q + 1) * M) else 0)

private lemma shiftAt_le {f : Vec} (h : ∀ i < N, f i ≤ top K) (i t : ℕ) :
    (if i + t < N then f (i + t) else 0) ≤ top K := by
  split
  · exact h _ (by assumption)
  · exact Nat.zero_le _

private lemma shiftAtMasked_le {f : Vec} (h : ∀ i < N, f i ≤ top K) (i t : ℕ) :
    (if H ≤ i ∧ i + t < N then f (i + t) else 0) ≤ top K := by
  split
  · exact h _ (show H ≤ i ∧ i + t < N by assumption).2
  · exact Nat.zero_le _

theorem leftAt_le {k : ℕ} {f : Vec} (h : ∀ i < N, f i ≤ top K) :
    ∀ i < N, leftAt k f i ≤ top K := by
  intro i _
  exact max_le (shiftAt_le h i (k - 1)) (shiftAt_le h i k)

theorem rightAt_le {k : ℕ} {f : Vec} (h : ∀ i < N, f i ≤ top K) :
    ∀ i < N, rightAt k f i ≤ top K := by
  intro i _
  exact max_le (shiftAtMasked_le h i _) (shiftAt_le h i _)

private theorem top_lt_word : top K < (2 : ℕ) ^ 41 := by decide

theorem holds_leftMax {k x : ℕ} {f : Vec} (hf : Holds 65 N x f)
    (h : ∀ i < N, f i ≤ top K) : Holds 65 N (leftMax k x) (leftAt k f) :=
  (hf.drop (k - 1)).pmax (hf.drop k) (b := 41) (by decide) (by decide)
    (fun i _ => (shiftAt_le h i (k - 1)).trans_lt top_lt_word)
    (fun i _ => (shiftAt_le h i k).trans_lt top_lt_word)

private lemma maskLo_holds {n : ℕ} (hn : n ≤ N) :
    Holds 65 N (maskLo n) (fun i => if i < n then 2 ^ 65 - 1 else 0) := by
  apply of_digits
  · have hpow : (2 : ℕ) ^ (65 * n) ≤ 2 ^ (65 * N) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)
    simp only [maskLo, Nat.shiftLeft_eq, one_mul]
    have hp := Nat.two_pow_pos (65 * n)
    omega
  · intro i _
    apply Nat.eq_of_testBit_eq
    intro j
    change (((maskLo n) >>> (65 * i)) % (2 ^ 65)).testBit j =
      (if i < n then 2 ^ 65 - 1 else 0).testBit j
    simp only [maskLo, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · rw [ite_eq_left hi, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 65
      · have hbit : 65 * i + j < 65 * n := by omega
        simp [hj, hbit]
      · simp [hj]
    · rw [ite_eq_right hi, Nat.zero_testBit]
      have hbit : ¬65 * i + j < 65 * n := by omega
      simp [hbit]

private lemma rightMask_holds :
    Holds 65 N (maskLo H ^^^ maskLo N) (fun i => if H ≤ i then 2 ^ 65 - 1 else 0) := by
  apply ((maskLo_holds (n := H) (by decide)).bxor (maskLo_holds (n := N) le_rfl)).congr
  intro i hi
  by_cases h : i < H
  · simp [hi, h, Nat.not_le.mpr h]
  · simp [hi, h, Nat.le_of_not_gt h]

private lemma holds_rightMask_drop {x t : ℕ} {f : Vec} (hf : Holds 65 N x f) :
    Holds 65 N ((maskLo H ^^^ maskLo N) &&& (x >>> (65 * t)))
      (fun i => if H ≤ i ∧ i + t < N then f (i + t) else 0) := by
  apply (rightMask_holds.band (hf.drop t)).congr
  intro i _
  by_cases hH : H ≤ i
  · by_cases hi : i + t < N
    · simp only [hH, hi, true_and, ite_eq_left]
      rw [Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hf.1 _ hi)]
    · simp [hH, hi]
  · simp [hH]

theorem holds_rightMax {k x : ℕ} {f : Vec} (hf : Holds 65 N x f)
    (h : ∀ i < N, f i ≤ top K) : Holds 65 N (rightMax k x) (rightAt k f) :=
  (holds_rightMask_drop (t := (k - 1) / 2 * M) hf).pmax
    (hf.drop (((k - 1) / 2 + 1) * M)) (b := 41) (by decide) (by decide)
    (fun i _ => (shiftAtMasked_le h i _).trans_lt top_lt_word)
    (fun i _ => (shiftAt_le h i _).trans_lt top_lt_word)

end LegendreFloor.RedGrid

end GridShiftPart

section GridMaskPart

open Finset

namespace LegendreFloor.RedGrid

open Pack

private theorem holds_maskLo_len {a n : ℕ} (ha : a ≤ n) :
    Holds 65 n (maskLo a) (fun i => if i < a then 2 ^ 65 - 1 else 0) := by
  apply of_digits
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.mul_le_mul_left 65 ha)
    simp only [maskLo, Nat.shiftLeft_eq, one_mul]
    have hp := Nat.two_pow_pos (65 * a)
    omega
  · intro i _
    apply Nat.eq_of_testBit_eq
    intro j
    change (((maskLo a) >>> (65 * i)) % (2 ^ 65)).testBit j =
      (if i < a then 2 ^ 65 - 1 else 0).testBit j
    simp only [maskLo, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < a
    · rw [ite_eq_left hi, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 65
      · have hbit : 65 * i + j < 65 * a := by omega
        simp [hj, hbit]
      · simp [hj]
    · rw [ite_eq_right hi, Nat.zero_testBit]
      have hbit : ¬65 * i + j < 65 * a := by omega
      simp [hbit]

theorem holds_maskLo {a : ℕ} (ha : a ≤ N) :
    Holds 65 N (maskLo a) (fun i => if i < a then 2 ^ 65 - 1 else 0) :=
  holds_maskLo_len ha

private theorem ones_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ones w (n + 1) = 1 + 2 ^ w * ones w n := by
  rw [(holds_ones hw (n + 1)).2, (holds_ones hw n).2, sum_range_succ', mul_sum, add_comm]
  simp only [one_mul, Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem holds_repeated_mask {a : ℕ} (ha : a ≤ M) (j : ℕ) :
    Holds 65 (M * j) (maskLo a * ones (65 * M) j)
      (fun i => if i % M < a then 2 ^ 65 - 1 else 0) := by
  induction j with
  | zero => simp [Holds, ones]
  | succ j ih =>
    have hlength : M * (j + 1) = M + M * j := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hlength]
    have heq : maskLo a * ones (65 * M) (j + 1) =
        glue 65 M (maskLo a) (maskLo a * ones (65 * M) j) := by
      rw [ones_succ (by decide), glue, Nat.shiftLeft_eq, mul_add, mul_one]
      rw [Nat.mul_assoc (maskLo a), Nat.mul_comm (ones (65 * M) j)]
    rw [heq]
    apply ((holds_maskLo_len ha).glue ih).congr
    intro i _
    by_cases hi : i < M
    · simp only [hi, ite_eq_left, Nat.mod_eq_of_lt hi]
    · have hm : (i - M) % M = i % M := by
        have hadd : i - M + M = i := Nat.sub_add_cancel (Nat.le_of_not_gt hi)
        nth_rw 2 [← hadd]
        exact (Nat.add_mod_right (i - M) M).symm
      simp [hi, hm]

theorem holds_leftBits {k : ℕ} (hk : k ≤ M) :
    Holds 65 N (leftBits k) (fun i => if col i + k < H then 2 ^ 65 - 1 else 0) := by
  unfold leftBits N
  apply ((holds_maskLo_len (Nat.sub_le H k)).glue
    (holds_repeated_mask (Nat.sub_le M k) J)).congr
  intro i _
  by_cases hi : i < H
  · have hcol : col i = i := by simp only [col, row, H, M] at *; omega
    have hk' : i < H - k ↔ i + k < H := by omega
    simp [hi, hcol, hk']
  · have hcol : col i = 3 * M + (i - H) % M := by
      simp only [col, row, H, M] at *
      omega
    have hH : H = 4 * M := by decide
    have htest : (i - H) % M < M - k ↔ col i + k < H := by omega
    simp [hi, htest]

private theorem holds_pad {a : ℕ} {m : ℕ} {f : Vec} (h : Holds 65 a m f) (ha : a ≤ N) :
    Holds 65 N m (fun i => if i < a then f i else 0) := by
  have hlt : m < 2 ^ (65 * N) := h.lt.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ha))
  simpa only [show Nat.mod m (1 <<< (65 * N)) = m by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt hlt] using h.take N

theorem holds_rightBits {k : ℕ} (_hk : k ≤ M) :
    Holds 65 N (rightBits k)
      (fun i => if 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N then 2 ^ 65 - 1 else 0) := by
  let a := 3 * M
  let s := ((k - 1) / 2 + 1) * M
  let b := N - (a + s)
  have ha : a ≤ N := by decide
  have hlen : a + b ≤ N := by dsimp only [b]; omega
  have hzero : Holds 65 a 0 (fun _ => 0) := by simp [Holds]
  have hfull : Holds 65 b (maskLo b) (fun i => if i < b then 2 ^ 65 - 1 else 0) :=
    holds_maskLo_len le_rfl
  have hp := holds_pad (hzero.glue hfull) hlen
  simp only [glue, zero_add] at hp
  change Holds 65 N (maskLo b <<< (65 * a)) _
  apply hp.congr
  intro i _
  change (if i < a + b then if i < a then 0 else if i - a < b then 2 ^ 65 - 1 else 0 else 0) =
    (if a ≤ i ∧ i + s < N then 2 ^ 65 - 1 else 0)
  by_cases hi : i < a
  · simp [hi, Nat.not_le_of_lt hi]
  · have hiff : i < a + b ↔ i + s < N := by dsimp only [b]; omega
    have htest : i - a < b ↔ i < a + b := by omega
    by_cases ht : i < a + b
    · simp [hi, ht, htest.mpr ht, hiff.mp ht, Nat.le_of_not_gt hi]
    · have hs : ¬ i + s < N := fun h => ht (hiff.mpr h)
      simp only [ite_eq_right ht, ite_eq_right (show ¬ (a ≤ i ∧ i + s < N) from fun h => hs h.2)]

theorem holds_chooseBits {m x y : ℕ} {f g : Vec} {P : ℕ → Prop} [DecidablePred P]
    (hm : Holds 65 N m (fun i => if P i then 2 ^ 65 - 1 else 0))
    (hx : Holds 65 N x f) (hy : Holds 65 N y g) :
    Holds 65 N (chooseBits m x y) (fun i => if P i then f i else f i ||| g i) := by
  apply (hx.bor ((hm.bxor (holds_maskLo le_rfl)).band hy)).congr
  intro i hi
  by_cases hp : P i
  · simp only [ite_eq_left hp, ite_eq_left hi, Nat.xor_self, Nat.zero_and, Nat.or_zero]
  · rw [ite_eq_right hp, ite_eq_left hi, ite_eq_right hp, Nat.zero_xor,
      Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hy.1 i hi)]

end LegendreFloor.RedGrid

end GridMaskPart

section GridVSlopePart

namespace LegendreFloor.RedGrid

open Pack

private theorem top_lt_40 : top K < (2 : ℕ) ^ 41 := by decide

private theorem leftAt_active {k i : ℕ} {U L : Vec} (hi : i < N) (hleft : col i + k < H) :
    leftAt k U i + scale (halfStep k) (leftAt k L i) = leftVal k U L i := by
  obtain ⟨ha, hb⟩ := leftVal_indices_lt hi hleft
  simp only [leftAt, leftVal, avg, ite_eq_left ha, ite_eq_left hb, ite_eq_left hleft]

private theorem rightAt_active {k i : ℕ} {U L : Vec}
    (hright : 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N) :
    rightAt k U i + scale (halfStep k) (rightAt k L i) = rightVal k U L i := by
  obtain ⟨ha, hb⟩ := rightVal_indices_lt hright
  by_cases hi : i < H
  · simp only [rightAt, rightVal, ite_eq_left hright, ite_eq_left hi, ite_eq_left hb, avg,
      Nat.not_le_of_lt hi, false_and, ite_false, zero_max, max_self]
  · have hHi : H ≤ i := Nat.le_of_not_gt hi
    simp only [rightAt, rightVal, ite_eq_left hright, ite_eq_right hi, ite_eq_left hb,
      ite_eq_left (And.intro hHi ha), avg]

private theorem holds_merge {c k x y : ℕ} {X Y U L : Vec}
    (hk : k ≤ M) (hc : c ≤ top K) (hx : Holds 65 N x X) (hy : Holds 65 N y Y)
    (hX : ∀ i < N, X i < 2 ^ 41) (hY : ∀ i < N, Y i < 2 ^ 41)
    (hl : ∀ i < N, col i + k < H → X i = leftVal k U L i)
    (hr : ∀ i < N, (3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N) → Y i = rightVal k U L i) :
    Holds 65 N (vmin (br c)
      (vmin (chooseBits (leftBits k) x (br (top K))) (chooseBits (rightBits k) y (br (top K)))))
      (slopeVal c k U L) := by
  let A (i : ℕ) := if col i + k < H then X i else X i ||| top K
  let B (i : ℕ) := if 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N then Y i else Y i ||| top K
  have htop := holds_br (a := top K) (top_lt_40.trans_le (by decide))
  have ha : Holds 65 N (chooseBits (leftBits k) x (br (top K))) A :=
    holds_chooseBits (holds_leftBits hk) hx htop
  have hb : Holds 65 N (chooseBits (rightBits k) y (br (top K))) B :=
    holds_chooseBits (holds_rightBits hk) hy htop
  have hA (i : ℕ) (hi : i < N) : A i < 2 ^ 41 := by
    unfold A
    split
    · exact hX i hi
    · exact Nat.or_lt_two_pow (hX i hi) top_lt_40
  have hB (i : ℕ) (hi : i < N) : B i < 2 ^ 41 := by
    unfold B
    split
    · exact hY i hi
    · exact Nat.or_lt_two_pow (hY i hi) top_lt_40
  have hc' := hc.trans_lt top_lt_40
  have hm := holds_vmin (holds_br (hc'.trans_le (by decide))) (holds_vmin ha hb hA hB)
    (fun _ _ => hc') (fun i hi => (min_le_left _ _).trans_lt (hA i hi))
  apply hm.congr
  intro i hi
  have hl' : min c (A i) = min c (leftVal k U L i) := by
    by_cases ht : col i + k < H
    · simp only [A, ite_eq_left ht, hl i hi ht]
    · simp only [A, ite_eq_right ht, leftVal, min_eq_left hc,
        min_eq_left (hc.trans Nat.right_le_or)]
  have hr' : min c (B i) = min c (rightVal k U L i) := by
    by_cases ht : 3 * M ≤ i ∧ i + ((k - 1) / 2 + 1) * M < N
    · simp only [B, ite_eq_left ht, hr i hi ht]
    · simp only [B, ite_eq_right ht, rightVal, min_eq_left hc,
        min_eq_left (hc.trans Nat.right_le_or)]
  unfold slopeVal
  omega

theorem holds_vSlope {u l c k : ℕ} {U L : Vec}
    (hk : 3 ≤ k) (hk' : k ≤ M) (hc : c ≤ top K)
    (hu : Holds 65 N u U) (hl : Holds 65 N l L)
    (hU : ∀ i < N, U i ≤ top K) (hL : ∀ i < N, L i ≤ top K) :
    Holds 65 N (vSlope c k u l) (slopeVal c k U L) := by
  have hp := halfStep_lt hk hk'
  have hLsum : ∀ i < N, leftAt k U i + scale (halfStep k) (leftAt k L i) < 2 ^ 41 :=
    fun i hi =>
      (Nat.add_le_add (leftAt_le hU i hi) (scale_le hp (leftAt_le hL i hi))).trans_lt two_top
  have hRsum : ∀ i < N, rightAt k U i + scale (halfStep k) (rightAt k L i) < 2 ^ 41 :=
    fun i hi =>
      (Nat.add_le_add (rightAt_le hU i hi) (scale_le hp (rightAt_le hL i hi))).trans_lt two_top
  have hLadd := (holds_leftMax (k := k) hu hU).add
    (holds_vmul (holds_leftMax (k := k) hl hL) hp (leftAt_le hL))
    (fun i hi => (hLsum i hi).trans_le (by decide))
  have hRadd := (holds_rightMax (k := k) hu hU).add
    (holds_vmul (holds_rightMax (k := k) hl hL) hp (rightAt_le hL))
    (fun i hi => (hRsum i hi).trans_le (by decide))
  exact holds_merge hk' hc hLadd hRadd hLsum hRsum
    (fun _ hi h => leftAt_active hi h) (fun _ _ h => rightAt_active h)

theorem holds_vFirstSlope {k u : ℕ} {U : Vec} (hk : 3 ≤ k) (hk' : k ≤ M)
    (hu : Holds 65 N u U) (hU : ∀ i < N, U i ≤ top K) :
    Holds 65 N (vFirstSlope k u) (slopeVal (top K) k U (fun _ => cap K (k - 1))) := by
  let b := cap K (k - 1)
  let a := scale (halfStep k) b
  have hb : b ≤ top K :=
    (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S * K + 1 ≤ top K by decide)
  have ha : a ≤ top K := scale_le (halfStep_lt hk hk') hb
  have hp := holds_br (a := a) (ha.trans_lt (by decide))
  have hl (i : ℕ) (hi : i < N) : leftAt k U i + a < 2 ^ 41 :=
    (Nat.add_le_add (leftAt_le hU i hi) ha).trans_lt two_top
  have hr (i : ℕ) (hi : i < N) : rightAt k U i + a < 2 ^ 41 :=
    (Nat.add_le_add (rightAt_le hU i hi) ha).trans_lt two_top
  have hLadd := (holds_leftMax (k := k) hu hU).add hp
    (fun i hi => (hl i hi).trans_le (by decide))
  have hRadd := (holds_rightMax (k := k) hu hU).add hp
    (fun i hi => (hr i hi).trans_le (by decide))
  apply holds_merge hk' le_rfl hLadd hRadd hl hr
  · intro i hi h
    have hconst : leftAt k (fun _ => b) i = b := by
      obtain ⟨h₁, h₂⟩ := leftVal_indices_lt hi h
      simp only [leftAt, ite_eq_left h₁, ite_eq_left h₂, max_self]
    change leftAt k U i + a = leftVal k U (fun _ => b) i
    simpa only [hconst] using leftAt_active (U := U) (L := fun _ => b) hi h
  · intro i _ h
    have hconst : rightAt k (fun _ => b) i = b := by
      simp only [rightAt, ite_eq_left h.2]
      split <;> simp only [max_self, zero_max]
    change rightAt k U i + a = rightVal k U (fun _ => b) i
    simpa only [hconst] using rightAt_active (U := U) (L := fun _ => b) h

end LegendreFloor.RedGrid

end GridVSlopePart

section GridVAdvancePart

namespace LegendreFloor.RedGrid
open Pack

private theorem top_fit40 : top K < (2 : ℕ)^41 := by decide

private theorem top_fit64 : top K < (2 : ℕ)^65 := by decide

private theorem cap_fit (k : ℕ) : cap K k ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S*K+1 ≤ top K by decide)

private theorem jump_fit (k : ℕ) : jump K k ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (show S*K+1 ≤ top K by decide)

private theorem slope_fit (k : ℕ) (U L : Vec) (r d : ℕ) :
    (slopes k U L r).1 d ≤ top K ∧ (slopes k U L r).2 d ≤ top K := by
  cases r with
  | zero => exact ⟨cap_fit _, le_rfl⟩
  | succ r => exact ⟨(min_le_left _ _).trans (cap_fit _), min_le_left _ _⟩

private theorem run_fit (r d : ℕ) :
    (run r).1 d ≤ top K ∧ (run r).2 d ≤ top K := by
  cases r with
  | zero => exact ⟨first_le_top d, first_le_top d⟩
  | succ r => exact ⟨min_le_left _ _, (min_le_left _ _).trans (cap_fit _)⟩

private theorem sum_fit {x y : ℕ} (hx : x ≤ top K) (hy : y ≤ top K) :
    x + y < 2^41 :=
  (Nat.add_le_add hx hy).trans_lt two_top

private theorem slopes_repeat (k : ℕ) (hk : 3 ≤ k) (U L : Vec) (r : ℕ) :
    (r % 2 = 0 → (slopes k U L (r+1)).1 = (slopes k U L r).1) ∧
    (r % 2 ≠ 0 → (slopes k U L (r+1)).2 = (slopes k U L r).2) := by
  induction r with
  | zero =>
    refine ⟨fun _ => ?_, fun h => False.elim (h rfl)⟩
    funext i
    change slopeVal (cap K (k-1)) k L (fun _ => top K) i = cap K (k-1)
    refine min_eq_left (le_min ?_ ?_)
    · unfold leftVal
      split
      · exact Grid.cap_le_avg_of_top_le_max_right (by omega) (le_max_left _ _)
      · exact cap_fit _
    · unfold rightVal
      dsimp only
      split
      · split <;> exact Grid.cap_le_avg_of_top_le_max_right (by omega) (le_max_left _ _)
      · exact cap_fit _
  | succ r ih =>
    constructor
    · intro hr
      change slopeVal _ k L (slopes k U L (r+1)).2 = slopeVal _ k L (slopes k U L r).2
      rw [ih.2 (by omega)]
    · intro hr
      change slopeVal _ k U (slopes k U L (r+1)).1 = slopeVal _ k U (slopes k U L r).1
      rw [ih.1 (by omega)]

theorem holds_vSlopes {u l k : ℕ} {U L : Vec} (hk : 3 ≤ k) (hk' : k ≤ M)
    (hu : Holds 65 N u U) (hl : Holds 65 N l L)
    (hU : ∀ i < N, U i ≤ top K) (hL : ∀ i < N, L i ≤ top K) (r : ℕ) :
    Holds 65 N (vSlopes k u l r).1 (slopes k U L r).1 ∧
    Holds 65 N (vSlopes k u l r).2 (slopes k U L r).2 := by
  induction r with
  | zero =>
    exact ⟨holds_br ((cap_fit _).trans_lt top_fit64), holds_br top_fit64⟩
  | succ r ih =>
    rw [vSlopes]
    by_cases h : r % 2 = 0
    · rw [ite_eq_left h, (slopes_repeat k hk U L r).1 h]
      by_cases hr : r = 0
      · subst r
        rw [ite_eq_left rfl]
        exact ⟨ih.1, holds_vFirstSlope hk hk' hu hU⟩
      · rw [ite_eq_right hr]
        exact ⟨ih.1, holds_vSlope hk hk' le_rfl hu ih.1 hU (fun i _ => (slope_fit k U L r i).1)⟩
    · rw [ite_eq_right h, (slopes_repeat k hk U L r).2 h]
      exact ⟨holds_vSlope hk hk' (cap_fit _) hl ih.2 hL (fun i _ => (slope_fit k U L r i).2),ih.2⟩

theorem holds_vAdvance {u l k : ℕ} {U L : Vec} (hk : 3 ≤ k) (hk' : k ≤ M)
    (hu : Holds 65 N u U) (hl : Holds 65 N l L)
    (hU : ∀ i < N, U i ≤ top K) (hL : ∀ i < N, L i ≤ top K) :
    Holds 65 N (vAdvance k u l).1 (advance k U L).1 ∧
    Holds 65 N (vAdvance k u l).2 (advance k U L).2 := by
  have hp := step_lt hk hk'
  obtain ⟨h₁,h₂⟩ := holds_vSlopes hk hk' hu hl hU hL (passes k)
  let Z := slopes k U L (passes k)
  have hZ (i : ℕ) := slope_fit k U L (passes k) i
  have hA := holds_vmul h₁ hp (fun i _ => (hZ i).1)
  have hB := holds_vmul h₂ hp (fun i _ => (hZ i).2)
  have hJ := holds_vmin (holds_br ((jump_fit k).trans_lt top_fit64)) hA
    (fun _ _ => (jump_fit k).trans_lt top_fit40)
    (fun i _ => (scale_le hp (hZ i).1).trans_lt top_fit40)
  have hscale (i : ℕ) (hi : i < N) :
      U i + min (jump K k) (scale (step k) (Z.1 i)) < 2^41 :=
    sum_fit (hU i hi) ((min_le_left _ _).trans (jump_fit k))
  have hlo (i : ℕ) (hi : i < N) :
      L i + scale (step k) (Z.2 i) < 2^41 :=
    sum_fit (hL i hi) (scale_le hp (hZ i).2)
  have hW : (2:ℕ)^41 ≤ 2^65 := by decide
  have h₃ := hu.add hJ (fun i hi => (hscale i hi).trans_le hW)
  have h₄ := hl.add hB (fun i hi => (hlo i hi).trans_le hW)
  exact ⟨holds_vmin (holds_br top_fit64) h₃ (fun _ _ => top_fit40) hscale,
    holds_vmin (holds_br ((cap_fit k).trans_lt top_fit64)) h₄
      (fun _ _ => (cap_fit k).trans_lt top_fit40) hlo⟩

theorem holds_vRun {r : ℕ} (hr : r+2 ≤ M) :
    Holds 65 N (vRun seed r).1 (run r).1 ∧ Holds 65 N (vRun seed r).2 (run r).2 := by
  induction r with
  | zero => exact ⟨holds_seed, holds_seed⟩
  | succ r ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    exact holds_vAdvance (by omega : 3 ≤ r+3) (by omega) h₁ h₂
      (fun i _ => (run_fit r i).1) (fun i _ => (run_fit r i).2)

end LegendreFloor.RedGrid

end GridVAdvancePart

end PartGridVAdvance

section PartGridInit

namespace LegendreFloor.RedGrid

open Sieve
open Grid (E)

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}

theorem grid_first {d : ℕ} (_hd : d < N) (h : AtCell K (col d) (row d) P) :
    (first d < top K → E P (2/(K:ℝ)) 1 (first d)) ∧
      E P (2/(K:ℝ)) (-1) (first d) := by
  let z : ℝ := 2/(K:ℝ)
  change (_ → E P z 1 (first d)) ∧ E P z (-1) (first d)
  have hz : 0 < z := by norm_num [z,K]
  have hz' : z < 1 := by norm_num [z,K]
  have hExpo (u v : ℝ) (hu : u < 1/2) (hv : v < 1/6) : StrictExpo u v :=
    ⟨hu, by linarith, Or.inl hv⟩
  by_cases h12 : readyCell K (col d) (row d) 12 = true
  · have hval : first d = S*K/20000000000+1 := by simp [first,startVal,init,h12]
    have hr : Ready P (12*z) := by
      convert h.ready (by decide : 0 < K) h12 hExpo using 1
      norm_num [z,K]
    have both (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : E P z σ (first d) := by
      apply (error_init_twelve hr hz hz' hs).mono
      norm_num [hval,z,K,S]
    exact ⟨fun _ => both 1 (.inl rfl), both (-1) (.inr rfl)⟩
  · by_cases h5 : readyCell K (col d) (row d) 5 = true
    · have hval : first d = 9*S*K/10000+1 := by simp [first,startVal,init,h12,h5]
      have hr : Ready P (5*z) := by
        convert h.ready (by decide : 0 < K) h5 hExpo using 1
        norm_num [z,K]
      have both (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : E P z σ (first d) := by
        apply (error_init_five hr hz hz' hs).mono
        norm_num [hval,z,K,S]
      exact ⟨fun _ => both 1 (.inl rfl), both (-1) (.inr rfl)⟩
    · have hval : first d = top K := by simp [first,startVal,init,h12,h5]
      refine ⟨fun hd => (not_lt_of_ge hval.ge hd).elim, ?_⟩
      apply (error_trivial P z).mono
      norm_num [hval,top,z,K,S]

end
end LegendreFloor.RedGrid

end PartGridInit

section PartGridResults

open Set

namespace LegendreFloor.RedGrid

open Sieve
open Grid (E Line cap_le_avg_of_top_le_max_right line_step line_mono line_upper_cap upper_endpoint lower_endpoint_if)

noncomputable section

private def edge (i : ℕ) : ℝ := (i:ℝ)/K

private def Good (a : ℝ) (U L : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < N →
    AtCell K (col d) (row d) P →
    (U d < top K → E P a 1 (U d)) ∧ E P a (-1) (L d)

private def Rows (k : ℕ) (σ : ℝ) (X Y : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < N →
    AtCell K (col d) (row d) P → (σ = 1 → X d < top K) →
    (σ = -1 → Y d < top K) → Line P (edge (k-1)) (edge k) σ (X d) (Y d)

private def Mode (k c : ℕ) (σ : ℝ) : Prop :=
  (σ = 1 ∧ c = cap K (k-1)) ∨ (σ = -1 ∧ c = top K)

private theorem cap_le_top (i : ℕ) : cap K i ≤ top K := by
  exact (Nat.add_le_add_right (Nat.div_le_self (S*K) i) 1).trans (by decide)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}
variable {k c x u v d : ℕ} {X Y : Vec} {σ : ℝ}

private theorem avg_line (hk : 3 ≤ k) (hk' : k < K)
    (hc : Mode k c σ) (h0 : E P (edge (k-1)) σ x) (hr : Rows k (-σ) X Y)
    (hu : u < N) (hv : v < N)
    (hs : ∀ t ∈ Icc (edge (k-1)) (edge k),
      AtCell K (col u) (row u) (addPrime P t) ∨
      AtCell K (col v) (row v) (addPrime P t))
    (ht : avg k (X u) (X v) (Y u) (Y v) < c) :
    Line P (edge (k-1)) (edge k) σ x (avg k (X u) (X v) (Y u) (Y v)) := by
  have hx (ha : -σ = 1) : max (X u) (X v) < top K := by
    rcases hc with ⟨h,_⟩ | ⟨_,rfl⟩
    · linarith only [h,ha]
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) ht
  have hy (ha : -σ = -1) : max (Y u) (Y v) < top K := by
    rcases hc with ⟨_,rfl⟩ | ⟨h,_⟩
    · exact lt_of_not_ge fun h =>
        (not_le_of_gt ht) (cap_le_avg_of_top_le_max_right (by omega) h)
    · linarith only [h,ha]
  have hsg : σ = 1 ∨ σ = -1 := hc.imp And.left And.left
  have ha : 0 < edge (k-1) := by
    have := Nat.sub_pos_of_lt (show 1 < k by omega)
    unfold edge K
    positivity
  apply line_step (K := K) rfl rfl (by decide) hk hk' hsg h0
  intro t ht'
  rcases hs t ht' with h | h
  · exact line_mono ha (hr hu h (fun e => (max_lt_iff.mp (hx e)).1)
      (fun e => (max_lt_iff.mp (hy e)).1)) (le_max_left _ _) (le_max_left _ _)
  · exact line_mono ha (hr hv h (fun e => (max_lt_iff.mp (hx e)).2)
      (fun e => (max_lt_iff.mp (hy e)).2)) (le_max_right _ _) (le_max_right _ _)


private theorem slopeVal_line (hd : d < N) (h : AtCell K (col d) (row d) P)
    (hk : 3 ≤ k) (hk' : k < K)
    (hc : Mode k c σ) (h0 : E P (edge (k-1)) σ x) (hr : Rows k (-σ) X Y)
    (ht : σ = -1 → slopeVal c k X Y d < top K) :
    Line P (edge (k-1)) (edge k) σ x (slopeVal c k X Y d) := by
  have hc' : c ≤ top K := hc.elim (fun h => h.2.le.trans (cap_le_top _))
    (fun h => h.2.le)
  by_cases he : slopeVal c k X Y d = c
  · rw [he]
    rcases hc with ⟨rfl,rfl⟩ | ⟨hs,htop⟩
    · exact line_upper_cap rfl rfl (by decide) hk hk' h0
    · exact False.elim ((ne_of_lt (ht hs)) (he.trans htop))
  have hlt : slopeVal c k X Y d < c := lt_of_le_of_ne (min_le_left _ _) he
  have hm : min (leftVal k X Y d) (rightVal k X Y d) ≤ c := by
    by_contra! h'
    exact he (min_eq_left h'.le)
  rw [slopeVal,min_eq_right hm] at hlt ⊢
  rcases le_total (leftVal k X Y d) (rightVal k X Y d) with hle | hle
  · rw [min_eq_left hle] at hlt ⊢
    by_cases hv : col d+k < H
    · rw [leftVal,ite_eq_left hv] at hlt ⊢
      obtain ⟨hl,hr'⟩ := leftVal_indices_lt hd hv
      exact avg_line hk hk' hc h0 hr hl hr' (fun _ => left_cells hd h hk hv) hlt
    · rw [leftVal,ite_eq_right hv] at hlt
      exact False.elim ((not_le_of_gt hlt) hc')
  · rw [min_eq_right hle] at hlt ⊢
    let q := (k-1)/2
    let z := d+(q+1)*M
    let w := if d < H then z else d+q*M
    by_cases hv : 3*M ≤ d ∧ z < N
    · have hw : w < N := by
        unfold w
        split
        · exact hv.2
        · exact (rightVal_indices_lt (k := k) hv).1
      have e : rightVal k X Y d = avg k (X w) (X z) (Y w) (Y z) := by
        unfold rightVal
        dsimp only
        rw [ite_eq_left hv]
        unfold w
        split <;> rfl
      rw [e] at hlt ⊢
      exact avg_line hk hk' hc h0 hr hw hv.2 (fun _ => right_cells hd h hk hv) hlt
    · unfold rightVal at hlt
      dsimp only at hlt
      rw [ite_eq_right hv] at hlt
      exact False.elim ((not_le_of_gt hlt) hc')


private theorem slopes_correct {U L : Vec} (hk : 3 ≤ k) (hk' : k < K)
    (h : Good (edge (k-1)) U L) (r : ℕ) :
    Rows k 1 U (slopes k U L r).1 ∧ Rows k (-1) L (slopes k U L r).2 := by
  induction r with
  | zero =>
    rw [slopes]
    constructor
    · intro ι _ _ P d hd hp hu _
      exact line_upper_cap rfl rfl (by decide) hk hk' ((h hd hp).1 (hu rfl))
    · intro ι _ _ P d hd hp _ hl
      exact False.elim (lt_irrefl (top K) (hl rfl))
  | succ r ih =>
    rw [slopes]
    constructor
    · intro ι _ _ P d hd hp hu hl
      exact slopeVal_line hd hp hk hk' (.inl ⟨rfl,rfl⟩)
        ((h hd hp).1 (hu rfl)) ih.2 hl
    · intro ι _ _ P d hd hp hu hl
      exact slopeVal_line hd hp hk hk' (.inr ⟨rfl,rfl⟩)
        (h hd hp).2 (by rw [neg_neg]; exact ih.1) hl

private theorem advance_correct {U L : Vec} (hk : 3 ≤ k) (hk' : k < K)
    (h : Good (edge (k-1)) U L) : Good (edge k) (advance k U L).1 (advance k U L).2 := by
  have hs := slopes_correct hk hk' h (passes k)
  intro ι _ _ P d hd hp
  let Z := slopes k U L (passes k)
  change (upEnd K k (U d) (Z.1 d) < top K →
    E P (edge k) 1 (upEnd K k (U d) (Z.1 d))) ∧
    E P (edge k) (-1) (loEnd K k (L d) (Z.2 d))
  constructor
  · intro ht
    have hu : U d < top K := by
      unfold upEnd at ht
      exact lt_of_le_of_lt (Nat.le_add_right _ _) ((min_lt_iff.mp ht).resolve_left
        (lt_irrefl _))
    exact upper_endpoint rfl rfl (by decide) hk hk'
      (hs.1 hd hp (fun _ => hu) (by norm_num)) ht
  · exact lower_endpoint_if rfl rfl (by decide) hk hk'
      (fun hl => hs.2 hd hp (by norm_num) (fun _ => hl))

private theorem run_correct (r : ℕ) (hr : r+2 ≤ M) :
    Good (edge (r+2)) (run r).1 (run r).2 := by
  induction r with
  | zero =>
    rw [run,show edge (0+2) = 2/(K:ℝ) by norm_num [edge]]
    intro ι _ _ P d hd hp
    exact grid_first hd hp
  | succ r ih =>
    have hm : M < K := by decide
    rw [run]
    intro ι _ _ P d hd hp
    exact advance_correct (k := r+3) (U := (run r).1) (L := (run r).2)
      (by omega) (by omega) (by
        intro ι _ _ P d hd hp
        exact ih (by omega) hd hp) hd hp

theorem grid_proof (hd : d < N) (h : AtCell K (col d) (row d) P) :
    ((run (M-2)).1 d < top K → E P (1/8) 1 ((run (M-2)).1 d)) ∧
      E P (1/8) (-1) ((run (M-2)).2 d) := by
  have he : edge (M-2+2) = 1/8 := by norm_num [edge,K,M]
  have hgood := run_correct (M-2) (by decide) hd h
  rw [he] at hgood
  exact hgood

theorem early_proof (hd : d < N) (h : AtCell K (col d) (row d) P) :
    ((run (9*K/100-2)).1 d < top K → E P (9/100) 1 ((run (9*K/100-2)).1 d)) ∧
      E P (9/100) (-1) ((run (9*K/100-2)).2 d) := by
  have he : edge (9*K/100-2+2) = 9/100 := by norm_num [edge,K]
  have hgood := run_correct (9*K/100-2) (by decide) hd h
  rw [he] at hgood
  exact hgood


end

end LegendreFloor.RedGrid

end PartGridResults

section PartGridLateProofBase

open Set

namespace LegendreFloor.RedGrid

open Sieve

noncomputable section

def lateEdge (k : ℕ) : ℝ := (k : ℝ) / K

def FullGood (U L : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < N →
    AtCell K (col d) (row d) P →
    (U d < top K → Grid.E P (1/8) 1 (U d)) ∧ Grid.E P (1/8) (-1) (L d)

def LateGood (a : ℝ) (U L : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {i : ℕ}, i < H →
    AtCell K i 0 P →
    (U i < top K → Grid.E P a 1 (U i)) ∧ Grid.E P a (-1) (L i)

def LateRows (k : ℕ) (σ : ℝ) (X Y : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {i : ℕ}, i < H →
    AtCell K i 0 P → (σ = 1 → X i < top K) → (σ = -1 → Y i < top K) →
      Grid.Line P (lateEdge (k-1)) (lateEdge k) σ (X i) (Y i)

theorem late_first_row {i : ℕ} (hi : i < H) :
    i < N ∧ col i = i ∧ row i = 0 := by
  have h : inside i 0 := ⟨hi, Nat.zero_le _, Or.inl rfl⟩
  simpa only [slot, zero_mul, add_zero] using And.intro h.slot_lt (And.intro h.col_slot h.row_slot)

private lemma lateEdge_M : lateEdge M = 1 / 8 := by norm_num [lateEdge, M, K]

theorem FullGood.late {U L : Vec} (h : FullGood U L) : LateGood (lateEdge M) U L := by
  intro ι _ _ P i hi hp
  obtain ⟨hd, hc, hr⟩ := late_first_row hi
  rw [lateEdge_M]
  exact h hd (by simpa only [hc, hr] using hp)

lemma late_edges {k : ℕ} (hk : M + 1 ≤ k) (hK : k < K) :
    1/8 ≤ lateEdge (k-1) ∧ 0 < lateEdge (k-1) ∧
    lateEdge (k-1) ≤ lateEdge k ∧ lateEdge k < 1 := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by norm_num [K]
  have hbase : lateEdge M ≤ lateEdge (k-1) := by
    unfold lateEdge
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show M ≤ k - 1 by omega)) hK0.le
  rw [lateEdge_M] at hbase
  refine ⟨hbase, lt_of_lt_of_le (by norm_num) hbase, ?_, ?_⟩
  · unfold lateEdge
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hK0.le
  · unfold lateEdge
    exact (div_lt_one hK0).2 (by exact_mod_cast hK)

lemma late_fix_coeff {k x : ℕ} (hk : M + 1 ≤ k) :
    (x : ℝ) / S + (8 - 1 / lateEdge k) ≤ ((x + (8 * S - S * K / k) : ℕ) : ℝ) / S := by
  have hS : (0 : ℝ) < S := by norm_num [Grid.S]
  have hk0 : 0 < k := by unfold M at hk; omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hprod : S * K ≤ k * (8 * S) := by
    have h := Nat.mul_le_mul_right (8 * S) (show M ≤ k by omega)
    exact h
  have hquot : S * K / k ≤ 8 * S := Nat.div_le_of_le_mul hprod
  have hcast : ((S * K / k : ℕ) : ℝ) ≤ (S : ℝ) * (K : ℝ) / k := by
    apply (le_div_iff₀ hkR).2
    exact_mod_cast (Nat.div_mul_le_self (S * K) k)
  rw [Nat.cast_add, Nat.cast_sub hquot, Nat.cast_mul, Nat.cast_ofNat, lateEdge, one_div_div]
  apply (le_div_iff₀ hS).2
  have hh : (x : ℝ) / (S : ℝ) * S = (x : ℝ) := div_mul_cancel₀ _ hS.ne'
  have hi : (K : ℝ) / (k : ℝ) * S = (S : ℝ) * K / k := by rw [div_mul_eq_mul_div, mul_comm]
  rw [add_mul, hh, sub_mul, hi]
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}

lemma frozen_right_line {k i z : ℕ} {U₀ L₀ : Vec}
    (hfull : FullGood U₀ L₀) (hk : M + 1 ≤ k) (hk' : k < K)
    (hi : i < H) (hleft : 3 * M ≤ i) (hj : (k-1)/2+1 ≤ J)
    (hp : AtCell K i 0 P) (h0 : Grid.E P (lateEdge (k-1)) (-1) z)
    (hw : U₀ (slot i ((k-1)/2+1)) + (8 * S - S * K / k) < top K) :
    Grid.Line P (lateEdge (k-1)) (lateEdge k) (-1) z
      (U₀ (slot i ((k-1)/2+1)) + (8 * S - S * K / k)) := by
  have hk3 : 3 ≤ k := by unfold M at hk; omega
  obtain ⟨ha8, ha0, _, hb1⟩ := late_edges hk hk'
  let d := slot i ((k-1)/2+1)
  have hin : inside i ((k-1)/2+1) := ⟨hi, hj, Or.inr hleft⟩
  have hdtop : U₀ d < top K := (Nat.le_add_right _ _).trans_lt hw
  have htBound (t : ℝ) (ht : t ∈ Icc (lateEdge (k-1)) (lateEdge k)) :
      ErrorBound (addPrime P t) t 1 ((U₀ d : ℝ) / S + (8 - 1 / lateEdge k)) := by
    have hcell := (hp.right (by decide : 0 < K) hk3 ht).1 rfl
    have hcell' : AtCell K (col d) (row d) (addPrime P t) := by
      simpa only [d, hin.col_slot, hin.row_slot] using hcell
    have hstart : ErrorBound (addPrime P t) (1/8) 1 ((U₀ d : ℝ) / S) :=
      (hfull hin.slot_lt hcell').1 hdtop
    have hshift := error_upper_trivial_shift (ha8.trans ht.1) hstart
    have hmono : 1 / lateEdge k ≤ 1 / t :=
      one_div_le_one_div_of_le (ha0.trans_le ht.1) ht.2
    apply hshift.mono
    norm_num only [one_div_div, div_one] at *
    linarith
  intro t ht
  have hu := error_shift (σ := (-1 : ℝ)) (Or.inr rfl) ha0 ht.1 (ht.2.trans_lt hb1) h0
    (fun u hu => by
      simpa only [neg_neg] using htBound u ⟨hu.1, hu.2.trans ht.2⟩)
  apply hu.mono
  have hlog := sub_nonneg.mpr (Real.log_le_log ha0 ht.1)
  have h := mul_le_mul_of_nonneg_right (late_fix_coeff (x := U₀ d) hk) hlog
  simpa only [d, mul_comm (Real.log t - Real.log (lateEdge (k - 1)))] using add_le_add le_rfl h

lemma late_cap_le_top (i : ℕ) : cap K i ≤ top K :=
  (Nat.add_le_add_right (Nat.div_le_self (S * K) i) 1).trans (by decide)

lemma late_left_line {k i z c : ℕ} {X Y : Vec} {σ : ℝ}
    (hk : M+1 ≤ k) (hk' : k < K) (_hi : i < H)
    (hc : (σ = 1 ∧ c = cap K (k-1)) ∨ (σ = -1 ∧ c = top K))
    (hp : AtCell K i 0 P) (h0 : Grid.E P (lateEdge (k-1)) σ z)
    (hrows : LateRows k (-σ) X Y) (hlt : lateLeft k X Y i < c) :
    Grid.Line P (lateEdge (k-1)) (lateEdge k) σ z (lateLeft k X Y i) := by
  have hk3 : 3 ≤ k := by unfold M at hk; omega
  obtain ⟨_, ha0, _, _⟩ := late_edges hk hk'
  have hc' : c ≤ top K := hc.elim (fun h => h.2.le.trans (late_cap_le_top _)) (fun h => h.2.le)
  by_cases hleft : i + k < H
  swap
  · unfold lateLeft at hlt
    rw [ite_eq_right hleft] at hlt
    exact False.elim ((not_le_of_gt hlt) hc')
  unfold lateLeft at hlt ⊢
  rw [ite_eq_left hleft] at hlt ⊢
  let u := i + (k-1)
  let v := i+k
  have hu : u < H := by dsimp [u]; omega
  have hv : v < H := hleft
  have hx (hs : -σ = 1) : max (X u) (X v) < top K := by
    rcases hc with ⟨h,_⟩ | ⟨_,rfl⟩
    · linarith only [h, hs]
    · exact (Nat.le_add_right _ _).trans_lt hlt
  have hy (hs : -σ = -1) : max (Y u) (Y v) < top K := by
    rcases hc with ⟨_,rfl⟩ | ⟨h,_⟩
    · by_contra! hh
      exact (not_le_of_gt hlt) (Grid.cap_le_avg_of_top_le_max_right (by omega) hh)
    · linarith only [h, hs]
  apply Grid.line_step (K := K) rfl rfl (by decide) hk3 hk' (hc.imp And.left And.left) h0
  intro t ht
  rcases hp.left (by decide : 0 < K) hk3 ht with h | h
  · have h' : AtCell K u 0 (addPrime P t) := by
      simpa only [u, show i + k - 1 = i + (k-1) by omega] using h
    exact Grid.line_mono ha0 (hrows hu h' (fun hs => (max_lt_iff.mp (hx hs)).1)
      (fun hs => (max_lt_iff.mp (hy hs)).1)) (le_max_left _ _) (le_max_left _ _)
  · exact Grid.line_mono ha0 (hrows hv h (fun hs => (max_lt_iff.mp (hx hs)).2)
      (fun hs => (max_lt_iff.mp (hy hs)).2)) (le_max_right _ _) (le_max_right _ _)

end

end LegendreFloor.RedGrid

end PartGridLateProofBase

section PartGridLateProof

open Set

namespace LegendreFloor.RedGrid

open Sieve

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}

private lemma late_fixed_line {k i z : ℕ} {F G : Vec}
    (hfull : FullGood F G) (hk : M+1 ≤ k) (hk' : k < K) (hi : i < H)
    (hp : AtCell K i 0 P) (h0 : Grid.E P (lateEdge (k-1)) (-1) z)
    (hlt : lateFixed k F i < top K) :
    Grid.Line P (lateEdge (k-1)) (lateEdge k) (-1) z (lateFixed k F i) := by
  unfold lateFixed at hlt ⊢
  by_cases hj : 3 * M ≤ i ∧ (k+1)/2 ≤ J
  · rw [ite_eq_left hj] at hlt ⊢
    have heq : (k+1)/2 = (k-1)/2+1 := by unfold M at hk; omega
    rw [heq] at hj hlt ⊢
    have hsub : F (slot i ((k-1)/2+1)) + (8*S-S*K/k) < top K :=
      (min_lt_iff.mp hlt).resolve_left (lt_irrefl _)
    change Grid.Line P (lateEdge (k-1)) (lateEdge k) (-1) z
      (min (top K) (F (slot i ((k-1)/2+1)) + (8*S-S*K/k)))
    rw [min_eq_right hsub.le]
    exact frozen_right_line hfull hk hk' hi hj.1 hj.2 hp h0 hsub
  · rw [ite_eq_right hj] at hlt
    exact False.elim ((lt_irrefl _) hlt)

theorem late_slopes_correct {k : ℕ} {U L F G : Vec} (hfull : FullGood F G)
    (hk : M+1 ≤ k) (hk' : k < K) (h : LateGood (lateEdge (k-1)) U L) (r : ℕ) :
    LateRows k 1 U (lateSlopes k U L F r).1 ∧ LateRows k (-1) L (lateSlopes k U L F r).2 := by
  have hk3 : 3 ≤ k := by unfold M at hk; omega
  induction r with
  | zero =>
    rw [lateSlopes]
    constructor
    · intro ι _ _ P i hi hp hu _
      exact Grid.line_upper_cap rfl rfl (by decide) hk3 hk' ((h hi hp).1 (hu rfl))
    · intro ι _ _ P i hi hp _ hl
      exact False.elim ((lt_irrefl _) (hl rfl))
  | succ r ih =>
    rw [lateSlopes]
    constructor
    · intro ι _ _ P i hi hp hu _
      have h0 := (h hi hp).1 (hu rfl)
      change Grid.Line P (lateEdge (k-1)) (lateEdge k) 1 (U i)
        (lateSlopeUp k L (lateSlopes k U L F r).2 i)
      unfold lateSlopeUp
      by_cases hcap : cap K (k-1) ≤ lateLeft k L (lateSlopes k U L F r).2 i
      · rw [min_eq_left hcap]
        exact Grid.line_upper_cap rfl rfl (by decide) hk3 hk' h0
      · have hl := lt_of_not_ge hcap
        rw [min_eq_right hl.le]
        exact late_left_line hk hk' hi (Or.inl ⟨rfl,rfl⟩) hp h0 ih.2 hl
    · intro ι _ _ P i hi hp _ hl
      have h0 := (h hi hp).2
      have hlt := hl rfl
      change lateSlopeLo k U (lateSlopes k U L F r).1 F i < top K at hlt
      change Grid.Line P (lateEdge (k-1)) (lateEdge k) (-1) (L i)
        (lateSlopeLo k U (lateSlopes k U L F r).1 F i)
      unfold lateSlopeLo at hlt ⊢
      rcases le_total (lateFixed k F i) (lateLeft k U (lateSlopes k U L F r).1 i) with hle | hle
      · rw [min_eq_left hle] at hlt ⊢
        exact late_fixed_line hfull hk hk' hi hp h0 hlt
      · rw [min_eq_right hle] at hlt ⊢
        exact late_left_line hk hk' hi (Or.inr ⟨rfl,rfl⟩) hp h0
          (by rw [neg_neg]; exact ih.1) hlt

theorem late_advance_correct {k : ℕ} {U L F G : Vec} (hfull : FullGood F G)
    (hk : M+1 ≤ k) (hk' : k < K) (h : LateGood (lateEdge (k-1)) U L) :
    LateGood (lateEdge k) (lateAdvance k U L F).1 (lateAdvance k U L F).2 := by
  have hk3 : 3 ≤ k := by unfold M at hk; omega
  obtain ⟨hu, hl⟩ := late_slopes_correct hfull hk hk' h (passes k)
  intro ι _ _ P i hi hp
  let Z := lateSlopes k U L F (passes k)
  change (upEnd K k (U i) (Z.1 i) < top K → Grid.E P (lateEdge k) 1 (upEnd K k (U i) (Z.1 i))) ∧
    Grid.E P (lateEdge k) (-1) (loEnd K k (L i) (Z.2 i))
  constructor
  · intro ht
    have hUi : U i < top K := by
      unfold Grid.upEnd at ht
      exact (Nat.le_add_right _ _).trans_lt ((min_lt_iff.mp ht).resolve_left (lt_irrefl _))
    exact Grid.upper_endpoint rfl rfl (by decide) hk3 hk'
      (hu hi hp (fun _ => hUi) (by norm_num)) ht
  · exact Grid.lower_endpoint_if rfl rfl (by decide) hk3 hk'
      (fun hZ => hl hi hp (by norm_num) (fun _ => hZ))

theorem late_run_correct {F G : Vec} (hfull : FullGood F G) (r : ℕ) (hr : M+r < K) :
    LateGood (lateEdge (M+r)) (lateRun F G r).1 (lateRun F G r).2 := by
  induction r with
  | zero => exact hfull.late
  | succ r ih =>
    rw [lateRun]
    have hk : M+1 ≤ M+r+1 := by omega
    have hk' : M+r+1 < K := hr
    apply late_advance_correct hfull hk hk'
    rw [Nat.add_sub_cancel]
    exact ih (by omega)

private lemma late_log_upper :
    Real.log (2001/10000 : ℝ) - Real.log (lateEdge (K/5)) ≤ 1/2000 := by
  rw [show lateEdge (K/5) = (1/5 : ℝ) by norm_num [lateEdge, K]]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2001/2000 by norm_num)
  rw [show (2001/2000 : ℝ) = (2001/10000 : ℝ) / (1/5) by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at h
  linarith only [h]

private lemma late_round_value (x p : ℕ) :
    (x : ℝ) / S + (p : ℝ) / S * (1/2000) ≤ ((x + p/2000 + 1 : ℕ) : ℝ) / S := by
  have hS : (0 : ℝ) < S := by norm_num [Grid.S]
  have hn : p < (p / 2000 + 1) * 2000 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2000)).mp (Nat.lt_succ_self _)
  have hh : (p : ℝ) < (((p / 2000 : ℕ) : ℝ) + 1) * 2000 := by exact_mod_cast hn
  have hr : (p : ℝ) * (1/2000) ≤ ((p / 2000 : ℕ) : ℝ) + 1 := by linarith
  have hs := div_le_div_of_nonneg_right hr hS.le
  push_cast
  rw [add_div, add_div]
  have he : (p : ℝ) / S * (1 / 2000) = (p : ℝ) * (1/2000) / S := by ring
  rw [he, add_assoc]
  rw [add_div] at hs
  exact add_le_add le_rfl hs

theorem late_proof {F G : Vec} (hfull : FullGood F G) {i : ℕ} (hi : i < H)
    (hp : AtCell K i 0 P) :
    Grid.E P (2001/10000) (-1) (lateVal (lateLast F G).1 (lateLast F G).2 i) := by
  let r := K/5-M
  let k := K/5+1
  let Z := lateRun F G r
  let W := lateSlopes k Z.1 Z.2 F (passes k)
  change Grid.E P (2001/10000) (-1) (lateVal Z.2 W.2 i)
  unfold lateVal
  by_cases hs : W.2 i < top K
  · rw [ite_eq_left hs]
    have h : LateGood (lateEdge (M+r)) Z.1 Z.2 := late_run_correct hfull r (by decide)
    have he : M + r = k - 1 := by decide
    rw [he] at h
    have hrow := (late_slopes_correct hfull (by decide : M+1 ≤ k)
      (by decide : k < K) h (passes k)).2 hi hp (by norm_num) (fun _ => hs)
    have ht : (2001/10000 : ℝ) ∈ Icc (lateEdge (k-1)) (lateEdge k) := by
      constructor <;> norm_num [k, lateEdge, K]
    have hlog : Real.log (2001/10000 : ℝ) - Real.log (lateEdge (k-1)) ≤ 1/2000 :=
      late_log_upper
    have hps : (0 : ℝ) ≤ (W.2 i : ℝ) / S := by positivity
    apply (hrow _ ht).mono
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hps)).trans (late_round_value _ _)
  · rw [ite_eq_right hs]
    apply (error_trivial P (2001/10000)).mono
    exact (show 1/(2001/10000 : ℝ) ≤ (K : ℝ)/(K/5 : ℕ) by norm_num [K]).trans
      (Grid.round_cap (by decide : 0 < K/5))

end

end LegendreFloor.RedGrid

end PartGridLateProof
