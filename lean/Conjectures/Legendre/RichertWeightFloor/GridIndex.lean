import Mathlib
import Conjectures.Legendre.RichertWeightFloor.RegionGrid

section GridNatPart

namespace LegendreFloor.Grid

def S : ℕ := 2^26
def Q : ℕ := 2^25
def top (K : ℕ) : ℕ := 4*K*S
def cap (K k : ℕ) : ℕ := S*K/k + 1
def jump (K k : ℕ) : ℕ := S*K/(k*(k-1)) + 1

def step (k : ℕ) : ℕ :=
  let i := k - 1
  Q * (12*i*(i+1)+1) / (6*i*(i+1)*(2*i+1)) + 1
def halfStep (k : ℕ) : ℕ := step k / 2 + 1

def scale (p x : ℕ) : ℕ := (p*x) / Q + 1
def avg (k x y p q : ℕ) : ℕ :=
  max x y + scale (halfStep k) (max p q)

def upEnd (K k x p : ℕ) : ℕ :=
  min (top K) (x + min (jump K k) (scale (step k) p))
def loEnd (K k x p : ℕ) : ℕ :=
  min (cap K k) (x + scale (step k) p)

def init (K : ℕ) (h5 h12 : Bool) : ℕ :=
  if h12 then S*K/20000000000+1 else if h5 then 9*S*K/10000+1 else top K

end LegendreFloor.Grid

end GridNatPart

section GridLayoutPart

namespace LegendreFloor.Grid

def K : ℕ := 1680
def M : ℕ := 210
def H : ℕ := 840
def J : ℕ := 168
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

def passes (k : ℕ) : ℕ :=
  if k ≤ 4 then 15 else if k ≤ 9 then 10 else if k ≤ 19 then 7 else
  if k ≤ 38 then 5 else if k ≤ 85 then 4 else 3

def advance (k : ℕ) (U L : Vec) : Vec × Vec :=
  let Z := slopes k U L (passes k)
  (fun d => upEnd K k (U d) (Z.1 d), fun d => loEnd K k (L d) (Z.2 d))

def run : ℕ → Vec × Vec
  | 0 => (first,first)
  | r+1 =>
    let A := run r
    advance (r+3) A.1 A.2

end LegendreFloor.Grid

end GridLayoutPart

section GridIndexPart

namespace LegendreFloor.Grid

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

end LegendreFloor.Grid

end GridIndexPart

section GridCapPart

namespace LegendreFloor.Grid

theorem step_mul_lower {k : ℕ} (hk : 2 ≤ k) :
    Q ≤ (2 * (k - 1)) * step k := by
  let i := k - 1
  let num := 12 * i * (i + 1) + 1
  let den := 6 * i * (i + 1) * (2 * i + 1)
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hden : 0 < den := by
    have hi' : 0 < i := by omega
    dsimp [den]
    positivity
  have hnum : den ≤ (2 * i) * num := by
    have ht : 2 * i + 1 ≤ 4 * i := by omega
    calc
      den ≤ 6 * i * (i + 1) * (4 * i) := Nat.mul_le_mul_left _ ht
      _ = (2 * i) * (12 * i * (i + 1)) := by ring
      _ ≤ (2 * i) * num := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hquot : Q * num < (Q * num / den + 1) * den := by
    simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ (Q * num) hden)
  apply Nat.le_of_mul_le_mul_right _ hden
  calc
    Q * den ≤ Q * ((2 * i) * num) := Nat.mul_le_mul_left _ hnum
    _ = (2 * i) * (Q * num) := by ring
    _ ≤ (2 * i) * ((Q * num / den + 1) * den) := Nat.mul_le_mul_left _ hquot.le
    _ = ((2 * (k - 1)) * step k) * den := by
      change (2 * i) * ((Q * num / den + 1) * den) =
        ((2 * i) * (Q * num / den + 1)) * den
      ac_rfl

private theorem halfStep_mul_lower {k : ℕ} (hk : 2 ≤ k) :
    Q ≤ (4 * (k - 1)) * halfStep k := by
  have hs : step k ≤ 2 * halfStep k := by unfold halfStep; omega
  calc
    Q ≤ (2 * (k - 1)) * step k := step_mul_lower hk
    _ ≤ (2 * (k - 1)) * (2 * halfStep k) := Nat.mul_le_mul_left _ hs
    _ = (4 * (k - 1)) * halfStep k := by ring

theorem cap_le_avg_of_top_le_max_left {K k y z p q : ℕ}
    (h : top K ≤ max y z) : cap K (k - 1) ≤ avg k y z p q := by
  have ht : S * K ≤ top K := by
    unfold top
    rw [show 4 * K * S = 4 * (S * K) by ring]
    omega
  have hs : 1 ≤ scale (halfStep k) (max p q) := by unfold scale; exact Nat.succ_le_succ (Nat.zero_le _)
  have hd := Nat.div_le_self (S * K) (k - 1)
  unfold cap avg
  omega

theorem cap_le_avg_of_top_le_max_right {K k y z p q : ℕ}
    (hk : 2 ≤ k) (h : top K ≤ max p q) : cap K (k - 1) ≤ avg k y z p q := by
  have hQ : 0 < Q := by decide
  have hd : S * K / (k - 1) ≤ halfStep k * max p q / Q := by
    apply (Nat.le_div_iff_mul_le hQ).2
    calc
      S * K / (k - 1) * Q ≤ S * K / (k - 1) * ((4 * (k - 1)) * halfStep k) :=
        Nat.mul_le_mul_left _ (halfStep_mul_lower hk)
      _ = (S * K / (k - 1) * (k - 1)) * (4 * halfStep k) := by ring
      _ ≤ (S * K) * (4 * halfStep k) :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = halfStep k * top K := by unfold top; ring
      _ ≤ halfStep k * max p q := Nat.mul_le_mul_left _ h
  unfold cap avg scale
  omega

theorem cap_le_avg_of_top_le_max {K k y z p q : ℕ}
    (hk : 2 ≤ k) (h : top K ≤ max p q ∨ top K ≤ max y z) :
    cap K (k - 1) ≤ avg k y z p q := by
  rcases h with hp | hy
  · exact cap_le_avg_of_top_le_max_right hk hp
  · exact cap_le_avg_of_top_le_max_left hy

end LegendreFloor.Grid

end GridCapPart

section GridLocalPart

open Set

namespace LegendreFloor.Grid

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
end LegendreFloor.Grid

end GridLocalPart
