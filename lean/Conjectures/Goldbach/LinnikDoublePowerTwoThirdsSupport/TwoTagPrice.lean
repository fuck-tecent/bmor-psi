import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost

/- TwoTagFast -/
section

/-! Fast kernel-reducible evaluation of row weights and packed quadratic statistics,
truncating pair-tag inner sums at `R.T - 2 * R.A - 1 - i` where `Row.b` vanishes
(adapted from `round43/siegelone/normquad.py` `def row`, matching
`Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagSums`). -/

namespace Lin2.Tag.Row

open Finset

private def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn n (k 0) (fun m => k (Nat.succ m))

@[simp]
private theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) :
    forceNat n k = k n := by
  cases n <;> rfl

private def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (sumNat f n) (f n)

private theorem sumNat_eq (f : ℕ → ℕ) : ∀ n, sumNat f n = ∑ i : Fin n, f i.val
  | 0 => by simp [sumNat]
  | n + 1 => by
    change sumNat f n + f n = _
    simp [Fin.sum_univ_castSucc, sumNat_eq f n]

def fastWeight (R : Row) : ℕ :=
  sumNat R.w R.width

theorem fastWeight_eq (R : Row) :
    R.fastWeight = ∑ i : Fin R.width, R.w i.val :=
  sumNat_eq R.w R.width

private def minNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => a
  | false => b

private theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases h : Nat.ble a b
  · dsimp only
    rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq] at h
    omega
  · dsimp only
    rw [Nat.ble_eq] at h
    omega

private theorem w_fast_eq (R : Row) (j : ℕ) :
    Nat.div (Nat.add (B - 1) (R.A + j)) (R.A + j) = R.w j := by
  change (B - 1 + (R.A + j)) / (R.A + j) = (B + R.A + j - 1) / (R.A + j)
  congr 1
  unfold B
  omega

private theorem shift_step (data m : ℕ) :
    Nat.shiftRight (data >>> (20 * m)) 20 = data >>> (20 * (m + 1)) := by
  change (data >>> (20 * m)) >>> 20 = data >>> (20 * (m + 1))
  rw [← Nat.shiftRight_add, show 20 * m + 20 = 20 * (m + 1) by omega]

private def horner (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | o, k + 1 => f o + Z * horner f (o + 1) k

private theorem horner_eq_range (f : ℕ → ℕ) : ∀ k o,
    horner f o k = ∑ r ∈ range k, f (o + r) * Z ^ r
  | 0, _ => by simp [horner]
  | k + 1, o => by
    rw [horner, sum_range_succ', horner_eq_range f k (o + 1), mul_sum]
    simp only [add_zero, pow_zero, mul_one, pow_succ']
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [show o + 1 + r = o + (r + 1) by omega]
    ring

private theorem horner_trunc (f : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n)
    (hz : ∀ j, m ≤ j → j < n → f j = 0) :
    horner f 0 m = ∑ j : Fin n, f j.val * Z ^ j.val := by
  rw [horner_eq_range, Fin.sum_univ_eq_sum_range (fun j => f j * Z ^ j)]
  simp only [zero_add]
  refine sum_subset (range_mono hmn) fun j hjn hj => ?_
  rw [mem_range] at hjn
  rw [mem_range, not_lt] at hj
  rw [hz j hj hjn, zero_mul]

private def innerPair (z b1 twoD mask : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | _, _, 0 => (0, 0)
  | aj, d, k + 1 =>
    let wj := Nat.div (Nat.add b1 aj) aj
    let bij := minNat twoD (Nat.mod d mask)
    let wb := Nat.mul wj bij
    match innerPair z b1 twoD mask (Nat.succ aj) (Nat.shiftRight d 20) k with
    | (t, v) =>
      (Nat.add wb (Nat.mul z t), Nat.add (Nat.mul wb bij) (Nat.mul z v))

private theorem innerPair_eq (R : Row) (i : ℕ) : ∀ k j,
    i + j + k ≤ R.T - 2 * R.A - 1 →
    innerPair Z (B - 1) (2 * D) (2 ^ 20) (R.A + j)
      (R.data >>> (20 * (1 + (R.T - R.A) + (i + j)))) k =
      (horner (fun r => R.w r * R.b (i + r)) j k,
       horner (fun r => R.w r * R.b (i + r) ^ 2) j k)
  | 0, _, _ => rfl
  | k + 1, j, hjk => by
    unfold innerPair
    rw [w_fast_eq, minNat_eq]
    have hbij : min (2 * D) (Nat.mod (R.data >>> (20 * (1 + (R.T - R.A) + (i + j)))) (2 ^ 20)) =
        R.b (i + j) := by
      unfold b field
      rw [ite_eq_left (by omega)]
      rfl
    have hrec : innerPair Z (B - 1) (2 * D) (2 ^ 20) (Nat.succ (R.A + j))
        (Nat.shiftRight (R.data >>> (20 * (1 + (R.T - R.A) + (i + j)))) 20) k =
        (horner (fun r => R.w r * R.b (i + r)) (j + 1) k,
         horner (fun r => R.w r * R.b (i + r) ^ 2) (j + 1) k) := by
      rw [show Nat.succ (R.A + j) = R.A + (j + 1) by omega,
        shift_step,
        show 1 + (R.T - R.A) + (i + j) + 1 = 1 + (R.T - R.A) + (i + (j + 1)) by omega]
      exact innerPair_eq R i k (j + 1) (by omega)
    dsimp only
    rw [hbij, hrec, horner, horner]
    change (R.w j * R.b (i + j) + Z * _, R.w j * R.b (i + j) * R.b (i + j) + Z * _) = _
    exact Prod.ext rfl (by ring)

private def outerUnary (R : Row) (z : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | _, 0 => (0, 0, 0)
  | i, k + 1 =>
    let wi := R.w i
    let ai := Nat.mul 2 (R.a1 i)
    let wa := Nat.mul wi ai
    match outerUnary R z (Nat.succ i) k with
    | (w, a1, a2) =>
      (Nat.add wi (Nat.mul z w),
       Nat.add wa (Nat.mul z a1),
       Nat.add (Nat.mul wa ai) (Nat.mul z a2))

private theorem outerUnary_eq (R : Row) : ∀ k i,
    outerUnary R Z i k =
      (horner R.w i k,
       horner (fun r => R.w r * (2 * R.a1 r)) i k,
       horner (fun r => R.w r * (2 * R.a1 r) ^ 2) i k)
  | 0, _ => rfl
  | k + 1, i => by
    unfold outerUnary
    dsimp only
    rw [show Nat.succ i = i + 1 by rfl, outerUnary_eq R k (i + 1), horner, horner, horner]
    change (R.w i + Z * _, R.w i * (2 * R.a1 i) + Z * _,
      R.w i * (2 * R.a1 i) * (2 * R.a1 i) + Z * _) = _
    exact Prod.ext rfl (Prod.ext rfl (by ring))

private def outerQuad (R : Row) (z b1 twoD mask l : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | _, _, 0 => (0, 0, 0, 0)
  | i, d, k + 1 =>
    forceNat (R.w i) fun wi =>
    forceNat (Nat.mul 2 (R.a1 i)) fun ai =>
    match innerPair z b1 twoD mask R.A d (l - i) with
    | (t0, v0) =>
      forceNat t0 fun ti =>
      forceNat v0 fun vi =>
      forceNat (Nat.mul wi ti) fun wt =>
      match outerQuad R z b1 twoD mask l (Nat.succ i) (Nat.shiftRight d 20) k with
      | (g, g2, j, cr) =>
        (Nat.add wt (Nat.mul z g),
         Nat.add (Nat.mul wi vi) (Nat.mul z g2),
         Nat.add (Nat.mul wt ai) (Nat.mul z j),
         Nat.add (Nat.mul wt ti) (Nat.mul z cr))

private theorem outerQuad_eq (R : Row) : ∀ k i,
    let l := R.T - 2 * R.A - 1
    i + k ≤ l →
    outerQuad R Z (B - 1) (2 * D) (2 ^ 20) l i
      (R.data >>> (20 * (1 + (R.T - R.A) + i))) k =
      (horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) i k,
       horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s) ^ 2) 0 (l - r)) i k,
       horner (fun r => R.w r * (2 * R.a1 r) *
         horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) i k,
       horner (fun r => R.w r *
         horner (fun s => R.w s * R.b (r + s)) 0 (l - r) ^ 2) i k)
  | 0, _, _ => rfl
  | k + 1, i, hik => by
    let l := R.T - 2 * R.A - 1
    unfold outerQuad
    simp only [forceNat_eq]
    have hin : innerPair Z (B - 1) (2 * D) (2 ^ 20) R.A
        (R.data >>> (20 * (1 + (R.T - R.A) + i))) (l - i) =
        (horner (fun s => R.w s * R.b (i + s)) 0 (l - i),
         horner (fun s => R.w s * R.b (i + s) ^ 2) 0 (l - i)) := by
      have h0 := innerPair_eq R i (l - i) 0 (by omega)
      simpa using h0
    have hrec : outerQuad R Z (B - 1) (2 * D) (2 ^ 20) l (Nat.succ i)
        (Nat.shiftRight (R.data >>> (20 * (1 + (R.T - R.A) + i))) 20) k =
        (horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) (i + 1) k,
         horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s) ^ 2) 0 (l - r)) (i + 1) k,
         horner (fun r => R.w r * (2 * R.a1 r) *
           horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) (i + 1) k,
         horner (fun r => R.w r *
           horner (fun s => R.w s * R.b (r + s)) 0 (l - r) ^ 2) (i + 1) k) := by
      rw [show Nat.succ i = i + 1 by rfl, shift_step,
        show 1 + (R.T - R.A) + i + 1 = 1 + (R.T - R.A) + (i + 1) by omega]
      exact outerQuad_eq R k (i + 1) (by omega)
    rw [hin, hrec]
    simp only [horner]
    change (R.w i * _ + Z * _, R.w i * _ + Z * _,
      R.w i * _ * (2 * R.a1 i) + Z * _, R.w i * _ * _ + Z * _) = _
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) (by ring)))

def fastPacked (R : Row) : Stats :=
  forceNat Z fun z =>
  forceNat (B - 1) fun b1 =>
  forceNat (2 * D) fun twoD =>
  forceNat (2 ^ 20) fun mask =>
  forceNat (R.T - 2 * R.A - 1) fun l =>
  let d0 := Nat.shiftRight R.data (Nat.mul 20 (1 + (R.T - R.A)))
  match outerUnary R z 0 R.width, outerQuad R z b1 twoD mask l 0 d0 l with
  | (w, a1, a2), (g, g2, j, cr) =>
    forceNat w fun w =>
    forceNat a1 fun a1 =>
    forceNat a2 fun a2 =>
    forceNat g fun g =>
    forceNat g2 fun g2 =>
    forceNat j fun j =>
    forceNat cr fun cr =>
    ⟨w, a1, a2, g, g2, j, cr⟩

private theorem trunc_le_width (R : Row) : R.T - 2 * R.A - 1 ≤ R.width := by
  unfold T width
  omega

theorem fastPacked_eq (R : Row) : R.fastPacked = R.packed := by
  let l := R.T - 2 * R.A - 1
  have hl : l ≤ R.width := trunc_le_width R
  have ht (i : ℕ) :
      horner (fun s => R.w s * R.b (i + s)) 0 (l - i) =
        ∑ j : Fin R.width, R.w j.val * R.b (i + j.val) * Z ^ j.val := by
    refine horner_trunc _ (by omega) fun j hj _ => ?_
    have hb : R.b (i + j) = 0 := by
      unfold b
      exact ite_eq_right (by omega)
    rw [hb, mul_zero]
  have hv (i : ℕ) :
      horner (fun s => R.w s * R.b (i + s) ^ 2) 0 (l - i) =
        ∑ j : Fin R.width, R.w j.val * R.b (i + j.val) ^ 2 * Z ^ j.val := by
    refine horner_trunc _ (by omega) fun j hj _ => ?_
    have hb : R.b (i + j) = 0 := by
      unfold b
      exact ite_eq_right (by omega)
    rw [hb, sq, zero_mul, mul_zero]
  have htz (i : ℕ) (hi : l ≤ i) :
      horner (fun s => R.w s * R.b (i + s)) 0 (l - i) = 0 := by
    rw [show l - i = 0 by omega, horner]
  have hvz (i : ℕ) (hi : l ≤ i) :
      horner (fun s => R.w s * R.b (i + s) ^ 2) 0 (l - i) = 0 := by
    rw [show l - i = 0 by omega, horner]
  have hw1 : horner R.w 0 R.width = ∑ i : Fin R.width, R.w i.val * Z ^ i.val :=
    horner_trunc _ le_rfl fun _ h1 h2 => absurd h2 (by omega)
  have ha1 : horner (fun r => R.w r * (2 * R.a1 r)) 0 R.width =
      ∑ i : Fin R.width, R.w i.val * (2 * R.a1 i.val) * Z ^ i.val :=
    horner_trunc _ le_rfl fun _ h1 h2 => absurd h2 (by omega)
  have ha2 : horner (fun r => R.w r * (2 * R.a1 r) ^ 2) 0 R.width =
      ∑ i : Fin R.width, R.w i.val * (2 * R.a1 i.val) ^ 2 * Z ^ i.val :=
    horner_trunc _ le_rfl fun _ h1 h2 => absurd h2 (by omega)
  have hg : horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) 0 l =
      ∑ i : Fin R.width, R.w i.val *
        (∑ j : Fin R.width, R.w j.val * R.b (i.val + j.val) * Z ^ j.val) * Z ^ i.val := by
    rw [horner_trunc _ hl fun i hi _ => by rw [htz i hi, mul_zero]]
    refine sum_congr rfl fun i _ => ?_
    rw [ht i.val]
  have hg2 : horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s) ^ 2) 0 (l - r)) 0 l =
      ∑ i : Fin R.width, R.w i.val *
        (∑ j : Fin R.width, R.w j.val * R.b (i.val + j.val) ^ 2 * Z ^ j.val) * Z ^ i.val := by
    rw [horner_trunc _ hl fun i hi _ => by rw [hvz i hi, mul_zero]]
    refine sum_congr rfl fun i _ => ?_
    rw [hv i.val]
  have hj : horner (fun r => R.w r * (2 * R.a1 r) *
        horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) 0 l =
      ∑ i : Fin R.width, R.w i.val * (2 * R.a1 i.val) *
        (∑ j : Fin R.width, R.w j.val * R.b (i.val + j.val) * Z ^ j.val) * Z ^ i.val := by
    rw [horner_trunc _ hl fun i hi _ => by rw [htz i hi, mul_zero]]
    refine sum_congr rfl fun i _ => ?_
    rw [ht i.val]
  have hcr : horner (fun r => R.w r *
        horner (fun s => R.w s * R.b (r + s)) 0 (l - r) ^ 2) 0 l =
      ∑ i : Fin R.width, R.w i.val *
        (∑ j : Fin R.width, R.w j.val * R.b (i.val + j.val) * Z ^ j.val) ^ 2 * Z ^ i.val := by
    rw [horner_trunc _ hl fun i hi _ => by rw [htz i hi, sq, zero_mul, mul_zero]]
    refine sum_congr rfl fun i _ => ?_
    rw [ht i.val]
  unfold fastPacked packed stats
  simp only [forceNat_eq, outerUnary_eq]
  have hq : outerQuad R Z (B - 1) (2 * D) (2 ^ 20) l 0
      (Nat.shiftRight R.data (Nat.mul 20 (1 + (R.T - R.A)))) l =
      (horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) 0 l,
       horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s) ^ 2) 0 (l - r)) 0 l,
       horner (fun r => R.w r * (2 * R.a1 r) *
         horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) 0 l,
       horner (fun r => R.w r *
         horner (fun s => R.w s * R.b (r + s)) 0 (l - r) ^ 2) 0 l) := by
    have h0 := outerQuad_eq R l 0 (by omega)
    rw [add_zero] at h0
    exact h0
  rw [hq]
  change Stats.mk
    ((horner R.w 0 R.width : ℕ) : ℤ)
    ((horner (fun r => R.w r * (2 * R.a1 r)) 0 R.width : ℕ) : ℤ)
    ((horner (fun r => R.w r * (2 * R.a1 r) ^ 2) 0 R.width : ℕ) : ℤ)
    ((horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) 0 l : ℕ) : ℤ)
    ((horner (fun r => R.w r * horner (fun s => R.w s * R.b (r + s) ^ 2) 0 (l - r)) 0 l : ℕ) : ℤ)
    ((horner (fun r => R.w r * (2 * R.a1 r) *
      horner (fun s => R.w s * R.b (r + s)) 0 (l - r)) 0 l : ℕ) : ℤ)
    ((horner (fun r => R.w r *
      horner (fun s => R.w s * R.b (r + s)) 0 (l - r) ^ 2) 0 l : ℕ) : ℤ) = _
  rw [hw1, ha1, ha2, hg, hg2, hj, hcr]
  congr 1
  · push_cast; rfl
  · push_cast; refine sum_congr rfl fun i _ => by ring
  · push_cast; refine sum_congr rfl fun i _ => by ring
  · push_cast; refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_comm _ ((Z : ℤ) ^ i.val), ← mul_assoc]
    congr 1; refine sum_congr rfl fun j _ => by ring
  · push_cast; refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_comm _ ((Z : ℤ) ^ i.val), ← mul_assoc]
    congr 1; refine sum_congr rfl fun j _ => by ring
  · push_cast; refine sum_congr rfl fun i _ => ?_
    rw [show (R.w i.val : ℤ) * (2 * (R.a1 i.val : ℤ)) *
        (∑ x : Fin R.width, (R.w x.val : ℤ) * (R.b (i.val + x.val) : ℤ) * (Z : ℤ) ^ x.val) *
        (Z : ℤ) ^ i.val =
      (R.w i.val : ℤ) * (Z : ℤ) ^ i.val * (2 * (R.a1 i.val : ℤ)) *
        (∑ x : Fin R.width, (R.w x.val : ℤ) * (R.b (i.val + x.val) : ℤ) * (Z : ℤ) ^ x.val) by ring]
    congr 1; refine sum_congr rfl fun j _ => by ring
  · push_cast; refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_comm _ ((Z : ℤ) ^ i.val), ← mul_assoc]
    congr 2; refine sum_congr rfl fun j _ => by ring

end Lin2.Tag.Row

end

/- TwoTagPrice -/
section

/-! Integer upper prices. Each atom and each composite slice has its own
upward rounding, in units of one billionth. -/

namespace Lin2.Tag.Row

open Finset
variable {R : Row}

private def ceilFee (p q : ℕ) : ℕ := (10^9*p + (q-1)) / q

private theorem ratio_le (p q : ℕ) (hq : 0 < q) :
    (p : ℝ) / q ≤ (ceilFee p q : ℝ) / 10^9 := by
  have h : p * 10^9 ≤ ceilFee p q * q := by
    unfold ceilFee
    rw [mul_comm p, mul_comm _ q]
    have := Nat.div_add_mod (10^9*p + (q-1)) q
    have := Nat.mod_lt (10^9*p + (q-1)) hq
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h

private def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tally f i + f i

private theorem tally_eq (f : ℕ → ℕ) (n : ℕ) :
    tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

private def forced (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.casesOn n (k 0) (fun m => k (Nat.succ m))

private theorem forced_eq (n : ℕ) (k : ℕ → ℕ) : forced n k = k n := by
  cases n <;> rfl

private def charge (R : Row) (M : Stats) : ℕ :=
  ceilFee ((D - R.g0)^2) (D^2) +
  tally (fun h => if h < 2 then 0 else
    forced (moment M (2 * (R.g0 : ℤ) - 4 * h * D) h).toNat fun w =>
    tally (fun m => ceilFee
      (R.K * (w / Z^(R.K-h*R.A-m) % Z) * boxCount h m)
      (denom h)) (min h (R.K-h*R.A)+1)) (R.H+1)

def fastE (R : Row) : ℕ :=
  match R.fastPacked with
  | ⟨w, a, aa, b, bb, ab, cr⟩ => charge R ⟨w, a, aa, b, bb, ab, cr⟩

def fastOK (R : Row) : Bool :=
  decide (0 < R.A ∧ 3 * R.A ≤ R.K ∧ R.K ≤ 12 * R.A ∧ (R.K + R.A) % 2 = 0 ∧
    R.fastWeight ≤ 4 * B)

theorem fastOK_valid (h : R.fastOK = true) : R.Valid := by
  obtain ⟨h1,h2,h3,h4,_⟩ := of_decide_eq_true h
  exact ⟨h1,h2,h3,h4⟩

private theorem fastE_eq (R : Row) :
    R.fastE = ceilFee ((D-R.g0)^2) (D^2) +
      ∑ h ∈ Icc 2 R.H, ∑ m ∈ range (min h (R.K-h*R.A) + 1),
        ceilFee (R.numerator h m) (denom h) := by
  have hf : R.fastE = charge R R.fastPacked := by
    unfold fastE
    cases R.fastPacked
    rfl
  have hi : Icc 2 R.H = (range (R.H+1)).filter (fun h => ¬ h < 2) := by
    ext h
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [hf, fastPacked_eq, charge, tally_eq, hi, sum_filter]
  simp only [forced_eq, tally_eq, numerator, digit, ite_not]

theorem cost_le (h : R.fastOK = true) : R.cost ≤ (R.fastE : ℝ) / 10^9 := by
  have hw : R.fastWeight ≤ 4 * B := (of_decide_eq_true h).2.2.2.2
  rw [fastWeight_eq] at hw
  rw [cost_eq (fastOK_valid h) hw, fastE_eq]
  simp only [Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
  refine add_le_add (ratio_le _ _ (by norm_num [D])) ?_
  refine sum_le_sum fun j _ => sum_le_sum fun _ _ => ratio_le _ _ ?_
  have hj : 0 < j.factorial := Nat.factorial_pos j
  unfold denom B D Q
  positivity

end Lin2.Tag.Row

end
