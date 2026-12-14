import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.GroupCyclic

namespace PrimeAP.Cyclo3
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.HistTile PrimePowerAP.ComponentCyclo PrimePowerAP.RamanujanWeights
open PrimeAP.Group3 PrimeAP.PackedPower3

abbrev PrimDiv3 (d : ℕ) :=
  d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 12 ∨
  d = 15 ∨ d = 16 ∨ d = 20 ∨ d = 21 ∨ d = 23 ∨ d = 28 ∨ d = 36 ∨ d = 40

def isDoubledOdd (d : ℕ) : Bool := decide (Nat.mod d 4 = 2)
def primDiv (d : ℕ) : ℕ := if isDoubledOdd d then d / 2 else d
def paritySign (neg : Bool) (c : ℕ) : ℤ := if neg && decide (Nat.mod c 2 = 1) then -1 else 1

def coordinateWord3 : ℕ → ℕ
  | 1 => ComponentCyclo.coordinateWord 1
  | 3 => ComponentCyclo.coordinateWord 3
  | 4 => ComponentCyclo.coordinateWord 4
  | 5 => ComponentCyclo.coordinateWord 5
  | 7 => ComponentCyclo.coordinateWord 7
  | 8 => 0x8040201008040201
  | 9 => ComponentCyclo.coordinateWord 9
  | 11 => 0x9000021000081000201000801002001008001020001080001200001
  | 12 => 0x880440220110408804102201
  | 15 => 0xa815000108810001088100280101004028010220400102204001142a0001
  | 16 => 0x8000400020001000080004000200010000800040002000100008000400020001
  | 20 => ComponentCyclo.coordinateWord 20
  | 21 => ComponentCyclo.coordinateWord 21
  | 23 => 0x9000000000021000000000081000000000201000000000801000000002001000000008001000000020001000000080001000000200001000000800001000002000001000008000001000020000001000080000001000200000001000800000001002000000001008000000001020000000001080000000001200000000001
  | 28 => 0x880000044000002200000110000040800008040000102000020100008008000400400020020001001000400080080004001000200200010080000804000040200002010000104000008800000410000022000001
  | 36 => 0x800800000400400000200200000100100000080080000040040000020020000010010000008008000004004000002002000001001000400000800800000400100000200200000100040000080080000040010000020020000010004000008008000004001000002002000001
  | 40 => 0x80800000004040000000202000000010100000000808000000040400000002020000000101000000400080000080004000001000200000200010000004000800000800040000010002000002000100008000008000400000400020000020001000001000080000080004000004000200000200010000010040000000808000000040100000002020000000100400000008080000000401000000020200000001
  | _ => 0

def phiWord3 : ℕ → ℕ
  | 1 => 0x2
  | 3 => 0x5
  | 4 => 0x1
  | 5 => 0x55
  | 7 => 0x555
  | 8 => 0x1
  | 9 => 0x41
  | 11 => 0x55555
  | 12 => 0x21
  | 15 => 0x8649
  | 16 => 0x1
  | 20 => 0x2121
  | 21 => 0x861249
  | 23 => 0x55555555555
  | 28 => 0x212121
  | 36 => 0x2001
  | 40 => 0x2010201
  | _ => 0

def ramWord3 : ℕ → ℕ
  | 1 => 0x21
  | 3 => 0x1f7e2
  | 4 => 0x81e822
  | 5 => 0x1f7df7e4
  | 7 => 0x1f7df7df7e6
  | 8 => 0x82081c820824
  | 9 => 0x2081d820760826
  | 11 => 0x1f7df7df7df7df7ea
  | 12 => 0x82281e81c81e822824
  | 15 => 0x2185e85c7a185e7217a1868
  | 16 => 0x820820820818820820820828
  | 20 => 0x82281e82281e81881e82281e822828
  | 21 => 0x2185e86179a85e8617a169e8617a186c
  | 23 => 0x1f7df7df7df7df7df7df7df7df7df7df7f6
  | 28 => 0x82281e82281e82281e81481e82281e82281e82282c
  | 36 => 0x82082082682082081a82082081482082081a82082082682082082c
  | 40 => 0x82082482081c82082482081c82081082081c82082482081c820824820830
  | _ => 0

def baseCoord3 (d r e : ℕ) : ℤ :=
  ComponentCyclo.digit (coordinateWord3 d) (r * d + Nat.mod e d)

def lowerCoeff3 (d r : ℕ) : ℤ :=
  ComponentCyclo.digit (phiWord3 d) r

def coord3 (d r c : ℕ) : ℤ :=
  paritySign (isDoubledOdd d) c * baseCoord3 (primDiv d) r c

def ramBase3 (d k : ℕ) : ℤ :=
  (((ramWord3 d >>> (6 * Nat.mod k d)) &&& 63 : ℕ) : ℤ) - 32

def ramCoeff3 (d k : ℕ) : ℤ :=
  paritySign (isDoubledOdd d) k * ramBase3 (primDiv d) k

def traceWeight3 (m d c j : ℕ) : ℤ :=
  paritySign (isDoubledOdd d) c * ramBase3 (primDiv d) (c + m - j)

def subMod (d c x : ℕ) : ℕ := Nat.mod (Nat.mod c d + d - Nat.mod x d) d

private def Recurrence3 (d : ℕ) : Prop :=
  0 < d ∧ 0 < d.totient ∧ d.totient ≤ d ∧
  (∀ r : Fin d.totient, baseCoord3 d r.val 0 = if r.val = 0 then 1 else 0) ∧
  (∀ e : Fin d, ∀ r : Fin d.totient,
    baseCoord3 d r.val (e.val + 1) =
      shifted (fun j => baseCoord3 d j e.val) r.val -
        lowerCoeff3 d r.val * baseCoord3 d (d.totient - 1) e.val) ∧
  (∀ k : Fin d, ramBase3 d k.val = RamanujanWeights.coefficient d k.val) ∧
  (∀ c : Fin d,
    ramBase3 d (subMod d c.val d.totient) +
      ∑ j ∈ range d.totient, ramBase3 d (subMod d c.val j) * lowerCoeff3 d j = 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem recurrence3 {d : ℕ} (hd : PrimDiv3 d) : Recurrence3 d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Recurrence3 <;> decide +kernel

private theorem nmod_mod (a n : ℕ) : Nat.mod (Nat.mod a n) n = Nat.mod a n := Nat.mod_mod a n
private theorem nmod_dvd {m d : ℕ} (a : ℕ) (hd : d ∣ m) : Nat.mod (Nat.mod a m) d = Nat.mod a d :=
  Nat.mod_mod_of_dvd a hd
private theorem nadd_mod (a b n : ℕ) : Nat.mod (a + b) n = Nat.mod (Nat.mod a n + Nat.mod b n) n :=
  Nat.add_mod a b n
private theorem nadd_mod_left (a b n : ℕ) : Nat.mod (Nat.mod a n + b) n = Nat.mod (a + b) n :=
  Nat.mod_add_mod a n b
private theorem nadd_self_mod (a n : ℕ) : Nat.mod (a + n) n = Nat.mod a n := Nat.add_mod_right a n
private theorem nmod_lt (a : ℕ) {n : ℕ} (hn : 0 < n) : Nat.mod a n < n := Nat.mod_lt a hn
private theorem nmod_lt_eq {a n : ℕ} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h

private theorem baseCoord3_mod_self (d r e : ℕ) : baseCoord3 d r (Nat.mod e d) = baseCoord3 d r e := by
  unfold baseCoord3; rw [nmod_mod]

private theorem baseCoord3_mod {m d : ℕ} (hd : d ∣ m) (r e : ℕ) :
    baseCoord3 d r (Nat.mod e m) = baseCoord3 d r e := by
  unfold baseCoord3; rw [nmod_dvd _ hd]

private theorem ramBase3_mod_self (d k : ℕ) : ramBase3 d (Nat.mod k d) = ramBase3 d k := by
  unfold ramBase3; rw [nmod_mod]

private theorem baseCoord3_next {d : ℕ} (hd : PrimDiv3 d) {r : ℕ} (hr : r < d.totient) (e : ℕ) :
    baseCoord3 d r (e + 1) =
      shifted (fun j => baseCoord3 d j e) r - lowerCoeff3 d r * baseCoord3 d (d.totient - 1) e := by
  have hrec := recurrence3 hd
  let a := Nat.mod e d
  have ha : a < d := nmod_lt e hrec.1
  have mod_step : Nat.mod (a + 1) d = Nat.mod (e + 1) d := (Nat.mod_modEq e d).add_right 1
  have eqn : baseCoord3 d r (a + 1) = baseCoord3 d r (e + 1) := by unfold baseCoord3; rw [mod_step]
  have h := hrec.2.2.2.2.1 ⟨a, ha⟩ ⟨r, hr⟩
  change baseCoord3 d r (a + 1) =
    shifted (fun j => baseCoord3 d j a) r - lowerCoeff3 d r * baseCoord3 d (d.totient - 1) a at h
  rw [eqn] at h
  dsimp only [a] at h
  simpa only [baseCoord3_mod_self] using h

private theorem baseCoord3_init {d : ℕ} (hd : PrimDiv3 d) :
    ∀ e < d.totient, ∀ r < d.totient, baseCoord3 d r e = if r = e then 1 else 0 := by
  have hrec := recurrence3 hd
  intro e
  induction e with
  | zero =>
    intro _ r hr
    exact hrec.2.2.2.1 ⟨r, hr⟩
  | succ e ih =>
    intro he r hr
    rw [baseCoord3_next hd hr e]
    have htop : baseCoord3 d (d.totient - 1) e = 0 := by
      rw [ih (by omega) (d.totient - 1) (by omega)]
      exact ite_eq_right (by omega)
    rw [htop, mul_zero, sub_zero]
    unfold shifted
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [ite_eq_right hr0]; dsimp only; rw [ih (by omega) (r - 1) (by omega)]
      by_cases hre : r = e + 1
      · simp [hre]
      · have hne : r - 1 ≠ e := by omega
        simp [hre, hne]

private def stepLin (d : ℕ) (v : ℕ → ℤ) (r : ℕ) : ℤ :=
  shifted v r - lowerCoeff3 d r * v (d.totient - 1)

private theorem stepLin_zero (d r : ℕ) : stepLin d (fun _ => 0) r = 0 := by
  unfold stepLin shifted; split_ifs <;> ring

private theorem stepLin_add (d : ℕ) (f g : ℕ → ℤ) (r : ℕ) :
    stepLin d (fun j => f j + g j) r = stepLin d f r + stepLin d g r := by
  unfold stepLin shifted; split_ifs <;> ring

private theorem stepLin_mul (d : ℕ) (f : ℕ → ℤ) (c : ℤ) (r : ℕ) :
    stepLin d (fun j => f j * c) r = stepLin d f r * c := by
  unfold stepLin shifted; split_ifs <;> ring

private theorem stepLin_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) (r : ℕ) :
    stepLin d (fun j => ∑ i ∈ s, f i j) r = ∑ i ∈ s, stepLin d (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stepLin_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [stepLin_add, ih]

private theorem baseCoord3_annihilate {d : ℕ} (hd : PrimDiv3 d) (e : ℕ) :
    ∀ r < d.totient,
      baseCoord3 d r (e + d.totient) +
        ∑ i ∈ range d.totient, baseCoord3 d r (e + i) * lowerCoeff3 d i = 0 := by
  have hrec := recurrence3 hd
  have hp : 0 < d.totient := hrec.2.1
  induction e with
  | zero =>
    intro r hr
    have hh : baseCoord3 d r d.totient = -lowerCoeff3 d r := by
      have hsub : d.totient = (d.totient - 1) + 1 := by omega
      conv_lhs => rw [hsub]
      rw [baseCoord3_next hd hr (d.totient - 1)]
      have htop : baseCoord3 d (d.totient - 1) (d.totient - 1) = 1 := by
        rw [baseCoord3_init hd (d.totient - 1) (by omega) (d.totient - 1) (by omega)]; simp
      have hsh : shifted (fun j => baseCoord3 d j (d.totient - 1)) r = 0 := by
        unfold shifted
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [ite_eq_right hr0]; dsimp only; rw [baseCoord3_init hd (d.totient - 1) (by omega) (r - 1) (by omega)]
          exact ite_eq_right (by omega)
      rw [htop, hsh]; ring
    simp only [Nat.zero_add, hh]
    rw [sum_eq_single r]
    · rw [baseCoord3_init hd r hr r hr]; simp
    · intro i hi hne
      rw [baseCoord3_init hd i (mem_range.mp hi) r hr, ite_eq_right (Ne.symm hne), zero_mul]
    · intro hnot; exact (hnot (mem_range.mpr hr)).elim
  | succ e ih =>
    intro r hr
    have hstep (k : ℕ) : baseCoord3 d r (e + 1 + k) = stepLin d (fun j => baseCoord3 d j (e + k)) r := by
      rw [show e + 1 + k = (e + k) + 1 by omega]
      exact baseCoord3_next hd hr (e + k)
    rw [hstep d.totient]
    have hsum : (∑ i ∈ range d.totient, baseCoord3 d r (e + 1 + i) * lowerCoeff3 d i) =
        stepLin d (fun j => ∑ i ∈ range d.totient, baseCoord3 d j (e + i) * lowerCoeff3 d i) r := by
      rw [stepLin_sum]
      apply sum_congr rfl; intro i _
      rw [stepLin_mul, hstep i]
    rw [hsum, ← stepLin_add]
    have hzero : ∀ j < d.totient,
        baseCoord3 d j (e + d.totient) + ∑ i ∈ range d.totient, baseCoord3 d j (e + i) * lowerCoeff3 d i = 0 := ih
    unfold stepLin shifted
    dsimp only
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0, hzero (d.totient - 1) (by omega)]; ring
    · rw [ite_eq_right hr0, hzero (r - 1) (by omega), hzero (d.totient - 1) (by omega)]; ring

private theorem sum_shifted_split (h : ℕ) (hp : 0 < h) (g : ℕ → ℤ) (v : ℕ → ℤ) :
    (∑ i ∈ range h, g i * shifted v i) = ∑ k ∈ range (h - 1), g (k + 1) * v k := by
  have hsplit : h = (h - 1) + 1 := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_succ']
  simp only [shifted, ite_true, mul_zero, add_zero]
  apply sum_congr rfl; intro k _
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]

private theorem baseExpand3 {d : ℕ} (hd : PrimDiv3 d) {r : ℕ} (hr : r < d.totient) (a : ℕ) :
    ∀ b : ℕ, baseCoord3 d r (a + b) = ∑ i ∈ range d.totient, baseCoord3 d r (i + b) * baseCoord3 d i a := by
  have hrec := recurrence3 hd
  have hp : 0 < d.totient := hrec.2.1
  induction a with
  | zero =>
    intro b
    rw [Nat.zero_add, sum_eq_single 0]
    · rw [baseCoord3_init hd 0 hp 0 hp]; simp
    · intro i hi hne
      rw [baseCoord3_init hd 0 hp i (mem_range.mp hi), ite_eq_right hne, mul_zero]
    · intro hnot; exact (hnot (mem_range.mpr hp)).elim
  | succ a ih =>
    intro b
    have hrew : (∑ i ∈ range d.totient, baseCoord3 d r (i + b) * baseCoord3 d i (a + 1)) =
        (∑ i ∈ range d.totient, baseCoord3 d r (i + b) * shifted (fun j => baseCoord3 d j a) i) -
        (∑ i ∈ range d.totient, baseCoord3 d r (i + b) * lowerCoeff3 d i) * baseCoord3 d (d.totient - 1) a := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply sum_congr rfl; intro i hi
      rw [baseCoord3_next hd (mem_range.mp hi) a]; ring
    rw [hrew, sum_shifted_split d.totient hp]
    have hann := baseCoord3_annihilate hd b r hr
    have hneg : -(∑ i ∈ range d.totient, baseCoord3 d r (i + b) * lowerCoeff3 d i) =
        baseCoord3 d r (b + d.totient) := by
      have hcomm : (∑ i ∈ range d.totient, baseCoord3 d r (i + b) * lowerCoeff3 d i) =
          ∑ i ∈ range d.totient, baseCoord3 d r (b + i) * lowerCoeff3 d i :=
        sum_congr rfl fun i _ => by rw [Nat.add_comm i b]
      linarith only [hann, hcomm]
    have hcomb : (∑ k ∈ range (d.totient - 1), baseCoord3 d r (k + 1 + b) * baseCoord3 d k a) -
        (∑ i ∈ range d.totient, baseCoord3 d r (i + b) * lowerCoeff3 d i) * baseCoord3 d (d.totient - 1) a =
        ∑ k ∈ range d.totient, baseCoord3 d r (k + (b + 1)) * baseCoord3 d k a := by
      have hsp : d.totient = (d.totient - 1) + 1 := by omega
      conv_rhs => rw [hsp, Finset.sum_range_succ]
      have hfirst : (∑ k ∈ range (d.totient - 1), baseCoord3 d r (k + 1 + b) * baseCoord3 d k a) =
          ∑ k ∈ range (d.totient - 1), baseCoord3 d r (k + (b + 1)) * baseCoord3 d k a :=
        sum_congr rfl fun k _ => by rw [show k + 1 + b = k + (b + 1) by omega]
      have hlast : baseCoord3 d r (d.totient - 1 + (b + 1)) = baseCoord3 d r (b + d.totient) := by
        rw [show d.totient - 1 + (b + 1) = b + d.totient by omega]
      rw [hfirst, hlast, ← hneg]; ring
    rw [hcomb, ← ih (b + 1), show a + 1 + b = a + (b + 1) by omega]

theorem baseMult3 {d : ℕ} (hd : PrimDiv3 d) {r : ℕ} (hr : r < d.totient) (a b : ℕ) :
    baseCoord3 d r (a + b) =
      ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
        baseCoord3 d r (i + j) * baseCoord3 d i a * baseCoord3 d j b := by
  rw [baseExpand3 hd hr a b]
  apply sum_congr rfl; intro i _
  rw [Nat.add_comm i b, baseExpand3 hd hr b i, Finset.sum_mul]
  apply sum_congr rfl; intro j _
  rw [Nat.add_comm j i]; ring

private theorem subMod_zero {d : ℕ} (hd : 0 < d) (c : ℕ) : subMod d c 0 = Nat.mod c d := by
  unfold subMod
  change (c % d + d - 0 % d) % d = c % d
  rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]

private theorem subMod_step {d : ℕ} (hd : 0 < d) (c x : ℕ) :
    subMod d (subMod d c 1) x = subMod d c (x + 1) := by
  unfold subMod
  change ((c % d + d - 1 % d) % d % d + d - x % d) % d = (c % d + d - (x + 1) % d) % d
  rw [Nat.mod_mod]
  have hmc := Nat.mod_lt c hd
  have hmx := Nat.mod_lt x hd
  have hmx1 := Nat.mod_lt (x + 1) hd
  have hm1 := Nat.mod_lt 1 hd
  have eqx : (x + 1) % d = (x % d + 1 % d) % d := Nat.add_mod x 1 d
  change (c % d + d - 1 % d) % d + d - x % d ≡ c % d + d - (x + 1) % d [MOD d]
  apply Nat.ModEq.add_right_cancel' (x % d + 1 % d)
  calc
    ((c % d + d - 1 % d) % d + d - x % d) + (x % d + 1 % d)
        = ((c % d + d - 1 % d) % d + d) + 1 % d := by omega
    _ ≡ (c % d + d - 1 % d) % d + 1 % d [MOD d] :=
        Nat.ModEq.add_right (1 % d) (Nat.add_mod_right _ d)
    _ ≡ (c % d + d - 1 % d) + 1 % d [MOD d] :=
        (Nat.mod_modEq _ d).add_right _
    _ = c % d + d := by omega
    _ = (c % d + d - (x + 1) % d) + (x + 1) % d := by omega
    _ ≡ (c % d + d - (x + 1) % d) + (x % d + 1 % d) [MOD d] := by
        rw [eqx]; exact (Nat.mod_modEq (x % d + 1 % d) d).add_left _

theorem baseTrace3 {d : ℕ} (hd : PrimDiv3 d) (c b : ℕ) :
    ramBase3 d (subMod d c b) =
      ∑ j ∈ range d.totient, ramBase3 d (subMod d c j) * baseCoord3 d j b := by
  have hrec := recurrence3 hd
  have hd0 : 0 < d := hrec.1
  have hp : 0 < d.totient := hrec.2.1
  induction b generalizing c with
  | zero =>
    rw [sum_eq_single 0]
    · rw [baseCoord3_init hd 0 hp 0 hp]; simp
    · intro j hj hne
      rw [baseCoord3_init hd 0 hp j (mem_range.mp hj), ite_eq_right hne, mul_zero]
    · intro hnot; exact (hnot (mem_range.mpr hp)).elim
  | succ b ih =>
    have hrew : (∑ j ∈ range d.totient, ramBase3 d (subMod d c j) * baseCoord3 d j (b + 1)) =
        (∑ j ∈ range d.totient, ramBase3 d (subMod d c j) * shifted (fun i => baseCoord3 d i b) j) -
        (∑ j ∈ range d.totient, ramBase3 d (subMod d c j) * lowerCoeff3 d j) * baseCoord3 d (d.totient - 1) b := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply sum_congr rfl; intro j hj
      rw [baseCoord3_next hd (mem_range.mp hj) b]; ring
    rw [hrew, sum_shifted_split d.totient hp]
    have hann := hrec.2.2.2.2.2.2 ⟨Nat.mod c d, nmod_lt c hd0⟩
    have hsm (x : ℕ) : subMod d (Nat.mod c d) x = subMod d c x := by
      unfold subMod; rw [nmod_mod]
    simp only [hsm] at hann
    have hneg : -(∑ j ∈ range d.totient, ramBase3 d (subMod d c j) * lowerCoeff3 d j) =
        ramBase3 d (subMod d c d.totient) := by linarith only [hann]
    have hcomb : (∑ k ∈ range (d.totient - 1), ramBase3 d (subMod d c (k + 1)) * baseCoord3 d k b) -
        (∑ j ∈ range d.totient, ramBase3 d (subMod d c j) * lowerCoeff3 d j) * baseCoord3 d (d.totient - 1) b =
        ∑ k ∈ range d.totient, ramBase3 d (subMod d (subMod d c 1) k) * baseCoord3 d k b := by
      have hsp : d.totient = (d.totient - 1) + 1 := by omega
      conv_rhs => rw [hsp, Finset.sum_range_succ]
      have hfirst : (∑ k ∈ range (d.totient - 1), ramBase3 d (subMod d c (k + 1)) * baseCoord3 d k b) =
          ∑ k ∈ range (d.totient - 1), ramBase3 d (subMod d (subMod d c 1) k) * baseCoord3 d k b :=
        sum_congr rfl fun k _ => by rw [subMod_step hd0 c k]
      have hlast : subMod d (subMod d c 1) (d.totient - 1) = subMod d c d.totient := by
        rw [subMod_step hd0 c (d.totient - 1), show d.totient - 1 + 1 = d.totient by omega]
      rw [hfirst, hlast, ← hneg]; ring
    rw [hcomb, ← ih (subMod d c 1), subMod_step hd0 c b]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem doubled_ram :
    ∀ d ∈ [2, 6, 10, 14, 18, 22, 30, 42, 46],
      ∀ k : Fin d, paritySign true k.val * ramBase3 (d / 2) k.val = RamanujanWeights.coefficient d k.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem good_div_facts {q : ℕ} (hm : Good q) :
    (∀ d ∈ (size q).divisors,
      PrimDiv3 (primDiv d) ∧ (primDiv d).totient = d.totient ∧ primDiv d ∣ size q ∧
      (isDoubledOdd d = true → d ∈ [2, 6, 10, 14, 18, 22, 30, 42, 46] ∧ 2 ∣ size q ∧ 2 ∣ d)) ∧
    (∀ k : Fin (size q),
      (∑ d ∈ (size q).divisors, ramCoeff3 d k.val) = if k.val = 0 then (size q : ℤ) else 0) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem primDiv_spec {q d : ℕ} (hm : Good q) (hd : d ∣ size q) :
    PrimDiv3 (primDiv d) ∧ (primDiv d).totient = d.totient ∧ primDiv d ∣ size q ∧
    (isDoubledOdd d = true → d ∈ [2, 6, 10, 14, 18, 22, 30, 42, 46] ∧ 2 ∣ size q ∧ 2 ∣ d) :=
  (good_div_facts hm).1 d (Nat.mem_divisors.mpr ⟨hd, (size_pos hm).ne'⟩)

private theorem paritySign_mod2 (neg : Bool) (a : ℕ) :
    paritySign neg (Nat.mod a 2) = paritySign neg a := by
  unfold paritySign; rw [nmod_mod]

private theorem paritySign_add (neg : Bool) (a b : ℕ) :
    paritySign neg (a + b) = paritySign neg a * paritySign neg b := by
  have ha := nmod_lt a (by decide : 0 < 2)
  have hb := nmod_lt b (by decide : 0 < 2)
  rw [← paritySign_mod2 neg (a + b), nadd_mod]
  rw [← paritySign_mod2 neg a, ← paritySign_mod2 neg b]
  unfold paritySign
  cases neg <;> interval_cases (Nat.mod a 2) <;> interval_cases (Nat.mod b 2) <;> decide

private theorem paritySign_sub_mod {m : ℕ} (h2 : 2 ∣ m) (c b : ℕ) (hc : c < m) (hb : b < m) :
    paritySign true (Nat.mod (c + m - b) m) = paritySign true c * paritySign true b := by
  rw [← paritySign_mod2 true (Nat.mod (c + m - b) m), nmod_dvd _ h2]
  have h1 : Nat.mod (c + m - b) 2 = Nat.mod (c + b) 2 := by
    change (c + m - b) % 2 = (c + b) % 2
    obtain ⟨k, rfl⟩ := h2; omega
  rw [h1, paritySign_mod2, paritySign_add]

private theorem ramanujan_mod_dvd (d x : ℕ) :
    RamanujanWeights.coefficient d x = RamanujanWeights.coefficient d (Nat.mod x d) := by
  unfold RamanujanWeights.coefficient
  have hg : Nat.gcd d x = Nat.gcd d (Nat.mod x d) := (Nat.gcd_rec d x).trans (Nat.gcd_comm _ d)
  rw [hg]

theorem ramCoeff3_eq {q d : ℕ} (hm : Good q) (hd : d ∣ size q) (k : ℕ) :
    ramCoeff3 d k = RamanujanWeights.coefficient d k := by
  obtain ⟨hp, _, _, hdoub⟩ := primDiv_spec hm hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (size_pos hm)
  cases hio : isDoubledOdd d
  · have hpd : primDiv d = d := by unfold primDiv; simp [hio]
    unfold ramCoeff3 paritySign
    simp only [hio, Bool.false_and, Bool.false_eq_true, ite_false, one_mul, hpd]
    rw [← ramBase3_mod_self, ramanujan_mod_dvd]
    rw [hpd] at hp
    exact (recurrence3 hp).2.2.2.2.2.1 ⟨Nat.mod k d, nmod_lt k hd0⟩
  · obtain ⟨hmem, _, h2d⟩ := hdoub hio
    have hpd : primDiv d = d / 2 := by unfold primDiv; simp [hio]
    unfold ramCoeff3
    rw [hio, hpd, ramanujan_mod_dvd]
    have hdk : ramBase3 (d / 2) k = ramBase3 (d / 2) (Nat.mod k d) := by
      unfold ramBase3; rw [nmod_dvd k (Nat.div_dvd_of_dvd h2d)]
    have hpk : paritySign true k = paritySign true (Nat.mod k d) := by
      rw [← paritySign_mod2 true (Nat.mod k d), nmod_dvd k h2d, paritySign_mod2]
    rw [hdk, hpk]
    exact doubled_ram d hmem ⟨Nat.mod k d, nmod_lt k hd0⟩

theorem diag3 {q c b : ℕ} (hm : Good q) (hc : c < size q) (hb : b < size q) :
    (∑ d ∈ (size q).divisors, RamanujanWeights.entry (size q) d c b) =
      if c = b then (size q : ℤ) else 0 := by
  let m := size q
  have hm0 : 0 < m := size_pos hm
  have hdiff : diff m c b < m := nmod_lt _ hm0
  have heq : (∑ d ∈ m.divisors, RamanujanWeights.entry m d c b) =
      ∑ d ∈ m.divisors, ramCoeff3 d (diff m c b) :=
    sum_congr rfl fun d hd => (ramCoeff3_eq hm (Nat.dvd_of_mem_divisors hd) _).symm
  rw [heq, (good_div_facts hm).2 ⟨diff m c b, hdiff⟩]
  have hzero : diff m c b = 0 ↔ c = b := by
    unfold diff
    have hlt : c + m - b < m + m := by omega
    have fold (x : ℕ) (hx : x < m + m) : Nat.mod x m = if x < m then x else x - m := by
      split_ifs with h
      · exact nmod_lt_eq h
      · have e : x = (x - m) + m := by omega
        rw [show Nat.mod x m = Nat.mod ((x - m) + m) m by rw [← e], nadd_self_mod, nmod_lt_eq (by omega)]
    rw [fold (c + m - b) hlt]
    split_ifs <;> omega
  by_cases hcb : c = b
  · rw [ite_eq_left (hzero.mpr hcb), ite_eq_left hcb]
  · rw [ite_eq_right (mt hzero.mp hcb), ite_eq_right hcb]

private theorem entry_subMod {m d c b : ℕ} (hd : d ∣ m) (hc : c < m) (hb : b < m) :
    Nat.mod (diff m c b) d = subMod d c b := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  unfold diff subMod
  rw [nmod_dvd _ hd]
  obtain ⟨k, rfl⟩ := hd
  have hmod_b : Nat.mod b d < d := nmod_lt b hd0
  have eq1 : Nat.mod ((c + d * k - b) + b) d = Nat.mod c d := by
    change ((c + d * k - b) + b) % d = c % d
    rw [show c + d * k - b + b = c + d * k by omega, Nat.add_mul_mod_self_left]
  have eq2 : Nat.mod ((Nat.mod c d + d - Nat.mod b d) + Nat.mod b d) d = Nat.mod c d := by
    rw [show Nat.mod c d + d - Nat.mod b d + Nat.mod b d = Nat.mod c d + d by omega, nadd_self_mod, nmod_mod]
  have l1 := nmod_lt (c + d * k - b) hd0
  have l2 := nmod_lt (Nat.mod c d + d - Nat.mod b d) hd0
  set u := Nat.mod (c + d * k - b) d
  set v := Nat.mod (Nat.mod c d + d - Nat.mod b d) d
  set r := Nat.mod b d
  have h_ur : Nat.mod (u + r) d = Nat.mod c d := by dsimp [u, r]; rw [← nadd_mod, eq1]
  have h_vr : Nat.mod (v + r) d = Nat.mod c d := by dsimp [v, r]; rw [nadd_mod_left, eq2]
  have fold (x : ℕ) (hx : x < d + d) : Nat.mod x d = if x < d then x else x - d := by
    split_ifs with h
    · exact nmod_lt_eq h
    · have e : x = (x - d) + d := by omega
      rw [show Nat.mod x d = Nat.mod ((x - d) + d) d by rw [← e], nadd_self_mod, nmod_lt_eq (by omega)]
  have hu' := fold (u + r) (by omega)
  have hv' := fold (v + r) (by omega)
  rw [h_ur] at hu'; rw [h_vr] at hv'
  split_ifs at hu' hv' <;> omega

structure Table3 (q d : ℕ) where
  coord : ℕ → ℕ → ℤ
  mult : ∀ r < (primDiv d).totient, ∀ a < size q, ∀ b < size q,
    coord r (op q a b) =
      ∑ i ∈ range (primDiv d).totient, ∑ j ∈ range (primDiv d).totient,
        baseCoord3 (primDiv d) r (i + j) * coord i a * coord j b
  trace : ∀ c < size q, ∀ b < size q,
    RamanujanWeights.entry (size q) d c b =
      ∑ j ∈ range (primDiv d).totient, traceWeight3 (size q) d c j * coord j b

def table3 {q d : ℕ} (hm : Good q) (hd : d ∣ size q) : Table3 q d where
  coord := coord3 d
  mult := by
    obtain ⟨hp, _, hpdvd, hdoub⟩ := primDiv_spec hm hd
    intro r hr a _ b _
    unfold coord3 op
    have hps : paritySign (isDoubledOdd d) (Nat.mod (a + b) (size q)) =
        paritySign (isDoubledOdd d) a * paritySign (isDoubledOdd d) b := by
      cases hio : isDoubledOdd d
      · simp [paritySign]
      · obtain ⟨_, h2m, _⟩ := hdoub hio
        rw [← paritySign_mod2 true (Nat.mod (a + b) (size q)), nmod_dvd _ h2m, paritySign_mod2, paritySign_add]
    rw [hps, baseCoord3_mod hpdvd, baseMult3 hp hr a b]
    simp only [Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  trace := by
    obtain ⟨hp, _, hpdvd, hdoub⟩ := primDiv_spec hm hd
    have hm0 : 0 < size q := size_pos hm
    have hpd_le : (primDiv d).totient ≤ size q :=
      (Nat.totient_le _).trans (Nat.le_of_dvd hm0 hpdvd)
    intro c hc b hb
    unfold RamanujanWeights.entry
    rw [← ramCoeff3_eq hm hd (diff (size q) c b)]
    unfold ramCoeff3 traceWeight3 coord3
    have hps : paritySign (isDoubledOdd d) (diff (size q) c b) =
        paritySign (isDoubledOdd d) c * paritySign (isDoubledOdd d) b := by
      cases hio : isDoubledOdd d
      · simp [paritySign]
      · obtain ⟨_, h2m, _⟩ := hdoub hio
        exact paritySign_sub_mod h2m c b hc hb
    have hrb : ramBase3 (primDiv d) (diff (size q) c b) = ramBase3 (primDiv d) (subMod (primDiv d) c b) := by
      rw [← ramBase3_mod_self, entry_subMod hpdvd hc hb]
    rw [hps, hrb, baseTrace3 hp c b, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro j hj
    have hj_lt : j < size q := (mem_range.mp hj).trans_le hpd_le
    have hrbj : ramBase3 (primDiv d) (c + size q - j) = ramBase3 (primDiv d) (subMod (primDiv d) c j) := by
      rw [← ramBase3_mod_self, ← nmod_dvd (c + size q - j) hpdvd]
      change ramBase3 (primDiv d) (Nat.mod (diff (size q) c j) (primDiv d)) = _
      rw [entry_subMod hpdvd hc hj_lt]
    rw [hrbj]; ring

noncomputable def signedPoly3 {q d : ℕ} (A : Table3 q d) (j k : ℕ) : ℤ[X] :=
  ∑ v : Tuple HistTile.bound k,
    if (product v).Coprime q then C (A.coord j (cls q (product v))) * X ^ index (bin3 q) v else 0

private theorem interchange3 {α β γ δ : Type*} {R : Type*} [AddCommMonoid R]
    (I : Finset α) (J : Finset β) (U : Finset γ) (V : Finset δ) (f : α → β → γ → δ → R) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V, f i j u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ I, ∑ j ∈ J, f i j u v := by
  calc
    _ = ∑ i ∈ I, ∑ u ∈ U, ∑ v ∈ V, ∑ j ∈ J, f i j u v := by
      apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro u _; exact sum_comm
    _ = ∑ u ∈ U, ∑ i ∈ I, ∑ v ∈ V, ∑ j ∈ J, f i j u v := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

theorem signedPoly3_add {q d r : ℕ} (hm : Good q) (A : Table3 q d)
    (hr : r < (primDiv d).totient) (a b : ℕ) :
    signedPoly3 A r (a + b) =
      ∑ i ∈ range (primDiv d).totient, ∑ j ∈ range (primDiv d).totient,
        C (baseCoord3 (primDiv d) r (i + j)) * (signedPoly3 A i a * signedPoly3 A j b) := by
  classical
  unfold signedPoly3
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom HistTile.bound) a b)
    (fun t : Tuple HistTile.bound (a + b) =>
      (if (product t).Coprime q then C (A.coord r (cls q (product t))) * X ^ index (bin3 q) t else 0 : ℤ[X])),
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [interchange3 (range (primDiv d).totient) (range (primDiv d).totient)
    (univ : Finset (Tuple HistTile.bound a)) (univ : Finset (Tuple HistTile.bound b))]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  have hp : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hl : index (bin3 q) (Fin.append u v) = index (bin3 q) u + index (bin3 q) v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  change (if (product (Fin.append u v)).Coprime q then
    C (A.coord r (cls q (product (Fin.append u v)))) * X ^ index (bin3 q) (Fin.append u v) else 0) = _
  rw [hp, hl]
  by_cases huc : (product u).Coprime q
  · by_cases hvc : (product v).Coprime q
    · have huv : (product u * product v).Coprime q := Nat.Coprime.mul_left huc hvc
      have hu := (cls_spec hm huc).1
      have hv := (cls_spec hm hvc).1
      simp only [ite_eq_left huc, ite_eq_left hvc, ite_eq_left huv]
      rw [cls_mul hm huc hvc, A.mult r hr _ hu _ hv, pow_add]
      simp only [map_sum, map_mul, Finset.sum_mul]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
    · have huv : ¬(product u * product v).Coprime q := fun h => hvc (Nat.coprime_mul_iff_left.mp h).2
      simp only [ite_eq_right hvc, ite_eq_right huv, mul_zero, sum_const_zero]
  · have huv : ¬(product u * product v).Coprime q := fun h => huc (Nat.coprime_mul_iff_left.mp h).1
    simp only [ite_eq_right huc, ite_eq_right huv, zero_mul, mul_zero, sum_const_zero]

theorem signedPoly3_forward {q d : ℕ} (hm : Good q) (A : Table3 q d) (j k : ℕ) :
    signedPoly3 A j k = ∑ c ∈ range (size q), C (A.coord j c) * (CP3 q k c).map (Nat.castRingHom ℤ) := by
  classical
  unfold signedPoly3 CP3 tuplePoly3
  simp only [Polynomial.map_sum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  by_cases hvc : (product v).Coprime q
  · rw [ite_eq_left hvc, sum_eq_single (cls q (product v))]
    · rw [ite_eq_left ⟨hvc, rfl⟩, Polynomial.map_pow, Polynomial.map_X]
    · intro c _ unequal
      rw [ite_eq_right (fun p => unequal p.2.symm), Polynomial.map_zero, mul_zero]
    · intro h; exact (h (mem_range.mpr (cls_spec hm hvc).1)).elim
  · rw [ite_eq_right hvc]
    symm; apply sum_eq_zero; intro c _
    rw [ite_eq_right (fun p => hvc p.1), Polynomial.map_zero, mul_zero]

theorem trace_poly3 {q d c : ℕ} (hm : Good q) (A : Table3 q d) (hc : c < size q) (k : ℕ) :
    (∑ j ∈ range (primDiv d).totient, C (traceWeight3 (size q) d c j) * signedPoly3 A j k) =
      ∑ b ∈ range (size q), C (RamanujanWeights.entry (size q) d c b) * (CP3 q k b).map (Nat.castRingHom ℤ) := by
  simp only [signedPoly3_forward hm, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, A.trace c hc b (mem_range.mp hb)]

end PrimeAP.Cyclo3

namespace PrimeAP.Plans3A
open Finset PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.IntegerMixer
open PrimeAP.Cyclo3

def readWeight3 (wbits mag mask t : ℕ) (neg : Bool) : ℕ :=
  if mask.testBit t == neg then (mag >>> (wbits * t)) &&& ((1 <<< wbits) - 1) else 0

private def rowSum (w : ℕ → ℕ) (e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | t + 1, acc => rowSum w e t (acc + w t * t ^ e)

private theorem rowSum_eq (w : ℕ → ℕ) (e k acc : ℕ) :
    rowSum w e k acc = acc + ∑ t ∈ range k, w t * t ^ e := by
  induction k generalizing acc with
  | zero => simp [rowSum]
  | succ k ih => rw [rowSum, ih, sum_range_succ]; omega

def checkMixerRow (m den : ℕ) (up down : ℕ → ℕ) (H : ℕ → ℤ) : ℕ → Bool
  | 0 => true
  | e + 1 =>
    decide ((rowSum up e m 0 : ℤ) - (rowSum down e m 0 : ℤ) = (den : ℤ) * H e) &&
    checkMixerRow m den up down H e

def checkMixerAll (h m den : ℕ) (up down : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℤ) : Bool :=
  (List.range h).all fun r => checkMixerRow m den (up r) (down r) (H r) m

private theorem checkMixerRow_sound {m den : ℕ} {up down : ℕ → ℕ} {H : ℕ → ℤ} {k : ℕ}
    (hok : checkMixerRow m den up down H k = true) :
    ∀ e < k, (weighted m up (fun t => t ^ e) : ℤ) - (weighted m down (fun t => t ^ e) : ℤ) = (den : ℤ) * H e := by
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    simp only [checkMixerRow, Bool.and_eq_true, decide_eq_true_eq] at hok
    intro e he
    by_cases h : e = k
    · subst h
      have hu := rowSum_eq up e m 0
      have hd := rowSum_eq down e m 0
      simp only [Nat.zero_add] at hu hd
      simpa only [weighted, ← hu, ← hd] using hok.1
    · exact ih hok.2 e (by omega)

theorem checkMixerAll_sound {h m den : ℕ} {up down : ℕ → ℕ → ℕ} {H : ℕ → ℕ → ℤ}
    (hok : checkMixerAll h m den up down H = true) :
    ∀ r < h, ∀ e < m,
      (weighted m (up r) (fun t => t ^ e) : ℤ) - (weighted m (down r) (fun t => t ^ e) : ℤ) = (den : ℤ) * H r e := by
  intro r hr
  exact checkMixerRow_sound (List.all_eq_true.mp hok r (List.mem_range.mpr hr))

private def mag8 : ℕ → ℕ
  | 0 => 0x55023a06450974080703a20221
  | 1 => 0x690300098d115813fb106806cf
  | 2 => 0x11107921725279c291318720657
  | 3 => 0xe1061811fd1d101b030d9802df
  | _ => 0
private def mask8 : ℕ → ℕ
  | 0 => 0x54
  | 1 => 0x55
  | 2 => 0x2a
  | 3 => 0x55
  | _ => 0
private def up8 (r t : ℕ) := readWeight3 16 (mag8 r) (mask8 r) t false
private def down8 (r t : ℕ) := readWeight3 16 (mag8 r) (mask8 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok8 : checkMixerAll 4 7 720 up8 down8 (baseCoord3 8) = true := by
  decide +kernel
def plan8 : IntegerMixer.Mixer (Nat.totient 8) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord3 8
  up := up8
  down := down8
  basis r hr e he := by
    have hphi : Nat.totient 8 = 4 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok8 r hr e he

private def mag12 : ℕ → ℕ
  | 0 => 0x56024006540988081603a80220
  | 1 => 0x690300098d115813fb106806cf
  | 2 => 0x16709d21d79312431291c1a0707
  | 3 => 0xf0067812fc1e781c200e1002f4
  | _ => 0
private def mask12 : ℕ → ℕ
  | 0 => 0x54
  | 1 => 0x55
  | 2 => 0x2a
  | 3 => 0x55
  | _ => 0
private def up12 (r t : ℕ) := readWeight3 16 (mag12 r) (mask12 r) t false
private def down12 (r t : ℕ) := readWeight3 16 (mag12 r) (mask12 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok12 : checkMixerAll 4 7 720 up12 down12 (baseCoord3 12) = true := by
  decide +kernel
def plan12 : IntegerMixer.Mixer (Nat.totient 12) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord3 12
  up := up12
  down := down12
  basis r hr e he := by
    have hphi : Nat.totient 12 = 4 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok12 r hr e he

private def mag16 : ℕ → ℕ
  | 0 => 0x80c7e3900007676976a00032b756b89000d657f3b5c002709145b3d0052fa5c65ce0084bb696c1d00a259a7396800989fd897ab006dc522a726003b7823dc3b001789ba64fc00066f5d1f1f0001167849e200143645a421
  | 1 => 0x1722a702b0015cd67d018009989d9e59b029e0d2353d807eb1ff0500711994454a8e01db3abcab76726ccd90a39b0279d8b20d1211fb2d6c009d813d0eb9ca851099c3c3febf8039add0f3b6d011c0e4743b00041fda52ded
  | 2 => 0x49c3f9fd7004563d148d601e7a2a7c923084ac8282dec1902f77e6d2b3762b3b6b8ba5d0cd69ae07778d75e7c35a87a6a23957c5560dfbfcd05ea3b8df7d0fad91c12ce3475ac09ed26540be9027fd0c13f46005b4e33e64d
  | 3 => 0x631484e2d005cfdc554e0028bc37b97050b0c66b1c0b0213361be8231492efc3d5df07a40308675199d9a6f0ac0609e1b5e8982277b6ec39d33404a5db447a20f21eacbdcfff00b43d30f68bb027e761558f0004868655693
  | 4 => 0x4bacb37750046d30f2f5201eec760d945085ae994d97c18fe150ce6a936c90c074bf65ae40d8703297428bb5c44e873363508d75f5890542d2ade34309ffdf8af170336be085c073ca47b2ec301773f75631a0025302636a3
  | 5 => 0x251867ff1002299c585f800f0c72f0c39040c241187d80c0ab80979451a39f1a554c02b2af8577cdd36a0ae6b75303580ef3458732873a4886bf8174e295b6aab09f46a87e27802fdbc8d1e97009162a199d0000d31665bff
  | 6 => 0xc6d92201000b8bd53162004ffb59a34901565f681db403f4581ed315088cb56d1f7e0df2f06c356d1176831e8d5810e0421622a30c8b55fd673e0711fff8935b02ef46564eb400d9696aca87002750f76e2200035adcd1af
  | 7 => 0x2f24d5b10002b98ea2f00012c6c31329004fe498e96000ea9821b50501f7189af690032cfd7c6f4d03ee3b08a54003bf19b4423302bd0c2d47100183125dd47b009ca3e14760002bf189df570007a71c097000009fd3bccf
  | _ => 0
private def mask16 : ℕ → ℕ
  | 0 => 0x5554
  | 1 => 0x5555
  | 2 => 0x2aaa
  | 3 => 0x5555
  | 4 => 0x2aaa
  | 5 => 0x5555
  | 6 => 0x2aaa
  | 7 => 0x5555
  | _ => 0
private def up16 (r t : ℕ) := readWeight3 48 (mag16 r) (mask16 r) t false
private def down16 (r t : ℕ) := readWeight3 48 (mag16 r) (mask16 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok16 : checkMixerAll 8 15 87178291200 up16 down16 (baseCoord3 16) = true := by
  decide +kernel
def plan16 : IntegerMixer.Mixer (Nat.totient 16) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord3 16
  up := up16
  down := down16
  basis r hr e he := by
    have hphi : Nat.totient 16 = 8 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok16 r hr e he

private def mag11 : ℕ → ℕ
  | 0 => 0x94935e45cd000000adc268fcd6200000601a3498305500002167234af2170000082d581f17182400017f548dee2fcb8000366c79cb89c0340006205e5e7c060100008dedd8ff63f156000a677a99e6d5fcc0009e912dc2e88d360007a66317c8542100004c02fb02b272f40002578467ab236b80000e57a190b15264000041d367c2a2b7000000d53f8576f5c5000001b3392d8b06200016bd4791a78823
  | 1 => 0x144045c894305000181f34e12b87ba000d9d81838b3b929004d73faf2bcc007001372f0427d34b0e403aa4cc19c61d6558089a4c5012138e66410166022769645d101854b125bc38b84861e0941c9220b1025c1e68d133bd08a98ae1945f92a338ec39101132c4d1f3742327409863276526405258044058c68367f77940182e9853678e3470006cccfc24ec29f1d00199856f6378f33a0004f814103190631
  | 2 => 0x45827aec6289900052b865933cd6d6002ea4661f57bdf4d010905cb92ca5a6d004275af00587992340c8150e151f38d8681d4c341a3d49496b436ab682cc6dd532b05277db290f9caef5e657b2dedaa03bd58466547b73ab2f22926549ad12d510e4a9b0392bb6d3b39de03841f58fe49ed38f2a680dc85848aa376502404c65afc1013d01d00145ae2ccc0221451003fd75ef4170cbd600078d472f8ca4eb5
  | 3 => 0x679436cd047eb0007b1d31caf90506004552b3f804f0303018948ad4542a255006272df93f0ed9c3c127c80fe411a317e82b351f9c6e85c536c50660e497a92961b078df25866aa0bc93a9420b1e6b68064d64949a2d5c9a11573da7a0e7af90b9ba583051c2f16515620b1ec2c4a3928b40fad368131ffd2105c60f13c066ee9cc9280975d0019eee0347dda70b3004819559cfa16d460006bba87f26f747b
  | 4 => 0x59f7d740e203b0006ac7fc288c443e003c074e5d1aca9530153ed8ebb096cfd0054ea050adf6e86dc0fe80e1565b01e3082512d9ce65348c6cc44c212e676013223066f74017346b3acfa7d958fffdfa6e2b347d3edca4535d3c35a661ae3cb6a8d6f9b043bac8b037dfc8b4c2433c0202df28e9880f55e1c19cf4584dc0502289a2b793c55001338f8462dea20a3003116d01a95c12fe0003fc491077047ab
  | 5 => 0x33b8770e3b9c50003d47b22c0d7eaa002262076ae9f131300c2477debd922c300306949f3b2233f14090b01bcaeacc955815020cd23e2c4c5fc26d0528ac355cedd039dca6f146aeafe564630bb892d0ded5bc4589af99dcb6d5aaa3838b2d14a2f1945024e60f1f4ff5fddc4137253c42e5a35bd80814535fe57661b2c0290ec96d7b9a64b0009729673278f500d0016a80646f61a76a0001ad595e5208c1b
  | 6 => 0x14f16e4ddfec600018c403600a561a000ddd847bf851a3c004e277d0b375f6b00136bcda3871e0268039dcaecaf375fad8085ef8892d29481200f66b446379096fd016d8b7032060c2d241b8d61216fc4d8b1c1b1a7130ed7d34d5815b907ba09e34ecd00e19fe0fb5f7036680753f2bd50fa3bed802fd09bcc8bb7d38000ecf3993228c8fb00034ab2d1defb40460007868f21a0f821a000085aa4c0a99ecc
  | 7 => 0x64c71f944078000076e5d3833bbc000042655d2af5dd30001752f55c43b24e0005c702bfcad4d100011267fff6d2846a002788e2b07afffae004864487b4260a5e006acbc0bd2bb33c3007ff5b41c44e7c22007ce8646f6012c6c00632f7dca4ec40ba003fa8e0ac4a24f4c00209dfb1f1a2a02e000d110f0228a2e520003f4ae677a3409a0000da921228a949980001e11d704b658a000001fcf02121f010
  | 8 => 0x16185e7eee9f00001a01c9edc61fe0000e7c48358cf971000512ec2512dce7000140b531e565cfbc003b494eeef797fa800881aa650cf69b9400f80cd3f81bfd150016bf5b673822ea2201b159ddca3dcffd401a3e75ec3bf413ce014a87047277f219000d1ed5c3611d704c006a33cdde1a44d680029e3e30e7905424000c71274e47e37b000029f7794cd8a237000059bd7bcd3d81e000005ba31f904809
  | 9 => 0x4719e18201a0000053691175f5c600002e49d8f1311940001025fe17882f300003f823f387677d8000bae97c0f4e2c88001aab65bc75881a000304d3cf04ae789000465f1f7fdc6255c00531d54f2c04ef84004fcb303e0692908003e24955924dcad00026fba2f419ed2580013704cefb59f048000789e8aa8f48040000231f0bb94ca270000073bc1cda82b5a00000f0d40e29e8e6000000ee3fab90884
  | _ => 0
private def mask11 : ℕ → ℕ
  | 0 => 0x55554
  | 1 => 0x55555
  | 2 => 0x2aaaa
  | 3 => 0x55555
  | 4 => 0x2aaaa
  | 5 => 0x55555
  | 6 => 0x2aaaa
  | 7 => 0x55555
  | 8 => 0x2aaaa
  | 9 => 0x55555
  | _ => 0
private def up11 (r t : ℕ) := readWeight3 68 (mag11 r) (mask11 r) t false
private def down11 (r t : ℕ) := readWeight3 68 (mag11 r) (mask11 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok11 : checkMixerAll 10 19 6402373705728000 up11 down11 (baseCoord3 11) = true := by
  decide +kernel
def plan11 : IntegerMixer.Mixer (Nat.totient 11) where
  samples := 19
  den := 6402373705728000
  positive := by decide
  H := baseCoord3 11
  up := up11
  down := down11
  basis r hr e he := by
    have hphi : Nat.totient 11 = 10 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok11 r hr e he

private def mag15 : ℕ → ℕ
  | 0 => 0x724a2670000693461a60002d12e7275000bea8139840022c108d4270049f430e6e200766f606e2d00910d6709d8008890051e8d00626105a34a0035652dc37700152d309ee40005cd5fac650000fbb139ee001438550599
  | 1 => 0x16b1ae99900156566496e0096c0c4d6dd029244596dac07c8bf838afd115019b52c621d3e7836b4d1263d450ef928271654dfd82b1f51675ca512139c053a663709873f80e7ec03951c6ca87f011b14a64e5e0041e9e6d0db
  | 2 => 0x49b57b5170045568e3dbc01e7485b489508494d13982818feaf3382ef3759ad09cb245cfe89cba88578c61154b6b07a5a12f35acd60d45b2355843b87e49310871c107190052809ec844fcaad027fb5f91d9c005b4c2470df
  | 3 => 0x63857d463005d65c6d674028e8c9084590b182f7b1fc82155c229cfdb497826d9e3dc7ab56415fa199e2a0300d1b09ea294c5e6117bd032fd822c4a929aa8555321ffc89b71880b4993b1d6b1027f6fb6488400487c23b33b
  | 4 => 0x4c2d7c49b004749869c0401f1f2dbcbed08684f2aa75819251e60a123371c06e5189c5b68c9b69d8d74cb15eac05073ced5b00bb958fe19dc76bc346c1869a28f171ac0931658074313df1c09017855eebea40025461bce77
  | 5 => 0x259a97e89002311830c9c00f3fb44547d0419ad7294980c3227de98c51a8dc240d9542bb1032f7839374498ab3490361afdc4eeeb28e269bdab44178a27c1eea70a0c2782c7d803043961508700927b47c5cc000d4785d5e3
  | 6 => 0xc7d8e1ab000b9a725b8600505ec68eef01580070de0403f90d0b792f08969e7ca5520e029f7890b3118977149a1810f1d587d7d10c97c89432ca0718a0a3d97d02f1d8edc7a400da1998db9500276e09ec9e00035d1858a1
  | 7 => 0x2816c186000251a1f6c2000ffe39a1bc00441e0e843400c83e14ade201adfb21d0de02b7de4374d0035ebf120b580337f9282eea025babbdbe5e014e33b5e98c0087aa0a2034002631a7a66e0006ad99b24200008c17a328
  | _ => 0
private def mask15 : ℕ → ℕ
  | 0 => 0x5554
  | 1 => 0x5555
  | 2 => 0x2aaa
  | 3 => 0x5555
  | 4 => 0x2aaa
  | 5 => 0x5555
  | 6 => 0x2aaa
  | 7 => 0x5555
  | _ => 0
private def up15 (r t : ℕ) := readWeight3 48 (mag15 r) (mask15 r) t false
private def down15 (r t : ℕ) := readWeight3 48 (mag15 r) (mask15 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok15 : checkMixerAll 8 15 87178291200 up15 down15 (baseCoord3 15) = true := by
  decide +kernel
def plan15 : IntegerMixer.Mixer (Nat.totient 15) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord3 15
  up := up15
  down := down15
  basis r hr e he := by
    have hphi : Nat.totient 15 = 8 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok15 r hr e he

private def mag28 : ℕ → ℕ
  | 0 => 0xedb84a7523f3600000000151856fddea08f800000000e4f3a668b21e608000000062b680eba4f176180000001e5bdf23af6167556000000715bd5ac879785d800000014d911764d6c4a8b9400000318ee874c848a334600000060c7eff8d49ce8a7ec000009d0c8be72da7c68c1000000d55723ea29b296ba2000000f3a326ff06b776a3d000000ea40567bf1f65bd0dc00000bd657ba223e64722a00000080429b38d54520959800000483bd1a90cc58e8ce0000002174f744275ebc671e000000c892e45b3882f39b80000003b528ad7415efa9f80000000d56e7d8cc0be04d80000000224f4261693ee78e00000000383a480da98d120000003cee789dd76b03e74c
  | 1 => 0x2c506286ce98f8d63000003fd5517af33189238000002bfc30eaeca0161fafb000134aae54d7d4cf99f09800060ba00591e7ac4d0085500170b2f012796cdf5a8ae800455f00f19d7866c4fea5500a9222677a2a3d19ac6b600153c6e88bc0021650e481e023932fd279f209f2308e2003219f52e52c6ceab63f76e03b9ff41d95456b062cfcd003c1f284ee8638c07a544ca03362d6e491e429ba1b88b002529c55e9e683a85dffbea016a6df3f94cfb148dc3be000b8fd79795e10ac93d6acf004e594adbbcbd460bed120001b345756bb7f6bd9e72a70007a2e7656ab242c1323580001b7da892d7e17ce24e91000053c81e135040ceeb1a800000e0e3aabcecd178d8b1
  | 2 => 0xa18b93f5bec0b658b00000e89055d7ca1886ad560000a0256e8eaf21810c6ab000463053986161ec473abc0015fa2c0d13d2472451c850053b25b42abfeca5932eb600fbb4f0a3c717a872e50ad0264fae85d80363ebe2b79004cdd0889d1df40ca39bf8e080912d071e63b5f817daec0b4be7964922110fe973b6e0d6a6030bc8c4403ff7c6a80d7e3f6cd322e27c855e44a0b7f35e5ba1e5c8d24d235c08484fafb2a3f0f7054487a0505e822e185549aeeb3f10028bf160bffe05eec4989f701118144ab38d19d10ff2fe005d9b4b1bad82fc68dffb70019a39ddaf1a0a105f7bfc00057b8058e13492cd384210000e17124eabd6ce0cbeae000016e408aa03220523109
  | 3 => 0x10305af8c3eb1a7d9d00001749e43ff1282374fb00001006184f14ea0db479390007043ff11db9657b13ff800231dfbf9291828175e3fb008596c1694b6d92f21b39801913f720937c02bac1f53703cfc539d64d423bb23b9e007a28134fb3ecf7648694e20cbf2247904bc752e9c228011e170153e42f530fd6235a152e1d21a3a584dc4f53310153cb0ea701d114986de6561206f4ba56a01c39cdb9b900ced1237d4fd2b71b28336e07cacde14aa4d2bbe4b566003eb49c813e0d8be12b59b101a03d961de44a631266e90008c1ea61d928087180491d00255ab76bedbd574afd4b800079621bc43cf8feab5d7f0001162799b1877f903781800001630145b475036f5dab
  | 4 => 0xf668772d4d9c8e23f0000162293d686b5c6f9e820000f372591e8d54241c0f90006a7d11ee8891f3988ce4002145514a852c5da3b132d007e6616e997e0a3dc05212017b176d1f519b88a9f481b03985a492a292777dfda470072fffe11b11eee9f6ec9e60bf94173b0f780f5cba278410c0f4e8706882b9bbfbb0a13c941b9df4a570e5d3b19813c4d3f752649e10d2ff50a10b565f1975fc2b85c10c340beab03b48b34086da43dc607229dc8d4e55319a7b51f0038e9376da878fc57f6e74b01753a75cea4befe65d5c3a007b7810911e36e177ca30d00200a1e56d13cefbac87240006379e2c189ed242a2c590000d1f9edec51577f5c37a00000e80ecac1acfe0a930f
  | 5 => 0x9d91a5509d31a423800000e23e4b6466f98bdba800009b58291be1cffaa0c1400043de19c714d8c0361c4800152cec1466f132d37d57800505387b3323f3e6002ff000f081686add0f1d955ffac0246c8e832640b993a365a0048a9b230b3aedce9824f30078bfed696a958d724d32f00a878cc7601e77a913db6080c64cce49e2184a570146f00c5579075cbe8cdbc8ba1700a5ffa446ab023af5e08580075b39720df2f5f5edd5c18045f5bbac14dc97a6030a200228c46a286f2a44c01649800dfbe540041ddc1f7ad4280048bd768a28fac3c2adca400126725cc2aaf313fab50800036f5bb199c960bb0431800006d1a68ddfc85cf2dfd0000006d9888f29825a8557c
  | 6 => 0x488c26e50f0e4575c00000680bdd666be119d1f800004759cc27c7597b1a72c0001f20fd8eba856c1f92d00009b29d4d8eb40c968d6440024b9793a285c858c43598006dbfb16cc3663c7a6dbf401095fb50e286c460cac0c002101febdfea2482086f798036b387e81acad2f57fb27004c1455945667acf16519b805938a947b66353adba2de0058687089cbac0723cbac08049fc18c2ed898d9d4234700342218132f714f1cca3f6801ebff21ec7702dd21ec6c000f09d4bf9a696fe9eb574c00602d5410fa5eb0d7ef798001ebf53f4b05e809259c5c000799de91eb851e7a087d000015f7968be7bb60d95774000029978ba9dcbba1d49f800000270c74c69f088e0764
  | 7 => 0x1919f611ad287b68c0000023f41a75de6bf516200000189ee6e3ca6f4d2c0340000ab9936abe02366f6a40000355e2bff07800962e874000c9b83884105364507920002599065859570493a930c005ab2edac84bf42e78960000b406904c7acc1fa4855780129737ec113259cd2c5b40019c496593e9660832a470801e1998fbebba8f7177948001db04b528c2d9dfec21368018b5eb591dde3415b8ae400114cb49db7547296762c9800a1faedbfa384553641c00004e7321d41db5412e61e3c001ef993711977afdb90ea00009bf4eb5f1b165a4de48400025c301c95ec9da414f4000006a25369a8e2aba7a9e400000c1994e73df021758a0000000ace295e7c7181849c
  | 8 => 0x6b6bc7459a1632e200000099a4645a66318133000000690c8912ae6e0518cc00002dae8f129882d32def80000e2e4126ef0338f080ba000357d5451ca34bd6716280009f26b48b2a99f0c0ba300017ef3bc9c6bedda597860002f5f20f053f49d9271364004e04fb2fe13aa768fc040006bbef79d0633b8e196cc8007d55d259e3d6a150a4490007b06fd4ad51ce314ec9640065d2f4dbc0a6dcbb425f00046d074273f469f5f5375000291d0d38d16b7126d3fe00013b8d10b5b29ba26fbbba0007b22461c1d07e08064d0000262f4a05433e2974ea4c00009138f97d9b8e6377438000018eb7a60a5276dc97e2000002c1abc0651e4713ba800000025e7c382239ddbaa0
  | 9 => 0x16af4af2c171cbfd0000002064e06ba68aa305000000161c471435ca0d83e100000998d2ca8a685b7c75800002f91692b97f91e09ebb0000b305bde624439038f1800021355ae0964d18cb970f0004fafcf3f68de63a640600009d3bf88888095834e4a20010212459b1a16517bcc400016305e099ed88ab39ab6a0019b2b6eee210f0aba95500019193d13c3862238caad60014a73535926b533597110000e4464c81176c56c2cb9e000837db8d33608f21848e00003e7d384fcf77f9d71291000181d07fed724213a3d300000760a35cadaf5451afe500001b99be346b911351218000004a45384e47e01b673f000000803f0cc9f149cce1800000006af2bd1e71924a23
  | 10 => 0x3e360b52f53b94f000000058ada09312f517620000003c68c1b50472e1151000001a2a3decd74253e494000008163efadf99bb6394d00001e5bcea47ec63ab58a2000059db0420d88cddfecd30000d6f68648a22c86a0d300001a6bb9236a57893853c60002b340e53e3bdfcdb6b040003b2fc3ce567d0fa3203a000443a087711522547603800042489112c3404062650a0003637668762e2b9dae09400025321e362d8e02da45760001541a358b97f79df37b00000a02633ba33e92c8d5db00003d238c087cda938065a000012789d5fd420ea257850000044158b49b021ae5254000000b40376e79b6b1a6b90000001306f187f888e620a00000000f7b62c416631ca7
  | 11 => 0x86e8d221c6848400000000bff16ae0a5c29180000000827d4cfb3236707800000038650da75dd26f8d80000011637bf89d7304bfec00000411bd961d37128973000000c02a466fb8816fe00800001ca4ca55742158395e0000038233e03c7c4e8bab2800005b73e017669a38ee11000007cc4228e2e555c476f000008f28bb2e45dcbe6cdd000008a5d4770566153f07d800007084fc380781023c64000004cb0e261172ba402d5000002b809888fa4f02dcd600000144fd923ba30dae2e94000007adf850ca1d93aac180000024b6344af268da581800000085990f34cd8d8ae1800000015c0f583b3e5e99fc0000000242b645a63f61450000000001cdc63882d7f328
  | _ => 0
private def mask28 : ℕ → ℕ
  | 0 => 0x555554
  | 1 => 0x555555
  | 2 => 0x2aaaaa
  | 3 => 0x555555
  | 4 => 0x2aaaaa
  | 5 => 0x555555
  | 6 => 0x2aaaaa
  | 7 => 0x555555
  | 8 => 0x2aaaaa
  | 9 => 0x555555
  | 10 => 0x2aaaaa
  | 11 => 0x555555
  | _ => 0
private def up28 (r t : ℕ) := readWeight3 92 (mag28 r) (mask28 r) t false
private def down28 (r t : ℕ) := readWeight3 92 (mag28 r) (mask28 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok28 : checkMixerAll 12 23 1124000727777607680000 up28 down28 (baseCoord3 28) = true := by
  decide +kernel
def plan28 : IntegerMixer.Mixer (Nat.totient 28) where
  samples := 23
  den := 1124000727777607680000
  positive := by decide
  H := baseCoord3 28
  up := up28
  down := down28
  basis r hr e he := by
    have hphi : Nat.totient 28 = 12 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok28 r hr e he

private def mag36 : ℕ → ℕ
  | 0 => 0xec2ca548547c10000000014f564bbfb3197e00000000e37a3dee391910700000006214a47a7312231c0000001e2a5f6b194813ed300000070a42028c8185e5ee0000014b7805b549a72aae500000313fac1ae9a3759b9000000602e5d191767d78a1a000009c155c9dcf6b54487c00000d40a4e31907dcb04f600000f22aab127ae4556e6800000e8da1904a506977ef600000bc47181e743b2623cc000007f83095e5426c41c3a0000047d15f0a2d58c5ee10000002144617f384a011ab5000000c7744488517c27bc60000003aff3f32ec11602f30000000d448852b8ddb28dc00000002220fccfff498da70000000037f02ce967bd486000003cee78d693edd1980f
  | 1 => 0x2c50629e1601b38b8000003fd5519bc326d7e9a800002bfc310102aec95b054000134aae5e49991bfec84800060ba00872fc21d5c49f800170b2f0bce25421dfddf000455f0110a494458b1636c00a92226c09add2c44a35a00153c6e9189e6d0a7494c30023932fe0966afb1aa28ef003219f5413d1f08467fec8803b9ff432e0678384618ef003c1f286310d3f262478e7003362d6f498c544211e918002529c56946dc94bc9dd798016a6df4577721675615a2000b8fd79a40f406df1b7118004e594aeb5dc4fc46baa28001b34575b3d608cf447de40007a2e7666725a0f90a1080001b7da8954e25cbb4e198000053c81e17385067ee5d000000e0e3aabfe2ef7dfa3c
  | 2 => 0xa18aa63e8cc55f18600000e88f0453e472f399800000a024899c1148f1ac164000462ff0e2513d73acf9b80015fa0db156f3549bdd4ce0053b1e9e754a58b0e3009800fbb3a3141e5faf4f542e00264f7cf7253eeb3116b86004cdca7c249209ef33dc66c080908ffb373ab867cef7600b4bda40e4a0cc49e2407180d6a50f69981153383728100d7e30c8dc3b06e216411ec0b7f2a0f6ddbc9078c7d6d0084847ab9085a5da70189d00505e39f2894637747685e0028bef497269e2776d1b00e0111807c190312e6c1b0c60005d9b0fc954ade1f5c30a40019a3908414a44e0c18ff800057b7e33eebd0277bf5460000e170ecb09fb8e549b58000016e405e7b757f7af630
  | 3 => 0x103059a3fac253231f00001749e25d2ad2abe5c200001006170861e5ac7144ff0007043f649e9fa640035d800231df947b59bbcc442799008596b762826f60cd0548801913f54a04316a11415d1103cfc4f42a681624e90056007a280ad6d51e9759e23e760cbf216c7b61a909a30d66011e16eecf048ab5a404ff96152e1bd0debe21f574a5350153cafa85461615d14c64d21206f3b7649df0e322ae3f00ced118991d0e5106d374e207cacd7fd31efa331025be003eb499b4650fbe185ee5fb01a03d857832319d2ec5040008c1ea13cb1ce2e1cb1b3b00255ab655f2184aa4fcd98000796219013d9af03c180500011627953921d663c8cc8000016301423e271588e23d
  | 4 => 0xf6696358da6b0fd0d00001622a8cbd2ce3c34a260000f3733c97c2b234dbe670006a7d7402bc4537f875f40021456f74c252b95e4b0bf007e66878d39b621188027e017b18b895e8a3ed5f795fd03985d5d218fd1085d856f0073005e3fa6fdd14345bd320bf94b34fc757ab9069226c10c10229078e3daae6a015613c950dc7a96bcd986d50b813c4e284e5750499991aaae10b571b5fd6a1b0f898858c0beab83371b3e37001be44a0722a245e6ac563479aadf0038e958b1ebf6443964a3d101753b3d423aaacad95a2ee007b784b902b67a5d235e7300200a2b9b4eb32f5b5b874000637a04e26bd4bf2406830000d1fa25dc53e7386e47600000e80ef6adad1c13a789
  | 5 => 0x9d91ba85e8555f07a00000e23e696ffc5bb5f52000009b583d70fc075b8b8b600043de228594b0677ccf1000152ceec2f959289c3154600505391af54aefc56d675000f08185b4ca9cc95674b6a0246c92d9550fe5532df740048a9baa0c4968dad5d7a44078bffb0c9cbe80d728e3000a878dee7f733de58a8f01c0c64ce340e56c603c4aaee00c557a4835f33661fad28cc0a5ffb465c443d5f2523ce0075b3a1fa697f6b37c8d114045f5c1bdaa97bb0446bc400228c496cb4dd75fdd69c2200dfbe649652eed19a472600048bd7b6687cbfba1e344e00126726e129e0dfad75e9000036f5bdda25afcb4c130e00006d1a6d527a1f6298150000006d988c65eff589ae62
  | 6 => 0x488c26e50f0e4b91d00000680bdd666be1224a9a00004759cc27c75980b591d0001f20fd8eba856e7a91c40009b29d4d8eb40d4b12d530024b9793a285c881b9d4da006dbfb16cc36643cae97bb01095fb50e286c56e8bda7002101febdfea24a1e95fe82036b387e81acad6159fc07404c1455945667b10a5874a205938a947b663582fb53458058687089cbac0b4e8d98e6049fc18c2ed8990d8c771c40342218132f71513543fd1601ebff21ec7702ef2a8eaf000f09d4bf9a6970693904d100602d5410fa5eb3ace72b2001ebf53f4b05e815d6ec71000799de91eb851ea52608400015f7968be7bb6141b157000029978ba9dcbba274fa200000270c74c69f088e7cff
  | 7 => 0x1919f611ad287b7730000023f41a75de6bf52a100000189ee6e3ca6f4d392730000ab9936abe023674e9e8000355e2bff0780097d2365000c9b83884105364af4dc80025990658595704a48665d005ab2edac84bf430e3eea000b406904c7acc1fed67cbe0129737ec113259d449f680019c496593e96608c743b9e01e1998fbebba8f7ba47a3001db04b528c2d9e081fc3ea018b5eb591dde341cf4a5b00114cb49db754729b219a7a00a1faedbfa384555e44620004e7321d41db5413ff541f001ef993711977afe1cb5b00009bf4eb5f1b165a69af7f00025c301c95ec9da472f2800006a25369a8e2aba88c6100000c1994e73df02176e48000000ace295e7c71818599
  | 8 => 0x6b7aa2ca4168721900000099b97cb1641021c3e00000691ad84d14f926ffbb00002db4ba7aa73d2245b140000e3026e4e13e2f0712a300035846a0f24fd36dfda860009f3b8d9ca0e75d0c69390017f254b84e0b622ff46f0002f652d6f5381e76149c6a004e0ecbf89fad81e5de35c006bcc4d0f44d6540ba04de007d650c8c53c70cc8babf8007b15a1503cdc027b478360065decb337ac91b202df9c0046d87850f2d3f3b1aae0200292190f5ebfc3d7fe66f00013bae85acf6c3012d464d0007b2ecf4a62bb68b005660002632ff2df0b23f64b0d7000091465065745a6f57f14000018ed9f54cb3e01b8057000002c1e3faad2bf0a0cde00000025ea85cfeafb1d355
  | 9 => 0x16b09fbc90a63e9a0000002066c332e53710cd000000161d8dc7d62d9d88e6000009995f49e67013dd6c000002f941aa055873f496660000b30fc4b3bdffff9043000021373170b61361272cba0004fb429ffad132979d5000009d44716b0eecb66e9c84001021ff6efa59571eb3e20001631865816cdb0b21b3fc0019b407b45596a054d988000191a7f30028fdc30f660c0014a83827fbefc225de860000e45130b81b7a26a0cfb40008383d04de54bacbc0d000003e800529d739bd0da7c2000181e125a58d38f8b6c100000760f16ad43105b53d3e00001b9ad4306f11641eec0000004a47fb4e8e54ad18ae0000008043853105a3e1c7000000006af6336d6e6ff172
  | 10 => 0x3d49dfc672c13c40000000575e4bd1f5d16a0c0000003b85487fed2deaaa60000019c829b941f72aa9d8000007f814bdc249126dcc800001deb2b02ca6059b29ec0000588f8d8a2f795776c260000d3e28ee2d622f4f55a00001a0b8b2da5db79da14380002a97f99c2de755e990180003a5bba5c320c446824cc0004347dec288471d239990000415fb7e1f60b3fb200c0000357b2026ea264c0bbd3800024b29ba640ae67375cfc00014f9d23c5938097bf8a000009e11ef82d0dd4980be400003c5c1872b9d5cbf135c0000123d9e52aee68beb7ce000004341437273c10cd658000000b1e168c98292ae29800000012cf018572360a35c00000000f4f76c3ff51bb9e
  | 11 => 0x85957d6fa49ee700000000be10b18aa70396800000008137fb57d3fe7b3f00000037d925a9ed6c378e000000113892d2211c2ef3f100000407c173ae295e2439800000be55a796fd60327ed100001c5f676885f7cf0dc000000379c3cf555671c5c64600005a99acf4e5113257e9000007b9d03397a1afa34b9600008dd94af918647681ac00000891c6e3bbf5533c918200006f830aa3fc37215eab000004c0349bc1fce96e71e200002b1f7f2d4d2a36b77000000142336450f54b568ce30000079d623fb9db8fa1d880000024686e5de288ed52fb000000848410032b78a99600000001594ecf219ccab47d000000023e41c80cda57c38000000001ca52e0b318c97d
  | _ => 0
private def mask36 : ℕ → ℕ
  | 0 => 0x555554
  | 1 => 0x555555
  | 2 => 0x2aaaaa
  | 3 => 0x555555
  | 4 => 0x2aaaaa
  | 5 => 0x555555
  | 6 => 0x2aaaaa
  | 7 => 0x555555
  | 8 => 0x2aaaaa
  | 9 => 0x555555
  | 10 => 0x2aaaaa
  | 11 => 0x555555
  | _ => 0
private def up36 (r t : ℕ) := readWeight3 92 (mag36 r) (mask36 r) t false
private def down36 (r t : ℕ) := readWeight3 92 (mag36 r) (mask36 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok36 : checkMixerAll 12 23 1124000727777607680000 up36 down36 (baseCoord3 36) = true := by
  decide +kernel
def plan36 : IntegerMixer.Mixer (Nat.totient 36) where
  samples := 23
  den := 1124000727777607680000
  positive := by decide
  H := baseCoord3 36
  up := up36
  down := down36
  basis r hr e he := by
    have hphi : Nat.totient 36 = 12 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok36 r hr e he

private def mag40 : ℕ → ℕ
  | 0 => 0x926157e156932c95f12600000000000011906eda03c13715aca6ec00000000000104ea96f806220e85a847b6000000000009c04a60289c0484064a9cd8000000000043830582d41c9d2715a779b60000000001685031015f8ad5022c4875a4000000000605e655ea2187b6616bb640e6000000001539441ac3dcf49d81026bed70000000003ec219d078ee9191f5f573bd5e000000009de7fa94393e138b8d58f36acc00000001559a5204cfb4852fecc28d08ee000000028060835cd3096b3a87bb6f2b2800000004165b4b061c3506944ee4aed14e00000005d892571feb5895a32da3b398240000000757179c6ea34cf2e77058f8f3fe000000081ac980a27864daa373ff0df42000000007dfbfe3adcc9912bf0f597bf8b200000006ba6513905686cbe87268f16464000000050c5856881eaffa7874c9bcd4e20000000351214a02b01c024b7349fea1a800000001e68f46911d4775764a3c506ea200000000f1c316c04443cc0d501db0d80c00000000675ec8faa7f4aa12cc103990b20000000025a52877df391ae4a406bae370000000000b8480d7be577f5e0b923b2e4a0000000002e7c90f3cad1a7a07c5e419e4000000000096a9ac02df113a31e6c747fa000000000017906dc1a9154f3000f55158000000000002ac010200ffeca53704f0da000000000000320d1dc155c6d473fb0a2c0000000d13f635492d326e4a4b890eb316
  | 1 => 0x6f99460fda15ad52298e968e020000000d8768a1a8f4c8edcf1b12f1d980000000cb2cfa32ddccb3c3f1284cea60ca000007ae8a3ff4eb607165dcd4f362c540000035d8b07687e8a63fe026f8da78a51200012333998ba009b3b22a68ac71ccc4400004efe54a6fb40fd900c3d727400e6cba0011a9c36cea49ca784ee5eefdf1d72b00003516fb631471b3a1254b363424a527ea0087f46b622cdee4c8da547c66265a8f80012bc7beb3db42121b6a5360ec511e2392023dbdfb1231d47b98b70a6379f963084003bee4a010cd7e1ae391a97b1f8ecb5f1a057dcc48816167f6fdaa6c76f2ec4248400715bafd8f5c0a70de79f69ef98b1896a2080f9f47329d6fbb2280a41ff4fbfeb0000818d5b41b50a34ea5c7ae69a88cb7bec6072e59e8ba8f967305312f8d2f44205a80059e56f02db3fe1dd58f67e107d3f2399e03df0254a6c4af9ebec97cc4a2475b01c002578f7d7635696571c9bec8e1fb3637b6013d3a4fee6499700ec52ef7cb1a04ccc00091ff33558bce93410751e52a281ee82e003a0938fa7eee81fcebd4649088f2d5000013bf952aa93f550761634de406a52fce0005b0020006d1f68e5723f92c24855c8000015e007b173d11d8a1ee24944058248600004522dc4436fcd9d212870b375c80c000000b1c75af9bac675934157f8d7f9f9e0000018856da70a069aa427bae83b406c0000000343f1070628a4cfbb115a1d4b1f6
  | 2 => 0x1ba1d927a3912e9032a00a434660000003594d86eaf8f74d8dc2fed60ee64000003246d91e272f8b7daa43c588db70200001e6777a591febd7fa3ccacf2960ef80000d50b79efb4cdca573a4d9b3dae648e00047fb2cc9e47e92c671a682070516d7c00138495aa5291ba65191009975177ec4a0045cbc9c71df7a77e72f84caa752e94f000d1ae06c607c2a9ba47ff1ed66e26708e0218a9daef05377e5ab7bc0ba1966beea4049ea11668acee76b03b391a2ebb02cada08d5e539b8be180bb3fc4c4c3282d95ec80ec17e5f70af8f21ad99866beccd6ea0f6159d736c267de8877f39cb55f640eb16dc1bdc78bb7960a7d0385904df23fab516221faa91bbe764553dcac981546d7a7720201fc4e3801301904bd6bb9d02d379d5df921c22c71ea41740317e68986eb3893608cc15fa495dd14976b24591246eba83b809e60f1cfa15bd3afe56d65505066adaec8d08091f47ccf11da5cb716ce776c4e5032d4a04d012c901b0a5a59304659ba6b5b009940235018ba2466bb6cc49bcbeeeee7a7d7e00df8ff3e7baf19e67f5a00fad6b7087f0004b9a6403eb5a5e0ca97ae7e87a1be5fa00159587ea985d91b248ebb888a772382c00051ec0a5ede9ef569e77790a3775adbe0000fd27197b61442bb1ddf957c5f34838000026d5599fade24cbb3ce921377562b2000004970d12baebcb5b3c44da7338d4140000005dd1e56ee48ddc2703086c484696
  | 3 => 0x311dbfed05828d7666547dacd680000005f351ad8d4b9f15eac18b7476cf000000594d46732b613035f6940b3a6efc8000035fb75261d95269785582e87fccad000017a181e4f66ed3f50316ff6f0e74da80007fafa986c63d6afdc6027f218ffcf2000229ada3ca75ed9d972ae262a190da508007badc1445d06d8564e4a043ffe18ea600173543ef5c55aa2988e563b3598f3978803b5c4c1955e47f89ecf032cf2900d9cd0082b753a51b34fa3dc53ac5f2e70e187680f9ce9d59ca870bb2a01de551ead2785f01a0d20fc7cd95edde419153285d0e58c48261f89952ad65e3356384d8eac0668ac403115b74aa8513afaee8408e781cfcfdb2837b7c09fb4296813b638a6d55734af704037d15c22b563a083a9d8ff4f2c646b3538315a0ff0696efe49bf94cbcc5c3de593902679a09033393b00c97ba7f63794d234581a65a945b1179682456f868218977111b00fe3a69595c1c025a555941b8110c304f8085adbe221900d78a52fd81ffc8589f92003d0bd3c8856e41d8147356ed054935f180180680749ad8511435c48f21afb23df6000811271390404a17487fc1e45881b3fd800247c20c0ebeedc87ba50847271f87cb00008872f7a048fbdb877720ce95f6da67800019b973dba6fd1e142f20abf2c19639000003c4b279de03d602d869f1763ad4718000006678bd043dcd4715616223d3f71800000006619127a23f467d3683fa634ceb8
  | 4 => 0x34d0a5a0419c0613480da65bdfe0000006655e61e82277ae403d05a30440c000005ff2280f5c986bbc4cd4d9e846f3e000039f8ac5486fb1402e0e7d24c6bdbc8000195d4618546411c0880355f916e2bee00088fa6a721dd95ee05cca4fb02f6e734002519f06623896826482b3d0c64901e6e0084842e39eb156194be067b42d00a9b90018d95fcf7e762e179d3e8a8e6c275f4d603f8272308ca5dffbe484db9715ded850c08bbc5183c3dccf9907a1063277d681a9610acc2d7d3b2d609c2a3e6391722bdd3781bcb70147dc9fd66886b5000105885722628a0c773d2363f8baeaa60e72870b2f914343e2f2be1e76a9de25cc8c4a57061f6263b377eae0ce0c6eb0816156636aa1352e03b39aa223450a37e9992d0fd9b450d74ba3443e6ca9992237dff12071536abd3478428a81d7c02f66515d88e8709c8272b0d7a1bd25669995f8f8fa8913bd082cfdce63810b1eba6936e646da4525b16b76ed66bca08bee6f84d5c053b24a63c247f7fce277c03f9af57b23320ba0d543dab6eec8bb04a018e29fb78e1eaa1903f312d93cf54fc900084a92861eb9c2a15192b24b2e3205ff200251ad3376e09d37d8ccd10fd7f1a956400088a9ea1d4d47b4869c870646fb138320001928a2131c68fd61c5d116aec16ff8800003898b966816e782059af2d3b0beea20000058f645a3e66ed7ac5e827b0ebd23c0000004c4feb4d83424cc13b582ed9eba2
  | 5 => 0x26f077f954e26d0003a60ae8a0e0000004b6a321a2b056e796965b1c549b00000046abcf0b494937d29d2a05b59642e00002aad6fd49f1029ad3f1eea3fd6db5000012a981dcd0f0134900afcae2659d3be00064b8b42380705df3993880da7e68960001b434bc82b2100f424576346550f3b1e00614e48cc1e1f183c2b780c46e39310e00123b735591603086fd7ac303d7e5d54a602e8ee3ece75029c39340bed4eb493f71006657ac91d7801896854405c5631c43cc60c3335bee987897417326327e4c548fff0144fffff23b540fe5e8884eecdb1576fb61da741bc3363715818bfe9ee0c13a21f00261388ffb7903cf6f70a29c2a97400a0162b16f2f1819fe4a999462a28eb0db905402b045cee150b0ac10d3e9cda66f5622dea25e1dd6596539660905573e4fb016f0ed01d659c3615218384471f2d7aba8e20054a140f38253b9496bc58fba37cf5b963fe300bff24ea656b2720ceac79405131ca3e3a06424f7ada1d48d7b2fd3a3a444c404ae002d4b4a75db3109c21210ee458163df15a0119c4f6711b2321eaea16a1267e21bbe0005d1ffb216080e37e1932e67d947a36e20019c448fb08e7110c3814c5dd61dff2700005d7aa31a0fdf94a8ff55baac1b71d4200010d3dc7852d0a8bb964085eb3ff54900000248989b71a4d9825ff13d5309fbad200000361f938d6fad783df0c2dcc9dcac00000002a007cffb86689961ff220b9eff2
  | 6 => 0x151a60ccdf8478f2330caab0bee00000028d98868bd4693595260e6c25f9c000002642568c77dc602bf5fa2c24e9e6e0000171732514b4fc745c3af9879130e780000a1739f0e13b35d9f3a6ab41fc8ac5e000366c6bded5f0b8fc48a38df5b3a6a74000eb8639d454c5dd3af4c1de1c2015fde00347f465ab3e6aafdab266fa1911d6a30009d3efeea28636c0022a9eef073701d8601912aa04537b8662870bfe03bc2b946fc0370ea7788fd4f1dfdcd10a403e2f54d06068e47d30682432a64184a6f2fbde5a3080ae6bdf3e5bb8f408ebe557140c86e64560fe463b39f7514fca92e09f7ef99121af4145fd9a1799596b9ccb5e64a5a4e95e8d617043d64792143492803e52ec9876e7ca016eea070a8d90b45e85e6caeb519b6a48a142627a2c8e91898854464e275b5e086f40f984fe9447afc005810f21e381a3f8a0a0a9bf034a6b14442a6e91da10b1a8a31080652771ef12f1a79a4914ecad512b6cd1a0348ca6f4ae1183d17f0ba90e1ee6446fc017a4d8ec35b6fb68a3626fa91ea783d9a009223853706630bdf60431060a227b230002fe7713b8c4c26e269b68c53281e5582000d1ceef712ae6ac5d6ffa999a2f232740002ee2b04e6844fdb0b011dd3a7c10e020000844b524b767a8b6fd4de8ac59e04780000116aa557b60451d20c9a4c35a97eb20000018a156d20a12c9bb8b232092c539c00000011cb964671d2ea704ef8ad247632
  | 7 => 0x8c9912fcedb0189286a9aeb6be00000011001256eaceed7119e36d5ccf40000000fe99889ab6211580d09ab1cf144e00000998f267d94114fde72390a5867f800000430f366c80bd65bd49aca06b6715ee000169688364fc1adde9d27e17a1e858c000061ac5bf602e30edf8c83303f125333e0015c077ce7bffa74b485ea965276dc1000041178a12331a09b93cdb46b17e68a21600a5e41f93c5ed6dd054138a9278a3d140016bddd828d174897247c6156016f2f76602b45cec6d42b6fa387483ce5019060a80047dba9f8f283dfb394d41a4983ecc4fa606898f0b8c7090294fe3fe5b264fb1b8c0085df5f2708d55984a8bfdf4e9658670b6096f2a0af93c00152ea520e7e61876b60009612f73fd41473653388659dfaea997fa0838abfcb47694db43d9a81662dc274bc0065876703981be93852d001325176109aa044d91326857b050e7135c1a020b871c80028dfa6c60d12189ba48b926de75ec2eca01523b6b9110583daf0b4aa17c3115e84000975ee9b6e626116c24eb60f3ecbeb9ba003a17c9d01ded17d71d0e5ec35a8bb9000012e33f631f8e22356eb9b9a788e54eb200051dcf5257dca67df3d1c650e7fe93c0000120b5084b28a7f5f36d354ad81ff622000031f9d0533f90d0df1a85c50d8c2980000006692580feb2894564cb20ffa5ac220000008bc62f20b58add708ef24119864000000005fbd8a65959e0b7254904e716d2
  | 8 => 0x2e5ffbce91324614b792303430000000059a98cc7d4817eac591061be52000000053de8da031e54ee4d9beeddf9a1800000328c8c255ec996db636182a2183900000160ed99fffd6af4b9a7dd05ac38ea0000076c82005e88bbfdeba8fe9cecd2d300002012cb9e992a7121931ae148491ff18000722ce8b9c805e71d44b7c3c272e62e00015551060459209fe3b6d22b07b5cf01000364e539b07ae76a0ae83c404a438f6000076f84a7bd1148af94c5285543360457800e212bb97c49d171c835759b287e86d300176dd1d40b10e628557713bd5cf51a6400220c5bdb85882e011adf11fdd07f321d002b7fe08fc1286fd3ffae1d2aae1e7cf78030f30dc667598216a424a88b8c220ef400308e75cf53ed81da43efb32fe2db93f5002a73b704ecd92ff7f201256f95906f9a0020abc063d5d64dd77fabeb68bdce2244801614a2764a8918f239a22dc3e42d2c0f000d0edba1d145ba80720880c1172d7a8a0006b909eafd5a0b3bbec55ff2371e2ead0002fe101595fee1d2961d05ab55839894800124151ea945fbd2aeee7c3bc0cf2b7e00005e34958eed31ea6aa689d5b959b22700001943a7adb8c1e36550d702246b6d540000057f713387ef09ee18c12ebd8c2362800000ef96fc6c0111b54bd9f91902b4450000001e0e5ce298f95c7e7db53f37e1c8000000027bd342bb5dfb6b008c7de001c3000000001a1f721f5ea80b32fe1f51bee28
  | 9 => 0xc62e7abfa718c2b927ac39744000000017ee8bafa1369d494a6f485dcd0000000165e95c0bcfc1ee9e941e097a548000000d78d223b56c20fdadbc1e49f8970000005dfb7cff1554eeda28d9e9b3d028400001f9a53ac827b946e401456dd6650600000886797340897e4c977ff57dd899bd80001e51412cb0a73d273dac5e0290cc8200005a87ddab7edeaebdf721a230c59b5b4000e6307546fadafdcfb27eb0311d98570001f7a020444ec6e67d4777d13afa214e8003bba76b3d71043d3462f0757c8642dd00062e255435bee20e0f1538c18e83d4374008f74f27c74305bb2964aaa2a16205ac000b6ee03423b76be572e47f1efd275b4f800cd69d8122f7b2ee380a80a5860f182c000cb487db9e55d5737e6e2b230b440b48c00b1411baaddb426b9bbc18b83a08b3eb0008800ec7aa63351bd31b6dd40db3a8558005b9a20528d4bb00f315600d0bd8076100035f512786984f3817a1cd3147285064c001ba6cfdf2696cc725f9b1dcad9e8aa60000c3ddbfa5682c3a341ad60dfc65b20880004a32f302e94b82b544ac917660df32000017beeecf9ecf64fb856d57e48a4e97c000064ecc367054c9b42c96c0d6e373d10000015b41c6180e40523243340118ce678000003a3be87f2ab51ec59ebfde79894b000000072a89045a6f1744940cfc57bc8bc000000093dc1cf1b9b5e4f93b2db45cc80000000005e15b1bd5ba3468c73cd2668a8
  | 10 => 0x2b928de722c53033ab5f23a2e00000000542012864c791e57343e8d0c6000000004e9271ddba2153686d6fd6ab8940000002f47cfdfd7cc6bf68ab20fb90bd0000001498b1964b6fbf4adce93c3982c8a000006eb54aba19c8e356cfce282efaeb000001dd5a7b843bbf420d9d4428ad6fbe0000069fb0cc50b018a4eebf047479c3f6000013c1834b6c9162d951b1adf0921c4be000322b1e027e6f7c9634089deeca10ec00006d9c27c093975b70809f6e8537ff29c000cfad16145467ef28d09a81d1f54daf00015740e4ea52547b6b8a16988c9ae7c6a001f113632e97ff7379b3b817a7b51a9d00027895944b4a4c696b4383a8eccc59a18002c4c41c6dc3fb131dc3e70b903b14640002bbb142166e2b3779c353530d9e59dda002606cd8dc6c49620c81d4936d1b15660001d163386b1877cd50f94823484f09fcc001385a00df2ba2e863b52f46d1fd5d0b0000b740352db96de1eb2b6986a2d1c66ae0005d7a53481abb0c54e3474f1f5761e5000029296cd02d661e66dc3210dc1dcafb00000f7ebdc9dc744709a1bcbe2504a5c6000004ec0109568e01406422d5919820d3a000014bb5dce744b5f4705787b3e84a08000000468ef00aac1b82909555819c92884000000bacb2cf6cf552cd5dad9372e6690000000169b265f8de27e4bb3fae964065e00000001c8c9051521c3f4e1df2f3a77300000000011b1e79dd319d81c9b209f86d8
  | 11 => 0x7fc217722a0cf850038e4f5b000000000f677c34b46ed5b0a780b1d1b000000000e601566780ac2dc9e2565843bb00000008a48162c898f14ff7c2a43b76700000003c2e69c8367b730c538936d74e530000014326faff81d492a6097ab4797ac00000056fdb9068dfbcb29fd3503cb376d30000134a7ca6a6fb358ba648ccd614282000003976dd34e4023f7d18abe6d97c8f37000091ba51176f64d5d5c96ba23dd5a6d000013decbdbdcd8fe9e68a1724bbbc7ed7000259683e724b83ce34684618dbe272d00003e04ce1e30d01192596bf4352e5451f00059a4183dc396f100b3443158d20c5a000071d7433fa8f3a365b8b4949e3c8b35f0007f4220d38d364663c3116023efe7ac00007d4f774c87ab19bc5c3f8b695ac3a710006ca851b98cfac65815a5c0db1e86b5000052d9ae37e35fd38867887815767ba1100037689ff12bdbc6e04dbfdc693070d100002060632ccf82efca269515614e95879000107097af3d19dd6f52ca8231d858380000073370d47f15cb77ceed7f4feff2c7900002b1b7be009c2215264ab41be295b2000000d985cc772a39824433e67db06adbd0000038c8de00699637352e37a2da80230000000bf54b5c3df735eb93d4aceeb3e1d0000001f476d7165883b8545cab8f00bb000000003bb1318cfe935f673cec2d70d55000000004a101f699b435e784ea37756200000000002cecc77a38ad406a838e22e95
  | 12 => 0x13b41e1eb8f90a40c7f69ab900000000025fabd56a165c231d1ff19aea0000000023692a606cd5870b699adf06b100000001544df2e7e5ab52e45f69ce246c000000093f3f12d66da50ddb69dca89a91000000319981235b5641f7763310b805a6000000d56273a665879883958079c485d9000002f42d4c380679f5d37580aee23218000008c9849fe55437a46e288540d1478d000016408b4838236ebed811292ef7898a000030789486389d9446e4c33c897b72c500005b89a6e7e09a692763719d1c427b34000096c290e0e47af151ee839cebc304750000d979dc571c4c49f49191b34eb39e96000113974cffad15d0e5e57cd41b35c93d0001335802305a32e47ce8c2f29194bdd000012dd9e1def82d797723ef8be19ef50b000104fbb3a6a7632e224d80e6bbe2114e0000c65c43fe794d066898e40f53faed330000842f822b0f395f0e476b59e096d81400004cedd8b25c4c57bfd17d7e747592f3000026e2a535d45d6ba5a80574866e0742000010f1e17e56f9a568cdeb545aca790b0000064d74db3bcfa625499c491c3c7498000001f967b254cae4f5d39e03dabbb8ef00000082e6cfb4449552b0a795f0a2353e0000001b5066d18fbb324614738e49a197000000046ad9531878d37169392458e3cc00000000852bd73e7fd9285aaa29c3fdc7000000000a2c08a8acc2d0163c7b052982000000000060f694d43cd1c34f21d46f9f
  | 13 => 0x29348394020d2f7f1edcb5d00000000004f5a432758a0da7cfe95a31800000000049ea304b8cdd16c25080a1829000000002c59cd88d124ddb9b9f7878f2800000001342eadd2fdbc3d59f3a3ea2c850000000673231d231b969ee2501c82db700000001bb6b83a1ce49f47148d70afb7610000006214d8ad088207df61111e7e91f0000001235e8c7f297fe05037157ca7bfc1000002e0bc9f9942fb77e4451bf08d74480000064236791b67db8088fbf21ab73edd00000bcc828188b0535693c40673782bf8000013655156e923f6887f7e724109c83900001bebfc75712b30eb42e1c0e78d49c00000234df87bdde8b8d04afe84a94d20e500002746d981b8d29b4935220437266da000002678ecc6c163b4e3acacf83350a2770000212a9c099cfba49297c60bff03f52800001920806a914f1ab586604c838a039b000010af41d9a20ad6af190d5712b0a098000009abe621000b09db60b210d122474f000004ddee211b5cf5c53669aa995956b00000021c38668f7d71f0509f21338e2923000000c7cc8eeedaa4ee83f0403000b1700000003e2f56760d5842e450ca87eaffab0000000ffd064180e3ba8efb4994f90c78000000034ee57a2d1de440ba6d3d09df9f0000000087a46f147e93c15b4120407348000000000fcb93d311bfa34266291ad6b3000000000130dcc8325dc4cd097bdfeb2000000000000b2e60a951a62bb0861d8457
  | 14 => 0x496fbf780cfa6c8d790eb3000000000008d496a4f921f0b24cfee4620000000000837866ad9ad73e5087dc7dfd0000000004eccde7de956d018ca15aef9400000000222ef6eadfd74972b1e775267f00000000b6ebaa31110576f0cec323ffc60000000310f7effba195e5bf296ba9dd790000000ad63e56f120825cff06576946c8000000202548933e288763f8b45223e377000000512741ee48c6cdee3994b38a8ed2000000b0309accc76ec0b8014e132bb0c90000014b8d96610da89114a6f34c0a4fec0000021ff726a2761e06a73edf104bdac30000030d6edafbab3d38d7bba772078c66000003d9cbcbb2d884dd07dd9e621c366500000445fe62cdcec2eb3f13f2d549b4f00000042cb2e37300f38d82031a788db4e9000003969861bbe395eeb11ee8e2146f56000002b5aecda5ad94b0e4f62712e71887000001cafa7019b245c400483fd1f5682c0000010902d802b1bf45273d32adb313ed00000084c7e0c83525d7e9d7a073badec2000000394b4c52e0713252deee6b05e45b000000151369a68c8a66d0e857414751c800000006851ab5f11dbc521d462ac83f2d00000001aa39b215c6adbc48a4b79c5b7600000000578391e026ed5c9165fa318d73000000000de5074d997133d819f3f4cad400000000019a1d3651fedc7d46dd86849100000000001e928ba533b451a63b9597120000000000011b5e3dd342694db925b307
  | 15 => 0x6ff6a9ca3ea189285c136000000000000d730289cfce90c7641853000000000000c804fdeded258992e6661f6000000000077bfe0c3b2ceda7c22fb915000000000033e2590d4551e83cb33bde1260000000011548711129ec6125b5cd429e0000000004a44915494267ddfbcee8477260000000106192657eddec25340e25f8d60000000030844cdbc3ed29b532a330124ee00000007a4836335c0b3921e966b3ed110000000109048927fb6f6a90bfc80edea2e0000001f1c5d1f84f554cc1813d24a5d7000000032f07f9b4d0011d12eb13f50aebe0000004904c8831f594c9ab3881eaefd000000005be66b27f35669553004b6ae4a3e00000065bae164340f204562a56a2c1240000000631b667b5c5ad97d34336175f06200000054ef5e4de995562fbbc0a959fe500000003feec6d3598b8c89f6c3dec16ba20000002a2718b14b0dd3a832328d999f30000000183ebe3934cc467a2b9558ce4a720000000c18af249c0c6900195dabfefb600000000531fcbdd163adcd47ecc926e57200000001e6ba29786c2900395beaf5aa600000000095b72454113e3ac4999a3776fa0000000025fd6e8e0591d07d6ad27325700000000007becd701263c190fbcba31dba000000000138566fa3000366d8c9fa2810000000000023b1f65dfd7e38e55ec4582a000000000002a27f998e14057576d563c00000000000001826d2e90c0f57cc1803aa
  | _ => 0
private def mask40 : ℕ → ℕ
  | 0 => 0x55555554
  | 1 => 0x55555555
  | 2 => 0x2aaaaaaa
  | 3 => 0x55555555
  | 4 => 0x2aaaaaaa
  | 5 => 0x55555555
  | 6 => 0x2aaaaaaa
  | 7 => 0x55555555
  | 8 => 0x2aaaaaaa
  | 9 => 0x55555555
  | 10 => 0x2aaaaaaa
  | 11 => 0x55555555
  | 12 => 0x2aaaaaaa
  | 13 => 0x55555555
  | 14 => 0x2aaaaaaa
  | 15 => 0x55555555
  | _ => 0
private def up40 (r t : ℕ) := readWeight3 136 (mag40 r) (mask40 r) t false
private def down40 (r t : ℕ) := readWeight3 136 (mag40 r) (mask40 r) t true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ok40 : checkMixerAll 16 31 265252859812191058636308480000000 up40 down40 (baseCoord3 40) = true := by
  decide +kernel
def plan40 : IntegerMixer.Mixer (Nat.totient 40) where
  samples := 31
  den := 265252859812191058636308480000000
  positive := by decide
  H := baseCoord3 40
  up := up40
  down := down40
  basis r hr e he := by
    have hphi : Nat.totient 40 = 16 := by decide
    rw [hphi] at hr
    exact checkMixerAll_sound ok40 r hr e he

end PrimeAP.Plans3A
