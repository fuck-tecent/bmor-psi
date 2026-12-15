import Mathlib
import Conjectures.Goldbach.BealFourBox.D000
import Conjectures.Goldbach.BealFourBox.I000
import Conjectures.Goldbach.BealFourBox.K000
import Conjectures.Goldbach.BealFourBox.M019
import Conjectures.Goldbach.BealFourBox.R006
import Conjectures.Goldbach.BealFourBox.Y000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.TwoCubes.Sieve
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.TwoCubes.Sieve
open Pair
def pool (len : ℕ) (f : ℕ → ℕ) : ℕ :=
  unionBits (len / 32 + 1) fun i =>
    unionBits 32 fun j => f (j.add (Nat.mul 32 i))
structure Modulus where
  p : ℕ
  w : ℕ
namespace Modulus
variable (q : Modulus)
def valid : Bool := 1 ≤ q.p && (q.w^2 + q.w + 1) % q.p == 0
def target (n e t : ℕ) : ℕ :=
  (((q.p - 1) * 3^(e*(n-1))).mul (t.pow n)).mod q.p
def targets (n e : ℕ) : ℕ :=
  pool q.p fun t => Nat.shiftLeft 1 (q.target n e t)
def lhs (n e a b : ℕ) : ℕ :=
  let D := q.p - 1
  let r := 1 + 2*q.w
  let v := b.mul r
  let x := (a.add v).pow n
  let y := (a.add (D.mul v)).pow n
  ((r^e).mul (x.add ((D^e).mul y))).mod q.p
def mask (n e L m : ℕ) : ℕ :=
  let word := pool (min (L+1) q.p) fun k =>
    let bit := q.lhs n e (bif e == 0 then m else k) (bif e == 0 then k else m)
    let read := Nat.land 1 ((q.targets n e).shiftRight bit)
    read.shiftLeft k
  copies q.p (L / q.p + 1) (word &&& low q.p)
end Modulus
def checkRow (n e L : ℕ) (qs : List Modulus) (m : ℕ) : Bool :=
  L < m ||
    sift (fun q => q.mask n e L m) qs (low (L+1) ^^^ (1 <<< m)) == 0
def check (n L : ℕ) (qs : List Modulus) : Bool :=
  (4^n * 2^177 ≤ L^(2*n)) &&
  L < n^9 && L < 16^n && qs.all Modulus.valid &&
  [0,1].all fun e =>
    (List.range 9).all fun i =>
      (List.range 15).all fun d =>
        checkRow n e L qs (3^(e*(n-2)) * (n^i * (d+1)^n))
def params : ℕ → ℕ × List Modulus
  | 5 => (425855, [⟨31, 5⟩, ⟨61, 13⟩, ⟨151, 32⟩, ⟨181, 132⟩, ⟨211, 14⟩, ⟨241, 15⟩,
    ⟨271, 28⟩, ⟨331, 31⟩, ⟨421, 20⟩, ⟨541, 129⟩, ⟨571, 109⟩, ⟨601, 24⟩, ⟨631, 43⟩])
  | 7 => (12792, [⟨43, 6⟩, ⟨127, 19⟩, ⟨211, 14⟩, ⟨337, 208⟩, ⟨379, 51⟩, ⟨421, 20⟩, ⟨463, 21⟩])
  | 11 => (529, [⟨67, 37⟩, ⟨199, 106⟩, ⟨331, 31⟩, ⟨397, 34⟩, ⟨463, 21⟩])
  | 13 => (225, [⟨79, 55⟩, ⟨157, 12⟩, ⟨313, 214⟩, ⟨547, 40⟩, ⟨859, 598⟩])
  | 17 => (74, [⟨103, 56⟩, ⟨307, 17⟩, ⟨409, 53⟩, ⟨613, 65⟩])
  | 19 => (51, [⟨229, 134⟩, ⟨457, 323⟩, ⟨571, 109⟩, ⟨1483, 38⟩, ⟨1597, 222⟩])
  | 23 => (29, [⟨139, 96⟩, ⟨277, 160⟩, ⟨691, 437⟩])
  | 29 => (17, [⟨349, 226⟩, ⟨523, 60⟩, ⟨1567, 1031⟩])
  | 31 => (15, [⟨373, 88⟩, ⟨1117, 120⟩, ⟨1303, 95⟩])
  | 37 => (11, [⟨223, 39⟩, ⟨1777, 1147⟩])
  | 41 => (9, [⟨739, 418⟩, ⟨1231, 126⟩])
  | 43 => (9, [⟨1033, 195⟩, ⟨1291, 944⟩])
  | 47 => (8, [⟨283, 44⟩, ⟨1129, 741⟩])
  | 53 => (7, [⟨3181, 440⟩, ⟨3499, 156⟩])
  | 59 => (6, [⟨709, 481⟩, ⟨1063, 719⟩, ⟨2833, 1532⟩])
  | 61 => (6, [⟨367, 83⟩, ⟨733, 425⟩, ⟨1831, 1158⟩])
  | _ => (0, [])
def checks : Bool :=
  (List.range 64).all fun n =>
    !(decide (5 ≤ n ∧ n.Prime)) || check n (params n).1 (params n).2
theorem verified : checks = true := by decide +kernel
end OAI.NumberTheory.Beal.TwoCubes.Sieve
end
end
end

-- OAI.NumberTheory.Beal.TwoCubes.Finite
section
namespace OAI.NumberTheory.Beal.TwoCubes
open Eisenstein QuadraticAlgebra
namespace Sieve
open Pair
private theorem pool_bit {i k len : ℕ} {f : ℕ → ℕ}
    (lt : i < len) (bit : (f i).testBit k) : (pool len f).testBit k := by
  apply unionBit (show i/32 < len/32+1 by omega)
  apply unionBit (show i % 32 < 32 by omega)
  change (f (i % 32 + 32*(i/32))).testBit k = true
  rwa [Nat.mod_add_div]
variable (S : Solution)
private theorem doubled :
    sqrtm3^S.e *
      (((S.A : Eisenstein) + S.B * sqrtm3)^S.n +
        (-1)^S.e * ((S.A : Eisenstein) - S.B * sqrtm3)^S.n) =
      (-1) * 3^(S.e*(S.n-1)) * (2 * S.s)^S.n := by
  rw [S.polar, S.polar', mul_pow, mul_pow, mul_left_comm ((-1)^S.e),
    ← mul_add, ← star_pow, mul_left_comm, S.eqn, mul_pow]
  ring
variable (q : Modulus)
private theorem residue (valid : q.valid) {a b t : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B)
    (ht : (t : ZMod q.p) = 2 * S.s) :
    q.lhs S.n S.e a b = q.target S.n S.e t := by
  simp only [Modulus.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  have root : (q.w : ZMod q.p)^2 + q.w + 1 = 0 := by
    simpa using congrArg (Nat.cast (R := ZMod q.p)) valid.2
  obtain ⟨f,hf⟩ := lift_omega root
  have fr : f sqrtm3 = 1 + 2*q.w := by rw [expand f sqrtm3, hf]; simp [sqrtm3]
  let D := q.p - 1
  let r := 1 + 2*q.w
  have d : (D : ZMod q.p) = -1 := by simp [D, Nat.cast_sub valid.1]
  change (r^S.e * ((a + b*r)^S.n + D^S.e * (a + D*(b*r))^S.n)) % q.p =
    (D * 3^(S.e*(S.n-1)) * t^S.n) % q.p
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  apply congrArg ZMod.val
  unfold r
  push_cast
  simpa [d, ha, hb, ht, fr, map_ofNat, sub_eq_add_neg] using congrArg f (doubled S)
private theorem pos (v : q.valid) : 0 < q.p :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
private theorem target_bit (v : q.valid) {a b : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B) :
    (q.targets S.n S.e).testBit (q.lhs S.n S.e a b) := by
  have : NeZero q.p := ⟨(pos q v).ne'⟩
  rw [residue S q v ha hb (ZMod.natCast_zmod_val _)]
  apply pool_bit (ZMod.val_lt _)
  exact show (1 <<< _).testBit _ = true from by
    rw [Nat.one_shiftLeft]
    exact Nat.testBit_two_pow_self
private theorem inserted {n i k : ℕ} (h : n.testBit i) :
    ((1 &&& (n >>> i)) <<< k).testBit k := by
  simpa [Nat.testBit_shiftLeft, Nat.testBit_shiftRight] using h
private theorem copied {p k L w : ℕ} (hp : 0 < p) (le : k ≤ L)
    (bit : w.testBit (k % p)) :
    (copies p (L / p + 1) (w &&& low p)).testBit k := by
  have lt : k < p * (L/p+1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div L p
    have := Nat.mod_lt L hp
    omega
  rw [copies_bit hp _ lt, Nat.testBit_and, bit, testBit_low (Nat.mod_lt k hp)]
  · rfl
  · refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [low_eq]
    exact Nat.sub_lt (by positivity) (by decide)
private def sparseCoord := if S.e = 0 then S.A.natAbs else S.B.natAbs
private def freeCoord := if S.e = 0 then S.B.natAbs else S.A.natAbs
variable (ha : 0 ≤ S.A) (hb : 0 ≤ S.B)
include ha hb
private theorem mask_bit (v : q.valid) {L : ℕ} (le : freeCoord S ≤ L) :
    (q.mask S.n S.e L (sparseCoord S)).testBit (freeCoord S) := by
  have hp := pos q v
  apply copied hp le
  apply pool_bit (show freeCoord S % q.p < min (L+1) q.p from
    lt_min (Nat.lt_succ_of_le ((Nat.mod_le ..).trans le)) (Nat.mod_lt _ hp))
  apply inserted
  apply target_bit S q v
  · have eq : (S.A.natAbs : ZMod q.p) = S.A := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]
  · have eq : (S.B.natAbs : ZMod q.p) = S.B := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]
private theorem reject {L : ℕ} (fle : freeCoord S ≤ L) (sle : sparseCoord S ≤ L)
    {qs : List Modulus} (valid : ∀ q ∈ qs, Modulus.valid q)
    (ok : checkRow S.n S.e L qs (sparseCoord S)) : False := by
  have ne : freeCoord S ≠ sparseCoord S := by
    have := S.off_diag
    unfold freeCoord sparseCoord
    split <;> omega
  have init : (low (L+1) ^^^ (1 <<< sparseCoord S)).testBit (freeCoord S) := by
    rw [Nat.testBit_xor, testBit_low (Nat.lt_succ_of_le fle),
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [ne.symm]
  have bit := sift_bit (fun q h => mask_bit S q ha hb (valid q h) fle) init
  simp only [checkRow, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  rw [ok.resolve_left (not_lt.mpr sle)] at bit
  simp at bit
variable (small : S.α.norm ^ S.n ≤ 2^177)
include small
private theorem bounds {L : ℕ} (large : 4^S.n * 2^177 ≤ L^(2*S.n)) :
    freeCoord S ≤ L ∧ sparseCoord S ≤ L := by
  have pn := S.prime.pos
  have norm : 4*S.α.norm ≤ (L:ℤ)^2 := by
    apply le_of_pow_le_pow_left₀ pn.ne' (by positivity)
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans (by exact_mod_cast large)
  have a2 : S.A^2 ≤ 4*S.α.norm := by linarith only [S.circle, sq_nonneg S.B]
  have b2 : S.B^2 ≤ 4*S.α.norm := by
    linarith only [S.circle, sq_nonneg S.A, sq_nonneg S.B]
  have a := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (a2.trans norm)
  have b := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (b2.trans norm)
  unfold freeCoord sparseCoord
  split <;> omega
private theorem reject_check {L : ℕ} {qs : List Modulus} (ok : check S.n L qs) :
    False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨large, capi⟩, capd⟩, valid⟩, rows⟩ := ok
  obtain ⟨fle,sle⟩ := bounds S ha hb small large
  obtain ⟨i,d,pos,sparse⟩ := S.sparse
  change sparseCoord S = _ at sparse
  have pn := S.prime.pos
  have le : S.n^i * d^S.n ≤ L := by
    rw [sparse] at sle
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) sle
  have ile : i < 9 := by
    by_contra! ge
    apply capi.not_ge
    calc
      _ ≤ S.n^i := Nat.pow_le_pow_right pn ge
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (pow_pos pos _)).trans le
  have dle : d < 16 := by
    by_contra! ge
    apply capd.not_ge
    calc
      _ ≤ d^S.n := Nat.pow_le_pow_left ge _
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (pow_pos pn _)).trans le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply reject S ha hb fle sle valid
  rw [sparse]
  exact rows S.e (by simpa using S.case_e) i ile d (by omega)
theorem impossible : False := by
  have lt : S.n < 64 := by
    by_contra! ge
    have : (7:ℤ)^64 ≤ 2^177 :=
      (pow_le_pow_right₀ (by decide) ge).trans
        ((pow_le_pow_left₀ (by decide) S.big _).trans small)
    exact (by decide : ¬ (7:ℤ)^64 ≤ 2^177) this
  have ok := (List.all_eq_true.mp verified) S.n (List.mem_range.mpr lt)
  simp only [decide_eq_true (And.intro S.five S.prime), Bool.not_true, Bool.false_or] at ok
  exact reject_check S ha hb small ok
end Sieve
end OAI.NumberTheory.Beal.TwoCubes
end

-- OAI.NumberTheory.Beal.TwoCubes.Main
section
namespace OAI.NumberTheory.Beal
open TwoCubes Cyclic
private theorem exclude (global : Global Shape.Local)
    {k : ℕ} (hp : k.Prime) (hk : 5 ≤ k)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^k) : False := by
  obtain ⟨S⟩ := exists_solution hp hk hx hy hz hc eq
  obtain ⟨T,a,b⟩ := S.normalized
  exact Sieve.impossible T a b (T.bound_norm global)
theorem exclude33k (global : Global Shape.Local)
    ⦃k : ℕ⦄ (hp : k.Prime) (hk : 5 ≤ k) : Exclude 3 3 k := by
  intro a b c h
  have odd3 : Odd 3 := by decide
  have a0 : (a:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.a_pos).ne'
  have b0 : (b:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.b_pos).ne'
  have cp : 0 < (c:ℤ) := Nat.cast_pos.mpr
    ((hp.odd_of_ne_two (by omega)).pow_pos_iff.mp h.c_pos)
  have ab := h.ab
  rw [Nat.coprime_pow_left_iff odd3.pos, Nat.coprime_pow_right_iff odd3.pos] at ab
  rcases h.eqn with e | e | e
  · apply exclude global hp hk a0 (neg_ne_zero.mpr b0) cp ab.isCoprime.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · apply exclude global hp hk b0 (neg_ne_zero.mpr a0) cp ab.isCoprime.symm.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · exact exclude global hp hk a0 b0 cp ab.isCoprime (by exact_mod_cast e.symm)
end OAI.NumberTheory.Beal
end

-- OAI.NumberTheory.Beal.Mordell.Signature34
section
namespace OAI.NumberTheory.Beal.Mordell
open Cyclic Real
theorem finite : Problem :=
  descent exclusion
variable (rat : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)
private theorem to_bits {x k : ℕ} (h : log x ≤ k * log 2) : x ≤ 2 ^ k := by
  by_contra! hn
  rw [← log_pow] at h
  exact h.not_gt (Real.log_lt_log (by positivity) (by exact_mod_cast hn))
private theorem from_ratio {x y : ℕ} (hx : 0 < x) (n : ℕ) (h : x ≤ 2 ^ n * y) :
    log x ≤ n * log 2 + log y := by
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hx.trans_le h)
  rw [← log_pow, ← log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)
include rat d6 d12 in
private theorem bounds {C A J : ℕ} (h : PrimitiveSum C A J)
    (fc : Full 3 C) (fa : Full 4 A) (fj : Full 7 J) :
    max A (max J C) ≤ 2 ^ 191 ∧ (Full 11 J → J ≤ 2 ^ 167) := by
  by_cases big : max C A ≤ 2 * J
  · have := rat.c3_lt h.cab fj fc (fa.mono (by decide)) big
    exact ⟨by omega, fun _ => by omega⟩
  let M := max A (max J C)
  have hp : 0 < M := h.b_pos.trans_le (le_max_left ..)
  have ma : M ≤ 2 * A := by have := h.a_le; unfold M; omega
  have large : log M ≤ 1 * log 2 + log A := by simpa using from_ratio hp 1 (by simpa using ma)
  rcases le_total (log M / 3) 10 with low|high
  · have hlow : M ≤ 2 ^ 167 :=
      to_bits (by push_cast; linarith only [low, log_two_gt_d9])
    unfold M at hlow
    exact ⟨by omega, fun _ => by omega⟩
  have joint {n : ℕ} {r : ℝ} (full : Full n J) (rate : LongWeight n r) :
      0.22362 * log A + r * log J ≤ log M / 3 + 2.333 := by
    rw [← max_eq_left high]
    exact d6.bound h.bca .four rate fa full fc
  have coarse : M ≤ 2 ^ 191 := by
    by_cases tiny : 256 * J ≤ A
    · have := d12.sharp h.acb fc (fj.mono (by decide)) fa tiny
      unfold M; omega
    have mid := from_ratio hp (y := J) 9 (by omega)
    apply to_bits
    push_cast at mid ⊢
    linarith only [joint fj .seven, large, mid, log_two_gt_d9]
  refine ⟨coarse, fun fj' => to_bits ?_⟩
  have upper : log M ≤ (191:ℕ) * log 2 := by
    rw [← log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast coarse)
  push_cast at upper ⊢
  linarith only [joint fj' .eleven, large, upper, log_two_gt_d9]
private theorem signs {a b c k : ℕ} (h : PrimitiveSum (a ^ 3) (b ^ 4) (c ^ k)) (hk : Odd k) :
    ∃ v z : ℤ, v.natAbs = a ∧ z.natAbs = c ∧
      (b : ℤ) ^ 4 + v ^ 3 = z ^ k := by
  have three : Odd 3 := by decide
  rcases h.eqn with e|e|e
  · refine ⟨-a, -c, by simp, by simp, ?_⟩
    rw [three.neg_pow, hk.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · refine ⟨-a, c, by simp, rfl, ?_⟩
    rw [three.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · exact ⟨a, c, rfl, rfl, by simp only [← Int.natCast_pow]; omega⟩
private theorem root_pos {a k : ℕ} (h : 0 < a ^ k) (hk : k ≠ 0) : 0 < a :=
  Nat.pos_of_ne_zero (fun e => h.ne' (e.symm ▸ zero_pow hk))
include rat d6 d12 in
theorem exclude34 (klein : Klein.HeightExclusion) :
    ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k := by
  intro k prime hk a b c h
  have odd := prime.odd_of_ne_two (by omega)
  have ha := root_pos h.a_pos (by decide)
  have hb := root_pos h.b_pos (by decide)
  have hc := root_pos h.c_pos prime.ne_zero
  have full := Full.pow hc k
  obtain ⟨coarse, fine⟩ := bounds rat d6 d12 h (Full.pow ha _) (Full.pow hb _) (full.mono hk)
  obtain ⟨v, z, hv, hz, eq⟩ := signs h odd
  have da : a ∣ a ^ 3 := dvd_pow_self _ (by decide)
  by_cases small : k = 7 ∨ c = 1
  · have reduce : z ^ 7 = z ^ k := by
      rcases small with rfl|unit
      · rfl
      have : z = 1 ∨ z = -1 := by omega
      rcases this with rfl|rfl
      · simp
      · rw [odd.neg_one_pow]
        decide
    apply klein b v z (eq.trans reduce.symm) (by omega) (by omega) (by omega)
    · rw [Int.gcd, hv]
      exact h.ab.symm.of_dvd (dvd_pow_self _ (by decide)) da
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      omega
    · rw [Int.natAbs_pow, hv]
      omega
    · rw [reduce, Int.natAbs_pow, hz]
      omega
  have large : 11 ≤ k := by
    have : k ≠ 9 := by rintro rfl; revert prime; decide
    rcases odd with ⟨m, rfl⟩
    omega
  have zabs : |z| = (c:ℤ) := by simp [← hz]
  have cube : a < 2 ^ 64 := by
    by_contra! big
    have := Nat.pow_le_pow_left big 3
    omega
  have cop : IsCoprime (-v) z := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_neg, hv, hz]
    exact h.ac.of_dvd da (dvd_pow_self _ prime.ne_zero)
  obtain ⟨m, rfl⟩ := odd
  apply finite (y := (b : ℤ) ^ 2) (m := m)
    (by rw [zabs]; omega) (by omega) _ (by omega) cop
  · grobner
  · rw [zabs]
    exact_mod_cast fine (full.mono large)
end OAI.NumberTheory.Beal.Mordell
end
