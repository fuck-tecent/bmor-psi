import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.PrimitiveSum
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Real
structure PrimitiveSum (a b c : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : a.Coprime b
  bc : b.Coprime c
  ac : a.Coprime c
  eqn : a = b+c ∨ b = a+c ∨ c = a+b
def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p
def logHt (a b c : ℕ) : ℝ := log (max a (max b c) : ℕ)
variable {a b c k m : ℕ}
lemma Full.mono (h : Full k a) (le : m ≤ k) : Full m a :=
  fun p hp hd => le.trans (h p hp hd)
lemma Full.pow (h : 0 < a) (k : ℕ) : Full k (a^k) := by
  intro p hp hd
  have ha := hp.dvd_of_dvd_pow hd
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right k (hp.factorization_pos_of_dvd h.ne' ha)
namespace PrimitiveSum
lemma bac (h : PrimitiveSum a b c) : PrimitiveSum b a c :=
  ⟨h.b_pos, h.a_pos, h.c_pos, h.ab.symm, h.ac, h.bc, by have := h.eqn; omega⟩
lemma acb (h : PrimitiveSum a b c) : PrimitiveSum a c b :=
  ⟨h.a_pos, h.c_pos, h.b_pos, h.ac, h.bc.symm, h.ab, by have := h.eqn; omega⟩
lemma bca (h : PrimitiveSum a b c) : PrimitiveSum b c a := h.bac.acb
lemma cab (h : PrimitiveSum a b c) : PrimitiveSum c a b := h.acb.bac
lemma cba (h : PrimitiveSum a b c) : PrimitiveSum c b a := h.bca.bac
lemma a_le (h : PrimitiveSum a b c) : a ≤ b+c := by have := h.eqn; omega
lemma b_le (h : PrimitiveSum a b c) : b ≤ a+c := h.bac.a_le
lemma c_le (h : PrimitiveSum a b c) : c ≤ a+b := h.cab.a_le
lemma loga_le (h : PrimitiveSum a b c) : log a ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.a_pos) (by exact_mod_cast le_max_left a (max b c))
lemma logb_le (h : PrimitiveSum a b c) : log b ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.b_pos)
    (by exact_mod_cast (le_max_left b c).trans (le_max_right a _))
lemma logc_le (h : PrimitiveSum a b c) : log c ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.c_pos)
    (by exact_mod_cast (le_max_right b c).trans (le_max_right a _))
end PrimitiveSum
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.ReducedPowers
section
section
namespace OAI.NumberTheory.Beal
def Exclude (i j k : ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, ¬PrimitiveSum (a^i) (b^j) (c^k)
def ReducedExponent (i : ℕ) : Prop := 3 ≤ i ∧ (i.Prime ∨ i = 4)
end OAI.NumberTheory.Beal
end
end

-- OAI.NumberTheory.Beal.Cyclic.DegreeSix
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real
inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906
inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718
structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333
end OAI.NumberTheory.Beal.Cyclic
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real
structure DegreeTwelve : Prop where
  bound {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    60 ≤ logHt T N Q →
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3
  lt {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    max N Q ≤ 2*T →
    max T (max N Q) < 2^206
  sharp {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    256*N ≤ Q →
    max T (max N Q) < 2^191
end OAI.NumberTheory.Beal.Cyclic
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.RationalBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real
structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2^74
  c6 {T U V : ℕ} :
    PrimitiveSum T U V → Full 3 T → Full 5 U → Full 6 V →
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30
  c3_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 7 T → Full 3 U → Full 3 V →
    max U V ≤ 2*T → max T (max U V) < 2^112
end OAI.NumberTheory.Beal.Cyclic
end
end
end

-- OAI.NumberTheory.Beal.Pair.Sieve
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Pair
def unionBits (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun a s => Nat.lor (f a) s) n
def low (n : Nat) : Nat :=
  (Nat.shiftLeft 1 n).sub 1
def copies (q n word : Nat) : Nat :=
  ((low (q*n)).div (low q)).mul word
def dots (i q : Nat) : Nat :=
  let d := unionBits q fun a =>
    let r := (a.pow i).mod q
    let s := (q.sub r).mod q
    Nat.lor (Nat.shiftLeft 1 (r.mul q)) (Nat.shiftLeft 1 (s.mul q))
  d ||| (d <<< (q*q))
def table (i j q step bias : Nat) : Nat :=
  unionBits q fun t =>
    let y := (step.mul t).add (q.sub (bias.mod q))
    let r := (y.pow j).mod q
    let shift := ((q.sub r).mul q).sub t
    (dots i q).shiftRight shift
def row (i j q step bias z : Nat) : Nat :=
  ((table i j q step bias).shiftRight (z.mul q)).land (low q)
def basic (i j q step bias count Z : Nat) : Nat :=
  copies q (count/q + 1) (row i j q step bias (Z.mod q))
def sift {α : Type} (f : α → Nat) : List α → Nat → Nat :=
  List.rec
    (fun m => m)
    (fun q _ next m =>
      Bool.rec (next (m.land (f q))) 0 (m.beq 0))
def bisect (i d : Nat) : Nat → Nat → Nat :=
  Nat.rec
    (fun a => a)
    (fun b next a =>
      let m := a.add (Nat.shiftLeft 1 b)
      next (Bool.rec a m ((m.pow i).ble d)))
def reject (i j Z : Nat) (y : Int) : Bool :=
  let d := ((Z : Int) - y^j).natAbs
  (y.natAbs == 0) || (d == 0) || (Nat.gcd Z y.natAbs != 1) ||
  let a := bisect i d 48 0
  (a^i < d && d < (a+1)^i)
def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun start m => m.beq 0 || (m.beq 1 && p start))
    (fun b next start m =>
      let width := Nat.shiftLeft 1 b
      m.beq 0 ||
        (next start (m.land (low width)) &&
          next (start.add width) (m.shiftRight width)))
def finish (i j Z : Nat) (read : Nat → Int) : Nat → Bool :=
  allBits (fun t => reject i j Z (read t)) 20 0
def initial (bias count z : Nat) : Nat :=
  let m := low count
  let rm := (1 <<< bias) ||| (1 <<< (bias+z))
  m &&& (m ^^^ rm)
def direct (i j k : Nat) (mods : List Nat) (bias count z : Nat) : Bool :=
  let Z := z^k
  let m := sift (fun q => basic i j (max 1 q) 1 bias count Z) mods (initial bias count z)
  finish i j Z (fun t => (t : Int) - bias) m
end OAI.NumberTheory.Beal.Pair
end
end
end

-- OAI.NumberTheory.Beal.Pair.SieveProof
section
section
namespace OAI.NumberTheory.Beal.Pair
structure Point (i j Z : ℕ) (y : ℤ) : Prop where
  ne : y ≠ 0
  cop : Z.Coprime y.natAbs
  pow : ∃ x : ℕ, 0 < x ∧ ((Z : ℤ) - y^j).natAbs = x^i
theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)
theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]
theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk
theorem shift_test {m k s : ℕ} (h : m.testBit k) :
    (m <<< s).testBit (s+k) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by simpa using h⟩
private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]
theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q) % q = k % q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]
private theorem duplicate_column {q d v : ℕ} (hv : v < q+q)
    (h : d.testBit (v % q * q)) :
    (d ||| (d <<< (q*q))).testBit (v*q) := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hv' : v < q
  · rw [Nat.mod_eq_of_lt hv'] at h
    exact .inl h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv')
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show u < q by omega)] at h
    right
    rw [add_mul]
    exact shift_test h
variable {i j Z : ℕ} {y : ℤ}
def HasPower (i j Z : ℕ) (y : ℤ) : Prop :=
  ∃ x : ℕ, ((Z : ℤ) - y^j).natAbs = x^i
theorem Point.power (pt : Point i j Z y) : HasPower i j Z y := by
  obtain ⟨x, _, hx⟩ := pt.pow
  exact ⟨x, hx⟩
private theorem dots_bit (pt : HasPower i j Z y) {q v : ℕ} (hq : 0 < q)
    (hv : v < q+q) (hvEq : (v : ZMod q) = Z - (y : ZMod q)^j) :
    (dots i q).testBit (v*q) := by
  obtain ⟨x, hx⟩ := pt
  let a := x % q
  let r := a^i % q
  let s := (q-r) % q
  have hr : (r : ZMod q) = x^i := by simp [r, a]
  have hs : (s : ZMod q) = -(x^i) := by
    rw [show s = (q-r) % q from rfl, ZMod.natCast_mod,
      Nat.cast_sub (show r ≤ q from (Nat.mod_lt _ hq).le), ZMod.natCast_self, hr, zero_sub]
  unfold dots
  apply duplicate_column hv
  apply unionBit (show a < q from Nat.mod_lt _ hq)
  change ((1 <<< (r*q)) ||| (1 <<< (s*q))).testBit _ = true
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.one_shiftLeft]
  have single {t : ℕ} (ht : t < q) (he : (v : ZMod q) = t) :
      (2^(t*q) : ℕ).testBit (v % q * q) := by
    rw [← ZMod.val_natCast, he, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
    exact Nat.testBit_two_pow_self
  rcases Int.natAbs_eq_iff.mp hx with hx | hx
  · left
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hr]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx
  · right
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hs]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx
theorem row_bit' (pt : HasPower i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z % q)).testBit t := by
  let u := step*t + (q - bias % q)
  let r := u^j % q
  have hr : r < q := Nat.mod_lt _ hq
  have hu : (u : ZMod q) = y := by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hq).le,
      ZMod.natCast_mod, ZMod.natCast_self, hy, zero_sub, sub_eq_add_neg]
  let z := Z % q
  have hz : z < q := Nat.mod_lt _ hq
  change (((table i j q step bias) >>> (z*q)) &&& low q).testBit t = true
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
  refine ⟨?_, testBit_low ht⟩
  unfold table
  apply unionBit ht
  change ((dots i q) >>> ((q-r)*q - t)).testBit (z*q + t) = true
  have hle : t ≤ (q-r)*q := by
    calc t ≤ q := ht.le
         _ = 1*q := (one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right q (by omega)
  rw [Nat.testBit_shiftRight,
    show (q-r)*q - t + (z*q+t) = (z+(q-r))*q by rw [add_mul]; omega]
  apply dots_bit pt hq (by omega)
  rw [Nat.cast_add, Nat.cast_sub hr.le]
  simp [z, r, hu, sub_eq_add_neg]
theorem row_bit (pt : Point i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z % q)).testBit t :=
  row_bit' pt.power hq ht hy
private theorem row_bound (i j q step bias z : ℕ) :
    row i j q step bias z < 2^q := by
  have h : row i j q step bias z ≤ low q := Nat.and_le_right
  rw [low_eq] at h
  exact lt_of_le_of_lt h (by have := Nat.two_pow_pos q; omega)
theorem basic_bit' (pt : HasPower i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t := by
  have h : t < q * (count/q + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div count q
    have := Nat.mod_lt count hq
    omega
  rw [basic, copies_bit hq (row_bound ..) h]
  apply row_bit' pt hq (Nat.mod_lt _ hq)
  rw [hy, ZMod.natCast_mod]
theorem basic_bit (pt : Point i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t :=
  basic_bit' pt.power hq ht hy
private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm
theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩
theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start+k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start+w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w+(k-w) = k := by omega
      have hm' : (m >>> w).testBit (k-w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'
private theorem reject_ok (h : reject i j Z y) (pt : Point i j Z y) : False := by
  obtain ⟨x,hx,hpow⟩ := pt.pow
  unfold reject at h
  dsimp only at h
  generalize bisect i _ 48 0 = a at h
  simp [pt.ne, hpow, hx.ne', pt.cop.gcd_eq_one] at h
  rcases le_or_gt x a with hxa | hxa
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.1
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.2
theorem finish_ok {read : ℕ → ℤ} {m t : ℕ}
    (h : finish i j Z read m)
    (pt : Point i j Z y) (he : read t = y) (hm : m.testBit t) : False := by
  apply reject_ok _ pt
  subst y
  unfold finish at h
  simpa using allBits_ok h hm
private theorem initial_bit {k z t bias count : ℕ} (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) :
    (initial bias count z).testBit t := by
  have h1 : bias ≠ t := by
    intro h
    exact pt.ne (by omega)
  have h2 : bias+z ≠ t := by
    intro h
    have hz : y = z := by omega
    have hc : (z^k).Coprime z := by simpa only [hz, Int.natAbs_natCast] using pt.cop
    have hone : z = 1 := by
      have hd : z ∣ z^k := dvd_pow_self z hk
      simpa [hc.gcd_eq_one] using Nat.dvd_gcd hd (dvd_refl z)
    obtain ⟨x,hx,hpow⟩ := pt.pow
    have hne : x^i ≠ 0 := (Nat.pow_pos hx).ne'
    exact hne (by rw [← hpow, hz, hone]; simp)
  simp only [initial, Nat.testBit_and, testBit_low ht, Nat.testBit_xor,
    Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, h1, h2]
  rfl
theorem direct_ok {k z t bias count : ℕ} {mods : List ℕ}
    (h : direct i j k mods bias count z) (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) : False := by
  unfold direct at h
  apply finish_ok (t := t) h pt he
  apply sift_bit _ (initial_bit hk pt he ht)
  intro q _
  apply basic_bit pt (by omega) ht
  rw [← he]
  simp
end OAI.NumberTheory.Beal.Pair
end
end

-- OAI.NumberTheory.Beal.IntegerDifference
section
section
namespace OAI.NumberTheory.Beal
structure Diff where
  p : ℕ
  n : ℕ
namespace Diff
def nat (n : ℕ) : Diff := ⟨n,0⟩
instance : Zero Diff := ⟨nat 0⟩
instance : Neg Diff := ⟨fun a => ⟨a.n, a.p⟩⟩
instance : Add Diff := ⟨fun a b => ⟨a.p+b.p, a.n+b.n⟩⟩
instance : Sub Diff := ⟨fun a b => a + -b⟩
instance : SMul ℕ Diff := ⟨fun k a => ⟨k*a.p, k*a.n⟩⟩
instance : Mul Diff := ⟨fun a b =>
  ⟨a.p*b.p+a.n*b.n, a.p*b.n+a.n*b.p⟩⟩
def pos (a : Diff) : ℕ := a.p - a.n
def neg (a : Diff) : ℕ := a.n - a.p
def mag (a : Diff) : ℕ := a.pos + a.neg
instance : Pow Diff ℕ := ⟨fun a k => ⟨a.mag ^ k, 2*(k % 2) * a.neg^k⟩⟩
def quot (a b : Diff) : Diff :=
  let t := a*b
  let d := b.mag^2
  ⟨t.pos / d, t.neg / d⟩
instance : NatCast Diff := ⟨nat⟩
instance : One Diff := ⟨nat 1⟩
instance : IntCast Diff := ⟨fun x => ⟨x.toNat, (-x).toNat⟩⟩
def equal (a b : Diff) : Bool := a.p + b.n == a.n + b.p
def val (a : Diff) : ℤ := a.p - (a.n : ℤ)
lemma val_mk (p n : ℕ) : val ⟨p,n⟩ = (p:ℤ) - n := rfl
lemma val_nat (n : ℕ) : (nat n).val = n := by simp [nat, val]
lemma pos_eq (a : Diff) : a.pos = a.val.toNat := by unfold pos val; omega
lemma neg_eq (a : Diff) : a.neg = (-a.val).toNat := by unfold neg val; omega
lemma mag_eq (a : Diff) : a.mag = a.val.natAbs := by rw [mag,pos_eq,neg_eq]; omega
lemma val_pow (a : Diff) (k : ℕ) : (a^k).val = a.val ^ k := by
  change ((a.mag^k : ℕ):ℤ) - ((2*(k % 2) * a.neg^k : ℕ):ℤ) = _
  rw [mag_eq, neg_eq, Nat.cast_pow, Int.natCast_natAbs]
  rcases Nat.even_or_odd k with h | h
  · simp [Nat.even_iff.mp h, h.pow_abs]
  · rw [Nat.odd_iff.mp h, mul_one, Nat.cast_mul, Nat.cast_pow]
    rcases le_total 0 a.val with ha | ha
    · simp [abs_of_nonneg ha, Int.toNat_of_nonpos (neg_nonpos.mpr ha), show k ≠ 0 by have := Nat.odd_iff.mp h; omega]
    · rw [abs_of_nonpos ha, Int.toNat_of_nonneg (neg_nonneg.mpr ha), h.neg_pow]
      push_cast
      ring
lemma val_zero : val 0 = 0 := rfl
lemma val_one : val 1 = 1 := rfl
lemma val_natCast (n : ℕ) : val n = n := val_nat n
lemma val_intCast (x : ℤ) : val x = x := by
  change (x.toNat : ℤ) - (-x).toNat = x
  omega
lemma val_neg (x : Diff) : (-x).val = -x.val := by
  change val ⟨x.n,x.p⟩ = _
  simp [val]
lemma val_add (x y : Diff) : (x+y).val = x.val + y.val := by
  change val ⟨x.p+y.p,x.n+y.n⟩ = _
  simp only [val,Nat.cast_add]
  omega
lemma val_sub (x y : Diff) : (x-y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add,val_neg,sub_eq_add_neg]
lemma val_mul (x y : Diff) : (x*y).val = x.val * y.val := by
  change val ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩ = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  ring
lemma val_smul (k : ℕ) (x : Diff) : (k • x).val = k • x.val := by
  change val ⟨k*x.p,k*x.n⟩ = _
  simp [val,mul_sub]
lemma equal_iff (a b : Diff) : a.equal b = true ↔ a.val = b.val := by
  rw [equal, beq_iff_eq, val, val]
  omega
lemma part_div (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x*d).toNat / d = x.toNat := by
  have dn : 0 ≤ (d:ℤ) := by omega
  rcases le_total 0 x with hx | hx
  · rw [Int.toNat_mul hx dn, Int.toNat_natCast, Nat.mul_div_cancel _ hd]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx dn),
      Nat.zero_div, Int.toNat_of_nonpos hx]
lemma val_quot {a b : Diff} {x : ℤ} (hb : b.val ≠ 0) (h : a.val = b.val * x) :
    (a.quot b).val = x := by
  have he : (a*b).val = x * ((b.mag^2 : ℕ):ℤ) := by
    rw [val_mul,h,mag_eq,Nat.cast_pow,Int.natAbs_sq]
    ring
  have hd : 0 < b.mag^2 := pow_pos (by rwa [mag_eq, Int.natAbs_pos]) _
  simp only [quot, val_mk, pos_eq, neg_eq, he, ← neg_mul, part_div _ hd]
  omega
end Diff
end OAI.NumberTheory.Beal
end
end
