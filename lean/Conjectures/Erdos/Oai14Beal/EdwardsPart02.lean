import Mathlib.Tactic.Ring
import Conjectures.Erdos.Oai14Beal.DescentIdentities
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart02
import Conjectures.Erdos.Oai14Beal.EdwardsKlein
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Conjectures.Erdos.Oai14Beal.EdwardsVerify
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
open OAI.NumberTheory.Beal.Tactic.PackedRing

/- OAI/NumberTheory/Beal/Edwards/Bridge.lean -/
section
namespace OAI.NumberTheory.Beal.Edwards

open Real

lemma log_close {M B : ℕ} (m : 0 < (M:ℝ)) (b : 0 < (B:ℝ)) (h : 31*M ≤ 32*B) :
    log M ≤ log B + 1/31 := by
  have hh : (M:ℝ)/B ≤ 32/31 := by
    have : 31*(M:ℝ) ≤ 32*B := by exact_mod_cast h
    apply (div_le_iff₀ b).mpr
    linarith only [this]
  have l := log_le_sub_one_of_pos (div_pos m b)
  rw [log_div m.ne' b.ne'] at l
  linarith only [hh,l]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma bound (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) {T N Q : ℕ}
    (h : PrimitiveSum T N Q) (t : Full 3 T) (n : Full 4 N) (q : Full 5 Q) :
    max T (max N Q) ≤ 2^270 := by
  let M := max T (max N Q)
  have hT : 0 < (T:ℝ) := by exact_mod_cast h.a_pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.b_pos
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast h.c_pos
  have hM : 0 < (M:ℝ) := by
    exact_mod_cast h.a_pos.trans_le (le_max_left T (max N Q))
  by_contra! big
  have hi : 187 < log M := by
    have bigger : (2:ℝ)^270 < M := by exact_mod_cast big
    have l := log_lt_log (by positivity) bigger
    rw [log_pow, Nat.cast_ofNat] at l
    linarith only [l, log_two_gt_d9]
  rcases le_total M (32*T) with large | small
  · have gain := d12.bound h t n (q.mono (by decide))
      (show 60 ≤ log M by linarith only [hi])
    have lT : log M ≤ 5*log 2 + log T := by
      have lh : (M:ℝ) ≤ 2^5 * T := by exact_mod_cast large
      have l := log_le_log hM lh
      rwa [log_mul (by positivity) hT.ne', log_pow, Nat.cast_ofNat] at l

    have ls : log (sqrt N + sqrt Q) ≤ log 2 + log M / 2 := by
      have s : sqrt N + sqrt Q ≤ 2 * sqrt M := by
        rw [two_mul]
        apply add_le_add <;> apply sqrt_le_sqrt <;> exact_mod_cast (by omega)
      have l := log_le_log (by positivity) s
      rwa [log_mul (by norm_num) (by positivity), log_sqrt hM.le] at l
    linarith only [lT, ls, gain, hi, log_two_lt_d9]
  · have gain := d6.bound h.cba .five .four q n t
    have mx : logHt Q N T = log M := by
      unfold logHt
      rw [show max Q (max N T) = M by omega]
    rw [mx, max_eq_left (by linarith only [hi] : 10 ≤ log M / 3)] at gain
    have hh := h.eqn
    have nclose := log_close hM hN (by omega)
    have qclose := log_close hM hQ (by omega)
    linarith only [gain, nclose, qclose, hi]

theorem via_bad (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve)
    (contra : ∀ z y, ¬Bad z y) :
    Exclude 3 4 5 := by
  intro a b c h
  have base_pos {a k : ℕ} (k0 : k ≠ 0) (hp : 0 < a^k) : 0 < a := by
    cases a
    · rw [zero_pow k0] at hp; exact hp
    · omega
  have pa := base_pos (by decide) h.a_pos
  have pb := base_pos (by decide) h.b_pos
  have pc := base_pos (by decide) h.c_pos
  obtain ⟨z,y,hz,hy,eqn⟩ : ∃ z y : ℤ, z.natAbs = c ∧ y.natAbs = a ∧
      z^5 + y^3 + (b:ℤ)^4 = 0 := by
    rcases h.eqn with ha|hb|hc
    · have e : (a:ℤ)^3 = (b:ℤ)^4 + (c:ℤ)^5 := by exact_mod_cast ha
      exact ⟨c,-(a:ℤ), by simp, by simp, by linarith only [e]⟩
    · have e : (b:ℤ)^4 = (a:ℤ)^3 + (c:ℤ)^5 := by exact_mod_cast hb
      exact ⟨-(c:ℤ),-(a:ℤ), by simp, by simp, by linarith only [e]⟩
    · have e : (c:ℤ)^5 = (a:ℤ)^3 + (b:ℤ)^4 := by exact_mod_cast hc
      exact ⟨-(c:ℤ),a, by simp, by simp, by linarith only [e]⟩

  apply contra z y
  constructor
  · exact Int.natAbs_pos.mp (hz.symm ▸ pc)
  · exact Int.natAbs_pos.mp (hy.symm ▸ pa)
  · change z.natAbs.Coprime y.natAbs
    rw [hz,hy]
    exact Nat.Coprime.of_dvd (dvd_pow_self _ (by decide))
      (dvd_pow_self _ (by decide)) h.ac.symm
  · simp only [height, hz, hy]
    apply le_trans _ (bound d6 d12 h (Full.pow pa 3) (Full.pow pb 4) (Full.pow pc 5))
    exact max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
  · exact ⟨b,pb,eqn⟩

end OAI.NumberTheory.Beal.Edwards

end

/- OAI/NumberTheory/Beal/Edwards/Sound.lean -/
section
namespace OAI.NumberTheory.Beal.Edwards.Search

lemma preserves : Preserves Diff.val :=
  ⟨Diff.val_zero, Diff.val_add, Diff.val_neg, Diff.val_sub,
    Diff.val_mul, Diff.val_pow, Diff.val_smul⟩

lemma loop_ok {n i : ℕ} {p : ℕ → Bool} (h : loop n p) (hi : i < n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Bool.rec (motive := fun _ => Bool) false (loop n p) (p n) = true at h
    cases e : p n
    · rw [e] at h
      contradiction
    rw [e] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih h lt
    · exact e

lemma both_ok {x : ℤ} {p : Diff → Bool} (h : both x.natAbs p) :
    ∃ a : Diff, a.val = x ∧ p a := by
  simp only [both, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  by_cases hx : 0 ≤ x
  · exact ⟨_, by rw [Diff.val_nat, Int.natAbs_of_nonneg hx], h.1⟩
  · exact ⟨-Diff.nat x.natAbs, by rw [preserves.neg, Diff.val_nat]; omega, h.2.resolve_left (by omega)⟩

lemma no_gap {x e r : ℕ} (h : r^e < x^e) (h' : x^e < (r+1)^e) : False := by
  rcases le_or_gt x r with le | lt
  · exact (Nat.pow_le_pow_left le _).not_gt h
  · exact (Nat.pow_le_pow_left lt _).not_gt h'

def decode (v : Form Diff) : Form ℤ := v.map Diff.val

lemma content_dvd (v : Form Diff) (i : Slot) :
    (content v : ℤ) ∣ (decode v).get i := by
  rw [decode, Form.get_map]
  suffices hd : content v ∣ (v.get i).mag by
    rw [Diff.mag_eq] at hd
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd
  have mem : i ∈ slots := by cases i <;> simp [slots]
  unfold content
  generalize slots = xs at mem ⊢
  induction xs with
  | nil => simp at mem
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|hm
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hm)

lemma eval_empty {R : Type} [CommRing R] (m : R) (n : ℕ) :
    (Form.ofFn (fun _ => 0)).eval m n = (0,0) := by
  simp [Form.eval, Form.ofFn, Form.hor10]

lemma content_one (v : Form Diff) (l : Last (decode v)) : content v = 1 := by
  obtain ⟨m,n,_,_,_,b⟩ := l.represents
  let d := content v
  have empty : (decode v).map (Int.cast (R := ZMod d)) = Form.ofFn (fun _ => 0) := by
    refine Form.ext fun i => ?_
    rw [Form.get_map, Form.get_ofFn, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact content_dvd v i
  have ee := (intCast_preserves (ZMod d)).eval (decode v) m n
  rw [empty, eval_empty, Prod.mk.injEq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at ee
  have hd := Int.dvd_gcd ee.1 ee.2
  rw [b.primitive] at hd
  exact Nat.eq_one_of_dvd_one hd

lemma val_eval (v : Form Diff) (m : Diff) (n : ℕ) :
    ((eval v m n).1.val, (eval v m n).2.val) = (decode v).eval m.val n := by
  rw [eval_eq, decode, preserves.eval]

lemma ht_eval (v : Form Diff) (m : Diff) (n : ℕ) :
    ht (eval v m n) = height ((decode v).eval m.val n) := by
  rw [← val_eval]
  simp only [ht, Diff.mag_eq, height]

lemma reject_ok (zy : Diff × Diff) (h : reject zy) (b : Bad zy.1.val zy.2.val) : False := by
  obtain ⟨u,hu,eqn⟩ := b.equation
  have hd : (-(zy.1^5 + zy.2^3)).pos = u^4 := by
    rw [Diff.pos_eq, preserves.neg, preserves.add, Diff.val_pow, Diff.val_pow,
      neg_eq_of_add_eq_zero_right eqn, ← Nat.cast_pow, Int.toNat_natCast]
  have hp : zy.1.val.natAbs.gcd zy.2.val.natAbs = 1 := b.primitive
  rw [reject_eq] at h
  simp only [rejectBody, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.ble_eq, not_le, Diff.mag_eq, hd] at h
  rcases h with (((g | e) | e) | e) | gap
  · exact g hp
  · exact b.nonzeroZ (by omega)
  · exact b.nonzeroY (by omega)
  · exact (pow_pos hu _).ne' e
  · exact no_gap gap.1 gap.2

lemma finish_ok (v : Form Diff) (h : finish v) (l : Last (decode v)) : False := by
  simp only [finish, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ht_eval,
    preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_one] at h
  rcases h with (((ne | lt) | lt) | lt) | scan
  · exact ne (content_one v l)
  · exact l.small1.not_gt lt
  · exact l.small2.not_gt lt
  · exact l.small3.not_gt lt
  obtain ⟨m,n,bm,bn,cp,b⟩ := l.represents
  let k := (m+25).toNat
  let t : Diff := ⟨k,25⟩
  have hk : k < 51 := by dsimp [k]; omega
  have et : t.val = m := by dsimp only [t,k,Diff.val]; omega
  have row := loop_ok scan hk
  change loop 16 _ = true at row
  have hh := loop_ok row (show n < 16 by omega)
  change ((t.mag.gcd n != 1) || reject (eval v t n)) = true at hh
  rw [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | r
  · apply ne
    rw [Diff.mag_eq, et]
    exact cp
  · apply reject_ok _ r
    have ee := val_eval v t n
    rw [et] at ee
    rw [← ee] at b
    exact b

lemma recover_ok {w : Form Diff} {d k : Diff} {v : Form ℤ}
    (h : recover w d k) (hd : d.val ≠ 0)
    (eqn : v.scale d.val = (decode w).shear k.val) (l : Last v) : False := by
  let u := shear w k
  have ee : u.map Diff.val = v.scale d.val := by
    simp only [u, shear_eq, preserves.shear, eqn, decode]
  have ev (i : Slot) : (u.get i).val = d.val^i.deg * v.get i := by
    rw [← Form.get_map Diff.val, ee, Form.get_scale]
  have ex (i : Slot) : (u.get i).mag % d.mag^i.deg = 0 := by
    rw [Diff.mag_eq, ev, Int.natAbs_mul, Int.natAbs_pow, Diff.mag_eq, Nat.mul_mod_right]
  simp only [recover, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with (ne | ne) | f
  · exact ne (ex .i11)
  · exact ne (ex .i12)

  have eu : decode (unscale u d) = v := by
    refine Form.ext fun i => ?_
    rw [decode, Form.get_map, unscale, Form.get_ofFn]
    refine Diff.val_quot (by rw [Diff.val_pow]; exact pow_ne_zero _ hd) ?_
    rw [Diff.val_pow, ev]
  apply finish_ok _ f
  show Last (decode (unscale u d))
  rwa [eu]

lemma loop_positive {n : ℕ} {p : ℕ → Bool}
    (h : loop n (fun i => p (i+1))) {i : ℕ} (hi : 0 < i) (bi : i ≤ n) : p i := by
  cases i with
  | zero => omega
  | succ k =>
    have hh := loop_ok h (show k < n from bi)
    exact hh

lemma zero_impossible {v : Form ℤ} {x y : ℤ} (o : Obstruction v x y 0) : False := by
  have hy := o.nonzero.resolve_left (by simp)
  have ey : y = -v.a1^2 := by simpa using o.hessian
  have ex : x = v.a1^3 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [o.jacobian, ey]
    ring
  have hb : 0 < v.a1 := by
    have nx := o.nonneg
    rw [ex] at nx
    have nn : 0 ≤ v.a1 := (show Odd 3 from ⟨1,rfl⟩).pow_nonneg_iff.mp nx
    exact lt_of_le_of_ne nn fun e => hy (by simp [ey, ← e])

  let b := v.a1.natAbs
  have eb : (b:ℤ) = v.a1 := Int.natAbs_of_nonneg hb.le
  have hz : zeroCase b :=
    loop_positive (p := zeroCase) zero_verified (by omega)
      (by have := o.boundB; dsimp [b]; omega)

  have ed : (-Diff.nat (2*b^2)).val = 2*y := by
    rw [preserves.neg, Diff.val_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, eb, ey, mul_neg]
  have cw : decode (frameY b) = (chartY x y 0).scale 2 := by
    rw [decode, frameY_eq, frameYBody, preserves.scale, preserves.map_chartY]
    simp only [preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_pow, Nat.cast_ofNat,
      eb, ex, ey]

  have bc : v.a2.natAbs < b+1 := by have := o.boundC; dsimp [b]; omega
  simp only [zeroCase] at hz
  have hh := loop_ok hz bc
  simp only [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | s
  · apply ne
    rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast]
    refine ⟨v.a3, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, eb]
    norm_num
    have rel := o.transvectant
    rw [zero_mul] at rel
    omega
  obtain ⟨k,ek,hk⟩ := both_ok s
  refine recover_ok hk (by rw [ed]; omega) ?_ o.last
  rw [ed, cw, o.recoverY, preserves.neg, preserves.smul, ek, nsmul_eq_mul,
    eb, zero_mul, zero_sub]

lemma candidates_ok {x : ℕ} {y z : Diff} {v : Form ℤ}
    (h : candidates x y z) (hz : z.val ≠ 0)
    (o : Obstruction v (x:ℤ) y.val z.val) : False := by
  have cw : decode (frameZ (.nat x) y z) = chartZ (x:ℤ) y.val z.val := by
    rw [decode, frameZ_eq, preserves.map_chartZ, Diff.val_nat]
  have bb : v.a1.natAbs < (600+z.mag)/2+1 := by
    rw [Diff.mag_eq]
    have := o.boundB
    omega
  have et : (y + Diff.nat (v.a1.natAbs^2)).mag = z.mag * v.a2.natAbs := by
    rw [Diff.mag_eq, preserves.add, Diff.val_nat, Nat.cast_pow, Int.natAbs_sq, o.hessian,
      sub_add_cancel, Int.natAbs_mul, Diff.mag_eq]
  simp only [candidates_eq, candidatesBody] at h
  have hh := loop_ok h bb
  simp only [et, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.ble_eq] at hh
  rcases hh with (ne | gt) | s
  · exact ne (Nat.mul_mod_right _ _)
  · apply gt
    rw [Diff.mag_eq]
    exact Nat.mul_le_mul_left _ o.boundC
  obtain ⟨b,eb,hb⟩ := both_ok s
  refine recover_ok hb hz ?_ o.last
  rw [cw, eb, o.recoverZ]

lemma test_ok {y z : Diff} {v : Form ℤ} {x : ℤ}
    (h : test y z) (hz : z.val ≠ 0) (o : Obstruction v x y.val z.val) : False := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, x = u := ⟨x.toNat, (Int.toNat_of_nonneg o.nonneg).symm⟩
  have ea : (-(z^5 + y^3)).val = ((u^2 : ℕ):ℤ) := by
    rw [preserves.neg, preserves.add, Diff.val_pow, Diff.val_pow, Nat.cast_pow,
      neg_eq_of_add_eq_zero_right o.syzygy]
  have en : (-(z^5 + y^3)).neg = 0 := by rw [Diff.neg_eq, ea]; omega
  have ep : (-(z^5 + y^3)).pos = u^2 := by rw [Diff.pos_eq, ea, Int.toNat_natCast]
  simp only [test, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ep] at h
  rcases h with (ne | gap) | ⟨eq, hc⟩
  · exact ne en
  · exact no_gap gap.1 gap.2
  rw [(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq] at hc
  exact candidates_ok hc hz o

lemma via_sieve {z : ℕ} {y : ℤ}
    (scan : nonzeroCase z) (hy : y.natAbs ≤ 90000)
    (hp : Pair.HasPower 2 3 (z^5) y) :
    ∃ a : Diff, a.val = y ∧ test a (-Diff.nat z) ∧ test (-a) (.nat z) := by
  let t := (y+90000).toNat
  have ht : t < 180001 := by dsimp [t]; omega
  have ey : y = (t:ℤ) - (90000:ℕ) := by dsimp [t]; omega
  have bit : (mask z).testBit t := by
    unfold mask
    apply Pair.sift_bit _ (Pair.testBit_low ht)
    intro q _
    apply Pair.basic_bit' hp (by omega) ht
    rw [ey]
    simp
  unfold nonzeroCase at scan
  have tests := Pair.allBits_ok scan bit
  rw [zero_add] at tests
  simp only [bothTests, Bool.and_eq_true] at tests
  exact ⟨⟨t,90000⟩, ey.symm, tests⟩

theorem impossible {v : Form ℤ} {x y z : ℤ} (o : Obstruction v x y z) : False := by
  by_cases hz : z = 0
  · subst z
    exact zero_impossible o
  have scan := loop_positive (p := nonzeroCase) nonzero_verified
    (Int.natAbs_pos.mpr hz) o.boundZ
  rcases le_total 0 z with pos | neg
  · have ez := Int.natAbs_of_nonneg pos
    have p : Pair.HasPower 2 3 (z.natAbs^5) (-y) := by
      refine ⟨x.natAbs, ?_⟩
      rw [Nat.cast_pow, ez, show (-y)^3 = -(y^3) by ring, sub_neg_eq_add,
        eq_neg_of_add_eq_zero_left o.syzygy, Int.natAbs_neg, Int.natAbs_pow]
    obtain ⟨a,ea,_,h⟩ := via_sieve scan (by simpa using o.boundY) p
    apply test_ok (v := v) (x := x) h (by rwa [Diff.val_nat,ez])
    rwa [Diff.val_nat, ez, preserves.neg, ea, neg_neg]
  · have ez : (z.natAbs : ℤ) = -z := by omega
    have p : Pair.HasPower 2 3 (z.natAbs^5) y := by
      refine ⟨x.natAbs, ?_⟩
      rw [Nat.cast_pow, ez, show (-z)^5-y^3 = -(z^5+y^3) by ring,
        neg_eq_of_add_eq_zero_right o.syzygy, Int.natAbs_pow]
    obtain ⟨a,ea,h,_⟩ := via_sieve scan o.boundY p
    apply test_ok (v := v) (x := x) h (by rwa [preserves.neg, Diff.val_nat, ez, neg_neg])
    rwa [ea, preserves.neg, Diff.val_nat, ez, neg_neg]

end OAI.NumberTheory.Beal.Edwards.Search

end

/- OAI/NumberTheory/Beal/Edwards/Bounds.lean -/
section
section

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

def dot (P Q : Point) : ℝ := P.u * Q.u + P.v * Q.v

def N (P : Point) : ℝ := dot P P

def quarterTurn (P : Point) : Point := ⟨-P.v, P.u⟩

lemma N_nonneg (P : Point) : 0 ≤ N P := by
  simpa only [N, dot, sq] using add_nonneg (sq_nonneg P.u) (sq_nonneg P.v)

lemma gram (P Q : Point) :
    N P * N Q = det P Q ^ 2 + dot P Q ^ 2 := by
  unfold N dot det
  exact DescentIdentities.eq0_0 ([P.u, P.v, Q.u, Q.v] : List ℝ)

lemma det_sq_le (P Q : Point) : det P Q ^ 2 ≤ N P * N Q := by
  rw [gram]
  exact le_add_of_nonneg_right (sq_nonneg _)

structure Angular (P : Point) : Prop where
  z_le : |Z P| ≤ 320 * N P ^ 6
  y_le : |Y P| ≤ 20736 * N P ^ 10
  lower : 256 * N P ^ 6 ≤ -Z P ∨ 10000 * N P ^ 10 ≤ -Y P
  b_le : polarCoeff1 P (quarterTurn P) ^ 2 ≤ (144 * N P ^ 6)^2
  c_le : (6 * polarCoeff2 P (quarterTurn P)) ^ 2 ≤ Z P ^ 2

private lemma cert (k w : ℝ) {x y : ℝ} (hk : 0 < k) (hw : 0 ≤ w)
    (e : k * (y - x) = w) : x ≤ y :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right (e.symm ▸ hw) hk)

lemma angular (P : Point) : Angular P := by
  let e := P.u^2 - P.v^2
  let f := P.u * P.v
  let d := N P ^ 2
  let t := f * (e + f)
  let a := 19*t + 3*d
  let b := 9*d - 22*t
  let c := d - 5*t
  have ha : 0 ≤ a :=
    cert 12 ((6*e + 19*f)^2 + 11*f^2) (by positivity) (by positivity)
      (by dsimp only [a, t, d, e, f, N, dot]; exact DescentIdentities.eq1_0 ([P.u, P.v] : List ℝ))
  have hb : 0 ≤ b :=
    cert 9 ((9*e - 11*f)^2 + 5*f^2) (by positivity) (by positivity)
      (by dsimp only [b, t, d, e, f, N, dot]; exact DescentIdentities.eq2_0 ([P.u, P.v] : List ℝ))

  constructor
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact cert 237
        (64 * (137*a + 86*b) * (d-3*t)^2) (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Z]; exact DescentIdentities.eq3_0 ([P.u, P.v] : List ℝ))
    · exact cert 13312053
        (64 * (103055*a^3 + 312090*a^2*b + 154932*a*b^2 + 1166*b^3))
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Z]; exact DescentIdentities.eq4_0 ([P.u, P.v] : List ℝ))
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact cert 493039
        (768 * (108622*a^3 + 182493*a^2*b + 174984*a*b^2 + 99979*b^3) * t^2)
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Y]; exact DescentIdentities.eq5_0 ([P.u, P.v] : List ℝ))
    · exact cert 9231169197
        (256 * (1508882*a^5 + 35592295*a^4*b + 71581880*a^3*b^2 +
          66103520*a^2*b^3 + 32494630*a*b^4 + 4052387*b^5))
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Y]; exact DescentIdentities.eq6_0 ([P.u, P.v] : List ℝ))

  · rcases le_total c 0 with h | h
    · left
      let r := -c
      have hr : 0 ≤ r := neg_nonneg.mpr h
      exact cert 12167
        (64 * (7223*r^3 + 9300*r^2*b + 1662*r*b^2 + 13*b^3))
        (by positivity) (by positivity)
        (by dsimp only [r,c,b,t,d,e,f,N,dot,Z]; exact DescentIdentities.eq7_0 ([P.u, P.v] : List ℝ))
    · right
      exact cert 2839714
        (784027*a^5 + 32874625*a^4*c + 309774190*a^3*c^2 +
          1308981410*a^2*c^3 + 2331254375*a*c^4 + 495307373*c^5)
        (by positivity) (by positivity)
        (by dsimp only [c,a,t,d,e,f,N,dot,Y]; exact DescentIdentities.eq8_0 ([P.u, P.v] : List ℝ))
  · exact cert 38950081
      (256 * (1405684*a^4 + 7501264*a^3*b + 27020895*a^2*b^2 +
        22737874*a*b^3 + 5472625*b^4) * t^2)
      (by positivity) (by positivity)
      (by dsimp only [a,b,t,d,e,f,N,dot,polarCoeff1,quarterTurn]; exact DescentIdentities.eq9_0 ([P.u, P.v] : List ℝ))
  · exact cert 6241
      (1658880 * (5*a^2 + 1840*a*b + 773*b^2) * t^4)
      (by positivity) (by positivity)
      (by dsimp only [a,b,t,d,e,f,N,dot,Z,polarCoeff2,quarterTurn]; exact DescentIdentities.eq10_0 ([P.u, P.v] : List ℝ))

def size (P : Point) : ℝ := max (|Z P| ^ 5) (|Y P| ^ 3)

lemma size_low (P : Point) : 10^12 * N P ^ 30 ≤ size P := by
  have hn := N_nonneg P
  rcases (angular P).lower with h|h
  · calc
      _ ≤ (256 * N P ^ 6)^5 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ |Z P|^5 := pow_le_pow_left₀ (by positivity) (h.trans (neg_le_abs _)) _
      _ ≤ _ := le_max_left _ _
  · calc
      _ ≤ (10000 * N P ^ 10)^3 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ |Y P|^3 := pow_le_pow_left₀ (by positivity) (h.trans (neg_le_abs _)) _
      _ ≤ _ := le_max_right _ _

lemma size_high (P : Point) : size P ≤ 10^13 * N P ^ 30 := by
  have hn := N_nonneg P
  refine max_le ?_ ?_
  · apply (pow_le_pow_left₀ (abs_nonneg _) (angular P).z_le 5).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · apply (pow_le_pow_left₀ (abs_nonneg _) (angular P).y_le 3).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma size_compare {P Q : Point} (h : 0.999 * N P ≤ N Q) :
    size P ≤ 16 * size Q := by
  have hn := N_nonneg P
  calc
    _ ≤ _ := size_high P
    _ ≤ 16 * (10^12 * (0.999 * N P)^30) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 16 * (10^12 * N Q^30) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (size_low Q) (by norm_num)

lemma N_low {P : Point} (h : 1 ≤ size P) : 0.36 ≤ N P := by
  by_contra! h'
  apply (h.trans (size_high P)).not_gt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h'.le 30) (by positivity)) (by norm_num)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma N_high {P : Point} (h : size P ≤ 2^270) : N P ≤ 204 := by
  by_contra! h'
  apply ((size_low P).trans h).not_gt
  exact lt_of_lt_of_le (by rw [show 270 = 135 + 135 by rfl, pow_add]; norm_num) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) h'.le 30) (by positivity))

structure ShortPair (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  low : 0.36 ≤ N P
  ordered : 0.999 * N P ≤ N Q
  centered : |dot P Q| ≤ 0.5 * N P

namespace ShortPair

variable {P Q : Point} (h : ShortPair P Q)
include h

lemma pos : 0 < N P := lt_of_lt_of_le (by norm_num) h.low

lemma gram_le : N P * N Q ≤ 1 + (0.5 * N P)^2 := by
  rw [gram, h.det_sq, ← sq_abs (dot P Q)]
  gcongr
  exact h.centered

lemma high : N P ≤ 1.156 := by
  by_contra! hb
  linarith only [
    mul_le_mul_of_nonneg_left h.ordered (N_nonneg P),
    h.gram_le,
    pow_le_pow_left₀ (by norm_num) hb.le 2]

lemma high' : N Q ≤ 3.1 := by
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [
    mul_le_mul_of_nonneg_left h.high (N_nonneg P),
    h.low, h.gram_le]

lemma boundZ : |Z P| ≤ 768 := by
  apply (angular P).z_le.trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h.high 6) (by positivity)).trans (by norm_num)

lemma boundY : |Y P| ≤ 90000 := by
  apply (angular P).y_le.trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h.high 10) (by positivity)).trans (by norm_num)

lemma boundB : 2 * |polarCoeff1 P Q| ≤ 600 + |Z P| := by
  have idn :
      N P * polarCoeff1 P Q = det P Q * polarCoeff1 P (quarterTurn P) + dot P Q * Z P := by
    dsimp only [N, dot, polarCoeff1, det, quarterTurn, Z]; exact DescentIdentities.eq11_0 ([Q.u, Q.v, P.u, P.v] : List ℝ)
  have hN := N_nonneg P
  have hdet : |det P Q| = 1 := by
    rcases sq_eq_one_iff.mp h.det_sq with e | e <;> simp [e]
  have absB : |polarCoeff1 P (quarterTurn P)| ≤ 144 * N P ^ 6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (angular P).b_le
  have step : N P * |polarCoeff1 P Q| ≤ 144 * N P ^ 6 + 0.5 * N P * |Z P| := by
    rw [← abs_of_nonneg hN, ← abs_mul, idn, abs_of_nonneg hN]
    apply (abs_add_le _ _).trans
    rw [abs_mul, hdet, one_mul, abs_mul]
    exact add_le_add absB (mul_le_mul_of_nonneg_right h.centered (abs_nonneg _))
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [step,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN h.high 5) hN, hN]

lemma boundC : |polarCoeff2 P Q| ≤ |polarCoeff1 P Q| + 2 * |Z P| := by
  have idn : N P ^ 2 * polarCoeff2 P Q =
      det P Q ^ 2 * polarCoeff2 P (quarterTurn P) +
      2 * dot P Q * N P * polarCoeff1 P Q -
      dot P Q ^ 2 * Z P := by
    dsimp only [N, dot, polarCoeff1, polarCoeff2, det, quarterTurn, Z]; exact DescentIdentities.eq12_0 ([Q.u, Q.v, P.u, P.v] : List ℝ)
  have hN := N_nonneg P
  have hd := h.centered
  have absC : 6 * |polarCoeff2 P (quarterTurn P)| ≤ |Z P| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [mul_pow, sq_abs, sq_abs, ← mul_pow]
    exact (angular P).c_le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  calc
    N P ^ 2 * |polarCoeff2 P Q|
        = |polarCoeff2 P (quarterTurn P) + 2 * dot P Q * N P * polarCoeff1 P Q - dot P Q^2 * Z P| := by
          rw [h.det_sq, one_mul] at idn
          rw [← idn, abs_mul, abs_of_nonneg (sq_nonneg (N P))]
    _ ≤ |polarCoeff2 P (quarterTurn P)| + |2 * dot P Q * N P * polarCoeff1 P Q| +
          |dot P Q^2 * Z P| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |polarCoeff2 P (quarterTurn P)| + 2 * (0.5 * N P) * N P * |polarCoeff1 P Q| +
          (0.5 * N P)^2 * |Z P| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hN, show |(2:ℝ)| = 2 by norm_num]
        gcongr

    _ ≤ N P ^ 2 * (|polarCoeff1 P Q| + 2 * |Z P|) := by
      linarith only [absC, abs_nonneg (Z P),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.low 2)
          (abs_nonneg (Z P))]

lemma size_plus : size Q ≤ 16 * size (add P Q) := by
  have e : N (add P Q) = N P + N Q + 2 * dot P Q := by
    dsimp only [N, dot, add]; exact DescentIdentities.eq13_0 ([P.u, Q.u, P.v, Q.v] : List ℝ)
  apply size_compare
  linarith only [e, (abs_le.mp h.centered).1, N_nonneg Q]

lemma size_minus : size Q ≤ 16 * size (add (dil (-1) P) Q) := by
  have e : N (add (dil (-1) P) Q) = N P + N Q - 2 * dot P Q := by
    dsimp only [N, dot, add, dil]; exact DescentIdentities.eq14_0 ([P.u, Q.u, P.v, Q.v] : List ℝ)
  apply size_compare
  linarith only [e, (abs_le.mp h.centered).2, N_nonneg Q]

lemma box {m n : ℝ} (hs : size (add (dil m P) (dil n Q)) ≤ 2^270) :
    |m| < 26 ∧ |n| < 16 := by
  let R := add (dil m P) (dil n Q)
  have hR : N R ≤ 204 := N_high hs
  have hm : det R Q = m * det P Q := by
    dsimp only [R, add, dil, det]; exact DescentIdentities.eq15_0 ([m, P.u, n, Q.u, Q.v, P.v] : List ℝ)
  have hn : det P R = n * det P Q := by
    dsimp only [R, add, dil, det]; exact DescentIdentities.eq16_0 ([P.u, m, P.v, n, Q.v, Q.u] : List ℝ)
  have hm' := (det_sq_le R Q).trans
    (mul_le_mul hR h.high' (N_nonneg Q) (by positivity))
  have hn' := (det_sq_le P R).trans
    (mul_le_mul h.high hR (N_nonneg R) (by positivity))
  rw [hm, mul_pow, h.det_sq, mul_one] at hm'
  rw [hn, mul_pow, h.det_sq, mul_one] at hn'
  exact ⟨abs_lt.mpr (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hm' (by norm_num)) (by positivity)),
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hn' (by norm_num)) (by positivity))⟩

end ShortPair

end
end OAI.NumberTheory.Beal.Edwards

end
end

/- OAI/NumberTheory/Beal/Edwards/Lift.lean -/
section
namespace OAI.NumberTheory.Beal.Edwards

private lemma segment (b t z : ℝ) (hb : |b| ≤ 0.6) (h : 0 < -b / z)
    (ht : t ∈ Set.Ioo 0 1) : 0 < Z ⟨1,b*t⟩ / z := by
  have ht0 := ht.1
  have hv : |b*t| ≤ 0.6 := by
    rw [abs_mul, abs_of_pos ht0]
    exact (mul_le_of_le_one_right (abs_nonneg b) ht.2.le).trans hb
  have aux (k : ℕ) : |(b*t)^k| ≤ 0.6^k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  have pos : 0 < 1 + 11 * (b*t)^5 - (b*t)^10 := by
    linarith only [(abs_le.mp (aux 5)).1, (abs_le.mp (aux 10)).2]
  have e : Z ⟨1,b*t⟩ / z = 1728 * (-b / z * t) * (1 + 11 * (b*t)^5 - (b*t)^10) := by
    dsimp only [Z]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact DescentIdentities.eq17_0 ([z⁻¹, b, t] : List ℝ)
  rw [e]
  exact mul_pos (mul_pos (by norm_num) (mul_pos h ht0)) pos

private lemma X_dil (a : ℝ) (P : Point) : X (dil a P) = a^30 * X P := by
  dsimp only [X, dil]
  exact DescentIdentities.eq18_0 ([a, P.u, P.v] : List ℝ)

lemma lift_real {z y x : ℝ} (hz : z ≠ 0) (hx : 0 ≤ x)
    (eqn : z^5 + y^3 + x^2 = 0) :
    ∃ P : Point, Z P = z ∧ Y P = y ∧ X P = -x := by
  obtain ⟨b, bs, bz, endpt⟩ :
      ∃ b : ℝ, |b| ≤ 0.6 ∧ 0 < -b / z ∧ 0 < X ⟨1,b⟩ := by
    rcases hz.lt_or_gt with h | h
    · exact ⟨0.6, by norm_num, div_pos_of_neg_of_neg (by norm_num) h, by norm_num [X]⟩
    · exact ⟨-0.6, by norm_num, div_pos (by norm_num) h, by norm_num [X]⟩
  let p (t : ℝ) : Point := ⟨1,b*t⟩
  let r (t : ℝ) := (Z (p t) / z) ^ ((12:ℝ)⁻¹)
  let g (t : ℝ) := X (p t) + (r t)^30 * x
  have cont : Continuous g := by
    have cz : Continuous fun t => Z (p t) := by dsimp only [Z,p]; fun_prop
    have cx : Continuous fun t => X (p t) := by dsimp only [X,p]; fun_prop
    have cr : Continuous r := (cz.div_const z).rpow_const (fun _ => Or.inr (by norm_num))
    exact cx.add ((cr.pow 30).mul continuous_const)

  have h0 : g 0 < 0 := by norm_num [g,r,p,Z,X]
  have h1 : 0 < g 1 := add_pos_of_pos_of_nonneg (by simpa [p] using endpt)
    (mul_nonneg ((by decide : Even 30).pow_nonneg _) hx)
  obtain ⟨t, ht, gt⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
    (show 0 ∈ Set.Ioo (g 0) (g 1) from ⟨h0, h1⟩)
  have hp : 0 < Z (p t) / z := segment b t z bs bz ht
  have hr : r t ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  let P := dil ((r t)⁻¹) (p t)
  have hZ : Z P = z := by
    have e : r t ^ 12 = Z (p t) / z := Real.rpow_inv_natCast_pow hp.le (by decide)
    unfold P
    rw [Z_dil, inv_pow, ← (eq_div_iff hz).mp e,
      inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  have hX : X P = -x := by
    have e : X (p t) = r t ^ 30 * (-x) := by
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left gt
    unfold P
    rw [X_dil, inv_pow, e, inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  refine ⟨P, hZ, ?_, hX⟩
  apply (by decide : Odd 3).strictMono_pow.injective
  have syz := syzygy P
  rw [hZ,hX,neg_sq] at syz
  exact add_left_cancel (add_right_cancel (syz.trans eqn.symm))

end OAI.NumberTheory.Beal.Edwards

end

/- OAI/NumberTheory/Beal/Edwards/Descent.lean -/
section
namespace OAI.NumberTheory.Beal.Edwards

noncomputable section

structure Good (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  integral : ∃ v : Form ℤ, v.map Int.cast = polar P Q
  hit : ∃ m n z y : ℤ, IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y

lemma dil_one (P : Point) : dil 1 P = P := by
  apply Point.ext <;> exact one_mul _

lemma integral_of_scales {v : Form ℝ} {s t : ℤ} {v₁ v₂ : Form ℤ}
    (cp : IsCoprime s t) (hs : v₁.map Int.cast = v.scale s)
    (ht : v₂.map Int.cast = v.scale t) :
    ∃ w : Form ℤ, w.map Int.cast = v := by
  have claim (i : Slot) : ∃ z : ℤ, (z:ℝ) = v.get i := by
    have e₁ := congrArg (·.get i) hs
    have e₂ := congrArg (·.get i) ht
    simp only [Form.get_map, Form.get_scale] at e₁ e₂
    obtain ⟨a, b, e⟩ := (cp.pow : IsCoprime (s^i.deg) (t^i.deg))
    refine ⟨a * v₁.get i + b * v₂.get i, ?_⟩
    have ee := congrArg (Int.cast (R := ℝ)) e
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one] at ee
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, e₁, e₂,
      ← mul_assoc, ← mul_assoc, ← add_mul, ee, one_mul]
  refine ⟨Form.ofFn (fun i => (claim i).choose), Form.ext fun i => ?_⟩
  rw [Form.get_map, Form.get_ofFn]
  exact (claim i).choose_spec

lemma good_partner {P : Point} {a b z y x : ℤ} (bad : Bad z y)
    (hZ : Z P = z) (hY : Y P = y) (hX : X P = x)
    (bez : a*z + b*y = 1) :
    Good P (partner P a b) := by
  have bez' : (a:ℝ)*Z P + (b:ℝ)*Y P = 1 := by
    rw [hZ, hY]
    exact_mod_cast bez
  constructor
  · rw [det_partner, bez', one_pow]
  · refine integral_of_scales (v₁ := (chartZ x y z).shear (-b*x))
      (v₂ := (chartY x y z).shear (a*x)) ⟨a,b,bez⟩ ?_ ?_
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartZ,
        Int.cast_mul, Int.cast_neg, ← hX, ← hY, ← hZ,
        ← scale_polar, Z_partner, bez', dil_one, shear_polar, polar_WZ]
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartY,
        Int.cast_mul, ← hX, ← hY, ← hZ,
        ← scale_polar, Y_partner, bez', dil_one, shear_polar, polar_WY]
  · refine ⟨1,0,z,y, ⟨1,0, by simp⟩, bad, ?_⟩
    have e (Q : Point) : add (dil 1 P) (dil 0 Q) = P := by
      apply Point.ext <;> simp [add,dil]
    rw [Int.cast_one, Int.cast_zero, e]
    exact ⟨hZ, hY⟩

lemma exists_good {z y : ℤ} (h : Bad z y) : ∃ P Q, Good P Q := by
  obtain ⟨u, _, eqn⟩ := h.equation
  obtain ⟨a, b, bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h.primitive
  have eqn' : (z:ℝ)^5 + (y:ℝ)^3 + ((u:ℝ)^2)^2 = 0 := by
    rw [← pow_mul]; exact_mod_cast eqn
  obtain ⟨P, hZ, hY, hX⟩ := lift_real (by exact_mod_cast h.nonzeroZ) (sq_nonneg _) eqn'
  exact ⟨_,_, good_partner (x := -(u:ℤ)^2) h hZ hY
    (by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_natCast] using hX) bez⟩

namespace Good

variable {P Q : Point}

lemma swap (h : Good P Q) : Good Q P := by
  constructor
  · rw [show det Q P = -det P Q by unfold det; ring, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.swap, by rw [Form.map_swap, e, ← swap_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨n,m,z,y,cp.symm,bad,?_⟩
    rw [show add (dil n Q) (dil m P) = add (dil m P) (dil n Q) by
      apply Point.ext <;> exact add_comm _ _]
    exact hh

lemma det_flip : det P (dil (-1) Q) = -det P Q := by
  dsimp only [det,dil]; ring

lemma flip (h : Good P Q) : Good P (dil (-1) Q) := by
  constructor
  · rw [det_flip, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    refine ⟨v.scale (-1), ?_⟩
    rw [(intCast_preserves ℝ).scale, e, Int.cast_neg, Int.cast_one, scale_polar]
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m,-n,z,y,cp.neg_right,bad,?_⟩
    rw [Int.cast_neg, show dil (-(n:ℝ)) (dil (-1) Q) = dil n Q by
      apply Point.ext <;> simp [dil]]
    exact hh

lemma det_shear (a : ℝ) : det P (add Q (dil a P)) = det P Q := by
  dsimp only [det,add,dil]; ring

lemma shear (h : Good P Q) (a : ℤ) : Good P (add Q (dil a P)) := by
  constructor
  · rw [det_shear, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.shear a, by rw [(intCast_preserves ℝ).shear, e, shear_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m-n*a,n,z,y, by simpa using cp, bad, ?_⟩

    have e : add (dil ((m:ℝ)-n*a) P) (dil n (add Q (dil a P))) =
        add (dil m P) (dil n Q) := by
      apply Point.ext <;> dsimp only [add,dil] <;> ring
    rw [Int.cast_sub, Int.cast_mul, e]
    exact hh

lemma pos (h : Good P Q) : 0 < N P := by
  have d := det_sq_le P Q
  rw [h.det_sq] at d
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one d) (N_nonneg Q)

lemma center (h : Good P Q) : ∃ Q', Good P Q' ∧
    0 ≤ det P Q' * X P ∧ |dot P Q'| ≤ 0.5 * N P := by
  obtain ⟨R, hr, hx⟩ : ∃ R, Good P R ∧ 0 ≤ det P R * X P := by
    rcases le_total 0 (det P Q * X P) with hx|hx
    · exact ⟨Q,h,hx⟩
    · refine ⟨_, h.flip, ?_⟩
      rwa [det_flip, neg_mul, neg_nonneg]
  let a := round (dot P R / N P)
  refine ⟨_, hr.shear (-a), by rwa [det_shear], ?_⟩
  have e : dot P (add R (dil (-(a:ℝ)) P)) = (dot P R / N P - a) * N P := by
    rw [sub_mul, div_mul_cancel₀ _ h.pos.ne']
    dsimp only [add,dil,N,dot]
    ring
  rw [Int.cast_neg, e, abs_mul, abs_of_pos h.pos]
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  rw [show (0.5:ℝ) = 1/2 by norm_num]
  exact abs_sub_round _

lemma almost (hne : ∃ P Q, Good P Q) :
    ∃ P Q, Good P Q ∧ 0 ≤ det P Q * X P ∧
      |dot P Q| ≤ 0.5 * N P ∧ N P ≤ N Q + 0.0001 := by
  let S := {r | ∃ P Q, Good P Q ∧ r = N P}
  have ne : S.Nonempty := by
    obtain ⟨P,Q,h⟩ := hne
    exact ⟨_,P,Q,h,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P,Q,_,rfl⟩
    exact N_nonneg P
  obtain ⟨_, ⟨P,R,h,rfl⟩, hlo⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf S) (by norm_num : (0:ℝ) < 0.0001))
  obtain ⟨Q,hq,hx,hd⟩ := h.center
  exact ⟨P,Q,hq,hx,hd, hlo.le.trans (add_le_add
    (csInf_le bd ⟨Q,P,hq.swap,rfl⟩) le_rfl)⟩

lemma hit_nonneg (h : Good P Q) :
    ∃ m n z y : ℤ, 0 ≤ n ∧ IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y := by
  obtain ⟨m,n,z,y,cp,bad,hZ,hY⟩ := h.hit
  rcases le_total 0 n with hn | hn
  · exact ⟨m,n,z,y,hn,cp,bad,hZ,hY⟩
  · refine ⟨-m,-n,z,y,neg_nonneg.mpr hn,cp.neg_left.neg_right,bad,?_⟩
    have e : add (dil (-(m:ℝ)) P) (dil (-(n:ℝ)) Q) =
        dil (-1) (add (dil m P) (dil n Q)) := by
      apply Point.ext <;> dsimp only [add,dil] <;> ring
    rw [Int.cast_neg, Int.cast_neg, e, Z_dil, Y_dil, hZ, hY]
    norm_num

lemma cast_height {z y : ℤ} (hZ : Z P = z) (hY : Y P = y) :
    (height (z,y) : ℝ) = size P := by
  simp only [height, size, hZ, hY, Nat.cast_max, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs]

lemma last (h : Good P Q) (sh : ShortPair P Q)
    {v : Form ℤ} (hv : v.map Int.cast = polar P Q) :
    Last v := by
  have ev (m : ℤ) (n : ℕ) :
      Z (add (dil m P) (dil n Q)) = (v.eval m n).1 ∧
      Y (add (dil m P) (dil n Q)) = (v.eval m n).2 := by
    have e := (intCast_preserves ℝ).eval v m n
    rw [hv, eval_polar, h.det_sq, mul_one] at e
    exact Prod.mk.inj e.symm
  have cmp (m : ℤ) (n : ℕ) (r : ℤ) (s : ℕ)
      (hle : size (add (dil m P) (dil n Q)) ≤ 16 * size (add (dil r P) (dil s Q))) :
      height (v.eval m n) ≤ 16 * height (v.eval r s) := by
    have ch (a : ℤ) (b : ℕ) : (height (v.eval a b) : ℝ) =
        size (add (dil a P) (dil b Q)) :=
      cast_height (ev a b).1 (ev a b).2
    rw [← ch, ← ch] at hle
    exact_mod_cast hle
  have e1 (R : Point) : add R (dil 0 Q) = R := by apply Point.ext <;> simp [add,dil]
  have e2 (R : Point) : add (dil 0 P) R = R := by apply Point.ext <;> simp [add,dil]

  constructor
  · apply cmp
    rw [Int.cast_one, Nat.cast_zero, Int.cast_zero, Nat.cast_one, e1, e2, dil_one, dil_one]
    exact size_compare sh.ordered
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_one, e2, dil_one, dil_one]
    exact sh.size_plus
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_neg, Int.cast_one, e2, dil_one]
    exact sh.size_minus
  · obtain ⟨m,n,z,y,hn,cp,bad,hZ,hY⟩ := h.hit_nonneg
    obtain ⟨n,rfl⟩ : ∃ t : ℕ, n = t := ⟨n.toNat, by omega⟩
    rw [Int.cast_natCast] at hZ hY
    have hs : size (add (dil m P) (dil n Q)) ≤ 2^270 := by
      rw [← cast_height hZ hY]
      exact_mod_cast bad.height_le
    obtain ⟨bm,bn⟩ := sh.box hs
    have bm' : m.natAbs < 26 := by
      have : (m.natAbs : ℝ) < 26 := by rwa [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast this
    have bn' : n < 16 := by exact_mod_cast (abs_lt.mp bn).2
    have ez : (v.eval m n).1 = z := Int.cast_injective ((ev m n).1.symm.trans hZ)
    have ey : (v.eval m n).2 = y := Int.cast_injective ((ev m n).2.symm.trans hY)
    exact ⟨m,n, by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp cp, by rwa [ez,ey]⟩

lemma integral_of_twice_and_square {r : ℝ} {s t : ℤ}
    (h2 : 2*r = s) (hsq : r^2 = t) : ∃ x : ℤ, r = x := by
  have e : s^2 = 4*t := by
    have : (s:ℝ)^2 = 4*(t:ℝ) := by rw [← h2, ← hsq]; ring
    exact_mod_cast this
  have ev : Even (s^2) := ⟨2*t, by rw [e]; ring⟩
  obtain ⟨x,hx⟩ := (Int.even_pow.mp ev).1
  exact ⟨x, by rw [hx, Int.cast_add] at h2; linarith only [h2]⟩

lemma form_inj {v w : Form ℤ}
    (h : v.map (Int.cast (R := ℝ)) = w.map Int.cast) : v = w := by
  refine Form.ext fun i => ?_
  have e := congrArg (·.get i) h
  simp only [Form.get_map] at e
  exact Int.cast_injective e

lemma obstruct (h : Good P Q) (hx : 0 ≤ det P Q * X P)
    (hd : |dot P Q| ≤ 0.5 * N P) (ho : N P ≤ N Q + 0.0001) :
    ∃ v x y z, Obstruction v x y z := by
  obtain ⟨v,hv⟩ := h.integral
  have hb : polarCoeff1 P Q = v.a1 := congrArg Form.a1 hv.symm
  have hc : polarCoeff2 P Q = v.a2 := congrArg Form.a2 hv.symm
  have hd' : polarCoeff3 P Q = v.a3 := congrArg Form.a3 hv.symm
  have he : polarCoeff4 P Q = v.a4 := congrArg Form.a4 hv.symm

  obtain ⟨z,hZ⟩ : ∃ z : ℤ, Z P = z := ⟨v.a0, congrArg Form.a0 hv.symm⟩
  have hess := hessian P Q
  rw [h.det_sq, mul_one, hZ, hc, hb] at hess
  obtain ⟨y,hY⟩ : ∃ y : ℤ, Y P = y := by
    exact ⟨z*v.a2 - v.a1^2, by rw [hess, Int.cast_sub, Int.cast_mul, Int.cast_pow]⟩
  rw [hY] at hess
  have syz : (z:ℝ)^5 + (y:ℝ)^3 + (det P Q * X P)^2 = 0 := by
    rw [← hZ, ← hY, mul_pow, h.det_sq, one_mul]
    exact syzygy P
  have jac := jacobian P Q
  rw [pow_succ (det P Q) 2, h.det_sq, one_mul, mul_one, hZ, hd', hb, hc, hY] at jac

  obtain ⟨x,hX⟩ : ∃ x : ℤ, det P Q * X P = x := by
    refine integral_of_twice_and_square
      (s := z*(z*v.a3 - v.a1*v.a2) - 2*v.a1*y) (t := -(z^5 + y^3)) ?_ ?_
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using jac
    · rw [Int.cast_neg, Int.cast_add, Int.cast_pow, Int.cast_pow]
      exact eq_neg_of_add_eq_zero_right syz
  rw [hX] at hx syz jac

  have sizePos : 0 < size P := by
    have pp := h.pos
    exact lt_of_lt_of_le (by positivity) (size_low P)
  have ht : 1 ≤ height (z,y) := by
    rw [← cast_height hZ hY] at sizePos
    exact Nat.succ_le_iff.mpr (by exact_mod_cast sizePos)
  have low : 0.36 ≤ N P := N_low (by rw [← cast_height hZ hY]; exact_mod_cast ht)
  have sh : ShortPair P Q := ⟨h.det_sq, low, by linarith only [low,ho], hd⟩

  refine ⟨v,x,y,z, ?_⟩
  constructor
  · by_contra! hz
    rw [hz.1,hz.2] at ht
    exact (by decide : ¬ 1 ≤ height (0,0)) ht
  · exact_mod_cast syz
  · exact_mod_cast hx

  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hZ]
    exact sh.boundZ
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hY]
    exact sh.boundY
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hb, ← hZ]
    exact sh.boundB
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hc, ← hb, ← hZ]
    exact sh.boundC
  · exact_mod_cast hess
  · exact_mod_cast jac
  · have rel := transvectant P Q
    rw [hZ, he, hb, hd', hc] at rel
    exact_mod_cast rel
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).map_chartZ, hv, ← hX, ← hY, ← hZ, ← hb]
    exact recoverZ P Q h.det_sq
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).scale, (intCast_preserves ℝ).map_chartY, hv]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← hX, ← hY, ← hZ, ← hd', ← hb, ← hc]
    exact recoverY P Q h.det_sq
  · exact h.last sh hv

end Good

end

theorem descent {z y : ℤ} (h : Bad z y) :
    ∃ v x y' z', Obstruction v x y' z' := by
  obtain ⟨_,_,hg,hx,hd,ho⟩ := Good.almost (exists_good h)
  exact hg.obstruct hx hd ho

end OAI.NumberTheory.Beal.Edwards

end

/- OAI/NumberTheory/Beal/Edwards/Main.lean -/
section
namespace OAI.NumberTheory.Beal.Edwards

theorem exclude345 (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) :
    Exclude 3 4 5 := by
  refine via_bad d6 d12 ?_
  intro z y bad
  obtain ⟨_,_,_,_,o⟩ := descent bad
  exact Search.impossible o

end OAI.NumberTheory.Beal.Edwards

end
