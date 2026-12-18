import Mathlib.NumberTheory.Bernoulli
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- A046969, statement adapted by the platform from the Formal Conjectures
Authors (Apache-2.0), FormalConjectures/OEIS/46969.lean, conjecture1.
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/46969.lean
https://oeis.org/A046969
Independent proof. The library supplies Faulhaber and von Staudt-Clausen;
the power-sum congruences below are proved directly. -/


open scoped BigOperators

namespace A046969Teich

private theorem lift_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (((k % p : ℕ) : ZMod (p ^ 2)) ^ p) = (k : ZMod (p ^ 2)) ^ p := by
  let R := ZMod (p ^ 2)
  let x : R := (p : R) * (k / p : ℕ)
  let y : R := (k % p : ℕ)
  have hx : x ^ p = 0 := by
    dsimp only [x]
    rw [mul_pow, ZMod.natCast_pow_eq_zero_of_le p hp.two_le, zero_mul]
  have hy : (p : R) * x = 0 := by
    dsimp only [x]
    rw [← mul_assoc, ← pow_two, ZMod.natCast_pow_eq_zero_of_le p (le_refl 2), zero_mul]
  have hzero : (x + y) ^ p - y ^ p = 0 :=
    zero_dvd_iff.mp (Nat.Prime.dvd_add_pow_sub_pow_of_dvd x y hp (r := (0 : R))
      (zero_dvd_iff.mpr hx) (zero_dvd_iff.mpr hy))
  have hh : x + y = (k : R) := by
    simpa only [x, y, add_comm, Nat.cast_add, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : R)) (Nat.mod_add_div k p)
  exact (sub_eq_zero.mp hzero).symm.trans (congrArg (fun z : R => z ^ p) hh)

private theorem teich (p : ℕ) (hp : p.Prime) (ht : 3 < p) :
    p ^ 2 ∣ ∑ i ∈ Finset.range p, i ^ (2 * p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p ^ 2)
  let F : Fin p → R := fun i => (i.val : R) ^ (2 * p)
  let f : Fin p → Fin p := fun i => ⟨(2 * i.val) % p, Nat.mod_lt _ hp.pos⟩
  have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hInj : Function.Injective f := by
    intro a b h
    have h0 : 2*a.val ≡ 2*b.val [MOD p] := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hcop h0).eq_of_lt_of_lt a.isLt b.isLt)
  have hBij : Function.Bijective f := hInj.bijective_of_finite
  have hF (i : Fin p) : F (f i) = (2 : R) ^ (2*p) * F i := by
    simp only [F, f]
    have hz := lift_pow p hp (2 * i.val)
    have h := congrArg (fun z : R => z ^ 2) hz
    simpa only [← pow_mul, mul_comm p 2, Nat.cast_mul, Nat.cast_ofNat, mul_pow] using h
  let S : R := ∑ i : Fin p, F i
  have hs : (2 : R) ^ (2*p) * S = S := by
    calc
      _ = ∑ i : Fin p, (2 : R) ^ (2*p) * F i := Finset.mul_sum ..
      _ = ∑ i : Fin p, F (f i) := Finset.sum_congr rfl (fun i _ => (hF i).symm)
      _ = S := hBij.sum_comp F
  have hu : IsUnit ((2 : R) ^ (2*p) - 1) := by
    have hle : 1 ≤ 2 ^ (2*p) := Nat.one_le_pow _ _ (by decide)
    rw [← Nat.cast_ofNat (R := R) (n := 2), ← Nat.cast_pow, ← Nat.cast_one,
      ← Nat.cast_sub hle]
    refine (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr ?_
    intro hdiv
    have hw := (ZMod.natCast_eq_zero_iff (2 ^ (2*p) - 1) p).2 hdiv
    push_cast [hle] at hw
    rw [mul_comm 2 p, pow_mul, ZMod.pow_card] at hw
    have hthree : (3 : ZMod p) = 0 := by convert hw using 1; ring
    exact (Nat.not_dvd_of_pos_of_lt (by decide) ht) ((ZMod.natCast_eq_zero_iff 3 p).mp hthree)
  have hS : S = 0 := by
    have hp0 : ((2 : R) ^ (2*p) - 1) * S = 0 := by rw [sub_mul, one_mul, hs, sub_self]
    exact hu.mul_right_eq_zero.mp hp0
  apply (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  exact hS

end A046969Teich

namespace Den16
open Finset

private theorem no_triple (p : ℕ) (hp : p.Prime) (hq : (2*p-1).Prime) (h3 : 3 < p) :
    ¬ (2*p+1).Prime := by
  have nd (n : ℕ) (hn : n.Prime) (gt : 3 < n) : ¬ 3 ∣ n :=
    fun d => (Nat.dvd_prime hn).mp d |>.elim (by omega) (by omega)
  intro hr
  have h := nd p hp h3
  have h' := nd (2*p-1) hq (by omega)
  have h'' := nd (2*p+1) hr (by omega)
  have hrem := Nat.mod_add_div p 3
  have hbound := Nat.mod_lt p (by decide : 0 < 3)
  by_cases h1 : p % 3 = 1
  · exact h'' ⟨2*(p/3)+1, by omega⟩
  by_cases h2 : p % 3 = 2
  · exact h' ⟨2*(p/3)+1, by omega⟩
  exact h ⟨p/3, by omega⟩

private theorem six_B (p : ℕ) (hp : p.Prime) (hq : (2*p-1).Prime) (h3 : 3 < p) :
    ∃ z : ℤ, 6 * bernoulli (2*p) = ((6*z-5:ℤ):ℚ) := by
  have hset : (range (2*p+2)).filter (fun t => t.Prime ∧ (t-1) ∣ 2*p) = {2,3} := by
    ext t
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, ht, hdiv⟩
      by_cases h : t = 2
      · exact Or.inl h
      obtain ⟨u, hu⟩ := ht.odd_of_ne_two h
      have hu' : u ∣ p := by
        apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        rwa [show 2*u = t-1 by omega]
      rcases (Nat.dvd_prime hp).mp hu' with e | e
      · omega
      · exact (no_triple p hp hq h3 (by rwa [show 2*p+1=t by omega])).elim
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.prime_two, one_dvd _⟩
      · exact ⟨by omega, Nat.prime_three, dvd_mul_right 2 p⟩
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen p
  rw [hset, sum_pair (by decide : (2:ℕ) ≠ 3)] at hz
  refine ⟨z, ?_⟩
  push_cast at hz ⊢
  linarith

private noncomputable abbrev IntegersAt (r : ℕ) [Fact r.Prime] : Subring ℚ :=
  (Rat.padicValuation r).integer

private theorem inv_mem {r : ℕ} [Fact r.Prime] (a : ℕ) (ha : ¬ r ∣ a) :
    (1 / (a:ℚ)) ∈ IntegersAt r := by
  have na : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  apply Rat.padicValuation_le_one_iff.mpr
  simpa [one_div, na] using ha

private theorem rpBern {r : ℕ} [Fact r.Prime] (hr : 3 < r) (i : ℕ) :
    (r:ℚ) * bernoulli i ∈ IntegersAt r := by
  rcases Nat.even_or_odd i with hi | hi
  · obtain ⟨m, rfl⟩ := hi
    rw [← two_mul]
    obtain ⟨a,ha⟩ := Bernoulli.vonStaudt_clausen m
    rw [eq_sub_of_add_eq ha.symm, mul_sub, mul_sum]
    refine sub_mem (mul_mem (natCast_mem _ r) (intCast_mem _ a)) ?_
    refine sum_mem fun t ht => ?_
    by_cases h : r = t
    · rw [← h, mul_one_div, div_self (by exact_mod_cast (Fact.out : r.Prime).ne_zero)]
      exact one_mem _
    · have ht' := (mem_filter.mp ht).2.1
      refine mul_mem (natCast_mem _ r) (inv_mem _ ?_)
      exact fun d => h ((Nat.dvd_prime ht').mp d |>.resolve_left (by omega))
  · by_cases hi' : i = 1
    · rw [hi', bernoulli_one, neg_div]
      exact mul_mem (natCast_mem _ r) (neg_mem (inv_mem 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))))
    · have : 0 < i := hi.pos
      rw [bernoulli_eq_zero_of_odd hi (by omega), mul_zero]
      exact zero_mem _

private theorem term_mem {r : ℕ} [Fact r.Prime] (hr : 3 < r) (p : ℕ) (hp : 3 < p)
    (hd : ¬ r ∣ 2*p+1) (i : ℕ) (hi : i < 2*p) :
    bernoulli i * ((2*p+1).choose i : ℚ) * (r:ℚ)^(2*p+1-i) / (2*(p:ℚ)+1) / (r:ℚ)^2 ∈
      IntegersAt r := by
  by_cases top : i+1 = 2*p
  · have ho : Odd i := ⟨p-1, by omega⟩
    rw [bernoulli_eq_zero_of_odd ho (by omega)]
    simp
  · have rn : (r:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
    have he : 2*p+1-i = (2*p-(i+2))+3 := by omega
    rw [he, pow_add]
    have h := mul_mem (mul_mem (mul_mem (rpBern hr i)
      (natCast_mem (IntegersAt r) ((2*p+1).choose i)))
      (pow_mem (natCast_mem (IntegersAt r) r) (2*p-(i+2)))) (inv_mem _ hd)
    push_cast at h
    convert h using 1
    field_simp

private theorem toInt {r : ℕ} [Fact r.Prime] (z : ℤ)
    (hz : (z:ℚ)/(r:ℚ)^2 ∈ IntegersAt r) : (r:ℤ)^2 ∣ z := by
  let a : ℚ := (z:ℚ)/(r:ℚ)^2
  have ha : ¬ r ∣ a.den := Rat.padicValuation_le_one_iff.mp hz
  have rn : (r:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
  have hc := ((Nat.Prime.coprime_iff_not_dvd (Fact.out : r.Prime)).mpr ha).pow_left 2
  have e : (r:ℤ)^2 * a.num = z * a.den := by
    have h := Rat.num_div_den a
    change (a.num:ℚ) / a.den = (z:ℚ) / (r:ℚ)^2 at h
    have h' := (div_eq_div_iff (by exact_mod_cast a.den_ne_zero) (pow_ne_zero 2 rn)).mp h
    rw [mul_comm (a.num:ℚ)] at h'
    exact_mod_cast h'
  have h : r^2 ∣ z.natAbs * a.den := by
    have e' := congrArg Int.natAbs e
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at e'
    exact ⟨_, e'.symm⟩
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact hc.dvd_of_dvd_mul_right h

private def powerSum (r d : ℕ) : ℤ := ∑ i ∈ range r, (i:ℤ)^d

private theorem mod_sq {r : ℕ} [Fact r.Prime] (hr : 3 < r) (p : ℕ) (hp : 3 < p)
    (hd : ¬ r ∣ 2*p+1) (M : ℤ) (hM : 6 * bernoulli (2*p) = (M:ℚ)) :
    (r:ℤ)^2 ∣ 6 * powerSum r (2*p) - r*M := by
  apply toInt
  have h : (powerSum r (2*p) : ℚ) =
      (∑ i ∈ range (2*p), bernoulli i * ((2*p+1).choose i : ℚ) *
        (r:ℚ)^(2*p+1-i) / (2*(p:ℚ)+1)) + (r:ℚ)*bernoulli (2*p) := by
    unfold powerSum
    push_cast
    rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right, show 2*p+1-2*p=1 by omega]
    push_cast
    field_simp
  push_cast
  rw [h, ← hM, mul_add, add_sub_assoc, show (6:ℚ)*(r*bernoulli (2*p)) =
    r*(6*bernoulli (2*p)) by ring, sub_self, add_zero, mul_div_assoc, sum_div]
  exact mul_mem (natCast_mem (IntegersAt r) 6) (sum_mem fun i hi => term_mem hr p hp hd i (mem_range.mp hi))

private theorem sum_of_squares (q : ℕ) :
    6 * powerSum q 2 = (q:ℤ)*(q-1)*(2*q-1) := by
  unfold powerSum
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem two_powers {q : ℕ} [Fact q.Prime] :
    (q:ℤ)^2 ∣ powerSum q (2*q) - 2*powerSum q (q+1) + powerSum q 2 := by
  unfold powerSum
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have d : (q:ℤ) ∣ (i:ℤ)^q - i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [ZMod.pow_card, sub_self]
  rw [mul_comm 2 q, pow_mul, pow_succ (i:ℤ) q]
  convert pow_dvd_pow_of_dvd d 2 using 1
  ring

private theorem nonzero_q {q : ℕ} [Fact q.Prime] (h3 : 3 < q)
    (ht : (q:ℤ)^2 ∣ powerSum q (2*q)) :
    ¬ (q:ℤ)^2 ∣ 6 * powerSum q (q+1) := by
  intro h
  have hsub : (q:ℤ)^2 ∣ 6 * powerSum q (2*q) - 2*(6*powerSum q (q+1)) :=
    dvd_sub (dvd_mul_of_dvd_right ht 6) (dvd_mul_of_dvd_right h 2)
  have hs := dvd_mul_of_dvd_right (two_powers (q := q)) (6:ℤ)
  rw [mul_add, mul_sub, mul_left_comm (6:ℤ) 2, sum_of_squares] at hs
  have hd := (dvd_add_right hsub).mp hs
  rw [sq, mul_assoc (q:ℤ) (q-1)] at hd
  have h' := Int.dvd_of_mul_dvd_mul_left (by omega : (q:ℤ) ≠ 0) hd
  have hh : (q:ℤ) ∣ 1 := by
    rw [show (1:ℤ) = (q-1 : ℤ)*(2*q-1) - q*(2*q-3) by ring]
    exact dvd_sub h' (dvd_mul_right _ _)
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) (by omega : 1 < q) (Int.natCast_dvd.mp hh)

private theorem p_divides (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (M : ℤ) (hM : 6 * bernoulli (2*p) = (M:ℚ))
    (ht : (p:ℤ)^2 ∣ powerSum p (2*p)) : (p:ℤ) ∣ M := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : ¬ p ∣ 2*p+1 := by
    intro h
    have h' := (Nat.dvd_add_iff_right (dvd_mul_left p 2)).mpr h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h'
  have hs := mod_sq h3 p h3 hd M hM
  have h := dvd_sub (dvd_mul_of_dvd_right ht 6) hs
  rw [sub_sub_cancel, sq] at h
  exact Int.dvd_of_mul_dvd_mul_left (by omega) h

private theorem q_nondivides {p q : ℕ} (hq : q.Prime) (e : q+1 = 2*p) (h3 : 3 < p)
    (M : ℤ) (hM : 6 * bernoulli (2*p) = (M:ℚ))
    (ht : (q:ℤ)^2 ∣ powerSum q (2*q)) : ¬ (q:ℤ) ∣ M := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd : ¬ q ∣ 2*p+1 := by
    rw [show 2*p+1=q+2 by omega]
    intro h
    have h' := (Nat.dvd_add_iff_right (dvd_refl q)).mpr h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h'
  intro h
  have hs := mod_sq (r := q) (by omega) p h3 hd M hM
  have dd : (q:ℤ)^2 ∣ (q:ℤ)*M := by rw [sq]; exact mul_dvd_mul (dvd_refl _) h
  have hh := dvd_add hs dd
  rw [sub_add_cancel, ← e] at hh
  exact nonzero_q (by omega) ht hh

private theorem intTeich (p : ℕ) (hp : p.Prime) (ht : 3 < p) :
    (p:ℤ)^2 ∣ powerSum p (2*p) := by
  unfold powerSum
  exact_mod_cast A046969Teich.teich p hp ht

private theorem coprimeM (q : ℕ) (hq : q.Prime) (z : ℤ) (h : ¬ (q:ℤ) ∣ 6*z-5) :
    (6*z-5).natAbs.Coprime (12*q) := by
  have h2 : Nat.Coprime 2 (6*z-5).natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [← Int.natCast_dvd]; norm_num; omega)
  have h3 : Nat.Coprime 3 (6*z-5).natAbs :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by rw [← Int.natCast_dvd]; norm_num; omega)
  have hq' := hq.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h)
  exact ((h2.mul_left h2).mul_left h3).symm.mul_right hq'.symm

private theorem denominator (p : ℕ) (hp : p.Prime) (hq : (2*p-1).Prime) (ht : 3 < p) :
    (bernoulli (2*p) / ((2*p*(2*p-1):ℕ) : ℚ)).den = 12 * (2*p-1) := by
  let q := 2*p-1
  have hqt : 3 < q := by unfold q; omega
  obtain ⟨z,hz⟩ := six_B p hp hq ht
  obtain ⟨u,hu⟩ := p_divides p hp ht _ hz (intTeich p hp ht)
  have hnd := q_nondivides hq (show q+1=2*p by unfold q; omega) ht _ hz (intTeich q hq hqt)
  have hd : u.natAbs ∣ (6*z-5).natAbs := by
    rw [hu, Int.natAbs_mul]
    exact dvd_mul_left _ _
  have hc := (coprimeM q hq z hnd).of_dvd_left hd
  have hf : bernoulli (2*p) / ((2*p*q:ℕ):ℚ) = (u:ℚ) / ((↑(12*q : ℕ) : ℤ) : ℚ) := by
    rw [hu] at hz
    push_cast at hz ⊢
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    field_simp
    linarith
  change (bernoulli (2*p) / ((2*p*q:ℕ):ℚ)).den = 12 * q
  rw [hf]
  have hden := Rat.den_div_eq_of_coprime (a := u) (b := (↑(12*q:ℕ):ℤ)) (by omega)
    (by simpa only [Int.natAbs_natCast] using hc)
  exact_mod_cast hden

end Den16

open Den16

theorem Conjectures.Oeis.A046969Conjecture1 : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      if n = 0 then 0
      else
        let m := 2 * n
        let k := m * (m - 1)
        (bernoulli m / (k : ℚ)).den
    ∀ (p : ℕ) (hp : p.Prime) (hpOdd : (2 * p - 1).Prime) (h3 : 3 < p), (a p / 12).Prime) := by
  classical
  intro a p hp hq ht
  dsimp only [a]
  rw [ite_eq_right hp.ne_zero, denominator p hp hq ht, Nat.mul_div_cancel_left _ (by decide)]
  exact hq
