import Mathlib

namespace ParityKernel18

open Finset
noncomputable section

def Delta (q : ℕ) : ℂ := (ArithmeticFunction.moebius q : ℂ) +
  if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
def A (p : ℕ) (z : ℂ) : ℂ :=
  1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1))^2
def B (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1+z)) * (1 - (p : ℂ) ^ (-1-z)) / (1 - 1/(p : ℂ))^2
def E (q : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, B p z) *
  (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)
def T (N : ℕ) (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N then A p z else 1
def C (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1-z)) * (1 - (p : ℂ) ^ (-z)) / (1 - 1/(p : ℂ))
def W (s : Finset ℕ) (q : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ s, if p ∣ q then B p z else A p z

theorem delta_two_high (n : ℕ) : Delta (2 ^ (n + 3)) = 0 := by
  have hd : 2 ∣ 2 ^ (n + 3) := dvd_pow_self 2 (by omega)
  rw [Delta, ite_eq_left hd]
  rw [show 2 ^ (n + 3) / 2 = 2 ^ (n + 2) by
    rw [show n + 3 = (n + 2) + 1 by omega, pow_succ, Nat.mul_div_left _ (by decide : 0 < 2)]]
  simp [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega : n + 3 ≠ 0), ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega : n + 2 ≠ 0), show n + 3 ≠ 1 by omega, show n + 2 ≠ 1 by omega]

theorem two_sum (k : ℕ) (z : ℂ) : (∑ q ∈ (2 ^ k : ℕ).divisors, Delta q * (q : ℂ) ^ (-z) * W {2} q z) = (if 4 ∣ (2 ^ k : ℕ) then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  rcases k with _ | _ | k
  · norm_num [Delta, W]
  · norm_num [Finset.sum_range_succ, Delta, W, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  · have hd (n : ℕ) : 4 ∣ 2 ^ (n + 2) := by
      use 2 ^ n
      ring
    simp only [hd, ↓reduceIte]
    induction k with
    | zero => have hm : ArithmeticFunction.moebius 4 = 0 := by simpa using (ArithmeticFunction.moebius_apply_prime_pow (k := 2) Nat.prime_two (by decide))
              norm_num [Finset.sum_range_succ, Delta, W, hm, ArithmeticFunction.moebius_apply_prime Nat.prime_two, ArithmeticFunction.moebius_apply_prime_pow, sub_eq_add_neg]
    | succ k ih =>
      rw [show k + 1 + 1 + 1 = (k + 1 + 1) + 1 by omega, Finset.sum_range_succ]
      simpa [delta_two_high, show k + 1 + 1 = k + 2 by omega] using ih

theorem odd_local {p : ℕ} (hp : p.Prime) (z : ℂ) : A p z - (p : ℂ) ^ (-z) * B p z = C p z := by
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
    exact sub_ne_zero.mpr this
  have hz : (p : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h0)
  unfold A B C
  rw [show (-1 - z : ℂ) = -1 + -z by ring]
  rw [Complex.cpow_add _ _ h0, Complex.cpow_add _ _ h0, Complex.cpow_neg_one, Complex.cpow_neg]
  field_simp
  ring

theorem two_local (z : ℂ) : A 2 z - (4 : ℂ) ^ (-z) * B 2 z = A 2 z * (2 * (1 - (2 : ℂ) ^ (-z))) := by
  have h4 : (4 : ℂ) ^ (-z) = ((2 : ℂ) ^ (-z)) ^ 2 := by
    calc
      (4 : ℂ) ^ (-z) = (2 : ℂ) ^ ((2 : ℕ) * (-z)) := by
        convert (Complex.natCast_cpow_natCast_mul 2 2 (-z)).symm using 1
        norm_num
      _ = ((2 : ℂ) ^ (-z)) ^ 2 := Complex.cpow_nat_mul 2 2 (-z)
  rw [h4]
  unfold A B
  push_cast
  have hz : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  rw [show (-1 - z : ℂ) = -1 + -z by ring]
  rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_neg_one, Complex.cpow_neg]
  norm_num
  field_simp
  ring

lemma norm_A_sub_one {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A p z - 1‖ ≤ 4 / ((p : ℝ) - 1)^2 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (p : ℝ))]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simpa using neg_nonpos.mpr hz
  have hn : ‖1 - (p : ℂ)^(-z)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ)^(-z)‖ := norm_sub_le _ _
      _ ≤ 2 := by simpa only [norm_one] using (show (1 : ℝ) + ‖(p : ℂ)^(-z)‖ ≤ 2 by linarith)
  have hd : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  simp only [A, sub_sub_cancel_left, norm_neg, norm_pow, norm_div, hd]
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [norm_nonneg (1 - (p : ℂ)^(-z))]

lemma summable_A_error {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun p : ℕ => if 2 ≤ p then ‖A p z - 1‖ else 0) := by
  rw [← summable_nat_add_iff 2]
  have hs : Summable (fun n : ℕ => 4 * (1 / ((n + 1 : ℕ) : ℝ)^2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left 4
  apply hs.of_nonneg_of_le
  · intro n
    positivity
  · intro n
    simp only [show 2 ≤ n + 2 by omega, ite_true]
    convert norm_A_sub_one (p := n + 2) (by omega) hz using 1
    push_cast
    ring

lemma multipliable_A_mask (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p, P p → 2 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    Multipliable (fun p => if P p then A p z else 1) := by
  have hs : Summable (fun p => ‖(if P p then A p z else 1) - 1‖) := by
    apply (summable_A_error hz).of_nonneg_of_le (fun p => norm_nonneg _)
    intro p
    by_cases h : P p
    · simp [h, hP p h]
    · simp [h]; positivity
  convert multipliable_one_add_of_summable hs using 1
  ext p
  simp

theorem splitE {N q : ℕ} (hN : N ≠ 0) (hq : q ∈ N.divisors) {z : ℂ}
    (hz : 0 ≤ z.re) : E q z = W (insert 2 N.primeFactors) q z * T N z := by
  classical
  have hqd : q ∣ N := (Nat.mem_divisors.mp hq).1
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hN (by simpa using hqd)
  let s := insert 2 N.primeFactors
  let f : ℕ → ℂ := fun p => if p ∈ s then (if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) else 1
  let g : ℕ → ℂ := fun p => if Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N then A p z else 1
  have hf : Multipliable f := multipliable_of_hasFiniteMulSupport (s.finite_toSet.subset (by
    intro p hp
    by_contra hn
    have hn' : p ∉ s := hn
    exact hp (by simp [f, hn'])))
  have hg : Multipliable g := multipliable_A_mask _ (fun p hp => hp.1.two_le) hz
  have heq : (fun p => if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) = fun p => f p * g p := by
    funext p
    by_cases hprime : Nat.Prime p
    · by_cases hdiv : p ∣ N
      · have hm : p ∈ s := by simp [s, Nat.mem_primeFactors, hN, hprime, hdiv]
        simp [f, g, hm, hdiv]
      · have hdq : ¬ p ∣ q := fun h => hdiv (dvd_trans h hqd)
        by_cases hp2 : p = 2
        · subst p; simp [f, g, s, hdq]
        · have hlt : 2 < p := lt_of_le_of_ne hprime.two_le (Ne.symm hp2)
          have hm : p ∉ s := by simp [s, hp2, Nat.mem_primeFactors, hN, hdiv]
          simp [f, g, hm, hprime, hdq, hlt, hdiv]
    · simp [f, g, hprime]
  have hfp : (∏' p, f p) = ∏ p ∈ s, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1 := by
    rw [tprod_eq_prod (s := s) (fun p hp => by simp [f, hp])]
    apply Finset.prod_congr rfl
    intro p hp
    simp [f, hp]
  have hsub : q.primeFactors ⊆ s := by
    intro p hp
    have hh := Nat.mem_primeFactors.mp hp
    exact Finset.mem_insert_of_mem (by exact Nat.mem_primeFactors.mpr ⟨hh.1, dvd_trans hh.2.1 hqd, hN⟩)
  have heqset : s.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hp, hd⟩
      have hprime : Nat.Prime p := by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Nat.prime_two
        · exact (Nat.mem_primeFactors.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨hprime, hd, hq0⟩
    · intro hp
      exact Finset.mem_filter.mpr ⟨hsub hp, (Nat.mem_primeFactors.mp hp).2.1⟩
  have hprod : (∏ p ∈ q.primeFactors, B p z) = ∏ p ∈ s, if p ∣ q then B p z else 1 := by
    rw [← Finset.prod_filter, heqset]
  unfold E
  rw [heq, hf.tprod_mul hg, hfp, hprod]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp hp).1
  by_cases hd : p ∣ q <;> simp [hd, hpprime]

private theorem divsplit {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℂ) :
    ∑ d ∈ (a * b).divisors, f d = ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, f (u * v) := by
  rw [hab.divisors_mul, sum_map, ← sum_product']
  exact sum_attach _ (fun x : ℕ × ℕ => f (x.1 * x.2))

private theorem delta_mul_odd {a b : ℕ} (ha : Nat.Coprime 2 a) (hab : a.Coprime b) :
    Delta (a * b) = (ArithmeticFunction.moebius a : ℂ) * Delta b := by
  have h : 2 ∣ a * b ↔ 2 ∣ b := ⟨ha.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h a⟩
  unfold Delta
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul]
  by_cases hb : 2 ∣ b
  · rw [ite_eq_left (h.mpr hb), ite_eq_left hb, Nat.mul_div_assoc a hb,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hab.of_dvd_right (Nat.div_dvd_of_dvd hb)), Int.cast_mul, mul_add]
  · rw [ite_eq_right (h.not.mpr hb), ite_eq_right hb, add_zero, add_zero]

private theorem splitW {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpn : ¬ p ∣ n)
    (j d : ℕ) (hd : d ∣ n) (z : ℂ) :
    W (insert p (insert 2 n.primeFactors)) (p ^ j * d) z =
    (if j = 0 then A p z else B p z) * W (insert 2 n.primeFactors) d z := by
  have hnot : p ∉ insert 2 n.primeFactors := by
    simp [hp2.ne', Nat.mem_primeFactors, hpn]
  have hdiv : p ∣ p ^ j * d ↔ j ≠ 0 := by
    constructor
    · rintro h rfl
      simp only [pow_zero, one_mul] at h
      exact hpn (h.trans hd)
    · exact fun h => dvd_mul_of_dvd_left (dvd_pow_self _ h) _
  unfold W
  rw [prod_insert hnot]
  congr 1
  · simp only [hdiv, ite_not]
  · refine prod_congr rfl ?_
    intro r hr
    have hrp : r.Prime := by
      rcases mem_insert.mp hr with rfl | hr
      · exact Nat.prime_two
      · exact Nat.prime_of_mem_primeFactors hr
    have hne : r ≠ p := by rintro rfl; exact hnot hr
    have hc := ((Nat.coprime_primes hrp hp).mpr hne).pow_right j
    have he : r ∣ p ^ j * d ↔ r ∣ d := ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
    simp only [he]

private theorem odd_sum {p k n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : k ≠ 0)
    (hpn : ¬ p ∣ n) (z : ℂ) :
    (∑ q ∈ (p ^ k * n).divisors, Delta q * (q : ℂ) ^ (-z) *
      W (insert p (insert 2 n.primeFactors)) q z) =
    (A p z - (p : ℂ) ^ (-z) * B p z) *
    (∑ d ∈ n.divisors, Delta d * (d : ℂ) ^ (-z) * W (insert 2 n.primeFactors) d z) := by
  have hc := hp.coprime_iff_not_dvd.mpr hpn
  have hc2 := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.ne
  rw [divsplit (hc.pow_left k), Nat.sum_divisors_prime_pow hp, sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hterm (j : ℕ) :
      Delta (p ^ j * d) * ((↑(p ^ j * d : ℕ) : ℂ) ^ (-z)) *
        W (insert p (insert 2 n.primeFactors)) (p ^ j * d) z =
      ((ArithmeticFunction.moebius (p ^ j) : ℂ) * (↑(p ^ j : ℕ) : ℂ) ^ (-z) *
        (if j = 0 then A p z else B p z)) *
      (Delta d * (d : ℂ) ^ (-z) * W (insert 2 n.primeFactors) d z) := by
    have hcp : (↑(p ^ j * d : ℕ) : ℂ) ^ (-z) =
        (↑(p ^ j : ℕ) : ℂ) ^ (-z) * (d : ℂ) ^ (-z) := by
      simpa only [Complex.ofReal_natCast, Nat.cast_mul] using
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) (p ^ j))
          (Nat.cast_nonneg (α := ℝ) d) (-z)
    rw [delta_mul_odd (hc2.pow_right j) ((hc.pow_left j).of_dvd_right hdn),
      hcp, splitW hp hp2 hpn j d hdn z]
    ring
  simp_rw [hterm]
  rw [← sum_mul]
  congr 1
  rw [sum_range_succ']
  have hk0 : 0 ∈ range k := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem 0 hk0]
  · simp [ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro j _ hj
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero j),
      ite_eq_right (show j + 1 ≠ 1 by omega)]
    simp

private theorem finite_calc (N : ℕ) (hN : N ≠ 0) (z : ℂ) :
    (∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * W (insert 2 N.primeFactors) q z) =
      (if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (A p z - (p : ℂ) ^ (-z) * B p z) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : ∃ p ∈ N.primeFactors, 2 < p
    · obtain ⟨p, hpN, hp2⟩ := h
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpN
      obtain ⟨k, n, hpn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
      have hk : k ≠ 0 := by
        intro hk
        rw [hk, pow_zero, one_mul] at he
        exact hpn (he ▸ hd)
      have hn : n ≠ 0 := by rintro rfl; simp [he] at hN
      have hlt : n < N := by
        rw [he]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn) (one_lt_pow₀ hp.one_lt hk)
      have hnot : p ∉ n.primeFactors := fun hmem => hpn (Nat.dvd_of_mem_primeFactors hmem)
      have heq : N.primeFactors = insert p n.primeFactors := by
        rw [he, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hn,
          Nat.primeFactors_prime_pow hk hp, singleton_union]
      have h4 : 4 ∣ N ↔ 4 ∣ n := by
        have hc : Nat.Coprime 4 (p ^ k) :=
          ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.ne).pow_left 2 |>.pow_right k
        rw [he]
        exact ⟨hc.dvd_of_dvd_mul_left, fun hv => dvd_mul_of_dvd_right hv _⟩
      rw [heq, insert_comm, filter_insert, ite_eq_left hp2, prod_insert (by simp [hnot])]
      simp only [h4]
      rw [he, odd_sum hp hp2 hk hpn, ih n hlt hn]
      ring
    · have huniq : ∀ {p : ℕ}, p.Prime → p ∣ N → p = 2 := by
        intro p hp hd
        exact le_antisymm (le_of_not_gt (fun hgt => h ⟨p, Nat.mem_primeFactors.mpr
          ⟨hp, hd, hN⟩, hgt⟩)) hp.two_le
      have hset : insert 2 N.primeFactors = ({2} : Finset ℕ) := by
        ext p
        rw [mem_insert, mem_singleton]
        exact ⟨fun hm => hm.elim id fun hm => huniq (Nat.prime_of_mem_primeFactors hm)
          (Nat.dvd_of_mem_primeFactors hm), Or.inl⟩
      have hemp : N.primeFactors.filter (fun p => 2 < p) = ∅ :=
        filter_eq_empty_iff.mpr (fun p hp hgt => h ⟨p, hp, hgt⟩)
      rw [hset, hemp, prod_empty, mul_one, Nat.eq_prime_pow_of_unique_prime_dvd hN huniq]
      exact two_sum _ z

private theorem assemble (N : ℕ) (z : ℂ) (hN : 2 ≤ N) (hz : 0 ≤ z.re) :
    (∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z) =
      A 2 z * (if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), C p z) * T N z := by
  have hn : N ≠ 0 := by omega
  have h2 : (if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) =
      A 2 z * (if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1) := by
    split
    · exact two_local z
    · exact (mul_one _).symm
  have hodd : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      (A p z - (p : ℂ) ^ (-z) * B p z)) =
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), C p z :=
    prod_congr rfl fun p hp => odd_local (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) z
  rw [← h2, ← hodd, ← finite_calc N hn z, sum_mul]
  refine sum_congr rfl ?_
  intro q hq
  simp only [splitE hn hq hz, mul_assoc]

end
end ParityKernel18

theorem Conjectures.Goldbach.AlpogeRouteParityCombinedEulerKernel : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1 - (p : ℂ) ^ (-1+z)) * (1 - (p : ℂ) ^ (-1-z)) / (1 - 1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)
    ∀ (N : ℕ) (z : ℂ), 2 ≤ N → 0 ≤ z.re →
      (∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z) =
      A 2 z * (if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          (1 - (p : ℂ) ^ (-1-z)) * (1 - (p : ℂ) ^ (-z)) / (1 - 1/(p : ℂ))) *
        (∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N then A p z else 1)) := by
  exact ParityKernel18.assemble
