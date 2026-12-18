import Mathlib

namespace TriangleSV1

open ArithmeticFunction Finset Filter
open scoped Topology

noncomputable section

private def v (a q : ℕ) : ℝ :=
  if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0

private def c (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
      ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)

private noncomputable def m (a : ℕ) : ℝ :=
  6 / Real.pi ^ 2 * ∑' d : ℕ, c a d / (d : ℝ)

private def rad (a : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, (p : ℝ)

private noncomputable def P (s : ℝ) (a : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, (1 - (p : ℝ) ^ (-s))⁻¹

private def w (a p : ℕ) : ℝ :=
  if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2

private lemma c_eq (a n : ℕ) :
    c a n = if n = 0 then 0 else
      ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) * (w a p - 1) := rfl

private lemma v_prime (a p : ℕ) (hp : p.Prime) : v a p = w a p := by
  simp [v, w, hp.squarefree, hp.coprime_iff_not_dvd, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le]

private lemma v_prime_pow_ge2 (a p k : ℕ) (hp : p.Prime) : v a (p ^ (k + 2)) = 0 := by
  have hs : ¬ Squarefree (p ^ (k + 2)) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    omega
  simp [v, hs]

private lemma c_prime_pow (a p k : ℕ) (hp : p.Prime) :
    c a (p ^ (k + 1)) = (-1 : ℝ) ^ k * (w a p - 1) := by
  have hne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [c_eq, ite_eq_right hne, Nat.primeFactors_pow p (by omega : k + 1 ≠ 0), hp.primeFactors,
    prod_singleton, Nat.Prime.factorization_pow hp]
  simp

private def vAF (a : ℕ) : ArithmeticFunction ℝ := ⟨v a, by simp [v]⟩

private def cAF (a : ℕ) : ArithmeticFunction ℝ := ⟨c a, by simp [c]⟩

private def sqAF : ArithmeticFunction ℝ := ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

private lemma vAF_mul (a : ℕ) : (vAF a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [vAF, v], ?_⟩
  intro x y _ _ hxy
  simp only [vAF, ArithmeticFunction.coe_mk, v,
    Nat.squarefree_mul hxy, Nat.coprime_mul_iff_left, Nat.totient_mul hxy, Nat.cast_mul,
    mul_div_mul_comm, mul_pow]
  split_ifs <;> first | ring1 | simp_all

private lemma sqAF_mul : sqAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sqAF], ?_⟩
  intro x y _ _ hxy
  simp only [sqAF, ArithmeticFunction.coe_mk, Nat.squarefree_mul hxy]
  split_ifs <;> simp_all

private lemma cAF_mul (a : ℕ) : (cAF a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [cAF, c], ?_⟩
  intro x y hx hy hxy
  change c a (x * y) = c a x * c a y
  rw [c_eq, c_eq, c_eq, ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy,
    Nat.primeFactors_mul hx hy, prod_union hxy.disjoint_primeFactors,
    Nat.factorization_mul hx hy]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hny : ¬ p ∣ y := fun hd =>
      Finset.disjoint_left.mp hxy.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hy⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hny]
  · refine prod_congr rfl fun p hp => ?_
    have hnx : ¬ p ∣ x := fun hd =>
      Finset.disjoint_right.mp hxy.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hx⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnx]

private lemma part1_prime_pow (a p k : ℕ) (hp : p.Prime) :
    vAF a (p ^ (k + 1)) = (sqAF * cAF a) (p ^ (k + 1)) := by
  rw [ArithmeticFunction.mul_apply]
  change v a (p ^ (k + 1)) =
    ∑ x ∈ (p ^ (k + 1)).divisorsAntidiagonal, sqAF x.1 * c a x.2
  rw [Nat.sum_divisorsAntidiagonal' (f := fun d e => sqAF d * c a e),
    Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_succ]
  have hzero : ∑ i ∈ range k,
      sqAF (p ^ (k + 1) / p ^ i) * c a (p ^ i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [Nat.pow_div (by omega : i ≤ k + 1) hp.pos]
    have hnsq : ¬ Squarefree (p ^ (k + 1 - i)) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    simp [sqAF, hnsq]
  rw [hzero, zero_add]
  have hp0 : sqAF (p ^ (k + 1) / p ^ k) * c a (p ^ k) = c a (p ^ k) := by
    rw [Nat.pow_div (by omega : k ≤ k + 1) hp.pos, show k + 1 - k = 1 by omega, pow_one]
    simp [sqAF, hp.squarefree]
  have hp1 : sqAF (p ^ (k + 1) / p ^ (k + 1)) * c a (p ^ (k + 1)) = c a (p ^ (k + 1)) := by
    rw [Nat.div_self (pow_pos hp.pos _)]
    simp [sqAF]
  rw [hp0, hp1]
  cases k with
  | zero =>
    rw [c_prime_pow a p 0 hp, pow_zero, zero_add, pow_one]
    have hc1 : c a 1 = 1 := by simp [c]
    rw [hc1, v_prime a p hp]
    ring
  | succ j =>
    rw [v_prime_pow_ge2 a p j hp, c_prime_pow a p j hp, c_prime_pow a p (j + 1) hp]
    ring

private theorem part1 (a n : ℕ) (_ha : 0 < a) (hn : 0 < n) :
    v a n = ∑ d ∈ n.divisors, if Squarefree (n / d) then c a d else 0 := by
  have hm : (sqAF * cAF a).IsMultiplicative := sqAF_mul.mul (cAF_mul a)
  have heq : vAF a n = (sqAF * cAF a) n := by
    rw [(vAF_mul a).multiplicative_factorization _ hn.ne',
      hm.multiplicative_factorization _ hn.ne']
    refine prod_congr rfl fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simpa [hk] using part1_prime_pow a p k hpr
  rw [show v a n = vAF a n from rfl, heq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun d e => sqAF d * cAF a e)]
  refine sum_congr rfl fun d _ => ?_
  change (if Squarefree (n / d) then (1 : ℝ) else 0) * c a d = _
  split_ifs <;> simp

private lemma sum_range_succ_eq_Icc {f : ℕ → ℝ} (hf0 : f 0 = 0) (M : ℕ) :
    ∑ d ∈ Finset.range (M + 1), f d = ∑ d ∈ Finset.Icc 1 M, f d := by
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (Nat.succ_pos M),
    Finset.sum_insert (by simp), hf0, zero_add]
  congr 1

private lemma w_bound {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    |w a p - 1| ≤ if p ∣ a then 1 else 6 / (p : ℝ) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  unfold w
  split
  · norm_num
  have pp : 0 < (p : ℝ) := by linarith
  have pp' : 0 < (p : ℝ) - 1 := by linarith
  have h1 := (one_le_div pp').mpr (by linarith : (p : ℝ) - 1 ≤ p)
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h1 (n := 2))), le_div_iff₀ pp]
  set r := (p : ℝ) / ((p : ℝ) - 1)
  have hr : (r - 1) * (p : ℝ) = r := by unfold r; field_simp; ring
  have hr2 : r ≤ 2 := (div_le_iff₀ pp').mpr (by linarith)
  rw [show (r ^ 2 - 1) * (p : ℝ) = r * (r + 1) by linear_combination (r + 1) * hr]
  nlinarith

private def wAF (a : ℕ) (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => |c a d| * (d : ℝ) ^ (-s), by simp [c]⟩

private lemma wAF_nn (a : ℕ) (s : ℝ) (d : ℕ) : 0 ≤ wAF a s d := by
  change 0 ≤ |c a d| * (d : ℝ) ^ (-s)
  positivity

private lemma wAF_mul (a : ℕ) (s : ℝ) : (wAF a s).IsMultiplicative := by
  constructor
  · change |c a 1| * ((1 : ℕ) : ℝ) ^ (-s) = 1
    simp [c]
  intro m n hmn
  change |c a (m * n)| * ((m * n : ℕ) : ℝ) ^ (-s) =
    (|c a m| * (m : ℝ) ^ (-s)) * (|c a n| * (n : ℝ) ^ (-s))
  rw [show c a (m * n) = c a m * c a n from (cAF_mul a).map_mul_of_coprime hmn,
    abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_mul_mul_comm]

private lemma wAF_factor (m a : ℕ) (s : ℝ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, wAF a s d) =
      ∏ p ∈ m.primeFactors, ∑ j ∈ range (m.factorization p + 1), wAF a s (p ^ j) := by
  have hmul := (wAF_mul a s).mul isMultiplicative_zeta.natCast
  rw [← coe_mul_zeta_apply, hmul.multiplicative_factorization _ hm,
    Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

private lemma wAF_p_pow (a : ℕ) (s : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    wAF a s (p ^ (j + 1)) = |w a p - 1| * (p : ℝ) ^ (-s) * ((p : ℝ) ^ (-s)) ^ j := by
  change |c a (p ^ (j + 1))| * ((p ^ (j + 1) : ℕ) : ℝ) ^ (-s) = _
  rw [c_prime_pow a p j hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm ((j + 1 : ℕ) : ℝ),
    Real.rpow_mul_natCast (by positivity), pow_succ']
  ring

private lemma wAF_local_le (a : ℕ) (s : ℝ) (hs : 0 < s) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k + 1), wAF a s (p ^ j)) ≤
      |w a p - 1| * (p : ℝ) ^ (-s) * (1 - (p : ℝ) ^ (-s))⁻¹ + 1 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos hs)
  have hr' : 0 ≤ (p : ℝ) ^ (-s) := by positivity
  rw [sum_range_succ', pow_zero, (wAF_mul a s).map_one]
  simp_rw [wAF_p_pow a s hp, ← Finset.mul_sum]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ∑ j ∈ range k, ((p : ℝ) ^ (-s)) ^ j
        ≤ ∑' j : ℕ, ((p : ℝ) ^ (-s)) ^ j :=
          (summable_geometric_of_lt_one hr' hr).sum_le_tsum _ (fun _ _ => by positivity)
    _ = (1 - (p : ℝ) ^ (-s))⁻¹ := tsum_geometric_of_lt_one hr' hr

private lemma P_term_ge_one (s : ℝ) (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlt : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos hs)
  have hpos : 0 < 1 - (p : ℝ) ^ (-s) := sub_pos.mpr hlt
  exact (one_le_inv₀ hpos).mpr (by linarith [show 0 ≤ (p : ℝ) ^ (-s) by positivity])

private theorem part2 (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 0 < a →
      let f : ℝ → ℕ → ℝ := fun t d => |c a d| * (d : ℝ) ^ (-t)
      Summable (f s) ∧ (∑' d, f s d) ≤ C * P s a ∧
      ∀ (D : ℕ) (t : ℝ), 1 ≤ D → s < t →
        (∑' d : ℕ, if D < d then f t d else 0) ≤ C * (D : ℝ) ^ (s - t) * P s a := by
  let D0 : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
  have h2lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have h2sub : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.mpr h2lt
  have hD0_pos : 0 < D0 := inv_pos.mpr h2sub
  let R : ℕ → ℝ := fun p => 6 * D0 / (p : ℝ) ^ (1 + s)
  have hR_nn : ∀ p, 0 ≤ R p := fun p => by unfold R; positivity
  have hR_sum : Summable R := by
    have hv := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + s)
    simpa only [R, div_eq_mul_inv, one_mul] using hv.mul_left (6 * D0)
  let C : ℝ := Real.exp (∑' p, R p)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro a ha f
  have hlocal_div : ∀ p k : ℕ, p.Prime → p ∣ a →
      (∑ j ∈ range (k + 1), wAF a s (p ^ j)) ≤ (1 - (p : ℝ) ^ (-s))⁻¹ := by
    intro p k hp hpa
    have hw0 : |w a p - 1| = 1 := by simp [w, hpa]
    have h1 := wAF_local_le a s hs hp k
    rw [hw0, one_mul] at h1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlt : (p : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos hs)
    have hsub : 0 < 1 - (p : ℝ) ^ (-s) := sub_pos.mpr hlt
    calc
      ∑ j ∈ range (k + 1), wAF a s (p ^ j)
          ≤ (p : ℝ) ^ (-s) * (1 - (p : ℝ) ^ (-s))⁻¹ + 1 := h1
      _ = (1 - (p : ℝ) ^ (-s))⁻¹ := by field_simp; ring
  have hlocal_ndiv : ∀ p k : ℕ, p.Prime → ¬ p ∣ a →
      (∑ j ∈ range (k + 1), wAF a s (p ^ j)) ≤ Real.exp (R p) := by
    intro p k hp hpa
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have pp : 0 < (p : ℝ) := by linarith
    have hwb := w_bound hp a
    rw [ite_eq_right hpa] at hwb
    have hpinv : (1 - (p : ℝ) ^ (-s))⁻¹ ≤ D0 := by
      have hle : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      exact inv_anti₀ h2sub (by linarith)
    have hpinv_nn : 0 ≤ (1 - (p : ℝ) ^ (-s))⁻¹ :=
      le_trans zero_le_one (P_term_ge_one s hs hp)
    have hle_R : |w a p - 1| * (p : ℝ) ^ (-s) * (1 - (p : ℝ) ^ (-s))⁻¹ ≤ R p := by
      calc |w a p - 1| * (p : ℝ) ^ (-s) * (1 - (p : ℝ) ^ (-s))⁻¹
          ≤ (6 / (p : ℝ)) * (p : ℝ) ^ (-s) * D0 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hwb (Real.rpow_nonneg pp.le _))
              hpinv hpinv_nn (by positivity)
        _ = R p := by
            unfold R
            rw [Real.rpow_add pp, Real.rpow_one, Real.rpow_neg pp.le]
            ring
    have hle1 : |w a p - 1| * (p : ℝ) ^ (-s) * (1 - (p : ℝ) ^ (-s))⁻¹ + 1 ≤ R p + 1 := by
      linarith
    exact (wAF_local_le a s hs hp k).trans (hle1.trans (Real.add_one_le_exp _))
  have hpartial : ∀ N : ℕ, (∑ d ∈ range N, f s d) ≤ C * P s a := by
    intro N
    have hsub : Icc 1 N ⊆ N.factorial.divisors := by
      intro d hd
      obtain ⟨hl, hu⟩ := mem_Icc.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hl hu, Nat.factorial_ne_zero _⟩
    have h0 : f s 0 = 0 := by simp [f, c]
    have hrange_le : (∑ d ∈ range N, f s d) ≤ ∑ d ∈ N.factorial.divisors, wAF a s d := by
      cases N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ => wAF_nn a s _
      | succ M =>
        calc ∑ d ∈ range (M + 1), f s d
            = ∑ d ∈ Finset.Icc 1 M, f s d := sum_range_succ_eq_Icc h0 M
          _ ≤ ∑ d ∈ Finset.Icc 1 (M + 1), f s d :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ M))
                (fun _ _ _ => wAF_nn a s _)
          _ ≤ ∑ d ∈ (M + 1).factorial.divisors, wAF a s d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => wAF_nn a s _)
    rw [wAF_factor N.factorial a s (Nat.factorial_ne_zero _)] at hrange_le
    set pf := N.factorial.primeFactors
    have hsplit :
        (∏ p ∈ pf, ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j)) =
          (∏ p ∈ pf.filter (· ∣ a), ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j)) *
            (∏ p ∈ pf.filter (fun p => ¬ p ∣ a),
              ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j)) := by
      simpa using (Finset.prod_filter_mul_prod_filter_not pf (· ∣ a)
        (fun p => ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j))).symm
    have hsub_pf : pf.filter (· ∣ a) ⊆ a.primeFactors := fun p hp => by
      have hpm := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hpm.1, hpm.2, ha.ne'⟩
    have hdiv_prod :
        (∏ p ∈ pf.filter (· ∣ a), ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j)) ≤
          P s a := by
      calc (∏ p ∈ pf.filter (· ∣ a),
              ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j))
          ≤ ∏ p ∈ pf.filter (· ∣ a), (1 - (p : ℝ) ^ (-s))⁻¹ := by
            refine Finset.prod_le_prod₀
              (fun _ _ => Finset.sum_nonneg fun _ _ => wAF_nn a s _) ?_
            intro p hp
            exact hlocal_div p _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
              (Finset.mem_filter.mp hp).2
        _ ≤ ∏ p ∈ a.primeFactors, (1 - (p : ℝ) ^ (-s))⁻¹ := by
            rw [← Finset.prod_sdiff hsub_pf]
            refine le_mul_of_one_le_left
              (Finset.prod_nonneg fun p hp =>
                le_trans zero_le_one (P_term_ge_one s hs (Nat.prime_of_mem_primeFactors (hsub_pf hp)))) ?_
            exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
              (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
              (fun p hp =>
                P_term_ge_one s hs (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
    have hndiv_prod :
        (∏ p ∈ pf.filter (fun p => ¬ p ∣ a),
            ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j)) ≤ C := by
      calc (∏ p ∈ pf.filter (fun p => ¬ p ∣ a),
              ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j))
          ≤ ∏ p ∈ pf.filter (fun p => ¬ p ∣ a), Real.exp (R p) := by
            refine Finset.prod_le_prod₀
              (fun _ _ => Finset.sum_nonneg fun _ _ => wAF_nn a s _) ?_
            intro p hp
            exact hlocal_ndiv p _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
              (Finset.mem_filter.mp hp).2
        _ = Real.exp (∑ p ∈ pf.filter (fun p => ¬ p ∣ a), R p) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' p, R p) :=
            Real.exp_le_exp.mpr (hR_sum.sum_le_tsum _ (fun p _ => hR_nn p))
    have hndiv_nn : 0 ≤ ∏ p ∈ pf.filter (fun p => ¬ p ∣ a),
        ∑ j ∈ range (N.factorial.factorization p + 1), wAF a s (p ^ j) :=
      Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => wAF_nn a s _
    have hP_nn : 0 ≤ P s a :=
      Finset.prod_nonneg fun p hp =>
        (le_trans zero_le_one (P_term_ge_one s hs (Nat.prime_of_mem_primeFactors hp)))
    refine hrange_le.trans ?_
    rw [hsplit, mul_comm C]
    exact mul_le_mul hdiv_prod hndiv_prod hndiv_nn hP_nn
  have hsum : Summable (f s) := summable_of_sum_range_le (fun d => wAF_nn a s d) hpartial
  have htsum_le : (∑' d, f s d) ≤ C * P s a :=
    le_of_tendsto hsum.hasSum.tendsto_sum_nat
      (eventually_atTop.mpr ⟨0, fun N _ => hpartial N⟩)
  refine ⟨hsum, htsum_le, ?_⟩
  intro D t hD hst
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hterm : ∀ d : ℕ, (if D < d then f t d else 0) ≤ (D : ℝ) ^ (s - t) * f s d := by
    intro d
    split_ifs with hDd
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hdpos : (0 : ℝ) < d := by linarith
      have hd_le : (D : ℝ) ≤ d := by exact_mod_cast hDd.le
      have hpow : (d : ℝ) ^ (-t) = (d : ℝ) ^ (s - t) * (d : ℝ) ^ (-s) := by
        rw [← Real.rpow_add hdpos]
        congr 1
        ring
      have hrpow_le : (d : ℝ) ^ (s - t) ≤ (D : ℝ) ^ (s - t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hd_le (by linarith)
      change |c a d| * (d : ℝ) ^ (-t) ≤ (D : ℝ) ^ (s - t) * (|c a d| * (d : ℝ) ^ (-s))
      calc |c a d| * (d : ℝ) ^ (-t)
          = |c a d| * ((d : ℝ) ^ (s - t) * (d : ℝ) ^ (-s)) := by rw [hpow]
        _ ≤ |c a d| * ((D : ℝ) ^ (s - t) * (d : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
              (abs_nonneg _)
        _ = (D : ℝ) ^ (s - t) * (|c a d| * (d : ℝ) ^ (-s)) := by ring
    · positivity
  have htail_sum : Summable (fun d : ℕ => if D < d then f t d else 0) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact wAF_nn a t d; exact le_rfl])
      hterm (hsum.mul_left _)
  calc (∑' d : ℕ, if D < d then f t d else 0)
      ≤ ∑' d : ℕ, (D : ℝ) ^ (s - t) * f s d := htail_sum.tsum_le_tsum hterm (hsum.mul_left _)
    _ = (D : ℝ) ^ (s - t) * ∑' d : ℕ, f s d := tsum_mul_left
    _ ≤ (D : ℝ) ^ (s - t) * (C * P s a) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = C * (D : ℝ) ^ (s - t) * P s a := by ring

private theorem part3 (s ξ : ℝ) (hs : 0 < s) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 0 < a → P s a ≤ C * (rad a) ^ ξ := by
  let D0 : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
  have h2lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have h2sub : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.mpr h2lt
  have hD0_ge1 : 1 ≤ D0 :=
    (one_le_inv₀ h2sub).mpr (by linarith [show 0 ≤ (2 : ℝ) ^ (-s) by positivity])
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop D0))
  refine ⟨D0 ^ B, pow_pos (by linarith) B, ?_⟩
  intro a _
  have hfactor : ∀ p ∈ a.primeFactors,
      (1 - (p : ℝ) ^ (-s))⁻¹ ≤ (if p < B then D0 else 1) * (p : ℝ) ^ ξ := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hge1 : 1 ≤ (p : ℝ) ^ ξ := Real.one_le_rpow (by linarith) hξ.le
    have hle_D0 : (1 - (p : ℝ) ^ (-s))⁻¹ ≤ D0 := by
      have hle : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      exact inv_anti₀ h2sub (by linarith)
    split_ifs with hpB
    · exact hle_D0.trans (le_mul_of_one_le_right (by linarith) hge1)
    · rw [one_mul]
      exact hle_D0.trans (hB p (le_of_not_gt hpB))
  have hrad_nn : 0 ≤ rad a := Finset.prod_nonneg fun _ _ => by positivity
  have hrad_pow : ∏ p ∈ a.primeFactors, (p : ℝ) ^ ξ = (rad a) ^ ξ :=
    Real.finsetProd_rpow a.primeFactors (fun p => (p : ℝ)) (fun _ _ => by positivity) ξ
  have hcard : (a.primeFactors.filter (· < B)).card ≤ B := by
    calc (a.primeFactors.filter (· < B)).card
        ≤ (Finset.range B).card := Finset.card_le_card fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = B := Finset.card_range B
  calc P s a
      = ∏ p ∈ a.primeFactors, (1 - (p : ℝ) ^ (-s))⁻¹ := rfl
    _ ≤ ∏ p ∈ a.primeFactors, (if p < B then D0 else 1) * (p : ℝ) ^ ξ :=
        Finset.prod_le_prod₀
          (fun p hp => le_trans zero_le_one (P_term_ge_one s hs (Nat.prime_of_mem_primeFactors hp)))
          hfactor
    _ = (∏ p ∈ a.primeFactors, if p < B then D0 else 1) * ∏ p ∈ a.primeFactors, (p : ℝ) ^ ξ :=
        Finset.prod_mul_distrib
    _ = (∏ _p ∈ a.primeFactors.filter (· < B), D0) * (rad a) ^ ξ := by
        rw [hrad_pow, ← Finset.prod_filter]
    _ = D0 ^ (a.primeFactors.filter (· < B)).card * (rad a) ^ ξ := by
        rw [Finset.prod_const]
    _ ≤ D0 ^ B * (rad a) ^ ξ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD0_ge1 hcard) (Real.rpow_nonneg hrad_nn ξ)

private lemma prod_pow_factorization (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ q ∈ s, q.Prime)
    (p : ℕ) : (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hs_pos : ∏ q ∈ s, q ^ f q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs_pr q hq).ne_zero
    rw [Finset.prod_insert ha,
      Nat.factorization_mul (pow_ne_zero _ ha_pr.ne_zero) hs_pos,
      Finsupp.add_apply, ha_pr.factorization_pow, Finsupp.single_apply, ih hs_pr]
    by_cases hpa : a = p
    · subst hpa
      simp [ha]
    · have hne : p ≠ a := Ne.symm hpa
      simp [hpa, hne, Finset.mem_insert]

private lemma sq_indicator (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 ∣ n), (ArithmeticFunction.moebius k : ℝ)) =
      if Squarefree n then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hr_pos : 0 < r := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hr_fac : ∀ p : ℕ, r.factorization p = n.factorization p / 2 := by
    intro p
    dsimp only [r]
    rw [prod_pow_factorization n.primeFactors (fun q => n.factorization q / 2)
      (fun _ hq => Nat.prime_of_mem_primeFactors hq) p]
    split_ifs with hp
    · rfl
    · have hnp : n.factorization p = 0 := by
        by_cases hpr : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hn0⟩)
        · exact Nat.factorization_eq_zero_of_not_prime n hpr
      rw [hnp, Nat.zero_div]
  have hdvd_iff : ∀ k : ℕ, 1 ≤ k → (k ^ 2 ∣ n ↔ k ∣ r) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hk0) hn0,
      ← Nat.factorization_le_iff_dvd hk0 hr_pos.ne']
    constructor <;> intro h p
    · have hp := h p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
      rw [hr_fac p]
      omega
    · have hp := h p
      rw [hr_fac p] at hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
  have hsq_iff : Squarefree n ↔ r = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    constructor
    · intro h
      dsimp only [r]
      exact Finset.prod_eq_one fun p _ => by
        rw [Nat.div_eq_of_lt (lt_of_le_of_lt (h p) (by norm_num : 1 < 2)), pow_zero]
    · intro hr1 p
      have hf := congrArg (fun x => x.factorization p) hr1
      rw [hr_fac p, Nat.factorization_one] at hf
      simp at hf
      omega
  have hset : (Finset.Icc 1 n).filter (fun k => k ^ 2 ∣ n) = r.divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hk1, _⟩, hd⟩
      exact ⟨(hdvd_iff k hk1).mp hd, hr_pos.ne'⟩
    · rintro ⟨hk, _⟩
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk hr_pos
      have hk2 : k ^ 2 ∣ n := (hdvd_iff k hk1).mpr hk
      have hkn : k ≤ n := le_trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) k) (Nat.le_of_dvd hn hk2)
      exact ⟨⟨hk1, hkn⟩, hk2⟩
  rw [hset, ← Int.cast_sum]
  have hmz : (∑ k ∈ r.divisors, ArithmeticFunction.moebius k : ℤ) = if r = 1 then 1 else 0 := by
    have h1 : (∑ k ∈ r.divisors, ArithmeticFunction.moebius k) =
        ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) r) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply]
    rw [h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [hmz]
  by_cases hr1 : r = 1
  · simp [hr1, hsq_iff.mpr hr1]
  · simp [hr1, mt hsq_iff.mp hr1]

private lemma moebius_abs_le_one (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  by_cases h : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma LSeries_moebius_two :
    (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hre : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre, riemannZeta_two] at hmul
  have hterm_eq : ∀ k : ℕ,
      LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 k =
        (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term]
    · rw [LSeries.term, ite_eq_right hk, Complex.cpow_two]
      push_cast
      rfl
  have hL : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 =
      ((∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    unfold LSeries
    simp_rw [hterm_eq]
    exact (Complex.ofReal_tsum (fun k => (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)).symm
  rw [hL] at hmul
  have hreal : (Real.pi ^ 2 / 6) * (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one] using hmul
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  calc (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)
      = 1 / (Real.pi ^ 2 / 6) := eq_div_of_mul_eq hpi (by linarith)
    _ = 6 / Real.pi ^ 2 := by ring

private noncomputable def Q (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, if Squarefree n then (1 : ℝ) else 0

private lemma Q_eq (X : ℕ) :
    Q X = ∑ k ∈ Finset.Icc 1 (Nat.sqrt X),
      (ArithmeticFunction.moebius k : ℝ) * ((X / k ^ 2 : ℕ) : ℝ) := by
  unfold Q
  have h1 : ∀ n ∈ Finset.Icc 1 X,
      (if Squarefree n then (1 : ℝ) else 0) =
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => k ^ 2 ∣ n),
          (ArithmeticFunction.moebius k : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : n ≤ X := (Finset.mem_Icc.mp hn).2
    rw [← sq_indicator n hn1]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, hkn⟩, hd⟩ => ⟨⟨hk1, hkn.trans hnx⟩, hd⟩, fun ⟨⟨hk1, _⟩, hd⟩ => ?_⟩
    have hkn : k ≤ n := le_trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) k) (Nat.le_of_dvd hn1 hd)
    exact ⟨⟨hk1, hkn⟩, hd⟩
  calc ∑ n ∈ Finset.Icc 1 X, (if Squarefree n then (1 : ℝ) else 0)
      = ∑ n ∈ Finset.Icc 1 X,
          ∑ k ∈ Finset.Icc 1 X,
            if k ^ 2 ∣ n then (ArithmeticFunction.moebius k : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [h1 n hn, Finset.sum_filter]
    _ = ∑ k ∈ Finset.Icc 1 X,
          ∑ n ∈ Finset.Icc 1 X,
            if k ^ 2 ∣ n then (ArithmeticFunction.moebius k : ℝ) else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius k : ℝ) * ((X / k ^ 2 : ℕ) : ℝ) := by
          have hsub : Finset.Icc 1 (Nat.sqrt X) ⊆ Finset.Icc 1 X :=
            Finset.Icc_subset_Icc_right (Nat.sqrt_le_self X)
          have hzero : ∀ k ∈ Finset.Icc 1 X, k ∉ Finset.Icc 1 (Nat.sqrt X) →
              (∑ n ∈ Finset.Icc 1 X,
                if k ^ 2 ∣ n then (ArithmeticFunction.moebius k : ℝ) else 0) = 0 := by
            intro k hk hk_not
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hlt : Nat.sqrt X < k := by
              by_contra hle
              exact hk_not (Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_not_lt hle⟩)
            have hxk : X < k ^ 2 :=
              Nat.lt_of_not_le fun h => hlt.not_ge (Nat.le_sqrt.mpr (by rwa [← sq]))
            refine Finset.sum_eq_zero fun n hn => ?_
            have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
            have hnx : n ≤ X := (Finset.mem_Icc.mp hn).2
            have hndvd : ¬ k ^ 2 ∣ n :=
              fun hd => (Nat.le_of_dvd hn_pos hd).not_gt (lt_of_le_of_lt hnx hxk)
            simp [hndvd]
          rw [← Finset.sum_subset hsub hzero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2_pos : 0 < k ^ 2 := pow_pos hk1 2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcard : (Finset.Icc 1 (X / k ^ 2)).card =
              ((Finset.Icc 1 X).filter (fun n => k ^ 2 ∣ n)).card := by
            refine Finset.card_bij (fun m _ => k ^ 2 * m) ?_ ?_ ?_
            · intro m hm
              have hm1 := (Finset.mem_Icc.mp hm).1
              have hmx := (Finset.mem_Icc.mp hm).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
              · exact Nat.mul_pos hk2_pos hm1
              · calc k ^ 2 * m ≤ k ^ 2 * (X / k ^ 2) := Nat.mul_le_mul_left _ hmx
                  _ ≤ X := Nat.mul_div_le X (k ^ 2)
            · intro m₁ _ m₂ _ h
              exact mul_left_cancel₀ hk2_pos.ne' h
            · intro n hn
              have hn' := Finset.mem_filter.mp hn
              have hn1 := (Finset.mem_Icc.mp hn'.1).1
              have hnx := (Finset.mem_Icc.mp hn'.1).2
              rcases hn'.2 with ⟨m, rfl⟩
              refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
              · exact Nat.pos_of_mul_pos_left hn1
              · exact (Nat.le_div_iff_mul_le hk2_pos).mpr (by linarith)
          rw [← hcard, Nat.card_Icc]
          simp

private lemma Q_err (X : ℕ) :
    |Q X - (6 / Real.pi ^ 2) * (X : ℝ)| ≤ 3 * Real.sqrt (X : ℝ) := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [Q]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  set K := Nat.sqrt X
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr hX1
  have hK_le : (K : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt' (by positivity)]
    have h1 : K ^ 2 ≤ X := by rw [sq]; exact Nat.sqrt_le X
    exact_mod_cast h1
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ (K : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : X ≤ (K + 1) ^ 2 := by
      rw [sq]
      exact (Nat.lt_succ_sqrt X).le
    exact_mod_cast h1
  have hsumR : Summable (fun k : ℕ => (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (2 : ℝ))) ?_
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, Real.rpow_two]
    exact div_le_div_of_nonneg_right (moebius_abs_le_one k) (sq_nonneg _)
  have hsplit : (6 / Real.pi ^ 2) =
      (∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) +
        ∑' j : ℕ, (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) /
          ((j + (K + 1) : ℕ) : ℝ) ^ 2 := by
    rw [← LSeries_moebius_two, ← hsumR.sum_add_tsum_nat_add (K + 1)]
    congr 1
    exact sum_range_succ_eq_Icc (by simp) K
  have htail_bound :
      |∑' j : ℕ, (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) /
          ((j + (K + 1) : ℕ) : ℝ) ^ 2| ≤ 1 / (K : ℝ) := by
    let g : ℕ → ℝ := fun j =>
      (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2
    let b : ℕ → ℝ := fun j => 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)
    have hb_part : ∀ N : ℕ, ∑ j ∈ Finset.range N, b j =
        1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
      intro N
      have h := Finset.sum_range_sub' (fun j => 1 / ((j + K : ℕ) : ℝ)) N
      have hb_eq : ∀ j : ℕ, b j = 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + 1 + K : ℕ) : ℝ) := fun j => by
        dsimp only [b]
        rw [Nat.add_right_comm j 1 K]
      simp_rw [hb_eq]
      simpa using h
    have hb_tend : Tendsto (fun N : ℕ => 1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ))
        atTop (𝓝 (1 / (K : ℝ))) := by
      have ht : Tendsto (fun N : ℕ => 1 / ((N + K : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hcomp := tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat K))
        simpa only [Function.comp_def, one_div] using hcomp
      simpa using tendsto_const_nhds.sub ht
    have hb_nn : ∀ j, 0 ≤ b j := fun j => by
      dsimp only [b]
      have h1 : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + K by omega)
      have h2 : ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    have hb_hasSum : HasSum b (1 / (K : ℝ)) :=
      (hasSum_iff_tendsto_nat_of_nonneg hb_nn (1 / (K : ℝ))).mpr (by simpa [hb_part] using hb_tend)
    have hg_sum : Summable g :=
      (summable_nat_add_iff (K + 1)).mpr hsumR
    have hg_le : ∀ j, |g j| ≤ b j := fun j => by
      dsimp only [g, b]
      have hjk1 : (0 : ℝ) < ((j + (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < j + (K + 1) by omega)
      have hjk0 : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + K by omega)
      have hsq : ((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ) ≤
          ((j + (K + 1) : ℕ) : ℝ) ^ 2 := by
        have h1 : ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        have h2 : ((j + K + 1 : ℕ) : ℝ) = ((j + (K + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [← h2]
        nlinarith
      rw [abs_div, abs_pow, Nat.abs_cast]
      calc |((ArithmeticFunction.moebius (j + (K + 1)) : ℤ) : ℝ)| /
            ((j + (K + 1) : ℕ) : ℝ) ^ 2
          ≤ 1 / ((j + (K + 1) : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (moebius_abs_le_one _) (by positivity)
        _ ≤ 1 / (((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hsq
        _ = 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ) := by
            have hdiff : ((j + K + 1 : ℕ) : ℝ) - ((j + K : ℕ) : ℝ) = 1 := by
              push_cast; ring
            rw [div_sub_div _ _ hjk0.ne' (by positivity), one_mul, mul_one, hdiff]
    calc |∑' j, g j|
        = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_sum.norm
      _ = ∑' j, |g j| := tsum_congr fun _ => Real.norm_eq_abs _
      _ ≤ ∑' j, b j := hg_sum.norm.tsum_le_tsum hg_le hb_hasSum.summable
      _ = 1 / (K : ℝ) := hb_hasSum.tsum_eq
  have hmain_bound :
      |∑ k ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius k : ℝ) * (((X / k ^ 2 : ℕ) : ℝ) - (X : ℝ) / (k : ℝ) ^ 2)| ≤
        (K : ℝ) := by
    calc |∑ k ∈ Finset.Icc 1 K, _|
        ≤ ∑ k ∈ Finset.Icc 1 K,
            |(ArithmeticFunction.moebius k : ℝ) *
              (((X / k ^ 2 : ℕ) : ℝ) - (X : ℝ) / (k : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
          have hdiv_le : ((X / k ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) ^ 2 := by
            rw [le_div_iff₀ hk2]
            exact_mod_cast Nat.div_mul_le_self X (k ^ 2)
          have hdiv_lt : (X : ℝ) / (k : ℝ) ^ 2 < ((X / k ^ 2 : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ hk2]
            have hnat : X < (X / k ^ 2 + 1) * k ^ 2 := by
              rw [add_one_mul]
              exact Nat.lt_div_mul_add (pow_pos hk1 2)
            exact_mod_cast hnat
          have hdiff : |((X / k ^ 2 : ℕ) : ℝ) - (X : ℝ) / (k : ℝ) ^ 2| ≤ 1 :=
            abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          rw [abs_mul]
          simpa using mul_le_mul (moebius_abs_le_one k) hdiff (abs_nonneg _) zero_le_one
      _ = (K : ℝ) := by simp [Nat.card_Icc]
  have hdiff_eq : Q X - (6 / Real.pi ^ 2) * (X : ℝ) =
      (∑ k ∈ Finset.Icc 1 K,
        (ArithmeticFunction.moebius k : ℝ) * (((X / k ^ 2 : ℕ) : ℝ) - (X : ℝ) / (k : ℝ) ^ 2)) -
      (X : ℝ) * ∑' j : ℕ, (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) /
        ((j + (K + 1) : ℕ) : ℝ) ^ 2 := by
    rw [Q_eq, hsplit, add_mul, Finset.sum_mul]
    have hsum_eq : (∑ k ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) * (X : ℝ)) =
        ∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) * ((X : ℝ) / (k : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]
    have hsub_eq : (∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) * ((X / k ^ 2 : ℕ) : ℝ)) -
        (∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) * ((X : ℝ) / (k : ℝ) ^ 2)) =
        ∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) *
          (((X / k ^ 2 : ℕ) : ℝ) - (X : ℝ) / (k : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) * ((X / k ^ 2 : ℕ) : ℝ)) -
        ((∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) * ((X : ℝ) / (k : ℝ) ^ 2)) +
          (∑' j : ℕ, (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) /
            ((j + (K + 1) : ℕ) : ℝ) ^ 2) * (X : ℝ)) = _
    rw [← sub_sub, hsub_eq]
    ring
  rw [hdiff_eq]
  have hXK : (X : ℝ) / (K : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hKge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    rw [div_le_iff₀ hKpos]
    calc (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ Real.sqrt (X : ℝ) * ((K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (X : ℝ) * (2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (X : ℝ) * (K : ℝ) := by ring
  calc |∑ k ∈ Finset.Icc 1 K, _ - (X : ℝ) * ∑' j : ℕ, _|
      ≤ |∑ k ∈ Finset.Icc 1 K, _| + |(X : ℝ) * ∑' j : ℕ, _| := abs_sub _ _
    _ = |∑ k ∈ Finset.Icc 1 K, _| + (X : ℝ) * |∑' j : ℕ, _| := by
        rw [abs_mul, Nat.abs_cast]
    _ ≤ (K : ℝ) + (X : ℝ) * (1 / (K : ℝ)) := by
        exact add_le_add hmain_bound (mul_le_mul_of_nonneg_left htail_bound (by positivity))
    _ = (K : ℝ) + (X : ℝ) / (K : ℝ) := by rw [mul_one_div]
    _ ≤ Real.sqrt (X : ℝ) + 2 * Real.sqrt (X : ℝ) := add_le_add hK_le hXK
    _ = 3 * Real.sqrt (X : ℝ) := by ring

private lemma prefix_eq (a Y : ℕ) (ha : 0 < a) :
    ∑ q ∈ Finset.Icc 1 Y, v a q = ∑ d ∈ Finset.Icc 1 Y, c a d * Q (Y / d) := by
  have h1 : ∑ q ∈ Finset.Icc 1 Y, v a q =
      ∑ q ∈ Finset.Icc 1 Y, ∑ d ∈ q.divisors, if Squarefree (q / d) then c a d else 0 :=
    Finset.sum_congr rfl fun q hq => part1 a q ha (Finset.mem_Icc.mp hq).1
  rw [h1]
  have h2 : (∑ q ∈ Finset.Icc 1 Y, ∑ d ∈ q.divisors, if Squarefree (q / d) then c a d else 0) =
      ∑ q ∈ Finset.Icc 1 Y, ∑ d ∈ Finset.Icc 1 Y,
        if d ∣ q ∧ Squarefree (q / d) then c a d else 0 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqY : q ≤ Y := (Finset.mem_Icc.mp hq).2
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hdq, _⟩, hsq⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdq hq1,
        (Nat.le_of_dvd hq1 hdq).trans hqY⟩, hdq, hsq⟩,
      fun ⟨_, hdq, hsq⟩ => ⟨⟨hdq, by omega⟩, hsq⟩⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  unfold Q
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  refine Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm1, hsq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm_pos, hm_le⟩ := Finset.mem_Icc.mp hm1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm_pos, ?_⟩,
      dvd_mul_right d m, by rwa [Nat.mul_div_cancel_left m hd1]⟩
    calc d * m ≤ d * (Y / d) := Nat.mul_le_mul_left d hm_le
      _ ≤ Y := Nat.mul_div_le Y d
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd1 h
  · intro q hq
    obtain ⟨hq1, hdq, hsq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pos, hq_le⟩ := Finset.mem_Icc.mp hq1
    refine ⟨q / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hq_pos hdq) hd1, Nat.div_le_div_right hq_le⟩, hsq⟩,
      Nat.mul_div_cancel' hdq⟩

private lemma sv1_sum_d (a : ℕ)
    (hsum12 : Summable (fun d : ℕ => |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Summable (fun d : ℕ => c a d / (d : ℝ)) := by
  refine Summable.of_norm_bounded hsum12 ?_
  intro d
  rcases eq_or_ne d 0 with rfl | hd
  · simp [c]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_eq_mul_inv]
  have hinv : ((d : ℝ))⁻¹ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (d : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)

private lemma sv1_m_split (a Y : ℕ)
    (hsum_d : Summable (fun d : ℕ => c a d / (d : ℝ))) :
    m a * (Y : ℝ) =
      (6 / Real.pi ^ 2) * (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, c a d / (d : ℝ)) +
        (6 / Real.pi ^ 2) * (Y : ℝ) *
          ∑' d : ℕ, if Y < d then c a d / (d : ℝ) else 0 := by
  unfold m
  have hspl : (∑' d : ℕ, c a d / (d : ℝ)) =
      (∑ d ∈ Finset.Icc 1 Y, c a d / (d : ℝ)) +
        ∑' d : ℕ, if Y < d then c a d / (d : ℝ) else 0 := by
    rw [← hsum_d.sum_add_tsum_nat_add (Y + 1)]
    congr 1
    · exact sum_range_succ_eq_Icc (by simp [c]) Y
    · symm
      have htail_s : Summable (fun x : ℕ => if Y < x then c a x / (x : ℝ) else 0) := by
        refine Summable.of_norm_bounded hsum_d.norm ?_
        intro d
        split_ifs
        · exact le_rfl
        · exact norm_nonneg _
      rw [← htail_s.sum_add_tsum_nat_add (Y + 1)]
      have hzero : (∑ x ∈ Finset.range (Y + 1), if Y < x then c a x / (x : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have := Finset.mem_range.mp hx
          simp [show ¬ Y < x by omega]
      rw [hzero, zero_add]
      refine tsum_congr fun j => ?_
      simp [show Y < j + (Y + 1) by omega]
  rw [hspl]
  ring

private lemma sv1_h1 (C0 : ℝ) (a Y : ℕ)
    (hsum12 : Summable (fun d : ℕ => |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ))))
    (htsum12 : (∑' d : ℕ, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤ C0 * P (1 / 2) a) :
    |∑ d ∈ Finset.Icc 1 Y, c a d * (Q (Y / d) - (6 / Real.pi ^ 2) * ((Y / d : ℕ) : ℝ))| ≤
      3 * C0 * Real.sqrt (Y : ℝ) * P (1 / 2) a := by
  have hhalf_eq : ∀ d : ℕ, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ)) =
      |c a d| * (Real.sqrt (d : ℝ))⁻¹ := fun d => by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  calc |∑ d ∈ Finset.Icc 1 Y, c a d * (Q (Y / d) - (6 / Real.pi ^ 2) * ((Y / d : ℕ) : ℝ))|
      ≤ ∑ d ∈ Finset.Icc 1 Y,
          |c a d| * |Q (Y / d) - (6 / Real.pi ^ 2) * ((Y / d : ℕ) : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun d _ => abs_mul _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 Y,
          |c a d| * (3 * Real.sqrt ((Y : ℝ) / (d : ℝ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        refine mul_le_mul_of_nonneg_left ((Q_err (Y / d)).trans ?_) (abs_nonneg _)
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        rw [le_div_iff₀ hdpos]
        exact_mod_cast Nat.div_mul_le_self Y d
    _ = 3 * Real.sqrt (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Y, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        rw [Real.sqrt_div (by positivity), hhalf_eq]
        ring
    _ ≤ 3 * Real.sqrt (Y : ℝ) * (∑' d : ℕ, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum12.sum_le_tsum _ (fun d _ => by positivity)
    _ ≤ 3 * Real.sqrt (Y : ℝ) * (C0 * P (1 / 2) a) :=
        mul_le_mul_of_nonneg_left htsum12 (by positivity)
    _ = 3 * C0 * Real.sqrt (Y : ℝ) * P (1 / 2) a := by ring

private lemma sv1_h2 (C0 : ℝ) (a Y : ℕ)
    (hsum12 : Summable (fun d : ℕ => |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ))))
    (htsum12 : (∑' d : ℕ, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤ C0 * P (1 / 2) a) :
    |∑ d ∈ Finset.Icc 1 Y,
        c a d * ((6 / Real.pi ^ 2) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)))| ≤
      (6 / Real.pi ^ 2) * C0 * Real.sqrt (Y : ℝ) * P (1 / 2) a := by
  calc |∑ d ∈ Finset.Icc 1 Y, _|
      ≤ ∑ d ∈ Finset.Icc 1 Y,
          |c a d| * ((6 / Real.pi ^ 2) * |((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun d _ => by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 6 / Real.pi ^ 2)]
    _ ≤ ∑ d ∈ Finset.Icc 1 Y,
          |c a d| * ((6 / Real.pi ^ 2) * (Real.sqrt (Y : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_le_Y : d ≤ Y := (Finset.mem_Icc.mp hd).2
        have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
        have hdiv_le : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]
          exact_mod_cast Nat.div_mul_le_self Y d
        have hdiv_lt : (Y : ℝ) / (d : ℝ) < ((Y / d : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hdpos]
          have hnat : Y < (Y / d + 1) * d := by
            rw [add_one_mul]
            exact Nat.lt_div_mul_add hd1
          exact_mod_cast hnat
        have hfl : |((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have h1_le_sqrt : 1 ≤ Real.sqrt (Y : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hdpos.le, ← Real.sqrt_eq_rpow]
          have hle : Real.sqrt (d : ℝ) ≤ Real.sqrt (Y : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hd_le_Y)
          have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
          calc (1 : ℝ) = Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := (mul_inv_cancel₀ hsd.ne').symm
            _ ≤ Real.sqrt (Y : ℝ) * (Real.sqrt (d : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hle (by positivity)
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hfl.trans h1_le_sqrt) (by positivity)) (abs_nonneg _)
    _ = (6 / Real.pi ^ 2) * Real.sqrt (Y : ℝ) *
          ∑ d ∈ Finset.Icc 1 Y, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (6 / Real.pi ^ 2) * Real.sqrt (Y : ℝ) *
          (∑' d : ℕ, |c a d| * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum12.sum_le_tsum _ (fun d _ => by positivity)
    _ ≤ (6 / Real.pi ^ 2) * Real.sqrt (Y : ℝ) * (C0 * P (1 / 2) a) :=
        mul_le_mul_of_nonneg_left htsum12 (by positivity)
    _ = (6 / Real.pi ^ 2) * C0 * Real.sqrt (Y : ℝ) * P (1 / 2) a := by ring

private lemma sv1_h3 (C0 : ℝ) (a Y : ℕ) (hY : 0 < Y)
    (hsum_d : Summable (fun d : ℕ => c a d / (d : ℝ)))
    (htailY : (∑' d : ℕ, if Y < d then |c a d| * (d : ℝ) ^ (-(1 : ℝ)) else 0) ≤
      C0 * (Y : ℝ) ^ ((1 / 2 : ℝ) - 1) * P (1 / 2) a) :
    |(6 / Real.pi ^ 2) * (Y : ℝ) * ∑' d : ℕ, if Y < d then c a d / (d : ℝ) else 0| ≤
      (6 / Real.pi ^ 2) * C0 * Real.sqrt (Y : ℝ) * P (1 / 2) a := by
  have hsum_tail : Summable (fun d : ℕ => if Y < d then c a d / (d : ℝ) else 0) := by
    refine Summable.of_norm_bounded hsum_d.norm fun d => ?_
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have htail_abs : |∑' d : ℕ, if Y < d then c a d / (d : ℝ) else 0| ≤
      ∑' d : ℕ, if Y < d then |c a d| * (d : ℝ) ^ (-(1 : ℝ)) else 0 := by
    calc |∑' d : ℕ, _|
        = ‖∑' d : ℕ, if Y < d then c a d / (d : ℝ) else 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' d : ℕ, ‖if Y < d then c a d / (d : ℝ) else 0‖ :=
          norm_tsum_le_tsum_norm hsum_tail.norm
      _ = ∑' d : ℕ, if Y < d then |c a d| * (d : ℝ) ^ (-(1 : ℝ)) else 0 := by
          refine tsum_congr fun d => ?_
          split_ifs with hd
          · rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_eq_mul_inv, Real.rpow_neg_one]
          · simp
  have hYpow : (Y : ℝ) * (Y : ℝ) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt (Y : ℝ) := by
    have hYp : (0 : ℝ) < Y := by exact_mod_cast hY
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      ← Real.rpow_one_add' hYp.le (by norm_num : (1 : ℝ) + -(1 / 2 : ℝ) ≠ 0)]
    congr 1
    norm_num
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 6 / Real.pi ^ 2), Nat.abs_cast]
  calc (6 / Real.pi ^ 2) * (Y : ℝ) * |∑' d : ℕ, _|
      ≤ (6 / Real.pi ^ 2) * (Y : ℝ) * (C0 * (Y : ℝ) ^ ((1 / 2 : ℝ) - 1) * P (1 / 2) a) :=
        mul_le_mul_of_nonneg_left (htail_abs.trans htailY) (by positivity)
    _ = (6 / Real.pi ^ 2) * C0 * ((Y : ℝ) * (Y : ℝ) ^ ((1 / 2 : ℝ) - 1)) * P (1 / 2) a := by ring
    _ = (6 / Real.pi ^ 2) * C0 * Real.sqrt (Y : ℝ) * P (1 / 2) a := by rw [hYpow]

private lemma sv1_total (a Y : ℕ) (ha : 0 < a)
    (hsum_d : Summable (fun d : ℕ => c a d / (d : ℝ))) :
    (∑ q ∈ Finset.Icc 1 Y, v a q) - m a * (Y : ℝ) =
      (∑ d ∈ Finset.Icc 1 Y, c a d * (Q (Y / d) - (6 / Real.pi ^ 2) * ((Y / d : ℕ) : ℝ))) +
      (∑ d ∈ Finset.Icc 1 Y,
        c a d * ((6 / Real.pi ^ 2) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)))) -
      ((6 / Real.pi ^ 2) * (Y : ℝ) * ∑' d : ℕ, if Y < d then c a d / (d : ℝ) else 0) := by
  rw [prefix_eq a Y ha, sv1_m_split a Y hsum_d, sub_add_eq_sub_sub]
  congr 1
  have hmul : (6 / Real.pi ^ 2) * (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, c a d / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 Y, c a d * ((6 / Real.pi ^ 2) * ((Y : ℝ) / (d : ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hmul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem part4 :
    ∃ C : ℝ, 0 < C ∧ ∀ a Y : ℕ, 0 < a → 0 < Y →
      |(∑ q ∈ Finset.Icc 1 Y, v a q) - m a * (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * P (1 / 2) a := by
  obtain ⟨C0, hC0_pos, hP2⟩ := part2 (1 / 2) (by norm_num)
  refine ⟨(3 + 12 / Real.pi ^ 2) * C0, by positivity, ?_⟩
  intro a Y ha hY
  obtain ⟨hsum12, htsum12, htail⟩ := hP2 a ha
  have hsum_d := sv1_sum_d a hsum12
  have h1_bound := sv1_h1 C0 a Y hsum12 htsum12
  have h2_bound := sv1_h2 C0 a Y hsum12 htsum12
  have h3_bound := sv1_h3 C0 a Y hY hsum_d (htail Y 1 hY (by norm_num))
  have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := fun x y z => by
    linarith [abs_sub (x + y) z, abs_add_le x y]
  rw [sv1_total a Y ha hsum_d]
  exact (htri _ _ _).trans
    ((add_le_add (add_le_add h1_bound h2_bound) h3_bound).trans_eq (by ring))

end

end TriangleSV1

theorem Conjectures.TriangleLogSaving.SV1 : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let rad : ℕ → ℝ := fun a => ∏ p ∈ a.primeFactors, (p:ℝ)
let P : ℝ → ℕ → ℝ := fun s a => ∏ p ∈ a.primeFactors, (1 - (p:ℝ)^(-s))⁻¹
(∀ a n : ℕ, 0 < a → 0 < n →
  v a n = ∑ d ∈ n.divisors, if Squarefree (n/d) then c a d else 0) ∧
(∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 0 < a →
  let f : ℝ → ℕ → ℝ := fun t d => |c a d| * (d:ℝ)^(-t)
  Summable (f s) ∧ (∑' d, f s d) ≤ C*P s a ∧
  ∀ (D : ℕ) (t : ℝ), 1 ≤ D → s < t →
    (∑' d : ℕ, if D < d then f t d else 0) ≤ C*(D:ℝ)^(s-t)*P s a) ∧
(∀ s ξ : ℝ, 0 < s → 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 0 < a → P s a ≤ C*(rad a)^ξ) ∧
(∃ C : ℝ, 0 < C ∧ ∀ a Y : ℕ, 0 < a → 0 < Y →
  |(∑ q ∈ Finset.Icc 1 Y, v a q) - m a * (Y:ℝ)| ≤ C*Real.sqrt (Y:ℝ)*P (1/2) a)) := by
  exact ⟨TriangleSV1.part1, TriangleSV1.part2, TriangleSV1.part3, TriangleSV1.part4⟩
