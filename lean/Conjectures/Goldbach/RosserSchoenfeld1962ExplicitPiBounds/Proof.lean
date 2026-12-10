import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds

open Real Set MeasureTheory

/-! ### Section 1: Bridge between Finset prime count and Nat.primeCounting -/

private lemma card_filter_Icc_prime_eq_primeCounting
    (inst : DecidablePred Nat.Prime) (N : ℕ) :
    (@Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 N)).card = Nat.primeCounting N := by
  have h1 : @Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 N) =
      (Finset.Icc 2 N).filter Nat.Prime := by
    ext p
    simp
  rw [h1, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨⟨_, hpN⟩, hp⟩ => ⟨hpN, hp⟩, fun ⟨hpN, hp⟩ => ⟨⟨hp.two_le, hpN⟩, hp⟩⟩

/-! ### Section 2: Certified rational exponential and logarithm bounds -/

private def polyLo (r : ℕ) : ℕ :=
  120 * 10 ^ 15 + 120 * 10 ^ 12 * r + 60 * 10 ^ 9 * r ^ 2 +
    20 * 10 ^ 6 * r ^ 3 + 5 * 10 ^ 3 * r ^ 4 + r ^ 5

private def polyHi (r : ℕ) : ℕ :=
  360 * 10 ^ 18 + 360 * 10 ^ 15 * r + 180 * 10 ^ 12 * r ^ 2 +
    60 * 10 ^ 9 * r ^ 3 + 15 * 10 ^ 6 * r ^ 4 + 3 * 10 ^ 3 * r ^ 5 + r ^ 6

private def checkLogLe (x m : ℕ) : Bool :=
  let k := m / 1000
  let r := m % 1000
  decide (x * (100000 ^ k * (120 * 10 ^ 15)) ≤ 271828 ^ k * polyLo r)

private def checkLogGe (x m : ℕ) : Bool :=
  let k := m / 1000
  let r := m % 1000
  decide (271829 ^ k * polyHi r ≤ x * (100000 ^ k * (360 * 10 ^ 18)))

private lemma exp_ge_polyLo (r : ℕ) :
    (polyLo r : ℝ) / (120 * 10 ^ 15 : ℝ) ≤ Real.exp ((r : ℝ) / 1000) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (r : ℝ) / 1000) (by positivity) 6
  have heq : (∑ i ∈ Finset.range 6, ((r : ℝ) / 1000) ^ i / (i.factorial : ℝ)) =
      (polyLo r : ℝ) / (120 * 10 ^ 15 : ℝ) := by
    simp only [polyLo, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    push_cast
    ring
  linarith

private lemma exp_le_polyHi {r : ℕ} (hr : r ≤ 1000) :
    Real.exp ((r : ℝ) / 1000) ≤ (polyHi r : ℝ) / (360 * 10 ^ 18 : ℝ) := by
  have hfr : (0 : ℝ) ≤ (r : ℝ) / 1000 := by positivity
  have hfr1 : (r : ℝ) / 1000 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact_mod_cast hr
  have habs : |(r : ℝ) / 1000| ≤ 1 := by
    rw [abs_of_nonneg hfr]
    exact hfr1
  have hb := Real.exp_bound (x := (r : ℝ) / 1000) habs (n := 6) (by norm_num)
  rw [abs_of_nonneg hfr] at hb
  have hub : Real.exp ((r : ℝ) / 1000) ≤
      (∑ m ∈ Finset.range 6, ((r : ℝ) / 1000) ^ m / (m.factorial : ℝ)) +
        ((r : ℝ) / 1000) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
    linarith [(abs_le.mp hb).2]
  have htail : ((r : ℝ) / 1000) ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤
      ((r : ℝ) / 1000) ^ 6 / 360 := by
    have hp : (0 : ℝ) ≤ ((r : ℝ) / 1000) ^ 6 := by positivity
    have hcoeff : (Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6) ≤ 1 / 360 := by
      norm_num [Nat.factorial]
    nlinarith
  have heq : (∑ m ∈ Finset.range 6, ((r : ℝ) / 1000) ^ m / (m.factorial : ℝ)) +
      ((r : ℝ) / 1000) ^ 6 / 360 = (polyHi r : ℝ) / (360 * 10 ^ 18 : ℝ) := by
    simp only [polyHi, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    push_cast
    ring
  linarith

private lemma log_le_of_checkLogLe {x m : ℕ} (hx : 0 < x) (h : checkLogLe x m = true) :
    Real.log (x : ℝ) ≤ (m : ℝ) / 1000 := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [Real.log_le_iff_le_exp hxpos]
  set k := m / 1000
  set r := m % 1000
  have hm_eq : (m : ℝ) / 1000 = (k : ℝ) + (r : ℝ) / 1000 := by
    have hdm : 1000 * k + r = m := Nat.div_add_mod m 1000
    have hdmR : (1000 : ℝ) * (k : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hdm
    linarith
  have hnat : x * (100000 ^ k * (120 * 10 ^ 15)) ≤ 271828 ^ k * polyLo r := by
    simpa [checkLogLe, k, r] using h
  have hreal : (x : ℝ) * ((100000 : ℝ) ^ k * (120 * 10 ^ 15 : ℝ)) ≤
      (271828 : ℝ) ^ k * (polyLo r : ℝ) := by
    exact_mod_cast hnat
  have hdiv : (x : ℝ) ≤
      ((271828 : ℝ) / 100000) ^ k * ((polyLo r : ℝ) / (120 * 10 ^ 15 : ℝ)) := by
    rw [div_pow, ← mul_div_mul_comm]
    rw [le_div_iff₀ (by positivity)]
    exact hreal
  have he1 : (271828 : ℝ) / 100000 ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hek : ((271828 : ℝ) / 100000) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by positivity) he1 k
  have her : (polyLo r : ℝ) / (120 * 10 ^ 15 : ℝ) ≤ Real.exp ((r : ℝ) / 1000) :=
    exp_ge_polyLo r
  have hexp_eq : (Real.exp 1) ^ k * Real.exp ((r : ℝ) / 1000) = Real.exp ((m : ℝ) / 1000) := by
    rw [hm_eq, Real.exp_add, ← Real.exp_nat_mul, mul_one]
  calc (x : ℝ) ≤ ((271828 : ℝ) / 100000) ^ k * ((polyLo r : ℝ) / (120 * 10 ^ 15 : ℝ)) := hdiv
    _ ≤ (Real.exp 1) ^ k * Real.exp ((r : ℝ) / 1000) :=
        mul_le_mul hek her (by positivity) (by positivity)
    _ = Real.exp ((m : ℝ) / 1000) := hexp_eq

private lemma log_ge_of_checkLogGe {x m : ℕ} (hx : 0 < x) (h : checkLogGe x m = true) :
    (m : ℝ) / 1000 ≤ Real.log (x : ℝ) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [Real.le_log_iff_exp_le hxpos]
  set k := m / 1000
  set r := m % 1000
  have hr : r ≤ 1000 := le_of_lt (Nat.mod_lt m (by norm_num))
  have hm_eq : (m : ℝ) / 1000 = (k : ℝ) + (r : ℝ) / 1000 := by
    have hdm : 1000 * k + r = m := Nat.div_add_mod m 1000
    have hdmR : (1000 : ℝ) * (k : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hdm
    linarith
  have hnat : 271829 ^ k * polyHi r ≤ x * (100000 ^ k * (360 * 10 ^ 18)) := by
    simpa [checkLogGe, k, r] using h
  have hreal : (271829 : ℝ) ^ k * (polyHi r : ℝ) ≤
      (x : ℝ) * ((100000 : ℝ) ^ k * (360 * 10 ^ 18 : ℝ)) := by
    exact_mod_cast hnat
  have hdiv : ((271829 : ℝ) / 100000) ^ k * ((polyHi r : ℝ) / (360 * 10 ^ 18 : ℝ)) ≤
      (x : ℝ) := by
    rw [div_pow, ← mul_div_mul_comm, div_le_iff₀ (by positivity)]
    exact hreal
  have he1 : Real.exp 1 ≤ (271829 : ℝ) / 100000 := by
    linarith [Real.exp_one_lt_d9]
  have hek : (Real.exp 1) ^ k ≤ ((271829 : ℝ) / 100000) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1 k
  have her : Real.exp ((r : ℝ) / 1000) ≤ (polyHi r : ℝ) / (360 * 10 ^ 18 : ℝ) :=
    exp_le_polyHi hr
  have hexp_eq : Real.exp ((m : ℝ) / 1000) = (Real.exp 1) ^ k * Real.exp ((r : ℝ) / 1000) := by
    rw [hm_eq, Real.exp_add, ← Real.exp_nat_mul, mul_one]
  calc Real.exp ((m : ℝ) / 1000) = (Real.exp 1) ^ k * Real.exp ((r : ℝ) / 1000) := hexp_eq
    _ ≤ ((271829 : ℝ) / 100000) ^ k * ((polyHi r : ℝ) / (360 * 10 ^ 18 : ℝ)) :=
        mul_le_mul hek her (Real.exp_pos _).le (by positivity)
    _ ≤ (x : ℝ) := hdiv

private lemma log_5000_bounds :
    (851 : ℝ) / 100 ≤ Real.log (5000 : ℝ) ∧ Real.log (5000 : ℝ) ≤ (852 : ℝ) / 100 := by
  have hlo : checkLogGe 5000 8510 = true := by decide
  have hhi : checkLogLe 5000 8520 = true := by decide
  have h1 := log_ge_of_checkLogGe (by norm_num : 0 < 5000) hlo
  have h2 := log_le_of_checkLogLe (by norm_num : 0 < 5000) hhi
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-! ### Section 3: Fast kernel primality and single-pass interval verification on 17..5000 -/

private def P70 : ℕ := 7858321551080267055879090

private def coprimeFuel : ℕ → ℕ → ℕ → Option Bool
  | 0, _, _ => none
  | _ + 1, 0, b => some (b == 1)
  | k + 1, a + 1, b => coprimeFuel k (b % (a + 1)) (a + 1)

private lemma coprimeFuel_spec :
    ∀ k a b r, coprimeFuel k a b = some r → (r = true ↔ Nat.Coprime a b)
  | 0, _, _, _, h => by simp [coprimeFuel] at h
  | _ + 1, 0, b, r, h => by
      simp only [coprimeFuel, Option.some.injEq] at h
      subst h
      simp [Nat.coprime_zero_left]
  | k + 1, a + 1, b, r, h => by
      have ih := coprimeFuel_spec k (b % (a + 1)) (a + 1) r h
      rw [ih]
      unfold Nat.Coprime
      rw [Nat.gcd_rec (a + 1) b]

private def isSmallPrime67 (n : ℕ) : Bool :=
  n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
    n == 19 || n == 23 || n == 29 || n == 31 || n == 37 || n == 41 ||
    n == 43 || n == 47 || n == 53 || n == 59 || n == 61 || n == 67

private lemma isSmallPrime67_eq :
    ∀ n ∈ Finset.range 68, isSmallPrime67 n = decide n.Prime := by
  decide

private lemma P70_eq_prod :
    P70 = ∏ q ∈ (Finset.range 68).filter Nat.Prime, q := by
  decide

private lemma dvd_P70_of_prime_le_70 {p : ℕ} (hp : p.Prime) (hlt : p < 71) :
    p ∣ P70 := by
  have hp68 : p < 68 := by
    by_contra hge
    have hcases : p = 68 ∨ p = 69 ∨ p = 70 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  rw [P70_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp68, hp⟩)

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) :
    ∀ (s : Finset ℕ), p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp at h
      exact absurd h hp.ne_one
  | @insert a t ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t, h1⟩
      · obtain ⟨q, hq, hd⟩ := ih h2
        exact ⟨q, Finset.mem_insert_of_mem hq, hd⟩

private def isPrime5040Opt (n : ℕ) : Option Bool :=
  if n < 68 then some (isSmallPrime67 n) else coprimeFuel 22 n P70

private lemma isPrime5040Opt_spec {n : ℕ} {r : Bool} (hn : n ≤ 5040)
    (h : isPrime5040Opt n = some r) : r = true ↔ n.Prime := by
  unfold isPrime5040Opt at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h
    subst h
    have hmem : n ∈ Finset.range 68 := Finset.mem_range.mpr hlt
    rw [isSmallPrime67_eq n hmem, decide_eq_true_eq]
  · have hcop := coprimeFuel_spec 22 n P70 r h
    rw [hcop]
    constructor
    · intro hc
      by_contra hnp
      have hn1 : n ≠ 1 := by omega
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_lt : n.minFac < 71 := by nlinarith
      have hmf_P70 : n.minFac ∣ P70 :=
        dvd_P70_of_prime_le_70 hmf_prime hmf_lt
      have h1 : n.minFac ∣ Nat.gcd n P70 := Nat.dvd_gcd hmf_dvd hmf_P70
      rw [hc.gcd_eq_one] at h1
      exact hmf_prime.not_dvd_one h1
    · intro hp
      by_contra hnc
      have hd : ¬ (n ∣ P70) := by
        intro hdvd
        rw [P70_eq_prod] at hdvd
        obtain ⟨q, hq, hnq⟩ := prime_dvd_finset_prod hp _ hdvd
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        have hqn : n = q := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hnq
        omega
      exact hnc (hp.coprime_iff_not_dvd.mpr hd)

private def piRangeOpt (a : ℕ) : ℕ → ℕ → Option ℕ
  | 0, acc => some acc
  | k + 1, acc =>
      match isPrime5040Opt a with
      | none => none
      | some b => piRangeOpt (a + 1) k (if b then acc + 1 else acc)

private lemma piRangeOpt_spec :
    ∀ k a acc res, a + k ≤ 5041 → piRangeOpt a k acc = some res →
      res = acc + ((Finset.Ico a (a + k)).filter Nat.Prime).card
  | 0, a, acc, res, _, h => by
      simp only [piRangeOpt, Option.some.injEq] at h
      subst h
      simp
  | k + 1, a, acc, res, hle, h => by
      simp only [piRangeOpt] at h
      cases ho : isPrime5040Opt a with
      | none => rw [ho] at h; cases h
      | some b =>
          rw [ho] at h
          have hb : b = true ↔ a.Prime := isPrime5040Opt_spec (by omega) ho
          have ih := piRangeOpt_spec k (a + 1) (if b then acc + 1 else acc) res (by omega) h
          have hIco : Finset.Ico a (a + (k + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + k)) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          have hnotmem : a ∉ Finset.Ico (a + 1) (a + 1 + k) := by
            simp only [Finset.mem_Ico]
            omega
          rw [hIco, Finset.filter_insert]
          split_ifs with hp
          · have hbt : b = true := hb.mpr hp
            rw [hbt] at ih
            simp only [ite_true] at ih
            have hnm : a ∉ (Finset.Ico (a + 1) (a + 1 + k)).filter Nat.Prime := by
              simp [hnotmem]
            rw [Finset.card_insert_of_notMem hnm]
            omega
          · have hbf : b = false := by
              cases b
              · rfl
              · exact False.elim (hp (hb.mp rfl))
            rw [hbf] at ih
            simp only [Bool.false_eq_true, ite_false] at ih
            omega

private lemma monotoneOn_id_div_log :
    MonotoneOn (fun x : ℝ => x / Real.log x) (Set.Ici (3 : ℝ)) := by
  have hexp3 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  refine monotoneOn_of_deriv_nonneg (convex_Ici (3 : ℝ)) ?_ ?_ ?_
  · intro x hx
    have hx3 : (3 : ℝ) ≤ x := hx
    have hlog_pos : 0 < Real.log x := by
      have : (1 : ℝ) < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp3 hx3)
      linarith
    exact (continuousAt_id.div (Real.continuousAt_log (by linarith)) hlog_pos.ne').continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hlog_pos : 0 < Real.log x := by
      have : (1 : ℝ) < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_trans hexp3 hx)
      linarith
    exact (differentiableAt_id.div (Real.differentiableAt_log (by linarith)) hlog_pos.ne').differentiableWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hxpos : (0 : ℝ) < x := by linarith
    have hlog1 : (1 : ℝ) < Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans hexp3 hx)
    have hderiv : HasDerivAt (fun t : ℝ => t / Real.log t)
        ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x :=
      (hasDerivAt_id x).div (Real.hasDerivAt_log hxpos.ne') (by linarith)
    rw [hderiv.deriv, mul_inv_cancel₀ hxpos.ne', one_mul]
    exact div_nonneg (by linarith) (sq_nonneg _)

private lemma bounds_on_interval {a b la lb : ℕ}
    (ha17 : 17 ≤ a) (hab : a ≤ b)
    (hla : checkLogLe a la = true) (hlb : checkLogGe b lb = true)
    (hlo : b * 1000 < Nat.primeCounting a * lb)
    (hhi : Nat.primeCounting b * 100000 * la < 125506 * a * 1000) :
    ∀ N : ℕ, a ≤ N → N ≤ b →
      (N : ℝ) / Real.log (N : ℝ) < (Nat.primeCounting N : ℝ) ∧
      (Nat.primeCounting N : ℝ) <
        ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro N haN hNb
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog_a_le : Real.log (a : ℝ) ≤ (la : ℝ) / 1000 :=
    log_le_of_checkLogLe (by omega) hla
  have hlog_b_ge : (lb : ℝ) / 1000 ≤ Real.log (b : ℝ) :=
    log_ge_of_checkLogGe (by omega) hlb
  have hlog_a_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hla_pos : (0 : ℝ) < (la : ℝ) := by linarith
  have hlb_pos : (0 : ℝ) < (lb : ℝ) := by
    have h1 : (0 : ℕ) < Nat.primeCounting a * lb := lt_of_le_of_lt (Nat.zero_le _) hlo
    exact_mod_cast Nat.pos_of_mul_pos_left h1
  have hmono1 : (N : ℝ) / Real.log (N : ℝ) ≤ (b : ℝ) / Real.log (b : ℝ) :=
    monotoneOn_id_div_log (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ N)))
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ b))) (by exact_mod_cast hNb)
  have hmono2 : (a : ℝ) / Real.log (a : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) :=
    monotoneOn_id_div_log (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ a)))
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ N))) (by exact_mod_cast haN)
  have hpi_lo : (Nat.primeCounting a : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting haN
  have hpi_hi : (Nat.primeCounting N : ℝ) ≤ (Nat.primeCounting b : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting hNb
  constructor
  · have hb_div : (b : ℝ) / Real.log (b : ℝ) ≤ (b : ℝ) / ((lb : ℝ) / 1000) :=
      div_le_div_of_nonneg_left hb_pos.le (by positivity) hlog_b_ge
    have hloR : (b : ℝ) * 1000 < (Nat.primeCounting a : ℝ) * (lb : ℝ) := by exact_mod_cast hlo
    have hlt : (b : ℝ) / ((lb : ℝ) / 1000) < (Nat.primeCounting a : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · have ha_div : (a : ℝ) / ((la : ℝ) / 1000) ≤ (a : ℝ) / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left ha_pos.le hlog_a_pos hlog_a_le
    have hhiR : (Nat.primeCounting b : ℝ) * 100000 * (la : ℝ) <
        125506 * (a : ℝ) * 1000 := by exact_mod_cast hhi
    have hlt : (Nat.primeCounting b : ℝ) <
        ((125506 : ℝ) / 100000) * ((a : ℝ) / ((la : ℝ) / 1000)) := by
      have h1 : ((125506 : ℝ) / 100000) * ((a : ℝ) / ((la : ℝ) / 1000)) =
          (125506 * (a : ℝ) * 1000) / (100000 * (la : ℝ)) := by
        field_simp
      rw [h1, lt_div_iff₀ (by positivity)]
      linarith
    have hscale : ((125506 : ℝ) / 100000) * ((a : ℝ) / ((la : ℝ) / 1000)) ≤
        ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (ha_div.trans hmono2) (by norm_num)
    linarith

private def checkChain (cur acc : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (cur, acc)
  | (a, b, la, lb) :: rest =>
      if cur == a && a ≤ b && b ≤ 5000 && 17 ≤ a then
        match piRangeOpt cur 1 acc with
        | none => none
        | some pa =>
            match piRangeOpt (a + 1) (b - a) pa with
            | none => none
            | some pb =>
                if checkLogLe a la && checkLogGe b lb &&
                    decide (b * 1000 < pa * lb) &&
                    decide (pb * 100000 * la < 125506 * a * 1000) then
                  checkChain (b + 1) pb rest
                else none
      else none

private lemma pi_eq_of_Ico (k : ℕ) (hk : 2 ≤ k) :
    ((Finset.Ico 2 k).filter Nat.Prime).card = Nat.primeCounting (k - 1) := by
  rw [← card_filter_Icc_prime_eq_primeCounting inferInstance (k - 1)]
  have hset : Finset.Ico 2 k = Finset.Icc 2 (k - 1) := by
    ext p
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hset]

private lemma pi_eq_of_Ico_succ (k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Ico 2 (k + 1)).filter Nat.Prime).card = Nat.primeCounting k := by
  simpa [Nat.add_sub_cancel] using pi_eq_of_Ico (k + 1) (by omega)

private lemma checkChain_spec :
    ∀ (ivs : List (ℕ × ℕ × ℕ × ℕ)) (cur acc endCur endAcc : ℕ),
      2 ≤ cur →
      acc = Nat.primeCounting (cur - 1) →
      checkChain cur acc ivs = some (endCur, endAcc) →
      cur ≤ endCur ∧ endAcc = Nat.primeCounting (endCur - 1) ∧
        ∀ N : ℕ, cur ≤ N → N < endCur →
          (N : ℝ) / Real.log (N : ℝ) < (Nat.primeCounting N : ℝ) ∧
          (Nat.primeCounting N : ℝ) <
            ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ))
  | [], cur, acc, endCur, endAcc, _, hacc, h => by
      simp only [checkChain, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, hacc, fun N h1 h2 => absurd h1 (not_le.mpr h2)⟩
  | (a, b, la, lb) :: rest, cur, acc, endCur, endAcc, hcur2, hacc, h => by
      simp only [checkChain] at h
      split_ifs at h with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hca, hab⟩, hb5000⟩, ha17⟩
      subst hca
      cases hpa : piRangeOpt cur 1 acc with
      | none => rw [hpa] at h; dsimp only at h; cases h
      | some pa =>
          rw [hpa] at h
          dsimp only at h
          cases hpb : piRangeOpt (cur + 1) (b - cur) pa with
          | none => rw [hpb] at h; dsimp only at h; cases h
          | some pb =>
              rw [hpb] at h
              dsimp only at h
              split_ifs at h with hchk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
              rcases hchk with ⟨⟨⟨hla, hlb⟩, hlo⟩, hhi⟩
              have hpa_val : pa = Nat.primeCounting cur := by
                have h1 := piRangeOpt_spec 1 cur acc pa (by omega) hpa
                rw [h1, hacc, ← pi_eq_of_Ico cur hcur2, ← pi_eq_of_Ico_succ cur (by omega)]
                have hun : Finset.Ico 2 (cur + 1) = Finset.Ico 2 cur ∪ Finset.Ico cur (cur + 1) := by
                  ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
                have hdisj : Disjoint ((Finset.Ico 2 cur).filter Nat.Prime)
                    ((Finset.Ico cur (cur + 1)).filter Nat.Prime) := by
                  rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
                  omega
                rw [hun, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
              have hpb_val : pb = Nat.primeCounting b := by
                have h1 := piRangeOpt_spec (b - cur) (cur + 1) pa pb (by omega) hpb
                have hsub : cur + 1 + (b - cur) = b + 1 := by omega
                rw [hsub] at h1
                rw [h1, hpa_val, ← pi_eq_of_Ico_succ cur (by omega),
                  ← pi_eq_of_Ico_succ b (by omega)]
                have hun : Finset.Ico 2 (b + 1) =
                    Finset.Ico 2 (cur + 1) ∪ Finset.Ico (cur + 1) (b + 1) := by
                  ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
                have hdisj : Disjoint ((Finset.Ico 2 (cur + 1)).filter Nat.Prime)
                    ((Finset.Ico (cur + 1) (b + 1)).filter Nat.Prime) := by
                  rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
                  omega
                rw [hun, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
              have hih := checkChain_spec rest (b + 1) pb endCur endAcc (by omega)
                (by simpa [Nat.add_sub_cancel] using hpb_val) h
              refine ⟨by omega, hih.2.1, fun N hN1 hN2 => ?_⟩
              by_cases hNb : N ≤ b
              · rw [hpa_val] at hlo
                rw [hpb_val] at hhi
                exact bounds_on_interval ha17 hab hla hlb hlo hhi N hN1 hNb
              · exact hih.2.2 N (by omega) hN2

private def ivs1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 18, 2834, 2890), (19, 22, 2945, 3091), (23, 28, 3136, 3332),
   (29, 30, 3368, 3401), (31, 36, 3434, 3583), (37, 40, 3611, 3688),
   (41, 42, 3714, 3737), (43, 46, 3762, 3828), (47, 52, 3851, 3950),
   (53, 58, 3971, 4060), (59, 66, 4078, 4189), (67, 70, 4205, 4248),
   (71, 72, 4263, 4276), (73, 78, 4291, 4356), (79, 82, 4370, 4406),
   (83, 88, 4419, 4477), (89, 96, 4489, 4564), (97, 102, 4575, 4624),
   (103, 106, 4635, 4663), (107, 108, 4673, 4682), (109, 112, 4692, 4718)]

private def ivs2a : List (ℕ × ℕ × ℕ × ℕ) :=
  [(114, 126, 4737, 4836), (127, 136, 4845, 4912), (137, 148, 4921, 4996),
   (149, 162, 5004, 5087), (163, 178, 5094, 5181), (179, 192, 5188, 5257),
   (193, 210, 5263, 5347), (211, 228, 5352, 5429), (229, 240, 5434, 5480),
   (241, 262, 5485, 5568), (263, 280, 5573, 5634), (281, 306, 5639, 5723),
   (307, 336, 5727, 5816), (337, 366, 5821, 5902), (367, 396, 5906, 5981)]

private def ivs2b : List (ℕ × ℕ × ℕ × ℕ) :=
  [(397, 432, 5985, 6068), (433, 462, 6071, 6135), (463, 498, 6138, 6210),
   (499, 546, 6213, 6302), (547, 598, 6305, 6393), (599, 646, 6396, 6470),
   (647, 700, 6473, 6551), (701, 760, 6553, 6633), (761, 826, 6635, 6716),
   (827, 906, 6718, 6808), (907, 996, 6811, 6903), (997, 1090, 6906, 6993),
   (1091, 1192, 6996, 7083), (1193, 1300, 7085, 7170), (1301, 1438, 7171, 7270)]

private def ivs2c : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1439, 1578, 7272, 7363), (1579, 1729, 7365, 7455), (1730, 1880, 7456, 7538),
   (1881, 2031, 7540, 7616), (2032, 2182, 7617, 7687), (2183, 2333, 7689, 7754),
   (2334, 2484, 7756, 7817), (2485, 2635, 7819, 7876), (2636, 2786, 7878, 7932),
   (2787, 2937, 7934, 7984), (2938, 3088, 7987, 8035), (3089, 3239, 8036, 8082),
   (3240, 3390, 8084, 8128), (3391, 3541, 8129, 8172), (3542, 3692, 8173, 8213)]

private def ivs2d : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3693, 3843, 8215, 8253), (3844, 3994, 8255, 8292), (3995, 4145, 8293, 8329),
   (4146, 4296, 8330, 8365), (4297, 4447, 8366, 8399), (4448, 4598, 8401, 8433),
   (4599, 4749, 8434, 8465), (4750, 4900, 8466, 8496), (4901, 5000, 8498, 8517)]

private lemma primeCounting_16 : Nat.primeCounting 16 = 6 := by decide

private lemma checkChain_ivs1 : checkChain 17 6 ivs1 = some (113, 29) := by decide

private lemma primeCounting_113_eq : Nat.primeCounting 113 = 30 := by
  have h1 := (checkChain_spec ivs1 17 6 113 29 (by norm_num) primeCounting_16.symm
    checkChain_ivs1).2.1
  have hstep : piRangeOpt 113 1 29 = some 30 := by decide
  have h2 := piRangeOpt_spec 1 113 29 30 (by norm_num) hstep
  have h114 : (113 : ℕ) + 1 = 114 := rfl
  rw [h114, h1, ← pi_eq_of_Ico 113 (by norm_num)] at h2
  rw [← pi_eq_of_Ico 114 (by norm_num)]
  have hun : Finset.Ico 2 114 = Finset.Ico 2 113 ∪ Finset.Ico 113 114 := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.Ico 2 113).filter Nat.Prime)
      ((Finset.Ico 113 114).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hun, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  omega

private lemma checkChain_ivs2a : checkChain 114 30 ivs2a = some (397, 77) := by decide

private lemma checkChain_ivs2b : checkChain 397 77 ivs2b = some (1439, 227) := by decide

private lemma checkChain_ivs2c : checkChain 1439 227 ivs2c = some (3693, 515) := by decide

private lemma checkChain_ivs2d : checkChain 3693 515 ivs2d = some (5001, 669) := by decide

private lemma primeCounting_396_eq : Nat.primeCounting 396 = 77 := by
  have h := (checkChain_spec ivs2a 114 30 397 77 (by norm_num)
    (by simpa using primeCounting_113_eq.symm) checkChain_ivs2a).2.1
  simpa using h.symm

private lemma primeCounting_1438_eq : Nat.primeCounting 1438 = 227 := by
  have h := (checkChain_spec ivs2b 397 77 1439 227 (by norm_num)
    (by simpa using primeCounting_396_eq.symm) checkChain_ivs2b).2.1
  simpa using h.symm

private lemma primeCounting_3692_eq : Nat.primeCounting 3692 = 515 := by
  have h := (checkChain_spec ivs2c 1439 227 3693 515 (by norm_num)
    (by simpa using primeCounting_1438_eq.symm) checkChain_ivs2c).2.1
  simpa using h.symm

private lemma primeCounting_5000_eq : Nat.primeCounting 5000 = 669 := by
  have h := (checkChain_spec ivs2d 3693 515 5001 669 (by norm_num)
    (by simpa using primeCounting_3692_eq.symm) checkChain_ivs2d).2.1
  simpa using h.symm

private lemma bounds_at_113 :
    (113 : ℝ) / Real.log (113 : ℝ) < (Nat.primeCounting 113 : ℝ) ∧
    (Nat.primeCounting 113 : ℝ) <
      ((125506 : ℝ) / 100000) * ((113 : ℝ) / Real.log (113 : ℝ)) := by
  rw [primeCounting_113_eq]
  have hlog_pos : 0 < Real.log (113 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · have h4 : (4 : ℝ) < Real.log (113 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := by gcongr
        _ < 113 := by norm_num
    rw [div_lt_iff₀ hlog_pos]
    push_cast
    linarith
  · have hlog_lt : Real.log (113 : ℝ) < (472739 : ℝ) / 100000 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (27182818283 : ℝ) / 10000000000 ≤ Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      have he4 : ((27182818283 : ℝ) / 10000000000) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) he1 4
      have hf := Real.sum_le_exp_of_nonneg (x := (72739 : ℝ) / 100000) (by positivity) 8
      have hsplit : Real.exp ((472739 : ℝ) / 100000) =
          (Real.exp 1) ^ 4 * Real.exp ((72739 : ℝ) / 100000) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        norm_num
      rw [hsplit]
      have hnum : (113 : ℝ) < ((27182818283 : ℝ) / 10000000000) ^ 4 *
          (∑ i ∈ Finset.range 8, ((72739 : ℝ) / 100000) ^ i / (i.factorial : ℝ)) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      have hmul : ((27182818283 : ℝ) / 10000000000) ^ 4 *
          (∑ i ∈ Finset.range 8, ((72739 : ℝ) / 100000) ^ i / (i.factorial : ℝ)) ≤
          (Real.exp 1) ^ 4 * Real.exp ((72739 : ℝ) / 100000) :=
        mul_le_mul he4 hf (by positivity) (by positivity)
      linarith
    push_cast
    have hmul_div : ((125506 : ℝ) / 100000) * ((113 : ℝ) / Real.log (113 : ℝ)) =
        ((125506 : ℝ) * 113 / 100000) / Real.log (113 : ℝ) := by ring
    rw [hmul_div, lt_div_iff₀ hlog_pos]
    nlinarith

private lemma bounds_small {N : ℕ} (h17 : 17 ≤ N) (h5000 : N ≤ 5000) :
    (N : ℝ) / Real.log (N : ℝ) < (Nat.primeCounting N : ℝ) ∧
    (Nat.primeCounting N : ℝ) <
      ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ)) := by
  by_cases h1 : N < 113
  · exact (checkChain_spec ivs1 17 6 113 29 (by norm_num)
      primeCounting_16.symm checkChain_ivs1).2.2 N h17 h1
  · by_cases h2 : N = 113
    · subst h2
      exact bounds_at_113
    · by_cases h3 : N < 397
      · exact (checkChain_spec ivs2a 114 30 397 77 (by norm_num)
          (by simpa using primeCounting_113_eq.symm) checkChain_ivs2a).2.2 N (by omega) h3
      · by_cases h4 : N < 1439
        · exact (checkChain_spec ivs2b 397 77 1439 227 (by norm_num)
            (by simpa using primeCounting_396_eq.symm) checkChain_ivs2b).2.2 N (by omega) h4
        · by_cases h5 : N < 3693
          · exact (checkChain_spec ivs2c 1439 227 3693 515 (by norm_num)
              (by simpa using primeCounting_1438_eq.symm) checkChain_ivs2c).2.2 N (by omega) h5
          · exact (checkChain_spec ivs2d 3693 515 5001 669 (by norm_num)
              (by simpa using primeCounting_3692_eq.symm) checkChain_ivs2d).2.2 N
              (by omega) (by omega)

/-! ### Section 4: RH Chebyshev bounds from RhSchoenfeldPsi -/

private lemma rh_to_halfPlane (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hz
  have hnottriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have heq := hRH s hz hnottriv hs1
  linarith

private lemma psi_error_25 (hRH : RiemannHypothesis) {x : ℝ} (hx : (73.2 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * Real.log x ^ 2 / 25 := by
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi (rh_to_halfPlane hRH) x hx
  have hrng : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have hpsi_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
    rw [hrng]; rfl
  rw [hpsi_eq] at hsch
  have h8pi : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d4]
  have hnum_nn : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  exact hsch.trans (div_le_div_of_nonneg_left hnum_nn (by norm_num) h8pi)

private def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmRec n) (n + 1)

private lemma lcmRec_eq_lcmUpto : ∀ n : ℕ, lcmRec n = Nat.lcmUpto n
  | 0 => by simp [lcmRec, Nat.lcmUpto]
  | n + 1 => by
      rw [lcmRec, lcmRec_eq_lcmUpto n, Nat.lcmUpto, Nat.lcmUpto]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.lcm_insert, id_eq, Nat.lcm_comm]
      rfl

private lemma lcmRec_le_three_pow :
    ∀ n ∈ Finset.range 74, lcmRec n ≤ 3 ^ n := by
  decide

private lemma log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (22 / 10 : ℝ) * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set y : ℝ := x ^ ((1 : ℝ) / 4)
  have hypos : 0 < y := Real.rpow_pos_of_pos hxpos _
  have hlog_y : Real.log y = Real.log x / 4 := by
    rw [Real.log_rpow hxpos]
    ring
  have hineq := Real.log_le_sub_one_of_pos (div_pos hypos (Real.exp_pos 1))
  rw [Real.log_div hypos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hineq
  have hlog_le : Real.log x ≤ (4 / Real.exp 1) * y := by
    have h1 : Real.log x / 4 ≤ y / Real.exp 1 := by linarith
    have h2 : Real.log x ≤ 4 * (y / Real.exp 1) := by linarith
    linarith [show (4 / Real.exp 1) * y = 4 * (y / Real.exp 1) by ring]
  have hsq : Real.log x ^ 2 ≤ ((4 / Real.exp 1) * y) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  have hy2 : y ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have hcoeff : (4 / Real.exp 1) ^ 2 ≤ (22 / 10 : ℝ) := by
    have he : (2718 : ℝ) / 1000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hd : 4 / Real.exp 1 ≤ 4 / ((2718 : ℝ) / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) he
    have hdp : (4 / Real.exp 1) ^ 2 ≤ (4 / ((2718 : ℝ) / 1000)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    linarith [show (4 / ((2718 : ℝ) / 1000)) ^ 2 ≤ (22 / 10 : ℝ) by norm_num]
  calc Real.log x ^ 2 ≤ ((4 / Real.exp 1) * y) ^ 2 := hsq
    _ = (4 / Real.exp 1) ^ 2 * Real.sqrt x := by rw [mul_pow, hy2]
    _ ≤ (22 / 10 : ℝ) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg x)

private lemma psi_le_11_div_10 (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (11 / 10 : ℝ) * x := by
  by_cases h74 : x < 74
  · have hfl_lt : ⌊x⌋₊ < 74 := (Nat.floor_lt hx).mpr h74
    have hlcm : Nat.lcmUpto ⌊x⌋₊ ≤ 3 ^ ⌊x⌋₊ := by
      rw [← lcmRec_eq_lcmUpto]
      exact lcmRec_le_three_pow ⌊x⌋₊ (Finset.mem_range.mpr hfl_lt)
    have hlog3 : Real.log 3 ≤ (11 / 10 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
      have hnum : (3 : ℝ) ≤ ∑ i ∈ Finset.range 6, ((11 / 10 : ℝ) ^ i / (i.factorial : ℝ)) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      linarith
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
    have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto ⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos ⌊x⌋₊
    have hle1 : Real.log (Nat.lcmUpto ⌊x⌋₊ : ℝ) ≤ Real.log ((3 : ℝ) ^ ⌊x⌋₊) :=
      Real.log_le_log hlcm_pos (by exact_mod_cast hlcm)
    rw [Real.log_pow] at hle1
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    nlinarith
  · have hx74 : (74 : ℝ) ≤ x := not_lt.mp h74
    have herr := (abs_le.mp (psi_error_25 hRH (x := x) (by linarith))).2
    have hlogsq := log_sq_le_sqrt (by linarith : (1 : ℝ) ≤ x)
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hbound : Real.sqrt x * Real.log x ^ 2 / 25 ≤ (1 / 10 : ℝ) * x := by
      have h1 : Real.sqrt x * Real.log x ^ 2 ≤ Real.sqrt x * ((22 / 10 : ℝ) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg x)
      have h2 : Real.sqrt x * ((22 / 10 : ℝ) * Real.sqrt x) = (22 / 10 : ℝ) * x := by
        nlinarith
      linarith
    linarith

private lemma psi_sub_theta_le_tight (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      (11 / 10 : ℝ) * (x ^ (2 : ℝ)⁻¹ + x ^ (3 : ℝ)⁻¹ + x ^ (5 : ℝ)⁻¹) := by
  have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := psi_le_11_div_10 hRH (Real.rpow_nonneg hx (2 : ℝ)⁻¹)
  have h3 := psi_le_11_div_10 hRH (Real.rpow_nonneg hx (3 : ℝ)⁻¹)
  have h5 := psi_le_11_div_10 hRH (Real.rpow_nonneg hx (5 : ℝ)⁻¹)
  linarith

/-! ### Section 5: Universal antitone lemma and analytic bounds for N ≥ 5000 -/

private lemma antitoneOn_log_pow_div_rpow (k : ℕ) {α a : ℝ}
    (ha1 : 1 < a) (hk : (k : ℝ) ≤ α * Real.log a) :
    AntitoneOn (fun t : ℝ => Real.log t ^ k / t ^ α) (Set.Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a) ?_ ?_ ?_
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha1 ht
    have htpos : 0 < t := by linarith
    exact ((Real.continuousAt_log htpos.ne').pow k |>.div
      (continuousAt_id.rpow_const (Or.inl htpos.ne'))
      (Real.rpow_pos_of_pos htpos α).ne').continuousWithinAt
  · intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have htpos : 0 < t := by linarith
    exact (((Real.differentiableAt_log htpos.ne').pow k).div
      (differentiableAt_id.rpow_const (Or.inl htpos.ne'))
      (Real.rpow_pos_of_pos htpos α).ne').differentiableWithinAt
  · intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hta : a < t := ht
    have ht1 : 1 < t := lt_trans ha1 hta
    have htpos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hlog_ge : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) hta.le
    have hd1 : HasDerivAt (fun s : ℝ => Real.log s ^ k)
        ((k : ℝ) * Real.log t ^ (k - 1) * t⁻¹) t :=
      (hasDerivAt_pow k (Real.log t)).comp t (Real.hasDerivAt_log htpos.ne')
    have hd2 : HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (Or.inl htpos.ne') (p := α)
    have hdiv : HasDerivAt (fun s : ℝ => Real.log s ^ k / s ^ α)
        (((k : ℝ) * Real.log t ^ (k - 1) * t⁻¹ * t ^ α -
            Real.log t ^ k * (α * t ^ (α - 1))) / (t ^ α) ^ 2) t :=
      hd1.div hd2 (Real.rpow_pos_of_pos htpos α).ne'
    rw [hdiv.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hrpow : t ^ (α - 1) = t ^ α * t⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add htpos, Real.rpow_neg_one]
    rw [hrpow]
    cases k with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_sub]
        have hα_nn : 0 ≤ α := by
          have ha_log_pos : 0 < Real.log a := Real.log_pos ha1
          nlinarith
        have : 0 ≤ α * (t ^ α * t⁻¹) := by positivity
        linarith
    | succ m =>
        simp only [Nat.add_sub_cancel]
        have hpow_split : Real.log t ^ (m + 1) = Real.log t ^ m * Real.log t := pow_succ _ _
        rw [hpow_split]
        have hfac :
            ((m + 1 : ℕ) : ℝ) * Real.log t ^ m * t⁻¹ * t ^ α -
              Real.log t ^ m * Real.log t * (α * (t ^ α * t⁻¹)) =
            Real.log t ^ m * t ^ α * t⁻¹ * (((m + 1 : ℕ) : ℝ) - α * Real.log t) := by
          ring
        rw [hfac]
        have hα_nn : 0 ≤ α := by
          have ha_log_pos : 0 < Real.log a := Real.log_pos ha1
          have hmpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        have hneg : ((m + 1 : ℕ) : ℝ) - α * Real.log t ≤ 0 := by
          have : α * Real.log a ≤ α * Real.log t :=
            mul_le_mul_of_nonneg_left hlog_ge hα_nn
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg

private lemma rpow_5000_bounds :
    (70 : ℝ) ≤ Real.sqrt 5000 ∧ Real.sqrt 5000 ≤ 71 ∧
    (5000 : ℝ) ^ (3 : ℝ)⁻¹ ≤ 18 ∧ (5000 : ℝ) ^ (5 : ℝ)⁻¹ ≤ 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num
  · have h : ((5000 : ℝ) ^ (3 : ℝ)⁻¹) ^ (3 : ℕ) ≤ (18 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) h
  · have h : ((5000 : ℝ) ^ (5 : ℝ)⁻¹) ^ (5 : ℕ) ≤ (6 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num) h

private lemma theta_linear_bounds (hRH : RiemannHypothesis) {t : ℝ} (ht : 5000 ≤ t) :
    (937 / 1000 : ℝ) * t ≤ Chebyshev.theta t ∧
    Chebyshev.theta t ≤ (1042 / 1000 : ℝ) * t := by
  have htpos : 0 < t := by linarith
  have hlog5 := log_5000_bounds
  have hr5 := rpow_5000_bounds
  have hanti_pe : AntitoneOn (fun s : ℝ => Real.log s ^ 2 / s ^ ((1 : ℝ) / 2)) (Set.Ici 5000) :=
    antitoneOn_log_pow_div_rpow 2 (by norm_num) (by linarith [hlog5.1])
  have hpe_div : Real.log t ^ 2 / Real.sqrt t ≤ Real.log 5000 ^ 2 / Real.sqrt 5000 := by
    simpa [Real.sqrt_eq_rpow] using hanti_pe (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) ht ht
  have hpe5 : Real.log 5000 ^ 2 / Real.sqrt 5000 ≤ (852 / 100 : ℝ) ^ 2 / 70 := by
    have hsq : Real.log 5000 ^ 2 ≤ (852 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 2
    exact div_le_div₀ (by positivity) hsq (by norm_num) hr5.1
  have hpe_t : Real.sqrt t * Real.log t ^ 2 / 25 ≤ (42 / 1000 : ℝ) * t := by
    have heq : Real.sqrt t * Real.log t ^ 2 = t * (Real.log t ^ 2 / Real.sqrt t) := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      field_simp [hne]
      nlinarith
    rw [heq]
    have hnum : (852 / 100 : ℝ) ^ 2 / 70 / 25 ≤ (42 / 1000 : ℝ) := by norm_num
    nlinarith
  have hdiff_t :
      (11 / 10 : ℝ) * (t ^ (2 : ℝ)⁻¹ + t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹) ≤ (21 / 1000 : ℝ) * t := by
    have h1 : t ^ (2 : ℝ)⁻¹ / t ≤ (5000 : ℝ) ^ (2 : ℝ)⁻¹ / 5000 := by
      have heq1 : ∀ s : ℝ, 0 < s → s ^ (2 : ℝ)⁻¹ / s = (s ^ ((1 : ℝ) / 2))⁻¹ := fun s hs => by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs,
          show (2 : ℝ)⁻¹ + (-1 : ℝ) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hs.le]
      rw [heq1 t htpos, heq1 5000 (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) ht (by norm_num))
    have h2 : t ^ (3 : ℝ)⁻¹ / t ≤ (5000 : ℝ) ^ (3 : ℝ)⁻¹ / 5000 := by
      have heq2 : ∀ s : ℝ, 0 < s → s ^ (3 : ℝ)⁻¹ / s = (s ^ ((2 : ℝ) / 3))⁻¹ := fun s hs => by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs,
          show (3 : ℝ)⁻¹ + (-1 : ℝ) = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hs.le]
      rw [heq2 t htpos, heq2 5000 (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) ht (by norm_num))
    have h3 : t ^ (5 : ℝ)⁻¹ / t ≤ (5000 : ℝ) ^ (5 : ℝ)⁻¹ / 5000 := by
      have heq3 : ∀ s : ℝ, 0 < s → s ^ (5 : ℝ)⁻¹ / s = (s ^ ((4 : ℝ) / 5))⁻¹ := fun s hs => by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs,
          show (5 : ℝ)⁻¹ + (-1 : ℝ) = -((4 : ℝ) / 5) by norm_num, Real.rpow_neg hs.le]
      rw [heq3 t htpos, heq3 5000 (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) ht (by norm_num))
    have h5_2 : (5000 : ℝ) ^ (2 : ℝ)⁻¹ ≤ 71 := by
      simpa [Real.sqrt_eq_rpow] using hr5.2.1
    have hsum_div : (t ^ (2 : ℝ)⁻¹ + t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹) / t ≤
        (71 + 18 + 6 : ℝ) / 5000 := by
      rw [add_div, add_div]
      have h1' : (5000 : ℝ) ^ (2 : ℝ)⁻¹ / 5000 ≤ 71 / 5000 := by linarith
      have h2' : (5000 : ℝ) ^ (3 : ℝ)⁻¹ / 5000 ≤ 18 / 5000 := by linarith [hr5.2.2.1]
      have h3' : (5000 : ℝ) ^ (5 : ℝ)⁻¹ / 5000 ≤ 6 / 5000 := by linarith [hr5.2.2.2]
      linarith
    have hsum_le : t ^ (2 : ℝ)⁻¹ + t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹ ≤
        ((71 + 18 + 6 : ℝ) / 5000) * t := (div_le_iff₀ htpos).mp hsum_div
    nlinarith
  have hpsi := abs_le.mp (psi_error_25 hRH (x := t) (by linarith))
  have hdiff := psi_sub_theta_le_tight hRH htpos.le
  have hth_le_psi := Chebyshev.theta_le_psi t
  constructor <;> linarith

private noncomputable def F_lo (t : ℝ) : ℝ :=
  t / Real.log t ^ 2 + 2 * t / Real.log t ^ 3

private noncomputable def F_hi (t : ℝ) : ℝ :=
  t / Real.log t ^ 2 + 2 * t / Real.log t ^ 3 + 12 * t / Real.log t ^ 4

private lemma hasDerivAt_t_div_log_pow {t : ℝ} (ht : 1 < t) (m : ℕ) :
    HasDerivAt (fun s : ℝ => s / Real.log s ^ m)
      (1 / Real.log t ^ m - (m : ℝ) / Real.log t ^ (m + 1)) t := by
  have htpos : 0 < t := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hpow : Real.log t ^ m ≠ 0 := pow_ne_zero m hlog
  have hd : HasDerivAt (fun s : ℝ => Real.log s ^ m)
      ((m : ℝ) * Real.log t ^ (m - 1) * t⁻¹) t :=
    (hasDerivAt_pow m (Real.log t)).comp t (Real.hasDerivAt_log htpos.ne')
  have hdiv : HasDerivAt (fun s : ℝ => s / Real.log s ^ m)
      ((1 * Real.log t ^ m - t * ((m : ℝ) * Real.log t ^ (m - 1) * t⁻¹)) /
        (Real.log t ^ m) ^ 2) t :=
    (hasDerivAt_id t).div hd hpow
  convert hdiv using 1
  cases m with
  | zero => simp
  | succ k =>
      simp only [Nat.add_sub_cancel]
      field_simp [htpos.ne', hlog]
      ring

private lemma integral_one_div_log_sq_bounds {x : ℝ} (hx : 5000 ≤ x) :
    F_lo x - F_lo 5000 ≤ ∫ t in (5000 : ℝ)..x, 1 / Real.log t ^ 2 ∧
    ∫ t in (5000 : ℝ)..x, 1 / Real.log t ^ 2 ≤ F_hi x - F_hi 5000 := by
  have hlog5 := log_5000_bounds.1
  have hint_main : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 5000 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  constructor
  · have hd_lo : ∀ t ∈ Set.uIcc (5000 : ℝ) x,
        HasDerivAt F_lo (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have h2 := hasDerivAt_t_div_log_pow ht1 2
      have h3 := (hasDerivAt_t_div_log_pow ht1 3).const_mul (2 : ℝ)
      have hsum : HasDerivAt (fun s : ℝ => s / Real.log s ^ 2 + 2 * (s / Real.log s ^ 3))
          ((1 / Real.log t ^ 2 - (2 : ℝ) / Real.log t ^ (2 + 1)) +
            2 * (1 / Real.log t ^ 3 - (3 : ℝ) / Real.log t ^ (3 + 1))) t :=
        h2.add h3
      have hfun : (fun s : ℝ => s / Real.log s ^ 2 + 2 * (s / Real.log s ^ 3)) = F_lo := by
        ext s; unfold F_lo; ring
      rw [hfun] at hsum
      convert hsum using 1
      norm_num
      ring
    have hint_lo : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2 - 6 / Real.log t ^ 4)
        volume 5000 x := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have htpos : 0 < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hc1 : ContinuousAt (fun s : ℝ => (1 : ℝ) / Real.log s ^ 2) t :=
        continuousAt_const.div ((Real.continuousAt_log htpos.ne').pow 2) (pow_ne_zero 2 hlog)
      have hc2 : ContinuousAt (fun s : ℝ => (6 : ℝ) / Real.log s ^ 4) t :=
        continuousAt_const.div ((Real.continuousAt_log htpos.ne').pow 4) (pow_ne_zero 4 hlog)
      exact (hc1.sub hc2).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_lo hint_lo
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hx hint_lo hint_main fun t ht => ?_
    have h4 : 0 ≤ 6 / Real.log t ^ 4 := by positivity
    linarith
  · have hd_hi : ∀ t ∈ Set.uIcc (5000 : ℝ) x,
        HasDerivAt F_hi
          (1 / Real.log t ^ 2 + (6 * Real.log t - 48) / Real.log t ^ 5) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have h2 := hasDerivAt_t_div_log_pow ht1 2
      have h3 := (hasDerivAt_t_div_log_pow ht1 3).const_mul (2 : ℝ)
      have h4 := (hasDerivAt_t_div_log_pow ht1 4).const_mul (12 : ℝ)
      have hsum : HasDerivAt
          (fun s : ℝ => s / Real.log s ^ 2 + 2 * (s / Real.log s ^ 3) +
            12 * (s / Real.log s ^ 4))
          (((1 / Real.log t ^ 2 - (2 : ℝ) / Real.log t ^ (2 + 1)) +
            2 * (1 / Real.log t ^ 3 - (3 : ℝ) / Real.log t ^ (3 + 1))) +
            12 * (1 / Real.log t ^ 4 - (4 : ℝ) / Real.log t ^ (4 + 1))) t :=
        (h2.add h3).add h4
      have hfun : (fun s : ℝ => s / Real.log s ^ 2 + 2 * (s / Real.log s ^ 3) +
          12 * (s / Real.log s ^ 4)) = F_hi := by
        ext s; unfold F_hi; ring
      rw [hfun] at hsum
      convert hsum using 1
      field_simp [hlog]
      ring
    have hint_hi : IntervalIntegrable
        (fun t : ℝ => 1 / Real.log t ^ 2 + (6 * Real.log t - 48) / Real.log t ^ 5)
        volume 5000 x := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have htpos : 0 < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hc1 : ContinuousAt (fun s : ℝ => (1 : ℝ) / Real.log s ^ 2) t :=
        continuousAt_const.div ((Real.continuousAt_log htpos.ne').pow 2) (pow_ne_zero 2 hlog)
      have hc2 : ContinuousAt (fun s : ℝ => (6 * Real.log s - 48) / Real.log s ^ 5) t :=
        ((continuousAt_const.mul (Real.continuousAt_log htpos.ne')).sub continuousAt_const).div
          ((Real.continuousAt_log htpos.ne').pow 5) (pow_ne_zero 5 hlog)
      exact (hc1.add hc2).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_hi hint_hi
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hx hint_main hint_hi fun t ht => ?_
    have hlog_ge : (851 : ℝ) / 100 ≤ Real.log t :=
      hlog5.trans (Real.log_le_log (by norm_num) ht.1)
    have hlog_pos : 0 < Real.log t := by linarith
    have hpos : 0 ≤ (6 * Real.log t - 48) / Real.log t ^ 5 :=
      div_nonneg (by linarith) (pow_nonneg hlog_pos.le 5)
    linarith

private lemma primeCounting_anchored_eq {N : ℕ} (hN : 5000 ≤ N) :
    (Nat.primeCounting N : ℝ) =
      Chebyshev.theta (N : ℝ) / Real.log (N : ℝ) +
        ((669 : ℝ) - Chebyshev.theta (5000 : ℝ) / Real.log (5000 : ℝ)) +
        ∫ t in (5000 : ℝ)..(N : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) := by
  have hN_real : (5000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_eq := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (N : ℝ)) (by linarith)
  have h5_eq := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (5000 : ℝ)) (by norm_num)
  rw [Nat.floor_natCast] at hN_eq
  have hfl5 : ⌊(5000 : ℝ)⌋₊ = 5000 := by
    exact_mod_cast (Nat.floor_natCast 5000)
  rw [hfl5, primeCounting_5000_eq] at h5_eq
  have hint1 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      volume 2 5000 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq 5000).mono_set Set.Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      volume 5000 (N : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hN_real).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq (N : ℝ)).mono_set
        (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  push_cast at h5_eq
  linarith

private lemma integral_theta_bounds (hRH : RiemannHypothesis) {x : ℝ} (hx : 5000 ≤ x) :
    (937 / 1000 : ℝ) * (F_lo x - F_lo 5000) ≤
      ∫ t in (5000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ∧
    ∫ t in (5000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (1042 / 1000 : ℝ) * (F_hi x - F_hi 5000) := by
  have hlog5 := log_5000_bounds.1
  have hint_th : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      volume 5000 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
  have hint_one : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 5000 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  constructor
  · have h1 : ∫ t in (5000 : ℝ)..x, (937 / 1000 : ℝ) * (1 / Real.log t ^ 2) ≤
        ∫ t in (5000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
      refine intervalIntegral.integral_mono_on hx (hint_one.const_mul _) hint_th fun t ht => ?_
      have htpos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t :=
        lt_of_lt_of_le (by linarith) (hlog5.trans (Real.log_le_log (by norm_num) ht.1))
      have hth_t := (theta_linear_bounds hRH ht.1).1
      rw [show (937 / 1000 : ℝ) * (1 / Real.log t ^ 2) =
          ((937 / 1000 : ℝ) * t) / (t * Real.log t ^ 2) by field_simp [htpos.ne', hlogt_pos.ne']]
      exact div_le_div_of_nonneg_right hth_t (by positivity)
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := (integral_one_div_log_sq_bounds hx).1
    nlinarith
  · have h1 : ∫ t in (5000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in (5000 : ℝ)..x, (1042 / 1000 : ℝ) * (1 / Real.log t ^ 2) := by
      refine intervalIntegral.integral_mono_on hx hint_th (hint_one.const_mul _) fun t ht => ?_
      have htpos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t :=
        lt_of_lt_of_le (by linarith) (hlog5.trans (Real.log_le_log (by norm_num) ht.1))
      have hth_t := (theta_linear_bounds hRH ht.1).2
      rw [show (1042 / 1000 : ℝ) * (1 / Real.log t ^ 2) =
          ((1042 / 1000 : ℝ) * t) / (t * Real.log t ^ 2) by field_simp [htpos.ne', hlogt_pos.ne']]
      exact div_le_div_of_nonneg_right hth_t (by positivity)
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := (integral_one_div_log_sq_bounds hx).2
    nlinarith

private lemma bounds_large_lower (hRH : RiemannHypothesis) {N : ℕ} (hN : 5000 ≤ N) :
    (N : ℝ) / Real.log (N : ℝ) < (Nat.primeCounting N : ℝ) := by
  set x : ℝ := (N : ℝ)
  have hx : (5000 : ℝ) ≤ x := by
    change (5000 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hxpos : 0 < x := by linarith
  have hlog5 := log_5000_bounds
  have hr5 := rpow_5000_bounds
  have hlogx_ge : (851 : ℝ) / 100 ≤ Real.log x :=
    hlog5.1.trans (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hanch := primeCounting_anchored_eq hN
  have hth5 := theta_linear_bounds hRH (t := 5000) le_rfl
  have hI_lo := (integral_theta_bounds hRH hx).1
  have hpsi_x := abs_le.mp (psi_error_25 hRH (x := x) (by linarith))
  have hdiff_x := psi_sub_theta_le_tight hRH hxpos.le
  have hC_lo : (567 : ℝ) / 10 ≤ 669 - Chebyshev.theta 5000 / Real.log 5000 := by
    have hdiv : Chebyshev.theta 5000 / Real.log 5000 ≤
        ((1042 / 1000 : ℝ) * 5000) / ((851 : ℝ) / 100) :=
      div_le_div₀ (by positivity) hth5.2 (by norm_num) hlog5.1
    linarith [show ((1042 / 1000 : ℝ) * 5000) / ((851 : ℝ) / 100) ≤ 669 - (567 : ℝ) / 10 by
      norm_num]
  have hFlo5_hi : F_lo 5000 ≤ (853 : ℝ) / 10 := by
    unfold F_lo
    have h1 : (5000 : ℝ) / Real.log 5000 ^ 2 ≤ 5000 / ((851 : ℝ) / 100) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hlog5.1 2)
    have h2 : 2 * (5000 : ℝ) / Real.log 5000 ^ 3 ≤ 2 * 5000 / ((851 : ℝ) / 100) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hlog5.1 3)
    linarith [show 5000 / ((851 : ℝ) / 100) ^ 2 + 2 * 5000 / ((851 : ℝ) / 100) ^ 3 ≤
        (853 : ℝ) / 10 by norm_num]
  have hconst_lo : -(235 : ℝ) / 10 ≤
      (669 - Chebyshev.theta 5000 / Real.log 5000) - (937 / 1000 : ℝ) * F_lo 5000 := by
    nlinarith
  have hFlo_x : (937 / 1000 : ℝ) * (x / Real.log x ^ 2) ≤ (937 / 1000 : ℝ) * F_lo x := by
    unfold F_lo
    have hpos : 0 ≤ 2 * x / Real.log x ^ 3 := by positivity
    linarith
  have hth_x_lo : x / Real.log x -
      (Real.sqrt x * Real.log x ^ 2 / 25 +
        (11 / 10 : ℝ) * (x ^ (2 : ℝ)⁻¹ + x ^ (3 : ℝ)⁻¹ + x ^ (5 : ℝ)⁻¹)) / Real.log x ≤
      Chebyshev.theta x / Real.log x := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
  have hA1 : Real.log x ^ 2 / x ≤ Real.log 5000 ^ 2 / 5000 := by
    have ha := antitoneOn_log_pow_div_rpow 2 (α := 1) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    simpa [Real.rpow_one] using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
  have hA2 : Real.log x ^ 3 / Real.sqrt x ≤ Real.log 5000 ^ 3 / Real.sqrt 5000 := by
    have ha := antitoneOn_log_pow_div_rpow 3 (α := (1 : ℝ) / 2) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    simpa [Real.sqrt_eq_rpow] using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
  have hA3 : Real.log x / Real.sqrt x ≤ Real.log 5000 / Real.sqrt 5000 := by
    have ha := antitoneOn_log_pow_div_rpow 1 (α := (1 : ℝ) / 2) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    simpa [Real.sqrt_eq_rpow] using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
  have hA4 : Real.log x / x ^ ((2 : ℝ) / 3) ≤ Real.log 5000 / (5000 : ℝ) ^ ((2 : ℝ) / 3) := by
    have ha := antitoneOn_log_pow_div_rpow 1 (α := (2 : ℝ) / 3) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    simpa using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
  have hA5 : Real.log x / x ^ ((4 : ℝ) / 5) ≤ Real.log 5000 / (5000 : ℝ) ^ ((4 : ℝ) / 5) := by
    have ha := antitoneOn_log_pow_div_rpow 1 (α := (4 : ℝ) / 5) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    simpa using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
  have hE1 : (235 : ℝ) / 10 ≤
      ((235 : ℝ) / 10 * ((852 / 100 : ℝ) ^ 2 / 5000)) * (x / Real.log x ^ 2) := by
    have h1 : Real.log x ^ 2 / x ≤ (852 / 100 : ℝ) ^ 2 / 5000 :=
      hA1.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 2) (by norm_num))
    have h2 : Real.log x ^ 2 ≤ ((852 / 100 : ℝ) ^ 2 / 5000) * x := (div_le_iff₀ hxpos).mp h1
    have h3 : (1 : ℝ) ≤ ((852 / 100 : ℝ) ^ 2 / 5000) * (x / Real.log x ^ 2) := by
      rw [mul_div_assoc', one_le_div (pow_pos hlogx_pos 2)]
      exact h2
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 235 / 10)]
  have hE2 : Real.sqrt x * Real.log x / 25 ≤
      (((852 / 100 : ℝ) ^ 3 / (25 * 70))) * (x / Real.log x ^ 2) := by
    have h1 : Real.log x ^ 3 / Real.sqrt x ≤ (852 / 100 : ℝ) ^ 3 / 70 :=
      hA2.trans (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 3) (by norm_num) hr5.1)
    have hmul : Real.sqrt x * Real.log x / 25 =
        (Real.log x ^ 3 / Real.sqrt x / 25) * (x / Real.log x ^ 2) := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      field_simp [hne, hlogx_pos.ne']
      rw [hsq]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hE3 : x ^ (2 : ℝ)⁻¹ / Real.log x ≤
      ((852 / 100 : ℝ) / 70) * (x / Real.log x ^ 2) := by
    have h1 : Real.log x / Real.sqrt x ≤ (852 / 100 : ℝ) / 70 :=
      hA3.trans (div_le_div₀ (by positivity) hlog5.2 (by norm_num) hr5.1)
    have hmul : x ^ (2 : ℝ)⁻¹ / Real.log x =
        (Real.log x / Real.sqrt x) * (x / Real.log x ^ 2) := by
      rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      field_simp [hne, hlogx_pos.ne']
      rw [hsq]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hE4 : x ^ (3 : ℝ)⁻¹ / Real.log x ≤
      ((852 / 100 : ℝ) * 18 / 5000) * (x / Real.log x ^ 2) := by
    have h5eq : (5000 : ℝ) / (5000 : ℝ) ^ ((2 : ℝ) / 3) = (5000 : ℝ) ^ (3 : ℝ)⁻¹ := by
      rw [div_eq_iff (Real.rpow_pos_of_pos (by norm_num) _).ne',
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 5000)]
      norm_num
    have hinv5 : 1 / (5000 : ℝ) ^ ((2 : ℝ) / 3) ≤ 18 / 5000 := by
      have := hr5.2.2.1
      rw [← h5eq] at this
      linarith [show (5000 : ℝ) / (5000 : ℝ) ^ ((2 : ℝ) / 3) / 5000 =
        1 / (5000 : ℝ) ^ ((2 : ℝ) / 3) by ring]
    have h1 : Real.log x / x ^ ((2 : ℝ) / 3) ≤ (852 / 100 : ℝ) * 18 / 5000 := by
      calc Real.log x / x ^ ((2 : ℝ) / 3)
          ≤ Real.log 5000 / (5000 : ℝ) ^ ((2 : ℝ) / 3) := hA4
        _ = Real.log 5000 * (1 / (5000 : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ (852 / 100 : ℝ) * (18 / 5000) :=
            mul_le_mul hlog5.2 hinv5 (by positivity) (by norm_num)
        _ = (852 / 100 : ℝ) * 18 / 5000 := by ring
    have hmul : x ^ (3 : ℝ)⁻¹ / Real.log x =
        (Real.log x / x ^ ((2 : ℝ) / 3)) * (x / Real.log x ^ 2) := by
      have hxp : x ^ (3 : ℝ)⁻¹ * x ^ ((2 : ℝ) / 3) = x := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hne : x ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
      field_simp [hne, hlogx_pos.ne']
      simpa [one_div] using hxp
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hE5 : x ^ (5 : ℝ)⁻¹ / Real.log x ≤
      ((852 / 100 : ℝ) * 6 / 5000) * (x / Real.log x ^ 2) := by
    have h5eq : (5000 : ℝ) / (5000 : ℝ) ^ ((4 : ℝ) / 5) = (5000 : ℝ) ^ (5 : ℝ)⁻¹ := by
      rw [div_eq_iff (Real.rpow_pos_of_pos (by norm_num) _).ne',
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 5000)]
      norm_num
    have hinv5 : 1 / (5000 : ℝ) ^ ((4 : ℝ) / 5) ≤ 6 / 5000 := by
      have := hr5.2.2.2
      rw [← h5eq] at this
      linarith [show (5000 : ℝ) / (5000 : ℝ) ^ ((4 : ℝ) / 5) / 5000 =
        1 / (5000 : ℝ) ^ ((4 : ℝ) / 5) by ring]
    have h1 : Real.log x / x ^ ((4 : ℝ) / 5) ≤ (852 / 100 : ℝ) * 6 / 5000 := by
      calc Real.log x / x ^ ((4 : ℝ) / 5)
          ≤ Real.log 5000 / (5000 : ℝ) ^ ((4 : ℝ) / 5) := hA5
        _ = Real.log 5000 * (1 / (5000 : ℝ) ^ ((4 : ℝ) / 5)) := by ring
        _ ≤ (852 / 100 : ℝ) * (6 / 5000) :=
            mul_le_mul hlog5.2 hinv5 (by positivity) (by norm_num)
        _ = (852 / 100 : ℝ) * 6 / 5000 := by ring
    have hmul : x ^ (5 : ℝ)⁻¹ / Real.log x =
        (Real.log x / x ^ ((4 : ℝ) / 5)) * (x / Real.log x ^ 2) := by
      have hxp : x ^ (5 : ℝ)⁻¹ * x ^ ((4 : ℝ) / 5) = x := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hne : x ^ ((4 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
      field_simp [hne, hlogx_pos.ne']
      simpa [one_div] using hxp
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsplit_err :
      (Real.sqrt x * Real.log x ^ 2 / 25 +
        (11 / 10 : ℝ) * (x ^ (2 : ℝ)⁻¹ + x ^ (3 : ℝ)⁻¹ + x ^ (5 : ℝ)⁻¹)) / Real.log x =
      Real.sqrt x * Real.log x / 25 +
        (11 / 10 : ℝ) * (x ^ (2 : ℝ)⁻¹ / Real.log x + x ^ (3 : ℝ)⁻¹ / Real.log x +
          x ^ (5 : ℝ)⁻¹ / Real.log x) := by
    field_simp [hlogx_pos.ne']
  have hnum_lt :
      (235 : ℝ) / 10 * ((852 / 100 : ℝ) ^ 2 / 5000) +
        (852 / 100 : ℝ) ^ 3 / (25 * 70) +
        (11 / 10 : ℝ) * ((852 / 100 : ℝ) / 70 + (852 / 100 : ℝ) * 18 / 5000 +
          (852 / 100 : ℝ) * 6 / 5000) < (937 / 1000 : ℝ) := by
    norm_num
  have hscale_pos : 0 < x / Real.log x ^ 2 := by positivity
  rw [hsplit_err] at hth_x_lo
  have htot_err : (235 : ℝ) / 10 +
      (Real.sqrt x * Real.log x / 25 +
        (11 / 10 : ℝ) * (x ^ (2 : ℝ)⁻¹ / Real.log x + x ^ (3 : ℝ)⁻¹ / Real.log x +
          x ^ (5 : ℝ)⁻¹ / Real.log x)) <
      (937 / 1000 : ℝ) * (x / Real.log x ^ 2) := by
    have hmul_lt := mul_lt_mul_of_pos_right hnum_lt hscale_pos
    linarith
  linarith

private lemma bounds_large_upper (hRH : RiemannHypothesis) {N : ℕ} (hN : 5000 ≤ N) :
    (Nat.primeCounting N : ℝ) <
      ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ)) := by
  set x : ℝ := (N : ℝ)
  have hx : (5000 : ℝ) ≤ x := by
    change (5000 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hxpos : 0 < x := by linarith
  have hlog5 := log_5000_bounds
  have hr5 := rpow_5000_bounds
  have hlogx_ge : (851 : ℝ) / 100 ≤ Real.log x :=
    hlog5.1.trans (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hanch := primeCounting_anchored_eq hN
  have hth5 := theta_linear_bounds hRH (t := 5000) le_rfl
  have hI_hi := (integral_theta_bounds hRH hx).2
  have hpsi_x := abs_le.mp (psi_error_25 hRH (x := x) (by linarith))
  have hC_hi : 669 - Chebyshev.theta 5000 / Real.log 5000 ≤ (1192 : ℝ) / 10 := by
    have hdiv : ((937 / 1000 : ℝ) * 5000) / ((852 : ℝ) / 100) ≤
        Chebyshev.theta 5000 / Real.log 5000 :=
      div_le_div₀ (by positivity) hth5.1 (by linarith [hlog5.1]) hlog5.2
    linarith [show 669 - ((937 / 1000 : ℝ) * 5000) / ((852 : ℝ) / 100) ≤ (1192 : ℝ) / 10 by
      norm_num]
  have hFhi5_lo : (963 : ℝ) / 10 ≤ F_hi 5000 := by
    unfold F_hi
    have h1 : 5000 / ((852 : ℝ) / 100) ^ 2 ≤ (5000 : ℝ) / Real.log 5000 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith [hlog5.1]) 2)
        (pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 2)
    have h2 : 2 * 5000 / ((852 : ℝ) / 100) ^ 3 ≤ 2 * (5000 : ℝ) / Real.log 5000 ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith [hlog5.1]) 3)
        (pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 3)
    have h3 : 12 * 5000 / ((852 : ℝ) / 100) ^ 4 ≤ 12 * (5000 : ℝ) / Real.log 5000 ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith [hlog5.1]) 4)
        (pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 4)
    linarith [show (963 : ℝ) / 10 ≤ 5000 / ((852 : ℝ) / 100) ^ 2 +
        2 * 5000 / ((852 : ℝ) / 100) ^ 3 + 12 * 5000 / ((852 : ℝ) / 100) ^ 4 by norm_num]
  have hconst_hi :
      (669 - Chebyshev.theta 5000 / Real.log 5000) - (1042 / 1000 : ℝ) * F_hi 5000 ≤ 19 := by
    nlinarith
  have hth_x_hi : Chebyshev.theta x / Real.log x ≤
      x / Real.log x + Real.sqrt x * Real.log x / 25 := by
    have hth_le : Chebyshev.theta x ≤ x + Real.sqrt x * Real.log x ^ 2 / 25 :=
      (Chebyshev.theta_le_psi x).trans (by linarith [hpsi_x.2])
    have hdiv : Chebyshev.theta x / Real.log x ≤
        (x + Real.sqrt x * Real.log x ^ 2 / 25) / Real.log x :=
      div_le_div_of_nonneg_right hth_le hlogx_pos.le
    have heq : (x + Real.sqrt x * Real.log x ^ 2 / 25) / Real.log x =
        x / Real.log x + Real.sqrt x * Real.log x / 25 := by
      field_simp [hlogx_pos.ne']
    linarith
  have hU1 : Real.sqrt x * Real.log x / 25 ≤
      (((852 / 100 : ℝ) ^ 2 / (25 * 70))) * (x / Real.log x) := by
    have ha := antitoneOn_log_pow_div_rpow 2 (α := (1 : ℝ) / 2) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    have hanti : Real.log x ^ 2 / Real.sqrt x ≤ Real.log 5000 ^ 2 / Real.sqrt 5000 := by
      simpa [Real.sqrt_eq_rpow] using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
    have h1 : Real.log x ^ 2 / Real.sqrt x ≤ (852 / 100 : ℝ) ^ 2 / 70 :=
      hanti.trans (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (by linarith [hlog5.1]) hlog5.2 2) (by norm_num) hr5.1)
    have hmul : Real.sqrt x * Real.log x / 25 =
        (Real.log x ^ 2 / Real.sqrt x / 25) * (x / Real.log x) := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      field_simp [hne, hlogx_pos.ne']
      rw [hsq]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hU2 : (19 : ℝ) ≤ (19 * ((852 / 100 : ℝ) / 5000)) * (x / Real.log x) := by
    have ha := antitoneOn_log_pow_div_rpow 1 (α := 1) (a := 5000) (by norm_num)
      (by push_cast; linarith [hlog5.1])
    have hanti : Real.log x / x ≤ Real.log 5000 / 5000 := by
      simpa [Real.rpow_one] using ha (by norm_num : (5000 : ℝ) ∈ Set.Ici 5000) hx hx
    have h1 : Real.log x / x ≤ (852 / 100 : ℝ) / 5000 :=
      hanti.trans (div_le_div_of_nonneg_right hlog5.2 (by norm_num))
    have h2 : Real.log x ≤ ((852 / 100 : ℝ) / 5000) * x := (div_le_iff₀ hxpos).mp h1
    have h3 : (1 : ℝ) ≤ ((852 / 100 : ℝ) / 5000) * (x / Real.log x) := by
      rw [mul_div_assoc', one_le_div hlogx_pos]
      exact h2
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 19)]
  have hU3 : F_hi x ≤
      (1 / ((851 : ℝ) / 100) + 2 / ((851 : ℝ) / 100) ^ 2 + 12 / ((851 : ℝ) / 100) ^ 3) *
        (x / Real.log x) := by
    have hfac : F_hi x =
        (1 / Real.log x + 2 / Real.log x ^ 2 + 12 / Real.log x ^ 3) * (x / Real.log x) := by
      unfold F_hi
      field_simp [hlogx_pos.ne']
    rw [hfac]
    have h1 : 1 / Real.log x ≤ 1 / ((851 : ℝ) / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogx_ge
    have h2 : 2 / Real.log x ^ 2 ≤ 2 / ((851 : ℝ) / 100) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hlogx_ge 2)
    have h3 : 12 / Real.log x ^ 3 ≤ 12 / ((851 : ℝ) / 100) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hlogx_ge 3)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnum_lt :
      (1 : ℝ) + (852 / 100 : ℝ) ^ 2 / (25 * 70) + 19 * ((852 / 100 : ℝ) / 5000) +
        (1042 / 1000 : ℝ) *
          (1 / ((851 : ℝ) / 100) + 2 / ((851 : ℝ) / 100) ^ 2 + 12 / ((851 : ℝ) / 100) ^ 3) <
      (125506 : ℝ) / 100000 := by
    norm_num
  have hscale_pos : 0 < x / Real.log x := by positivity
  have hmul_lt := mul_lt_mul_of_pos_right hnum_lt hscale_pos
  linarith

/-! ### Section 6: Final theorem from RiemannHypothesis -/

private lemma bounds_all (hRH : RiemannHypothesis) (N : ℕ) (hN : 17 ≤ N) :
    (N : ℝ) / Real.log (N : ℝ) < (Nat.primeCounting N : ℝ) ∧
    (Nat.primeCounting N : ℝ) <
      ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ)) := by
  by_cases h5000 : N ≤ 5000
  · exact bounds_small hN h5000
  · exact ⟨bounds_large_lower hRH (by omega), bounds_large_upper hRH (by omega)⟩

theorem proof_from_rh (hRH : RiemannHypothesis) :
    (letI := Classical.propDecidable;
    ∀ N : ℕ, 17 ≤ N →
      (N : ℝ) / Real.log (N : ℝ) <
        (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) ∧
      (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) <
        ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ))) := by
  intro N hN
  rw [card_filter_Icc_prime_eq_primeCounting (fun n => Classical.propDecidable (Nat.Prime n)) N]
  exact bounds_all hRH N hN

end Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds
