import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.SqCount
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.VmPart2
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.NpsA

/-!
Near-point two-sided bounds along the sparse family M - 2 r^d (frozen statement
KcDeviationNearPointBoundsShift).

Route.  For delta at most 21/40 the hypotheses on h are contradictory.  Otherwise every
admissible interval contains the integers of ((1-delta) h, delta h) and lies in [1, h], so it
suffices that for all but few primes r both initial-segment sums R^-(n, X), R^+(n, X) with
n = M - 2 r^d are within theta h of X S(n) for three values of X (CoreK).

CoreK is proved by a circle method on the thin set: P = prime sum of length X (sign s),
W = prime sum over the window [M - 2H, M + 2H], with major-arc models Pmod, Qmod at
Q0 = floor(M^(1/200)) and width tau0 = M^(1/200)/h.  D = P W - Pmod Qmod has
sup norm at most h^2 M^(-1/300) and L1 norm at most C h (log M)^2; the model coefficient is
X S(n) up to h M^(-1/1000).  Dualising against K = sum over bad r of e(-n_r alpha), a
pointwise Young inequality and the 2j-th moment bound for d-th powers give a power saving.
-/

namespace SingleN2sMain
private lemma moebius_sq_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))


/-- Product bound `∑_{r ≤ M, r odd} μ(r)^2 / φ(r)^2 < 3 / 2`. -/
lemma sum_odd_mu_sq_div_totient_sq_lt (M : ℕ) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
      ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤ 3 / 2 := by
  -- Every odd squarefree r ≤ M is a subset product of odd primes ≤ M!
  -- So the sum ≤ ∏_{p ∈ oddPrimes ≤ M} (1 + 1/(p-1)^2) ≤ (5/4)*(17/16)*(37/36)*exp(1/12) < 3/2!
  let P := (Finset.Icc 3 (max M 7)).filter Nat.Prime
  have hprod_ge :
      ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤
      ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    rw [Finset.prod_one_add]
    -- Map each squarefree odd r ≤ M to r.primeFactors ⊆ P!
    let S := (Finset.Icc 1 M).filter (fun r => r % 2 = 1 ∧ Squarefree r)
    have hsum_S :
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
          ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) =
        ∑ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2) := by
      rw [← Finset.sum_subset (s₁ := S) (fun r hr => by
        have h := Finset.mem_filter.mp hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩) (fun r hr hnr => ?_)]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.2
        have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
        rw [hμ]
      · have hnsq : ¬ Squarefree r := fun hsq => hnr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hsq⟩)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [hsum_S]
    have hterm_eq : ∀ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2) =
        ∏ p ∈ r.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
      intro r hr
      have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2.2
      have htot : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        have h1 := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hr_sq.ne_zero).ne'
        rw [h1, Finsupp.prod, Nat.support_factorization]
        push_cast
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpf := Nat.mem_primeFactors.mp hp
        have he1 : r.factorization p = 1 := by
          have hpos : 0 < r.factorization p := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p ^ 2 ∣ r := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
            exact hpf.1.not_isUnit (hr_sq p (by simpa [sq] using hd2))
          omega
        simp [he1, Nat.cast_sub hpf.1.one_le]
      rw [htot, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm
    calc ∑ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2)
        = ∑ r ∈ S, ∏ p ∈ r.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := Finset.sum_congr rfl hterm_eq
      _ = ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have ha_sq : Squarefree a := (Finset.mem_filter.mp ha).2.2
          have hb_sq : Squarefree b := (Finset.mem_filter.mp hb).2.2
          rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
      _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_powerset]
          intro p hp
          have hpf := Nat.mem_primeFactors.mp hp
          have hrf := Finset.mem_filter.mp hr
          have hr_le : r ≤ M := (Finset.mem_Icc.mp hrf.1).2
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrf.1).1
          have hp_le : p ≤ M := (Nat.le_of_dvd hr1 hpf.2.1).trans hr_le
          have hp_ne2 : p ≠ 2 := by intro h2; subst h2; have := hpf.2.1; omega
          have hp_ge3 : 3 ≤ p := by have := hpf.1.two_le; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, hp_le.trans (le_max_left _ _)⟩, hpf.1⟩
  -- Bound ∏_{p ∈ P} (1 + 1/(p-1)^2) ≤ (5/4)*(17/16)*(37/36)*exp(1/12) ≤ 3/2!
  let P0 : Finset ℕ := {3, 5, 7}
  let P1 : Finset ℕ := P.filter (fun p => 8 ≤ p)
  have hP0_sub : P0 ⊆ P := by
    intro p hp; simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by norm_num⟩ <;> omega
  have hP_eq : P = P0 ∪ P1 := by
    ext p; simp only [P, P0, P1, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h8 : 8 ≤ p
      · exact Or.inr ⟨⟨⟨h1, h2⟩, hp⟩, h8⟩
      · left; interval_cases p <;> norm_num at hp <;> tauto
    · rintro ((rfl | rfl | rfl) | ⟨⟨⟨h1, h2⟩, hp⟩, _⟩)
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨h1, h2⟩, hp⟩
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro p hp0 hp1
    have h8 := (Finset.mem_filter.mp hp1).2
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp0
    rcases hp0 with rfl | rfl | rfl <;> omega
  have hP0_val : ∏ p ∈ P0, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) = 3145 / 2304 := by
    dsimp [P0]; norm_num
  have hP1_bd : ∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ Real.exp (1 / 12) := by
    calc ∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))
        ≤ ∏ p ∈ P1, Real.exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) :=
          prod_le_prod_nonneg (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2))])
      _ = Real.exp (∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 12) := by
          apply Real.exp_le_exp.mpr
          -- Map each odd prime p ≥ 8 to k = (p - 1) / 2 ≥ 4, so (p - 1)^2 = 4 k^2!
          let K := max M 7 + 1
          have hsum_k : ∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
              (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            have hterm_k : ∀ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
                (1 / 4 : ℝ) * ((1 : ℝ) / ((((p - 1) / 2 : ℕ) : ℝ) ^ 2)) := by
              intro p hp
              have hp1 := Finset.mem_filter.mp hp
              have h8 := hp1.2
              have hodd : p % 2 = 1 := by have := (Finset.mem_filter.mp hp1.1).2.eq_two_or_odd; omega
              have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
              have hcast : ((p : ℝ) - 1) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
                have h2R : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2k
                rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h2R; linarith
              rw [hcast]; ring
            calc ∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)
                = ∑ p ∈ P1, (1 / 4 : ℝ) * ((1 : ℝ) / ((((p - 1) / 2 : ℕ) : ℝ) ^ 2)) := Finset.sum_congr rfl hterm_k
              _ = ∑ k ∈ P1.image (fun p : ℕ => (p - 1) / 2), (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
                  symm
                  refine Finset.sum_image fun a ha b hb hab => ?_
                  have ha1 := Finset.mem_filter.mp ha
                  have hb1 := Finset.mem_filter.mp hb
                  have ha_odd : a % 2 = 1 := by have := (Finset.mem_filter.mp ha1.1).2.eq_two_or_odd; have := ha1.2; omega
                  have hb_odd : b % 2 = 1 := by have := (Finset.mem_filter.mp hb1.1).2.eq_two_or_odd; have := hb1.2; omega
                  omega
              _ ≤ ∑ k ∈ Finset.Icc 4 K, (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
                  have hp1 := Finset.mem_filter.mp hp
                  have hpP := Finset.mem_filter.mp hp1.1
                  have hle := (Finset.mem_Icc.mp hpP.1).2
                  have h8 := hp1.2
                  have hodd : p % 2 = 1 := by have := hpP.2.eq_two_or_odd; omega
                  exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [K]; omega⟩
          have htele : ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 3 := by
            have hpt : ∀ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
              intro k hk
              have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
              have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
              rw [div_sub_div _ _ hk1pos.ne' hkpos.ne', div_le_div_iff₀ (sq_pos_of_pos hkpos) (mul_pos hk1pos hkpos)]
              nlinarith only [hk4]
            refine (Finset.sum_le_sum hpt).trans ?_
            have heq : ∀ n : ℕ, 4 ≤ n → ∑ k ∈ Finset.Icc 4 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 3 - 1 / (n : ℝ) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
            rw [heq K (by dsimp [K]; omega)]; linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
          linarith
  have hexp12 : Real.exp (1 / 12 : ℝ) ≤ 109 / 100 := by
    have h1 := Real.exp_bound (x := 1 / 12) (n := 2) (by norm_num) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    have h2 : Real.exp (1 / 12 : ℝ) - (1 + 1 / 12 : ℝ) ≤ |Real.exp (1 / 12 : ℝ) - (1 + 1 / 12 : ℝ)| := le_abs_self _
    norm_num at h1; linarith
  calc _ ≤ ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := hprod_ge
    _ = (∏ p ∈ P0, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))) := by rw [hP_eq, Finset.prod_union hdisj]
    _ ≤ (3145 / 2304 : ℝ) * (109 / 100 : ℝ) := by
        rw [hP0_val]; exact mul_le_mul_of_nonneg_left (hP1_bd.trans hexp12) (by norm_num)
    _ ≤ 3 / 2 := by norm_num


/-- Exact `O(log M)` bound for `∑_{m ≤ M} μ(m)^2 / φ(m)` (ZERO `log log M` loss!). -/
lemma sum_mu_sq_div_totient_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
      12 * Real.log (M : ℝ) := by
  -- Use m / φ(m) = ∑_{d ∣ m} μ(d)^2 / φ(d) for squarefree m!
  have hratio : ∀ m : ℕ, Squarefree m →
      ((m : ℝ) / (Nat.totient m : ℝ)) =
        ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
    intro m hm
    have h1 := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hm.ne_zero).ne'
    have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
      rw [Nat.cast_prod]
    have htot_prod : (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      rw [h1, Finsupp.prod, Nat.support_factorization]; push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpf := Nat.mem_primeFactors.mp hp
      have he1 : m.factorization p = 1 := by
        have hpos := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
        have hle1 : m.factorization p ≤ 1 := by
          by_contra hgt
          have hd2 : p ^ 2 ∣ m := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
          exact hpf.1.not_isUnit (hm p (by simpa [sq] using hd2))
        omega
      simp [he1, Nat.cast_sub hpf.1.one_le]
    rw [hm_prod, htot_prod, ← Finset.prod_div_distrib]
    have hstep : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hstep, Finset.prod_one_add]
    symm
    refine Finset.sum_bij (fun d _ => d.primeFactors)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hm.ne_zero))
      (fun a ha b hb hab => ?_)
      (fun s hs => ⟨∏ p ∈ s, p, ?_, ?_⟩)
      (fun d hd => ?_)
    · have ha_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp ha).1
      have hb_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp hb).1
      rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
    · have hs_sub := Finset.mem_powerset.mp hs
      have hdvd : (∏ p ∈ s, p) ∣ m := by
        rw [← Nat.prod_primeFactors_of_squarefree hm]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
      exact Nat.mem_divisors.mpr ⟨hdvd, hm.ne_zero⟩
    · have hs_sub := Finset.mem_powerset.mp hs
      exact Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (hs_sub hp)).1)
    · have hd_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
      have hμ : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hd_sq
      have hd_tot : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        have h1' := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hd_sq.ne_zero).ne'
        rw [h1', Finsupp.prod, Nat.support_factorization]; push_cast
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpf := Nat.mem_primeFactors.mp hp
        have he1 : d.factorization p = 1 := by
          have hpos := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
            exact hpf.1.not_isUnit (hd_sq p (by simpa [sq] using hd2))
          omega
        simp [he1, Nat.cast_sub hpf.1.one_le]
      rw [hμ, hd_tot, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm
  -- Swap sum over d ∣ m!
  have hswap :
      ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ))) *
      (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) := by
    have h1 :
        ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((m : ℝ) * (Nat.totient d : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      by_cases hsq : Squarefree m
      · have hμ : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
        rw [hμ]
        have hr := hratio m hsq
        have hdiv : 1 / (Nat.totient m : ℝ) = (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) := by
          field_simp [hmpos.ne']
        rw [hdiv, hr, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun d _ => by ring)
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        exact Finset.sum_nonneg fun _ _ => by positivity
    refine h1.trans ?_
    -- Reindex (m, d) with d ∣ m into (d, k) with m = d * k!
    have h2 :
        (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((m : ℝ) * (Nat.totient d : ℝ))) ≤
        ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (((d * k : ℕ) : ℝ) * (Nat.totient d : ℝ)) := by
      rw [Finset.sum_sigma', ← Finset.sum_product']
      let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
      have hterm_eq : ∀ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
          ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / ((p.1 : ℝ) * (Nat.totient p.2 : ℝ)) =
          ((ArithmeticFunction.moebius (f p).1 : ℝ) ^ 2) / ((((f p).1 * (f p).2 : ℕ) : ℝ) * (Nat.totient (f p).1 : ℝ)) := by
        intro p hp
        have hdm := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
        dsimp only [f]; rw [Nat.mul_div_cancel' hdm]
      calc ∑ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
            ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / ((p.1 : ℝ) * (Nat.totient p.2 : ℝ))
          = ∑ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
            ((ArithmeticFunction.moebius (f p).1 : ℝ) ^ 2) / ((((f p).1 * (f p).2 : ℕ) : ℝ) * (Nat.totient (f p).1 : ℝ)) :=
              Finset.sum_congr rfl hterm_eq
        _ = ∑ q ∈ ((Finset.Icc 1 M).sigma Nat.divisors).image f,
            ((ArithmeticFunction.moebius q.1 : ℝ) ^ 2) / (((q.1 * q.2 : ℕ) : ℝ) * (Nat.totient q.1 : ℝ)) := by
              symm; refine Finset.sum_image fun a ha b hb hab => ?_
              have hda := (Nat.mem_divisors.mp (Finset.mem_sigma.mp ha).2).1
              have hdb := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hb).2).1
              have hpair : a.2 = b.2 ∧ a.1 / a.2 = b.1 / b.2 := Prod.mk.inj hab
              have h1eq : a.1 = b.1 := by rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hpair.2, hpair.1]
              exact Sigma.ext h1eq (heq_of_eq hpair.1)
        _ ≤ ∑ q ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius q.1 : ℝ) ^ 2) / (((q.1 * q.2 : ℕ) : ℝ) * (Nat.totient q.1 : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              have hp1 := Finset.mem_sigma.mp hp
              have hmI := Finset.mem_Icc.mp hp1.1
              have hdm := (Nat.mem_divisors.mp hp1.2).1
              have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdm hmI.1
              have hk1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hmI.1 hdm) hd1
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hmI.1 hdm).trans hmI.2⟩,
                Finset.mem_Icc.mpr ⟨hk1, (Nat.div_le_self p.1 p.2).trans hmI.2⟩⟩
    refine h2.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  -- Bound ∑_{d ≤ M} μ(d)^2 / (d φ(d)) ≤ 3 (odd part ≤ 3/2, even part ≤ (1/2) * (3/2) = 3/4, total ≤ 9/4 ≤ 3!)
  have hd_sum : ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 3 := by
    have hle_phi : ∀ d ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        if d % 2 = 1 then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ^ 2
        else if (d / 2) % 2 = 1 then
          (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
        else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have htot_le : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      split_ifs with hodd hhalf
      · rw [sq (Nat.totient d : ℝ)]
        exact div_le_div_of_nonneg_left (sq_nonneg ((ArithmeticFunction.moebius d : ℝ))) (mul_pos htot_pos htot_pos) (mul_le_mul_of_nonneg_right htot_le htot_pos.le)
      · by_cases hsq : Squarefree d
        · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          have hcop2 : Nat.Coprime 2 (d / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
            Nat.prime_two.not_isUnit (hsq 2 (by rw [← Nat.mul_div_cancel' h2d]; exact mul_dvd_mul_left 2 h2))
          have htot2 : Nat.totient 2 = 1 := by decide
          have htot_eq : Nat.totient d = Nat.totient (d / 2) := by
            conv_lhs => rw [← Nat.mul_div_cancel' h2d]
            rw [Nat.totient_mul hcop2, htot2, one_mul]
          have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h2d).symm
          have hsq2 : Squarefree (d / 2) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2d)
          have hμ1 : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
          have hμ2 : (ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq2
          rw [hμ1, hμ2, htot_eq, hd_eq]
          have htot2_le : (Nat.totient (d / 2) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
          have htot2_pos : (0 : ℝ) < (Nat.totient (d / 2) : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 h2d) (by norm_num))
          rw [show (1 / 2 : ℝ) * (1 / (Nat.totient (d / 2) : ℝ) ^ 2) = 1 / (2 * (Nat.totient (d / 2) : ℝ) ^ 2) by ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith only [htot2_le, htot2_pos])
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp; positivity
      · have hnot_sq : ¬ Squarefree d := by
          intro hsq
          have h4 : 4 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          exact Nat.prime_two.not_isUnit (hsq 2 (by simpa using h4))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
    refine (Finset.sum_le_sum hle_phi).trans ?_
    rw [Finset.sum_ite]
    have h1 := sum_odd_mu_sq_div_totient_sq_lt M
    have h2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1),
        (if (d / 2) % 2 = 1 then
          (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
        else 0) ≤ 3 / 4 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      have hinj : ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
          ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2 ≤
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
            ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
        calc ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
              ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2
            = ∑ m ∈ (((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1)).image (fun d => d / 2),
              ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                symm; refine Finset.sum_image fun a ha b hb hab => ?_
                have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
                omega
          _ ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
              ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
                have h1' := Finset.mem_filter.mp hd
                have h2' := Finset.mem_filter.mp h1'.1
                have h3' := Finset.mem_Icc.mp h2'.1
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1'.2⟩
      linarith [h1, hinj]
    linarith
  -- Harmonic sum ≤ 1 + log M ≤ 4 * log M (for M ≥ 2, log 2 > 0.69)
  have hharm : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 4 * Real.log (M : ℝ) := by
    have hle : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have h1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Nat.cast_one, div_one]
      have hpt : ∀ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hkR2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hkm1]
        have hlog := Real.add_one_le_exp (-(1 / (k : ℝ)))
        have hinv : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkpos.ne']
        have h2 : ((k : ℝ) - 1) / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by linarith
        have h3 := Real.log_le_log (div_pos hkm1_pos hkpos) h2
        rw [Real.log_exp, Real.log_div hkm1_pos.ne' hkpos.ne'] at h3
        linarith
      have htele : ∑ k ∈ Finset.Icc 2 M, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log (M : ℝ) := by
        clear hpt hswap hd_sum hratio h1
        induction M, hM using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
      linarith [Finset.sum_le_sum hpt, htele]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)
      linarith [Real.log_two_gt_d9]
    linarith
  calc _ ≤ 3 * (4 * Real.log (M : ℝ)) :=
        hswap.trans (mul_le_mul hd_sum hharm (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
    _ = 12 * Real.log (M : ℝ) := by ring

end SingleN2sMain


namespace KcNPS
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

-- @@ supD
theorem supD_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem supD_kernel_norm (X : ℕ) (β : ℝ) : ‖kernel X β‖ ≤ (X : ℝ) + 1 := by
  unfold kernel
  calc ‖∑ k ∈ Finset.range (X + 1), phase ((k : ℝ) * β)‖
      ≤ ∑ k ∈ Finset.range (X + 1), ‖phase ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = (X : ℝ) + 1 := by simp [supD_phase_norm]

theorem supD_unitMean_norm (q a : ℕ) (hq : 1 ≤ q) : ‖unitMean q a‖ ≤ 1 := by
  unfold unitMean
  have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp [Nat.coprime_comm]
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [norm_div, Complex.norm_natCast, div_le_one htot]
  calc _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ := norm_sum_le _ _
    _ = (q.totient : ℝ) := by simp [supD_phase_norm, hcard]

theorem supD_dZ_neg_add (y : ℝ) (k : ℤ) : dZ (-y + k) ≤ dZ y := by
  unfold dZ
  have := round_le (-y + (k : ℝ)) (k - round y)
  calc _ ≤ _ := this
    _ = |y - round y| := by
      rw [← abs_neg]
      push_cast
      ring_nf

theorem supD_unique (Q : ℕ) (τ β : ℝ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) (q a q' a' : ℕ)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (hq' : q' ∈ Finset.Icc 1 Q) (ha' : a' ∈ (Finset.range q').filter (fun a => a.Coprime q'))
    (h1 : dZ (β - (a : ℝ) / q) ≤ τ) (h2 : dZ (β - (a' : ℝ) / q') ≤ τ) : q = q' ∧ a = a' := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hq1', hqQ'⟩ := Finset.mem_Icc.mp hq'
  have hal := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hac := (Finset.mem_filter.mp ha).2
  have hal' := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
  have hac' := (Finset.mem_filter.mp ha').2
  unfold dZ at h1 h2
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqp' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqQr' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  set m : ℤ := round (β - (a' : ℝ) / q') - round (β - (a : ℝ) / q) with hm
  set z : ℤ := (a : ℤ) * q' - (a' : ℤ) * q - m * q * q' with hz
  have hτ0 : 0 ≤ τ := le_trans (abs_nonneg _) h1
  have hzlt : |(z : ℝ)| < 1 := by
    have e : (z : ℝ) = (q : ℝ) * q' * (((β - (a' : ℝ) / q') - round (β - (a' : ℝ) / q')) -
        ((β - (a : ℝ) / q) - round (β - (a : ℝ) / q))) := by
      rw [hz, hm]
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hd : |((β - (a' : ℝ) / q') - round (β - (a' : ℝ) / q')) -
        ((β - (a : ℝ) / q) - round (β - (a : ℝ) / q))| ≤ 2 * τ := by
      calc _ ≤ _ := abs_sub _ _
        _ ≤ τ + τ := add_le_add h2 h1
        _ = 2 * τ := by ring
    have hqq : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hqQr hqQr' hqp'.le (by linarith)
    calc _ ≤ (q : ℝ) * q' * (2 * τ) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ (Q : ℝ) ^ 2 * (2 * τ) := mul_le_mul_of_nonneg_right hqq (by positivity)
      _ < 1 := by linarith
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast hzlt
    exact Int.abs_lt_one_iff.mp this
  have hd1 : (q : ℤ) ∣ ((q' * a : ℕ) : ℤ) := ⟨(a' : ℤ) + m * q', by push_cast; linarith⟩
  have hd2 : (q' : ℤ) ∣ ((q * a' : ℕ) : ℤ) := ⟨(a : ℤ) - m * q, by push_cast; linarith⟩
  have hd1' : q ∣ q' * a := Int.natCast_dvd_natCast.mp hd1
  have hd2' : q' ∣ q * a' := Int.natCast_dvd_natCast.mp hd2
  have hqq' : q = q' := Nat.dvd_antisymm (Nat.Coprime.dvd_of_dvd_mul_right hac.symm hd1')
    (Nat.Coprime.dvd_of_dvd_mul_right hac'.symm hd2')
  refine ⟨hqq', ?_⟩
  subst hqq'
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have e2 : ((a : ℤ) - a' - m * q) * q = 0 := by rw [← hz0, hz]; ring
  have e3 : (a : ℤ) - a' = m * q := by
    have := (mul_eq_zero.mp e2).resolve_right hq0
    linarith
  have hal2 : (a : ℤ) < q := by exact_mod_cast hal
  have hal2' : (a' : ℤ) < q := by exact_mod_cast hal'
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have ha0' : (0 : ℤ) ≤ a' := by positivity
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · have : m * q ≤ -q := by nlinarith
      linarith
    · exact h
    · have : (q : ℤ) ≤ m * q := by nlinarith
      linarith
  rw [hm0] at e3
  have : (a : ℤ) = a' := by linarith
  exact_mod_cast this

theorem supD_arc (Q : ℕ) (τ β B : ℝ) (f : ℝ → ℂ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hB : ∀ x, ‖f x‖ ≤ B) : ‖arcSum Q τ β f‖ ≤ B ∧ (arcSum Q τ β f ≠ 0 → onArcs Q τ β) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  by_cases hon : onArcs Q τ β
  · refine ⟨?_, fun _ => hon⟩
    obtain ⟨q, hq, a, ha, hd⟩ := hon
    have hsum : arcSum Q τ β f = unitMean q a * f (β - (a : ℝ) / q) := by
      unfold arcSum
      rw [Finset.sum_eq_single_of_mem q hq]
      · rw [Finset.sum_eq_single_of_mem a ha]
        · rw [ite_eq_left hd]
        · intro b hb hba
          rw [ite_eq_right]
          intro hd'
          exact hba (supD_unique Q τ β hsep q a q b hq ha hq hb hd hd').2.symm
      · intro q' hq' hqq
        apply Finset.sum_eq_zero
        intro b hb
        rw [ite_eq_right]
        intro hd'
        exact hqq (supD_unique Q τ β hsep q a q' b hq ha hq' hb hd hd').1.symm
    rw [hsum, norm_mul]
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    calc _ ≤ 1 * B := mul_le_mul (supD_unitMean_norm q a hq1) (hB _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · have hz : arcSum Q τ β f = 0 := by
      unfold arcSum
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro a ha
      rw [ite_eq_right]
      intro hd
      exact hon ⟨q, hq, a, ha, hd⟩
    exact ⟨by rw [hz, norm_zero]; exact hB0, fun h => absurd hz h⟩

theorem supD_W (M F : ℕ) (α : ℝ) :
    ‖Wsum (M - 2 * F) (M + 2 * F) α‖ ≤ (4 * (F : ℝ) + 1) * Real.log ((M + 2 * F : ℕ) : ℝ) := by
  unfold Wsum
  have hlog0 : 0 ≤ Real.log ((M + 2 * F : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc _ ≤ ∑ k ∈ Finset.Icc (M - 2 * F) (M + 2 * F), ‖(w k : ℂ) * phase ((k : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc (M - 2 * F) (M + 2 * F), Real.log ((M + 2 * F : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, supD_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold w
        split_ifs with hp
        · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
          exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
        · simpa using hlog0
    _ = ((Finset.Icc (M - 2 * F) (M + 2 * F)).card : ℝ) * Real.log ((M + 2 * F : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (F : ℝ) + 1) * Real.log ((M + 2 * F : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        rw [Nat.card_Icc]
        have : M + 2 * F + 1 - (M - 2 * F) ≤ 4 * F + 1 := by omega
        exact_mod_cast this

/-- At most one arc is active: the model is bounded and vanishes off the arcs. -/
theorem Pmod_bound (s : Bool) (X Q : ℕ) (τ α : ℝ) (hQ : 1 ≤ Q) (hτ : 0 < τ)
    (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) :
    ‖Pmod s X Q τ α‖ ≤ (X : ℝ) + 1 ∧ (Pmod s X Q τ α ≠ 0 → onArcs Q τ α) := by
  have hP := supD_arc Q τ (sg s * α) ((X : ℝ) + 1) (kernel X) hsep (supD_kernel_norm X)
  refine ⟨hP.1, fun hne => ?_⟩
  have hon := hP.2 hne
  cases s
  · simpa [sg] using hon
  · obtain ⟨q, hq, a, ha, hd⟩ := hon
    simp only [sg, ite_true] at hd
    have hq1 := (Finset.mem_Icc.mp hq).1
    have hcop := (Finset.mem_filter.mp ha).2
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      refine ⟨q, hq, 0, ha, ?_⟩
      have := supD_dZ_neg_add (-1 * α - ((0 : ℕ) : ℝ) / q) 0
      refine le_trans (le_of_eq ?_) (this.trans hd)
      congr 1
      push_cast
      ring
    · refine ⟨q, hq, q - a, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        exact (Nat.coprime_self_sub_left hlt.le).mpr hcop
      · have := supD_dZ_neg_add (-1 * α - (a : ℝ) / q) (-1)
        refine le_trans (le_of_eq ?_) (this.trans hd)
        have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        congr 1
        rw [Nat.cast_sub hlt.le]
        push_cast
        field_simp
        ring

/-- Sup norm of the difference function. -/
theorem supD : ∃ M0 : ℝ, ∀ (M : ℕ) (h : ℝ) (X : ℕ) (s : Bool) (α : ℝ), M0 ≤ (M : ℝ) →
    (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
    ‖Dfun s X M h α‖ ≤ h ^ 2 * (M : ℝ) ^ (-(1/300 : ℝ)) := by
  obtain ⟨P0, hP0⟩ := supP
  obtain ⟨R0, hR0⟩ := supQ
  refine ⟨max (max P0 R0) ((60000 : ℝ) ^ (3000 : ℕ)), ?_⟩
  intro M h X s α hM h1 h2 hX
  have hMP : P0 ≤ (M : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMR : R0 ≤ (M : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMbig : (60000 : ℝ) ^ (3000 : ℕ) ≤ (M : ℝ) := le_trans (le_max_right _ _) hM
  have hPd := hP0 M h X s α hMP h1 h2 hX
  have hQd := hR0 M h α hMR h1 h2
  set m : ℝ := (M : ℝ) with hm
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ (by norm_num)) hMbig
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1
  have hL : (60000 : ℝ) ≤ m ^ (1/3000 : ℝ) := by
    have e := Real.pow_rpow_inv_natCast (x := (60000 : ℝ)) (n := 3000) (by norm_num) (by norm_num)
    calc (60000 : ℝ) = ((60000 : ℝ) ^ (3000 : ℕ)) ^ (((3000 : ℕ) : ℝ)⁻¹) := e.symm
      _ ≤ m ^ (((3000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hMbig (by positivity)
      _ = m ^ (1/3000 : ℝ) := by norm_num
  clear hMbig hM
  have hmono : ∀ a b : ℝ, a ≤ b → m ^ a ≤ m ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hh0 : m ^ (21/40 : ℝ) ≤ h :=
    le_trans (Real.rpow_le_rpow hm0.le (by linarith) (by norm_num)) h1
  have hh1 : 1 ≤ h := le_trans (Real.one_le_rpow hm1 (by norm_num)) hh0
  have hQ1 : 1 ≤ Q0 M := by
    unfold Q0
    exact Nat.le_floor (by push_cast; exact Real.one_le_rpow hm1 (by norm_num))
  have hQle : (Q0 M : ℝ) ≤ m ^ (1/200 : ℝ) := by
    unfold Q0; exact Nat.floor_le (by positivity)
  have hτ : 0 < τ0 M h := by unfold τ0; positivity
  have hsep : 2 * τ0 M h * (Q0 M : ℝ) ^ 2 < 1 := by
    unfold τ0
    have hQ2 : (Q0 M : ℝ) ^ 2 ≤ m ^ (1/100 : ℝ) := by
      calc (Q0 M : ℝ) ^ 2 ≤ (m ^ (1/200 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQle 2
        _ = m ^ (1/100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
    have hsplit : m ^ (21/40 : ℝ) = m ^ (1/200 : ℝ) * m ^ (1/100 : ℝ) * m ^ (51/100 : ℝ) := by
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; norm_num
    have hbig : 2 < m ^ (51/100 : ℝ) :=
      lt_of_lt_of_le (by linarith) (le_trans hL (hmono _ _ (by norm_num)))
    have ha := Real.rpow_pos_of_pos hm0 (1/200 : ℝ)
    have hb := Real.rpow_pos_of_pos hm0 (1/100 : ℝ)
    have key : 2 * m ^ (1/200 : ℝ) * (Q0 M : ℝ) ^ 2 < h := by
      calc 2 * m ^ (1/200 : ℝ) * (Q0 M : ℝ) ^ 2 ≤ 2 * m ^ (1/200 : ℝ) * m ^ (1/100 : ℝ) := by
            gcongr
        _ < m ^ (51/100 : ℝ) * m ^ (1/200 : ℝ) * m ^ (1/100 : ℝ) := by
            have := mul_pos ha hb
            nlinarith
        _ = m ^ (21/40 : ℝ) := by rw [hsplit]; ring
        _ ≤ h := hh0
    calc 2 * (m ^ (1/200 : ℝ) / h) * (Q0 M : ℝ) ^ 2 = (2 * m ^ (1/200 : ℝ) * (Q0 M : ℝ) ^ 2) / h := by
          ring
      _ < 1 := (div_lt_one (by linarith)).mpr key
  have hPm := Pmod_bound s X (Q0 M) (τ0 M h) α hQ1 hτ hsep
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hW : ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ≤ 10 * h * Real.log m := by
    refine le_trans (supD_W M ⌊h⌋₊ α) ?_
    have hF : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (by linarith)
    have hB : ((M + 2 * ⌊h⌋₊ : ℕ) : ℝ) ≤ 2 * m := by push_cast; linarith
    have hBpos : (0 : ℝ) < ((M + 2 * ⌊h⌋₊ : ℕ) : ℝ) := by
      have : 0 < M + 2 * ⌊h⌋₊ := by
        have : 0 < M := Nat.cast_pos.mp (hm ▸ hm0)
        omega
      exact_mod_cast this
    have hlog2 : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by linarith)
    have hlB : Real.log ((M + 2 * ⌊h⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log m := by
      calc _ ≤ Real.log (2 * m) := Real.log_le_log hBpos hB
        _ = Real.log 2 + Real.log m := Real.log_mul (by norm_num) hm0.ne'
        _ ≤ 2 * Real.log m := by linarith
    have hlB0 : 0 ≤ Real.log ((M + 2 * ⌊h⌋₊ : ℕ) : ℝ) := Real.log_natCast_nonneg _
    calc (4 * (⌊h⌋₊ : ℝ) + 1) * Real.log ((M + 2 * ⌊h⌋₊ : ℕ) : ℝ)
        ≤ (5 * h) * (2 * Real.log m) :=
          mul_le_mul (by linarith) hlB hlB0 (by linarith)
      _ = 10 * h * Real.log m := by ring
  have hsplitD : Dfun s X M h α =
      (Psum s X α - Pmod s X (Q0 M) (τ0 M h) α) * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α +
      Pmod s X (Q0 M) (τ0 M h) α * (Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α -
        Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) := by
    unfold Dfun; ring
  have hsecond : ‖Pmod s X (Q0 M) (τ0 M h) α‖ * ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α -
        Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α‖ ≤ 2 * h * m ^ (103/200 : ℝ) := by
    by_cases hz : Pmod s X (Q0 M) (τ0 M h) α = 0
    · rw [hz, norm_zero, zero_mul]; positivity
    · exact mul_le_mul (by linarith [hPm.1]) (hQd (hPm.2 hz)) (norm_nonneg _) (by linarith)
  have hfirst : ‖Psum s X α - Pmod s X (Q0 M) (τ0 M h) α‖ *
      ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ≤
        h * m ^ (-(1/250 : ℝ)) * (10 * h * Real.log m) :=
    mul_le_mul hPd hW (norm_nonneg _) (by positivity)
  have hlog : Real.log m ≤ m ^ (1/3000 : ℝ) / (1/3000) :=
    Real.log_le_rpow_div hm0.le (by norm_num)
  have hT1 : h * m ^ (-(1/250 : ℝ)) * (10 * h * Real.log m) ≤
      h ^ 2 * m ^ (-(1/300 : ℝ)) / 2 := by
    have he : m ^ (-(1/250 : ℝ)) * m ^ (1/3000 : ℝ) * m ^ (1/3000 : ℝ) = m ^ (-(1/300 : ℝ)) := by
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; norm_num
    have hl : 20 * Real.log m ≤ m ^ (1/3000 : ℝ) * m ^ (1/3000 : ℝ) := by nlinarith
    have hpa := Real.rpow_pos_of_pos hm0 (-(1/250 : ℝ))
    calc h * m ^ (-(1/250 : ℝ)) * (10 * h * Real.log m)
        = (h ^ 2 * m ^ (-(1/250 : ℝ))) * (10 * Real.log m) := by ring
      _ ≤ (h ^ 2 * m ^ (-(1/250 : ℝ))) * (m ^ (1/3000 : ℝ) * m ^ (1/3000 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = h ^ 2 * (m ^ (-(1/250 : ℝ)) * m ^ (1/3000 : ℝ) * m ^ (1/3000 : ℝ)) / 2 := by ring
      _ = h ^ 2 * m ^ (-(1/300 : ℝ)) / 2 := by rw [he]
  have hT2 : 2 * h * m ^ (103/200 : ℝ) ≤ h ^ 2 * m ^ (-(1/300 : ℝ)) / 2 := by
    have hpc := Real.rpow_pos_of_pos hm0 (103/200 : ℝ)
    have h150 : (4 : ℝ) ≤ m ^ (1/150 : ℝ) := le_trans (by linarith) (le_trans hL (hmono _ _ (by norm_num)))
    have hk : 4 * m ^ (103/200 : ℝ) ≤ h * m ^ (-(1/300 : ℝ)) := by
      calc 4 * m ^ (103/200 : ℝ) ≤ m ^ (103/200 : ℝ) * m ^ (1/150 : ℝ) := by nlinarith
        _ = m ^ (21/40 : ℝ) * m ^ (-(1/300 : ℝ)) := by
          rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; norm_num
        _ ≤ h * m ^ (-(1/300 : ℝ)) := mul_le_mul_of_nonneg_right hh0 (by positivity)
    calc 2 * h * m ^ (103/200 : ℝ) = (h / 2) * (4 * m ^ (103/200 : ℝ)) := by ring
      _ ≤ (h / 2) * (h * m ^ (-(1/300 : ℝ))) := mul_le_mul_of_nonneg_left hk (by linarith)
      _ = h ^ 2 * m ^ (-(1/300 : ℝ)) / 2 := by ring
  rw [hsplitD]
  calc _ ≤ ‖(Psum s X α - Pmod s X (Q0 M) (τ0 M h) α) * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ +
        ‖Pmod s X (Q0 M) (τ0 M h) α * (Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α -
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α)‖ := norm_add_le _ _
    _ ≤ h * m ^ (-(1/250 : ℝ)) * (10 * h * Real.log m) + 2 * h * m ^ (103/200 : ℝ) := by
        rw [norm_mul, norm_mul]; exact add_le_add hfirst hsecond
    _ ≤ h ^ 2 * m ^ (-(1/300 : ℝ)) / 2 + h ^ 2 * m ^ (-(1/300 : ℝ)) / 2 := add_le_add hT1 hT2
    _ = h ^ 2 * m ^ (-(1/300 : ℝ)) := by ring

-- @@ l1
theorem l1_dZ_sub (x y : ℝ) : dZ (x - y) ≤ dZ x + dZ y := by
  unfold dZ
  calc |x - y - ((round (x - y) : ℤ) : ℝ)| ≤ |x - y - ((round x - round y : ℤ) : ℝ)| :=
        round_le (x - y) (round x - round y)
    _ = |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _

theorem l1_dZ_measurable : Measurable dZ := by
  unfold dZ
  have hr : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    have : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((Int.floor (x + 1/2) : ℤ) : ℝ) := by
      funext x; rw [round_eq]
    rw [this]
    exact measurable_from_top.comp ((Int.measurable_floor).comp (measurable_id.add_const _))
  exact (measurable_id.sub hr).abs

theorem l1_frac_eq {Q q q' a a' : ℕ} (hq : q ∈ Finset.Icc 1 Q) (hq' : q' ∈ Finset.Icc 1 Q)
    (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (ha' : a' ∈ (Finset.range q').filter (fun a => a.Coprime q'))
    (hd : dZ ((a' : ℝ) / q' - (a : ℝ) / q) * ((Q : ℝ) ^ 2) < 1) : q = q' ∧ a = a' := by
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hq hq' ha ha'
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.1
  have hqpos' : (0 : ℝ) < q' := by exact_mod_cast hq'.1
  have hQq : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hq.2
    have h2 : (q' : ℝ) ≤ Q := by exact_mod_cast hq'.2
    nlinarith
  set r := round ((a' : ℝ) / q' - (a : ℝ) / q) with hr
  have hd2 : dZ ((a' : ℝ) / q' - (a : ℝ) / q) * ((q : ℝ) * q') < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hQq (abs_nonneg _)) hd
  unfold dZ at hd2
  rw [← hr] at hd2
  have hkey : |((a' * q - a * q' - r * q * q' : ℤ) : ℝ)| < 1 := by
    have : ((a' * q - a * q' - r * q * q' : ℤ) : ℝ) =
        ((a' : ℝ) / q' - (a : ℝ) / q - (r : ℝ)) * ((q : ℝ) * q') := by
      push_cast; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < q * q')]
    exact hd2
  have hz : (a' * q - a * q' - r * q * q' : ℤ) = 0 := by
    have : |(a' * q - a * q' - r * q * q' : ℤ)| < 1 := by exact_mod_cast hkey
    exact Int.abs_lt_one_iff.mp this
  have hr0 : r = 0 := by
    have h1 : (a' : ℤ) < q' := by exact_mod_cast ha'.1
    have h2 : (a : ℤ) < q := by exact_mod_cast ha.1
    have h3 : (1 : ℤ) ≤ q := by exact_mod_cast hq.1
    have h4 : (1 : ℤ) ≤ q' := by exact_mod_cast hq'.1
    have h5 : (0 : ℤ) ≤ a := by positivity
    have h6 : (0 : ℤ) ≤ a' := by positivity
    have hqq : (0 : ℤ) < q * q' := by positivity
    have e1 : (a : ℤ) * q' < q * q' := mul_lt_mul_of_pos_right h2 (by omega)
    have e2 : (a' : ℤ) * q < q' * q := mul_lt_mul_of_pos_right h1 (by omega)
    have e3 : (0 : ℤ) ≤ a * q' := by positivity
    have e4 : (0 : ℤ) ≤ a' * q := by positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r + 1 ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right this (le_of_lt hqq)]
    · have : 1 - r ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right this (le_of_lt hqq)]
  rw [hr0] at hz
  have heq : a' * q = a * q' := by
    have : (a' * q : ℤ) = a * q' := by linarith
    exact_mod_cast this
  have hdq : q ∣ q' := by
    have : q ∣ a * q' := ⟨a', by rw [← heq]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp ha.2) this)
  have hdq' : q' ∣ q := by
    have : q' ∣ a' * q := ⟨a, by rw [heq]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp ha'.2) this)
  have hqq : q = q' := Nat.dvd_antisymm hdq hdq'
  refine ⟨hqq, ?_⟩
  subst hqq
  have : a' * q = a * q := heq
  exact (Nat.eq_of_mul_eq_mul_right (by omega) this).symm

theorem l1_arcSum_sq (Q : ℕ) (τ β : ℝ) (f : ℝ → ℂ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) :
    ‖arcSum Q τ β f‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * ‖f (β - (a : ℝ) / q)‖ ^ 2 := by
  classical
  have hnn : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * ‖f (β - (a : ℝ) / q)‖ ^ 2 :=
    fun q _ => Finset.sum_nonneg fun a _ => by positivity
  by_cases hex : ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      dZ (β - (a : ℝ) / q) ≤ τ
  · obtain ⟨q0, hq0, a0, ha0, hd0⟩ := hex
    have huniq : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        dZ (β - (a : ℝ) / q) ≤ τ → q = q0 ∧ a = a0 := by
      intro q hq a ha hd
      have h := l1_frac_eq hq0 hq ha0 ha (by
        have e : (a : ℝ) / q - (a0 : ℝ) / q0 = (β - (a0 : ℝ) / q0) - (β - (a : ℝ) / q) := by ring
        rw [e]
        have := l1_dZ_sub (β - (a0 : ℝ) / q0) (β - (a : ℝ) / q)
        have hQ : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := by positivity
        calc dZ ((β - (a0 : ℝ) / q0) - (β - (a : ℝ) / q)) * (Q : ℝ) ^ 2
            ≤ (2 * τ) * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hQ
          _ < 1 := by linarith)
      exact ⟨h.1.symm, h.2.symm⟩
    have hval : arcSum Q τ β f = unitMean q0 a0 * f (β - (a0 : ℝ) / q0) := by
      unfold arcSum
      rw [Finset.sum_eq_single_of_mem q0 hq0]
      · rw [Finset.sum_eq_single_of_mem a0 ha0]
        · simp only [hd0, ↓reduceIte]
        · intro a ha hne
          simp only [ite_eq_right_iff]
          intro hd
          exact absurd (huniq q0 hq0 a ha hd).2 hne
      · intro q hq hne
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [ite_eq_right_iff]
        intro hd
        exact absurd (huniq q hq a ha hd).1 hne
    rw [hval, norm_mul, mul_pow]
    calc ‖unitMean q0 a0‖ ^ 2 * ‖f (β - (a0 : ℝ) / q0)‖ ^ 2
        ≤ ∑ a ∈ (Finset.range q0).filter (fun a => a.Coprime q0),
          ‖unitMean q0 a‖ ^ 2 * ‖f (β - (a : ℝ) / q0)‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ‖unitMean q0 a‖ ^ 2 * ‖f (β - (a : ℝ) / q0)‖ ^ 2)
            (fun a _ => by positivity) ha0
      _ ≤ _ := Finset.single_le_sum (f := fun q => ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖f (β - (a : ℝ) / q)‖ ^ 2) hnn hq0
  · simp only [not_exists, not_and, not_le] at hex
    have hval : arcSum Q τ β f = 0 := by
      unfold arcSum
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun a ha => ?_
      simp only [ite_eq_right_iff]
      intro hd
      exact absurd hd (not_le.mpr (hex q hq a ha))
    rw [hval, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg hnn

theorem l1_Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram_one (q : ℕ) : Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram q 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram_one]
    | succ k =>
      rw [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram_primePower p k 1 hp, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      have h1 : ¬ p ^ (k + 1) ∣ 1 := by
        intro h
        have := Nat.le_of_dvd one_pos h
        have h2 : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
        have := hp.two_le
        omega
      simp only [h1, ↓reduceIte]
      cases k with
      | zero => simp
      | succ m =>
        have h3 : ¬ p ^ (m + 1) ∣ 1 := by
          intro h
          have := Nat.le_of_dvd one_pos h
          have h2 : p ≤ p ^ (m + 1) := Nat.le_self_pow (by omega) p
          have := hp.two_le
          omega
        simp [h3]
  | coprime q r hq hr hqr iq ir =>
    rw [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr]
    push_cast
    ring

theorem l1_um_sum (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖unitMean q a‖ ^ 2 =
      ((ArithmeticFunction.moebius q : ℝ) ^ 2) / (Nat.totient q : ℝ) := by
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [Nat.coprime_comm]
  rw [Finset.sum_congr rfl (g := fun _ => ((ArithmeticFunction.moebius q : ℝ) ^ 2) / (Nat.totient q : ℝ) ^ 2)]
  · rw [Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
  · intro a ha
    rw [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.unitMean_eq_ram (Finset.mem_filter.mp ha).2, l1_Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.ram_one, norm_div, div_pow]
    congr 1
    · rw [Complex.norm_intCast, sq_abs]
    · rw [Complex.norm_natCast]

theorem l1_um_total (Q M : ℕ) (hQM : Q ≤ M) (hM : 2 ≤ M) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖unitMean q a‖ ^ 2 ≤
      12 * Real.log (M : ℝ) := by
  calc _ = ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℝ) ^ 2) / (Nat.totient q : ℝ) :=
        Finset.sum_congr rfl fun q hq => l1_um_sum q (Finset.mem_Icc.mp hq).1
    _ ≤ ∑ q ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius q : ℝ) ^ 2) / (Nat.totient q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hQM)
          (fun q _ _ => by positivity)
    _ ≤ _ := SingleN2sMain.sum_mu_sq_div_totient_le hM

theorem l1_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem l1_conj_phase (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem l1_phase_cont : Continuous phase := by
  unfold phase
  fun_prop

theorem l1_int_phase (n : ℤ) (b : ℝ) :
    (∫ x in (0:ℝ)..1, phase ((n : ℝ) * x + b)) = if n = 0 then phase b else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · have hc : (2 * (Real.pi : ℂ) * n * Complex.I) ≠ 0 := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have hfun : (fun x : ℝ => phase ((n : ℝ) * x + b)) =
        fun x : ℝ => phase b * Complex.exp ((2 * (Real.pi : ℂ) * n * Complex.I) * (x : ℂ)) := by
      funext x
      rw [add_comm, l1_phase_add]
      congr 1
      unfold phase
      congr 1
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * n * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring
    rw [h1]
    simp

theorem l1_parseval (S : Finset ℕ) (c : ℕ → ℂ) (e : ℤ) (he : e ≠ 0) (γ : ℝ) :
    (∫ x in (0:ℝ)..1, ‖∑ k ∈ S, c k * phase ((k : ℝ) * ((e : ℝ) * x + γ))‖ ^ 2) =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ x : ℝ, (((‖∑ k ∈ S, c k * phase ((k : ℝ) * ((e : ℝ) * x + γ))‖ ^ 2 : ℝ)) : ℂ) =
      ∑ k ∈ S, ∑ l ∈ S, c k * (starRingEnd ℂ) (c l) *
        phase ((((k : ℤ) - (l : ℤ)) * e : ℤ) * x + ((k : ℝ) - l) * γ) := by
    intro x
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, l1_conj_phase]
    have : phase ((((k : ℝ) - (l : ℝ)) * (e : ℝ)) * x + ((k : ℝ) - l) * γ) =
        phase ((k : ℝ) * ((e : ℝ) * x + γ)) * phase (-((l : ℝ) * ((e : ℝ) * x + γ))) := by
      rw [← l1_phase_add]
      congr 1
      ring
    rw [this]
    ring
  simp_rw [hpt]
  have hint : ∀ k l : ℕ, IntervalIntegrable (fun x : ℝ => c k * (starRingEnd ℂ) (c l) *
      phase ((((k : ℤ) - (l : ℤ)) * e : ℤ) * x + ((k : ℝ) - l) * γ)) MeasureTheory.volume 0 1 := by
    intro k l
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (l1_phase_cont.comp (by fun_prop))
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum S fun l _ =>
      continuous_const.mul (l1_phase_cont.comp (by fun_prop)))]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => hint k l)]
  rw [Finset.sum_eq_single_of_mem k hk]
  · rw [intervalIntegral.integral_const_mul, l1_int_phase]
    simp [Complex.mul_conj', phase]
  · intro l _ hl
    rw [intervalIntegral.integral_const_mul, l1_int_phase]
    have : ((k : ℤ) - (l : ℤ)) * e ≠ 0 := by
      apply mul_ne_zero _ he
      intro h
      apply hl
      have : (l : ℤ) = k := by linarith
      exact_mod_cast this
    simp [this]

theorem l1_psum_cont (s : Bool) (X : ℕ) : Continuous (Psum s X) := by
  unfold Psum primeSum
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (l1_phase_cont.comp (by fun_prop))

theorem l1_wsum_cont (A B : ℕ) : Continuous (Wsum A B) := by
  unfold Wsum
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (l1_phase_cont.comp (by fun_prop))

theorem l1_kernel_cont (X : ℕ) : Continuous (kernel X) := by
  unfold kernel
  exact continuous_finsetSum _ fun k _ => l1_phase_cont.comp (by fun_prop)

theorem l1_vW_cont (A B : ℕ) : Continuous (vW A B) := by
  unfold vW
  exact continuous_finsetSum _ fun k _ => l1_phase_cont.comp (by fun_prop)

theorem l1_arcSum_meas (Q : ℕ) (τ : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Measurable g) : Measurable (fun α => arcSum Q τ (g α) f) := by
  unfold arcSum
  refine Finset.measurable_sum _ fun q _ => Finset.measurable_sum _ fun a _ => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (l1_dZ_measurable.comp (hg.sub measurable_const)) measurable_const
  · exact measurable_const.mul (hf.measurable.comp (hg.sub measurable_const))

theorem l1_parseval_of (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (e : ℤ) (he : e ≠ 0) (γ : ℝ)
    (hF : ∀ x, F x = ∑ k ∈ S, c k * phase ((k : ℝ) * ((e : ℝ) * x + γ))) :
    (∫ x in (0:ℝ)..1, ‖F x‖ ^ 2) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  rw [← l1_parseval S c e he γ]
  congr 1
  funext x
  rw [hF x]

theorem l1_sgz (s : Bool) : sg s = (((if s then -1 else 1 : ℤ)) : ℝ) := by
  cases s <;> simp [sg]

theorem l1_sgz_ne (s : Bool) : (if s then -1 else 1 : ℤ) ≠ 0 := by
  cases s <;> simp

theorem l1_int_P (s : Bool) (X : ℕ) :
    (∫ x in (0:ℝ)..1, ‖Psum s X x‖ ^ 2) =
      ∑ k ∈ Finset.range (X + 1),
        ‖((Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight k : ℝ) : ℂ)‖ ^ 2 := by
  refine l1_parseval_of _ _ _ _ (l1_sgz_ne s) 0 fun x => ?_
  unfold Psum primeSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [l1_sgz s, add_zero]

theorem l1_int_W (A B : ℕ) :
    (∫ x in (0:ℝ)..1, ‖Wsum A B x‖ ^ 2) = ∑ m ∈ Finset.Icc A B, ‖((w m : ℝ) : ℂ)‖ ^ 2 := by
  refine l1_parseval_of _ _ _ 1 one_ne_zero 0 fun x => ?_
  unfold Wsum
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

theorem l1_int_kernel (s : Bool) (X : ℕ) (b : ℝ) :
    (∫ x in (0:ℝ)..1, ‖kernel X (sg s * x - b)‖ ^ 2) = (X : ℝ) + 1 := by
  rw [l1_parseval_of (fun x => kernel X (sg s * x - b)) (Finset.range (X + 1)) (fun _ => 1) _
    (l1_sgz_ne s) (-b) fun x => ?_]
  · simp
  · unfold kernel
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [l1_sgz s, one_mul, sub_eq_add_neg]

theorem l1_int_vW (A B : ℕ) (b : ℝ) :
    (∫ x in (0:ℝ)..1, ‖vW A B (x - b)‖ ^ 2) = ((Finset.Icc A B).card : ℝ) := by
  rw [l1_parseval_of (fun x => vW A B (x - b)) (Finset.Icc A B) (fun _ => 1) 1
    one_ne_zero (-b) fun x => ?_]
  · simp
  · unfold vW
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sub_eq_add_neg]

theorem l1_T3_cont (s : Bool) (X Q : ℕ) : Continuous (fun α : ℝ =>
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2) :=
  continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ =>
    continuous_const.mul (((l1_kernel_cont X).comp (by fun_prop)).norm.pow 2)

theorem l1_T4_cont (A B Q : ℕ) : Continuous (fun α : ℝ =>
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * ‖vW A B (α - (a : ℝ) / q)‖ ^ 2) :=
  continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ =>
    continuous_const.mul (((l1_vW_cont A B).comp (by fun_prop)).norm.pow 2)

theorem l1_int_T3 (s : Bool) (X Q : ℕ) :
    (∫ α in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2) =
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2) * ((X : ℝ) + 1) := by
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun a _ =>
      continuous_const.mul (((l1_kernel_cont X).comp (by fun_prop)).norm.pow 2))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun a _ => by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (((l1_kernel_cont X).comp (by fun_prop)).norm.pow 2))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_const_mul, l1_int_kernel]

theorem l1_int_T4 (A B Q : ℕ) :
    (∫ α in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 * ‖vW A B (α - (a : ℝ) / q)‖ ^ 2) =
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2) * ((Finset.Icc A B).card : ℝ) := by
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun a _ =>
      continuous_const.mul (((l1_vW_cont A B).comp (by fun_prop)).norm.pow 2))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun a _ => by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (((l1_vW_cont A B).comp (by fun_prop)).norm.pow 2))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_const_mul, l1_int_vW]

theorem l1_I1 (X M : ℕ) (hXM : X ≤ M) :
    ∑ k ∈ Finset.range (X + 1),
        ‖((Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight k : ℝ) : ℂ)‖ ^ 2 ≤
      ((X : ℝ) + 1) * (Real.log (M : ℝ)) ^ 2 := by
  have hb : ∀ k ∈ Finset.range (X + 1),
      ‖((Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight k : ℝ) : ℂ)‖ ^ 2 ≤
        (Real.log (M : ℝ)) ^ 2 := by
    intro k hk
    have hkM : k ≤ M := by have := Finset.mem_range.mp hk; omega
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight
    split_ifs with hp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hp.one_le
      have h0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
      have h1 : Real.log (k : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hkM)
      exact pow_le_pow_left₀ h0 h1 2
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  calc _ ≤ ∑ _k ∈ Finset.range (X + 1), (Real.log (M : ℝ)) ^ 2 := Finset.sum_le_sum hb
    _ = _ := by simp

theorem l1_I2 (A B M : ℕ) (hBM : B ≤ M * M) :
    ∑ m ∈ Finset.Icc A B, ‖((w m : ℝ) : ℂ)‖ ^ 2 ≤
      ((Finset.Icc A B).card : ℝ) * (2 * Real.log (M : ℝ)) ^ 2 := by
  have hb : ∀ m ∈ Finset.Icc A B, ‖((w m : ℝ) : ℂ)‖ ^ 2 ≤ (2 * Real.log (M : ℝ)) ^ 2 := by
    intro m hm
    have hmM : m ≤ M * M := le_trans (Finset.mem_Icc.mp hm).2 hBM
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold w
    split_ifs with hp
    · have hk1 : (1 : ℝ) ≤ m := by exact_mod_cast hp.one_le
      have h0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hk1
      have h1 : Real.log (m : ℝ) ≤ 2 * Real.log (M : ℝ) := by
        have : Real.log (m : ℝ) ≤ Real.log ((M : ℝ) * M) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hmM)
        have hM0 : (0 : ℝ) < M := by
          have : 1 ≤ M * M := le_trans hp.one_le hmM
          have : 0 < M := by
            rcases Nat.eq_zero_or_pos M with h | h
            · simp [h] at this
            · exact h
          exact_mod_cast this
        rw [Real.log_mul hM0.ne' hM0.ne'] at this
        linarith
      exact pow_le_pow_left₀ h0 h1 2
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  calc _ ≤ ∑ _k ∈ Finset.Icc A B, (2 * Real.log (M : ℝ)) ^ 2 := Finset.sum_le_sum hb
    _ = _ := by simp

theorem Dfun_measurable (s : Bool) (X M : ℕ) (h : ℝ) : Measurable (Dfun s X M h) := by
  have h1 := (l1_psum_cont s X).measurable
  have h2 := (l1_wsum_cont (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)).measurable
  have h3 : Measurable (Pmod s X (Q0 M) (τ0 M h)) :=
    l1_arcSum_meas _ _ _ (l1_kernel_cont X) (fun α => sg s * α) (measurable_const.mul measurable_id)
  have h4 : Measurable (Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h)) :=
    l1_arcSum_meas _ _ _ (l1_vW_cont _ _) id measurable_id
  exact (h1.mul h2).sub (h3.mul h4)

/-- L1 norm of the difference function. -/
theorem L1D : ∃ C M0 : ℝ, 0 < C ∧ ∀ (M : ℕ) (h : ℝ) (X : ℕ) (s : Bool), M0 ≤ (M : ℝ) →
    (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
    (∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖) ≤ C * h * (Real.log M) ^ 2 := by
  refine ⟨60, 100, by norm_num, ?_⟩
  intro M h X s hM hlow hup hX
  have hMpos : (0 : ℝ) < M := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hh1 : 1 ≤ h := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hlow
  have hL : 1 ≤ Real.log (M : ℝ) := by
    rw [Real.le_log_iff_exp_le hMpos]
    have := Real.exp_one_lt_d9
    linarith
  have hf_le : ((⌊h⌋₊ : ℕ) : ℝ) ≤ h := Nat.floor_le (by linarith)
  have h2f : 2 * ⌊h⌋₊ ≤ M := by
    have : ((2 * ⌊h⌋₊ : ℕ) : ℝ) ≤ M := by push_cast; linarith
    exact_mod_cast this
  have hXM : X ≤ M := by
    have : (X : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM100 : 100 ≤ M := by exact_mod_cast hM
  have hcard : ((Finset.Icc (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)).card : ℝ) ≤ 5 * h := by
    have : (Finset.Icc (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)).card ≤ 4 * ⌊h⌋₊ + 1 := by
      simp only [Nat.card_Icc]; omega
    have : ((Finset.Icc (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)).card : ℝ) ≤ 4 * (⌊h⌋₊ : ℝ) + 1 := by
      exact_mod_cast this
    linarith
  have hBM : M + 2 * ⌊h⌋₊ ≤ M * M := by nlinarith
  -- arc parameters
  set m := (M : ℝ) ^ (1/200 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hQm : ((Q0 M : ℕ) : ℝ) ≤ m := Nat.floor_le hm0
  have hmM : m ≤ M := by
    calc m ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = M := Real.rpow_one _
  have hQM : Q0 M ≤ M := by
    have : ((Q0 M : ℕ) : ℝ) ≤ M := le_trans hQm hmM
    exact_mod_cast this
  have hsep : 2 * τ0 M h * ((Q0 M : ℕ) : ℝ) ^ 2 < 1 := by
    have hm3 : m ^ 3 = (M : ℝ) ^ (3/200 : ℝ) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      norm_num
    have hsplit : (M : ℝ) ^ (21/40 : ℝ) = (M : ℝ) ^ (3/200 : ℝ) * (M : ℝ) ^ (102/200 : ℝ) := by
      rw [← Real.rpow_add hMpos]
      norm_num
    have hbig : (10 : ℝ) ≤ (M : ℝ) ^ (102/200 : ℝ) := by
      have e1 : (M : ℝ) ^ (1/2 : ℝ) ≤ (M : ℝ) ^ (102/200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      have e2 : (100 : ℝ) ^ (1/2 : ℝ) ≤ (M : ℝ) ^ (1/2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hM (by norm_num)
      have e3 : (100 : ℝ) ^ (1/2 : ℝ) = 10 := by
        rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hMh : (M : ℝ) ^ (21/40 : ℝ) ≤ h :=
      le_trans (Real.rpow_le_rpow hMpos.le (by linarith) (by norm_num)) hlow
    have hm3pos : 0 ≤ (M : ℝ) ^ (3/200 : ℝ) := by positivity
    have hkey : 2 * m ^ 3 < h := by
      rw [hm3]
      nlinarith
    have hhpos : 0 < h := by linarith
    have hQ2 : ((Q0 M : ℕ) : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hQm 2
    unfold τ0
    rw [← hm]
    calc 2 * (m / h) * ((Q0 M : ℕ) : ℝ) ^ 2 ≤ 2 * (m / h) * m ^ 2 :=
          mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = 2 * m ^ 3 / h := by ring
      _ < 1 := by rw [div_lt_one hhpos]; exact hkey
  have hU := l1_um_total (Q0 M) M hQM (by omega)
  have hU0 : 0 ≤ ∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => by positivity
  -- pointwise bound
  have hpt : ∀ α : ℝ, ‖Dfun s X M h α‖ ≤
      (‖Psum s X α‖ ^ 2 + ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2 +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (α - (a : ℝ) / q)‖ ^ 2)) / 2 := by
    intro α
    have e1 := l1_arcSum_sq (Q0 M) (τ0 M h) (sg s * α) (kernel X) hsep
    have e2 := l1_arcSum_sq (Q0 M) (τ0 M h) α (vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)) hsep
    unfold Dfun Pmod Qmod
    calc _ ≤ ‖Psum s X α * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ +
          ‖arcSum (Q0 M) (τ0 M h) (sg s * α) (kernel X) *
            arcSum (Q0 M) (τ0 M h) α (vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊))‖ := norm_sub_le _ _
      _ = ‖Psum s X α‖ * ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ +
          ‖arcSum (Q0 M) (τ0 M h) (sg s * α) (kernel X)‖ *
            ‖arcSum (Q0 M) (τ0 M h) α (vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊))‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ _ := by
          nlinarith [sq_nonneg (‖Psum s X α‖ - ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖),
            sq_nonneg (‖arcSum (Q0 M) (τ0 M h) (sg s * α) (kernel X)‖ -
              ‖arcSum (Q0 M) (τ0 M h) α (vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊))‖)]
  have c1 : Continuous (fun α => ‖Psum s X α‖ ^ 2) := (l1_psum_cont s X).norm.pow 2
  have c2 : Continuous (fun α => ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2) :=
    (l1_wsum_cont _ _).norm.pow 2
  have c3 := l1_T3_cont s X (Q0 M)
  have c4 := l1_T4_cont (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M)
  have c12 : Continuous (fun α => ‖Psum s X α‖ ^ 2 + ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2) := c1.add c2
  have c123 : Continuous (fun α => ‖Psum s X α‖ ^ 2 + ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2 +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2)) := c12.add c3
  have hHint := ((c123.add c4).div_const 2).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have hmono : (∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖) ≤ ∫ α in (0:ℝ)..1,
      (‖Psum s X α‖ ^ 2 + ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2 +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (α - (a : ℝ) / q)‖ ^ 2)) / 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun α => norm_nonneg _) hHint.1
      (Filter.Eventually.of_forall hpt)
  have hsplit : (∫ α in (0:ℝ)..1,
      (‖Psum s X α‖ ^ 2 + ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2 +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (α - (a : ℝ) / q)‖ ^ 2)) / 2) =
      ((∫ α in (0:ℝ)..1, ‖Psum s X α‖ ^ 2) +
        (∫ α in (0:ℝ)..1, ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α‖ ^ 2) +
        (∫ α in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖kernel X (sg s * α - (a : ℝ) / q)‖ ^ 2) +
        (∫ α in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖unitMean q a‖ ^ 2 * ‖vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (α - (a : ℝ) / q)‖ ^ 2)) / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (c123.intervalIntegrable 0 1) (c4.intervalIntegrable 0 1),
      intervalIntegral.integral_add (c12.intervalIntegrable 0 1) (c3.intervalIntegrable 0 1),
      intervalIntegral.integral_add (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1)]
  rw [hsplit, l1_int_P, l1_int_W, l1_int_T3, l1_int_T4] at hmono
  have a1 := l1_I1 X M hXM
  have a2 := l1_I2 (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) M hBM
  set U := ∑ q ∈ Finset.Icc 1 (Q0 M), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖unitMean q a‖ ^ 2 with hUdef
  set K := ((Finset.Icc (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)).card : ℝ) with hK
  set L := Real.log (M : ℝ) with hLdef
  have hX1 : (X : ℝ) + 1 ≤ 2 * h := by linarith
  have hX0 : (0 : ℝ) ≤ (X : ℝ) + 1 := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hLL : L ≤ L ^ 2 := by nlinarith
  have b1 : ((X : ℝ) + 1) * L ^ 2 ≤ 2 * h * L ^ 2 :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  have b2 : K * (2 * L) ^ 2 ≤ 5 * h * (4 * L ^ 2) := by
    rw [mul_pow]; norm_num
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have b3 : U * ((X : ℝ) + 1) ≤ 12 * L ^ 2 * (2 * h) :=
    mul_le_mul (le_trans hU (by linarith)) hX1 hX0 (by positivity)
  have b4 : U * K ≤ 12 * L ^ 2 * (5 * h) :=
    mul_le_mul (le_trans hU (by linarith)) hcard hK0 (by positivity)
  have hh0 : 0 ≤ h * L ^ 2 := by positivity
  nlinarith

-- @@ energy
theorem energy_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem energy_norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem energy_conj_phase (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem energy_phase_int (N : ℤ) (y : ℝ) : phase (y + (N : ℝ)) = phase y := by
  rw [energy_phase_add]
  have h : phase (N : ℝ) = 1 := by
    unfold phase
    rw [show (((2 * Real.pi * (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (N : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I N
  rw [h, mul_one]

theorem energy_norm_K (M d : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ d ≤ M) (α : ℝ) :
    ‖Kfun M d B α‖ = ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * (2 * α))‖ := by
  have hK : Kfun M d B α = phase (-((M : ℝ) * α)) *
      (starRingEnd ℂ) (∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * (2 * α))) := by
    unfold Kfun
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [energy_conj_phase, ← energy_phase_add, Nat.cast_sub (hB r hr)]
    congr 1
    push_cast
    ring
  rw [hK, norm_mul, energy_norm_phase, one_mul, Complex.norm_conj]

theorem energy_periodic (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ α in (0:ℝ)..1, f (2 * α)) = ∫ α in (0:ℝ)..1, f α := by
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    show (2:ℝ) * 0 = 0 by norm_num, show (2:ℝ) * 1 = 2 by norm_num]
  have h1 : (∫ x in (0:ℝ)..2, f x) = (∫ x in (0:ℝ)..1, f x) + ∫ x in (1:ℝ)..2, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : (∫ x in (1:ℝ)..2, f x) = ∫ x in (0:ℝ)..1, f x := by
    have := hp.intervalIntegral_add_eq 1 0
    rw [show (1:ℝ) + 1 = 2 by norm_num, zero_add] at this
    exact this
  rw [h1, h2, smul_eq_mul]
  ring

theorem energy_g_cont (d p : ℕ) (B : Finset ℕ) :
    Continuous (fun β : ℝ => ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p) := by
  unfold phase
  fun_prop

theorem energy_g_per (d p : ℕ) (B : Finset ℕ) :
    Function.Periodic (fun β : ℝ => ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p) 1 := by
  intro β
  simp only
  congr 2
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [show -((r ^ d : ℕ) : ℝ) * (β + 1) =
      -((r ^ d : ℕ) : ℝ) * β + (((-((r ^ d : ℕ) : ℤ)) : ℤ) : ℝ) by push_cast; ring]
  exact energy_phase_int _ _

theorem energy_reduce (M d p : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ d ≤ M) :
    (∫ α in (0:ℝ)..1, ‖Kfun M d B α‖ ^ p) =
      ∫ β in (0:ℝ)..1, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p := by
  simp_rw [energy_norm_K M d B hB]
  exact energy_periodic _ (energy_g_cont d p B) (energy_g_per d p B)

theorem energy_moment (d : ℕ) (hd : 0 < d) (B : Finset ℕ) (p : ℕ) :
    PrimePowerShift.moment B d p =
      ∫ β in (0:ℝ)..1, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p := by
  unfold PrimePowerShift.moment PrimePowerShift.shifts
  refine intervalIntegral.integral_congr (fun β _ => ?_)
  rw [Finset.sum_image (fun x _ y _ h =>
    Nat.pow_left_injective hd.ne' (Int.ofNat_inj.mp (neg_inj.mp h)))]
  congr 2
  refine Finset.sum_congr rfl (fun r _ => ?_)
  unfold phase
  congr 1
  push_cast
  ring

theorem energy_triv (d p m : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 m) :
    (∫ β in (0:ℝ)..1, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p) ≤ (m : ℝ) ^ p := by
  have hc : (B.card : ℝ) ≤ m := by
    have h := Finset.card_le_card hB
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hs : ∀ β : ℝ, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ≤ (m : ℝ) := by
    intro β
    refine (norm_sum_le _ _).trans ?_
    have he : ∑ r ∈ B, ‖phase (-((r ^ d : ℕ) : ℝ) * β)‖ = (B.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun r _ => energy_norm_phase _), Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [he]
    exact hc
  have hpt : ∀ β ∈ Set.uIoc (0:ℝ) 1,
      ‖‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p‖ ≤ (m : ℝ) ^ p := by
    intro β _
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs β) p
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have h3 : (m : ℝ) ^ p * |(1:ℝ) - 0| = (m : ℝ) ^ p := by
    rw [sub_zero, abs_one, mul_one]
  rw [h3] at h2
  exact (Real.le_norm_self _).trans h2

theorem energy_half (d : ℕ) (hd : 3 ≤ d) : d ≤ 2 * PrimePowerShift.half d := by
  unfold PrimePowerShift.half
  split_ifs
  · omega
  · omega
  · have : 2 * d ≤ d * (d + 1) := by nlinarith
    omega

theorem energy_two_int (M : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ 2 ≤ M) :
    (∫ α in (0:ℝ)..1, ‖Kfun M 2 B α‖ ^ (2 * 2)) ≤
      (KcSq.addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) := by
  set T := B.image (fun x : ℕ => 2 * x ^ 2) with hT
  have hinj : ∀ x ∈ B, ∀ y ∈ B, 2 * x ^ 2 = 2 * y ^ 2 → x = y := fun x _ y _ h =>
    Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0) (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
  have hpt : ∀ α : ℝ, ‖Kfun M 2 B α‖ ^ (2 * 2) =
      (fun t : AddCircle (1:ℝ) => ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4) (α : AddCircle (1:ℝ)) := by
    intro α
    show _ = ‖KcSq.kPoly T (fun _ => (1:ℂ)) (α : AddCircle (1:ℝ))‖ ^ 4
    rw [energy_norm_K M 2 B hB α]
    unfold KcSq.kPoly
    rw [hT, Finset.sum_image hinj]
    show _ ^ 4 = _
    congr 2
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [one_mul, fourier_coe_apply]
    unfold phase
    congr 1
    push_cast
    ring
  have hI : (∫ α in (0:ℝ)..1, ‖Kfun M 2 B α‖ ^ (2 * 2)) =
      ∫ t, ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4 ∂AddCircle.haarAddCircle := by
    rw [intervalIntegral.integral_congr (g := fun α : ℝ =>
      (fun t : AddCircle (1:ℝ) => ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4) (α : AddCircle (1:ℝ)))
      (fun α _ => hpt α)]
    have := AddCircle.intervalIntegral_preimage (1:ℝ) 0
      (fun t : AddCircle (1:ℝ) => ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4)
    rw [zero_add] at this
    rw [this, AddCircle.volume_eq_smul_haarAddCircle, MeasureTheory.integral_smul_measure]
    simp
  rw [hI]
  exact KcSq.kPoly_fourth_moment T _ (fun _ _ => by simp)

/-- Moment bound for the dual polynomial (Hua / Vinogradov for d at least 3, squares for d = 2). -/
theorem energyK : ∀ d : ℕ, 2 ≤ d → ∃ j : ℕ, 1 ≤ j ∧ ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
    ∀ (M m : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 m → (∀ r ∈ B, 2 * r ^ d ≤ M) →
      (∫ α in (0:ℝ)..1, ‖Kfun M d B α‖ ^ (2 * j)) ≤
        C * ((m : ℝ) + 1) ^ ((2 * j : ℝ) - d + u) := by
  intro d hd
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · obtain rfl : d = 2 := by omega
    refine ⟨2, by norm_num, fun u hu => ?_⟩
    obtain ⟨C0, hC0, HE⟩ := KcSq.square_energy_bound hu
    refine ⟨C0, hC0, ?_⟩
    intro M m B hBm hB
    have hB' : B ⊆ Finset.Icc 1 (m + 1) := hBm.trans (Finset.Icc_subset_Icc le_rfl (by omega))
    have hE := HE (m + 1) B (by omega) hB'
    have hc : (B.card : ℝ) ≤ (m : ℝ) + 1 := by
      have := Finset.card_le_card hBm
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      have : (B.card : ℝ) ≤ m := by exact_mod_cast this
      linarith
    have hc2 : (B.card : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
    have h0 : 0 ≤ C0 * ((m : ℝ) + 1) ^ u := by positivity
    push_cast at hE
    calc (∫ α in (0:ℝ)..1, ‖Kfun M 2 B α‖ ^ (2 * 2))
        ≤ C0 * ((m : ℝ) + 1) ^ u * (B.card : ℝ) ^ 2 := (energy_two_int M B hB).trans hE
      _ ≤ C0 * ((m : ℝ) + 1) ^ u * ((m : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hc2 h0
      _ = C0 * (((m : ℝ) + 1) ^ u * ((m : ℝ) + 1) ^ ((2:ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
          ring
      _ = _ := by
          rw [← Real.rpow_add (by positivity)]
          congr 2
          push_cast
          ring
  · have hdj := energy_half d hd3
    refine ⟨PrimePowerShift.half d, by omega, fun u hu => ?_⟩
    obtain ⟨C, hC, hev⟩ := PrimePowerVM.all_moment_bounds PrimePowerVM.critical_all d hd3 u hu
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
    refine ⟨C + (N0 : ℝ) ^ (2 * PrimePowerShift.half d), by positivity, ?_⟩
    intro M m B hBm hB
    rw [energy_reduce M d (2 * PrimePowerShift.half d) B hB]
    have he : 0 ≤ (2 * (PrimePowerShift.half d : ℝ)) - d + u := by
      have : (d : ℝ) ≤ 2 * (PrimePowerShift.half d : ℝ) := by exact_mod_cast hdj
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      linarith
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ ((2 * (PrimePowerShift.half d : ℝ)) - d + u) :=
      Real.one_le_rpow hm1 he
    have hNp : 0 ≤ (N0 : ℝ) ^ (2 * PrimePowerShift.half d) := by positivity
    by_cases hm : N0 ≤ m
    · have hmo := hN0 m hm B hBm
      rw [energy_moment d (by omega) B] at hmo
      have hmono : (m : ℝ) ^ (((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u) ≤
          ((m : ℝ) + 1) ^ ((2 * (PrimePowerShift.half d : ℝ)) - d + u) := by
        rw [show (((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u) =
          (2 * (PrimePowerShift.half d : ℝ)) - d + u by push_cast; ring]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) he
      calc _ ≤ C * (m : ℝ) ^ (((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u) := hmo
        _ ≤ C * ((m : ℝ) + 1) ^ ((2 * (PrimePowerShift.half d : ℝ)) - d + u) :=
          mul_le_mul_of_nonneg_left hmono hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have ht := energy_triv d (2 * PrimePowerShift.half d) m B hBm
      have hN : (m : ℝ) ^ (2 * PrimePowerShift.half d) ≤ (N0 : ℝ) ^ (2 * PrimePowerShift.half d) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m ≤ N0)) _
      calc _ ≤ (N0 : ℝ) ^ (2 * PrimePowerShift.half d) := ht.trans hN
        _ ≤ (C + (N0 : ℝ) ^ (2 * PrimePowerShift.half d)) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

-- @@ mainterm
theorem mainterm_pow (M : ℝ) (hM : 0 ≤ M) (k : ℕ) :
    M ^ ((k : ℝ) / 2000) = (M ^ (1/2000 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; congr 1; ring

set_option maxHeartbeats 1000000 in
theorem mainterm_aux : ∃ M0 : ℝ, ∀ (M : ℕ) (h : ℝ) (X : ℕ) (s : Bool) (n : ℕ),
    M0 ≤ (M : ℝ) → (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
    (M : ℝ) - h / 4 ≤ (n : ℝ) → n ≤ M → Even n →
    ‖(∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
        Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α * phase (-((n : ℝ) * α))) -
      (X : ℂ) * ((S n : ℝ) : ℂ)‖ ≤ h * (M : ℝ) ^ (-(1/1000 : ℝ)) := by
  obtain ⟨C1, hC1, hSle⟩ := S_le
  obtain ⟨C2', hC2', hT⟩ := sing_trunc
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 3 * (C1 + 1) + 18 * C2' ^ 2 + 2 := ⟨_, rfl⟩
  have hL2 : 2 < L := by rw [hL]; nlinarith [sq_nonneg C2']
  refine ⟨L ^ 2000 + 3, ?_⟩
  intro M h X s n hM0 hh1 hh2 hX hn1 hnM hne
  have hMpos : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hL2000 : (0:ℝ) ≤ L ^ 2000 := by positivity
  have hM1 : (1:ℝ) ≤ M := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (M:ℝ) ^ (1/2000 : ℝ) := ⟨_, rfl⟩
  have huL : L ≤ u := by
    have e : L = (L ^ 2000) ^ (1/2000:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [e, hu]; exact Real.rpow_le_rpow hL2000 (by linarith) (by norm_num)
  have hM3 : (3:ℝ) ≤ M := by linarith
  clear hM0 hL2000
  have hu2' : 2 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  have hu10 : (M:ℝ) ^ (1/200:ℝ) = u ^ 10 := by
    rw [hu, ← mainterm_pow _ hMpos]; norm_num
  have hu2 : (M:ℝ) ^ (1/1000:ℝ) = u ^ 2 := by
    rw [hu, ← mainterm_pow _ hMpos]; norm_num
  have hneg : (M:ℝ) ^ (-(1/1000:ℝ)) = (u ^ 2)⁻¹ := by rw [Real.rpow_neg hMpos, hu2]
  have hu50 : u ^ 50 ≤ h := by
    have a1 : u ^ 50 ≤ (M:ℝ) ^ (21/40:ℝ) := by
      rw [hu, ← mainterm_pow _ hMpos]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have a2 : (M:ℝ) ^ (21/40:ℝ) ≤ (2 * (M:ℝ)) ^ (21/40:ℝ) :=
      Real.rpow_le_rpow hMpos (by linarith) (by norm_num)
    linarith
  have upow : ∀ a b : ℕ, a ≤ b → u ^ a ≤ u ^ b := fun a b hab => pow_le_pow_right₀ hu1 hab
  have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hu50
  -- arc parameters
  have hQdef : Q0 M = ⌊u ^ 10⌋₊ := by unfold Q0; rw [hu10]
  have hτdef : τ0 M h = u ^ 10 / h := by unfold τ0; rw [hu10]
  have hQ1 : 1 ≤ Q0 M := by
    rw [hQdef, Nat.one_le_floor_iff]; exact one_le_pow₀ hu1
  have hQle : (Q0 M : ℝ) ≤ u ^ 10 := by
    rw [hQdef]; exact Nat.floor_le (by positivity)
  have hQge : u ^ 10 - 1 < (Q0 M : ℝ) := by
    rw [hQdef]; have := Nat.lt_floor_add_one (u ^ 10); linarith
  have hQ0 : (0:ℝ) ≤ (Q0 M : ℝ) := Nat.cast_nonneg _
  have hτ : 0 < τ0 M h := by rw [hτdef]; positivity
  have h30 : 2 * u ^ 30 < h := by
    have := upow 31 50 (by norm_num)
    have e : u ^ 31 = u * u ^ 30 := by ring
    have : 0 < u ^ 30 := by positivity
    nlinarith
  have hsep : 2 * τ0 M h * (Q0 M : ℝ) ^ 2 < 1 := by
    rw [hτdef, show 2 * (u ^ 10 / h) * (Q0 M : ℝ) ^ 2 = (2 * u ^ 10 * (Q0 M : ℝ) ^ 2) / h by ring,
      div_lt_one hhpos]
    have hq2 : (Q0 M : ℝ) ^ 2 ≤ (u ^ 10) ^ 2 := pow_le_pow_left₀ hQ0 hQle 2
    have : 2 * u ^ 10 * (Q0 M : ℝ) ^ 2 ≤ 2 * u ^ 30 := by
      have e : u ^ 30 = u ^ 10 * (u ^ 10) ^ 2 := by ring
      rw [e]; have : 0 < u ^ 10 := by positivity
      nlinarith
    linarith
  have hτ2 : τ0 M h ≤ 1/2 := by
    rw [hτdef, div_le_iff₀ hhpos]
    have := upow 10 30 (by norm_num)
    linarith
  -- integer constraints
  set F := ⌊h⌋₊ with hF
  have hXF : X ≤ F := Nat.le_floor hX
  have hFle : (F : ℝ) ≤ h := Nat.floor_le hhpos.le
  have hFge : h - 1 < (F : ℝ) := by have := Nat.lt_floor_add_one h; linarith
  have h2F : 2 * F ≤ M := by
    have : (2 * F : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hh4 : (4:ℝ) / 3 ≤ h := by
    have := upow 1 50 (by norm_num); rw [pow_one] at this; linarith
  have hMF : M ≤ n + F := by
    have : (M : ℝ) ≤ n + F := by linarith
    exact_mod_cast this
  have hA : M - 2 * F + X ≤ n := by omega
  have hB : n + X ≤ M + 2 * F := by omega
  have hn2 : 2 ≤ n := by
    have : (2:ℝ) ≤ n := by
      linarith
    exact_mod_cast this
  rw [coef_model s X (M - 2 * F) (M + 2 * F) (Q0 M) n (τ0 M h) hQ1 hτ hsep]
  have hI := Ikern_close s X (M - 2 * F) (M + 2 * F) n (τ0 M h) hA hB hτ hτ2
  set I := Ikern s X (M - 2 * F) (M + 2 * F) (τ0 M h) n
  rw [hτdef, one_div_div] at hI
  set T := Tr (Q0 M) n
  have hnu : (n : ℝ) ^ (1/1000:ℝ) ≤ u ^ 2 := by
    rw [← hu2]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnM) (by norm_num)
  have hSn : S n ≤ C1 * u ^ 2 := by
    have := hSle n (by omega)
    have : C1 * (n : ℝ) ^ (1/1000:ℝ) ≤ C1 * u ^ 2 := mul_le_mul_of_nonneg_left hnu hC1.le
    linarith
  have hS0 : 0 ≤ S n := le_trans (by linarith [C2_pos]) (S_ge n)
  have hsq : 3 * C2' * u ^ 4 ≤ Real.sqrt (Q0 M : ℝ) := by
    rw [Real.le_sqrt (by positivity) hQ0]
    have hu2L : 18 * C2' ^ 2 ≤ u ^ 2 := by
      have := upow 1 2 (by norm_num); rw [pow_one] at this
      nlinarith [sq_nonneg C2']
    have h8 : 0 < u ^ 8 := by positivity
    have e1 : (3 * C2' * u ^ 4) ^ 2 = 9 * C2' ^ 2 * u ^ 8 := by ring
    have e2 : u ^ 10 = u ^ 8 * u ^ 2 := by ring
    have h10 : 2 ≤ u ^ 10 := by have := upow 1 10 (by norm_num); rw [pow_one] at this; linarith
    have k : 9 * C2' ^ 2 * u ^ 8 ≤ (u ^ 2 / 2) * u ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h8.le
    rw [e1]
    have k2 : (u ^ 2 / 2) * u ^ 8 = u ^ 10 / 2 := by ring
    linarith
  have hsqpos : 0 < Real.sqrt (Q0 M : ℝ) := by
    have : (0:ℝ) < 3 * C2' * u ^ 4 := by positivity
    linarith
  have hTS : ‖T - ((S n : ℝ) : ℂ)‖ ≤ 1 / (3 * u ^ 2) := by
    have := hT n (Q0 M) hn2 hne hQ1
    refine le_trans this ?_
    rw [div_le_div_iff₀ hsqpos (by positivity)]
    have : C2' * (n : ℝ) ^ (1/1000:ℝ) ≤ C2' * u ^ 2 := mul_le_mul_of_nonneg_left hnu hC2'.le
    have : C2' * (n : ℝ) ^ (1/1000:ℝ) * (3 * u ^ 2) ≤ C2' * u ^ 2 * (3 * u ^ 2) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    have e : C2' * u ^ 2 * (3 * u ^ 2) = 3 * C2' * u ^ 4 := by ring
    linarith
  have hinv : 1 / (3 * u ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := one_le_pow₀ (n := 2) hu1; linarith
  have hTn : ‖T‖ ≤ C1 * u ^ 2 + 1 := by
    have e : T = ((S n : ℝ) : ℂ) + (T - ((S n : ℝ) : ℂ)) := by ring
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    linarith
  have hTn' : C1 * u ^ 2 + 1 ≤ (C1 + 1) * u ^ 2 := by
    have := one_le_pow₀ (n := 2) hu1; nlinarith
  have hK : 3 * (C1 + 1) ≤ u := by linarith [sq_nonneg C2']
  have hu4 : 0 < u ^ 4 := by positivity
  -- three pieces
  have P1 : ‖T‖ * ‖I - ((X : ℂ) + 1)‖ ≤ h / (3 * u ^ 2) := by
    have a : ‖T‖ * ‖I - ((X : ℂ) + 1)‖ ≤ (C1 * u ^ 2 + 1) * (h / u ^ 10) :=
      mul_le_mul hTn hI (norm_nonneg _) (by positivity)
    refine le_trans a ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have u6 : u ≤ u ^ 6 := by have := upow 1 6 (by norm_num); rwa [pow_one] at this
    have e : u ^ 10 = u ^ 6 * u ^ 4 := by ring
    have b : (C1 * u ^ 2 + 1) * (3 * u ^ 2) ≤ 3 * (C1 + 1) * u ^ 4 := by nlinarith
    have c : 3 * (C1 + 1) * u ^ 4 ≤ u ^ 10 := by rw [e]; nlinarith
    nlinarith
  have P2 : ‖T‖ ≤ h / (3 * u ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have u5 : u ^ 5 ≤ h := le_trans (upow 5 50 (by norm_num)) hu50
    have e : u ^ 5 = u * u ^ 4 := by ring
    have b : ‖T‖ * (3 * u ^ 2) ≤ (C1 + 1) * u ^ 2 * (3 * u ^ 2) :=
      mul_le_mul_of_nonneg_right (le_trans hTn hTn') (by positivity)
    nlinarith
  have P3 : (X : ℝ) * ‖T - ((S n : ℝ) : ℂ)‖ ≤ h * (1 / (3 * u ^ 2)) :=
    mul_le_mul hX hTS (norm_nonneg _) hhpos.le
  have e : T * I - (X : ℂ) * ((S n : ℝ) : ℂ) =
      T * (I - ((X : ℂ) + 1)) + T + (X : ℂ) * (T - ((S n : ℝ) : ℂ)) := by ring
  rw [e, hneg]
  have n3 := norm_add_le (T * (I - ((X : ℂ) + 1)) + T) ((X : ℂ) * (T - ((S n : ℝ) : ℂ)))
  have n2 := norm_add_le (T * (I - ((X : ℂ) + 1))) T
  rw [norm_mul] at n2
  rw [norm_mul, Complex.norm_natCast] at n3
  have fin : h / (3 * u ^ 2) + h / (3 * u ^ 2) + h * (1 / (3 * u ^ 2)) = h * (u ^ 2)⁻¹ := by
    field_simp; ring
  linarith

/-- The model coefficient is X S(n) up to a power saving. -/
theorem mainterm_close : ∃ M0 : ℝ, ∀ (M : ℕ) (h : ℝ) (X : ℕ) (s : Bool) (n : ℕ),
    M0 ≤ (M : ℝ) → (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
    (M : ℝ) - h / 4 ≤ (n : ℝ) → n ≤ M → Even n →
    ‖(∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
        Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α * phase (-((n : ℝ) * α))) -
      (X : ℂ) * ((S n : ℝ) : ℂ)‖ ≤ h * (M : ℝ) ^ (-(1/1000 : ℝ)) := by
  exact mainterm_aux

end KcNPS
