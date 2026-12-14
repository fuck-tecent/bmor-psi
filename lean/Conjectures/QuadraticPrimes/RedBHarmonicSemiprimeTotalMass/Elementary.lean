import Mathlib
import Conjectures.QuadraticPrimes.SieveFinalSign
import Conjectures.QuadraticPrimes.SieveSquareTail

namespace Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux

open Finset Filter
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Elementary Richert weighted inequality and dyadic harmonic sum -/

def Fq (k : ℕ) : ℕ := 4 * k ^ 2 + 1

def isSemiprimeSample (k : ℕ) : Prop :=
  let p := (Fq k).minFac
  let q := Fq k / p
  p.Prime ∧ q.Prime ∧ p < q ∧ Fq k = p * q ∧ p ≠ 229

lemma Fq_pos (k : ℕ) : 0 < Fq k := by
  unfold Fq; positivity

lemma Fq_ge_five {k : ℕ} (hk : 1 ≤ k) : 5 ≤ Fq k := by
  unfold Fq
  have : 1 ≤ k ^ 2 := one_le_pow₀ hk
  omega

lemma Fq_le_five_sq {k x : ℕ} (hk : k ≤ x) (hx : 1 ≤ x) : Fq k ≤ 5 * x ^ 2 := by
  unfold Fq
  have h1 : k ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hk 2
  have h2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  omega

lemma Fq_not_prime_semiprime_of_omega_le_two {k z : ℕ} (hk : 1 ≤ k) (hz : 229 < z)
    (hnp : ¬ (Fq k).Prime)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p)
    (homega : ArithmeticFunction.cardFactors (Fq k) ≤ 2) :
    isSemiprimeSample k := by
  have hge5 : 5 ≤ Fq k := Fq_ge_five hk
  have hne1 : Fq k ≠ 1 := by omega
  have hne0 : Fq k ≠ 0 := by omega
  set p := (Fq k).minFac
  set q := Fq k / p
  have hp : p.Prime := Nat.minFac_prime hne1
  have hpdvd : p ∣ Fq k := Nat.minFac_dvd (Fq k)
  have hpq_eq : Fq k = p * q := (Nat.mul_div_cancel' hpdvd).symm
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpq_eq; exact hne0 hpq_eq
  have hq1 : q ≠ 1 := by
    intro h1; rw [h1, mul_one] at hpq_eq; exact hnp (hpq_eq.symm ▸ hp)
  have hq_prime : q.Prime := by
    by_contra hqnp
    obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd hq1
    have hq_eq : q = r * (q / r) := (Nat.mul_div_cancel' hrq).symm
    have hqr0 : q / r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq_eq; exact hq0 hq_eq
    have hqr1 : q / r ≠ 1 := by
      intro h1; rw [h1, mul_one] at hq_eq; exact hqnp (hq_eq.symm ▸ hr)
    obtain ⟨s, hs, hsq⟩ := Nat.exists_prime_and_dvd hqr1
    have hcard_q : 2 ≤ ArithmeticFunction.cardFactors q := by
      rw [hq_eq, ArithmeticFunction.cardFactors_mul hr.ne_zero hqr0,
        ArithmeticFunction.cardFactors_apply_prime hr]
      have h1 : 1 ≤ ArithmeticFunction.cardFactors (q / r) := by
        have := Nat.mul_div_cancel' hsq
        have hpos : 0 < ArithmeticFunction.cardFactors (q / r) := by
          rw [← this, ArithmeticFunction.cardFactors_mul hs.ne_zero (by
            intro h0; rw [h0, mul_zero] at this; exact hqr0 this.symm),
            ArithmeticFunction.cardFactors_apply_prime hs]
          omega
        omega
      omega
    have hcard_F : 3 ≤ ArithmeticFunction.cardFactors (Fq k) := by
      rw [hpq_eq, ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
        ArithmeticFunction.cardFactors_apply_prime hp]
      omega
    omega
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le (by rw [hpq_eq]; exact dvd_mul_left q p)
  have hp_ne_q : p ≠ q := by
    intro heq
    have hsq : Fq k = p ^ 2 := by rw [hpq_eq, ← heq, sq]
    exact Conjectures.QuadraticPrimes.SieveFinalSign_aux.f_not_sq hk p hsq
  have hp_ge_z : z ≤ p := hrough p hp hpdvd
  exact ⟨hp, hq_prime, lt_of_le_of_ne hp_le_q hp_ne_q, hpq_eq, by omega⟩

lemma sum_primeFactors_log_of_squarefree {m : ℕ} (hsq : Squarefree m) :
    ∑ p ∈ m.primeFactors, Real.log (p : ℝ) = Real.log (m : ℝ) := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hprod : ∏ p ∈ m.primeFactors, (p : ℝ) = (m : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  rw [← hprod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma cardFactors_eq_primeFactors_card_of_squarefree {m : ℕ} (hsq : Squarefree m) :
    ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply, Nat.primeFactors]
  have hnd : m.primeFactorsList.Nodup := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList hsq.ne_zero] at hsq
    exact hsq
  exact (List.toFinset_card_of_nodup hnd).symm

lemma richert_weight_nonpos_of_three_factors {m z y : ℕ} {lamR : ℝ}
    (hsq : Squarefree m) (hy : 2 ≤ y) (hlam : 0 < lamR)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (homega : 3 ≤ ArithmeticFunction.cardFactors m)
    (hlam_le : lamR ≤ 3 - Real.log (m : ℝ) / Real.log (y : ℝ)) :
    1 - (1 / lamR) *
      ∑ p ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y),
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) ≤ 0 := by
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hcard3 : (3 : ℝ) ≤ (m.primeFactors.card : ℝ) := by
    have : 3 ≤ m.primeFactors.card := by
      rwa [cardFactors_eq_primeFactors_card_of_squarefree hsq] at homega
    exact_mod_cast this
  have hterm : ∀ p ∈ m.primeFactors,
      1 - Real.log (p : ℝ) / Real.log (y : ℝ) ≤
        if z ≤ p ∧ p < y then 1 - Real.log (p : ℝ) / Real.log (y : ℝ) else 0 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpz : z ≤ p := hrough p hpr hpdvd
    by_cases hlt : p < y
    · rw [ite_eq_left ⟨hpz, hlt⟩]
    · rw [ite_eq_right (fun h => hlt h.2)]
      have hy_le : (y : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      have hlog_le : Real.log (y : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) hy_le
      have h1 : 1 ≤ Real.log (p : ℝ) / Real.log (y : ℝ) := (one_le_div hlogy).mpr hlog_le
      linarith
  have hsum_ge :
      (m.primeFactors.card : ℝ) - Real.log (m : ℝ) / Real.log (y : ℝ) ≤
        ∑ p ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y),
          (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) := by
    rw [Finset.sum_filter]
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ p ∈ m.primeFactors, (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) =
        (m.primeFactors.card : ℝ) - Real.log (m : ℝ) / Real.log (y : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, sum_primeFactors_log_of_squarefree hsq]
    linarith
  have hge_lam : lamR ≤ ∑ p ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y),
      (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) := by
    linarith
  have hmul : 1 ≤ (1 / lamR) * ∑ p ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y),
      (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) := by
    rw [one_div_mul_eq_div, one_le_div hlam]
    exact hge_lam
  linarith

lemma squarefree_of_rough_and_not_sq_tail {k z x : ℕ} (hk : k ∈ Finset.Ioc (x / 2) x)
    (hx : 1 ≤ x) (hz : 2 ≤ z)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p)
    (hnosq : ¬ ∃ p : ℕ, z - 1 < p ∧ p ≤ 2 * x ∧ p.Prime ∧ p ^ 2 ∣ Fq k) :
    Squarefree (Fq k) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hp2' : p ^ 2 ∣ Fq k := by rwa [sq]
  have hpz : z ≤ p := hrough p hp (dvd_trans (dvd_mul_left p p) hp2)
  have hkx : k ≤ x := (Finset.mem_Ioc.mp hk).2
  have hp_le : p ≤ 2 * x := by
    have hsq_le : p ^ 2 ≤ 5 * x ^ 2 := (Nat.le_of_dvd (Fq_pos k) hp2').trans (Fq_le_five_sq hkx hx)
    by_contra hgt
    have hge : 2 * x + 1 ≤ p := by omega
    have hsq_ge : (2 * x + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
    have h4 : 4 * x ^ 2 + 4 * x + 1 ≤ 4 * k ^ 2 + 1 := by
      have : (2 * x + 1) ^ 2 = 4 * x ^ 2 + 4 * x + 1 := by ring
      have hp2_le : p ^ 2 ≤ 4 * k ^ 2 + 1 := Nat.le_of_dvd (Fq_pos k) hp2'
      omega
    have hkk : k ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hkx 2
    omega
  exact hnosq ⟨p, by omega, hp_le, hp, hp2'⟩

/-- Pointwise Richert lower bound on a dyadic block `(x/2, x]`. -/
lemma weighted_W_ge_richert {x z y K : ℕ} {lamR : ℝ} {w : ℕ → ℝ}
    (hx : 2 * K + 2 ≤ x) (hz : 229 < z) (hy : 2 ≤ y) (hlam : 0 < lamR)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (hnp : ∀ k > K, ¬ (Fq k).Prime)
    (hlam_le : lamR ≤ 3 - Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log (y : ℝ)) :
    let roughSet := (Finset.Ioc (x / 2) x).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p)
    let sqBad := (Finset.Ioc (x / 2) x).filter (fun k =>
      ((Finset.Ioc (z - 1) (2 * x)).filter (fun p => p.Prime ∧ p ^ 2 ∣ Fq k)).Nonempty)
    (∑ k ∈ roughSet, w k) -
      (1 / lamR) * ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) *
          (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) -
      (sqBad.card : ℝ) ≤
    (((Finset.Ioc (x / 2) x).filter isSemiprimeSample).card : ℝ) := by
  intro roughSet sqBad
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  -- Swap the double sum over p ∈ [z, y) and k ∈ roughSet
  have hswap :
      ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) *
          (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) =
      ∑ k ∈ roughSet, w k *
        ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
          (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) := by
    have h1 : ∀ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) *
          (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) =
        ∑ k ∈ roughSet,
          if p ∣ Fq k then w k * (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) else 0 := by
      intro p _
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    have h2 : ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (if p ∣ Fq k then w k * (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) else 0) =
      ∑ p ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun p => p ∣ Fq k),
        w k * (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) := (Finset.sum_filter _ _).symm
    rw [h2]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hzp, hpy⟩, hp⟩, hpdvd⟩
      exact ⟨⟨hp, hpdvd, (Fq_pos k).ne'⟩, hzp, hpy⟩
    · rintro ⟨⟨hp, hpdvd, _⟩, hzp, hpy⟩
      exact ⟨⟨⟨hzp, hpy⟩, hp⟩, hpdvd⟩
  rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Pointwise bound on each k ∈ roughSet
  have hpt : ∀ k ∈ roughSet,
      w k - 1 / lamR * (w k * ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) ≤
      (if isSemiprimeSample k then (1 : ℝ) else 0) + (if k ∈ sqBad then (1 : ℝ) else 0) := by
    intro k hk
    have hkIoc : k ∈ Finset.Ioc (x / 2) x := (Finset.mem_filter.mp hk).1
    have hrough : ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p := (Finset.mem_filter.mp hk).2
    have hwk0 : 0 ≤ w k := (hw k).1
    have hwk1 : w k ≤ 1 := (hw k).2
    have hsum_nn : 0 ≤ ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hpy : (p : ℝ) < (y : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hlog_le : Real.log (p : ℝ) ≤ Real.log (y : ℝ) := Real.log_le_log hp_pos hpy.le
      have h1 : Real.log (p : ℝ) / Real.log (y : ℝ) ≤ 1 := (div_le_one hlogy).mpr hlog_le
      linarith
    have hlhs_le_wk : w k - 1 / lamR * (w k * ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) ≤ w k := by
      have : 0 ≤ 1 / lamR * (w k * ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
          (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) := by positivity
      linarith
    by_cases hbad : k ∈ sqBad
    · rw [ite_eq_left hbad]
      have h0 : (0 : ℝ) ≤ if isSemiprimeSample k then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · rw [ite_eq_right hbad, add_zero]
      have hnosq : ¬ ∃ p : ℕ, z - 1 < p ∧ p ≤ 2 * x ∧ p.Prime ∧ p ^ 2 ∣ Fq k := by
        intro ⟨p, hp1, hp2, hpr, hpd⟩
        apply hbad
        refine Finset.mem_filter.mpr ⟨hkIoc, p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1, hp2⟩, hpr, hpd⟩⟩
      have hsq : Squarefree (Fq k) := squarefree_of_rough_and_not_sq_tail hkIoc (by omega) (by omega) hrough hnosq
      by_cases hom : ArithmeticFunction.cardFactors (Fq k) ≤ 2
      · have hgtK : K < k := by have := (Finset.mem_Ioc.mp hkIoc).1; omega
        have hk1 : 1 ≤ k := by omega
        have hsem : isSemiprimeSample k :=
          Fq_not_prime_semiprime_of_omega_le_two hk1 hz (hnp k hgtK) hrough hom
        rw [ite_eq_left hsem]
        linarith
      · have hge3 : 3 ≤ ArithmeticFunction.cardFactors (Fq k) := by omega
        have hF_le : ((Fq k : ℕ) : ℝ) ≤ ((5 * x ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast Fq_le_five_sq (Finset.mem_Ioc.mp hkIoc).2 (by omega)
        have hlog_le : Real.log ((Fq k : ℕ) : ℝ) ≤ Real.log ((5 * x ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Fq_pos k) hF_le
        have hlam_k : lamR ≤ 3 - Real.log ((Fq k : ℕ) : ℝ) / Real.log (y : ℝ) := by
          have : Real.log ((Fq k : ℕ) : ℝ) / Real.log (y : ℝ) ≤
              Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log (y : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hlogy.le
          linarith
        have hnonpos := richert_weight_nonpos_of_three_factors hsq hy hlam hrough hge3 hlam_k
        have hfac : w k - 1 / lamR * (w k * ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) =
          w k * (1 - 1 / lamR * ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) := by ring
        have hle0 : w k * (1 - 1 / lamR * ∑ p ∈ (Fq k).primeFactors.filter (fun p => z ≤ p ∧ p < y),
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hwk0 hnonpos
        have h0 : (0 : ℝ) ≤ if isSemiprimeSample k then 1 else 0 := by split_ifs <;> norm_num
        linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  have hpart1 : ∑ k ∈ roughSet, (if isSemiprimeSample k then (1 : ℝ) else 0) ≤
      (((Finset.Ioc (x / 2) x).filter isSemiprimeSample).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun k hk =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1,
        (Finset.mem_filter.mp hk).2⟩)
  have hpart2 : ∑ k ∈ roughSet, (if k ∈ sqBad then (1 : ℝ) else 0) ≤ (sqBad.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
  linarith

/-- Dyadic harmonic summation: a uniform `c₀ * x / log x` count on even dyadic blocks `(x/2, x]`
    implies a uniform positive lower bound on `∑_{k ∈ W ∩ (X, X^2]} k⁻¹`. -/
lemma dyadic_harmonic_mass_of_block_lower {c₀ : ℝ} {X₁ : ℕ} (hc₀ : 0 < c₀)
    (hblock : ∀ x : ℕ, X₁ ≤ x → Even x →
      c₀ * (x : ℝ) / Real.log (x : ℝ) ≤
        (((Finset.Ioc (x / 2) x).filter isSemiprimeSample).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c ≤ ∑ k ∈ (Finset.Ioc X (X ^ 2)).filter isSemiprimeSample, (k : ℝ)⁻¹ := by
  refine ⟨c₀ / (4 * Real.log 2), div_pos hc₀ (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]),
    max (max X₁ 16) 3, le_max_right _ _, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := (le_max_left X₁ 16).trans ((le_max_left _ 3).trans hX)
  have hX16 : 16 ≤ X := (le_max_right X₁ 16).trans ((le_max_left _ 3).trans hX)
  set L : ℕ := Nat.log 2 X + 1
  have hL5 : 5 ≤ L := by
    have : 4 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ X)
    omega
  -- Dyadic blocks `(2^j, 2^(j+1)]` for `j ∈ Ico L (2 * L - 2)` lie inside `(X, X^2]`
  -- Check: `2^L > X` so `2^j ≥ 2^L > X`, and `2^(2L - 2) = (2^(L - 1))^2 ≤ X^2`!
  have hpowL_gt : X < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) X
  have hpowLm1_le : 2 ^ (L - 1) ≤ X := by
    have : L - 1 = Nat.log 2 X := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  let B (j : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter isSemiprimeSample
  let J : Finset ℕ := Finset.Ico L (2 * L - 2)
  have hdisj : Set.PairwiseDisjoint (J : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun k hk1 hk2 => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk1).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have hsub : J.biUnion B ⊆ (Finset.Ioc X (X ^ 2)).filter isSemiprimeSample := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hjI := Finset.mem_Ico.mp hj
    have hkI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hkj).1
    have hks := (Finset.mem_filter.mp hkj).2
    have hlo : X < k := by
      have : 2 ^ L ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjI.1
      omega
    have hhi : k ≤ X ^ 2 := by
      have h1 : 2 ^ (j + 1) ≤ 2 ^ (2 * L - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (2 * L - 2) = (2 ^ (L - 1)) ^ 2 := by
        rw [← pow_mul, show (L - 1) * 2 = 2 * L - 2 by omega]
      have h3 : (2 ^ (L - 1)) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hpowLm1_le 2
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hks⟩
  have hbi_le : ∑ j ∈ J, ∑ k ∈ B j, (k : ℝ)⁻¹ ≤
      ∑ k ∈ (Finset.Ioc X (X ^ 2)).filter isSemiprimeSample, (k : ℝ)⁻¹ := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ j ∈ J, c₀ / (2 * (L : ℝ) * Real.log 2) ≤ ∑ k ∈ B j, (k : ℝ)⁻¹ := by
    intro j hj
    have hjI := Finset.mem_Ico.mp hj
    have hx_ge : X₁ ≤ 2 ^ (j + 1) := by
      have : 2 ^ L ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hx_ev : Even (2 ^ (j + 1)) := by
      refine ⟨2 ^ j, ?_⟩
      rw [pow_succ]; ring
    have hdiv2 : 2 ^ (j + 1) / 2 = 2 ^ j := by
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have hcnt := hblock (2 ^ (j + 1)) hx_ge hx_ev
    rw [hdiv2] at hcnt
    have hpow_pos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
    have hinv_le : ∀ k ∈ B j, ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by
      intro k hk
      have hkI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 0 < 2 ^ j := Nat.two_pow_pos j
        exact_mod_cast (by omega : 0 < k)
      exact inv_anti₀ hk_pos (by exact_mod_cast hkI.2)
    have hsum_j : ((B j).card : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ ≤ ∑ k ∈ B j, (k : ℝ)⁻¹ := by
      calc ((B j).card : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹
          = ∑ _k ∈ B j, ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ B j, (k : ℝ)⁻¹ := Finset.sum_le_sum hinv_le
    have hlog_eq : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog_pos : 0 < Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [hlog_eq]; positivity
    have hlog_le : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (L : ℝ) * Real.log 2 := by
      rw [hlog_eq]
      have hjL : ((j + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show j + 1 ≤ 2 * L by omega)
      nlinarith
    have h1 : c₀ / (2 * (L : ℝ) * Real.log 2) ≤ c₀ / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hc₀.le hlog_pos hlog_le
    have h2 : c₀ / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) =
        (c₀ * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) * ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ := by
      field_simp [hpow_pos.ne', hlog_pos.ne']
    have h3 : (c₀ * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) * ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ ≤
        ((B j).card : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcnt (by positivity)
    linarith
  have hL_card : (L : ℝ) / 2 ≤ (J.card : ℝ) := by
    have hcard : J.card = L - 2 := by
      dsimp [J]; rw [Nat.card_Ico]; omega
    rw [hcard]
    have hnat : L ≤ 2 * (L - 2) := by omega
    have hR : (L : ℝ) ≤ 2 * ((L - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsumJ : c₀ / (4 * Real.log 2) ≤ ∑ j ∈ J, ∑ k ∈ B j, (k : ℝ)⁻¹ := by
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have h2 : c₀ / (4 * Real.log 2) = ((L : ℝ) / 2) * (c₀ / (2 * (L : ℝ) * Real.log 2)) := by
      field_simp [hLpos.ne', hlog2.ne']; ring
    have h3 : ((L : ℝ) / 2) * (c₀ / (2 * (L : ℝ) * Real.log 2)) ≤
        (J.card : ℝ) * (c₀ / (2 * (L : ℝ) * Real.log 2)) :=
      mul_le_mul_of_nonneg_right hL_card (by positivity)
    linarith
  exact hsumJ.trans hbi_le

/-! ### Section 2: Pure-rational 38-bin Richert numerical margin -/

def richertM : ℕ := 38
def richertAlpha : ℝ := 31 / 100
def richertBeta : ℝ := 22 / 25
def richertTheta : ℝ := 6 / 5
def richertLam : ℝ := 3 - 2 / richertBeta - 1 / 200
def richertGrid (j : ℕ) : ℝ := (62 + 3 * (j : ℝ)) / 200

lemma richert_lower_f0_gt :
    (272 / 1000 : ℝ) < Real.log (richertTheta / richertAlpha - 1) / (richertTheta / richertAlpha) := by
  have he : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hval : richertTheta / richertAlpha - 1 = 89 / 31 := by
    unfold richertTheta richertAlpha; norm_num
  have hs : richertTheta / richertAlpha = 120 / 31 := by
    unfold richertTheta richertAlpha; norm_num
  rw [hval, hs]
  have hrat_pos : (0 : ℝ) < (89 / 31 : ℝ) / Real.exp 1 := div_pos (by norm_num) (Real.exp_pos 1)
  have hlog_split : Real.log (89 / 31 : ℝ) = 1 + Real.log ((89 / 31 : ℝ) / Real.exp 1) := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hlog_lb := Real.one_sub_inv_le_log_of_pos hrat_pos
  have hinv_le : ((89 / 31 : ℝ) / Real.exp 1)⁻¹ ≤ 31 * (2718281829 / 1000000000 : ℝ) / 89 := by
    rw [inv_div]
    have : Real.exp 1 / (89 / 31 : ℝ) = 31 * Real.exp 1 / 89 := by ring
    rw [this]
    gcongr
  have hlog_gt : (1053 / 1000 : ℝ) < Real.log (89 / 31 : ℝ) := by
    rw [hlog_split]
    linarith
  have h1 : (272 / 1000 : ℝ) * (120 / 31 : ℝ) < 1053 / 1000 := by norm_num
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 120 / 31)]
  linarith

lemma richert_upper_grid_sum_lt :
    (1 / richertLam) *
      ∑ j : Fin richertM,
        (1 - richertGrid j.1 / richertBeta) *
          (richertAlpha / (richertTheta - richertGrid (j.1 + 1))) *
          ((richertGrid (j.1 + 1) - richertGrid j.1) / richertGrid j.1) <
    (254 / 1000 : ℝ) := by
  unfold richertM richertLam richertAlpha richertBeta richertTheta richertGrid
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (1 - (62 + 3 * (j : ℝ)) / 200 / (22 / 25)) *
      (31 / 100 / (6 / 5 - (62 + 3 * ((j + 1 : ℕ) : ℝ)) / 200)) *
      (((62 + 3 * ((j + 1 : ℕ) : ℝ)) / 200 - (62 + 3 * (j : ℝ)) / 200) / ((62 + 3 * (j : ℝ)) / 200)))]
  norm_num [Finset.sum_range_succ]


end

end Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
