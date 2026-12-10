import Mathlib
import Conjectures.Goldbach.Type2SixCellLossTail.WideFinite

/- Arithmetic estimates adapted from Andrew D. Droll and contributors.
   Copyright 2026 the authors of goldbach-frontier. Apache-2.0.
   Source and notices: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
   Used here
   via Conjectures.Cuts.Taskd7633dd858178f9bdbc49612. The cutoff
   calculation follows KcDeviationGlobalFormV2.Model.QuantitativeTail.
   The finite terms below are identified with the actual arc coefficients. -/
namespace SixCellArithmetic
open Finset Filter
open scoped Classical Topology ArithmeticFunction.Moebius
noncomputable section

private theorem succ_pow_le_factorial_mul_two_pow (k a : ℕ) :
    (a + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ a := by
  calc
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
      simpa only [show a + k + 1 - k = a + 1 by omega] using
        (a + k).pow_sub_le_descFactorial k
    _ = k.factorial * (a + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (a + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ a := by rw [pow_add]; ac_rfl

private theorem succ_pow_le_prime_pow {k p : ℕ} (hp : 2 ^ k ≤ p) (a : ℕ) :
    (a + 1) ^ k ≤ p ^ a := by
  calc
    (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
    _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

theorem card_divisors_pow_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
    (m.divisors.card : ℝ) ^ k ≤ C * m := by
  let B : ℕ := k.factorial * 2 ^ k
  have hB : 0 < B := Nat.mul_pos k.factorial_pos (pow_pos (by decide) _)
  refine ⟨(B ^ (2 ^ k) : ℕ), Nat.cast_pos.mpr (pow_pos hB _), ?_⟩
  intro m hm
  have hsmall : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (range (2 ^ k)).card :=
        card_le_card fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hbound : m.divisors.card ^ k ≤ B ^ (2 ^ k) * m := by
    rw [Nat.card_divisors hm, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ k then B else 1) * p ^ m.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        split_ifs with h
        · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          exact (succ_pow_le_factorial_mul_two_pow k _).trans
            (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
        · simpa only [one_mul] using succ_pow_le_prime_pow (not_lt.mp h) (m.factorization p)
      _ = B ^ (m.primeFactors.filter (· < 2 ^ k)).card * m := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization hm]
      _ ≤ B ^ (2 ^ k) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hB hsmall)
  exact_mod_cast hbound

def ramanujanInt (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

noncomputable def singularTrunc (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (ramanujanInt q n : ℝ) /
      ((Nat.totient q : ℝ)) ^ 2

def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

def C₂ : ℝ := ∏' p : ℕ, twinFactor p

def shiftFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

def series (n : ℕ) : ℝ := 2 * C₂ * shiftFactor n

private def twinLoss (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

private lemma twinFactor_eq (p : ℕ) : twinFactor p = 1 - twinLoss p := by
  unfold twinFactor twinLoss
  split_ifs <;> simp

private lemma twinLoss_nonneg (p : ℕ) : 0 ≤ twinLoss p := by
  unfold twinLoss
  split_ifs <;> positivity

private lemma twinLoss_summable : Summable twinLoss := by
  have h : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le twinLoss_nonneg (fun p => ?_) (h.mul_left 4)
  unfold twinLoss
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have h₁ : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos (by linarith) _
    have h₂ : 0 < (p : ℝ) ^ 2 := pow_pos (by linarith) _
    rw [show 4 * (1 / (p : ℝ)^2) = 4 / (p : ℝ)^2 by ring, div_le_div_iff₀ h₁ h₂]
    nlinarith
  · positivity

private theorem twin_multipliable : Multipliable twinFactor := by
  rw [show twinFactor = fun p => 1 + -twinLoss p from
    funext fun p => by rw [twinFactor_eq, sub_eq_add_neg]]
  exact Real.multipliable_one_add_of_summable twinLoss_summable.neg

namespace ModelCount

noncomputable def ram (q a : ℕ) : ℝ :=
  ∑ x ∈ q.divisorsAntidiagonal,
    ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (if x.2 ∣ a then (x.2 : ℝ) else 0)

lemma totient_moebius (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (x.2 : ℝ)
      = (Nat.totient n : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun q => (Nat.totient q : ℝ)) (g := fun n => (n : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n)
  exact h n hn

lemma ram_mul (d r n : ℕ) (hsq : Squarefree (d * r)) (hgcd : Nat.gcd (d * r) n = d) :
    ram (d * r) n = (Nat.totient d : ℝ) * ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
  have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hsq
  have hq0 : d * r ≠ 0 := hsq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, zero_mul]))
  unfold ram
  rw [Nat.sum_divisorsAntidiagonal'
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (if b ∣ n then (b : ℝ) else 0))]
  have hfilter : (d * r).divisors.filter (fun e => e ∣ n) = d.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      have h3 := Nat.dvd_gcd h1 h2
      rw [hgcd] at h3
      exact ⟨h3, hd0.ne'⟩
    · rintro ⟨h1, _⟩
      have h2 : e ∣ Nat.gcd (d * r) n := by rw [hgcd]; exact h1
      exact ⟨⟨h1.trans (dvd_mul_right d r), hq0⟩, h2.trans (Nat.gcd_dvd_right _ _)⟩
  have hterm : ∀ e ∈ (d * r).divisors,
      ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (if e ∣ n then (e : ℝ) else 0)
        = if e ∣ n then ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (e : ℝ)
            else 0 := by
    intro e _
    by_cases h : e ∣ n
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilter]
  have hterm2 : ∀ e ∈ d.divisors,
      ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (e : ℝ)
        = ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            (((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (e : ℝ)) := by
    intro e he
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have h1 : d * r / e = r * (d / e) := by
      rw [mul_comm d r]
      exact Nat.mul_div_assoc r hed
    have h2 : Nat.Coprime r (d / e) :=
      (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hed) hcop).symm
    rw [h1, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
  have h3 : ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (e : ℝ)
      = (Nat.totient d : ℝ) := by
    rw [← totient_moebius d hd0, Nat.sum_divisorsAntidiagonal'
      (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (b : ℝ))]
  rw [h3, mul_comm]

lemma term_mul (d r n : ℕ) (hsq : Squarefree (d * r)) (hgcd : Nat.gcd (d * r) n = d) :
    (((ArithmeticFunction.moebius (d * r) : ℤ) : ℝ) / (Nat.totient (d * r) : ℝ)) ^ 2
        * ram (d * r) n
      = ((Nat.totient d : ℝ))⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹) := by
  have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hsq
  have hq0 : d * r ≠ 0 := hsq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, zero_mul]))
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, mul_zero]))
  have hφd : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
  have hφr : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr0).ne'
  have hμ : (((ArithmeticFunction.moebius (d * r) : ℤ) : ℝ)) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  rw [ram_mul d r n hsq hgcd, Nat.totient_mul hcop, div_pow, hμ, Nat.cast_mul]
  field_simp

end ModelCount

namespace GeneralTargets

lemma ramanujanInt_cast_eq {q n : ℕ} (hq : q ≠ 0) :
    (ramanujanInt q n : ℝ) = ModelCount.ram q n := by
  unfold ramanujanInt ModelCount.ram
  rw [Nat.sum_divisorsAntidiagonal' (fun j d =>
    ((ArithmeticFunction.moebius j : ℤ) : ℝ) * (if d ∣ n then (d : ℝ) else 0))]
  rw [← Nat.divisors_filter_dvd_of_dvd hq (Nat.gcd_dvd_left q n)]
  simp only [Int.cast_sum, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases hdn : d ∣ n
  · have hdg : d ∣ Nat.gcd q n := Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn
    simp [hdg, hdn, mul_comm]
  · have hdg : ¬ d ∣ Nat.gcd q n := fun h => hdn (h.trans (Nat.gcd_dvd_right _ _))
    simp [hdg, hdn]

end GeneralTargets

def TotientLowerBound : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (Nat.totient q : ℝ)

private lemma cube_le_pred_pow_four {p : ℕ} (hp : 5 ≤ p) : p ^ 3 ≤ (p - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
  have h : m + 5 - 1 = m + 4 := by omega
  rw [h]
  calc (m + 5) ^ 3 ≤ (m + 5) ^ 3 + (m ^ 4 + 15 * m ^ 3 + 81 * m ^ 2 + 181 * m + 131) :=
        Nat.le_add_right _ _
    _ = (m + 4) ^ 4 := by ring

private lemma cube_le_totient_pow_four_of_coprime_six :
    ∀ m : ℕ, ¬ 2 ∣ m → ¬ 3 ∣ m → m ^ 3 ≤ Nat.totient m ^ 4 := by
  intro m
  induction m using Nat.recOnPrimePow with
  | zero => intro h2 _; exact absurd (dvd_zero 2) h2
  | one => intro _ _; simp
  | prime_pow_mul a p n hp hpa hn ih =>
    intro h2 h3
    have ha2 : ¬ 2 ∣ a := fun h => h2 (dvd_mul_of_dvd_right h _)
    have ha3 : ¬ 3 ∣ a := fun h => h3 (dvd_mul_of_dvd_right h _)
    have hppn : p ∣ p ^ n * a := dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') a
    have hp2 : p ≠ 2 := by rintro rfl; exact h2 hppn
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hppn
    have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    have hp5 : 5 ≤ p := by
      have h2' := hp.two_le
      omega
    have hcop : Nat.Coprime (p ^ n) a :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp]
    have h1 := ih ha2 ha3
    have h5 := cube_le_pred_pow_four hp5
    have hpk : (p ^ (k + 1)) ^ 3 ≤ (p ^ k) ^ 4 * p ^ 3 := by
      have e : (p ^ (k + 1)) ^ 3 = (p ^ k) ^ 3 * p ^ 3 := by ring
      rw [e]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (pow_pos hp.pos k) (by norm_num))
    calc (p ^ (k + 1) * a) ^ 3 = (p ^ (k + 1)) ^ 3 * a ^ 3 := by ring
      _ ≤ ((p ^ k) ^ 4 * p ^ 3) * a ^ 3 := Nat.mul_le_mul_right _ hpk
      _ ≤ ((p ^ k) ^ 4 * (p - 1) ^ 4) * Nat.totient a ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h1
      _ = (p ^ k * (p - 1) * Nat.totient a) ^ 4 := by ring

private lemma totient_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * Nat.totient (2 ^ a) ^ 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have h : (2 ^ k) ^ 3 ≤ (2 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e]
    calc (2 ^ (k + 1)) ^ 3 = 8 * (2 ^ k) ^ 3 := by ring
      _ ≤ 8 * (2 ^ k) ^ 4 := Nat.mul_le_mul_left 8 h
      _ = 8 * (2 ^ k * 1) ^ 4 := by ring

private lemma totient_three_pow (b : ℕ) :
    16 * (3 ^ b) ^ 3 ≤ 27 * Nat.totient (3 ^ b) ^ 4 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_three]
    have h : (3 ^ k) ^ 3 ≤ (3 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (3 : ℕ) - 1 = 2 := rfl
    rw [e]
    calc 16 * (3 ^ (k + 1)) ^ 3 = 432 * (3 ^ k) ^ 3 := by ring
      _ ≤ 432 * (3 ^ k) ^ 4 := Nat.mul_le_mul_left 432 h
      _ = 27 * (3 ^ k * 2) ^ 4 := by ring

private lemma cube_le_totient_pow_four (q : ℕ) (hq : 1 ≤ q) :
    q ^ 3 ≤ 16 * Nat.totient q ^ 4 := by
  obtain ⟨a, q1, hq1, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : q ≠ 0) 2 (by norm_num)
  have hq1' : q1 ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq1' 3 (by norm_num)
  have hm2 : ¬ 2 ∣ m := fun h => hq1 (dvd_mul_of_dvd_right h _)
  have hc2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2
  have hc3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3
  have hc23 : Nat.Coprime 2 3 := by norm_num
  have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (Nat.Coprime.pow_right b hc23) hc2m)
  have hc2 : Nat.Coprime (3 ^ b) m := Nat.Coprime.pow_left b hc3m
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
  have h2 := totient_two_pow a
  have h3 := totient_three_pow b
  have hm := cube_le_totient_pow_four_of_coprime_six m hm2 hm3
  have key : 16 * (2 ^ a * (3 ^ b * m)) ^ 3 ≤
      216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by
    calc 16 * (2 ^ a * (3 ^ b * m)) ^ 3
        = (2 ^ a) ^ 3 * (16 * (3 ^ b) ^ 3) * m ^ 3 := by ring
      _ ≤ (8 * Nat.totient (2 ^ a) ^ 4) * (27 * Nat.totient (3 ^ b) ^ 4) *
            Nat.totient m ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hm
      _ = 216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by ring
  generalize (2 ^ a * (3 ^ b * m)) ^ 3 = X at key ⊢
  generalize (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 = Y at key ⊢
  omega

theorem totientLowerBound : TotientLowerBound := by
  intro q hq
  have hnat := cube_le_totient_pow_four q hq
  have hreal : (q : ℝ) ^ 3 ≤ (2 * (Nat.totient q : ℝ)) ^ 4 := by
    have h : ((q ^ 3 : ℕ) : ℝ) ≤ ((16 * Nat.totient q ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at h
    calc (q : ℝ) ^ 3 ≤ 16 * (Nat.totient q : ℝ) ^ 4 := h
      _ = (2 * (Nat.totient q : ℝ)) ^ 4 := by ring
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h34 : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (q : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, ← Real.rpow_natCast]
    congr 1
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [h34]
  exact hreal

def singularCoeff (n q : ℕ) : ℝ :=
  ((μ q : ℤ) : ℝ)^2 * (ramanujanInt q n : ℝ) / (q.totient : ℝ)^2

@[simp] lemma singularCoeff_zero (n : ℕ) : singularCoeff n 0 = 0 := by
  simp [singularCoeff]

@[simp] lemma singularCoeff_one (n : ℕ) : singularCoeff n 1 = 1 := by
  simp [singularCoeff, ramanujanInt]

private lemma singularCoeff_of_not_squarefree {n q : ℕ} (hq : ¬Squarefree q) :
    singularCoeff n q = 0 := by
  simp [singularCoeff, hq]

private lemma singularCoeff_gcd {n q : ℕ} (hq : Squarefree q) :
    let d := q.gcd n
    let r := q / d
    singularCoeff n q =
      (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) := by
  dsimp only
  have hq' : q.gcd n * (q / q.gcd n) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hg := ModelCount.term_mul (q.gcd n) (q / q.gcd n) n
    (by rwa [hq']) (by rw [hq'])
  rw [hq'] at hg
  unfold singularCoeff
  rw [GeneralTargets.ramanujanInt_cast_eq hq.ne_zero, ← hg, div_pow]
  ring

private def primeCoeff (n p : ℕ) : ℝ :=
  if p ∣ n then (p.totient : ℝ)⁻¹ else -((p.totient : ℝ)^2)⁻¹

private lemma totient_eq_prime_prod {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p.totient : ℝ) := by
  rw [← Nat.cast_prod]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  exact prod_congr rfl fun p hp => (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm

private lemma singularCoeff_prime_prod {n q : ℕ} (hn : n ≠ 0) (hq : Squarefree q) :
    singularCoeff n q = ∏ p ∈ q.primeFactors, primeCoeff n p := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsq : Squarefree (d * r) := hq' ▸ hq
  obtain ⟨hcop, hdsq, hrsq⟩ := Nat.squarefree_mul_iff.mp hsq
  have hrd : Nat.Coprime r n := Nat.coprime_div_gcd_of_squarefree hq
  have hd (p : ℕ) (hp : p ∈ d.primeFactors) : p ∣ n :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right q n)
  have hr (p : ℕ) (hp : p ∈ r.primeFactors) : ¬p ∣ n := by
    have hcop' := hrd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hcop'
  rw [singularCoeff_gcd hq]
  change (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) = _
  have hpf := hcop.primeFactors_mul
  rw [hq'] at hpf
  rw [hpf, prod_union hcop.disjoint_primeFactors]
  have hdprod : (∏ p ∈ d.primeFactors, primeCoeff n p) = (d.totient : ℝ)⁻¹ := by
    rw [totient_eq_prime_prod hdsq, ← prod_inv_distrib]
    exact prod_congr rfl fun p hp => if_pos (hd p hp)
  have hrprod : (∏ p ∈ r.primeFactors, primeCoeff n p) =
      ((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹ := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hrsq, Int.cast_prod,
      totient_eq_prime_prod hrsq, ← prod_pow, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [primeCoeff, if_neg (hr p hp),
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hdprod, hrprod]

private lemma singularCoeff_mul {n a b : ℕ} (hn : n ≠ 0) (h : a.Coprime b) :
    singularCoeff n (a * b) = singularCoeff n a * singularCoeff n b := by
  by_cases ha : Squarefree a
  · by_cases hb : Squarefree b
    · have hab := Nat.squarefree_mul_iff.mpr ⟨h, ha, hb⟩
      rw [singularCoeff_prime_prod hn hab, singularCoeff_prime_prod hn ha,
        singularCoeff_prime_prod hn hb, h.primeFactors_mul, prod_union h.disjoint_primeFactors]
    · have hab : ¬Squarefree (a * b) := fun hh => hb (Nat.squarefree_mul_iff.mp hh).2.2
      simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree hb]
  · have hab : ¬Squarefree (a * b) := fun hh => ha (Nat.squarefree_mul_iff.mp hh).2.1
    simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree ha]

private lemma singularCoeff_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    singularCoeff n p = primeCoeff n p := by
  rw [singularCoeff_prime_prod hn hp.squarefree, hp.primeFactors, prod_singleton]

private lemma primePower_sum {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑' j : ℕ, singularCoeff n (p ^ j)) = 1 + primeCoeff n p := by
  calc
    _ = ∑ j ∈ ({0, 1} : Finset ℕ), singularCoeff n (p ^ j) := by
      apply tsum_eq_sum
      intro j hj
      have hj' : 1 < j := by simp at hj; omega
      apply singularCoeff_of_not_squarefree
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega : j ≠ 0)]
      omega
    _ = _ := by simp [singularCoeff_prime hn hp]

private def finiteCorrection (n p : ℕ) : ℝ :=
  if p ∈ n.primeFactors then
    if p = 2 then 2 else ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 1

private lemma prod_finiteCorrection {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∏ p ∈ n.primeFactors, finiteCorrection n p) = 2 * shiftFactor n := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  rw [← prod_erase_mul _ _ h2, mul_comm]
  have h2prod : finiteCorrection n 2 = 2 := by simp [finiteCorrection, h2]
  rw [h2prod, shiftFactor]
  congr 1
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (2 < ·) := by
    ext p
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hp', hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le hp'.symm⟩
    · rintro ⟨hp, hp'⟩
      exact ⟨hp'.ne', hp⟩
  rw [heq]
  exact prod_congr rfl fun p hp => by
    obtain ⟨hmem, hp'⟩ := mem_filter.mp hp
    simp [finiteCorrection, hmem, hp'.ne']

private lemma local_euler_factor {n : ℕ} (hn : n ≠ 0) (he : Even n) (p : ℕ) :
    Set.mulIndicator {p | p.Prime} (fun p => ∑' j : ℕ, singularCoeff n (p ^ j)) p =
      twinFactor p * finiteCorrection n p := by
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp), primePower_sum hn hp]
    by_cases h2 : p = 2
    · subst p
      have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, he.two_dvd, hn⟩
      norm_num [primeCoeff, twinFactor, finiteCorrection, he.two_dvd, hmem]
    · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h => h2 h.symm)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
      have hc : (p.totient : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [twinFactor, if_pos ⟨hp, hp2⟩, primeCoeff, hc]
      by_cases hd : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
        simp only [hd, if_true, finiteCorrection, hmem, if_false, h2]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
        ring
      · have hmem : p ∉ n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
        simp [finiteCorrection, hd, hmem, one_div, sub_eq_add_neg]
  · have hmem : p ∉ n.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
    rw [Set.mulIndicator_of_notMem (s := {p : ℕ | p.Prime}) hp]
    simp [twinFactor, finiteCorrection, hp, hmem]

theorem singularCoeff_tsum_eq_series {n : ℕ} (hn : 0 < n) (he : Even n)
    (hs : Summable (fun q => ‖singularCoeff n q‖)) :
    (∑' q : ℕ, singularCoeff n q) = series n := by
  have hEuler := EulerProduct.eulerProduct_hasProd_mulIndicator (singularCoeff_one n)
    (fun {_ _} h => singularCoeff_mul hn.ne' h) hs (singularCoeff_zero n)
  have hF : HasProd (finiteCorrection n) (∏ p ∈ n.primeFactors, finiteCorrection n p) :=
    hasProd_prod_of_ne_finset_one (s := n.primeFactors)
    (f := finiteCorrection n) (fun p hp => if_neg hp)
  have hprod : HasProd (fun p => twinFactor p * finiteCorrection n p)
      (C₂ * ∏ p ∈ n.primeFactors, finiteCorrection n p) := twin_multipliable.hasProd.mul hF
  have htarget : C₂ * (∏ p ∈ n.primeFactors, finiteCorrection n p) = series n := by
    rw [prod_finiteCorrection hn.ne' he, series]
    ring
  rw [htarget] at hprod
  exact HasProd.unique hEuler (hprod.congr_fun (local_euler_factor hn.ne' he))

private lemma totient_inv_le {q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ ≤ 2 * (q : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have h := totientLowerBound q hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hr : 0 < (q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  rw [Real.rpow_neg (Nat.cast_nonneg q), ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ hφ hr).mpr
  linarith

private lemma weighted_norm_bound {n q : ℕ} (hq : Squarefree q) :
    ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) ≤
      8 * ((q / q.gcd n : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hμ : |((μ r : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  have hrsq : |((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2 ≤
      (2 * (r : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) (totient_inv_le hr) 2
  rw [singularCoeff_gcd hq, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d.totient : ℝ)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ((r.totient : ℝ)^2)⁻¹), ← inv_pow]
  change (d.totient : ℝ)⁻¹ * (|((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2) *
      (q : ℝ) ^ (1 / 4 : ℝ) ≤ _
  calc
    _ ≤ (2 * (d : ℝ) ^ (-(3 / 4 : ℝ))) * (2 * (r : ℝ) ^ (-(3 / 4 : ℝ)))^2 *
        (q : ℝ) ^ (1 / 4 : ℝ) := by
      gcongr
      · exact totient_inv_le hd
    _ = 8 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
      nth_rw 1 [← hq']
      have hrpow : ((r : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 : ℕ) = (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrR.le]
        norm_num
      rw [Nat.cast_mul, Real.mul_rpow hdR.le hrR.le, mul_pow, hrpow]
      calc
        _ = 8 * ((d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ)) *
            ((r : ℝ) ^ (-(3 / 2 : ℝ)) * (r : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hdR, ← Real.rpow_add hrR]
          norm_num
    _ ≤ _ := by
      have hle : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
      calc
        _ ≤ 8 * 1 * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr
        _ = _ := by simp [r, d]

private def seriesTailConstant : ℝ := 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ))

private lemma tailConstant_nonneg : 0 ≤ seriesTailConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _)

private lemma weighted_sums_le {n : ℕ} (hn : 0 < n) (s : Finset ℕ) :
    (∑ q ∈ s, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ)) ≤
      seriesTailConstant * (n.divisors.card : ℝ) := by
  let D := s.filter Squarefree
  let R := D.sup id + 1
  let g : ℕ → ℕ × ℕ := fun q => (q.gcd n, q / q.gcd n)
  let f : ℕ → ℝ := fun r => 8 * (r : ℝ) ^ (-(5 / 4 : ℝ))
  have hg (q : ℕ) : (g q).1 * (g q).2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsub : D.image g ⊆ n.divisors ×ˢ range R := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, hn.ne'⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (Nat.lt_succ_of_le (le_sup (f := id) hq)))⟩
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hs : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 8
  calc
    _ = ∑ q ∈ D, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hq'
      have hnq : ¬Squarefree q := fun h => hq' (mem_filter.mpr ⟨hq, h⟩)
      simp [singularCoeff_of_not_squarefree hnq]
    _ ≤ ∑ q ∈ D, f (g q).2 := sum_le_sum fun q hq => weighted_norm_bound (mem_filter.mp hq).2
    _ = ∑ x ∈ D.image g, f x.2 := by
      rw [sum_image]
      intro q _ q' _ h
      rw [← hg q, ← hg q', h]
    _ ≤ ∑ x ∈ n.divisors ×ˢ range R, f x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p.2)
    _ = (n.divisors.card : ℝ) * (∑ r ∈ range R, f r) := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * ∑' r, f r :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => hf j)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [seriesTailConstant, show (∑' r, f r) = 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ)) from
        tsum_mul_left]
      ring

lemma singular_uniform_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n R : ℕ, 0 < n → Even n → 0 < R →
      |singularTrunc R n - series n| ≤ K * (n.divisors.card : ℝ) / (R : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨seriesTailConstant, tailConstant_nonneg, fun n R hn he hR => ?_⟩
  let f : ℕ → ℝ := singularCoeff n
  let g : ℕ → ℝ := fun q => ‖f q‖ * (q : ℝ) ^ (1 / 4 : ℝ)
  have hg (q : ℕ) : 0 ≤ g q := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hgs : Summable g := summable_of_sum_le hg (weighted_sums_le hn)
  have hgB : (∑' q, g q) ≤ seriesTailConstant * (n.divisors.card : ℝ) :=
    hgs.tsum_le_of_sum_le (weighted_sums_le hn)
  have hs : Summable (fun q => ‖f q‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgs
    intro q
    rcases q.eq_zero_or_pos with rfl | hq
    · simp [f, g]
    · exact le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hq) (by norm_num))
  have hsum := singularCoeff_tsum_eq_series hn he hs
  have htrunc : (∑ q ∈ range (R + 1), f q) = singularTrunc R n := by
    have h := sum_range_add_sum_Ico f (show 1 ≤ R + 1 by omega)
    rw [sum_range_one, show f 0 = 0 from singularCoeff_zero _, zero_add,
      Ico_add_one_right_eq_Icc] at h
    exact h.symm
  have hInject : Function.Injective (fun j : ℕ => j + (R + 1)) :=
    fun _ _ h => Nat.add_right_cancel h
  have htail : Summable (fun j => ‖f (j + (R + 1))‖) :=
    hs.comp_injective hInject
  have hsplit := hs.of_norm.sum_add_tsum_nat_add (R + 1)
  rw [htrunc, hsum] at hsplit
  have hRpow : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _
  calc
    _ = ‖∑' j : ℕ, f (j + (R + 1))‖ := by
      rw [← hsplit, sub_add_cancel_left, abs_neg, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, ‖f (j + (R + 1))‖ := norm_tsum_le_tsum_norm htail
    _ ≤ _ := by
      apply (le_div_iff₀ hRpow).mpr
      rw [← tsum_mul_right]
      have hshift : Summable (fun j : ℕ => g (j + (R + 1))) :=
        hgs.comp_injective hInject
      calc
        _ ≤ ∑' j : ℕ, g (j + (R + 1)) := by
          apply (htail.mul_right _).tsum_le_tsum _ hshift
          intro j
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show R ≤ j + (R + 1) by omega))
            (by norm_num)
        _ ≤ ∑' j : ℕ, g j := tsum_comp_le_tsum_of_inj hgs hg hInject
        _ ≤ _ := hgB

private lemma cutoff_power_lower {X : ℕ} (hX : 8 ≤ X) :
    0 < GoldbachGRHBudget.cutoff X ∧ (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (GoldbachGRHBudget.cutoff X : ℝ) ^ (1 / 4 : ℝ) := by
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX3 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX) (by norm_num)
  have hf : (X : ℝ) ^ (1 / 3 : ℝ) < (GoldbachGRHBudget.cutoff X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ : (X : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (GoldbachGRHBudget.cutoff X : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (GoldbachGRHBudget.cutoff X : ℝ) := by linarith
  refine ⟨Nat.cast_pos.mp hQ0, ?_⟩
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    _ ≤ (X : ℝ) ^ (1 / 12 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
    _ = ((X : ℝ) ^ (1 / 3 : ℝ) / 2) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ (by norm_num)

private lemma divisors_uniform_power :
    ∃ B : ℝ, 0 < B ∧ ∀ X n : ℕ, 0 < n → n ≤ 2 * X →
      (n.divisors.card : ℝ) ≤ B * (X : ℝ) ^ (1 / 24 : ℝ) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  refine ⟨(2 * A) ^ (1 / 24 : ℝ), by positivity, fun X n hn hXY => ?_⟩
  have hX : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hXY
  calc
    (n.divisors.card : ℝ) =
        ((n.divisors.card : ℝ) ^ (24 : ℕ)) ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    _ ≤ ((2 * A) * (X : ℝ)) ^ (1 / 24 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      calc
        _ ≤ A * (n : ℝ) := hdiv n hn.ne'
        _ ≤ A * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hX hA.le
        _ = _ := by ring
    _ = _ := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)

open GoldbachExplicitModeledMajor (coefficient coefficient_not_squarefree)

theorem real_coefficient {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    (coefficient q n).re = singularCoeff n q := by
  by_cases hs : Squarefree q
  · obtain ⟨d, m, rfl, hd, hm, hcoef⟩ := BandTail.coefficient_factorization q n hs hn
    have hg : (d * m).gcd n = d := by
      rw [Nat.mul_comm d m, Nat.Coprime.gcd_mul_left_cancel d hm,
        Nat.gcd_eq_left hd]
    have ht := ModelCount.term_mul d m n hs hg
    rw [hcoef, Complex.ofReal_re, singularCoeff,
      GeneralTargets.ramanujanInt_cast_eq hq.ne']
    rw [div_pow] at ht
    calc
      _ = (d.totient : ℝ)⁻¹ *
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) * ((m.totient : ℝ)^2)⁻¹) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = _ := ht.symm.trans (by ring)
  · rw [coefficient_not_squarefree n hq hs]
    simp [singularCoeff, hs]

private theorem trunc_eq (n : ℕ) (hn : 0 < n) :
    SixCellWideModel.trunc n = singularTrunc (GoldbachGRHBudget.cutoff n) n :=
  sum_congr rfl fun q hq => real_coefficient hn (mem_Icc.mp hq).1

theorem singularTrunc_deviation_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X n : ℕ, 8 ≤ X → 0 < n → n ≤ 2 * X → Even n →
      |singularTrunc (GoldbachGRHBudget.cutoff X) n - series n| ≤
        K * (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
  obtain ⟨K, hK, htail⟩ := singular_uniform_bound
  obtain ⟨B, hB, hdiv⟩ := divisors_uniform_power
  refine ⟨2 * K * B, by positivity, ?_⟩
  intro X n hX hn hnX he
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ := cutoff_power_lower hX
  have hRpow : 0 < (GoldbachGRHBudget.cutoff X : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hQ.1) _
  calc
    _ ≤ K * (n.divisors.card : ℝ) / (GoldbachGRHBudget.cutoff X : ℝ) ^ (1 / 4 : ℝ) :=
      htail n (GoldbachGRHBudget.cutoff X) hn he hQ.1
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / (GoldbachGRHBudget.cutoff X : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv X n hn hnX) hK) hRpow.le
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQ.2
    _ = (2 * K * B) * (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
      have hratio : (X : ℝ) ^ (1 / 24 : ℝ) / (X : ℝ) ^ (1 / 12 : ℝ) =
          (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
        rw [← Real.rpow_sub hX0]
        norm_num
      rw [← hratio]
      ring

theorem trunc_to_series :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 8 ≤ n → Even n →
      |SixCellWideModel.trunc n - series n| ≤ K * (n : ℝ) ^ (-(1 / 24 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := singularTrunc_deviation_bound
  refine ⟨K, hK, ?_⟩
  intro n hn he
  rw [trunc_eq n (by omega)]
  exact h n n hn (by omega) (by omega) he

end
end SixCellArithmetic
