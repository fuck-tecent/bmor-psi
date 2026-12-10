import Mathlib
import Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyOffcenterSaving
import Conjectures.Goldbach.AlpogeWangLowFareyPlancherelShift
import Conjectures.Goldbach.AlpogeWangLowFareyRamanujanArcEnergy
import Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson
import Conjectures.Goldbach.AlpogeWangLowFareyWeightedArcError
import Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeSubtraction

namespace AlpogeWangLowFareyCancel

open Finset MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section


def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

def FT (g : ℝ → ℂ) : ℝ → ℂ :=
  FourierTransform.fourier g

def reduced (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (Nat.Coprime · q)

def ramanujan (q : ℕ) (f : ℤ) : ℂ :=
  ∑ b ∈ reduced q, e ((f : ℝ) * (b : ℝ) / (q : ℝ))

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (t : ℝ) : e (-t) = star (e t) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (t : ℝ) (m : ℤ) : e (t + (m : ℝ)) = e t := by
  rw [e_add, e_int, mul_one]

lemma real_inner_eq (v w : ℝ) : inner ℝ v w = v * w := by
  rw [RCLike.inner_apply', conj_trivial, mul_comm]

lemma continuous_cexp_ofReal_mul_I {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} (hg : Continuous g) :
    Continuous (fun a : α => Complex.exp (((g a : ℝ) : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hg).mul continuous_const)

lemma continuous_finset_sum' {ι : Type} [DecidableEq ι]
    (t : Finset ι) (g : ι → ℝ → ℂ) (hg : ∀ i ∈ t, Continuous (g i)) :
    Continuous (fun α => ∑ i ∈ t, g i α) := by
  induction t using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : ℝ => ∑ i ∈ (∅ : Finset ι), g i 0) = fun _ => 0 := by ext; simp
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert x s hx ih =>
    have h1 : (fun α => ∑ i ∈ insert x s, g i α) = fun α => g x α + ∑ i ∈ s, g i α := by
      ext α; exact Finset.sum_insert hx
    rw [h1]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma integrable_finset_sum' {ι : Type} [DecidableEq ι] {μ : Measure ℝ}
    (t : Finset ι) (g : ι → ℝ → ℂ) (hg : ∀ i ∈ t, Integrable (g i) μ) :
    Integrable (fun α => ∑ i ∈ t, g i α) μ := by
  induction t using Finset.induction_on with
  | empty =>
    have h0 : (fun α : ℝ => ∑ i ∈ (∅ : Finset ι), g i α) = fun _ => 0 := by ext; simp
    rw [h0]
    exact integrable_zero ℝ ℂ μ
  | @insert x s hx ih =>
    have h1 : (fun α => ∑ i ∈ insert x s, g i α) = fun α => g x α + ∑ i ∈ s, g i α := by
      ext α; exact Finset.sum_insert hx
    rw [h1]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Elementary growth, divisor bound, and wide-chart geometry -/

lemma rpow_one_mul {X a : ℝ} (hX : 0 < X) : X * X ^ a = X ^ (1 + a) := by
  rw [Real.rpow_add hX, Real.rpow_one]

lemma rpow_mul_one {X a : ℝ} (hX : 0 < X) : X ^ a * X = X ^ (a + 1) := by
  rw [Real.rpow_add hX, Real.rpow_one]

lemma rpow_div_one {X a : ℝ} (hX : 0 < X) : X ^ a / X = X ^ (a - 1) := by
  rw [Real.rpow_sub hX, Real.rpow_one]

lemma exists_rpow_ge {α B : ℝ} (hα : 0 < α) (hB : 1 ≤ B) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → B ≤ X ^ α := by
  refine ⟨max 2 (B ^ (1 / α)), le_max_left _ _, ?_⟩
  intro X hX
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have h1 : B ^ (1 / α) ≤ X := (le_max_right _ _).trans hX
  have h2 : (B ^ (1 / α)) ^ α ≤ X ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) h1 hα.le
  rw [← Real.rpow_mul hB0.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  exact h2

lemma card_divisors_le_rpow {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ τ := by
  let K : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / τ)) + 1
  let B : ℝ := 1 + 1 / (τ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have : 0 ≤ 1 / (τ * Real.log 2) := by positivity
    linarith
  refine ⟨B ^ K, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hdiv_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  have hn_prod : (n : ℝ) ^ τ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ τ := by
    have hfac : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      have h1 := Nat.factorization_prod_pow_eq_self (f := n.factorization)
        (fun p hp => Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp))
      have hne : (n.factorization.prod fun p k => p ^ k) ≠ 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_ne_zero_iff.mpr fun p hp =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)).ne_zero
      have heq := Nat.factorization_inj hne hn0 h1
      simpa [Finsupp.prod, Nat.support_factorization] using heq
    have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [← hfac]
      push_cast
      rfl
    have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) →
        (∏ x ∈ s, f x) ^ τ = ∏ x ∈ s, (f x) ^ τ := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx,
          Real.mul_rpow (hf x (Finset.mem_insert_self x s))
            (Finset.prod_nonneg fun y hy => hf y (Finset.mem_insert_of_mem hy)),
          ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))]
    rw [h1, hprod_rpow _ _ (fun p _ => by positivity)]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ τ ≤
        if p < K then B else 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    let a : ℕ := n.factorization p
    have hpow_eq : ((p : ℝ) ^ a) ^ τ = ((p : ℝ) ^ τ) ^ a := by
      rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hppos.le,
        ← Real.rpow_natCast ((p : ℝ) ^ τ) a, ← Real.rpow_mul hppos.le, mul_comm]
    rw [hpow_eq]
    split_ifs with hlt
    · have h2τ : (2 : ℝ) ^ τ ≤ (p : ℝ) ^ τ := Real.rpow_le_rpow (by norm_num) hp2 hτ.le
      have h2τ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ τ := Real.one_le_rpow (by norm_num) hτ.le
      have hden_ge : ((2 : ℝ) ^ τ) ^ a ≤ ((p : ℝ) ^ τ) ^ a :=
        pow_le_pow_left₀ (by positivity) h2τ a
      have hexp : (a : ℝ) * (τ * Real.log 2) + 1 ≤ ((2 : ℝ) ^ τ) ^ a := by
        have h1 : (a : ℝ) * (τ * Real.log 2) + 1 ≤ Real.exp ((a : ℝ) * (τ * Real.log 2)) :=
          Real.add_one_le_exp _
        have h2 : Real.exp ((a : ℝ) * (τ * Real.log 2)) = ((2 : ℝ) ^ τ) ^ a := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ τ) a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        linarith
      have hle1 : ((a + 1 : ℕ) : ℝ) ≤ B * ((2 : ℝ) ^ τ) ^ a := by
        have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ a := one_le_pow₀ h2τ_ge1
        have ha_le : (a : ℝ) ≤ (1 / (τ * Real.log 2)) * ((2 : ℝ) ^ τ) ^ a := by
          rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hτ hlog2)]
          linarith
        dsimp only [B]
        push_cast
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      exact hle1.trans (mul_le_mul_of_nonneg_left hden_ge (by positivity))
    · push Not at hlt
      have hK_ge : (2 : ℝ) ^ (1 / τ) ≤ (p : ℝ) := by
        have h1 : (Nat.ceil ((2 : ℝ) ^ (1 / τ)) : ℝ) ≤ (p : ℝ) := by
          have : Nat.ceil ((2 : ℝ) ^ (1 / τ)) ≤ p := by dsimp [K] at hlt; omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hpτ : (2 : ℝ) ≤ (p : ℝ) ^ τ := by
        have h1 := Real.rpow_le_rpow (by positivity) hK_ge hτ.le
        rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hτ.ne',
          Real.rpow_one] at h1
      have h2a : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        have hnat : a + 1 ≤ 2 ^ a := by
          induction a with
          | zero => norm_num
          | succ m ihm =>
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
            omega
        exact_mod_cast hnat
      have hpa : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ τ) ^ a := pow_le_pow_left₀ (by norm_num) hpτ a
      rw [div_le_one (by positivity)]
      exact h2a.trans hpa
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ τ ≤ B ^ K := by
    rw [hdiv_prod, hn_prod, ← Finset.prod_div_distrib]
    have h1 : (∏ p ∈ n.primeFactors,
          ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ τ) ≤
        ∏ p ∈ n.primeFactors, (if p < K then B else 1) := by
      have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
          (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
            (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
              (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
            (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp))
            (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
      exact hprod_mono n.primeFactors _ _ (fun p _ => by positivity) hfactor
    have h2 : (∏ p ∈ n.primeFactors, (if p < K then B else 1)) =
        B ^ (n.primeFactors.filter (· < K)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard : (n.primeFactors.filter (· < K)).card ≤ K := by
      have hsub : n.primeFactors.filter (· < K) ⊆ Finset.range K := by
        intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
    exact (h1.trans_eq h2).trans (pow_le_pow_right₀ hB1 hcard)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) τ)).mp hprod_le

lemma wide_chart_geometry (Q R r X H : ℝ) (hQ : 0 < Q) (hR : 0 < R)
    (hr : 0 ≤ r) (hX : 0 ≤ X)
    (hsep : 2 * Q / R + Q * R * r < 1) (hH : Q * (1 + X * r) < H)
    (q q' : ℕ) (b b' : ℤ) (α : ℝ)
    (hq : 0 < q) (hq' : 0 < q') (hqQ : (q : ℝ) ≤ Q) (hq'R : (q' : ℝ) ≤ R)
    (hcop : b.natAbs.Coprime q) (hcop' : b'.natAbs.Coprime q')
    (hα : |α - (b : ℝ) / q| ≤ r) (hα' : |α - (b' : ℝ) / q'| ≤ 2 / ((q' : ℝ) * R)) :
    q = q' ∧ b = b' ∧ (q' : ℝ) * (1 + X * |α - (b' : ℝ) / q'|) < H := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'r : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hdiff : |(b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ)| ≤ r + 2 / ((q' : ℝ) * R) := by
    have h1 : (b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ) =
        -(α - (b : ℝ) / (q : ℝ)) + (α - (b' : ℝ) / (q' : ℝ)) := by ring
    rw [h1]
    calc
      _ ≤ |-(α - (b : ℝ) / (q : ℝ))| + |α - (b' : ℝ) / (q' : ℝ)| := abs_add_le _ _
      _ = |α - (b : ℝ) / (q : ℝ)| + |α - (b' : ℝ) / (q' : ℝ)| := by rw [abs_neg]
      _ ≤ r + 2 / ((q' : ℝ) * R) := (add_le_add hα hα')
  have hcross : |((b * (q' : ℤ) - b' * (q : ℤ) : ℤ) : ℝ)| < 1 := by
    have heq : ((b * (q' : ℤ) - b' * (q : ℤ) : ℤ) : ℝ) =
        (q : ℝ) * (q' : ℝ) * ((b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ)) := by
      push_cast; field_simp
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hqr.le hq'r.le)]
    have h1 : (q : ℝ) * (q' : ℝ) * |(b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ)| ≤
        (q : ℝ) * (q' : ℝ) * (r + 2 / ((q' : ℝ) * R)) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have h2 : (q : ℝ) * (q' : ℝ) * (r + 2 / ((q' : ℝ) * R)) =
        2 * (q : ℝ) / R + (q : ℝ) * (q' : ℝ) * r := by field_simp; ring
    have h3 : 2 * (q : ℝ) / R ≤ 2 * Q / R :=
      div_le_div_of_nonneg_right (by linarith) hR.le
    have h4 : (q : ℝ) * (q' : ℝ) * r ≤ Q * R * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul hqQ hq'R hq'r.le hQ.le) hr
    linarith
  have hzero_z : b * (q' : ℤ) - b' * (q : ℤ) = 0 := by
    by_contra hne
    have hge1 : (1 : ℤ) ≤ |b * (q' : ℤ) - b' * (q : ℤ)| := Int.one_le_abs hne
    have hge1r : (1 : ℝ) ≤ |((b * (q' : ℤ) - b' * (q : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast hge1
    linarith
  have hcross_eq : b * (q' : ℤ) = b' * (q : ℤ) := sub_eq_zero.mp hzero_z
  have hq_dvd : q ∣ q' := by
    have h1 : (q : ℤ) ∣ b * (q' : ℤ) := ⟨b', by rw [hcross_eq, mul_comm]⟩
    have h2 : q ∣ b.natAbs * q' := by
      have := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_mul] using this
    exact (hcop.symm.dvd_of_dvd_mul_left h2)
  have hq'_dvd : q' ∣ q := by
    have h1 : (q' : ℤ) ∣ b' * (q : ℤ) := ⟨b, by rw [← hcross_eq, mul_comm]⟩
    have h2 : q' ∣ b'.natAbs * q := by
      have := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_mul] using this
    exact (hcop'.symm.dvd_of_dvd_mul_left h2)
  have hqq' : q = q' := Nat.dvd_antisymm hq_dvd hq'_dvd
  have hbb' : b = b' := by
    subst hqq'
    exact mul_right_cancel₀ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0) hcross_eq
  refine ⟨hqq', hbb', ?_⟩
  subst hqq'; subst hbb'
  have h1 : (q : ℝ) * (1 + X * |α - (b : ℝ) / (q : ℝ)|) ≤ Q * (1 + X * r) := by
    apply mul_le_mul hqQ _ (by positivity) hQ.le
    have := mul_le_mul_of_nonneg_left hα hX
    linarith
  exact lt_of_le_of_lt h1 hH

lemma sum_inv_Icc_le (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ (Q : ℝ) := by
  calc
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ Finset.Icc 1 Q, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
          exact div_le_one_of_le₀ hq1 (by linarith)
    _ = (Q : ℝ) := by simp [Nat.card_Icc]

lemma sum_inv_Icc_le_log (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
  induction Q with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hstep : ∑ q ∈ Finset.Icc 1 (m + 2), (1 : ℝ) / (q : ℝ) =
          (∑ q ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (q : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), add_comm]
      rw [hstep]
      have hih := ih hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm2_pos)
      rw [Real.log_div hm1_pos.ne' hm2_pos.ne'] at hlog
      have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -(1 / ((m + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      change (∑ q ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (q : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ) ≤
        1 + Real.log ((m + 2 : ℕ) : ℝ)
      linarith

lemma sum_inv_Icc_le_rpow (Q : ℕ) (hQ : 1 ≤ Q) {τ : ℝ} (hτ : 0 < τ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ (1 + 1 / τ) * (Q : ℝ) ^ τ := by
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hQpow : (1 : ℝ) ≤ (Q : ℝ) ^ τ := Real.one_le_rpow hQ1 hτ.le
  have hlog_pow : Real.log ((Q : ℝ) ^ τ) ≤ (Q : ℝ) ^ τ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQpos τ)
  rw [Real.log_rpow hQpos] at hlog_pow
  have hlog_le : Real.log (Q : ℝ) ≤ (1 / τ) * (Q : ℝ) ^ τ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ]
    linarith
  calc
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (Q : ℝ) := sum_inv_Icc_le_log Q hQ
    _ ≤ (Q : ℝ) ^ τ + (1 / τ) * (Q : ℝ) ^ τ := by linarith
    _ = (1 + 1 / τ) * (Q : ℝ) ^ τ := by ring

/-! ### Section 2: Ramanujan sum divisor identity and tail bound -/

lemma sum_geom_e_div (g : ℕ) (hg : 0 < g) (f : ℤ) :
    ∑ k ∈ Finset.range g, e ((f : ℝ) * (k : ℝ) / (g : ℝ)) =
      if (g : ℤ) ∣ f then (g : ℂ) else 0 := by
  let z : ℂ := e ((f : ℝ) / (g : ℝ))
  have hpow : ∀ k : ℕ, e ((f : ℝ) * (k : ℝ) / (g : ℝ)) = z ^ k := by
    intro k
    dsimp only [z, e]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hz1 : z = 1 := by
      dsimp only [z]
      have hdiv : (f : ℝ) / (g : ℝ) = (m : ℝ) := by
        have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        have hmr : (f : ℝ) = (g : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [hmr, mul_div_cancel_left₀ _ hgr]
      rw [hdiv, e_int]
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp only [z, e] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨m, hm⟩ := hz1
      have h1 : (((2 * Real.pi * ((f : ℝ) / (g : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
        calc
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = _ := by push_cast; ring
      have h2 : 2 * Real.pi * ((f : ℝ) / (g : ℝ)) = 2 * Real.pi * (m : ℝ) := by
        have := mul_right_cancel₀ Complex.I_ne_zero h1
        exact Complex.ofReal_injective this
      have h3 : (f : ℝ) / (g : ℝ) = (m : ℝ) :=
        mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2
      have h4 : (f : ℝ) = (g : ℝ) * (m : ℝ) := by
        have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        exact (div_eq_iff hgr).mp h3 |>.trans (mul_comm _ _)
      have h5 : f = (g : ℤ) * m := by exact_mod_cast h4
      exact hdvd ⟨m, h5⟩
    have hzg : z ^ g = 1 := by
      rw [← hpow g]
      have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      rw [mul_div_cancel_right₀ _ hgr, e_int]
    have hgeom : (∑ k ∈ Finset.range g, z ^ k) * (z - 1) = z ^ g - 1 := by
      simpa [mul_comm] using geom_sum_mul z g
    rw [hzg, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

lemma sum_divisors_ramanujan (g : ℕ) (hg : 0 < g) (f : ℤ) :
    ∑ q ∈ g.divisors, ramanujan q f = if (g : ℤ) ∣ f then (g : ℂ) else 0 := by
  rw [← sum_geom_e_div g hg f]
  unfold ramanujan
  rw [← Finset.sum_sigma (s := g.divisors) (t := reduced) (f := fun p => e ((f : ℝ) * (p.2 : ℝ) / (p.1 : ℝ)))]
  refine Finset.sum_bij (fun p _ => (g / p.1) * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, reduced, Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨⟨hqd, _⟩, hb_lt, _⟩ := hp
    have hq_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hqd hg
    have hgq_pos : 0 < g / p.1 := Nat.div_pos (Nat.le_of_dvd hg hqd) hq_pos
    calc
      (g / p.1) * p.2 < (g / p.1) * p.1 := Nat.mul_lt_mul_of_pos_left hb_lt hgq_pos
      _ = g := Nat.div_mul_cancel hqd
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisors, reduced, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    obtain ⟨⟨hq1, _⟩, _, hcop1⟩ := hp₁
    obtain ⟨⟨hq2, _⟩, _, hcop2⟩ := hp₂
    have hq1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hq1 hg
    have hq2_pos : 0 < p₂.1 := Nat.pos_of_dvd_of_pos hq2 hg
    have hg1 : Nat.gcd ((g / p₁.1) * p₁.2) g = g / p₁.1 := by
      have htmp : Nat.gcd ((g / p₁.1) * p₁.2) ((g / p₁.1) * p₁.1) = g / p₁.1 := by
        rw [Nat.gcd_mul_left, hcop1.gcd_eq_one, mul_one]
      rwa [Nat.div_mul_cancel hq1] at htmp
    have hg2 : Nat.gcd ((g / p₂.1) * p₂.2) g = g / p₂.1 := by
      have htmp : Nat.gcd ((g / p₂.1) * p₂.2) ((g / p₂.1) * p₂.1) = g / p₂.1 := by
        rw [Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]
      rwa [Nat.div_mul_cancel hq2] at htmp
    have hdiv_eq : g / p₁.1 = g / p₂.1 := by rw [← hg1, ← hg2, heq]
    have hq_eq : p₁.1 = p₂.1 := by
      have h1 : (g / p₁.1) * p₁.1 = (g / p₁.1) * p₂.1 := by
        rw [Nat.div_mul_cancel hq1, hdiv_eq, Nat.div_mul_cancel hq2]
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hg hq1) hq1_pos) h1
    have hb_eq : p₁.2 = p₂.2 := by
      rw [hq_eq] at heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hg hq2) hq2_pos) heq
    cases p₁; cases p₂; simp only at hq_eq hb_eq; subst hq_eq; subst hb_eq; rfl
  · intro k hk
    have hk_lt : k < g := Finset.mem_range.mp hk
    let d : ℕ := Nat.gcd k g
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k hg
    have hd_dvd : d ∣ g := Nat.gcd_dvd_right k g
    let q : ℕ := g / d
    let b : ℕ := k / d
    have hq_dvd : q ∣ g := Nat.div_dvd_of_dvd hd_dvd
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hg hd_dvd) hd_pos
    have hgq : g / q = d := Nat.div_div_self hd_dvd hg.ne'
    have hcop : b.Coprime q := Nat.coprime_div_gcd_div_gcd hd_pos
    have hb_lt : b < q := by
      have h1 : d * b < d * q := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left k g), Nat.mul_div_cancel' hd_dvd]
        exact hk_lt
      exact Nat.lt_of_mul_lt_mul_left h1
    refine ⟨⟨q, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors, reduced, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hq_dvd, hg.ne'⟩, hb_lt, hcop⟩
    · rw [hgq]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left k g)
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hqd : p.1 ∣ g := hp.1.1
    have hq_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hqd hg
    have hmul : ((g / p.1 : ℕ) : ℝ) * (p.1 : ℝ) = (g : ℝ) := by exact_mod_cast Nat.div_mul_cancel hqd
    congr 1
    have hqr : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hgqr : ((g / p.1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hg hqd) hq_pos).ne'
    push_cast
    rw [← hmul]
    field_simp

lemma ramanujan_moebius_formula (q : ℕ) (hq : 0 < q) (f : ℤ) :
    ramanujan q f =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if (d : ℤ) ∣ f then (d : ℂ) else 0) := by
  have h1 : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if (d : ℤ) ∣ f then (d : ℂ) else 0) =
      ∑ d ∈ q.divisors, ∑ r ∈ d.divisors,
        (ArithmeticFunction.moebius (q / d) : ℂ) * ramanujan r f := by
    apply Finset.sum_congr rfl
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← sum_divisors_ramanujan d hd_pos f, Finset.mul_sum]
  rw [h1]
  -- Swap sum over `r ∣ d ∣ q`
  have hswap :
      (∑ d ∈ q.divisors, ∑ r ∈ d.divisors,
        (ArithmeticFunction.moebius (q / d) : ℂ) * ramanujan r f) =
      ∑ r ∈ q.divisors,
        (∑ m ∈ (q / r).divisors, (ArithmeticFunction.moebius m : ℂ)) * ramanujan r f := by
    calc
      _ = ∑ d ∈ q.divisors, ∑ r ∈ q.divisors,
            if r ∣ d then (ArithmeticFunction.moebius (q / d) : ℂ) * ramanujan r f else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext r
          simp only [Finset.mem_filter, Nat.mem_divisors]
          have hdq := Nat.dvd_of_mem_divisors hd
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
          exact ⟨fun ⟨hrd, _⟩ => ⟨⟨dvd_trans hrd hdq, hq.ne'⟩, hrd⟩, fun ⟨_, hrd⟩ => ⟨hrd, hd0⟩⟩
      _ = ∑ r ∈ q.divisors, ∑ d ∈ q.divisors.filter (r ∣ ·),
            (ArithmeticFunction.moebius (q / d) : ℂ) * ramanujan r f := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_filter]
      _ = ∑ r ∈ q.divisors,
            (∑ m ∈ (q / r).divisors, (ArithmeticFunction.moebius m : ℂ)) * ramanujan r f := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.sum_mul]
          have hrq : r ∣ q := Nat.dvd_of_mem_divisors hr
          have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
          have hqr_pos : 0 < q / r := Nat.div_pos (Nat.le_of_dvd hq hrq) hrpos
          refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
            obtain ⟨⟨hdq, _⟩, hrd⟩ := hd
            refine ⟨?_, hqr_pos.ne'⟩
            obtain ⟨k, hk⟩ := hdq
            obtain ⟨t, ht⟩ := hrd
            have hq_eq : q = r * (t * k) := by rw [hk, ht, mul_assoc]
            have hqr_eq : q / r = t * k := by
              rw [hq_eq, Nat.mul_div_cancel_left _ hrpos]
            have hqd_eq : q / d = k := by
              rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hq)]
            rw [hqr_eq, hqd_eq]
            exact dvd_mul_left k t
          · intro d₁ hd₁ d₂ hd₂ heq
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
            have h1 : d₁ * (q / d₁) = q := Nat.mul_div_cancel' hd₁.1.1
            have h2 : d₂ * (q / d₂) = q := Nat.mul_div_cancel' hd₂.1.1
            have hpos : 0 < q / d₁ := Nat.div_pos (Nat.le_of_dvd hq hd₁.1.1)
              (Nat.pos_of_dvd_of_pos hd₁.1.1 hq)
            rw [← heq] at h2
            exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
          · intro m hm
            simp only [Nat.mem_divisors] at hm
            obtain ⟨hmqr, _⟩ := hm
            have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmqr hqr_pos
            have hmq : m ∣ q := dvd_trans hmqr (Nat.div_dvd_of_dvd hrq)
            refine ⟨q / m, ?_, Nat.div_div_self hmq hq.ne'⟩
            simp only [Finset.mem_filter, Nat.mem_divisors]
            refine ⟨⟨Nat.div_dvd_of_dvd hmq, hq.ne'⟩, ?_⟩
            obtain ⟨t, ht⟩ := hmqr
            have hqm : q / m = r * t := by
              have hqeq : q = m * (r * t) := by
                have := Nat.mul_div_cancel' hrq
                rw [ht] at this
                linarith
              rw [hqeq, Nat.mul_div_cancel_left _ hmpos]
            rw [hqm]
            exact dvd_mul_right r t
          · intro d _; rfl
  rw [hswap]
  have hmoeb : ∀ m : ℕ, 0 < m →
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) = if m = 1 then 1 else 0 := by
    intro m hm
    have hz : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) = if m = 1 then 1 else 0 := by
      have h1 := congrArg (fun fn : ArithmeticFunction ℤ => fn m) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun x y => (ArithmeticFunction.moebius x : ℤ) *
          (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h1
      have hlhs : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) *
          (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d)) =
          ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdiv_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv_pos.ne']
      rw [hlhs, ArithmeticFunction.one_apply] at h1
      exact h1
    have hcast := congrArg (fun z : ℤ => (z : ℂ)) hz
    push_cast at hcast
    split_ifs at hcast ⊢ <;> simpa using hcast
  have hterm : ∀ r ∈ q.divisors,
      (∑ m ∈ (q / r).divisors, (ArithmeticFunction.moebius m : ℂ)) * ramanujan r f =
        if r = q then ramanujan q f else 0 := by
    intro r hr
    have hrq := Nat.dvd_of_mem_divisors hr
    have hrpos := Nat.pos_of_mem_divisors hr
    have hqr_pos : 0 < q / r := Nat.div_pos (Nat.le_of_dvd hq hrq) hrpos
    rw [hmoeb (q / r) hqr_pos]
    by_cases heq : r = q
    · subst heq; simp [Nat.div_self hq]
    · have hne1 : q / r ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hrq
        rw [h1, mul_one] at this
        exact heq this
      simp [hne1, heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hq.ne']

lemma norm_ramanujan_le (q : ℕ) (hq : 0 < q) (f : ℤ) (hf : f ≠ 0) :
    ‖ramanujan q f‖ ≤ (Nat.gcd q f.natAbs : ℝ) * (f.natAbs.divisors.card : ℝ) := by
  rw [ramanujan_moebius_formula q hq f]
  have hfpos : 0 < f.natAbs := Int.natAbs_pos.mpr hf
  have hsub : q.divisors.filter (fun d : ℕ => (d : ℤ) ∣ f) ⊆ f.natAbs.divisors := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    exact ⟨Int.natCast_dvd.mp hd.2, hfpos.ne'⟩
  have hterm : ∀ d ∈ q.divisors,
      ‖(ArithmeticFunction.moebius (q / d) : ℂ) * (if (d : ℤ) ∣ f then (d : ℂ) else 0)‖ ≤
        if (d : ℤ) ∣ f then (Nat.gcd q f.natAbs : ℝ) else 0 := by
    intro d hd
    split_ifs with hdvd
    · rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
      have hmoeb : |(ArithmeticFunction.moebius (q / d) : ℝ)| ≤ 1 := by
        by_cases hsf : Squarefree (q / d)
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast
          rw [abs_pow, abs_neg, abs_one, one_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
      have hd_gcd : d ≤ Nat.gcd q f.natAbs :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq)
          (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) (Int.natCast_dvd.mp hdvd))
      calc
        |(ArithmeticFunction.moebius (q / d) : ℝ)| * (d : ℝ)
            ≤ 1 * (d : ℝ) := mul_le_mul_of_nonneg_right hmoeb (Nat.cast_nonneg d)
        _ = (d : ℝ) := one_mul _
        _ ≤ (Nat.gcd q f.natAbs : ℝ) := by exact_mod_cast hd_gcd
    · simp
  calc
    ‖∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if (d : ℤ) ∣ f then (d : ℂ) else 0)‖
        ≤ ∑ d ∈ q.divisors, ‖(ArithmeticFunction.moebius (q / d) : ℂ) *
            (if (d : ℤ) ∣ f then (d : ℂ) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ q.divisors, (if (d : ℤ) ∣ f then (Nat.gcd q f.natAbs : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ((q.divisors.filter (fun d : ℕ => (d : ℤ) ∣ f)).card : ℝ) * (Nat.gcd q f.natAbs : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natAbs.divisors.card : ℝ) * (Nat.gcd q f.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
    _ = (Nat.gcd q f.natAbs : ℝ) * (f.natAbs.divisors.card : ℝ) := mul_comm _ _

lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hterm : ∀ m ∈ Finset.Ioc a b,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      have hm_gt : a < m := (Finset.mem_Ioc.mp hm).1
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hsucc : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have : m = (m - 1) + 1 := by omega
        exact_mod_cast this
      have hdiff : (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) =
          1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        field_simp; linarith
      rw [hdiff]
      apply one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos)
      have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      nlinarith
    have htel : ∑ m ∈ Finset.Ioc a b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      have h1 : Finset.Ioc a b = (Finset.range (b - a)).image (fun k => k + a + 1) := by
        ext m
        simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - a - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [h1, Finset.sum_image (fun x _ y _ h => by omega)]
      have hsub := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + a : ℕ) : ℝ)) (b - a)
      have hcongr : (∑ k ∈ Finset.range (b - a),
          ((1 : ℝ) / ((k + a + 1 - 1 : ℕ) : ℝ) - 1 / ((k + a + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range (b - a),
          ((1 : ℝ) / ((k + a : ℕ) : ℝ) - 1 / (((k + 1) + a : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        have h1 : k + a + 1 - 1 = k + a := by omega
        have h2 : k + a + 1 = (k + 1) + a := by omega
        rw [h1, h2]
      rw [hcongr, hsub]
      have hba : b - a + a = b := by omega
      simp [hba]
    calc
      ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Ioc a b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel
      _ ≤ 1 / (a : ℝ) := by
          have : 0 ≤ (1 : ℝ) / (b : ℝ) := by positivity
          linarith

lemma tail_gcd_div_sq_sum_le (Q M : ℕ) (hQ : 1 ≤ Q) (f : ℕ) (hf : 0 < f) :
    ∑ q ∈ Finset.Ioc Q M, (Nat.gcd q f : ℝ) / (q : ℝ) ^ 2 ≤
      2 * (f.divisors.card : ℝ) / (Q : ℝ) := by
  have h1 : ∀ q ∈ Finset.Ioc Q M,
      (Nat.gcd q f : ℝ) / (q : ℝ) ^ 2 ≤
        ∑ r ∈ f.divisors, if r ∣ q then (r : ℝ) / (q : ℝ) ^ 2 else 0 := by
    intro q _
    have hmem : Nat.gcd q f ∈ f.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q f, hf.ne'⟩
    have hle := Finset.single_le_sum
      (f := fun r => if r ∣ q then (r : ℝ) / (q : ℝ) ^ 2 else 0)
      (fun r _ => by split_ifs <;> positivity) hmem
    simpa [Nat.gcd_dvd_left q f] using hle
  calc
    ∑ q ∈ Finset.Ioc Q M, (Nat.gcd q f : ℝ) / (q : ℝ) ^ 2
        ≤ ∑ q ∈ Finset.Ioc Q M, ∑ r ∈ f.divisors,
            if r ∣ q then (r : ℝ) / (q : ℝ) ^ 2 else 0 := Finset.sum_le_sum h1
    _ = ∑ r ∈ f.divisors, ∑ q ∈ (Finset.Ioc Q M).filter (r ∣ ·), (r : ℝ) / (q : ℝ) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_filter]
    _ ≤ ∑ _r ∈ f.divisors, (2 : ℝ) / (Q : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
        have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        -- Reindex `q = r * m` with `m ∈ Ioc (Q / r) (M / r)`
        have hre : (∑ q ∈ (Finset.Ioc Q M).filter (r ∣ ·), (r : ℝ) / (q : ℝ) ^ 2) =
            (1 / (r : ℝ)) * ∑ m ∈ Finset.Ioc (Q / r) (M / r), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun q _ => q / r) ?_ ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
            obtain ⟨⟨hQlt, hleM⟩, hrq⟩ := hq
            refine ⟨?_, Nat.div_le_div_right hleM⟩
            by_contra hle
            push Not at hle
            have hmul : q ≤ r * (Q / r) := by
              calc
                q = r * (q / r) := (Nat.mul_div_cancel' hrq).symm
                _ ≤ r * (Q / r) := Nat.mul_le_mul_left r hle
            have := Nat.mul_div_le Q r
            omega
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 := (Finset.mem_filter.mp hq₁).2
            have h2 := (Finset.mem_filter.mp hq₂).2
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          · intro m hm
            simp only [Finset.mem_Ioc] at hm
            refine ⟨r * m, ?_, Nat.mul_div_cancel_left m hr_pos⟩
            simp only [Finset.mem_filter, Finset.mem_Ioc]
            refine ⟨⟨?_, ?_⟩, dvd_mul_right r m⟩
            · have hlt := Nat.lt_div_mul_add (a := Q) hr_pos
              have hm1 : Q / r + 1 ≤ m := hm.1
              have hmul : r * (Q / r + 1) ≤ r * m := Nat.mul_le_mul_left r hm1
              have : r * (Q / r + 1) = Q / r * r + r := by ring
              omega
            · exact (Nat.mul_le_mul_left r hm.2).trans (Nat.mul_div_le M r)
          · intro q hq
            have hrq := (Finset.mem_filter.mp hq).2
            have hq_eq : (q : ℝ) = (r : ℝ) * ((q / r : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hrq).symm
            rw [hq_eq]
            field_simp
        rw [hre]
        by_cases hQr1 : 1 ≤ Q / r
        · have htail := sum_inv_sq_Ioc_le (Q / r) (M / r) hQr1
          have h2Qr : (Q : ℝ) ≤ 2 * (r : ℝ) * ((Q / r : ℕ) : ℝ) := by
            have h1 : Q < r * (Q / r + 1) := by
              have := Nat.lt_div_mul_add (a := Q) hr_pos
              linarith
            have h2 : Q / r + 1 ≤ 2 * (Q / r) := by omega
            have h3 : Q ≤ 2 * r * (Q / r) := by
              have := Nat.mul_le_mul_left r h2
              have : r * (2 * (Q / r)) = 2 * r * (Q / r) := by ring
              omega
            exact_mod_cast h3
          have hdiv_le : (1 / (r : ℝ)) * (1 / ((Q / r : ℕ) : ℝ)) ≤ 2 / (Q : ℝ) := by
            have hpos : (0 : ℝ) < ((Q / r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q / r)
            rw [one_div_mul_one_div, div_le_div_iff₀ (mul_pos hrr hpos) hQr]
            linarith
          exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans hdiv_le
        · have hQr0 : Q / r = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hQr1)
          have hQ_lt_r : (Q : ℝ) ≤ (r : ℝ) := by
            have : Q < r := by
              by_contra hge
              push Not at hge
              have := Nat.div_pos hge hr_pos
              omega
            exact_mod_cast this.le
          have hsum_le2 : ∑ m ∈ Finset.Ioc 0 (M / r), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
            by_cases hM1 : 1 ≤ M / r
            · have hsplit : Finset.Ioc 0 (M / r) = insert 1 (Finset.Ioc 1 (M / r)) := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hnot : (1 : ℕ) ∉ Finset.Ioc 1 (M / r) := by simp
              rw [hsplit, Finset.sum_insert hnot]
              have hrest := sum_inv_sq_Ioc_le 1 (M / r) le_rfl
              norm_num at hrest ⊢
              linarith
            · have hemp : Finset.Ioc 0 (M / r) = ∅ := Finset.Ioc_eq_empty (by omega)
              rw [hemp, Finset.sum_empty]; norm_num
          rw [hQr0]
          have h1 : (1 / (r : ℝ)) * (∑ m ∈ Finset.Ioc 0 (M / r), (1 : ℝ) / (m : ℝ) ^ 2) ≤
              (1 / (r : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
          have h2 : (1 / (r : ℝ)) * 2 ≤ 2 / (Q : ℝ) := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (by norm_num) hQr hQ_lt_r
          exact h1.trans h2
    _ = 2 * (f.divisors.card : ℝ) / (Q : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Section 3: Smooth compact-support 1D Fourier decay -/

lemma deriv_contDiff_1d {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (deriv g) := by
  have heq : deriv g = fun x : ℝ => ContinuousLinearMap.apply ℝ ℂ (1 : ℝ) (fderiv ℝ g x) := by
    ext x
    exact (((hg.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x (hasDerivAt_id x)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (hg.fderiv_right le_top)

lemma iteratedDeriv_support_Icc {lo hi : ℝ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ ⊤ g) (hsupp : Function.support g ⊆ Set.Icc lo hi) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k g) ∧ Function.support (iteratedDeriv k g) ⊆ Set.Icc lo hi := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using ⟨hg, hsupp⟩
  | succ m ih =>
    rw [iteratedDeriv_succ]
    refine ⟨deriv_contDiff_1d ih.1, ?_⟩
    intro x hx
    by_contra hnot
    have hopen : IsOpen (Set.Icc lo hi)ᶜ := isClosed_Icc.isOpen_compl
    have hev : iteratedDeriv m g =ᶠ[nhds x] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hnot) (fun y hy => by
        by_contra hne
        exact hy (ih.2 hne))
    have hz : deriv (iteratedDeriv m g) x = 0 := by rw [hev.deriv_eq, deriv_const]
    exact hx hz

lemma norm_FT_Icc_le {lo hi B : ℝ} (hlo : lo ≤ hi) {g : ℝ → ℂ}
    (hg : Continuous g) (hsupp : Function.support g ⊆ Set.Icc lo hi)
    (hbd : ∀ x : ℝ, ‖g x‖ ≤ B) (t : ℝ) :
    ‖FT g t‖ ≤ (hi - lo) * B := by
  unfold FT
  rw [Real.fourier_eq']
  have hind : (fun v : ℝ => Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I) • g v) =
      Set.indicator (Set.Icc lo hi)
        (fun v : ℝ => Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I) • g v) := by
    ext v
    by_cases hv : v ∈ Set.Icc lo hi
    · simp [Set.indicator_of_mem hv]
    · simp only [Set.indicator_of_notMem hv]
      have h0 : g v = 0 := by by_contra hne; exact hv (hsupp hne)
      rw [h0, smul_zero]
  rw [hind, integral_indicator measurableSet_Icc]
  have hcont : Continuous (fun v : ℝ =>
      Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I) • g v) := by
    have he : Continuous (fun v : ℝ =>
        Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I)) := by
      simp_rw [real_inner_eq]
      exact continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_id.mul continuous_const))
    exact he.smul hg
  have h1 : ‖∫ v in Set.Icc lo hi,
      Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I) • g v‖ ≤
      ∫ v in Set.Icc lo hi,
        ‖Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I) • g v‖ :=
    norm_integral_le_integral_norm _
  have h2 : (∫ v in Set.Icc lo hi,
      ‖Complex.exp (((-2 * Real.pi * inner ℝ v t : ℝ) : ℂ) * Complex.I) • g v‖) ≤
      ∫ _v in Set.Icc lo hi, B := by
    refine setIntegral_mono_on hcont.norm.integrableOn_Icc
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Icc (fun v _ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hbd v
  have h3 : (∫ _v in Set.Icc lo hi, B) = (hi - lo) * B := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
  linarith

lemma FT_iteratedDeriv_Icc {lo hi : ℝ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ ⊤ g) (hsupp : Function.support g ⊆ Set.Icc lo hi) (k : ℕ) (t : ℝ) :
    FT (iteratedDeriv k g) t = (2 * Real.pi * Complex.I * (t : ℂ)) ^ k * FT g t := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have hprev := iteratedDeriv_support_Icc hg hsupp m
    have hnext := iteratedDeriv_support_Icc hg hsupp (m + 1)
    have hint_of : ∀ {h : ℝ → ℂ}, Continuous h → Function.support h ⊆ Set.Icc lo hi → Integrable h := by
      intro h hc hs
      have hind : h = Set.indicator (Set.Icc lo hi) h := by
        ext v; by_cases hv : v ∈ Set.Icc lo hi
        · simp [Set.indicator_of_mem hv]
        · simp only [Set.indicator_of_notMem hv]; by_contra hne; exact hv (hs hne)
      rw [hind]
      exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hint_prev : Integrable (iteratedDeriv m g) := hint_of hprev.1.continuous hprev.2
    have hdiff_prev : Differentiable ℝ (iteratedDeriv m g) := hprev.1.differentiable (by simp)
    have hint_next : Integrable (deriv (iteratedDeriv m g)) := by
      have h1 := hint_of hnext.1.continuous hnext.2
      rwa [iteratedDeriv_succ] at h1
    have hstep := congrArg (fun f => f t) (Real.fourier_deriv hint_prev hdiff_prev hint_next)
    dsimp only at hstep
    rw [iteratedDeriv_succ]
    change FT (deriv (iteratedDeriv m g)) t = _
    unfold FT at ih ⊢
    rw [hstep, smul_eq_mul, ih, pow_succ']
    ring

lemma FT_ofReal_decay {lo hi X ω : ℝ} (hlo : lo ≤ hi) (hX : 0 < X)
    {ψ : ℝ → ℝ} {M : ℕ → ℝ} (hψ : ContDiff ℝ ⊤ ψ)
    (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    (hbd : ∀ j x, |iteratedDeriv j ψ x| ≤ M j * X ^ (ω * (j : ℝ)))
    (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    ‖FT (fun x => (ψ x : ℂ)) t‖ ≤ ((hi - lo) * M k) * (X ^ ω / |t|) ^ k := by
  let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
  have hψC : ContDiff ℝ ⊤ ψC := Complex.ofRealCLM.contDiff.comp hψ
  have hsuppC : Function.support ψC ⊆ Set.Icc lo hi := by
    intro x hx; exact hsupp (by simpa [ψC] using hx)
  have hiter_cd : ∀ j : ℕ, ContDiff ℝ ⊤ (iteratedDeriv j ψ) := by
    intro j
    induction j with
    | zero => simpa [iteratedDeriv_zero] using hψ
    | succ m ihm =>
      rw [iteratedDeriv_succ]
      have heq : deriv (iteratedDeriv m ψ) =
          fun x : ℝ => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (iteratedDeriv m ψ) x) := by
        ext x
        exact (((ihm.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x (hasDerivAt_id x)).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (ihm.fderiv_right le_top)
  have hiterC : ∀ j x, iteratedDeriv j ψC x = ((iteratedDeriv j ψ x : ℝ) : ℂ) := by
    intro j
    induction j with
    | zero => intro x; simp [ψC, iteratedDeriv_zero]
    | succ m ihm =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv m ψC = fun y => ((iteratedDeriv m ψ y : ℝ) : ℂ) := funext ihm
      rw [heq]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv m ψ) x :=
        (hiter_cd m).differentiable (by simp) x
      exact (hdiff.hasDerivAt.ofReal_comp).deriv
  have hid := FT_iteratedDeriv_Icc hψC hsuppC k t
  have hcd := iteratedDeriv_support_Icc hψC hsuppC k
  have hnorm_k := norm_FT_Icc_le hlo hcd.1.continuous hcd.2 (B := M k * X ^ (ω * (k : ℝ)))
    (fun x => by rw [hiterC k x, Complex.norm_real, Real.norm_eq_abs]; exact hbd k x) t
  rw [hid, norm_mul, norm_pow] at hnorm_k
  have hn1 : ‖(2 * Real.pi * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hn1] at hnorm_k
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hdrop : |t| ^ k * ‖FT ψC t‖ ≤ (2 * Real.pi * |t|) ^ k * ‖FT ψC t‖ := by
    have : |t| ^ k ≤ (2 * Real.pi * |t|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg t) (by nlinarith [abs_nonneg t]) k
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hXpow : X ^ (ω * (k : ℝ)) = (X ^ ω) ^ k := by
    rw [← Real.rpow_natCast (X ^ ω) k, ← Real.rpow_mul hX.le]
  have h1 := hdrop.trans hnorm_k
  rw [hXpow] at h1
  have htpos : 0 < |t| := abs_pos.mpr ht
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos htpos k), mul_comm ‖FT ψC t‖]
  linarith [show (hi - lo) * (M k * (X ^ ω) ^ k) = (hi - lo) * M k * (X ^ ω) ^ k by ring]

lemma FT_sq_tail_bound {lo hi X ω r : ℝ} (hlo : lo ≤ hi) (hX : 0 < X) (hr : 0 < r)
    {ψ : ℝ → ℝ} {M : ℕ → ℝ} (hψ : ContDiff ℝ ⊤ ψ)
    (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    (hbd : ∀ j x, |iteratedDeriv j ψ x| ≤ M j * X ^ (ω * (j : ℝ)))
    (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun β : ℝ => X ^ 2 * ‖FT (fun x => (ψ x : ℂ)) (-X * β)‖ ^ 2) ∧
    (∫ β in (Set.Icc (-r) r)ᶜ, X ^ 2 * ‖FT (fun x => (ψ x : ℂ)) (-X * β)‖ ^ 2) ≤
      2 * ((hi - lo) * M k) ^ 2 * X ^ 2 * (X ^ ω / X) ^ (2 * k) * r ^ (1 - (2 * k : ℝ)) := by
  let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
  have hψC : ContDiff ℝ ⊤ ψC := Complex.ofRealCLM.contDiff.comp hψ
  have hsuppC : Function.support ψC ⊆ Set.Icc lo hi := by
    intro x hx; exact hsupp (by simpa [ψC] using hx)
  have hcont_FT : Continuous (FT ψC) := by
    have heq : FT ψC = fun t : ℝ => ∫ v : ℝ,
        Complex.exp (((-2 * Real.pi * (v * t) : ℝ) : ℂ) * Complex.I) * ψC v := by
      ext t; unfold FT; rw [Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [real_inner_eq, smul_eq_mul]
    rw [heq]
    let bnd : ℝ → ℝ := Set.indicator (Set.Icc lo hi) (fun _ => M 0)
    have hbnd_int : Integrable bnd :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine continuous_of_dominated (bound := bnd) ?_ ?_ hbnd_int ?_
    · intro t
      have he : Continuous (fun v : ℝ =>
          Complex.exp (((-2 * Real.pi * (v * t) : ℝ) : ℂ) * Complex.I)) :=
        continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_id.mul continuous_const))
      exact (he.mul hψC.continuous).aestronglyMeasurable
    · intro t
      refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ Set.Icc lo hi
      · simp only [bnd, Set.indicator_of_mem hv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          ψC, Complex.norm_real, Real.norm_eq_abs]
        have := hbd 0 v
        simpa [iteratedDeriv_zero] using this
      · simp only [bnd, Set.indicator_of_notMem hv]
        have h0 : ψC v = 0 := by by_contra hne; exact hv (hsuppC hne)
        simp [h0]
    · refine Filter.Eventually.of_forall fun v => ?_
      have he : Continuous (fun t : ℝ =>
          Complex.exp (((-2 * Real.pi * (v * t) : ℝ) : ℂ) * Complex.I)) :=
        continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id))
      exact he.mul continuous_const
  have hcont_fn : Continuous (fun β : ℝ => X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) :=
    continuous_const.mul (((hcont_FT.comp (continuous_const.mul continuous_id)).norm).pow 2)
  have hbd0 : ∀ t : ℝ, ‖FT ψC t‖ ≤ (hi - lo) * M 0 := fun t => by
    have h1 := norm_FT_Icc_le hlo hψC.continuous hsuppC (B := M 0)
      (fun x => by
        have := hbd 0 x
        simpa [ψC, iteratedDeriv_zero, Real.norm_eq_abs] using this) t
    exact h1
  have hbd1 : ∀ t : ℝ, t ≠ 0 → ‖FT ψC t‖ ≤ ((hi - lo) * M 1) * (X ^ ω / |t|) := fun t ht => by
    simpa using FT_ofReal_decay hlo hX hψ hsupp hbd 1 t ht
  have hint_fn : Integrable (fun β : ℝ => X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) := by
    let B₀ : ℝ := max ((hi - lo) * M 0) ((hi - lo) * M 1 * X ^ ω / X)
    have hB0 : 0 ≤ B₀ := le_trans (le_trans (norm_nonneg (FT ψC 0)) (hbd0 0)) (le_max_left _ _)
    have hdom : ∀ β : ℝ, X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2 ≤ (2 * X ^ 2 * B₀ ^ 2) * (1 + β ^ 2)⁻¹ := by
      intro β
      have hpos : 0 < 1 + β ^ 2 := by positivity
      by_cases hβ : |β| ≤ 1
      · have hβ2 : β ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg β]
        have h1 : ‖FT ψC (-X * β)‖ ≤ B₀ := (hbd0 _).trans (le_max_left _ _)
        have h2 : ‖FT ψC (-X * β)‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : (1 : ℝ) ≤ 2 * (1 + β ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hpos]; linarith
        calc
          X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2 ≤ X ^ 2 * B₀ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg X)
          _ = (X ^ 2 * B₀ ^ 2) * 1 := (mul_one _).symm
          _ ≤ (X ^ 2 * B₀ ^ 2) * (2 * (1 + β ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (2 * X ^ 2 * B₀ ^ 2) * (1 + β ^ 2)⁻¹ := by ring
      · push Not at hβ
        have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, abs_zero] at hβ; linarith
        have ht_ne : -X * β ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hX.ne') hβ_ne
        have h1 := hbd1 (-X * β) ht_ne
        have habs : |-X * β| = X * |β| := by rw [abs_mul, abs_neg, abs_of_pos hX]
        rw [habs] at h1
        have h2 : ‖FT ψC (-X * β)‖ ≤ B₀ / |β| := by
          have hle : (hi - lo) * M 1 * X ^ ω / X ≤ B₀ := le_max_right _ _
          have heq : (hi - lo) * M 1 * (X ^ ω / (X * |β|)) =
              ((hi - lo) * M 1 * X ^ ω / X) / |β| := by ring
          rw [heq] at h1
          exact h1.trans (div_le_div_of_nonneg_right hle (abs_nonneg β))
        have h3 : ‖FT ψC (-X * β)‖ ^ 2 ≤ B₀ ^ 2 / β ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          rwa [div_pow, sq_abs] at this
        have h4 : 1 / β ^ 2 ≤ 2 * (1 + β ^ 2)⁻¹ := by
          have hβ2_ge : 1 ≤ β ^ 2 := by nlinarith [sq_abs β]
          rw [one_div, ← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_eq_div, div_le_iff₀ (by linarith)]
          linarith
        calc
          X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2 ≤ X ^ 2 * (B₀ ^ 2 / β ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg X)
          _ = (X ^ 2 * B₀ ^ 2) * (1 / β ^ 2) := by ring
          _ ≤ (X ^ 2 * B₀ ^ 2) * (2 * (1 + β ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (2 * X ^ 2 * B₀ ^ 2) * (1 + β ^ 2)⁻¹ := by ring
    refine (integrable_inv_one_add_sq.const_mul (2 * X ^ 2 * B₀ ^ 2)).mono'
      hcont_fn.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun β => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom β
  refine ⟨hint_fn, ?_⟩
  -- Tail bound on `(Icc (-r) r)ᶜ = Iio (-r) ∪ Ioi r`
  have hcompl : (Set.Icc (-r) r)ᶜ = Set.Iio (-r) ∪ Set.Ioi r := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-r)) (Set.Ioi r) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_fn.integrableOn hint_fn.integrableOn]
  let A_k : ℝ := ((hi - lo) * M k) ^ 2 * X ^ 2 * (X ^ ω / X) ^ (2 * k)
  have hpt : ∀ β : ℝ, β ≠ 0 → X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2 ≤ A_k * |β| ^ (-(2 * k : ℝ)) := by
    intro β hβ
    have ht_ne : -X * β ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hX.ne') hβ
    have h1 := FT_ofReal_decay hlo hX hψ hsupp hbd k (-X * β) ht_ne
    have habs : |-X * β| = X * |β| := by rw [abs_mul, abs_neg, abs_of_pos hX]
    rw [habs] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (((hi - lo) * M k) * (X ^ ω / (X * |β|)) ^ k) ^ 2 =
        ((hi - lo) * M k) ^ 2 * (X ^ ω / X) ^ (2 * k) * |β| ^ (-(2 * k : ℝ)) := by
      have hβpos : 0 < |β| := abs_pos.mpr hβ
      rw [mul_pow, ← pow_mul, mul_comm k 2, div_mul_eq_div_div, div_pow,
        div_eq_mul_inv, ← Real.rpow_natCast |β| (2 * k), ← Real.rpow_neg hβpos.le]
      push_cast; ring
    rw [h3] at h2
    calc
      X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2
          ≤ X ^ 2 * (((hi - lo) * M k) ^ 2 * (X ^ ω / X) ^ (2 * k) * |β| ^ (-(2 * k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg X)
      _ = A_k * |β| ^ (-(2 * k : ℝ)) := by dsimp [A_k]; ring
  have hlt : (-(2 * k : ℝ)) < -1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hIoi_eval : (∫ β in Set.Ioi r, A_k * β ^ (-(2 * k : ℝ))) ≤ A_k * r ^ (1 - (2 * k : ℝ)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hr]
    have hden : (1 : ℝ) ≤ (2 * k : ℝ) - 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hrew : -(r ^ (-(2 * k : ℝ) + 1)) / (-(2 * k : ℝ) + 1) =
        r ^ (1 - (2 * k : ℝ)) / ((2 * k : ℝ) - 1) := by
      have hexp : -(2 * k : ℝ) + 1 = 1 - (2 * k : ℝ) := by ring
      rw [hexp]
      have hne : (2 * k : ℝ) - 1 ≠ 0 := by linarith
      have hne' : (1 - (2 * k : ℝ)) ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [A_k]; positivity)
    exact div_le_self (Real.rpow_nonneg hr.le _) hden
  have hIoi_le : (∫ β in Set.Ioi r, X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) ≤ A_k * r ^ (1 - (2 * k : ℝ)) := by
    have hmono : (∫ β in Set.Ioi r, X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) ≤
        ∫ β in Set.Ioi r, A_k * β ^ (-(2 * k : ℝ)) := by
      refine setIntegral_mono_on hint_fn.integrableOn
        ((integrableOn_Ioi_rpow_of_lt hlt hr).const_mul A_k) measurableSet_Ioi ?_
      intro β hβ
      have hβpos : 0 < β := lt_trans hr hβ
      have h1 := hpt β hβpos.ne'
      rwa [abs_of_pos hβpos] at h1
    exact hmono.trans hIoi_eval
  have hIio_le : (∫ β in Set.Iio (-r), X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) ≤ A_k * r ^ (1 - (2 * k : ℝ)) := by
    have hrpow_Iio : IntegrableOn (fun β : ℝ => A_k * |β| ^ (-(2 * k : ℝ))) (Set.Iio (-r)) := by
      rw [← integrable_indicator_iff measurableSet_Iio]
      have h1on : IntegrableOn (fun β : ℝ => A_k * β ^ (-(2 * k : ℝ))) (Set.Ioi r) :=
        (integrableOn_Ioi_rpow_of_lt hlt hr).const_mul A_k
      have h1 : Integrable (Set.indicator (Set.Ioi r) (fun β : ℝ => A_k * β ^ (-(2 * k : ℝ)))) :=
        h1on.integrable_indicator measurableSet_Ioi
      have h2 := h1.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
      have heq : Set.indicator (Set.Iio (-r)) (fun β : ℝ => A_k * |β| ^ (-(2 * k : ℝ))) =
          fun β : ℝ => Set.indicator (Set.Ioi r) (fun y => A_k * y ^ (-(2 * k : ℝ))) ((-1 : ℝ) * β) := by
        ext β
        by_cases hβ : β < -r
        · have hβ' : r < (-1 : ℝ) * β := by linarith
          rw [Set.indicator_of_mem hβ, Set.indicator_of_mem hβ']
          congr 2; rw [neg_one_mul, abs_of_neg (by linarith)]
        · have hβ' : ¬(r < (-1 : ℝ) * β) := by linarith
          rw [Set.indicator_of_notMem hβ, Set.indicator_of_notMem hβ']
      rwa [heq]
    have hmono : (∫ β in Set.Iio (-r), X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) ≤
        ∫ β in Set.Iio (-r), A_k * |β| ^ (-(2 * k : ℝ)) := by
      refine setIntegral_mono_on hint_fn.integrableOn hrpow_Iio measurableSet_Iio ?_
      intro β hβ
      have hβlt : β < -r := hβ
      exact hpt β (by linarith : β ≠ 0)
    have hsym : (∫ β in Set.Iio (-r), A_k * |β| ^ (-(2 * k : ℝ))) =
        ∫ β in Set.Ioi r, A_k * β ^ (-(2 * k : ℝ)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      have heq : (fun β : ℝ => Set.indicator (Set.Iio (-r)) (fun y => A_k * |y| ^ (-(2 * k : ℝ))) β) =
          fun β : ℝ => Set.indicator (Set.Ioi r) (fun y => A_k * y ^ (-(2 * k : ℝ))) ((-1 : ℝ) * β) := by
        ext β
        by_cases hβ : β < -r
        · have hβ' : r < (-1 : ℝ) * β := by linarith
          rw [Set.indicator_of_mem hβ, Set.indicator_of_mem hβ']
          congr 2; rw [neg_one_mul, abs_of_neg (by linarith)]
        · have hβ' : ¬(r < (-1 : ℝ) * β) := by linarith
          rw [Set.indicator_of_notMem hβ, Set.indicator_of_notMem hβ']
      rw [heq, Measure.integral_comp_mul_left
        (Set.indicator (Set.Ioi r) (fun y => A_k * y ^ (-(2 * k : ℝ)))) (-1 : ℝ)]
      norm_num
    exact (hmono.trans_eq hsym).trans hIoi_eval
  have hsum : (∫ β in Set.Iio (-r), X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) +
      (∫ β in Set.Ioi r, X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) ≤ 2 * A_k * r ^ (1 - (2 * k : ℝ)) := by
    linarith
  simpa only [A_k, mul_assoc] using hsum


end

end AlpogeWangLowFareyCancel
