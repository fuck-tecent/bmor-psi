import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs

open Finset BigOperators

namespace FouvryRadziwillComp

/-! ### Section 1: Basic Analytic, Norm, and Totient Helpers -/

lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have hexp : Real.exp 1 < 4 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog : Real.log (Real.exp 1) ≤ Real.log 4 :=
    Real.log_le_log (Real.exp_pos 1) hexp.le
  simpa only [Real.log_exp] using hlog

lemma one_le_log_of_four_le {y : ℝ} (hy : 4 ≤ y) : (1 : ℝ) ≤ Real.log y :=
  one_le_log_four.trans (Real.log_le_log (by norm_num) hy)

lemma norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b)]) h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma nat_le_two_pow_primeFactors_mul_totient {d : ℕ} (hd : 1 ≤ d) :
    d ≤ 2 ^ d.primeFactors.card * d.totient := by
  have hd0 : d ≠ 0 := by omega
  have hprod : d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hd0
    simpa only [Finsupp.prod, Nat.support_factorization] using h.symm
  have htot : d.totient = ∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1) * (p - 1) := by
    have h := Nat.totient_eq_prod_factorization hd0
    simpa only [Finsupp.prod, Nat.support_factorization] using h
  have h2 : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by
    rw [Finset.prod_const]
  rw [htot, h2, ← Finset.prod_mul_distrib]
  conv_lhs => rw [hprod]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpr.two_le
  have he : 1 ≤ d.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpr hd0 (Nat.dvd_of_mem_primeFactors hp)
  have hpow : p ^ (d.factorization p) = p ^ (d.factorization p - 1) * p := by
    conv_lhs => rw [show d.factorization p = (d.factorization p - 1) + 1 by omega, pow_succ]
  rw [hpow]
  have hle : p ≤ 2 * (p - 1) := by omega
  calc
    p ^ (d.factorization p - 1) * p
      ≤ p ^ (d.factorization p - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ hle
    _ = 2 * (p ^ (d.factorization p - 1) * (p - 1)) := by ring

lemma div_totient_le_tau_div {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) / (Nat.totient d : ℝ) ≤ FouvryRadziwill.tau d / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hnat : (d : ℝ) ≤ ((2 : ℝ) ^ d.primeFactors.card) * (Nat.totient d : ℝ) := by
    exact_mod_cast nat_le_two_pow_primeFactors_mul_totient hd
  have htau : (d : ℝ) ≤ FouvryRadziwill.tau d * (Nat.totient d : ℝ) :=
    hnat.trans (mul_le_mul_of_nonneg_right
      (FouvryRadziwill.two_pow_card_primeFactors_le_tau hd) htot_pos.le)
  rw [div_le_div_iff₀ htot_pos hd_pos, one_mul]
  linarith

lemma card_range_filter_coprime (δ : ℕ) :
    ((Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)).card = Nat.totient δ := by
  rw [Nat.totient]
  congr 1
  ext δ'
  simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]

lemma rpow_three_halves_identities {N : ℝ} (hN : 2 ≤ N) :
    Real.sqrt N * N = N ^ ((3 : ℝ) / 2) ∧
    N ^ 2 / Real.sqrt N = N ^ ((3 : ℝ) / 2) ∧
    (1 : ℝ) ≤ N ^ ((3 : ℝ) / 2) ∧
    Real.sqrt N ≤ N ^ ((3 : ℝ) / 2) ∧
    N ≤ N ^ ((3 : ℝ) / 2) := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hsq : Real.sqrt N = N ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow N
  have hmul : Real.sqrt N * N = N ^ ((3 : ℝ) / 2) := by
    rw [hsq, ← Real.rpow_add_one hNpos.ne']
    norm_num
  have hdiv : N ^ 2 / Real.sqrt N = N ^ ((3 : ℝ) / 2) := by
    have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    rw [div_eq_iff hsqpos.ne', ← hmul]
    have hsqsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    calc
      N ^ 2 = N * N := sq N
      _ = (Real.sqrt N * Real.sqrt N) * N := by rw [hsqsq]
      _ = Real.sqrt N * N * Real.sqrt N := by ring
  have hge1 : (1 : ℝ) ≤ N ^ ((3 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
  have hsqrt_le : Real.sqrt N ≤ N ^ ((3 : ℝ) / 2) := by
    rw [hsq]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN_le : N ≤ N ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  exact ⟨hmul, hdiv, hge1, hsqrt_le, hN_le⟩

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} (hpr : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hpr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hpr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have hih := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    linarith

private lemma sum_filter_indicator_Ioc {A B N₁ N₂ : ℕ} (hsub : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc A B)
    {β f : ℕ → ℂ} (hval : ∀ n, β n = if n ∈ Finset.Ioc N₁ N₂ then f n else 0)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Ioc A B).filter P, β n) = ∑ n ∈ (Finset.Ioc N₁ N₂).filter P, f n := by
  have h1 : (∑ n ∈ ((Finset.Ioc A B).filter P).filter (fun n => n ∈ Finset.Ioc N₁ N₂), f n) =
      ∑ n ∈ (Finset.Ioc A B).filter P, β n := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => (hval n).symm
  have h2 : ((Finset.Ioc A B).filter P).filter (fun n => n ∈ Finset.Ioc N₁ N₂) =
      (Finset.Ioc N₁ N₂).filter P := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hP⟩, hI⟩
      exact ⟨hI, hP⟩
    · rintro ⟨hI, hP⟩
      exact ⟨⟨hsub hI, hP⟩, hI⟩
  rw [← h1, h2]

/-! ### Section 2: Counting Residue Classes in Intervals -/

private lemma eq_of_mod_eq_of_lt_add {n₁ n₂ m : ℕ}
    (hmod : n₁ % m = n₂ % m) (h1 : n₁ < n₂ + m) (h2 : n₂ < n₁ + m) : n₁ = n₂ := by
  have hd1 := Nat.div_add_mod n₁ m
  have hd2 := Nat.div_add_mod n₂ m
  by_contra hne
  have hqne : n₁ / m ≠ n₂ / m := by
    intro hq
    rw [hq] at hd1
    omega
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · have hstep : m * (n₁ / m + 1) ≤ m * (n₂ / m) := Nat.mul_le_mul_left m hlt
    rw [mul_add, mul_one] at hstep
    omega
  · have hstep : m * (n₂ / m + 1) ≤ m * (n₁ / m) := Nat.mul_le_mul_left m hgt
    rw [mul_add, mul_one] at hstep
    omega

private lemma card_Ioc_add_mod_eq_one {A m b : ℕ} (hm : 1 ≤ m) (hb : b < m) :
    ((Finset.Ioc A (A + m)).filter (fun n => n % m = b)).card = 1 := by
  let r := (b + m - (A + 1) % m) % m
  let n₀ := A + 1 + r
  have hlt : (A + 1) % m < m := Nat.mod_lt _ (by omega)
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have hn₀_mem : n₀ ∈ (Finset.Ioc A (A + m)).filter (fun n => n % m = b) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod : n₀ % m = ((A + 1) % m + r) % m := by
      rw [show n₀ = (A + 1) + r from rfl, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl m)]
    rw [hmod]
    dsimp [r]
    rw [Nat.add_mod_mod, show (A + 1) % m + (b + m - (A + 1) % m) = b + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  refine Finset.card_eq_one.mpr ⟨n₀, ?_⟩
  ext n
  simp only [Finset.mem_singleton]
  constructor
  · intro hn
    obtain ⟨hnI, hnm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.mp hnI
    have hn₀m : n₀ % m = b := (Finset.mem_filter.mp hn₀_mem).2
    exact eq_of_mod_eq_of_lt_add (hnm.trans hn₀m.symm) (by omega) (by omega)
  · rintro rfl
    exact hn₀_mem

private lemma card_Ioc_add_mul_mod {A q m b : ℕ} (hm : 1 ≤ m) (hb : b < m) :
    ((Finset.Ioc A (A + q * m)).filter (fun n => n % m = b)).card = q := by
  induction q with
  | zero =>
    simp [Finset.Ioc_eq_empty_of_le (le_refl A)]
  | succ q ih =>
    have hunion : Finset.Ioc A (A + (q + 1) * m) =
        Finset.Ioc A (A + q * m) ∪ Finset.Ioc (A + q * m) (A + q * m + m) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_union]
      have hmul : (q + 1) * m = q * m + m := by ring
      rw [hmul]
      omega
    have hdisj : Disjoint
        ((Finset.Ioc A (A + q * m)).filter (fun n => n % m = b))
        ((Finset.Ioc (A + q * m) (A + q * m + m)).filter (fun n => n % m = b)) := by
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1
      omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      card_Ioc_add_mod_eq_one hm hb]

private lemma card_Ioc_mod_le_one {A B m b : ℕ} (hAB : B < A + m) :
    ((Finset.Ioc A B).filter (fun n => n % m = b)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ => ?_
  obtain ⟨h1I, h1m⟩ := Finset.mem_filter.mp hn₁
  obtain ⟨h2I, h2m⟩ := Finset.mem_filter.mp hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp h1I
  obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp h2I
  exact eq_of_mod_eq_of_lt_add (h1m.trans h2m.symm) (by omega) (by omega)

lemma card_Ioc_mod_approx {N₁ N₂ m b : ℕ} (hN : N₁ ≤ N₂) (hm : 1 ≤ m) (hb : b < m) :
    |(((Finset.Ioc N₁ N₂).filter (fun n => n % m = b)).card : ℝ) -
      ((N₂ : ℝ) - (N₁ : ℝ)) / (m : ℝ)| ≤ 1 := by
  set q := (N₂ - N₁) / m
  set rem := (N₂ - N₁) % m
  have hrem_lt : rem < m := Nat.mod_lt _ (by omega)
  have hdiv : q * m + rem = N₂ - N₁ := by
    dsimp [q, rem]
    rw [mul_comm]
    exact Nat.div_add_mod (N₂ - N₁) m
  have hunion : Finset.Ioc N₁ N₂ =
      Finset.Ioc N₁ (N₁ + q * m) ∪ Finset.Ioc (N₁ + q * m) N₂ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint
      ((Finset.Ioc N₁ (N₁ + q * m)).filter (fun n => n % m = b))
      ((Finset.Ioc (N₁ + q * m) N₂).filter (fun n => n % m = b)) := by
    refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1
    omega
  have hcard : ((Finset.Ioc N₁ N₂).filter (fun n => n % m = b)).card =
      q + ((Finset.Ioc (N₁ + q * m) N₂).filter (fun n => n % m = b)).card := by
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
      card_Ioc_add_mul_mod hm hb]
  have htail : ((Finset.Ioc (N₁ + q * m) N₂).filter (fun n => n % m = b)).card ≤ 1 :=
    card_Ioc_mod_le_one (by omega)
  have hc_lo : (q : ℝ) ≤ (((Finset.Ioc N₁ N₂).filter (fun n => n % m = b)).card : ℝ) := by
    exact_mod_cast (show q ≤ ((Finset.Ioc N₁ N₂).filter (fun n => n % m = b)).card by omega)
  have hc_hi : (((Finset.Ioc N₁ N₂).filter (fun n => n % m = b)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast (show ((Finset.Ioc N₁ N₂).filter (fun n => n % m = b)).card ≤ q + 1 by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdiffR : (N₂ : ℝ) - (N₁ : ℝ) = (q : ℝ) * (m : ℝ) + (rem : ℝ) := by
    have h1 : (N₂ : ℝ) - (N₁ : ℝ) = ((N₂ - N₁ : ℕ) : ℝ) := (Nat.cast_sub hN).symm
    rw [h1, ← hdiv]
    push_cast
    ring
  have hremR_nn : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
  have hremR_le : (rem : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrem_lt.le
  have hquot_lo : (q : ℝ) ≤ ((N₂ : ℝ) - (N₁ : ℝ)) / (m : ℝ) := by
    rw [hdiffR, le_div_iff₀ hm_pos]
    linarith
  have hquot_hi : ((N₂ : ℝ) - (N₁ : ℝ)) / (m : ℝ) ≤ (q : ℝ) + 1 := by
    rw [hdiffR, div_le_iff₀ hm_pos]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma card_Ioc_mod_le {N₁ N₂ m b : ℕ} (hN : N₁ ≤ N₂) (hm : 1 ≤ m) :
    (((Finset.Ioc N₁ N₂).filter (fun n => n % m = b % m)).card : ℝ) ≤
      ((N₂ : ℝ) - (N₁ : ℝ)) / (m : ℝ) + 1 := by
  have h := card_Ioc_mod_approx hN hm (Nat.mod_lt b (by omega))
  linarith [(abs_le.mp h).2]

/-! ### Section 3: Moebius Inversion and Constant-Weight `eStar` Bound -/

private lemma sum_moebius_divisors (k : ℕ) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) = if k = 1 then 1 else 0 := by
  have hz := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hz
  push_cast at hr
  split_ifs at hr ⊢ <;> simpa using hr

private lemma indicator_coprime_eq_sum_moebius {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (if Nat.Coprime n m then (1 : ℝ) else 0) =
      ∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : m.divisors.filter (fun d => d ∣ n) = (Nat.gcd n m).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgcd_ne : Nat.gcd n m ≠ 0 := by
      intro h0
      have := Nat.gcd_eq_zero_iff.mp h0
      omega
    constructor
    · rintro ⟨⟨hdm, _⟩, hdn⟩
      exact ⟨Nat.dvd_gcd hdn hdm, hgcd_ne⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_right n m), by omega⟩, hdg.trans (Nat.gcd_dvd_left n m)⟩
  rw [hfilt, sum_moebius_divisors]

private lemma sum_moebius_div_eq_totient_div {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
      (Nat.totient m : ℝ) / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [eq_div_iff hmR.ne', Finset.sum_mul]
  have hstep1 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * (m : ℝ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (∑ e ∈ (m / d).divisors, (Nat.totient e : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hcast : ((m / d : ℕ) : ℝ) = (m : ℝ) / (d : ℝ) := Nat.cast_div hdm hdR
    have htot : (∑ e ∈ (m / d).divisors, (Nat.totient e : ℝ)) = ((m / d : ℕ) : ℝ) := by
      exact_mod_cast Nat.sum_totient (m / d)
    rw [htot, hcast]
    ring
  rw [hstep1]
  have hstep2 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (∑ e ∈ (m / d).divisors, (Nat.totient e : ℝ)) =
      ∑ d ∈ m.divisors, ∑ e ∈ m.divisors,
        if d * e ∣ m then (ArithmeticFunction.moebius d : ℝ) * (Nat.totient e : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hq_ne : m / d ≠ 0 := by
      have : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos
      omega
    constructor
    · rintro ⟨heq, _⟩
      have hde : d * e ∣ m := by
        obtain ⟨k, hk⟩ := heq
        refine ⟨k, ?_⟩
        have h1 := Nat.mul_div_cancel' hdm
        calc m = d * (m / d) := h1.symm
          _ = d * (e * k) := by rw [hk]
          _ = d * e * k := by ring
      exact ⟨⟨(dvd_mul_left e d).trans hde, hm0⟩, hde⟩
    · rintro ⟨⟨_, _⟩, hde⟩
      obtain ⟨k, hk⟩ := hde
      refine ⟨⟨k, ?_⟩, hq_ne⟩
      have h1 : d * (m / d) = d * (e * k) := by
        rw [Nat.mul_div_cancel' hdm, hk, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  rw [hstep2, Finset.sum_comm]
  have hstep3 : ∑ e ∈ m.divisors, ∑ d ∈ m.divisors,
        (if d * e ∣ m then (ArithmeticFunction.moebius d : ℝ) * (Nat.totient e : ℝ) else 0) =
      ∑ e ∈ m.divisors, (Nat.totient e : ℝ) *
        (∑ d ∈ (m / e).divisors, (ArithmeticFunction.moebius d : ℝ)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hem, _⟩ := Nat.mem_divisors.mp he
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos hem (by omega)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun d _ => mul_comm _ _
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hq_ne : m / e ≠ 0 := by
      have : 1 ≤ m / e := Nat.div_pos (Nat.le_of_dvd (by omega) hem) he_pos
      omega
    constructor
    · rintro ⟨⟨_, _⟩, hde⟩
      obtain ⟨k, hk⟩ := hde
      refine ⟨⟨k, ?_⟩, hq_ne⟩
      have h1 : e * (m / e) = e * (d * k) := by
        rw [Nat.mul_div_cancel' hem, hk]
        ring
      exact Nat.eq_of_mul_eq_mul_left he_pos h1
    · rintro ⟨hdq, _⟩
      have hde : d * e ∣ m := by
        obtain ⟨k, hk⟩ := hdq
        refine ⟨k, ?_⟩
        have h1 := Nat.mul_div_cancel' hem
        calc m = e * (m / e) := h1.symm
          _ = e * (d * k) := by rw [hk]
          _ = d * e * k := by ring
      exact ⟨⟨(dvd_mul_right d e).trans hde, hm0⟩, hde⟩
  rw [hstep3]
  have hstep4 : ∑ e ∈ m.divisors, (Nat.totient e : ℝ) *
        (∑ d ∈ (m / e).divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ∑ e ∈ m.divisors, if e = m then (Nat.totient e : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [sum_moebius_divisors]
    obtain ⟨hem, _⟩ := Nat.mem_divisors.mp he
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos hem (by omega)
    have hiff : m / e = 1 ↔ e = m := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hem
        rw [h1, mul_one] at this
        exact this
      · rintro rfl
        exact Nat.div_self (by omega)
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · ring
  rw [hstep4, Finset.sum_ite_eq']
  simp [Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩]

private lemma totient_div_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) :
    (Nat.totient m : ℝ) / (m : ℝ) = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hq := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
  push_cast at hq
  rw [div_eq_iff hmR, mul_comm]
  exact hq

private lemma moebius_main_term_identity {δ v : ℕ} (hδ : 1 ≤ δ) (hv : 1 ≤ v) :
    (1 / (δ : ℝ)) *
      (∑ r ∈ v.divisors.filter (fun r => Nat.Coprime r δ),
        (ArithmeticFunction.moebius r : ℝ) / (r : ℝ)) =
    (1 / (Nat.totient δ : ℝ)) *
      (∑ d ∈ (δ * v).divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) := by
  have hδ0 : δ ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  let S := v.primeFactors \ δ.primeFactors
  let T := v.primeFactors ∩ δ.primeFactors
  let v' := ∏ p ∈ S, p ^ (v.factorization p)
  let v_sm := ∏ p ∈ T, p ^ (v.factorization p)
  have hv_split : v_sm * v' = v := by
    have hdisj : Disjoint T S := by
      refine Finset.disjoint_left.mpr fun p hpT hpS => ?_
      exact (Finset.mem_sdiff.mp hpS).2 (Finset.mem_inter.mp hpT).2
    have hunion : T ∪ S = v.primeFactors := by
      ext p
      simp only [T, S, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hprod : v_sm * v' = ∏ p ∈ v.primeFactors, p ^ (v.factorization p) := by
      dsimp [v_sm, v']
      rw [← Finset.prod_union hdisj, hunion]
    have hself := Nat.prod_factorization_pow_eq_self hv0
    simpa only [Finsupp.prod, Nat.support_factorization] using hprod.trans hself
  have hv'_pos : 1 ≤ v' := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    exact pow_ne_zero _ hpr.ne_zero
  have hv'_pf : v'.primeFactors = S := by
    ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpr, hpdvd, _⟩
      obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod hpr hpdvd
      have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqS).1
      have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
      exact hp_eq ▸ hqS
    · intro hpS
      have hpv : p ∈ v.primeFactors := (Finset.mem_sdiff.mp hpS).1
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpv
      have he : 1 ≤ v.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpr hv0 (Nat.dvd_of_mem_primeFactors hpv)
      have hpdvd : p ∣ v' :=
        (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hpS)
      exact ⟨hpr, hpdvd, by omega⟩
  have hv'_cop : Nat.Coprime v' δ := by
    refine Nat.coprime_of_dvd fun p hpr hpv' hpδ => ?_
    have h1 : p ∈ v'.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpv', by omega⟩
    rw [hv'_pf] at h1
    exact (Finset.mem_sdiff.mp h1).2 (Nat.mem_primeFactors.mpr ⟨hpr, hpδ, hδ0⟩)
  have hfilt : v.divisors.filter (fun r => Nat.Coprime r δ) = v'.divisors := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hrv, _⟩, hrcop⟩
      have hrcop_sm : Nat.Coprime r v_sm := by
        refine Nat.coprime_of_dvd fun p hpr hpr_dvd hp_sm => ?_
        obtain ⟨q, hqT, hpq⟩ := prime_dvd_finset_prod hpr hp_sm
        have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hqT).1
        have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
        have hpδ : p ∣ δ := Nat.dvd_of_mem_primeFactors (hp_eq ▸ (Finset.mem_inter.mp hqT).2)
        exact hpr.not_dvd_one (Nat.dvd_gcd hpr_dvd hpδ |> fun h => by rw [hrcop] at h; exact h)
      have hrv' : r ∣ v' := hrcop_sm.dvd_of_dvd_mul_left (hv_split ▸ hrv)
      exact ⟨hrv', by omega⟩
    · rintro ⟨hrv', _⟩
      exact ⟨⟨hrv'.trans (hv_split ▸ dvd_mul_left v' v_sm), hv0⟩,
        Nat.Coprime.coprime_dvd_left hrv' hv'_cop⟩
  have hmul_pf : (δ * v).primeFactors = δ.primeFactors ∪ v'.primeFactors := by
    rw [Nat.primeFactors_mul hδ0 hv0, hv'_pf]
    ext p
    simp only [S, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj_pf : Disjoint δ.primeFactors v'.primeFactors := by
    rw [hv'_pf]
    exact Finset.disjoint_sdiff
  have hδv_pos : 1 ≤ δ * v := Nat.mul_pos hδ hv
  rw [hfilt, sum_moebius_div_eq_totient_div hv'_pos, sum_moebius_div_eq_totient_div hδv_pos,
    totient_div_eq_prod_primeFactors hv'_pos, totient_div_eq_prod_primeFactors hδv_pos,
    hmul_pf, Finset.prod_union hdisj_pf, ← totient_div_eq_prod_primeFactors hδ]
  have htot_ne : (Nat.totient δ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  field_simp [htot_ne]

lemma norm_eStar_one_le {N : ℝ} {β : ℕ → ℂ} {δ δ' v : ℕ}
    (hN : 2 ≤ N) (hβ : IsIntervalOne N β) (hδ : 1 ≤ δ) (hv : 1 ≤ v) (hcop : Nat.Coprime δ' δ) :
    ‖eStar β N δ δ' v‖ ≤
      FouvryRadziwill.tau v + FouvryRadziwill.tau (δ * v) / (Nat.totient δ : ℝ) := by
  obtain ⟨N₁, N₂, hlo, h12, hhi, hval⟩ := hβ
  have hN1_ge2 : 2 ≤ N₁ := (Nat.le_floor (by exact_mod_cast hN)).trans hlo
  have hsub : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
    intro n hn
    obtain ⟨a, b⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsum_eq : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter P, β n) =
        ((((Finset.Ioc N₁ N₂).filter P).card : ℝ) : ℂ) := by
    intro P _
    rw [sum_filter_indicator_Ioc hsub hval P, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.ofReal_natCast]
  set S₁ := (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v)
  set S₂ := (Finset.Ioc N₁ N₂).filter (fun n => Nat.Coprime n (δ * v))
  have heStar_eq : ‖eStar β N δ δ' v‖ =
      |(S₁.card : ℝ) - (1 / (Nat.totient δ : ℝ)) * (S₂.card : ℝ)| := by
    unfold eStar
    rw [hsum_eq (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v),
      hsum_eq (fun n => Nat.Coprime n (δ * v))]
    change ‖((S₁.card : ℝ) : ℂ) - (((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) * ((S₂.card : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heStar_eq]
  have hS₁_exp : (S₁.card : ℝ) =
      ∑ r ∈ v.divisors.filter (fun r => Nat.Coprime r δ),
        (ArithmeticFunction.moebius r : ℝ) *
          (((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ r ∣ n)).card : ℝ) := by
    have hstep1 : (S₁.card : ℝ) =
        ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ),
          if Nat.Coprime n v then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast congrArg Finset.card (by
        ext n; simp only [S₁, Finset.mem_filter]; tauto)
    have hstep2 : ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ),
          (if Nat.Coprime n v then (1 : ℝ) else 0) =
        ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ),
          ∑ r ∈ v.divisors, if r ∣ n then (ArithmeticFunction.moebius r : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        omega
      exact indicator_coprime_eq_sum_moebius hn1 hv
    have hstep3 : ∑ r ∈ v.divisors,
          ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ),
            (if r ∣ n then (ArithmeticFunction.moebius r : ℝ) else 0) =
        ∑ r ∈ v.divisors, (ArithmeticFunction.moebius r : ℝ) *
          (((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ r ∣ n)).card : ℝ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by
        ext n; simp only [Finset.mem_filter]; tauto)
    rw [hstep1, hstep2, Finset.sum_comm, hstep3]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
    have hnc : ¬ Nat.Coprime r δ := fun hc => hnot (Finset.mem_filter.mpr ⟨hr, hc⟩)
    have hempty : (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ r ∣ n) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      obtain ⟨_, hmod, hrn⟩ := Finset.mem_filter.mp hn
      set g := Nat.gcd r δ
      have hgn : g ∣ n := (Nat.gcd_dvd_left r δ).trans hrn
      have hgδ : g ∣ δ := Nat.gcd_dvd_right r δ
      have hgn_mod : g ∣ n % δ := (Nat.dvd_mod_iff hgδ).mpr hgn
      rw [hmod] at hgn_mod
      have hgδ' : g ∣ δ' := (Nat.dvd_mod_iff hgδ).mp hgn_mod
      have hg1 : g ∣ 1 := by
        have := Nat.dvd_gcd hgδ' hgδ
        rwa [hcop] at this
      exact hnc (Nat.dvd_one.mp hg1)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
  let main₁ : ℝ := ((N₂ : ℝ) - (N₁ : ℝ)) * (1 / (δ : ℝ)) *
    ∑ r ∈ v.divisors.filter (fun r => Nat.Coprime r δ),
      (ArithmeticFunction.moebius r : ℝ) / (r : ℝ)
  have herr₁ : |(S₁.card : ℝ) - main₁| ≤ FouvryRadziwill.tau v := by
    have hmain₁_eq : main₁ =
        ∑ r ∈ v.divisors.filter (fun r => Nat.Coprime r δ),
          (ArithmeticFunction.moebius r : ℝ) *
            (((N₂ : ℝ) - (N₁ : ℝ)) / ((δ * r : ℕ) : ℝ)) := by
      dsimp [main₁]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      ring
    rw [hS₁_exp, hmain₁_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ r ∈ v.divisors.filter (fun r => Nat.Coprime r δ),
          ((ArithmeticFunction.moebius r : ℝ) *
            (((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ r ∣ n)).card : ℝ) -
           (ArithmeticFunction.moebius r : ℝ) *
            (((N₂ : ℝ) - (N₁ : ℝ)) / ((δ * r : ℕ) : ℝ)))|
        ≤ ∑ r ∈ v.divisors.filter (fun r => Nat.Coprime r δ),
            |(ArithmeticFunction.moebius r : ℝ) *
              ((((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ r ∣ n)).card : ℝ) -
                ((N₂ : ℝ) - (N₁ : ℝ)) / ((δ * r : ℕ) : ℝ))| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ v.divisors.filter (fun r => Nat.Coprime r δ), (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            obtain ⟨hrv, hrcop⟩ := Finset.mem_filter.mp hr
            have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hrv) (by omega)
            have hδr_pos : 1 ≤ δ * r := Nat.mul_pos hδ hr_pos
            obtain ⟨a_r, ha_δ, ha_r⟩ := Nat.chineseRemainder hrcop.symm δ' 0
            have hfilt_eq : (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ r ∣ n) =
                (Finset.Ioc N₁ N₂).filter (fun n => n % (δ * r) = a_r % (δ * r)) := by
              ext n
              simp only [Finset.mem_filter]
              refine and_congr_right fun _ => ?_
              have hiff : (n ≡ δ' [MOD δ] ∧ n ≡ 0 [MOD r]) ↔ n ≡ a_r [MOD δ * r] := by
                constructor
                · rintro ⟨h1, h2⟩
                  exact (Nat.modEq_and_modEq_iff_modEq_mul hrcop.symm).mp
                    ⟨h1.trans ha_δ.symm, h2.trans ha_r.symm⟩
                · intro h
                  exact ⟨(h.of_dvd (dvd_mul_right δ r)).trans ha_δ,
                    (h.of_dvd (dvd_mul_left r δ)).trans ha_r⟩
              have hdiv_iff : r ∣ n ↔ n ≡ 0 [MOD r] := by
                rw [Nat.ModEq, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]
              simpa only [Nat.ModEq, hdiv_iff] using hiff
            rw [hfilt_eq, abs_mul]
            have hmu : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
            have happrox := card_Ioc_mod_approx h12 hδr_pos (Nat.mod_lt a_r (by omega))
            exact (mul_le_mul hmu happrox (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ = ((v.divisors.filter (fun r => Nat.Coprime r δ)).card : ℝ) := by simp
      _ ≤ FouvryRadziwill.tau v := by
            unfold FouvryRadziwill.tau
            exact_mod_cast Finset.card_filter_le _ _
  have hδv_pos : 1 ≤ δ * v := Nat.mul_pos hδ hv
  have hS₂_exp : (S₂.card : ℝ) =
      ∑ d ∈ (δ * v).divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (((Finset.Ioc N₁ N₂).filter (fun n => d ∣ n)).card : ℝ) := by
    have hstep1 : (S₂.card : ℝ) =
        ∑ n ∈ Finset.Ioc N₁ N₂, if Nat.Coprime n (δ * v) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hstep2 : ∑ n ∈ Finset.Ioc N₁ N₂, (if Nat.Coprime n (δ * v) then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.Ioc N₁ N₂,
          ∑ d ∈ (δ * v).divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      exact indicator_coprime_eq_sum_moebius hn1 hδv_pos
    rw [hstep1, hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let main₂ : ℝ := ((N₂ : ℝ) - (N₁ : ℝ)) *
    ∑ d ∈ (δ * v).divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)
  have herr₂ : |(S₂.card : ℝ) - main₂| ≤ FouvryRadziwill.tau (δ * v) := by
    have hmain₂_eq : main₂ =
        ∑ d ∈ (δ * v).divisors,
          (ArithmeticFunction.moebius d : ℝ) * (((N₂ : ℝ) - (N₁ : ℝ)) / (d : ℝ)) := by
      dsimp [main₂]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hS₂_exp, hmain₂_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ d ∈ (δ * v).divisors,
          ((ArithmeticFunction.moebius d : ℝ) *
            (((Finset.Ioc N₁ N₂).filter (fun n => d ∣ n)).card : ℝ) -
           (ArithmeticFunction.moebius d : ℝ) * (((N₂ : ℝ) - (N₁ : ℝ)) / (d : ℝ)))|
        ≤ ∑ d ∈ (δ * v).divisors,
            |(ArithmeticFunction.moebius d : ℝ) *
              ((((Finset.Ioc N₁ N₂).filter (fun n => d ∣ n)).card : ℝ) -
                ((N₂ : ℝ) - (N₁ : ℝ)) / (d : ℝ))| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (δ * v).divisors, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
            have hfilt_eq : (Finset.Ioc N₁ N₂).filter (fun n => d ∣ n) =
                (Finset.Ioc N₁ N₂).filter (fun n => n % d = 0) := by
              ext n
              simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
            rw [hfilt_eq, abs_mul]
            have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
            have happrox := card_Ioc_mod_approx h12 hd_pos (by omega : 0 < d)
            exact (mul_le_mul hmu happrox (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ = FouvryRadziwill.tau (δ * v) := by simp [FouvryRadziwill.tau]
  have hmain_cancel : main₁ = (1 / (Nat.totient δ : ℝ)) * main₂ := by
    dsimp [main₁, main₂]
    rw [mul_assoc, moebius_main_term_identity hδ hv]
    ring
  have htot_pos : (0 : ℝ) < (Nat.totient δ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsplit : (S₁.card : ℝ) - (1 / (Nat.totient δ : ℝ)) * (S₂.card : ℝ) =
      ((S₁.card : ℝ) - main₁) - (1 / (Nat.totient δ : ℝ)) * ((S₂.card : ℝ) - main₂) := by
    rw [hmain_cancel]
    ring
  rw [hsplit]
  calc
    |((S₁.card : ℝ) - main₁) - (1 / (Nat.totient δ : ℝ)) * ((S₂.card : ℝ) - main₂)|
      ≤ |(S₁.card : ℝ) - main₁| + |(1 / (Nat.totient δ : ℝ)) * ((S₂.card : ℝ) - main₂)| :=
        abs_sub _ _
    _ = |(S₁.card : ℝ) - main₁| + (1 / (Nat.totient δ : ℝ)) * |(S₂.card : ℝ) - main₂| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr htot_pos)]
    _ ≤ FouvryRadziwill.tau v + (1 / (Nat.totient δ : ℝ)) * FouvryRadziwill.tau (δ * v) := by
        exact add_le_add herr₁ (mul_le_mul_of_nonneg_left herr₂ (by positivity))
    _ = FouvryRadziwill.tau v + FouvryRadziwill.tau (δ * v) / (Nat.totient δ : ℝ) := by ring

/-! ### Section 4: Von Mangoldt Pointwise Bound for `eStar` via GRH -/

private lemma sum_vonMangoldt_not_coprime_le {X m : ℕ} (hX : 1 ≤ X) (hm : 1 ≤ m) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n m),
      ArithmeticFunction.vonMangoldt n ≤
      (Real.log (2 * (m : ℝ)) / Real.log 2) * Real.log (2 * (X : ℝ)) := by
  have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := by
    refine Real.log_nonneg ?_
    have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hstep1 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n m),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n m)).filter IsPrimePow,
        ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have hnp : ¬ IsPrimePow n := fun hp => hnot (Finset.mem_filter.mpr ⟨hn, hp⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  let cov := m.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p X)).image (fun e => p ^ e))
  have hcov : ((Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n m)).filter IsPrimePow ⊆ cov := by
    intro n hn
    obtain ⟨hnf, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hncop⟩ := Finset.mem_filter.mp hnf
    obtain ⟨_, hnX⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨p, e, hpr, he_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp_dvd : p ∣ m := by
      by_contra hndvd
      have hcop_p : Nat.Coprime p m := hpr.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop_p.pow_left e)
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd, by omega⟩
    have he_le : e ≤ Nat.log p X := Nat.le_log_of_pow_le hpr.one_lt hnX
    exact Finset.mem_biUnion.mpr ⟨p, hp_mem,
      Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he_pos, he_le⟩, rfl⟩⟩
  have hbiUnion_le : ∑ n ∈ cov, ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ m.primeFactors,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun e => p ^ e),
          ArithmeticFunction.vonMangoldt n := by
    dsimp [cov]
    exact sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hinner : ∀ p ∈ m.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun e => p ^ e),
        ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * (X : ℝ)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    calc
      ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun e => p ^ e),
          ArithmeticFunction.vonMangoldt n
        ≤ ∑ e ∈ Finset.Icc 1 (Nat.log p X), ArithmeticFunction.vonMangoldt (p ^ e) :=
          Finset.sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ _e ∈ Finset.Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hpr]
      _ = ((Nat.log p X : ℕ) : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = Real.log ((p : ℝ) ^ (Nat.log p X)) := (Real.log_pow (p : ℝ) (Nat.log p X)).symm
      _ ≤ Real.log (2 * (X : ℝ)) := by
          refine Real.log_le_log (pow_pos hp_pos _) ?_
          have hpow : p ^ (Nat.log p X) ≤ X := Nat.pow_log_le_self p (by omega)
          have hpowR : (p : ℝ) ^ (Nat.log p X) ≤ (X : ℝ) := by exact_mod_cast hpow
          have hXR : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
          linarith
  have hcard : (m.primeFactors.card : ℝ) ≤ Real.log (2 * (m : ℝ)) / Real.log 2 :=
    FouvryRadziwill.card_prime_dvd_le_log2 hm m.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  rw [hstep1]
  calc
    ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n m)).filter IsPrimePow,
        ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ cov, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ m.primeFactors,
          ∑ n ∈ (Finset.Icc 1 (Nat.log p X)).image (fun e => p ^ e),
            ArithmeticFunction.vonMangoldt n := hbiUnion_le
    _ ≤ ∑ _p ∈ m.primeFactors, Real.log (2 * (X : ℝ)) := Finset.sum_le_sum hinner
    _ = (m.primeFactors.card : ℝ) * Real.log (2 * (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (2 * (m : ℝ)) / Real.log 2) * Real.log (2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard hlog2X_nn

private lemma sum_Ioc_filter_eq_sub_range {N₁ N₂ : ℕ} (h12 : N₁ ≤ N₂)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) :
    ∑ k ∈ (Finset.Ioc N₁ N₂).filter P, f k =
      (∑ k ∈ (Finset.range (N₂ + 1)).filter P, f k) -
      (∑ k ∈ (Finset.range (N₁ + 1)).filter P, f k) := by
  have hunion : Finset.range (N₂ + 1) = Finset.range (N₁ + 1) ∪ Finset.Ioc N₁ N₂ := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint ((Finset.range (N₁ + 1)).filter P) ((Finset.Ioc N₁ N₂).filter P) := by
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₂).1).1
    omega
  rw [hunion, Finset.filter_union, Finset.sum_union hdisj]
  ring

private lemma vonMangoldt_Ioc_ap_grh_bound {C_grh N L : ℝ} {q a N₁ N₂ : ℕ}
    (hC : 0 < C_grh) (hN : 2 ≤ N)
    (hGRH : ∀ q' a' X : ℕ, 0 < q' → Nat.Coprime a' q' → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q' = a' % q'))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q' : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q' : ℝ) * (X : ℝ))) ^ 2)
    (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (hN1 : 2 ≤ N₁) (h12 : N₁ ≤ N₂) (hN2 : (N₂ : ℝ) ≤ 2 * N)
    (hL : Real.log (2 * (q : ℝ) * (N₂ : ℝ)) ≤ L) :
    |(∑ k ∈ (Finset.Ioc N₁ N₂).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient q : ℝ)| ≤
      2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 := by
  have hN2_ge2 : 2 ≤ N₂ := hN1.trans h12
  have hN1_le : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast h12
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hN1R : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN2_ge2
  have hsqrt_2N : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) N
  have h2 := hGRH q a N₂ (by omega) hcop hN2_ge2
  have h1 := hGRH q a N₁ (by omega) hcop hN1
  have hlog2_nn : 0 ≤ Real.log (2 * (q : ℝ) * (N₂ : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog1_nn : 0 ≤ Real.log (2 * (q : ℝ) * (N₁ : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog1 : Real.log (2 * (q : ℝ) * (N₁ : ℝ)) ≤ L :=
    (Real.log_le_log (by positivity) (by nlinarith)).trans hL
  have hsq2 : Real.sqrt (N₂ : ℝ) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← hsqrt_2N]
    exact Real.sqrt_le_sqrt hN2
  have hsq1 : Real.sqrt (N₁ : ℝ) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← hsqrt_2N]
    exact Real.sqrt_le_sqrt (hN1_le.trans hN2)
  have h2' : |(∑ k ∈ (Finset.range (N₂ + 1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) - (N₂ : ℝ) / (Nat.totient q : ℝ)| ≤
      C_grh * (Real.sqrt 2 * Real.sqrt N) * L ^ 2 :=
    h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq2 hC.le)
      (pow_le_pow_left₀ hlog2_nn hL 2) (sq_nonneg _) (by positivity))
  have h1' : |(∑ k ∈ (Finset.range (N₁ + 1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) - (N₁ : ℝ) / (Nat.totient q : ℝ)| ≤
      C_grh * (Real.sqrt 2 * Real.sqrt N) * L ^ 2 :=
    h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hC.le)
      (pow_le_pow_left₀ hlog1_nn hlog1 2) (sq_nonneg _) (by positivity))
  have hsub_r := sum_Ioc_filter_eq_sub_range h12 (fun k => k % q = a % q)
    ArithmeticFunction.vonMangoldt
  have hre : (∑ k ∈ (Finset.Ioc N₁ N₂).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient q : ℝ) =
      ((∑ k ∈ (Finset.range (N₂ + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (N₂ : ℝ) / (Nat.totient q : ℝ)) -
      ((∑ k ∈ (Finset.range (N₁ + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (N₁ : ℝ) / (Nat.totient q : ℝ)) := by
    rw [hsub_r]
    ring
  rw [hre]
  calc
    |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ C_grh * (Real.sqrt 2 * Real.sqrt N) * L ^ 2 +
        C_grh * (Real.sqrt 2 * Real.sqrt N) * L ^ 2 := add_le_add h2' h1'
    _ = 2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 := by ring

lemma norm_eStar_vonMangoldt_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℝ) (β : ℕ → ℂ) (δ δ' v : ℕ),
      2 ≤ N → IsIntervalVonMangoldt N β → 1 ≤ δ → 1 ≤ v → Nat.Coprime δ' δ →
      ‖eStar β N δ δ' v‖ ≤
        C * Real.sqrt N * (Real.log (4 * (δ : ℝ) * (v : ℝ) * N)) ^ 2 := by
  obtain ⟨C_grh, hC_grh, hGRH⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * C_grh * Real.sqrt 2 + 2 / Real.log 2, by positivity, ?_⟩
  intro N β δ δ' v hN hβ hδ hv hcop
  obtain ⟨N₁, N₂, hlo, h12, hhi, hval⟩ := hβ
  have hN1_ge2 : 2 ≤ N₁ := (Nat.le_floor (by exact_mod_cast hN)).trans hlo
  have hN2_ge2 : 2 ≤ N₂ := hN1_ge2.trans h12
  have hN2_le : (N₂ : ℝ) ≤ 2 * N := by
    have h1 : (N₂ : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast hhi
    exact h1.trans (Nat.floor_le (by linarith))
  have hδR : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hδvR : (1 : ℝ) ≤ (δ : ℝ) * (v : ℝ) := by nlinarith
  have htot_ge1 : (1 : ℝ) ≤ (Nat.totient δ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_pos : (0 : ℝ) < (Nat.totient δ : ℝ) := by linarith
  have hsub : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
    intro n hn
    obtain ⟨a, b⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsum_eq : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter P, β n) =
        ((∑ n ∈ (Finset.Ioc N₁ N₂).filter P, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    intro P _
    rw [sum_filter_indicator_Ioc hsub hval P, Complex.ofReal_sum]
  set A₁ := ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v),
    ArithmeticFunction.vonMangoldt n
  set A₂ := ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => Nat.Coprime n (δ * v)),
    ArithmeticFunction.vonMangoldt n
  set B₁ := ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ),
    ArithmeticFunction.vonMangoldt n
  set B₂ := ∑ n ∈ Finset.Ioc N₁ N₂, ArithmeticFunction.vonMangoldt n
  have heStar_eq : ‖eStar β N δ δ' v‖ = |A₁ - (1 / (Nat.totient δ : ℝ)) * A₂| := by
    unfold eStar
    rw [hsum_eq (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v),
      hsum_eq (fun n => Nat.Coprime n (δ * v))]
    change ‖(A₁ : ℂ) - (((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) * (A₂ : ℂ)‖ = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heStar_eq]
  set L := Real.log (4 * (δ : ℝ) * (v : ℝ) * N)
  have h4δvN_ge : 4 * (δ : ℝ) * (v : ℝ) * N = 4 * ((δ : ℝ) * (v : ℝ)) * N := by ring
  have hL_nn : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_N2 : Real.log (2 * (N₂ : ℝ)) ≤ L :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog_N2_nn : 0 ≤ Real.log (2 * (N₂ : ℝ)) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN2_ge2
    linarith)
  have hBA₁ : |B₁ - A₁| ≤ (1 / Real.log 2) * Real.sqrt N * L ^ 2 := by
    have hdiff : B₁ - A₁ =
        ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ ¬ Nat.Coprime n v),
          ArithmeticFunction.vonMangoldt n := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ))
        (fun n => Nat.Coprime n v) ArithmeticFunction.vonMangoldt
      have hf1 : ((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ)).filter
            (fun n => Nat.Coprime n v) =
          (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v) := by
        ext n; simp [and_assoc]
      have hf2 : ((Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ)).filter
            (fun n => ¬ Nat.Coprime n v) =
          (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ ¬ Nat.Coprime n v) := by
        ext n; simp [and_assoc]
      rw [hf1, hf2] at hsplit
      linarith
    have hnn : 0 ≤ B₁ - A₁ := by
      rw [hdiff]
      exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hsub_nc : (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ ¬ Nat.Coprime n v) ⊆
        (Finset.Icc 1 N₂).filter (fun n => ¬ Nat.Coprime n v) := by
      intro n hn
      obtain ⟨hnI, _, hnc⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hnI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hnc⟩
    have hlog_v : Real.log (2 * (v : ℝ)) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      have hv_le : (v : ℝ) ≤ (δ : ℝ) * (v : ℝ) := by nlinarith
      nlinarith
    rw [abs_of_nonneg hnn, hdiff]
    calc
      ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => n % δ = δ' % δ ∧ ¬ Nat.Coprime n v),
          ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (Finset.Icc 1 N₂).filter (fun n => ¬ Nat.Coprime n v),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_nc fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (Real.log (2 * (v : ℝ)) / Real.log 2) * Real.log (2 * (N₂ : ℝ)) :=
          sum_vonMangoldt_not_coprime_le (by omega) hv
      _ ≤ (L / Real.log 2) * L :=
          mul_le_mul (div_le_div_of_nonneg_right hlog_v hlog2_pos.le) hlog_N2 hlog_N2_nn
            (by positivity)
      _ = (1 / Real.log 2) * 1 * L ^ 2 := by ring
      _ ≤ (1 / Real.log 2) * Real.sqrt N * L ^ 2 := by gcongr
  have hBA₂ : |B₂ - A₂| ≤ (1 / Real.log 2) * Real.sqrt N * L ^ 2 := by
    have hdiff : B₂ - A₂ =
        ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => ¬ Nat.Coprime n (δ * v)),
          ArithmeticFunction.vonMangoldt n := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc N₁ N₂)
        (fun n => Nat.Coprime n (δ * v)) ArithmeticFunction.vonMangoldt
      linarith
    have hnn : 0 ≤ B₂ - A₂ := by
      rw [hdiff]
      exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hsub_nc : (Finset.Ioc N₁ N₂).filter (fun n => ¬ Nat.Coprime n (δ * v)) ⊆
        (Finset.Icc 1 N₂).filter (fun n => ¬ Nat.Coprime n (δ * v)) := by
      intro n hn
      obtain ⟨hnI, hnc⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hnI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hnc⟩
    have hlog_δv : Real.log (2 * ((δ * v : ℕ) : ℝ)) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      push_cast
      nlinarith
    rw [abs_of_nonneg hnn, hdiff]
    calc
      ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => ¬ Nat.Coprime n (δ * v)),
          ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (Finset.Icc 1 N₂).filter (fun n => ¬ Nat.Coprime n (δ * v)),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_nc fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (Real.log (2 * ((δ * v : ℕ) : ℝ)) / Real.log 2) * Real.log (2 * (N₂ : ℝ)) :=
          sum_vonMangoldt_not_coprime_le (by omega) (Nat.mul_pos hδ hv)
      _ ≤ (L / Real.log 2) * L :=
          mul_le_mul (div_le_div_of_nonneg_right hlog_δv hlog2_pos.le) hlog_N2 hlog_N2_nn
            (by positivity)
      _ = (1 / Real.log 2) * 1 * L ^ 2 := by ring
      _ ≤ (1 / Real.log 2) * Real.sqrt N * L ^ 2 := by gcongr
  have hB₁_grh : |B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ)| ≤
      2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 := by
    refine vonMangoldt_Ioc_ap_grh_bound hC_grh hN hGRH hδ hcop hN1_ge2 h12 hN2_le ?_
    refine Real.log_le_log (by positivity) ?_
    have h1 : 2 * (δ : ℝ) * (N₂ : ℝ) ≤ 4 * (δ : ℝ) * N := by nlinarith
    have h2 : 4 * (δ : ℝ) * N ≤ 4 * (δ : ℝ) * (v : ℝ) * N := by
      have : (0 : ℝ) ≤ 4 * (δ : ℝ) * N := by positivity
      nlinarith
    exact h1.trans h2
  have hB₂_grh : |B₂ - ((N₂ : ℝ) - (N₁ : ℝ))| ≤
      2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 := by
    have hB₂_eq : B₂ = ∑ k ∈ (Finset.Ioc N₁ N₂).filter (fun k => k % 1 = 1 % 1),
        ArithmeticFunction.vonMangoldt k := by
      dsimp [B₂]
      congr 1
      ext k
      simp [Nat.mod_one]
    have h := vonMangoldt_Ioc_ap_grh_bound (L := L) hC_grh hN hGRH (q := 1) (a := 1) (by norm_num)
      (Nat.coprime_one_left 1) hN1_ge2 h12 hN2_le (by simpa using hlog_N2)
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h
    rwa [hB₂_eq]
  have hinv_le1 : (1 : ℝ) / (Nat.totient δ : ℝ) ≤ 1 := (div_le_one htot_pos).mpr htot_ge1
  have hcombine : A₁ - (1 / (Nat.totient δ : ℝ)) * A₂ =
      -(B₁ - A₁) + (B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ)) -
      (1 / (Nat.totient δ : ℝ)) * (B₂ - ((N₂ : ℝ) - (N₁ : ℝ))) +
      (1 / (Nat.totient δ : ℝ)) * (B₂ - A₂) := by ring
  rw [hcombine]
  have htri : |-(B₁ - A₁) + (B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ)) -
        (1 / (Nat.totient δ : ℝ)) * (B₂ - ((N₂ : ℝ) - (N₁ : ℝ))) +
        (1 / (Nat.totient δ : ℝ)) * (B₂ - A₂)| ≤
      |B₁ - A₁| + |B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ)| +
      (1 / (Nat.totient δ : ℝ)) * |B₂ - ((N₂ : ℝ) - (N₁ : ℝ))| +
      (1 / (Nat.totient δ : ℝ)) * |B₂ - A₂| := by
    have hinv_nn : 0 ≤ (1 : ℝ) / (Nat.totient δ : ℝ) := by positivity
    have t1 := abs_add_le
      (-(B₁ - A₁) + (B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ)) -
        (1 / (Nat.totient δ : ℝ)) * (B₂ - ((N₂ : ℝ) - (N₁ : ℝ))))
      ((1 / (Nat.totient δ : ℝ)) * (B₂ - A₂))
    have t2 := abs_sub
      (-(B₁ - A₁) + (B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ)))
      ((1 / (Nat.totient δ : ℝ)) * (B₂ - ((N₂ : ℝ) - (N₁ : ℝ))))
    have t3 := abs_add_le (-(B₁ - A₁)) (B₁ - ((N₂ : ℝ) - (N₁ : ℝ)) / (Nat.totient δ : ℝ))
    rw [abs_neg] at t3
    rw [abs_mul, abs_of_nonneg hinv_nn] at t1 t2
    linarith
  have hterm3 : (1 / (Nat.totient δ : ℝ)) * |B₂ - ((N₂ : ℝ) - (N₁ : ℝ))| ≤
      2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 := by
    calc
      (1 / (Nat.totient δ : ℝ)) * |B₂ - ((N₂ : ℝ) - (N₁ : ℝ))|
        ≤ 1 * |B₂ - ((N₂ : ℝ) - (N₁ : ℝ))| := mul_le_mul_of_nonneg_right hinv_le1 (abs_nonneg _)
      _ = |B₂ - ((N₂ : ℝ) - (N₁ : ℝ))| := one_mul _
      _ ≤ 2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 := hB₂_grh
  have hterm4 : (1 / (Nat.totient δ : ℝ)) * |B₂ - A₂| ≤
      (1 / Real.log 2) * Real.sqrt N * L ^ 2 := by
    calc
      (1 / (Nat.totient δ : ℝ)) * |B₂ - A₂|
        ≤ 1 * |B₂ - A₂| := mul_le_mul_of_nonneg_right hinv_le1 (abs_nonneg _)
      _ = |B₂ - A₂| := one_mul _
      _ ≤ (1 / Real.log 2) * Real.sqrt N * L ^ 2 := hBA₂
  have htot_rhs : (1 / Real.log 2) * Real.sqrt N * L ^ 2 +
      2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 +
      2 * C_grh * Real.sqrt 2 * Real.sqrt N * L ^ 2 +
      (1 / Real.log 2) * Real.sqrt N * L ^ 2 =
      (4 * C_grh * Real.sqrt 2 + 2 / Real.log 2) * Real.sqrt N * L ^ 2 := by ring
  linarith

/-! ### Section 5: Summation Support & `errCompUnres` Reduction Helpers -/

lemma vset_subset_Icc_div {Q : ℝ} {δ : ℕ} (hQ : 1 ≤ Q) (hδ : 1 ≤ δ) :
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊) ⊆
      Finset.Icc 1 ⌊2 * Q / (δ : ℝ)⌋₊ := by
  intro v hv
  obtain ⟨hvI, _, hdv⟩ := Finset.mem_filter.mp hv
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hdvR : (δ : ℝ) * (v : ℝ) ≤ 2 * Q := by
    have h1 : ((δ * v : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hdv
    push_cast at h1
    exact h1.trans (Nat.floor_le (by linarith))
  have hv_le : (v : ℝ) ≤ 2 * Q / (δ : ℝ) := (le_div_iff₀ hδpos).mpr (by linarith)
  exact Finset.mem_Icc.mpr ⟨hv1, (Nat.le_floor_iff (by positivity)).mpr hv_le⟩

lemma vset_card_le {Q : ℝ} {δ : ℕ} (hQ : 1 ≤ Q) (hδ : 1 ≤ δ) :
    (((Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)).card : ℝ) ≤
      2 * Q / (δ : ℝ) := by
  have hcard : ((Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)).card ≤
      ⌊2 * Q / (δ : ℝ)⌋₊ := by
    calc
      _ ≤ (Finset.Icc 1 ⌊2 * Q / (δ : ℝ)⌋₊).card := Finset.card_le_card (vset_subset_Icc_div hQ hδ)
      _ = ⌊2 * Q / (δ : ℝ)⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact (by exact_mod_cast hcard : _ ≤ (⌊2 * Q / (δ : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))

lemma sum_tau_div_sq_tail_sqrt {N Q C_t : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hCt : 0 < C_t)
    (htail : ∀ D Y : ℝ, 1 ≤ D → D ≤ Y →
      ∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun d : ℕ => D < (d : ℝ)),
        FouvryRadziwill.tau d ^ 1 / ((d : ℝ) ^ 2) ≤
        C_t * (Real.log (2 * Y)) ^ (2 ^ 1 + 1) / D) :
    ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ)),
      FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2) ≤
      C_t * (Real.log (4 * Q * N)) ^ (3 : ℕ) / Real.sqrt N := by
  have hL_nn : 0 ≤ Real.log (4 * Q * N) := Real.log_nonneg (by nlinarith)
  by_cases hcmp : Real.sqrt N ≤ 2 * Q
  · have hsqrt1 : 1 ≤ Real.sqrt N := by
      have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [this]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 := htail (Real.sqrt N) (2 * Q) hsqrt1 hcmp
    have hlog_le : Real.log (2 * (2 * Q)) ≤ Real.log (4 * Q * N) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlog_nn : 0 ≤ Real.log (2 * (2 * Q)) := Real.log_nonneg (by linarith)
    have hpow : (Real.log (2 * (2 * Q))) ^ (2 ^ 1 + 1) ≤ (Real.log (4 * Q * N)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    calc
      ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ)),
          FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)
        = ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ)),
            FouvryRadziwill.tau δ ^ 1 / ((δ : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun δ _ => by rw [pow_one]
      _ ≤ C_t * (Real.log (2 * (2 * Q))) ^ (2 ^ 1 + 1) / Real.sqrt N := h1
      _ ≤ C_t * (Real.log (4 * Q * N)) ^ (3 : ℕ) / Real.sqrt N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCt.le) (Real.sqrt_nonneg N)
  · push Not at hcmp
    have hempty : (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun δ hδ => ?_
      obtain ⟨hδI, hδgt⟩ := Finset.mem_filter.mp hδ
      have hδle : (δ : ℝ) ≤ 2 * Q :=
        (by exact_mod_cast (Finset.mem_Icc.mp hδI).2 : (δ : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      linarith
    rw [hempty, Finset.sum_empty]
    positivity

lemma errCompUnres_norm_le_sum_eStar
    (α β : ℕ → ℂ) (M N B : ℝ) (q : ℕ) (a : ℤ)
    (hq : 1 ≤ q) (hqa : Nat.Coprime q a.natAbs) (hB : 0 ≤ B)
    (heStar : ∀ r : ℕ, Nat.Coprime r q → ‖eStar β N q r 1‖ ≤ B) :
    ‖errCompUnres α β M N q a‖ ≤ (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) * B := by
  have hrewrite : errCompUnres α β M N q a =
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        α m *
          ((∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
              (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), β n) -
           (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
            (∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
              (fun n : ℕ => Nat.Coprime (m * n) q), β n)) := by
    unfold errCompUnres
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hrewrite, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (α m))
  by_cases hmq : Nat.Coprime m q
  · let a₀ : ℕ := (a % (q : ℤ)).toNat
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have ha₀_cast : (a₀ : ℤ) = a % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg a hqZ.ne')
    have ha₀_mod : (a₀ : ℤ) ≡ a [ZMOD (q : ℤ)] := by
      rw [ha₀_cast]
      exact Int.mod_modEq a (q : ℤ)
    have ha₀_cop : Nat.Coprime a₀ q := by
      refine Nat.coprime_of_dvd fun p hpr hpa₀ hpq => ?_
      have hsub_dvd : (q : ℤ) ∣ (a₀ : ℤ) - a := Int.modEq_iff_dvd.mp ha₀_mod.symm
      have hp_sub : (p : ℤ) ∣ (a₀ : ℤ) - a := (Int.natCast_dvd_natCast.mpr hpq).trans hsub_dvd
      have hp_a₀ : (p : ℤ) ∣ (a₀ : ℤ) := Int.natCast_dvd_natCast.mpr hpa₀
      have hp_a : (p : ℤ) ∣ a := by
        have h := dvd_sub hp_a₀ hp_sub
        simpa using h
      have hp_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hp_a
      exact hpr.not_dvd_one (by
        have := Nat.dvd_gcd hpq hp_nat
        rwa [hqa] at this)
    let u := BettinChandee.invVal m q
    have hmu : m * u ≡ 1 [MOD q] := BettinChandee.invVal_mul_modEq hq hmq
    have hu_cop : Nat.Coprime u q := by
      refine Nat.coprime_of_dvd fun p hpr hpu hpq => ?_
      have h1 : m * u ≡ 1 [MOD p] := hmu.of_dvd hpq
      have h2 : p ∣ m * u := dvd_mul_of_dvd_right hpu m
      have h3 : (m * u) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      have h4 : 1 % p = 0 := Eq.trans h1.symm h3
      exact hpr.not_dvd_one (Nat.dvd_iff_mod_eq_zero.mpr h4)
    let r := a₀ * u
    have hr_cop : Nat.Coprime r q := ha₀_cop.mul_left hu_cop
    have hf1 : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
          (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n % q = r % q ∧ Nat.Coprime n 1) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      rw [show (n % q = r % q ∧ Nat.Coprime n 1) ↔ n % q = r % q by simp]
      have h1 : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔ (m * n : ℕ) ≡ a₀ [MOD q] := by
        rw [← Int.modEq_iff_dvd, Int.modEq_comm]
        constructor
        · intro h
          exact Int.natCast_modEq_iff.mp (h.trans ha₀_mod.symm)
        · intro h
          exact (Int.natCast_modEq_iff.mpr h).trans ha₀_mod
      rw [h1]
      constructor
      · intro hmn
        have h2 : u * (m * n) ≡ u * a₀ [MOD q] := hmn.mul_left u
        have h3 : (m * u) * n ≡ 1 * n [MOD q] := hmu.mul_right n
        have h4 : u * (m * n) = (m * u) * n := by ring
        rw [h4] at h2
        have h5 : n ≡ a₀ * u [MOD q] := by
          have := h3.symm.trans h2
          simpa [one_mul, mul_comm] using this
        exact h5
      · intro hnr
        have hnr' : n ≡ a₀ * u [MOD q] := hnr
        have h2 : m * n ≡ m * (a₀ * u) [MOD q] := hnr'.mul_left m
        have h3 : a₀ * (m * u) ≡ a₀ * 1 [MOD q] := hmu.mul_left a₀
        have h4 : m * (a₀ * u) = a₀ * (m * u) := by ring
        rw [h4] at h2
        simpa [mul_one] using h2.trans h3
    have hf2 : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => Nat.Coprime (m * n) q) =
        (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => Nat.Coprime n (q * 1)) := by
      ext n
      simp only [Finset.mem_filter, mul_one]
      refine and_congr_right fun _ => ?_
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_right hmq
    rw [hf1, hf2]
    exact heStar r hr_cop
  · have hf1 : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
        (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      have hdvd : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) := (Finset.mem_filter.mp hn).2
      set g := Nat.gcd m q
      have hgm : g ∣ m := Nat.gcd_dvd_left m q
      have hgq : g ∣ q := Nat.gcd_dvd_right m q
      have hgmn : (g : ℤ) ∣ ((m * n : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hgm n)
      have hgsub : (g : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) :=
        (Int.natCast_dvd_natCast.mpr hgq).trans hdvd
      have hga : (g : ℤ) ∣ a := by
        have h := dvd_sub hgmn hgsub
        simpa using h
      have hga_nat : g ∣ a.natAbs := Int.natCast_dvd.mp hga
      have hg1 : g ∣ 1 := by
        have := Nat.dvd_gcd hgq hga_nat
        rwa [hqa] at this
      exact hmq (Nat.dvd_one.mp hg1)
    have hf2 : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => Nat.Coprime (m * n) q) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      have hc : Nat.Coprime (m * n) q := (Finset.mem_filter.mp hn).2
      exact hmq (Nat.coprime_mul_iff_left.mp hc).1
    rw [hf1, hf2, Finset.sum_empty, mul_zero, sub_zero, norm_zero]
    exact hB

end FouvryRadziwillComp
