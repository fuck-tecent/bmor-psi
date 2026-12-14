import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

open scoped BigOperators

noncomputable section

private lemma prime_pow_le_sq_totient_of_odd {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    p ^ k ≤ Nat.totient (p ^ k) ^ 2 := by
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    rcases hodd with ⟨m, hm⟩
    lia
  rw [Nat.totient_prime_pow hp (by lia : 0 < k), mul_pow, ← pow_mul]
  cases k with
  | zero => lia
  | succ m =>
    have h1 : p ≤ (p - 1) ^ 2 := by
      have hsq : (p - 1) ^ 2 + 2 * p = p ^ 2 + 1 := by
        zify [show 1 ≤ p by lia]; ring
      nlinarith
    have h2 : p ^ m ≤ p ^ (m * 2) := Nat.pow_le_pow_right hp.pos (by lia)
    calc p ^ (m + 1) = p ^ m * p := by rw [pow_succ]
      _ ≤ p ^ (m * 2) * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1

theorem nat_le_sq_totient_of_odd : ∀ {M : ℕ}, Odd M → M ≤ Nat.totient M ^ 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    by_cases hM1 : M ≤ 1
    · rcases hM with ⟨m, hm⟩
      have hMeq : M = 1 := by lia
      subst hMeq; norm_num
    · have hM_gt1 : 1 < M := by lia
      have hM_pos : 0 < M := by lia
      set p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by lia)
      have hp_dvd : p ∣ M := Nat.minFac_dvd M
      have hp_odd : Odd p := by
        rcases hM with ⟨m, hm⟩
        by_contra hnot
        have hpeven : Even p := Nat.not_odd_iff_even.mp hnot
        have h2p : 2 ∣ p := even_iff_two_dvd.mp hpeven
        have h2M : 2 ∣ M := dvd_trans h2p hp_dvd
        lia
      set k := M.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hM_pos.ne' hp_dvd
      have hpk_dvd : p ^ k ∣ M := Nat.ordProj_dvd M p
      set M' := M / p ^ k
      have hM_eq : M = p ^ k * M' := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) M' := by
        have h1 : ¬ p ∣ M' := Nat.not_dvd_ordCompl hp hM_pos.ne'
        exact (hp.coprime_iff_not_dvd.mpr h1).pow_left k
      have hM'_odd : Odd M' := by
        rw [hM_eq] at hM
        exact (Nat.odd_mul.mp hM).2
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hM'_lt : M' < M := Nat.div_lt_self hM_pos hpk_gt1
      have h1 := prime_pow_le_sq_totient_of_odd hp hp_odd (by lia : 1 ≤ k)
      have h2 := ih M' hM'_lt hM'_odd
      rw [hM_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul h1 h2

theorem sqrt_le_totient_of_odd {M : ℕ} (hM : Odd M) :
    Real.sqrt (M : ℝ) ≤ (Nat.totient M : ℝ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast nat_le_sq_totient_of_odd hM

theorem totient_ge_four_of_odd_ge_five {M : ℕ} (hM : Odd M) (h5 : 5 ≤ M) :
    4 ≤ Nat.totient M := by
  have hsq := nat_le_sq_totient_of_odd hM
  have heven : Even (Nat.totient M) := Nat.totient_even (by lia)
  rcases heven with ⟨t, ht⟩
  by_contra hlt
  have ht1 : t ≤ 1 := by lia
  have hphi2 : Nat.totient M ≤ 2 := by lia
  have hM4 : M ≤ 4 := hsq.trans (by nlinarith)
  lia

private lemma neg_one_ne_one_zmod {M : ℕ} (hM : 3 ≤ M) : (-1 : ZMod M) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod M) = 0 := by
    have : (1 : ZMod M) + 1 = 0 := by linear_combination -h
    simpa [one_add_one_eq_two] using this
  have hdvd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h2)
  have hle : M ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  lia

theorem sum_char_neg_one_eq_zero {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    ∑ χ : DirichletCharacter ℂ M, χ (-1) = 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := M)
    (a := (1 : ZMod M)) isUnit_one (-1 : ZMod M)
  have hne : (1 : ZMod M) ≠ -1 := (neg_one_ne_one_zmod hM).symm
  simpa [hne] using h

theorem card_even_odd_characters {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    ((Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)).card : ℝ) =
      (Nat.totient M : ℝ) / 2 ∧
    ((Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) ≠ 1)).card : ℝ) =
      (Nat.totient M : ℝ) / 2 := by
  set Ev := Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)
  set Od := Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) ≠ 1)
  have hcard_tot : Ev.card + Od.card = Nat.totient M := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (DirichletCharacter ℂ M)))
      (p := fun χ => χ (-1) = 1)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
    exact h1
  have hsum := sum_char_neg_one_eq_zero (M := M) hM
  have hsplit : (∑ χ : DirichletCharacter ℂ M, χ (-1)) =
      (Ev.card : ℂ) - (Od.card : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)]
    have hE : ∑ χ ∈ Ev, χ (-1) = (Ev.card : ℂ) := by
      have : ∀ χ ∈ Ev, χ (-1) = 1 := fun χ hχ => (Finset.mem_filter.mp hχ).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hO : ∑ χ ∈ Od, χ (-1) = -(Od.card : ℂ) := by
      have : ∀ χ ∈ Od, χ (-1) = -1 := fun χ hχ => by
        have hne : χ (-1) ≠ 1 := (Finset.mem_filter.mp hχ).2
        rcases χ.even_or_odd with hev | hodd
        · exact absurd hev hne
        · exact hodd
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    change (∑ χ ∈ Ev, χ (-1)) + (∑ χ ∈ Od, χ (-1)) = (Ev.card : ℂ) - (Od.card : ℂ)
    rw [hE, hO, sub_eq_add_neg]
  rw [hsplit] at hsum
  have hre := congrArg Complex.re hsum
  simp only [sub_re, natCast_re, zero_re] at hre
  have htotR : (Ev.card : ℝ) + (Od.card : ℝ) = (Nat.totient M : ℝ) := by exact_mod_cast hcard_tot
  constructor <;> linarith

theorem sum_primitive_apply_prime_pow_nonneg {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ (∑ χ : DirichletCharacter ℂ M, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor)).re := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Nat.cast_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, natCast_re]
    exact Nat.cast_nonneg _
  have hM_ne : M ≠ 0 := NeZero.ne M
  set a := M.factorization p
  set M' := M / p ^ a
  have hpa_dvd : p ^ a ∣ M := Nat.ordProj_dvd M p
  have hM'_dvd : M' ∣ M := Nat.div_dvd_of_dvd hpa_dvd
  have hM_eq : M = p ^ a * M' := (Nat.mul_div_cancel' hpa_dvd).symm
  have hM'_ne : M' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hM_eq; exact hM_ne hM_eq
  have : NeZero M' := ⟨hM'_ne⟩
  have hp_ndvd_M' : ¬ p ∣ M' := Nat.not_dvd_ordCompl hp hM_ne
  have hcop_p_M' : Nat.Coprime p M' := hp.coprime_iff_not_dvd.mpr hp_ndvd_M'
  have hcop_pk_M' : Nat.Coprime (p ^ k) M' := hcop_p_M'.pow_left k
  have hcop_pa_M' : Nat.Coprime (p ^ a) M' := hcop_p_M'.pow_left a
  let S_good := Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ.conductor ∣ M')
  have hzero_bad : ∀ χ : DirichletCharacter ℂ M, ¬ (χ.conductor ∣ M') →
      χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = 0 := by
    intro χ hndvd
    have hpdvd_cond : p ∣ χ.conductor := by
      by_contra hnp
      have hcop_c_pa : Nat.Coprime χ.conductor (p ^ a) :=
        (hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a
      have hc_dvd : χ.conductor ∣ p ^ a * M' := hM_eq ▸ χ.conductor_dvd_level
      exact hndvd (hcop_c_pa.dvd_of_dvd_mul_left hc_dvd)
    have hncop : ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (χ.conductor : ℤ) := by
      intro hcopZ
      have hcopN : Nat.Coprime (p ^ k) χ.conductor := Nat.isCoprime_iff_coprime.mp hcopZ
      have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p hk0
      have h1 : p ∣ 1 := hcopN ▸ Nat.dvd_gcd hp_dvd_pk hpdvd_cond
      exact hp.ne_one (Nat.dvd_one.mp h1)
    have h0 := (χ.primitiveCharacter.apply_eq_zero_iff (a := ((p ^ k : ℕ) : ℤ))).mpr hncop
    simpa only [Int.cast_natCast] using h0
  have hsum_filt : ∑ χ : DirichletCharacter ℂ M,
        χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) =
      ∑ χ ∈ S_good, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ M => χ.conductor ∣ M')]
    have hbad : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => ¬ χ.conductor ∣ M'),
        χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = 0 :=
      Finset.sum_eq_zero fun χ hχ => hzero_bad χ (Finset.mem_filter.mp hχ).2
    rw [hbad, add_zero]
  have hbij : ∑ χ ∈ S_good, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) =
      ∑ χ' : DirichletCharacter ℂ M', χ' ((p ^ k : ℕ) : ZMod M') := by
    symm
    refine Finset.sum_bij (fun χ' _ => DirichletCharacter.changeLevel hM'_dvd χ') ?_ ?_ ?_ ?_
    · intro χ' _
      simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [DirichletCharacter.conductor_changeLevel χ' hM'_dvd]
      exact χ'.conductor_dvd_level
    · intro χ₁ _ χ₂ _ hEq
      exact DirichletCharacter.changeLevel_injective hM'_dvd hEq
    · intro χ hχ
      have hc_dvd : χ.conductor ∣ M' := (Finset.mem_filter.mp hχ).2
      have hft : χ.FactorsThrough M' :=
        (χ.mem_conductorSet_iff_conductor_dvd hM'_dvd).mpr hc_dvd
      refine ⟨hft.χ₀, Finset.mem_univ _, ?_⟩
      exact hft.eq_changeLevel.symm
    · intro χ' _
      have h1 := DirichletCharacter.primitiveCharacter_changeLevel_apply hM'_dvd χ' ((p ^ k : ℕ) : ℤ)
      have h2 := χ'.primitiveCharacter_apply_of_isCoprime (a := ((p ^ k : ℕ) : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop_pk_M')
      simpa only [Int.cast_natCast] using (h1.trans h2).symm
  rw [hsum_filt, hbij]
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := M')
    (a := (1 : ZMod M')) isUnit_one ((p ^ k : ℕ) : ZMod M')
  have horth' : ∑ χ' : DirichletCharacter ℂ M', χ' ((p ^ k : ℕ) : ZMod M') =
      if (1 : ZMod M') = ((p ^ k : ℕ) : ZMod M') then (Nat.totient M' : ℂ) else 0 := by
    simpa using horth
  rw [horth']
  split_ifs
  · simp only [natCast_re]; exact Nat.cast_nonneg _
  · simp

def primitiveLFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  @DirichletCharacter.LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

lemma LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) s = -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]

private lemma finset_sum_tsum_eq_tsum_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' n : ℕ, f i n = ∑' n : ℕ, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Summable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_s : Summable (fun n => ∑ i ∈ s, f i n) := summable_sum hfs
    rw [Finset.sum_insert ha, ih hfs, ← hfa.tsum_add hsum_s]
    refine tsum_congr fun n => ?_
    rw [Finset.sum_insert ha]

theorem sum_re_logDeriv_primitive_le_zero {M : ℕ} [NeZero M] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ M,
      (deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)).re ≤ 0 := by
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hsumm_χ : ∀ χ : DirichletCharacter ℂ M,
      Summable (fun n : ℕ => LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n) := fun χ =>
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.primitiveCharacter hσc
  have hchar_eq : ∀ χ : DirichletCharacter ℂ M,
      -(deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)) =
        ∑' n : ℕ, LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have h := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ.primitiveCharacter hσc
    unfold primitiveLFunction
    rw [← h]; rfl
  have hsum_neg : -(∑ χ : DirichletCharacter ℂ M,
        deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)) =
      ∑' n : ℕ, ∑ χ : DirichletCharacter ℂ M,
        LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [hchar_eq]
    apply finset_sum_tsum_eq_tsum_sum
    intro χ _; exact hsumm_χ χ
  have hsumm_all : Summable (fun n : ℕ => ∑ χ : DirichletCharacter ℂ M,
      LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n) :=
    summable_sum fun χ _ => hsumm_χ χ
  have hre_eq : -(∑ χ : DirichletCharacter ℂ M,
        (deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)).re) =
      ∑' n : ℕ, (∑ χ : DirichletCharacter ℂ M,
        LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n).re := by
    have h1 := congrArg Complex.re hsum_neg
    rw [neg_re, Complex.re_sum] at h1
    rw [h1]
    exact Complex.reCLM.map_tsum hsumm_all
  have hterm_nn : ∀ n : ℕ, 0 ≤ (∑ χ : DirichletCharacter ℂ M,
      LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n).re := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · by_cases hpp : IsPrimePow n
      · rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, k, hp, _, rfl⟩
        have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpk_ne)
        have hfac : ∀ χ : DirichletCharacter ℂ M,
            LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) (p ^ k) =
              ((Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) ^ σ : ℝ) : ℂ) *
                χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) := by
          intro χ
          simp only [LSeries.term, hpk_ne, ↓reduceIte, Pi.mul_apply, Complex.ofReal_div]
          rw [show (((p ^ k : ℕ) : ℂ) ^ (σ : ℂ)) = ((((p ^ k : ℕ) : ℝ) ^ σ : ℝ) : ℂ) from by
            rw [Complex.ofReal_cpow hpk_pos.le]; simp]
          ring
        simp_rw [hfac, ← Finset.mul_sum, Complex.re_ofReal_mul]
        exact mul_nonneg
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hpk_pos.le _))
          (sum_primitive_apply_prime_pow_nonneg hp k)
      · have hL0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        have h0 : ∀ χ : DirichletCharacter ℂ M,
            LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n = 0 := by
          intro χ; simp [LSeries.term, hn0, hL0]
        simp [h0]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (∑ χ : DirichletCharacter ℂ M,
      LSeries.term ((fun n : ℕ => (χ.primitiveCharacter n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (σ : ℂ) n).re :=
    tsum_nonneg hterm_nn
  linarith

def xiZeta (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiZeta : Differentiable ℂ xiZeta :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

theorem xiZeta_one_sub (s : ℂ) : xiZeta (1 - s) = xiZeta s := by
  unfold xiZeta
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xiZeta_eq_mul_completed (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  unfold xiZeta
  rw [completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

theorem xiZeta_eq_mul_riemannZeta {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * s.Gammaℝ * riemannZeta s := by
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  rw [xiZeta_eq_mul_completed s hs_ne0 hs1, riemannZeta_def_of_ne_zero hs_ne0]
  have hG : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  field_simp [hG]

theorem xiZeta_conj (s : ℂ) : xiZeta (starRingEnd ℂ s) = starRingEnd ℂ (xiZeta s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [xiZeta]
  · by_cases hs1 : s = 1
    · subst hs1; simp [xiZeta]
    · have hc0 : starRingEnd ℂ s ≠ 0 := by simpa using hs0
      have hc1 : starRingEnd ℂ s ≠ 1 := by
        intro h; exact hs1 (by simpa using congrArg (starRingEnd ℂ) h)
      rw [xiZeta_eq_mul_completed _ hc0 hc1, xiZeta_eq_mul_completed s hs0 hs1,
        completedRiemannZeta_conj]
      simp [map_mul, map_sub]

theorem xiZeta_eq_zero_iff_crit (hRH : CitedPremises.RiemannZetaZerosOnLine) (s : ℂ) :
    xiZeta s = 0 ↔ s.re = 1 / 2 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    by_cases hs0 : s = 0
    · subst hs0; simp [xiZeta] at h0
    · by_cases hs1 : s = 1
      · subst hs1; simp [xiZeta] at h0
      · by_cases hre_pos : 0 < s.re
        · rw [xiZeta_eq_mul_riemannZeta hre_pos hs1] at h0
          have hfac : s * (s - 1) * s.Gammaℝ ≠ 0 :=
            mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
              (Complex.Gammaℝ_ne_zero_of_re_pos hre_pos)
          have hz : riemannZeta s = 0 := (mul_eq_zero.mp h0).resolve_left hfac
          have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
            rintro ⟨n, hn⟩
            have hre := congrArg Complex.re hn
            simp at hre
            linarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨hRH s hz hntriv hs1, hz⟩
        · have h1re : 0 < (1 - s).re := by simp; linarith [le_of_not_gt hre_pos]
          have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
          have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
          have h0' : xiZeta (1 - s) = 0 := by rw [xiZeta_one_sub]; exact h0
          rw [xiZeta_eq_mul_riemannZeta h1re h1s_ne1] at h0'
          have hfac : (1 - s) * (1 - s - 1) * (1 - s).Gammaℝ ≠ 0 :=
            mul_ne_zero (mul_ne_zero h1s_ne0 (sub_ne_zero.mpr h1s_ne1))
              (Complex.Gammaℝ_ne_zero_of_re_pos h1re)
          have hz' : riemannZeta (1 - s) = 0 := (mul_eq_zero.mp h0').resolve_left hfac
          have hntriv' : ¬∃ n : ℕ, 1 - s = -2 * ((n : ℂ) + 1) := by
            rintro ⟨n, hn⟩
            have := congrArg Complex.re hn
            simp at this h1re
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hhalf := hRH (1 - s) hz' hntriv' h1s_ne1
          simp at hhalf
          linarith [le_of_not_gt hre_pos]
  · rintro ⟨hre, hz⟩
    have hs1 : s ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
    rw [xiZeta_eq_mul_riemannZeta (by linarith) hs1, hz, mul_zero]

lemma xiZeta_logDeriv_eq_right {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    deriv xiZeta s / xiZeta s =
      1 / s + 1 / (s - 1) + deriv Complex.Gammaℝ s / s.Gammaℝ +
        deriv riemannZeta s / riemannZeta s := by
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hs_sub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hG_ne0 : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    show IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) from
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : xiZeta =ᶠ[𝓝 s] fun w => w * (w - 1) * w.Gammaℝ * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with w hw
    exact xiZeta_eq_mul_riemannZeta hw.1 hw.2
  have hG_diff : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
      refine DifferentiableAt.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      exact differentiableAt_id.neg.div_const 2
    have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s :=
      (Complex.differentiableAt_Gamma (s / 2) fun m hm => by
        have := congrArg Complex.re hm; simp at this; linarith).comp s
        (differentiableAt_id.div_const 2)
    exact h1.mul h2
  have hZ_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hP1 : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hP2 : HasDerivAt (fun w : ℂ => w * (w - 1) * w.Gammaℝ)
      ((1 * (s - 1) + s * 1) * s.Gammaℝ + s * (s - 1) * deriv Complex.Gammaℝ s) s :=
    hP1.mul hG_diff.hasDerivAt
  have hP3 : HasDerivAt (fun w : ℂ => w * (w - 1) * w.Gammaℝ * riemannZeta w)
      (((1 * (s - 1) + s * 1) * s.Gammaℝ + s * (s - 1) * deriv Complex.Gammaℝ s) * riemannZeta s +
        s * (s - 1) * s.Gammaℝ * deriv riemannZeta s) s :=
    hP2.mul hZ_diff.hasDerivAt
  rw [hev.deriv_eq, xiZeta_eq_mul_riemannZeta hs0 hs1, hP3.deriv]
  field_simp [hs_ne0, hs_sub1, hG_ne0, hz]

lemma xiZeta_neg_logDeriv_eq_one_sub {s : ℂ} (_hxi : xiZeta s ≠ 0) :
    -(deriv xiZeta s / xiZeta s) = deriv xiZeta (1 - s) / xiZeta (1 - s) := by
  have hcomp : HasDerivAt (fun w : ℂ => xiZeta (1 - w)) (-deriv xiZeta (1 - s)) s := by
    have h1 := (differentiable_xiZeta (1 - s)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) s := by
      have h := (hasDerivAt_id s).neg.const_add (1 : ℂ)
      have hfn : (fun x : ℂ => (1 : ℂ) + (-id) x) = fun w => 1 - w := by
        ext w; simp [sub_eq_add_neg]
      rwa [hfn] at h
    have h3 : HasDerivAt (fun w : ℂ => xiZeta (1 - w)) (deriv xiZeta (1 - s) * -1) s := by
      simpa [Function.comp_def] using h1.comp s h2
    simpa only [mul_neg_one] using h3
  have heq : (fun w : ℂ => xiZeta (1 - w)) = xiZeta := funext xiZeta_one_sub
  rw [heq] at hcomp
  rw [hcomp.deriv, xiZeta_one_sub, neg_div, neg_neg]

lemma xiZeta_logDeriv_conj {s : ℂ} (_hxi : xiZeta s ≠ 0) :
    deriv xiZeta (starRingEnd ℂ s) / xiZeta (starRingEnd ℂ s) =
      starRingEnd ℂ (deriv xiZeta s / xiZeta s) := by
  have hderiv : deriv xiZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv xiZeta s) := by
    have h1 : HasDerivAt xiZeta (deriv xiZeta s) s := (differentiable_xiZeta s).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => starRingEnd ℂ (xiZeta (starRingEnd ℂ w)))
        (starRingEnd ℂ (deriv xiZeta s)) (starRingEnd ℂ s) := by
      rw [hasDerivAt_iff_tendsto_slope]
      have ht := hasDerivAt_iff_tendsto_slope.mp h1
      have hconj := (Complex.continuous_conj.tendsto (deriv xiZeta s)).comp ht
      have hmap : Filter.Tendsto (starRingEnd ℂ) (𝓝[≠] (starRingEnd ℂ s)) (𝓝[≠] s) := by
        rw [tendsto_nhdsWithin_iff]
        have hct : ContinuousAt (starRingEnd ℂ) (starRingEnd ℂ s) := Complex.continuous_conj.continuousAt
        rw [ContinuousAt, Complex.conj_conj] at hct
        refine ⟨hct.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw => by
            intro heq; exact hw (by simpa using congrArg (starRingEnd ℂ) heq)⟩
      refine (hconj.comp hmap).congr fun w => ?_
      simp only [Function.comp_apply, slope_def_field, Complex.conj_conj, map_div₀, map_sub]
    have heq : (fun w : ℂ => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) = xiZeta := by
      ext w; rw [xiZeta_conj, Complex.conj_conj]
    rw [heq] at h2
    exact h2.deriv
  rw [hderiv, xiZeta_conj, map_div₀]

lemma norm_logDeriv_Gammaℝ_le_log {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖deriv Complex.Gammaℝ s / s.Gammaℝ‖ ≤ 6 + (5 / 2 : ℝ) * Real.log (2 + ‖s‖) := by
  have hs0 : 0 < s.re := by linarith
  have h := norm_logDeriv_gammaFactor_le_log (1 : DirichletCharacter ℂ 1) hs
  have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
    ext w; simp [DirichletCharacter.gammaFactor]
  rwa [hgf] at h

private lemma xiZeta_horizontal_bound (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {σ₁ : ℝ} (hσ1_ge3 : 3 ≤ σ₁) {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 - σ₁ ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
        xiZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv xiZeta ((xr : ℂ) + (yr : ℂ) * I) / xiZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 := by
  obtain ⟨T', hT1, hT2, hhor⟩ :=
    exists_good_shift_height_zeta hRH (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hT'_pos : 0 < T' := by linarith
  have hlog680 : 1 ≤ Real.log (680 * ((M : ℝ) + 3)) := by
    have : Real.exp 1 ≤ 680 * ((M : ℝ) + 3) := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hlog4 : 1 ≤ Real.log (4 + σ₁) := by
    have : Real.exp 1 ≤ 4 + σ₁ := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hright_bound : ∀ (xr yr : ℝ), 1 / 2 ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      xiZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv xiZeta ((xr : ℂ) + (yr : ℂ) * I) / xiZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 := by
    intro xr yr hxr1 hxr2 hyr
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg]; exact abs_of_pos hT'_pos
    have hz_ne1 : z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hz_ne0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hnz_le : 2 + ‖z‖ ≤ (4 + σ₁) * (680 * ((M : ℝ) + 3)) := by
      have h1 := norm_add_le (xr : ℂ) ((yr : ℂ) * I)
      have h2 : ‖z‖ ≤ σ₁ + T' := by
        have h' : ‖z‖ ≤ xr + T' := by
          simpa [z, Complex.norm_real, abs_of_pos (by linarith : 0 < xr), hyr_abs] using h1
        linarith
      nlinarith
    have hlogz : Real.log (2 + ‖z‖) ≤ Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁) := by
      have h := Real.log_le_log (by positivity) hnz_le
      rw [Real.log_mul (by positivity) (by positivity)] at h; linarith
    have hgam : ‖deriv Complex.Gammaℝ z / z.Gammaℝ‖ ≤
        6 + (5 / 2 : ℝ) * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) := by
      have h := norm_logDeriv_Gammaℝ_le_log (s := z) (by simp [z]; linarith)
      linarith
    have hrat1 : ‖(1 : ℂ) / z‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hz_ne0)]
      have : (1 / 2 : ℝ) ≤ ‖z‖ := (show (1 / 2 : ℝ) ≤ z.re by simp [z]; linarith).trans (Complex.re_le_norm z)
      linarith
    have hrat2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hne)]
      have him : T' ≤ ‖z - 1‖ := by
        have := Complex.abs_im_le_norm (z - 1)
        simpa [z, hyr_abs] using this
      linarith
    have hZ_info : riemannZeta z ≠ 0 ∧
        ‖deriv riemannZeta z / riemannZeta z‖ ≤
          12000 * (Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      by_cases hxr32 : xr ≤ 3 / 2
      · obtain ⟨hzne, hbd⟩ := hhor xr yr (by linarith) hxr32 hyr
        refine ⟨hzne, hbd.trans ?_⟩
        have hlog_sq : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 2 * Real.log (680 * ((M : ℝ) + 3)) := by
          have hle : 1440 * ((M : ℝ) + 3) ^ 2 ≤ (680 * ((M : ℝ) + 3)) ^ 2 := by nlinarith
          have h := Real.log_le_log (by positivity) hle
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) :=
          Real.log_nonneg (by nlinarith)
        have hsq := pow_le_pow_left₀ hlog_nn hlog_sq 2
        nlinarith
      · refine ⟨riemannZeta_ne_zero_of_one_le_re (by simp [z]; linarith), ?_⟩
        have h32 := norm_logDeriv_zeta_three_halves_le (s := z) (by simp [z]; linarith)
        nlinarith
    have hxi_ne : xiZeta z ≠ 0 := by
      rw [xiZeta_eq_mul_riemannZeta (by simp [z]; linarith) hz_ne1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz_ne0 (sub_ne_zero.mpr hz_ne1))
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z]; linarith))) hZ_info.1
    refine ⟨hxi_ne, ?_⟩
    rw [xiZeta_logDeriv_eq_right (by simp [z]; linarith) hz_ne1 hZ_info.1]
    have htri1 := norm_add_le (1 / z + 1 / (z - 1) + deriv Complex.Gammaℝ z / z.Gammaℝ)
      (deriv riemannZeta z / riemannZeta z)
    have htri2 := norm_add_le (1 / z + 1 / (z - 1)) (deriv Complex.Gammaℝ z / z.Gammaℝ)
    have htri3 := norm_add_le ((1 : ℂ) / z) ((1 : ℂ) / (z - 1))
    nlinarith [hZ_info.2]
  intro xr yr hxr1 hxr2 hyr
  by_cases hhalf : 1 / 2 ≤ xr
  · exact hright_bound xr yr hhalf hxr2 hyr
  · have h1xr1 : 1 / 2 ≤ 1 - xr := by linarith
    have h1xr2 : 1 - xr ≤ σ₁ := by linarith
    have hneg_yr : -yr = T' ∨ -yr = -T' := by
      rcases hyr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have hr := hright_bound (1 - xr) (-yr) h1xr1 h1xr2 hneg_yr
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have h1z : 1 - z = ((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have hxi_ne : xiZeta z ≠ 0 := by rw [← xiZeta_one_sub, h1z]; exact hr.1
    refine ⟨hxi_ne, ?_⟩
    rw [← norm_neg, xiZeta_neg_logDeriv_eq_one_sub hxi_ne, h1z]
    exact hr.2

lemma integral_inv_sq_add_le_pi_div {R : ℝ} (hR_pos : 0 < R) (t T : ℝ) :
    ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ Real.pi / R := by
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (1 / R) * Real.arctan ((y - t) / R))
      (1 / (R ^ 2 + (y - t) ^ 2)) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (y - t) / R) (1 / R) y :=
      ((hasDerivAt_id y).sub_const t).div_const R
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan ((y - t) / R))
        (1 / (1 + ((y - t) / R) ^ 2) * (1 / R)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((y - t) / R)).comp y h1
    have h3 := h2.const_mul (1 / R)
    have heq : (1 / R) * (1 / (1 + ((y - t) / R) ^ 2) * (1 / R)) = 1 / (R ^ 2 + (y - t) ^ 2) := by
      have hden : 1 + ((y - t) / R) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hden2 : R ^ 2 + (y - t) ^ 2 ≠ 0 := hden_ne y
      field_simp [hR_pos.ne', hden, hden2]
    rwa [heq] at h3
  have hcont : Continuous (fun y : ℝ => 1 / (R ^ 2 + (y - t) ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) (hcont.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two ((T - t) / R)
  have h2 := Real.neg_pi_div_two_lt_arctan ((-T - t) / R)
  have hinv_pos : 0 < 1 / R := one_div_pos.mpr hR_pos
  nlinarith [show (1 / R) * (Real.pi / 2) - (1 / R) * (-(Real.pi / 2)) = Real.pi / R by ring]

private lemma integral_rpow_neg_three_halves_le {R : ℝ} (hR_pos : 0 < R) (t : ℝ) {T : ℝ}
    (hT : |t| < T) :
    ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 4 * R ^ (-(1 / 2 : ℝ)) := by
  have hcont : Continuous (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    Continuous.rpow (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)))
      continuous_const fun y => Or.inl (by linarith [abs_nonneg (y - t)])
  have hsplit : ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) =
      (∫ y : ℝ in -T..t, (R + |y - t|) ^ (-(3 / 2 : ℝ))) +
      (∫ y : ℝ in t..T, (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have ht_in : -T ≤ t ∧ t ≤ T := by have := abs_lt.mp hT; exact ⟨this.1.le, this.2.le⟩
  have hleft : ∫ y : ℝ in -T..t, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
    have hcongr : Set.EqOn (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ)))
        (fun y : ℝ => (R + (t - y)) ^ (-(3 / 2 : ℝ))) (Set.uIcc (-T) t) := fun y hy => by
      rw [Set.uIcc_of_le ht_in.1] at hy; dsimp only; rw [abs_of_nonpos (by linarith [hy.2]), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ y ∈ Set.uIcc (-T) t,
        HasDerivAt (fun y : ℝ => 2 * (R + (t - y)) ^ (-(1 / 2 : ℝ)))
          ((R + (t - y)) ^ (-(3 / 2 : ℝ))) y := fun y hy => by
      rw [Set.uIcc_of_le ht_in.1] at hy
      have hpos : 0 < R + (t - y) := by linarith [hy.2]
      have h1 : HasDerivAt (fun y : ℝ => R + (t - y)) (-1) y := by
        have h := ((hasDerivAt_id y).neg.const_add t).const_add R
        have hfn : (fun x : ℝ => R + (t + (-id) x)) = fun y => R + (t - y) := by
          ext z; simp [sub_eq_add_neg]
        rwa [hfn] at h
      have h2 : HasDerivAt (fun y : ℝ => (R + (t - y)) ^ (-(1 / 2 : ℝ)))
          ((-(1 / 2 : ℝ)) * (R + (t - y)) ^ (-(1 / 2 : ℝ) - 1) * (-1)) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp y h1
      have h3 := h2.const_mul 2
      have heq : 2 * ((-(1 / 2 : ℝ)) * (R + (t - y)) ^ (-(1 / 2 : ℝ) - 1) * (-1)) =
          (R + (t - y)) ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rwa [heq] at h3
    have hc' : ContinuousOn (fun y : ℝ => (R + (t - y)) ^ (-(3 / 2 : ℝ))) (Set.uIcc (-T) t) := by
      rw [Set.uIcc_of_le ht_in.1]
      exact ContinuousOn.rpow (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
        continuousOn_const fun y hy => Or.inl (by linarith [hy.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable]
    have hnn : 0 ≤ 2 * (R + (t - -T)) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht_in.1]) _)
    simpa using sub_le_self (2 * R ^ (-(1 / 2 : ℝ))) hnn
  have hright : ∫ y : ℝ in t..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
    have hcongr : Set.EqOn (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ)))
        (fun y : ℝ => (R + (y - t)) ^ (-(3 / 2 : ℝ))) (Set.uIcc t T) := fun y hy => by
      rw [Set.uIcc_of_le ht_in.2] at hy; dsimp only; rw [abs_of_nonneg (by linarith [hy.1])]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ y ∈ Set.uIcc t T,
        HasDerivAt (fun y : ℝ => -(2 * (R + (y - t)) ^ (-(1 / 2 : ℝ))))
          ((R + (y - t)) ^ (-(3 / 2 : ℝ))) y := fun y hy => by
      rw [Set.uIcc_of_le ht_in.2] at hy
      have hpos : 0 < R + (y - t) := by linarith [hy.1]
      have h1 : HasDerivAt (fun y : ℝ => R + (y - t)) 1 y :=
        ((hasDerivAt_id y).sub_const t).const_add R
      have h2 : HasDerivAt (fun y : ℝ => (R + (y - t)) ^ (-(1 / 2 : ℝ)))
          ((-(1 / 2 : ℝ)) * (R + (y - t)) ^ (-(1 / 2 : ℝ) - 1) * 1) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp y h1
      have h3 := (h2.const_mul 2).neg
      have heq : -(2 * ((-(1 / 2 : ℝ)) * (R + (y - t)) ^ (-(1 / 2 : ℝ) - 1) * 1)) =
          (R + (y - t)) ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rwa [heq] at h3
    have hc' : ContinuousOn (fun y : ℝ => (R + (y - t)) ^ (-(3 / 2 : ℝ))) (Set.uIcc t T) := by
      rw [Set.uIcc_of_le ht_in.2]
      exact ContinuousOn.rpow (continuousOn_const.add (continuousOn_id.sub continuousOn_const))
        continuousOn_const fun y hy => Or.inl (by linarith [hy.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable]
    have hnn : 0 ≤ 2 * (R + (T - t)) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht_in.2]) _)
    simp only [sub_self, add_zero, sub_neg_eq_add]; linarith
  linarith

private lemma integral_log_div_sq_le_aux {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 2 ≤ R)
    (t : ℝ) {T : ℝ} (hT : |t| < T) :
    ∫ y : ℝ in -T..T, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
      ((Real.pi + 32) / R) * (A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R)) := by
  have hR_pos : 0 < R := by linarith
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg t) hT.le
  set C0 : ℝ := A + B * Real.log (2 + R + |t|) + B * Real.log R
  have hC0_nn : 0 ≤ C0 := add_nonneg (add_nonneg hA
    (mul_nonneg hB (Real.log_nonneg (by linarith [abs_nonneg t]))))
    (mul_nonneg hB (Real.log_nonneg (by linarith)))
  have hsub : ∀ y : ℝ, Real.log (2 + R + |y|) ≤
      Real.log (2 + R + |t|) + Real.log R + 2 * Real.sqrt (|y - t| / R) := fun y => by
    have h1 : 2 + R + |y| ≤ (2 + R + |t|) * R * (1 + |y - t| / R) := by
      have habs : |y| ≤ |t| + |y - t| := by
        have := abs_add_le (y - t) t; rw [sub_add_cancel] at this; linarith
      have hmul : (2 + R + |t|) * R * (1 + |y - t| / R) =
          (2 + R + |t|) * R + (2 + R + |t|) * |y - t| := by field_simp [hR_pos.ne']
      rw [hmul]; nlinarith [abs_nonneg t, abs_nonneg (y - t)]
    have h2 := Real.log_le_log (by linarith [abs_nonneg y]) h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by linarith [abs_nonneg t]) hR_pos.ne'] at h2
    have h3 : Real.log (1 + |y - t| / R) ≤ 2 * Real.sqrt (|y - t| / R) := by
      have hu : 0 ≤ |y - t| / R := by positivity
      have hsq : Real.log (1 + Real.sqrt (|y - t| / R)) ≤ Real.sqrt (|y - t| / R) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt (|y - t| / R) by positivity); linarith
      have hle : 1 + |y - t| / R ≤ (1 + Real.sqrt (|y - t| / R)) ^ 2 := by
        nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg (|y - t| / R)]
      have hl := Real.log_le_log (by linarith) hle
      rw [Real.log_pow] at hl; push_cast at hl; linarith
    linarith
  have hsqrt_maj : ∀ y : ℝ, Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2) ≤
      4 * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := fun y => by
    set u : ℝ := |y - t|
    have hu : 0 ≤ u := abs_nonneg _
    have hRu_pos : 0 < R + u := by linarith
    have hsq_u : (R + u) ^ 2 ≤ 2 * (R ^ 2 + u ^ 2) := by nlinarith [sq_nonneg (R - u)]
    have hpow_le : (R + u) ^ (3 / 2 : ℝ) * (R ^ (1 / 2 : ℝ) * Real.sqrt (u / R)) ≤
        4 * (R ^ 2 + u ^ 2) := by
      have h1 : R ^ (1 / 2 : ℝ) * Real.sqrt (u / R) = Real.sqrt u := by
        rw [Real.sqrt_div hu, ← Real.sqrt_eq_rpow]
        have hne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hne]
      rw [h1]
      have h2 : Real.sqrt u ≤ (R + u) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      have h3 : (R + u) ^ (3 / 2 : ℝ) * (R + u) ^ (1 / 2 : ℝ) = (R + u) ^ 2 := by
        rw [← Real.rpow_add hRu_pos]; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hRu_pos.le (3 / 2 : ℝ))
      rw [h3] at h4; nlinarith [sq_nonneg R, sq_nonneg u]
    rw [Real.rpow_neg hR_pos.le, Real.rpow_neg hRu_pos.le, show (y - t) ^ 2 = u ^ 2 by exact (sq_abs _).symm]
    rw [div_le_iff₀ (by positivity)]
    have hpos1 : (0 : ℝ) < R ^ (1 / 2 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (R + u) ^ (3 / 2 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ (R ^ (1 / 2 : ℝ))⁻¹ * ((R + u) ^ (3 / 2 : ℝ))⁻¹ by positivity)
    have hL : (R ^ (1 / 2 : ℝ))⁻¹ * ((R + u) ^ (3 / 2 : ℝ))⁻¹ *
        ((R + u) ^ (3 / 2 : ℝ) * (R ^ (1 / 2 : ℝ) * Real.sqrt (u / R))) = Real.sqrt (u / R) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [hL] at hmul; linarith
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hint_atan := integral_inv_sq_add_le_pi_div hR_pos t T
  have hint_rpow := integral_rpow_neg_three_halves_le hR_pos t hT
  have hpt' : ∀ y : ℝ, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
      C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 8 * B * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := fun y => by
    have h1 := hsub y; have h2 := hsqrt_maj y
    have hden : 0 < R ^ 2 + (y - t) ^ 2 := by positivity
    calc (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2)
        ≤ (C0 + 2 * B * Real.sqrt (|y - t| / R)) / (R ^ 2 + (y - t) ^ 2) :=
          div_le_div_of_nonneg_right (by dsimp [C0]; nlinarith) hden.le
      _ = C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2)) := by ring
      _ ≤ C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (4 * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  have hclog : Continuous (fun y : ℝ => Real.log (2 + R + |y|)) :=
    Continuous.log (f := fun y : ℝ => 2 + R + |y|) (continuous_const.add continuous_abs)
      fun y => ne_of_gt (by linarith [abs_nonneg y])
  have hcL : Continuous (fun y : ℝ => (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2)) :=
    (continuous_const.add (continuous_const.mul hclog)).div hcont_den hden_ne
  have hc1 : Continuous (fun y : ℝ => C0 * (1 / (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul (continuous_const.div hcont_den hden_ne)
  have hc2 : Continuous (fun y : ℝ => 8 * B * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    continuous_const.mul (Continuous.rpow (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)))
      continuous_const fun y => Or.inl (by linarith [abs_nonneg (y - t)]))
  have hc12 : Continuous (fun y : ℝ =>
      C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 8 * B * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    hc1.add hc2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcL.intervalIntegrable (-T) T) (hc12.intervalIntegrable (-T) T) fun y _ => hpt' y
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-T) T) (hc2.intervalIntegrable (-T) T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hR_inv : R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) = 1 / R := by
    rw [← Real.rpow_add hR_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) by norm_num,
      Real.rpow_neg_one, one_div]
  have ht1 := mul_le_mul_of_nonneg_left hint_atan hC0_nn
  have ht2 : 8 * B * R ^ (-(1 / 2 : ℝ)) * ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ (32 / R) * B := by
    calc 8 * B * R ^ (-(1 / 2 : ℝ)) * _
        ≤ 8 * B * R ^ (-(1 / 2 : ℝ)) * (4 * R ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_rpow (by positivity)
      _ = 32 * B * (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) := by ring
      _ = (32 / R) * B := by rw [hR_inv]; ring
  have hsum : C0 * (Real.pi / R) + (32 / R) * B ≤ ((Real.pi + 32) / R) * (C0 + 2 * B) := by
    have h1 : C0 * (Real.pi / R) ≤ (Real.pi / R) * (C0 + 2 * B) := by
      have hp : 0 ≤ Real.pi / R := by positivity
      nlinarith
    have h2 : (32 / R) * B ≤ (32 / R) * (C0 + 2 * B) := by
      have hp : 0 ≤ 32 / R := by positivity
      nlinarith
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hC0_eq : C0 + 2 * B = A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R) := by dsimp [C0]; ring
  rw [hC0_eq] at hsum; linarith

lemma analyticAt_Gammaℝ {p : ℂ} (hp : 0 < p.re) : AnalyticAt ℂ Complex.Gammaℝ p := by
  have hdG : DifferentiableOn ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
      {w : ℂ | 0 < w.re} := fun w hw => by
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w :=
      DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w :=
      (Complex.differentiableAt_Gamma (w / 2) fun m hm => by
        have := congrArg Complex.re hm; simp at this; linarith [show (0 : ℝ) < w.re from hw]).comp w
        (differentiableAt_id.div_const 2)
    exact (hd1.mul hd2).differentiableWithinAt
  have han : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) p :=
    (hdG.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) p hp
  have heq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) = Complex.Gammaℝ :=
    funext fun z => (Complex.Gammaℝ_def z).symm
  rwa [heq] at han

private lemma analyticAt_one_div_sub (a b : ℂ) (hab : b ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) b := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) {w : ℂ | w ≠ a} := fun w hw =>
    ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const a)
      (sub_ne_zero.mpr hw)).differentiableWithinAt
  exact hd.analyticAt (isOpen_ne.mem_nhds hab)

private lemma xiZeta_zero_logDeriv_pole {p : ℂ} (hp_re : 0 < p.re) (hp_ne1 : p ≠ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p,
        deriv xiZeta w / xiZeta w = (analyticOrderNatAt riemannZeta p : ℂ) / (w - p) + g w := by
  have hp_ne0 : p ≠ 0 := fun h => by rw [h] at hp_re; simp at hp_re
  have hU : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    show IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) from
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hdZ : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} := fun w hw =>
    (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hanU : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} := hdZ.analyticOnNhd isOpen_ne
  have hanZ : AnalyticAt ℂ riemannZeta p := hanU p hp_ne1
  have hnotZ : ¬ ∀ᶠ w in 𝓝 p, riemannZeta w = 0 := by
    intro hev
    have hconn : IsPreconnected {w : ℂ | w ≠ 1} :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have h0 := hanU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hp_ne1 hev (show (2 : ℂ) ≠ 1 by norm_num)
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h0
  obtain ⟨g₀, hg₀, hldZ⟩ := logDeriv_eq_order_div_add_analytic riemannZeta p hanZ hnotZ
  have hG_an : AnalyticAt ℂ Complex.Gammaℝ p := analyticAt_Gammaℝ hp_re
  have h0_an : AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / w) p := by
    simpa only [sub_zero] using analyticAt_one_div_sub 0 p hp_ne0
  have hanG : AnalyticAt ℂ (fun w => 1 / w + 1 / (w - 1) + deriv Complex.Gammaℝ w / w.Gammaℝ) p :=
    (h0_an.add (analyticAt_one_div_sub 1 p hp_ne1)).add
      (hG_an.deriv.div hG_an (Complex.Gammaℝ_ne_zero_of_re_pos hp_re))
  refine ⟨fun w => g₀ w + (1 / w + 1 / (w - 1) + deriv Complex.Gammaℝ w / w.Gammaℝ),
    hg₀.add hanG, ?_⟩
  filter_upwards [hldZ, nhdsWithin_le_nhds (hU.mem_nhds ⟨hp_re, hp_ne1⟩)] with w hw hwU
  rw [xiZeta_logDeriv_eq_right hwU.1 hwU.2 hw.1, hw.2]; ring

private lemma two_pole_zeta_right_edge_bound
    {σ₁ R T' t b₁ b₂ a₁ a₂ : ℝ}
    (hR2 : 2 ≤ R) (hσ1_ge3 : 3 ≤ σ₁) (hT'_gt : |t| < T')
    (hb1 : R ≤ σ₁ - b₁) (hb2 : R ≤ σ₁ - b₂) (hdiff_eq : |b₁ - b₂| = |a₁ - a₂|) :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₁ : ℂ) + (t : ℂ) * I)) -
         1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  have hT'_pos : 0 < T' := lt_of_le_of_lt (abs_nonneg t) hT'_gt
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₁ : ℂ) + (t : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₂ : ℂ) + (t : ℂ) * I)))‖ ≤
        |a₁ - a₂| * ((29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) := by
    intro y _
    set z : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
    have hz_ne1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz_ne0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz_Z : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [z]; linarith)
    have hld : ‖deriv xiZeta z / xiZeta z‖ ≤
        29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|) := by
      rw [xiZeta_logDeriv_eq_right (by simp [z]; linarith) hz_ne1 hz_Z]
      have h1 : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr hz_ne0)]
        exact (show (1 : ℝ) ≤ z.re by simp [z]; linarith).trans (Complex.re_le_norm z)
      have h2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 2 := by
        have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
        rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hne)]
        have : (2 : ℝ) ≤ ‖z - 1‖ := (show (2 : ℝ) ≤ (z - 1).re by simp [z]; linarith).trans (Complex.re_le_norm _)
        linarith
      have h3 := norm_logDeriv_zeta_three_halves_le (s := z) (by simp [z]; linarith)
      have h4 := norm_logDeriv_Gammaℝ_le_log (s := z) (by simp [z]; linarith)
      have hnz : 2 + ‖z‖ ≤ (2 + σ₁) * (2 + R + |y|) := by
        have hn := norm_add_le (σ₁ : ℂ) ((y : ℂ) * I)
        have h' : ‖z‖ ≤ σ₁ + |y| := by simpa [z, Complex.norm_real, abs_of_pos (by linarith : 0 < σ₁)] using hn
        nlinarith [abs_nonneg y]
      have hlog := Real.log_le_log (by positivity) hnz
      rw [Real.log_mul (by positivity) (by positivity)] at hlog
      have ht1 := norm_add_le (1 / z + 1 / (z - 1) + deriv Complex.Gammaℝ z / z.Gammaℝ) (deriv riemannZeta z / riemannZeta z)
      have ht2 := norm_add_le (1 / z + 1 / (z - 1)) (deriv Complex.Gammaℝ z / z.Gammaℝ)
      have ht3 := norm_add_le ((1 : ℂ) / z) ((1 : ℂ) / (z - 1))
      linarith
    have hK_bd : ‖1 / (z - ((b₁ : ℂ) + (t : ℂ) * I)) - 1 / (z - ((b₂ : ℂ) + (t : ℂ) * I))‖ ≤
        |a₁ - a₂| / (R ^ 2 + (y - t) ^ 2) := by
      have hd1 : z - ((b₁ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have hd2 : z - ((b₂ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have heq : 1 / (z - ((b₁ : ℂ) + (t : ℂ) * I)) - 1 / (z - ((b₂ : ℂ) + (t : ℂ) * I)) =
          (((b₁ - b₂ : ℝ) : ℂ)) / ((z - ((b₁ : ℂ) + (t : ℂ) * I)) * (z - ((b₂ : ℂ) + (t : ℂ) * I))) := by
        field_simp [hd1, hd2]; push_cast; ring
      rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hdiff_eq]
      have hn1 : R ^ 2 + (y - t) ^ 2 ≤ ‖z - ((b₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; nlinarith
      have hn2 : R ^ 2 + (y - t) ^ 2 ≤ ‖z - ((b₂ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; nlinarith
      have hprod : R ^ 2 + (y - t) ^ 2 ≤ ‖z - ((b₁ : ℂ) + (t : ℂ) * I)‖ * ‖z - ((b₂ : ℂ) + (t : ℂ) * I)‖ :=
        le_of_sq_le_sq (by rw [mul_pow]; nlinarith [sq_nonneg (y - t)]) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    rw [norm_mul, norm_neg]
    calc ‖deriv xiZeta z / xiZeta z‖ * ‖1 / (z - ((b₁ : ℂ) + (t : ℂ) * I)) - 1 / (z - ((b₂ : ℂ) + (t : ℂ) * I))‖
        ≤ (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) *
            (|a₁ - a₂| / (R ^ 2 + (y - t) ^ 2)) :=
          mul_le_mul hld hK_bd (norm_nonneg _) (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + σ₁ by linarith)
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + R + |y| by linarith [abs_nonneg y])
            linarith)
      _ = _ := by ring
  have hclog_R : Continuous (fun y : ℝ => Real.log (2 + R + |y|)) :=
    Continuous.log (f := fun y : ℝ => 2 + R + |y|) (continuous_const.add continuous_abs)
      fun y => ne_of_gt (by linarith [abs_nonneg y])
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hc_maj : Continuous (fun y : ℝ =>
      |a₁ - a₂| * ((29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul hclog_R)).div hcont_den hden_ne)
  have hint_bd : ‖∫ y : ℝ in -T'..T',
        (-(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₁ : ℂ) + (t : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      ∫ y : ℝ in -T'..T',
        |a₁ - a₂| * ((29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun y hy => hpt y ⟨hy.1.le, hy.2⟩)
      (hc_maj.intervalIntegrable (-T') T')
  rw [intervalIntegral.integral_const_mul] at hint_bd
  have hlog_int := integral_log_div_sq_le_aux
    (A := 29 + (5 / 2 : ℝ) * Real.log (2 + σ₁)) (B := 5 / 2)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + σ₁ by linarith); linarith)
    (by norm_num) hR2 t hT'_gt
  have hmul := mul_le_mul_of_nonneg_left
    (hint_bd.trans (mul_le_mul_of_nonneg_left hlog_int (abs_nonneg _))) (by positivity : 0 ≤ 1 / (2 * Real.pi))
  exact hmul.trans_eq (by ring)

private lemma tendsto_two_pole_zeta_vert_zero (a₁ a₂ t A0 : ℝ) (hA0_ge2 : 2 ≤ A0) :
    Filter.Tendsto
      (fun n : ℕ => 2 * (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + A0 + 2)) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))) atTop (𝓝 0) := by
  have hlog4 : ∀ x : ℝ, 0 < x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow hx] at h1; linarith
  have hdom : Filter.Tendsto (fun n : ℕ =>
      (|a₁ - a₂| / Real.pi) * (Real.pi + 32) * (34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) *
        (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) atTop (𝓝 0) :=
      h1.congr fun n => by rw [Real.rpow_neg (by positivity), one_div]
    simpa using h2.const_mul _
  refine squeeze_zero (fun n => by
    have hlog1 : 0 ≤ Real.log (2 + ((n : ℝ) + A0 + 2)) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (2 + ((n : ℝ) + 2) + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hlog3 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity) (fun n => ?_) hdom
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have h1 : Real.log (2 + ((n : ℝ) + A0 + 2)) ≤ 4 * (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    refine (hlog4 _ (by linarith)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by linarith [abs_nonneg t]) hn2_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
      (by nlinarith [abs_nonneg t]) (by norm_num)) (by norm_num)
  have h2 : Real.log (2 + ((n : ℝ) + 2) + |t|) ≤ 4 * (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    refine (hlog4 _ (by linarith [abs_nonneg t])).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by linarith [abs_nonneg t]) hn2_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [abs_nonneg t])
      (by nlinarith [abs_nonneg t]) (by norm_num)) (by norm_num)
  have h3 : Real.log ((n : ℝ) + 2) ≤ 4 * (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    refine (hlog4 _ hn2_pos).trans ?_
    have hge1 : (1 : ℝ) ≤ (1 + |t| + A0) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    nlinarith [Real.rpow_nonneg hn2_pos.le (1 / 4 : ℝ)]
  have hn_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hbr : 29 + (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + A0 + 2)) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
      (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) ≤
      (34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by linarith
  have hpow_div : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    rw [div_eq_iff hn2_pos.ne', one_div_mul_eq_div, eq_div_iff (by positivity)]
    rw [← Real.rpow_add hn2_pos]; norm_num
  calc 2 * (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / ((n : ℝ) + 2)) * _
      ≤ (|a₁ - a₂| / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
          ((34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) := by
        have heq : 2 * (|a₁ - a₂| / (2 * Real.pi)) = |a₁ - a₂| / Real.pi := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (|a₁ - a₂| / Real.pi) * (Real.pi + 32) * (34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) *
          (((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2)) := by ring
    _ = _ := by rw [hpow_div]

private lemma tendsto_two_pole_zeta_hor_zero (a₁ a₂ t σ₁ : ℝ) (hσ1_ge3 : 3 ≤ σ₁) :
    Filter.Tendsto (fun M : ℕ =>
      (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
        (|a₁ - a₂| / (((M : ℝ) - |t|) ^ 2))) atTop (𝓝 0) := by
  have h2σ1_pos : 0 < 2 * σ₁ - 1 := by linarith
  have hlog4 : ∀ x : ℝ, 0 < x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow hx] at h1; linarith
  set C : ℝ := (1 / Real.pi) * (2 * σ₁ - 1) * 12050 * |a₁ - a₂| *
    (120 + Real.log (4 + σ₁)) ^ 2 * 4
  have hdom : Filter.Tendsto (fun M : ℕ => C / ((M : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop
    simpa [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv] using h1.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * Nat.ceil (|t|) + 4))] with M hM
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left _ _).trans hM
  have hMt : 2 * |t| + 4 ≤ (M : ℝ) := by
    have h1 : 2 * Nat.ceil (|t|) + 4 ≤ M := (le_max_right _ _).trans hM
    have h2 : |t| ≤ (Nat.ceil (|t|) : ℝ) := Nat.le_ceil _
    have h3 : (2 * Nat.ceil (|t|) + 4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hM_sub : (M : ℝ) / 2 ≤ (M : ℝ) - |t| := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_sub_pos : 0 < (M : ℝ) - |t| := by linarith
  have hsq_inv : 1 / ((M : ℝ) - |t|) ^ 2 ≤ 4 / (M : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlogM : Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁) ≤
      (120 + Real.log (4 + σ₁)) * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (680 * ((M : ℝ) + 3)) ≤ 4 * (680 * ((M : ℝ) + 3)) ^ (1 / 4 : ℝ) :=
      hlog4 _ (by positivity)
    have h680 : 680 * ((M : ℝ) + 3) ≤ 2560 * (M : ℝ) := by linarith
    have h2560 : (2560 * (M : ℝ)) ^ (1 / 4 : ℝ) ≤ 30 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le]
      have h30 : (2560 : ℝ) ^ (1 / 4 : ℝ) ≤ 30 := by
        have hpow : (2560 : ℝ) ≤ (30 : ℝ) ^ (4 : ℕ) := by norm_num
        have h := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h
        exact h
      nlinarith [Real.rpow_nonneg hM_pos.le (1 / 4 : ℝ)]
    have hM14 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog4_nn : 0 ≤ Real.log (4 + σ₁) := Real.log_nonneg (by linarith)
    have h2 := Real.rpow_le_rpow (by positivity) h680 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hsq_log : (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 ≤
      (120 + Real.log (4 + σ₁)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁) := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
    have h := pow_le_pow_left₀ hnn hlogM 2
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at h
    exact h
  have hdiv_pow : (M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2 = 1 / (M : ℝ) ^ (3 / 2 : ℝ) := by
    rw [div_eq_iff (by positivity), one_div_mul_eq_div, eq_div_iff (by positivity)]
    rw [show (M : ℝ) ^ 2 = (M : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hM_pos]
    congr 1; norm_num
  have h1 := mul_le_mul_of_nonneg_right hsq_log (show 0 ≤ |a₁ - a₂| / ((M : ℝ) - |t|) ^ 2 by positivity)
  have h2 : |a₁ - a₂| / ((M : ℝ) - |t|) ^ 2 ≤ |a₁ - a₂| * (4 / (M : ℝ) ^ 2) := by
    rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hsq_inv (abs_nonneg _)
  have h3 : (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 *
      (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) ≤
      ((120 + Real.log (4 + σ₁)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) * (|a₁ - a₂| * (4 / (M : ℝ) ^ 2)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
        (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2)
      = (1 / Real.pi) * (2 * σ₁ - 1) * 12050 *
          ((Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2)) := by ring
    _ ≤ (1 / Real.pi) * (2 * σ₁ - 1) * 12050 *
          (((120 + Real.log (4 + σ₁)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) * (|a₁ - a₂| * (4 / (M : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * ((M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2) := by dsimp [C]; ring
    _ = C / (M : ℝ) ^ (3 / 2 : ℝ) := by rw [hdiv_pow]; ring

private lemma two_pole_zeta_horiz_edge_bound
    {σ₁ T' t a₁ a₂ ε : ℝ} {M : ℕ}
    (hσ1_ge3 : 3 ≤ σ₁) (hT'_pos : 0 < T') (hT1 : (M : ℝ) ≤ T') (hM_gt_t : |t| + 2 < (M : ℝ))
    (hhor : ∀ xr yr : ℝ, 1 - σ₁ ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      xiZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
      ‖deriv xiZeta ((xr : ℂ) + (yr : ℂ) * I) / xiZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2)
    (hhor_eps : (1 / Real.pi) * (2 * σ₁ - 1) *
        (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
        (|a₁ - a₂| / (((M : ℝ) - |t|) ^ 2)) ≤ ε / 2) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁,
          -(deriv xiZeta ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) / xiZeta ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
            (1 / (((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
             1 / (((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))) -
       (∫ xr : ℝ in (1 - σ₁)..σ₁,
          -(deriv xiZeta ((xr : ℂ) + (T' : ℂ) * I) / xiZeta ((xr : ℂ) + (T' : ℂ) * I)) *
            (1 / (((xr : ℂ) + (T' : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
             1 / (((xr : ℂ) + (T' : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))))‖ ≤ ε / 2 := by
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  let G : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁) - 1 / (w - s₂))
  change ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ ε / 2
  have hnorm_fac : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsingle : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
          (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg]; exact abs_of_pos hT'_pos
    have hdiff_y : (M : ℝ) - |t| ≤ |yr - t| := by
      have h1 : |yr| - |t| ≤ |yr - t| := abs_sub_abs_le_abs_sub yr t
      linarith
    have hdiff_pos : 0 < (M : ℝ) - |t| := by linarith
    have hpt : ∀ xr ∈ Set.uIoc (1 - σ₁) σ₁,
        ‖G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
            (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) := by
      intro xr hxr
      rw [Set.uIoc_of_le (by linarith)] at hxr
      have hbd := (hhor xr yr hxr.1.le hxr.2 hyr).2
      set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hd1 : z - s₁ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [z, s₁] at this; rw [this] at hdiff_y; simp at hdiff_y; linarith
      have hd2 : z - s₂ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [z, s₂] at this; rw [this] at hdiff_y; simp at hdiff_y; linarith
      have hK : ‖1 / (z - s₁) - 1 / (z - s₂)‖ ≤ |a₁ - a₂| / ((M : ℝ) - |t|) ^ 2 := by
        have heq : 1 / (z - s₁) - 1 / (z - s₂) = (s₁ - s₂) / ((z - s₁) * (z - s₂)) := by
          field_simp [hd1, hd2]; ring
        rw [heq, norm_div, norm_mul]
        have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
          have : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        have hn1 : (M : ℝ) - |t| ≤ ‖z - s₁‖ := hdiff_y.trans (by
          simpa [z, s₁] using Complex.abs_im_le_norm (z - s₁))
        have hn2 : (M : ℝ) - |t| ≤ ‖z - s₂‖ := hdiff_y.trans (by
          simpa [z, s₂] using Complex.abs_im_le_norm (z - s₂))
        rw [hnum]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by nlinarith [norm_nonneg (z - s₁), norm_nonneg (z - s₂)])
      dsimp [G]; rw [norm_mul, norm_neg]
      exact mul_le_mul hbd hK (norm_nonneg _) (by positivity)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |σ₁ - (1 - σ₁)| = 2 * σ₁ - 1 by rw [abs_of_pos (by linarith)]; ring] at h
    exact h.trans_eq (by ring)
  rw [norm_mul, hnorm_fac]
  have htri := norm_sub_le
    (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))
  have h1 := hsingle (-T') (Or.inr rfl)
  have h2 := hsingle T' (Or.inl rfl)
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((2 * σ₁ - 1) *
          (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
            (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
          (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) := by ring
    _ ≤ ε / 2 := hhor_eps

theorem two_pole_residue_limit_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {a₁ a₂ : ℝ} (ha1 : a₁ ≠ 1 / 2) (ha2 : a₂ ≠ 1 / 2) (ha12 : a₁ ≠ a₂) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S_zeros : Finset ℂ, S ⊆ S_zeros ∧
      (∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) ∧
      ‖(deriv xiZeta ((a₁ : ℂ) + (t : ℂ) * I) / xiZeta ((a₁ : ℂ) + (t : ℂ) * I)) -
       (deriv xiZeta ((a₂ : ℂ) + (t : ℂ) * I) / xiZeta ((a₂ : ℂ) + (t : ℂ) * I)) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
         (1 / (((a₁ : ℂ) + (t : ℂ) * I) - ρ) - 1 / (((a₂ : ℂ) + (t : ℂ) * I) - ρ))‖ ≤ ε := by
  classical
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hs12_ne : s₁ ≠ s₂ := fun h => ha12 (by have := congrArg Complex.re h; simp [s₁, s₂] at this; exact this)
  have hs1_ne0 : xiZeta s₁ ≠ 0 := fun h0 => ha1 (by
    have := ((xiZeta_eq_zero_iff_crit hRH s₁).mp h0).1; simpa [s₁] using this)
  have hs2_ne0 : xiZeta s₂ ≠ 0 := fun h0 => ha2 (by
    have := ((xiZeta_eq_zero_iff_crit hRH s₂).mp h0).1; simpa [s₂] using this)
  set A0 : ℝ := max (|a₁|) (|a₂|) + 2
  have hA0_ge2 : 2 ≤ A0 := by dsimp [A0]; linarith [abs_nonneg a₁, le_max_left (|a₁|) (|a₂|)]
  have hA0_a1 : |a₁| ≤ A0 - 2 := by dsimp [A0]; linarith [le_max_left (|a₁|) (|a₂|)]
  have hA0_a2 : |a₂| ≤ A0 - 2 := by dsimp [A0]; linarith [le_max_right (|a₁|) (|a₂|)]
  have hS_im_bd : ∃ B_S : ℕ, ∀ ρ ∈ S, |ρ.im| < (B_S : ℝ) := by
    by_cases hSne : S.Nonempty
    · refine ⟨Nat.floor (S.sup' hSne fun ρ => |ρ.im|) + 1, fun ρ hρ => ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact (Finset.le_sup' (fun ρ : ℂ => |ρ.im|) hρ).trans_lt (Nat.lt_floor_add_one _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne; exact ⟨0, by simp⟩
  obtain ⟨B_S, hB_S⟩ := hS_im_bd

  have hvert_lim := tendsto_two_pole_zeta_vert_zero a₁ a₂ t A0 hA0_ge2
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hvert_lim) (ε / 2) (by linarith)
  have hn₀_le : 2 * (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / ((n₀ : ℝ) + 2)) *
      (29 + (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + A0 + 2)) +
        (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + 2) + |t|) +
        (5 / 2 : ℝ) * (2 + Real.log ((n₀ : ℝ) + 2))) ≤ ε / 2 := by
    have h := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h.le
    · have hlog1 : 0 ≤ Real.log (2 + ((n₀ : ℝ) + A0 + 2)) := Real.log_nonneg (by linarith)
      have hlog2 : 0 ≤ Real.log (2 + ((n₀ : ℝ) + 2) + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hlog3 : 0 ≤ Real.log ((n₀ : ℝ) + 2) := Real.log_nonneg (by linarith)
      positivity
  set R : ℝ := (n₀ : ℝ) + 2
  set σ₁ : ℝ := R + A0
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hσ1_ge3 : 3 ≤ σ₁ := by dsimp [σ₁]; linarith
  have hR_a1 : R ≤ σ₁ - a₁ := by
    have := le_abs_self a₁; dsimp [σ₁]; linarith
  have hR_a2 : R ≤ σ₁ - a₂ := by
    have := le_abs_self a₂; dsimp [σ₁]; linarith
  have hL_a1 : R ≤ σ₁ + a₁ - 1 := by
    have := neg_le_abs a₁; dsimp [σ₁]; linarith
  have hL_a2 : R ≤ σ₁ + a₂ - 1 := by
    have := neg_le_abs a₂; dsimp [σ₁]; linarith

  have h2σ1_pos : 0 < 2 * σ₁ - 1 := by linarith
  have hhor_lim := tendsto_two_pole_zeta_hor_zero a₁ a₂ t σ₁ hσ1_ge3
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hhor_lim) (ε / 2) (by linarith)
  set M : ℕ := max (max M₀ (max 2 B_S)) (Nat.ceil (|t|) + 3)
  have hM_ge2 : 2 ≤ M := le_trans (le_trans (le_max_left 2 B_S) (le_max_right M₀ _)) (le_max_left _ _)
  have hM_geM0 : M₀ ≤ M := le_trans (le_max_left M₀ _) (le_max_left _ _)
  have hM_geBS : B_S ≤ M := le_trans (le_trans (le_max_right 2 B_S) (le_max_right M₀ _)) (le_max_left _ _)
  have hM_gt_t : |t| + 2 < (M : ℝ) := by
    have h1 : Nat.ceil (|t|) + 3 ≤ M := le_max_right _ _
    have h2 : |t| ≤ (Nat.ceil (|t|) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (|t|) + 3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hhor_eps : (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
      (|a₁ - a₂| / (((M : ℝ) - |t|) ^ 2)) ≤ ε / 2 := by
    have h := hM₀ M hM_geM0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  obtain ⟨T', hT1, hT2, hhor⟩ := xiZeta_horizontal_bound hRH hσ1_ge3 hM_ge2
  have hT'_pos : 0 < T' := by linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge2]
  have hT'_gt_t : |t| + 2 < T' := lt_of_lt_of_le hM_gt_t hT1

  have hZ_strip : ∀ n : ℤ, ∃ Z : Finset ℂ, ∀ ρ : ℂ,
      ρ ∈ Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4) →
      xiZeta ρ = 0 → ρ ∈ Z := by
    intro n
    have hcomp : IsCompact (Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4)) :=
      isCompact_closedBall _ _
    have hfin : ({ρ : ℂ | xiZeta ρ = 0} ∩
        Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4)).Finite := by
      refine IsCompact.finite (hcomp.of_isClosed_subset
        ((isClosed_eq differentiable_xiZeta.continuous continuous_const).inter Metric.isClosed_closedBall)
        Set.inter_subset_right) ?_
      rw [isDiscrete_iff_discreteTopology]

      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨ρ, hρ_zero, hρ_ball⟩
      have han : AnalyticOnNhd ℂ xiZeta Set.univ :=
        differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ
      have hne0 : ¬ ∀ᶠ w in 𝓝 ρ, xiZeta w = 0 := by
        intro hev
        have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ ρ) hev (Set.mem_univ 0)
        simp [xiZeta] at h0
      rcases (han ρ (Set.mem_univ ρ)).eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
      · exact absurd hev0 hne0
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevne
        obtain ⟨r, hr, hball⟩ := hevne
        rw [isOpen_induced_iff]
        refine ⟨Metric.ball ρ r, Metric.isOpen_ball, ?_⟩
        ext ⟨w, hw0, hwb⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball]
        constructor
        · intro hdist
          by_contra hne
          have hne_val : w ≠ ρ := fun h => hne (Subtype.ext h)
          exact hball hdist hne_val hw0
        · intro heq
          have hw_eq : w = ρ := congrArg Subtype.val heq
          subst hw_eq
          simpa using hr
    exact ⟨hfin.toFinset, fun ρ hball h0 => hfin.mem_toFinset.mpr ⟨h0, hball⟩⟩
  let Z_strip : ℤ → Finset ℂ := fun n => Classical.choose (hZ_strip n)
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4) →
      xiZeta ρ = 0 → ρ ∈ Z_strip n := fun n => Classical.choose_spec (hZ_strip n)
  let bigBox := (Finset.Icc (-(M : ℤ) - 2) ((M : ℤ) + 2)).biUnion Z_strip
  let S_zeros := bigBox.filter (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧ xiZeta ρ = 0 := by
    intro ρ
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      refine ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1,
        (xiZeta_eq_zero_iff_crit hRH ρ).mpr ⟨h.1, h.2.2.2⟩⟩
    · rintro ⟨_, _, him1, him2, hxi0⟩
      obtain ⟨hre, hz⟩ := (xiZeta_eq_zero_iff_crit hRH ρ).mp hxi0
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩,
        hre, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im
        have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : -(M : ℝ) - 2 < (Int.floor ρ.im : ℝ) := by linarith
          have h' : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          exact_mod_cast h'.le
        · have : (Int.floor ρ.im : ℝ) < (M : ℝ) + 2 := by linarith
          have h' : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 2 : ℝ) := by push_cast; linarith
          exact_mod_cast h'.le
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hxi0
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hsub : ρ - ((1 / 2 : ℂ) + ((Int.floor ρ.im : ℝ) + 1 / 2 : ℂ) * I) =
            ((ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2) : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [hre]
        rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor <;> linarith
  have hS_sub : S ⊆ S_zeros := fun ρ hρ => by
    obtain ⟨hre, hz⟩ := hS ρ hρ
    have him := hB_S ρ hρ
    have hBS_le : (B_S : ℝ) ≤ T' := le_trans (by exact_mod_cast hM_geBS) hT1
    rw [hS_iff]
    refine ⟨by linarith, by linarith, by linarith [(abs_lt.mp him).1],
      by linarith [(abs_lt.mp him).2], (xiZeta_eq_zero_iff_crit hRH ρ).mpr ⟨hre, hz⟩⟩

  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w) * K w
  let S_all : Finset ℂ := insert s₁ (insert s₂ S_zeros)
  have hs1_notS : s₁ ∉ S_zeros := fun h => ha1 ((hS_crit s₁ h).1 ▸ by simp [s₁])
  have hs2_notS : s₂ ∉ S_zeros := fun h => ha2 ((hS_crit s₂ h).1 ▸ by simp [s₂])
  let res : ℂ → ℂ := fun p =>
    if p = s₁ then -(deriv xiZeta s₁ / xiZeta s₁)
    else if p = s₂ then deriv xiZeta s₂ / xiZeta s₂
    else -((analyticOrderNatAt riemannZeta p : ℂ) * K p)
  have hG_diff : DifferentiableOn ℂ G
      ((Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro w hw
    rcases hw with ⟨hwR, hwS⟩
    have hw_ne1 : w ≠ s₁ := fun h => hwS (by simp [S_all, h])
    have hw_ne2 : w ≠ s₂ := fun h => hwS (by simp [S_all, h])
    have hw_xi : xiZeta w ≠ 0 := by
      intro h0
      rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
      rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rcases eq_or_lt_of_le hx1 with hxeq1 | hxlt1
      · have := ((xiZeta_eq_zero_iff_crit hRH w).mp h0).1; linarith
      · rcases eq_or_lt_of_le hx2 with hxeq2 | hxlt2
        · have := ((xiZeta_eq_zero_iff_crit hRH w).mp h0).1; linarith
        · rcases eq_or_lt_of_le hy1 with hyeq | hylt1
          · have h' := (hhor w.re (-T') hxlt1.le hxlt2.le (Or.inr rfl)).1
            have hw_eq : ((w.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = w := by
              apply Complex.ext <;> simp [← hyeq]
            exact h' (hw_eq.symm ▸ h0)
          · rcases eq_or_lt_of_le hy2 with hyeq | hylt2
            · have h' := (hhor w.re T' hxlt1.le hxlt2.le (Or.inl rfl)).1
              have hw_eq : ((w.re : ℂ) + (T' : ℂ) * I) = w := by
                apply Complex.ext <;> simp [hyeq]
              exact h' (hw_eq.symm ▸ h0)
            · exact hwS (by
                simp only [S_all, Finset.mem_coe, Finset.mem_insert]
                exact Or.inr (Or.inr ((hS_iff w).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, h0⟩)))
    have han : AnalyticAt ℂ xiZeta w :=
      differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ w (Set.mem_univ w)
    have hdK : DifferentiableAt ℂ K w :=
      ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const s₁) (sub_ne_zero.mpr hw_ne1)).sub
      ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const s₂) (sub_ne_zero.mpr hw_ne2))
    exact (((han.deriv.differentiableAt.fun_div han.differentiableAt hw_xi).fun_neg).fun_mul hdK).differentiableWithinAt
  have han_xi : AnalyticOnNhd ℂ xiZeta Set.univ :=
    differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, G w = res p / (w - p) + g w := by
    intro p hp
    simp only [S_all, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hpS
    · simp only [res, ↓reduceIte]
      let F : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w)
      have hF : AnalyticAt ℂ F s₁ :=
        ((han_xi s₁ (Set.mem_univ _)).deriv.div (han_xi s₁ (Set.mem_univ _)) hs1_ne0).neg
      have h2 : AnalyticAt ℂ (fun w => -(1 / (w - s₂))) s₁ := (analyticAt_one_div_sub s₂ s₁ hs12_ne).neg
      refine ⟨fun w => dslope F s₁ w + F w * (-(1 / (w - s₂))),
        (hF.dslope s₁).add (hF.mul h2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₁ ≠ 0 := sub_ne_zero.mpr hw
      have hds := sub_smul_dslope F s₁ w
      rw [smul_eq_mul] at hds
      have hFw : F w = F s₁ + (w - s₁) * dslope F s₁ w := by linear_combination -hds
      have h1 : F w / (w - s₁) = F s₁ / (w - s₁) + dslope F s₁ w := by
        rw [hFw]; field_simp [hne]
      dsimp only [G, K, F] at h1 ⊢
      calc -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁) - 1 / (w - s₂))
          = -(deriv xiZeta w / xiZeta w) / (w - s₁) + -(deriv xiZeta w / xiZeta w) * -(1 / (w - s₂)) := by ring
        _ = _ := by rw [h1]; ring
    · simp only [res, hs12_ne.symm, ↓reduceIte]
      let F : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w)
      have hF : AnalyticAt ℂ F s₂ :=
        ((han_xi s₂ (Set.mem_univ _)).deriv.div (han_xi s₂ (Set.mem_univ _)) hs2_ne0).neg
      have h1 : AnalyticAt ℂ (fun w => 1 / (w - s₁)) s₂ := analyticAt_one_div_sub s₁ s₂ hs12_ne.symm
      refine ⟨fun w => -dslope F s₂ w + F w * (1 / (w - s₁)),
        (hF.dslope s₂).neg.add (hF.mul h1), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₂ ≠ 0 := sub_ne_zero.mpr hw
      have hds := sub_smul_dslope F s₂ w
      rw [smul_eq_mul] at hds
      have hFw : F w = F s₂ + (w - s₂) * dslope F s₂ w := by linear_combination -hds
      have h2 : -(F w / (w - s₂)) = (-F s₂) / (w - s₂) + -dslope F s₂ w := by
        rw [hFw]; field_simp [hne]; ring
      dsimp only [G, K, F] at h2 ⊢
      calc -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁) - 1 / (w - s₂))
          = -(-(deriv xiZeta w / xiZeta w) / (w - s₂)) + -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁)) := by ring
        _ = _ := by rw [h2]; ring
    · have hp1 : p ≠ s₁ := fun h => hs1_notS (h ▸ hpS)
      have hp2 : p ≠ s₂ := fun h => hs2_notS (h ▸ hpS)
      simp only [res, hp1, hp2, ↓reduceIte]
      have hp_re : 0 < p.re := by linarith [(hS_crit p hpS).1]
      have hp_ne1 : p ≠ 1 := fun h => by have := (hS_crit p hpS).1; rw [h] at this; norm_num at this
      obtain ⟨gX, hgX, hldX⟩ := xiZeta_zero_logDeriv_pole hp_re hp_ne1
      have hanK : AnalyticAt ℂ K p := (analyticAt_one_div_sub s₁ p hp1).sub (analyticAt_one_div_sub s₂ p hp2)
      obtain ⟨g_p, hg_p, hev_p⟩ := neg_mul_eq_residue_div_add_analytic hgX hanK hldX
      refine ⟨g_p, hg_p, ?_⟩
      filter_upwards [hev_p] with w hw
      simpa only [G, neg_mul] using hw
  have hres_eq := residue_rectangle_simple_poles G (1 - σ₁) σ₁ (-T') T' S_all res
    (by linarith) (by linarith)
    (fun p hp => by
      simp only [S_all, Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hpS
      · refine ⟨by simp [s₁]; linarith, by simp [s₁]; linarith,
          by simp [s₁]; linarith [(abs_lt.mp (by linarith : |t| < T')).1],
          by simp [s₁]; linarith [(abs_lt.mp (by linarith : |t| < T')).2]⟩
      · refine ⟨by simp [s₂]; linarith, by simp [s₂]; linarith,
          by simp [s₂]; linarith [(abs_lt.mp (by linarith : |t| < T')).1],
          by simp [s₂]; linarith [(abs_lt.mp (by linarith : |t| < T')).2]⟩
      · rcases (hS_iff p).mp hpS with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hG_diff hpoles
  have hres_sum : ∑ p ∈ S_all, res p =
      -(deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂ -
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ))) := by
    have h1 : s₁ ∉ insert s₂ S_zeros := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hs12_ne, hs1_notS⟩
    rw [Finset.sum_insert h1, Finset.sum_insert hs2_notS]
    simp only [res, ↓reduceIte, hs12_ne.symm]
    have hsumZ : ∑ ρ ∈ S_zeros,
        (if ρ = s₁ then -(deriv xiZeta s₁ / xiZeta s₁)
         else if ρ = s₂ then deriv xiZeta s₂ / xiZeta s₂
         else -((analyticOrderNatAt riemannZeta ρ : ℂ) * K ρ)) =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne1 : ρ ≠ s₁ := fun h => hs1_notS (h ▸ hρ)
      have hne2 : ρ ≠ s₂ := fun h => hs2_notS (h ▸ hρ)
      simp only [hne1, hne2, ↓reduceIte, K]
      rw [show ρ - s₁ = -(s₁ - ρ) by ring, show ρ - s₂ = -(s₂ - ρ) by ring, div_neg, div_neg]
      ring
    rw [hsumZ]; ring

  have hshift := contour_vertical_shift_identity (1 - σ₁) σ₁ (-T') T' G (∑ p ∈ S_all, res p) hres_eq

  have hnorm_sum_res : ‖∑ p ∈ S_all, res p‖ ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))‖ +
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))‖ +
      ‖(I / (2 * (Real.pi : ℂ))) * ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ := by
    have heq : ∑ p ∈ S_all, res p =
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))) -
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))) -
        ((I / (2 * (Real.pi : ℂ))) * ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))) := by
      linear_combination -hshift
    rw [heq]
    have h1 := norm_sub_le
      (((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))) -
       ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))))
      ((I / (2 * (Real.pi : ℂ))) * ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))
    have h2 := norm_sub_le
      ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)))
      ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)))
    linarith

  have hR_edge : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) :=
    two_pole_zeta_right_edge_bound hR2 hσ1_ge3 (by linarith) hR_a1 hR_a2 rfl
  have hL_edge : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
    have hchg : ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := -T') (b := T')
        (fun y : ℝ => G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))).symm
    have hpt_flip : ∀ y : ℝ, G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
        -(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I)) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
      intro y
      set w : ℂ := ((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I
      have h1w : 1 - w = (σ₁ : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [w]
      have hw_ne0 : xiZeta w ≠ 0 := fun h0 => by
        have := ((xiZeta_eq_zero_iff_crit hRH w).mp h0).1; simp [w] at this; linarith
      have hfe := xiZeta_neg_logDeriv_eq_one_sub hw_ne0
      rw [h1w] at hfe
      have hK_flip : K w = -(1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
          1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
        dsimp [K]
        have h1 : w - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
          apply Complex.ext <;> simp [w, s₁] <;> ring
        have h2 : w - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
          apply Complex.ext <;> simp [w, s₂] <;> ring
        rw [h1, h2, div_neg, div_neg]; ring
      dsimp [G]; rw [hfe, hK_flip]; ring
    rw [hchg]; simp_rw [hpt_flip]
    have hb := two_pole_zeta_right_edge_bound (σ₁ := σ₁) (R := R) (T' := T') (t := -t)
      (b₁ := 1 - a₁) (b₂ := 1 - a₂) (a₁ := a₁) (a₂ := a₂)
      hR2 hσ1_ge3 (by rw [abs_neg]; linarith) (by linarith) (by linarith)
      (by rw [show (1 - a₁) - (1 - a₂) = -(a₁ - a₂) by ring, abs_neg])
    rwa [abs_neg] at hb

  have hH_edge : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ ε / 2 :=
    two_pole_zeta_horiz_edge_bound hσ1_ge3 hT'_pos hT1 hM_gt_t hhor hhor_eps
  refine ⟨S_zeros, hS_sub, hS_crit, ?_⟩
  have hnorm_eq : ‖(deriv xiZeta s₁ / xiZeta s₁) - (deriv xiZeta s₂ / xiZeta s₂) -
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ =
      ‖∑ p ∈ S_all, res p‖ := by rw [hres_sum, norm_neg]
  have hσ1_eq : (n₀ : ℝ) + A0 + 2 = σ₁ := by dsimp [σ₁, R]; ring
  rw [hσ1_eq] at hn₀_le
  rw [hnorm_eq]
  linarith

theorem hadamard_poisson_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      2 * (deriv xiZeta ((σ : ℂ) + (t : ℂ) * I) / xiZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs1_ne0 : xiZeta s₁ ≠ 0 := fun h0 => by
    have := ((xiZeta_eq_zero_iff_crit hRH s₁).mp h0).1; simp [s₁] at this; linarith
  have hs2_ne0 : xiZeta s₂ ≠ 0 := fun h0 => by
    have := ((xiZeta_eq_zero_iff_crit hRH s₂).mp h0).1; simp [s₂] at this; linarith
  have h1s2 : 1 - s₂ = starRingEnd ℂ s₁ := by apply Complex.ext <;> simp [s₁, s₂]
  have hrhs_eq : (deriv xiZeta s₁ / xiZeta s₁).re - (deriv xiZeta s₂ / xiZeta s₂).re =
      2 * (deriv xiZeta s₁ / xiZeta s₁).re := by
    have hfe := xiZeta_neg_logDeriv_eq_one_sub hs2_ne0
    rw [h1s2, xiZeta_logDeriv_conj hs1_ne0] at hfe
    have hsub : deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂ =
        deriv xiZeta s₁ / xiZeta s₁ + starRingEnd ℂ (deriv xiZeta s₁ / xiZeta s₁) := by
      linear_combination hfe
    have hre := congrArg Complex.re hsub
    simp only [sub_re, add_re, conj_re] at hre
    linarith
  have hK_crit : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 / (s₁ - ρ) - 1 / (s₂ - ρ)).re = 2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    intro ρ hρ
    have h1 : s₁ - ρ = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₁, hρ]
    have h2 : ρ - s₂ = ((σ - 1 / 2 : ℝ) : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₂, hρ]; ring
    have hre_inv : ∀ (a b : ℝ), ((1 : ℂ) / ((a : ℂ) + (b : ℂ) * I)).re = a / (a ^ 2 + b ^ 2) := by
      intro a b; rw [one_div, Complex.inv_re]; simp [Complex.normSq_apply, sq]
    rw [show s₂ - ρ = -(ρ - s₂) by ring, div_neg, sub_neg_eq_add, add_re, h1, h2, hre_inv, hre_inv]
    rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]; ring
  have hα_pos : 0 < σ - 1 / 2 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S_zeros, hS_sub, hS_crit, hbd⟩ := two_pole_residue_limit_zeta hRH
    (a₁ := σ) (a₂ := 1 - σ) (by linarith) (by linarith) (by linarith) t S hS hε
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ => by positivity
  have hre_sum : (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ))).re =
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [show (analyticOrderNatAt riemannZeta ρ : ℂ) =
      ((analyticOrderNatAt riemannZeta ρ : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, hK_crit ρ (hS_crit ρ hρ).1]
  have hneg_re : (-(deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂ -
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))).re ≤ ε :=
    (Complex.re_le_norm _).trans (by rwa [norm_neg])
  simp only [neg_re, sub_re] at hneg_re
  rw [hrhs_eq, hre_sum] at hneg_re
  linarith

theorem hadamard_poisson_zeta_real (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.im ^ 2)) ≤
      2 * (1 / σ + 1 / (σ - 1)) - Real.log Real.pi + (Complex.digamma ((σ : ℂ) / 2)).re +
        2 * (deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have h := hadamard_poisson_zeta hRH hσ 0 S hS
  simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at h
  have hs1 : (σ : ℂ) ≠ 1 := fun h1 => by have := congrArg Complex.re h1; simp at this; linarith
  have hsZ : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  rw [xiZeta_logDeriv_eq_right (by simp; linarith) hs1 hsZ] at h
  have hG : deriv Complex.Gammaℝ (σ : ℂ) / (σ : ℂ).Gammaℝ =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((σ : ℂ) / 2) := by
    have h1 := logDeriv_gammaFactor_eq (1 : DirichletCharacter ℂ 1) (s := (σ : ℂ)) (by simp; linarith)
    have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
      ext w; simp [DirichletCharacter.gammaFactor]
    rw [hgf] at h1
    simpa using h1
  rw [hG] at h
  have hre1 : ((1 : ℂ) / (σ : ℂ)).re = 1 / σ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : ((1 : ℂ) / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  have hreG : (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((σ : ℂ) / 2)).re =
      -Real.log Real.pi / 2 + (1 / 2 : ℝ) * (Complex.digamma ((σ : ℂ) / 2)).re := by
    rw [add_re, div_ofNat_re, neg_re, ofReal_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [add_re, hre1, hre2, hreG] at h
  linarith

theorem norm_logDeriv_zeta_quarter_sharp (hRH : CitedPremises.RiemannZetaZerosOnLine) (t : ℝ) :
    ‖deriv riemannZeta ((1 / 4 : ℂ) + (t : ℂ) * I) / riemannZeta ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      250 + 23 * Real.log (5 + |t|) := by
  set s₁ : ℂ := ((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I
  set s₃ : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs1_eq : (1 / 4 : ℂ) + (t : ℂ) * I = s₁ := by dsimp [s₁]; push_cast; rfl
  rw [hs1_eq]
  have hs1_ne1 : s₁ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₁] at this
  have hs2_ne1 : s₂ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₂] at this
  have hs3_ne1 : s₃ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₃] at this; norm_num at this
  have hs1_Z_ne : riemannZeta s₁ ≠ 0 := fun h0 => by
    have hntriv : ¬∃ n : ℕ, s₁ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp [s₁] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have := hRH s₁ h0 hntriv hs1_ne1
    simp [s₁] at this
  have hs2_Z_ne : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₂])
  have hs3_Z_ne : riemannZeta s₃ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₃]; norm_num)
  have hdiff_le : ‖deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂‖ ≤
      7 * (deriv xiZeta s₃ / xiZeta s₃).re := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨S_zeros, _, hS_crit, hbd⟩ := two_pole_residue_limit_zeta hRH
      (a₁ := 1 / 4) (a₂ := 2) (by norm_num) (by norm_num) (by norm_num) t ∅ (by simp) hε
    have hkern : ∀ ρ ∈ S_zeros,
        ‖1 / (s₁ - ρ) - 1 / (s₂ - ρ)‖ ≤
          (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
      intro ρ hρ
      have hre := (hS_crit ρ hρ).1
      have hd1 : s₁ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₁, hre] at this; norm_num at this
      have hd2 : s₂ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₂, hre] at this; norm_num at this
      have heq : 1 / (s₁ - ρ) - 1 / (s₂ - ρ) = (s₂ - s₁) / ((s₁ - ρ) * (s₂ - ρ)) := by
        field_simp [hd1, hd2]; ring
      rw [heq, norm_div, norm_mul]
      have hnum : ‖s₂ - s₁‖ = 7 / 4 := by
        have h : s₂ - s₁ = ((7 / 4 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [s₁, s₂]; norm_num
          · simp [s₁, s₂]
        rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hnum]
      set u : ℝ := (t - ρ.im) ^ 2
      have hn1 : ‖s₁ - ρ‖ ^ 2 = 1 / 16 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₁, hre, u]; ring
      have hn2 : ‖s₂ - ρ‖ ^ 2 = 9 / 4 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₂, hre, u]; ring
      have hprod : (1 + u) / 4 ≤ ‖s₁ - ρ‖ * ‖s₂ - ρ‖ :=
        le_of_sq_le_sq (by rw [mul_pow, hn1, hn2]; nlinarith [sq_nonneg (t - ρ.im)])
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsimp : (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + u)) =
          (7 / 4 : ℝ) / ((1 + u) / 4) := by
        have h1 : (3 / 2 - 1 / 2 : ℝ) = 1 := by norm_num
        rw [h1, one_pow]
        have hu1 : (1 : ℝ) + u ≠ 0 := by positivity
        field_simp [hu1]
      rw [hsimp]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
    have hsum_bd : ‖∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ ≤ 7 * (deriv xiZeta s₃ / xiZeta s₃).re := by
      calc _ ≤ ∑ ρ ∈ S_zeros, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
              ((7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hkern ρ hρ) (Nat.cast_nonneg _)
        _ = (7 / 2 : ℝ) * ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
              (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (7 / 2 : ℝ) * (2 * (deriv xiZeta s₃ / xiZeta s₃).re) :=
            mul_le_mul_of_nonneg_left (hadamard_poisson_zeta hRH (by norm_num) t S_zeros hS_crit) (by norm_num)
        _ = 7 * (deriv xiZeta s₃ / xiZeta s₃).re := by ring
    have htri := norm_add_le
      ((deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) -
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
    rw [sub_add_cancel] at htri; linarith
  have hsplit1 : deriv riemannZeta s₁ / riemannZeta s₁ =
      (deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) +
      deriv xiZeta s₂ / xiZeta s₂ -
      (1 / s₁ + 1 / (s₁ - 1) + deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ) := by
    have h := xiZeta_logDeriv_eq_right (by simp [s₁]) hs1_ne1 hs1_Z_ne
    linear_combination -h
  have hX2 : ‖deriv xiZeta s₂ / xiZeta s₂‖ ≤ 28 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    rw [xiZeta_logDeriv_eq_right (by simp [s₂]) hs2_ne1 hs2_Z_ne]
    have h1 : ‖(1 : ℂ) / s₂‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp [s₂] at this))]
      exact (show (1 : ℝ) ≤ s₂.re by simp [s₂]).trans (Complex.re_le_norm s₂)
    have h2 : ‖(1 : ℂ) / (s₂ - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs2_ne1))]
      exact (show (1 : ℝ) ≤ (s₂ - 1).re by simp [s₂]; norm_num).trans (Complex.re_le_norm _)
    have h3 := norm_logDeriv_zeta_three_halves_le (s := s₂) (by simp [s₂]; norm_num)
    have h4 := norm_logDeriv_Gammaℝ_le_log (s := s₂) (by simp [s₂]; norm_num)
    have hns : 2 + ‖s₂‖ ≤ 5 + |t| := by
      have := norm_add_le ((2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₂‖ ≤ 2 + |t| := by simpa [s₂, Complex.norm_real] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have ht1 := norm_add_le (1 / s₂ + 1 / (s₂ - 1) + deriv Complex.Gammaℝ s₂ / s₂.Gammaℝ) (deriv riemannZeta s₂ / riemannZeta s₂)
    have ht2 := norm_add_le (1 / s₂ + 1 / (s₂ - 1)) (deriv Complex.Gammaℝ s₂ / s₂.Gammaℝ)
    have ht3 := norm_add_le ((1 : ℂ) / s₂) ((1 : ℂ) / (s₂ - 1))
    linarith
  have hX3 : (deriv xiZeta s₃ / xiZeta s₃).re ≤ 29 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [xiZeta_logDeriv_eq_right (by simp [s₃]) hs3_ne1 hs3_Z_ne]
    have h1 : ‖(1 : ℂ) / s₃‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp [s₃] at this))]
      exact (show (1 : ℝ) ≤ s₃.re by simp [s₃]; norm_num).trans (Complex.re_le_norm s₃)
    have h2 : ‖(1 : ℂ) / (s₃ - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs3_ne1))]
      have : (1 / 2 : ℝ) ≤ ‖s₃ - 1‖ := (show (1 / 2 : ℝ) ≤ (s₃ - 1).re by simp [s₃]; norm_num).trans (Complex.re_le_norm _)
      linarith
    have h3 := norm_logDeriv_zeta_three_halves_le (s := s₃) (by simp [s₃])
    have h4 := norm_logDeriv_Gammaℝ_le_log (s := s₃) (by simp [s₃]; norm_num)
    have hns : 2 + ‖s₃‖ ≤ 5 + |t| := by
      have := norm_add_le ((3 / 2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₃‖ ≤ 3 / 2 + |t| := by simpa [s₃, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have ht1 := norm_add_le (1 / s₃ + 1 / (s₃ - 1) + deriv Complex.Gammaℝ s₃ / s₃.Gammaℝ) (deriv riemannZeta s₃ / riemannZeta s₃)
    have ht2 := norm_add_le (1 / s₃ + 1 / (s₃ - 1)) (deriv Complex.Gammaℝ s₃ / s₃.Gammaℝ)
    have ht3 := norm_add_le ((1 : ℂ) / s₃) ((1 : ℂ) / (s₃ - 1))
    linarith
  have htail1 : ‖1 / s₁ + 1 / (s₁ - 1) + deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ‖ ≤
      16 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    have h1 : ‖(1 : ℂ) / s₁‖ ≤ 4 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp [s₁] at this))]
      have : (1 / 4 : ℝ) ≤ ‖s₁‖ := (show (1 / 4 : ℝ) ≤ s₁.re by simp [s₁]).trans (Complex.re_le_norm s₁)
      linarith
    have h2 : ‖(1 : ℂ) / (s₁ - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1_ne1))]
      have : (3 / 4 : ℝ) ≤ ‖s₁ - 1‖ := by
        have hre : (1 - s₁).re = 3 / 4 := by simp [s₁]; norm_num
        have := Complex.re_le_norm (1 - s₁)
        rw [hre, norm_sub_rev] at this; exact this
      linarith
    have hg1 : ‖deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ‖ ≤ 10 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
      have h := norm_logDeriv_gammaFactor_le_log_quarter (1 : DirichletCharacter ℂ 1) (s := s₁) (by simp [s₁])
      have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
        ext w; simp [DirichletCharacter.gammaFactor]
      rw [hgf] at h
      have hns : 3 + ‖s₁‖ ≤ 5 + |t| := by
        have := norm_add_le ((1 / 4 : ℝ) : ℂ) ((t : ℂ) * I)
        have h' : ‖s₁‖ ≤ 1 / 4 + |t| := by simpa [s₁, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using this
        linarith
      have hlog := Real.log_le_log (by positivity) hns
      linarith
    have ht1 := norm_add_le (1 / s₁ + 1 / (s₁ - 1)) (deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ)
    have ht2 := norm_add_le ((1 : ℂ) / s₁) ((1 : ℂ) / (s₁ - 1))
    linarith
  rw [hsplit1]
  have ht1 := norm_sub_le ((deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) + deriv xiZeta s₂ / xiZeta s₂)
    (1 / s₁ + 1 / (s₁ - 1) + deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ)
  have ht2 := norm_add_le (deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) (deriv xiZeta s₂ / xiZeta s₂)
  have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  linarith

lemma quad_kernel_le_poisson_193 {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (1 : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  have hsimp : (50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) =
      1 / ((193 / 100 : ℝ) ^ 2 + ρ.im ^ 2) := by
    have hα : (243 / 100 - 1 / 2 : ℝ) = 193 / 100 := by norm_num
    rw [hα]; ring
  rw [hsimp]
  have hsq : ((193 / 100 : ℝ) ^ 2 + ρ.im ^ 2) ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ ^ 2 := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, Complex.re_ofNat, Complex.im_ofNat, hre, add_zero]
    nlinarith [sq_nonneg ρ.im]
  have hle : (193 / 100 : ℝ) ^ 2 + ρ.im ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) hle

lemma re_logDeriv_LFunction_243_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    (deriv (DirichletCharacter.LFunction χ) ((243 / 100 : ℝ) : ℂ) /
      DirichletCharacter.LFunction χ ((243 / 100 : ℝ) : ℂ)).re ≤ 335 / 1000 := by
  refine (Complex.re_le_norm _).trans ?_
  have hs1 : 1 < (((243 / 100 : ℝ) : ℂ)).re := by simp; norm_num
  have hls := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs1
  rw [← norm_neg, ← hls]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) ((243 / 100 : ℝ) : ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((243 / 100 : ℝ) : ℂ)) hs1
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re]
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) ((243 / 100 : ℝ) : ℂ) n‖ ≤
      (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos, ofReal_re]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans neg_logDeriv_zeta_243_le)

theorem quad_zero_sum_bound_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * Real.log (f : ℝ) - 1 / 16 := by
  have h1 : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) ((243 / 100 : ℝ) : ℂ) /
          DirichletCharacter.completedLFunction ψ ((243 / 100 : ℝ) : ℂ)).re) := by
    have hpois := hadamard_poisson_primitive ψ hprim hψ hPrimLine (σ := 243 / 100) (by norm_num) 0 S hS
    simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hpois
    calc ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖
        = ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (50 / 193 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  have hLne : DirichletCharacter.LFunction ψ ((243 / 100 : ℝ) : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp; norm_num)
  rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp) hLne, add_re,
    logDeriv_gammaFactor_eq ψ (by simp)] at h1
  have hreL := re_logDeriv_LFunction_243_le ψ
  have hpi := log_pi_gt_11447
  have hdig : (if ψ (-1) = 1 then
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)).re
    else
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re) ≤
      (-11447 / 10000 + 229 / 1000) / 2 := by
    split_ifs
    · have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith [re_digamma_1215_le]
    · have h2 : ((((243 / 100 : ℝ) : ℂ) + 1) / 2) = ((343 / 200 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith [re_digamma_1715_le]
  have hgam_re : ((if ψ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
      else
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2))).re ≤
      (-11447 / 10000 + 229 / 1000) / 2 := by
    split_ifs at hdig ⊢ <;> exact hdig
  linarith

lemma primitiveLFunction_one_eq_riemannZeta {M : ℕ} [NeZero M] :
    primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta := by
  have hcond1 : (1 : DirichletCharacter ℂ M).conductor = 1 := DirichletCharacter.conductor_one
  have haux : ∀ {f : ℕ} (hf : f = 1) (ψ : DirichletCharacter ℂ f) (hnz : NeZero f),
      @DirichletCharacter.LFunction f hnz ψ = riemannZeta := by
    intro f hf ψ hnz; subst hf
    exact DirichletCharacter.LFunction_modOne_eq
  exact haux hcond1 _ ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩

theorem quad_zero_sum_bound_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (3 / 5 : ℝ) - 115 / 386 := by
  have hpois := hadamard_poisson_zeta_real hRH (σ := 243 / 100) (by norm_num) S hS
  have hzeta_le0 : (deriv riemannZeta ((243 / 100 : ℝ) : ℂ) / riemannZeta ((243 / 100 : ℝ) : ℂ)).re ≤ 0 := by
    have h := sum_re_logDeriv_primitive_le_zero (M := 1) (σ := 243 / 100) (by norm_num)
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, primitiveLFunction_one_eq_riemannZeta] at h
    exact h
  have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
  rw [h2] at hpois
  have h1 : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (2 * (1 / (243 / 100) + 1 / (243 / 100 - 1)) - Real.log Real.pi +
        (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re + 2 * (deriv riemannZeta ((243 / 100 : ℝ) : ℂ) /
          riemannZeta ((243 / 100 : ℝ) : ℂ)).re) := by
    calc ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖
        = ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (50 / 193 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  linarith [log_pi_gt_11447, re_digamma_1215_le]

end

end BuchstabSwitchingK2.FiniteSlabs
