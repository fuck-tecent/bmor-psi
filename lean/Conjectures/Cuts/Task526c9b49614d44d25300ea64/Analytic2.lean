import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Analytic1

noncomputable section

namespace Conjectures.Cuts.Task526cAnalytic

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

lemma sum_logDeriv_prim_le {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re) ≤
      ∑ p ∈ d.primeFactors,
        (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
  classical
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  -- Step 1: sum over all χ of (logDeriv χ.LFunction σ).re ≤ 0
  have hneg_eq : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q),
      logDeriv ψ.LFunction (σ : ℂ) =
        -LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod q)) (σ : ℂ) := by
    intro q _ ψ
    have h1 := ψ.LSeries_twist_vonMangoldt_eq hσc
    have h2 : logDeriv ψ.LFunction (σ : ℂ) = deriv ψ.LFunction (σ : ℂ) / ψ.LFunction (σ : ℂ) :=
      logDeriv_apply _ _
    rw [h2, ψ.deriv_LFunction_eq_deriv_LSeries hσc, ψ.LFunction_eq_LSeries hσc]
    have h3 : -LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
        deriv (LSeries (fun n => ψ n)) (σ : ℂ) / LSeries (fun n => ψ n) (σ : ℂ) := by
      change LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
          -deriv (LSeries (fun n => ψ n)) (σ : ℂ) / LSeries (fun n => ψ n) (σ : ℂ) at h1
      rw [h1, neg_div, neg_neg]
    rw [← h3]
    congr 1
    exact LSeries_congr (fun {n} _ => by ring) (σ : ℂ)
  have hsum_nonpos : ∑ χ : DirichletCharacter ℂ d, (logDeriv χ.LFunction (σ : ℂ)).re ≤ 0 := by
    have hterm_sum : ∀ χ : DirichletCharacter ℂ d,
        Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d)) (σ : ℂ)) := by
      intro χ
      have hs := χ.LSeriesSummable_twist_vonMangoldt hσc
      refine hs.congr fun n => ?_
      simp [LSeries.term]; split_ifs <;> ring
    have heq : ∑ χ : DirichletCharacter ℂ d, (logDeriv χ.LFunction (σ : ℂ)).re =
        -(∑' n : ℕ, ∑ χ : DirichletCharacter ℂ d,
          (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          (logDeriv χ.LFunction (σ : ℂ)).re =
          -(∑' n : ℕ, (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) := by
        intro χ
        rw [hneg_eq χ, Complex.neg_re]
        congr 1
        unfold LSeries
        exact Complex.re_tsum (hterm_sum χ)
      have hre_sum : ∀ χ : DirichletCharacter ℂ d,
          Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) :=
        fun χ => (hterm_sum χ).map Complex.reCLM Complex.reCLM.continuous
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      exact (Summable.tsum_finsetSum (fun χ _ => hre_sum χ)).symm
    rw [heq]
    refine neg_nonpos.mpr (tsum_nonneg fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod d)) (n : ZMod d)
      have hchar_sum : (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)) =
          if (1 : ZMod d) = (n : ZMod d) then (d.totient : ℂ) else 0 := by
        simpa [inv_one, map_one] using horth
      have hfactor : (∑ χ : DirichletCharacter ℂ d,
          (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) =
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
            (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)).re := by
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [LSeries.term, ite_eq_right hn]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
          show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
            (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * χ (n : ZMod d) by
              push_cast; ring]
        simp [Complex.mul_re]
      rw [hfactor, hchar_sum]
      refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_pos_of_pos hn0 σ).le) ?_
      split_ifs <;> simp
  -- Step 2: bound (logDeriv χ*.LFunction σ - logDeriv χ.LFunction σ).re per character χ
  have hgeom : ∀ p : ℕ, p.Prime →
      ∑' k : ℕ, (Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) = Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hr_gt1 : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 (by linarith)
    have hr_pos : 0 < (p : ℝ) ^ σ := by linarith
    let r : ℝ := ((p : ℝ) ^ σ)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr hr_pos.le
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hts : (∑' k : ℕ, (Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1))) =
        (Real.log (p : ℝ) * r) * ∑' k : ℕ, r ^ k := by
      rw [← tsum_mul_left]
      congr 1; ext k
      dsimp [r]; rw [pow_succ, inv_pow]; ring
    rw [hts, tsum_geometric_of_lt_one hr0 hr1]
    dsimp [r]
    field_simp [hr_pos.ne', (show (p : ℝ) ^ σ - 1 ≠ 0 by linarith)]
  have hdiff_char : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re) - (logDeriv χ.LFunction (σ : ℂ)).re ≤
        ∑ p ∈ d.primeFactors,
          (if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
           else if p ∣ χ.conductor then 0
           else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
    intro χ
    set q := χ.conductor
    have : NeZero q := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hs1 : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χq (n : ZMod q)) (σ : ℂ)) :=
      (χq.LSeriesSummable_twist_vonMangoldt hσc).congr fun n => by simp [LSeries.term]; split_ifs <;> ring
    have hs2 : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d)) (σ : ℂ)) :=
      (χ.LSeriesSummable_twist_vonMangoldt hσc).congr fun n => by simp [LSeries.term]; split_ifs <;> ring
    have hs1r : Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χq (k : ZMod q)) (σ : ℂ) n).re) :=
      hs1.map Complex.reCLM Complex.reCLM.continuous
    have hs2r : Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) :=
      hs2.map Complex.reCLM Complex.reCLM.continuous
    have hdiff_eq : (logDeriv χq.LFunction (σ : ℂ)).re - (logDeriv χ.LFunction (σ : ℂ)).re =
        ∑' n : ℕ, (-(ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
          (χq (n : ZMod q) - χ (n : ZMod d)).re) := by
      rw [hneg_eq χq, hneg_eq χ, Complex.neg_re, Complex.neg_re]
      unfold LSeries
      rw [Complex.re_tsum hs1, Complex.re_tsum hs2, neg_sub_neg, ← Summable.tsum_sub hs2r hs1r]
      congr 1; ext n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        simp only [LSeries.term, ite_eq_right hn]
        have hre_f : ∀ z : ℂ, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (n : ℂ) ^ (σ : ℂ)).re =
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
          intro z
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
            show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z by push_cast; ring]
          simp [Complex.mul_re]
        rw [hre_f, hre_f, Complex.sub_re]
        ring
    let F (n : ℕ) : ℝ := -(ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (χq (n : ZMod q) - χ (n : ZMod d)).re
    have hFsum : Summable F := by
      have := hs2r.sub hs1r
      refine this.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        dsimp only [F]
        simp only [LSeries.term, ite_eq_right hn]
        have hre_f : ∀ z : ℂ, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (n : ℂ) ^ (σ : ℂ)).re =
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
          intro z
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
            show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z by push_cast; ring]
          simp [Complex.mul_re]
        rw [hre_f, hre_f, Complex.sub_re]; ring
    -- Split F into disjoint prime-power families for p ∈ d.primeFactors!
    let G (p : ℕ) (n : ℕ) : ℝ := if ∃ k : ℕ, n = p ^ (k + 1) then F n else 0
    have hF_eq : ∀ n : ℕ, F n = ∑ p ∈ d.primeFactors, G p n := by
      intro n
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · have hFn0 : F n = 0 := by simp [F, hΛ]
        rw [hFn0]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        dsimp [G]; split_ifs
        · exact hFn0
        · rfl
      · have hpp : IsPrimePow n := by
          by_contra h; exact hΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
        obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hp' : p.Prime := hp.nat_prime
        by_cases hpd : p ∣ d
        · have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpd, NeZero.ne d⟩
          rw [Finset.sum_eq_single p]
          · dsimp [G]
            have hex : ∃ m : ℕ, p ^ k = p ^ (m + 1) := ⟨k - 1, by congr 1; omega⟩
            rw [ite_eq_left hex]
          · intro r hr hne
            dsimp [G]
            rw [ite_eq_right]
            rintro ⟨m, hm⟩
            have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
            have hdvd : r ∣ p ^ k := hm ▸ dvd_pow_self r (Nat.succ_ne_zero m)
            have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp').mp (hrp.dvd_of_dvd_pow hdvd)
            exact hne hreq
          · intro hnot; exact absurd hp_mem hnot
        · have hcop : Nat.Coprime (p ^ k) d := (hp'.coprime_iff_not_dvd.mpr hpd).pow_left k
          have hagree : χq ((p ^ k : ℕ) : ZMod q) = χ ((p ^ k : ℕ) : ZMod d) := by
            simpa [χq, q] using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
          have hFn0 : F (p ^ k) = 0 := by dsimp [F]; rw [hagree, sub_self]; simp
          rw [hFn0]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          dsimp [G]; split_ifs
          · exact hFn0
          · rfl
    have hGsum : ∀ p ∈ d.primeFactors, Summable (G p) := by
      intro p _
      have hFn : Summable (fun n => ‖F n‖) := hFsum.norm
      exact Summable.of_norm_bounded hFn fun n => by
        dsimp [G]; split_ifs
        · exact le_rfl
        · simp
    rw [hdiff_eq, show (∑' n, F n) = ∑' n, ∑ p ∈ d.primeFactors, G p n from tsum_congr hF_eq,
      Summable.tsum_finsetSum hGsum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hp_inj : Function.Injective (fun k : ℕ => p ^ (k + 1)) := fun k₁ k₂ h => by
      have := Nat.pow_right_injective hp_prime.two_le h; omega
    have hGp_eq : ∑' n : ℕ, G p n = ∑' k : ℕ, F (p ^ (k + 1)) := by
      have hsupp : Function.support (G p) ⊆ Set.range (fun k : ℕ => p ^ (k + 1)) := by
        intro n hn
        by_contra hnot
        have hnex : ¬ ∃ k : ℕ, n = p ^ (k + 1) := fun ⟨k, hk⟩ => hnot ⟨k, hk.symm⟩
        have hzero : G p n = 0 := by dsimp [G]; rw [ite_eq_right hnex]
        exact hn hzero
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let e : ℕ ≃ Set.range (fun k : ℕ => p ^ (k + 1)) := Equiv.ofInjective _ hp_inj
      rw [← e.tsum_eq]
      congr 1; ext k
      simp only [e, G, Equiv.ofInjective_apply]
      exact ite_eq_left (show ∃ k_1 : ℕ, p ^ (k + 1) = p ^ (k_1 + 1) from ⟨k, rfl⟩)
    rw [hGp_eq]
    have hFk_simp : ∀ k : ℕ, F (p ^ (k + 1)) =
        -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) * (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re := by
      intro k
      have hχ0 : χ ((p ^ (k + 1) : ℕ) : ZMod d) = 0 := by
        have hcast : ((p ^ (k + 1) : ℕ) : ZMod d) = (((p ^ (k + 1) : ℕ) : ℤ) : ZMod d) := by push_cast; rfl
        rw [hcast, DirichletCharacter.apply_eq_zero_iff]
        intro hcop
        have hdvd1 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
        have h1 : p ∣ Nat.gcd (p ^ (k + 1)) d := Nat.dvd_gcd hdvd1 hp_dvd
        have hcopN : Nat.Coprime (p ^ (k + 1)) d := by
          have h1' : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (d : ℤ) := by simpa using hcop
          exact Nat.isCoprime_iff_coprime.mp h1'
        rw [hcopN.gcd_eq_one] at h1
        exact hp_prime.not_dvd_one h1
      have hΛ : ArithmeticFunction.vonMangoldt (p ^ (k + 1)) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      have hpow : ((p ^ (k + 1) : ℕ) : ℝ) ^ σ = ((p : ℝ) ^ σ) ^ (k + 1) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((p : ℝ) ^ σ),
          ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      dsimp [F]
      rw [hχ0, Complex.zero_re, sub_zero, hΛ, hpow]
    simp_rw [hFk_simp]
    have hterm_summ : Summable (fun k : ℕ => Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
      have hr1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (by linarith))
      have hr0 : 0 ≤ ((p : ℝ) ^ σ)⁻¹ := by positivity
      have h := (summable_geometric_of_lt_one hr0 hr1).mul_left (Real.log (p : ℝ) * ((p : ℝ) ^ σ)⁻¹)
      refine h.congr fun k => ?_; rw [pow_succ, inv_pow]; ring
    by_cases hχ1 : χ = 1
    · rw [ite_eq_left hχ1]
      have hq1 : q = 1 := by simp [q, hχ1, DirichletCharacter.conductor_one]
      have hχq1 : ∀ k : ℕ, χq ((p ^ (k + 1) : ℕ) : ZMod q) = 1 := by
        intro k
        have heq1 : ((p ^ (k + 1) : ℕ) : ZMod q) = (1 : ZMod q) := by
          apply ZMod.val_injective
          have hlt1 := ZMod.val_lt ((p ^ (k + 1) : ℕ) : ZMod q)
          have hlt2 := ZMod.val_lt (1 : ZMod q)
          omega
        rw [heq1, map_one]
      simp_rw [hχq1, Complex.one_re, mul_one, tsum_neg, hgeom p hp_prime]
      exact le_rfl
    · rw [ite_eq_right hχ1]
      by_cases hpq : p ∣ q
      · rw [ite_eq_left hpq]
        have hχq0 : ∀ k : ℕ, χq ((p ^ (k + 1) : ℕ) : ZMod q) = 0 := by
          intro k
          have hcast : ((p ^ (k + 1) : ℕ) : ZMod q) = (((p ^ (k + 1) : ℕ) : ℤ) : ZMod q) := by push_cast; rfl
          rw [hcast, DirichletCharacter.apply_eq_zero_iff]
          intro hcop
          have h1 : p ∣ Nat.gcd (p ^ (k + 1)) q := Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero k)) hpq
          have hcopN : Nat.Coprime (p ^ (k + 1)) q := by
            have h1' : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (q : ℤ) := by simpa using hcop
            exact Nat.isCoprime_iff_coprime.mp h1'
          rw [hcopN.gcd_eq_one] at h1
          exact hp_prime.not_dvd_one h1
        have hzero_term : ∀ k : ℕ, -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) * (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re = 0 := by
          intro k; rw [hχq0 k, Complex.zero_re, mul_zero]
        simp_rw [hzero_term, tsum_zero]
        exact le_rfl
      · rw [ite_eq_right hpq, ← hgeom p hp_prime]
        have hs_lhs : Summable (fun k : ℕ => -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) *
            (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re) := by
          refine Summable.of_norm_bounded hterm_summ fun k => ?_
          rw [norm_mul, norm_neg, Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity))]
          have hre1 : |(χq ((p ^ (k + 1) : ℕ) : ZMod q)).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans (χq.norm_le_one _)
          exact mul_le_of_le_one_right (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)) hre1
        refine Summable.tsum_le_tsum (fun k => ?_) hs_lhs hterm_summ
        have hre_ge : -1 ≤ (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re :=
          (abs_le.mp ((Complex.abs_re_le_norm _).trans (χq.norm_le_one _))).1
        have hnn : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)
        nlinarith only [hre_ge, hnn]
  -- Step 3: sum hdiff_char over all χ and combine with hsum_nonpos!
  have hsum_diff := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ d)))
    (fun χ _ => hdiff_char χ)
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hsum_diff
  have hinner_eq : ∀ p ∈ d.primeFactors,
      (∑ χ : DirichletCharacter ℂ d,
        if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
        else if p ∣ χ.conductor then 0
        else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) =
      (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    set m := d / p ^ d.factorization p
    have hpow_dvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
    have hm_dvd : m ∣ d := Nat.div_dvd_of_dvd hpow_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hpow_dvd)
      (pow_pos hp_prime.pos _)
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_cop : Nat.Coprime p m :=
      hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_prime (NeZero.ne d))
    have hiff_dvd : ∀ χ : DirichletCharacter ℂ d, ¬ (p ∣ χ.conductor) ↔ χ.conductor ∣ m := by
      intro χ
      constructor
      · intro hnd
        have hcop_pow : Nat.Coprime χ.conductor (p ^ d.factorization p) :=
          ((hp_prime.coprime_iff_not_dvd.mpr hnd).symm).pow_right _
        have hmul : d = p ^ d.factorization p * m := (Nat.mul_div_cancel' hpow_dvd).symm
        have hdvd_mul : χ.conductor ∣ p ^ d.factorization p * m := hmul ▸ DirichletCharacter.conductor_dvd_level χ
        exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul
      · intro hdm hpd
        exact (Nat.not_dvd_ordCompl hp_prime (NeZero.ne d)) (hpd.trans hdm)
    have h1_mem : (1 : DirichletCharacter ℂ d) ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m) := by
      simp [DirichletCharacter.conductor_one]
    have hcard_ne1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card + 1 = m.totient := by
      have hfilt : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor) =
          (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).erase 1 := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hiff_dvd]
      rw [hfilt, Finset.card_erase_add_one h1_mem, card_conductor_dvd hm_dvd]
    set val : ℝ := Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => if χ = 1 then -val else if p ∣ χ.conductor then 0 else val) (Finset.mem_univ 1)
    rw [← hsplit, ite_eq_left rfl]
    have hrest : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
        if χ = 1 then -val else if p ∣ χ.conductor then 0 else val) =
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) * val := by
      calc ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              (if χ = 1 then -val else if p ∣ χ.conductor then 0 else val)
          = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              (if ¬ p ∣ χ.conductor then val else 0) := by
            refine Finset.sum_congr rfl fun χ hχ => ?_
            have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            rw [ite_eq_right hne]
            by_cases h : p ∣ χ.conductor <;> simp [h]
        _ = ∑ _χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => ¬ p ∣ χ.conductor), val := by
            rw [Finset.sum_filter]
        _ = (((Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => ¬ p ∣ χ.conductor)).card : ℝ) * val := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) * val := by
            congr 1; congr 1; congr 1; ext χ; simp [and_comm]
    rw [hrest]
    have hcardR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) =
        (m.totient : ℝ) - 1 := by
      have h : (((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card + 1 : ℕ) : ℝ) =
          (m.totient : ℝ) := by exact_mod_cast hcard_ne1
      push_cast at h; linarith
    rw [hcardR]; ring
  have hrhs_eq : (∑ p ∈ d.primeFactors, ∑ χ : DirichletCharacter ℂ d,
      if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
      else if p ∣ χ.conductor then 0
      else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) =
      ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) :=
    Finset.sum_congr rfl hinner_eq
  linarith only [hsum_nonpos, hsum_diff, hrhs_eq]

/-! ### Part 4: Stieltjes IBP, optionD Mellin kernel, and q=1 smoothed explicit formula -/

private lemma stieltjes_ibp_sum (Z : Finset ℂ) (m : ℂ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hZb : ∀ ρ ∈ Z, |ρ.im| ≤ b) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Set.Icc a b)) :
    let S : ℝ → ℝ := fun t => ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ t), m ρ
    ∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im|), m ρ * g |ρ.im| =
      g b * S b - g a * S a + ∫ t in a..b, (-g' t) * S t := by
  classical
  intro S
  have hS_eq : ∀ t : ℝ, S t = ∑ ρ ∈ Z, if |ρ.im| ≤ t then m ρ else 0 := fun t => by
    dsimp [S]; rw [Finset.sum_filter]
  have hint_single : ∀ ρ ∈ Z,
      IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a b := by
    intro ρ hρ
    have hγb : |ρ.im| ≤ b := hZb ρ hρ
    let c : ℝ := max a |ρ.im|
    have hac : a ≤ c := le_max_left _ _
    have hcb : c ≤ b := max_le hab hγb
    have h1 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a c := by
      rcases le_or_gt |ρ.im| a with hle | hlt
      · have hca : c = a := max_eq_left hle
        rw [hca]
      · have hca : c = |ρ.im| := max_eq_right hlt.le
        rw [hca]
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a |ρ.im| →
            (0 : ℝ) = (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
          have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by
            rw [ae_iff]; simp
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le hlt.le] at hmem
          have hlt' : ¬ |ρ.im| ≤ t := not_le.mpr (lt_of_le_of_ne hmem.2 ht)
          simp [hlt']
        exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
    have h2 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume c b := by
      have hcont : ContinuousOn (fun t : ℝ => (-g' t) * m ρ) (Set.Icc c b) :=
        (hg'.mono (Set.Icc_subset_Icc_left hac)).neg.mul continuousOn_const
      have hEq : Set.EqOn (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0))
          (fun t : ℝ => (-g' t) * m ρ) (Set.Icc c b) := by
        intro t ht
        dsimp only
        have hγt : |ρ.im| ≤ t := (le_max_right a |ρ.im|).trans ht.1
        rw [ite_eq_left hγt]
      exact (hcont.intervalIntegrable_of_Icc hcb).congr (by
        intro t ht; rw [Set.uIoc_of_le hcb] at ht
        exact (hEq ⟨ht.1.le, ht.2⟩).symm)
    exact h1.trans h2
  have hint_eq : (∫ t in a..b, (-g' t) * S t) =
      ∑ ρ ∈ Z, ∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
    have hfn : (fun t : ℝ => (-g' t) * S t) =
        fun t : ℝ => ∑ ρ ∈ Z, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
      ext t; rw [hS_eq t, Finset.mul_sum]
    rw [hfn]
    have hsum_int : ∀ (U : Finset ℂ), (∀ ρ ∈ U, IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a b) →
        (∫ t in a..b, ∑ ρ ∈ U, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        ∑ ρ ∈ U, ∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
      intro U
      refine Finset.induction_on U ?_ ?_
      · intro _; simp
      · intro ρ₀ U₀ hnot ih hU
        simp_rw [Finset.sum_insert hnot]
        have h1 := hU ρ₀ (Finset.mem_insert_self _ _)
        have h2 : IntervalIntegrable (fun t => ∑ ρ ∈ U₀, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a b := by
          have h2' := IntervalIntegrable.sum U₀ fun ρ hρ => hU ρ (Finset.mem_insert_of_mem hρ)
          refine h2'.congr fun t _ => by simp [Finset.sum_apply]
        rw [intervalIntegral.integral_add h1 h2, ih (fun ρ hρ => hU ρ (Finset.mem_insert_of_mem hρ))]
    exact hsum_int Z hint_single
  rw [hint_eq, hS_eq b, hS_eq a, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hγb : |ρ.im| ≤ b := hZb ρ hρ
  rcases le_or_gt |ρ.im| a with hle | hlt
  · rw [ite_eq_right (not_lt.mpr hle), ite_eq_left hγb, ite_eq_left hle]
    have hI : (∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        m ρ * ∫ t in a..b, (-g' t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [ite_eq_left (hle.trans ht.1)]; ring
    have hftc : (∫ t in a..b, (-g' t)) = -(g b - g a) := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg t (by rwa [Set.uIcc_of_le hab] at ht))
          (hg'.intervalIntegrable_of_Icc hab)]
    rw [hI, hftc]; ring
  · rw [ite_eq_left hlt, ite_eq_left hγb, ite_eq_right (not_le.mpr hlt), mul_zero, sub_zero]
    have hsplit_int : (∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        (∫ t in a..|ρ.im|, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) +
        (∫ t in |ρ.im|..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) := by
      have h1 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a |ρ.im| := by
        have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a |ρ.im| →
            (0 : ℝ) = (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le hlt.le] at hmem
          simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
        exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
      have h2 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume |ρ.im| b := by
        have hcont : ContinuousOn (fun t : ℝ => (-g' t) * m ρ) (Set.Icc |ρ.im| b) :=
          (hg'.mono (Set.Icc_subset_Icc_left hlt.le)).neg.mul continuousOn_const
        exact (hcont.intervalIntegrable_of_Icc hγb).congr fun t ht => by
          rw [Set.uIoc_of_le hγb] at ht; rw [ite_eq_left ht.1.le]
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hI1 : (∫ t in a..|ρ.im|, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) = 0 := by
      have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
      have hzero : (∫ t in a..|ρ.im|, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) = ∫ _ in a..|ρ.im|, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with t ht hmem
        rw [Set.uIoc_of_le hlt.le] at hmem
        simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
      rw [hzero, intervalIntegral.integral_zero]
    have hI2 : (∫ t in |ρ.im|..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        m ρ * (-(g b - g |ρ.im|)) := by
      have heq : (∫ t in |ρ.im|..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
          m ρ * ∫ t in |ρ.im|..b, (-g' t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hγb] at ht
        rw [ite_eq_left ht.1]; ring
      rw [heq, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg t (Set.Icc_subset_Icc_left hlt.le (by rwa [Set.uIcc_of_le hγb] at ht)))
          ((hg'.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hγb)]
    rw [hsplit_int, hI1, zero_add, hI2]; ring

private lemma sin_sq_le_poly6 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ^ 2 ≤ u ^ 2 - u ^ 4 / 3 + (2 / 45 : ℝ) * u ^ 6 := by
  have hchain : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 := by
    intro t ht
    have h1 : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := fun s hs => Real.sin_le hs
    have h2 : ∀ s : ℝ, 0 ≤ s → 1 - Real.cos s ≤ s ^ 2 / 2 := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => r ^ 2 / 2 - (1 - Real.cos r)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) (r - Real.sin r) r := by
            have := ((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_const r (1 : ℝ)).sub (Real.hasDerivAt_cos r))
            convert this using 1; ring
          rw [hd.deriv]; linarith [h1 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have h3 : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => Real.sin r - (r - r ^ 3 / 6)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) (Real.cos r - (1 - r ^ 2 / 2)) r := by
            have := (Real.hasDerivAt_sin r).sub ((hasDerivAt_id' r).sub ((hasDerivAt_pow 3 r).div_const 6))
            convert this using 1; norm_num; ring
          rw [hd.deriv]; linarith [h2 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have h4 : ∀ s : ℝ, 0 ≤ s → s ^ 2 / 2 - s ^ 4 / 24 ≤ 1 - Real.cos s := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => (1 - Real.cos r) - (r ^ 2 / 2 - r ^ 4 / 24)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24))
              (Real.sin r - (r - r ^ 3 / 6)) r := by
            have := ((hasDerivAt_const r (1 : ℝ)).sub (Real.hasDerivAt_cos r)).sub
              (((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 4 r).div_const 24))
            convert this using 1; ring
          rw [hd.deriv]; linarith [h3 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have h5 : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s - s ^ 3 / 6 + s ^ 5 / 120 := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => (r - r ^ 3 / 6 + r ^ 5 / 120) - Real.sin r) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
              ((1 - Real.cos r) - (r ^ 2 / 2 - r ^ 4 / 24)) r := by
            have := (((hasDerivAt_id' r).sub ((hasDerivAt_pow 3 r).div_const 6)).add
              ((hasDerivAt_pow 5 r).div_const 120)).sub (Real.hasDerivAt_sin r)
            convert this using 1; norm_num; ring
          rw [hd.deriv]; linarith [h4 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have hm : MonotoneOn (fun r : ℝ => (r ^ 2 / 2 - r ^ 4 / 24 + r ^ 6 / 720) - (1 - Real.cos r)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
        rw [interior_Ici, Set.mem_Ioi] at hr
        have hd : HasDerivAt (fun x : ℝ => (x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720) - (1 - Real.cos x))
            ((r - r ^ 3 / 6 + r ^ 5 / 120) - Real.sin r) r := by
          have := ((((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 4 r).div_const 24)).add
            ((hasDerivAt_pow 6 r).div_const 720)).sub ((hasDerivAt_const r (1 : ℝ)).sub (Real.hasDerivAt_cos r))
          convert this using 1; ring
        rw [hd.deriv]; linarith [h5 r hr.le]
    have h0 := hm Set.self_mem_Ici ht ht
    simp at h0; linarith
  have hcos : Real.sin u ^ 2 = (1 - Real.cos (2 * u)) / 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq u]
  rw [hcos]
  have h2u := hchain (2 * u) (by linarith)
  linarith

lemma mellinKernel_bound_optionD {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) (ht60 : 60 ≤ |ρ.im|) (htu : |ρ.im| ≤ (7 / 5 : ℝ) * (2 / δ)) :
    ‖mellinKernel δ ρ‖ ≤
      (1 + δ ^ 2 / 32) * (1 - 0.332 * (|ρ.im| / (2 / δ)) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / (2 / δ)) ^ 4) := by
  set s : ℝ := δ / 4
  set v : ℝ := δ * ρ.im / 2
  set u : ℝ := |ρ.im| / (2 / δ)
  have hu_eq : u = |v| := by
    dsimp [u, v]
    rw [abs_div, abs_mul, abs_of_pos hδ0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hδ0.ne']
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs18 : s ≤ 1 / 8 := by dsimp [s]; linarith
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu14 : u ≤ 7 / 5 := by
    dsimp [u]; exact (div_le_iff₀ (by positivity)).mpr htu
  have hsu : 120 * s ≤ u := by
    dsimp [s, u]
    have : |ρ.im| / (2 / δ) = δ * |ρ.im| / 2 := by field_simp [hδ0.ne']
    rw [this]; nlinarith
  have hnorm_eq : ‖mellinKernel δ ρ‖ = (Real.sinh s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) := by
    unfold mellinKernel
    rw [norm_pow, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have ha1 : (((δ / 2 : ℝ) : ℂ) * ρ) = ⟨s, v⟩ := by
      apply Complex.ext <;> simp [s, v, hre] <;> ring
    have ha2 : (((-(δ / 2) : ℝ) : ℂ) * ρ) = ⟨-s, -v⟩ := by
      apply Complex.ext <;> simp [s, v, hre] <;> ring
    rw [ha1, ha2]
    have hnum : Complex.normSq (Complex.exp ⟨s, v⟩ - Complex.exp ⟨-s, -v⟩) =
        4 * (Real.sinh s ^ 2 + Real.sin v ^ 2) := by
      rw [Complex.normSq_apply]
      have hre_sub : (Complex.exp ⟨s, v⟩ - Complex.exp ⟨-s, -v⟩).re = 2 * Real.sinh s * Real.cos v := by
        simp [Complex.exp_re, Real.sinh_eq, Real.cos_neg]; ring
      have him_sub : (Complex.exp ⟨s, v⟩ - Complex.exp ⟨-s, -v⟩).im = 2 * Real.cosh s * Real.sin v := by
        simp [Complex.exp_im, Real.cosh_eq, Real.sin_neg]; ring
      rw [hre_sub, him_sub]
      have hc2 : Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq s]
      have hsc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
      nlinarith
    have hden : Complex.normSq ((δ : ℂ) * ρ) = 4 * (s ^ 2 + v ^ 2) := by
      rw [Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, hre, s, v]; ring
    have hsin_uv : Real.sin u ^ 2 = Real.sin v ^ 2 := by
      rw [hu_eq]
      rcases le_or_gt 0 v with hv | hv
      · rw [abs_of_nonneg hv]
      · rw [abs_of_neg hv, Real.sin_neg, neg_sq]
    have hv_sq : v ^ 2 = u ^ 2 := by rw [hu_eq, sq_abs]
    rw [hnum, hden, hsin_uv, hv_sq]
    have hpos : s ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
  have hsinh_le : Real.sinh s ^ 2 ≤ (1 + δ ^ 2 / 32) * s ^ 2 := by
    have h1 : Real.sinh s ≤ s * (1 + s ^ 2 / 5) := by
      have hm : MonotoneOn (fun r : ℝ => r * (1 + r ^ 2 / 5) - Real.sinh r) (Set.Icc 0 (1 / 8)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun r hr => ?_
        rw [interior_Icc, Set.mem_Ioo] at hr
        have hd : HasDerivAt (fun x : ℝ => x * (1 + x ^ 2 / 5) - Real.sinh x) (1 + 3 * r ^ 2 / 5 - Real.cosh r) r := by
          have := ((hasDerivAt_id' r).mul ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 2 r).div_const 5))).sub
            (Real.hasDerivAt_sinh r)
          convert this using 1; norm_num; ring
        rw [hd.deriv]
        have hcr : Real.cosh r ≤ 1 + 3 * r ^ 2 / 5 := by
          rw [Real.cosh_eq]
          have h1e := Real.exp_bound (x := r) (n := 4) (by rw [abs_of_pos hr.1]; linarith [hr.2]) (by norm_num)
          have h2e := Real.exp_bound (x := -r) (n := 4) (by rw [abs_neg, abs_of_pos hr.1]; linarith [hr.2]) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1e h2e
          norm_num at h1e h2e
          have h1u := (abs_le.mp h1e).2
          have h2u := (abs_le.mp h2e).2
          rw [abs_of_pos hr.1] at h1u h2u
          have hr2' : r ^ 2 ≤ 1 / 64 := by nlinarith [hr.1, hr.2]
          have hr2 : r ^ 4 ≤ r ^ 2 / 64 := by nlinarith [sq_nonneg r, hr2']
          nlinarith [hr.1, hr.2, h1u, h2u, hr2]
        linarith
      have h0 := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs0.le, hs18⟩ hs0.le
      simp at h0; linarith
    have hsq : Real.sinh s ^ 2 ≤ (s * (1 + s ^ 2 / 5)) ^ 2 :=
      pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hs0.le) h1 2
    have hcoeff : (1 + s ^ 2 / 5) ^ 2 ≤ 1 + δ ^ 2 / 32 := by
      have hs2 : s ^ 2 ≤ 1 / 64 := by nlinarith
      have hs4 : s ^ 4 ≤ s ^ 2 / 64 := by nlinarith
      dsimp [s] at hs2 hs4 ⊢
      nlinarith
    nlinarith [sq_nonneg s]
  rw [hnorm_eq]
  have hstep1 : (Real.sinh s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) ≤
      (1 + δ ^ 2 / 32) * ((s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2)) := by
    have h1 : Real.sinh s ^ 2 + Real.sin u ^ 2 ≤ (1 + δ ^ 2 / 32) * (s ^ 2 + Real.sin u ^ 2) := by
      nlinarith [sq_nonneg (Real.sin u), sq_nonneg δ]
    have := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ s ^ 2 + u ^ 2)
    simpa [mul_div_assoc] using this
  have hstep2 : (s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) ≤
      1 - 0.332 * u ^ 2 + (2 / 45 : ℝ) * u ^ 4 := by
    have hsin := sin_sq_le_poly6 hu0.le
    have hgap : u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6 ≤ u ^ 2 - Real.sin u ^ 2 := by linarith
    have hgap_nn : 0 ≤ u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6 := by
      have : (2 / 45 : ℝ) * u ^ 2 ≤ 1 / 3 := by nlinarith
      nlinarith [pow_nonneg hu0.le 4]
    have hden_le : s ^ 2 + u ^ 2 ≤ (14401 / 14400 : ℝ) * u ^ 2 := by nlinarith
    have hfrac : (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / ((14401 / 14400 : ℝ) * u ^ 2) ≤
        (u ^ 2 - Real.sin u ^ 2) / (s ^ 2 + u ^ 2) := by
      calc (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / ((14401 / 14400 : ℝ) * u ^ 2)
          ≤ (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / (s ^ 2 + u ^ 2) :=
            div_le_div_of_nonneg_left hgap_nn (by positivity) hden_le
        _ ≤ (u ^ 2 - Real.sin u ^ 2) / (s ^ 2 + u ^ 2) :=
            div_le_div_of_nonneg_right hgap (by positivity)
    have hsimp : (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / ((14401 / 14400 : ℝ) * u ^ 2) =
        (14400 / 14401 : ℝ) * (u ^ 2 / 3 - (2 / 45 : ℝ) * u ^ 4) := by
      field_simp [hu0.ne']
    have heq1 : (s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) = 1 - (u ^ 2 - Real.sin u ^ 2) / (s ^ 2 + u ^ 2) := by
      field_simp [show s ^ 2 + u ^ 2 ≠ 0 by positivity]; ring
    rw [heq1]
    rw [hsimp] at hfrac
    linarith only [hfrac, sq_nonneg u, pow_nonneg hu0.le 4]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))

lemma arctan_ge_poly12 {x : ℝ} (hx0 : 0 ≤ x) :
    ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.arctan x := by
  let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k)) t := by
    intro t
    have h1 := HasDerivAt.fun_sum (u := Finset.range 12)
      (A := fun k r => ((-1 : ℝ) ^ k) * r ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (A' := fun k => ((-1 : ℝ) ^ k) * t ^ (2 * k)) (x := t) fun k _ => by
        have hd := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℕ) : ℝ)
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
        convert hd using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
    exact h1
  have hgeom_id : ∀ t : ℝ, (1 + t ^ 2) * (∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k)) = 1 - t ^ 24 := by
    intro t
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hm : MonotoneOn (fun t : ℝ => Real.arctan t - P t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Differentiable.continuous fun t => ((Real.hasDerivAt_arctan t).sub (hP_deriv t)).differentiableAt).continuousOn
      (fun t _ => ((Real.hasDerivAt_arctan t).sub (hP_deriv t)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have hder : HasDerivAt (fun r : ℝ => Real.arctan r - P r)
        (1 / (1 + t ^ 2) - ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k)) t :=
      (Real.hasDerivAt_arctan t).sub (hP_deriv t)
    rw [hder.deriv]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsum_eq : ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k) = (1 - t ^ 24) / (1 + t ^ 2) :=
      eq_div_of_mul_eq hpos.ne' (by rw [mul_comm]; exact hgeom_id t)
    rw [hsum_eq]
    have : 1 / (1 + t ^ 2) - (1 - t ^ 24) / (1 + t ^ 2) = t ^ 24 / (1 + t ^ 2) := by ring
    rw [this]; positivity
  have h0 := hm Set.self_mem_Ici hx0 hx0
  have hP0 : P 0 = 0 := by
    dsimp [P]; apply Finset.sum_eq_zero; intro k _; simp
  dsimp only at h0
  rw [Real.arctan_zero, hP0, sub_zero] at h0
  linarith

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
private lemma tsum_lowerReference_one_le (hGRH : GRHHyp) :
    let χ1 : DirichletCharacter ℂ 1 := 1
    let Lfn : ℂ → ℝ := fun z => ‖criticalWeighted χ1 lowerReference z‖
    Summable Lfn ∧ (∑' z : ℂ, Lfn z) ≤ 48 := by
  classical
  intro χ1 Lfn
  have hχ1 : χ1.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have hL0 : ∀ z, 0 ≤ Lfn z := fun _ => norm_nonneg _
  have hLsum_fin : ∀ S : Finset ℂ, ∑ z ∈ S, Lfn z ≤ 48 := by
    intro S
    let Ufin := S.filter (fun z => Lfn z ≠ 0)
    have hUfin : ∀ z ∈ Ufin, z.re = 1 / 2 ∧ 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0 := by
      intro z hz
      have hne0 := (Finset.mem_filter.mp hz).2
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0 := by
        by_contra h
        have hzero : Lfn z = 0 := by dsimp [Lfn, criticalWeighted]; rw [ite_eq_right h, norm_zero]
        exact hne0 hzero
      exact ⟨re_eq_half_of_grh hGRH hχ1 hRoot.1 hRoot.2.1 hRoot.2.2, hRoot⟩
    let Msup : ℕ := Ufin.sup (fun z => ⌈|z.im|⌉₊)
    let Tv : ℝ := max (8 + (Msup : ℝ)) 1000000
    have hTv8 : 8 ≤ Tv := (le_max_left _ _).trans' (by linarith [show (0 : ℝ) ≤ (Msup : ℝ) by positivity])
    have hTv2 : 2 ≤ Tv := by linarith
    obtain ⟨ZT, hZT, _⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ1 hχ1 Tv hTv2
    have hsub : Ufin ⊆ ZT := by
      intro z hz
      obtain ⟨_, h0, h1, hzero⟩ := hUfin z hz
      have hle : |z.im| ≤ (Msup : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun z : ℂ => ⌈|z.im|⌉₊) hz)
      exact (hZT z).mpr ⟨h0, h1, hle.trans (by linarith [le_max_left (8 + (Msup : ℝ)) 1000000]), hzero⟩
    have hS_U : ∑ z ∈ S, Lfn z = ∑ z ∈ Ufin, Lfn z := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hzu => ?_
      by_contra hnez; exact hzu (Finset.mem_filter.mpr ⟨hz, hnez⟩)
    have hZT_re : ∀ ρ ∈ ZT, ρ.re = 1 / 2 := fun ρ hρ => by
      obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρ
      exact re_eq_half_of_grh hGRH hχ1 h0 h1 hzero
    let m (ρ : ℂ) : ℝ := (analyticOrderNatAt χ1.LFunction ρ : ℝ)
    have hsplit_ZT : ∑ ρ ∈ ZT, Lfn ρ =
        (∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ 8), Lfn ρ) +
        (∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), Lfn ρ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ZT (fun ρ => |ρ.im| ≤ 8)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ; simp [not_le]
    have hpart1 : ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ 8), Lfn ρ ≤ 27 := by
      obtain ⟨Z8, hZ8, hZ8_cnt⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ1 hχ1 8 (by norm_num)
      have hZ8_eq : ZT.filter (fun ρ => |ρ.im| ≤ 8) = Z8 := by
        ext ρ; simp only [Finset.mem_filter, hZT, hZ8]
        exact ⟨fun ⟨⟨h0, h1, _, hz⟩, h8⟩ => ⟨h0, h1, h8, hz⟩,
          fun ⟨h0, h1, h8, hz⟩ => ⟨⟨h0, h1, h8.trans hTv8, hz⟩, h8⟩⟩
      rw [hZ8_eq]
      have hle3 : ∑ ρ ∈ Z8, Lfn ρ ≤ ∑ ρ ∈ Z8, 3 * m ρ := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨h0, h1, _, hzero⟩ := (hZ8 ρ).mp hρ
        have hre := re_eq_half_of_grh hGRH hχ1 h0 h1 hzero
        have hl := norm_lowerReference_le_two hre
        have hL_eq : Lfn ρ = m ρ * ‖lowerReference ρ‖ := by
          dsimp [Lfn, m, criticalWeighted]; rw [ite_eq_left ⟨h0, h1, hzero⟩, norm_mul, Complex.norm_natCast]
        calc Lfn ρ = m ρ * ‖lowerReference ρ‖ := hL_eq
          _ ≤ m ρ * ((3 / 2) * 2) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = 3 * m ρ := by ring
      have hcnt8 : ∑ ρ ∈ Z8, m ρ ≤ 9 := by
        have h1 := (abs_le.mp hZ8_cnt).2
        have hcast : ∑ ρ ∈ Z8, m ρ = ((∑ ρ ∈ Z8, analyticOrderNatAt χ1.LFunction ρ : ℕ) : ℝ) := by
          dsimp [m]; push_cast; rfl
        rw [hcast]
        have hlog8 : Real.log (1 * (8 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
          apply Real.log_nonpos (by positivity)
          rw [div_le_one (by positivity)]
          nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
        have hlog8b : Real.log (1 * (8 : ℝ)) ≤ 2.1 := by
          rw [one_mul, Real.log_le_iff_le_exp (by norm_num)]
          have h1e : (8 : ℝ) ≤ (2.71 : ℝ) ^ 2 * 1.1 := by norm_num
          have h2e : (2.71 : ℝ) ^ 2 ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            gcongr; linarith [Real.exp_one_gt_d9]
          have h3e : (1.1 : ℝ) ≤ Real.exp 0.1 := by linarith [Real.add_one_le_exp (0.1 : ℝ)]
          calc (8 : ℝ) ≤ Real.exp 2 * Real.exp 0.1 := by nlinarith [Real.exp_pos 2]
            _ = Real.exp 2.1 := by rw [← Real.exp_add]; norm_num
        have hterm1 : (8 / Real.pi) * Real.log (1 * (8 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog8
        linarith
      rw [← Finset.mul_sum] at hle3
      linarith
    have hpart2 : ∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), Lfn ρ ≤ 21 := by
      have hle96 : ∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), Lfn ρ ≤
          ∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), m ρ * (96 / |ρ.im| ^ 3) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hρZT := (Finset.mem_filter.mp hρ).1
        have h8 := (Finset.mem_filter.mp hρ).2
        obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρZT
        have hre := hZT_re ρ hρZT
        have hl := norm_lowerReference_le_cube hre (by linarith) le_rfl
        have hL_eq : Lfn ρ = m ρ * ‖lowerReference ρ‖ := by
          dsimp [Lfn, m, criticalWeighted]; rw [ite_eq_left ⟨h0, h1, hzero⟩, norm_mul, Complex.norm_natCast]
        calc Lfn ρ = m ρ * ‖lowerReference ρ‖ := hL_eq
          _ ≤ m ρ * ((3 / 2) * 64 / |ρ.im| ^ 3) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = m ρ * (96 / |ρ.im| ^ 3) := by ring
      have hibp := stieltjes_ibp_sum ZT m hTv8 (fun ρ hρ => ((hZT ρ).mp hρ).2.2.1)
        (g := fun t => 96 / t ^ 3) (g' := fun t => -288 / t ^ 4)
        (fun t ht => by
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hd := (hasDerivAt_const t (96 : ℝ)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
          convert hd using 1; field_simp [ht0]; ring)
        (by
          refine continuousOn_const.div (continuousOn_pow 4) fun t ht => ?_
          exact pow_ne_zero 4 (by linarith [ht.1]))
      dsimp only at hibp
      have hS_ub : ∀ t ∈ Set.Icc (8 : ℝ) Tv,
          (∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤ t ^ 2 / 50 + 8 := by
        intro t ht
        obtain ⟨Zt, hZt, hZt_cnt⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ1 hχ1 t (by linarith [ht.1])
        have hZt_eq : ZT.filter (fun ρ => |ρ.im| ≤ t) = Zt := by
          ext ρ; simp only [Finset.mem_filter, hZT, hZt]
          exact ⟨fun ⟨⟨h0, h1, _, hz⟩, hle⟩ => ⟨h0, h1, hle, hz⟩,
            fun ⟨h0, h1, hle, hz⟩ => ⟨⟨h0, h1, hle.trans ht.2, hz⟩, hle⟩⟩
        rw [hZt_eq]
        have h1 := (abs_le.mp hZt_cnt).2
        have hcast : ∑ ρ ∈ Zt, m ρ = ((∑ ρ ∈ Zt, analyticOrderNatAt χ1.LFunction ρ : ℕ) : ℝ) := by
          dsimp [m]; push_cast; rfl
        rw [hcast]
        have ht0 : 0 < t := by linarith [ht.1]
        have h2pie : (17 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by nlinarith [Real.pi_gt_d4, Real.exp_one_gt_d9]
        have hlog1 : Real.log (1 * t / (2 * Real.pi * Real.exp 1)) ≤ t / 17 - 1 := by
          calc Real.log (1 * t / (2 * Real.pi * Real.exp 1))
              ≤ Real.log (t / 17) := Real.log_le_log (by positivity) (by rw [one_mul]; exact div_le_div_of_nonneg_left ht0.le (by norm_num) h2pie)
            _ ≤ t / 17 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have hlog2 : Real.log (1 * t) ≤ t / 8 + 1.2 := by
          rw [one_mul]
          have h1' : Real.log t = Real.log (t / 8) + Real.log 8 := by
            rw [Real.log_div ht0.ne' (by norm_num)]; ring
          have h2' : Real.log (t / 8) ≤ t / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have h3' : Real.log 8 ≤ 2.2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h2e : (2.71 : ℝ) ^ 2 ≤ Real.exp 2 := by
              rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              gcongr; linarith [Real.exp_one_gt_d9]
            have h3e : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
            calc (8 : ℝ) ≤ Real.exp 2 * Real.exp 0.2 := by nlinarith [Real.exp_pos 2]
              _ = Real.exp 2.2 := by rw [← Real.exp_add]; norm_num
          linarith
        have hterm1 : (t / Real.pi) * Real.log (1 * t / (2 * Real.pi * Real.exp 1)) ≤
            (t / 3) * (max 0 (t / 17 - 1)) := by
          rcases le_or_gt (t / 17 - 1) 0 with hneg | hpos'
          · calc (t / Real.pi) * Real.log (1 * t / (2 * Real.pi * Real.exp 1))
                ≤ (t / Real.pi) * 0 := mul_le_mul_of_nonneg_left (hlog1.trans hneg) (by positivity)
              _ = 0 := mul_zero _
              _ ≤ (t / 3) * max 0 (t / 17 - 1) := by positivity
          · rw [max_eq_right hpos'.le]
            have hpi : t / Real.pi ≤ t / 3 := div_le_div_of_nonneg_left ht0.le (by norm_num) Real.pi_gt_three.le
            calc (t / Real.pi) * Real.log (1 * t / (2 * Real.pi * Real.exp 1))
                ≤ (t / Real.pi) * (t / 17 - 1) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
              _ ≤ (t / 3) * (t / 17 - 1) := mul_le_mul_of_nonneg_right hpi hpos'.le
        have hquad : (t / 3) * max 0 (t / 17 - 1) + 0.35 * (t / 8 + 1.2) + 6.5 ≤ t ^ 2 / 50 + 8 := by
          rcases le_total (t / 17 - 1) 0 with hle0 | hge0
          · rw [max_eq_left hle0]; nlinarith [ht.1]
          · rw [max_eq_right hge0]; nlinarith [ht.1]
        linarith
      have hS8_nn : 0 ≤ ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ 8), m ρ :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hSTv : (96 / Tv ^ 3) * (∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ Tv), m ρ) ≤ 1 := by
        have h1 := hS_ub Tv ⟨hTv8, le_rfl⟩
        have hTv_big : (1000000 : ℝ) ≤ Tv := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 96 / Tv ^ 3 by positivity)
        have h2 : (96 / Tv ^ 3) * (Tv ^ 2 / 50 + 8) ≤ 1 := by
          rw [mul_add, show 96 / Tv ^ 3 * (Tv ^ 2 / 50) = 96 / (50 * Tv) by field_simp [(by linarith : Tv ≠ 0)]]
          have ha : 96 / (50 * Tv) ≤ 96 / (50 * 1000000) := by gcongr
          have hb : 96 / Tv ^ 3 * 8 ≤ 96 / (1000000 : ℝ) ^ 3 * 8 := by gcongr
          linarith
        linarith
      have hrhs_cont : ContinuousOn (fun t : ℝ => (288 / t ^ 4) * (t ^ 2 / 50 + 8)) (Set.Icc 8 Tv) :=
        (continuousOn_const.div (continuousOn_pow 4) fun t ht => pow_ne_zero 4 (by linarith [ht.1])).mul
          ((continuousOn_pow 2 |>.div_const 50).add continuousOn_const)
      have hint_ub : (∫ t in (8 : ℝ)..Tv, -(-288 / t ^ 4) * ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤ 5 := by
        have hmono : (∫ t in (8 : ℝ)..Tv, -(-288 / t ^ 4) * ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤
            ∫ t in (8 : ℝ)..Tv, (288 / t ^ 4) * (t ^ 2 / 50 + 8) := by
          refine intervalIntegral.integral_mono_on hTv8 ?_ (hrhs_cont.intervalIntegrable_of_Icc hTv8) fun t ht => ?_
          · have hfn : (fun t : ℝ => -(-288 / t ^ 4) * ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) =
                ∑ ρ ∈ ZT, fun t : ℝ => (-(-288 / t ^ 4)) * (if |ρ.im| ≤ t then m ρ else 0) := by
              ext t; simp [Finset.sum_filter, Finset.mul_sum]
            rw [hfn]
            refine IntervalIntegrable.sum ZT fun ρ hρ => ?_
            let c : ℝ := max 8 |ρ.im|
            have hγb : |ρ.im| ≤ Tv := ((hZT ρ).mp hρ).2.2.1
            have h1 : IntervalIntegrable (fun t : ℝ => -(-288 / t ^ 4) * (if |ρ.im| ≤ t then m ρ else 0)) volume 8 c := by
              rcases le_or_gt |ρ.im| 8 with hle | hlt
              · rw [show c = 8 from max_eq_left hle]
              · rw [show c = |ρ.im| from max_eq_right hlt.le]
                have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 8 |ρ.im| →
                    (0 : ℝ) = -(-288 / t ^ 4) * (if |ρ.im| ≤ t then m ρ else 0) := by
                  have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
                  filter_upwards [hne] with t ht hmem
                  rw [Set.uIoc_of_le hlt.le] at hmem
                  simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
                exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
            have h2 : IntervalIntegrable (fun t : ℝ => -(-288 / t ^ 4) * (if |ρ.im| ≤ t then m ρ else 0)) volume c Tv := by
              have hcont : ContinuousOn (fun t : ℝ => -(-288 / t ^ 4) * m ρ) (Set.Icc c Tv) :=
                ((continuousOn_const.div (continuousOn_pow 4) fun t ht => pow_ne_zero 4 (by linarith [le_max_left (8 : ℝ) |ρ.im|, ht.1])).neg).mul continuousOn_const
              exact (hcont.intervalIntegrable_of_Icc (max_le hTv8 hγb)).congr fun t ht => by
                rw [Set.uIoc_of_le (max_le hTv8 hγb)] at ht
                rw [ite_eq_left ((le_max_right 8 |ρ.im|).trans ht.1.le)]
            exact h1.trans h2
          · have h288 : -(-288 / t ^ 4) = 288 / t ^ 4 := by ring
            rw [h288]
            exact mul_le_mul_of_nonneg_left (hS_ub t ht) (by positivity)
        have heval : (∫ t in (8 : ℝ)..Tv, (288 / t ^ 4) * (t ^ 2 / 50 + 8)) =
            (-288 / (50 * Tv) - 768 / Tv ^ 3) - (-288 / (50 * (8 : ℝ)) - 768 / (8 : ℝ) ^ 3) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -288 / (50 * t) - 768 / t ^ 3)
            (fun t ht => ?_) (hrhs_cont.intervalIntegrable_of_Icc hTv8)
          rw [Set.uIcc_of_le hTv8] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have h50t : 50 * t ≠ 0 := by linarith [ht.1]
          have hd1 := (hasDerivAt_const t (-288 : ℝ)).div ((hasDerivAt_id' t).const_mul 50) h50t
          have hd2 := (hasDerivAt_const t (768 : ℝ)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
          convert hd1.sub hd2 using 1; field_simp [ht0]; ring
        have hTv_pos : 0 < Tv := by linarith
        have hpos1 : 0 ≤ 288 / (50 * Tv) := by positivity
        have hpos2 : 0 ≤ 768 / Tv ^ 3 := by positivity
        have hneg_hi : -288 / (50 * Tv) - 768 / Tv ^ 3 ≤ 0 := by
          have : -288 / (50 * Tv) - 768 / Tv ^ 3 = -(288 / (50 * Tv) + 768 / Tv ^ 3) := by ring
          linarith
        linarith
      linarith [hle96, hibp, hSTv, hint_ub, mul_nonneg (show (0 : ℝ) ≤ 96 / (8 : ℝ) ^ 3 by norm_num) hS8_nn]
    calc ∑ z ∈ S, Lfn z = ∑ z ∈ Ufin, Lfn z := hS_U
      _ ≤ ∑ z ∈ ZT, Lfn z := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hL0 _
      _ ≤ 27 + 21 := by linarith [hsplit_ZT, hpart1, hpart2]
      _ = 48 := by norm_num
  exact ⟨summable_of_sum_le hL0 hLsum_fin, Real.tsum_le_of_sum_le hL0 hLsum_fin⟩

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
lemma smoothed_explicit_sharp_one (hGRH : GRHHyp) {x δ T : ℝ}
    (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (hT : 2 ≤ T) :
    let χ1 : DirichletCharacter ℂ 1 := 1
    ∃ Z : Finset ℂ,
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ1.LFunction z = 0) ∧
      ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ1 (n : ZMod 1)) -
        ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) +
        ∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
          (50 + 5 * (Real.log x + δ - 1 / 8)) := by
  classical
  intro χ1
  have hχ1 : χ1.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  obtain ⟨hLower, hLower_le⟩ := tsum_lowerReference_one_le hGRH
  dsimp only at hLower hLower_le
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ1 T
  refine ⟨Z, hZ, ?_⟩
  let H := goldbachWindow x δ
  let F := upperReference x δ
  let L := criticalWeighted χ1 lowerReference
  let U (z : ℂ) := if T < |z.im| then criticalWeighted χ1 F z else 0
  let V (z : ℂ) := if z ∈ Z then ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z else 0
  let A := 4 * Real.sqrt x * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU (z : ℂ) (hz : ‖U z‖ ≠ 0) : z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ1.LFunction z : ℝ) / |z.im| ^ 3) := by
    have hTz : T < |z.im| := by by_contra h; exact hz (by dsimp [U]; rw [ite_eq_right h, norm_zero])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0 := by
      by_contra h
      exact hz (by dsimp [U, criticalWeighted]; rw [ite_eq_left hTz, ite_eq_right h, norm_zero])
    have hRe := re_eq_half_of_grh hGRH hχ1 hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hF : ‖F z‖ ≤ A / |z.im| ^ 3 := by
      have h := norm_upperReference_le_cube (by linarith : 0 < x) hδ hRe hi
      simpa only [F, A, upperReference, div_div] using h
    dsimp only [U]
    rw [ite_eq_left hTz, criticalWeighted, ite_eq_left hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbound⟩ := primitive_tsum_tail_norm_bound χ1 hχ1 hT hA (fun z => ‖U z‖)
    (fun _ => norm_nonneg _) hU
  have hVzero (z : ℂ) (hz : z ∉ Z) : V z = 0 := ite_eq_right hz
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) hVzero
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z := by
    rw [tsum_eq_sum hVzero]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  have hlap_gw : ∀ z : ℂ, z ≠ 0 → laplaceTransform H z = upperReference x δ z - lowerReference z := by
    intro z hz
    change laplace (difference (Real.log x) δ (3 / 8) (1 / 4)) z = _
    rw [laplace_difference hδ (by norm_num) hz, sub_div, upperReference, lowerReference,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith : x ≠ 0)),
      ← Complex.ofReal_log (by linarith : 0 ≤ x)]
  have hsplit (z : ℂ) : dirichletCriticalZeroTerm χ1 (laplaceTransform H) z = V z + U z - L z := by
    have hcw : dirichletCriticalZeroTerm χ1 (laplaceTransform H) z = criticalWeighted χ1 (laplaceTransform H) z := by
      unfold dirichletCriticalZeroTerm criticalWeighted
      by_cases hIoo : z.re ∈ Set.Ioo (0 : ℝ) 1
      · have han : AnalyticAt ℂ χ1.LFunction z :=
          analyticAt_dirichletL_of_regular_parameter (.inl fun he => by norm_num [he] at hIoo)
        have hm := meromorphicOrderAt_dirichletL_ne_top χ1 z
        rw [han.meromorphicOrderAt_eq] at hm
        have hn : analyticOrderAt χ1.LFunction z ≠ ⊤ := fun ht => by
          rw [ht] at hm; simp at hm
        have hord : dirichletOrder χ1 z = (analyticOrderNatAt χ1.LFunction z : ℤ) := by
          apply WithTop.coe_injective
          rw [dirichletOrder_spec, han.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
          simp
        rw [ite_eq_left hIoo, hord, Int.cast_natCast]
        by_cases hL0 : χ1.LFunction z = 0
        · rw [ite_eq_left ⟨hIoo.1, hIoo.2, hL0⟩]
        · rw [ite_eq_right (fun h => hL0 h.2.2)]
          have hord0 : analyticOrderAt χ1.LFunction z = 0 := han.analyticOrderAt_eq_zero.mpr hL0
          rw [analyticOrderNatAt, hord0]; simp
      · rw [ite_eq_right hIoo, ite_eq_right (fun h => hIoo ⟨h.1, h.2.1⟩)]
    rw [hcw]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0
    · have hz₀ : z ≠ 0 := fun he => by simpa [he] using hRoot.1
      have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      have hL : L z = ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * lowerReference z := by
        simp only [L, criticalWeighted, ite_eq_left hRoot]
      rw [criticalWeighted, ite_eq_left hRoot, hlap_gw z hz₀, hL]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [ite_eq_left (hZz.mpr ht), ite_eq_right (not_lt.mpr ht), add_zero]; dsimp [F]; ring
      · rw [ite_eq_right (fun h => (not_le.mpr ht) (hZz.mp h)), ite_eq_left ht, criticalWeighted, ite_eq_left hRoot, zero_add]
        dsimp [F]; ring
    · have hZz : z ∉ Z := fun hm => by have h := (hZ z).mp hm; exact hRoot ⟨h.1, h.2.1, h.2.2.2⟩
      dsimp only [U, V, L, criticalWeighted]
      rw [ite_eq_right hRoot, ite_eq_right hZz]
      split_ifs <;> ring
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ1 (laplaceTransform H) z) =
      (∑' z, V z) + (∑' z, U z) - (∑' z, L z) := by
    simp_rw [hsplit]
    rw [Summable.tsum_sub (hVsum.add hUsum.of_norm) hLower.of_norm,
      Summable.tsum_add hVsum hUsum.of_norm]
  have he := goldbachWindow_endpoints hx hδ hd
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log x) (c₀ := 3 / 8) (d₀ := 1 / 4) hδ (by norm_num) t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log x + δ) :=
    difference_tsupport hδ (by norm_num) he.1 he.2
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log x + δ) :=
    laplace_difference_cubic_decay hδ (by norm_num) he.1 he.2
  have hab : (1 / 8 : ℝ) ≤ Real.log x + δ := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ1 hcont hsupp hab hDecay (by norm_num)
  rw [ite_eq_left rfl, hlap_gw 1 one_ne_zero, hcrit, hVeq] at hmain
  have hprime := goldbachWindow_mangoldt_sum χ1 hx hδ
  change mangoldtSum χ1 H = _ at hprime
  have hF1 : upperReference x δ 1 = ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) := by
    simp only [upperReference, GoldbachR581.Triangular.mellin, Complex.cpow_one, div_one, mul_one]
    push_cast; rfl
  have hL1 : ‖lowerReference 1‖ ≤ 2 := by
    unfold lowerReference GoldbachR581.Triangular.mellin
    simp only [div_one, mul_one]
    rw [norm_mul, Complex.norm_exp, norm_pow, norm_div, Complex.ofReal_re]
    have he1 : Real.exp (3 / 8) ≤ 3 / 2 := by
      have h := Real.exp_bound (x := (3 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith [(abs_le.mp h).2]
    have hmel : ‖Complex.exp ((1 / 4 / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 4 / 2) : ℝ) : ℂ)‖ / ‖((1 / 4 : ℝ) : ℂ)‖ ≤ 1.1 := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))),
        Real.norm_of_nonneg (by norm_num)]
      have hp := Real.exp_bound (x := (1 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      have hm := Real.exp_bound (x := -(1 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hp hm
      norm_num at hp hm
      linarith [(abs_le.mp hp).2, (abs_le.mp hm).1]
    have hmel2 : (‖Complex.exp ((1 / 4 / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 4 / 2) : ℝ) : ℂ)‖ / ‖((1 / 4 : ℝ) : ℂ)‖) ^ 2 ≤ 1.21 := by
      have hnn : 0 ≤ ‖Complex.exp ((1 / 4 / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 4 / 2) : ℝ) : ℂ)‖ / ‖((1 / 4 : ℝ) : ℂ)‖ := by positivity
      nlinarith
    nlinarith [Real.exp_pos (3 / 8)]
  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ ≤ 5 * (Real.log x + δ - 1 / 8) := by
    change ‖∑' n, laplace (goldbachWindow x δ) (dirichletTrivialZero χ1 n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp
      (norm_difference_le_one hδ (by norm_num)) (dirichletTrivialZero χ1) fun n => ?_
    simp [dirichletTrivialZero]
  have hprimary : (∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z) =
      ∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [F, upperReference, mellinKernel, GoldbachR581.Triangular.mellin]
    rw [← mul_div_assoc, mul_assoc]
  have hsm_eq : ∀ w : ℝ, smoothPhi δ w = window δ w := fun _ => rfl
  simp_rw [hsm_eq]
  rw [← hprime, hprimary, hmain, hF1]
  have hfinalTail : A * (8 * (Real.log ((1 : ℕ) * T) + 6) / T ^ 2) =
      32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) := by
    dsimp [A]; simp only [Nat.cast_one, one_mul]; field_simp [hδ.ne', (show T ≠ 0 by linarith)]; ring
  rw [show ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) - lowerReference 1 -
      (∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)) -
      ((∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z) + (∑' z, U z) - (∑' z, L z)) -
      ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) +
      (∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z) =
      -(∑' z, U z) + ((∑' z, L z) - lowerReference 1 - ∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)) by abel]
  apply (norm_add_le _ _).trans
  rw [norm_neg, ← hfinalTail]
  refine add_le_add ((norm_tsum_le_tsum_norm hUsum).trans hUbound) ?_
  have h1 : ‖(∑' z : ℂ, L z) - lowerReference 1 - ∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ ≤
      ‖∑' z : ℂ, L z‖ + ‖lowerReference 1‖ + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ := by
    calc ‖(∑' z : ℂ, L z) - lowerReference 1 - ∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖
        ≤ ‖(∑' z : ℂ, L z) - lowerReference 1‖ + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ := norm_sub_le _ _
      _ ≤ (‖∑' z : ℂ, L z‖ + ‖lowerReference 1‖) + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ := by
          exact add_le_add (norm_sub_le _ _) le_rfl
  have h2 : ‖∑' z : ℂ, L z‖ ≤ 48 := (norm_tsum_le_tsum_norm hLower).trans hLower_le
  linarith

/-! ### Part 4B: 4-pole grid majorant and closed-form Stieltjes tail bounds -/

def H_poles (t : ℝ) : ℝ :=
  (1227 / 1000 : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) +
  (573 / 1000 : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + t ^ 2)) +
  (937 / 1000 : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + t ^ 2)) +
  (1747 / 1000 : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + t ^ 2))

private def H_lo (m : ℕ) : ℕ :=
  920250000000000 / (562500 + m * m) +
  1432500000000000 / (6250000 + m * m) +
  7027500000000000 / (56250000 + m * m) +
  86476500000000000 / (2450250000 + m * m)

private def gridStepOk (m1 m2 : ℕ) : Bool :=
  decide (m1 ≤ m2 ∧ 10 ^ 24 ≤ H_lo m2 * H_lo m2 * (250000 + m1 * m1))

private def gridChainOk : ℕ → List ℕ → Bool
  | m1, [] => decide (60000 ≤ m1)
  | m1, m2 :: rest => gridStepOk m1 m2 && gridChainOk m2 rest

private def gridPts : List ℕ :=
  [93, 144, 193, 244, 299, 358, 421, 487, 556, 627, 699, 771, 842, 911, 978, 1043,
   1106, 1166, 1224, 1280, 1333, 1385, 1435, 1483, 1529, 1574, 1618, 1660, 1701, 1741,
   1780, 1818, 1856, 1893, 1929, 1965, 2000, 2035, 2069, 2103, 2137, 2170, 2203, 2236,
   2269, 2302, 2335, 2368, 2401, 2434, 2467, 2500, 2533, 2566, 2599, 2633, 2667, 2701,
   2736, 2771, 2807, 2843, 2880, 2917, 2955, 2994, 3033, 3073, 3114, 3156, 3199, 3243,
   3288, 3334, 3382, 3431, 3481, 3533, 3586, 3641, 3698, 3757, 3818, 3881, 3946, 4014,
   4084, 4157, 4233, 4312, 4394, 4479, 4568, 4660, 4756, 4856, 4960, 5068, 5180, 5296,
   5417, 5542, 5671, 5805, 5943, 6085, 6231, 6381, 6534, 6691, 6851, 7013, 7178, 7345,
   7513, 7683, 7854, 8025, 8196, 8367, 8538, 8709, 8879, 9048, 9216, 9383, 9549, 9713,
   9876, 10037, 10197, 10356, 10513, 10669, 10824, 10978, 11131, 11284, 11436, 11588,
   11739, 11890, 12042, 12194, 12347, 12501, 12656, 12812, 12970, 13130, 13293, 13459,
   13628, 13801, 13978, 14160, 14348, 14542, 14744, 14954, 15173, 15403, 15645, 15901,
   16173, 16463, 16774, 17110, 17474, 17872, 18309, 18793, 19332, 19938, 20626, 21412,
   22319, 23374, 24611, 26067, 27783, 29796, 32130, 34777, 37689, 40768, 43882, 46888,
   49663, 52123, 54229, 55979, 57399, 58529, 59415, 60000]

private lemma grid_check_true : gridChainOk 0 gridPts = true := by decide +kernel

lemma grid_majorant_ok {t : ℝ} (ht0 : 0 ≤ t) (ht60 : t ≤ 60) :
    1 / Real.sqrt (1 / 4 + t ^ 2) ≤ H_poles t := by
  have hdiv : ∀ (N D : ℕ), 0 < D → ((N / D : ℕ) : ℝ) / (10 ^ 9 : ℝ) ≤ (N : ℝ) / ((10 ^ 9 : ℝ) * (D : ℝ)) := by
    intro N D hD
    have h1 : ((N / D : ℕ) : ℝ) * (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N D
    have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hH_lo : ∀ m : ℕ, (H_lo m : ℝ) / (10 ^ 9 : ℝ) ≤ H_poles ((m : ℝ) / 1000) := by
    intro m
    unfold H_lo H_poles
    push_cast
    rw [add_div, add_div, add_div]
    have h1 := hdiv 920250000000000 (562500 + m * m) (by positivity)
    have h2 := hdiv 1432500000000000 (6250000 + m * m) (by positivity)
    have h3 := hdiv 7027500000000000 (56250000 + m * m) (by positivity)
    have h4 := hdiv 86476500000000000 (2450250000 + m * m) (by positivity)
    have he1 : (920250000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((562500 + m * m : ℕ) : ℝ)) =
        (1227 / 1000 : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    have he2 : (1432500000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((6250000 + m * m : ℕ) : ℝ)) =
        (573 / 1000 : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    have he3 : (7027500000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((56250000 + m * m : ℕ) : ℝ)) =
        (937 / 1000 : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    have he4 : (86476500000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((2450250000 + m * m : ℕ) : ℝ)) =
        (1747 / 1000 : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    push_cast at h1 h2 h3 h4 he1 he2 he3 he4
    linarith
  have hH_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → H_poles y ≤ H_poles x := by
    intro x y hx hxy
    unfold H_poles
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    gcongr
  have hstep_sound : ∀ {m1 m2 : ℕ}, gridStepOk m1 m2 = true →
      (m1 : ℝ) / 1000 ≤ t → t ≤ (m2 : ℝ) / 1000 → 1 / Real.sqrt (1 / 4 + t ^ 2) ≤ H_poles t := by
    intro m1 m2 hok h1 h2
    simp only [gridStepOk, decide_eq_true_eq] at hok
    have hsq1 : ((m1 : ℝ) / 1000) ^ 2 ≤ t ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m1]
    have hsqrt_le : 1 / Real.sqrt (1 / 4 + t ^ 2) ≤ 1 / Real.sqrt (1 / 4 + ((m1 : ℝ) / 1000) ^ 2) := by
      gcongr
    have hmid : 1 / Real.sqrt (1 / 4 + ((m1 : ℝ) / 1000) ^ 2) ≤ (H_lo m2 : ℝ) / (10 ^ 9 : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq_ineq : (1 : ℝ) ^ 2 ≤ ((H_lo m2 : ℝ) / (10 ^ 9 : ℝ) * Real.sqrt (1 / 4 + ((m1 : ℝ) / 1000) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hnat : (10 ^ 24 : ℝ) ≤ (H_lo m2 : ℝ) * (H_lo m2 : ℝ) * (250000 + (m1 : ℝ) * (m1 : ℝ)) := by
          exact_mod_cast hok.2
        have hident : ((H_lo m2 : ℝ) / (10 ^ 9 : ℝ)) ^ 2 * (1 / 4 + ((m1 : ℝ) / 1000) ^ 2) =
            ((H_lo m2 : ℝ) * (H_lo m2 : ℝ) * (250000 + (m1 : ℝ) * (m1 : ℝ))) / (10 ^ 24 : ℝ) := by
          ring
        rw [hident, one_pow, le_div_iff₀ (by norm_num)]
        linarith
      nlinarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) (H_lo m2)) (by norm_num : (0 : ℝ) ≤ 10 ^ 9))
        (Real.sqrt_nonneg (1 / 4 + ((m1 : ℝ) / 1000) ^ 2))]
    exact hsqrt_le.trans (hmid.trans ((hH_lo m2).trans (hH_anti ht0 h2)))
  have hind : ∀ (l : List ℕ) (m1 : ℕ), gridChainOk m1 l = true →
      (m1 : ℝ) / 1000 ≤ t → (l = [] → (m1 : ℝ) / 1000 < t) → 1 / Real.sqrt (1 / 4 + t ^ 2) ≤ H_poles t := by
    intro l
    induction l with
    | nil =>
      intro m1 hok _ hlt
      simp only [gridChainOk, decide_eq_true_eq] at hok
      have h60 : (60 : ℝ) ≤ (m1 : ℝ) / 1000 := by
        have : (60000 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hok
        linarith
      linarith [hlt rfl]
    | cons m2 rest ih =>
      intro m1 hok hlo _
      simp only [gridChainOk, Bool.and_eq_true] at hok
      rcases le_or_gt t ((m2 : ℝ) / 1000) with hle | hgt
      · exact hstep_sound hok.1 hlo hle
      · exact ih m2 hok.2 hgt.le (fun _ => hgt)
  exact hind gridPts 0 grid_check_true (by simpa using ht0) (by intro h; simp [gridPts] at h)

private def nLower (q : ℕ) (t : ℝ) : ℝ :=
  (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) -
    0.35 * Real.log ((q : ℝ) * t) - 6.5

lemma stieltjes_nCount_bounds {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {a b T : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'c : ContinuousOn g' (Set.Icc a b))
    (hgnn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) (hg'np : ∀ t ∈ Set.Icc a b, g' t ≤ 0) :
    (-g a * (0.7 * Real.log ((q : ℝ) * a) + 13) +
      ∫ t in a..b, g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t)) ≤
      ∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b), (analyticOrderNatAt χ.LFunction ρ : ℝ) * g |ρ.im| ∧
    (∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b), (analyticOrderNatAt χ.LFunction ρ : ℝ) * g |ρ.im|) ≤
      g a * (0.7 * Real.log ((q : ℝ) * a) + 13) +
      ∫ t in a..b, g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) := by
  classical
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let Zb : Finset ℂ := Z.filter (fun ρ => |ρ.im| ≤ b)
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  have hflt : Zb.filter (fun ρ => a < |ρ.im|) = Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b) := by
    ext ρ; simp only [Zb, Finset.mem_filter]; tauto
  have hibp := stieltjes_ibp_sum Zb m hab (fun ρ hρ => (Finset.mem_filter.mp hρ).2) hg hg'c
  rw [hflt] at hibp
  dsimp only at hibp
  have hS_bnds : ∀ t ∈ Set.Icc a b,
      nLower q t ≤ (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) ∧
      (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤ nUpper q t := by
    intro t ht
    obtain ⟨Zt, hZt, hZt_cnt⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ t (by linarith [ht.1])
    have hZt_eq : Zb.filter (fun ρ => |ρ.im| ≤ t) = Zt := by
      ext ρ; simp only [Zb, Finset.mem_filter, hZ, hZt]
      exact ⟨fun ⟨⟨⟨h0, h1, _, hz⟩, _⟩, hle⟩ => ⟨h0, h1, hle, hz⟩,
        fun ⟨h0, h1, hle, hz⟩ => ⟨⟨⟨h0, h1, hle.trans (ht.2.trans hbT), hz⟩, hle.trans ht.2⟩, hle⟩⟩
    rw [hZt_eq]
    have hcast : ∑ ρ ∈ Zt, m ρ = ((∑ ρ ∈ Zt, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
      dsimp [m]; push_cast; rfl
    rw [hcast]
    have habs := abs_le.mp hZt_cnt
    unfold nLower nUpper
    constructor <;> linarith
  have hS_int : IntervalIntegrable (fun t : ℝ => (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) volume a b := by
    have hfn : (fun t : ℝ => (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) =
        ∑ ρ ∈ Zb, fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
      ext t; simp [Finset.sum_filter, Finset.mul_sum]
    rw [hfn]
    refine IntervalIntegrable.sum Zb fun ρ hρ => ?_
    let c : ℝ := max a |ρ.im|
    have hγb : |ρ.im| ≤ b := (Finset.mem_filter.mp hρ).2
    have h1 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a c := by
      rcases le_or_gt |ρ.im| a with hle | hlt
      · rw [show c = a from max_eq_left hle]
      · rw [show c = |ρ.im| from max_eq_right hlt.le]
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a |ρ.im| →
            (0 : ℝ) = (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
          have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le hlt.le] at hmem
          simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
        exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
    have h2 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume c b := by
      have hsub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_max_left _ _) le_rfl
      have hcont : ContinuousOn (fun t : ℝ => (-g' t) * m ρ) (Set.Icc c b) :=
        (hg'c.mono hsub).neg.mul continuousOn_const
      exact (hcont.intervalIntegrable_of_Icc (max_le hab hγb)).congr fun t ht => by
        rw [Set.uIoc_of_le (max_le hab hγb)] at ht
        rw [ite_eq_left ((le_max_right a |ρ.im|).trans ht.1.le)]
    exact h1.trans h2
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hlog_main : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r : ℝ => (r / Real.pi) * Real.log ((q : ℝ) * r / (2 * Real.pi * Real.exp 1)))
        ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi))) t := by
    intro t ht
    have h1 : HasDerivAt (fun r : ℝ => r / Real.pi) (1 / Real.pi) t := (hasDerivAt_id' t).div_const Real.pi
    have h2 : HasDerivAt (fun r : ℝ => Real.log ((q : ℝ) * r / (2 * Real.pi * Real.exp 1))) (1 / t) t := by
      have hd := (((hasDerivAt_id' t).const_mul (q : ℝ)).div_const (2 * Real.pi * Real.exp 1)).log (by positivity)
      convert hd using 1
      field_simp [hq0.ne', ht.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    have h3 := h1.mul h2
    convert h3 using 1
    have hlog_eq : Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) =
        Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi) - 1 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [hlog_eq]
    field_simp [ht.ne', Real.pi_ne_zero]; ring
  have hlog_err : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r : ℝ => 0.35 * Real.log ((q : ℝ) * r)) (0.35 / t) t := by
    intro t ht
    have hd := (((hasDerivAt_id' t).const_mul (q : ℝ)).log (by positivity)).const_mul (0.35 : ℝ)
    convert hd using 1
    field_simp [hq0.ne', ht.ne']
  have hN_up_d : ∀ t ∈ Set.Icc a b,
      HasDerivAt (nUpper q) ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold nUpper
    simpa using ((hlog_main t ht0).add (hlog_err t ht0)).add_const (6.5 : ℝ)
  have hN_lo_d : ∀ t ∈ Set.Icc a b,
      HasDerivAt (nLower q) ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold nLower
    simpa using ((hlog_main t ht0).sub (hlog_err t ht0)).sub_const (6.5 : ℝ)
  have hN_up_cont : ContinuousOn (nUpper q) (Set.Icc a b) := fun t ht => (hN_up_d t ht).continuousAt.continuousWithinAt
  have hN_lo_cont : ContinuousOn (nLower q) (Set.Icc a b) := fun t ht => (hN_lo_d t ht).continuousAt.continuousWithinAt
  have hlog_cont : ContinuousOn (fun t : ℝ => Real.log ((q : ℝ) * t)) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).log fun t ht => by
      change (q : ℝ) * t ≠ 0
      have : 0 < t := by linarith [ht.1]
      positivity
  have hinv_cont : ContinuousOn (fun t : ℝ => 0.35 / t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1]
  have hN_up'_cont : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) (Set.Icc a b) :=
    (continuousOn_const.mul (hlog_cont.sub continuousOn_const)).add hinv_cont
  have hN_lo'_cont : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) (Set.Icc a b) :=
    (continuousOn_const.mul (hlog_cont.sub continuousOn_const)).sub hinv_cont
  have hftc_parts : ∀ (N N' : ℝ → ℝ),
      (∀ t ∈ Set.Icc a b, HasDerivAt N (N' t) t) → ContinuousOn N (Set.Icc a b) → ContinuousOn N' (Set.Icc a b) →
      (∫ t in a..b, (-g' t) * N t) = g a * N a - g b * N b + ∫ t in a..b, g t * N' t := by
    intro N N' hNd hNc hN'c
    have h1 : IntervalIntegrable (fun t => g' t * N t) volume a b := (hg'c.mul hNc).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun t => g t * N' t) volume a b := (hg_cont.mul hN'c).intervalIntegrable_of_Icc hab
    have hftc : (∫ t in a..b, (g' t * N t + g t * N' t)) = g b * N b - g a * N a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g t * N t) (fun t ht => ?_) (h1.add h2)
      rw [Set.uIcc_of_le hab] at ht
      exact (hg t ht).mul (hNd t ht)
    rw [intervalIntegral.integral_add h1 h2] at hftc
    have hneg : (∫ t in a..b, (-g' t) * N t) = -(∫ t in a..b, g' t * N t) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
    linarith
  have hdiff_a : nUpper q a - nLower q a = 0.7 * Real.log ((q : ℝ) * a) + 13 := by
    unfold nUpper nLower; ring
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hga_nn : 0 ≤ g a := hgnn a ha_mem
  have hgb_nn : 0 ≤ g b := hgnn b hb_mem
  have hSa := hS_bnds a ha_mem
  have hSb := hS_bnds b hb_mem
  have hibp' : ∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b),
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * g |ρ.im| =
      g b * (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ b), m ρ) -
      g a * (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ a), m ρ) +
      ∫ t in a..b, (-g' t) * (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) := hibp
  constructor
  · have hmono_lo : (∫ t in a..b, (-g' t) * nLower q t) ≤
        ∫ t in a..b, (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ := by
      refine intervalIntegral.integral_mono_on hab ((hg'c.neg.mul hN_lo_cont).intervalIntegrable_of_Icc hab) hS_int fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hS_bnds t ht).1 (by linarith [hg'np t ht])
    have hparts_lo := hftc_parts (nLower q) _ hN_lo_d hN_lo_cont hN_lo'_cont
    have hb1 : g b * nLower q b ≤ g b * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ b), m ρ :=
      mul_le_mul_of_nonneg_left hSb.1 hgb_nn
    have ha1 : g a * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ a), m ρ ≤ g a * nUpper q a :=
      mul_le_mul_of_nonneg_left hSa.2 hga_nn
    have hga_diff : g a * (nUpper q a - nLower q a) = g a * (0.7 * Real.log ((q : ℝ) * a) + 13) := by rw [hdiff_a]
    linarith only [hibp', hmono_lo, hparts_lo, hb1, ha1, hga_diff]
  · have hmono_hi : (∫ t in a..b, (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤
        ∫ t in a..b, (-g' t) * nUpper q t := by
      refine intervalIntegral.integral_mono_on hab hS_int ((hg'c.neg.mul hN_up_cont).intervalIntegrable_of_Icc hab) fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hS_bnds t ht).2 (by linarith [hg'np t ht])
    have hparts_hi := hftc_parts (nUpper q) _ hN_up_d hN_up_cont hN_up'_cont
    have hb1 : g b * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ b), m ρ ≤ g b * nUpper q b :=
      mul_le_mul_of_nonneg_left hSb.2 hgb_nn
    have ha1 : g a * nLower q a ≤ g a * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ a), m ρ :=
      mul_le_mul_of_nonneg_left hSa.1 hga_nn
    have hga_diff : g a * (nUpper q a - nLower q a) = g a * (0.7 * Real.log ((q : ℝ) * a) + 13) := by rw [hdiff_a]
    linarith only [hibp', hmono_hi, hparts_hi, hb1, ha1, hga_diff]

lemma tail_w_optionD_stieltjes_eval {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {U T : ℝ} (hU : 10000 ≤ U) (hUT : 7 / 5 * U ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    let aU : ℝ := 7 / 5 * U
    let Aq : ℝ := (Real.log (q : ℝ) - Real.log (2 * Real.pi)) / Real.pi
    let B : ℝ := 1 / Real.pi
    let gL : ℝ → ℝ := fun t => 1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 45 : ℝ) * t ^ 3 / U ^ 4
    let gR : ℝ → ℝ := fun t => U ^ 2 / t ^ 3
    let FL : ℝ → ℝ := fun t =>
      Aq * (Real.log t - (83 / 500 : ℝ) * t ^ 2 / U ^ 2 + (1 / 90 : ℝ) * t ^ 4 / U ^ 4) +
      B * ((Real.log t) ^ 2 / 2 - (83 / 500 : ℝ) * (t ^ 2 / U ^ 2) * (Real.log t - 1 / 2) +
           (1 / 90 : ℝ) * (t ^ 4 / U ^ 4) * (Real.log t - 1 / 4)) +
      0.35 * (-1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 135 : ℝ) * t ^ 3 / U ^ 4)
    let FR : ℝ → ℝ := fun t =>
      U ^ 2 * (-Aq / (2 * t ^ 2) - B * (Real.log t + 1 / 2) / (2 * t ^ 2) - 0.35 / (3 * t ^ 3))
    ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (if |ρ.im| ≤ aU then
        (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
       else U ^ 2 / |ρ.im| ^ 3) ≤
      gL 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) + (FL aU - FL 60) +
      gR aU * (0.7 * Real.log ((q : ℝ) * aU) + 13) + (FR T - FR aU) := by
  classical
  intro aU Aq B gL gR FL FR
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hU0 : 0 < U := by linarith
  have h60aU : (60 : ℝ) ≤ aU := by dsimp [aU]; linarith
  have haU0 : 0 < aU := by dsimp [aU]; linarith
  have hT0 : 0 < T := by linarith
  let gL' : ℝ → ℝ := fun t => -1 / t ^ 2 - (83 / 250 : ℝ) / U ^ 2 + (2 / 15 : ℝ) * t ^ 2 / U ^ 4
  let gR' : ℝ → ℝ := fun t => -3 * U ^ 2 / t ^ 4
  have hsplit_sum :
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
        (if |ρ.im| ≤ aU then (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
         else U ^ 2 / |ρ.im| ^ 3) =
      (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im| ∧ |ρ.im| ≤ aU), (analyticOrderNatAt χ.LFunction ρ : ℝ) * gL |ρ.im|) +
      (∑ ρ ∈ Z.filter (fun ρ => aU < |ρ.im| ∧ |ρ.im| ≤ T), (analyticOrderNatAt χ.LFunction ρ : ℝ) * gR |ρ.im|) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Z.filter (fun ρ => 60 < |ρ.im|)) (fun ρ => |ρ.im| ≤ aU)]
    congr 1
    · rw [Finset.filter_filter]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hle := (Finset.mem_filter.mp hρ).2.2
      have hgt := (Finset.mem_filter.mp hρ).2.1
      rw [ite_eq_left hle]
      dsimp [gL]
      have ht0 : |ρ.im| ≠ 0 := by linarith
      field_simp [ht0, hU0.ne']; norm_num; ring
    · have hfilt : (Z.filter (fun ρ => 60 < |ρ.im|)).filter (fun ρ => ¬ |ρ.im| ≤ aU) =
          Z.filter (fun ρ => aU < |ρ.im| ∧ |ρ.im| ≤ T) := by
        ext ρ; simp only [Finset.mem_filter, not_le]
        constructor
        · intro ⟨⟨hρZ, _⟩, hgt⟩; exact ⟨hρZ, hgt, ((hZ ρ).mp hρZ).2.2.1⟩
        · intro ⟨hρZ, hgt, _⟩; exact ⟨⟨hρZ, by linarith⟩, hgt⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hgt := (Finset.mem_filter.mp hρ).2.1
      rw [ite_eq_right (not_le.mpr hgt)]
  have hgL_d : ∀ t ∈ Set.Icc (60 : ℝ) aU, HasDerivAt gL (gL' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht0
    have h2 := ((hasDerivAt_id' t).const_mul (83 / 250 : ℝ)).div_const (U ^ 2)
    have h3 := ((hasDerivAt_pow 3 t).const_mul (2 / 45 : ℝ)).div_const (U ^ 4)
    convert (h1.sub h2).add h3 using 1
    dsimp [gL']; field_simp [ht0, hU0.ne']; ring
  have hgL'_c : ContinuousOn gL' (Set.Icc (60 : ℝ) aU) :=
    ((continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])).sub
      continuousOn_const).add ((continuousOn_const.mul (continuousOn_pow 2)).div_const _)
  have hgL_nn : ∀ t ∈ Set.Icc (60 : ℝ) aU, 0 ≤ gL t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htu : t ^ 2 ≤ (49 / 25 : ℝ) * U ^ 2 := by
      have : t ≤ 7 / 5 * U := ht.2
      nlinarith
    have h1 : (83 / 250 : ℝ) * t / U ^ 2 ≤ (83 / 250 : ℝ) * (49 / 25 : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
    have h1b : (83 / 250 : ℝ) * (49 / 25 : ℝ) / t ≤ 1 / t :=
      div_le_div_of_nonneg_right (by norm_num) ht0.le
    have h2 : 0 ≤ (2 / 45 : ℝ) * t ^ 3 / U ^ 4 := by positivity
    dsimp [gL]; linarith
  have hgL'_np : ∀ t ∈ Set.Icc (60 : ℝ) aU, gL' t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htu : t ^ 2 ≤ (49 / 25 : ℝ) * U ^ 2 := by
      have : t ≤ 7 / 5 * U := ht.2
      nlinarith
    have h1 : (2 / 15 : ℝ) * t ^ 2 / U ^ 4 ≤ (2 / 15 : ℝ) * (49 / 25 : ℝ) / U ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hU0 2]
    have h2 : (25 / 49 : ℝ) / U ^ 2 ≤ 1 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2' : -1 / t ^ 2 ≤ -(25 / 49 : ℝ) / U ^ 2 := by rw [neg_div, neg_div]; linarith
    dsimp [gL']
    have h3 : -(25 / 49 : ℝ) / U ^ 2 - (83 / 250 : ℝ) / U ^ 2 + (2 / 15 : ℝ) * (49 / 25 : ℝ) / U ^ 2 ≤ 0 := by
      have : -(25 / 49 : ℝ) / U ^ 2 - (83 / 250 : ℝ) / U ^ 2 + (2 / 15 : ℝ) * (49 / 25 : ℝ) / U ^ 2 =
          (-(25 / 49 : ℝ) - 83 / 250 + (2 / 15) * (49 / 25)) / U ^ 2 := by ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith
  have hgR_d : ∀ t ∈ Set.Icc aU T, HasDerivAt gR (gR' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (hasDerivAt_const t (U ^ 2)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
    convert h1 using 1
    dsimp [gR']; field_simp [ht0]; ring
  have hgR'_c : ContinuousOn gR' (Set.Icc aU T) :=
    continuousOn_const.div (continuousOn_pow 4) fun t ht => pow_ne_zero 4 (by linarith [ht.1])
  have hgR_nn : ∀ t ∈ Set.Icc aU T, 0 ≤ gR t := fun t ht => by
    dsimp [gR]
    have : 0 < t := by linarith [ht.1]
    positivity
  have hgR'_np : ∀ t ∈ Set.Icc aU T, gR' t ≤ 0 := fun t ht => by
    dsimp [gR']; have : 0 < t := by linarith [ht.1]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg U]) (by positivity)
  have hB1 := (stieltjes_nCount_bounds χ hχ (by norm_num) h60aU hUT Z hZ hgL_d hgL'_c hgL_nn hgL'_np).2
  have hB2 := (stieltjes_nCount_bounds χ hχ (by linarith) hUT le_rfl Z hZ hgR_d hgR'_c hgR_nn hgR'_np).2
  have hFL_int : (∫ t in (60 : ℝ)..aU, gL t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t)) =
      FL aU - FL 60 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FL) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le h60aU] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hd1 : HasDerivAt (fun r : ℝ => Real.log r - (83 / 500 : ℝ) * r ^ 2 / U ^ 2 + (1 / 90 : ℝ) * r ^ 4 / U ^ 4)
          (gL t) t := by
        have ha := ((hasDerivAt_pow 2 t).const_mul (83 / 500 : ℝ)).div_const (U ^ 2)
        have hb := ((hasDerivAt_pow 4 t).const_mul (1 / 90 : ℝ)).div_const (U ^ 4)
        convert (hlogt.sub ha).add hb using 1
        dsimp [gL]; field_simp [ht0.ne', hU0.ne']; ring
      have hd2 : HasDerivAt (fun r : ℝ => (Real.log r) ^ 2 / 2 - (83 / 500 : ℝ) * (r ^ 2 / U ^ 2) * (Real.log r - 1 / 2) +
          (1 / 90 : ℝ) * (r ^ 4 / U ^ 4) * (Real.log r - 1 / 4)) (gL t * Real.log t) t := by
        have ha := ((hlogt.pow 2).div_const 2)
        have hb := (((hasDerivAt_pow 2 t).div_const (U ^ 2)).const_mul (83 / 500 : ℝ)).mul (hlogt.sub_const (1 / 2 : ℝ))
        have hc := (((hasDerivAt_pow 4 t).div_const (U ^ 4)).const_mul (1 / 90 : ℝ)).mul (hlogt.sub_const (1 / 4 : ℝ))
        convert (ha.sub hb).add hc using 1
        dsimp [gL]; field_simp [ht0.ne', hU0.ne']; ring
      have hd3 : HasDerivAt (fun r : ℝ => -1 / r - (83 / 250 : ℝ) * r / U ^ 2 + (2 / 135 : ℝ) * r ^ 3 / U ^ 4)
          (gL t / t) t := by
        have ha := (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id' t) ht0.ne'
        have hb := ((hasDerivAt_id' t).const_mul (83 / 250 : ℝ)).div_const (U ^ 2)
        have hc := ((hasDerivAt_pow 3 t).const_mul (2 / 135 : ℝ)).div_const (U ^ 4)
        convert (ha.sub hb).add hc using 1
        dsimp [gL]; field_simp [ht0.ne', hU0.ne']; ring
      have htot := ((hd1.const_mul Aq).add (hd2.const_mul B)).add (hd3.const_mul (0.35 : ℝ))
      convert htot using 1
      have hlogq : Real.log ((q : ℝ) * t) = Real.log (q : ℝ) + Real.log t := Real.log_mul hq0.ne' ht0.ne'
      rw [hlogq]; dsimp [Aq, B]; ring
    · have hc1 : ContinuousOn gL (Set.Icc 60 aU) := fun t ht => (hgL_d t ht).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) (Set.Icc 60 aU) :=
        (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).log fun t ht => by
          change (q : ℝ) * t ≠ 0
          have ht0 : 0 < t := by linarith only [ht.1]
          positivity).sub continuousOn_const)).add
          (continuousOn_const.div continuousOn_id fun t ht => by linarith only [ht.1])
      exact (hc1.mul hc2).intervalIntegrable_of_Icc h60aU
  have hFR_int : (∫ t in aU..T, gR t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t)) =
      FR T - FR aU := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FR) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hUT] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hd1 := (hasDerivAt_const t (-Aq)).div ((hasDerivAt_pow 2 t).const_mul 2) (by positivity)
      have hd2 := ((hlogt.add_const (1 / 2 : ℝ)).const_mul B).div ((hasDerivAt_pow 2 t).const_mul 2) (by positivity)
      have hd3 := (hasDerivAt_const t (0.35 : ℝ)).div ((hasDerivAt_pow 3 t).const_mul 3) (by positivity)
      have htot := ((hd1.sub hd2).sub hd3).const_mul (U ^ 2)
      convert htot using 1
      have hlogq : Real.log ((q : ℝ) * t) = Real.log (q : ℝ) + Real.log t := Real.log_mul hq0.ne' ht0.ne'
      rw [hlogq]; dsimp [gR, Aq, B]; field_simp [ht0.ne']; ring
    · have hc1 : ContinuousOn gR (Set.Icc aU T) := fun t ht => (hgR_d t ht).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) (Set.Icc aU T) :=
        (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).log fun t ht => by
          change (q : ℝ) * t ≠ 0
          have ht0 : 0 < t := by linarith only [haU0, ht.1]
          positivity).sub continuousOn_const)).add
          (continuousOn_const.div continuousOn_id fun t ht => by linarith only [haU0, ht.1])
      exact (hc1.mul hc2).intervalIntegrable_of_Icc hUT
  rw [hsplit_sum]
  rw [hFL_int] at hB1
  rw [hFR_int] at hB2
  linarith only [hB1, hB2]


end Conjectures.Cuts.Task526cAnalytic
end
