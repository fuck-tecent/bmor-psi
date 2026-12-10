import Mathlib
import Conjectures.Goldbach.Gronwall1913SumOfDivisorsMaximalOrder.Mertens

-- Adapted under Apache-2.0 from shengtongz, lean/Conjectures/Goldbach/Landau1909TotientMinimalOrderExpMinusGamma.lean
-- at c0b0a7cbf9f628b2d827a0a9ae57ea2c4a44245f in CGandGameEngineLearner/goldbach-proofs.
-- Names and dependencies are scoped to the local Gronwall argument.
namespace GronwallDivisorTools

open Finset

private theorem harmonic_tendsto :
    Filter.Tendsto
      (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) -
        Real.log (M : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun M => ?_
  congr 1
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

private theorem tendsto_log_nat :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem primes_Icc_eq_primesLE (N : ℕ) :
    (Finset.Icc 2 N).filter Nat.Prime = Nat.primesLE N := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.two_le, h⟩, hp⟩

private theorem mertens_third :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 3 ≤ N →
        |∏ p ∈ Nat.primesLE N, ((1 : ℝ) - 1 / (p : ℝ)) -
            Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : ℝ)| ≤
          C / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨M, γ, C, hC, hlim, hrest⟩ :=
    mertensEstimates
  have hγ : γ = Real.eulerMascheroniConstant :=
    tendsto_nhds_unique hlim harmonic_tendsto
  refine ⟨C, hC, ?_⟩
  intro N hN
  have h := (hrest N hN).2.2
  rw [hγ] at h
  have hsets :
      @Finset.filter ℕ Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a))
          (Finset.Icc 2 N) =
        Nat.primesLE N := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hpN⟩, hp⟩
      exact ⟨hpN, hp⟩
    · rintro ⟨hpN, hp⟩
      exact ⟨⟨hp.two_le, hpN⟩, hp⟩
  have hprod :
      ∏ p ∈ @Finset.filter ℕ Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a))
          (Finset.Icc 2 N), ((1 : ℝ) - 1 / (p : ℝ)) =
        ∏ p ∈ Nat.primesLE N, ((1 : ℝ) - 1 / (p : ℝ)) := by
    rw [hsets]
  rw [hprod] at h
  simpa [one_div] using h

private theorem totient_real (n : ℕ) :
    (Nat.totient n : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) := by
  have hq := Nat.totient_eq_mul_prod_factors n
  have hr : ((Nat.totient n : ℚ) : ℝ) =
      (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
    rw [hq]
  have hleft : ((Nat.totient n : ℚ) : ℝ) = (Nat.totient n : ℝ) := by
    simp
  rw [hleft] at hr
  rw [hr]
  push_cast
  congr 1
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [inv_eq_one_div]

private theorem factor_bounds {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (1 : ℝ) - 1 / (p : ℝ) ∧ (1 : ℝ) - 1 / (p : ℝ) ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp)
  constructor
  · have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp0).2 hp1
    linarith
  · have : 0 ≤ 1 / (p : ℝ) := div_nonneg zero_le_one hp0.le
    linarith

private theorem loglog_pos_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log 16 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hnR
  have h16 : (1 : ℝ) < Real.log 16 := by
    have hexp : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : Real.log (Real.exp 1) < Real.log 16 :=
      Real.log_lt_log (Real.exp_pos _) hexp
    simpa [Real.log_exp] using this
  have h1 : (1 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le h16 hlog
  exact Real.log_pos h1

set_option maxHeartbeats 2000000 in
private theorem lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, 16 ≤ N0 ∧
      ∀ n : ℕ, N0 ≤ n →
        (Real.exp (-Real.eulerMascheroniConstant) - ε) *
            ((n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          (Nat.totient n : ℝ) := by
  obtain ⟨C, hC, hM⟩ := mertens_third
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0 < E := Real.exp_pos _
  by_cases hsmall : E - ε ≤ 0
  · refine ⟨16, le_rfl, ?_⟩
    intro n hn
    have hll := loglog_pos_of_ge_sixteen hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hdiv : 0 ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_nonneg hn0 hll.le
    have hleft : (E - ε) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsmall hdiv
    exact hleft.trans (Nat.cast_nonneg _)
  · have hEε : 0 < E - ε := lt_of_not_ge hsmall
    let K := (2 * E + 4 * C) / ε
    have hev :
        ∀ᶠ n : ℕ in Filter.atTop,
          16 ≤ n ∧
            (16 : ℝ) ≤ Real.log (n : ℝ) ∧
              (4 : ℝ) ≤ Real.log (Real.log (n : ℝ)) ∧
                K ≤ Real.log (Real.log (n : ℝ)) ∧
                  4 * C / E ≤ Real.log (Real.log (n : ℝ)) ∧
                    C / E + 1 ≤ Real.log (Nat.floor (Real.log (n : ℝ)) : ℝ) := by
      have h1 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ n := Filter.eventually_ge_atTop 16
      have h2 : ∀ᶠ n : ℕ in Filter.atTop, (16 : ℝ) ≤ Real.log (n : ℝ) :=
        tendsto_log_nat.eventually_ge_atTop 16
      have h3 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
        (Real.tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop 4
      have h4 : ∀ᶠ n : ℕ in Filter.atTop, K ≤ Real.log (Real.log (n : ℝ)) :=
        (Real.tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop K
      have h5 : ∀ᶠ n : ℕ in Filter.atTop,
          4 * C / E ≤ Real.log (Real.log (n : ℝ)) :=
        (Real.tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop (4 * C / E)
      have h6 : ∀ᶠ n : ℕ in Filter.atTop,
          C / E + 1 ≤ Real.log (Nat.floor (Real.log (n : ℝ)) : ℝ) := by
        have hfl :
            Filter.Tendsto
              (fun n : ℕ => Real.log (Nat.floor (Real.log (n : ℝ)) : ℝ))
              Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop.2 ?_
          intro b
          have hb := tendsto_log_nat.eventually_ge_atTop (Real.exp (max b 1) + 2)
          filter_upwards [hb] with n hn
          have hlog0 : 0 ≤ Real.log (n : ℝ) := by
            have : (1 : ℝ) ≤ Real.log (n : ℝ) := by
              have : Real.exp (max b 1) + 2 ≥ 2 := by
                have := Real.exp_pos (max b 1)
                linarith
              linarith
            linarith
          have hy : Real.exp (max b 1) + 1 ≤ (Nat.floor (Real.log (n : ℝ)) : ℝ) := by
            have := Nat.lt_floor_add_one (Real.log (n : ℝ))
            linarith
          have hypos : 0 < (Nat.floor (Real.log (n : ℝ)) : ℝ) := by
            have := Real.exp_pos (max b 1)
            linarith
          have : Real.exp (max b 1) ≤ (Nat.floor (Real.log (n : ℝ)) : ℝ) := by
            linarith
          have hlogy : max b 1 ≤ Real.log (Nat.floor (Real.log (n : ℝ)) : ℝ) := by
            rw [← Real.log_exp (max b 1)]
            exact Real.log_le_log (Real.exp_pos _) this
          exact le_trans (le_max_left _ _) hlogy
        exact hfl.eventually_ge_atTop (C / E + 1)
      filter_upwards [h1, h2, h3, h4, h5, h6] with n hn1 hn2 hn3 hn4 hn5 hn6
      exact ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max N1 16, le_max_right _ _, ?_⟩
    intro n hn
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨hn16, hL16, hLL4, hLLK, hLLC, hlogy⟩ := hN1 n hn1
    let L := Real.log (n : ℝ)
    let y := Nat.floor L
    let ell := Real.log (y : ℝ)
    let LL := Real.log L
    let δ := L / ((y : ℝ) * Real.log ((y : ℝ) + 1))
    have hL0 : 0 ≤ L := by linarith
    have hy_le : (y : ℝ) ≤ L := Nat.floor_le hL0
    have hy_gt : L - 1 < (y : ℝ) := by
      have := Nat.lt_floor_add_one L
      linarith
    have hy4 : 4 ≤ y := by
      have : (3 : ℝ) < (y : ℝ) := by linarith
      exact_mod_cast (show (3 : ℝ) < y from this)
    have hy3 : 3 ≤ y := le_trans (by decide : 3 ≤ 4) hy4
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (le_trans (by decide : 1 ≤ 4) hy4)
    have hypos : (0 : ℝ) < y := by linarith
    have hyhalf : L / 2 ≤ (y : ℝ) := by
      have : L / 2 ≤ L - 1 := by linarith
      linarith
    have hellpos : 0 < ell := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    have hell_le : ell ≤ LL := by
      apply Real.log_le_log hypos
      exact hy_le
    have hLLpos : 0 < LL := by linarith
    have hy1log : LL ≤ Real.log ((y : ℝ) + 1) := by
      have : L < (y : ℝ) + 1 := Nat.lt_floor_add_one L
      have hLpos : 0 < L := by linarith
      have := Real.log_le_log hLpos this.le
      exact this
    have hy1logpos : 0 < Real.log ((y : ℝ) + 1) := lt_of_lt_of_le hLLpos hy1log
    have hδ0 : 0 ≤ δ := by
      apply div_nonneg hL0
      exact mul_nonneg hypos.le hy1logpos.le
    have hδle : δ ≤ 2 / LL := by
      have hLy : L / (y : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hypos]
        linarith
      have hsplit : δ = (L / (y : ℝ)) / Real.log ((y : ℝ) + 1) := by
        unfold δ
        field_simp
      rw [hsplit]
      have h1 : (L / (y : ℝ)) / Real.log ((y : ℝ) + 1) ≤ 2 / Real.log ((y : ℝ) + 1) :=
        div_le_div_of_nonneg_right hLy hy1logpos.le
      have h2 : 2 / Real.log ((y : ℝ) + 1) ≤ 2 / LL :=
        div_le_div_of_nonneg_left (by norm_num) hLLpos hy1log
      exact h1.trans h2
    have hδhalf : δ ≤ 1 / 2 := by
      have : 2 / LL ≤ 1 / 2 := by
        rw [div_le_iff₀ hLLpos]
        linarith
      exact hδle.trans this
    have hfpos : 0 ≤ 1 - δ := by linarith
    have hellhalf : LL / 2 ≤ ell := by
      have hL2 : 0 < L / 2 := by linarith
      have hlog : Real.log (L / 2) ≤ ell := by
        apply Real.log_le_log hL2
        exact hyhalf
      have hlogdiv : Real.log (L / 2) = LL - Real.log 2 := by
        rw [Real.log_div (by linarith) (by norm_num)]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have : LL / 2 ≤ LL - Real.log 2 := by linarith
      linarith
    have hellhalfpos : 0 < LL / 2 := by linarith
    have hsq : (LL / 2) ^ 2 ≤ ell ^ 2 := by
      nlinarith [hellhalf, hellhalfpos]
    have hLLsq : LL / ell ^ 2 ≤ 4 / LL := by
      have hden : 0 < (LL / 2) ^ 2 := by positivity
      have h1 : LL / ell ^ 2 ≤ LL / (LL / 2) ^ 2 :=
        div_le_div_of_nonneg_left hLLpos.le hden hsq
      have h2 : LL / (LL / 2) ^ 2 = 4 / LL := by
        field_simp
        ring
      exact h1.trans_eq h2
    let large := n.primeFactors.filter (fun p => ¬ p ≤ y)
    let small := n.primeFactors.filter (fun p => p ≤ y)
    let f : ℕ → ℝ := fun p => (1 : ℝ) - 1 / (p : ℝ)
    have hsmall_sub : small ⊆ Nat.primesLE y := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hp'.1
      exact Nat.mem_primesLE.mpr ⟨hp'.2, hpr⟩
    have hf0 : ∀ p ∈ Nat.primesLE y, 0 ≤ f p := by
      intro p hp
      exact (factor_bounds (Nat.two_le_of_mem_primesLE hp)).1
    have hf1 : ∀ p ∈ Nat.primesLE y, f p ≤ 1 := by
      intro p hp
      exact (factor_bounds (Nat.two_le_of_mem_primesLE hp)).2
    have hsmall_ge :
        ∏ p ∈ Nat.primesLE y, f p ≤ ∏ p ∈ small, f p :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hsmall_sub hf0
        (fun p hp _ => hf1 p hp)
    have hMert := hM y hy3
    have hPge :
        E / ell - C / ell ^ 2 ≤ ∏ p ∈ Nat.primesLE y, f p := by
      have habs := abs_le.mp hMert
      have : E / ell - C / ell ^ 2 ≤
          ∏ p ∈ Nat.primesLE y, ((1 : ℝ) - 1 / (p : ℝ)) := by
        linarith [habs.1]
      simpa [f, ell] using this
    have hlogypos : 0 < ell := hellpos
    have hMpos : 0 < E / ell - C / ell ^ 2 := by
      have hellge : C / E + 1 ≤ ell := by
        simpa [ell, y, L] using hlogy
      have : C / ell < E := by
        have hellpos' : 0 < ell := hellpos
        have : C / E < ell := by linarith
        rw [div_lt_iff₀ hE] at this
        rw [div_lt_iff₀ hellpos']
        linarith
      have hsqpos : 0 < ell ^ 2 := by positivity
      have : C / ell ^ 2 < E / ell := by
        rw [div_lt_div_iff₀ hsqpos hellpos]
        have : C / ell < E := this
        have : C < E * ell := (div_lt_iff₀ hellpos).1 this
        nlinarith
      linarith
    have hcard_bound :
        (large.card : ℝ) * Real.log ((y : ℝ) + 1) ≤ L := by
      have hsum :
          ∑ p ∈ large, Real.log ((y : ℝ) + 1) ≤
            ∑ p ∈ large, Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hlt : y < p := Nat.lt_of_not_ge hp'.2
        have hge : y + 1 ≤ p := Nat.succ_le_of_lt hlt
        apply Real.log_le_log (by positivity)
        have : ((y + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hsumconst :
          ∑ p ∈ large, Real.log ((y : ℝ) + 1) =
            (large.card : ℝ) * Real.log ((y : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hprodpos : 0 < ∏ p ∈ large, p :=
        Finset.prod_pos fun p hp =>
          Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hdvd : (∏ p ∈ large, p) ∣ n := by
        refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
      have hle : (∏ p ∈ large, p) ≤ n :=
        Nat.le_of_dvd (by omega) hdvd
      have hlogprod :
          Real.log (∏ p ∈ large, (p : ℝ)) =
            ∑ p ∈ large, Real.log (p : ℝ) := by
        apply Real.log_prod
        intro p hp
        have : 0 < p :=
          Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact_mod_cast this.ne'
      have hcast :
          (∏ p ∈ large, (p : ℝ)) = ((∏ p ∈ large, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
      have hlogle :
          ∑ p ∈ large, Real.log (p : ℝ) ≤ L := by
        rw [← hlogprod, hcast]
        apply Real.log_le_log
        · exact_mod_cast hprodpos
        · exact_mod_cast hle
      linarith
    have hcard_real :
        (large.card : ℝ) ≤ L / Real.log ((y : ℝ) + 1) := by
      rw [le_div_iff₀ hy1logpos]
      exact hcard_bound
    have hratio0 : 0 ≤ L / Real.log ((y : ℝ) + 1) :=
      div_nonneg hL0 hy1logpos.le
    have hcard_le :
        large.card ≤ Nat.floor (L / Real.log ((y : ℝ) + 1)) :=
      (Nat.le_floor_iff hratio0).2 hcard_real
    let m := Nat.floor (L / Real.log ((y : ℝ) + 1))
    let a := (1 : ℝ) - 1 / ((y : ℝ) + 1)
    have hy1pos : (0 : ℝ) < (y : ℝ) + 1 := by linarith
    have ha0 : 0 ≤ a := by
      have : 1 / ((y : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hy1pos]
        linarith
      linarith
    have ha1 : a ≤ 1 := by
      have : 0 ≤ 1 / ((y : ℝ) + 1) := div_nonneg zero_le_one hy1pos.le
      linarith
    have hapos : 0 < a := by
      have : 1 / ((y : ℝ) + 1) ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith
      linarith
    have hlarge_ge_pow : a ^ large.card ≤ ∏ p ∈ large, f p := by
      have hge : ∀ p ∈ large, a ≤ f p := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hlt : y < p := Nat.lt_of_not_ge hp'.2
        have hge : y + 1 ≤ p := Nat.succ_le_of_lt hlt
        have hpR : (y : ℝ) + 1 ≤ (p : ℝ) := by
          have : ((y + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
          simpa [Nat.cast_add, Nat.cast_one] using this
        have hppos : (0 : ℝ) < p := lt_of_lt_of_le hy1pos hpR
        have : 1 / (p : ℝ) ≤ 1 / ((y : ℝ) + 1) :=
          one_div_le_one_div_of_le hy1pos hpR
        linarith
      have h0 : ∀ p ∈ large, 0 ≤ a := fun _ _ => ha0
      have hprod := Finset.prod_le_prod₀ h0 hge
      have hconst : ∏ _p ∈ large, a = a ^ large.card := by
        rw [Finset.prod_const]
      rwa [hconst] at hprod
    have hpow_anti : a ^ m ≤ a ^ large.card :=
      pow_le_pow_of_le_one ha0 ha1 hcard_le
    have htpos : 0 < 1 - 1 / ((y : ℝ) + 1) := hapos
    have hloga : -1 / (y : ℝ) ≤ Real.log a := by
      have hinvpos : 0 < (a)⁻¹ := inv_pos.mpr hapos
      have hloginv := Real.log_le_sub_one_of_pos hinvpos
      rw [Real.log_inv] at hloginv
      have haeq : a = 1 - 1 / ((y : ℝ) + 1) := rfl
      have ha' : a = (y : ℝ) / ((y : ℝ) + 1) := by
        unfold a
        field_simp
        ring
      have hainv : a⁻¹ = ((y : ℝ) + 1) / (y : ℝ) := by
        rw [ha', inv_div]
      have hfrac : a⁻¹ - 1 = 1 / (y : ℝ) := by
        rw [hainv]
        field_simp
        ring
      rw [hfrac] at hloginv
      have hneg : -(1 / (y : ℝ)) ≤ Real.log a := by linarith
      have heqneg : -1 / (y : ℝ) = -(1 / (y : ℝ)) := by ring
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hmul : (m : ℝ) * (-1 / (y : ℝ)) ≤ (m : ℝ) * Real.log a :=
      mul_le_mul_of_nonneg_left hloga hm0
    have hmle : (m : ℝ) ≤ L / Real.log ((y : ℝ) + 1) :=
      Nat.floor_le hratio0
    have hmy : (m : ℝ) / (y : ℝ) ≤ δ := by
      have : (m : ℝ) / (y : ℝ) ≤
          (L / Real.log ((y : ℝ) + 1)) / (y : ℝ) :=
        div_le_div_of_nonneg_right hmle hypos.le
      have heq :
          (L / Real.log ((y : ℝ) + 1)) / (y : ℝ) = δ := by
        unfold δ
        field_simp
      exact this.trans_eq heq
    have hpow_exp : a ^ m = Real.exp ((m : ℝ) * Real.log a) := by
      rw [← Real.exp_log (pow_pos hapos m), Real.log_pow]
    have hexp1 : Real.exp (-((m : ℝ) / (y : ℝ))) ≤ a ^ m := by
      rw [hpow_exp]
      apply Real.exp_le_exp.mpr
      have : -((m : ℝ) / (y : ℝ)) = (m : ℝ) * (-1 / (y : ℝ)) := by ring
      linarith
    have hexp2 : Real.exp (-δ) ≤ Real.exp (-((m : ℝ) / (y : ℝ))) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hexp3 : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ)
      linarith
    have hlarge_ge : 1 - δ ≤ ∏ p ∈ large, f p :=
      hexp3.trans (hexp2.trans (hexp1.trans (hpow_anti.trans hlarge_ge_pow)))
    have hsplit :
        (∏ p ∈ small, f p) * ∏ p ∈ large, f p =
          ∏ p ∈ n.primeFactors, f p := by
      simpa [small, large] using
        Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ y) f
    have hlarge0 : 0 ≤ ∏ p ∈ large, f p := by
      apply Finset.prod_nonneg
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact (factor_bounds hp'.two_le).1
    have hsmall0 : 0 ≤ ∏ p ∈ small, f p := by
      apply Finset.prod_nonneg
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact (factor_bounds hp'.two_le).1
    have hprod_ge :
        (E / ell - C / ell ^ 2) * (1 - δ) ≤
          ∏ p ∈ n.primeFactors, f p := by
      have h1 :
          (E / ell - C / ell ^ 2) * (1 - δ) ≤
            (∏ p ∈ Nat.primesLE y, f p) * (1 - δ) :=
        mul_le_mul_of_nonneg_right hPge hfpos
      have h2 :
          (∏ p ∈ Nat.primesLE y, f p) * (1 - δ) ≤
            (∏ p ∈ small, f p) * (1 - δ) :=
        mul_le_mul_of_nonneg_right hsmall_ge hfpos
      have h3 :
          (∏ p ∈ small, f p) * (1 - δ) ≤
            (∏ p ∈ small, f p) * ∏ p ∈ large, f p :=
        mul_le_mul_of_nonneg_left hlarge_ge hsmall0
      have := h1.trans (h2.trans h3)
      rwa [hsplit] at this
    have hcoeff :
        E / LL - C / ell ^ 2 ≤ E / ell - C / ell ^ 2 := by
      have : E / LL ≤ E / ell := by
        exact div_le_div_of_nonneg_left hE.le hellpos hell_le
      linarith
    have hcoeff0 : 0 ≤ E / LL - C / ell ^ 2 := by
      have hLL4C : 4 * C / E ≤ LL := hLLC
      have hellsq : LL ^ 2 / 4 ≤ ell ^ 2 := by
        have : (LL / 2) ^ 2 = LL ^ 2 / 4 := by ring
        linarith [hsq]
      have hCll : C ≤ E * LL / 4 := by
        have hmul : 4 * C / E * E ≤ LL * E :=
          mul_le_mul_of_nonneg_right hLL4C hE.le
        have hleft : 4 * C / E * E = 4 * C := by
          field_simp
        have : 4 * C ≤ LL * E := by linarith
        linarith
      have hprod : E * LL / 4 * LL ≤ E * ell ^ 2 := by
        have hmul : E * LL / 4 * LL = E * (LL ^ 2 / 4) := by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left hellsq hE.le
      have : C * LL ≤ E * ell ^ 2 := by
        have : C * LL ≤ (E * LL / 4) * LL :=
          mul_le_mul_of_nonneg_right hCll hLLpos.le
        exact this.trans hprod
      have hsqpos : 0 < ell ^ 2 := by positivity
      have hdiv : C / ell ^ 2 ≤ E / LL := by
        rw [div_le_div_iff₀ hsqpos hLLpos]
        linarith
      linarith
    have hstep :
        (E / LL - C / ell ^ 2) * (1 - δ) ≤
          (E / ell - C / ell ^ 2) * (1 - δ) :=
      mul_le_mul_of_nonneg_right hcoeff hfpos
    have hEδ : E * δ ≤ 2 * E / LL := by
      have : E * δ ≤ E * (2 / LL) := mul_le_mul_of_nonneg_left hδle hE.le
      have : E * (2 / LL) = 2 * E / LL := by ring
      linarith
    have hCll : C * LL / ell ^ 2 ≤ 4 * C / LL := by
      have : C * (LL / ell ^ 2) ≤ C * (4 / LL) :=
        mul_le_mul_of_nonneg_left hLLsq hC.le
      have h1 : C * LL / ell ^ 2 = C * (LL / ell ^ 2) := by ring
      have h2 : C * (4 / LL) = 4 * C / LL := by ring
      linarith
    have hsumerr : E * δ + C * LL / ell ^ 2 ≤ ε := by
      have h1 : E * δ + C * LL / ell ^ 2 ≤ 2 * E / LL + 4 * C / LL := by
        linarith
      have h2 : 2 * E / LL + 4 * C / LL = (2 * E + 4 * C) / LL := by ring
      have h3 : (2 * E + 4 * C) / LL ≤ ε := by
        have hKLL : K ≤ LL := hLLK
        have hnum : 0 ≤ 2 * E + 4 * C := by linarith
        rw [div_le_iff₀ hLLpos]
        have : (2 * E + 4 * C) / ε ≤ LL := by
          simpa [K] using hKLL
        have := (div_le_iff₀ hε).1 this
        linarith
      linarith
    have halg :
        (E - ε) / LL ≤ (E / LL - C / ell ^ 2) * (1 - δ) := by
      have hexpand :
          (E / LL - C / ell ^ 2) * (1 - δ) =
            E / LL - E * δ / LL - C / ell ^ 2 + C * δ / ell ^ 2 := by
        ring
      have hdrop :
          E / LL - E * δ / LL - C / ell ^ 2 ≤
            (E / LL - C / ell ^ 2) * (1 - δ) := by
        rw [hexpand]
        have : 0 ≤ C * δ / ell ^ 2 := by
          apply div_nonneg
          · exact mul_nonneg hC.le hδ0
          · positivity
        linarith
      have hneed :
          (E - ε) / LL ≤ E / LL - E * δ / LL - C / ell ^ 2 := by
        have hrew : (E - ε) / LL = E / LL - ε / LL := by ring
        rw [hrew]
        have hmulLL : E * δ / LL + C / ell ^ 2 ≤ ε / LL := by
          have hLLne : LL ≠ 0 := hLLpos.ne'
          have : (E * δ + C * LL / ell ^ 2) / LL ≤ ε / LL :=
            div_le_div_of_nonneg_right hsumerr hLLpos.le
          have heq :
              (E * δ + C * LL / ell ^ 2) / LL =
                E * δ / LL + C / ell ^ 2 := by
            field_simp
          linarith
        linarith
      exact hneed.trans hdrop
    have hratio :
        (E - ε) / LL ≤ ∏ p ∈ n.primeFactors, f p :=
      halg.trans (hstep.trans hprod_ge)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hmuln :
        (n : ℝ) * ((E - ε) / LL) ≤
          (n : ℝ) * ∏ p ∈ n.primeFactors, f p :=
      mul_le_mul_of_nonneg_left hratio hn0
    have hφ := totient_real n
    have hgoal :
        (E - ε) * ((n : ℝ) / LL) =
          (n : ℝ) * ((E - ε) / LL) := by
      ring
    have hLL' : LL = Real.log (Real.log (n : ℝ)) := rfl
    rw [hLL'] at hgoal hmuln
    rw [hgoal]
    have : (n : ℝ) * ∏ p ∈ n.primeFactors, f p = (Nat.totient n : ℝ) := by
      simpa [f] using hφ.symm
    exact hmuln.trans_eq this

set_option maxHeartbeats 2000000 in
private theorem upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ X0 : ℕ, ∃ n : ℕ, X0 ≤ n ∧ 16 ≤ n ∧
      (Nat.totient n : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) + ε) *
          ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC, hM⟩ := mertens_third
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0 < E := Real.exp_pos _
  have hlog4 : 0 ≤ Real.log (Real.log 4) := by
    apply Real.log_nonneg
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 :=
      le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  let K := E * Real.log (Real.log 4) + C + C * Real.log (Real.log 4)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ E * Real.log (Real.log 4) := mul_nonneg hE.le hlog4
    have : 0 ≤ C * Real.log (Real.log 4) := mul_nonneg hC.le hlog4
    linarith
  have hev :
      ∀ᶠ x : ℕ in Filter.atTop,
        3 ≤ x ∧
          (1 : ℝ) ≤ Real.log (x : ℝ) ∧
            K / ε ≤ Real.log (x : ℝ) ∧
              (16 : ℝ) ≤ x ∧
                16 * Real.sqrt 3 / Real.log 2 ≤ Real.sqrt (x : ℝ) ∧
                  64 / Real.log 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ∀ᶠ x : ℕ in Filter.atTop, 3 ≤ x := Filter.eventually_ge_atTop 3
    have h2 : ∀ᶠ x : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (x : ℝ) :=
      tendsto_log_nat.eventually_ge_atTop 1
    have h3 : ∀ᶠ x : ℕ in Filter.atTop, K / ε ≤ Real.log (x : ℝ) :=
      tendsto_log_nat.eventually_ge_atTop (K / ε)
    have h4 : ∀ᶠ x : ℕ in Filter.atTop, (16 : ℝ) ≤ x := by
      filter_upwards [Filter.eventually_ge_atTop 16] with x hx
      exact_mod_cast hx
    have h5 : ∀ᶠ x : ℕ in Filter.atTop,
        16 * Real.sqrt 3 / Real.log 2 ≤ Real.sqrt (x : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h6 : ∀ᶠ x : ℕ in Filter.atTop,
        64 / Real.log 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 4) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [h1, h2, h3, h4, h5, h6] with x hx1 hx2 hx3 hx4 hx5 hx6
    exact ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  intro X0
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (max X X0) 16)
  have hpX : X ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hpge)
  have hpX0 : X0 ≤ p := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hpge)
  have hp16 : 16 ≤ p := le_trans (le_max_right _ _) hpge
  obtain ⟨hx3, hlog1, hKlog, hx16, hsqrt, hrpow⟩ := hX p hpX
  let n := primorial p
  have hp_mem : p ∈ Nat.primesLE p := Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩
  have hdvd : p ∣ n := by
    change p ∣ primorial p
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem _ hp_mem
  have hpn : p ≤ n := Nat.le_of_dvd (primorial_pos p) hdvd
  have hnX0 : X0 ≤ n := le_trans hpX0 hpn
  have hn16 : 16 ≤ n := le_trans hp16 hpn
  have hxpos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hx3)
  have hx1 : (1 : ℝ) ≤ p := by exact_mod_cast (le_trans (by decide : 1 ≤ 3) hx3)
  have hθge := Chebyshev.theta_ge' (x := (p : ℝ)) hx1
  have hlogx2 : Real.log ((p : ℝ) + 2) ≤ 2 * Real.sqrt ((p : ℝ) + 2) := by
    have := Real.log_le_rpow_div (x := (p : ℝ) + 2) (ε := (1 : ℝ) / 2)
      (by positivity) (by norm_num)
    have hr : ((p : ℝ) + 2) ^ ((1 : ℝ) / 2) = Real.sqrt ((p : ℝ) + 2) := by
      rw [Real.sqrt_eq_rpow]
    have : Real.log ((p : ℝ) + 2) ≤ ((p : ℝ) + 2) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) := this
    rw [hr] at this
    have : Real.log ((p : ℝ) + 2) ≤ 2 * Real.sqrt ((p : ℝ) + 2) := by
      have hdiv : Real.sqrt ((p : ℝ) + 2) / ((1 : ℝ) / 2) =
          2 * Real.sqrt ((p : ℝ) + 2) := by ring
      linarith
    exact this
  have hsqrtx2 : Real.sqrt ((p : ℝ) + 2) ≤ Real.sqrt 3 * Real.sqrt (p : ℝ) := by
    have hle : (p : ℝ) + 2 ≤ 3 * (p : ℝ) := by linarith
    have := Real.sqrt_le_sqrt hle
    have hmul : Real.sqrt (3 * (p : ℝ)) = Real.sqrt 3 * Real.sqrt (p : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    linarith
  have herr1 : 2 * Real.sqrt ((p : ℝ) + 2) ≤ Real.log 2 / 8 * (p : ℝ) := by
    have h1 : 2 * Real.sqrt ((p : ℝ) + 2) ≤ 2 * (Real.sqrt 3 * Real.sqrt (p : ℝ)) := by
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrtpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hxpos
    have hneed : 2 * Real.sqrt 3 ≤ Real.log 2 / 8 * Real.sqrt (p : ℝ) := by
      have : 16 * Real.sqrt 3 / Real.log 2 ≤ Real.sqrt (p : ℝ) := hsqrt
      have : 16 * Real.sqrt 3 ≤ Real.sqrt (p : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).1 this
      nlinarith
    have : 2 * (Real.sqrt 3 * Real.sqrt (p : ℝ)) ≤
        Real.log 2 / 8 * (p : ℝ) := by
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt hxpos.le
      nlinarith
    exact h1.trans this
  have hlogp : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div (x := (p : ℝ)) (ε := (1 : ℝ) / 4) hxpos.le (by norm_num)
    have : Real.log (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) := this
    have hdiv : (p : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) =
        4 * (p : ℝ) ^ ((1 : ℝ) / 4) := by ring
    linarith
  have hpow34 :
      Real.sqrt (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) =
        (p : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
    norm_num
  have hpowdiv :
      (p : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) / (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have hsum : (p : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 4) = (p : ℝ) := by
      rw [← Real.rpow_add hxpos]
      norm_num [Real.rpow_one]
    have hpos : 0 < (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxpos _
    rw [eq_div_iff hpos.ne']
    exact hsum
  have herr2 : 2 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤
      Real.log 2 / 8 * (p : ℝ) := by
    have h1 : 2 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤
        2 * Real.sqrt (p : ℝ) * (4 * (p : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hsqrt0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
      nlinarith [hlogp, hsqrt0]
    have h2 : 2 * Real.sqrt (p : ℝ) * (4 * (p : ℝ) ^ ((1 : ℝ) / 4)) =
        8 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← hpow34]
      ring
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrpos : 0 < (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxpos _
    have h3 : 8 * (p : ℝ) ^ ((3 : ℝ) / 4) ≤ Real.log 2 / 8 * (p : ℝ) := by
      rw [hpowdiv]
      have : 64 / Real.log 2 ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := hrpow
      have : 64 ≤ (p : ℝ) ^ ((1 : ℝ) / 4) * Real.log 2 :=
        (div_le_iff₀ hlog2).1 this
      have hx0 : 0 ≤ (p : ℝ) := hxpos.le
      rw [← mul_div_assoc, div_le_iff₀ hrpos]
      have hmul : 64 * (p : ℝ) ≤ Real.log 2 * ((p : ℝ) ^ ((1 : ℝ) / 4)) * (p : ℝ) := by
        nlinarith
      nlinarith
    linarith
  have hθlow : (2 : ℝ) ≤ Chebyshev.theta (p : ℝ) := by
    have hmain : ((p : ℝ) - 1) * Real.log 2 ≥ Real.log 2 / 2 * (p : ℝ) := by
      have : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith
    have hrest :
        Real.log ((p : ℝ) + 2) + 2 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤
          Real.log 2 / 4 * (p : ℝ) := by
      have : Real.log ((p : ℝ) + 2) ≤ Real.log 2 / 8 * (p : ℝ) :=
        hlogx2.trans herr1
      linarith
    have hθge' :
        ((p : ℝ) - 1) * Real.log 2 -
            Real.log ((p : ℝ) + 2) -
              2 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤
          Chebyshev.theta (p : ℝ) := hθge
    have hbound :
        Real.log 2 / 2 * (p : ℝ) - Real.log 2 / 4 * (p : ℝ) ≤
          Chebyshev.theta (p : ℝ) := by
      linarith
    have h16 : (2 : ℝ) ≤ Real.log 2 / 4 * (p : ℝ) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at this
        exact this
      nlinarith
    linarith
  have hθpos : 0 < Chebyshev.theta (p : ℝ) := by linarith
  have hθgt1 : 1 < Chebyshev.theta (p : ℝ) := by linarith
  have hlogθ : 0 < Real.log (Chebyshev.theta (p : ℝ)) := Real.log_pos hθgt1
  have hθle : Chebyshev.theta (p : ℝ) ≤ Real.log 4 * (p : ℝ) :=
    Chebyshev.theta_le_log4_mul_x hxpos.le
  have hlogθle :
      Real.log (Chebyshev.theta (p : ℝ)) ≤
        Real.log (Real.log 4) + Real.log (p : ℝ) := by
    have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hright : 0 < Real.log 4 * (p : ℝ) := mul_pos hlog4pos hxpos
    have := Real.log_le_log hθpos hθle
    have hmul : Real.log (Real.log 4 * (p : ℝ)) =
        Real.log (Real.log 4) + Real.log (p : ℝ) :=
      Real.log_mul hlog4pos.ne' hxpos.ne'
    linarith
  have hlogn : Real.log (n : ℝ) = Chebyshev.theta (p : ℝ) := by
    have := Chebyshev.theta_eq_log_primorial (p : ℝ)
    simpa [n, Nat.floor_natCast] using this.symm
  have hφ := totient_real n
  have hpf : n.primeFactors = Nat.primesLE p := by
    simpa [n] using primeFactors_primorial p
  have hprod :
      ∏ q ∈ n.primeFactors, ((1 : ℝ) - 1 / (q : ℝ)) =
        ∏ q ∈ Nat.primesLE p, ((1 : ℝ) - 1 / (q : ℝ)) := by
    rw [hpf]
  have hMert := hM p hx3
  have hPle :
      ∏ q ∈ Nat.primesLE p, ((1 : ℝ) - 1 / (q : ℝ)) ≤
        E / Real.log (p : ℝ) + C / (Real.log (p : ℝ)) ^ 2 := by
    have habs := abs_le.mp hMert
    linarith [habs.2]
  have hφle :
      (Nat.totient n : ℝ) ≤
        (n : ℝ) *
          (E / Real.log (p : ℝ) + C / (Real.log (p : ℝ)) ^ 2) := by
    rw [hφ, hprod]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left hPle hn0
  let lx := Real.log (p : ℝ)
  let ll := Real.log (Real.log (n : ℝ))
  have hlx : 0 < lx := by
    have : (0 : ℝ) < 1 := by norm_num
    linarith
  have hll : ll = Real.log (Chebyshev.theta (p : ℝ)) := by
    simp [ll, hlogn]
  have hllpos : 0 < ll := by
    rw [hll]
    exact hlogθ
  have hllle : ll ≤ lx + Real.log (Real.log 4) := by
    rw [hll]
    linarith
  have hU0 : 0 ≤ E / lx + C / lx ^ 2 := by
    have : 0 < lx := hlx
    positivity
  have hprodll :
      (E / lx + C / lx ^ 2) * ll ≤
        (E / lx + C / lx ^ 2) * (lx + Real.log (Real.log 4)) :=
    mul_le_mul_of_nonneg_left hllle hU0
  have hexpand :
      (E / lx + C / lx ^ 2) * (lx + Real.log (Real.log 4)) =
        E + E * Real.log (Real.log 4) / lx + C / lx +
          C * Real.log (Real.log 4) / lx ^ 2 := by
    field_simp
    ring
  have hlx1 : (1 : ℝ) ≤ lx := hlog1
  have hCterm : C * Real.log (Real.log 4) / lx ^ 2 ≤
      C * Real.log (Real.log 4) / lx := by
    have hsq : lx ≤ lx ^ 2 := by nlinarith
    have hden : 0 < lx := hlx
    have hden2 : 0 < lx ^ 2 := by positivity
    apply div_le_div_of_nonneg_left
    · exact mul_nonneg hC.le hlog4
    · exact hden
    · exact hsq
  have herr :
      E * Real.log (Real.log 4) / lx + C / lx +
          C * Real.log (Real.log 4) / lx ^ 2 ≤
        K / lx := by
    have hKeq : K / lx =
        E * Real.log (Real.log 4) / lx + C / lx +
          C * Real.log (Real.log 4) / lx := by
      unfold K
      ring
    linarith
  have hKdiv : K / lx ≤ ε := by
    have hlxpos : 0 < lx := hlx
    rw [div_le_iff₀ hlxpos]
    have : K / ε ≤ lx := hKlog
    have := (div_le_iff₀ hε).1 this
    linarith
  have hprodll' :
      (E / lx + C / lx ^ 2) * ll ≤ E + ε := by
    have : (E / lx + C / lx ^ 2) * (lx + Real.log (Real.log 4)) ≤ E + ε := by
      rw [hexpand]
      linarith
    exact hprodll.trans this
  have hprod_le :
      (∏ q ∈ Nat.primesLE p, ((1 : ℝ) - 1 / (q : ℝ))) * ll ≤ E + ε := by
    have hll0 : 0 ≤ ll := hllpos.le
    have := mul_le_mul_of_nonneg_right hPle hll0
    exact this.trans hprodll'
  have hφmul :
      (Nat.totient n : ℝ) * ll ≤ (n : ℝ) * (E + ε) := by
    have hφeq : (Nat.totient n : ℝ) =
        (n : ℝ) * ∏ q ∈ Nat.primesLE p, ((1 : ℝ) - 1 / (q : ℝ)) := by
      rw [hφ, hprod]
    rw [hφeq]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_le hn0
    have hassoc :
        (n : ℝ) * ((∏ q ∈ Nat.primesLE p, ((1 : ℝ) - 1 / (q : ℝ))) * ll) =
          ((n : ℝ) * ∏ q ∈ Nat.primesLE p, ((1 : ℝ) - 1 / (q : ℝ))) * ll := by
      ring
    rw [hassoc] at hmul
    exact hmul
  have hfinal :
      (Nat.totient n : ℝ) ≤ (E + ε) * ((n : ℝ) / ll) := by
    have hdiv : (Nat.totient n : ℝ) ≤ (n : ℝ) * (E + ε) / ll := by
      rw [le_div_iff₀ hllpos]
      exact hφmul
    have heq : (n : ℝ) * (E + ε) / ll = (E + ε) * ((n : ℝ) / ll) := by
      ring
    exact hdiv.trans_eq heq
  refine ⟨n, hnX0, hn16, ?_⟩
  simpa [E, ll] using hfinal

theorem totientOrder : (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    (∃ N0 : ℕ, 16 ≤ N0 ∧
      ∀ n : ℕ, N0 ≤ n →
        (Real.exp (-γ) - ε) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (Nat.totient n : ℝ)) ∧
    (∀ X0 : ℕ, ∃ n : ℕ, X0 ≤ n ∧ 16 ≤ n ∧
      (Nat.totient n : ℝ) ≤
        (Real.exp (-γ) + ε) * ((n : ℝ) / Real.log (Real.log (n : ℝ))))) := by
  classical
  refine ⟨Real.eulerMascheroniConstant, harmonic_tendsto, ?_⟩
  intro ε hε
  exact ⟨lower_bound ε hε, upper_bound ε hε⟩

end GronwallDivisorTools
