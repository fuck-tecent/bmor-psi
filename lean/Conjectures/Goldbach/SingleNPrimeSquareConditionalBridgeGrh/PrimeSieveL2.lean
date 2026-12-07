import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers

/-!
# Prime-restricted Selberg sieve L^2 moment for `N - 2 l^2` under GRH

Adapts the three-zone prime-factor decomposition of `SingleNMajorMainAndSieveL2` to primes
`l ∈ (Icc 1 M).filter Nat.Prime`, using GRH prime-in-AP counts to gain the sharp
`1 / log M` factor:
`∑ l ∈ P, CentralSelberg.singular (N - 2 * l^2) ^ 2 ≤ C_P * (M / Real.log M)`.
-/

namespace Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.PrimeSieveL2

open scoped BigOperators
open Finset Filter Topology
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers

noncomputable section

private lemma log_log_poly_one_lt_log (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∀ᶠ N : ℕ in atTop,
      (c₁ * Real.log (Real.log (Real.log (N : ℝ))) + c₂) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ Real.log (Real.log (N : ℝ)) := by
  have ht_u : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_poly : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num : (1 : ℝ) ≠ 0)
  have hcomp := ht_poly.comp ht_u
  set A : ℝ := 21 * (c₁ + c₂) + 1
  have hpos : 0 < 1 / A := by positivity
  filter_upwards [hcomp.eventually (gt_mem_nhds hpos),
    ht_u.eventually (eventually_ge_atTop (Real.exp 1))] with N hN hu
  have hu_pos : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog_ge1 : 1 ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (Real.log (N : ℝ))) := Real.log_le_log (Real.exp_pos 1) hu
  set w := Real.log (Real.log (Real.log (N : ℝ)))
  have hw_sq : w ≤ w ^ 2 := by nlinarith
  have h1 : w ^ 2 ≤ (1 / A) * Real.log (Real.log (N : ℝ)) :=
    (div_lt_iff₀ hu_pos).mp hN |>.le
  have hw1 : c₁ * w + c₂ ≤ (c₁ + c₂) * w := by nlinarith
  have hw2 : 20 * w + 1 ≤ 21 * w := by linarith
  have hprod : (c₁ * w + c₂) * (20 * w + 1) ≤ A * w ^ 2 := by
    have hmul := mul_le_mul hw1 hw2 (by linarith) (by positivity)
    have heq : (c₁ + c₂) * w * (21 * w) = (21 * (c₁ + c₂)) * w ^ 2 := by ring
    rw [heq] at hmul
    have hw_sq_nn : 0 ≤ w ^ 2 := sq_nonneg w
    nlinarith [show 21 * (c₁ + c₂) ≤ A by dsimp only [A]; linarith]
  have hA_mul : A * ((1 / A) * Real.log (Real.log (N : ℝ))) = Real.log (Real.log (N : ℝ)) := by
    have hAne : A ≠ 0 := by positivity
    field_simp [hAne]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A)]

private lemma primes_zone1_sum_sq_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (N M K z J : ℕ)
    (hKeq : N = 2 * K) (hM2K : M ^ 2 ≤ K) (hz4 : 4 ≤ z) (hJ1 : 1 ≤ J)
    (hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ) ^ (2 / 5 : ℝ))
    (hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ))
    (hP_card : (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)))
    (hQuad : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) →
      (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ d ∣ (K - l ^ 2))).card : ℝ) ≤
        4 * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)))
    (hlogM_pos : 0 < Real.log (M : ℝ)) :
    ∑ l ∈ (Finset.Icc 1 M).filter Nat.Prime, (zone1Prod (N - 2 * l ^ 2) z) ^ 2 ≤
      (4 + 4 * Real.exp 96) * ((M : ℝ) / Real.log (M : ℝ)) := by
  set P := (Finset.Icc 1 M).filter Nat.Prime
  set U : Finset (Finset ℕ) :=
    (((Finset.Icc 5 z).filter Nat.Prime).powerset).filter (fun s => s.card ≤ J)
  have hA_sq_le : ∀ l ∈ P,
      (zone1Prod (N - 2 * l ^ 2) z) ^ 2 ≤
      1 + ∑ s ∈ U,
        if (∏ p ∈ s, p) ∣ (K - l ^ 2) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0 := by
    intro l hl
    have hlI := (Finset.mem_filter.mp hl).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hlI).2
    have hl2K : l ^ 2 ≤ K := (Nat.pow_le_pow_left hlM 2).trans hM2K
    set S := Finset.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z) (N - 2 * l ^ 2).primeFactors
    have hS_sub : S ⊆ (Finset.Icc 2 z).filter Nat.Prime := fun p hp => by
      obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    have hS_sum : 2 * Real.exp 1 * (∑ p ∈ S, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
      have h1 : ∑ p ∈ S, (12 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      nlinarith [Real.exp_pos 1]
    have hA_step : (zone1Prod (N - 2 * l ^ 2) z) ^ 2 ≤
        ∏ p ∈ S, (1 + (12 : ℝ) / (p : ℝ)) := by
      dsimp only [zone1Prod]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2.1
      rw [← pow_mul]
      exact four_pow_one_add_le_one_add_twelve_div hp5
    have htrunc := prod_one_add_le_trunc_add_one (S := S) (f := fun p => (12 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) J hS_sum hJ1
    refine hA_step.trans (htrunc.trans ?_)
    gcongr
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    intro s hs
    obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
    have hssub : s ⊆ S := Finset.mem_powerset.mp hspow
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, hscard⟩, ?_⟩
    · obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp (hssub hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    · apply Finset.prod_primes_dvd
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hssub hp)).1).prime
      · intro p hp
        obtain ⟨hpf, hp5, _⟩ := Finset.mem_filter.mp (hssub hp)
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        have hdvd2 : p ∣ (2 * (K - l ^ 2)) := by
          have h := Nat.dvd_of_mem_primeFactors hpf
          have heq : N - 2 * l ^ 2 = 2 * (K - l ^ 2) := by omega
          rwa [heq] at h
        have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
          have := Nat.le_of_dvd (by norm_num) h; omega
        exact hcop2.dvd_of_dvd_mul_left hdvd2
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc ∑ l ∈ P, (zone1Prod (N - 2 * l ^ 2) z) ^ 2
      ≤ ∑ l ∈ P, (1 + ∑ s ∈ U, if (∏ p ∈ s, p) ∣ (K - l ^ 2) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0) :=
        Finset.sum_le_sum hA_sq_le
    _ = (P.card : ℝ) + ∑ s ∈ U,
          (((P.filter (fun l => (∏ p ∈ s, p) ∣ (K - l ^ 2))).card : ℝ) *
            ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)) +
          ∑ s ∈ U, (4 * ((M : ℝ) / Real.log (M : ℝ))) * ∏ p ∈ s, ((48 : ℝ) / ((p : ℝ) ^ 2)) := by
        refine add_le_add hP_card (Finset.sum_le_sum fun s hs => ?_)
        obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
        have hssub := Finset.mem_powerset.mp hspow
        have hspr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hssub hp)).2
        set D := ∏ p ∈ s, p
        have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hspr p hp).pos
        have hD_sqf : Squarefree D := squarefree_prod_primes hspr
        have hD_pf : D.primeFactors = s := primeFactors_prod_primes hspr
        have hD_le : (D : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
          calc (D : ℝ) = ∏ p ∈ s, (p : ℝ) := by dsimp only [D]; push_cast; rfl
            _ ≤ ∏ _p ∈ s, (z : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
                by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hssub hp)).1).2
            _ = (z : ℝ) ^ s.card := by rw [Finset.prod_const]
            _ ≤ (z : ℝ) ^ J := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) hscard
            _ ≤ (M : ℝ) ^ (2 / 5 : ℝ) := hzJ_pow
        have hfilt_eq : P.filter (fun l => D ∣ (K - l ^ 2)) =
            (Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ D ∣ (K - l ^ 2)) := by
          ext l; simp only [P, Finset.mem_filter]; tauto
        rw [hfilt_eq]
        have hcnt := hQuad D hD_pos hD_sqf hD_le
        rw [hD_pf] at hcnt
        have hphi_prod : (Nat.totient D : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
          have hD0 : D ≠ 0 := hD_pos.ne'
          rw [Nat.totient_eq_prod_factorization hD0, Finsupp.prod, Nat.support_factorization, hD_pf, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := hspr p hp
          have hfac1 : D.factorization p = 1 := by
            have hge1 := (hpr.dvd_iff_one_le_factorization hD0).mp (Finset.dvd_prod_of_mem _ hp)
            have hle1 : D.factorization p ≤ 1 := by
              by_contra hgt
              exact hpr.not_isUnit (hD_sqf p (by rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hD0).mpr (by omega)))
            omega
          rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
        have hterm_prod : ((2 : ℝ) ^ s.card / (Nat.totient D : ℝ)) * ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) ≤
            ∏ p ∈ s, ((48 : ℝ) / ((p : ℝ) ^ 2)) := by
          rw [hphi_prod]
          have h2pow : (2 : ℝ) ^ s.card = ∏ _p ∈ s, (2 : ℝ) := (Finset.prod_const _).symm
          rw [h2pow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun p hp => by
            have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hssub hp)).1).1
            have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) fun p hp => ?_
          have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hssub hp)).1).1
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hmul : (2 / ((p : ℝ) - 1)) * (12 / (p : ℝ)) = 24 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [div_mul_div_comm]; ring
          rw [hmul, div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (sq_pos_of_pos hp_pos)]
          nlinarith
        calc (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ D ∣ (K - l ^ 2))).card : ℝ) *
              ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))
            ≤ (4 * ((2 : ℝ) ^ s.card / (Nat.totient D : ℝ)) * ((M : ℝ) / Real.log (M : ℝ))) *
                ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcnt (Finset.prod_nonneg fun _ _ => by positivity)
          _ = (4 * ((M : ℝ) / Real.log (M : ℝ))) *
                (((2 : ℝ) ^ s.card / (Nat.totient D : ℝ)) * ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))) := by ring
          _ ≤ (4 * ((M : ℝ) / Real.log (M : ℝ))) * ∏ p ∈ s, ((48 : ℝ) / ((p : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hterm_prod (by positivity)
    _ ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)) +
          4 * ((M : ℝ) / Real.log (M : ℝ)) * ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (48 : ℝ) / ((p : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        gcongr
        rw [Finset.prod_one_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ (4 + 4 * Real.exp 96) * ((M : ℝ) / Real.log (M : ℝ)) := by
        have hprod_le : ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (48 : ℝ) / ((p : ℝ) ^ 2)) ≤
            Real.exp 96 := by
          calc _ ≤ ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, Real.exp ((48 : ℝ) / ((p : ℝ) ^ 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
                  linarith [Real.add_one_le_exp ((48 : ℝ) / ((p : ℝ) ^ 2))]
            _ = Real.exp (∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (48 : ℝ) / ((p : ℝ) ^ 2)) :=
                (Real.exp_sum ..).symm
            _ ≤ Real.exp 96 := by
                apply Real.exp_le_exp.mpr
                have hsub : (Finset.Icc 5 z).filter Nat.Prime ⊆ Finset.Icc 1 z := fun p hp => by
                  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
                  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
                calc ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (48 : ℝ) / ((p : ℝ) ^ 2)
                    = 48 * ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ 48 * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / ((n : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
                  _ ≤ 48 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two z) (by norm_num)
                  _ = 96 := by norm_num
        nlinarith [div_nonneg hMnn hlogM_pos.le]

private lemma primes_zone2_sum_sq_le
    (N M K z L : ℕ)
    (hKeq : N = 2 * K) (hM2K : M ^ 2 ≤ K) (hz4 : 4 ≤ z) (hL4 : 4 ≤ L)
    (hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ))
    (hL_le_M : (L : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ))
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ))
    (hzone2 : Real.exp 48 * 512 ≤ (Real.log (Real.log (N : ℝ))) ^ 4)
    (hP_card : (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)))
    (hQuad : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) →
      (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ d ∣ (K - l ^ 2))).card : ℝ) ≤
        4 * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)))
    (hlogM_pos : 0 < Real.log (M : ℝ)) :
    ∑ l ∈ (Finset.Icc 1 M).filter Nat.Prime, (zone2Prod (N - 2 * l ^ 2) z L) ^ 2 ≤
      5 * ((M : ℝ) / Real.log (M : ℝ)) := by
  set P := (Finset.Icc 1 M).filter Nat.Prime
  set P2all := (Finset.Ioc z L).filter Nat.Prime
  let Y : ℕ → ℝ := fun l =>
    ∑ p ∈ P2all, if p ∣ (K - l ^ 2) then (8 : ℝ) / (p : ℝ) else 0
  have hB_le_expY : ∀ l ∈ P, (zone2Prod (N - 2 * l ^ 2) z L) ^ 2 ≤ Real.exp (Y l) := by
    intro l hl
    have hlM : l ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    have hl2K : l ^ 2 ≤ K := (Nat.pow_le_pow_left hlM 2).trans hM2K
    dsimp only [zone2Prod, Y]
    rw [← Finset.prod_pow, ← Finset.sum_filter]
    set S2 := Finset.filter (fun p : ℕ => z < p ∧ p ≤ L) (N - 2 * l ^ 2).primeFactors
    have hS2_sub : S2 ⊆ P2all.filter (fun p => p ∣ (K - l ^ 2)) := by
      intro p hp
      obtain ⟨hpf, hzlt, hpL⟩ := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      have hdvd2 : p ∣ 2 * (K - l ^ 2) := by
        have h := Nat.dvd_of_mem_primeFactors hpf
        have heq : N - 2 * l ^ 2 = 2 * (K - l ^ 2) := by omega
        rwa [heq] at h
      have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzlt, hpL⟩, hp_pr⟩,
        hcop2.dvd_of_dvd_mul_left hdvd2⟩
    calc ∏ p ∈ S2, ((1 + 1 / (((p : ℕ) : ℝ) - 2)) ^ 2) ^ 2
        ≤ ∏ p ∈ S2, Real.exp ((8 : ℝ) / (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
          have hp5 : 5 ≤ p := by have := (Finset.mem_filter.mp hp).2.1; omega
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have hinv : 1 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ hp2pos (by linarith)]; linarith
          rw [← pow_mul]
          calc (1 + 1 / ((p : ℝ) - 2)) ^ 4
              ≤ (Real.exp (1 / ((p : ℝ) - 2))) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2))]) 4
            _ = Real.exp (4 * (1 / ((p : ℝ) - 2))) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
            _ ≤ Real.exp (8 / (p : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have h4eq : 4 * (2 / (p : ℝ)) = 8 / (p : ℝ) := by ring
                linarith
      _ = Real.exp (∑ p ∈ S2, (8 : ℝ) / (p : ℝ)) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (∑ p ∈ P2all.filter (fun p => p ∣ (K - l ^ 2)), (8 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun _ _ _ => by positivity)
  have hY_pt : ∀ l, Real.exp (Y l) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
    intro l
    have hY_le : Y l ≤ 16 * Real.log (Real.log (Real.log (N : ℝ))) + 48 := by
      have hsub : P2all ⊆ (Finset.Icc 2 L).filter Nat.Prime := fun p hp => by
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
      have h1 : Y l ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        calc Y l ≤ ∑ p ∈ P2all, (8 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p _ => by
              split_ifs
              · exact le_rfl
              · positivity
          _ = 8 * ∑ p ∈ P2all, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      have h2 := sum_prime_inv_le L hL4
      have hlogL : Real.log (Real.log (L : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
        have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
        have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
        exact Real.log_le_log hlogL_pos (Real.log_le_log hLpos hL_le_log)
      linarith
    calc Real.exp (Y l) ≤ Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ))) + 48) :=
          Real.exp_le_exp.mpr hY_le
      _ = Real.exp 48 * Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ)))) := by
          rw [Real.exp_add, mul_comm]
      _ = Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
          congr 1
          have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hll_pos]
  have hY_sum_le : ∑ l ∈ P, Y l ≤ 256 * ((M : ℝ) / Real.log (M : ℝ)) / (z : ℝ) := by
    calc ∑ l ∈ P, Y l
        = ∑ p ∈ P2all, ((8 : ℝ) / (p : ℝ)) *
            (((P.filter (fun l => p ∣ (K - l ^ 2))).card : ℝ)) := by
          dsimp only [Y]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ P2all, ((8 : ℝ) / (p : ℝ)) * (16 * ((M : ℝ) / Real.log (M : ℝ)) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpIoc, hpPr⟩ := Finset.mem_filter.mp hp
          have hp_gt_z : z < p := (Finset.mem_Ioc.mp hpIoc).1
          have hp_le_L : p ≤ L := (Finset.mem_Ioc.mp hpIoc).2
          have hp5 : 5 ≤ p := by omega
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp_le_M : (p : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) :=
            (by exact_mod_cast hp_le_L : (p : ℝ) ≤ L).trans hL_le_M
          have hfilt : P.filter (fun l => p ∣ (K - l ^ 2)) =
              (Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ p ∣ (K - l ^ 2)) := by
            ext l; simp only [P, Finset.mem_filter]; tauto
          rw [hfilt]
          have hcnt := hQuad p hpPr.pos hpPr.squarefree hp_le_M
          rw [hpPr.primeFactors, Finset.card_singleton, pow_one, Nat.totient_prime hpPr] at hcnt
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hphi_ge : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hpPr.one_le, Nat.cast_one]; linarith
          have hcnt2 : (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ p ∣ (K - l ^ 2))).card : ℝ) ≤
              16 * ((M : ℝ) / Real.log (M : ℝ)) / (p : ℝ) := by
            calc (((Finset.Icc 1 M).filter (fun l => Nat.Prime l ∧ p ∣ (K - l ^ 2))).card : ℝ)
                ≤ 4 * ((2 : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) := hcnt
              _ ≤ 4 * ((2 : ℝ) / ((p : ℝ) / 2)) * ((M : ℝ) / Real.log (M : ℝ)) := by
                  gcongr
              _ = 16 * ((M : ℝ) / Real.log (M : ℝ)) / (p : ℝ) := by ring
          exact mul_le_mul_of_nonneg_left hcnt2 (by positivity)
      _ = 128 * ((M : ℝ) / Real.log (M : ℝ)) * ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 128 * ((M : ℝ) / Real.log (M : ℝ)) * (1 / (z : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
            fun _ _ _ => by positivity).trans (sum_inv_sq_tail z L (by omega))
      _ ≤ 256 * ((M : ℝ) / Real.log (M : ℝ)) / (z : ℝ) := by
          have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
          have hMnn : 0 ≤ (M : ℝ) / Real.log (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hlogM_pos.le
          have hdiv : 0 ≤ (M : ℝ) / Real.log (M : ℝ) / (z : ℝ) := div_nonneg hMnn hz_pos.le
          calc 128 * ((M : ℝ) / Real.log (M : ℝ)) * (1 / (z : ℝ))
              = 128 * ((M : ℝ) / Real.log (M : ℝ) / (z : ℝ)) := by ring
            _ ≤ 256 * ((M : ℝ) / Real.log (M : ℝ) / (z : ℝ)) := by linarith
            _ = 256 * ((M : ℝ) / Real.log (M : ℝ)) / (z : ℝ) := by ring
  have hexp_bound : ∀ l ∈ P, (zone2Prod (N - 2 * l ^ 2) z L) ^ 2 ≤
      1 + (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16) * Y l := by
    intro l hl
    have h1 := hB_le_expY l hl
    have h2 : Real.exp (Y l) - 1 ≤ Real.exp (Y l) * Y l := by
      have hadd := Real.add_one_le_exp (-(Y l))
      have hmul := mul_le_mul_of_nonneg_left hadd (Real.exp_pos (Y l)).le
      have hcancel : Real.exp (Y l) * Real.exp (-(Y l)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hcancel] at hmul
      linarith
    have hYnn : 0 ≤ Y l := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h3 : Real.exp (Y l) * Y l ≤ (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16) * Y l :=
      mul_le_mul_of_nonneg_right (hY_pt l) hYnn
    linarith
  have hfactor_le1 : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (256 / (z : ℝ)) ≤ 1 := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have hll20 : (Real.log (Real.log (N : ℝ))) ^ 20 =
        (Real.log (Real.log (N : ℝ))) ^ 16 * (Real.log (Real.log (N : ℝ))) ^ 4 := by ring
    rw [← mul_div_assoc, div_le_one hz_pos]
    calc Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 256
        = (Real.exp 48 * 512) * ((Real.log (Real.log (N : ℝ))) ^ 16 / 2) := by ring
      _ ≤ (Real.log (Real.log (N : ℝ))) ^ 4 * ((Real.log (Real.log (N : ℝ))) ^ 16 / 2) :=
          mul_le_mul_of_nonneg_right hzone2 (by positivity)
      _ = (Real.log (Real.log (N : ℝ))) ^ 20 / 2 := by rw [hll20]; ring
      _ ≤ (z : ℝ) := hz_ge
  calc ∑ l ∈ P, (zone2Prod (N - 2 * l ^ 2) z L) ^ 2
      ≤ ∑ l ∈ P, (1 + (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16) * Y l) :=
        Finset.sum_le_sum hexp_bound
    _ = (P.card : ℝ) + (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16) * ∑ l ∈ P, Y l := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    _ ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)) +
          (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16) * (256 * ((M : ℝ) / Real.log (M : ℝ)) / (z : ℝ)) :=
        (add_le_add hP_card (mul_le_mul_of_nonneg_left hY_sum_le (by positivity)))
    _ = 4 * ((M : ℝ) / Real.log (M : ℝ)) +
          (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (256 / (z : ℝ))) *
            ((M : ℝ) / Real.log (M : ℝ)) := by ring
    _ ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)) + 1 * ((M : ℝ) / Real.log (M : ℝ)) := by
        refine add_le_add le_rfl ?_
        exact mul_le_mul_of_nonneg_right hfactor_le1 (div_nonneg (Nat.cast_nonneg _) hlogM_pos.le)
    _ = 5 * ((M : ℝ) / Real.log (M : ℝ)) := by ring

theorem sum_primes_singular_sq_le
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∃ N_P : ℕ, 10000 ≤ N_P ∧ ∀ N M : ℕ,
      N_P ≤ N → Even N → (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
      ∑ l ∈ (Finset.Icc 1 M).filter Nat.Prime, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 ≤
        C_P * ((M : ℝ) / Real.log (M : ℝ)) := by
  obtain ⟨C_grh, hC_grh, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨M_cnt, hM_cnt16, hCard⟩ := card_primes_bounds_of_grh hC_grh hGrh
  obtain ⟨M_quad, hM_quad16, hQuad⟩ := card_primes_quad_dvd_le hC_grh hGrh
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  have ht_lll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_ll
  have hev_zJ : ∀ᶠ N : ℕ in atTop,
      (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ Real.log (Real.log (N : ℝ)) :=
    log_log_poly_one_lt_log 600 1500 (by norm_num) (by norm_num)
  have hev_zone2 : ∀ᶠ N : ℕ in atTop,
      Real.exp 48 * 512 ≤ (Real.log (Real.log (N : ℝ))) ^ 4 :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp ht_ll).eventually
      (eventually_ge_atTop (Real.exp 48 * 512))
  have hev_ll10 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    ht_ll.eventually (eventually_ge_atTop (10 : ℝ))
  have hev_lll2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
    ht_lll.eventually (eventually_ge_atTop (2 : ℝ))
  have hev_log_M : ∀ᶠ N : ℕ in atTop,
      (max M_cnt M_quad : ℝ) ≤ (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) ∧
      (Real.log (Real.log (N : ℝ))) ^ 20 + 2 ≤ Real.log (N : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp ht_log).eventually
      (eventually_ge_atTop (max M_cnt M_quad : ℝ))
    have hll_log : Tendsto (fun N : ℕ => ((Real.log (Real.log (N : ℝ))) ^ 20 + 2) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun u : ℝ => (Real.log u) ^ 20 / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 20 (by norm_num : (1 : ℝ) ≠ 0)
      have hb : Tendsto (fun u : ℝ => (2 : ℝ) / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hc : Tendsto (fun u : ℝ => ((Real.log u) ^ 20 + 2) / u) atTop (𝓝 0) := by
        simpa [add_div] using ha.add hb
      exact hc.comp ht_log
    filter_upwards [h1, hll_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      ht_log.eventually (eventually_gt_atTop (1 : ℝ))] with N h1' h2' hlog1
    exact ⟨h1', (div_le_one (by linarith)).mp h2'.le⟩
  have hev_Nsqrt : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ (1 / 2 : ℝ) + 4 ≤ (N : ℝ) / 2 := by
    have h1 : Tendsto (fun x : ℝ => 2 * x ^ (-(1 / 2 : ℝ)) + 4 / x) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).add
        (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 16] with N hlt h16
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlt.le hNpos.le
    have heq : (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + 4 / (N : ℝ)) * (N : ℝ) = 2 * (N : ℝ) ^ (1 / 2 : ℝ) + 4 := by
      rw [add_mul, mul_assoc, ← Real.rpow_add_one hNpos.ne', div_mul_cancel₀ _ hNpos.ne']
      norm_num
    dsimp only [Function.comp_apply] at hmul
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hev_zJ.and (hev_zone2.and (hev_ll10.and (hev_lll2.and (hev_log_M.and hev_Nsqrt)))))
  refine ⟨4 * Real.exp 6 * Real.sqrt ((4 + 4 * Real.exp 96) * 5), by positivity,
    max N₀ 10000, le_max_right .., fun N M hN hEven hMlo hMhi => ?_⟩
  obtain ⟨hzJ, hzone2, hll10, hlll2, ⟨hM_max, hzL⟩, _⟩ := hN₀ N ((le_max_left ..).trans hN)
  have hN10000 : 10000 ≤ N := (le_max_right ..).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_cnt : M_cnt ≤ M := by
    have : (M_cnt : ℝ) ≤ (M : ℝ) := (le_max_left ..).trans (hM_max.trans hMlo)
    exact_mod_cast this
  have hM_quad : M_quad ≤ M := by
    have : (M_quad : ℝ) ≤ (M : ℝ) := (le_max_right ..).trans (hM_max.trans hMlo)
    exact_mod_cast this
  have hM16 : 16 ≤ M := hM_cnt16.trans hM_cnt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hM2_le : 2 * M ^ 2 < N := by
    have hM2R : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((M : ℝ) ^ 2) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← pow_mul, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        norm_num; exact hMhi
      nlinarith [sq_nonneg ((M : ℝ) ^ 2), Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
    have hNgt : 2 * (M : ℝ) ^ 2 < (N : ℝ) := by nlinarith [show (10000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN10000]
    exact_mod_cast hNgt
  have hM2K : M ^ 2 ≤ K := by omega
  have hlog_le_M25 : Real.log (N : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 := Real.rpow_le_rpow (by positivity) hMlo (by norm_num : (0 : ℝ) ≤ 2 / 5)
    have h2 : ((Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) = Real.log (N : ℝ) := by
      rw [← Real.rpow_mul hlog_pos.le]; norm_num
    rwa [h2] at h1
  set L : ℕ := ⌊Real.log (N : ℝ)⌋₊
  set z : ℕ := ⌊(Real.log (Real.log (N : ℝ))) ^ 20⌋₊
  set J : ℕ := ⌊600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400⌋₊
  have hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ) := by
    have h1 : (Real.log (Real.log (N : ℝ))) ^ 20 - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (10 : ℝ) ^ 20 ≤ (Real.log (Real.log (N : ℝ))) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hll10 20
    linarith
  have hz4 : 4 ≤ z := by
    apply Nat.le_floor
    have h2 : (10 : ℝ) ^ 20 ≤ (Real.log (Real.log (N : ℝ))) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hll10 20
    push_cast; linarith [show (4 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hz_le_L : z ≤ L := Nat.floor_mono (by linarith)
  have hL4 : 4 ≤ L := hz4.trans hz_le_L
  have hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ) :=
    Nat.floor_le (by linarith [Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))])
  have hL_le_M : (L : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := hL_le_log.trans hlog_le_M25
  have hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlog_z : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
      have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
      calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
        _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
    have hJ_le : (J : ℝ) ≤ 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400 :=
      Nat.floor_le (by linarith)
    have hlog_prod : (J : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
      have hJ_nn : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
      calc (J : ℝ) * Real.log (z : ℝ)
          ≤ (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
              (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) := by nlinarith
        _ ≤ Real.log (Real.log (N : ℝ)) := hzJ
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hzJ_le_logN : (z : ℝ) ^ J ≤ Real.log (N : ℝ) := by
      rw [← Real.exp_log (pow_pos hz_pos J), ← Real.exp_log hlogN_pos]
      exact Real.exp_le_exp.mpr (by rwa [Real.log_pow])
    exact hzJ_le_logN.trans hlog_le_M25
  have hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
    have hsum := sum_prime_inv_le z hz4
    have hsum12 : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) ≤
        24 * Real.log (Real.log (z : ℝ)) + 72 := by
      have h1 : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) =
          12 * ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hllz : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) + 4 := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hlogz_le : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
        have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
        calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
          _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
      calc Real.log (Real.log (z : ℝ))
          ≤ Real.log (20 * Real.log (Real.log (Real.log (N : ℝ)))) := Real.log_le_log hlogz_pos hlogz_le
        _ = Real.log 20 + Real.log (Real.log (Real.log (Real.log (N : ℝ)))) :=
            Real.log_mul (by norm_num) (by linarith)
        _ ≤ Real.log (Real.log (Real.log (N : ℝ))) + 4 := by
            have h20 : Real.log 20 ≤ 4 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have hgt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h4]
              calc (20 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
                _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hgt 4
            have hlog_le : Real.log (Real.log (Real.log (Real.log (N : ℝ)))) ≤
                Real.log (Real.log (Real.log (N : ℝ))) := by
              have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log (Real.log (Real.log (N : ℝ))) by linarith)
              linarith
            linarith
    have hJ_lo : 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1399 ≤ (J : ℝ) := by
      have := Nat.sub_one_lt_floor (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400)
      linarith
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have hJ1 : 1 ≤ J := by apply Nat.le_floor; push_cast; linarith
  have hP_card := (hCard M hM_cnt).2
  have hQuadM := fun d hd1 hsq hd_le => hQuad M K d hM_quad hM2K hd1 hsq hd_le
  set P := (Finset.Icc 1 M).filter Nat.Prime
  let A : ℕ → ℝ := fun l => zone1Prod (N - 2 * l ^ 2) z
  let B : ℕ → ℝ := fun l => zone2Prod (N - 2 * l ^ 2) z L
  have hpt : ∀ l ∈ P,
      (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 ≤ 4 * Real.exp 6 * (A l * B l) := by
    intro l hl
    have hlM : l ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    have hv_pos : 0 < N - 2 * l ^ 2 := by
      have : l ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hlM 2
      omega
    have hv_le : N - 2 * l ^ 2 ≤ N := Nat.sub_le ..
    set v := N - 2 * l ^ 2
    unfold CentralSelberg.singular
    rw [← Finset.prod_pow]
    set Pv := v.primeFactors.filter (fun p : ℕ => 2 < p)
    set P3 := Pv.filter (fun p : ℕ => p = 3)
    set P1 := v.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z)
    set P2 := v.primeFactors.filter (fun p : ℕ => z < p ∧ p ≤ L)
    set P4 := v.primeFactors.filter (fun p : ℕ => L < p)
    have hPv_sub : Pv ⊆ P3 ∪ (P1 ∪ (P2 ∪ P4)) := by
      intro p hp
      obtain ⟨hpf, hgt2⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      by_cases h3 : p = 3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)
      · have hp5 : 5 ≤ p := by
          have := hpr.ne_one
          by_contra hlt
          have h4 : p = 4 := by omega
          subst h4; exact (by decide : ¬ Nat.Prime 4) hpr
        apply Finset.mem_union_right
        by_cases h1 : p ≤ z
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, hp5, h1⟩)
        · apply Finset.mem_union_right
          by_cases h2 : p ≤ L
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, by omega, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, by omega⟩)
    have hone_le : ∀ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), 1 ≤ (1 + 1 / ((p : ℝ) - 2)) ^ 2 := by
      intro p hp
      have hp_gt2 : 2 < p := by
        simp only [Finset.mem_union, Finset.mem_filter, P3, Pv, P1, P2, P4] at hp
        rcases hp with ⟨⟨_, h⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
      have hpos : 0 ≤ 1 / ((p : ℝ) - 2) := by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
        positivity
      nlinarith
    have hdisj1 : Disjoint P3 (P1 ∪ (P2 ∪ P4)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h3 : p = 3 := (Finset.mem_filter.mp hp1).2
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P4] at hp2
      rcases hp2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
    have hdisj2 : Disjoint P1 (P2 ∪ P4) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have hle : p ≤ z := (Finset.mem_filter.mp hp1).2.2
      simp only [Finset.mem_union, Finset.mem_filter, P2, P4] at hp2
      rcases hp2 with ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
    have hdisj3 : Disjoint P2 P4 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have hle : p ≤ L := (Finset.mem_filter.mp hp1).2.2
      have hgt : L < p := (Finset.mem_filter.mp hp2).2
      omega
    have hP3_le : ∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ 4 := by
      by_cases hmem3 : 3 ∈ P3
      · have heq : P3 = {3} := by
          ext p; simp only [Finset.mem_singleton]
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => h ▸ hmem3⟩
        rw [heq]; norm_num
      · have hemp : P3 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          exact hmem3 ((Finset.mem_filter.mp hp).2 ▸ hp)
        rw [hemp]; norm_num
    have hP4_le : ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp 6 :=
      zone3_prod_bound N v hN10000 hv_pos hv_le
    have hA_nn : 0 ≤ A l := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ B l := Finset.prod_nonneg fun _ _ => sq_nonneg _
    calc ∏ p ∈ Pv, (1 + 1 / ((p : ℝ) - 2)) ^ 2
        ≤ ∏ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), (1 + 1 / ((p : ℝ) - 2)) ^ 2 :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hPv_sub (fun _ _ => sq_nonneg _)
            (fun p hp _ => hone_le p hp)
      _ = (∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2) *
          (A l * (B l * ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2)) := by
          rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_union hdisj3]
          dsimp only [A, B, zone1Prod, zone2Prod]
      _ ≤ 4 * (A l * (B l * Real.exp 6)) := by
          have hP4_nn : 0 ≤ ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
          apply mul_le_mul hP3_le _ (mul_nonneg hA_nn (mul_nonneg hB_nn hP4_nn)) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP4_le hB_nn) hA_nn
      _ = 4 * Real.exp 6 * (A l * B l) := by ring
  have hZone1 := primes_zone1_sum_sq_le hC_grh hGrh N M K z J hKeq hM2K hz4 hJ1 hzJ_pow hJ_ge hP_card hQuadM hlogM_pos
  have hZone2 := primes_zone2_sum_sq_le N M K z L hKeq hM2K hz4 hL4 hL_le_log hL_le_M hll10 hz_ge hzone2 hP_card hQuadM hlogM_pos
  have hMlog_nn : 0 ≤ (M : ℝ) / Real.log (M : ℝ) := div_nonneg hM_pos.le hlogM_pos.le
  have hCS : ∑ l ∈ P, A l * B l ≤
      Real.sqrt ((4 + 4 * Real.exp 96) * 5) * ((M : ℝ) / Real.log (M : ℝ)) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt P A B
    have h2 : Real.sqrt (∑ l ∈ P, (A l) ^ 2) * Real.sqrt (∑ l ∈ P, (B l) ^ 2) ≤
        Real.sqrt ((4 + 4 * Real.exp 96) * ((M : ℝ) / Real.log (M : ℝ))) *
          Real.sqrt (5 * ((M : ℝ) / Real.log (M : ℝ))) :=
      mul_le_mul (Real.sqrt_le_sqrt hZone1) (Real.sqrt_le_sqrt hZone2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((4 + 4 * Real.exp 96) * ((M : ℝ) / Real.log (M : ℝ))) *
          Real.sqrt (5 * ((M : ℝ) / Real.log (M : ℝ))) =
        Real.sqrt ((4 + 4 * Real.exp 96) * 5) * ((M : ℝ) / Real.log (M : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      calc Real.sqrt (4 + 4 * Real.exp 96) * Real.sqrt ((M : ℝ) / Real.log (M : ℝ)) *
            (Real.sqrt 5 * Real.sqrt ((M : ℝ) / Real.log (M : ℝ)))
          = (Real.sqrt (4 + 4 * Real.exp 96) * Real.sqrt 5) *
              (Real.sqrt ((M : ℝ) / Real.log (M : ℝ)) * Real.sqrt ((M : ℝ) / Real.log (M : ℝ))) := by ring
        _ = Real.sqrt ((4 + 4 * Real.exp 96) * 5) * ((M : ℝ) / Real.log (M : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity), Real.mul_self_sqrt hMlog_nn]
    exact h1.trans (h2.trans_eq h3)
  calc ∑ l ∈ P, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2
      ≤ ∑ l ∈ P, 4 * Real.exp 6 * (A l * B l) := Finset.sum_le_sum hpt
    _ = 4 * Real.exp 6 * ∑ l ∈ P, A l * B l := by rw [← Finset.mul_sum]
    _ ≤ 4 * Real.exp 6 * (Real.sqrt ((4 + 4 * Real.exp 96) * 5) * ((M : ℝ) / Real.log (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = 4 * Real.exp 6 * Real.sqrt ((4 + 4 * Real.exp 96) * 5) * ((M : ℝ) / Real.log (M : ℝ)) := by ring

end

end Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.PrimeSieveL2
