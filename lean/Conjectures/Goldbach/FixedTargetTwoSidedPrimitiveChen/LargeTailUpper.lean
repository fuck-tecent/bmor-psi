import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.SmallPrimeSieve
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.ProductBVBounds
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.Term2Upper

/-!
# Two-Sided Primitive Chen: Large Forbidden-Prime Tail Bound

This module proves:
1. `chen_weighted_inequality_rough`: the Chen weighted sieve inequality with the large forbidden-prime
   tail restricted to `roughSet K0 N` (`largeTailRough K0 N`), so every element `p` has `N - p` free of
   all odd prime factors `< zM N`.
2. `large_q_tail_upper`: there exists an absolute constant `C_lg > 0` (independent of `K0`) such that
   for every `K0 ≥ 100` and all sufficiently large `N` with `12 ∣ N`,
   ```
   (largeTailRough K0 N).card ≤
     (C_lg / (K0 * Real.log (Real.log (N : ℝ)))) *
       ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ).
   ```
-/

namespace TwoSidedPrimitiveChen

open scoped BigOperators
open Finset Filter Topology
open Classical
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open GoldbachRoughFifth
open OAI.LargePrimeGaps
open Taske724d7d203de1af512de02c5_chen_triple_switch_aux

/-- Large forbidden-prime tail restricted to `roughSet K0 N`. -/
noncomputable def largeTailRough (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (roughSet K0 N).filter fun p => ∃ q ∈ Qlg K0 N, HMod.hMod p q = forbRes N q

/-! ### Section 1: Chen Weighted Inequality with `largeTailRough` -/

theorem chen_weighted_inequality_rough {K0 : ℝ} {N : ℕ} (h12 : 12 ∣ N) (hN : 1000 ≤ N)
    (hy0 : y0 K0 N < zM N) (hz : zM N < N / 3) :
    ((roughSet K0 N).card : ℝ) -
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N),
        ((sliceSet K0 N q).card : ℝ)) -
      (1 / 2 : ℝ) * ((tripleSet K0 N).card : ℝ) -
      ((largeTailRough K0 N).card : ℝ) -
      ((sqBadSet N).card : ℝ) ≤
    ((goodSet N).card : ℝ) := by
  let Qmid := (Finset.Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N)
  have hsum_swap :
      (∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) =
        ∑ p ∈ roughSet K0 N, (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by
    simp only [sliceSet, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  let T3p := (roughSet K0 N).filter fun p => N - p ∈ tripleSet K0 N
  have hT3_le : T3p.card ≤ (tripleSet K0 N).card := by
    refine Finset.card_le_card_of_injOn (fun p => N - p)
      (fun p hp => (Finset.mem_filter.mp hp).2) ?_
    intro p1 hp1 p2 hp2 heq
    have h1 : p1 ≤ N := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2; omega
    have h2 : p2 ≤ N := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2; omega
    dsimp only at heq
    omega
  have hpt : ∀ p ∈ roughSet K0 N,
      (1 : ℝ) - (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) -
        (if p ∈ T3p then (1 / 2 : ℝ) else 0) -
        (if p ∈ largeTailRough K0 N then (1 : ℝ) else 0) -
        (if p ∈ sqBadSet N then (1 : ℝ) else 0) ≤
      (if p ∈ goodSet N then (1 : ℝ) else 0) := by
    intro p hp
    by_cases hgood : p ∈ goodSet N
    · rw [ite_eq_left hgood]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if p ∈ largeTailRough K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    rw [ite_eq_right hgood]
    by_cases hlg : p ∈ largeTailRough K0 N
    · rw [ite_eq_left hlg]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    by_cases hsq : p ∈ sqBadSet N
    · rw [ite_eq_left hsq]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if p ∈ largeTailRough K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    obtain ⟨hpI, hpP, hU1, hU2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmI, hmRough, hqsm⟩ := roughSet_complement_props h12 hN hz hp
    set m := N - p
    have hp_lt : p < N := by have := (Finset.mem_Icc.mp hpI).2; omega
    have hp_odd : Odd p := hpP.odd_of_ne_two (by have := (Finset.mem_Icc.mp hpI).1; omega)
    have hcop_all : ∀ q ∈ Q0 N, HMod.hMod p q ≠ forbRes N q := by
      intro q hq
      by_cases hle : q ≤ y0 K0 N
      · exact hqsm q (Finset.mem_filter.mpr ⟨hq, hle⟩)
      · intro heq
        exact hlg (Finset.mem_filter.mpr ⟨hp, q, Finset.mem_filter.mpr ⟨hq, by omega⟩, heq⟩)
    have htwo := (two_sided_coprime_iff h12 (by omega) hp_odd hp_lt).mpr hcop_all
    have hm_not_good : ¬ (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r) := by
      intro hok
      exact hgood (Finset.mem_filter.mpr ⟨hpI, hpP, hok, htwo.1, htwo.2⟩)
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hmI).1; unfold Mof at this; omega
    have hm_gt1 : 1 < m := by have := (Finset.mem_Ioc.mp hmI).1; unfold Mof at this; omega
    have hm_sf : Squarefree m := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hqP hq2
      have hqm : q ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans (dvd_mul_left q q) hq2, hm_pos.ne'⟩
      exact hsq (Finset.mem_filter.mpr ⟨hpI, q, hmRough q hqm, hq2⟩)
    have hm_prod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hm_sf
    have hcard_ge3 : 3 ≤ m.primeFactors.card := by
      by_contra hlt
      have hcases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [Finset.card_eq_zero] at h0; rw [h0, Finset.prod_empty] at hm_prod; omega
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
        rw [hq, Finset.prod_singleton] at hm_prod
        have hqP : q.Prime := (Nat.mem_primeFactors.mp (hq ▸ Finset.mem_singleton_self q)).1
        exact hm_not_good (Or.inl (hm_prod ▸ hqP))
      · obtain ⟨q, r, hqr, heq⟩ := Finset.card_eq_two.mp h2
        rw [heq, Finset.prod_pair hqr] at hm_prod
        have hqP : q.Prime := (Nat.mem_primeFactors.mp (heq ▸ Finset.mem_insert_self q {r})).1
        have hrP : r.Prime := (Nat.mem_primeFactors.mp
          (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r))).1
        rcases lt_or_gt_of_ne hqr with hlt' | hgt'
        · exact hm_not_good (Or.inr ⟨q, r, hqP, hrP, hlt', hm_prod.symm⟩)
        · exact hm_not_good (Or.inr ⟨r, q, hrP, hqP, hgt', by linarith [mul_comm q r]⟩)
    have hm_lt_cube : m < (yM N + 1) ^ 3 := by
      have hmM : (m : ℝ) ≤ (Mof N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hmI).2
      have hy : (Mof N : ℝ) ^ (1 / 3 : ℝ) < ((yM N : ℕ) : ℝ) + 1 := by
        unfold yM Taske724d7d203de1af512de02c5_root; exact Nat.lt_floor_add_one _
      have hM_nonneg : (0 : ℝ) ≤ (Mof N : ℝ) := by positivity
      have hcube : (Mof N : ℝ) < (((yM N : ℕ) : ℝ) + 1) ^ 3 := by
        have h := pow_lt_pow_left₀ hy (Real.rpow_nonneg hM_nonneg _) (by norm_num : 3 ≠ 0)
        have h3 : ((Mof N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (Mof N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg]; norm_num
        rwa [h3] at h
      have hreal : (m : ℝ) < (((yM N + 1 : ℕ) : ℝ)) ^ 3 := by push_cast; linarith
      exact_mod_cast hreal
    have hmid_eq : Qmid.filter (fun q => q ∣ m) = m.primeFactors.filter (fun q => q ≤ yM N) := by
      ext q
      simp only [Qmid, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨⟨_, hqy⟩, hqP, _⟩, hqm⟩
        exact ⟨⟨hqP, hqm, hm_pos.ne'⟩, hqy⟩
      · rintro ⟨⟨hqP, hqm, _⟩, hqy⟩
        have hqz : zM N ≤ q := hmRough q (Nat.mem_primeFactors.mpr ⟨hqP, hqm, hm_pos.ne'⟩)
        have hqnotN : ¬ q ∣ N := by
          intro hqN
          have hqp : q ∣ p := by
            have := Nat.dvd_sub hqN hqm
            rwa [show N - (N - p) = p by omega] at this
          have hqp_eq := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
          have hy_lt : yM N < N / 3 := by
            have hMle : Mof N ≤ N := by unfold Mof; omega
            have hyR : (yM N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
              unfold yM Taske724d7d203de1af512de02c5_root
              exact (Nat.floor_le (by positivity)).trans
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMle) (by norm_num))
            have hcube : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            have hN3 : (N : ℝ) < (((N / 3 : ℕ) : ℝ)) ^ (3 : ℕ) := by
              have h300 : (300 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 300 ≤ N / 3)
              have hNle : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by
                have : N ≤ 3 * (N / 3) + 2 := by omega
                exact_mod_cast this
              have hsq : (90000 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (2 : ℕ) := by nlinarith
              have hcub : ((N / 3 : ℕ) : ℝ) ^ (3 : ℕ) = ((N / 3 : ℕ) : ℝ) * ((N / 3 : ℕ) : ℝ) ^ (2 : ℕ) := by ring
              nlinarith
            have hlt' : (yM N : ℝ) < ((N / 3 : ℕ) : ℝ) := by
              by_contra hge; push Not at hge
              have := pow_le_pow_left₀ (by positivity) hge 3
              have hy3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hyR 3
              linarith
            exact_mod_cast hlt'
          have := (Finset.mem_Icc.mp hpI).1
          omega
        exact ⟨⟨⟨hqz, hqy⟩, hqP, hqnotN⟩, hqm⟩
    set S_le := m.primeFactors.filter (fun q => q ≤ yM N)
    set S_gt := m.primeFactors.filter (fun q => ¬ q ≤ yM N)
    have hdisj : Disjoint S_le S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S_le ∪ S_gt = m.primeFactors := by
      ext q; simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter]; tauto
    have hcard_split : m.primeFactors.card = S_le.card + S_gt.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hgt_le2 : S_gt.card ≤ 2 := by
      by_contra hgt3; push Not at hgt3
      have hpow : (yM N + 1) ^ S_gt.card ≤ ∏ q ∈ S_gt, q := by
        calc (yM N + 1) ^ S_gt.card = ∏ _q ∈ S_gt, (yM N + 1) := by rw [Finset.prod_const]
          _ ≤ ∏ q ∈ S_gt, q := Finset.prod_le_prod fun q hq => by
              have := (Finset.mem_filter.mp hq).2; omega
      have hprod_le : ∏ q ∈ S_gt, q ≤ m := by
        have hdvd : (∏ q ∈ S_gt, q) ∣ ∏ q ∈ m.primeFactors, q :=
          Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
        rw [hm_prod] at hdvd
        exact Nat.le_of_dvd hm_pos hdvd
      have h3le : (yM N + 1) ^ 3 ≤ (yM N + 1) ^ S_gt.card := Nat.pow_le_pow_right (by omega) hgt3
      omega
    have hle_pos : 1 ≤ S_le.card := by omega
    by_cases h2 : 2 ≤ S_le.card
    · rw [hmid_eq]
      have h2r : (2 : ℝ) ≤ (S_le.card : ℝ) := by exact_mod_cast h2
      have hT : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have hL : (0 : ℝ) ≤ if p ∈ largeTailRough K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hS : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · have hSle1 : S_le.card = 1 := by omega
      have hSgt2 : S_gt.card = 2 := by omega
      obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp hSle1
      obtain ⟨q2, q3, hq23_ne, hSgt_eq⟩ := Finset.card_eq_two.mp hSgt2
      have hp1_mem : p1 ∈ S_le := hp1_eq ▸ Finset.mem_singleton_self p1
      have hq2_mem : q2 ∈ S_gt := hSgt_eq ▸ Finset.mem_insert_self q2 {q3}
      have hq3_mem : q3 ∈ S_gt := hSgt_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q3)
      have hp1P : p1.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp1_mem).1).1
      have hq2P : q2.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq2_mem).1).1
      have hq3P : q3.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq3_mem).1).1
      have hp1_z : zM N ≤ p1 := hmRough p1 (Finset.mem_filter.mp hp1_mem).1
      have hp1_y : p1 ≤ yM N := (Finset.mem_filter.mp hp1_mem).2
      have hq2_y : yM N < q2 := by have := (Finset.mem_filter.mp hq2_mem).2; omega
      have hq3_y : yM N < q3 := by have := (Finset.mem_filter.mp hq3_mem).2; omega
      have hm_eq : m = p1 * q2 * q3 := by
        have hpr := hm_prod.symm
        rw [← hunion, Finset.prod_union hdisj, hp1_eq, hSgt_eq,
          Finset.prod_singleton, Finset.prod_pair hq23_ne] at hpr
        linarith [mul_assoc p1 q2 q3]
      have hm_raw : m ∈ Taske724d7d203de1af512de02c5_tripleRaw (Mof N) := by
        unfold Taske724d7d203de1af512de02c5_tripleRaw
        refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
        rcases lt_or_gt_of_ne hq23_ne with hlt' | hgt'
        · exact ⟨p1, q2, q3, hp1P, hq2P, hq3P, hp1_z, hp1_y, hq2_y, hlt'.le, hm_eq⟩
        · exact ⟨p1, q3, q2, hp1P, hq3P, hq2P, hp1_z, hp1_y, hq3_y, hgt'.le, by rw [hm_eq]; ring⟩
      have hm_U1 : U1 K0 N m := by
        intro q hq hbad
        apply hU1 q hq
        rcases hbad with hmodN | ⟨hqsm', hmodF⟩
        · left
          have hmeq : m ≡ N [MOD q] := hmodN
          have hmq : q ∣ N - m := (Nat.modEq_iff_dvd' (by omega : m ≤ N)).mp hmeq
          have hpq : q ∣ p := by rwa [show N - m = p by omega] at hmq
          have hqP := (Finset.mem_filter.mp hq).2.1
          have := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hpq
          have hqle : q ≤ y0 K0 N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
          have := (Finset.mem_Icc.mp hpI).1
          omega
        · right
          have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hqsm').1
          exact ⟨hqsm', (forbRes_symm h12 (by omega) hq0 (by omega)).mpr hmodF⟩
      have hm_tri : m ∈ tripleSet K0 N := by
        refine Finset.mem_filter.mpr ⟨hm_raw, ?_, hm_U1⟩
        rwa [show N - m = p by omega]
      have hp_T3p : p ∈ T3p := Finset.mem_filter.mpr ⟨hp, hm_tri⟩
      rw [hmid_eq, hSle1, ite_eq_left hp_T3p]
      have hL : (0 : ℝ) ≤ if p ∈ largeTailRough K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hS : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      push_cast; linarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum
  have h_good : (∑ p ∈ roughSet K0 N, (if p ∈ goodSet N then (1 : ℝ) else 0)) ≤
      ((goodSet N).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have h_T3 : (∑ p ∈ roughSet K0 N, (if p ∈ T3p then (1 / 2 : ℝ) else 0)) ≤
      (1 / 2 : ℝ) * ((tripleSet K0 N).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (roughSet K0 N).filter (fun p => p ∈ T3p) ⊆ T3p :=
      fun p hp => (Finset.mem_filter.mp hp).2
    have h1 : (((roughSet K0 N).filter (fun p => p ∈ T3p)).card : ℝ) ≤ ((tripleSet K0 N).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans hT3_le
    linarith
  have h_lg : (∑ p ∈ roughSet K0 N, (if p ∈ largeTailRough K0 N then (1 : ℝ) else 0)) ≤
      ((largeTailRough K0 N).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have h_sq : (∑ p ∈ roughSet K0 N, (if p ∈ sqBadSet N then (1 : ℝ) else 0)) ≤
      ((sqBadSet N).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  linarith [hsum, hsum_swap, h_good, h_T3, h_lg, h_sq]

/-! ### Section 2: Cardinality and Reciprocal-Sum Bounds on `Qlg K0 N` -/

/-- Product of all primes in `Q0 N` divides `((N - 2) / 2) * ((N + 2) / 2)`. -/
lemma prod_Q0_le_sq {N : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) :
    ∏ q ∈ Q0 N, q ≤ N * N := by
  have hdisj := Qminus_Qplus_disjoint h12 hN
  have hprod_dvd : ∀ m : ℕ, 0 < m → (∏ q ∈ m.primeFactors, q) ∣ m := by
    intro m hm
    have hsub : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime) → (∀ r ∈ S, r ∣ m) → (∏ r ∈ S, r) ∣ m := by
      intro S
      induction S using Finset.induction with
      | empty => intro _ _; simp
      | @insert a s has ih =>
        intro hP hd
        have haP := hP a (Finset.mem_insert_self a s)
        have hsP : ∀ r ∈ s, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
        have hsd : ∀ r ∈ s, r ∣ m := fun r hr => hd r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime a (∏ r ∈ s, r) := by
          rw [Nat.coprime_prod_right_iff]
          intro r hr
          exact (Nat.coprime_primes haP (hsP r hr)).mpr (fun e => has (e ▸ hr))
        rw [Finset.prod_insert has]
        exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s)) (ih hsP hsd)
    exact hsub m.primeFactors (fun r hr => (Nat.mem_primeFactors.mp hr).1)
      (fun r hr => (Nat.mem_primeFactors.mp hr).2.1)
  have hm1 : 0 < (N - 2) / 2 := by omega
  have hm2 : 0 < (N + 2) / 2 := by omega
  have h1 : ∏ q ∈ Qminus N, q ≤ (N - 2) / 2 := Nat.le_of_dvd hm1 (hprod_dvd _ hm1)
  have h2 : ∏ q ∈ Qplus N, q ≤ (N + 2) / 2 := Nat.le_of_dvd hm2 (hprod_dvd _ hm2)
  have hmul : (N - 2) / 2 * ((N + 2) / 2) ≤ N * N :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold Q0
  rw [Finset.prod_union hdisj]
  exact (Nat.mul_le_mul h1 h2).trans hmul

/-- Cardinality and reciprocal-totient sum bounds for `Qlg K0 N`. -/
lemma Qlg_card_and_recip_bounds {K0 : ℝ} (hK0 : 100 ≤ K0) {N : ℕ}
    (h12 : 12 ∣ N) (hN : 1000 ≤ N) :
    ((Qlg K0 N).card : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ∧
    (∑ q ∈ Qlg K0 N, (1 : ℝ) / (q.totient : ℝ)) ≤
      4 / (K0 * Real.log (Real.log (N : ℝ))) ∧
    (((Qlg K0 N).filter (fun q : ℕ => (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ))).card : ℕ) ≤ 20 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 9 ≤ N)
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have : (1 : ℝ) < Real.log (N : ℝ) := by linarith
    exact Real.log_pos this
  have hsub0 : Qlg K0 N ⊆ Q0 N := Finset.filter_subset _ _
  have hprod_le_N2 : ((∏ q ∈ Qlg K0 N, q : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
    have h1 : ∏ q ∈ Qlg K0 N, q ≤ ∏ q ∈ Q0 N, q := by
      have hdvd : (∏ q ∈ Qlg K0 N, q) ∣ ∏ q ∈ Q0 N, q :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub0
      have hpos : 0 < ∏ q ∈ Q0 N, q :=
        Finset.prod_pos fun q hq => (Q0_props h12 (by omega) hq).1.pos
      exact Nat.le_of_dvd hpos hdvd
    have h2 : ∏ q ∈ Qlg K0 N, q ≤ N * N := h1.trans (prod_Q0_le_sq h12 (by omega))
    have hR : ((∏ q ∈ Qlg K0 N, q : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [sq] using hR
  -- Part 1: `(Qlg K0 N).card ≤ 2 * log N / log (log N)`
  have hKlog_ge : (200 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith
  have hcard : ((Qlg K0 N).card : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    have hpow : (K0 * Real.log (N : ℝ)) ^ (Qlg K0 N).card ≤ (N : ℝ) ^ (2 : ℕ) := by
      have h1 : (K0 * Real.log (N : ℝ)) ^ (Qlg K0 N).card ≤ ∏ q ∈ Qlg K0 N, (q : ℝ) := by
        rw [← Finset.prod_const]
        refine TSw_prod_le_prod (fun q hq => ?_) (fun _ _ => by linarith) (fun q _ => Nat.cast_nonneg q)
        have hgt : y0 K0 N < q := (Finset.mem_filter.mp hq).2
        have hy_ge : K0 * Real.log (N : ℝ) ≤ (y0 K0 N : ℝ) := Nat.le_ceil _
        have hq_ge : (y0 K0 N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hgt.le
        linarith
      rw [← Nat.cast_prod] at h1
      exact h1.trans hprod_le_N2
    have hlog_pow := Real.log_le_log (pow_pos (by linarith) _) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    have hlogK : Real.log (Real.log (N : ℝ)) ≤ Real.log (K0 * Real.log (N : ℝ)) :=
      Real.log_le_log hlogN_pos (by nlinarith)
    have hmul : ((Qlg K0 N).card : ℝ) * Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg _)).trans hlog_pow
    exact (le_div_iff₀ hll_pos).mpr hmul
  -- Part 2: `∑_{q ∈ Qlg} 1 / φ(q) ≤ 4 / (K0 * log (log N))`
  have hrecip : (∑ q ∈ Qlg K0 N, (1 : ℝ) / (q.totient : ℝ)) ≤
      4 / (K0 * Real.log (Real.log (N : ℝ))) := by
    have hper : ∀ q ∈ Qlg K0 N, (1 : ℝ) / (q.totient : ℝ) ≤ 2 / (K0 * Real.log (N : ℝ)) := by
      intro q hq
      have hqP := (Q0_props h12 (by omega) (hsub0 hq)).1
      have hgt : y0 K0 N < q := (Finset.mem_filter.mp hq).2
      have hq_ge : K0 * Real.log (N : ℝ) ≤ (q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
      rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
      have hsub_ge : (K0 * Real.log (N : ℝ)) / 2 ≤ (q : ℝ) - 1 := by linarith
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < (K0 * Real.log (N : ℝ)) / 2) hsub_ge
      rwa [one_div_div] at h1
    calc (∑ q ∈ Qlg K0 N, (1 : ℝ) / (q.totient : ℝ))
        ≤ ∑ _q ∈ Qlg K0 N, (2 / (K0 * Real.log (N : ℝ))) := Finset.sum_le_sum hper
      _ = ((Qlg K0 N).card : ℝ) * (2 / (K0 * Real.log (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) * (2 / (K0 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 / (K0 * Real.log (Real.log (N : ℝ))) := by
          field_simp [hlogN_pos.ne', hll_pos.ne', (show K0 ≠ 0 by linarith)]
          ring
  -- Part 3: `(Qlg2).card ≤ 20`
  have hQ2 : (((Qlg K0 N).filter (fun q : ℕ => (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ))).card : ℕ) ≤ 20 := by
    set Q2 := (Qlg K0 N).filter (fun q : ℕ => (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ))
    have hprod2 : ((∏ q ∈ Q2, q : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
      have hdvd : (∏ q ∈ Q2, q) ∣ ∏ q ∈ Qlg K0 N, q :=
        Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
      have hpos : 0 < ∏ q ∈ Qlg K0 N, q :=
        Finset.prod_pos fun q hq => (Q0_props h12 (by omega) (hsub0 hq)).1.pos
      have hle : ((∏ q ∈ Q2, q : ℕ) : ℝ) ≤ ((∏ q ∈ Qlg K0 N, q : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos hdvd
      exact hle.trans hprod_le_N2
    have hpow2 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ Q2.card ≤ (N : ℝ) ^ (2 : ℕ) := by
      have h1 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ Q2.card ≤ ∏ q ∈ Q2, (q : ℝ) := by
        rw [← Finset.prod_const]
        refine TSw_prod_le_prod (fun q hq => (Finset.mem_filter.mp hq).2.le)
          (fun _ _ => by positivity) (fun q _ => Nat.cast_nonneg q)
      rw [← Nat.cast_prod] at h1
      exact h1.trans hprod2
    have hN20 : (N : ℝ) ^ (2 : ℕ) = ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    rw [hN20] at hpow2
    have hgt1 : (1 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
    by_contra hgt; push Not at hgt
    have hlt : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (20 : ℕ) < ((N : ℝ) ^ (1 / 10 : ℝ)) ^ Q2.card :=
      pow_lt_pow_right₀ hgt1 hgt
    linarith
  exact ⟨hcard, hrecip, hQ2⟩

/-! ### Section 3: Trivial Arithmetic-Progression Count for Very Large `q` -/

lemma ap_count_Icc_le (N q r : ℕ) (hq : 0 < q) :
    (((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = r)).card : ℝ) ≤
      (N : ℝ) / (q : ℝ) + 1 := by
  have hsub : Set.MapsTo (fun p : ℕ => p / q)
      (↑((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = r)))
      (↑(Finset.range (N / q + 1))) := by
    intro p hp
    have hpI := (Finset.mem_filter.mp hp).1
    have hp_le : p ≤ N := by have := (Finset.mem_Icc.mp hpI).2; omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hp_le))
  have hinj : Set.InjOn (fun p : ℕ => p / q)
      (↑((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = r))) := by
    intro p1 hp1 p2 hp2 heq
    have hm1 : HMod.hMod p1 q = r := (Finset.mem_filter.mp hp1).2
    have hm2 : HMod.hMod p2 q = r := (Finset.mem_filter.mp hp2).2
    have hd1 := Nat.div_add_mod p1 q
    have hd2 := Nat.div_add_mod p2 q
    dsimp only at heq
    rw [← hd1, ← hd2, heq]
    change q * (p2 / q) + HMod.hMod p1 q = q * (p2 / q) + HMod.hMod p2 q
    rw [hm1, hm2]
  have hcard := Finset.card_le_card_of_injOn (fun p => p / q) hsub hinj
  rw [Finset.card_range] at hcard
  have hR : (((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = r)).card : ℝ) ≤
      ((N / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
  linarith

/-! ### Section 4: Per-Prime Upper Rosser Sieve on `P_all \ {q}` and Single-`q` BV Bound -/

/-- All odd primes `< u` not dividing `N` and distinct from `q`. -/
noncomputable def PallNe (N u q : ℕ) : Finset ℕ :=
  (Finset.Ico 3 u).filter fun r => r.Prime ∧ ¬ r ∣ N ∧ r ≠ q

/-- Product of `PallNe N u q`. -/
noncomputable def PallNeProd (N u q : ℕ) : ℕ := ∏ r ∈ PallNe N u q, r

lemma PallNeProd_squarefree (N u q : ℕ) : Squarefree (PallNeProd N u q) :=
  squarefree_prod_of_primes (PallNe N u q) (fun r hr => (Finset.mem_filter.mp hr).2.1)

lemma PallNeProd_primeFactors (N u q : ℕ) : (PallNeProd N u q).primeFactors = PallNe N u q :=
  primeFactors_prod_of_primes (PallNe N u q) (fun r hr => (Finset.mem_filter.mp hr).2.1)

/-- BoundingSieve on `PallNeProd N u q` with `progressionDensity`. -/
noncomputable def pallNeSieve (N u q : ℕ) : BoundingSieve where
  support := ∅
  prodPrimes := PallNeProd N u q
  prodPrimes_squarefree := PallNeProd_squarefree N u q
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 1
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [progressionDensity_prime hp]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact div_pos one_pos (by linarith)
  nu_lt_one_of_prime := fun p hp hd => by
    have hmem : p ∈ PallNe N u q := by
      rw [← PallNeProd_primeFactors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, (PallNeProd_squarefree N u q).ne_zero⟩
    have hr3 : 3 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hr3
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

lemma pallNeSieve_local :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N u q : ℕ, HasDimensionOneLocalProductBound (pallNeSieve N u q) K := by
  obtain ⟨K0, _, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 K0, le_max_left _ _, fun N u q z₁ z₂ hz₁ hz12 => ?_⟩
  have hsub : ∀ p ∈ ((pallNeSieve N u q).prodPrimes.primeFactors.filter
      (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)), p.Prime ∧ 2 < p := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    change p ∈ (PallNeProd N u q).primeFactors at h1
    rw [PallNeProd_primeFactors] at h1
    exact ⟨(Finset.mem_filter.mp h1).2.1, by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).1; omega⟩
  have h1 := hbound _ hsub z₁ z₂ hz₁ hz12 (fun p hp => (Finset.mem_filter.mp hp).2)
  have heq : ∏ p ∈ ((pallNeSieve N u q).prodPrimes.primeFactors.filter
        (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)), (1 - (pallNeSieve N u q).nu p)⁻¹ =
      ∏ p ∈ ((pallNeSieve N u q).prodPrimes.primeFactors.filter
        (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    change (1 - progressionDensity p)⁻¹ = _
    rw [progressionDensity_prime (hsub p hp).1]
  rw [heq]
  have hlog2 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have h1K : 1 + K0 / Real.log z₁ ≤ 1 + max 2 K0 / Real.log z₁ := by
    gcongr
    exact le_max_right _ _
  have hlog_rat : 0 ≤ Real.log z₂ / Real.log z₁ :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  exact h1.trans (mul_le_mul_of_nonneg_left h1K hlog_rat)

lemma pallNeSieve_mainSum_eq (N u q : ℕ) (w : ℕ → ℝ) :
    (pallNeSieve N u q).mainSum w =
      ∑ d ∈ (PallNeProd N u q).divisors, w d / (d.totient : ℝ) := by
  unfold BoundingSieve.mainSum
  refine Finset.sum_congr rfl fun d _ => ?_
  change w d * ((d.totient : ℝ)⁻¹) = _
  rw [div_eq_mul_inv]

lemma pallNeSieve_V_le_two_VallNotN {N u q : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hq : q ∈ Q0 N) :
    suzukiVProduct (pallNeSieve N u q) (u : ℝ) ≤ 2 * VallNotN N u := by
  have hVeq : suzukiVProduct (pallNeSieve N u q) (u : ℝ) =
      ∏ r ∈ PallNe N u q, (1 - 1 / ((r : ℝ) - 1)) := by
    unfold suzukiVProduct
    change ∏ r ∈ (PallNeProd N u q).primeFactors.filter (fun r : ℕ => (r : ℝ) < (u : ℝ)),
      (1 - progressionDensity r) = _
    rw [PallNeProd_primeFactors]
    have hflt : (PallNe N u q).filter (fun r : ℕ => (r : ℝ) < (u : ℝ)) = PallNe N u q := by
      refine Finset.filter_eq_self.mpr fun r hr => ?_
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
    rw [hflt]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [progressionDensity_prime (Finset.mem_filter.mp hr).2.1]
  rw [hVeq]
  let Sall := (Finset.Icc 3 (u - 1)).filter (fun r => r.Prime ∧ ¬ r ∣ N)
  have hsub : PallNe N u q ⊆ Sall := by
    intro r hr
    obtain ⟨hI, hP, hnotN, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hP, hnotN⟩
  have hsdiff : Sall \ PallNe N u q ⊆ {q} := by
    intro r hr
    obtain ⟨hS, hnot⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hI, hP, hnotN⟩ := Finset.mem_filter.mp hS
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    rw [Finset.mem_singleton]
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, hP, hnotN, hne⟩)
  have hsplit : VallNotN N u = (∏ r ∈ Sall \ PallNe N u q, (1 - 1 / ((r : ℝ) - 1))) *
      (∏ r ∈ PallNe N u q, (1 - 1 / ((r : ℝ) - 1))) := by
    unfold VallNotN
    exact (Finset.prod_sdiff hsub).symm
  have hq5 : 5 ≤ q := (Q0_props h12 hN hq).2.1
  have hfac_ge : (1 / 2 : ℝ) ≤ ∏ r ∈ Sall \ PallNe N u q, (1 - 1 / ((r : ℝ) - 1)) := by
    by_cases hmem : q ∈ Sall \ PallNe N u q
    · have heq : Sall \ PallNe N u q = {q} := Finset.Subset.antisymm hsdiff
        (Finset.singleton_subset_iff.mpr hmem)
      rw [heq, Finset.prod_singleton]
      have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
      have : 1 / ((q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · have hemp : Sall \ PallNe N u q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        have hreq : r = q := Finset.mem_singleton.mp (hsdiff hr)
        exact hmem (hreq ▸ hr)
      rw [hemp, Finset.prod_empty]; norm_num
  have hnn : 0 ≤ ∏ r ∈ PallNe N u q, (1 - 1 / ((r : ℝ) - 1)) := by
    refine Finset.prod_nonneg fun r hr => ?_
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
    have : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfac_ge hnn
  linarith

/-- Single-`q` upper sieve + BV expansion for `T_q = (roughSet K0 N).filter (p % q = forbRes N q)`. -/
lemma single_q_tail_weighted_le {K0 : ℝ} {N u D q : ℕ}
    (h12 : 12 ∣ N) (hN : 1000 ≤ N) (hz_lt : zM N < N / 3) (hu_le : u ≤ zM N)
    (hq : q ∈ Qlg K0 N) (hcert : IsUpperRosserCertificate (PallNeProd N u q) D) :
    let Tq := (roughSet K0 N).filter (fun p => HMod.hMod p q = forbRes N q)
    let wB := upperRosserWeight (PallNeProd N u q) D
    Real.log ((N / 3 : ℕ) : ℝ) * (Tq.card : ℝ) ≤
      ((Mof N : ℝ) / 2) / (q.totient : ℝ) * (pallNeSieve N u q).mainSum wB +
      ∑ d ∈ (PallNeProd N u q).divisors.filter (fun d => d < D),
        ((endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
         (endpointError ((N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
         (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := by
  intro Tq wB
  have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hq).1
  obtain ⟨hqP, hq5, hqnotN⟩ := Q0_props h12 (by omega) hq0
  obtain ⟨hfr_lt, hfr_cop, _⟩ := forbRes_props h12 (by omega) hq0
  have hsub : Tq ⊆ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = forbRes N q) := by
    intro p hp
    obtain ⟨hpR, hmod⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI, hpP, _, _⟩ := Finset.mem_filter.mp hpR
    obtain ⟨hpLo, hpHi⟩ := Finset.mem_Icc.mp hpI
    have hp_ne : p ≠ N / 3 := by
      intro heq
      obtain ⟨k, rfl⟩ := h12
      have h2 : 2 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp h2
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpHi⟩, hmod⟩
  -- Step 1: Pointwise sieve upper bound
  have hpt : Real.log ((N / 3 : ℕ) : ℝ) * (Tq.card : ℝ) ≤
      ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = forbRes N q),
        bvPrimeWeight p *
          (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0)) := by
    have h1 : Real.log ((N / 3 : ℕ) : ℝ) * (Tq.card : ℝ) ≤ ∑ p ∈ Tq, bvPrimeWeight p := by
      have hconst : Real.log ((N / 3 : ℕ) : ℝ) * (Tq.card : ℝ) =
          ∑ _p ∈ Tq, Real.log ((N / 3 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpI, hpP, _, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      unfold bvPrimeWeight; rw [ite_eq_left hpP]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N / 3))
        (by exact_mod_cast (Finset.mem_Icc.mp hpI).1)
    have hsum_gcd : ∀ n : ℕ,
        (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ n then 1 else 0)) =
          ∑ d ∈ (Nat.gcd (PallNeProd N u q) n).divisors, wB d := by
      intro n
      have hflt : (PallNeProd N u q).divisors.filter (fun d => d ∣ n) =
          (Nat.gcd (PallNeProd N u q) n).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdP, hP0⟩, hdn⟩
          exact ⟨⟨hdP, hdn⟩, by
            intro hg0; exact hP0 (Nat.eq_zero_of_gcd_eq_zero_left hg0)⟩
        · rintro ⟨⟨hdP, hdn⟩, _⟩
          exact ⟨⟨hdP, (PallNeProd_squarefree N u q).ne_zero⟩, hdn⟩
      rw [← hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    have h2 : (∑ p ∈ Tq, bvPrimeWeight p) ≤
        ∑ p ∈ Tq, bvPrimeWeight p *
          (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpR := (Finset.mem_filter.mp hp).1
      obtain ⟨_, hpP, _, _⟩ := Finset.mem_filter.mp hpR
      obtain ⟨_, hmRough, _⟩ := roughSet_complement_props h12 hN hz_lt hpR
      have hcop : Nat.Coprime (PallNeProd N u q) (N - p) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨r, hrP, hrg⟩ := Nat.exists_prime_and_dvd hne
        have hr_mem : r ∈ (PallNeProd N u q).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrP, hrg.trans (Nat.gcd_dvd_left _ _),
            (PallNeProd_squarefree N u q).ne_zero⟩
        rw [PallNeProd_primeFactors] at hr_mem
        have hr_lt : r < u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr_mem).1).2
        have hm_pos : 0 < N - p := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpR).1).2; omega
        have hr_m : r ∈ (N - p).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrP, hrg.trans (Nat.gcd_dvd_right _ _), hm_pos.ne'⟩
        have hr_ge : zM N ≤ r := hmRough r hr_m
        omega
      have hwt_nn : 0 ≤ bvPrimeWeight p := by
        unfold bvPrimeWeight; rw [ite_eq_left hpP]; exact Real.log_natCast_nonneg _
      have hb_ge1 : (1 : ℝ) ≤ ∑ d ∈ (PallNeProd N u q).divisors,
          wB d * (if d ∣ (N - p) then 1 else 0) := by
        rw [hsum_gcd]
        have h := upperRosserWeight_divisor_sum hcert (Nat.gcd_dvd_left (PallNeProd N u q) (N - p))
        rwa [ite_eq_left hcop.gcd_eq_one] at h
      calc bvPrimeWeight p = bvPrimeWeight p * 1 := by ring
        _ ≤ bvPrimeWeight p * _ := mul_le_mul_of_nonneg_left hb_ge1 hwt_nn
    have h3 : (∑ p ∈ Tq, bvPrimeWeight p *
          (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0))) ≤
        ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = forbRes N q),
          bvPrimeWeight p *
            (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
      have hwt_nn : 0 ≤ bvPrimeWeight p := by
        unfold bvPrimeWeight; split_ifs
        · exact Real.log_natCast_nonneg _
        · exact le_rfl
      have hb_nn : 0 ≤ ∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0) := by
        rw [hsum_gcd]
        have h := upperRosserWeight_divisor_sum hcert (Nat.gcd_dvd_left (PallNeProd N u q) (N - p))
        exact le_trans (by split_ifs <;> norm_num) h
      exact mul_nonneg hwt_nn hb_nn
    exact h1.trans (h2.trans h3)
  -- Step 2: Expand on `Dset := (PallNeProd N u q).divisors.filter (d < D)` via CRT + `single_class_ap_error`
  let Dset := (PallNeProd N u q).divisors.filter (fun d => d < D)
  have hexp : (∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = forbRes N q),
        bvPrimeWeight p *
          (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0))) =
      ∑ d ∈ Dset, wB d *
        ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
            (fun p => HMod.hMod p q = forbRes N q ∧ d ∣ (N - p)), bvPrimeWeight p := by
    have hinner : ∀ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = forbRes N q),
        bvPrimeWeight p *
          (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0)) =
        ∑ d ∈ Dset, wB d * (if d ∣ (N - p) then bvPrimeWeight p else 0) := by
      intro p _
      have h1 : (∑ d ∈ (PallNeProd N u q).divisors, wB d * (if d ∣ (N - p) then 1 else 0)) =
          ∑ d ∈ Dset, wB d * (if d ∣ (N - p) then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        have hnotlt : ¬ d < D := fun hlt => hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
        dsimp only [wB]
        rw [upperRosserWeight_hasUpperLevelSupport (PallNeProd N u q) D d
          (Nat.dvd_of_mem_divisors hd) hnotlt, zero_mul]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by
      by_cases h1 : HMod.hMod p q = forbRes N q <;> by_cases h2 : d ∣ (N - p) <;> simp [h1, h2]
  have hmain_eq : ((Mof N : ℝ) / 2) / (q.totient : ℝ) * (pallNeSieve N u q).mainSum wB =
      ∑ d ∈ Dset, wB d * (((Mof N : ℝ) / 2) / ((q * d).totient : ℝ)) := by
    rw [pallNeSieve_mainSum_eq]
    have h1 : (∑ d ∈ (PallNeProd N u q).divisors, wB d / (d.totient : ℝ)) =
        ∑ d ∈ Dset, wB d / (d.totient : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hnotlt : ¬ d < D := fun hlt => hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
      dsimp only [wB]
      rw [upperRosserWeight_hasUpperLevelSupport (PallNeProd N u q) D d
        (Nat.dvd_of_mem_divisors hd) hnotlt, zero_div]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ PallNeProd N u q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hcop_qd : Nat.Coprime q d := by
      refine Nat.Coprime.coprime_dvd_right hd_dvd ?_
      unfold PallNeProd
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      have hrP := (Finset.mem_filter.mp hr).2.1
      have hrne := (Finset.mem_filter.mp hr).2.2.2
      exact (Nat.coprime_primes hqP hrP).mpr (Ne.symm hrne)
    rw [Nat.totient_mul hcop_qd, Nat.cast_mul]; ring
  have hper_d : ∀ d ∈ Dset,
      wB d * ((∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => HMod.hMod p q = forbRes N q ∧ d ∣ (N - p)), bvPrimeWeight p) -
        ((Mof N : ℝ) / 2) / ((q * d).totient : ℝ)) ≤
      (endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
      (endpointError ((N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
      (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
    intro d hd
    have hd_dvd : d ∣ PallNeProd N u q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hcop_qd : Nat.Coprime q d := by
      refine Nat.Coprime.coprime_dvd_right hd_dvd ?_
      unfold PallNeProd
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      exact (Nat.coprime_primes hqP (Finset.mem_filter.mp hr).2.1).mpr
        (Ne.symm (Finset.mem_filter.mp hr).2.2.2)
    have hcop_Nd : Nat.Coprime N d := by
      refine Nat.Coprime.coprime_dvd_right hd_dvd ?_
      unfold PallNeProd
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      exact ((Finset.mem_filter.mp hr).2.1.coprime_iff_not_dvd.mpr
        (Finset.mem_filter.mp hr).2.2.1).symm
    let crt := Nat.chineseRemainder hcop_qd (forbRes N q) (HMod.hMod N d)
    let c := HMod.hMod crt.val (q * d)
    have hc_lt : c < q * d := Nat.mod_lt _ (Nat.mul_pos hqP.pos hd_pos)
    have hc_modq : HMod.hMod c q = forbRes N q := by
      have h1 : HMod.hMod c q = HMod.hMod crt.val q := Nat.mod_mod_of_dvd _ (dvd_mul_right q d)
      rw [h1, crt.property.1, Nat.mod_eq_of_lt hfr_lt]
    have hc_modd : HMod.hMod c d = HMod.hMod N d := by
      have h1 : HMod.hMod c d = HMod.hMod crt.val d := Nat.mod_mod_of_dvd _ (dvd_mul_left d q)
      rw [h1, crt.property.2, Nat.mod_mod]
    have hc_cop : Nat.Coprime c (q * d) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc_modq]; exact hfr_cop
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc_modd, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcop_Nd
    have hflt_eq : (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => HMod.hMod p q = forbRes N q ∧ d ∣ (N - p)) =
        (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => HMod.hMod p (q * d) = HMod.hMod c (q * d)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mod_eq_of_lt hc_lt]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hmodq, hdvd⟩
        have hpN : p ≤ N := by omega
        have hmodd : HMod.hMod p d = HMod.hMod N d := (Nat.modEq_iff_dvd' hpN).mpr hdvd
        have h1 : p ≡ c [MOD q] := by change HMod.hMod p q = HMod.hMod c q; rw [hmodq, hc_modq]
        have h2 : p ≡ c [MOD d] := by change HMod.hMod p d = HMod.hMod c d; rw [hmodd, hc_modd]
        have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop_qd).mp ⟨h1, h2⟩
        change HMod.hMod p (q * d) = HMod.hMod c (q * d) at h12
        rw [Nat.mod_eq_of_lt hc_lt] at h12
        exact ⟨⟨hlo, hhi⟩, h12⟩
      · rintro ⟨⟨hlo, hhi⟩, h12⟩
        have hpN : p ≤ N := by omega
        have hmodq : HMod.hMod p q = forbRes N q := by
          have := congrArg (fun z => HMod.hMod z q) h12
          simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right q d), hc_modq] using this
        have hmodd : HMod.hMod p d = HMod.hMod N d := by
          have := congrArg (fun z => HMod.hMod z d) h12
          simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left d q), hc_modd] using this
        exact ⟨⟨hlo, hhi⟩, hmodq, (Nat.modEq_iff_dvd' hpN).mp hmodd⟩
    have hap_eq : (∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => HMod.hMod p q = forbRes N q ∧ d ∣ (N - p)), bvPrimeWeight p) =
        bvAPMass bvPrimeWeight (N / 3) (2 * N / 3) (q * d) c := by
      unfold bvAPMass; rw [hflt_eq]
    rw [hap_eq]
    have herr := single_class_ap_error h12 hc_lt hc_cop
    calc wB d * (bvAPMass bvPrimeWeight (N / 3) (2 * N / 3) (q * d) c -
            ((Mof N : ℝ) / 2) / ((q * d).totient : ℝ))
        ≤ |wB d * (bvAPMass bvPrimeWeight (N / 3) (2 * N / 3) (q * d) c -
            ((Mof N : ℝ) / 2) / ((q * d).totient : ℝ))| := le_abs_self _
      _ = |wB d| * |bvAPMass bvPrimeWeight (N / 3) (2 * N / 3) (q * d) c -
            ((Mof N : ℝ) / 2) / ((q * d).totient : ℝ)| := abs_mul _ _
      _ ≤ 1 * ((endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
            (endpointError ((N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
            (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) :=
          mul_le_mul (abs_upperRosserWeight_le_one _ _ d) herr (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum_diff : (∑ d ∈ Dset, wB d *
        ∑ p ∈ (Finset.Ioc (N / 3) (2 * N / 3)).filter
          (fun p => HMod.hMod p q = forbRes N q ∧ d ∣ (N - p)), bvPrimeWeight p) -
      (∑ d ∈ Dset, wB d * (((Mof N : ℝ) / 2) / ((q * d).totient : ℝ))) ≤
      ∑ d ∈ Dset, ((endpointError ((2 * N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
        (endpointError ((N / 3 : ℕ) : ℝ) (q * d) : ℝ) +
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← mul_sub]; exact hper_d d hd
  linarith [hpt, hexp, hmain_eq, hsum_diff]

/-! ### Section 5: Main Theorem `large_q_tail_upper` -/

private lemma lg_bv_error_bound :
    ∃ Cbv : ℝ, 0 < Cbv ∧ ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ)⌋₊,
        ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
         (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
         (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)))) ≤
      Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) := by
  obtain ⟨Cbv, hCbv, hbv⟩ := bv_sum_error_bound 100 le_rfl
  refine ⟨Cbv, hCbv, ?_⟩
  filter_upwards [hbv, eventually_ge_atTop 10000] with N hbvN hN
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      linarith [Real.exp_one_lt_d9, show (10000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have h1 := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h1
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hfac_ge1 : (1 : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) := by
    have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (14 : ℕ) := one_le_pow₀ hlogN_ge1
    linarith
  have hQ_le : ⌊((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ)⌋₊ ≤
      ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ N / 3)) (by norm_num))
  have hsum_nn : ∀ m : ℕ, 0 ≤ ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
      (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
      (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := fun m => by
    exact add_nonneg (add_nonneg (endpointError _ m).coe_nonneg (endpointError _ m).coe_nonneg)
      (sub_nonneg.mpr (Chebyshev.theta_le_psi (N : ℝ)))
  have hsub : (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ)⌋₊,
        ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
         (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
         (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)))) ≤
      ∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
        ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
         (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
         (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ_le)
      (fun m _ _ => hsum_nn m)
  have htot_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
      ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
       (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
       (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) :=
    Finset.sum_nonneg fun m _ => hsum_nn m
  have hmul : (∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊,
        ((endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
         (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
         (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)))) ≤
      Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hfac_ge1 htot_nn
    linarith
  have hrhs : Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) =
      Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) := by
    rw [Real.rpow_neg hlogN_pos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv]
  exact (hsub.trans hmul).trans_eq hrhs

set_option maxHeartbeats 1600000 in
/-- Uniform upper bound on `largeTailRough K0 N` with an absolute constant `C_lg > 0`
independent of `K0`. -/
theorem large_q_tail_upper :
    ∃ C_lg : ℝ, 0 < C_lg ∧ ∀ K0 : ℝ, 100 ≤ K0 →
      ∀ᶠ N : ℕ in atTop, 12 ∣ N →
        ((largeTailRough K0 N).card : ℝ) ≤
          (C_lg / (K0 * Real.log (Real.log (N : ℝ)))) *
            ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ) := by
  set b3 := Taske724d7d203de1af512de02c5_b3
  have hb3 : 0 < b3 := by dsimp [b3, Taske724d7d203de1af512de02c5_b3]; positivity
  obtain ⟨Kloc, hKloc, hlocal⟩ := pallNeSieve_local
  obtain ⟨D0_32, h32⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CtsThreeHalves.upper_at_three_halves hKloc zero_lt_one
  obtain ⟨Kinv, hKinv, hinv⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  obtain ⟨Cbv, hCbv, hBV⟩ := lg_bv_error_bound
  obtain ⟨cV, hcV, hVlow⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  refine ⟨32 * (b3 + 1) + 4, by positivity, fun K0 hK0 => ?_⟩
  let Dlg : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (3 / 20 : ℝ)⌋₊
  let ulg : ℕ → ℕ := fun N => ⌈(Dlg N : ℝ) ^ (2 / 3 : ℝ)⌉₊
  have hDlg_top : Tendsto Dlg atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp tendsto_natCast_atTop_atTop)
  have hulg_top : Tendsto ulg atTop atTop :=
    tendsto_nat_ceil_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp hDlg_top))
  -- Scale inequalities for `Dlg` and `ulg`
  have hscales : ∀ᶠ N : ℕ in atTop,
      max D0_32 100 ≤ Dlg N ∧ 10 ≤ ulg N ∧ ulg N ≤ zM N ∧ zM N < N / 3 ∧
      (N : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (ulg N : ℝ) ∧
      (N : ℝ) ^ (1 / 10 : ℝ) * (Dlg N : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ) ∧
      Real.log (zM N : ℝ) / Real.log (ulg N : ℝ) * (1 + Kinv / Real.log (ulg N : ℝ)) ≤ 2 ∧
      Real.log (Mof N : ℝ) / 2 ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, max D0_32 100 ≤ Dlg N := hDlg_top.eventually_ge_atTop (max D0_32 100)
    have h2 : ∀ᶠ N : ℕ in atTop, 10 ≤ ulg N := hulg_top.eventually_ge_atTop 10
    have h3 : ∀ᶠ N : ℕ in atTop, ulg N ≤ zM N := by
      have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8 - 1 / 10)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [hr.eventually_ge_atTop 8, eventually_ge_atTop 1000] with N hrN hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hD_le : (Dlg N : ℝ) ≤ (N : ℝ) ^ (3 / 20 : ℝ) := Nat.floor_le (by positivity)
      have hu_le : (ulg N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) + 1 := by
        have h1' := Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul hNpos.le, show (3 / 20 : ℝ) * (2 / 3) = 1 / 10 by norm_num] at h1'
        have hce := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Dlg N : ℝ) ^ (2 / 3 : ℝ))).le
        dsimp [ulg]; linarith
      have hz_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := by
        have hMge : (N : ℝ) / 2 ≤ (Mof N : ℝ) := by
          unfold Mof
          have h1 : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (2 * N / 3))
          linarith
        have h1' := Real.rpow_le_rpow (by positivity) hMge (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [Real.div_rpow hNpos.le (by norm_num)] at h1'
        have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
        have hdiv : (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (N : ℝ) ^ (1 / 8 : ℝ) / (2 : ℝ) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h218
        have hle := (hdiv.trans h1').trans (Nat.le_ceil _)
        unfold zM Taske724d7d203de1af512de02c5_z; linarith
      have h10_1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hmul : 8 * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
        dsimp only [Function.comp_apply] at hrN
        have := mul_le_mul_of_nonneg_right hrN (Real.rpow_nonneg hNpos.le (1 / 10 : ℝ))
        rw [← Real.rpow_add hNpos, show (1 / 8 - 1 / 10 : ℝ) + 1 / 10 = 1 / 8 by ring] at this
        exact this
      exact_mod_cast (by linarith : (ulg N : ℝ) ≤ (zM N : ℝ))
    have h4 : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (ulg N : ℝ) ∧
        (N : ℝ) ^ (1 / 10 : ℝ) * (Dlg N : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ) ∧
        Real.log (zM N : ℝ) / Real.log (ulg N : ℝ) * (1 + Kinv / Real.log (ulg N : ℝ)) ≤ 2 := by
      have hr1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 10 - 1 / 4)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have hlog_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [hr1.eventually_ge_atTop 10, hlog_top.eventually_ge_atTop (max 200 (100 * (|Kinv| + 1))),
        eventually_ge_atTop 10000] with N hr1N hlogN hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN320 : (2 : ℝ) ≤ (N : ℝ) ^ (3 / 20 : ℝ) := by
        have h2p : (2 : ℝ) ^ (7 : ℕ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 128 ≤ N)
        have h' := Real.rpow_le_rpow (by positivity) h2p (by norm_num : (0 : ℝ) ≤ 1 / 7)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num, Real.rpow_one] at h'
        exact h'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
      have hD_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) ≤ (Dlg N : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 20 : ℝ))
        dsimp [Dlg]; linarith
      have hu_ge : (N : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (ulg N : ℝ) := by
        have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)
        have h1' := Real.rpow_le_rpow (by positivity) hD_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNpos.le,
          show (3 / 20 : ℝ) * (2 / 3) = 1 / 10 by norm_num] at h1'
        have h2' := mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hNpos.le (1 / 10 : ℝ))
        have hle := (h2'.trans h1').trans (Nat.le_ceil _)
        dsimp [ulg]; linarith
      have hND_le : (N : ℝ) ^ (1 / 10 : ℝ) * (Dlg N : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ) := by
        have hD_le : (Dlg N : ℝ) ≤ (N : ℝ) ^ (3 / 20 : ℝ) := Nat.floor_le (by positivity)
        have hprod : (N : ℝ) ^ (1 / 10 : ℝ) * (Dlg N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
          calc (N : ℝ) ^ (1 / 10 : ℝ) * (Dlg N : ℝ)
              ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) :=
                mul_le_mul_of_nonneg_left hD_le (by positivity)
            _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        have hN3 : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
          have : N ≤ 4 * (N / 3) := by omega
          have hR : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hN4 : (N : ℝ) ^ (4 / 10 : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ) := by
          have h1' := Real.rpow_le_rpow (by positivity) hN3 (by norm_num : (0 : ℝ) ≤ 4 / 10)
          rw [Real.div_rpow hNpos.le (by norm_num)] at h1'
          have h4p : (4 : ℝ) ^ (4 / 10 : ℝ) ≤ 4 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (4 / 10 : ℝ) ≤ 1)
          exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h4p).trans h1'
        have hmul : 10 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (4 / 10 : ℝ) := by
          dsimp only [Function.comp_apply] at hr1N
          have := mul_le_mul_of_nonneg_right hr1N (Real.rpow_nonneg hNpos.le (1 / 4 : ℝ))
          rw [← Real.rpow_add hNpos, show (4 / 10 - 1 / 4 : ℝ) + 1 / 4 = 4 / 10 by ring] at this
          exact this
        linarith [Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]
      have hrat : Real.log (zM N : ℝ) / Real.log (ulg N : ℝ) * (1 + Kinv / Real.log (ulg N : ℝ)) ≤ 2 := by
        have hlogN200 : (200 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
        have hlog2_lt : Real.log 2 < 1 := by
          have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have := Real.log_lt_log (by norm_num) this
          rwa [Real.log_exp] at this
        have hlogu_ge : (9 / 100 : ℝ) * Real.log (N : ℝ) ≤ Real.log (ulg N : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hu_ge
          rw [Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (by norm_num), Real.log_rpow hNpos] at h1
          linarith
        have hlogu_pos : 0 < Real.log (ulg N : ℝ) := by linarith
        have hz_le : (zM N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
          have hMle : (Mof N : ℝ) ≤ (N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
          have h1' := Real.rpow_le_rpow (Nat.cast_nonneg _) hMle (by norm_num : (0 : ℝ) ≤ 1 / 8)
          have hce := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ))).le
          have h18 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          unfold zM Taske724d7d203de1af512de02c5_z; linarith
        have hlogz_le : Real.log (zM N : ℝ) ≤ (14 / 100 : ℝ) * Real.log (N : ℝ) := by
          have h1 := Real.log_le_log (by exact_mod_cast (by
            have : (1 : ℝ) ≤ (zM N : ℝ) := (Real.one_le_rpow (by unfold Mof; exact_mod_cast (by omega : 1 ≤ 2 * N / 3)) (by norm_num)).trans (Nat.le_ceil _)
            have : 1 ≤ zM N := by exact_mod_cast this
            omega : 0 < zM N)) hz_le
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hNpos _).ne', Real.log_rpow hNpos] at h1
          linarith
        have hrat1 : Real.log (zM N : ℝ) / Real.log (ulg N : ℝ) ≤ 14 / 9 := by
          rw [div_le_iff₀ hlogu_pos]
          linarith
        have hK_le : Kinv / Real.log (ulg N : ℝ) ≤ 1 / 5 := by
          rw [div_le_iff₀ hlogu_pos]
          have hKb : 100 * (|Kinv| + 1) ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN
          have hKabs : Kinv ≤ |Kinv| := le_abs_self Kinv
          linarith
        have hrat1_nn : 0 ≤ Real.log (zM N : ℝ) / Real.log (ulg N : ℝ) :=
          div_nonneg (Real.log_natCast_nonneg _) hlogu_pos.le
        nlinarith
      exact ⟨hu_ge, hND_le, hrat⟩
    filter_upwards [h1, h2, h3, h4, scale_order_eventually K0 hK0, eventually_ge_atTop 10000]
      with N h1 h2 h3 ⟨h4a, h4b, h4c⟩ ⟨_, _, hz3⟩ hN
    have hlog_half : Real.log (Mof N : ℝ) / 2 ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
      have hsq : (Mof N : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        unfold Mof
        have h1' : 3000 ≤ N / 3 := by omega
        have h2' : 2 * N / 3 ≤ 3 * (N / 3) := by omega
        have h3' : 2 * N / 3 ≤ (N / 3) * (N / 3) := by nlinarith
        exact_mod_cast (by simpa [sq] using h3' : 2 * N / 3 ≤ (N / 3) ^ 2)
      have hlog := Real.log_le_log (by unfold Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)) hsq
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    exact ⟨h1, h2, h3, hz3, h4a, h4b, h4c, hlog_half⟩
  -- Error dominance: `Qlg2` trivial bound + BV error ≤ `(4 / (K0 * log (log N))) * (M/2) * VallNotN / log M`
  have herr_dom : ∀ᶠ N : ℕ in atTop,
      20 * ((N : ℝ) ^ (9 / 10 : ℝ) + 1) +
      (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (Mof N : ℝ) / 2) ≤
      (4 / (K0 * Real.log (Real.log (N : ℝ)))) *
        ((Mof N : ℝ) / 2) * (cV / Real.log (N : ℝ)) / Real.log (Mof N : ℝ) := by
    have hlog_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlog10 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (10 : ℕ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
      have h := tendsto_natCast_atTop_atTop.eventually
        (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 10 (by norm_num : (0 : ℝ) < 1 / 20))
      filter_upwards [h] with N hN; simpa [Real.rpow_natCast] using hN
    have hN20 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1000 * K0 / cV)
    filter_upwards [hlog_top.eventually_ge_atTop (max 100 (1000 * K0 * (Cbv + 1) / cV)),
      hlog10, hN20, eventually_ge_atTop 10000] with N hlogN hlog10 hN20N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog100 : (100 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hMge : (N : ℝ) / 2 ≤ (Mof N : ℝ) := by
      unfold Mof
      have h1 : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (2 * N / 3))
      linarith
    have hMle : (Mof N : ℝ) ≤ (N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
    have hlogM_le : Real.log (Mof N : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hMle
    have hlogM_ge : Real.log (N : ℝ) / 2 ≤ Real.log (Mof N : ℝ) := by
      have hsq : (N : ℝ) ≤ (Mof N : ℝ) ^ (2 : ℕ) := by
        unfold Mof
        have h1 : 6000 ≤ 2 * N / 3 := by omega
        have h2 : N ≤ 2 * (2 * N / 3) := by omega
        have h3 : N ≤ (2 * N / 3) * (2 * N / 3) := by nlinarith
        exact_mod_cast (by simpa [sq] using h3 : N ≤ (2 * N / 3) ^ 2)
      have hlog := Real.log_le_log hNpos hsq
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    have hlogM_pos : 0 < Real.log (Mof N : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith)
    have hrhs_ge : (cV / K0) * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ) ≤
        (4 / (K0 * Real.log (Real.log (N : ℝ)))) *
          ((Mof N : ℝ) / 2) * (cV / Real.log (N : ℝ)) / Real.log (Mof N : ℝ) := by
      have hM4 : (N : ℝ) / 4 ≤ (Mof N : ℝ) / 2 := by linarith
      have h1 : (4 / (K0 * Real.log (N : ℝ))) * ((N : ℝ) / 4) * (cV / Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
          (4 / (K0 * Real.log (Real.log (N : ℝ)))) * ((Mof N : ℝ) / 2) * (cV / Real.log (N : ℝ)) / Real.log (Mof N : ℝ) := by
        gcongr
      refine h1.trans' (le_of_eq ?_)
      field_simp [hlogN_pos.ne', (show K0 ≠ 0 by linarith)]
    -- Term 1: `20 * (N^(9/10) + 1) ≤ (1/2) * (cV / K0) * N / (log N)^3`
    have hT1 : 20 * ((N : ℝ) ^ (9 / 10 : ℝ) + 1) ≤
        (1 / 2) * ((cV / K0) * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) := by
      have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hlog3 : (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ)) (by omega : 3 ≤ 10)).trans hlog10
      have h40 : 40 * (N : ℝ) ^ (9 / 10 : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℕ) ≤
          (1 / 2) * (cV / K0) * (N : ℝ) := by
        have hK : 1000 * K0 / cV ≤ (N : ℝ) ^ (1 / 20 : ℝ) := hN20N
        have hmul1 : 80 * (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (cV / K0) * (N : ℝ) ^ (1 / 10 : ℝ) := by
          have hA : 80 ≤ (cV / K0) * (N : ℝ) ^ (1 / 20 : ℝ) := by
            have := (div_le_iff₀ hcV).mp hK
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < K0)]
            nlinarith
          have hB := mul_le_mul hA hlog3 (by positivity) (by positivity)
          refine hB.trans_eq ?_
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (Real.rpow_nonneg hNpos.le (9 / 10 : ℝ))
        have heq1 : (N : ℝ) ^ (9 / 10 : ℝ) * ((cV / K0) * (N : ℝ) ^ (1 / 10 : ℝ)) =
            (cV / K0) * (N : ℝ) := by
          calc _ = (cV / K0) * ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
            _ = (cV / K0) * (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        linarith
      rw [show (1 / 2) * ((cV / K0) * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) =
        ((1 / 2) * (cV / K0) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (3 : ℕ) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) by positivity]
    -- Term 2: BV error ≤ `(1/2) * (cV / K0) * N / (log N)^3`
    have hT2 : (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
          (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (Mof N : ℝ) / 2) ≤
        (1 / 2) * ((cV / K0) * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) := by
      have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
        have : Real.exp 1 ≤ Real.log (N : ℝ) := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) this
        rwa [Real.log_exp] at this
      have hMlog4 : Real.log (N : ℝ) / 4 ≤ Real.log (Mof N : ℝ) / 2 := by linarith
      have h1 : (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
            (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (Mof N : ℝ) / 2) ≤
          (2 * Real.log (N : ℝ) / 1) *
            (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (N : ℝ) / 4) := by
        gcongr
      have h2 : (2 * Real.log (N : ℝ) / 1) *
            (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (N : ℝ) / 4) =
          (8 * Cbv) * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) := by
        field_simp [hlogN_pos.ne']; ring
      rw [h2] at h1
      have hbig : 1000 * K0 * (Cbv + 1) / cV ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN
      have hKcbv : 16 * Cbv ≤ (cV / K0) * (Real.log (N : ℝ)) ^ (7 : ℕ) := by
        have hA : 1000 * (Cbv + 1) ≤ (cV / K0) * Real.log (N : ℝ) := by
          have := (div_le_iff₀ hcV).mp hbig
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < K0)]
          nlinarith
        have hL7 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (7 : ℕ) := by
          simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ)) (by omega : 1 ≤ 7)
        have hB := mul_le_mul_of_nonneg_left hL7 (show 0 ≤ cV / K0 by positivity)
        linarith
      have h3 : (8 * Cbv) * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) ≤
          (1 / 2) * ((cV / K0) * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) := by
        rw [show (1 / 2) * ((cV / K0) * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) =
          ((cV / K0) * (N : ℝ)) / (2 * (Real.log (N : ℝ)) ^ (3 : ℕ)) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow10 : (Real.log (N : ℝ)) ^ (10 : ℕ) =
            (Real.log (N : ℝ)) ^ (3 : ℕ) * (Real.log (N : ℝ)) ^ (7 : ℕ) := by ring
        rw [hpow10]
        have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℕ) := by positivity
        calc 8 * Cbv * (N : ℝ) * (2 * (Real.log (N : ℝ)) ^ 3)
            = (16 * Cbv) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring
          _ ≤ ((cV / K0) * (Real.log (N : ℝ)) ^ 7) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_right hKcbv hnn
          _ = (cV / K0) * (N : ℝ) * ((Real.log (N : ℝ)) ^ 3 * (Real.log (N : ℝ)) ^ 7) := by ring
      exact h1.trans h3
    linarith
  filter_upwards [hscales, hBV, herr_dom, eventually_ge_atTop 10000]
    with N ⟨hD_ge, hu10, hu_le_z, hz_lt, hu_ge_10, hND_le, hrat_le, hlog_half⟩ hBVN herrN hN h12
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)
  have hlogM_pos : 0 < Real.log (Mof N : ℝ) :=
    Real.log_pos (by unfold Mof; exact_mod_cast (by omega : 1 < 2 * N / 3))
  have hlogN3_pos : 0 < Real.log ((N / 3 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N / 3))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have : Real.exp 1 < (N : ℝ) := by linarith [Real.exp_one_lt_d9, show (10000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have h1 := Real.log_lt_log (Real.exp_pos 1) this
    rw [Real.log_exp] at h1
    exact Real.log_pos h1
  obtain ⟨hQcard, hQrecip, hQ2card⟩ := Qlg_card_and_recip_bounds hK0 h12 (by omega)
  let Q1 := (Qlg K0 N).filter (fun q : ℕ => (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
  let Q2 := (Qlg K0 N).filter (fun q : ℕ => (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ))
  let Tq : ℕ → Finset ℕ := fun q => (roughSet K0 N).filter (fun p => HMod.hMod p q = forbRes N q)
  -- Union bound: `largeTailRough ⊆ (Q1.biUnion Tq) ∪ (Q2.biUnion Tq)`
  have hcover : largeTailRough K0 N ⊆ (Q1.biUnion Tq) ∪ (Q2.biUnion Tq) := by
    intro p hp
    obtain ⟨hpR, q, hq, hmod⟩ := Finset.mem_filter.mp hp
    by_cases hle : (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hle⟩,
        Finset.mem_filter.mpr ⟨hpR, hmod⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hle⟩,
        Finset.mem_filter.mpr ⟨hpR, hmod⟩⟩)
  have hcard_union : ((largeTailRough K0 N).card : ℝ) ≤
      (∑ q ∈ Q1, ((Tq q).card : ℝ)) + (∑ q ∈ Q2, ((Tq q).card : ℝ)) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := Q1) (t := Tq)
    have h3 := Finset.card_biUnion_le (s := Q2) (t := Tq)
    have h4 : (largeTailRough K0 N).card ≤ (∑ q ∈ Q1, (Tq q).card) + (∑ q ∈ Q2, (Tq q).card) := by omega
    exact_mod_cast h4
  -- Bound Part A (`Q2`)
  have hQ2_sum : (∑ q ∈ Q2, ((Tq q).card : ℝ)) ≤ 20 * ((N : ℝ) ^ (9 / 10 : ℝ) + 1) := by
    have hper2 : ∀ q ∈ Q2, ((Tq q).card : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) + 1 := by
      intro q hq
      have hqgt : (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) := (Finset.mem_filter.mp hq).2
      have hqpos : 0 < q := (Q0_props h12 (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.pos
      have hsub2 : Tq q ⊆ (Finset.Icc (N / 3) (2 * N / 3)).filter (fun p => HMod.hMod p q = forbRes N q) := by
        intro p hp
        obtain ⟨hpR, hmod⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpR).1, hmod⟩
      have h1 : ((Tq q).card : ℝ) ≤ (N : ℝ) / (q : ℝ) + 1 :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub2)).trans (ap_count_Icc_le N q (forbRes N q) hqpos)
      have h2 : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
        have hdiv := div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hNpos (1 / 10 : ℝ)) hqgt.le
        refine hdiv.trans_eq ?_
        rw [show (9 / 10 : ℝ) = 1 - 1 / 10 by norm_num, Real.rpow_sub hNpos, Real.rpow_one]
      linarith
    calc (∑ q ∈ Q2, ((Tq q).card : ℝ))
        ≤ ∑ _q ∈ Q2, ((N : ℝ) ^ (9 / 10 : ℝ) + 1) := Finset.sum_le_sum hper2
      _ = (Q2.card : ℝ) * ((N : ℝ) ^ (9 / 10 : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 20 * ((N : ℝ) ^ (9 / 10 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hQ2card) (by positivity)
  -- Compare `VallNotN N (ulg N) ≤ 2 * VallNotN N (zM N)`
  have hVall_ratio : VallNotN N (ulg N) ≤ 2 * VallNotN N (zM N) := by
    let Su := (Finset.Icc 3 (ulg N - 1)).filter (fun r => r.Prime ∧ ¬ r ∣ N)
    let Sz := (Finset.Icc 3 (zM N - 1)).filter (fun r => r.Prime ∧ ¬ r ∣ N)
    have hsub : Su ⊆ Sz := by
      intro r hr
      obtain ⟨hI, hP, hN'⟩ := Finset.mem_filter.mp hr
      have hlo := (Finset.mem_Icc.mp hI).1
      have hhi := (Finset.mem_Icc.mp hI).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hP, hN'⟩
    have hsplit : VallNotN N (zM N) = VallNotN N (ulg N) *
        ∏ r ∈ Sz \ Su, (1 - 1 / ((r : ℝ) - 1)) := by
      unfold VallNotN; rw [← Finset.prod_sdiff hsub, mul_comm]
    have hdiff_pos : 0 < ∏ r ∈ Sz \ Su, (1 - 1 / ((r : ℝ) - 1)) := by
      refine Finset.prod_pos fun r hr => ?_
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1).1
      have : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hinv_le : ∏ r ∈ Sz \ Su, (1 - 1 / ((r : ℝ) - 1))⁻¹ ≤ 2 := by
      have h1 := hinv (Sz \ Su) (fun r hr => by
          have hm := (Finset.mem_sdiff.mp hr).1
          exact ⟨(Finset.mem_filter.mp hm).2.1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega⟩)
        (ulg N : ℝ) (zM N : ℝ) (by exact_mod_cast (by omega : 2 ≤ ulg N))
        (by exact_mod_cast hu_le_z) (fun r hr => by
          obtain ⟨hSz, hnotSu⟩ := Finset.mem_sdiff.mp hr
          obtain ⟨hI, hP, hN'⟩ := Finset.mem_filter.mp hSz
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
          have hr_ge : ulg N ≤ r := by
            by_contra hlt; push Not at hlt
            exact hnotSu (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hP, hN'⟩)
          exact ⟨by exact_mod_cast hr_ge, by exact_mod_cast (by omega : r < zM N)⟩)
      exact h1.trans hrat_le
    have heq : VallNotN N (ulg N) = VallNotN N (zM N) * ∏ r ∈ Sz \ Su, (1 - 1 / ((r : ℝ) - 1))⁻¹ := by
      rw [hsplit, Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hdiff_pos.ne', mul_one]
    have hVz_nn : 0 ≤ VallNotN N (zM N) :=
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le.trans (VallNotN_ge_V N (zM N))
    rw [heq]
    calc VallNotN N (zM N) * ∏ r ∈ Sz \ Su, (1 - 1 / ((r : ℝ) - 1))⁻¹
        ≤ VallNotN N (zM N) * 2 := mul_le_mul_of_nonneg_left hinv_le hVz_nn
      _ = 2 * VallNotN N (zM N) := by ring
  -- Bound Part B (`Q1`): apply `single_q_tail_weighted_le` + `h32` + `hBVN` for each `q ∈ Q1`
  have hQ1_sum : (∑ q ∈ Q1, ((Tq q).card : ℝ)) ≤
      (32 * (b3 + 1) / (K0 * Real.log (Real.log (N : ℝ)))) *
        ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ) +
      (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (Mof N : ℝ) / 2) := by
    have hD_100 : 100 ≤ Dlg N := le_trans (le_max_right _ _) hD_ge
    have hu_lt_D : ulg N < Dlg N := by
      have hD_pos : (0 : ℝ) < (Dlg N : ℝ) := by exact_mod_cast (by omega : 0 < Dlg N)
      have hD100 : (100 : ℝ) ≤ (Dlg N : ℝ) := by exact_mod_cast hD_100
      have hcub : ((Dlg N : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (Dlg N : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
          show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlt3 : ((Dlg N : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < ((Dlg N : ℝ) - 1) ^ (3 : ℕ) := by
        rw [hcub]; nlinarith
      have hD23_lt : (Dlg N : ℝ) ^ (2 / 3 : ℝ) < (Dlg N : ℝ) - 1 := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by linarith) hge 3
        linarith
      have hce := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Dlg N : ℝ) ^ (2 / 3 : ℝ))
      have hltR : (ulg N : ℝ) < (Dlg N : ℝ) := by dsimp [ulg]; linarith
      exact_mod_cast hltR
    have hper1 : ∀ q ∈ Q1,
        Real.log ((N / 3 : ℕ) : ℝ) * ((Tq q).card : ℝ) ≤
          ((Mof N : ℝ) / 2) / (q.totient : ℝ) * (4 * (b3 + 1) * VallNotN N (zM N)) +
          Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) := by
      intro q hq
      have hq_lg : q ∈ Qlg K0 N := (Finset.mem_filter.mp hq).1
      have hq_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := (Finset.mem_filter.mp hq).2
      have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hq_lg).1
      have hqP := (Q0_props h12 (by omega) hq0).1
      have hcert : IsUpperRosserCertificate (PallNeProd N (ulg N) q) (Dlg N) :=
        upperRosserWeight_certificate (PallNeProd_squarefree N (ulg N) q)
          (PallNeProd_squarefree N (ulg N) q).ne_zero (by omega)
          (fun p hp => by
            rw [PallNeProd_primeFactors] at hp
            have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
            omega)
      have hsw := single_q_tail_weighted_le (K0 := K0) h12 (by omega) hz_lt hu_le_z hq_lg hcert
      -- Bound `mainSum ≤ 4 * (b3 + 1) * VallNotN N (zM N)`
      have h132 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
      have hcut : ∀ p ∈ (pallNeSieve N (ulg N) q).prodPrimes.primeFactors,
          p < ⌈(Dlg N : ℝ) ^ (1 / (3 / 2 : ℝ))⌉₊ := by
        intro p hp
        change p ∈ (PallNeProd N (ulg N) q).primeFactors at hp
        rw [PallNeProd_primeFactors] at hp
        rw [h132]
        exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      have hmain_q : (pallNeSieve N (ulg N) q).mainSum
            (upperRosserWeight (PallNeProd N (ulg N) q) (Dlg N)) ≤
          4 * (b3 + 1) * VallNotN N (zM N) := by
        have h1 := h32 (Dlg N) (le_trans (le_max_left _ _) hD_ge)
          (pallNeSieve N (ulg N) q) (hlocal N (ulg N) q)
          (by rw [h132]; exact (by omega : 2 ≤ ulg N)) hcut
        rw [h132] at h1
        have h2 := pallNeSieve_V_le_two_VallNotN h12 (by omega) hq0 (u := ulg N)
        have h3 : suzukiVProduct (pallNeSieve N (ulg N) q) (ulg N : ℝ) ≤ 4 * VallNotN N (zM N) := by
          linarith
        have hb3eq : 4 * Real.exp Real.eulerMascheroniConstant / 3 + 1 = b3 + 1 := rfl
        have h4 : (4 * Real.exp Real.eulerMascheroniConstant / 3 + 1) *
              suzukiVProduct (pallNeSieve N (ulg N) q) (ulg N : ℝ) ≤
            (b3 + 1) * (4 * VallNotN N (zM N)) := by
          rw [hb3eq]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
        exact (h1.trans h4).trans_eq (by ring)
      -- Bound BV error sum for this single `q`: `d ↦ q * d` is injective into `Icc 1 ⌊(N/3)^(4/10)⌋₊`
      let errF : ℕ → ℝ := fun m =>
        (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
        (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))
      have herrF_nn : ∀ m, 0 ≤ errF m := fun m => by
        exact add_nonneg (add_nonneg (endpointError _ m).coe_nonneg (endpointError _ m).coe_nonneg)
          (sub_nonneg.mpr (Chebyshev.theta_le_psi (N : ℝ)))
      have hinj : Set.InjOn (fun d : ℕ => q * d)
          (↑((PallNeProd N (ulg N) q).divisors.filter (fun d => d < Dlg N))) :=
        fun _ _ _ _ heq => mul_left_cancel₀ hqP.pos.ne' heq
      have hmaps : ((PallNeProd N (ulg N) q).divisors.filter (fun d => d < Dlg N)).image (fun d => q * d) ⊆
          Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ)⌋₊ := by
        intro m hm
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hd_dvd, hd_lt⟩ := Finset.mem_filter.mp hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_dvd
        have hqd_le : ((q * d : ℕ) : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4 / 10 : ℝ) := by
          push_cast
          exact (mul_le_mul hq_le (by exact_mod_cast hd_lt.le) (Nat.cast_nonneg d) (by positivity)).trans hND_le
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hqP.pos hd_pos,
          (Nat.le_floor_iff (by positivity)).mpr hqd_le⟩
      have herr_q : (∑ d ∈ (PallNeProd N (ulg N) q).divisors.filter (fun d => d < Dlg N), errF (q * d)) ≤
          Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) := by
        rw [← Finset.sum_image (f := errF) (fun x hx y hy h => hinj hx hy h)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun m _ _ => herrF_nn m)).trans hBVN
      have hstep_m := mul_le_mul_of_nonneg_left hmain_q
        (show 0 ≤ ((Mof N : ℝ) / 2) / (q.totient : ℝ) by positivity)
      linarith
    have hsum1 := Finset.sum_le_sum hper1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hQ1_sub : Q1 ⊆ Qlg K0 N := Finset.filter_subset _ _
    have hQ1_recip : (∑ q ∈ Q1, (1 : ℝ) / (q.totient : ℝ)) ≤ 4 / (K0 * Real.log (Real.log (N : ℝ))) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hQ1_sub (fun q _ _ => by positivity)).trans hQrecip
    have hQ1_card : (Q1.card : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
      (Nat.cast_le.mpr (Finset.card_le_card hQ1_sub)).trans hQcard
    have hVz_nn : 0 ≤ VallNotN N (zM N) :=
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le.trans (VallNotN_ge_V N (zM N))
    have hmain_part : (∑ q ∈ Q1, ((Mof N : ℝ) / 2) / (q.totient : ℝ) * (4 * (b3 + 1) * VallNotN N (zM N))) ≤
        (16 * (b3 + 1) / (K0 * Real.log (Real.log (N : ℝ)))) * ((Mof N : ℝ) / 2) * VallNotN N (zM N) := by
      have heq : (∑ q ∈ Q1, ((Mof N : ℝ) / 2) / (q.totient : ℝ) * (4 * (b3 + 1) * VallNotN N (zM N))) =
          ((Mof N : ℝ) / 2) * (4 * (b3 + 1) * VallNotN N (zM N)) *
            (∑ q ∈ Q1, (1 : ℝ) / (q.totient : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hQ1_recip
        (show 0 ≤ ((Mof N : ℝ) / 2) * (4 * (b3 + 1) * VallNotN N (zM N)) by positivity)
      exact hmul.trans_eq (by ring)
    have herr_part : (Q1.card : ℝ) * (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) ≤
        (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
          (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) :=
      mul_le_mul_of_nonneg_right hQ1_card (by positivity)
    have htot_log : Real.log ((N / 3 : ℕ) : ℝ) * (∑ q ∈ Q1, ((Tq q).card : ℝ)) ≤
        (16 * (b3 + 1) / (K0 * Real.log (Real.log (N : ℝ)))) * ((Mof N : ℝ) / 2) * VallNotN N (zM N) +
        (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
          (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) := by linarith
    have hdiv := (le_div_iff₀' hlogN3_pos).mpr htot_log
    have hdiv2 : ((16 * (b3 + 1) / (K0 * Real.log (Real.log (N : ℝ)))) * ((Mof N : ℝ) / 2) * VallNotN N (zM N) +
          (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
            (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ))) / Real.log ((N / 3 : ℕ) : ℝ) ≤
        ((16 * (b3 + 1) / (K0 * Real.log (Real.log (N : ℝ)))) * ((Mof N : ℝ) / 2) * VallNotN N (zM N) +
          (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
            (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ))) / (Real.log (Mof N : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_half
    refine (hdiv.trans hdiv2).trans_eq ?_
    rw [add_div]
    congr 1
    field_simp [hlogM_pos.ne', hll_pos.ne', (show K0 ≠ 0 by linarith)]; ring
  -- Lower bound `cV / log N ≤ VallNotN N (zM N)` so `herrN` absorbs `Q2` + BV error!
  have hVall_ge : cV / Real.log (N : ℝ) ≤ VallNotN N (zM N) := by
    have hz3 : 3 ≤ zM N := by omega
    have h1 := (hVlow (zM N) hz3).trans (VallNotN_ge_V N (zM N))
    have hlogz_le : Real.log (zM N : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < zM N)) (by exact_mod_cast (by omega : zM N ≤ N))
    have hlogz_pos : 0 < Real.log (zM N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < zM N))
    exact (div_le_div_of_nonneg_left hcV.le hlogz_pos hlogz_le).trans h1
  have herr_abs : 20 * ((N : ℝ) ^ (9 / 10 : ℝ) + 1) +
      (2 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Cbv * (N : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ)) / (Real.log (Mof N : ℝ) / 2) ≤
      (4 / (K0 * Real.log (Real.log (N : ℝ)))) *
        ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ) := by
    refine herrN.trans ?_
    gcongr
  calc ((largeTailRough K0 N).card : ℝ)
      ≤ (32 * (b3 + 1) / (K0 * Real.log (Real.log (N : ℝ)))) *
          ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ) +
        (4 / (K0 * Real.log (Real.log (N : ℝ)))) *
          ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ) := by
        linarith [hcard_union, hQ1_sum, hQ2_sum, herr_abs]
    _ = ((32 * (b3 + 1) + 4) / (K0 * Real.log (Real.log (N : ℝ)))) *
          ((Mof N : ℝ) / 2) * VallNotN N (zM N) / Real.log (Mof N : ℝ) := by ring

end TwoSidedPrimitiveChen
