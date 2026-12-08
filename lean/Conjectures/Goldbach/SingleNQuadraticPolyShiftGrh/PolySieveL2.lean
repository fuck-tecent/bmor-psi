import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail

/-
Polynomial-shift L2 second-moment bound for the Goldbach singular series
for P(m) = a m^2 + b m + c (a >= 1), adapted from
Conjectures.Goldbach.SingleNMajorMainAndSieveL2.
-/

open Filter Topology
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail

namespace Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolySieveL2

noncomputable section

private lemma singular_two_mul {u : ℕ} (hu : 0 < u) :
    CentralSelberg.singular (2 * u) = CentralSelberg.singular u := by
  unfold CentralSelberg.singular
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, hu.ne', not_false_eq_true, and_true]
  constructor
  · rintro ⟨⟨hp, hdvd⟩, hp2⟩
    have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega
    exact ⟨⟨hp, hcop.dvd_of_dvd_mul_left hdvd⟩, hp2⟩
  · rintro ⟨⟨hp, hdvd⟩, hp2⟩
    exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2⟩, hp2⟩

private lemma poly_zone1_sum_sq_le (a M K z J : ℕ) (b c : ℤ)
    (ha : 1 ≤ a) (hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m)
    (hz4 : 4 ≤ z) (hJ1 : 1 ≤ J)
    (hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ))
    (hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ)) :
    ∑ m ∈ Finset.Icc 1 M, (zone1Prod (polyShiftK a b c K m) z) ^ 2 ≤
      (1 + 2 * (a : ℝ) * Real.exp 48) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set U : Finset (Finset ℕ) :=
    (((Finset.Icc 5 z).filter Nat.Prime).powerset).filter (fun s => s.card ≤ J)
  have hA_sq_le : ∀ m ∈ Finset.Icc 1 M,
      (zone1Prod (polyShiftK a b c K m) z) ^ 2 ≤
      1 + ∑ s ∈ U,
        if (∏ p ∈ s, p) ∣ (polyShiftK a b c K m) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0 := by
    intro m hm
    set S := Finset.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z) (polyShiftK a b c K m).primeFactors
    have hS_sub : S ⊆ (Finset.Icc 2 z).filter Nat.Prime := fun p hp => by
      obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    have hS_sum : 2 * Real.exp 1 * (∑ p ∈ S, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
      have h1 : ∑ p ∈ S, (12 : ℝ) / (p : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      nlinarith [Real.exp_pos 1]
    have hA_step : (zone1Prod (polyShiftK a b c K m) z) ^ 2 ≤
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
        obtain ⟨hpf, _, _⟩ := Finset.mem_filter.mp (hssub hp)
        exact Nat.dvd_of_mem_primeFactors hpf
  calc ∑ m ∈ Finset.Icc 1 M, (zone1Prod (polyShiftK a b c K m) z) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (1 + ∑ s ∈ U, if (∏ p ∈ s, p) ∣ (polyShiftK a b c K m) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0) :=
        Finset.sum_le_sum hA_sq_le
    _ = (M : ℝ) + ∑ s ∈ U,
          (((Finset.Icc 1 M).filter (fun m => (∏ p ∈ s, p) ∣ (polyShiftK a b c K m))).card : ℝ) *
            ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) + ∑ s ∈ U, (2 * (a : ℝ) * (M : ℝ)) * ∏ p ∈ s, ((24 : ℝ) / ((p : ℝ) ^ 2)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun s hs => ?_)
        obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
        have hssub := Finset.mem_powerset.mp hspow
        have hspr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hssub hp)).2
        set D := ∏ p ∈ s, p
        have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hspr p hp).pos
        have hD_sqf : Squarefree D := squarefree_prod_primes hspr
        have hD_pf : D.primeFactors = s := primeFactors_prod_primes hspr
        have hDcast : (D : ℝ) = ∏ p ∈ s, (p : ℝ) := by dsimp only [D]; push_cast; rfl
        have hD_le_M : D ≤ M := by
          have hDR : (D : ℝ) ≤ (M : ℝ) := by
            calc (D : ℝ) = ∏ p ∈ s, (p : ℝ) := hDcast
              _ ≤ ∏ _p ∈ s, (z : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
                  by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hssub hp)).1).2
              _ = (z : ℝ) ^ s.card := by rw [Finset.prod_const]
              _ ≤ (z : ℝ) ^ J := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) hscard
              _ ≤ (M : ℝ) := hzJ_pow
          exact_mod_cast hDR
        have hcnt := card_Icc_poly_dvd_le_real a b c ha M K D hD_pos hD_le_M hD_sqf hpos
        rw [hD_pf] at hcnt
        calc (((Finset.Icc 1 M).filter (fun m => D ∣ polyShiftK a b c K m)).card : ℝ) *
              ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))
            ≤ ((a : ℝ) * (2 * (M : ℝ) * ((2 : ℝ) ^ s.card) / (D : ℝ))) * ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcnt (Finset.prod_nonneg fun _ _ => by positivity)
          _ = (2 * (a : ℝ) * (M : ℝ)) * ∏ p ∈ s, ((24 : ℝ) / ((p : ℝ) ^ 2)) := by
              have h2pow : (2 : ℝ) ^ s.card = ∏ _p ∈ s, (2 : ℝ) := (Finset.prod_const _).symm
              have hprod12 : (∏ p ∈ s, ((12 : ℝ) / (p : ℝ))) =
                  (∏ _p ∈ s, (12 : ℝ)) / (∏ p ∈ s, (p : ℝ)) :=
                Finset.prod_div_distrib (fun _ : ℕ => (12 : ℝ)) (fun p : ℕ => (p : ℝ))
              have hprod24 : (∏ p ∈ s, ((24 : ℝ) / ((p : ℝ) ^ 2))) =
                  (∏ _p ∈ s, (24 : ℝ)) / (∏ p ∈ s, (p : ℝ) ^ 2) :=
                Finset.prod_div_distrib (fun _ : ℕ => (24 : ℝ)) (fun p : ℕ => (p : ℝ) ^ 2)
              rw [hDcast, h2pow, hprod12, hprod24, Finset.prod_pow]
              have h24 : (∏ _p ∈ s, (2 : ℝ)) * (∏ _p ∈ s, (12 : ℝ)) = ∏ _p ∈ s, (24 : ℝ) := by
                rw [← Finset.prod_mul_distrib]; norm_num
              have hDne : (∏ p ∈ s, (p : ℝ)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hspr p hp).ne_zero
              field_simp [hDne]
              rw [mul_assoc (M : ℝ), h24]
    _ ≤ (M : ℝ) + (2 * (a : ℝ) * (M : ℝ)) * ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (24 : ℝ) / ((p : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        gcongr
        rw [Finset.prod_one_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ (1 + 2 * (a : ℝ) * Real.exp 48) * (M : ℝ) := by
        have hprod_le : ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (24 : ℝ) / ((p : ℝ) ^ 2)) ≤
            Real.exp 48 := by
          calc _ ≤ ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, Real.exp ((24 : ℝ) / ((p : ℝ) ^ 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
                  linarith [Real.add_one_le_exp ((24 : ℝ) / ((p : ℝ) ^ 2))]
            _ = Real.exp (∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (24 : ℝ) / ((p : ℝ) ^ 2)) :=
                (Real.exp_sum ..).symm
            _ ≤ Real.exp 48 := by
                apply Real.exp_le_exp.mpr
                have hsub : (Finset.Icc 5 z).filter Nat.Prime ⊆ Finset.Icc 1 z := fun p hp => by
                  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
                  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
                calc ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (24 : ℝ) / ((p : ℝ) ^ 2)
                    = 24 * ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ 24 * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / ((n : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
                  _ ≤ 24 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two z) (by norm_num)
                  _ = 48 := by norm_num
        have hmul := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ 2 * (a : ℝ) * (M : ℝ) by positivity)
        linarith

private lemma poly_zone2_sum_sq_le (a N M K z L : ℕ) (b c : ℤ)
    (ha : 1 ≤ a) (hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m)
    (hz4 : 4 ≤ z) (hL4 : 4 ≤ L)
    (hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ)) (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ))
    (hzone2 : Real.exp 48 * 3072 ≤ (Real.log (Real.log (N : ℝ))) ^ 24) :
    ∑ m ∈ Finset.Icc 1 M, (zone2Prod (polyShiftK a b c K m) z L) ^ 2 ≤
      (Real.exp 1 + (a : ℝ)) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set P2all := (Finset.Ioc z L).filter Nat.Prime
  let Y : ℕ → ℝ := fun m =>
    ∑ p ∈ P2all, if p ∣ (polyShiftK a b c K m) then (8 : ℝ) / (p : ℝ) else 0
  have hB_le_expY : ∀ m ∈ Finset.Icc 1 M, (zone2Prod (polyShiftK a b c K m) z L) ^ 2 ≤ Real.exp (Y m) := by
    intro m _hm
    dsimp only [zone2Prod, Y]
    rw [← Finset.prod_pow, ← Finset.sum_filter]
    set S2 := Finset.filter (fun p : ℕ => z < p ∧ p ≤ L) (polyShiftK a b c K m).primeFactors
    have hS2_sub : S2 ⊆ P2all.filter (fun p => p ∣ (polyShiftK a b c K m)) := by
      intro p hp
      obtain ⟨hpf, hzlt, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzlt, hpL⟩,
        Nat.prime_of_mem_primeFactors hpf⟩, Nat.dvd_of_mem_primeFactors hpf⟩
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
      _ ≤ Real.exp (∑ p ∈ P2all.filter (fun p => p ∣ (polyShiftK a b c K m)), (8 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun _ _ _ => by positivity)
  have hY_pt : ∀ m, Real.exp (Y m) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
    intro m
    have hY_le : Y m ≤ 16 * Real.log (Real.log (Real.log (N : ℝ))) + 48 := by
      have hsub : P2all ⊆ (Finset.Icc 2 L).filter Nat.Prime := fun p hp => by
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
      have h1 : Y m ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        calc Y m ≤ ∑ p ∈ P2all, (8 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p _ => by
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
    calc Real.exp (Y m) ≤ Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ))) + 48) :=
          Real.exp_le_exp.mpr hY_le
      _ = Real.exp 48 * Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ)))) := by
          rw [Real.exp_add, mul_comm]
      _ = Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
          congr 1
          have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hll_pos]
  have hY_sq : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 ≤ 768 * (a : ℝ) * (M : ℝ) / ((z : ℝ) ^ 2) := by
    have hexp : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 =
        ∑ p ∈ P2all, ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m))).card : ℝ) := by
      have h1 : ∀ m, (Y m) ^ 2 = ∑ p ∈ P2all, ∑ q ∈ P2all,
          (if p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m) then ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) else 0) := by
        intro m
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp_all
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp]
    have hL2M : L * L ≤ M := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have : (L : ℝ) * (L : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hsplit_pq : ∀ p ∈ P2all,
        ∑ q ∈ P2all, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m))).card : ℝ) ≤
        256 * (a : ℝ) * (M : ℝ) / ((p : ℝ) ^ 3) +
          ∑ q ∈ P2all, 512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
      intro p hp
      obtain ⟨hpIoc, hpPr⟩ := Finset.mem_filter.mp hp
      have hp_le_L : p ≤ L := (Finset.mem_Ioc.mp hpIoc).2
      have hpM : p ≤ M := by nlinarith
      have hdiag_term : ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ p ∣ (polyShiftK a b c K m))).card : ℝ) ≤
          256 * (a : ℝ) * (M : ℝ) / ((p : ℝ) ^ 3) := by
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ p ∣ (polyShiftK a b c K m)) =
            (Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m)) := by ext m; simp
        rw [hfilt]
        have hcnt := card_Icc_poly_dvd_le_real a b c ha M K p hpPr.pos hpM hpPr.squarefree hpos
        rw [hpPr.primeFactors, Finset.card_singleton, pow_one] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) * ((a : ℝ) * (2 * (M : ℝ) * 2 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 256 * (a : ℝ) * (M : ℝ) / ((p : ℝ) ^ 3) := by ring
      have hoff : ∀ q ∈ P2all, q ≠ p →
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m))).card : ℝ) ≤
          512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        intro q hq hqp
        obtain ⟨hqIoc, hqPr⟩ := Finset.mem_filter.mp hq
        have hq_le_L : q ≤ L := (Finset.mem_Ioc.mp hqIoc).2
        have hcop : p.Coprime q := (hpPr.coprime_iff_not_dvd).mpr fun hdvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hpPr hqPr).mp hdvd).symm
        have hpq_le_M : p * q ≤ M := (Nat.mul_le_mul hp_le_L hq_le_L).trans hL2M
        have hpq_sqf : Squarefree (p * q) :=
          (Nat.squarefree_mul hcop).mpr ⟨hpPr.squarefree, hqPr.squarefree⟩
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m)) =
            (Finset.Icc 1 M).filter (fun m => p * q ∣ (polyShiftK a b c K m)) := by
          ext m
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hcnt := card_Icc_poly_dvd_le_real a b c ha M K (p * q) (Nat.mul_pos hpPr.pos hqPr.pos)
          hpq_le_M hpq_sqf hpos
        have hpf : (p * q).primeFactors.card = 2 := by
          rw [Nat.primeFactors_mul hpPr.ne_zero hqPr.ne_zero, hpPr.primeFactors, hqPr.primeFactors,
            Finset.card_union_of_disjoint (by simp [Ne.symm hqp])]
          simp
        rw [hpf] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p * q ∣ (polyShiftK a b c K m))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) * ((a : ℝ) * (2 * (M : ℝ) * 2 ^ 2 / ((p * q : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by push_cast; ring
      have hsum_er : ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m))).card : ℝ) =
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ p ∣ (polyShiftK a b c K m))).card : ℝ) +
          ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m))).card : ℝ) :=
        (Finset.add_sum_erase _ _ hp).symm
      rw [hsum_er]
      have h2 : ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (polyShiftK a b c K m) ∧ q ∣ (polyShiftK a b c K m))).card : ℝ) ≤
          ∑ q ∈ P2all, 512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        calc _ ≤ ∑ q ∈ P2all.erase p, 512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun q hq => hoff q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
          _ ≤ ∑ q ∈ P2all, 512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) fun _ _ _ => by positivity
      linarith
    calc ∑ p ∈ P2all, ∑ q ∈ P2all, _
        ≤ ∑ p ∈ P2all, (256 * (a : ℝ) * (M : ℝ) / ((p : ℝ) ^ 3) +
            ∑ q ∈ P2all, 512 * (a : ℝ) * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2))) :=
          Finset.sum_le_sum hsplit_pq
      _ = (256 * (a : ℝ) * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3)) +
          (512 * (a : ℝ) * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (256 * (a : ℝ) * (M : ℝ)) * (1 / ((z : ℝ) ^ 2)) + (512 * (a : ℝ) * (M : ℝ)) * (1 / (z : ℝ)) ^ 2 := by
          have hcube : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3) ≤ 1 / ((z : ℝ) ^ 2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity).trans
              (sum_inv_cube_tail z L (by omega))
          have hsq : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (z : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity).trans
              (sum_inv_sq_tail z L (by omega))
          have hsq_nn : 0 ≤ ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
          have hsq2 := pow_le_pow_left₀ hsq_nn hsq 2
          have haM : 0 ≤ (a : ℝ) * (M : ℝ) := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hcube (by linarith))
            (mul_le_mul_of_nonneg_left hsq2 (by linarith))
      _ = 768 * (a : ℝ) * (M : ℝ) / ((z : ℝ) ^ 2) := by ring
  have hsplit_m : ∀ m ∈ Finset.Icc 1 M,
      (zone2Prod (polyShiftK a b c K m) z L) ^ 2 ≤
      Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by
    intro m hm
    have h1 := hB_le_expY m hm
    by_cases hY1 : Y m ≤ 1
    · have h2 : Real.exp (Y m) ≤ Real.exp 1 := Real.exp_le_exp.mpr hY1
      have h3 : 0 ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by positivity
      linarith
    · have hYgt : 1 < Y m := not_le.mp hY1
      have hYsq1 : 1 ≤ (Y m) ^ 2 := by nlinarith
      have h2 := hY_pt m
      have h3 : Real.exp (Y m) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by
        nlinarith [Real.exp_pos 48, show 0 ≤ (Real.log (Real.log (N : ℝ))) ^ 16 by positivity]
      linarith [Real.exp_pos 1]
  calc ∑ m ∈ Finset.Icc 1 M, (zone2Prod (polyShiftK a b c K m) z L) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2) :=
        Finset.sum_le_sum hsplit_m
    _ = Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_comm (M : ℝ), ← Finset.mul_sum]
    _ ≤ Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (768 * (a : ℝ) * (M : ℝ) / ((z : ℝ) ^ 2)) := by
        gcongr
    _ ≤ (Real.exp 1 + (a : ℝ)) * (M : ℝ) := by
        have hz_sq_ge : (Real.log (Real.log (N : ℝ))) ^ 40 / 4 ≤ (z : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hz_ge 2
          calc (Real.log (Real.log (N : ℝ))) ^ 40 / 4
              = ((Real.log (Real.log (N : ℝ))) ^ 20 / 2) ^ 2 := by ring
            _ ≤ (z : ℝ) ^ 2 := h1
        have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
        have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
        have hratio : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 768 / ((z : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hz_pos)]
          have h40 : (Real.log (Real.log (N : ℝ))) ^ 40 =
              (Real.log (Real.log (N : ℝ))) ^ 16 * (Real.log (Real.log (N : ℝ))) ^ 24 := by ring
          nlinarith [pow_pos hll_pos 16]
        have hmul : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (768 * (a : ℝ) * (M : ℝ) / ((z : ℝ) ^ 2)) =
            (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 768 / ((z : ℝ) ^ 2)) * ((a : ℝ) * (M : ℝ)) := by ring
        rw [hmul]
        have haM : 0 ≤ (a : ℝ) * (M : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hratio haM]

private lemma poly_val_abs_le_half_K (a N M K : ℕ) (b c : ℤ)
    (hKeq : N = 2 * K) (hNBP : (16 * (a + b.natAbs + c.natAbs + 1)) ^ 2 ≤ N)
    (hMhi : (M : ℝ) ^ 4 ≤ (N : ℝ)) (hM1 : 1 ≤ M) :
    ∀ m ∈ Finset.Icc 1 M, |polyVal a b c m| ≤ (K : ℤ) / 2 := by
  let B_P : ℕ := a + b.natAbs + c.natAbs + 1
  have hNBP' : (16 * B_P) ^ 2 ≤ N := hNBP
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hB1 : 1 ≤ B_P := by omega
    have hN1 : 1 ≤ N := le_trans (by nlinarith : 1 ≤ (16 * B_P) ^ 2) hNBP'
    exact_mod_cast hN1
  have hM2_le_sqrt : (M : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hN_pos.le]; nlinarith [hMhi]
    nlinarith [sq_nonneg ((M : ℝ) ^ 2), Real.sqrt_nonneg (N : ℝ)]
  have hBP_sq : (16 * (B_P : ℝ)) ≤ Real.sqrt (N : ℝ) := by
    have h1' : (16 * (B_P : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hNBP
    have h2' := Real.sqrt_le_sqrt h1'
    rwa [Real.sqrt_sq (by positivity)] at h2'
  have h2 : (B_P : ℝ) * (M : ℝ) ^ 2 ≤ (N : ℝ) / 8 := by
    have hmul := mul_le_mul hBP_sq hM2_le_sqrt (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hN_pos.le] at hmul
    linarith
  have h3 : (B_P : ℤ) * (M : ℤ) ^ 2 ≤ (K : ℤ) / 2 := by
    have h2' : (8 * ((B_P : ℤ) * (M : ℤ) ^ 2) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    have h2z : 8 * ((B_P : ℤ) * (M : ℤ) ^ 2) ≤ (N : ℤ) := by exact_mod_cast h2'
    omega
  intro m hm
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h1 : |polyVal a b c m| ≤ (B_P : ℤ) * (M : ℤ) ^ 2 := by
    unfold polyVal
    have hab1 := abs_add_le ((a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ)) c
    have hab2 := abs_add_le ((a : ℤ) * (m : ℤ) ^ 2) (b * (m : ℤ))
    have hab : |(a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c| ≤
        |(a : ℤ) * (m : ℤ) ^ 2| + |b * (m : ℤ)| + |c| := by linarith
    have ha_abs : |(a : ℤ) * (m : ℤ) ^ 2| = (a : ℤ) * (m : ℤ) ^ 2 := abs_of_nonneg (by positivity)
    have hb_abs : |b * (m : ℤ)| = (b.natAbs : ℤ) * (m : ℤ) := by
      rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Int.natCast_nonneg m)]
    have hc_abs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
    have hm_le : (m : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmM
    have hM1z : (1 : ℤ) ≤ (M : ℤ) := by omega
    have hm2_le : (m : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
    have hm_le_M2 : (m : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
    have h1_le_M2 : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
    have hBP_eq : (B_P : ℤ) = (a : ℤ) + (b.natAbs : ℤ) + (c.natAbs : ℤ) + 1 := by
      dsimp only [B_P]; push_cast; ring
    have ha_t : (a : ℤ) * (m : ℤ) ^ 2 ≤ (a : ℤ) * (M : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_left hm2_le (Int.natCast_nonneg a)
    have hb_t : (b.natAbs : ℤ) * (m : ℤ) ≤ (b.natAbs : ℤ) * (M : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_left hm_le_M2 (Int.natCast_nonneg b.natAbs)
    have hc_t : (c.natAbs : ℤ) ≤ (c.natAbs : ℤ) * (M : ℤ) ^ 2 :=
      le_mul_of_one_le_right (Int.natCast_nonneg c.natAbs) h1_le_M2
    have hM2_nn : (0 : ℤ) ≤ (M : ℤ) ^ 2 := sq_nonneg _
    rw [hBP_eq]
    linarith [hab, ha_abs, hb_abs, hc_abs, ha_t, hb_t, hc_t, hM2_nn]
  exact h1.trans h3

private lemma poly_sieve_pointwise (N v z L : ℕ) (hN10000 : 10000 ≤ N)
    (hv_pos : 0 < v) (hv_le : v ≤ N) (hz4 : 4 ≤ z) (hz_le_L : z ≤ L)
    (hL_def : L = ⌊Real.log (N : ℝ)⌋₊) :
    (CentralSelberg.singular (2 * v)) ^ 2 ≤
      4 * Real.exp 6 * (zone1Prod v z * zone2Prod v z L) := by
  rw [singular_two_mul hv_pos]
  unfold CentralSelberg.singular
  rw [← Finset.prod_pow]
  set P := v.primeFactors.filter (fun p : ℕ => 2 < p)
  set P3 := P.filter (fun p : ℕ => p = 3)
  set P1 := v.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z)
  set P2 := v.primeFactors.filter (fun p : ℕ => z < p ∧ p ≤ L)
  set P4 := v.primeFactors.filter (fun p : ℕ => L < p)
  have hP_sub : P ⊆ P3 ∪ (P1 ∪ (P2 ∪ P4)) := by
    intro p hp
    obtain ⟨hpf, hgt2⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    by_cases h3 : p = 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have h4 : p = 4 := by omega
        subst h4
        exact (by decide : ¬ Nat.Prime 4) hpr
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
      simp only [Finset.mem_union, Finset.mem_filter, P3, P, P1, P2, P4] at hp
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
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; exact hmem3 ((Finset.mem_filter.mp hp).2 ▸ hp)
      rw [hemp]; norm_num
  have hP4_le : ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp 6 := by
    subst hL_def; exact zone3_prod_bound N v hN10000 hv_pos hv_le
  have hA_nn : 0 ≤ zone1Prod v z := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ zone2Prod v z L := Finset.prod_nonneg fun _ _ => sq_nonneg _
  calc ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 2)) ^ 2
      ≤ ∏ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), (1 + 1 / ((p : ℝ) - 2)) ^ 2 :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hP_sub (fun _ _ => sq_nonneg _)
          (fun p hp _ => hone_le p hp)
    _ = (∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2) *
        (zone1Prod v z * (zone2Prod v z L * ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2)) := by
        rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_union hdisj3]
        dsimp only [zone1Prod, zone2Prod]
    _ ≤ 4 * (zone1Prod v z * (zone2Prod v z L * Real.exp 6)) := by
        have hP4_nn : 0 ≤ ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
        apply mul_le_mul hP3_le _ (mul_nonneg hA_nn (mul_nonneg hB_nn hP4_nn)) (by norm_num)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP4_le hB_nn) hA_nn
    _ = 4 * Real.exp 6 * (zone1Prod v z * zone2Prod v z L) := by ring

private lemma poly_sieve_eventually_params :
    ∃ N₂ : ℕ, 10000 ≤ N₂ ∧ ∀ N : ℕ, N₂ ≤ N →
      (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ 2 * Real.log (Real.log (N : ℝ)) ∧
      Real.exp 48 * 3072 ≤ (Real.log (Real.log (N : ℝ))) ^ 24 ∧
      (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      (Real.log (Real.log (N : ℝ))) ^ 20 + 2 ≤ Real.log (N : ℝ) := by
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_lll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_ll
  have hev_zJ : ∀ᶠ N : ℕ in atTop,
      (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    filter_upwards [log_log_poly_lt_log 3 10000 (by norm_num) (by norm_num),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ))] with N hN h3
    nlinarith
  have hev_zone2 : ∀ᶠ N : ℕ in atTop,
      Real.exp 48 * 3072 ≤ (Real.log (Real.log (N : ℝ))) ^ 24 := by
    have hpow : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ 24) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp ht_ll
    exact hpow.eventually (eventually_ge_atTop (Real.exp 48 * 3072))
  have hll_log : Tendsto (fun N : ℕ => ((Real.log (Real.log (N : ℝ))) ^ 20 + 2) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 20 / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 20 (by norm_num : (1 : ℝ) ≠ 0)
    have h2 : Tendsto (fun u : ℝ => (2 : ℝ) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun u : ℝ => ((Real.log u) ^ 20 + 2) / u) atTop (𝓝 0) := by
      simpa [add_div] using h1.add h2
    exact h3.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ N : ℕ in atTop,
      (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ 2 * Real.log (Real.log (N : ℝ)) ∧
      Real.exp 48 * 3072 ≤ (Real.log (Real.log (N : ℝ))) ^ 24 ∧
      (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      (Real.log (Real.log (N : ℝ))) ^ 20 + 2 ≤ Real.log (N : ℝ) := by
    filter_upwards [hev_zJ, hev_zone2, ht_ll.eventually (eventually_ge_atTop (10 : ℝ)),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ)),
      hll_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 10000] with N h1 h2 h3 h4 h5 h6
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact ⟨h1, h2, h3, h4, (div_le_one hlogN_pos).mp h5.le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨max N₀ 10000, le_max_right _ _, fun N hN => hN₀ N ((le_max_left _ _).trans hN)⟩

theorem poly_sum_singular_sq_le (a : ℕ) (b c : ℤ) (ha : 1 ≤ a) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N₂ : ℕ, 10000 ≤ N₂ ∧
      ∀ N M : ℕ, N₂ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        ∑ m ∈ Finset.Icc 1 M,
          (CentralSelberg.singular (((N : ℤ) - 2 * polyVal a b c m).toNat)) ^ 2 ≤ C₂ * (M : ℝ) := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := poly_sieve_eventually_params
  let B_P : ℕ := a + b.natAbs + c.natAbs + 1
  refine ⟨4 * Real.exp 6 * Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (Real.exp 1 + (a : ℝ))), by positivity,
    max N₀ ((16 * B_P) ^ 2), hN₀_ge.trans (le_max_left _ _), ?_⟩
  intro N M hN hEven hMlo hMhi
  obtain ⟨hzJ, hzone2, hll10, hlll2, hzL⟩ := hN₀ N ((le_max_left ..).trans hN)
  have hN10000 : 10000 ≤ N := hN₀_ge.trans ((le_max_left ..).trans hN)
  have hNBP : (16 * B_P) ^ 2 ≤ N := (le_max_right ..).trans hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    nlinarith
  have hM1 : 1 ≤ M := by
    by_contra h0; have : M = 0 := by omega
    subst this; simp at hM_pos
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hPoly_bd := poly_val_abs_le_half_K a N M K b c hKeq hNBP hMhi hM1
  have hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m := fun m hm => by
    have hbd := (abs_le.mp (hPoly_bd m hm)).2; omega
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
    push_cast
    linarith [show (4 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hz_le_L : z ≤ L := Nat.floor_mono (by linarith)
  have hL4 : 4 ≤ L := hz4.trans hz_le_L
  have hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ) :=
    Nat.floor_le (by linarith [Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))])
  let A : ℕ → ℝ := fun m => zone1Prod (polyShiftK a b c K m) z
  let B : ℕ → ℝ := fun m => zone2Prod (polyShiftK a b c K m) z L
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      (CentralSelberg.singular (((N : ℤ) - 2 * polyVal a b c m).toNat)) ^ 2 ≤ 4 * Real.exp 6 * (A m * B m) := by
    intro m hm
    have hbd := abs_le.mp (hPoly_bd m hm)
    set v := polyShiftK a b c K m
    have hv_pos : 0 < v := by dsimp only [v, polyShiftK]; omega
    have hv_le : v ≤ N := by dsimp only [v, polyShiftK]; omega
    have h2v : ((N : ℤ) - 2 * polyVal a b c m).toNat = 2 * v := by dsimp only [v, polyShiftK]; omega
    rw [h2v]
    exact poly_sieve_pointwise N v z L hN10000 hv_pos hv_le hz4 hz_le_L rfl
  have hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlog_z : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
      have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
      calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
        _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
    have hJ_le : (J : ℝ) ≤ 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400 :=
      Nat.floor_le (by linarith)
    have hlog_prod : (J : ℝ) * Real.log (z : ℝ) ≤ Real.log (M : ℝ) := by
      have hM_log : 2 * Real.log (Real.log (N : ℝ)) ≤ Real.log (M : ℝ) := by
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have h := Real.log_le_log (sq_pos_of_pos hlogN_pos) hMlo
        rw [Real.log_pow] at h
        norm_num at h
        linarith
      have h1 : (J : ℝ) * Real.log (z : ℝ) ≤
          (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
            (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) := by
        have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
        have hJ_nn : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith
      exact h1.trans (hzJ.trans hM_log)
    rw [← Real.exp_log (pow_pos hz_pos J), ← Real.exp_log hM_pos]
    apply Real.exp_le_exp.mpr
    rwa [Real.log_pow]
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
      have hll_ne : Real.log (Real.log (N : ℝ)) ≠ 0 := by linarith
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
  have hJ1 : 1 ≤ J := by
    apply Nat.le_floor
    push_cast
    linarith
  have hZone1 : ∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 ≤ (1 + 2 * (a : ℝ) * Real.exp 48) * (M : ℝ) :=
    poly_zone1_sum_sq_le a M K z J b c ha hpos hz4 hJ1 hzJ_pow hJ_ge
  have hZone2 : ∑ m ∈ Finset.Icc 1 M, (B m) ^ 2 ≤ (Real.exp 1 + (a : ℝ)) * (M : ℝ) :=
    poly_zone2_sum_sq_le a N M K z L b c ha hpos hz4 hL4 hL_le_log hMlo hll10 hz_ge hzone2
  have hCS : ∑ m ∈ Finset.Icc 1 M, A m * B m ≤
      Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (Real.exp 1 + (a : ℝ))) * (M : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 M) A B
    have h2 : Real.sqrt (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, (B m) ^ 2) ≤
        Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + (a : ℝ)) * (M : ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hZone1) (Real.sqrt_le_sqrt hZone2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + (a : ℝ)) * (M : ℝ)) =
        Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (Real.exp 1 + (a : ℝ))) * (M : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      calc Real.sqrt (1 + 2 * (a : ℝ) * Real.exp 48) * Real.sqrt (M : ℝ) *
            (Real.sqrt (Real.exp 1 + (a : ℝ)) * Real.sqrt (M : ℝ))
          = (Real.sqrt (1 + 2 * (a : ℝ) * Real.exp 48) * Real.sqrt (Real.exp 1 + (a : ℝ))) *
            (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
        _ = Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (Real.exp 1 + (a : ℝ))) * (M : ℝ) := by
            rw [← Real.sqrt_mul (by positivity), Real.mul_self_sqrt hM_pos.le]
    exact h1.trans (h2.trans_eq h3)
  calc ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (((N : ℤ) - 2 * polyVal a b c m).toNat)) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, 4 * Real.exp 6 * (A m * B m) := Finset.sum_le_sum hpt
    _ = 4 * Real.exp 6 * ∑ m ∈ Finset.Icc 1 M, A m * B m := by rw [← Finset.mul_sum]
    _ ≤ 4 * Real.exp 6 * (Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (Real.exp 1 + (a : ℝ))) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = 4 * Real.exp 6 * Real.sqrt ((1 + 2 * (a : ℝ) * Real.exp 48) * (Real.exp 1 + (a : ℝ))) * (M : ℝ) := by ring


end

end Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolySieveL2
