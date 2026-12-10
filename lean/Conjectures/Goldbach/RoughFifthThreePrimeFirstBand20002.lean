import Mathlib
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b

namespace RoughFifthThreeHelper

lemma mertens_band (x1 y : ℝ) (hx1_gt15 : (10 : ℝ) ^ (15 : ℕ) < x1) (hy : x1 ≤ y) :
    ∑ p ∈ (Finset.range (Nat.floor y + 1)).filter (fun p : ℕ => p.Prime ∧ x1 < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (y + 1)) - Real.log (Real.log x1) +
        6836e-9 / Real.log (y + 1) + 2964e-9 / Real.log x1 := by
  classical
  have hMert := Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
  have hy1_gt15 : (10 : ℝ) ^ (15 : ℕ) < y + 1 := by linarith
  have hm1 := (hMert x1 hx1_gt15).1
  have hm2 := (hMert (y + 1) hy1_gt15).2
  set S1 : Finset ℕ := (Finset.range ⌈x1⌉₊).filter Nat.Prime
  set S2 : Finset ℕ := (Finset.range ⌈y + 1⌉₊).filter Nat.Prime
  set Sb : Finset ℕ := (Finset.range (Nat.floor y + 1)).filter (fun p : ℕ => p.Prime ∧ x1 < (p : ℝ))
  have hS1_sub : S1 ⊆ S2 := by
    intro p hp
    simp only [S1, S2, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.ceil_mono (by linarith)), hp.2⟩
  have hSb_sub : Sb ⊆ S2 \ S1 := by
    intro p hp
    simp only [Sb, S1, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨⟨?_, hp.2.1⟩, ?_⟩
    · have hp_le_y : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hp.1) (Nat.floor_le (by linarith))
      have hp_lt : (p : ℝ) < y + 1 := by linarith
      exact Nat.cast_lt.mp (lt_of_lt_of_le hp_lt (Nat.le_ceil _))
    · intro hcontra
      have hceil_le : ⌈x1⌉₊ ≤ p := Nat.ceil_le.mpr hp.2.2.le
      omega
  have hsum_le : ∑ p ∈ Sb, (1 : ℝ) / (p : ℝ) ≤
      (∑ p ∈ S2, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_sdiff hS1_sub, add_sub_cancel_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSb_sub (fun _ _ _ => by positivity)
  linarith

lemma rho_mul_le (q r : ℕ) (hqP : q.Prime) (hrP : r.Prime)
    (hq_gt : (10000 : ℝ) < (q : ℝ)) (hr_gt : (10000 : ℝ) < (r : ℝ)) :
    (∏ p ∈ (q * r).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      (1001 / 1000 : ℝ) ^ 2 := by
  classical
  have hfactor_le : ∀ p : ℕ, (10000 : ℝ) < (p : ℝ) → ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (1001 / 1000 : ℝ) := by
    intro p hp
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpf : (q * r).primeFactors = {q, r} := by
    rw [Nat.primeFactors_mul hqP.ne_zero hrP.ne_zero, hqP.primeFactors, hrP.primeFactors]
    ext t
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  rw [hpf]
  have hq2_gt : 2 < q := by
    have : (2 : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast this
  have hr2_gt : 2 < r := by
    have : (2 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  have hfilt : ({q, r} : Finset ℕ).filter (fun p => 2 < p) = {q, r} := by
    apply Finset.filter_true_of_mem
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  rw [hfilt]
  by_cases hqr_eq : q = r
  · subst hqr_eq
    have hpair : ({q, q} : Finset ℕ) = {q} := Finset.pair_eq_singleton q
    rw [hpair, Finset.prod_singleton]
    have h2 := hfactor_le q hq_gt
    nlinarith
  · rw [Finset.prod_pair hqr_eq]
    have hq2 := hfactor_le q hq_gt
    have hr2 := hfactor_le r hr_gt
    have hr_nonneg : 0 ≤ ((r : ℝ) - 1) / ((r : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    calc ((q : ℝ) - 1) / ((q : ℝ) - 2) * (((r : ℝ) - 1) / ((r : ℝ) - 2))
        ≤ (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) := mul_le_mul hq2 hr2 hr_nonneg (by norm_num)
      _ = (1001 / 1000 : ℝ) ^ 2 := by ring

lemma log_two_thirds_gt_neg_one : (-1 : ℝ) < Real.log (2 / 3 : ℝ) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h2ge : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3lt : Real.log (3 : ℝ) < 1.5 := by
    have hsq : (9 : ℝ) < Real.exp 3 := by
      have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    have h32 : Real.exp 3 = Real.exp (3 / 2 : ℝ) * Real.exp (3 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have hlt : (3 : ℝ) < Real.exp (3 / 2 : ℝ) := by nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  linarith

end RoughFifthThreeHelper

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.RoughFifthThreePrimeFirstBand20002 : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    let C₂ : ℝ := ∏' t : ℕ, if t.Prime ∧ 2 < t then 1 - 1/((t:ℝ)-1)^2 else 1
    let H := fun N : ℕ => 2*C₂ *
      (∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t:ℝ)-1)/((t:ℝ)-2)) *
      (N : ℝ)/(Real.log N)^2
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      (((C N).filter (fun p => ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
        q ≤ r ∧ r ≤ s ∧ N-p = q*r*s ∧ q^50000 ≤ N^10001)).card : ℝ) ≤ (12/10000 : ℝ)*H N) := by
  classical
  dsimp only
  set C₂ : ℝ := ∏' t : ℕ, if t.Prime ∧ 2 < t then 1 - 1/((t:ℝ)-1)^2 else 1
  have hC₂_nonneg : 0 ≤ C₂ := by
    apply tprod_nonneg
    intro t
    split_ifs with ht
    · have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.2
      have h1 : (1 : ℝ) ≤ ((t : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((t : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    · norm_num
  obtain ⟨X0, hSieve⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve (1 / 100 : ℝ) (by norm_num)
  set X0' : ℝ := max 1 X0
  set N₀ : ℕ := max 4 (max (Nat.ceil (Real.exp (10 ^ 7 : ℝ))) (Nat.ceil ((2 * X0') ^ 3)))
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro N hN hNeven
  have hN_ge4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hN_ge4)
  have hN_ge_exp : Real.exp (10 ^ 7 : ℝ) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (10 ^ 7 : ℝ)) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hN_ge_X0 : (2 * X0') ^ 3 ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((2 * X0') ^ 3) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : (10 ^ 7 : ℝ) ≤ L := by
    have h1 : Real.log (Real.exp (10 ^ 7 : ℝ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) < Real.exp (10 ^ 7 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  set x1 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 5)
  set x2 : ℝ := (N : ℝ) ^ ((10001 : ℝ) / 50000)
  set x3 : ℝ := (N : ℝ) ^ ((2 : ℝ) / 5)
  have hx1_pos : 0 < x1 := Real.rpow_pos_of_pos hN_pos _
  have hx2_pos : 0 < x2 := Real.rpow_pos_of_pos hN_pos _
  have hx3_pos : 0 < x3 := Real.rpow_pos_of_pos hN_pos _
  have hlog_x1 : Real.log x1 = (1 / 5 : ℝ) * L := by
    dsimp only [x1, L]; rw [Real.log_rpow hN_pos]
  have hlog_x2 : Real.log x2 = (10001 / 50000 : ℝ) * L := by
    dsimp only [x2, L]; rw [Real.log_rpow hN_pos]
  have hlog_x3 : Real.log x3 = (2 / 5 : ℝ) * L := by
    dsimp only [x3, L]; rw [Real.log_rpow hN_pos]
  have hx1_gt15 : (10 : ℝ) ^ (15 : ℕ) < x1 := by
    have hlog10 : Real.log (10 : ℝ) < 3 := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h5 : Real.log 5 < 2 := by
        have hlt : (5 : ℝ) < Real.exp 2 := by
          have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hlog_lt : Real.log ((10 : ℝ) ^ (15 : ℕ)) < Real.log x1 := by
      rw [Real.log_pow, hlog_x1]
      norm_num only [Nat.cast_ofNat]
      linarith
    exact (Real.log_lt_log_iff (by positivity) hx1_pos).mp hlog_lt
  have hx1_le_x2 : x1 ≤ x2 :=
    Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
  have hx2_le_x3 : x2 ≤ x3 :=
    Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
  have hx3_lt_N3 : x3 < (N : ℝ) / 3 := by
    have hlog_lt : Real.log x3 < Real.log ((N : ℝ) / 3) := by
      rw [hlog_x3, Real.log_div hN_pos.ne' (by norm_num)]
      have hlog3 : Real.log (3 : ℝ) < 2 := by
        have hlt : (3 : ℝ) < Real.exp 2 := by
          have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
      linarith
    exact (Real.log_lt_log_iff hx3_pos (by positivity)).mp hlog_lt
  set Sbad : Finset ℕ := ((Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)).filter (fun p => ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
    q ≤ r ∧ r ≤ s ∧ N-p = q*r*s ∧ q^50000 ≤ N^10001)
  set Q : Finset ℕ := (Finset.range (Nat.floor x2 + 1)).filter (fun q => q.Prime ∧ x1 < (q : ℝ) ∧ Nat.Coprime q N)
  set R : Finset ℕ := (Finset.range (Nat.floor x3 + 1)).filter (fun r => r.Prime ∧ x1 < (r : ℝ) ∧ Nat.Coprime r N)
  set inner : ℕ → ℕ → Finset ℕ := fun q r =>
    (Finset.range (Nat.floor ((2 / 3 : ℝ) * (N : ℝ) / ((q * r : ℕ) : ℝ)) + 1)).filter
      (fun s => s.Prime ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1 : ℤ) * ((q * r : ℕ) : ℤ) * (s : ℤ))))
  have hsub : Sbad ⊆ (Q ×ˢ R).biUnion (fun qr => (inner qr.1 qr.2).image (fun s => N - qr.1 * qr.2 * s)) := by
    intro p hp
    simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hpN, hpPrime, hN3p, h3p2N, h1Np, hminFac⟩, q, r, s, hqP, hrP, hsP, hqr, hrs, hNp, hqpow⟩
    have hq_dvd : q ∣ N - p := ⟨r * s, by rw [hNp]; ring⟩
    have hmin_le_q : (N - p).minFac ≤ q := Nat.minFac_le_of_dvd hqP.two_le hq_dvd
    have hN_lt_q5 : N < q ^ 5 := lt_of_lt_of_le hminFac (Nat.pow_le_pow_left hmin_le_q 5)
    have hx1_lt_q : x1 < (q : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
      have h1 : (N : ℝ) < (q : ℝ) ^ (5 : ℕ) := by exact_mod_cast hN_lt_q5
      have h2 : ((N : ℝ) ^ ((1 : ℝ) / 5)) < (((q : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5)) :=
        Real.rpow_lt_rpow hN_pos.le h1 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le] at h2
      norm_num at h2
      exact h2
    have hq_le_x2 : (q : ℝ) ≤ x2 := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
      have h1 : (q : ℝ) ^ (50000 : ℕ) ≤ (N : ℝ) ^ (10001 : ℕ) := by exact_mod_cast hqpow
      have h2 : (((q : ℝ) ^ (50000 : ℕ)) ^ ((1 : ℝ) / 50000)) ≤
          (((N : ℝ) ^ (10001 : ℕ)) ^ ((1 : ℝ) / 50000)) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le] at h2
      norm_num at h2
      exact h2
    have hq_lt_N3 : (q : ℝ) < (N : ℝ) / 3 := lt_of_le_of_lt (le_trans hq_le_x2 hx2_le_x3) hx3_lt_N3
    have hq_cop : Nat.Coprime q N := by
      rw [hqP.coprime_iff_not_dvd]
      intro hqN
      have hq_dvd_p : q ∣ p := by
        have hsum : (N - p) + p = N := Nat.sub_add_cancel hpN.le
        exact (Nat.dvd_add_right hq_dvd).mp (by rwa [hsum])
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpPrime).mp hq_dvd_p
      have hp_gt : (N : ℝ) / 3 < (p : ℝ) := by
        have : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast hN3p
        linarith
      rw [hqp] at hq_lt_N3
      linarith
    have hx1_lt_r : x1 < (r : ℝ) := lt_of_lt_of_le hx1_lt_q (by exact_mod_cast hqr)
    have hr_le_x3 : (r : ℝ) ≤ x3 := by
      have hNp_lt : (N : ℝ) - (p : ℝ) < (2 / 3 : ℝ) * (N : ℝ) := by
        have h1 : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast hN3p
        linarith
      have hqr2_le : (q : ℝ) * (r : ℝ) ^ 2 ≤ (N : ℝ) - (p : ℝ) := by
        have h1 : q * r * r ≤ N - p := by
          rw [hNp]; exact Nat.mul_le_mul_left (q * r) hrs
        have h2 : ((q * r * r : ℕ) : ℝ) ≤ ((N - p : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub hpN.le] at h2
        push_cast at h2
        nlinarith
      have hr2_lt : (r : ℝ) ^ 2 < (N : ℝ) ^ ((4 : ℝ) / 5) := by
        have hmul : x1 * (r : ℝ) ^ 2 < (N : ℝ) := by
          have hr2_pos : 0 < (r : ℝ) ^ 2 := by
            have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrP.pos
            positivity
          have h1 : x1 * (r : ℝ) ^ 2 < (q : ℝ) * (r : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hx1_lt_q hr2_pos
          linarith
        have hNsplit : (N : ℝ) = x1 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
          dsimp only [x1]
          rw [← Real.rpow_add hN_pos]
          norm_num
        rw [hNsplit] at hmul
        exact lt_of_mul_lt_mul_left hmul hx1_pos.le
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrP.pos
      have h2 : (((r : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2)) ≤
          (((N : ℝ) ^ ((4 : ℝ) / 5)) ^ ((1 : ℝ) / 2)) :=
        Real.rpow_le_rpow (by positivity) hr2_lt.le (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hN_pos.le] at h2
      norm_num at h2
      exact h2
    have hr_cop : Nat.Coprime r N := by
      rw [hrP.coprime_iff_not_dvd]
      intro hrN
      have hr_dvd : r ∣ N - p := ⟨q * s, by rw [hNp]; ring⟩
      have hr_dvd_p : r ∣ p := by
        have hsum : (N - p) + p = N := Nat.sub_add_cancel hpN.le
        exact (Nat.dvd_add_right hr_dvd).mp (by rwa [hsum])
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hrP hpPrime).mp hr_dvd_p
      have hp_gt : (N : ℝ) / 3 < (p : ℝ) := by
        have : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast hN3p
        linarith
      have hr_lt_N3 : (r : ℝ) < (N : ℝ) / 3 := lt_of_le_of_lt hr_le_x3 hx3_lt_N3
      rw [hrp] at hr_lt_N3
      linarith
    have hq_mem : q ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hq_le_x2), hqP, hx1_lt_q, hq_cop⟩
    have hr_mem : r ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hr_le_x3), hrP, hx1_lt_r, hr_cop⟩
    have hs_mem : s ∈ inner q r := by
      simp only [inner, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hsP, ?_⟩
      · apply Nat.lt_succ_of_le
        apply Nat.le_floor
        have hqr_pos : (0 : ℝ) < ((q * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqP.pos hrP.pos
        rw [le_div_iff₀ hqr_pos]
        have h1 : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast hN3p
        have h2 : ((N - p : ℕ) : ℝ) = (N : ℝ) - (p : ℝ) := Nat.cast_sub hpN.le
        have h3 : ((q * r : ℕ) : ℝ) * (s : ℝ) = ((N - p : ℕ) : ℝ) := by exact_mod_cast hNp.symm
        linarith
      · have htoNat : Int.toNat ((N : ℤ) + (-1 : ℤ) * ((q * r : ℕ) : ℤ) * (s : ℤ)) = p := by
          have heq : (N : ℤ) + (-1 : ℤ) * ((q * r : ℕ) : ℤ) * (s : ℤ) = (p : ℤ) := by
            have hcast : ((N - p : ℕ) : ℤ) = ((q * r : ℕ) : ℤ) * (s : ℤ) := by exact_mod_cast hNp
            have hsubz : ((N - p : ℕ) : ℤ) = (N : ℤ) - (p : ℤ) := Int.ofNat_sub hpN.le
            linarith
          rw [heq]
          exact Int.toNat_natCast p
        rw [htoNat]
        exact hpPrime
    rw [Finset.mem_biUnion]
    refine ⟨(q, r), Finset.mem_product.mpr ⟨hq_mem, hr_mem⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨s, hs_mem, ?_⟩
    rw [← hNp, Nat.sub_sub_self hpN.le]
  have hcard_le : (Sbad.card : ℝ) ≤ ∑ q ∈ Q, ∑ r ∈ R, ((inner q r).card : ℝ) := by
    have hnat : Sbad.card ≤ ∑ q ∈ Q, ∑ r ∈ R, (inner q r).card := by
      calc Sbad.card
          ≤ ((Q ×ˢ R).biUnion (fun qr => (inner qr.1 qr.2).image (fun s => N - qr.1 * qr.2 * s))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ qr ∈ Q ×ˢ R, ((inner qr.1 qr.2).image (fun s => N - qr.1 * qr.2 * s)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ qr ∈ Q ×ˢ R, (inner qr.1 qr.2).card :=
            Finset.sum_le_sum fun qr _ => Finset.card_image_le
        _ = ∑ q ∈ Q, ∑ r ∈ R, (inner q r).card := Finset.sum_product _ _ _
    exact_mod_cast hnat
  set D_N : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t : ℝ) - 1) / ((t : ℝ) - 2)
  have hD_nonneg : 0 ≤ D_N := by
    apply Finset.prod_nonneg
    intro t ht
    rw [Finset.mem_filter] at ht
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.2
    exact div_nonneg (by linarith) (by linarith)
  set H_N : ℝ := 2 * C₂ * D_N * (N : ℝ) / L ^ 2
  have hH_nonneg : 0 ≤ H_N :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₂_nonneg) hD_nonneg) hN_pos.le) (sq_nonneg _)
  have hinner_le : ∀ q ∈ Q, ∀ r ∈ R,
      ((inner q r).card : ℝ) ≤ (1683 / 100 : ℝ) * H_N * (1 / (q : ℝ)) * (1 / (r : ℝ)) := by
    intro q hq r hr
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    simp only [R, Finset.mem_filter, Finset.mem_range] at hr
    rcases hq with ⟨hq_rng, hqP, hx1_q, hq_cop⟩
    rcases hr with ⟨hr_rng, hrP, hx1_r, hr_cop⟩
    have hq_le_x2 : (q : ℝ) ≤ x2 := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hq_rng) (Nat.floor_le hx2_pos.le)
    have hr_le_x3 : (r : ℝ) ≤ x3 := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hr_rng) (Nat.floor_le hx3_pos.le)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrP.pos
    have hqr_pos : (0 : ℝ) < ((q * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqP.pos hrP.pos
    set X : ℝ := (2 / 3 : ℝ) * (N : ℝ) / ((q * r : ℕ) : ℝ)
    have hqr_le : ((q * r : ℕ) : ℝ) ≤ (N : ℝ) ^ ((30001 : ℝ) / 50000) := by
      rw [Nat.cast_mul]
      calc (q : ℝ) * (r : ℝ)
          ≤ x2 * x3 := mul_le_mul hq_le_x2 hr_le_x3 hr_pos.le hx2_pos.le
        _ = (N : ℝ) ^ ((30001 : ℝ) / 50000) := by
            dsimp only [x2, x3]; rw [← Real.rpow_add hN_pos]; norm_num
    have hX_ge_pow : (2 / 3 : ℝ) * (N : ℝ) ^ ((19999 : ℝ) / 50000) ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ hqr_pos]
      have hmul : (N : ℝ) ^ ((19999 : ℝ) / 50000) * ((q * r : ℕ) : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((19999 : ℝ) / 50000) * ((q * r : ℕ) : ℝ)
            ≤ (N : ℝ) ^ ((19999 : ℝ) / 50000) * (N : ℝ) ^ ((30001 : ℝ) / 50000) :=
              mul_le_mul_of_nonneg_left hqr_le (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hX_ge_X0 : X0 ≤ X := by
      have hX0'_pos : 0 < X0' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
      have hN13 : 2 * X0' ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : (((2 * X0') ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hN_ge_X0 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((19999 : ℝ) / 50000) :=
        Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
      have hX0_le : X0 ≤ X0' := le_max_right _ _
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge_pow
    have hlogX_ge : (399 / 1000 : ℝ) * L ≤ Real.log X := by
      have h1 : Real.log ((2 / 3 : ℝ) * (N : ℝ) ^ ((19999 : ℝ) / 50000)) ≤ Real.log X :=
        Real.log_le_log (by positivity) hX_ge_pow
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne',
          Real.log_rpow hN_pos] at h1
      linarith [RoughFifthThreeHelper.log_two_thirds_gt_neg_one]
    have hsieve_qr := hSieve X hX_ge_X0 (q * r) (N : ℤ) (-1)
      (Nat.mul_pos hqP.pos hrP.pos)
      (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hN_ge4).ne')
      (by rw [Int.natAbs_natCast]; exact hq_cop.mul_left hr_cop)
      (by
        rcases hNeven with ⟨k, hk⟩
        refine ⟨(k : ℤ) * ((q * r : ℕ) : ℤ), ?_⟩
        rw [hk]; push_cast; ring)
      (Or.inr rfl)
    have hrho_le := RoughFifthThreeHelper.rho_mul_le q r hqP hrP
      (by linarith [show (10000 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by norm_num])
      (by linarith [show (10000 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by norm_num])
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX_ge
    have hdiv_log : 1 / (Real.log X) ^ 2 ≤ 1 / ((399 / 1000 : ℝ) * L) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact sq_le_sq' (by linarith) hlogX_ge
    have hSstar_nonneg : 0 ≤ 2 * C₂ * D_N := mul_nonneg (mul_nonneg (by norm_num) hC₂_nonneg) hD_nonneg
    have hrho_nonneg : 0 ≤ ∏ p ∈ (q * r).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      apply Finset.prod_nonneg
      intro t ht
      rw [Finset.mem_filter] at ht
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.2
      exact div_nonneg (by linarith) (by linarith)
    have hsieve_rw : ((inner q r).card : ℝ) ≤
        (4 + 1 / 100 : ℝ) * (2 * C₂ * D_N) *
          (∏ p ∈ (q * r).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          X / (Real.log X) ^ 2 := by
      dsimp only [inner, X, D_N, C₂] at hsieve_qr ⊢
      rw [Int.natAbs_natCast] at hsieve_qr
      exact hsieve_qr
    have hstep1 : ((inner q r).card : ℝ) ≤
        (4 + 1 / 100 : ℝ) * (2 * C₂ * D_N) * ((1001 / 1000 : ℝ) ^ 2) * X / ((399 / 1000 : ℝ) * L) ^ 2 := by
      calc ((inner q r).card : ℝ)
          ≤ (4 + 1 / 100 : ℝ) * (2 * C₂ * D_N) *
              (∏ p ∈ (q * r).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              X * (1 / (Real.log X) ^ 2) := by
            rw [mul_one_div]; exact hsieve_rw
        _ ≤ (4 + 1 / 100 : ℝ) * (2 * C₂ * D_N) * ((1001 / 1000 : ℝ) ^ 2) *
              X * (1 / ((399 / 1000 : ℝ) * L) ^ 2) := by
            gcongr
        _ = (4 + 1 / 100 : ℝ) * (2 * C₂ * D_N) * ((1001 / 1000 : ℝ) ^ 2) * X / ((399 / 1000 : ℝ) * L) ^ 2 := by
            ring
    have hstep2 : (4 + 1 / 100 : ℝ) * (2 * C₂ * D_N) * ((1001 / 1000 : ℝ) ^ 2) * X / ((399 / 1000 : ℝ) * L) ^ 2 =
        ((4 + 1 / 100 : ℝ) * ((1001 / 1000 : ℝ) ^ 2) * (2 / 3 : ℝ) / (399 / 1000 : ℝ) ^ 2) *
        H_N * (1 / (q : ℝ)) * (1 / (r : ℝ)) := by
      dsimp only [X, H_N]
      rw [Nat.cast_mul]
      field_simp [hq_pos.ne', hr_pos.ne', hL_pos.ne']
    rw [hstep2] at hstep1
    have hconst : (4 + 1 / 100 : ℝ) * ((1001 / 1000 : ℝ) ^ 2) * (2 / 3 : ℝ) / (399 / 1000 : ℝ) ^ 2 ≤
        (1683 / 100 : ℝ) := by norm_num
    have hprod_nonneg : 0 ≤ H_N * (1 / (q : ℝ)) * (1 / (r : ℝ)) := by positivity
    calc ((inner q r).card : ℝ)
        ≤ ((4 + 1 / 100 : ℝ) * ((1001 / 1000 : ℝ) ^ 2) * (2 / 3 : ℝ) / (399 / 1000 : ℝ) ^ 2) *
            (H_N * (1 / (q : ℝ)) * (1 / (r : ℝ))) := by linarith
      _ ≤ (1683 / 100 : ℝ) * (H_N * (1 / (q : ℝ)) * (1 / (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hconst hprod_nonneg
      _ = (1683 / 100 : ℝ) * H_N * (1 / (q : ℝ)) * (1 / (r : ℝ)) := by ring
  have hQ_sum : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ (101 / 1000000 : ℝ) := by
    have hsubQ : Q ⊆ (Finset.range (Nat.floor x2 + 1)).filter (fun q : ℕ => q.Prime ∧ x1 < (q : ℝ)) := by
      intro q hq
      simp only [Q, Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
    have h1 : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ (Finset.range (Nat.floor x2 + 1)).filter (fun q : ℕ => q.Prime ∧ x1 < (q : ℝ)), (1 : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
    have h2 := RoughFifthThreeHelper.mertens_band x1 x2 hx1_gt15 hx1_le_x2
    have hlog_x2p1 : Real.log (x2 + 1) ≤ Real.log x2 + 1 := by
      have hx2_ge1 : (1 : ℝ) ≤ x2 := by linarith [show (1 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by norm_num]
      calc Real.log (x2 + 1)
          ≤ Real.log (2 * x2) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log x2 := Real.log_mul (by norm_num) hx2_pos.ne'
        _ ≤ 1 + Real.log x2 := by linarith [Real.log_two_lt_d9]
        _ = Real.log x2 + 1 := by ring
    have hlogx1_pos : 0 < Real.log x1 := by rw [hlog_x1]; linarith
    have hlogx2p1_ge : Real.log x1 ≤ Real.log (x2 + 1) := Real.log_le_log hx1_pos (by linarith)
    have hlog_diff : Real.log (Real.log (x2 + 1)) - Real.log (Real.log x1) ≤ (1005 / 10000000 : ℝ) := by
      rw [← Real.log_div (lt_of_lt_of_le hlogx1_pos hlogx2p1_ge).ne' hlogx1_pos.ne']
      have hratio : Real.log (x2 + 1) / Real.log x1 ≤ (10001005 / 10000000 : ℝ) := by
        rw [div_le_iff₀ hlogx1_pos]
        rw [hlog_x2] at hlog_x2p1; rw [hlog_x1]
        linarith
      calc Real.log (Real.log (x2 + 1) / Real.log x1)
          ≤ Real.log (x2 + 1) / Real.log x1 - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlogx1_pos hlogx2p1_ge) hlogx1_pos)
        _ ≤ (1005 / 10000000 : ℝ) := by linarith
    have herr1 : (6836e-9 : ℝ) / Real.log (x2 + 1) ≤ (1 / 10000000 : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hlogx1_pos hlogx2p1_ge)]
      have : (2000000 : ℝ) ≤ Real.log x1 := by rw [hlog_x1]; linarith
      linarith
    have herr2 : (2964e-9 : ℝ) / Real.log x1 ≤ (1 / 10000000 : ℝ) := by
      rw [div_le_iff₀ hlogx1_pos]
      have : (2000000 : ℝ) ≤ Real.log x1 := by rw [hlog_x1]; linarith
      linarith
    linarith
  have hR_sum : ∑ r ∈ R, (1 : ℝ) / (r : ℝ) ≤ (6932 / 10000 : ℝ) := by
    have hsubR : R ⊆ (Finset.range (Nat.floor x3 + 1)).filter (fun r : ℕ => r.Prime ∧ x1 < (r : ℝ)) := by
      intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
    have h1 : ∑ r ∈ R, (1 : ℝ) / (r : ℝ) ≤
        ∑ r ∈ (Finset.range (Nat.floor x3 + 1)).filter (fun r : ℕ => r.Prime ∧ x1 < (r : ℝ)), (1 : ℝ) / (r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubR (fun _ _ _ => by positivity)
    have h2 := RoughFifthThreeHelper.mertens_band x1 x3 hx1_gt15 (le_trans hx1_le_x2 hx2_le_x3)
    have hlog_x3p1 : Real.log (x3 + 1) ≤ Real.log x3 + 1 := by
      have hx3_ge1 : (1 : ℝ) ≤ x3 := by linarith [show (1 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by norm_num]
      calc Real.log (x3 + 1)
          ≤ Real.log (2 * x3) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log x3 := Real.log_mul (by norm_num) hx3_pos.ne'
        _ ≤ 1 + Real.log x3 := by linarith [Real.log_two_lt_d9]
        _ = Real.log x3 + 1 := by ring
    have hlogx1_pos : 0 < Real.log x1 := by rw [hlog_x1]; linarith
    have hlogx3p1_ge : Real.log x1 ≤ Real.log (x3 + 1) := Real.log_le_log hx1_pos (by linarith)
    have hlog_diff : Real.log (Real.log (x3 + 1)) - Real.log (Real.log x1) ≤ (69316 / 100000 : ℝ) := by
      rw [← Real.log_div (lt_of_lt_of_le hlogx1_pos hlogx3p1_ge).ne' hlogx1_pos.ne']
      have hratio : Real.log (x3 + 1) / Real.log x1 ≤ 2 * (1 + 1 / 1000000 : ℝ) := by
        rw [div_le_iff₀ hlogx1_pos]
        rw [hlog_x3] at hlog_x3p1; rw [hlog_x1]
        linarith
      calc Real.log (Real.log (x3 + 1) / Real.log x1)
          ≤ Real.log (2 * (1 + 1 / 1000000 : ℝ)) :=
            Real.log_le_log (div_pos (lt_of_lt_of_le hlogx1_pos hlogx3p1_ge) hlogx1_pos) hratio
        _ = Real.log 2 + Real.log (1 + 1 / 1000000 : ℝ) := Real.log_mul (by norm_num) (by norm_num)
        _ ≤ Real.log 2 + (1 / 1000000 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 1000000 by norm_num)]
        _ ≤ (69316 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
    have herr1 : (6836e-9 : ℝ) / Real.log (x3 + 1) ≤ (1 / 1000000 : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hlogx1_pos hlogx3p1_ge)]
      have : (2000000 : ℝ) ≤ Real.log x1 := by rw [hlog_x1]; linarith
      linarith
    have herr2 : (2964e-9 : ℝ) / Real.log x1 ≤ (1 / 1000000 : ℝ) := by
      rw [div_le_iff₀ hlogx1_pos]
      have : (2000000 : ℝ) ≤ Real.log x1 := by rw [hlog_x1]; linarith
      linarith
    linarith
  have hQ_nonneg : 0 ≤ ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hR_nonneg : 0 ≤ ∑ r ∈ R, (1 : ℝ) / (r : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc (Sbad.card : ℝ)
      ≤ ∑ q ∈ Q, ∑ r ∈ R, ((inner q r).card : ℝ) := hcard_le
    _ ≤ ∑ q ∈ Q, ∑ r ∈ R, ((1683 / 100 : ℝ) * H_N * (1 / (q : ℝ)) * (1 / (r : ℝ))) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => hinner_le q hq r hr
    _ = (1683 / 100 : ℝ) * H_N * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ R, (1 : ℝ) / (r : ℝ)) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (1683 / 100 : ℝ) * H_N * (101 / 1000000 : ℝ) * (6932 / 10000 : ℝ) := by
        have h1 : (1683 / 100 : ℝ) * H_N * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) ≤
            (1683 / 100 : ℝ) * H_N * (101 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ_sum (by positivity)
        exact mul_le_mul h1 hR_sum hR_nonneg (by positivity)
    _ = ((1683 / 100 : ℝ) * (101 / 1000000 : ℝ) * (6932 / 10000 : ℝ)) * H_N := by ring
    _ ≤ (12 / 10000 : ℝ) * H_N := by
        have hnum : (1683 / 100 : ℝ) * (101 / 1000000 : ℝ) * (6932 / 10000 : ℝ) ≤ (12 / 10000 : ℝ) := by norm_num
        exact mul_le_mul_of_nonneg_right hnum hH_nonneg

