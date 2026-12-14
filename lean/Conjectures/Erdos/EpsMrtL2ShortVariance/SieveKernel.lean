import Conjectures.Erdos.EpsMrtL2ShortVariance.LogPhase

namespace MrtShortVariance

open Complex Filter Finset OAI.JointDickman
open scoped Classical Topology

noncomputable section

private theorem profile_block_from_phase (N d t : ℝ) (U : ℕ) (v E : ℝ)
    (hd : 0 < d) (hdN : d ≤ N) (hU : 1 ≤ U) (hv : 1 ≤ v)
    (hlog : Real.log (U : ℝ) ≤ 13 * v) (l r : ℤ)
    (hl : (U : ℤ) < l) (hr : r ≤ 2 * (U : ℤ))
    (hp : ∀ a b : ℤ, (U : ℤ) < a → b ≤ 2 * (U : ℤ) →
      ‖∑ n ∈ Icc a b, (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤
        2 * (U : ℝ) * Real.exp (-E)) :
    ‖∑ n ∈ Icc l r, mellinSieveFunction N t (d * n)‖ ≤
      12 * Real.exp 13 * (N / d) * Real.exp (-E) := by
  have hv0 : 0 < v := by linarith
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hN0 := hd.trans_le hdN
  let δ := 1 / v
  let A := 2 * Real.exp 13 * Real.exp (-E)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 := (div_le_one hv0).mpr hv
  have hA : 0 ≤ A := by unfold A; positivity
  have he : (∑ n ∈ Icc l r, mellinSieveFunction N t (d * n)) =
      Complex.exp (((-Real.log d * t : ℝ) : ℂ) * I) *
        ∑ n ∈ Icc l r, mellinSieveFunction (N / d) t n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    apply mellinSieveFunction_dilate hN0 hd _ t
    have hcast : (U : ℝ) ≤ n := by exact_mod_cast hl.le.trans (mem_Icc.mp hn).1
    exact hU0.trans_le hcast
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hweight : (U : ℝ) ^ δ ≤ Real.exp 13 := by
    rw [Real.rpow_def_of_pos hU0]
    apply Real.exp_le_exp.mpr
    change Real.log (U : ℝ) * (1 / v) ≤ 13
    rw [mul_one_div]
    exact (div_le_iff₀ hv0).mpr hlog
  have hbound := mellin_profile_block_bound ((one_le_div hd).mpr hdN) hU1 hA hδ hδ1 t l r
    (by exact_mod_cast hl.le) (by exact_mod_cast hr) (by
      intro a b ha hb
      apply (hp a b (hl.trans_le ha) (hb.trans hr)).trans
      calc
        _ = 2 * ((U : ℝ) ^ δ * (U : ℝ) ^ (1 - δ)) * Real.exp (-E) := by
          rw [← Real.rpow_add hU0, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
        _ ≤ A * (U : ℝ) ^ (1 - δ) := by
          unfold A
          calc
            _ ≤ 2 * (Real.exp 13 * (U : ℝ) ^ (1 - δ)) * Real.exp (-E) := by gcongr
            _ = _ := by ring)
  apply hbound.trans
  unfold A
  have hh := Real.rpow_le_self_of_one_le ((one_le_div hd).mpr hdN) (by linarith : 1 - δ ≤ 1)
  calc
    _ ≤ 6 * (2 * Real.exp 13 * Real.exp (-E)) * (N / d) := by gcongr
    _ = _ := by ring

private theorem sieveKernel_high (q d : ℕ) (N t : ℝ)
    (hq : 16 ≤ q) (hd : 0 < d) (hdq : d ≤ q)
    (hNlo : (q : ℝ) ^ 10 ≤ N) (hNhi : N ≤ (q : ℝ) ^ 11) (ht : (q : ℝ) ^ 7 ≤ |t|)
    (E : ℝ)
    (hp : ∀ (U : ℕ), q ^ 9 ≤ U → (U : ℝ) ^ (1 / 2 : ℝ) ≤ |t| →
      ∀ l r : ℤ, (U : ℤ) < l → r ≤ 2 * (U : ℤ) →
        ‖∑ n ∈ Icc l r, (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤
          2 * (U : ℝ) * Real.exp (-E)) :
    ‖mellinSieveDiscreteKernel (q ^ 12) d N t - mellinSieveMainKernel N t / (d : ℂ)‖ ≤
      2 * (q : ℝ) ^ 9 + (Nat.log 2 (q ^ 3) + 1 : ℕ) *
        (12 * Real.exp 13 * N * Real.exp (-E)) := by
  let J := Nat.log 2 (q ^ 3) + 1
  let Z := q ^ 9
  let K := q ^ 12
  let v := Real.log (q : ℝ)
  have hq0 : 0 < q := by omega
  have hqR : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hqp : (0 : ℝ) < q := by linarith
  have hv : 1 ≤ v := by
    have hh := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ q by linarith [Real.exp_one_lt_three])
    simpa only [Real.log_exp] using hh
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN := (pow_pos hqp 10).trans_le hNlo
  have hdN : (d : ℝ) ≤ N := (show (d : ℝ) ≤ q by exact_mod_cast hdq).trans
    ((le_self_pow₀ hq1 (by norm_num : 10 ≠ 0)).trans hNlo)
  have hstep := mellin_integer_dyadic_scale q hq0
  have hK : K / d ≤ 2 ^ J * Z := (Nat.div_le_self _ _).trans hstep.1
  have hlo := mellin_integer_frequency_scale q hq ht
  have hlo' : (((2 ^ J * Z : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ |t| := by
    apply hlo.trans
    rw [abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have hblocks :
      ‖∑ n ∈ Ioc Z (K / d), mellinSieveFunction N t ((d : ℝ) * n)‖ ≤
        (J : ℝ) * (12 * Real.exp 13 * N * Real.exp (-E)) := by
    rw [sum_dyadic_blocks _ _ Z J (fun n hn =>
      ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hK⟩)]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range J, 12 * Real.exp 13 * N * Real.exp (-E) := by
        apply sum_le_sum
        intro j hj
        let U := 2 ^ j * Z
        have hZU : Z ≤ U := by
          simpa only [one_mul] using Nat.mul_le_mul_right Z (Nat.one_le_pow j 2 (by norm_num))
        have hU1 : 1 ≤ U := (Nat.one_le_pow 9 q (by omega)).trans hZU
        have hUU : U ≤ 2 ^ J * Z := Nat.mul_le_mul_right Z
          (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hj).le)
        have hf : ((Ioc Z (K / d)).filter (fun n => 2 ^ j * Z < n ∧ n ≤ 2 ^ (j + 1) * Z)) =
            Icc (U + 1) (min (K / d) (2 ^ (j + 1) * Z)) := by
          ext n
          simp only [mem_filter, mem_Ioc, mem_Icc, le_min_iff]
          change (Z < n ∧ n ≤ K / d) ∧ U < n ∧ _ ↔ _
          omega
        rw [hf]
        have hcast := sum_nat_Icc_int_cast (fun n : ℤ => mellinSieveFunction N t ((d : ℝ) * n))
          (U + 1) (min (K / d) (2 ^ (j + 1) * Z))
        simp only [Int.cast_natCast] at hcast
        rw [hcast]
        have hR : min (K / d) (2 ^ (j + 1) * Z) ≤ 2 * U := by
          simpa only [U, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
            (min_le_right (K / d) (2 ^ (j + 1) * Z))
        have hlog : Real.log (U : ℝ) ≤ 13 * v := by
          have hUp : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
          have hUq : (U : ℝ) ≤ 2 * (q : ℝ) ^ 12 := by exact_mod_cast hUU.trans hstep.2
          have hh := Real.log_le_log hUp hUq
          rw [Real.log_mul (by norm_num) (pow_ne_zero _ hqp.ne'), Real.log_pow] at hh
          norm_num only [Nat.cast_ofNat] at hh
          have htwo : Real.log 2 ≤ 1 := by
            have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          change 1 ≤ Real.log (q : ℝ) at hv
          change Real.log (U : ℝ) ≤ 13 * Real.log (q : ℝ)
          linarith
        have hUroot := (Real.rpow_le_rpow (Nat.cast_nonneg U)
          (show (U : ℝ) ≤ ((2 ^ J * Z : ℕ) : ℝ) by exact_mod_cast hUU)
          (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans hlo'
        apply (profile_block_from_phase N d t U v E hd0 hdN hU1 hv hlog _ _
          (by exact_mod_cast Nat.lt_succ_self U) (by exact_mod_cast hR) (hp U hZU hUroot)).trans
        gcongr
        exact div_le_self hN.le hd1
      _ = _ := by simp
  have hsplit : (∑ n ∈ Icc 1 (K / d), mellinSieveFunction N t ((d : ℝ) * n)) =
      (∑ n ∈ Icc 1 (min Z (K / d)), mellinSieveFunction N t ((d : ℝ) * n)) +
        ∑ n ∈ Ioc Z (K / d), mellinSieveFunction N t ((d : ℝ) * n) := by
    have hu : Icc 1 (K / d) = Icc 1 (min Z (K / d)) ∪ Ioc Z (K / d) := by
      ext n
      simp only [mem_Icc, mem_Ioc, mem_union, le_min_iff]
      omega
    rw [hu, sum_union]
    exact disjoint_left.mpr (fun n hn hn' =>
      (not_lt_of_ge ((le_min_iff.mp (mem_Icc.mp hn).2).1)) (mem_Ioc.mp hn').1)
  have hs := mellin_profile_small_sum hN hd0.le t (min Z (K / d)) Z (min_le_left _ _)
  have hs' : (d : ℝ) * (Z : ℝ) ^ 2 / N ≤ (q : ℝ) ^ 9 := by
    calc
      _ ≤ (q : ℝ) * ((q : ℝ) ^ 9) ^ 2 / (q : ℝ) ^ 10 := by unfold Z; push_cast; gcongr
      _ = _ := by field_simp
  have hm : ‖mellinSieveMainKernel N t / (d : ℂ)‖ ≤ (q : ℝ) ^ 9 := by
    have ht2 := pow_le_pow_left₀ (pow_nonneg hqp.le 7) ht 2
    rw [sq_abs, ← pow_mul] at ht2
    norm_num at ht2
    have hq3 : (4 : ℝ) ≤ (q : ℝ) ^ 3 :=
      (by norm_num : (4 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hqR 3)
    have hq14 : 4 * (q : ℝ) ^ 11 ≤ (q : ℝ) ^ 14 := by
      have hh := mul_le_mul_of_nonneg_right hq3 (pow_nonneg hqp.le 11)
      simpa only [← pow_add] using hh
    rw [norm_div, norm_mellinSieveMainKernel hN.le, Complex.norm_natCast, div_div,
      mul_comm (4 + t ^ 2)]
    calc
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by
        have hh := le_mul_of_one_le_left (show 0 ≤ 4 + t ^ 2 by positivity) hd1
        calc
          _ ≤ 4 * (q : ℝ) ^ 11 := by gcongr
          _ ≤ t ^ 2 := hq14.trans ht2
          _ ≤ _ := by linarith)
      _ ≤ _ := one_le_pow₀ hq1
  change ‖mellinSieveDiscreteKernel K d N t - _‖ ≤ _
  rw [mellinSieveDiscreteKernel_grid N t K d hd, hsplit]
  apply (norm_sub_le _ _).trans
  have hh := add_le_add ((norm_add_le _ _).trans (add_le_add (hs.trans hs') hblocks)) hm
  simpa only [J] using hh.trans_eq (by ring)

theorem wide_sieve_kernel :
    ∀ᶠ L : ℝ in atTop, ∀ (q d : ℕ) (N t : ℝ),
      16 ≤ q → 0 < d → d ≤ q →
      L ^ (9 / 10 : ℝ) / 20 ≤ Real.log (q : ℝ) → Real.log (q : ℝ) ≤ L →
      (q : ℝ) ^ 10 ≤ N → N ≤ (q : ℝ) ^ 11 → |t| ≤ Real.exp (2 * L) →
      ‖mellinSieveDiscreteKernel (q ^ 12) d N t - mellinSieveMainKernel N t / (d : ℂ)‖ ≤
        6 * (q : ℝ) ^ 9 + (Nat.log 2 (q ^ 3) + 1 : ℕ) *
          (12 * Real.exp 13 * N * Real.exp (-sieveExponent L (Real.log (q : ℝ)))) := by
  filter_upwards [wide_log_phase_bound] with L hw
  intro q d N t hq hd hdq hqlo hqhi hNlo hNhi ht
  have hqR : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hqlog : 1 ≤ Real.log (q : ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ q by linarith [Real.exp_one_lt_three])
    simpa only [Real.log_exp] using hh
  have hN := (pow_pos hq0 10).trans_le hNlo
  by_cases hlow : |t| ≤ (q : ℝ) ^ 7
  · exact (mellinSieve_integer_scale_low q d (by omega) hd hdq hNlo hNhi hlow).trans
      (le_add_of_nonneg_right (by positivity))
  apply (sieveKernel_high q d N t hq hd hdq hNlo hNhi (le_of_not_ge hlow) _ ?_).trans
    (by linarith [pow_nonneg hq0.le 9])
  intro U hU htU
  have hlog : Real.log (q : ℝ) ≤ Real.log (U : ℝ) := by
    apply Real.log_le_log hq0
    exact (le_self_pow₀ hq1 (by norm_num : 9 ≠ 0)).trans (by exact_mod_cast hU)
  exact hw (Real.log (q : ℝ)) U t hqlo hqhi hqlog hlog htU ht

end

end MrtShortVariance
