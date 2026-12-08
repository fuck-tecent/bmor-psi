import Mathlib
import Main
import Conjectures.Cuts.Task6868986e1a80d3206e249a8f

section VmprAPart1
theorem vmprA_dvd_iff {n d m : ℕ} : (d ∣ n ∧ m ∣ n / d) ↔ d * m ∣ n := by
  constructor
  · rintro ⟨h1, h2⟩
    exact (Nat.dvd_div_iff_mul_dvd h1).mp h2
  · intro h
    exact ⟨Dvd.dvd.trans (Dvd.intro m rfl) h, Nat.dvd_div_of_mul_dvd h⟩

theorem vmprA_mu_sum (k : ℕ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

theorem vmprA_part1 : ∀ (U V n : ℕ), 1 ≤ U → 1 ≤ V → 1 ≤ n → ArithmeticFunction.vonMangoldt n = (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) + Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ n)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) - Finset.sum (((Finset.Icc 1 U) ×ˢ (Finset.Icc 1 V)).filter (fun p => p.1 * p.2 ∣ n)) (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) - Finset.sum ((Finset.Icc (V + 1) n).filter (fun r => r ∣ n ∧ U < n / r)) (fun r => ArithmeticFunction.vonMangoldt r * Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ n / r)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))) := by
  intro U V n hU hV hn
  have hn0 : n ≠ 0 := by omega
  set f : ℕ → ℝ := fun k => Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ k))
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) with hf
  set g : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m * f (n / m) with hg
  have hfs : ∀ k, 1 ≤ k → k ≤ U → f k = if k = 1 then 1 else 0 := by
    intro k hk1 hkU
    have hset : (Finset.Icc 1 U).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos h (by omega)
        have hdk : d ≤ k := Nat.le_of_dvd (by omega) h
        exact ⟨⟨by omega, by omega⟩, h⟩
    simp only [hf, hset]
    have := vmprA_mu_sum k
    have hc : ((∑ d ∈ k.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
        ((if k = 1 then 1 else 0 : ℤ) : ℝ) := by rw [this]
    push_cast at hc
    rw [hc]
  -- T2
  have hA : Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ n))
      (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      = ∑ m ∈ n.divisors, g m := by
    calc Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ n))
          (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ))
        = ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n), ∑ m ∈ (n / d).divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt m := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
      _ = ∑ m ∈ n.divisors, ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n / m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt m := by
          refine Finset.sum_comm' (fun d m => ?_)
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, hdn⟩, hmd, _⟩
            have h := vmprA_dvd_iff.mp ⟨hdn, hmd⟩
            have h' : m * d ∣ n := by rwa [mul_comm]
            have h2 := vmprA_dvd_iff.mpr h'
            exact ⟨⟨hd, h2.2⟩, h2.1, hn0⟩
          · rintro ⟨⟨hd, hdm⟩, hmn, _⟩
            have h := vmprA_dvd_iff.mp ⟨hmn, hdm⟩
            have h' : d * m ∣ n := by rwa [mul_comm]
            have h2 := vmprA_dvd_iff.mpr h'
            refine ⟨⟨hd, h2.1⟩, h2.2, ?_⟩
            have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) h2.1) (by omega)
            omega
      _ = ∑ m ∈ n.divisors, g m := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          simp only [hg, hf, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun d _ => by ring)
  -- T3
  have hB : Finset.sum (((Finset.Icc 1 U) ×ˢ (Finset.Icc 1 V)).filter (fun p => p.1 * p.2 ∣ n))
      (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2)
      = ∑ m ∈ n.divisors.filter (fun m => m ≤ V), g m := by
    rw [Finset.sum_finset_product_right _ (n.divisors.filter (fun m => m ≤ V))
      (fun m => (Finset.Icc 1 U).filter (fun d => d ∣ n / m))]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hg, hf, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    · rintro ⟨d, m⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩⟩, hdm⟩
        have h' : m * d ∣ n := by rwa [mul_comm]
        have h2 := vmprA_dvd_iff.mpr h'
        exact ⟨⟨⟨h2.1, hn0⟩, hm2⟩, ⟨hd1, hd2⟩, h2.2⟩
      · rintro ⟨⟨⟨hmn, _⟩, hm2⟩, ⟨hd1, hd2⟩, hdm⟩
        have h := vmprA_dvd_iff.mp ⟨hmn, hdm⟩
        have hm1 : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
        refine ⟨⟨⟨hd1, hd2⟩, ⟨by omega, hm2⟩⟩, ?_⟩
        rwa [mul_comm]
  -- T4
  have hC : Finset.sum ((Finset.Icc (V + 1) n).filter (fun r => r ∣ n ∧ U < n / r))
      (fun r => ArithmeticFunction.vonMangoldt r * Finset.sum ((Finset.Icc 1 U).filter
        (fun d => d ∣ n / r)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)))
      = ∑ m ∈ (n.divisors.filter (fun m => ¬ m ≤ V)).filter (fun m => U < n / m), g m := by
    refine Finset.sum_congr ?_ (fun r _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, hr, hU'⟩
      exact ⟨⟨⟨hr, hn0⟩, by omega⟩, hU'⟩
    · rintro ⟨⟨⟨hr, _⟩, h1⟩, hU'⟩
      have : r ≤ n := Nat.le_of_dvd (by omega) hr
      exact ⟨⟨by omega, this⟩, hr, hU'⟩
  -- remaining
  have hD : ∑ m ∈ (n.divisors.filter (fun m => ¬ m ≤ V)).filter (fun m => ¬ U < n / m), g m
      = if n ≤ V then 0 else ArithmeticFunction.vonMangoldt n := by
    have hmem : ∀ m ∈ (n.divisors.filter (fun m => ¬ m ≤ V)).filter (fun m => ¬ U < n / m),
        m ∣ n ∧ V < m ∧ n / m ≤ U := by
      intro m hm
      simp only [Finset.mem_filter, Nat.mem_divisors] at hm
      exact ⟨hm.1.1.1, by omega, by omega⟩
    split_ifs with hnV
    · refine Finset.sum_eq_zero (fun m hm => ?_)
      obtain ⟨hmn, hVm, _⟩ := hmem m hm
      have : m ≤ n := Nat.le_of_dvd (by omega) hmn
      omega
    · have hnS : n ∈ (n.divisors.filter (fun m => ¬ m ≤ V)).filter (fun m => ¬ U < n / m) := by
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.div_self (show 0 < n by omega)]
        exact ⟨⟨⟨dvd_refl n, hn0⟩, hnV⟩, by omega⟩
      rw [Finset.sum_eq_single_of_mem n hnS]
      · simp only [hg]
        rw [Nat.div_self (by omega), hfs 1 le_rfl hU]
        simp
      · intro m hm hmne
        obtain ⟨hmn, hVm, hmU⟩ := hmem m hm
        have hm0 : 0 < m := by omega
        have hq1 : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmn) hm0
        simp only [hg]
        rw [hfs (n / m) hq1 hmU]
        have hne : n / m ≠ 1 := by
          intro h1
          apply hmne
          have := Nat.div_mul_cancel hmn
          rw [h1, one_mul] at this
          exact this
        simp [hne]
  have hsplit1 := Finset.sum_filter_add_sum_filter_not n.divisors (fun m => m ≤ V) g
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun m => ¬ m ≤ V))
    (fun m => U < n / m) g
  rw [hA, hB, hC]
  have key : ∑ m ∈ n.divisors, g m - ∑ m ∈ n.divisors.filter (fun m => m ≤ V), g m
      - ∑ m ∈ (n.divisors.filter (fun m => ¬ m ≤ V)).filter (fun m => U < n / m), g m
      = if n ≤ V then 0 else ArithmeticFunction.vonMangoldt n := by
    rw [← hD]; linarith
  split_ifs at key ⊢ with hnV <;> linarith

end VmprAPart1

section VmprAPart2

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337

theorem vmprA_part2_aux (l X1 X2 X3 X4 W : ℝ) (hl : 1 ≤ 2 * l) (p1 : 0 ≤ X1) (p2 : 0 ≤ X2)
    (p3 : 0 ≤ X3) (p4 : 0 ≤ X4) (hW : X3 + X1 + X4 + X2 ≤ W) :
    4 * X1 + 8 * X2 + 8 * (l * X2) + 2 * X3 + 4 * X4 + 4 * (l * X4) ≤ 25 * (l * W) := by
  have hl0 : 0 ≤ l := by linarith
  have h1 : X1 ≤ 2 * (l * X1) := by nlinarith
  have h2 : X2 ≤ 2 * (l * X2) := by nlinarith
  have h3 : X3 ≤ 2 * (l * X3) := by nlinarith
  have h4 : X4 ≤ 2 * (l * X4) := by nlinarith
  have hW' : l * X3 + l * X1 + l * X4 + l * X2 ≤ l * W := by
    calc l * X3 + l * X1 + l * X4 + l * X2 = l * (X3 + X1 + X4 + X2) := by ring
      _ ≤ l * W := mul_le_mul_of_nonneg_left hW hl0
  have q1 : 0 ≤ l * X1 := mul_nonneg hl0 p1
  have q2 : 0 ≤ l * X2 := mul_nonneg hl0 p2
  have q3 : 0 ≤ l * X3 := mul_nonneg hl0 p3
  have q4 : 0 ≤ l * X4 := mul_nonneg hl0 p4
  linarith

theorem vmprA_part2_envelope (M N q : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    M * ((2 * N / q + 1) * (2 * M + 4 * q * (1 + Real.log (2 * q)))) * N ≤
      (5 * (M * Real.sqrt N + M * N / Real.sqrt q + Real.sqrt (M * N * q) + Real.sqrt M * N) *
        Real.sqrt (Real.log (2 * q))) ^ 2 := by
  have hℓ2 : Real.log 2 ≤ Real.log (2 * q) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hℓ1 : (1 : ℝ) ≤ 2 * Real.log (2 * q) := by linarith
  have hℓ0 : 0 ≤ Real.log (2 * q) := by linarith
  have sN := Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
  have sM := Real.sq_sqrt (show (0:ℝ) ≤ M by positivity)
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ q by positivity)
  have sMNq := Real.sq_sqrt (show (0:ℝ) ≤ M * N * q by positivity)
  have hq0 : (0:ℝ) < q := by linarith
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have e1 : (M * Real.sqrt N) ^ 2 = M ^ 2 * N := by rw [mul_pow, sN]
  have e2 : (M * N / Real.sqrt q) ^ 2 = M ^ 2 * N ^ 2 / q := by rw [div_pow, sq]; ring
  have e4 : (Real.sqrt M * N) ^ 2 = M * N ^ 2 := by rw [mul_pow, sM]
  have t1 : 0 ≤ M * Real.sqrt N := by positivity
  have t2 : 0 ≤ M * N / Real.sqrt q := by positivity
  have t3 : 0 ≤ Real.sqrt (M * N * q) := Real.sqrt_nonneg _
  have t4 : 0 ≤ Real.sqrt M * N := by positivity
  have hsumsq : (M * Real.sqrt N) ^ 2 + (M * N / Real.sqrt q) ^ 2 + (Real.sqrt (M * N * q)) ^ 2
      + (Real.sqrt M * N) ^ 2 ≤
      (M * Real.sqrt N + M * N / Real.sqrt q + Real.sqrt (M * N * q) + Real.sqrt M * N) ^ 2 := by
    nlinarith [mul_nonneg t1 t2, mul_nonneg t1 t3, mul_nonneg t1 t4, mul_nonneg t2 t3,
      mul_nonneg t2 t4, mul_nonneg t3 t4]
  rw [e1, e2, sMNq, e4] at hsumsq
  have expand : M * ((2 * N / q + 1) * (2 * M + 4 * q * (1 + Real.log (2 * q)))) * N
      = 4 * (M ^ 2 * N ^ 2 / q) + 8 * (M * N ^ 2) + 8 * (Real.log (2 * q) * (M * N ^ 2))
        + 2 * (M ^ 2 * N) + 4 * (M * N * q) + 4 * (Real.log (2 * q) * (M * N * q)) := by
    field_simp; ring
  have hR : (5 * (M * Real.sqrt N + M * N / Real.sqrt q + Real.sqrt (M * N * q) + Real.sqrt M * N) *
        Real.sqrt (Real.log (2 * q))) ^ 2 = 25 * (Real.log (2 * q) *
        (M * Real.sqrt N + M * N / Real.sqrt q + Real.sqrt (M * N * q) + Real.sqrt M * N) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hℓ0]; ring
  rw [expand, hR]
  exact vmprA_part2_aux _ _ _ _ _ _ hℓ1 (by positivity) (by positivity) (by positivity) (by positivity) hsumsq

theorem vmprA_part2 : ∃ C_II : ℝ, 0 < C_II ∧ ∀ (q M N : ℕ) (a : ℤ) (α β : ℕ → ℂ), 1 ≤ q → 1 ≤ M → 1 ≤ N → Int.gcd a q = 1 → (∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → ‖Finset.sum (Finset.Icc 1 M) (fun m => Finset.sum (Finset.Icc 1 N) (fun n => α m * β n * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((m * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖ ≤ C_II * ((M : ℝ) * Real.sqrt (N : ℝ) + (M : ℝ) * (N : ℝ) / Real.sqrt (q : ℝ) + Real.sqrt ((M : ℝ) * (N : ℝ) * (q : ℝ)) + Real.sqrt (M : ℝ) * (N : ℝ)) * Real.sqrt (Real.log (2 * (q : ℝ))) := by
  refine ⟨5, by norm_num, ?_⟩
  intro q M N a α β hq hM hN hgcd hα hβ
  have hcop : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have happrox : |(a : ℝ) / q - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [sub_self, abs_zero]; positivity
  have key := VaughanBilinear.near_rational_hyperbolic_bilinear_sq_le ((a : ℝ) / q) a q hq hcop
    happrox (M * N) 1 M 1 N (Finset.Icc 1 N)
    (by intro n hn; simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega)
    (by intro n hn; simp only [Finset.mem_Icc] at hn; omega) α β
  have hsum : Finset.sum (Finset.Icc 1 M) (fun m => Finset.sum (Finset.Icc 1 N) (fun n => α m * β n * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((m * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))
      = ∑ m ∈ Finset.Icc 1 M, α m * ∑ n ∈ Finset.Icc 1 N,
          β n * HyperbolaCorrelation.column ((a : ℝ) / q) (M * N) n m := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [Finset.mem_Icc] at hm hn
    have hmn : m * n ≤ M * N := Nat.mul_le_mul hm.2 hn.2
    simp only [HyperbolaCorrelation.column, hmn, ite_true, HyperbolaCorrelation.phase]
    rw [mul_assoc]
    congr 4
    push_cast
    ring
  have hA : ∑ m ∈ Finset.Icc 1 M, ‖α m‖ ^ 2 ≤ (M : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, ‖α m‖ ^ 2 ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) :=
          Finset.sum_le_sum (fun m hm => by
            have h1 := hα m hm
            have h0 := norm_nonneg (α m)
            nlinarith)
      _ = M := by simp
  have hB : ∑ n ∈ Finset.Icc 1 N, ‖β n‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, ‖β n‖ ^ 2 ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
          Finset.sum_le_sum (fun n hn => by
            have h1 := hβ n hn
            have h0 := norm_nonneg (β n)
            nlinarith)
      _ = N := by simp
  rw [hsum]
  have hMsub : ((M + 1 - 1 : ℕ) : ℝ) = M := by simp
  rw [hMsub] at key
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ0 : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ (2 * (N : ℝ) / q + 1) * (2 * (M : ℝ) + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) := by
    have : 0 ≤ 1 + Real.log (2 * (q : ℝ)) := by linarith
    positivity
  have hS2 := key.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA hK0) hB
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hfinal := hS2.trans (vmprA_part2_envelope (M : ℝ) (N : ℝ) (q : ℝ) hMR hNR hqR)
  have hR0 : 0 ≤ 5 * ((M : ℝ) * Real.sqrt (N : ℝ) + (M : ℝ) * (N : ℝ) / Real.sqrt (q : ℝ) + Real.sqrt ((M : ℝ) * (N : ℝ) * (q : ℝ)) + Real.sqrt (M : ℝ) * (N : ℝ)) * Real.sqrt (Real.log (2 * (q : ℝ))) := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 (by norm_num : (2:ℕ) ≠ 0)).mp hfinal

end VmprAPart2

section VmprAPart3
open GoldbachTwistedMellin

theorem vmprA_grh : Goldbach.GRH := fun q _ χ s h1 h2 h3 => LFunction_eq_zero_re q χ s h1 h2 h3

theorem vmprA_exc_empty {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℝ) :
    exceptionalZeros χ B = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hr, _, hz⟩ := (mem_exceptionalZeros χ B z).mp hz
  have hline := Goldbach.regularizedL_zero_line χ vmprA_grh (by linarith) hz
  linarith

theorem vmprA_deep : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0:ℝ) 1,
      t ∉ DeepThreeQuarters.wideArcs n → ∀ (a q : ℕ) [NeZero q], a ≤ q → a.Coprime q →
      (q:ℝ) ≤ Real.sqrt n → |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt n) →
      ‖DeepThreeQuarters.weightedSum n DeepThreeQuarters.primeWeight t‖ ≤ (n:ℝ)^(3/4+η) := by
  intro η hη
  obtain ⟨N, hN⟩ := deep_canonical_three_quarters η hη
  refine ⟨N, fun n hn t ht hw a q _ haq hcop hq hβ => ?_⟩
  have h := hN n hn t ht hw a q haq hcop hq hβ
  simpa [canonicalCorrection, fixedZeroTerm, vmprA_exc_empty] using h

theorem vmprA_exp_shift (k : ℕ) (α : ℝ) (m : ℤ) :
    Complex.exp (((2 * Real.pi * ((k:ℝ) * (α - m)) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * ((k:ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
  have h : (((2 * Real.pi * ((k:ℝ) * (α - m)) : ℝ) : ℂ) * Complex.I)
      = (((2 * Real.pi * ((k:ℝ) * α) : ℝ) : ℂ) * Complex.I)
        + ((-((k:ℤ) * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem vmprA_upow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (r : ℝ) (hr : r = (k : ℝ) / 48) :
    x ^ r = (x ^ ((1:ℝ)/48)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hr]
  congr 1
  ring

theorem vmprA_log_eventual : ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 2 ≤ x →
    1 + 256 * ((Nat.log 2 (x+2) : ℕ) : ℝ) ^ 2 < ((x:ℝ) ^ ((1:ℝ)/48)) ^ 4 := by
  refine ⟨3100 ^ 48, fun x hX hx => ?_⟩
  have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  set u := (x:ℝ) ^ ((1:ℝ)/48) with hu_def
  have hu0 : 0 ≤ u := Real.rpow_nonneg hx0.le _
  have hu48 : u ^ 48 = (x:ℝ) := by
    rw [hu_def, ← vmprA_upow hx0.le 48 1 (by norm_num), Real.rpow_one]
  have hu : (3100:ℝ) ≤ u := by
    have h1 : ((3100:ℝ)) ^ 48 ≤ u ^ 48 := by
      rw [hu48]
      exact_mod_cast hX
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0 (by norm_num)).mp h1
  have hL0 : (0:ℝ) ≤ ((Nat.log 2 (x+2) : ℕ) : ℝ) := by positivity
  have hL : ((Nat.log 2 (x+2) : ℕ) : ℝ) ≤ 192 * u := by
    have h2L : 2 ^ Nat.log 2 (x+2) ≤ x + 2 := Nat.pow_log_le_self 2 (by omega)
    have h2R : ((2:ℝ)) ^ (Nat.log 2 (x+2)) ≤ (x:ℝ) + 2 := by exact_mod_cast h2L
    have hlog : ((Nat.log 2 (x+2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((x:ℝ) + 2) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2R
    have hxx : (x:ℝ) + 2 ≤ (x:ℝ) ^ 2 := by nlinarith
    have hlog2 : Real.log ((x:ℝ) + 2) ≤ 2 * Real.log x := by
      calc Real.log ((x:ℝ) + 2) ≤ Real.log ((x:ℝ) ^ 2) := Real.log_le_log (by positivity) hxx
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlogx : Real.log x = 48 * Real.log u := by
      rw [← hu48, Real.log_pow]; norm_num
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hl2 : (1/2:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith
  have hL2 : ((Nat.log 2 (x+2) : ℕ) : ℝ) ^ 2 ≤ (192 * u) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hu2 : (9610000:ℝ) ≤ u ^ 2 := by nlinarith
  nlinarith

theorem vmprA_not_wide (x q a₀ : ℕ) (t : ℝ) (hx : 2 ≤ x) (hq : 1 ≤ q)
    (hqx : (q:ℝ) ≤ Real.sqrt x) (hcop : a₀.Coprime q)
    (hβ : |t - (a₀:ℝ)/q| ≤ 1/((q:ℝ) * Real.sqrt x))
    (hH : 1 + 256 * ((Nat.log 2 (x+2) : ℕ) : ℝ) ^ 2 < ((x:ℝ) ^ ((1:ℝ)/48)) ^ 4)
    (hB : (x:ℝ) ^ ((5:ℝ)/12) < max (q:ℝ) ((q:ℝ) * x * |t - (a₀:ℝ)/q|)) :
    t ∉ DeepThreeQuarters.wideArcs x := by
  intro hw
  obtain ⟨q2, a2, hq2, hq2c, ha2, hc2, hd2⟩ := hw
  have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  set u := (x:ℝ) ^ ((1:ℝ)/48) with hu_def
  set L : ℝ := ((Nat.log 2 (x+2) : ℕ) : ℝ) with hL_def
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
  have hx48 : (x:ℝ) = u ^ 48 := by
    rw [hu_def, ← vmprA_upow hx0.le 48 1 (by norm_num), Real.rpow_one]
  have hsq : Real.sqrt x = u ^ 24 := by
    rw [Real.sqrt_eq_rpow, hu_def, vmprA_upow hx0.le 24 _ (by norm_num)]
  have h13 : (x:ℝ) ^ ((1:ℝ)/3) = u ^ 16 := by
    rw [hu_def, vmprA_upow hx0.le 16 _ (by norm_num)]
  have h512 : (x:ℝ) ^ ((5:ℝ)/12) = u ^ 20 := by
    rw [hu_def, vmprA_upow hx0.le 20 _ (by norm_num)]
  have hcut : ((DeepThreeQuarters.cutoff x : ℕ) : ℝ) ≤ u ^ 16 := by
    rw [← h13]
    exact Nat.floor_le (by positivity)
  have hwid : ((DeepThreeQuarters.width x : ℕ) : ℝ) ≤ 256 * u ^ 16 * L ^ 2 := by
    have : ((DeepThreeQuarters.width x : ℕ) : ℝ)
        = 256 * ((DeepThreeQuarters.cutoff x : ℕ) : ℝ) * L ^ 2 := by
      simp only [DeepThreeQuarters.width, hL_def]; push_cast; ring
    rw [this]
    have : 0 ≤ L ^ 2 := sq_nonneg _
    nlinarith
  have hL0 : 0 ≤ L := by positivity
  have hu4 : u ^ 4 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq2R : (1:ℝ) ≤ q2 := by exact_mod_cast hq2
  have hq2le : (q2:ℝ) ≤ u ^ 16 := (by exact_mod_cast hq2c : (q2:ℝ) ≤ (DeepThreeQuarters.cutoff x : ℕ)).trans hcut
  rw [h512] at hB
  rw [hsq] at hβ hqx
  rw [hx48] at hd2 hB
  by_cases heq : a₀ * q2 = a2 * q
  · have hdvd : q ∣ q2 := by
      have h1 : q ∣ q2 * a₀ := ⟨a2, by rw [mul_comm q2, heq, mul_comm]⟩
      exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right h1
    have hqle : q ≤ q2 := Nat.le_of_dvd (by omega) hdvd
    have hqleR : (q:ℝ) ≤ q2 := by exact_mod_cast hqle
    have hfrac : (a₀:ℝ)/q = (a2:ℝ)/q2 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast heq
    rw [hfrac] at hB
    have h1 : (q:ℝ) * u ^ 48 * |t - (a2:ℝ)/q2| ≤ 256 * u ^ 16 * L ^ 2 := by
      have hq2pos : (0:ℝ) < q2 := by linarith
      have e : (q:ℝ) * u ^ 48 * ((DeepThreeQuarters.width x : ℕ) / ((q2:ℝ) * u ^ 48))
          = (q / q2) * (DeepThreeQuarters.width x : ℕ) := by
        field_simp
      have hqq : (q:ℝ) / q2 ≤ 1 := (div_le_one hq2pos).mpr hqleR
      calc (q:ℝ) * u ^ 48 * |t - (a2:ℝ)/q2|
          ≤ (q:ℝ) * u ^ 48 * ((DeepThreeQuarters.width x : ℕ) / ((q2:ℝ) * u ^ 48)) :=
            mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = (q / q2) * (DeepThreeQuarters.width x : ℕ) := e
        _ ≤ 1 * (DeepThreeQuarters.width x : ℕ) :=
            mul_le_mul_of_nonneg_right hqq (by positivity)
        _ ≤ 256 * u ^ 16 * L ^ 2 := by rw [one_mul]; exact hwid
    have h2 : 256 * u ^ 16 * L ^ 2 ≤ u ^ 20 := by
      have : 256 * L ^ 2 ≤ u ^ 4 := by linarith
      have hu16 : 0 ≤ u ^ 16 := by positivity
      calc 256 * u ^ 16 * L ^ 2 = u ^ 16 * (256 * L ^ 2) := by ring
        _ ≤ u ^ 16 * u ^ 4 := mul_le_mul_of_nonneg_left this hu16
        _ = u ^ 20 := by ring
    have h3 : (q:ℝ) ≤ u ^ 20 := by
      have : u ^ 16 ≤ u ^ 20 := pow_le_pow_right₀ hu1 (by norm_num)
      linarith
    have := max_le h3 (h1.trans h2)
    linarith
  · have hz : ((a₀:ℤ) * q2 - a2 * q) ≠ 0 := by
      intro h
      apply heq
      have : (a₀:ℤ) * q2 = a2 * q := by linarith
      exact_mod_cast this
    have hge : (1:ℝ) ≤ |(a₀:ℝ) * q2 - a2 * q| := by
      have h1 := Int.one_le_abs hz
      have h2 : (1:ℝ) ≤ |(((a₀:ℤ) * q2 - a2 * q : ℤ) : ℝ)| := by exact_mod_cast h1
      push_cast at h2
      exact h2
    have hq0 : (0:ℝ) < q := by linarith
    have hq20 : (0:ℝ) < q2 := by linarith
    have hid : (a₀:ℝ) * q2 - a2 * q = q * q2 * ((t - (a2:ℝ)/q2) - (t - (a₀:ℝ)/q)) := by
      field_simp; ring
    have hb1 : (q:ℝ) * q2 * |t - (a2:ℝ)/q2| ≤ q * (256 * u ^ 16 * L ^ 2) / u ^ 48 := by
      have e : (q:ℝ) * q2 * ((DeepThreeQuarters.width x : ℕ) / ((q2:ℝ) * u ^ 48))
          = q * (DeepThreeQuarters.width x : ℕ) / u ^ 48 := by
        field_simp
      calc (q:ℝ) * q2 * |t - (a2:ℝ)/q2|
          ≤ (q:ℝ) * q2 * ((DeepThreeQuarters.width x : ℕ) / ((q2:ℝ) * u ^ 48)) :=
            mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = q * (DeepThreeQuarters.width x : ℕ) / u ^ 48 := e
        _ ≤ q * (256 * u ^ 16 * L ^ 2) / u ^ 48 := by
            gcongr
    have hb2 : (q:ℝ) * q2 * |t - (a₀:ℝ)/q| ≤ q2 / u ^ 24 := by
      have e : (q:ℝ) * q2 * (1 / ((q:ℝ) * u ^ 24)) = q2 / u ^ 24 := by
        field_simp
      calc (q:ℝ) * q2 * |t - (a₀:ℝ)/q| ≤ (q:ℝ) * q2 * (1 / ((q:ℝ) * u ^ 24)) :=
            mul_le_mul_of_nonneg_left hβ (by positivity)
        _ = q2 / u ^ 24 := e
    have htri : |(a₀:ℝ) * q2 - a2 * q| ≤ q * q2 * |t - (a2:ℝ)/q2| + q * q2 * |t - (a₀:ℝ)/q| := by
      rw [hid, abs_mul, abs_of_pos (by positivity : (0:ℝ) < q * q2), ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    have hsum : (1:ℝ) ≤ q * (256 * u ^ 16 * L ^ 2) / u ^ 48 + q2 / u ^ 24 := by linarith
    -- q ≤ u^24, q2 ≤ u^16
    have hA : (q:ℝ) * (256 * u ^ 16 * L ^ 2) / u ^ 48 ≤ 256 * L ^ 2 / u ^ 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 256 * u ^ 16 * L ^ 2 := by positivity
      have h' : (q:ℝ) * (256 * u ^ 16 * L ^ 2) ≤ u ^ 24 * (256 * u ^ 16 * L ^ 2) :=
        mul_le_mul_of_nonneg_right hqx this
      calc (q:ℝ) * (256 * u ^ 16 * L ^ 2) * u ^ 8 ≤ u ^ 24 * (256 * u ^ 16 * L ^ 2) * u ^ 8 :=
            mul_le_mul_of_nonneg_right h' (by positivity)
        _ = 256 * L ^ 2 * u ^ 48 := by ring
    have hB2 : (q2:ℝ) / u ^ 24 ≤ 1 / u ^ 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (q2:ℝ) * u ^ 8 ≤ u ^ 16 * u ^ 8 := mul_le_mul_of_nonneg_right hq2le (by positivity)
        _ = 1 * u ^ 24 := by ring
    have hfin : (1:ℝ) ≤ (256 * L ^ 2 + 1) / u ^ 8 := by
      rw [add_div]; linarith
    rw [le_div_iff₀ (by positivity)] at hfin
    linarith

theorem vmprA_Icc_eq (x : ℕ) (f : ℕ → ℂ) (h0 : f 0 = 0) :
    Finset.sum (Finset.Icc 1 x) f = ∑ k ∈ Finset.range (x + 1), f k := by
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Icc] at hk'
    have : k = 0 := by omega
    rw [this, h0]

theorem vmprA_term_norm (c r : ℝ) :
    ‖(c : ℂ) * Complex.exp ((r : ℂ) * Complex.I)‖ = |c| := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem vmprA_psi_theta (x : ℕ) :
    ∑ k ∈ Finset.range (x + 1), (ArithmeticFunction.vonMangoldt k - DeepThreeQuarters.primeWeight k)
      = Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  symm
  have hsub : Finset.Ioc 0 x ⊆ Finset.range (x + 1) := by
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    simp only [Finset.mem_range]
    omega
  refine (Finset.sum_subset hsub ?_).trans ?_
  · intro k hk hk'
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Ioc] at hk'
    have : k = 0 := by omega
    subst this
    simp
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold DeepThreeQuarters.primeWeight
    by_cases hp : k.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]

theorem vmprA_part3 : ∀ ε : ℝ, 0 < ε → ∃ C_MPR : ℝ, 0 < C_MPR ∧ ∀ (x q : ℕ) (a : ℤ) (α : ℝ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.sqrt (x : ℝ) → Int.gcd a q = 1 → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) → let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |α - (a : ℝ) / (q : ℝ)|); ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ C_MPR * (x : ℝ) ^ ε * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)) := by
  intro ε hε
  obtain ⟨X1, hX1⟩ := Conjectures.Cuts.Task6868986e1a80d3206e249a8f ε hε
  obtain ⟨X2, hX2⟩ := vmprA_deep ε hε
  obtain ⟨X3, hX3⟩ := vmprA_log_eventual
  refine ⟨10 + ((X1 + X2 + X3 : ℕ) : ℝ) ^ 2, by positivity, ?_⟩
  intro x q a α hx hq hqx hgcd hβ B
  set X0 : ℕ := X1 + X2 + X3 with hX0
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hxe : 1 ≤ (x:ℝ) ^ ε := Real.one_le_rpow hx1 hε.le
  have hx19 : 1 ≤ (x:ℝ) ^ ((19:ℝ)/24) := Real.one_le_rpow hx1 (by norm_num)
  have hB0 : 0 ≤ (x:ℝ) / Real.sqrt B := by positivity
  set R := (x:ℝ) ^ ε * ((x:ℝ) / Real.sqrt B + (x:ℝ) ^ ((19:ℝ)/24)) with hR
  have hR1 : 1 ≤ R := by
    have : 1 ≤ (x:ℝ) / Real.sqrt B + (x:ℝ) ^ ((19:ℝ)/24) := by linarith
    nlinarith
  have hR19 : (x:ℝ) ^ ε * (x:ℝ) ^ ((19:ℝ)/24) ≤ R := by
    rw [hR]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRB : (x:ℝ) ^ ε * ((x:ℝ) / Real.sqrt B) ≤ R := by
    rw [hR]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlogx : Real.log x ≤ 4 * (x:ℝ) ^ ((19:ℝ)/24) := by
    have h1 := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1/4 by norm_num)
    have h2 : (x:ℝ) ^ ((1:ℝ)/4) ≤ (x:ℝ) ^ ((19:ℝ)/24) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h3 : (x:ℝ) ^ ((1:ℝ)/4) / (1/4) = 4 * (x:ℝ) ^ ((1:ℝ)/4) := by ring
    linarith
  have hfinal : ∀ K : ℝ, K ≤ 10 + ((X1 + X2 + X3 : ℕ) : ℝ) ^ 2 →
      ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ K * R →
      ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ (10 + ((X1 + X2 + X3 : ℕ) : ℝ) ^ 2) * (x : ℝ) ^ ε * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)) := by
    intro K hK hS
    rw [mul_assoc]
    exact hS.trans (mul_le_mul_of_nonneg_right hK (by linarith))
  have hSrange : Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))
      = ∑ k ∈ Finset.range (x + 1), ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I) :=
    vmprA_Icc_eq x _ (by simp)
  by_cases hsmall : x < X0
  · -- trivial bound
    apply hfinal (((X1 + X2 + X3 : ℕ) : ℝ) ^ 2) (by linarith)
    have hb : ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ ∑ n ∈ Finset.Icc 1 x, (x:ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
      rw [vmprA_term_norm, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simp only [Finset.mem_Icc] at hn
      have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
      have h2 : Real.log n ≤ (n:ℝ) := Real.log_le_self (by positivity)
      have h3 : (n:ℝ) ≤ x := by exact_mod_cast hn.2
      linarith
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hb
    have hxX : (x:ℝ) ≤ ((X1 + X2 + X3 : ℕ) : ℝ) := by
      have : x ≤ X1 + X2 + X3 := by omega
      exact_mod_cast this
    have hcast : ((x + 1 - 1 : ℕ) : ℝ) = x := by simp
    rw [hcast] at hb
    have hX0R : 0 ≤ ((X1 + X2 + X3 : ℕ) : ℝ) := by positivity
    have : (x:ℝ) * x ≤ ((X1 + X2 + X3 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hXR : ((X1 + X2 + X3 : ℕ) : ℝ) ^ 2 * 1 ≤ ((X1 + X2 + X3 : ℕ) : ℝ) ^ 2 * R :=
      mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
    linarith
  push Not at hsmall
  have hxX1 : X1 ≤ x := by omega
  have hxX2 : X2 ≤ x := by omega
  have hxX3 : X3 ≤ x := by omega
  by_cases hBlow : B ≤ (x:ℝ) ^ ((5:ℝ)/12)
  · apply hfinal 5 (by have := sq_nonneg (((X1 + X2 + X3 : ℕ) : ℝ)); linarith)
    have hq0 : 0 < q := by omega
    have hq2 : q ^ 2 ≤ x := by
      have h1 : (q:ℝ) ^ 2 ≤ x := by
        have := (Real.le_sqrt (by positivity) hx0.le).mp hqx
        exact this
      exact_mod_cast h1
    have hcop : a.natAbs.Coprime q := hgcd
    have hT := hX1 x q hxX1 hx a α hq0 hq2 hcop hβ hBlow
    have hsum : ∑ k ∈ Finset.range x, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Complex.exp ((((2:ℝ) * Real.pi * (k:ℝ) * α : ℝ) : ℂ) * Complex.I)
        = ∑ k ∈ Finset.range x, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc (2 * Real.pi)]
    rw [hsum] at hT
    rw [hSrange, Finset.sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    rw [vmprA_term_norm, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hlx : ArithmeticFunction.vonMangoldt x ≤ 4 * (x:ℝ) ^ ((19:ℝ)/24) :=
      ArithmeticFunction.vonMangoldt_le_log.trans hlogx
    have hT' : (x:ℝ) ^ ε * x / Real.sqrt B = (x:ℝ) ^ ε * ((x:ℝ) / Real.sqrt B) := by ring
    have hT2 := hT.trans (le_of_eq hT')
    have h19e : 1 * (x:ℝ) ^ ((19:ℝ)/24) ≤ (x:ℝ) ^ ε * (x:ℝ) ^ ((19:ℝ)/24) :=
      mul_le_mul_of_nonneg_right hxe (by positivity)
    linarith
  · push Not at hBlow
    apply hfinal 9 (by have := sq_nonneg (((X1 + X2 + X3 : ℕ) : ℝ)); linarith)
    have hq0 : 0 < q := by omega
    have : NeZero q := ⟨by omega⟩
    have hqR : (0:ℝ) < q := by exact_mod_cast hq0
    set t := Int.fract α with ht_def
    have ht : t = α - ⌊α⌋ := (Int.self_sub_floor α).symm
    have ht0 : 0 ≤ t := Int.fract_nonneg α
    have ht1 : t < 1 := Int.fract_lt_one α
    set a' : ℤ := a - ⌊α⌋ * q with ha'
    have hsx : 1 < Real.sqrt x := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (2:ℝ) ≤ x := by exact_mod_cast hx
      linarith
    have hqβ : |(q:ℝ) * (α - a / q)| < 1 := by
      rw [abs_mul, abs_of_pos hqR]
      calc (q:ℝ) * |α - a / q| ≤ q * (1 / (q * Real.sqrt x)) :=
            mul_le_mul_of_nonneg_left hβ hqR.le
        _ = 1 / Real.sqrt x := by field_simp
        _ < 1 := by rw [div_lt_one (by linarith)]; exact hsx
    have ha'R : (a':ℝ) = q * t - q * (α - a / q) := by
      rw [ha', ht]; push_cast; field_simp; ring
    have hlo : ((-1:ℤ):ℝ) < (a':ℝ) := by
      rw [ha'R]; push_cast
      have := (abs_lt.mp hqβ).2
      nlinarith
    have hhi : (a':ℝ) < ((q + 1 : ℤ):ℝ) := by
      rw [ha'R]; push_cast
      have := (abs_lt.mp hqβ).1
      nlinarith
    have hlo' : (-1:ℤ) < a' := by exact_mod_cast hlo
    have hhi' : a' < (q + 1 : ℤ) := by exact_mod_cast hhi
    obtain ⟨a₀, ha₀⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a' by omega)
    have ha₀q : a₀ ≤ q := by omega
    have hcop₀ : a₀.Coprime q := by
      have h1 : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      have h2 : IsCoprime (a + (q:ℤ) * (-⌊α⌋)) q := h1.add_mul_left_left (-⌊α⌋)
      have h3 : a + (q:ℤ) * (-⌊α⌋) = (a₀:ℤ) := by rw [← ha₀, ha']; ring
      rw [h3] at h2
      exact Nat.isCoprime_iff_coprime.mp h2
    have ha₀R : (a₀:ℝ) = (a':ℝ) := by rw [ha₀]; push_cast; rfl
    have hshift : t - (a₀:ℝ) / q = α - a / q := by
      rw [ha₀R, ha'R]; field_simp; ring
    have htI : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht0, ht1.le⟩
    have hβt : |t - (a₀:ℝ) / q| ≤ 1 / ((q:ℝ) * Real.sqrt x) := by rw [hshift]; exact hβ
    have hBt : (x:ℝ) ^ ((5:ℝ)/12) < max (q:ℝ) ((q:ℝ) * x * |t - (a₀:ℝ)/q|) := by
      rw [hshift]; exact hBlow
    have hnw := vmprA_not_wide x q a₀ t hx hq hqx hcop₀ hβt (hX3 x hxX3 hx) hBt
    have hdeep := hX2 x hxX2 t htI hnw a₀ q ha₀q hcop₀ hqx hβt
    -- compare sums
    have hW : DeepThreeQuarters.weightedSum x DeepThreeQuarters.primeWeight t
        = ∑ k ∈ Finset.range (x + 1), ((DeepThreeQuarters.primeWeight k : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
      unfold DeepThreeQuarters.weightedSum
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [ht, vmprA_exp_shift]
    have hdiff : Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))
        = DeepThreeQuarters.weightedSum x DeepThreeQuarters.primeWeight t
          + ∑ k ∈ Finset.range (x + 1), (((ArithmeticFunction.vonMangoldt k - DeepThreeQuarters.primeWeight k : ℝ)) : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
      rw [hSrange, hW, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      push_cast; ring
    have hpw : ∀ k, DeepThreeQuarters.primeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
      intro k
      unfold DeepThreeQuarters.primeWeight
      by_cases hp : k.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [hp, ArithmeticFunction.vonMangoldt_nonneg]
    have hE : ‖∑ k ∈ Finset.range (x + 1), (((ArithmeticFunction.vonMangoldt k - DeepThreeQuarters.primeWeight k : ℝ)) : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I)‖
        ≤ 8 * (x:ℝ) ^ ((19:ℝ)/24) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ k ∈ Finset.range (x + 1), ‖(((ArithmeticFunction.vonMangoldt k - DeepThreeQuarters.primeWeight k : ℝ)) : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I)‖
          = Chebyshev.psi x - Chebyshev.theta x := by
        rw [← vmprA_psi_theta]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [vmprA_term_norm, abs_of_nonneg (by linarith [hpw k])]
      rw [h1]
      have h2 := Chebyshev.psi_sub_theta_le hx1
      have h3 : Real.sqrt x * Real.log x ≤ 4 * (x:ℝ) ^ ((19:ℝ)/24) := by
        have hl := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1/4 by norm_num)
        have hs : Real.sqrt x = (x:ℝ) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow _
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hmul : Real.sqrt x * Real.log x ≤ (x:ℝ) ^ ((1:ℝ)/2) * (4 * (x:ℝ) ^ ((1:ℝ)/4)) := by
          rw [hs]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        have he : (x:ℝ) ^ ((1:ℝ)/2) * (4 * (x:ℝ) ^ ((1:ℝ)/4)) = 4 * (x:ℝ) ^ ((3:ℝ)/4) := by
          rw [mul_left_comm, ← Real.rpow_add hx0]; norm_num
        have h34 : (x:ℝ) ^ ((3:ℝ)/4) ≤ (x:ℝ) ^ ((19:ℝ)/24) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith
      linarith
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have hD : (x:ℝ) ^ (3/4 + ε) ≤ (x:ℝ) ^ ε * (x:ℝ) ^ ((19:ℝ)/24) := by
      rw [Real.rpow_add hx0, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h19e : 1 * (x:ℝ) ^ ((19:ℝ)/24) ≤ (x:ℝ) ^ ε * (x:ℝ) ^ ((19:ℝ)/24) :=
      mul_le_mul_of_nonneg_right hxe (by positivity)
    linarith

end VmprAPart3

theorem Conjectures.Goldbach.PostgrhVaughanMaynardPandeyRadziwillType2 : (by
  classical
  exact (∀ (U V n : ℕ), 1 ≤ U → 1 ≤ V → 1 ≤ n → ArithmeticFunction.vonMangoldt n = (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) + Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ n)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) - Finset.sum (((Finset.Icc 1 U) ×ˢ (Finset.Icc 1 V)).filter (fun p => p.1 * p.2 ∣ n)) (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) - Finset.sum ((Finset.Icc (V + 1) n).filter (fun r => r ∣ n ∧ U < n / r)) (fun r => ArithmeticFunction.vonMangoldt r * Finset.sum ((Finset.Icc 1 U).filter (fun d => d ∣ n / r)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)))) ∧ (∃ C_II : ℝ, 0 < C_II ∧ ∀ (q M N : ℕ) (a : ℤ) (α β : ℕ → ℂ), 1 ≤ q → 1 ≤ M → 1 ≤ N → Int.gcd a q = 1 → (∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → ‖Finset.sum (Finset.Icc 1 M) (fun m => Finset.sum (Finset.Icc 1 N) (fun n => α m * β n * Complex.exp (((2 * Real.pi * ((a : ℝ) * ((m * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖ ≤ C_II * ((M : ℝ) * Real.sqrt (N : ℝ) + (M : ℝ) * (N : ℝ) / Real.sqrt (q : ℝ) + Real.sqrt ((M : ℝ) * (N : ℝ) * (q : ℝ)) + Real.sqrt (M : ℝ) * (N : ℝ)) * Real.sqrt (Real.log (2 * (q : ℝ)))) ∧ (∀ ε : ℝ, 0 < ε → ∃ C_MPR : ℝ, 0 < C_MPR ∧ ∀ (x q : ℕ) (a : ℤ) (α : ℝ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.sqrt (x : ℝ) → Int.gcd a q = 1 → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) → let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |α - (a : ℝ) / (q : ℝ)|); ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ C_MPR * (x : ℝ) ^ ε * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)))) := by
  exact ⟨vmprA_part1, vmprA_part2, vmprA_part3⟩
