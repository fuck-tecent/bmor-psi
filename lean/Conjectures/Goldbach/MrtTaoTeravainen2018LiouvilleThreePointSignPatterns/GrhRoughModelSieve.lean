import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelBrun

/-!
# Fundamental Lemma Type I Approximation for `lambdaQ` and `lambdaQW`

Combines the Brun pure sieve combinatorics with the quantitative scale bounds at
`Q(N) = ⌊exp((log N)^(1/10))⌋₊` and `D(N) = ⌊N^(1/100)⌋₊` to prove `lambdaQW_fl_approx`
and `lambdaQ_fl_approx`.
-/

namespace MrtTt2018

open Finset Real
open scoped ArithmeticFunction.Moebius

noncomputable section

lemma brunK_roughQ_sieveD_ge :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1 : ℝ) / 400 * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ) ≤ (brunK (roughQ N) (sieveD N) : ℝ) ∧
      1 ≤ brunK (roughQ N) (sieveD N) ∧
      Real.exp 1 * (6 + 3 * Real.log (Real.log (roughQ N : ℝ))) + 8 +
        3 * Real.log (Real.log (roughQ N : ℝ)) ≤
        (1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ) ∧
      Real.exp 8 * (Real.log (roughQ N : ℝ)) ^ 3 * ((sieveD N : ℝ) / (N : ℝ)) ≤
        Real.exp (-(1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ)) := by
  obtain ⟨L₁, _, h1⟩ := rpow_le_eps_mul_rpow (a := 1 / 10) (b := 9 / 10) (ε := 1 / 100000)
    (by norm_num) (by norm_num)
  obtain ⟨L₂, _, h2⟩ := rpow_le_eps_mul_rpow (a := 9 / 10) (b := 1) (ε := 1 / 2)
    (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max L₁ L₂) 10000000000
  let N₀ : ℕ := max 16 (⌈Real.exp L₀⌉₊)
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLN : L₀ ≤ Real.log (N : ℝ) := by
    have h1' : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1'
  have hLbig : (10000000000 : ℝ) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hLN
  have hLL₁ : L₁ ≤ Real.log (N : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hLN
  have hLL₂ : L₂ ≤ Real.log (N : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hLN
  set L := Real.log (N : ℝ)
  set Q := roughQ N
  set D := sieveD N
  have hLp : 0 < L := by linarith
  have hQ2 : 2 ≤ Q := roughQ_ge_two hN16
  have hD1 : 1 ≤ D := sieveD_ge_one (by omega)
  have hQle : (Q : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hlQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlQle : Real.log (Q : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQle
    rwa [Real.log_exp] at this
  have hD_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) ≤ (D : ℝ) := by
    have hlt : (N : ℝ) ^ (1 / 100 : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hNpos]
      exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by linarith))
    linarith
  have hlD_sharp : (1 / 150 : ℝ) * L ≤ Real.log (D : ℝ) := by
    have h1' := Real.log_le_log (by positivity) hD_ge
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hNpos _).ne', Real.log_rpow hNpos] at h1'
    have hl2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hL910_big : (100000 : ℝ) ≤ L ^ (9 / 10 : ℝ) := by
    have hL10 : (10000000000 : ℝ) ^ (9 / 10 : ℝ) ≤ L ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hLbig (by norm_num)
    have h100k : (100000 : ℝ) ≤ (10000000000 : ℝ) ^ (9 / 10 : ℝ) := by
      have : (100000 : ℝ) = (10000000000 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (10000000000 : ℝ) = (100000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hdiv_ge : (1 / 400 : ℝ) * L ^ (9 / 10 : ℝ) + 1 ≤ Real.log (D : ℝ) / (2 * Real.log (Q : ℝ)) := by
    have h1' : ((1 / 150 : ℝ) * L) / (2 * L ^ (1 / 10 : ℝ)) ≤
        Real.log (D : ℝ) / (2 * Real.log (Q : ℝ)) :=
      div_le_div₀ (by positivity) hlD_sharp (by positivity) (by linarith)
    have h2' : ((1 / 150 : ℝ) * L) / (2 * L ^ (1 / 10 : ℝ)) = (1 / 300 : ℝ) * L ^ (9 / 10 : ℝ) := by
      rw [div_eq_iff (by positivity)]
      calc (1 / 150 : ℝ) * L = (1 / 150 : ℝ) * (L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
            rw [← Real.rpow_add hLp]; norm_num
        _ = (1 / 300 : ℝ) * L ^ (9 / 10 : ℝ) * (2 * L ^ (1 / 10 : ℝ)) := by ring
    linarith
  have hbk_ge : (1 / 400 : ℝ) * L ^ (9 / 10 : ℝ) ≤ (brunK Q D : ℝ) := by
    unfold brunK; simp only [hQ2, hD1, and_self, ↓reduceIte]
    have hlt := Nat.lt_floor_add_one (Real.log (D : ℝ) / (2 * Real.log (Q : ℝ)))
    linarith
  have hbk1 : 1 ≤ brunK Q D := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (brunK Q D : ℝ))
  have hllQ : Real.log (Real.log (Q : ℝ)) ≤ L ^ (1 / 10 : ℝ) := by
    have h1' := Real.log_le_log hlQpos hlQle
    rw [Real.log_rpow hLp] at h1'
    have hlogL := Real.log_le_rpow_div (by linarith : 0 ≤ L) (show (0 : ℝ) < 1 / 10 by norm_num)
    linarith
  have hrpow_cmp := h1 L hLL₁
  have hrpow_cmp2 : L ^ (9 / 10 : ℝ) ≤ (1 / 2 : ℝ) * L := by
    simpa [Real.rpow_one] using h2 L hLL₂
  have he1 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hsum_le :
      Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) + 8 +
        3 * Real.log (Real.log (Q : ℝ)) ≤ (1 / 400 : ℝ) * L ^ (9 / 10 : ℝ) := by
    have hterm1 : Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) ≤
        4 * (6 + 3 * L ^ (1 / 10 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le).trans
        (mul_le_mul_of_nonneg_right he1 (by positivity))
    linarith
  have hrem_le :
      Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 * ((D : ℝ) / (N : ℝ)) ≤
        Real.exp (-(1 / 400 : ℝ) * L ^ (9 / 10 : ℝ)) := by
    have hDle : (D : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hlQ3 : (Real.log (Q : ℝ)) ^ 3 ≤ L ^ 3 :=
      pow_le_pow_left₀ hlQpos.le (hlQle.trans (by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L)
          (by norm_num : (1 / 10 : ℝ) ≤ 1))) 3
    have hL3exp : L ^ 3 ≤ Real.exp ((1 / 2 : ℝ) * L) := by
      have hlog : Real.log (L ^ 3) ≤ (1 / 2 : ℝ) * L := by
        rw [Real.log_pow]; push_cast
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 12 by linarith)
        rw [Real.log_div hLp.ne' (by norm_num)] at this
        have hl12 : Real.log 12 ≤ 12 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      calc L ^ 3 = Real.exp (Real.log (L ^ 3)) := (Real.exp_log (pow_pos hLp 3)).symm
        _ ≤ Real.exp ((1 / 2 : ℝ) * L) := Real.exp_le_exp.mpr hlog
    have hDN : (D : ℝ) / (N : ℝ) ≤ Real.exp (-(99 / 100 : ℝ) * L) := by
      have h1' : (D : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hDle hNpos.le
      have h2' : (N : ℝ) ^ (1 / 100 : ℝ) / (N : ℝ) = Real.exp (-(99 / 100 : ℝ) * L) := by
        rw [Real.rpow_def_of_pos hNpos, show (N : ℝ) = Real.exp L from (Real.exp_log hNpos).symm,
          Real.log_exp, ← Real.exp_sub]
        congr 1; ring
      exact h1'.trans_eq h2'
    calc Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 * ((D : ℝ) / (N : ℝ))
        ≤ Real.exp 8 * L ^ 3 * Real.exp (-(99 / 100 : ℝ) * L) := by gcongr
      _ ≤ Real.exp 8 * Real.exp ((1 / 2 : ℝ) * L) * Real.exp (-(99 / 100 : ℝ) * L) := by gcongr
      _ = Real.exp (8 + (1 / 2 : ℝ) * L + -(99 / 100 : ℝ) * L) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 400 : ℝ) * L ^ (9 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hbk_ge, hbk1, hsum_le, hrem_le⟩

/-- Fundamental Lemma Type I approximation for `lambdaQW` on `W`-tricked progressions `W * n + b`. -/
theorem lambdaQW_fl_approx :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N w b : ℕ), 16 ≤ N → w ≤ roughQ N → Nat.Coprime b (primorial w) →
        let Q := roughQ N
        let D := sieveD N
        let S := (Finset.Ioc w Q).filter Nat.Prime
        let k := brunK Q D
        (∀ d, |brunWtUpper S k d| ≤ 1 ∧ |brunWtLower S k d| ≤ 1) ∧
        (∀ d, (brunWtUpper S k d ≠ 0 ∨ brunWtLower S k d ≠ 0) →
          d ∣ primorialIoc w Q ∧ d ≤ D) ∧
        (∀ n, sieveTypeI S (brunWtLower S k) (primorial w * n + b) ≤ lambdaQW Q w b n ∧
              lambdaQW Q w b n ≤ sieveTypeI S (brunWtUpper S k) (primorial w * n + b)) ∧
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (sieveTypeI S (brunWtUpper S k) (primorial w * n + b) -
             sieveTypeI S (brunWtLower S k) (primorial w * n + b))) ≤
          C * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
  obtain ⟨N₀, hN₀16, hscale⟩ := brunK_roughQ_sieveD_ge
  let c : ℝ := 1 / 400
  have hlN₀ : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀))
  let C : ℝ := 2 + Real.exp 8 * (Real.log (N₀ : ℝ)) ^ 3 * (N₀ : ℝ) *
    Real.exp (c * (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ))
  refine ⟨c, by positivity, C, by positivity, fun N w b hN16 hwQ hb => ?_⟩
  dsimp only
  set Q := roughQ N
  set D := sieveD N
  set S := (Finset.Ioc w Q).filter Nat.Prime
  set P := ∏ p ∈ S, p
  set k := brunK Q D
  have hQ2 : 2 ≤ Q := roughQ_ge_two hN16
  have hD1 : 1 ≤ D := sieveD_ge_one (by omega)
  have hSp : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hSQ : ∀ p ∈ S, p.Prime ∧ p ≤ Q := fun _ hp =>
    ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  refine ⟨fun d => ⟨abs_brunWtUpper_le_one S k d, abs_brunWtLower_le_one S k d⟩, ?_, ?_, ?_⟩
  · intro d hd
    have hpow := pow_two_mul_brunK_le hQ2 hD1
    have hdP : d ∣ P ∧ d.primeFactors.card ≤ 2 * k := by
      rcases hd with h1 | h2
      · unfold brunWtUpper at h1
        by_contra h
        have h' : ¬ (d ∣ ∏ p ∈ S, p ∧ d.primeFactors.card ≤ 2 * k) := h
        exact h1 (by simp [h'])
      · unfold brunWtLower at h2
        by_cases hk0 : k = 0
        · simp [hk0] at h2
        · simp only [hk0, ↓reduceIte] at h2
          by_contra h
          have h' : ¬ (d ∣ ∏ p ∈ S, p ∧ d.primeFactors.card ≤ 2 * k - 1) :=
            fun ⟨a, b⟩ => h ⟨a, by omega⟩
          exact h2 (by simp [h'])
    exact ⟨hdP.1, (dvd_prod_primes_le_pow hSQ hdP.1).trans
      ((Nat.pow_le_pow_right (by omega : 0 < Q) hdP.2).trans hpow)⟩
  · intro n
    rw [lambdaQW_eq_coprime_Ioc hwQ hb n]
    exact brun_sandwich hSp k (primorial w * n + b)
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hMle : ((P : ℕ) : ℝ) / (Nat.totient P : ℝ) ≤ Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 :=
      prod_primes_div_totient_le hQ2 hSQ
    have hMnn : 0 ≤ ((P : ℕ) : ℝ) / (Nat.totient P : ℝ) := by positivity
    by_cases hbig : N₀ ≤ N
    · obtain ⟨hbk_ge, hbk1, hsum_le, hrem_le⟩ := hscale N hbig
      have hdiff : ∀ n : ℕ,
          sieveTypeI S (brunWtUpper S k) (primorial w * n + b) -
            sieveTypeI S (brunWtLower S k) (primorial w * n + b) =
          (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) *
            ∑ d ∈ P.divisors.filter (fun d => d ∣ primorial w * n + b ∧ d.primeFactors.card = 2 * k), (1 : ℝ) := by
        intro n; unfold sieveTypeI; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdP : d ∣ ∏ p ∈ S, p := (Nat.mem_divisors.mp hd).1
        split_ifs with h1 h2 h2
        · rw [brunWtUpper_sub_lower_eq hSp (show 1 ≤ k from hbk1) d]; simp [hdP, h2.2]
        · rw [brunWtUpper_sub_lower_eq hSp (show 1 ≤ k from hbk1) d]
          have hne : d.primeFactors.card ≠ 2 * k := fun hc => h2 ⟨h1, hc⟩
          simp [hdP, hne]
        · exact absurd h2.1 h1
        · rfl
      have hswap :
          ∑ n ∈ Finset.Icc 1 N,
            ∑ d ∈ P.divisors.filter (fun d => d ∣ primorial w * n + b ∧ d.primeFactors.card = 2 * k), (1 : ℝ) =
          ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k),
            (((Finset.Icc 1 N).filter (fun n => d ∣ primorial w * n + b)).card : ℝ) := by
        have h1 : ∀ n ∈ Finset.Icc 1 N,
            ∑ d ∈ P.divisors.filter (fun d => d ∣ primorial w * n + b ∧ d.primeFactors.card = 2 * k), (1 : ℝ) =
            ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k),
              if d ∣ primorial w * n + b then (1 : ℝ) else 0 := by
          intro n _; rw [← Finset.sum_filter, Finset.filter_filter]
          exact Finset.sum_congr (by ext d; simp only [mem_filter]; tauto) (fun _ _ => rfl)
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter]; simp
      have hbound_inner :
          ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k),
            (((Finset.Icc 1 N).filter (fun n => d ∣ primorial w * n + b)).card : ℝ) ≤
          (N : ℝ) * (∑ d ∈ P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card), (d : ℝ)⁻¹) + (D : ℝ) := by
        have hterm : ∀ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k),
            (((Finset.Icc 1 N).filter (fun n => d ∣ primorial w * n + b)).card : ℝ) ≤
              (N : ℝ) * (d : ℝ)⁻¹ + 1 := by
          intro d hd
          have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hSp)
          have hcop : Nat.Coprime (primorial w) d :=
            (coprime_primorial_primorialIoc w Q).coprime_dvd_right hdP
          simpa [div_eq_mul_inv] using card_Icc_dvd_linear_le hd1 hcop
        have hcardD : ((P.divisors.filter (fun d => d.primeFactors.card = 2 * k)).card : ℝ) ≤ (D : ℝ) := by
          have hsub : P.divisors.filter (fun d => d.primeFactors.card = 2 * k) ⊆ Finset.Icc 1 D := by
            intro d hd
            have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
            have hle := dvd_prod_primes_le_pow hSQ hdP
            rw [(mem_filter.mp hd).2] at hle
            exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hSp), hle.trans (pow_two_mul_brunK_le hQ2 hD1)⟩
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this
          exact_mod_cast (by omega : _ ≤ D)
        have hsub2 : P.divisors.filter (fun d => d.primeFactors.card = 2 * k) ⊆
            P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card) := fun d hd =>
          mem_filter.mpr ⟨(mem_filter.mp hd).1, by have := (mem_filter.mp hd).2; omega⟩
        have hsm : ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k), ((d : ℝ)⁻¹) ≤
            ∑ d ∈ P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card), ((d : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity
        calc _ ≤ ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k), ((N : ℝ) * (d : ℝ)⁻¹ + 1) :=
              Finset.sum_le_sum hterm
          _ = (N : ℝ) * (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k), (d : ℝ)⁻¹) +
                ((P.divisors.filter (fun d => d.primeFactors.card = 2 * k)).card : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
          _ ≤ (N : ℝ) * (∑ d ∈ P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card), (d : ℝ)⁻¹) + (D : ℝ) := by
              nlinarith
      have htail :
          ∑ d ∈ P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card), (d : ℝ)⁻¹ ≤
            Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (2 * k : ℝ)) := by
        have hsubP : S ⊆ (Finset.Icc 1 Q).filter Nat.Prime := fun p hp =>
          mem_filter.mpr ⟨mem_Icc.mpr ⟨(hSQ p hp).1.pos, (hSQ p hp).2⟩, (hSQ p hp).1⟩
        have hSinv : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 6 + 3 * Real.log (Real.log (Q : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity).trans (sum_inv_prime_le Q hQ2)
        refine (sum_divisors_omega_ge_le hSp (2 * k)).trans (Real.exp_le_exp.mpr ?_)
        have := mul_le_mul_of_nonneg_left hSinv (Real.exp_pos 1).le
        push_cast; linarith
      have hM_tail :
          (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) *
            ∑ d ∈ P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card), (d : ℝ)⁻¹ ≤
            Real.exp (-c * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ)) := by
        have hQlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
        have hMexp : Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 =
            Real.exp (8 + 3 * Real.log (Real.log (Q : ℝ))) := by
          rw [Real.exp_add]; congr 1
          rw [show (3 : ℝ) * Real.log (Real.log (Q : ℝ)) = Real.log ((Real.log (Q : ℝ)) ^ (3 : ℕ)) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hQlog 3)]
        calc _ ≤ (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) *
              Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (2 * k : ℝ)) :=
              mul_le_mul hMle htail (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = Real.exp (8 + 3 * Real.log (Real.log (Q : ℝ)) +
                Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (2 * k : ℝ)) := by
              rw [hMexp, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-c * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ)) :=
              Real.exp_le_exp.mpr (by dsimp only [c]; linarith)
      have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 : Real.exp 1 ≤ (N : ℝ) :=
          exp_one_le_four.trans (by exact_mod_cast (by omega : 4 ≤ N))
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
      have hexp_mono :
          Real.exp (-c * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ)) ≤
            Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have := Real.rpow_le_rpow_of_exponent_le hlog1 (show (1 / 10 : ℝ) ≤ 9 / 10 by norm_num)
        dsimp only [c]; linarith
      rw [Finset.sum_congr rfl fun n _ => hdiff n, ← Finset.mul_sum, hswap]
      have hstep :
          (N : ℝ)⁻¹ * ((((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) *
            ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card = 2 * k),
              (((Finset.Icc 1 N).filter (fun n => d ∣ primorial w * n + b)).card : ℝ)) ≤
          (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) *
            (∑ d ∈ P.divisors.filter (fun d => 2 * k ≤ d.primeFactors.card), (d : ℝ)⁻¹) +
          (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) * ((D : ℝ) / (N : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound_inner hMnn)
          (inv_nonneg.mpr hNpos.le)
        refine hmul.trans_eq ?_; field_simp [hNpos.ne']
      have hrem2 : (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) * ((D : ℝ) / (N : ℝ)) ≤
          Real.exp (-c * (Real.log (N : ℝ)) ^ (9 / 10 : ℝ)) :=
        (mul_le_mul_of_nonneg_right hMle (by positivity)).trans hrem_le
      have hC2 : (2 : ℝ) ≤ C := by dsimp only [C]; linarith [show 0 ≤ Real.exp 8 * (Real.log (N₀ : ℝ)) ^ 3 * (N₀ : ℝ) * Real.exp (c * (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ)) by positivity]
      exact (by linarith : _ ≤ 2 * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))).trans
        (mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le)
    · have hsmall : N ≤ N₀ := le_of_not_ge hbig
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          sieveTypeI S (brunWtUpper S k) (primorial w * n + b) -
            sieveTypeI S (brunWtLower S k) (primorial w * n + b) ≤
          (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) * (D : ℝ) := by
        intro n _; unfold sieveTypeI; rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ?_ hMnn
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · have hsub1 : ∀ d ∈ P.divisors.filter (fun d => d ∣ primorial w * n + b),
              brunWtUpper S k d - brunWtLower S k d = if d = 1 then (1 : ℝ) else 0 := by
            intro d hd
            have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
            unfold brunWtUpper brunWtLower
            simp only [hk0, ↓reduceIte, sub_zero, mul_zero]
            by_cases hd1 : d = 1
            · subst hd1; simp
            · have hpos : 0 < d.primeFactors.card := by
                have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hSp)
                rw [Finset.card_pos, Nat.nonempty_primeFactors]; omega
              simp [hd1, show ¬ d.primeFactors.card ≤ 0 by omega]
          rw [Finset.sum_congr rfl hsub1, ← Finset.sum_filter]
          have hsubone : (P.divisors.filter (fun d => d ∣ primorial w * n + b)).filter (fun d => d = 1) ⊆ ({1} : Finset ℕ) :=
            fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
          have hc : ((P.divisors.filter (fun d => d ∣ primorial w * n + b)).filter (fun d => d = 1)).card ≤ 1 :=
            (Finset.card_le_card hsubone).trans (by simp)
          calc _ = (((P.divisors.filter (fun d => d ∣ primorial w * n + b)).filter (fun d => d = 1)).card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hc
            _ ≤ (D : ℝ) := by exact_mod_cast hD1
        · have hsub1 : ∀ d ∈ P.divisors.filter (fun d => d ∣ primorial w * n + b),
              brunWtUpper S k d - brunWtLower S k d ≤ if d.primeFactors.card = 2 * k then (1 : ℝ) else 0 := by
            intro d hd
            rw [brunWtUpper_sub_lower_eq hSp hkpos d]
            split_ifs with h1 h2
            · norm_num
            · exact absurd h1.2 h2
            · norm_num
            · norm_num
          have hsubD : (P.divisors.filter (fun d => d ∣ primorial w * n + b)).filter
              (fun d => d.primeFactors.card = 2 * k) ⊆ Finset.Icc 1 D := by
            intro d hd
            have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
            have hle := dvd_prod_primes_le_pow hSQ hdP
            rw [(mem_filter.mp hd).2] at hle
            exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hSp), hle.trans (pow_two_mul_brunK_le hQ2 hD1)⟩
          calc _ ≤ ∑ d ∈ P.divisors.filter (fun d => d ∣ primorial w * n + b),
                if d.primeFactors.card = 2 * k then (1 : ℝ) else 0 := Finset.sum_le_sum hsub1
            _ = (((P.divisors.filter (fun d => d ∣ primorial w * n + b)).filter
                (fun d => d.primeFactors.card = 2 * k)).card : ℝ) := by rw [← Finset.sum_filter]; simp
            _ ≤ (D : ℝ) := by
                have := Finset.card_le_card hsubD; rw [Nat.card_Icc] at this
                exact_mod_cast (by omega : _ ≤ D)
      have havg : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (sieveTypeI S (brunWtUpper S k) (primorial w * n + b) -
           sieveTypeI S (brunWtLower S k) (primorial w * n + b)) ≤
          (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) * (D : ℝ) := by
        have h1 := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at h2
      have hQleN : (Q : ℝ) ≤ (N : ℝ) := by
        have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
          have he : Real.exp 1 ≤ (N : ℝ) :=
            exp_one_le_four.trans (by exact_mod_cast (by omega : 4 ≤ N))
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
        have h2 : (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) ≤ Real.log (N : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
        exact (Nat.floor_le (Real.exp_pos _).le).trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hNpos))
      have hDleN : (D : ℝ) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        exact (Nat.floor_le (by positivity)).trans
          (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 100 : ℝ) ≤ 1))
      have hNleN₀ : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hsmall
      have hDleN₀ : (D : ℝ) ≤ (N₀ : ℝ) := hDleN.trans hNleN₀
      have hlQleN₀ : Real.log (Q : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (hQleN.trans hNleN₀)
      have hlQnn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
      have hlNle : (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
          (Real.log_le_log hNpos hNleN₀) (by norm_num)
      have hexp_ge : 1 ≤ Real.exp (c * (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ)) *
          Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by dsimp only [c]; linarith)
      have hCge : Real.exp 8 * (Real.log (N₀ : ℝ)) ^ 3 * (N₀ : ℝ) *
          Real.exp (c * (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ)) ≤ C := by dsimp only [C]; linarith
      calc _ ≤ (((P : ℕ) : ℝ) / (Nat.totient P : ℝ)) * (D : ℝ) := havg
        _ ≤ (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) * (D : ℝ) :=
            mul_le_mul_of_nonneg_right hMle (Nat.cast_nonneg _)
        _ ≤ (Real.exp 8 * (Real.log (N₀ : ℝ)) ^ 3) * (N₀ : ℝ) := by gcongr
        _ ≤ ((Real.exp 8 * (Real.log (N₀ : ℝ)) ^ 3) * (N₀ : ℝ)) *
            (Real.exp (c * (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ)) *
             Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))) :=
            le_mul_of_one_le_right (by positivity) hexp_ge
        _ = (Real.exp 8 * (Real.log (N₀ : ℝ)) ^ 3 * (N₀ : ℝ) *
              Real.exp (c * (Real.log (N₀ : ℝ)) ^ (1 / 10 : ℝ))) *
            Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ C * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right hCge (Real.exp_pos _).le

/-- Fundamental Lemma Type I approximation for `lambdaQ` on `[1, N]`. -/
theorem lambdaQ_fl_approx :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 16 ≤ N →
        let Q := roughQ N
        let D := sieveD N
        let S := (Finset.Icc 1 Q).filter Nat.Prime
        let k := brunK Q D
        (∀ d, |brunWtUpper S k d| ≤ 1 ∧ |brunWtLower S k d| ≤ 1) ∧
        (∀ d, (brunWtUpper S k d ≠ 0 ∨ brunWtLower S k d ≠ 0) →
          d ∣ primorial Q ∧ d ≤ D) ∧
        (∀ n, sieveTypeI S (brunWtLower S k) n ≤ lambdaQ Q n ∧
              lambdaQ Q n ≤ sieveTypeI S (brunWtUpper S k) n) ∧
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (sieveTypeI S (brunWtUpper S k) n - sieveTypeI S (brunWtLower S k) n)) ≤
          C * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
  obtain ⟨c, hc, C, hC, hmain⟩ := lambdaQW_fl_approx
  refine ⟨c, hc, C, hC, fun N hN => ?_⟩
  have hQ2 : 2 ≤ roughQ N := roughQ_ge_two hN
  have h1 := hmain N 1 0 hN (by omega) (by simp [primorial])
  have hP1 : primorial 1 = 1 := by
    unfold primorial
    have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext p; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
    rw [this, Finset.prod_empty]
  have hS1 : (Finset.Ioc 1 (roughQ N)).filter Nat.Prime = (Finset.Icc 1 (roughQ N)).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Ioc, mem_Icc]
    exact ⟨fun ⟨⟨_, b⟩, hp⟩ => ⟨⟨hp.pos, b⟩, hp⟩, fun ⟨⟨_, b⟩, hp⟩ => ⟨⟨hp.one_lt, b⟩, hp⟩⟩
  have hIoc1 : primorialIoc 1 (roughQ N) = primorial (roughQ N) := by
    unfold primorialIoc primorial; rw [hS1]
  have hlam : ∀ n, lambdaQW (roughQ N) 1 0 n = lambdaQ (roughQ N) n := by
    intro n; unfold lambdaQW; rw [hP1]; simp
  simpa only [hS1, hIoc1, hP1, one_mul, add_zero, hlam] using h1

end

end MrtTt2018
