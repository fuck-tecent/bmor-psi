import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.MainTerm
import Conjectures.Goldbach.KcTargetThm12Asymptotic.EdgeSieve

/-!
The contribution of the primes `p` near the two ends of the range.
-/

namespace KcThm12

open Finset

/-- `K * N ^ s ≤ δ * N` for large `N`, when `s < 1` and `δ > 0`. -/
theorem edge_eventually_rpow_le (K δ s : ℝ) (hδ : 0 < δ) (hs : s < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * (N : ℝ) ^ s ≤ δ * (N : ℝ) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 - s)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, K / δ ≤ (N : ℝ) ^ (1 - s) :=
    (h1.comp h2).eventually (Filter.eventually_ge_atTop (K / δ))
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ (N : ℝ) :=
    h2.eventually (Filter.eventually_ge_atTop 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h3.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hN1⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hs0 : 0 < (N : ℝ) ^ s := Real.rpow_pos_of_pos hN0 s
  have hK' : K ≤ δ * (N : ℝ) ^ (1 - s) := (div_le_iff₀' hδ).mp hK
  calc K * (N : ℝ) ^ s ≤ δ * (N : ℝ) ^ (1 - s) * (N : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hK' hs0.le
    _ = δ * (N : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hN0]
        have e : (1 - s + s) = 1 := by ring
        rw [e, Real.rpow_one]

/-- `2 * N ^ (1 / 100) * (N ^ (1 / 3) * (log N) ^ 2) ≤ δ * N` for large `N`. -/
theorem edge_eventually_log_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * (N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2) ≤
        δ * (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := edge_eventually_rpow_le 20000 δ ((109 : ℝ) / 300) hδ (by norm_num)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
  have hA : 0 < (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos hN0 _
  have hB : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN0 _
  have hlog : Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 100)
    have e : (N : ℝ) ^ ((1 : ℝ) / 100) / (1 / 100) = 100 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
      ring
    rw [e] at h
    exact h
  have hsq : Real.log (N : ℝ) ^ 2 ≤ (100 * (N : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  have hpow : (N : ℝ) ^ ((109 : ℝ) / 300) =
      (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) *
        ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    norm_num
  have hfin := hN₀ N hNN₀
  rw [hpow] at hfin
  have hAB : 0 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg (by norm_num) hA.le) hB.le
  have hmul := mul_le_mul_of_nonneg_left hsq hAB
  linarith [hmul, hfin]

/-- Each weight is at most `(log N) ^ 2`. -/
theorem edge_term_le (N a p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq : ((N - p) / a).Prime) :
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
  have hq2 : 2 ≤ (N - p) / a := hq.two_le
  have hq1 : 1 ≤ (N - p) / a := le_trans (by norm_num) hq2
  have hqN : (N - p) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have h1 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1)
  have h2 : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hp1) (Nat.cast_le.mpr hpN)
  have h3 : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq1)
  have h4 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr hqN)
  calc Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
      ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul h2 h4 h3 (le_trans h1 h2)
    _ = Real.log (N : ℝ) ^ 2 := by ring

/-- The local factors of a multiplier are nonnegative. -/
theorem edge_rho_nonneg (a : ℕ) :
    0 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  apply Finset.prod_nonneg
  intro p hp
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  apply div_nonneg <;> linarith

/-- For odd `a` each local factor is at most `2`. -/
theorem edge_rho_le (N a : ℕ) (hN : Even N) (hcop : Nat.Coprime a N) :
    ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ a.primeFactors.card := by
  have h3 : ∀ p ∈ a.primeFactors, (3 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hne : p ≠ 2 := by
      intro h2
      rw [h2] at hpa
      have h21 : (2 : ℕ) = 1 :=
        Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpa hcop) hN.two_dvd
      omega
    have h3' : 3 ≤ p := by
      have := hpp.two_le
      omega
    exact_mod_cast h3'
  calc ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have := h3 p hp
          apply div_nonneg <;> linarith
        · intro p hp
          have := h3 p hp
          rw [div_le_iff₀ (by linarith)]
          linarith
    _ = (2 : ℝ) ^ a.primeFactors.card := by rw [Finset.prod_const]

/-- The primes `p` near the ends correspond injectively to primes `q` of two short intervals. -/
theorem edge_card_le (η : ℝ) (N a : ℕ) (ha : 1 ≤ a) :
    ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
      (p < u0 η N ∨ v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)).card ≤
    ((Finset.Ico ((N - u0 η N) / a + 1) ((N - u0 η N) / a + 1 + (u0 η N / a + 1))).filter
        (fun q => q.Prime ∧ (N - a * q).Prime)).card +
    ((Finset.Ico 0 (0 + ((N - v0 η N) / a + 1))).filter
        (fun q => q.Prime ∧ (N - a * q).Prime)).card := by
  have ha0 : 0 < a := ha
  refine le_trans (Finset.card_le_card_of_injOn (fun p => (N - p) / a) ?_ ?_)
    (Finset.card_union_le _ _)
  · intro p hp
    obtain ⟨hpI, hpp, hcase, hdvd, hq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hpI
    have hmul : a * ((N - p) / a) = N - p := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ (N - p) / a := hq.two_le
    have hNp : 2 ≤ N - p := le_trans hq2 (Nat.div_le_self _ _)
    have hsub : N - a * ((N - p) / a) = p := by
      rw [hmul]
      omega
    have hpr : (N - a * ((N - p) / a)).Prime := by
      rw [hsub]
      exact hpp
    refine Finset.mem_coe.mpr (Finset.mem_union.mpr ?_)
    rcases hcase with hlt | hgt
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hq, hpr⟩
      · show (N - u0 η N) / a + 1 ≤ (N - p) / a
        have h0 : (N - u0 η N) / a < (N - p) / a := by
          rw [Nat.div_lt_iff_lt_mul ha0, Nat.div_mul_cancel hdvd]
          omega
        omega
      · show (N - p) / a < (N - u0 η N) / a + 1 + (u0 η N / a + 1)
        have h1 : N - u0 η N < a * ((N - u0 η N) / a + 1) := Nat.lt_mul_div_succ _ ha0
        have h2 : u0 η N < a * (u0 η N / a + 1) := Nat.lt_mul_div_succ _ ha0
        have h3 : a * ((N - p) / a) < a * ((N - u0 η N) / a + 1 + (u0 η N / a + 1)) := by
          have e : a * ((N - u0 η N) / a + 1 + (u0 η N / a + 1)) =
              a * ((N - u0 η N) / a + 1) + a * (u0 η N / a + 1) := Nat.mul_add _ _ _
          rw [hmul, e]
          omega
        exact Nat.lt_of_mul_lt_mul_left h3
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, hq, hpr⟩
      show (N - p) / a < 0 + ((N - v0 η N) / a + 1)
      have h0 : (N - p) / a ≤ (N - v0 η N) / a := Nat.div_le_div_right (by omega)
      omega
  · intro p hp p' hp' h
    obtain ⟨hpI, _, _, hdvd, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hpI', _, _, hdvd', _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
    obtain ⟨_, hpN⟩ := Finset.mem_Icc.mp hpI
    obtain ⟨_, hpN'⟩ := Finset.mem_Icc.mp hpI'
    have h' : (N - p) / a = (N - p') / a := h
    have h1 : N - p = N - p' := (Nat.div_left_inj hdvd hdvd').mp h'
    omega

/-- The total length of the two intervals of `q`. -/
theorem edge_len_le (η : ℝ) (N a : ℕ) (hη : 0 ≤ η) (ha : 1 ≤ a) :
    (((u0 η N / a + 1 : ℕ) : ℝ)) + ((((N - v0 η N) / a + 1 : ℕ) : ℝ)) ≤
      (2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) + 2 := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hηN : 0 ≤ η * (N : ℝ) := mul_nonneg hη (Nat.cast_nonneg N)
  have hu : ((u0 η N : ℕ) : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one hηN
  have hvN : v0 η N ≤ N := Nat.floor_le_of_le (by linarith)
  have hv : (1 - η) * (N : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv' : (((N - v0 η N : ℕ)) : ℝ) ≤ η * (N : ℝ) + 1 := by
    rw [Nat.cast_sub hvN]
    linarith
  have h1 : (((u0 η N / a : ℕ)) : ℝ) ≤ (η * (N : ℝ) + 1) / (a : ℝ) :=
    le_trans Nat.cast_div_le (div_le_div_of_nonneg_right hu.le ha0.le)
  have h2 : ((((N - v0 η N) / a : ℕ)) : ℝ) ≤ (η * (N : ℝ) + 1) / (a : ℝ) :=
    le_trans Nat.cast_div_le (div_le_div_of_nonneg_right hv' ha0.le)
  have e : (2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) =
      (η * (N : ℝ) + 1) / (a : ℝ) + (η * (N : ℝ) + 1) / (a : ℝ) := by ring
  rw [Nat.cast_add_one, Nat.cast_add_one, e]
  linarith

/-- The arithmetic that turns the two sieve bounds into a bound for the weighted count. -/
theorem edge_real_combine (card c1 c2 CS ρ S n1 n2 L M K B : ℝ)
    (h0 : card ≤ c1 + c2)
    (h1 : c1 ≤ CS * ρ * S * n1 / L ^ 2 + M) (h2 : c2 ≤ CS * ρ * S * n2 / L ^ 2 + M)
    (hL : 0 < L) (hCS : 0 ≤ CS) (hS : 0 ≤ S) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ K)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hB : n1 + n2 ≤ B) :
    card * L ^ 2 ≤ CS * K * S * B + 2 * M * L ^ 2 := by
  have hL2 : 0 < L ^ 2 := by positivity
  have a1 : CS * ρ * S * n1 / L ^ 2 * L ^ 2 = CS * ρ * S * n1 := div_mul_cancel₀ _ hL2.ne'
  have a2 : CS * ρ * S * n2 / L ^ 2 * L ^ 2 = CS * ρ * S * n2 := div_mul_cancel₀ _ hL2.ne'
  have e1 : (CS * ρ * S * n1 / L ^ 2 + M + (CS * ρ * S * n2 / L ^ 2 + M)) * L ^ 2 =
      CS * ρ * S * (n1 + n2) + 2 * M * L ^ 2 := by
    calc (CS * ρ * S * n1 / L ^ 2 + M + (CS * ρ * S * n2 / L ^ 2 + M)) * L ^ 2
        = CS * ρ * S * n1 / L ^ 2 * L ^ 2 + CS * ρ * S * n2 / L ^ 2 * L ^ 2 +
            2 * M * L ^ 2 := by ring
      _ = CS * ρ * S * (n1 + n2) + 2 * M * L ^ 2 := by
          rw [a1, a2]
          ring
  have e2 : CS * ρ * S * (n1 + n2) ≤ CS * K * S * B := by
    have hK : 0 ≤ K := le_trans hρ0 hρ
    have h3 : ρ * (n1 + n2) ≤ K * B := mul_le_mul hρ hB (by linarith) hK
    have h4 : 0 ≤ CS * S := mul_nonneg hCS hS
    calc CS * ρ * S * (n1 + n2) = CS * S * (ρ * (n1 + n2)) := by ring
      _ ≤ CS * S * (K * B) := mul_le_mul_of_nonneg_left h3 h4
      _ = CS * K * S * B := by ring
  calc card * L ^ 2 ≤ (c1 + c2) * L ^ 2 := mul_le_mul_of_nonneg_right h0 hL2.le
    _ ≤ (CS * ρ * S * n1 / L ^ 2 + M + (CS * ρ * S * n2 / L ^ 2 + M)) * L ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hL2.le
    _ = CS * ρ * S * (n1 + n2) + 2 * M * L ^ 2 := e1
    _ ≤ CS * K * S * B + 2 * M * L ^ 2 := by linarith

/-- The inner sum for one multiplier. -/
theorem edge_inner_le (ε η : ℝ) (k N : ℕ) (CS : ℝ) (hCS : 0 < CS) (hη : 0 < η)
    (hN2 : 2 ≤ N) (hNeven : Even N) (hA : AGood ε N k) (hSN : 0 ≤ SN N)
    (hS : ∀ a Q n : ℕ, 1 ≤ a → Nat.Coprime a N → 1 ≤ n →
      (((Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) ≤
        CS * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * SN N * (n : ℝ) /
          (Real.log (N : ℝ)) ^ 2 + (N : ℝ) ^ ((1 : ℝ) / 3))
    (a : ℕ) (ha : a ∈ Aset ε N k) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
        (p < u0 η N ∨ v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
    CS * 2 ^ k * SN N * ((2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) + 2) +
      2 * (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2 := by
  have ha1 : 1 ≤ a := Aset_pos ha
  have hcop : Nat.Coprime a N := hA.cop a ha
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have h : 1 < N := by omega
    exact_mod_cast h
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hterm : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
        (p < u0 η N ∨ v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨hpI, _, _, _, hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hpI
    exact edge_term_le N a p hp1 hpN hq
  have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at h1
  refine le_trans h1 ?_
  have hcard := edge_card_le η N a ha1
  have hcard' : (((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
        (p < u0 η N ∨ v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)).card : ℝ) ≤
      (((Finset.Ico ((N - u0 η N) / a + 1) ((N - u0 η N) / a + 1 + (u0 η N / a + 1))).filter
        (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) +
      (((Finset.Ico 0 (0 + ((N - v0 η N) / a + 1))).filter
        (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) := by
    exact_mod_cast hcard
  have hF1 := hS a ((N - u0 η N) / a + 1) (u0 η N / a + 1) ha1 hcop (Nat.le_add_left 1 _)
  have hF2 := hS a 0 ((N - v0 η N) / a + 1) ha1 hcop (Nat.le_add_left 1 _)
  have hρ0 := edge_rho_nonneg a
  have hρ : ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ k := by
    have h := edge_rho_le N a hNeven hcop
    rw [Aset_card_primeFactors ha] at h
    exact h
  have hlen := edge_len_le η N a hη.le ha1
  exact edge_real_combine _ _ _ CS _ (SN N) _ _ _ _ (2 ^ k) _ hcard' hF1 hF2 hL hCS.le hSN
    hρ0 hρ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlen

/-- A sum of terms `c₁ / a + c₂`. -/
theorem edge_sum_affine (A : Finset ℕ) (c₁ c₂ : ℝ) :
    ∑ a ∈ A, (c₁ * (1 / (a : ℝ)) + c₂) =
      c₁ * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) + (A.card : ℝ) * c₂ := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

/-- The weighted count near the ends, before the choice of `N₀`. -/
theorem edge_sum_le (ε η : ℝ) (k N : ℕ) (CS : ℝ) (hCS : 0 < CS) (hη : 0 < η)
    (hN2 : 2 ≤ N) (hNeven : Even N) (hA : AGood ε N k) (hSN : 0 ≤ SN N)
    (hS : ∀ a Q n : ℕ, 1 ≤ a → Nat.Coprime a N → 1 ≤ n →
      (((Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) ≤
        CS * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * SN N * (n : ℝ) /
          (Real.log (N : ℝ)) ^ 2 + (N : ℝ) ^ ((1 : ℝ) / 3)) :
    Tedge ε η N k ≤ CS * 2 ^ k * SN N * (2 * η * (N : ℝ) + 2) +
      (N : ℝ) ^ ((1 : ℝ) / 100) * (2 * (CS * 2 ^ k * SN N) +
        2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2)) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hK : 0 ≤ CS * 2 ^ k * SN N := mul_nonneg (mul_nonneg hCS.le (by positivity)) hSN
  have hηN : 0 ≤ η * (N : ℝ) := mul_nonneg hη.le hN0
  have hc1 : 0 ≤ CS * 2 ^ k * SN N * (2 * η * (N : ℝ) + 2) := mul_nonneg hK (by linarith)
  have hY : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hN0 _) (sq_nonneg _)
  have hc2 : 0 ≤ 2 * (CS * 2 ^ k * SN N) +
      2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2) := by linarith
  have h1 : Tedge ε η N k ≤ ∑ a ∈ Aset ε N k,
      (CS * 2 ^ k * SN N * (2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) +
        (2 * (CS * 2 ^ k * SN N) +
          2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2))) := by
    unfold Tedge
    apply Finset.sum_le_sum
    intro a ha
    refine le_trans (edge_inner_le ε η k N CS hCS hη hN2 hNeven hA hSN hS a ha) (le_of_eq ?_)
    ring
  rw [edge_sum_affine, hA.sum_inv] at h1
  have h2 : CS * 2 ^ k * SN N * (2 * η * (N : ℝ) + 2) * Vn ε N k ≤
      CS * 2 ^ k * SN N * (2 * η * (N : ℝ) + 2) * 1 :=
    mul_le_mul_of_nonneg_left hA.V_hi hc1
  have h3 : ((Aset ε N k).card : ℝ) * (2 * (CS * 2 ^ k * SN N) +
        2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2)) ≤
      (N : ℝ) ^ ((1 : ℝ) / 100) * (2 * (CS * 2 ^ k * SN N) +
        2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_right hA.card_le hc2
  linarith

/-- The final comparison of the error terms with the main term. -/
theorem edge_real_final (T K S X Y n η c : ℝ) (hK : 0 ≤ K) (hc : c ≤ S) (hS : 0 ≤ S)
    (hX : 1 ≤ X) (hn : 0 ≤ n) (hη : 0 ≤ η)
    (hT : T ≤ K * S * (2 * η * n + 2) + X * (2 * (K * S) + 2 * Y))
    (h2 : 4 * K * X ≤ η / 2 * n) (h3 : 2 * X * Y ≤ η * c / 2 * n) :
    T ≤ (2 * K + 1) * η * n * S := by
  have hKS : 0 ≤ K * S := mul_nonneg hK hS
  have e1 : 2 * (K * S) + 2 * (K * S) * X ≤ 4 * (K * S) * X := by
    nlinarith [mul_nonneg hKS (sub_nonneg.mpr hX)]
  have e2 : S * (4 * K * X) ≤ S * (η / 2 * n) := mul_le_mul_of_nonneg_left h2 hS
  have e3 : η * n * c ≤ η * n * S := mul_le_mul_of_nonneg_left hc (mul_nonneg hη hn)
  linarith

theorem edge_bound (ε : ℝ) (k : ℕ) :
    ∃ CE : ℝ, 0 < CE ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ε N k →
        Tedge ε η N k ≤ CE * η * (N : ℝ) * SN N := by
  obtain ⟨CS, hCS, N₁, hN₁⟩ := edge_sieve
  obtain ⟨c, hc, hcSN⟩ := SN_lower
  have hK : 0 ≤ CS * 2 ^ k := mul_nonneg hCS.le (by positivity)
  refine ⟨2 * (CS * 2 ^ k) + 1, by linarith, fun η hη _ => ?_⟩
  obtain ⟨N₂, hN₂⟩ := edge_eventually_rpow_le (4 * (CS * 2 ^ k)) (η / 2) ((1 : ℝ) / 100)
    (by linarith) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := edge_eventually_log_le (η * c / 2) (by
    have h := mul_pos hη hc
    linarith)
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N hN hNeven hA => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hSN : 0 ≤ SN N := le_trans hc.le (hcSN N)
  have hT := edge_sum_le ε η k N CS hCS hη hN2 hNeven hA hSN (hN₁ N hNN₁ hNeven)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h : 1 ≤ N := by omega
    exact_mod_cast h
  have hX : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hN1 (by norm_num)
  have h2 : 4 * (CS * 2 ^ k) * (N : ℝ) ^ ((1 : ℝ) / 100) ≤ η / 2 * (N : ℝ) := hN₂ N hNN₂
  have h3 : 2 * (N : ℝ) ^ ((1 : ℝ) / 100) *
      ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2) ≤ η * c / 2 * (N : ℝ) := hN₃ N hNN₃
  exact edge_real_final _ (CS * 2 ^ k) (SN N) _ _ _ η c hK (hcSN N) hSN hX (Nat.cast_nonneg N)
    hη.le hT h2 h3

end KcThm12
