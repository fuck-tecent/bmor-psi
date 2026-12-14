import Mathlib
import Conjectures.Goldbach.FixedApBmorClassical

namespace Conjectures.Erdos.ModFiveAux

theorem an_A (x c' : ℝ) (hc0 : 0 < c') (hc1 : c' ≤ 1) (hx : Real.exp 64 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤ x * Real.exp (-c' * Real.sqrt (Real.log x)) ∧
      1 ≤ x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 64) hx
  have hxe : x = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
  set L := Real.log x with hLdef
  have hL : 64 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 64) hx
    rwa [Real.log_exp] at h
  set u := Real.sqrt L with hudef
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg L
  have hu8 : 8 ≤ u := by
    have h := Real.sqrt_le_sqrt (show (64 : ℝ) ≤ L from hL)
    have h64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h64] at h
    exact h
  have hsq : Real.sqrt x = Real.exp (L / 2) := by
    have e : Real.exp (L / 2) * Real.exp (L / 2) = Real.exp L := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hxe, ← e]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  have hp : 0 ≤ u * (u - 8) := mul_nonneg hu0 (by linarith)
  have h3 : 3 * u ≤ L / 2 - u := by nlinarith
  have hq : 2 * L ≤ Real.exp (L / 2 - u) := by
    have hb : 1 + 3 / 2 * u ≤ Real.exp (3 / 2 * u) := by
      linarith [Real.add_one_le_exp (3 / 2 * u)]
    have hsq2 : (1 + 3 / 2 * u) * (1 + 3 / 2 * u) ≤
        Real.exp (3 / 2 * u) * Real.exp (3 / 2 * u) :=
      mul_self_le_mul_self (by positivity) hb
    have he3 : Real.exp (3 / 2 * u) * Real.exp (3 / 2 * u) = Real.exp (3 * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hmono : Real.exp (3 * u) ≤ Real.exp (L / 2 - u) := Real.exp_le_exp.mpr h3
    nlinarith [sq_nonneg u]
  have hcu : c' * u ≤ u := by nlinarith
  have hexp1 : Real.exp (L - u) ≤ x * Real.exp (-c' * u) := by
    rw [hxe, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hsplit : Real.exp (L - u) = Real.exp (L / 2) * Real.exp (L / 2 - u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [hsq]
    calc 2 * Real.exp (L / 2) * L = Real.exp (L / 2) * (2 * L) := by ring
      _ ≤ Real.exp (L / 2) * Real.exp (L / 2 - u) :=
          mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
      _ = Real.exp (L - u) := hsplit.symm
      _ ≤ _ := hexp1
  · have h0 : 0 ≤ L - u := by nlinarith
    exact le_trans (Real.one_le_exp h0) hexp1

theorem an_B (x c c' : ℝ) (n : ℕ) (hc : 0 < c) (hc'0 : 0 < c') (hcc : c' ≤ c / 2) (hn : 2 ≤ n)
    (hnx : (n : ℝ) ≤ x) (hxn : x < n + 1) :
    (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log n))) ≤
      x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hxpos : 0 < x := by linarith
  have hpow : x ≤ (n : ℝ) ^ 4 := by
    have h3 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
    have e : (n : ℝ) ^ 4 = n * n ^ 3 := by ring
    nlinarith
  have hlogx : Real.log x ≤ 4 * Real.log n := by
    have h := Real.log_le_log hxpos hpow
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt : Real.sqrt (Real.log x) ≤ 2 * Real.sqrt (Real.log n) := by
    calc Real.sqrt (Real.log x) ≤ Real.sqrt (4 * Real.log n) := Real.sqrt_le_sqrt hlogx
      _ = 2 * Real.sqrt (Real.log n) := by rw [Real.sqrt_mul (by norm_num), h4]
  have hs0 : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hcomp : c' * Real.sqrt (Real.log x) ≤ c * Real.sqrt (Real.log n) := by
    calc c' * Real.sqrt (Real.log x) ≤ (c / 2) * Real.sqrt (Real.log x) :=
          mul_le_mul_of_nonneg_right hcc hs0
      _ ≤ (c / 2) * (2 * Real.sqrt (Real.log n)) :=
          mul_le_mul_of_nonneg_left hsqrt (by linarith)
      _ = c * Real.sqrt (Real.log n) := by ring
  have hexp : Real.exp (-(c * Real.sqrt (Real.log n))) ≤
      Real.exp (-c' * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul hnx hexp (Real.exp_pos _).le hxpos.le

noncomputable def thR (n r : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE n).filter (fun p => p % 5 = r), Real.log (p : ℝ)

noncomputable def psR (n r : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 5 = r), ArithmeticFunction.vonMangoldt k

theorem thR_eq (n r : ℕ) : thR n r = ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k % 5 = r)).filter
    Nat.Prime, ArithmeticFunction.vonMangoldt k := by
  unfold thR
  have hs : (Nat.primesLE n).filter (fun p => p % 5 = r) =
      ((Finset.range (n + 1)).filter (fun k => k % 5 = r)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range, Nat.lt_add_one_iff]
    tauto
  rw [hs]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]

theorem diff_bound (n r : ℕ) (hn : 1 ≤ n) :
    0 ≤ psR n r - thR n r ∧ psR n r - thR n r ≤ 2 * Real.sqrt n * Real.log n := by
  have hsplit : psR n r = thR n r + ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k % 5 = r)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k := by
    rw [thR_eq, psR, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  have hpt := Chebyshev.psi_sub_theta_eq_sum_not_prime (n : ℝ)
  rw [Nat.floor_natCast] at hpt
  have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (n : ℝ)) (by exact_mod_cast hn)
  have hle : ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k % 5 = r)).filter (fun k => ¬ k.Prime),
      ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ (Finset.Ioc 0 n).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k := by
    calc _ = ∑ k ∈ (((Finset.range (n + 1)).filter (fun k => k % 5 = r)).filter
          (fun k => ¬ k.Prime)).filter (fun k => ArithmeticFunction.vonMangoldt k ≠ 0),
            ArithmeticFunction.vonMangoldt k := (Finset.sum_filter_ne_zero _).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_filter, Finset.mem_Ioc]
          obtain ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ := hk
          refine ⟨⟨Nat.pos_of_ne_zero (fun h0 => h3 (by rw [h0]; simp)), by omega⟩, h2⟩
        · intro k _ _
          exact ArithmeticFunction.vonMangoldt_nonneg
  have := le_abs_self (Chebyshev.psi n - Chebyshev.theta n)
  linarith

theorem ap_res (C c X : ℝ)
    (hAP : ∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → ⌈X⌉₊ ≤ n →
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) -
        (n : ℝ) / (Nat.totient q : ℝ)| ≤ C * (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log (n : ℝ)))))
    (r n : ℕ) (hr1 : 1 ≤ r) (hr5 : r < 5) (hn : ⌈X⌉₊ ≤ n) :
    |psR n r - (n : ℝ) / 4| ≤ C * (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log (n : ℝ)))) := by
  have hcop : Nat.Coprime r 5 := by interval_cases r <;> norm_num
  have h := hAP 5 r n (by norm_num) (by norm_num) hr5 hcop hn
  have ht : ((Nat.totient 5 : ℕ) : ℝ) = 4 := by
    rw [Nat.totient_prime Nat.prime_five]
    norm_num
  rw [Nat.mod_eq_of_lt hr5, ht] at h
  exact h

theorem split_not_one (n : ℕ) :
    ∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ => decide (p % 5 = 1) = false), Real.log (p : ℝ) =
      thR n 0 + thR n 2 + thR n 3 + thR n 4 := by
  unfold thR
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases (by omega : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) with
    h | h | h | h | h <;> simp [h]

theorem split_one (n : ℕ) :
    ∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ => decide (p % 5 = 1) = true), Real.log (p : ℝ) =
      thR n 1 := by
  unfold thR
  simp only [decide_eq_true_eq]

theorem thR0 (n : ℕ) : 0 ≤ thR n 0 ∧ thR n 0 ≤ Real.log 5 := by
  unfold thR
  constructor
  · exact Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  · calc _ ≤ ∑ p ∈ ({5} : Finset ℕ), Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_filter, Nat.mem_primesLE] at hp
            rw [Finset.mem_singleton]
            have h5 : 5 ∣ p := Nat.dvd_of_mod_eq_zero hp.2
            exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp.1.2).mp h5).symm
          · intro p _ _
            exact Real.log_natCast_nonneg p
      _ = Real.log 5 := by simp

theorem reduction (hAP : (∃ (C c X : ℝ), 0 < C ∧ 0 < c ∧ 0 < X ∧ ∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → ⌈X⌉₊ ≤ n → |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (Nat.totient q : ℝ)| ≤ C * (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log (n : ℝ)))))) : (∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 < B ∧
  Filter.Eventually (fun x : ℝ => ∀ ones : Bool,
    |(Finset.sum ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = ones))
        (fun p : ℕ => Real.log (p : ℝ))) -
      (if ones then (1 : ℝ) / 4 else (3 : ℝ) / 4) * x| ≤
      B * x * Real.exp (-c * Real.sqrt (Real.log x))) Filter.atTop) := by
  obtain ⟨C, c, X, hC, hc, hX, hAP⟩ := hAP
  have hc'pos : 0 < min c 1 / 2 := by positivity
  have hc'c : min c 1 / 2 ≤ c / 2 := by
    have := min_le_left c 1
    linarith
  have hc'1 : min c 1 / 2 ≤ 1 := by
    have := min_le_right c 1
    linarith
  refine ⟨min c 1 / 2, hc'pos, 3 * C + 10, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (X + Real.exp 64 + 2)] with x hx ones
  have he64 : 0 < Real.exp 64 := Real.exp_pos 64
  have hx0 : 0 ≤ x := by linarith
  have hnx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hXn : ⌈X⌉₊ ≤ ⌊x⌋₊ := Nat.le_floor (by
    have := Nat.ceil_lt_add_one hX.le
    linarith)
  obtain ⟨hA1, hA2⟩ := an_A x (min c 1 / 2) hc'pos hc'1 (by linarith)
  have hB := an_B x c (min c 1 / 2) ⌊x⌋₊ hc hc'pos hc'c hn2 hnx hxn
  set n := ⌊x⌋₊ with hn
  set E := x * Real.exp (-(min c 1 / 2) * Real.sqrt (Real.log x)) with hE
  have hD : 2 * Real.sqrt n * Real.log n ≤ E := by
    have h1 : Real.sqrt n ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
    have h2 : Real.log n ≤ Real.log x := Real.log_le_log (by positivity) hnx
    have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h4 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    calc 2 * Real.sqrt n * Real.log n ≤ 2 * Real.sqrt x * Real.log x := by gcongr
      _ ≤ E := hA1
  have hAP' : ∀ r, 1 ≤ r → r < 5 → |psR n r - (n : ℝ) / 4| ≤ C * E := by
    intro r hr1 hr5
    have h := ap_res C c X hAP r n hr1 hr5 hXn
    have : C * (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log n))) ≤ C * E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hB hC.le
    linarith
  have hlog5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC.le (by linarith)
  have hfin : |(∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ => decide (p % 5 = 1) = ones),
      Real.log (p : ℝ)) - (if ones then (1 : ℝ) / 4 else (3 : ℝ) / 4) * x| ≤ (3 * C + 10) * E := by
    cases ones
    · rw [split_not_one, if_neg Bool.false_ne_true]
      obtain ⟨d0a, d0b⟩ := thR0 n
      obtain ⟨d2a, d2b⟩ := diff_bound n 2 (by omega)
      obtain ⟨d3a, d3b⟩ := diff_bound n 3 (by omega)
      obtain ⟨d4a, d4b⟩ := diff_bound n 4 (by omega)
      obtain ⟨a2a, a2b⟩ := abs_le.mp (hAP' 2 (by norm_num) (by norm_num))
      obtain ⟨a3a, a3b⟩ := abs_le.mp (hAP' 3 (by norm_num) (by norm_num))
      obtain ⟨a4a, a4b⟩ := abs_le.mp (hAP' 4 (by norm_num) (by norm_num))
      rw [abs_le]
      constructor <;> nlinarith
    · rw [split_one, if_pos rfl]
      obtain ⟨d1a, d1b⟩ := diff_bound n 1 (by omega)
      obtain ⟨a1a, a1b⟩ := abs_le.mp (hAP' 1 (by norm_num) (by norm_num))
      rw [abs_le]
      constructor <;> nlinarith
  calc _ ≤ (3 * C + 10) * E := hfin
    _ = _ := by
      rw [hE]
      ring

end Conjectures.Erdos.ModFiveAux

theorem Conjectures.Erdos.EpsModFiveTheta : (∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 < B ∧
  Filter.Eventually (fun x : ℝ => ∀ ones : Bool,
    |(Finset.sum ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = ones))
        (fun p : ℕ => Real.log (p : ℝ))) -
      (if ones then (1 : ℝ) / 4 else (3 : ℝ) / 4) * x| ≤
      B * x * Real.exp (-c * Real.sqrt (Real.log x))) Filter.atTop) :=
  Conjectures.Erdos.ModFiveAux.reduction Conjectures.Goldbach.FixedApBmorClassical
