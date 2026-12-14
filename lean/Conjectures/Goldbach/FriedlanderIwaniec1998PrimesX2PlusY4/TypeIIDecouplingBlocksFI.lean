import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDecouplingBaseFI

/-!
# Type II Hyperbola and Roughness Decoupling for Friedlander-Iwaniec (1998)

Proves `frozen_main_of_typeII_box : TypeIIBoxBoundFI → FrozenMainStatementFI` by decoupling
both `buchstabTerm Δ N V u` and `∑ d ∈ harmanBoundary z₀ A V, (-μ(d)) * siftedCongSum Δ N d d.minFac`
strictly inside `[⌊x^(1/4 + δ)⌋₊, ⌊x^(1/2 - δ)⌋₊]` into dyadic Type II bilinear boxes
`[D₀, D₁] × [M₀, M₁]` with `PrimeFactoredCoeff` coefficients on `d` and arbitrary bounded
coefficients `|β m| ≤ 1` on `m`:
- Smooth boundary leaves `maxPrimeFac d ≤ exp((log x)^(2/3))` are discharged unconditionally by
  Rankin's trick (`sum_harmanBoundary_smooth_fiLocalDensity_le`) + `TypeIExtendedAssemblyFI`.
- Hyperbola boundaries `N / D₁ < m ≤ N / d` (`d ∈ [D₀, D₁ - 1]`) and small-`m` tails
  `m ≤ x / (D₁ * (log x)^8)` are discharged unconditionally by `TypeIExtendedAssemblyFI` and
  `ComparisonSequenceWeighted.abs_sum_fiCompWeight_dvd_sub_main_le`.
- Roughness coupling `isRough q(d) m` vs `isRough Q₁ m` is upper-bounded by a decoupled Type II box
  with `β(m) = 1_{∃ q ∈ [Q₀, Q₁ - 1] prime, q ∣ m}` plus `sum_fiCompWeight_mul_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Congruence Window Bounds via `TypeIExtendedAssemblyFI` and `fiCompWeight` -/

lemma sum_Icc_fiOddRep_eq_fiCongCount (x : ℝ) (q : ℕ) (hq : 1 ≤ q) :
    (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / q), (fiOddRep (q * m) : ℝ)) = fiCongCount x q := by
  rw [← congSum_fiOddRep_eq_fiCongCount x q]
  unfold congSum
  refine Finset.sum_bij (fun m _ => q * m) ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hqm : q * m ≤ ⌊x⌋₊ := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hmN
      rwa [mul_comm] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hm1, hqm⟩, dvd_mul_right q m⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hqn⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
    refine ⟨n / q, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqn) (by omega), Nat.div_le_div_right hnN⟩,
      Nat.mul_div_cancel' hqn⟩
  · intro _ _; rfl

lemma fiLocalDensity_le_divisors_div {d : ℕ} (hd1 : 1 ≤ d) (hsqf : Squarefree d) (hodd : Odd d) :
    fiLocalDensity d ≤ (d.divisors.card : ℝ) / (d : ℝ) := by
  have hd_ne : d ≠ 0 := by omega
  have hd_mod : d % 2 ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  have hple : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp)) (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
        (Finset.prod_nonneg (fun p hp => hf p (Finset.mem_insert_of_mem hp)))
        (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
  have hdens_le : fiLocalDensity d ≤ (rho d : ℝ) / (d : ℝ) := by
    unfold fiLocalDensity
    rw [if_neg (by push Not; exact ⟨hd_ne, hd_mod⟩)]
    have hprod_rho : (rho d : ℝ) = ∏ p ∈ d.primeFactors, (rho p : ℝ) := by
      exact_mod_cast rho_squarefree_eq_prod hsqf
    have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqf]
    rw [hprod_rho, hprod_d, ← Finset.prod_div_distrib]
    apply hple
    · intro p _; positivity
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp_pos (by linarith)
  have hrho_le : rho d ≤ d.divisors.card := by
    rw [← fiModelWeight_eq_rho_of_odd_sqf hodd hsqf]
    exact fiModelWeight_le_divisors_card d
  exact hdens_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hrho_le) (Nat.cast_nonneg d))

lemma sum_fiLocalDensity_subset_le {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ N ∧ Squarefree d ∧ Odd d) :
    ∑ d ∈ S, fiLocalDensity d ≤ (Real.log (N : ℝ) + 1) ^ 2 := by
  calc ∑ d ∈ S, fiLocalDensity d
      ≤ ∑ d ∈ S, (d.divisors.card : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum (fun d hd =>
          fiLocalDensity_le_divisors_div (hS d hd).1 (hS d hd).2.2.1 (hS d hd).2.2.2)
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd => Finset.mem_Icc.mpr ⟨(hS d hd).1, (hS d hd).2.1⟩) (fun _ _ _ => by positivity)
    _ ≤ (Real.log (N : ℝ) + 1) ^ 2 := sum_divisors_div_le N hN

/-- Elementary integral bound: `∑_{d=1}^M 1 / √d ≤ 2 * √M`. -/
lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      set a := Real.sqrt (m : ℝ)
      set b := Real.sqrt ((m + 1 : ℕ) : ℝ)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hsq : b ^ 2 - a ^ 2 = 1 := by
        dsimp only [a, b]
        rw [Real.sq_sqrt (Nat.cast_nonneg (m + 1)), Real.sq_sqrt (Nat.cast_nonneg m)]
        push_cast; ring
      have hfac : (b - a) * (b + a) = 1 := by linarith [show (b - a) * (b + a) = b ^ 2 - a ^ 2 by ring]
      rw [div_le_iff₀ hb_pos]
      nlinarith
    linarith

/-- Total `fiCompWeight` Type I error over odd squarefree `d ≤ ⌊x^(1/2)⌋₊`:
bounded by `C_cw * x^(5/8)` (well below `x^(3/4)`). -/
lemma sum_fiCompWeight_typeI_err_le :
    ∃ C_cw : ℝ, 0 < C_cw ∧
      ∀ x : ℝ, 16 ≤ x →
        ∀ S : Finset ℕ,
          (∀ d ∈ S, 1 ≤ d ∧ d ≤ ⌊x ^ ((1 : ℝ) / 2)⌋₊ ∧ Squarefree d ∧ Odd d) →
          ∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) -
              fiLocalDensity d * fiMainScale x| ≤
            C_cw * x ^ ((5 : ℝ) / 8) := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 32) (by norm_num)
  refine ⟨5000 * (Cd ^ 2 + 1), by positivity, fun x hx S hS => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log x + 1 ≤ 32 * x ^ ((1 : ℝ) / 32) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 32))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 32) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  set M : ℕ := ⌊x ^ ((1 : ℝ) / 2)⌋₊
  have hM_le : (M : ℝ) ≤ x ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
  have hS_sub : S ⊆ Finset.Icc 1 M := fun d hd => Finset.mem_Icc.mpr ⟨(hS d hd).1, (hS d hd).2.1⟩
  have hrt_all : ∀ d ∈ S, (rho d : ℝ) * (d.divisors.card : ℝ) ≤ Cd ^ 2 * x ^ ((1 : ℝ) / 16) := by
    intro d hd
    rcases hS d hd with ⟨hd1, hd_le, hsqf, hodd⟩
    have hrho_le : (rho d : ℝ) ≤ (d.divisors.card : ℝ) := by
      rw [← fiModelWeight_eq_rho_of_odd_sqf hodd hsqf]
      exact_mod_cast fiModelWeight_le_divisors_card d
    have hd_le_x : (d : ℝ) ≤ x :=
      (by exact_mod_cast hd_le : (d : ℝ) ≤ (M : ℝ)).trans
        (hM_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans
          (le_of_eq (Real.rpow_one x))))
    have htau : (d.divisors.card : ℝ) ≤ Cd * x ^ ((1 : ℝ) / 32) :=
      (hdiv d hd1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_x (by norm_num)) hCd_pos.le)
    calc (rho d : ℝ) * (d.divisors.card : ℝ)
        ≤ (Cd * x ^ ((1 : ℝ) / 32)) * (Cd * x ^ ((1 : ℝ) / 32)) :=
          mul_le_mul (hrho_le.trans htau) htau (Nat.cast_nonneg _) (by positivity)
      _ = Cd ^ 2 * (x ^ ((1 : ℝ) / 32) * x ^ ((1 : ℝ) / 32)) := by ring
      _ = Cd ^ 2 * x ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hpt : ∀ d ∈ S,
      |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x| ≤
        (1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32)) * ((1 : ℝ) / Real.sqrt (d : ℝ)) +
        (10 * Cd ^ 2 * x ^ ((1 : ℝ) / 16) + 4) := by
    intro d hd
    rcases hS d hd with ⟨hd1, _, hsqf, hodd⟩
    have h1 := abs_sum_fiCompWeight_dvd_sub_main_le hx1 hd1 hodd hsqf
    have hrt := hrt_all d hd
    have hterm1 : 36 * ((rho d : ℝ) * (d.divisors.card : ℝ) / Real.sqrt (d : ℝ)) *
          x ^ ((1 : ℝ) / 4) * (Real.log x + 1) ≤
        (1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32)) * ((1 : ℝ) / Real.sqrt (d : ℝ)) := by
      have hpow : x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 32) = x ^ ((11 : ℝ) / 32) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      have hsq_nn : 0 ≤ (1 : ℝ) / Real.sqrt (d : ℝ) := by positivity
      calc 36 * ((rho d : ℝ) * (d.divisors.card : ℝ) / Real.sqrt (d : ℝ)) *
              x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
          = (36 * ((rho d : ℝ) * (d.divisors.card : ℝ)) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1)) *
              ((1 : ℝ) / Real.sqrt (d : ℝ)) := by ring
        _ ≤ (36 * (Cd ^ 2 * x ^ ((1 : ℝ) / 16)) * x ^ ((1 : ℝ) / 4) * (32 * x ^ ((1 : ℝ) / 32))) *
              ((1 : ℝ) / Real.sqrt (d : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hsq_nn
            have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx1]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by norm_num)) (by positivity))
              hlog hlog_nn (by positivity)
        _ = (1152 * Cd ^ 2 * (x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 32))) *
              ((1 : ℝ) / Real.sqrt (d : ℝ)) := by ring
        _ = (1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32)) * ((1 : ℝ) / Real.sqrt (d : ℝ)) := by rw [hpow]
    linarith
  have hsum_sq : ∑ d ∈ S, (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 4) := by
    calc ∑ d ∈ S, (1 : ℝ) / Real.sqrt (d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      _ ≤ 2 * Real.sqrt (M : ℝ) := sum_inv_sqrt_Icc_le M
      _ ≤ 2 * Real.sqrt (x ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM_le) (by norm_num)
      _ = 2 * x ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
  have hcard_S : (S.card : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 : S.card ≤ M := by
      have := Finset.card_le_card hS_sub; rw [Nat.card_Icc] at this; omega
    exact (by exact_mod_cast h1 : (S.card : ℝ) ≤ (M : ℝ)).trans hM_le
  have h1_le : (1 : ℝ) ≤ x ^ ((5 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
  calc ∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x|
      ≤ ∑ d ∈ S, ((1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32)) * ((1 : ℝ) / Real.sqrt (d : ℝ)) +
          (10 * Cd ^ 2 * x ^ ((1 : ℝ) / 16) + 4)) := Finset.sum_le_sum hpt
    _ = (1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32)) * (∑ d ∈ S, (1 : ℝ) / Real.sqrt (d : ℝ)) +
        (S.card : ℝ) * (10 * Cd ^ 2 * x ^ ((1 : ℝ) / 16) + 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32)) * (2 * x ^ ((1 : ℝ) / 4)) +
        x ^ ((1 : ℝ) / 2) * (10 * Cd ^ 2 * x ^ ((1 : ℝ) / 16) + 4) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_sq (show 0 ≤ 1152 * Cd ^ 2 * x ^ ((11 : ℝ) / 32) by positivity)
        have h2 := mul_le_mul_of_nonneg_right hcard_S (by positivity : 0 ≤ 10 * Cd ^ 2 * x ^ ((1 : ℝ) / 16) + 4)
        linarith
    _ = 2304 * Cd ^ 2 * (x ^ ((11 : ℝ) / 32) * x ^ ((1 : ℝ) / 4)) +
        10 * Cd ^ 2 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 16)) + 4 * x ^ ((1 : ℝ) / 2) := by ring
    _ = 2304 * Cd ^ 2 * x ^ ((19 : ℝ) / 32) + 10 * Cd ^ 2 * x ^ ((9 : ℝ) / 16) + 4 * x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    _ ≤ 2304 * Cd ^ 2 * x ^ ((5 : ℝ) / 8) + 10 * Cd ^ 2 * x ^ ((5 : ℝ) / 8) + 4 * x ^ ((5 : ℝ) / 8) := by
        have h1 : x ^ ((19 : ℝ) / 32) ≤ x ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h2 : x ^ ((9 : ℝ) / 16) ≤ x ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h3 : x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        nlinarith [sq_nonneg Cd]
    _ ≤ 5000 * (Cd ^ 2 + 1) * x ^ ((5 : ℝ) / 8) := by
        have : 0 ≤ x ^ ((5 : ℝ) / 8) := by positivity
        nlinarith [sq_nonneg Cd]

/-- Unified short-interval / small-`y` congruence window bound for `fiOddRep` and `fiCompWeight`
simultaneously over any set `S` of odd squarefree moduli `d ≤ ⌊y^(251/500)⌋₊` with `d ≤ ⌊y^(1/2)⌋₊`
(in particular `d ≤ ⌊x^(1/2 - δ)⌋₊`). -/
lemma sum_cong_diff_le_of_typeI_extended
    {C_ext C_cw : ℝ} (hCext : 0 < C_ext) (hCcw : 0 < C_cw)
    {x y : ℝ} (hy16 : 16 ≤ y) (hyx : y ≤ x)
    {S : Finset ℕ}
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ ⌊y ^ ((1 : ℝ) / 2)⌋₊ ∧ Squarefree d ∧ Odd d)
    (hExt_x : ∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x| ≤ C_ext * x ^ ((373 : ℝ) / 500))
    (hExt_y : ∑ d ∈ S, |fiCongCount y d - fiLocalDensity d * fiMainScale y| ≤ C_ext * y ^ ((373 : ℝ) / 500))
    (hCw_x : ∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) -
        fiLocalDensity d * fiMainScale x| ≤ C_cw * x ^ ((5 : ℝ) / 8))
    (hCw_y : ∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / d), fiCompWeight (d * m) -
        fiLocalDensity d * fiMainScale y| ≤ C_cw * y ^ ((5 : ℝ) / 8)) :
    ∑ d ∈ S, ∑ m ∈ Finset.Icc (⌊y⌋₊ / d + 1) (⌊x⌋₊ / d),
        ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) ≤
      2 * (∑ d ∈ S, fiLocalDensity d) * (fiMainScale x - fiMainScale y) +
      2 * C_ext * x ^ ((373 : ℝ) / 500) + 2 * C_cw * x ^ ((5 : ℝ) / 8) := by
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := by linarith
  have hfl_le : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hyx
  have hsplit_fn : ∀ (f : ℕ → ℝ) (d : ℕ), 1 ≤ d →
      ∑ m ∈ Finset.Icc (⌊y⌋₊ / d + 1) (⌊x⌋₊ / d), f (d * m) =
        (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), f (d * m)) -
        (∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / d), f (d * m)) := by
    intro f d _
    have hdiv : ⌊y⌋₊ / d ≤ ⌊x⌋₊ / d := Nat.div_le_div_right hfl_le
    generalize ⌊y⌋₊ / d = a at hdiv ⊢
    generalize ⌊x⌋₊ / d = b at hdiv ⊢
    have hu : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj]; ring
  have hpt : ∀ d ∈ S,
      ∑ m ∈ Finset.Icc (⌊y⌋₊ / d + 1) (⌊x⌋₊ / d), ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) ≤
        2 * fiLocalDensity d * (fiMainScale x - fiMainScale y) +
        |fiCongCount x d - fiLocalDensity d * fiMainScale x| +
        |fiCongCount y d - fiLocalDensity d * fiMainScale y| +
        |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x| +
        |∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale y| := by
    intro d hd
    have hd1 : 1 ≤ d := (hS d hd).1
    rw [Finset.sum_add_distrib,
        hsplit_fn (fun n => (fiOddRep n : ℝ)) d hd1,
        hsplit_fn fiCompWeight d hd1,
        sum_Icc_fiOddRep_eq_fiCongCount x d hd1,
        sum_Icc_fiOddRep_eq_fiCongCount y d hd1]
    have h1 := (abs_le.mp (le_refl |fiCongCount x d - fiLocalDensity d * fiMainScale x|)).2
    have h2 := (abs_le.mp (le_refl |fiCongCount y d - fiLocalDensity d * fiMainScale y|)).1
    have h3 := (abs_le.mp (le_refl |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) -
        fiLocalDensity d * fiMainScale x|)).2
    have h4 := (abs_le.mp (le_refl |∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / d), fiCompWeight (d * m) -
        fiLocalDensity d * fiMainScale y|)).1
    linarith
  have hy373 : y ^ ((373 : ℝ) / 500) ≤ x ^ ((373 : ℝ) / 500) :=
    Real.rpow_le_rpow hy_pos.le hyx (by norm_num)
  have hy58 : y ^ ((5 : ℝ) / 8) ≤ x ^ ((5 : ℝ) / 8) :=
    Real.rpow_le_rpow hy_pos.le hyx (by norm_num)
  calc ∑ d ∈ S, ∑ m ∈ Finset.Icc (⌊y⌋₊ / d + 1) (⌊x⌋₊ / d),
          ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))
      ≤ ∑ d ∈ S, (2 * fiLocalDensity d * (fiMainScale x - fiMainScale y) +
          |fiCongCount x d - fiLocalDensity d * fiMainScale x| +
          |fiCongCount y d - fiLocalDensity d * fiMainScale y| +
          |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x| +
          |∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale y|) :=
        Finset.sum_le_sum hpt
    _ = 2 * (∑ d ∈ S, fiLocalDensity d) * (fiMainScale x - fiMainScale y) +
        (∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) +
        (∑ d ∈ S, |fiCongCount y d - fiLocalDensity d * fiMainScale y|) +
        (∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale x|) +
        (∑ d ∈ S, |∑ m ∈ Finset.Icc 1 (⌊y⌋₊ / d), fiCompWeight (d * m) - fiLocalDensity d * fiMainScale y|) := by
        simp_rw [Finset.sum_add_distrib]
        congr 4
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 2 * (∑ d ∈ S, fiLocalDensity d) * (fiMainScale x - fiMainScale y) +
        2 * C_ext * x ^ ((373 : ℝ) / 500) + 2 * C_cw * x ^ ((5 : ℝ) / 8) := by
        nlinarith [hExt_x, hExt_y, hCw_x, hCw_y, hy373, hy58]

/-! ### Section 2: Dyadic `M`-Splitting from `TypeIIBoxBoundFI` -/

/-- Dyadic `M`-splitting lemma: given a Type II box bound at `(δ, x)` and a single `D`-block
`[D₀, D₁]` (`V ≤ D₀ ≤ D₁ ≤ 2 * D₀`, `D₁ ≤ u`) with `PrimeFactoredCoeff Y D₀ D₁ α` and `|β| ≤ 1`,
summing over `m ∈ [M_cut + 1, M_top]` (`M_cut = ⌊x / (D₁ * (log x)^8)⌋₊`, `M_top = ⌊x⌋₊ / D₁`)
is bounded by `x^(3/4) / (log x)^19`. -/
lemma decoupled_block_of_typeII_box
    {x δ : ℝ} (hx : Real.exp 1600 ≤ x)
    (hBox_x : ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
      ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
      D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
      1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
      D₁ * M₁ ≤ ⌊x⌋₊ →
      x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
      (∀ m, |β m| ≤ 1) →
      |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20)
    {D₀ D₁ : ℕ} {α β : ℕ → ℝ}
    (hD₀_lo : ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀)
    (hD₀₁ : D₀ ≤ D₁) (hD_dy : D₁ ≤ 2 * D₀)
    (hD₁_hi : D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊)
    (hD₁_pos : 1 ≤ D₁)
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hβ : ∀ m, |β m| ≤ 1) :
    |∑ d ∈ Finset.Icc D₀ D₁,
        ∑ m ∈ Finset.Icc (⌊x / ((D₁ : ℝ) * (Real.log x) ^ 8)⌋₊ + 1) (⌊x⌋₊ / D₁),
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
      x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 19 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1600) hx
  have hlog_ge : (1600 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1600) hx; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  set M_lo : ℕ := ⌊x / ((D₁ : ℝ) * (Real.log x) ^ 8)⌋₊ + 1
  set M_hi : ℕ := ⌊x⌋₊ / D₁
  by_cases hemp : M_hi < M_lo
  · have hI : Finset.Icc M_lo M_hi = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hI]; positivity
  push Not at hemp
  set K : ℕ := ⌊Real.log x⌋₊
  set P : ℕ → ℕ := dyadicPt M_lo (M_hi + 1)
  have hP0 : P 0 = M_lo := dyadicPt_zero (by omega)
  have hPK : P K = M_hi + 1 := by
    apply dyadicPt_end_eq
    have hMlo_lb : x / ((D₁ : ℝ) * (Real.log x) ^ 8) < (M_lo : ℝ) := by
      dsimp only [M_lo]; push_cast; exact Nat.lt_floor_add_one _
    have hMhi_ub : (M_hi : ℝ) ≤ x / (D₁ : ℝ) := by
      have hD1_posR : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
      rw [le_div_iff₀ hD1_posR]
      calc (M_hi : ℝ) * (D₁ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
            have := Nat.div_mul_le_self ⌊x⌋₊ D₁; exact_mod_cast this
        _ ≤ x := Nat.floor_le hx_pos.le
    have h2K : (Real.log x) ^ 8 + 2 ≤ (2 : ℝ) ^ K := by
      have hK_ge : Real.log x - 1 ≤ (K : ℝ) := by
        have := Nat.lt_floor_add_one (Real.log x); linarith
      have h2_ge : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 := Real.exp_one_lt_d9
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hexpK : Real.exp ((K : ℝ) / 2) ≤ (2 : ℝ) ^ K := by
        calc Real.exp ((K : ℝ) / 2) = Real.exp ((K : ℝ) * (1 / 2)) := by ring_nf
          _ = (Real.exp (1 / 2 : ℝ)) ^ K := by rw [Real.exp_nat_mul]
          _ ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_pos _).le h2_ge K
      have hsqrt_ge40 : (40 : ℝ) ≤ Real.sqrt (Real.log x) := by
        rw [Real.le_sqrt (by norm_num) hlog_pos.le]; norm_num; linarith
      have hlogL_le : Real.log (Real.log x) ≤ Real.log x / 20 := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)
        have h2 : Real.log (Real.sqrt (Real.log x)) = Real.log (Real.log x) / 2 := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hlog_pos]; ring
        have h3 : 2 * Real.sqrt (Real.log x) ≤ Real.log x / 20 := by
          have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
            Real.mul_self_sqrt hlog_pos.le
          nlinarith
        linarith
      have hL8 : (Real.log x) ^ (8 : ℕ) = Real.exp (8 * Real.log (Real.log x)) := by
        rw [show (8 : ℝ) * Real.log (Real.log x) = ((8 : ℕ) : ℝ) * Real.log (Real.log x) by norm_num,
            Real.exp_nat_mul, Real.exp_log hlog_pos]
      have hL8_ge2 : (2 : ℝ) ≤ (Real.log x) ^ 8 := by
        have : (1 : ℝ) ≤ Real.log x := by linarith
        have : (1600 : ℝ) ^ 8 ≤ (Real.log x) ^ 8 := pow_le_pow_left₀ (by norm_num) hlog_ge 8
        linarith [show (2 : ℝ) ≤ (1600 : ℝ) ^ 8 by norm_num]
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (Real.log x) ^ 8 + 2 ≤ 2 * (Real.log x) ^ 8 := by linarith
        _ ≤ Real.exp 1 * Real.exp (8 * Real.log (Real.log x)) := by
            rw [hL8]; exact mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le
        _ = Real.exp (1 + 8 * Real.log (Real.log x)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((K : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (2 : ℝ) ^ K := hexpK
    have hR : ((M_hi + 1 : ℕ) : ℝ) ≤ (M_lo : ℝ) * (2 : ℝ) ^ K := by
      have h1 : (M_hi : ℝ) ≤ (M_lo : ℝ) * (Real.log x) ^ 8 := by
        have h2 := mul_le_mul_of_nonneg_right hMlo_lb.le (by positivity : 0 ≤ (Real.log x) ^ 8)
        have hD1_ne : (D₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : D₁ ≠ 0)
        have hsimp : x / ((D₁ : ℝ) * (Real.log x) ^ 8) * (Real.log x) ^ 8 = x / (D₁ : ℝ) := by
          field_simp [hD1_ne, hlog_pos.ne']
        linarith
      have hMlo1 : (1 : ℝ) ≤ (M_lo : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_lo)
      push_cast; nlinarith
    exact_mod_cast hR
  -- Split the `m`-sum via `sum_Icc_eq_sum_monotone_blocks`
  have hsplit_m :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M_lo M_hi,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
      ∑ k ∈ Finset.range K,
        ∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)) := by
    have h1 : ∀ d ∈ Finset.Icc D₀ D₁,
        (∑ m ∈ Finset.Icc M_lo M_hi, α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
        ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)) := by
      intro d _
      have h2 := sum_Icc_eq_sum_monotone_blocks P (dyadicPt_mono M_lo (M_hi + 1)) (by rw [hP0]; omega) K
        (fun m => α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)))
      rw [hP0, hPK, Nat.add_sub_cancel] at h2
      exact h2
    calc (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M_lo M_hi,
            α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)))
        = ∑ d ∈ Finset.Icc D₀ D₁, ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
            α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)) := Finset.sum_congr rfl h1
      _ = ∑ k ∈ Finset.range K, ∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
            α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m)) := Finset.sum_comm
  rw [hsplit_m]
  have hper_k : ∀ k ∈ Finset.range K,
      |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20 := by
    intro k _
    by_cases hlt : P k < P (k + 1)
    · have hPk_ge : M_lo ≤ P k := by
        calc M_lo = P 0 := hP0.symm
          _ ≤ P k := dyadicPt_mono _ _ (Nat.zero_le k)
      have hPk1_le : P (k + 1) ≤ M_hi + 1 := min_le_left _ _
      have hstep : P (k + 1) - 1 ≤ 2 * P k := by
        have hst : P (k + 1) ≤ 2 * P k := dyadicPt_step_le M_lo (M_hi + 1) k
        omega
      have hprod_le : D₁ * (P (k + 1) - 1) ≤ ⌊x⌋₊ :=
        (Nat.mul_le_mul_left D₁ (by omega : P (k + 1) - 1 ≤ M_hi)).trans (Nat.mul_div_le ⌊x⌋₊ D₁)
      have hprod_ge : x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (P k : ℝ) := by
        have hMlo_lb : x / ((D₁ : ℝ) * (Real.log x) ^ 8) ≤ (M_lo : ℝ) := by
          dsimp only [M_lo]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
        have hD1_posR : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
        have hD0_ge : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
          have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD_dy
          linarith
        calc x / (2 * (Real.log x) ^ 8)
            = ((D₁ : ℝ) / 2) * (x / ((D₁ : ℝ) * (Real.log x) ^ 8)) := by
              field_simp [hD1_posR.ne', hlog_pos.ne']
          _ ≤ (D₀ : ℝ) * (P k : ℝ) :=
              mul_le_mul hD0_ge (hMlo_lb.trans (by exact_mod_cast hPk_ge)) (by positivity) (by positivity)
      exact hBox_x D₀ D₁ (P k) (P (k + 1) - 1) α β hD₀_lo hD₀₁ hD_dy hD₁_hi
        (by omega) (by omega) hstep hprod_le hprod_ge hα hβ
    · have hPk_ge : 1 ≤ P k := by
        calc 1 ≤ M_lo := by omega
          _ = P 0 := hP0.symm
          _ ≤ P k := dyadicPt_mono _ _ (Nat.zero_le k)
      have hI : Finset.Icc (P k) (P (k + 1) - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hI]; positivity
  calc |∑ k ∈ Finset.range K, ∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))|
      ≤ ∑ k ∈ Finset.range K, |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc (P k) (P (k + 1) - 1),
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range K, (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := Finset.sum_le_sum hper_k
    _ = (K : ℝ) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Real.log x * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hlog_pos.le) (by positivity)
    _ = x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 19 := by field_simp [hlog_pos.ne']

/-! ### Section 3: Unified Single-Block Decoupling Bound -/

/-- Unified single-block decoupling lemma for both `buchstabTerm` and `harmanBoundary`:
on a block `S_blk ⊆ Icc D₀ D₁` with weights `|w d| ≤ 1` and roughness thresholds `q d ∈ [Q₀, Q₁]`,
assuming both `w * 1_{S_blk}` and `1_{S_blk}` satisfy `PrimeFactoredCoeff Y D₀ D₁`, the middle
range `M_lo ≤ m ≤ M_hi` with `isRough (q d) m` is bounded by two Type II box calls plus the
universal `fiCompWeight` roughness upper bound. -/
lemma block_decouple_bound
    {x δ : ℝ} (hx : Real.exp 1600 ≤ x)
    (hBox_x : ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
      ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
      D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
      1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
      D₁ * M₁ ≤ ⌊x⌋₊ →
      x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
      (∀ m, |β m| ≤ 1) →
      |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20)
    {D₀ D₁ Q₀ Q₁ : ℕ} {S_blk : Finset ℕ} {w : ℕ → ℝ} {q : ℕ → ℕ}
    (hD₀_lo : ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀)
    (hD₀₁ : D₀ ≤ D₁) (hD_dy : D₁ ≤ 2 * D₀)
    (hD₁_hi : D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊)
    (hD₁_pos : 1 ≤ D₁)
    (hS_sub : S_blk ⊆ Finset.Icc D₀ D₁)
    (hS_pos : ∀ d ∈ S_blk, 1 ≤ d)
    (hw : ∀ d ∈ S_blk, |w d| ≤ 1)
    (hq : ∀ d ∈ S_blk, Q₀ ≤ q d ∧ q d ≤ Q₁)
    (hQ₀_pos : 1 ≤ Q₀)
    (hα₁ : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁
      (fun d => if d ∈ S_blk then w d else 0))
    (hα₂ : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁
      (fun d => if d ∈ S_blk then 1 else 0)) :
    |∑ d ∈ S_blk, w d *
        ∑ m ∈ (Finset.Icc (⌊x / ((D₁ : ℝ) * (Real.log x) ^ 8)⌋₊ + 1) (⌊x⌋₊ / D₁)).filter
            (isRough (q d)),
          ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
      2 * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 19) +
      800 * x ^ ((3 : ℝ) / 4) *
        (∑ d ∈ S_blk, (fiModelWeight d : ℝ) / (d : ℝ)) *
        (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) := by
  classical
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1600) hx
  set M_lo : ℕ := ⌊x / ((D₁ : ℝ) * (Real.log x) ^ 8)⌋₊ + 1
  set M_hi : ℕ := ⌊x⌋₊ / D₁
  let Δ : ℕ → ℝ := fun n => (fiOddRep n : ℝ) - fiCompWeight n
  let β_main : ℕ → ℝ := fun m => if isRough Q₁ m then 1 else 0
  let P_gap : Finset ℕ := (Finset.Icc Q₀ (Q₁ - 1)).filter Nat.Prime
  let γ : ℕ → ℝ := fun m => if ∃ p ∈ P_gap, p ∣ m then 1 else 0
  -- Step 1: Split each `d ∈ S_blk` inner sum into `isRough Q₁ m` + `(isRough (q d) m ∧ ¬ isRough Q₁ m)`
  have hinner_split : ∀ d ∈ S_blk,
      (∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough (q d)), Δ (d * m)) =
      (∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough Q₁), Δ (d * m)) +
      (∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m)) := by
    intro d hd
    have hdisj : Disjoint
        ((Finset.Icc M_lo M_hi).filter (isRough Q₁))
        ((Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    have hunion : (Finset.Icc M_lo M_hi).filter (isRough (q d)) =
        (Finset.Icc M_lo M_hi).filter (isRough Q₁) ∪
        (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hm, hr⟩
        by_cases hQ : isRough Q₁ m
        · exact Or.inl ⟨hm, hQ⟩
        · exact Or.inr ⟨hm, hr, hQ⟩
      · rintro (⟨hm, hQ⟩ | ⟨hm, hr, _⟩)
        · exact ⟨hm, isRough_mono (hq d hd).2 hQ⟩
        · exact ⟨hm, hr⟩
    rw [hunion, Finset.sum_union hdisj]
  -- Step 2: Main decoupled term ≤ x^(3/4) / (log x)^19
  have hmain_eq :
      (∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough Q₁), Δ (d * m)) =
      ∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M_lo M_hi,
        (if d ∈ S_blk then w d else 0) * β_main m * Δ (d * m) := by
    have h1 : ∀ d ∈ Finset.Icc D₀ D₁,
        (∑ m ∈ Finset.Icc M_lo M_hi, (if d ∈ S_blk then w d else 0) * β_main m * Δ (d * m)) =
        if d ∈ S_blk then w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough Q₁), Δ (d * m) else 0 := by
      intro d _
      by_cases hd : d ∈ S_blk
      · rw [if_pos hd, if_pos hd, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro m _
        dsimp only [β_main]; split_ifs <;> ring
      · rw [if_neg hd, if_neg hd]
        apply Finset.sum_eq_zero; intro m _; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilt : (Finset.Icc D₀ D₁).filter (fun d => d ∈ S_blk) = S_blk := by
      ext d; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hd => hS_sub hd
    rw [hfilt]
  have hmain_bound :
      |∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough Q₁), Δ (d * m)| ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 19 := by
    rw [hmain_eq]
    exact decoupled_block_of_typeII_box hx hBox_x hD₀_lo hD₀₁ hD_dy hD₁_hi hD₁_pos hα₁
      (fun m => by dsimp only [β_main]; split_ifs <;> norm_num)
  -- Step 3: Roughness gap bound via Type II on `(α₂, γ)` + `sum_fiCompWeight_mul_le`
  have hgap_bound :
      |∑ d ∈ S_blk, w d *
          ∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m)| ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 19 +
        800 * x ^ ((3 : ℝ) / 4) *
          (∑ d ∈ S_blk, (fiModelWeight d : ℝ) / (d : ℝ)) *
          (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) := by
    have hgap_le_γ :
        |∑ d ∈ S_blk, w d *
            ∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m)| ≤
        ∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi,
          γ m * ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) := by
      calc |∑ d ∈ S_blk, w d *
              ∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m)|
          ≤ ∑ d ∈ S_blk, |w d *
              ∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi,
              γ m * ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m)) := by
            apply Finset.sum_le_sum; intro d hd
            rw [abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) (hw d hd)).trans ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_filter]
            apply Finset.sum_le_sum; intro m _
            by_cases hm : isRough (q d) m ∧ ¬ isRough Q₁ m
            · rw [if_pos hm]
              -- `¬ isRough Q₁ m` implies `∃ p < Q₁` prime dividing `m`, and `isRough (q d) m` forces `Q₀ ≤ q d ≤ p`
              have hexp : ∃ p ∈ P_gap, p ∣ m := by
                have hnot : ¬ (∀ p < Q₁, p.Prime → ¬ p ∣ m) := hm.2
                push Not at hnot
                rcases hnot with ⟨p, hpQ1, hp_pr, hpm⟩
                have hp_ge : q d ≤ p := by
                  by_contra hlt; push Not at hlt
                  exact hm.1 p hlt hp_pr hpm
                have hp_geQ0 : Q₀ ≤ p := le_trans (hq d hd).1 hp_ge
                refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_geQ0, by omega⟩, hp_pr⟩, hpm⟩
              have hγ1 : γ m = 1 := if_pos hexp
              rw [hγ1, one_mul]
              dsimp only [Δ]
              have h1 : 0 ≤ (fiOddRep (d * m) : ℝ) := Nat.cast_nonneg _
              have h2 : 0 ≤ fiCompWeight (d * m) := fiCompWeight_nonneg _
              rw [abs_le]; constructor <;> linarith
            · rw [if_neg hm]
              have hγ_nn : 0 ≤ γ m := by dsimp only [γ]; split_ifs <;> norm_num
              have h1 : 0 ≤ (fiOddRep (d * m) : ℝ) := Nat.cast_nonneg _
              have h2 : 0 ≤ fiCompWeight (d * m) := fiCompWeight_nonneg _
              positivity
    -- Rewrite `fiOddRep + fiCompWeight = Δ + 2 * fiCompWeight`
    have hrewrite :
        (∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi, γ m * ((fiOddRep (d * m) : ℝ) + fiCompWeight (d * m))) =
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M_lo M_hi,
            (if d ∈ S_blk then (1 : ℝ) else 0) * γ m * Δ (d * m)) +
        2 * (∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi, γ m * fiCompWeight (d * m)) := by
      have hsub1 : (∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi, γ m * Δ (d * m)) =
          ∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M_lo M_hi,
            (if d ∈ S_blk then (1 : ℝ) else 0) * γ m * Δ (d * m) := by
        have h1 : ∀ d ∈ Finset.Icc D₀ D₁,
            (∑ m ∈ Finset.Icc M_lo M_hi, (if d ∈ S_blk then (1 : ℝ) else 0) * γ m * Δ (d * m)) =
            if d ∈ S_blk then ∑ m ∈ Finset.Icc M_lo M_hi, γ m * Δ (d * m) else 0 := by
          intro d _; by_cases hd : d ∈ S_blk
          · rw [if_pos hd, if_pos hd]; apply Finset.sum_congr rfl; intro m _; ring
          · rw [if_neg hd, if_neg hd]; apply Finset.sum_eq_zero; intro m _; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        have hfilt : (Finset.Icc D₀ D₁).filter (fun d => d ∈ S_blk) = S_blk := by
          ext d; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hd => hS_sub hd
        rw [hfilt]
      rw [← hsub1, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; dsimp only [Δ]; ring
    have hbox_γ :
        |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M_lo M_hi,
            (if d ∈ S_blk then (1 : ℝ) else 0) * γ m * Δ (d * m)| ≤
          x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 19 :=
      decoupled_block_of_typeII_box hx hBox_x hD₀_lo hD₀₁ hD_dy hD₁_hi hD₁_pos hα₂
        (fun m => by dsimp only [γ]; split_ifs <;> norm_num)
    -- Bound `∑ d ∈ S_blk, ∑ m ∈ Icc M_lo M_hi, γ m * fiCompWeight (d * m)` via `sum_fiCompWeight_mul_le`
    have hcomp_γ :
        (∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi, γ m * fiCompWeight (d * m)) ≤
          400 * x ^ ((3 : ℝ) / 4) *
            (∑ d ∈ S_blk, (fiModelWeight d : ℝ) / (d : ℝ)) *
            (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) := by
      have hper_d : ∀ d ∈ S_blk,
          (∑ m ∈ Finset.Icc M_lo M_hi, γ m * fiCompWeight (d * m)) ≤
            400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) *
              (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) := by
        intro d hd
        have hd1 : 1 ≤ d := hS_pos d hd
        have hd_le_D1 : d ≤ D₁ := (Finset.mem_Icc.mp (hS_sub hd)).2
        have hMhi_le : M_hi ≤ ⌊x⌋₊ / d := Nat.div_le_div_left hd_le_D1 (by omega)
        have hγ_le_sum : ∀ m : ℕ, γ m ≤ ∑ p ∈ P_gap, if p ∣ m then (1 : ℝ) else 0 := by
          intro m; dsimp only [γ]
          by_cases hex : ∃ p ∈ P_gap, p ∣ m
          · rw [if_pos hex]
            rcases hex with ⟨p₀, hp₀, hp₀m⟩
            calc (1 : ℝ) = (if p₀ ∣ m then (1 : ℝ) else 0) := (if_pos hp₀m).symm
              _ ≤ ∑ p ∈ P_gap, if p ∣ m then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun p => if p ∣ m then (1 : ℝ) else 0)
                    (fun p _ => by split_ifs <;> norm_num) hp₀
          · rw [if_neg hex]
            exact Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num)
        have hstep1 : (∑ m ∈ Finset.Icc M_lo M_hi, γ m * fiCompWeight (d * m)) ≤
            ∑ p ∈ P_gap, ∑ m' ∈ Finset.Icc 1 (⌊x⌋₊ / (d * p)), fiCompWeight ((d * p) * m') := by
          calc (∑ m ∈ Finset.Icc M_lo M_hi, γ m * fiCompWeight (d * m))
              ≤ ∑ m ∈ Finset.Icc M_lo M_hi,
                  (∑ p ∈ P_gap, (if p ∣ m then (1 : ℝ) else 0)) * fiCompWeight (d * m) :=
                Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right (hγ_le_sum m) (fiCompWeight_nonneg _))
            _ = ∑ p ∈ P_gap, ∑ m ∈ Finset.Icc M_lo M_hi,
                  (if p ∣ m then fiCompWeight (d * m) else 0) := by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro p _
                apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
            _ ≤ ∑ p ∈ P_gap, ∑ m' ∈ Finset.Icc 1 (⌊x⌋₊ / (d * p)), fiCompWeight ((d * p) * m') := by
                apply Finset.sum_le_sum; intro p hp
                have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
                rw [← Finset.sum_filter]
                let f : ℕ → ℕ := fun m => m / p
                have hmaps : ∀ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => p ∣ m),
                    f m ∈ Finset.Icc 1 (⌊x⌋₊ / (d * p)) := by
                  intro m hm
                  rcases Finset.mem_filter.mp hm with ⟨hmI, hpm⟩
                  rcases Finset.mem_Icc.mp hmI with ⟨hm_lo, hm_hi⟩
                  have hm1 : 1 ≤ m := by omega
                  have hmp_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp_pr.pos
                  have hdm_le : d * m ≤ ⌊x⌋₊ := by
                    have h1 : d * m ≤ d * (⌊x⌋₊ / d) := Nat.mul_le_mul_left d (le_trans hm_hi hMhi_le)
                    exact h1.trans (Nat.mul_div_le ⌊x⌋₊ d)
                  have hdp_mul : (d * p) * (m / p) = d * m := by
                    rw [mul_assoc, Nat.mul_div_cancel' hpm]
                  have hle_div : m / p ≤ ⌊x⌋₊ / (d * p) :=
                    (Nat.le_div_iff_mul_le (Nat.mul_pos hd1 hp_pr.pos)).mpr (by rw [mul_comm, hdp_mul]; exact hdm_le)
                  exact Finset.mem_Icc.mpr ⟨hmp_pos, hle_div⟩
                have hinj : ∀ a ∈ (Finset.Icc M_lo M_hi).filter (fun m => p ∣ m),
                    ∀ b ∈ (Finset.Icc M_lo M_hi).filter (fun m => p ∣ m), f a = f b → a = b := by
                  intro a ha b hb heq
                  rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
                      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2]
                  dsimp only [f] at heq; rw [heq]
                have heq_img : (∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => p ∣ m), fiCompWeight (d * m)) =
                    ∑ m' ∈ ((Finset.Icc M_lo M_hi).filter (fun m => p ∣ m)).image f, fiCompWeight ((d * p) * m') := by
                  rw [Finset.sum_image hinj]
                  apply Finset.sum_congr rfl; intro m hm
                  dsimp only [f]; rw [mul_assoc, Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
                rw [heq_img]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                  (fun _ _ _ => fiCompWeight_nonneg _)
        have hstep2 : (∑ p ∈ P_gap, ∑ m' ∈ Finset.Icc 1 (⌊x⌋₊ / (d * p)), fiCompWeight ((d * p) * m')) ≤
            400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) *
              (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) := by
          have hfl_rpow : (⌊x⌋₊ : ℝ) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx_pos.le) (by norm_num)
          calc (∑ p ∈ P_gap, ∑ m' ∈ Finset.Icc 1 (⌊x⌋₊ / (d * p)), fiCompWeight ((d * p) * m'))
              ≤ ∑ p ∈ P_gap, (200 * ((fiModelWeight (d * p) : ℝ) / ((d * p : ℕ) : ℝ)) * (⌊x⌋₊ : ℝ) ^ ((3 : ℝ) / 4)) := by
                apply Finset.sum_le_sum; intro p hp
                exact sum_fiCompWeight_mul_le ⌊x⌋₊ (d * p) (Nat.mul_pos hd1 (Finset.mem_filter.mp hp).2.pos)
            _ ≤ ∑ p ∈ P_gap, (400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
                apply Finset.sum_le_sum; intro p hp
                have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
                have hmw_dp : fiModelWeight (d * p) ≤ 2 * fiModelWeight d := by
                  have h1 := fiModelWeight_mul_le d p
                  have h2 : fiModelWeight p ≤ 2 := by rw [fiModelWeight_prime hp_pr]; split_ifs <;> norm_num
                  calc fiModelWeight (d * p) ≤ fiModelWeight d * fiModelWeight p := h1
                    _ ≤ fiModelWeight d * 2 := Nat.mul_le_mul_left _ h2
                    _ = 2 * fiModelWeight d := mul_comm _ _
                have hmw_R : (fiModelWeight (d * p) : ℝ) ≤ 2 * (fiModelWeight d : ℝ) := by exact_mod_cast hmw_dp
                have hcast : ((d * p : ℕ) : ℝ) = (d : ℝ) * (p : ℝ) := Nat.cast_mul d p
                have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
                have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
                calc 200 * ((fiModelWeight (d * p) : ℝ) / ((d * p : ℕ) : ℝ)) * (⌊x⌋₊ : ℝ) ^ ((3 : ℝ) / 4)
                    ≤ 200 * ((2 * (fiModelWeight d : ℝ)) / ((d : ℝ) * (p : ℝ))) * x ^ ((3 : ℝ) / 4) := by
                      rw [hcast]
                      exact mul_le_mul
                        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmw_R (by positivity)) (by norm_num))
                        hfl_rpow (by positivity) (by positivity)
                  _ = 400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by ring
            _ = 400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) *
                  (∑ p ∈ P_gap, (1 : ℝ) / (p : ℝ)) := by rw [← Finset.mul_sum]
            _ ≤ 400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) *
                  (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
                  (by positivity)
        exact hstep1.trans hstep2
      calc (∑ d ∈ S_blk, ∑ m ∈ Finset.Icc M_lo M_hi, γ m * fiCompWeight (d * m))
          ≤ ∑ d ∈ S_blk, (400 * x ^ ((3 : ℝ) / 4) * ((fiModelWeight d : ℝ) / (d : ℝ)) *
              (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ))) := Finset.sum_le_sum hper_d
        _ = 400 * x ^ ((3 : ℝ) / 4) * (∑ d ∈ S_blk, (fiModelWeight d : ℝ) / (d : ℝ)) *
              (∑ p ∈ Finset.Icc Q₀ (Q₁ - 1), (1 : ℝ) / (p : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hbox_le := (abs_le.mp hbox_γ).2
    linarith [hgap_le_γ, hrewrite, hbox_le, hcomp_γ]
  -- Combine Steps 1, 2, 3
  have htotal_split :
      (∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough (q d)), Δ (d * m)) =
      (∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough Q₁), Δ (d * m)) +
      (∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d hd
    rw [hinner_split d hd, mul_add]
  rw [htotal_split]
  have htri := abs_add_le
    (∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough Q₁), Δ (d * m))
    (∑ d ∈ S_blk, w d * ∑ m ∈ (Finset.Icc M_lo M_hi).filter (fun m => isRough (q d) m ∧ ¬ isRough Q₁ m), Δ (d * m))
  linarith

/-! ### Section 4: Master Decoupling Reduction to `TypeIIBoxBoundFI` -/

/-- Helper: splitting `siftedCongSum Δ ⌊x⌋₊ d (q d)` into small `m ≤ M_lo - 1`, middle
`M_lo ≤ m ≤ M_hi`, and hyperbola `M_hi + 1 ≤ m ≤ ⌊x⌋₊ / d`. -/
lemma siftedCongSum_split_three (Δ : ℕ → ℝ) (N d q M_lo M_hi : ℕ)
    (h1 : 1 ≤ M_lo) (h2 : M_lo - 1 ≤ M_hi) (h3 : M_hi ≤ N / d) :
    siftedCongSum Δ N d q =
      (∑ m ∈ (Finset.Icc 1 (M_lo - 1)).filter (isRough q), Δ (d * m)) +
      (∑ m ∈ (Finset.Icc M_lo M_hi).filter (isRough q), Δ (d * m)) +
      (∑ m ∈ (Finset.Icc (M_hi + 1) (N / d)).filter (isRough q), Δ (d * m)) := by
  unfold siftedCongSum
  have hu1 : Finset.Icc 1 (N / d) = Finset.Icc 1 M_hi ∪ Finset.Icc (M_hi + 1) (N / d) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 M_hi) (Finset.Icc (M_hi + 1) (N / d)) := by
    rw [Finset.disjoint_left]; intro m a b; simp only [Finset.mem_Icc] at a b; omega
  have hu2 : Finset.Icc 1 M_hi = Finset.Icc 1 (M_lo - 1) ∪ Finset.Icc M_lo M_hi := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd2 : Disjoint (Finset.Icc 1 (M_lo - 1)) (Finset.Icc M_lo M_hi) := by
    rw [Finset.disjoint_left]; intro m a b; simp only [Finset.mem_Icc] at a b; omega
  rw [hu1, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd1),
      hu2, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd2)]

/-- `fiMainScale x - fiMainScale ((1 - t) * x) ≤ t * x^(3/4)` for `0 ≤ t ≤ 1` and `1 ≤ x`. -/
lemma fiMainScale_sub_le {x t : ℝ} (hx : 1 ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fiMainScale x - fiMainScale ((1 - t) * x) ≤ t * x ^ ((3 : ℝ) / 4) := by
  unfold fiMainScale
  have hx_pos : 0 < x := by linarith
  have h1mt : 1 - t ≤ (1 - t) ^ ((3 : ℝ) / 4) := by
    by_cases ht_eq : t = 1
    · subst ht_eq; simp
    · have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_eq)
      conv_lhs => rw [← Real.rpow_one (1 - t)]
      exact Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) (by norm_num)
  have hmul : ((1 - t) * x) ^ ((3 : ℝ) / 4) = (1 - t) ^ ((3 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) :=
    Real.mul_rpow (by linarith) hx_pos.le
  have hrat : (4 / Real.pi ^ 2) * fiIntegral ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have h2 : fiIntegral ≤ 1 := fiIntegral_le_one
    nlinarith [fiIntegral_pos]
  have hrat_nn : 0 ≤ (4 / Real.pi ^ 2) * fiIntegral := by have := fiIntegral_pos; positivity
  rw [hmul]
  have hdiff : 1 - (1 - t) ^ ((3 : ℝ) / 4) ≤ t := by linarith
  have hdiff_nn : 0 ≤ 1 - (1 - t) ^ ((3 : ℝ) / 4) := by
    have : (1 - t) ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    linarith
  calc (4 / Real.pi ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4) -
        (4 / Real.pi ^ 2) * fiIntegral * ((1 - t) ^ ((3 : ℝ) / 4) * x ^ ((3 : ℝ) / 4))
      = ((4 / Real.pi ^ 2) * fiIntegral) * (1 - (1 - t) ^ ((3 : ℝ) / 4)) * x ^ ((3 : ℝ) / 4) := by ring
    _ ≤ 1 * t * x ^ ((3 : ℝ) / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hrat hdiff hdiff_nn zero_le_one
    _ = t * x ^ ((3 : ℝ) / 4) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
