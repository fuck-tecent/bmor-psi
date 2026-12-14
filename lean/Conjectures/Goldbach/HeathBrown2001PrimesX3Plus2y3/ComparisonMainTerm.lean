import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIDifferenceAssembly
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EulerProductLchi3
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.Part2FromPart1

/-!
# Module 7E: Comparison Main Term, Pure-Mathlib PNT Bridge, and Heath-Brown K=3 Assembly

This module connects the smooth comparison sequence (Modules 7A-7D), the pure-Mathlib
Prime Number Theorem (Chebyshev.tendsto_psi_div_atTop), and the Heath-Brown K = 3
identity decomposition to obtain the master reduction for Parts 1 and 2 of Heath-Brown (2001):

1. Pure-Mathlib PNT bridge: chebyshevPsi X / X -> 1 and smoothCompVonMangoldtSum X Q / X -> 1
   for every squarefree Q.
2. Primorial scaling: exact identity relating compScale N X (primorial Y) * X to
   mainTermConst Y * N^2, and limit as N -> infinity for fixed Y.
3. Comparison difference weight compDiffWeight N Y and explicit Heath-Brown K = 3
   decomposition of vonMangoldtCubicSum N - compScale * smoothCompVonMangoldtSum.
4. Master reduction: convergence of mainTermConst Y -> sigma0 together with an o(N^2)
   bound on the Heath-Brown comparison difference implies Part 1 and Part 2.
-/

namespace HeathBrown2001

open Filter Topology

/-! ## Section 1: Pure-Mathlib PNT Bridge for chebyshevPsi and smoothCompVonMangoldtSum -/

/-- Pure-Mathlib Prime Number Theorem in Chebyshev psi form:
    chebyshevPsi(X) / X -> 1 as X -> infinity. -/
theorem tendsto_chebyshevPsi_div :
    Tendsto (fun X : ℕ => chebyshevPsi X / (X : ℝ)) atTop (nhds 1) := by
  have h := Chebyshev.tendsto_psi_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr (fun X => ?_)
  simp only [Function.comp_apply, Chebyshev.psi, chebyshevPsi, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 X = Finset.Icc 1 X := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hIoc]

/-- Elementary limit: log(X) / X -> 0 as X -> infinity over natural numbers. -/
lemma tendsto_log_div_nat :
    Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |>.congr (fun x => by
      simp [Real.rpow_one])
  have h2 := h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h2.congr (fun X => ?_)
  simp [Function.comp_apply, Real.rpow_one]

/-- For every fixed squarefree Q, the smooth comparison von Mangoldt sum satisfies
    smoothCompVonMangoldtSum(X, Q) / X -> 1 as X -> infinity. -/
theorem tendsto_smoothCompVonMangoldtSum_div {Q : ℕ} (hQ : Squarefree Q) :
    Tendsto (fun X : ℕ => smoothCompVonMangoldtSum X Q / (X : ℝ)) atTop (nhds 1) := by
  have hdiff : Tendsto
      (fun X : ℕ => (smoothCompVonMangoldtSum X Q - chebyshevPsi X) / (X : ℝ))
      atTop (nhds 0) := by
    have hconst : Tendsto
        (fun X : ℕ => (4 * (Q.primeFactors.card : ℝ)) * (Real.log (X : ℝ) / (X : ℝ)))
        atTop (nhds 0) := by
      simpa using tendsto_log_div_nat.const_mul (4 * (Q.primeFactors.card : ℝ))
    have hneg : Tendsto
        (fun X : ℕ => -((4 * (Q.primeFactors.card : ℝ)) * (Real.log (X : ℝ) / (X : ℝ))))
        atTop (nhds 0) := by
      simpa using hconst.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hconst ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have habs := abs_smoothCompVonMangoldtSum_sub_chebyshevPsi_le hX hQ
      have hlo := (abs_le.mp habs).1
      rw [← mul_div_assoc, ← neg_div]
      exact (div_le_div_iff_of_pos_right hX_pos).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have habs := abs_smoothCompVonMangoldtSum_sub_chebyshevPsi_le hX hQ
      have hhi := (abs_le.mp habs).2
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hX_pos).mpr (by linarith)
  have hsum := hdiff.add tendsto_chebyshevPsi_div
  simp only [zero_add] at hsum
  refine hsum.congr (fun X => ?_)
  rw [← add_div, sub_add_cancel]

/-! ## Section 2: Primorial Scaling and Main Term Limit -/

/-- The primorial Q(Y) = prod_{p <= Y, p prime} p. -/
def primorial (Y : ℕ) : ℕ :=
  ∏ p ∈ primeSet Y, p

lemma primorial_pos (Y : ℕ) : 0 < primorial Y := by
  unfold primorial
  exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by have := hp.two_le; omega)
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨q, hqS, hpq⟩ := ih hpS
      exact ⟨q, Finset.mem_insert_of_mem hqS, hpq⟩

lemma squarefree_primorial (Y : ℕ) : Squarefree (primorial Y) := by
  unfold primorial
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hdvd
  have hprime_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      ¬ (p * p ∣ ∏ q ∈ S, q) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ h
      have hle := Nat.le_of_dvd Nat.zero_lt_one h
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    | @insert a S ha ih =>
      intro hS h
      rw [Finset.prod_insert ha] at h
      have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
      have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      by_cases hpa : p = a
      · subst hpa
        have hp_dvd : p ∣ ∏ q ∈ S, q := by
          rcases h with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hk' : p * (∏ q ∈ S, q) = p * (p * k) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos hk'
        obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod hp hp_dvd
        have hq_prime : q.Prime := hS_prime q hqS
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
        exact ha (heq ▸ hqS)
      · have hcop : Nat.Coprime (p * p) a :=
          ((Nat.coprime_primes hp ha_prime).mpr hpa).mul_left
            ((Nat.coprime_primes hp ha_prime).mpr hpa)
        have h' : p * p ∣ ∏ q ∈ S, q := hcop.dvd_of_dvd_mul_left h
        exact ih hS_prime h'
  exact hprime_prod (primeSet Y) (fun q hq => (Finset.mem_filter.mp hq).2) hdvd

lemma primeFactors_primorial (Y : ℕ) : (primorial Y).primeFactors = primeSet Y := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, primorial]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    exact heq ▸ hq
  · intro hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    refine ⟨hprime, Finset.dvd_prod_of_mem _ hp, ?_⟩
    exact ne_of_gt (primorial_pos Y)

/-- The finite-Y main term constant:
    mainTermConst(Y) = (coprimeLatticeDensity 1 / prod_{p <= Y} (1 - 1/p^2)) *
                       prod_{p <= Y} localFactor(p). -/
noncomputable def mainTermConst (Y : ℕ) : ℝ :=
  (coprimeLatticeDensity 1 / ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) *
    (∏ p ∈ primeSet Y, localFactor p)

lemma prod_one_sub_inv_sq_pos (Y : ℕ) :
    0 < ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2) := by
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hlt : 1 / (p : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Exact scaling identity for compScale N X (primorial Y) * X. -/
theorem compScale_mul_X_eq (N X Y : ℕ) (hX : 1 ≤ X) :
    compScale N X (primorial Y) * (X : ℝ) = mainTermConst Y * (N : ℝ) ^ 2 := by
  unfold compScale mainTermConst
  rw [primeFactors_primorial Y]
  have hX_ne : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hE_ne : (∏ p ∈ primeSet Y, compEulerFactor p) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun p _ => compEulerFactor_pos p))
  have hC_ne : (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) ≠ 0 :=
    ne_of_gt (prod_one_sub_inv_sq_pos Y)
  have hbridge : ∏ p ∈ primeSet Y, localFactor p =
      (∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) *
        (∏ p ∈ primeSet Y, compEulerFactor p)⁻¹ :=
    (prod_localFactor_eq_coprime_mul_inv_compEulerFactor (primeSet Y)
      (fun p hp => (Finset.mem_filter.mp hp).2)).symm
  rw [hbridge]
  field_simp [hX_ne, hE_ne, hC_ne]

/-- Expresses mainTermConst(Y) via the L(1, chi_3)^(-1) and eulerCorrection Euler products. -/
theorem mainTermConst_eq_Lchi3_mul (Y : ℕ) :
    mainTermConst Y =
      (coprimeLatticeDensity 1 / ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2)) *
        ((∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) *
          (∏ p ∈ primeSet Y, eulerCorrection p)) := by
  unfold mainTermConst
  congr 1
  rw [← prod_localFactor_eq_coprime_mul_inv_compEulerFactor (primeSet Y)
        (fun p hp => (Finset.mem_filter.mp hp).2)]
  exact prod_comparison_eq_Lchi3_mul_eulerCorrection Y

/-- For every fixed Y, the scaled comparison von Mangoldt sum satisfies
      compScale N (3*N^3) (primorial Y) * smoothCompVonMangoldtSum (3*N^3) (primorial Y) / N^2
        -> mainTermConst(Y)
    as N -> infinity. -/
theorem tendsto_compScale_mul_smoothCompVonMangoldtSum_div_sq (Y : ℕ) :
    Tendsto
      (fun N : ℕ =>
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) / (N : ℝ) ^ 2)
      atTop (nhds (mainTermConst Y)) := by
  have h3N3 : Tendsto (fun N : ℕ => 3 * N ^ 3) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun N hN => ?_⟩
    have h1 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num : 3 ≠ 0) N
    omega
  have hcomp := (tendsto_smoothCompVonMangoldtSum_div (squarefree_primorial Y)).comp h3N3
  have hmul := hcomp.const_mul (mainTermConst Y)
  simp only [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hX1 : 1 ≤ 3 * N ^ 3 := by
    have : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
    omega
  have hX_ne : ((3 * N ^ 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 3 * N ^ 3 ≠ 0 by omega)
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hscale := compScale_mul_X_eq N (3 * N ^ 3) Y hX1
  simp only [Function.comp_apply]
  have hrew : compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) / (N : ℝ) ^ 2 =
      (compScale N (3 * N ^ 3) (primorial Y) * ((3 * N ^ 3 : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
        (smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) / ((3 * N ^ 3 : ℕ) : ℝ)) := by
    field_simp [hX_ne, hN_ne]
  rw [hrew, hscale]
  field_simp [hN_ne]

/-! ## Section 3: Comparison Difference Weight and Heath-Brown K = 3 Expansion -/

/-- The comparison difference weight on [1, 3*N^3]:
    Delta_{N, Y}(n) = cubicRepCount N n - compScale N (3*N^3) (primorial Y) *
                      smoothCompWeight (primorial Y) n. -/
noncomputable def compDiffWeight (N Y n : ℕ) : ℝ :=
  cubicRepCount N n -
    compScale N (3 * N ^ 3) (primorial Y) * smoothCompWeight (primorial Y) n

/-- Exact weighted-sum representation of the difference between vonMangoldtCubicSum N
    and the scaled comparison von Mangoldt sum. -/
theorem vonMangoldtCubicSum_sub_comp_eq_weightedSum (N Y : ℕ) :
    vonMangoldtCubicSum N -
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) =
      weightedSum (3 * N ^ 3) (compDiffWeight N Y) (fun n => ArithmeticFunction.vonMangoldt n) := by
  rw [vonMangoldtCubicSum_eq_weightedSum N]
  unfold smoothCompVonMangoldtSum weightedSum compDiffWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => by ring)

/-- Explicit Heath-Brown K = 3 decomposition of the comparison difference
    for any cutoff z satisfying 3 * N^3 <= z^3 (for instance z = 2 * N). -/
theorem vonMangoldtCubicSum_sub_comp_eq_heathBrown_three {N Y z : ℕ} (hz : 3 * N ^ 3 ≤ z ^ 3) :
    vonMangoldtCubicSum N -
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) =
      3 * weightedSum (3 * N ^ 3) (compDiffWeight N Y)
            (fun n => (logArith * truncMoebius z) n) -
      3 * weightedSum (3 * N ^ 3) (compDiffWeight N Y)
            (fun n => (zetaR * logArith * truncMoebius z ^ 2) n) +
      weightedSum (3 * N ^ 3) (compDiffWeight N Y)
            (fun n => (zetaR ^ 2 * logArith * truncMoebius z ^ 3) n) := by
  rw [vonMangoldtCubicSum_sub_comp_eq_weightedSum N Y]
  rw [weightedSum_vonMangoldt_eq_heathBrown (K := 3) (by norm_num) hz (compDiffWeight N Y)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hc1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  have hc3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
  simp only [Nat.sub_self, pow_zero, one_mul, hc1, hc2, hc3,
    show (2 : ℕ) - 1 = 1 by rfl, show (3 : ℕ) - 1 = 2 by rfl, pow_one]
  ring

/-- The j = 1 Heath-Brown term of the comparison difference expressed as an explicit
    Type I sum over d in [1, z]. -/
theorem j1_diff_term_eq_typeI_sum (N Y z : ℕ) :
    weightedSum (3 * N ^ 3) (compDiffWeight N Y)
      (fun n => (logArith * truncMoebius z) n) =
    ∑ d ∈ Finset.Icc 1 z,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          compDiffWeight N Y n * Real.log ((n / d : ℕ) : ℝ) :=
  weightedSum_logArith_mul_truncMoebius (3 * N ^ 3) z (compDiffWeight N Y)

/-! ## Section 4: Master Asymptotic Assembly (Main Term + Difference -> Part 1 and Part 2) -/

/-- Convergence of the finite Euler product prod_{p <= Y} Lchi3InvEulerFactor p 1 -> L(1, chi_3)^(-1)
    implies convergence of mainTermConst Y -> sigma0. -/
theorem tendsto_mainTermConst_of_Lchi3_euler
    (hL : Tendsto (fun Y : ℕ => ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1)
      atTop (nhds (Lchi3Real 1)⁻¹)) :
    Tendsto mainTermConst atTop (nhds sigma0) := by
  have h1 : Tendsto
      (fun Y : ℕ => coprimeLatticeDensity 1 / ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2))
      atTop (nhds 1) := by
    have hdiv := (tendsto_const_nhds (x := coprimeLatticeDensity 1)).div
      tendsto_prod_one_sub_inv_sq (ne_of_gt coprimeLatticeDensity_one_pos)
    rw [div_self (ne_of_gt coprimeLatticeDensity_one_pos)] at hdiv
    exact hdiv.congr (fun _ => rfl)
  have h2 : Tendsto
      (fun Y : ℕ =>
        (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) *
          (∏ p ∈ primeSet Y, eulerCorrection p))
      atTop (nhds sigma0) := by
    unfold sigma0
    exact hL.mul tendsto_prod_eulerCorrection
  have hprod := h1.mul h2
  simp only [one_mul] at hprod
  refine hprod.congr (fun Y => (mainTermConst_eq_Lchi3_mul Y).symm)

/-- Master von Mangoldt Asymptotic Reduction:
    if mainTermConst Y -> sigma0 as Y -> infinity, and for every delta > 0 and Y0 there exists
    Y >= Y0 such that the comparison difference is eventually <= delta * N^2, then
    vonMangoldtCubicSum N = (sigma0 + o(1)) * N^2. -/
theorem vonMangoldt_asymptotic_of_mainTerm_and_diff
    (hmain : Tendsto mainTermConst atTop (nhds sigma0))
    (hdiff : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |weightedSum (3 * N ^ 3) (compDiffWeight N Y)
          (fun n => ArithmeticFunction.vonMangoldt n)| ≤ δ * (N : ℝ) ^ 2) :
    ∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |vonMangoldtCubicSum N - sigma0 * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2 := by
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  rw [Metric.tendsto_atTop] at hmain
  obtain ⟨Y₀, hY₀⟩ := hmain (δ / 3) hδ3
  obtain ⟨Y, hYY₀, N₁, hN₁3, hN₁⟩ := hdiff (δ / 3) hδ3 Y₀
  have hY_close : |mainTermConst Y - sigma0| < δ / 3 := by
    simpa [Real.dist_eq] using hY₀ Y hYY₀
  have hlim := tendsto_compScale_mul_smoothCompVonMangoldtSum_div_sq Y
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₂, hN₂⟩ := hlim (δ / 3) hδ3
  refine ⟨max N₁ (max N₂ 3), le_trans (le_max_right _ _) (le_max_right _ _), fun N hN => ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge_3 : 3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have h1 : |vonMangoldtCubicSum N -
      compScale N (3 * N ^ 3) (primorial Y) *
        smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y)| ≤ (δ / 3) * (N : ℝ) ^ 2 := by
    rw [vonMangoldtCubicSum_sub_comp_eq_weightedSum N Y]
    exact hN₁ N hN_ge_N₁
  have h2_div : |compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) / (N : ℝ) ^ 2 -
      mainTermConst Y| < δ / 3 := by
    simpa [Real.dist_eq] using hN₂ N hN_ge_N₂
  have h2 : |compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) -
      mainTermConst Y * (N : ℝ) ^ 2| ≤ (δ / 3) * (N : ℝ) ^ 2 := by
    have hrew : compScale N (3 * N ^ 3) (primorial Y) *
        smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) -
        mainTermConst Y * (N : ℝ) ^ 2 =
        (compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) / (N : ℝ) ^ 2 -
          mainTermConst Y) * (N : ℝ) ^ 2 := by
      field_simp [ne_of_gt hNsq_pos]
    rw [hrew, abs_mul, abs_of_pos hNsq_pos]
    exact mul_le_mul_of_nonneg_right h2_div.le hNsq_pos.le
  have h3 : |mainTermConst Y * (N : ℝ) ^ 2 - sigma0 * (N : ℝ) ^ 2| ≤ (δ / 3) * (N : ℝ) ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_pos hNsq_pos]
    exact mul_le_mul_of_nonneg_right hY_close.le hNsq_pos.le
  have hsplit : vonMangoldtCubicSum N - sigma0 * (N : ℝ) ^ 2 =
      (vonMangoldtCubicSum N -
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y)) +
      (compScale N (3 * N ^ 3) (primorial Y) *
        smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) -
        mainTermConst Y * (N : ℝ) ^ 2) +
      (mainTermConst Y * (N : ℝ) ^ 2 - sigma0 * (N : ℝ) ^ 2) := by ring
  rw [hsplit]
  have ht1 := abs_add_le
    ((vonMangoldtCubicSum N -
      compScale N (3 * N ^ 3) (primorial Y) *
        smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y)) +
     (compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) -
      mainTermConst Y * (N : ℝ) ^ 2))
    (mainTermConst Y * (N : ℝ) ^ 2 - sigma0 * (N : ℝ) ^ 2)
  have ht2 := abs_add_le
    (vonMangoldtCubicSum N -
      compScale N (3 * N ^ 3) (primorial Y) *
        smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y))
    (compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y) -
      mainTermConst Y * (N : ℝ) ^ 2)
  linarith

/-- Full Parts 1 and 2 reduction from mainTermConst convergence and the comparison difference bound. -/
theorem part1_and_part2_of_mainTerm_and_diff
    (hmain : Tendsto mainTermConst atTop (nhds sigma0))
    (hdiff : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |weightedSum (3 * N ^ 3) (compDiffWeight N Y)
          (fun n => ArithmeticFunction.vonMangoldt n)| ≤ δ * (N : ℝ) ^ 2) :
    (∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 3 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            |primePairCount N - σ₀ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
              ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) ∧
    (∀ P₀ : ℕ,
      ∃ (p c₁ c₂ c₃ : ℕ),
        P₀ ≤ p ∧ p.Prime ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
        p = c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3) := by
  have hpart1 : ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 3 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            |primePairCount N - σ₀ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
              ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) :=
    ⟨sigma0, sigma0_pos,
      part1_of_vonMangoldt_asymptotic sigma0_pos
        (vonMangoldt_asymptotic_of_mainTerm_and_diff hmain hdiff)⟩
  exact ⟨hpart1, part2_of_part1 hpart1⟩

end HeathBrown2001
