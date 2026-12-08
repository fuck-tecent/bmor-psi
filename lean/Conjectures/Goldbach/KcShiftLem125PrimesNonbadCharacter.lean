import Mathlib
import Main
import Conjectures.Goldbach.KcRadicalLargeConductorPrimes

/-!
Twisted prime sums of a primitive character of conductor larger than one, in a dyadic block.

GRH is a theorem in this library (LFunction_eq_zero_re), so the hypothesis that the character is
not bad is not needed: the smooth explicit formula bound KcRad.smooth_bound gives square root
cancellation for every primitive character, and exp (c L^ζ / 2) beats every power of
exp ((log L)^2).  Regions: PRIME (theta against von Mangoldt for one character), CORE, NUM, MAIN.
-/

namespace KcShift125

open MeasureTheory

/-! ### Region PRIME -/

/-- Only proper prime powers separate the weighted prime sum from the von Mangoldt sum. -/
theorem theta_sub_sharp_same {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (a b : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) (u : ℝ) :
    ‖KcRad.thetaSum ψ a b u - KcRad.sharpSum ψ a b u‖ ≤
      2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have hdiff : KcRad.thetaSum ψ a b u - KcRad.sharpSum ψ a b u =
      ∑ n ∈ Finset.Icc a b,
        ((if n.Prime then ψ (n : ZMod Q) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        ψ (n : ZMod Q) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I))) := by
    unfold KcRad.thetaSum KcRad.sharpSum
    rw [Finset.sum_filter, Finset.sum_sub_distrib]
  rw [hdiff]
  have hsub : Finset.Icc a b ⊆ Finset.Ioc 0 b := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ioc]
    omega
  have hnn : ∀ n ∈ Finset.Ioc 0 b, n ∉ Finset.Icc a b →
      (0 : ℝ) ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
    intro n _ _
    by_cases hp : n.Prime
    · simp [hp]
    · simp only [hp, ite_false]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hterm : ∀ n ∈ Finset.Icc a b,
      ‖(if n.Prime then ψ (n : ZMod Q) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        ψ (n : ZMod Q) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hn0 : 0 < n := by omega
    by_cases hp : n.Prime
    · simp only [hp, ite_true]
      apply le_of_eq
      rw [norm_eq_zero, ArithmeticFunction.vonMangoldt_apply_prime hp]
      ring
    · simp only [hp, ite_false]
      rw [zero_sub, norm_neg, norm_mul, norm_mul, KcRad.pr_norm_twist n hn0 u, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 : ‖ψ (n : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      calc ‖ψ (n : ZMod Q)‖ * ArithmeticFunction.vonMangoldt n
          ≤ 1 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right h1 hΛ
        _ = ArithmeticFunction.vonMangoldt n := one_mul _
  calc ‖∑ n ∈ Finset.Icc a b,
        ((if n.Prime then ψ (n : ZMod Q) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        ψ (n : ZMod Q) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I)))‖
      ≤ ∑ n ∈ Finset.Icc a b, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) :=
        norm_sum_le_of_le _ hterm
    _ ≤ ∑ n ∈ Finset.Ioc 0 b, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        by_cases hp : Nat.Prime n
        · simp [hp]
        · simp [hp]
    _ ≤ 2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) := Chebyshev.psi_sub_theta_le hb1

/-! ### Region CORE -/

/-- The weighted prime sum of a primitive character over [a, x] inside a dyadic block; no
coprimality between the primes and the modulus is needed. -/
theorem theta_bound_prim (C₃ : ℝ)
    (hD3 : ∀ α β δ : ℝ, α ≤ β → 0 < δ →
      (∫ x : ℝ, ‖iteratedDeriv 3 (KcRad.wt α β δ) x‖) ≤ C₃ / δ ^ 2)
    {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive) (hQ : Q ≠ 1)
    (a x : ℕ) (ha : 8 ≤ a) (hax : a ≤ x) (hx2 : (x : ℝ) ≤ 2 * (a : ℝ))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    ‖KcRad.thetaSum ψ a x u‖ ≤
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        (4 * δ * (x : ℝ) + 2) * Real.log (3 * (x : ℝ)) + 4 +
        600 * ((2 + C₃ / δ ^ 2) * Real.exp ((Real.log (x : ℝ) + δ) / 2)) *
          (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) := by
  have hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s h1 h2 h3 => LFunction_eq_zero_re Q ψ s h1 h2 h3
  have ha3 : 3 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have haR : (8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
  have hloga : (3 / 2 : ℝ) ≤ Real.log (a : ℝ) := by
    have h8 : Real.log 8 ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) haR
    have h82 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlogax : Real.log (a : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by linarith) haxR
  have hlogx2 : Real.log (x : ℝ) ≤ Real.log (a : ℝ) + Real.log 2 := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < (x : ℝ)) hx2
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    linarith
  have t1 := theta_sub_sharp_same ψ a x ha1 hax u
  have t2 := KcRad.sharp_sub_smooth ψ a x ha3 hax δ hδ hδ1 u
  have t3 := KcRad.smooth_bound ψ hψ hQ hRH
    (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) (KcRad.wt_contDiff _ _ _)
    (Real.log (a : ℝ) - δ) (Real.log (x : ℝ) + δ) (by linarith) (by linarith)
    (KcRad.wt_tsupport hδ hlogax) u
  have hI0 := KcRad.wt_integral_norm_le (α := Real.log (a : ℝ)) (β := Real.log (x : ℝ)) hδ hlogax
  have hI3 := hD3 (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ hlogax hδ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hLg : 0 ≤ Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6 := by
    have h4 : (1 : ℝ) ≤ 2 * |u| + 4 := by linarith [abs_nonneg u]
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 h4)
    linarith
  have hE : 0 ≤ Real.exp ((Real.log (x : ℝ) + δ) / 2) := Real.exp_nonneg _
  have hI0' : (∫ v : ℝ, ‖KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ v‖) ≤ 2 := by
    have := Real.log_two_lt_d9
    linarith
  have hJ : ((∫ v : ℝ, ‖KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ v‖) +
      ∫ v : ℝ, ‖iteratedDeriv 3 (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) v‖) *
        Real.exp ((Real.log (x : ℝ) + δ) / 2) ≤
      (2 + C₃ / δ ^ 2) * Real.exp ((Real.log (x : ℝ) + δ) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  have hmono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 600)) hLg
  have htri : ‖KcRad.thetaSum ψ a x u‖ ≤
      ‖KcRad.thetaSum ψ a x u - KcRad.sharpSum ψ a x u‖ +
      ‖KcRad.sharpSum ψ a x u -
        KcRad.smoothSum ψ (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u‖ +
      ‖KcRad.smoothSum ψ (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u‖ := by
    have e : KcRad.thetaSum ψ a x u =
        (KcRad.thetaSum ψ a x u - KcRad.sharpSum ψ a x u) +
        (KcRad.sharpSum ψ a x u -
          KcRad.smoothSum ψ (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u) +
        KcRad.smoothSum ψ (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u := by
      ring
    calc ‖KcRad.thetaSum ψ a x u‖ = ‖(KcRad.thetaSum ψ a x u - KcRad.sharpSum ψ a x u) +
        (KcRad.sharpSum ψ a x u -
          KcRad.smoothSum ψ (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u) +
        KcRad.smoothSum ψ (KcRad.wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u‖ := by
          rw [← e]
      _ ≤ _ := norm_add₃_le
  linarith

/-! ### Region NUM -/

/-- Eventual numerical facts in the variable L = log x. -/
theorem num_ev (ζ c K : ℝ) (hζ : 0 < ζ) (hc : 0 < c) (hK : 0 < K) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      64 * L * Real.exp (-(c / 2) * (Real.log L) ^ 2) ≤ 1 ∧
      K * L ≤ Real.exp (c * L ^ ζ / 2) * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 5 := by
  have hden : (0 : ℝ) < 2 + 5 * c / 2 := by positivity
  have hε0 : 0 < (c / 2) / (2 + 5 * c / 2) := by positivity
  have hlim := (isLittleO_log_rpow_rpow_atTop 2 hζ).tendsto_div_nhds_zero
  have he : ∀ᶠ L : ℝ in Filter.atTop,
      (Real.log L) ^ 2 / L ^ ζ < (c / 2) / (2 + 5 * c / 2) := by
    simpa only [Real.rpow_two] using hlim.eventually (gt_mem_nhds hε0)
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 (he.and (Filter.eventually_ge_atTop
    (Real.exp (max (max 1 (Real.log K)) (max (Real.log 64) (4 / c))))))
  refine ⟨max 1 L₁, le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  obtain ⟨h1, h2⟩ := hL₁ L ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hm : max (max 1 (Real.log K)) (max (Real.log 64) (4 / c)) ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have hℓ1 : 1 ≤ Real.log L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hℓK : Real.log K ≤ Real.log L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hℓ64 : Real.log 64 ≤ Real.log L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hℓc : 4 / c ≤ Real.log L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hLζ : 0 < L ^ ζ := Real.rpow_pos_of_pos hL0 ζ
  have h1' : (Real.log L) ^ 2 < (c / 2) / (2 + 5 * c / 2) * L ^ ζ := (div_lt_iff₀ hLζ).mp h1
  have hsq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  constructor
  · have hcℓ : 4 ≤ c * Real.log L := by
      have := (div_le_iff₀ hc).mp hℓc
      linarith
    have hprod : 4 * Real.log L ≤ c * (Real.log L) ^ 2 := by nlinarith
    calc 64 * L * Real.exp (-(c / 2) * (Real.log L) ^ 2)
        = Real.exp (Real.log 64 + Real.log L + -(c / 2) * (Real.log L) ^ 2) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 64),
            Real.exp_log hL0]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · have h3 : (2 + 5 * c / 2) * (Real.log L) ^ 2 ≤ (c / 2) * L ^ ζ := by
      have h := mul_le_mul_of_nonneg_left h1'.le hden.le
      have e : (2 + 5 * c / 2) * ((c / 2) / (2 + 5 * c / 2) * L ^ ζ) = (c / 2) * L ^ ζ := by
        field_simp
      rw [e] at h
      exact h
    calc K * L = Real.exp (Real.log K + Real.log L) := by
          rw [Real.exp_add, Real.exp_log hK, Real.exp_log hL0]
      _ ≤ Real.exp (c * L ^ ζ / 2 + 5 * (-(c / 2) * (Real.log L) ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (c * L ^ ζ / 2) * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 5 := by
          rw [Real.exp_add, ← Real.exp_nat_mul]
          norm_num

/-- The final inequality in abstract variables. -/
theorem alg_final (L E s C₃ : ℝ) (hL : 1 ≤ L) (hE0 : 0 < E) (hE1 : E ≤ 1) (hs : 1 ≤ s)
    (h64 : 64 * L * E ≤ 1)
    (hK : 2 * (20 + 50400 * (2 + C₃)) * L ≤ s * E ^ 5) :
    8 * s * L + 32 * E ^ 2 * s ^ 2 * L + 8 * L + 4 + 50400 * (2 + C₃ / E ^ 4) * s * L ≤
      s ^ 2 * E := by
  have hE4 : 0 < E ^ 4 := by positivity
  have hE4le : E ^ 4 ≤ 1 := pow_le_one₀ hE0.le hE1
  have hsL : 1 ≤ s * L := one_le_mul_of_one_le_of_one_le hs hL
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have key : (8 * s * L + 32 * E ^ 2 * s ^ 2 * L + 8 * L + 4 +
      50400 * (2 + C₃ / E ^ 4) * s * L) * E ^ 4 ≤ (s ^ 2 * E) * E ^ 4 := by
    have e1 : (8 * s * L + 32 * E ^ 2 * s ^ 2 * L + 8 * L + 4 +
        50400 * (2 + C₃ / E ^ 4) * s * L) * E ^ 4 =
        (8 * s * L + 8 * L + 4 + 100800 * s * L) * E ^ 4 + 32 * E ^ 6 * s ^ 2 * L +
          50400 * C₃ * s * L := by
      field_simp
      ring
    rw [e1]
    have a1 : (8 * s * L + 8 * L + 4 + 100800 * s * L) * E ^ 4 ≤
        8 * s * L + 8 * L + 4 + 100800 * s * L :=
      mul_le_of_le_one_right (by positivity) hE4le
    have a2 : 8 * L ≤ 8 * (s * L) := by nlinarith
    have a4 : (20 + 50400 * (2 + C₃)) * (s * L) ≤ s ^ 2 * E ^ 5 / 2 := by
      have h := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ s / 2)
      have e2 : s / 2 * (2 * (20 + 50400 * (2 + C₃)) * L) = (20 + 50400 * (2 + C₃)) * (s * L) := by
        ring
      have e3 : s / 2 * (s * E ^ 5) = s ^ 2 * E ^ 5 / 2 := by ring
      rw [e2, e3] at h
      exact h
    have a5 : 32 * E ^ 6 * s ^ 2 * L ≤ s ^ 2 * E ^ 5 / 2 := by
      have h := mul_le_mul_of_nonneg_left h64 (by positivity : (0 : ℝ) ≤ s ^ 2 * E ^ 5 / 2)
      have e2 : s ^ 2 * E ^ 5 / 2 * (64 * L * E) = 32 * E ^ 6 * s ^ 2 * L := by ring
      rw [e2, mul_one] at h
      exact h
    have e4 : s ^ 2 * E * E ^ 4 = s ^ 2 * E ^ 5 := by ring
    rw [e4]
    nlinarith
  exact le_of_mul_le_mul_right key hE4

/-! ### Region MAIN -/

theorem main125 : (∀ ζ : ℝ, 5 / 6 ≤ ζ → ∀ c : ℝ, 0 < c → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  ∀ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive → 1 < d → (d : ℝ) ≤ x ^ 2 →
    ¬ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * L ^ (-ζ) * (Real.log L) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) →
    ∀ P : ℝ, Real.exp (c * L ^ ζ) ≤ P → P ≤ x →
      ∀ u v : ℝ, P ≤ u → u ≤ v → v ≤ 2 * P →
        ∀ t : ℝ, |t| ≤ 2 * x ^ 3 →
          ‖∑ p ∈ (Finset.Ioc (Nat.floor u) (Nat.floor v)).filter Nat.Prime, χ (p : ZMod d) * (p : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
            P * Real.exp (-(c / 2) * (Real.log L) ^ 2)) := by
  intro ζ hζ c hc
  obtain ⟨C₃, hC3, hD3⟩ := KcRad.wt_deriv3
  obtain ⟨L₀, hL₀, hnum⟩ := num_ev ζ c (2 * (20 + 50400 * (2 + C₃))) (by linarith) hc
    (by positivity)
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx L d inst χ hprim hd hdx _ P hP1 hP2 u v hu huv hv t ht
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hLL : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos L₀) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := hL₀.trans hLL
  obtain ⟨h64, hK⟩ := hnum L hLL
  have hE0 : 0 < Real.exp (-(c / 2) * (Real.log L) ^ 2) := Real.exp_pos _
  have hLE : Real.exp (-(c / 2) * (Real.log L) ^ 2) ≤
      L * Real.exp (-(c / 2) * (Real.log L) ^ 2) := le_mul_of_one_le_left hE0.le hL1
  have hE64 : Real.exp (-(c / 2) * (Real.log L) ^ 2) ≤ 1 / 64 := by linarith only [hLE, h64]
  have hE1 : Real.exp (-(c / 2) * (Real.log L) ^ 2) ≤ 1 := by linarith only [hE64]
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hP1
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP0.le
  have hM : Real.exp (c * L ^ ζ / 2) ≤ Real.sqrt P := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hP1
  have hE5 : (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 5 ≤ 1 := pow_le_one₀ hE0.le hE1
  have hE5pos : 0 < (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 5 := by positivity
  have hKs : 2 * (20 + 50400 * (2 + C₃)) * L ≤
      Real.sqrt P * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 5 :=
    hK.trans (mul_le_mul_of_nonneg_right hM hE5pos.le)
  have hs40 : 40 ≤ Real.sqrt P := by
    have h1 : Real.sqrt P * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 5 ≤ Real.sqrt P :=
      mul_le_of_le_one_right (Real.sqrt_nonneg P) hE5
    have h2 : (40 : ℝ) ≤ 2 * (20 + 50400 * (2 + C₃)) * L :=
      calc (40 : ℝ) ≤ 2 * (20 + 50400 * (2 + C₃)) * 1 := by linarith only [hC3]
        _ ≤ 2 * (20 + 50400 * (2 + C₃)) * L :=
          mul_le_mul_of_nonneg_left hL1 (by linarith only [hC3])
    linarith only [h1, h2, hKs]
  have hP1600 : 1600 ≤ P :=
    calc (1600 : ℝ) = 40 ^ 2 := by norm_num
      _ ≤ Real.sqrt P ^ 2 := pow_le_pow_left₀ (by norm_num) hs40 2
      _ = P := hsq
  have hfin := alg_final L (Real.exp (-(c / 2) * (Real.log L) ^ 2)) (Real.sqrt P) C₃ hL1 hE0 hE1
    (by linarith only [hs40]) h64 hKs
  rw [hsq] at hfin
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hIoc : Finset.Ioc (Nat.floor u) (Nat.floor v) =
      Finset.Icc (Nat.floor u + 1) (Nat.floor v) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hrew : ∑ p ∈ (Finset.Ioc (Nat.floor u) (Nat.floor v)).filter Nat.Prime,
      χ (p : ZMod d) * (p : ℂ) ^ (Complex.I * (t : ℂ)) =
      ∑ p ∈ (Finset.Icc (Nat.floor u + 1) (Nat.floor v)).filter Nat.Prime,
        (χ ((p : ℕ) : ZMod d) : ℂ) * ((p : ℂ) ^ ((t : ℂ) * Complex.I)) := by
    rw [hIoc]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm Complex.I]
  rw [hrew]
  have haP : P < ((Nat.floor u + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one u
    push_cast
    linarith
  have ha8 : 8 ≤ Nat.floor u + 1 := by
    have : (8 : ℝ) ≤ ((Nat.floor u + 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  by_cases hab : Nat.floor u + 1 ≤ Nat.floor v
  swap
  · have hempty : Finset.Icc (Nat.floor u + 1) (Nat.floor v) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.filter_empty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hP0.le hE0.le
  apply KcRad.prime_sum_le_of_theta χ (Nat.floor u + 1) (Nat.floor v) (by omega) hab t
  intro y hay hyb
  have hayR : ((Nat.floor u + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hay
  have hybR : (y : ℝ) ≤ ((Nat.floor v : ℕ) : ℝ) := by exact_mod_cast hyb
  have hbv : ((Nat.floor v : ℕ) : ℝ) ≤ v := Nat.floor_le hv0
  have hy2P : (y : ℝ) ≤ 2 * P := by linarith
  have hyP : P < (y : ℝ) := by linarith
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hd1 : d ≠ 1 := by omega
  have key := theta_bound_prim C₃ hD3 χ hprim hd1 (Nat.floor u + 1) y ha8 hay (by linarith)
    ((Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) (by positivity)
    ((pow_le_pow_left₀ hE0.le hE64 2).trans (by norm_num)) t
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    have h82 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hs0 : 0 < Real.sqrt P := by linarith
  have hy4 : (y : ℝ) ≤ (2 * Real.sqrt P) ^ 2 := by
    rw [mul_pow, hsq]
    linarith only [hy2P, hP0]
  have p1 : Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt P :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hs0], hy4⟩
  have p2 : Real.log (y : ℝ) ≤ 2 * L := by
    have h := Real.log_le_log hy0 (by linarith : (y : ℝ) ≤ 2 * x)
    rw [Real.log_mul (x := 2) (y := x) (by norm_num) hx0.ne'] at h
    have hLx : L = Real.log x := rfl
    linarith only [h, hlog2, hL1, hLx]
  have p3 : Real.log (3 * (y : ℝ)) ≤ 4 * L := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < 3 * (y : ℝ))
      (by linarith : 3 * (y : ℝ) ≤ 8 * x)
    rw [Real.log_mul (x := 8) (y := x) (by norm_num) hx0.ne'] at h
    have hLx : L = Real.log x := rfl
    linarith only [h, hlog8, hL1, hLx]
  have p3' : 0 ≤ Real.log (3 * (y : ℝ)) := Real.log_nonneg (by linarith)
  have p2' : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by linarith)
  have p4 : Real.exp ((Real.log (y : ℝ) + (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) / 2) ≤
      6 * Real.sqrt P := by
    have h4 : Real.log (y : ℝ) ≤ 2 * Real.log (2 * Real.sqrt P) := by
      have h := Real.log_le_log hy0 hy4
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hE2 : (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 ≤ 1 := pow_le_one₀ hE0.le hE1
    calc Real.exp ((Real.log (y : ℝ) + (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) / 2)
        ≤ Real.exp (Real.log (2 * Real.sqrt P) + 1) :=
          Real.exp_le_exp.mpr (by linarith only [h4, hE2])
      _ = 2 * Real.sqrt P * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith only [hs0])]
      _ ≤ 2 * Real.sqrt P * 3 := by
          have := Real.exp_one_lt_d9
          exact mul_le_mul_of_nonneg_left (by linarith only [this]) (by linarith only [hs0])
      _ = 6 * Real.sqrt P := by ring
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have p5 : Real.log ((d : ℝ) * (2 * |t| + 4)) + 6 ≤ 14 * L := by
    have hx3' : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
    have hx2' : (0 : ℝ) ≤ x ^ 2 := by positivity
    have hle : (d : ℝ) * (2 * |t| + 4) ≤ 8 * x ^ 5 := by
      calc (d : ℝ) * (2 * |t| + 4) ≤ x ^ 2 * (8 * x ^ 3) :=
            mul_le_mul hdx (by linarith only [ht, hx3']) (by linarith only [abs_nonneg t]) hx2'
        _ = 8 * x ^ 5 := by ring
    have hpos : (0 : ℝ) < (d : ℝ) * (2 * |t| + 4) := by
      have := abs_nonneg t
      positivity
    have h := Real.log_le_log hpos hle
    rw [Real.log_mul (x := 8) (y := x ^ 5) (by norm_num) (by positivity), Real.log_pow] at h
    push_cast at h
    have hLx : L = Real.log x := rfl
    linarith only [h, hlog8, hL1, hLx]
  have p5' : 0 ≤ Real.log ((d : ℝ) * (2 * |t| + 4)) + 6 := by
    have h4 : (1 : ℝ) ≤ 2 * |t| + 4 := by linarith only [abs_nonneg t]
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hdR h4)
    linarith only [this]
  have hE2pos : 0 < (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 := by positivity
  have hcoef : 0 ≤ 2 + C₃ / ((Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) ^ 2 := by positivity
  have t1 : 2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ 2 * (2 * Real.sqrt P) * (2 * L) :=
    mul_le_mul (by linarith only [p1]) p2 p2' (by linarith only [hs0])
  have t2 : (4 * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 * (y : ℝ) + 2) *
      Real.log (3 * (y : ℝ)) ≤
      (4 * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 * (2 * Real.sqrt P ^ 2) + 2) * (4 * L) := by
    refine mul_le_mul ?_ p3 p3' (by positivity)
    rw [hsq]
    have h := mul_le_mul_of_nonneg_left hy2P
      (by positivity : (0 : ℝ) ≤ 4 * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2)
    linarith only [h]
  have t3 : 600 * ((2 + C₃ / ((Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) ^ 2) *
      Real.exp ((Real.log (y : ℝ) + (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) / 2)) *
        (Real.log ((d : ℝ) * (2 * |t| + 4)) + 6) ≤
      600 * ((2 + C₃ / ((Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) ^ 2) *
        (6 * Real.sqrt P)) * (14 * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p4 hcoef) (by norm_num))
      p5 p5' (by positivity)
  have hpw : ((Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2) ^ 2 =
      (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 4 := by ring
  rw [hpw] at t3 key
  rw [hsq] at t2
  have hfin' : 2 * (2 * Real.sqrt P) * (2 * L) +
      (4 * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 * (2 * P) + 2) * (4 * L) + 4 +
      600 * ((2 + C₃ / (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 4) * (6 * Real.sqrt P)) *
        (14 * L) ≤ P * Real.exp (-(c / 2) * (Real.log L) ^ 2) := by
    have e : 2 * (2 * Real.sqrt P) * (2 * L) +
        (4 * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 * (2 * P) + 2) * (4 * L) + 4 +
        600 * ((2 + C₃ / (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 4) * (6 * Real.sqrt P)) *
          (14 * L) =
        8 * Real.sqrt P * L + 32 * (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 2 * P * L +
          8 * L + 4 +
          50400 * (2 + C₃ / (Real.exp (-(c / 2) * (Real.log L) ^ 2)) ^ 4) * Real.sqrt P * L := by
      ring
    rw [e]
    exact hfin
  linarith only [key, t1, t2, t3, hfin']

end KcShift125

theorem Conjectures.Goldbach.KcShiftLem125PrimesNonbadCharacter : (∀ ζ : ℝ, 5 / 6 ≤ ζ → ∀ c : ℝ, 0 < c → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  ∀ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive → 1 < d → (d : ℝ) ≤ x ^ 2 →
    ¬ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * L ^ (-ζ) * (Real.log L) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) →
    ∀ P : ℝ, Real.exp (c * L ^ ζ) ≤ P → P ≤ x →
      ∀ u v : ℝ, P ≤ u → u ≤ v → v ≤ 2 * P →
        ∀ t : ℝ, |t| ≤ 2 * x ^ 3 →
          ‖∑ p ∈ (Finset.Ioc (Nat.floor u) (Nat.floor v)).filter Nat.Prime, χ (p : ZMod d) * (p : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
            P * Real.exp (-(c / 2) * (Real.log L) ^ 2)) := by
  exact KcShift125.main125
