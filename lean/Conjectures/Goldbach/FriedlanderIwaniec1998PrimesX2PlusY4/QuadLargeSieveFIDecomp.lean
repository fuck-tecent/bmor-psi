import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIAnalytic
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Filter Topology MeasureTheory

/-!
# Heath-Brown (1995) Quadratic Large Sieve — Cubic Decay & Three-Scale Poisson Decomposition

Provides:
1. `norm_psiC_le_min_inv_cube` and `wSixHat_jac_C2_bound_cube`: cubic decay `C^2([0, 2])` bound
   `120000 * min 1 (α ^ 3)⁻¹` for `t ↦ wSixHat_jac u (α * exp(-t))`.
2. Definitions `wSixHatSqErr`, `wSixOddSqErr`, `M3TailTerm`, `M3ErrTerm`, `M4ErrTerm`.
3. Arithmetic helpers: `moebius_coprime_indicator_complex`, `sum_divisors_mul_coprime`,
   `nat_pos_unique_two_sqf_sq`, `nat_odd_unique_sqf_sq`, `pairK0_invol`.
4. `summable_wSixHat_jac_sqf_sq`, `summable_wSixHat_jac_sq`, and `poisson_oddSqf_three_scales`.
-/

/-! ## Section 1: Cubic-decay `C^2([0, 2])` bound for `wSixHat_jac` -/

/-- For `k ≥ 6` and `v > 0`, `‖psiC k v‖ ≤ min 1 (v ^ 3)⁻¹`. -/
lemma norm_psiC_le_min_inv_cube {k : ℕ} (hk : 6 ≤ k) {v : ℝ} (hv : 0 < v) :
    ‖psiC k v‖ ≤ min 1 (v ^ 3)⁻¹ := by
  rw [norm_psiC_eq]
  have h1v : (1 : ℝ) ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg v]
  have h1v_pos : (0 : ℝ) < 1 + v ^ 2 := by linarith
  have hle1 : (1 + v ^ 2) ^ (-(k : ℝ) / 2) ≤ 1 := by
    have hexp : -(k : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1v hexp
  refine le_min hle1 ?_
  by_cases hv1 : v ≤ 1
  · have hv3_le1 : v ^ 3 ≤ 1 := pow_le_one₀ hv.le hv1
    have hinv_ge1 : (1 : ℝ) ≤ (v ^ 3)⁻¹ := (one_le_inv₀ (pow_pos hv 3)).mpr hv3_le1
    exact hle1.trans hinv_ge1
  · push Not at hv1
    have hneg_le : -(k : ℝ) / 2 ≤ (-3 : ℝ) := by
      have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : (1 + v ^ 2) ^ (-(k : ℝ) / 2) ≤ (1 + v ^ 2) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1v hneg_le
    have h2 : (1 + v ^ 2) ^ (-3 : ℝ) = ((1 + v ^ 2) ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1v_pos.le, Real.rpow_natCast]
    have hv3_le : v ^ 3 ≤ (1 + v ^ 2) ^ 3 := by
      have hv_le : v ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (v - 1)]
      exact pow_le_pow_left₀ hv.le hv_le 3
    rw [h2] at h1
    exact h1.trans (inv_anti₀ (pow_pos hv 3) hv3_le)

/-- Cubic-decay `C^2([0, 2])` bound for `t ↦ wSixHat_jac u (α * exp(-t))`. -/
theorem wSixHat_jac_C2_bound_cube (u : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ F' F'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (fun s => wSixHat_jac u (α * Real.exp (-s))) (F' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t) ∧
      ContinuousOn F'' (Set.Icc (0 : ℝ) 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2,
        |wSixHat_jac u (α * Real.exp (-t))| ≤ 120000 * min 1 (α ^ 3)⁻¹ ∧
        |F' t| ≤ 120000 * min 1 (α ^ 3)⁻¹ ∧
        |F'' t| ≤ 120000 * min 1 (α ^ 3)⁻¹) := by
  let c : ℝ := 1440 / (2 * Real.pi) ^ 7
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_one (by positivity)]
    exact (by norm_num : (1440 : ℝ) ≤ 6 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hpi 7)
  let L : ℂ →L[ℝ] ℝ := if u % 4 = 1 then Complex.reCLM else -Complex.imCLM
  have hL_norm : ‖L‖ ≤ 1 := by
    dsimp only [L]; split_ifs
    · exact Complex.reCLM_norm.le
    · rw [norm_neg]; exact Complex.imCLM_norm.le
  have hF_eq : ∀ s : ℝ, wSixHat_jac u (α * Real.exp (-s)) = c * L (psiC 7 (α * Real.exp (-s))) := by
    intro s; unfold wSixHat_jac; dsimp only [c, L]
    split_ifs
    · rw [wSixHat_even_eq_psiC]; rfl
    · rw [wSixHat_odd_eq_psiC]; simp [neg_mul]
  let F' : ℝ → ℝ := fun s => c * L (7 * (psiC 7 (α * Real.exp (-s)) - psiC 8 (α * Real.exp (-s))))
  let F'' : ℝ → ℝ := fun s => c * L (49 * psiC 7 (α * Real.exp (-s)) - 105 * psiC 8 (α * Real.exp (-s)) +
    56 * psiC 9 (α * Real.exp (-s)))
  refine ⟨F', F'', ?_, ?_, ?_, ?_⟩
  · intro t _
    have h1 := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_psiC_exp 7 α t)
    have h2 := h1.const_mul c
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall (fun s => (hF_eq s)))).congr_deriv ?_
    dsimp only [F']; simp
  · intro t _
    have hd7 := hasDerivAt_psiC_exp 7 α t
    have hd8 := hasDerivAt_psiC_exp 8 α t
    have hsub : HasDerivAt (fun s => (7 : ℂ) * (psiC 7 (α * Real.exp (-s)) - psiC 8 (α * Real.exp (-s))))
        (49 * psiC 7 (α * Real.exp (-t)) - 105 * psiC 8 (α * Real.exp (-t)) + 56 * psiC 9 (α * Real.exp (-t))) t :=
      ((hd7.sub hd8).const_mul (7 : ℂ)).congr_deriv (by push_cast; ring)
    exact (L.hasFDerivAt.comp_hasDerivAt t hsub).const_mul c
  · have hcont_psi : ∀ k : ℕ, Continuous (fun s : ℝ => psiC k (α * Real.exp (-s))) := fun k => by
      unfold psiC
      exact ((continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))))).pow k).inv₀
        (fun s => pow_ne_zero k (one_add_I_mul_ne_zero _))
    exact (continuous_const.mul (L.continuous.comp (((continuous_const.mul (hcont_psi 7)).sub
      (continuous_const.mul (hcont_psi 8))).add (continuous_const.mul (hcont_psi 9))))).continuousOn
  · intro t ht
    have hpsi_bd : ∀ k : ℕ, 7 ≤ k → ‖psiC k (α * Real.exp (-t))‖ ≤ 500 * min 1 (α ^ 3)⁻¹ := by
      intro k hk
      have hv_pos : 0 < α * Real.exp (-t) := mul_pos hα (Real.exp_pos _)
      have h1 := norm_psiC_le_min_inv_cube (by omega : 6 ≤ k) hv_pos
      have hexp3_ge1 : (1 : ℝ) ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith [ht.1])
      have hexp3_le : Real.exp (3 * t) ≤ 500 := by
        have h6 : Real.exp (3 * t) ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith [ht.2])
        have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        have hpow : (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 6
        calc Real.exp (3 * t) ≤ Real.exp 6 := h6
          _ = (Real.exp 1) ^ 6 := he6
          _ ≤ (2.72 : ℝ) ^ 6 := hpow
          _ ≤ 500 := by norm_num
      have hinv_eq : ((α * Real.exp (-t)) ^ 3)⁻¹ = Real.exp (3 * t) * (α ^ 3)⁻¹ := by
        rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
      rw [hinv_eq] at h1
      have hmin_le : min 1 (Real.exp (3 * t) * (α ^ 3)⁻¹) ≤ Real.exp (3 * t) * min 1 (α ^ 3)⁻¹ := by
        rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one]
        exact min_le_min hexp3_ge1 le_rfl
      exact h1.trans (hmin_le.trans (mul_le_mul_of_nonneg_right hexp3_le (le_min zero_le_one (by positivity))))
    have hL_le : ∀ z : ℂ, |c * L z| ≤ ‖z‖ := fun z => by
      rw [abs_mul, abs_of_pos hc_pos]
      have h1 : |L z| ≤ ‖L‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm z
      calc c * |L z| ≤ 1 * (1 * ‖z‖) :=
            mul_le_mul hc_le1 (h1.trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg z)))
              (abs_nonneg _) zero_le_one
        _ = ‖z‖ := by ring
    have h7 := hpsi_bd 7 le_rfl
    have h8 := hpsi_bd 8 (by norm_num)
    have h9 := hpsi_bd 9 (by norm_num)
    have hM_nn : 0 ≤ min 1 (α ^ 3)⁻¹ := le_min zero_le_one (by positivity)
    set z7 := psiC 7 (α * Real.exp (-t))
    set z8 := psiC 8 (α * Real.exp (-t))
    set z9 := psiC 9 (α * Real.exp (-t))
    refine ⟨?_, ?_, ?_⟩
    · rw [hF_eq t]; exact (hL_le z7).trans (by linarith)
    · dsimp only [F']
      have hbd1 : ‖(7 : ℂ) * (z7 - z8)‖ ≤ 7 * (‖z7‖ + ‖z8‖) := by
        rw [norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (norm_sub_le z7 z8) (by norm_num)
      exact (hL_le _).trans (by linarith)
    · dsimp only [F'']
      have hbd2 : ‖(49 : ℂ) * z7 - (105 : ℂ) * z8 + (56 : ℂ) * z9‖ ≤ 49 * ‖z7‖ + 105 * ‖z8‖ + 56 * ‖z9‖ := by
        have ha := norm_add_le ((49 : ℂ) * z7 - (105 : ℂ) * z8) ((56 : ℂ) * z9)
        have hb := norm_sub_le ((49 : ℂ) * z7) ((105 : ℂ) * z8)
        simp only [norm_mul, Complex.norm_ofNat] at ha hb
        linarith
      exact (hL_le _).trans (by linarith)

/-! ## Section 2: Decomposition definitions & arithmetic bijections -/

/-- The `s`-sum minus integral error for `wSixHat_jac`. -/
noncomputable def wSixHatSqErr (u : ℕ) (β : ℝ) : ℝ :=
  (∑' s : ℕ, wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2)) -
    (Real.sqrt β)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2)

/-- The odd-`r` sum minus integral error for `wSix`. -/
noncomputable def wSixOddSqErr (β : ℝ) : ℝ :=
  (∑' r : ℕ, if Odd r then wSix (β * (r : ℝ) ^ 2) else 0) -
    (1 / (2 * Real.sqrt β)) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2)

/-- `M₃` tail (`m₀ > K`) for fixed `g`, `M`, `K`, and off-diagonal coprime pair `(u₁, u₂)`. -/
noncomputable def M3TailTerm (g M K u₁ u₂ : ℕ) : ℂ :=
  let u := u₁ * u₂
  ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
    (((M : ℝ) / (d : ℝ) / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
    ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
      (jacobiSym (m₀ : ℤ) u : ℂ) *
        ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ((1 / 2 : ℂ) * (∑' s : ℕ,
                (wSixHat_jac u (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ)) +
             (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ,
                (wSixHat_jac u (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ)) -
             ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ,
                (wSixHat_jac u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ)))
    else 0

/-- `M₃` error (`m₀ ≤ K`) for fixed `g`, `M`, `K`, and off-diagonal coprime pair `(u₁, u₂)`. -/
noncomputable def M3ErrTerm (g M K u₁ u₂ : ℕ) : ℂ :=
  let u := u₁ * u₂
  ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
    (((M : ℝ) / (d : ℝ) / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
    ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
      ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
              ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ) +
           (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
              ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ) -
           ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
              ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ))

/-- `M₄` error (`m₀ ≤ K`) for fixed `g`, `M`, `K`, and off-diagonal coprime pair `(u₁, u₂)`. -/
noncomputable def M4ErrTerm (g M K u₁ u₂ : ℕ) : ℂ :=
  let u := u₁ * u₂
  ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), (jacobiSym (m₀ : ℤ) u : ℂ) *
    ∑ e₀ ∈ g.divisors, ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
      (ArithmeticFunction.moebius e₀ : ℂ) * (ArithmeticFunction.moebius e₁ : ℂ) *
        (ArithmeticFunction.moebius e₂ : ℂ) *
        (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)

/-- Möbius indicator of coprimality in `ℂ`: `∑_{e ∣ n, e ∣ k} μ(e) = if Coprime k n then 1 else 0`. -/
lemma moebius_coprime_indicator_complex {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (∑ e ∈ n.divisors, if e ∣ k then (ArithmeticFunction.moebius e : ℂ) else 0) =
      if Nat.Coprime k n then 1 else 0 := by
  have hZ : (∑ e ∈ n.divisors, if e ∣ k then ArithmeticFunction.moebius e else 0) =
      if Nat.Coprime k n then (1 : ℤ) else 0 := by
    have hfilt : (∑ e ∈ n.divisors, if e ∣ k then ArithmeticFunction.moebius e else 0) =
        ∑ e ∈ (Nat.gcd k n).divisors, ArithmeticFunction.moebius e := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hg_ne : Nat.gcd k n ≠ 0 := (Nat.gcd_pos_of_pos_left n hk).ne'
      exact ⟨fun ⟨⟨he_n, _⟩, he_k⟩ => ⟨⟨he_k, he_n⟩, hg_ne⟩,
             fun ⟨⟨he_k, he_n⟩, _⟩ => ⟨⟨he_n, hn.ne'⟩, he_k⟩⟩
    rw [hfilt]
    have hg_pos : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_left n hk
    have hconv : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (Nat.gcd k n) =
        ∑ e ∈ (Nat.gcd k n).divisors, ArithmeticFunction.moebius e := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      apply Finset.sum_congr rfl; intro e he
      have hne0 : Nat.gcd k n / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors he))
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hg_pos)).ne'
      simp [ArithmeticFunction.zeta_apply, hne0]
    rw [← hconv, ArithmeticFunction.moebius_mul_coe_zeta]
    by_cases hcop : Nat.Coprime k n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), hcop.gcd_eq_one]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
      have hne1 : Nat.gcd k n ≠ 1 := fun h1 => hcop (Nat.coprime_iff_gcd_eq_one.mpr h1)
      exact ArithmeticFunction.one_apply_ne hne1
  have hC := congr_arg (Int.cast : ℤ → ℂ) hZ
  push_cast at hC
  simpa only [apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, Int.cast_one] using hC

/-- Factoring a divisor sum over a coprime product `a * b` into a double sum over `a.divisors` and `b.divisors`. -/
lemma sum_divisors_mul_coprime {R : Type*} [AddCommMonoid R] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (f : ℕ → R) :
    (∑ e ∈ (a * b).divisors, f e) = ∑ e₁ ∈ a.divisors, ∑ e₂ ∈ b.divisors, f (e₁ * e₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun e _ => (Nat.gcd e a, Nat.gcd e b)) ?_ ?_ ?_ ?_
  · intro e _
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right e a, ha.ne'⟩, ⟨Nat.gcd_dvd_right e b, hb.ne'⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have hsplit : ∀ d ∈ (a * b).divisors, d = Nat.gcd d a * Nat.gcd d b := fun d hd => by
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      have hc := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      apply Nat.dvd_antisymm
      · have h1 : d ∣ Nat.gcd d a * b := by
          have h2 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hd_dvd
          rwa [Nat.gcd_mul_right] at h2
        have h2 : d ∣ Nat.gcd (Nat.gcd d a * d) (Nat.gcd d a * b) := Nat.dvd_gcd (dvd_mul_left d _) h1
        rwa [Nat.gcd_mul_left] at h2
      · exact hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    dsimp only at h1 h2
    rw [hsplit d₁ hd₁, hsplit d₂ hd₂, h1, h2]
  · rintro ⟨e₁, e₂⟩ he
    simp only [Finset.mem_product, Nat.mem_divisors] at he
    refine ⟨e₁ * e₂, Nat.mem_divisors.mpr ⟨mul_dvd_mul he.1.1 he.2.1, (mul_pos ha hb).ne'⟩, ?_⟩
    have hc1 : Nat.Coprime e₂ a := (hcop.coprime_dvd_right he.2.1).symm
    have hc2 : Nat.Coprime e₁ b := hcop.coprime_dvd_left he.1.1
    ext
    · dsimp only; rw [Nat.Coprime.gcd_mul_right_cancel e₁ hc1, Nat.gcd_eq_left he.1.1]
    · dsimp only; rw [Nat.Coprime.gcd_mul_left_cancel e₂ hc2, Nat.gcd_eq_left he.2.1]
  · intro e he
    have he_dvd : e ∣ a * b := Nat.dvd_of_mem_divisors he
    have hc := (hcop.coprime_dvd_left (Nat.gcd_dvd_right e a)).coprime_dvd_right (Nat.gcd_dvd_right e b)
    have hsplit : e = Nat.gcd e a * Nat.gcd e b := by
      apply Nat.dvd_antisymm
      · have h1 : e ∣ Nat.gcd e a * b := by
          have h2 : e ∣ Nat.gcd (e * b) (a * b) := Nat.dvd_gcd (dvd_mul_right e b) he_dvd
          rwa [Nat.gcd_mul_right] at h2
        have h2 : e ∣ Nat.gcd (Nat.gcd e a * e) (Nat.gcd e a * b) := Nat.dvd_gcd (dvd_mul_left e _) h1
        rwa [Nat.gcd_mul_left] at h2
      · exact hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left e a) (Nat.gcd_dvd_left e b)
    conv_lhs => rw [hsplit]

/-- Every positive integer `k` decomposes uniquely as `k = (if b then 2 else 1) * k₀ * (s + 1)^2`
with `b : Bool`, `k₀` odd squarefree, and `s : ℕ`. -/
lemma nat_pos_unique_two_sqf_sq {k : ℕ} (hk : 0 < k) :
    ∃! t : Bool × ℕ × ℕ,
      Odd t.2.1 ∧ Squarefree t.2.1 ∧ k = (if t.1 then 2 else 1) * t.2.1 * (t.2.2 + 1) ^ 2 := by
  set v := k.factorization 2
  set k_odd := k / 2 ^ v
  have h2v_dvd : 2 ^ v ∣ k := Nat.ordProj_dvd k 2
  have hk_eq : k = 2 ^ v * k_odd := (Nat.mul_div_cancel' h2v_dvd).symm
  have hk_odd_pos : 0 < k_odd := Nat.div_pos (Nat.le_of_dvd hk h2v_dvd) (pow_pos (by norm_num) v)
  have hk_odd : Odd k_odd := by
    rw [Nat.odd_iff]; by_contra h
    have h2 : 2 ∣ k_odd := by omega
    have hpow_dvd : 2 ^ (v + 1) ∣ k := by rw [hk_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ v) h2
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp hpow_dvd
    omega
  obtain ⟨r, hr_eq⟩ := eq_sqfCore_mul_sq hk_odd_pos
  set k₀ := sqfCore k_odd
  have hk0_pos : 0 < k₀ := by
    by_contra h0; have : k₀ = 0 := by omega
    rw [this, zero_mul] at hr_eq; omega
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, zero_pow (by norm_num), mul_zero] at hr_eq; omega
  have hk0_odd : Odd k₀ := by
    rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ k₀ := by omega
    have : 2 ∣ k_odd := by rw [hr_eq]; exact dvd_mul_of_dvd_left h2 _
    rcases hk_odd with ⟨t, ht⟩; rcases this with ⟨u, hu⟩; omega
  have hk0_sqf : Squarefree k₀ := by
    unfold k₀ sqfCore
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hprod_sqf : ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) → Squarefree (∏ q ∈ S, q) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hpr
        rw [Finset.prod_insert ha]
        have ha_pr := hpr a (Finset.mem_insert_self a s)
        have hs_sqf := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right (fun q hq => ?_)
          have hq_pr := hpr q (Finset.mem_insert_of_mem hq)
          have hne : a ≠ q := fun h => ha (h ▸ hq)
          exact (ha_pr.coprime_iff_not_dvd).mpr (fun hd => hne ((hq_pr.eq_one_or_self_of_dvd a hd).resolve_left ha_pr.ne_one))
        exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, hs_sqf⟩
    have hsq := hprod_sqf (k_odd.primeFactors.filter (fun q => Odd (k_odd.factorization q)))
      (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1)
    exact hp.not_isUnit (hsq p hpp)
  set s := 2 ^ (v / 2) * r - 1
  have hs1 : s + 1 = 2 ^ (v / 2) * r := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by norm_num) _) hr_pos)
  set b : Bool := decide (v % 2 = 1)
  have hrep : k = (if b then 2 else 1) * k₀ * (s + 1) ^ 2 := by
    rw [hs1, hk_eq, hr_eq]
    have hv_decomp : 2 ^ v = (if b then 2 else 1) * (2 ^ (v / 2)) ^ 2 := by
      dsimp only [b]
      by_cases hodd : v % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [← pow_mul]; congr 1; omega
    rw [hv_decomp]; ring
  refine ⟨(b, k₀, s), ⟨hk0_odd, hk0_sqf, hrep⟩, ?_⟩
  rintro ⟨b', k₀', s'⟩ ⟨hk0'_odd, hk0'_sqf, hrep'⟩
  have hk0'_pos : 0 < k₀' := by rcases hk0'_odd with ⟨t, rfl⟩; omega
  have h2b_pos : ∀ c : Bool, 0 < (if c then 2 else 1) := fun c => by cases c <;> decide
  have hfac_eq : ∀ p : ℕ, ((if b' then 2 else 1) * k₀' * (s' + 1) ^ 2).factorization p =
      ((if b then 2 else 1) * k₀ * (s + 1) ^ 2).factorization p := fun p => by
    rw [← hrep', ← hrep]
  have hval_sqf : ∀ n : ℕ, 0 < n → Squarefree n → ∀ p, Nat.Prime p → n.factorization p ≤ 1 := fun n hn hsq p hp => by
    by_contra hgt; push Not at hgt
    have hp2 : p * p ∣ n := by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr hgt
    exact hp.not_isUnit (hsq p hp2)
  have hb_eq : b' = b := by
    have h2 := hfac_eq 2
    rw [Nat.factorization_mul (mul_pos (h2b_pos b') hk0'_pos).ne' (pow_ne_zero 2 (Nat.succ_ne_zero s')),
      Nat.factorization_mul (h2b_pos b').ne' hk0'_pos.ne', Nat.factorization_pow,
      Nat.factorization_mul (mul_pos (h2b_pos b) hk0_pos).ne' (pow_ne_zero 2 (Nat.succ_ne_zero s)),
      Nat.factorization_mul (h2b_pos b).ne' hk0_pos.ne', Nat.factorization_pow] at h2
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only at hk0'_odd
    have hnot2' : ¬ (2 ∣ k₀') := fun h => by
      have h1 := Nat.odd_iff.mp hk0'_odd; have h2 := Nat.dvd_iff_mod_eq_zero.mp h; omega
    have hnot2 : ¬ (2 ∣ k₀) := fun h => by
      have h1 := Nat.odd_iff.mp hk0_odd; have h2 := Nat.dvd_iff_mod_eq_zero.mp h; omega
    have h0' : k₀'.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2'
    have h0 : k₀.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
    have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
    have hf1 : (1 : ℕ).factorization 2 = 0 := by simp
    rw [h0', h0] at h2
    generalize hb_gen : b = b0 at h2 ⊢
    cases b' <;> cases b0
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, hf1, hf2] at h2; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, hf1, hf2] at h2; omega
    · rfl
  subst hb_eq
  have hk0_eq : k₀' = k₀ := by
    apply Nat.eq_of_factorization_eq hk0'_pos.ne' hk0_pos.ne'
    intro p
    by_cases hp : Nat.Prime p
    · have hp_fac := hfac_eq p
      rw [Nat.factorization_mul (mul_pos (h2b_pos b) hk0'_pos).ne' (pow_ne_zero 2 (Nat.succ_ne_zero s')),
        Nat.factorization_mul (h2b_pos b).ne' hk0'_pos.ne', Nat.factorization_pow,
        Nat.factorization_mul (mul_pos (h2b_pos b) hk0_pos).ne' (pow_ne_zero 2 (Nat.succ_ne_zero s)),
        Nat.factorization_mul (h2b_pos b).ne' hk0_pos.ne', Nat.factorization_pow] at hp_fac
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp_fac
      have h1 := hval_sqf k₀' hk0'_pos hk0'_sqf p hp
      have h2 := hval_sqf k₀ hk0_pos hk0_sqf p hp
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  subst hk0_eq
  have hs_sq : (s' + 1) ^ 2 = (s + 1) ^ 2 := by
    have hmul : (if b then 2 else 1) * k₀ * (s' + 1) ^ 2 = (if b then 2 else 1) * k₀ * (s + 1) ^ 2 :=
      hrep'.symm.trans hrep
    exact mul_left_cancel₀ (mul_pos (h2b_pos b) hk0_pos).ne' hmul
  have hs_eq : s' = s := by
    have h1 : s' + 1 = s + 1 := by nlinarith
    omega
  subst hs_eq; rfl

/-- Every odd positive integer `k` decomposes uniquely as `k = k₀ * r^2` with `k₀` odd squarefree and `r` odd. -/
lemma nat_odd_unique_sqf_sq {k : ℕ} (hk : Odd k) :
    ∃! p : ℕ × ℕ, Odd p.1 ∧ Squarefree p.1 ∧ Odd p.2 ∧ k = p.1 * p.2 ^ 2 := by
  have hk_pos : 0 < k := by rcases hk with ⟨t, rfl⟩; omega
  obtain ⟨⟨b, k₀, s⟩, ⟨hk0_odd, hk0_sqf, hrep⟩, huniq⟩ := nat_pos_unique_two_sqf_sq hk_pos
  have hb : b = false := by
    cases b with
    | false => rfl
    | true =>
      exfalso; simp only [↓reduceIte] at hrep
      have h2 : 2 ∣ k := ⟨k₀ * (s + 1) ^ 2, by rw [hrep]; ring⟩
      rcases h2 with ⟨m, hm⟩; rcases hk with ⟨t, ht⟩; omega
  rw [hb] at hrep; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hrep
  have hs_odd : Odd (s + 1) := by
    rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ s + 1 := by omega
    rcases h2 with ⟨t, ht⟩; rw [ht] at hrep
    have h2k : 2 ∣ k := ⟨k₀ * (2 * t ^ 2), by rw [hrep]; ring⟩
    rcases h2k with ⟨m, hm⟩; rcases hk with ⟨u, hu⟩; omega
  refine ⟨(k₀, s + 1), ⟨hk0_odd, hk0_sqf, hs_odd, hrep⟩, ?_⟩
  rintro ⟨k₀', r'⟩ ⟨hk0'_odd, hk0'_sqf, hr'_odd, hrep'⟩
  have hr'_pos : 0 < r' := by rcases hr'_odd with ⟨t, rfl⟩; omega
  have ht := huniq (false, k₀', r' - 1) ⟨hk0'_odd, hk0'_sqf, by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.sub_add_cancel hr'_pos]; exact hrep'⟩
  have h1 : k₀' = k₀ := congr_arg (fun t => t.2.1) ht
  have h2 : r' - 1 = s := congr_arg (fun t => t.2.2) ht
  exact Prod.ext h1 (by omega)

/-- `pairK0 (pairK0 m₀ d) d = m₀` for odd squarefree `d, m₀`. -/
lemma pairK0_invol {d m₀ : ℕ} (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hm_odd : Odd m₀) (hm_sqf : Squarefree m₀) :
    pairK0 (pairK0 m₀ d) d = m₀ := by
  have hspec := pairK0_spec hd_odd hd_sqf hm_odd hm_sqf
  have hspec2 := pairK0_spec hd_odd hd_sqf hspec.1 hspec.2.1
  have hprod : d * pairK0 m₀ d = m₀ * (d / Nat.gcd d m₀) ^ 2 := hspec.2.2.1
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hm_pos : 0 < m₀ := by rcases hm_odd with ⟨t, rfl⟩; omega
  have hpk_pos : 0 < pairK0 m₀ d := by rcases hspec.1 with ⟨t, ht⟩; omega
  have hsq : IsSquare ((d * m₀) * pairK0 m₀ d) := by
    refine ⟨m₀ * (d / Nat.gcd d m₀), ?_⟩
    calc (d * m₀) * pairK0 m₀ d = m₀ * (d * pairK0 m₀ d) := by ring
      _ = m₀ * (m₀ * (d / Nat.gcd d m₀) ^ 2) := by rw [hprod]
      _ = (m₀ * (d / Nat.gcd d m₀)) * (m₀ * (d / Nat.gcd d m₀)) := by ring
  have hcore : sqfCore (d * m₀) = pairK0 m₀ d := by
    have h1 := sqfCore_eq_of_isSquare_mul (mul_pos hd_pos hm_pos) hpk_pos hsq
    rw [h1]
    obtain ⟨r, hr_eq⟩ := eq_sqfCore_mul_sq hpk_pos
    have hr1 : r = 1 := Nat.isUnit_iff.mp (hspec.2.1 r ⟨sqfCore (pairK0 m₀ d), by rw [← sq, mul_comm]; exact hr_eq⟩)
    rw [hr1, one_pow, mul_one] at hr_eq
    exact hr_eq.symm
  exact (hspec2.2.2.2.2 m₀ hm_odd hm_sqf hcore).symm

/-! ## Section 3: Summability & three-scale Poisson identity -/

/-- Summability of `wSixHat_jac u (c * k₀ * (s + 1)^2 * X / u)` over `(k₀, s)` with `k₀` odd squarefree. -/
lemma summable_wSixHat_jac_sqf_sq {u : ℕ} (hu : 0 < u) {X c : ℝ} (hX : 0 < X) (hc : 0 < c) :
    Summable (fun p : ℕ × ℕ =>
      if Odd p.1 ∧ Squarefree p.1 then
        ‖(wSixHat_jac u (c * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)‖
      else 0) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  set α : ℝ := c * X / (u : ℝ)
  have hα : 0 < α := by positivity
  have hsum_nat : Summable (fun n : ℕ => (2 : ℝ) / (1 + (α * (n : ℝ)) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    have hinv2 : Summable (fun n : ℕ => (2 * (α ^ 2)⁻¹) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left (2 * (α ^ 2)⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hinv2
    have hpos : 0 < (α * ((n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    calc (2 : ℝ) / (1 + (α * ((n + 1 : ℕ) : ℝ)) ^ 2)
        ≤ 2 / (α * ((n + 1 : ℕ) : ℝ)) ^ 2 := div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      _ = (2 * (α ^ 2)⁻¹) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_pow, div_eq_mul_inv, mul_inv]; ring
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * (p.2 + 1) ^ 2) {p : ℕ × ℕ | Odd p.1 ∧ Squarefree p.1} := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hk_pos : 0 < p₁.1 * (p₁.2 + 1) ^ 2 :=
      mul_pos (by rcases hp₁.1 with ⟨t, ht⟩; omega) (pow_pos (Nat.succ_pos _) 2)
    obtain ⟨t, _, huniq⟩ := nat_pos_unique_two_sqf_sq hk_pos
    have ht1 : (false, p₁.1, p₁.2) = t := huniq (false, p₁.1, p₁.2) ⟨hp₁.1, hp₁.2, by simp⟩
    have ht2 : (false, p₂.1, p₂.2) = t := huniq (false, p₂.1, p₂.2) ⟨hp₂.1, hp₂.2, by simpa using heq⟩
    have ht : (false, p₁.1, p₁.2) = (false, p₂.1, p₂.2) := ht1.trans ht2.symm
    exact Prod.ext (congr_arg (fun q => q.2.1) ht) (congr_arg (fun q => q.2.2) ht)
  have hsum_dom : Summable (fun p : ℕ × ℕ =>
      if Odd p.1 ∧ Squarefree p.1 then (2 : ℝ) / (1 + (α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ)) ^ 2) else 0) := by
    have hind : (fun p : ℕ × ℕ =>
        if Odd p.1 ∧ Squarefree p.1 then (2 : ℝ) / (1 + (α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ)) ^ 2) else 0) =
        ({p : ℕ × ℕ | Odd p.1 ∧ Squarefree p.1}).indicator
          (fun p : ℕ × ℕ => (2 : ℝ) / (1 + (α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ)) ^ 2)) := by
      ext p; simp [Set.indicator]
    rw [hind, ← summable_subtype_iff_indicator]
    exact hsum_nat.comp_injective (fun q₁ q₂ h => Subtype.ext (hinj q₁.2 q₂.2 h))
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_) hsum_dom
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have harg : c * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ) = α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ) := by
      dsimp only [α]; ring
    rw [harg]
    have hle := abs_wSixHat_jac_le u (α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ))
    have hge1 : 1 + (α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ)) ^ 2 ≤
        (1 + (α * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ)) ^ 2) ^ 3 :=
      le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
    exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hge1)
  · exact le_rfl

/-- Summability of `wSixHat_jac u (β * (s + 1)^2)` over `s : ℕ`. -/
lemma summable_wSixHat_jac_sq {u : ℕ} {β : ℝ} (hβ : 0 < β) :
    Summable (fun s : ℕ => wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2)) := by
  have hinv2 : Summable (fun s : ℕ => (2 * (β ^ 2)⁻¹) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left (2 * (β ^ 2)⁻¹)
  refine Summable.of_norm_bounded hinv2 (fun s => ?_)
  rw [Real.norm_eq_abs]
  have hle := abs_wSixHat_jac_le u (β * ((s + 1 : ℕ) : ℝ) ^ 2)
  have hs_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  have hsq : β ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 3 := by
    have ha : ((s + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : β * ((s + 1 : ℕ) : ℝ) ≤ β * ((s + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left ha hβ.le
    have h2 : (β * ((s + 1 : ℕ) : ℝ)) ^ 2 ≤ (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2 ≤ (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 3 :=
      le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
    linarith [show β ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 = (β * ((s + 1 : ℕ) : ℝ)) ^ 2 by ring]
  calc |wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2)|
      ≤ 2 / (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 3 := hle
    _ ≤ 2 / (β ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    _ = (2 * (β ^ 2)⁻¹) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring

/-- Helper: `jacobiSym (k₀ * r^2) u = if Coprime r u then jacobiSym k₀ u else 0`. -/
lemma jacobiSym_mul_sq_complex (k₀ r u : ℕ) [NeZero u] :
    (jacobiSym ((k₀ * r ^ 2 : ℕ) : ℤ) u : ℂ) =
      if Nat.Coprime r u then (jacobiSym (k₀ : ℤ) u : ℂ) else 0 := by
  rw [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, Int.cast_mul]
  by_cases hcop : Nat.Coprime r u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
    have h1 : jacobiSym ((r : ℤ) ^ 2) u = 1 := jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop)
    rw [h1, Int.cast_one, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
    have h0 : jacobiSym (r : ℤ) u = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      simpa [Int.gcd_natCast_natCast] using hcop
    rw [jacobiSym.pow_left, h0, zero_pow (by norm_num), Int.cast_zero, mul_zero]

/-- Helper term for the three-scale Poisson identity. -/
private noncomputable def threeScaleTerm (u : ℕ) (X c : ℝ) (p : ℕ × ℕ) : ℂ :=
  if Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u then
    (jacobiSym (p.1 : ℤ) u : ℂ) * (wSixHat_jac u (c * ((p.1 * (p.2 + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)
  else 0

private lemma summable_threeScaleTerm {u : ℕ} (hu : 0 < u) {X c : ℝ} (hX : 0 < X) (hc : 0 < c) :
    Summable (fun p : ℕ × ℕ => ‖threeScaleTerm u X c p‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    (summable_wSixHat_jac_sqf_sq hu hX hc)
  dsimp only [threeScaleTerm]
  by_cases h1 : Odd p.1 ∧ Squarefree p.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : Nat.Coprime (p.2 + 1) u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1.1, h1.2, h2⟩), norm_mul]
      have hj : ‖(jacobiSym (p.1 : ℤ) u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        have : |jacobiSym (p.1 : ℤ) u| ≤ 1 := by
          rcases jacobiSym.trichotomy (p.1 : ℤ) u with h | h | h <;> simp [h]
        exact_mod_cast this
      exact (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans (le_of_eq (one_mul _))
    · have hn : ¬ (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u) := fun h => h2 h.2.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn), norm_zero]; exact norm_nonneg _
  · have hn : ¬ (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u) := fun h => h1 ⟨h.1, h.2.1⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hn), norm_zero]

/-- Explicit bijection `({p | Odd p.1 ∧ Squarefree p.1} ⊕ {p | Odd p.1 ∧ Squarefree p.1}) ≃ {k // 0 < k}`. -/
private noncomputable def twoSqfSqEquiv :
    ({p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1} ⊕ {p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1}) ≃ {k : ℕ // 0 < k} := by
  let S_pos := {p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1}
  let toK : S_pos ⊕ S_pos → {k : ℕ // 0 < k} :=
    Sum.elim
      (fun p => ⟨p.1.1 * (p.1.2 + 1) ^ 2,
        mul_pos (by rcases p.2.1 with ⟨m, hm⟩; omega) (pow_pos (Nat.succ_pos _) 2)⟩)
      (fun p => ⟨2 * p.1.1 * (p.1.2 + 1) ^ 2,
        mul_pos (mul_pos two_pos (by rcases p.2.1 with ⟨m, hm⟩; omega)) (pow_pos (Nat.succ_pos _) 2)⟩)
  refine Equiv.ofBijective toK ⟨?_, ?_⟩
  · intro x y hxy
    have hk_pos : 0 < (toK x).1 := (toK x).2
    have hval : (toK x).1 = (toK y).1 := congr_arg Subtype.val hxy
    obtain ⟨t, _, huniq⟩ := nat_pos_unique_two_sqf_sq hk_pos
    cases x with
    | inl px =>
      cases y with
      | inl py =>
        have h1 := huniq (false, px.1.1, px.1.2) ⟨px.2.1, px.2.2, by simp [toK]⟩
        have h2 := huniq (false, py.1.1, py.1.2) ⟨py.2.1, py.2.2, by simpa [toK] using hval⟩
        have heq := h1.trans h2.symm
        exact congrArg Sum.inl (Subtype.ext (Prod.ext (congr_arg (fun q => q.2.1) heq) (congr_arg (fun q => q.2.2) heq)))
      | inr py =>
        have h1 := huniq (false, px.1.1, px.1.2) ⟨px.2.1, px.2.2, by simp [toK]⟩
        have h2 := huniq (true, py.1.1, py.1.2) ⟨py.2.1, py.2.2, by simpa [toK] using hval⟩
        have hb := congr_arg Prod.fst (h1.trans h2.symm)
        simp at hb
    | inr px =>
      cases y with
      | inl py =>
        have h1 := huniq (true, px.1.1, px.1.2) ⟨px.2.1, px.2.2, by simp [toK]⟩
        have h2 := huniq (false, py.1.1, py.1.2) ⟨py.2.1, py.2.2, by simpa [toK] using hval⟩
        have hb := congr_arg Prod.fst (h1.trans h2.symm)
        simp at hb
      | inr py =>
        have h1 := huniq (true, px.1.1, px.1.2) ⟨px.2.1, px.2.2, by simp [toK]⟩
        have h2 := huniq (true, py.1.1, py.1.2) ⟨py.2.1, py.2.2, by simpa [toK] using hval⟩
        have heq := h1.trans h2.symm
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (congr_arg (fun q => q.2.1) heq) (congr_arg (fun q => q.2.2) heq)))
  · intro k
    obtain ⟨⟨b, k₀, s⟩, ⟨hk0_odd, hk0_sqf, hrep⟩, _⟩ := nat_pos_unique_two_sqf_sq k.2
    cases b with
    | false =>
      refine ⟨Sum.inl ⟨(k₀, s), hk0_odd, hk0_sqf⟩, Subtype.ext ?_⟩
      simpa [toK] using hrep.symm
    | true =>
      refine ⟨Sum.inr ⟨(k₀, s), hk0_odd, hk0_sqf⟩, Subtype.ext ?_⟩
      simpa [toK] using hrep.symm

private lemma twoSqfSqEquiv_inl (p : {p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1}) :
    (twoSqfSqEquiv (Sum.inl p)).1 = p.1.1 * (p.1.2 + 1) ^ 2 := rfl

private lemma twoSqfSqEquiv_inr (p : {p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1}) :
    (twoSqfSqEquiv (Sum.inr p)).1 = 2 * p.1.1 * (p.1.2 + 1) ^ 2 := rfl

/-- Part 1 of `poisson_oddSqf_three_scales`: splits `∑' k` into `A 1 + (2/u) * A 2`. -/
private lemma poisson_all_to_threeScale {u : ℕ} [NeZero u] (hu2 : 2 ≤ u) {X : ℝ} (hX : 0 < X) :
    (∑' k : ℕ, (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ)) =
      (∑' p : ℕ × ℕ, threeScaleTerm u X 1 p) +
      (jacobiSym (2 : ℤ) u : ℂ) * (∑' p : ℕ × ℕ, threeScaleTerm u X 2 p) := by
  have hu_pos : 0 < u := by omega
  have h0_zero : (jacobiSym ((0 : ℕ) : ℤ) u : ℂ) * (wSixHat_jac u (((0 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) = 0 := by
    have : jacobiSym 0 u = 0 := jacobiSym.zero_left (by omega : 1 < u)
    simp [this]
  set S1 : ℂ := ∑' p : ℕ × ℕ, threeScaleTerm u X 1 p
  set S2 : ℂ := ∑' p : ℕ × ℕ, threeScaleTerm u X 2 p
  set S12 : ℂ := S1 + (jacobiSym (2 : ℤ) u : ℂ) * S2
  let S_pos := {p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1}
  have hhs1 : HasSum (fun p : S_pos => threeScaleTerm u X 1 p.1) S1 := by
    have hsub : HasSum (threeScaleTerm u X 1) S1 :=
      (Summable.of_norm (summable_threeScaleTerm hu_pos hX zero_lt_one)).hasSum
    rw [← hasSum_subtype_iff_of_support_subset (s := {p : ℕ × ℕ | Odd p.1 ∧ Squarefree p.1})
      (fun p hp => by
        simp only [Function.mem_support, ne_eq] at hp; by_contra h; dsimp only [threeScaleTerm] at hp
        have hn : ¬ (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u) := fun hx => h ⟨hx.1, hx.2.1⟩
        exact hp (ite_eq_right_of_eq_false _ _ (eq_false hn)))] at hsub
    exact hsub
  have hhs2 : HasSum (fun p : S_pos => (jacobiSym (2 : ℤ) u : ℂ) * threeScaleTerm u X 2 p.1)
      ((jacobiSym (2 : ℤ) u : ℂ) * S2) := by
    have hsub : HasSum (threeScaleTerm u X 2) S2 :=
      (Summable.of_norm (summable_threeScaleTerm hu_pos hX two_pos)).hasSum
    rw [← hasSum_subtype_iff_of_support_subset (s := {p : ℕ × ℕ | Odd p.1 ∧ Squarefree p.1})
      (fun p hp => by
        simp only [Function.mem_support, ne_eq] at hp; by_contra h; dsimp only [threeScaleTerm] at hp
        have hn : ¬ (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u) := fun hx => h ⟨hx.1, hx.2.1⟩
        exact hp (ite_eq_right_of_eq_false _ _ (eq_false hn)))] at hsub
    exact hsub.mul_left _
  have hhs_sum : HasSum (Sum.elim (fun p : S_pos => threeScaleTerm u X 1 p.1)
      (fun p : S_pos => (jacobiSym (2 : ℤ) u : ℂ) * threeScaleTerm u X 2 p.1)) S12 :=
    hhs1.sum hhs2
  have hpoint : ∀ x : S_pos ⊕ S_pos,
      Sum.elim (fun p : S_pos => threeScaleTerm u X 1 p.1)
        (fun p : S_pos => (jacobiSym (2 : ℤ) u : ℂ) * threeScaleTerm u X 2 p.1) x =
      (jacobiSym (((twoSqfSqEquiv x).1 : ℕ) : ℤ) u : ℂ) *
        (wSixHat_jac u (((twoSqfSqEquiv x).1 : ℝ) * X / (u : ℝ)) : ℂ) := by
    intro x
    cases x with
    | inl p =>
      dsimp only [Sum.elim_inl, threeScaleTerm]
      rw [twoSqfSqEquiv_inl, jacobiSym_mul_sq_complex]
      simp only [p.2.1, p.2.2, true_and, one_mul]
      by_cases hcop : Nat.Coprime (p.1.2 + 1) u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop), zero_mul]
    | inr p =>
      dsimp only [Sum.elim_inr, threeScaleTerm]
      rw [twoSqfSqEquiv_inr, show 2 * p.1.1 * (p.1.2 + 1) ^ 2 = 2 * (p.1.1 * (p.1.2 + 1) ^ 2) by ring,
        show ((2 * (p.1.1 * (p.1.2 + 1) ^ 2) : ℕ) : ℤ) = (2 : ℤ) * ((p.1.1 * (p.1.2 + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        jacobiSym.mul_left, Int.cast_mul, jacobiSym_mul_sq_complex]
      simp only [p.2.1, p.2.2, true_and]
      by_cases hcop : Nat.Coprime (p.1.2 + 1) u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        have harg : ((2 * (p.1.1 * (p.1.2 + 1) ^ 2) : ℕ) : ℝ) * X / (u : ℝ) =
            2 * ((p.1.1 * (p.1.2 + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ) := by push_cast; ring
        rw [harg]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop)]; simp
  have hhs_pos : HasSum (fun k : {k : ℕ // 0 < k} =>
      (jacobiSym ((k.1 : ℕ) : ℤ) u : ℂ) * (wSixHat_jac u ((k.1 : ℝ) * X / (u : ℝ)) : ℂ)) S12 :=
    twoSqfSqEquiv.hasSum_iff.mp (hhs_sum.congr_fun (fun x => (hpoint x).symm))
  let epos : ℕ ≃ {k : ℕ // 0 < k} :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun k => k.1 - 1
      left_inv := fun n => by simp
      right_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.2) }
  have hhs_succ := epos.hasSum_iff.mpr hhs_pos
  have hhs_all : HasSum (fun k : ℕ => (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ)) S12 := by
    have hiff : HasSum (fun n : ℕ => (jacobiSym (((n + 1 : ℕ) : ℤ)) u : ℂ) * (wSixHat_jac u (((n + 1 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ))
        (S12 - ∑ i ∈ Finset.range 1, (jacobiSym (i : ℤ) u : ℂ) * (wSixHat_jac u ((i : ℝ) * X / (u : ℝ)) : ℂ)) ↔
        HasSum (fun k : ℕ => (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (u : ℝ)) : ℂ)) S12 :=
      hasSum_nat_add_iff' 1
    rw [Finset.sum_range_one, h0_zero, sub_zero] at hiff
    exact hiff.mp hhs_succ
  exact hhs_all.tsum_eq

/-- Part 2 of `poisson_oddSqf_three_scales`: splits odd-`k` sum into `A (1/2) - A 2`. -/
private lemma poisson_odd_to_threeScale {u : ℕ} [NeZero u] (hu_odd : Odd u) {X : ℝ} (hX : 0 < X) :
    (∑' k : ℕ, if Odd k then
      (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (2 * (u : ℝ))) : ℂ) else 0) =
      (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) p) -
      (∑' p : ℕ × ℕ, threeScaleTerm u X 2 p) := by
  have hu_pos : 0 < u := by rcases hu_odd with ⟨t, rfl⟩; omega
  have hcop2 : ∀ r : ℕ, Nat.Coprime (2 * r) u ↔ Nat.Coprime r u := fun r =>
    (Nat.coprime_mul_iff_left).trans (and_iff_right ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun h => by have h1 := Nat.odd_iff.mp hu_odd; have h2 := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
  let e_par : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ :=
    { toFun := Sum.elim (fun p => (p.1, 2 * p.2)) (fun p => (p.1, 2 * p.2 + 1))
      invFun := fun p => if p.2 % 2 = 0 then Sum.inl (p.1, p.2 / 2) else Sum.inr (p.1, p.2 / 2)
      left_inv := fun x => by
        cases x with
        | inl p => simp
        | inr p =>
          simp only [Sum.elim_inr, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte]
          exact congrArg Sum.inr (Prod.ext rfl (by omega))
      right_inv := fun p => by
        dsimp only; split_ifs with h
        · simp [Sum.elim_inl]; exact Prod.ext rfl (by omega)
        · simp [Sum.elim_inr]; exact Prod.ext rfl (by omega) }
  have hsum_half := Summable.of_norm (summable_threeScaleTerm hu_pos hX (by norm_num : (0 : ℝ) < 1 / 2))
  have hhs_half := e_par.hasSum_iff.mpr hsum_half.hasSum
  have hsum_inl : Summable (fun p : ℕ × ℕ => threeScaleTerm u X (1 / 2) (p.1, 2 * p.2)) :=
    hsum_half.comp_injective (fun p q h => by
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2; exact Prod.ext h1 (by omega))
  have hsum_inr : Summable (fun p : ℕ × ℕ => threeScaleTerm u X (1 / 2) (p.1, 2 * p.2 + 1)) :=
    hsum_half.comp_injective (fun p q h => by
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2; exact Prod.ext h1 (by omega))
  have hA_half_split : (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) p) =
      (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2)) +
      (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2 + 1)) :=
    hhs_half.unique (hsum_inl.hasSum.sum hsum_inr.hasSum)
  have hinr_eq : (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2 + 1)) =
      ∑' p : ℕ × ℕ, threeScaleTerm u X 2 p := by
    refine tsum_congr (fun p => ?_)
    dsimp only [threeScaleTerm]
    have h2r : 2 * p.2 + 1 + 1 = 2 * (p.2 + 1) := by omega
    have hiff : (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (2 * p.2 + 1 + 1) u) ↔
        (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u) := by
      rw [h2r, hcop2]
    by_cases h : Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (p.2 + 1) u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
      refine congrArg ((jacobiSym (p.1 : ℤ) u : ℂ) * ·) (congrArg (fun r : ℝ => (wSixHat_jac u r : ℂ)) ?_)
      rw [h2r]; push_cast; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))), ite_eq_right_of_eq_false _ _ (eq_false h)]
  have hinl_eq : (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2)) =
      ∑' k : ℕ, if Odd k then
        (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (2 * (u : ℝ))) : ℂ) else 0 := by
    let S_odd_p := {p : ℕ × ℕ // Odd p.1 ∧ Squarefree p.1}
    let toOdd : S_odd_p → {k : ℕ // Odd k} :=
      fun p => ⟨p.1.1 * (2 * p.1.2 + 1) ^ 2, p.2.1.mul (Odd.pow (⟨p.1.2, rfl⟩ : Odd (2 * p.1.2 + 1)))⟩
    have hbij : Function.Bijective toOdd := by
      constructor
      · intro p q hpq
        have hval : (toOdd p).1 = (toOdd q).1 := congr_arg Subtype.val hpq
        obtain ⟨t, _, huniq⟩ := nat_odd_unique_sqf_sq (toOdd p).2
        have h1 := huniq (p.1.1, 2 * p.1.2 + 1) ⟨p.2.1, p.2.2, ⟨p.1.2, rfl⟩, rfl⟩
        have h2 := huniq (q.1.1, 2 * q.1.2 + 1) ⟨q.2.1, q.2.2, ⟨q.1.2, rfl⟩, by simpa [toOdd] using hval⟩
        have heq : (p.1.1, 2 * p.1.2 + 1) = (q.1.1, 2 * q.1.2 + 1) := h1.trans h2.symm
        obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        exact Subtype.ext (Prod.ext ha (by omega))
      · intro k
        obtain ⟨⟨k₀, r⟩, ⟨hk0_odd, hk0_sqf, hr_odd, hrep⟩, _⟩ := nat_odd_unique_sqf_sq k.2
        have hr_eq : 2 * (r / 2) + 1 = r := by have := Nat.odd_iff.mp hr_odd; omega
        refine ⟨⟨(k₀, r / 2), hk0_odd, hk0_sqf⟩, Subtype.ext ?_⟩
        dsimp only [toOdd]; rw [hr_eq]; exact hrep.symm
    let e_odd : S_odd_p ≃ {k : ℕ // Odd k} := Equiv.ofBijective toOdd hbij
    have hhs_inl : HasSum (fun p : S_odd_p => threeScaleTerm u X (1 / 2) (p.1.1, 2 * p.1.2))
        (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2)) := by
      have h1 := hsum_inl.hasSum
      rw [← hasSum_subtype_iff_of_support_subset (s := {p : ℕ × ℕ | Odd p.1 ∧ Squarefree p.1})
        (fun p hp => by
          simp only [Function.mem_support, ne_eq] at hp; by_contra h; dsimp only [threeScaleTerm] at hp
          have hn : ¬ (Odd p.1 ∧ Squarefree p.1 ∧ Nat.Coprime (2 * p.2 + 1) u) := fun hx => h ⟨hx.1, hx.2.1⟩
          exact hp (ite_eq_right_of_eq_false _ _ (eq_false hn)))] at h1
      exact h1
    have hhs_k : HasSum (fun k : {k : ℕ // Odd k} =>
        (jacobiSym ((k.1 : ℕ) : ℤ) u : ℂ) * (wSixHat_jac u ((k.1 : ℝ) * X / (2 * (u : ℝ))) : ℂ))
        (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2)) := by
      rw [← e_odd.hasSum_iff]
      refine hhs_inl.congr_fun (fun p => ?_)
      dsimp only [Function.comp_apply, e_odd, Equiv.ofBijective_apply, toOdd, threeScaleTerm]
      rw [jacobiSym_mul_sq_complex]
      simp only [p.2.1, p.2.2, true_and]
      by_cases hcop : Nat.Coprime (2 * p.1.2 + 1) u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        refine congrArg ((jacobiSym (p.1.1 : ℤ) u : ℂ) * ·) (congrArg (fun r : ℝ => (wSixHat_jac u r : ℂ)) ?_)
        push_cast; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop)]; simp
    have hhs_full : HasSum (fun k : ℕ => if Odd k then
        (jacobiSym (k : ℤ) u : ℂ) * (wSixHat_jac u ((k : ℝ) * X / (2 * (u : ℝ))) : ℂ) else 0)
        (∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) (p.1, 2 * p.2)) := by
      rw [← hasSum_subtype_iff_of_support_subset (s := {k : ℕ | Odd k})
        (fun k hk => by simp only [Function.mem_support, ne_eq] at hk; by_contra h; exact hk (ite_eq_right_of_eq_false _ _ (eq_false h)))]
      exact hhs_k.congr_fun (fun k => by simp [k.2])
    exact hhs_full.tsum_eq.symm
  rw [← hinl_eq, hA_half_split, hinr_eq]; ring

/-- Rewrites the odd-`m` Jacobi Poisson sum in terms of `s ≥ 1` coprime to `u` at scales `1, 2, 1/2`. -/
theorem poisson_oddSqf_three_scales {u : ℕ} [NeZero u] (hu2 : 2 ≤ u) (hu_odd : Odd u) (hu_sqf : Squarefree u)
    {X : ℝ} (hX : 0 < X) :
    (∑' m : ℕ, if Odd m then (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / X) : ℂ) else 0) =
      ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ∑' k₀ : ℕ, if Odd k₀ ∧ Squarefree k₀ then
          (jacobiSym (k₀ : ℤ) u : ℂ) *
            ((1 / 2 : ℂ) * (∑' s : ℕ, if Nat.Coprime (s + 1) u then
                (wSixHat_jac u (((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0) +
             (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ, if Nat.Coprime (s + 1) u then
                (wSixHat_jac u (2 * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0) -
             ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ, if Nat.Coprime (s + 1) u then
                (wSixHat_jac u ((1 / 2 : ℝ) * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0))
        else 0 := by
  have hu_pos : 0 < u := by omega
  rw [poisson_wSix_jacobi_oddSqf_odd hu2 hu_odd hu_sqf hX,
    poisson_all_to_threeScale hu2 hX, poisson_odd_to_threeScale hu_odd hX]
  refine congrArg (((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) * ·) ?_
  set A1 := ∑' p : ℕ × ℕ, threeScaleTerm u X 1 p
  set A2 := ∑' p : ℕ × ℕ, threeScaleTerm u X 2 p
  set A3 := ∑' p : ℕ × ℕ, threeScaleTerm u X (1 / 2) p
  have hcomb : (1 / 2 : ℂ) * (A1 + (jacobiSym (2 : ℤ) u : ℂ) * A2) -
      (jacobiSym (2 : ℤ) u : ℂ) / 2 * (A3 - A2) =
      (1 / 2 : ℂ) * A1 + (jacobiSym (2 : ℤ) u : ℂ) * A2 - ((jacobiSym (2 : ℤ) u : ℂ) / 2) * A3 := by
    ring
  rw [hcomb]
  let F (c : ℝ) (k₀ : ℕ) : ℂ :=
    if Odd k₀ ∧ Squarefree k₀ then
      (jacobiSym (k₀ : ℤ) u : ℂ) *
        ∑' s : ℕ, if Nat.Coprime (s + 1) u then
          (wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0
    else 0
  have hF_sum : ∀ c : ℝ, 0 < c → Summable (F c) ∧ (∑' p : ℕ × ℕ, threeScaleTerm u X c p) = ∑' k₀, F c k₀ := by
    intro c hc
    have hnorm := summable_threeScaleTerm hu_pos hX hc
    have hsum := Summable.of_norm hnorm
    have heq : ∀ k₀, (∑' s : ℕ, threeScaleTerm u X c (k₀, s)) = F c k₀ := fun k₀ => by
      dsimp only [F, threeScaleTerm]
      by_cases hk0 : Odd k₀ ∧ Squarefree k₀
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk0), ← tsum_mul_left]
        refine tsum_congr (fun s => by by_cases hcop : Nat.Coprime (s + 1) u <;> simp [hk0.1, hk0.2, hcop])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk0)]
        rw [tsum_congr (fun s => ite_eq_right_of_eq_false _ _ (eq_false (fun h => hk0 ⟨h.1, h.2.1⟩)))]
        exact tsum_zero
    have houter : HasSum (fun k₀ : ℕ => ∑' s : ℕ, threeScaleTerm u X c (k₀, s))
        (∑' p : ℕ × ℕ, threeScaleTerm u X c p) :=
      hsum.hasSum.prod_fiberwise (fun k₀ => (hsum.prod_factor k₀).hasSum)
    have hF_hs : HasSum (F c) (∑' p : ℕ × ℕ, threeScaleTerm u X c p) := houter.congr_fun (fun k₀ => (heq k₀).symm)
    exact ⟨hF_hs.summable, hF_hs.tsum_eq.symm⟩
  have h1 := hF_sum 1 zero_lt_one
  have h2 := hF_sum 2 two_pos
  have h3 := hF_sum (1 / 2) (by norm_num)
  dsimp only [A1, A2, A3]
  rw [h1.2, h2.2, h3.2, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (h1.1.mul_left _) (h2.1.mul_left _),
    ← Summable.tsum_sub ((h1.1.mul_left _).add (h2.1.mul_left _)) (h3.1.mul_left _)]
  refine tsum_congr (fun k₀ => ?_)
  dsimp only [F]
  split_ifs
  · simp only [one_mul]; ring
  · ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
