import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLiDecomp

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Filter Topology MeasureTheory

/-!
# Heath-Brown (1995) Quadratic Large Sieve — Exact `M₃ - M₄` Theorem & Coprime Bilinear Engine

Provides:
1. `tsum_coprime_wSixHat_jac_eq` and `tsum_odd_coprime_wSix_eq`.
2. `poisson_oddSqf_M3_sub_M4`: exact cancellation of the `m₀ ≤ K` main terms between
   the Poisson-transformed `M₃` sum and the subtracted `M₄` square-core sum.
3. `quadSieveBound_flip`, `coprime_bilinear_bound`, and `sum_dyadic_divisors_l2_le`:
   the universal Möbius + Cauchy-Schwarz + divisor-bound bilinear engine.
-/

/-! ## Section 1: Möbius divisor expansions for `wSixHat_jac` and `wSix` -/

/-- Expands `∑' s, 1_{Coprime (s+1) (u₁ u₂)} wSixHat_jac (u₁ u₂) (β (s+1)^2)` over `u₁.divisors × u₂.divisors`. -/
lemma tsum_coprime_wSixHat_jac_eq {u₁ u₂ : ℕ} (hu1 : 0 < u₁) (hu2 : 0 < u₂) (hcop_u : Nat.Coprime u₁ u₂)
    {β : ℝ} (hβ : 0 < β) :
    (∑' s : ℕ, if Nat.Coprime (s + 1) (u₁ * u₂) then
        (wSixHat_jac (u₁ * u₂) (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0) =
      ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (β * (((e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ)) : ℂ) := by
  set u := u₁ * u₂
  have hu_pos : 0 < u := mul_pos hu1 hu2
  have hrew : (∑' s : ℕ, if Nat.Coprime (s + 1) u then (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0) =
      ∑' s : ℕ, ∑ e ∈ u.divisors,
        if e ∣ (s + 1) then (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0 := by
    refine tsum_congr (fun s => ?_)
    have hm := moebius_coprime_indicator_complex hu_pos (Nat.succ_pos s)
    calc (if Nat.Coprime (s + 1) u then (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0)
        = (if Nat.Coprime (s + 1) u then (1 : ℂ) else 0) * (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) := by
          split_ifs <;> simp
      _ = (∑ e ∈ u.divisors, if e ∣ (s + 1) then (ArithmeticFunction.moebius e : ℂ) else 0) *
            (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) := by rw [← hm]
      _ = ∑ e ∈ u.divisors, if e ∣ (s + 1) then
            (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
  rw [hrew, Summable.tsum_finsetSum (fun e _ => by
    refine Summable.of_norm_bounded ((summable_wSixHat_jac_sq (u := u) hβ).norm.mul_left ‖(ArithmeticFunction.moebius e : ℂ)‖) (fun s => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_real]
    · rw [norm_zero]; positivity)]
  rw [sum_divisors_mul_coprime hu1 hu2 hcop_u]
  apply Finset.sum_congr rfl; intro e₁ he₁
  apply Finset.sum_congr rfl; intro e₂ he₂
  have he1_dvd : e₁ ∣ u₁ := Nat.dvd_of_mem_divisors he₁
  have he2_dvd : e₂ ∣ u₂ := Nat.dvd_of_mem_divisors he₂
  have hcop_e : Nat.Coprime e₁ e₂ := (hcop_u.coprime_dvd_left he1_dvd).coprime_dvd_right he2_dvd
  have hmu : (ArithmeticFunction.moebius (e₁ * e₂) : ℂ) =
      (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e, Int.cast_mul]
  rw [← hmu, ← tsum_mul_left]
  set e := e₁ * e₂
  have he_pos : 0 < e := mul_pos (Nat.pos_of_dvd_of_pos he1_dvd hu1) (Nat.pos_of_dvd_of_pos he2_dvd hu2)
  have hsum_e : Summable (fun t : ℕ =>
      (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * (((e * (t + 1)) ^ 2 : ℕ) : ℝ)) : ℂ)) := by
    have hR := summable_wSixHat_jac_sq (u := u) (β := β * (e : ℝ) ^ 2) (by positivity)
    have hC : Summable (fun t : ℕ => (wSixHat_jac u (β * (e : ℝ) ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2) : ℂ)) :=
      (Complex.ofRealCLM.hasSum hR.hasSum).summable
    refine (hC.mul_left (ArithmeticFunction.moebius e : ℂ)).congr (fun t => ?_)
    refine congrArg ((ArithmeticFunction.moebius e : ℂ) * ·) (congrArg (fun r : ℝ => (wSixHat_jac u r : ℂ)) ?_)
    push_cast; ring
  have hhs : HasSum (fun s : ℕ => if e ∣ (s + 1) then
      (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0)
      (∑' t : ℕ, (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * (((e * (t + 1)) ^ 2 : ℕ) : ℝ)) : ℂ)) := by
    rw [← hasSum_subtype_iff_of_support_subset (s := {s : ℕ | e ∣ (s + 1)})
      (fun s hs => by simp only [Function.mem_support, ne_eq] at hs; by_contra h; exact hs (ite_eq_right_of_eq_false _ _ (eq_false h)))]
    let eqv : ℕ ≃ {s : ℕ // e ∣ (s + 1)} :=
      { toFun := fun t => ⟨e * (t + 1) - 1, by rw [Nat.sub_add_cancel (mul_pos he_pos (Nat.succ_pos t))]; exact dvd_mul_right e _⟩
        invFun := fun s => (s.1 + 1) / e - 1
        left_inv := fun t => by
          dsimp only; rw [Nat.sub_add_cancel (mul_pos he_pos (Nat.succ_pos t)), Nat.mul_div_cancel_left _ he_pos]; omega
        right_inv := fun s => by
          apply Subtype.ext; dsimp only
          have hq : 0 < (s.1 + 1) / e := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos s.1) s.2) he_pos
          rw [Nat.sub_add_cancel hq, Nat.mul_div_cancel' s.2]; omega }
    have hpoint : ∀ t : ℕ,
        ((fun s => if e ∣ (s + 1) then
            (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0) ∘
          Subtype.val ∘ eqv) t =
        (ArithmeticFunction.moebius e : ℂ) * (wSixHat_jac u (β * (((e * (t + 1)) ^ 2 : ℕ) : ℝ)) : ℂ) := by
      intro t
      dsimp only [Function.comp_apply, eqv, Equiv.coe_fn_mk]
      have hmul_pos : 0 < e * (t + 1) := mul_pos he_pos (Nat.succ_pos t)
      have hdvd : e ∣ e * (t + 1) - 1 + 1 := by rw [Nat.sub_add_cancel hmul_pos]; exact dvd_mul_right e _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd), Nat.sub_add_cancel hmul_pos]
      refine congrArg ((ArithmeticFunction.moebius e : ℂ) * ·) (congrArg (fun r : ℝ => (wSixHat_jac u r : ℂ)) ?_)
      push_cast; ring
    exact eqv.hasSum_iff.mp (hsum_e.hasSum.congr_fun hpoint)
  exact hhs.tsum_eq

/-- Expands the odd-`r` coprime `wSix` sum into main term + `M4` error sum over `g, u₁, u₂`. -/
lemma tsum_odd_coprime_wSix_eq {g u₁ u₂ m₀ M : ℕ}
    (hg_odd : Odd g) (hu1_odd : Odd u₁) (hu2_odd : Odd u₂)
    (hcop_u : Nat.Coprime u₁ u₂) (hcop_g1 : Nat.Coprime g u₁) (hcop_g2 : Nat.Coprime g u₂)
    (hm₀ : 0 < m₀) (hM : 0 < M) :
    ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (g * (u₁ * u₂)) then
        wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0) : ℂ) =
      (((1 / 2 : ℝ) * ((Nat.totient g : ℝ) / (g : ℝ)) * ((Nat.totient (u₁ * u₂) : ℝ) / ((u₁ * u₂ : ℕ) : ℝ)) *
        Real.sqrt ((M : ℝ) / (m₀ : ℝ)) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2) : ℝ) : ℂ) +
      ∑ e₀ ∈ g.divisors, ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₀ : ℂ) * (ArithmeticFunction.moebius e₁ : ℂ) *
          (ArithmeticFunction.moebius e₂ : ℂ) *
          (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) := by
  have hg_pos : 0 < g := by rcases hg_odd with ⟨t, rfl⟩; omega
  have hu1_pos : 0 < u₁ := by rcases hu1_odd with ⟨t, rfl⟩; omega
  have hu2_pos : 0 < u₂ := by rcases hu2_odd with ⟨t, rfl⟩; omega
  have hcop_gu : Nat.Coprime g (u₁ * u₂) := hcop_g1.mul_right hcop_g2
  set N := g * (u₁ * u₂)
  have hN_pos : 0 < N := mul_pos hg_pos (mul_pos hu1_pos hu2_pos)
  have hN_odd : Odd N := hg_odd.mul (hu1_odd.mul hu2_odd)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  have hsum_w : ∀ β : ℝ, 0 < β → Summable (fun r : ℕ => wSix (β * (r : ℝ) ^ 2)) := fun β hβ => by
    rw [← summable_nat_add_iff 1]
    have hinv2 : Summable (fun r : ℕ => (β ^ 2)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left (β ^ 2)⁻¹
    refine Summable.of_nonneg_of_le (fun _ => wSix_nonneg _) (fun r => ?_) hinv2
    have h1 := wSix_le_inv_one_add_sq (β * ((r + 1 : ℕ) : ℝ) ^ 2)
    have hr_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hsq : β ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + (β * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
      have ha : ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have h1' : β * ((r + 1 : ℕ) : ℝ) ≤ β * ((r + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left ha hβ.le
      have hb : (β * ((r + 1 : ℕ) : ℝ)) ^ 2 ≤ (β * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1' 2
      linarith [show β ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 = (β * ((r + 1 : ℕ) : ℝ)) ^ 2 by ring]
    calc wSix (β * ((r + 1 : ℕ) : ℝ) ^ 2)
        ≤ 1 / (1 + (β * ((r + 1 : ℕ) : ℝ) ^ 2) ^ 2) := h1
      _ ≤ 1 / (β ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      _ = (β ^ 2)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [one_div, mul_inv]
  have hrew : (∑' r : ℕ, if Odd r ∧ Nat.Coprime r N then (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0) =
      ∑' r : ℕ, ∑ e ∈ N.divisors,
        if Odd r ∧ e ∣ r then (ArithmeticFunction.moebius e : ℂ) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0 := by
    refine tsum_congr (fun r => ?_)
    by_cases hr : Odd r
    · have hr_pos : 0 < r := by rcases hr with ⟨t, rfl⟩; omega
      have hm := moebius_coprime_indicator_complex hN_pos hr_pos
      calc (if Odd r ∧ Nat.Coprime r N then (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0)
          = (if Nat.Coprime r N then (1 : ℂ) else 0) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) := by
            by_cases hc : Nat.Coprime r N <;> simp [hr, hc]
        _ = (∑ e ∈ N.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℂ) else 0) *
              (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) := by rw [← hm]
        _ = ∑ e ∈ N.divisors, if Odd r ∧ e ∣ r then
              (ArithmeticFunction.moebius e : ℂ) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0 := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro e _; by_cases hd : e ∣ r <;> simp [hr, hd]
    · simp [hr]
  rw [hrew, Summable.tsum_finsetSum (fun e _ => by
    refine Summable.of_norm_bounded ((hsum_w ((m₀ : ℝ) / (M : ℝ)) (by positivity)).mul_left ‖(ArithmeticFunction.moebius e : ℂ)‖) (fun r => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _)]
      have harg : ((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ) = (m₀ : ℝ) / (M : ℝ) * (r : ℝ) ^ 2 := by push_cast; ring
      rw [harg]
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (wSix_nonneg _))]
  have he_eval : ∀ e ∈ N.divisors,
      (∑' r : ℕ, if Odd r ∧ e ∣ r then
        (ArithmeticFunction.moebius e : ℂ) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0) =
      (ArithmeticFunction.moebius e : ℂ) *
        ((((1 / (2 * Real.sqrt (((m₀ * e ^ 2 : ℕ) : ℝ) / (M : ℝ)))) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2) : ℝ) : ℂ) +
         (wSixOddSqErr (((m₀ * e ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) := by
    intro e he
    have he_dvd : e ∣ N := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hN_pos
    have he_odd : Odd e := by
      rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ e := by omega
      have h2N : 2 ∣ N := h2.trans he_dvd
      have h1 := Nat.odd_iff.mp hN_odd; have h3 := Nat.dvd_iff_mod_eq_zero.mp h2N; omega
    set β : ℝ := ((m₀ * e ^ 2 : ℕ) : ℝ) / (M : ℝ)
    have hβ : 0 < β := by positivity
    have htsum_eq : (∑' r : ℕ, if Odd r ∧ e ∣ r then
        (ArithmeticFunction.moebius e : ℂ) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0) =
        (ArithmeticFunction.moebius e : ℂ) *
          ((∑' t : ℕ, if Odd t then wSix (β * (t : ℝ) ^ 2) else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, ← tsum_mul_left]
      have hsum_t : Summable (fun t : ℕ => (ArithmeticFunction.moebius e : ℂ) *
          ((if Odd t then wSix (β * (t : ℝ) ^ 2) else 0 : ℝ) : ℂ)) := by
        refine Summable.of_norm_bounded ((hsum_w β hβ).mul_left ‖(ArithmeticFunction.moebius e : ℂ)‖) (fun t => ?_)
        rw [norm_mul, Complex.norm_real]
        split_ifs
        · rw [Real.norm_of_nonneg (wSix_nonneg _)]
        · rw [norm_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) (wSix_nonneg _)
      have hhs : HasSum (fun r : ℕ => if Odd r ∧ e ∣ r then
          (ArithmeticFunction.moebius e : ℂ) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0)
          (∑' t : ℕ, (ArithmeticFunction.moebius e : ℂ) *
            ((if Odd t then wSix (β * (t : ℝ) ^ 2) else 0 : ℝ) : ℂ)) := by
        rw [← hasSum_subtype_iff_of_support_subset (s := {r : ℕ | e ∣ r})
          (fun r hr => by
            simp only [Function.mem_support, ne_eq] at hr; by_contra h
            exact hr (ite_eq_right_of_eq_false _ _ (eq_false (fun hx => h hx.2))))]
        let eqv : ℕ ≃ {r : ℕ // e ∣ r} :=
          { toFun := fun t => ⟨e * t, dvd_mul_right e t⟩
            invFun := fun r => r.1 / e
            left_inv := fun t => Nat.mul_div_cancel_left t he_pos
            right_inv := fun r => Subtype.ext (Nat.mul_div_cancel' r.2) }
        have hpoint : ∀ t : ℕ,
            ((fun r => if Odd r ∧ e ∣ r then
                (ArithmeticFunction.moebius e : ℂ) * (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0) ∘
              Subtype.val ∘ eqv) t =
            (ArithmeticFunction.moebius e : ℂ) * ((if Odd t then wSix (β * (t : ℝ) ^ 2) else 0 : ℝ) : ℂ) := by
          intro t
          dsimp only [Function.comp_apply, eqv, Equiv.coe_fn_mk]
          have hodd_iff : Odd (e * t) ↔ Odd t := by rw [Nat.odd_mul]; exact and_iff_right he_odd
          by_cases ht : Odd t
          · have het : Odd (e * t) := hodd_iff.mpr ht
            simp only [het, dvd_mul_right, and_self, ↓reduceIte, ht]
            refine congrArg ((ArithmeticFunction.moebius e : ℂ) * ·) (congrArg (fun x : ℝ => (wSix x : ℂ)) ?_)
            dsimp only [β]; push_cast; ring
          · have hnot : ¬ Odd (e * t) := fun h => ht (hodd_iff.mp h)
            simp [ht, hnot]
        exact eqv.hasSum_iff.mp (hsum_t.hasSum.congr_fun hpoint)
      exact hhs.tsum_eq
    rw [htsum_eq]
    refine congrArg ((ArithmeticFunction.moebius e : ℂ) * ·) ?_
    unfold wSixOddSqErr; push_cast; ring
  rw [Finset.sum_congr rfl he_eval]
  simp only [mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hterm : ∀ e ∈ N.divisors,
        (ArithmeticFunction.moebius e : ℂ) *
          (((1 / (2 * Real.sqrt (((m₀ * e ^ 2 : ℕ) : ℝ) / (M : ℝ)))) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2) : ℝ) : ℂ) =
        ((((1 / 2 : ℝ) * Real.sqrt ((M : ℝ) / (m₀ : ℝ)) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2)) : ℝ) : ℂ) *
          (((ArithmeticFunction.moebius e : ℝ) / (e : ℝ) : ℝ) : ℂ) := by
      intro e he
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hN_pos
      have hsq : Real.sqrt (((m₀ * e ^ 2 : ℕ) : ℝ) / (M : ℝ)) = (e : ℝ) * Real.sqrt ((m₀ : ℝ) / (M : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, show (m₀ : ℝ) * (e : ℝ) ^ 2 / (M : ℝ) = (e : ℝ) ^ 2 * ((m₀ : ℝ) / (M : ℝ)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he_pos.le]
      have hinv_sq : (Real.sqrt ((m₀ : ℝ) / (M : ℝ)))⁻¹ = Real.sqrt ((M : ℝ) / (m₀ : ℝ)) := by
        rw [Real.sqrt_div hm0_pos.le, Real.sqrt_div hM_pos.le, inv_div]
      rw [hsq]
      have hsub : (1 / (2 * ((e : ℝ) * Real.sqrt ((m₀ : ℝ) / (M : ℝ))))) =
          (1 / 2) * Real.sqrt ((M : ℝ) / (m₀ : ℝ)) * (1 / (e : ℝ)) := by
        rw [← hinv_sq]; field_simp [he_pos.ne', (Real.sqrt_pos.mpr (div_pos hm0_pos hM_pos)).ne']
      have hrew_r : ((1 / (2 * ((e : ℝ) * Real.sqrt ((m₀ : ℝ) / (M : ℝ)))) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2) : ℝ) : ℂ) =
          (((1 / 2 : ℝ) * Real.sqrt ((M : ℝ) / (m₀ : ℝ)) * (1 / (e : ℝ)) * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2) : ℝ) : ℂ) := by
        rw [hsub]
      rw [hrew_r]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum,
      sum_moebius_div_eq_totient_div hN_pos]
    dsimp only [N]
    rw [Nat.totient_mul hcop_gu, Nat.cast_mul, Nat.cast_mul]
    push_cast; ring
  · dsimp only [N]
    rw [sum_divisors_mul_coprime hg_pos (mul_pos hu1_pos hu2_pos) hcop_gu]
    apply Finset.sum_congr rfl; intro e₀ he₀
    rw [sum_divisors_mul_coprime hu1_pos hu2_pos hcop_u]
    apply Finset.sum_congr rfl; intro e₁ he₁
    apply Finset.sum_congr rfl; intro e₂ he₂
    have he0_dvd := Nat.dvd_of_mem_divisors he₀
    have he1_dvd := Nat.dvd_of_mem_divisors he₁
    have he2_dvd := Nat.dvd_of_mem_divisors he₂
    have hcop_12 : Nat.Coprime e₁ e₂ := (hcop_u.coprime_dvd_left he1_dvd).coprime_dvd_right he2_dvd
    have hcop_0_12 : Nat.Coprime e₀ (e₁ * e₂) :=
      (hcop_gu.coprime_dvd_left he0_dvd).coprime_dvd_right (mul_dvd_mul he1_dvd he2_dvd)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_0_12,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_12]
    rw [show e₀ * (e₁ * e₂) = e₀ * e₁ * e₂ by ring]
    push_cast
    ring

/-! ## Section 2: Exact `M₃ - M₄` off-diagonal cancellation -/

/-- Helper: Möbius expansion of `M₃` over `d ∈ g.divisors`. -/
private lemma m3_moebius_expand {g M u : ℕ} (hg_odd : Odd g) (hM : 0 < M) :
    (∑' m : ℕ, if Odd m ∧ Nat.Coprime m g then
        (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) =
      ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
        ∑' m' : ℕ, if Odd m' then
          (jacobiSym (m' : ℤ) u : ℂ) * (wSix ((m' : ℝ) / ((M : ℝ) / (d : ℝ))) : ℂ) else 0 := by
  have hg_pos : 0 < g := by rcases hg_odd with ⟨t, rfl⟩; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsum_wM : Summable (fun m : ℕ => wSix ((m : ℝ) / (M : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    have hinv2 : Summable (fun n : ℕ => ((M : ℝ) ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left ((M : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => wSix_nonneg _) (fun n => ?_) hinv2
    have h1 := wSix_le_inv_one_add_sq (((n + 1 : ℕ) : ℝ) / (M : ℝ))
    have hpos : 0 < (((n + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by positivity
    calc wSix (((n + 1 : ℕ) : ℝ) / (M : ℝ))
        ≤ 1 / (1 + (((n + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) := h1
      _ ≤ 1 / (((n + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := div_le_div_of_nonneg_left zero_le_one hpos (by linarith)
      _ = (M : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [div_pow, one_div, inv_div, div_eq_mul_inv]
  have hrew : (∑' m : ℕ, if Odd m ∧ Nat.Coprime m g then
      (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) =
      ∑' m : ℕ, ∑ d ∈ g.divisors,
        if Odd m ∧ d ∣ m then
          (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ)
        else 0 := by
    refine tsum_congr (fun m => ?_)
    by_cases hm : Odd m
    · have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
      have hmo := moebius_coprime_indicator_complex hg_pos hm_pos
      calc (if Odd m ∧ Nat.Coprime m g then (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0)
          = (if Nat.Coprime m g then (1 : ℂ) else 0) * ((jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ)) := by
            by_cases hc : Nat.Coprime m g <;> simp [hm, hc]
        _ = (∑ d ∈ g.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℂ) else 0) *
              ((jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ)) := by rw [← hmo]
        _ = ∑ d ∈ g.divisors, if Odd m ∧ d ∣ m then
              (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0 := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _
            by_cases hd : d ∣ m <;> simp [hm, hd, mul_assoc]
    · simp [hm]
  rw [hrew, Summable.tsum_finsetSum (fun d _ => by
    refine Summable.of_norm_bounded (hsum_wM.mul_left ‖(ArithmeticFunction.moebius d : ℂ)‖) (fun m => ?_)
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _)]
      have hj : ‖(jacobiSym (m : ℤ) u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        have : |jacobiSym (m : ℤ) u| ≤ 1 := by rcases jacobiSym.trichotomy (m : ℤ) u with h | h | h <;> simp [h]
        exact_mod_cast this
      calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖(jacobiSym (m : ℤ) u : ℂ)‖ * wSix ((m : ℝ) / (M : ℝ))
          ≤ ‖(ArithmeticFunction.moebius d : ℂ)‖ * 1 * wSix ((m : ℝ) / (M : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) (wSix_nonneg _)
        _ = ‖(ArithmeticFunction.moebius d : ℂ)‖ * wSix ((m : ℝ) / (M : ℝ)) := by ring
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (wSix_nonneg _))]
  apply Finset.sum_congr rfl; intro d hd
  have hd_dvd := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hg_pos
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ d := by omega
    have h2g : 2 ∣ g := h2.trans hd_dvd
    have h1 := Nat.odd_iff.mp hg_odd; have h3 := Nat.dvd_iff_mod_eq_zero.mp h2g; omega
  rw [← tsum_mul_left]
  have hsum_m' : Summable (fun m' : ℕ =>
      (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
        (if Odd m' then (jacobiSym (m' : ℤ) u : ℂ) * (wSix ((m' : ℝ) / ((M : ℝ) / (d : ℝ))) : ℂ) else 0)) := by
    refine Summable.of_norm_bounded ((hsum_wM.comp_injective (fun a b h => mul_left_cancel₀ hd_pos.ne' h)).mul_left
      ‖(ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ)‖) (fun m' => ?_)
    rw [norm_mul]
    split_ifs
    · rw [norm_mul (jacobiSym (m' : ℤ) u : ℂ), Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _)]
      have hj : ‖(jacobiSym (m' : ℤ) u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        have : |jacobiSym (m' : ℤ) u| ≤ 1 := by rcases jacobiSym.trichotomy (m' : ℤ) u with h | h | h <;> simp [h]
        exact_mod_cast this
      have harg : (m' : ℝ) / ((M : ℝ) / (d : ℝ)) = ((d * m' : ℕ) : ℝ) / (M : ℝ) := by
        push_cast; field_simp [(by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ)).ne', hM_pos.ne']
      rw [harg]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (wSix_nonneg _)) (norm_nonneg _)).trans
        (le_of_eq (by dsimp only [Function.comp_apply]; ring))
    · rw [norm_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) (wSix_nonneg _)
  have hhs : HasSum (fun m : ℕ => if Odd m ∧ d ∣ m then
      (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0)
      (∑' m' : ℕ, (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
        (if Odd m' then (jacobiSym (m' : ℤ) u : ℂ) * (wSix ((m' : ℝ) / ((M : ℝ) / (d : ℝ))) : ℂ) else 0)) := by
    rw [← hasSum_subtype_iff_of_support_subset (s := {m : ℕ | d ∣ m})
      (fun m hm => by
        simp only [Function.mem_support, ne_eq] at hm; by_contra h
        exact hm (ite_eq_right_of_eq_false _ _ (eq_false (fun hx => h hx.2))))]
    let eqv : ℕ ≃ {m : ℕ // d ∣ m} :=
      { toFun := fun m' => ⟨d * m', dvd_mul_right d m'⟩
        invFun := fun m => m.1 / d
        left_inv := fun m' => Nat.mul_div_cancel_left m' hd_pos
        right_inv := fun m => Subtype.ext (Nat.mul_div_cancel' m.2) }
    have hpoint : ∀ m' : ℕ,
        ((fun m => if Odd m ∧ d ∣ m then
            (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) ∘
          Subtype.val ∘ eqv) m' =
        (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
          (if Odd m' then (jacobiSym (m' : ℤ) u : ℂ) * (wSix ((m' : ℝ) / ((M : ℝ) / (d : ℝ))) : ℂ) else 0) := by
      intro m'
      dsimp only [Function.comp_apply, eqv, Equiv.coe_fn_mk]
      have hodd_iff : Odd (d * m') ↔ Odd m' := by rw [Nat.odd_mul]; exact and_iff_right hd_odd
      by_cases hm' : Odd m'
      · have hdm' : Odd (d * m') := hodd_iff.mpr hm'
        simp only [hdm', dvd_mul_right, and_self, ↓reduceIte, hm']
        rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
        have harg : (m' : ℝ) / ((M : ℝ) / (d : ℝ)) = ((d * m' : ℕ) : ℝ) / (M : ℝ) := by
          push_cast; field_simp [(by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ)).ne', hM_pos.ne']
        rw [harg]; ring
      · have hnot : ¬ Odd (d * m') := fun h => hm' (hodd_iff.mp h)
        simp [hm', hnot]
    exact eqv.hasSum_iff.mp (hsum_m'.hasSum.congr_fun hpoint)
  exact hhs.tsum_eq

/-- Helper: single-`d` Poisson + `pairK0` involution + `m₀ ≤ K` main/error split. -/
private lemma m3_single_d_split {d M K u₁ u₂ : ℕ}
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hM : 0 < M)
    (hu1_odd : Odd u₁) (hu1_sqf : Squarefree u₁)
    (hu2_odd : Odd u₂) (hu2_sqf : Squarefree u₂)
    (hcop_u : Nat.Coprime u₁ u₂) (hcop_du : Nat.Coprime d (u₁ * u₂))
    (hu2 : 2 ≤ u₁ * u₂) :
    let u := u₁ * u₂
    let I_W := ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2)
    (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
      (∑' m' : ℕ, if Odd m' then
        (jacobiSym (m' : ℤ) u : ℂ) * (wSix ((m' : ℝ) / ((M : ℝ) / (d : ℝ))) : ℂ) else 0) =
    ((ArithmeticFunction.moebius d : ℂ) *
      ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
        (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
          (Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) * I_W : ℝ) : ℂ)) +
    ((ArithmeticFunction.moebius d : ℂ) * (((M : ℝ) / (d : ℝ) / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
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
      else 0) +
    ((ArithmeticFunction.moebius d : ℂ) * (((M : ℝ) / (d : ℝ) / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
      ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
        ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ) +
             (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ) -
             ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ))) := by
  intro u I_W
  have : NeZero u := ⟨by omega⟩
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hu1_pos : 0 < u₁ := by rcases hu1_odd with ⟨t, rfl⟩; omega
  have hu2_pos : 0 < u₂ := by rcases hu2_odd with ⟨t, rfl⟩; omega
  have hu_pos : 0 < u := mul_pos hu1_pos hu2_pos
  have hu_odd : Odd u := hu1_odd.mul hu2_odd
  have hu_sqf : Squarefree u := (Nat.squarefree_mul hcop_u).mpr ⟨hu1_sqf, hu2_sqf⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set X : ℝ := (M : ℝ) / (d : ℝ)
  have hX_pos : 0 < X := div_pos hM_pos (by exact_mod_cast hd_pos)
  rw [poisson_oddSqf_three_scales hu2 hu_odd hu_sqf hX_pos]
  let G (k₀ : ℕ) : ℂ :=
    (1 / 2 : ℂ) * (∑' s : ℕ, if Nat.Coprime (s + 1) u then
        (wSixHat_jac u (((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0) +
    (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ, if Nat.Coprime (s + 1) u then
        (wSixHat_jac u (2 * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0) -
    ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ, if Nat.Coprime (s + 1) u then
        (wSixHat_jac u ((1 / 2 : ℝ) * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0)
  have hG_expand : ∀ k₀ : ℕ, 0 < k₀ → G k₀ =
      ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ((1 / 2 : ℂ) * (∑' s : ℕ, (wSixHat_jac u (((k₀ * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) +
           (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ, (wSixHat_jac u (2 * ((k₀ * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) -
           ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ, (wSixHat_jac u ((1 / 2 : ℝ) * ((k₀ * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ))) := by
    intro k₀ hk₀
    have hs_c : ∀ c : ℝ, 0 < c →
        (∑' s : ℕ, if Nat.Coprime (s + 1) u then (wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0) =
        ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors, (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑' s : ℕ, (wSixHat_jac u (c * ((k₀ * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) := fun c hc => by
      have harg : ∀ s : ℕ, c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ) =
          (c * (k₀ : ℝ) * X / (u : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ 2 := fun s => by push_cast; ring
      have hts_eq : (∑' s : ℕ, if Nat.Coprime (s + 1) u then (wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0) =
          ∑' s : ℕ, if Nat.Coprime (s + 1) u then (wSixHat_jac u ((c * (k₀ : ℝ) * X / (u : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ 2) : ℂ) else 0 :=
        tsum_congr (fun s => by
          split_ifs
          · exact congrArg (fun r : ℝ => (wSixHat_jac u r : ℂ)) (harg s)
          · rfl)
      rw [hts_eq, tsum_coprime_wSixHat_jac_eq hu1_pos hu2_pos hcop_u (by positivity)]
      apply Finset.sum_congr rfl; intro e₁ _; apply Finset.sum_congr rfl; intro e₂ _
      refine congrArg _ (tsum_congr (fun s => congrArg (fun r : ℝ => (wSixHat_jac u r : ℂ)) (by push_cast; ring)))
    have h1 := hs_c 1 zero_lt_one; simp only [one_mul] at h1
    have h2 := hs_c 2 two_pos
    have h3 := hs_c (1 / 2) (by norm_num)
    dsimp only [G]; rw [h1, h2, h3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e₁ _; apply Finset.sum_congr rfl; intro e₂ _; ring
  have hjac_dm : ∀ m₀ : ℕ, Odd m₀ → Squarefree m₀ →
      (jacobiSym (d : ℤ) u : ℂ) * (jacobiSym (pairK0 m₀ d : ℤ) u : ℂ) = (jacobiSym (m₀ : ℤ) u : ℂ) := by
    intro m₀ hm_odd hm_sqf
    have hprod := (pairK0_spec hd_odd hd_sqf hm_odd hm_sqf).2.2.1
    rw [← Int.cast_mul, ← jacobiSym.mul_left, ← Nat.cast_mul, hprod, Nat.cast_mul, Nat.cast_pow,
      jacobiSym.mul_left, Int.cast_mul]
    have hcop_b : Nat.Coprime (d / Nat.gcd d m₀) u :=
      hcop_du.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m₀))
    have hgcd_b : Int.gcd ((d / Nat.gcd d m₀ : ℕ) : ℤ) u = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop_b
    have hb1 : jacobiSym (((d / Nat.gcd d m₀ : ℕ) : ℤ) ^ 2) u = 1 :=
      jacobiSym.sq_one' hgcd_b
    rw [hb1, Int.cast_one, mul_one]
  let S_set : Set ℕ := {n : ℕ | Odd n ∧ Squarefree n}
  let inv_e : S_set ≃ S_set :=
    { toFun := fun n => ⟨pairK0 n.1 d, (pairK0_spec hd_odd hd_sqf n.2.1 n.2.2).1,
        (pairK0_spec hd_odd hd_sqf n.2.1 n.2.2).2.1⟩
      invFun := fun n => ⟨pairK0 n.1 d, (pairK0_spec hd_odd hd_sqf n.2.1 n.2.2).1,
        (pairK0_spec hd_odd hd_sqf n.2.1 n.2.2).2.1⟩
      left_inv := fun n => Subtype.ext (pairK0_invol hd_odd hd_sqf n.2.1 n.2.2)
      right_inv := fun n => Subtype.ext (pairK0_invol hd_odd hd_sqf n.2.1 n.2.2) }
  have hreindex : (jacobiSym (d : ℤ) u : ℂ) *
      (∑' k₀ : ℕ, if Odd k₀ ∧ Squarefree k₀ then (jacobiSym (k₀ : ℤ) u : ℂ) * G k₀ else 0) =
      ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0 := by
    rw [← tsum_mul_left]
    have hsub1 := tsum_subtype_eq_of_support_subset (s := S_set)
      (f := fun k₀ : ℕ => (jacobiSym (d : ℤ) u : ℂ) *
        (if Odd k₀ ∧ Squarefree k₀ then (jacobiSym (k₀ : ℤ) u : ℂ) * G k₀ else 0))
      (fun k₀ hk => by
        simp only [Function.mem_support, ne_eq] at hk; by_contra h
        have hn : ¬ (Odd k₀ ∧ Squarefree k₀) := h
        exact hk (by rw [ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]))
    have hsub2 := tsum_subtype_eq_of_support_subset (s := S_set)
      (f := fun m₀ : ℕ => if Odd m₀ ∧ Squarefree m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0)
      (fun m₀ hm => by
        simp only [Function.mem_support, ne_eq] at hm; by_contra h
        have hn : ¬ (Odd m₀ ∧ Squarefree m₀) := h
        exact hm (ite_eq_right_of_eq_false _ _ (eq_false hn)))
    rw [← hsub1, ← hsub2, ← inv_e.tsum_eq]
    refine tsum_congr (fun m₀ => ?_)
    have hspec := pairK0_spec hd_odd hd_sqf m₀.2.1 m₀.2.2
    dsimp only [Function.comp_apply, inv_e, Equiv.coe_fn_mk]
    simp only [hspec.1, hspec.2.1, m₀.2.1, m₀.2.2, and_self, ↓reduceIte]
    rw [← mul_assoc, hjac_dm m₀.1 m₀.2.1 m₀.2.2]
  have hsum_k0_c : ∀ c : ℝ, 0 < c → Summable (fun k₀ : ℕ =>
      if Odd k₀ ∧ Squarefree k₀ then
        (jacobiSym (k₀ : ℤ) u : ℂ) * ∑' s : ℕ, if Nat.Coprime (s + 1) u then
          (wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0
      else 0) := fun c hc => by
    have hnorm := summable_wSixHat_jac_sqf_sq hu_pos hX_pos hc
    have houter : Summable (fun k₀ : ℕ => ∑' s : ℕ, if Odd k₀ ∧ Squarefree k₀ then
        ‖(wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)‖ else 0) :=
      (hnorm.hasSum.prod_fiberwise (fun k₀ => (hnorm.prod_factor k₀).hasSum)).summable
    refine Summable.of_norm_bounded houter (fun k₀ => ?_)
    by_cases hk : Odd k₀ ∧ Squarefree k₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), norm_mul]
      have hj : ‖(jacobiSym (k₀ : ℤ) u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; have : |jacobiSym (k₀ : ℤ) u| ≤ 1 := by
          rcases jacobiSym.trichotomy (k₀ : ℤ) u with h | h | h <;> simp [h]
        exact_mod_cast this
      have hdom_s := hnorm.prod_factor k₀
      have hle_s : ∀ s : ℕ, ‖if Nat.Coprime (s + 1) u then
            (wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0‖ ≤
          if Odd k₀ ∧ Squarefree k₀ then
            ‖(wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)‖ else 0 := fun s => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
        by_cases hcop : Nat.Coprime (s + 1) u
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), norm_zero]; exact norm_nonneg _
      have hsn : Summable (fun s : ℕ => ‖if Nat.Coprime (s + 1) u then
          (wSixHat_jac u (c * ((k₀ * (s + 1) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) else 0‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_s hdom_s
      have hts := (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle_s hdom_s)
      exact (mul_le_mul hj hts (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), norm_zero]
      exact tsum_nonneg (fun s => by simp [hk])
  have hsum_k0 : Summable (fun k₀ : ℕ => if Odd k₀ ∧ Squarefree k₀ then (jacobiSym (k₀ : ℤ) u : ℂ) * G k₀ else 0) := by
    have h1 := (hsum_k0_c 1 zero_lt_one).mul_left (1 / 2 : ℂ)
    have h2 := (hsum_k0_c 2 two_pos).mul_left (jacobiSym (2 : ℤ) u : ℂ)
    have h3 := (hsum_k0_c (1 / 2) (by norm_num)).mul_left ((jacobiSym (2 : ℤ) u : ℂ) / 2)
    refine ((h1.add h2).sub h3).congr (fun k₀ => ?_)
    dsimp only [G]; by_cases hk : Odd k₀ ∧ Squarefree k₀
    · simp only [hk, and_self, ↓reduceIte, one_mul]; ring
    · simp [hk]
  have hsum_m0 : Summable (fun m₀ : ℕ => if Odd m₀ ∧ Squarefree m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0) := by
    have hsub : Summable (fun k₀ : S_set => (jacobiSym (d : ℤ) u : ℂ) * ((jacobiSym (k₀.1 : ℤ) u : ℂ) * G k₀.1)) :=
      ((hsum_k0.mul_left (jacobiSym (d : ℤ) u : ℂ)).subtype (fun n => Odd n ∧ Squarefree n)).congr
        (fun k₀ => by simp [k₀.2.1, k₀.2.2])
    have hsub2 : Summable (fun m₀ : S_set => (jacobiSym (m₀.1 : ℤ) u : ℂ) * G (pairK0 m₀.1 d)) :=
      (inv_e.summable_iff.mpr hsub).congr (fun m₀ => by
        dsimp only [Function.comp_apply, inv_e, Equiv.coe_fn_mk]
        rw [← mul_assoc, hjac_dm m₀.1 m₀.2.1 m₀.2.2])
    have hind : (fun m₀ : ℕ => if Odd m₀ ∧ Squarefree m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0) =
        S_set.indicator (fun m₀ : ℕ => (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d)) := by
      ext m₀; simp [Set.indicator, S_set]
    rw [hind, ← summable_subtype_iff_indicator]
    exact hsub2
  have hsplit_K : (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0) =
      (∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d)) +
      ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0 := by
    rw [← hsum_m0.sum_add_tsum_compl (s := oddSqf K)]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro m₀ hm₀
      have hmem : Odd m₀ ∧ Squarefree m₀ := by simp only [oddSqf, Finset.mem_filter] at hm₀; exact hm₀.2
      simp [hmem.1, hmem.2]
    · rw [← tsum_subtype_eq_of_support_subset (s := ((oddSqf K : Set ℕ)ᶜ))
        (f := fun m₀ : ℕ => if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0)
        (fun m₀ hm => by
          simp only [Function.mem_support, ne_eq] at hm
          simp only [Set.mem_compl_iff, Finset.mem_coe, oddSqf, Finset.mem_filter, Finset.mem_Icc]
          intro ⟨⟨_, hle⟩, _⟩; exact hm (ite_eq_right_of_eq_false _ _ (eq_false (by omega))))]
      refine tsum_congr (fun m₀ => ?_)
      have hnot_mem : m₀.1 ∉ oddSqf K := m₀.2
      by_cases h1 : Odd m₀.1 ∧ Squarefree m₀.1
      · have hgt : K < m₀.1 := by
          by_contra hle; apply hnot_mem
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by rcases h1.1 with ⟨t, ht⟩; omega, by omega⟩, h1⟩
        simp [h1.1, h1.2, hgt]
      · have hn : ¬ (Odd m₀.1 ∧ Squarefree m₀.1 ∧ K < m₀.1) := fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, hn]
  have hG_K : ∀ m₀ ∈ oddSqf K,
      ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) * ((jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d)) =
      (jacobiSym (m₀ : ℤ) u : ℂ) *
        (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
          (Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) * I_W : ℝ) : ℂ) +
      ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) * ((jacobiSym (m₀ : ℤ) u : ℂ) *
        ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) +
             (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) -
             ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ))) := by
    intro m₀ hm₀
    have hm_os : Odd m₀ ∧ Squarefree m₀ := by simp only [oddSqf, Finset.mem_filter] at hm₀; exact hm₀.2
    have hpk_pos : 0 < pairK0 m₀ d := by rcases (pairK0_spec hd_odd hd_sqf hm_os.1 hm_os.2).1 with ⟨t, ht⟩; omega
    rw [hG_expand (pairK0 m₀ d) hpk_pos]
    have he_split : ∀ e₁ ∈ u₁.divisors, ∀ e₂ ∈ u₂.divisors,
        ((1 / 2 : ℂ) * (∑' s : ℕ, (wSixHat_jac u (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) +
         (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ, (wSixHat_jac u (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) -
         ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ, (wSixHat_jac u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ))) =
        (((1 / 2 : ℝ) * (Real.sqrt (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)))⁻¹ * I_W : ℝ) : ℂ) +
        ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) +
         (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) -
         ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) := by
      intro e₁ he₁ e₂ he₂
      set β₀ : ℝ := ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)
      have hβ₀_pos : 0 < β₀ := by
        have he1p : 0 < e₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₁) hu1_pos
        have he2p : 0 < e₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₂) hu2_pos
        dsimp only [β₀]; positivity
      have hrew_s : ∀ c : ℝ,
          (∑' s : ℕ, (wSixHat_jac u (c * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) =
          (wSixHatSqErr u (c * β₀) : ℂ) + (((Real.sqrt (c * β₀))⁻¹ * I_W : ℝ) : ℂ) := fun c => by
        rw [← Complex.ofReal_tsum]
        have heq : (∑' s : ℕ, wSixHat_jac u (c * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ))) =
            ∑' s : ℕ, wSixHat_jac u ((c * β₀) * ((s + 1 : ℕ) : ℝ) ^ 2) :=
          tsum_congr (fun s => congrArg (wSixHat_jac u) (by dsimp only [β₀]; push_cast; ring))
        rw [heq]; unfold wSixHatSqErr; dsimp only [I_W]; push_cast; ring
      have hs1 := hrew_s 1; simp only [one_mul] at hs1
      have hs2 := hrew_s 2
      have hs3 := hrew_s (1 / 2)
      rw [hs1, hs2, hs3]
      have hcancel : (Real.sqrt (2 * β₀))⁻¹ - (1 / 2 : ℝ) * (Real.sqrt ((1 / 2 : ℝ) * β₀))⁻¹ = 0 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mul_inv, mul_inv, Real.sqrt_div zero_le_one, Real.sqrt_one, inv_div, div_one]
        have h2pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
        field_simp [h2pos]; nlinarith
      have hcancel_C : (jacobiSym (2 : ℤ) u : ℂ) * (((Real.sqrt (2 * β₀))⁻¹ * I_W : ℝ) : ℂ) -
          ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (((Real.sqrt ((1 / 2 : ℝ) * β₀))⁻¹ * I_W : ℝ) : ℂ) = 0 := by
        have h1 : (jacobiSym (2 : ℤ) u : ℂ) * (((Real.sqrt (2 * β₀))⁻¹ * I_W : ℝ) : ℂ) -
            ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (((Real.sqrt ((1 / 2 : ℝ) * β₀))⁻¹ * I_W : ℝ) : ℂ) =
            (jacobiSym (2 : ℤ) u : ℂ) * (I_W : ℂ) *
              (((Real.sqrt (2 * β₀))⁻¹ - (1 / 2 : ℝ) * (Real.sqrt ((1 / 2 : ℝ) * β₀))⁻¹ : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, hcancel, Complex.ofReal_zero, mul_zero]
      have h2eq : 2 * β₀ = 2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ) := by dsimp only [β₀]; ring
      have h3eq : (1 / 2 : ℝ) * β₀ = (1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ) := by dsimp only [β₀]; ring
      rw [h2eq, h3eq] at hcancel_C ⊢
      have h0eq : (1 / 2 : ℂ) * (((Real.sqrt β₀)⁻¹ * I_W : ℝ) : ℂ) = (((1 / 2 : ℝ) * (Real.sqrt β₀)⁻¹ * I_W : ℝ) : ℂ) := by
        push_cast; ring
      linear_combination hcancel_C + h0eq
    have hsum_e : (∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ((1 / 2 : ℂ) * (∑' s : ℕ, (wSixHat_jac u (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) +
           (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ, (wSixHat_jac u (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) -
           ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ, (wSixHat_jac u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)))) =
        (∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            (((1 / 2 : ℝ) * (Real.sqrt (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)))⁻¹ * I_W : ℝ) : ℂ)) +
        (∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) +
             (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) -
             ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e₁ he₁
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e₂ he₂
      rw [he_split e₁ he₁ e₂ he₂, mul_add]
    rw [hsum_e, mul_add, mul_add]
    refine congrArg (· + _) ?_
    have hme : (∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          (((1 / 2 : ℝ) * (Real.sqrt (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)))⁻¹ * I_W : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
          (Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X))) * I_W : ℝ) : ℂ) := by
      have ht : ∀ e₁ ∈ u₁.divisors, ∀ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            (((1 / 2 : ℝ) * (Real.sqrt (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)))⁻¹ * I_W : ℝ) : ℂ) =
          (((1 / 2 : ℝ) * Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X)) * I_W : ℝ) : ℂ) *
            ((((ArithmeticFunction.moebius e₁ : ℝ) / (e₁ : ℝ)) * ((ArithmeticFunction.moebius e₂ : ℝ) / (e₂ : ℝ)) : ℝ) : ℂ) := by
        intro e₁ he₁ e₂ he₂
        have he1p : (0 : ℝ) < (e₁ : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₁) hu1_pos
        have he2p : (0 : ℝ) < (e₂ : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₂) hu2_pos
        have hsq : Real.sqrt (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) =
            ((e₁ : ℝ) * (e₂ : ℝ)) * Real.sqrt ((pairK0 m₀ d : ℝ) * X / (u : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
            show (pairK0 m₀ d : ℝ) * ((e₁ : ℝ) * (e₂ : ℝ)) ^ 2 * X / (u : ℝ) =
              ((e₁ : ℝ) * (e₂ : ℝ)) ^ 2 * ((pairK0 m₀ d : ℝ) * X / (u : ℝ)) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos he1p he2p).le]
        have hinv : (Real.sqrt ((pairK0 m₀ d : ℝ) * X / (u : ℝ)))⁻¹ = Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), inv_div]
        rw [hsq, mul_inv, hinv]; push_cast; field_simp [he1p.ne', he2p.ne']
      calc (∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors, _)
          = ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (((1 / 2 : ℝ) * Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X)) * I_W : ℝ) : ℂ) *
                ((((ArithmeticFunction.moebius e₁ : ℝ) / (e₁ : ℝ)) * ((ArithmeticFunction.moebius e₂ : ℝ) / (e₂ : ℝ)) : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl; intro e₁ he₁; apply Finset.sum_congr rfl; intro e₂ he₂; exact ht e₁ he₁ e₂ he₂
        _ = (((1 / 2 : ℝ) * Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X)) * I_W : ℝ) : ℂ) *
              (((∑ e₁ ∈ u₁.divisors, (ArithmeticFunction.moebius e₁ : ℝ) / (e₁ : ℝ)) *
                (∑ e₂ ∈ u₂.divisors, (ArithmeticFunction.moebius e₂ : ℝ) / (e₂ : ℝ)) : ℝ) : ℂ) := by
            rw [Finset.sum_mul_sum, Complex.ofReal_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₁ _; rw [Complex.ofReal_sum, Finset.mul_sum]
        _ = _ := by
            rw [sum_moebius_div_eq_totient_div hu1_pos, sum_moebius_div_eq_totient_div hu2_pos]
            dsimp only [u]; rw [Nat.totient_mul hcop_u, Nat.cast_mul, Nat.cast_mul]; push_cast; ring
    rw [hme]
    have hsqrt_id : (X / Real.sqrt (u : ℝ)) * Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X)) =
        Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ) := by
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
      have hpkR : (0 : ℝ) < (pairK0 m₀ d : ℝ) := by exact_mod_cast hpk_pos
      rw [Real.sqrt_div huR.le, Real.sqrt_mul hpkR.le,
        show ((d * pairK0 m₀ d : ℕ) : ℝ) = (d : ℝ) * (pairK0 m₀ d : ℝ) by push_cast; ring,
        Real.sqrt_mul hdR.le]
      dsimp only [X]; rw [Real.sqrt_div hM_pos.le]
      have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdR.le
      field_simp [(Real.sqrt_pos.mpr huR).ne', (Real.sqrt_pos.mpr hpkR).ne',
        (Real.sqrt_pos.mpr hM_pos).ne', (Real.sqrt_pos.mpr hdR).ne', hdR.ne']
      nlinarith [hsqM, hsqd]
    have hcomb_C : ((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ((jacobiSym (m₀ : ℤ) u : ℂ) * (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
          Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X)) * I_W : ℝ) : ℂ)) =
        (jacobiSym (m₀ : ℤ) u : ℂ) * (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
          ((X / Real.sqrt (u : ℝ)) * Real.sqrt ((u : ℝ) / ((pairK0 m₀ d : ℝ) * X))) * I_W : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcomb_C, hsqrt_id]
  have hcomm1 : (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
      (((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ∑' k₀ : ℕ, if Odd k₀ ∧ Squarefree k₀ then (jacobiSym (k₀ : ℤ) u : ℂ) * G k₀ else 0) =
      (ArithmeticFunction.moebius d : ℂ) * (((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ((jacobiSym (d : ℤ) u : ℂ) *
          ∑' k₀ : ℕ, if Odd k₀ ∧ Squarefree k₀ then (jacobiSym (k₀ : ℤ) u : ℂ) * G k₀ else 0)) := by ring
  rw [hcomm1, hreindex, hsplit_K, mul_add, mul_add]
  have hK_part : (ArithmeticFunction.moebius d : ℂ) *
      (((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) * ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d)) =
      ((ArithmeticFunction.moebius d : ℂ) * ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
        (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
          (Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) * I_W : ℝ) : ℂ)) +
      ((ArithmeticFunction.moebius d : ℂ) * (((X / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
        ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) +
               (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ) -
               ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)))) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hG_K, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have htail_part : (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then (jacobiSym (m₀ : ℤ) u : ℂ) * G (pairK0 m₀ d) else 0) =
      ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
        (jacobiSym (m₀ : ℤ) u : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ((1 / 2 : ℂ) * (∑' s : ℕ, (wSixHat_jac u (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) +
               (jacobiSym (2 : ℤ) u : ℂ) * (∑' s : ℕ, (wSixHat_jac u (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)) -
               ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (∑' s : ℕ, (wSixHat_jac u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * X / (u : ℝ)) : ℂ)))
      else 0 := by
    refine tsum_congr (fun m₀ => ?_)
    split_ifs with h
    · have hpk_pos : 0 < pairK0 m₀ d := by rcases (pairK0_spec hd_odd hd_sqf h.1 h.2.1).1 with ⟨t, ht⟩; omega
      rw [hG_expand (pairK0 m₀ d) hpk_pos]
    · rfl
  rw [hK_part, htail_part]; dsimp only [X]; ring

/-- **Exact `M₃ - M₄` off-diagonal identity**:
for odd squarefree `g ≥ 1`, `M ≥ 1`, `K : ℕ`, and odd squarefree `u₁, u₂ ≥ 1` with `u₁ * u₂ ≥ 2`,
`Coprime u₁ u₂`, `Coprime g u₁`, `Coprime g u₂`, the main terms for `m₀ ≤ K` cancel identically,
leaving `M3TailTerm + M3ErrTerm - M4ErrTerm`. -/
theorem poisson_oddSqf_M3_sub_M4 {g M K u₁ u₂ : ℕ}
    (hg_odd : Odd g) (hg_sqf : Squarefree g) (hM : 0 < M)
    (hu1_odd : Odd u₁) (hu1_sqf : Squarefree u₁)
    (hu2_odd : Odd u₂) (hu2_sqf : Squarefree u₂)
    (hcop_u : Nat.Coprime u₁ u₂) (hcop_g1 : Nat.Coprime g u₁) (hcop_g2 : Nat.Coprime g u₂)
    (hu2 : 2 ≤ u₁ * u₂) :
    (∑' m : ℕ, if Odd m ∧ Nat.Coprime m g then
        (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) -
    (∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g),
        (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (g * (u₁ * u₂)) then
              wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0) : ℂ)) =
      M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂ := by
  set u := u₁ * u₂
  have hg_pos : 0 < g := by rcases hg_odd with ⟨t, rfl⟩; omega
  have hcop_gu : Nat.Coprime g u := hcop_g1.mul_right hcop_g2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let I_W : ℝ := ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2)
  let MainTerm : ℂ :=
    ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), (jacobiSym (m₀ : ℤ) u : ℂ) *
      (((1 / 2 : ℝ) * ((Nat.totient g : ℝ) / (g : ℝ)) * ((Nat.totient u : ℝ) / (u : ℝ)) *
        Real.sqrt ((M : ℝ) / (m₀ : ℝ)) * I_W : ℝ) : ℂ)
  have hM4_eq : (∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g),
      (jacobiSym (m₀ : ℤ) u : ℂ) *
        ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (g * u) then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0) : ℂ)) =
      MainTerm + M4ErrTerm g M K u₁ u₂ := by
    have hterm : ∀ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g),
        (jacobiSym (m₀ : ℤ) u : ℂ) *
          ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (g * u) then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0) : ℂ) =
        (jacobiSym (m₀ : ℤ) u : ℂ) *
          (((1 / 2 : ℝ) * ((Nat.totient g : ℝ) / (g : ℝ)) * ((Nat.totient u : ℝ) / (u : ℝ)) *
            Real.sqrt ((M : ℝ) / (m₀ : ℝ)) * I_W : ℝ) : ℂ) +
        (jacobiSym (m₀ : ℤ) u : ℂ) *
          ∑ e₀ ∈ g.divisors, ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₀ : ℂ) * (ArithmeticFunction.moebius e₁ : ℂ) *
              (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) := by
      intro m₀ hm₀
      have hm0_pos : 0 < m₀ := by
        have h1 := (Finset.mem_filter.mp hm₀).1
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at h1; exact h1.1.1
      rw [tsum_odd_coprime_wSix_eq hg_odd hu1_odd hu2_odd hcop_u hcop_g1 hcop_g2 hm0_pos hM, mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; rfl
  have hM3_split : (∑' m : ℕ, if Odd m ∧ Nat.Coprime m g then
      (jacobiSym (m : ℤ) u : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) =
      MainTerm + M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ := by
    rw [m3_moebius_expand hg_odd hM]
    have hd_eval : ∀ d ∈ g.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (jacobiSym (d : ℤ) u : ℂ) *
          (∑' m' : ℕ, if Odd m' then
            (jacobiSym (m' : ℤ) u : ℂ) * (wSix ((m' : ℝ) / ((M : ℝ) / (d : ℝ))) : ℂ) else 0) =
        ((ArithmeticFunction.moebius d : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
            (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
              (Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) * I_W : ℝ) : ℂ)) +
        ((ArithmeticFunction.moebius d : ℂ) * (((M : ℝ) / (d : ℝ) / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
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
          else 0) +
        ((ArithmeticFunction.moebius d : ℂ) * (((M : ℝ) / (d : ℝ) / Real.sqrt (u : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ((1 / 2 : ℂ) * (wSixHatSqErr u (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ) +
                 (jacobiSym (2 : ℤ) u : ℂ) * (wSixHatSqErr u (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ) -
                 ((jacobiSym (2 : ℤ) u : ℂ) / 2) * (wSixHatSqErr u ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / (u : ℝ)) : ℂ))) := by
      intro d hd
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hd_odd : Odd d := by
        rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ d := by omega
        have h2g := h2.trans hd_dvd; have h1 := Nat.odd_iff.mp hg_odd; have h3 := Nat.dvd_iff_mod_eq_zero.mp h2g; omega
      exact m3_single_d_split hd_odd (hg_sqf.squarefree_of_dvd hd_dvd) hM hu1_odd hu1_sqf hu2_odd hu2_sqf
        hcop_u (hcop_gu.coprime_dvd_left hd_dvd) hu2
    rw [Finset.sum_congr rfl hd_eval, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hmain_eq : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) u : ℂ) *
          (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
            (Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) * I_W : ℝ) : ℂ)) = MainTerm := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp only [MainTerm]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro m₀ hm₀
      have hm_os : Odd m₀ ∧ Squarefree m₀ := by simp only [oddSqf, Finset.mem_filter] at hm₀; exact hm₀.2
      have hpull : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((jacobiSym (m₀ : ℤ) u : ℂ) * (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
            (Real.sqrt (M : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) * I_W : ℝ) : ℂ))) =
          (jacobiSym (m₀ : ℤ) u : ℂ) * (((1 / 2 : ℝ) * ((Nat.totient u : ℝ) / (u : ℝ)) *
            Real.sqrt (M : ℝ) * I_W : ℝ) : ℂ) *
          ((∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _; push_cast; ring
      rw [hpull, moebius_sqfCore_inv_sqrt_sum hg_odd hg_sqf hm_os.1 hm_os.2]
      by_cases hcop : Nat.Coprime m₀ g
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop),
          Real.sqrt_div hM_pos.le]
        push_cast; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop)]; simp
    rw [hmain_eq]; rfl
  rw [hM3_split, hM4_eq]; ring

/-! ## Section 3: Universal coprime Möbius + Cauchy-Schwarz bilinear engine -/

/-- Quadratic reciprocity flip for `QuadSieveBound`: flipping `(n / m)` to `(m / n)` costs at most a factor `2`. -/
lemma quadSieveBound_flip {M N : ℕ} {B : ℝ} (_hB : 0 ≤ B) (hQ : QuadSieveBound M N B) :
    ∀ a : ℕ → ℂ, (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2) ≤
      2 * B * ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by
  intro a
  let a1 : ℕ → ℂ := fun n => if n % 4 = 1 then a n else 0
  let a3 : ℕ → ℂ := fun n => if n % 4 = 3 then a n else 0
  have hsplit : ∀ m ∈ oddSqf M,
      (∑ n ∈ oddSqf N, a n * (jacobiSym (m : ℤ) n : ℂ)) =
      (∑ n ∈ oddSqf N, a1 n * (jacobiSym (n : ℤ) m : ℂ)) +
      (if m % 4 = 1 then (1 : ℂ) else -1) * (∑ n ∈ oddSqf N, a3 n * (jacobiSym (n : ℤ) m : ℂ)) := by
    intro m hm
    have hm_odd : Odd m := by simp only [oddSqf, Finset.mem_filter] at hm; exact hm.2.1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    have hn_odd : Odd n := by simp only [oddSqf, Finset.mem_filter] at hn; exact hn.2.1
    have hrec := jacobiSym_reciprocity_mod4 hm_odd hn_odd
    have hmod_n : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp hn_odd; omega
    have hmod_m : m % 4 = 1 ∨ m % 4 = 3 := by have := Nat.odd_iff.mp hm_odd; omega
    dsimp only [a1, a3]
    rcases hmod_n with hn | hn <;> rcases hmod_m with hm | hm <;>
      (rw [hrec]; simp only [hn, hm, show ¬(1 = 3) by decide, show ¬(3 = 1) by decide,
        and_self, and_false, false_and, ↓reduceIte]; push_cast; ring)
  have hsq_le : ∀ z₁ z₂ : ℂ, ‖z₁ + z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := fun z₁ z₂ => by
    have h1 := norm_add_le z₁ z₂
    have h2 : ‖z₁ + z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have hterm : ∀ m ∈ oddSqf M,
      ‖∑ n ∈ oddSqf N, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 ≤
      2 * ‖∑ n ∈ oddSqf N, a1 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
      2 * ‖∑ n ∈ oddSqf N, a3 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
    intro m hm
    rw [hsplit m hm]
    have h1 := hsq_le (∑ n ∈ oddSqf N, a1 n * (jacobiSym (n : ℤ) m : ℂ))
      ((if m % 4 = 1 then (1 : ℂ) else -1) * ∑ n ∈ oddSqf N, a3 n * (jacobiSym (n : ℤ) m : ℂ))
    have hsgn : ‖if m % 4 = 1 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    rw [norm_mul, hsgn, one_mul] at h1
    exact h1
  have hnorm_split : (∑ n ∈ oddSqf N, ‖a1 n‖ ^ 2) + (∑ n ∈ oddSqf N, ‖a3 n‖ ^ 2) =
      ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    have hn_odd : Odd n := by simp only [oddSqf, Finset.mem_filter] at hn; exact hn.2.1
    have hmod_n : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp hn_odd; omega
    dsimp only [a1, a3]
    rcases hmod_n with hn | hn <;> simp [hn]
  calc ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2
      ≤ ∑ m ∈ oddSqf M, (2 * ‖∑ n ∈ oddSqf N, a1 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
          2 * ‖∑ n ∈ oddSqf N, a3 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) := Finset.sum_le_sum hterm
    _ = 2 * (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a1 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) +
        2 * (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a3 n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (B * ∑ n ∈ oddSqf N, ‖a1 n‖ ^ 2) + 2 * (B * ∑ n ∈ oddSqf N, ‖a3 n‖ ^ 2) := by
        linarith [hQ a1, hQ a3]
    _ = 2 * B * ((∑ n ∈ oddSqf N, ‖a1 n‖ ^ 2) + ∑ n ∈ oddSqf N, ‖a3 n‖ ^ 2) := by ring
    _ = 2 * B * ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by rw [hnorm_split]

/-- **Coprime bilinear bound from `QuadSieveBound`**:
if `QuadSieveBound M₀ N₁ B₁` and `QuadSieveBound M₀ N₂ B₂`, and `∀ u ∈ S₁ ∪ S₂, d(u) ≤ D_max`,
then for any `c : ℕ → ℂ` with `‖c m‖ ≤ 1` on `S_m ⊆ oddSqf M₀` and any `w₁, w₂ : ℕ → ℂ`:
`‖∑_{u₁ ∈ S₁} ∑_{u₂ ∈ S₂, Coprime u₁ u₂} w₁ u₁ * w₂ u₂ * ∑_{m ∈ S_m} c m * (m / (u₁ u₂))‖ ≤ 2 * D_max * √(B₁ B₂) * ‖w₁‖₂ * ‖w₂‖₂`. -/
theorem coprime_bilinear_bound {M₀ N₁ N₂ : ℕ} {B₁ B₂ D_max : ℝ}
    (hB1_nn : 0 ≤ B₁) (hB2_nn : 0 ≤ B₂) (hD_nn : 0 ≤ D_max)
    (hQ1 : QuadSieveBound M₀ N₁ B₁) (hQ2 : QuadSieveBound M₀ N₂ B₂)
    (S_m : Finset ℕ) (hSm : S_m ⊆ oddSqf M₀)
    (c : ℕ → ℂ) (hc : ∀ m ∈ S_m, ‖c m‖ ≤ 1)
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf N₁) (hS2 : S₂ ⊆ oddSqf N₂)
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (w₁ w₂ : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) else 0‖ ≤
      2 * D_max * Real.sqrt (B₁ * B₂) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
  set H := max N₁ N₂
  have hS1_pos : ∀ u ∈ S₁, 0 < u ∧ u ≤ N₁ := fun u hu => by
    have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hS2_pos : ∀ u ∈ S₂, 0 < u ∧ u ≤ N₂ := fun u hu => by
    have hm := hS2 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hcop_exp : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂,
      (if Nat.Coprime u₁ u₂ then (1 : ℂ) else 0) =
      ∑ h ∈ Finset.Icc 1 H, if h ∣ u₁ ∧ h ∣ u₂ then (ArithmeticFunction.moebius h : ℂ) else 0 := by
    intro u₁ hu1 u₂ hu2
    have hu1_p := hS1_pos u₁ hu1
    have hu2_p := hS2_pos u₂ hu2
    rw [← moebius_coprime_indicator_complex hu2_p.1 hu1_p.1]
    symm; rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext h; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd1, hd2⟩; exact ⟨⟨hd2, hu2_p.1.ne'⟩, hd1⟩
    · rintro ⟨⟨hd2, _⟩, hd1⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd1 hu1_p.1, le_trans (Nat.le_of_dvd hu1_p.1 hd1) (le_trans hu1_p.2 (le_max_left _ _))⟩, hd1, hd2⟩
  have hrew : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) else 0) =
      ∑ h ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius h : ℂ) *
        ∑ m ∈ S_m, c m *
          (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), w₁ u₁ * (jacobiSym (m : ℤ) u₁ : ℂ)) *
          (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), w₂ u₂ * (jacobiSym (m : ℤ) u₂ : ℂ)) := by
    have hstep1 : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          w₁ u₁ * w₂ u₂ * (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) else 0) =
        ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ h ∈ Finset.Icc 1 H,
          if h ∣ u₁ ∧ h ∣ u₂ then
            (ArithmeticFunction.moebius h : ℂ) * w₁ u₁ * w₂ u₂ *
              (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) u₁ : ℂ) * (jacobiSym (m : ℤ) u₂ : ℂ))
          else 0 := by
      apply Finset.sum_congr rfl; intro u₁ hu1
      apply Finset.sum_congr rfl; intro u₂ hu2
      have hjac : (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) =
          ∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) u₁ : ℂ) * (jacobiSym (m : ℤ) u₂ : ℂ) := by
        apply Finset.sum_congr rfl; intro m _
        have : NeZero u₁ := ⟨(hS1_pos u₁ hu1).1.ne'⟩
        have : NeZero u₂ := ⟨(hS2_pos u₂ hu2).1.ne'⟩
        rw [jacobiSym.mul_right, Int.cast_mul]; ring
      rw [hjac]
      set S_jac : ℂ := ∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) u₁ : ℂ) * (jacobiSym (m : ℤ) u₂ : ℂ)
      calc (if Nat.Coprime u₁ u₂ then w₁ u₁ * w₂ u₂ * S_jac else 0)
          = (if Nat.Coprime u₁ u₂ then (1 : ℂ) else 0) * (w₁ u₁ * w₂ u₂ * S_jac) := by
            by_cases hc : Nat.Coprime u₁ u₂ <;> simp [hc]
        _ = (∑ h ∈ Finset.Icc 1 H, if h ∣ u₁ ∧ h ∣ u₂ then (ArithmeticFunction.moebius h : ℂ) else 0) *
              (w₁ u₁ * w₂ u₂ * S_jac) := by rw [hcop_exp u₁ hu1 u₂ hu2]
        _ = _ := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro h _
            by_cases hd : h ∣ u₁ ∧ h ∣ u₂ <;> simp [hd]; ring
    rw [hstep1]
    have hswap : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ h ∈ Finset.Icc 1 H,
          if h ∣ u₁ ∧ h ∣ u₂ then
            (ArithmeticFunction.moebius h : ℂ) * w₁ u₁ * w₂ u₂ *
              (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) u₁ : ℂ) * (jacobiSym (m : ℤ) u₂ : ℂ))
          else 0) =
        ∑ h ∈ Finset.Icc 1 H, ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂,
          if h ∣ u₁ ∧ h ∣ u₂ then
            (ArithmeticFunction.moebius h : ℂ) * w₁ u₁ * w₂ u₂ *
              (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) u₁ : ℂ) * (jacobiSym (m : ℤ) u₂ : ℂ))
          else 0 := by
      calc _ = ∑ u₁ ∈ S₁, ∑ h ∈ Finset.Icc 1 H, ∑ u₂ ∈ S₂, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum]
    calc (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if h ∣ u₁ ∧ h ∣ u₂ then
            (ArithmeticFunction.moebius h : ℂ) * w₁ u₁ * w₂ u₂ *
              (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) u₁ : ℂ) * (jacobiSym (m : ℤ) u₂ : ℂ)) else 0)
        = ∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ∑ u₂ ∈ S₂.filter (fun u => h ∣ u),
            ∑ m ∈ S_m, (ArithmeticFunction.moebius h : ℂ) *
              (c m * (w₁ u₁ * (jacobiSym (m : ℤ) u₁ : ℂ)) * (w₂ u₂ * (jacobiSym (m : ℤ) u₂ : ℂ))) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u₁ _
          by_cases hd1 : h ∣ u₁
          · simp only [hd1, true_and, ↓reduceIte]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro u₂ _
            by_cases hd2 : h ∣ u₂
            · simp only [hd2, ↓reduceIte, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro m _; ring
            · simp [hd2]
          · simp [hd1]
      _ = ∑ m ∈ S_m, (ArithmeticFunction.moebius h : ℂ) *
            (c m * (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), w₁ u₁ * (jacobiSym (m : ℤ) u₁ : ℂ)) *
              (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), w₂ u₂ * (jacobiSym (m : ℤ) u₂ : ℂ))) := by
          calc _ = ∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ∑ m ∈ S_m, ∑ u₂ ∈ S₂.filter (fun u => h ∣ u), _ :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ m ∈ S_m, ∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ∑ u₂ ∈ S₂.filter (fun u => h ∣ u), _ :=
                Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro m _
                simp only [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_comm
  rw [hrew]
  have hh_bd : ∀ h ∈ Finset.Icc 1 H,
      ‖(ArithmeticFunction.moebius h : ℂ) *
        ∑ m ∈ S_m, c m *
          (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), w₁ u₁ * (jacobiSym (m : ℤ) u₁ : ℂ)) *
          (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), w₂ u₂ * (jacobiSym (m : ℤ) u₂ : ℂ))‖ ≤
      2 * Real.sqrt (B₁ * B₂) *
        Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
        Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by
    intro h _
    rw [norm_mul]
    have hmu : ‖(ArithmeticFunction.moebius h : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius h| ≤ 1 := by
        by_cases hsq : Squarefree h
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact_mod_cast this
    let A1 : ℕ → ℂ := fun m => ∑ u₁ ∈ S₁.filter (fun u => h ∣ u), w₁ u₁ * (jacobiSym (m : ℤ) u₁ : ℂ)
    let A2 : ℕ → ℂ := fun m => ∑ u₂ ∈ S₂.filter (fun u => h ∣ u), w₂ u₂ * (jacobiSym (m : ℤ) u₂ : ℂ)
    have hcs : ‖∑ m ∈ S_m, c m * A1 m * A2 m‖ ≤
        Real.sqrt (∑ m ∈ S_m, ‖A1 m‖ ^ 2) * Real.sqrt (∑ m ∈ S_m, ‖A2 m‖ ^ 2) := by
      have htri : ‖∑ m ∈ S_m, c m * A1 m * A2 m‖ ≤ ∑ m ∈ S_m, ‖A1 m‖ * ‖A2 m‖ := by
        calc _ ≤ ∑ m ∈ S_m, ‖c m * A1 m * A2 m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ S_m, ‖A1 m‖ * ‖A2 m‖ := Finset.sum_le_sum (fun m hm => by
              rw [norm_mul, norm_mul]
              calc ‖c m‖ * ‖A1 m‖ * ‖A2 m‖ ≤ 1 * ‖A1 m‖ * ‖A2 m‖ := by gcongr; exact hc m hm
                _ = ‖A1 m‖ * ‖A2 m‖ := by ring)
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq S_m (fun m => ‖A1 m‖) (fun m => ‖A2 m‖)
      have hle : ∑ m ∈ S_m, ‖A1 m‖ * ‖A2 m‖ ≤
          Real.sqrt (∑ m ∈ S_m, ‖A1 m‖ ^ 2) * Real.sqrt (∑ m ∈ S_m, ‖A2 m‖ ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        exact Real.le_sqrt_of_sq_le hsq
      exact htri.trans hle
    have hQ_sub : ∀ {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hQ : QuadSieveBound M₀ N B)
        (S : Finset ℕ) (hS : S ⊆ oddSqf N) (w : ℕ → ℂ),
        (∑ m ∈ S_m, ‖∑ u ∈ S.filter (fun u => h ∣ u), w u * (jacobiSym (m : ℤ) u : ℂ)‖ ^ 2) ≤
          2 * B * ∑ u ∈ S.filter (fun u => h ∣ u), ‖w u‖ ^ 2 := by
      intro N B hB hQ S hS w
      let f : ℕ → ℂ := fun u => if u ∈ S.filter (fun u => h ∣ u) then w u else 0
      have hsub_S : S.filter (fun u => h ∣ u) ⊆ oddSqf N := (Finset.filter_subset _ _).trans hS
      have h1 : (∑ m ∈ S_m, ‖∑ u ∈ S.filter (fun u => h ∣ u), w u * (jacobiSym (m : ℤ) u : ℂ)‖ ^ 2) ≤
          ∑ m ∈ oddSqf M₀, ‖∑ u ∈ oddSqf N, f u * (jacobiSym (m : ℤ) u : ℂ)‖ ^ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hSm (fun _ _ _ => sq_nonneg _)).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro m _
        congr 2
        have hrew_f : ∀ u : ℕ, f u * (jacobiSym (m : ℤ) u : ℂ) =
            if u ∈ S.filter (fun u => h ∣ u) then w u * (jacobiSym (m : ℤ) u : ℂ) else 0 := fun u => by
          dsimp only [f]; split_ifs <;> simp
        simp_rw [hrew_f, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun hu => ⟨hsub_S (Finset.mem_filter.mpr hu), hu⟩,
               fun ⟨_, hu⟩ => hu⟩
      have h2 := quadSieveBound_flip hB hQ f
      have h3 : (∑ u ∈ oddSqf N, ‖f u‖ ^ 2) = ∑ u ∈ S.filter (fun u => h ∣ u), ‖w u‖ ^ 2 := by
        have hrew_f : ∀ u : ℕ, ‖f u‖ ^ 2 = if u ∈ S.filter (fun u => h ∣ u) then ‖w u‖ ^ 2 else 0 := fun u => by
          dsimp only [f]; split_ifs <;> simp
        simp_rw [hrew_f, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨_, hu⟩ => hu,
               fun hu => ⟨hsub_S (Finset.mem_filter.mpr hu), hu⟩⟩
      rw [h3] at h2
      exact h1.trans h2
    have hQ1_app := hQ_sub hB1_nn hQ1 S₁ hS1 w₁
    have hQ2_app := hQ_sub hB2_nn hQ2 S₂ hS2 w₂
    calc ‖(ArithmeticFunction.moebius h : ℂ)‖ * ‖∑ m ∈ S_m, c m * A1 m * A2 m‖
        ≤ 1 * (Real.sqrt (∑ m ∈ S_m, ‖A1 m‖ ^ 2) * Real.sqrt (∑ m ∈ S_m, ‖A2 m‖ ^ 2)) :=
          mul_le_mul hmu hcs (norm_nonneg _) zero_le_one
      _ ≤ Real.sqrt (2 * B₁ * ∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (2 * B₂ * ∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by
          rw [one_mul]; exact mul_le_mul (Real.sqrt_le_sqrt hQ1_app) (Real.sqrt_le_sqrt hQ2_app)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (B₁ * B₂) *
          Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * B₁), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * B₂),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul hB1_nn]
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
          calc Real.sqrt 2 * Real.sqrt B₁ * Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
                (Real.sqrt 2 * Real.sqrt B₂ * Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2))
              = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt B₁ * Real.sqrt B₂) *
                Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
                Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by ring
            _ = 2 * (Real.sqrt B₁ * Real.sqrt B₂) *
                Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
                Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by rw [h2]
  have hsum_div : ∀ (S : Finset ℕ) (hS_pos : ∀ u ∈ S, 0 < u) (hD : ∀ u ∈ S, (u.divisors.card : ℝ) ≤ D_max)
      (w : ℕ → ℂ), (∑ h ∈ Finset.Icc 1 H, ∑ u ∈ S.filter (fun u => h ∣ u), ‖w u‖ ^ 2) ≤
        D_max * ∑ u ∈ S, ‖w u‖ ^ 2 := by
    intro S hS_pos hD w
    have hsw : (∑ h ∈ Finset.Icc 1 H, ∑ u ∈ S.filter (fun u => h ∣ u), ‖w u‖ ^ 2) =
        ∑ u ∈ S, (((Finset.Icc 1 H).filter (fun h => h ∣ u)).card : ℝ) * ‖w u‖ ^ 2 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hsub : (Finset.Icc 1 H).filter (fun h => h ∣ u) ⊆ u.divisors := fun h hh =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hh).2, (hS_pos u hu).ne'⟩
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hD u hu)) (sq_nonneg _)
  have hsum_h1 := hsum_div S₁ (fun u hu => (hS1_pos u hu).1) hD1 w₁
  have hsum_h2 := hsum_div S₂ (fun u hu => (hS2_pos u hu).1) hD2 w₂
  have hcs_h : (∑ h ∈ Finset.Icc 1 H,
      Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
      Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2)) ≤
      D_max * Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 H)
      (fun h => Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2))
      (fun h => Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2))
    simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
    have hle : (∑ h ∈ Finset.Icc 1 H,
          Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2)) ≤
        Real.sqrt (∑ h ∈ Finset.Icc 1 H, ∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
        Real.sqrt (∑ h ∈ Finset.Icc 1 H, ∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
      exact Real.le_sqrt_of_sq_le hsq
    calc (∑ h ∈ Finset.Icc 1 H,
            Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
            Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2))
        ≤ Real.sqrt (D_max * ∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (D_max * ∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) :=
          hle.trans (mul_le_mul (Real.sqrt_le_sqrt hsum_h1) (Real.sqrt_le_sqrt hsum_h2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (Real.sqrt D_max * Real.sqrt D_max) * Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
          rw [Real.sqrt_mul hD_nn, Real.sqrt_mul hD_nn]; ring
      _ = D_max * Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
          rw [Real.mul_self_sqrt hD_nn]
  refine (norm_sum_le _ _).trans ?_
  calc (∑ h ∈ Finset.Icc 1 H,
          ‖(ArithmeticFunction.moebius h : ℂ) *
            ∑ m ∈ S_m, c m *
              (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), w₁ u₁ * (jacobiSym (m : ℤ) u₁ : ℂ)) *
              (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), w₂ u₂ * (jacobiSym (m : ℤ) u₂ : ℂ))‖)
      ≤ ∑ h ∈ Finset.Icc 1 H,
          2 * Real.sqrt (B₁ * B₂) *
            Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
            Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := Finset.sum_le_sum hh_bd
    _ = (2 * Real.sqrt (B₁ * B₂)) * ∑ h ∈ Finset.Icc 1 H,
          Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => h ∣ u), ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => h ∣ u), ‖w₂ u₂‖ ^ 2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; ring
    _ ≤ (2 * Real.sqrt (B₁ * B₂)) * (D_max * Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_h (by positivity)
    _ = 2 * D_max * Real.sqrt (B₁ * B₂) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by ring

/-- Dyadic divisor `L²`-norm sum bound: for any `E ≥ 1` and `S ⊆ Finset ℕ` with `∀ u ∈ S, 0 < u ∧ d(u) ≤ D_max`,
`∑_{e ∈ [E, 2 E)} √(∑_{u ∈ S, e ∣ u} ‖w u‖²) ≤ √E * √D_max * √(∑_{u ∈ S} ‖w u‖²)`. -/
lemma sum_dyadic_divisors_l2_le {E : ℕ} {D_max : ℝ} (hD_nn : 0 ≤ D_max)
    (S : Finset ℕ) (hS_pos : ∀ u ∈ S, 0 < u) (hD : ∀ u ∈ S, (u.divisors.card : ℝ) ≤ D_max)
    (w : ℕ → ℂ) :
    (∑ e ∈ Finset.Ico E (2 * E), Real.sqrt (∑ u ∈ S.filter (fun u => e ∣ u), ‖w u‖ ^ 2)) ≤
      Real.sqrt (E : ℝ) * Real.sqrt D_max * Real.sqrt (∑ u ∈ S, ‖w u‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico E (2 * E)) (fun _ => (1 : ℝ))
    (fun e => Real.sqrt (∑ u ∈ S.filter (fun u => e ∣ u), ‖w u‖ ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hcs
  have hcard : 2 * E - E = E := by omega
  rw [hcard] at hcs
  have hdouble : (∑ e ∈ Finset.Ico E (2 * E), ∑ u ∈ S.filter (fun u => e ∣ u), ‖w u‖ ^ 2) ≤
      D_max * ∑ u ∈ S, ‖w u‖ ^ 2 := by
    have hsw : (∑ e ∈ Finset.Ico E (2 * E), ∑ u ∈ S.filter (fun u => e ∣ u), ‖w u‖ ^ 2) =
        ∑ u ∈ S, (((Finset.Ico E (2 * E)).filter (fun e => e ∣ u)).card : ℝ) * ‖w u‖ ^ 2 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hsub : (Finset.Ico E (2 * E)).filter (fun e => e ∣ u) ⊆ u.divisors := fun e he =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2, (hS_pos u hu).ne'⟩
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hD u hu)) (sq_nonneg _)
  have hle : (∑ e ∈ Finset.Ico E (2 * E), Real.sqrt (∑ u ∈ S.filter (fun u => e ∣ u), ‖w u‖ ^ 2)) ≤
      Real.sqrt ((E : ℝ) * (D_max * ∑ u ∈ S, ‖w u‖ ^ 2)) :=
    Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg E)))
  rw [Real.sqrt_mul (Nat.cast_nonneg E), Real.sqrt_mul hD_nn, ← mul_assoc] at hle
  exact hle

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
