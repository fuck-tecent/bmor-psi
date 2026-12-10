import Mathlib
import Conjectures.Goldbach.KcTargetThm18SupIntervals.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Perron
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks

/-!
Weighted Perron separation for multiplier-dependent intervals `J(a) = [u a, v a]`
in `Conjectures.Goldbach.KcTargetThm18SupIntervals`.

Separates `1_{u a ≤ m * n ≤ v a}` via `KcThm16Perron.perronKernel` using a universal
positive envelope `Menv B_log t = (max (1 / B_log) |t|)⁻¹`, reducing multiplier-dependent
intervals to `Prop103iWeightedStmt` + `Lem109Stmt` + an elementary coprime congruence count.
-/

noncomputable section

open Finset Complex MeasureTheory Filter ArithmeticFunction KcThm16 KcThm16Perron
open scoped BigOperators Classical ArithmeticFunction.Moebius

namespace KcThm18

/-! ### Section 1: Universal Perron envelope `Menv` -/

/-- Universal positive envelope bounding `‖perronKernel α β t‖` uniformly over all intervals
with `log (β / α) / (2 * π) ≤ B_log`. -/
def Menv (B_log t : ℝ) : ℝ :=
  (max (1 / B_log) |t|)⁻¹

lemma Menv_pos {B_log : ℝ} (hB : 0 < B_log) (t : ℝ) : 0 < Menv B_log t := by
  unfold Menv
  exact inv_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))

lemma continuous_Menv {B_log : ℝ} (hB : 0 < B_log) : Continuous (Menv B_log) := by
  unfold Menv
  exact (continuous_const.max continuous_abs).inv₀ fun t =>
    ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr hB) (le_max_left _ _))

lemma norm_perronKernel_le_Menv {α β B_log : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hB : 0 < B_log) (hlog : (Real.log β - Real.log α) / (2 * Real.pi) ≤ B_log) (t : ℝ) :
    ‖perronKernel α β t‖ ≤ Menv B_log t := by
  unfold Menv
  by_cases ht : |t| ≤ 1 / B_log
  · rw [max_eq_left ht, one_div, inv_inv]
    exact (norm_perronKernel_le_const hα hαβ t).trans hlog
  · have ht' : 1 / B_log < |t| := lt_of_not_ge ht
    have htp : 0 < |t| := lt_trans (one_div_pos.mpr hB) ht'
    have htne : t ≠ 0 := abs_pos.mp htp
    rw [max_eq_right ht'.le, ← one_div]
    exact norm_perronKernel_le_inv hα hαβ htne

lemma integral_Menv_le {B_log T : ℝ} (hB : 1 ≤ B_log) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, Menv B_log t ≤ 2 + 2 * Real.log (T * B_log) := by
  have hB0 : 0 < B_log := by linarith
  have hT0 : 0 < T := by linarith
  let r : ℝ := 1 / B_log
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; rw [div_le_one hB0]; exact hB
  have hrT : r ≤ T := hr1.trans hT
  have hI : ∀ a b : ℝ, IntervalIntegrable (Menv B_log) volume a b :=
    fun a b => (continuous_Menv hB0).intervalIntegrable a b
  have hsplit : ∫ t in (-T)..T, Menv B_log t =
      (∫ t in (-T)..(-r), Menv B_log t) + (∫ t in (-r)..r, Menv B_log t) +
        (∫ t in r..T, Menv B_log t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hI (-T) (-r)) (hI (-r) r)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hI (-T) r) (hI r T)
    linarith
  have hmid : ∫ t in (-r)..r, Menv B_log t = 2 := by
    have hcongr : ∫ t in (-r)..r, Menv B_log t = ∫ _t in (-r)..r, B_log := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have habs : |t| ≤ r := abs_le.mpr ⟨ht.1, ht.2⟩
      unfold Menv
      rw [max_eq_left habs]
      dsimp [r]; rw [one_div, inv_inv]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [r]; field_simp [hB0.ne']; ring
  have hright : ∫ t in r..T, Menv B_log t = Real.log (T * B_log) := by
    have hcongr : ∫ t in r..T, Menv B_log t = ∫ t in r..T, t⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hrT] at ht
      have ht0 : 0 ≤ t := hr0.le.trans ht.1
      unfold Menv
      rw [abs_of_nonneg ht0, max_eq_right ht.1]
    rw [hcongr, integral_inv (by
      rw [Set.uIcc_of_le hrT]
      intro h0; linarith [h0.1])]
    dsimp [r]
    rw [div_eq_mul_inv, one_div, inv_inv]
  have hleft : ∫ t in (-T)..(-r), Menv B_log t = Real.log (T * B_log) := by
    have hcongr : ∫ t in (-T)..(-r), Menv B_log t = ∫ t in (-T)..(-r), (-t)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht0 : t ≤ 0 := ht.2.trans (by linarith)
      unfold Menv
      rw [abs_of_nonpos ht0, max_eq_right (by dsimp [r] at ht; linarith [ht.2])]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x⁻¹) (a := -T) (b := -r)
    simp only [neg_neg] at hsub
    rw [hsub, integral_inv (by
      rw [Set.uIcc_of_le hrT]
      intro h0; linarith [h0.1])]
    dsimp [r]
    rw [div_eq_mul_inv, one_div, inv_inv]
  linarith

/-! ### Section 2: Elementary log lower bound and coprime congruence count -/

private lemma abs_log_div_ge {y x M : ℝ} (hy : 0 < y) (hx : 0 < x)
    (hyM : y ≤ M) (hxM : x ≤ M) :
    |y - x| / M ≤ |Real.log (y / x)| := by
  have hM : 0 < M := lt_of_lt_of_le hy hyM
  have hstep : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ M → (b - a) / M ≤ Real.log (b / a) := by
    intro a b ha hab hbM
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 : 1 - a / b ≤ Real.log (b / a) := by
      have hne := Real.add_one_le_exp (-(Real.log (b / a)))
      rw [Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div] at hne
      linarith
    have h2 : (b - a) / b = 1 - a / b := by field_simp [hb.ne']
    have h3 : (b - a) / M ≤ (b - a) / b :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb hbM
    linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hxy))]
    exact hstep x y hx hxy hyM
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
    have hlog_neg : Real.log (y / x) ≤ 0 :=
      Real.log_nonpos (div_pos hy hx).le ((div_le_one hx).mpr hyx)
    rw [abs_of_nonpos hlog_neg, ← Real.log_inv, inv_div]
    exact hstep y x hy hyx hxM

/-- Elementary congruence count: for `Nat.Coprime m a` and `1 ≤ a`, at most `(hi - lo) / a + 1`
elements `n ∈ Ioc lo hi` satisfy `m * n < N ∧ a ∣ (N - m * n)`. -/
private lemma card_Ioc_cong_le {N a m lo hi : ℕ} (ha : 1 ≤ a) (hcop : Nat.Coprime m a) :
    ((Finset.Ioc lo hi).filter (fun n => m * n < N ∧ a ∣ (N - m * n))).card ≤
      (hi - lo) / a + 1 := by
  let S := (Finset.Ioc lo hi).filter (fun n => m * n < N ∧ a ∣ (N - m * n))
  let f : ℕ → ℕ := fun n => (n - lo - 1) / a
  have hmaps : Set.MapsTo f (↑S : Set ℕ) (↑(Finset.range ((hi - lo) / a + 1)) : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_range, S, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    dsimp only [f]
    have hle : n - lo - 1 ≤ hi - lo := by omega
    have hdiv : (n - lo - 1) / a ≤ (hi - lo) / a := Nat.div_le_div_right hle
    omega
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    by_contra hne
    have hord : ∀ x y : ℕ, lo < x → x < y → m * x < N → m * y < N →
        a ∣ (N - m * x) → a ∣ (N - m * y) → f x = f y → False := by
      intro x y hx hxy hmx hmy hdx hdy hfeq
      have hdiff : (N - m * x) - (N - m * y) = m * (y - x) := by
        have hle1 : m * x ≤ m * y := Nat.mul_le_mul_left m hxy.le
        have hle2 : m * y ≤ N := hmy.le
        rw [Nat.mul_sub]
        omega
      have hdvd_m : a ∣ m * (y - x) := by
        rw [← hdiff]
        exact Nat.dvd_sub hdx hdy
      have hdvd : a ∣ (y - x) := (hcop.symm.dvd_of_dvd_mul_left hdvd_m)
      have ha_le : a ≤ y - x := Nat.le_of_dvd (by omega) hdvd
      have hdiv_lt : (x - lo - 1) / a < (y - lo - 1) / a := by
        have hstep : x - lo - 1 + a ≤ y - lo - 1 := by omega
        have h1 : (x - lo - 1) / a + 1 = (x - lo - 1 + a) / a := by
          rw [Nat.add_div_right _ (by omega : 0 < a)]
        have h2 : (x - lo - 1 + a) / a ≤ (y - lo - 1) / a := Nat.div_le_div_right hstep
        omega
      exact (ne_of_lt hdiv_lt) hfeq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord n₁ n₂ hn₁.1.1 hlt hn₁.2.1 hn₂.2.1 hn₁.2.2 hn₂.2.2 heq
    · exact hord n₂ n₁ hn₂.1.1 hgt hn₂.2.1 hn₁.2.1 hn₂.2.2 hn₁.2.2 heq.symm
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq (Finset.card_range _)

private lemma norm_cpow_It_local {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ‖(m : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
  simp [Real.rpow_zero]

private lemma cont_cpow_nat_local (y : ℕ) (hy : 1 ≤ y) :
    Continuous (fun t : ℝ => ((y : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) := by
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have heq : (fun t : ℝ => ((y : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) =
      fun t : ℝ => Complex.exp ((Real.log (y : ℝ) : ℂ) * (Complex.I * (t : ℂ))) := by
    ext t
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'),
      Complex.ofReal_log hy0.le]
  rw [heq]
  exact Complex.continuous_exp.comp
    (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))

private lemma rough_iff_local {z : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  constructor
  · rintro (rfl | h) p hp
    · omega
    · have hmin : m.minFac ≤ p := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp)
      exact lt_of_lt_of_le h (by exact_mod_cast hmin)
  · intro h
    right
    exact h m.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩)

private lemma weighted_perron_sum_algebra {Fam : Finset ℕ} {V LC sT N M₁ ZL Δ : ℝ}
    (hV : 0 < V) (hLC : 0 ≤ LC) (hsT : 0 < sT) (hN : 0 ≤ N) (hZL : 0 ≤ ZL) (hΔ : 0 ≤ Δ)
    (hVsum : ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) ≤ V)
    (hFM : V⁻¹ * (Fam.card : ℝ) * M₁ ≤ N / sT) :
    (∑ a ∈ Fam, V⁻¹ * LC * (16 / sT * (N / (a : ℝ) + M₁) + ZL * (4 * Δ / (a : ℝ) + 8 * M₁))) ≤
      LC * (16 / sT * (N + N / sT) + ZL * (4 * Δ + 8 * (N / sT))) := by
  have hsum_div : ∀ X : ℝ, (∑ a ∈ Fam, X / (a : ℝ)) = X * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) := fun X => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hrew : (∑ a ∈ Fam, V⁻¹ * LC * (16 / sT * (N / (a : ℝ) + M₁) + ZL * (4 * Δ / (a : ℝ) + 8 * M₁))) =
      LC * (16 / sT * (N * (V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) + V⁻¹ * (Fam.card : ℝ) * M₁) +
        ZL * (4 * Δ * (V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) + 8 * (V⁻¹ * (Fam.card : ℝ) * M₁))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_div N, hsum_div (4 * Δ),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hrew]
  have hVinv_sum : V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hV]; exact hVsum
  have hA : N * (V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) + V⁻¹ * (Fam.card : ℝ) * M₁ ≤ N + N / sT := by
    have h1 := mul_le_mul_of_nonneg_left hVinv_sum hN; linarith
  have hB : 4 * Δ * (V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) + 8 * (V⁻¹ * (Fam.card : ℝ) * M₁) ≤
      4 * Δ + 8 * (N / sT) := by
    have h1 := mul_le_mul_of_nonneg_left hVinv_sum (show 0 ≤ 4 * Δ by positivity); linarith
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hA (by positivity))
    (mul_le_mul_of_nonneg_left hB hZL)) hLC

/-! ### Section 3: Main theorem `prop103_ii_weighted_intervals` -/

set_option maxHeartbeats 3000000 in
/-- Weighted Proposition 10.3(ii) with arbitrary signs `|ε a| ≤ 1` and multiplier-dependent
intervals `[u a, v a] ⊆ [L ^ (-γ₀) * N, (1 - L ^ (-γ₀)) * N]`. -/
theorem prop103_ii_weighted_intervals
    (hGRH : GRHHyp) (h103w : Prop103iWeightedStmt) (h109 : Lem109Stmt) (hZF : ZeroFree)
    (θ₂ ζ ϱ ι δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        let z := Real.exp (L ^ ζ)
        ∀ (lam : ℕ → ℝ), Family N k lam B₀' θ₂ →
        ∀ (M₁ M₂ : ℕ), Ranges103 N δ γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
        ∀ (β : ℕ → ℂ),
          (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)) →
          (∀ n, ‖β n‖ ≤ L ^ C) →
        ∀ (u v : ℕ → ℕ) (ε : ℕ → ℝ),
          (∀ a ∈ (Finset.Icc 1 N).filter (InA N k lam),
            L ^ (-γ₀) * (N : ℝ) ≤ (u a : ℝ) ∧ u a ≤ v a ∧ (v a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ)) →
          (∀ a, |ε a| ≤ 1) →
        ∀ (c : ℕ → ℂ), (∀ q, ‖c q‖ ≤ 1) →
          let α₀ : ℕ → ℂ := fun m =>
            if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
              ((μ m : ℤ) : ℂ)
            else 0
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
              α₀ m * β n * GextWInt N k lam u v ε c ((N : ℤ) - (m : ℤ) * (n : ℤ)) (m * n)‖ ≤
            K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by
  obtain ⟨β₀, hβ₀, hzf⟩ := hZF
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, _, hK₁, N₁, hN₁16, h103⟩ :=
    h103w hGRH θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2 hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  obtain ⟨N₂, hM109⟩ := h109 β₀ hβ₀ hzf δ 1 A₀ A₁ ζ hδ zero_lt_one hA₀ hA₁ (hθ₂.trans hθ₂ζ) hζ1
  -- Perron height T = L ^ Z with Z = 4 * (E / 2 + C + 4)
  set Z : ℝ := 4 * (E / 2 + C + 4) with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; positivity
  -- Asymptotic thresholds
  have hNcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogT : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNcast
  have hev_TZ : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ Z ≤ (N : ℝ) ∧
      Real.log (N : ℝ) ^ (Z / 2 + 2) ≤ (N : ℝ) ^ (δ / 2) ∧
      Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) < Real.exp (Real.log (N : ℝ) ^ ζ) ∧
      Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ (δ / 4) ∧
      Real.log (N : ℝ) ^ γ₀ ≤ (N : ℝ) ^ (δ / 4) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop Z zero_lt_one).bound (show (0 : ℝ) < 1 by norm_num)
    have h2 := (isLittleO_log_rpow_rpow_atTop (Z / 2 + 2) (by positivity : 0 < δ / 2)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h3 := (tendsto_rpow_atTop (sub_pos.mpr hθ₂ζ)).comp hLogT
    have h4 := (tendsto_rpow_atTop (show 0 < 1 - θ₂ by linarith)).comp hLogT
    have h5 := (isLittleO_log_rpow_rpow_atTop γ₀ (by positivity : 0 < δ / 4)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop (16 : ℕ), hLogT.eventually_ge_atTop (Real.exp 20),
      hNcast.eventually h1, hNcast.eventually h2, h3.eventually_gt_atTop (2 * (k : ℝ)),
      h4.eventually_ge_atTop (8 * (k : ℝ) / δ), hNcast.eventually h5]
      with N hN16 hL20 h1' h2' h3' h4' h5'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hL20
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), Real.rpow_one] at h1'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h2' h5'
    have h3'' : 2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ < Real.log (N : ℝ) ^ ζ := by
      have hm := mul_lt_mul_of_pos_right h3' (Real.rpow_pos_of_pos hLpos θ₂)
      dsimp only [Function.comp] at hm
      rw [← Real.rpow_add hLpos, sub_add_cancel] at hm
      exact hm
    have h4'' : 2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ ≤ (δ / 4) * Real.log (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h4' (Real.rpow_nonneg hLpos.le θ₂)
      dsimp only [Function.comp] at hm
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hm
      have hmul := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ δ / 4 by positivity)
      have hsimp : δ / 4 * (8 * (k : ℝ) / δ * Real.log (N : ℝ) ^ θ₂) =
          2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ := by field_simp [hδ.ne']; ring
      linarith
    have hexp4 : Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ (δ / 4) := by
      rw [Real.rpow_def_of_pos hNpos]
      exact Real.exp_le_exp.mpr (by linarith)
    exact ⟨by linarith, by linarith, Real.exp_lt_exp.mpr h3'', hexp4, by linarith⟩
  have hev_log : ∀ᶠ N : ℕ in atTop,
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      2 + 2 * Real.log (Real.log (N : ℝ) ^ Z * (2 * (γ₀ + 1) * Real.log (Real.log (N : ℝ)) + 4)) ≤
        (2 * Z + 10) * Real.log (Real.log (N : ℝ)) ∧
      (N : ℝ) ^ (δ / 4) ≥ (30 : ℝ) ^ k * 4 := by
    have hpow := (tendsto_rpow_atTop (show 0 < δ / 4 by positivity)).comp hNcast
    have hlog2 : ∀ᶠ L : ℝ in atTop,
        2 * (γ₀ + 1) * Real.log L + 4 ≤ L ^ 2 := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).bound
        (show 0 < 1 / (4 * (γ₀ + 1)) by positivity)
      filter_upwards [ho, eventually_ge_atTop (4 : ℝ)] with L hL hL4
      have hL0 : 0 < L := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
      have hpos : 0 < 2 * (γ₀ + 1) := by positivity
      have hm := mul_le_mul_of_nonneg_left hL hpos.le
      have h4 : (4 : ℝ) ≤ L ^ (2 : ℝ) / 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      have hmul : 2 * (γ₀ + 1) * (1 / (4 * (γ₀ + 1)) * L ^ (2 : ℝ)) = L ^ (2 : ℝ) / 2 := by
        field_simp [hpos.ne']; ring
      have hsq : L ^ (2 : ℝ) = L ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [← hsq]; linarith
    filter_upwards [hLogT.eventually_ge_atTop (Real.exp 20), hLogT.eventually hlog2,
      hpow.eventually_ge_atTop ((30 : ℝ) ^ k * 4)] with N hL20 hLsq hNδ
    have hL0 : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hL20
    have hlogL20 : 20 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos 20) hL20
      rwa [Real.log_exp] at this
    have hLsq' : 2 * (γ₀ + 1) * Real.log (Real.log (N : ℝ)) + 4 ≤ Real.log (N : ℝ) ^ (2 : ℝ) := by
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprod : Real.log (N : ℝ) ^ Z * (2 * (γ₀ + 1) * Real.log (Real.log (N : ℝ)) + 4) ≤
        Real.log (N : ℝ) ^ (Z + 2) := by
      rw [Real.rpow_add hL0]
      exact mul_le_mul_of_nonneg_left hLsq' (Real.rpow_nonneg hL0.le _)
    have hlog_le : Real.log (Real.log (N : ℝ) ^ Z * (2 * (γ₀ + 1) * Real.log (Real.log (N : ℝ)) + 4)) ≤
        (Z + 2) * Real.log (Real.log (N : ℝ)) := by
      calc _ ≤ Real.log (Real.log (N : ℝ) ^ (Z + 2)) :=
            Real.log_le_log (by positivity) hprod
        _ = (Z + 2) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hL0 _
    exact ⟨hL20, by linarith, hNδ⟩
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hev_TZ.and (hev_log.and (eventually_ge_atTop (max (max N₁ N₂) 64))))
  let K_out : ℝ := (2 * Z + 10) * K₁ + (30 : ℝ) ^ k * (100 * (2 * Z + 12)) + 1
  refine ⟨B₀, K_out, hB₀2, by dsimp [K_out]; positivity, N₃, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hLZN, hLZ_Nδ, hexp_z, hexp_Nδ, hLγ_Nδ⟩, ⟨hL20, hMenv_int, hNδ_30⟩, hNmax⟩ := hN₃ N hN
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNmax
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNmax
  have hN64 : 64 ≤ N := (le_max_right _ _).trans hNmax
  have : NeZero N := ⟨by omega⟩
  dsimp only
  set L := Real.log (N : ℝ) with hLdef
  set z := Real.exp (L ^ ζ) with hzdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hlogL20 : 20 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rwa [Real.log_exp] at this
  have hlogL1 : 1 ≤ Real.log L := by linarith
  intro lam hfam M₁ M₂ hran β hβsupp hβ u v ε huv hε c hc
  set Fam := (Finset.Icc 1 N).filter (InA N k lam)
  set V := Vmass N k lam
  set Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
  set α₀ : ℕ → ℂ := fun m =>
    if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
      ((μ m : ℤ) : ℂ)
    else 0
  have hfl := MinRed.family_large hfam hB₀2 hθ₂' hL20
  have hVi := MinRed.Vi_bounds hfam (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVlow : ((1 : ℝ) / 30) ^ k ≤ V := hVi.2.1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hVinv_le : V⁻¹ ≤ (30 : ℝ) ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = ((30 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hVlow
    exact inv_le_of_inv_le₀ (by positivity) hVlow
  have hΛ_ge3 : (3 : ℝ) ≤ Λsum / Real.log 2 + 3 := by
    have hlam_nn : ∀ i : Fin k, 0 ≤ lam ((i : ℕ) + 1) := fun i => by
      have h1 := MinRed.lam_one_pos hfam (by linarith) (by omega : 3 ≤ N)
      have h2 := MinRed.lam_one_le hfam (by linarith) (by omega : 3 ≤ N) ((i : ℕ) + 1) (by omega) (by omega)
      linarith
    have : 0 ≤ Λsum / Real.log 2 := div_nonneg (Finset.sum_nonneg fun i _ => hlam_nn i) (Real.log_pos (by norm_num)).le
    linarith
  -- Basic facts about Fam: a ≤ exp(2*k*L^θ₂) < z, sum 1/a ≤ V, card Fam ≤ exp(2*k*L^θ₂)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hfam (by linarith) (by omega) hij
  have ha_facts : ∀ a ∈ Fam, 1 ≤ a ∧ (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) ∧
      (∀ p ∈ a.primeFactors, (p : ℝ) < z) := by
    intro a ha
    have hInA := (Finset.mem_filter.mp ha).2
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp hInA
    have ha_le : (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
      rw [hfa, Nat.cast_prod]
      calc ∏ i : Fin k, (f i : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * L ^ θ₂) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            have h1 := (MinRed.mem_markSet.mp (hf i)).2.2.2.2
            have h2 := MinRed.lam_mono hfam (by linarith) (by omega) ((i : ℕ) + 1) k
              (by omega) (by have := i.isLt; omega) le_rfl
            exact h1.trans (Real.exp_le_exp.mpr (by linarith [hfam.2.1]))
        _ = Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; ring
    have hp_lt : ∀ p ∈ a.primeFactors, (p : ℝ) < z := fun p hp => by
      have hple : (p : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact hple.trans_lt (ha_le.trans_lt hexp_z)
    exact ⟨ha1, ha_le, hp_lt⟩
  have hsum_inv_Fam : ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) ≤ V := by
    -- Inject Fam into (Fin k → ℕ) via mark factors
    let Phi : (Fin k → ℕ) → ℕ := fun f => ∏ i : Fin k, f i
    let Box := Fintype.piFinset (fun i : Fin k => markSet N k lam i)
    have hsub : Fam ⊆ Box.image Phi := by
      intro a ha
      obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, hfa.symm⟩
    have hprod_eq : ∑ f ∈ Box, (1 : ℝ) / (Phi f : ℝ) = V := by
      symm
      dsimp only [Box, Phi, V, Vmass]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => one_div _
    calc ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Box.image Phi, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ f ∈ Box, (1 : ℝ) / (Phi f : ℝ) := Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = V := hprod_eq
  have hcard_Fam : (Fam.card : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    have hsub : Fam ⊆ Finset.Icc 1 ⌊Real.exp (2 * (k : ℝ) * L ^ θ₂)⌋₊ := fun a ha => by
      obtain ⟨ha1, hale, _⟩ := ha_facts a ha
      exact Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor hale⟩
    have hc : Fam.card ≤ ⌊Real.exp (2 * (k : ℝ) * L ^ θ₂)⌋₊ := by
      have := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 _)
      omega
    exact (by exact_mod_cast hc : (Fam.card : ℝ) ≤ _).trans (Nat.floor_le (Real.exp_pos _).le)
  -- Setup Perron parameters T = L ^ Z, B_log = 2 * (γ₀ + 1) * log L + 4
  let T : ℝ := L ^ Z
  let B_log : ℝ := 2 * (γ₀ + 1) * Real.log L + 4
  have hT1 : 1 ≤ T := Real.one_le_rpow hL1 hZpos.le
  have hT0 : 0 < T := by linarith
  have hB1 : 1 ≤ B_log := by
    dsimp [B_log]; linarith [show 0 ≤ 2 * (γ₀ + 1) * Real.log L by positivity]
  have hB0 : 0 < B_log := by linarith
  -- Per-a Perron kernel and truncated indicator
  let α_of : ℕ → ℝ := fun a => (u a : ℝ) - 1 / 2
  let β_of : ℕ → ℝ := fun a => ((v a + 1 : ℕ) : ℝ) - 1 / 2
  have hab_a : ∀ a ∈ Fam, 0 < α_of a ∧ α_of a ≤ β_of a ∧
      (Real.log (β_of a) - Real.log (α_of a)) / (2 * Real.pi) ≤ B_log := by
    intro a ha
    obtain ⟨hu_lo, huv_a, hv_hi⟩ := huv a ha
    have hN_Lγ : (4 : ℝ) ≤ L ^ (-γ₀) * (N : ℝ) := by
      rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos γ₀)]
      have hN1 : (4 : ℝ) * (N : ℝ) ^ (δ / 4) ≤ (N : ℝ) := by
        have h1 : (N : ℝ) ^ (δ / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by linarith)
        have h2 : (4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
            rw [Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (show 16 ≤ N by omega)
          calc 4 * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
            _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        linarith
      linarith
    have hα_pos : 0 < α_of a := by dsimp [α_of]; linarith
    have hαβ : α_of a ≤ β_of a := by
      dsimp [α_of, β_of]; push_cast
      have : (u a : ℝ) ≤ (v a : ℝ) := by exact_mod_cast huv_a
      linarith
    have hratio : β_of a / α_of a ≤ 4 * L ^ γ₀ := by
      rw [div_le_iff₀ hα_pos]
      have hβ_le : β_of a ≤ 2 * (N : ℝ) := by
        dsimp [β_of]; push_cast
        have : 0 ≤ L ^ (-γ₀) * (N : ℝ) := by positivity
        linarith
      have hα_ge : L ^ (-γ₀) * (N : ℝ) / 2 ≤ α_of a := by dsimp [α_of]; linarith
      have hcancel : (4 * L ^ γ₀) * (L ^ (-γ₀) * (N : ℝ) / 2) = 2 * (N : ℝ) := by
        have : L ^ γ₀ * L ^ (-γ₀) = 1 := by rw [← Real.rpow_add hLpos]; simp
        calc (4 * L ^ γ₀) * (L ^ (-γ₀) * (N : ℝ) / 2) = 2 * (N : ℝ) * (L ^ γ₀ * L ^ (-γ₀)) := by ring
          _ = 2 * (N : ℝ) := by rw [this, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hα_ge (show (0 : ℝ) ≤ 4 * L ^ γ₀ by positivity)
      linarith
    have hlog_bd : (Real.log (β_of a) - Real.log (α_of a)) / (2 * Real.pi) ≤ B_log := by
      rw [← Real.log_div (lt_of_lt_of_le hα_pos hαβ).ne' hα_pos.ne']
      have h1 : Real.log (β_of a / α_of a) ≤ Real.log (4 * L ^ γ₀) :=
        Real.log_le_log (div_pos (lt_of_lt_of_le hα_pos hαβ) hα_pos) hratio
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLpos γ₀).ne', Real.log_rpow hLpos] at h1
      have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hdiv : Real.log (β_of a / α_of a) / (2 * Real.pi) ≤ Real.log (β_of a / α_of a) :=
        div_le_self (Real.log_nonneg ((one_le_div hα_pos).mpr hαβ)) hpi
      have hl4 : Real.log 4 ≤ 4 := by linarith [Real.add_one_le_exp (4 : ℝ), Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      dsimp [B_log]; linarith
    exact ⟨hα_pos, hαβ, hlog_bd⟩
  -- Define weighted Perron integral approximation and error
  let Iy : ℕ → ℕ → ℂ := fun a y =>
    ∫ t in (-T)..T, perronKernel (α_of a) (β_of a) t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ))
  let term : ℕ → ℕ → ℕ → ℂ := fun m n a =>
    if 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat then
      (1 / (V : ℂ)) * α₀ m * β n * (ε a : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / a)
    else 0
  have hLHS_eq :
      (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        α₀ m * β n * GextWInt N k lam u v ε c ((N : ℤ) - (m : ℤ) * (n : ℤ)) (m * n)) =
      (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ∑ a ∈ Fam, term m n a * Iy a (m * n)) -
      (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ∑ a ∈ Fam, term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_sub_distrib]
    unfold GextWInt
    by_cases hx : 0 < (N : ℤ) - (m : ℤ) * (n : ℤ)
    · rw [ite_eq_left hx, mul_assoc, mul_left_comm (β n), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hfil : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat) =
          Fam.filter (fun a => a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat) := by
        ext a; simp only [Fam, Finset.mem_filter]; tauto
      rw [hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [term]
      by_cases hd : a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat
      · have hxhd : 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat := ⟨hx, hd⟩
        simp only [ite_eq_left hd, ite_eq_left hxhd]
        split_ifs <;> ring
      · have hnxhd : ¬ (0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat) :=
          fun h => hd h.2
        simp only [ite_eq_right hd, ite_eq_right hnxhd, zero_mul, sub_zero]
    · rw [ite_eq_right hx, mul_zero]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      dsimp only [term]
      rw [ite_eq_right (fun h => hx h.1)]; simp
  -- Step A: Bound the main Perron integral via Menv and prop103_i_weighted!
  let w_t : ℝ → ℕ → ℂ := fun t a =>
    if a ∈ Fam then (ε a : ℂ) * (perronKernel (α_of a) (β_of a) t / (Menv B_log t : ℂ)) else 0
  have hw_norm : ∀ t a, ‖w_t t a‖ ≤ 1 := by
    intro t a; dsimp only [w_t]
    split_ifs with ha
    · obtain ⟨hα, hαβ, hlog⟩ := hab_a a ha
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Menv_pos hB0 t).le]
      have h1 : ‖perronKernel (α_of a) (β_of a) t‖ / Menv B_log t ≤ 1 :=
        (div_le_one (Menv_pos hB0 t)).mpr (norm_perronKernel_le_Menv hα hαβ hB0 hlog t)
      calc |ε a| * (‖perronKernel (α_of a) (β_of a) t‖ / Menv B_log t)
          ≤ 1 * 1 := mul_le_mul (hε a) h1 (div_nonneg (norm_nonneg _) (Menv_pos hB0 t).le) zero_le_one
        _ = 1 := mul_one 1
    · simp
  have hswap :
      (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ∑ a ∈ Fam, term m n a * Iy a (m * n)) =
      ∫ t in (-T)..T, ((Menv B_log t : ℝ) : ℂ) *
        ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
            GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
    have hpt : ∀ t : ℝ,
        ((Menv B_log t : ℝ) : ℂ) *
          ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
              GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
        ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂), ∑ a ∈ Fam,
          term m n a * (perronKernel (α_of a) (β_of a) t *
            (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))) := by
      intro t
      have hMne : ((Menv B_log t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Menv_pos hB0 t).ne'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      unfold GextW
      by_cases hx : 0 < (N : ℤ) - (m : ℤ) * (n : ℤ)
      · rw [ite_eq_left hx]
        have hfil : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat) =
            Fam.filter (fun a => a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat) := by
          ext a; simp only [Fam, Finset.mem_filter]; tauto
        rw [hfil, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only [term, w_t]
        by_cases hd : a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat
        · have hxhd : 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat := ⟨hx, hd⟩
          simp only [ite_eq_left hd, ite_eq_left ha, ite_eq_left hxhd]
          have hcpow : (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)) =
              (m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)) := by
            rw [Nat.cast_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
              (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_natCast]
          rw [hcpow]
          field_simp [hMne]
          ring
        · have hnxhd : ¬ (0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat) :=
            fun h => hd h.2
          simp only [ite_eq_right hd, ite_eq_right hnxhd, zero_mul]
      · rw [ite_eq_right hx, mul_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        dsimp only [term]; rw [ite_eq_right (fun h => hx h.1)]; simp
    simp_rw [hpt]
    have hint_term : ∀ m ∈ Finset.Ioc M₁ (2 * M₁), ∀ n ∈ Finset.Ioc M₂ (2 * M₂), ∀ a ∈ Fam,
        IntervalIntegrable (fun t : ℝ => term m n a *
          (perronKernel (α_of a) (β_of a) t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))))
          volume (-T) T := by
      intro m hm n hn a ha
      obtain ⟨hα, hαβ, _⟩ := hab_a a ha
      have hmn1 : 1 ≤ m * n := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
        (by have := (Finset.mem_Ioc.mp hn).1; omega)
      exact ((continuous_const.mul ((continuous_perronKernel hα hαβ).mul
        (cont_cpow_nat_local (m * n) hmn1))).intervalIntegrable _ _)
    have hint_mn : ∀ m ∈ Finset.Ioc M₁ (2 * M₁), ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
        IntervalIntegrable (fun t : ℝ => ∑ a ∈ Fam, term m n a *
          (perronKernel (α_of a) (β_of a) t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))))
          volume (-T) T := fun m hm n hn => by
      have h := IntervalIntegrable.sum Fam (fun a ha => hint_term m hm n hn a ha)
      convert h using 1; ext t; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun a ha => ?_
          rw [intervalIntegral.integral_const_mul]
        · exact fun a ha => hint_term m hm n hn a ha
      · exact fun n hn => hint_mn m hm n hn
    · intro m hm
      have h := IntervalIntegrable.sum (Finset.Ioc M₂ (2 * M₂)) (fun n hn => hint_mn m hm n hn)
      convert h using 1; ext t; simp [Finset.sum_apply]
  -- Bound the twisted inner sum via h103 (prop103_i_weighted) and hM109 (Lem109)
  set B_main : ℝ := K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * varsigma N c
  have hBmain0 : 0 ≤ B_main := by
    dsimp [B_main]
    have hvs : 0 ≤ varsigma N c := by
      unfold varsigma
      apply Real.sSup_nonneg
      rintro _ ⟨_, _, _, rfl⟩
      exact Real.sqrt_nonneg _
    positivity
  have hM₁_lo : (N : ℝ) ^ δ ≤ (M₁ : ℝ) := hran.1
  have hM₂_lo : (N : ℝ) ^ δ ≤ (M₂ : ℝ) := hran.2.1
  have hMN_le : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := hran.2.2.2.1
  have hM₁_ge2 : 2 ≤ M₁ := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ δ := by
      have : (2 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := by
        have h30 : (1 : ℝ) ≤ (30 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      have hle : (N : ℝ) ^ (δ / 4) ≤ (N : ℝ) ^ δ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by linarith)
      linarith
    exact_mod_cast h1.trans hM₁_lo
  have hM₂_ge1 : 1 ≤ M₂ := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast show 1 ≤ N by omega) hδ.le
    exact_mod_cast h1.trans hM₂_lo
  have hM₁_le_N : (M₁ : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge1
    nlinarith
  have htwist_bd : ∀ t : ℝ, |t| ≤ T →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
          GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤ B_main := by
    intro t ht
    let α_t : ℕ → ℂ := fun m => α₀ m * (m : ℂ) ^ (I * (t : ℂ))
    let β_t : ℕ → ℂ := fun n => β n * (n : ℂ) ^ (I * (t : ℂ))
    have hLC1 : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    have hco : CoeffsRough N C ζ M₁ (2 * M₁) M₂ (2 * M₂) α_t β_t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m; dsimp only [α_t, α₀]
        split_ifs with hm
        · rw [norm_mul, norm_cpow_It_local (by omega) t, mul_one, Complex.norm_intCast]
          exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hLC1
        · rw [zero_mul, norm_zero]; positivity
      · intro n; dsimp only [β_t]
        by_cases hn0 : β n = 0
        · rw [hn0, zero_mul, norm_zero]; positivity
        · have hn1 := (hβsupp n hn0).1
          rw [norm_mul, norm_cpow_It_local (by omega) t, mul_one]
          exact hβ n
      · intro m hnot; dsimp only [α_t, α₀]
        have hnot' : ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
          rintro ⟨h1, h2, h3, h4⟩
          exact hnot ⟨h1, h2, (rough_iff_local (by omega)).mpr h4, h3⟩
        rw [ite_eq_right hnot', zero_mul]
      · intro n hnot; dsimp only [β_t]
        have hβ0 : β n = 0 := by
          by_contra hne
          obtain ⟨h1, h2, h3, h4⟩ := hβsupp n hne
          have hn2 : 2 ≤ n := by
            by_cases h1n : n = 1
            · subst h1n; exact absurd ⟨h1, h2, Or.inl rfl, h3⟩ hnot
            · omega
          exact hnot ⟨h1, h2, (rough_iff_local hn2).mpr h4, h3⟩
        rw [hβ0, zero_mul]
    have hCond : CondMAll N A₀ A₁ M₁ α_t := by
      intro κ hκ1 hκL _ χ t' ht' u₂ v₂ hu₂ hv₂
      rcases le_or_gt v₂ u₂ with hvu | hvu
      · rw [Finset.Ioc_eq_empty_of_le hvu, Finset.sum_empty, norm_zero]; positivity
      have htN : |t| ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact ht.trans hLZN
      have hkey := hM109 N hN2 (by omega) (M₁ : ℝ) hM₁_lo hM₁_le_N (M₁ + 1) (2 * M₁)
        (by push_cast; linarith) (by push_cast; linarith) (by omega) t 0 htN le_rfl zero_le_one
        κ hκ1 hκL χ t' ht' (u₂ + 1) v₂ (by omega) (by exact_mod_cast (by omega : M₁ < u₂ + 1))
        (by exact_mod_cast hv₂)
      refine le_of_eq_of_le (congrArg norm ?_) hkey
      rw [Finset.Icc_add_one_left_eq_Ioc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmI := Finset.mem_Ioc.mp hm
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hexp : (((-0 : ℝ) : ℂ) + ((t + t' : ℝ) : ℂ) * Complex.I) =
          Complex.I * (t : ℂ) + Complex.I * (t' : ℂ) := by push_cast; ring
      dsimp only [α_t, α₀]
      have hiff : (M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) ↔
          (M₁ + 1 ≤ m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
        constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, h2, h3, h4⟩
      by_cases h1 : M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), hexp, Complex.cpow_add _ _ hm0]; ring
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]; ring
    exact h103 N hN1 lam hfam M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) hran α_t β_t hco hCond (w_t t) (hw_norm t) c hc
  have hmain_int :
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ∑ a ∈ Fam, term m n a * Iy a (m * n)‖ ≤
      (2 * Z + 10) * Real.log L * B_main := by
    rw [hswap]
    have hint_env : IntervalIntegrable (fun t => Menv B_log t * B_main) volume (-T) T :=
      ((continuous_Menv hB0).mul continuous_const).intervalIntegrable _ _
    calc ‖∫ t in (-T)..T, ((Menv B_log t : ℝ) : ℂ) * _‖
        ≤ ∫ t in (-T)..T, Menv B_log t * B_main := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hint_env
          refine Filter.Eventually.of_forall fun t ht => ?_
          have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Menv_pos hB0 t).le]
          exact mul_le_mul_of_nonneg_left (htwist_bd t hta) (Menv_pos hB0 t).le
      _ = (∫ t in (-T)..T, Menv B_log t) * B_main := intervalIntegral.integral_mul_const _ _
      _ ≤ (2 + 2 * Real.log (T * B_log)) * B_main :=
          mul_le_mul_of_nonneg_right (integral_Menv_le hB1 hT1) hBmain0
      _ ≤ ((2 * Z + 10) * Real.log L) * B_main := mul_le_mul_of_nonneg_right hMenv_int hBmain0
  -- Step B: Bound the Perron truncation error via elementary coprime congruence count!
  set Δ : ℝ := (N : ℝ) / Real.sqrt T with hΔdef
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hΔ_ge2 : 2 ≤ Δ := by
    dsimp [Δ]; rw [le_div_iff₀ hsqrtT_pos]
    have h1 : Real.sqrt T ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hT0.le hLZN (by norm_num)
    have h2 : 2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (show 4 ≤ N by omega)
      calc 2 * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    linarith
  have herr_pt_all : ∀ a ∈ Fam, ∀ y : ℕ, 1 ≤ y →
      ‖Iy a y - if u a ≤ y ∧ y ≤ v a then (1 : ℂ) else 0‖ ≤ (2 * Z + 11) * Real.log L := by
    intro a ha y hy
    obtain ⟨hα, hαβ, hlog⟩ := hab_a a ha
    have hI_le : ‖Iy a y‖ ≤ (2 * Z + 10) * Real.log L := by
      have hint_env : IntervalIntegrable (Menv B_log) volume (-T) T :=
        (continuous_Menv hB0).intervalIntegrable _ _
      calc ‖Iy a y‖ ≤ ∫ t in (-T)..T, Menv B_log t := by
            refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hint_env
            refine Filter.Eventually.of_forall fun t _ => ?_
            rw [norm_mul, Complex.ofReal_natCast, norm_cpow_It_local (by omega) t, mul_one]
            exact norm_perronKernel_le_Menv hα hαβ hB0 hlog t
        _ ≤ 2 + 2 * Real.log (T * B_log) := integral_Menv_le hB1 hT1
        _ ≤ (2 * Z + 10) * Real.log L := hMenv_int
    have hind_le : ‖if u a ≤ y ∧ y ≤ v a then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith)
  have herr_pt_far : ∀ a ∈ Fam, ∀ y : ℕ, 1 ≤ y → y ≤ 4 * N →
      Δ ≤ |(y : ℝ) - (u a : ℝ)| → Δ ≤ |(y : ℝ) - (v a : ℝ)| →
      ‖Iy a y - if u a ≤ y ∧ y ≤ v a then (1 : ℂ) else 0‖ ≤ 16 / Real.sqrt T := by
    intro a ha y hy hy4N hdu hdv
    obtain ⟨hα, hαβ, _⟩ := hab_a a ha
    obtain ⟨_, _, hv_hi⟩ := huv a ha
    have hα_le4N : α_of a ≤ 4 * (N : ℝ) := by
      dsimp [α_of]; have : (u a : ℝ) ≤ (v a : ℝ) := by exact_mod_cast (huv a ha).2.1
      have : 0 ≤ L ^ (-γ₀) * (N : ℝ) := by positivity
      linarith
    have hβ_le4N : β_of a ≤ 4 * (N : ℝ) := by
      dsimp [β_of]; push_cast
      have : 0 ≤ L ^ (-γ₀) * (N : ℝ) := by positivity
      linarith
    have hyα_ge : Δ / 2 ≤ |(y : ℝ) - α_of a| := by
      have h1 : |(y : ℝ) - (u a : ℝ)| ≤ |(y : ℝ) - α_of a| + 1 / 2 := by
        dsimp [α_of]
        have := abs_sub_le (y : ℝ) ((u a : ℝ) - 1 / 2) (u a : ℝ)
        have h2 : |((u a : ℝ) - 1 / 2) - (u a : ℝ)| = 1 / 2 := by norm_num
        linarith
      linarith
    have hyβ_ge : Δ / 2 ≤ |(y : ℝ) - β_of a| := by
      have h1 : |(y : ℝ) - (v a : ℝ)| ≤ |(y : ℝ) - β_of a| + 1 / 2 := by
        dsimp [β_of]; push_cast
        have := abs_sub_le (y : ℝ) ((v a : ℝ) + 1 - 1 / 2) (v a : ℝ)
        have h2 : |((v a : ℝ) + 1 - 1 / 2) - (v a : ℝ)| = 1 / 2 := by
          rw [show ((v a : ℝ) + 1 - 1 / 2) - (v a : ℝ) = 1 / 2 by ring]; norm_num
        linarith
      linarith
    have hyα_ne : (y : ℝ) ≠ α_of a := fun h => by rw [h, sub_self, abs_zero] at hyα_ge; linarith
    have hyβ_ne : (y : ℝ) ≠ β_of a := fun h => by rw [h, sub_self, abs_zero] at hyβ_ge; linarith
    have hind_eq : (if α_of a < (y : ℝ) ∧ (y : ℝ) < β_of a then (1 : ℂ) else 0) =
        (if u a ≤ y ∧ y ≤ v a then (1 : ℂ) else 0) := by
      have hiff : (α_of a < (y : ℝ) ∧ (y : ℝ) < β_of a) ↔ (u a ≤ y ∧ y ≤ v a) := by
        dsimp [α_of, β_of]; push_cast
        constructor
        · rintro ⟨h1, h2⟩
          have hu1 : u a < y + 1 := by exact_mod_cast (show (u a : ℝ) < ((y + 1 : ℕ) : ℝ) by push_cast; linarith)
          have hv1 : y < v a + 1 := by exact_mod_cast (show (y : ℝ) < ((v a + 1 : ℕ) : ℝ) by push_cast; linarith)
          exact ⟨Nat.lt_succ_iff.mp hu1, Nat.lt_succ_iff.mp hv1⟩
        · rintro ⟨h1, h2⟩
          have h1r : (u a : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
          have h2r : (y : ℝ) ≤ (v a : ℝ) := by exact_mod_cast h2
          exact ⟨by linarith, by linarith⟩
      by_cases h : u a ≤ y ∧ y ≤ v a
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hy4N_r : (y : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hy4N
    have htr := perron_truncated_indicator hα hαβ hy_pos hyα_ne hyβ_ne hT0
    rw [hind_eq] at htr
    have hlogα : Δ / (8 * (N : ℝ)) ≤ |Real.log ((y : ℝ) / α_of a)| := by
      have h1 := abs_log_div_ge hy_pos hα hy4N_r hα_le4N
      have h2 : (Δ / 2) / (4 * (N : ℝ)) ≤ |(y : ℝ) - α_of a| / (4 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hyα_ge (by positivity)
      linarith [show (Δ / 2) / (4 * (N : ℝ)) = Δ / (8 * (N : ℝ)) by ring]
    have hlogβ : Δ / (8 * (N : ℝ)) ≤ |Real.log ((y : ℝ) / β_of a)| := by
      have h1 := abs_log_div_ge hy_pos (lt_of_lt_of_le hα hαβ) hy4N_r hβ_le4N
      have h2 : (Δ / 2) / (4 * (N : ℝ)) ≤ |(y : ℝ) - β_of a| / (4 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hyβ_ge (by positivity)
      linarith [show (Δ / 2) / (4 * (N : ℝ)) = Δ / (8 * (N : ℝ)) by ring]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden_pos : 0 < Real.pi * T * (Δ / (8 * (N : ℝ))) := by positivity
    have h1 : 1 / (Real.pi * T * |Real.log ((y : ℝ) / α_of a)|) ≤ 1 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) :=
      one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hlogα (by positivity))
    have h2 : 1 / (Real.pi * T * |Real.log ((y : ℝ) / β_of a)|) ≤ 1 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) :=
      one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hlogβ (by positivity))
    have h3 : 2 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) ≤ 16 / Real.sqrt T := by
      have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
      have heq : 2 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) = (16 / Real.pi) / Real.sqrt T := by
        dsimp [Δ]; field_simp [hNpos.ne', hsqrtT_pos.ne', Real.pi_ne_zero, hT0.ne']; linarith [hTsq]
      rw [heq]
      apply div_le_div_of_nonneg_right _ hsqrtT_pos.le
      rw [div_le_iff₀ Real.pi_pos]; linarith
    refine htr.trans ?_
    linarith only [h1, h2, h3, show 1 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) + 1 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) =
      2 / (Real.pi * T * (Δ / (8 * (N : ℝ)))) by ring]
  -- Sum the truncation error over m, n, a using congruence counting
  have hterm_norm : ∀ m n a, ‖term m n a‖ ≤
      if 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat ∧
          (∀ p ∈ m.primeFactors, z < (p : ℝ)) then V⁻¹ * L ^ C else 0 := by
    intro m n a; dsimp only [term, α₀]
    by_cases h1 : 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat
    · rw [ite_eq_left h1]
      by_cases h2 : M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)
      · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.2.2.2⟩,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real,
          Real.norm_of_nonneg hVpos.le, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast, one_div]
        have hμ : |((μ m : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc V⁻¹ * |((μ m : ℤ) : ℝ)| * ‖β n‖ * |ε a| * ‖c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / a)‖
            ≤ V⁻¹ * 1 * L ^ C * 1 * 1 := by gcongr; exact hβ n; exact hε a; exact hc _
          _ = V⁻¹ * L ^ C := by ring
      · rw [ite_eq_right h2]; simp only [mul_zero, zero_mul, norm_zero]
        split_ifs <;> positivity
    · rw [ite_eq_right h1, norm_zero, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  have hcop_ma : ∀ (m a : ℕ), m ≠ 0 → a ∈ Fam → (∀ p ∈ m.primeFactors, z < (p : ℝ)) → Nat.Coprime m a := by
    intro m a hm0 ha hmrough
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hpr := Nat.minFac_prime hne
    have hdvd_m : (Nat.gcd m a).minFac ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m a)
    have hdvd_a : (Nat.gcd m a).minFac ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m a)
    have ha1 := (ha_facts a ha).1
    have hlt := (ha_facts a ha).2.2 _ (Nat.mem_primeFactors.mpr ⟨hpr, hdvd_a, by omega⟩)
    have hgt := hmrough _ (Nat.mem_primeFactors.mpr ⟨hpr, hdvd_m, hm0⟩)
    linarith only [hlt, hgt]
  -- Count pairs for a single a ∈ Fam: far count ≤ N / a + M₁; near count (per center w₀) ≤ 2 * Δ / a + 4 * M₁
  have hper_a : ∀ a ∈ Fam,
      ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ‖term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)‖ ≤
      V⁻¹ * L ^ C * (16 / Real.sqrt T * ((N : ℝ) / (a : ℝ) + (M₁ : ℝ)) +
        (2 * Z + 11) * Real.log L * (4 * Δ / (a : ℝ) + 8 * (M₁ : ℝ))) := by
    intro a ha
    have ha1 : 1 ≤ a := (ha_facts a ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    let isGood : ℕ → ℕ → Prop := fun m n =>
      0 < (N : ℤ) - (m : ℤ) * (n : ℤ) ∧ a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat ∧
        (∀ p ∈ m.primeFactors, z < (p : ℝ))
    let isNear : ℕ → ℕ → Prop := fun m n =>
      |((m * n : ℕ) : ℝ) - (u a : ℝ)| < Δ ∨ |((m * n : ℕ) : ℝ) - (v a : ℝ)| < Δ
    have hpt_le : ∀ m ∈ Finset.Ioc M₁ (2 * M₁), ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
        ‖term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)‖ ≤
        V⁻¹ * L ^ C * ((if isGood m n then 16 / Real.sqrt T else 0) +
          (if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0)) := by
      intro m hm n hn
      rw [norm_mul]
      have htn := hterm_norm m n a
      by_cases hg : isGood m n
      · rw [ite_eq_left hg] at htn
        have hmn1 : 1 ≤ m * n := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
          (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have hmn4N : m * n ≤ 4 * N := by
          have h1 : m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (Finset.mem_Ioc.mp hm).2 (Finset.mem_Ioc.mp hn).2
          have h2 : M₁ * M₂ ≤ N := by exact_mod_cast hMN_le
          linarith only [h1, h2]
        by_cases hnr : isNear m n
        · have hrhs : (if isGood m n then 16 / Real.sqrt T else 0) +
              (if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0) =
              16 / Real.sqrt T + (2 * Z + 11) * Real.log L := by
            rw [ite_eq_left hg, ite_eq_left ⟨hg, hnr⟩]
          rw [hrhs, mul_add]
          have herr := herr_pt_all a ha (m * n) hmn1
          have hstep := mul_le_mul htn herr (norm_nonneg _) (by positivity)
          have hnn : 0 ≤ V⁻¹ * L ^ C * (16 / Real.sqrt T) := by positivity
          linarith only [hstep, hnn]
        · have hrhs : (if isGood m n then 16 / Real.sqrt T else 0) +
              (if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0) =
              16 / Real.sqrt T := by
            rw [ite_eq_left hg, ite_eq_right (fun h => hnr h.2), add_zero]
          rw [hrhs]
          have hnr' : Δ ≤ |((m * n : ℕ) : ℝ) - (u a : ℝ)| ∧ Δ ≤ |((m * n : ℕ) : ℝ) - (v a : ℝ)| := by
            dsimp [isNear] at hnr; push Not at hnr; exact hnr
          have herr := herr_pt_far a ha (m * n) hmn1 hmn4N hnr'.1 hnr'.2
          exact mul_le_mul htn herr (norm_nonneg _) (by positivity)
      · rw [ite_eq_right hg] at htn
        have h0 : ‖term m n a‖ = 0 := le_antisymm htn (norm_nonneg _)
        rw [h0, zero_mul, ite_eq_right hg, ite_eq_right (fun h => hg h.1)]; simp
    -- Count good pairs for fixed m ∈ Ioc M₁ (2*M₁)
    have hcount_all : ∑ m ∈ Finset.Ioc M₁ (2 * M₁),
        ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n)).card ≤
        M₁ * (M₂ / a + 1) := by
      have hper_m : ∀ m ∈ Finset.Ioc M₁ (2 * M₁),
          ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n)).card ≤ M₂ / a + 1 := by
        intro m hm
        by_cases hmrough : ∀ p ∈ m.primeFactors, z < (p : ℝ)
        · have hm_ne : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hcop := hcop_ma m a hm_ne ha hmrough
          have hsub : (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n) ⊆
              (Finset.Ioc M₂ (2 * M₂)).filter (fun n => m * n < N ∧ a ∣ (N - m * n)) := by
            intro n hn
            obtain ⟨hnI, hpos, hdvd, _⟩ := Finset.mem_filter.mp hn
            have hlt : m * n < N := by omega
            have hto : ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat = N - m * n := by omega
            rw [hto] at hdvd
            exact Finset.mem_filter.mpr ⟨hnI, hlt, hdvd⟩
          exact (Finset.card_le_card hsub).trans
            (by simpa [show 2 * M₂ - M₂ = M₂ by omega] using card_Ioc_cong_le (N := N) (lo := M₂) (hi := 2 * M₂) ha1 hcop)
        · have hemp : (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n) = ∅ := by
            ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, _, _, hr⟩; exact hmrough hr
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      calc ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n)).card
          ≤ ∑ _m ∈ Finset.Ioc M₁ (2 * M₁), (M₂ / a + 1) := Finset.sum_le_sum hper_m
        _ = M₁ * (M₂ / a + 1) := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul, show 2 * M₁ - M₁ = M₁ by omega]
    -- Count near good pairs for a single center w₀
    have hcount_center : ∀ w₀ : ℕ, ∀ m ∈ Finset.Ioc M₁ (2 * M₁),
        (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (w₀ : ℝ)| < Δ)).card : ℝ) ≤
          2 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 4 := by
      intro w₀ m hm
      by_cases hmrough : ∀ p ∈ m.primeFactors, z < (p : ℝ)
      · have hm_ne : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hcop := hcop_ma m a hm_ne ha hmrough
        have hm1 : M₁ < m := (Finset.mem_Ioc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        let lo_n : ℕ := Nat.floor (((w₀ : ℝ) - Δ) / (m : ℝ))
        let hi_n : ℕ := Nat.ceil (((w₀ : ℝ) + Δ) / (m : ℝ))
        have hsub : (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (w₀ : ℝ)| < Δ) ⊆
            (Finset.Ioc (lo_n - 1) hi_n).filter (fun n => m * n < N ∧ a ∣ (N - m * n)) := by
          intro n hn
          obtain ⟨_, ⟨hpos, hdvd, _⟩, hnear⟩ := Finset.mem_filter.mp hn
          have hlt : m * n < N := by omega
          have hto : ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat = N - m * n := by omega
          rw [hto] at hdvd
          have hmn_lo : (w₀ : ℝ) - Δ < (m : ℝ) * (n : ℝ) := by
            have := (abs_lt.mp hnear).1; push_cast at this; linarith
          have hmn_hi : (m : ℝ) * (n : ℝ) < (w₀ : ℝ) + Δ := by
            have := (abs_lt.mp hnear).2; push_cast at this; linarith
          have hn_lo : lo_n - 1 < n := by
            rcases le_or_gt ((w₀ : ℝ) - Δ) 0 with hneg | hpos'
            · have h0 : lo_n = 0 := Nat.floor_eq_zero.mpr (by
                have : ((w₀ : ℝ) - Δ) / (m : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hm_pos.le
                linarith)
              have hn_pos : 0 < n := by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
              omega
            · have hdiv : ((w₀ : ℝ) - Δ) / (m : ℝ) < (n : ℝ) := (div_lt_iff₀ hm_pos).mpr (by linarith)
              have hfl : (lo_n : ℝ) ≤ ((w₀ : ℝ) - Δ) / (m : ℝ) := Nat.floor_le (div_nonneg hpos'.le hm_pos.le)
              have : lo_n < n := by exact_mod_cast (hfl.trans_lt hdiv)
              omega
          have hn_hi : n ≤ hi_n := by
            have hdiv : (n : ℝ) < ((w₀ : ℝ) + Δ) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr (by linarith)
            exact_mod_cast hdiv.le.trans (Nat.le_ceil _)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn_lo, hn_hi⟩, hlt, hdvd⟩
        have hcard := (Finset.card_le_card hsub).trans (card_Ioc_cong_le (N := N) (lo := lo_n - 1) (hi := hi_n) ha1 hcop)
        have hwidth : ((hi_n - (lo_n - 1) : ℕ) : ℝ) ≤ 2 * Δ / (M₁ : ℝ) + 3 := by
          rcases le_or_gt hi_n (lo_n - 1) with hle | hgt
          · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
          · have hhi_le : (hi_n : ℝ) ≤ ((w₀ : ℝ) + Δ) / (m : ℝ) + 1 :=
              (Nat.ceil_lt_add_one (by positivity)).le
            have hlo_ge : ((w₀ : ℝ) - Δ) / (m : ℝ) - 1 ≤ (lo_n : ℝ) := by
              rcases le_or_gt ((w₀ : ℝ) - Δ) 0 with hneg | hpos'
              · have : ((w₀ : ℝ) - Δ) / (m : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hm_pos.le
                linarith [Nat.cast_nonneg (α := ℝ) lo_n]
              · linarith [Nat.lt_floor_add_one (((w₀ : ℝ) - Δ) / (m : ℝ))]
            have hlo_ge1 : (lo_n : ℝ) - 1 ≤ ((lo_n - 1 : ℕ) : ℝ) := by
              rcases Nat.eq_zero_or_pos lo_n with h0 | hp
              · rw [h0]; simp
              · rw [Nat.cast_sub hp, Nat.cast_one]
            rw [Nat.cast_sub hgt.le]
            have hM1_le_m : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1.le
            have h2Δ : 2 * Δ / (m : ℝ) ≤ 2 * Δ / (M₁ : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_le_m
            have hsub_div : ((w₀ : ℝ) + Δ) / (m : ℝ) - ((w₀ : ℝ) - Δ) / (m : ℝ) = 2 * Δ / (m : ℝ) := by ring
            linarith
        have hdiv_r : (((hi_n - (lo_n - 1)) / a : ℕ) : ℝ) ≤ (2 * Δ / (M₁ : ℝ) + 3) / (a : ℝ) :=
          (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hwidth ha_pos.le)
        have h3a : 3 / (a : ℝ) ≤ 3 := div_le_self (by norm_num) (by exact_mod_cast ha1)
        have hcard_r : (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (w₀ : ℝ)| < Δ)).card : ℝ) ≤
            (((hi_n - (lo_n - 1)) / a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        calc _ ≤ (2 * Δ / (M₁ : ℝ) + 3) / (a : ℝ) + 1 := by linarith
          _ = 2 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 3 / (a : ℝ) + 1 := by ring
          _ ≤ 2 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 4 := by linarith
      · have hemp : (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (w₀ : ℝ)| < Δ) = ∅ := by
          ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, ⟨_, _, hr⟩, _⟩; exact hmrough hr
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    -- Combine far + near sums for this a ∈ Fam
    have hfar_sum :
        (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          if isGood m n then (16 / Real.sqrt T : ℝ) else 0) ≤
        16 / Real.sqrt T * ((N : ℝ) / (a : ℝ) + (M₁ : ℝ)) := by
      have heq : (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            if isGood m n then (16 / Real.sqrt T : ℝ) else 0) =
          (16 / Real.sqrt T) * ((∑ m ∈ Finset.Ioc M₁ (2 * M₁),
            ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n)).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : ((∑ m ∈ Finset.Ioc M₁ (2 * M₁),
          ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n)).card : ℕ) : ℝ) ≤
          (M₁ : ℝ) * (((M₂ / a : ℕ) : ℝ) + 1) := by exact_mod_cast hcount_all
      have h2 : ((M₂ / a : ℕ) : ℝ) ≤ (M₂ : ℝ) / (a : ℝ) := Nat.cast_div_le
      have h3 : (M₁ : ℝ) * ((M₂ : ℝ) / (a : ℝ)) ≤ (N : ℝ) / (a : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMN_le ha_pos.le
      have h4 : (M₁ : ℝ) * (((M₂ / a : ℕ) : ℝ) + 1) ≤ (M₁ : ℝ) * ((M₂ : ℝ) / (a : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2]) (Nat.cast_nonneg M₁)
      linarith only [h1, h3, h4, show (M₁ : ℝ) * ((M₂ : ℝ) / (a : ℝ) + 1) = (M₁ : ℝ) * ((M₂ : ℝ) / (a : ℝ)) + (M₁ : ℝ) by ring]
    have hnear_sum :
        (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0) ≤
        (2 * Z + 11) * Real.log L * (4 * Δ / (a : ℝ) + 8 * (M₁ : ℝ)) := by
      have hstep : ∀ m ∈ Finset.Ioc M₁ (2 * M₁),
          (∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0) ≤
          (2 * Z + 11) * Real.log L * (4 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 8) := by
        intro m hm
        have hsub : (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ isNear m n) ⊆
            (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (u a : ℝ)| < Δ) ∪
            (Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (v a : ℝ)| < Δ) := by
          intro n hn
          obtain ⟨hnI, hg, hu' | hv'⟩ := Finset.mem_filter.mp hn
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hg, hu'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hg, hv'⟩)
        have hcard_r : (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ isNear m n)).card : ℝ) ≤
            4 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 8 := by
          have hc1 : ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ isNear m n)).card ≤
              ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (u a : ℝ)| < Δ)).card +
              ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (v a : ℝ)| < Δ)).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hcr : (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ isNear m n)).card : ℝ) ≤
              (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (u a : ℝ)| < Δ)).card : ℝ) +
              (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => isGood m n ∧ |((m * n : ℕ) : ℝ) - (v a : ℝ)| < Δ)).card : ℝ) := by
            exact_mod_cast hc1
          exact (hcr.trans (add_le_add (hcount_center (u a) m hm) (hcount_center (v a) m hm))).trans_eq (by ring)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hcard_r (by positivity)
      calc _ ≤ ∑ _m ∈ Finset.Ioc M₁ (2 * M₁),
              (2 * Z + 11) * Real.log L * (4 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 8) := Finset.sum_le_sum hstep
        _ = (M₁ : ℝ) * ((2 * Z + 11) * Real.log L * (4 * Δ / ((M₁ : ℝ) * (a : ℝ)) + 8)) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * M₁ - M₁ = M₁ by omega]
        _ = (2 * Z + 11) * Real.log L * (4 * Δ / (a : ℝ) + 8 * (M₁ : ℝ)) := by
            have hM1pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
            field_simp [hM1pos.ne', ha_pos.ne']
    calc ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            ‖term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)‖
        ≤ ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            V⁻¹ * L ^ C * ((if isGood m n then 16 / Real.sqrt T else 0) +
              (if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0)) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt_le m hm n hn
      _ = V⁻¹ * L ^ C * ((∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            if isGood m n then 16 / Real.sqrt T else 0) +
          (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            if isGood m n ∧ isNear m n then (2 * Z + 11) * Real.log L else 0)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ V⁻¹ * L ^ C * (16 / Real.sqrt T * ((N : ℝ) / (a : ℝ) + (M₁ : ℝ)) +
            (2 * Z + 11) * Real.log L * (4 * Δ / (a : ℝ) + 8 * (M₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hfar_sum hnear_sum) (by positivity)
  -- Sum hper_a over a ∈ Fam and absorb into K_out
  have hM₁_le_Nδ : (M₁ : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ δ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hNpos δ)]
    exact (mul_le_mul_of_nonneg_left hM₂_lo (Nat.cast_nonneg M₁)).trans hMN_le
  have hFam_M₁ : V⁻¹ * (Fam.card : ℝ) * (M₁ : ℝ) ≤ (N : ℝ) / Real.sqrt T := by
    have h1 : V⁻¹ * (Fam.card : ℝ) ≤ (30 : ℝ) ^ k * (N : ℝ) ^ (δ / 4) :=
      mul_le_mul hVinv_le (hcard_Fam.trans hexp_Nδ) (Nat.cast_nonneg _) (by positivity)
    have h2 : (30 : ℝ) ^ k * (N : ℝ) ^ (δ / 4) ≤ (N : ℝ) ^ (δ / 2) := by
      have hsq : (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) = (N : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have h30_le : (30 : ℝ) ^ k ≤ (N : ℝ) ^ (δ / 4) := by
        have h30p : 0 < (30 : ℝ) ^ k := by positivity
        linarith only [hNδ_30, h30p]
      calc (30 : ℝ) ^ k * (N : ℝ) ^ (δ / 4)
          ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) :=
            mul_le_mul_of_nonneg_right h30_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (δ / 2) := hsq
    have h3 : (N : ℝ) ^ (δ / 2) * ((N : ℝ) / (N : ℝ) ^ δ) = (N : ℝ) / (N : ℝ) ^ (δ / 2) := by
      have hsplit : (N : ℝ) ^ δ = (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rw [hsplit]; field_simp [(Real.rpow_pos_of_pos hNpos (δ / 2)).ne']
    have h4 : Real.sqrt T ≤ (N : ℝ) ^ (δ / 2) := by
      rw [Real.sqrt_eq_rpow]
      have hZ2 : L ^ (Z / 2) ≤ L ^ (Z / 2 + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      have heq : T ^ ((1 : ℝ) / 2) = L ^ (Z / 2) := by
        dsimp [T]; rw [← Real.rpow_mul hLpos.le]; congr 1; ring
      rw [heq]; exact hZ2.trans hLZ_Nδ
    calc V⁻¹ * (Fam.card : ℝ) * (M₁ : ℝ)
        ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) / (N : ℝ) ^ δ) :=
          mul_le_mul (h1.trans h2) hM₁_le_Nδ (Nat.cast_nonneg M₁) (by positivity)
      _ = (N : ℝ) / (N : ℝ) ^ (δ / 2) := h3
      _ ≤ (N : ℝ) / Real.sqrt T := div_le_div_of_nonneg_left hNpos.le hsqrtT_pos h4
  have hLC_sqrtT : L ^ C / Real.sqrt T ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := by
    have heq : Real.sqrt T = L ^ (Z / 2) := by
      dsimp [T]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
    rw [heq, div_eq_mul_inv, ← Real.rpow_neg hLpos.le, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith only [hE, hC])
  have herr_total :
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ∑ a ∈ Fam, term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)‖ ≤
      (30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
    have hswap_err :
        (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          ∑ a ∈ Fam, term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)) =
        ∑ a ∈ Fam, ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0) := by
      trans ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ a ∈ Fam, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap_err]
    have hsum_bd :
        ‖∑ a ∈ Fam, ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)‖ ≤
        L ^ C * (16 / Real.sqrt T * ((N : ℝ) + (N : ℝ) / Real.sqrt T) +
          (2 * Z + 11) * Real.log L * (4 * Δ + 8 * ((N : ℝ) / Real.sqrt T))) := by
      have h1 : ‖∑ a ∈ Fam, ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            term m n a * (Iy a (m * n) - if u a ≤ m * n ∧ m * n ≤ v a then (1 : ℂ) else 0)‖ ≤
          ∑ a ∈ Fam, V⁻¹ * L ^ C * (16 / Real.sqrt T * ((N : ℝ) / (a : ℝ) + (M₁ : ℝ)) +
            (2 * Z + 11) * Real.log L * (4 * Δ / (a : ℝ) + 8 * (M₁ : ℝ))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)).trans (hper_a a ha))
      exact h1.trans (weighted_perron_sum_algebra hVpos (Real.rpow_nonneg hLpos.le C) hsqrtT_pos
        hNpos.le (by positivity) (by positivity) hsum_inv_Fam hFam_M₁)
    refine hsum_bd.trans ?_
    have hsq1 : (N : ℝ) / Real.sqrt T ≤ (N : ℝ) := div_le_self hNpos.le (Real.one_le_sqrt.mpr hT1)
    have hΔ_eq : Δ = (N : ℝ) / Real.sqrt T := rfl
    have hinner : L ^ C * (16 / Real.sqrt T * ((N : ℝ) + (N : ℝ) / Real.sqrt T) +
          (2 * Z + 11) * Real.log L * (4 * Δ + 8 * ((N : ℝ) / Real.sqrt T))) ≤
        (32 + 12 * (2 * Z + 11)) * (L ^ C / Real.sqrt T) * (N : ℝ) * Real.log L := by
      rw [hΔ_eq]
      have h1 : 16 / Real.sqrt T * ((N : ℝ) + (N : ℝ) / Real.sqrt T) ≤
          32 * ((N : ℝ) / Real.sqrt T) * Real.log L := by
        have ha' : (N : ℝ) + (N : ℝ) / Real.sqrt T ≤ 2 * (N : ℝ) := by linarith only [hsq1]
        have hb' : 16 / Real.sqrt T * ((N : ℝ) + (N : ℝ) / Real.sqrt T) ≤ 32 * ((N : ℝ) / Real.sqrt T) := by
          calc 16 / Real.sqrt T * ((N : ℝ) + (N : ℝ) / Real.sqrt T)
              ≤ 16 / Real.sqrt T * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left ha' (by positivity)
            _ = 32 * ((N : ℝ) / Real.sqrt T) := by ring
        exact hb'.trans (le_mul_of_one_le_right (by positivity) hlogL1)
      have h2 : (2 * Z + 11) * Real.log L * (4 * ((N : ℝ) / Real.sqrt T) + 8 * ((N : ℝ) / Real.sqrt T)) =
          12 * (2 * Z + 11) * ((N : ℝ) / Real.sqrt T) * Real.log L := by ring
      calc _ ≤ L ^ C * (32 * ((N : ℝ) / Real.sqrt T) * Real.log L +
              12 * (2 * Z + 11) * ((N : ℝ) / Real.sqrt T) * Real.log L) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
        _ = (32 + 12 * (2 * Z + 11)) * (L ^ C / Real.sqrt T) * (N : ℝ) * Real.log L := by ring
    refine hinner.trans ?_
    have hcoeff : 32 + 12 * (2 * Z + 11) ≤ (30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3) := by
      have h30 : (1 : ℝ) ≤ (30 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h1 : 32 + 12 * (2 * Z + 11) ≤ 100 * (2 * Z + 12) := by linarith only [hZpos]
      have h2 : (1 : ℝ) ≤ (30 : ℝ) ^ k * (Λsum / Real.log 2 + 3) := by nlinarith only [h30, hΛ_ge3]
      calc 32 + 12 * (2 * Z + 11) ≤ 100 * (2 * Z + 12) := h1
        _ ≤ ((30 : ℝ) ^ k * (Λsum / Real.log 2 + 3)) * (100 * (2 * Z + 12)) :=
            le_mul_of_one_le_left (by positivity) h2
        _ = (30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3) := by ring
    calc (32 + 12 * (2 * Z + 11)) * (L ^ C / Real.sqrt T) * (N : ℝ) * Real.log L
        ≤ ((30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3)) *
            (L ^ (-E / 2) * L ^ (-1 : ℝ)) * (N : ℝ) * Real.log L := by gcongr
      _ = _ := by ring
  -- Combine Step A and Step B
  rw [hLHS_eq]
  have hcomb := (norm_sub_le _ _).trans (add_le_add hmain_int herr_total)
  refine hcomb.trans ?_
  have hvs0 : 0 ≤ varsigma N c := by
    unfold varsigma; apply Real.sSup_nonneg; rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _
  have hnn1 : 0 ≤ (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L := by positivity
  have hLinv0 : 0 ≤ L ^ (-1 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hA_le : (2 * Z + 10) * K₁ ≤ K_out := by
    dsimp only [K_out]
    have hposB : 0 ≤ (30 : ℝ) ^ k * (100 * (2 * Z + 12)) := by positivity
    linarith
  have hB_le : (30 : ℝ) ^ k * (100 * (2 * Z + 12)) ≤ K_out := by
    dsimp only [K_out]
    have hposA : 0 ≤ (2 * Z + 10) * K₁ := by positivity
    linarith
  have h1 : (2 * Z + 10) * Real.log L * B_main ≤
      K_out * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L * varsigma N c) := by
    have heq : (2 * Z + 10) * Real.log L * B_main =
        ((2 * Z + 10) * K₁) * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L * varsigma N c) := by
      dsimp only [B_main]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hA_le (mul_nonneg hnn1 hvs0)
  have h2 : (30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L ≤
      K_out * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L * L ^ (-1 : ℝ)) := by
    have heq : (30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L =
        ((30 : ℝ) ^ k * (100 * (2 * Z + 12))) *
          ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L * L ^ (-1 : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hB_le (mul_nonneg hnn1 hLinv0)
  calc (2 * Z + 10) * Real.log L * B_main +
        (30 : ℝ) ^ k * (100 * (2 * Z + 12)) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L
      ≤ K_out * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L * varsigma N c) +
        K_out * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) * Real.log L * L ^ (-1 : ℝ)) :=
        by exact add_le_add h1 h2
    _ = K_out * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
          (varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by ring

end KcThm18
