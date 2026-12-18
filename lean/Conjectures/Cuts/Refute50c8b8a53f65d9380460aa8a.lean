import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.BrunTitchmarshFull

-- The interval bound below is the accepted Montgomery and Vaughan formalization
-- in the project, based on the work of lixiang90.
namespace WideGaussian
open ArithmeticFunction Filter Finset
noncomputable section
private lemma bt (y z : ℝ) (hy : 1 ≤ y) (hz : 1 < z) :
    ((Nat.primeCounting ⌊y+z⌋₊ : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ)) ≤
      2*z/Real.log z := by
  classical
  have hp (x : ℝ) : AnalyticNumberTheory.PrimeDistribution.piAP x 1 1 =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [AnalyticNumberTheory.PrimeDistribution.piAP,
      AnalyticNumberTheory.PrimeDistribution.primeCountingAP,
      ← Nat.primesLE_card_eq_primeCounting]
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2.1⟩,
      fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2, Nat.modEq_one⟩⟩
  have h := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two
    (x := y) (y := z) (q := 1) (a := 1) (zero_le_one.trans hy) le_rfl (by simpa using hz)
  simpa only [hp, Nat.totient_one, Nat.cast_one, div_one, one_mul] using h
private def g (u : ℝ) := Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)
private def term (t : ℝ) (n : ℕ) := if 2 ≤ n then
    (vonMangoldt n / Real.sqrt (n:ℝ)) * |g (1/t * (1 - Real.log (n:ℝ)))| else 0

private lemma gp (x : ℝ) : 0 < g x := by unfold g; positivity

private lemma tp (t : ℝ) (n : ℕ) : 0 ≤ term t n := by
  unfold term
  split <;> positivity

private lemma point (t : ℝ) (ht : 100 ≤ t) (n : ℕ)
    (hn : n ∈ Ioc 0 ⌊Real.exp t⌋₊) :
    vonMangoldt n / Real.exp (t/2) * g 1 ≤ term t n := by
  obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
  rcases eq_or_ne n 1 with rfl|hn'
  · simp [term]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hn3 : (n:ℝ) ≤ Real.exp t := (Nat.cast_le.mpr hn2).trans (Nat.floor_le (by positivity))
  have hl : Real.log (n:ℝ) ≤ t := (Real.log_le_iff_le_exp hn0).mpr hn3
  have hl0 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
  have ht0 : 0 < t := by linarith
  have harg : |1/t*(1-Real.log (n:ℝ))| ≤ 1 := by
    rw [one_div, inv_mul_eq_div, abs_div, abs_of_pos ht0, div_le_one ht0, abs_le]
    constructor <;> linarith
  have hk : g 1 ≤ |g (1/t*(1-Real.log (n:ℝ)))| := by
    rw [abs_of_pos (gp _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    linarith only [sq_le_sq.mpr (harg.trans_eq (abs_one : |(1:ℝ)| = 1).symm)]
  have hsq : Real.sqrt (n:ℝ) ≤ Real.exp (t/2) := by
    rw [Real.sqrt_le_iff]
    exact ⟨(Real.exp_pos _).le, by rwa [sq, ← Real.exp_add, add_halves]⟩
  rw [term,ite_eq_left (by omega : 2 ≤ n)]
  exact mul_le_mul (div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hsq)
    hk (gp _).le (by positivity)
private lemma grow (t : ℝ) (ht : 100 ≤ t) : t^2 / 16 ≤ Real.exp (t/2) := by
  calc
    t^2 / 16 = (t/4)^2 := by ring
    _ ≤ (Real.exp (t/4))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (t/4)]) 2
    _ = Real.exp (t/2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring

private lemma cpsi (t : ℝ) (ht : 100 ≤ t) : Real.exp t / 4 ≤ Chebyshev.psi (Real.exp t) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hs := grow (2*t) (by linarith)
  rw [show 2*t/2 = t by ring] at hs
  have hlog : Real.log (Real.exp t + 2) ≤ t + 2 := by
    apply (Real.log_le_iff_le_exp (by positivity : 0 < Real.exp t + 2)).2
    rw [Real.exp_add]
    nlinarith only [h1, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) (Real.exp_pos t).le]
  have hb := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr h1)
  apply le_trans _ (Chebyshev.psi_ge' (Real.exp_pos t).le)
  nlinarith only [hs, hb, hlog, ht, sq_nonneg (t-100)]
private lemma summ (t : ℝ) (ht : 0 < t) : Summable (term t) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ)^3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_norm_bounded_eventually_nat
    (hp.mul_left (Real.sqrt (2 * Real.pi))) ?_
  have htop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), htop.eventually
    (eventually_ge_atTop (max 2 (32*t^2)))] with n hn hu
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  let u := Real.log (n:ℝ)
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu32 : 32*t^2 ≤ u := (le_max_right _ _).trans hu
  have hsq : (1/t * (1-u))^2 * t^2 = (1-u)^2 := by
    rw [← mul_pow, mul_right_comm, div_mul_cancel₀ _ ht.ne', one_mul]
  have hex : -((1/t * (1-u))^2) / 2 ≤ -(4*u) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hu32 (show 0 ≤ u by linarith),
      mul_nonneg (sub_nonneg.mpr hu2) (show 0 ≤ 3*u-2 by linarith)]
  have hpow : Real.exp (4*u) = (n:ℝ)^4 := by
    simpa [u, Real.exp_log hn0] using Real.exp_nat_mul (Real.log (n:ℝ)) 4
  have he := Real.exp_le_exp.mpr hex
  rw [Real.exp_neg (4*u), hpow] at he
  have hv0 : 0 ≤ vonMangoldt n / Real.sqrt (n:ℝ) :=
    div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hv : vonMangoldt n / Real.sqrt (n:ℝ) ≤ (n:ℝ) :=
    (div_le_self vonMangoldt_nonneg (Real.one_le_sqrt.mpr hn1)).trans
      (vonMangoldt_le_log.trans (Real.log_le_self hn0.le))
  rw [term, ite_eq_left hn, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv0 (abs_nonneg _)),
    g, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
  calc
    _ ≤ (n:ℝ) * (Real.sqrt (2 * Real.pi) * ((n:ℝ)^4)⁻¹) :=
      mul_le_mul hv (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
        (by positivity) hn0.le
    _ = Real.sqrt (2 * Real.pi) * (1 / (n:ℝ)^3) := by field_simp
private lemma lower (t : ℝ) (ht : 100 ≤ t) :
    g 1 / (128*Real.pi) * t ≤ 1/t/(2*Real.pi) * ∑' n, term t n := by
  have ht0 : 0 < t := by linarith
  have h := (summ t ht0).sum_le_tsum (Ioc 0 ⌊Real.exp t⌋₊) (fun i _ => tp t i)
  have he : Real.exp (t/2)/4 * g 1 ≤ ∑' n, term t n := by
    refine le_trans ?_ ((sum_le_sum fun n hn => point t ht n hn).trans h)
    rw [← sum_mul, ← sum_div]
    apply mul_le_mul_of_nonneg_right _ (gp _).le
    rw [le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, ← Real.exp_add, add_halves]
    exact cpsi t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  calc
    _ = 1/t/(2*Real.pi) * (t^2/16/4*g 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (grow t ht) (by norm_num)) (gp _).le)
      (by positivity)
private def U (C : ℝ) :=
  2 * Real.sqrt (Real.exp 1) * Real.log (2 * Real.exp 1) * (1 + C*1) + C * (1+1)

private lemma scale {t : ℝ} (ht : 100 ≤ t) : Real.exp 1 ≤ 1 * Real.exp 1 / (1/t) := by
  rw [one_mul, one_div, div_inv_eq_mul]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)

private lemma upper (C : ℝ) (hC : 0 < C) (t : ℝ) (ht : 100 ≤ t) :
    2 * Real.sqrt (Real.exp 1) * (Real.log (2 * Real.exp 1) /
      Real.log (1 * Real.exp 1 / (1/t))) * (1 + C * 1) +
      C * (1/t * Real.log (Real.exp 1) / Real.sqrt (Real.exp 1) + Real.log (Real.exp 1)) ≤ U C := by
  have ht0 : 0 < t := by linarith
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have ha := Real.log_le_log (Real.exp_pos _) (scale ht)
  rw [Real.log_exp] at ha
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_self (Real.log_nonneg (by linarith)) ha
  · rw [Real.log_exp, mul_one]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add_left
    exact (div_le_self (by positivity) (Real.one_le_sqrt.mpr he)).trans
      ((div_le_one ht0).mpr (by linarith))
end
end WideGaussian

theorem Conjectures.Cuts.Refute50c8b8a53f65d9380460aa8a : ¬ (∃ C : ℝ, 0 < C ∧
  ∀ (Δ η s : ℝ),
    0 < Δ → 0 < η → η ≤ 1 → 1 ≤ s →
    2 ≤ η * Real.exp s / Δ →
    (∀ y z : ℝ, 1 ≤ y → 1 < z →
      ((Nat.primeCounting ⌊y + z⌋₊ : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ)) ≤
        2 * z / Real.log z) →
      let x : ℝ := Real.exp s
      let Ψ : ℝ → ℝ := fun u => Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)
      let B : ℝ := (Δ / (2 * Real.pi)) *
        (∑' n : ℕ, if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            |Ψ (Δ * (s - Real.log (n : ℝ)))| else 0)
      B ≤ 2 * Real.sqrt x * (Real.log (2 * x) / Real.log (η * x / Δ)) * (1 + C * η) +
        C * (Δ * Real.log x / Real.sqrt x + Real.log x)) := by
  rintro ⟨C,hC,h⟩
  let A := WideGaussian.g 1 / (128 * Real.pi)
  have ha : 0 < A := div_pos (WideGaussian.gp _) (by positivity)
  let t := max 100 (WideGaussian.U C / A + 1)
  have ht : 100 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  have hh : WideGaussian.U C < A * t := by
    rw [mul_comm, ← div_lt_iff₀ ha]
    exact lt_of_lt_of_le (by linarith : WideGaussian.U C/A < WideGaussian.U C/A + 1)
      (le_max_right _ _)
  have hbound := h (1/t) 1 1 (by positivity) zero_lt_one le_rfl le_rfl
    (le_trans (by linarith [Real.add_one_le_exp 1]) (WideGaussian.scale ht)) WideGaussian.bt
  exact hh.not_ge ((WideGaussian.lower t ht).trans (hbound.trans (WideGaussian.upper C hC t ht)))
