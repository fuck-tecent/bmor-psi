import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsTools
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.SingularTail
import Conjectures.Goldbach.KcOmegaSingularSeriesV2

namespace KcOmegaVeryShortAsymptotic.MajorArcs

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval KcOmegaVeryShortAsymptotic.MinorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### Step M4: Complete pointwise major-arc evaluation -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- Pointwise major-arc evaluation: for every `N ∈ [X, 2X]`, the major-arc integral of
`S_total * S_j * e(-N θ)` equals `Sstar N * ∑_{m ∈ M_good, m < N} rfun N m` up to explicit
pointwise GRH, singular-series, and smoothing error terms. -/
theorem major_arc_main_eval
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_maj : ℝ, 0 < C_maj ∧ ∀ (X M₀ R_tent j N : ℕ) (Y_sm Q₀ Q₁ : ℝ) (sqfree : Bool),
      1000 ≤ X → 500 ≤ M₀ → 2 * X ≤ 2 ^ (R_tent + 1) * M₀ → 4 * (2 ^ R_tent * M₀) ≤ 8 * X →
      1 ≤ j → X ≤ N → N ≤ 2 * X → 4 * M₀ ≤ X →
      3 ≤ Y_sm → Y_sm ≤ (X : ℝ) → 1 ≤ Q₀ → 1 ≤ Q₁ → 2 * Q₀ ^ 2 * Q₁ < (X : ℝ) →
      ‖(∫ θ in (0 : ℝ)..1,
          if θ ∈ majorArcs X Q₀ Q₁ then
            S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)
          else 0) -
        ((Sstar N * ∑ m ∈ (M_good X Y_sm j sqfree).filter (fun m => m < N), rfun N m : ℝ) : ℂ)‖ ≤
      C_maj * (
        ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 +
        Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 +
        ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ +
        (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
          Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) +
        (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
          ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
           ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
           (X : ℝ) / (Y_sm - 2) +
           (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm))) := by
  obtain ⟨C_2, hC2, hStent⟩ := grh_S_tent_pointwise hGRH
  obtain ⟨C_3, hC3, hSQ⟩ := grh_S_Q_pointwise hGRH
  obtain ⟨C_4, hC4, hPC⟩ := grh_prime_count_vs_inv_log hGRH
  obtain ⟨C_sing, hCsing, hSing⟩ := Conjectures.Goldbach.KcOmegaSingularSeriesV2
  refine ⟨10000 * (C_2 + C_3 + C_4 + Real.exp 250 + 10), by positivity, ?_⟩
  intro X M₀ R_tent j N Y_sm Q₀ Q₁ sqfree hX hM₀ hRcov hRmax hj hXN hN2X h4M₀ hY3 hYX hQ₀ hQ₁ hdisj
  let δ : ℝ := Q₁ / (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    have hQ02 : 1 ≤ Q₀ ^ 2 := by nlinarith
    dsimp [δ]; rw [div_le_iff₀ hXpos]; nlinarith
  -- Step 1: Rewrite major-arc integral via majorArcs_integral_eq_sum
  have hcF : Continuous (fun θ : ℝ => S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)) :=
    ((continuous_S_total M₀ R_tent).mul (continuous_S_j X j Y_sm sqfree)).mul (continuous_ee_mul (-(N : ℝ)))
  have hpF : Function.Periodic (fun θ : ℝ => S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)) 1 := by
    intro θ
    dsimp only
    rw [periodic_S_total M₀ R_tent θ, periodic_S_j X j Y_sm sqfree θ]
    congr 1
    rw [show -(N : ℝ) * (θ + 1) = -(N : ℝ) * θ + ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring, ee_add_int]
  have hM1 := majorArcs_integral_eq_sum hcF hpF (by omega) hQ₀ hQ₁ hdisj
  -- Define intermediate approximations:
  -- I1: replace S_total by (μ(d)/φ(d)) V_total
  -- I2: also replace S_j by W_d
  -- I3: extend ∫_{-δ}^δ to ∫_{-1/2}^{1/2}
  -- I4: complete ∑_{d ≤ Q₀} Bd d e N to Sbe e N = Sstar N * rfun N e
  -- I5: replace ∫_{-1/2}^{1/2} V_total V_Q ee(-N η) by #{q prime ∈ Q_set, e * q < N}
  -- I6: Sstar N * ∑_{m ∈ M_good, m < N} rfun N m
  let I0 : ℂ := ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
      ∫ η in (-δ)..δ, S_total M₀ R_tent ((a : ℝ) / (d : ℝ) + η) *
        S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))
  let I1 : ℂ := ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
      ∫ η in (-δ)..δ, ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
        S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))
  let I2 : ℂ := ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊,
      ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) *
        (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)))) *
      ∫ η in (-δ)..δ, V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)
  let I3 : ℂ := ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊,
      ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) *
        (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)))) *
      ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)
  let I4 : ℂ := ∑ e ∈ E_set X Y_sm j sqfree,
      ((Sstar N * rfun N e : ℝ) : ℂ) *
        ∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
          ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)
  let I5 : ℂ := ∑ e ∈ E_set X Y_sm j sqfree,
      ((Sstar N * rfun N e : ℝ) : ℂ) * (((Q_set X Y_sm e).filter (fun q => e * q < N)).card : ℂ)
  let I6 : ℂ := ((Sstar N * ∑ m ∈ (M_good X Y_sm j sqfree).filter (fun m => m < N), rfun N m : ℝ) : ℂ)
  have hM1_eq : (∫ θ in (0 : ℝ)..1,
      if θ ∈ majorArcs X Q₀ Q₁ then
        S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ)
      else 0) = I0 := hM1
  -- Bound ‖I0 - I1‖
  have hE01 : ‖I0 - I1‖ ≤
      10 * C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) *
        (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
    dsimp [I0, I1]
    rw [← Finset.sum_sub_distrib]
    calc ‖_‖ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          ‖∫ η in (-δ)..δ, (S_total M₀ R_tent ((a : ℝ) / (d : ℝ) + η) -
              (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
            S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          have hc1 : Continuous (fun η : ℝ => S_total M₀ R_tent ((a : ℝ) / (d : ℝ) + η) *
              S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))) :=
            hcF.comp (continuous_const.add continuous_id)
          have hc2 : Continuous (fun η : ℝ =>
              ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
              S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))) :=
            ((continuous_const.mul (continuous_V_total M₀ R_tent)).mul
              ((continuous_S_j X j Y_sm sqfree).comp (continuous_const.add continuous_id))).mul
              ((continuous_ee_mul (-(N : ℝ))).comp (continuous_const.add continuous_id))
          rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
          refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun η _ => by ring))
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          ((2 * δ) * (C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ)) *
            (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 * (2 * (X : ℝ)))) := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun a ha => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdQ₀ : (d : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd).2
          have hcop : Nat.Coprime (a : ℤ).natAbs d := by simpa using (Finset.mem_filter.mp ha).2
          have hpt : ∀ η ∈ Set.uIoc (-δ) δ,
              ‖(S_total M₀ R_tent ((a : ℝ) / (d : ℝ) + η) -
                (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
                S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))‖ ≤
              C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ)) *
                (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 * (2 * (X : ℝ)) := by
            intro η hη
            rw [Set.uIoc_of_le (by linarith : -δ ≤ δ)] at hη
            have habsη : |η| ≤ Q₁ / (X : ℝ) := abs_le.mpr ⟨hη.1.le, hη.2⟩
            rw [norm_mul, norm_mul, norm_ee, mul_one]
            have hStot_bd : ‖S_total M₀ R_tent ((a : ℝ) / (d : ℝ) + η) -
                (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η‖ ≤
                C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ)) *
                  (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
              unfold S_total V_total
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              calc _ ≤ ∑ r ∈ Finset.range (R_tent + 1),
                    ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (d : ℝ) + η) -
                      (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) *
                        V_tent (2 ^ r * M₀) η‖ := norm_sum_le _ _
                _ ≤ ∑ _r ∈ Finset.range (R_tent + 1),
                    (C_2 * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ)) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2) := by
                    refine Finset.sum_le_sum fun r hr => ?_
                    rw [Finset.mem_range] at hr
                    have hM500 : 500 ≤ 2 ^ r * M₀ := by
                      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num); nlinarith
                    have hM2X : 2 ^ r * M₀ ≤ 2 * X := by
                      have hpow : 2 ^ r ≤ 2 ^ R_tent := Nat.pow_le_pow_right (by norm_num) (by omega)
                      have h1 : 4 * (2 ^ r * M₀) ≤ 4 * (2 ^ R_tent * M₀) :=
                        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M₀ hpow)
                      omega
                    have h1 := hStent X (2 ^ r * M₀) d (a : ℤ) Q₁ η (by omega) hM500 hM2X hd1 hcop hQ₁ habsη
                    refine h1.trans ?_
                    have hsq : Real.sqrt ((2 ^ r * M₀ : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) :=
                      Real.sqrt_le_sqrt (by exact_mod_cast hM2X)
                    have hlog : Real.log (8 * (d : ℝ) * (X : ℝ) + 2) ≤ Real.log (8 * Q₀ * (X : ℝ) + 2) :=
                      Real.log_le_log (by positivity) (by nlinarith)
                    have hlog_nn : 0 ≤ Real.log (8 * (d : ℝ) * (X : ℝ) + 2) :=
                      Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hXpos.le])
                    have hA : C_2 * (d : ℝ) * Q₁ * Real.sqrt ((2 ^ r * M₀ : ℕ) : ℝ) ≤
                        C_2 * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ)) := by
                      have h1' : C_2 * (d : ℝ) * Q₁ ≤ C_2 * Q₀ * Q₁ :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdQ₀ hC2.le) (by linarith)
                      exact mul_le_mul h1' hsq (Real.sqrt_nonneg _) (by positivity)
                    exact mul_le_mul hA (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
                _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            exact mul_le_mul hStot_bd (norm_S_j_le hj (by linarith) _) (norm_nonneg _) (by positivity)
          have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [show δ - (-δ) = 2 * δ by ring, abs_of_pos (by positivity)] at hnorm_int
          linarith
      _ ≤ 10 * C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) *
            (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
          have hcnt : ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ) ≤ Q₀ ^ 2 := by
            calc _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Q₀ := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                  have h1 : ((Finset.range d).filter (fun a => Nat.Coprime a d)).card ≤ d :=
                    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
                  have h2 : (d : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd).2
                  exact (Nat.cast_le.mpr h1).trans h2
              _ = ((Finset.Icc 1 ⌊Q₀⌋₊).card : ℝ) * Q₀ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ Q₀ * Q₀ := by
                  have h1 : ((Finset.Icc 1 ⌊Q₀⌋₊).card : ℝ) ≤ Q₀ := by
                    rw [Nat.card_Icc]; have : ⌊Q₀⌋₊ + 1 - 1 = ⌊Q₀⌋₊ := by omega
                    rw [this]; exact Nat.floor_le (by linarith)
                  exact mul_le_mul_of_nonneg_right h1 (by linarith)
              _ = Q₀ ^ 2 := (sq Q₀).symm
          let K : ℝ := (2 * δ) * (C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ)) *
            (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 * (2 * (X : ℝ)))
          have hpull : ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), K =
              (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ)) * K := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [hpull]
          have hK0 : 0 ≤ K := by dsimp [K]; positivity
          have h1 : (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ)) * K ≤ Q₀ ^ 2 * K :=
            mul_le_mul_of_nonneg_right hcnt hK0
          have hsqrt2 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]
            have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
          have hK_le : Q₀ ^ 2 * K ≤ 10 * C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) *
              (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
            dsimp [K, δ]
            have hrew : Q₀ ^ 2 * (2 * (Q₁ / (X : ℝ)) * (C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * Q₁ *
                  Real.sqrt (2 * (X : ℝ)) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 * (2 * (X : ℝ)))) =
                4 * C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 *
                  Real.sqrt (2 * (X : ℝ)) := by field_simp [hXpos.ne']; ring
            rw [hrew]
            have hnn : 0 ≤ C_2 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 := by positivity
            nlinarith [Real.sqrt_nonneg (X : ℝ)]
          exact h1.trans hK_le
  -- Bound ‖I1 - I2‖
  have hE12 : ‖I1 - I2‖ ≤
      100 * C_3 * Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) *
        (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
    -- Rewrite I2 with inner sum over a inside so it matches I1's double sum
    have hI2_eq : I2 = ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        ∫ η in (-δ)..δ, ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
          W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η)) := by
      dsimp [I2]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun η _ => ?_
      have hee : ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η)) =
          ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)) * ee (-(N : ℝ) * η) := by
        rw [← ee_add]; congr 1; ring
      rw [hee]; ring
    rw [hI2_eq]; dsimp [I1]
    rw [← Finset.sum_sub_distrib]
    have hVtot_bd : ∀ η : ℝ, ‖V_total M₀ R_tent η‖ ≤ 8 * (X : ℝ) := by
      intro η
      have hVtot_eq : V_total M₀ R_tent η =
          ∑ k ∈ Finset.Icc 1 (4 * (2 ^ R_tent * M₀)), (phiTotal M₀ R_tent k : ℂ) * ee (η * (k : ℝ)) := by
        unfold V_total V_tent phiTotal
        have h1 : ∀ r ∈ Finset.range (R_tent + 1),
            ∑ k ∈ Finset.Icc 1 (4 * (2 ^ r * M₀)), (tent (2 ^ r * M₀) k : ℂ) * ee (η * (k : ℝ)) =
            ∑ k ∈ Finset.Icc 1 (4 * (2 ^ R_tent * M₀)), (tent (2 ^ r * M₀) k : ℂ) * ee (η * (k : ℝ)) := by
          intro r hr; rw [Finset.mem_range] at hr
          have hpow : 2 ^ r ≤ 2 ^ R_tent := Nat.pow_le_pow_right (by norm_num) (by omega)
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M₀ hpow)))
            fun k hk hnot => ?_
          rw [Finset.mem_Icc] at hk hnot
          rw [tent_eq_zero_of_ge _ k (by omega)]; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [hVtot_eq]
      calc ‖_‖ ≤ ∑ k ∈ Finset.Icc 1 (4 * (2 ^ R_tent * M₀)), ‖(phiTotal M₀ R_tent k : ℂ) * ee (η * (k : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 (4 * (2 ^ R_tent * M₀)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phiTotal_nonneg _ _ _)]
            exact phiTotal_le_one (by omega)
        _ = ((4 * (2 ^ R_tent * M₀) : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
        _ ≤ 8 * (X : ℝ) := by exact_mod_cast hRmax
    -- Bound ∑_{e ∈ E_set} √(2 X / e) ≤ 4 * X / √Y_sm
    have hsum_e : ∑ e ∈ E_set X Y_sm j sqfree, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) ≤ 4 * (X : ℝ) / Real.sqrt Y_sm := by
      calc _ ≤ ∑ e ∈ Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * (X : ℝ)) * ∑ e ∈ Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊, 1 / Real.sqrt (e : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
            rw [Real.sqrt_div (by positivity), mul_one_div]
        _ ≤ Real.sqrt (2 * (X : ℝ)) * (2 * Real.sqrt (⌊2 * (X : ℝ) / Y_sm⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (2 * (X : ℝ)) * (2 * Real.sqrt (2 * (X : ℝ) / Y_sm)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))) (by norm_num)) (Real.sqrt_nonneg _)
        _ = 4 * (X : ℝ) / Real.sqrt Y_sm := by
            rw [Real.sqrt_div (by positivity)]
            have hsq : Real.sqrt (2 * (X : ℝ)) * Real.sqrt (2 * (X : ℝ)) = 2 * (X : ℝ) :=
              Real.mul_self_sqrt (by positivity)
            have hrew : Real.sqrt (2 * (X : ℝ)) * (2 * (Real.sqrt (2 * (X : ℝ)) / Real.sqrt Y_sm)) =
                2 * (Real.sqrt (2 * (X : ℝ)) * Real.sqrt (2 * (X : ℝ))) / Real.sqrt Y_sm := by ring
            rw [hrew, hsq]; ring
    calc ‖_‖ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          ‖∫ η in (-δ)..δ, ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
            (S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) - W_d X Y_sm j sqfree d η) *
            ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          have hc1 : Continuous (fun η : ℝ =>
              ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
              S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))) :=
            ((continuous_const.mul (continuous_V_total M₀ R_tent)).mul
              ((continuous_S_j X j Y_sm sqfree).comp (continuous_const.add continuous_id))).mul
              ((continuous_ee_mul (-(N : ℝ))).comp (continuous_const.add continuous_id))
          have hc2 : Continuous (fun η : ℝ =>
              ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
              W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))) :=
            ((continuous_const.mul (continuous_V_total M₀ R_tent)).mul (continuous_W_d X j d Y_sm sqfree)).mul
              ((continuous_ee_mul (-(N : ℝ))).comp (continuous_const.add continuous_id))
          rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
          refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun η _ => by ring))
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          ((2 * δ) * ((8 * (X : ℝ)) * (C_3 * Q₀ * Q₁ * (4 * (X : ℝ) / Real.sqrt Y_sm) *
            (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2))) := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun a ha => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdQ₀ : (d : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd).2
          have hcop : Nat.Coprime (a : ℤ).natAbs d := by simpa using (Finset.mem_filter.mp ha).2
          have hcd1 : ‖(((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ))‖ ≤ 1 := by
            rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
            have hμ1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              by_cases hs : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
            have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            exact div_le_one_of_le₀ (hμ1.trans hphi1) (by positivity)
          have hpt : ∀ η ∈ Set.uIoc (-δ) δ,
              ‖((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_total M₀ R_tent η) *
                (S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) - W_d X Y_sm j sqfree d η) *
                ee (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + η))‖ ≤
              (8 * (X : ℝ)) * (C_3 * Q₀ * Q₁ * (4 * (X : ℝ) / Real.sqrt Y_sm) *
                (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2) := by
            intro η hη
            rw [Set.uIoc_of_le (by linarith : -δ ≤ δ)] at hη
            have habsη : |η| ≤ Q₁ / (X : ℝ) := abs_le.mpr ⟨hη.1.le, hη.2⟩
            rw [norm_mul, norm_mul, norm_mul, norm_ee, mul_one]
            have h1 : ‖(((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ))‖ * ‖V_total M₀ R_tent η‖ ≤
                8 * (X : ℝ) := (mul_le_of_le_one_left (norm_nonneg _) hcd1).trans (hVtot_bd η)
            have h2 : ‖S_j X Y_sm j sqfree ((a : ℝ) / (d : ℝ) + η) - W_d X Y_sm j sqfree d η‖ ≤
                C_3 * Q₀ * Q₁ * (4 * (X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
              unfold S_j W_d
              rw [← Finset.sum_sub_distrib]
              calc _ ≤ ∑ e ∈ E_set X Y_sm j sqfree,
                    ‖S_Q X Y_sm e (((a : ℝ) / (d : ℝ) + η) * (e : ℝ)) -
                      (((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
                        (Nat.totient (d / Nat.gcd d e) : ℂ)) * V_Q X Y_sm e ((e : ℝ) * η)‖ := norm_sum_le _ _
                _ ≤ ∑ e ∈ E_set X Y_sm j sqfree,
                    (C_3 * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2) := by
                    refine Finset.sum_le_sum fun e he => ?_
                    have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
                    have he2X : e ≤ 2 * X := by
                      have h1' : (e : ℝ) ≤ 2 * (X : ℝ) / Y_sm := (Nat.le_floor_iff (by positivity)).mp heI.2
                      have h2' : 2 * (X : ℝ) / Y_sm ≤ 2 * (X : ℝ) := div_le_self (by positivity) (by linarith)
                      exact_mod_cast h1'.trans h2'
                    rw [show ((a : ℝ) / (d : ℝ) + η) * (e : ℝ) = (a : ℝ) * (e : ℝ) / (d : ℝ) + (e : ℝ) * η by ring]
                    have hbd := hSQ X d e (a : ℤ) Y_sm Q₁ η (by omega) hd1 hcop heI.1 he2X (by linarith) hQ₁ habsη
                    refine hbd.trans ?_
                    have hlog : Real.log (4 * (d : ℝ) * (X : ℝ) + 2) ≤ Real.log (4 * Q₀ * (X : ℝ) + 2) :=
                      Real.log_le_log (by positivity) (by nlinarith)
                    have hlog_nn : 0 ≤ Real.log (4 * (d : ℝ) * (X : ℝ) + 2) :=
                      Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hXpos.le])
                    have hA : C_3 * (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) ≤
                        C_3 * Q₀ * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := by
                      have : C_3 * (d : ℝ) * Q₁ ≤ C_3 * Q₀ * Q₁ :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdQ₀ hC3.le) (by linarith)
                      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
                    exact mul_le_mul hA (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
                _ = (C_3 * Q₀ * Q₁ * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2) *
                    ∑ e ∈ E_set X Y_sm j sqfree, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
                _ ≤ (C_3 * Q₀ * Q₁ * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2) * (4 * (X : ℝ) / Real.sqrt Y_sm) :=
                    mul_le_mul_of_nonneg_left hsum_e (by positivity)
                _ = _ := by ring
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [show δ - (-δ) = 2 * δ by ring, abs_of_pos (by positivity)] at hnorm_int
          linarith
      _ ≤ 100 * C_3 * Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) *
            (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
          have hcnt : ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ) ≤ Q₀ ^ 2 := by
            calc _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Q₀ := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                  have h1 : ((Finset.range d).filter (fun a => Nat.Coprime a d)).card ≤ d :=
                    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
                  have h2 : (d : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd).2
                  exact (Nat.cast_le.mpr h1).trans h2
              _ = ((Finset.Icc 1 ⌊Q₀⌋₊).card : ℝ) * Q₀ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ Q₀ * Q₀ := by
                  have h1 : ((Finset.Icc 1 ⌊Q₀⌋₊).card : ℝ) ≤ Q₀ := by
                    rw [Nat.card_Icc]; have : ⌊Q₀⌋₊ + 1 - 1 = ⌊Q₀⌋₊ := by omega
                    rw [this]; exact Nat.floor_le (by linarith)
                  exact mul_le_mul_of_nonneg_right h1 (by linarith)
              _ = Q₀ ^ 2 := (sq Q₀).symm
          let K : ℝ := (2 * δ) * ((8 * (X : ℝ)) * (C_3 * Q₀ * Q₁ * (4 * (X : ℝ) / Real.sqrt Y_sm) *
            (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2))
          have hpull : ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), K =
              (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ)) * K := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [hpull]
          have h1 : (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ)) * K ≤ Q₀ ^ 2 * K :=
            mul_le_mul_of_nonneg_right hcnt (by dsimp [K]; positivity)
          have hrew : Q₀ ^ 2 * K = 64 * C_3 * Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) *
              (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by
            dsimp [K, δ]; field_simp [hXpos.ne']; ring
          rw [hrew] at h1
          have hnn : 0 ≤ C_3 * Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by positivity
          linarith
  -- Bound ‖I2 - I3‖ via tail_integral_V_total_W_d_le
  have hE23 : ‖I2 - I3‖ ≤
      4 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
    dsimp [I2, I3]
    rw [← Finset.sum_sub_distrib]
    calc ‖_‖ ≤ ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊,
          ‖((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) *
              (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)))) *
            ((∫ η in (-δ)..δ, V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)) -
             (∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => by congr 1; ring))
      _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊Q₀⌋₊,
          (4 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          rw [norm_mul]
          have hcoeff1 : ‖(((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) *
              (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)))‖ ≤ 1 := by
            rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
            have hμ1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              by_cases hs : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
            have hcd : ‖∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ))‖ ≤
                (Nat.totient d : ℝ) := by
              calc _ ≤ ∑ _a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), (1 : ℝ) :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_ee _).le)
                _ = (Nat.totient d : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                    simp [Nat.totient, Nat.coprime_comm]
            have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            calc |(ArithmeticFunction.moebius d : ℝ)| / (Nat.totient d : ℝ) *
                  ‖∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ))‖
                ≤ (1 / (Nat.totient d : ℝ)) * (Nat.totient d : ℝ) :=
                  mul_le_mul (div_le_div_of_nonneg_right hμ1 hphi_pos.le) hcd (norm_nonneg _) (by positivity)
              _ = 1 := one_div_mul_cancel hphi_pos.ne'
          refine (mul_le_of_le_one_left (norm_nonneg _) hcoeff1).trans ?_
          let h_int : ℝ → ℂ := fun η => V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)
          have hch : Continuous h_int :=
            ((continuous_V_total M₀ R_tent).mul (continuous_W_d X j d Y_sm sqfree)).mul (continuous_ee_mul (-(N : ℝ)))
          have hs1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hch.intervalIntegrable (-(1 / 2 : ℝ)) (-δ)) (hch.intervalIntegrable (-δ) δ)).symm
          have hs2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hch.intervalIntegrable (-(1 / 2 : ℝ)) δ) (hch.intervalIntegrable δ (1 / 2 : ℝ))).symm
          have hdiff : (∫ η in (-δ)..δ, h_int η) - (∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), h_int η) =
              -((∫ η in (-(1 / 2 : ℝ))..(-δ), h_int η) + (∫ η in δ..(1 / 2 : ℝ), h_int η)) := by
            rw [hs2, hs1]; ring
          rw [hdiff, norm_neg]
          exact (norm_add_le _ _).trans (tail_integral_V_total_W_d_le (by omega) (by omega) hY3 hd1 hQ₁ hδhalf)
      _ ≤ 4 * ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have hcard : ((⌊Q₀⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ Q₀ := by
            have : ⌊Q₀⌋₊ + 1 - 1 = ⌊Q₀⌋₊ := by omega
            rw [this]; exact Nat.floor_le (by linarith)
          have hnn : 0 ≤ 4 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by positivity
          have h1 := mul_le_mul_of_nonneg_right hcard hnn
          exact h1.trans (le_of_eq (by ring))
  -- Bound ‖I3 - I4‖ using eval_full_integral_V_total_V_Q + singular_series_tail_sqrt_log + Sbe_eq_Sstar_mul_rfun
  have hE34 : ‖I3 - I4‖ ≤
      2 * Real.exp 250 * (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
        Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) := by
    let cd : ℕ → ℕ → ℂ := fun d M =>
      ∑ a ∈ Finset.range d, if Nat.Coprime a d then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * M : ℕ) : ℂ) / (d : ℂ)) else 0
    let Bd : ℕ → ℕ → ℕ → ℂ := fun d e M =>
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) *
        cd d M / ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ))
    have hI3_eq : I3 = ∑ e ∈ E_set X Y_sm j sqfree,
        (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N) *
          ∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
            ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ) := by
      dsimp [I3]
      have h1 : ∀ d ∈ Finset.Icc 1 ⌊Q₀⌋₊,
          ((((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) *
              (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)))) *
            (∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)) =
          ∑ e ∈ E_set X Y_sm j sqfree,
            Bd d e N * ∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
              ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [cd_neg_eq_cd d N hd1]
        have hW_expand : ∀ η : ℝ, V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η) =
            ∑ e ∈ E_set X Y_sm j sqfree,
              (((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
                (Nat.totient (d / Nat.gcd d e) : ℂ)) *
              (V_total M₀ R_tent η * V_Q X Y_sm e ((e : ℝ) * η) * ee (-(N : ℝ) * η)) := by
          intro η; unfold W_d; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => by ring
        simp_rw [hW_expand]
        rw [intervalIntegral_finset_sum_helper (E_set X Y_sm j sqfree) _ (fun e _ => by
          have hcVQ : Continuous (fun η : ℝ => V_Q X Y_sm e ((e : ℝ) * η)) := by
            unfold V_Q; refine continuous_sum_helper _ _ fun n _ => ?_
            exact ((continuous_ee_mul ((e : ℝ) * (n : ℝ))).const_mul _).congr fun η => by congr 1; ring
          exact ((((continuous_V_total M₀ R_tent).mul hcVQ).mul (continuous_ee_mul (-(N : ℝ)))).const_mul _).intervalIntegrable _ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [intervalIntegral.integral_const_mul, eval_full_integral_V_total_V_Q hN2X (by
          have : 2 ^ (R_tent + 1) * M₀ = 2 * (2 ^ R_tent * M₀) := by rw [pow_succ]; ring
          omega)]
        dsimp [Bd, cd]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
    rw [hI3_eq]; dsimp [I4]; rw [← Finset.sum_sub_distrib]
    have hY_div : 2 ≤ 2 * (X : ℝ) / Y_sm := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have htail_bd : ∑ e ∈ Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊,
        (1 / (e : ℝ)) * ∑' d : ℕ, (if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0) ≤
        Real.exp 250 * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
          Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) :=
      singular_series_tail_sqrt_log (N := N) (Q₀ := Q₀) (Y := 2 * (X : ℝ) / Y_sm) (by omega) hQ₀ hY_div
    have hdiff_e : ∀ e ∈ E_set X Y_sm j sqfree,
        ‖(∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N) - ((Sstar N * rfun N e : ℝ) : ℂ)‖ ≤
          ∑' d : ℕ, if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0 := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hS := hSing N e Q₀ (2 * (X : ℝ) / Y_sm) (by omega) he1 hQ₀ hY_div
      have hsum_norm : Summable (fun d : ℕ => ‖Bd d e N‖) := hS.2.1
      have hsum_Bd : Summable (fun d : ℕ => Bd d e N) := hsum_norm.of_norm
      have htsum_eq : (∑' d : ℕ, Bd d e N) = ((Sstar N * rfun N e : ℝ) : ℂ) := by
        dsimp only [Bd, cd]
        rw [hS.2.2.1]
        dsimp only
        rw [Sbe_eq_Sstar_mul_rfun (by omega) he1]
      have hBd0 : Bd 0 e N = 0 := by dsimp [Bd]; simp
      have hsplit_tsum : (∑' d : ℕ, Bd d e N) =
          (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N) +
          ∑' d : ℕ, if Q₀ < (d : ℝ) then Bd d e N else 0 := by
        have hsum_tail : Summable (fun d : ℕ => if Q₀ < (d : ℝ) then Bd d e N else 0) :=
          Summable.of_norm_bounded hsum_norm (fun d => by by_cases h : Q₀ < (d : ℝ) <;> simp [h])
        have hsum_head : Summable (fun d : ℕ => if d ∈ Finset.Icc 1 ⌊Q₀⌋₊ then Bd d e N else 0) :=
          summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊Q₀⌋₊) (fun d hd => ite_eq_right_iff.mpr fun h => (hd h).elim)
        have hhead_eq : (∑' d : ℕ, if d ∈ Finset.Icc 1 ⌊Q₀⌋₊ then Bd d e N else 0) =
            ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N := by
          rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Q₀⌋₊) (fun d hd => if_neg hd)]
          exact Finset.sum_congr rfl fun d hd => if_pos hd
        rw [← hhead_eq, ← hsum_head.tsum_add hsum_tail]
        refine tsum_congr fun d => ?_
        by_cases hd0 : d = 0
        · subst hd0; simp only [hBd0, Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte,
            Nat.cast_zero, zero_add]; exact (ite_eq_right_iff.mpr fun h => by linarith).symm
        · by_cases hle : (d : ℝ) ≤ Q₀
          · have hmem : d ∈ Finset.Icc 1 ⌊Q₀⌋₊ := Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hle⟩
            have hnot : ¬ (Q₀ < (d : ℝ)) := not_lt.mpr hle
            simp only [hmem, hnot, ↓reduceIte, add_zero]
          · have hgt : Q₀ < (d : ℝ) := lt_of_not_ge hle
            have hnot : d ∉ Finset.Icc 1 ⌊Q₀⌋₊ := fun hm => hle ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2)
            simp only [hnot, hgt, ↓reduceIte, zero_add]
      rw [← htsum_eq, hsplit_tsum, show (∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N) -
          ((∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N) + ∑' d : ℕ, if Q₀ < (d : ℝ) then Bd d e N else 0) =
        -(∑' d : ℕ, if Q₀ < (d : ℝ) then Bd d e N else 0) by ring, norm_neg]
      have hsum_tail_norm : Summable (fun d : ℕ => if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0) :=
        Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
          (fun d => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hsum_norm
      calc ‖∑' d : ℕ, if Q₀ < (d : ℝ) then Bd d e N else 0‖
          ≤ ∑' d : ℕ, ‖if Q₀ < (d : ℝ) then Bd d e N else 0‖ :=
            norm_tsum_le_tsum_norm (by
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hsum_norm
              by_cases h : Q₀ < (d : ℝ) <;> simp [h])
        _ = ∑' d : ℕ, if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0 :=
            tsum_congr fun d => by split_ifs <;> simp
    have hinner_bd : ∀ e ∈ E_set X Y_sm j sqfree,
        ‖∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
          ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ 2 * (X : ℝ) / (e : ℝ) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      calc _ ≤ ∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
            ‖((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hqgt : Y_sm < (n : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
            have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
              have : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
              simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (phiTotal_nonneg _ _ _) (by linarith))]
            exact (div_le_one (by linarith)).mpr ((phiTotal_le_one (by omega)).trans hlog1)
        _ = (((Q_int X Y_sm e).filter (fun n => e * n < N)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((2 * X / e : ℕ) : ℝ) := by
            have hsub : (Q_int X Y_sm e).filter (fun n => e * n < N) ⊆ Finset.Icc 1 (2 * X / e) :=
              (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            have hcard : ((Q_int X Y_sm e).filter (fun n => e * n < N)).card ≤ 2 * X / e :=
              (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
            exact_mod_cast hcard
        _ ≤ 2 * (X : ℝ) / (e : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast he1 : (0 : ℝ) < (e : ℝ))]
            exact_mod_cast Nat.div_mul_le_self (2 * X) e
    calc ‖_‖ ≤ ∑ e ∈ E_set X Y_sm j sqfree,
          ‖((∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, Bd d e N) - ((Sstar N * rfun N e : ℝ) : ℂ)) *
            ∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
              ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun e _ => by congr 1; ring))
      _ ≤ ∑ e ∈ E_set X Y_sm j sqfree,
          (2 * (X : ℝ)) * ((1 / (e : ℝ)) * ∑' d : ℕ, if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [norm_mul]
          have h1 := mul_le_mul (hdiff_e e he) (hinner_bd e he) (norm_nonneg _)
            (tsum_nonneg fun d => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
          have hrew : (∑' d : ℕ, if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0) * (2 * (X : ℝ) / (e : ℝ)) =
              (2 * (X : ℝ)) * ((1 / (e : ℝ)) * ∑' d : ℕ, if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0) := by ring
          linarith
      _ ≤ (2 * (X : ℝ)) * ∑ e ∈ Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊,
          (1 / (e : ℝ)) * ∑' d : ℕ, if Q₀ < (d : ℝ) then ‖Bd d e N‖ else 0 := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
            mul_nonneg (by positivity) (tsum_nonneg fun d => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]))
      _ ≤ (2 * (X : ℝ)) * (Real.exp 250 * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
            Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left htail_bd (by positivity)
      _ = _ := by ring
  -- Bound ‖I4 - I5‖ using grh_prime_count_vs_inv_log + Sstar_mul_rfun_le
  have hSstar_ub : ∀ e ∈ E_set X Y_sm j sqfree,
      Sstar N * rfun N e ≤ 1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 := by
    intro e he
    have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
    have he2X : e ≤ 2 * X := by
      have h1' : (e : ℝ) ≤ 2 * (X : ℝ) / Y_sm := (Nat.le_floor_iff (by positivity)).mp heI.2
      have h2' : 2 * (X : ℝ) / Y_sm ≤ 2 * (X : ℝ) := div_le_self (by positivity) (by linarith)
      exact_mod_cast h1'.trans h2'
    have h1 := Sstar_mul_rfun_le (N := N) (e := e) (by omega) heI.1
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N * e)])) ?_ 4) (by norm_num))
    refine Real.log_le_log (by positivity) ?_
    have hNe : ((N * e : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
      have : N * e ≤ (2 * X) * (2 * X) := Nat.mul_le_mul hN2X he2X
      have hR : ((N * e : ℕ) : ℝ) ≤ (((2 * X) * (2 * X) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR ⊢; nlinarith
    linarith
  have hE45 : ‖I4 - I5‖ ≤
      1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
        (2 * (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
          (4 * C_4 + 4) * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2) := by
    dsimp [I4, I5]
    rw [← Finset.sum_sub_distrib]
    have hpt_e : ∀ e ∈ E_set X Y_sm j sqfree,
        ‖(∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
            ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)) -
          (((Q_set X Y_sm e).filter (fun q => e * q < N)).card : ℂ)‖ ≤
        (2 * (M₀ : ℝ) / (e : ℝ) + 1) +
        C_4 * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      let A : ℕ := max (maxPrimeFactor e) ⌊Y_sm⌋₊ + 1
      have hA3 : 3 ≤ A := by have : 3 ≤ ⌊Y_sm⌋₊ := Nat.le_floor hY3; dsimp [A]; omega
      let BN : ℕ := (N - 1) / e
      have hQiN : (Q_int X Y_sm e).filter (fun n => e * n < N) = Finset.Icc A BN := by
        ext n; simp only [Q_int, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hgt1, hgt2⟩, hlt⟩
          have h1 : maxPrimeFactor e < n := by exact_mod_cast hgt1
          have h2 : ⌊Y_sm⌋₊ < n := (Nat.floor_lt (by linarith)).mpr hgt2
          have h3 : n ≤ BN := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
          exact ⟨by dsimp [A]; omega, h3⟩
        · rintro ⟨hnA, hnB⟩
          have h1 : maxPrimeFactor e < n := by dsimp [A] at hnA; omega
          have h2 : ⌊Y_sm⌋₊ + 1 ≤ n := by dsimp [A] at hnA; omega
          have hYlt : Y_sm < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Y_sm) (by exact_mod_cast h2)
          have hmul : e * n ≤ N - 1 := by
            have := (Nat.le_div_iff_mul_le (by omega)).mp hnB; linarith
          have h2X : n ≤ 2 * X / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
          exact ⟨⟨⟨by omega, h2X⟩, by exact_mod_cast h1, hYlt⟩, by omega⟩
      have hQeN : (Q_set X Y_sm e).filter (fun q => e * q < N) = (Finset.Icc A BN).filter Nat.Prime := by
        ext q; simp only [Q_set, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hqp, hgt1, hgt2⟩, hlt⟩
          have h1 : maxPrimeFactor e < q := by exact_mod_cast hgt1
          have h2 : ⌊Y_sm⌋₊ < q := (Nat.floor_lt (by linarith)).mpr hgt2
          have h3 : q ≤ BN := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
          exact ⟨⟨by dsimp [A]; omega, h3⟩, hqp⟩
        · rintro ⟨⟨hqA, hqB⟩, hqp⟩
          have h1 : maxPrimeFactor e < q := by dsimp [A] at hqA; omega
          have h2 : ⌊Y_sm⌋₊ + 1 ≤ q := by dsimp [A] at hqA; omega
          have hYlt : Y_sm < (q : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Y_sm) (by exact_mod_cast h2)
          have hmul : e * q ≤ N - 1 := by have := (Nat.le_div_iff_mul_le (by omega)).mp hqB; linarith
          have h2X : q ≤ 2 * X / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
          exact ⟨⟨⟨by omega, h2X⟩, hqp, by exact_mod_cast h1, hYlt⟩, by omega⟩
      rw [hQiN, hQeN]
      by_cases hAB : BN < A
      · have hempty : Finset.Icc A BN = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty]; simp; positivity
      · push Not at hAB
        -- Rewrite complex norm as real abs
        have hC_eq : (∑ n ∈ Finset.Icc A BN, ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)) -
              (((Finset.Icc A BN).filter Nat.Prime).card : ℂ) =
            (((∑ n ∈ Finset.Icc A BN, phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ)) -
              (((Finset.Icc A BN).filter Nat.Prime).card : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_sub]
        rw [hC_eq, Complex.norm_real, Real.norm_eq_abs]
        -- Split via ∑_{n ∈ Icc A BN} 1 / log n
        have hdiff_phi : |(∑ n ∈ Finset.Icc A BN, phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ)) -
            (∑ n ∈ Finset.Icc A BN, 1 / Real.log (n : ℝ))| ≤ 2 * (M₀ : ℝ) / (e : ℝ) + 1 := by
          rw [← Finset.sum_sub_distrib]
          calc |∑ n ∈ Finset.Icc A BN, (phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) - 1 / Real.log (n : ℝ))|
              ≤ ∑ n ∈ Finset.Icc A BN, |phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) - 1 / Real.log (n : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n ∈ (Finset.Icc A BN).filter (fun n => N - e * n < 2 * M₀), (1 : ℝ) := by
                have hzero : ∑ n ∈ Finset.Icc A BN, |phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) - 1 / Real.log (n : ℝ)| =
                    ∑ n ∈ (Finset.Icc A BN).filter (fun n => N - e * n < 2 * M₀),
                      |phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) - 1 / Real.log (n : ℝ)| := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
                  have hge : 2 * M₀ ≤ N - e * n := by
                    by_contra hlt; push Not at hlt; exact hnot (Finset.mem_filter.mpr ⟨hn, hlt⟩)
                  have hle : N - e * n ≤ 2 ^ (R_tent + 1) * M₀ := by omega
                  rw [phiTotal_eq_one (by omega) hge hle, sub_self, abs_zero]
                rw [hzero]
                refine Finset.sum_le_sum fun n hn => ?_
                have hn3 : 3 ≤ n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
                have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
                  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
                  have he' : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
                  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he'
                have hp0 := phiTotal_nonneg M₀ R_tent (N - e * n)
                have hp1 := phiTotal_le_one (M₀ := M₀) (R := R_tent) (n := N - e * n) (by omega)
                have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
                rw [← sub_div, abs_div, abs_of_pos hlog_pos]
                have habs1 : |phiTotal M₀ R_tent (N - e * n) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                exact (div_le_one hlog_pos).mpr (habs1.trans hlog1)
            _ = (((Finset.Icc A BN).filter (fun n => N - e * n < 2 * M₀)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 * (M₀ : ℝ) / (e : ℝ) + 1 := by
                have hsub : (Finset.Icc A BN).filter (fun n => N - e * n < 2 * M₀) ⊆
                    Finset.Icc ((N - 2 * M₀) / e + 1) BN := by
                  intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
                  rw [Finset.mem_Icc]
                  refine ⟨?_, hn.1.2⟩
                  have hgt : N - 2 * M₀ < e * n := by omega
                  have hdiv_lt : (N - 2 * M₀) / e < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
                  omega
                have hcard : ((Finset.Icc A BN).filter (fun n => N - e * n < 2 * M₀)).card ≤
                    (Finset.Icc ((N - 2 * M₀) / e + 1) BN).card := Finset.card_le_card hsub
                have hcard_le : (Finset.Icc ((N - 2 * M₀) / e + 1) BN).card ≤ 2 * M₀ / e + 1 := by
                  rw [Nat.card_Icc]
                  have h1 : BN * e ≤ N - 1 := Nat.div_mul_le_self (N - 1) e
                  have h2 : N - 2 * M₀ < ((N - 2 * M₀) / e + 1) * e := by
                    have := Nat.div_add_mod (N - 2 * M₀) e
                    have := Nat.mod_lt (N - 2 * M₀) (by omega : 0 < e)
                    nlinarith
                  rw [add_mul, one_mul] at h2
                  have h3 : (BN - (N - 2 * M₀) / e) * e ≤ 2 * M₀ + e := by
                    by_cases hle' : (N - 2 * M₀) / e ≤ BN
                    · rw [Nat.sub_mul]; omega
                    · have : BN - (N - 2 * M₀) / e = 0 := by omega
                      rw [this, zero_mul]; omega
                  have h4 : BN - (N - 2 * M₀) / e ≤ (2 * M₀ + e) / e :=
                    (Nat.le_div_iff_mul_le (by omega)).mpr h3
                  have h5 : (2 * M₀ + e) / e = 2 * M₀ / e + 1 := Nat.add_div_right (2 * M₀) (by omega)
                  omega
                have hR : ((2 * M₀ / e : ℕ) : ℝ) ≤ 2 * (M₀ : ℝ) / (e : ℝ) := by
                  rw [le_div_iff₀ (by exact_mod_cast he1 : (0 : ℝ) < (e : ℝ))]
                  exact_mod_cast Nat.div_mul_le_self (2 * M₀) e
                have hcast : (((Finset.Icc A BN).filter (fun n => N - e * n < 2 * M₀)).card : ℝ) ≤
                    ((2 * M₀ / e + 1 : ℕ) : ℝ) := by exact_mod_cast hcard.trans hcard_le
                push_cast at hcast; linarith
        have hpc := hPC A BN hA3 hAB
        have hBN_le : (BN : ℝ) ≤ 2 * (X : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast he1 : (0 : ℝ) < (e : ℝ))]
          have : BN * e ≤ 2 * X := le_trans (Nat.div_mul_le_self (N - 1) e) (by omega)
          exact_mod_cast this
        have hBN_2X : (BN : ℝ) ≤ 2 * (X : ℝ) := by
          have : BN ≤ 2 * X := le_trans (Nat.div_le_self (N - 1) e) (by omega)
          exact_mod_cast this
        have hpc2 : |(((Finset.Icc A BN).filter Nat.Prime).card : ℝ) - ∑ n ∈ Finset.Icc A BN, 1 / Real.log (n : ℝ)| ≤
            C_4 * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 := by
          refine hpc.trans ?_
          have hsq : Real.sqrt (BN : ℝ) ≤ Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := Real.sqrt_le_sqrt hBN_le
          have hlog : Real.log (2 * (BN : ℝ) + 2) ≤ Real.log (4 * (X : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (2 * (BN : ℝ) + 2) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) BN])
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC4.le) (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
        have htri := abs_sub_le
          (∑ n ∈ Finset.Icc A BN, phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ))
          (∑ n ∈ Finset.Icc A BN, 1 / Real.log (n : ℝ))
          (((Finset.Icc A BN).filter Nat.Prime).card : ℝ)
        rw [abs_sub_comm (∑ n ∈ Finset.Icc A BN, 1 / Real.log (n : ℝ))] at htri
        linarith
    -- Sum hpt_e over e ∈ E_set
    have hsum_inv_e : ∑ e ∈ E_set X Y_sm j sqfree, (1 / (e : ℝ)) ≤ 1 + Real.log (2 * (X : ℝ)) := by
      have hsub : E_set X Y_sm j sqfree ⊆ Finset.Icc 1 (2 * X) := by
        intro e he; have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
        have he2X : e ≤ 2 * X := by
          have h1' : (e : ℝ) ≤ 2 * (X : ℝ) / Y_sm := (Nat.le_floor_iff (by positivity)).mp heI.2
          have h2' : 2 * (X : ℝ) / Y_sm ≤ 2 * (X : ℝ) := div_le_self (by positivity) (by linarith)
          exact_mod_cast h1'.trans h2'
        exact Finset.mem_Icc.mpr ⟨heI.1, he2X⟩
      calc _ ≤ ∑ e ∈ Finset.Icc 1 (2 * X), (1 / (e : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log ((2 * X : ℕ) : ℝ) := sum_inv_Icc_le_one_add_log (2 * X) (by omega)
        _ = 1 + Real.log (2 * (X : ℝ)) := by push_cast; ring
    have hsum_1 : ((E_set X Y_sm j sqfree).card : ℝ) ≤ 2 * (X : ℝ) / Real.sqrt Y_sm := by
      have h1 : ((E_set X Y_sm j sqfree).card : ℝ) ≤ 2 * (X : ℝ) / Y_sm := by
        have hc : (E_set X Y_sm j sqfree).card ≤ ⌊2 * (X : ℝ) / Y_sm⌋₊ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
      have hsq_le : Real.sqrt Y_sm ≤ Y_sm := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hsq_le)
    have hsum_e : ∑ e ∈ E_set X Y_sm j sqfree, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) ≤ 4 * (X : ℝ) / Real.sqrt Y_sm := by
      calc _ ≤ ∑ e ∈ Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * (X : ℝ)) * ∑ e ∈ Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊, 1 / Real.sqrt (e : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
            rw [Real.sqrt_div (by positivity), mul_one_div]
        _ ≤ Real.sqrt (2 * (X : ℝ)) * (2 * Real.sqrt (2 * (X : ℝ) / Y_sm)) :=
            mul_le_mul_of_nonneg_left ((sum_inv_sqrt_le _).trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))) (by norm_num))) (Real.sqrt_nonneg _)
        _ = 4 * (X : ℝ) / Real.sqrt Y_sm := by
            rw [Real.sqrt_div (by positivity)]
            have hsq : Real.sqrt (2 * (X : ℝ)) * Real.sqrt (2 * (X : ℝ)) = 2 * (X : ℝ) :=
              Real.mul_self_sqrt (by positivity)
            have hrew : Real.sqrt (2 * (X : ℝ)) * (2 * (Real.sqrt (2 * (X : ℝ)) / Real.sqrt Y_sm)) =
                2 * (Real.sqrt (2 * (X : ℝ)) * Real.sqrt (2 * (X : ℝ))) / Real.sqrt Y_sm := by ring
            rw [hrew, hsq]; ring
    have hlog_ge1 : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ) + 2)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (4 * (X : ℝ) + 2) := by
        have : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        have he : Real.exp 1 ≤ 4 * (X : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
      nlinarith
    calc ‖_‖ ≤ ∑ e ∈ E_set X Y_sm j sqfree,
          (Sstar N * rfun N e) *
            ‖(∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
                ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ)) -
              (((Q_set X Y_sm e).filter (fun q => e * q < N)).card : ℂ)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Sstar_pos N).le (by unfold rfun; split_ifs <;> [exact le_trans zero_le_one (rho_ge_one _); exact le_rfl]))]
      _ ≤ ∑ e ∈ E_set X Y_sm j sqfree,
          (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4) *
            ((2 * (M₀ : ℝ) / (e : ℝ) + 1) +
              C_4 * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (X : ℝ) + 2)) ^ 2) :=
          Finset.sum_le_sum fun e he => mul_le_mul (hSstar_ub e he) (hpt_e e he) (norm_nonneg _) (by positivity)
      _ = (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4) *
          (2 * (M₀ : ℝ) * (∑ e ∈ E_set X Y_sm j sqfree, (1 / (e : ℝ))) +
           ((E_set X Y_sm j sqfree).card : ℝ) +
           C_4 * (Real.log (4 * (X : ℝ) + 2)) ^ 2 * ∑ e ∈ E_set X Y_sm j sqfree, Real.sqrt (2 * (X : ℝ) / (e : ℝ))) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [add_assoc, Finset.sum_add_distrib]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hA : ∑ e ∈ E_set X Y_sm j sqfree, (2 * (M₀ : ℝ) / (e : ℝ)) =
              2 * (M₀ : ℝ) * ∑ e ∈ E_set X Y_sm j sqfree, (1 / (e : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          have hB : ∑ e ∈ E_set X Y_sm j sqfree, C_4 * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 =
              C_4 * (Real.log (4 * (X : ℝ) + 2)) ^ 2 * ∑ e ∈ E_set X Y_sm j sqfree, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          rw [hA, hB]
      _ ≤ 1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
          (2 * (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
            (4 * C_4 + 4) * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 2 * (M₀ : ℝ) * ∑ e ∈ E_set X Y_sm j sqfree, (1 / (e : ℝ)) ≤
              2 * (M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_inv_e (by positivity)
          have h2 : ((E_set X Y_sm j sqfree).card : ℝ) ≤
              4 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 := by
            have h2a : 2 * (X : ℝ) / Real.sqrt Y_sm ≤ 4 * ((X : ℝ) / Real.sqrt Y_sm) := by
              have hnn : 0 ≤ (X : ℝ) / Real.sqrt Y_sm := by positivity
              linarith [show 2 * (X : ℝ) / Real.sqrt Y_sm = 2 * ((X : ℝ) / Real.sqrt Y_sm) by ring]
            exact hsum_1.trans (h2a.trans (le_mul_of_one_le_right (by positivity) hlog_ge1))
          have h3 : C_4 * (Real.log (4 * (X : ℝ) + 2)) ^ 2 * ∑ e ∈ E_set X Y_sm j sqfree, Real.sqrt (2 * (X : ℝ) / (e : ℝ)) ≤
              4 * C_4 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 := by
            have h' := mul_le_mul_of_nonneg_left hsum_e (by positivity : 0 ≤ C_4 * (Real.log (4 * (X : ℝ) + 2)) ^ 2)
            exact h'.trans (le_of_eq (by ring))
          linarith
  -- Bound ‖I5 - I6‖ via bijection (e, q) ↔ m ∈ M_good, m < N and rfun_mul_prime_of_gt
  have hE56 : ‖I5 - I6‖ ≤
      1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
        (2 * ((X : ℝ) / (Y_sm - 2)) + 2 * (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) := by
    -- Biject I6 = Sstar N * ∑_{m ∈ M_good, m < N} rfun N m to ∑_{e ∈ E_set} ∑_{q ∈ Q_set, e*q < N} Sstar N * rfun N (e * q)
    let P_N : Finset (Σ _ : ℕ, ℕ) :=
      (E_set X Y_sm j sqfree).sigma (fun e => (Q_set X Y_sm e).filter (fun q => e * q < N))
    have hI5_eq : I5 = (((∑ p ∈ P_N, Sstar N * rfun N p.1 : ℝ) : ℂ)) := by
      dsimp [I5, P_N]
      rw [Finset.sum_sigma, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]
    have hI6_eq : I6 = (((∑ p ∈ P_N, Sstar N * rfun N (p.1 * p.2) : ℝ) : ℂ)) := by
      dsimp [I6, P_N]
      rw [Finset.mul_sum]; congr 1
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_filter] at hp
        have he := Finset.mem_filter.mp hp.1
        have hq := Finset.mem_filter.mp hp.2.1
        have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp he.1).1
        have hq_le : p.2 ≤ 2 * X / p.1 := (Finset.mem_Icc.mp hq.1).2
        have hprod_le : p.1 * p.2 ≤ 2 * X := (Nat.mul_le_mul_left p.1 hq_le).trans (Nat.mul_div_le (2 * X) p.1)
        have hmax_lt : maxPrimeFactor p.1 < p.2 := by exact_mod_cast hq.2.2.1
        have hmax_eq : maxPrimeFactor (p.1 * p.2) = p.2 := maxPrimeFactor_mul_eq_right he1 hq.2.1 hmax_lt
        have hndvd : ¬ (p.2 ∣ p.1) := not_dvd_of_maxPrimeFactor_lt he1 hq.2.1 hmax_lt
        have hnsq : ¬ (p.2 ^ 2 ∣ p.1 * p.2) := by
          intro hd; rw [sq] at hd
          exact hndvd ((mul_dvd_mul_iff_right hq.2.1.ne_zero).mp (by simpa [mul_comm] using hd))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hq.2.1.pos], hprod_le⟩,
          by rw [cardFactors_mul_prime he1 hq.2.1, he.2.1]; omega,
          fun hsf => (squarefree_mul_prime_iff he1 hq.2.1 hmax_lt).mpr (he.2.2 hsf),
          by rw [hmax_eq]; exact hq.2.2.2, by rw [hmax_eq]; exact hnsq⟩, hp.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
        have he1 := Finset.mem_filter.mp hp₁.1; have hq1 := Finset.mem_filter.mp hp₁.2.1
        have he2 := Finset.mem_filter.mp hp₂.1; have hq2 := Finset.mem_filter.mp hp₂.2.1
        have hlt1 : maxPrimeFactor p₁.1 < p₁.2 := by exact_mod_cast hq1.2.2.1
        have hlt2 : maxPrimeFactor p₂.1 < p₂.2 := by exact_mod_cast hq2.2.2.1
        have hpair := eq_of_mul_maxPrimeFactor (Finset.mem_Icc.mp he1.1).1 (Finset.mem_Icc.mp he2.1).1
          hq1.2.1 hq2.2.1 hlt1 hlt2 heq
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpair ⊢; exact hpair
      · intro m hm
        rw [Finset.mem_filter, M_good, Finset.mem_filter, Finset.mem_Icc] at hm
        rcases hm with ⟨⟨⟨hm1, hm2X⟩, hΩ, hsf, hYlt, hnsq⟩, hmN⟩
        have hm2 : 2 ≤ m := by
          by_contra hlt; push Not at hlt; have : m = 1 := by omega
          subst this; simp [maxPrimeFactor] at hYlt; linarith
        let q := maxPrimeFactor m
        have hq : q.Prime := maxPrimeFactor_prime hm2
        have hqdvd : q ∣ m := maxPrimeFactor_dvd hm2
        let e := m / q
        have heq_mul : e * q = m := Nat.div_mul_cancel hqdvd
        have he1 : 1 ≤ e := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq.pos
        have hndvd : ¬ (q ∣ e) := fun hd => hnsq (show q ^ 2 ∣ m by rw [sq, ← heq_mul]; exact mul_dvd_mul_right hd q)
        have hmax_lt : maxPrimeFactor e < q := by
          by_cases he2 : 2 ≤ e
          · have hpm_mem : maxPrimeFactor e ∈ m.primeFactors := by
              rw [← heq_mul, Nat.primeFactors_mul (by omega) hq.ne_zero]
              exact Finset.mem_union_left _ (maxPrimeFactor_mem he2)
            have hle := le_maxPrimeFactor hpm_mem
            have hne : maxPrimeFactor e ≠ q := fun heq => hndvd (heq ▸ maxPrimeFactor_dvd he2)
            omega
          · have : e = 1 := by omega
            rw [this]; simp [maxPrimeFactor]; exact hq.pos
        have he_le : e ≤ ⌊2 * (X : ℝ) / Y_sm⌋₊ := by
          refine Nat.le_floor ?_; rw [le_div_iff₀ (by linarith)]
          have h1 : (e : ℝ) * Y_sm ≤ (e : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hYlt.le (Nat.cast_nonneg e)
          have h2 : (e : ℝ) * (q : ℝ) = (m : ℝ) := by exact_mod_cast heq_mul
          have h3 : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hm2X
          linarith
        have hΩe : ArithmeticFunction.cardFactors e = j - 1 := by
          have := cardFactors_mul_prime he1 hq; rw [heq_mul, hΩ] at this; omega
        have hsfe : sqfree = true → Squarefree e := fun hs =>
          (squarefree_mul_prime_iff he1 hq hmax_lt).mp (heq_mul.symm ▸ hsf hs)
        have hq_le : q ≤ 2 * X / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        refine ⟨⟨e, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le⟩, hΩe, hsfe⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hq_le⟩, hq,
            by exact_mod_cast hmax_lt, hYlt⟩, by rwa [heq_mul]⟩⟩, heq_mul⟩
      · intro _ _; rfl
    rw [hI5_eq, hI6_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ P_N, (Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2))|
        ≤ ∑ p ∈ P_N, |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ P_N.filter (fun p => p.2 ∣ N), |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| +
          ∑ p ∈ P_N.filter (fun p => ¬ (p.2 ∣ N)), |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| :=
          (Finset.sum_filter_add_sum_filter_not P_N (fun p => p.2 ∣ N) _).symm
      _ ≤ 1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (2 * (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) +
          1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (2 * ((X : ℝ) / (Y_sm - 2))) := by
          have hpart1 : ∑ p ∈ P_N.filter (fun p => p.2 ∣ N), |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| ≤
              1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (2 * (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) := by
            have hpt1 : ∀ p ∈ P_N.filter (fun p => p.2 ∣ N),
                |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| ≤
                  1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 := by
              intro p hp
              rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter] at hp
              have hqp : p.2.Prime := (Finset.mem_filter.mp hp.1.2.1).2.1
              have hnotcop : ¬ Nat.Coprime (p.1 * p.2) N := by
                intro hc
                have h1 : p.2 ∣ Nat.gcd (p.1 * p.2) N := Nat.dvd_gcd (dvd_mul_left p.2 p.1) hp.2
                rw [hc.gcd_eq_one] at h1; exact hqp.not_dvd_one h1
              have hr0 : rfun N (p.1 * p.2) = 0 := by
                unfold rfun; exact ite_eq_right_iff.mpr fun h => (hnotcop h.1).elim
              rw [hr0, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (Sstar_pos N).le
                (by unfold rfun; split_ifs <;> [exact le_trans zero_le_one (rho_ge_one _); exact le_rfl]))]
              exact hSstar_ub p.1 hp.1.1
            have hcard1 : ((P_N.filter (fun p => p.2 ∣ N)).card : ℝ) ≤
                2 * (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm) := by
              have hsub : P_N.filter (fun p => p.2 ∣ N) ⊆
                  (Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊).sigma (fun _ => N.primeFactors) := by
                intro p hp; rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter] at hp
                rw [Finset.mem_sigma]
                exact ⟨(Finset.mem_filter.mp hp.1.1).1,
                  Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp.1.2.1).2.1, hp.2, by omega⟩⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_sigma, Finset.sum_const, Nat.card_Icc] at hc
              have hcast : ((P_N.filter (fun p => p.2 ∣ N)).card : ℝ) ≤
                  (⌊2 * (X : ℝ) / Y_sm⌋₊ : ℝ) * (N.primeFactors.card : ℝ) := by
                simp only [smul_eq_mul, Nat.add_sub_cancel] at hc
                exact_mod_cast hc
              have hfl : (⌊2 * (X : ℝ) / Y_sm⌋₊ : ℝ) ≤ 2 * (X : ℝ) / Y_sm := Nat.floor_le (by positivity)
              calc ((P_N.filter (fun p => p.2 ∣ N)).card : ℝ)
                  ≤ (2 * (X : ℝ) / Y_sm) * (N.primeFactors.card : ℝ) :=
                    hcast.trans (mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _))
                _ = 2 * (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm) := by ring
            calc _ ≤ ∑ _p ∈ P_N.filter (fun p => p.2 ∣ N), (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4) :=
                  Finset.sum_le_sum hpt1
              _ = ((P_N.filter (fun p => p.2 ∣ N)).card : ℝ) * (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := by
                  have h1 := mul_le_mul_of_nonneg_right hcard1 (by positivity : 0 ≤ 1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4)
                  linarith
          have hpart2 : ∑ p ∈ P_N.filter (fun p => ¬ (p.2 ∣ N)), |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| ≤
              1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (2 * ((X : ℝ) / (Y_sm - 2))) := by
            have hpt2 : ∀ p ∈ P_N.filter (fun p => ¬ (p.2 ∣ N)),
                |Sstar N * rfun N p.1 - Sstar N * rfun N (p.1 * p.2)| ≤
                  1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 / (Y_sm - 2) := by
              intro p hp
              rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter] at hp
              have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1.1).1).1
              have hq := Finset.mem_filter.mp hp.1.2.1
              have hqY : Y_sm < (p.2 : ℝ) := hq.2.2.2
              have hq2 : 2 < p.2 := by
                have : (2 : ℝ) < (p.2 : ℝ) := by linarith
                exact_mod_cast this
              have hmax_lt : maxPrimeFactor p.1 < p.2 := by exact_mod_cast hq.2.2.1
              rw [rfun_mul_prime_of_gt he1 hq.2.1 hq2 hmax_lt hp.2]
              rw [show Sstar N * rfun N p.1 - Sstar N * (rfun N p.1 * (1 + 1 / ((p.2 : ℝ) - 2))) =
                  -((Sstar N * rfun N p.1) / ((p.2 : ℝ) - 2)) by ring, abs_neg,
                  abs_of_nonneg (div_nonneg (mul_nonneg (Sstar_pos N).le
                    (by unfold rfun; split_ifs <;> [exact le_trans zero_le_one (rho_ge_one _); exact le_rfl])) (by linarith))]
              exact div_le_div₀ (by positivity) (hSstar_ub p.1 hp.1.1) (by linarith) (by linarith)
            have hcard2 : ((P_N.filter (fun p => ¬ (p.2 ∣ N))).card : ℝ) ≤ 2 * (X : ℝ) := by
              have hcard_PN : P_N.card ≤ 2 * X := by
                have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1 * p.2) ↑P_N := by
                  intro p₁ hp₁ p₂ hp₂ heq
                  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
                  have he1 := Finset.mem_filter.mp hp₁.1; have hq1 := Finset.mem_filter.mp hp₁.2.1
                  have he2 := Finset.mem_filter.mp hp₂.1; have hq2 := Finset.mem_filter.mp hp₂.2.1
                  have hlt1 : maxPrimeFactor p₁.1 < p₁.2 := by exact_mod_cast hq1.2.2.1
                  have hlt2 : maxPrimeFactor p₂.1 < p₂.2 := by exact_mod_cast hq2.2.2.1
                  have hpair := eq_of_mul_maxPrimeFactor (Finset.mem_Icc.mp he1.1).1 (Finset.mem_Icc.mp he2.1).1
                    hq1.2.1 hq2.2.1 hlt1 hlt2 heq
                  cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpair ⊢; exact hpair
                have hsub : P_N.image (fun p => p.1 * p.2) ⊆ Finset.Icc 1 (2 * X) := by
                  intro m hm; rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
                  rw [Finset.mem_sigma, Finset.mem_filter] at hp
                  have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1
                  have hq1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2.1).1).1
                  exact Finset.mem_Icc.mpr ⟨by nlinarith, by omega⟩
                calc P_N.card = (P_N.image (fun p => p.1 * p.2)).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.Icc 1 (2 * X)).card := Finset.card_le_card hsub
                  _ = 2 * X := by rw [Nat.card_Icc]; omega
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard_PN
            calc _ ≤ ∑ _p ∈ P_N.filter (fun p => ¬ (p.2 ∣ N)),
                  (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 / (Y_sm - 2)) := Finset.sum_le_sum hpt2
              _ = ((P_N.filter (fun p => ¬ (p.2 ∣ N))).card : ℝ) *
                  (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 / (Y_sm - 2)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * (X : ℝ)) * (1800 * (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 / (Y_sm - 2)) :=
                  mul_le_mul_of_nonneg_right hcard2 (div_nonneg (by positivity) (by linarith))
              _ = _ := by ring
          exact add_le_add hpart1 hpart2
      _ = _ := by ring
  -- Combine all 5 triangle inequalities
  rw [hM1_eq]
  have htri : ‖I0 - I6‖ ≤ ‖I0 - I1‖ + ‖I1 - I2‖ + ‖I2 - I3‖ + ‖I3 - I4‖ + ‖I4 - I5‖ + ‖I5 - I6‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub I0 I1 I6
    have h2 := norm_sub_le_norm_sub_add_norm_sub I1 I2 I6
    have h3 := norm_sub_le_norm_sub_add_norm_sub I2 I3 I6
    have h4 := norm_sub_le_norm_sub_add_norm_sub I3 I4 I6
    have h5 := norm_sub_le_norm_sub_add_norm_sub I4 I5 I6
    linarith
  -- Every coefficient is bounded by 10000 * (C_2 + C_3 + C_4 + Real.exp 250 + 10)
  have hA1_nn : 0 ≤ ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 := by positivity
  have hA2_nn : 0 ≤ Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 := by positivity
  have hA3_nn : 0 ≤ ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by positivity
  have hA4_nn : 0 ≤ (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
      Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) := by
    have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ) / Y_sm + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2 * (X : ℝ) / Y_sm by positivity])
    positivity
  have hA5a_nn : 0 ≤ (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ)))) := by
    have : 0 ≤ 1 + Real.log (2 * (X : ℝ)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show 1 ≤ 2 * X by omega)); linarith
    positivity
  have hA5b_nn : 0 ≤ (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2) := by positivity
  have hA5c_nn : 0 ≤ (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((X : ℝ) / (Y_sm - 2)) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg X) (by linarith))
  have hA5d_nn : 0 ≤ (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm)) := by positivity
  have hE250_pos : 0 < Real.exp 250 := Real.exp_pos 250
  have hbound : 10 * C_2 * (((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2) +
      100 * C_3 * (Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2) +
      4 * (((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁) +
      2 * Real.exp 250 * ((X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
        Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2)))) +
      3600 * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))))) +
      1800 * (4 * C_4 + 4) * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2)) +
      3600 * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((X : ℝ) / (Y_sm - 2))) +
      3600 * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm))) ≤
    10000 * (C_2 + C_3 + C_4 + Real.exp 250 + 10) * (
      ((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2 +
      Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2 +
      ((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ +
      (X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
        Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) +
      (Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 *
        ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))) +
         ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2 +
         (X : ℝ) / (Y_sm - 2) +
         (N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm))) := by
    nlinarith [hC2, hC3, hC4, hE250_pos]
  dsimp only [I6] at htri
  have hE01' : ‖I0 - I1‖ ≤ 10 * C_2 * (((R_tent + 1 : ℕ) : ℝ) * Q₀ ^ 3 * Q₁ ^ 2 * Real.sqrt (X : ℝ) * (Real.log (8 * Q₀ * (X : ℝ) + 2)) ^ 2) :=
    hE01.trans (le_of_eq (by ring))
  have hE12' : ‖I1 - I2‖ ≤ 100 * C_3 * (Q₀ ^ 3 * Q₁ ^ 2 * ((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * Q₀ * (X : ℝ) + 2)) ^ 2) :=
    hE12.trans (le_of_eq (by ring))
  have hE23' : ‖I2 - I3‖ ≤ 4 * (((R_tent + 1 : ℕ) : ℝ) * Q₀ * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁) :=
    hE23.trans (le_of_eq (by ring))
  have hE34' : ‖I3 - I4‖ ≤ 2 * Real.exp 250 * ((X : ℝ) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (X : ℝ) / Y_sm + 2)) ^ 100 *
      Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2)))) :=
    hE34.trans (le_of_eq (by ring))
  have hE45' : ‖I4 - I5‖ ≤ 3600 * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((M₀ : ℝ) * (1 + Real.log (2 * (X : ℝ))))) +
      1800 * (4 * C_4 + 4) * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * (((X : ℝ) / Real.sqrt Y_sm) * (Real.log (4 * (X : ℝ) + 2)) ^ 2)) :=
    hE45.trans (le_of_eq (by ring))
  have hE56' : ‖I5 - I6‖ ≤ 3600 * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((X : ℝ) / (Y_sm - 2))) +
      3600 * ((Real.log (4 * (X : ℝ) ^ 2 + 2)) ^ 4 * ((N.primeFactors.card : ℝ) * ((X : ℝ) / Y_sm))) :=
    hE56.trans (le_of_eq (by ring))
  linarith

end
end KcOmegaVeryShortAsymptotic.MajorArcs
