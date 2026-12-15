import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.Monoid
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic1

namespace SphMS
/-!
# Short-interval Parseval, discrete Gallagher lemma, and Dirichlet approximation

Contains:
- `dirichlet_approx`: rational approximation `|θ - a/q| ≤ 1/(q Q)` with `1 ≤ q ≤ Q`, `Coprime a.natAbs q`.
- `integral_ee_int`: `∫ θ in (0:ℝ)..1, ee (n * θ) = if n = 0 then 1 else 0`.
- `finite_bessel_ineq`: `∑ N ∈ I, ‖∫ θ in 0..1, f θ * ee (-(N:ℝ) * θ)‖^2 ≤ ∫ θ in 0..1, ‖f θ‖^2`.
- `short_interval_parseval`: short-interval L² bound for `∑_{N ∈ Icc a (a+H)} ‖∫_{S} F G e(-N·)‖^2`.
- `discrete_gallagher`: `∫_{-1/(2L)}^{1/(2L)} ‖∑ a_n e(η n)‖^2 dη ≤ (π/(2L))^2 ∑_k ‖∑_{k < n ≤ k+L} a_n‖^2`.
- `geom_sum_ee_bound`: `‖∑_{n ∈ Ioc A B} ee (η * n)‖ ≤ 1 / (2 * |η|)` for `0 < |η| ≤ 1/2`.
-/

namespace KcOmegaVeryShortAsymptotic.ShortParseval

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic
open scoped BigOperators Classical

noncomputable section

/-! ### Dirichlet rational approximation -/

/-- Dirichlet's approximation theorem: for any `θ : ℝ` and `Q ≥ 1`, there exist `1 ≤ q ≤ Q`
and `a : ℤ` with `Nat.Coprime a.natAbs q` and `|θ - a / q| ≤ 1 / (q * Q)`. -/
theorem dirichlet_approx (θ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  let bin : ℕ → ℕ := fun k => Nat.floor ((Q : ℝ) * Int.fract ((k : ℝ) * θ))
  have hmaps : ∀ k ∈ Finset.range (Q + 1), bin k ∈ Finset.range Q := by
    intro k _
    rw [Finset.mem_range]
    have hfr := Int.fract_lt_one ((k : ℝ) * θ)
    have hfr0 := Int.fract_nonneg ((k : ℝ) * θ)
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hlt : (Q : ℝ) * Int.fract ((k : ℝ) * θ) < (Q : ℝ) := by nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hlt
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, hbin⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ hk₂ k₁ hk₁ hne.symm hbin.symm (by omega)
  have hk₂le : k₂ ≤ Q := by rw [Finset.mem_range] at hk₂; omega
  let q₀ : ℕ := k₂ - k₁
  have hq₀1 : 1 ≤ q₀ := by omega
  have hq₀Q : q₀ ≤ Q := by omega
  let a₀ : ℤ := Int.floor ((k₂ : ℝ) * θ) - Int.floor ((k₁ : ℝ) * θ)
  have hdiff_lt : |(q₀ : ℝ) * θ - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have h1 : (q₀ : ℝ) * θ - (a₀ : ℝ) =
        Int.fract ((k₂ : ℝ) * θ) - Int.fract ((k₁ : ℝ) * θ) := by
      dsimp [q₀, a₀]
      rw [Nat.cast_sub hlt.le, Int.cast_sub, Int.fract, Int.fract]
      ring
    rw [h1]
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hfl1 : (bin k₁ : ℝ) ≤ (Q : ℝ) * Int.fract ((k₁ : ℝ) * θ) :=
      Nat.floor_le (by positivity)
    have hfl1' : (Q : ℝ) * Int.fract ((k₁ : ℝ) * θ) < (bin k₁ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl2 : (bin k₂ : ℝ) ≤ (Q : ℝ) * Int.fract ((k₂ : ℝ) * θ) :=
      Nat.floor_le (by positivity)
    have hfl2' : (Q : ℝ) * Int.fract ((k₂ : ℝ) * θ) < (bin k₂ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hbin] at hfl1 hfl1'
    rw [abs_le]
    constructor
    · have : (Q : ℝ) * (Int.fract ((k₁ : ℝ) * θ) - Int.fract ((k₂ : ℝ) * θ)) ≤ 1 := by linarith
      have hdiv := (le_div_iff₀' hQpos).mpr this
      linarith
    · have : (Q : ℝ) * (Int.fract ((k₂ : ℝ) * θ) - Int.fract ((k₁ : ℝ) * θ)) ≤ 1 := by linarith
      exact (le_div_iff₀' hQpos).mpr this
  -- Reduce fraction a₀ / q₀ by g = gcd a₀.natAbs q₀
  let g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  let q : ℕ := q₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hgdvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hgdvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hgdvd_q
  have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hgdvd_a
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_q) hg_pos
  have hqQ : q ≤ Q := le_trans (Nat.div_le_self q₀ g) hq₀Q
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_abs : a.natAbs = a₀.natAbs / g := by
      have h1 : a.natAbs * g = a₀.natAbs := by
        have := congrArg Int.natAbs ha_mul
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_div_of_mul_eq_left hg_pos.ne' h1
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hratio : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hq₀R : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have ha₀R : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast ha_mul.symm
    rw [ha₀R, hq₀R, mul_div_mul_right _ _ hgR]
  refine ⟨q, a, hq1, hqQ, hcop, ?_⟩
  rw [hratio]
  have hq₀_pos : (0 : ℝ) < q₀ := by exact_mod_cast (show 0 < q₀ by omega)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : |θ - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * θ - (a₀ : ℝ)| / (q₀ : ℝ) := by
    rw [show θ - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * θ - (a₀ : ℝ)) / (q₀ : ℝ) by field_simp]
    rw [abs_div, abs_of_pos hq₀_pos]
  rw [h1]
  have hq_le_q₀ : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
  calc |(q₀ : ℝ) * θ - (a₀ : ℝ)| / (q₀ : ℝ)
      ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hdiff_lt hq₀_pos.le
    _ = 1 / ((q₀ : ℝ) * (Q : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (Q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hq_le_q₀ hQ_pos.le)

/-! ### Orthogonality of `ee` and finite Bessel inequality -/

lemma continuous_ee_mul (c : ℝ) : Continuous (fun x : ℝ => ee (c * x)) := by
  unfold ee
  fun_prop

lemma intervalIntegral_finset_sum_helper {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hcongr : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (by
          have hsum : ∀ t : Finset ι, (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
              IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
            intro t ht
            induction t using Finset.induction_on with
            | empty => simp [intervalIntegrable_const]
            | insert k t' hk iht =>
              have hc : (fun x => ∑ j ∈ insert k t', f j x) = fun x => f k x + ∑ j ∈ t', f j x := by
                ext x; exact Finset.sum_insert hk
              rw [hc]
              exact (ht k (Finset.mem_insert_self k t')).add (iht fun j hj => ht j (Finset.mem_insert_of_mem hj))
          exact hsum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma continuous_sum_helper {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    have h : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_conj_helper {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, starRingEnd ℂ (f x) = starRingEnd ℂ (∫ x in a..b, f x) := by
  exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf)

lemma integral_ee_int (n : ℤ) :
    ∫ θ in (0 : ℝ)..1, ee ((n : ℝ) * θ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [ee_zero]
  · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim)]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (ee ((n : ℝ) * x)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      field_simp [hc]
      unfold ee
      congr 1; dsimp [c]; push_cast; ring
    have hcont : Continuous (fun θ : ℝ => ee ((n : ℝ) * θ)) := continuous_ee_mul (n : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp c = 1 := by
      dsimp [c]
      have : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

lemma integral_ee_int_symm (n : ℤ) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ee ((n : ℝ) * θ) = if n = 0 then 1 else 0 := by
  have hper : Function.Periodic (fun θ : ℝ => ee ((n : ℝ) * θ)) 1 := by
    intro θ
    change ee ((n : ℝ) * (θ + 1)) = ee ((n : ℝ) * θ)
    rw [show (n : ℝ) * (θ + 1) = (n : ℝ) * θ + (n : ℝ) by ring, ee_add_int]
  have h := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
  have hnorm : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hnorm0 : (0 : ℝ) + 1 = 1 := by norm_num
  rw [hnorm, hnorm0] at h
  rw [h, integral_ee_int]

/-- Finite Parseval identity for trigonometric polynomials on `[-1/2, 1/2]`. -/
lemma parseval_trig_poly_symm {I : Finset ℤ} (c : ℤ → ℂ) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2 =
      ∑ n ∈ I, ‖c n‖ ^ 2 := by
  have hnorm_sq : ∀ θ : ℝ,
      ((‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ I, ∑ m ∈ I, c n * starRingEnd ℂ (c m) * ee (((n - m : ℤ) : ℝ) * θ) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]
    have hconj : starRingEnd ℂ (ee ((m : ℝ) * θ)) = ee (-((m : ℝ) * θ)) := by
      unfold ee
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [hconj]
    have hexp : ee ((n : ℝ) * θ) * ee (-((m : ℝ) * θ)) = ee (((n - m : ℤ) : ℝ) * θ) := by
      rw [← ee_add]
      congr 1; push_cast; ring
    calc c n * ee ((n : ℝ) * θ) * (starRingEnd ℂ (c m) * ee (-((m : ℝ) * θ)))
        = c n * starRingEnd ℂ (c m) * (ee ((n : ℝ) * θ) * ee (-((m : ℝ) * θ))) := by ring
      _ = c n * starRingEnd ℂ (c m) * ee (((n - m : ℤ) : ℝ) * θ) := by rw [hexp]
  have hC : ((∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ I, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
        ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ n ∈ I, ∑ m ∈ I, c n * starRingEnd ℂ (c m) * ee (((n - m : ℤ) : ℝ) * θ) :=
      intervalIntegral.integral_congr fun θ _ => hnorm_sq θ
    rw [hcongr]
    rw [intervalIntegral_finset_sum_helper]
    · simp_rw [intervalIntegral_finset_sum_helper _ _ (fun m _ =>
        ((continuous_ee_mul _).const_mul _).intervalIntegrable _ _)]
      simp_rw [intervalIntegral.integral_const_mul, integral_ee_int_symm]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hinner : ∑ m ∈ I, c n * starRingEnd ℂ (c m) * (if n - m = 0 then (1 : ℂ) else 0) =
          c n * starRingEnd ℂ (c n) := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn
          have : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
          simp [this]
        · intro hnot; exact (hnot hn).elim
      rw [hinner, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro n _
      exact Continuous.intervalIntegrable (continuous_sum_helper I _ fun m _ =>
        (continuous_ee_mul _).const_mul _) _ _
  exact Complex.ofReal_injective hC

/-- Finite Parseval identity on `[0, 1]`. -/
lemma parseval_trig_poly_unit {I : Finset ℤ} (c : ℤ → ℂ) :
    ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2 =
      ∑ n ∈ I, ‖c n‖ ^ 2 := by
  have hper : Function.Periodic (fun θ : ℝ => ‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2) 1 := by
    intro θ
    change ‖∑ n ∈ I, c n * ee ((n : ℝ) * (θ + 1))‖ ^ 2 = ‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖ ^ 2
    have hsum : (∑ n ∈ I, c n * ee ((n : ℝ) * (θ + 1))) = ∑ n ∈ I, c n * ee ((n : ℝ) * θ) :=
      Finset.sum_congr rfl fun n _ => by
        rw [show (n : ℝ) * (θ + 1) = (n : ℝ) * θ + (n : ℝ) by ring, ee_add_int]
    rw [hsum]
  have h := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num] at h
  rw [← h, parseval_trig_poly_symm]

/-- Finite Bessel inequality on `[0, 1]` for any bounded `AEStronglyMeasurable` `f : ℝ → ℂ`. -/
lemma finite_bessel_ineq {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {B : ℝ} (hf_bd : ∀ θ : ℝ, ‖f θ‖ ≤ B) (I : Finset ℤ) :
    ∑ n ∈ I, ‖∫ θ in (0 : ℝ)..1, f θ * ee (-((n : ℝ) * θ))‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 := by
  have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hf_bd 0)
  have hint_of_bd : ∀ {g : ℝ → ℂ} {M : ℝ},
      AEStronglyMeasurable g (volume.restrict (Set.Ioc (0 : ℝ) 1)) →
      (∀ θ : ℝ, ‖g θ‖ ≤ M) → IntervalIntegrable g volume 0 1 := by
    intro g M hgm hgbd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Integrable.mono' (g := fun _ : ℝ => max M 0) (integrableOn_const (by simp)) hgm ?_
    filter_upwards with θ using (hgbd θ).trans (le_max_left _ _)
  let c : ℤ → ℂ := fun n => ∫ θ in (0 : ℝ)..1, f θ * ee (-((n : ℝ) * θ))
  let P : ℝ → ℂ := fun θ => ∑ n ∈ I, c n * ee ((n : ℝ) * θ)
  have hPcont : Continuous P := continuous_sum_helper I _ fun n _ => (continuous_ee_mul _).const_mul _
  have hPbd : ∃ MP : ℝ, ∀ θ : ℝ, ‖P θ‖ ≤ MP := by
    refine ⟨∑ n ∈ I, ‖c n‖, fun θ => ?_⟩
    dsimp [P]
    calc ‖∑ n ∈ I, c n * ee ((n : ℝ) * θ)‖
        ≤ ∑ n ∈ I, ‖c n * ee ((n : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ I, ‖c n‖ := Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_ee, mul_one]
  obtain ⟨MP, hMP⟩ := hPbd
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖f θ - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun θ _ => sq_nonneg _)
  have hexp : ∀ θ : ℝ,
      ((‖f θ - P θ‖ ^ 2 : ℝ) : ℂ) =
        ((‖f θ‖ ^ 2 : ℝ) : ℂ) - f θ * starRingEnd ℂ (P θ) - starRingEnd ℂ (f θ) * P θ +
          ((‖P θ‖ ^ 2 : ℝ) : ℂ) := by
    intro θ
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  have hcross1 : ∫ θ in (0 : ℝ)..1, f θ * starRingEnd ℂ (P θ) = ∑ n ∈ I, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hrewrite : ∀ θ : ℝ, f θ * starRingEnd ℂ (P θ) =
        ∑ n ∈ I, starRingEnd ℂ (c n) * (f θ * ee (-((n : ℝ) * θ))) := by
      intro θ
      dsimp [P]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]
      have hconj : starRingEnd ℂ (ee ((n : ℝ) * θ)) = ee (-((n : ℝ) * θ)) := by
        unfold ee; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
      rw [hconj]; ring
    rw [intervalIntegral.integral_congr fun θ _ => hrewrite θ]
    rw [intervalIntegral_finset_sum_helper]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hmul : starRingEnd ℂ (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simpa [c] using hmul
    · intro n _
      refine hint_of_bd (M := ‖c n‖ * B) ?_ ?_
      · have hcont_ee : Continuous (fun θ : ℝ => ee (-((n : ℝ) * θ))) := by
          simpa [neg_mul] using continuous_ee_mul (-(n : ℝ))
        exact ((hf_meas.mul hcont_ee.aestronglyMeasurable).const_mul _)
      · intro θ
        rw [norm_mul, norm_mul, Complex.norm_conj, norm_ee, mul_one]
        exact mul_le_mul_of_nonneg_left (hf_bd θ) (norm_nonneg _)
  have hc1_int : IntervalIntegrable (fun θ => f θ * starRingEnd ℂ (P θ)) volume 0 1 := by
    refine hint_of_bd (M := B * max MP 0) ?_ ?_
    · exact hf_meas.mul (Complex.continuous_conj.comp hPcont).aestronglyMeasurable
    · intro θ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hf_bd θ) ((hMP θ).trans (le_max_left _ _)) (norm_nonneg _) hBnn
  have hcross2 : ∫ θ in (0 : ℝ)..1, starRingEnd ℂ (f θ) * P θ = ∑ n ∈ I, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hconj_eq : ∫ θ in (0 : ℝ)..1, starRingEnd ℂ (f θ) * P θ =
        starRingEnd ℂ (∫ θ in (0 : ℝ)..1, f θ * starRingEnd ℂ (P θ)) := by
      rw [← intervalIntegral_conj_helper hc1_int]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp
    rw [hconj_eq, hcross1, map_sum]
    refine Finset.sum_congr rfl fun n _ => Complex.conj_ofReal _
  have hP2 : ∫ θ in (0 : ℝ)..1, ((‖P θ‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, parseval_trig_poly_unit, Complex.ofReal_sum]
  have hf_int : IntervalIntegrable (fun θ => ((‖f θ‖ ^ 2 : ℝ) : ℂ)) volume 0 1 := by
    refine hint_of_bd (M := B ^ 2) ?_ ?_
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hf_meas.norm.pow 2)
    · intro θ; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf_bd θ) 2
  have hP_int : IntervalIntegrable (fun θ => ((‖P θ‖ ^ 2 : ℝ) : ℂ)) volume 0 1 :=
    (Complex.continuous_ofReal.comp (hPcont.norm.pow 2)).intervalIntegrable 0 1
  have hc2_int : IntervalIntegrable (fun θ => starRingEnd ℂ (f θ) * P θ) volume 0 1 := by
    refine hint_of_bd (M := B * max MP 0) ?_ ?_
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hf_meas).mul hPcont.aestronglyMeasurable
    · intro θ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hf_bd θ) ((hMP θ).trans (le_max_left _ _)) (norm_nonneg _) hBnn
  have hC : ((∫ θ in (0 : ℝ)..1, ‖f θ - P θ‖ ^ 2 : ℝ) : ℂ) =
      ((∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 : ℝ) : ℂ) - ((∑ n ∈ I, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr fun θ _ => hexp θ]
    rw [intervalIntegral.integral_add ((hf_int.sub hc1_int).sub hc2_int) hP_int]
    rw [intervalIntegral.integral_sub (hf_int.sub hc1_int) hc2_int]
    rw [intervalIntegral.integral_sub hf_int hc1_int]
    rw [intervalIntegral.integral_ofReal, hcross1, hcross2, hP2, Complex.ofReal_sum]
    ring
  have hR : ∫ θ in (0 : ℝ)..1, ‖f θ - P θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2) - ∑ n ∈ I, ‖c n‖ ^ 2 := by
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sub] using hC)
  linarith

/-! ### Jordan's inequality and discrete Gallagher lemma -/

/-- Jordan's inequality: for `|t| ≤ π / 2`, `(2 / π) * |t| ≤ |Real.sin t|`. -/
lemma jordan_sin_ge {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    (2 / Real.pi) * |t| ≤ |Real.sin t| := by
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    exact (Real.mul_le_sin ht0 ht).trans (le_abs_self _)
  · rw [abs_of_nonpos ht0] at ht ⊢
    have h := Real.mul_le_sin (by linarith) ht
    rw [Real.sin_neg] at h
    calc (2 / Real.pi) * -t ≤ -Real.sin t := h
      _ ≤ |Real.sin t| := neg_le_abs _

/-- Lower bound on the geometric sum `‖∑_{j < L} ee (-η * j)‖ ≥ (2 / π) * L` for `|η| ≤ 1 / (2 * L)`. -/
lemma norm_geom_sum_ee_ge {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : |η| ≤ 1 / (2 * (L : ℝ))) :
    (2 / Real.pi) * (L : ℝ) ≤ ‖∑ j ∈ Finset.range L, ee (-η * (j : ℝ))‖ := by
  by_cases hη0 : η = 0
  · subst hη0
    simp only [neg_zero, zero_mul, ee_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Complex.norm_natCast]
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h1 : (2 / Real.pi) ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
    have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  · have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hη_lt1 : |η| < 1 := by
      have : 1 / (2 * (L : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hne1 : ee (-η) ≠ 1 := by
      intro h1
      unfold ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hreq : ((-η : ℝ) : ℂ) = (k : ℂ) := by
        have h' : (2 * (Real.pi : ℂ) * Complex.I) * ((-η : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
          calc _ = 2 * (Real.pi : ℂ) * Complex.I * ((-η : ℝ) : ℂ) := by ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = _ := by ring
        exact mul_left_cancel₀ h2pi h'
      have hreal : -η = (k : ℝ) := by exact_mod_cast hreq
      have hk0 : k = 0 := by
        have habs : |(k : ℝ)| < 1 := by rw [← hreal, abs_neg]; exact hη_lt1
        have hnatR : (k.natAbs : ℝ) < 1 := by
          have : (k.natAbs : ℝ) = |(k : ℝ)| := by simp [Int.cast_abs]
          linarith
        have hnat : k.natAbs < 1 := by exact_mod_cast hnatR
        exact Int.natAbs_eq_zero.mp (by omega)
      subst hk0; simp at hreal; exact hη0 hreal
    have hsum : ∑ j ∈ Finset.range L, ee (-η * (j : ℝ)) = (ee (-η * (L : ℝ)) - 1) / (ee (-η) - 1) := by
      have hpow : ∀ j : ℕ, ee (-η * (j : ℝ)) = (ee (-η)) ^ j := by
        intro j
        induction j with
        | zero => simp [ee_zero]
        | succ k ih =>
          rw [pow_succ, ← ih, ← ee_add]
          congr 1; push_cast; ring
      simp_rw [hpow]
      rw [geom_sum_eq hne1, ← hpow L]
    have hnorm_sub1 : ∀ x : ℝ, ‖ee x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
      intro x
      have hfac : ee x - 1 = ee (x / 2) * (ee (x / 2) - ee (-(x / 2))) := by
        rw [mul_sub, ← ee_add, ← ee_add]
        have h1 : x / 2 + x / 2 = x := by ring
        have h2 : x / 2 + -(x / 2) = 0 := by ring
        rw [h1, h2, ee_zero]
      have hsin : ee (x / 2) - ee (-(x / 2)) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
        unfold ee
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((x / 2 : ℝ) : ℂ) = (Real.pi * x : ℂ) * Complex.I := by
          push_cast; ring
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(x / 2) : ℝ) : ℂ) = -((Real.pi * x : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, h2]
        field_simp [Complex.I_ne_zero]
        rw [Complex.I_sq]; push_cast; ring_nf
      rw [hfac, norm_mul, norm_ee, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hsum, norm_div, hnorm_sub1, hnorm_sub1]
    have hnum_ge : 2 * (2 * (L : ℝ) * |η|) ≤ 2 * |Real.sin (Real.pi * (-η * (L : ℝ)))| := by
      have harg : |Real.pi * (-η * (L : ℝ))| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_neg, abs_of_pos hLpos]
        have : |η| * (L : ℝ) ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right hη hLpos.le
          have hcancel : 1 / (2 * (L : ℝ)) * (L : ℝ) = 1 / 2 := by field_simp
          linarith
        nlinarith [Real.pi_pos]
      have hj := jordan_sin_ge harg
      rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_neg, abs_of_pos hLpos] at hj
      have hsimp : (2 / Real.pi) * (Real.pi * (|η| * (L : ℝ))) = 2 * (L : ℝ) * |η| := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp] at hj
      linarith
    have hden_le : 2 * |Real.sin (Real.pi * -η)| ≤ 2 * (Real.pi * |η|) := by
      have h1 := Real.abs_sin_le_abs (x := Real.pi * -η)
      rw [abs_mul, abs_of_pos Real.pi_pos, abs_neg] at h1
      linarith
    have hden_pos : 0 < 2 * |Real.sin (Real.pi * -η)| := by
      rw [← hnorm_sub1]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    calc (2 / Real.pi) * (L : ℝ)
        = (2 * (2 * (L : ℝ) * |η|)) / (2 * (Real.pi * |η|)) := by
          have hηa : |η| ≠ 0 := abs_ne_zero.mpr hη0
          field_simp [Real.pi_ne_zero, hηa]
      _ ≤ (2 * |Real.sin (Real.pi * (-η * (L : ℝ)))|) / (2 * |Real.sin (Real.pi * -η)|) :=
          div_le_div₀ (by positivity) hnum_ge hden_pos hden_le

/-- Geometric series upper bound: for `0 < |η| ≤ 1/2`, `‖∑_{n ∈ Ioc A B} ee (η * n)‖ ≤ 1 / (2 * |η|)`. -/
lemma norm_sum_Ioc_ee_le (A B : ℕ) {η : ℝ} (hη0 : 0 < |η|) (hη1 : |η| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ioc A B, ee (η * (n : ℝ))‖ ≤ 1 / (2 * |η|) := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  · push Not at hAB
    let L := B - A
    have hshift : ∑ n ∈ Finset.Ioc A B, ee (η * (n : ℝ)) =
        ee (η * ((A + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range L, ee (η * (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - (A + 1)) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
      · intro n₁ h₁ n₂ h₂ heq; rw [Finset.mem_Ioc] at h₁ h₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨A + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        rw [← ee_add]
        congr 1
        have : ((A + 1 : ℕ) : ℝ) + ((n - (A + 1) : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (show A + 1 + (n - (A + 1)) = n by omega)
        rw [← mul_add, this]
    rw [hshift, norm_mul, norm_ee, one_mul]
    have hne1 : ee η ≠ 1 := by
      intro h1
      unfold ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hreq : (η : ℂ) = (k : ℂ) := by
        have h' : (2 * (Real.pi : ℂ) * Complex.I) * (η : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
          calc _ = 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) := by ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = _ := by ring
        exact mul_left_cancel₀ h2pi h'
      have hreal : η = (k : ℝ) := by exact_mod_cast hreq
      have hk0 : k = 0 := by
        have habs : |(k : ℝ)| < 1 := by rw [← hreal]; linarith
        have hnatR : (k.natAbs : ℝ) < 1 := by
          have : (k.natAbs : ℝ) = |(k : ℝ)| := by simp [Int.cast_abs]
          linarith
        have hnat : k.natAbs < 1 := by exact_mod_cast hnatR
        exact Int.natAbs_eq_zero.mp (by omega)
      subst hk0; simp at hreal; rw [hreal, abs_zero] at hη0; exact lt_irrefl 0 hη0
    have hpow : ∀ j : ℕ, ee (η * (j : ℝ)) = (ee η) ^ j := by
      intro j
      induction j with
      | zero => simp [ee_zero]
      | succ k ih => rw [pow_succ, ← ih, ← ee_add]; congr 1; push_cast; ring
    simp_rw [hpow]
    rw [geom_sum_eq hne1, ← hpow L, norm_div]
    have hnum : ‖ee (η * (L : ℝ)) - 1‖ ≤ 2 := by
      calc ‖ee (η * (L : ℝ)) - 1‖ ≤ ‖ee (η * (L : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_ee, norm_one]; norm_num
    have hnorm_sub1 : ‖ee η - 1‖ = 2 * |Real.sin (Real.pi * η)| := by
      have hfac : ee η - 1 = ee (η / 2) * (ee (η / 2) - ee (-(η / 2))) := by
        rw [mul_sub, ← ee_add, ← ee_add]
        have h1 : η / 2 + η / 2 = η := by ring
        have h2 : η / 2 + -(η / 2) = 0 := by ring
        rw [h1, h2, ee_zero]
      have hsin : ee (η / 2) - ee (-(η / 2)) = 2 * Complex.I * (Real.sin (Real.pi * η) : ℂ) := by
        unfold ee; rw [Complex.ofReal_sin, Complex.sin]
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((η / 2 : ℝ) : ℂ) = (Real.pi * η : ℂ) * Complex.I := by
          push_cast; ring
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(η / 2) : ℝ) : ℂ) = -((Real.pi * η : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, h2]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; push_cast; ring_nf
      rw [hfac, norm_mul, norm_ee, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hden_ge : 4 * |η| ≤ ‖ee η - 1‖ := by
      rw [hnorm_sub1]
      have harg : |Real.pi * η| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      have hj := jordan_sin_ge harg
      rw [abs_mul, abs_of_pos Real.pi_pos] at hj
      have hsimp : (2 / Real.pi) * (Real.pi * |η|) = 2 * |η| := by field_simp [Real.pi_ne_zero]
      rw [hsimp] at hj; linarith
    calc ‖ee (η * (L : ℝ)) - 1‖ / ‖ee η - 1‖
        ≤ 2 / (4 * |η|) := div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = 1 / (2 * |η|) := by ring

/-- Discrete Gallagher lemma: for any integer window `L ≥ 1` and `a : ℕ → ℂ` on `Icc 1 N`:
`∫_{-1/(2L)}^{1/(2L)} ‖∑_{n ∈ Icc 1 N} a n * ee (η * n)‖^2 dη ≤
  (π / (2 * L))^2 * ∑_{k ∈ Icc (-L : ℤ) N} ‖∑_{n ∈ Icc 1 N, k < n ∧ n ≤ k + L} a n‖^2`. -/
theorem discrete_gallagher (N L : ℕ) (hL : 1 ≤ L) (a : ℕ → ℂ) :
    ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))),
        ‖∑ n ∈ Finset.Icc 1 N, a n * ee (η * (n : ℝ))‖ ^ 2 ≤
      (Real.pi / (2 * (L : ℝ))) ^ 2 *
        ∑ k ∈ Finset.Icc (-(L : ℤ)) (N : ℤ),
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)), a n‖ ^ 2 := by
  let S : ℝ → ℂ := fun η => ∑ n ∈ Finset.Icc 1 N, a n * ee (η * (n : ℝ))
  let W : ℝ → ℂ := fun η => ee (-η) * ∑ j ∈ Finset.range L, ee (-η * (j : ℝ))
  let c : ℤ → ℂ := fun k => ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)), a n
  let I : Finset ℤ := Finset.Icc (-(L : ℤ)) (N : ℤ)
  have hprod_eq : ∀ η : ℝ, S η * W η = ∑ k ∈ I, c k * ee ((k : ℝ) * η) := by
    intro η
    dsimp [S, W]
    rw [Finset.sum_mul]
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        a n * ee (η * (n : ℝ)) * (ee (-η) * ∑ j ∈ Finset.range L, ee (-η * (j : ℝ))) =
          ∑ k ∈ I, if k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ) then a n * ee ((k : ℝ) * η) else 0 := by
      intro n hn
      have hIcc := Finset.mem_Icc.mp hn
      rw [← mul_assoc, mul_assoc (a n), Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => (n : ℤ) - 1 - (j : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨((n : ℤ) - 1 - k).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro j _
        rw [mul_assoc, ← ee_add, ← ee_add]
        congr 2
        push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [c]
    rw [Finset.sum_mul, ← Finset.sum_filter]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hMle : 1 / (2 * (L : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW_ge : ∀ η ∈ Set.Icc (-(1 / (2 * (L : ℝ)))) (1 / (2 * (L : ℝ))),
      ((2 / Real.pi) * (L : ℝ)) ^ 2 * ‖S η‖ ^ 2 ≤ ‖S η * W η‖ ^ 2 := by
    intro η hη
    rw [Set.mem_Icc] at hη
    have habs : |η| ≤ 1 / (2 * (L : ℝ)) := abs_le.mpr hη
    have hWnorm : ‖W η‖ = ‖∑ j ∈ Finset.range L, ee (-η * (j : ℝ))‖ := by
      dsimp [W]; rw [norm_mul, norm_ee, one_mul]
    have hge := norm_geom_sum_ee_ge hL habs
    rw [← hWnorm] at hge
    rw [norm_mul, mul_pow]
    have hsq : ((2 / Real.pi) * (L : ℝ)) ^ 2 ≤ ‖W η‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    nlinarith [sq_nonneg ‖S η‖]
  have hcontS : Continuous (fun η => ‖S η‖ ^ 2) :=
    (continuous_sum_helper _ _ fun n _ => by
      have hc : Continuous (fun η : ℝ => ee (η * (n : ℝ))) := by
        simpa [mul_comm] using continuous_ee_mul (n : ℝ)
      exact hc.const_mul _).norm.pow 2
  have hcontSW : Continuous (fun η => ‖S η * W η‖ ^ 2) := by
    have h1 : (fun η => ‖S η * W η‖ ^ 2) = fun η => ‖∑ k ∈ I, c k * ee ((k : ℝ) * η)‖ ^ 2 := by
      ext η; rw [hprod_eq]
    rw [h1]
    exact (continuous_sum_helper I _ fun k _ => (continuous_ee_mul _).const_mul _).norm.pow 2
  have hint1 : ((2 / Real.pi) * (L : ℝ)) ^ 2 *
      ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))), ‖S η‖ ^ 2 ≤
      ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))), ‖S η * W η‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hle_ep : -(1 / (2 * (L : ℝ))) ≤ 1 / (2 * (L : ℝ)) := by
      have : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)) := by positivity
      linarith
    refine intervalIntegral.integral_mono_on hle_ep
      ((hcontS.const_mul _).intervalIntegrable _ _) (hcontSW.intervalIntegrable _ _) hW_ge
  have hint2 : ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))), ‖S η * W η‖ ^ 2 ≤
      ∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖S η * W η‖ ^ 2 := by
    have hnn : ∀ η, 0 ≤ ‖S η * W η‖ ^ 2 := fun _ => sq_nonneg _
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcontSW.intervalIntegrable (μ := volume) (-1 / 2) (-(1 / (2 * (L : ℝ)))))
      (hcontSW.intervalIntegrable (μ := volume) (-(1 / (2 * (L : ℝ)))) (1 / (2 * (L : ℝ))))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcontSW.intervalIntegrable (μ := volume) (-1 / 2) (1 / (2 * (L : ℝ))))
      (hcontSW.intervalIntegrable (μ := volume) (1 / (2 * (L : ℝ))) (1 / 2))).symm
    have hleft : 0 ≤ ∫ η in (-1 / 2 : ℝ)..(-(1 / (2 * (L : ℝ)))), ‖S η * W η‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun η _ => hnn η)
    have hright : 0 ≤ ∫ η in (1 / (2 * (L : ℝ)))..(1 / 2 : ℝ), ‖S η * W η‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun η _ => hnn η)
    linarith
  have hparseval : ∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖S η * W η‖ ^ 2 = ∑ k ∈ I, ‖c k‖ ^ 2 := by
    rw [intervalIntegral.integral_congr fun η _ => by rw [hprod_eq]]
    exact parseval_trig_poly_symm c
  have hbound : ((2 / Real.pi) * (L : ℝ)) ^ 2 *
      ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))), ‖S η‖ ^ 2 ≤ ∑ k ∈ I, ‖c k‖ ^ 2 :=
    hint1.trans (hint2.trans hparseval.le)
  have hfactor : ((2 / Real.pi) * (L : ℝ)) ^ 2 * (Real.pi / (2 * (L : ℝ))) ^ 2 = 1 := by
    field_simp [Real.pi_ne_zero, hLpos.ne']
  have hpos_f : 0 < (Real.pi / (2 * (L : ℝ))) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hpos_f.le
  rw [← mul_assoc, mul_comm ((Real.pi / (2 * (L : ℝ))) ^ 2), hfactor, one_mul] at hmul
  exact hmul

/-! ### Short-interval Parseval inequality -/

/-- Exact value of `∫_{-δ}^{δ} ee (k * u) du` and Jordan lower bound for `|k| ≤ 1 / (4 * δ)`. -/
lemma norm_integral_ee_symm_ge {δ : ℝ} (hδ : 0 < δ) {k : ℤ} (hk : |(k : ℝ)| ≤ 1 / (4 * δ)) :
    (4 / Real.pi) * δ ≤ ‖∫ u in (-δ)..δ, ee ((k : ℝ) * u)‖ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul, ee_zero, intervalIntegral.integral_const, sub_neg_eq_add,
      Complex.real_smul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h1 : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    nlinarith
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk0
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (ee ((k : ℝ) * x)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      convert (h1.cexp).div_const c using 1
      field_simp [hc]; unfold ee; congr 1; dsimp [c]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        ((continuous_ee_mul _).intervalIntegrable (-δ) δ)]
    have hnum : Complex.exp (c * (δ : ℂ)) / c - Complex.exp (c * ((-δ : ℝ) : ℂ)) / c =
        ((Real.sin (2 * Real.pi * (k : ℝ) * δ) / (Real.pi * (k : ℝ)) : ℝ) : ℂ) := by
      rw [← sub_div, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
      have h1 : c * (δ : ℂ) = ((2 * Real.pi * (k : ℝ) * δ : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      have h2 : c * ((-δ : ℝ) : ℂ) = -(((2 * Real.pi * (k : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [h1, h2]
      dsimp [c]; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      field_simp [hpi, hkC, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hnum, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
    have harg : |2 * Real.pi * (k : ℝ) * δ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos hδ]
      have h1 : |(k : ℝ)| * δ ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_right hk hδ.le
        have hcancel : 1 / (4 * δ) * δ = 1 / 4 := by field_simp
        linarith
      nlinarith [Real.pi_pos]
    have hj := jordan_sin_ge harg
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hδ] at hj
    have hsimp : (2 / Real.pi) * (2 * Real.pi * |(k : ℝ)| * δ) = 4 * |(k : ℝ)| * δ := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hsimp] at hj
    rw [le_div_iff₀ (mul_pos Real.pi_pos hk_pos)]
    have hrew : (4 / Real.pi) * δ * (Real.pi * |(k : ℝ)|) = 4 * |(k : ℝ)| * δ := by
      field_simp [Real.pi_ne_zero]
    linarith

/-- Elementary Cauchy–Schwarz inequality for interval integrals of bounded measurable functions. -/
lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, g x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : ∀ x : ℝ, (t * f x - g x) ^ 2 = t ^ 2 * (f x ^ 2) - 2 * t * (f x * g x) + g x ^ 2 := by
      intro x; ring
    rw [intervalIntegral.integral_congr fun x _ => hexp x] at hnn
    rw [intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
        intervalIntegral.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  by_cases hA : A = 0
  · rw [hA, zero_mul]
    by_contra hB
    push Not at hB
    have hBne : B ≠ 0 := fun h => by rw [h] at hB; norm_num at hB
    have hq := hquad ((C + 1) / (2 * B))
    rw [hA, mul_zero, zero_sub] at hq
    have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hq := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at hq
    have hle : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hApos).mp hle |> fun h => by linarith

/-- Every continuous 1-periodic function on `ℝ` is bounded. -/
lemma bounded_of_continuous_periodic {F : ℝ → ℂ} (hFc : Continuous F) (hFp : Function.Periodic F 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖F x‖ ≤ B := by
  obtain ⟨x0, _, hx0⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    hFc.norm.continuousOn
  refine ⟨max ‖F x0‖ 0, le_max_right _ _, fun x => ?_⟩
  let k : ℤ := Int.floor x
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x ≤ 1 := (Int.fract_lt_one x).le
  have hper : F x = F (Int.fract x) := by
    have hx : x = Int.fract x + (k : ℝ) := by dsimp [k]; rw [Int.fract]; ring
    rw [hx]
    simpa [mul_one] using hFp.int_mul k (Int.fract x)
  rw [hper]
  exact (hx0 ⟨hfr0, hfr1⟩).trans (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- Short-interval L² Parseval bound: for 1-periodic measurable `S`, continuous 1-periodic `F, G`,
and `H ≥ 1`, if `∫_{θ - 1/(4H)}^{θ + 1/(4H)} 1_S(β) ‖F β‖^2 dβ ≤ M_F` for all `θ`, then
`∑_{N ∈ Icc a (a+H)} ‖∫_{0..1} 1_S(β) F(β) G(β) e(-N β) dβ‖^2 ≤ (π^2 / 2) * H * M_F * ∫_{0..1} ‖G θ‖^2 dθ`. -/
theorem short_interval_parseval {S : Set ℝ} (hSm : MeasurableSet S)
    (hSp : ∀ x : ℝ, x ∈ S ↔ x + 1 ∈ S)
    {F G : ℝ → ℂ} (hFc : Continuous F) (hFp : Function.Periodic F 1)
    (hGc : Continuous G) (hGp : Function.Periodic G 1)
    (a H : ℕ) (hH : 1 ≤ H) {MF : ℝ} (_hMF0 : 0 ≤ MF)
    (hMF : ∀ θ : ℝ, ∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))),
        (if β ∈ S then ‖F β‖ ^ 2 else 0) ≤ MF) :
    ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      (Real.pi ^ 2 / 2) * (H : ℝ) * MF * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  let δ : ℝ := 1 / (4 * (H : ℝ))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let c : ℤ := (a : ℤ) + ((H / 2 : ℕ) : ℤ)
  let h : ℝ → ℂ := fun β => if β ∈ S then F β * G β else 0
  have h_per : Function.Periodic h 1 := by
    intro β
    dsimp [h]
    have hmem : β + 1 ∈ S ↔ β ∈ S := (hSp β).symm
    rw [hmem, hFp β, hGp β]
  have h_meas : Measurable h :=
    Measurable.ite hSm (hFc.measurable.mul hGc.measurable) measurable_const
  obtain ⟨BF, hBF0, hBF⟩ := bounded_of_continuous_periodic hFc hFp
  obtain ⟨BG, hBG0, hBG⟩ := bounded_of_continuous_periodic hGc hGp
  have hh_bd : ∀ β : ℝ, ‖h β‖ ≤ BF * BG := by
    intro β; dsimp [h]; split_ifs
    · rw [norm_mul]; exact mul_le_mul (hBF β) (hBG β) (norm_nonneg _) hBF0
    · rw [norm_zero]; exact mul_nonneg hBF0 hBG0
  let Hc : ℝ → ℂ := fun θ => ∫ u in (-δ)..δ, ee (-(c : ℝ) * u) * h (θ + u)
  -- Measurability & boundedness of Hc
  have hHc_bd : ∀ θ : ℝ, ‖Hc θ‖ ≤ (2 * δ) * (BF * BG) := by
    intro θ
    dsimp [Hc]
    calc ‖∫ u in (-δ)..δ, ee (-(c : ℝ) * u) * h (θ + u)‖
        ≤ ∫ u in (-δ)..δ, ‖ee (-(c : ℝ) * u) * h (θ + u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ _u in (-δ)..δ, (BF * BG) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
            refine Integrable.mono' (g := fun _ : ℝ => BF * BG) (integrableOn_const (by simp)) ?_ ?_
            · exact (((continuous_ee_mul _).measurable.mul
                (h_meas.comp (measurable_const.add measurable_id))).norm).aestronglyMeasurable
            · filter_upwards with u
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_ee, one_mul]
              exact hh_bd (θ + u)
          · intro u _; rw [norm_mul, norm_ee, one_mul]; exact hh_bd (θ + u)
      _ = (2 * δ) * (BF * BG) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hHc_meas : AEStronglyMeasurable Hc (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have heq : Hc = fun θ => ∫ u in Set.Ioc (-δ) δ, ee (-(c : ℝ) * u) * h (θ + u) := by
      ext θ; exact intervalIntegral.integral_of_le (by linarith)
    rw [heq]
    have hprod_meas : Measurable (fun p : ℝ × ℝ => ee (-(c : ℝ) * p.2) * h (p.1 + p.2)) :=
      ((continuous_ee_mul _).measurable.comp measurable_snd).mul
        (h_meas.comp (measurable_fst.add measurable_snd))
    exact hprod_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  -- Fourier coefficient of Hc at N equals (∫_{-δ}^δ ee ((N - c) * u) du) * r(N)
  have hfourier : ∀ N : ℕ,
      ∫ θ in (0 : ℝ)..1, Hc θ * ee (-((N : ℤ) : ℝ) * θ) =
        (∫ u in (-δ)..δ, ee ((((N : ℤ) - c : ℤ) : ℝ) * u)) *
          (∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0) := by
    intro N
    have h1 : ∫ θ in (0 : ℝ)..1, Hc θ * ee (-((N : ℤ) : ℝ) * θ) =
        ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (-δ) δ,
          ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      dsimp [Hc]
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_mul_const]
      simp only [Int.cast_natCast]
    rw [h1]
    have hint_prod : Integrable (Function.uncurry fun θ u : ℝ =>
        ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-δ) δ))) := by
      refine Integrable.mono' (g := fun _ => BF * BG) (integrable_const (BF * BG)) ?_ ?_
      · exact ((((continuous_ee_mul _).measurable.comp measurable_snd).mul
          (h_meas.comp (measurable_fst.add measurable_snd))).mul
          ((continuous_ee_mul _).measurable.comp measurable_fst)).aestronglyMeasurable
      · filter_upwards with p
        dsimp [Function.uncurry]
        rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, mul_one]
        exact hh_bd (p.1 + p.2)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hinner : ∀ u : ℝ,
        ∫ θ in Set.Ioc (0 : ℝ) 1, ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ) =
          ee ((((N : ℤ) - c : ℤ) : ℝ) * u) *
            ∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0 := by
      intro u
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      have hrew : ∀ θ : ℝ, ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ) =
          ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * (h (θ + u) * ee (-(N : ℝ) * (θ + u))) := by
        intro θ
        have hexp : ee (-(c : ℝ) * u) * ee (-(N : ℝ) * θ) =
            ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * ee (-(N : ℝ) * (θ + u)) := by
          rw [← ee_add, ← ee_add]
          congr 1; push_cast; ring
        calc ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ)
            = (ee (-(c : ℝ) * u) * ee (-(N : ℝ) * θ)) * h (θ + u) := by ring
          _ = (ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * ee (-(N : ℝ) * (θ + u))) * h (θ + u) := by rw [hexp]
          _ = _ := by ring
      rw [intervalIntegral.integral_congr fun θ _ => hrew θ, intervalIntegral.integral_const_mul]
      refine congrArg (ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * ·) ?_
      have hper2 : Function.Periodic (fun β : ℝ => h β * ee (-(N : ℝ) * β)) 1 := by
        intro β
        dsimp only
        rw [h_per β, show -(N : ℝ) * (β + 1) = -(N : ℝ) * β + ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring,
            ee_add_int]
      have hshift : ∫ θ in (0 : ℝ)..1, h (θ + u) * ee (-(N : ℝ) * (θ + u)) =
          ∫ β in u..(u + 1), h β * ee (-(N : ℝ) * β) := by
        simpa [zero_add, add_comm] using
          intervalIntegral.integral_comp_add_right (fun β => h β * ee (-(N : ℝ) * β)) u (a := 0) (b := 1)
      rw [hshift, hper2.intervalIntegral_add_eq u 0, zero_add]
      refine intervalIntegral.integral_congr fun β _ => ?_
      dsimp [h]; split_ifs <;> simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => hinner u]
    rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le (by linarith)]
  -- Apply finite Bessel inequality on I = (Icc a (a + H)).image Int.ofNat
  let Iint : Finset ℤ := (Finset.Icc a (a + H)).image (fun N : ℕ => (N : ℤ))
  have hbessel := finite_bessel_ineq hHc_meas hHc_bd Iint
  have hsum_ge : ((4 / Real.pi) * δ) ^ 2 *
      ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      ∑ n ∈ Iint, ‖∫ θ in (0 : ℝ)..1, Hc θ * ee (-((n : ℝ) * θ))‖ ^ 2 := by
    dsimp [Iint]
    rw [Finset.sum_image (g := fun N : ℕ => (N : ℤ)) (fun x _ y _ h => Nat.cast_injective h), Finset.mul_sum]
    refine Finset.sum_le_sum fun N hN => ?_
    have hNI := Finset.mem_Icc.mp hN
    have hrew : (∫ θ in (0 : ℝ)..1, Hc θ * ee (-(((N : ℤ) : ℝ) * θ))) =
        ∫ θ in (0 : ℝ)..1, Hc θ * ee (-((N : ℤ) : ℝ) * θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_; congr 2; ring
    rw [hrew, hfourier N, norm_mul, mul_pow]
    have hdiff_le : |(((N : ℤ) - c : ℤ) : ℝ)| ≤ 1 / (4 * δ) := by
      have h4d : 1 / (4 * δ) = (H : ℝ) := by dsimp [δ]; field_simp
      rw [h4d]
      have habs : |(N : ℤ) - c| ≤ (H : ℤ) := by
        dsimp [c]; rw [abs_le]; constructor <;> omega
      exact_mod_cast habs
    have hj := norm_integral_ee_symm_ge hδpos hdiff_le
    have hsq := pow_le_pow_left₀ (by positivity) hj 2
    rw [mul_pow] at hsq
    rw [mul_pow (‖∫ u in (-δ)..δ, ee ((((N : ℤ) - c : ℤ) : ℝ) * u)‖)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Bound ‖Hc θ‖^2 via Cauchy-Schwarz on (-δ)..δ
  have hHc_sq : ∀ θ : ℝ, ‖Hc θ‖ ^ 2 ≤ MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 := by
    intro θ
    let f1 : ℝ → ℝ := fun u => if θ + u ∈ S then ‖F (θ + u)‖ else 0
    let g1 : ℝ → ℝ := fun u => ‖G (θ + u)‖
    have hnorm : ‖Hc θ‖ ≤ ∫ u in (-δ)..δ, f1 u * g1 u := by
      dsimp [Hc]
      calc ‖∫ u in (-δ)..δ, ee (-(c : ℝ) * u) * h (θ + u)‖
          ≤ ∫ u in (-δ)..δ, ‖ee (-(c : ℝ) * u) * h (θ + u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ u in (-δ)..δ, f1 u * g1 u := by
            refine intervalIntegral.integral_congr fun u _ => ?_
            rw [norm_mul, norm_ee, one_mul]
            dsimp [h, f1, g1]; split_ifs <;> simp
    have hnn_int : 0 ≤ ∫ u in (-δ)..δ, f1 u * g1 u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => by dsimp [f1, g1]; split_ifs <;> positivity)
    have hf2_int : IntervalIntegrable (fun u => f1 u ^ 2) volume (-δ) δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine Integrable.mono' (g := fun _ => BF ^ 2) (integrableOn_const (by simp)) ?_ ?_
      · have hSm' : MeasurableSet {u : ℝ | θ + u ∈ S} := hSm.preimage (measurable_const.add measurable_id)
        exact ((Measurable.ite hSm' ((hFc.comp (continuous_const.add continuous_id)).norm.measurable)
          measurable_const).pow_const 2).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp [f1]; split_ifs
        · exact pow_le_pow_left₀ (norm_nonneg _) (hBF _) 2
        · simp; positivity
    have hg2_int : IntervalIntegrable (fun u => g1 u ^ 2) volume (-δ) δ :=
      ((hGc.comp (continuous_const.add continuous_id)).norm.pow 2).intervalIntegrable (-δ) δ
    have hfg_int : IntervalIntegrable (fun u => f1 u * g1 u) volume (-δ) δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine Integrable.mono' (g := fun _ => BF * BG) (integrableOn_const (by simp)) ?_ ?_
      · have hSm' : MeasurableSet {u : ℝ | θ + u ∈ S} := hSm.preimage (measurable_const.add measurable_id)
        exact ((Measurable.ite hSm' ((hFc.comp (continuous_const.add continuous_id)).norm.measurable)
          measurable_const).mul (hGc.comp (continuous_const.add continuous_id)).norm.measurable).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f1, g1]; split_ifs <;> positivity)]
        dsimp [f1, g1]; split_ifs
        · exact mul_le_mul (hBF _) (hBG _) (norm_nonneg _) hBF0
        · simp; exact mul_nonneg hBF0 hBG0
    have hcs := intervalIntegral_mul_sq_le (by linarith) hf2_int hg2_int hfg_int
    have hf2_eq : ∫ u in (-δ)..δ, f1 u ^ 2 =
        ∫ β in (θ - δ)..(θ + δ), if β ∈ S then ‖F β‖ ^ 2 else 0 := by
      have hcongr : ∫ u in (-δ)..δ, f1 u ^ 2 =
          ∫ u in (-δ)..δ, (fun β => if β ∈ S then ‖F β‖ ^ 2 else 0) (θ + u) :=
        intervalIntegral.integral_congr fun u _ => by dsimp [f1]; split_ifs <;> simp
      rw [hcongr]
      simpa [sub_eq_add_neg] using
        intervalIntegral.integral_comp_add_left (fun β => if β ∈ S then ‖F β‖ ^ 2 else 0) θ (a := -δ) (b := δ)
    have hf2_le : ∫ u in (-δ)..δ, f1 u ^ 2 ≤ MF := by
      rw [hf2_eq]; exact hMF θ
    have hg2_nn : 0 ≤ ∫ u in (-δ)..δ, g1 u ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => sq_nonneg _)
    calc ‖Hc θ‖ ^ 2 ≤ (∫ u in (-δ)..δ, f1 u * g1 u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∫ u in (-δ)..δ, f1 u ^ 2) * (∫ u in (-δ)..δ, g1 u ^ 2) := hcs
      _ ≤ MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 := mul_le_mul_of_nonneg_right hf2_le hg2_nn
  -- Integrate hHc_sq over θ ∈ [0, 1] and swap integrals on G
  have hG_fubini : ∫ θ in (0 : ℝ)..1, (∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2) =
      (2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hrew : ∀ θ : ℝ, ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 = ∫ u in Set.Ioc (-δ) δ, ‖G (θ + u)‖ ^ 2 :=
      fun θ => intervalIntegral.integral_of_le (by linarith)
    simp_rw [hrew]
    have hintG : Integrable (Function.uncurry fun θ u : ℝ => ‖G (θ + u)‖ ^ 2)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-δ) δ))) := by
      refine Integrable.mono' (g := fun _ => BG ^ 2) (integrable_const (BG ^ 2)) ?_ ?_
      · exact ((hGc.comp (continuous_fst.add continuous_snd)).norm.pow 2).aestronglyMeasurable
      · filter_upwards with p
        dsimp [Function.uncurry]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBG _) 2
    rw [MeasureTheory.integral_integral_swap hintG]
    have hinnerG : ∀ u : ℝ, ∫ θ in Set.Ioc (0 : ℝ) 1, ‖G (θ + u)‖ ^ 2 = ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 := by
      intro u
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      have hperG : Function.Periodic (fun β : ℝ => ‖G β‖ ^ 2) 1 := fun β => by simp [hGp β]
      have hsh : ∫ θ in (0 : ℝ)..1, ‖G (θ + u)‖ ^ 2 = ∫ β in u..(u + 1), ‖G β‖ ^ 2 := by
        simpa [zero_add, add_comm] using
          intervalIntegral.integral_comp_add_right (fun β => ‖G β‖ ^ 2) u (a := 0) (b := 1)
      rw [hsh, hperG.intervalIntegral_add_eq u 0, zero_add]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => hinnerG u]
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hHc_int : ∫ θ in (0 : ℝ)..1, ‖Hc θ‖ ^ 2 ≤ MF * ((2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) := by
    have h1 : IntervalIntegrable (fun θ => ‖Hc θ‖ ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine Integrable.mono' (g := fun _ => ((2 * δ) * (BF * BG)) ^ 2) (integrableOn_const (by simp))
        (hHc_meas.norm.pow 2) ?_
      filter_upwards with θ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hHc_bd θ) 2
    have h2 : IntervalIntegrable (fun θ => MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2) volume 0 1 := by
      refine IntervalIntegrable.const_mul ?_ MF
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine Integrable.mono' (g := fun _ => (2 * δ) * BG ^ 2) (integrableOn_const (by simp)) ?_ ?_
      · have heq : (fun θ => ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2) =
            fun θ => ∫ u in Set.Ioc (-δ) δ, ‖G (θ + u)‖ ^ 2 := by
          ext θ; exact intervalIntegral.integral_of_le (by linarith)
        rw [heq]
        exact ((hGc.comp (continuous_fst.add continuous_snd)).norm.pow 2).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards with θ
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))]
        calc ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2
            ≤ ∫ _u in (-δ)..δ, BG ^ 2 :=
              intervalIntegral.integral_mono_on (by linarith)
                (((hGc.comp (continuous_const.add continuous_id)).norm.pow 2).intervalIntegrable (-δ) δ)
                intervalIntegrable_const
                (fun u _ => pow_le_pow_left₀ (norm_nonneg _) (hBG _) 2)
          _ = (2 * δ) * BG ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc ∫ θ in (0 : ℝ)..1, ‖Hc θ‖ ^ 2
        ≤ ∫ θ in (0 : ℝ)..1, MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num) h1 h2 (fun θ _ => hHc_sq θ)
      _ = MF * ∫ θ in (0 : ℝ)..1, ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 := intervalIntegral.integral_const_mul _ _
      _ = MF * ((2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) := by rw [hG_fubini]
  have hcomb : ((4 / Real.pi) * δ) ^ 2 *
      ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      MF * ((2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) :=
    hsum_ge.trans (hbessel.trans hHc_int)
  have hc_pos : 0 < ((4 / Real.pi) * δ) ^ 2 := by positivity
  have hdiv := (le_div_iff₀' hc_pos).mpr hcomb
  refine hdiv.trans_eq ?_
  dsimp [δ]
  field_simp [Real.pi_ne_zero, hHpos.ne']
  ring

end
end KcOmegaVeryShortAsymptotic.ShortParseval
end SphMS
