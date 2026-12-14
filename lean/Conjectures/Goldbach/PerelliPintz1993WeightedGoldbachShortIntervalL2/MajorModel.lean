import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsTools
import Conjectures.Goldbach.PerelliPintz1993ShortIntervalMinorArcL2

namespace PerelliPintzWeightedMajor

open MeasureTheory
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs
open PerelliPintzDraft PerelliPintzWindow PerelliPintzTransfer
open scoped Classical
noncomputable section

def vSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * β)

def coefficient (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)

def ramSeries (Q k : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, coefficient q ^ 2 *
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ee (-(k : ℝ) * ((a : ℝ) / (q : ℝ)))

def majorCoeff (N Q k : ℕ) : ℂ :=
  ∫ θ in Set.Icc (0 : ℝ) 1 ∩ majorArcs N Q Q,
    primeSum N θ ^ 2 * ee (-(k : ℝ) * θ)

theorem continuous_vSum (N : ℕ) : Continuous (vSum N) :=
  continuous_sum_helper _ _ fun n _ => continuous_ee_mul (n : ℝ)

theorem norm_vSum_le (N : ℕ) (β : ℝ) : ‖vSum N β‖ ≤ (N : ℝ) := by
  unfold vSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖ee ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ = _ := by simp [norm_ee, Nat.card_Icc]

theorem norm_coefficient_le_one (q : ℕ) (hq : 1 ≤ q) : ‖coefficient q‖ ≤ 1 := by
  have ht : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  rw [coefficient, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  apply (div_le_one (by linarith)).2
  exact (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q) :
    |(ArithmeticFunction.moebius q : ℝ)| ≤ (1 : ℝ)).trans ht

theorem norm_primeSum_le (N : ℕ) (θ : ℝ) :
    ‖primeSum N θ‖ ≤ (N : ℝ) * Real.log (N : ℝ) := by
  rw [prime_eq]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        ee ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hnR (by exact_mod_cast hn'.2))
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private theorem vSum_tail (N k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, vSum N β ^ 2 * ee (-(k : ℝ) * β)) -
        (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum N β ^ 2 * ee (-(k : ℝ) * β))‖ ≤ 1 / δ := by
  let f : ℝ → ℂ := fun β => vSum N β ^ 2 * ee (-(k : ℝ) * β)
  have hf : Continuous f := (continuous_vSum _).pow 2 |>.mul (continuous_ee_mul _)
  have he : ∀ {x : ℝ}, 0 < |x| → |x| ≤ 1 / 2 → ‖f x‖ ≤ (1 / 2) * (1 / x ^ 2) := by
    intro x hx hx'
    have hV : ‖vSum N x‖ ≤ 1 / (2 * |x|) := by
      have hs : Finset.Ioc 0 N = Finset.Icc 1 N := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      simpa only [vSum, hs, mul_comm x] using norm_sum_Ioc_ee_le 0 N hx hx'
    simp only [f, norm_mul, norm_pow, norm_ee, mul_one]
    calc
      _ ≤ (1 / (2 * |x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
      _ = (1 / 4) * (1 / x ^ 2) := by
        rw [div_pow, mul_pow, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hb : ∀ (g : ℝ → ℂ), Continuous g →
      (∀ x ∈ Set.Icc δ (1 / 2 : ℝ), ‖g x‖ ≤ (1 / 2) * (1 / x ^ 2)) →
      ‖∫ β in δ..(1 / 2 : ℝ), g β‖ ≤ (1 / 2) * (1 / δ) := by
    intro g hg hg'
    have hc : ContinuousOn (fun x : ℝ => (1 / 2) * (1 / x ^ 2))
        (Set.uIcc δ (1 / 2)) := by
      rw [Set.uIcc_of_le hδhalf]
      exact continuousOn_const.mul
        (continuousOn_const.div (continuousOn_pow 2) fun x hx =>
          show x ^ (2 : ℕ) ≠ 0 from pow_ne_zero 2 (hδ.trans_le hx.1).ne')
    have hh := intervalIntegral.integral_mono_on (μ := volume) hδhalf
      (hg.norm.intervalIntegrable _ _) hc.intervalIntegrable hg'
    rw [intervalIntegral.integral_const_mul] at hh
    exact (intervalIntegral.norm_integral_le_integral_norm hδhalf).trans
      (hh.trans (mul_le_mul_of_nonneg_left (integral_inv_sq_tail hδ hδhalf) (by norm_num)))
  have hpos : ‖∫ β in δ..(1 / 2 : ℝ), f β‖ ≤ (1 / 2) * (1 / δ) := by
    refine hb f hf fun x hx => he ?_ ?_
    · simpa [abs_of_pos (hδ.trans_le hx.1)] using hδ.trans_le hx.1
    · simpa [abs_of_pos (hδ.trans_le hx.1)] using hx.2
  have hneg : ‖∫ β in (-1 / 2 : ℝ)..(-δ), f β‖ ≤ (1 / 2) * (1 / δ) := by
    rw [neg_div, ← intervalIntegral.integral_comp_neg (f := f) (a := δ) (b := (1 / 2 : ℝ))]
    refine hb (fun x => f (-x)) (hf.comp continuous_neg) fun x hx => ?_
    have hxpos := hδ.trans_le hx.1
    simpa [abs_of_pos hxpos] using
      (he (x := -x) (by simpa [abs_of_pos hxpos] using hxpos)
        (by simpa [abs_of_pos hxpos] using hx.2))
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) (-δ)) (hf.intervalIntegrable (-δ) δ)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) δ) (hf.intervalIntegrable δ (1 / 2))
  change ‖(∫ β in (-δ)..δ, f β) - (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β)‖ ≤ _
  rw [← hsplit₂, ← hsplit₁, show
    (∫ β in (-δ)..δ, f β) -
      ((∫ β in (-1 / 2 : ℝ)..(-δ), f β) + (∫ β in (-δ)..δ, f β) +
        (∫ β in δ..(1 / 2 : ℝ), f β)) =
      -((∫ β in (-1 / 2 : ℝ)..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β)) by ring,
    norm_neg]
  exact (norm_add_le _ _).trans (by linarith only [hneg, hpos])

private theorem reduced_sum (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℂ) (hf : f 0 = f q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a) =
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), f a := by
  by_cases h : q = 1
  · subst q
    simpa using hf
  · apply Finset.sum_congr _ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hal, hac⟩
      have ha : a ≠ 0 := by
        intro he
        apply h
        simpa [he] using hac
      exact ⟨⟨by omega, by omega⟩, hac⟩
    · rintro ⟨⟨_, hal⟩, hac⟩
      have ha : a ≠ q := by
        intro he
        apply h
        simpa [he] using hac
      exact ⟨by omega, hac⟩

private theorem phase_periodic (k : ℕ) : Function.Periodic (fun θ => ee (-(k : ℝ) * θ)) 1 := by
  intro θ
  change ee (-(k : ℝ) * (θ + 1)) = ee (-(k : ℝ) * θ)
  rw [show -(k : ℝ) * (θ + 1) = -(k : ℝ) * θ + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
    ee_add_int]

private theorem majorCoeff_eq_sum {N Q k : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ)) :
    majorCoeff N Q k =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
        ∫ β in (-((Q : ℝ) / N))..((Q : ℝ) / N),
          primeSum N ((a : ℝ) / q + β) ^ 2 * ee (-(k : ℝ) * ((a : ℝ) / q + β)) := by
  let f : ℝ → ℂ := fun θ => primeSum N θ ^ 2 * ee (-(k : ℝ) * θ)
  have hf : Continuous f := (cont_sharp _).pow 2 |>.mul (continuous_ee_mul _)
  have hfp : Function.Periodic f 1 := by
    intro θ
    dsimp only [f]
    have hp := phase_periodic k θ
    change ee (-(k : ℝ) * (θ + 1)) = ee (-(k : ℝ) * θ) at hp
    rw [prime_per N θ, hp]
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hs := KcOmegaVeryShortAsymptotic.MajorArcs.majorArcs_integral_eq_sum
    hf hfp hN hQ' hQ' hdis
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
  change (∫ θ in Set.Ioc (0 : ℝ) 1, (majorArcs N Q Q).indicator f θ) = _ at hs
  rw [setIntegral_indicator (measurableSet_majorArcs _ _ _),
    setIntegral_congr_set (ae_eq_set_inter Ioc_ae_eq_Icc .rfl), Nat.floor_natCast] at hs
  rw [majorCoeff, hs]
  refine Finset.sum_congr rfl fun q hq => ?_
  apply reduced_sum q (Finset.mem_Icc.mp hq).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from (Finset.mem_Icc.mp hq).1)
  apply intervalIntegral.integral_congr
  intro β _
  change f ((↑(0 : ℕ) : ℝ) / q + β) = f ((q : ℝ) / q + β)
  rw [Nat.cast_zero, zero_div, zero_add, div_self hqpos.ne', add_comm 1]
  exact (hfp β).symm

set_option maxHeartbeats 850000 in
theorem major_estimate {N Q k : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ)) {D : ℝ} (hD : 0 ≤ D)
    (happrox : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.Icc (-((Q : ℝ) / N)) ((Q : ℝ) / N),
        ‖primeSum N ((a : ℝ) / q + β) ^ 2 - (coefficient q * vSum N β) ^ 2‖ ≤ D)
    (hfull : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum N β ^ 2 * ee (-(k : ℝ) * β)) =
      ((k - 1 : ℕ) : ℂ)) :
    let δ := (Q : ℝ) / N
    ‖majorCoeff N Q k - ((k - 1 : ℕ) : ℂ) * ramSeries Q k‖ ≤
      2 * δ * (Q : ℝ) ^ 2 * D + (1 / δ) * ‖ramSeries Q k‖ := by
  intro δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hδ : 0 < δ := div_pos hQpos hNpos
  have hsmall : 2 * (Q : ℝ) ^ 2 * δ < 1 := by
    dsimp [δ]
    rw [show 2 * (Q : ℝ) ^ 2 * ((Q : ℝ) / N) = (2 * (Q : ℝ) ^ 2 * Q) / N by ring]
    exact (div_lt_one hNpos).2 hdis
  have hδhalf : δ ≤ 1 / 2 := by
    have hpow : 1 ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQreal
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hδ.le]
  let V : ℝ → ℂ := fun β => vSum N β ^ 2 * ee (-(k : ℝ) * β)
  let J : ℂ := ∫ β in (-δ)..δ, V β
  let main : ℕ → ℕ → ℂ := fun q a => coefficient q ^ 2 *
    ee (-(k : ℝ) * ((a : ℝ) / (q : ℝ)))
  let arc : ℕ → ℕ → ℂ := fun q a =>
    ∫ β in (-δ)..δ, primeSum N ((a : ℝ) / q + β) ^ 2 *
      ee (-(k : ℝ) * ((a : ℝ) / q + β))
  have heach : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ‖arc q a - J * main q a‖ ≤ (2 * δ) * D := by
    intro q hq a ha
    let f : ℝ → ℂ := fun β => primeSum N ((a : ℝ) / q + β) ^ 2 *
      ee (-(k : ℝ) * ((a : ℝ) / q + β))
    have hf : Continuous f :=
      (((cont_sharp _).comp (continuous_const.add continuous_id)).pow 2).mul
        ((continuous_ee_mul _).comp (continuous_const.add continuous_id))
    have hV : Continuous V := (continuous_vSum _).pow 2 |>.mul (continuous_ee_mul _)
    have hmodel :
        (fun β => (coefficient q * vSum N β) ^ 2 *
            ee (-(k : ℝ) * ((a : ℝ) / q + β))) = fun β => main q a * V β := by
      funext β
      rw [mul_add, ee_add]
      dsimp [main, V]
      ring
    have herr : ∀ β, f β - main q a * V β =
        (primeSum N ((a : ℝ) / q + β) ^ 2 - (coefficient q * vSum N β) ^ 2) *
          ee (-(k : ℝ) * ((a : ℝ) / q + β)) := by
      intro β
      rw [sub_mul]
      change f β - main q a * V β = f β - _
      rw [congrFun hmodel β]
    have hb : ‖∫ β in (-δ)..δ, f β - main q a * V β‖ ≤ D * |δ - (-δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hβ
      rw [herr, norm_mul, norm_ee, mul_one]
      exact happrox q hq a ha β ⟨hβ.1.le, hβ.2⟩
    have hmodel_cont : Continuous (fun β => main q a * V β) := continuous_const.mul hV
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (hmodel_cont.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hb
    rw [mul_comm J]
    exact hb.trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
  have hsums : ‖majorCoeff N Q k - J * ramSeries Q k‖ ≤ 2 * δ * (Q : ℝ) ^ 2 * D := by
    have hd : ‖majorCoeff N Q k - J * ramSeries Q k‖ =
        ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (arc q a - J * main q a)‖ := by
      rw [majorCoeff_eq_sum hN hQ hdis, ramSeries, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [main]
      ring
    rw [hd]
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (arc q a - J * main q a)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 Q, (Q : ℝ) * (2 * δ * D) := by
        refine Finset.sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (2 * δ) * D :=
            Finset.sum_le_sum fun a ha => heach q hq a ha
          _ ≤ (Q : ℝ) * (2 * δ * D) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast ((Finset.card_filter_le _ _).trans
              (by simpa [Nat.card_Icc] using (Finset.mem_Icc.mp hq).2) :
              ((Finset.Icc 1 q).filter (fun a => a.Coprime q)).card ≤ Q)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
  have htail := vSum_tail N k hδ hδhalf
  rw [hfull] at htail
  have htail' : ‖J - ((k - 1 : ℕ) : ℂ)‖ ≤ 1 / δ := htail
  calc
    _ = ‖(majorCoeff N Q k - J * ramSeries Q k) +
          (J - ((k - 1 : ℕ) : ℂ)) * ramSeries Q k‖ := by congr 1; ring
    _ ≤ ‖majorCoeff N Q k - J * ramSeries Q k‖ +
          ‖J - ((k - 1 : ℕ) : ℂ)‖ * ‖ramSeries Q k‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ _ := add_le_add hsums (mul_le_mul_of_nonneg_right htail' (norm_nonneg _))

end

end PerelliPintzWeightedMajor
