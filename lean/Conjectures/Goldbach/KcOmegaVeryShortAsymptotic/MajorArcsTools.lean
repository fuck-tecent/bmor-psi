import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.KcOmegaSingularSeriesV2

/-!
# Pointwise Major-Arc Evaluation

Proves:
- `majorArcs_integral_eq_sum`: disjoint decomposition of `∫_0^1 1_{M₀} F` when `2 * Q₀^2 * Q₁ < X`.
- `cd_neg_eq_cd`: symmetry of Ramanujan sum `∑_{(a,d)=1} ee(-a N / d) = cd d N`.
- `W_d_L2_bound`: Parseval L² bound on `W_d` using `sum_divisors_sq_le`.
- `eval_full_integral_V_total_V_Q`: exact evaluation of `∫_{-1/2}^{1/2} V_total(η) V_Q(e, e η) ee(-N η) dη`.
- `major_arc_main_eval`: complete pointwise evaluation of the major-arc integral for every
  `N ∈ [X, 2X]`, using `GrhProgressionError` (via `MajorArcsPrep`) and `KcOmegaSingularSeriesV2`.
-/

namespace KcOmegaVeryShortAsymptotic.MajorArcs

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval KcOmegaVeryShortAsymptotic.MinorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### Elementary Cauchy-Schwarz for interval integrals -/

/-- Cauchy-Schwarz inequality for `∫_a^b ‖f x‖ * ‖g x‖ dx` with continuous `f, g : ℝ → ℂ`. -/
lemma norm_intervalIntegral_mul_le_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ x in a..b, f x * g x‖ ≤
      Real.sqrt (∫ x in a..b, ‖f x‖ ^ 2) * Real.sqrt (∫ x in a..b, ‖g x‖ ^ 2) := by
  let A : ℝ := ∫ x in a..b, ‖f x‖ ^ 2
  let B : ℝ := ∫ x in a..b, ‖g x‖ ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hnorm_le : ‖∫ x in a..b, f x * g x‖ ≤ ∫ x in a..b, ‖f x‖ * ‖g x‖ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab (f := fun x => f x * g x)
    simp_rw [norm_mul] at h1
    exact h1
  -- For any t : ℝ, 0 ≤ ∫ (t * ‖f‖ - ‖g‖)^2 = t^2 A - 2 t I + B
  let I : ℝ := ∫ x in a..b, ‖f x‖ * ‖g x‖
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * ‖f x‖ - ‖g x‖) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hexp : ∀ x : ℝ, (t * ‖f x‖ - ‖g x‖) ^ 2 =
        t ^ 2 * ‖f x‖ ^ 2 - 2 * t * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2 := fun x => by ring
    simp_rw [hexp] at hnn
    have hc1 : Continuous (fun x => t ^ 2 * ‖f x‖ ^ 2) := continuous_const.mul (hf.norm.pow 2)
    have hc2 : Continuous (fun x => 2 * t * (‖f x‖ * ‖g x‖)) := continuous_const.mul (hf.norm.mul hg.norm)
    have hc12 : Continuous (fun x => t ^ 2 * ‖f x‖ ^ 2 - 2 * t * (‖f x‖ * ‖g x‖)) := hc1.sub hc2
    have hc3 : Continuous (fun x => ‖g x‖ ^ 2) := hg.norm.pow 2
    rw [intervalIntegral.integral_add (hc12.intervalIntegrable a b) (hc3.intervalIntegrable a b),
        intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hI_sq : I ^ 2 ≤ A * B := by
    by_cases hA_eq : A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * I + B := by intro t; have := hquad t; rw [hA_eq, mul_zero] at this; linarith
      have hI_eq : I = 0 := by
        by_contra hne
        have hpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne)
        have := h0 ((B + 1) / (2 * I))
        have hsimp : -2 * ((B + 1) / (2 * I)) * I + B = -1 := by field_simp [hpos.ne']; ring
        linarith
      rw [hI_eq, hA_eq]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
      have := hquad (I / A)
      have hsimp : (I / A) ^ 2 * A - 2 * (I / A) * I + B = B - I ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp] at this
      have h1 : I ^ 2 / A ≤ B := by linarith
      linarith [(div_le_iff₀ hApos).mp h1]
  have hI_le : I ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA0]
    exact Real.le_sqrt_of_sq_le hI_sq
  exact hnorm_le.trans hI_le

/-! ### Step M1: Disjointness of narrow major arcs -/

set_option maxHeartbeats 800000 in
/-- When `2 * Q₀^2 * Q₁ < X`, the major-arc integral over `[0, 1]` splits as a disjoint sum over
`1 ≤ d ≤ ⌊Q₀⌋₊` and `0 ≤ a < d`, `Coprime a d`. -/
lemma majorArcs_integral_eq_sum {F : ℝ → ℂ} (hFc : Continuous F) (hFp : Function.Periodic F 1)
    {X : ℕ} {Q₀ Q₁ : ℝ} (hX : 1 ≤ X) (hQ₀ : 1 ≤ Q₀) (hQ₁ : 1 ≤ Q₁)
    (hdisj : 2 * Q₀ ^ 2 * Q₁ < (X : ℝ)) :
    ∫ θ in (0 : ℝ)..1, (if θ ∈ majorArcs X Q₀ Q₁ then F θ else 0) =
      ∑ d ∈ Finset.Icc 1 ⌊Q₀⌋₊, ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        ∫ η in (-(Q₁ / (X : ℝ)))..(Q₁ / (X : ℝ)), F ((a : ℝ) / (d : ℝ) + η) := by
  let δ : ℝ := Q₁ / (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have h2Q2δ : 2 * Q₀ ^ 2 * δ < 1 := by
    dsimp [δ]
    rw [show 2 * Q₀ ^ 2 * (Q₁ / (X : ℝ)) = (2 * Q₀ ^ 2 * Q₁) / (X : ℝ) by ring, div_lt_one hXpos]
    exact hdisj
  have hδhalf : δ < 1 / 2 := by nlinarith
  let g : ℝ → ℂ := fun θ => if θ ∈ majorArcs X Q₀ Q₁ then F θ else 0
  have hg_per : Function.Periodic g 1 := by
    intro θ; dsimp [g]
    have hmem : θ + 1 ∈ majorArcs X Q₀ Q₁ ↔ θ ∈ majorArcs X Q₀ Q₁ := (majorArcs_periodic X Q₀ Q₁ θ).symm
    rw [hmem, hFp θ]
  have hg_ii : ∀ u v : ℝ, IntervalIntegrable g volume u v := by
    intro u v
    have hmeas : Measurable g :=
      Measurable.ite (measurableSet_majorArcs X Q₀ Q₁) hFc.measurable measurable_const
    obtain ⟨B, _, hB⟩ := bounded_of_continuous_periodic hFc hFp
    have hIO : ∀ s t : ℝ, IntegrableOn g (Set.Ioc s t) volume := fun s t =>
      Integrable.mono' (g := fun _ => max B 0) (integrableOn_const (by simp))
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun θ => by
          dsimp [g]; split_ifs
          · exact (hB θ).trans (le_max_left _ _)
          · rw [norm_zero]; exact le_max_right _ _)
    rw [intervalIntegrable_iff]
    rcases le_total u v with huv | hvu
    · rw [Set.uIoc_of_le huv]; exact hIO u v
    · rw [Set.uIoc_of_ge hvu]; exact hIO v u
  -- Shift [0, 1] to [-δ, 1 - δ] by 1-periodicity
  have hshift : ∫ θ in (0 : ℝ)..1, g θ = ∫ θ in (-δ)..(1 - δ), g θ := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (hg_ii (-δ) 0) (hg_ii 0 (1 - δ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (hg_ii 0 (1 - δ)) (hg_ii (1 - δ) 1)).symm
    have h3 : ∫ θ in (1 - δ)..1, g θ = ∫ θ in (-δ)..0, g θ := by
      have hcomp := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := -δ) (b := 0)
      have hrew1 : -δ + 1 = 1 - δ := by ring
      have hrew2 : (0 : ℝ) + 1 = 1 := by ring
      rw [hrew1, hrew2] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun θ _ => hg_per θ
    rw [h1, h2, h3]; ring
  rw [hshift]
  -- Define index set I and disjoint arcs arc p ⊆ [-δ, 1 - δ]
  let I : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 ⌊Q₀⌋₊).sigma (fun d => (Finset.range d).filter (fun a => Nat.Coprime a d))
  let arc : (Σ _ : ℕ, ℕ) → Set ℝ := fun p =>
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - δ) ((p.2 : ℝ) / (p.1 : ℝ) + δ)
  have harc_sub : ∀ p ∈ I, arc p ⊆ Set.Icc (-δ) (1 - δ) := by
    intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hd1, hdQ⟩, ⟨ha_lt, hcop⟩⟩
    have hd_le_Q₀ : (p.1 : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp hdQ
    have hdpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hd1
    intro θ hθ
    rw [Set.mem_Icc] at hθ ⊢
    by_cases ha0 : p.2 = 0
    · rw [ha0] at hθ; simp only [Nat.cast_zero, zero_div, zero_sub, zero_add] at hθ
      exact ⟨hθ.1, by linarith⟩
    · have ha1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (show 1 ≤ p.2 by omega)
      have ha_le : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
        have : p.2 + 1 ≤ p.1 := by omega
        have hR : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
        linarith
      have h2δ_lt : 2 * δ < 1 / (p.1 : ℝ) := by
        have h1 : 1 / Q₀ ^ 2 ≤ 1 / (p.1 : ℝ) := by
          rw [one_div_le_one_div (by positivity) hdpos]
          nlinarith
        have h2 : 2 * δ < 1 / Q₀ ^ 2 := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      have hlo : 1 / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) := div_le_div_of_nonneg_right ha1 hdpos.le
      have hhi : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
        rw [show (1 : ℝ) - 1 / (p.1 : ℝ) = ((p.1 : ℝ) - 1) / (p.1 : ℝ) by field_simp [hdpos.ne']]
        exact div_le_div_of_nonneg_right ha_le hdpos.le
      exact ⟨by linarith, by linarith⟩
  have harc_disj : ∀ p₁ ∈ I, ∀ p₂ ∈ I, p₁ ≠ p₂ → Disjoint (arc p₁) (arc p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have hd1 : (p₁.1 : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp hp₁.1.2
    have hd2 : (p₂.1 : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp hp₂.1.2
    have hd1pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast hp₁.1.1
    have hd2pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast hp₂.1.1
    have hsep : 2 * δ < |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by
      have hcross_ne : (p₁.2 : ℤ) * (p₂.1 : ℤ) ≠ (p₂.2 : ℤ) * (p₁.1 : ℤ) := by
        intro heq
        have hnat : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast heq
        have hdvd1 : p₁.1 ∣ p₂.1 := hp₁.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
        have hdvd2 : p₂.1 ∣ p₁.1 := hp₂.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
        have hdeq : p₁.1 = p₂.1 := Nat.dvd_antisymm hdvd1 hdvd2
        have haeq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁.1) (by rw [← hdeq] at hnat; exact hnat)
        apply hne
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at hdeq haeq ⊢
        exact ⟨hdeq, haeq⟩
      have hge1 : (1 : ℝ) ≤ |((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)| := by
        have hneZ : (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) ≠ 0 := sub_ne_zero.mpr hcross_ne
        have hZ : (1 : ℤ) ≤ |(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| := Int.one_le_abs hneZ
        exact_mod_cast hZ
      have hdiff_eq : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| =
          |((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
        rw [div_sub_div _ _ hd1pos.ne' hd2pos.ne', abs_div, abs_of_pos (mul_pos hd1pos hd2pos)]
        push_cast; ring_nf
      rw [hdiff_eq]
      have h1 : 1 / Q₀ ^ 2 ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
        rw [one_div_le_one_div (by positivity) (mul_pos hd1pos hd2pos)]
        nlinarith
      have h2 : 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) ≤
          |((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
        div_le_div_of_nonneg_right hge1 (mul_pos hd1pos hd2pos).le
      have h3 : 2 * δ < 1 / Q₀ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    rw [Set.disjoint_left]
    intro θ hθ1 hθ2
    rw [Set.mem_Icc] at hθ1 hθ2
    have h1 : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ 2 * δ := by
      rw [abs_le]; constructor <;> linarith
    linarith
  -- Characterize g θ on (-δ, 1 - δ) as ∑ p ∈ I, (arc p).indicator F θ
  have hchar : ∀ θ ∈ Set.Ioo (-δ) (1 - δ),
      g θ = ∑ p ∈ I, (arc p).indicator F θ := by
    intro θ hθ
    by_cases hm : θ ∈ majorArcs X Q₀ Q₁
    · rcases hm with ⟨d, a, hd1, hdQ₀, hcop, habs⟩
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have h2δ_lt : 2 * δ < 1 / (d : ℝ) := by
        have h1 : 1 / Q₀ ^ 2 ≤ 1 / (d : ℝ) := by
          rw [one_div_le_one_div (by positivity) hdpos]; nlinarith
        have h2 : 2 * δ < 1 / Q₀ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      have ha_lo : -1 / (d : ℝ) < (a : ℝ) / (d : ℝ) := by
        have h1 : -1 / (d : ℝ) = -(1 / (d : ℝ)) := by ring
        have := (abs_le.mp habs).2; linarith [hθ.1]
      have ha_hi : (a : ℝ) / (d : ℝ) < 1 := by
        have := (abs_le.mp habs).1; linarith [hθ.2]
      have ha_ge0 : (0 : ℤ) ≤ a := by
        have h1 : (-1 : ℝ) < (a : ℝ) := by
          have := (div_lt_div_iff_of_pos_right hdpos).mp ha_lo; linarith
        have hZ : (-1 : ℤ) < a := by exact_mod_cast h1
        omega
      have ha_lt_d : a < (d : ℤ) := by
        have h1 : (a : ℝ) < (d : ℝ) := (div_lt_one hdpos).mp ha_hi
        exact_mod_cast h1
      let p₀ : Σ _ : ℕ, ℕ := ⟨d, a.toNat⟩
      have hp₀_mem : p₀ ∈ I := by
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_ge0
        dsimp only [p₀]
        refine ⟨⟨hd1, Nat.le_floor hdQ₀⟩, by omega, ?_⟩
        have hna : a.toNat = a.natAbs := by omega
        rw [hna]; exact hcop
      have hθ_arc : θ ∈ arc p₀ := by
        dsimp [arc, p₀]
        have ha_eq : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha_ge0
        rw [ha_eq, Set.mem_Icc]
        have := abs_le.mp habs
        exact ⟨by linarith, by linarith⟩
      dsimp [g]
      rw [ite_eq_left_iff.mpr fun hc => (hc ⟨d, a, hd1, hdQ₀, hcop, habs⟩).elim]
      rw [Finset.sum_eq_single p₀]
      · exact (Set.indicator_of_mem hθ_arc F).symm
      · intro p hp hne
        have hnot : θ ∉ arc p := Set.disjoint_left.mp (harc_disj p₀ hp₀_mem p hp hne.symm) hθ_arc
        exact Set.indicator_of_notMem hnot F
      · intro hnot; exact (hnot hp₀_mem).elim
    · dsimp [g]; rw [ite_eq_right_iff.mpr fun h => (hm h).elim]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : θ ∉ arc p := by
        intro hmem
        apply hm
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
        have hdQ₀ : (p.1 : ℝ) ≤ Q₀ := (Nat.le_floor_iff (by linarith)).mp hp.1.2
        refine ⟨p.1, (p.2 : ℤ), hp.1.1, hdQ₀, by simpa using hp.2.2, ?_⟩
        rw [Set.mem_Icc] at hmem
        rw [abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
      exact Set.indicator_of_notMem hnot F
  -- Integrate over Set.Ioc (-δ) (1 - δ) and convert each indicator integral
  have hle_dom : -δ ≤ 1 - δ := by linarith
  rw [intervalIntegral.integral_of_le hle_dom]
  have h_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-δ) (1 - δ))),
      g θ = ∑ p ∈ I, (arc p).indicator F θ := by
    have hlt_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-δ) (1 - δ))), θ ≠ 1 - δ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hnull : volume ({1 - δ} : Set ℝ) = 0 := volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ _
      exact hθ
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hlt_ae] with θ hθ hne
    exact hchar θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  rw [MeasureTheory.integral_congr_ae h_ae]
  have hind_int : ∀ p ∈ I, IntegrableOn ((arc p).indicator F) (Set.Ioc (-δ) (1 - δ)) volume := by
    intro p _
    exact (hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Icc
  have hsum_int : (IntegrableOn (fun θ => ∑ p ∈ I, (arc p).indicator F θ) (Set.Ioc (-δ) (1 - δ)) volume) ∧
      (∫ θ in Set.Ioc (-δ) (1 - δ), ∑ p ∈ I, (arc p).indicator F θ =
      ∑ p ∈ I, ∫ θ in Set.Ioc (-δ) (1 - δ), (arc p).indicator F θ) := by
    revert hind_int
    refine Finset.induction_on I (by intro _; exact ⟨by simp [IntegrableOn], by simp⟩) fun a s ha ih h_int => ?_
    obtain ⟨ih_i, ih_eq⟩ := ih fun p hp => h_int p (Finset.mem_insert_of_mem hp)
    have ha_i := h_int a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_i.add ih_i, by rw [MeasureTheory.integral_add ha_i ih_i, ih_eq]⟩
  rw [hsum_int.2]
  have heval_arc : ∀ p ∈ I,
      ∫ θ in Set.Ioc (-δ) (1 - δ), (arc p).indicator F θ =
      ∫ η in (-δ)..δ, F ((p.2 : ℝ) / (p.1 : ℝ) + η) := by
    intro p hp
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc (-δ) (1 - δ) ∩ arc p =ᵐ[volume] Set.Ioc ((p.2 : ℝ) / (p.1 : ℝ) - δ) ((p.2 : ℝ) / (p.1 : ℝ) + δ) := by
      have hsub := harc_sub p hp
      have h1 : Set.Icc (-δ) (1 - δ) ∩ arc p = arc p := Set.inter_eq_right.mpr hsub
      have hIoc_Icc : (Set.Ioc (-δ) (1 - δ) : Set ℝ) =ᵐ[volume] Set.Icc (-δ) (1 - δ) := MeasureTheory.Ioc_ae_eq_Icc
      have h2 : (Set.Ioc (-δ) (1 - δ) ∩ arc p : Set ℝ) =ᵐ[volume] (Set.Icc (-δ) (1 - δ) ∩ arc p : Set ℝ) :=
        hIoc_Icc.inter (MeasureTheory.ae_eq_set.mpr ⟨by simp, by simp⟩)
      rw [h1] at h2
      exact h2.trans MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [MeasureTheory.setIntegral_congr_set hinter, ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_left F ((p.2 : ℝ) / (p.1 : ℝ)) (a := -δ) (b := δ)
    rw [show (p.2 : ℝ) / (p.1 : ℝ) + (-δ) = (p.2 : ℝ) / (p.1 : ℝ) - δ by ring] at hcomp
    exact hcomp.symm
  rw [Finset.sum_congr rfl heval_arc]
  dsimp [I, δ]
  exact Finset.sum_sigma _ _ _

/-! ### Step M2–M3: Ramanujan symmetry, `W_d` Parseval L² bound, and exact full integral -/

/-- Symmetry of the Ramanujan sum: `∑_{(a,d)=1} ee(-a N / d) = cd d N`. -/
lemma cd_neg_eq_cd (d N : ℕ) (hd : 1 ≤ d) :
    ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
      ee (-(a : ℝ) * (N : ℝ) / (d : ℝ)) =
    ∑ a ∈ Finset.range d, if Nat.Coprime a d then
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => (d - a) % d) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simpa [Nat.mod_self] using ha.2
    · have hlt : d - a < d := by omega
      rw [Nat.mod_eq_of_lt hlt]
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 : p ∣ d - a := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpa : p ∣ a := by
        have hsum : d - a + a = d := by omega
        exact (Nat.dvd_add_right hp1).mp (hsum.symm ▸ hp2)
      have hpgcd : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hp2
      rw [ha.2.gcd_eq_one] at hpgcd
      exact hp.not_dvd_one hpgcd
  · intro a₁ h₁ a₂ h₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂
    by_cases h01 : a₁ = 0 <;> by_cases h02 : a₂ = 0
    · omega
    · rw [h01, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [h02, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨(d - b) % d, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      by_cases hb0 : b = 0
      · subst hb0; simpa [Nat.mod_self] using hb.2
      · rw [Nat.mod_eq_of_lt (by omega)]
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp1 : p ∣ d - b := dvd_trans hpd (Nat.gcd_dvd_left _ _)
        have hp2 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_right _ _)
        have hpb : p ∣ b := (Nat.dvd_add_right hp1).mp ((show d - b + b = d by omega).symm ▸ hp2)
        have hpgcd : p ∣ Nat.gcd b d := Nat.dvd_gcd hpb hp2
        rw [hb.2.gcd_eq_one] at hpgcd
        exact hp.not_dvd_one hpgcd
    · by_cases hb0 : b = 0
      · subst hb0; simp [Nat.mod_self]
      · have hlt : d - b < d := by omega
        rw [Nat.mod_eq_of_lt hlt, show d - (d - b) = b by omega, Nat.mod_eq_of_lt hb.1]
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have hce : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((((d - a) % d) * N : ℕ) : ℂ)) / (d : ℂ)) =
        ee ((((d - a) % d : ℕ) : ℝ) * (N : ℝ) / (d : ℝ)) := by
      unfold ee; congr 1; push_cast; ring
    rw [hce]
    by_cases ha0 : a = 0
    · subst ha0; simp [Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hcast : ((d - a : ℕ) : ℝ) = (d : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ d)]
      rw [hcast]
      have hrew : ((d : ℝ) - (a : ℝ)) * (N : ℝ) / (d : ℝ) =
          -(a : ℝ) * (N : ℝ) / (d : ℝ) + ((N : ℤ) : ℝ) := by
        push_cast; field_simp [hdR]; ring
      rw [hrew, ee_add_int]

/-- Weighted sum `W_d(η) = ∑_{e ∈ E_set} (μ(d/gcd d e)/φ(d/gcd d e)) * V_Q(e, e η)`. -/
def W_d (X : ℕ) (Y_sm : ℝ) (j : ℕ) (sqfree : Bool) (d : ℕ) (η : ℝ) : ℂ :=
  ∑ e ∈ E_set X Y_sm j sqfree,
    (((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
      (Nat.totient (d / Nat.gcd d e) : ℂ)) * V_Q X Y_sm e ((e : ℝ) * η)

lemma continuous_W_d (X j d : ℕ) (Y_sm : ℝ) (sqfree : Bool) : Continuous (W_d X Y_sm j sqfree d) := by
  unfold W_d V_Q
  refine continuous_sum_helper _ _ fun e _ => (continuous_sum_helper _ _ fun n _ => ?_).const_mul _
  exact ((continuous_ee_mul ((e : ℝ) * (n : ℝ))).const_mul _).congr fun η => by congr 1; ring

lemma continuous_V_total (M₀ R_tent : ℕ) : Continuous (V_total M₀ R_tent) := by
  unfold V_total V_tent
  refine continuous_sum_helper _ _ fun r _ => continuous_sum_helper _ _ fun n _ => ?_
  exact ((continuous_ee_mul (n : ℝ)).const_mul _).congr fun η => by rw [mul_comm η (n : ℝ)]

/-- Parseval L² bound for `W_d`: `∫_{-1/2}^{1/2} ‖W_d η‖^2 dη ≤ 2 * X * (1 + log(2 X))^3`. -/
lemma W_d_L2_bound {X j d : ℕ} {Y_sm : ℝ} {sqfree : Bool}
    (hX : 1 ≤ X) (hY : 3 ≤ Y_sm) (hd : 1 ≤ d) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖W_d X Y_sm j sqfree d η‖ ^ 2 ≤
      2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 3 := by
  -- Express W_d η as ∑_{m ∈ Icc 1 (2*X)} c m * ee (η * m)
  let c : ℕ → ℂ := fun m =>
    ∑ e ∈ (E_set X Y_sm j sqfree).filter (fun e => e ∣ m ∧ m / e ∈ Q_int X Y_sm e),
      (((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
        (Nat.totient (d / Nat.gcd d e) : ℂ)) * ((1 / Real.log ((m / e : ℕ) : ℝ) : ℝ) : ℂ)
  have hW_eq : ∀ η : ℝ, W_d X Y_sm j sqfree d η =
      ∑ m ∈ Finset.Icc 1 (2 * X), c m * ee ((m : ℝ) * η) := by
    intro η
    unfold W_d V_Q
    simp_rw [Finset.mul_sum]
    have hsig : ∑ e ∈ E_set X Y_sm j sqfree, ∑ n ∈ Q_int X Y_sm e,
          (((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
            (Nat.totient (d / Nat.gcd d e) : ℂ)) *
            (((1 / Real.log (n : ℝ) : ℝ) : ℂ) * ee ((e : ℝ) * η * (n : ℝ))) =
        ∑ p ∈ (E_set X Y_sm j sqfree).sigma (fun e => Q_int X Y_sm e),
          (((ArithmeticFunction.moebius (d / Nat.gcd d p.1) : ℤ) : ℂ) /
            (Nat.totient (d / Nat.gcd d p.1) : ℂ)) *
            ((1 / Real.log (p.2 : ℝ) : ℝ) : ℂ) * ee (((p.1 * p.2 : ℕ) : ℝ) * η) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun n _ => ?_
      have hee : ee ((e : ℝ) * η * (n : ℝ)) = ee (((e * n : ℕ) : ℝ) * η) := by congr 1; push_cast; ring
      rw [hee]; ring
    rw [hsig]
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (E_set X Y_sm j sqfree).sigma (fun e => Q_int X Y_sm e))
      (t := Finset.Icc 1 (2 * X)) (g := fun p => p.1 * p.2) (by
        intro p hp
        rw [Finset.mem_sigma] at hp
        have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1
        have hn1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1
        have hnle : p.2 ≤ 2 * X / p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).2
        rw [Finset.mem_Icc]
        exact ⟨by nlinarith, (Nat.mul_le_mul_left p.1 hnle).trans (Nat.mul_div_le (2 * X) p.1)⟩)
      (fun p => (((ArithmeticFunction.moebius (d / Nat.gcd d p.1) : ℤ) : ℂ) /
            (Nat.totient (d / Nat.gcd d p.1) : ℂ)) *
            ((1 / Real.log (p.2 : ℝ) : ℝ) : ℂ) * ee (((p.1 * p.2 : ℕ) : ℝ) * η))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [c]; rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_sigma] at hp
      have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1.1).1).1
      rw [Finset.mem_filter]
      refine ⟨hp.1.1, ⟨p.2, hp.2.symm⟩, ?_⟩
      rw [← hp.2, Nat.mul_div_cancel_left p.2 (by omega)]; exact hp.1.2
    · intro p₁ h₁ p₂ h₂ heq
      rw [Finset.mem_filter, Finset.mem_sigma] at h₁ h₂
      have he1 : 1 ≤ p₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁.1.1).1).1
      have hn_eq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁.1)
        (by have h2' : p₁.1 * p₂.2 = m := by rw [heq]; exact h₂.2
            exact h₁.2.trans h2'.symm)
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq hn_eq ⊢
      exact ⟨heq, hn_eq⟩
    · intro e he
      rw [Finset.mem_filter] at he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he.1).1).1
      refine ⟨⟨e, m / e⟩, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_sigma]
      exact ⟨⟨he.1, he.2.2⟩, Nat.mul_div_cancel' he.2.1⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_sigma] at hp
      have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1.1).1).1
      rw [hp.2, ← hp.2, Nat.mul_div_cancel_left p.2 (by omega)]
  have hc_bd : ∀ m ∈ Finset.Icc 1 (2 * X), ‖c m‖ ≤ (m.divisors.card : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    dsimp [c]
    calc ‖_‖ ≤ ∑ e ∈ (E_set X Y_sm j sqfree).filter (fun e => e ∣ m ∧ m / e ∈ Q_int X Y_sm e),
          ‖(((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
              (Nat.totient (d / Nat.gcd d e) : ℂ)) * ((1 / Real.log ((m / e : ℕ) : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ (E_set X Y_sm j sqfree).filter (fun e => e ∣ m ∧ m / e ∈ Q_int X Y_sm e), (1 : ℝ) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [Finset.mem_filter] at he
          have hde_pos : 0 < d / Nat.gcd d e := Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))
          have hnorm1 : ‖(((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
              (Nat.totient (d / Nat.gcd d e) : ℂ))‖ ≤ 1 := by
            rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
            have hμ1 : |(ArithmeticFunction.moebius (d / Nat.gcd d e) : ℝ)| ≤ 1 := by
              by_cases hs : Squarefree (d / Nat.gcd d e)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
            have hphi1 : (1 : ℝ) ≤ (Nat.totient (d / Nat.gcd d e) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hde_pos
            exact div_le_one_of_le₀ (hμ1.trans hphi1) (by positivity)
          have hqgt : Y_sm < ((m / e : ℕ) : ℝ) := (Finset.mem_filter.mp he.2.2).2.2
          have hlog1 : (1 : ℝ) ≤ Real.log ((m / e : ℕ) : ℝ) := by
            have he1 : Real.exp 1 ≤ ((m / e : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
          have hnorm2 : ‖((1 / Real.log ((m / e : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact div_le_one_of_le₀ hlog1 (by linarith)
          rw [norm_mul]
          exact mul_le_one₀ hnorm1 (norm_nonneg _) hnorm2
      _ = (((E_set X Y_sm j sqfree).filter (fun e => e ∣ m ∧ m / e ∈ Q_int X Y_sm e)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (m.divisors.card : ℝ) := by
          have hsub : (E_set X Y_sm j sqfree).filter (fun e => e ∣ m ∧ m / e ∈ Q_int X Y_sm e) ⊆ m.divisors := by
            intro e he; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.1, by omega⟩
          exact_mod_cast Finset.card_le_card hsub
  let I : Finset ℤ := (Finset.Icc 1 (2 * X)).image Int.ofNat
  let cZ : ℤ → ℂ := fun k => c k.toNat
  have hP := parseval_trig_poly_symm (I := I) cZ
  have hW_eqZ : ∀ η : ℝ, W_d X Y_sm j sqfree d η = ∑ k ∈ I, cZ k * ee ((k : ℝ) * η) := by
    intro η; rw [hW_eq η]; dsimp [I, cZ]
    rw [Finset.sum_image (fun x _ y _ h => Int.ofNat.inj h)]
    simp
  have hP' : ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖W_d X Y_sm j sqfree d η‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 (2 * X), ‖c m‖ ^ 2 := by
    have hneg : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by ring
    rw [hneg]; simp_rw [hW_eqZ]; rw [hP]; dsimp [I, cZ]
    rw [Finset.sum_image (fun x _ y _ h => Int.ofNat.inj h)]
    simp
  rw [hP']
  calc ∑ m ∈ Finset.Icc 1 (2 * X), ‖c m‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 (2 * X), ((m.divisors.card : ℝ) ^ 2) :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hc_bd m hm) 2
    _ ≤ ((2 * X : ℕ) : ℝ) * (1 + Real.log ((2 * X : ℕ) : ℝ)) ^ 3 := sum_divisors_sq_le (2 * X) (by omega)
    _ = 2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 3 := by push_cast; ring

/-- Tail integral bound for `V_total * W_d` over `{Q₁ / X ≤ |η| ≤ 1 / 2}`. -/
lemma tail_integral_V_total_W_d_le {X M₀ R_tent j d N : ℕ} {Y_sm Q₁ : ℝ} {sqfree : Bool}
    (hX : 1 ≤ X) (hM₀ : 1 ≤ M₀) (hY : 3 ≤ Y_sm) (hd : 1 ≤ d)
    (hQ₁ : 1 ≤ Q₁) (hQ₁half : Q₁ / (X : ℝ) ≤ 1 / 2) :
    ‖∫ η in (-(1 / 2 : ℝ))..(-(Q₁ / (X : ℝ))), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)‖ +
    ‖∫ η in (Q₁ / (X : ℝ))..(1 / 2 : ℝ), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)‖ ≤
      4 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
  let t : ℝ := Q₁ / (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have htpos : 0 < t := by dsimp [t]; positivity
  have hthalf : t ≤ 1 / 2 := hQ₁half
  have hcV : Continuous (V_total M₀ R_tent) := continuous_V_total M₀ R_tent
  have hcW : Continuous (fun η => W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)) :=
    (continuous_W_d X j d Y_sm sqfree).mul (continuous_ee_mul (-(N : ℝ)))
  -- Bound ‖V_total η‖^2 ≤ (R_tent + 1)^2 / η^2 on t ≤ |η| ≤ 1/2
  have hV_pt : ∀ η : ℝ, t ≤ |η| → |η| ≤ 1 / 2 →
      ‖V_total M₀ R_tent η‖ ^ 2 ≤ ((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / η ^ 2) := by
    intro η hlo hhi
    unfold V_total
    have h1 : ‖∑ r ∈ Finset.range (R_tent + 1), V_tent (2 ^ r * M₀) η‖ ≤
        ((R_tent + 1 : ℕ) : ℝ) * (1 / |η|) := by
      calc _ ≤ ∑ r ∈ Finset.range (R_tent + 1), ‖V_tent (2 ^ r * M₀) η‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range (R_tent + 1), (1 / |η|) :=
            Finset.sum_le_sum fun r _ => norm_V_tent_le (Nat.mul_pos (pow_pos (by norm_num) r) (by omega))
              (lt_of_lt_of_le htpos hlo) hhi
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, div_pow, one_pow, sq_abs] at h2
    exact h2
  have hV_right : ∫ η in t..(1 / 2 : ℝ), ‖V_total M₀ R_tent η‖ ^ 2 ≤
      ((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / t) := by
    have hcont_inv : ContinuousOn (fun η : ℝ => ((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / η ^ 2)) (Set.uIcc t (1 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le hthalf]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_)
      intro η hη; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le htpos hη.1))
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hthalf ((hcV.norm.pow 2).intervalIntegrable _ _)
      hcont_inv.intervalIntegrable (fun η hη => hV_pt η (by rw [abs_of_pos (lt_of_lt_of_le htpos hη.1)]; exact hη.1)
        (by rw [abs_of_pos (lt_of_lt_of_le htpos hη.1)]; exact hη.2))
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_inv_sq_tail htpos hthalf) (sq_nonneg _))
  have hV_left : ∫ η in (-(1 / 2 : ℝ))..(-t), ‖V_total M₀ R_tent η‖ ^ 2 ≤
      ((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / t) := by
    have hcont_inv : ContinuousOn (fun η : ℝ => ((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / η ^ 2)) (Set.uIcc (-(1 / 2 : ℝ)) (-t)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_)
      intro η hη; exact pow_ne_zero 2 (ne_of_lt (lt_of_le_of_lt hη.2 (by linarith)))
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith) ((hcV.norm.pow 2).intervalIntegrable _ _)
      hcont_inv.intervalIntegrable (fun η hη => hV_pt η
        (by rw [abs_of_neg (lt_of_le_of_lt hη.2 (by linarith))]; linarith [hη.2])
        (by rw [abs_of_neg (lt_of_le_of_lt hη.2 (by linarith))]; linarith [hη.1]))
    rw [intervalIntegral.integral_const_mul] at h1
    have hsymm : ∫ η in (-(1 / 2 : ℝ))..(-t), (1 / η ^ 2) = ∫ η in t..(1 / 2 : ℝ), (1 / η ^ 2) := by
      have h := (intervalIntegral.integral_comp_neg (fun η : ℝ => 1 / η ^ 2) (a := t) (b := 1 / 2)).symm
      simpa [neg_sq] using h
    rw [hsymm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_inv_sq_tail htpos hthalf) (sq_nonneg _))
  -- Bound ∫ ‖W_d * ee‖^2 on subintervals by full [-1/2, 1/2] integral
  have hW_full := W_d_L2_bound (X := X) (j := j) (d := d) (Y_sm := Y_sm) (sqfree := sqfree) hX hY hd
  have hW_sub : ∀ u v : ℝ, -(1 / 2 : ℝ) ≤ u → u ≤ v → v ≤ 1 / 2 →
      ∫ η in u..v, ‖W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)‖ ^ 2 ≤
      2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 3 := by
    intro u v hu huv hv
    have hnorm : ∀ η : ℝ, ‖W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)‖ ^ 2 = ‖W_d X Y_sm j sqfree d η‖ ^ 2 := by
      intro η; rw [norm_mul, norm_ee, mul_one]
    simp_rw [hnorm]
    have hc : Continuous (fun η : ℝ => ‖W_d X Y_sm j sqfree d η‖ ^ 2) :=
      (continuous_W_d X j d Y_sm sqfree).norm.pow 2
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-(1 / 2 : ℝ)) u) (hc.intervalIntegrable u v)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-(1 / 2 : ℝ)) v) (hc.intervalIntegrable v (1 / 2 : ℝ))).symm
    have hnn1 : 0 ≤ ∫ η in (-(1 / 2 : ℝ))..u, ‖W_d X Y_sm j sqfree d η‖ ^ 2 :=
      intervalIntegral.integral_nonneg hu (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∫ η in v..(1 / 2 : ℝ), ‖W_d X Y_sm j sqfree d η‖ ^ 2 :=
      intervalIntegral.integral_nonneg hv (fun _ _ => sq_nonneg _)
    linarith
  -- Apply Cauchy-Schwarz on both tails
  have hL := norm_intervalIntegral_mul_le_sqrt (by linarith : -(1 / 2 : ℝ) ≤ -t) hcV hcW
  have hR := norm_intervalIntegral_mul_le_sqrt hthalf hcV hcW
  have hprod_bd : Real.sqrt (((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / t)) *
        Real.sqrt (2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 3) ≤
      2 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
    have hlog1 : (1 : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
      have : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
      linarith
    have hpow34 : (1 + Real.log (2 * (X : ℝ))) ^ 3 ≤ (1 + Real.log (2 * (X : ℝ))) ^ 4 := by
      have hsq : 0 ≤ (1 + Real.log (2 * (X : ℝ))) ^ 3 := by positivity
      nlinarith
    have h1 : Real.sqrt (((R_tent + 1 : ℕ) : ℝ) ^ 2 * (1 / t)) *
          Real.sqrt (2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 3) ≤
        Real.sqrt (((R_tent + 1 : ℕ) : ℝ) ^ 2 * ((X : ℝ) / Q₁)) *
          Real.sqrt (4 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 4) := by
      have hinvt : 1 / t = (X : ℝ) / Q₁ := by dsimp [t]; field_simp [hXpos.ne', (show Q₁ ≠ 0 by linarith)]
      rw [hinvt]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      have h1' := mul_le_mul_of_nonneg_left hpow34 (by positivity : (0 : ℝ) ≤ 2 * (X : ℝ))
      have h2' : 0 ≤ (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 4 := by positivity
      linarith
    have h2 : Real.sqrt (((R_tent + 1 : ℕ) : ℝ) ^ 2 * ((X : ℝ) / Q₁)) *
          Real.sqrt (4 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 4) =
        2 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsq_in : ((R_tent + 1 : ℕ) : ℝ) ^ 2 * ((X : ℝ) / Q₁) *
            (4 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 4) =
          (2 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by linarith)]
        ring
      rw [hsq_in, Real.sqrt_sq (by positivity)]
    linarith
  have hL_bd : ‖∫ η in (-(1 / 2 : ℝ))..(-t), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)‖ ≤
      2 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
    have hrew : ∀ η, V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η) =
        V_total M₀ R_tent η * (W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)) := fun _ => mul_assoc _ _ _
    simp_rw [hrew]
    exact (hL.trans (mul_le_mul (Real.sqrt_le_sqrt hV_left)
      (Real.sqrt_le_sqrt (hW_sub _ _ le_rfl (by linarith) (by linarith)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans hprod_bd
  have hR_bd : ‖∫ η in t..(1 / 2 : ℝ), V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)‖ ≤
      2 * ((R_tent + 1 : ℕ) : ℝ) * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 / Real.sqrt Q₁ := by
    have hrew : ∀ η, V_total M₀ R_tent η * W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η) =
        V_total M₀ R_tent η * (W_d X Y_sm j sqfree d η * ee (-(N : ℝ) * η)) := fun _ => mul_assoc _ _ _
    simp_rw [hrew]
    exact (hR.trans (mul_le_mul (Real.sqrt_le_sqrt hV_right)
      (Real.sqrt_le_sqrt (hW_sub _ _ (by linarith) hthalf le_rfl))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans hprod_bd
  dsimp only [t] at hL_bd hR_bd
  exact (add_le_add hL_bd hR_bd).trans (le_of_eq (by ring))

set_option maxHeartbeats 800000 in
/-- Exact Fourier evaluation of `∫_{-1/2}^{1/2} V_total(η) * V_Q(e, e η) * ee(-N η) dη`. -/
lemma eval_full_integral_V_total_V_Q {X M₀ R_tent e N : ℕ} {Y_sm : ℝ}
    (hNX : N ≤ 2 * X) (hcov : 2 * X ≤ 4 * (2 ^ R_tent * M₀)) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        V_total M₀ R_tent η * V_Q X Y_sm e ((e : ℝ) * η) * ee (-(N : ℝ) * η) =
      ∑ n ∈ (Q_int X Y_sm e).filter (fun n => e * n < N),
        ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  let Mmax : ℕ := 4 * (2 ^ R_tent * M₀)
  have hVtot_eq : ∀ η : ℝ, V_total M₀ R_tent η =
      ∑ k ∈ Finset.Icc 1 Mmax, (phiTotal M₀ R_tent k : ℂ) * ee (η * (k : ℝ)) := by
    intro η
    unfold V_total V_tent phiTotal
    have h1 : ∀ r ∈ Finset.range (R_tent + 1),
        ∑ k ∈ Finset.Icc 1 (4 * (2 ^ r * M₀)), (tent (2 ^ r * M₀) k : ℂ) * ee (η * (k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 Mmax, (tent (2 ^ r * M₀) k : ℂ) * ee (η * (k : ℝ)) := by
      intro r hr; rw [Finset.mem_range] at hr
      have hpow : 2 ^ r ≤ 2 ^ R_tent := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : Finset.Icc 1 (4 * (2 ^ r * M₀)) ⊆ Finset.Icc 1 Mmax :=
        Finset.Icc_subset_Icc_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M₀ hpow))
      refine Finset.sum_subset hsub fun k hk hnot => ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [tent_eq_zero_of_ge _ k (by omega)]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
  have hexp : ∀ η : ℝ, V_total M₀ R_tent η * V_Q X Y_sm e ((e : ℝ) * η) * ee (-(N : ℝ) * η) =
      ∑ n ∈ Q_int X Y_sm e, ∑ k ∈ Finset.Icc 1 Mmax,
        ((phiTotal M₀ R_tent k / Real.log (n : ℝ) : ℝ) : ℂ) *
          ee ((((k : ℤ) + ((e * n : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * η) := by
    intro η
    rw [hVtot_eq η]; unfold V_Q
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
    have hee : ee (η * (k : ℝ)) * ee ((e : ℝ) * η * (n : ℝ)) * ee (-(N : ℝ) * η) =
        ee ((((k : ℤ) + ((e * n : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * η) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    set ak : ℝ := phiTotal M₀ R_tent k
    set ln : ℝ := Real.log (n : ℝ)
    calc (ak : ℂ) * ee (η * (k : ℝ)) *
          (((1 / ln : ℝ) : ℂ) * ee ((e : ℝ) * η * (n : ℝ))) * ee (-(N : ℝ) * η)
        = ((ak / ln : ℝ) : ℂ) *
          (ee (η * (k : ℝ)) * ee ((e : ℝ) * η * (n : ℝ)) * ee (-(N : ℝ) * η)) := by push_cast; ring
      _ = _ := by rw [hee]
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum_helper (Q_int X Y_sm e) _ (fun n _ =>
    (continuous_sum_helper _ _ fun k _ => (continuous_ee_mul _).const_mul _).intervalIntegrable _ _)]
  have hinner : ∀ n ∈ Q_int X Y_sm e,
      (∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ∑ k ∈ Finset.Icc 1 Mmax,
          ((phiTotal M₀ R_tent k / Real.log (n : ℝ) : ℝ) : ℂ) *
            ee ((((k : ℤ) + ((e * n : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * η)) =
      if e * n < N then ((phiTotal M₀ R_tent (N - e * n) / Real.log (n : ℝ) : ℝ) : ℂ) else 0 := by
    intro n _
    rw [intervalIntegral_finset_sum_helper (Finset.Icc 1 Mmax) _ (fun k _ =>
      ((continuous_ee_mul _).const_mul _).intervalIntegrable _ _)]
    have hterm : ∀ k ∈ Finset.Icc 1 Mmax,
        (∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          ((phiTotal M₀ R_tent k / Real.log (n : ℝ) : ℝ) : ℂ) *
            ee ((((k : ℤ) + ((e * n : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * η)) =
        if k + e * n = N then ((phiTotal M₀ R_tent k / Real.log (n : ℝ) : ℝ) : ℂ) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, show -(1 / 2 : ℝ) = -1 / 2 by norm_num, integral_ee_int_symm]
      have hiff : ((k : ℤ) + ((e * n : ℕ) : ℤ) - (N : ℤ) = 0) ↔ k + e * n = N := by omega
      split_ifs with h1 h2 h2
      · rw [mul_one]
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : e * n < N
    · rw [ite_eq_left_iff.mpr fun hc => (hc hlt).elim]
      have hmem : N - e * n ∈ Finset.Icc 1 Mmax := by rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (N - e * n)]
      · rw [ite_eq_left_iff.mpr fun hc => (hc (by omega)).elim]
      · intro k _ hne; exact ite_eq_right_iff.mpr fun h => (hne (by omega)).elim
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right_iff.mpr fun h => (hlt h).elim]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact ite_eq_right_iff.mpr fun h => by omega
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]


end
end KcOmegaVeryShortAsymptotic.MajorArcs
