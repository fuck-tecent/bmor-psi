import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareySingularSeries
import Conjectures.Goldbach.KcDeviationSmallPrimeExistence.A

/-!
K-C Prop 3W (small prime existence) under GRH (a theorem here: LFunction_eq_zero_re from Main).

Route: smoothed circle method with the short variable as the minor-arc variable.
* kA H = sum of kw t e(t a) over t in [1, H] (H = floor N^theta), minor arcs from
  VinogradovPolylogMinorSaving at level P = (Nat.log 2 (H+2))^20.
* kY X = sum of W(n/X) kw n e(n a) over [1, X], X = 4 floor N, W a smooth bump equal to 1 on
  [11/50, 39/50]; the model kYr replaces kw by the Ramanujan truncation krho P.
* Bessel: the mean square over n of (R(n) - M(n)) is at most the integral of |kA|^2 |kY - kYr|^2,
  which is O(X H^2 / log X) (minor arcs: Vinogradov; major arcs: SingleNGallagherMajorArcGrh).
* M(n) = H * kSp P n + small (GRH progressions), and kSp P n (= truncatedSingular) is at least
  S(n)/4 outside O(N / z) even n, z = Nat.log 4 P, which is of size loglog N.
-/

open Finset

noncomputable section

namespace KcSpe

-- @@ variance

theorem variance_kee_cont : Continuous kee := by
  unfold kee; fun_prop

theorem variance_norm_kee (x : ℝ) : ‖kee x‖ = 1 := by
  unfold kee; exact Complex.norm_exp_ofReal_mul_I _

theorem variance_kee_mul_conj (x y : ℝ) : kee x * (starRingEnd ℂ) (kee y) = kee (x - y) := by
  unfold kee
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem variance_kee_shift (x : ℝ) (n : ℕ) : kee ((n : ℝ) * (1 + x)) = kee ((n : ℝ) * x) := by
  unfold kee
  have : (((2 * Real.pi * ((n : ℝ) * (1 + x)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem variance_int_kee (k : ℤ) :
    ∫ α in (0 : ℝ)..1, kee ((k : ℝ) * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [kee]
  · have hc : (2 * Real.pi * k * Complex.I : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have h1 : ∀ α : ℝ, kee ((k : ℝ) * α) = Complex.exp ((2 * Real.pi * k * Complex.I : ℂ) * α) := by
      intro α; unfold kee; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp ((2 * Real.pi * k * Complex.I : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h2]; simp

theorem variance_parseval (S : Finset ℕ) (c : ℕ → ℂ) :
    ∫ α in (0 : ℝ)..1, ‖∑ n ∈ S, c n * kee ((n : ℝ) * α)‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h1 : ∀ α : ℝ, (((‖∑ n ∈ S, c n * kee ((n : ℝ) * α)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, (c n * (starRingEnd ℂ) (c m)) * kee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro m _
    rw [map_mul]
    have := variance_kee_mul_conj ((n : ℝ) * α) ((m : ℝ) * α)
    have h3 : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α = (n : ℝ) * α - (m : ℝ) * α := by push_cast; ring
    rw [h3, ← this]; ring
  simp_rw [h1]
  have hint : ∀ n m : ℕ, IntervalIntegrable (fun α : ℝ => (c n * (starRingEnd ℂ) (c m)) *
      kee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) MeasureTheory.volume 0 1 := by
    intro n m
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (variance_kee_cont.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_finsetSum (fun n _ => ?_)]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro n hn
    rw [intervalIntegral.integral_finsetSum (fun m _ => hint n m)]
    simp_rw [intervalIntegral.integral_const_mul, variance_int_kee]
    rw [Finset.sum_eq_single n]
    · simp only [sub_self, ite_true, mul_one]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro m _ hmn
      have : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
      simp [this]
    · intro h; exact absurd hn h
  · apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun m _ =>
      continuous_const.mul (variance_kee_cont.comp (continuous_const.mul continuous_id)))

theorem variance_kA_cont (H : ℕ) : Continuous (kA H) := by
  unfold kA
  exact continuous_finsetSum _ (fun t _ =>
    continuous_const.mul (variance_kee_cont.comp (continuous_const.mul continuous_id)))

theorem variance_kY_cont (X : ℕ) : Continuous (kY X) := by
  unfold kY
  exact continuous_finsetSum _ (fun t _ =>
    continuous_const.mul (variance_kee_cont.comp (continuous_const.mul continuous_id)))

theorem variance_kT_cont (X : ℕ) : Continuous (kT X) := by
  unfold kT
  exact continuous_finsetSum _ (fun t _ =>
    continuous_const.mul (variance_kee_cont.comp (continuous_const.mul continuous_id)))

theorem variance_kYr_cont (P X : ℕ) : Continuous (kYr P X) := by
  unfold kYr
  exact continuous_finsetSum _ (fun t _ =>
    continuous_const.mul (variance_kee_cont.comp (continuous_const.mul continuous_id)))

theorem variance_kY_shift (X : ℕ) (x : ℝ) : kY X (1 + x) = kY X x := by
  unfold kY
  apply Finset.sum_congr rfl; intro n _
  rw [variance_kee_shift]

theorem variance_kYr_shift (P X : ℕ) (x : ℝ) : kYr P X (1 + x) = kYr P X x := by
  unfold kYr
  apply Finset.sum_congr rfl; intro n _
  rw [variance_kee_shift]

theorem variance_kw_nonneg (n : ℕ) : 0 ≤ kw n := by
  unfold kw; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl 0

theorem variance_kA_le (H : ℕ) (α : ℝ) : ‖kA H α‖ ≤ Real.log 4 * (H : ℝ) := by
  unfold kA
  refine le_trans (norm_sum_le _ _) (le_trans (le_of_eq ?_) (cheb_sum H))
  apply Finset.sum_congr rfl; intro t _
  rw [norm_mul, variance_norm_kee, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (variance_kw_nonneg t)]

theorem variance_int_kA (H : ℕ) (hH : 1 ≤ H) :
    ∫ α in (0 : ℝ)..1, ‖kA H α‖ ^ 2 ≤ Real.log 4 * (H : ℝ) * Real.log (H : ℝ) := by
  have : ∀ α, kA H α = ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee ((t : ℝ) * α) := fun α => rfl
  simp_rw [this]
  rw [variance_parseval]
  refine le_trans (le_of_eq ?_) (cheb_sq H hH)
  apply Finset.sum_congr rfl; intro t _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem variance_int_kY (X : ℕ) (hX : 1 ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖kY X α‖ ^ 2 ≤ Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := by
  have : ∀ α, kY X α = ∑ n ∈ Icc 1 X, ((kWb ((n : ℝ) / (X : ℝ)) * kw n : ℝ) : ℂ) * kee ((n : ℝ) * α) :=
    fun α => rfl
  simp_rw [this]
  rw [variance_parseval]
  refine le_trans (Finset.sum_le_sum (fun n _ => ?_)) (cheb_sq X hX)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨_, h0, h1, _, _⟩ := kWb_props
  have a := h0 ((n : ℝ) / (X : ℝ))
  have b := h1 ((n : ℝ) / (X : ℝ))
  have c := variance_kw_nonneg n
  rw [mul_pow]
  have : kWb ((n : ℝ) / (X : ℝ)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (kw n)]

theorem variance_ind_le (F : ℝ → ℝ) (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) (c δ : ℝ)
    (hδ : 0 ≤ δ) :
    ∫ α in (0 : ℝ)..1, (Set.Icc (c - δ) (c + δ)).indicator F α ≤
      ∫ β in (-δ)..δ, F (c + β) := by
  rw [intervalIntegral.integral_comp_add_left F c,
    intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have he : c + -δ = c - δ := by ring
  rw [he, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.setIntegral_mono_set
  · exact hF.continuousOn.integrableOn_Icc
  · exact Filter.Eventually.of_forall (fun x => hF0 x)
  · exact Filter.Eventually.of_forall (fun x hx => hx.2)

theorem variance_ind_ii (F : ℝ → ℝ) (hF : Continuous F) (s : Set ℝ) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator F) MeasureTheory.volume 0 1 := by
  have h := hF.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  exact ⟨h.1.indicator hs, h.2.indicator hs⟩


theorem variance_D_cont (P X : ℕ) : Continuous (fun α => ‖kY X α - kYr P X α‖ ^ 2) :=
  ((variance_kY_cont X).sub (variance_kYr_cont P X)).norm.pow 2

theorem variance_arc_sum (P X q : ℕ) (δ E B : ℝ) (hq : 1 ≤ q) (hδ : 0 ≤ δ)
    (hδP : δ ≤ 1 / (2 * (P : ℝ) ^ 2))
    (hC2 : ∀ (a : ℕ) (β : ℝ), a ∈ Icc 1 q → Nat.Coprime a q → |β| ≤ 1 / (2 * (P : ℝ) ^ 2) →
      ‖kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ≤ E)
    (hC3 : ∫ β in (-δ)..δ, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2 ≤ B) :
    ∫ β in (-δ)..δ, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      2 * B + 4 * (q : ℝ) * δ * E ^ 2 := by
  set s := (Icc 1 q).filter (fun a => Nat.Coprime a q) with hs
  have hcard : (s.card : ℝ) ≤ q := by
    have : s.card ≤ (Icc 1 q).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : s.card ≤ q)
  have hE : 0 ≤ E := by
    have h := hC2 1 0 (by simp [Finset.mem_Icc]; omega) (Nat.coprime_one_left q)
      (by rw [abs_zero]; positivity)
    exact le_trans (norm_nonneg _) h
  have hcontA : Continuous (fun β : ℝ => ∑ a ∈ s,
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) :=
    continuous_finsetSum _ (fun a _ =>
      (((variance_kY_cont X).comp (continuous_const.add continuous_id)).sub
        ((variance_kYr_cont P X).comp (continuous_const.add continuous_id))).norm.pow 2)
  have hcontB : Continuous (fun β : ℝ => ∑ a ∈ s,
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2) :=
    continuous_finsetSum _ (fun a _ =>
      (((variance_kY_cont X).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul (variance_kT_cont X))).norm.pow 2)
  have hpt : ∀ β ∈ Set.Icc (-δ) δ, (∑ a ∈ s,
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
      2 * (∑ a ∈ s, ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2) + 2 * (q : ℝ) * E ^ 2 := by
    intro β hβ
    have hb : |β| ≤ 1 / (2 * (P : ℝ) ^ 2) := le_trans (abs_le.mpr ⟨hβ.1, hβ.2⟩) hδP
    have h1 : ∀ a ∈ s, ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        2 * ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2 + 2 * E ^ 2 := by
      intro a ha
      rw [hs, Finset.mem_filter] at ha
      have hk := hC2 a β ha.1 ha.2 hb
      have heq : kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β) =
          (kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β) -
            (kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β) := by ring
      rw [heq]
      have ht := norm_sub_le (kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β)
        (kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β)
      have n1 := norm_nonneg (kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β - (kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β))
      have n2 := norm_nonneg (kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β)
      have n3 := norm_nonneg (kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β)
      set x := ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β - (kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β)‖
      set u := ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖
      set v := ‖kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖
      have e1 : x ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ n1 ht 2
      have e2 : v ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ n3 hk 2
      nlinarith [sq_nonneg (u - v)]
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ) * (2 * E ^ 2) ≤ (q : ℝ) * (2 * E ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith
  have hG2 : IntervalIntegrable (fun β : ℝ => 2 * (∑ a ∈ s,
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2)) MeasureTheory.volume (-δ) δ :=
    (continuous_const.mul hcontB).intervalIntegrable _ _
  have hG3 : IntervalIntegrable (fun β : ℝ => 2 * (∑ a ∈ s,
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2) + 2 * (q : ℝ) * E ^ 2)
      MeasureTheory.volume (-δ) δ :=
    ((continuous_const.mul hcontB).add continuous_const).intervalIntegrable _ _
  have hle : (∫ β in (-δ)..δ, ∑ a ∈ s,
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
      ∫ β in (-δ)..δ, (2 * (∑ a ∈ s, ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2) +
        2 * (q : ℝ) * E ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hcontA.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ) hG3 hpt
  have hI : (∫ β in (-δ)..δ, (2 * (∑ a ∈ s, ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2) +
      2 * (q : ℝ) * E ^ 2)) = 2 * (∫ β in (-δ)..δ, ∑ a ∈ s, ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2) +
      (δ - -δ) * (2 * (q : ℝ) * E ^ 2) := by
    rw [intervalIntegral.integral_add hG2 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [hI] at hle
  nlinarith

theorem variance_arc_one (P X q a : ℕ) (δ : ℝ) (hq : 1 ≤ q) (hδ : 0 ≤ δ)
    (ha : a ∈ range (q + 1)) (hcop : Nat.Coprime a q) :
    ∫ α in (0 : ℝ)..1, (Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)).indicator
        (fun α => ‖kY X α - kYr P X α‖ ^ 2) α ≤
      ∫ β in (-δ)..δ, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
  refine le_trans (variance_ind_le _ (variance_D_cont P X) (fun x => by positivity) _ δ hδ) ?_
  have hcontA : Continuous (fun β : ℝ => ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) :=
    continuous_finsetSum _ (fun a _ =>
      (((variance_kY_cont X).comp (continuous_const.add continuous_id)).sub
        ((variance_kYr_cont P X).comp (continuous_const.add continuous_id))).norm.pow 2)
  have hc1 : Continuous (fun β : ℝ => ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) :=
    (variance_D_cont P X).comp (continuous_const.add continuous_id)
  apply intervalIntegral.integral_mono_on (by linarith)
    (hc1.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
    (hcontA.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
  intro β _
  obtain ⟨a', ha', hEq⟩ : ∃ a' ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kYr P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 =
      ‖kY X ((a' : ℝ) / (q : ℝ) + β) - kYr P X ((a' : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      have hq1 : q = 1 := Nat.coprime_zero_left q |>.mp hcop
      subst hq1
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, div_one]
      rw [variance_kY_shift, variance_kYr_shift]
    · refine ⟨a, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_range] at ha
      exact ⟨⟨hpos, by omega⟩, hcop⟩
  rw [hEq]
  exact Finset.single_le_sum (f := fun a' : ℕ => ‖kY X ((a' : ℝ) / (q : ℝ) + β) - kYr P X ((a' : ℝ) / (q : ℝ) + β)‖ ^ 2)
    (fun i _ => by positivity) ha'


theorem variance_core (H X P : ℕ) (C1 C2 C3 : ℝ) (hH : 1 ≤ H) (hX : 1 ≤ X) (hC3 : 0 ≤ C3)
    (h2P3 : 2 * (P : ℝ) ^ 3 ≤ (H : ℝ))
    (hmin : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      (∀ q ∈ Icc 1 P, ∀ a ∈ range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖kA H α‖ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 2)
    (hC1 : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      (∀ q ∈ Icc 1 P, ∀ a ∈ range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖kYr P X α‖ ≤ C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ))
    (hC2 : ∀ (q a : ℕ) (β : ℝ), 1 ≤ q → q ≤ P → a ∈ Icc 1 q → Nat.Coprime a q →
      |β| ≤ 1 / (2 * (P : ℝ) ^ 2) →
      ‖kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ≤ C2 * (P : ℝ) ^ 6 / (X : ℝ))
    (hC3i : ∀ q : ℕ, 1 ≤ q → q ≤ P →
      ∫ β in (-((P : ℝ) / ((q : ℝ) * (H : ℝ))))..((P : ℝ) / ((q : ℝ) * (H : ℝ))),
        ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2 ≤
        C3 * (q : ℝ) * ((P : ℝ) / ((q : ℝ) * (H : ℝ))) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :
    ∫ α in (0 : ℝ)..1, ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 ≤
      2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) +
      2 * (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 * (Real.log 4 * (H : ℝ) * Real.log (H : ℝ)) +
      (Real.log 4 * (H : ℝ)) ^ 2 * ((P : ℝ) * ((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ)) *
        (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * (C2 * (P : ℝ) ^ 6 / (X : ℝ)) ^ 2)) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set A1 : ℝ := 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 with hA1
  set A2 : ℝ := 2 * (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 with hA2
  set L : ℝ := (Real.log 4 * (H : ℝ)) ^ 2 with hL
  set E : ℝ := C2 * (P : ℝ) ^ 6 / (X : ℝ) with hE
  set dl : ℕ → ℝ := fun q => (P : ℝ) / ((q : ℝ) * (H : ℝ)) with hdl
  set T : Finset ℕ → ℕ → Finset ℕ := fun _ q => (range (q + 1)).filter (fun a => Nat.Coprime a q)
    with hT
  set ind : ℕ → ℕ → ℝ → ℝ := fun q a α =>
    (Set.Icc ((a : ℝ) / (q : ℝ) - dl q) ((a : ℝ) / (q : ℝ) + dl q)).indicator
      (fun α => ‖kY X α - kYr P X α‖ ^ 2) α with hind
  have hA1n : 0 ≤ A1 := by positivity
  have hA2n : 0 ≤ A2 := by positivity
  have hLn : 0 ≤ L := by positivity
  have hindn : ∀ q a α, 0 ≤ ind q a α := by
    intro q a α
    simp only [hind]
    exact Set.indicator_nonneg (fun x _ => by positivity) α
  have hindi : ∀ q a, IntervalIntegrable (ind q a) MeasureTheory.volume 0 1 := by
    intro q a
    exact variance_ind_ii _ (variance_D_cont P X) _ measurableSet_Icc
  have hSi : IntervalIntegrable (fun α => ∑ q ∈ Icc 1 P, ∑ a ∈ T ∅ q, ind q a α)
      MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (Icc 1 P) (fun q _ => IntervalIntegrable.sum (T ∅ q)
      (fun a _ => hindi q a))
    convert this using 1
    ext α; simp [Finset.sum_apply]
  have hYi : IntervalIntegrable (fun α => ‖kY X α‖ ^ 2) MeasureTheory.volume 0 1 :=
    ((variance_kY_cont X).norm.pow 2).intervalIntegrable _ _
  have hAi : IntervalIntegrable (fun α => ‖kA H α‖ ^ 2) MeasureTheory.volume 0 1 :=
    ((variance_kA_cont H).norm.pow 2).intervalIntegrable _ _
  have hfi : IntervalIntegrable (fun α => ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (((variance_kA_cont H).norm.pow 2).mul (variance_D_cont P X)).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun α => A1 * ‖kY X α‖ ^ 2 + A2 * ‖kA H α‖ ^ 2 +
      L * ∑ q ∈ Icc 1 P, ∑ a ∈ T ∅ q, ind q a α) MeasureTheory.volume 0 1 :=
    ((hYi.const_mul A1).add (hAi.const_mul A2)).add (hSi.const_mul L)
  -- pointwise
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 ≤
      A1 * ‖kY X α‖ ^ 2 + A2 * ‖kA H α‖ ^ 2 + L * ∑ q ∈ Icc 1 P, ∑ a ∈ T ∅ q, ind q a α := by
    intro α hα
    have hS0 : 0 ≤ ∑ q ∈ Icc 1 P, ∑ a ∈ T ∅ q, ind q a α :=
      Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => hindn q a α))
    by_cases hm : ∀ q ∈ Icc 1 P, ∀ a ∈ range (q + 1), Nat.Coprime a q →
        (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|
    · have h1 := hmin α hα.1 hα.2 hm
      have h2 := hC1 α hα.1 hα.2 hm
      have hD : ‖kY X α - kYr P X α‖ ^ 2 ≤ 2 * ‖kY X α‖ ^ 2 + 2 * ‖kYr P X α‖ ^ 2 := by
        have ht := norm_sub_le (kY X α) (kYr P X α)
        have e1 := pow_le_pow_left₀ (norm_nonneg _) ht 2
        nlinarith [sq_nonneg (‖kY X α‖ - ‖kYr P X α‖)]
      have hA0 := norm_nonneg (kA H α)
      have hR0 := norm_nonneg (kYr P X α)
      have hY0 := norm_nonneg (kY X α)
      have e1 : ‖kA H α‖ ^ 2 ≤ ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ hA0 h1 2
      have e2 : ‖kYr P X α‖ ^ 2 ≤ (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hR0 h2 2
      calc ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2
          ≤ ‖kA H α‖ ^ 2 * (2 * ‖kY X α‖ ^ 2 + 2 * ‖kYr P X α‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ = 2 * (‖kA H α‖ ^ 2 * ‖kY X α‖ ^ 2) + 2 * (‖kA H α‖ ^ 2 * ‖kYr P X α‖ ^ 2) := by ring
        _ ≤ 2 * (((H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * ‖kY X α‖ ^ 2) +
              2 * (‖kA H α‖ ^ 2 * (C1 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ)) ^ 2) := by
            have f1 := mul_le_mul_of_nonneg_right e1 (sq_nonneg ‖kY X α‖)
            have f2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg ‖kA H α‖)
            linarith
        _ = A1 * ‖kY X α‖ ^ 2 + A2 * ‖kA H α‖ ^ 2 := by rw [hA1, hA2]; ring
        _ ≤ _ := by have := mul_nonneg hLn hS0; linarith
    · push Not at hm
      obtain ⟨q, hq, a, ha, hcop, hle⟩ := hm
      have hkA : ‖kA H α‖ ^ 2 ≤ L := pow_le_pow_left₀ (norm_nonneg _) (variance_kA_le H α) 2
      have hin : ‖kY X α - kYr P X α‖ ^ 2 = ind q a α := by
        simp only [hind]
        rw [Set.indicator_of_mem]
        have := abs_le.mp hle
        simp only [hdl, Set.mem_Icc]
        constructor <;> linarith [this.1, this.2]
      have hsum : ind q a α ≤ ∑ q ∈ Icc 1 P, ∑ a ∈ T ∅ q, ind q a α := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => ∑ a ∈ T ∅ q, ind q a α)
          (fun q _ => Finset.sum_nonneg (fun a _ => hindn q a α)) hq)
        exact Finset.single_le_sum (f := fun a => ind q a α) (fun a _ => hindn q a α)
          (by simp only [hT, Finset.mem_filter]; exact ⟨ha, hcop⟩)
      have hY0 : 0 ≤ A1 * ‖kY X α‖ ^ 2 := by positivity
      have hA0 : 0 ≤ A2 * ‖kA H α‖ ^ 2 := by positivity
      have : ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 ≤
          L * ∑ q ∈ Icc 1 P, ∑ a ∈ T ∅ q, ind q a α := by
        rw [hin]
        exact mul_le_mul hkA hsum (hindn q a α) hLn
      linarith
  have hmain := intervalIntegral.integral_mono_on (by norm_num) hfi hgi hpt
  refine le_trans hmain ?_
  rw [intervalIntegral.integral_add ((hYi.const_mul A1).add (hAi.const_mul A2)) (hSi.const_mul L),
    intervalIntegral.integral_add (hYi.const_mul A1) (hAi.const_mul A2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun q _ => IntervalIntegrable.sum (T ∅ q)
      (fun a _ => hindi q a) |> fun h => by convert h using 1; ext α; simp [Finset.sum_apply])]
  have iY := variance_int_kY X hX
  have iA := variance_int_kA H hH
  -- arcs
  have hq_bound : ∀ q ∈ Icc 1 P, (∫ α in (0 : ℝ)..1, ∑ a ∈ T ∅ q, ind q a α) ≤
      ((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ) * (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hqd : (q : ℝ) * dl q = (P : ℝ) / (H : ℝ) := by
      simp only [hdl]; field_simp
    have hdl0 : 0 ≤ dl q := by simp only [hdl]; positivity
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hdlP : dl q ≤ 1 / (2 * (P : ℝ) ^ 2) := by
      rcases Nat.eq_zero_or_pos P with h0 | hPp
      · omega
      have hPpos : (0 : ℝ) < P := by exact_mod_cast hPp
      simp only [hdl]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
      have : (P : ℝ) * (2 * (P : ℝ) ^ 2) ≤ 1 * ((q : ℝ) * (H : ℝ)) := by nlinarith
      linarith
    have hJ := variance_arc_sum P X q (dl q) E _ hq.1 hdl0 hdlP
      (fun a β ha hc hb => hC2 q a β hq.1 hq.2 ha hc hb) (hC3i q hq.1 hq.2)
    rw [intervalIntegral.integral_finsetSum (fun a _ => hindi q a)]
    have hcard : ((T ∅ q).card : ℝ) ≤ (P : ℝ) + 1 := by
      have : (T ∅ q).card ≤ (range (q + 1)).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at this
      have : (T ∅ q).card ≤ P + 1 := by omega
      exact_mod_cast this
    have hbnd : ∀ a ∈ T ∅ q, (∫ α in (0 : ℝ)..1, ind q a α) ≤
        (P : ℝ) / (H : ℝ) * (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2) := by
      intro a ha
      simp only [hT, Finset.mem_filter] at ha
      have h1 := variance_arc_one P X q a (dl q) hq.1 hdl0 ha.1 ha.2
      refine le_trans h1 (le_trans hJ (le_of_eq ?_))
      rw [← hqd]; ring
    have hb0 : 0 ≤ (P : ℝ) / (H : ℝ) * (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2) := by
      positivity
    refine le_trans (Finset.sum_le_sum hbnd) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hb0
  have hsumq := Finset.sum_le_sum hq_bound
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsumq
  have hPc : ((P + 1 - 1 : ℕ) : ℝ) = (P : ℝ) := by simp
  rw [hPc] at hsumq
  have k1 := mul_le_mul_of_nonneg_left iY hA1n
  have k2 := mul_le_mul_of_nonneg_left iA hA2n
  have k3 := mul_le_mul_of_nonneg_left hsumq hLn
  have : (P : ℝ) * (((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ) *
      (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2))) =
      (P : ℝ) * ((P : ℝ) + 1) * ((P : ℝ) / (H : ℝ)) *
      (2 * C3 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 + 4 * E ^ 2) := by ring
  rw [this] at k3
  linarith

theorem variance_arith (H X P l m g C1 C2 C3 : ℝ) (hH : 0 < H) (hX : 0 < X) (hP : 1 ≤ P)
    (hl : 1 ≤ l) (hm : 0 < m) (hlm : l ^ 2 ≤ m ^ 4) (hml : m ≤ l) (hb : P ^ 3 * l ^ 3 ≤ H)
    (hf : P ^ 4 ≤ X) (he : P ^ 4 * H ^ 3 * l ^ 2 ≤ X ^ 3) (hg : 0 ≤ g) (hC3 : 0 ≤ C3) :
    2 * (H / m ^ 2) ^ 2 * (g * X * l) + 2 * (C1 * P ^ 2 * H ^ 2 / X) ^ 2 * (g * H * m) +
      (g * H) ^ 2 * (P * (P + 1) * (P / H) * (2 * C3 * X * l ^ 2 + 4 * (C2 * P ^ 6 / X) ^ 2)) ≤
      (2 * g + 2 * C1 ^ 2 * g + 4 * g ^ 2 * C3 + 8 * g ^ 2 * C2 ^ 2) * X * H ^ 2 / l := by
  have hl0 : 0 < l := by linarith
  have hP0 : 0 < P := by linarith
  rw [le_div_iff₀ hl0]
  have e1 : 2 * (H / m ^ 2) ^ 2 * (g * X * l) * l = 2 * g * X * H ^ 2 * (l ^ 2 / m ^ 4) := by
    field_simp
  have r1 : l ^ 2 / m ^ 4 ≤ 1 := div_le_one_of_le₀ hlm (by positivity)
  have i1 : 2 * (H / m ^ 2) ^ 2 * (g * X * l) * l ≤ 2 * g * X * H ^ 2 := by
    rw [e1]; exact mul_le_of_le_one_right (by positivity) r1
  have e2 : 2 * (C1 * P ^ 2 * H ^ 2 / X) ^ 2 * (g * H * m) * l =
      2 * C1 ^ 2 * g * X * H ^ 2 * (P ^ 4 * H ^ 3 * m * l / X ^ 3) := by
    field_simp
  have r2 : P ^ 4 * H ^ 3 * m * l / X ^ 3 ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    have : P ^ 4 * H ^ 3 * m * l ≤ P ^ 4 * H ^ 3 * l * l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hml (by positivity)) hl0.le
    have h' : P ^ 4 * H ^ 3 * l * l = P ^ 4 * H ^ 3 * l ^ 2 := by ring
    linarith
  have i2 : 2 * (C1 * P ^ 2 * H ^ 2 / X) ^ 2 * (g * H * m) * l ≤ 2 * C1 ^ 2 * g * X * H ^ 2 := by
    rw [e2]; exact mul_le_of_le_one_right (by positivity) r2
  have e3 : (g * H) ^ 2 * (P * (P + 1) * (P / H) * (2 * C3 * X * l ^ 2 + 4 * (C2 * P ^ 6 / X) ^ 2)) * l =
      g ^ 2 * (P + 1) * (2 * C3 * X * H * P ^ 2 * l ^ 3 + 4 * C2 ^ 2 * H * P ^ 14 * l / X ^ 2) := by
    field_simp
  have hl3 : l ≤ l ^ 3 := by
    have : 1 ≤ l ^ 2 := one_le_pow₀ hl
    have h7 : l ^ 3 = l * l ^ 2 := by ring
    rw [h7]; exact le_mul_of_one_le_right hl0.le this
  have hP3 : P ^ 3 * l ≤ H := le_trans (mul_le_mul_of_nonneg_left hl3 (by positivity)) hb
  have hP12 : P ^ 12 ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hf 3
    rw [← pow_mul] at this; exact this
  have a1 : (P + 1) * (2 * C3 * X * H * P ^ 2 * l ^ 3) ≤ 4 * C3 * X * H ^ 2 := by
    have : (P + 1) * (2 * C3 * X * H * P ^ 2 * l ^ 3) ≤ 2 * P * (2 * C3 * X * H * P ^ 2 * l ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * P * (2 * C3 * X * H * P ^ 2 * l ^ 3) = 4 * C3 * X * H * (P ^ 3 * l ^ 3) := by ring
    have h3 : 4 * C3 * X * H * (P ^ 3 * l ^ 3) ≤ 4 * C3 * X * H * H :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h4 : 4 * C3 * X * H * H = 4 * C3 * X * H ^ 2 := by ring
    linarith
  have a2 : (P + 1) * (4 * C2 ^ 2 * H * P ^ 14 * l / X ^ 2) ≤ 8 * C2 ^ 2 * X * H ^ 2 := by
    have : (P + 1) * (4 * C2 ^ 2 * H * P ^ 14 * l / X ^ 2) ≤ 2 * P * (4 * C2 ^ 2 * H * P ^ 14 * l / X ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * P * (4 * C2 ^ 2 * H * P ^ 14 * l / X ^ 2) =
        8 * C2 ^ 2 * H * (P ^ 12 * (P ^ 3 * l)) / X ^ 2 := by ring
    have h3 : P ^ 12 * (P ^ 3 * l) ≤ X ^ 3 * H := mul_le_mul hP12 hP3 (by positivity) (by positivity)
    have h4 : 8 * C2 ^ 2 * H * (P ^ 12 * (P ^ 3 * l)) / X ^ 2 ≤ 8 * C2 ^ 2 * H * (X ^ 3 * H) / X ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 8 * C2 ^ 2 * H * (X ^ 3 * H) / X ^ 2 = 8 * C2 ^ 2 * X * H ^ 2 := by
      field_simp
    linarith
  have i3 : (g * H) ^ 2 * (P * (P + 1) * (P / H) * (2 * C3 * X * l ^ 2 + 4 * (C2 * P ^ 6 / X) ^ 2)) * l ≤
      g ^ 2 * (4 * C3 * X * H ^ 2 + 8 * C2 ^ 2 * X * H ^ 2) := by
    rw [e3, mul_assoc, mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
  have : (2 * (H / m ^ 2) ^ 2 * (g * X * l) + 2 * (C1 * P ^ 2 * H ^ 2 / X) ^ 2 * (g * H * m) +
      (g * H) ^ 2 * (P * (P + 1) * (P / H) * (2 * C3 * X * l ^ 2 + 4 * (C2 * P ^ 6 / X) ^ 2))) * l =
      2 * (H / m ^ 2) ^ 2 * (g * X * l) * l + 2 * (C1 * P ^ 2 * H ^ 2 / X) ^ 2 * (g * H * m) * l +
      (g * H) ^ 2 * (P * (P + 1) * (P / H) * (2 * C3 * X * l ^ 2 + 4 * (C2 * P ^ 6 / X) ^ 2)) * l := by ring
  rw [this]
  have h6 : (2 * g + 2 * C1 ^ 2 * g + 4 * g ^ 2 * C3 + 8 * g ^ 2 * C2 ^ 2) * X * H ^ 2 =
      2 * g * X * H ^ 2 + 2 * C1 ^ 2 * g * X * H ^ 2 + g ^ 2 * (4 * C3 * X * H ^ 2 + 8 * C2 ^ 2 * X * H ^ 2) := by
    ring
  rw [h6]
  linarith


/-- Circle-method variance bound.  Pointwise on [0, 1]: off the arcs (q <= P, |α - a/q| <= P/(qH))
use minor_pointwise and kYr_minor: |kA|^2 |kY - kYr|^2 <= 2 H^2 (log H)^-4 |kY|^2
+ 2 |kA|^2 (C P^2 H^2 / X)^2; on the arcs use |kA| <= log 4 * H (cheb_sum) and the arc
integrals of |kY - kYr|^2 <= 2 |kY - kmf q kT|^2 + 2 |kmf q kT - kYr|^2 (major_arc with
Δ = P/(qH), kYr_major; the arc a = 0, q = 1 equals the arc a = 1, q = 1 by 1-periodicity).
Integrate (Parseval: integral of |kY|^2 = sum of kWb^2 kw^2 <= log 4 X log X; integral of
|kA|^2 = sum of kw^2, cheb_sq) and use params with a large K. -/
theorem variance (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
      ∫ α in (0 : ℝ)..1, ‖kA (kH θ N) α‖ ^ 2 *
          ‖kY (kX N) α - kYr (kP (kH θ N)) (kX N) α‖ ^ 2 ≤
        C * (kX N : ℝ) * (kH θ N : ℝ) ^ 2 / Real.log (kX N : ℝ) := by
  obtain ⟨H0, hH0⟩ := minor_pointwise
  obtain ⟨C1, _, hC1⟩ := kYr_minor
  obtain ⟨C2, _, hC2⟩ := kYr_major
  obtain ⟨C3, hC3, X0, hX0⟩ := major_arc
  set K : ℝ := (H0 : ℝ) + (X0 : ℝ) + 3 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨N0, hN0⟩ := params θ hθ0 hθ1 K hKpos
  have hg : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 4 + 2 * C1 ^ 2 * Real.log 4 + 4 * Real.log 4 ^ 2 * C3 +
    8 * Real.log 4 ^ 2 * C2 ^ 2, by positivity, N0, fun N hN => ?_⟩
  obtain ⟨pa, pb, _, pd, pe, pf, pg, _, _, _⟩ := hN0 N hN
  set H := kH θ N with hHdef
  set X := kX N with hXdef
  set P := kP H with hPdef
  have hK3 : 3 ≤ K := by rw [hK]; have := Nat.cast_nonneg (α := ℝ) H0; have := Nat.cast_nonneg (α := ℝ) X0; linarith
  have hKH0 : (H0 : ℝ) ≤ K := by rw [hK]; have := Nat.cast_nonneg (α := ℝ) X0; linarith
  have hKX0 : (X0 : ℝ) ≤ K := by rw [hK]; have := Nat.cast_nonneg (α := ℝ) H0; linarith
  have hHr : (3 : ℝ) ≤ H := by linarith
  have hH1 : 1 ≤ H := by exact_mod_cast (show (1 : ℝ) ≤ H by linarith)
  have hHH0 : H0 ≤ H := by exact_mod_cast (show (H0 : ℝ) ≤ H by linarith)
  have hXr : (X : ℝ) = 4 * (Nat.floor N : ℝ) := by rw [hXdef, kX]; push_cast; ring
  have hHpos : (0 : ℝ) < H := by linarith
  have hKH : 3 * (H : ℝ) ≤ K * H := mul_le_mul_of_nonneg_right hK3 hHpos.le
  have hHX : (H : ℝ) ≤ X := by rw [hXr]; linarith
  have hX36 : (36 : ℝ) ≤ X := by rw [hXr]; linarith
  have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X by linarith)
  have hXX0 : X0 ≤ X := by exact_mod_cast (show (X0 : ℝ) ≤ X by linarith)
  have hXpos : (0 : ℝ) < X := by linarith
  have hl1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9; linarith
  have hP1 : 1 ≤ P := by
    rw [hPdef, kP]
    apply Nat.one_le_pow
    exact Nat.log_pos (by norm_num) (by omega)
  have hP1r : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hl3 : 1 ≤ Real.log (X : ℝ) ^ 3 := one_le_pow₀ hl1
  have hKl : 3 * ((P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3) ≤ K * ((P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right hK3 (by positivity)
  have hKe : K * ((P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3) = K * (P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3 := by ring
  have hP3 : (P : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3 :=
    le_mul_of_one_le_right (by positivity) hl3
  have hb : (P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3 ≤ H := by
    have : (0 : ℝ) ≤ (P : ℝ) ^ 3 * Real.log (X : ℝ) ^ 3 := by positivity
    linarith
  have h2P3 : 2 * (P : ℝ) ^ 3 ≤ H := by
    have : (0 : ℝ) ≤ (P : ℝ) ^ 3 := by positivity
    linarith
  have hPP3 : (P : ℝ) ≤ (P : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (P : ℝ) ^ 2 := one_le_pow₀ hP1r
    have h7 : (P : ℝ) ^ 3 = P * P ^ 2 := by ring
    rw [h7]; exact le_mul_of_one_le_right (by positivity) this
  have hPH : P ≤ H := by exact_mod_cast (show (P : ℝ) ≤ H by linarith)
  have hP4X : (P : ℝ) ^ 4 ≤ X := by
    have : (P : ℝ) ^ 4 ≤ K * (P : ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hP4Xn : P ^ 4 ≤ X := by exact_mod_cast hP4X
  have hHl : (0 : ℝ) < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hd : Real.log (X : ℝ) ^ 2 ≤ Real.log (H : ℝ) ^ 4 := by
    have : Real.log (X : ℝ) ^ 2 ≤ K * Real.log (X : ℝ) ^ 2 :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hml : Real.log (H : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hHpos hHX
  have he : (P : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := by
    have : (P : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 ≤
        K * (P : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by
      have h0 : 0 ≤ (P : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K by linarith) h0
      have h2 : K * ((P : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2) =
          K * (P : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by ring
      linarith
    linarith
  have hcore := variance_core H X P C1 C2 C3 hH1 hX1 hC3.le h2P3
    (fun α h0 h1 hm => hH0 H hHH0 α h0 h1 hm)
    (fun α h0 h1 hm => hC1 P X H α hX1 hH1 hPH h0 h1 hm)
    (fun q a β hq1 hqP ha hc hbb => hC2 P X q a β hX1 hq1 hqP ha hc hbb)
    (fun q hq1 hqP => by
      have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hqP' : (q : ℝ) ≤ P := by exact_mod_cast hqP
      apply hX0 X q _ hXX0 hq1
      · exact le_trans (Nat.pow_le_pow_left hqP 4) hP4Xn
      · rw [div_le_div_iff₀ hXpos (by positivity)]
        have : (q : ℝ) * H ≤ P * X := mul_le_mul hqP' hHX hHpos.le (by positivity)
        linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 2 * (P : ℝ) ≤ H := by linarith
        have h1 : (P : ℝ) * (2 * q) = q * (2 * P) := by ring
        have h2 : (q : ℝ) * (2 * P) ≤ q * H := mul_le_mul_of_nonneg_left this (by positivity)
        linarith)
  refine le_trans hcore ?_
  exact variance_arith (H : ℝ) (X : ℝ) (P : ℝ) (Real.log (X : ℝ)) (Real.log (H : ℝ)) (Real.log 4)
    C1 C2 C3 hHpos hXpos hP1r hl1 hHl hd hml hb hP4X he hg.le hC3.le

-- @@ mainterm

theorem mainterm_kee_add (x y : ℝ) : kee (x + y) = kee x * kee y := by
  unfold kee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mainterm_kee_nat (m : ℕ) : kee (m : ℝ) = 1 := by
  unfold kee
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_nat_mul_two_pi_mul_I m

theorem mainterm_kee_norm (x : ℝ) : ‖kee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem mainterm_kee_mod (b t r : ℕ) (hr : 1 ≤ r) :
    kee (((b * t : ℕ) : ℝ) / (r : ℝ)) = kee (((b * (t % r) : ℕ) : ℝ) / (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h : (((b * t : ℕ) : ℝ) / (r : ℝ)) =
      (((b * (t % r) : ℕ) : ℝ) / (r : ℝ)) + ((b * (t / r) : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.mod_add_div t r]
    generalize t % r = m
    generalize t / r = q
    push_cast
    field_simp
  rw [h, mainterm_kee_add, mainterm_kee_nat, mul_one]

theorem mainterm_cop_mod (t r : ℕ) : Nat.Coprime (t % r) r ↔ Nat.Coprime t r := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm t r, Nat.gcd_rec r t]

theorem mainterm_grh : ∃ C : ℝ, 0 < C ∧ ∀ (r c H : ℕ), 1 ≤ r → c < r → Nat.Coprime c r → 2 ≤ H →
    |∑ t ∈ (range (H + 1)).filter (fun t => t % r = c), ArithmeticFunction.vonMangoldt t -
      (H : ℝ) / (Nat.totient r : ℝ)| ≤
      C * Real.sqrt (H : ℝ) * (Real.log (2 * (r : ℝ) * (H : ℝ))) ^ 2 := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C, hC, ?_⟩
  intro r c H hr hc hcop hH
  have := h r c H (by omega) hcop hH
  rwa [Nat.mod_eq_of_lt hc] at this

theorem mainterm_ram (r b : ℕ) (hr : 1 ≤ r) (hb : Nat.Coprime b r) :
    ∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) =
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) := by
  have h1 : SingleN2sMain.ramanujanSum r b = (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) := by
    rw [SingleN2sMain.ramanujanSum_eq_moebius_sum hr]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d hd hd1
      have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
      split_ifs with hdb
      · exfalso
        have h2 := Nat.dvd_gcd hdb hdr
        rw [hb.gcd_eq_one] at h2
        exact hd1 (Nat.dvd_one.mp h2)
      · rfl
    · intro h
      exfalso
      apply h
      simp
      omega
  rw [← h1]
  unfold SingleN2sMain.ramanujanSum
  rw [Finset.sum_filter, Finset.sum_filter]
  have hc : ∀ c ∈ Icc 1 r, (if Nat.Coprime c r then SingleN2sMain.e (((c * b : ℕ) : ℝ) / (r : ℝ)) else 0)
      = (if Nat.Coprime c r then kee (((b * c : ℕ) : ℝ) / (r : ℝ)) else 0) := by
    intro c _
    rw [Nat.mul_comm c b]
    rfl
  rw [Finset.sum_congr rfl hc]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r),
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hr]
  have hF : (if Nat.Coprime 0 r then kee (((b * 0 : ℕ) : ℝ) / (r : ℝ)) else 0) =
      (if Nat.Coprime r r then kee (((b * r : ℕ) : ℝ) / (r : ℝ)) else 0) := by
    by_cases h : r = 1
    · subst h
      have e1 : kee (((b * 0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
        have := mainterm_kee_nat 0
        simpa using this
      have e2 : kee (((b * 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
        have := mainterm_kee_nat b
        simpa using this
      rw [e1, e2]
      simp
    · simp [Nat.coprime_zero_left, Nat.coprime_self, h]
  rw [hF]
  ring

theorem mainterm_vm_sub (H : ℕ) (hH : 1 ≤ H) :
    ∑ t ∈ range (H + 1), (ArithmeticFunction.vonMangoldt t - kw t) ≤
      2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) := by
  have h := KcSq.primepower_np_sum H
  have h2 := Chebyshev.psi_sub_theta_le (x := (H : ℝ)) (by exact_mod_cast hH)
  have h3 : ∑ t ∈ range (H + 1), (ArithmeticFunction.vonMangoldt t - kw t) =
      ∑ k ∈ range (H + 1), (ArithmeticFunction.vonMangoldt k - KcSq.kW k) := rfl
  linarith

theorem mainterm_card_pf (r : ℕ) (hr : 1 ≤ r) : (r.primeFactors.card : ℝ) ≤ r := by
  have hsub : r.primeFactors ⊆ Icc 1 r := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    rw [mem_Icc]
    exact ⟨hp'.1.one_lt.le, Nat.le_of_dvd (by omega) hp'.2.1⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  exact_mod_cast (show r.primeFactors.card ≤ r by omega)

theorem mainterm_card_cop (r : ℕ) :
    (((Icc 1 r).filter (fun b => Nat.Coprime b r)).card : ℝ) = (Nat.totient r : ℝ) := by
  have h : (Icc 1 r).filter (fun b => Nat.Coprime b r) =
      (Ico 1 (1 + r)).filter (fun x => Nat.Coprime r x) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3.symm⟩
  rw [h, Nat.filter_coprime_Ico_eq_totient]

theorem mainterm_kmf_norm (r : ℕ) : ‖kmf r‖ ≤ 1 / (Nat.totient r : ℝ) := by
  unfold kmf
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient r))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem mainterm_generic (C : ℝ) (hC : 0 < C)
    (hS : ∀ (r b H : ℕ), 1 ≤ r → Nat.Coprime b r → 2 ≤ H →
      ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) -
        ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖ ≤
      C * (r : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (r : ℝ) * (H : ℝ))) ^ 2)
    (P H n : ℕ) (f : ℕ → ℕ) (hP : 1 ≤ P) (hH : 2 ≤ H)
    (hf : ∀ r ∈ Icc 1 P, ∀ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), ∃ b' : ℕ,
      Nat.Coprime b' r ∧
      ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * f t : ℕ) : ℝ) / (r : ℝ)) =
        kee (((b * n : ℕ) : ℝ) / (r : ℝ)) *
          ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b' * t : ℕ) : ℝ) / (r : ℝ))) :
    ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * krho P (f t) - (H : ℂ) * kSp P n‖ ≤
      C * (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 := by
  set B := C * (P : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 with hB
  have T1 : ∑ t ∈ Icc 1 H, (kw t : ℂ) * krho P (f t) =
      ∑ r ∈ Icc 1 P, kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
        ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * f t : ℕ) : ℝ) / (r : ℝ)) := by
    unfold krho kc
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have T2 : (H : ℂ) * kSp P n =
      ∑ r ∈ Icc 1 P, kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
        kee (((b * n : ℕ) : ℝ) / (r : ℝ)) *
          ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) := by
    unfold kSp kc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold kmf
    push_cast
    ring
  rw [T1, T2, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hr_bound : ∀ r ∈ Icc 1 P,
      ‖kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
          ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * f t : ℕ) : ℝ) / (r : ℝ)) -
        kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
          kee (((b * n : ℕ) : ℝ) / (r : ℝ)) *
            ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖ ≤ B := by
    intro r hr
    have hr' := mem_Icc.mp hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr'.1
    have hrP : (r : ℝ) ≤ P := by exact_mod_cast hr'.2
    have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
    have hphi : (0 : ℝ) < (Nat.totient r : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hmono : C * (r : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (r : ℝ) * (H : ℝ))) ^ 2 ≤ B := by
      have l0 : 0 ≤ Real.log (2 * (r : ℝ) * (H : ℝ)) := Real.log_nonneg (by nlinarith)
      have l1 : Real.log (2 * (r : ℝ) * (H : ℝ)) ≤ Real.log (2 * (P : ℝ) * (H : ℝ)) :=
        Real.log_le_log (by nlinarith) (by nlinarith)
      have l2 : (Real.log (2 * (r : ℝ) * (H : ℝ))) ^ 2 ≤ (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 :=
        pow_le_pow_left₀ l0 l1 2
      rw [hB]
      have s0 : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
      have m1 : C * (r : ℝ) ≤ C * P := mul_le_mul_of_nonneg_left hrP hC.le
      have m2 : C * (r : ℝ) * Real.sqrt (H : ℝ) ≤ C * P * Real.sqrt (H : ℝ) :=
        mul_le_mul_of_nonneg_right m1 s0
      exact mul_le_mul m2 l2 (by positivity) (by positivity)
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have hsum : ‖∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
        (∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * f t : ℕ) : ℝ) / (r : ℝ)) -
          kee (((b * n : ℕ) : ℝ) / (r : ℝ)) *
            ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ))‖ ≤
        (Nat.totient r : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
          ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * f t : ℕ) : ℝ) / (r : ℝ)) -
            kee (((b * n : ℕ) : ℝ) / (r : ℝ)) *
              ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖ ≤ B := by
        intro b hbm
        obtain ⟨b', hb', heq⟩ := hf r hr b hbm
        rw [heq, ← mul_sub, norm_mul, mainterm_kee_norm, one_mul]
        exact (hS r b' H hr'.1 hb' hH).trans hmono
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mainterm_card_cop]
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    calc ‖kmf r‖ * ‖∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r),
        (∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * f t : ℕ) : ℝ) / (r : ℝ)) -
          kee (((b * n : ℕ) : ℝ) / (r : ℝ)) *
            ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ))‖
        ≤ (1 / (Nat.totient r : ℝ)) * ((Nat.totient r : ℝ) * B) :=
          mul_le_mul (mainterm_kmf_norm r) hsum (norm_nonneg _) (by positivity)
      _ = B := by field_simp
  refine (Finset.sum_le_sum hr_bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, hB]
  have : ((P + 1 - 1 : ℕ) : ℝ) = (P : ℝ) := by congr 1
  rw [this]
  ring_nf
  exact le_refl _

theorem mainterm_kee_minus (b r n t : ℕ) (hr : 1 ≤ r) (hbr : b ≤ r) (htn : t ≤ n) :
    kee (((b * (n - t) : ℕ) : ℝ) / (r : ℝ)) =
      kee (((b * n : ℕ) : ℝ) / (r : ℝ)) * kee ((((r - b) * t : ℕ) : ℝ) / (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hnat : b * (n - t) + r * t = b * n + (r - b) * t := by
    zify [htn, hbr]
    ring
  have hcast : ((b * (n - t) : ℕ) : ℝ) + (r : ℝ) * (t : ℝ) =
      ((b * n : ℕ) : ℝ) + (((r - b) * t : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1 : ((b * (n - t) : ℕ) : ℝ) / (r : ℝ) + (t : ℝ) =
      ((b * n : ℕ) : ℝ) / (r : ℝ) + (((r - b) * t : ℕ) : ℝ) / (r : ℝ) := by
    rw [← add_div, ← hcast, add_div, mul_div_cancel_left₀ _ hr0]
  have h2 : kee (((b * (n - t) : ℕ) : ℝ) / (r : ℝ)) =
      kee (((b * (n - t) : ℕ) : ℝ) / (r : ℝ) + (t : ℝ)) := by
    rw [mainterm_kee_add, mainterm_kee_nat, mul_one]
  rw [h2, h1, mainterm_kee_add]

theorem mainterm_kee_plus (b r n t : ℕ) :
    kee (((b * (n + t) : ℕ) : ℝ) / (r : ℝ)) =
      kee (((b * n : ℕ) : ℝ) / (r : ℝ)) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) := by
  rw [← mainterm_kee_add, Nat.mul_add, Nat.cast_add, add_div]

/-- GRH short exponential sums at rationals.  Split t by residue c mod r: coprime classes via
Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re (psi(H; r, c) = H/phi(r)
+ O(sqrt H log^2 (2 r H))), the sum of kee (b c / r) over coprime c is mu(r) (Ramanujan sum at
b coprime to r: SingleN2sMain.ramanujanSum_eq_moebius_sum), non-coprime classes carry only
prime powers of primes dividing r (GoldbachDensityProgression.sum_vonMangoldt_not_coprime_le),
and vonMangoldt - kw is supported on higher prime powers (KcSq.primepower lemmas). -/
theorem short_exp_sum : ∃ C : ℝ, 0 < C ∧ ∀ (r b H : ℕ), 1 ≤ r → Nat.Coprime b r → 2 ≤ H →
    ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) -
        ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖ ≤
      C * (r : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (r : ℝ) * (H : ℝ))) ^ 2 := by
  obtain ⟨C0, hC0, hg⟩ := mainterm_grh
  refine ⟨C0 + 4, by linarith, ?_⟩
  intro r b H hr hb hH
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  set L := Real.log (2 * (r : ℝ) * (H : ℝ)) with hL
  set s := Real.sqrt (H : ℝ) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrH : (4 : ℝ) ≤ 2 * r * H := by nlinarith
  have hL1 : 1 ≤ L := by
    have h4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) hrH
    have h5 : 1 < Real.log 4 := by
      have := Real.log_two_gt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  have hlogH_L : Real.log H ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have hlogH0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hlogH_s : Real.log H ≤ 2 * s := by
    have h1 := Real.log_sqrt (x := (H : ℝ)) (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (x := s) (by linarith)
    rw [hs] at h2 ⊢
    linarith
  set SL : ℂ := ∑ t ∈ range (H + 1),
    ((ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) with hSL
  have hA : ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) - SL‖ ≤
      2 * s * Real.log H := by
    have hset : range (H + 1) = insert 0 (Icc 1 H) := by
      ext k
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    have h0 : ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) =
        ∑ t ∈ range (H + 1), (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) := by
      rw [hset, Finset.sum_insert (by simp)]
      simp [kw, Nat.not_prime_zero]
    rw [h0, hSL, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mainterm_vm_sub H (by omega))
    apply Finset.sum_le_sum
    intro t _
    have hk : kw t ≤ ArithmeticFunction.vonMangoldt t := KcSq.primepower_kW_le t
    rw [← sub_mul, norm_mul, mainterm_kee_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk)]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (range (H + 1)) (fun t => Nat.Coprime t r)
    (fun t => ((ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)))).symm
  rw [← hSL] at hsplit
  have hnon : ‖∑ t ∈ (range (H + 1)).filter (fun t => ¬ Nat.Coprime t r),
      ((ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ))‖ ≤
      (r : ℝ) * Real.log H := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ t ∈ (range (H + 1)).filter (fun t => ¬ Nat.Coprime t r),
        ‖((ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ))‖ =
          ArithmeticFunction.vonMangoldt t := by
      intro t _
      rw [norm_mul, mainterm_kee_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [Finset.sum_congr rfl h1]
    refine (GoldbachDensityProgression.sum_vonMangoldt_not_coprime_le r H (by omega) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (mainterm_card_pf r hr) hlogH0
  have hmaps : ∀ t ∈ (range (H + 1)).filter (fun t => Nat.Coprime t r),
      t % r ∈ (range r).filter (fun c => Nat.Coprime c r) := by
    intro t ht
    rw [mem_filter] at ht ⊢
    exact ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), (mainterm_cop_mod t r).mpr ht.2⟩
  have hcop : ∑ t ∈ (range (H + 1)).filter (fun t => Nat.Coprime t r),
      ((ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) =
      ∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
        ((∑ t ∈ (range (H + 1)).filter (fun t => t % r = c), ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro c hc
    have hc' := (mem_filter.mp hc).2
    rw [Complex.ofReal_sum, Finset.mul_sum]
    have hfilt : ((range (H + 1)).filter (fun t => Nat.Coprime t r)).filter (fun t => t % r = c) =
        (range (H + 1)).filter (fun t => t % r = c) := by
      ext t
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rw [← mainterm_cop_mod, h3]
        exact hc'
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro t ht
    rw [mainterm_kee_mod b t r hr, (mem_filter.mp ht).2]
    ring
  have hM : ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) =
      ∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
        (((H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_mul, mainterm_ram r b hr hb]
    push_cast
    ring
  have hmain : ‖∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
        ((∑ t ∈ (range (H + 1)).filter (fun t => t % r = c), ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) -
      ∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
        (((H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖ ≤ (r : ℝ) * (C0 * s * L ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ c ∈ (range r).filter (fun c => Nat.Coprime c r),
        ‖kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
          ((∑ t ∈ (range (H + 1)).filter (fun t => t % r = c), ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) -
        kee (((b * c : ℕ) : ℝ) / (r : ℝ)) * (((H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖ ≤
          C0 * s * L ^ 2 := by
      intro c hc
      have hc' := mem_filter.mp hc
      rw [← mul_sub, norm_mul, mainterm_kee_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hg r c H hr (mem_range.mp hc'.1) hc'.2 hH
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := Finset.card_filter_le (range r) (fun c => Nat.Coprime c r)
    rw [card_range] at this
    exact_mod_cast this
  have e1 : s * Real.log H ≤ r * s * L ^ 2 := by
    have a1 : s * Real.log H ≤ s * L := mul_le_mul_of_nonneg_left hlogH_L (by linarith)
    have a2 : s * L ≤ s * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have a3 : s * L ^ 2 ≤ r * (s * L ^ 2) := le_mul_of_one_le_left (by positivity) hr1
    nlinarith
  have e2 : (r : ℝ) * Real.log H ≤ 2 * (r * s * L ^ 2) := by
    have a1 : (r : ℝ) * Real.log H ≤ r * (2 * s) := mul_le_mul_of_nonneg_left hlogH_s (by linarith)
    have a2 : (r : ℝ) * s ≤ r * s * L ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    nlinarith
  calc ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) -
        ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)‖
      = ‖(∑ t ∈ Icc 1 H, (kw t : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) - SL) +
          ∑ t ∈ (range (H + 1)).filter (fun t => ¬ Nat.Coprime t r),
            ((ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) * kee (((b * t : ℕ) : ℝ) / (r : ℝ)) +
          (∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
            ((∑ t ∈ (range (H + 1)).filter (fun t => t % r = c), ArithmeticFunction.vonMangoldt t : ℝ) : ℂ) -
          ∑ c ∈ (range r).filter (fun c => Nat.Coprime c r), kee (((b * c : ℕ) : ℝ) / (r : ℝ)) *
            (((H : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ))‖ := by
        rw [hsplit, hcop, ← hM]
        congr 1
        ring
    _ ≤ 2 * s * Real.log H + (r : ℝ) * Real.log H + (r : ℝ) * (C0 * s * L ^ 2) := by
        refine (norm_add₃_le).trans ?_
        linarith
    _ ≤ (C0 + 4) * (r : ℝ) * s * L ^ 2 := by nlinarith

/-- Pointwise model main term.  Expand krho, write kee (b (n -+ t) / r) = kee (b n / r) *
kee (b' t / r) with b' = r - b (minus case) or b (plus case), apply short_exp_sum for each
of the phi(r) values of b and sum over r <= P. -/
theorem model_pointwise : ∃ C : ℝ, 0 < C ∧ ∀ (P H n : ℕ), 1 ≤ P → 2 ≤ H → H < n →
    ‖kMm P H n - (H : ℂ) * kSp P n‖ ≤
        C * (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 ∧
    ‖kMp P H n - (H : ℂ) * kSp P n‖ ≤
        C * (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hS⟩ := short_exp_sum
  refine ⟨C, hC, ?_⟩
  intro P H n hP hH hn
  constructor
  · have := mainterm_generic C hC hS P H n (fun t => n - t) hP hH (by
      intro r hr b hb
      have hb' := mem_filter.mp hb
      have hbr : b ≤ r := (mem_Icc.mp hb'.1).2
      refine ⟨r - b, (Nat.coprime_self_sub_left hbr).mpr hb'.2, ?_⟩
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t ≤ n := by have := (mem_Icc.mp ht).2; omega
      rw [mainterm_kee_minus b r n t (mem_Icc.mp hr).1 hbr htn]
      ring)
    exact this
  · have := mainterm_generic C hC hS P H n (fun t => n + t) hP hH (by
      intro r hr b hb
      refine ⟨b, (mem_filter.mp hb).2, ?_⟩
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [mainterm_kee_plus b r n t]
      ring)
    exact this

end KcSpe
end
