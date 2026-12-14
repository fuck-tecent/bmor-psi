import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1And2
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsEval
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.TwoPrimeEval
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.CalculusSection6
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.NumericCert
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop3Assembly
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.FinalBridge

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory intervalIntegral

namespace Chen1978

/-!
# Wu (2004) Lemma 5.2, Proposition 4, and Final Assembly (`H_lim (22/10) ≥ 210/10000`)

Combines:
1. Two-prime integral splitting, continuity, dominated convergence (`N₀ → ∞`), and `H_lim ≤ H_k`
   monotonicity for fixed-level (`Γ₅, Γ₆`) and variable-level (`Γ₇ + Γ₈`) terms.
2. Wu (2004) Lemma 5.2 (`lemma_5_2`) and Proposition 4 (`prop4_H_lim`).
3. Table 1 rows `i = 0, 1, 2, 3` (`prop4_row0..3`), combined with `Prop3Assembly` rows `4..8`
   and `NumericCert.H_22_ge_cert` to establish `H_lim_22_ge` and `chen_1978_final`.
-/

/-! ### 1. Uniform Bounds, Continuity, and Dominated Convergence for 2D `H` Integrals -/

private lemma A_sieve_eq_one {x : ℝ} (h0 : 0 < x) (h3 : x ≤ 3) : A_sieve x = 1 :=
  BjsBridge.u_F_on_zero_three h0 h3

private lemma abs_H_kN_le_const (k N₀ : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hx10 : x ≤ 10) :
    |H_kN k N₀ x| ≤ max 10 (|H_kN k 0 10| + 10) := by
  set C : ℝ := max 10 (|H_kN k 0 10| + 10)
  have hhi : H_kN k N₀ x ≤ 10 :=
    (H_kN_le_A k N₀ hx1 hx10).trans ((BjsBridge.u_F_le_self hx1).trans hx10)
  have hlo : -C ≤ H_kN k N₀ x := by
    have h1 := A_sub_H_kN_monotoneOn k N₀ ⟨hx1, hx10⟩ ⟨by norm_num, le_rfl⟩ hx10
    have h2 := H_kN_mono_N0 k (Nat.zero_le N₀) (by norm_num : (1 : ℝ) ≤ 10) le_rfl
    have hA_nn : 0 ≤ A_sieve x := BjsBridge.u_F_nonneg (by linarith)
    have hA10 : A_sieve 10 ≤ 10 := BjsBridge.u_F_le_self (by norm_num)
    have hC_ge : |H_kN k 0 10| + 10 ≤ C := le_max_right _ _
    have habs := (abs_le.mp (le_refl |H_kN k 0 10|)).1
    linarith
  exact abs_le.mpr ⟨hlo, hhi.trans (le_max_left _ _)⟩

private lemma inner_fix_integrable_of_mono {a₁ b₁ a₂ b₂ s' : ℝ} {f : ℝ → ℝ}
    (_ha₁ : 1 / 5 ≤ a₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'0 : 0 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    {t l : ℝ} (ht : t ∈ Set.Icc a₁ b₁) (hl_lo : a₂ ≤ l) (hl_hi : l ≤ b₂) :
    IntervalIntegrable (fun u => f (s' - s' * t - s' * u) / (u * (1 - t - u))) volume l b₂ := by
  have hanti : AntitoneOn (fun u => f (s' - s' * t - s' * u)) (Set.Icc l b₂) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have harg : ∀ u ∈ Set.Icc l b₂, s' - s' * t - s' * u ∈ Set.Icc (1 : ℝ) 10 := fun u hu => by
      have hlo : 1 - b₁ - b₂ ≤ 1 - t - u := by linarith [ht.2, hu.2]
      have hhi : 1 - t - u ≤ 1 - a₁ - a₂ := by linarith [ht.1, hu.1, hl_lo]
      have hml := mul_le_mul_of_nonneg_left hlo hs'0.le
      have hmh := mul_le_mul_of_nonneg_left hhi hs'0.le
      exact ⟨by linarith, by linarith⟩
    exact hf_mono (harg u₂ hu₂) (harg u₁ hu₁) (by nlinarith)
  have hf_int : IntervalIntegrable (fun u => f (s' - s' * t - s' * u)) volume l b₂ := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hl_hi]
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (1 - t - u))) (Set.uIcc l b₂) := by
    rw [Set.uIcc_of_le hl_hi]
    exact continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun u hu => by
        change u * (1 - t - u) ≠ 0
        exact (mul_pos (by linarith [ha₂, hl_lo, hu.1]) (by linarith [hb12, ht.2, hu.2])).ne'
  exact (hf_int.mul_continuousOn hcont).congr fun u _ => by ring

private lemma inner_var_integrable_of_mono {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    {t l : ℝ} (ht : t ∈ Set.Icc a₁ b₁) (hl_lo : a₂ ≤ l) (hl_hi : l ≤ b₂) :
    IntervalIntegrable (fun u => f ((1 - t - u) / t) / (u * (1 - t - u))) volume l b₂ := by
  have ha₁_pos : 0 < a₁ := by linarith
  have ht_pos : 0 < t := by linarith [ht.1]
  have hb₁_pos : 0 < b₁ := by linarith [ht.1, ht.2]
  have hanti : AntitoneOn (fun u => f ((1 - t - u) / t)) (Set.Icc l b₂) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have harg : ∀ u ∈ Set.Icc l b₂, (1 - t - u) / t ∈ Set.Icc (1 : ℝ) 10 := fun u hu => by
      have hlo : (1 - b₁ - b₂) / b₁ ≤ (1 - t - u) / t := by
        rw [div_le_div_iff₀ hb₁_pos ht_pos]
        have hnb : 0 ≤ 1 - b₂ := by linarith [ha₁, hb12, hb₁_pos]
        nlinarith [ht.2, hu.2, hnb]
      have hhi : (1 - t - u) / t ≤ (1 - a₁ - a₂) / a₁ := by
        rw [div_le_div_iff₀ ht_pos ha₁_pos]
        have hna : 0 ≤ 1 - a₂ := by linarith [ha₁, hb12, hl_lo, hl_hi, ht.1, ht.2]
        nlinarith [ht.1, hu.1, hl_lo, hna]
      exact ⟨h1_lo.trans hlo, (hhi.trans h3_hi).trans (by norm_num)⟩
    exact hf_mono (harg u₂ hu₂) (harg u₁ hu₁)
      (div_le_div_of_nonneg_right (by linarith) ht_pos.le)
  have hf_int : IntervalIntegrable (fun u => f ((1 - t - u) / t)) volume l b₂ := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hl_hi]
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (1 - t - u))) (Set.uIcc l b₂) := by
    rw [Set.uIcc_of_le hl_hi]
    exact continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun u hu => by
        change u * (1 - t - u) ≠ 0
        exact (mul_pos (by linarith [ha₂, hl_lo, hu.1]) (by linarith [hb12, ht.2, hu.2])).ne'
  exact (hf_int.mul_continuousOn hcont).congr fun u _ => by ring

private lemma outer_fix_continuousOn_of_mono {a₁ b₁ a₂ b₂ s' : ℝ} {f l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'0 : 0 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_nn : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    ContinuousOn
      (fun t => (1 / t) * ∫ u in (l t)..b₂, f (s' - s' * t - s' * u) / (u * (1 - t - u)))
      (Set.Icc a₁ b₁) := by
  set M : ℝ := f 10 + 1
  have hM : 0 < M := by linarith [hf_nn 10 ⟨by norm_num, le_rfl⟩]
  have hf_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x ∧ f x ≤ M := fun x hx =>
    ⟨hf_nn x hx, (hf_mono hx ⟨by norm_num, le_rfl⟩ hx.2).trans (by dsimp [M]; linarith)⟩
  have hcont := inner_fix_continuousOn (δ := 0) ha₁ hab₁ ha₂ hb12 hs'0 h1_lo h3_hi
    le_rfl (by norm_num) hM hf_mono hf_bd hl_lip hl_lo hl_hi
  have heq : Set.EqOn
      (fun t => ∫ u in (l t)..b₂, f (s' * (1 - t - u) + 0) / (u * (1 - t - u)))
      (fun t => ∫ u in (l t)..b₂, f (s' - s' * t - s' * u) / (u * (1 - t - u)))
      (Set.Icc a₁ b₁) := fun t _ =>
    intervalIntegral.integral_congr fun u _ => by
      have : s' * (1 - t - u) + 0 = s' - s' * t - s' * u := by ring
      rw [this]
  have h1t : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc a₁ b₁) :=
    continuousOn_const.div continuousOn_id fun t ht => (by linarith [ha₁, ht.1] : t ≠ 0)
  exact h1t.mul (hcont.congr fun t ht => (heq ht).symm)

private lemma outer_var_continuousOn_of_mono {a₁ b₁ a₂ b₂ : ℝ} {f l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_nn : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    ContinuousOn
      (fun t => (1 / t) * ∫ u in (l t)..b₂, f ((1 - t - u) / t) / (u * (1 - t - u)))
      (Set.Icc a₁ b₁) := by
  set M : ℝ := f 10 + 1
  have hM : 0 < M := by linarith [hf_nn 10 ⟨by norm_num, le_rfl⟩]
  have hf_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x ∧ f x ≤ M := fun x hx =>
    ⟨hf_nn x hx, (hf_mono hx ⟨by norm_num, le_rfl⟩ hx.2).trans (by dsimp [M]; linarith)⟩
  have hcont := inner_var_continuousOn (δ := 0) ha₁ hab₁ ha₂ hab₂ hb12 h1_lo h3_hi
    le_rfl (by norm_num) hM hf_mono hf_bd hl_lip hl_lo hl_hi
  have heq : Set.EqOn
      (fun t => ∫ u in (l t)..b₂, f ((1 - t - u) / t + 0) / (u * (1 - t - u)))
      (fun t => ∫ u in (l t)..b₂, f ((1 - t - u) / t) / (u * (1 - t - u)))
      (Set.Icc a₁ b₁) := fun t _ => by simp only [add_zero]
  have h1t : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc a₁ b₁) :=
    continuousOn_const.div continuousOn_id fun t ht => (by linarith [ha₁, ht.1] : t ≠ 0)
  exact h1t.mul (hcont.congr fun t ht => (heq ht).symm)

private lemma outer_fix_split_H_kN (k N₀ : ℕ) {a₁ b₁ a₂ b₂ s' : ℝ} {l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'0 : 0 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, (1 - H_kN k N₀ (s' - s' * t - s' * u)) / (u * (1 - t - u))) =
      (∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂, 1 / (u * (1 - t - u))) -
      (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) := by
  have h1_cont := outer_fix_continuousOn_of_mono (f := fun _ => (1 : ℝ)) ha₁ hab₁ ha₂ hb12
    hs'0 h1_lo h3_hi monotoneOn_const (fun _ _ => zero_le_one) hl_lip hl_lo hl_hi
  have hf_cont := outer_fix_continuousOn_of_mono (f := fun x => A_sieve x - H_kN k N₀ x)
    ha₁ hab₁ ha₂ hb12 hs'0 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀)
    (fun x hx => sub_nonneg.mpr (H_kN_le_A k N₀ hx.1 hx.2)) hl_lip hl_lo hl_hi
  have harg_13 : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc (l t) b₂,
      1 ≤ s' - s' * t - s' * u ∧ s' - s' * t - s' * u ≤ 3 := fun t ht u hu => by
    have hml := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
    have hmh := mul_le_mul_of_nonneg_left
      (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t ht]) hs'0.le
    exact ⟨by linarith, by linarith⟩
  have hH_eq : ∀ t ∈ Set.Icc a₁ b₁,
      (1 / t) * (∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) =
      (1 / t) * (∫ u in (l t)..b₂, 1 / (u * (1 - t - u))) -
      (1 / t) * (∫ u in (l t)..b₂, (A_sieve (s' - s' * t - s' * u) - H_kN k N₀ (s' - s' * t - s' * u)) /
        (u * (1 - t - u))) := fun t ht => by
    have hi1 := inner_fix_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 hs'0 h1_lo h3_hi
      monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
    have hif := inner_fix_integrable_of_mono (f := fun x => A_sieve x - H_kN k N₀ x) ha₁ ha₂ hb12
      hs'0 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀) ht (hl_lo t ht) (hl_hi t ht)
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (hl_hi t ht)] at hu
    have h13 := harg_13 t ht u hu
    rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]; ring
  have hsub : ∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u)) =
      (∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂, 1 / (u * (1 - t - u))) -
      (∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂,
        (A_sieve (s' - s' * t - s' * u) - H_kN k N₀ (s' - s' * t - s' * u)) / (u * (1 - t - u))) := by
    rw [← intervalIntegral.integral_sub (h1_cont.intervalIntegrable_of_Icc hab₁)
      (hf_cont.intervalIntegrable_of_Icc hab₁)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab₁] at ht
    exact hH_eq t ht
  have hlhs : (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, (1 - H_kN k N₀ (s' - s' * t - s' * u)) / (u * (1 - t - u))) =
      ∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂,
        (A_sieve (s' - s' * t - s' * u) - H_kN k N₀ (s' - s' * t - s' * u)) / (u * (1 - t - u)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab₁] at ht
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (hl_hi t ht)] at hu
    have h13 := harg_13 t ht u hu
    rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]
  linarith

private lemma outer_var_split_H_kN (k N₀ : ℕ) {a₁ b₁ a₂ b₂ : ℝ} {l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, (1 - H_kN k N₀ ((1 - t - u) / t)) / (u * (1 - t - u))) =
      (∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂, 1 / (u * (1 - t - u))) -
      (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u))) := by
  have h1_cont := outer_var_continuousOn_of_mono (f := fun _ => (1 : ℝ)) ha₁ hab₁ ha₂ hab₂ hb12
    h1_lo h3_hi monotoneOn_const (fun _ _ => zero_le_one) hl_lip hl_lo hl_hi
  have hf_cont := outer_var_continuousOn_of_mono (f := fun x => A_sieve x - H_kN k N₀ x)
    ha₁ hab₁ ha₂ hab₂ hb12 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀)
    (fun x hx => sub_nonneg.mpr (H_kN_le_A k N₀ hx.1 hx.2)) hl_lip hl_lo hl_hi
  have harg_13 : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc (l t) b₂,
      1 ≤ (1 - t - u) / t ∧ (1 - t - u) / t ≤ 3 := fun t ht u hu => by
    have ht_pos : 0 < t := by linarith [ha₁, ht.1]
    have hlo : (1 - b₁ - b₂) / b₁ ≤ (1 - t - u) / t := by
      rw [div_le_div_iff₀ (by linarith) ht_pos]
      have hnb : 0 ≤ 1 - b₂ := by linarith [ha₁, hb12]
      nlinarith [ht.2, hu.2, hnb]
    have hhi : (1 - t - u) / t ≤ (1 - a₁ - a₂) / a₁ := by
      rw [div_le_div_iff₀ ht_pos (by linarith)]
      have hna : 0 ≤ 1 - a₂ := by linarith [ha₁, hb12, hab₂]
      nlinarith [ht.1, hu.1, hl_lo t ht, hna]
    exact ⟨h1_lo.trans hlo, hhi.trans h3_hi⟩
  have hH_eq : ∀ t ∈ Set.Icc a₁ b₁,
      (1 / t) * (∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u))) =
      (1 / t) * (∫ u in (l t)..b₂, 1 / (u * (1 - t - u))) -
      (1 / t) * (∫ u in (l t)..b₂, (A_sieve ((1 - t - u) / t) - H_kN k N₀ ((1 - t - u) / t)) /
        (u * (1 - t - u))) := fun t ht => by
    have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 h1_lo h3_hi
      monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
    have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H_kN k N₀ x) ha₁ ha₂ hb12
      h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀) ht (hl_lo t ht) (hl_hi t ht)
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (hl_hi t ht)] at hu
    have h13 := harg_13 t ht u hu
    rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]; ring
  have hsub : ∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u)) =
      (∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂, 1 / (u * (1 - t - u))) -
      (∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂,
        (A_sieve ((1 - t - u) / t) - H_kN k N₀ ((1 - t - u) / t)) / (u * (1 - t - u))) := by
    rw [← intervalIntegral.integral_sub (h1_cont.intervalIntegrable_of_Icc hab₁)
      (hf_cont.intervalIntegrable_of_Icc hab₁)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab₁] at ht
    exact hH_eq t ht
  have hlhs : (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, (1 - H_kN k N₀ ((1 - t - u) / t)) / (u * (1 - t - u))) =
      ∫ t in a₁..b₁, (1 / t) * ∫ u in (l t)..b₂,
        (A_sieve ((1 - t - u) / t) - H_kN k N₀ ((1 - t - u) / t)) / (u * (1 - t - u)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab₁] at ht
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (hl_hi t ht)] at hu
    have h13 := harg_13 t ht u hu
    rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]
  linarith

private lemma tendsto_twoPrime_fix_H_kN (k : ℕ) {a₁ b₁ a₂ b₂ s' : ℝ} {l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'0 : 0 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    Tendsto (fun N₀ : ℕ => ∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u)))
      atTop (𝓝 (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_k k (s' - s' * t - s' * u) / (u * (1 - t - u)))) := by
  set C : ℝ := max 10 (|H_kN k 0 10| + 10)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  simp_rw [intervalIntegral.integral_of_le hab₁]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 125 * C)
    (fun N₀ => ?_) (MeasureTheory.integrableOn_const (by simp)) (fun N₀ => ?_) ?_
  · have h1_c := outer_fix_continuousOn_of_mono (f := fun _ => (1 : ℝ)) ha₁ hab₁ ha₂ hb12
      hs'0 h1_lo h3_hi monotoneOn_const (fun _ _ => zero_le_one) hl_lip hl_lo hl_hi
    have hf_c := outer_fix_continuousOn_of_mono (f := fun x => A_sieve x - H_kN k N₀ x)
      ha₁ hab₁ ha₂ hb12 hs'0 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀)
      (fun x hx => sub_nonneg.mpr (H_kN_le_A k N₀ hx.1 hx.2)) hl_lip hl_lo hl_hi
    have hdiff_c : ContinuousOn (fun t =>
        (1 / t) * ∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u)))
        (Set.Icc a₁ b₁) := by
      refine (h1_c.sub hf_c).congr fun t ht => ?_
      have hi1 := inner_fix_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 hs'0 h1_lo h3_hi
        monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
      have hif := inner_fix_integrable_of_mono (f := fun x => A_sieve x - H_kN k N₀ x) ha₁ ha₂ hb12
        hs'0 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀) ht (hl_lo t ht) (hl_hi t ht)
      simp only [Pi.sub_apply]
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (hl_hi t ht)] at hu
      have hlo : 1 ≤ s' - s' * t - s' * u := by
        have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
        linarith
      have hhi : s' - s' * t - s' * u ≤ 3 := by
        have := mul_le_mul_of_nonneg_left
          (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t ht]) hs'0.le
        linarith
      rw [A_sieve_eq_one (by linarith) hhi]; ring
    exact (hdiff_c.intervalIntegrable_of_Icc hab₁).1.aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have htI : t ∈ Set.Icc a₁ b₁ := ⟨ht.1.le, ht.2⟩
    have hlt_le : l t ≤ b₂ := hl_hi t htI
    have hinner_bd : ‖∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))‖ ≤
        25 * C * (b₂ - l t) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr hlt_le)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le hlt_le] at hu
      have hlo : 1 ≤ s' - s' * t - s' * u := by
        have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
        linarith
      have hhi : s' - s' * t - s' * u ≤ 3 := by
        have := mul_le_mul_of_nonneg_left
          (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t htI]) hs'0.le
        linarith
      have hnum : |H_kN k N₀ (s' - s' * t - s' * u)| ≤ C :=
        abs_H_kN_le_const k N₀ hlo (hhi.trans (by norm_num))
      have hden_ge : (1 / 25 : ℝ) ≤ u * (1 - t - u) := by
        have hu1 : (1 / 5 : ℝ) ≤ u := by linarith [ha₂, hl_lo t htI, hu.1]
        have hu2 : (1 / 5 : ℝ) ≤ 1 - t - u := by linarith [hb12, ht.2, hu.2]
        nlinarith
      have hden_pos : 0 < u * (1 - t - u) := lt_of_lt_of_le (by norm_num) hden_ge
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      exact (div_le_div₀ hC_pos.le hnum (by norm_num : (0 : ℝ) < 1 / 25) hden_ge).trans_eq (by ring)
    have hlen : b₂ - l t ≤ 1 := by linarith [ha₁, ha₂, hb12, hl_lo t htI, hab₁]
    have h1t_le : |1 / t| ≤ 5 := by
      rw [abs_of_pos (div_pos zero_lt_one (by linarith [ha₁, ht.1]))]
      exact (div_le_iff₀ (by linarith [ha₁, ht.1])).mpr (by linarith [ha₁, ht.1])
    rw [norm_mul, Real.norm_eq_abs]
    calc |1 / t| * ‖∫ u in (l t)..b₂, H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))‖
        ≤ 5 * (25 * C * (b₂ - l t)) := mul_le_mul h1t_le hinner_bd (norm_nonneg _) (by norm_num)
      _ ≤ 5 * (25 * C * 1) := by nlinarith
      _ = 125 * C := by ring
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have htI : t ∈ Set.Icc a₁ b₁ := ⟨ht.1.le, ht.2⟩
    have hlt_le : l t ≤ b₂ := hl_hi t htI
    refine Filter.Tendsto.const_mul (1 / t) ?_
    simp_rw [intervalIntegral.integral_of_le hlt_le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 25 * C)
      (fun N₀ => ?_) (MeasureTheory.integrableOn_const (by simp)) (fun N₀ => ?_) ?_
    · have hi1 := inner_fix_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 hs'0 h1_lo h3_hi
        monotoneOn_const htI (hl_lo t htI) hlt_le
      have hif := inner_fix_integrable_of_mono (f := fun x => A_sieve x - H_kN k N₀ x) ha₁ ha₂ hb12
        hs'0 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀) htI (hl_lo t htI) hlt_le
      have hsub : IntervalIntegrable
          (fun u => H_kN k N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) volume (l t) b₂ := by
        refine (hi1.sub hif).congr fun u hu => ?_
        rw [Set.uIoc_of_le hlt_le] at hu
        have hlo : 1 ≤ s' - s' * t - s' * u := by
          have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
          linarith
        have hhi : s' - s' * t - s' * u ≤ 3 := by
          have := mul_le_mul_of_nonneg_left
            (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t htI]) hs'0.le
          linarith
        rw [A_sieve_eq_one (by linarith) hhi]; ring
      exact hsub.1.aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have hlo : 1 ≤ s' - s' * t - s' * u := by
        have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
        linarith
      have hhi : s' - s' * t - s' * u ≤ 3 := by
        have := mul_le_mul_of_nonneg_left
          (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t htI]) hs'0.le
        linarith
      have hnum := abs_H_kN_le_const k N₀ hlo (hhi.trans (by norm_num))
      have hden_ge : (1 / 25 : ℝ) ≤ u * (1 - t - u) := by
        have hu1 : (1 / 5 : ℝ) ≤ u := by linarith [ha₂, hl_lo t htI, hu.1]
        have hu2 : (1 / 5 : ℝ) ≤ 1 - t - u := by linarith [hb12, ht.2, hu.2]
        nlinarith
      have hden_pos : 0 < u * (1 - t - u) := lt_of_lt_of_le (by norm_num) hden_ge
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      exact (div_le_div₀ hC_pos.le hnum (by norm_num : (0 : ℝ) < 1 / 25) hden_ge).trans_eq (by ring)
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have hlo : 1 ≤ s' - s' * t - s' * u := by
        have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
        linarith
      have hhi : s' - s' * t - s' * u ≤ 3 := by
        have := mul_le_mul_of_nonneg_left
          (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t htI]) hs'0.le
        linarith
      exact (tendsto_H_kN_atTop k hlo (hhi.trans (by norm_num))).div_const (u * (1 - t - u))

private lemma tendsto_twoPrime_var_H_kN (k : ℕ) {a₁ b₁ a₂ b₂ : ℝ} {l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    Tendsto (fun N₀ : ℕ => ∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u)))
      atTop (𝓝 (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_k k ((1 - t - u) / t) / (u * (1 - t - u)))) := by
  set C : ℝ := max 10 (|H_kN k 0 10| + 10)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have harg_13 : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc (l t) b₂,
      1 ≤ (1 - t - u) / t ∧ (1 - t - u) / t ≤ 3 := fun t ht u hu => by
    have ht_pos : 0 < t := by linarith [ha₁, ht.1]
    have hlo : (1 - b₁ - b₂) / b₁ ≤ (1 - t - u) / t := by
      rw [div_le_div_iff₀ (by linarith) ht_pos]
      have hnb : 0 ≤ 1 - b₂ := by linarith [ha₁, hb12]
      nlinarith [ht.2, hu.2, hnb]
    have hhi : (1 - t - u) / t ≤ (1 - a₁ - a₂) / a₁ := by
      rw [div_le_div_iff₀ ht_pos (by linarith)]
      have hna : 0 ≤ 1 - a₂ := by linarith [ha₁, hb12, hab₂]
      nlinarith [ht.1, hu.1, hl_lo t ht, hna]
    exact ⟨h1_lo.trans hlo, hhi.trans h3_hi⟩
  simp_rw [intervalIntegral.integral_of_le hab₁]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 125 * C)
    (fun N₀ => ?_) (MeasureTheory.integrableOn_const (by simp)) (fun N₀ => ?_) ?_
  · have h1_c := outer_var_continuousOn_of_mono (f := fun _ => (1 : ℝ)) ha₁ hab₁ ha₂ hab₂ hb12
      h1_lo h3_hi monotoneOn_const (fun _ _ => zero_le_one) hl_lip hl_lo hl_hi
    have hf_c := outer_var_continuousOn_of_mono (f := fun x => A_sieve x - H_kN k N₀ x)
      ha₁ hab₁ ha₂ hab₂ hb12 h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀)
      (fun x hx => sub_nonneg.mpr (H_kN_le_A k N₀ hx.1 hx.2)) hl_lip hl_lo hl_hi
    have hdiff_c : ContinuousOn (fun t =>
        (1 / t) * ∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u)))
        (Set.Icc a₁ b₁) := by
      refine (h1_c.sub hf_c).congr fun t ht => ?_
      have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 h1_lo h3_hi
        monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
      have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H_kN k N₀ x) ha₁ ha₂ hb12
        h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀) ht (hl_lo t ht) (hl_hi t ht)
      simp only [Pi.sub_apply]
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (hl_hi t ht)] at hu
      have h13 := harg_13 t ht u hu
      rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]; ring
    exact (hdiff_c.intervalIntegrable_of_Icc hab₁).1.aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have htI : t ∈ Set.Icc a₁ b₁ := ⟨ht.1.le, ht.2⟩
    have hlt_le : l t ≤ b₂ := hl_hi t htI
    have hinner_bd : ‖∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u))‖ ≤
        25 * C * (b₂ - l t) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr hlt_le)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le hlt_le] at hu
      have h13 := harg_13 t htI u ⟨hu.1.le, hu.2⟩
      have hnum := abs_H_kN_le_const k N₀ h13.1 (h13.2.trans (by norm_num))
      have hden_ge : (1 / 25 : ℝ) ≤ u * (1 - t - u) := by
        have hu1 : (1 / 5 : ℝ) ≤ u := by linarith [ha₂, hl_lo t htI, hu.1]
        have hu2 : (1 / 5 : ℝ) ≤ 1 - t - u := by linarith [hb12, ht.2, hu.2]
        nlinarith
      have hden_pos : 0 < u * (1 - t - u) := lt_of_lt_of_le (by norm_num) hden_ge
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      exact (div_le_div₀ hC_pos.le hnum (by norm_num : (0 : ℝ) < 1 / 25) hden_ge).trans_eq (by ring)
    have hlen : b₂ - l t ≤ 1 := by linarith [ha₁, ha₂, hb12, hl_lo t htI, hab₁]
    have h1t_le : |1 / t| ≤ 5 := by
      rw [abs_of_pos (div_pos zero_lt_one (by linarith [ha₁, ht.1]))]
      exact (div_le_iff₀ (by linarith [ha₁, ht.1])).mpr (by linarith [ha₁, ht.1])
    rw [norm_mul, Real.norm_eq_abs]
    calc |1 / t| * ‖∫ u in (l t)..b₂, H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u))‖
        ≤ 5 * (25 * C * (b₂ - l t)) := mul_le_mul h1t_le hinner_bd (norm_nonneg _) (by norm_num)
      _ ≤ 5 * (25 * C * 1) := by nlinarith
      _ = 125 * C := by ring
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have htI : t ∈ Set.Icc a₁ b₁ := ⟨ht.1.le, ht.2⟩
    have hlt_le : l t ≤ b₂ := hl_hi t htI
    refine Filter.Tendsto.const_mul (1 / t) ?_
    simp_rw [intervalIntegral.integral_of_le hlt_le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 25 * C)
      (fun N₀ => ?_) (MeasureTheory.integrableOn_const (by simp)) (fun N₀ => ?_) ?_
    · have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 h1_lo h3_hi
        monotoneOn_const htI (hl_lo t htI) hlt_le
      have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H_kN k N₀ x) ha₁ ha₂ hb12
        h1_lo h3_hi (A_sub_H_kN_monotoneOn k N₀) htI (hl_lo t htI) hlt_le
      have hsub : IntervalIntegrable
          (fun u => H_kN k N₀ ((1 - t - u) / t) / (u * (1 - t - u))) volume (l t) b₂ := by
        refine (hi1.sub hif).congr fun u hu => ?_
        rw [Set.uIoc_of_le hlt_le] at hu
        have h13 := harg_13 t htI u ⟨hu.1.le, hu.2⟩
        rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]; ring
      exact hsub.1.aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have h13 := harg_13 t htI u ⟨hu.1.le, hu.2⟩
      have hnum := abs_H_kN_le_const k N₀ h13.1 (h13.2.trans (by norm_num))
      have hden_ge : (1 / 25 : ℝ) ≤ u * (1 - t - u) := by
        have hu1 : (1 / 5 : ℝ) ≤ u := by linarith [ha₂, hl_lo t htI, hu.1]
        have hu2 : (1 / 5 : ℝ) ≤ 1 - t - u := by linarith [hb12, ht.2, hu.2]
        nlinarith
      have hden_pos : 0 < u * (1 - t - u) := lt_of_lt_of_le (by norm_num) hden_ge
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      exact (div_le_div₀ hC_pos.le hnum (by norm_num : (0 : ℝ) < 1 / 25) hden_ge).trans_eq (by ring)
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have h13 := harg_13 t htI u ⟨hu.1.le, hu.2⟩
      exact (tendsto_H_kN_atTop k h13.1 (h13.2.trans (by norm_num))).div_const (u * (1 - t - u))

private lemma twoPrime_fix_H_lim_le_H_k (k : ℕ) {a₁ b₁ a₂ b₂ s' : ℝ} {l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'0 : 0 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_lim (s' - s' * t - s' * u) / (u * (1 - t - u))) ≤
      ∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_k k (s' - s' * t - s' * u) / (u * (1 - t - u)) := by
  have hint_fn : ∀ (H : ℝ → ℝ), MonotoneOn (fun x => A_sieve x - H x) (Set.Icc 1 10) →
      (∀ x ∈ Set.Icc (1 : ℝ) 10, H x ≤ A_sieve x) →
      IntervalIntegrable (fun t => (1 / t) *
        ∫ u in (l t)..b₂, H (s' - s' * t - s' * u) / (u * (1 - t - u))) volume a₁ b₁ := fun H hM hle => by
    have h1_c := outer_fix_continuousOn_of_mono (f := fun _ => (1 : ℝ)) ha₁ hab₁ ha₂ hb12
      hs'0 h1_lo h3_hi monotoneOn_const (fun _ _ => zero_le_one) hl_lip hl_lo hl_hi
    have hf_c := outer_fix_continuousOn_of_mono (f := fun x => A_sieve x - H x) ha₁ hab₁ ha₂ hb12
      hs'0 h1_lo h3_hi hM (fun x hx => sub_nonneg.mpr (hle x hx)) hl_lip hl_lo hl_hi
    refine ((h1_c.sub hf_c).congr fun t ht => ?_).intervalIntegrable_of_Icc hab₁
    have hi1 := inner_fix_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 hs'0 h1_lo h3_hi
      monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
    have hif := inner_fix_integrable_of_mono (f := fun x => A_sieve x - H x) ha₁ ha₂ hb12
      hs'0 h1_lo h3_hi hM ht (hl_lo t ht) (hl_hi t ht)
    simp only [Pi.sub_apply]
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (hl_hi t ht)] at hu
    have hlo : 1 ≤ s' - s' * t - s' * u := by
      have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
      linarith
    have hhi : s' - s' * t - s' * u ≤ 3 := by
      have := mul_le_mul_of_nonneg_left
        (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t ht]) hs'0.le
      linarith
    rw [A_sieve_eq_one (by linarith) hhi]; ring
  refine intervalIntegral.integral_mono_on hab₁
    (hint_fn H_lim A_sub_H_lim_monotoneOn (fun x hx => H_lim_le_A hx.1 hx.2))
    (hint_fn (H_k k) (A_sub_H_k_monotoneOn k) (fun x hx => H_k_le_A k hx.1 hx.2))
    fun t ht => mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith [ha₁, ht.1]))
  have hi_H : ∀ (H : ℝ → ℝ), MonotoneOn (fun x => A_sieve x - H x) (Set.Icc 1 10) →
      IntervalIntegrable (fun u => H (s' - s' * t - s' * u) / (u * (1 - t - u))) volume (l t) b₂ := fun H hM => by
    have hi1 := inner_fix_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 hs'0 h1_lo h3_hi
      monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
    have hif := inner_fix_integrable_of_mono (f := fun x => A_sieve x - H x) ha₁ ha₂ hb12
      hs'0 h1_lo h3_hi hM ht (hl_lo t ht) (hl_hi t ht)
    refine (hi1.sub hif).congr fun u hu => ?_
    rw [Set.uIoc_of_le (hl_hi t ht)] at hu
    have hlo : 1 ≤ s' - s' * t - s' * u := by
      have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
      linarith
    have hhi : s' - s' * t - s' * u ≤ 3 := by
      have := mul_le_mul_of_nonneg_left
        (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t ht]) hs'0.le
      linarith
    rw [A_sieve_eq_one (by linarith) hhi]; ring
  refine intervalIntegral.integral_mono_on (hl_hi t ht)
    (hi_H H_lim A_sub_H_lim_monotoneOn) (hi_H (H_k k) (A_sub_H_k_monotoneOn k)) fun u hu => ?_
  have hlo : 1 ≤ s' - s' * t - s' * u := by
    have := mul_le_mul_of_nonneg_left (show 1 - b₁ - b₂ ≤ 1 - t - u by linarith [ht.2, hu.2]) hs'0.le
    linarith
  have hhi : s' - s' * t - s' * u ≤ 3 := by
    have := mul_le_mul_of_nonneg_left
      (show 1 - t - u ≤ 1 - a₁ - a₂ by linarith [ht.1, hu.1, hl_lo t ht]) hs'0.le
    linarith
  exact div_le_div_of_nonneg_right (H_lim_le_H_k k hlo (hhi.trans (by norm_num)))
    (mul_nonneg (by linarith [ha₂, hl_lo t ht, hu.1]) (by linarith [hb12, ht.2, hu.2]))

private lemma twoPrime_var_H_lim_le_H_k (k : ℕ) {a₁ b₁ a₂ b₂ : ℝ} {l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    (∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_lim ((1 - t - u) / t) / (u * (1 - t - u))) ≤
      ∫ t in a₁..b₁, (1 / t) *
        ∫ u in (l t)..b₂, H_k k ((1 - t - u) / t) / (u * (1 - t - u)) := by
  have harg_13 : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc (l t) b₂,
      1 ≤ (1 - t - u) / t ∧ (1 - t - u) / t ≤ 3 := fun t ht u hu => by
    have ht_pos : 0 < t := by linarith [ha₁, ht.1]
    have hlo : (1 - b₁ - b₂) / b₁ ≤ (1 - t - u) / t := by
      rw [div_le_div_iff₀ (by linarith) ht_pos]
      have hnb : 0 ≤ 1 - b₂ := by linarith [ha₁, hb12]
      nlinarith [ht.2, hu.2, hnb]
    have hhi : (1 - t - u) / t ≤ (1 - a₁ - a₂) / a₁ := by
      rw [div_le_div_iff₀ ht_pos (by linarith)]
      have hna : 0 ≤ 1 - a₂ := by linarith [ha₁, hb12, hab₂]
      nlinarith [ht.1, hu.1, hl_lo t ht, hna]
    exact ⟨h1_lo.trans hlo, hhi.trans h3_hi⟩
  have hint_fn : ∀ (H : ℝ → ℝ), MonotoneOn (fun x => A_sieve x - H x) (Set.Icc 1 10) →
      (∀ x ∈ Set.Icc (1 : ℝ) 10, H x ≤ A_sieve x) →
      IntervalIntegrable (fun t => (1 / t) *
        ∫ u in (l t)..b₂, H ((1 - t - u) / t) / (u * (1 - t - u))) volume a₁ b₁ := fun H hM hle => by
    have h1_c := outer_var_continuousOn_of_mono (f := fun _ => (1 : ℝ)) ha₁ hab₁ ha₂ hab₂ hb12
      h1_lo h3_hi monotoneOn_const (fun _ _ => zero_le_one) hl_lip hl_lo hl_hi
    have hf_c := outer_var_continuousOn_of_mono (f := fun x => A_sieve x - H x) ha₁ hab₁ ha₂ hab₂ hb12
      h1_lo h3_hi hM (fun x hx => sub_nonneg.mpr (hle x hx)) hl_lip hl_lo hl_hi
    refine ((h1_c.sub hf_c).congr fun t ht => ?_).intervalIntegrable_of_Icc hab₁
    have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 h1_lo h3_hi
      monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
    have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H x) ha₁ ha₂ hb12
      h1_lo h3_hi hM ht (hl_lo t ht) (hl_hi t ht)
    simp only [Pi.sub_apply]
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (hl_hi t ht)] at hu
    have h13 := harg_13 t ht u hu
    rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]; ring
  refine intervalIntegral.integral_mono_on hab₁
    (hint_fn H_lim A_sub_H_lim_monotoneOn (fun x hx => H_lim_le_A hx.1 hx.2))
    (hint_fn (H_k k) (A_sub_H_k_monotoneOn k) (fun x hx => H_k_le_A k hx.1 hx.2))
    fun t ht => mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith [ha₁, ht.1]))
  have hi_H : ∀ (H : ℝ → ℝ), MonotoneOn (fun x => A_sieve x - H x) (Set.Icc 1 10) →
      IntervalIntegrable (fun u => H ((1 - t - u) / t) / (u * (1 - t - u))) volume (l t) b₂ := fun H hM => by
    have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) ha₁ ha₂ hb12 h1_lo h3_hi
      monotoneOn_const ht (hl_lo t ht) (hl_hi t ht)
    have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H x) ha₁ ha₂ hb12
      h1_lo h3_hi hM ht (hl_lo t ht) (hl_hi t ht)
    refine (hi1.sub hif).congr fun u hu => ?_
    rw [Set.uIoc_of_le (hl_hi t ht)] at hu
    have h13 := harg_13 t ht u ⟨hu.1.le, hu.2⟩
    rw [A_sieve_eq_one (by linarith [h13.1]) h13.2]; ring
  refine intervalIntegral.integral_mono_on (hl_hi t ht)
    (hi_H H_lim A_sub_H_lim_monotoneOn) (hi_H (H_k k) (A_sub_H_k_monotoneOn k)) fun u hu => ?_
  have h13 := harg_13 t ht u hu
  exact div_le_div_of_nonneg_right (H_lim_le_H_k k h13.1 (h13.2.trans (by norm_num)))
    (mul_nonneg (by linarith [ha₂, hl_lo t ht, hu.1]) (by linarith [hb12, ht.2, hu.2]))

private lemma outer_var_merge_78 {s' κ₁ κ₂ : ℝ} {H : ℝ → ℝ}
    (hinv_s' : (1 / 5 : ℝ) ≤ 1 / s') (hinv_s'1 : 1 / s' ≤ 1 / κ₁) (hinv_12 : 1 / κ₁ ≤ 1 / κ₂)
    (hb7_sum : 1 / κ₁ + 1 / κ₁ ≤ 4 / 5) (hb8_sum : 1 / κ₁ + 1 / κ₂ ≤ 4 / 5)
    (h1_lo7 : 1 ≤ (1 - 1 / κ₁ - 1 / κ₁) / (1 / κ₁))
    (h3_hi7 : (1 - 1 / s' - 1 / s') / (1 / s') ≤ 3)
    (h1_lo8 : 1 ≤ (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁))
    (h3_hi8 : (1 - 1 / s' - 1 / κ₁) / (1 / s') ≤ 3)
    (hM : MonotoneOn (fun x => A_sieve x - H x) (Set.Icc 1 10))
    (hle : ∀ x ∈ Set.Icc (1 : ℝ) 10, H x ≤ A_sieve x) :
    (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₁), H ((1 - t - u) / t) / (u * (1 - t - u))) +
    (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₁)..(1 / κ₂), H ((1 - t - u) / t) / (u * (1 - t - u))) =
    ∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H ((1 - t - u) / t) / (u * (1 - t - u)) := by
  have houter_int : ∀ (a₂ b₂ : ℝ) (l : ℝ → ℝ),
      1 / 5 ≤ a₂ → a₂ ≤ b₂ → 1 / κ₁ + b₂ ≤ 4 / 5 →
      1 ≤ (1 - 1 / κ₁ - b₂) / (1 / κ₁) → (1 - 1 / s' - a₂) / (1 / s') ≤ 3 →
      (∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|) →
      (∀ t ∈ Set.Icc (1 / s') (1 / κ₁), a₂ ≤ l t) →
      (∀ t ∈ Set.Icc (1 / s') (1 / κ₁), l t ≤ b₂) →
      IntervalIntegrable (fun t => (1 / t) *
        ∫ u in (l t)..b₂, H ((1 - t - u) / t) / (u * (1 - t - u))) volume (1 / s') (1 / κ₁) :=
    fun a₂ b₂ l ha₂ hab₂ hb12 h1l h3h hlip hlo hhi => by
      have h1_c := outer_var_continuousOn_of_mono (f := fun _ => (1 : ℝ)) hinv_s' hinv_s'1
        ha₂ hab₂ hb12 h1l h3h monotoneOn_const (fun _ _ => zero_le_one) hlip hlo hhi
      have hf_c := outer_var_continuousOn_of_mono (f := fun x => A_sieve x - H x) hinv_s' hinv_s'1
        ha₂ hab₂ hb12 h1l h3h hM (fun x hx => sub_nonneg.mpr (hle x hx)) hlip hlo hhi
      refine ((h1_c.sub hf_c).congr fun t ht => ?_).intervalIntegrable_of_Icc hinv_s'1
      have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) hinv_s' ha₂ hb12 h1l h3h
        monotoneOn_const ht (hlo t ht) (hhi t ht)
      have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H x) hinv_s' ha₂ hb12
        h1l h3h hM ht (hlo t ht) (hhi t ht)
      simp only [Pi.sub_apply]
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hif]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (hhi t ht)] at hu
      have ht_pos : 0 < t := by linarith [hinv_s', ht.1]
      have hlo_arg : 1 ≤ (1 - t - u) / t := h1l.trans (by
        rw [div_le_div_iff₀ (by linarith) ht_pos]
        have hnb : 0 ≤ 1 - b₂ := by linarith [hinv_s', hinv_s'1, hb12]
        nlinarith [ht.2, hu.2, hnb])
      have hhi_arg : (1 - t - u) / t ≤ 3 :=
        (show (1 - t - u) / t ≤ (1 - 1 / s' - a₂) / (1 / s') from by
          rw [div_le_div_iff₀ ht_pos (by linarith)]
          have hna : 0 ≤ 1 - a₂ := by linarith [hinv_s', hinv_s'1, hb12, hab₂]
          nlinarith [ht.1, hu.1, hlo t ht, hna]).trans h3h
      rw [A_sieve_eq_one (by linarith) hhi_arg]; ring
  have hi7 := houter_int (1 / s') (1 / κ₁) id hinv_s' hinv_s'1 hb7_sum h1_lo7 h3_hi7
    (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2)
  have hi8 := houter_int (1 / κ₁) (1 / κ₂) (fun _ => 1 / κ₁) (hinv_s'.trans hinv_s'1) hinv_12
    hb8_sum h1_lo8 h3_hi8 (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ _ => hinv_12)
  dsimp only [id] at hi7
  rw [← intervalIntegral.integral_add hi7 hi8]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hinv_s'1] at ht
  rw [← mul_add]
  congr 1
  have hinner_H : ∀ (a₂ b₂ l : ℝ),
      1 / 5 ≤ a₂ → a₂ ≤ b₂ → 1 / κ₁ + b₂ ≤ 4 / 5 →
      1 ≤ (1 - 1 / κ₁ - b₂) / (1 / κ₁) → (1 - 1 / s' - a₂) / (1 / s') ≤ 3 →
      a₂ ≤ l → l ≤ b₂ →
      IntervalIntegrable (fun u => H ((1 - t - u) / t) / (u * (1 - t - u))) volume l b₂ :=
    fun a₂ b₂ l ha₂ hab₂ hb12 h1l h3h hlo hhi => by
      have hi1 := inner_var_integrable_of_mono (f := fun _ => (1 : ℝ)) hinv_s' ha₂ hb12 h1l h3h
        monotoneOn_const ht hlo hhi
      have hif := inner_var_integrable_of_mono (f := fun x => A_sieve x - H x) hinv_s' ha₂ hb12
        h1l h3h hM ht hlo hhi
      refine (hi1.sub hif).congr fun u hu => ?_
      rw [Set.uIoc_of_le hhi] at hu
      have ht_pos : 0 < t := by linarith [hinv_s', ht.1]
      have hlo_arg : 1 ≤ (1 - t - u) / t := h1l.trans (by
        rw [div_le_div_iff₀ (by linarith) ht_pos]
        have hnb : 0 ≤ 1 - b₂ := by linarith [hinv_s', hinv_s'1, hb12]
        nlinarith [ht.2, hu.2, hnb])
      have hhi_arg : (1 - t - u) / t ≤ 3 :=
        (show (1 - t - u) / t ≤ (1 - 1 / s' - a₂) / (1 / s') from by
          rw [div_le_div_iff₀ ht_pos (by linarith)]
          have hna : 0 ≤ 1 - a₂ := by linarith [hinv_s', hinv_s'1, hb12, hab₂]
          nlinarith [ht.1, hu.1, hlo, hna]).trans h3h
      rw [A_sieve_eq_one (by linarith) hhi_arg]; ring
  exact intervalIntegral.integral_add_adjacent_intervals
    (hinner_H (1 / s') (1 / κ₁) t hinv_s' hinv_s'1 hb7_sum h1_lo7 h3_hi7 ht.1 ht.2)
    (hinner_H (1 / κ₁) (1 / κ₂) (1 / κ₁) (hinv_s'.trans hinv_s'1) hinv_12 hb8_sum h1_lo8 h3_hi8
      le_rfl hinv_12)

/-! ### 2. Exact Log-Integral Main-Term Identity for Lemma 5.2 -/

private lemma integral_log_t_sub_one_div_t_split {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in (2 : ℝ)..a, Real.log (t - 1) / t) + (∫ t in a..b, Real.log (t - 1) / t) =
      ∫ t in (2 : ℝ)..b, Real.log (t - 1) / t := by
  have hint : ∀ x y : ℝ, 1 < x → 1 < y →
      IntervalIntegrable (fun t : ℝ => Real.log (t - 1) / t) volume x y := fun x y hx hy => by
    refine ContinuousOn.intervalIntegrable ?_
    have hmin : 1 < min x y := lt_min hx hy
    have hcont : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t) (Set.Icc (min x y) (max x y)) :=
      ((continuousOn_id.sub continuousOn_const).log fun t ht => by
        change t - 1 ≠ 0; linarith [ht.1, hmin]).div
        continuousOn_id fun t ht => (by linarith [ht.1, hmin] : t ≠ 0)
    rwa [Set.uIcc]
  exact intervalIntegral.integral_add_adjacent_intervals (hint 2 a (by norm_num) ha) (hint a b ha hb)

private lemma integral_log_cx_sub_one_split {c a m b : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hb : b < 1) (hca : 1 < c * a) :
    (∫ t in a..m, Real.log (c * t - 1) / (t * (1 - t))) +
      (∫ t in m..b, Real.log (c * t - 1) / (t * (1 - t))) =
      ∫ t in a..b, Real.log (c * t - 1) / (t * (1 - t)) := by
  have hc : 0 < c := by nlinarith
  have hint : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun t : ℝ => Real.log (c * t - 1) / (t * (1 - t))) volume x y :=
    fun x y hax hxy hyb => by
      refine ContinuousOn.intervalIntegrable_of_Icc hxy ?_
      refine ((continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).log
        fun t ht => ?_).div
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun t ht => by
          change t * (1 - t) ≠ 0
          exact (mul_pos (by linarith [ha, hax, ht.1]) (by linarith [hb, hyb, ht.2])).ne'
      change c * t - 1 ≠ 0
      have := mul_le_mul_of_nonneg_left (hax.trans ht.1) hc.le
      linarith
  exact intervalIntegral.integral_add_adjacent_intervals (hint a m le_rfl ham (hmb.trans le_rfl))
    (hint m b ham hmb le_rfl)

private lemma lemma_5_2_main_term_eq {s s' κ₁ κ₂ κ₃ : ℝ}
    (hs2 : 2 ≤ s) (hs3 : s ≤ 3) (hsκ₃ : s ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁)
    (hκ₁3 : 3 ≤ κ₁) (hκ₁s' : κ₁ ≤ s') (hs'5 : s' ≤ 5) (hκ₃_gt2 : 2 < κ₃) :
    5 * A_sieve s -
      (4 * A_sieve s' + A_sieve κ₁ -
        (∫ t in (1 - 1 / s)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) -
        (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) -
        (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) +
        (∫ t in (1 / s')..(1 / κ₂), (1 / t) * ∫ u in t..(1 / κ₂), 1 / (u * (1 - t - u))) +
        (∫ t in (1 / s')..(1 / κ₁), (1 / t) * ∫ u in (1 / κ₂)..(1 / κ₃), 1 / (u * (1 - t - u))) +
        (∫ t in (1 / s')..(1 / κ₁), (1 / t) * ∫ u in t..(1 / κ₁), 1 / (u * (1 - t - u))) +
        (∫ t in (1 / s')..(1 / κ₁), (1 / t) * ∫ u in (1 / κ₁)..(1 / κ₂), 1 / (u * (1 - t - u))) +
        2 * (C_om * vol_I2_3 s s' κ₁ κ₂ κ₃ + vol_I2_456 s s' κ₁ κ₂ κ₃)) =
    5 * Psi2_cf s s' κ₁ κ₂ κ₃ := by
  have hs'3 : 3 ≤ s' := hκ₁3.trans hκ₁s'
  have hAs : A_sieve s = 1 := A_sieve_eq_one (by linarith) hs3
  have hAs' : A_sieve s' = 1 + ∫ t in (2 : ℝ)..(s' - 1), Real.log (t - 1) / t :=
    A_sieve_eq_one_add_integral hs'3 hs'5
  have hAκ₁ : A_sieve κ₁ = 1 + ∫ t in (2 : ℝ)..(κ₁ - 1), Real.log (t - 1) / t :=
    A_sieve_eq_one_add_integral hκ₁3 (hκ₁s'.trans hs'5)
  have htri5 := fubini_triangle_id (a := s') (b := κ₂) (by linarith) (hκ₂₁.le.trans hκ₁s')
  have hrect6 := fubini_rect_id (a := s') (b := κ₁) (c := κ₂) (d := κ₃) hκ₃_gt2 hκ₃₂.le hκ₂₁.le hκ₁s'
  have htri7 := fubini_triangle_id (a := s') (b := κ₁) (by linarith) hκ₁s'
  have hrect8 := fubini_rect_id (a := s') (b := κ₁) (c := κ₁) (d := κ₂) (by linarith) hκ₂₁.le le_rfl hκ₁s'
  have hlog_κ₂ := integral_log_t_sub_one_div_t_split (a := κ₂ - 1) (b := s' - 1) (by linarith) (by linarith)
  have hlog_κ₁ := integral_log_t_sub_one_div_t_split (a := κ₁ - 1) (b := s' - 1) (by linarith) (by linarith)
  have hinv32 : 1 / κ₂ ≤ 1 / κ₃ := one_div_le_one_div_of_le (by linarith) hκ₃₂.le
  have hinv21 : 1 / κ₁ ≤ 1 / κ₂ := one_div_le_one_div_of_le (by linarith) hκ₂₁.le
  have hinv1s' : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le (by linarith) hκ₁s'
  have h1mκ₃_pos : 0 < 1 - 1 / κ₃ := by
    have : 1 / κ₃ < 1 / 2 := (one_div_lt_one_div (by linarith) (by norm_num)).mpr hκ₃_gt2
    linarith
  have h1mκ₂_pos : 0 < 1 - 1 / κ₂ := by linarith
  have h1ms'_lt1 : 1 - 1 / s' < 1 := by
    have : 0 < 1 / s' := div_pos zero_lt_one (by linarith); linarith
  have h1mκ₁_lt1 : 1 - 1 / κ₁ < 1 := by
    have : 0 < 1 / κ₁ := div_pos zero_lt_one (by linarith); linarith
  have hκ₁_prod : 1 < κ₁ * (1 - 1 / κ₃) := by
    have h1 : (1 / 2 : ℝ) < 1 - 1 / κ₃ := by
      have : 1 / κ₃ < 1 / 2 := (one_div_lt_one_div (by linarith) (by norm_num)).mpr hκ₃_gt2
      linarith
    nlinarith
  have hs'_prod3 : 1 < s' * (1 - 1 / κ₃) := by nlinarith
  have hs'_prod2 : 1 < s' * (1 - 1 / κ₂) := by nlinarith
  have hsp_s'32 := integral_log_cx_sub_one_split (c := s') (a := 1 - 1 / κ₃) (m := 1 - 1 / κ₂)
    (b := 1 - 1 / s') h1mκ₃_pos (by linarith) (by linarith) h1ms'_lt1 hs'_prod3
  have hsp_s'21 := integral_log_cx_sub_one_split (c := s') (a := 1 - 1 / κ₂) (m := 1 - 1 / κ₁)
    (b := 1 - 1 / s') h1mκ₂_pos (by linarith) (by linarith) h1ms'_lt1 hs'_prod2
  have hsp_κ₁ := integral_log_cx_sub_one_split (c := κ₁) (a := 1 - 1 / κ₃) (m := 1 - 1 / κ₂)
    (b := 1 - 1 / κ₁) h1mκ₃_pos (by linarith) (by linarith) h1mκ₁_lt1 hκ₁_prod
  rw [hAs, hAs', hAκ₁, htri5, hrect6, htri7, hrect8]
  unfold Psi2_cf
  linarith

/-! ### 3. Wu (2004) Lemma 5.2 and Proposition 4 -/

private lemma combine_5_ineq
    {Phi_s Phi_s' Phi_k1 G2 G3 G4 G5 G6 G7 G8 G9_21
     As As' Ak1 Hs' Hk1 L2 L3 L4 h2 h3 h4 I5 H5 I6 H6 I7 H7 I8 H8 H78 S921
     Psi2 ε Θ : ℝ}
    (h42 : 5 * Phi_s ≤ 4 * Phi_s' + Phi_k1 - G2 - G3 - G4 + G5 + G6 + G7 + G8 + G9_21)
    (hp1 : Phi_s' ≤ (As' - Hs') * Θ)
    (hp2 : Phi_k1 ≤ (Ak1 - Hk1) * Θ)
    (hG2 : (L2 + h2 - ε / 2) * Θ ≤ G2)
    (hG3 : (L3 + h3 - ε / 2) * Θ ≤ G3)
    (hG4 : (L4 + h4 - ε / 2) * Θ ≤ G4)
    (hG5 : G5 ≤ (I5 - H5 + ε / 2) * Θ)
    (hG6 : G6 ≤ (I6 - H6 + ε / 2) * Θ)
    (hG7 : G7 ≤ (I7 - H7 + ε / 2) * Θ)
    (hG8 : G8 ≤ (I8 - H8 + ε / 2) * Θ)
    (hG9 : G9_21 ≤ (S921 + ε / 2) * Θ)
    (hmain : 5 * As - (4 * As' + Ak1 - L2 - L3 - L4 + I5 + I6 + I7 + I8 + S921) = 5 * Psi2)
    (hmg : H7 + H8 = H78)
    (hε : 0 ≤ ε) (hΘ : 0 < Θ) :
    Psi2 + (4 / 5) * Hs' + (1 / 5) * Hk1 + (1 / 5) * h2 + (1 / 5) * h3 + (1 / 5) * h4 +
      (1 / 5) * H5 + (1 / 5) * H6 + (1 / 5) * H78 - ε ≤ As - Phi_s / Θ := by
  have h5_ub : 5 * Phi_s ≤
      (5 * (As - (Psi2 + (4 / 5) * Hs' + (1 / 5) * Hk1 + (1 / 5) * h2 + (1 / 5) * h3 +
        (1 / 5) * h4 + (1 / 5) * H5 + (1 / 5) * H6 + (1 / 5) * H78 - ε))) * Θ := by
    have hεΘ : 0 ≤ ε * Θ := mul_nonneg hε hΘ.le
    have hid :
        5 * (As - (Psi2 + (4 / 5) * Hs' + (1 / 5) * Hk1 + (1 / 5) * h2 + (1 / 5) * h3 +
          (1 / 5) * h4 + (1 / 5) * H5 + (1 / 5) * H6 + (1 / 5) * H78 - ε)) =
        4 * (As' - Hs') + (Ak1 - Hk1) - (L2 + h2 - ε / 2) - (L3 + h3 - ε / 2) -
          (L4 + h4 - ε / 2) + (I5 - H5 + ε / 2) + (I6 - H6 + ε / 2) + (I7 - H7 + ε / 2) +
          (I8 - H8 + ε / 2) + (S921 + ε / 2) + ε := by linarith
    rw [hid]
    nlinarith
  have hdiv : Phi_s / Θ ≤
      As - (Psi2 + (4 / 5) * Hs' + (1 / 5) * Hk1 + (1 / 5) * h2 + (1 / 5) * h3 +
        (1 / 5) * h4 + (1 / 5) * H5 + (1 / 5) * H6 + (1 / 5) * H78 - ε) :=
    (div_le_iff₀ hΘ).mpr (by linarith)
  linarith

private lemma lemma_4_2_Phi_sum {k N : ℕ} (hN4 : 4 ≤ N) (spec : FactorSpec k N)
    {s s' κ₁ κ₂ κ₃ : ℝ} (hinv_s'1 : 1 / s' ≤ 1 / κ₁) (hinv_12 : 1 / κ₁ ≤ 1 / κ₂)
    (hinv_23 : 1 / κ₂ ≤ 1 / κ₃) (hinv_3s : 1 / κ₃ ≤ 1 / s) :
    let z0 := fun d : ℕ => (dBar N d) ^ (1 / s')
    let z1 := fun d : ℕ => (dBar N d) ^ (1 / κ₁)
    let z2 := fun d : ℕ => (dBar N d) ^ (1 / κ₂)
    let z3 := fun d : ℕ => (dBar N d) ^ (1 / κ₃)
    let z4 := fun d : ℕ => (dBar N d) ^ (1 / s)
    5 * Phi N spec.Vs s ≤
      4 * Phi N spec.Vs s' + Phi N spec.Vs κ₁ -
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma2 N d (z0 d) (z4 d)) -
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma3 N d (z0 d) (z2 d)) -
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma4 N d (z0 d) (z3 d)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma5 N d (z0 d) (z2 d)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma6 N d (z0 d) (z1 d) (z2 d) (z3 d)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma7 N d (z0 d) (z1 d)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * Gamma8 N d (z0 d) (z1 d) (z2 d)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma9 N d (z1 d) (z3 d) + Gamma10 N d (z1 d) (z2 d) (z4 d) +
         Gamma11 N d (z1 d) (z2 d) (z3 d) + Gamma12 N d (z0 d) (z1 d) (z3 d) (z4 d) +
         Gamma13 N d (z0 d) (z1 d) (z2 d) (z4 d) + Gamma14 N d (z0 d) (z1 d) (z2 d) (z4 d) +
         Gamma15 N d (z1 d) (z2 d) (z3 d) (z4 d) + Gamma16 N d (z2 d) (z3 d) +
         Gamma17 N d (z2 d) (z3 d) (z4 d) + Gamma18 N d (z2 d) (z3 d) (z4 d) +
         Gamma19 N d (z1 d) (z2 d) (z3 d) (z4 d) + Gamma20 N d (z2 d) (z3 d) (z4 d) +
         Gamma21 N d (z3 d) (z4 d))) := by
  intro z0 z1 z2 z3 z4
  unfold Phi
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hw : sigmaWeight N spec.Vs d = 0
  · simp [hw]
  · have hdBar1 : 1 ≤ dBar N d := (Wlevel_ge_one k (by omega)).trans (dBar_ge_W (by omega) spec hw)
    have hz01 : z0 d ≤ z1 d := Real.rpow_le_rpow_of_exponent_le hdBar1 hinv_s'1
    have hz12 : z1 d ≤ z2 d := Real.rpow_le_rpow_of_exponent_le hdBar1 hinv_12
    have hz23 : z2 d ≤ z3 d := Real.rpow_le_rpow_of_exponent_le hdBar1 hinv_23
    have hz34 : z3 d ≤ z4 d := Real.rpow_le_rpow_of_exponent_le hdBar1 hinv_3s
    have h42 := lemma_4_2 N d hz01 hz12 hz23 hz34
    unfold Gamma1 at h42
    have hmul := mul_le_mul_of_nonneg_left h42 (sigmaWeight_nonneg N spec.Vs d)
    dsimp only [z0, z1, z2, z3, z4] at hmul ⊢
    linarith only [hmul]

private lemma split_a_h_fixed (k N₀ : ℕ) {x s' : ℝ}
    (hx2 : 2 ≤ x) (hxs' : x < s') (hs'5 : s' ≤ 5) (hcx : 2 ≤ s' - s' / x) :
    (∫ t in (1 - 1 / x)..(1 - 1 / s'),
        (a_sieve (s' * t) + h_kN (k + 1) N₀ (s' * t)) / (t * (1 - t))) =
      (∫ t in (1 - 1 / x)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) +
      (∫ t in (1 - 1 / x)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) := by
  have hs'_pos : 0 < s' := by linarith
  have ha : 0 < 1 - 1 / x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2; linarith
  have hab : 1 - 1 / x ≤ 1 - 1 / s' := by
    have := one_div_lt_one_div_of_lt (by linarith) hxs'; linarith
  have hb : 1 - 1 / s' < 1 := by
    have : 0 < 1 / s' := div_pos zero_lt_one hs'_pos; linarith
  have hac : 1 ≤ s' * (1 - 1 / x) := by
    have : s' * (1 - 1 / x) = s' - s' / x := by ring
    linarith
  have hbc : s' * (1 - 1 / s') ≤ 10 := by
    have : s' * (1 - 1 / s') = s' - 1 := by field_simp [hs'_pos.ne']
    linarith
  rw [← integral_a_sieve_fixed_eq_log hx2 hxs' hs'5 hcx, ← intervalIntegral.integral_add
    (intervalIntegrable_a_fixed ha hab hb hac)
    (intervalIntegrable_h_kN_fixed (k + 1) N₀ ha hab hb hac hbc)]
  exact intervalIntegral.integral_congr fun t _ => by ring

private lemma lemma_5_2_step_N0 (k N₀ : ℕ) {s s' κ₁ κ₂ κ₃ : ℝ}
    (hs : 21 / 10 ≤ s) (hs3 : s ≤ 3) (hsκ₃ : s ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁)
    (hκ₁3 : 3 ≤ κ₁) (hκ₁s' : κ₁ ≤ s') (hs'5 : s' ≤ 5)
    (hs_cond : 2 ≤ s' - s' / s)
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂)
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hb5 : 2 / κ₂ ≤ 4 / 5)
    (hb6 : 1 / κ₁ + 1 / κ₃ ≤ 4 / 5)
    (hmin14 : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 1 / κ₁ - 2 / s)
    (hmin9 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 3 / κ₃)
    (hmin15 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 1 / κ₂ - 1 / κ₃ - 1 / s) :
    Psi2_cf s s' κ₁ κ₂ κ₃ +
      (4 / 5) * H_kN k N₀ s' + (1 / 5) * H_kN k N₀ κ₁ +
      (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), H_kN (k + 2) N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H_kN (k + 2) N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H_kN (k + 2) N₀ ((1 - t - u) / t) / (u * (1 - t - u))) ≤
    H_k k s := by
  have hs2 : 2 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hκ₃_gt2 : 2 < κ₃ := by linarith
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hss' : s < s' := lt_of_le_of_lt hsκ₃ (lt_trans hκ₃₂ (lt_of_lt_of_le hκ₂₁ hκ₁s'))
  have hκ₂s' : κ₂ < s' := lt_of_lt_of_le hκ₂₁ hκ₁s'
  have hκ₃s' : κ₃ < s' := lt_trans hκ₃₂ hκ₂s'
  have hcond_κ₃ : 2 ≤ s' - s' / κ₃ := by
    have : s' / κ₃ ≤ s' / s := div_le_div_of_nonneg_left hs'_pos.le hs_pos hsκ₃
    linarith
  have hcond_κ₂ : 2 ≤ s' - s' / κ₂ := by
    have : s' / κ₂ ≤ s' / κ₃ := div_le_div_of_nonneg_left hs'_pos.le hκ₃_pos hκ₃₂.le
    linarith
  have hinv_s' : (1 / 5 : ℝ) ≤ 1 / s' := one_div_le_one_div_of_le hs'_pos hs'5
  have hinv_s'1 : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le hκ₁_pos hκ₁s'
  have hinv_12 : 1 / κ₁ ≤ 1 / κ₂ := one_div_le_one_div_of_le hκ₂_pos hκ₂₁.le
  have hinv_23 : 1 / κ₂ ≤ 1 / κ₃ := one_div_le_one_div_of_le hκ₃_pos hκ₃₂.le
  have hinv_3s : 1 / κ₃ ≤ 1 / s := one_div_le_one_div_of_le hs_pos hsκ₃
  have hb5_sum : 1 / κ₂ + 1 / κ₂ ≤ 4 / 5 := by linarith [show 2 / κ₂ = 1 / κ₂ + 1 / κ₂ by ring]
  have hb7_sum : 1 / κ₁ + 1 / κ₁ ≤ 4 / 5 := by linarith
  have hb8_sum : 1 / κ₁ + 1 / κ₂ ≤ 4 / 5 := by linarith
  have h1_lo5 : 1 ≤ s' * (1 - 1 / κ₂ - 1 / κ₂) := by
    have : s' * (1 - 1 / κ₂ - 1 / κ₂) = s' - 2 * s' / κ₂ := by ring
    linarith
  have h3_hi5 : s' * (1 - 1 / s' - 1 / s') ≤ 3 := by
    have : s' * (1 - 1 / s' - 1 / s') = s' - 2 := by field_simp [hs'_pos.ne']; ring
    linarith
  have h1_lo6 : 1 ≤ s' * (1 - 1 / κ₁ - 1 / κ₃) := by
    have : s' * (1 - 1 / κ₁ - 1 / κ₃) = s' - s' / κ₁ - s' / κ₃ := by ring
    linarith
  have h3_hi6 : s' * (1 - 1 / s' - 1 / κ₂) ≤ 3 := by
    have h1 : s' * (1 - 1 / s' - 1 / κ₂) ≤ s' * (1 - 1 / s' - 1 / s') :=
      mul_le_mul_of_nonneg_left (by linarith) hs'_pos.le
    linarith
  have h1_lo7 : 1 ≤ (1 - 1 / κ₁ - 1 / κ₁) / (1 / κ₁) := by
    have h1 : (1 - 1 / κ₁ - 1 / κ₁) / (1 / κ₁) = κ₁ - 2 := by field_simp [hκ₁_pos.ne']; ring
    linarith
  have h3_hi7 : (1 - 1 / s' - 1 / s') / (1 / s') ≤ 3 := by
    have h1 : (1 - 1 / s' - 1 / s') / (1 / s') = s' - 2 := by field_simp [hs'_pos.ne']; ring
    linarith
  have h1_lo8 : 1 ≤ (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) := by
    have h1 : (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) = κ₁ - κ₁ / κ₂ - 1 := by
      field_simp [hκ₁_pos.ne', hκ₂_pos.ne']; ring
    linarith
  have h3_hi8 : (1 - 1 / s' - 1 / κ₁) / (1 / s') ≤ 3 := by
    have h1 : (1 - 1 / s' - 1 / κ₁) / (1 / s') ≤ (1 - 1 / s' - 1 / s') / (1 / s') :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hmain_eq := lemma_5_2_main_term_eq hs2 hs3 hsκ₃ hκ₃₂ hκ₂₁ hκ₁3 hκ₁s' hs'5 hκ₃_gt2
  have hsp2 := split_a_h_fixed k N₀ hs2 hss' hs'5 hs_cond
  have hsp3 := split_a_h_fixed k N₀ (by linarith) hκ₂s' hs'5 hcond_κ₂
  have hsp4 := split_a_h_fixed k N₀ (by linarith) hκ₃s' hs'5 hcond_κ₃
  have hsp5 := outer_fix_split_H_kN (k + 2) N₀ (a₁ := 1 / s') (b₁ := 1 / κ₂) (a₂ := 1 / s')
    (b₂ := 1 / κ₂) (s' := s') (l := id) hinv_s' (hinv_s'1.trans hinv_12) hinv_s' hb5_sum hs'_pos
    h1_lo5 h3_hi5 (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2)
  have hsp6 := outer_fix_split_H_kN (k + 2) N₀ (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / κ₂)
    (b₂ := 1 / κ₃) (s' := s') (l := fun _ => 1 / κ₂) hinv_s' hinv_s'1
    (hinv_s'.trans (hinv_s'1.trans hinv_12)) hb6 hs'_pos h1_lo6 h3_hi6
    (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ _ => hinv_23)
  have hsp7 := outer_var_split_H_kN (k + 2) N₀ (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / s')
    (b₂ := 1 / κ₁) (l := id) hinv_s' hinv_s'1 hinv_s' hinv_s'1 hb7_sum h1_lo7 h3_hi7
    (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2)
  have hsp8 := outer_var_split_H_kN (k + 2) N₀ (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / κ₁)
    (b₂ := 1 / κ₂) (l := fun _ => 1 / κ₁) hinv_s' hinv_s'1 (hinv_s'.trans hinv_s'1) hinv_12
    hb8_sum h1_lo8 h3_hi8 (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ _ => hinv_12)
  dsimp only [id] at hsp5 hsp7
  have hmg := outer_var_merge_78 hinv_s' hinv_s'1 hinv_12 hb7_sum hb8_sum h1_lo7 h3_hi7 h1_lo8 h3_hi8
    (A_sub_H_kN_monotoneOn (k + 2) N₀) (fun x hx => H_kN_le_A (k + 2) N₀ hx.1 hx.2)
  set L_val : ℝ :=
    Psi2_cf s s' κ₁ κ₂ κ₃ +
      (4 / 5) * H_kN k N₀ s' + (1 / 5) * H_kN k N₀ κ₁ +
      (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), H_kN (k + 2) N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H_kN (k + 2) N₀ (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H_kN (k + 2) N₀ ((1 - t - u) / t) / (u * (1 - t - u)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₂, hN₂4, hG2⟩ := sum_siftBand_fixed_lower k N₀ hs2 hss' hs'5 hs_cond hε2
  obtain ⟨N₃, _, hG3⟩ := sum_siftBand_fixed_lower k N₀ (by linarith) hκ₂s' hs'5 hcond_κ₂ hε2
  obtain ⟨N₄, _, hG4⟩ := sum_siftBand_fixed_lower k N₀ (by linarith) hκ₃s' hs'5 hcond_κ₃ hε2
  obtain ⟨N₅, _, hG5⟩ := sum_Gamma5_upper k N₀ (by linarith) hκ₂s' hs'5 hα₆1 hε2
  obtain ⟨N₆, _, hG6⟩ := sum_Gamma6_upper k N₀ hκ₃_gt2 hκ₃₂ hκ₂₁ hκ₁s' hs'5 hα₇1 hε2
  obtain ⟨N₇, _, hG7⟩ := sum_Gamma7_upper k N₀ hκ₁3 hκ₁s' hs'5 hε2
  obtain ⟨N₈, _, hG8⟩ := sum_Gamma8_upper k N₀ (by linarith) hκ₂₁ hκ₁s' hs'5 hα₉1 hε2
  obtain ⟨N₉, _, hG9⟩ := sum_Gamma9_21_upper k hs hsκ₃ hκ₃₂ hκ₂₁ hκ₁s' hs'5
    hmin14 hmin9 hmin15 hε2
  set N_all : ℕ := max (max (max N₀ N₂) (max N₃ N₄)) (max (max N₅ N₆) (max (max N₇ N₈) N₉))
  have h_inf : L_val - ε ≤ H_kN k N_all s := by
    conv_rhs => unfold H_kN
    refine le_csInf ⟨A_sieve s - Phi (2 * (N_all + 2)) [] s / Theta (2 * (N_all + 2)) [],
      2 * (N_all + 2), by omega, ⟨N_all + 2, by omega⟩, FactorSpec.empty k _,
      Theta_empty_pos (by omega), rfl⟩ ?_
    rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hN_N₀ : N₀ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
    have hN_N₂ : N₂ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
    have hN_N₃ : N₃ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
    have hN_N₄ : N₄ ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
    have hN_N₅ : N₅ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
    have hN_N₆ : N₆ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
    have hN_N₇ : N₇ ≤ N :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
    have hN_N₈ : N₈ ≤ N :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
    have hN_N₉ : N₉ ≤ N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
    have h42_sum := lemma_4_2_Phi_sum (hN₂4.trans hN_N₂) spec hinv_s'1 hinv_12 hinv_23 hinv_3s
    dsimp only at h42_sum
    have hPhi_s' := Phi_le_of_H_kN (by linarith) (by linarith) hN_N₀ hEven spec hΘ (s := s')
    have hPhi_κ₁ := Phi_le_of_H_kN (by linarith) (by linarith) hN_N₀ hEven spec hΘ (s := κ₁)
    have hS2 := hG2 N hN_N₂ hEven spec
    have hS3 := hG3 N hN_N₃ hEven spec
    have hS4 := hG4 N hN_N₄ hEven spec
    have hS5 := hG5 N hN_N₅ hEven spec
    have hS6 := hG6 N hN_N₆ hEven spec
    have hS7 := hG7 N hN_N₇ hEven spec
    have hS8 := hG8 N hN_N₈ hEven spec
    have hS9 := hG9 N hN_N₉ hEven spec
    rw [hsp2] at hS2; rw [hsp3] at hS3; rw [hsp4] at hS4
    rw [hsp5] at hS5; rw [hsp6] at hS6; rw [hsp7] at hS7; rw [hsp8] at hS8
    rw [sw_vol_I2_3_eq, sw_vol_I2_456_eq] at hS9
    dsimp only at hS9
    unfold C_om at hmain_eq
    exact combine_5_ineq h42_sum hPhi_s' hPhi_κ₁ hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9
      hmain_eq hmg hε.le hΘ
  have hle_Hk := H_kN_le_H_k k N_all (by linarith : 1 ≤ s) (by linarith : s ≤ 10)
  linarith only [h_inf, hle_Hk]

private lemma lemma_5_2_step_k (k : ℕ) {s s' κ₁ κ₂ κ₃ : ℝ}
    (hs : 21 / 10 ≤ s) (hs3 : s ≤ 3) (hsκ₃ : s ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁)
    (hκ₁3 : 3 ≤ κ₁) (hκ₁s' : κ₁ ≤ s') (hs'5 : s' ≤ 5)
    (hs_cond : 2 ≤ s' - s' / s)
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂)
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hb5 : 2 / κ₂ ≤ 4 / 5)
    (hb6 : 1 / κ₁ + 1 / κ₃ ≤ 4 / 5)
    (hmin14 : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 1 / κ₁ - 2 / s)
    (hmin9 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 3 / κ₃)
    (hmin15 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 1 / κ₂ - 1 / κ₃ - 1 / s) :
    Psi2_cf s s' κ₁ κ₂ κ₃ +
      (4 / 5) * H_k k s' + (1 / 5) * H_k k κ₁ +
      (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), H_k (k + 2) (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H_k (k + 2) (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H_k (k + 2) ((1 - t - u) / t) / (u * (1 - t - u))) ≤
    H_k k s := by
  have hs2 : 2 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hss' : s < s' := lt_of_le_of_lt hsκ₃ (lt_trans hκ₃₂ (lt_of_lt_of_le hκ₂₁ hκ₁s'))
  have hκ₂s' : κ₂ < s' := lt_of_lt_of_le hκ₂₁ hκ₁s'
  have hκ₃s' : κ₃ < s' := lt_trans hκ₃₂ hκ₂s'
  have hcond_κ₃ : 2 ≤ s' - s' / κ₃ := by
    have : s' / κ₃ ≤ s' / s := div_le_div_of_nonneg_left hs'_pos.le hs_pos hsκ₃
    linarith
  have hcond_κ₂ : 2 ≤ s' - s' / κ₂ := by
    have : s' / κ₂ ≤ s' / κ₃ := div_le_div_of_nonneg_left hs'_pos.le hκ₃_pos hκ₃₂.le
    linarith
  have hinv_s' : (1 / 5 : ℝ) ≤ 1 / s' := one_div_le_one_div_of_le hs'_pos hs'5
  have hinv_s'1 : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le hκ₁_pos hκ₁s'
  have hinv_12 : 1 / κ₁ ≤ 1 / κ₂ := one_div_le_one_div_of_le hκ₂_pos hκ₂₁.le
  have hinv_23 : 1 / κ₂ ≤ 1 / κ₃ := one_div_le_one_div_of_le hκ₃_pos hκ₃₂.le
  have hb5_sum : 1 / κ₂ + 1 / κ₂ ≤ 4 / 5 := by linarith [show 2 / κ₂ = 1 / κ₂ + 1 / κ₂ by ring]
  have hb8_sum : 1 / κ₁ + 1 / κ₂ ≤ 4 / 5 := by linarith
  have h1_lo5 : 1 ≤ s' * (1 - 1 / κ₂ - 1 / κ₂) := by
    have : s' * (1 - 1 / κ₂ - 1 / κ₂) = s' - 2 * s' / κ₂ := by ring
    linarith
  have h3_hi5 : s' * (1 - 1 / s' - 1 / s') ≤ 3 := by
    have : s' * (1 - 1 / s' - 1 / s') = s' - 2 := by field_simp [hs'_pos.ne']; ring
    linarith
  have h1_lo6 : 1 ≤ s' * (1 - 1 / κ₁ - 1 / κ₃) := by
    have : s' * (1 - 1 / κ₁ - 1 / κ₃) = s' - s' / κ₁ - s' / κ₃ := by ring
    linarith
  have h3_hi6 : s' * (1 - 1 / s' - 1 / κ₂) ≤ 3 := by
    have h1 : s' * (1 - 1 / s' - 1 / κ₂) ≤ s' * (1 - 1 / s' - 1 / s') :=
      mul_le_mul_of_nonneg_left (by linarith) hs'_pos.le
    linarith
  have h3_hi7 : (1 - 1 / s' - 1 / s') / (1 / s') ≤ 3 := by
    have h1 : (1 - 1 / s' - 1 / s') / (1 / s') = s' - 2 := by field_simp [hs'_pos.ne']; ring
    linarith
  have h1_lo8 : 1 ≤ (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) := by
    have h1 : (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) = κ₁ - κ₁ / κ₂ - 1 := by
      field_simp [hκ₁_pos.ne', hκ₂_pos.ne']; ring
    linarith
  have h1m_bounds : ∀ x : ℝ, 2 ≤ x → x < s' → 2 ≤ s' - s' / x →
      0 < 1 - 1 / x ∧ 1 - 1 / x ≤ 1 - 1 / s' ∧ 1 - 1 / s' < 1 ∧
      1 ≤ s' * (1 - 1 / x) ∧ s' * (1 - 1 / s') ≤ 10 := fun x hx2 hxs' hcx => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2; linarith
    · have := one_div_lt_one_div_of_lt (by linarith) hxs'; linarith
    · have : 0 < 1 / s' := div_pos zero_lt_one hs'_pos; linarith
    · have : s' * (1 - 1 / x) = s' - s' / x := by ring
      linarith
    · have : s' * (1 - 1 / s') = s' - 1 := by field_simp [hs'_pos.ne']
      linarith
  have hb_s := h1m_bounds s hs2 hss' hs_cond
  have hb_κ₂ := h1m_bounds κ₂ (by linarith) hκ₂s' hcond_κ₂
  have hb_κ₃ := h1m_bounds κ₃ (by linarith) hκ₃s' hcond_κ₃
  have ht5 := tendsto_twoPrime_fix_H_kN (k + 2) (a₁ := 1 / s') (b₁ := 1 / κ₂) (a₂ := 1 / s') (b₂ := 1 / κ₂)
    (s' := s') (l := id) hinv_s' (hinv_s'1.trans hinv_12) hinv_s' hb5_sum hs'_pos h1_lo5 h3_hi5
    (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2)
  have ht6 := tendsto_twoPrime_fix_H_kN (k + 2) (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / κ₂) (b₂ := 1 / κ₃)
    (s' := s') (l := fun _ => 1 / κ₂) hinv_s' hinv_s'1 (hinv_s'.trans (hinv_s'1.trans hinv_12)) hb6
    hs'_pos h1_lo6 h3_hi6 (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ _ => hinv_23)
  have ht78 := tendsto_twoPrime_var_H_kN (k + 2) (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / s') (b₂ := 1 / κ₂)
    (l := id) hinv_s' hinv_s'1 hinv_s' (hinv_s'1.trans hinv_12) hb8_sum h1_lo8 h3_hi7
    (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2.trans hinv_12)
  dsimp only [id] at ht5 ht78
  have htend1 := tendsto_const_nhds (x := Psi2_cf s s' κ₁ κ₂ κ₃)
    |>.add ((tendsto_H_kN_atTop k (s := s') (by linarith) (by linarith)).const_mul (4 / 5))
    |>.add ((tendsto_H_kN_atTop k (s := κ₁) (by linarith) (by linarith)).const_mul (1 / 5))
  have htend2 := htend1
    |>.add ((tendsto_integral_h_kN_fixed (k + 1) hb_s.1 hb_s.2.1 hb_s.2.2.1 hb_s.2.2.2.1 hb_s.2.2.2.2).const_mul (1 / 5))
    |>.add ((tendsto_integral_h_kN_fixed (k + 1) hb_κ₂.1 hb_κ₂.2.1 hb_κ₂.2.2.1 hb_κ₂.2.2.2.1 hb_κ₂.2.2.2.2).const_mul (1 / 5))
    |>.add ((tendsto_integral_h_kN_fixed (k + 1) hb_κ₃.1 hb_κ₃.2.1 hb_κ₃.2.2.1 hb_κ₃.2.2.2.1 hb_κ₃.2.2.2.2).const_mul (1 / 5))
  have htend3 := htend2
    |>.add (ht5.const_mul (1 / 5))
    |>.add (ht6.const_mul (1 / 5))
    |>.add (ht78.const_mul (1 / 5))
  exact le_of_tendsto htend3 (Eventually.of_forall fun N₀ =>
    lemma_5_2_step_N0 k N₀ hs hs3 hsκ₃ hκ₃₂ hκ₂₁ hκ₁3 hκ₁s' hs'5 hs_cond
      hα₆1 hα₇1 hα₉1 hb5 hb6 hmin14 hmin9 hmin15)

/-- Wu (2004) Lemma 5.2: second functional inequality for `H_lim`. -/
theorem lemma_5_2 {s s' κ₁ κ₂ κ₃ : ℝ}
    (hs : 21 / 10 ≤ s) (hs3 : s ≤ 3) (hsκ₃ : s ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁)
    (hκ₁3 : 3 ≤ κ₁) (hκ₁s' : κ₁ ≤ s') (hs'5 : s' ≤ 5)
    (hs_cond : 2 ≤ s' - s' / s)
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂)
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hb5 : 2 / κ₂ ≤ 4 / 5)
    (hb6 : 1 / κ₁ + 1 / κ₃ ≤ 4 / 5)
    (hmin14 : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 1 / κ₁ - 2 / s)
    (hmin9 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 3 / κ₃)
    (hmin15 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 1 / κ₂ - 1 / κ₃ - 1 / s) :
    Psi2_cf s s' κ₁ κ₂ κ₃ +
      (4 / 5) * H_lim s' + (1 / 5) * H_lim κ₁ +
      (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_lim (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), h_lim (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), h_lim (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), H_lim (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H_lim (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H_lim ((1 - t - u) / t) / (u * (1 - t - u))) ≤
    H_lim s := by
  have hs2 : 2 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hss' : s < s' := lt_of_le_of_lt hsκ₃ (lt_trans hκ₃₂ (lt_of_lt_of_le hκ₂₁ hκ₁s'))
  have hκ₂s' : κ₂ < s' := lt_of_lt_of_le hκ₂₁ hκ₁s'
  have hκ₃s' : κ₃ < s' := lt_trans hκ₃₂ hκ₂s'
  have hcond_κ₃ : 2 ≤ s' - s' / κ₃ := by
    have : s' / κ₃ ≤ s' / s := div_le_div_of_nonneg_left hs'_pos.le hs_pos hsκ₃
    linarith
  have hcond_κ₂ : 2 ≤ s' - s' / κ₂ := by
    have : s' / κ₂ ≤ s' / κ₃ := div_le_div_of_nonneg_left hs'_pos.le hκ₃_pos hκ₃₂.le
    linarith
  have hinv_s' : (1 / 5 : ℝ) ≤ 1 / s' := one_div_le_one_div_of_le hs'_pos hs'5
  have hinv_s'1 : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le hκ₁_pos hκ₁s'
  have hinv_12 : 1 / κ₁ ≤ 1 / κ₂ := one_div_le_one_div_of_le hκ₂_pos hκ₂₁.le
  have hinv_23 : 1 / κ₂ ≤ 1 / κ₃ := one_div_le_one_div_of_le hκ₃_pos hκ₃₂.le
  have hb5_sum : 1 / κ₂ + 1 / κ₂ ≤ 4 / 5 := by linarith [show 2 / κ₂ = 1 / κ₂ + 1 / κ₂ by ring]
  have hb8_sum : 1 / κ₁ + 1 / κ₂ ≤ 4 / 5 := by linarith
  have h1_lo5 : 1 ≤ s' * (1 - 1 / κ₂ - 1 / κ₂) := by
    have : s' * (1 - 1 / κ₂ - 1 / κ₂) = s' - 2 * s' / κ₂ := by ring
    linarith
  have h3_hi5 : s' * (1 - 1 / s' - 1 / s') ≤ 3 := by
    have : s' * (1 - 1 / s' - 1 / s') = s' - 2 := by field_simp [hs'_pos.ne']; ring
    linarith
  have h1_lo6 : 1 ≤ s' * (1 - 1 / κ₁ - 1 / κ₃) := by
    have : s' * (1 - 1 / κ₁ - 1 / κ₃) = s' - s' / κ₁ - s' / κ₃ := by ring
    linarith
  have h3_hi6 : s' * (1 - 1 / s' - 1 / κ₂) ≤ 3 := by
    have h1 : s' * (1 - 1 / s' - 1 / κ₂) ≤ s' * (1 - 1 / s' - 1 / s') :=
      mul_le_mul_of_nonneg_left (by linarith) hs'_pos.le
    linarith
  have h3_hi7 : (1 - 1 / s' - 1 / s') / (1 / s') ≤ 3 := by
    have h1 : (1 - 1 / s' - 1 / s') / (1 / s') = s' - 2 := by field_simp [hs'_pos.ne']; ring
    linarith
  have h1_lo8 : 1 ≤ (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) := by
    have h1 : (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) = κ₁ - κ₁ / κ₂ - 1 := by
      field_simp [hκ₁_pos.ne', hκ₂_pos.ne']; ring
    linarith
  have h1m_bounds : ∀ x : ℝ, 2 ≤ x → x < s' → 2 ≤ s' - s' / x →
      0 < 1 - 1 / x ∧ 1 - 1 / x ≤ 1 - 1 / s' ∧ 1 - 1 / s' < 1 ∧
      1 ≤ s' * (1 - 1 / x) ∧ s' * (1 - 1 / s') ≤ 10 := fun x hx2 hxs' hcx => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2; linarith
    · have := one_div_lt_one_div_of_lt (by linarith) hxs'; linarith
    · have : 0 < 1 / s' := div_pos zero_lt_one hs'_pos; linarith
    · have : s' * (1 - 1 / x) = s' - s' / x := by ring
      linarith
    · have : s' * (1 - 1 / s') = s' - 1 := by field_simp [hs'_pos.ne']
      linarith
  have hb_s := h1m_bounds s hs2 hss' hs_cond
  have hb_κ₂ := h1m_bounds κ₂ (by linarith) hκ₂s' hcond_κ₂
  have hb_κ₃ := h1m_bounds κ₃ (by linarith) hκ₃s' hcond_κ₃
  conv_rhs => unfold H_lim
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have hstep := lemma_5_2_step_k k hs hs3 hsκ₃ hκ₃₂ hκ₂₁ hκ₁3 hκ₁s' hs'5 hs_cond
    hα₆1 hα₇1 hα₉1 hb5 hb6 hmin14 hmin9 hmin15
  have h1 := H_lim_le_H_k k (by linarith : 1 ≤ s') (by linarith : s' ≤ 10)
  have h2 := H_lim_le_H_k k (by linarith : 1 ≤ κ₁) (by linarith : κ₁ ≤ 10)
  have hmono_h : ∀ x : ℝ, 2 ≤ x → x < s' → 2 ≤ s' - s' / x →
      ∫ t in (1 - 1 / x)..(1 - 1 / s'), h_lim (s' * t) / (t * (1 - t)) ≤
      ∫ t in (1 - 1 / x)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t)) := fun x hx2 hxs' hcx => by
    have hbx := h1m_bounds x hx2 hxs' hcx
    refine intervalIntegral.integral_mono_on hbx.2.1
      (intervalIntegrable_h_lim_fixed hbx.1 hbx.2.1 hbx.2.2.1 hbx.2.2.2.1 hbx.2.2.2.2)
      (intervalIntegrable_h_k_fixed (k + 1) hbx.1 hbx.2.1 hbx.2.2.1 hbx.2.2.2.1 hbx.2.2.2.2) fun t ht => ?_
    have hct1 : 1 ≤ s' * t := hbx.2.2.2.1.trans (mul_le_mul_of_nonneg_left ht.1 hs'_pos.le)
    have hct10 : s' * t ≤ 10 := (mul_le_mul_of_nonneg_left ht.2 hs'_pos.le).trans hbx.2.2.2.2
    exact div_le_div_of_nonneg_right (h_lim_le_h_k (k + 1) hct1 hct10)
      (mul_nonneg (hbx.1.le.trans ht.1) (by linarith [ht.2, hbx.2.2.1]))
  have h3 := hmono_h s hs2 hss' hs_cond
  have h4 := hmono_h κ₂ (by linarith) hκ₂s' hcond_κ₂
  have h5 := hmono_h κ₃ (by linarith) hκ₃s' hcond_κ₃
  have h6 := twoPrime_fix_H_lim_le_H_k (k + 2) (a₁ := 1 / s') (b₁ := 1 / κ₂) (a₂ := 1 / s') (b₂ := 1 / κ₂)
    (s' := s') (l := id) hinv_s' (hinv_s'1.trans hinv_12) hinv_s' hb5_sum hs'_pos h1_lo5 h3_hi5
    (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2)
  have h7 := twoPrime_fix_H_lim_le_H_k (k + 2) (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / κ₂) (b₂ := 1 / κ₃)
    (s' := s') (l := fun _ => 1 / κ₂) hinv_s' hinv_s'1 (hinv_s'.trans (hinv_s'1.trans hinv_12)) hb6
    hs'_pos h1_lo6 h3_hi6 (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ _ => hinv_23)
  have h8 := twoPrime_var_H_lim_le_H_k (k + 2) (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / s') (b₂ := 1 / κ₂)
    (l := id) hinv_s' hinv_s'1 hinv_s' (hinv_s'1.trans hinv_12) hb8_sum h1_lo8 h3_hi7
    (fun _ _ => le_rfl) (fun _ ht => ht.1) (fun _ ht => ht.2.trans hinv_12)
  dsimp only [id] at h6 h8
  linarith only [hstep, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Wu (2004) Proposition 4 for `H_lim`. -/
theorem prop4_H_lim {s s' κ₁ κ₂ κ₃ : ℝ}
    (hs : 21 / 10 ≤ s) (hs3 : s ≤ 3) (hsκ₃ : s ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁)
    (hκ₁3 : 3 ≤ κ₁) (hκ₁s' : κ₁ ≤ s') (hs'5 : s' ≤ 5)
    (hs_cond : 2 ≤ s' - s' / s)
    (hα₁1 : 1 ≤ κ₁ - 2)
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂)
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hα₁₄ : κ₁ - 2 < s' - s' / κ₂ - 1)
    (hα₅₈ : s' - s' / κ₃ - 1 < s' - s' / κ₁ - s' / κ₂)
    (hb5 : 2 / κ₂ ≤ 4 / 5)
    (hb6 : 1 / κ₁ + 1 / κ₃ ≤ 4 / 5)
    (hmin14 : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 1 / κ₁ - 2 / s)
    (hmin9 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 3 / κ₃)
    (hmin15 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 1 / κ₂ - 1 / κ₃ - 1 / s) :
    Psi2_cf s s' κ₁ κ₂ κ₃ + ∫ t in (1 : ℝ)..3, H_lim t * Xi2_fn s s' κ₁ κ₂ κ₃ t ≤ H_lim s := by
  have h52 := lemma_5_2 hs hs3 hsκ₃ hκ₃₂ hκ₂₁ hκ₁3 hκ₁s' hs'5 hs_cond hα₆1 hα₇1 hα₉1
    hb5 hb6 hmin14 hmin9 hmin15
  have hkern := prop4_kernel_lower
    (H := H_lim) (h := h_lim)
    (fun t ht => H_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (fun t ht => h_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (H_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (h_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (fun a b ha hab hb => prop2_h ha hab (hb.trans (by norm_num)))
    (fun a b ha hab hb => prop2_H ha hab (hb.trans (by norm_num)))
    (by linarith) hs3 (hκ₁3.trans hκ₁s') hs'5 hsκ₃ hκ₃₂ hκ₂₁ hκ₁s'
    hs_cond hα₁1 hα₆1 hα₇1 hα₉1 hα₁₄ hα₅₈
  have hxi : (∫ t in (1 : ℝ)..3, H_lim t * Xi2_fn s s' κ₁ κ₂ κ₃ t) =
      ∫ t in (1 : ℝ)..3, H_lim t * Xi2Fn s s' κ₁ κ₂ κ₃ t := rfl
  linarith

/-! ### 4. Table 1 Rows `i = 0, 1, 2, 3` and Final Theorem -/

theorem prop4_row0 :
    PsiRow ⟨0, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨0, by decide⟩ t ≤
      H_lim (sNode ⟨0, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop4_H_lim (s := 22 / 10) (s' := 454 / 100) (κ₁ := 353 / 100) (κ₂ := 290 / 100) (κ₃ := 244 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

theorem prop4_row1 :
    PsiRow ⟨1, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨1, by decide⟩ t ≤
      H_lim (sNode ⟨1, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop4_H_lim (s := 23 / 10) (s' := 450 / 100) (κ₁ := 354 / 100) (κ₂ := 288 / 100) (κ₃ := 243 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

theorem prop4_row2 :
    PsiRow ⟨2, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨2, by decide⟩ t ≤
      H_lim (sNode ⟨2, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop4_H_lim (s := 24 / 10) (s' := 446 / 100) (κ₁ := 357 / 100) (κ₂ := 287 / 100) (κ₃ := 240 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

theorem prop4_row3 :
    PsiRow ⟨3, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨3, by decide⟩ t ≤
      H_lim (sNode ⟨3, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop4_H_lim (s := 25 / 10) (s' := 412 / 100) (κ₁ := 356 / 100) (κ₂ := 291 / 100) (κ₃ := 250 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Certified double-sieve improvement `H_lim (22 / 10) ≥ 0.0210`. -/
theorem H_lim_22_ge : (210 : ℝ) / 10000 ≤ H_lim (22 / 10) := by
  refine H_22_ge_cert H_lim
    (fun t ht => H_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (H_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    H_lim_mul_XiRow_integrable ?_
  intro i
  fin_cases i
  · exact prop4_row0
  · exact prop4_row1
  · exact prop4_row2
  · exact prop4_row3
  · exact prop3_row4
  · exact prop3_row5
  · exact prop3_row6
  · exact prop3_row7
  · exact prop3_row8

/-- Complete proof of the frozen Chen (1978) Goldbach upper bound theorem with constant `3.9171`. -/
theorem chen_1978_final :
    ∀ (ε : ℝ), 0 < ε →
      ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
          let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)))
          let sing : ℝ :=
            2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
                (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
                  (((p : ℝ) - 1) / ((p : ℝ) - 2)))
          (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
            (((39171 : ℝ) / 10000) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) :=
  chen_1978_from_H_22 H_lim_22_ge

end Chen1978
