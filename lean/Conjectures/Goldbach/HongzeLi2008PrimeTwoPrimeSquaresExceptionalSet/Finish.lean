import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Fourier

/-!
Counting missing representations on a polynomial scale. We bound the low
interval directly and use the squared Fourier coefficients on the rest.
-/

namespace HLi

open Finset Filter
open scoped Classical

noncomputable section

private def missing (n : ℕ) : Prop :=
  Odd n ∧ n % 3 ≠ 2 ∧
    ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ ^ 2 + q₂ ^ 2

private lemma corr_missing {n : ℕ} (hn : missing n) (Y : ℕ) (v : ℕ → ℝ) :
    corr Y n (fun m => wt m - v m) = -corr Y n v := by
  unfold corr
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hnp : ¬ (n - (a ^ 2 + b ^ 2)).Prime := by
    intro hp
    have hpos := hp.pos
    exact hn.2.2 ⟨_, a, b, hp, (mem_filter.mp ha).2, (mem_filter.mp hb).2, by omega⟩
  simp [wt, hnp]

private lemma log_factor :
    ∀ᶠ t : ℕ in atTop,
      let L := Real.log ((t ^ 511 : ℕ) : ℝ)
      3 * L ^ 4 * (1 + 2 * L) ^ 3 ≤ (t : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (7 : ℝ)⁻¹ by norm_num)).def
    (show 0 < (1 / 2044 : ℝ) by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_ge_atTop (1 : ℕ)] with t ht ht1
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
  let u := (t : ℝ) ^ ((7 : ℝ)⁻¹)
  have hu : 1 ≤ u := Real.one_le_rpow ht' (by norm_num)
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hu7 : u ^ 7 = (t : ℝ) := by
    simpa [u] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) t)
      (by decide : (7 : ℕ) ≠ 0)
  change ‖Real.log (t : ℝ)‖ ≤ 1 / 2044 * ‖u‖ at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0] at ht
  let L := Real.log ((t ^ 511 : ℕ) : ℝ)
  have hL : L ≤ u / 4 := by
    dsimp only [L]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith only [(le_abs_self _).trans ht]
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    rw [Nat.cast_pow]
    exact one_le_pow₀ ht'
  have h3 : 1 + 2 * L ≤ 3 * u := by linarith only [hL, hu]
  change 3 * L ^ 4 * (1 + 2 * L) ^ 3 ≤ (t : ℝ)
  calc
    _ ≤ 3 * (u / 4) ^ 4 * (3 * u) ^ 3 := by gcongr
    _ = (81 / 256 : ℝ) * u ^ 7 := by ring
    _ ≤ 1 * u ^ 7 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (t : ℝ) := by rw [one_mul, hu7]

private lemma cancel_power {a b x : ℝ} (hx : 0 < x) (k : ℕ)
    (h : a * (x ^ k) ^ 2 ≤ b * (x ^ k) ^ 2) : a ≤ b :=
  le_of_mul_le_mul_right h (pow_pos (pow_pos hx k) 2)

set_option maxRecDepth 8192 in
private lemma high_count {t : ℕ} (ht : 5 ≤ t)
    (hl : let L := Real.log ((t ^ 511 : ℕ) : ℝ)
          3 * L ^ 4 * (1 + 2 * L) ^ 3 ≤ (t : ℝ))
    (hs : ∀ n : ℕ, 2 * (t ^ 511) ^ 2 < n → n ≤ t ^ 1024 → Odd n → n % 3 ≠ 2 →
      (t : ℝ) ^ 1020 ≤ corr (t ^ 511) n (model (t ^ 16)))
    (hw : ∀ α : ℝ, ‖wave (t ^ 1024) (fun m => wt m - model (t ^ 16) m) α‖ ≤ (t : ℝ) ^ 1018)
    (F : Finset ℕ) (hF : ∀ n ∈ F, 2 * (t ^ 511) ^ 2 < n ∧ n ≤ t ^ 1024 ∧ missing n) :
    (F.card : ℝ) ≤ (t : ℝ) ^ 1019 := by
  let Y := t ^ 511
  let w : ℕ → ℝ := fun m => wt m - model (t ^ 16) m
  have ht0 : 0 < t := by omega
  have hY : 5 ≤ Y := ht.trans (by
    simpa [Y] using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 511))
  have hB := corr_bessel (X := t ^ 1024) hY w ((t : ℝ) ^ 1018) hw F
    (fun n hn => ⟨(hF n hn).1, (hF n hn).2.1⟩)
  let L := Real.log (Y : ℝ)
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht0
  have hscaled : (F.card : ℝ) * ((t : ℝ) ^ 1020) ^ 2 ≤
      (t : ℝ) ^ 1019 * ((t : ℝ) ^ 1020) ^ 2 := by
    calc
      (F.card : ℝ) * ((t : ℝ) ^ 1020) ^ 2 = ∑ _n ∈ F, ((t : ℝ) ^ 1020) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, (corr Y n w) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hlo, hhi, hbad⟩ := hF n hn
        have hn' := hs n hlo hhi hbad.1 hbad.2.1
        dsimp only [w]
        rw [corr_missing hbad, neg_sq]
        exact pow_le_pow_left₀ (by positivity) hn' 2
      _ ≤ _ := hB
      _ = (t : ℝ) ^ 3058 * (3 * L ^ 4 * (1 + 2 * L) ^ 3) := by
        change ((t : ℝ) ^ 1018) ^ 2 * (L ^ 4 * (3 * ((t ^ 511 : ℕ) : ℝ) ^ 2 *
          (1 + 2 * L) ^ 3)) = _
        rw [Nat.cast_pow]
        ring
      _ ≤ (t : ℝ) ^ 3058 * (t : ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (t : ℝ) ^ 1019 * ((t : ℝ) ^ 1020) ^ 2 := by ring
  exact cancel_power htR 1020 hscaled

private lemma count_on_scale {t N : ℕ} (ht : 5 ≤ t) (hN : N ≤ t ^ 1024)
    (hl : let L := Real.log ((t ^ 511 : ℕ) : ℝ)
          3 * L ^ 4 * (1 + 2 * L) ^ 3 ≤ (t : ℝ))
    (hs : ∀ n : ℕ, 2 * (t ^ 511) ^ 2 < n → n ≤ t ^ 1024 → Odd n → n % 3 ≠ 2 →
      (t : ℝ) ^ 1020 ≤ corr (t ^ 511) n (model (t ^ 16)))
    (hw : ∀ α : ℝ, ‖wave (t ^ 1024) (fun m => wt m - model (t ^ 16) m) α‖ ≤ (t : ℝ) ^ 1018) :
    (((range (N + 1)).filter missing).card : ℝ) ≤ 4 * (t : ℝ) ^ 1022 := by
  let W := (range (N + 1)).filter missing
  let F := W.filter fun n => 2 * (t ^ 511) ^ 2 < n
  have hF : ∀ n ∈ F, 2 * (t ^ 511) ^ 2 < n ∧ n ≤ t ^ 1024 ∧ missing n := by
    intro n hn
    obtain ⟨hnW, hlo⟩ := mem_filter.mp hn
    obtain ⟨hnN, hbad⟩ := mem_filter.mp hnW
    exact ⟨hlo, (Nat.le_of_lt_succ (mem_range.mp hnN)).trans hN, hbad⟩
  have hcover : W ⊆ range (2 * (t ^ 511) ^ 2 + 1) ∪ F := by
    intro n hn
    rw [mem_union]
    by_cases h : 2 * (t ^ 511) ^ 2 < n
    · exact Or.inr (mem_filter.mpr ⟨hn, h⟩)
    · exact Or.inl (mem_range.mpr (by omega))
  have hcard := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_range] at hcard
  have htOne : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hp : (t : ℝ) ^ 1019 ≤ (t : ℝ) ^ 1022 :=
    pow_le_pow_right₀ htOne (by decide : 1019 ≤ 1022)
  have hp' : 1 ≤ (t : ℝ) ^ 1022 := one_le_pow₀ htOne
  calc
    (W.card : ℝ) ≤ ((2 * (t ^ 511) ^ 2 + 1 + F.card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = 2 * (t : ℝ) ^ 1022 + 1 + (F.card : ℝ) := by push_cast; ring
    _ ≤ 4 * (t : ℝ) ^ 1022 := by
      linarith only [hp', (high_count ht hl hs hw F hF).trans hp]

private lemma pick_scale (T N : ℕ) (hN : 2 ≤ N) :
    ∃ t : ℕ, T ≤ t ∧ N ≤ t ^ 1024 ∧
      (t : ℝ) ^ 1022 ≤ ((T : ℝ) + 2) ^ 1022 * (N : ℝ) ^ (1 - (1 / 512 : ℝ)) := by
  let r := (N : ℝ) ^ ((1024 : ℝ)⁻¹)
  let t := T + ⌈r⌉₊
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hr1 : 1 ≤ r := Real.one_le_rpow hN1 (by norm_num)
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hrN : r ^ 1024 = (N : ℝ) := by
    simpa [r] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) N)
      (by decide : (1024 : ℕ) ≠ 0)
  have hrt : r ≤ (t : ℝ) := by
    have h : (⌈r⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈r⌉₊ ≤ t from Nat.le_add_left _ _)
    exact (Nat.le_ceil r).trans h
  have ht : (t : ℝ) ≤ ((T : ℝ) + 2) * r := by
    dsimp only [t]
    rw [Nat.cast_add]
    have hTr : (T : ℝ) ≤ (T : ℝ) * r := le_mul_of_one_le_right (Nat.cast_nonneg T) hr1
    linarith only [hTr, hr1, Nat.ceil_lt_add_one hr0]
  refine ⟨t, Nat.le_add_right _ _, ?_, ?_⟩
  · have h := pow_le_pow_left₀ hr0 hrt 1024
    rw [hrN] at h
    exact_mod_cast h
  · have hr : r ^ 1022 = (N : ℝ) ^ (1 - (1 / 512 : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      norm_num
    simpa only [mul_pow, hr] using pow_le_pow_left₀ (Nat.cast_nonneg t) ht 1022

set_option maxRecDepth 8192 in
/-- A uniform lower bound for the model and an exponential sum estimate
for the difference yield a power saving for the exceptional set. -/
theorem finish
    (hs : ∀ᶠ t : ℕ in Filter.atTop, ∀ n : ℕ, 2 * (t ^ 511) ^ 2 < n →
      n ≤ t ^ 1024 → Odd n → n % 3 ≠ 2 →
      (t : ℝ) ^ 1020 ≤ corr (t ^ 511) n (model (t ^ 16)))
    (hw : ∀ᶠ t : ℕ in Filter.atTop, ∀ α : ℝ,
      ‖wave (t ^ 1024) (fun m => wt m - model (t ^ 16) m) α‖ ≤ (t : ℝ) ^ 1018) : (by
  classical
  exact
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (((Finset.range (N+1)).filter (fun n => Odd n ∧ n % 3 ≠ 2 ∧
          ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ ^ 2 + q₂ ^ 2)).card : ℝ)
        ≤ C * (N : ℝ) ^ (1 - δ)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (5 : ℕ)).and (log_factor.and (hs.and hw)))
  refine ⟨1 / 512, by norm_num, 4 * ((T : ℝ) + 2) ^ 1022, by positivity, ?_⟩
  intro N hN
  obtain ⟨t, ht, htN, hr⟩ := pick_scale T N hN
  obtain ⟨h5, hl, hs', hw'⟩ := hT t ht
  have hcount := count_on_scale h5 htN hl hs' hw'
  let S := (Finset.range (N + 1)).filter (fun n => Odd n ∧ n % 3 ≠ 2 ∧
      ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ ^ 2 + q₂ ^ 2)
  have hS : S = (range (N + 1)).filter missing := by
    ext n
    simp only [S, missing, mem_filter]
  change (S.card : ℝ) ≤ _
  rw [hS]
  have hscale := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 4 by norm_num)
  rw [← mul_assoc] at hscale
  exact le_trans hcount hscale

end
end HLi
