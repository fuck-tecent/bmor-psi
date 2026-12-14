import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Conjectures.Erdos.SmoothTriplesSparseTriplePowerUniquenessAux

open scoped Classical BigOperators
noncomputable section

private lemma no_sq_eq_mul_sq {p : ℕ} (hp : p.Prime) :
    ∀ a b : ℕ, a ^ 2 = p * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha
      have hb0 : b ^ 2 = 0 := by
        have hpos : 0 < p := hp.pos
        nlinarith
      exact ⟨rfl, by nlinarith⟩
    · have hp_dvd_a2 : p ∣ a ^ 2 := ⟨b ^ 2, h⟩
      have hp_dvd_a : p ∣ a := hp.dvd_of_dvd_pow hp_dvd_a2
      rcases hp_dvd_a with ⟨a', ha'⟩
      have hb2_eq : b ^ 2 = p * a' ^ 2 := by
        have h1 : p * (p * a' ^ 2) = p * b ^ 2 := by
          calc p * (p * a' ^ 2) = (p * a') ^ 2 := by ring
            _ = a ^ 2 := by rw [← ha']
            _ = p * b ^ 2 := h
        exact (Nat.mul_left_cancel hp.pos h1).symm
      have hp_dvd_b : p ∣ b := hp.dvd_of_dvd_pow ⟨a' ^ 2, hb2_eq⟩
      rcases hp_dvd_b with ⟨b', hb'⟩
      have ha'2_eq : a' ^ 2 = p * b' ^ 2 := by
        have h1 : p * a' ^ 2 = p * (p * b' ^ 2) := by
          calc p * a' ^ 2 = b ^ 2 := hb2_eq.symm
            _ = (p * b') ^ 2 := by rw [hb']
            _ = p * (p * b' ^ 2) := by ring
        exact Nat.mul_left_cancel hp.pos h1
      have ha'_lt : a' < a := by
        have hp2 : 2 ≤ p := hp.two_le
        have ha'_pos : 0 < a' := by
          by_contra h0
          have : a' = 0 := by omega
          rw [this, mul_zero] at ha'
          exact ha ha'
        nlinarith
      obtain ⟨ha'0, hb'0⟩ := ih a' ha'_lt b' ha'2_eq
      rw [ha'0, mul_zero] at ha'
      exact False.elim (ha ha')

private lemma no_two_sq_eq_three_sq :
    ∀ a b : ℕ, 2 * a ^ 2 = 3 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha
      have hb0 : b ^ 2 = 0 := by nlinarith
      exact ⟨rfl, by nlinarith⟩
    · have h3_dvd : 3 ∣ 2 * a ^ 2 := ⟨b ^ 2, h⟩
      have h3_a2 : 3 ∣ a ^ 2 := by
        have hcop : Nat.Coprime 3 2 := by decide
        exact hcop.dvd_of_dvd_mul_left h3_dvd
      have h3_a : 3 ∣ a := (Nat.prime_three).dvd_of_dvd_pow h3_a2
      rcases h3_a with ⟨a', ha'⟩
      have hb2_eq : b ^ 2 = 6 * a' ^ 2 := by
        have : 3 * b ^ 2 = 3 * (6 * a' ^ 2) := by
          calc 3 * b ^ 2 = 2 * a ^ 2 := h.symm
            _ = 2 * (3 * a') ^ 2 := by rw [ha']
            _ = 3 * (6 * a' ^ 2) := by ring
        omega
      have h3_b : 3 ∣ b := (Nat.prime_three).dvd_of_dvd_pow ⟨2 * a' ^ 2, by rw [hb2_eq]; ring⟩
      rcases h3_b with ⟨b', hb'⟩
      have ha'_eq : 2 * a' ^ 2 = 3 * b' ^ 2 := by
        have : 9 * b' ^ 2 = 6 * a' ^ 2 := by
          calc 9 * b' ^ 2 = (3 * b') ^ 2 := by ring
            _ = b ^ 2 := by rw [← hb']
            _ = 6 * a' ^ 2 := hb2_eq
        omega
      have ha'_lt : a' < a := by omega
      obtain ⟨ha'0, _⟩ := ih a' ha'_lt b' ha'_eq
      omega

private lemma lin_indep_sqrt2_sqrt3 (a b c : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 = 3 * (c : ℝ) ^ 2 := by
    have h1 : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = -((c : ℝ) * Real.sqrt 3) := by linarith
    rw [h1]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (-((c : ℝ) * Real.sqrt 3)) ^ 2 = (c : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 := by ring
      _ = 3 * (c : ℝ) ^ 2 := by rw [h3]; ring
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp : ((a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 - 3 * (c : ℝ) ^ 2) +
      (2 * (a : ℝ) * (b : ℝ)) * Real.sqrt 2 = 0 := by
    have : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 =
        (a : ℝ) ^ 2 + (b : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 2 := by
      ring
    rw [h2] at this
    linarith
  have hab0 : a * b = 0 := by
    by_contra hne
    set X : ℤ := -(a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2)
    set Y : ℤ := 2 * a * b
    have hY_ne : Y ≠ 0 := by
      dsimp only [Y]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne)
    have hXY : (X : ℝ) = (Y : ℝ) * Real.sqrt 2 := by
      dsimp only [X, Y]; push_cast; linarith
    have hsq2 : (X : ℝ) ^ 2 = 2 * (Y : ℝ) ^ 2 := by
      rw [hXY]
      calc ((Y : ℝ) * Real.sqrt 2) ^ 2 = (Y : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
        _ = 2 * (Y : ℝ) ^ 2 := by rw [h2]; ring
    have hsq2Z : X ^ 2 = 2 * Y ^ 2 := by exact_mod_cast hsq2
    have hsq2N : X.natAbs ^ 2 = 2 * Y.natAbs ^ 2 := by
      have hX_sq : (X.natAbs : ℤ) ^ 2 = X ^ 2 := Int.natAbs_sq X
      have hY_sq : (Y.natAbs : ℤ) ^ 2 = Y ^ 2 := Int.natAbs_sq Y
      have hZ : ((X.natAbs ^ 2 : ℕ) : ℤ) = ((2 * Y.natAbs ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hX_sq, hY_sq]
        exact hsq2Z
      exact Int.ofNat.inj hZ
    obtain ⟨_, hY0⟩ := no_sq_eq_mul_sq Nat.prime_two X.natAbs Y.natAbs hsq2N
    exact hY_ne (Int.natAbs_eq_zero.mp hY0)
  rcases mul_eq_zero.mp hab0 with ha0 | hb0
  · subst ha0
    have h23 : 2 * (b : ℝ) ^ 2 = 3 * (c : ℝ) ^ 2 := by
      simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, zero_mul] at hexp
      linarith
    have h23Z : 2 * b ^ 2 = 3 * c ^ 2 := by exact_mod_cast h23
    have h23N : 2 * b.natAbs ^ 2 = 3 * c.natAbs ^ 2 := by
      have hb_sq : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
      have hc_sq : (c.natAbs : ℤ) ^ 2 = c ^ 2 := Int.natAbs_sq c
      have hZ : ((2 * b.natAbs ^ 2 : ℕ) : ℤ) = ((3 * c.natAbs ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hb_sq, hc_sq]
        exact h23Z
      exact Int.ofNat.inj hZ
    obtain ⟨hb_abs, hc_abs⟩ := no_two_sq_eq_three_sq b.natAbs c.natAbs h23N
    exact ⟨rfl, Int.natAbs_eq_zero.mp hb_abs, Int.natAbs_eq_zero.mp hc_abs⟩
  · subst hb0
    have h13 : (a : ℝ) ^ 2 = 3 * (c : ℝ) ^ 2 := by
      simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_mul] at hexp
      linarith
    have h13Z : a ^ 2 = 3 * c ^ 2 := by exact_mod_cast h13
    have h13N : a.natAbs ^ 2 = 3 * c.natAbs ^ 2 := by
      have ha_sq : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
      have hc_sq : (c.natAbs : ℤ) ^ 2 = c ^ 2 := Int.natAbs_sq c
      have hZ : ((a.natAbs ^ 2 : ℕ) : ℤ) = ((3 * c.natAbs ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ha_sq, hc_sq]
        exact h13Z
      exact Int.ofNat.inj hZ
    obtain ⟨ha_abs, hc_abs⟩ := no_sq_eq_mul_sq Nat.prime_three a.natAbs c.natAbs h13N
    exact ⟨Int.natAbs_eq_zero.mp ha_abs, rfl, Int.natAbs_eq_zero.mp hc_abs⟩

private def wFn (k : ℕ × ℕ × ℕ) : ℝ :=
  (k.1 : ℝ) + (k.2.1 : ℝ) * Real.sqrt 2 + (k.2.2 : ℝ) * Real.sqrt 3

private lemma wFn_nonneg (k : ℕ × ℕ × ℕ) : 0 ≤ wFn k := by
  unfold wFn
  positivity

private lemma wFn_injective : Function.Injective wFn := by
  intro k₁ k₂ h
  have hdiff : (((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℤ) : ℝ) +
      (((k₁.2.1 : ℤ) - (k₂.2.1 : ℤ) : ℤ) : ℝ) * Real.sqrt 2 +
      (((k₁.2.2 : ℤ) - (k₂.2.2 : ℤ) : ℤ) : ℝ) * Real.sqrt 3 = 0 := by
    unfold wFn at h
    push_cast
    linarith
  obtain ⟨h1, h2, h3⟩ := lin_indep_sqrt2_sqrt3 _ _ _ hdiff
  have ha : k₁.1 = k₂.1 := by omega
  have hb : k₁.2.1 = k₂.2.1 := by omega
  have hc : k₁.2.2 = k₂.2.2 := by omega
  rcases k₁ with ⟨a1, b1, c1⟩
  rcases k₂ with ⟨a2, b2, c2⟩
  dsimp only at ha hb hc
  rw [ha, hb, hc]

private lemma mem_box_of_wFn_le {k : ℕ × ℕ × ℕ} {M : ℕ} (hle : wFn k ≤ (M : ℝ)) :
    k ∈ Finset.range (M + 1) ×ˢ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)) := by
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  unfold wFn at hle
  have h1 : (k.1 : ℝ) ≤ (M : ℝ) := by
    have : (0 : ℝ) ≤ (k.2.1 : ℝ) * Real.sqrt 2 := by positivity
    have : (0 : ℝ) ≤ (k.2.2 : ℝ) * Real.sqrt 3 := by positivity
    linarith
  have h2 : (k.2.1 : ℝ) ≤ (M : ℝ) := by
    have : (0 : ℝ) ≤ (k.1 : ℝ) := by positivity
    have : (0 : ℝ) ≤ (k.2.2 : ℝ) * Real.sqrt 3 := by positivity
    nlinarith
  have h3 : (k.2.2 : ℝ) ≤ (M : ℝ) := by
    have : (0 : ℝ) ≤ (k.1 : ℝ) := by positivity
    have : (0 : ℝ) ≤ (k.2.1 : ℝ) * Real.sqrt 2 := by positivity
    nlinarith
  have h1N : k.1 ≤ M := by exact_mod_cast h1
  have h2N : k.2.1 ≤ M := by exact_mod_cast h2
  have h3N : k.2.2 ≤ M := by exact_mod_cast h3
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, by omega⟩

private lemma main_proof (a : ℕ × ℕ × ℕ → ℂ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hsumm : Summable (fun k => ‖a k‖ * r ^ (wFn k)))
    (hdecay : ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in Filter.atTop,
      ‖∑' k, a k * ((((1 : ℝ) / ((i : ℝ) + 4)) ^ (wFn k) : ℝ) : ℂ)‖ ≤
        C * ((1 : ℝ) / ((i : ℝ) + 4)) ^ D) :
    ∀ k, a k = 0 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨k₁, hk₁_ne⟩
  set M₁ : ℕ := ⌈wFn k₁⌉₊
  set B₁ := (Finset.range (M₁ + 1) ×ˢ (Finset.range (M₁ + 1) ×ˢ Finset.range (M₁ + 1))).filter
    (fun k => a k ≠ 0)
  have hk₁_mem : k₁ ∈ B₁ := by
    refine Finset.mem_filter.mpr ⟨mem_box_of_wFn_le (Nat.le_ceil (wFn k₁)), hk₁_ne⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image B₁ wFn ⟨k₁, hk₁_mem⟩
  have hk₀_ne : a k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_le_all : ∀ k, a k ≠ 0 → wFn k₀ ≤ wFn k := by
    intro k hak
    by_cases hle : wFn k ≤ wFn k₁
    · have hk_mem : k ∈ B₁ :=
        Finset.mem_filter.mpr ⟨mem_box_of_wFn_le (le_trans hle (Nat.le_ceil _)), hak⟩
      exact hk₀_min k hk_mem
    · push Not at hle
      have h01 : wFn k₀ ≤ wFn k₁ := hk₀_min k₁ hk₁_mem
      linarith
  have hk₀_lt_all : ∀ k, k ≠ k₀ → a k ≠ 0 → wFn k₀ < wFn k := by
    intro k hne hak
    have hle := hk₀_le_all k hak
    exact lt_of_le_of_ne hle (fun heq => hne (wFn_injective heq.symm))
  -- Establish a uniform positive gap δ > 0 between wFn k₀ and all other nonzero terms
  set M₂ : ℕ := ⌈wFn k₀⌉₊ + 1
  set B₂ := (Finset.range (M₂ + 1) ×ˢ (Finset.range (M₂ + 1) ×ˢ Finset.range (M₂ + 1))).filter
    (fun k => k ≠ k₀ ∧ a k ≠ 0)
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ k, k ≠ k₀ → a k ≠ 0 → δ ≤ wFn k - wFn k₀ := by
    by_cases hB2 : B₂.Nonempty
    · obtain ⟨k₂, hk₂_mem, hk₂_min⟩ := Finset.exists_min_image B₂ (fun k => wFn k - wFn k₀) hB2
      have hk₂_spec := (Finset.mem_filter.mp hk₂_mem).2
      have hpos2 : 0 < wFn k₂ - wFn k₀ := sub_pos.mpr (hk₀_lt_all k₂ hk₂_spec.1 hk₂_spec.2)
      refine ⟨min 1 (wFn k₂ - wFn k₀), lt_min (by norm_num) hpos2, ?_⟩
      intro k hne hak
      by_cases hle : wFn k ≤ (M₂ : ℝ)
      · have hk_mem : k ∈ B₂ := Finset.mem_filter.mpr ⟨mem_box_of_wFn_le hle, hne, hak⟩
        exact le_trans (min_le_right _ _) (hk₂_min k hk_mem)
      · push Not at hle
        have hM2 : wFn k₀ + 1 ≤ (M₂ : ℝ) := by
          dsimp only [M₂]; push_cast; linarith [Nat.le_ceil (wFn k₀)]
        exact le_trans (min_le_left _ _) (by linarith)
    · refine ⟨1, by norm_num, ?_⟩
      intro k hne hak
      have hgt : (M₂ : ℝ) < wFn k := by
        by_contra hle
        push Not at hle
        exact hB2 ⟨k, Finset.mem_filter.mpr ⟨mem_box_of_wFn_le hle, hne, hak⟩⟩
      have hM2 : wFn k₀ + 1 ≤ (M₂ : ℝ) := by
        dsimp only [M₂]; push_cast; linarith [Nat.le_ceil (wFn k₀)]
      linarith
  rcases hgap with ⟨δ, hδ_pos, hδ_le⟩
  set t : ℕ → ℝ := fun i => (1 : ℝ) / ((i : ℝ) + 4)
  have ht_pos : ∀ i : ℕ, 0 < t i := by intro i; dsimp only [t]; positivity
  have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun i : ℕ => ((i : ℝ) + 4)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [t, one_div] using h1
  set D : ℕ := ⌈wFn k₀⌉₊ + 1
  have hD_gt : wFn k₀ < (D : ℝ) := by
    dsimp only [D]; push_cast; linarith [Nat.le_ceil (wFn k₀)]
  obtain ⟨C, hC_pos, hC_ev⟩ := hdecay D
  have ht_lt_r : ∀ᶠ i : ℕ in Filter.atTop, t i < r :=
    ht_tendsto.eventually (Iio_mem_nhds hr0)
  set S : ℝ := ∑' k, ‖a k‖ * r ^ (wFn k)
  have hS_nn : 0 ≤ S := tsum_nonneg (fun k => by positivity)
  have hr_w0_pos : 0 < r ^ (wFn k₀) := Real.rpow_pos_of_pos hr0 (wFn k₀)
  -- For all eventually large i, bound ‖a k₀‖
  have hbound_ev : ∀ᶠ i : ℕ in Filter.atTop,
      ‖a k₀‖ ≤ C * (t i) ^ ((D : ℝ) - wFn k₀) + (t i / r) ^ δ * (S / r ^ (wFn k₀)) := by
    filter_upwards [hC_ev, ht_lt_r] with i hiC hir
    have hti_pos : 0 < t i := ht_pos i
    have htr_pos : 0 < t i / r := div_pos hti_pos hr0
    have htr_lt1 : t i / r < 1 := (div_lt_one hr0).mpr hir
    have hsumm_ti : Summable (fun k => a k * (((t i) ^ (wFn k) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded (g := fun k => ‖a k‖ * r ^ (wFn k)) hsumm ?_
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hti_pos) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_of_lt hti_pos) (le_of_lt hir) (wFn_nonneg k)) (norm_nonneg _)
    let rest : ℕ × ℕ × ℕ → ℂ := fun k =>
      if k = k₀ then 0 else a k * (((t i) ^ (wFn k) : ℝ) : ℂ)
    have hsumm_rest_norm : Summable (fun k => ‖rest k‖) := by
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_ hsumm
      intro k
      dsimp only [rest]
      split
      · simp only [norm_zero]; positivity
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hti_pos) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_of_lt hti_pos) (le_of_lt hir) (wFn_nonneg k)) (norm_nonneg _)
    have hsumm_rest : Summable rest := hsumm_rest_norm.of_norm
    have hdecomp : (∑' k, a k * (((t i) ^ (wFn k) : ℝ) : ℂ)) =
        a k₀ * (((t i) ^ (wFn k₀) : ℝ) : ℂ) + ∑' k, rest k := by
      have hfun : (fun k => a k * (((t i) ^ (wFn k) : ℝ) : ℂ)) =
          (fun k => (if k = k₀ then a k₀ * (((t i) ^ (wFn k₀) : ℝ) : ℂ) else 0) + rest k) := by
        funext k
        dsimp only [rest]
        split
        · rename_i heq; subst heq; simp
        · simp
      rw [hfun, Summable.tsum_add (hasSum_ite_eq k₀ _).summable hsumm_rest, tsum_ite_eq]
    have hrest_norm : ‖∑' k, rest k‖ ≤
        (t i) ^ (wFn k₀) * ((t i / r) ^ δ * (S / r ^ (wFn k₀))) := by
      have hterm : ∀ k, ‖rest k‖ ≤
          ((t i) ^ (wFn k₀) * ((t i / r) ^ δ / r ^ (wFn k₀))) * (‖a k‖ * r ^ (wFn k)) := by
        intro k
        dsimp only [rest]
        split
        · simp only [norm_zero]; positivity
        · rename_i hne
          by_cases hak : a k = 0
          · simp only [hak, zero_mul, norm_zero]; positivity
          · rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hti_pos) _)]
            have hpow_le : (t i / r) ^ (wFn k - wFn k₀) ≤ (t i / r) ^ δ :=
              Real.rpow_le_rpow_of_exponent_ge htr_pos (le_of_lt htr_lt1) (hδ_le k hne hak)
            have hid : (t i) ^ (wFn k) =
                (t i) ^ (wFn k₀) * ((t i / r) ^ (wFn k - wFn k₀) / r ^ (wFn k₀)) * r ^ (wFn k) := by
              rw [Real.div_rpow (le_of_lt hti_pos) (le_of_lt hr0),
                  Real.rpow_sub hti_pos, Real.rpow_sub hr0]
              have h1 : (t i) ^ (wFn k₀) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hti_pos _)
              have h2 : r ^ (wFn k₀) ≠ 0 := ne_of_gt hr_w0_pos
              have h3 : r ^ (wFn k) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr0 _)
              field_simp [h1, h2, h3]
            rw [hid]
            have hcoeff_nn : 0 ≤ ‖a k‖ * ((t i) ^ (wFn k₀) * r ^ (wFn k) / r ^ (wFn k₀)) := by
              positivity
            calc ‖a k‖ * ((t i) ^ (wFn k₀) * ((t i / r) ^ (wFn k - wFn k₀) / r ^ (wFn k₀)) * r ^ (wFn k))
                = (‖a k‖ * ((t i) ^ (wFn k₀) * r ^ (wFn k) / r ^ (wFn k₀))) * (t i / r) ^ (wFn k - wFn k₀) := by
                  ring
              _ ≤ (‖a k‖ * ((t i) ^ (wFn k₀) * r ^ (wFn k) / r ^ (wFn k₀))) * (t i / r) ^ δ :=
                  mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
              _ = ((t i) ^ (wFn k₀) * ((t i / r) ^ δ / r ^ (wFn k₀))) * (‖a k‖ * r ^ (wFn k)) := by
                  ring
      have h1 : ‖∑' k, rest k‖ ≤ ∑' k, ‖rest k‖ := norm_tsum_le_tsum_norm hsumm_rest_norm
      have h2 : ∑' k, ‖rest k‖ ≤
          ∑' k, ((t i) ^ (wFn k₀) * ((t i / r) ^ δ / r ^ (wFn k₀))) * (‖a k‖ * r ^ (wFn k)) :=
        hsumm_rest_norm.tsum_le_tsum hterm (hsumm.mul_left _)
      rw [tsum_mul_left] at h2
      calc ‖∑' k, rest k‖ ≤ ((t i) ^ (wFn k₀) * ((t i / r) ^ δ / r ^ (wFn k₀))) * S := le_trans h1 h2
        _ = (t i) ^ (wFn k₀) * ((t i / r) ^ δ * (S / r ^ (wFn k₀))) := by ring
    have htri : ‖a k₀‖ * (t i) ^ (wFn k₀) ≤
        ‖∑' k, a k * (((t i) ^ (wFn k) : ℝ) : ℂ)‖ + ‖∑' k, rest k‖ := by
      have h1 : a k₀ * (((t i) ^ (wFn k₀) : ℝ) : ℂ) =
          (∑' k, a k * (((t i) ^ (wFn k) : ℝ) : ℂ)) - ∑' k, rest k := by
        rw [hdecomp]; ring
      have h2 := norm_sub_le (∑' k, a k * (((t i) ^ (wFn k) : ℝ) : ℂ)) (∑' k, rest k)
      rw [← h1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hti_pos) _)] at h2
      exact h2
    have hD_pow : (t i) ^ D = (t i) ^ (wFn k₀) * (t i) ^ ((D : ℝ) - wFn k₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hti_pos]
      congr 1; ring
    have hti_w0_pos : 0 < (t i) ^ (wFn k₀) := Real.rpow_pos_of_pos hti_pos (wFn k₀)
    have hmul : ‖a k₀‖ * (t i) ^ (wFn k₀) ≤
        (C * (t i) ^ ((D : ℝ) - wFn k₀) + (t i / r) ^ δ * (S / r ^ (wFn k₀))) * (t i) ^ (wFn k₀) := by
      have hiC' : ‖∑' k, a k * (((t i) ^ (wFn k) : ℝ) : ℂ)‖ ≤
          C * ((t i) ^ (wFn k₀) * (t i) ^ ((D : ℝ) - wFn k₀)) := by
        simpa only [t, hD_pow] using hiC
      linarith
    exact le_of_mul_le_mul_right hmul hti_w0_pos
  -- RHS tends to 0 as i → ∞
  have hrpow_tendsto : ∀ (f : ℕ → ℝ) (p : ℝ), 0 < p → (∀ i, 0 < f i) →
      Filter.Tendsto f Filter.atTop (nhds 0) →
      Filter.Tendsto (fun i => (f i) ^ p) Filter.atTop (nhds 0) := by
    intro f p hp hf_pos hf0
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hεp : 0 < ε ^ p⁻¹ := Real.rpow_pos_of_pos hε p⁻¹
    filter_upwards [hf0.eventually (Iio_mem_nhds hεp)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (hf_pos i) p)]
    have hlt : (f i) ^ p < (ε ^ p⁻¹) ^ p :=
      Real.rpow_lt_rpow (le_of_lt (hf_pos i)) hi hp
    rwa [← Real.rpow_mul (le_of_lt hε), inv_mul_cancel₀ (ne_of_gt hp), Real.rpow_one] at hlt
  have hrhs_zero : Filter.Tendsto
      (fun i : ℕ => C * (t i) ^ ((D : ℝ) - wFn k₀) + (t i / r) ^ δ * (S / r ^ (wFn k₀)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun i : ℕ => (t i) ^ ((D : ℝ) - wFn k₀)) Filter.atTop (nhds 0) :=
      hrpow_tendsto t ((D : ℝ) - wFn k₀) (sub_pos.mpr hD_gt) ht_pos ht_tendsto
    have h2 : Filter.Tendsto (fun i : ℕ => (t i / r) ^ δ) Filter.atTop (nhds 0) :=
      hrpow_tendsto (fun i => t i / r) δ hδ_pos (fun i => div_pos (ht_pos i) hr0)
        (by simpa using ht_tendsto.div_const r)
    have h3 : Filter.Tendsto
        (fun i : ℕ => C * (t i) ^ ((D : ℝ) - wFn k₀) + (t i / r) ^ δ * (S / r ^ (wFn k₀)))
        Filter.atTop (nhds (C * 0 + 0 * (S / r ^ (wFn k₀)))) :=
      (h1.const_mul C).add (h2.mul_const (S / r ^ (wFn k₀)))
    simpa using h3
  have hnorm_le : ‖a k₀‖ ≤ 0 :=
    ge_of_tendsto hrhs_zero hbound_ev
  have hnorm_pos : 0 < ‖a k₀‖ := norm_pos_iff.mpr hk₀_ne
  linarith

end

end Conjectures.Erdos.SmoothTriplesSparseTriplePowerUniquenessAux

theorem Conjectures.Erdos.SmoothTriplesSparseTriplePowerUniqueness : (by
  classical
  exact ∀ (a : ℕ × ℕ × ℕ → ℂ) (r : ℝ), 0 < r → r < 1 →
    let w := fun k : ℕ × ℕ × ℕ =>
      (k.1 : ℝ) + (k.2.1 : ℝ) * Real.sqrt 2 + (k.2.2 : ℝ) * Real.sqrt 3
    let t := fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 4)
    Summable (fun k => ‖a k‖ * r ^ (w k)) →
    (∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in Filter.atTop,
      ‖∑' k, a k * (((t i) ^ (w k) : ℝ) : ℂ)‖ ≤ C * (t i) ^ D) →
    ∀ k, a k = 0) := by
  classical
  intro a r hr0 hr1 w t hsumm hdecay
  exact Conjectures.Erdos.SmoothTriplesSparseTriplePowerUniquenessAux.main_proof
    a r hr0 hr1 hsumm hdecay
