import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk3Sieve

/-
Adapted from the Goldbach project, bebr2,
MatomakiRadziwill2016ShortIntervalsAndMrtChowla/Blk8Minor.lean,
efb8dbfd676d362dd58f39c4991bd90770114b39, Apache-2.0.
-/

/-! # Minor arcs for bounded completely multiplicative twists

The type II estimate permits arbitrary bounded coefficients on both factors.
The coefficient on the prime is kept with the window weight through Cauchy–Schwarz. -/

namespace GranTwist.Minor
noncomputable section
open Mr2016 Real Finset

/-! ### Additive characters and geometric sums -/

private theorem blk8_norm_ee (θ : ℝ) : ‖ee θ‖ = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem blk8_ee_add (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem blk8_ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem blk8_ee_nat_mul (m : ℕ) (β : ℝ) : ee ((m : ℝ) * β) = ee β ^ m := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private theorem blk8_ee_conj (b : ℝ) : (starRingEnd ℂ) (ee b) = ee (-b) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

private theorem blk8_sin_ge (z : ℝ) (hz : |z| ≤ 1 / 2) : 2 * |z| ≤ |Real.sin (Real.pi * z)| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz ⊢
    have h1 := Real.mul_le_sin (x := Real.pi * z) (by positivity) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * z) = 2 * z := by field_simp
    rw [this] at h1
    exact h1.trans (le_abs_self _)
  · rw [abs_of_neg h] at hz ⊢
    have h1 := Real.mul_le_sin (x := Real.pi * (-z)) (by nlinarith) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * (-z)) = 2 * (-z) := by field_simp
    rw [this, show Real.pi * -z = -(Real.pi * z) by ring, Real.sin_neg] at h1
    exact h1.trans (neg_le_abs _)

private theorem blk8_norm_ee_sub_one (z : ℝ) (hz : |z| ≤ 1 / 2) : 4 * |z| ≤ ‖ee z - 1‖ := by
  have h : ee z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold ee; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have : 2 * Real.pi * z / 2 = Real.pi * z := by ring
  rw [this]
  have := blk8_sin_ge z hz
  linarith

/-- Geometric sum over an interval: `‖Σ e(mβ)‖ · 2‖β‖ ≤ 1`. -/
private theorem blk8_geom (lo hi : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc lo hi, ee ((m : ℝ) * β)‖ * (2 * |β - round β|) ≤ 1 := by
  obtain ⟨z, hzdef⟩ : ∃ z, z = β - round β := ⟨_, rfl⟩
  rw [← hzdef]
  have hz : |z| ≤ 1 / 2 := by rw [hzdef]; exact abs_sub_round β
  have hr : ee β = ee z := by
    have : β = z + ((round β : ℤ) : ℝ) := by rw [hzdef]; ring
    rw [this, blk8_ee_add, blk8_ee_int, mul_one]
  have hsum : ∀ m : ℕ, ee ((m : ℝ) * β) = ee z ^ m := fun m => by rw [blk8_ee_nat_mul, hr]
  simp only [hsum]
  rcases lt_or_ge hi lo with h | h
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty, norm_zero, zero_mul]; norm_num
  · have hI : Finset.Icc lo hi = Finset.Ico lo (hi + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI]
    have hg := geom_sum_Ico_mul (ee z) (show lo ≤ hi + 1 by omega)
    have h2 : ‖ee z ^ (hi + 1) - ee z ^ lo‖ ≤ 2 := by
      calc _ ≤ ‖ee z ^ (hi + 1)‖ + ‖ee z ^ lo‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_pow, blk8_norm_ee]; norm_num
    have h4 := blk8_norm_ee_sub_one z hz
    have h5 : ‖∑ i ∈ Finset.Ico lo (hi + 1), ee z ^ i‖ * ‖ee z - 1‖ ≤ 2 := by
      rw [← norm_mul, hg]; exact h2
    nlinarith [norm_nonneg (∑ i ∈ Finset.Ico lo (hi + 1), ee z ^ i), abs_nonneg z]

private theorem blk8_phi_bound (g L t : ℝ) (hg0 : 0 ≤ g) (hgL : g ≤ L) (hgt : g * (2 * t) ≤ 1)
    (ht : 0 ≤ t) : g ≤ 2 * L / (1 + 2 * L * t) := by
  have hL : 0 ≤ L := hg0.trans hgL
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hgL (by positivity : (0:ℝ) ≤ 2 * L * t)]

/-! ### Vinogradov's lemma -/

/-- Spacing on the minor arcs: `‖δ α‖ ≥ 1 / (2q)` for `0 < |δ| ≤ q / 2`. -/
private theorem blk8_sep (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hgcd : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (δ k : ℤ) (hδ : δ ≠ 0)
    (hδq : 2 * |δ| ≤ (q : ℤ)) : 1 / (2 * (q : ℝ)) ≤ |(δ : ℝ) * α - k| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hne : δ * a - k * q ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ δ * a := ⟨k, by linarith⟩
    have hcop : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hgcd
    have hqd : (q : ℤ) ∣ δ := hcop.dvd_of_dvd_mul_right hdvd
    have := Int.le_of_dvd (abs_pos.mpr hδ) ((dvd_abs _ _).mpr hqd)
    have h1 : 0 < |δ| := abs_pos.mpr hδ
    omega
  have h1 : (1 : ℝ) ≤ |((δ * a - k * q : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |δ * a - k * q| := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : |(δ : ℝ) * ((a : ℝ) / q) - k| = |((δ * a - k * q : ℤ) : ℝ)| / q := by
    rw [eq_div_iff hqpos.ne', ← abs_of_pos hqpos, ← abs_mul, abs_of_pos hqpos]
    congr 1; push_cast; field_simp
  have h3 : |(δ : ℝ)| * |α - (a : ℝ) / q| ≤ (q : ℝ) / 2 * (1 / (q : ℝ) ^ 2) := by
    have : 2 * |(δ : ℝ)| ≤ q := by exact_mod_cast hδq
    exact mul_le_mul (by linarith) hα (abs_nonneg _) (by positivity)
  have h4 : (q : ℝ) / 2 * (1 / (q : ℝ) ^ 2) = 1 / (2 * q) := by field_simp
  have h5 : |(δ : ℝ) * ((a : ℝ) / q) - k| ≤
      |(δ : ℝ) * α - k| + |(δ : ℝ)| * |α - (a : ℝ) / q| := by
    rw [← abs_mul]
    calc _ = |((δ : ℝ) * α - k) - (δ : ℝ) * (α - (a : ℝ) / q)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have h6 : 1 / (q : ℝ) ≤ |(δ : ℝ) * ((a : ℝ) / q) - k| := by
    rw [h2]; exact div_le_div_of_nonneg_right h1 hqpos.le
  have h7 : 1 / (q : ℝ) = 2 * (1 / (2 * q)) := by field_simp
  linarith

/-- Vinogradov's lemma for a weight `f` with `f ≤ 2L` and `f · ‖dα‖ ≤ 1` on `d = d0 + i`. -/
private theorem blk8_vino (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hgcd : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (d0 : ℤ) (Y : ℕ) (L : ℝ) (f : ℕ → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hfL : ∀ i, f i ≤ 2 * L)
    (hft : ∀ i, f i * |((d0 + i : ℤ) : ℝ) * α - round (((d0 + i : ℤ) : ℝ) * α)| ≤ 1) :
    ∑ i ∈ Finset.range Y, f i ≤
      ((Y / (q / 2 + 1) : ℕ) + 1 : ℝ) * (2 * (2 * L + 2 * q * (1 + Real.log q))) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = q / 2 + 1 := ⟨_, rfl⟩
  rw [← hℓ]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ,
      z = fun i : ℕ => ((d0 + i : ℤ) : ℝ) * α - round (((d0 + i : ℤ) : ℝ) * α) := ⟨_, rfl⟩
  have hzabs : ∀ i, |z i| ≤ 1 / 2 := fun i => by rw [hz]; exact abs_sub_round _
  have hft' : ∀ i, f i * |z i| ≤ 1 := fun i => by rw [hz]; exact hft i
  have hL : 0 ≤ L := by linarith [hf0 0, hfL 0]
  let g : ℕ → ℕ × Bool × ℕ := fun i => (i / ℓ, decide (0 ≤ z i), ⌊2 * (q : ℝ) * |z i|⌋₊)
  let F : ℕ → ℝ := fun j => if j = 0 then 2 * L else 2 * q / j
  let T := Finset.range (Y / ℓ + 1) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range (q + 1))
  have hmaps : ∀ i ∈ Finset.range Y, g i ∈ T := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [T, g, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hi.le), ?_⟩
    rw [Nat.floor_lt (by positivity)]
    have := hzabs i
    push_cast
    nlinarith
  have hinj : Set.InjOn g (Finset.range Y) := by
    intro i1 _ i2 _ heq
    simp only [g, Prod.mk.injEq] at heq
    obtain ⟨hb, hs, hfl⟩ := heq
    by_contra hne
    have hd1 := Nat.div_add_mod i1 ℓ
    have hd2 := Nat.div_add_mod i2 ℓ
    have hm1 := Nat.mod_lt i1 (show ℓ > 0 by omega)
    have hm2 := Nat.mod_lt i2 (show ℓ > 0 by omega)
    rw [hb] at hd1
    generalize ℓ * (i2 / ℓ) = w at hd1 hd2
    have hδq : 2 * |((i1 : ℤ) - i2)| ≤ (q : ℤ) := by
      rcases le_total i1 i2 with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    have hsep := blk8_sep α a q hq hgcd hα ((i1 : ℤ) - i2)
      (round (((d0 + i1 : ℤ) : ℝ) * α) - round (((d0 + i2 : ℤ) : ℝ) * α)) (by omega) hδq
    have hzz : ((((i1 : ℤ) - i2 : ℤ) : ℝ) * α -
        ((round (((d0 + i1 : ℤ) : ℝ) * α) - round (((d0 + i2 : ℤ) : ℝ) * α) : ℤ) : ℝ)) =
        z i1 - z i2 := by
      rw [hz]; push_cast; ring
    rw [hzz] at hsep
    have hA1 := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * |z i1| by positivity)
    have hA2 := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * |z i2| by positivity)
    have hB1 := Nat.lt_floor_add_one (2 * (q : ℝ) * |z i1|)
    have hB2 := Nat.lt_floor_add_one (2 * (q : ℝ) * |z i2|)
    rw [hfl] at hA1 hB1
    have habs : |z i1 - z i2| = |(|z i1| - |z i2|)| := by
      by_cases h1 : 0 ≤ z i1
      · have h2 : 0 ≤ z i2 := by
          by_contra h2; simp only [h1, decide_true, h2, decide_false] at hs; exact absurd hs (by decide)
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
      · have h2 : ¬ 0 ≤ z i2 := by
          intro h2; simp only [h1, decide_true, h2, decide_false] at hs; exact absurd hs (by decide)
        push Not at h1 h2
        rw [abs_of_neg h1, abs_of_neg h2, show z i1 - z i2 = -(-z i1 - -z i2) by ring, abs_neg]
    have hlt : 2 * (q : ℝ) * |z i1 - z i2| < 1 := by
      rw [habs, ← abs_of_pos (show (0 : ℝ) < 2 * q by positivity), ← abs_mul]
      rw [abs_lt]; constructor <;> nlinarith
    have : 2 * (q : ℝ) * (1 / (2 * q)) = 1 := by field_simp
    nlinarith
  have hfF : ∀ i, f i ≤ F (g i).2.2 := by
    intro i
    simp only [F, g]
    split_ifs with hj
    · exact hfL i
    · rw [le_div_iff₀ (by positivity)]
      have h1 := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * |z i| by positivity)
      calc f i * (⌊2 * (q : ℝ) * |z i|⌋₊ : ℝ) ≤ f i * (2 * q * |z i|) :=
            mul_le_mul_of_nonneg_left h1 (hf0 i)
        _ = 2 * q * (f i * |z i|) := by ring
        _ ≤ 2 * q * 1 := mul_le_mul_of_nonneg_left (hft' i) (by positivity)
        _ = 2 * q := mul_one _
  have hF0 : ∀ j, 0 ≤ F j := by
    intro j; simp only [F]; split_ifs <;> positivity
  have hsumF : ∑ j ∈ Finset.range (q + 1), F j ≤ 2 * L + 2 * q * (1 + Real.log q) := by
    rw [Finset.sum_range_succ']
    have hF1 : ∀ j ∈ Finset.range q, F (j + 1) = 2 * q * ((j + 1 : ℕ) : ℝ)⁻¹ := by
      intro j _; simp only [F, Nat.add_one_ne_zero, ↓reduceIte]; rw [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hF1, ← Finset.mul_sum]
    have hH : ∑ j ∈ Finset.range q, ((j + 1 : ℕ) : ℝ)⁻¹ = (harmonic q : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [hH]
    have := harmonic_le_one_add_log q
    have hF00 : F 0 = 2 * L := by simp [F]
    rw [hF00]
    nlinarith
  calc ∑ i ∈ Finset.range Y, f i ≤ ∑ i ∈ Finset.range Y, F (g i).2.2 :=
        Finset.sum_le_sum fun i _ => hfF i
    _ = ∑ t ∈ (Finset.range Y).image g, F t.2.2 := (Finset.sum_image (f := fun t => F t.2.2) hinj).symm
    _ ≤ ∑ t ∈ T, F t.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun t _ _ => hF0 _)
    _ = ((Y / ℓ + 1 : ℕ) : ℝ) * (2 * ∑ j ∈ Finset.range (q + 1), F j) := by
        simp only [T, Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_bool]
        push_cast; ring
    _ ≤ ((Y / ℓ : ℕ) + 1 : ℝ) * (2 * (2 * L + 2 * q * (1 + Real.log q))) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### The `m`-sums of the expanded square -/

/-- The inner `m`-sum for two windows and two primes is an interval geometric sum. -/
private theorem blk8_G_bound (M R P p1 p2 x1 x2 : ℕ) (α : ℝ) (hP : 1 ≤ P) (hp1 : P ≤ p1)
    (hp2 : 1 ≤ p2) :
    ‖∑ m ∈ Finset.range R, (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
        (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M) then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α)) else 0)‖ ≤
      2 * (2 * M / P + 1) / (1 + 2 * (2 * M / P + 1) *
        |((p1 : ℝ) - p2) * α - round (((p1 : ℝ) - p2) * α)|) := by
  rw [← Finset.sum_filter]
  have hp1' : 0 < p1 := by omega
  have hp2' : 0 < p2 := by omega
  have e1 : ∀ m : ℕ, x1 / p1 + 1 ≤ m ↔ x1 < m * p1 := fun m => by
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hp1']
  have e2 : ∀ m : ℕ, x2 / p2 + 1 ≤ m ↔ x2 < m * p2 := fun m => by
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hp2']
  have hE : (Finset.range R).filter (fun m => (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
      (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M)) = Finset.Icc (max (x1 / p1 + 1) (x2 / p2 + 1))
        (min (min ((x1 + 2 * M) / p1) ((x2 + 2 * M) / p2)) (R - 1)) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, max_le_iff, le_min_iff, le_min_iff,
      Nat.le_div_iff_mul_le hp1', Nat.le_div_iff_mul_le hp2', e1, e2]
    constructor
    · rintro ⟨hm, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, by omega⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, hm⟩
      have hm1 : 1 ≤ m := (Nat.le_add_left 1 (x1 / p1)).trans ((e1 m).mpr h1)
      exact ⟨by clear e1 e2; omega, ⟨h1, h2⟩, h3, h4⟩
  rw [hE]
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = max (x1 / p1 + 1) (x2 / p2 + 1) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = min (min ((x1 + 2 * M) / p1) ((x2 + 2 * M) / p2)) (R - 1) :=
    ⟨_, rfl⟩
  rw [← hlo, ← hhi]
  have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * M / P + 1 := by
    rw [Nat.card_Icc]
    have hv := Nat.div_mul_le_self (x1 + 2 * M) p1
    have hu := Nat.lt_div_mul_add (a := x1) hp1'
    have hc : hi + 1 - lo ≤ (x1 + 2 * M) / p1 - x1 / p1 := by
      have : hi ≤ (x1 + 2 * M) / p1 := by rw [hhi]; exact (min_le_left _ _).trans (min_le_left _ _)
      have : x1 / p1 + 1 ≤ lo := by rw [hlo]; exact le_max_left _ _
      omega
    have hc2 : ((x1 + 2 * M) / p1 - x1 / p1) * p1 ≤ 2 * M + p1 := by
      rw [Nat.sub_mul]
      generalize (x1 + 2 * M) / p1 * p1 = A at hv ⊢
      generalize x1 / p1 * p1 = B at hu ⊢
      omega
    have hc3 : ((hi + 1 - lo : ℕ) : ℝ) * p1 ≤ 2 * M + p1 := by
      have := Nat.mul_le_mul_right p1 hc
      exact_mod_cast this.trans hc2
    have hp1r : (0 : ℝ) < p1 := by exact_mod_cast hp1'
    have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hPp : (P : ℝ) ≤ p1 := by exact_mod_cast hp1
    have h4 : ((hi + 1 - lo : ℕ) : ℝ) ≤ 2 * M / p1 + 1 := by
      rw [div_add_one hp1r.ne', le_div_iff₀ hp1r]; linarith
    have h5 : 2 * (M : ℝ) / p1 ≤ 2 * M / P :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hPp
    linarith
  have hnorm : ‖∑ m ∈ Finset.Icc lo hi, ee ((m : ℝ) * (((p1 : ℝ) - p2) * α))‖ ≤
      ((Finset.Icc lo hi).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [blk8_norm_ee, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]
  exact blk8_phi_bound _ _ _ (norm_nonneg _) (hnorm.trans hcard) (blk8_geom lo hi _)
    (abs_nonneg _)

/-- The inner `m`-sum vanishes unless `x2` lies in a window of length `6M` around `x1 p2 / p1`. -/
private theorem blk8_G_zero (M R P p1 p2 x1 x2 : ℕ) (α : ℝ) (hp1 : P ≤ p1) (hp1' : 1 ≤ p1)
    (hp2 : 1 ≤ p2) (hp2' : p2 < 2 * P)
    (hx : ¬ (x1 * p2 / p1 + 1 ≤ x2 + 2 * M ∧ x2 ≤ x1 * p2 / p1 + 4 * M)) :
    (∑ m ∈ Finset.range R, (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
        (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M) then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α))
          else 0)) = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  rw [ite_eq_right_iff]
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  exfalso
  apply hx
  obtain ⟨k, hk⟩ : ∃ k, k = x1 * p2 / p1 := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : k * p1 ≤ x1 * p2 := by rw [hk]; exact Nat.div_mul_le_self _ _
  have hk2 : x1 * p2 < k * p1 + p1 := by rw [hk]; exact Nat.lt_div_mul_add (by omega)
  constructor
  · by_contra hc
    push Not at hc
    have h5 : (x2 + 2 * M) * p1 ≤ k * p1 := Nat.mul_le_mul_right p1 (show x2 + 2 * M ≤ k by omega)
    have h6 : x1 * p2 < m * p1 * p2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < p2 by omega)
    have h7 : m * p2 * p1 ≤ (x2 + 2 * M) * p1 := Nat.mul_le_mul_right p1 h4
    nlinarith
  · by_contra hc
    push Not at hc
    have h5 : x2 * p1 < m * p2 * p1 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < p1 by omega)
    have h6 : m * p1 * p2 ≤ (x1 + 2 * M) * p2 := Nat.mul_le_mul_right p2 h2
    have h7 : (k + 4 * M + 1) * p1 ≤ x2 * p1 := Nat.mul_le_mul_right p1 (show k + 4 * M + 1 ≤ x2 by omega)
    have h8 : M * p2 ≤ M * (2 * p1) := Nat.mul_le_mul_left M (show p2 ≤ 2 * p1 by omega)
    nlinarith

/-- Sum over `x2` of a bounded function supported on a window of length `6M`. -/
private theorem blk8_window_sum (f : ℕ → ℝ) (S : Finset ℕ) (k M : ℕ) (φ : ℝ)
    (h0 : ∀ x, 0 ≤ f x) (hφ : ∀ x, f x ≤ φ)
    (hz : ∀ x, ¬ (k + 1 ≤ x + 2 * M ∧ x ≤ k + 4 * M) → f x = 0) :
    ∑ x ∈ S, f x ≤ 6 * M * φ := by
  have hφ0 : 0 ≤ φ := (h0 0).trans (hφ 0)
  rw [← Finset.sum_filter_of_ne (p := fun x => k + 1 ≤ x + 2 * M ∧ x ≤ k + 4 * M)
    (fun x _ hx => by by_contra hc; exact hx (hz x hc))]
  refine (Finset.sum_le_sum fun x _ => hφ x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : S.filter (fun x => k + 1 ≤ x + 2 * M ∧ x ≤ k + 4 * M) ⊆
      Finset.Icc (k + 1 - 2 * M) (k + 4 * M) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc2 : ((S.filter (fun x => k + 1 ≤ x + 2 * M ∧ x ≤ k + 4 * M)).card : ℝ) ≤ 6 * M := by
    have : (S.filter (fun x => k + 1 ≤ x + 2 * M ∧ x ≤ k + 4 * M)).card ≤ 6 * M := by omega
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc2 hφ0

/-! ### The bilinear (type II) estimate -/

private theorem blk8_norm_sum4 {ι : Type*} (s1 s2 s3 s4 : Finset ι) (f : ι → ι → ι → ι → ℂ) :
    ‖∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f a b c d‖ ≤
      ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, ‖f a b c d‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))

/-- Cauchy--Schwarz over `m` after duality: the square of the type II sum is bounded by the
four-fold sum of the inner geometric sums. -/
private theorem blk8_typeII (N M R P : ℕ) (B : Finset ℕ) (θ c g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (Θ α : ℝ) (hP : 1 ≤ P)
    (hB : ∀ p ∈ B, P ≤ p) (hθ : ∀ x, ‖θ x‖ ≤ Θ) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ B, ∑ m ∈ Finset.range R,
        (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ^ 2 ≤
      (((N + 2 * M) / P : ℕ) + 1 : ℝ) * Θ ^ 2 *
        ∑ p1 ∈ B, ∑ x1 ∈ Finset.range (N + 1), ∑ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1),
          ‖∑ m ∈ Finset.range R, (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
            (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M) then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α))
              else 0)‖ := by
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans (hθ 0)
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ → ℕ → ℂ, A = fun m p x =>
      (θ x * g p) * (if x < m * p ∧ m * p ≤ x + 2 * M then ee (((m * p : ℕ) : ℝ) * α) else 0) :=
    ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℂ, U = fun m => ∑ p ∈ B, ∑ x ∈ Finset.range (N + 1), A m p x :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℕ → ℂ, F = fun x p m =>
      θ x * (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0) :=
    ⟨_, rfl⟩
  have h1 : (∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ B, ∑ m ∈ Finset.range R,
        (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)) =
      ∑ m ∈ Finset.range R, c m * U m := by
    have e0 : (∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ B, ∑ m ∈ Finset.range R,
        (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)) =
        ∑ x ∈ Finset.range (N + 1), ∑ p ∈ B, ∑ m ∈ Finset.range R, F x p m := by
      simp only [Finset.mul_sum, hF]
    rw [e0]
    calc ∑ x ∈ Finset.range (N + 1), ∑ p ∈ B, ∑ m ∈ Finset.range R, F x p m
        = ∑ x ∈ Finset.range (N + 1), ∑ m ∈ Finset.range R, ∑ p ∈ B, F x p m :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.range R, ∑ x ∈ Finset.range (N + 1), ∑ p ∈ B, F x p m :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.range R, ∑ p ∈ B, ∑ x ∈ Finset.range (N + 1), F x p m :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.range R, c m * U m := by
          rw [hU]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun x _ => ?_
          rw [hF, hA]
          dsimp only
          split_ifs <;> ring
  have hUz : ∀ m, ¬ m * P ≤ N + 2 * M → U m = 0 := by
    intro m hm
    rw [hU]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun x hx => ?_
    rw [hA]
    have hx' := Finset.mem_range.mp hx
    have hmp : m * P ≤ m * p := Nat.mul_le_mul_left m (hB p hp)
    simp only [show ¬ (x < m * p ∧ m * p ≤ x + 2 * M) by omega, ↓reduceIte, mul_zero]
  obtain ⟨Fm, hFm⟩ : ∃ Fm : Finset ℕ, Fm = (Finset.range R).filter (fun m => m * P ≤ N + 2 * M) :=
    ⟨_, rfl⟩
  have h2 : ‖∑ m ∈ Finset.range R, c m * U m‖ ≤ ∑ m ∈ Fm, ‖U m‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∑ m ∈ Finset.range R, ‖c m * U m‖ ≤ ∑ m ∈ Finset.range R, ‖U m‖ := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc m)
    refine this.trans (le_of_eq ?_)
    rw [hFm, Finset.sum_filter_of_ne]
    intro m _ hm
    by_contra hc'
    exact hm (by rw [hUz m hc', norm_zero])
  have h4 : (Fm.card : ℝ) ≤ (((N + 2 * M) / P : ℕ) + 1 : ℝ) := by
    have hP0 : 0 < P := hP
    have hsub : Fm ⊆ Finset.range ((N + 2 * M) / P + 1) := by
      intro m hm
      rw [hFm, Finset.mem_filter] at hm
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hP0]
      exact hm.2
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h5 : ∑ m ∈ Fm, ‖U m‖ ^ 2 ≤ ∑ m ∈ Finset.range R, ‖U m‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (by rw [hFm]; exact Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ, K = fun m p1 x1 p2 x2 =>
      A m p1 x1 * (starRingEnd ℂ) (A m p2 x2) := ⟨_, rfl⟩
  have h6 : ∑ m ∈ Finset.range R, ‖U m‖ ^ 2 ≤ Θ ^ 2 *
        ∑ p1 ∈ B, ∑ x1 ∈ Finset.range (N + 1), ∑ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1),
          ‖∑ m ∈ Finset.range R, (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
            (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M) then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α))
              else 0)‖ := by
    have e1 : ((∑ m ∈ Finset.range R, ‖U m‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range R, U m * (starRingEnd ℂ) (U m) := by
      push_cast
      exact Finset.sum_congr rfl fun m _ => (Complex.mul_conj' (U m)).symm
    have e2 : ∀ m, U m * (starRingEnd ℂ) (U m) = ∑ p1 ∈ B, ∑ x1 ∈ Finset.range (N + 1),
        ∑ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1), K m p1 x1 p2 x2 := by
      intro m
      rw [hU, hK]
      dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [map_sum, Finset.mul_sum]
    have e3 : ∑ m ∈ Finset.range R, ∑ p1 ∈ B, ∑ x1 ∈ Finset.range (N + 1),
        ∑ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1), K m p1 x1 p2 x2 =
        ∑ p1 ∈ B, ∑ x1 ∈ Finset.range (N + 1), ∑ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1),
          ∑ m ∈ Finset.range R, K m p1 x1 p2 x2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.sum_comm]
    have e4 : ∀ p1 x1 p2 x2, ∑ m ∈ Finset.range R, K m p1 x1 p2 x2 =
        (θ x1 * g p1) * (starRingEnd ℂ) (θ x2 * g p2) * ∑ m ∈ Finset.range R,
          (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧ (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M)
            then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α)) else 0) := by
      intro p1 x1 p2 x2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hK, hA]
      by_cases c1 : x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M <;>
        by_cases c2 : x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M <;>
        simp only [c1, c2, and_self, and_true, and_false, ↓reduceIte,
          mul_zero, zero_mul, map_zero, map_mul]
      rw [blk8_ee_conj]
      have : ee (((m * p1 : ℕ) : ℝ) * α) * ee (-(((m * p2 : ℕ) : ℝ) * α)) =
          ee ((m : ℝ) * (((p1 : ℝ) - p2) * α)) := by
        rw [← blk8_ee_add]; congr 1; push_cast; ring
      rw [← this]; ring
    have hnorm : ‖∑ m ∈ Finset.range R, U m * (starRingEnd ℂ) (U m)‖ =
        ∑ m ∈ Finset.range R, ‖U m‖ ^ 2 := by
      rw [← e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← hnorm, Finset.sum_congr rfl fun m _ => e2 m, e3]
    refine (blk8_norm_sum4 _ _ _ _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x2 _ => ?_
    rw [e4, norm_mul, norm_mul, Complex.norm_conj, sq]
    have htg (x p : ℕ) : ‖θ x * g p‖ ≤ Θ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg p)).trans (hθ x)
    gcongr
    · exact htg x1 p1
    · exact htg x2 p2
  rw [h1]
  have hsum0 : 0 ≤ ∑ m ∈ Fm, ‖U m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖∑ m ∈ Finset.range R, c m * U m‖ ^ 2 ≤ (∑ m ∈ Fm, ‖U m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (Fm.card : ℝ) * ∑ m ∈ Fm, ‖U m‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (((N + 2 * M) / P : ℕ) + 1 : ℝ) * ∑ m ∈ Finset.range R, ‖U m‖ ^ 2 :=
        mul_le_mul h4 h5 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-- One dyadic block: type II bound + window counting + Vinogradov. -/
private theorem blk8_block (N M R P : ℕ) (B : Finset ℕ) (θ c g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (Θ α : ℝ) (a : ℤ) (q : ℕ)
    (hP : 1 ≤ P) (hB : ∀ p ∈ B, P ≤ p ∧ p < 2 * P) (hθ : ∀ x, ‖θ x‖ ≤ Θ)
    (hc : ∀ m, ‖c m‖ ≤ 1) (hq : 1 ≤ q) (hgcd : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ B, ∑ m ∈ Finset.range R,
        (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ^ 2 ≤
      (((N + 2 * M) / P : ℕ) + 1 : ℝ) * Θ ^ 2 * ((B.card : ℝ) * (((N : ℝ) + 1) * (6 * M *
        (((P / (q / 2 + 1) : ℕ) + 1 : ℝ) *
          (2 * (2 * (2 * M / P + 1) + 2 * q * (1 + Real.log q))))))) := by
  refine (blk8_typeII N M R P B θ c g hg Θ α hP (fun p hp => (hB p hp).1) hθ hc).trans ?_
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans (hθ 0)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * (M : ℝ) / P + 1 := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨VB, hVBdef⟩ : ∃ VB : ℝ, VB = ((P / (q / 2 + 1) : ℕ) + 1 : ℝ) *
      (2 * (2 * L + 2 * q * (1 + Real.log q))) := ⟨_, rfl⟩
  rw [← hVBdef]
  have hVB : ∀ p1 ∈ B, ∑ p2 ∈ B, 2 * L / (1 + 2 * L *
      |((p1 : ℝ) - p2) * α - round (((p1 : ℝ) - p2) * α)|) ≤ VB := by
    intro p1 _
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun i : ℕ => 2 * L / (1 + 2 * L *
        |(((((p1 : ℤ) - (2 * P - 1)) + i : ℤ)) : ℝ) * α -
          round (((((p1 : ℤ) - (2 * P - 1)) + i : ℤ) : ℝ) * α)|) := ⟨_, rfl⟩
    have hv := blk8_vino α a q hq hgcd hα ((p1 : ℤ) - (2 * P - 1)) P L f
      (fun i => by rw [hf]; positivity)
      (fun i => by
        rw [hf]; dsimp only
        rw [div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg ((((((p1 : ℤ) - (2 * P - 1)) + i : ℤ)) : ℝ) * α -
          round (((((p1 : ℤ) - (2 * P - 1)) + i : ℤ) : ℝ) * α)), mul_nonneg hL0 (abs_nonneg
          ((((((p1 : ℤ) - (2 * P - 1)) + i : ℤ)) : ℝ) * α -
          round (((((p1 : ℤ) - (2 * P - 1)) + i : ℤ) : ℝ) * α)))])
      (fun i => by
        rw [hf]; dsimp only
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg ((((((p1 : ℤ) - (2 * P - 1)) + i : ℤ)) : ℝ) * α -
          round (((((p1 : ℤ) - (2 * P - 1)) + i : ℤ) : ℝ) * α)), mul_nonneg hL0 (abs_nonneg
          ((((((p1 : ℤ) - (2 * P - 1)) + i : ℤ)) : ℝ) * α -
          round (((((p1 : ℤ) - (2 * P - 1)) + i : ℤ) : ℝ) * α)))])
    rw [hVBdef]
    refine le_trans ?_ hv
    have hinj : Set.InjOn (fun p2 => 2 * P - 1 - p2) (B : Set ℕ) := by
      intro u hu v hv' huv
      have := (hB u hu).2
      have := (hB v hv').2
      simp only at huv
      omega
    have hcongr : ∀ p2 ∈ B, 2 * L / (1 + 2 * L *
        |((p1 : ℝ) - p2) * α - round (((p1 : ℝ) - p2) * α)|) = f (2 * P - 1 - p2) := by
      intro p2 hp2
      rw [hf]
      have h1 := (hB p2 hp2).2
      have h2 := (hB p2 hp2).1
      have hz : ((((p1 : ℤ) - (2 * P - 1)) + ((2 * P - 1 - p2 : ℕ) : ℤ) : ℤ) : ℝ) =
          (p1 : ℝ) - p2 := by
        have : (((p1 : ℤ) - (2 * P - 1)) + ((2 * P - 1 - p2 : ℕ) : ℤ) : ℤ) =
            (p1 : ℤ) - p2 := by omega
        rw [this]; push_cast; ring
      dsimp only
      rw [hz]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_image (f := f) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by rw [hf]; positivity)
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨p2, hp2, rfl⟩ := hi
    have := (hB p2 hp2).1
    rw [Finset.mem_range]
    omega
  have hinner : ∀ p1 ∈ B, ∀ x1 : ℕ, ∑ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1),
      ‖∑ m ∈ Finset.range R, (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
        (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M) then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α))
          else 0)‖ ≤ 6 * M * VB := by
    intro p1 hp1 x1
    have hbd : ∀ p2 ∈ B, ∑ x2 ∈ Finset.range (N + 1),
        ‖∑ m ∈ Finset.range R, (if (x1 < m * p1 ∧ m * p1 ≤ x1 + 2 * M) ∧
          (x2 < m * p2 ∧ m * p2 ≤ x2 + 2 * M) then ee ((m : ℝ) * (((p1 : ℝ) - p2) * α))
            else 0)‖ ≤ 6 * M * (2 * L / (1 + 2 * L *
              |((p1 : ℝ) - p2) * α - round (((p1 : ℝ) - p2) * α)|)) := by
      intro p2 hp2
      have hp1P := hB p1 hp1
      have hp2P := hB p2 hp2
      refine blk8_window_sum _ _ (x1 * p2 / p1) M _ (fun _ => norm_nonneg _) (fun x2 => ?_)
        (fun x2 hx2 => ?_)
      · have := blk8_G_bound M R P p1 p2 x1 x2 α hP hp1P.1 (by omega)
        rw [← hL] at this
        exact this
      · rw [blk8_G_zero M R P p1 p2 x1 x2 α hp1P.1 (by omega) (by omega) hp2P.2 hx2, norm_zero]
    refine (Finset.sum_le_sum hbd).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hVB p1 hp1) (by positivity)
  calc _ ≤ ∑ p1 ∈ B, ∑ x1 ∈ Finset.range (N + 1), 6 * (M : ℝ) * VB :=
        Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun x1 _ => hinner p1 hp1 x1
    _ = (B.card : ℝ) * (((N : ℝ) + 1) * (6 * M * VB)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

/-- Bound on one dyadic block `B` of primes in `[P₁, Q₁]`. -/
private theorem weighted_block (X H P₁ Q₁ W α : ℝ) (a : ℤ) (q P : ℕ) (B : Finset ℕ)
    (θ c g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hH16 : 16 ≤ H) (hHX : H ≤ X) (hlogH1 : 1 ≤ Real.log H)
    (hW1 : 1 ≤ W) (hWP₁ : W ≤ P₁) (hP₁P : P₁ ≤ (P : ℝ)) (hQ₁H : Q₁ ≤ H / W ^ 3)
    (hWq : W < (q : ℝ)) (hqH : (q : ℝ) ≤ H / W) (hgcd : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hP1 : 1 ≤ P) (hB : ∀ p ∈ B, P ≤ p ∧ p < 2 * P) (hBQ : ∀ p ∈ B, (p : ℝ) ≤ Q₁)
    (hθ : ∀ x, ‖θ x‖ ≤ 2 * (⌊H⌋₊ : ℝ)) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖∑ x ∈ Finset.range (⌊X⌋₊ + 1), θ x * ∑ p ∈ B, ∑ m ∈ Finset.range (⌊X⌋₊ + 2 * ⌊H⌋₊ + 1),
        (if x < m * p ∧ m * p ≤ x + 2 * ⌊H⌋₊ then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ≤
      140 * H ^ 2 * X * Real.sqrt (Real.log H / W) := by
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := by linarith
  have hWpos : 0 < W := by linarith
  have hlogH0 : 0 ≤ Real.log H := by linarith
  by_cases hBemp : B = ∅
  · rw [hBemp]
    simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hPQ₁ : (P : ℝ) ≤ Q₁ := le_trans (by exact_mod_cast (hB p₀ hp₀).1) (hBQ p₀ hp₀)
    have hq1 : 1 ≤ q := by
      have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt hW1 hWq
      have : 1 < q := by exact_mod_cast this
      omega
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊H⌋₊ := ⟨_, rfl⟩
    rw [← hN, ← hM]
    have hMle : (M : ℝ) ≤ H := by rw [hM]; exact Nat.floor_le hHpos.le
    have hNle : (N : ℝ) ≤ X := by rw [hN]; exact Nat.floor_le hXpos.le
    have hWleW3 : W ≤ W ^ 3 := by
      have := pow_le_pow_right₀ hW1 (show 1 ≤ 3 by norm_num)
      simpa only [pow_one] using this
    have hQ₁leH : Q₁ ≤ H := hQ₁H.trans (div_le_self hHpos.le (hW1.trans hWleW3))
    have hPH : (P : ℝ) ≤ H := hPQ₁.trans hQ₁leH
    have hPX : (P : ℝ) ≤ X := hPH.trans hHX
    have hsq := blk8_block N M (N + 2 * M + 1) P B θ c g hg (2 * (M : ℝ)) α a q
      hP1 hB (by rw [hM]; exact hθ) hc hq1 hgcd hα
    have hf1 : (((N + 2 * M) / P : ℕ) + 1 : ℝ) ≤ 4 * X / (P : ℝ) := by
      have hdiv : (((N + 2 * M) / P : ℕ) : ℝ) * (P : ℝ) ≤ (N : ℝ) + 2 * (M : ℝ) := by
        have hnat := Nat.div_mul_le_self (N + 2 * M) P
        have hreal : ((((N + 2 * M) / P * P : ℕ) : ℝ)) ≤ ((N + 2 * M : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hreal
        exact hreal
      rw [le_div_iff₀ hPpos, add_mul, one_mul]
      linarith only [hdiv, hPX, hNle, hMle, hHX]
    have hf2 : (2 * (M : ℝ)) ^ 2 ≤ 4 * H ^ 2 := by nlinarith
    have hf3 : (B.card : ℝ) ≤ (P : ℝ) := by
      have hsub : B ⊆ Finset.Ico P (2 * P) := fun p hp =>
        Finset.mem_Ico.mpr (hB p hp)
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      have : B.card ≤ P := by omega
      exact_mod_cast this
    have hf4 : (N : ℝ) + 1 ≤ 2 * X := by linarith
    have hf5 : 6 * (M : ℝ) ≤ 6 * H := by linarith
    have hf6 : ((P / (q / 2 + 1) : ℕ) + 1 : ℝ) ≤ 2 * ((P : ℝ) / (q : ℝ) + 1) := by
      have hq2 : (q : ℝ) / 2 ≤ ((q / 2 + 1 : ℕ) : ℝ) := by
        have : q ≤ 2 * (q / 2 + 1) := by omega
        have : (q : ℝ) ≤ 2 * ((q / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdiv : ((P / (q / 2 + 1) : ℕ) : ℝ) * ((q / 2 + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
        have hnat := Nat.div_mul_le_self P (q / 2 + 1)
        exact_mod_cast hnat
      have hdiv2 : ((P / (q / 2 + 1) : ℕ) : ℝ) * ((q : ℝ) / 2) ≤ (P : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hq2 (by positivity)) hdiv
      have hdiv3 : ((P / (q / 2 + 1) : ℕ) : ℝ) ≤ 2 * (P : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqpos]; linarith
      have hrw : 2 * ((P : ℝ) / (q : ℝ) + 1) = 2 * (P : ℝ) / (q : ℝ) + 2 := by ring
      rw [hrw]
      linarith only [hdiv3]
    have hf7 : 2 * (2 * (2 * (M : ℝ) / (P : ℝ) + 1) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
        12 * (H / (P : ℝ) + (q : ℝ) * Real.log H) := by
      have h1 : 2 * (M : ℝ) / (P : ℝ) ≤ 2 * (H / (P : ℝ)) := by
        have hstep : 2 * (M : ℝ) / (P : ℝ) ≤ 2 * H / (P : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hPpos.le
        have hsame : 2 * H / (P : ℝ) = 2 * (H / (P : ℝ)) := by ring
        linarith only [hstep, hsame]
      have h2 : (1 : ℝ) ≤ H / (P : ℝ) := (one_le_div hPpos).mpr hPH
      have hqH' : (q : ℝ) ≤ H := hqH.trans (div_le_self hHpos.le hW1)
      have h3 : 1 + Real.log (q : ℝ) ≤ 2 * Real.log H := by
        have := Real.log_le_log hqpos hqH'
        linarith
      have h4 : 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 4 * (q : ℝ) * Real.log H := by
        nlinarith
      have hqL : 0 ≤ (q : ℝ) * Real.log H := by positivity
      linarith only [h1, h2, h4, hqL]
    have hprod :
        (((N + 2 * M) / P : ℕ) + 1 : ℝ) * (2 * (M : ℝ)) ^ 2 *
          ((B.card : ℝ) * (((N : ℝ) + 1) * (6 * (M : ℝ) *
            (((P / (q / 2 + 1) : ℕ) + 1 : ℝ) *
              (2 * (2 * (2 * (M : ℝ) / (P : ℝ) + 1) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))))))) ≤
        (4 * X / (P : ℝ)) * (4 * H ^ 2) *
          ((P : ℝ) * ((2 * X) * ((6 * H) *
            ((2 * ((P : ℝ) / (q : ℝ) + 1)) * (12 * (H / (P : ℝ) + (q : ℝ) * Real.log H)))))) := by
      have h7nn : 0 ≤ 2 * (2 * (2 * (M : ℝ) / (P : ℝ) + 1) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
        positivity
      gcongr
    have halg :
        (4 * X / (P : ℝ)) * (4 * H ^ 2) *
          ((P : ℝ) * ((2 * X) * ((6 * H) *
            ((2 * ((P : ℝ) / (q : ℝ) + 1)) * (12 * (H / (P : ℝ) + (q : ℝ) * Real.log H)))))) =
        4608 * X ^ 2 * H ^ 3 *
          (H / (q : ℝ) + (P : ℝ) * Real.log H + H / (P : ℝ) + (q : ℝ) * Real.log H) := by
      field_simp [hPpos.ne', hqpos.ne']
      ring
    have hHlogH : H ≤ H * Real.log H := le_mul_of_one_le_right hHpos.le hlogH1
    have ht1 : H / (q : ℝ) ≤ H * Real.log H / W := by
      calc H / (q : ℝ) ≤ H / W := div_le_div_of_nonneg_left hHpos.le hWpos hWq.le
        _ ≤ H * Real.log H / W := div_le_div_of_nonneg_right hHlogH hWpos.le
    have ht2 : (P : ℝ) * Real.log H ≤ H * Real.log H / W := by
      have hP_HW : (P : ℝ) ≤ H / W :=
        hPQ₁.trans (hQ₁H.trans (div_le_div_of_nonneg_left hHpos.le hWpos hWleW3))
      calc (P : ℝ) * Real.log H ≤ (H / W) * Real.log H :=
            mul_le_mul_of_nonneg_right hP_HW hlogH0
        _ = H * Real.log H / W := by ring
    have ht3 : H / (P : ℝ) ≤ H * Real.log H / W := by
      calc H / (P : ℝ) ≤ H / W := div_le_div_of_nonneg_left hHpos.le hWpos (hWP₁.trans hP₁P)
        _ ≤ H * Real.log H / W := div_le_div_of_nonneg_right hHlogH hWpos.le
    have ht4 : (q : ℝ) * Real.log H ≤ H * Real.log H / W := by
      calc (q : ℝ) * Real.log H ≤ (H / W) * Real.log H :=
            mul_le_mul_of_nonneg_right hqH hlogH0
        _ = H * Real.log H / W := by ring
    have h4sum : H / (q : ℝ) + (P : ℝ) * Real.log H + H / (P : ℝ) + (q : ℝ) * Real.log H ≤
        4 * (H * Real.log H / W) := by linarith
    have hsq2 :
        ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ B, ∑ m ∈ Finset.range (N + 2 * M + 1),
          (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ^ 2 ≤
        (140 * H ^ 2 * X * Real.sqrt (Real.log H / W)) ^ 2 := by
      have hsqrhs : (140 * H ^ 2 * X * Real.sqrt (Real.log H / W)) ^ 2 =
          19600 * H ^ 4 * X ^ 2 * (Real.log H / W) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsqrhs]
      refine hsq.trans (hprod.trans ?_)
      rw [halg]
      have hstep : 4608 * X ^ 2 * H ^ 3 *
          (H / (q : ℝ) + (P : ℝ) * Real.log H + H / (P : ℝ) + (q : ℝ) * Real.log H) ≤
          4608 * X ^ 2 * H ^ 3 * (4 * (H * Real.log H / W)) :=
        mul_le_mul_of_nonneg_left h4sum (by positivity)
      have hconst : 4608 * X ^ 2 * H ^ 3 * (4 * (H * Real.log H / W)) =
          18432 * H ^ 4 * X ^ 2 * (Real.log H / W) := by ring
      have hnn : 0 ≤ H ^ 4 * X ^ 2 * (Real.log H / W) := by positivity
      linarith
    have hrhs0 : 0 ≤ 140 * H ^ 2 * X * Real.sqrt (Real.log H / W) := by positivity
    exact le_of_pow_le_pow_left₀ two_ne_zero hrhs0 hsq2

private def blk8_primes (P₁ Q₁ : ℝ) : Finset ℕ := (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter Nat.Prime

private def blk8_omega (P₁ Q₁ : ℝ) (n : ℕ) : ℕ := ((blk8_primes P₁ Q₁).filter (· ∣ n)).card

private theorem blk8_mem_primes {P₁ Q₁ : ℝ} (hQ : 0 ≤ Q₁) (p : ℕ) :
    p ∈ blk8_primes P₁ Q₁ ↔ p.Prime ∧ P₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q₁ := by
  unfold blk8_primes
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hQ]
  tauto

private theorem blk8_omega_mul {P₁ Q₁ : ℝ} {p : ℕ} (hp : p ∈ blk8_primes P₁ Q₁) (m : ℕ)
    (hpm : ¬ p ∣ m) : blk8_omega P₁ Q₁ (m * p) = blk8_omega P₁ Q₁ m + 1 := by
  have hpr : ∀ p' ∈ blk8_primes P₁ Q₁, p'.Prime := fun p' h => by
    unfold blk8_primes at h; exact (Finset.mem_filter.mp h).2
  have hpp := hpr p hp
  unfold blk8_omega
  have : (blk8_primes P₁ Q₁).filter (· ∣ m * p) =
      insert p ((blk8_primes P₁ Q₁).filter (· ∣ m)) := by
    ext p'
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp', hd⟩
      rcases (Nat.Prime.dvd_mul (hpr p' hp')).mp hd with h | h
      · exact Or.inr ⟨hp', h⟩
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (hpr p' hp') hpp).mp h)
    · rintro (rfl | ⟨hp', h⟩)
      · exact ⟨hp, dvd_mul_left _ _⟩
      · exact ⟨hp', Dvd.dvd.mul_right h p⟩
  rw [this, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, not_and]
  intro _
  exact hpm

private def filtered (g : ℕ → ℂ) (P Q : ℝ) (n : ℕ) : ℂ :=
  if blk8_omega P Q n = 0 then 0 else g n

private theorem norm_sub_filtered (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (P Q : ℝ)
    (hQ : 0 ≤ Q) (n : ℕ) : ‖g n - filtered g P Q n‖ ≤ roughInd P Q n := by
  unfold filtered roughInd
  by_cases h : blk8_omega P Q n = 0
  · have hs : ∀ p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n := by
      intro p hp hl hu hd
      have hm : p ∈ (blk8_primes P Q).filter (· ∣ n) :=
        mem_filter.mpr ⟨(blk8_mem_primes hQ p).mpr ⟨hp, hl, hu⟩, hd⟩
      exact (card_pos.mpr ⟨p, hm⟩).ne' h
    rw [ite_eq_left h, ite_eq_left hs, sub_zero]
    exact hg n
  · rw [ite_eq_right h, sub_self, norm_zero]
    split <;> norm_num

private def blk8_c (g : ℕ → ℂ) (P Q : ℝ) (m : ℕ) : ℂ :=
  g m / ((blk8_omega P Q m + 1 : ℕ) : ℂ)

private def blk8_h (g : ℕ → ℂ) (P Q : ℝ) (n : ℕ) : ℂ :=
  g n / (blk8_omega P Q n : ℂ)

private theorem norm_div_nat (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖z / (n : ℂ)‖ ≤ 1 := by
  rcases n with _ | n
  · simp
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).trans hz

private theorem blk8_ramare (g : ℕ → ℂ) (P Q : ℝ) (n : ℕ) :
    filtered g P Q n =
      ∑ p ∈ blk8_primes P Q, if p ∣ n then blk8_h g P Q n else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold blk8_h filtered
  change _ = (blk8_omega P Q n : ℂ) * _
  by_cases h : blk8_omega P Q n = 0
  · simp [h]
  · rw [ite_eq_right h, mul_div_cancel₀ _ (by exact_mod_cast h : (blk8_omega P Q n : ℂ) ≠ 0)]

private theorem blk8_h_mul (g : ℕ → ℂ) (hm : ∀ m n, g (m * n) = g m * g n)
    {P Q : ℝ} {p : ℕ} (hp : p ∈ blk8_primes P Q) (m : ℕ) (hpm : ¬ p ∣ m) :
    blk8_h g P Q (m * p) = blk8_c g P Q m * g p := by
  rw [blk8_h, blk8_c, blk8_omega_mul hp m hpm, hm, div_mul_eq_mul_div]

/-- Writing `n = m p` inside a window. -/
private theorem blk8_window_mul (N M x p : ℕ) (hx : x ≤ N) (hp : 1 ≤ p) (g : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc x (x + 2 * M), (if p ∣ n then g n else 0) =
      ∑ m ∈ Finset.range (N + 2 * M + 1),
        (if x < m * p ∧ m * p ≤ x + 2 * M then g (m * p) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun m => m * p) (((Finset.range (N + 2 * M + 1)).filter
      (fun m => x < m * p ∧ m * p ≤ x + 2 * M) : Finset ℕ) : Set ℕ) := by
    intro u _ v _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  rw [← Finset.sum_image (f := g) hinj]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
    have : k ≤ p * k := Nat.le_mul_of_pos_left k hp
    refine ⟨k, ⟨by omega, by rw [mul_comm]; exact h1, by rw [mul_comm]; exact h2⟩, mul_comm _ _⟩
  · rintro ⟨m, ⟨_, h1, h2⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, dvd_mul_left p m⟩

/-! ### Square-divisor error bound and dyadic decomposition -/

private theorem blk8_sum_inv_sq_telescope (a b : ℕ) (_ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
  | succ b hab ih =>
    have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

private theorem blk8_sum_inv_sq (a b : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  rcases lt_or_ge b a with hlt | hle
  · have hemp : Finset.Icc a b = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity
  · have hterm : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans ha hk.1)
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hk1pos.ne' hkpos.ne', one_mul, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hbpos : (0 : ℝ) < (b : ℝ) := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hle)
      linarith
    calc ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := blk8_sum_inv_sq_telescope a b ha hle
      _ ≤ 1 / ((a : ℝ) - 1) := by linarith [div_pos one_pos hbpos]

private theorem blk8_primes_inv_sq (P₁ Q₁ : ℝ) (hP₁ : 10 ≤ P₁) :
    ∑ p ∈ blk8_primes P₁ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / P₁ := by
  have ha : 2 ≤ ⌈P₁⌉₊ := by
    have h10 : (10 : ℝ) ≤ (⌈P₁⌉₊ : ℝ) := le_trans hP₁ (Nat.le_ceil P₁)
    have h10n : (10 : ℕ) ≤ ⌈P₁⌉₊ := by exact_mod_cast h10
    omega
  have hsub : blk8_primes P₁ Q₁ ⊆ Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊ := by
    unfold blk8_primes; exact Finset.filter_subset _ _
  have h1 : ∑ p ∈ blk8_primes P₁ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := blk8_sum_inv_sq ⌈P₁⌉₊ ⌊Q₁⌋₊ ha
  have hP₁pos : 0 < P₁ := by linarith
  have hceil : P₁ ≤ (⌈P₁⌉₊ : ℝ) := Nat.le_ceil P₁
  have h3 : 1 / ((⌈P₁⌉₊ : ℝ) - 1) ≤ 2 / P₁ := by
    rw [div_le_div_iff₀ (by linarith) hP₁pos]
    linarith
  linarith

/-- Bound the error from repeated primes by counting multiples of prime squares. -/
private theorem blk8_err_bound (N M : ℕ) (P₁ Q₁ α : ℝ)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hm : ∀ m n, g (m * n) = g m * g n) (θ : ℕ → ℂ) (Θ : ℝ)
    (hP₁ : 10 ≤ P₁) (hθ : ∀ x, ‖θ x‖ ≤ Θ) :
    ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁,
        ∑ m ∈ Finset.range (N + 2 * M + 1),
          (if x < m * p ∧ m * p ≤ x + 2 * M then
            (blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p) *
              ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ≤
      Θ * (8 * (M : ℝ) * ((N : ℝ) + 2 * M) / P₁) := by
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans (hθ 0)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = N + 2 * M + 1 := ⟨_, rfl⟩
  rw [← hR]
  have h1 : ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁,
        ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then
            (blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p) *
              ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ≤
      Θ * ∑ x ∈ Finset.range (N + 1), ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
        (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    refine mul_le_mul (hθ x) ?_ (norm_nonneg _) hΘ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    by_cases hwin : x < m * p ∧ m * p ≤ x + 2 * M
    · by_cases hd : p ∣ m
      · simp only [hwin, hd, and_self, ↓reduceIte, norm_mul,
          blk8_norm_ee, mul_one]
        have hc : ‖blk8_c g P₁ Q₁ m * g p‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hg p)).trans (norm_div_nat _ (hg m) _)
        have hh : ‖blk8_h g P₁ Q₁ (m * p)‖ ≤ 1 := norm_div_nat _ (hg (m * p)) _
        exact (norm_sub_le _ _).trans (by linarith)
      · have h0 : blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p = 0 :=
          sub_eq_zero.mpr (blk8_h_mul g hm hp m hd)
        have hrhs : ¬((x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m) := fun hcon => hd hcon.2
        refine le_of_eq ?_
        rw [ite_eq_right hrhs, ite_eq_left hwin, h0, zero_mul, norm_zero]
    · simp only [hwin, false_and, ↓reduceIte, norm_zero, le_refl]
  have hswap : (∑ x ∈ Finset.range (N + 1), ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
        (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0)) =
      ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R, ∑ x ∈ Finset.range (N + 1),
        (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0) := by
    calc _ = ∑ p ∈ blk8_primes P₁ Q₁, ∑ x ∈ Finset.range (N + 1), ∑ m ∈ Finset.range R,
            (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hinner : ∀ p ∈ blk8_primes P₁ Q₁,
      ∑ m ∈ Finset.range R, ∑ x ∈ Finset.range (N + 1),
        (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0) ≤
      4 * (M : ℝ) * ((N : ℝ) + 2 * M) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
    intro p hp
    have hpp : p.Prime := by unfold blk8_primes at hp; exact (Finset.mem_filter.mp hp).2
    have hppos : 0 < p := hpp.pos
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
    have hm_bound : ∀ m ∈ Finset.range R,
        ∑ x ∈ Finset.range (N + 1),
          (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0) ≤
        if p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M then 4 * (M : ℝ) else 0 := by
      intro m _
      by_cases hcond : p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M
      · rw [ite_eq_left hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : (Finset.range (N + 1)).filter
            (fun x => (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m) ⊆
            Finset.Icc (m * p - 2 * M) (m * p - 1) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          omega
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        have hc2 : (((Finset.range (N + 1)).filter
            (fun x => (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m)).card : ℝ) ≤ 2 * (M : ℝ) := by
          have : ((Finset.range (N + 1)).filter
              (fun x => (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m)).card ≤ 2 * M := by omega
          exact_mod_cast this
        linarith
      · simp only [hcond, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_)
        rw [Finset.mem_range] at hx
        rw [ite_eq_right_iff]
        rintro ⟨⟨hlt, hle⟩, hd⟩
        exfalso
        exact hcond ⟨hd, by omega, by omega⟩
    refine (Finset.sum_le_sum hm_bound).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range R).filter
        (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M)).card : ℝ) ≤
        ((N : ℝ) + 2 * M) / (p : ℝ) ^ 2 := by
      have hinj : Set.InjOn (fun m => m / p)
          (((Finset.range R).filter (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M) : Finset ℕ) :
            Set ℕ) := by
        intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_filter] at hu hv
        have hu' := Nat.div_mul_cancel hu.2.1
        have hv' := Nat.div_mul_cancel hv.2.1
        have huv' : u / p = v / p := huv
        rw [← hu', ← hv', huv']
      have hmaps : ((Finset.range R).filter
          (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M)).image (fun m => m / p) ⊆
          Finset.Icc 1 ((N + 2 * M) / (p * p)) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨m, hm, rfl⟩ := hk
        simp only [Finset.mem_filter] at hm
        rw [Finset.mem_Icc]
        have hmp : m / p * p = m := Nat.div_mul_cancel hm.2.1
        have hmpos : 0 < m := by
          by_contra hcon
          have hm0 : m = 0 := by omega
          have h1m := hm.2.2.1
          rw [hm0, zero_mul] at h1m
          omega
        have hpos : 1 ≤ m / p :=
          (Nat.one_le_div_iff hppos).mpr (Nat.le_of_dvd hmpos hm.2.1)
        refine ⟨hpos, (Nat.le_div_iff_mul_le (Nat.mul_pos hppos hppos)).mpr ?_⟩
        calc m / p * (p * p) = (m / p * p) * p := by ring
          _ = m * p := by rw [hmp]
          _ ≤ N + 2 * M := hm.2.2.2
      have hc1 := Finset.card_le_card hmaps
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc1
      have hc2 : ((N + 2 * M) / (p * p) + 1 - 1) * (p * p) ≤ N + 2 * M := by
        have hsub' : (N + 2 * M) / (p * p) + 1 - 1 = (N + 2 * M) / (p * p) :=
          Nat.add_sub_cancel _ 1
        rw [hsub']
        exact Nat.div_mul_le_self _ _
      have hc3 : (((Finset.range R).filter
          (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M)).card : ℝ) * (p : ℝ) ^ 2 ≤
          (N : ℝ) + 2 * M := by
        have hnat : ((Finset.range R).filter
            (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M)).card * (p * p) ≤ N + 2 * M :=
          (Nat.mul_le_mul_right (p * p) hc1).trans hc2
        have hreal : ((((Finset.range R).filter
            (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M)).card * (p * p) : ℕ) : ℝ) ≤
            ((N + 2 * M : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal
        linarith [show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring]
      rw [le_div_iff₀ (by positivity)]
      exact hc3
    have h4 : (((Finset.range R).filter
        (fun m => p ∣ m ∧ 1 ≤ m * p ∧ m * p ≤ N + 2 * M)).card : ℝ) * (4 * (M : ℝ)) ≤
        ((N : ℝ) + 2 * M) / (p : ℝ) ^ 2 * (4 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith [show ((N : ℝ) + 2 * M) / (p : ℝ) ^ 2 * (4 * (M : ℝ)) =
      4 * (M : ℝ) * ((N : ℝ) + 2 * M) * ((1 : ℝ) / (p : ℝ) ^ 2) by ring]
  have hsum : ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R, ∑ x ∈ Finset.range (N + 1),
      (if (x < m * p ∧ m * p ≤ x + 2 * M) ∧ p ∣ m then (2 : ℝ) else 0) ≤
      8 * (M : ℝ) * ((N : ℝ) + 2 * M) / P₁ := by
    calc _ ≤ ∑ p ∈ blk8_primes P₁ Q₁,
            4 * (M : ℝ) * ((N : ℝ) + 2 * M) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum hinner
      _ = 4 * (M : ℝ) * ((N : ℝ) + 2 * M) *
            ∑ p ∈ blk8_primes P₁ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * (M : ℝ) * ((N : ℝ) + 2 * M) * (2 / P₁) :=
          mul_le_mul_of_nonneg_left (blk8_primes_inv_sq P₁ Q₁ hP₁) (by positivity)
      _ = 8 * (M : ℝ) * ((N : ℝ) + 2 * M) / P₁ := by ring
  refine h1.trans ?_
  rw [hswap]
  exact mul_le_mul_of_nonneg_left hsum hΘ

/-- Dyadic partition of `blk8_primes P₁ Q₁` starting at `⌈P₁⌉₊`. -/
private theorem blk8_sum_dyadic (P₁ Q₁ : ℝ) (K : ℕ) (hP₁ : 10 ≤ P₁)
    (hK : ⌊Q₁⌋₊ < ⌈P₁⌉₊ * 2 ^ K) (f : ℕ → ℂ) :
    ∑ p ∈ blk8_primes P₁ Q₁, f p =
      ∑ k ∈ Finset.range K,
        ∑ p ∈ (blk8_primes P₁ Q₁).filter
          (fun p => ⌈P₁⌉₊ * 2 ^ k ≤ p ∧ p < ⌈P₁⌉₊ * 2 ^ (k + 1)), f p := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, a₀ = ⌈P₁⌉₊ := ⟨_, rfl⟩
  rw [← ha₀] at hK ⊢
  have ha0pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by rw [ha₀]; linarith [Nat.le_ceil P₁]
    exact_mod_cast this
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun k => (blk8_primes P₁ Q₁).filter (fun p => a₀ * 2 ^ k ≤ p ∧ p < a₀ * 2 ^ (k + 1))) := by
    intro k1 _ k2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : a₀ * 2 ^ (k1 + 1) ≤ a₀ * 2 ^ k2 := Nat.mul_le_mul_left a₀ hpow
      omega
    · have hpow : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : a₀ * 2 ^ (k2 + 1) ≤ a₀ * 2 ^ k1 := Nat.mul_le_mul_left a₀ hpow
      omega
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · intro hp
    have hmem : p ∈ Finset.Icc a₀ ⌊Q₁⌋₊ := by
      rw [ha₀]; unfold blk8_primes at hp; exact (Finset.mem_filter.mp hp).1
    rw [Finset.mem_Icc] at hmem
    have hdivpos : p / a₀ ≠ 0 := by
      have : 1 ≤ p / a₀ := (Nat.le_div_iff_mul_le ha0pos).mpr (by omega)
      omega
    refine ⟨Nat.log 2 (p / a₀), ?_, hp, ?_, ?_⟩
    · have hle : a₀ * 2 ^ Nat.log 2 (p / a₀) ≤ p :=
        (Nat.mul_le_mul_left a₀ (Nat.pow_log_le_self 2 hdivpos)).trans (Nat.mul_div_le p a₀)
      have hlt2 : 2 ^ Nat.log 2 (p / a₀) < 2 ^ K :=
        Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hle.trans hmem.2) hK)
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    · exact (Nat.mul_le_mul_left a₀ (Nat.pow_log_le_self 2 hdivpos)).trans (Nat.mul_div_le p a₀)
    · have hlt1 : p / a₀ < 2 ^ (Nat.log 2 (p / a₀) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p / a₀)
      have hmod : p % a₀ < a₀ := Nat.mod_lt p ha0pos
      have hdm : a₀ * (p / a₀) + p % a₀ = p := Nat.div_add_mod p a₀
      have hmul : a₀ * (p / a₀ + 1) ≤ a₀ * 2 ^ (Nat.log 2 (p / a₀) + 1) :=
        Nat.mul_le_mul_left a₀ hlt1
      have hexpand : a₀ * (p / a₀ + 1) = a₀ * (p / a₀) + a₀ := by ring
      omega
  · rintro ⟨_, _, hp, _, _⟩
    exact hp

/-- Parameterized minor-arc bound (abstracting `P₁`, `Q₁`, `W` to keep real-analysis goals light). -/
private theorem minor_core (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hm : ∀ m n, g (m * n) = g m * g n)
    (X H P₁ Q₁ W α : ℝ) (a : ℤ) (q : ℕ)
    (hH16 : 16 ≤ H) (hHX : H ≤ X) (hP₁10 : 10 ≤ P₁) (hP₁Q₁ : P₁ ≤ Q₁)
    (hQ₁H : Q₁ ≤ H / W ^ 3) (hW1 : 1 ≤ W) (hWP₁ : W ≤ P₁)
    (hWq : W < (q : ℝ)) (hqH : (q : ℝ) ≤ H / W)
    (hgcd : Int.gcd a q = 1) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    expL2 (filtered g P₁ Q₁) ⌊X⌋₊ ⌊H⌋₊ α ≤
      420 * Real.log H * H ^ 2 * X * Real.sqrt (Real.log H / W) + 48 * H ^ 2 * X / P₁ := by
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := by linarith
  have hQ₁0 : 0 ≤ Q₁ := by linarith
  have hlogH1 : 1 ≤ Real.log H :=
    (Real.le_log_iff_exp_le hHpos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊H⌋₊ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = N + 2 * M + 1 := ⟨_, rfl⟩
  rw [← hN, ← hM]
  have hMle : (M : ℝ) ≤ H := by rw [hM]; exact Nat.floor_le hHpos.le
  have hNle : (N : ℝ) ≤ X := by rw [hN]; exact Nat.floor_le hXpos.le
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℂ, S = fun x =>
      ∑ n ∈ Finset.Ioc x (x + 2 * M),
        filtered g P₁ Q₁ n * ee ((n : ℝ) * α) := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℕ → ℂ, θ = fun x => (starRingEnd ℂ) (S x) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℂ, c = blk8_c g P₁ Q₁ := ⟨_, rfl⟩
  have hθbd : ∀ x, ‖θ x‖ ≤ 2 * (M : ℝ) := by
    intro x
    rw [hθdef, Complex.norm_conj, hS]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc x (x + 2 * M),
            ‖filtered g P₁ Q₁ n * ee ((n : ℝ) * α)‖
        ≤ ∑ _n ∈ Finset.Ioc x (x + 2 * M), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, blk8_norm_ee, mul_one, filtered]
          split
          · simp
          · exact hg n
      _ = ((Finset.Ioc x (x + 2 * M)).card : ℝ) := by simp
      _ = 2 * (M : ℝ) := by
          rw [Nat.card_Ioc, Nat.add_sub_cancel_left]; push_cast; ring
  have hcbd : ∀ m, ‖c m‖ ≤ 1 := by
    intro m
    rw [hcdef]
    exact norm_div_nat _ (hg m) _
  have hexp : expL2 (filtered g P₁ Q₁) N M α =
      ‖∑ x ∈ Finset.range (N + 1), θ x * S x‖ := by
    have hnn : 0 ≤ expL2 (filtered g P₁ Q₁) N M α := by
      unfold expL2; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcast : ((expL2 (filtered g P₁ Q₁) N M α : ℝ) : ℂ) =
        ∑ x ∈ Finset.range (N + 1), θ x * S x := by
      unfold expL2
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hθdef, hS]
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hS_split : ∀ x ∈ Finset.range (N + 1),
      S x = (∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)) +
        (∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then
            (blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p) *
              ee (((m * p : ℕ) : ℝ) * α) else 0)) := by
    intro x hx
    have hxN : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hstep1 : S x = ∑ p ∈ blk8_primes P₁ Q₁, ∑ n ∈ Finset.Ioc x (x + 2 * M),
        (if p ∣ n then blk8_h g P₁ Q₁ n * ee ((n : ℝ) * α) else 0) := by
      rw [hS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [blk8_ramare g P₁ Q₁ n]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [hstep1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := by
      unfold blk8_primes at hp
      exact (Finset.mem_filter.mp hp).2.one_le
    rw [blk8_window_mul N M x p hxN hp1
      (fun n => blk8_h g P₁ Q₁ n * ee ((n : ℝ) * α)), ← hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [hcdef]; ring
    · simp
  have htri : ‖∑ x ∈ Finset.range (N + 1), θ x * S x‖ ≤
      ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ +
      ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then
            (blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p) *
              ee (((m * p : ℕ) : ℝ) * α) else 0)‖ := by
    have heq : (∑ x ∈ Finset.range (N + 1), θ x * S x) =
        (∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)) +
        (∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then
            (blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p) *
              ee (((m * p : ℕ) : ℝ) * α) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hS_split x hx, mul_add]
    rw [heq]
    exact norm_add_le _ _
  have herr : ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
        (if x < m * p ∧ m * p ≤ x + 2 * M then
          (blk8_h g P₁ Q₁ (m * p) - blk8_c g P₁ Q₁ m * g p) *
            ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ≤
      48 * H ^ 2 * X / P₁ := by
    rw [hR]
    have h1 := blk8_err_bound N M P₁ Q₁ α g hg hm θ (2 * (M : ℝ)) hP₁10 hθbd
    refine h1.trans ?_
    have hP₁pos : 0 < P₁ := by linarith
    have h2 : (2 * (M : ℝ)) * (8 * (M : ℝ) * ((N : ℝ) + 2 * (M : ℝ))) ≤ 48 * H ^ 2 * X := by
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hsum : (N : ℝ) + 2 * (M : ℝ) ≤ 3 * X := by linarith
      calc (2 * (M : ℝ)) * (8 * (M : ℝ) * ((N : ℝ) + 2 * (M : ℝ)))
          = 16 * (M : ℝ) ^ 2 * ((N : ℝ) + 2 * (M : ℝ)) := by ring
        _ ≤ 16 * H ^ 2 * (3 * X) :=
            mul_le_mul (by nlinarith only [hMle, hM0]) hsum (by positivity) (by positivity)
        _ = 48 * H ^ 2 * X := by ring
    have h3 : (2 * (M : ℝ)) * (8 * (M : ℝ) * ((N : ℝ) + 2 * (M : ℝ)) / P₁) =
        (2 * (M : ℝ)) * (8 * (M : ℝ) * ((N : ℝ) + 2 * (M : ℝ))) / P₁ := by ring
    rw [h3]
    exact div_le_div_of_nonneg_right h2 hP₁pos.le
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊2 * Real.log H⌋₊ + 1 := ⟨_, rfl⟩
  have hKlt : ⌊Q₁⌋₊ < ⌈P₁⌉₊ * 2 ^ K := by
    have hKgt : 2 * Real.log H < (K : ℝ) := by
      rw [hKdef]; push_cast; exact Nat.lt_floor_add_one _
    have hloglt : Real.log H < Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow]
      nlinarith
    have hHlt : H < (2 : ℝ) ^ K := by
      have := Real.exp_lt_exp.mpr hloglt
      rw [Real.exp_log hHpos, Real.exp_log (by positivity)] at this
      exact this
    have hWleW3 : W ≤ W ^ 3 := by
      have := pow_le_pow_right₀ hW1 (show 1 ≤ 3 by norm_num)
      simpa only [pow_one] using this
    have hQ₁H' : Q₁ ≤ H := hQ₁H.trans (div_le_self hHpos.le (hW1.trans hWleW3))
    have hceil1 : (1 : ℝ) ≤ (⌈P₁⌉₊ : ℝ) := by linarith [Nat.le_ceil P₁]
    have hreal : (⌊Q₁⌋₊ : ℝ) < (⌈P₁⌉₊ : ℝ) * (2 : ℝ) ^ K := by
      calc (⌊Q₁⌋₊ : ℝ) ≤ Q₁ := Nat.floor_le hQ₁0
        _ ≤ H := hQ₁H'
        _ < (2 : ℝ) ^ K := hHlt
        _ ≤ (⌈P₁⌉₊ : ℝ) * (2 : ℝ) ^ K := le_mul_of_one_le_left (by positivity) hceil1
    have hreal' : (⌊Q₁⌋₊ : ℝ) < ((⌈P₁⌉₊ * 2 ^ K : ℕ) : ℝ) := by push_cast; exact hreal
    exact_mod_cast hreal'
  have hKle : (K : ℝ) ≤ 3 * Real.log H := by
    rw [hKdef]; push_cast
    have := Nat.floor_le (show 0 ≤ 2 * Real.log H by linarith)
    linarith
  have hmain : ‖∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
        (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ≤
      420 * Real.log H * H ^ 2 * X * Real.sqrt (Real.log H / W) := by
    have hdyad : (∑ x ∈ Finset.range (N + 1), θ x * ∑ p ∈ blk8_primes P₁ Q₁, ∑ m ∈ Finset.range R,
          (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)) =
        ∑ k ∈ Finset.range K, ∑ x ∈ Finset.range (N + 1), θ x *
          ∑ p ∈ (blk8_primes P₁ Q₁).filter
            (fun p => ⌈P₁⌉₊ * 2 ^ k ≤ p ∧ p < ⌈P₁⌉₊ * 2 ^ (k + 1)),
            ∑ m ∈ Finset.range R,
              (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0) := by
      calc _ = ∑ x ∈ Finset.range (N + 1), ∑ k ∈ Finset.range K, θ x *
              ∑ p ∈ (blk8_primes P₁ Q₁).filter
                (fun p => ⌈P₁⌉₊ * 2 ^ k ≤ p ∧ p < ⌈P₁⌉₊ * 2 ^ (k + 1)),
                ∑ m ∈ Finset.range R,
                  (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [blk8_sum_dyadic P₁ Q₁ K hP₁10 hKlt, Finset.mul_sum]
        _ = _ := Finset.sum_comm
    rw [hdyad]
    refine (norm_sum_le _ _).trans ?_
    have hblk : ∀ k ∈ Finset.range K,
        ‖∑ x ∈ Finset.range (N + 1), θ x *
          ∑ p ∈ (blk8_primes P₁ Q₁).filter
            (fun p => ⌈P₁⌉₊ * 2 ^ k ≤ p ∧ p < ⌈P₁⌉₊ * 2 ^ (k + 1)),
            ∑ m ∈ Finset.range R,
              (if x < m * p ∧ m * p ≤ x + 2 * M then c m * g p * ee (((m * p : ℕ) : ℝ) * α) else 0)‖ ≤
        140 * H ^ 2 * X * Real.sqrt (Real.log H / W) := by
      intro k _
      rw [hR, hN, hM]
      have hceil : P₁ ≤ (⌈P₁⌉₊ : ℝ) := Nat.le_ceil P₁
      have hP1 : 1 ≤ ⌈P₁⌉₊ * 2 ^ k := by
        have ha : 1 ≤ ⌈P₁⌉₊ := by
          have : (1 : ℝ) ≤ (⌈P₁⌉₊ : ℝ) := by linarith
          exact_mod_cast this
        have hb : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        exact Nat.mul_pos ha hb
      have hP₁P : P₁ ≤ ((⌈P₁⌉₊ * 2 ^ k : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      refine weighted_block X H P₁ Q₁ W α a q (⌈P₁⌉₊ * 2 ^ k)
        ((blk8_primes P₁ Q₁).filter (fun p => ⌈P₁⌉₊ * 2 ^ k ≤ p ∧ p < ⌈P₁⌉₊ * 2 ^ (k + 1)))
        θ c g hg hH16 hHX hlogH1 hW1 hWP₁ hP₁P hQ₁H hWq hqH hgcd hα hP1 ?_ ?_
        (by rw [← hM]; exact hθbd) hcbd
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨hp.2.1, ?_⟩
        have : 2 * (⌈P₁⌉₊ * 2 ^ k) = ⌈P₁⌉₊ * 2 ^ (k + 1) := by ring
        omega
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact ((blk8_mem_primes hQ₁0 p).mp hp.1).2.2
    calc _ ≤ ∑ _k ∈ Finset.range K, (140 * H ^ 2 * X * Real.sqrt (Real.log H / W)) :=
          Finset.sum_le_sum hblk
      _ = (K : ℝ) * (140 * H ^ 2 * X * Real.sqrt (Real.log H / W)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.log H) * (140 * H ^ 2 * X * Real.sqrt (Real.log H / W)) :=
          mul_le_mul_of_nonneg_right hKle (by positivity)
      _ = 420 * Real.log H * H ^ 2 * X * Real.sqrt (Real.log H / W) := by ring
  rw [hexp]
  linarith

end
end GranTwist.Minor

/-! A minor arc estimate for every completely multiplicative, one-bounded function.
The sieve here is applied in each window, using a band of primes ending at most
at the fiftieth root of the window parameter. -/

namespace GranTwist
noncomputable section
open Mr2016 Minor Real Finset

/-- Return the part omitted by a single prime band, uniformly in the frequency. -/
theorem expL2_remove :
    ∃ C : ℝ, 0 < C ∧ ∀ X H P Q α : ℝ, 16 ≤ H → H ≤ X → 10 ≤ P → P ≤ Q → Q ^ 40 ≤ H →
      ∀ g f : ℕ → ℂ, (∀ n, ‖g n - f n‖ ≤ roughInd P Q n) →
        expL2 g ⌊X⌋₊ ⌊H⌋₊ α ≤ 2 * expL2 f ⌊X⌋₊ ⌊H⌋₊ α +
          C * (Real.log P / Real.log Q)^2 * H^2 * X := by
  obtain ⟨C, hC, hs⟩ := sieve_interval
  refine ⟨16 * C^2, by positivity, ?_⟩
  intro X H P Q α hH hX hP hPQ hQ g f hsub
  have hpos : 0 < H := by linarith
  have hxpos : 0 < X := by linarith
  have hr : 0 ≤ Real.log P / Real.log Q :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  let B := C * (2 * H) * (Real.log P / Real.log Q)
  have hlen : H ≤ ((2 * ⌊H⌋₊ : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one H]
  have hlen' : ((2 * ⌊H⌋₊ : ℕ) : ℝ) ≤ 2 * H := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hpos.le) (by norm_num)
  have herr (x : ℕ) : ‖∑ n ∈ Ioc x (x + 2 * ⌊H⌋₊),
      (g n - f n) * ee ((n : ℝ) * α)‖ ≤ B := by
    have hs' := hs P Q x ((2 * ⌊H⌋₊ : ℕ) : ℝ) hP hPQ (hQ.trans hlen) (by positivity)
    rw [Nat.floor_natCast, ← Nat.cast_add, Nat.floor_natCast] at hs'
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := roughInd P Q) ?_).trans
      (hs'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen' hC.le) hr)))
    intro n _
    rw [norm_mul, blk8_norm_ee, mul_one]
    exact hsub n
  unfold expL2
  calc
    _ ≤ ∑ x ∈ range (⌊X⌋₊ + 1), (2 * ‖∑ n ∈ Ioc x (x + 2 * ⌊H⌋₊),
          f n * ee ((n : ℝ) * α)‖^2 + 2 * B^2) := by
      refine sum_le_sum fun x _ => ?_
      have he := herr x
      simp_rw [sub_mul, sum_sub_distrib] at he
      have hl := (norm_le_norm_sub_add _ _).trans
        (add_le_add_left he ‖∑ n ∈ Ioc x (x + 2 * ⌊H⌋₊), f n * ee ((n : ℝ) * α)‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by
        nlinarith [sq_nonneg (B - ‖∑ n ∈ Ioc x (x + 2 * ⌊H⌋₊), f n * ee ((n : ℝ) * α)‖)])
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      have hx : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * X := by
        push_cast
        linarith [Nat.floor_le hxpos.le]
      exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2 * B^2)).trans
        (by unfold B; exact le_of_eq (by ring))

private theorem majorant_filtered (X H : ℝ) (hH16 : 16 ≤ H) (hHleX : H ≤ X)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hm : ∀ m n, g (m * n) = g m * g n)
    (α : ℝ) (a : ℤ) (q : ℕ) (hWq : wPar H < (q : ℝ)) (hqH : (q : ℝ) ≤ H / wPar H)
    (hgcd : Int.gcd a q = 1) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2)
    (hP : 10 ≤ s2P H) (hQ : s2P H ≤ s2Q H (H^2))
    (hs : s2Q H (H^2) ≤ H / wPar H ^ 3) (hw : 1 ≤ wPar H) (hwP : wPar H ≤ s2P H) :
    expL2 (filtered g (s2P H) (s2Q H (H^2))) ⌊X⌋₊ ⌊H⌋₊ α ≤
      468 * Real.log H ^ (-3 : ℝ) * H ^ 2 * X := by
  have hXpos : 0 < X := by linarith
  have hlogH1 : 1 ≤ Real.log H :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogHpos : 0 < Real.log H := by linarith
  have hcore : expL2 (filtered g (s2P H) (s2Q H (H^2))) ⌊X⌋₊ ⌊H⌋₊ α ≤
      420 * Real.log H * H ^ 2 * X * Real.sqrt (Real.log H / wPar H) +
        48 * H ^ 2 * X / s2P H :=
    minor_core g hg hm X H (s2P H) (s2Q H (H^2)) (wPar H) α a q
      hH16 hHleX hP hQ hs hw hwP
      hWq hqH hgcd hα
  have hsqrt : Real.sqrt (Real.log H / wPar H) ≤ 1 / Real.log H ^ 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    unfold wPar
    have hpow : Real.log H ^ 8 ≤ Real.log H ^ 19 :=
      pow_le_pow_right₀ hlogH1 (by norm_num)
    have hdiv : Real.log H / Real.log H ^ 20 = 1 / Real.log H ^ 19 := by
      field_simp [hlogHpos.ne']
    rw [hdiv, div_pow, one_pow, show (Real.log H ^ 4) ^ 2 = Real.log H ^ 8 by ring]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hs2P : Real.log H ^ 3 ≤ s2P H := by
    unfold s2P
    exact pow_le_pow_right₀ hlogH1 (by norm_num)
  have hinvP : 1 / s2P H ≤ 1 / Real.log H ^ 3 :=
    one_div_le_one_div_of_le (by positivity) hs2P
  have hrpow : (1 : ℝ) / Real.log H ^ 3 = Real.log H ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hlogHpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  have hterm1 : 420 * Real.log H * H ^ 2 * X * Real.sqrt (Real.log H / wPar H) ≤
      420 * Real.log H ^ (-3 : ℝ) * H ^ 2 * X := by
    calc _ ≤ 420 * Real.log H * H ^ 2 * X * (1 / Real.log H ^ 4) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 420 * (1 / Real.log H ^ 3) * H ^ 2 * X := by field_simp [hlogHpos.ne']
      _ = 420 * Real.log H ^ (-3 : ℝ) * H ^ 2 * X := by rw [hrpow]
  have hterm2 : 48 * H ^ 2 * X / s2P H ≤ 48 * Real.log H ^ (-3 : ℝ) * H ^ 2 * X := by
    calc 48 * H ^ 2 * X / s2P H = (48 * H ^ 2 * X) * (1 / s2P H) := by ring
      _ ≤ (48 * H ^ 2 * X) * (1 / Real.log H ^ 3) :=
          mul_le_mul_of_nonneg_left hinvP (by positivity)
      _ = 48 * Real.log H ^ (-3 : ℝ) * H ^ 2 * X := by rw [hrpow]; ring
  linarith only [hcore, hterm1, hterm2]

private theorem dlt_bound (H : ℝ) (hH : 1 ≤ Real.log H) :
    dlt H ≤ 4 * Real.log H ^ (-3 / 4 : ℝ) := by
  have hl : 0 < Real.log H := by linarith
  rw [dlt, div_le_iff₀ hl, mul_assoc, ← Real.rpow_add_one hl.ne']
  rw [show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]
  linarith [Real.log_le_rpow_div hl.le (show (0 : ℝ) < 1 / 4 by norm_num)]

/-- Minor arcs. The auxiliary upper scale H² keeps the prime band below H^(1/50). -/
theorem minor_arcs :
    ∃ C H₁ : ℝ, 0 < C ∧ 16 ≤ H₁ ∧ ∀ X H : ℝ, H₁ ≤ H → H ≤ X →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → (∀ m n, g (m * n) = g m * g n) →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ), wPar H < (q : ℝ) → (q : ℝ) ≤ H / wPar H →
        Int.gcd a q = 1 → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
        expL2 g ⌊X⌋₊ ⌊H⌋₊ α ≤ C * Real.log H ^ (-3 / 4 : ℝ) * H ^ 2 * X := by
  obtain ⟨H₁, C, h16, hC, hpar⟩ := s2_params 10
  obtain ⟨D, hD, hr⟩ := expL2_remove
  refine ⟨936 + D * (4 * C)^2, H₁, by positivity, h16, ?_⟩
  intro X H hH hX g hg hm α a q hWq hqH hgcd hα
  have hH16 := h16.trans hH
  have hpos : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have hl : 1 ≤ Real.log H :=
    (Real.le_log_iff_exp_le hpos).mpr (by linarith [Real.exp_one_lt_d9])
  have hXpos : 0 < X := by linarith
  have hpar' : H ≤ (H^2) ^ (51 / 100 : ℝ) := by
    rw [← Real.rpow_natCast_mul hpos.le]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 (show (1:ℝ) ≤ (2:ℕ) * (51 / 100:ℝ) by norm_num)
  obtain ⟨-, hp, hwP, hPQ, -, -, hs, hw, -, hd⟩ := hpar (H^2) H hH hpar'
  have hQ : 0 ≤ s2Q H (H^2) := by linarith
  have ht : s2Q H (H^2) ^ 40 ≤ H := by
    refine (pow_le_pow_left₀ hQ (min_le_right _ _) 40).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ H^2),
      ← Real.rpow_natCast_mul hpos.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1
      (show (2:ℕ) * (1 / 100 * (40:ℕ) : ℝ) ≤ 1 by norm_num)
  have hraw := hr X H (s2P H) (s2Q H (H^2)) α hH16 hX hp hPQ ht
    g (filtered g (s2P H) (s2Q H (H^2))) (norm_sub_filtered g hg _ _ hQ)
  have hmain := majorant_filtered X H hH16 hX g hg hm α a q hWq hqH hgcd hα hp hPQ hs hw hwP
  have hlog : 0 ≤ Real.log (s2P H) / Real.log (s2Q H (H^2)) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have hr2 : (Real.log (s2P H) / Real.log (s2Q H (H^2)))^2 ≤
      (4 * C)^2 * Real.log H ^ (-3 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ hlog (hd.trans
      (mul_le_mul_of_nonneg_left (dlt_bound H hl) hC.le)) 2).trans ?_
    rw [← mul_assoc, mul_comm C, mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log H)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (by positivity)
  have hlog' : Real.log H ^ (-3 : ℝ) ≤ Real.log H ^ (-3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine hraw.trans ?_
  calc
    _ ≤ 2 * (468 * Real.log H ^ (-3 / 4 : ℝ) * H ^ 2 * X) +
          D * ((4 * C)^2 * Real.log H ^ (-3 / 4 : ℝ)) * H^2 * X := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hmain.trans (by gcongr)) (by norm_num))
        (by gcongr)
    _ = _ := by ring

end
end GranTwist
