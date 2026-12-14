import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseFourier
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseGCS

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Weyl's Polynomial Exponential Sum Inequality & Bohr-Set / Rational Refinement Lemmas

Proves `Peluse 1909.00309` Lemmas 7.1, 7.2, and 7.3 (equivalently `Tao` Lemmas 1.1.14 & 1.1.16)
completely elementarily via finite sums, van der Corput's inequality, and Fejér kernels.
-/

/-! ## Section 1: Distance to Nearest Integer `distInt` -/

/-- Distance from a real number `x` to the nearest integer `‖x‖_{ℝ/ℤ}`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  by_cases hk : k = round x
  · subst hk; rfl
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
      exact_mod_cast this
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    unfold distInt
    linarith

lemma distInt_eq_zero_iff (x : ℝ) : distInt x = 0 ↔ ∃ k : ℤ, x = k := by
  unfold distInt
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h; exact ⟨round x, h⟩
  · rintro ⟨k, rfl⟩; simp

lemma distInt_int (k : ℤ) : distInt (k : ℝ) = 0 := by
  unfold distInt; simp

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  congr 1; ring

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc distInt (-x) ≤ |-x - (-(round x) : ℤ)| := distInt_le_abs_sub (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := abs_neg _
  · calc distInt x ≤ |x - (-(round (-x)) : ℤ)| := distInt_le_abs_sub x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := abs_neg _

lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc distInt (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
        distInt_le_abs_sub (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg]
  exact (distInt_add_le x (-y)).trans (by rw [distInt_neg])

lemma distInt_nat_mul_le (n : ℕ) (x : ℝ) : distInt ((n : ℝ) * x) ≤ (n : ℝ) * distInt x := by
  calc distInt ((n : ℝ) * x) ≤ |(n : ℝ) * x - (((n : ℤ) * round x : ℤ) : ℝ)| :=
        distInt_le_abs_sub _ ((n : ℤ) * round x)
    _ = |(n : ℝ) * (x - (round x : ℝ))| := by push_cast; ring_nf
    _ = (n : ℝ) * distInt x := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; rfl

lemma distInt_int_mul_le (k : ℤ) (x : ℝ) : distInt ((k : ℝ) * x) ≤ |(k : ℝ)| * distInt x := by
  calc distInt ((k : ℝ) * x) ≤ |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| :=
        distInt_le_abs_sub _ (k * round x)
    _ = |(k : ℝ) * (x - (round x : ℝ))| := by push_cast; ring_nf
    _ = |(k : ℝ)| * distInt x := by rw [abs_mul]; rfl

lemma norm_eC_sub_one_le (x : ℝ) : ‖eC x - 1‖ ≤ 2 * Real.pi * distInt x := by
  let t : ℝ := x - (round x : ℝ)
  have hx : eC x = eC t := by
    have : x = t + (round x : ℝ) := by dsimp only [t]; ring
    rw [this, eC_add_int]
  rw [hx]
  have hnorm_eq : ‖eC t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have hfac : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
      rw [mul_sub, ← eC_add, ← eC_add]
      have h1 : t / 2 + t / 2 = t := by ring
      have h2 : t / 2 + -(t / 2) = 0 := by ring
      rw [h1, h2, eC_zero]
    have hsin : eC (t / 2) - eC (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
      unfold eC
      have h1 : 2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : 2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [hfac, norm_mul, norm_eC, one_mul, hsin, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have hsin_le : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin_le
  have hdt : |t| = distInt x := rfl
  rw [hdt] at hsin_le
  linarith

lemma norm_sum_eC_Icc_le_inv_distInt (a b : ℤ) (hab : a ≤ b) (θ : ℝ) (hpos : 0 < distInt θ) :
    ‖∑ n ∈ Finset.Icc a b, eC (θ * (n : ℝ))‖ ≤ 1 / (2 * distInt θ) :=
  norm_sum_eC_Icc_le_inv_dist a b hab θ (round θ) hpos (distInt_le_half θ)

/-! ## Section 2: Rational Refinement (`Peluse Lemma 7.3`) & Bohr Lemma (`Peluse Lemma 7.2`) -/

/-- **Peluse Lemma 7.3**: refining a rational approximation `|α - a / b| ≤ γ` to grid spacing `γ / D`. -/
lemma rational_refine {α : ℝ} {a : ℤ} {b : ℕ} {γ D : ℝ}
    (hγ : 0 < γ) (hD : 1 ≤ D) (happrox : |α - (a : ℝ) / (b : ℝ)| ≤ γ) :
    ∃ (k : ℤ) (θ : ℝ), |(k : ℝ)| ≤ D ∧ |θ| ≤ 1 ∧
      α = (a : ℝ) / (b : ℝ) + (k : ℝ) * (γ / D) + θ * (γ / D) := by
  let δ : ℝ := γ / D
  have hδ : 0 < δ := div_pos hγ (by linarith)
  let r : ℝ := (α - (a : ℝ) / (b : ℝ)) / δ
  let k : ℤ := if 0 ≤ r then ⌊r⌋ else ⌈r⌉
  let θ : ℝ := r - (k : ℝ)
  have hr_abs : |r| ≤ D := by
    dsimp only [r, δ]
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    calc |α - (a : ℝ) / (b : ℝ)| ≤ γ := happrox
      _ = D * (γ / D) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < D)]
  have hθ : |θ| ≤ 1 := by
    dsimp only [θ, k]
    by_cases hr : 0 ≤ r
    · simp only [eq_true hr, ↓reduceIte]
      have h1 : 0 ≤ r - (⌊r⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le r)
      have h2 : r - (⌊r⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
      rw [abs_of_nonneg h1]; linarith
    · simp only [eq_false hr, ↓reduceIte]
      have h1 : r - (⌈r⌉ : ℝ) ≤ 0 := sub_nonpos.mpr (Int.le_ceil r)
      have h2 : -1 < r - (⌈r⌉ : ℝ) := by linarith [Int.ceil_lt_add_one r]
      rw [abs_of_nonpos h1]; linarith
  have hk_abs : |(k : ℝ)| ≤ D := by
    dsimp only [k]
    by_cases hr : 0 ≤ r
    · simp only [eq_true hr, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hr
      rw [abs_of_nonneg hnn]
      exact (Int.floor_le r).trans ((le_abs_self r).trans hr_abs)
    · simp only [eq_false hr, ↓reduceIte]
      have hle0 : r ≤ 0 := le_of_not_ge hr
      have hnp : (⌈r⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_nonpos.mpr hle0
      rw [abs_of_nonpos hnp]
      have h1 : -(⌈r⌉ : ℝ) ≤ -r := neg_le_neg (Int.le_ceil r)
      have h2 : -r = |r| := (abs_of_nonpos hle0).symm
      linarith
  refine ⟨k, θ, hk_abs, hθ, ?_⟩
  dsimp only [θ, r, δ]
  field_simp [ne_of_gt hδ]
  ring

/-- Step 1 of `bohr_large_proportion`: Fejér-kernel extraction of a coarse denominator `1 ≤ q ≤ 8 / γ + 1`
    with `distInt (q * β) ≤ 4 / (γ * (2 * N + 1))`. -/
private lemma bohr_coarse_denom {N : ℕ} {ε γ β : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hεγ : 128 * ε ≤ γ)
    (hN : 256 / (γ ^ 2) ≤ (N : ℝ))
    (hprop : γ * (2 * (N : ℝ) + 1) ≤
      (((Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => distInt ((n : ℝ) * β) ≤ ε)).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 8 / γ + 1 ∧
      distInt ((q : ℝ) * β) ≤ 4 / (γ * (2 * (N : ℝ) + 1)) := by
  let A : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => distInt ((n : ℝ) * β) ≤ ε)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  let K : ℕ := ⌈8 / γ⌉₊
  have hK_ge : 8 / γ ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 8 / γ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := (by rw [le_div_iff₀ hγ]; linarith : (1 : ℝ) ≤ 8 / γ).trans hK_ge
    exact_mod_cast this
  have hKε : 2 * Real.pi * (K : ℝ) * ε ≤ 1 / 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hK9 : (K : ℝ) ≤ 9 / γ := by
      have h1g : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ).mpr hγ1
      have h9 : 8 / γ + 1 / γ = 9 / γ := by ring
      linarith
    have h1 : (K : ℝ) * ε ≤ 9 / 128 := by
      have hmul := mul_le_mul_of_nonneg_right hK9 hε.le
      have h2 : 9 / γ * ε = 9 * (ε / γ) := by ring
      have h3 : ε / γ ≤ 1 / 128 := by rw [div_le_div_iff₀ hγ (by norm_num)]; linarith
      nlinarith
    have hassoc : 2 * Real.pi * (K : ℝ) * ε = (2 * Real.pi) * ((K : ℝ) * ε) := by ring
    have hprod : (2 * Real.pi) * ((K : ℝ) * ε) ≤ (2 * 3.15) * (9 / 128) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    linarith
  have hFej_lb : ∀ n ∈ A, (K : ℝ) / 4 ≤ (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 := by
    intro n hn
    have hdn : distInt ((n : ℝ) * β) ≤ ε := (Finset.mem_filter.mp hn).2
    have hdiff : ‖(∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))) - (K : ℂ)‖ ≤ (K : ℝ) / 2 := by
      have hKsum : (K : ℂ) = ∑ _k ∈ Finset.range K, (1 : ℂ) := by simp
      rw [hKsum, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range K, (eC ((k : ℝ) * ((n : ℝ) * β)) - 1)‖
          ≤ ∑ k ∈ Finset.range K, ‖eC ((k : ℝ) * ((n : ℝ) * β)) - 1‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range K, (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            refine (norm_eC_sub_one_le _).trans ?_
            have hdk := distInt_nat_mul_le k ((n : ℝ) * β)
            have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
            have h1 : distInt ((k : ℝ) * ((n : ℝ) * β)) ≤ (K : ℝ) * ε :=
              hdk.trans (mul_le_mul hk_le hdn (distInt_nonneg _) (Nat.cast_nonneg K))
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            linarith
        _ = (K : ℝ) / 2 := by simp; ring
    have hnorm_lb : (K : ℝ) / 2 ≤ ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ := by
      have htri := norm_sub_norm_le (K : ℂ) (∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β)))
      rw [Complex.norm_natCast, norm_sub_rev] at htri
      linarith
    have hsq : ((K : ℝ) / 2) ^ 2 ≤ ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_lb 2
    have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hK_pos.le)
    refine le_trans ?_ hmul
    field_simp [ne_of_gt hK_pos]
    ring_nf; rfl
  have hsum_lb : (K : ℝ) / 4 * (γ * (2 * (N : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 := by
    calc (K : ℝ) / 4 * (γ * (2 * (N : ℝ) + 1))
        ≤ (K : ℝ) / 4 * (A.card : ℝ) := mul_le_mul_of_nonneg_left hprop (by positivity)
      _ = ∑ _n ∈ A, ((K : ℝ) / 4) := by simp [mul_comm]
      _ ≤ ∑ n ∈ A, (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 :=
          Finset.sum_le_sum hFej_lb
      _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hsum_ub :
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 ≤
      (2 * (N : ℝ) + 1) +
        (K : ℝ)⁻¹ * ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
          ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ := by
    have hC :
        ((∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 : ℝ) : ℂ) =
        ((K : ℂ)⁻¹) * ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
      congr 1
      have hpt : ∀ n : ℤ,
          ((‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 : ℝ) : ℂ) =
          ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
            eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) := by
        intro n
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← Complex.star_def, star_eC, ← eC_add]
        congr 1; push_cast; ring
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
    have hre :
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (K : ℝ)⁻¹ * ‖∑ k ∈ Finset.range K, eC ((k : ℝ) * ((n : ℝ) * β))‖ ^ 2 =
        (K : ℝ)⁻¹ * (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv] at hC
      have h2 := congrArg Complex.re hC
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
      exact h2
    rw [hre]
    have hsplit :
        ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) =
        ((K : ℂ) * (2 * (N : ℂ) + 1)) +
        ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) := by
      have hcardI : ((Finset.Icc (-(N : ℤ)) N).card : ℂ) = 2 * (N : ℂ) + 1 := by
        have : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
        rw [this]; push_cast; ring
      have hdiag : ∀ k₁ ∈ Finset.range K,
          ∑ k₂ ∈ Finset.range K,
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) =
          (2 * (N : ℂ) + 1) +
          ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) := by
        intro k₁ hk₁
        rw [← Finset.add_sum_erase _ _ hk₁]
        congr 1
        · have hterm1 : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
              eC (((((k₁ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ)) = 1 := fun n _ => by
            simp [eC_zero]
          rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul, mul_one, hcardI]
        · congr 1; ext k₂; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hsplit, Complex.add_re]
    have hdiag_re : ((K : ℂ) * (2 * (N : ℂ) + 1)).re = (K : ℝ) * (2 * (N : ℝ) + 1) := by
      have : (K : ℂ) * (2 * (N : ℂ) + 1) = (((K : ℝ) * (2 * (N : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hdiag_re, mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hK_pos), one_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hK_pos.le))
    calc (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))).re
        ≤ ‖∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
            ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hoff_lb : (K : ℝ) * ((K : ℝ) * γ / 8 * (2 * (N : ℝ) + 1)) ≤
      ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
        ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ := by
    have hKγ : 8 ≤ (K : ℝ) * γ := (div_le_iff₀ hγ).mp hK_ge
    have h1 : (K : ℝ) * γ / 8 * (2 * (N : ℝ) + 1) ≤
        (K : ℝ)⁻¹ * ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
          ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ := by
      have hcomb := hsum_lb.trans hsum_ub
      have h2N : (0 : ℝ) < 2 * (N : ℝ) + 1 := by linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 hK_pos.le
    rw [← mul_assoc (K : ℝ) ((K : ℝ)⁻¹), mul_inv_cancel₀ (ne_of_gt hK_pos), one_mul] at hmul
    exact hmul
  have hex_pair : ∃ k₁ ∈ Finset.range K, ∃ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
      γ / 8 * (2 * (N : ℝ) + 1) ≤
        ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
        ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ <
        (K : ℝ) * ((K : ℝ) * γ / 8 * (2 * (N : ℝ) + 1)) := by
      have hterm : ∀ k₁ ∈ Finset.range K,
          ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
            ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ <
          (K : ℝ) * (γ / 8 * (2 * (N : ℝ) + 1)) := by
        intro k₁ hk₁
        have hsub : ((Finset.range K).filter (fun k₂ => k₂ ≠ k₁)).card ≤ K - 1 := by
          have : (Finset.range K).filter (fun k₂ => k₂ ≠ k₁) = (Finset.range K).erase k₁ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [this, Finset.card_erase_of_mem hk₁, Finset.card_range]
        have hle1 : ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁),
            ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, eC (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) * (n : ℝ))‖ ≤
            (((Finset.range K).filter (fun k₂ => k₂ ≠ k₁)).card : ℝ) * (γ / 8 * (2 * (N : ℝ) + 1)) := by
          calc ∑ k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁), _
              ≤ ∑ _k₂ ∈ (Finset.range K).filter (fun k₂ => k₂ ≠ k₁), (γ / 8 * (2 * (N : ℝ) + 1)) :=
                Finset.sum_le_sum fun k₂ hk₂ => (hall k₁ hk₁ k₂ hk₂).le
            _ = _ := by simp
        have hlt_card : (((Finset.range K).filter (fun k₂ => k₂ ≠ k₁)).card : ℝ) < (K : ℝ) := by
          have : ((Finset.range K).filter (fun k₂ => k₂ ≠ k₁)).card < K := by omega
          exact_mod_cast this
        exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_right hlt_card (by positivity))
      have hneK : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      calc ∑ k₁ ∈ Finset.range K, _
          < ∑ _k₁ ∈ Finset.range K, ((K : ℝ) * (γ / 8 * (2 * (N : ℝ) + 1))) :=
            Finset.sum_lt_sum_of_nonempty hneK hterm
        _ = (K : ℝ) * ((K : ℝ) * γ / 8 * (2 * (N : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  rcases hex_pair with ⟨k₁, hk₁, k₂, hk₂, hgeom_lb⟩
  rw [Finset.mem_range] at hk₁
  rw [Finset.mem_filter, Finset.mem_range] at hk₂
  let q : ℕ := ((k₁ : ℤ) - (k₂ : ℤ)).natAbs
  have hq1 : 1 ≤ q := by omega
  have hq_le : (q : ℝ) ≤ 8 / γ + 1 := by
    have : q ≤ K := by omega
    exact (by exact_mod_cast this : (q : ℝ) ≤ (K : ℝ)).trans hK_le
  refine ⟨q, hq1, hq_le, ?_⟩
  have hdist_eq : distInt ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) = distInt ((q : ℝ) * β) := by
    rcases le_or_gt (k₂ : ℤ) (k₁ : ℤ) with h | h
    · have hqeq : (q : ℤ) = (k₁ : ℤ) - (k₂ : ℤ) := by omega
      have : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast hqeq.symm
      rw [this]
    · have hqeq : (q : ℤ) = (k₂ : ℤ) - (k₁ : ℤ) := by omega
      have : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) = -(q : ℝ) := by
        have : (k₁ : ℤ) - (k₂ : ℤ) = -(q : ℤ) := by omega
        exact_mod_cast this
      rw [this, neg_mul, distInt_neg]
  by_cases hd0 : distInt ((q : ℝ) * β) = 0
  · rw [hd0]; positivity
  · have hdpos : 0 < distInt ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * β) := by
      rw [hdist_eq]; exact lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hd0)
    have hub := norm_sum_eC_Icc_le_inv_distInt (-(N : ℤ)) N (by omega) _ hdpos
    rw [hdist_eq] at hub
    have hcomb := hgeom_lb.trans hub
    have hpos2 : 0 < 2 * distInt ((q : ℝ) * β) := by rw [← hdist_eq]; linarith
    rw [le_div_iff₀ hpos2] at hcomb
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- **Peluse Lemma 7.2** (`Tao Lemma 1.1.14`):
    If `distInt (n * β) ≤ ε` for at least `γ * (2 N + 1)` integers `n ∈ [-N, N]`
    (with `0 < ε`, `128 * ε ≤ γ`, `γ ≤ 1`, `N ≥ 256 / γ²`), then there exists `1 ≤ q ≤ 8 / γ + 1`
    such that `distInt (q * β) ≤ 512 * ε / (γ ^ 2 * N)`. -/
lemma bohr_large_proportion {N : ℕ} {ε γ β : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hεγ : 128 * ε ≤ γ)
    (hN : 256 / (γ ^ 2) ≤ (N : ℝ))
    (hprop : γ * (2 * (N : ℝ) + 1) ≤
      (((Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => distInt ((n : ℝ) * β) ≤ ε)).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 8 / γ + 1 ∧
      distInt ((q : ℝ) * β) ≤ 512 * ε / (γ ^ 2 * (N : ℝ)) := by
  let A : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => distInt ((n : ℝ) * β) ≤ ε)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  obtain ⟨q, hq1, hq_le, hq_coarse⟩ := bohr_coarse_denom hε hγ hγ1 hεγ hN hprop
  let L₀ : ℕ := ⌊γ * (N : ℝ) / 16⌋₊
  have hL0_ge : γ * (N : ℝ) / 32 ≤ (L₀ : ℝ) := by
    have h1 : 16 / γ ≤ γ * (N : ℝ) / 16 := by
      have := mul_le_mul_of_nonneg_left hN (sq_nonneg γ)
      have hsimp : γ ^ 2 * (256 / γ ^ 2) = 256 := by field_simp [ne_of_gt hγ]
      rw [hsimp] at this
      have h16 : (16 : ℝ) ≤ γ ^ 2 * (N : ℝ) / 16 := by linarith
      rw [div_le_iff₀ hγ]
      have : γ * (γ * (N : ℝ) / 16) = γ ^ 2 * (N : ℝ) / 16 := by ring
      linarith
    have h2 : (1 : ℝ) ≤ γ * (N : ℝ) / 32 := by
      have : (16 : ℝ) ≤ 16 / γ := (le_div_iff₀ hγ).mpr (by linarith)
      linarith
    have hfl := Nat.sub_one_lt_floor (γ * (N : ℝ) / 16)
    linarith
  have hL0_le : (L₀ : ℝ) ≤ γ * (N : ℝ) / 16 := Nat.floor_le (by positivity)
  have hL0_pos : 1 ≤ L₀ := by
    have : (1 : ℝ) ≤ (L₀ : ℝ) := by
      have h1 : 256 ≤ (N : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hN
      have h2 : (N : ℝ) * γ ^ 2 ≤ (N : ℝ) * γ :=
        mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hγ.le hγ1) hNpos.le
      have h3 : 8 ≤ γ * (N : ℝ) / 32 := by linarith
      linarith
    exact_mod_cast this
  have hq9 : (q : ℝ) ≤ 9 / γ := by
    have h1g : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ).mpr hγ1
    have h9 : 8 / γ + 1 / γ = 9 / γ := by ring
    linarith
  have hqL0_916 : (q : ℝ) * (L₀ : ℝ) ≤ 9 / 16 * (N : ℝ) := by
    calc (q : ℝ) * (L₀ : ℝ) ≤ (9 / γ) * (γ * (N : ℝ) / 16) :=
          mul_le_mul hq9 hL0_le (Nat.cast_nonneg _) (by positivity)
      _ = 9 / 16 * (N : ℝ) := by field_simp [ne_of_gt hγ]
  have hqL0_lt : q * L₀ ≤ N := by
    exact_mod_cast (hqL0_916.trans (by linarith) : (q * L₀ : ℝ) ≤ (N : ℝ))
  let W : ℕ := N / (q * L₀) + 1
  let key : ℤ → ℕ × ℤ := fun n => (((n % (q : ℤ)).toNat), (n / (q : ℤ)) / (L₀ : ℤ))
  let Keys : Finset (ℕ × ℤ) := Finset.range q ×ˢ Finset.Icc (-(W : ℤ)) (W : ℤ)
  have hmaps : ∀ n ∈ A, key n ∈ Keys := by
    intro n hn
    have hnI : -(N : ℤ) ≤ n ∧ n ≤ N := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    dsimp only [key, Keys]
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    have hq0 : (0 : ℤ) < (q : ℤ) := by omega
    have hL0z : (0 : ℤ) < (L₀ : ℤ) := by omega
    have hmod_nn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (ne_of_gt hq0)
    have hmod_lt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hq0
    have hto : ((n % (q : ℤ)).toNat : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv_eq : (n / (q : ℤ)) / (L₀ : ℤ) = n / ((q * L₀ : ℕ) : ℤ) := by
      push_cast; exact Int.ediv_ediv_of_nonneg hq0.le
    have hW_pos : (0 : ℤ) < ((q * L₀ : ℕ) : ℤ) := by positivity
    have hW_mul : (N : ℤ) < ((W : ℤ)) * ((q * L₀ : ℕ) : ℤ) := by
      dsimp only [W]
      have := Nat.lt_mul_div_succ N (show 0 < q * L₀ by positivity)
      have : (N : ℤ) < ((q * L₀ : ℕ) : ℤ) * ((N / (q * L₀) + 1 : ℕ) : ℤ) := by exact_mod_cast this
      linarith
    refine ⟨by omega, ?_, ?_⟩
    · rw [hdiv_eq]
      have h1 : -((W : ℤ) * ((q * L₀ : ℕ) : ℤ)) ≤ n := by linarith
      exact (Int.le_ediv_iff_mul_le hW_pos).mpr (by linarith)
    · rw [hdiv_eq]
      have hlt : n / ((q * L₀ : ℕ) : ℤ) < (W : ℤ) := (Int.ediv_lt_iff_lt_mul hW_pos).mpr (by linarith)
      omega
  have hKeys_card : (Keys.card : ℝ) * (γ * (L₀ : ℝ) / 4) < (A.card : ℝ) := by
    have hKcard : (Keys.card : ℝ) = (q : ℝ) * (2 * (W : ℝ) + 1) := by
      simp only [Keys, Finset.card_product, Finset.card_range, Int.card_Icc]
      have : (W : ℤ) + 1 - -(W : ℤ) = ((2 * W + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
      push_cast; ring
    have hW_le : (W : ℝ) ≤ (N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) + 1 := by
      dsimp only [W]
      push_cast
      have hfl : ((N / (q * L₀) : ℕ) : ℝ) ≤ (N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N (q * L₀)
      linarith
    have hprod_lt : (Keys.card : ℝ) * (L₀ : ℝ) < 4 * (2 * (N : ℝ) + 1) := by
      rw [hKcard]
      have h1 : (q : ℝ) * (2 * (W : ℝ) + 1) * (L₀ : ℝ) ≤
          (q : ℝ) * (2 * ((N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) + 1) + 1) * (L₀ : ℝ) := by
        have hpos : 0 ≤ (q : ℝ) * (L₀ : ℝ) := by positivity
        have h2W : 2 * (W : ℝ) + 1 ≤ 2 * ((N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) + 1) + 1 := by linarith
        calc (q : ℝ) * (2 * (W : ℝ) + 1) * (L₀ : ℝ)
            = ((q : ℝ) * (L₀ : ℝ)) * (2 * (W : ℝ) + 1) := by ring
          _ ≤ ((q : ℝ) * (L₀ : ℝ)) * (2 * ((N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) + 1) + 1) :=
              mul_le_mul_of_nonneg_left h2W hpos
          _ = (q : ℝ) * (2 * ((N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) + 1) + 1) * (L₀ : ℝ) := by ring
      have h2 : (q : ℝ) * (2 * ((N : ℝ) / ((q : ℝ) * (L₀ : ℝ)) + 1) + 1) * (L₀ : ℝ) =
          2 * (N : ℝ) + 3 * ((q : ℝ) * (L₀ : ℝ)) := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (q : ℝ) * (L₀ : ℝ))]
        ring
      linarith [hqL0_916, hNpos]
    have hmul := mul_lt_mul_of_pos_right hprod_lt (by positivity : 0 < γ / 4)
    have hlhs_eq : (Keys.card : ℝ) * (L₀ : ℝ) * (γ / 4) = (Keys.card : ℝ) * (γ * (L₀ : ℝ) / 4) := by ring
    have hrhs_eq : 4 * (2 * (N : ℝ) + 1) * (γ / 4) = γ * (2 * (N : ℝ) + 1) := by ring
    rw [hlhs_eq, hrhs_eq] at hmul
    exact lt_of_lt_of_le hmul hprop
  have hex_fib : ∃ k ∈ Keys, γ * (L₀ : ℝ) / 4 < ((A.filter (fun n => key n = k)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hcard_sum : (A.card : ℝ) = ∑ k ∈ Keys, ((A.filter (fun n => key n = k)).card : ℝ) := by
      have hnat : A.card = ∑ k ∈ Keys, (A.filter (fun n => key n = k)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise hmaps)
      exact_mod_cast hnat
    have hle : (A.card : ℝ) ≤ (Keys.card : ℝ) * (γ * (L₀ : ℝ) / 4) := by
      rw [hcard_sum]
      calc ∑ k ∈ Keys, ((A.filter (fun n => key n = k)).card : ℝ)
          ≤ ∑ _k ∈ Keys, (γ * (L₀ : ℝ) / 4) := Finset.sum_le_sum hall
        _ = (Keys.card : ℝ) * (γ * (L₀ : ℝ) / 4) := by simp
    linarith
  rcases hex_fib with ⟨⟨r, j⟩, _, hfib_gt⟩
  let F := A.filter (fun n => key n = (r, j))
  have hF_ge2 : 2 ≤ F.card := by
    have hgt1 : (1 : ℝ) < (F.card : ℝ) := by
      have h1 : 256 ≤ (N : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hN
      have hmul := mul_le_mul_of_nonneg_left hL0_ge hγ.le
      have hsq : γ * (γ * (N : ℝ) / 32) = (N : ℝ) * γ ^ 2 / 32 := by ring
      have h2 : 2 ≤ γ * (L₀ : ℝ) / 4 := by linarith
      linarith
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hgt1 : 1 < F.card)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let n₁ : ℤ := F.min' hFne
  let n₂ : ℤ := F.max' hFne
  have hn1 : n₁ ∈ F := Finset.min'_mem F hFne
  have hn2 : n₂ ∈ F := Finset.max'_mem F hFne
  have hdecomp : ∀ n ∈ F, ∃ t : ℕ, t < L₀ ∧ n = (r : ℤ) + (q : ℤ) * ((j * (L₀ : ℤ)) + (t : ℤ)) := by
    intro n hn
    have hkey : key n = (r, j) := (Finset.mem_filter.mp hn).2
    have hr_eq : (n % (q : ℤ)).toNat = r := congrArg Prod.fst hkey
    have hj_eq : (n / (q : ℤ)) / (L₀ : ℤ) = j := congrArg Prod.snd hkey
    have hq0 : (0 : ℤ) < (q : ℤ) := by omega
    have hL0z : (0 : ℤ) < (L₀ : ℤ) := by omega
    have hmod_nn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (ne_of_gt hq0)
    have hto_r : ((n % (q : ℤ)).toNat : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hrmod : n % (q : ℤ) = (r : ℤ) := by rw [← hr_eq]; exact hto_r.symm
    let t : ℕ := ((n / (q : ℤ)) % (L₀ : ℤ)).toNat
    have ht_nn : 0 ≤ (n / (q : ℤ)) % (L₀ : ℤ) := Int.emod_nonneg _ (ne_of_gt hL0z)
    have ht_lt : (n / (q : ℤ)) % (L₀ : ℤ) < (L₀ : ℤ) := Int.emod_lt_of_pos _ hL0z
    have ht_eq : (t : ℤ) = (n / (q : ℤ)) % (L₀ : ℤ) := Int.toNat_of_nonneg ht_nn
    refine ⟨t, by omega, ?_⟩
    have h1 : (q : ℤ) * (n / (q : ℤ)) + n % (q : ℤ) = n := Int.mul_ediv_add_emod n q
    have h2 : (L₀ : ℤ) * ((n / (q : ℤ)) / (L₀ : ℤ)) + (n / (q : ℤ)) % (L₀ : ℤ) = n / (q : ℤ) :=
      Int.mul_ediv_add_emod (n / (q : ℤ)) L₀
    rw [hj_eq, ← ht_eq] at h2
    rw [hrmod, ← h2] at h1
    linarith
  obtain ⟨t₁, ht1_lt, hn1_eq⟩ := hdecomp n₁ hn1
  obtain ⟨t₂, ht2_lt, hn2_eq⟩ := hdecomp n₂ hn2
  have ht_diff_ge : γ * (L₀ : ℝ) / 8 ≤ ((t₂ - t₁ : ℕ) : ℝ) := by
    have hle12 : t₁ ≤ t₂ := by
      have h12 : n₁ ≤ n₂ := Finset.min'_le F n₂ hn2
      rw [hn1_eq, hn2_eq] at h12
      have hqpos : (0 : ℤ) < (q : ℤ) := by omega
      have hmul : (q : ℤ) * (t₁ : ℤ) ≤ (q : ℤ) * (t₂ : ℤ) := by linarith
      exact_mod_cast (le_of_mul_le_mul_left hmul hqpos)
    have hF_card_le : F.card ≤ t₂ - t₁ + 1 := by
      have hinj : ∀ n ∈ F, ∃ t ∈ Finset.Icc t₁ t₂, n = (r : ℤ) + (q : ℤ) * (j * (L₀ : ℤ) + (t : ℤ)) := by
        intro n hn
        obtain ⟨t, _, hnt⟩ := hdecomp n hn
        have hlo : n₁ ≤ n := Finset.min'_le F n hn
        have hhi : n ≤ n₂ := Finset.le_max' F n hn
        rw [hn1_eq, hnt] at hlo
        rw [hnt, hn2_eq] at hhi
        have hqpos : (0 : ℤ) < (q : ℤ) := by omega
        have h1 : (q : ℤ) * (t₁ : ℤ) ≤ (q : ℤ) * (t : ℤ) := by linarith
        have h2 : (q : ℤ) * (t : ℤ) ≤ (q : ℤ) * (t₂ : ℤ) := by linarith
        refine ⟨t, Finset.mem_Icc.mpr ⟨by exact_mod_cast (le_of_mul_le_mul_left h1 hqpos),
          by exact_mod_cast (le_of_mul_le_mul_left h2 hqpos)⟩, hnt⟩
      have hsub : F ⊆ (Finset.Icc t₁ t₂).image (fun t : ℕ => (r : ℤ) + (q : ℤ) * (j * (L₀ : ℤ) + (t : ℤ))) := by
        intro n hn
        rcases hinj n hn with ⟨t, ht, rfl⟩
        exact Finset.mem_image_of_mem _ ht
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
    have hcard_r : (F.card : ℝ) ≤ ((t₂ - t₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hF_card_le
    have h1 : 256 ≤ (N : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hN
    have hmul := mul_le_mul_of_nonneg_left hL0_ge hγ.le
    have hsq : γ * (γ * (N : ℝ) / 32) = (N : ℝ) * γ ^ 2 / 32 := by ring
    have h2 : 1 ≤ γ * (L₀ : ℝ) / 8 := by linarith
    linarith
  let m : ℕ := t₂ - t₁
  have hm_lt : m < L₀ := by omega
  have hm_ge : γ ^ 2 * (N : ℝ) / 256 ≤ (m : ℝ) := by
    have : γ ^ 2 * (N : ℝ) / 256 = γ * (γ * (N : ℝ) / 32) / 8 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hL0_ge hγ.le
    linarith
  let β₁ : ℝ := (q : ℝ) * β - (round ((q : ℝ) * β) : ℝ)
  have hβ1_abs : |β₁| = distInt ((q : ℝ) * β) := rfl
  have hmβ1_small : |(m : ℝ) * β₁| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), hβ1_abs]
    have hcoarse2 : distInt ((q : ℝ) * β) ≤ 2 / (γ * (N : ℝ)) := by
      refine hq_coarse.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 2 * (γ * (2 * (N : ℝ) + 1)) - 4 * (γ * (N : ℝ)) = 2 * γ := by ring
      linarith
    calc (m : ℝ) * distInt ((q : ℝ) * β)
        ≤ (L₀ : ℝ) * (2 / (γ * (N : ℝ))) :=
          mul_le_mul (by exact_mod_cast hm_lt.le) hcoarse2 (distInt_nonneg _) (Nat.cast_nonneg L₀)
      _ ≤ (γ * (N : ℝ) / 16) * (2 / (γ * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hL0_le (by positivity)
      _ = 1 / 8 := by field_simp [ne_of_gt hγ, ne_of_gt hNpos]; ring
      _ ≤ 1 / 4 := by norm_num
  have hdist_mq : distInt ((m : ℝ) * ((q : ℝ) * β)) = |(m : ℝ) * β₁| := by
    have hrel : (m : ℝ) * ((q : ℝ) * β) = (m : ℝ) * β₁ + (((m : ℤ) * round ((q : ℝ) * β) : ℤ) : ℝ) := by
      dsimp only [β₁]; push_cast; ring
    rw [hrel, distInt_add_int]
    unfold distInt
    have hr0 : round ((m : ℝ) * β₁) = 0 := by
      rw [round_eq_zero_iff]
      rw [abs_le] at hmβ1_small
      constructor <;> linarith
    rw [hr0]; simp
  have hdist_mq_le : distInt ((m : ℝ) * ((q : ℝ) * β)) ≤ 2 * ε := by
    have hdiff_eq : (n₂ : ℝ) - (n₁ : ℝ) = (m : ℝ) * (q : ℝ) := by
      have h12 : t₁ ≤ t₂ := by
        have h12' : n₁ ≤ n₂ := Finset.min'_le F n₂ hn2
        rw [hn1_eq, hn2_eq] at h12'
        have hqpos : (0 : ℤ) < (q : ℤ) := by omega
        have hmul : (q : ℤ) * (t₁ : ℤ) ≤ (q : ℤ) * (t₂ : ℤ) := by linarith
        exact_mod_cast (le_of_mul_le_mul_left hmul hqpos)
      have hz : n₂ - n₁ = (q : ℤ) * (m : ℤ) := by
        rw [hn1_eq, hn2_eq]
        have hm_eq : (m : ℤ) = (t₂ : ℤ) - (t₁ : ℤ) := by omega
        rw [hm_eq]; ring
      have hr : (n₂ : ℝ) - (n₁ : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hz
      linarith
    have heq : (m : ℝ) * ((q : ℝ) * β) = (n₂ : ℝ) * β - (n₁ : ℝ) * β := by
      rw [← mul_assoc, ← hdiff_eq]; ring
    rw [heq]
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).2
    exact (distInt_sub_le _ _).trans (by linarith)
  refine ⟨q, hq1, hq_le, ?_⟩
  rw [← hβ1_abs]
  have hm_mul : (m : ℝ) * |β₁| ≤ 2 * ε := by
    rw [hdist_mq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hdist_mq_le
    exact hdist_mq_le
  rw [le_div_iff₀ (by positivity : 0 < γ ^ 2 * (N : ℝ))]
  have h1 : (γ ^ 2 * (N : ℝ) / 256) * |β₁| ≤ 2 * ε :=
    (mul_le_mul_of_nonneg_right hm_ge (abs_nonneg _)).trans hm_mul
  linarith

/-! ## Section 3: Weyl's Inequality (`Peluse Lemma 7.1` / `Tao Lemma 1.1.16`) -/

/-- Polynomial shift expansion:
    `∑ i ∈ range (m + 1), a i * (n₀ + q * z)^i = ∑ j ∈ range (m + 1), b j * z^j`
    where `b j = q^j * ∑ i ∈ Icc j m, a i * (Nat.choose i j) * n₀^(i - j)`. -/
lemma poly_shift_scale_expand (m : ℕ) (a : ℕ → ℝ) (n₀ q z : ℝ) :
    ∑ i ∈ Finset.range (m + 1), a i * (n₀ + q * z) ^ i =
      ∑ j ∈ Finset.range (m + 1),
        (q ^ j * ∑ i ∈ Finset.Icc j m, a i * (Nat.choose i j : ℝ) * n₀ ^ (i - j)) * z ^ j := by
  have hbin : ∀ i ∈ Finset.range (m + 1),
      a i * (n₀ + q * z) ^ i =
      ∑ j ∈ Finset.range (i + 1), (a i * (Nat.choose i j : ℝ) * n₀ ^ (i - j) * q ^ j) * z ^ j := by
    intro i _
    rw [add_comm n₀ (q * z), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  rw [Finset.sum_congr rfl hbin]
  -- Swap `i ∈ range (m + 1)` and `j ∈ range (i + 1)`
  have hswap :
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
        (a i * (Nat.choose i j : ℝ) * n₀ ^ (i - j) * q ^ j) * z ^ j =
      ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
        (a i * (Nat.choose i j : ℝ) * n₀ ^ (i - j) * q ^ j) * z ^ j := by
    have h1 : ∀ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (i + 1), (a i * (Nat.choose i j : ℝ) * n₀ ^ (i - j) * q ^ j) * z ^ j =
        ∑ j ∈ Finset.range (m + 1),
          if j ≤ i then (a i * (Nat.choose i j : ℝ) * n₀ ^ (i - j) * q ^ j) * z ^ j else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Difference of a degree `m + 1` polynomial `P(x + h) - P(x)` has degree `≤ m`
    with `x^m` coefficient `(m + 1) * h * a (m + 1)`! -/
lemma poly_diff_deg_m (m : ℕ) (a : ℕ → ℝ) (x₀ h : ℝ) :
    ∃ b : ℕ → ℝ,
      b m = ((m + 1 : ℕ) : ℝ) * h * a (m + 1) ∧
      ∀ u : ℝ,
        (∑ i ∈ Finset.range (m + 2), a i * (x₀ + u + h) ^ i) -
        (∑ i ∈ Finset.range (m + 2), a i * (x₀ + u) ^ i) =
        ∑ j ∈ Finset.range (m + 1), b j * u ^ j := by
  -- Use `poly_shift_scale_expand (m + 1) a (x₀ + h) 1 u` minus `poly_shift_scale_expand (m + 1) a x₀ 1 u`!
  let c₁ : ℕ → ℝ := fun j => ∑ i ∈ Finset.Icc j (m + 1), a i * (Nat.choose i j : ℝ) * (x₀ + h) ^ (i - j)
  let c₀ : ℕ → ℝ := fun j => ∑ i ∈ Finset.Icc j (m + 1), a i * (Nat.choose i j : ℝ) * x₀ ^ (i - j)
  refine ⟨fun j => c₁ j - c₀ j, ?_, ?_⟩
  · -- Compute `c₁ m - c₀ m`: `Icc m (m + 1) = {m, m + 1}`!
    have hI : Finset.Icc m (m + 1) = {m, m + 1} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hne : m ≠ m + 1 := by omega
    dsimp only [c₁, c₀]
    rw [hI, Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    have hsub : m + 1 - m = 1 := by omega
    have hch : Nat.choose (m + 1) m = m + 1 := by
      rw [← Nat.choose_symm (by omega : m ≤ m + 1), hsub, Nat.choose_one_right]
    rw [hsub, pow_one, hch]
    ring
  · intro u
    have h1 := poly_shift_scale_expand (m + 1) a (x₀ + h) 1 u
    have h0 := poly_shift_scale_expand (m + 1) a x₀ 1 u
    have heq1 : ∀ i : ℕ, (x₀ + u + h) ^ i = (x₀ + h + 1 * u) ^ i := fun i => by ring_nf
    have heq0 : ∀ i : ℕ, (x₀ + u) ^ i = (x₀ + 1 * u) ^ i := fun i => by ring_nf
    simp_rw [heq1, heq0]
    rw [h1, h0]
    simp only [one_pow, one_mul]
    rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1)]
    have htop : (∑ i ∈ Finset.Icc (m + 1) (m + 1), a i * (Nat.choose i (m + 1) : ℝ) * (x₀ + h) ^ (i - (m + 1))) =
        (∑ i ∈ Finset.Icc (m + 1) (m + 1), a i * (Nat.choose i (m + 1) : ℝ) * x₀ ^ (i - (m + 1))) := by
      simp
    rw [htop, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [c₁, c₀]; ring

end Conjectures.Goldbach.Ogp07.Peluse
