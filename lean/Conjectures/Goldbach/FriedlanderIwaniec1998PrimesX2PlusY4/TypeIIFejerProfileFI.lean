import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIISmoothComparisonFI

/-!
# Quarter-Circle Fejér Kernel, Smooth Angular Profile, and Sector Lattice Count (FI 1998 Stack A.4b-1)

Self-contained real-analytic infrastructure for the angular Fourier comparison in
`TypeIIAngularFI`:
1. `fejer4 K t`: `π/2`-periodic Fejér kernel in `e^{4 i k t}` (`|k| ≤ K`), proving
   nonnegativity, exact quarter-period integral `1`, off-origin tail `≤ 1 / ((K + 1) * t^2)`,
   uniform Lipschitz convolution approximation `|P_K(θ) - h(θ)| ≤ L η + 4 M / ((K + 1) η)`,
   and explicit trigonometric polynomial expansion `∑_{k=-K}^{K} fejerCoeff h K k * exp(4 i k θ)`.
2. `angProfile δ`: `π/2`-periodic piecewise-linear Lipschitz approximation to
   `g_δ(θ) = if δ ≤ sin θ then 1 / (2 √(sin θ)) else 0` on `(0, π/2)`, with:
   - `|angProfile δ t| ≤ δ^(-1/2)`, Lipschitz constant `≤ 4 * δ^(-3/2)`,
   - exact compact-interval FTC comparison to `3 * fiIntegral / π` (`≤ 12 √δ`),
   - pointwise difference from `g_δ` supported on `[arcsin δ, arcsin(2δ)] ∪ [π/2 - δ, π/2]`.
3. `card_gBoxAll_sector_le`: elementary rotated-coordinate projection bound showing that for any
   nonzero `w` and any angular interval `[α₁, α₂]` of width `W ∈ (0, π/4]`, at most
   `4 * W * D₁ + 8 * √D₁ + 4` elements `z ∈ gBoxAll D₀ D₁` satisfy `arg(w * z) ∈ [α₁, α₂]`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Quarter-Circle Fejér Kernel `fejer4` -/

/-- The `π/2`-periodic Fejér kernel of degree `K` in frequencies `4 k`. -/
noncomputable def fejer4 (K : ℕ) (t : ℝ) : ℝ :=
  (1 / ((K + 1 : ℕ) : ℝ)) *
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ((K + 1 - k.natAbs : ℕ) : ℝ) * Real.cos (4 * (k : ℝ) * t)

/-- Complex Fourier coefficient of the Fejér convolution of `h` at frequency `4 k`. -/
noncomputable def fejerCoeff (h : ℝ → ℝ) (K : ℕ) (k : ℤ) : ℂ :=
  ((((K + 1 - k.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
    (((2 / Real.pi : ℝ) : ℂ) *
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ))))

private lemma integral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have hfun : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by
        funext x; simp [Finset.sum_apply]
      rw [hfun]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma fejer4_continuous (K : ℕ) : Continuous (fejer4 K) := by
  unfold fejer4
  fun_prop

lemma fejer4_periodic (K : ℕ) (t : ℝ) : fejer4 K (t + Real.pi / 2) = fejer4 K t := by
  unfold fejer4
  refine congrArg (fun s => (1 / ((K + 1 : ℕ) : ℝ)) * s) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have harg : 4 * (k : ℝ) * (t + Real.pi / 2) = 4 * (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

lemma fejer4_even (K : ℕ) (t : ℝ) : fejer4 K (-t) = fejer4 K t := by
  unfold fejer4
  refine congrArg (fun s => (1 / ((K + 1 : ℕ) : ℝ)) * s) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have : 4 * (k : ℝ) * (-t) = -(4 * (k : ℝ) * t) := by ring
  rw [this, Real.cos_neg]

/-- Exact squared-norm identity: `fejer4 K t = (1 / (K + 1)) * ‖∑_{j=0}^K exp(4 i j t)‖^2`. -/
lemma fejer4_eq_norm_sq (K : ℕ) (t : ℝ) :
    fejer4 K t = (1 / ((K + 1 : ℕ) : ℝ)) *
      ‖∑ j ∈ Finset.range (K + 1), Complex.exp (4 * (j : ℂ) * Complex.I * (t : ℂ))‖ ^ 2 := by
  unfold fejer4
  congr 1
  set S : ℂ := ∑ j ∈ Finset.range (K + 1), Complex.exp (4 * (j : ℂ) * Complex.I * (t : ℂ))
  have hnorm_sq : (‖S‖ ^ 2 : ℝ) = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm_sq]
  have hconj : starRingEnd ℂ S =
      ∑ b ∈ Finset.range (K + 1), Complex.exp (-(4 * (b : ℂ) * Complex.I * (t : ℂ))) := by
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have hprod : S * starRingEnd ℂ S =
      ∑ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
        Complex.exp (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    rw [hconj, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hprod, Complex.re_sum]
  have hre_term : ∀ p : ℕ × ℕ,
      (Complex.exp (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))).re =
      Real.cos (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
    intro p
    have h1 : 4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ) =
        ((4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero]
  simp_rw [hre_term]
  -- Group pairs `(a, b) ∈ range (K + 1) × range (K + 1)` by fiber `k = (a : ℤ) - (b : ℤ) ∈ Icc (-K) K`
  have hfib :
      (∑ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
          Real.cos (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t)) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
          Real.cos (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have ha := Finset.mem_range.mp h1
    have hb := Finset.mem_range.mp h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hfib]
  symm
  refine Finset.sum_congr rfl fun k hk => ?_
  have hcongr :
      (∑ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
        Real.cos (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t)) =
      (((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℝ) * Real.cos (4 * (k : ℝ) * t) := by
    have h1 : ∀ p ∈ ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
        Real.cos (4 * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) = Real.cos (4 * (k : ℝ) * t) := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hcongr]
  congr 1
  have hcard :
      (((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = K + 1 - k.natAbs := by
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
    by_cases hk0 : 0 ≤ k
    · -- `k = (m : ℤ)` with `m = k.natAbs ≤ K`, bijection `b ↦ (b + m, b)` from `range (K + 1 - m)`
      have hbij :
          (((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
              (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = (Finset.range (K + 1 - k.natAbs)).card := by
        symm
        refine Finset.card_bij (fun b _ => (b + k.natAbs, b)) ?_ ?_ ?_
        · intro b hb
          have hb_lt := Finset.mem_range.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro b₁ _ b₂ _ heq; exact congrArg Prod.snd heq
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_prod, hdiff⟩
          rcases Finset.mem_product.mp hp_prod with ⟨h1, h2⟩
          have ha := Finset.mem_range.mp h1
          have hb := Finset.mem_range.mp h2
          exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
      rw [hbij, Finset.card_range]
    · -- `k < 0`, bijection `a ↦ (a, a + k.natAbs)` from `range (K + 1 - k.natAbs)`
      have hbij :
          (((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
              (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = (Finset.range (K + 1 - k.natAbs)).card := by
        symm
        refine Finset.card_bij (fun a _ => (a, a + k.natAbs)) ?_ ?_ ?_
        · intro a ha
          have ha_lt := Finset.mem_range.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro a₁ _ a₂ _ heq; exact congrArg Prod.fst heq
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_prod, hdiff⟩
          rcases Finset.mem_product.mp hp_prod with ⟨h1, h2⟩
          have ha := Finset.mem_range.mp h1
          have hb := Finset.mem_range.mp h2
          exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
      rw [hbij, Finset.card_range]
  exact_mod_cast hcard

lemma fejer4_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejer4 K t := by
  rw [fejer4_eq_norm_sq]; positivity

lemma fejer4_integral_quarter (K : ℕ) :
    (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), fejer4 K t = 1 := by
  unfold fejer4
  rw [intervalIntegral.integral_const_mul, integral_finset_sum']
  · have hterm : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∫ t in (0 : ℝ)..(Real.pi / 2), ((K + 1 - k.natAbs : ℕ) : ℝ) * Real.cos (4 * (k : ℝ) * t) =
        if k = 0 then ((K + 1 : ℕ) : ℝ) * (Real.pi / 2) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hk0
      · subst hk0; simp
      · have hc_ne : (4 * (k : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk0)
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt (fun t => Real.sin (4 * (k : ℝ) * t) / (4 * (k : ℝ)))
              (Real.cos (4 * (k : ℝ) * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t => 4 * (k : ℝ) * t) (4 * (k : ℝ)) x := by
            simpa using (hasDerivAt_id x).const_mul (4 * (k : ℝ))
          have h2 := h1.sin.div_const (4 * (k : ℝ))
          convert h2 using 1; field_simp [hc_ne]
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        rw [hint]
        have hsin_top : Real.sin (4 * (k : ℝ) * (Real.pi / 2)) = 0 := by
          have : 4 * (k : ℝ) * (Real.pi / 2) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
          rw [this, Real.sin_int_mul_pi]
        rw [hsin_top]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [if_pos h0mem]
    have hK_ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hK_ne, hpi_ne]
  · intro k _
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

lemma fejer4_le_inv_sq {K : ℕ} {t : ℝ} (ht_pos : 0 < |t|) (ht_le : |t| ≤ Real.pi / 4) :
    fejer4 K t ≤ 1 / (((K + 1 : ℕ) : ℝ) * t ^ 2) := by
  rw [fejer4_eq_norm_sq]
  set ζ : ℂ := Complex.exp (4 * Complex.I * (t : ℂ))
  have hgeom_sum :
      ∑ j ∈ Finset.range (K + 1), Complex.exp (4 * (j : ℂ) * Complex.I * (t : ℂ)) =
      ∑ j ∈ Finset.range (K + 1), ζ ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hgeom_sum]
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have : 4 * Complex.I * (t : ℂ) = ((4 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  -- `‖ζ - 1‖ = 2 * |sin(2 t)|`
  have hζ_sub_norm : ‖ζ - 1‖ = 2 * |Real.sin (2 * t)| := by
    have h1 : ζ - 1 = Complex.exp (2 * Complex.I * (t : ℂ)) *
        (Complex.exp (2 * Complex.I * (t : ℂ)) - Complex.exp (-(2 * Complex.I * (t : ℂ)))) := by
      dsimp only [ζ]; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : 2 * Complex.I * (t : ℂ) + 2 * Complex.I * (t : ℂ) = 4 * Complex.I * (t : ℂ) := by ring
      have hb : 2 * Complex.I * (t : ℂ) + -(2 * Complex.I * (t : ℂ)) = 0 := by ring
      rw [ha, hb, Complex.exp_zero]
    rw [h1, norm_mul]
    have hunit : ‖Complex.exp (2 * Complex.I * (t : ℂ))‖ = 1 := by
      have : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hsin : Complex.exp (2 * Complex.I * (t : ℂ)) - Complex.exp (-(2 * Complex.I * (t : ℂ))) =
        2 * Complex.I * (Real.sin (2 * t) : ℂ) := by
      have ha : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : -(((2 * t : ℝ) : ℂ) * Complex.I) = ((-(2 * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hunit, one_mul, hsin, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one]
  -- Since `0 < |2 t| ≤ π / 2`, `|sin (2 t)| ≥ (2 / π) * |2 t| ≥ |t|`!
  have hsin_ge : |t| ≤ |Real.sin (2 * t)| := by
    have h2t_le : |2 * t| ≤ Real.pi / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hj := Real.mul_le_sin (abs_nonneg (2 * t)) h2t_le
    have hsin_abs : |Real.sin (2 * t)| = Real.sin |2 * t| := by
      rcases le_total 0 (2 * t) with h | h
      · have hle_pi : 2 * t ≤ Real.pi := by
          have := (abs_le.mp h2t_le).2; linarith [Real.pi_pos]
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle_pi)]
      · have hneg_le : -(2 * t) ≤ Real.pi := by
          have := (abs_le.mp h2t_le).1; linarith [Real.pi_pos]
        have hsin_np : Real.sin (2 * t) ≤ 0 := by
          have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg_le
          rw [Real.sin_neg] at h1; linarith
        rw [abs_of_nonpos h, abs_of_nonpos hsin_np, Real.sin_neg]
    rw [hsin_abs]
    have h4pi : (1 : ℝ) ≤ 4 / Real.pi := by
      rw [one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]
    have habs2 : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs2] at hj ⊢
    have : 2 / Real.pi * (2 * |t|) = (4 / Real.pi) * |t| := by ring
    nlinarith [abs_nonneg t]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have h0 : ‖ζ - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hζ_sub_norm] at h0; linarith
  have hgeom : (∑ j ∈ Finset.range (K + 1), ζ ^ j) * (ζ - 1) = ζ ^ (K + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul ζ (K + 1)
  have hnorm_sum : ‖∑ j ∈ Finset.range (K + 1), ζ ^ j‖ ≤ 1 / |t| := by
    have h1 : ‖∑ j ∈ Finset.range (K + 1), ζ ^ j‖ * ‖ζ - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      calc ‖ζ ^ (K + 1) - 1‖ ≤ ‖ζ ^ (K + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖ζ‖ ^ (K + 1) + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hζ_norm, one_pow]; norm_num
    rw [hζ_sub_norm] at h1
    rw [le_div_iff₀ ht_pos]
    nlinarith [norm_nonneg (∑ j ∈ Finset.range (K + 1), ζ ^ j)]
  have hsq : ‖∑ j ∈ Finset.range (K + 1), ζ ^ j‖ ^ 2 ≤ 1 / t ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    rw [div_pow, one_pow, sq_abs] at h1
    exact h1
  calc (1 / ((K + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.range (K + 1), ζ ^ j‖ ^ 2
      ≤ (1 / ((K + 1 : ℕ) : ℝ)) * (1 / t ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (((K + 1 : ℕ) : ℝ) * t ^ 2) := by ring

/-- Uniform Fejér convolution approximation for any `π/2`-periodic bounded Lipschitz function. -/
theorem fejer4_conv_approx {h : ℝ → ℝ} {L M : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hper : ∀ t, h (t + Real.pi / 2) = h t) (hbd : ∀ t, |h t| ≤ M)
    (hlip : ∀ t₁ t₂, |h t₁ - h t₂| ≤ L * |t₁ - t₂|)
    (K : ℕ) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ Real.pi / 4) (θ : ℝ) :
    |(2 / Real.pi) * (∫ u in (0 : ℝ)..(Real.pi / 2), h u * fejer4 K (θ - u)) - h θ| ≤
      L * η + 4 * M / (((K + 1 : ℕ) : ℝ) * η) := by
  have hcont_h : Continuous h := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip y x
    have h2 : L * |y - x| < (L + 1) * (ε / (L + 1)) := by
      have : L * |y - x| ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      have h3 : (L + 1) * |y - x| < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left hy (by linarith)
      linarith
    have h3 : (L + 1) * (ε / (L + 1)) = ε := by field_simp [(by linarith : L + 1 ≠ 0)]
    linarith
  -- Change of variables `t = θ - u`, then shift by periodicity from `[θ - π/2, θ]` to `[-π/4, π/4]`!
  have hper_prod : Function.Periodic (fun t => (h (θ - t) - h θ) * fejer4 K t) (Real.pi / 2) := by
    intro t; dsimp only
    have h1 : θ - (t + Real.pi / 2) + Real.pi / 2 = θ - t := by ring
    have h2 : h (θ - (t + Real.pi / 2)) = h (θ - t) := by rw [← hper (θ - (t + Real.pi / 2)), h1]
    rw [h2, fejer4_periodic]
  have hper_f : Function.Periodic (fejer4 K) (Real.pi / 2) := fejer4_periodic K
  have hshift_f : (2 / Real.pi) * ∫ t in (-Real.pi / 4)..(Real.pi / 4), fejer4 K t = 1 := by
    have h1 := hper_f.intervalIntegral_add_eq (-Real.pi / 4) 0
    have h2 : -Real.pi / 4 + Real.pi / 2 = Real.pi / 4 := by ring
    rw [h2, zero_add] at h1
    rw [h1, fejer4_integral_quarter]
  have hdiff_eq :
      (2 / Real.pi) * (∫ u in (0 : ℝ)..(Real.pi / 2), h u * fejer4 K (θ - u)) - h θ =
      (2 / Real.pi) * ∫ t in (-Real.pi / 4)..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t := by
    -- Substitute `u = θ - t` (`∫_0^{π/2} h u * fejer4 K (θ - u) du = ∫_{θ - π/2}^θ h (θ - t) * fejer4 K t dt`)
    have hsub : ∫ u in (0 : ℝ)..(Real.pi / 2), h u * fejer4 K (θ - u) =
        ∫ t in (θ - Real.pi / 2)..θ, h (θ - t) * fejer4 K t := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun x => h x * fejer4 K (θ - x)) θ
        (a := θ - Real.pi / 2) (b := θ)
      have ha : θ - (θ - Real.pi / 2) = Real.pi / 2 := by ring
      have hb : θ - θ = 0 := sub_self θ
      rw [ha, hb] at h1
      -- `∫ t in (θ - π/2)..θ, h (θ - t) * fejer4 K (θ - (θ - t)) = ∫ x in 0..(π/2), h x * fejer4 K (θ - x)`
      simpa [sub_sub_cancel] using h1.symm
    have hper_h : Function.Periodic (fun t => h (θ - t) * fejer4 K t) (Real.pi / 2) := by
      intro t; dsimp only
      have h1 : θ - (t + Real.pi / 2) + Real.pi / 2 = θ - t := by ring
      have h2 : h (θ - (t + Real.pi / 2)) = h (θ - t) := by rw [← hper (θ - (t + Real.pi / 2)), h1]
      rw [h2, fejer4_periodic]
    have hshift_h : ∫ t in (θ - Real.pi / 2)..θ, h (θ - t) * fejer4 K t =
        ∫ t in (-Real.pi / 4)..(Real.pi / 4), h (θ - t) * fejer4 K t := by
      have h1 := hper_h.intervalIntegral_add_eq (θ - Real.pi / 2) (-Real.pi / 4)
      have ha : θ - Real.pi / 2 + Real.pi / 2 = θ := by ring
      have hb : -Real.pi / 4 + Real.pi / 2 = Real.pi / 4 := by ring
      rw [ha, hb] at h1
      exact h1
    rw [hsub, hshift_h]
    have h1 : h θ = (2 / Real.pi) * ∫ t in (-Real.pi / 4)..(Real.pi / 4), h θ * fejer4 K t := by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 / Real.pi) (h θ), mul_assoc,
          hshift_f, mul_one]
    conv_lhs => rw [h1]
    rw [← mul_sub, ← intervalIntegral.integral_sub]
    · congr 1
      refine intervalIntegral.integral_congr fun t _ => by ring
    · exact ((hcont_h.comp (continuous_const.sub continuous_id)).mul (fejer4_continuous K)).intervalIntegrable _ _
    · exact (continuous_const.mul (fejer4_continuous K)).intervalIntegrable _ _
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  -- Split `[-π/4, π/4]` into `[-π/4, -η]`, `[-η, η]`, `[η, π/4]`
  have hint_g : ∀ a b : ℝ, IntervalIntegrable (fun t => (h (θ - t) - h θ) * fejer4 K t) MeasureTheory.volume a b :=
    fun a b => (((hcont_h.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
      (fejer4_continuous K)).intervalIntegrable a b
  have hsplit :
      ∫ t in (-Real.pi / 4)..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t =
      (∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t) +
      (∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t) +
      (∫ t in η..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (-Real.pi / 4) (-η)) (hint_g (-η) η)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (-Real.pi / 4) η) (hint_g η (Real.pi / 4))
    linarith
  rw [hsplit]
  -- Mid piece `[-η, η]`
  have hmid : |∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t| ≤
      L * η * ∫ t in (-Real.pi / 4)..(Real.pi / 4), fejer4 K t := by
    have h1 : |∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t| ≤
        ∫ t in (-η)..η, L * η * fejer4 K t := by
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (a := -η) (b := η)
        (f := fun t => (h (θ - t) - h θ) * fejer4 K t) (by linarith)
      refine hle.trans (intervalIntegral.integral_mono_on (by linarith)
        ((hint_g (-η) η).abs) ((continuous_const.mul (fejer4_continuous K)).intervalIntegrable _ _) ?_)
      intro t ht
      rw [abs_mul, abs_of_nonneg (fejer4_nonneg K t)]
      have hlip_t : |h (θ - t) - h θ| ≤ L * η := by
        have := hlip (θ - t) θ
        have hsub_eq : θ - t - θ = -t := by ring
        rw [hsub_eq, abs_neg] at this
        have ht_abs : |t| ≤ η := abs_le.mpr ht
        exact this.trans (mul_le_mul_of_nonneg_left ht_abs hL)
      exact mul_le_mul_of_nonneg_right hlip_t (fejer4_nonneg K t)
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- `∫_{-η}^η fejer4 K ≤ ∫_{-π/4}^{π/4} fejer4 K` since `fejer4 K ≥ 0`
    have hint_f : ∀ a b, IntervalIntegrable (fejer4 K) MeasureTheory.volume a b :=
      fun a b => (fejer4_continuous K).intervalIntegrable a b
    have h1a := intervalIntegral.integral_add_adjacent_intervals (hint_f (-Real.pi / 4) (-η)) (hint_f (-η) η)
    have h2a := intervalIntegral.integral_add_adjacent_intervals (hint_f (-Real.pi / 4) η) (hint_f η (Real.pi / 4))
    have hnn1 : 0 ≤ ∫ t in (-Real.pi / 4)..(-η), fejer4 K t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => fejer4_nonneg K t)
    have hnn2 : 0 ≤ ∫ t in η..(Real.pi / 4), fejer4 K t :=
      intervalIntegral.integral_nonneg hη_le (fun t _ => fejer4_nonneg K t)
    linarith
  -- Right tail `[η, π/4]`
  have hinv_int : ∫ t in η..(Real.pi / 4), (1 / t ^ 2 : ℝ) ≤ 1 / η := by
    have hderiv : ∀ x ∈ Set.uIcc η (Real.pi / 4),
        HasDerivAt (fun t => -(1 / t)) (1 / x ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hη_le] at hx
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le hη_pos hx.1).ne'
      have h1 := (hasDerivAt_inv hx_ne).neg
      convert h1 using 1
      · ext t; simp [one_div]
      · ring
    have hcont_inv : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc η (Real.pi / 4)) := by
      intro x hx
      rw [Set.uIcc_of_le hη_le] at hx
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (lt_of_lt_of_le hη_pos hx.1).ne')).continuousWithinAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_inv.intervalIntegrable)
    rw [heq]
    have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by positivity
    have : -(1 / (Real.pi / 4)) - -(1 / η) = 1 / η - 1 / (Real.pi / 4) := by ring
    linarith [show (0 : ℝ) ≤ 1 / (Real.pi / 4) by positivity]
  have hright : |∫ t in η..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t| ≤
      2 * M / (((K + 1 : ℕ) : ℝ) * η) := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (a := η) (b := Real.pi / 4) (f := fun t => (h (θ - t) - h θ) * fejer4 K t) hη_le
    have hcont_inv : ContinuousOn (fun t : ℝ => 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)))
        (Set.uIcc η (Real.pi / 4)) := by
      intro x hx
      rw [Set.uIcc_of_le hη_le] at hx
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le hη_pos hx.1).ne'
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by positivity) (pow_ne_zero 2 hx_ne)))).continuousWithinAt
    have hmono : ∫ t in η..(Real.pi / 4), |(h (θ - t) - h θ) * fejer4 K t| ≤
        ∫ t in η..(Real.pi / 4), 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)) := by
      refine intervalIntegral.integral_mono_on hη_le (hint_g η (Real.pi / 4)).abs
        hcont_inv.intervalIntegrable fun t ht => ?_
      rw [abs_mul, abs_of_nonneg (fejer4_nonneg K t)]
      have hdiff2M : |h (θ - t) - h θ| ≤ 2 * M := by
        have h1 := abs_sub (h (θ - t)) (h θ)
        linarith [hbd (θ - t), hbd θ]
      have ht_abs : |t| = t := abs_of_pos (lt_of_lt_of_le hη_pos ht.1)
      have hf_le := fejer4_le_inv_sq (K := K) (t := t) (by rw [ht_abs]; linarith [ht.1]) (by rw [ht_abs]; exact ht.2)
      exact mul_le_mul hdiff2M hf_le (fejer4_nonneg K t) (by positivity)
    have hpull : ∫ t in η..(Real.pi / 4), 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)) =
        (2 * M / ((K + 1 : ℕ) : ℝ)) * ∫ t in η..(Real.pi / 4), (1 / t ^ 2 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    calc |∫ t in η..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t|
        ≤ (2 * M / ((K + 1 : ℕ) : ℝ)) * ∫ t in η..(Real.pi / 4), (1 / t ^ 2 : ℝ) := by
          rw [← hpull]; exact hle.trans hmono
      _ ≤ (2 * M / ((K + 1 : ℕ) : ℝ)) * (1 / η) := mul_le_mul_of_nonneg_left hinv_int (by positivity)
      _ = 2 * M / (((K + 1 : ℕ) : ℝ) * η) := by ring
  -- Left tail `[-π/4, -η]` (by `t ↦ -t` symmetry!)
  have hleft : |∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t| ≤
      2 * M / (((K + 1 : ℕ) : ℝ) * η) := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (a := -Real.pi / 4) (b := -η) (f := fun t => (h (θ - t) - h θ) * fejer4 K t) (by linarith)
    have hcont_inv : ContinuousOn (fun t : ℝ => 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)))
        (Set.uIcc (-Real.pi / 4) (-η)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hx_ne : x ≠ 0 := (lt_of_le_of_lt hx.2 (by linarith)).ne
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by positivity) (pow_ne_zero 2 hx_ne)))).continuousWithinAt
    have hmono : ∫ t in (-Real.pi / 4)..(-η), |(h (θ - t) - h θ) * fejer4 K t| ≤
        ∫ t in (-Real.pi / 4)..(-η), 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint_g (-Real.pi / 4) (-η)).abs
        hcont_inv.intervalIntegrable fun t ht => ?_
      rw [abs_mul, abs_of_nonneg (fejer4_nonneg K t)]
      have hdiff2M : |h (θ - t) - h θ| ≤ 2 * M := by
        have h1 := abs_sub (h (θ - t)) (h θ)
        linarith [hbd (θ - t), hbd θ]
      have ht_abs : |t| = -t := abs_of_neg (lt_of_le_of_lt ht.2 (by linarith))
      have hf_le := fejer4_le_inv_sq (K := K) (t := t) (by rw [ht_abs]; linarith [ht.2]) (by rw [ht_abs]; linarith [ht.1])
      exact mul_le_mul hdiff2M hf_le (fejer4_nonneg K t) (by positivity)
    have hneg_sub : ∫ t in (-Real.pi / 4)..(-η), 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)) =
        ∫ t in η..(Real.pi / 4), 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)) := by
      have h1 := intervalIntegral.integral_comp_neg (fun t => 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)))
        (a := -Real.pi / 4) (b := -η)
      simp only [neg_neg, neg_sq] at h1
      have h2 : -(-Real.pi / 4) = Real.pi / 4 := by ring
      rw [h2] at h1
      exact h1
    have hpull : ∫ t in η..(Real.pi / 4), 2 * M * (1 / (((K + 1 : ℕ) : ℝ) * t ^ 2)) =
        (2 * M / ((K + 1 : ℕ) : ℝ)) * ∫ t in η..(Real.pi / 4), (1 / t ^ 2 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    calc |∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t|
        ≤ (2 * M / ((K + 1 : ℕ) : ℝ)) * ∫ t in η..(Real.pi / 4), (1 / t ^ 2 : ℝ) := by
          rw [← hpull, ← hneg_sub]; exact hle.trans hmono
      _ ≤ (2 * M / ((K + 1 : ℕ) : ℝ)) * (1 / η) := mul_le_mul_of_nonneg_left hinv_int (by positivity)
      _ = 2 * M / (((K + 1 : ℕ) : ℝ) * η) := by ring
  have htri :
      |(∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t) +
       (∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t) +
       (∫ t in η..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t)| ≤
      L * η * (∫ t in (-Real.pi / 4)..(Real.pi / 4), fejer4 K t) +
      4 * M / (((K + 1 : ℕ) : ℝ) * η) := by
    have h1 := abs_add_le
      ((∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t) +
       (∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t))
      (∫ t in η..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t)
    have h2 := abs_add_le
      (∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t)
      (∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t)
    have h4M : 2 * M / (((K + 1 : ℕ) : ℝ) * η) + 2 * M / (((K + 1 : ℕ) : ℝ) * η) =
        4 * M / (((K + 1 : ℕ) : ℝ) * η) := by ring
    linarith
  have h2pi_le1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  calc (2 / Real.pi) *
        |(∫ t in (-Real.pi / 4)..(-η), (h (θ - t) - h θ) * fejer4 K t) +
         (∫ t in (-η)..η, (h (θ - t) - h θ) * fejer4 K t) +
         (∫ t in η..(Real.pi / 4), (h (θ - t) - h θ) * fejer4 K t)|
      ≤ (2 / Real.pi) *
          (L * η * (∫ t in (-Real.pi / 4)..(Real.pi / 4), fejer4 K t) +
           4 * M / (((K + 1 : ℕ) : ℝ) * η)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = L * η * ((2 / Real.pi) * ∫ t in (-Real.pi / 4)..(Real.pi / 4), fejer4 K t) +
        (2 / Real.pi) * (4 * M / (((K + 1 : ℕ) : ℝ) * η)) := by ring
    _ = L * η + (2 / Real.pi) * (4 * M / (((K + 1 : ℕ) : ℝ) * η)) := by rw [hshift_f, mul_one]
    _ ≤ L * η + 1 * (4 * M / (((K + 1 : ℕ) : ℝ) * η)) := by
        gcongr
    _ = L * η + 4 * M / (((K + 1 : ℕ) : ℝ) * η) := by ring

/-- Exact trigonometric polynomial representation of the Fejér convolution in `e^{4 i k θ}`. -/
lemma fejer4_conv_eq_trig_poly (h : ℝ → ℝ) (hcont : Continuous h) (K : ℕ) (θ : ℝ) :
    (((2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), h u * fejer4 K (θ - u) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        fejerCoeff h K k * Complex.exp (4 * (k : ℂ) * Complex.I * (θ : ℂ)) := by
  -- Express `fejer4 K (θ - u)` as a complex sum of `exp(4 i k (θ - u))` (imaginary parts cancel by `k ↔ -k`!)
  have hfejer_C : ∀ u : ℝ, (fejer4 K (θ - u) : ℂ) =
      (((1 / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) *
            Complex.exp (4 * (k : ℂ) * Complex.I * ((θ - u : ℝ) : ℂ)) := by
    intro u
    unfold fejer4
    push_cast
    congr 1
    -- For symmetric sum over `Icc (-K) K`, `∑ w(k) * exp(4 i k x) = ∑ w(k) * cos(4 k x)`!
    have hre : ∀ k : ℤ,
        (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) *
          Complex.exp (4 * (k : ℂ) * Complex.I * ((θ : ℂ) - (u : ℂ))) =
        (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * Complex.cos (4 * (k : ℂ) * ((θ : ℂ) - (u : ℂ))) +
        (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I) := by
      intro k
      have h1 : 4 * (k : ℂ) * Complex.I * ((θ : ℂ) - (u : ℂ)) =
          ((4 * (k : ℝ) * (θ - u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 4 * (k : ℂ) * ((θ : ℂ) - (u : ℂ)) = ((4 * (k : ℝ) * (θ - u) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.exp_mul_I, h2, ← Complex.ofReal_sin, mul_add]
    have hsum_eq :
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) *
            Complex.exp (4 * (k : ℂ) * Complex.I * ((θ : ℂ) - (u : ℂ)))) =
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * Complex.cos (4 * (k : ℂ) * ((θ : ℂ) - (u : ℂ)))) +
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => hre k)
    have hsum_eq' :
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((K + 1 - k.natAbs : ℕ) : ℂ) *
            Complex.exp (4 * (k : ℂ) * Complex.I * ((θ : ℂ) - (u : ℂ)))) =
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((K + 1 - k.natAbs : ℕ) : ℂ) * Complex.cos (4 * (k : ℂ) * ((θ : ℂ) - (u : ℂ)))) +
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I)) := by
      simpa only [Complex.ofReal_natCast] using hsum_eq
    rw [hsum_eq']
    have hsin_zero :
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I) = 0 := by
      have hneg :
          (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I)) =
          -(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab; omega
        · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _
          rw [Int.natAbs_neg]
          have harg : 4 * ((-k : ℤ) : ℝ) * (θ - u) = -(4 * (k : ℝ) * (θ - u)) := by push_cast; ring
          rw [harg, Real.sin_neg]; push_cast; ring
      -- `S = -S` in `ℂ` implies `S = 0`!
      have h2 : (2 : ℂ) * (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((K + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * ((Real.sin (4 * (k : ℝ) * (θ - u)) : ℂ) * Complex.I)) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hsin_zero, add_zero]
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hint_eq :
      ∫ u in (0 : ℝ)..(Real.pi / 2), ((h u * fejer4 K (θ - u) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((((K + 1 - k.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..(Real.pi / 2), (h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ)))) *
          Complex.exp (4 * (k : ℂ) * Complex.I * (θ : ℂ)) := by
    have hcongr : ∀ u : ℝ, ((h u * fejer4 K (θ - u) : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((((K + 1 - k.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ)))) *
            Complex.exp (4 * (k : ℂ) * Complex.I * (θ : ℂ)) := by
      intro u
      rw [Complex.ofReal_mul, hfejer_C u, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : Complex.exp (4 * (k : ℂ) * Complex.I * ((θ - u : ℝ) : ℂ)) =
          Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ))) *
          Complex.exp (4 * (k : ℂ) * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    simp_rw [hcongr]
    rw [integral_finset_sum']
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    · intro k _
      have hce : Continuous (fun u : ℝ => (h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ)))) :=
        (Complex.continuous_ofReal.comp hcont).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg)
      exact ((continuous_const.mul hce).mul continuous_const).intervalIntegrable _ _
  rw [hint_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold fejerCoeff; ring

lemma norm_fejerCoeff_le {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hcont : Continuous h)
    (hbd : ∀ t, |h t| ≤ M) (K : ℕ) (k : ℤ) :
    ‖fejerCoeff h K k‖ ≤ M := by
  unfold fejerCoeff
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have hwt_le : ((K + 1 - k.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le (K + 1) k.natAbs
  have hint_le : ‖∫ u in (0 : ℝ)..(Real.pi / 2),
      (h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ)))‖ ≤ M * (Real.pi / 2) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi / 2)
      (C := M) (f := fun u : ℝ => (h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ))))
      (fun u _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have he : ‖Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ)))‖ = 1 := by
          have : -(4 * (k : ℂ) * Complex.I * (u : ℂ)) = ((-(4 * (k : ℝ) * u) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [he, mul_one]; exact hbd u)
    simpa [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] using h1
  calc ((K + 1 - k.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) *
        (2 / Real.pi * ‖∫ u in (0 : ℝ)..(Real.pi / 2),
          (h u : ℂ) * Complex.exp (-(4 * (k : ℂ) * Complex.I * (u : ℂ)))‖)
      ≤ 1 * (2 / Real.pi * (M * (Real.pi / 2))) :=
        mul_le_mul hwt_le (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity) zero_le_one
    _ = M := by field_simp [Real.pi_ne_zero]

lemma fejerCoeff_zero (h : ℝ → ℝ) (K : ℕ) :
    fejerCoeff h K 0 = (((2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), h u : ℝ) : ℂ) := by
  unfold fejerCoeff
  simp only [Int.natAbs_zero, Nat.sub_zero, Int.cast_zero, mul_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one]
  have h1 : ((K + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) = 1 := div_self (by positivity)
  rw [h1, Complex.ofReal_one, one_mul, intervalIntegral.integral_ofReal, Complex.ofReal_mul]

/-! ### Section 2: Piecewise-Linear Smooth Angular Profile & Exact Match to `3 * fiIntegral / π` -/

/-- Exact sharp local angular density on `(0, π/2)` with cutoff `δ`. -/
noncomputable def sharpAngDensity (δ θ : ℝ) : ℝ :=
  if δ ≤ Real.sin θ then 1 / (2 * Real.sqrt (Real.sin θ)) else 0

/-- Core piecewise-linear Lipschitz profile on `[0, π/2]` matching `1 / (2 √(sin θ))`
on `[arcsin(2δ), π/2 - δ]` and vanishing at `0` and `π/2`. -/
noncomputable def angProfileCore (δ u : ℝ) : ℝ :=
  let a₁ := Real.arcsin δ
  let a₂ := Real.arcsin (2 * δ)
  let b₁ := Real.pi / 2 - δ
  let b₂ := Real.pi / 2 - δ / 2
  if u ≤ a₁ then 0
  else if u ≤ a₂ then ((u - a₁) / (a₂ - a₁)) * (1 / (2 * Real.sqrt (2 * δ)))
  else if u ≤ b₁ then 1 / (2 * Real.sqrt (Real.sin u))
  else if u ≤ b₂ then ((b₂ - u) / (b₂ - b₁)) * (1 / (2 * Real.sqrt (Real.sin b₁)))
  else 0

/-- `π/2`-periodic extension of `angProfileCore δ` to all of `ℝ`. -/
noncomputable def angProfile (δ t : ℝ) : ℝ :=
  angProfileCore δ (t - (Real.pi / 2) * (⌊t / (Real.pi / 2)⌋ : ℝ))

private lemma arcsin_bounds_of_le {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    0 < Real.arcsin δ ∧
    Real.arcsin δ + δ ≤ Real.arcsin (2 * δ) ∧
    Real.arcsin (2 * δ) ≤ 4 * δ ∧
    Real.arcsin (2 * δ) < Real.pi / 2 - δ ∧
    Real.pi / 2 - δ < Real.pi / 2 - δ / 2 ∧
    Real.pi / 2 - δ / 2 < Real.pi / 2 := by
  have ha1_pos : 0 < Real.arcsin δ := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by linarith) hδ0 (by linarith)
  -- `sin(a₂) - sin(a₁) = δ ≤ a₂ - a₁` (since `sin` is 1-Lipschitz!)
  have ha_gap : Real.arcsin δ + δ ≤ Real.arcsin (2 * δ) := by
    have h1 : Real.sin (Real.arcsin (2 * δ)) - Real.sin (Real.arcsin δ) = δ := by
      rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_arcsin (by linarith) (by linarith)]; ring
    have h2 : |Real.sin (Real.arcsin (2 * δ)) - Real.sin (Real.arcsin δ)| ≤
        |Real.arcsin (2 * δ) - Real.arcsin δ| := Real.abs_sin_sub_sin_le _ _
    have ha_lt : Real.arcsin δ < Real.arcsin (2 * δ) :=
      Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)
    rw [h1, abs_of_pos hδ0, abs_of_pos (sub_pos.mpr ha_lt)] at h2
    linarith
  -- `arcsin (2 δ) ≤ 4 δ`: since `sin (4 δ) ≥ 2 δ` (`sin u ≥ (2/π) u ≥ u/2` for `u ∈ [0, π/2]`)
  have ha2_le : Real.arcsin (2 * δ) ≤ 4 * δ := by
    have h4δ_le : 4 * δ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hsin4 : 2 * δ ≤ Real.sin (4 * δ) := by
      have hj := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ 4 * δ) h4δ_le
      have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      nlinarith
    have hmono := Real.arcsin_le_arcsin hsin4
    rwa [Real.arcsin_sin (by linarith) h4δ_le] at hmono
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  exact ⟨ha1_pos, ha_gap, ha2_le, by linarith, by linarith, by linarith⟩

lemma angProfile_periodic (δ t : ℝ) : angProfile δ (t + Real.pi / 2) = angProfile δ t := by
  unfold angProfile
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hdiv : (t + Real.pi / 2) / (Real.pi / 2) = t / (Real.pi / 2) + 1 := by
    field_simp [hpi2.ne']
  rw [hdiv, Int.floor_add_one]
  congr 1; push_cast; ring

lemma angProfile_eq_core {δ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < Real.pi / 2) :
    angProfile δ u = angProfileCore δ u := by
  unfold angProfile
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hfl : ⌊u / (Real.pi / 2)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg hu0 hpi2.le, (div_lt_one hpi2).mpr hu1⟩
  rw [hfl]; simp

lemma angProfileCore_nonneg_and_le {δ u : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    0 ≤ angProfileCore δ u ∧ angProfileCore δ u ≤ 1 / (2 * Real.sqrt δ) := by
  have hb := arcsin_bounds_of_le hδ0 hδ16
  unfold angProfileCore
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, by positivity⟩
  · have hratio_nn : 0 ≤ (u - Real.arcsin δ) / (Real.arcsin (2 * δ) - Real.arcsin δ) :=
      div_nonneg (by linarith) (by linarith [hb.2.1])
    have hratio_le1 : (u - Real.arcsin δ) / (Real.arcsin (2 * δ) - Real.arcsin δ) ≤ 1 := by
      rw [div_le_one (by linarith [hb.2.1])]; linarith
    have hsq_ge : Real.sqrt δ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt (by linarith)
    refine ⟨by positivity, ?_⟩
    calc ((u - Real.arcsin δ) / (Real.arcsin (2 * δ) - Real.arcsin δ)) * (1 / (2 * Real.sqrt (2 * δ)))
        ≤ 1 * (1 / (2 * Real.sqrt δ)) :=
          mul_le_mul hratio_le1 (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity) zero_le_one
      _ = 1 / (2 * Real.sqrt δ) := one_mul _
  · have hsin_ge : 2 * δ ≤ Real.sin u := by
      have h1a : Real.sin (Real.arcsin (2 * δ)) ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1])
          (by linarith) (le_of_not_ge h2)
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1a
    have hsq_ge : Real.sqrt δ ≤ Real.sqrt (Real.sin u) := Real.sqrt_le_sqrt (by linarith)
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith)⟩
  · have hsin_b1 : 2 * δ ≤ Real.sin (Real.pi / 2 - δ) := by
      have h1a : Real.sin (Real.arcsin (2 * δ)) ≤ Real.sin (Real.pi / 2 - δ) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith) hb.2.2.2.1.le
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1a
    have hratio_nn : 0 ≤ (Real.pi / 2 - δ / 2 - u) / (Real.pi / 2 - δ / 2 - (Real.pi / 2 - δ)) :=
      div_nonneg (by linarith) (by linarith)
    have hratio_le1 : (Real.pi / 2 - δ / 2 - u) / (Real.pi / 2 - δ / 2 - (Real.pi / 2 - δ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hsq_ge : Real.sqrt δ ≤ Real.sqrt (Real.sin (Real.pi / 2 - δ)) := Real.sqrt_le_sqrt (by linarith)
    refine ⟨by positivity, ?_⟩
    calc ((Real.pi / 2 - δ / 2 - u) / (Real.pi / 2 - δ / 2 - (Real.pi / 2 - δ))) *
          (1 / (2 * Real.sqrt (Real.sin (Real.pi / 2 - δ))))
        ≤ 1 * (1 / (2 * Real.sqrt δ)) :=
          mul_le_mul hratio_le1 (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity) zero_le_one
      _ = 1 / (2 * Real.sqrt δ) := one_mul _
  · exact ⟨le_rfl, by positivity⟩

lemma angProfile_abs_le {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) (t : ℝ) :
    |angProfile δ t| ≤ δ ^ (-(1 : ℝ) / 2) := by
  have h := angProfileCore_nonneg_and_le (u := t - (Real.pi / 2) * (⌊t / (Real.pi / 2)⌋ : ℝ)) hδ0 hδ16
  rw [angProfile, abs_of_nonneg h.1]
  have hsq : 1 / Real.sqrt δ = δ ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le, one_div]
  have hhalf : 1 / (2 * Real.sqrt δ) ≤ 1 / Real.sqrt δ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ0) (by linarith [Real.sqrt_pos.mpr hδ0])
  linarith [h.2, hhalf, hsq]

/-- Lipschitz bound on `angProfileCore δ` on `[0, π/2]`: `L ≤ 4 * δ^(-3/2)`. -/
lemma angProfileCore_lipschitz_on {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ Real.pi / 2 → 0 ≤ v → v ≤ Real.pi / 2 →
      |angProfileCore δ u - angProfileCore δ v| ≤ 4 * δ ^ (-(3 : ℝ) / 2) * |u - v| := by
  have hb := arcsin_bounds_of_le hδ0 hδ16
  set a₁ := Real.arcsin δ
  set a₂ := Real.arcsin (2 * δ)
  set b₁ := Real.pi / 2 - δ
  set b₂ := Real.pi / 2 - δ / 2
  set L : ℝ := 4 * δ ^ (-(3 : ℝ) / 2)
  have hL_pos : 0 < L := by positivity
  have hδ32_eq : δ ^ (-(3 : ℝ) / 2) = 1 / (δ * Real.sqrt δ) := by
    rw [show -(3 : ℝ) / 2 = -(1 + (1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le,
        Real.rpow_add hδ0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  -- Continuity at the 4 knots `a₁, a₂, b₁, b₂` + Lipschitz bound on each of the 5 subintervals!
  have ha1_lt_a2 : a₁ < a₂ := by linarith [hb.2.1]
  have ha2_lt_b1 : a₂ < b₁ := hb.2.2.2.1
  have hb1_lt_b2 : b₁ < b₂ := hb.2.2.2.2.1
  have hknot_a1 : angProfileCore δ a₁ = 0 := by
    unfold angProfileCore; dsimp only; rw [if_pos le_rfl]
  have hknot_a2 : angProfileCore δ a₂ = 1 / (2 * Real.sqrt (2 * δ)) := by
    unfold angProfileCore; dsimp only
    rw [if_neg (show ¬ a₂ ≤ a₁ by linarith), if_pos le_rfl, div_self (show a₂ - a₁ ≠ 0 by linarith), one_mul]
  have hknot_b1 : angProfileCore δ b₁ = 1 / (2 * Real.sqrt (Real.sin b₁)) := by
    unfold angProfileCore; dsimp only
    rw [if_neg (show ¬ b₁ ≤ a₁ by linarith), if_neg (show ¬ b₁ ≤ a₂ by linarith), if_pos le_rfl]
  have hknot_b2 : angProfileCore δ b₂ = 0 := by
    unfold angProfileCore; dsimp only
    rw [if_neg (show ¬ b₂ ≤ a₁ by linarith), if_neg (show ¬ b₂ ≤ a₂ by linarith),
        if_neg (show ¬ b₂ ≤ b₁ by linarith), if_pos le_rfl, sub_self, zero_div, zero_mul]
  -- Lipschitz on `[a₁, a₂]`
  have hlip2 : ∀ x y, a₁ ≤ x → x ≤ a₂ → a₁ ≤ y → y ≤ a₂ →
      |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx1 hx2 hy1 hy2
    have hval : ∀ z, a₁ ≤ z → z ≤ a₂ →
        angProfileCore δ z = ((z - a₁) / (a₂ - a₁)) * (1 / (2 * Real.sqrt (2 * δ))) := by
      intro z hz1 hz2
      by_cases hzeq : z = a₁
      · subst hzeq; rw [hknot_a1, sub_self, zero_div, zero_mul]
      · unfold angProfileCore; dsimp only; rw [if_neg (not_le.mpr (lt_of_le_of_ne hz1 (Ne.symm hzeq))), if_pos hz2]
    rw [hval x hx1 hx2, hval y hy1 hy2]
    have hgap_pos : 0 < a₂ - a₁ := by linarith
    have hsub : ((x - a₁) / (a₂ - a₁)) * (1 / (2 * Real.sqrt (2 * δ))) -
        ((y - a₁) / (a₂ - a₁)) * (1 / (2 * Real.sqrt (2 * δ))) =
        (1 / ((a₂ - a₁) * (2 * Real.sqrt (2 * δ)))) * (x - y) := by
      field_simp [hgap_pos.ne', (by positivity : Real.sqrt (2 * δ) ≠ 0)]
      ring
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    dsimp only [L]; rw [hδ32_eq]
    have hgap : δ ≤ a₂ - a₁ := by linarith [hb.2.1]
    have hsq : Real.sqrt δ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt (by linarith)
    have hden : δ * Real.sqrt δ ≤ (a₂ - a₁) * (2 * Real.sqrt (2 * δ)) := by
      have : δ * Real.sqrt δ ≤ (a₂ - a₁) * Real.sqrt (2 * δ) := mul_le_mul hgap hsq (by positivity) (by linarith)
      linarith [show 0 ≤ (a₂ - a₁) * Real.sqrt (2 * δ) by positivity]
    have h1 : 1 / ((a₂ - a₁) * (2 * Real.sqrt (2 * δ))) ≤ 1 / (δ * Real.sqrt δ) :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith [show 0 ≤ 1 / (δ * Real.sqrt δ) by positivity]
  -- Lipschitz on `[a₂, b₁]` (elementary algebra on `1/(2√(sin x)) - 1/(2√(sin y))` — NO MVT needed!)
  have hlip3 : ∀ x y, a₂ ≤ x → x ≤ b₁ → a₂ ≤ y → y ≤ b₁ →
      |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx1 hx2 hy1 hy2
    have hval : ∀ z, a₂ ≤ z → z ≤ b₁ →
        angProfileCore δ z = 1 / (2 * Real.sqrt (Real.sin z)) := by
      intro z hz1 hz2
      by_cases hzeq : z = a₂
      · subst hzeq; rw [hknot_a2, Real.sin_arcsin (by linarith) (by linarith)]
      · unfold angProfileCore; dsimp only
        rw [if_neg (show ¬ z ≤ a₁ by linarith), if_neg (not_le.mpr (lt_of_le_of_ne hz1 (Ne.symm hzeq))), if_pos hz2]
    rw [hval x hx1 hx2, hval y hy1 hy2]
    have hsin_ge : ∀ z, a₂ ≤ z → z ≤ b₁ → 2 * δ ≤ Real.sin z := by
      intro z hz1 hz2
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith) hz1
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
    have hsx : 2 * δ ≤ Real.sin x := hsin_ge x hx1 hx2
    have hsy : 2 * δ ≤ Real.sin y := hsin_ge y hy1 hy2
    have hsqx : Real.sqrt δ ≤ Real.sqrt (Real.sin x) := Real.sqrt_le_sqrt (by linarith)
    have hsqy : Real.sqrt δ ≤ Real.sqrt (Real.sin y) := Real.sqrt_le_sqrt (by linarith)
    have hsqx_pos : 0 < Real.sqrt (Real.sin x) := lt_of_lt_of_le (Real.sqrt_pos.mpr hδ0) hsqx
    have hsqy_pos : 0 < Real.sqrt (Real.sin y) := lt_of_lt_of_le (Real.sqrt_pos.mpr hδ0) hsqy
    -- `1/(2√s_x) - 1/(2√s_y) = (s_y - s_x) / (2 √s_x √s_y (√s_x + √s_y))`
    have hid : 1 / (2 * Real.sqrt (Real.sin x)) - 1 / (2 * Real.sqrt (Real.sin y)) =
        (Real.sin y - Real.sin x) /
          (2 * Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) *
            (Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y))) := by
      have hdiff_sq : (Real.sqrt (Real.sin y) - Real.sqrt (Real.sin x)) *
          (Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y)) = Real.sin y - Real.sin x := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.sin x), Real.sq_sqrt (by linarith : 0 ≤ Real.sin y)]
      have hne : 2 * Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) *
          (Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y)) ≠ 0 := by positivity
      field_simp [hsqx_pos.ne', hsqy_pos.ne', hne]
      linarith
    have hden_pos : 0 < 2 * Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) *
        (Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y)) := by positivity
    rw [hid, abs_div, abs_of_pos hden_pos]
    have hden_ge : 4 * (δ * Real.sqrt δ) ≤
        2 * Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) *
          (Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y)) := by
      have h1 : δ ≤ Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) := by
        calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0.le).symm
          _ ≤ Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) := mul_le_mul hsqx hsqy (by positivity) (by positivity)
      have h2 : 2 * Real.sqrt δ ≤ Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y) := by linarith
      nlinarith [Real.sqrt_pos.mpr hδ0]
    have hnum_le : |Real.sin y - Real.sin x| ≤ |x - y| := by
      rw [abs_sub_comm x y]; exact Real.abs_sin_sub_sin_le y x
    dsimp only [L]; rw [hδ32_eq]
    calc |Real.sin y - Real.sin x| /
          (2 * Real.sqrt (Real.sin x) * Real.sqrt (Real.sin y) *
            (Real.sqrt (Real.sin x) + Real.sqrt (Real.sin y)))
        ≤ |x - y| / (4 * (δ * Real.sqrt δ)) :=
          div_le_div₀ (abs_nonneg _) hnum_le (by positivity) hden_ge
      _ ≤ 4 * (1 / (δ * Real.sqrt δ)) * |x - y| := by
          have : 0 ≤ |x - y| / (δ * Real.sqrt δ) := by positivity
          have heq1 : |x - y| / (4 * (δ * Real.sqrt δ)) = (1 / 4) * (|x - y| / (δ * Real.sqrt δ)) := by ring
          have heq2 : 4 * (1 / (δ * Real.sqrt δ)) * |x - y| = 4 * (|x - y| / (δ * Real.sqrt δ)) := by ring
          linarith
  -- Lipschitz on `[b₁, b₂]`
  have hlip4 : ∀ x y, b₁ ≤ x → x ≤ b₂ → b₁ ≤ y → y ≤ b₂ →
      |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx1 hx2 hy1 hy2
    have hval : ∀ z, b₁ ≤ z → z ≤ b₂ →
        angProfileCore δ z = ((b₂ - z) / (b₂ - b₁)) * (1 / (2 * Real.sqrt (Real.sin b₁))) := by
      intro z hz1 hz2
      by_cases hzeq : z = b₁
      · subst hzeq; rw [hknot_b1, div_self (show b₂ - b₁ ≠ 0 by linarith), one_mul]
      · unfold angProfileCore; dsimp only
        rw [if_neg (show ¬ z ≤ a₁ by linarith), if_neg (show ¬ z ≤ a₂ by linarith),
            if_neg (not_le.mpr (lt_of_le_of_ne hz1 (Ne.symm hzeq))), if_pos hz2]
    rw [hval x hx1 hx2, hval y hy1 hy2]
    have hsin_b1 : 2 * δ ≤ Real.sin b₁ := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith) hb.2.2.2.1.le
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
    have hsin_b1_pos : 0 < Real.sin b₁ := by linarith
    have hsub : ((b₂ - x) / (b₂ - b₁)) * (1 / (2 * Real.sqrt (Real.sin b₁))) -
        ((b₂ - y) / (b₂ - b₁)) * (1 / (2 * Real.sqrt (Real.sin b₁))) =
        -(1 / ((b₂ - b₁) * (2 * Real.sqrt (Real.sin b₁)))) * (x - y) := by
      field_simp [(show b₂ - b₁ ≠ 0 by linarith), (Real.sqrt_pos.mpr hsin_b1_pos).ne']
      ring
    have hb21_pos : 0 < b₂ - b₁ := by linarith
    have hsqb1_pos : 0 < Real.sqrt (Real.sin b₁) := Real.sqrt_pos.mpr hsin_b1_pos
    rw [hsub, abs_mul, abs_neg, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    dsimp only [L]; rw [hδ32_eq]
    have hgap : b₂ - b₁ = δ / 2 := by dsimp only [b₁, b₂]; ring
    rw [hgap]
    have hsq : Real.sqrt δ ≤ Real.sqrt (Real.sin b₁) := Real.sqrt_le_sqrt (by linarith)
    have hden : δ * Real.sqrt δ ≤ (δ / 2) * (2 * Real.sqrt (Real.sin b₁)) := by linarith [mul_le_mul_of_nonneg_left hsq hδ0.le]
    have h1 : 1 / ((δ / 2) * (2 * Real.sqrt (Real.sin b₁))) ≤ 1 / (δ * Real.sqrt δ) :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith [show 0 ≤ 1 / (δ * Real.sqrt δ) by positivity]
  -- Combine piecewise Lipschitz across `[0, a₁], [a₁, a₂], [a₂, b₁], [b₁, b₂], [b₂, π/2]` via monotonicity of `≤`!
  have hlip1 : ∀ x y, x ≤ a₁ → y ≤ a₁ → |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx hy
    unfold angProfileCore; dsimp only; rw [if_pos hx, if_pos hy, sub_self, abs_zero]; positivity
  have hlip5 : ∀ x y, b₂ ≤ x → b₂ ≤ y → |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx hy
    have hval : ∀ z, b₂ ≤ z → angProfileCore δ z = 0 := by
      intro z hz
      by_cases hzeq : z = b₂
      · subst hzeq; exact hknot_b2
      · unfold angProfileCore; dsimp only
        rw [if_neg (show ¬ z ≤ a₁ by linarith), if_neg (show ¬ z ≤ a₂ by linarith),
            if_neg (show ¬ z ≤ b₁ by linarith), if_neg (not_le.mpr (lt_of_le_of_ne hz (Ne.symm hzeq)))]
    rw [hval x hx, hval y hy, sub_self, abs_zero]; positivity
  -- Helper: gluing Lipschitz across a knot `c`
  have hglue : ∀ {f : ℝ → ℝ} {c : ℝ},
      (∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L * |x - y|) →
      (∀ x y, c ≤ x → c ≤ y → |f x - f y| ≤ L * |x - y|) →
      ∀ x y, |f x - f y| ≤ L * |x - y| := by
    intro f c hlo hhi x y
    rcases le_total x c with hx | hx <;> rcases le_total y c with hy | hy
    · exact hlo x y hx hy
    · calc |f x - f y| ≤ |f x - f c| + |f c - f y| := abs_sub_le _ _ _
        _ ≤ L * |x - c| + L * |c - y| := by linarith [hlo x c hx le_rfl, hhi c y le_rfl hy]
        _ = L * |x - y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · calc |f x - f y| ≤ |f x - f c| + |f c - f y| := abs_sub_le _ _ _
        _ ≤ L * |x - c| + L * |c - y| := by linarith [hhi x c hx le_rfl, hlo c y le_rfl hy]
        _ = L * |x - y| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · exact hhi x y hx hy
  -- Glue from right to left across `b₂`, then `b₁`, then `a₂`, then `a₁`!
  have hge_b1 : ∀ x y, b₁ ≤ x → b₁ ≤ y → |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx hy
    rcases le_total x b₂ with hx2 | hx2 <;> rcases le_total y b₂ with hy2 | hy2
    · exact hlip4 x y hx hx2 hy hy2
    · calc |angProfileCore δ x - angProfileCore δ y|
          ≤ |angProfileCore δ x - angProfileCore δ b₂| + |angProfileCore δ b₂ - angProfileCore δ y| := abs_sub_le _ _ _
        _ ≤ L * |x - b₂| + L * |b₂ - y| := by linarith [hlip4 x b₂ hx hx2 hb.2.2.2.2.1.le le_rfl, hlip5 b₂ y le_rfl hy2]
        _ = L * |x - y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · calc |angProfileCore δ x - angProfileCore δ y|
          ≤ |angProfileCore δ x - angProfileCore δ b₂| + |angProfileCore δ b₂ - angProfileCore δ y| := abs_sub_le _ _ _
        _ ≤ L * |x - b₂| + L * |b₂ - y| := by linarith [hlip5 x b₂ hx2 le_rfl, hlip4 b₂ y hb.2.2.2.2.1.le le_rfl hy hy2]
        _ = L * |x - y| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · exact hlip5 x y hx2 hy2
  have hge_a2 : ∀ x y, a₂ ≤ x → a₂ ≤ y → |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx hy
    rcases le_total x b₁ with hx2 | hx2 <;> rcases le_total y b₁ with hy2 | hy2
    · exact hlip3 x y hx hx2 hy hy2
    · calc |angProfileCore δ x - angProfileCore δ y|
          ≤ |angProfileCore δ x - angProfileCore δ b₁| + |angProfileCore δ b₁ - angProfileCore δ y| := abs_sub_le _ _ _
        _ ≤ L * |x - b₁| + L * |b₁ - y| := by linarith [hlip3 x b₁ hx hx2 hb.2.2.2.1.le le_rfl, hge_b1 b₁ y le_rfl hy2]
        _ = L * |x - y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · calc |angProfileCore δ x - angProfileCore δ y|
          ≤ |angProfileCore δ x - angProfileCore δ b₁| + |angProfileCore δ b₁ - angProfileCore δ y| := abs_sub_le _ _ _
        _ ≤ L * |x - b₁| + L * |b₁ - y| := by linarith [hge_b1 x b₁ hx2 le_rfl, hlip3 b₁ y hb.2.2.2.1.le le_rfl hy hy2]
        _ = L * |x - y| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · exact hge_b1 x y hx2 hy2
  have hge_a1 : ∀ x y, a₁ ≤ x → a₁ ≤ y → |angProfileCore δ x - angProfileCore δ y| ≤ L * |x - y| := by
    intro x y hx hy
    rcases le_total x a₂ with hx2 | hx2 <;> rcases le_total y a₂ with hy2 | hy2
    · exact hlip2 x y hx hx2 hy hy2
    · calc |angProfileCore δ x - angProfileCore δ y|
          ≤ |angProfileCore δ x - angProfileCore δ a₂| + |angProfileCore δ a₂ - angProfileCore δ y| := abs_sub_le _ _ _
        _ ≤ L * |x - a₂| + L * |a₂ - y| := by linarith [hlip2 x a₂ hx hx2 (by linarith [hb.2.1]) le_rfl, hge_a2 a₂ y le_rfl hy2]
        _ = L * |x - y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · calc |angProfileCore δ x - angProfileCore δ y|
          ≤ |angProfileCore δ x - angProfileCore δ a₂| + |angProfileCore δ a₂ - angProfileCore δ y| := abs_sub_le _ _ _
        _ ≤ L * |x - a₂| + L * |a₂ - y| := by linarith [hge_a2 x a₂ hx2 le_rfl, hlip2 a₂ y (by linarith [hb.2.1]) le_rfl hy hy2]
        _ = L * |x - y| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · exact hge_a2 x y hx2 hy2
  intro u v _ _ _ _
  exact hglue hlip1 hge_a1 u v

lemma angProfile_lipschitz {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    ∀ t₁ t₂ : ℝ, |angProfile δ t₁ - angProfile δ t₂| ≤ 4 * δ ^ (-(3 : ℝ) / 2) * |t₁ - t₂| := by
  have hcore := angProfileCore_lipschitz_on hδ0 hδ16
  have hb := arcsin_bounds_of_le hδ0 hδ16
  have h0 : angProfileCore δ 0 = 0 := by
    unfold angProfileCore; dsimp only; rw [if_pos hb.1.le]
  have hpi2_0 : angProfileCore δ (Real.pi / 2) = 0 := by
    unfold angProfileCore; dsimp only
    rw [if_neg (by linarith [hb.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]),
        if_neg (by linarith [hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]),
        if_neg (by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2]),
        if_neg (by linarith [hb.2.2.2.2.2])]
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  -- Global Lipschitz from periodic extension vanishing at endpoints `0` and `π/2`!
  have hstep : ∀ (x y : ℝ), x ≤ y → |angProfile δ x - angProfile δ y| ≤ 4 * δ ^ (-(3 : ℝ) / 2) * (y - x) := by
    intro x y hxy
    set P : ℝ := Real.pi / 2
    set kx : ℤ := ⌊x / P⌋
    set ky : ℤ := ⌊y / P⌋
    set rx : ℝ := x - P * (kx : ℝ)
    set ry : ℝ := y - P * (ky : ℝ)
    have hrx0 : 0 ≤ rx := by
      have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x / P)) hpi2_pos.le
      rw [mul_div_cancel₀ _ hpi2_pos.ne'] at h1; linarith
    have hrx1 : rx < P := by
      have h1 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / P)) hpi2_pos
      rw [mul_div_cancel₀ _ hpi2_pos.ne'] at h1; linarith
    have hry0 : 0 ≤ ry := by
      have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / P)) hpi2_pos.le
      rw [mul_div_cancel₀ _ hpi2_pos.ne'] at h1; linarith
    have hry1 : ry < P := by
      have h1 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / P)) hpi2_pos
      rw [mul_div_cancel₀ _ hpi2_pos.ne'] at h1; linarith
    have hk_le : kx ≤ ky := Int.floor_mono (div_le_div_of_nonneg_right hxy hpi2_pos.le)
    have hax : angProfile δ x = angProfileCore δ rx := rfl
    have hay : angProfile δ y = angProfileCore δ ry := rfl
    rw [hax, hay]
    by_cases hkeq : kx = ky
    · have hsub : ry - rx = y - x := by dsimp only [rx, ry]; rw [hkeq]; ring
      have hc := hcore rx ry hrx0 hrx1.le hry0 hry1.le
      have habs : |rx - ry| = y - x := by rw [abs_sub_comm, hsub, abs_of_nonneg (by linarith)]
      rwa [habs] at hc
    · have hk_lt : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast (show kx + 1 ≤ ky by omega)
      have h1 := hcore rx P hrx0 hrx1.le hpi2_pos.le le_rfl
      have h2 := hcore 0 ry le_rfl hpi2_pos.le hry0 hry1.le
      rw [hpi2_0, sub_zero, show |rx - P| = P - rx by rw [abs_of_nonpos (by linarith)]; ring] at h1
      rw [h0, zero_sub, abs_neg, show |0 - ry| = ry by rw [zero_sub, abs_neg, abs_of_nonneg hry0]] at h2
      have hdist : (P - rx) + ry ≤ y - x := by
        dsimp only [rx, ry]
        nlinarith [hk_lt, hpi2_pos]
      calc |angProfileCore δ rx - angProfileCore δ ry|
          ≤ |angProfileCore δ rx| + |angProfileCore δ ry| := abs_sub _ _
        _ ≤ 4 * δ ^ (-(3 : ℝ) / 2) * (P - rx) + 4 * δ ^ (-(3 : ℝ) / 2) * ry := by linarith
        _ = 4 * δ ^ (-(3 : ℝ) / 2) * ((P - rx) + ry) := by ring
        _ ≤ 4 * δ ^ (-(3 : ℝ) / 2) * (y - x) := mul_le_mul_of_nonneg_left hdist (by positivity)
  intro t₁ t₂
  rcases le_total t₁ t₂ with h | h
  · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hstep t₁ t₂ h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact hstep t₂ t₁ h

lemma angProfile_continuous {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    Continuous (angProfile δ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set L : ℝ := 4 * δ ^ (-(3 : ℝ) / 2)
  have hL : 0 < L := by positivity
  refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : |angProfile δ y - angProfile δ x| ≤ L * |y - x| := angProfile_lipschitz hδ0 hδ16 y x
  have h2 : L * |y - x| < (L + 1) * (ε / (L + 1)) := by
    have : L * |y - x| ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    have h3 : (L + 1) * |y - x| < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    linarith
  have h3 : (L + 1) * (ε / (L + 1)) = ε := by field_simp [(by linarith : L + 1 ≠ 0)]
  linarith

set_option maxHeartbeats 600000 in
/-- **Exact Compact-Interval FTC Match to `3 * fiIntegral / π`**:
`|(2 / π) ∫_0^{π/2} angProfile δ u du - 3 * fiIntegral / π| ≤ 12 √δ`. -/
theorem abs_avg_angProfile_sub_three_fiIntegral_le {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    |(2 / Real.pi) * (∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ u) - 3 * fiIntegral / Real.pi| ≤
      12 * Real.sqrt δ := by
  have hb := arcsin_bounds_of_le hδ0 hδ16
  set a₂ := Real.arcsin (2 * δ)
  set b₁ := Real.pi / 2 - δ
  have hcont := angProfile_continuous hδ0 hδ16
  -- Step 1: On `[a₂, b₁]`, `angProfile δ u = 1 / (2 √(sin u))`.
  -- Substitute `t = √(sin u)` (`r₁ = √(2 δ)`, `r₂ = √(sin b₁) = √(cos δ)`):
  -- `∫_{a₂}^{b₁} (1 / √(sin u)) du = 2 * ∫_{r₁}^{r₂} (1 / √(1 - t^4)) dt`!
  set r₁ : ℝ := Real.sqrt (2 * δ)
  set r₂ : ℝ := Real.sqrt (Real.sin b₁)
  have hsin_b1_eq : Real.sin b₁ = Real.cos δ := Real.sin_pi_div_two_sub δ
  have hsin_b1_lt1 : Real.sin b₁ < 1 := by
    rw [hsin_b1_eq]
    have hcos_lt : Real.cos δ < 1 := by
      have h1 : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
      have hs_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
      nlinarith
    exact hcos_lt
  have hsin_b1_ge : 1 - δ ^ 2 / 2 ≤ Real.sin b₁ := by
    rw [hsin_b1_eq]
    have hdouble : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (δ / 2)
      have h2a : 2 * (δ / 2) = δ := by ring
      rw [h2a] at h
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    have hs2 : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
    have hs2_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [hdouble]; nlinarith
  have hr1_pos : 0 < r₁ := Real.sqrt_pos.mpr (by linarith)
  have hr2_lt1 : r₂ < 1 := by
    dsimp only [r₂]; rw [Real.sqrt_lt' zero_lt_one]; simpa using hsin_b1_lt1
  have hr1_lt_r2 : r₁ < r₂ := by
    apply Real.sqrt_lt_sqrt (by linarith)
    nlinarith
  -- Change of variables `φ u = √(sin u)` on `[a₂, b₁]`!
  have hchg : ∫ u in a₂..b₁, 1 / Real.sqrt (Real.sin u) =
      2 * ∫ t in r₁..r₂, 1 / Real.sqrt (1 - t ^ 4) := by
    have hφ_deriv : ∀ u ∈ Set.uIcc a₂ b₁,
        HasDerivAt (fun u => Real.sqrt (Real.sin u)) (Real.cos u / (2 * Real.sqrt (Real.sin u))) u := by
      intro u hu
      rw [Set.uIcc_of_le hb.2.2.2.1.le] at hu
      have hsu : 0 < Real.sin u := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith [hu.2]) hu.1
        rw [Real.sin_arcsin (by linarith) (by linarith)] at h1; linarith
      exact (Real.hasDerivAt_sin u).sqrt hsu.ne'
    have hφ'_cont : ContinuousOn (fun u => Real.cos u / (2 * Real.sqrt (Real.sin u))) (Set.uIcc a₂ b₁) := by
      intro u hu
      rw [Set.uIcc_of_le hb.2.2.2.1.le] at hu
      have hsu : 0 < Real.sin u := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith [hu.2]) hu.1
        rw [Real.sin_arcsin (by linarith) (by linarith)] at h1; linarith
      have hsq_pos : 0 < Real.sqrt (Real.sin u) := Real.sqrt_pos.mpr hsu
      exact (Real.continuous_cos.continuousAt.div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp Real.continuous_sin.continuousAt))
        (mul_pos two_pos hsq_pos).ne').continuousWithinAt
    have hf_cont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4))
        ((fun u => Real.sqrt (Real.sin u)) '' Set.uIcc a₂ b₁) := by
      intro t ht
      rcases ht with ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hb.2.2.2.1.le] at hu
      have hsu_le : Real.sin u ≤ Real.sin b₁ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1, hu.1]) (by linarith) hu.2
      have hsu_nn : 0 ≤ Real.sin u := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith [hu.2]) hu.1
        rw [Real.sin_arcsin (by linarith) (by linarith)] at h1; linarith
      have h1mt4 : 0 < 1 - (Real.sqrt (Real.sin u)) ^ 4 := by
        have hsq : (Real.sqrt (Real.sin u)) ^ 4 = (Real.sin u) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hsu_nn]
        rw [hsq]; nlinarith [hsin_b1_lt1]
      exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_id.pow 4))) (Real.sqrt_pos.mpr h1mt4).ne').continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hf_cont
    have hφa2 : Real.sqrt (Real.sin a₂) = r₁ := by
      dsimp only [a₂, r₁]; rw [Real.sin_arcsin (by linarith) (by linarith)]
    rw [hφa2] at hcomp
    have hcongr : ∫ u in a₂..b₁, (1 / Real.sqrt (1 - (Real.sqrt (Real.sin u)) ^ 4)) *
        (Real.cos u / (2 * Real.sqrt (Real.sin u))) =
        (1 / 2) * ∫ u in a₂..b₁, 1 / Real.sqrt (Real.sin u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hb.2.2.2.1.le] at hu
      have hsu_nn : 0 ≤ Real.sin u := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1, hb.2.1]) (by linarith [hu.2]) hu.1
        rw [Real.sin_arcsin (by linarith) (by linarith)] at h1; linarith
      have hcos_pos : 0 < Real.cos u :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hb.1, hb.2.1, hu.1], by linarith [hu.2]⟩
      have hsq : (Real.sqrt (Real.sin u)) ^ 4 = (Real.sin u) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hsu_nn]
      have hroot : Real.sqrt (1 - (Real.sqrt (Real.sin u)) ^ 4) = Real.cos u := by
        rw [hsq]
        have : 1 - Real.sin u ^ 2 = Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
        rw [this, Real.sqrt_sq hcos_pos.le]
      rw [hroot]
      field_simp [hcos_pos.ne']
    simp only [Function.comp_apply] at hcomp
    rw [hcongr] at hcomp
    linarith
  -- Step 2: Exact FTC on `[r₁, r₂]`: `d/dt (t √(1 - t^4)) = 3 √(1 - t^4) - 2 / √(1 - t^4)`!
  have hftc : 2 * (∫ t in r₁..r₂, 1 / Real.sqrt (1 - t ^ 4)) =
      3 * (∫ t in r₁..r₂, fiKernel t) - (r₂ * Real.sqrt (1 - r₂ ^ 4) - r₁ * Real.sqrt (1 - r₁ ^ 4)) := by
    have hderiv : ∀ t ∈ Set.uIcc r₁ r₂,
        HasDerivAt (fun s => s * Real.sqrt (1 - s ^ 4))
          (3 * fiKernel t - 2 * (1 / Real.sqrt (1 - t ^ 4))) t := by
      intro t ht
      rw [Set.uIcc_of_le hr1_lt_r2.le] at ht
      have h1mt4 : 0 < 1 - t ^ 4 := by
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr2_lt1
        have ht0 : 0 < t := lt_of_lt_of_le hr1_pos ht.1
        have ht2 : t ^ 2 < 1 := by nlinarith
        have : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
        linarith
      have hd1 : HasDerivAt (fun s : ℝ => 1 - s ^ 4) (-(4 * t ^ 3)) t := by
        simpa using (hasDerivAt_pow 4 t).const_sub 1
      have hd2 : HasDerivAt (fun s => s * Real.sqrt (1 - s ^ 4))
          (1 * Real.sqrt (1 - t ^ 4) + t * (-(4 * t ^ 3) / (2 * Real.sqrt (1 - t ^ 4)))) t :=
        (hasDerivAt_id t).mul (hd1.sqrt h1mt4.ne')
      convert hd2 using 1
      unfold fiKernel
      have hsq : Real.sqrt (1 - t ^ 4) * Real.sqrt (1 - t ^ 4) = 1 - t ^ 4 := Real.mul_self_sqrt h1mt4.le
      have hne : Real.sqrt (1 - t ^ 4) ≠ 0 := (Real.sqrt_pos.mpr h1mt4).ne'
      field_simp [hne]
      nlinarith [hsq]
    have hcont_inv : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.uIcc r₁ r₂) := by
      intro t ht
      rw [Set.uIcc_of_le hr1_lt_r2.le] at ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr2_lt1
      have ht0 : 0 < t := lt_of_lt_of_le hr1_pos ht.1
      have ht2 : t ^ 2 < 1 := by nlinarith
      have h1mt4 : 0 < 1 - t ^ 4 := by nlinarith [sq_nonneg t]
      exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_id.pow 4))) (Real.sqrt_pos.mpr h1mt4).ne').continuousWithinAt
    have hint_diff : IntervalIntegrable (fun t => 3 * fiKernel t - 2 * (1 / Real.sqrt (1 - t ^ 4)))
        MeasureTheory.volume r₁ r₂ :=
      ((fiKernel_intervalIntegrable r₁ r₂).const_mul 3).sub (hcont_inv.intervalIntegrable.const_mul 2)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_diff
    rw [intervalIntegral.integral_sub ((fiKernel_intervalIntegrable r₁ r₂).const_mul 3)
        (hcont_inv.intervalIntegrable.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hval
    linarith
  -- Step 3: Split `∫_0^{π/2} angProfile δ u du = ∫_0^{a₂} + ∫_{a₂}^{b₁} + ∫_{b₁}^{π/2}`
  have hmid_eq : ∫ u in a₂..b₁, angProfile δ u = (1 / 2) * ∫ u in a₂..b₁, 1 / Real.sqrt (Real.sin u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le hb.2.2.2.1.le] at hu
    have hu_nn : 0 ≤ u := by linarith [hb.1, hb.2.1, hu.1]
    have hu_lt : u < Real.pi / 2 := by linarith [hu.2]
    rw [angProfile_eq_core hu_nn hu_lt]
    unfold angProfileCore; dsimp only
    rw [if_neg (by linarith [hb.2.1, hu.1]), if_neg (by linarith [hu.1]), if_pos hu.2]
    ring
  have hsplit_ang : ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ u =
      (∫ u in (0 : ℝ)..a₂, angProfile δ u) +
      (∫ u in a₂..b₁, angProfile δ u) +
      (∫ u in b₁..(Real.pi / 2), angProfile δ u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 a₂) (hcont.intervalIntegrable a₂ b₁)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 b₁) (hcont.intervalIntegrable b₁ (Real.pi / 2))
    linarith
  -- Bound the two tiny end integrals `[0, a₂]` and `[b₁, π/2]`
  have hbound_end1 : |∫ u in (0 : ℝ)..a₂, angProfile δ u| ≤ 2 * Real.sqrt δ := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := a₂) (f := angProfile δ) (by linarith [hb.1, hb.2.1])
    have h2 : ∫ u in (0 : ℝ)..a₂, |angProfile δ u| ≤ ∫ _u in (0 : ℝ)..a₂, 1 / (2 * Real.sqrt δ) := by
      refine intervalIntegral.integral_mono_on (by linarith [hb.1, hb.2.1])
        (hcont.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun u _ => ?_
      have hle := angProfileCore_nonneg_and_le (u := u - (Real.pi / 2) * (⌊u / (Real.pi / 2)⌋ : ℝ)) hδ0 hδ16
      rw [angProfile, abs_of_nonneg hle.1]; exact hle.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    calc |∫ u in (0 : ℝ)..a₂, angProfile δ u| ≤ a₂ * (1 / (2 * Real.sqrt δ)) := h1.trans h2
      _ ≤ (4 * δ) * (1 / (2 * Real.sqrt δ)) := mul_le_mul_of_nonneg_right hb.2.2.1 (by positivity)
      _ = 2 * Real.sqrt δ := by
          have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
          field_simp [hne]
          linarith [Real.mul_self_sqrt hδ0.le]
  have hbound_end2 : |∫ u in b₁..(Real.pi / 2), angProfile δ u| ≤ Real.sqrt δ := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (a := b₁) (b := Real.pi / 2) (f := angProfile δ) (by linarith)
    have h2 : ∫ u in b₁..(Real.pi / 2), |angProfile δ u| ≤
        ∫ _u in b₁..(Real.pi / 2), 1 / (2 * Real.sqrt δ) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun u _ => ?_
      have hle := angProfileCore_nonneg_and_le (u := u - (Real.pi / 2) * (⌊u / (Real.pi / 2)⌋ : ℝ)) hδ0 hδ16
      rw [angProfile, abs_of_nonneg hle.1]; exact hle.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hlen : Real.pi / 2 - b₁ = δ := by dsimp only [b₁]; ring
    rw [hlen] at h2
    calc |∫ u in b₁..(Real.pi / 2), angProfile δ u| ≤ δ * (1 / (2 * Real.sqrt δ)) := h1.trans h2
      _ = Real.sqrt δ / 2 := by
          have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
          field_simp [hne]
          linarith [Real.mul_self_sqrt hδ0.le]
      _ ≤ Real.sqrt δ := by linarith [Real.sqrt_pos.mpr hδ0]
  -- Split `fiIntegral = ∫_0^1 = ∫_0^{r₁} + ∫_{r₁}^{r₂} + ∫_{r₂}^1` and bound tails
  have hfi_split : fiIntegral = (∫ t in (0 : ℝ)..r₁, fiKernel t) +
      (∫ t in r₁..r₂, fiKernel t) + (∫ t in r₂..1, fiKernel t) := by
    unfold fiIntegral
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (fiKernel_intervalIntegrable 0 r₁) (fiKernel_intervalIntegrable r₁ r₂)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (fiKernel_intervalIntegrable 0 r₂) (fiKernel_intervalIntegrable r₂ 1)
    linarith
  have hker_le1 : ∀ t : ℝ, fiKernel t ≤ 1 := by
    intro t; unfold fiKernel
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (t ^ 2)]
  have hfi_end1 : 0 ≤ ∫ t in (0 : ℝ)..r₁, fiKernel t ∧ ∫ t in (0 : ℝ)..r₁, fiKernel t ≤ r₁ := by
    refine ⟨intervalIntegral.integral_nonneg hr1_pos.le (fun t _ => fiKernel_nonneg t), ?_⟩
    calc ∫ t in (0 : ℝ)..r₁, fiKernel t ≤ ∫ _t in (0 : ℝ)..r₁, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr1_pos.le (fiKernel_intervalIntegrable 0 r₁)
            (continuous_const.intervalIntegrable _ _) (fun t _ => hker_le1 t)
      _ = r₁ := by simp
  have hfi_end2 : 0 ≤ ∫ t in r₂..1, fiKernel t ∧ ∫ t in r₂..1, fiKernel t ≤ 1 - r₂ := by
    refine ⟨intervalIntegral.integral_nonneg hr2_lt1.le (fun t _ => fiKernel_nonneg t), ?_⟩
    calc ∫ t in r₂..1, fiKernel t ≤ ∫ _t in r₂..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr2_lt1.le (fiKernel_intervalIntegrable r₂ 1)
            (continuous_const.intervalIntegrable _ _) (fun t _ => hker_le1 t)
      _ = 1 - r₂ := by simp
  -- Bound `r₁ ≤ 2 √δ`, `1 - r₂ ≤ δ ≤ √δ`, `√(1 - r₂^4) ≤ δ ≤ √δ`!
  have hr1_le : r₁ ≤ 2 * Real.sqrt δ := by
    dsimp only [r₁]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg δ]
  have hδ_le_sq : δ ≤ Real.sqrt δ := by
    rw [Real.le_sqrt hδ0.le hδ0.le]; nlinarith
  have hsin_b1_nn : 0 ≤ Real.sin b₁ := by nlinarith [hsin_b1_ge, hδ0, hδ16]
  have h1mr2_le : 1 - r₂ ≤ Real.sqrt δ := by
    have hsq : r₂ ^ 2 = Real.sin b₁ := Real.sq_sqrt hsin_b1_nn
    have hr2_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
    have h1 : 1 - r₂ ≤ 1 - r₂ ^ 2 := by nlinarith only [hr2_nn, hr2_lt1]
    have h2 : 1 - r₂ ^ 2 ≤ δ ^ 2 / 2 := by linarith only [hsq, hsin_b1_ge]
    nlinarith only [h1, h2, hδ0, hδ16, hδ_le_sq]
  have hbdry2 : r₂ * Real.sqrt (1 - r₂ ^ 4) ≤ Real.sqrt δ := by
    have hsq : r₂ ^ 4 = Real.sin b₁ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hsin_b1_nn]
    have hsin2 : 1 - Real.sin b₁ ^ 2 = Real.sin δ ^ 2 := by
      rw [hsin_b1_eq]; linarith only [Real.sin_sq_add_cos_sq δ]
    have hroot : Real.sqrt (1 - r₂ ^ 4) = Real.sin δ := by
      rw [hsq, hsin2, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [Real.pi_gt_three]))]
    rw [hroot]
    have hs : Real.sin δ ≤ δ := Real.sin_le hδ0.le
    have hs_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [Real.pi_gt_three])
    nlinarith only [Real.sqrt_nonneg (Real.sin b₁), hr2_lt1, hs, hs_nn, hδ_le_sq]
  have hbdry1 : r₁ * Real.sqrt (1 - r₁ ^ 4) ≤ 2 * Real.sqrt δ := by
    have h1 : Real.sqrt (1 - r₁ ^ 4) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (r₁ ^ 2)]
    nlinarith [hr1_pos, Real.sqrt_nonneg (1 - r₁ ^ 4)]
  -- Combine all pieces!
  have hmain_diff :
      (2 / Real.pi) * (∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ u) - 3 * fiIntegral / Real.pi =
      (2 / Real.pi) * (∫ u in (0 : ℝ)..a₂, angProfile δ u) +
      (2 / Real.pi) * (∫ u in b₁..(Real.pi / 2), angProfile δ u) -
      (1 / Real.pi) * (3 * (∫ t in (0 : ℝ)..r₁, fiKernel t) + 3 * (∫ t in r₂..1, fiKernel t) +
        r₂ * Real.sqrt (1 - r₂ ^ 4) - r₁ * Real.sqrt (1 - r₁ ^ 4)) := by
    rw [hsplit_ang, hmid_eq, hchg, hftc, hfi_split]
    field_simp [Real.pi_ne_zero]; ring
  rw [hmain_diff]
  have hpi_ge3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have h2pi_le1 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
  have h1pi_le13 : 1 / Real.pi ≤ 1 / 3 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have htail_abs : |3 * (∫ t in (0 : ℝ)..r₁, fiKernel t) + 3 * (∫ t in r₂..1, fiKernel t) +
      r₂ * Real.sqrt (1 - r₂ ^ 4) - r₁ * Real.sqrt (1 - r₁ ^ 4)| ≤ 10 * Real.sqrt δ := by
    have hnn_b1 : 0 ≤ r₁ * Real.sqrt (1 - r₁ ^ 4) := by positivity
    have hnn_b2 : 0 ≤ r₂ * Real.sqrt (1 - r₂ ^ 4) := by positivity
    rw [abs_le]; constructor <;> linarith [hfi_end1.1, hfi_end1.2, hfi_end2.1, hfi_end2.2, hr1_le, h1mr2_le, hbdry1, hbdry2]
  have h1 := abs_sub
    ((2 / Real.pi) * (∫ u in (0 : ℝ)..a₂, angProfile δ u) +
     (2 / Real.pi) * (∫ u in b₁..(Real.pi / 2), angProfile δ u))
    ((1 / Real.pi) * (3 * (∫ t in (0 : ℝ)..r₁, fiKernel t) + 3 * (∫ t in r₂..1, fiKernel t) +
      r₂ * Real.sqrt (1 - r₂ ^ 4) - r₁ * Real.sqrt (1 - r₁ ^ 4)))
  have h2 := abs_add_le
    ((2 / Real.pi) * (∫ u in (0 : ℝ)..a₂, angProfile δ u))
    ((2 / Real.pi) * (∫ u in b₁..(Real.pi / 2), angProfile δ u))
  simp_rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)] at h2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)] at h1
  have ha1 : (2 / Real.pi) * |∫ u in (0 : ℝ)..a₂, angProfile δ u| ≤ 2 * Real.sqrt δ := by
    calc (2 / Real.pi) * |∫ u in (0 : ℝ)..a₂, angProfile δ u|
        ≤ 1 * (2 * Real.sqrt δ) := mul_le_mul h2pi_le1 hbound_end1 (abs_nonneg _) zero_le_one
      _ = 2 * Real.sqrt δ := one_mul _
  have ha2 : (2 / Real.pi) * |∫ u in b₁..(Real.pi / 2), angProfile δ u| ≤ Real.sqrt δ := by
    calc (2 / Real.pi) * |∫ u in b₁..(Real.pi / 2), angProfile δ u|
        ≤ 1 * (Real.sqrt δ) := mul_le_mul h2pi_le1 hbound_end2 (abs_nonneg _) zero_le_one
      _ = Real.sqrt δ := one_mul _
  have ha3 : (1 / Real.pi) * |3 * (∫ t in (0 : ℝ)..r₁, fiKernel t) + 3 * (∫ t in r₂..1, fiKernel t) +
      r₂ * Real.sqrt (1 - r₂ ^ 4) - r₁ * Real.sqrt (1 - r₁ ^ 4)| ≤ 9 * Real.sqrt δ := by
    calc _ ≤ (1 / 3) * (10 * Real.sqrt δ) := mul_le_mul h1pi_le13 htail_abs (abs_nonneg _) (by norm_num)
      _ ≤ 9 * Real.sqrt δ := by linarith [Real.sqrt_nonneg δ]
  linarith

/-- Pointwise comparison between sharp cutoff `sharpAngDensity δ θ` and `angProfile δ θ` on `(0, π/2)`. -/
lemma abs_sharp_sub_angProfile_le {δ θ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    |sharpAngDensity δ θ - angProfile δ θ| ≤
      if (Real.arcsin δ ≤ θ ∧ θ ≤ Real.arcsin (2 * δ)) ∨ (Real.pi / 2 - δ ≤ θ ∧ θ ≤ Real.pi / 2)
      then 1 / (2 * Real.sqrt δ) else 0 := by
  have hb := arcsin_bounds_of_le hδ0 hδ16
  rw [angProfile_eq_core hθ0.le hθ1]
  have hcore_bd := angProfileCore_nonneg_and_le (u := θ) hδ0 hδ16
  have hsharp_bd : 0 ≤ sharpAngDensity δ θ ∧ sharpAngDensity δ θ ≤ 1 / (2 * Real.sqrt δ) := by
    unfold sharpAngDensity
    split_ifs with h
    · exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
        (by linarith [Real.sqrt_le_sqrt h])⟩
    · exact ⟨le_rfl, by positivity⟩
  split_ifs with hsec
  · rw [abs_le]; constructor <;> linarith [hcore_bd.1, hcore_bd.2, hsharp_bd.1, hsharp_bd.2]
  · push Not at hsec
    rcases hsec with ⟨hnot1, hnot2⟩
    -- Either `θ < arcsin δ` (both are 0!) or `arcsin(2δ) < θ < π/2 - δ` (both equal `1 / (2 √(sin θ))`!)
    by_cases hlt1 : θ < Real.arcsin δ
    · have hsin_lt : Real.sin θ < δ := by
        have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [hb.2.1, hb.2.2.2.1]) hlt1
        rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
      have hs0 : sharpAngDensity δ θ = 0 := by unfold sharpAngDensity; rw [if_neg (by linarith)]
      have hc0 : angProfileCore δ θ = 0 := by unfold angProfileCore; dsimp only; rw [if_pos hlt1.le]
      rw [hs0, hc0, sub_self, abs_zero]
    · have hge_a1 : Real.arcsin δ ≤ θ := le_of_not_gt hlt1
      have hgt_a2 : Real.arcsin (2 * δ) < θ := hnot1 hge_a1
      have hlt_b1 : θ < Real.pi / 2 - δ := by
        by_contra hge
        have hle := hnot2 (le_of_not_gt hge)
        linarith
      have hsin_ge : δ ≤ Real.sin θ := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hb.1]) hθ1.le hge_a1
        rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
      have hs : sharpAngDensity δ θ = 1 / (2 * Real.sqrt (Real.sin θ)) := by
        unfold sharpAngDensity; rw [if_pos hsin_ge]
      have hc : angProfileCore δ θ = 1 / (2 * Real.sqrt (Real.sin θ)) := by
        unfold angProfileCore; dsimp only
        rw [if_neg (by linarith [hb.2.1]), if_neg (by linarith), if_pos hlt_b1.le]
      rw [hs, hc, sub_self, abs_zero]

/-! ### Section 3: Elementary 2D Sector Lattice Point Count -/

private lemma card_int_in_interval_le (c r : ℝ) (hr : 0 ≤ r) :
    ((Finset.Icc (⌈c - r⌉ : ℤ) (⌊c + r⌋ : ℤ)).card : ℝ) ≤ 2 * r + 1 := by
  by_cases hemp : ⌈c - r⌉ ≤ ⌊c + r⌋
  · rw [Int.card_Icc]
    have h1 : (⌊c + r⌋ + 1 - ⌈c - r⌉).toNat = ((⌊c + r⌋ + 1 - ⌈c - r⌉ : ℤ) : ℝ) := by
      have : 0 ≤ ⌊c + r⌋ + 1 - ⌈c - r⌉ := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    have h2 : ((⌊c + r⌋ + 1 - ⌈c - r⌉ : ℤ) : ℝ) ≤ 2 * r + 1 := by
      push_cast
      linarith [Int.floor_le (c + r), Int.le_ceil (c - r)]
    linarith
  · have : Finset.Icc (⌈c - r⌉ : ℤ) (⌊c + r⌋ : ℤ) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    rw [this, Finset.card_empty]; simp; linarith

private lemma gtoC_re (z : GaussianInt) : ((z : ℂ)).re = (z.re : ℝ) := by simp

private lemma gtoC_im (z : GaussianInt) : ((z : ℂ)).im = (z.im : ℝ) := by simp

/-- **Elementary Rotated-Coordinate Sector Lattice Bound**:
for any nonzero `w ∈ ℤ[i]`, any `1 ≤ D₁`, and any angular interval `[α₁, α₂] ⊆ (0, π/2)` of width
`W = α₂ - α₁` with `0 < W ≤ π/4`, the number of `z ∈ gBoxAll D₀ D₁` with `IsCompPair w z` and
`arg(w * z) ∈ [α₁, α₂]` is at most `4 * W * D₁ + 6 * √D₁ + 2`. -/
theorem card_gBoxAll_sector_le {D₀ D₁ : ℕ} (hD₁ : 1 ≤ D₁) {w : GaussianInt} (hw : w ≠ 0)
    {α₁ α₂ : ℝ} (hα1 : 0 < α₁) (hα2 : α₂ ≤ Real.pi / 2) (hW_pos : 0 < α₂ - α₁)
    (hW_le : α₂ - α₁ ≤ Real.pi / 4) :
    (((gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
        α₁ ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
        Complex.arg ((w * z : GaussianInt) : ℂ) ≤ α₂)).card : ℝ) ≤
      4 * (α₂ - α₁) * (D₁ : ℝ) + 6 * Real.sqrt (D₁ : ℝ) + 2 := by
  set W : ℝ := α₂ - α₁
  set θ₀ : ℝ := (α₁ + α₂) / 2 - Complex.arg (w : ℂ)
  set R : ℝ := Real.sqrt (D₁ : ℝ)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast hD₁)
  -- For any `z` in the filtered set, the transverse coordinate `-z.re * sin θ₀ + z.im * cos θ₀`
  -- has absolute value at most `(W / 2) * R`!
  have htrans : ∀ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
      α₁ ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
      Complex.arg ((w * z : GaussianInt) : ℂ) ≤ α₂),
      |-(z.re : ℝ) * Real.sin θ₀ + (z.im : ℝ) * Real.cos θ₀| ≤ (W / 2) * R ∧
      |((z.re : ℝ))| ≤ R ∧ |((z.im : ℝ))| ≤ R := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_box, hpair, harg_lo, harg_hi⟩
    rcases mem_gBoxAll_iff.mp hz_box with ⟨_, _, _, hz_hi⟩
    have hz_norm_le : (z.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz_hi
    have hzc_norm : ‖(z : ℂ)‖ ≤ R := by
      have h1 : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gnorm_eq, gtoC_re, gtoC_im]
        push_cast; ring
      have h2 : ‖(z : ℂ)‖ ^ 2 ≤ R ^ 2 := by rw [h1, Real.sq_sqrt (Nat.cast_nonneg D₁)]; exact hz_norm_le
      nlinarith [norm_nonneg (z : ℂ), hR_pos]
    have hre_le : |(z.re : ℝ)| ≤ R := by
      have h := Complex.abs_re_le_norm (z : ℂ)
      rw [gtoC_re] at h; exact h.trans hzc_norm
    have him_le : |(z.im : ℝ)| ≤ R := by
      have h := Complex.abs_im_le_norm (z : ℂ)
      rw [gtoC_im] at h; exact h.trans hzc_norm
    -- Rotate `(z : ℂ)` by `exp(-i * θ₀)`: its imaginary part is `-z.re * sin θ₀ + z.im * cos θ₀`!
    have hw_ne0_C : (w : ℂ) ≠ 0 := by
      intro h0; exact hw (by
        have hr := congrArg Complex.re h0; have hi := congrArg Complex.im h0
        rw [gtoC_re, Complex.zero_re] at hr; rw [gtoC_im, Complex.zero_im] at hi
        ext
        · change w.re = 0; exact_mod_cast hr
        · change w.im = 0; exact_mod_cast hi)
    have hwz_ne0_C : ((w * z : GaussianInt) : ℂ) ≠ 0 := by
      intro h0; have hr := congrArg Complex.re h0
      rw [gtoC_re, Complex.zero_re] at hr
      have : (w * z).re = 0 := by exact_mod_cast hr
      linarith [hpair.2.1]
    have hpolar_w : (w : ℂ) = (‖(w : ℂ)‖ : ℂ) * Complex.exp ((Complex.arg (w : ℂ) : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (w : ℂ)).symm
    have hpolar_wz : ((w * z : GaussianInt) : ℂ) =
        (‖((w * z : GaussianInt) : ℂ)‖ : ℂ) * Complex.exp ((Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have hnorm_wz : ‖((w * z : GaussianInt) : ℂ)‖ = ‖(w : ℂ)‖ * ‖(z : ℂ)‖ := by
      rw [GaussianInt.toComplex_mul, norm_mul]
    have hz_rot : (z : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I) =
        (‖(z : ℂ)‖ : ℂ) * Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2 : ℝ) : ℂ) * Complex.I) := by
      have hmul_eq : (w : ℂ) * ((z : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I)) =
          (w : ℂ) * ((‖(z : ℂ)‖ : ℂ) *
            Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2 : ℝ) : ℂ) * Complex.I)) := by
        calc (w : ℂ) * ((z : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I))
            = ((w * z : GaussianInt) : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
              rw [GaussianInt.toComplex_mul, mul_assoc]
          _ = (‖((w * z : GaussianInt) : ℂ)‖ : ℂ) *
                Complex.exp ((Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ) * Complex.I) *
                Complex.exp (-(θ₀ : ℂ) * Complex.I) := by rw [← hpolar_wz]
          _ = (‖(w : ℂ)‖ : ℂ) * (‖(z : ℂ)‖ : ℂ) *
                Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - θ₀ : ℝ) : ℂ) * Complex.I) := by
              rw [hnorm_wz, Complex.ofReal_mul, mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          _ = ((‖(w : ℂ)‖ : ℂ) * Complex.exp ((Complex.arg (w : ℂ) : ℂ) * Complex.I)) *
                ((‖(z : ℂ)‖ : ℂ) *
                  Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2 : ℝ) : ℂ) * Complex.I)) := by
              have hexp : Complex.exp ((Complex.arg (w : ℂ) : ℂ) * Complex.I) *
                  Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2 : ℝ) : ℂ) * Complex.I) =
                  Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - θ₀ : ℝ) : ℂ) * Complex.I) := by
                rw [← Complex.exp_add]; congr 1; dsimp only [θ₀]; push_cast; ring
              rw [← hexp]; ring
          _ = (w : ℂ) * ((‖(z : ℂ)‖ : ℂ) *
                Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2 : ℝ) : ℂ) * Complex.I)) := by
              rw [← hpolar_w]
      exact mul_left_cancel₀ hw_ne0_C hmul_eq
    have him_eq : -(z.re : ℝ) * Real.sin θ₀ + (z.im : ℝ) * Real.cos θ₀ =
        ‖(z : ℂ)‖ * Real.sin (Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2) := by
      have him := congrArg Complex.im hz_rot
      have hL : ((z : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I)).im =
          -(z.re : ℝ) * Real.sin θ₀ + (z.im : ℝ) * Real.cos θ₀ := by
        have he : -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, gtoC_re, gtoC_im]
        simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg,
          Complex.neg_re, Complex.neg_im]
        ring
      have hR : ((‖(z : ℂ)‖ : ℂ) *
          Complex.exp (((Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2 : ℝ) : ℂ) * Complex.I)).im =
          ‖(z : ℂ)‖ * Real.sin (Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2) := by
        set φ : ℝ := Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2
        rw [Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_cos φ, ← Complex.ofReal_sin φ]
        simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hL, hR] at him
      exact him
    have hdiff_abs : |Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2| ≤ W / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hsin_le : |Real.sin (Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2)| ≤ W / 2 :=
      (Real.abs_sin_le_abs).trans hdiff_abs
    refine ⟨?_, hre_le, him_le⟩
    rw [him_eq, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc ‖(z : ℂ)‖ * |Real.sin (Complex.arg ((w * z : GaussianInt) : ℂ) - (α₁ + α₂) / 2)|
        ≤ R * (W / 2) := mul_le_mul hzc_norm hsin_le (abs_nonneg _) hR_pos.le
      _ = (W / 2) * R := mul_comm _ _
  -- Either `|cos θ₀| ≥ 1 / √2` or `|sin θ₀| ≥ 1 / √2` (since `cos² + sin² = 1`!)
  set F := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
    α₁ ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
    Complex.arg ((w * z : GaussianInt) : ℂ) ≤ α₂)
  have htrig_max : (1 / 2 : ℝ) ≤ |Real.cos θ₀| ∨ (1 / 2 : ℝ) ≤ |Real.sin θ₀| := by
    by_contra h
    push Not at h
    have h1 : Real.cos θ₀ ^ 2 < 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos θ₀)]
    have h2 : Real.sin θ₀ ^ 2 < 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin θ₀)]
    linarith [Real.sin_sq_add_cos_sq θ₀]
  have hR_int : ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).card : ℝ) ≤ 2 * R + 1 := by
    have h1 := card_int_in_interval_le 0 R hR_pos.le
    simpa only [zero_sub, zero_add] using h1
  rcases htrig_max with hcos | hsin
  · -- Fix `a = z.re ∈ [⌈-R⌉, ⌊R⌋]`, count `b = z.im` in `[a * tan θ₀ - (W/2)R/|cos θ₀|, ...]`
    set rad : ℝ := (W / 2) * R / |Real.cos θ₀|
    have hrad_le : rad ≤ W * R := by
      dsimp only [rad]
      rw [div_le_iff₀ (by linarith)]
      have hWR : 0 < W * R := mul_pos hW_pos hR_pos
      nlinarith [hWR, hcos]
    let B (a : ℤ) : Finset ℤ := Finset.Icc ⌈(a : ℝ) * (Real.sin θ₀ / Real.cos θ₀) - rad⌉
      ⌊(a : ℝ) * (Real.sin θ₀ / Real.cos θ₀) + rad⌋
    have hsub : F ⊆ ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).sigma B).image (fun p => (⟨p.1, p.2⟩ : GaussianInt)) := by
      intro z hz
      obtain ⟨htr, hre, _⟩ := htrans z hz
      rw [Finset.mem_image]
      refine ⟨⟨z.re, z.im⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, by cases z; rfl⟩
      · exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp hre).1, Int.le_floor.mpr (abs_le.mp hre).2⟩
      · dsimp only [B]
        have hcos_ne : Real.cos θ₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hcos; linarith
        have hdist : |(z.im : ℝ) - (z.re : ℝ) * (Real.sin θ₀ / Real.cos θ₀)| ≤ rad := by
          have heq : -(z.re : ℝ) * Real.sin θ₀ + (z.im : ℝ) * Real.cos θ₀ =
              ((z.im : ℝ) - (z.re : ℝ) * (Real.sin θ₀ / Real.cos θ₀)) * Real.cos θ₀ := by
            field_simp [hcos_ne]; ring
          rw [heq, abs_mul] at htr
          dsimp only [rad]
          rw [le_div_iff₀ (by linarith)]
          exact htr
        exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith [(abs_le.mp hdist).1]),
          Int.le_floor.mpr (by linarith [(abs_le.mp hdist).2])⟩
    have hcard_le : (F.card : ℝ) ≤ (2 * R + 1) * (2 * W * R + 1) := by
      have h1 : F.card ≤ ∑ a ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), (B a).card := by
        calc F.card ≤ (((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).sigma B).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).sigma B).card := Finset.card_image_le
          _ = ∑ a ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), (B a).card := Finset.card_sigma _ _
      have h1R : (F.card : ℝ) ≤ ∑ a ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), ((B a).card : ℝ) := by exact_mod_cast h1
      calc (F.card : ℝ) ≤ ∑ _a ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), (2 * W * R + 1) := by
            refine h1R.trans (Finset.sum_le_sum fun a _ => ?_)
            have hba := card_int_in_interval_le ((a : ℝ) * (Real.sin θ₀ / Real.cos θ₀)) rad (by positivity)
            linarith
        _ = ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).card : ℝ) * (2 * W * R + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * R + 1) * (2 * W * R + 1) := mul_le_mul_of_nonneg_right hR_int (by positivity)
    have hR2 : R * R = (D₁ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D₁)
    have hW1 : W ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith [hR_pos, hW_pos, hR2, hW1]
  · -- Fix `b = z.im ∈ [⌈-R⌉, ⌊R⌋]`, count `a = z.re` in `[b * cot θ₀ - rad, b * cot θ₀ + rad]`
    set rad : ℝ := (W / 2) * R / |Real.sin θ₀|
    have hrad_le : rad ≤ W * R := by
      dsimp only [rad]
      rw [div_le_iff₀ (by linarith)]
      have hWR : 0 < W * R := mul_pos hW_pos hR_pos
      nlinarith [hWR, hsin]
    let A (b : ℤ) : Finset ℤ := Finset.Icc ⌈(b : ℝ) * (Real.cos θ₀ / Real.sin θ₀) - rad⌉
      ⌊(b : ℝ) * (Real.cos θ₀ / Real.sin θ₀) + rad⌋
    have hsub : F ⊆ ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).sigma A).image (fun p => (⟨p.2, p.1⟩ : GaussianInt)) := by
      intro z hz
      obtain ⟨htr, _, him⟩ := htrans z hz
      rw [Finset.mem_image]
      refine ⟨⟨z.im, z.re⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, by cases z; rfl⟩
      · exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp him).1, Int.le_floor.mpr (abs_le.mp him).2⟩
      · dsimp only [A]
        have hsin_ne : Real.sin θ₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hsin; linarith
        have hdist : |(z.re : ℝ) - (z.im : ℝ) * (Real.cos θ₀ / Real.sin θ₀)| ≤ rad := by
          have heq : -(z.re : ℝ) * Real.sin θ₀ + (z.im : ℝ) * Real.cos θ₀ =
              -((z.re : ℝ) - (z.im : ℝ) * (Real.cos θ₀ / Real.sin θ₀)) * Real.sin θ₀ := by
            field_simp [hsin_ne]; ring
          rw [heq, abs_mul, abs_neg] at htr
          dsimp only [rad]
          rw [le_div_iff₀ (by linarith)]
          exact htr
        exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith [(abs_le.mp hdist).1]),
          Int.le_floor.mpr (by linarith [(abs_le.mp hdist).2])⟩
    have hcard_le : (F.card : ℝ) ≤ (2 * R + 1) * (2 * W * R + 1) := by
      have h1 : F.card ≤ ∑ b ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), (A b).card := by
        calc F.card ≤ (((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).sigma A).image (fun p => (⟨p.2, p.1⟩ : GaussianInt))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).sigma A).card := Finset.card_image_le
          _ = ∑ b ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), (A b).card := Finset.card_sigma _ _
      have h1R : (F.card : ℝ) ≤ ∑ b ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), ((A b).card : ℝ) := by exact_mod_cast h1
      calc (F.card : ℝ) ≤ ∑ _b ∈ Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ), (2 * W * R + 1) := by
            refine h1R.trans (Finset.sum_le_sum fun b _ => ?_)
            have hba := card_int_in_interval_le ((b : ℝ) * (Real.cos θ₀ / Real.sin θ₀)) rad (by positivity)
            linarith
        _ = ((Finset.Icc (⌈-R⌉ : ℤ) (⌊R⌋ : ℤ)).card : ℝ) * (2 * W * R + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * R + 1) * (2 * W * R + 1) := mul_le_mul_of_nonneg_right hR_int (by positivity)
    have hR2 : R * R = (D₁ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D₁)
    have hW1 : W ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith [hR_pos, hW_pos, hR2, hW1]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
