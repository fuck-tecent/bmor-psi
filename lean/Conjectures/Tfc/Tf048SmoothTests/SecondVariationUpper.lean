import Mathlib
import Conjectures.Tfc.Tf048SmoothTests.Reduction

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF048Smooth

/-! ### Part 1: Elementary 1D inequalities and second-order limit -/

private lemma rpow_three_halves_add_le {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ ((3 : ℝ) / 2) ≤ 1 + (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3 := by
  have h1u : 0 ≤ 1 + u := by linarith
  have hrhs : 0 ≤ 1 + (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3 := by positivity
  have hsq : ((1 + u) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + u) ^ 3 := by
    rw [← Real.rpow_natCast ((1 + u) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul h1u,
      show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℝ) by norm_num, Real.rpow_ofNat]
  have hineq : (1 + u) ^ 3 ≤ (1 + (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3) ^ 2 := by
    have hdiff : (1 + (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3) ^ 2 - (1 + u) ^ 3 =
        (17 / 8 : ℝ) * u ^ 3 + (201 / 64 : ℝ) * u ^ 4 + (3 / 4 : ℝ) * u ^ 5 + u ^ 6 := by ring
    have hpos : 0 ≤ (17 / 8 : ℝ) * u ^ 3 + (201 / 64 : ℝ) * u ^ 4 + (3 / 4 : ℝ) * u ^ 5 + u ^ 6 := by
      positivity
    linarith
  nlinarith [sq_nonneg ((1 + u) ^ ((3 : ℝ) / 2) - (1 + (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3)),
    Real.rpow_nonneg h1u ((3 : ℝ) / 2)]

private lemma rpow_three_halves_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - u) ^ ((3 : ℝ) / 2) ≤ 1 - (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3 := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hrhs : 0 ≤ 1 - (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3 := by nlinarith
  have hsq : ((1 - u) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - u) ^ 3 := by
    rw [← Real.rpow_natCast ((1 - u) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul h1u,
      show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℝ) by norm_num, Real.rpow_ofNat]
  have hineq : (1 - u) ^ 3 ≤ (1 - (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3) ^ 2 := by
    have hdiff : (1 - (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3) ^ 2 - (1 - u) ^ 3 =
        u ^ 3 * (15 / 8 - (183 / 64 : ℝ) * u + (3 / 4 : ℝ) * u ^ 2 + u ^ 3) := by ring
    have hfac : 0 ≤ 15 / 8 - (183 / 64 : ℝ) * u + (3 / 4 : ℝ) * u ^ 2 + u ^ 3 := by nlinarith
    have hpos : 0 ≤ u ^ 3 * (15 / 8 - (183 / 64 : ℝ) * u + (3 / 4 : ℝ) * u ^ 2 + u ^ 3) :=
      mul_nonneg (pow_nonneg hu0 3) hfac
    linarith
  nlinarith [sq_nonneg ((1 - u) ^ ((3 : ℝ) / 2) - (1 - (3 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 + u ^ 3)),
    Real.rpow_nonneg h1u ((3 : ℝ) / 2)]

private lemma tendsto_second_diff_of_hasDerivAt {φ φ' : ℝ → ℝ} {L : ℝ}
    (hφ0 : φ 0 = 2) (hφ'0 : φ' 0 = 0)
    (hderiv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t)
    (hderiv2 : HasDerivAt φ' L 0) :
    Tendsto (fun t : ℝ => (φ t - 2) / t ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hderiv
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv2)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope ε hε))
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht_dist ht_pos => ?_⟩)
  have ht0 : 0 < t := mem_Ioi.mp ht_pos
  have ht_lt1 : t < δ₁ := by
    have : |t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using ht_dist
    rw [abs_of_pos ht0] at this
    exact lt_of_lt_of_le this (min_le_left _ _)
  have ht_lt2 : t < δ₂ := by
    have : |t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using ht_dist
    rw [abs_of_pos ht0] at this
    exact lt_of_lt_of_le this (min_le_right _ _)
  let g : ℝ → ℝ := fun s => φ s - 2 - (L / 2) * s ^ 2
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (φ' s - L * s) s := by
    intro s hs
    have hs_dist : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt1
    have h1 : HasDerivAt φ (φ' s) s := hδ₁ hs_dist
    have h2 : HasDerivAt (fun r : ℝ => (L / 2) * r ^ 2) (L * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (L / 2))
      convert this using 1
      ring
    have h12 : HasDerivAt (fun s => φ s - 2) (φ' s) s := h1.sub_const 2
    exact h12.sub h2
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_diff : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g (φ' s - L * s) s :=
    fun s hs => hg_deriv s (Ioo_subset_Icc_self hs)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun s => φ' s - L * s) ht0 hg_cont hg_diff
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt : c < t := hc_mem.2
  have hc_dist : dist c 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    exact hc_lt.trans ht_lt2
  have hc_bound := hδ₂ hc_dist hc_pos.ne'
  rw [Real.dist_eq, smul_eq_mul, zero_add, hφ'0, sub_zero] at hc_bound
  have hc_est : |φ' c - L * c| < ε * c := by
    have h1 : |c⁻¹ * φ' c - L| * c < ε * c := mul_lt_mul_of_pos_right hc_bound hc_pos
    have h2 : |c⁻¹ * φ' c - L| * c = |φ' c - L * c| := by
      calc |c⁻¹ * φ' c - L| * c = |c⁻¹ * φ' c - L| * |c| := by rw [abs_of_pos hc_pos]
      _ = |(c⁻¹ * φ' c - L) * c| := (abs_mul _ _).symm
      _ = |φ' c - L * c| := by congr 1; field_simp [hc_pos.ne']
    linarith
  have hg0 : g 0 = 0 := by simp [g, hφ0]
  have hgt : g t = (φ' c - L * c) * t := by
    rw [hg0, sub_zero, sub_zero] at hc_eq
    have := (eq_div_iff ht0.ne').mp hc_eq
    linarith
  rw [Real.dist_eq]
  have hrewrite : (φ t - 2) / t ^ 2 - L / 2 = g t / t ^ 2 := by
    dsimp only [g]
    field_simp [ht0.ne']
  rw [hrewrite, hgt, abs_div, abs_of_pos (sq_pos_of_pos ht0), abs_mul, abs_of_pos ht0]
  have hnum : |φ' c - L * c| * t < ε * t ^ 2 := by
    calc
      |φ' c - L * c| * t < (ε * c) * t := mul_lt_mul_of_pos_right hc_est ht0
      _ < (ε * t) * t := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc_lt hε) ht0
      _ = ε * t ^ 2 := by ring
  exact (div_lt_iff₀ (sq_pos_of_pos ht0)).mpr hnum

private lemma hasDerivAt_poly_rpow (e x p₂ p₃ : ℝ) :
    let a : ℝ → ℝ := fun t => 1 + t * x + t ^ 2 * p₂ + t ^ 3 * p₃
    let a' : ℝ → ℝ := fun t => x + 2 * t * p₂ + 3 * t ^ 2 * p₃
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (a s) ^ e) (e * (a t) ^ (e - 1) * a' t) t := by
  intro a a'
  have ha_cont : Continuous a := by
    unfold a; fun_prop
  have ha0 : 0 < a 0 := by simp [a]
  filter_upwards [ha_cont.continuousAt.eventually (Ioi_mem_nhds ha0)] with t ht
  have hda : HasDerivAt a (a' t) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s * x) x t := by
      simpa using ((hasDerivAt_id t).mul_const x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * p₂) (2 * t * p₂) t := by
      convert (hasDerivAt_pow 2 t).mul_const p₂ using 1; norm_num
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 * p₃) (3 * t ^ 2 * p₃) t := by
      convert (hasDerivAt_pow 3 t).mul_const p₃ using 1
    have h12 : HasDerivAt (fun s : ℝ => 1 + s * x + s ^ 2 * p₂) (x + 2 * t * p₂) t := h1.add h2
    have h123 : HasDerivAt (fun s : ℝ => 1 + s * x + s ^ 2 * p₂ + s ^ 3 * p₃)
        (x + 2 * t * p₂ + 3 * t ^ 2 * p₃) t := h12.add h3
    exact h123
  have hdr := hda.rpow_const (p := e) (Or.inl ht.ne')
  convert hdr using 1
  ring

private lemma tendsto_symm_poly_rpow_second_diff (eA eB x y p₂ p₃ q₂ q₃ : ℝ) :
    let ap : ℝ → ℝ := fun t => 1 + t * x + t ^ 2 * p₂ + t ^ 3 * p₃
    let am : ℝ → ℝ := fun t => 1 - t * x + t ^ 2 * p₂ + t ^ 3 * p₃
    let bp : ℝ → ℝ := fun t => 1 + t * y + t ^ 2 * q₂ + t ^ 3 * q₃
    let bm : ℝ → ℝ := fun t => 1 - t * y + t ^ 2 * q₂ + t ^ 3 * q₃
    let φ : ℝ → ℝ := fun t => (ap t) ^ eA * (bp t) ^ eB + (am t) ^ eA * (bm t) ^ eB
    Tendsto (fun t : ℝ => (φ t - 2) / t ^ 2) (𝓝[>] 0)
      (𝓝 (2 * (eA * p₂ + eB * q₂) + (eA * x + eB * y) ^ 2 - eA * x ^ 2 - eB * y ^ 2)) := by
  intro ap am bp bm φ
  let ap' : ℝ → ℝ := fun t => x + 2 * t * p₂ + 3 * t ^ 2 * p₃
  let am' : ℝ → ℝ := fun t => -x + 2 * t * p₂ + 3 * t ^ 2 * p₃
  let bp' : ℝ → ℝ := fun t => y + 2 * t * q₂ + 3 * t ^ 2 * q₃
  let bm' : ℝ → ℝ := fun t => -y + 2 * t * q₂ + 3 * t ^ 2 * q₃
  let ψp' : ℝ → ℝ := fun t =>
    eA * (ap t) ^ (eA - 1) * ap' t * (bp t) ^ eB + (ap t) ^ eA * (eB * (bp t) ^ (eB - 1) * bp' t)
  let ψm' : ℝ → ℝ := fun t =>
    eA * (am t) ^ (eA - 1) * am' t * (bm t) ^ eB + (am t) ^ eA * (eB * (bm t) ^ (eB - 1) * bm' t)
  let φ' : ℝ → ℝ := fun t => ψp' t + ψm' t
  have hderiv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t := by
    have h1 := hasDerivAt_poly_rpow eA x p₂ p₃
    have h2 := hasDerivAt_poly_rpow eB y q₂ q₃
    have h3 := hasDerivAt_poly_rpow eA (-x) p₂ p₃
    have h4 := hasDerivAt_poly_rpow eB (-y) q₂ q₃
    filter_upwards [h1, h2, h3, h4] with t h1t h2t h3t h4t
    have ham_eq : (fun s => (1 + s * (-x) + s ^ 2 * p₂ + s ^ 3 * p₃) ^ eA) = fun s => (am s) ^ eA := by
      funext s; simp only [am, mul_neg, sub_eq_add_neg]
    have hbm_eq : (fun s => (1 + s * (-y) + s ^ 2 * q₂ + s ^ 3 * q₃) ^ eB) = fun s => (bm s) ^ eB := by
      funext s; simp only [bm, mul_neg, sub_eq_add_neg]
    rw [ham_eq] at h3t
    rw [hbm_eq] at h4t
    have h3t' : HasDerivAt (fun s => (am s) ^ eA) (eA * (am t) ^ (eA - 1) * am' t) t := by
      convert h3t using 1; simp only [am, am', mul_neg, sub_eq_add_neg]
    have h4t' : HasDerivAt (fun s => (bm s) ^ eB) (eB * (bm t) ^ (eB - 1) * bm' t) t := by
      convert h4t using 1; simp only [bm, bm', mul_neg, sub_eq_add_neg]
    have hp := h1t.mul h2t
    have hm := h3t'.mul h4t'
    exact hp.add hm
  have hderiv2_piece : ∀ (u v : ℝ),
      let a : ℝ → ℝ := fun t => 1 + t * u + t ^ 2 * p₂ + t ^ 3 * p₃
      let a' : ℝ → ℝ := fun t => u + 2 * t * p₂ + 3 * t ^ 2 * p₃
      let b : ℝ → ℝ := fun t => 1 + t * v + t ^ 2 * q₂ + t ^ 3 * q₃
      let b' : ℝ → ℝ := fun t => v + 2 * t * q₂ + 3 * t ^ 2 * q₃
      HasDerivAt
        (fun t => eA * (a t) ^ (eA - 1) * a' t * (b t) ^ eB +
          (a t) ^ eA * (eB * (b t) ^ (eB - 1) * b' t))
        (2 * (eA * p₂ + eB * q₂) + (eA * u + eB * v) ^ 2 - eA * u ^ 2 - eB * v ^ 2) 0 := by
    intro u v a a' b b'
    have ha_d : HasDerivAt a u 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s * u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * p₂) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const p₂
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 * p₃) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).mul_const p₃
      have h12 : HasDerivAt (fun s : ℝ => 1 + s * u + s ^ 2 * p₂) (u + 0) 0 := h1.add h2
      have h123 : HasDerivAt (fun s : ℝ => 1 + s * u + s ^ 2 * p₂ + s ^ 3 * p₃) (u + 0 + 0) 0 := h12.add h3
      simpa [a] using h123
    have hb_d : HasDerivAt b v 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * q₂) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const q₂
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 * q₃) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).mul_const q₃
      have h12 : HasDerivAt (fun s : ℝ => 1 + s * v + s ^ 2 * q₂) (v + 0) 0 := h1.add h2
      have h123 : HasDerivAt (fun s : ℝ => 1 + s * v + s ^ 2 * q₂ + s ^ 3 * q₃) (v + 0 + 0) 0 := h12.add h3
      simpa [b] using h123
    have ha'_d : HasDerivAt a' (2 * p₂) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => u + 2 * s * p₂) (2 * p₂) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const p₂).const_add u
        simpa using this
      have h2 : HasDerivAt (fun s : ℝ => 3 * s ^ 2 * p₃) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul_const p₃
      have h12 : HasDerivAt (fun s : ℝ => u + 2 * s * p₂ + 3 * s ^ 2 * p₃) (2 * p₂ + 0) 0 := h1.add h2
      simpa [a'] using h12
    have hb'_d : HasDerivAt b' (2 * q₂) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => v + 2 * s * q₂) (2 * q₂) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const q₂).const_add v
        simpa using this
      have h2 : HasDerivAt (fun s : ℝ => 3 * s ^ 2 * q₃) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul_const q₃
      have h12 : HasDerivAt (fun s : ℝ => v + 2 * s * q₂ + 3 * s ^ 2 * q₃) (2 * q₂ + 0) 0 := h1.add h2
      simpa [b'] using h12
    have ha0 : a 0 = 1 := by simp [a]
    have hb0 : b 0 = 1 := by simp [b]
    have ha'0 : a' 0 = u := by simp [a']
    have hb'0 : b' 0 = v := by simp [b']
    have h_ae : HasDerivAt (fun t => (a t) ^ eA) (eA * u) 0 := by
      convert ha_d.rpow_const (p := eA) (Or.inl (by rw [ha0]; norm_num)) using 1
      rw [ha0, Real.one_rpow]; ring
    have h_ae1 : HasDerivAt (fun t => (a t) ^ (eA - 1)) ((eA - 1) * u) 0 := by
      convert ha_d.rpow_const (p := eA - 1) (Or.inl (by rw [ha0]; norm_num)) using 1
      rw [ha0, Real.one_rpow]; ring
    have h_be : HasDerivAt (fun t => (b t) ^ eB) (eB * v) 0 := by
      convert hb_d.rpow_const (p := eB) (Or.inl (by rw [hb0]; norm_num)) using 1
      rw [hb0, Real.one_rpow]; ring
    have h_be1 : HasDerivAt (fun t => (b t) ^ (eB - 1)) ((eB - 1) * v) 0 := by
      convert hb_d.rpow_const (p := eB - 1) (Or.inl (by rw [hb0]; norm_num)) using 1
      rw [hb0, Real.one_rpow]; ring
    have ht1 : HasDerivAt (fun t => eA * (a t) ^ (eA - 1) * a' t * (b t) ^ eB)
        (((eA * ((eA - 1) * u)) * u + eA * 1 * (2 * p₂)) * 1 + (eA * 1 * u) * (eB * v)) 0 := by
      have h12 := (h_ae1.const_mul eA).mul ha'_d
      have h123 := h12.mul h_be
      convert h123 using 1
      simp only [Pi.mul_apply, ha0, hb0, ha'0, Real.one_rpow]
    have ht2 : HasDerivAt (fun t => (a t) ^ eA * (eB * (b t) ^ (eB - 1) * b' t))
        ((eA * u) * (eB * 1 * v) + 1 * ((eB * ((eB - 1) * v)) * v + eB * 1 * (2 * q₂))) 0 := by
      have h12 := (h_be1.const_mul eB).mul hb'_d
      have h123 := h_ae.mul h12
      convert h123 using 1
      simp only [Pi.mul_apply, ha0, hb0, hb'0, Real.one_rpow]
    convert ht1.add ht2 using 1
    ring
  have hderiv2 : HasDerivAt φ'
      (2 * (2 * (eA * p₂ + eB * q₂) + (eA * x + eB * y) ^ 2 - eA * x ^ 2 - eB * y ^ 2)) 0 := by
    have hp := hderiv2_piece x y
    have hm := hderiv2_piece (-x) (-y)
    have hm' : HasDerivAt ψm'
        (2 * (eA * p₂ + eB * q₂) + (eA * x + eB * y) ^ 2 - eA * x ^ 2 - eB * y ^ 2) 0 := by
      have hfun : (fun t => eA * (1 + t * (-x) + t ^ 2 * p₂ + t ^ 3 * p₃) ^ (eA - 1) *
            (-x + 2 * t * p₂ + 3 * t ^ 2 * p₃) * (1 + t * (-y) + t ^ 2 * q₂ + t ^ 3 * q₃) ^ eB +
          (1 + t * (-x) + t ^ 2 * p₂ + t ^ 3 * p₃) ^ eA *
            (eB * (1 + t * (-y) + t ^ 2 * q₂ + t ^ 3 * q₃) ^ (eB - 1) *
              (-y + 2 * t * q₂ + 3 * t ^ 2 * q₃))) = ψm' := by
        funext t; simp only [ψm', am, bm, am', bm', mul_neg, sub_eq_add_neg]
      have hm_eq : HasDerivAt ψm'
          (2 * (eA * p₂ + eB * q₂) + (eA * -x + eB * -y) ^ 2 - eA * (-x) ^ 2 - eB * (-y) ^ 2) 0 := by
        simpa only [hfun] using hm
      convert hm_eq using 1; ring
    convert hp.add hm' using 1; ring
  have hφ0 : φ 0 = 2 := by simp [φ, ap, am, bp, bm]; norm_num
  have hφ'0 : φ' 0 = 0 := by simp [φ', ψp', ψm', ap, am, bp, bm, ap', am', bp', bm']; ring
  simpa using tendsto_second_diff_of_hasDerivAt hφ0 hφ'0 hderiv hderiv2

/-! ### Part 2: Small-`α` threshold for `Cval ≤ 2`, `ρ ≤ 2`, and `α < N / 4` -/

private lemma exists_small_alpha_second_var {N : ℕ} (hN : 2 ≤ N) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ bound N (4 / 3) ∧ d₀ ≤ (N : ℝ) / 4 ∧
      ∀ α : ℝ, 0 < α → α < d₀ → ∀ u : X N → ℝ, actual N α (4 / 3) 4 u →
        Cval N α (4 / 3) 4 u ≤ 2 ∧ (∀ x : X N, TF046Ann.ρ (4 / 3) 4 u x ≤ 2) := by
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRpos : 0 < TF046Ann.R N := R_pos N
  let δ : ℝ := TF046Ann.R N / 8
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_lt : δ < TF046Ann.R N / 4 := by unfold δ; linarith
  obtain ⟨d₁, hd₁_pos, hd₁_le, hC_est⟩ := actual_Cval_tendsto hN hp hp2 hq (e := 1) zero_lt_one
  obtain ⟨d₂, hd₂_pos, -, hconc⟩ :=
    TF046.concentration N (4 / 3) 4 hN hp hp2 hq δ hδ_pos hδ_lt (1 / 2) (by norm_num)
  refine ⟨min d₁ (min d₂ ((N : ℝ) / 4)),
    lt_min hd₁_pos (lt_min hd₂_pos (by positivity)),
    (min_le_left _ _).trans hd₁_le,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro α hα hα_lt u hu
  have hα₁ : α < d₁ := lt_of_lt_of_le hα_lt (min_le_left _ _)
  have hα₂ : α < d₂ := lt_of_lt_of_le hα_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hC_le : Cval N α (4 / 3) 4 u ≤ 2 := by
    have h1 := (abs_lt.mp (hC_est α hα hα₁ u hu)).2
    linarith
  obtain ⟨hpeak, -, -⟩ := hconc α hα hα₂ u hu
  have hpeak' : |TF046Ann.ρ (4 / 3) 4 u 0 - 1| < 1 / 2 := hpeak
  have hρ_le2 : ∀ x : X N, TF046Ann.ρ (4 / 3) 4 u x ≤ 2 := by
    intro x
    have hmono := actual_rho_mono hN hp hp2 hq hu (x := 0) (y := x)
      (by rw [norm_zero]; exact norm_nonneg x)
    have h0 : TF046Ann.ρ (4 / 3) 4 u 0 < 3 / 2 := by
      have := (abs_lt.mp hpeak').2
      linarith
    linarith
  exact ⟨hC_le, hρ_le2⟩

/-! ### Part 3: Truncated second-variation inequality from `ground_quotient_bound` -/

set_option maxHeartbeats 800000 in
private lemma second_variation_truncated {N : ℕ} {α : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hαb : α < bound N (4 / 3))
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u)
    {h : X N → ℝ} {B : ℝ} (hh_meas : Measurable h) (hB : 0 ≤ B)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ B) :
    let ρ := TF046Ann.ρ (4 / 3) 4 u
    let g := fun x => ρ x * h x
    let params : Parameters := ⟨N, α, 4 / 3, 4⟩
    let eA := massExponent params
    let eB := localExponent params
    let C₀ := Cval N α (4 / 3) 4 u
    (∫ z : X N × X N, g z.1 * (K N α (z.1 - z.2) * g z.2) ∂(volume.prod volume)) ≤
      (∫ x : X N, (g x) ^ 2 / Wnorm N α (4 / 3) 4 u x) +
        (C₀ / 2) * (α / (N : ℝ)) *
          (eA * ((3 / 2 : ℝ) * ∫ x : X N, (ρ x) ^ ((1 : ℝ) / 2) * g x) ^ 2 +
            eB * ((3 : ℝ) * ∫ x : X N, (ρ x) ^ (2 : ℝ) * g x) ^ 2) := by
  intro ρ g params eA eB C₀
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb bound_le_N
  have hparams : params.IsAdmissible := admissible_of_lt_bound hN hp hq hα hαb
  have hg : IsGroundState params u :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
  obtain ⟨hs, -, hρ_unit_m, hρ_unit_n⟩ := actual_scale_length_pos hN hp hp2 hq hu
  have hρ_pos : ∀ x, 0 < ρ x := actual_rho_pos hN hp hp2 hq hu
  have hρ_cont : Continuous ρ := actual_rho_cont hN hp hp2 hq hu
  have hC₀_pos : 0 < C₀ := actual_Cval_pos hN hp hp2 hq hα hαb hu
  have hC₀_eq_I : interaction params (normalizedProfile params u) = C₀ :=
    (actual_Cval_eq_interaction hN hp hp2 hq hu).symm
  have hC₀_eq_Q : quotient params u = C₀ :=
    (actual_Cval_eq_quotient hN hp hp2 hq hα hαb hu).symm
  let w₁ : X N → ℝ := normalizedProfile params u
  have hw₁_adm : AdmissibleFunction params w₁ :=
    normalizedProfile_admissible hg.isAdmissible
      hg.isPohozaevCompetitor.1 hg.isPohozaevCompetitor.2.1
  have hw₁_eq : ∀ x, w₁ x = TF046Ann.scale 4 u * u (TF046Ann.length 4 u • x) :=
    TF046Ann.norm_eq hu.2.2.1
  have hw₁_pos : ∀ x, 0 < w₁ x := fun x => by
    rw [hw₁_eq x]; exact mul_pos hs (hu.2.2.1 _)
  have hw₁_cont : Continuous w₁ := by
    have heq : w₁ = fun x => TF046Ann.scale 4 u * u (TF046Ann.length 4 u • x) := funext hw₁_eq
    rw [heq]; exact continuous_const.mul (hu.2.1.comp (continuous_const_smul _))
  have hw₁_pow : ∀ x, (w₁ x) ^ (4 / 3 : ℝ) = ρ x := fun x => by
    rw [hw₁_eq x]; rfl
  have habsPow_w₁ : absPow (4 / 3) w₁ = ρ := by
    funext x; unfold absPow; rw [abs_of_pos (hw₁_pos x), hw₁_pow x]
  -- Integrability of ρ^(3/2) and ρ^3
  have hρ_m_int : Integrable (fun x : X N => (ρ x) ^ ((3 : ℝ) / 2)) volume := by
    have h2 : Integrable (fun x : X N => (w₁ x) ^ 2) volume := hw₁_adm.1.integrable_sq
    refine h2.congr (.of_forall fun x => ?_)
    dsimp only
    rw [← Real.rpow_natCast (w₁ x) 2, ← hw₁_pow x, ← Real.rpow_mul (hw₁_pos x).le]
    norm_num
  have hρ_n_int : Integrable (fun x : X N => (ρ x) ^ (3 : ℝ)) volume := by
    have h4 : Integrable (absPow 4 w₁) volume := hw₁_adm.localLq_integrable (by norm_num : (0 : ℝ) < 4)
    refine h4.congr (.of_forall fun x => ?_)
    dsimp only [absPow]
    rw [abs_of_pos (hw₁_pos x), ← hw₁_pow x, ← Real.rpow_mul (hw₁_pos x).le]
    norm_num
  have hρ_unit_m' : (∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2)) = 1 := by
    simpa only [show (2 : ℝ) / (4 / 3 : ℝ) = (3 : ℝ) / 2 by norm_num] using hρ_unit_m
  have hρ_unit_n' : (∫ x : X N, (ρ x) ^ (3 : ℝ)) = 1 := by
    simpa only [show (4 : ℝ) / (4 / 3 : ℝ) = (3 : ℝ) by norm_num] using hρ_unit_n
  -- Integrability of ρ^(3/2) * h^j and ρ^3 * h^j for j = 1, 2, 3
  have h_bdd : ∀ j : ℕ, Integrable (fun x : X N => (ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ j) volume ∧
      Integrable (fun x : X N => (ρ x) ^ (3 : ℝ) * (h x) ^ j) volume := by
    intro j
    have hj_meas : AEStronglyMeasurable (fun x : X N => (h x) ^ j) volume :=
      (hh_meas.pow_const j).aestronglyMeasurable
    have hj_le : ∀ᵐ x ∂volume, ‖(h x) ^ j‖ ≤ B ^ j := .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hh_nn x) j)]
      exact pow_le_pow_left₀ (hh_nn x) (hh_le x) j
    exact ⟨hρ_m_int.mul_bdd hj_meas hj_le, hρ_n_int.mul_bdd hj_meas hj_le⟩
  have h_bdd1_m : Integrable (fun x : X N => (ρ x) ^ ((3 : ℝ) / 2) * h x) volume := by
    simpa only [pow_one] using (h_bdd 1).1
  have h_bdd1_n : Integrable (fun x : X N => (ρ x) ^ (3 : ℝ) * h x) volume := by
    simpa only [pow_one] using (h_bdd 1).2
  -- Double Coulomb integrability
  let μ₂ : Measure (X N × X N) := volume.prod volume
  have hK_eq : rieszKernel N α = K N α := by
    funext x; unfold rieszKernel rieszKernelWithOrigin rieszConstant K TF046.riesz
    split_ifs <;> rfl
  have hK_nn : ∀ z : X N, 0 ≤ K N α z := fun z => TF046S.riesz_pos hα hαN z
  have hK_meas : Measurable (fun z : X N × X N => K N α (z.1 - z.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hρ_coulomb : Integrable (fun z : X N × X N => ρ z.1 * (K N α (z.1 - z.2) * ρ z.2)) μ₂ := by
    have hraw := hw₁_adm.coulomb_integrable hparams
    simpa only [habsPow_w₁, hK_eq, params, lebesgue, μ₂] using hraw
  have hg_meas : Measurable g := hρ_cont.measurable.mul hh_meas
  have hg_nn : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hρ_pos x).le (hh_nn x)
  have hg_le_Bρ : ∀ x, g x ≤ B * ρ x := fun x => by
    dsimp only [g]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hh_le x) (hρ_pos x).le
  have hdom_coulomb : ∀ {a b : X N → ℝ} {Ca Cb : ℝ},
      Measurable a → Measurable b → 0 ≤ Ca → 0 ≤ Cb →
      (∀ x, |a x| ≤ Ca * ρ x) → (∀ x, |b x| ≤ Cb * ρ x) →
      Integrable (fun z : X N × X N => a z.1 * (K N α (z.1 - z.2) * b z.2)) μ₂ := by
    intro a b Ca Cb ha hb hCa hCb ha_le hb_le
    refine (hρ_coulomb.const_mul (Ca * Cb)).mono'
      (((ha.comp measurable_fst).mul (hK_meas.mul (hb.comp measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn _)]
    have h1 : |a z.1| * (K N α (z.1 - z.2) * |b z.2|) ≤
        (Ca * ρ z.1) * (K N α (z.1 - z.2) * (Cb * ρ z.2)) :=
      mul_le_mul (ha_le z.1) (mul_le_mul_of_nonneg_left (hb_le z.2) (hK_nn _))
        (mul_nonneg (hK_nn _) (abs_nonneg _)) (mul_nonneg hCa (hρ_pos z.1).le)
    linarith
  have hg_coulomb : Integrable (fun z : X N × X N => g z.1 * (K N α (z.1 - z.2) * g z.2)) μ₂ :=
    hdom_coulomb hg_meas hg_meas hB hB
      (fun x => by rw [abs_of_nonneg (hg_nn x)]; exact hg_le_Bρ x)
      (fun x => by rw [abs_of_nonneg (hg_nn x)]; exact hg_le_Bρ x)
  -- Moments A₁, A₂, A₃, B₁, B₂, B₃
  let A₁ : ℝ := ∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * h x
  let A₂ : ℝ := ∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2
  let A₃ : ℝ := ∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 3
  let B₁ : ℝ := ∫ x : X N, (ρ x) ^ (3 : ℝ) * h x
  let B₂ : ℝ := ∫ x : X N, (ρ x) ^ (3 : ℝ) * (h x) ^ 2
  let B₃ : ℝ := ∫ x : X N, (ρ x) ^ (3 : ℝ) * (h x) ^ 3
  have hB₃_nn : 0 ≤ B₃ := integral_nonneg fun x =>
    mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (pow_nonneg (hh_nn x) 3)
  let x₁ : ℝ := (3 / 2 : ℝ) * A₁
  let y₁ : ℝ := (3 : ℝ) * B₁
  let p₂ : ℝ := (3 / 8 : ℝ) * A₂
  let q₂ : ℝ := (3 : ℝ) * B₂
  let ap : ℝ → ℝ := fun t => 1 + t * x₁ + t ^ 2 * p₂ + t ^ 3 * A₃
  let am : ℝ → ℝ := fun t => 1 - t * x₁ + t ^ 2 * p₂ + t ^ 3 * A₃
  let bp : ℝ → ℝ := fun t => 1 + t * y₁ + t ^ 2 * q₂ + t ^ 3 * B₃
  let bm : ℝ → ℝ := fun t => 1 - t * y₁ + t ^ 2 * q₂ + t ^ 3 * B₃
  let φ : ℝ → ℝ := fun t => (ap t) ^ eA * (bp t) ^ eB + (am t) ^ eA * (bm t) ^ eB
  have heA_pos : 0 < eA := massExponent_pos hparams
  have heB_pos : 0 < eB := localExponent_pos hparams
  -- Key inequality for small t > 0: 2 * ∫∫ K g g ≤ C₀ * (φ t - 2) / t^2
  have h_small_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * (∫ z : X N × X N, g z.1 * (K N α (z.1 - z.2) * g z.2) ∂μ₂) ≤
        C₀ * ((φ t - 2) / t ^ 2) := by
    have hδ : (0 : ℝ) < 1 / (2 * (B + 1)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht0 : 0 < t := ht.1
    have htB : t * B ≤ 1 / 2 := by
      have h1 : t * (2 * (B + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp ht.2
      nlinarith
    have hth_nn : ∀ x, 0 ≤ t * h x := fun x => mul_nonneg ht0.le (hh_nn x)
    have hth_le : ∀ x, t * h x ≤ 1 / 2 := fun x =>
      (mul_le_mul_of_nonneg_left (hh_le x) ht0.le).trans htB
    -- Define z_+ and z_-
    let zp : X N → ℝ := fun x => w₁ x * (1 + t * h x) ^ ((4 / 3 : ℝ)⁻¹)
    let zm : X N → ℝ := fun x => w₁ x * (1 - t * h x) ^ ((4 / 3 : ℝ)⁻¹)
    have hzp_pos : ∀ x, 0 < zp x := fun x =>
      mul_pos (hw₁_pos x) (Real.rpow_pos_of_pos (by linarith [hth_nn x]) _)
    have hzm_pos : ∀ x, 0 < zm x := fun x =>
      mul_pos (hw₁_pos x) (Real.rpow_pos_of_pos (by linarith [hth_le x]) _)
    have hzp_adm : AdmissibleFunction params zp := by
      have hmeas : AEStronglyMeasurable zp (lebesgue N) :=
        (hw₁_cont.measurable.mul
          ((measurable_const.add (measurable_const.mul hh_meas)).pow_const _)).aestronglyMeasurable
      have hdom : ∀ᵐ x ∂lebesgue N, ‖zp x‖ ≤ 2 ^ ((4 / 3 : ℝ)⁻¹) * ‖w₁ x‖ := .of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hzp_pos x), abs_of_pos (hw₁_pos x)]
        dsimp only [zp]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith [hth_nn x]) (by linarith [hth_le x]) (by norm_num))
          (hw₁_pos x).le
      exact ⟨hw₁_adm.1.of_le_mul hmeas hdom, hw₁_adm.2.of_le_mul hmeas hdom⟩
    have hzm_adm : AdmissibleFunction params zm := by
      have hmeas : AEStronglyMeasurable zm (lebesgue N) :=
        (hw₁_cont.measurable.mul
          ((measurable_const.sub (measurable_const.mul hh_meas)).pow_const _)).aestronglyMeasurable
      have hdom : ∀ᵐ x ∂lebesgue N, ‖zm x‖ ≤ 1 * ‖w₁ x‖ := .of_forall fun x => by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hzm_pos x), abs_of_pos (hw₁_pos x)]
        dsimp only [zm]
        have hle1 : (1 - t * h x) ^ ((4 / 3 : ℝ)⁻¹) ≤ 1 :=
          Real.rpow_le_one (by linarith [hth_le x]) (by linarith [hth_nn x]) (by norm_num)
        nlinarith [hw₁_pos x]
      exact ⟨hw₁_adm.1.of_le_mul hmeas hdom, hw₁_adm.2.of_le_mul hmeas hdom⟩
    have habsPow_zp : absPow (4 / 3) zp = fun x => ρ x + t * g x := by
      funext x; unfold absPow; dsimp only [zp, g]
      rw [abs_of_pos (hzp_pos x), Real.mul_rpow (hw₁_pos x).le (Real.rpow_nonneg (by linarith [hth_nn x]) _),
        hw₁_pow x, ← Real.rpow_mul (by linarith [hth_nn x]), inv_mul_cancel₀ (by norm_num),
        Real.rpow_one]
      ring
    have habsPow_zm : absPow (4 / 3) zm = fun x => ρ x - t * g x := by
      funext x; unfold absPow; dsimp only [zm, g]
      rw [abs_of_pos (hzm_pos x), Real.mul_rpow (hw₁_pos x).le (Real.rpow_nonneg (by linarith [hth_le x]) _),
        hw₁_pow x, ← Real.rpow_mul (by linarith [hth_le x]), inv_mul_cancel₀ (by norm_num),
        Real.rpow_one]
      ring
    -- Exact quadratic expansion of interaction(zp) + interaction(zm) - 2 * interaction(w₁)
    have hzp_coulomb : Integrable (fun z : X N × X N =>
        (ρ z.1 + t * g z.1) * (K N α (z.1 - z.2) * (ρ z.2 + t * g z.2))) μ₂ := by
      simpa only [habsPow_zp, hK_eq, params, lebesgue, μ₂] using hzp_adm.coulomb_integrable hparams
    have hzm_coulomb : Integrable (fun z : X N × X N =>
        (ρ z.1 - t * g z.1) * (K N α (z.1 - z.2) * (ρ z.2 - t * g z.2))) μ₂ := by
      simpa only [habsPow_zm, hK_eq, params, lebesgue, μ₂] using hzm_adm.coulomb_integrable hparams
    have hI_p : interaction params zp =
        ∫ z, (ρ z.1 + t * g z.1) * (K N α (z.1 - z.2) * (ρ z.2 + t * g z.2)) ∂μ₂ := by
      simpa only [habsPow_zp, hK_eq, params, zeroParameters, lebesgue, μ₂] using
        hzp_adm.interaction_eq_coulomb hparams
    have hI_m : interaction params zm =
        ∫ z, (ρ z.1 - t * g z.1) * (K N α (z.1 - z.2) * (ρ z.2 - t * g z.2)) ∂μ₂ := by
      simpa only [habsPow_zm, hK_eq, params, zeroParameters, lebesgue, μ₂] using
        hzm_adm.interaction_eq_coulomb hparams
    have hI_w : interaction params w₁ =
        ∫ z, ρ z.1 * (K N α (z.1 - z.2) * ρ z.2) ∂μ₂ := by
      simpa only [habsPow_w₁, hK_eq, params, zeroParameters, lebesgue, μ₂] using
        hw₁_adm.interaction_eq_coulomb hparams
    have hbilin : interaction params zp + interaction params zm - 2 * C₀ =
        2 * t ^ 2 * ∫ z, g z.1 * (K N α (z.1 - z.2) * g z.2) ∂μ₂ := by
      have hsum_int : Integrable (fun z : X N × X N =>
          (ρ z.1 + t * g z.1) * (K N α (z.1 - z.2) * (ρ z.2 + t * g z.2)) +
            (ρ z.1 - t * g z.1) * (K N α (z.1 - z.2) * (ρ z.2 - t * g z.2))) μ₂ :=
        hzp_coulomb.add hzm_coulomb
      rw [← hC₀_eq_I, hI_p, hI_m, hI_w, ← integral_const_mul 2,
        ← integral_add hzp_coulomb hzm_coulomb,
        ← integral_sub hsum_int (hρ_coulomb.const_mul 2),
        ← integral_const_mul (2 * t ^ 2)]
      congr 1; funext z; ring
    -- Upper bounds on massL2 and localLq of zp and zm
    have hmass_p : massL2 zp ≤ ap t := by
      have hpw : ∀ x, (zp x) ^ 2 = (ρ x) ^ ((3 : ℝ) / 2) * (1 + t * h x) ^ ((3 : ℝ) / 2) := by
        intro x
        rw [← Real.rpow_natCast (zp x) 2]
        dsimp only [zp]
        rw [Real.mul_rpow (hw₁_pos x).le (Real.rpow_nonneg (by linarith [hth_nn x]) _),
          ← hw₁_pow x, ← Real.rpow_mul (hw₁_pos x).le, ← Real.rpow_mul (by linarith [hth_nn x])]
        norm_num
      have h1 : massL2 zp = ∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * (1 + t * h x) ^ ((3 : ℝ) / 2) := by
        unfold massL2 lebesgue; congr 1; funext x; rw [sq_abs, hpw x]
      have hint_lhs : Integrable (fun x : X N => (ρ x) ^ ((3 : ℝ) / 2) * (1 + t * h x) ^ ((3 : ℝ) / 2)) volume := by
        refine (hρ_m_int.const_mul ((2 : ℝ) ^ ((3 : ℝ) / 2))).mono'
          (((hρ_cont.measurable.pow_const _).mul
            (((measurable_const.add (measurable_const.mul hh_meas)).pow_const _))).aestronglyMeasurable) ?_
        filter_upwards with x
        have h1 : 0 ≤ 1 + t * h x := by linarith [hth_nn x]
        have h2 : 1 + t * h x ≤ 2 := by linarith [hth_le x]
        have hnn : 0 ≤ (ρ x) ^ ((3 : ℝ) / 2) * (1 + t * h x) ^ ((3 : ℝ) / 2) :=
          mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (Real.rpow_nonneg h1 _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm ((2 : ℝ) ^ ((3 : ℝ) / 2))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1 h2 (by norm_num))
          (Real.rpow_nonneg (hρ_pos x).le _)
      have hint_rhs : Integrable (fun x : X N =>
          (ρ x) ^ ((3 : ℝ) / 2) + ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x) +
            ((3 / 8 : ℝ) * t ^ 2) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2) +
            t ^ 3 * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 3)) volume :=
        ((hρ_m_int.add (h_bdd1_m.const_mul _)).add ((h_bdd 2).1.const_mul _)).add
          ((h_bdd 3).1.const_mul _)
      rw [h1]
      calc
        (∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * (1 + t * h x) ^ ((3 : ℝ) / 2))
          ≤ ∫ x : X N, ((ρ x) ^ ((3 : ℝ) / 2) + ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x) +
              ((3 / 8 : ℝ) * t ^ 2) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2) +
              t ^ 3 * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 3)) := by
            refine integral_mono hint_lhs hint_rhs fun x => ?_
            have hstep := rpow_three_halves_add_le (hth_nn x)
            have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (hρ_pos x).le ((3 : ℝ) / 2))
            linarith
        _ = ap t := by
            have h12 : Integrable (fun x : X N =>
                (ρ x) ^ ((3 : ℝ) / 2) + ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x)) volume :=
              hρ_m_int.add (h_bdd1_m.const_mul _)
            have h123 : Integrable (fun x : X N =>
                (ρ x) ^ ((3 : ℝ) / 2) + ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x) +
                  ((3 / 8 : ℝ) * t ^ 2) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2)) volume :=
              h12.add ((h_bdd 2).1.const_mul _)
            rw [integral_add h123 ((h_bdd 3).1.const_mul _),
              integral_add h12 ((h_bdd 2).1.const_mul _),
              integral_add hρ_m_int (h_bdd1_m.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, hρ_unit_m']
            simp only [ap, x₁, p₂, A₁, A₂, A₃]; ring
    have hmass_m : massL2 zm ≤ am t := by
      have hpw : ∀ x, (zm x) ^ 2 = (ρ x) ^ ((3 : ℝ) / 2) * (1 - t * h x) ^ ((3 : ℝ) / 2) := by
        intro x
        rw [← Real.rpow_natCast (zm x) 2]
        dsimp only [zm]
        rw [Real.mul_rpow (hw₁_pos x).le (Real.rpow_nonneg (by linarith [hth_le x]) _),
          ← hw₁_pow x, ← Real.rpow_mul (hw₁_pos x).le, ← Real.rpow_mul (by linarith [hth_le x])]
        norm_num
      have h1 : massL2 zm = ∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * (1 - t * h x) ^ ((3 : ℝ) / 2) := by
        unfold massL2 lebesgue; congr 1; funext x; rw [sq_abs, hpw x]
      have hint_lhs : Integrable (fun x : X N => (ρ x) ^ ((3 : ℝ) / 2) * (1 - t * h x) ^ ((3 : ℝ) / 2)) volume := by
        refine (hρ_m_int.const_mul ((2 : ℝ) ^ ((3 : ℝ) / 2))).mono'
          (((hρ_cont.measurable.pow_const _).mul
            (((measurable_const.sub (measurable_const.mul hh_meas)).pow_const _))).aestronglyMeasurable) ?_
        filter_upwards with x
        have h1 : 0 ≤ 1 - t * h x := by linarith [hth_le x]
        have h2 : 1 - t * h x ≤ 2 := by linarith [hth_nn x]
        have hnn : 0 ≤ (ρ x) ^ ((3 : ℝ) / 2) * (1 - t * h x) ^ ((3 : ℝ) / 2) :=
          mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (Real.rpow_nonneg h1 _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm ((2 : ℝ) ^ ((3 : ℝ) / 2))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1 h2 (by norm_num))
          (Real.rpow_nonneg (hρ_pos x).le _)
      have hint_rhs : Integrable (fun x : X N =>
          (ρ x) ^ ((3 : ℝ) / 2) - ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x) +
            ((3 / 8 : ℝ) * t ^ 2) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2) +
            t ^ 3 * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 3)) volume :=
        ((hρ_m_int.sub (h_bdd1_m.const_mul _)).add ((h_bdd 2).1.const_mul _)).add
          ((h_bdd 3).1.const_mul _)
      rw [h1]
      calc
        (∫ x : X N, (ρ x) ^ ((3 : ℝ) / 2) * (1 - t * h x) ^ ((3 : ℝ) / 2))
          ≤ ∫ x : X N, ((ρ x) ^ ((3 : ℝ) / 2) - ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x) +
              ((3 / 8 : ℝ) * t ^ 2) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2) +
              t ^ 3 * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 3)) := by
            refine integral_mono hint_lhs hint_rhs fun x => ?_
            have hstep := rpow_three_halves_sub_le (hth_nn x) (hth_le x)
            have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (hρ_pos x).le ((3 : ℝ) / 2))
            linarith
        _ = am t := by
            have h12 : Integrable (fun x : X N =>
                (ρ x) ^ ((3 : ℝ) / 2) - ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x)) volume :=
              hρ_m_int.sub (h_bdd1_m.const_mul _)
            have h123 : Integrable (fun x : X N =>
                (ρ x) ^ ((3 : ℝ) / 2) - ((3 / 2 : ℝ) * t) * ((ρ x) ^ ((3 : ℝ) / 2) * h x) +
                  ((3 / 8 : ℝ) * t ^ 2) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2)) volume :=
              h12.add ((h_bdd 2).1.const_mul _)
            rw [integral_add h123 ((h_bdd 3).1.const_mul _),
              integral_add h12 ((h_bdd 2).1.const_mul _),
              integral_sub hρ_m_int (h_bdd1_m.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, hρ_unit_m']
            simp only [am, x₁, p₂, A₁, A₂, A₃]; ring
    have hloc_p : localLq 4 zp ≤ bp t := by
      have hpw : ∀ x, absPow 4 zp x =
          (ρ x) ^ (3 : ℝ) + (3 * t) * ((ρ x) ^ (3 : ℝ) * h x) +
            (3 * t ^ 2) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2) +
            t ^ 3 * ((ρ x) ^ (3 : ℝ) * (h x) ^ 3) := by
        intro x; unfold absPow; dsimp only [zp]
        have hw4 : (w₁ x) ^ (4 : ℝ) = (ρ x) ^ (3 : ℝ) := by
          rw [← hw₁_pow x, ← Real.rpow_mul (hw₁_pos x).le]; norm_num
        have h13 : ((1 + t * h x) ^ (4 / 3 : ℝ)⁻¹) ^ (4 : ℝ) = (1 + t * h x) ^ 3 := by
          rw [← Real.rpow_mul (by linarith [hth_nn x]),
            show ((4 / 3 : ℝ)⁻¹) * 4 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [abs_of_pos (hzp_pos x),
          Real.mul_rpow (hw₁_pos x).le (Real.rpow_nonneg (by linarith [hth_nn x]) _),
          hw4, h13]
        ring
      have h1 : localLq 4 zp = bp t := by
        unfold localLq lebesgue
        simp_rw [hpw]
        have h12 : Integrable (fun x : X N =>
            (ρ x) ^ (3 : ℝ) + (3 * t) * ((ρ x) ^ (3 : ℝ) * h x)) volume :=
          hρ_n_int.add (h_bdd1_n.const_mul _)
        have h123 : Integrable (fun x : X N =>
            (ρ x) ^ (3 : ℝ) + (3 * t) * ((ρ x) ^ (3 : ℝ) * h x) +
              (3 * t ^ 2) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2)) volume :=
          h12.add ((h_bdd 2).2.const_mul _)
        rw [integral_add h123 ((h_bdd 3).2.const_mul _),
          integral_add h12 ((h_bdd 2).2.const_mul _),
          integral_add hρ_n_int (h_bdd1_n.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hρ_unit_n']
        simp only [bp, y₁, q₂, B₁, B₂, B₃]; ring
      exact h1.le
    have hloc_m : localLq 4 zm ≤ bm t := by
      have hpw : ∀ x, absPow 4 zm x =
          (ρ x) ^ (3 : ℝ) - (3 * t) * ((ρ x) ^ (3 : ℝ) * h x) +
            (3 * t ^ 2) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2) -
            t ^ 3 * ((ρ x) ^ (3 : ℝ) * (h x) ^ 3) := by
        intro x; unfold absPow; dsimp only [zm]
        have hw4 : (w₁ x) ^ (4 : ℝ) = (ρ x) ^ (3 : ℝ) := by
          rw [← hw₁_pow x, ← Real.rpow_mul (hw₁_pos x).le]; norm_num
        have h13 : ((1 - t * h x) ^ (4 / 3 : ℝ)⁻¹) ^ (4 : ℝ) = (1 - t * h x) ^ 3 := by
          rw [← Real.rpow_mul (by linarith [hth_le x]),
            show ((4 / 3 : ℝ)⁻¹) * 4 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [abs_of_pos (hzm_pos x),
          Real.mul_rpow (hw₁_pos x).le (Real.rpow_nonneg (by linarith [hth_le x]) _),
          hw4, h13]
        ring
      have h1 : localLq 4 zm = 1 - t * y₁ + t ^ 2 * q₂ - t ^ 3 * B₃ := by
        unfold localLq lebesgue
        simp_rw [hpw]
        have h12 : Integrable (fun x : X N =>
            (ρ x) ^ (3 : ℝ) - (3 * t) * ((ρ x) ^ (3 : ℝ) * h x)) volume :=
          hρ_n_int.sub (h_bdd1_n.const_mul _)
        have h123 : Integrable (fun x : X N =>
            (ρ x) ^ (3 : ℝ) - (3 * t) * ((ρ x) ^ (3 : ℝ) * h x) +
              (3 * t ^ 2) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2)) volume :=
          h12.add ((h_bdd 2).2.const_mul _)
        rw [integral_sub h123 ((h_bdd 3).2.const_mul _),
          integral_add h12 ((h_bdd 2).2.const_mul _),
          integral_sub hρ_n_int (h_bdd1_n.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hρ_unit_n']
        simp only [y₁, q₂, B₁, B₂, B₃]; ring
      rw [h1]; dsimp only [bm]; nlinarith [pow_nonneg ht0.le 3, hB₃_nn]
    -- Apply ground_quotient_bound to zp and zm
    have hqb_p : interaction params zp ≤ C₀ * ((ap t) ^ eA * (bp t) ^ eB) := by
      have h1 := ground_quotient_bound hg hzp_adm
      rw [hC₀_eq_Q] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le)
      unfold momentProduct
      exact mul_le_mul
        (Real.rpow_le_rpow (massL2_nonneg zp) hmass_p heA_pos.le)
        (Real.rpow_le_rpow (localLq_nonneg 4 zp) hloc_p heB_pos.le)
        (Real.rpow_nonneg (localLq_nonneg 4 zp) _)
        (Real.rpow_nonneg ((massL2_nonneg zp).trans hmass_p) _)
    have hqb_m : interaction params zm ≤ C₀ * ((am t) ^ eA * (bm t) ^ eB) := by
      have h1 := ground_quotient_bound hg hzm_adm
      rw [hC₀_eq_Q] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le)
      unfold momentProduct
      exact mul_le_mul
        (Real.rpow_le_rpow (massL2_nonneg zm) hmass_m heA_pos.le)
        (Real.rpow_le_rpow (localLq_nonneg 4 zm) hloc_m heB_pos.le)
        (Real.rpow_nonneg (localLq_nonneg 4 zm) _)
        (Real.rpow_nonneg ((massL2_nonneg zm).trans hmass_m) _)
    have hsum : 2 * t ^ 2 * (∫ z, g z.1 * (K N α (z.1 - z.2) * g z.2) ∂μ₂) ≤
        C₀ * (φ t - 2) := by
      rw [← hbilin]; dsimp only [φ]; linarith
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
    rw [← mul_div_assoc, le_div_iff₀ ht2_pos]
    linarith
  -- Pass to the limit t → 0+
  have hlim := (tendsto_symm_poly_rpow_second_diff eA eB x₁ y₁ p₂ A₃ q₂ B₃).const_mul C₀
  have hbound : 2 * (∫ z, g z.1 * (K N α (z.1 - z.2) * g z.2) ∂μ₂) ≤
      C₀ * (2 * (eA * p₂ + eB * q₂) + (eA * x₁ + eB * y₁) ^ 2 - eA * x₁ ^ 2 - eB * y₁ ^ 2) :=
    ge_of_tendsto hlim h_small_t
  -- Identify 2 * C₀ * (eA * p₂ + eB * q₂) = 2 * ∫ g^2 / Wnorm
  have heA_θ : eA * (3 / 8 : ℝ) = TF046Ann.θ N (4 / 3) 4 α * (2 / (4 / 3 : ℝ) - 1) := by
    dsimp only [eA, params, zeroParameters]
    unfold massExponent TF046Ann.θ
    field_simp [hNpos.ne']
    ring
  have heB_θ : eB * (3 : ℝ) = (1 - TF046Ann.θ N (4 / 3) 4 α) * (4 / (4 / 3 : ℝ) - 1) := by
    dsimp only [eB, params, zeroParameters]
    unfold localExponent TF046Ann.θ
    field_simp [hNpos.ne']
    ring
  have hW_id : C₀ * (eA * p₂ + eB * q₂) = ∫ x : X N, (g x) ^ 2 / Wnorm N α (4 / 3) 4 u x := by
    have hA2_eq : A₂ = ∫ x : X N, (ρ x) ^ (2 / (4 / 3 : ℝ) - 2) * (g x) ^ 2 := by
      dsimp only [A₂, g]
      congr 1; funext x
      rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (ρ x) 2, ← Real.rpow_add (hρ_pos x)]
      congr 2; norm_num
    have hB2_eq : B₂ = ∫ x : X N, (ρ x) ^ (4 / (4 / 3 : ℝ) - 2) * (g x) ^ 2 := by
      dsimp only [B₂, g]
      congr 1; funext x
      rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (ρ x) 2, ← Real.rpow_add (hρ_pos x)]
      congr 2; norm_num
    have h1 : Integrable (fun x : X N => (C₀ * (eA * (3 / 8 : ℝ))) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2)) volume :=
      (h_bdd 2).1.const_mul _
    have h2 : Integrable (fun x : X N => (C₀ * (eB * (3 : ℝ))) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2)) volume :=
      (h_bdd 2).2.const_mul _
    calc
      C₀ * (eA * p₂ + eB * q₂)
        = (C₀ * (eA * (3 / 8 : ℝ))) * A₂ + (C₀ * (eB * (3 : ℝ))) * B₂ := by
          dsimp only [p₂, q₂]; ring
      _ = (∫ x, (C₀ * (eA * (3 / 8 : ℝ))) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2)) +
            ∫ x, (C₀ * (eB * (3 : ℝ))) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2) := by
          rw [integral_const_mul, integral_const_mul]
      _ = ∫ x, ((C₀ * (eA * (3 / 8 : ℝ))) * ((ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2) +
            (C₀ * (eB * (3 : ℝ))) * ((ρ x) ^ (3 : ℝ) * (h x) ^ 2)) :=
          (integral_add h1 h2).symm
      _ = ∫ x, (g x) ^ 2 / Wnorm N α (4 / 3) 4 u x := by
          congr 1; funext x
          rw [heA_θ, heB_θ]
          unfold Wnorm
          rw [div_inv_eq_mul]
          have hr1 : (ρ x) ^ ((3 : ℝ) / 2) * (h x) ^ 2 = (ρ x) ^ (2 / (4 / 3 : ℝ) - 2) * (g x) ^ 2 := by
            dsimp only [g]; rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (ρ x) 2,
              ← Real.rpow_add (hρ_pos x)]; congr 2; norm_num
          have hr2 : (ρ x) ^ (3 : ℝ) * (h x) ^ 2 = (ρ x) ^ (4 / (4 / 3 : ℝ) - 2) * (g x) ^ 2 := by
            dsimp only [g]; rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (ρ x) 2,
              ← Real.rpow_add (hρ_pos x)]; congr 2; norm_num
          rw [hr1, hr2]; dsimp only [C₀, ρ]; ring
  -- Bound the quadratic form in (x₁, y₁) using eA + eB = 1 + α / N
  have he_sum : eA + eB = 1 + α / (N : ℝ) := by
    have hd := exponents_dilation hparams
    dsimp only [eA, eB, params, zeroParameters] at hd ⊢
    field_simp [hNpos.ne']; linarith
  have hQ_le : (eA * x₁ + eB * y₁) ^ 2 - eA * x₁ ^ 2 - eB * y₁ ^ 2 ≤
      (α / (N : ℝ)) * (eA * x₁ ^ 2 + eB * y₁ ^ 2) := by
    have hid : (eA * x₁ + eB * y₁) ^ 2 - eA * x₁ ^ 2 - eB * y₁ ^ 2 =
        (eA + eB - 1) * (eA * x₁ ^ 2 + eB * y₁ ^ 2) - eA * eB * (x₁ - y₁) ^ 2 := by ring
    rw [hid, he_sum, add_sub_cancel_left]
    have hnn : 0 ≤ eA * eB * (x₁ - y₁) ^ 2 := mul_nonneg (mul_nonneg heA_pos.le heB_pos.le) (sq_nonneg _)
    linarith
  have hA1_eq : A₁ = ∫ x : X N, (ρ x) ^ ((1 : ℝ) / 2) * g x := by
    dsimp only [A₁, g]; congr 1; funext x
    rw [← mul_assoc, ← Real.rpow_add_one (hρ_pos x).ne']
    congr 2; norm_num
  have hB1_eq : B₁ = ∫ x : X N, (ρ x) ^ (2 : ℝ) * g x := by
    dsimp only [B₁, g]; congr 1; funext x
    rw [← mul_assoc, ← Real.rpow_add_one (hρ_pos x).ne']
    congr 2; norm_num
  have hstep : 2 * (∫ z, g z.1 * (K N α (z.1 - z.2) * g z.2) ∂μ₂) ≤
      2 * (∫ x, (g x) ^ 2 / Wnorm N α (4 / 3) 4 u x) +
        C₀ * ((α / (N : ℝ)) * (eA * x₁ ^ 2 + eB * y₁ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hQ_le hC₀_pos.le
    linarith [hbound, hW_id]
  rw [← hA1_eq, ← hB1_eq]
  dsimp only [x₁, y₁] at hstep
  linarith

/-! ### Part 4: Pointwise sign identity and main theorem -/

private lemma abs_mul_sub_mul_eq (a b : ℝ) :
    |a| * |b| - a * b = 2 * max a 0 * max (-b) 0 + 2 * max (-a) 0 * max b 0 := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right ha, max_eq_right hb,
      max_eq_left (neg_nonneg.mpr ha), max_eq_left (neg_nonneg.mpr hb)]
    ring
  · rw [abs_of_nonpos ha, abs_of_pos hb, max_eq_right ha, max_eq_left hb.le,
      max_eq_left (neg_nonneg.mpr ha), max_eq_right (neg_nonpos.mpr hb.le)]
    ring
  · rw [abs_of_pos ha, abs_of_nonpos hb, max_eq_left ha.le, max_eq_right hb,
      max_eq_right (neg_nonpos.mpr ha.le), max_eq_left (neg_nonneg.mpr hb)]
    ring
  · rw [abs_of_pos ha, abs_of_pos hb, max_eq_left ha.le, max_eq_left hb.le,
      max_eq_right (neg_nonpos.mpr ha.le), max_eq_right (neg_nonpos.mpr hb.le)]
    ring

set_option maxHeartbeats 800000 in
theorem second_variation_upper_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ d₀ K₃ : ℝ, 0 < d₀ ∧ d₀ ≤ bound N (4 / 3) ∧ 0 < K₃ ∧
      ∀ α : ℝ, 0 < α → α < d₀ →
        ∀ u : X N → ℝ, actual N α (4 / 3) 4 u →
          ∀ S : TF046S.Schur N, S.A = TF046S.weighted α (Wnorm N α (4 / 3) 4 u) →
            ∀ f : TF046.L N, S.operator f = f →
              let v : X N → ℝ := fun x => Real.sqrt (Wnorm N α (4 / 3) 4 u x) * f x
              let vp := fun x => max (v x) 0
              let vm := fun x => max (-v x) 0
              let M := ∫ x, |v x|
              (∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * vm y * vp x)) ≤
                ENNReal.ofReal (K₃ * α * M ^ 2) := by
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨d₀, hd₀_pos, hd₀_le, hd₀_N4, hsmall⟩ := exists_small_alpha_second_var hN
  let K₃ : ℝ := 306 / (4 * (N : ℝ))
  have hK₃_pos : 0 < K₃ := by unfold K₃; positivity
  refine ⟨d₀, K₃, hd₀_pos, hd₀_le, hK₃_pos, ?_⟩
  intro α hα hα_lt u hu S hSA f hf
  dsimp only
  let W := Wnorm N α (4 / 3) 4 u
  let ρ := TF046Ann.ρ (4 / 3) 4 u
  let v : X N → ℝ := fun x => Real.sqrt (W x) * f x
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x : X N, |v x|
  have hαb : α < bound N (4 / 3) := lt_of_lt_of_le hα_lt hd₀_le
  have hα4 : α < (N : ℝ) / 4 := lt_of_lt_of_le hα_lt hd₀_N4
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb bound_le_N
  obtain ⟨hC₀_le2, hρ_le2⟩ := hsmall α hα hα_lt u hu
  have hWpos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  have hWcont : Continuous W := Wnorm_continuous hN hp hp2 hq hα hαb hu
  have hρ_pos : ∀ x, 0 < ρ x := actual_rho_pos hN hp hp2 hq hu
  have hρ_cont : Continuous ρ := actual_rho_cont hN hp hp2 hq hu
  have hf_meas : Measurable (f : X N → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hv_meas : Measurable v := hWcont.measurable.sqrt.mul hf_meas
  have hvp_meas : Measurable vp := hv_meas.max measurable_const
  have hvm_meas : Measurable vm := hv_meas.neg.max measurable_const
  have hK_nn : ∀ z : X N, 0 ≤ K N α z := fun z => TF046S.riesz_pos hα hαN z
  have hK_meas : Measurable (fun z : X N × X N => K N α (z.1 - z.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  obtain ⟨hv_int, hveq, -⟩ := eigen_v_integrable hN hα hαb hα4 hu hSA hf
  have hM_nn : 0 ≤ M := integral_nonneg fun x => abs_nonneg _
  have hf_sq_int : Integrable (fun x : X N => (f x) ^ 2) volume := (Lp.memLp f).integrable_sq
  -- Uniform bound on truncated interactions
  let params : Parameters := ⟨N, α, 4 / 3, 4⟩
  have hparams : params.IsAdmissible := admissible_of_lt_bound hN hp hq hα hαb
  have heA_pos : 0 < massExponent params := massExponent_pos hparams
  have heB_pos : 0 < localExponent params := localExponent_pos hparams
  have he_sum : massExponent params + localExponent params = 1 + α / (N : ℝ) := by
    have hd := exponents_dilation hparams
    dsimp only [params, zeroParameters] at hd ⊢
    field_simp [hNpos.ne']; linarith
  have heA_le2 : massExponent params ≤ 2 := by
    have : α / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hαN.le
    linarith
  have heB_le2 : localExponent params ≤ 2 := by
    have : α / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hαN.le
    linarith
  let μ₂ : Measure (X N × X N) := volume.prod volume
  let h_k : ℕ → X N → ℝ := fun k x => min (|v x| / ρ x) (k : ℝ)
  let g_k : ℕ → X N → ℝ := fun k x => ρ x * h_k k x
  have hg_k_eq : ∀ k x, g_k k x = min |v x| ((k : ℝ) * ρ x) := by
    intro k x
    dsimp only [g_k, h_k]
    rw [mul_min_of_nonneg _ _ (hρ_pos x).le, mul_div_cancel₀ _ (hρ_pos x).ne', mul_comm]
  have hg_k_bound : ∀ k : ℕ,
      (∫⁻ z : X N × X N, ENNReal.ofReal (g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2)) ∂μ₂) ≤
        ENNReal.ofReal ((∫ x : X N, (f x) ^ 2) + (306 / (N : ℝ)) * α * M ^ 2) := by
    intro k
    have hhk_meas : Measurable (h_k k) :=
      (hv_meas.abs.div hρ_cont.measurable).min measurable_const
    have hhk_nn : ∀ x, 0 ≤ h_k k x := fun x =>
      le_min (div_nonneg (abs_nonneg _) (hρ_pos x).le) (Nat.cast_nonneg k)
    have hhk_le : ∀ x, h_k k x ≤ (k : ℝ) := fun x => min_le_right _ _
    have hgk_nn : ∀ x, 0 ≤ g_k k x := fun x => mul_nonneg (hρ_pos x).le (hhk_nn x)
    have hgk_le_v : ∀ x, g_k k x ≤ |v x| := fun x => by
      rw [hg_k_eq k x]; exact min_le_left _ _
    have hsec := second_variation_truncated hN hα hαb hu hhk_meas (Nat.cast_nonneg k) hhk_nn hhk_le
    -- Bound ∫ (g_k)^2 / W ≤ ∫ f^2
    have hW_le : (∫ x : X N, (g_k k x) ^ 2 / W x) ≤ ∫ x : X N, (f x) ^ 2 := by
      have hint_gW : Integrable (fun x : X N => (g_k k x) ^ 2 / W x) volume := by
        refine hf_sq_int.mono'
          ((((hρ_cont.measurable.mul hhk_meas).pow_const 2).div hWcont.measurable).aestronglyMeasurable) ?_
        filter_upwards with x
        have hnn : 0 ≤ (g_k k x) ^ 2 / W x := div_nonneg (sq_nonneg _) (hWpos x).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hsq : (g_k k x) ^ 2 ≤ (v x) ^ 2 := by
          have := pow_le_pow_left₀ (hgk_nn x) (hgk_le_v x) 2
          rwa [sq_abs] at this
        have hvsq : (v x) ^ 2 / W x = (f x) ^ 2 := by
          dsimp only [v]
          rw [mul_pow, Real.sq_sqrt (hWpos x).le, mul_div_cancel_left₀ _ (hWpos x).ne']
        exact (div_le_div_of_nonneg_right hsq (hWpos x).le).trans_eq hvsq
      refine integral_mono hint_gW hf_sq_int fun x => ?_
      have hsq : (g_k k x) ^ 2 ≤ (v x) ^ 2 := by
        have := pow_le_pow_left₀ (hgk_nn x) (hgk_le_v x) 2
        rwa [sq_abs] at this
      have hvsq : (v x) ^ 2 / W x = (f x) ^ 2 := by
        dsimp only [v]
        rw [mul_pow, Real.sq_sqrt (hWpos x).le, mul_div_cancel_left₀ _ (hWpos x).ne']
      exact (div_le_div_of_nonneg_right hsq (hWpos x).le).trans_eq hvsq
    -- Bound A₁ ≤ 2 * M and B₁ ≤ 4 * M
    have hA1_le : (∫ x : X N, (ρ x) ^ ((1 : ℝ) / 2) * g_k k x) ≤ 2 * M := by
      have hint_l : Integrable (fun x : X N => (ρ x) ^ ((1 : ℝ) / 2) * g_k k x) volume := by
        refine (hv_int.abs.const_mul 2).mono'
          (((hρ_cont.measurable.pow_const _).mul (hρ_cont.measurable.mul hhk_meas)).aestronglyMeasurable) ?_
        filter_upwards with x
        have hnn : 0 ≤ (ρ x) ^ ((1 : ℝ) / 2) * g_k k x :=
          mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (hgk_nn x)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hr : (ρ x) ^ ((1 : ℝ) / 2) ≤ 2 := by
          calc
            (ρ x) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (hρ_pos x).le (hρ_le2 x) (by norm_num)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        exact mul_le_mul hr (hgk_le_v x) (hgk_nn x) (by norm_num)
      dsimp only [M]
      rw [← integral_const_mul]
      refine integral_mono hint_l (hv_int.abs.const_mul 2) fun x => ?_
      have hr : (ρ x) ^ ((1 : ℝ) / 2) ≤ 2 := by
        calc
          (ρ x) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (hρ_pos x).le (hρ_le2 x) (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul hr (hgk_le_v x) (hgk_nn x) (by norm_num)
    have hB1_le : (∫ x : X N, (ρ x) ^ (2 : ℝ) * g_k k x) ≤ 4 * M := by
      have hint_l : Integrable (fun x : X N => (ρ x) ^ (2 : ℝ) * g_k k x) volume := by
        refine (hv_int.abs.const_mul 4).mono'
          (((hρ_cont.measurable.pow_const _).mul (hρ_cont.measurable.mul hhk_meas)).aestronglyMeasurable) ?_
        filter_upwards with x
        have hnn : 0 ≤ (ρ x) ^ (2 : ℝ) * g_k k x :=
          mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (hgk_nn x)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hr : (ρ x) ^ (2 : ℝ) ≤ 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith [hρ_pos x, hρ_le2 x]
        exact mul_le_mul hr (hgk_le_v x) (hgk_nn x) (by norm_num)
      dsimp only [M]
      rw [← integral_const_mul]
      refine integral_mono hint_l (hv_int.abs.const_mul 4) fun x => ?_
      have hr : (ρ x) ^ (2 : ℝ) ≤ 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [hρ_pos x, hρ_le2 x]
      exact mul_le_mul hr (hgk_le_v x) (hgk_nn x) (by norm_num)
    have hA1_nn : 0 ≤ ∫ x : X N, (ρ x) ^ ((1 : ℝ) / 2) * g_k k x :=
      integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (hgk_nn x)
    have hB1_nn : 0 ≤ ∫ x : X N, (ρ x) ^ (2 : ℝ) * g_k k x :=
      integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hρ_pos x).le _) (hgk_nn x)
    have hquad_le : (Cval N α (4 / 3) 4 u / 2) * (α / (N : ℝ)) *
        (massExponent params * ((3 / 2 : ℝ) * ∫ x, (ρ x) ^ ((1 : ℝ) / 2) * g_k k x) ^ 2 +
          localExponent params * ((3 : ℝ) * ∫ x, (ρ x) ^ (2 : ℝ) * g_k k x) ^ 2) ≤
        (306 / (N : ℝ)) * α * M ^ 2 := by
      have hsq1 : ((3 / 2 : ℝ) * ∫ x, (ρ x) ^ ((1 : ℝ) / 2) * g_k k x) ^ 2 ≤ (3 * M) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hsq2 : ((3 : ℝ) * ∫ x, (ρ x) ^ (2 : ℝ) * g_k k x) ^ 2 ≤ (12 * M) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hterm : massExponent params * ((3 / 2 : ℝ) * ∫ x, (ρ x) ^ ((1 : ℝ) / 2) * g_k k x) ^ 2 +
          localExponent params * ((3 : ℝ) * ∫ x, (ρ x) ^ (2 : ℝ) * g_k k x) ^ 2 ≤ 306 * M ^ 2 := by
        have h1 : massExponent params * ((3 / 2 : ℝ) * ∫ x, (ρ x) ^ ((1 : ℝ) / 2) * g_k k x) ^ 2 ≤
            2 * (3 * M) ^ 2 := mul_le_mul heA_le2 hsq1 (sq_nonneg _) (by norm_num)
        have h2 : localExponent params * ((3 : ℝ) * ∫ x, (ρ x) ^ (2 : ℝ) * g_k k x) ^ 2 ≤
            2 * (12 * M) ^ 2 := mul_le_mul heB_le2 hsq2 (sq_nonneg _) (by norm_num)
        linarith
      have hC_half : Cval N α (4 / 3) 4 u / 2 ≤ 1 := by linarith
      have hC_nn : 0 ≤ Cval N α (4 / 3) 4 u / 2 :=
        div_nonneg (actual_Cval_pos hN hp hp2 hq hα hαb hu).le (by norm_num)
      have h1 : (Cval N α (4 / 3) 4 u / 2) * (α / (N : ℝ)) ≤ α / (N : ℝ) := by
        nlinarith [div_nonneg hα.le hNpos.le]
      have h2 := mul_le_mul h1 hterm
        (add_nonneg (mul_nonneg heA_pos.le (sq_nonneg _)) (mul_nonneg heB_pos.le (sq_nonneg _)))
        (div_nonneg hα.le hNpos.le)
      calc
        _ ≤ (α / (N : ℝ)) * (306 * M ^ 2) := h2
        _ = (306 / (N : ℝ)) * α * M ^ 2 := by ring
    -- Integrability of g_k z.1 * (K * g_k z.2) to pass from Bochner integral to lintegral
    have hgk_coulomb : Integrable (fun z : X N × X N =>
        g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2)) μ₂ := by
      have hg_gs : IsGroundState params u :=
        (targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
      have hw₁_adm : AdmissibleFunction params (normalizedProfile params u) :=
        normalizedProfile_admissible hg_gs.isAdmissible
          hg_gs.isPohozaevCompetitor.1 hg_gs.isPohozaevCompetitor.2.1
      have hK_eq : rieszKernel N α = K N α := by
        funext x; unfold rieszKernel rieszKernelWithOrigin rieszConstant K TF046.riesz
        split_ifs <;> rfl
      have habsPow_w₁ : absPow (4 / 3) (normalizedProfile params u) = ρ := by
        funext x; unfold absPow
        have hs := (actual_scale_length_pos hN hp hp2 hq hu).1
        have hw1 : normalizedProfile params u x = TF046Ann.scale 4 u * u (TF046Ann.length 4 u • x) :=
          TF046Ann.norm_eq (p := 4 / 3) (q := 4) (a := α) hu.2.2.1 x
        rw [hw1, abs_of_pos (mul_pos hs (hu.2.2.1 _))]; rfl
      have hρ_coulomb : Integrable (fun z : X N × X N =>
          ρ z.1 * (K N α (z.1 - z.2) * ρ z.2)) μ₂ := by
        simpa only [habsPow_w₁, hK_eq, params, lebesgue, μ₂] using
          hw₁_adm.coulomb_integrable hparams
      refine (hρ_coulomb.const_mul ((k : ℝ) * (k : ℝ))).mono'
        ((((hρ_cont.measurable.mul hhk_meas).comp measurable_fst).mul
          (hK_meas.mul ((hρ_cont.measurable.mul hhk_meas).comp measurable_snd))).aestronglyMeasurable) ?_
      filter_upwards with z
      have hnn : 0 ≤ g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2) :=
        mul_nonneg (hgk_nn z.1) (mul_nonneg (hK_nn _) (hgk_nn z.2))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : g_k k z.1 ≤ (k : ℝ) * ρ z.1 := by rw [hg_k_eq k z.1]; exact min_le_right _ _
      have h2 : g_k k z.2 ≤ (k : ℝ) * ρ z.2 := by rw [hg_k_eq k z.2]; exact min_le_right _ _
      have hmul : g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2) ≤
          ((k : ℝ) * ρ z.1) * (K N α (z.1 - z.2) * ((k : ℝ) * ρ z.2)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (hK_nn _))
          (mul_nonneg (hK_nn _) (hgk_nn z.2)) (mul_nonneg (Nat.cast_nonneg k) (hρ_pos z.1).le)
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hgk_coulomb
      (.of_forall fun z => mul_nonneg (hgk_nn z.1) (mul_nonneg (hK_nn _) (hgk_nn z.2)))]
    exact ENNReal.ofReal_le_ofReal (by linarith [hsec, hW_le, hquad_le])
  -- Monotone convergence k → ∞ to get lintegral bound for |v|
  have hF_abs_lint : (∫⁻ z : X N × X N,
        ENNReal.ofReal (|v z.1| * (K N α (z.1 - z.2) * |v z.2|)) ∂μ₂) ≤
      ENNReal.ofReal ((∫ x : X N, (f x) ^ 2) + (306 / (N : ℝ)) * α * M ^ 2) := by
    have hmono : Monotone (fun k : ℕ => fun z : X N × X N =>
        ENNReal.ofReal (g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2))) := by
      intro i j hij z
      apply ENNReal.ofReal_le_ofReal
      have hle : ∀ x, g_k i x ≤ g_k j x := fun x => by
        rw [hg_k_eq i x, hg_k_eq j x]
        exact min_le_min_left _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (hρ_pos x).le)
      have hi_nn : ∀ x, 0 ≤ g_k i x := fun x => by
        rw [hg_k_eq i x]; exact le_min (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg i) (hρ_pos x).le)
      have hj_nn : ∀ x, 0 ≤ g_k j x := fun x => by
        rw [hg_k_eq j x]; exact le_min (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg j) (hρ_pos x).le)
      exact mul_le_mul (hle z.1) (mul_le_mul_of_nonneg_left (hle z.2) (hK_nn _))
        (mul_nonneg (hK_nn _) (hi_nn z.2)) (hj_nn z.1)
    have hmeas_k : ∀ k : ℕ, Measurable (fun z : X N × X N =>
        ENNReal.ofReal (g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2))) := fun k =>
      ENNReal.measurable_ofReal.comp
        (((hρ_cont.measurable.mul ((hv_meas.abs.div hρ_cont.measurable).min measurable_const)).comp
            measurable_fst).mul
          (hK_meas.mul
            ((hρ_cont.measurable.mul ((hv_meas.abs.div hρ_cont.measurable).min measurable_const)).comp
              measurable_snd)))
    have hsup : (fun z : X N × X N => ENNReal.ofReal (|v z.1| * (K N α (z.1 - z.2) * |v z.2|))) =
        fun z => ⨆ k : ℕ, ENNReal.ofReal (g_k k z.1 * (K N α (z.1 - z.2) * g_k k z.2)) := by
      funext z
      apply le_antisymm
      · obtain ⟨k₁, hk₁⟩ := exists_nat_ge (|v z.1| / ρ z.1)
        obtain ⟨k₂, hk₂⟩ := exists_nat_ge (|v z.2| / ρ z.2)
        let k := max k₁ k₂
        refine le_iSup_of_le k ?_
        have h1 : g_k k z.1 = |v z.1| := by
          rw [hg_k_eq k z.1, min_eq_left]
          have : |v z.1| / ρ z.1 ≤ (k : ℝ) := hk₁.trans (Nat.cast_le.mpr (le_max_left _ _))
          exact (div_le_iff₀ (hρ_pos z.1)).mp this
        have h2 : g_k k z.2 = |v z.2| := by
          rw [hg_k_eq k z.2, min_eq_left]
          have : |v z.2| / ρ z.2 ≤ (k : ℝ) := hk₂.trans (Nat.cast_le.mpr (le_max_right _ _))
          exact (div_le_iff₀ (hρ_pos z.2)).mp this
        rw [h1, h2]
      · refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
        have h1 : g_k k z.1 ≤ |v z.1| := by rw [hg_k_eq k z.1]; exact min_le_left _ _
        have h2 : g_k k z.2 ≤ |v z.2| := by rw [hg_k_eq k z.2]; exact min_le_left _ _
        have h2_nn : 0 ≤ g_k k z.2 := by
          rw [hg_k_eq k z.2]; exact le_min (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (hρ_pos z.2).le)
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (hK_nn _))
          (mul_nonneg (hK_nn _) h2_nn) (abs_nonneg _)
    rw [hsup, lintegral_iSup hmeas_k hmono]
    exact iSup_le hg_k_bound
  -- Integrability of |v z.1| * (K * |v z.2|), v * K * v, vp * K * vm, vm * K * vp
  have hF_abs_int : Integrable (fun z : X N × X N =>
      |v z.1| * (K N α (z.1 - z.2) * |v z.2|)) μ₂ := by
    have hmeas : AEStronglyMeasurable (fun z : X N × X N =>
        |v z.1| * (K N α (z.1 - z.2) * |v z.2|)) μ₂ :=
      ((hv_meas.abs.comp measurable_fst).mul
        (hK_meas.mul (hv_meas.abs.comp measurable_snd))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (hK_nn _) (abs_nonneg _)))]
    exact lt_of_le_of_lt hF_abs_lint ENNReal.ofReal_lt_top
  have hF_abs_le : (∫ z : X N × X N, |v z.1| * (K N α (z.1 - z.2) * |v z.2|) ∂μ₂) ≤
      (∫ x : X N, (f x) ^ 2) + (306 / (N : ℝ)) * α * M ^ 2 := by
    have hnn_rhs : 0 ≤ (∫ x : X N, (f x) ^ 2) + (306 / (N : ℝ)) * α * M ^ 2 := by
      exact add_nonneg (integral_nonneg fun x => sq_nonneg _) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_abs_int (.of_forall fun z =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (hK_nn _) (abs_nonneg _)))] at hF_abs_lint
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hF_abs_lint
  have hF_sig_int : Integrable (fun z : X N × X N =>
      v z.1 * (K N α (z.1 - z.2) * v z.2)) μ₂ := by
    refine hF_abs_int.mono'
      (((hv_meas.comp measurable_fst).mul
        (hK_meas.mul (hv_meas.comp measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul (K N α (z.1 - z.2)), abs_of_nonneg (hK_nn _)]
  have hvpvm_int : Integrable (fun z : X N × X N =>
      vp z.1 * (K N α (z.1 - z.2) * vm z.2)) μ₂ := by
    refine hF_abs_int.mono'
      (((hvp_meas.comp measurable_fst).mul
        (hK_meas.mul (hvm_meas.comp measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards with z
    have hnn : 0 ≤ vp z.1 * (K N α (z.1 - z.2) * vm z.2) :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (hK_nn _) (le_max_right _ _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (hK_nn _))
      (mul_nonneg (hK_nn _) (le_max_right _ _)) (abs_nonneg _)
  have hvmvp_int : Integrable (fun z : X N × X N =>
      vm z.1 * (K N α (z.1 - z.2) * vp z.2)) μ₂ := by
    refine hF_abs_int.mono'
      (((hvm_meas.comp measurable_fst).mul
        (hK_meas.mul (hvp_meas.comp measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards with z
    have hnn : 0 ≤ vm z.1 * (K N α (z.1 - z.2) * vp z.2) :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (hK_nn _) (le_max_right _ _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hK_nn _))
      (mul_nonneg (hK_nn _) (le_max_right _ _)) (abs_nonneg _)
  -- Evaluate ∫∫ K(x-y) v(y) v(x) = ∫ f^2 using hveq
  have hF_sig_eq : (∫ z : X N × X N, v z.1 * (K N α (z.1 - z.2) * v z.2) ∂μ₂) =
      ∫ x : X N, (f x) ^ 2 := by
    rw [integral_prod _ hF_sig_int]
    simp_rw [integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hveq] with x hx
    have h1 : ∫ y : X N, K N α (x - y) * v y = v x / W x := by
      rw [eq_div_iff (hWpos x).ne', mul_comm]; exact hx.symm
    rw [h1]
    dsimp only [v]
    field_simp [(hWpos x).ne']
    rw [Real.sq_sqrt (hWpos x).le]
    ring
  -- Symmetry swap: ∫ vm(x) K(x-y) vp(y) = ∫ vp(x) K(x-y) vm(y)
  have hswap : (∫ z : X N × X N, vm z.1 * (K N α (z.1 - z.2) * vp z.2) ∂μ₂) =
      ∫ z : X N × X N, vp z.1 * (K N α (z.1 - z.2) * vm z.2) ∂μ₂ := by
    rw [integral_prod _ hvmvp_int, integral_integral_swap hvmvp_int, integral_prod _ hvpvm_int]
    refine integral_congr_ae (.of_forall fun y => ?_)
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    unfold K
    rw [TF046S.riesz_sym α x y]
    ring
  -- Subtract: 4 ∫ K(x-y) vm(y) vp(x) = ∫ |v| K |v| - ∫ v K v ≤ (306 / N) α M^2
  have h4_eq : (∫ z : X N × X N, |v z.1| * (K N α (z.1 - z.2) * |v z.2|) ∂μ₂) -
      (∫ z : X N × X N, v z.1 * (K N α (z.1 - z.2) * v z.2) ∂μ₂) =
      4 * ∫ z : X N × X N, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂ := by
    rw [← integral_sub hF_abs_int hF_sig_int]
    have hpt : (fun z : X N × X N =>
        |v z.1| * (K N α (z.1 - z.2) * |v z.2|) - v z.1 * (K N α (z.1 - z.2) * v z.2)) =
        fun z : X N × X N =>
          2 * (vp z.1 * (K N α (z.1 - z.2) * vm z.2)) +
            2 * (vm z.1 * (K N α (z.1 - z.2) * vp z.2)) := by
      funext z
      have hid := abs_mul_sub_mul_eq (v z.1) (v z.2)
      have hmul := congrArg (fun t => K N α (z.1 - z.2) * t) hid
      dsimp only [vp, vm]
      linear_combination hmul
    rw [hpt, integral_add (hvpvm_int.const_mul 2) (hvmvp_int.const_mul 2),
      integral_const_mul, integral_const_mul, hswap]
    have hcomm : (fun z : X N × X N => vp z.1 * (K N α (z.1 - z.2) * vm z.2)) =
        fun z : X N × X N => K N α (z.1 - z.2) * vm z.2 * vp z.1 := by
      funext z; ring
    rw [hcomm]; ring
  have hbochner : (∫ z : X N × X N, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
      K₃ * α * M ^ 2 := by
    have h4 : 4 * (∫ z : X N × X N, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
        (306 / (N : ℝ)) * α * M ^ 2 := by
      linarith [h4_eq, hF_abs_le, hF_sig_eq]
    have hK3 : K₃ * α * M ^ 2 = ((306 / (N : ℝ)) * α * M ^ 2) / 4 := by
      unfold K₃; ring
    linarith
  -- Convert Bochner integral to iterated lintegral
  have hF_int : Integrable (fun z : X N × X N => K N α (z.1 - z.2) * vm z.2 * vp z.1) μ₂ := by
    refine hvpvm_int.congr (.of_forall fun z => ?_); ring
  have hF_nn : ∀ z : X N × X N, 0 ≤ K N α (z.1 - z.2) * vm z.2 * vp z.1 := fun z =>
    mul_nonneg (mul_nonneg (hK_nn _) (le_max_right _ _)) (le_max_right _ _)
  have hF_meas : Measurable (fun z : X N × X N =>
      ENNReal.ofReal (K N α (z.1 - z.2) * vm z.2 * vp z.1)) :=
    ENNReal.measurable_ofReal.comp
      ((hK_meas.mul (hvm_meas.comp measurable_snd)).mul (hvp_meas.comp measurable_fst))
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * vm y * vp x))
      = ∫⁻ z, ENNReal.ofReal (K N α (z.1 - z.2) * vm z.2 * vp z.1) ∂μ₂ :=
        (lintegral_prod _ hF_meas.aemeasurable).symm
    _ = ENNReal.ofReal (∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) :=
        (ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)).symm
    _ ≤ ENNReal.ofReal (K₃ * α * M ^ 2) := ENNReal.ofReal_le_ofReal hbochner

end TF048Smooth
end
