import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs

open Finset BigOperators

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Elementary Kusmin-Landau 1st-derivative estimate -/

private lemma sin_pi_ge_two_mul {δ θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2)
    (h1 : θ ≤ δ) (h2 : δ ≤ 1 - θ) : 2 * θ ≤ Real.sin (Real.pi * δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstep1 : 2 * θ ≤ Real.sin (Real.pi * θ) := by
    have hm := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith)
    have hmul : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [hpi.ne']
    linarith
  by_cases hhalf : δ ≤ 1 / 2
  · have hmono : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * δ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
    exact hstep1.trans hmono
  · push Not at hhalf
    have hsym : Real.sin (Real.pi * δ) = Real.sin (Real.pi * (1 - δ)) := by
      rw [show Real.pi * (1 - δ) = Real.pi - Real.pi * δ by ring, Real.sin_pi_sub]
    rw [hsym]
    have hmono : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * (1 - δ)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
    exact hstep1.trans hmono

private lemma eC_sub_one_eq (δ : ℝ) :
    eC δ - 1 = Complex.exp ((Real.pi * δ : ℝ) * Complex.I) *
      (2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ)) := by
  unfold eC
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) =
      Complex.exp ((Real.pi * δ : ℝ) * Complex.I) * Complex.exp ((Real.pi * δ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : (1 : ℂ) =
      Complex.exp ((Real.pi * δ : ℝ) * Complex.I) * Complex.exp (-((Real.pi * δ : ℝ) * Complex.I)) := by
    rw [← Complex.exp_add]; simp
  rw [h1]
  conv_lhs => rhs; rw [h2]
  rw [← mul_sub]
  congr 1
  have hpos : Complex.exp ((Real.pi * δ : ℝ) * Complex.I) =
      (Real.cos (Real.pi * δ) : ℂ) + (Real.sin (Real.pi * δ) : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I ((Real.pi * δ : ℝ) : ℂ)
  have hneg : Complex.exp (-((Real.pi * δ : ℝ) * Complex.I)) =
      (Real.cos (Real.pi * δ) : ℂ) - (Real.sin (Real.pi * δ) : ℂ) * Complex.I := by
    have : -((Real.pi * δ : ℝ) * Complex.I) = ((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hpos, hneg]; ring

private lemma inv_eC_sub_one_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (eC δ - 1)⁻¹ =
      ((-1 / 2 : ℝ) : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  set s : ℂ := (Real.sin (Real.pi * δ) : ℂ)
  set c : ℂ := (Real.cos (Real.pi * δ) : ℂ)
  have hs_ne : s ≠ 0 := by dsimp only [s]; exact_mod_cast hsin_pos.ne'
  apply inv_eq_of_mul_eq_one_right
  rw [eC_sub_one_eq]
  have hexp : Complex.exp ((Real.pi * δ : ℝ) * Complex.I) = c + s * Complex.I := by
    simpa [c, s, Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.exp_mul_I ((Real.pi * δ : ℝ) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * δ)
  have hdiv : ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ) = c / s := by
    simp [c, s]
  rw [hexp, hdiv]
  change (c + s * Complex.I) * (2 * Complex.I * s) * (((-1 / 2 : ℝ) : ℂ) - Complex.I / 2 * (c / s)) = 1
  have hhalf : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  rw [hhalf]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hstep : (2 * Complex.I * s) * (-1 / 2 - Complex.I / 2 * (c / s)) = c - s * Complex.I := by
    field_simp [hs_ne]
    linear_combination -c * hI2
  rw [mul_assoc, hstep]
  linear_combination hcs - s ^ 2 * hI2

private lemma norm_inv_eC_sub_one_le {δ θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2)
    (h1 : θ ≤ δ) (h2 : δ ≤ 1 - θ) : ‖(eC δ - 1)⁻¹‖ ≤ 1 / (4 * θ) := by
  have hsin : 2 * θ ≤ Real.sin (Real.pi * δ) := sin_pi_ge_two_mul hθ hθ' h1 h2
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := by linarith
  have hnorm : ‖eC δ - 1‖ = 2 * Real.sin (Real.pi * δ) := by
    rw [eC_sub_one_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos]
  rw [norm_inv, hnorm, one_div]
  exact inv_anti₀ (by positivity) (by linarith)

private lemma cot_pi_sub_nonneg {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (hle : δ₁ ≤ δ₂) (h1 : δ₂ < 1) :
    0 ≤ Real.cos (Real.pi * δ₁) / Real.sin (Real.pi * δ₁) -
        Real.cos (Real.pi * δ₂) / Real.sin (Real.pi * δ₂) := by
  have hs1 : 0 < Real.sin (Real.pi * δ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (Real.pi * δ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hdiff : Real.cos (Real.pi * δ₁) / Real.sin (Real.pi * δ₁) -
      Real.cos (Real.pi * δ₂) / Real.sin (Real.pi * δ₂) =
      Real.sin (Real.pi * δ₂ - Real.pi * δ₁) / (Real.sin (Real.pi * δ₁) * Real.sin (Real.pi * δ₂)) := by
    rw [Real.sin_sub]
    field_simp [hs1.ne', hs2.ne']
  rw [hdiff]
  refine div_nonneg ?_ (mul_pos hs1 hs2).le
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- Abel summation by parts for `∑ n ∈ Ico u v, c n * (z (n+1) - z n)`. -/
private lemma sum_by_parts_Ico {u v : ℕ} (huv : u < v) (c z : ℕ → ℂ) :
    ∑ n ∈ Finset.Ico u v, c n * (z (n + 1) - z n) =
      c (v - 1) * z v - c u * z u +
        ∑ n ∈ Finset.Ico u (v - 1), (c n - c (n + 1)) * z (n + 1) := by
  have hsplit : ∑ n ∈ Finset.Ico u v, c n * (z (n + 1) - z n) =
      (∑ n ∈ Finset.Ico u v, c n * z (n + 1)) - ∑ n ∈ Finset.Ico u v, c n * z n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_; ring
  rw [hsplit]
  have h1 : ∑ n ∈ Finset.Ico u v, c n * z (n + 1) =
      (∑ n ∈ Finset.Ico u (v - 1), c n * z (n + 1)) + c (v - 1) * z v := by
    have hsucc : v - 1 + 1 = v := by omega
    have hIco : Finset.Ico u v = insert (v - 1) (Finset.Ico u (v - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), hsucc, add_comm]
  have h2 : ∑ n ∈ Finset.Ico u v, c n * z n =
      c u * z u + ∑ n ∈ Finset.Ico u (v - 1), c (n + 1) * z (n + 1) := by
    have hIco : Finset.Ico u v = insert u (Finset.Ico (u + 1) v) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
    · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hsub : n - 1 + 1 = n := by omega
      simp only [hsub]
  rw [h1, h2]
  have h3 : (∑ n ∈ Finset.Ico u (v - 1), c n * z (n + 1)) -
      ∑ n ∈ Finset.Ico u (v - 1), c (n + 1) * z (n + 1) =
      ∑ n ∈ Finset.Ico u (v - 1), (c n - c (n + 1)) * z (n + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_; ring
  linear_combination h3

/-- Telescoping sum over `Ico u w`. -/
private lemma sum_sub_succ_Ico {u w : ℕ} (huw : u ≤ w) (h : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico u w, (h n - h (n + 1)) = h u - h w := by
  induction w, huw using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico u (k + 1) = insert k (Finset.Ico u k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    ring

/-- Kusmin-Landau 1st-derivative estimate on a contiguous integer interval `Icc u v`. -/
lemma kusmin_landau_Icc (f : ℕ → ℝ) (u v : ℕ) (huv : u ≤ v) (m : ℤ) (θ : ℝ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2)
    (hmono : ∀ n₁ n₂, u ≤ n₁ → n₁ ≤ n₂ → n₂ < v → f (n₁ + 1) - f n₁ ≤ f (n₂ + 1) - f n₂)
    (hlo : ∀ n, u ≤ n → n < v → (m : ℝ) + θ ≤ f (n + 1) - f n)
    (hhi : ∀ n, u ≤ n → n < v → f (n + 1) - f n ≤ (m : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Icc u v, eC (f n)‖ ≤ 1 / θ + 1 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, norm_eC]
    have : 0 < 1 / θ := by positivity
    linarith
  let g : ℕ → ℝ := fun n => f n - (m : ℝ) * (n : ℝ)
  let δ : ℕ → ℝ := fun n => g (n + 1) - g n
  have heC_eq : ∀ n : ℕ, eC (f n) = eC (g n) := fun n => by
    have hf : f n = g n + ((m * (n : ℤ) : ℤ) : ℝ) := by unfold g; push_cast; ring
    rw [hf, eC_add_int]
  simp_rw [heC_eq]
  have hIcc_split : Finset.Icc u v = insert v (Finset.Ico u v) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc_split, Finset.sum_insert (by simp)]
  have hδ_lo : ∀ n, u ≤ n → n < v → θ ≤ δ n := fun n hn1 hn2 => by
    have h1 := hlo n hn1 hn2
    have hδeq : δ n = f (n + 1) - f n - (m : ℝ) := by unfold δ g; push_cast; ring
    linarith
  have hδ_hi : ∀ n, u ≤ n → n < v → δ n ≤ 1 - θ := fun n hn1 hn2 => by
    have h1 := hhi n hn1 hn2
    have hδeq : δ n = f (n + 1) - f n - (m : ℝ) := by unfold δ g; push_cast; ring
    linarith
  have hδ_mono : ∀ n₁ n₂, u ≤ n₁ → n₁ ≤ n₂ → n₂ < v → δ n₁ ≤ δ n₂ := fun n₁ n₂ h1 h2 h3 => by
    have hm := hmono n₁ n₂ h1 h2 h3
    have hd1 : δ n₁ = f (n₁ + 1) - f n₁ - (m : ℝ) := by unfold δ g; push_cast; ring
    have hd2 : δ n₂ = f (n₂ + 1) - f n₂ - (m : ℝ) := by unfold δ g; push_cast; ring
    linarith
  let c : ℕ → ℂ := fun n => (eC (δ n) - 1)⁻¹
  have hterm : ∀ n ∈ Finset.Ico u v, eC (g n) = c n * (eC (g (n + 1)) - eC (g n)) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hsin : 2 * θ ≤ Real.sin (Real.pi * δ n) :=
      sin_pi_ge_two_mul hθ hθ' (hδ_lo n hn.1 hn.2) (hδ_hi n hn.1 hn.2)
    have hsin_pos : 0 < Real.sin (Real.pi * δ n) := by linarith
    have hs_ne : (Real.sin (Real.pi * δ n) : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
    have hne : eC (δ n) - 1 ≠ 0 := by
      rw [eC_sub_one_eq]
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs_ne)
    have hstep : eC (g (n + 1)) - eC (g n) = eC (g n) * (eC (δ n) - 1) := by
      have hg : g (n + 1) = g n + δ n := by unfold δ; ring
      rw [hg, eC_add]; ring
    rw [hstep]
    change eC (g n) = (eC (δ n) - 1)⁻¹ * (eC (g n) * (eC (δ n) - 1))
    field_simp [hne]
  have hsum_eq : ∑ n ∈ Finset.Ico u v, eC (g n) =
      c (v - 1) * eC (g v) - c u * eC (g u) +
        ∑ n ∈ Finset.Ico u (v - 1), (c n - c (n + 1)) * eC (g (n + 1)) := by
    rw [Finset.sum_congr rfl hterm]
    exact sum_by_parts_Ico hlt c (fun n => eC (g n))
  calc ‖eC (g v) + ∑ n ∈ Finset.Ico u v, eC (g n)‖
      ≤ ‖eC (g v)‖ + ‖∑ n ∈ Finset.Ico u v, eC (g n)‖ := norm_add_le _ _
    _ = 1 + ‖c (v - 1) * eC (g v) - c u * eC (g u) +
          ∑ n ∈ Finset.Ico u (v - 1), (c n - c (n + 1)) * eC (g (n + 1))‖ := by
        rw [norm_eC, hsum_eq]
    _ ≤ 1 + (‖c (v - 1) * eC (g v) - c u * eC (g u)‖ +
          ‖∑ n ∈ Finset.Ico u (v - 1), (c n - c (n + 1)) * eC (g (n + 1))‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ 1 + ((‖c (v - 1)‖ + ‖c u‖) +
          ∑ n ∈ Finset.Ico u (v - 1), ‖c n - c (n + 1)‖) := by
        have hbd1 : ‖c (v - 1) * eC (g v) - c u * eC (g u)‖ ≤ ‖c (v - 1)‖ + ‖c u‖ := by
          calc ‖c (v - 1) * eC (g v) - c u * eC (g u)‖
              ≤ ‖c (v - 1) * eC (g v)‖ + ‖c u * eC (g u)‖ := norm_sub_le _ _
            _ = ‖c (v - 1)‖ + ‖c u‖ := by simp [norm_eC]
        have hbd2 : ‖∑ n ∈ Finset.Ico u (v - 1), (c n - c (n + 1)) * eC (g (n + 1))‖ ≤
            ∑ n ∈ Finset.Ico u (v - 1), ‖c n - c (n + 1)‖ := by
          calc _ ≤ ∑ n ∈ Finset.Ico u (v - 1), ‖(c n - c (n + 1)) * eC (g (n + 1))‖ :=
                norm_sum_le _ _
            _ = ∑ n ∈ Finset.Ico u (v - 1), ‖c n - c (n + 1)‖ := by
                refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_eC, mul_one]
        linarith
    _ ≤ 1 / θ + 1 := by
        have hc_v : ‖c (v - 1)‖ ≤ 1 / (4 * θ) :=
          norm_inv_eC_sub_one_le hθ hθ' (hδ_lo (v - 1) (by omega) (by omega))
            (hδ_hi (v - 1) (by omega) (by omega))
        have hc_u : ‖c u‖ ≤ 1 / (4 * θ) :=
          norm_inv_eC_sub_one_le hθ hθ' (hδ_lo u le_rfl hlt) (hδ_hi u le_rfl hlt)
        let cotD : ℕ → ℝ := fun n => Real.cos (Real.pi * δ n) / Real.sin (Real.pi * δ n)
        have hdiff_eq : ∀ n ∈ Finset.Ico u (v - 1),
            ‖c n - c (n + 1)‖ = (1 / 2) * (cotD n - cotD (n + 1)) := by
          intro n hn
          simp only [Finset.mem_Ico] at hn
          have h0n : 0 < δ n := lt_of_lt_of_le hθ (hδ_lo n hn.1 (by omega))
          have h1n : δ n < 1 := lt_of_le_of_lt (hδ_hi n hn.1 (by omega)) (by linarith)
          have h0n1 : 0 < δ (n + 1) := lt_of_lt_of_le hθ (hδ_lo (n + 1) (by omega) (by omega))
          have h1n1 : δ (n + 1) < 1 := lt_of_le_of_lt (hδ_hi (n + 1) (by omega) (by omega)) (by linarith)
          have hcn := inv_eC_sub_one_eq h0n h1n
          have hcn1 := inv_eC_sub_one_eq h0n1 h1n1
          have hsub : c n - c (n + 1) =
              -(Complex.I / 2) * ((cotD n - cotD (n + 1) : ℝ) : ℂ) := by
            change (eC (δ n) - 1)⁻¹ - (eC (δ (n + 1)) - 1)⁻¹ = _
            rw [hcn, hcn1, Complex.ofReal_sub]
            change _ = -(Complex.I / 2) *
              (((Real.cos (Real.pi * δ n) / Real.sin (Real.pi * δ n) : ℝ) : ℂ) -
               ((Real.cos (Real.pi * δ (n + 1)) / Real.sin (Real.pi * δ (n + 1)) : ℝ) : ℂ))
            ring
          rw [hsub, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs]
          have hnn : 0 ≤ cotD n - cotD (n + 1) :=
            cot_pi_sub_nonneg h0n (hδ_mono n (n + 1) hn.1 (by omega) (by omega)) h1n1
          rw [abs_of_nonneg hnn]
        have hsum_tele : ∑ n ∈ Finset.Ico u (v - 1), ‖c n - c (n + 1)‖ =
            (1 / 2) * (cotD u - cotD (v - 1)) := by
          rw [Finset.sum_congr rfl hdiff_eq, ← Finset.mul_sum, sum_sub_succ_Ico (by omega) cotD]
        rw [hsum_tele]
        have hcot_u : |cotD u| ≤ 1 / (2 * θ) := by
          unfold cotD
          have hsin : 2 * θ ≤ Real.sin (Real.pi * δ u) :=
            sin_pi_ge_two_mul hθ hθ' (hδ_lo u le_rfl hlt) (hδ_hi u le_rfl hlt)
          have hsin_pos : 0 < Real.sin (Real.pi * δ u) := by linarith
          rw [abs_div, abs_of_pos hsin_pos]
          calc |Real.cos (Real.pi * δ u)| / Real.sin (Real.pi * δ u)
              ≤ 1 / Real.sin (Real.pi * δ u) :=
                div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
            _ ≤ 1 / (2 * θ) := one_div_le_one_div_of_le (by positivity) hsin
        have hcot_v : |cotD (v - 1)| ≤ 1 / (2 * θ) := by
          unfold cotD
          have hsin : 2 * θ ≤ Real.sin (Real.pi * δ (v - 1)) :=
            sin_pi_ge_two_mul hθ hθ' (hδ_lo (v - 1) (by omega) (by omega))
              (hδ_hi (v - 1) (by omega) (by omega))
          have hsin_pos : 0 < Real.sin (Real.pi * δ (v - 1)) := by linarith
          rw [abs_div, abs_of_pos hsin_pos]
          calc |Real.cos (Real.pi * δ (v - 1))| / Real.sin (Real.pi * δ (v - 1))
              ≤ 1 / Real.sin (Real.pi * δ (v - 1)) :=
                div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
            _ ≤ 1 / (2 * θ) := one_div_le_one_div_of_le (by positivity) hsin
        have h1u : cotD u ≤ 1 / (2 * θ) := (le_abs_self _).trans hcot_u
        have h1v : -cotD (v - 1) ≤ 1 / (2 * θ) := (neg_le_abs _).trans hcot_v
        have halg : 1 / (4 * θ) + 1 / (4 * θ) + 1 / 2 * (1 / (2 * θ) + 1 / (2 * θ)) = 1 / θ := by
          field_simp [hθ.ne']; ring
        linarith

/-! ### 2. Van der Corput 2nd-derivative estimate (`vdc_second_deriv`) -/

private lemma disc_diff_bounds {f f' f'' : ℝ → ℝ} {a b : ℕ} {lo hi : ℝ}
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lo ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), f'' t ≤ hi)
    {n₁ n₂ : ℕ} (ha : a ≤ n₁) (h12 : n₁ ≤ n₂) (hb : n₂ + 1 ≤ b) :
    lo * ((n₂ : ℝ) - (n₁ : ℝ)) ≤ (f ((n₂ + 1 : ℕ) : ℝ) - f (n₂ : ℝ)) -
      (f ((n₁ + 1 : ℕ) : ℝ) - f (n₁ : ℝ)) ∧
    (f ((n₂ + 1 : ℕ) : ℝ) - f (n₂ : ℝ)) - (f ((n₁ + 1 : ℕ) : ℝ) - f (n₁ : ℝ)) ≤
      hi * ((n₂ : ℝ) - (n₁ : ℝ)) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun t => f (t + 1) - f t
  let g' : ℝ → ℝ := fun t => f' (t + 1) - f' t
  have hg_deriv : ∀ t ∈ Set.Icc (n₁ : ℝ) (n₂ : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : t ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨le_trans (by exact_mod_cast ha) ht.1, le_trans ht.2 (by exact_mod_cast (show n₂ ≤ b by omega))⟩
    have hn2b : (n₂ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have ht2 : t + 1 ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨by linarith [ht1.1], by linarith [ht.2]⟩
    have hd1 : HasDerivAt (fun s => f (s + 1)) (f' (t + 1)) t := by
      simpa [Function.comp_def] using (hf' (t + 1) ht2).comp t ((hasDerivAt_id t).add_const (1 : ℝ))
    exact hd1.sub (hf' t ht1)
  have hcont : ContinuousOn g (Set.Icc (n₁ : ℝ) (n₂ : ℝ)) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hltR : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hltR hcont
    (fun t ht => hg_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hξ1 : (a : ℝ) ≤ ξ := le_trans (by exact_mod_cast ha) hξ.1.le
  have hξ2 : ξ + 1 ≤ (b : ℝ) := by
    have hn2b : (n₂ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb
    linarith [hξ.2]
  have hf'_cont : ContinuousOn f' (Set.Icc ξ (ξ + 1)) := fun t ht =>
    (hf'' t ⟨le_trans hξ1 ht.1, le_trans ht.2 hξ2⟩).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : ξ < ξ + 1) hf'_cont
    (fun t ht => hf'' t ⟨le_trans hξ1 ht.1.le, le_trans ht.2.le hξ2⟩)
  have hη_mem : η ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨le_trans hξ1 hη.1.le, le_trans hη.2.le hξ2⟩
  have hg'_eq : g' ξ = f'' η := by
    have h1 : f'' η = (f' (ξ + 1) - f' ξ) / (ξ + 1 - ξ) := hslope2
    rw [show ξ + 1 - ξ = 1 by ring, div_one] at h1
    exact h1.symm
  have hdiff_eq : (f ((n₂ + 1 : ℕ) : ℝ) - f (n₂ : ℝ)) - (f ((n₁ + 1 : ℕ) : ℝ) - f (n₁ : ℝ)) =
      f'' η * ((n₂ : ℝ) - (n₁ : ℝ)) := by
    have hpos : (n₂ : ℝ) - (n₁ : ℝ) ≠ 0 := sub_ne_zero.mpr hltR.ne'
    have hgs : g (n₂ : ℝ) - g (n₁ : ℝ) = g' ξ * ((n₂ : ℝ) - (n₁ : ℝ)) := by
      rw [hslope]; field_simp [hpos]
    rw [← hg'_eq]
    simpa [g, Nat.cast_add, Nat.cast_one] using hgs
  rw [hdiff_eq]
  have hpos : 0 ≤ (n₂ : ℝ) - (n₁ : ℝ) := by linarith
  exact ⟨mul_le_mul_of_nonneg_right (hlo η hη_mem) hpos,
    mul_le_mul_of_nonneg_right (hhi η hη_mem) hpos⟩

private lemma vdc_second_deriv_pos (f f' f'' : ℝ → ℝ) (a b : ℕ) (hab : a < b)
    (lam₂ C₂ : ℝ) (hlam : 0 < lam₂) (hC₂ : 1 ≤ C₂)
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₂ ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), f'' t ≤ C₂ * lam₂) :
    ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖ ≤
      20 * C₂ * (((b : ℝ) - (a : ℝ)) * Real.sqrt lam₂ + 1 / Real.sqrt lam₂) := by
  have hsqrt_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam
  by_cases hbig : 1 / 4 ≤ lam₂
  · have hsqrt_ge : 1 / 2 ≤ Real.sqrt lam₂ := by
      have h1 : Real.sqrt (1 / 4) ≤ Real.sqrt lam₂ := Real.sqrt_le_sqrt hbig
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have htriv : ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖ ≤ (b : ℝ) - (a : ℝ) := by
      calc ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖
          ≤ ∑ n ∈ Finset.Ioc a b, ‖eC (f (n : ℝ))‖ := norm_sum_le _ _
        _ = ((Finset.Ioc a b).card : ℝ) := by simp [norm_eC]
        _ = (b : ℝ) - (a : ℝ) := by rw [Nat.card_Ioc, Nat.cast_sub hab.le]
    have hba_pos : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
    have hinv_nn : (0 : ℝ) ≤ 1 / Real.sqrt lam₂ := by positivity
    have hmul : (b : ℝ) - (a : ℝ) ≤ 2 * (((b : ℝ) - (a : ℝ)) * Real.sqrt lam₂) := by nlinarith
    nlinarith
  push Not at hbig
  set θ : ℝ := Real.sqrt lam₂ with hθ_def
  have hθ_pos : 0 < θ := hsqrt_pos
  have hθ_lt : θ < 1 / 2 := by
    have h1 : θ ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hθ_def, Real.sq_sqrt hlam.le]; linarith
    nlinarith
  have hθ_sq : θ ^ 2 = lam₂ := Real.sq_sqrt hlam.le
  have hone_le_inv : 1 ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  by_cases hlen1 : b = a + 1
  · subst hlen1
    have hcard : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hcard, Finset.sum_singleton, norm_eC]
    have hba_nn : (0 : ℝ) ≤ (((a + 1 : ℕ) : ℝ) - (a : ℝ)) * θ := by push_cast; nlinarith
    have hinv_gt : 2 ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith
    nlinarith
  have hlt1 : a + 1 < b := by omega
  have hIoc_split : Finset.Ioc a b = insert b (Finset.Ioc a (b - 1)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  let Δ : ℕ → ℝ := fun n => f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)
  have hΔ_bd : ∀ n₁ n₂, a ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ b - 1 →
      lam₂ * ((n₂ : ℝ) - (n₁ : ℝ)) ≤ Δ n₂ - Δ n₁ ∧
      Δ n₂ - Δ n₁ ≤ C₂ * lam₂ * ((n₂ : ℝ) - (n₁ : ℝ)) := fun n₁ n₂ h1 h2 h3 =>
    disc_diff_bounds hf' hf'' hlo hhi h1 h2 (by omega)
  have hΔ_mono : ∀ n₁ n₂, a ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ b - 1 → Δ n₁ ≤ Δ n₂ := fun n₁ n₂ h1 h2 h3 => by
    have h := (hΔ_bd n₁ n₂ h1 h2 h3).1
    have hnn : 0 ≤ lam₂ * ((n₂ : ℝ) - (n₁ : ℝ)) :=
      mul_nonneg hlam.le (sub_nonneg.mpr (by exact_mod_cast h2))
    linarith
  let m₀ : ℤ := ⌊Δ (a + 1)⌋
  let m₁ : ℤ := ⌊Δ (b - 1)⌋
  have hm₀_le : m₀ ≤ m₁ := Int.floor_mono (hΔ_mono (a + 1) (b - 1) (by omega) (by omega) le_rfl)
  let S : Finset ℕ := Finset.Ioc a (b - 1)
  let G : ℤ → Finset ℕ := fun m => S.filter (fun n => (m : ℝ) + θ ≤ Δ n ∧ Δ n ≤ (m : ℝ) + 1 - θ)
  let B : ℤ → Finset ℕ := fun m => S.filter (fun n => (m : ℝ) - θ < Δ n ∧ Δ n < (m : ℝ) + θ)
  have hG_disj : Set.PairwiseDisjoint (Finset.Icc m₀ m₁ : Set ℤ) G := by
    intro m _ m' _ hne
    change Disjoint (G m) (G m')
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [G, Finset.mem_filter] at hn hn'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hn.2.2, hn'.2.1]
    · have : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hn.2.1, hn'.2.2]
  have hB_disj : Set.PairwiseDisjoint (Finset.Icc m₀ (m₁ + 1) : Set ℤ) B := by
    intro m _ m' _ hne
    change Disjoint (B m) (B m')
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [B, Finset.mem_filter] at hn hn'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hn.2.2, hn'.2.1]
    · have : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hn.2.1, hn'.2.2]
  have hGB_disj : Disjoint ((Finset.Icc m₀ m₁).biUnion G) ((Finset.Icc m₀ (m₁ + 1)).biUnion B) := by
    rw [Finset.disjoint_left]
    intro n hnG hnB
    rw [Finset.mem_biUnion] at hnG hnB
    obtain ⟨m, _, hmG⟩ := hnG
    obtain ⟨m', _, hmB⟩ := hnB
    simp only [G, B, Finset.mem_filter] at hmG hmB
    rcases lt_trichotomy m' m with hlt | rfl | hgt
    · have : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hmG.2.1, hmB.2.2]
    · linarith [hmG.2.1, hmB.2.2]
    · have : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hmG.2.2, hmB.2.1]
  have hS_eq : S = ((Finset.Icc m₀ m₁).biUnion G) ∪ ((Finset.Icc m₀ (m₁ + 1)).biUnion B) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, G, B, Finset.mem_filter]
    constructor
    · intro hnS
      have hn1 : a + 1 ≤ n := by simp only [S, Finset.mem_Ioc] at hnS; omega
      have hn2 : n ≤ b - 1 := by simp only [S, Finset.mem_Ioc] at hnS; omega
      let m : ℤ := ⌊Δ n⌋
      have hm_lo : m₀ ≤ m := Int.floor_mono (hΔ_mono (a + 1) n (by omega) hn1 hn2)
      have hm_hi : m ≤ m₁ := Int.floor_mono (hΔ_mono n (b - 1) (by omega) hn2 le_rfl)
      have hfl1 : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
      have hfl2 : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
      by_cases hc1 : Δ n < (m : ℝ) + θ
      · exact Or.inr ⟨m, ⟨hm_lo, by omega⟩, hnS, by linarith, hc1⟩
      · push Not at hc1
        by_cases hc2 : Δ n ≤ (m : ℝ) + 1 - θ
        · exact Or.inl ⟨m, ⟨hm_lo, hm_hi⟩, hnS, hc1, hc2⟩
        · push Not at hc2
          refine Or.inr ⟨m + 1, ⟨by omega, by omega⟩, hnS, ?_, ?_⟩
          · push_cast; linarith
          · push_cast; linarith
    · rintro (⟨_, _, hnS, _⟩ | ⟨_, _, hnS, _⟩) <;> exact hnS
  have hG_bd : ∀ m ∈ Finset.Icc m₀ m₁, ‖∑ n ∈ G m, eC (f (n : ℝ))‖ ≤ 3 / (2 * θ) := by
    intro m _
    by_cases hne : (G m).Nonempty
    · let u := (G m).min' hne
      let v := (G m).max' hne
      have huv : u ≤ v := Finset.min'_le _ _ (Finset.max'_mem _ hne)
      have hu_mem : u ∈ G m := Finset.min'_mem _ hne
      have hv_mem : v ∈ G m := Finset.max'_mem _ hne
      have hu_S : a + 1 ≤ u ∧ u ≤ b - 1 := by
        have := (Finset.mem_filter.mp hu_mem).1; simp only [S, Finset.mem_Ioc] at this; omega
      have hv_S : a + 1 ≤ v ∧ v ≤ b - 1 := by
        have := (Finset.mem_filter.mp hv_mem).1; simp only [S, Finset.mem_Ioc] at this; omega
      have hGm_eq : G m = Finset.Icc u v := by
        ext n
        simp only [Finset.mem_Icc]
        constructor
        · intro hn; exact ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
        · rintro ⟨h1, h2⟩
          refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
          · simp only [S, Finset.mem_Ioc]; omega
          · exact le_trans (Finset.mem_filter.mp hu_mem).2.1
              (hΔ_mono u n (by omega) h1 (by omega))
          · exact le_trans (hΔ_mono n v (by omega) h2 hv_S.2)
              (Finset.mem_filter.mp hv_mem).2.2
      rw [hGm_eq]
      have hkl := kusmin_landau_Icc (fun n => f (n : ℝ)) u v huv m θ hθ_pos hθ_lt.le
        (fun n₁ n₂ h1 h2 h3 => hΔ_mono n₁ n₂ (by omega) h2 (by omega))
        (fun n h1 h2 => by
          have hn : n ∈ G m := by rw [hGm_eq]; exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
          exact (Finset.mem_filter.mp hn).2.1)
        (fun n h1 h2 => by
          have hn : n ∈ G m := by rw [hGm_eq]; exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
          exact (Finset.mem_filter.mp hn).2.2)
      have h32 : 1 / θ + 1 / (2 * θ) = 3 / (2 * θ) := by field_simp [hθ_pos.ne']; ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
      positivity
  have hB_bd : ∀ m ∈ Finset.Icc m₀ (m₁ + 1), ‖∑ n ∈ B m, eC (f (n : ℝ))‖ ≤ 5 / (2 * θ) := by
    intro m _
    by_cases hne : (B m).Nonempty
    · let u := (B m).min' hne
      let v := (B m).max' hne
      have hu_mem : u ∈ B m := Finset.min'_mem _ hne
      have hv_mem : v ∈ B m := Finset.max'_mem _ hne
      have hu_S : a + 1 ≤ u ∧ u ≤ b - 1 := by
        have := (Finset.mem_filter.mp hu_mem).1; simp only [S, Finset.mem_Ioc] at this; omega
      have hv_S : a + 1 ≤ v ∧ v ≤ b - 1 := by
        have := (Finset.mem_filter.mp hv_mem).1; simp only [S, Finset.mem_Ioc] at this; omega
      have huv : u ≤ v := Finset.min'_le _ _ hv_mem
      have hsub : B m ⊆ Finset.Icc u v := fun n hn =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have hcard_le : ((B m).card : ℝ) ≤ (v : ℝ) - (u : ℝ) + 1 := by
        have hc : (B m).card ≤ v + 1 - u := by
          simpa [Nat.card_Icc] using Finset.card_le_card hsub
        have : ((B m).card : ℝ) ≤ ((v + 1 - u : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
        linarith
      have hgap : lam₂ * ((v : ℝ) - (u : ℝ)) ≤ 2 * θ := by
        have h1 := (hΔ_bd u v (by omega) huv hv_S.2).1
        have h2 := (Finset.mem_filter.mp hu_mem).2.1
        have h3 := (Finset.mem_filter.mp hv_mem).2.2
        linarith
      have hvu : (v : ℝ) - (u : ℝ) ≤ 2 / θ := by
        rw [le_div_iff₀ hθ_pos]
        have hmul : θ * ((v : ℝ) - (u : ℝ)) = (lam₂ * ((v : ℝ) - (u : ℝ))) / θ := by
          rw [← hθ_sq]; field_simp [hθ_pos.ne']
        have hdiv : (lam₂ * ((v : ℝ) - (u : ℝ))) / θ ≤ (2 * θ) / θ :=
          div_le_div_of_nonneg_right hgap hθ_pos.le
        have h2 : (2 * θ) / θ = 2 := by field_simp [hθ_pos.ne']
        linarith
      have hnorm : ‖∑ n ∈ B m, eC (f (n : ℝ))‖ ≤ ((B m).card : ℝ) := by
        calc _ ≤ ∑ n ∈ B m, ‖eC (f (n : ℝ))‖ := norm_sum_le _ _
          _ = ((B m).card : ℝ) := by simp [norm_eC]
      have h52 : 2 / θ + 1 / (2 * θ) = 5 / (2 * θ) := by field_simp [hθ_pos.ne']; ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
      positivity
  have hS_norm : ‖∑ n ∈ S, eC (f (n : ℝ))‖ ≤
      ((Finset.Icc m₀ m₁).card : ℝ) * (3 / (2 * θ)) +
      ((Finset.Icc m₀ (m₁ + 1)).card : ℝ) * (5 / (2 * θ)) := by
    rw [hS_eq, Finset.sum_union hGB_disj, Finset.sum_biUnion hG_disj, Finset.sum_biUnion hB_disj]
    calc ‖(∑ m ∈ Finset.Icc m₀ m₁, ∑ n ∈ G m, eC (f (n : ℝ))) +
            ∑ m ∈ Finset.Icc m₀ (m₁ + 1), ∑ n ∈ B m, eC (f (n : ℝ))‖
        ≤ ‖∑ m ∈ Finset.Icc m₀ m₁, ∑ n ∈ G m, eC (f (n : ℝ))‖ +
            ‖∑ m ∈ Finset.Icc m₀ (m₁ + 1), ∑ n ∈ B m, eC (f (n : ℝ))‖ := norm_add_le _ _
      _ ≤ (∑ m ∈ Finset.Icc m₀ m₁, ‖∑ n ∈ G m, eC (f (n : ℝ))‖) +
            ∑ m ∈ Finset.Icc m₀ (m₁ + 1), ‖∑ n ∈ B m, eC (f (n : ℝ))‖ :=
          (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ (∑ _m ∈ Finset.Icc m₀ m₁, (3 / (2 * θ))) +
            ∑ _m ∈ Finset.Icc m₀ (m₁ + 1), (5 / (2 * θ)) :=
          (add_le_add (Finset.sum_le_sum hG_bd) (Finset.sum_le_sum hB_bd))
      _ = ((Finset.Icc m₀ m₁).card : ℝ) * (3 / (2 * θ)) +
            ((Finset.Icc m₀ (m₁ + 1)).card : ℝ) * (5 / (2 * θ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard1 : ((Finset.Icc m₀ m₁).card : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ m₁ + 1 - m₀ := by omega
    have hcast : (((m₁ + 1 - m₀).toNat : ℤ) : ℝ) = ((m₁ + 1 - m₀ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [Int.cast_natCast] at hcast
    rw [hcast]; push_cast; ring
  have hcard2 : ((Finset.Icc m₀ (m₁ + 1)).card : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) + 2 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ m₁ + 1 + 1 - m₀ := by omega
    have hcast : (((m₁ + 1 + 1 - m₀).toNat : ℤ) : ℝ) = ((m₁ + 1 + 1 - m₀ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [Int.cast_natCast] at hcast
    rw [hcast]; push_cast; ring
  have hm_diff : ((m₁ - m₀ : ℤ) : ℝ) ≤ C₂ * lam₂ * ((b : ℝ) - (a : ℝ)) + 1 := by
    have h1 : (m₁ : ℝ) ≤ Δ (b - 1) := Int.floor_le _
    have h2 : Δ (a + 1) - 1 < (m₀ : ℝ) := by linarith [Int.lt_floor_add_one (Δ (a + 1))]
    have h3 := (hΔ_bd (a + 1) (b - 1) (by omega) (by omega) le_rfl).2
    have hba : ((b - 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
    have hmul : C₂ * lam₂ * (((b - 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ)) ≤
        C₂ * lam₂ * ((b : ℝ) - (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    push_cast; linarith
  have htotal : ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖ ≤
      (4 * ((m₁ - m₀ : ℤ) : ℝ) + 7) / θ := by
    have hb_not_mem : b ∉ S := by simp only [S, Finset.mem_Ioc]; omega
    rw [hIoc_split, Finset.sum_insert hb_not_mem]
    calc ‖eC (f (b : ℝ)) + ∑ n ∈ S, eC (f (n : ℝ))‖
        ≤ ‖eC (f (b : ℝ))‖ + ‖∑ n ∈ S, eC (f (n : ℝ))‖ := norm_add_le _ _
      _ ≤ 1 / (2 * θ) + (((m₁ - m₀ : ℤ) : ℝ) + 1) * (3 / (2 * θ)) +
            (((m₁ - m₀ : ℤ) : ℝ) + 2) * (5 / (2 * θ)) := by
          rw [norm_eC, ← hcard1, ← hcard2]; linarith [hS_norm, hone_le_inv]
      _ = (4 * ((m₁ - m₀ : ℤ) : ℝ) + 7) / θ := by field_simp [hθ_pos.ne']; ring
  calc ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖
      ≤ (4 * ((m₁ - m₀ : ℤ) : ℝ) + 7) / θ := htotal
    _ ≤ (4 * (C₂ * lam₂ * ((b : ℝ) - (a : ℝ)) + 1) + 7) / θ :=
        div_le_div_of_nonneg_right (by linarith) hθ_pos.le
    _ = 4 * C₂ * (((b : ℝ) - (a : ℝ)) * θ) + 11 * (1 / θ) := by
        rw [← hθ_sq]; field_simp [hθ_pos.ne']; ring
    _ ≤ 20 * C₂ * (((b : ℝ) - (a : ℝ)) * θ + 1 / θ) := by
        have hba_nn : (0 : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * θ := by
          have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
          nlinarith
        have hinv_nn : (0 : ℝ) ≤ 1 / θ := by positivity
        nlinarith

/-- General 2nd-derivative van der Corput bound (`(1/2, 1/2)` exponent pair). -/
theorem vdc_second_deriv (f f' f'' : ℝ → ℝ) (a b : ℕ) (hab : a < b)
    (lam₂ C₂ : ℝ) (hlam : 0 < lam₂) (hC₂ : 1 ≤ C₂)
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hcont'' : ContinuousOn f'' (Set.Icc (a : ℝ) (b : ℝ)))
    (hlo : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₂ ≤ |f'' t|)
    (hhi : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), |f'' t| ≤ C₂ * lam₂) :
    ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖ ≤
      20 * C₂ * (((b : ℝ) - (a : ℝ)) * Real.sqrt lam₂ + 1 / Real.sqrt lam₂) := by
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
  have hsign : (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 < f'' t) ∨
      (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), f'' t < 0) := by
    have ha_ne : f'' (a : ℝ) ≠ 0 := by
      have := hlo (a : ℝ) ⟨le_rfl, habR⟩
      intro h0; rw [h0, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne ha_ne with hneg | hpos
    · right
      intro t ht
      by_contra hge; push Not at hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f'' (a : ℝ)) (f'' t) := ⟨hneg.le, hge⟩
      have hsub : Set.Icc (a : ℝ) t ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
        Set.Icc_subset_Icc_right ht.2
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hcont''.mono hsub) h0_mem
      have := hlo c (hsub hc); rw [hc0, abs_zero] at this; linarith
    · left
      intro t ht
      by_contra hle; push Not at hle
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f'' t) (f'' (a : ℝ)) := ⟨hle, hpos.le⟩
      have hsub : Set.Icc (a : ℝ) t ⊆ Set.Icc (a : ℝ) (b : ℝ) :=
        Set.Icc_subset_Icc_right ht.2
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hcont''.mono hsub) h0_mem
      have := hlo c (hsub hc); rw [hc0, abs_zero] at this; linarith
  rcases hsign with hpos | hneg
  · exact vdc_second_deriv_pos f f' f'' a b hab lam₂ C₂ hlam hC₂ hf' hf''
      (fun t ht => by simpa [abs_of_pos (hpos t ht)] using hlo t ht)
      (fun t ht => by simpa [abs_of_pos (hpos t ht)] using hhi t ht)
  · have hconj : ‖∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))‖ =
        ‖∑ n ∈ Finset.Ioc a b, eC (-f (n : ℝ))‖ := by
      have h1 : (∑ n ∈ Finset.Ioc a b, eC (-f (n : ℝ))) =
          starRingEnd ℂ (∑ n ∈ Finset.Ioc a b, eC (f (n : ℝ))) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun n _ => (conj_eC (f (n : ℝ))).symm
      rw [h1, Complex.norm_conj]
    rw [hconj]
    exact vdc_second_deriv_pos (fun t => -f t) (fun t => -f' t) (fun t => -f'' t) a b hab
      lam₂ C₂ hlam hC₂
      (fun t ht => (hf' t ht).neg)
      (fun t ht => (hf'' t ht).neg)
      (fun t ht => by simpa [abs_of_neg (hneg t ht)] using hlo t ht)
      (fun t ht => by simpa [abs_of_neg (hneg t ht)] using hhi t ht)

/-! ### 3. Exponential sum `∑ e(A / n)` (`vdc_inv_sum`) -/

theorem vdc_inv_sum :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ) (N N₁ : ℕ), 0 < A → 1 ≤ N → N < N₁ → N₁ ≤ 2 * N →
        ‖∑ n ∈ Finset.Ioc N N₁, eC (A / (n : ℝ))‖ ≤
          C * (Real.sqrt (A / (N : ℝ)) + ((N : ℝ) ^ 2) / A) := by
  refine ⟨720, by norm_num, fun A N N₁ hA hN hlt hle => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1le : (N₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hle
  let f : ℝ → ℝ := fun t => A / t
  let f' : ℝ → ℝ := fun t => -A / t ^ 2
  let f'' : ℝ → ℝ := fun t => 2 * A / t ^ 3
  have hf' : ∀ t ∈ Set.Icc (N : ℝ) (N₁ : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1
    have h1 := (hasDerivAt_inv htpos.ne').const_mul A
    convert h1 using 1
    · ext x; simp [f, div_eq_mul_inv]
    · simp [f', div_eq_mul_inv]
  have hf'' : ∀ t ∈ Set.Icc (N : ℝ) (N₁ : ℝ), HasDerivAt f' (f'' t) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h1 := (hpow.inv (pow_ne_zero 2 htpos.ne')).const_mul (-A)
    convert h1 using 1
    · ext x; simp [f', div_eq_mul_inv]
    · simp only [f'']; field_simp [htpos.ne']
  have hcont'' : ContinuousOn f'' (Set.Icc (N : ℝ) (N₁ : ℝ)) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_pow 3) fun t ht => ?_
    exact pow_ne_zero 3 (lt_of_lt_of_le hNpos ht.1).ne'
  by_cases hA_ge : (N : ℝ) ^ 2 / 2 ≤ A
  · let lam₂ : ℝ := A / (4 * (N : ℝ) ^ 3)
    have hlam : 0 < lam₂ := by positivity
    have hlo : ∀ t ∈ Set.Icc (N : ℝ) (N₁ : ℝ), lam₂ ≤ |f'' t| := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1
      have ht2N : t ≤ 2 * (N : ℝ) := ht.2.trans hN1le
      have hf2pos : 0 < f'' t := by unfold f''; positivity
      rw [abs_of_pos hf2pos]
      unfold lam₂ f''
      have hcube : t ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
        calc t ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ htpos.le ht2N 3
          _ = 8 * (N : ℝ) ^ 3 := by ring
      calc A / (4 * (N : ℝ) ^ 3) = 2 * A / (8 * (N : ℝ) ^ 3) := by ring
        _ ≤ 2 * A / t ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
    have hhi : ∀ t ∈ Set.Icc (N : ℝ) (N₁ : ℝ), |f'' t| ≤ 8 * lam₂ := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1
      have hf2pos : 0 < f'' t := by unfold f''; positivity
      rw [abs_of_pos hf2pos]
      unfold lam₂ f''
      have hcube : (N : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hNpos.le ht.1 3
      calc 2 * A / t ^ 3 ≤ 2 * A / (N : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
        _ = 8 * (A / (4 * (N : ℝ) ^ 3)) := by ring
    have hvdc := vdc_second_deriv f f' f'' N N₁ hlt lam₂ 8 hlam (by norm_num) hf' hf'' hcont'' hlo hhi
    have hterm1 : ((N₁ : ℝ) - (N : ℝ)) * Real.sqrt lam₂ ≤ (1 / 2) * Real.sqrt (A / (N : ℝ)) := by
      have hdiff : (N₁ : ℝ) - (N : ℝ) ≤ (N : ℝ) := by linarith
      have hsq : Real.sqrt lam₂ = Real.sqrt (A / (N : ℝ)) / (2 * (N : ℝ)) := by
        unfold lam₂
        have heq : A / (4 * (N : ℝ) ^ 3) = (A / (N : ℝ)) / (2 * (N : ℝ)) ^ 2 := by
          field_simp [hNpos.ne']; ring
        rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      rw [hsq]
      calc ((N₁ : ℝ) - (N : ℝ)) * (Real.sqrt (A / (N : ℝ)) / (2 * (N : ℝ)))
          ≤ (N : ℝ) * (Real.sqrt (A / (N : ℝ)) / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = (1 / 2) * Real.sqrt (A / (N : ℝ)) := by field_simp [hNpos.ne']
    have hterm2 : 1 / Real.sqrt lam₂ ≤ 4 * Real.sqrt (A / (N : ℝ)) := by
      have hsq : 1 / Real.sqrt lam₂ = 2 * Real.sqrt ((N : ℝ) ^ 3 / A) := by
        unfold lam₂
        have heq : 1 / Real.sqrt (A / (4 * (N : ℝ) ^ 3)) = Real.sqrt (4 * (N : ℝ) ^ 3 / A) := by
          rw [one_div, ← Real.sqrt_inv, inv_div]
        rw [heq, show 4 * (N : ℝ) ^ 3 / A = 2 ^ 2 * ((N : ℝ) ^ 3 / A) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hsq]
      have hcomp : (N : ℝ) ^ 3 / A ≤ 4 * (A / (N : ℝ)) := by
        rw [div_le_iff₀ hA]
        have h4 : 4 * (A / (N : ℝ)) * A = 4 * A ^ 2 / (N : ℝ) := by ring
        rw [h4, le_div_iff₀ hNpos]
        have hsqA : (N : ℝ) ^ 4 ≤ 4 * A ^ 2 := by nlinarith
        linarith
      have hsr : Real.sqrt ((N : ℝ) ^ 3 / A) ≤ 2 * Real.sqrt (A / (N : ℝ)) := by
        calc Real.sqrt ((N : ℝ) ^ 3 / A) ≤ Real.sqrt (4 * (A / (N : ℝ))) := Real.sqrt_le_sqrt hcomp
          _ = 2 * Real.sqrt (A / (N : ℝ)) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num)]
      linarith
    have hnn : 0 ≤ (N : ℝ) ^ 2 / A := by positivity
    calc ‖∑ n ∈ Finset.Ioc N N₁, eC (A / (n : ℝ))‖
        ≤ 20 * 8 * (((N₁ : ℝ) - (N : ℝ)) * Real.sqrt lam₂ + 1 / Real.sqrt lam₂) := hvdc
      _ ≤ 20 * 8 * ((1 / 2) * Real.sqrt (A / (N : ℝ)) + 4 * Real.sqrt (A / (N : ℝ))) := by
          gcongr
      _ = 720 * Real.sqrt (A / (N : ℝ)) := by ring
      _ ≤ 720 * (Real.sqrt (A / (N : ℝ)) + (N : ℝ) ^ 2 / A) := by linarith
  · push Not at hA_ge
    let θ : ℝ := A / (4 * (N : ℝ) ^ 2)
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ 1 / 2 := by
      unfold θ; rw [div_le_iff₀ (by positivity)]; linarith
    have hIoc_eq : Finset.Ioc N N₁ = Finset.Icc (N + 1) N₁ := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc_eq]
    have hmono : ∀ n₁ n₂, N + 1 ≤ n₁ → n₁ ≤ n₂ → n₂ < N₁ →
        A / ((n₁ + 1 : ℕ) : ℝ) - A / (n₁ : ℝ) ≤ A / ((n₂ + 1 : ℕ) : ℝ) - A / (n₂ : ℝ) := by
      intro n₁ n₂ h1 h2 h3
      have hpos : ∀ t ∈ Set.Icc (N : ℝ) (N₁ : ℝ), (0 : ℝ) ≤ f'' t := fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le hNpos ht.1
        unfold f''; positivity
      have hub : ∀ t ∈ Set.Icc (N : ℝ) (N₁ : ℝ), f'' t ≤ 2 * A / (N : ℝ) ^ 3 := fun t ht => by
        unfold f''
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hNpos.le ht.1 3)
      have hdb := (disc_diff_bounds hf' hf'' hpos hub (by omega) h2 (by omega)).1
      simp only [zero_mul, sub_nonneg, f] at hdb
      exact hdb
    have hslope_bd : ∀ n, N + 1 ≤ n → n < N₁ →
        (-1 : ℤ) + θ ≤ A / ((n + 1 : ℕ) : ℝ) - A / (n : ℝ) ∧
        A / ((n + 1 : ℕ) : ℝ) - A / (n : ℝ) ≤ (-1 : ℤ) + 1 - θ := by
      intro n hn1 hn2
      have hn_mem1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N ≤ n by omega)
      have hn_mem2 : (n : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast (show n + 1 ≤ N₁ by omega)
      have hf_cont : ContinuousOn f (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun t ht =>
        (hf' t ⟨le_trans hn_mem1 ht.1, le_trans ht.2 hn_mem2⟩).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (n : ℝ) < (n : ℝ) + 1)
        hf_cont (fun t ht => hf' t ⟨le_trans hn_mem1 ht.1.le, le_trans ht.2.le hn_mem2⟩)
      have hdiff_eq : A / ((n + 1 : ℕ) : ℝ) - A / (n : ℝ) = -A / ξ ^ 2 := by
        have h1 : f' ξ = (f ((n : ℝ) + 1) - f (n : ℝ)) / ((n : ℝ) + 1 - (n : ℝ)) := hslope
        rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one] at h1
        simpa [f, f', Nat.cast_add, Nat.cast_one] using h1.symm
      rw [hdiff_eq]
      have hξ_lo : (N : ℝ) ≤ ξ := le_trans hn_mem1 hξ.1.le
      have hξ_hi : ξ ≤ 2 * (N : ℝ) := le_trans hξ.2.le (le_trans hn_mem2 hN1le)
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hNpos hξ_lo
      have hsq_lo : (N : ℝ) ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hNpos.le hξ_lo 2
      have hsq_hi : ξ ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
        calc ξ ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ hξ_pos.le hξ_hi 2
          _ = 4 * (N : ℝ) ^ 2 := by ring
      have h1 : A / ξ ^ 2 ≤ A / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hA.le (by positivity) hsq_lo
      have h2 : A / (4 * (N : ℝ) ^ 2) ≤ A / ξ ^ 2 :=
        div_le_div_of_nonneg_left hA.le (by positivity) hsq_hi
      have h3 : A / (N : ℝ) ^ 2 < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have h4 : θ < 1 / 8 := by
        unfold θ; rw [div_lt_iff₀ (by positivity)]; linarith
      constructor
      · push_cast; unfold θ; rw [neg_div]; linarith
      · push_cast; unfold θ; rw [neg_div]; linarith
    have hkl := kusmin_landau_Icc (fun n => A / (n : ℝ)) (N + 1) N₁ (by omega) (-1) θ hθ_pos hθ_le
      hmono (fun n h1 h2 => (hslope_bd n h1 h2).1) (fun n h1 h2 => (hslope_bd n h1 h2).2)
    have hinv_eq : 1 / θ = 4 * ((N : ℝ) ^ 2 / A) := by unfold θ; field_simp [hA.ne', hNpos.ne']
    have hgt2 : 2 ≤ (N : ℝ) ^ 2 / A := by rw [le_div_iff₀ hA]; linarith
    have hsq_nn : 0 ≤ Real.sqrt (A / (N : ℝ)) := Real.sqrt_nonneg _
    linarith

/-! ### 4. Power-sum helper and Weyl-van der Corput A-process (`weyl_diff`) -/

lemma sum_Ioc_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (Q : ℕ) :
    ∑ q ∈ Finset.Ioc 0 Q, ((q : ℝ) ^ (-α)) ≤ (1 / (1 - α)) * ((Q : ℝ) ^ (1 - α)) := by
  have h1m : 0 < 1 - α := by linarith
  have hterm : ∀ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) ^ (-α) ≤ (1 / (1 - α)) * ((q : ℝ) ^ (1 - α) - ((q - 1 : ℕ) : ℝ) ^ (1 - α)) := by
    intro q hq
    simp only [Finset.mem_Ioc] at hq
    rcases eq_or_lt_of_le (show 1 ≤ q by omega) with rfl | hq2
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1m.ne', sub_zero, mul_one]
      rw [one_le_div h1m]; linarith
    · have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      have hqm1_lt : ((q - 1 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast (show q - 1 < q by omega)
      have hhd : ∀ t ∈ Set.Icc ((q - 1 : ℕ) : ℝ) (q : ℝ),
          HasDerivAt (fun x : ℝ => x ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le hqm1_pos ht.1
        have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl htpos.ne')
        simpa [sub_sub_cancel_left] using h
      have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc ((q - 1 : ℕ) : ℝ) (q : ℝ)) :=
        fun t ht => (hhd t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - α))
        (fun x : ℝ => (1 - α) * x ^ (-α)) hqm1_lt hcont
        (fun t ht => hhd t ⟨ht.1.le, ht.2.le⟩)
      have hdiff1 : (q : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hdiff1, div_one] at hslope
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hqm1_pos hξ.1.le
      have hmono : (q : ℝ) ^ (-α) ≤ ξ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
      have hmul : (1 - α) * (q : ℝ) ^ (-α) ≤ (q : ℝ) ^ (1 - α) - ((q - 1 : ℕ) : ℝ) ^ (1 - α) := by
        calc (1 - α) * (q : ℝ) ^ (-α) ≤ (1 - α) * ξ ^ (-α) :=
              mul_le_mul_of_nonneg_left hmono h1m.le
          _ = (q : ℝ) ^ (1 - α) - ((q - 1 : ℕ) : ℝ) ^ (1 - α) := hslope
      rw [one_div_mul_eq_div, le_div_iff₀ h1m]
      linarith
  have htele : ∀ n : ℕ,
      ∑ q ∈ Finset.Ioc 0 n, ((q : ℝ) ^ (1 - α) - ((q - 1 : ℕ) : ℝ) ^ (1 - α)) = (n : ℝ) ^ (1 - α) := by
    intro n
    induction n with
    | zero => simp [Real.zero_rpow h1m.ne']
    | succ k ih =>
      have hIoc : Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]
      simp
  calc ∑ q ∈ Finset.Ioc 0 Q, ((q : ℝ) ^ (-α))
      ≤ ∑ q ∈ Finset.Ioc 0 Q, (1 / (1 - α)) * ((q : ℝ) ^ (1 - α) - ((q - 1 : ℕ) : ℝ) ^ (1 - α)) :=
        Finset.sum_le_sum hterm
    _ = (1 / (1 - α)) * ∑ q ∈ Finset.Ioc 0 Q, ((q : ℝ) ^ (1 - α) - ((q - 1 : ℕ) : ℝ) ^ (1 - α)) := by
        rw [← Finset.mul_sum]
    _ = (1 / (1 - α)) * ((Q : ℝ) ^ (1 - α)) := by rw [htele Q]

private lemma sum_range_offdiag_le (Q : ℕ) (T : ℕ → ℝ) (hT : ∀ h, 0 ≤ T h) :
    ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
      (if q₁ = q₂ then (0 : ℝ) else T (max q₁ q₂ - min q₁ q₂)) ≤
    2 * (Q : ℝ) * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
  have hrow : ∀ q₁ ∈ Finset.range Q,
      ∑ q₂ ∈ Finset.range Q, (if q₁ = q₂ then (0 : ℝ) else T (max q₁ q₂ - min q₁ q₂)) ≤
        2 * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
    intro q₁ hq₁
    have hq₁_lt : q₁ < Q := Finset.mem_range.mp hq₁
    have hsplit : ∑ q₂ ∈ Finset.range Q,
        (if q₁ = q₂ then (0 : ℝ) else T (max q₁ q₂ - min q₁ q₂)) =
        (∑ q₂ ∈ (Finset.range Q).filter (fun q₂ => q₂ < q₁), T (q₁ - q₂)) +
        (∑ q₂ ∈ (Finset.range Q).filter (fun q₂ => q₁ < q₂), T (q₂ - q₁)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rcases lt_trichotomy q₂ q₁ with hlt | rfl | hgt
      · simp [hlt, hlt.ne', not_lt.mpr hlt.le, max_eq_left hlt.le, min_eq_right hlt.le]
      · simp
      · simp [hgt, hgt.ne, not_lt.mpr hgt.le, max_eq_right hgt.le, min_eq_left hgt.le]
    rw [hsplit]
    have hleft : ∑ q₂ ∈ (Finset.range Q).filter (fun q₂ => q₂ < q₁), T (q₁ - q₂) ≤
        ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
      have hinj : Set.InjOn (fun q₂ => q₁ - q₂)
          (((Finset.range Q).filter (fun q₂ => q₂ < q₁)) : Set ℕ) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        dsimp only at hxy; omega
      have hsub : ((Finset.range Q).filter (fun q₂ => q₂ < q₁)).image (fun q₂ => q₁ - q₂) ⊆
          Finset.Ioc 0 (Q - 1) := by
        intro h hh; rw [Finset.mem_image] at hh; obtain ⟨q₂, hq₂, rfl⟩ := hh
        simp only [Finset.mem_filter, Finset.mem_range] at hq₂; simp only [Finset.mem_Ioc]; omega
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => hT h
    have hright : ∑ q₂ ∈ (Finset.range Q).filter (fun q₂ => q₁ < q₂), T (q₂ - q₁) ≤
        ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
      have hinj : Set.InjOn (fun q₂ => q₂ - q₁)
          (((Finset.range Q).filter (fun q₂ => q₁ < q₂)) : Set ℕ) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        dsimp only at hxy; omega
      have hsub : ((Finset.range Q).filter (fun q₂ => q₁ < q₂)).image (fun q₂ => q₂ - q₁) ⊆
          Finset.Ioc 0 (Q - 1) := by
        intro h hh; rw [Finset.mem_image] at hh; obtain ⟨q₂, hq₂, rfl⟩ := hh
        simp only [Finset.mem_filter, Finset.mem_range] at hq₂; simp only [Finset.mem_Ioc]; omega
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => hT h
    linarith
  calc _ ≤ ∑ _q₁ ∈ Finset.range Q, (2 * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h) :=
        Finset.sum_le_sum hrow
    _ = 2 * (Q : ℝ) * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Weyl-van der Corput differencing inequality (A-process). -/
lemma weyl_diff (f : ℕ → ℝ) (a b Q : ℕ) (hab : a ≤ b) (hQ : 1 ≤ Q) :
    ‖∑ n ∈ Finset.Ioc a b, eC (f n)‖ ^ 2 ≤
      ((((b - a : ℕ) : ℝ) + (Q : ℝ)) / (Q : ℝ)) *
        (((b - a : ℕ) : ℝ) +
          2 * ∑ h ∈ Finset.Ioc 0 (Q - 1), ‖∑ n ∈ Finset.Ioc a (b - h), eC (f (n + h) - f n)‖) := by
  let S : ℂ := ∑ n ∈ Finset.Ioc a b, eC (f n)
  let z : ℤ → ℂ := fun m => if (a : ℤ) < m ∧ m ≤ (b : ℤ) then eC (f m.toNat) else 0
  let M : Finset ℤ := Finset.Ioc ((a : ℤ) - (Q : ℤ)) (b : ℤ)
  have hS_shift : ∀ q ∈ Finset.range Q, S = ∑ m ∈ M, z (m + (q : ℤ)) := by
    intro q hq
    have hq_lt : q < Q := Finset.mem_range.mp hq
    have hfilt : ∑ m ∈ M, z (m + (q : ℤ)) =
        ∑ m ∈ M.filter (fun m => (a : ℤ) < m + (q : ℤ) ∧ m + (q : ℤ) ≤ (b : ℤ)),
          eC (f (m + (q : ℤ)).toNat) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun n _ => (n : ℤ) - (q : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp only [Finset.mem_filter, M, Finset.mem_Ioc]; omega
    · intro n₁ _ n₂ _ h; omega
    · intro m hm
      simp only [Finset.mem_filter, M, Finset.mem_Ioc] at hm
      exact ⟨(m + (q : ℤ)).toNat, by simp only [Finset.mem_Ioc]; omega, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      have h1 : ((n : ℤ) - (q : ℤ) + (q : ℤ)).toNat = n := by omega
      rw [h1]
  have hQS : (Q : ℂ) * S = ∑ m ∈ M, ∑ q ∈ Finset.range Q, z (m + (q : ℤ)) := by
    rw [Finset.sum_comm]
    calc (Q : ℂ) * S = ∑ _q ∈ Finset.range Q, S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ q ∈ Finset.range Q, ∑ m ∈ M, z (m + (q : ℤ)) := Finset.sum_congr rfl hS_shift
  have hcardM : (M.card : ℝ) = ((b - a : ℕ) : ℝ) + (Q : ℝ) := by
    unfold M; rw [Int.card_Ioc]
    have hnn : 0 ≤ (b : ℤ) - ((a : ℤ) - (Q : ℤ)) := by omega
    have hcast : ((((b : ℤ) - ((a : ℤ) - (Q : ℤ))).toNat : ℤ) : ℝ) =
        (((b : ℤ) - ((a : ℤ) - (Q : ℤ)) : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hnn]
    rw [Int.cast_natCast] at hcast
    rw [hcast, Nat.cast_sub hab]; push_cast; ring
  have hCS : ((Q : ℝ) * ‖S‖) ^ 2 ≤
      (M.card : ℝ) * ∑ m ∈ M, ‖∑ q ∈ Finset.range Q, z (m + (q : ℤ))‖ ^ 2 := by
    have h1 : (Q : ℝ) * ‖S‖ ≤ ∑ m ∈ M, ‖∑ q ∈ Finset.range Q, z (m + (q : ℤ))‖ := by
      calc (Q : ℝ) * ‖S‖ = ‖(Q : ℂ) * S‖ := by rw [norm_mul, Complex.norm_natCast]
        _ = ‖∑ m ∈ M, ∑ q ∈ Finset.range Q, z (m + (q : ℤ))‖ := by rw [hQS]
        _ ≤ ∑ m ∈ M, ‖∑ q ∈ Finset.range Q, z (m + (q : ℤ))‖ := norm_sum_le _ _
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans sq_sum_le_card_mul_sum_sq
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := fun w => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hexpand : ∑ m ∈ M, ‖∑ q ∈ Finset.range Q, z (m + (q : ℤ))‖ ^ 2 =
      ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
        (∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ)))).re := by
    have hsum_c : ∑ m ∈ M, (∑ q₁ ∈ Finset.range Q, z (m + (q₁ : ℤ))) *
          starRingEnd ℂ (∑ q₂ ∈ Finset.range Q, z (m + (q₂ : ℤ))) =
        ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
          ∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ))) := by
      calc _ = ∑ m ∈ M, ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
              z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ))) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
        _ = ∑ q₁ ∈ Finset.range Q, ∑ m ∈ M, ∑ q₂ ∈ Finset.range Q,
              z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ))) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
    have hre := congrArg Complex.re hsum_c
    rw [Complex.re_sum, Complex.re_sum] at hre
    simp_rw [hnorm_sq]
    rw [hre]
    exact Finset.sum_congr rfl fun q₁ _ => Complex.re_sum _ _
  have hpair_ge : ∀ q₁ q₂ : ℕ, q₁ < Q → q₂ < Q → q₂ ≤ q₁ →
      ∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ))) =
        ∑ n ∈ Finset.Ioc a (b - (q₁ - q₂)), eC (f (n + (q₁ - q₂)) - f n) := by
    intro q₁ q₂ hq₁ hq₂ hle
    have hfilt : ∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ))) =
        ∑ m ∈ M.filter (fun m => (a : ℤ) < m + (q₂ : ℤ) ∧ m + (q₁ : ℤ) ≤ (b : ℤ)),
          eC (f (m + (q₁ : ℤ)).toNat - f (m + (q₂ : ℤ)).toNat) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hc : (a : ℤ) < m + (q₂ : ℤ) ∧ m + (q₁ : ℤ) ≤ (b : ℤ)
      · have hc1 : (a : ℤ) < m + (q₁ : ℤ) ∧ m + (q₁ : ℤ) ≤ (b : ℤ) := ⟨by omega, hc.2⟩
        have hc2 : (a : ℤ) < m + (q₂ : ℤ) ∧ m + (q₂ : ℤ) ≤ (b : ℤ) := ⟨hc.1, by omega⟩
        simp [z, hc, hc1, hc2, conj_eC, eC_sub, eC_neg]
      · simp only [hc, ↓reduceIte]
        by_cases hc1 : (a : ℤ) < m + (q₁ : ℤ) ∧ m + (q₁ : ℤ) ≤ (b : ℤ)
        · have hc2 : ¬((a : ℤ) < m + (q₂ : ℤ) ∧ m + (q₂ : ℤ) ≤ (b : ℤ)) := by omega
          simp [z, hc1, hc2]
        · simp [z, hc1]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun n _ => (n : ℤ) - (q₂ : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp only [Finset.mem_filter, M, Finset.mem_Ioc]; omega
    · intro n₁ _ n₂ _ h'; omega
    · intro m hm
      simp only [Finset.mem_filter, M, Finset.mem_Ioc] at hm
      exact ⟨(m + (q₂ : ℤ)).toNat, by simp only [Finset.mem_Ioc]; omega, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      have h1 : ((n : ℤ) - (q₂ : ℤ) + (q₁ : ℤ)).toNat = n + (q₁ - q₂) := by omega
      have h2 : ((n : ℤ) - (q₂ : ℤ) + (q₂ : ℤ)).toNat = n := by omega
      rw [h1, h2]
  let T : ℕ → ℝ := fun h => ‖∑ n ∈ Finset.Ioc a (b - h), eC (f (n + h) - f n)‖
  have hinner_norm : ∀ q₁ q₂ : ℕ, q₁ < Q → q₂ < Q →
      (∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ)))).re ≤
        if q₁ = q₂ then ((b - a : ℕ) : ℝ) else T (max q₁ q₂ - min q₁ q₂) := by
    intro q₁ q₂ hq₁ hq₂
    by_cases heq : q₁ = q₂
    · subst heq
      simp only [↓reduceIte, hpair_ge q₁ q₁ hq₁ hq₁ le_rfl]
      simp [eC_zero, Nat.card_Ioc]
    · simp only [heq, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hconj : ∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ))) =
            starRingEnd ℂ (∑ m ∈ M, z (m + (q₂ : ℤ)) * starRingEnd ℂ (z (m + (q₁ : ℤ)))) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]
        rw [hconj, Complex.conj_re, hpair_ge q₂ q₁ hq₂ hq₁ hlt.le,
          max_eq_right hlt.le, min_eq_left hlt.le]
        exact Complex.re_le_norm _
      · rw [hpair_ge q₁ q₂ hq₁ hq₂ hgt.le, max_eq_left hgt.le, min_eq_right hgt.le]
        exact Complex.re_le_norm _
  have hdouble_le :
      ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
        (∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ)))).re ≤
      (Q : ℝ) * ((b - a : ℕ) : ℝ) + 2 * (Q : ℝ) * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
    calc _ ≤ ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
            (if q₁ = q₂ then ((b - a : ℕ) : ℝ) else T (max q₁ q₂ - min q₁ q₂)) :=
          Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ =>
            hinner_norm q₁ q₂ (Finset.mem_range.mp hq₁) (Finset.mem_range.mp hq₂)
      _ = (Q : ℝ) * ((b - a : ℕ) : ℝ) +
            ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
              (if q₁ = q₂ then (0 : ℝ) else T (max q₁ q₂ - min q₁ q₂)) := by
          have h1 : ∀ q₁ ∈ Finset.range Q,
              ∑ q₂ ∈ Finset.range Q, (if q₁ = q₂ then ((b - a : ℕ) : ℝ) else T (max q₁ q₂ - min q₁ q₂)) =
              ((b - a : ℕ) : ℝ) +
                ∑ q₂ ∈ Finset.range Q, (if q₁ = q₂ then (0 : ℝ) else T (max q₁ q₂ - min q₁ q₂)) := by
            intro q₁ hq₁
            have hsp : ∀ q₂,
                (if q₁ = q₂ then ((b - a : ℕ) : ℝ) else T (max q₁ q₂ - min q₁ q₂)) =
                (if q₁ = q₂ then ((b - a : ℕ) : ℝ) else 0) +
                (if q₁ = q₂ then (0 : ℝ) else T (max q₁ q₂ - min q₁ q₂)) := fun q₂ => by
              split_ifs <;> ring
            simp_rw [hsp, Finset.sum_add_distrib]
            simp [Finset.sum_ite_eq, hq₁]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ (Q : ℝ) * ((b - a : ℕ) : ℝ) + 2 * (Q : ℝ) * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h := by
          gcongr; exact sum_range_offdiag_le Q T (fun _ => norm_nonneg _)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hmain : (Q : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      (((b - a : ℕ) : ℝ) + (Q : ℝ)) *
        ((Q : ℝ) * (((b - a : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h)) := by
    calc (Q : ℝ) ^ 2 * ‖S‖ ^ 2 = ((Q : ℝ) * ‖S‖) ^ 2 := by ring
      _ ≤ (M.card : ℝ) * ∑ m ∈ M, ‖∑ q ∈ Finset.range Q, z (m + (q : ℤ))‖ ^ 2 := hCS
      _ = (((b - a : ℕ) : ℝ) + (Q : ℝ)) *
            ∑ q₁ ∈ Finset.range Q, ∑ q₂ ∈ Finset.range Q,
              (∑ m ∈ M, z (m + (q₁ : ℤ)) * starRingEnd ℂ (z (m + (q₂ : ℤ)))).re := by
          rw [hcardM, hexpand]
      _ ≤ (((b - a : ℕ) : ℝ) + (Q : ℝ)) *
            ((Q : ℝ) * ((b - a : ℕ) : ℝ) + 2 * (Q : ℝ) * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h) :=
          mul_le_mul_of_nonneg_left hdouble_le (by positivity)
      _ = _ := by ring
  have hdiv : ‖S‖ ^ 2 ≤
      ((((b - a : ℕ) : ℝ) + (Q : ℝ)) *
        ((Q : ℝ) * (((b - a : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h))) / (Q : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) ^ 2)]; linarith
  calc ‖S‖ ^ 2 ≤ _ := hdiv
    _ = ((((b - a : ℕ) : ℝ) + (Q : ℝ)) / (Q : ℝ)) *
          (((b - a : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ioc 0 (Q - 1), T h) := by
        field_simp [hQpos.ne']

end

end IwaniecLaborde
