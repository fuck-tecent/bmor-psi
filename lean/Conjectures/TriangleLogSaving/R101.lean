import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)| ≤ 2 * |(x - y) / 2| * 1 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by positivity)
  have h4 : 2 * |(x - y) / 2| * 1 = |x - y| := by
    rw [mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  linarith

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h3 : 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| ≤ 2 * 1 * |(x - y) / 2| := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by positivity)
  have h4 : 2 * 1 * |(x - y) / 2| = |x - y| := by
    rw [mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  linarith

private lemma abs_cos_sq_sub_le (x y : ℝ) :
    |Real.cos (Real.pi * x / 2) ^ 2 - Real.cos (Real.pi * y / 2) ^ 2| ≤ Real.pi * |x - y| := by
  have hfac : Real.cos (Real.pi * x / 2) ^ 2 - Real.cos (Real.pi * y / 2) ^ 2 =
      (Real.cos (Real.pi * x / 2) - Real.cos (Real.pi * y / 2)) *
      (Real.cos (Real.pi * x / 2) + Real.cos (Real.pi * y / 2)) := by ring
  rw [hfac, abs_mul]
  have h1 : |Real.cos (Real.pi * x / 2) - Real.cos (Real.pi * y / 2)| ≤
      |Real.pi * x / 2 - Real.pi * y / 2| := abs_cos_sub_cos_le _ _
  have h2 : |Real.cos (Real.pi * x / 2) + Real.cos (Real.pi * y / 2)| ≤ 2 := by
    have htri := abs_add_le (Real.cos (Real.pi * x / 2)) (Real.cos (Real.pi * y / 2))
    linarith [Real.abs_cos_le_one (Real.pi * x / 2), Real.abs_cos_le_one (Real.pi * y / 2)]
  have h3 : |Real.pi * x / 2 - Real.pi * y / 2| = (Real.pi / 2) * |x - y| := by
    rw [show Real.pi * x / 2 - Real.pi * y / 2 = (Real.pi / 2) * (x - y) by ring,
      abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
  have hmul : |Real.cos (Real.pi * x / 2) - Real.cos (Real.pi * y / 2)| *
      |Real.cos (Real.pi * x / 2) + Real.cos (Real.pi * y / 2)| ≤
      ((Real.pi / 2) * |x - y|) * 2 :=
    mul_le_mul (h3 ▸ h1) h2 (abs_nonneg _) (by positivity)
  linarith

private lemma g_lip_aux (x y : ℝ) (hx : |x| ≤ 1) (hy : ¬ |y| ≤ 1) :
    |(if |x| ≤ 1 then Real.cos (Real.pi * x / 2) ^ 2 else 0) -
     (if |y| ≤ 1 then Real.cos (Real.pi * y / 2) ^ 2 else 0)| ≤ Real.pi * |x - y| := by
  simp only [hx, hy, ↓reduceIte, sub_zero]
  have hx' := abs_le.1 hx
  push Not at hy
  rcases lt_abs.1 hy with hy_gt | hy_lt
  · have hcos1 : Real.cos (Real.pi * 1 / 2) ^ 2 = 0 := by
      rw [mul_one, Real.cos_pi_div_two, zero_pow (by norm_num)]
    have h1 := abs_cos_sq_sub_le x 1
    rw [hcos1, sub_zero] at h1
    have hdist : |x - 1| ≤ |x - y| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdist (le_of_lt Real.pi_pos)
    linarith
  · have hcos1 : Real.cos (Real.pi * (-1) / 2) ^ 2 = 0 := by
      rw [show Real.pi * (-1) / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two, zero_pow (by norm_num)]
    have h1 := abs_cos_sq_sub_le x (-1)
    rw [hcos1, sub_zero] at h1
    have hdist : |x - (-1)| ≤ |x - y| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdist (le_of_lt Real.pi_pos)
    linarith

private lemma g_lip (x y : ℝ) :
    |(if |x| ≤ 1 then Real.cos (Real.pi * x / 2) ^ 2 else 0) -
     (if |y| ≤ 1 then Real.cos (Real.pi * y / 2) ^ 2 else 0)| ≤ Real.pi * |x - y| := by
  by_cases hx : |x| ≤ 1
  · by_cases hy : |y| ≤ 1
    · simp only [hx, hy, ↓reduceIte]
      exact abs_cos_sq_sub_le x y
    · exact g_lip_aux x y hx hy
  · by_cases hy : |y| ≤ 1
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact g_lip_aux y x hy hx
    · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg _)

private lemma cover_bound {M : ℕ} {γ : Fin M → ℝ} {B u v : ℝ} (N : ℕ)
    (hunit : ∀ t : ℝ,
      ((Finset.univ.filter (fun a : Fin M => t ≤ γ a ∧ γ a < t + 1)).card : ℝ) ≤ B)
    (huv : v < u + (N : ℝ)) :
    ((Finset.univ.filter (fun a : Fin M => u ≤ γ a ∧ γ a ≤ v)).card : ℝ) ≤ (N : ℝ) * B := by
  have hsub : Finset.univ.filter (fun a : Fin M => u ≤ γ a ∧ γ a ≤ v) ⊆
      (Finset.range N).biUnion
        (fun k => Finset.univ.filter (fun a : Fin M => u + (k : ℝ) ≤ γ a ∧ γ a < u + (k : ℝ) + 1)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_biUnion]
    refine ⟨⌊γ a - u⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact (Nat.floor_lt (by linarith [ha.2.1])).2 (by linarith [ha.2.2])
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ?_, ?_⟩
      · have h1 := Nat.floor_le (by linarith [ha.2.1] : 0 ≤ γ a - u)
        linarith
      · have h2 := Nat.lt_floor_add_one (γ a - u)
        linarith
  have hcard : (Finset.univ.filter (fun a : Fin M => u ≤ γ a ∧ γ a ≤ v)).card ≤
      ∑ k ∈ Finset.range N,
        (Finset.univ.filter (fun a : Fin M => u + (k : ℝ) ≤ γ a ∧ γ a < u + (k : ℝ) + 1)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcardR : ((Finset.univ.filter (fun a : Fin M => u ≤ γ a ∧ γ a ≤ v)).card : ℝ) ≤
      ∑ k ∈ Finset.range N,
        ((Finset.univ.filter (fun a : Fin M => u + (k : ℝ) ≤ γ a ∧ γ a < u + (k : ℝ) + 1)).card : ℝ) := by
    exact_mod_cast hcard
  calc
    ((Finset.univ.filter (fun a : Fin M => u ≤ γ a ∧ γ a ≤ v)).card : ℝ)
        ≤ ∑ k ∈ Finset.range N,
            ((Finset.univ.filter (fun a : Fin M => u + (k : ℝ) ≤ γ a ∧ γ a < u + (k : ℝ) + 1)).card : ℝ) := hcardR
    _ ≤ ∑ _k ∈ Finset.range N, B := Finset.sum_le_sum fun k _ => hunit (u + (k : ℝ))
    _ = (N : ℝ) * B := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem Conjectures.TriangleLogSaving.R101 : (∀ (C1 : ℝ), 0 < C1 →
  ∃ C2 : ℝ, 0 < C2 ∧
    ∀ (T L ε φ : ℝ) (M : ℕ) (γ : Fin M → ℝ),
      10 ≤ T → 1 ≤ L → 0 < ε → ε ≤ 1 / 10 →
      let f : ℝ → ℝ := fun t => t + (ε / L) * Real.sin (L * t - φ)
      let K : ℕ := ⌊Real.sqrt T⌋₊
      let g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
      (∀ t : ℝ, |f t - t| ≤ ε / L) ∧ StrictMono f ∧
      ((∀ t : ℝ, ((Finset.univ.filter (fun a : Fin M => t ≤ γ a ∧ γ a < t + 1)).card : ℝ) ≤ C1 * Real.log T) →
        let QT : ℂ := ∑ j : Fin K,
          (∑ a : Fin M, ((g (f (γ a) - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2
        let Qstar : ℂ := ∑ j : Fin K,
          (∑ a : Fin M, ((g (γ a - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2
        ‖QT - Qstar‖ ≤ C2 * (ε / L) * (K : ℝ) * (Real.log T) ^ 2)) := by
  intro C1 hC1
  refine ⟨32 * Real.pi * C1 ^ 2, by positivity, ?_⟩
  intro T L ε φ M γ hT hL hε hε10
  dsimp only
  set f : ℝ → ℝ := fun t => t + (ε / L) * Real.sin (L * t - φ)
  set K : ℕ := ⌊Real.sqrt T⌋₊
  set g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
  have hLpos : 0 < L := by linarith
  have hεL_pos : 0 < ε / L := div_pos hε hLpos
  have hεL_le : ε / L ≤ 1 / 10 := by
    rw [div_le_iff₀ hLpos]
    linarith
  have hf_shift : ∀ t : ℝ, |f t - t| ≤ ε / L := by
    intro t
    have hsub : f t - t = (ε / L) * Real.sin (L * t - φ) := by dsimp only [f]; ring
    rw [hsub, abs_mul, abs_of_pos hεL_pos]
    have h1 := Real.abs_sin_le_one (L * t - φ)
    nlinarith
  have hf_mono : StrictMono f := by
    intro t1 t2 ht
    have hdiff : f t2 - f t1 =
        (t2 - t1) + (ε / L) * (Real.sin (L * t2 - φ) - Real.sin (L * t1 - φ)) := by
      dsimp only [f]
      ring
    have hsin : |Real.sin (L * t2 - φ) - Real.sin (L * t1 - φ)| ≤ L * (t2 - t1) := by
      have h1 := abs_sin_sub_sin_le (L * t2 - φ) (L * t1 - φ)
      have h2 : (L * t2 - φ) - (L * t1 - φ) = L * (t2 - t1) := by ring
      rw [h2, abs_of_pos (mul_pos hLpos (sub_pos.2 ht))] at h1
      exact h1
    have hlow := (abs_le.1 hsin).1
    have hmul : -(ε * (t2 - t1)) ≤ (ε / L) * (Real.sin (L * t2 - φ) - Real.sin (L * t1 - φ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlow (le_of_lt hεL_pos)
      have h2 : (ε / L) * -(L * (t2 - t1)) = -(ε * (t2 - t1)) := by
        have hLne : L ≠ 0 := ne_of_gt hLpos
        calc
          (ε / L) * -(L * (t2 - t1)) = -(ε * ((L / L) * (t2 - t1))) := by ring
          _ = -(ε * (t2 - t1)) := by rw [div_self hLne, one_mul]
      linarith
    nlinarith
  refine ⟨hf_shift, hf_mono, ?_⟩
  intro hunit
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    dsimp only [g]
    split_ifs <;> positivity
  have hg_le1 : ∀ t : ℝ, g t ≤ 1 := by
    intro t
    dsimp only [g]
    split_ifs
    · exact Real.cos_sq_le_one _
    · norm_num
  have hnorm_e : ∀ a : Fin M, ‖Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))‖ = 1 := by
    intro a
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hslice : ∀ j : Fin K,
      ‖(∑ a : Fin M, ((g (f (γ a) - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2 -
       (∑ a : Fin M, ((g (γ a - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2‖
      ≤ 32 * Real.pi * C1 ^ 2 * (ε / L) * (Real.log T) ^ 2 := by
    intro j
    set c : ℝ := T + (j.1 : ℝ) + 1 / 2
    set S : Finset (Fin M) :=
      Finset.univ.filter (fun a : Fin M => c - 3 / 2 ≤ γ a ∧ γ a ≤ c + 3 / 2)
    have hS_card : (S.card : ℝ) ≤ 4 * C1 * Real.log T := by
      have hcov := cover_bound 4 hunit (u := c - 3 / 2) (v := c + 3 / 2) (by norm_num; linarith)
      have h4 : ((4 : ℕ) : ℝ) * (C1 * Real.log T) = 4 * C1 * Real.log T := by push_cast; ring
      linarith
    have hout : ∀ a : Fin M, a ∉ S → g (f (γ a) - c) = 0 ∧ g (γ a - c) = 0 := by
      intro a ha
      have hfar : ¬ (c - 3 / 2 ≤ γ a ∧ γ a ≤ c + 3 / 2) := by
        intro h
        exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
      have habs_g : ¬ |γ a - c| ≤ 1 := by
        intro h
        have hlr := abs_le.1 h
        exact hfar ⟨by linarith, by linarith⟩
      have habs_f : ¬ |f (γ a) - c| ≤ 1 := by
        intro h
        have hlr := abs_le.1 h
        have hsh := abs_le.1 (hf_shift (γ a))
        exact hfar ⟨by linarith, by linarith⟩
      dsimp only [g]
      simp only [habs_f, habs_g, ↓reduceIte, and_self]
    set A : ℂ := ∑ a : Fin M, ((g (f (γ a) - c) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))
    set B : ℂ := ∑ a : Fin M, ((g (γ a - c) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))
    have hA_eq : A = ∑ a ∈ S, ((g (f (γ a) - c) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ)) := by
      dsimp only [A]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro a _ ha
      rw [(hout a ha).1, Complex.ofReal_zero, zero_mul]
    have hB_eq : B = ∑ a ∈ S, ((g (γ a - c) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ)) := by
      dsimp only [B]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro a _ ha
      rw [(hout a ha).2, Complex.ofReal_zero, zero_mul]
    have hA_norm : ‖A‖ ≤ 4 * C1 * Real.log T := by
      rw [hA_eq]
      calc
        ‖∑ a ∈ S, ((g (f (γ a) - c) : ℝ) : ℂ) * Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))‖
            ≤ ∑ a ∈ S, ‖((g (f (γ a) - c) : ℝ) : ℂ) * Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _a ∈ S, (1 : ℝ) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _),
                hnorm_e a, mul_one]
              exact hg_le1 _
        _ = (S.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 4 * C1 * Real.log T := hS_card
    have hB_norm : ‖B‖ ≤ 4 * C1 * Real.log T := by
      rw [hB_eq]
      calc
        ‖∑ a ∈ S, ((g (γ a - c) : ℝ) : ℂ) * Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))‖
            ≤ ∑ a ∈ S, ‖((g (γ a - c) : ℝ) : ℂ) * Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _a ∈ S, (1 : ℝ) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _),
                hnorm_e a, mul_one]
              exact hg_le1 _
        _ = (S.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 4 * C1 * Real.log T := hS_card
    have hdiff_norm : ‖A - B‖ ≤ 4 * Real.pi * C1 * (ε / L) * Real.log T := by
      have hAB : A - B = ∑ a ∈ S, (((g (f (γ a) - c) - g (γ a - c) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) := by
        rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.ofReal_sub]
        ring
      rw [hAB]
      calc
        ‖∑ a ∈ S, (((g (f (γ a) - c) - g (γ a - c) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ)))‖
            ≤ ∑ a ∈ S, ‖(((g (f (γ a) - c) - g (γ a - c) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ S, (Real.pi * (ε / L)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e a, mul_one]
              have h1 := g_lip (f (γ a) - c) (γ a - c)
              rw [show (f (γ a) - c) - (γ a - c) = f (γ a) - γ a by ring] at h1
              have h2 := mul_le_mul_of_nonneg_left (hf_shift (γ a)) (le_of_lt Real.pi_pos)
              linarith
        _ = (S.card : ℝ) * (Real.pi * (ε / L)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * C1 * Real.log T) * (Real.pi * (ε / L)) :=
              mul_le_mul_of_nonneg_right hS_card (by positivity)
        _ = 4 * Real.pi * C1 * (ε / L) * Real.log T := by ring
    have hsq : A ^ 2 - B ^ 2 = (A - B) * (A + B) := by ring
    rw [hsq, norm_mul]
    have hadd : ‖A + B‖ ≤ 8 * C1 * Real.log T := by
      have htri := norm_add_le A B
      linarith
    have hmul := mul_le_mul hdiff_norm hadd (norm_nonneg _) (by positivity)
    linarith
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ j : Fin K,
        ((∑ a : Fin M, ((g (f (γ a) - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2 -
         (∑ a : Fin M, ((g (γ a - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2)‖
        ≤ ∑ j : Fin K,
            ‖(∑ a : Fin M, ((g (f (γ a) - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2 -
             (∑ a : Fin M, ((g (γ a - (T + (j.1 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((L * f (γ a) : ℝ) : ℂ))) ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin K, (32 * Real.pi * C1 ^ 2 * (ε / L) * (Real.log T) ^ 2) :=
          Finset.sum_le_sum fun j _ => hslice j
    _ = (K : ℝ) * (32 * Real.pi * C1 ^ 2 * (ε / L) * (Real.log T) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 32 * Real.pi * C1 ^ 2 * (ε / L) * (K : ℝ) * (Real.log T) ^ 2 := by ring
