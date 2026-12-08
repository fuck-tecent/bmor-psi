import Conjectures.Goldbach.DualsmaleUnivalentKoebeAndSmaleBounds.Gronwall
import Conjectures.Goldbach.DualsmaleUnivalentKoebeAndSmaleBounds.Koebe

namespace DUKSB

open Complex Metric Set Filter MeasureTheory
open scoped Topology Interval ENNReal

lemma poly_eval_sub_leading_bound (p : Polynomial ℂ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖p.eval w - p.leadingCoeff * w ^ p.natDegree‖ ≤
      (Finset.sum (Finset.range p.natDegree) (fun i => ‖p.coeff i‖)) * ‖w‖ ^ (p.natDegree - 1) := by
  have hsum_eq : p.eval w = Finset.sum (Finset.range p.natDegree) (fun i => p.coeff i * w ^ i) +
      p.leadingCoeff * w ^ p.natDegree := by
    conv_lhs => rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    rfl
  rw [hsum_eq, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact pow_le_pow_right₀ hw (Nat.le_pred_of_lt hi)

lemma poly_eval_upper_bound (p : Polynomial ℂ) (w : ℂ) :
    ‖p.eval w‖ ≤ (Finset.sum (Finset.range (p.natDegree + 1)) (fun i => ‖p.coeff i‖)) *
      (max 1 ‖w‖) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
  have h2 : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  exact (pow_le_pow_left₀ (norm_nonneg w) h1 i).trans (pow_le_pow_right₀ h2 (Nat.lt_succ_iff.mp hi))

lemma poly_eval_lower_asymptotic (p : Polynomial ℂ) (hd : 1 ≤ p.natDegree) :
    let L : ℝ := ‖p.leadingCoeff‖
    let S : ℝ := Finset.sum (Finset.range p.natDegree) (fun i => ‖p.coeff i‖)
    let M₀ : ℝ := max 1 (2 * S / L + 1)
    0 < M₀ ∧ ∀ w : ℂ, M₀ ≤ ‖w‖ →
      p.eval w ≠ 0 ∧
      ‖p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1‖ ≤ S / (L * ‖w‖) ∧
      ‖p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1‖ < 1 / 2 ∧
      (L / 2) * ‖w‖ ^ p.natDegree ≤ ‖p.eval w‖ := by
  intro L S M₀
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega
  have hL_pos : 0 < L := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hM₀_pos, fun w hw => ?_⟩
  have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hw_bd : 2 * S / L + 1 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hden_ne : p.leadingCoeff * w ^ p.natDegree ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) (pow_ne_zero _ hw_ne)
  have hsub := poly_eval_sub_leading_bound p hw1
  have hquot : ‖p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1‖ ≤ S / (L * ‖w‖) := by
    have heq : p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1 =
        (p.eval w - p.leadingCoeff * w ^ p.natDegree) / (p.leadingCoeff * w ^ p.natDegree) :=
      div_sub_one hden_ne
    rw [heq, norm_div, norm_mul, norm_pow]
    have hpow_eq : ‖w‖ ^ p.natDegree = ‖w‖ * ‖w‖ ^ (p.natDegree - 1) := by
      have h1 : p.natDegree = p.natDegree - 1 + 1 := (Nat.sub_add_cancel hd).symm
      conv_lhs => rw [h1, pow_succ']
    calc ‖p.eval w - p.leadingCoeff * w ^ p.natDegree‖ / (L * ‖w‖ ^ p.natDegree)
        ≤ (S * ‖w‖ ^ (p.natDegree - 1)) / (L * ‖w‖ ^ p.natDegree) :=
          div_le_div_of_nonneg_right hsub (mul_nonneg hL_pos.le (pow_nonneg hw_pos.le _))
      _ = (S * ‖w‖ ^ (p.natDegree - 1)) / ((L * ‖w‖) * ‖w‖ ^ (p.natDegree - 1)) := by
          rw [hpow_eq]; ring
      _ = S / (L * ‖w‖) := by
          have hp0 : ‖w‖ ^ (p.natDegree - 1) ≠ 0 := pow_ne_zero _ hw_pos.ne'
          field_simp [hp0]
  have hlt_half : S / (L * ‖w‖) < 1 / 2 := by
    rw [div_lt_div_iff₀ (mul_pos hL_pos hw_pos) (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 * S < L * ‖w‖ := by
      have h2 : 2 * S / L < ‖w‖ := by linarith
      calc 2 * S = L * (2 * S / L) := (mul_div_cancel₀ _ hL_pos.ne').symm
        _ < L * ‖w‖ := mul_lt_mul_of_pos_left h2 hL_pos
    linarith
  have hlt_norm : ‖p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1‖ < 1 / 2 :=
    hquot.trans_lt hlt_half
  have hlow : (L / 2) * ‖w‖ ^ p.natDegree ≤ ‖p.eval w‖ := by
    have h1 : 1 - 1 / 2 ≤ ‖p.eval w / (p.leadingCoeff * w ^ p.natDegree)‖ := by
      have htri := norm_sub_norm_le 1 (p.eval w / (p.leadingCoeff * w ^ p.natDegree))
      rw [norm_one, norm_sub_rev] at htri
      linarith
    rw [norm_div, norm_mul, norm_pow, le_div_iff₀ (mul_pos hL_pos (pow_pos hw_pos _))] at h1
    linarith
  have hne0 : p.eval w ≠ 0 := by
    intro h0
    have h0' : (L / 2) * ‖w‖ ^ p.natDegree ≤ 0 := by simpa [h0] using hlow
    have hpos : 0 < (L / 2) * ‖w‖ ^ p.natDegree := mul_pos (half_pos hL_pos) (pow_pos hw_pos _)
    linarith
  exact ⟨hne0, hquot, hlt_norm, hlow⟩

lemma poly_eval_diff_asymp_contradiction (p : Polynomial ℂ) (hd : 1 ≤ p.natDegree) :
    ∃ (K₁ δ₁ : ℝ), 1 ≤ K₁ ∧ 0 < δ₁ ∧ ∀ w₁ w₂ : ℂ,
      K₁ ≤ ‖w₁‖ → ‖w₂ / w₁ - 1‖ ≤ δ₁ → p.eval w₁ = p.eval w₂ → w₁ = w₂ := by
  let d : ℕ := p.natDegree
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega
  let L : ℝ := ‖p.leadingCoeff‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  let S : ℝ := Finset.sum (Finset.range d) (fun i => ‖p.coeff i‖)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let A_sum : ℝ := Finset.sum (Finset.range d) (fun j => L * (j : ℝ) * (2 : ℝ) ^ j)
  have hA_nonneg : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ => by positivity
  let δ₁ : ℝ := min (1 / 4) (L * (d : ℝ) / (4 * (A_sum + 1)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (by norm_num) (div_pos (mul_pos hL_pos hd_pos) (by linarith))
  let K₁ : ℝ := max 1 (4 * (S * (d : ℝ) * (2 : ℝ) ^ d + 1) / (L * (d : ℝ)))
  have hK₁_ge : 1 ≤ K₁ := le_max_left _ _
  refine ⟨K₁, δ₁, hK₁_ge, hδ₁_pos, fun w₁ w₂ hw₁ hq_small heq => ?_⟩
  by_contra hne
  have hw₁_ge1 : 1 ≤ ‖w₁‖ := hK₁_ge.trans hw₁
  have hw₁_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hw_sub_ne : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let q : ℂ := w₂ / w₁
  have hq_norm : ‖q‖ ≤ 2 := by
    have h1 : ‖q - 1‖ ≤ 1 / 4 := hq_small.trans (min_le_left _ _)
    have htri := norm_sub_norm_le q 1
    rw [norm_one] at htri
    linarith
  have hpow_fac : ∀ m : ℕ, 1 ≤ m →
      w₂ ^ m - w₁ ^ m = (w₂ - w₁) * w₁ ^ (m - 1) * Finset.sum (Finset.range m) (fun j => q ^ j) := by
    intro m hm
    have hw₂ : w₂ = w₁ * q := by dsimp [q]; exact (mul_div_cancel₀ w₂ hw₁_ne).symm
    have h1 : w₂ ^ m - w₁ ^ m = w₁ ^ m * (q ^ m - 1) := by rw [hw₂, mul_pow]; ring
    have hgeom : (q - 1) * Finset.sum (Finset.range m) (fun j => q ^ j) = q ^ m - 1 :=
      mul_geom_sum q m
    have hm_eq : w₁ ^ m = w₁ * w₁ ^ (m - 1) := by
      have h : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [h, pow_succ']
    calc w₂ ^ m - w₁ ^ m = w₁ ^ m * ((q - 1) * Finset.sum (Finset.range m) (fun j => q ^ j)) := by
          rw [h1, hgeom]
      _ = (w₁ * (q - 1)) * w₁ ^ (m - 1) * Finset.sum (Finset.range m) (fun j => q ^ j) := by
          rw [hm_eq]; ring
      _ = (w₂ - w₁) * w₁ ^ (m - 1) * Finset.sum (Finset.range m) (fun j => q ^ j) := by
          rw [mul_sub, mul_one, ← hw₂]
  have hdiff0 : p.leadingCoeff * (w₂ ^ d - w₁ ^ d) +
      Finset.sum (Finset.Ico 1 d) (fun m => p.coeff m * (w₂ ^ m - w₁ ^ m)) = 0 := by
    have hpe : p.eval w₂ - p.eval w₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib] at hpe
    have hsplit : Finset.sum (Finset.range (d + 1)) (fun m => p.coeff m * w₂ ^ m - p.coeff m * w₁ ^ m) =
        p.leadingCoeff * (w₂ ^ d - w₁ ^ d) +
          Finset.sum (Finset.Ico 1 d) (fun m => p.coeff m * (w₂ ^ m - w₁ ^ m)) := by
      change Finset.sum (Finset.range (p.natDegree + 1)) _ = _
      rw [Finset.sum_range_succ, add_comm]
      have hico : Finset.sum (Finset.range p.natDegree) (fun m => p.coeff m * w₂ ^ m - p.coeff m * w₁ ^ m) =
          Finset.sum (Finset.Ico 1 d) (fun m => p.coeff m * (w₂ ^ m - w₁ ^ m)) := by
        have h1 : Finset.range p.natDegree = insert 0 (Finset.Ico 1 d) := by
          ext m; simp [d]; omega
        rw [h1, Finset.sum_insert (by simp)]
        simp only [pow_zero, mul_one, sub_self, zero_add]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hico]
      rw [← Polynomial.leadingCoeff]
      change p.leadingCoeff * w₂ ^ d - p.leadingCoeff * w₁ ^ d +
          Finset.sum (Finset.Ico 1 d) (fun m => p.coeff m * (w₂ ^ m - w₁ ^ m)) = _
      ring
    rw [← hsplit]
    exact hpe
  have hden_ne : (w₂ - w₁) * w₁ ^ (d - 1) ≠ 0 :=
    mul_ne_zero hw_sub_ne (pow_ne_zero _ hw₁_ne)
  have hdiv0 : p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j) +
      Finset.sum (Finset.Ico 1 d)
        (fun m => (p.coeff m / w₁ ^ (d - m)) * Finset.sum (Finset.range m) (fun j => q ^ j)) = 0 := by
    have hdiv := congrArg (· / ((w₂ - w₁) * w₁ ^ (d - 1))) hdiff0
    rw [zero_div, add_div] at hdiv
    have ht1 : p.leadingCoeff * (w₂ ^ d - w₁ ^ d) / ((w₂ - w₁) * w₁ ^ (d - 1)) =
        p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j) := by
      rw [hpow_fac d hd]
      calc p.leadingCoeff * ((w₂ - w₁) * w₁ ^ (d - 1) * Finset.sum (Finset.range d) (fun j => q ^ j)) /
            ((w₂ - w₁) * w₁ ^ (d - 1))
          = ((w₂ - w₁) * w₁ ^ (d - 1) * (p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j))) /
            ((w₂ - w₁) * w₁ ^ (d - 1)) := by ring
        _ = p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j) :=
            mul_div_cancel_left₀ _ hden_ne
    have ht2 : Finset.sum (Finset.Ico 1 d) (fun m => p.coeff m * (w₂ ^ m - w₁ ^ m)) /
          ((w₂ - w₁) * w₁ ^ (d - 1)) =
        Finset.sum (Finset.Ico 1 d)
          (fun m => (p.coeff m / w₁ ^ (d - m)) * Finset.sum (Finset.range m) (fun j => q ^ j)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      rw [hpow_fac m hm.1]
      have hpow_d : w₁ ^ (d - 1) = w₁ ^ (m - 1) * w₁ ^ (d - m) := by
        rw [← pow_add]
        congr 1
        omega
      have hm1_ne : w₁ ^ (m - 1) ≠ 0 := pow_ne_zero _ hw₁_ne
      rw [hpow_d]
      field_simp [hw_sub_ne, hm1_ne]
    rw [← ht1, ← ht2]
    exact hdiv
  have herr_main : ‖p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j) -
      p.leadingCoeff * (d : ℂ)‖ ≤ L * (d : ℝ) / 4 := by
    have hdiff_sum : p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j) - p.leadingCoeff * (d : ℂ) =
        p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j - 1) := by
      rw [← mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hdiff_sum, norm_mul]
    have hsum_le : ‖Finset.sum (Finset.range d) (fun j => q ^ j - 1)‖ ≤
        δ₁ * Finset.sum (Finset.range d) (fun j => (j : ℝ) * (2 : ℝ) ^ j) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : q ^ j - 1 = (q - 1) * Finset.sum (Finset.range j) (fun i => q ^ i) :=
        (mul_geom_sum q j).symm
      rw [hj, norm_mul]
      refine mul_le_mul hq_small ?_ (norm_nonneg _) hδ₁_pos.le
      refine (norm_sum_le _ _).trans ?_
      calc Finset.sum (Finset.range j) (fun i => ‖q ^ i‖)
          ≤ Finset.sum (Finset.range j) (fun _ => (2 : ℝ) ^ j) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg _) hq_norm i).trans
              (pow_le_pow_right₀ (by norm_num) hi.le)
        _ = (j : ℝ) * (2 : ℝ) ^ j := by simp [nsmul_eq_mul]
    calc ‖p.leadingCoeff‖ * ‖Finset.sum (Finset.range d) (fun j => q ^ j - 1)‖
        ≤ L * (δ₁ * Finset.sum (Finset.range d) (fun j => (j : ℝ) * (2 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = δ₁ * (L * Finset.sum (Finset.range d) (fun j => (j : ℝ) * (2 : ℝ) ^ j)) := by ring
      _ = δ₁ * A_sum := by
          dsimp [A_sum]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ (L * (d : ℝ) / (4 * (A_sum + 1))) * A_sum :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hA_nonneg
      _ ≤ L * (d : ℝ) / 4 := by
          have h1 : A_sum ≤ A_sum + 1 := by linarith
          calc (L * (d : ℝ) / (4 * (A_sum + 1))) * A_sum
              = (L * (d : ℝ) / 4) * (A_sum / (A_sum + 1)) := by
                  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
            _ ≤ (L * (d : ℝ) / 4) * 1 := by
                refine mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr h1) (by positivity)
            _ = L * (d : ℝ) / 4 := mul_one _
  have hmain_ge : 3 * (L * (d : ℝ)) / 4 ≤
      ‖p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j)‖ := by
    have htri := norm_sub_norm_le (p.leadingCoeff * (d : ℂ))
      (p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j))
    rw [norm_mul, Complex.norm_natCast, norm_sub_rev] at htri
    linarith
  have herr_tail : ‖Finset.sum (Finset.Ico 1 d)
      (fun m => (p.coeff m / w₁ ^ (d - m)) * Finset.sum (Finset.range m) (fun j => q ^ j))‖ ≤
      L * (d : ℝ) / 4 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ m ∈ Finset.Ico 1 d,
        ‖(p.coeff m / w₁ ^ (d - m)) * Finset.sum (Finset.range m) (fun j => q ^ j)‖ ≤
          ‖p.coeff m‖ * ((d : ℝ) * (2 : ℝ) ^ d) / K₁ := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [norm_mul, norm_div, norm_pow]
      have hdm : 1 ≤ d - m := by omega
      have hw_pow : K₁ ≤ ‖w₁‖ ^ (d - m) :=
        hw₁.trans (le_self_pow₀ hw₁_ge1 (by omega))
      have hq_sum : ‖Finset.sum (Finset.range m) (fun j => q ^ j)‖ ≤ (d : ℝ) * (2 : ℝ) ^ d := by
        refine (norm_sum_le _ _).trans ?_
        calc Finset.sum (Finset.range m) (fun j => ‖q ^ j‖)
            ≤ Finset.sum (Finset.range m) (fun _ => (2 : ℝ) ^ d) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hq_norm j).trans
                (pow_le_pow_right₀ (by norm_num) (hj.trans hm.2).le)
          _ = (m : ℝ) * (2 : ℝ) ^ d := by simp [nsmul_eq_mul]
          _ ≤ (d : ℝ) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right (by exact_mod_cast hm.2.le) (by positivity)
      calc (‖p.coeff m‖ / ‖w₁‖ ^ (d - m)) * ‖Finset.sum (Finset.range m) (fun j => q ^ j)‖
          ≤ (‖p.coeff m‖ / K₁) * ((d : ℝ) * (2 : ℝ) ^ d) :=
            mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le hK₁_ge) hw_pow)
              hq_sum (norm_nonneg _) (by positivity)
        _ = ‖p.coeff m‖ * ((d : ℝ) * (2 : ℝ) ^ d) / K₁ := by ring
    have hsum_ico : Finset.sum (Finset.Ico 1 d) (fun m => ‖p.coeff m‖ * ((d : ℝ) * (2 : ℝ) ^ d) / K₁) ≤
        S * ((d : ℝ) * (2 : ℝ) ^ d) / K₁ := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
          rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr hm.2) (fun _ _ _ => norm_nonneg _))
          (by positivity)) (by positivity)
    have hK₁_bd : 4 * (S * (d : ℝ) * (2 : ℝ) ^ d + 1) / (L * (d : ℝ)) ≤ K₁ := le_max_right _ _
    have hfinal : S * ((d : ℝ) * (2 : ℝ) ^ d) / K₁ ≤ L * (d : ℝ) / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < K₁)]
      have h1 : S * ((d : ℝ) * (2 : ℝ) ^ d) ≤ S * (d : ℝ) * (2 : ℝ) ^ d + 1 := by linarith
      have h2 : S * (d : ℝ) * (2 : ℝ) ^ d + 1 ≤ (L * (d : ℝ) / 4) * K₁ := by
        have hm := (div_le_iff₀ (mul_pos hL_pos hd_pos)).mp hK₁_bd
        linarith
      linarith
    exact ((Finset.sum_le_sum hterm_le).trans hsum_ico).trans hfinal
  have heq_neg : p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j) =
      -(Finset.sum (Finset.Ico 1 d)
        (fun m => (p.coeff m / w₁ ^ (d - m)) * Finset.sum (Finset.range m) (fun j => q ^ j))) :=
    eq_neg_of_add_eq_zero_left hdiv0
  have hnorm_le_tail : ‖p.leadingCoeff * Finset.sum (Finset.range d) (fun j => q ^ j)‖ ≤ L * (d : ℝ) / 4 := by
    rw [heq_neg, norm_neg]; exact herr_tail
  linarith [mul_pos hL_pos hd_pos]

lemma dubinin_halfplane_lift_and_periodicity (p : Polynomial ℂ) (hd : 2 ≤ p.natDegree)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcrit : ∀ c : ℂ, p.derivative.eval c = 0 → ‖p.eval c‖ ≤ R₀) :
    let d : ℕ := p.natDegree
    let R : ℝ := Real.exp (Real.log R₀ / (d : ℝ))
    ∃ (H : ℂ → ℂ) (c₁ : ℂ),
      AnalyticOnNhd ℂ H {z : ℂ | Real.log R < z.re} ∧
      (∀ z : ℂ, Real.log R < z.re → p.eval (H z) = Complex.exp ((d : ℂ) * z)) ∧
      (∀ z : ℂ, Real.log R < z.re → H (z + 2 * Real.pi * Complex.I) = H z) ∧
      c₁ ^ d = (p.leadingCoeff)⁻¹ ∧
      Tendsto (fun z : ℂ => H z / Complex.exp z) (Filter.comap Complex.re atTop) (𝓝 c₁) := by
  intro d R
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hR_pos : 0 < R := Real.exp_pos _
  have hlogR : Real.log R = Real.log R₀ / (d : ℝ) := Real.log_exp _
  have hRd : R ^ d = R₀ := by
    dsimp [R]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_pos.ne', Real.exp_log hR₀]
  let U : Set ℂ := {z : ℂ | Real.log R < z.re}
  have hUo : IsOpen U := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hUc : Convex ℝ U := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    change Real.log R < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    have hx' : Real.log R < x.re := hx
    have hy' : Real.log R < y.re := hy
    calc Real.log R = (a + b) * Real.log R := by rw [hab, one_mul]
      _ = a * Real.log R + b * Real.log R := add_mul a b _
      _ < a * x.re + b * y.re := add_lt_add (mul_lt_mul_of_pos_left hx' ha) (mul_lt_mul_of_pos_left hy' hb)
  let E : ℂ → ℂ := fun z => Complex.exp ((d : ℂ) * z)
  have hE_norm : ∀ z : ℂ, ‖E z‖ = Real.exp ((d : ℝ) * z.re) := by
    intro z
    dsimp [E]
    rw [Complex.norm_exp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hE_gt : ∀ z ∈ U, R₀ < ‖E z‖ := by
    intro z hz
    rw [hE_norm z]
    have hlt : Real.log R₀ < (d : ℝ) * z.re := by
      have hz' : Real.log R < z.re := hz
      rw [hlogR] at hz'
      calc Real.log R₀ = (d : ℝ) * (Real.log R₀ / (d : ℝ)) := (mul_div_cancel₀ _ hd_pos.ne').symm
        _ < (d : ℝ) * z.re := mul_lt_mul_of_pos_left hz' hd_pos
    calc R₀ = Real.exp (Real.log R₀) := (Real.exp_log hR₀).symm
      _ < Real.exp ((d : ℝ) * z.re) := Real.exp_lt_exp.mpr hlt
  have hE_reg : ∀ z ∈ U, E z ∈ (p.eval '' {c : ℂ | p.derivative.eval c = 0})ᶜ := by
    intro z hz ⟨c, hc, hce⟩
    have h1 := hE_gt z hz
    have h2 := hcrit c hc
    dsimp only at hce
    rw [hce] at h2
    linarith
  let z₀ : ℂ := ((Real.log R + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by change Real.log R < z₀.re; simp [z₀]
  have hdeg_sub : (p - Polynomial.C (E z₀)).natDegree = d := by
    rw [Polynomial.natDegree_sub_C]
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, p.eval e₀ = E z₀ := by
    have hpos_deg : 0 < (p - Polynomial.C (E z₀)).degree := by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hdeg_sub; omega), hdeg_sub]
      exact_mod_cast (by omega : 0 < d)
    obtain ⟨e₀, he₀_r⟩ := IsAlgClosed.exists_root (p - Polynomial.C (E z₀)) hpos_deg.ne'
    refine ⟨e₀, ?_⟩
    simpa [Polynomial.IsRoot, sub_eq_zero] using he₀_r
  obtain ⟨H, hH_cont, hHz₀, hH_eq⟩ :=
    lift_exists_convex p.isCoveringMapOn_eval hUc hUo (by fun_prop) hE_reg hz₀_mem he₀
  have hH_deriv_ne : ∀ z ∈ U, deriv p.eval (H z) ≠ 0 := by
    intro z hz h0
    rw [Polynomial.deriv] at h0
    have h1 := hcrit (H z) h0
    have h2 := hE_gt z hz
    rw [hH_eq z hz] at h1
    linarith
  have hH_an : AnalyticOnNhd ℂ H U :=
    analyticOnNhd_of_continuousOn_comp_eq hUo (fun z _ => p.differentiable.analyticAt z)
      (fun z _ => (analyticAt_const.mul analyticAt_id).cexp)
      hH_cont (fun _ _ => Set.mem_univ _) hH_eq hH_deriv_ne
  -- Now prove unboundedness & asymptotic behavior
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega
  let B : ℝ := Finset.sum (Finset.range (d + 1)) (fun i => ‖p.coeff i‖)
  have hB_pos : 0 < B := by
    have hle : ‖p.leadingCoeff‖ ≤ B :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    exact lt_of_lt_of_le (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)) hle
  have hH_unbounded : ∀ M : ℝ, 1 ≤ M → ∃ K : ℝ, Real.log R < K ∧
      ∀ z : ℂ, K < z.re → M < ‖H z‖ := by
    intro M hM
    let K : ℝ := max (Real.log R + 1) (Real.log (B * M ^ d + 1) / (d : ℝ) + 1)
    have hK_gt : Real.log R < K :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨K, hK_gt, fun z hz => ?_⟩
    have hz_mem : z ∈ U := lt_trans hK_gt hz
    have hz_bd : Real.log (B * M ^ d + 1) / (d : ℝ) < z.re :=
      lt_of_le_of_lt (by linarith [le_max_right (Real.log R + 1) (Real.log (B * M ^ d + 1) / (d : ℝ) + 1)]) hz
    have hup := poly_eval_upper_bound p (H z)
    rw [hH_eq z hz_mem, hE_norm] at hup
    have hlow : B * M ^ d < Real.exp ((d : ℝ) * z.re) := by
      have hpos : 0 < B * M ^ d + 1 := by positivity
      calc B * M ^ d < B * M ^ d + 1 := by linarith
        _ = Real.exp (Real.log (B * M ^ d + 1)) := (Real.exp_log hpos).symm
        _ < Real.exp ((d : ℝ) * z.re) := Real.exp_lt_exp.mpr (by
            calc Real.log (B * M ^ d + 1) = (d : ℝ) * (Real.log (B * M ^ d + 1) / (d : ℝ)) :=
                  (mul_div_cancel₀ _ hd_pos.ne').symm
              _ < (d : ℝ) * z.re := mul_lt_mul_of_pos_left hz_bd hd_pos)
    have hpow_lt : M ^ d < (max 1 ‖H z‖) ^ d :=
      lt_of_mul_lt_mul_left (hlow.trans_le hup) hB_pos.le
    have hmax_lt : M < max 1 ‖H z‖ := lt_of_pow_lt_pow_left₀ d (by positivity) hpow_lt
    rcases lt_max_iff.mp hmax_lt with h1 | h2
    · linarith
    · exact h2
  obtain ⟨M₀_pos, hpoly_asymp⟩ := poly_eval_lower_asymptotic p hd1
  let L_lc : ℝ := ‖p.leadingCoeff‖
  have hL_lc_pos : 0 < L_lc := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  let S_lc : ℝ := Finset.sum (Finset.range d) (fun i => ‖p.coeff i‖)
  let M₀ : ℝ := max 1 (2 * S_lc / L_lc + 1)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  obtain ⟨K₀, hK₀_gt, hK₀_bd⟩ := hH_unbounded M₀ hM₀_ge1
  let U₀ : Set ℂ := {z : ℂ | K₀ < z.re}
  have hU₀_mem_U : ∀ z ∈ U₀, z ∈ U := fun z hz => lt_trans hK₀_gt hz
  have hU₀_o : IsOpen U₀ := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hU₀_c : Convex ℝ U₀ := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    change K₀ < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    have hx' : K₀ < x.re := hx
    have hy' : K₀ < y.re := hy
    calc K₀ = (a + b) * K₀ := by rw [hab, one_mul]
      _ = a * K₀ + b * K₀ := add_mul a b K₀
      _ < a * x.re + b * y.re := add_lt_add (mul_lt_mul_of_pos_left hx' ha) (mul_lt_mul_of_pos_left hy' hb)
  have hU₀_conn : IsPreconnected U₀ := hU₀_c.isPreconnected
  let q : ℂ → ℂ := fun z => p.eval (H z) / (p.leadingCoeff * H z ^ d)
  have hq_prop : ∀ z ∈ U₀, H z ≠ 0 ∧ p.eval (H z) ≠ 0 ∧
      ‖q z - 1‖ ≤ S_lc / (L_lc * ‖H z‖) ∧ ‖q z - 1‖ < 1 / 2 ∧ q z ∈ Complex.slitPlane := by
    intro z hz
    have hHz_gt := hK₀_bd z hz
    have hM₀_le : M₀ ≤ ‖H z‖ := hHz_gt.le
    obtain ⟨hne0, hquot, hlt_half, _⟩ := hpoly_asymp (H z) hM₀_le
    have hHz_ne : H z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hre_pos : 0 < (q z).re := by
      have htri := (Complex.abs_re_le_norm (q z - 1)).trans_lt hlt_half
      rw [Complex.sub_re, Complex.one_re, abs_lt] at htri
      linarith
    exact ⟨hHz_ne, hne0, hquot, hlt_half, Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)⟩
  have hq_cont : ContinuousOn q U₀ := by
    refine (p.continuous.continuousOn.comp (hH_cont.mono hU₀_mem_U) (fun _ _ => Set.mem_univ _)).div ?_ ?_
    · exact continuousOn_const.mul ((hH_cont.mono hU₀_mem_U).pow d)
    · intro z hz
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) (pow_ne_zero d (hq_prop z hz).1)
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (p.leadingCoeff)⁻¹ (by omega : 0 < d)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : d ≠ 0)] at hc₀
    exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hc₀.symm
  let u : ℂ → ℂ := fun z => (H z / Complex.exp z) * c₀⁻¹ * Complex.exp (Complex.log (q z) / (d : ℂ))
  have hu_cont : ContinuousOn u U₀ := by
    have h1 : ContinuousOn (fun z => H z / Complex.exp z) U₀ :=
      (hH_cont.mono hU₀_mem_U).div Complex.continuous_exp.continuousOn (fun z _ => Complex.exp_ne_zero z)
    have h2 : ContinuousOn (fun z => Complex.exp (Complex.log (q z) / (d : ℂ))) U₀ := by
      refine Complex.continuous_exp.continuousOn.comp ?_ (fun _ _ => Set.mem_univ _)
      refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => Nat.cast_ne_zero.mpr (by omega))
      intro z hz
      exact (continuousAt_clog (hq_prop z hz).2.2.2.2).continuousWithinAt.comp
        (hq_cont z hz) (fun _ _ => Set.mem_univ _)
    exact (h1.mul continuousOn_const).mul h2
  have hu_pow : ∀ z ∈ U₀, u z ^ d = 1 := by
    intro z hz
    have hHz_ne := (hq_prop z hz).1
    have hq_ne : q z ≠ 0 := Complex.slitPlane_ne_zero (hq_prop z hz).2.2.2.2
    have h_lc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    dsimp [u]
    rw [mul_pow, mul_pow, div_pow, inv_pow, hc₀,
      (show Complex.exp (Complex.log (q z) / (d : ℂ)) ^ d =
        Complex.exp ((d : ℂ) * (Complex.log (q z) / (d : ℂ))) from (Complex.exp_nat_mul _ _).symm)]
    have hlog : Complex.exp ((d : ℂ) * (Complex.log (q z) / (d : ℂ))) = q z := by
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Complex.exp_log hq_ne]
    have hexp_d : Complex.exp z ^ d = Complex.exp ((d : ℂ) * z) := by
      rw [← Complex.exp_nat_mul]
    rw [hlog, hexp_d, show Complex.exp ((d : ℂ) * z) = E z from rfl, ← hH_eq z (hU₀_mem_U z hz)]
    dsimp [q]
    field_simp [hHz_ne, h_lc_ne, (hq_prop z hz).2.1]
  let z₁ : ℂ := ((K₀ + 1 : ℝ) : ℂ)
  have hz₁_mem : z₁ ∈ U₀ := by change K₀ < z₁.re; simp [z₁]
  let ω : ℂ := u z₁
  have hω_pow : ω ^ d = 1 := hu_pow z₁ hz₁_mem
  have hu_const : ∀ z ∈ U₀, u z = ω := by
    let T : Finset ℂ := (Polynomial.X ^ d - 1 : Polynomial ℂ).roots.toFinset
    have hT_mem : ∀ z ∈ U₀, u z ∈ (T : Set ℂ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
      · simp [Polynomial.IsRoot, hu_pow z hz]
      · intro h0
        have hdeg : (Polynomial.X ^ d - (1 : Polynomial ℂ)).natDegree = d := by
          rw [← Polynomial.C_1, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
    let S₁ : Set ℂ := u ⁻¹' {ω}
    let S₂ : Set ℂ := u ⁻¹' ((T.erase ω : Finset ℂ) : Set ℂ)
    have hsub_union : U₀ ⊆ S₁ ∪ S₂ := by
      intro z hz
      have ht := hT_mem z hz
      by_cases heq : u z = ω
      · left; exact heq
      · right; exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨heq, ht⟩)
    have hs1_closed : IsClosed (Subtype.val ⁻¹' S₁ : Set U₀) :=
      isClosed_singleton.preimage hu_cont.domRestrict
    have hs2_closed : IsClosed (Subtype.val ⁻¹' S₂ : Set U₀) :=
      (Finset.finite_toSet _).isClosed.preimage hu_cont.domRestrict
    have hunion_u0 : (Subtype.val ⁻¹' S₁ : Set U₀) ∪ (Subtype.val ⁻¹' S₂ : Set U₀) = Set.univ := by
      ext ⟨z, hz⟩
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hsub_union hz
    have hdisj_u0 : Disjoint (Subtype.val ⁻¹' S₁ : Set U₀) (Subtype.val ⁻¹' S₂ : Set U₀) := by
      rw [Set.disjoint_iff]
      intro ⟨z, hz⟩ ⟨h1, h2⟩
      have h1' : u z = ω := h1
      have h2' := Finset.mem_erase.mp (Finset.mem_coe.mp h2)
      exact h2'.1 h1'
    have hpre_conn : PreconnectedSpace U₀ := isPreconnected_iff_preconnectedSpace.mp hU₀_conn
    have h1_open : IsOpen (Subtype.val ⁻¹' S₁ : Set U₀) := by
      rw [show (Subtype.val ⁻¹' S₁ : Set U₀) = (Subtype.val ⁻¹' S₂ : Set U₀)ᶜ from by
        ext x
        have hu := Set.eq_univ_iff_forall.mp hunion_u0 x
        constructor
        · intro hx1 hx2
          exact hdisj_u0.notMem_of_mem_left hx1 hx2
        · intro hnx2
          rcases hu with h | h
          · exact h
          · exact absurd h hnx2]
      exact hs2_closed.isOpen_compl
    rcases isClopen_iff.mp ⟨hs1_closed, h1_open⟩ with hemp | huniv
    · exfalso
      have hx : (⟨z₁, hz₁_mem⟩ : U₀) ∈ (Subtype.val ⁻¹' S₁ : Set U₀) := rfl
      rw [hemp] at hx
      exact hx
    · intro z hz
      have hx : (⟨z, hz⟩ : U₀) ∈ Set.univ := Set.mem_univ _
      rw [← huniv] at hx
      exact hx
  let c₁ : ℂ := ω * c₀
  have hc₁_pow : c₁ ^ d = (p.leadingCoeff)⁻¹ := by
    dsimp [c₁]; rw [mul_pow, hω_pow, one_mul, hc₀]
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : d ≠ 0)] at hc₁_pow
    exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hc₁_pow.symm
  have hH_ratio_eq : ∀ z ∈ U₀,
      H z / Complex.exp z = c₁ * Complex.exp (-Complex.log (q z) / (d : ℂ)) := by
    intro z hz
    have hu_z := hu_const z hz
    dsimp [u] at hu_z
    calc H z / Complex.exp z
        = ((H z / Complex.exp z) * c₀⁻¹ * Complex.exp (Complex.log (q z) / (d : ℂ))) * c₀ *
            Complex.exp (-(Complex.log (q z) / (d : ℂ))) := by
          rw [mul_assoc _ c₀ _, mul_comm c₀ (Complex.exp (-(Complex.log (q z) / (d : ℂ)))),
            ← mul_assoc _ (Complex.exp _) c₀]
          rw [mul_assoc ((H z / Complex.exp z) * c₀⁻¹), ← Complex.exp_add, add_neg_cancel,
            Complex.exp_zero, mul_one, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]
      _ = c₁ * Complex.exp (-Complex.log (q z) / (d : ℂ)) := by
          rw [hu_z, neg_div]
  have hq_lim : Tendsto q (Filter.comap Complex.re atTop) (𝓝 (1 : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M₁ : ℝ := max M₀ (S_lc / (L_lc * ε) + 1)
    have hM₁_ge1 : 1 ≤ M₁ := hM₀_ge1.trans (le_max_left _ _)
    obtain ⟨K_ε, hK_ε_gt, hK_ε_bd⟩ := hH_unbounded M₁ hM₁_ge1
    let K_max : ℝ := max K₀ K_ε + 1
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨K_max, fun r hr z hzr => ?_⟩
    have hz_re : K_max ≤ z.re := hzr ▸ hr
    have hz_U₀ : z ∈ U₀ :=
      lt_of_lt_of_le (show K₀ < K_max from by dsimp [K_max]; linarith [le_max_left K₀ K_ε]) hz_re
    have hz_Kε : K_ε < z.re :=
      lt_of_lt_of_le (show K_ε < K_max from by dsimp [K_max]; linarith [le_max_right K₀ K_ε]) hz_re
    have hHz_gt := hK_ε_bd z hz_Kε
    have hq_bd := (hq_prop z hz_U₀).2.2.1
    have hpos_Hz : 0 < ‖H z‖ := by linarith
    have hden_lt : S_lc / (L_lc * ‖H z‖) < ε := by
      have hM_gt : S_lc / (L_lc * ε) < ‖H z‖ := by
        have h1 : S_lc / (L_lc * ε) < M₁ := by
          dsimp [M₁]; linarith [le_max_right M₀ (S_lc / (L_lc * ε) + 1)]
        exact h1.trans hHz_gt
      have h1 : S_lc / (L_lc * ε) * (L_lc * ε) < ‖H z‖ * (L_lc * ε) :=
        mul_lt_mul_of_pos_right hM_gt (mul_pos hL_lc_pos hε)
      rw [div_mul_cancel₀ _ (mul_pos hL_lc_pos hε).ne'] at h1
      rw [div_lt_iff₀ (mul_pos hL_lc_pos hpos_Hz)]
      linarith
    simpa [Complex.dist_eq] using hq_bd.trans_lt hden_lt
  have hratio_lim : Tendsto (fun z : ℂ => H z / Complex.exp z)
      (Filter.comap Complex.re atTop) (𝓝 c₁) := by
    have hexp_lim : Tendsto (fun z : ℂ => c₁ * Complex.exp (-Complex.log (q z) / (d : ℂ)))
        (Filter.comap Complex.re atTop) (𝓝 (c₁ * Complex.exp (-Complex.log (1 : ℂ) / (d : ℂ)))) := by
      have hc_cont : ContinuousAt (fun w : ℂ => c₁ * Complex.exp (-Complex.log w / (d : ℂ))) 1 := by
        refine continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ?_)
        refine ContinuousAt.div ?_ continuousAt_const (Nat.cast_ne_zero.mpr (by omega))
        exact (continuousAt_clog (by simp [Complex.mem_slitPlane_iff])).neg
      exact hc_cont.tendsto.comp hq_lim
    have hval : c₁ * Complex.exp (-Complex.log (1 : ℂ) / (d : ℂ)) = c₁ := by simp
    rw [hval] at hexp_lim
    refine hexp_lim.congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Complex.re ⁻¹' Set.Ioi K₀, Filter.preimage_mem_comap (Ioi_mem_atTop K₀), fun z hz => ?_⟩
    exact (hH_ratio_eq z hz).symm
  obtain ⟨K₁, δ₁, hK₁_ge, hδ₁_pos, hdiff_contra⟩ := poly_eval_diff_asymp_contradiction p hd1
  let zseq : ℕ → ℂ := fun k => ((k : ℝ) + K₀ + 1 : ℂ)
  have hzseq_re : Tendsto (fun k : ℕ => (zseq k).re) atTop atTop := by
    have hre : (fun k : ℕ => (zseq k).re) = fun k : ℕ => (k : ℝ) + (K₀ + 1) := by
      ext k; simp [zseq]; ring
    rw [hre]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hzseq_lim1 : Tendsto (fun k : ℕ => H (zseq k) / Complex.exp (zseq k)) atTop (𝓝 c₁) :=
    hratio_lim.comp (Filter.tendsto_comap_iff.mpr hzseq_re)
  have hzseq_lim2 : Tendsto (fun k : ℕ => H (zseq k + 2 * Real.pi * Complex.I) /
      Complex.exp (zseq k + 2 * Real.pi * Complex.I)) atTop (𝓝 c₁) := by
    have hre2 : Tendsto (fun k : ℕ => (zseq k + 2 * Real.pi * Complex.I).re) atTop atTop := by
      simpa [zseq] using hzseq_re
    exact hratio_lim.comp (Filter.tendsto_comap_iff.mpr hre2)
  have hquot_lim : Tendsto (fun k : ℕ => H (zseq k + 2 * Real.pi * Complex.I) / H (zseq k))
      atTop (𝓝 1) := by
    have hdiv := hzseq_lim2.div hzseq_lim1 hc₁_ne
    rw [div_self hc₁_ne] at hdiv
    refine hdiv.congr' ?_
    obtain ⟨K₂, _, hK₂_bd⟩ := hH_unbounded K₁ hK₁_ge
    filter_upwards [hzseq_re.eventually_gt_atTop K₂] with k hk
    have hHz_gt := hK₂_bd (zseq k) hk
    have hHz_ne : H (zseq k) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hexp_per : Complex.exp (zseq k + 2 * Real.pi * Complex.I) = Complex.exp (zseq k) := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only [Pi.div_apply]
    rw [hexp_per]
    field_simp [hHz_ne, Complex.exp_ne_zero (zseq k)]
  obtain ⟨K₂, _, hK₂_bd⟩ := hH_unbounded K₁ hK₁_ge
  have hev_k : ∀ᶠ k : ℕ in atTop,
      K₂ < (zseq k).re ∧ ‖H (zseq k + 2 * Real.pi * Complex.I) / H (zseq k) - 1‖ ≤ δ₁ := by
    refine (hzseq_re.eventually_gt_atTop K₂).and ?_
    exact (Metric.tendsto_nhds.mp hquot_lim δ₁ hδ₁_pos).mono fun k hk => by
      simpa [Complex.dist_eq] using hk.le
  obtain ⟨k, hk_re, hk_q⟩ := hev_k.exists
  have hzk_U : zseq k ∈ U := by
    change Real.log R < (zseq k).re
    have hzk_gt : K₀ < (zseq k).re := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hre_k : (zseq k).re = (k : ℝ) + K₀ + 1 := by simp [zseq]
      linarith
    exact lt_trans hK₀_gt hzk_gt
  have hzk_shift_U : zseq k + 2 * Real.pi * Complex.I ∈ U := by
    change Real.log R < (zseq k + 2 * Real.pi * Complex.I).re
    have hzk_U' : Real.log R < (zseq k).re := hzk_U
    simpa [zseq] using hzk_U'
  have hH_zk_eq : H (zseq k + 2 * Real.pi * Complex.I) = H (zseq k) := by
    have hK₁_le : K₁ ≤ ‖H (zseq k)‖ := (hK₂_bd (zseq k) hk_re).le
    have hE_per : E (zseq k + 2 * Real.pi * Complex.I) = E (zseq k) := by
      dsimp [E]
      rw [mul_add, Complex.exp_add, show (d : ℂ) * (2 * Real.pi * Complex.I) =
        ((d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hp_eq : p.eval (H (zseq k)) = p.eval (H (zseq k + 2 * Real.pi * Complex.I)) := by
      rw [hH_eq (zseq k) hzk_U, hH_eq (zseq k + 2 * Real.pi * Complex.I) hzk_shift_U, hE_per]
    exact (hdiff_contra (H (zseq k)) (H (zseq k + 2 * Real.pi * Complex.I)) hK₁_le hk_q hp_eq).symm
  have hH_per : ∀ z ∈ U, H (z + 2 * Real.pi * Complex.I) = H z := by
    have hshift_cont : ContinuousOn (fun z => H (z + 2 * Real.pi * Complex.I)) U :=
      hH_cont.comp (continuous_id.add continuous_const).continuousOn fun z hz => by
        change Real.log R < (z + 2 * Real.pi * Complex.I).re
        have hz' : Real.log R < z.re := hz
        simpa using hz'
    have hshift_eq : ∀ z ∈ U, p.eval (H (z + 2 * Real.pi * Complex.I)) = E z := by
      intro z hz
      have hz' : z + 2 * Real.pi * Complex.I ∈ U := by
        change Real.log R < (z + 2 * Real.pi * Complex.I).re
        have hz_re : Real.log R < z.re := hz
        simpa using hz_re
      rw [hH_eq _ hz']
      dsimp [E]
      rw [mul_add, Complex.exp_add, show (d : ℂ) * (2 * Real.pi * Complex.I) =
        ((d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact lift_unique_convex p.isCoveringMapOn_eval hUc hUo (by fun_prop) hE_reg hzk_U
      hshift_cont hH_cont hshift_eq hH_eq hH_zk_eq
  exact ⟨H, c₁, hH_an, hH_eq, hH_per, hc₁_pow, hratio_lim⟩

lemma dubinin_exterior_descend (p : Polynomial ℂ) (hd : 2 ≤ p.natDegree)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcrit : ∀ c : ℂ, p.derivative.eval c = 0 → ‖p.eval c‖ ≤ R₀) :
    let d : ℕ := p.natDegree
    let R : ℝ := Real.exp (Real.log R₀ / (d : ℝ))
    ∃ (F : ℂ → ℂ) (c₁ : ℂ),
      AnalyticOnNhd ℂ F {w : ℂ | R < ‖w‖} ∧
      (∀ w : ℂ, R < ‖w‖ → p.eval (F w) = w ^ d) ∧
      c₁ ^ d = (p.leadingCoeff)⁻¹ ∧
      Tendsto (fun w : ℂ => F w / w) (Filter.comap norm atTop) (𝓝 c₁) := by
  intro d R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hR_pos : 0 < R := Real.exp_pos _
  have hlogR : Real.log R = Real.log R₀ / (d : ℝ) := Real.log_exp _
  have hRd : R ^ d = R₀ := by
    dsimp [R]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_pos.ne', Real.exp_log hR₀]
  obtain ⟨H, c₁, hH_an, hH_eq, hH_per, hc₁_pow, hratio_lim⟩ :=
    dubinin_halfplane_lift_and_periodicity p hd hR₀ hcrit
  change AnalyticOnNhd ℂ H {z : ℂ | Real.log R < z.re} at hH_an
  change ∀ z : ℂ, Real.log R < z.re → p.eval (H z) = Complex.exp ((d : ℂ) * z) at hH_eq
  change ∀ z : ℂ, Real.log R < z.re → H (z + 2 * Real.pi * Complex.I) = H z at hH_per
  change c₁ ^ d = (p.leadingCoeff)⁻¹ at hc₁_pow
  change Tendsto (fun z : ℂ => H z / Complex.exp z) (Filter.comap Complex.re atTop) (𝓝 c₁) at hratio_lim
  let U : Set ℂ := {z : ℂ | Real.log R < z.re}
  have hH_cont : ContinuousOn H U := hH_an.continuousOn
  have hH_per_nat : ∀ (k : ℕ) (z : ℂ), z ∈ U →
      H (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = H z := by
    intro k
    induction k with
    | zero =>
        intro z _
        simp
    | succ k ih =>
        intro z hz
        have hzk : z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ U := by
          change Real.log R < (z + (k : ℂ) * (2 * Real.pi * Complex.I)).re
          have hre_zero : ((k : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by
            simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          have hz' : Real.log R < z.re := hz
          rw [Complex.add_re, hre_zero, add_zero]
          exact hz'
        calc H (z + ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I))
            = H ((z + (k : ℂ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I) := by
                congr 1; push_cast; ring
          _ = H (z + (k : ℂ) * (2 * Real.pi * Complex.I)) := hH_per _ hzk
          _ = H z := ih z hz
  have hH_per_int : ∀ (m : ℤ) (z : ℂ), z ∈ U →
      H (z + (m : ℂ) * (2 * Real.pi * Complex.I)) = H z := by
    intro m z hz
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · simpa using hH_per_nat k z hz
    · have hw : z - (k : ℂ) * (2 * Real.pi * Complex.I) ∈ U := by
        change Real.log R < (z - (k : ℂ) * (2 * Real.pi * Complex.I)).re
        have hre_zero : ((k : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        have hz' : Real.log R < z.re := hz
        rw [Complex.sub_re, hre_zero, sub_zero]
        exact hz'
      have hp := hH_per_nat k (z - (k : ℂ) * (2 * Real.pi * Complex.I)) hw
      have hadd : (z - (k : ℂ) * (2 * Real.pi * Complex.I)) + (k : ℂ) * (2 * Real.pi * Complex.I) = z := by
        ring
      rw [hadd] at hp
      calc H (z + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
          = H (z - (k : ℂ) * (2 * Real.pi * Complex.I)) := by congr 1; push_cast; ring
        _ = H z := hp.symm
  classical
  let V : Set ℂ := {w : ℂ | R < ‖w‖}
  have hV_open : IsOpen V := continuous_norm.isOpen_preimage _ isOpen_Ioi
  let lg' : ℂ → ℂ := fun w => Complex.log (-w) + Real.pi * Complex.I
  let lg : ℂ → ℂ := fun w => if w ∈ Complex.slitPlane then Complex.log w else lg' w
  let F : ℂ → ℂ := fun w => H (lg w)
  have hw_ne : ∀ w ∈ V, w ≠ 0 := by
    intro w hw
    exact norm_ne_zero_iff.mp (hR_pos.trans hw).ne'
  have hlg'_exp : ∀ w ∈ V, Complex.exp (lg' w) = w := by
    intro w hw
    have hne : -w ≠ 0 := neg_ne_zero.mpr (hw_ne w hw)
    dsimp [lg']
    rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]
    ring
  have hlg'_re : ∀ w ∈ V, (lg' w).re = Real.log ‖w‖ := by
    intro w _
    simp [lg', Complex.log_re]
  have hlg_exp : ∀ w ∈ V, Complex.exp (lg w) = w := by
    intro w hw
    dsimp [lg]
    split_ifs with hs
    · exact Complex.exp_log (hw_ne w hw)
    · exact hlg'_exp w hw
  have hlg_re : ∀ w ∈ V, (lg w).re = Real.log ‖w‖ := by
    intro w hw
    dsimp [lg]
    split_ifs with hs
    · exact Complex.log_re w
    · exact hlg'_re w hw
  have hlg_mem_U : ∀ w ∈ V, lg w ∈ U := by
    intro w hw
    change Real.log R < (lg w).re
    rw [hlg_re w hw]
    exact Real.log_lt_log hR_pos hw
  have hlg'_mem_U : ∀ w ∈ V, lg' w ∈ U := by
    intro w hw
    change Real.log R < (lg' w).re
    rw [hlg'_re w hw]
    exact Real.log_lt_log hR_pos hw
  have hF_eq : ∀ w ∈ V, p.eval (F w) = w ^ d := by
    intro w hw
    dsimp [F]
    rw [hH_eq (lg w) (hlg_mem_U w hw), Complex.exp_nat_mul, hlg_exp w hw]
  have hF_eq_lg' : ∀ w ∈ V, F w = H (lg' w) := by
    intro w hw
    have hexp_eq : Complex.exp (lg' w) = Complex.exp (lg w) := by
      rw [hlg'_exp w hw, hlg_exp w hw]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    dsimp [F]
    rw [hm, hH_per_int m (lg w) (hlg_mem_U w hw)]
  have hF_cont : ContinuousOn F V := by
    intro w hw
    have hV_mem_nhds : V ∈ 𝓝 w := hV_open.mem_nhds hw
    by_cases hslit : w ∈ Complex.slitPlane
    · have hV1 : V ∩ Complex.slitPlane ∈ 𝓝 w :=
        (hV_open.inter Complex.isOpen_slitPlane).mem_nhds ⟨hw, hslit⟩
      have hev : ∀ᶠ x in 𝓝 w, H (Complex.log x) = F x := by
        refine Filter.eventually_of_mem hV1 fun x hx => ?_
        dsimp [F, lg]
        split_ifs with h
        · rfl
        · exact absurd hx.2 h
      have hcont_at : ContinuousAt (fun x => H (Complex.log x)) w :=
        (hH_cont.continuousAt (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi |>.mem_nhds (by
          change Real.log R < (Complex.log w).re
          rw [Complex.log_re]
          exact Real.log_lt_log hR_pos hw))).comp (continuousAt_clog hslit)
      exact (hcont_at.congr hev).continuousWithinAt
    · have hneg_slit : -w ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢
        push Not at hslit
        left
        have hre_ne : w.re ≠ 0 := by
          intro h0
          apply hw_ne w hw
          exact Complex.ext h0 hslit.2
        have hre_neg : w.re < 0 := lt_of_le_of_ne hslit.1 hre_ne
        rw [Complex.neg_re]
        linarith
      have hopen2 : IsOpen (V ∩ (Neg.neg ⁻¹' Complex.slitPlane)) :=
        hV_open.inter (continuous_neg.isOpen_preimage _ Complex.isOpen_slitPlane)
      have hV2 : V ∩ (Neg.neg ⁻¹' Complex.slitPlane) ∈ 𝓝 w := hopen2.mem_nhds ⟨hw, hneg_slit⟩
      have hev : ∀ᶠ x in 𝓝 w, H (lg' x) = F x := by
        refine Filter.eventually_of_mem hV2 fun x hx => (hF_eq_lg' x hx.1).symm
      have hlg'_cont : ContinuousAt lg' w :=
        ((continuousAt_clog hneg_slit).comp continuousAt_neg).add continuousAt_const
      have hcont_at : ContinuousAt (fun x => H (lg' x)) w :=
        (hH_cont.continuousAt (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi |>.mem_nhds
          (hlg'_mem_U w hw))).comp hlg'_cont
      exact (hcont_at.congr hev).continuousWithinAt
  have hF_deriv_ne : ∀ w ∈ V, deriv p.eval (F w) ≠ 0 := by
    intro w hw h0
    rw [Polynomial.deriv] at h0
    have h1 := hcrit (F w) h0
    rw [hF_eq w hw, norm_pow] at h1
    have hpow_lt : R ^ d < ‖w‖ ^ d := pow_lt_pow_left₀ hw hR_pos.le (by omega)
    rw [hRd] at hpow_lt
    linarith
  have hF_an : AnalyticOnNhd ℂ F V :=
    analyticOnNhd_of_continuousOn_comp_eq hV_open (fun z _ => p.differentiable.analyticAt z)
      (fun z _ => analyticAt_id.pow d) hF_cont (fun _ _ => Set.mem_univ _) hF_eq hF_deriv_ne
  have hF_lim : Tendsto (fun w : ℂ => F w / w) (Filter.comap norm atTop) (𝓝 c₁) := by
    have hlg_re_lim : Tendsto (fun w : ℂ => (lg w).re) (Filter.comap norm atTop) atTop := by
      have h1 : Tendsto (fun w : ℂ => Real.log ‖w‖) (Filter.comap norm atTop) atTop :=
        Real.tendsto_log_atTop.comp Filter.tendsto_comap
      refine h1.congr' ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨norm ⁻¹' Set.Ioi R, Filter.preimage_mem_comap (Ioi_mem_atTop R), fun w hw => ?_⟩
      exact (hlg_re w hw).symm
    have hcomp : Tendsto (fun w : ℂ => H (lg w) / Complex.exp (lg w))
        (Filter.comap norm atTop) (𝓝 c₁) :=
      hratio_lim.comp (Filter.tendsto_comap_iff.mpr hlg_re_lim)
    refine hcomp.congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨norm ⁻¹' Set.Ioi R, Filter.preimage_mem_comap (Ioi_mem_atTop R), fun w hw => ?_⟩
    change H (lg w) / Complex.exp (lg w) = F w / w
    rw [hlg_exp w hw]
  exact ⟨F, c₁, hF_an, hF_eq, hc₁_pow, hF_lim⟩

lemma dubinin_exterior_inj (p : Polynomial ℂ) (hd : 2 ≤ p.natDegree)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcrit : ∀ c : ℂ, p.derivative.eval c = 0 → ‖p.eval c‖ ≤ R₀)
    (F : ℂ → ℂ) (c₁ : ℂ)
    (hF_cont : ContinuousOn F {w : ℂ | Real.exp (Real.log R₀ / (p.natDegree : ℝ)) < ‖w‖})
    (hF_eq : ∀ w : ℂ, Real.exp (Real.log R₀ / (p.natDegree : ℝ)) < ‖w‖ → p.eval (F w) = w ^ p.natDegree)
    (hc₁_ne : c₁ ≠ 0)
    (hlim : Tendsto (fun w : ℂ => F w / w) (Filter.comap norm atTop) (𝓝 c₁)) :
    Set.InjOn F {w : ℂ | Real.exp (Real.log R₀ / (p.natDegree : ℝ)) < ‖w‖} := by
  let d : ℕ := p.natDegree
  let R : ℝ := Real.exp (Real.log R₀ / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hR_pos : 0 < R := Real.exp_pos _
  have hRd : R ^ d = R₀ := by
    dsimp [R]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_pos.ne', Real.exp_log hR₀]
  let V : Set ℂ := {w : ℂ | R < ‖w‖}
  intro w₁ hw₁ w₂ hw₂ hFeq
  have hw_pow : w₁ ^ d = w₂ ^ d := by
    rw [← hF_eq w₁ hw₁, ← hF_eq w₂ hw₂, hFeq]
  have hw_norm_pow : ‖w₁‖ ^ d = ‖w₂‖ ^ d := by
    calc ‖w₁‖ ^ d = ‖w₁ ^ d‖ := (norm_pow _ _).symm
      _ = ‖w₂ ^ d‖ := by rw [hw_pow]
      _ = ‖w₂‖ ^ d := norm_pow _ _
  have hw_norm : ‖w₁‖ = ‖w₂‖ := by
    rcases lt_trichotomy ‖w₁‖ ‖w₂‖ with h | h | h
    · exact absurd hw_norm_pow (pow_lt_pow_left₀ h (norm_nonneg _) (by omega)).ne
    · exact h
    · exact absurd hw_norm_pow.symm (pow_lt_pow_left₀ h (norm_nonneg _) (by omega)).ne
  have hw₁_pos : 0 < ‖w₁‖ := hR_pos.trans hw₁
  have hw₁_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp hw₁_pos.ne'
  have ht_mem_V : ∀ t : ℝ, 1 ≤ t → (t : ℂ) * w₁ ∈ V ∧ (t : ℂ) * w₂ ∈ V := by
    intro t ht
    have ht_nonneg : 0 ≤ t := zero_le_one.trans ht
    change R < ‖(t : ℂ) * w₁‖ ∧ R < ‖(t : ℂ) * w₂‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg, ← hw_norm]
    have h1 : ‖w₁‖ ≤ t * ‖w₁‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (norm_nonneg w₁)
    have hlt : R < t * ‖w₁‖ := hw₁.trans_le h1
    exact ⟨hlt, hlt⟩
  let g₁ : Set.Ici (1 : ℝ) → ℂ := fun t => F (((t : ℝ) : ℂ) * w₁)
  let g₂ : Set.Ici (1 : ℝ) → ℂ := fun t => F (((t : ℝ) : ℂ) * w₂)
  have hg₁_cont : Continuous g₁ :=
    hF_cont.comp_continuous ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      (fun t => (ht_mem_V t.1 t.2).1)
  have hg₂_cont : Continuous g₂ :=
    hF_cont.comp_continuous ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      (fun t => (ht_mem_V t.1 t.2).2)
  have hg_peq : ∀ t : Set.Ici (1 : ℝ), p.eval (g₁ t) = p.eval (g₂ t) := by
    intro t
    dsimp [g₁, g₂]
    rw [hF_eq _ (ht_mem_V t.1 t.2).1, hF_eq _ (ht_mem_V t.1 t.2).2, mul_pow, mul_pow, hw_pow]
  let S : Set (Set.Ici (1 : ℝ)) := {t : Set.Ici (1 : ℝ) | g₁ t = g₂ t}
  have hS_closed : IsClosed S := isClosed_eq hg₁_cont hg₂_cont
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have ht₀_eq : g₁ t₀ = g₂ t₀ := ht₀
    let y₀ : ℂ := g₁ t₀
    have hy₀_deriv : deriv p.eval y₀ ≠ 0 := by
      intro h0
      rw [Polynomial.deriv] at h0
      have hcrit_y₀ := hcrit y₀ h0
      have hpy₀ : p.eval y₀ = (((t₀ : ℝ) : ℂ) * w₁) ^ d :=
        hF_eq _ (ht_mem_V t₀.1 t₀.2).1
      rw [hpy₀, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans t₀.2)] at hcrit_y₀
      have ht_ge1 : (1 : ℝ) ≤ (t₀ : ℝ) := t₀.2
      have h1 : ‖w₁‖ ≤ (t₀ : ℝ) * ‖w₁‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht_ge1 (norm_nonneg w₁)
      have hnorm_gt : R < (t₀ : ℝ) * ‖w₁‖ := hw₁.trans_le h1
      have hpow_gt : R ^ d < ((t₀ : ℝ) * ‖w₁‖) ^ d := pow_lt_pow_left₀ hnorm_gt hR_pos.le (by omega)
      rw [hRd] at hpow_gt
      linarith
    have hsd : HasStrictDerivAt p.eval (deriv p.eval y₀) y₀ :=
      (p.differentiable.analyticAt y₀).hasStrictDerivAt
    let g_inv : ℂ → ℂ := hsd.localInverse p.eval (deriv p.eval y₀) y₀ hy₀_deriv
    have hev_inv : ∀ᶠ y in 𝓝 y₀, g_inv (p.eval y) = y := hsd.eventually_left_inverse hy₀_deriv
    have hev₁ : ∀ᶠ t in 𝓝 t₀, g_inv (p.eval (g₁ t)) = g₁ t :=
      hg₁_cont.continuousAt.eventually hev_inv
    have hev₂ : ∀ᶠ t in 𝓝 t₀, g_inv (p.eval (g₂ t)) = g₂ t := by
      have hg₂_at : Tendsto g₂ (𝓝 t₀) (𝓝 y₀) := by
        rw [show y₀ = g₂ t₀ from ht₀_eq]
        exact hg₂_cont.continuousAt
      exact hg₂_at.eventually hev_inv
    refine (hev₁.and hev₂).mono fun t ⟨ht1, ht2⟩ => ?_
    rw [← ht1, hg_peq t, ht2]
  have : PreconnectedSpace (Set.Ici (1 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hS_all : ∀ t : ℝ, 1 ≤ t → F ((t : ℂ) * w₁) = F ((t : ℂ) * w₂) := by
    intro t ht
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hemp | huniv
    · exfalso
      have h1 : (⟨(1 : ℝ), (le_rfl : (1 : ℝ) ≤ 1)⟩ : Set.Ici (1 : ℝ)) ∈ S := by
        change g₁ ⟨(1 : ℝ), (le_rfl : (1 : ℝ) ≤ 1)⟩ = g₂ ⟨(1 : ℝ), (le_rfl : (1 : ℝ) ≤ 1)⟩
        simpa [g₁, g₂] using hFeq
      rw [hemp] at h1
      exact h1
    · have ht' : (⟨t, ht⟩ : Set.Ici (1 : ℝ)) ∈ S := by
        rw [huniv]; exact Set.mem_univ _
      exact ht'
  let seq₁ : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ) * w₁
  let seq₂ : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ) * w₂
  have hseq₁_norm : Tendsto (fun k : ℕ => ‖seq₁ k‖) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ‖w₁‖)
    refine ⟨N, fun k hk => ?_⟩
    have hk_ge : (M / ‖w₁‖) ≤ ((k + 1 : ℕ) : ℝ) :=
      hN.le.trans (by exact_mod_cast Nat.le_trans hk (Nat.le_succ k))
    have hmul := mul_le_mul_of_nonneg_right hk_ge hw₁_pos.le
    rw [div_mul_cancel₀ _ hw₁_pos.ne'] at hmul
    dsimp [seq₁]
    rw [norm_mul, Complex.norm_natCast]
    exact hmul
  have hseq₂_norm : Tendsto (fun k : ℕ => ‖seq₂ k‖) atTop atTop := by
    refine hseq₁_norm.congr fun k => ?_
    dsimp [seq₁, seq₂]
    rw [norm_mul, norm_mul, hw_norm]
  have hlim₁ : Tendsto (fun k : ℕ => F (seq₁ k) / seq₁ k) atTop (𝓝 c₁) :=
    hlim.comp (Filter.tendsto_comap_iff.mpr hseq₁_norm)
  have hlim₂ : Tendsto (fun k : ℕ => F (seq₂ k) / seq₂ k) atTop (𝓝 c₁) :=
    hlim.comp (Filter.tendsto_comap_iff.mpr hseq₂_norm)
  have hdiv : Tendsto (fun k : ℕ => (F (seq₁ k) / seq₁ k) / (F (seq₂ k) / seq₂ k))
      atTop (𝓝 (c₁ / c₁)) := hlim₁.div hlim₂ hc₁_ne
  rw [div_self hc₁_ne] at hdiv
  have hev_const : ∀ᶠ k : ℕ in atTop,
      (F (seq₁ k) / seq₁ k) / (F (seq₂ k) / seq₂ k) = w₂ / w₁ := by
    have hne : ∀ᶠ k : ℕ in atTop, F (seq₂ k) / seq₂ k ≠ 0 := by
      refine (Metric.tendsto_nhds.mp hlim₂ ‖c₁‖ (norm_pos_iff.mpr hc₁_ne)).mono fun k hk h0 => ?_
      rw [h0, Complex.dist_eq, zero_sub, norm_neg] at hk
      exact lt_irrefl _ hk
    refine hne.mono fun k hk => ?_
    have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hFk : F (seq₁ k) = F (seq₂ k) := by
      dsimp [seq₁, seq₂]
      simpa using hS_all ((k + 1 : ℕ) : ℝ) hk_ge1
    have hF2_ne : F (seq₂ k) ≠ 0 := fun h0 => hk (by rw [h0, zero_div])
    have hseq1_ne : seq₁ k ≠ 0 := by
      dsimp [seq₁]
      exact mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero k)) hw₁_ne
    have hseq2_ne : seq₂ k ≠ 0 := by
      intro h0
      apply hk
      rw [h0, div_zero]
    rw [hFk]
    calc (F (seq₂ k) / seq₁ k) / (F (seq₂ k) / seq₂ k)
        = seq₂ k / seq₁ k := by field_simp [hF2_ne, hseq1_ne, hseq2_ne]
      _ = ((((k + 1 : ℕ) : ℂ)) * w₂) / ((((k + 1 : ℕ) : ℂ)) * w₁) := rfl
      _ = w₂ / w₁ := by
          have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
          field_simp [hk_ne, hw₁_ne]
  have hconst_lim : Tendsto (fun _ : ℕ => w₂ / w₁) atTop (𝓝 1) := hdiv.congr' hev_const
  have hw_ratio : w₂ / w₁ = 1 := tendsto_const_nhds_iff.mp hconst_lim
  exact ((div_eq_one_iff_eq hw₁_ne).mp hw_ratio).symm

lemma dubinin_koebe_f_deriv0 {R : ℝ} (hR : 0 < R) (F : ℂ → ℂ) {c₁ : ℂ} (hc₁ : c₁ ≠ 0)
    (hF_ne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F ((R : ℂ) / z) ≠ 0)
    (hF_lim : Tendsto (fun w : ℂ => F w / w) (Filter.comap norm atTop) (𝓝 c₁)) :
    HasDerivAt (fun z : ℂ => if z = 0 then 0 else (c₁ * (R : ℂ)) / F ((R : ℂ) / z)) 1 0 := by
  classical
  let f : ℂ → ℂ := fun z => if z = 0 then 0 else (c₁ * (R : ℂ)) / F ((R : ℂ) / z)
  have hf0 : f 0 = 0 := by simp [f]
  have hR_c_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  have hinv_norm_lim : Tendsto (fun z : ℂ => ‖(R : ℂ) / z‖) (𝓝[≠] (0 : ℂ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let D : ℝ := max 1 M
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    let δ : ℝ := R / D
    have hδ_pos : 0 < δ := div_pos hR hD_pos
    have hmem : ball (0 : ℂ) δ ∩ ({0} : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ_pos))
        self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun z ⟨hz_ball, hz_ne⟩ => ?_
    have hz_lt : ‖z‖ < R / D := mem_ball_zero_iff.mp hz_ball
    have hz_ne' : z ≠ 0 := hz_ne
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne'
    have h1 : D * ‖z‖ < R := by
      have h := mul_lt_mul_of_pos_left hz_lt hD_pos
      rw [mul_div_cancel₀ _ hD_pos.ne'] at h
      exact h
    have h2 : D ≤ R / ‖z‖ := (le_div_iff₀ hz_pos).mpr h1.le
    change M ≤ ‖(R : ℂ) / z‖
    calc M ≤ D := le_max_right 1 M
      _ ≤ R / ‖z‖ := h2
      _ = ‖(R : ℂ) / z‖ := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hcomp_lim : Tendsto (fun z : ℂ => F ((R : ℂ) / z) / ((R : ℂ) / z))
      (𝓝[≠] (0 : ℂ)) (𝓝 c₁) :=
    hF_lim.comp (Filter.tendsto_comap_iff.mpr hinv_norm_lim)
  have hdiv_lim : Tendsto (fun z : ℂ => c₁ / (F ((R : ℂ) / z) / ((R : ℂ) / z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (c₁ / c₁)) :=
    ((continuousAt_const.div continuousAt_id hc₁).tendsto).comp hcomp_lim
  rw [div_self hc₁] at hdiv_lim
  refine hdiv_lim.congr' ?_
  have hmem : ball (0 : ℂ) 1 ∩ ({0} : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one))
      self_mem_nhdsWithin
  refine Filter.mem_of_superset hmem fun z ⟨hz_ball, hz_ne⟩ => ?_
  change c₁ / (F ((R : ℂ) / z) / ((R : ℂ) / z)) = slope f 0 z
  have hz_ne' : z ≠ 0 := hz_ne
  have hFz_ne := hF_ne z hz_ball hz_ne'
  rw [slope_def_field, hf0, sub_zero, sub_zero]
  dsimp [f]
  split_ifs with h0
  · exact absurd h0 hz_ne'
  · field_simp [hz_ne', hR_c_ne, hFz_ne]

lemma dubinin_sugawa_lower {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0) :
    let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)
    let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))
    ∃ k : Fin n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1)) ≤ ‖P.eval (ζ k) / ζ k‖ := by
  intro P' P
  classical
  obtain ⟨-, -, hP_deriv, hP0, _, hcrit_iff, hP_deg, _, hP_lc_norm⟩ := smale_poly_props ζ hζ
  have hd : 2 ≤ P.natDegree := by rw [hP_deg]; omega
  let d : ℕ := P.natDegree
  have hd_eq : d = n + 1 := hP_deg
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hp_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let R₀ : ℝ := Finset.sup' Finset.univ hne (fun j : Fin n => ‖P.eval (ζ j)‖)
  have hR₀_pos : 0 < R₀ := dubinin_sugawa_exists_pos hn ζ hζ
  have hcrit : ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c‖ ≤ R₀ := by
    intro c hc
    rw [hP_deriv] at hc
    obtain ⟨j, rfl⟩ := (hcrit_iff c).mp hc
    exact Finset.le_sup' (fun i : Fin n => ‖P.eval (ζ i)‖) (Finset.mem_univ j)
  let R : ℝ := Real.exp (Real.log R₀ / (d : ℝ))
  have hR_pos : 0 < R := Real.exp_pos _
  have hRd : R ^ d = R₀ := by
    dsimp [R]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_pos.ne', Real.exp_log hR₀_pos]
  obtain ⟨F, c₁, hF_an, hF_eq, hc₁_pow, hF_lim⟩ :=
    dubinin_exterior_descend P hd hR₀_pos hcrit
  change AnalyticOnNhd ℂ F {w : ℂ | R < ‖w‖} at hF_an
  change ∀ w : ℂ, R < ‖w‖ → P.eval (F w) = w ^ d at hF_eq
  change c₁ ^ d = (P.leadingCoeff)⁻¹ at hc₁_pow
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : d ≠ 0)] at hc₁_pow
    exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hc₁_pow.symm
  let V : Set ℂ := {w : ℂ | R < ‖w‖}
  have hF_inj : Set.InjOn F V :=
    dubinin_exterior_inj P hd hR₀_pos hcrit F c₁ hF_an.continuousOn hF_eq hc₁_ne hF_lim
  have hF_ne_zero : ∀ w ∈ V, F w ≠ 0 := by
    intro w hw h0
    have hev := hF_eq w hw
    rw [h0, hP0] at hev
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hR_pos.trans hw).ne'
    exact pow_ne_zero d hw_ne hev.symm
  let f : ℂ → ℂ := fun z => if z = 0 then 0 else (c₁ * (R : ℂ)) / F ((R : ℂ) / z)
  have hf0 : f 0 = 0 := by simp [f]
  have hR_c_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hc₁R_ne : c₁ * (R : ℂ) ≠ 0 := mul_ne_zero hc₁_ne hR_c_ne
  have hinv_mem_V : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ≠ 0 → (R : ℂ) / z ∈ V := by
    intro z hz hzne
    have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    change R < ‖(R : ℂ) / z‖
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, lt_div_iff₀ hz_pos]
    calc R * ‖z‖ < R * 1 := mul_lt_mul_of_pos_left hz_lt1 hR_pos
      _ = R := mul_one _
  have hf_nz_eq : ∀ {z : ℂ}, z ≠ 0 → f z = (c₁ * (R : ℂ)) / F ((R : ℂ) / z) := by
    intro z hzne
    dsimp [f]
    split_ifs with h0
    · exact absurd h0 hzne
    · rfl
  have hf_nz_ne : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ≠ 0 → f z ≠ 0 := by
    intro z hz hzne
    rw [hf_nz_eq hzne]
    exact div_ne_zero hc₁R_ne (hF_ne_zero _ (hinv_mem_V hz hzne))
  have hf_diff_nz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → DifferentiableAt ℂ f z := by
    intro z hz hzne
    have hball_sdiff : ball (0 : ℂ) 1 \ {0} ∈ 𝓝 z :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hzne⟩
    have hV_z : (R : ℂ) / z ∈ V := hinv_mem_V hz hzne
    have hF_diff : DifferentiableAt ℂ F ((R : ℂ) / z) := (hF_an _ hV_z).differentiableAt
    have hinv_diff : DifferentiableAt ℂ (fun w : ℂ => (R : ℂ) / w) z :=
      (differentiableAt_const _).div differentiableAt_id hzne
    have hg_diff : DifferentiableAt ℂ (fun w : ℂ => (c₁ * (R : ℂ)) / F ((R : ℂ) / w)) z :=
      (differentiableAt_const _).div (hF_diff.comp z hinv_diff) (hF_ne_zero _ hV_z)
    refine hg_diff.congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem hball_sdiff fun w hw => ?_
    exact hf_nz_eq hw.2
  have hf_deriv0 : HasDerivAt f 1 0 :=
    dubinin_koebe_f_deriv0 hR_pos F hc₁_ne (fun z hz hzne => hF_ne_zero _ (hinv_mem_V hz hzne)) hF_lim
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0; exact hf_deriv0.differentiableAt.differentiableWithinAt
    · exact (hf_diff_nz z hz h0).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf_diff.analyticOnNhd isOpen_ball
  have hf'0 : deriv f 0 = 1 := hf_deriv0.deriv
  have hf_inj : Set.InjOn f (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases h1 : z₁ = 0
    · by_cases h2 : z₂ = 0
      · exact h1.trans h2.symm
      · exfalso
        rw [h1, hf0] at heq
        exact hf_nz_ne hz₂ h2 heq.symm
    · by_cases h2 : z₂ = 0
      · exfalso
        rw [h2, hf0] at heq
        exact hf_nz_ne hz₁ h1 heq
      · rw [hf_nz_eq h1, hf_nz_eq h2] at heq
        have hF1 := hF_ne_zero _ (hinv_mem_V hz₁ h1)
        have hF2 := hF_ne_zero _ (hinv_mem_V hz₂ h2)
        have hFeq : F ((R : ℂ) / z₁) = F ((R : ℂ) / z₂) := by
          rw [div_eq_div_iff hF1 hF2] at heq
          exact (mul_left_cancel₀ hc₁R_ne heq).symm
        have hweq : (R : ℂ) / z₁ = (R : ℂ) / z₂ :=
          hF_inj (hinv_mem_V hz₁ h1) (hinv_mem_V hz₂ h2) hFeq
        rw [div_eq_div_iff h1 h2] at hweq
        exact (mul_left_cancel₀ hR_c_ne hweq).symm
  have hkoebe := koebe_quarter hf_an hf_inj hf0 hf'0
  have hnot_img : ∀ j : Fin n, (c₁ * (R : ℂ)) / ζ j ∉ f '' ball (0 : ℂ) 1 := by
    intro j ⟨z, hz, hfz⟩
    have hnot0 : (c₁ * (R : ℂ)) / ζ j ≠ 0 := div_ne_zero hc₁R_ne (hζ j)
    have hzne : z ≠ 0 := by
      intro h0
      rw [h0, hf0] at hfz
      exact hnot0 hfz.symm
    rw [hf_nz_eq hzne] at hfz
    have hF_z := hF_ne_zero _ (hinv_mem_V hz hzne)
    have hFz_eq : F ((R : ℂ) / z) = ζ j := by
      rw [div_eq_div_iff hF_z (hζ j)] at hfz
      exact (mul_left_cancel₀ hc₁R_ne hfz).symm
    have hev_p := hF_eq ((R : ℂ) / z) (hinv_mem_V hz hzne)
    rw [hFz_eq] at hev_p
    have hnorm_p : ‖P.eval (ζ j)‖ = (R / ‖z‖) ^ d := by
      rw [hev_p, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hRz_gt : R < R / ‖z‖ := by
      rw [lt_div_iff₀ hz_pos]
      calc R * ‖z‖ < R * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR_pos
        _ = R := mul_one _
    have hpow_gt : R ^ d < (R / ‖z‖) ^ d := pow_lt_pow_left₀ hRz_gt hR_pos.le (by omega)
    rw [hRd, ← hnorm_p] at hpow_gt
    have hj_le : ‖P.eval (ζ j)‖ ≤ R₀ :=
      Finset.le_sup' (fun i : Fin n => ‖P.eval (ζ i)‖) (Finset.mem_univ j)
    linarith
  have hzeta_le : ∀ j : Fin n, ‖ζ j‖ ≤ 4 * ‖c₁‖ * R := by
    intro j
    have hnot_ball : (c₁ * (R : ℂ)) / ζ j ∉ ball (0 : ℂ) ((1 : ℝ) / 4) :=
      fun hm => hnot_img j (hkoebe hm)
    rw [mem_ball_zero_iff, not_lt, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le] at hnot_ball
    have hj_pos : 0 < ‖ζ j‖ := norm_pos_iff.mpr (hζ j)
    have hmul := (le_div_iff₀ hj_pos).mp hnot_ball
    linarith
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n => ‖P.eval (ζ j)‖)
  have hk_norm : ‖P.eval (ζ k)‖ = R₀ := hk_eq.symm
  have hprod_le : (Finset.prod Finset.univ (fun j : Fin n => ‖ζ j‖)) ≤ (4 * ‖c₁‖ * R) ^ n := by
    have hnn : ∀ s : Finset (Fin n),
        Finset.prod s (fun j => ‖ζ j‖) ≤ (4 * ‖c₁‖ * R) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          have hcard : (insert a s).card = s.card + 1 := by simp [ha]
          rw [Finset.prod_insert ha, hcard, pow_succ']
          exact mul_le_mul (hzeta_le a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    simpa using hnn Finset.univ
  have hc₁_norm_pow : ‖c₁‖ ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) * Finset.prod Finset.univ (fun j : Fin n => ‖ζ j‖) := by
    calc ‖c₁‖ ^ (n + 1) = ‖c₁ ^ d‖ := by rw [hd_eq, norm_pow]
      _ = ‖(P.leadingCoeff)⁻¹‖ := by rw [hc₁_pow]
      _ = ‖P.leadingCoeff‖⁻¹ := norm_inv _
      _ = ((n + 1 : ℕ) : ℝ) * Finset.prod Finset.univ (fun j : Fin n => ‖ζ j‖) := by
          rw [hP_lc_norm, inv_inv]
  have hR_pow_n1 : R ^ (n + 1) = R₀ := by rw [← hd_eq]; exact hRd
  let Pprod : ℝ := Finset.prod Finset.univ (fun j : Fin n => ‖ζ j‖)
  have hPprod_pos : 0 < Pprod :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (hζ j)
  have hmul_pow : ‖ζ k‖ * Pprod ≤ (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1) * R₀) * Pprod := by
    calc ‖ζ k‖ * Pprod
        ≤ (4 * ‖c₁‖ * R) * (4 * ‖c₁‖ * R) ^ n :=
          mul_le_mul (hzeta_le k) hprod_le
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (4 * ‖c₁‖ * R) ^ (n + 1) := by rw [pow_succ']
      _ = (4 : ℝ) ^ (n + 1) * ‖c₁‖ ^ (n + 1) * R ^ (n + 1) := by ring
      _ = (4 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * Pprod) * R₀ := by
          rw [hc₁_norm_pow, hR_pow_n1]
      _ = (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1) * R₀) * Pprod := by ring
  have hzk_le : ‖ζ k‖ ≤ ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1) * R₀ :=
    le_of_mul_le_mul_right hmul_pow hPprod_pos
  refine ⟨k, ?_⟩
  rw [norm_div, hk_norm]
  have hzk_pos : 0 < ‖ζ k‖ := norm_pos_iff.mpr (hζ k)
  have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1) := by positivity
  rw [div_le_div_iff₀ hden_pos hzk_pos]
  linarith

end DUKSB

theorem Conjectures.Goldbach.DualsmaleUnivalentKoebeAndSmaleBounds : ((∀ (b : ℕ → ℂ), (∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 → Summable (fun k : ℕ => b k * z ^ k)) → Set.InjOn (fun z : ℂ => z⁻¹ + tsum (fun k : ℕ => b k * z ^ k)) (Metric.ball (0 : ℂ) 1 \ {0}) → Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2) ∧ tsum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2) ≤ 1) ∧ (∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) → Set.InjOn f (Metric.ball (0 : ℂ) 1) → f 0 = 0 → deriv f 0 = 1 → ‖deriv (deriv f) 0‖ ≤ 4 ∧ Metric.ball (0 : ℂ) ((1 : ℝ) / 4) ⊆ f '' Metric.ball (0 : ℂ) 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 ∧ (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ), 1 ≤ n → (∀ j : Fin n, ζ j ≠ 0) → let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); (∃ k : Fin n, ‖P.eval (ζ k) / ζ k‖ ≤ 4) ∧ (∃ k : Fin n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1)) ≤ ‖P.eval (ζ k) / ζ k‖))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hg
    exact DUKSB.gronwall_area_theorem b hb hg
  · intro f hf_an hf_inj hf0 hf'0
    refine ⟨DUKSB.bieberbach_a2_le_four hf_an hf_inj hf0 hf'0,
      DUKSB.koebe_quarter hf_an hf_inj hf0 hf'0, fun z hz => ?_⟩
    exact ⟨DUKSB.growth_lower_bound hf_an hf_inj hf0 hf'0 hz,
      DUKSB.growth_upper_bound hf_an hf_inj hf0 hf'0 hz,
      (DUKSB.distortion_bounds hf_an hf_inj hf'0 hz).1,
      (DUKSB.distortion_bounds hf_an hf_inj hf'0 hz).2⟩
  · intro n ζ hn hζ P' P
    exact ⟨DUKSB.smale_upper_four hn ζ hζ, DUKSB.dubinin_sugawa_lower hn ζ hζ⟩
