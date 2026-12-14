import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeII

/-!
# Positive Bilinear Main Term and CRT/Jacobi Factorization for `boxRoughCount`

This module provides the positive-weight counterpart of `PrimeToSmoothTypeII` for
`boxRoughCount X z₀`:
1. `gaussPosWeight X z₀ w z`: positive indicator of `w * z = 2k + i b^2` with `k ∈ [1, boxK X]`
   and `b ∈ boxRoughs X z₀`.
2. `boxRoughCount_bilinear_sub_gaussPos_le`: reduces bilinear sums of `boxRoughCount X z₀ (m * r)`
   to Gaussian bilinear sums of `gaussPosWeight X z₀ w z`.
3. `offdiag_pos_inner_sum_eq_pair_sum` and `offdiag_pos_mainTerm_error_bound`: extracts the
   explicit off-diagonal main term `pairMainTerm X z₀ H w₁ w₂ q lam₂` with full L2 + boundary +
   non-coprime error control.
4. `sqRoots_two_mul_card_eq_sum_jacobi`: exact CRT + Hensel + Jacobi symbol decomposition of
   `((sqRoots (2 * q) lam₂).card : ℝ)` into 2-adic characters `chi2 mod 8` and squarefree odd
   divisors `d ∣ q_odd`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section GaussPosWeight

private lemma inScaledRange_mul_of_mem {a b Δ v : ℤ} (_hΔ : Δ ≠ 0) (h1 : a ≤ v) (h2 : v ≤ b) :
    inScaledRange a b Δ (Δ * v) := by
  unfold inScaledRange
  split_ifs with hpos
  · exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hpos.le,
      by rw [mul_comm b Δ]; exact mul_le_mul_of_nonneg_left h2 hpos.le⟩
  · have hneg : Δ ≤ 0 := not_lt.mp hpos
    exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonpos_left h2 hneg,
      by rw [mul_comm a Δ]; exact mul_le_mul_of_nonpos_left h1 hneg⟩

private lemma gnorm_nonneg' (z : GaussianInt) : 0 ≤ z.norm := by
  rw [Zsqrtd.norm_def]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma gnorm_re_sq_le' (z : GaussianInt) : z.re.natAbs ^ 2 ≤ z.norm.natAbs := by
  have hz_nn := gnorm_nonneg' z
  have h1 : (z.re.natAbs : ℤ) ^ 2 ≤ z.norm := by
    rw [Zsqrtd.norm_def]; simp; nlinarith [sq_nonneg z.im]
  rw [← Int.natAbs_of_nonneg hz_nn] at h1
  exact_mod_cast h1

private lemma gnorm_im_sq_le' (z : GaussianInt) : z.im.natAbs ^ 2 ≤ z.norm.natAbs := by
  have hz_nn := gnorm_nonneg' z
  have h1 : (z.im.natAbs : ℤ) ^ 2 ≤ z.norm := by
    rw [Zsqrtd.norm_def]; simp; nlinarith [sq_nonneg z.re]
  rw [← Int.natAbs_of_nonneg hz_nn] at h1
  exact_mod_cast h1

/-- Positive Gaussian indicator weight for `boxRoughCount X z₀`. -/
noncomputable def gaussPosWeight (X z₀ : ℕ) (w z : GaussianInt) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
    if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0

lemma gaussPosWeight_nonneg (X z₀ : ℕ) (w z : GaussianInt) : 0 ≤ gaussPosWeight X z₀ w z := by
  unfold gaussPosWeight
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> norm_num

lemma gaussPosWeight_le_one (X z₀ : ℕ) (w z : GaussianInt) : gaussPosWeight X z₀ w z ≤ 1 := by
  unfold gaussPosWeight
  rw [← Finset.sum_product']
  have hcard : (((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
      (fun kb => w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) ≤ 1 := by
    have hc : ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases Finset.mem_filter.mp ha with ⟨_, hea⟩
      rcases Finset.mem_filter.mp hb with ⟨_, heb⟩
      have heq : (⟨(2 * a.1 : ℤ), (a.2 ^ 2 : ℤ)⟩ : GaussianInt) =
          (⟨(2 * b.1 : ℤ), (b.2 ^ 2 : ℤ)⟩ : GaussianInt) := hea.symm.trans heb
      have hre : (2 * a.1 : ℤ) = (2 * b.1 : ℤ) := congrArg Zsqrtd.re heq
      have him : (a.2 ^ 2 : ℤ) = (b.2 ^ 2 : ℤ) := congrArg Zsqrtd.im heq
      have h1 : a.1 = b.1 := by omega
      have h2_sq : a.2 ^ 2 = b.2 ^ 2 := by exact_mod_cast him
      have h2 : a.2 = b.2 := Nat.pow_left_injective (by norm_num : 2 ≠ 0) h2_sq
      exact Prod.ext h1 h2
    exact_mod_cast hc
  have hsum : (∑ kb ∈ Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀,
      if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) =
      (((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  linarith

lemma boxRoughCount_eq_sum_pairs (X z₀ n : ℕ) :
    (boxRoughCount X z₀ n : ℝ) =
      ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
        if (2 * k) ^ 2 + b ^ 4 = n then (1 : ℝ) else 0 := by
  unfold boxRoughCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-- Exact positive off-diagonal inner sum identity (counterpart of `offdiag_inner_sum_eq_pair_sum`). -/
theorem offdiag_pos_inner_sum_eq_pair_sum {X z₀ M q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hM : 1 ≤ M) (hq : 1 ≤ q)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    (∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) =
      ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
        if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
            inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0 := by
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hΔ_ne0 : detIm w₁ w₂ ≠ 0 := by
    intro h0; have := hcong.1; rw [h0] at this; simp at this; omega
  have hodd_re1 : Odd w₁.re := by rcases hpp1.2.2.1 with ⟨h, _⟩; rw [Int.odd_iff]; omega
  -- Expand gaussPosWeight * gaussPosWeight and swap z inside (b1, b2)
  have hexp : (∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) =
      ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
        ∑ z ∈ zBox X M, ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
          if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
             w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
    have h1 : ∀ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z =
        ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
          ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
            if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
               w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      intro z _
      have hgw : ∀ w : GaussianInt, gaussPosWeight X z₀ w z =
          ∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc 1 (boxK X),
            if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 :=
        fun w => Finset.sum_comm
      rw [hgw w₁, hgw w₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
  rw [hexp]
  refine Finset.sum_congr rfl fun b₁ hb₁ => Finset.sum_congr rfl fun b₂ hb₂ => ?_
  -- Use offdiag_inner_sum_eq_pair_sum's exact bijection via Cramer's rule
  -- Actually, compare with the inner triple sum from PrimeToSmoothTypeIICore directly!
  have h_inner : (∑ z ∈ zBox X M, ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
      if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
         w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) =
      if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
          inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0 := by
    have hodd1 : Odd b₁ := odd_of_mem_boxRoughs hz₀ hb₁
    have hodd2 : Odd b₂ := odd_of_mem_boxRoughs hz₀ hb₂
    have hcard_eq : (∑ z ∈ zBox X M, ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
        if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
           w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) =
        (((zBox X M ×ˢ (Finset.Icc 1 (boxK X) ×ˢ Finset.Icc 1 (boxK X))).filter
          (fun t => w₁ * t.1 = (⟨(2 * t.2.1 : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
             w₂ * t.1 = (⟨(2 * t.2.2 : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp
    rw [hcard_eq]
    set S := (zBox X M ×ˢ (Finset.Icc 1 (boxK X) ×ˢ Finset.Icc 1 (boxK X))).filter
      (fun t => w₁ * t.1 = (⟨(2 * t.2.1 : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
         w₂ * t.1 = (⟨(2 * t.2.2 : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt))
    set Δ : ℤ := detIm w₁ w₂
    have hΔ_nat : Δ.natAbs = q := hcong.1
    have hΔ_dvd : ∀ x : ℤ, (q : ℤ) ∣ x ↔ Δ ∣ x := fun x => by
      rw [← hΔ_nat, Int.natAbs_dvd]
    have h2Δ_dvd : ∀ x : ℤ, ((2 * q : ℕ) : ℤ) ∣ x ↔ (2 * Δ) ∣ x := fun x => by
      have h1 : ((2 * q : ℕ) : ℤ) = (2 * Δ).natAbs := by
        rw [Int.natAbs_mul, hΔ_nat]; norm_num
      rw [h1, Int.natAbs_dvd]
    -- Cramer's rule equations for detIm w1 w2 = w1.re * w2.im - w1.im * w2.re
    have hcramer : ∀ (z : GaussianInt), (w₁ * z).im = (b₁ : ℤ) ^ 2 → (w₂ * z).im = (b₂ : ℤ) ^ 2 →
        Δ * z.re = w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2 ∧
        Δ * z.im = w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2 ∧
        Δ * (w₁ * z).re = dotRe w₁ w₂ * (b₁ : ℤ) ^ 2 - w₁.norm * (b₂ : ℤ) ^ 2 ∧
        Δ * (w₂ * z).re = w₂.norm * (b₁ : ℤ) ^ 2 - dotRe w₁ w₂ * (b₂ : ℤ) ^ 2 := by
      intro z h1 h2
      simp only [gmul_im, gmul_re] at h1 h2 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [Δ, detIm]; linear_combination w₂.re * h1 - w₁.re * h2
      · dsimp only [Δ, detIm]; linear_combination -w₂.im * h1 + w₁.im * h2
      · dsimp only [Δ, detIm, dotRe, Zsqrtd.norm]
        linear_combination (w₁.re * w₂.re + w₁.im * w₂.im) * h1 - (w₁.re * w₁.re + w₁.im * w₁.im) * h2
      · dsimp only [Δ, detIm, dotRe, Zsqrtd.norm]
        linear_combination (w₂.re * w₂.re + w₂.im * w₂.im) * h1 - (w₁.re * w₂.re + w₁.im * w₂.im) * h2
    have hle1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      rcases (Finset.mem_filter.mp ht₁).2 with ⟨h1a, h2a⟩
      rcases (Finset.mem_filter.mp ht₂).2 with ⟨h1b, h2b⟩
      have hc1 := hcramer t₁.1 (by rw [h1a]) (by rw [h2a])
      have hc2 := hcramer t₂.1 (by rw [h1b]) (by rw [h2b])
      have hz_re : t₁.1.re = t₂.1.re := mul_left_cancel₀ hΔ_ne0 (by linarith [hc1.1, hc2.1])
      have hz_im : t₁.1.im = t₂.1.im := mul_left_cancel₀ hΔ_ne0 (by linarith [hc1.2.1, hc2.2.1])
      have hz : t₁.1 = t₂.1 := Zsqrtd.ext hz_re hz_im
      rw [hz] at h1a h2a
      have hk1 : t₁.2.1 = t₂.2.1 := by
        have := congrArg Zsqrtd.re (h1a.symm.trans h1b); dsimp at this; omega
      have hk2 : t₁.2.2 = t₂.2.2 := by
        have := congrArg Zsqrtd.re (h2a.symm.trans h2b); dsimp at this; omega
      exact Prod.ext hz (Prod.ext hk1 hk2)
    by_cases hcond : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
        inKBox X w₁ w₂ b₁ b₂
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨hdvd2q, hbox1, hbox2⟩
      have hdvdq : (q : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
        dvd_trans ⟨2, by push_cast; ring⟩ hdvd2q
      have h2q_re1 : ((2 * q : ℕ) : ℤ) ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by
        have heq : w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2 =
            (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 -
            w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left hcong.2.1 _) (dvd_mul_of_dvd_right hdvd2q _)
      have hdiv_re : Δ ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by
        rw [← hΔ_dvd]; exact dvd_trans ⟨2, by push_cast; ring⟩ h2q_re1
      have hdiv_im : Δ ∣ (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) := by
        rw [← hΔ_dvd]
        have heq : w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2 =
            w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) -
            (w₂.im - (lam₂ : ℤ) * w₁.im) * (b₁ : ℤ) ^ 2 := by ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right hdvdq _) (dvd_mul_of_dvd_left hcong.2.2 _)
      rcases hdiv_re with ⟨zr, hzr⟩
      rcases hdiv_im with ⟨zi, hzi⟩
      let z : GaussianInt := ⟨zr, zi⟩
      have him1 : (w₁ * z).im = (b₁ : ℤ) ^ 2 := by
        apply mul_left_cancel₀ hΔ_ne0
        simp only [gmul_im, z]
        dsimp only [Δ, detIm] at hzr hzi ⊢
        linear_combination -w₁.re * hzi - w₁.im * hzr
      have him2 : (w₂ * z).im = (b₂ : ℤ) ^ 2 := by
        apply mul_left_cancel₀ hΔ_ne0
        simp only [gmul_im, z]
        dsimp only [Δ, detIm] at hzr hzi ⊢
        linear_combination -w₂.re * hzi - w₂.im * hzr
      have hcz := hcramer z him1 him2
      have hzr_even : Even zr := by
        rw [h2Δ_dvd] at h2q_re1
        rcases h2q_re1 with ⟨t, ht⟩
        have : zr = 2 * t := mul_left_cancel₀ hΔ_ne0 (by linarith)
        exact ⟨t, by omega⟩
      have hre1_even : Even (w₁ * z).re := by
        simp only [gmul_re, z]
        have him_w1_even : Even w₁.im := by rcases hpp1.2.2.1 with ⟨_, h, _⟩; exact Int.even_iff.mpr h
        rcases hzr_even with ⟨a, ha⟩; rcases him_w1_even with ⟨c, hc⟩
        exact ⟨w₁.re * a - c * zi, by linear_combination w₁.re * ha - zi * hc⟩
      have hre2_even : Even (w₂ * z).re := by
        simp only [gmul_re, z]
        have him_w2_even : Even w₂.im := by rcases hpp2.2.2.1 with ⟨_, h, _⟩; exact Int.even_iff.mpr h
        rcases hzr_even with ⟨a, ha⟩; rcases him_w2_even with ⟨c, hc⟩
        exact ⟨w₂.re * a - c * zi, by linear_combination w₂.re * ha - zi * hc⟩
      have hrange : ∀ (val : ℤ), inScaledRange 2 (2 * (boxK X : ℤ)) Δ (Δ * val) →
          2 ≤ val ∧ val ≤ 2 * (boxK X : ℤ) := by
        intro val hr
        unfold inScaledRange at hr
        split_ifs at hr with hpos
        · exact ⟨by nlinarith, by nlinarith⟩
        · have hneg : Δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hΔ_ne0
          exact ⟨by nlinarith, by nlinarith⟩
      have hr1 := hrange (w₁ * z).re (hcz.2.2.1 ▸ hbox1)
      have hr2 := hrange (w₂ * z).re (hcz.2.2.2 ▸ hbox2)
      rcases hre1_even with ⟨k₁z, hk₁z⟩
      rcases hre2_even with ⟨k₂z, hk₂z⟩
      have hk₁z_pos : 1 ≤ k₁z := by linarith [hr1.1]
      have hk₂z_pos : 1 ≤ k₂z := by linarith [hr2.1]
      let k₁ : ℕ := k₁z.toNat
      let k₂ : ℕ := k₂z.toNat
      have hk₁_eq : (2 * k₁ : ℤ) = (w₁ * z).re := by rw [hk₁z]; dsimp [k₁]; omega
      have hk₂_eq : (2 * k₂ : ℤ) = (w₂ * z).re := by rw [hk₂z]; dsimp [k₂]; omega
      have hk₁_mem : k₁ ∈ Finset.Icc 1 (boxK X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk₂_mem : k₂ ∈ Finset.Icc 1 (boxK X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hw1z : w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) :=
        Zsqrtd.ext hk₁_eq.symm him1
      have hw2z : w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) :=
        Zsqrtd.ext hk₂_eq.symm him2
      have hz_mem : z ∈ zBox X M := by
        rw [mem_zBox_iff]
        have hbnd := box_pair_bounds_and_odd hX hz₀ hk₁_mem hb₁
        have hnorm_prod : w₁.norm * z.norm = ((2 * k₁) ^ 2 + b₁ ^ 4 : ℕ) := by
          rw [← Zsqrtd.norm_mul, hw1z]
          simp [Zsqrtd.norm]; ring
        have hw1_nn : 0 ≤ w₁.norm := gnorm_nonneg' w₁
        have hz_nn : 0 ≤ z.norm := gnorm_nonneg' z
        have hnorm_le : w₁.norm.natAbs * z.norm.natAbs ≤ X := by
          have h1 : ((w₁.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = ((2 * k₁) ^ 2 + b₁ ^ 4 : ℕ) := by
            rw [Nat.cast_mul, Int.natAbs_of_nonneg hw1_nn, Int.natAbs_of_nonneg hz_nn, hnorm_prod]
          have h2 : w₁.norm.natAbs * z.norm.natAbs = (2 * k₁) ^ 2 + b₁ ^ 4 := by exact_mod_cast h1
          omega
        have hw1M : M ≤ w₁.norm.natAbs := by
          have := hpp1.1; rw [← Int.natAbs_of_nonneg hw1_nn] at this; exact_mod_cast this
        have hz_le_XM : z.norm.natAbs ≤ X / M := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
          calc z.norm.natAbs * M = M * z.norm.natAbs := mul_comm _ _
            _ ≤ w₁.norm.natAbs * z.norm.natAbs := Nat.mul_le_mul_right _ hw1M
            _ ≤ X := hnorm_le
        have hz_pos : 1 ≤ z.norm := by
          by_contra h0; push Not at h0
          have hz0 : z.norm = 0 := by omega
          rw [hz0, mul_zero] at hnorm_prod
          have hk1_ge1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁_mem).1
          have : 0 < (2 * k₁) ^ 2 + b₁ ^ 4 := by positivity
          have : ((0 : ℕ) : ℤ) < (((2 * k₁) ^ 2 + b₁ ^ 4 : ℕ) : ℤ) := by exact_mod_cast this
          omega
        exact ⟨hz_pos, by rw [← Int.natAbs_of_nonneg hz_nn]; exact_mod_cast hz_le_XM⟩
      have hmemS : (z, (k₁, k₂)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz_mem, Finset.mem_product.mpr ⟨hk₁_mem, hk₂_mem⟩⟩,
          hw1z, hw2z⟩
      have hcard1 : S.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr ⟨_, hmemS⟩)
      rw [hcard1]; norm_num
    · rw [ite_eq_right hcond]
      suffices h0 : S.card = 0 by rw [h0]; norm_num
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht ⟨hw1z, hw2z⟩
      apply hcond
      rcases Finset.mem_product.mp ht with ⟨_, hk12⟩
      rcases Finset.mem_product.mp hk12 with ⟨hk1, hk2⟩
      have hcz := hcramer t.1 (by rw [hw1z]) (by rw [hw2z])
      have hre1 : (w₁ * t.1).re = 2 * (t.2.1 : ℤ) := by rw [hw1z]
      have hre2 : (w₂ * t.1).re = 2 * (t.2.2 : ℤ) := by rw [hw2z]
      have hbox : inKBox X w₁ w₂ b₁ b₂ := by
        have hk1' := Finset.mem_Icc.mp hk1
        have hk2' := Finset.mem_Icc.mp hk2
        unfold inKBox
        rw [← hcz.2.2.1, ← hcz.2.2.2, hre1, hre2]
        exact ⟨inScaledRange_mul_of_mem hΔ_ne0 (by omega) (by omega),
          inScaledRange_mul_of_mem hΔ_ne0 (by omega) (by omega)⟩
      have h2_re1 : (2 : ℤ) ∣ (w₁ * t.1).re := ⟨t.2.1, by linarith⟩
      have hzr_even : Even t.1.re := by
        have him_w1_even : Even w₁.im := by rcases hpp1.2.2.1 with ⟨_, h, _⟩; exact Int.even_iff.mpr h
        have hre_w1_odd : Odd w₁.re := hodd_re1
        simp only [gmul_re] at h2_re1
        rcases h2_re1 with ⟨a, ha⟩
        rcases him_w1_even with ⟨c, hc⟩
        have h2_mul : Even (w₁.re * t.1.re) := ⟨a + c * t.1.im, by linear_combination ha + t.1.im * hc⟩
        rcases Int.even_or_odd t.1.re with he | ho
        · exact he
        · exfalso
          have hodd_prod : Odd (w₁.re * t.1.re) := hre_w1_odd.mul ho
          rcases h2_mul with ⟨u, hu⟩; rcases hodd_prod with ⟨v, hv⟩; omega
      have h2Δ_re : ((2 * q : ℕ) : ℤ) ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by
        rw [h2Δ_dvd, ← hcz.1]
        rcases hzr_even with ⟨a, ha⟩
        exact ⟨a, by linear_combination Δ * ha⟩
      have h2q_mul : ((2 * q : ℕ) : ℤ) ∣ w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have heq : w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) =
            (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 -
            (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left hcong.2.1 _) h2Δ_re
      have hq_mul_im : (q : ℤ) ∣ w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have hΔ_im : (q : ℤ) ∣ (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) := by
          rw [hΔ_dvd, ← hcz.2.1]; exact dvd_mul_right Δ _
        have heq : w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) =
            (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) +
            (w₂.im - (lam₂ : ℤ) * w₁.im) * (b₁ : ℤ) ^ 2 := by ring
        rw [heq]
        exact dvd_add hΔ_im (dvd_mul_of_dvd_left hcong.2.2 _)
      have hbez : IsCoprime w₁.re w₁.im := Int.isCoprime_iff_gcd_eq_one.mpr hpp1.2.2.2
      rcases hbez with ⟨u, v, huv⟩
      have h2q_mul_im : ((2 * q : ℕ) : ℤ) ∣ w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have him_even : (2 : ℤ) ∣ w₁.im := by rcases hpp1.2.2.1 with ⟨_, h, _⟩; exact Int.dvd_of_emod_eq_zero h
        rcases him_even with ⟨c, hc⟩
        have hq_dvd : (q : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
          have hq_re : (q : ℤ) ∣ w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
            dvd_trans ⟨2, by push_cast; ring⟩ h2q_mul
          have hcomb : (b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2 =
              u * (w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) +
              v * (w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) := by
            linear_combination ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) * huv.symm
          rw [hcomb]
          exact dvd_add (dvd_mul_of_dvd_right hq_re _) (dvd_mul_of_dvd_right hq_mul_im _)
        rcases hq_dvd with ⟨t, ht⟩
        refine ⟨c * t, ?_⟩; push_cast; rw [hc, ht]; ring
      have hdvd2q : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have hcomb : (b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2 =
            u * (w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) +
            v * (w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) := by
          linear_combination ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) * huv.symm
        rw [hcomb]
        exact dvd_add (dvd_mul_of_dvd_right h2q_mul _) (dvd_mul_of_dvd_right h2q_mul_im _)
      exact ⟨hdvd2q, hbox⟩
  exact h_inner

end GaussPosWeight

section PairMainTerm

/-- Off-diagonal main term for positive `gaussPosWeight` inner sum on `(w1, w2)` with `(q, lam2)`. -/
noncomputable def pairMainTerm (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) (q lam₂ : ℕ) : ℝ :=
  (((sqRoots (2 * q) lam₂).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
    ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
      if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)
      else 0

/-- Normalized off-diagonal bound term for the positive main term discrepancy. -/
noncomputable def posOffdiagBoundTerm (ε : ℝ) (X z₀ H M k Q₀ : ℕ) : ℝ :=
  let W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  let Q4 := 4 * M
  offdiagBoundTerm ε X z₀ H M k Q₀ +
    (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)

/-- Pointwise bound on `|subBoxPosCongCount - ((sqRoots (2*q) lam2).card / phi(2*q)) * |R1| * |R2||`. -/
lemma abs_subBoxPosCongCount_sub_main_le {X z₀ H q lam₂ j₁ j₂ : ℕ}
    (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hq : 1 ≤ q) :
    let R₁ := subRoughs X z₀ H j₁
    let R₂ := subRoughs X z₀ H j₂
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) -
      (((sqRoots (2 * q) lam₂).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        ((R₁.card : ℝ) * (R₂.card : ℝ))| ≤
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      4 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) +
      ∑ u ∈ sqRoots (2 * q) lam₂, pairErr R₁ R₂ (2 * q) u := by
  dsimp only
  set R₁ := subRoughs X z₀ H j₁
  set R₂ := subRoughs X z₀ H j₂
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set m := 2 * q
  have hm : 1 ≤ m := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hsplit : (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) =
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      ∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ) := by
    rw [subBoxPosCongCount_eq_sum, subBoxNonCopCount_eq_sum]
    have hcop_eq : (∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)) =
        ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂,
          if (Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
             (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
          then (1 : ℝ) else 0 := by
      have h1 := coprime_cong_count_eq_sum_setPairCount R₁ R₂ (m := m) (lam := lam₂) hm
      have h2 : (((R₁ ×ˢ R₂).filter (fun bb =>
          Nat.Coprime bb.1 m ∧ Nat.Coprime bb.2 m ∧
          (m : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))).card : ℝ) =
          ∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ) := by
        unfold sqRoots; exact_mod_cast h1
      rw [← h2, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases hc : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m ∧
          (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
      · rcases hc with ⟨h1c, h2c, h3c⟩; simp [h1c, h2c, h3c]
      · have hc' : ¬((Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
          (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) := fun ⟨⟨a, b⟩, c⟩ => hc ⟨a, b, c⟩
        simp [hc, hc']
    rw [hcop_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases h1 : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m <;>
    by_cases h2 : (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) <;>
    (split_ifs <;> simp_all [m])
  have hdef1 : (R₁.card : ℝ) - (coprimeCard R₁ m : ℝ) ≤ (Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) :=
    card_subRoughs_noncoprime_le hz₀ hH hq
  have hdef2 : (R₂.card : ℝ) - (coprimeCard R₂ m : ℝ) ≤ (Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) :=
    card_subRoughs_noncoprime_le hz₀ hH hq
  have hle1 : (coprimeCard R₁ m : ℝ) ≤ (R₁.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le R₁ _
  have hle2 : (coprimeCard R₂ m : ℝ) ≤ (R₂.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le R₂ _
  have hR1W : (R₁.card : ℝ) ≤ (W : ℝ) := by exact_mod_cast card_subRoughs_le hH
  have hR2W : (R₂.card : ℝ) ≤ (W : ℝ) := by exact_mod_cast card_subRoughs_le hH
  have hprod_diff : |(coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ) - (R₁.card : ℝ) * (R₂.card : ℝ)| ≤
      2 * (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) := by
    have hnonpos : (coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ) ≤ (R₁.card : ℝ) * (R₂.card : ℝ) :=
      mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.2 hnonpos), neg_sub]
    have hid : (R₁.card : ℝ) * (R₂.card : ℝ) - (coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ) =
        (R₁.card : ℝ) * ((R₂.card : ℝ) - (coprimeCard R₂ m : ℝ)) +
        (coprimeCard R₂ m : ℝ) * ((R₁.card : ℝ) - (coprimeCard R₁ m : ℝ)) := by ring
    rw [hid]
    have h1 : (R₁.card : ℝ) * ((R₂.card : ℝ) - (coprimeCard R₂ m : ℝ)) ≤
        (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) :=
      mul_le_mul hR1W hdef2 (sub_nonneg.2 hle2) (Nat.cast_nonneg _)
    have h2 : (coprimeCard R₂ m : ℝ) * ((R₁.card : ℝ) - (coprimeCard R₁ m : ℝ)) ≤
        (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) :=
      mul_le_mul (hle2.trans hR2W) hdef1 (sub_nonneg.2 hle1) (Nat.cast_nonneg _)
    linarith
  have hcard : ((sqRoots m lam₂).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by
    unfold sqRoots; exact_mod_cast sq_roots_mod_count_le m lam₂ hm
  have hcop_diff : |(∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)) -
      (((sqRoots m lam₂).card : ℝ) / (Nat.totient m : ℝ)) * ((R₁.card : ℝ) * (R₂.card : ℝ))| ≤
      4 * (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) *
        (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) +
      ∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u := by
    have hrew : (((sqRoots m lam₂).card : ℝ) / (Nat.totient m : ℝ)) * ((R₁.card : ℝ) * (R₂.card : ℝ)) =
        ∑ _u ∈ sqRoots m lam₂, ((R₁.card : ℝ) * (R₂.card : ℝ)) / (Nat.totient m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hrew, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ sqRoots m lam₂, ((setPairCount R₁ R₂ m u : ℝ) -
            ((R₁.card : ℝ) * (R₂.card : ℝ)) / (Nat.totient m : ℝ))|
        ≤ ∑ u ∈ sqRoots m lam₂, |(setPairCount R₁ R₂ m u : ℝ) -
            ((R₁.card : ℝ) * (R₂.card : ℝ)) / (Nat.totient m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ sqRoots m lam₂, (pairErr R₁ R₂ m u +
            (2 * (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1))) / (Nat.totient m : ℝ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hid : (setPairCount R₁ R₂ m u : ℝ) - ((R₁.card : ℝ) * (R₂.card : ℝ)) / (Nat.totient m : ℝ) =
              ((setPairCount R₁ R₂ m u : ℝ) -
                ((coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ)) / (Nat.totient m : ℝ)) +
              (((coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ) - (R₁.card : ℝ) * (R₂.card : ℝ)) /
                (Nat.totient m : ℝ)) := by ring
          rw [hid]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_div, abs_of_pos hphi_pos]
          exact div_le_div_of_nonneg_right hprod_diff hphi_pos.le
      _ = (∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u) +
            ((sqRoots m lam₂).card : ℝ) *
              ((2 * (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1))) / (Nat.totient m : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u) +
            (2 * ((Nat.divisors m).card : ℝ)) *
              ((2 * (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1))) / (Nat.totient m : ℝ)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = 4 * (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) *
            (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) +
          ∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u := by ring
  rw [hsplit]
  have hid : (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      (∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)) -
      (((sqRoots m lam₂).card : ℝ) / (Nat.totient m : ℝ)) * ((R₁.card : ℝ) * (R₂.card : ℝ)) =
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      ((∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)) -
        (((sqRoots m lam₂).card : ℝ) / (Nat.totient m : ℝ)) * ((R₁.card : ℝ) * (R₂.card : ℝ))) := by ring
  rw [hid]
  have h1 := (abs_add_le (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ)
      ((∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)) -
        (((sqRoots m lam₂).card : ℝ) / (Nat.totient m : ℝ)) * ((R₁.card : ℝ) * (R₂.card : ℝ)))).trans
    (add_le_add (by rw [abs_of_nonneg (Nat.cast_nonneg (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂))]) hcop_diff)
  linarith

/-- Pointwise off-diagonal discrepancy between the exact positive inner sum and `pairMainTerm`. -/
lemma abs_offdiag_pos_sub_pairMainTerm_le {X z₀ H M q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H)
    (hLH : 4 * H ≤ boxP2 X - (boxP1 X - 1)) (hM : 1 ≤ M) (hq : 1 ≤ q) (hq_le : q ≤ 2 * M)
    (hcop : Nat.Coprime lam₂ q)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    let W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
    let Q4 := 4 * M
    |(∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
      pairMainTerm X z₀ H w₁ w₂ q lam₂| ≤
      2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
      8 * (H : ℝ) ^ 2 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) +
      32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 +
      2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
  dsimp only
  set W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Q4 := 4 * M
  rw [offdiag_pos_inner_sum_eq_pair_sum hX hz₀ hM hq hw₁ hw₂ hcong]
  have hbiU := biUnion_subRoughs_eq (z₀ := z₀) hX hH
  have hdisj := subRoughs_pairwiseDisjoint X z₀ H
  have hsplit : (∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
      if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
          inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) =
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0 := by
    rw [← hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hinner : ∀ b₁ ∈ subRoughs X z₀ H j₁,
        (∑ b₂ ∈ (Finset.range H).biUnion (subRoughs X z₀ H),
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) =
        ∑ j₂ ∈ Finset.range H, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0 := fun b₁ _ => Finset.sum_biUnion hdisj
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hsplit]
  unfold pairMainTerm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hlog_le : (Nat.log 2 q : ℝ) ≤ 2 * (Real.log (Q4 : ℝ) + 1) := by
    have h1 := nat_log2_le_two_mul_log hq
    have h2 : Real.log (q : ℝ) ≤ Real.log (Q4 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ Q4))
    linarith
  have hbox_le : ∀ j₁ ∈ Finset.range H, ∀ j₂ ∈ Finset.range H,
      |(∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) -
        (((sqRoots (2 * q) lam₂).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
          (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
            ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0)| ≤
      2 * (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      8 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) +
      (if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
        (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 else 0) +
      2 * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
    intro j₁ _ j₂ _
    have hpe_nn : 0 ≤ ∑ u ∈ sqRoots (2 * q) lam₂,
        pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
      Finset.sum_nonneg fun _ _ => by unfold pairErr; exact abs_nonneg _
    have hlogQ4_nn : 0 ≤ Real.log (Q4 : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q4) : (1 : ℝ) ≤ (Q4 : ℝ))]
    by_cases hint : isInteriorBox X z₀ H w₁ w₂ j₁ j₂
    · have hnb : ¬ isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ := fun h => h.1 hint
      rw [ite_eq_left hint, ite_eq_right hnb]
      have heq_in : (∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
          if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
              inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) =
          (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) := by
        rw [subBoxPosCongCount_eq_sum]
        refine Finset.sum_congr rfl fun b₁ hb₁ => Finset.sum_congr rfl fun b₂ hb₂ => ?_
        have hk := hint b₁ hb₁ b₂ hb₂
        simp [hk]
      rw [heq_in]
      have hb := abs_subBoxPosCongCount_sub_main_le (X := X) (z₀ := z₀) (H := H)
        (q := q) (lam₂ := lam₂) (j₁ := j₁) (j₂ := j₂) hz₀ hH hq
      dsimp only at hb
      have hmul : 4 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
            (W : ℝ) * ((Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) ≤
          8 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
            (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by
        have h1 : (Nat.log 2 q : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) ≤
            2 * (Real.log (Q4 : ℝ) + 1) * ((W : ℝ) / (z₀ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 4 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) by positivity)
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂)]
    · rw [ite_eq_right hint, mul_zero, sub_zero]
      by_cases hext : isExteriorBox X z₀ H w₁ w₂ j₁ j₂
      · have hzero : (∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
            if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
                inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b₁ hb₁ => Finset.sum_eq_zero fun b₂ hb₂ => ?_
          rw [ite_eq_right (fun h => hext b₁ hb₁ b₂ hb₂ h.2)]
        rw [hzero, abs_zero]
        have hnn1 : 0 ≤ 2 * (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) := by positivity
        have hnn2 : 0 ≤ 8 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
            (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by positivity
        have hnn3 : 0 ≤ (if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
            (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 else 0) := by
          split_ifs <;> positivity
        linarith
      · have hbdry : isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ := ⟨hint, hext⟩
        rw [ite_eq_left hbdry]
        have hnn_sum : 0 ≤ ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
            if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
                inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        rw [abs_of_nonneg hnn_sum]
        have hle_pos : (∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
            if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
                inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) ≤
            (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) := by
          rw [subBoxPosCongCount_eq_sum]
          refine Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ => ?_
          split_ifs <;> simp_all
        have hpos := subBoxPosCongCount_le (X := X) (z₀ := z₀) (H := H) (q := q) (lam₂ := lam₂)
          (j₁ := j₁) (j₂ := j₂) hH hq
        dsimp only at hpos
        have hnn2 : 0 ≤ 8 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
            (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂)]
  calc |∑ j₁ ∈ Finset.range H,
          ((∑ j₂ ∈ Finset.range H,
              ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
                if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
                    inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) -
            ∑ j₂ ∈ Finset.range H,
              (((sqRoots (2 * q) lam₂).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
                (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
                  ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0))|
      ≤ ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          |(∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
              if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
                  inKBox X w₁ w₂ b₁ b₂ then (1 : ℝ) else 0) -
            (((sqRoots (2 * q) lam₂).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
              (if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
                ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) else 0)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ => ?_)
        rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          (2 * (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
            8 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
              (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) +
            (if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
              (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 else 0) +
            2 * ∑ u ∈ sqRoots (2 * q) lam₂,
              pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) :=
        Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hbox_le j₁ hj₁ j₂ hj₂
    _ ≤ _ := by
        simp_rw [Finset.sum_add_distrib]
        have hnc : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            2 * (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ)) =
            2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) := by
          simp_rw [← Finset.mul_sum]; rw [sum_subBoxNonCopCount_eq hX hz₀ hH hcop]
        have hconst : (∑ _j₁ ∈ Finset.range H, ∑ _j₂ ∈ Finset.range H,
            8 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
              (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) =
            8 * (H : ℝ) ^ 2 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
              (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) := by
          simp [Finset.sum_const]; ring
        have hbdry_card : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
              (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 else 0) ≤
            32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 := by
          have hrew : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
                (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 else 0) =
              ((((Finset.range H ×ˢ Finset.range H).filter
                  (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2)).card : ℝ)) *
                ((2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2) := by
            rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hrew]
          have hcard : (((Finset.range H ×ˢ Finset.range H).filter
              (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2)).card : ℝ) ≤ 32 * (H : ℝ) := by
            exact_mod_cast card_boundaryBoxes_le (z₀ := z₀) w₁ w₂ hX hH hLH
          have hmul := mul_le_mul_of_nonneg_right hcard
            (show 0 ≤ (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 by positivity)
          linarith
        have hpe : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            2 * ∑ u ∈ sqRoots (2 * q) lam₂,
              pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) =
            2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              ∑ u ∈ sqRoots (2 * q) lam₂,
                pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
          simp_rw [← Finset.mul_sum]
        rw [hnc, hconst, hpe]
        exact add_le_add (add_le_add (add_le_add le_rfl le_rfl) hbdry_card) (by simp_rw [Finset.mul_sum]; exact le_rfl)

end PairMainTerm

section SqRootsJacobi

private lemma mem_sqRoots_iff {m lam u : ℕ} :
    u ∈ sqRoots m lam ↔ u < m ∧ Nat.Coprime u m ∧ ((m : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ))) := by
  unfold sqRoots
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
  · have hZ : ((u : ℤ) ^ 2) % (m : ℤ) = (lam : ℤ) % (m : ℤ) := by
      have : ((u ^ 2 % m : ℕ) : ℤ) = ((lam % m : ℕ) : ℤ) := by exact_mod_cast h3
      simpa [Int.natCast_emod] using this
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
  · have hZ : ((u : ℤ) ^ 2) % (m : ℤ) = (lam : ℤ) % (m : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h3)
    have : ((u ^ 2 % m : ℕ) : ℤ) = ((lam % m : ℕ) : ℤ) := by
      simpa [Int.natCast_emod] using hZ
    exact_mod_cast this

private lemma coprime_mod_left_iff_aux (u m : ℕ) : Nat.Coprime (u % m) m ↔ Nat.Coprime u m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm u m, Nat.gcd_rec m u,
    Nat.gcd_comm]

/-- The 4 Dirichlet-like real characters mod 8 (`1, χ₄, χ₈₊, χ₈₋`) on odd integers. -/
def chi2 (j : Fin 4) (n : ℕ) : ℝ :=
  match j with
  | 0 => 1
  | 1 => if n % 4 = 1 then 1 else -1
  | 2 => if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
  | 3 => if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

/-- Weight of each mod-8 character in `sqRoots (2^(e+1)) lam` (`e = q.factorization 2`). -/
def twoPartWeight (e : ℕ) (j : Fin 4) : ℝ :=
  match e, j with
  | 0, 0 => 1
  | 0, _ => 0
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, _ => 0
  | _ + 2, _ => 1

lemma sqRoots_two_pow_card {e lam : ℕ} (hodd : Odd lam) :
    ((sqRoots (2 ^ (e + 1)) lam).card : ℝ) =
      ∑ j : Fin 4, twoPartWeight e j * chi2 j lam := by
  have hmod8 : lam % 8 = 1 ∨ lam % 8 = 3 ∨ lam % 8 = 5 ∨ lam % 8 = 7 := by
    rcases hodd with ⟨k, rfl⟩; omega
  match e with
  | 0 =>
    have hset : sqRoots (2 ^ (0 + 1)) lam = {1} := by
      change sqRoots 2 lam = {1}
      ext u; simp only [mem_sqRoots_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hcop, _⟩; interval_cases u
        · exfalso; simp at hcop
        · rfl
      · rintro rfl; refine ⟨by norm_num, by decide, ?_⟩
        rcases hodd with ⟨k, rfl⟩; exact ⟨-k, by push_cast; ring⟩
    rw [hset, Finset.card_singleton]; simp [Fin.sum_univ_four, twoPartWeight, chi2]
  | 1 =>
    have h22 : 2 ^ (1 + 1) = 4 := by norm_num
    rw [h22]
    rcases hmod8 with h1 | h3 | h5 | h7
    · have hset : sqRoots 4 lam = {1, 3} := by
        ext u; simp only [mem_sqRoots_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hcop, _⟩; interval_cases u <;> simp_all [Nat.Coprime]
        · rintro (rfl | rfl)
          · refine ⟨by norm_num, by decide, ?_⟩; omega
          · refine ⟨by norm_num, by decide, ?_⟩; omega
      rw [hset]; simp [Fin.sum_univ_four, twoPartWeight, chi2, show lam % 4 = 1 by omega]; norm_num
    · have hset : sqRoots 4 lam = ∅ := by
        ext u; simp only [mem_sqRoots_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hu, _, hdvd⟩; interval_cases u <;> omega
      rw [hset]; simp [Fin.sum_univ_four, twoPartWeight, chi2, show lam % 4 ≠ 1 by omega]
    · have hset : sqRoots 4 lam = {1, 3} := by
        ext u; simp only [mem_sqRoots_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hcop, _⟩; interval_cases u <;> simp_all [Nat.Coprime]
        · rintro (rfl | rfl)
          · refine ⟨by norm_num, by decide, ?_⟩; omega
          · refine ⟨by norm_num, by decide, ?_⟩; omega
      rw [hset]; simp [Fin.sum_univ_four, twoPartWeight, chi2, show lam % 4 = 1 by omega]; norm_num
    · have hset : sqRoots 4 lam = ∅ := by
        ext u; simp only [mem_sqRoots_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hu, _, hdvd⟩; interval_cases u <;> omega
      rw [hset]; simp [Fin.sum_univ_four, twoPartWeight, chi2, show lam % 4 ≠ 1 by omega]
  | k + 2 =>
    have hrhs : ∑ j : Fin 4, twoPartWeight (k + 2) j * chi2 j lam = if lam % 8 = 1 then 4 else 0 := by
      simp only [Fin.sum_univ_four, twoPartWeight, one_mul, chi2]
      rcases hmod8 with h | h | h | h
      · have h4 : lam % 4 = 1 := by omega
        simp [h, h4]; norm_num
      · have h4 : lam % 4 = 3 := by omega
        simp [h, h4]
      · have h4 : lam % 4 = 1 := by omega
        simp [h, h4]
      · have h4 : lam % 4 = 3 := by omega
        simp [h, h4]
    rw [hrhs]
    by_cases h1 : lam % 8 = 1
    · rw [ite_eq_left h1]
      suffices hcard : ∀ m : ℕ, (sqRoots (2 ^ (m + 3)) lam).card = 4 by exact_mod_cast hcard k
      intro m
      induction m with
      | zero =>
        have hset : sqRoots 8 lam = {1, 3, 5, 7} := by
          ext u; simp only [mem_sqRoots_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu, hcop, _⟩; interval_cases u <;> simp_all [Nat.Coprime]
          · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide, by omega⟩
        simpa using congrArg Finset.card hset
      | succ m ih =>
        let M : ℕ := 2 ^ (m + 3)
        let H : ℕ := 2 ^ (m + 2)
        have hM2 : 2 ^ (m + 4) = 2 * M := by dsimp [M]; ring
        have hMH : M = 2 * H := by dsimp [M, H]; ring
        have hH_pos : 0 < H := by positivity
        have hM_pos : 0 < M := by positivity
        have h2_dvd_M : 2 ∣ M := ⟨H, hMH⟩
        have h2_dvd_H : 2 ∣ H := ⟨2 ^ (m + 1), by dsimp [H]; ring⟩
        have hsq_even : (2 * M) ∣ H * H := by
          rw [← hM2]; dsimp [H]; rw [← pow_add]
          exact Nat.pow_dvd_pow 2 (by omega)
        have hMM_even : (2 * M) ∣ M * M := mul_dvd_mul_right h2_dvd_M M
        rw [hM2, ← ih]
        refine Finset.card_bij (fun x _ => if x < M then x else (x - M + H) % M) ?_ ?_ ?_
        · intro x hx
          rcases mem_sqRoots_iff.1 hx with ⟨hxlt, hxcop, hxdvd⟩
          have hodd_x : Odd x := Nat.coprime_two_right.1 (hxcop.coprime_dvd_right (dvd_mul_right 2 M))
          have hcopM : ∀ y : ℕ, Odd y → Nat.Coprime y M := fun y hy => by
            dsimp [M]; exact (Nat.coprime_two_right.mpr hy).pow_right _
          split_ifs with hlt
          · exact mem_sqRoots_iff.2 ⟨hlt, hcopM x hodd_x,
              dvd_trans (by exact_mod_cast dvd_mul_left M 2) hxdvd⟩
          · have hy_odd : Odd ((x - M + H) % M) := by
              rw [Nat.odd_iff, Nat.mod_mod_of_dvd (x - M + H) h2_dvd_M]
              rcases hodd_x with ⟨a, ha⟩; rcases h2_dvd_M with ⟨b, hb⟩; rcases h2_dvd_H with ⟨c, hc⟩
              omega
            refine mem_sqRoots_iff.2 ⟨Nat.mod_lt _ hM_pos, hcopM _ hy_odd, ?_⟩
            have hmod : (((x - M + H) % M : ℕ) : ℤ) ^ 2 - (lam : ℤ) ≡ (x : ℤ) ^ 2 - (lam : ℤ) [ZMOD (M : ℤ)] := by
              have h1 : (((x - M + H) % M : ℕ) : ℤ) ≡ (x - M + H : ℕ) [ZMOD (M : ℤ)] := by
                rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
              have h2 : ((x - M + H : ℕ) : ℤ) = (x : ℤ) - (M : ℤ) + (H : ℤ) := by omega
              rw [Int.ModEq] at h1 ⊢
              have h3 : (M : ℤ) ∣ (((x - M + H) % M : ℕ) : ℤ) - ((x - M + H : ℕ) : ℤ) :=
                Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
              have h4 : (M : ℤ) ∣ (((x - M + H) % M : ℕ) : ℤ) ^ 2 - ((x - M + H : ℕ) : ℤ) ^ 2 := by
                have : (((x - M + H) % M : ℕ) : ℤ) ^ 2 - ((x - M + H : ℕ) : ℤ) ^ 2 =
                    ((((x - M + H) % M : ℕ) : ℤ) - ((x - M + H : ℕ) : ℤ)) *
                    ((((x - M + H) % M : ℕ) : ℤ) + ((x - M + H : ℕ) : ℤ)) := by ring
                rw [this]; exact dvd_mul_of_dvd_left h3 _
              have h5 : (M : ℤ) ∣ ((x - M + H : ℕ) : ℤ) ^ 2 - (x : ℤ) ^ 2 := by
                rw [h2]
                have hHH : (M : ℤ) ∣ (H : ℤ) ^ 2 := by
                  have h' : M ∣ H ^ 2 := by rw [sq]; exact dvd_trans (dvd_mul_left M 2) hsq_even
                  exact_mod_cast h'
                rcases hHH with ⟨t, ht⟩
                refine ⟨(M : ℤ) - (x : ℤ) - 2 * (H : ℤ) + t, ?_⟩
                have hMH_z : (M : ℤ) = 2 * (H : ℤ) := by exact_mod_cast hMH
                linear_combination ht - (x : ℤ) * hMH_z
              have h6 : (M : ℤ) ∣ ((((x - M + H) % M : ℕ) : ℤ) ^ 2 - (lam : ℤ)) - ((x : ℤ) ^ 2 - (lam : ℤ)) := by
                have := dvd_add h4 h5
                convert this using 1; ring
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h6)
            have hM_x : (M : ℤ) ∣ ((x : ℤ) ^ 2 - (lam : ℤ)) :=
              dvd_trans (by exact_mod_cast dvd_mul_left M 2) hxdvd
            exact Int.dvd_of_emod_eq_zero (by rw [hmod]; exact Int.emod_eq_zero_of_dvd hM_x)
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases mem_sqRoots_iff.1 hx₁ with ⟨hx1_lt, hx1_cop, hx1_dvd⟩
          rcases mem_sqRoots_iff.1 hx₂ with ⟨hx2_lt, hx2_cop, hx2_dvd⟩
          have hodd_of : ∀ x, Nat.Coprime x (2 * M) → Odd x := fun x hc =>
            Nat.coprime_two_right.1 (hc.coprime_dvd_right (dvd_mul_right 2 M))
          have hcontra : ∀ a b, a < M → M ≤ b → b < 2 * M → Odd b →
              ((2 * M : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 - (lam : ℤ)) →
              ((2 * M : ℕ) : ℤ) ∣ ((b : ℤ) ^ 2 - (lam : ℤ)) →
              a = (b - M + H) % M → False := by
            intro a b ha hb1 hb2 hbo hda hdb hab
            have hmod_ab : (M : ℤ) ∣ ((a : ℤ) - ((b : ℤ) - (M : ℤ) + (H : ℤ))) := by
              have h1 : (a : ℤ) % (M : ℤ) = ((b - M + H : ℕ) : ℤ) % (M : ℤ) := by
                rw [hab, Int.natCast_emod, Int.emod_emod]
              have h2 : ((b - M + H : ℕ) : ℤ) = (b : ℤ) - (M : ℤ) + (H : ℤ) := by omega
              rw [h2] at h1
              exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h1)
            rcases hmod_ab with ⟨s, hs⟩
            have ha_eq : (a : ℤ) = (b : ℤ) + (H : ℤ) + (s - 1) * (M : ℤ) := by linarith
            have h2M_sub : ((2 * M : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) := by
              have := dvd_sub hda hdb; convert this using 1; ring
            have hHH : ((2 * M : ℕ) : ℤ) ∣ (H : ℤ) ^ 2 := by
              exact_mod_cast (by simpa [sq] using hsq_even : 2 * M ∣ H ^ 2)
            have h2H : (2 : ℤ) * (H : ℤ) = (M : ℤ) := by exact_mod_cast hMH.symm
            rcases hbo with ⟨kb, hkb⟩
            have hdiff_mod : ((2 * M : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 - (b : ℤ) ^ 2 - (M : ℤ)) := by
              rw [ha_eq]
              rcases hHH with ⟨t, ht⟩
              have hMs : ((2 * M : ℕ) : ℤ) ∣ (M : ℤ) ^ 2 := by
                exact_mod_cast (by simpa [sq] using hMM_even : 2 * M ∣ M ^ 2)
              rcases hMs with ⟨t2, ht2⟩
              have hHM : ((2 * M : ℕ) : ℤ) ∣ 2 * (H : ℤ) * (M : ℤ) := by
                refine ⟨H, ?_⟩; push_cast; linarith
              rcases hHM with ⟨t3, ht3⟩
              refine ⟨t + (s - 1) ^ 2 * t2 + (s - 1) * t3 + (s - 1) * (b : ℤ) + (kb : ℤ), ?_⟩
              have hbz : (b : ℤ) = 2 * (kb : ℤ) + 1 := by exact_mod_cast hkb
              push_cast at ht ht2 ht3 ⊢
              linear_combination ht + (s - 1) ^ 2 * ht2 + (s - 1) * ht3 + (b : ℤ) * h2H + (M : ℤ) * hbz
            have hM_dvd : ((2 * M : ℕ) : ℤ) ∣ (M : ℤ) := by
              have := dvd_sub h2M_sub hdiff_mod; convert this using 1; ring
            rcases hM_dvd with ⟨r, hr⟩
            push_cast at hr
            have : 2 * r = 1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne' : (M : ℤ) ≠ 0) (by linarith)
            omega
          split_ifs at heq with h1 h2 h2
          · exact heq
          · exact False.elim (hcontra x₁ x₂ h1 (not_lt.1 h2) hx2_lt (hodd_of x₂ hx2_cop) hx1_dvd hx2_dvd heq)
          · exact False.elim (hcontra x₂ x₁ h2 (not_lt.1 h1) hx1_lt (hodd_of x₁ hx1_cop) hx2_dvd hx1_dvd heq.symm)
          · have h1m : x₁ - M < M := by omega
            have h2m : x₂ - M < M := by omega
            have hadd_mod : ∀ a, a < M → (a + H) % M = if a + H < M then a + H else a + H - M := by
              intro a ha
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have heq' := heq
            rw [hadd_mod (x₁ - M) h1m, hadd_mod (x₂ - M) h2m] at heq'
            split_ifs at heq' <;> omega
        · intro u hu
          rcases mem_sqRoots_iff.1 hu with ⟨hult, hucop, hudvd⟩
          have hodd_u : Odd u := Nat.coprime_two_right.1 (hucop.coprime_dvd_right h2_dvd_M)
          by_cases h2M : ((2 * M : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ))
          · refine ⟨u, mem_sqRoots_iff.2 ⟨by omega,
              (Nat.coprime_mul_iff_right.2 ⟨Nat.coprime_two_right.2 hodd_u, hucop⟩), h2M⟩, ?_⟩
            rw [ite_eq_left hult]
          · let y : ℕ := (u + H) % M + M
            have hy_ge : ¬ y < M := by dsimp [y]; omega
            have hy_lt : y < 2 * M := by dsimp [y]; have := Nat.mod_lt (u + H) hM_pos; omega
            have hy_odd : Odd y := by
              dsimp [y]
              rw [Nat.odd_iff, Nat.add_mod, Nat.mod_mod_of_dvd (u + H) h2_dvd_M]
              rcases hodd_u with ⟨a, ha⟩; rcases h2_dvd_M with ⟨b, hb⟩; rcases h2_dvd_H with ⟨c, hc⟩
              omega
            have hy_cop : Nat.Coprime y (2 * M) :=
              Nat.coprime_mul_iff_right.2 ⟨Nat.coprime_two_right.2 hy_odd,
                by dsimp [M]; exact (Nat.coprime_two_right.2 hy_odd).pow_right _⟩
            have hy_dvd : ((2 * M : ℕ) : ℤ) ∣ ((y : ℤ) ^ 2 - (lam : ℤ)) := by
              rcases hudvd with ⟨q0, hq0⟩
              have hq0_odd : Odd q0 := by
                rcases Int.even_or_odd q0 with ⟨t, ht⟩ | ho
                · exfalso; apply h2M; exact ⟨t, by push_cast; linear_combination hq0 + (M : ℤ) * ht⟩
                · exact ho
              have hmod_y : (M : ℤ) ∣ ((y : ℤ) - ((u : ℤ) + (H : ℤ))) := by
                have h1 : (y : ℤ) % (M : ℤ) = ((u + H : ℕ) : ℤ) % (M : ℤ) := by
                  dsimp [y]; push_cast; rw [Int.add_emod_right, Int.emod_emod]
                push_cast at h1
                exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h1)
              rcases hmod_y with ⟨s, hs⟩
              have hy_eq : (y : ℤ) = (u : ℤ) + (H : ℤ) + s * (M : ℤ) := by linarith
              have hHH : ((2 * M : ℕ) : ℤ) ∣ (H : ℤ) ^ 2 := by
                exact_mod_cast (by simpa [sq] using hsq_even : 2 * M ∣ H ^ 2)
              have hMs : ((2 * M : ℕ) : ℤ) ∣ (M : ℤ) ^ 2 := by
                exact_mod_cast (by simpa [sq] using hMM_even : 2 * M ∣ M ^ 2)
              have hHM : ((2 * M : ℕ) : ℤ) ∣ 2 * (H : ℤ) * (M : ℤ) :=
                ⟨H, by push_cast; linarith [show (M : ℤ) = 2 * (H : ℤ) by exact_mod_cast hMH]⟩
              rcases hHH with ⟨t1, ht1⟩; rcases hMs with ⟨t2, ht2⟩; rcases hHM with ⟨t3, ht3⟩
              rcases hodd_u with ⟨ku, hku⟩; rcases hq0_odd with ⟨kq, hkq⟩
              have h2H : (2 : ℤ) * (H : ℤ) = (M : ℤ) := by exact_mod_cast hMH.symm
              have huz : (u : ℤ) = 2 * (ku : ℤ) + 1 := by exact_mod_cast hku
              refine ⟨t1 + s ^ 2 * t2 + s * t3 + s * (u : ℤ) + (ku : ℤ) + kq + 1, ?_⟩
              rw [hy_eq]; push_cast at ht1 ht2 ht3 ⊢
              linear_combination ht1 + s ^ 2 * ht2 + s * ht3 + hq0 + (u : ℤ) * h2H + (M : ℤ) * huz + (M : ℤ) * hkq
            refine ⟨y, mem_sqRoots_iff.2 ⟨hy_lt, hy_cop, hy_dvd⟩, ?_⟩
            rw [ite_eq_right hy_ge]
            dsimp [y]; rw [Nat.add_sub_cancel]
            have : ((u + H) % M + H) % M = (u + 2 * H) % M := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            rw [this, ← hMH, Nat.add_mod_right, Nat.mod_eq_of_lt hult]
    · rw [ite_eq_right h1]
      suffices h0 : sqRoots (2 ^ (k + 3)) lam = ∅ by rw [h0]; simp
      ext u; simp only [mem_sqRoots_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, hcop, hdvd⟩
      have h8 : (8 : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ)) :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 (show 3 ≤ k + 3 by omega)) hdvd
      have hu_odd_p : Odd u := Nat.coprime_two_right.1 (hcop.coprime_dvd_right (dvd_pow_self 2 (by omega)))
      have hu_odd : u % 2 = 1 := Nat.odd_iff.1 hu_odd_p
      have hu8 : (u % 8) = 1 ∨ (u % 8) = 3 ∨ (u % 8) = 5 ∨ (u % 8) = 7 := by omega
      have hsq8 : (u ^ 2) % 8 = 1 := by
        have : (u ^ 2) % 8 = ((u % 8) ^ 2) % 8 := by rw [Nat.pow_mod]
        rw [this]; rcases hu8 with h | h | h | h <;> rw [h] <;> norm_num
      have heq8Z : ((u : ℤ) ^ 2) % 8 = (lam : ℤ) % 8 :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h8)
      have heq8 : (u ^ 2) % 8 = lam % 8 := by
        have : ((u ^ 2 % 8 : ℕ) : ℤ) = ((lam % 8 : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using heq8Z
        exact_mod_cast this
      omega

/-- Multiplicativity of `(sqRoots m lam).card` for coprime moduli `m, n`. -/
lemma sqRoots_mul_card {m n lam : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    (sqRoots (m * n) lam).card = (sqRoots m lam).card * (sqRoots n lam).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => (u % m, u % n)) ?_ ?_ ?_
  · intro u hu
    rcases mem_sqRoots_iff.1 hu with ⟨_, huc, hdvd⟩
    refine Finset.mem_product.2 ⟨mem_sqRoots_iff.2 ⟨Nat.mod_lt u (by omega),
        (coprime_mod_left_iff_aux u m).2 (huc.coprime_dvd_right (dvd_mul_right m n)), ?_⟩,
      mem_sqRoots_iff.2 ⟨Nat.mod_lt u (by omega),
        (coprime_mod_left_iff_aux u n).2 (huc.coprime_dvd_right (dvd_mul_left n m)), ?_⟩⟩
    · have hm_dvd : (m : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ)) :=
        dvd_trans (by exact_mod_cast dvd_mul_right m n) hdvd
      have hmod : ((u % m : ℕ) : ℤ) ^ 2 ≡ (u : ℤ) ^ 2 [ZMOD (m : ℤ)] :=
        Int.ModEq.pow 2 (by rw [Int.ModEq, Int.natCast_emod, Int.emod_emod])
      exact Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, hmod, ← Int.sub_emod]; exact Int.emod_eq_zero_of_dvd hm_dvd)
    · have hn_dvd : (n : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ)) :=
        dvd_trans (by exact_mod_cast dvd_mul_left n m) hdvd
      have hmod : ((u % n : ℕ) : ℤ) ^ 2 ≡ (u : ℤ) ^ 2 [ZMOD (n : ℤ)] :=
        Int.ModEq.pow 2 (by rw [Int.ModEq, Int.natCast_emod, Int.emod_emod])
      exact Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, hmod, ← Int.sub_emod]; exact Int.emod_eq_zero_of_dvd hn_dvd)
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1lt := (mem_sqRoots_iff.1 hu₁).1
    have h2lt := (mem_sqRoots_iff.1 hu₂).1
    have hm_eq : u₁ ≡ u₂ [MOD m] := congrArg Prod.fst heq
    have hn_eq : u₁ ≡ u₂ [MOD n] := congrArg Prod.snd heq
    have hmn := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hm_eq, hn_eq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmn
    exact hmn
  · intro ab hab
    rcases Finset.mem_product.1 hab with ⟨ha, hb⟩
    rcases mem_sqRoots_iff.1 ha with ⟨halt, hac, hadvd⟩
    rcases mem_sqRoots_iff.1 hb with ⟨hblt, hbc, hbdvd⟩
    let cr := Nat.chineseRemainder hcop ab.1 ab.2
    let u := cr.val % (m * n)
    have hum : u % m = ab.1 := by
      have h1 : u ≡ cr.val [MOD m] := (Nat.mod_modEq cr.val (m * n)).of_dvd (dvd_mul_right m n)
      have h2 := h1.trans cr.property.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt halt] at h2
    have hun : u % n = ab.2 := by
      have h1 : u ≡ cr.val [MOD n] := (Nat.mod_modEq cr.val (m * n)).of_dvd (dvd_mul_left n m)
      have h2 := h1.trans cr.property.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hblt] at h2
    refine ⟨u, mem_sqRoots_iff.2 ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩, Prod.ext hum hun⟩
    · exact Nat.coprime_mul_iff_right.2 ⟨(coprime_mod_left_iff_aux u m).1 (hum ▸ hac),
        (coprime_mod_left_iff_aux u n).1 (hun ▸ hbc)⟩
    · have hm_u : (m : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ)) := by
        have hmod : (u : ℤ) ^ 2 ≡ (ab.1 : ℤ) ^ 2 [ZMOD (m : ℤ)] :=
          Int.ModEq.pow 2 (by rw [Int.ModEq, ← Int.natCast_emod, hum, ← Int.natCast_emod, Nat.mod_eq_of_lt halt])
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, ← Int.sub_emod]; exact Int.emod_eq_zero_of_dvd hadvd)
      have hn_u : (n : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ)) := by
        have hmod : (u : ℤ) ^ 2 ≡ (ab.2 : ℤ) ^ 2 [ZMOD (n : ℤ)] :=
          Int.ModEq.pow 2 (by rw [Int.ModEq, ← Int.natCast_emod, hun, ← Int.natCast_emod, Nat.mod_eq_of_lt hblt])
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, ← Int.sub_emod]; exact Int.emod_eq_zero_of_dvd hbdvd)
      have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast hcop)
      have hmul := hcopZ.mul_dvd hm_u hn_u
      rwa [← Nat.cast_mul] at hmul

/-- For an odd prime `p` and `k ≥ 1` with `Nat.Coprime lam p`,
`(sqRoots (p ^ k) lam).card = 1 + jacobiSym lam p` (as integers / reals). -/
lemma sqRoots_odd_prime_pow_card {p k lam : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hk : 1 ≤ k) (hcop : Nat.Coprime lam p) :
    ((sqRoots (p ^ k) lam).card : ℤ) = 1 + jacobiSym (lam : ℤ) p := by
  have hbase : ((sqRoots p lam).card : ℤ) = 1 + jacobiSym (lam : ℤ) p := by
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by rcases hp_odd with ⟨t, rfl⟩; omega
    rw [← jacobiSym.legendreSym.to_jacobiSym p (lam : ℤ)]
    have hne0 : ((lam : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (lam : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
      have hdvdN : p ∣ lam := by exact_mod_cast hdvd
      exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hdvdN (dvd_refl p))
    by_cases hsq : IsSquare ((lam : ℤ) : ZMod p)
    · rw [(legendreSym.eq_one_iff p hne0).2 hsq]
      rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h0 => hne0 (by rw [hr, h0, mul_zero])
      have hr_ne_neg : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by
          calc (2 : ZMod p) * r = r + r := two_mul r
            _ = r + -r := by nth_rw 2 [heq]
            _ = 0 := add_neg_cancel r
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; exact hp2 (by
            have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
            have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega)
        exact hr0 ((mul_eq_zero.1 h2r).resolve_left h2ne)
      have hset : sqRoots p lam = {r.val, (-r).val} := by
        ext u; simp only [mem_sqRoots_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hult, _, hdvd⟩
          have hz : ((u : ZMod p) - r) * ((u : ZMod p) + r) = 0 := by
            have h0 : ((u : ZMod p) ^ 2 - ((lam : ℤ) : ZMod p)) = 0 := by
              have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) ^ 2 - (lam : ℤ)) p).2 hdvd
              simpa using this
            rw [hr, ← sq] at h0; linear_combination h0
          rcases mul_eq_zero.1 hz with h1 | h2
          · left; have : (u : ZMod p) = r := sub_eq_zero.1 h1
            rw [← this, ZMod.val_natCast_of_lt hult]
          · right; have : (u : ZMod p) = -r := eq_neg_of_add_eq_zero_left h2
            rw [← this, ZMod.val_natCast_of_lt hult]
        · rintro (rfl | rfl)
          · refine ⟨r.val_lt, ?_, ?_⟩
            · exact Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 fun hd =>
                hr0 (by rw [← ZMod.natCast_zmod_val r, (ZMod.natCast_eq_zero_iff _ _).2 hd]))
            · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              have hr' : (lam : ZMod p) = r * r := by simpa using hr
              push_cast; rw [ZMod.natCast_zmod_val, hr', sq]; ring
          · refine ⟨(-r).val_lt, ?_, ?_⟩
            · exact Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 fun hd =>
                (neg_ne_zero.2 hr0) (by rw [← ZMod.natCast_zmod_val (-r), (ZMod.natCast_eq_zero_iff _ _).2 hd]))
            · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              have hr' : (lam : ZMod p) = r * r := by simpa using hr
              push_cast; rw [ZMod.natCast_zmod_val, neg_sq, hr', sq]; ring
      have hne_val : r.val ≠ (-r).val := fun h => hr_ne_neg (ZMod.val_injective p h)
      rw [hset, Finset.card_pair hne_val]; norm_num
    · rw [(legendreSym.eq_neg_one_iff p).2 hsq]
      have hset : sqRoots p lam = ∅ := by
        ext u; simp only [mem_sqRoots_iff, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hdvd⟩
        apply hsq
        refine ⟨(u : ZMod p), ?_⟩
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) ^ 2 - (lam : ℤ)) p).2 hdvd
        push_cast at h0
        have : ((u : ZMod p) ^ 2) = ((lam : ℤ) : ZMod p) := sub_eq_zero.1 (by simpa using h0)
        rw [← sq]; exact this.symm
      rw [hset]; simp
  suffices hlift : ∀ j : ℕ, (sqRoots (p ^ (j + 1)) lam).card = (sqRoots p lam).card by
    have h1 := hlift (k - 1)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]; exact hbase
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    let M : ℕ := p ^ (j + 1)
    have hM_pos : 0 < M := pow_pos hp.pos _
    have hMp : p ^ (j + 2) = p * M := by dsimp [M]; rw [pow_succ']
    have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega)
    rw [hMp]
    refine Finset.card_bij (fun u _ => u % M) ?_ ?_ ?_
    · intro u hu
      rcases mem_sqRoots_iff.1 hu with ⟨_, huc, hdvd⟩
      refine mem_sqRoots_iff.2 ⟨Nat.mod_lt _ hM_pos,
        (coprime_mod_left_iff_aux u M).2 (huc.coprime_dvd_right (dvd_mul_left M p)), ?_⟩
      have hMd : (M : ℤ) ∣ ((u : ℤ) ^ 2 - (lam : ℤ)) :=
        dvd_trans (by exact_mod_cast dvd_mul_left M p) hdvd
      have hmod : ((u % M : ℕ) : ℤ) ^ 2 ≡ (u : ℤ) ^ 2 [ZMOD (M : ℤ)] :=
        Int.ModEq.pow 2 (by rw [Int.ModEq, Int.natCast_emod, Int.emod_emod])
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, ← Int.sub_emod]; exact Int.emod_eq_zero_of_dvd hMd)
    · intro u₁ hu₁ u₂ hu₂ heq
      rcases mem_sqRoots_iff.1 hu₁ with ⟨h1lt, h1c, h1d⟩
      rcases mem_sqRoots_iff.1 hu₂ with ⟨h2lt, _, h2d⟩
      have hM_sub : (M : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (by
          rw [← Int.natCast_emod, ← Int.natCast_emod, heq]))
      rcases hM_sub with ⟨t, ht⟩
      have hsub_sq : ((p * M : ℕ) : ℤ) ∣ ((u₁ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) := by
        have := dvd_sub h1d h2d; convert this using 1; ring
      have hfact : (u₁ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2 = (M : ℤ) * (t * (2 * (u₁ : ℤ) - (M : ℤ) * t)) := by
        linear_combination ((u₁ : ℤ) + (u₂ : ℤ)) * ht - (M : ℤ) * t * ht
      rw [hfact] at hsub_sq
      have hp_dvd : (p : ℤ) ∣ t * (2 * (u₁ : ℤ) - (M : ℤ) * t) := by
        rcases hsub_sq with ⟨r, hr⟩
        refine ⟨r, mul_left_cancel₀ (by exact_mod_cast hM_pos.ne' : (M : ℤ) ≠ 0) ?_⟩
        push_cast at hr; linarith
      have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      have hp_not_u : ¬ (p : ℤ) ∣ (2 * (u₁ : ℤ) - (M : ℤ) * t) := by
        intro hd
        have hpM : (p : ℤ) ∣ (M : ℤ) * t := dvd_mul_of_dvd_left (by exact_mod_cast hp_dvd_M) t
        have hp2u : (p : ℤ) ∣ 2 * (u₁ : ℤ) := by have := dvd_add hd hpM; convert this using 1; ring
        rcases hp_primeZ.dvd_or_dvd hp2u with h2 | hu
        · have : p ∣ 2 := by exact_mod_cast h2
          rcases hp_odd with ⟨a, ha⟩; have := Nat.le_of_dvd (by norm_num) this; have := hp.two_le; omega
        · have hpu : p ∣ u₁ := by exact_mod_cast hu
          have hcop_p : Nat.Coprime u₁ p := h1c.coprime_dvd_right (dvd_mul_right p M)
          exact hp.not_dvd_one (by rw [← hcop_p.gcd_eq_one]; exact Nat.dvd_gcd hpu (dvd_refl p))
      have hp_t : (p : ℤ) ∣ t := (hp_primeZ.dvd_or_dvd hp_dvd).resolve_right hp_not_u
      rcases hp_t with ⟨s, hs⟩
      have hu_eq : (u₁ : ℤ) - (u₂ : ℤ) = ((p * M : ℕ) : ℤ) * s := by
        push_cast; linear_combination ht + (M : ℤ) * hs
      have hs0 : s = 0 := by
        have hlt1 : (u₁ : ℤ) < (p * M : ℕ) := by exact_mod_cast h1lt
        have hlt2 : (u₂ : ℤ) < (p * M : ℕ) := by exact_mod_cast h2lt
        nlinarith [show (0 : ℤ) ≤ u₁ from Nat.cast_nonneg _, show (0 : ℤ) ≤ u₂ from Nat.cast_nonneg _]
      rw [hs0, mul_zero] at hu_eq
      exact_mod_cast (sub_eq_zero.1 hu_eq)
    · intro u hu
      rcases mem_sqRoots_iff.1 hu with ⟨hult, huc, hdvd⟩
      rcases hdvd with ⟨q0, hq0⟩
      have : Fact p.Prime := ⟨hp⟩
      have h2u_ne : ((2 * u : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 2 * u := (ZMod.natCast_eq_zero_iff _ _).1 h0
        rcases hp.dvd_mul.1 hd with h2 | hu'
        · rcases hp_odd with ⟨a, ha⟩; have := Nat.le_of_dvd (by norm_num) h2; have := hp.two_le; omega
        · have hcop_p : Nat.Coprime u p := huc.coprime_dvd_right hp_dvd_M
          exact hp.not_dvd_one (by rw [← hcop_p.gcd_eq_one]; exact Nat.dvd_gcd hu' (dvd_refl p))
      let tZ : ZMod p := -(q0 : ZMod p) * ((2 * u : ℕ) : ZMod p)⁻¹
      let t : ℕ := tZ.val
      let v : ℕ := u + t * M
      have hv_lt : v < p * M := by
        have htlt : t < p := tZ.val_lt
        have hult' : u < M := hult
        calc u + t * M < M + t * M := Nat.add_lt_add_right hult' _
          _ = (t + 1) * M := by ring
          _ ≤ p * M := Nat.mul_le_mul_right M htlt
      have hv_mod : v % M = u := by
        dsimp [v]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hult]
      have hv_cop : Nat.Coprime v (p * M) := by
        have hvM : Nat.Coprime v M := (coprime_mod_left_iff_aux v M).1 (hv_mod ▸ huc)
        exact Nat.coprime_mul_iff_right.2 ⟨hvM.coprime_dvd_right hp_dvd_M, hvM⟩
      have hv_dvd : ((p * M : ℕ) : ℤ) ∣ ((v : ℤ) ^ 2 - (lam : ℤ)) := by
        have hp_cong : (p : ℤ) ∣ (q0 + 2 * (u : ℤ) * (t : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val]
          dsimp [tZ]
          have heq : (2 : ZMod p) * (u : ZMod p) = ((2 * u : ℕ) : ZMod p) := by push_cast; rfl
          rw [mul_comm (2 * (u : ZMod p)), mul_assoc, heq, inv_mul_cancel₀ h2u_ne, mul_one, add_neg_cancel]
        rcases hp_cong with ⟨r, hr⟩
        have hpM : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast hp_dvd_M
        rcases hpM with ⟨m0, hm0⟩
        refine ⟨r + (t : ℤ) ^ 2 * m0, ?_⟩
        dsimp [v]; push_cast
        linear_combination hq0 + (M : ℤ) * hr + (t : ℤ) ^ 2 * (M : ℤ) * hm0
      exact ⟨v, mem_sqRoots_iff.2 ⟨hv_lt, hv_cop, hv_dvd⟩, hv_mod⟩

/-- Exact Jacobi sum formula for `(sqRoots q_odd lam).card` for ANY odd `q_odd ≥ 1` coprime to `lam`. -/
lemma sqRoots_odd_card_eq_sum_jacobi {q_odd lam : ℕ} (hq : 1 ≤ q_odd) (hodd : Odd q_odd)
    (hcop : Nat.Coprime lam q_odd) :
    ((sqRoots q_odd lam).card : ℝ) =
      ∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (lam : ℤ) d : ℝ) := by
  suffices hZ : ((sqRoots q_odd lam).card : ℤ) =
      ∑ d ∈ q_odd.divisors.filter Squarefree, jacobiSym (lam : ℤ) d by
    exact_mod_cast hZ
  induction q_odd using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hset : sqRoots 1 lam = {0} := by
        ext u; simp only [mem_sqRoots_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, _, _⟩; omega
        · rintro rfl; simp
      rw [hset, Finset.card_singleton, Nat.divisors_one,
        Finset.filter_true_of_mem (by simp [Squarefree])]; simp
    · let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      let k := n.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      let pk := p ^ k
      let m := n / pk
      have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
      have hnm : n = pk * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p (by omega)
      have hpk_pos : 1 ≤ pk := pow_pos hp.pos _
      have hcop_pm : Nat.Coprime pk m := by
        have hp_not_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
        exact (hp.coprime_iff_not_dvd.2 hp_not_m).pow_left k
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨pk, by rw [mul_comm]; exact hnm⟩
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < pk * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hnm.symm
      have hcop_lam_p : Nat.Coprime lam p := hcop.coprime_dvd_right hp_dvd
      have hcop_lam_m : Nat.Coprime lam m := hcop.coprime_dvd_right ⟨pk, by rw [mul_comm]; exact hnm⟩
      rw [hnm, sqRoots_mul_card hpk_pos hm_pos hcop_pm, Nat.cast_mul,
        sqRoots_odd_prime_pow_card hp hp_odd hk hcop_lam_p, ih m hm_lt hm_pos hm_odd hcop_lam_m]
      have hdiv_eq : (pk * m).divisors.filter Squarefree =
          (m.divisors.filter Squarefree) ∪ ((m.divisors.filter Squarefree).image (fun d => p * d)) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hsqf⟩
          by_cases hpd : p ∣ d
          · right
            rcases hpd with ⟨d', rfl⟩
            refine ⟨d', ⟨⟨?_, by omega⟩, hsqf.squarefree_of_dvd (dvd_mul_left d' p)⟩, rfl⟩
            have hnotp : ¬ p ∣ d' := fun h => by
              have : p * p ∣ p * d' := mul_dvd_mul_left p h
              exact hp.not_isUnit (hsqf p this)
            have hcop_pk : Nat.Coprime pk d' := (hp.coprime_iff_not_dvd.2 hnotp).pow_left k
            exact hcop_pk.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left d' p) hdvd)
          · left
            have hcop_pk : Nat.Coprime pk d := (hp.coprime_iff_not_dvd.2 hpd).pow_left k
            exact ⟨⟨hcop_pk.symm.dvd_of_dvd_mul_left hdvd, by omega⟩, hsqf⟩
        · rintro (⟨⟨hdm, _⟩, hsqf⟩ | ⟨d', ⟨⟨hdm, _⟩, hsqf⟩, rfl⟩)
          · exact ⟨⟨dvd_mul_of_dvd_right hdm pk, by positivity⟩, hsqf⟩
          · refine ⟨⟨mul_dvd_mul (dvd_pow_self p (by omega)) hdm, by positivity⟩, ?_⟩
            have hcop_pd : Nat.Coprime p d' :=
              (hcop_pm.coprime_dvd_left (dvd_pow_self p (by omega))).coprime_dvd_right hdm
            exact (Nat.squarefree_mul hcop_pd).2 ⟨hp.squarefree, hsqf⟩
      have hdisj : Disjoint (m.divisors.filter Squarefree)
          ((m.divisors.filter Squarefree).image (fun d => p * d)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rcases Finset.mem_image.1 hd2 with ⟨d', _, rfl⟩
        have hdm := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd1).1).1
        have hp_not_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
        exact hp_not_m (dvd_trans (dvd_mul_right p d') hdm)
      rw [hdiv_eq, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hmul_j : ∑ d ∈ m.divisors.filter Squarefree, jacobiSym (lam : ℤ) (p * d) =
          jacobiSym (lam : ℤ) p * ∑ d ∈ m.divisors.filter Squarefree, jacobiSym (lam : ℤ) d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => jacobiSym.mul_right' (lam : ℤ) hp.ne_zero ?_
        have hdm := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
        exact ne_of_gt (Nat.pos_of_dvd_of_pos hdm (by omega))
      rw [hmul_j]; ring

/-- **Complete CRT/Jacobi decomposition of `(sqRoots (2 * q) lam₂).card`**:
for any `q ≥ 1` and odd `lam₂` coprime to `q`, writing `e = q.factorization 2` and `q_odd = q / 2^e`:
`((sqRoots (2 * q) lam₂).card : ℝ) = (∑ j : Fin 4, twoPartWeight e j * chi2 j lam₂) * ∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym lam₂ d : ℝ)`. -/
theorem sqRoots_two_mul_card_eq_sum_jacobi {q lam₂ : ℕ} (hq : 1 ≤ q)
    (hodd_lam : Odd lam₂) (hcop : Nat.Coprime lam₂ q) :
    let e := q.factorization 2
    let q_odd := q / 2 ^ e
    ((sqRoots (2 * q) lam₂).card : ℝ) =
      (∑ j : Fin 4, twoPartWeight e j * chi2 j lam₂) *
        ∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (lam₂ : ℤ) d : ℝ) := by
  dsimp only
  set e := q.factorization 2
  set q_odd := q / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
  have hq_eq : q = 2 ^ e * q_odd := (Nat.mul_div_cancel' h2e_dvd).symm
  have h2q_eq : 2 * q = 2 ^ (e + 1) * q_odd := by rw [hq_eq, pow_succ']; ring
  have hq_odd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hq_odd : Odd q_odd := by
    have hnd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rw [Nat.odd_iff]; omega
  have hcop2 : Nat.Coprime (2 ^ (e + 1)) q_odd :=
    (Nat.coprime_two_left.2 hq_odd).pow_left (e + 1)
  have hcop_lam : Nat.Coprime lam₂ q_odd :=
    hcop.coprime_dvd_right ⟨2 ^ e, by rw [mul_comm]; exact hq_eq⟩
  have h2pow_pos : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [h2q_eq, sqRoots_mul_card h2pow_pos hq_odd_pos hcop2, Nat.cast_mul,
    sqRoots_two_pow_card hodd_lam, sqRoots_odd_card_eq_sum_jacobi hq_odd_pos hq_odd hcop_lam]

end SqRootsJacobi

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
