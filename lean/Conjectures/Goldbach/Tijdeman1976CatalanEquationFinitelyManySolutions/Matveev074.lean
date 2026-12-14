import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev008
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev073
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Cor23 -/
section
open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in

theorem matveev_cor23 (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (B : ℝ) (hB : ∀ j, (|b j| : ℝ) ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(C1 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) ^ 2 *
        log (exp 1 * Module.finrank ℚ K) * log (exp 1 * B) * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have hD0 : (0 : ℝ) < D := by linarith
  set m := Fintype.card ι with hm
  set Ω := ∏ j, A j with hΩ
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hΩ0 : 0 < Ω := prod_pos fun j _ ↦ hA0 j
  have hΩm : (0.16 : ℝ) ^ m ≤ Ω := by
    have := pow_card_le_prod_real (univ : Finset ι) A (by norm_num) (fun j _ ↦ hA16 j)
    rwa [card_univ] at this
  have h6Ω : 1 ≤ 6.25 ^ m * Ω := by
    have : (6.25 : ℝ) ^ m * 0.16 ^ m = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = 6.25 ^ m * 0.16 ^ m := this.symm
      _ ≤ 6.25 ^ m * Ω := mul_le_mul_of_nonneg_left hΩm (by positivity)
  
  obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨j₁⟩
  have hB1 : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hj₁ : (1 : ℝ) ≤ |(b j₁ : ℝ)|).trans (hB j₁)
  have hB0 : (0 : ℝ) < B := by linarith
  set LD := log (exp 1 * D) with hLD
  set LB := log (exp 1 * B) with hLB
  have hLD1 : 1 ≤ LD := by
    rw [hLD, log_exp_one_mul hD0]; have := log_nonneg hD1; linarith
  have hLB1 : 1 ≤ LB := by
    rw [hLB, log_exp_one_mul hB0]; have := log_nonneg hB1; linarith
  have hχ := chi_eq_one_or_two σ
  have hC1 := C1_ge hm1 hχ
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hD2 : D ≤ D ^ 2 := by nlinarith
  
  have hR : 24300 * 30 ^ m * (D * Ω) ≤ C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by
    have h1 : D * Ω ≤ D ^ 2 * LD * LB * Ω := by
      have : D ≤ D ^ 2 * LD * LB := by
        have : 1 ≤ LD * LB := one_le_mul_of_one_le_of_one_le hLD1 hLB1
        nlinarith
      exact mul_le_mul_of_nonneg_right this hΩ0.le
    calc 24300 * 30 ^ m * (D * Ω) ≤ C1 m (chi σ) * (D ^ 2 * LD * LB * Ω) :=
          mul_le_mul hC1 h1 (by positivity) (C1_nonneg _ _)
      _ = _ := by ring
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · 
    have hm1' : m = 1 := by omega
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp hm1'
    have hsum : ∀ f : ι → ℂ, ∑ i, f i = f j := fun f ↦ by
      rw [Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hbj : b j ≠ 0 := by rwa [← hj j₁]
    have hΩj : Ω = A j := by
      rw [hΩ, Fintype.prod_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hlv := liouville_form σ α ℓ hℓ (fun _ ↦ 1) A (fun i ↦ (hA i).1)
      (by rw [hsum]; simpa using hℓ0 j)
    have hsumR : ∑ i, A i = A j := Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)
    simp only [Int.cast_one, abs_one, one_mul] at hlv
    rw [hsumR, hsum] at hlv
    rw [hsum]
    rw [← hD] at hlv
    have hge : log ‖ℓ j‖ ≤ log ‖(b j : ℂ) * ℓ j‖ := by
      rw [norm_mul, Complex.norm_intCast]
      refine log_le_log (norm_pos_iff.mpr (hℓ0 j)) ?_
      have : (1 : ℝ) ≤ |(b j : ℝ)| := by exact_mod_cast Int.one_le_abs hbj
      nlinarith [norm_nonneg (ℓ j)]
    have hfin : (D + 1) * log 2 + A j < 24300 * 30 ^ m * (D * Ω) := by
      rw [hΩj, hm1', pow_one]
      have := hA0 j
      have := hA16 j
      nlinarith
    linarith
  · 
    by_cases hsmall : B < 1.5 * D * LD
    · 
      have hlv := liouville_form σ α ℓ hℓ b A (fun i ↦ (hA i).1) hΛ
      rw [← hD] at hlv
      have hsumA := sum_le_prod A hA16
      rw [← hm, ← hΩ] at hsumA
      have hbA : ∑ j, |(b j : ℝ)| * A j ≤ B * (m * 6.25 ^ m * Ω) := by
        calc ∑ j, |(b j : ℝ)| * A j ≤ ∑ j, B * A j :=
              sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB j) (hA0 j).le
          _ = B * ∑ j, A j := by rw [mul_sum]
          _ ≤ B * (m * 6.25 ^ m * Ω) := mul_le_mul_of_nonneg_left hsumA hB0.le
      
      have hbern : (1.4 : ℝ) + 1.5 * m ≤ 1.4 * 4.8 ^ m := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3.8) m
        norm_num at this
        nlinarith
      have h30 : (6.25 : ℝ) ^ m * 4.8 ^ m = 30 ^ m := by rw [← mul_pow]; norm_num
      have hX : ((D + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j) ≤
          1.4 * 30 ^ m * (LD * (D * Ω)) := by
        have e1 : (D + 1) * log 2 ≤ 1.4 * D * (6.25 ^ m * Ω) := by nlinarith
        have e2 : B * (m * 6.25 ^ m * Ω) ≤ 1.5 * D * LD * m * (6.25 ^ m * Ω) := by
          have := mul_le_mul_of_nonneg_right hsmall.le
            (by positivity : (0 : ℝ) ≤ m * 6.25 ^ m * Ω)
          nlinarith
        have e3 : 1.4 * D * (6.25 ^ m * Ω) + 1.5 * D * LD * m * (6.25 ^ m * Ω) ≤
            LD * D * Ω * (6.25 ^ m * (1.4 + 1.5 * m)) := by
          have : 1.4 * D * (6.25 ^ m * Ω) ≤ 1.4 * LD * D * (6.25 ^ m * Ω) := by
            have : 0 ≤ 1.4 * D * (6.25 ^ m * Ω) := by positivity
            nlinarith
          nlinarith
        have e4 : LD * D * Ω * (6.25 ^ m * (1.4 + 1.5 * m)) ≤
            LD * D * Ω * (1.4 * 30 ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← h30]
          calc (6.25 : ℝ) ^ m * (1.4 + 1.5 * m) ≤ 6.25 ^ m * (1.4 * 4.8 ^ m) :=
                mul_le_mul_of_nonneg_left hbern (by positivity)
            _ = 1.4 * (6.25 ^ m * 4.8 ^ m) := by ring
        nlinarith
      have hY : 1.4 * 30 ^ m * (LD * (D * Ω)) < C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by
        have hLD0 : 0 < LD := by linarith
        have hpos : 0 < 30 ^ m * (LD * (D * Ω)) := by positivity
        have h1 : LD * (D * Ω) ≤ D ^ 2 * LD * LB * Ω := by
          have hDL : D ≤ D ^ 2 * LB := hD2.trans (le_mul_of_one_le_right (by positivity) hLB1)
          calc LD * (D * Ω) ≤ LD * (D ^ 2 * LB * Ω) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDL hΩ0.le) hLD0.le
            _ = D ^ 2 * LD * LB * Ω := by ring
        calc 1.4 * 30 ^ m * (LD * (D * Ω)) < 24300 * 30 ^ m * (LD * (D * Ω)) := by
              nlinarith
          _ ≤ C1 m (chi σ) * (D ^ 2 * LD * LB * Ω) :=
              mul_le_mul hC1 h1 (by positivity) (C1_nonneg _ _)
          _ = C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by ring
      linarith
    · 
      push Not at hsmall
      have : Nonempty ι := ⟨j₁⟩
      obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ A univ_nonempty
      have hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀ := fun j ↦
        mul_le_mul (hB j) (hj₀ j (mem_univ j)) (hA0 j).le hB0.le
      have h22 := matveev_thm22 σ α ℓ hℓ hℓ0 hreal b A hA j₀ B hB1 hBw hΛ
      rw [← hD, ← hm, ← hΩ] at h22
      have hW := W0_le hB1 hD1 hsmall
      rw [← hLB] at hW
      have hW0 := W0_nonneg hB1 hD1 (D := D)
      have hC0 := C0_le m hm1 hD1
      rw [← hLD] at hC0
      have hC00 := C0_nonneg m hm1 hD1
      have h217 := two_Cn_le_C1 hm2 hχ
      have hCn0 := Cn_nonneg m (chi σ)
      have hM0 : (0 : ℝ) ≤ max 1 ((m : ℝ) / 6) := le_trans zero_le_one (le_max_left _ _)
      have hT0 : 0 ≤ D ^ 2 * Ω := by positivity
      have hcmp : Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * Ω ≤
          C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by
        calc Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * Ω
            = (Cn m (chi σ) * max 1 ((m : ℝ) / 6)) * C0 m D * W0 B D * (D ^ 2 * Ω) := by ring
          _ ≤ (Cn m (chi σ) * max 1 ((m : ℝ) / 6)) * (C0 m 1 * LD) * (2 * LB) * (D ^ 2 * Ω) := by
              have hX0 : 0 ≤ Cn m (chi σ) * max 1 ((m : ℝ) / 6) := mul_nonneg hCn0 hM0
              have hside : 0 ≤ Cn m (chi σ) * max 1 ((m : ℝ) / 6) * (C0 m 1 * LD) :=
                mul_nonneg hX0 (mul_nonneg (by linarith [C0_one_ge m hm1]) (by linarith))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hC0 hX0) hW hW0 hside) hT0
          _ = (2 * Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m 1) * (D ^ 2 * LD * LB * Ω) := by
              ring
          _ ≤ C1 m (chi σ) * (D ^ 2 * LD * LB * Ω) :=
              mul_le_mul_of_nonneg_right h217 (by positivity)
          _ = _ := by ring
      linarith

end Matveev
end

/- Matveev.RealReduction -/
section
open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

lemma exists_im_eq {z : ℂ} (h : (Complex.exp z).im = 0) : ∃ k : ℤ, z.im = k * π := by
  rw [Complex.exp_im] at h
  have hs : Real.sin z.im = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k, hk.symm⟩

theorem reduce (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (b : ι → ℤ) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    0 < log ‖∑ j, (b j : ℂ) * ℓ j‖ ∨
      ∃ (s : Finset ι) (α' : ι → K) (ℓ' : ι → ℂ),
        (∀ j, Complex.exp (ℓ' j) = σ (α' j)) ∧ (∀ j ∈ s, ℓ' j ≠ 0) ∧
        (chi σ = 1 → ∀ j, (ℓ' j).im = 0) ∧ (∀ j, logHeight₁ (α' j) = logHeight₁ (α j)) ∧
        (∀ j, ‖ℓ' j‖ ≤ ‖ℓ j‖) ∧ ∑ j ∈ s, (b j : ℂ) * ℓ' j ≠ 0 ∧
        ‖∑ j ∈ s, (b j : ℂ) * ℓ' j‖ ≤ ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  have hdrop : ∀ f : ι → ℂ, ∑ j ∈ univ.filter (fun j ↦ f j ≠ 0), (b j : ℂ) * f j =
      ∑ j, (b j : ℂ) * f j := fun f ↦ by
    refine sum_filter_of_ne fun j _ h h0 ↦ h ?_
    rw [h0, mul_zero]
  rcases chi_eq_one_or_two σ with hχ | hχ
  · 
    have hσr : ∀ x, (σ x).im = 0 := by
      by_contra h
      rw [chi] at hχ
      simp [h] at hχ
    have hα0 : ∀ j, σ (α j) ≠ 0 := fun j ↦ by rw [← hℓ j]; exact Complex.exp_ne_zero _
    by_cases hre : (∑ j, (b j : ℂ) * ℓ j).re = 0
    · left
      have hk : ∀ j, ∃ k : ℤ, (ℓ j).im = k * π := fun j ↦
        exists_im_eq (by rw [hℓ j]; exact hσr _)
      choose k hk using hk
      have him : (∑ j, (b j : ℂ) * ℓ j).im = ((∑ j, b j * k j : ℤ) : ℝ) * π := by
        rw [Complex.im_sum]
        push_cast
        rw [sum_mul]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, hk j]
        ring
      have hne : (∑ j, b j * k j : ℤ) ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, zero_mul] at him
        exact hΛ (Complex.ext hre him)
      have h1 : (1 : ℝ) ≤ |((∑ j, b j * k j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hpi : π ≤ ‖∑ j, (b j : ℂ) * ℓ j‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        rw [him, abs_mul, abs_of_pos pi_pos]
        exact le_mul_of_one_le_left pi_pos.le h1
      exact log_pos (by have := pi_gt_three; linarith)
    · right
      let α' : ι → K := fun j ↦ if 0 < (σ (α j)).re then α j else -α j
      let ℓ' : ι → ℂ := fun j ↦ (((ℓ j).re : ℝ) : ℂ)
      have hsum : ∑ j, (b j : ℂ) * ℓ' j = (((∑ j, (b j : ℂ) * ℓ j).re : ℝ) : ℂ) := by
        rw [Complex.re_sum]
        push_cast
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
        push_cast
        rfl
      refine ⟨univ.filter fun j ↦ ℓ' j ≠ 0, α', ℓ', fun j ↦ ?_, fun j hj ↦ (mem_filter.mp hj).2,
        fun _ j ↦ Complex.ofReal_im _, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
      · 
        have hn : Real.exp (ℓ j).re = ‖σ (α j)‖ := by rw [← hℓ j, Complex.norm_exp]
        have hval : σ (α j) = (((σ (α j)).re : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simpa using hσr (α j))
        have hn' : ‖σ (α j)‖ = |(σ (α j)).re| := by
          conv_lhs => rw [hval]
          rw [Complex.norm_real, Real.norm_eq_abs]
        show Complex.exp (((ℓ j).re : ℝ) : ℂ) = σ (if 0 < (σ (α j)).re then α j else -α j)
        rw [← Complex.ofReal_exp, hn, hn']
        split_ifs with h
        · rw [abs_of_pos h, ← hval]
        · rw [abs_of_nonpos (not_lt.mp h), map_neg, Complex.ofReal_neg, ← hval]
      · show logHeight₁ (if 0 < (σ (α j)).re then α j else -α j) = _
        split_ifs
        · rfl
        · exact logHeight₁_neg _
      · show ‖(((ℓ j).re : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      · rw [hdrop, hsum]
        exact_mod_cast hre
      · rw [hdrop, hsum, Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
  · right
    exact ⟨univ.filter fun j ↦ ℓ j ≠ 0, α, ℓ, hℓ, fun j hj ↦ (mem_filter.mp hj).2,
      fun h ↦ absurd (hχ.symm.trans h) (by norm_num), fun _ ↦ rfl, fun _ ↦ le_rfl,
      by rwa [hdrop], by rw [hdrop]⟩

end Matveev
end
