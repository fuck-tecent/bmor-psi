import Mathlib
import Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyOffcenterSaving
import Conjectures.Goldbach.AlpogeWangLowFareyPlancherelShift
import Conjectures.Goldbach.AlpogeWangLowFareyRamanujanArcEnergy
import Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson
import Conjectures.Goldbach.AlpogeWangLowFareyWeightedArcError
import Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeSubtraction
import Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma.Part1

namespace AlpogeWangLowFareyCancel

open Finset MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 4: Circle orthogonality, symmetric weight, and `Dset` helpers -/

lemma integral_Icc_zero_one_e (m : ℤ) :
    ∫ α in Set.Icc (0 : ℝ) 1, e ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  have heq : (∫ α in Set.Icc (0 : ℝ) 1, e ((m : ℝ) * α)) = ∫ α in (0 : ℝ)..1, e ((m : ℝ) * α) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq]
  split_ifs with hm
  · subst hm
    simp [e]
  · have hc_ne : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have h1 : (2 * Real.pi * (m : ℝ) : ℝ) ≠ 0 := mul_ne_zero (by positivity) hm_ne
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1) Complex.I_ne_zero
    let F : ℝ → ℂ := fun α => e ((m : ℝ) * α) / (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (e ((m : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => (((2 * Real.pi * ((m : ℝ) * x) : ℝ) : ℂ) * Complex.I))
          (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) α := by
        have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * ((m : ℝ) * x)) (2 * Real.pi * (m : ℝ)) α := by
          have := ((hasDerivAt_id α).const_mul (m : ℝ)).const_mul (2 * Real.pi)
          simpa [mul_one] using this
        exact (hlin.ofReal_comp).mul_const Complex.I
      have h2 := h1.cexp.div_const (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
      have hval : Complex.exp (((2 * Real.pi * ((m : ℝ) * α) : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) /
          (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * ((m : ℝ) * α) : ℝ) : ℂ) * Complex.I) :=
        mul_div_cancel_right₀ _ hc_ne
      exact h2.congr_deriv hval
    have hcont : Continuous (fun α : ℝ => e ((m : ℝ) * α)) :=
      continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp only [F]
    rw [mul_one, mul_zero, e_int, show e 0 = 1 by simp [e], sub_self]

lemma W_ofReal_eq_sum (K : ℤ) (w : ℤ → ℝ) (hsym : ∀ f, w (-f) = w f) (α : ℝ) :
    (((∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α)).re : ℝ) : ℂ) =
      ∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α) := by
  let Z : ℂ := ∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α)
  have hconj : star Z = Z := by
    dsimp only [Z]
    rw [star_sum]
    refine Finset.sum_bij (fun f _ => -f) ?_ ?_ ?_ ?_
    · intro f hf; simp only [Finset.mem_Icc] at hf ⊢; omega
    · intro f₁ _ f₂ _ h; omega
    · intro f hf; refine ⟨-f, ?_, neg_neg f⟩; simp only [Finset.mem_Icc] at hf ⊢; omega
    · intro f _
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← e_neg,
        mul_comm]
      have : -((f : ℝ) * α) = (((-f : ℤ) : ℝ) * α) := by push_cast; ring
      rw [this, hsym f, mul_comm]
  have him : Z.im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; exact him.symm)

lemma W_le_mass (K : ℤ) (w : ℤ → ℝ) (hw : ∀ f, 0 ≤ w f) (α : ℝ) :
    (∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α)).re ≤
      ∑ f ∈ Finset.Icc (-K) K, w f := by
  calc
    (∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α)).re
        ≤ ‖∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α)‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    _ ≤ ∑ f ∈ Finset.Icc (-K) K, ‖(w f : ℂ) * e ((f : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ f ∈ Finset.Icc (-K) K, w f := by
        apply Finset.sum_congr rfl
        intro f _
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw f)]

lemma W_periodic (K : ℤ) (w : ℤ → ℝ) (α : ℝ) (m : ℤ) :
    (∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * (α + (m : ℝ)))).re =
      (∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α)).re := by
  have hsum : (∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * (α + (m : ℝ)))) =
      ∑ f ∈ Finset.Icc (-K) K, (w f : ℂ) * e ((f : ℝ) * α) := by
    apply Finset.sum_congr rfl
    intro f _
    have h1 : (f : ℝ) * (α + (m : ℝ)) = (f : ℝ) * α + ((f * m : ℤ) : ℝ) := by push_cast; ring
    rw [h1, e_add_int]
  rw [hsum]

lemma T_periodic (N : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (m : ℤ) :
    (∑ n ∈ N, c n * e ((n : ℝ) * (α + (m : ℝ)))) =
      ∑ n ∈ N, c n * e ((n : ℝ) * α) := by
  apply Finset.sum_congr rfl
  intro n _
  have h1 : (n : ℝ) * (α + (m : ℝ)) = (n : ℝ) * α + (((n : ℤ) * m : ℤ) : ℝ) := by push_cast; ring
  rw [h1, e_add_int]

lemma card_Dset_filter_dvd_le (D : ℝ) (_hD : 1 ≤ D) (q : ℕ) (hq : 0 < q) :
    (((Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))).filter (q ∣ ·)).card ≤
      ⌊2 * D⌋₊ / q := by
  have hsub : (((Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))).filter (q ∣ ·)) ⊆
      (Finset.Icc 1 ⌊2 * D⌋₊).filter (q ∣ ·) := by
    intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1.1, hd.2⟩
  have hcard_mult : ((Finset.Icc 1 ⌊2 * D⌋₊).filter (q ∣ ·)).card = ⌊2 * D⌋₊ / q := by
    have h1 : ((Finset.Icc 1 ⌊2 * D⌋₊).filter (q ∣ ·)).card = (Finset.Icc 1 (⌊2 * D⌋₊ / q)).card := by
      refine Finset.card_bij (fun n _ => n / q) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hq, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ h₁ n₂ h₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq]
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨q * j, ?_, Nat.mul_div_cancel_left j hq⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hq hj.1, (Nat.mul_le_mul_left q hj.2).trans (Nat.mul_div_le _ q)⟩,
          dvd_mul_right q j⟩
    rw [h1, Nat.card_Icc]
    exact Nat.add_sub_cancel _ 1
  exact (Finset.card_le_card hsub).trans_eq hcard_mult

lemma norm_zq_le {D B : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ B)
    (q : ℕ) (hq : 0 < q) :
    ‖∑ d ∈ ((Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))).filter (q ∣ ·),
        γ d / (d : ℂ)‖ ≤ 2 * B / (q : ℝ) := by
  let Dset := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
  have hDpos : 0 < D := by linarith
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hterm : ∀ d ∈ Dset.filter (q ∣ ·), ‖γ d / (d : ℂ)‖ ≤ B / D := by
    intro d hd
    have hd_mem : d ∈ Dset := (Finset.mem_filter.mp hd).1
    have hd_gt : D < (d : ℝ) := (Finset.mem_filter.mp hd_mem).2
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (hγ d hd_mem) (by linarith)).trans
      (div_le_div_of_nonneg_left hB hDpos hd_gt.le)
  have hcard : ((Dset.filter (q ∣ ·)).card : ℝ) ≤ 2 * D / (q : ℝ) := by
    have h1 := card_Dset_filter_dvd_le D hD q hq
    have h2 : ((⌊2 * D⌋₊ / q : ℕ) : ℝ) ≤ (⌊2 * D⌋₊ : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqr]
      exact_mod_cast Nat.div_mul_le_self ⌊2 * D⌋₊ q
    have h3 : (⌊2 * D⌋₊ : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
    exact (by exact_mod_cast h1 : ((Dset.filter (q ∣ ·)).card : ℝ) ≤ _).trans
      (h2.trans (div_le_div_of_nonneg_right h3 hqr.le))
  calc
    ‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖
        ≤ ∑ d ∈ Dset.filter (q ∣ ·), ‖γ d / (d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Dset.filter (q ∣ ·), (B / D) := Finset.sum_le_sum hterm
    _ = ((Dset.filter (q ∣ ·)).card : ℝ) * (B / D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * D / (q : ℝ)) * (B / D) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * B / (q : ℝ) := by field_simp

lemma zero_mode_large_gcd_Dset {D B : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B)
    (f K : ℕ) (hf : 0 < f) (hK : 0 < K) {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ B) :
    let Dset := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    ‖∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
        ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)‖ ≤
      12 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
  intro Dset
  let D₀ : ℕ := ⌊D⌋₊
  have hD₀ : 0 < D₀ := Nat.floor_pos.mpr hD
  have hD₀_le : (D₀ : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hD_lt : D < (D₀ : ℝ) + 1 := Nat.lt_floor_add_one D
  have h2D_le : ⌊2 * D⌋₊ ≤ 2 * D₀ + 1 := by
    apply Nat.le_of_lt_succ
    exact (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
  let D1 := Dset.filter (· ≤ 2 * D₀)
  let D2 := Dset.filter (2 * D₀ < ·)
  have hD_sub1 : D1 ⊆ Finset.Ioc D₀ (2 * D₀) := by
    intro d hd
    simp only [D1, Dset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hd ⊢
    refine ⟨?_, hd.2⟩
    by_contra hle; push Not at hle
    have : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hle
    linarith [hd.1.2]
  have hD_sub2 : D2 ⊆ {2 * D₀ + 1} := by
    intro d hd
    simp only [D2, Dset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hd ⊢
    omega
  have hD_union : Dset = D1 ∪ D2 := by
    ext d; simp only [D1, D2, Finset.mem_union, Finset.mem_filter]; constructor
    · intro h; by_cases hle : d ≤ 2 * D₀
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hD_disj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  let term : ℕ → ℕ → ℂ := fun d₁ d₂ =>
    ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)
  -- Bound the `D1 × D1` block via `AlpogeWangLowFareyZeroModeLargeGcd`
  let γ1 : ℕ → ℂ := fun d => if d ∈ D1 then γ d else 0
  have hγ1 : ∀ d ∈ Finset.Ioc D₀ (2 * D₀), ‖γ1 d‖ ≤ B := by
    intro d _
    dsimp only [γ1]
    split_ifs with h
    · exact hγ d (Finset.mem_filter.mp h).1
    · rw [norm_zero]; exact hB
  have hblock11 :
      ‖∑ d₁ ∈ D1, ∑ d₂ ∈ D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂‖ ≤
        4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
    have heq :
        (∑ d₁ ∈ D1, ∑ d₂ ∈ D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) =
        ∑ d₁ ∈ Finset.Ioc D₀ (2 * D₀),
          ∑ d₂ ∈ (Finset.Ioc D₀ (2 * D₀)).filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ1 d₁ * star (γ1 d₂) := by
      symm
      rw [← Finset.sum_subset hD_sub1]
      · apply Finset.sum_congr rfl
        intro d₁ hd₁
        have hsub2 : D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f) ⊆
            (Finset.Ioc D₀ (2 * D₀)).filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f) :=
          Finset.filter_subset_filter _ hD_sub1
        rw [← Finset.sum_subset hsub2]
        · apply Finset.sum_congr rfl
          intro d₂ hd₂
          have hd₂1 : d₂ ∈ D1 := (Finset.mem_filter.mp hd₂).1
          simp [term, γ1, hd₁, hd₂1]
        · intro d₂ hd₂ hnot
          have hnot1 : d₂ ∉ D1 := fun h => hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hd₂).2⟩)
          simp [γ1, hnot1]
      · intro d₁ _ hnot
        apply Finset.sum_eq_zero
        intro d₂ _
        simp [γ1, hnot]
    rw [heq]
    exact Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd D₀ f K B γ1 hD₀ hf hK hB hγ1
  -- Bound any single fixed row `d₁ ∈ Dset` (used for `D2 × Dset` and `D1 × D2`)
  have hsingle_row : ∀ d₁ ∈ Dset,
      ‖∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂‖ ≤
        4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
    intro d₁ hd₁
    by_cases hKbig : 2 * D₀ + 1 ≤ K
    · have hemp : Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f) = ∅ := by
        ext d₂
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hlt, _⟩
        have hd1_le : d₁ ≤ 2 * D₀ + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2.trans h2D_le
        have hgcd_le : Nat.gcd d₁ d₂ ≤ d₁ := Nat.gcd_le_left d₂ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
        omega
      rw [hemp, Finset.sum_empty, norm_zero]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg K)
    · have hK_le : (K : ℝ) ≤ 2 * D := by
        have h1 : K ≤ 2 * D₀ := by omega
        have h2 : (K : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast h1
        linarith
      have hDpos : 0 < D := by linarith
      have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hterm_le : ∀ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
          ‖term d₁ d₂‖ ≤
            ∑ r ∈ f.divisors, if r ∣ d₂ then (r : ℝ) * B ^ 2 / D ^ 2 else 0 := by
        intro d₂ hd₂
        have hd₂m : d₂ ∈ Dset := (Finset.mem_filter.mp hd₂).1
        have hgcd_f : Nat.gcd d₁ d₂ ∈ f.divisors :=
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd₂).2.2, hf.ne'⟩
        have hd1_gt : D < (d₁ : ℝ) := (Finset.mem_filter.mp hd₁).2
        have hd2_gt : D < (d₂ : ℝ) := (Finset.mem_filter.mp hd₂m).2
        have hn : ‖term d₁ d₂‖ ≤ (Nat.gcd d₁ d₂ : ℝ) * B ^ 2 / D ^ 2 := by
          dsimp only [term]
          rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
            Complex.norm_natCast, norm_star]
          have h1 : ‖γ d₁‖ * ‖γ d₂‖ ≤ B ^ 2 := by
            rw [sq]; exact mul_le_mul (hγ d₁ hd₁) (hγ d₂ hd₂m) (norm_nonneg _) hB
          have h2 : D ^ 2 ≤ (d₁ : ℝ) * (d₂ : ℝ) := by
            rw [sq]; exact mul_le_mul hd1_gt.le hd2_gt.le hDpos.le (by linarith)
          have h3 : (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) ≤ (Nat.gcd d₁ d₂ : ℝ) / D ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hDpos) h2
          calc
            (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) * ‖γ d₁‖ * ‖γ d₂‖
                = (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) * (‖γ d₁‖ * ‖γ d₂‖) := by ring
            _ ≤ (Nat.gcd d₁ d₂ : ℝ) / D ^ 2 * B ^ 2 :=
                mul_le_mul h3 h1 (by positivity) (by positivity)
            _ = (Nat.gcd d₁ d₂ : ℝ) * B ^ 2 / D ^ 2 := by ring
        have hsing := Finset.single_le_sum
          (f := fun r => if r ∣ d₂ then (r : ℝ) * B ^ 2 / D ^ 2 else 0)
          (fun r _ => by split_ifs <;> positivity) hgcd_f
        simp only [Nat.gcd_dvd_right, ↓reduceIte] at hsing
        exact hn.trans hsing
      calc
        ‖∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂‖
            ≤ ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), ‖term d₁ d₂‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
              ∑ r ∈ f.divisors, if r ∣ d₂ then (r : ℝ) * B ^ 2 / D ^ 2 else 0 :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ d₂ ∈ Dset, ∑ r ∈ f.divisors, if r ∣ d₂ then (r : ℝ) * B ^ 2 / D ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        _ = ∑ r ∈ f.divisors, ∑ d₂ ∈ Dset.filter (r ∣ ·), (r : ℝ) * B ^ 2 / D ^ 2 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _
            exact (Finset.sum_filter (s := Dset) (p := (r ∣ ·))
              (f := fun _ => (r : ℝ) * B ^ 2 / D ^ 2)).symm
        _ ≤ ∑ _r ∈ f.divisors, (2 * B ^ 2 / D) := by
            apply Finset.sum_le_sum
            intro r hr
            have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
            have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
            have hcard : ((Dset.filter (r ∣ ·)).card : ℝ) ≤ 2 * D / (r : ℝ) := by
              have h1 := card_Dset_filter_dvd_le D hD r hr_pos
              have h2 : ((⌊2 * D⌋₊ / r : ℕ) : ℝ) ≤ (⌊2 * D⌋₊ : ℝ) / (r : ℝ) := by
                rw [le_div_iff₀ hrr]; exact_mod_cast Nat.div_mul_le_self ⌊2 * D⌋₊ r
              exact (by exact_mod_cast h1 : ((Dset.filter (r ∣ ·)).card : ℝ) ≤ _).trans
                (h2.trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hrr.le))
            calc
              ∑ _d₂ ∈ Dset.filter (r ∣ ·), (r : ℝ) * B ^ 2 / D ^ 2
                  = ((Dset.filter (r ∣ ·)).card : ℝ) * ((r : ℝ) * B ^ 2 / D ^ 2) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * D / (r : ℝ)) * ((r : ℝ) * B ^ 2 / D ^ 2) :=
                    mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 2 * B ^ 2 / D := by field_simp
        _ = 2 * B ^ 2 * (f.divisors.card : ℝ) / D := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
            rw [div_le_div_iff₀ hDpos hKr]
            have hnn : 0 ≤ B ^ 2 * (f.divisors.card : ℝ) :=
              mul_nonneg (sq_nonneg B) (Nat.cast_nonneg _)
            nlinarith
  -- Split `Dset × Dset = (D1 × D1) ∪ (D1 × D2) ∪ (D2 × Dset)`
  have hsplit :
      (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) =
      (∑ d₁ ∈ D1, ∑ d₂ ∈ D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) +
      (∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) +
      (∑ d₁ ∈ D2, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) := by
    have hout :
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) =
        (∑ d₁ ∈ D1, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) +
        (∑ d₁ ∈ D2, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) := by
      have h1 := Finset.sum_union hD_disj
        (f := fun d₁ => ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂)
      rwa [← hD_union] at h1
    have h1 : ∀ d₁ ∈ D1,
        (∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) =
        (∑ d₂ ∈ D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) +
        (∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) := by
      intro d₁ _
      rw [hD_union, Finset.filter_union,
        Finset.sum_union (hD_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hout, Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hblock2 :
      ‖∑ d₁ ∈ D2, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂‖ ≤
        4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
    have hcard2 : D2.card ≤ 1 := (Finset.card_le_card hD_sub2).trans_eq (Finset.card_singleton _)
    calc
      _ ≤ ∑ d₁ ∈ D2, ‖∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _d₁ ∈ D2, (4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ)) :=
          Finset.sum_le_sum fun d₁ hd₁ => hsingle_row d₁ (Finset.mem_filter.mp hd₁).1
      _ = (D2.card : ℝ) * (4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2)
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) (Nat.cast_nonneg _))
              (Nat.cast_nonneg K))
      _ = 4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := one_mul _
  have hblock12 :
      ‖∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂‖ ≤
        4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
    -- Swap `d₁` and `d₂` and conjugate (using `gcd d₁ d₂ = gcd d₂ d₁`)
    have hswap_eq :
        (∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) =
        star (∑ d₂ ∈ D2, ∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f), term d₂ d₁) := by
      rw [star_sum]
      have h1 : (∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) =
          ∑ d₂ ∈ D2, ∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f), term d₁ d₂ := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d₂ _
        apply Finset.sum_congr rfl
        intro d₁ _
        rw [Nat.gcd_comm]
      rw [h1]
      apply Finset.sum_congr rfl
      intro d₂ _
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro d₁ _
      dsimp only [term]
      rw [star_mul', star_mul', star_div₀, star_mul', star_star]
      simp only [Complex.star_def, Complex.conj_natCast]
      rw [Nat.gcd_comm d₂ d₁]
      ring
    rw [hswap_eq, norm_star]
    have hcard2 : D2.card ≤ 1 := (Finset.card_le_card hD_sub2).trans_eq (Finset.card_singleton _)
    have hrow_sub : ∀ d₂ ∈ D2,
        ‖∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f), term d₂ d₁‖ ≤
          4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
      intro d₂ hd₂
      -- Notice the proof of `hsingle_row` actually bounds `∑ d₁ ∈ Dset.filter ..., ‖term d₂ d₁‖`
      -- and we can reuse the exact same bound for the subset `D1 ⊆ Dset`
      by_cases hKbig : 2 * D₀ + 1 ≤ K
      · have hemp : D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f) = ∅ := by
          ext d₁; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, hlt, _⟩
          have hd2m := (Finset.mem_filter.mp hd₂).1
          have hd2_le : d₂ ≤ 2 * D₀ + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2m).1).2.trans h2D_le
          have hgcd_le : Nat.gcd d₂ d₁ ≤ d₂ := Nat.gcd_le_left d₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2m).1).1
          omega
        rw [hemp, Finset.sum_empty, norm_zero]
        exact div_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg K)
      · have hK_le : (K : ℝ) ≤ 2 * D := by
          have h1 : K ≤ 2 * D₀ := by omega
          have h2 : (K : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast h1
          linarith
        have hDpos : 0 < D := by linarith
        have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        have hd2m : d₂ ∈ Dset := (Finset.mem_filter.mp hd₂).1
        have hterm_le : ∀ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f),
            ‖term d₂ d₁‖ ≤
              ∑ r ∈ f.divisors, if r ∣ d₁ then (r : ℝ) * B ^ 2 / D ^ 2 else 0 := by
          intro d₁ hd₁
          have hd₁m : d₁ ∈ Dset := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).1
          have hgcd_f : Nat.gcd d₂ d₁ ∈ f.divisors :=
            Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd₁).2.2, hf.ne'⟩
          have hd2_gt : D < (d₂ : ℝ) := (Finset.mem_filter.mp hd2m).2
          have hd1_gt : D < (d₁ : ℝ) := (Finset.mem_filter.mp hd₁m).2
          have hn : ‖term d₂ d₁‖ ≤ (Nat.gcd d₂ d₁ : ℝ) * B ^ 2 / D ^ 2 := by
            dsimp only [term]
            rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
              Complex.norm_natCast, norm_star]
            have h1 : ‖γ d₂‖ * ‖γ d₁‖ ≤ B ^ 2 := by
              rw [sq]; exact mul_le_mul (hγ d₂ hd2m) (hγ d₁ hd₁m) (norm_nonneg _) hB
            have h2 : D ^ 2 ≤ (d₂ : ℝ) * (d₁ : ℝ) := by
              rw [sq]; exact mul_le_mul hd2_gt.le hd1_gt.le hDpos.le (by linarith)
            have h3 : (Nat.gcd d₂ d₁ : ℝ) / ((d₂ : ℝ) * (d₁ : ℝ)) ≤ (Nat.gcd d₂ d₁ : ℝ) / D ^ 2 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hDpos) h2
            calc
              (Nat.gcd d₂ d₁ : ℝ) / ((d₂ : ℝ) * (d₁ : ℝ)) * ‖γ d₂‖ * ‖γ d₁‖
                  = (Nat.gcd d₂ d₁ : ℝ) / ((d₂ : ℝ) * (d₁ : ℝ)) * (‖γ d₂‖ * ‖γ d₁‖) := by ring
              _ ≤ (Nat.gcd d₂ d₁ : ℝ) / D ^ 2 * B ^ 2 :=
                  mul_le_mul h3 h1 (by positivity) (by positivity)
              _ = (Nat.gcd d₂ d₁ : ℝ) * B ^ 2 / D ^ 2 := by ring
          have hsing := Finset.single_le_sum
            (f := fun r => if r ∣ d₁ then (r : ℝ) * B ^ 2 / D ^ 2 else 0)
            (fun r _ => by split_ifs <;> positivity) hgcd_f
          simp only [Nat.gcd_dvd_right, ↓reduceIte] at hsing
          exact hn.trans hsing
        have hsub1 : D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f) ⊆ Dset :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        calc
          ‖∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f), term d₂ d₁‖
              ≤ ∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f), ‖term d₂ d₁‖ :=
              norm_sum_le _ _
          _ ≤ ∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f),
                ∑ r ∈ f.divisors, if r ∣ d₁ then (r : ℝ) * B ^ 2 / D ^ 2 else 0 :=
              Finset.sum_le_sum hterm_le
          _ ≤ ∑ d₁ ∈ Dset, ∑ r ∈ f.divisors, if r ∣ d₁ then (r : ℝ) * B ^ 2 / D ^ 2 else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          _ = ∑ r ∈ f.divisors, ∑ d₁ ∈ Dset.filter (r ∣ ·), (r : ℝ) * B ^ 2 / D ^ 2 := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
              exact (Finset.sum_filter (s := Dset) (p := (r ∣ ·))
                (f := fun _ => (r : ℝ) * B ^ 2 / D ^ 2)).symm
          _ ≤ ∑ _r ∈ f.divisors, (2 * B ^ 2 / D) := by
              apply Finset.sum_le_sum; intro r hr
              have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
              have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
              have hcard : ((Dset.filter (r ∣ ·)).card : ℝ) ≤ 2 * D / (r : ℝ) := by
                have h1 := card_Dset_filter_dvd_le D hD r hr_pos
                have h2 : ((⌊2 * D⌋₊ / r : ℕ) : ℝ) ≤ (⌊2 * D⌋₊ : ℝ) / (r : ℝ) := by
                  rw [le_div_iff₀ hrr]; exact_mod_cast Nat.div_mul_le_self ⌊2 * D⌋₊ r
                exact (by exact_mod_cast h1 : ((Dset.filter (r ∣ ·)).card : ℝ) ≤ _).trans
                  (h2.trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hrr.le))
              calc
                ∑ _d₁ ∈ Dset.filter (r ∣ ·), (r : ℝ) * B ^ 2 / D ^ 2
                    = ((Dset.filter (r ∣ ·)).card : ℝ) * ((r : ℝ) * B ^ 2 / D ^ 2) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * D / (r : ℝ)) * ((r : ℝ) * B ^ 2 / D ^ 2) :=
                      mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = 2 * B ^ 2 / D := by field_simp
          _ = 2 * B ^ 2 * (f.divisors.card : ℝ) / D := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by
              rw [div_le_div_iff₀ hDpos hKr]
              have hnn : 0 ≤ B ^ 2 * (f.divisors.card : ℝ) :=
              mul_nonneg (sq_nonneg B) (Nat.cast_nonneg _)
              nlinarith
    calc
      _ ≤ ∑ d₂ ∈ D2, ‖∑ d₁ ∈ D1.filter (fun d => K < Nat.gcd d₂ d ∧ Nat.gcd d₂ d ∣ f), term d₂ d₁‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _d₂ ∈ D2, (4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ)) :=
          Finset.sum_le_sum hrow_sub
      _ = (D2.card : ℝ) * (4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2)
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) (Nat.cast_nonneg _))
              (Nat.cast_nonneg K))
      _ = 4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := one_mul _
  rw [hsplit]
  have htri1 := norm_add_le
    ((∑ d₁ ∈ D1, ∑ d₂ ∈ D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂) +
      (∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂))
    (∑ d₁ ∈ D2, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂)
  have htri2 := norm_add_le
    (∑ d₁ ∈ D1, ∑ d₂ ∈ D1.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂)
    (∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f), term d₁ d₂)
  have h12 : 4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) +
      4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) +
      4 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) =
      12 * B ^ 2 * (f.divisors.card : ℝ) / (K : ℝ) := by ring
  linarith only [htri1, htri2, hblock11, hblock12, hblock2, h12]

lemma zero_freq_q_sum_Dset {D B : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (Q : ℕ) {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ B) :
    let Dset := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
      ‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 ≤
      8 * B ^ 2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) + 2 * B ^ 2 := by
  intro Dset
  let D₀ : ℕ := ⌊D⌋₊
  have hD₀ : 0 < D₀ := Nat.floor_pos.mpr hD
  have hD₀_le : (D₀ : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hD_lt : D < (D₀ : ℝ) + 1 := Nat.lt_floor_add_one D
  have h2D_le : ⌊2 * D⌋₊ ≤ 2 * D₀ + 1 := by
    apply Nat.le_of_lt_succ
    exact (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
  let D1 := Dset.filter (· ≤ 2 * D₀)
  let D2 := Dset.filter (2 * D₀ < ·)
  have hD_sub1 : D1 ⊆ Finset.Ioc D₀ (2 * D₀) := by
    intro d hd
    simp only [D1, Dset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hd ⊢
    refine ⟨?_, hd.2⟩
    by_contra hle; push Not at hle
    have : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hle
    linarith [hd.1.2]
  have hD_sub2 : D2 ⊆ {2 * D₀ + 1} := by
    intro d hd
    simp only [D2, Dset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hd ⊢
    omega
  have hD_union : Dset = D1 ∪ D2 := by
    ext d; simp only [D1, D2, Finset.mem_union, Finset.mem_filter]; constructor
    · intro h; by_cases hle : d ≤ 2 * D₀
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hD_disj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  let γ1 : ℕ → ℂ := fun d => if d ∈ D1 then γ d else 0
  have hγ1 : ∀ d ∈ Finset.Ioc D₀ (2 * D₀), ‖γ1 d‖ ≤ B := by
    intro d _; dsimp only [γ1]; split_ifs with h
    · exact hγ d (Finset.mem_filter.mp h).1
    · rw [norm_zero]; exact hB
  have hpart1 :
      ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
        ‖∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 ≤
        4 * B ^ 2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) := by
    have heq : (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
          ‖∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2) =
        1 * ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
          ‖∑ d ∈ (Finset.Ioc D₀ (2 * D₀)).filter (q ∣ ·), γ1 d / (d : ℂ)‖ ^ 2 := by
      rw [one_mul]
      apply Finset.sum_congr rfl
      intro q _
      congr 3
      symm
      rw [← Finset.sum_subset (Finset.filter_subset_filter _ hD_sub1)]
      · apply Finset.sum_congr rfl; intro d hd; simp [γ1, (Finset.mem_filter.mp hd).1]
      · intro d hd hnot
        have hnot1 : d ∉ D1 := fun h => hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hd).2⟩)
        simp [γ1, hnot1]
    rw [heq]
    have hdiag := (Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal 1 D₀ Q 1 B 1
      (fun _ _ => 0) γ1 hD₀ hB zero_le_one
      (fun n hn => by
        have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
        subst hn1; norm_num)
      (fun _ _ => by simp [hB]) hγ1).2
    simpa [mul_one] using hdiag
  have hpart2 :
      ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
        ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 ≤ B ^ 2 := by
    let m : ℕ := 2 * D₀ + 1
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hterm : ∀ q ∈ Finset.Icc 1 Q,
        (q.totient : ℝ) * ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 ≤
          if q ∣ m then (q.totient : ℝ) * (B ^ 2 / (m : ℝ) ^ 2) else 0 := by
      intro q _
      split_ifs with hqm
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hsub : D2.filter (q ∣ ·) ⊆ {m} := (Finset.filter_subset _ _).trans hD_sub2
        by_cases hmem : m ∈ D2.filter (q ∣ ·)
        · have heq : D2.filter (q ∣ ·) = {m} :=
            Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
          rw [heq, Finset.sum_singleton, norm_div, Complex.norm_natCast, div_pow]
          have hmD : m ∈ Dset := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hγ m hmD) 2) (sq_nonneg _)
        · have hemp : D2.filter (q ∣ ·) = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx; have hx' := Finset.mem_singleton.mp (hsub hx); exact hmem (hx' ▸ hx)
          rw [hemp, Finset.sum_empty, norm_zero, sq, mul_zero]; positivity
      · have hemp : D2.filter (q ∣ ·) = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hxm : x = m := Finset.mem_singleton.mp (hD_sub2 (Finset.mem_filter.mp hx).1)
          exact hqm (hxm ▸ (Finset.mem_filter.mp hx).2)
        rw [hemp, Finset.sum_empty, norm_zero]; simp
    have hsub_div : (Finset.Icc 1 Q).filter (· ∣ m) ⊆ m.divisors := by
      intro q hq
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hm_pos.ne'⟩
    calc
      ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 Q,
              if q ∣ m then (q.totient : ℝ) * (B ^ 2 / (m : ℝ) ^ 2) else 0 :=
          Finset.sum_le_sum hterm
      _ = (∑ q ∈ (Finset.Icc 1 Q).filter (· ∣ m), (q.totient : ℝ)) * (B ^ 2 / (m : ℝ) ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_mul]
      _ ≤ (∑ q ∈ m.divisors, (q.totient : ℝ)) * (B ^ 2 / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_div (fun _ _ _ => Nat.cast_nonneg _))
            (by positivity)
      _ = (m : ℝ) * (B ^ 2 / (m : ℝ) ^ 2) := by
          have htot : (∑ q ∈ m.divisors, (q.totient : ℝ)) = (m : ℝ) := by
            exact_mod_cast Nat.sum_totient m
          rw [htot]
      _ = B ^ 2 / (m : ℝ) := by
          have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
          field_simp
      _ ≤ B ^ 2 := div_le_self (sq_nonneg B) (by exact_mod_cast hm_pos : (1 : ℝ) ≤ (m : ℝ))
  have hcomb : ∀ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ) * ‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 ≤
        2 * ((q.totient : ℝ) * ‖∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2) +
        2 * ((q.totient : ℝ) * ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2) := by
    intro q _
    have hsplit_q :
        (∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)) =
        (∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)) +
        (∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)) := by
      rw [hD_union, Finset.filter_union,
        Finset.sum_union (hD_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hsplit_q]
    set u := ‖∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)‖
    set v := ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖
    have htri : ‖(∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)) +
        (∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ))‖ ≤ u + v := norm_add_le _ _
    have hsq : ‖(∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)) +
        (∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ))‖ ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (u - v)]
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg q.totient)
    linarith
  calc
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * ‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            (2 * ((q.totient : ℝ) * ‖∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2) +
             2 * ((q.totient : ℝ) * ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2)) :=
        Finset.sum_le_sum hcomb
    _ = 2 * (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * ‖∑ d ∈ D1.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2) +
        2 * (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * ‖∑ d ∈ D2.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (4 * B ^ 2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ))) + 2 * B ^ 2 := by linarith
    _ = 8 * B ^ 2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) + 2 * B ^ 2 := by ring

/-! ### Section 5: Dispersion identity, Ramanujan expansion, large-gcd bound, and major arcs -/

lemma norm_sq_ofReal_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma dispersion_identity {X lo hi : ℝ} (hX : 0 < X) (hlo : 0 < lo)
    {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    (D : ℝ) (γ : ℕ → ℂ) (w : ℤ → ℝ) (hsym : ∀ f, w (-f) = w f) :
    let N := Finset.Icc 1 ⌊hi * X⌋₊
    let S := Finset.Icc (-Int.floor X) (Int.floor X)
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    let W := fun α : ℝ => (∑ f ∈ S, (w f : ℂ) * e ((f : ℝ) * α)).re
    let T := fun α : ℝ => ∑ n ∈ N,
      (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ) * e ((n : ℝ) * α)
    (∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2) =
      w 0 * (∑ n ∈ N, ‖(∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ)‖ ^ 2) +
      (∑ f ∈ S.erase 0, (w f : ℂ) *
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)).re := by
  intro N S Dset W T
  let c : ℕ → ℂ := fun n => (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ)
  have hT_eq : ∀ α : ℝ, T α = ∑ n ∈ N, c n * e ((n : ℝ) * α) := fun _ => rfl
  -- Complexify the integrand using `W_ofReal_eq_sum` and `‖T α‖^2 = T α * star (T α)`
  have hint_eq : ∀ α : ℝ,
      ((W α * ‖T α‖ ^ 2 : ℝ) : ℂ) =
      ∑ f ∈ S, ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        ((w f : ℂ) * c n₁ * star (c n₂)) * e (((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [Complex.ofReal_mul, W_ofReal_eq_sum (Int.floor X) w hsym α, norm_sq_ofReal_eq_mul_star (T α)]
    change (∑ f ∈ S, (w f : ℂ) * e ((f : ℝ) * α)) * (T α * star (T α)) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro f _
    rw [hT_eq, star_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₂ _
    rw [star_mul', ← e_neg]
    have hexp : ((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α =
        (f : ℝ) * α + ((n₁ : ℝ) * α + -((n₂ : ℝ) * α)) := by push_cast; ring
    rw [hexp, e_add, e_add]
    ring
  have hcont_e : ∀ m : ℤ, Continuous (fun α : ℝ => e ((m : ℝ) * α)) := fun m =>
    continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id))
  -- Integrate over `Icc 0 1` in `ℂ`
  have hc_int :
      (((∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2 : ℝ)) : ℂ) =
      ∑ f ∈ S, (w f : ℂ) * ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        if (n₂ : ℤ) = (n₁ : ℤ) + f then c n₁ * star (c n₂) else 0 := by
    have hofReal : (((∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2 : ℝ)) : ℂ) =
        ∫ α in Set.Icc (0 : ℝ) 1, ((W α * ‖T α‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (f := fun α => W α * ‖T α‖ ^ 2) (μ := volume.restrict (Set.Icc (0 : ℝ) 1))).symm
    rw [hofReal]
    have h1 : (∫ α in Set.Icc (0 : ℝ) 1, ((W α * ‖T α‖ ^ 2 : ℝ) : ℂ)) =
        ∫ α in Set.Icc (0 : ℝ) 1, ∑ f ∈ S, ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          ((w f : ℂ) * c n₁ * star (c n₂)) * e (((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) :=
      integral_congr_ae (Filter.Eventually.of_forall hint_eq)
    rw [h1]
    have hint_term : ∀ f n₁ n₂,
        Integrable (fun α : ℝ =>
          ((w f : ℂ) * c n₁ * star (c n₂)) * e (((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun f n₁ n₂ =>
      (continuous_const.mul (hcont_e _)).continuousOn.integrableOn_Icc
    rw [integral_finsetSum S (fun f _ => integrable_finset_sum' N
      (fun n₁ α => ∑ n₂ ∈ N, ((w f : ℂ) * c n₁ * star (c n₂)) * e (((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α))
      (fun n₁ _ => integrable_finset_sum' N
        (fun n₂ α => ((w f : ℂ) * c n₁ * star (c n₂)) * e (((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α))
        (fun n₂ _ => hint_term f n₁ n₂)))]
    apply Finset.sum_congr rfl; intro f _
    rw [integral_finsetSum N (fun n₁ _ => integrable_finset_sum' N
      (fun n₂ α => ((w f : ℂ) * c n₁ * star (c n₂)) * e (((f + (n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α))
      (fun n₂ _ => hint_term f n₁ n₂)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [integral_finsetSum N (fun n₂ _ => hint_term f n₁ n₂), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₂ _
    rw [integral_const_mul, integral_Icc_zero_one_e]
    have hiff : f + (n₁ : ℤ) - (n₂ : ℤ) = 0 ↔ (n₂ : ℤ) = (n₁ : ℤ) + f := by omega
    by_cases h : (n₂ : ℤ) = (n₁ : ℤ) + f
    · have h0 : f + (n₁ : ℤ) - (n₂ : ℤ) = 0 := hiff.mpr h
      simp only [h0, ↓reduceIte, mul_one]
      simp only [h, ↓reduceIte, mul_assoc]
    · have h0 : f + (n₁ : ℤ) - (n₂ : ℤ) ≠ 0 := fun he => h (hiff.mp he)
      simp only [h0, ↓reduceIte, mul_zero]
      simp only [h, ↓reduceIte, mul_zero]
  -- Split `f = 0` vs `f ∈ S.erase 0`
  have h0_mem : (0 : ℤ) ∈ S := by
    simp only [S, Finset.mem_Icc]
    have hfl : (0 : ℤ) ≤ Int.floor X := Int.floor_nonneg.mpr hX.le
    omega
  rw [← Finset.add_sum_erase S _ h0_mem] at hc_int
  -- Evaluate `f = 0` term
  have hf0 : (w 0 : ℂ) * (∑ n₁ ∈ N, ∑ n₂ ∈ N,
        if (n₂ : ℤ) = (n₁ : ℤ) + 0 then c n₁ * star (c n₂) else 0) =
      ((w 0 * ∑ n ∈ N, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl; intro n₁ hn₁
    have hinner : (∑ n₂ ∈ N, if (n₂ : ℤ) = (n₁ : ℤ) + 0 then c n₁ * star (c n₂) else 0) =
        c n₁ * star (c n₁) := by
      rw [Finset.sum_eq_single n₁]
      · simp
      · intro n₂ _ hne
        have hneZ : (n₂ : ℤ) ≠ (n₁ : ℤ) + 0 := by omega
        simp only [hneZ, ↓reduceIte]
      · intro hnot; exact absurd hn₁ hnot
    rw [hinner, norm_sq_ofReal_eq_mul_star]
  -- Evaluate `f ∈ S.erase 0` terms
  have hfnz : ∀ f ∈ S.erase 0,
      (∑ n₁ ∈ N, ∑ n₂ ∈ N, if (n₂ : ℤ) = (n₁ : ℤ) + f then c n₁ * star (c n₂) else 0) =
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ) := by
    intro f _
    -- Step A: For each `n₁ ∈ N`, evaluate inner sum over `n₂ ∈ N`
    have hstepA : ∀ n₁ ∈ N,
        (∑ n₂ ∈ N, if (n₂ : ℤ) = (n₁ : ℤ) + f then c n₁ * star (c n₂) else 0) =
        c n₁ * ((∑ d₂ ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ (n₁ : ℤ) + f), star (γ d₂)) *
          (ψ (((n₁ : ℝ) + (f : ℝ)) / X) : ℂ)) := by
      intro n₁ _
      by_cases hrange : 1 ≤ (n₁ : ℤ) + f ∧ (n₁ : ℤ) + f ≤ (⌊hi * X⌋₊ : ℤ)
      · let n₂ : ℕ := ((n₁ : ℤ) + f).toNat
        have hn₂_cast : (n₂ : ℤ) = (n₁ : ℤ) + f := Int.toNat_of_nonneg (by omega)
        have hn₂_mem : n₂ ∈ N := by
          simp only [N, Finset.mem_Icc]
          omega
        rw [Finset.sum_eq_single n₂]
        · simp only [hn₂_cast, ↓reduceIte]
          congr 1
          dsimp only [c]
          rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
          congr 1
          · congr 1
            ext d₂
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hd, hdvd⟩
              refine ⟨hd, ?_⟩
              rw [← hn₂_cast]
              exact Int.natCast_dvd_natCast.mpr hdvd
            · rintro ⟨hd, hdvd⟩
              refine ⟨hd, ?_⟩
              rw [← hn₂_cast] at hdvd
              exact Int.natCast_dvd_natCast.mp hdvd
          · have hreal : (n₂ : ℝ) = (n₁ : ℝ) + (f : ℝ) := by exact_mod_cast hn₂_cast
            rw [hreal]
        · intro m _ hne
          have : (m : ℤ) ≠ (n₁ : ℤ) + f := by omega
          simp [this]
        · intro hnot; exact absurd hn₂_mem hnot
      · -- Out of range of `N`: both sides are `0`
        have hlhs : (∑ n₂ ∈ N, if (n₂ : ℤ) = (n₁ : ℤ) + f then c n₁ * star (c n₂) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro n₂ hn₂
          have hmem := Finset.mem_Icc.mp hn₂
          have hne : (n₂ : ℤ) ≠ (n₁ : ℤ) + f := by omega
          simp [hne]
        have hψ0 : ψ (((n₁ : ℝ) + (f : ℝ)) / X) = 0 := by
          by_contra hne
          have hmem := hsupp (Function.mem_support.mpr hne)
          simp only [Set.mem_Icc] at hmem
          have hloX : lo * X ≤ (n₁ : ℝ) + (f : ℝ) := (le_div_iff₀ hX).mp hmem.1
          have hhiX : (n₁ : ℝ) + (f : ℝ) ≤ hi * X := (div_le_iff₀ hX).mp hmem.2
          have hpos_int : (1 : ℤ) ≤ (n₁ : ℤ) + f := by
            have h0 : (0 : ℝ) < ((n₁ : ℤ) + f : ℤ) := by push_cast; linarith [mul_pos hlo hX]
            have h0' : (0 : ℤ) < (n₁ : ℤ) + f := by exact_mod_cast h0
            omega
          have hle_fl : (n₁ : ℤ) + f ≤ (⌊hi * X⌋₊ : ℤ) := by
            have hhiX_nn : 0 ≤ hi * X := by linarith [mul_pos hlo hX]
            have hnat : ((n₁ : ℤ) + f).toNat ≤ ⌊hi * X⌋₊ := by
              rw [Nat.le_floor_iff hhiX_nn]
              have hc : ((((n₁ : ℤ) + f).toNat : ℕ) : ℝ) = (n₁ : ℝ) + (f : ℝ) := by
                have h1 : (((n₁ : ℤ) + f).toNat : ℤ) = (n₁ : ℤ) + f := Int.toNat_of_nonneg (by omega)
                exact_mod_cast h1
              linarith
            omega
          exact hrange ⟨hpos_int, hle_fl⟩
        rw [hlhs, hψ0, Complex.ofReal_zero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hstepA]
    -- Step B: Expand `c n₁` and swap `n₁ ∈ N` with `d₁ ∈ Dset`, `d₂ ∈ Dset`
    have hstepB :
        (∑ n₁ ∈ N, c n₁ * ((∑ d₂ ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ (n₁ : ℤ) + f), star (γ d₂)) *
          (ψ (((n₁ : ℝ) + (f : ℝ)) / X) : ℂ))) =
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset,
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ) := by
      have hexp1 : ∀ n₁ ∈ N,
          c n₁ * ((∑ d₂ ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ (n₁ : ℤ) + f), star (γ d₂)) *
            (ψ (((n₁ : ℝ) + (f : ℝ)) / X) : ℂ)) =
          ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset,
            if d₁ ∣ n₁ ∧ (d₂ : ℤ) ∣ (n₁ : ℤ) + f then
              γ d₁ * star (γ d₂) * ((ψ ((n₁ : ℝ) / X) * ψ (((n₁ : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)
            else 0 := by
        intro n₁ _
        dsimp only [c]
        have hfact :
            (∑ d ∈ Dset.filter (fun d => d ∣ n₁), γ d) * (ψ ((n₁ : ℝ) / X) : ℂ) *
              ((∑ d₂ ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ (n₁ : ℤ) + f), star (γ d₂)) *
                (ψ (((n₁ : ℝ) + (f : ℝ)) / X) : ℂ)) =
            (∑ d₁ ∈ Dset.filter (fun d => d ∣ n₁), γ d₁) *
              ((∑ d₂ ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ (n₁ : ℤ) + f), star (γ d₂)) *
                ((ψ ((n₁ : ℝ) / X) * ψ (((n₁ : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_mul]; ring
        rw [hfact, Finset.sum_filter (s := Dset), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro d₁ _
        rw [Finset.sum_filter (s := Dset), Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d₂ _
        by_cases h1 : d₁ ∣ n₁ <;> by_cases h2 : (d₂ : ℤ) ∣ (n₁ : ℤ) + f
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [Finset.sum_congr rfl hexp1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₂ _
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
    rw [hstepB]
    -- Step C: Restrict `d₂ ∈ Dset` to `Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f)`
    apply Finset.sum_congr rfl; intro d₁ _
    symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun d => (Nat.gcd d₁ d : ℤ) ∣ f) Dset)]
    intro d₂ _ hnot
    have hnot_dvd : ¬ ((Nat.gcd d₁ d₂ : ℤ) ∣ f) := fun hdvd =>
      hnot (Finset.mem_filter.mpr ⟨‹d₂ ∈ Dset›, hdvd⟩)
    have hemp : N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      have hg1 : (Nat.gcd d₁ d₂ : ℤ) ∣ (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left d₁ d₂).trans h1)
      have hg2 : (Nat.gcd d₁ d₂ : ℤ) ∣ (n : ℤ) + f :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d₁ d₂)).trans h2
      have hgf : (Nat.gcd d₁ d₂ : ℤ) ∣ f := by
        have := dvd_sub hg2 hg1
        simpa using this
      exact hnot_dvd hgf
    rw [hemp, Finset.sum_empty, Complex.ofReal_zero, mul_zero]
  -- Combine `f = 0` and `f ∈ S.erase 0` and take `.re`
  rw [hf0] at hc_int
  have hsum_eq :
      (∑ f ∈ S.erase 0, (w f : ℂ) * ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        if (n₂ : ℤ) = (n₁ : ℤ) + f then c n₁ * star (c n₂) else 0) =
      ∑ f ∈ S.erase 0, (w f : ℂ) *
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl; intro f hf; rw [hfnz f hf]
  rw [hsum_eq] at hc_int
  have hre := congrArg Complex.re hc_int
  simpa only [Complex.ofReal_re, Complex.add_re] using hre

lemma zero_mode_full_eq_ramanujan {D : ℝ} (_hD : 1 ≤ D) (Q : ℕ) (γ : ℕ → ℂ) (f : ℤ) :
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
        ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) =
      (∑ q ∈ Finset.Icc 1 Q, ramanujan q f *
        (‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 : ℂ)) +
      (∑ q ∈ Finset.Ioc Q ⌊2 * D⌋₊, ramanujan q f *
        (‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 : ℂ)) := by
  intro Dset
  let M : ℕ := ⌊2 * D⌋₊
  let g : ℕ → ℂ := fun q => ramanujan q f * (‖∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)‖ ^ 2 : ℂ)
  -- First, for `q > M`, `Dset.filter (q ∣ ·) = ∅`, so `g q = 0`
  have hg_zero : ∀ q, M < q → g q = 0 := by
    intro q hq
    have hemp : Dset.filter (q ∣ ·) = ∅ := by
      ext d
      simp only [Dset, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨hd1, hdM⟩, _⟩, hqd⟩
      have := Nat.le_of_dvd (by omega) hqd
      omega
    simp [g, hemp]
  -- Hence `∑_{q ∈ Icc 1 Q} g q + ∑_{q ∈ Ioc Q M} g q = ∑_{q ∈ Icc 1 M} g q`
  have hrhs_eq : (∑ q ∈ Finset.Icc 1 Q, g q) + (∑ q ∈ Finset.Ioc Q M, g q) =
      ∑ q ∈ Finset.Icc 1 M, g q := by
    by_cases hQM : Q ≤ M
    · have hunion : Finset.Icc 1 Q ∪ Finset.Ioc Q M = Finset.Icc 1 M := by
        ext q; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 Q) (Finset.Ioc Q M) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [← Finset.sum_union hdisj, hunion]
    · have hemp : Finset.Ioc Q M = ∅ := by
        ext q; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, add_zero]
      symm
      rw [← Finset.sum_subset (show Finset.Icc 1 M ⊆ Finset.Icc 1 Q by
            intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega)]
      intro q hq hnot
      simp only [Finset.mem_Icc] at hq hnot
      exact hg_zero q (by omega)
  rw [hrhs_eq]
  -- Now expand `∑_{q ∈ Icc 1 M} g q` via `‖z_q‖^2 = z_q * star z_q` and `sum_divisors_ramanujan`
  have hexp : (∑ q ∈ Finset.Icc 1 M, g q) =
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset,
        (((∑ q ∈ (Nat.gcd d₁ d₂).divisors, ramanujan q f) / ((d₁ : ℂ) * (d₂ : ℂ))) *
          γ d₁ * star (γ d₂)) := by
    have hstep1 : ∀ q ∈ Finset.Icc 1 M,
        g q = ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset,
          if q ∣ d₁ ∧ q ∣ d₂ then
            (ramanujan q f / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)
          else 0 := by
      intro q _
      dsimp only [g]
      rw [← Complex.ofReal_pow, norm_sq_ofReal_eq_mul_star, star_sum]
      rw [Finset.sum_filter (s := Dset) (p := (q ∣ ·)), Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.sum_filter (s := Dset) (p := (q ∣ ·)), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₂ _
      by_cases h1 : q ∣ d₁ <;> by_cases h2 : q ∣ d₂
      · simp only [h1, h2, and_self, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_natCast]
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d₁ hd₁
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d₂ hd₂
    have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd1_le : d₁ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
    have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
    have hfilt : (Finset.Icc 1 M).filter (fun q => q ∣ d₁ ∧ q ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, hgcd_pos.ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos h1 hd1_pos
        have hq_le : q ≤ d₁ := Nat.le_of_dvd hd1_pos h1
        exact ⟨⟨hq_pos, hq_le.trans hd1_le⟩, h1, h2⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  rw [hexp]
  apply Finset.sum_congr rfl; intro d₁ hd₁
  have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro d₂ _
  have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
  rw [sum_divisors_ramanujan (Nat.gcd d₁ d₂) hgcd_pos f]
  split_ifs with hdvd
  · rfl
  · simp

lemma dispersion_large_gcd_Dset {X lo hi D B M0 : ℝ}
    (hX : 0 < X) (hlo : 0 < lo) (_hD : 1 ≤ D) (hB : 0 ≤ B) (hM0 : 0 ≤ M0)
    (f : ℤ) (hf : f ≠ 0) (K T : ℕ) (hK : 0 < K)
    {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    (hψ0 : ∀ x, |ψ x| ≤ M0)
    (hT : ∀ n ∈ Finset.Icc 1 ⌊hi * X⌋₊, n.divisors.card ≤ T)
    {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ B) :
    let N := Finset.Icc 1 ⌊hi * X⌋₊
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    ‖∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)‖ ≤
      (⌊hi * X⌋₊ : ℝ) * (f.natAbs.divisors.card : ℝ) * (T : ℝ) ^ 2 * (B * M0) ^ 2 / (K : ℝ) := by
  intro N Dset
  let f₀ : ℕ := f.natAbs
  have hf₀ : 0 < f₀ := Int.natAbs_pos.mpr hf
  let a : ℕ → ℕ → ℂ := fun d n => if d ∈ Dset then γ d * (ψ ((n : ℝ) / X) : ℂ) else 0
  have ha : ∀ d n : ℕ, ‖a d n‖ ≤ B * M0 := by
    intro d n; dsimp only [a]; split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hγ d h) (hψ0 _) (abs_nonneg _) hB
    · rw [norm_zero]; exact mul_nonneg hB hM0
  have hdisp := Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd
    ⌊hi * X⌋₊ ⌊2 * D⌋₊ f₀ K T (B * M0) a hf₀ hK (mul_nonneg hB hM0) hT ha
  -- Helper: drop the redundant `(Nat.gcd d₁ d : ℤ) ∣ f` condition inside the `(d₁, d₂)` sum
  have hdrop :
      (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl; intro d₁ _
    rw [← Finset.sum_subset (show Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f) ⊆
          Dset.filter (fun d => K < Nat.gcd d₁ d) by
          intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩)]
    intro d₂ hd₂ hnot
    have hnot_dvd : ¬ ((Nat.gcd d₁ d₂ : ℤ) ∣ f) := fun hdvd =>
      hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd₂).1, (Finset.mem_filter.mp hd₂).2, hdvd⟩)
    have hemp : N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f) = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      have hg1 : (Nat.gcd d₁ d₂ : ℤ) ∣ (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left d₁ d₂).trans h1)
      have hg2 : (Nat.gcd d₁ d₂ : ℤ) ∣ (n : ℤ) + f :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d₁ d₂)).trans h2
      exact hnot_dvd (by simpa using dvd_sub hg2 hg1)
    rw [hemp, Finset.sum_empty, Complex.ofReal_zero, mul_zero]
  rw [hdrop]
  -- Split by sign of `f`: negative (direct) vs positive (conjugate + shift `m = n + f₀`)
  by_cases hneg : f < 0
  · have hf_eq : f = -(f₀ : ℤ) := by dsimp [f₀]; omega
    -- Show our sum equals the exact sum in `hdisp`
    have hsum_eq :
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc (f₀ + 1) ⌊hi * X⌋₊,
          ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ n),
            ∑ d₂ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ n - f₀ ∧ K < Nat.gcd d₁ d),
              a d₁ n * star (a d₂ (n - f₀)) := by
      have hsubD : Dset ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := Finset.filter_subset _ _
      -- First rewrite RHS as sum over `d₁ ∈ Dset`, `d₂ ∈ Dset.filter (K < gcd d₁ ·)`, `n ∈ Icc (f₀+1) ⌊hi*X⌋₊`
      have hrhs1 :
          (∑ n ∈ Finset.Icc (f₀ + 1) ⌊hi * X⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ n),
              ∑ d₂ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ n - f₀ ∧ K < Nat.gcd d₁ d),
                a d₁ n * star (a d₂ (n - f₀))) =
          ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
            ∑ n ∈ (Finset.Icc (f₀ + 1) ⌊hi * X⌋₊).filter (fun n => d₁ ∣ n ∧ d₂ ∣ n - f₀),
              γ d₁ * star (γ d₂) * ((ψ ((n : ℝ) / X) * ψ (((n - f₀ : ℕ) : ℝ) / X) : ℝ) : ℂ) := by
        have h1 : ∀ n ∈ Finset.Icc (f₀ + 1) ⌊hi * X⌋₊,
            (∑ d₁ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ n),
              ∑ d₂ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ n - f₀ ∧ K < Nat.gcd d₁ d),
                a d₁ n * star (a d₂ (n - f₀))) =
            ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
              if d₁ ∣ n ∧ d₂ ∣ n - f₀ then
                γ d₁ * star (γ d₂) * ((ψ ((n : ℝ) / X) * ψ (((n - f₀ : ℕ) : ℝ) / X) : ℝ) : ℂ)
              else 0 := by
          intro n _
          rw [Finset.sum_filter]
          rw [← Finset.sum_subset hsubD]
          · apply Finset.sum_congr rfl; intro d₁ hd₁
            split_ifs with h1n
            · rw [Finset.sum_filter, Finset.sum_filter]
              rw [← Finset.sum_subset hsubD]
              · apply Finset.sum_congr rfl; intro d₂ hd₂
                by_cases h2n : d₂ ∣ n - f₀ <;> by_cases hkg : K < Nat.gcd d₁ d₂
                · simp only [h1n, h2n, hkg, and_self, ↓reduceIte, a, hd₁, hd₂,
                    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
                  ring
                · simp [h2n, hkg]
                · simp [h2n, hkg]
                · simp [h2n, hkg]
              · intro d₂ _ hnot2; simp [a, hnot2]
            · symm; apply Finset.sum_eq_zero; intro d₂ _; simp [h1n]
          · intro d₁ _ hnot1; split_ifs <;> simp [a, hnot1]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₂ _
        rw [Finset.sum_filter]
      rw [hrhs1]
      apply Finset.sum_congr rfl; intro d₁ _
      apply Finset.sum_congr rfl; intro d₂ _
      rw [Complex.ofReal_sum, Finset.mul_sum]
      have hsubN : (Finset.Icc (f₀ + 1) ⌊hi * X⌋₊).filter (fun n => d₁ ∣ n ∧ d₂ ∣ n - f₀) ⊆
          N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f) := by
        intro n hn
        simp only [N, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨by omega, hn.1.2⟩, hn.2.1, ?_⟩
        have hcast : ((n - f₀ : ℕ) : ℤ) = (n : ℤ) + f := by omega
        rw [← hcast]
        exact Int.natCast_dvd_natCast.mpr hn.2.2
      symm
      rw [← Finset.sum_subset hsubN]
      · apply Finset.sum_congr rfl; intro n hn
        have hn1 : f₀ + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hcast : ((n - f₀ : ℕ) : ℝ) = (n : ℝ) + (f : ℝ) := by
          have : ((n - f₀ : ℕ) : ℤ) = (n : ℤ) + f := by omega
          exact_mod_cast this
        rw [hcast]
      · intro n hn hnot
        have hnge : ¬ (f₀ + 1 ≤ n) := by
          intro hle
          apply hnot
          simp only [N, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          refine ⟨⟨hle, hn.1.2⟩, hn.2.1, ?_⟩
          have hcast : ((n - f₀ : ℕ) : ℤ) = (n : ℤ) + f := by omega
          rw [← hcast] at hn
          exact Int.natCast_dvd_natCast.mp hn.2.2
        have hψz : ψ (((n : ℝ) + (f : ℝ)) / X) = 0 := by
          by_contra hne
          have hmem := (hsupp (Function.mem_support.mpr hne)).1
          have h1 : lo * X ≤ (n : ℝ) + (f : ℝ) := (le_div_iff₀ hX).mp hmem
          have h2 : (n : ℝ) + (f : ℝ) ≤ 0 := by
            have : (n : ℤ) + f ≤ 0 := by omega
            exact_mod_cast this
          linarith [mul_pos hlo hX]
        rw [hψz, mul_zero, Complex.ofReal_zero, mul_zero]
    rw [hsum_eq]
    exact hdisp
  · -- Case `f > 0`: take `star` of our sum and shift `m = n + f₀`
    have hf_pos : 0 < f := by omega
    have hf_eq : f = (f₀ : ℤ) := by dsimp [f₀]; omega
    have hstar_eq :
        star (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
        ∑ m ∈ Finset.Icc (f₀ + 1) ⌊hi * X⌋₊,
          ∑ d₂ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ m),
            ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ m - f₀ ∧ K < Nat.gcd d₂ d),
              a d₂ m * star (a d₁ (m - f₀)) := by
      have hsubD : Dset ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := Finset.filter_subset _ _
      have hrhs1 :
          (∑ m ∈ Finset.Icc (f₀ + 1) ⌊hi * X⌋₊,
            ∑ d₂ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ m),
              ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ m - f₀ ∧ K < Nat.gcd d₂ d),
                a d₂ m * star (a d₁ (m - f₀))) =
          ∑ d₂ ∈ Dset, ∑ d₁ ∈ Dset.filter (fun d => K < Nat.gcd d₂ d),
            ∑ m ∈ (Finset.Icc (f₀ + 1) ⌊hi * X⌋₊).filter (fun m => d₂ ∣ m ∧ d₁ ∣ m - f₀),
              γ d₂ * star (γ d₁) * ((ψ ((m : ℝ) / X) * ψ (((m - f₀ : ℕ) : ℝ) / X) : ℝ) : ℂ) := by
        have h1 : ∀ m ∈ Finset.Icc (f₀ + 1) ⌊hi * X⌋₊,
            (∑ d₂ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ m),
              ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d ∣ m - f₀ ∧ K < Nat.gcd d₂ d),
                a d₂ m * star (a d₁ (m - f₀))) =
            ∑ d₂ ∈ Dset, ∑ d₁ ∈ Dset.filter (fun d => K < Nat.gcd d₂ d),
              if d₂ ∣ m ∧ d₁ ∣ m - f₀ then
                γ d₂ * star (γ d₁) * ((ψ ((m : ℝ) / X) * ψ (((m - f₀ : ℕ) : ℝ) / X) : ℝ) : ℂ)
              else 0 := by
          intro m _
          rw [Finset.sum_filter, ← Finset.sum_subset hsubD]
          · apply Finset.sum_congr rfl; intro d₂ hd₂
            split_ifs with h2m
            · rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_subset hsubD]
              · apply Finset.sum_congr rfl; intro d₁ hd₁
                by_cases h1m : d₁ ∣ m - f₀ <;> by_cases hkg : K < Nat.gcd d₂ d₁
                · simp only [h2m, h1m, hkg, and_self, ↓reduceIte, a, hd₁, hd₂,
                    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
                  ring
                · simp [h1m, hkg]
                · simp [h1m, hkg]
                · simp [h1m, hkg]
              · intro d₁ _ hnot1; simp [a, hnot1]
            · symm; apply Finset.sum_eq_zero; intro d₁ _; simp [h2m]
          · intro d₂ _ hnot2; split_ifs <;> simp [a, hnot2]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₂ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₁ _
        rw [Finset.sum_filter]
      rw [hrhs1, star_sum]
      have hlhs_swap :
          (∑ d₁ ∈ Dset, star (∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
            γ d₁ * star (γ d₂) *
              ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
                ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ))) =
          ∑ d₂ ∈ Dset, ∑ d₁ ∈ Dset.filter (fun d => K < Nat.gcd d₂ d),
            γ d₂ * star (γ d₁) *
              ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
                ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ) := by
        have hstep : ∀ d₁ ∈ Dset,
            star (∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d),
              γ d₁ * star (γ d₂) *
                ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
                  ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
            ∑ d₂ ∈ Dset, if K < Nat.gcd d₂ d₁ then
              γ d₂ * star (γ d₁) *
                ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
                  ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)
            else 0 := by
          intro d₁ _
          rw [star_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d₂ _
          rw [Nat.gcd_comm d₁ d₂]
          split_ifs
          · rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
            ring
          · simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₂ _
        exact (Finset.sum_filter (s := Dset) (p := fun d => K < Nat.gcd d₂ d)
          (f := fun d₁ => γ d₂ * star (γ d₁) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ))).symm
      rw [hlhs_swap]
      apply Finset.sum_congr rfl; intro d₂ _
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Complex.ofReal_sum, Finset.mul_sum]
      let S_n := N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f)
      rw [← Finset.sum_subset (Finset.filter_subset (fun n => n + f₀ ≤ ⌊hi * X⌋₊) S_n)]
      · refine Finset.sum_bij (fun n _ => n + f₀) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [S_n, N, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          refine ⟨⟨by omega, hn.2⟩, ?_, by simpa using hn.1.2.1⟩
          have hcast : ((n + f₀ : ℕ) : ℤ) = (n : ℤ) + f := by omega
          rw [← hcast] at hn
          exact Int.natCast_dvd_natCast.mp hn.1.2.2
        · intro n₁ _ n₂ _ h; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          refine ⟨m - f₀, ?_, by omega⟩
          simp only [S_n, N, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨⟨by omega, by omega⟩, hm.2.2, ?_⟩, by omega⟩
          have hcast : (m : ℤ) = ((m - f₀ : ℕ) : ℤ) + f := by omega
          rw [← hcast]
          exact Int.natCast_dvd_natCast.mpr hm.2.1
        · intro n _
          have hadd : ((n + f₀ : ℕ) : ℝ) = (n : ℝ) + (f : ℝ) := by
            have : ((n + f₀ : ℕ) : ℤ) = (n : ℤ) + f := by omega
            exact_mod_cast this
          have hsub : ((n + f₀ - f₀ : ℕ) : ℝ) = (n : ℝ) := by simp
          rw [hadd, hsub]
          simp only [Complex.ofReal_mul]
          ring
      · intro n hn hnot
        have hgt : ⌊hi * X⌋₊ < n + f₀ := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_filter.mpr ⟨hn, hle⟩)
        have hψz : ψ (((n : ℝ) + (f : ℝ)) / X) = 0 := by
          by_contra hne
          have hmem := (hsupp (Function.mem_support.mpr hne)).2
          have h1 : (n : ℝ) + (f : ℝ) ≤ hi * X := (div_le_iff₀ hX).mp hmem
          have h2 : ((n + f₀ : ℕ) : ℝ) = (n : ℝ) + (f : ℝ) := by
            have : ((n + f₀ : ℕ) : ℤ) = (n : ℤ) + f := by omega
            exact_mod_cast this
          have h3 : n + f₀ ≤ ⌊hi * X⌋₊ :=
            (Nat.le_floor_iff (by linarith [mul_pos hlo hX] : 0 ≤ hi * X)).mpr (by linarith)
          omega
        rw [hψz, mul_zero, Complex.ofReal_zero, mul_zero]
    rw [← norm_star, hstar_eq]
    exact hdisp


end

end AlpogeWangLowFareyCancel
