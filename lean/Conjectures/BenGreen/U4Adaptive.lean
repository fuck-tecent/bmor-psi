import Mathlib

open Finset
open scoped ComplexConjugate Classical

namespace U4AdaptiveAux

noncomputable section

/-! ### Part 1: Elementary Real KL & Pinsker Inequalities -/

private lemma kl_term_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u * Real.log u - u + 1 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have hsimp : u * (u⁻¹ - 1) = 1 - u := by field_simp [hpos.ne']
    rw [hsimp] at hm
    linarith

private lemma sq_sub_one_le_kl {p u : ℝ} (hp : 1 ≤ p) (hu0 : 0 ≤ u) (hup : u ≤ p) :
    (u - 1) ^ 2 ≤ 2 * p * (u * Real.log u - u + 1) := by
  let g : ℝ → ℝ := fun x => 2 * p * (x * Real.log x - x + 1) - (x - 1) ^ 2
  suffices 0 ≤ g u by dsimp only [g] at this; linarith
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp only [g, zero_mul, Real.log_zero, sub_zero, zero_add, zero_sub, neg_sq, one_pow]
    linarith
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (2 * p * Real.log x - 2 * (x - 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hmul := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne')
      have hv : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
        rw [one_mul, mul_inv_cancel₀ hx.ne']
      rwa [hv] at hmul
    have h2 : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1) (Real.log x) x := by
      have hsub := (h1.fun_sub (hasDerivAt_id' x)).add_const (1 : ℝ)
      have hv : Real.log x + 1 - 1 = Real.log x := by ring
      rwa [hv] at hsub
    have h3 : HasDerivAt (fun t : ℝ => 2 * p * (t * Real.log t - t + 1)) (2 * p * Real.log x) x :=
      h2.const_mul (2 * p)
    have h4 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (x - 1)) x := by
      have hp2 := ((hasDerivAt_id' x).sub_const (1 : ℝ)).fun_pow 2
      have hv : ((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) * 1 = 2 * (x - 1) := by norm_num
      rwa [hv] at hp2
    exact h3.fun_sub h4
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Set.Icc u 1) := fun x hx =>
      (hderiv x (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo u 1, HasDerivAt g (2 * p * Real.log x - 2 * (x - 1)) x :=
      fun x hx => hderiv x (lt_trans hpos hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hd
    have hc_pos : 0 < c := lt_trans hpos hc.1
    have hlog_le : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
    have hlog_neg : Real.log c ≤ 0 := by linarith [hc.2]
    have hderiv_le : 2 * p * Real.log c - 2 * (c - 1) ≤ 0 := by nlinarith
    rw [hslope, hg1, div_le_iff₀ (by linarith : 0 < 1 - u)] at hderiv_le
    linarith
  · rw [hg1]
  · have hcont : ContinuousOn g (Set.Icc 1 u) := fun x hx =>
      (hderiv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo 1 u, HasDerivAt g (2 * p * Real.log x - 2 * (x - 1)) x :=
      fun x hx => hderiv x (lt_trans zero_lt_one hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hgt hcont hd
    have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
    have hlog_ge : 0 ≤ Real.log c := Real.log_nonneg hc.1.le
    have hkl : 0 ≤ c * Real.log c - c + 1 := kl_term_nonneg hc_pos.le
    have hcp : c ≤ p := le_trans hc.2.le hup
    have hderiv_ge : 0 ≤ 2 * p * Real.log c - 2 * (c - 1) := by nlinarith
    rw [hslope, hg1, le_div_iff₀ (by linarith : 0 < u - 1)] at hderiv_ge
    linarith

private lemma pinsker_pointwise {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 / (2 * u + 4) ≤ u * Real.log u - u + 1 := by
  let φ : ℝ → ℝ := fun x => x * Real.log x - x + 1 - 3 * (x - 1) ^ 2 / (2 * x + 4)
  let φ' : ℝ → ℝ := fun x => Real.log x - (3 / 2) * (1 - 9 / (x + 2) ^ 2)
  let φ'' : ℝ → ℝ := fun x => 1 / x - 27 / (x + 2) ^ 3
  suffices 0 ≤ φ u by dsimp only [φ] at this; linarith
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num [φ]
  have hφ1 : φ 1 = 0 := by norm_num [φ]
  have hφ'1 : φ' 1 = 0 := by norm_num [φ']
  have hφ_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx2 : x + 2 ≠ 0 := by linarith
    have h2x4 : 2 * x + 4 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1) (Real.log x) x := by
      have ha : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
        have hmul := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne')
        have hv : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
          rw [one_mul, mul_inv_cancel₀ hx.ne']
        rwa [hv] at hmul
      have hsub := (ha.fun_sub (hasDerivAt_id' x)).add_const (1 : ℝ)
      have hv : Real.log x + 1 - 1 = Real.log x := by ring
      rwa [hv] at hsub
    have h2 : HasDerivAt (fun t : ℝ => 3 * (t - 1) ^ 2 / (2 * t + 4))
        ((3 / 2) * (1 - 9 / (x + 2) ^ 2)) x := by
      have hnum : HasDerivAt (fun t : ℝ => 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
        have hp2 := (((hasDerivAt_id' x).sub_const (1 : ℝ)).fun_pow 2).const_mul (3 : ℝ)
        have hv : 3 * (((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) * 1) = 6 * (x - 1) := by norm_num; ring
        rwa [hv] at hp2
      have hden : HasDerivAt (fun t : ℝ => 2 * t + 4) 2 x := by
        have hd := ((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (4 : ℝ)
        have hv : (2 : ℝ) * 1 = 2 := by ring
        rwa [hv] at hd
      have hq := hnum.fun_div hden h2x4
      have hv : (6 * (x - 1) * (2 * x + 4) - 3 * (x - 1) ^ 2 * 2) / (2 * x + 4) ^ 2 =
          (3 / 2) * (1 - 9 / (x + 2) ^ 2) := by
        field_simp [hx2, h2x4]; ring
      rwa [hv] at hq
    exact h1.fun_sub h2
  have hφ'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ' (φ'' x) x := by
    intro x hx
    have hx2 : x + 2 ≠ 0 := by linarith
    have h1 : HasDerivAt Real.log (1 / x) x := by
      simpa [one_div] using Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun t : ℝ => (3 / 2) * (1 - 9 / (t + 2) ^ 2)) (27 / (x + 2) ^ 3) x := by
      have hsq : HasDerivAt (fun t : ℝ => (t + 2) ^ 2) (2 * (x + 2)) x := by
        have hp2 := ((hasDerivAt_id' x).add_const (2 : ℝ)).fun_pow 2
        have hv : ((2 : ℕ) : ℝ) * (x + 2) ^ (2 - 1) * 1 = 2 * (x + 2) := by norm_num
        rwa [hv] at hp2
      have hdiv : HasDerivAt (fun t : ℝ => 9 / (t + 2) ^ 2) (-18 / (x + 2) ^ 3) x := by
        have hd := (hasDerivAt_const x (9 : ℝ)).fun_div hsq (pow_ne_zero 2 hx2)
        have hv : (0 * (x + 2) ^ 2 - 9 * (2 * (x + 2))) / ((x + 2) ^ 2) ^ 2 = -18 / (x + 2) ^ 3 := by
          field_simp [hx2]; ring
        rwa [hv] at hd
      have hsub := ((hasDerivAt_const x (1 : ℝ)).fun_sub hdiv).const_mul (3 / 2 : ℝ)
      have hv : (3 / 2 : ℝ) * (0 - -18 / (x + 2) ^ 3) = 27 / (x + 2) ^ 3 := by
        field_simp [hx2]; ring
      rwa [hv] at hsub
    exact h1.fun_sub h2
  have hφ''_nn : ∀ x : ℝ, 0 < x → 0 ≤ φ'' x := by
    intro x hx
    have hx2 : 0 < x + 2 := by linarith
    have heq : φ'' x = (x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3) := by
      simp only [φ'']
      field_simp [hx.ne', hx2.ne']
      ring
    rw [heq]
    positivity
  have hφ'_neg : ∀ c : ℝ, 0 < c → c < 1 → φ' c ≤ 0 := by
    intro c hc0 hc1
    have hcont : ContinuousOn φ' (Set.Icc c 1) := fun x hx =>
      (hφ'_deriv x (lt_of_lt_of_le hc0 hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo c 1, HasDerivAt φ' (φ'' x) x :=
      fun x hx => hφ'_deriv x (lt_trans hc0 hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc1 hcont hd
    have hnn := hφ''_nn ξ (lt_trans hc0 hξ.1)
    rw [hslope, hφ'1, le_div_iff₀ (by linarith : 0 < 1 - c)] at hnn
    linarith
  have hφ'_pos : ∀ c : ℝ, 1 < c → 0 ≤ φ' c := by
    intro c hc1
    have hcont : ContinuousOn φ' (Set.Icc 1 c) := fun x hx =>
      (hφ'_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo 1 c, HasDerivAt φ' (φ'' x) x :=
      fun x hx => hφ'_deriv x (lt_trans zero_lt_one hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc1 hcont hd
    have hnn := hφ''_nn ξ (lt_trans zero_lt_one hξ.1)
    rw [hslope, hφ'1, le_div_iff₀ (by linarith : 0 < c - 1)] at hnn
    linarith
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have hcont : ContinuousOn φ (Set.Icc u 1) := fun x hx =>
      (hφ_deriv x (lt_of_lt_of_le hpos hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo u 1, HasDerivAt φ (φ' x) x :=
      fun x hx => hφ_deriv x (lt_trans hpos hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hd
    have hle := hφ'_neg c (lt_trans hpos hc.1) hc.2
    rw [hslope, hφ1, div_le_iff₀ (by linarith : 0 < 1 - u)] at hle
    linarith
  · rw [hφ1]
  · have hcont : ContinuousOn φ (Set.Icc 1 u) := fun x hx =>
      (hφ_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo 1 u, HasDerivAt φ (φ' x) x :=
      fun x hx => hφ_deriv x (lt_trans zero_lt_one hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hcont hd
    have hge := hφ'_pos c hc.1
    rw [hslope, hφ1, le_div_iff₀ (by linarith : 0 < u - 1)] at hge
    linarith

private lemma pinsker_unif {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : ι → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : (∑ x, ν x) = 1) :
    let N : ℝ := Fintype.card ι
    (∑ x : ι, |ν x - 1 / N|) ^ 2 ≤ 2 * (Real.log N + ∑ x : ι, ν x * Real.log (ν x)) := by
  intro N
  have hN : (0 : ℝ) < N := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  let a : ι → ℝ := fun x => |N * ν x - 1| / Real.sqrt (2 * N * ν x + 4)
  let b : ι → ℝ := fun x => Real.sqrt (2 * N * ν x + 4)
  have hpos_den : ∀ x : ι, 0 < 2 * N * ν x + 4 := fun x => by
    have := hν0 x; positivity
  have hab : ∀ x : ι, a x * b x = N * |ν x - 1 / N| := by
    intro x
    have hsq : Real.sqrt (2 * N * ν x + 4) ≠ 0 := (Real.sqrt_pos.mpr (hpos_den x)).ne'
    simp only [a, b, div_mul_cancel₀ _ hsq]
    calc
      |N * ν x - 1| = |N * (ν x - 1 / N)| := by congr 1; field_simp [hN.ne']
      _ = |N| * |ν x - 1 / N| := abs_mul _ _
      _ = N * |ν x - 1 / N| := by rw [abs_of_pos hN]
  have hcs := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have hlhs : (∑ x : ι, a x * b x) = N * ∑ x : ι, |ν x - 1 / N| := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => hab x
  have hb2 : (∑ x : ι, (b x) ^ 2) = 6 * N := by
    calc
      (∑ x : ι, (b x) ^ 2) = ∑ x : ι, (2 * N * ν x + 4) :=
        sum_congr rfl fun x _ => Real.sq_sqrt (hpos_den x).le
      _ = 2 * N * (∑ x : ι, ν x) + ∑ _x : ι, (4 : ℝ) := by
        rw [sum_add_distrib, ← mul_sum]
      _ = 6 * N := by
        rw [hν1, sum_const, card_univ, nsmul_eq_mul]
        change 2 * N * 1 + N * 4 = 6 * N; ring
  have hkl_id : (∑ x : ι, (N * ν x * Real.log (N * ν x) - N * ν x + 1)) =
      N * (Real.log N + ∑ x : ι, ν x * Real.log (ν x)) := by
    have hpt : ∀ x : ι, N * ν x * Real.log (N * ν x) - N * ν x + 1 =
        N * (ν x * Real.log N + ν x * Real.log (ν x)) - N * ν x + 1 := by
      intro x
      rcases eq_or_lt_of_le (hν0 x) with hx0 | hxpos
      · rw [← hx0]; simp
      · rw [Real.log_mul hN.ne' hxpos.ne']; ring
    calc
      (∑ x : ι, (N * ν x * Real.log (N * ν x) - N * ν x + 1))
          = ∑ x : ι, (N * (ν x * Real.log N + ν x * Real.log (ν x)) - N * ν x + 1) :=
            sum_congr rfl fun x _ => hpt x
      _ = N * ((∑ x : ι, ν x) * Real.log N + ∑ x : ι, ν x * Real.log (ν x)) -
            N * (∑ x : ι, ν x) + (Finset.univ.card : ℝ) := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
          rfl
      _ = N * (Real.log N + ∑ x : ι, ν x * Real.log (ν x)) := by
          rw [hν1, card_univ]
          change N * (1 * Real.log N + ∑ x : ι, ν x * Real.log (ν x)) - N * 1 + N = _
          ring
  have ha2 : (∑ x : ι, (a x) ^ 2) ≤ (N / 3) * (Real.log N + ∑ x : ι, ν x * Real.log (ν x)) := by
    have hpt : ∀ x : ι, (a x) ^ 2 ≤ (1 / 3) * (N * ν x * Real.log (N * ν x) - N * ν x + 1) := by
      intro x
      have hsq : (a x) ^ 2 = (N * ν x - 1) ^ 2 / (2 * N * ν x + 4) := by
        simp only [a, div_pow, sq_abs, Real.sq_sqrt (hpos_den x).le]
      rw [hsq]
      have hp := pinsker_pointwise (u := N * ν x) (mul_nonneg hN.le (hν0 x))
      have hp' : 3 * ((N * ν x - 1) ^ 2 / (2 * N * ν x + 4)) ≤
          N * ν x * Real.log (N * ν x) - N * ν x + 1 := by
        rw [← mul_div_assoc, mul_assoc 2 N (ν x)]
        exact hp
      linarith
    calc
      (∑ x : ι, (a x) ^ 2)
          ≤ ∑ x : ι, (1 / 3) * (N * ν x * Real.log (N * ν x) - N * ν x + 1) :=
            sum_le_sum fun x _ => hpt x
      _ = (1 / 3) * ∑ x : ι, (N * ν x * Real.log (N * ν x) - N * ν x + 1) := by rw [← mul_sum]
      _ = (N / 3) * (Real.log N + ∑ x : ι, ν x * Real.log (ν x)) := by rw [hkl_id]; ring
  rw [hlhs, hb2, mul_pow] at hcs
  have hbound : N ^ 2 * (∑ x : ι, |ν x - 1 / N|) ^ 2 ≤
      N ^ 2 * (2 * (Real.log N + ∑ x : ι, ν x * Real.log (ν x))) := by
    calc
      N ^ 2 * (∑ x : ι, |ν x - 1 / N|) ^ 2
          ≤ (∑ x : ι, (a x) ^ 2) * (6 * N) := hcs
      _ ≤ ((N / 3) * (Real.log N + ∑ x : ι, ν x * Real.log (ν x))) * (6 * N) :=
          mul_le_mul_of_nonneg_right ha2 (by positivity)
      _ = N ^ 2 * (2 * (Real.log N + ∑ x : ι, ν x * Real.log (ν x))) := by ring
  exact le_of_mul_le_mul_left hbound (sq_pos_of_pos hN)

private lemma kl_le_chi2_zmod {p : ℕ} [Fact p.Prime]
    (q : ZMod p → ℝ) (hq0 : ∀ b, 0 ≤ q b) (hq1 : (∑ b, q b) = 1) :
    Real.log (p : ℝ) + ∑ b : ZMod p, q b * Real.log (q b) ≤
      (p : ℝ) * ∑ b : ZMod p, (q b) ^ 2 - 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpt : ∀ b : ZMod p, q b * Real.log (p : ℝ) + q b * Real.log (q b) ≤
      (p : ℝ) * (q b) ^ 2 - q b := by
    intro b
    rcases eq_or_lt_of_le (hq0 b) with h0 | hpos
    · rw [← h0]; simp
    · have hlog := Real.log_le_sub_one_of_pos (mul_pos hp hpos)
      rw [Real.log_mul hp.ne' hpos.ne'] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog hpos.le
      linarith
  have hsum := sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun b _ => hpt b)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hq1, one_mul] at hsum
  exact hsum

private lemma chi2_le_2p_kl_zmod {p : ℕ} [Fact p.Prime]
    (μ : ZMod p → ℝ) (hμ0 : ∀ b, 0 ≤ μ b) (hμ1 : (∑ b, μ b) = 1) :
    (p : ℝ) * ∑ b : ZMod p, (μ b) ^ 2 - 1 ≤
      2 * (p : ℝ) * (Real.log (p : ℝ) + ∑ b : ZMod p, μ b * Real.log (μ b)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hμle1 : ∀ b : ZMod p, μ b ≤ 1 := fun b => by
    calc μ b ≤ ∑ b' : ZMod p, μ b' := single_le_sum (fun b' _ => hμ0 b') (mem_univ b)
      _ = 1 := hμ1
  have hpt : ∀ b : ZMod p, ((p : ℝ) * μ b - 1) ^ 2 ≤
      2 * (p : ℝ) * ((p : ℝ) * μ b * Real.log ((p : ℝ) * μ b) - (p : ℝ) * μ b + 1) := by
    intro b
    refine sq_sub_one_le_kl hp1 (mul_nonneg hp.le (hμ0 b)) ?_
    calc (p : ℝ) * μ b ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left (hμle1 b) hp.le
      _ = (p : ℝ) := mul_one _
  have hsum := sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun b _ => hpt b)
  have hlhs : (∑ b : ZMod p, ((p : ℝ) * μ b - 1) ^ 2) =
      (p : ℝ) * ((p : ℝ) * ∑ b : ZMod p, (μ b) ^ 2 - 1) := by
    have hexp : ∀ b : ZMod p, ((p : ℝ) * μ b - 1) ^ 2 =
        (p : ℝ) ^ 2 * (μ b) ^ 2 - 2 * (p : ℝ) * μ b + 1 := fun b => by ring
    simp_rw [hexp]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ1, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
    ring
  have hrhs : (∑ b : ZMod p, ((p : ℝ) * μ b * Real.log ((p : ℝ) * μ b) - (p : ℝ) * μ b + 1)) =
      (p : ℝ) * (Real.log (p : ℝ) + ∑ b : ZMod p, μ b * Real.log (μ b)) := by
    have hexp : ∀ b : ZMod p, (p : ℝ) * μ b * Real.log ((p : ℝ) * μ b) - (p : ℝ) * μ b + 1 =
        (p : ℝ) * (μ b * Real.log (p : ℝ) + μ b * Real.log (μ b)) - (p : ℝ) * μ b + 1 := by
      intro b
      rcases eq_or_lt_of_le (hμ0 b) with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_mul hp.ne' hpos.ne']; ring
    simp_rw [hexp]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hμ1, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, one_mul]
    ring
  rw [hlhs, ← mul_sum, hrhs] at hsum
  have : (p : ℝ) * ((p : ℝ) * ∑ b : ZMod p, (μ b) ^ 2 - 1) ≤
      (p : ℝ) * (2 * (p : ℝ) * (Real.log (p : ℝ) + ∑ b : ZMod p, μ b * Real.log (μ b))) := by
    linarith
  exact le_of_mul_le_mul_left this hp

private lemma convex_mul_log {κ : Type*} (I : Finset κ) (P q : κ → ℝ)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hq0 : ∀ x ∈ I, 0 ≤ q x)
    (hM : 0 < ∑ x ∈ I, P x) :
    let M := ∑ x ∈ I, P x
    let qbar := (∑ x ∈ I, P x * q x) / M
    M * (qbar * Real.log qbar) ≤ ∑ x ∈ I, P x * (q x * Real.log (q x)) := by
  intro M qbar
  have hqbar_nn : 0 ≤ qbar := div_nonneg (sum_nonneg fun x hx => mul_nonneg (hP0 x hx) (hq0 x hx)) hM.le
  rcases eq_or_lt_of_le hqbar_nn with hq0_eq | hqbar_pos
  · have hsum0 : ∑ x ∈ I, P x * q x = 0 := by
      have : (∑ x ∈ I, P x * q x) / M = 0 := hq0_eq.symm
      exact (div_eq_zero_iff.mp this).resolve_right hM.ne'
    have hzero : ∀ x ∈ I, P x * (q x * Real.log (q x)) = 0 := by
      intro x hx
      have hPxqx : P x * q x = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun y hy => mul_nonneg (hP0 y hy) (hq0 y hy))).mp hsum0 x hx
      rcases mul_eq_zero.mp hPxqx with h1 | h2
      · rw [h1, zero_mul]
      · rw [h2, zero_mul, mul_zero]
    rw [← hq0_eq, zero_mul, mul_zero, sum_eq_zero hzero]
  · have hpt : ∀ x ∈ I, P x * q x * Real.log qbar + P x * q x - P x * qbar ≤
        P x * (q x * Real.log (q x)) := by
      intro x hx
      have hkl := kl_term_nonneg (div_nonneg (hq0 x hx) hqbar_pos.le)
      have hm := mul_le_mul_of_nonneg_left hkl (mul_nonneg (hP0 x hx) hqbar_pos.le)
      rcases eq_or_lt_of_le (hq0 x hx) with hqx0 | hqx_pos
      · rw [← hqx0]; simp only [zero_mul, mul_zero, add_zero, zero_sub]
        have := mul_nonneg (hP0 x hx) hqbar_pos.le; linarith
      · rw [Real.log_div hqx_pos.ne' hqbar_pos.ne'] at hm
        have hsimp : P x * qbar * (q x / qbar * (Real.log (q x) - Real.log qbar) - q x / qbar + 1) =
            P x * (q x * Real.log (q x)) - P x * q x * Real.log qbar - P x * q x + P x * qbar := by
          field_simp [hqbar_pos.ne']
        rw [hsimp] at hm
        linarith
    have hsum := sum_le_sum hpt
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul] at hsum
    have hMqbar : M * qbar = ∑ x ∈ I, P x * q x := mul_div_cancel₀ _ hM.ne'
    have h1 : (∑ x ∈ I, P x * q x) * Real.log qbar = M * (qbar * Real.log qbar) := by
      rw [← hMqbar]; ring
    linarith

/-! ### Part 2: 1D Fourier Parseval & Convolution on `ZMod p` -/

private def ft1 {p : ℕ} [Fact p.Prime] (q : ZMod p → ℝ) (u : ZMod p) : ℂ :=
  ∑ b : ZMod p, (q b : ℂ) * ZMod.stdAddChar (-(u * b))

private lemma stdAddChar_norm {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma orth1 {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ u : ZMod p, (ZMod.stdAddChar (u * a) : ℂ)) = if a = 0 then (p : ℂ) else 0 := by
  split
  · subst a
    simp [AddChar.map_zero_eq_one, ZMod.card]
  · rename_i ha
    have hu : (ZMod.stdAddChar a : ℂ) ≠ 1 := by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      exact ZMod.injective_stdAddChar.ne ha
    have he : (∑ u : ZMod p, (ZMod.stdAddChar (u * a) : ℂ)) * (ZMod.stdAddChar a : ℂ) =
        ∑ u : ZMod p, (ZMod.stdAddChar (u * a) : ℂ) := by
      let e : ZMod p ≃ ZMod p :=
        ⟨fun u => u + 1, fun u => u - 1, fun u => by ring, fun u => by ring⟩
      rw [sum_mul, ← Equiv.sum_comp e (fun u => (ZMod.stdAddChar (u * a) : ℂ))]
      refine sum_congr rfl fun u _ => ?_
      have hadd : e u * a = u * a + a := by
        show (u + 1) * a = u * a + a
        ring
      rw [hadd, AddChar.map_add_eq_mul]
    have h0 : (∑ u : ZMod p, (ZMod.stdAddChar (u * a) : ℂ)) * ((ZMod.stdAddChar a : ℂ) - 1) = 0 := by
      rw [mul_sub, mul_one, he, sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hu)

private lemma parseval1 {p : ℕ} [Fact p.Prime] (q : ZMod p → ℝ) (hq1 : (∑ b, q b) = 1) :
    (∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖ft1 q u‖ ^ 2) =
      (p : ℝ) * (∑ b : ZMod p, (q b) ^ 2) - 1 := by
  have hfull : (∑ u : ZMod p, ‖ft1 q u‖ ^ 2) = (p : ℝ) * ∑ b : ZMod p, (q b) ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hnorm : ∀ u : ZMod p, (‖ft1 q u‖ : ℂ) ^ 2 =
        ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, (q b₁ : ℂ) * (q b₂ : ℂ) * ZMod.stdAddChar (u * (b₂ - b₁)) := by
      intro u
      rw [← Complex.mul_conj']
      simp only [ft1, map_sum, map_mul, Complex.conj_ofReal]
      rw [sum_mul]
      refine sum_congr rfl fun b₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b₂ _ => ?_
      have hconj : conj (ZMod.stdAddChar (-(u * b₂)) : ℂ) = ZMod.stdAddChar (u * b₂) := by
        rw [← Complex.inv_eq_conj (stdAddChar_norm _), ← AddChar.map_neg_eq_inv, neg_neg]
      rw [hconj]
      have hprod : (ZMod.stdAddChar (-(u * b₁)) : ℂ) * ZMod.stdAddChar (u * b₂) =
          ZMod.stdAddChar (u * (b₂ - b₁)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      calc
        (q b₁ : ℂ) * ZMod.stdAddChar (-(u * b₁)) * ((q b₂ : ℂ) * ZMod.stdAddChar (u * b₂))
            = (q b₁ : ℂ) * (q b₂ : ℂ) * ((ZMod.stdAddChar (-(u * b₁)) : ℂ) * ZMod.stdAddChar (u * b₂)) := by ring
        _ = (q b₁ : ℂ) * (q b₂ : ℂ) * ZMod.stdAddChar (u * (b₂ - b₁)) := by rw [hprod]
    calc
      (∑ u : ZMod p, (‖ft1 q u‖ : ℂ) ^ 2)
          = ∑ u : ZMod p, ∑ b₁ : ZMod p, ∑ b₂ : ZMod p,
              (q b₁ : ℂ) * (q b₂ : ℂ) * ZMod.stdAddChar (u * (b₂ - b₁)) := sum_congr rfl fun u _ => hnorm u
      _ = ∑ b₁ : ZMod p, ∑ u : ZMod p, ∑ b₂ : ZMod p,
              (q b₁ : ℂ) * (q b₂ : ℂ) * ZMod.stdAddChar (u * (b₂ - b₁)) := sum_comm
      _ = ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ u : ZMod p,
              (q b₁ : ℂ) * (q b₂ : ℂ) * ZMod.stdAddChar (u * (b₂ - b₁)) :=
            sum_congr rfl fun _ _ => sum_comm
      _ = ∑ b₁ : ZMod p, ∑ b₂ : ZMod p,
              (q b₁ : ℂ) * (q b₂ : ℂ) * (if b₂ = b₁ then (p : ℂ) else 0) := by
            refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => ?_
            rw [← mul_sum, orth1]; simp only [sub_eq_zero]
      _ = ∑ b₁ : ZMod p, (p : ℂ) * (q b₁ : ℂ) ^ 2 := by
            refine sum_congr rfl fun b₁ _ => ?_
            rw [sum_eq_single b₁]
            · simp; ring
            · intro b₂ _ hne; simp [hne]
            · intro habs; exact absurd (mem_univ b₁) habs
      _ = (p : ℂ) * ∑ b₁ : ZMod p, (q b₁ : ℂ) ^ 2 := by rw [← mul_sum]
  have h0 : ‖ft1 q 0‖ ^ 2 = 1 := by
    have hft0 : ft1 q 0 = 1 := by
      simp only [ft1, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
      rw [← Complex.ofReal_sum, hq1, Complex.ofReal_one]
    rw [hft0, norm_one, one_pow]
  have hsplit := (add_sum_erase (Finset.univ : Finset (ZMod p)) (fun u => ‖ft1 q u‖ ^ 2) (mem_univ 0)).symm
  linarith

private lemma ft1_norm_le_one {p : ℕ} [Fact p.Prime] (q : ZMod p → ℝ)
    (hq0 : ∀ b, 0 ≤ q b) (hq1 : (∑ b, q b) = 1) (u : ZMod p) :
    ‖ft1 q u‖ ≤ 1 := by
  calc
    ‖ft1 q u‖ ≤ ∑ b : ZMod p, ‖(q b : ℂ) * ZMod.stdAddChar (-(u * b))‖ := norm_sum_le _ _
    _ = ∑ b : ZMod p, q b := by
      refine sum_congr rfl fun b _ => ?_
      rw [norm_mul, stdAddChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq0 b)]
    _ = 1 := hq1

private lemma ft1_neg_norm {p : ℕ} [Fact p.Prime] (q : ZMod p → ℝ) (u : ZMod p) :
    ‖ft1 q (-u)‖ = ‖ft1 q u‖ := by
  have h : ft1 q (-u) = conj (ft1 q u) := by
    simp only [ft1, map_sum, map_mul, Complex.conj_ofReal]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    rw [← Complex.inv_eq_conj (stdAddChar_norm _), ← AddChar.map_neg_eq_inv]
    congr 1; ring
  rw [h, RCLike.norm_conj]

/-! ### Part 3: Prefix Filtration and KL Chain Rule on `Fin n → ZMod p` -/

private def preK {p n : ℕ} (k : ℕ) (x y : Fin n → ZMod p) : Prop :=
  ∀ j : Fin n, j.val < k → x j = y j

private def preMass {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ) (k : ℕ)
    (x : Fin n → ZMod p) : ℝ :=
  ∑ y ∈ Finset.univ.filter (preK k x), ρ y

private def condLaw {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ) (i : Fin n)
    (x : Fin n → ZMod p) (b : ZMod p) : ℝ :=
  (∑ y ∈ Finset.univ.filter (fun y => preK i.val x y ∧ y i = b), ρ y) / preMass ρ i.val x

private lemma preK_refl {p n : ℕ} (k : ℕ) (x : Fin n → ZMod p) : preK k x x :=
  fun _ _ => rfl

private lemma preK_symm {p n : ℕ} {k : ℕ} {x y : Fin n → ZMod p} (h : preK k x y) :
    preK k y x := fun j hj => (h j hj).symm

private lemma preK_trans {p n : ℕ} {k : ℕ} {x y z : Fin n → ZMod p}
    (h1 : preK k x y) (h2 : preK k y z) : preK k x z :=
  fun j hj => (h1 j hj).trans (h2 j hj)

private lemma preMass_congr {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ) {k : ℕ}
    {x y : Fin n → ZMod p} (h : preK k x y) :
    preMass ρ k x = preMass ρ k y := by
  unfold preMass
  congr 1; ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hx => preK_trans (preK_symm h) hx, fun hy => preK_trans h hy⟩

private lemma condLaw_congr {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ) {i : Fin n}
    {x y : Fin n → ZMod p} (h : preK i.val x y) :
    condLaw ρ i x = condLaw ρ i y := by
  ext b
  unfold condLaw
  rw [preMass_congr ρ h]
  congr 2; ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hx, hb⟩ => ⟨preK_trans (preK_symm h) hx, hb⟩,
    fun ⟨hy, hb⟩ => ⟨preK_trans h hy, hb⟩⟩

private lemma preMass_zero {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ)
    (x : Fin n → ZMod p) :
    preMass ρ 0 x = ∑ y, ρ y := by
  unfold preMass
  congr 1; ext y
  simp [preK]

private lemma preMass_full {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ)
    (x : Fin n → ZMod p) :
    preMass ρ n x = ρ x := by
  unfold preMass
  have hfilt : Finset.univ.filter (preK n x) = {x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => funext fun j => (h j j.isLt).symm, fun h => h ▸ preK_refl n x⟩
  rw [hfilt, sum_singleton]

private lemma preMass_pos_of_pos {p n : ℕ} [Fact p.Prime] {ρ : (Fin n → ZMod p) → ℝ}
    (hρ0 : ∀ y, 0 ≤ ρ y) (k : ℕ) {x : Fin n → ZMod p} (hx : 0 < ρ x) :
    0 < preMass ρ k x := by
  unfold preMass
  have hmem : x ∈ Finset.univ.filter (preK k x) := mem_filter.mpr ⟨mem_univ x, preK_refl k x⟩
  exact lt_of_lt_of_le hx (single_le_sum (fun y _ => hρ0 y) hmem)

private lemma condLaw_self {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ) (i : Fin n)
    (x : Fin n → ZMod p) :
    condLaw ρ i x (x i) = preMass ρ (i.val + 1) x / preMass ρ i.val x := by
  unfold condLaw preMass
  congr 2; ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hpre, hi⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hpre j hlt
    · have : j = i := Fin.ext heq
      rw [this, hi]
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), (h i (Nat.lt_succ_self i.val)).symm⟩

private lemma condLaw_nonneg {p n : ℕ} [Fact p.Prime] {ρ : (Fin n → ZMod p) → ℝ}
    (hρ0 : ∀ y, 0 ≤ ρ y) (i : Fin n) (x : Fin n → ZMod p) (b : ZMod p) :
    0 ≤ condLaw ρ i x b :=
  div_nonneg (sum_nonneg fun y _ => hρ0 y) (sum_nonneg fun y _ => hρ0 y)

private lemma condLaw_sum_one {p n : ℕ} [Fact p.Prime] {ρ : (Fin n → ZMod p) → ℝ}
    (i : Fin n) (x : Fin n → ZMod p) (hpos : 0 < preMass ρ i.val x) :
    (∑ b : ZMod p, condLaw ρ i x b) = 1 := by
  unfold condLaw
  rw [← sum_div]
  have hnum : (∑ b : ZMod p, ∑ y ∈ Finset.univ.filter (fun y => preK i.val x y ∧ y i = b), ρ y) =
      preMass ρ i.val x := by
    unfold preMass
    rw [← sum_biUnion]
    · congr 1; ext y
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨y i, h, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hne ((mem_filter.mp hy₁).2.2.symm.trans (mem_filter.mp hy₂).2.2)
  rw [hnum, div_self hpos.ne']

private lemma sum_condLaw_eval {p n : ℕ} [Fact p.Prime] (ρ : (Fin n → ZMod p) → ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (i : Fin n) (g : (Fin n → ZMod p) → ZMod p → ℝ)
    (hg : ∀ x y, preK i.val x y → g x = g y) :
    (∑ x : Fin n → ZMod p, ρ x * g x (x i)) =
      ∑ x : Fin n → ZMod p, ρ x * ∑ b : ZMod p, condLaw ρ i x b * g x b := by
  have hrew : ∀ x : Fin n → ZMod p,
      ρ x * ∑ b : ZMod p, condLaw ρ i x b * g x b =
        ∑ y : Fin n → ZMod p,
          if preK i.val x y then ρ x * (ρ y / preMass ρ i.val x) * g x (y i) else 0 := by
    intro x
    have hinner : (∑ b : ZMod p, condLaw ρ i x b * g x b) =
        ∑ b : ZMod p, ∑ y ∈ Finset.univ.filter (fun y => preK i.val x y ∧ y i = b),
          (ρ y / preMass ρ i.val x) * g x (y i) := by
      refine sum_congr rfl fun b _ => ?_
      unfold condLaw
      rw [sum_div, sum_mul]
      refine sum_congr rfl fun y hy => ?_
      rw [(mem_filter.mp hy).2.2]
    rw [hinner, ← sum_biUnion]
    · have hbiU : Finset.univ.biUnion (fun b : ZMod p =>
          Finset.univ.filter (fun y : Fin n → ZMod p => preK i.val x y ∧ y i = b)) =
          Finset.univ.filter (preK i.val x) := by
        ext y; simp
      rw [hbiU, mul_sum, sum_filter]
      refine sum_congr rfl fun y _ => by split_ifs <;> ring
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hne ((mem_filter.mp hy₁).2.2.symm.trans (mem_filter.mp hy₂).2.2)
  simp_rw [hrew]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_lt_of_le (hρ0 y) with hy0 | hypos
  · rw [← hy0, zero_mul]
    symm
    refine sum_eq_zero fun x _ => ?_
    split_ifs <;> simp
  · have hPm : 0 < preMass ρ i.val y := preMass_pos_of_pos hρ0 i.val hypos
    have hterm : ∀ x : Fin n → ZMod p,
        (if preK i.val x y then ρ x * (ρ y / preMass ρ i.val x) * g x (y i) else 0) =
          (if preK i.val y x then ρ x else 0) * ((ρ y / preMass ρ i.val y) * g y (y i)) := by
      intro x
      by_cases h : preK i.val x y
      · have hs : preK i.val y x := preK_symm h
        rw [ite_eq_left h, ite_eq_left hs, preMass_congr ρ h, hg x y h]
        ring
      · have hs : ¬ preK i.val y x := fun h' => h (preK_symm h')
        rw [ite_eq_right h, ite_eq_right hs, zero_mul]
    simp_rw [hterm]
    rw [← sum_mul, ← sum_filter]
    symm
    change preMass ρ i.val y * ((ρ y / preMass ρ i.val y) * g y (y i)) = ρ y * g y (y i)
    field_simp [hPm.ne']

private lemma kl_chain_rule {p n : ℕ} [Fact p.Prime]
    (ρ : (Fin n → ZMod p) → ℝ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : (∑ x, ρ x) = 1) :
    Real.log ((p : ℝ) ^ n) + ∑ x : Fin n → ZMod p, ρ x * Real.log (ρ x) =
      ∑ i : Fin n, ∑ x : Fin n → ZMod p,
        ρ x * (Real.log (p : ℝ) + ∑ b : ZMod p, condLaw ρ i x b * Real.log (condLaw ρ i x b)) := by
  have hlog_tel : ∀ x : Fin n → ZMod p, 0 < ρ x →
      Real.log (ρ x) = ∑ i : Fin n, Real.log (condLaw ρ i x (x i)) := by
    intro x hx
    have hstep : ∀ i : Fin n, Real.log (condLaw ρ i x (x i)) =
        Real.log (preMass ρ (i.val + 1) x) - Real.log (preMass ρ i.val x) := by
      intro i
      rw [condLaw_self, Real.log_div (preMass_pos_of_pos hρ0 _ hx).ne' (preMass_pos_of_pos hρ0 _ hx).ne']
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.log (preMass ρ (k + 1) x) - Real.log (preMass ρ k x)),
      Finset.sum_range_sub (fun k => Real.log (preMass ρ k x)),
      preMass_full, preMass_zero, hρ1, Real.log_one, sub_zero]
  have hsum_log : (∑ x : Fin n → ZMod p, ρ x * Real.log (ρ x)) =
      ∑ i : Fin n, ∑ x : Fin n → ZMod p, ρ x * Real.log (condLaw ρ i x (x i)) := by
    calc
      (∑ x : Fin n → ZMod p, ρ x * Real.log (ρ x))
          = ∑ x : Fin n → ZMod p, ∑ i : Fin n, ρ x * Real.log (condLaw ρ i x (x i)) := by
            refine sum_congr rfl fun x _ => ?_
            rcases eq_or_lt_of_le (hρ0 x) with h0 | hpos
            · rw [← h0]; simp
            · rw [hlog_tel x hpos, mul_sum]
      _ = ∑ i : Fin n, ∑ x : Fin n → ZMod p, ρ x * Real.log (condLaw ρ i x (x i)) := sum_comm
  have hlog_pow : Real.log ((p : ℝ) ^ n) = ∑ _i : Fin n, ∑ x : Fin n → ZMod p, ρ x * Real.log (p : ℝ) := by
    rw [Real.log_pow]
    simp only [← sum_mul, hρ1, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlog_pow, hsum_log, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_condLaw_eval ρ hρ0 i (fun x b => Real.log (condLaw ρ i x b))
    (fun x y h => by rw [condLaw_congr ρ h]), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => by ring

/-! ### Part 4: Product Distribution `W`, Adaptive `stepLaw`, and Conditioning Bound -/

private def prodW {p n r : ℕ} (w : (Fin n → ZMod p) → ℝ)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) : ℝ :=
  (∏ j : Fin r, w (z.1 j)) * (∏ j : Fin r, w (z.2 j))

private def dilSum {p n r : ℕ} (c : Fin r → ZMod p)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) : Fin n → ZMod p :=
  ∑ j : Fin r, c j • (z.1 j - z.2 j)

private def pushLaw {p n r : ℕ} [Fact p.Prime] (w : (Fin n → ZMod p) → ℝ) (c : Fin r → ZMod p)
    (v : Fin n → ZMod p) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z => dilSum c z = v), prodW w z

private def stepLaw {p n r : ℕ} [Fact p.Prime] (w : (Fin n → ZMod p) → ℝ) (i : Fin n) (c : Fin r → ZMod p)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) (b : ZMod p) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : (Fin r → ZMod p) × (Fin r → ZMod p) =>
      (∑ j : Fin r, c j * (t.1 j - t.2 j)) = b),
    (∏ j : Fin r, condLaw w i (z.1 j) (t.1 j)) * (∏ j : Fin r, condLaw w i (z.2 j) (t.2 j))

private lemma prodW_nonneg {p n r : ℕ} {w : (Fin n → ZMod p) → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) :
    0 ≤ prodW w z :=
  mul_nonneg (prod_nonneg fun _ _ => hw0 _) (prod_nonneg fun _ _ => hw0 _)

private lemma prodW_sum_one {p n r : ℕ} [Fact p.Prime] {w : (Fin n → ZMod p) → ℝ}
    (hw1 : (∑ x, w x) = 1) :
    (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p), prodW w z) = 1 := by
  unfold prodW
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, ← Fintype.prod_sum]
  simp [hw1]

private lemma pushLaw_nonneg {p n r : ℕ} [Fact p.Prime] {w : (Fin n → ZMod p) → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (c : Fin r → ZMod p) (v : Fin n → ZMod p) :
    0 ≤ pushLaw w c v :=
  sum_nonneg fun z _ => prodW_nonneg hw0 z

private lemma pushLaw_sum_one {p n r : ℕ} [Fact p.Prime] {w : (Fin n → ZMod p) → ℝ}
    (hw1 : (∑ x, w x) = 1) (c : Fin r → ZMod p) :
    (∑ v : Fin n → ZMod p, pushLaw w c v) = 1 := by
  unfold pushLaw
  rw [← sum_biUnion]
  · have hbiU : (Finset.univ : Finset (Fin n → ZMod p)).biUnion
        (fun v => Finset.univ.filter (fun z => dilSum c z = v)) = Finset.univ := by
      ext z; simp
    rw [hbiU]
    exact prodW_sum_one hw1
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((mem_filter.mp hz₁).2.symm.trans (mem_filter.mp hz₂).2)

private lemma stepLaw_nonneg {p n r : ℕ} [Fact p.Prime] {w : (Fin n → ZMod p) → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (i : Fin n) (c : Fin r → ZMod p)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) (b : ZMod p) :
    0 ≤ stepLaw w i c z b :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => condLaw_nonneg hw0 _ _ _)
    (prod_nonneg fun _ _ => condLaw_nonneg hw0 _ _ _)

private lemma stepLaw_sum_one {p n r : ℕ} [Fact p.Prime] {w : (Fin n → ZMod p) → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (i : Fin n) (c : Fin r → ZMod p)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) (hz : 0 < prodW w z) :
    (∑ b : ZMod p, stepLaw w i c z b) = 1 := by
  have hpos1 : ∀ j : Fin r, 0 < preMass w i.val (z.1 j) := by
    intro j
    refine preMass_pos_of_pos hw0 i.val ?_
    by_contra hle
    have h0 : w (z.1 j) = 0 := le_antisymm (not_lt.mp hle) (hw0 _)
    have hp0 : (∏ k : Fin r, w (z.1 k)) = 0 := prod_eq_zero (mem_univ j) h0
    simp [prodW, hp0] at hz
  have hpos2 : ∀ j : Fin r, 0 < preMass w i.val (z.2 j) := by
    intro j
    refine preMass_pos_of_pos hw0 i.val ?_
    by_contra hle
    have h0 : w (z.2 j) = 0 := le_antisymm (not_lt.mp hle) (hw0 _)
    have hp0 : (∏ k : Fin r, w (z.2 k)) = 0 := prod_eq_zero (mem_univ j) h0
    simp [prodW, hp0] at hz
  unfold stepLaw
  rw [← sum_biUnion]
  · have hbiU : (Finset.univ : Finset (ZMod p)).biUnion
        (fun b => Finset.univ.filter (fun t : (Fin r → ZMod p) × (Fin r → ZMod p) =>
          (∑ j : Fin r, c j * (t.1 j - t.2 j)) = b)) = Finset.univ := by
      ext t; simp
    rw [hbiU, Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, ← Fintype.prod_sum]
    have h1 : (∏ j : Fin r, ∑ b : ZMod p, condLaw w i (z.1 j) b) = 1 :=
      prod_eq_one fun j _ => condLaw_sum_one i (z.1 j) (hpos1 j)
    have h2 : (∏ j : Fin r, ∑ b : ZMod p, condLaw w i (z.2 j) b) = 1 :=
      prod_eq_one fun j _ => condLaw_sum_one i (z.2 j) (hpos2 j)
    rw [h1, h2, mul_one]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne ((mem_filter.mp ht₁).2.symm.trans (mem_filter.mp ht₂).2)

private lemma dilSum_apply {p n r : ℕ} (c : Fin r → ZMod p)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) (i : Fin n) :
    dilSum c z i = ∑ j : Fin r, c j * (z.1 j i - z.2 j i) := by
  simp [dilSum, Finset.sum_apply, smul_eq_mul]

private lemma sum_stepLaw_over_prefix {p n r : ℕ} [Fact p.Prime]
    {w : (Fin n → ZMod p) → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (i : Fin n) (c : Fin r → ZMod p) (v : Fin n → ZMod p) (b : ZMod p) :
    (∑ z ∈ Finset.univ.filter (fun z => preK i.val v (dilSum c z)), prodW w z * stepLaw w i c z b) =
      ∑ y ∈ Finset.univ.filter (fun y => preK i.val v y ∧ y i = b), pushLaw w c y := by
  let Ω := (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)
  let preΩ : Ω → Ω → Prop := fun z z' =>
    (∀ j, preK i.val (z.1 j) (z'.1 j)) ∧ (∀ j, preK i.val (z.2 j) (z'.2 j))
  let PΩ : Ω → ℝ := fun z =>
    (∏ j : Fin r, preMass w i.val (z.1 j)) * (∏ j : Fin r, preMass w i.val (z.2 j))
  have hpreΩ_dil : ∀ z z' : Ω, preΩ z z' → preK i.val (dilSum c z) (dilSum c z') := by
    intro z z' h j hj
    rw [dilSum_apply, dilSum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [h.1 k j hj, h.2 k j hj]
  have hPΩ_eq : ∀ z : Ω, (∑ z' ∈ Finset.univ.filter (preΩ z), prodW w z') = PΩ z := by
    intro z
    have hfilt : (Finset.univ : Finset Ω).filter (preΩ z) =
        Fintype.piFinset (fun j => Finset.univ.filter (preK i.val (z.1 j))) ×ˢ
        Fintype.piFinset (fun j => Finset.univ.filter (preK i.val (z.2 j))) := by
      ext ⟨f, g⟩
      rw [mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      simp [preΩ]
    rw [hfilt, sum_product]
    simp only [prodW, ← mul_sum, ← sum_mul, ← Finset.prod_univ_sum]
    rfl
  have hstep_expand : ∀ z : Ω, 0 < prodW w z →
      stepLaw w i c z b =
        (∑ z' ∈ Finset.univ.filter (fun z' => preΩ z z' ∧ dilSum c z' i = b), prodW w z') / PΩ z := by
    intro z hz
    have hPΩ_pos : 0 < PΩ z := by
      rw [← hPΩ_eq z]
      exact lt_of_lt_of_le hz (single_le_sum (fun _ _ => prodW_nonneg hw0 _)
        (mem_filter.mpr ⟨mem_univ _, ⟨fun _ => preK_refl _ _, fun _ => preK_refl _ _⟩⟩))
    have hmul_eq : PΩ z * stepLaw w i c z b =
        ∑ z' ∈ Finset.univ.filter (fun z' => preΩ z z' ∧ dilSum c z' i = b), prodW w z' := by
      have hterm_t : ∀ t : (Fin r → ZMod p) × (Fin r → ZMod p),
          PΩ z * ((∏ j : Fin r, condLaw w i (z.1 j) (t.1 j)) *
            (∏ j : Fin r, condLaw w i (z.2 j) (t.2 j))) =
          ∑ z' ∈ Finset.univ.filter (fun z' : Ω => preΩ z z' ∧
              (∀ j, z'.1 j i = t.1 j) ∧ (∀ j, z'.2 j i = t.2 j)), prodW w z' := by
        intro t
        have hpos1 : ∀ j, preMass w i.val (z.1 j) ≠ 0 := fun j => by
          refine (preMass_pos_of_pos hw0 i.val ?_).ne'
          by_contra hle
          have h0 : w (z.1 j) = 0 := le_antisymm (not_lt.mp hle) (hw0 _)
          have hp0 : (∏ k : Fin r, w (z.1 k)) = 0 :=
            prod_eq_zero (f := fun k => w (z.1 k)) (mem_univ j) h0
          simp [prodW, hp0] at hz
        have hpos2 : ∀ j, preMass w i.val (z.2 j) ≠ 0 := fun j => by
          refine (preMass_pos_of_pos hw0 i.val ?_).ne'
          by_contra hle
          have h0 : w (z.2 j) = 0 := le_antisymm (not_lt.mp hle) (hw0 _)
          have hp0 : (∏ k : Fin r, w (z.2 k)) = 0 :=
            prod_eq_zero (f := fun k => w (z.2 k)) (mem_univ j) h0
          simp [prodW, hp0] at hz
        have h1 : (∏ j : Fin r, preMass w i.val (z.1 j)) * (∏ j : Fin r, condLaw w i (z.1 j) (t.1 j)) =
            ∏ j : Fin r, ∑ y ∈ Finset.univ.filter (fun y => preK i.val (z.1 j) y ∧ y i = t.1 j), w y := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun j _ => ?_
          unfold condLaw
          exact mul_div_cancel₀ _ (hpos1 j)
        have h2 : (∏ j : Fin r, preMass w i.val (z.2 j)) * (∏ j : Fin r, condLaw w i (z.2 j) (t.2 j)) =
            ∏ j : Fin r, ∑ y ∈ Finset.univ.filter (fun y => preK i.val (z.2 j) y ∧ y i = t.2 j), w y := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun j _ => ?_
          unfold condLaw
          exact mul_div_cancel₀ _ (hpos2 j)
        have hfilt : (Finset.univ : Finset Ω).filter (fun z' => preΩ z z' ∧
              (∀ j, z'.1 j i = t.1 j) ∧ (∀ j, z'.2 j i = t.2 j)) =
            Fintype.piFinset (fun j => Finset.univ.filter (fun y => preK i.val (z.1 j) y ∧ y i = t.1 j)) ×ˢ
            Fintype.piFinset (fun j => Finset.univ.filter (fun y => preK i.val (z.2 j) y ∧ y i = t.2 j)) := by
          ext ⟨f, g⟩
          rw [mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
          simp only [mem_univ, true_and, mem_filter, preΩ]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            exact ⟨fun j => ⟨h1 j, h3 j⟩, fun j => ⟨h2 j, h4 j⟩⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨fun j => (h1 j).1, fun j => (h2 j).1⟩, fun j => (h1 j).2, fun j => (h2 j).2⟩
        rw [hfilt, sum_product]
        simp only [prodW, ← mul_sum, ← sum_mul, ← Finset.prod_univ_sum]
        calc
          PΩ z * ((∏ j : Fin r, condLaw w i (z.1 j) (t.1 j)) *
              (∏ j : Fin r, condLaw w i (z.2 j) (t.2 j)))
              = ((∏ j : Fin r, preMass w i.val (z.1 j)) * (∏ j : Fin r, condLaw w i (z.1 j) (t.1 j))) *
                ((∏ j : Fin r, preMass w i.val (z.2 j)) * (∏ j : Fin r, condLaw w i (z.2 j) (t.2 j))) := by
                simp only [PΩ]; ring
          _ = _ := by rw [h1, h2]
      unfold stepLaw
      rw [mul_sum]
      calc
        (∑ t ∈ Finset.univ.filter (fun t : (Fin r → ZMod p) × (Fin r → ZMod p) =>
              (∑ j : Fin r, c j * (t.1 j - t.2 j)) = b),
            PΩ z * ((∏ j : Fin r, condLaw w i (z.1 j) (t.1 j)) *
              (∏ j : Fin r, condLaw w i (z.2 j) (t.2 j))))
            = ∑ t ∈ Finset.univ.filter (fun t : (Fin r → ZMod p) × (Fin r → ZMod p) =>
                (∑ j : Fin r, c j * (t.1 j - t.2 j)) = b),
              ∑ z' ∈ Finset.univ.filter (fun z' : Ω => preΩ z z' ∧
                (∀ j, z'.1 j i = t.1 j) ∧ (∀ j, z'.2 j i = t.2 j)), prodW w z' :=
              sum_congr rfl fun t _ => hterm_t t
        _ = ∑ z' ∈ (Finset.univ.filter (fun t : (Fin r → ZMod p) × (Fin r → ZMod p) =>
                (∑ j : Fin r, c j * (t.1 j - t.2 j)) = b)).biUnion
              (fun t => Finset.univ.filter (fun z' : Ω => preΩ z z' ∧
                (∀ j, z'.1 j i = t.1 j) ∧ (∀ j, z'.2 j i = t.2 j))), prodW w z' := by
              rw [sum_biUnion]
              intro t₁ _ t₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro z' h1 h2
              apply hne
              refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
              · exact (mem_filter.mp h1).2.2.1 j |>.symm.trans ((mem_filter.mp h2).2.2.1 j)
              · exact (mem_filter.mp h1).2.2.2 j |>.symm.trans ((mem_filter.mp h2).2.2.2 j)
        _ = ∑ z' ∈ Finset.univ.filter (fun z' => preΩ z z' ∧ dilSum c z' i = b), prodW w z' := by
              congr 1; ext z'
              simp only [mem_biUnion, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨t, ht, hpre, h1, h2⟩
                refine ⟨hpre, ?_⟩
                rw [dilSum_apply]
                simp_rw [h1, h2]
                exact ht
              · rintro ⟨hpre, hdil⟩
                refine ⟨(fun j => z'.1 j i, fun j => z'.2 j i), ?_, hpre, fun _ => rfl, fun _ => rfl⟩
                simpa [dilSum_apply] using hdil
    rw [← hmul_eq, mul_div_cancel_left₀ _ hPΩ_pos.ne']
  have hPΩ_congr : ∀ z z' : Ω, preΩ z z' → PΩ z = PΩ z' := by
    intro z z' h
    simp only [PΩ]
    congr 1 <;> refine prod_congr rfl fun j _ => preMass_congr w (by first | exact h.1 j | exact h.2 j)
  have hlhs_swap :
      (∑ z ∈ Finset.univ.filter (fun z : Ω => preK i.val v (dilSum c z)), prodW w z * stepLaw w i c z b) =
      ∑ z' ∈ Finset.univ.filter (fun z' : Ω => preK i.val v (dilSum c z') ∧ dilSum c z' i = b), prodW w z' := by
    have hstep1 : ∀ z : Ω,
        (if preK i.val v (dilSum c z) then prodW w z * stepLaw w i c z b else 0) =
        ∑ z' : Ω, if preK i.val v (dilSum c z') ∧ dilSum c z' i = b ∧ preΩ z z'
          then prodW w z * (prodW w z' / PΩ z) else 0 := by
      intro z
      by_cases hv : preK i.val v (dilSum c z)
      · rw [ite_eq_left hv]
        rcases eq_or_lt_of_le (prodW_nonneg hw0 z) with hz0 | hzpos
        · rw [← hz0, zero_mul]
          symm
          exact sum_eq_zero fun z' _ => by split_ifs <;> simp
        · rw [hstep_expand z hzpos, ← mul_div_assoc, mul_sum, sum_div, sum_filter]
          refine sum_congr rfl fun z' _ => ?_
          by_cases hpre : preΩ z z'
          · have hv' : preK i.val v (dilSum c z') := preK_trans hv (hpreΩ_dil z z' hpre)
            by_cases hb : dilSum c z' i = b
            · simp [hpre, hv', hb, mul_div_assoc]
            · simp [hpre, hb]
          · simp [hpre]
      · rw [ite_eq_right hv]
        symm
        refine sum_eq_zero fun z' _ => ?_
        split_ifs with h
        · exfalso
          exact hv (preK_trans h.1 (preK_symm (hpreΩ_dil z z' h.2.2)))
        · rfl
    rw [sum_filter]
    simp_rw [hstep1]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun z' _ => ?_
    by_cases hcond : preK i.val v (dilSum c z') ∧ dilSum c z' i = b
    · rw [ite_eq_left hcond]
      rcases eq_or_lt_of_le (prodW_nonneg hw0 z') with hz'0 | hz'pos
      · rw [← hz'0]
        exact sum_eq_zero fun z _ => by split_ifs <;> simp
      · have hPΩ'_pos : 0 < PΩ z' := by
          rw [← hPΩ_eq z']
          exact lt_of_lt_of_le hz'pos (single_le_sum (fun _ _ => prodW_nonneg hw0 _)
            (mem_filter.mpr ⟨mem_univ _, ⟨fun _ => preK_refl _ _, fun _ => preK_refl _ _⟩⟩))
        have hterm : ∀ z : Ω,
            (if preK i.val v (dilSum c z') ∧ dilSum c z' i = b ∧ preΩ z z'
              then prodW w z * (prodW w z' / PΩ z) else 0) =
            (if preΩ z' z then prodW w z else 0) * (prodW w z' / PΩ z') := by
          intro z
          by_cases hpre : preΩ z z'
          · have hsym : preΩ z' z := ⟨fun j => preK_symm (hpre.1 j), fun j => preK_symm (hpre.2 j)⟩
            rw [ite_eq_left ⟨hcond.1, hcond.2, hpre⟩, ite_eq_left hsym, hPΩ_congr z z' hpre]
          · have hsym : ¬ preΩ z' z := fun h => hpre ⟨fun j => preK_symm (h.1 j), fun j => preK_symm (h.2 j)⟩
            rw [ite_eq_right (by tauto), ite_eq_right hsym, zero_mul]
        simp_rw [hterm]
        rw [← sum_mul, ← sum_filter, hPΩ_eq z', mul_div_cancel₀ _ hPΩ'_pos.ne']
    · rw [ite_eq_right hcond]
      exact sum_eq_zero fun z _ => by simp [show ¬(preK i.val v (dilSum c z') ∧ dilSum c z' i = b ∧ preΩ z z') by tauto]
  rw [hlhs_swap]
  unfold pushLaw
  rw [← sum_biUnion]
  · congr 1; ext z'
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨dilSum c z', h, rfl⟩, fun ⟨a, ha, heq⟩ => heq ▸ ha⟩
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z' h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

private lemma kl_conditioning_le {p n r : ℕ} [Fact p.Prime]
    {w : (Fin n → ZMod p) → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1)
    (c : Fin r → ZMod p) (i : Fin n) :
    (∑ v : Fin n → ZMod p, pushLaw w c v *
      (Real.log (p : ℝ) + ∑ b : ZMod p, condLaw (pushLaw w c) i v b * Real.log (condLaw (pushLaw w c) i v b))) ≤
    ∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
      prodW w z * (Real.log (p : ℝ) + ∑ b : ZMod p, stepLaw w i c z b * Real.log (stepLaw w i c z b)) := by
  let Ω := (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)
  let ν := pushLaw w c
  have hν0 : ∀ v, 0 ≤ ν v := pushLaw_nonneg hw0 c
  have hν1 : (∑ v, ν v) = 1 := pushLaw_sum_one hw1 c
  have hW1 : (∑ z : Ω, prodW w z) = 1 := prodW_sum_one hw1
  have hlog_eq : (∑ v : Fin n → ZMod p, ν v * Real.log (p : ℝ)) =
      ∑ z : Ω, prodW w z * Real.log (p : ℝ) := by
    rw [← sum_mul, ← sum_mul, hν1, hW1]
  have hmain_b : ∀ b : ZMod p,
      (∑ v : Fin n → ZMod p, ν v * (condLaw ν i v b * Real.log (condLaw ν i v b))) ≤
      ∑ z : Ω, prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)) := by
    intro b
    have hIv_mass : ∀ v : Fin n → ZMod p,
        (∑ z ∈ Finset.univ.filter (fun z : Ω => preK i.val v (dilSum c z)), prodW w z) =
          preMass ν i.val v := by
      intro v
      unfold preMass ν pushLaw
      rw [← sum_biUnion]
      · congr 1; ext z; simp
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hpt_v : ∀ v : Fin n → ZMod p,
        ν v * (condLaw ν i v b * Real.log (condLaw ν i v b)) ≤
        ∑ z : Ω, if preK i.val v (dilSum c z) then
          (ν v / preMass ν i.val v) * (prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b))) else 0 := by
      intro v
      rcases eq_or_lt_of_le (hν0 v) with hv0 | hvpos
      · rw [← hv0]; simp
      · have hPm : 0 < preMass ν i.val v := preMass_pos_of_pos hν0 i.val hvpos
        let Iv := Finset.univ.filter (fun z : Ω => preK i.val v (dilSum c z))
        have hM_pos : 0 < ∑ z ∈ Iv, prodW w z := by rw [hIv_mass v]; exact hPm
        have hconv := convex_mul_log Iv (prodW w) (fun z => stepLaw w i c z b)
          (fun z _ => prodW_nonneg hw0 z) (fun z _ => stepLaw_nonneg hw0 i c z b) hM_pos
        dsimp only at hconv
        rw [hIv_mass v, sum_stepLaw_over_prefix hw0 i c v b] at hconv
        have hqbar_eq : (∑ y ∈ Finset.univ.filter (fun y => preK i.val v y ∧ y i = b), pushLaw w c y) /
            preMass ν i.val v = condLaw ν i v b := rfl
        rw [hqbar_eq] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv (div_nonneg hvpos.le hPm.le)
        rw [← mul_assoc, div_mul_cancel₀ _ hPm.ne', mul_sum, sum_filter] at hmul
        exact hmul
    calc
      (∑ v : Fin n → ZMod p, ν v * (condLaw ν i v b * Real.log (condLaw ν i v b)))
          ≤ ∑ v : Fin n → ZMod p, ∑ z : Ω,
              if preK i.val v (dilSum c z) then
                (ν v / preMass ν i.val v) * (prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)))
              else 0 := sum_le_sum fun v _ => hpt_v v
      _ = ∑ z : Ω, ∑ v : Fin n → ZMod p,
              if preK i.val v (dilSum c z) then
                (ν v / preMass ν i.val v) * (prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)))
              else 0 := sum_comm
      _ = ∑ z : Ω, prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)) := by
            refine sum_congr rfl fun z _ => ?_
            rcases eq_or_lt_of_le (prodW_nonneg hw0 z) with hz0 | hzpos
            · rw [← hz0, zero_mul]
              exact sum_eq_zero fun v _ => by split_ifs <;> simp
            · have hνSz : 0 < ν (dilSum c z) := by
                unfold ν pushLaw
                exact lt_of_lt_of_le hzpos (single_le_sum (fun _ _ => prodW_nonneg hw0 _)
                  (mem_filter.mpr ⟨mem_univ z, rfl⟩))
              have hPmSz : 0 < preMass ν i.val (dilSum c z) := preMass_pos_of_pos hν0 i.val hνSz
              have hrew : ∀ v : Fin n → ZMod p,
                  (if preK i.val v (dilSum c z) then
                    (ν v / preMass ν i.val v) * (prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)))
                  else 0) =
                  (if preK i.val (dilSum c z) v then ν v else 0) *
                    ((preMass ν i.val (dilSum c z))⁻¹ *
                      (prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)))) := by
                intro v
                by_cases h : preK i.val v (dilSum c z)
                · have hs : preK i.val (dilSum c z) v := preK_symm h
                  rw [ite_eq_left h, ite_eq_left hs, preMass_congr ν h, div_eq_mul_inv]
                  ring
                · have hs : ¬ preK i.val (dilSum c z) v := fun h' => h (preK_symm h')
                  rw [ite_eq_right h, ite_eq_right hs, zero_mul]
              simp_rw [hrew]
              rw [← sum_mul, ← sum_filter]
              change preMass ν i.val (dilSum c z) *
                ((preMass ν i.val (dilSum c z))⁻¹ *
                  (prodW w z * (stepLaw w i c z b * Real.log (stepLaw w i c z b)))) = _
              rw [← mul_assoc, mul_inv_cancel₀ hPmSz.ne', one_mul]
  have hsum_b := sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun b _ => hmain_b b)
  simp only [mul_add, sum_add_distrib]
  rw [hlog_eq]
  refine add_le_add le_rfl ?_
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := (Finset.univ : Finset Ω))]
  exact hsum_b

/-! ### Part 5: Fourier Transform of `stepLaw` & Scalar Averaging -/

private lemma ft1_stepLaw_norm_sq {p n r : ℕ} [Fact p.Prime]
    (w : (Fin n → ZMod p) → ℝ) (i : Fin n) (c : Fin r → ZMod p)
    (z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) (u : ZMod p) :
    ‖ft1 (stepLaw w i c z) u‖ ^ 2 =
      (∏ j : Fin r, ‖ft1 (condLaw w i (z.1 j)) (c j * u)‖ ^ 2) *
      (∏ j : Fin r, ‖ft1 (condLaw w i (z.2 j)) (c j * u)‖ ^ 2) := by
  have hft : ft1 (stepLaw w i c z) u =
      (∏ j : Fin r, ft1 (condLaw w i (z.1 j)) (c j * u)) *
      (∏ j : Fin r, ft1 (condLaw w i (z.2 j)) (-(c j * u))) := by
    unfold ft1 stepLaw
    have hmap_sum : ∀ (s : Finset (Fin r)) (g : Fin r → ZMod p),
        (ZMod.stdAddChar (∑ j ∈ s, g j) : ℂ) = ∏ j ∈ s, (ZMod.stdAddChar (g j) : ℂ) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert a t ha ih =>
        rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
    calc
      _ = ∑ b : ZMod p, ∑ t ∈ Finset.univ.filter (fun t : (Fin r → ZMod p) × (Fin r → ZMod p) =>
              (∑ j : Fin r, c j * (t.1 j - t.2 j)) = b),
            ((∏ j : Fin r, (condLaw w i (z.1 j) (t.1 j) : ℂ)) *
             (∏ j : Fin r, (condLaw w i (z.2 j) (t.2 j) : ℂ))) *
            ZMod.stdAddChar (-(u * ∑ j : Fin r, c j * (t.1 j - t.2 j))) := by
              refine sum_congr rfl fun b _ => ?_
              push_cast
              rw [sum_mul]
              refine sum_congr rfl fun t ht => ?_
              rw [(mem_filter.mp ht).2]
      _ = ∑ t : (Fin r → ZMod p) × (Fin r → ZMod p),
            ((∏ j : Fin r, (condLaw w i (z.1 j) (t.1 j) : ℂ)) *
             (∏ j : Fin r, (condLaw w i (z.2 j) (t.2 j) : ℂ))) *
            ZMod.stdAddChar (-(u * ∑ j : Fin r, c j * (t.1 j - t.2 j))) := by
              rw [← sum_biUnion]
              · congr 1; ext t; simp
              · intro b₁ _ b₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro t ht₁ ht₂
                exact hne ((mem_filter.mp ht₁).2.symm.trans (mem_filter.mp ht₂).2)
      _ = ∑ t : (Fin r → ZMod p) × (Fin r → ZMod p),
            (∏ j : Fin r, (condLaw w i (z.1 j) (t.1 j) : ℂ) * ZMod.stdAddChar (-(c j * u * t.1 j))) *
            (∏ j : Fin r, (condLaw w i (z.2 j) (t.2 j) : ℂ) * ZMod.stdAddChar (-(-(c j * u) * t.2 j))) := by
              refine sum_congr rfl fun t _ => ?_
              have hchar : (ZMod.stdAddChar (-(u * ∑ j : Fin r, c j * (t.1 j - t.2 j))) : ℂ) =
                  (∏ j : Fin r, (ZMod.stdAddChar (-(c j * u * t.1 j)) : ℂ)) *
                  (∏ j : Fin r, (ZMod.stdAddChar (-(-(c j * u) * t.2 j)) : ℂ)) := by
                rw [← hmap_sum, ← hmap_sum, ← AddChar.map_add_eq_mul]
                congr 1
                rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
                refine sum_congr rfl fun j _ => by ring
              rw [hchar, prod_mul_distrib, prod_mul_distrib]; ring
      _ = (∏ j : Fin r, ∑ b : ZMod p, (condLaw w i (z.1 j) b : ℂ) * ZMod.stdAddChar (-(c j * u * b))) *
          (∏ j : Fin r, ∑ b : ZMod p, (condLaw w i (z.2 j) b : ℂ) * ZMod.stdAddChar (-(-(c j * u) * b))) := by
              rw [Fintype.sum_prod_type]
              simp_rw [← mul_sum]
              have hps1 : (∑ f : Fin r → ZMod p,
                    ∏ j : Fin r, (condLaw w i (z.1 j) (f j) : ℂ) * ZMod.stdAddChar (-(c j * u * f j))) =
                  ∏ j : Fin r, ∑ b : ZMod p, (condLaw w i (z.1 j) b : ℂ) * ZMod.stdAddChar (-(c j * u * b)) :=
                (Fintype.prod_sum (fun (j : Fin r) (b : ZMod p) =>
                  (condLaw w i (z.1 j) b : ℂ) * ZMod.stdAddChar (-(c j * u * b)))).symm
              have hps2 : (∑ g : Fin r → ZMod p,
                    ∏ j : Fin r, (condLaw w i (z.2 j) (g j) : ℂ) * ZMod.stdAddChar (-(-(c j * u) * g j))) =
                  ∏ j : Fin r, ∑ b : ZMod p, (condLaw w i (z.2 j) b : ℂ) * ZMod.stdAddChar (-(-(c j * u) * b)) :=
                (Fintype.prod_sum (fun (j : Fin r) (b : ZMod p) =>
                  (condLaw w i (z.2 j) b : ℂ) * ZMod.stdAddChar (-(-(c j * u) * b)))).symm
              rw [← sum_mul, hps1, hps2]
  rw [hft, norm_mul, norm_prod, norm_prod, mul_pow, ← prod_pow, ← prod_pow]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  rw [ft1_neg_norm]

private lemma scalar_avg_step {p n r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {w : (Fin n → ZMod p) → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1) (i : Fin n) :
    let T := (Finset.univ : Finset (ZMod p)).erase 0
    let Cset := Fintype.piFinset (fun _ : Fin r => T)
    let Γi := ∑ x : Fin n → ZMod p, w x * ((p * (∑ b, (condLaw w i x b) ^ 2) - 1) / ((p : ℝ) - 1))
    (∑ c ∈ Cset, ∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * (Real.log (p : ℝ) + ∑ b : ZMod p, stepLaw w i c z b * Real.log (stepLaw w i c z b))) ≤
      ((p : ℝ) - 1) ^ r * (((p : ℝ) - 1) * Γi ^ r) := by
  intro T Cset Γi
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hTcard : (T.card : ℝ) = (p : ℝ) - 1 := by
    have : T.card = p - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [this, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  -- Bound each c via `kl_le_chi2_zmod` and `parseval1`
  have hsingle_c : ∀ c : Fin r → ZMod p,
      (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * (Real.log (p : ℝ) + ∑ b : ZMod p, stepLaw w i c z b * Real.log (stepLaw w i c z b))) ≤
      ∑ u ∈ T, ∏ j : Fin r, (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) := by
    intro c
    have hpt_z : ∀ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * (Real.log (p : ℝ) + ∑ b : ZMod p, stepLaw w i c z b * Real.log (stepLaw w i c z b)) ≤
        prodW w z * ∑ u ∈ T, ‖ft1 (stepLaw w i c z) u‖ ^ 2 := by
      intro z
      rcases eq_or_lt_of_le (prodW_nonneg hw0 z) with hz0 | hzpos
      · rw [← hz0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hzpos.le
        have hsum1 := stepLaw_sum_one hw0 i c z hzpos
        rw [parseval1 (stepLaw w i c z) hsum1]
        exact kl_le_chi2_zmod (stepLaw w i c z) (stepLaw_nonneg hw0 i c z) hsum1
    have hsum_z :
        (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
          prodW w z * ∑ u ∈ T, ‖ft1 (stepLaw w i c z) u‖ ^ 2) =
        ∑ u ∈ T, ∏ j : Fin r, (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) ^ 2 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      simp_rw [ft1_stepLaw_norm_sq, prodW]
      have hre : ∀ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
          (∏ j : Fin r, w (z.1 j)) * (∏ j : Fin r, w (z.2 j)) *
          ((∏ j : Fin r, ‖ft1 (condLaw w i (z.1 j)) (c j * u)‖ ^ 2) *
           (∏ j : Fin r, ‖ft1 (condLaw w i (z.2 j)) (c j * u)‖ ^ 2)) =
          (∏ j : Fin r, w (z.1 j) * ‖ft1 (condLaw w i (z.1 j)) (c j * u)‖ ^ 2) *
          (∏ j : Fin r, w (z.2 j) * ‖ft1 (condLaw w i (z.2 j)) (c j * u)‖ ^ 2) := by
        intro z; rw [prod_mul_distrib, prod_mul_distrib]; ring
      simp_rw [hre]
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum]
      have hps : (∑ f : Fin r → Fin n → ZMod p,
            ∏ j : Fin r, w (f j) * ‖ft1 (condLaw w i (f j)) (c j * u)‖ ^ 2) =
          ∏ j : Fin r, ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2 :=
        (Fintype.prod_sum (fun (j : Fin r) (x : Fin n → ZMod p) =>
          w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2)).symm
      rw [← sum_mul, hps, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => (sq _).symm
    have hsq_le : ∀ (u : ZMod p) (j : Fin r),
        (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) ^ 2 ≤
          ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2 := by
      intro u j
      have h0 : 0 ≤ ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2 :=
        sum_nonneg fun x _ => mul_nonneg (hw0 x) (sq_nonneg _)
      have h1 : (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) ≤ 1 := by
        calc
          (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2)
              ≤ ∑ x : Fin n → ZMod p, w x := by
                refine sum_le_sum fun x _ => ?_
                rcases eq_or_lt_of_le (hw0 x) with hx0 | hxpos
                · rw [← hx0, zero_mul]
                · have hle1 := ft1_norm_le_one (condLaw w i x) (condLaw_nonneg hw0 i x)
                    (condLaw_sum_one i x (preMass_pos_of_pos hw0 i.val hxpos)) (c j * u)
                  have hsq1 : ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ft1 (condLaw w i x) (c j * u))]
                  nlinarith
          _ = 1 := hw1
      nlinarith
    calc
      (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
          prodW w z * (Real.log (p : ℝ) + ∑ b : ZMod p, stepLaw w i c z b * Real.log (stepLaw w i c z b)))
          ≤ ∑ z, prodW w z * ∑ u ∈ T, ‖ft1 (stepLaw w i c z) u‖ ^ 2 := sum_le_sum fun z _ => hpt_z z
      _ = ∑ u ∈ T, ∏ j : Fin r, (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) ^ 2 := hsum_z
      _ ≤ ∑ u ∈ T, ∏ j : Fin r, (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) := by
          refine sum_le_sum fun u _ => ?_
          have hprod_le : ∀ (s : Finset (Fin r)) (f g : Fin r → ℝ),
              (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
            intro s f g hf0 hfg
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [prod_insert ha, prod_insert ha]
              exact mul_le_mul (hfg a (mem_insert_self a t))
                (ih (fun j hj => hf0 j (mem_insert_of_mem hj)) (fun j hj => hfg j (mem_insert_of_mem hj)))
                (prod_nonneg fun j hj => hf0 j (mem_insert_of_mem hj))
                ((hf0 a (mem_insert_self a t)).trans (hfg a (mem_insert_self a t)))
          exact hprod_le Finset.univ _ _ (fun _ _ => sq_nonneg _) (fun j _ => hsq_le u j)
  -- Sum over `c ∈ Cset` and exchange with `u ∈ T`
  have hsum_T : ∀ u ∈ T,
      (∑ s ∈ T, ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (s * u)‖ ^ 2) =
        ((p : ℝ) - 1) * Γi := by
    intro u hu
    have hu0 : u ≠ 0 := (mem_erase.mp hu).1
    have hbij : (∑ s ∈ T, ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (s * u)‖ ^ 2) =
        ∑ t ∈ T, ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) t‖ ^ 2 := by
      refine Finset.sum_bij (fun s _ => s * u) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s hs
        exact mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp hs).1 hu0, mem_univ _⟩
      · intro s₁ _ s₂ _ h
        exact mul_right_cancel₀ hu0 h
      · intro t ht
        refine ⟨t * u⁻¹, mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp ht).1 (inv_ne_zero hu0), mem_univ _⟩, ?_⟩
        rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
    rw [hbij, sum_comm]
    simp only [Γi, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rcases eq_or_lt_of_le (hw0 x) with hx0 | hxpos
    · rw [← hx0]; simp
    · rw [← mul_sum, parseval1 (condLaw w i x) (condLaw_sum_one i x (preMass_pos_of_pos hw0 i.val hxpos))]
      rw [← mul_sum]
      field_simp [hp1_pos.ne']
  calc
    (∑ c ∈ Cset, ∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * (Real.log (p : ℝ) + ∑ b : ZMod p, stepLaw w i c z b * Real.log (stepLaw w i c z b)))
        ≤ ∑ c ∈ Cset, ∑ u ∈ T, ∏ j : Fin r,
            (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) :=
          sum_le_sum fun c _ => hsingle_c c
    _ = ∑ u ∈ T, ∑ c ∈ Cset, ∏ j : Fin r,
            (∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (c j * u)‖ ^ 2) := sum_comm
    _ = ∑ u ∈ T, ∏ _j : Fin r,
            (∑ s ∈ T, ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (s * u)‖ ^ 2) := by
          refine sum_congr rfl fun u _ => ?_
          exact Finset.sum_prod_piFinset T
            (fun (_j : Fin r) (s : ZMod p) => ∑ x : Fin n → ZMod p, w x * ‖ft1 (condLaw w i x) (s * u)‖ ^ 2)
    _ = ∑ _u ∈ T, (((p : ℝ) - 1) * Γi) ^ r := by
          refine sum_congr rfl fun u hu => ?_
          rw [prod_congr rfl (fun _ _ => hsum_T u hu), prod_const, card_univ, Fintype.card_fin]
    _ = ((p : ℝ) - 1) ^ r * (((p : ℝ) - 1) * Γi ^ r) := by
          rw [sum_const, nsmul_eq_mul, hTcard, mul_pow]; ring

/-! ### Part 6: Product Entropy Identity & Heavy-Tuple Truncation -/

private lemma prodW_entropy {p n r : ℕ} [Fact p.Prime]
    {w : (Fin n → ZMod p) → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1) :
    let N : ℝ := (p : ℝ) ^ n
    Real.log (N ^ (2 * r)) +
      (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p), prodW w z * Real.log (prodW w z)) =
      2 * (r : ℝ) * (Real.log N + ∑ x : Fin n → ZMod p, w x * Real.log (w x)) := by
  intro N
  have hlog_prod : ∀ (f : Fin r → Fin n → ZMod p), (∀ j, 0 < w (f j)) →
      Real.log (∏ j : Fin r, w (f j)) = ∑ j : Fin r, Real.log (w (f j)) :=
    fun f hf => Real.log_prod fun j _ => (hf j).ne'
  have hsum_single1 : ∀ j₀ : Fin r,
      (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * Real.log (w (z.1 j₀))) = ∑ x : Fin n → ZMod p, w x * Real.log (w x) := by
    intro j₀
    unfold prodW
    rw [Fintype.sum_prod_type]
    have h2 : (∑ g : Fin r → Fin n → ZMod p, ∏ j : Fin r, w (g j)) = 1 := by
      rw [← Fintype.prod_sum]; simp [hw1]
    have hsplit : (∑ f : Fin r → Fin n → ZMod p, ∑ g : Fin r → Fin n → ZMod p,
        (∏ j : Fin r, w (f j)) * (∏ j : Fin r, w (g j)) * Real.log (w (f j₀))) =
        ∑ f : Fin r → Fin n → ZMod p, (∏ j : Fin r, w (f j)) * Real.log (w (f j₀)) := by
      refine sum_congr rfl fun f _ => ?_
      have hre : ∀ g : Fin r → Fin n → ZMod p,
          (∏ j : Fin r, w (f j)) * (∏ j : Fin r, w (g j)) * Real.log (w (f j₀)) =
          ((∏ j : Fin r, w (f j)) * Real.log (w (f j₀))) * (∏ j : Fin r, w (g j)) := fun _ => by ring
      simp_rw [hre, ← mul_sum, h2, mul_one]
    rw [hsplit]
    let e := Equiv.piSplitAt j₀ (fun _ : Fin r => Fin n → ZMod p)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have hprod_split : ∀ rest : {j : Fin r // j ≠ j₀} → Fin n → ZMod p,
        (∏ j : Fin r, w (e.symm (x, rest) j)) * Real.log (w (e.symm (x, rest) j₀)) =
        (w x * Real.log (w x)) * (∏ j : {j : Fin r // j ≠ j₀}, w (rest j)) := by
      intro rest
      have he0 : e.symm (x, rest) j₀ = x := congrArg Prod.fst (e.apply_symm_apply (x, rest))
      have he_ne : ∀ j : {j : Fin r // j ≠ j₀}, e.symm (x, rest) j.1 = rest j := fun j =>
        congrFun (congrArg Prod.snd (e.apply_symm_apply (x, rest))) j
      rw [he0, ← mul_prod_erase Finset.univ (fun j => w (e.symm (x, rest) j)) (mem_univ j₀), he0]
      have herase : (∏ j ∈ Finset.univ.erase j₀, w (e.symm (x, rest) j)) =
          ∏ j : {j : Fin r // j ≠ j₀}, w (rest j) := by
        refine Finset.prod_bij (fun j hj => ⟨j, (mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, mem_erase.mpr ⟨j.2, mem_univ _⟩, rfl⟩
        · intro j hj; exact congrArg w (he_ne ⟨j, (mem_erase.mp hj).1⟩)
      rw [herase]; ring
    simp_rw [hprod_split, ← mul_sum, ← Fintype.prod_sum, hw1, prod_const_one, mul_one]
  have hsum_single2 : ∀ j₀ : Fin r,
      (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * Real.log (w (z.2 j₀))) = ∑ x : Fin n → ZMod p, w x * Real.log (w x) := by
    intro j₀
    rw [← Equiv.sum_comp (Equiv.prodComm _ _)]
    have : ∀ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w (Equiv.prodComm _ _ z) * Real.log (w ((Equiv.prodComm _ _ z).2 j₀)) =
        prodW w z * Real.log (w (z.1 j₀)) := fun z => by
      simp [prodW, mul_comm]
    simp_rw [this]
    exact hsum_single1 j₀
  have hsum_log : (∑ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * Real.log (prodW w z)) =
      2 * (r : ℝ) * ∑ x : Fin n → ZMod p, w x * Real.log (w x) := by
    have hpt : ∀ z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
        prodW w z * Real.log (prodW w z) =
        (∑ j : Fin r, prodW w z * Real.log (w (z.1 j))) +
        (∑ j : Fin r, prodW w z * Real.log (w (z.2 j))) := by
      intro z
      rcases eq_or_lt_of_le (prodW_nonneg hw0 z) with hz0 | hzpos
      · rw [← hz0]; simp
      · have hpos1 : ∀ j, 0 < w (z.1 j) := fun j => by
          by_contra hle
          have h0 : w (z.1 j) = 0 := le_antisymm (not_lt.mp hle) (hw0 _)
          have hp0 : (∏ k : Fin r, w (z.1 k)) = 0 :=
            prod_eq_zero (f := fun k => w (z.1 k)) (mem_univ j) h0
          simp [prodW, hp0] at hzpos
        have hpos2 : ∀ j, 0 < w (z.2 j) := fun j => by
          by_contra hle
          have h0 : w (z.2 j) = 0 := le_antisymm (not_lt.mp hle) (hw0 _)
          have hp0 : (∏ k : Fin r, w (z.2 k)) = 0 :=
            prod_eq_zero (f := fun k => w (z.2 k)) (mem_univ j) h0
          simp [prodW, hp0] at hzpos
        have hp1 : 0 < ∏ j : Fin r, w (z.1 j) := prod_pos fun j _ => hpos1 j
        have hp2 : 0 < ∏ j : Fin r, w (z.2 j) := prod_pos fun j _ => hpos2 j
        rw [prodW, Real.log_mul hp1.ne' hp2.ne', hlog_prod z.1 hpos1, hlog_prod z.2 hpos2,
          mul_add, mul_sum, mul_sum]
    simp_rw [hpt, sum_add_distrib]
    rw [sum_comm, sum_comm (t := (Finset.univ : Finset (Fin r)))]
    simp_rw [hsum_single1, hsum_single2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_log, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma heavy_tuples_bound {p n r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hr1 : 1 ≤ r)
    {B l : ℝ} (hB : 0 < B) (hl : Real.log 2 ≤ l)
    {w : (Fin n → ZMod p) → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1)
    (hent : Real.log ((p : ℝ) ^ n) + ∑ x : Fin n → ZMod p, w x * Real.log (w x) ≤
      B * l * Real.log (p : ℝ)) :
    let N : ℝ := (p : ℝ) ^ n
    let M : ℝ := 64 * B + 4
    let Hbad := Finset.univ.filter (fun z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p) =>
      (p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r) < prodW w z)
    (∑ z ∈ Hbad, prodW w z) ≤ 1 / 16 := by
  intro N M Hbad
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hN_pos : (0 : ℝ) < N := pow_pos hp_pos n
  have hN2r_pos : (0 : ℝ) < N ^ (2 * r) := pow_pos hN_pos (2 * r)
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
    have he5 : Real.exp 1 < (p : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he5
    rwa [Real.log_exp] at this
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) he4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hl_gt : (1 / 2 : ℝ) < l := by linarith
  have hrl_gt : (1 / 2 : ℝ) < (r : ℝ) * l := by nlinarith
  have hrlp : (1 / 2 : ℝ) < (r : ℝ) * l * Real.log (p : ℝ) := by nlinarith
  have hMhalf : 1 < (M / 2) * (r : ℝ) * l * Real.log (p : ℝ) := by
    have hM4 : 4 < M := by simp only [M]; linarith
    nlinarith
  let Ω := (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p)
  have hcardΩ : (Fintype.card Ω : ℝ) = N ^ (2 * r) := by
    simp [Ω, N, Fintype.card_prod, ZMod.card, ← pow_mul, two_mul, pow_add]
  have hW1 : (∑ z : Ω, prodW w z) = 1 := prodW_sum_one hw1
  have hkl_sum : (∑ z : Ω, (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
        N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r)) =
      2 * (r : ℝ) * (Real.log N + ∑ x : Fin n → ZMod p, w x * Real.log (w x)) := by
    have hpt : ∀ z : Ω,
        (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
          N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r) =
        prodW w z * Real.log (N ^ (2 * r)) + prodW w z * Real.log (prodW w z) -
          prodW w z + (N ^ (2 * r))⁻¹ := by
      intro z
      rcases eq_or_lt_of_le (prodW_nonneg hw0 z) with hz0 | hzpos
      · rw [← hz0]; simp [div_eq_mul_inv]
      · rw [Real.log_mul hN2r_pos.ne' hzpos.ne']
        field_simp [hN2r_pos.ne']
    simp_rw [hpt]
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hW1, one_mul,
      sum_const, card_univ, nsmul_eq_mul, hcardΩ, mul_inv_cancel₀ hN2r_pos.ne', sub_add_cancel]
    exact prodW_entropy hw0 hw1
  have hterm_nn : ∀ z : Ω,
      0 ≤ (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
            N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r) := fun z =>
    div_nonneg (kl_term_nonneg (mul_nonneg hN2r_pos.le (prodW_nonneg hw0 z))) hN2r_pos.le
  have hterm_bad : ∀ z ∈ Hbad,
      prodW w z * ((M / 2) * (r : ℝ) * l * Real.log (p : ℝ)) ≤
        (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
          N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r) := by
    intro z hz
    have hgt : (p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r) < prodW w z := (mem_filter.mp hz).2
    have hUgt : (p : ℝ) ^ (M * (r : ℝ) * l) < N ^ (2 * r) * prodW w z := by
      rw [div_lt_iff₀ hN2r_pos] at hgt
      linarith
    have hlogU : M * (r : ℝ) * l * Real.log (p : ℝ) < Real.log (N ^ (2 * r) * prodW w z) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hp_pos _) hUgt
      rwa [Real.log_rpow hp_pos] at h1
    have hWpos : 0 < prodW w z := lt_trans (div_pos (Real.rpow_pos_of_pos hp_pos _) hN2r_pos) hgt
    have hdiv_ge : prodW w z * (Real.log (N ^ (2 * r) * prodW w z) - 1) ≤
        (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
          N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r) := by
      rw [le_div_iff₀ hN2r_pos]
      have : prodW w z * (Real.log (N ^ (2 * r) * prodW w z) - 1) * N ^ (2 * r) =
          N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) - N ^ (2 * r) * prodW w z := by ring
      linarith
    have hlog_sub : (M / 2) * (r : ℝ) * l * Real.log (p : ℝ) ≤
        Real.log (N ^ (2 * r) * prodW w z) - 1 := by linarith
    exact (mul_le_mul_of_nonneg_left hlog_sub hWpos.le).trans hdiv_ge
  have hbound : (∑ z ∈ Hbad, prodW w z) * ((M / 2) * (r : ℝ) * l * Real.log (p : ℝ)) ≤
      2 * B * (r : ℝ) * l * Real.log (p : ℝ) := by
    calc
      (∑ z ∈ Hbad, prodW w z) * ((M / 2) * (r : ℝ) * l * Real.log (p : ℝ))
          = ∑ z ∈ Hbad, prodW w z * ((M / 2) * (r : ℝ) * l * Real.log (p : ℝ)) := by rw [sum_mul]
      _ ≤ ∑ z ∈ Hbad, (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
            N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r) := sum_le_sum hterm_bad
      _ ≤ ∑ z : Ω, (N ^ (2 * r) * prodW w z * Real.log (N ^ (2 * r) * prodW w z) -
            N ^ (2 * r) * prodW w z + 1) / N ^ (2 * r) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hterm_nn z)
      _ = 2 * (r : ℝ) * (Real.log N + ∑ x : Fin n → ZMod p, w x * Real.log (w x)) := hkl_sum
      _ ≤ 2 * (r : ℝ) * (B * l * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hent (by positivity)
      _ = 2 * B * (r : ℝ) * l * Real.log (p : ℝ) := by ring
  have hden_pos : 0 < (M / 2) * (r : ℝ) * l * Real.log (p : ℝ) := by linarith
  have hdiv : (∑ z ∈ Hbad, prodW w z) ≤ 4 * B / M := by
    rw [le_div_iff₀ (show 0 < M by simp only [M]; linarith)]
    have hmul : (∑ z ∈ Hbad, prodW w z) * M * ((r : ℝ) * l * Real.log (p : ℝ)) ≤
        4 * B * ((r : ℝ) * l * Real.log (p : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul (by linarith)
  have h4BM : 4 * B / M ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (show 0 < M by simp only [M]; linarith) (by norm_num)]
    simp only [M]; linarith
  exact hdiv.trans h4BM

private lemma good_target_cnt_ge {p n r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hr1 : 1 ≤ r)
    {B l : ℝ} (hl : Real.log 2 ≤ l)
    (D : Finset (Fin n → ZMod p)) (w : (Fin n → ZMod p) → ℝ)
    (hwD : ∀ x, x ∉ D → w x = 0)
    (c : Fin r → ZMod p) (v : Fin n → ZMod p)
    (hv1 : 3 / (4 * (p : ℝ) ^ n) ≤ pushLaw w c v)
    (hv2 : (∑ z ∈ (Finset.univ.filter fun z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p) =>
        (p : ℝ) ^ ((64 * B + 4) * (r : ℝ) * l) / ((p : ℝ) ^ n) ^ (2 * r) < prodW w z).filter
        (fun z => dilSum c z = v), prodW w z) ≤ 1 / (2 * (p : ℝ) ^ n)) :
    (p : ℝ) ^ (-((64 * B + 7) * (r : ℝ) * l)) * ((p : ℝ) ^ n) ^ (2 * r - 1) ≤
      ((Finset.univ.filter fun z : (Fin r → Fin n → ZMod p) × (Fin r → Fin n → ZMod p) =>
        (∀ i, z.1 i ∈ D ∧ z.2 i ∈ D) ∧ (∑ i, c i • (z.1 i - z.2 i)) = v).card : ℝ) := by
  let V := Fin n → ZMod p
  let N : ℝ := (p : ℝ) ^ n
  let M : ℝ := 64 * B + 4
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hN_pos : (0 : ℝ) < N := pow_pos hp_pos n
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) he4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  let Hbad : Finset ((Fin r → V) × (Fin r → V)) :=
    Finset.univ.filter fun z => (p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r) < prodW w z
  let Sv := Finset.univ.filter (fun z : (Fin r → V) × (Fin r → V) => dilSum c z = v)
  let Sv_good := Sv \ Hbad
  have hdiff : pushLaw w c v - (∑ z ∈ Hbad.filter (fun z => dilSum c z = v), prodW w z) =
      ∑ z ∈ Sv_good, prodW w z := by
    have hsub : Hbad.filter (fun z => dilSum c z = v) ⊆ Sv := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2⟩
    have hEq : Sv \ (Hbad.filter (fun z => dilSum c z = v)) = Sv_good := by
      ext z; simp [Sv_good, Sv]; tauto
    have hadd := sum_sdiff hsub (f := prodW w)
    rw [hEq] at hadd
    unfold pushLaw
    linarith
  have hlow : 1 / (4 * N) ≤ ∑ z ∈ Sv_good, prodW w z := by
    rw [← hdiff]
    have hsub : 3 / (4 * N) - 1 / (2 * N) = 1 / (4 * N) := by field_simp [hN_pos.ne']; ring
    linarith only [hv1, hv2, hsub]
  let OkSet := Finset.univ.filter (fun z : (Fin r → V) × (Fin r → V) =>
    (∀ i, z.1 i ∈ D ∧ z.2 i ∈ D) ∧ (∑ i, c i • (z.1 i - z.2 i)) = v)
  have hupper : (∑ z ∈ Sv_good, prodW w z) ≤
      (OkSet.card : ℝ) * ((p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r)) := by
    have hsupp : (∑ z ∈ Sv_good, prodW w z) = ∑ z ∈ Sv_good ∩ OkSet, prodW w z := by
      symm
      refine sum_subset inter_subset_left fun z hz hnot => ?_
      have hSv : dilSum c z = v := (mem_filter.mp (mem_sdiff.mp hz).1).2
      have hnotD : ¬ (∀ i, z.1 i ∈ D ∧ z.2 i ∈ D) := by
        intro hD
        exact hnot (mem_inter.mpr ⟨hz, mem_filter.mpr ⟨mem_univ z, hD, hSv⟩⟩)
      push Not at hnotD
      obtain ⟨j₀, hj₀⟩ := hnotD
      by_cases h1 : z.1 j₀ ∈ D
      · have hp0 : (∏ j : Fin r, w (z.2 j)) = 0 :=
          prod_eq_zero (f := fun j => w (z.2 j)) (mem_univ j₀) (hwD _ (hj₀ h1))
        simp [prodW, hp0]
      · have hp0 : (∏ j : Fin r, w (z.1 j)) = 0 :=
          prod_eq_zero (f := fun j => w (z.1 j)) (mem_univ j₀) (hwD _ h1)
        simp [prodW, hp0]
    rw [hsupp]
    calc
      (∑ z ∈ Sv_good ∩ OkSet, prodW w z)
          ≤ ∑ _z ∈ Sv_good ∩ OkSet, ((p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r)) := by
            refine sum_le_sum fun z hz => ?_
            have hnotH : z ∉ Hbad := (mem_sdiff.mp (mem_inter.mp hz).1).2
            simpa [Hbad] using hnotH
      _ = ((Sv_good ∩ OkSet).card : ℝ) * ((p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (OkSet.card : ℝ) * ((p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r)) := by
            have hc : ((Sv_good ∩ OkSet).card : ℝ) ≤ (OkSet.card : ℝ) := by
              exact_mod_cast card_le_card inter_subset_right
            exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h4le : (4 : ℝ) ≤ (p : ℝ) ^ (3 * (r : ℝ) * l) := by
    have hexp : (1 : ℝ) ≤ 3 * (r : ℝ) * l := by
      have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    calc
      (4 : ℝ) ≤ (p : ℝ) := by linarith
      _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (3 * (r : ℝ) * l) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hN_pow : N ^ (2 * r) = N * N ^ (2 * r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * r), pow_succ']
  have hcnt_ge : (1 / 4 : ℝ) * (p : ℝ) ^ (-(M * (r : ℝ) * l)) * N ^ (2 * r - 1) ≤ (OkSet.card : ℝ) := by
    have hcomb := hlow.trans hupper
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (show 0 ≤ N ^ (2 * r) * (p : ℝ) ^ (-(M * (r : ℝ) * l)) by positivity)
    have hlhs_s : 1 / (4 * N) * (N ^ (2 * r) * (p : ℝ) ^ (-(M * (r : ℝ) * l))) =
        (1 / 4 : ℝ) * (p : ℝ) ^ (-(M * (r : ℝ) * l)) * N ^ (2 * r - 1) := by
      rw [hN_pow]; field_simp [hN_pos.ne']
    have hrhs_s : (OkSet.card : ℝ) * ((p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r)) *
        (N ^ (2 * r) * (p : ℝ) ^ (-(M * (r : ℝ) * l))) = (OkSet.card : ℝ) := by
      rw [Real.rpow_neg hp_pos.le]
      field_simp [(pow_pos hN_pos (2 * r)).ne', (Real.rpow_pos_of_pos hp_pos _).ne']
    linarith only [hmul, hlhs_s, hrhs_s]
  have hK_step : (p : ℝ) ^ (-((64 * B + 7) * (r : ℝ) * l)) ≤
      (1 / 4 : ℝ) * (p : ℝ) ^ (-(M * (r : ℝ) * l)) := by
    have hsplit : (p : ℝ) ^ (-((64 * B + 7) * (r : ℝ) * l)) =
        ((p : ℝ) ^ (3 * (r : ℝ) * l))⁻¹ * (p : ℝ) ^ (-(M * (r : ℝ) * l)) := by
      rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1; simp only [M]; ring
    rw [hsplit]
    have hinv : ((p : ℝ) ^ (3 * (r : ℝ) * l))⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h4le
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  exact (mul_le_mul_of_nonneg_right hK_step (by positivity)).trans hcnt_ge

end

end U4AdaptiveAux

theorem Conjectures.BenGreen.U4Adaptive : (
by
  classical
  exact
    ∀ B : ℝ, 0 < B →
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let cnt := fun (r : ℕ) (D : Finset V) (c : Fin r → ZMod p) (v : V) =>
      let ok := fun z : (Fin r → V) × (Fin r → V) =>
        (∀ i, z.1 i ∈ D ∧ z.2 i ∈ D) ∧ (∑ i, c i • (z.1 i - z.2 i)) = v
      ((Finset.univ.filter ok).card : ℝ)
    let pre := fun (i : Fin n) (x y : V) => ∀ j : Fin n, j < i → x j = y j
    let child := fun (E : Finset V) (i : Fin n) (x : V) => (E.filter (pre i x)).image (fun y => y i)
    ∀ l ε : ℝ, Real.log 2 ≤ l → 0 < ε → ε ≤ 1 →
    ∀ (D : Finset V) (w : V → ℝ), (∀ x, 0 ≤ w x) → (∀ x, x ∉ D → w x = 0) → (∑ x, w x) = 1 →
    Real.log N + (∑ x, w x * Real.log (w x)) ≤ B * l * Real.log p →
    let μ := fun (i : Fin n) (x : V) (b : ZMod p) =>
     (∑ y ∈ Finset.univ.filter (fun y => pre i x y ∧ y i = b), w y) / (∑ y ∈ Finset.univ.filter (pre i x), w y)
    (∀ i, (∑ x, w x * ((p * (∑ b, (μ i x b)^2) - 1) / ((p : ℝ) - 1))) ≤ (p : ℝ)^(-ε)) →
    let r := 1 + ⌈Real.log (6144*p*(1+B*l*Real.log p)) / (ε * Real.log p)⌉₊
    ∃ c : Fin r → ZMod p, (∀ i, c i ≠ 0) ∧
      3 * N / 4 < ((Finset.univ.filter (fun v =>
        (p : ℝ)^(-(K*r*l)) * N^(2*r-1) ≤ cnt r D c v)).card : ℝ)) := by
  intro B hB
  refine ⟨64 * B + 7, by linarith, ?_⟩
  intro p hp_inst hp5 n V N cnt pre _child l ε hl hε hε1 D w hw0 hwD hw1 hent μ hbias r
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
    have he5 : Real.exp 1 < (p : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he5
    rwa [Real.log_exp] at this
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) he4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  have hl_pos : 0 < l := by linarith
  have hN_pos : 0 < N := pow_pos hp_pos n
  have hr1 : 1 ≤ r := by simp [r]
  -- Match `μ` with `U4AdaptiveAux.condLaw w`
  have hμ_eq : ∀ i x b, μ i x b = U4AdaptiveAux.condLaw w i x b := by
    intro i x b
    unfold μ U4AdaptiveAux.condLaw U4AdaptiveAux.preMass
    congr 1
    · congr 1; ext y; simp [pre, U4AdaptiveAux.preK]
    · congr 1; ext y; simp [pre, U4AdaptiveAux.preK]
  let Γ : Fin n → ℝ := fun i =>
    ∑ x : V, w x * ((p * (∑ b, (U4AdaptiveAux.condLaw w i x b) ^ 2) - 1) / ((p : ℝ) - 1))
  have hΓ_nn : ∀ i : Fin n, 0 ≤ Γ i := by
    intro i
    refine sum_nonneg fun x _ => ?_
    rcases eq_or_lt_of_le (hw0 x) with hx0 | hxpos
    · rw [← hx0, zero_mul]
    · refine mul_nonneg hxpos.le (div_nonneg ?_ hp1_pos.le)
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
        (f := fun b => U4AdaptiveAux.condLaw w i x b)
      rw [U4AdaptiveAux.condLaw_sum_one i x (U4AdaptiveAux.preMass_pos_of_pos hw0 i.val hxpos),
        one_pow, card_univ, ZMod.card] at hcs
      linarith
  have hΓ_le : ∀ i : Fin n, Γ i ≤ (p : ℝ) ^ (-ε) := by
    intro i
    have h := hbias i
    simp_rw [hμ_eq] at h
    exact h
  -- Sum of `((p - 1) * Γ i)` bounded by `2 * p * B * l * Real.log p` via KL chain rule
  have hΓ_sum : ((p : ℝ) - 1) * (∑ i : Fin n, Γ i) ≤ 2 * (p : ℝ) * B * l * Real.log (p : ℝ) := by
    have hchain := U4AdaptiveAux.kl_chain_rule w hw0 hw1
    have hstep : ∀ i : Fin n, ((p : ℝ) - 1) * Γ i ≤
        2 * (p : ℝ) * ∑ x : V, w x *
          (Real.log (p : ℝ) + ∑ b : ZMod p,
            U4AdaptiveAux.condLaw w i x b * Real.log (U4AdaptiveAux.condLaw w i x b)) := by
      intro i
      dsimp only [Γ]
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rcases eq_or_lt_of_le (hw0 x) with hx0 | hxpos
      · rw [← hx0]; simp
      · have hsimp : ((p : ℝ) - 1) * (w x * ((p * ∑ b, U4AdaptiveAux.condLaw w i x b ^ 2 - 1) / ((p : ℝ) - 1))) =
            w x * (p * ∑ b, U4AdaptiveAux.condLaw w i x b ^ 2 - 1) := by field_simp [hp1_pos.ne']
        rw [hsimp]
        have hchi := U4AdaptiveAux.chi2_le_2p_kl_zmod (U4AdaptiveAux.condLaw w i x)
          (U4AdaptiveAux.condLaw_nonneg hw0 i x)
          (U4AdaptiveAux.condLaw_sum_one i x (U4AdaptiveAux.preMass_pos_of_pos hw0 i.val hxpos))
        have := mul_le_mul_of_nonneg_left hchi hxpos.le
        linarith only [this]
    calc
      ((p : ℝ) - 1) * (∑ i : Fin n, Γ i)
          = ∑ i : Fin n, ((p : ℝ) - 1) * Γ i := by rw [mul_sum]
      _ ≤ ∑ i : Fin n, 2 * (p : ℝ) * ∑ x : V, w x *
            (Real.log (p : ℝ) + ∑ b : ZMod p,
              U4AdaptiveAux.condLaw w i x b * Real.log (U4AdaptiveAux.condLaw w i x b)) :=
          sum_le_sum fun i _ => hstep i
      _ = 2 * (p : ℝ) * (Real.log ((p : ℝ) ^ n) + ∑ x : V, w x * Real.log (w x)) := by
          rw [← mul_sum, ← hchain]
      _ ≤ 2 * (p : ℝ) * (B * l * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hent (by positivity)
      _ = 2 * (p : ℝ) * B * l * Real.log (p : ℝ) := by ring
  -- Exponential decay `((p : ℝ) ^ (-ε)) ^ (r - 1) ≤ (6144 * p * (1 + B * l * log p))⁻¹`
  have hdecay : ((p : ℝ) ^ (-ε)) ^ (r - 1) ≤ (6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ)))⁻¹ := by
    have hA_pos : 0 < 6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ)) := by positivity
    have hceil : Real.log (6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ))) / (ε * Real.log (p : ℝ)) ≤
        ((r - 1 : ℕ) : ℝ) := by
      have hr_sub : r - 1 = ⌈Real.log (6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ))) /
          (ε * Real.log (p : ℝ))⌉₊ := by simp [r]
      rw [hr_sub]
      exact Nat.le_ceil _
    have hlog_le : Real.log (6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ))) ≤
        ((r - 1 : ℕ) : ℝ) * (ε * Real.log (p : ℝ)) := by
      rwa [div_le_iff₀ (mul_pos hε hlogp_pos)] at hceil
    have hpow_eq : ((p : ℝ) ^ (-ε)) ^ (r - 1) =
        Real.exp (-(((r - 1 : ℕ) : ℝ) * (ε * Real.log (p : ℝ)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
      congr 1; ring
    rw [hpow_eq, Real.exp_neg, ← Real.exp_log hA_pos]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog_le)
  -- Average KL over all nonzero tuples `c ∈ Cset`
  let T := (Finset.univ : Finset (ZMod p)).erase 0
  let Cset := Fintype.piFinset (fun _ : Fin r => T)
  have hTcard : (T.card : ℝ) = (p : ℝ) - 1 := by
    have : T.card = p - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [this, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hCcard : (Cset.card : ℝ) = ((p : ℝ) - 1) ^ r := by
    simp only [Cset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, hTcard]
  have hCne : Cset.Nonempty := by
    refine ⟨fun _ => 1, Fintype.mem_piFinset.mpr fun _ => mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  have hkl_avg :
      (∑ c ∈ Cset, (Real.log N + ∑ v : V, U4AdaptiveAux.pushLaw w c v *
          Real.log (U4AdaptiveAux.pushLaw w c v))) ≤
        (Cset.card : ℝ) * (1 / 3072 : ℝ) := by
    have hkl_each : ∀ c ∈ Cset,
        Real.log N + ∑ v : V, U4AdaptiveAux.pushLaw w c v * Real.log (U4AdaptiveAux.pushLaw w c v) ≤
        ∑ i : Fin n, ∑ z : (Fin r → V) × (Fin r → V),
          U4AdaptiveAux.prodW w z *
            (Real.log (p : ℝ) + ∑ b : ZMod p,
              U4AdaptiveAux.stepLaw w i c z b * Real.log (U4AdaptiveAux.stepLaw w i c z b)) := by
      intro c _
      rw [show N = (p : ℝ) ^ n from rfl,
        U4AdaptiveAux.kl_chain_rule (U4AdaptiveAux.pushLaw w c)
          (U4AdaptiveAux.pushLaw_nonneg hw0 c) (U4AdaptiveAux.pushLaw_sum_one hw1 c)]
      exact sum_le_sum fun i _ => U4AdaptiveAux.kl_conditioning_le hw0 hw1 c i
    have hsum_Γr : (∑ i : Fin n, ((p : ℝ) - 1) * (Γ i) ^ r) ≤ (1 / 3072 : ℝ) := by
      have hterm_le : ∀ i : Fin n, ((p : ℝ) - 1) * (Γ i) ^ r ≤
          ((p : ℝ) ^ (-ε)) ^ (r - 1) * (((p : ℝ) - 1) * Γ i) := by
        intro i
        have hr_split : (Γ i) ^ r = Γ i * (Γ i) ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
        rw [hr_split]
        have hpow_le : (Γ i) ^ (r - 1) ≤ ((p : ℝ) ^ (-ε)) ^ (r - 1) :=
          pow_le_pow_left₀ (hΓ_nn i) (hΓ_le i) (r - 1)
        have hmul := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hp1_pos.le (hΓ_nn i))
        linarith
      have h2p : 2 * (p : ℝ) * B * l * Real.log (p : ℝ) ≤
          2 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ)) := by nlinarith
      have hA_pos : 0 < 6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ)) := by positivity
      calc
        (∑ i : Fin n, ((p : ℝ) - 1) * (Γ i) ^ r)
            ≤ ∑ i : Fin n, ((p : ℝ) ^ (-ε)) ^ (r - 1) * (((p : ℝ) - 1) * Γ i) :=
              sum_le_sum fun i _ => hterm_le i
        _ = ((p : ℝ) ^ (-ε)) ^ (r - 1) * (((p : ℝ) - 1) * ∑ i : Fin n, Γ i) := by
              rw [← mul_sum, ← mul_sum]
        _ ≤ (6144 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ)))⁻¹ *
              (2 * (p : ℝ) * (1 + B * l * Real.log (p : ℝ))) :=
              mul_le_mul hdecay (hΓ_sum.trans h2p)
                (mul_nonneg hp1_pos.le (sum_nonneg fun i _ => hΓ_nn i)) (by positivity)
        _ = 1 / 3072 := by field_simp [hA_pos.ne']; ring
    calc
      (∑ c ∈ Cset, (Real.log N + ∑ v : V, U4AdaptiveAux.pushLaw w c v *
          Real.log (U4AdaptiveAux.pushLaw w c v)))
          ≤ ∑ c ∈ Cset, ∑ i : Fin n, ∑ z : (Fin r → V) × (Fin r → V),
              U4AdaptiveAux.prodW w z *
                (Real.log (p : ℝ) + ∑ b : ZMod p,
                  U4AdaptiveAux.stepLaw w i c z b * Real.log (U4AdaptiveAux.stepLaw w i c z b)) :=
            sum_le_sum hkl_each
      _ = ∑ i : Fin n, ∑ c ∈ Cset, ∑ z : (Fin r → V) × (Fin r → V),
              U4AdaptiveAux.prodW w z *
                (Real.log (p : ℝ) + ∑ b : ZMod p,
                  U4AdaptiveAux.stepLaw w i c z b * Real.log (U4AdaptiveAux.stepLaw w i c z b)) :=
            sum_comm
      _ ≤ ∑ i : Fin n, ((p : ℝ) - 1) ^ r * (((p : ℝ) - 1) * (Γ i) ^ r) :=
            sum_le_sum fun i _ => U4AdaptiveAux.scalar_avg_step hp5 hw0 hw1 i
      _ = (Cset.card : ℝ) * ∑ i : Fin n, ((p : ℝ) - 1) * (Γ i) ^ r := by
            rw [← mul_sum, hCcard]
      _ ≤ (Cset.card : ℝ) * (1 / 3072 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_Γr (by positivity)
  -- Pick one tuple `c ∈ Cset` achieving KL ≤ 1 / 3072
  have hex_c : ∃ c ∈ Cset,
      Real.log N + ∑ v : V, U4AdaptiveAux.pushLaw w c v * Real.log (U4AdaptiveAux.pushLaw w c v) ≤
        (1 / 3072 : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := sum_lt_sum_of_nonempty hCne hall
    rw [sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨c, hc_mem, hc_kl⟩ := hex_c
  have hc_ne : ∀ j : Fin r, c j ≠ 0 := fun j => (mem_erase.mp (Fintype.mem_piFinset.mp hc_mem j)).1
  refine ⟨c, hc_ne, ?_⟩
  -- Pinsker on `ν = pushLaw w c`
  let ν := U4AdaptiveAux.pushLaw w c
  have hN_card : (Fintype.card V : ℝ) = N := by simp [V, N, ZMod.card]
  have hpinsk := U4AdaptiveAux.pinsker_unif ν (U4AdaptiveAux.pushLaw_nonneg hw0 c)
    (U4AdaptiveAux.pushLaw_sum_one hw1 c)
  dsimp only at hpinsk
  rw [hN_card] at hpinsk
  have hl1_lt : (∑ v : V, |ν v - 1 / N|) < 1 / 32 := by
    have hsq : (∑ v : V, |ν v - 1 / N|) ^ 2 < (1 / 32 : ℝ) ^ 2 := by
      have : 2 * (Real.log N + ∑ v : V, ν v * Real.log (ν v)) ≤ 2 * (1 / 3072 : ℝ) := by linarith
      linarith
    nlinarith [sum_nonneg fun v (_ : v ∈ (Finset.univ : Finset V)) => abs_nonneg (ν v - 1 / N)]
  -- Bad1: `ν v < 3 / (4 * N)`
  let Bad1 : Finset V := Finset.univ.filter fun v => ν v < 3 / (4 * N)
  have hBad1 : (Bad1.card : ℝ) < N / 8 := by
    have h1 : (Bad1.card : ℝ) * (1 / (4 * N)) ≤ ∑ v : V, |ν v - 1 / N| := by
      calc
        (Bad1.card : ℝ) * (1 / (4 * N)) = ∑ _v ∈ Bad1, (1 / (4 * N)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Bad1, |ν v - 1 / N| := by
          refine sum_le_sum fun v hv => ?_
          have hlt : ν v < 3 / (4 * N) := (mem_filter.mp hv).2
          have h4 : 1 / N - 3 / (4 * N) = 1 / (4 * N) := by field_simp [hN_pos.ne']; ring
          have habs : 1 / N - ν v ≤ |ν v - 1 / N| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith only [hlt, h4, habs]
        _ ≤ ∑ v : V, |ν v - 1 / N| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    have hlt : (Bad1.card : ℝ) * (1 / (4 * N)) < 1 / 32 := lt_of_le_of_lt h1 hl1_lt
    have hmul := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < 4 * N by positivity)
    have hsimp : (Bad1.card : ℝ) * (1 / (4 * N)) * (4 * N) = (Bad1.card : ℝ) := by
      field_simp [hN_pos.ne']
    linarith
  -- Heavy tuples `Hbad` and `ν_bad`
  let M : ℝ := 64 * B + 4
  let Hbad : Finset ((Fin r → V) × (Fin r → V)) :=
    Finset.univ.filter fun z => (p : ℝ) ^ (M * (r : ℝ) * l) / N ^ (2 * r) < U4AdaptiveAux.prodW w z
  have hHbad : (∑ z ∈ Hbad, U4AdaptiveAux.prodW w z) ≤ 1 / 16 :=
    U4AdaptiveAux.heavy_tuples_bound hp5 hr1 hB hl hw0 hw1 hent
  let νbad : V → ℝ := fun v =>
    ∑ z ∈ Hbad.filter (fun z => U4AdaptiveAux.dilSum c z = v), U4AdaptiveAux.prodW w z
  have hνbad_nn : ∀ v : V, 0 ≤ νbad v := fun v =>
    sum_nonneg fun z _ => U4AdaptiveAux.prodW_nonneg hw0 z
  have hνbad_sum : (∑ v : V, νbad v) ≤ 1 / 16 := by
    have heq : (∑ v : V, νbad v) = ∑ z ∈ Hbad, U4AdaptiveAux.prodW w z := by
      unfold νbad
      rw [← sum_biUnion]
      · congr 1; ext z; simp
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [heq]; exact hHbad
  let Bad2 : Finset V := Finset.univ.filter fun v => 1 / (2 * N) < νbad v
  have hBad2 : (Bad2.card : ℝ) ≤ N / 8 := by
    have h1 : (Bad2.card : ℝ) * (1 / (2 * N)) ≤ ∑ v : V, νbad v := by
      calc
        (Bad2.card : ℝ) * (1 / (2 * N)) = ∑ _v ∈ Bad2, (1 / (2 * N)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Bad2, νbad v := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
        _ ≤ ∑ v : V, νbad v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hνbad_nn v)
    have hle : (Bad2.card : ℝ) * (1 / (2 * N)) ≤ 1 / 16 := h1.trans hνbad_sum
    have hmul := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 2 * N by positivity)
    have hsimp : (Bad2.card : ℝ) * (1 / (2 * N)) * (2 * N) = (Bad2.card : ℝ) := by
      field_simp [hN_pos.ne']
    linarith
  -- Good targets `Good = (Bad1 ∪ Bad2)ᶜ`
  let Good : Finset V := (Bad1 ∪ Bad2)ᶜ
  have hGood_card : 3 * N / 4 < (Good.card : ℝ) := by
    have hunion : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast card_union_le Bad1 Bad2
    have hcompl : (Good.card : ℝ) + ((Bad1 ∪ Bad2).card : ℝ) = N := by
      rw [← hN_card]
      exact_mod_cast card_compl_add_card (Bad1 ∪ Bad2)
    linarith
  -- Every `v ∈ Good` has `cnt r D c v ≥ p^(-(K * r * l)) * N^(2 * r - 1)`
  have hGood_sub : Good ⊆ Finset.univ.filter (fun v =>
      (p : ℝ) ^ (-((64 * B + 7) * (r : ℝ) * l)) * N ^ (2 * r - 1) ≤ cnt r D c v) := by
    intro v hv
    have hv_not : v ∉ Bad1 ∪ Bad2 := mem_compl.mp hv
    have hv1 : 3 / (4 * N) ≤ ν v := by
      have : v ∉ Bad1 := fun h => hv_not (mem_union_left _ h)
      simpa [Bad1] using this
    have hv2 : νbad v ≤ 1 / (2 * N) := by
      have : v ∉ Bad2 := fun h => hv_not (mem_union_right _ h)
      simpa [Bad2] using this
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    exact U4AdaptiveAux.good_target_cnt_ge hp5 hr1 hl D w hwD c v hv1 hv2
  have hle : (Good.card : ℝ) ≤
      ((Finset.univ.filter (fun v =>
        (p : ℝ) ^ (-((64 * B + 7) * (r : ℝ) * l)) * N ^ (2 * r - 1) ≤ cnt r D c v)).card : ℝ) := by
    exact_mod_cast card_le_card hGood_sub
  linarith only [hGood_card, hle]
