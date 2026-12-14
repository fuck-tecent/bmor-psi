import Mathlib
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.BesselIdentity

/-!
# Bessel Phase Asymptotic and Long-Side Positive Subinterval (`BesselAsymptotic`)

Uses `Complex.GammaSeq_tendsto_Gamma` and `Real.tendsto_harmonic_sub_log` to express the exact
phase of `(e^{-B}/2)^{-iν} / Γ(1 - iν)` as a convergent series `besselPhase B ν`, proves
`log ν / 2 ≤ (besselPhase B)' ν ≤ log ν + B + 4`, and extracts for every large `K` a subinterval
`[K₁, K₂] ⊂ [K, 3K]` of length `≫_B K / log (log K)` on which
`WWin B (aWin B) v ≫_B K^(-1/2 - π/2) / log K`.
-/

noncomputable section

namespace FixedEvenBesselMargin

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators

def besselPhase (B ν : ℝ) : ℝ :=
  ν * (B + Real.log 2 - Real.eulerMascheroniConstant) +
    ∑' j : ℕ, (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ)))

def besselPhaseDeriv (B ν : ℝ) : ℝ :=
  B + Real.log 2 - Real.eulerMascheroniConstant +
    ∑' j : ℕ, ν ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2))

/-! ### Elementary inequalities for `x - arctan x` and harmonic sums -/

lemma sub_arctan_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u - Real.arctan u) (t ^ 2 / (1 + t ^ 2)) t := by
    intro t
    have h : HasDerivAt (fun u : ℝ => u - Real.arctan u) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    convert h using 1
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u ^ 3 / 3 - (u - Real.arctan u))
      (t ^ 4 / (1 + t ^ 2)) t := by
    intro t
    have ha : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
      have h : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * t ^ (3 - 1) / 3) t :=
        (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      convert h using 1; norm_num
    have h := ha.sub (h1 t)
    convert h using 1
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hm1 : MonotoneOn (fun u : ℝ => u - Real.arctan u) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop : Continuous (fun u : ℝ => u - Real.arctan u)).continuousOn
      (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => by positivity)
  have hm2 : MonotoneOn (fun u : ℝ => u ^ 3 / 3 - (u - Real.arctan u)) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop : Continuous (fun u : ℝ => u ^ 3 / 3 - (u - Real.arctan u))).continuousOn
      (fun t _ => (h2 t).hasDerivWithinAt) (fun t _ => by positivity)
  have h01 := hm1 (le_refl (0 : ℝ)) hx hx
  have h02 := hm2 (le_refl (0 : ℝ)) hx hx
  simp only [Real.arctan_zero, sub_zero, zero_pow three_ne_zero, zero_div] at h01 h02
  exact ⟨h01, by linarith⟩

lemma summable_inv_cube_shift : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
  have h0 := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr h0

lemma summable_phase_terms {ν : ℝ} (hν : 0 ≤ ν) :
    Summable (fun j : ℕ => ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun j => (sub_arctan_bounds (by positivity)).1) (fun j => ?_)
    (summable_inv_cube_shift.mul_left (ν ^ 3 / 3))
  have h := (sub_arctan_bounds (show 0 ≤ ν / ((j + 1 : ℕ) : ℝ) by positivity)).2
  refine h.trans_eq ?_
  rw [div_pow]; ring

lemma harmonic_ge_log_succ (n : ℕ) : Real.log ((n + 1 : ℕ) : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hlog_step : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        (((k + 1 : ℕ) : ℝ))⁻¹ := by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hrew : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 + (((k + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp [hk1.ne']; ring
      rw [← Real.log_div (by positivity) hk1.ne', hrew]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (((k + 1 : ℕ) : ℝ))⁻¹)]
    linarith

lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [harmonic_succ, harmonic_zero]
  | succ k hk ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlog_step : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div (by positivity) hk_pos.ne']
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]; ring
      linarith
    linarith

lemma harmonic_eq_sum_range (m : ℕ) :
    (harmonic m : ℝ) = ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ))⁻¹ := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_succ, Finset.sum_range_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih]

lemma tsum_inv_cube_tail_le {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤ 1 / (2 * (m : ℝ) ^ 2) := by
  have hsum : Summable (fun k : ℕ => (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
    have h0 := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
    exact (summable_nat_add_iff (m + 1)).mpr h0 |>.congr fun k => by rw [Nat.add_assoc]
  have htel : ∀ N : ℕ, (∑ k ∈ Finset.range N, (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤
      1 / (2 * (m : ℝ) ^ 2) := by
    intro N
    have hle : ∀ k : ℕ, (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
        1 / (2 * ((k + m : ℕ) : ℝ) ^ 2) - 1 / (2 * ((k + m + 1 : ℕ) : ℝ) ^ 2) := by
      intro k
      have ha : (1 : ℝ) ≤ (k + m : ℕ) := by exact_mod_cast (show 1 ≤ k + m by omega)
      have hb : ((k + m + 1 : ℕ) : ℝ) = ((k + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hb]
      have hpos1 : 0 < ((k + m : ℕ) : ℝ) := by linarith
      have hpos2 : 0 < ((k + m : ℕ) : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((k + m : ℕ) : ℝ)]
    calc (∑ k ∈ Finset.range N, (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹)
        ≤ ∑ k ∈ Finset.range N,
            (1 / (2 * ((k + m : ℕ) : ℝ) ^ 2) - 1 / (2 * ((k + m + 1 : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun k _ => hle k
      _ = 1 / (2 * ((0 + m : ℕ) : ℝ) ^ 2) - 1 / (2 * ((N + m : ℕ) : ℝ) ^ 2) := by
          have h := Finset.sum_range_sub' (fun k : ℕ => 1 / (2 * ((k + m : ℕ) : ℝ) ^ 2)) N
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      _ ≤ 1 / (2 * (m : ℝ) ^ 2) := by
          simp only [zero_add]
          have : 0 ≤ 1 / (2 * ((N + m : ℕ) : ℝ) ^ 2) := by positivity
          linarith
  exact Real.tsum_le_of_sum_range_le (fun _ => by positivity) htel

/-! ### Exact phase identity via `Complex.GammaSeq_tendsto_Gamma` -/

private lemma unit_factor_eq_exp_neg_arctan (x : ℝ) :
    ((1 : ℂ) - (x : ℂ) * Complex.I) / (‖(1 : ℂ) - (x : ℂ) * Complex.I‖ : ℂ) =
      Complex.exp (-((Real.arctan x : ℝ) : ℂ) * Complex.I) := by
  have hnorm : ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hne : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hnorm, show -((Real.arctan x : ℝ) : ℂ) * Complex.I = ((-Real.arctan x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  apply Complex.ext
  · simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Real.cos_neg, Real.cos_arctan]
    ring
  · simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero,
      zero_sub, add_zero, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Real.sin_neg, Real.sin_arctan]
    ring

theorem Gamma_phase_eq_exp_besselPhase (B : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (Real.exp (-B) / 2) : ℂ)) *
        (‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ : ℂ) / Complex.Gamma (1 - (ν : ℂ) * Complex.I) =
      Complex.exp (((besselPhase B ν : ℝ) : ℂ) * Complex.I) := by
  set s : ℂ := 1 - (ν : ℂ) * Complex.I
  have hGne : Complex.Gamma s ≠ 0 := by simpa [s] using Gamma_shift_ne_zero (ν := ν) 0
  -- LHS is limit of the same expression with GammaSeq s n
  have hlim_lhs : Tendsto (fun n : ℕ =>
      Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (Real.exp (-B) / 2) : ℂ)) *
        (‖Complex.GammaSeq s n‖ : ℂ) / Complex.GammaSeq s n)
      atTop (𝓝 (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (Real.exp (-B) / 2) : ℂ)) *
        (‖Complex.Gamma s‖ : ℂ) / Complex.Gamma s)) := by
    have hG := Complex.GammaSeq_tendsto_Gamma s
    have hnorm : Tendsto (fun n : ℕ => (‖Complex.GammaSeq s n‖ : ℂ)) atTop (𝓝 (‖Complex.Gamma s‖ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hG.norm
    exact (hnorm.const_mul _).div hG hGne
  -- Compute the finite-n expression explicitly for n ≥ 1
  have hfin : ∀ n : ℕ, 1 ≤ n →
      Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (Real.exp (-B) / 2) : ℂ)) *
        (‖Complex.GammaSeq s n‖ : ℂ) / Complex.GammaSeq s n =
      Complex.exp (((ν * (B + Real.log 2) - ν * ((harmonic (n + 1) : ℝ) - Real.log (n : ℝ)) +
        ∑ j ∈ Finset.range (n + 1), (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))) : ℝ) : ℂ) *
        Complex.I) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hprod_ne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _ h0
      have hre := congrArg Complex.re h0
      simp only [s, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
        zero_mul, sub_zero, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hpow_eq : ((n : ℂ) ^ s) = (n : ℂ) * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
      dsimp only [s]
      rw [mul_sub, mul_one, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hn_pos,
        div_eq_mul_inv, ← Complex.exp_neg]
      congr 2; ring
    have hpow_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) := by
      rw [hpow_eq, norm_mul, Complex.norm_natCast,
        show ‖Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ = 1 by
          have : -(ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
              ((-(ν * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I], mul_one]
    have hGS_ratio : (‖Complex.GammaSeq s n‖ : ℂ) / Complex.GammaSeq s n =
        Complex.exp ((ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
          ∏ j ∈ Finset.range (n + 1), ((s + (j : ℂ)) / (‖s + (j : ℂ)‖ : ℂ)) := by
      unfold Complex.GammaSeq
      rw [norm_div, norm_mul, hpow_norm, Complex.norm_natCast, norm_prod,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod, hpow_eq]
      have hne_n : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hne_exp : Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hne_normprod : (∏ j ∈ Finset.range (n + 1), (‖s + (j : ℂ)‖ : ℂ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ h0
        have h1 : ‖s + (j : ℂ)‖ = 0 := Complex.ofReal_eq_zero.mp h0
        exact hprod_ne (Finset.prod_eq_zero (Finset.mem_range.mpr (by
          exact Finset.mem_range.mp ‹_›)) (norm_eq_zero.mp h1))
      rw [Finset.prod_div_distrib]
      have hinv_exp : (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))⁻¹ =
          Complex.exp ((ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
        rw [← Complex.exp_neg]; congr 1; ring
      field_simp [hne_n, hfac_ne, hprod_ne, hne_normprod, hne_exp]
      have hexp1 : Complex.exp (-((ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
          Complex.exp ((ν : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      simp only [Complex.ofReal_natCast]
      linear_combination -(n : ℂ) * (n.factorial : ℂ) * hexp1
    have hprod_eq : (∏ j ∈ Finset.range (n + 1), ((s + (j : ℂ)) / (‖s + (j : ℂ)‖ : ℂ))) =
        Complex.exp (-(∑ j ∈ Finset.range (n + 1), ((Real.arctan (ν / ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) * Complex.I) := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (s + (j : ℂ)) / (‖s + (j : ℂ)‖ : ℂ) =
            Complex.exp (-((Real.arctan (ν / ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        intro j _
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hfac : s + (j : ℂ) = (((j + 1 : ℕ) : ℝ) : ℂ) * ((1 : ℂ) - ((ν / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [s]; push_cast; field_simp [hjpos.ne']; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hjpos.le, Complex.ofReal_mul,
          mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hjpos.ne')]
        exact unit_factor_eq_exp_neg_arctan _
      rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [mul_div_assoc, hGS_ratio, hprod_eq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlogB : Real.log (Real.exp (-B) / 2) = -(B + Real.log 2) := by
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]; ring
    have hharm : (harmonic (n + 1) : ℝ) = ∑ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : ℝ))⁻¹ :=
      harmonic_eq_sum_range (n + 1)
    rw [hlogB]
    have hsum_cast : (∑ j ∈ Finset.range (n + 1), ((Real.arctan (ν / ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =
        (((∑ j ∈ Finset.range (n + 1), Real.arctan (ν / ((j + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum_cast]
    have hsum_id : ν * (B + Real.log 2) - ν * ((harmonic (n + 1) : ℝ) - Real.log (n : ℝ)) +
        ∑ j ∈ Finset.range (n + 1), (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))) =
        ν * (B + Real.log 2) + ν * Real.log (n : ℝ) -
        ∑ j ∈ Finset.range (n + 1), Real.arctan (ν / ((j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_sub_distrib, hharm, mul_sub, Finset.mul_sum]
      have hrew : (∑ j ∈ Finset.range (n + 1), ν / ((j + 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range (n + 1), ν * (((j + 1 : ℕ) : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun j _ => div_eq_mul_inv _ _
      rw [hrew]; ring
    rw [hsum_id]
    push_cast; ring
  -- Take n → ∞ on RHS
  have hharm_lim : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log (n : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 := (Real.tendsto_harmonic_sub_log).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (n : ℝ)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => Real.log (1 + ((n : ℝ))⁻¹)) atTop (𝓝 (Real.log (1 + 0))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp
          (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [add_zero, Real.log_one] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [← Real.log_div (by positivity) hn_pos.ne']
      congr 1; push_cast; field_simp [hn_pos.ne']
    have hsum := h1.add h2
    rw [add_zero] at hsum
    exact hsum.congr fun n => by dsimp only [Function.comp_apply]; ring
  have hser_lim : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range (n + 1), (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∑' j : ℕ, (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))))) :=
    ((summable_phase_terms hν.le).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hphase_lim : Tendsto (fun n : ℕ =>
      ν * (B + Real.log 2) - ν * ((harmonic (n + 1) : ℝ) - Real.log (n : ℝ)) +
        ∑ j ∈ Finset.range (n + 1), (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))))
      atTop (𝓝 (besselPhase B ν)) := by
    have h := ((tendsto_const_nhds (x := ν * (B + Real.log 2))).sub (hharm_lim.const_mul ν)).add hser_lim
    convert h using 2
    unfold besselPhase; ring
  have hlim_rhs : Tendsto (fun n : ℕ =>
      Complex.exp (((ν * (B + Real.log 2) - ν * ((harmonic (n + 1) : ℝ) - Real.log (n : ℝ)) +
        ∑ j ∈ Finset.range (n + 1), (ν / ((j + 1 : ℕ) : ℝ) - Real.arctan (ν / ((j + 1 : ℕ) : ℝ))) : ℝ) : ℂ) *
        Complex.I)) atTop (𝓝 (Complex.exp (((besselPhase B ν : ℝ) : ℂ) * Complex.I))) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp hphase_lim
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hfin n hn).symm

/-! ### Derivative bounds for `besselPhase` -/

lemma hasDerivAt_besselPhase (B : ℝ) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (besselPhase B) (besselPhaseDeriv B ν) ν := by
  set R : ℝ := ν + 1
  have hmem : ν ∈ Set.Ioo (0 : ℝ) R := ⟨hν, by linarith⟩
  have h1mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) R := ⟨by norm_num, by linarith⟩
  let u : ℕ → ℝ := fun j => R ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)⁻¹
  have hu : Summable u := summable_inv_cube_shift.mul_left (R ^ 2)
  have hterm_deriv : ∀ (j : ℕ) (y : ℝ),
      HasDerivAt (fun x : ℝ => x / ((j + 1 : ℕ) : ℝ) - Real.arctan (x / ((j + 1 : ℕ) : ℝ)))
        (y ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + y ^ 2))) y := by
    intro j y
    have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hdiv : HasDerivAt (fun x : ℝ => x / ((j + 1 : ℕ) : ℝ)) (1 / ((j + 1 : ℕ) : ℝ)) y := by
      simpa using (hasDerivAt_id y).div_const ((j + 1 : ℕ) : ℝ)
    have harc := (Real.hasDerivAt_arctan (y / ((j + 1 : ℕ) : ℝ))).comp y hdiv
    change HasDerivAt (fun x : ℝ => Real.arctan (x / ((j + 1 : ℕ) : ℝ)))
      (1 / (1 + (y / ((j + 1 : ℕ) : ℝ)) ^ 2) * (1 / ((j + 1 : ℕ) : ℝ))) y at harc
    have hsub := hdiv.sub harc
    convert hsub using 1
    have hden : ((j + 1 : ℕ) : ℝ) ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (y / ((j + 1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp [hj.ne', hden, hden2]; ring
  have hser_deriv := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (0 : ℝ) R)
    (g := fun j x => x / ((j + 1 : ℕ) : ℝ) - Real.arctan (x / ((j + 1 : ℕ) : ℝ)))
    (g' := fun j x => x ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)))
    hu isOpen_Ioo isPreconnected_Ioo (fun j y _ => hterm_deriv j y)
    (fun j y hy => by
      rw [Real.norm_of_nonneg (by positivity)]
      have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hyR : y ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hy.1.le hy.2.le 2
      have hden : ((j + 1 : ℕ) : ℝ) ^ 3 ≤ ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg y]
      calc y ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + y ^ 2))
          ≤ R ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 3) :=
            div_le_div₀ (by positivity) hyR (by positivity) hden
        _ = u j := by dsimp [u]; rw [div_eq_mul_inv])
    h1mem (summable_phase_terms (by norm_num)) hmem
  have hlin : HasDerivAt (fun x : ℝ => x * (B + Real.log 2 - Real.eulerMascheroniConstant))
      (B + Real.log 2 - Real.eulerMascheroniConstant) ν := by
    simpa using (hasDerivAt_id ν).mul_const (B + Real.log 2 - Real.eulerMascheroniConstant)
  exact hlin.add hser_deriv

lemma besselPhaseDeriv_bounds {B ν : ℝ} (hB : 1 ≤ B) (hν : 10 ≤ ν) :
    Real.log ν / 2 ≤ besselPhaseDeriv B ν ∧ besselPhaseDeriv B ν ≤ Real.log ν + B + 4 := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hγ_lo : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hγ_hi : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hsum : Summable (fun j : ℕ => ν ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      (summable_inv_cube_shift.mul_left (ν ^ 2))
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (by nlinarith [sq_nonneg ν])
  set m : ℕ := ⌊ν⌋₊
  have hm_ge : 10 ≤ m := Nat.le_floor (by exact_mod_cast hν)
  have hm_le : (m : ℝ) ≤ ν := Nat.floor_le (by linarith)
  have hν_lt : ν < (m : ℝ) + 1 := Nat.lt_floor_add_one ν
  unfold besselPhaseDeriv
  constructor
  · -- Lower bound: keep j < m where (j+1)^2 ≤ ν^2 so term ≥ 1/(2(j+1))
    have hlow : Real.log ν / 2 ≤
        ∑' j : ℕ, ν ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2)) := by
      have h1 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ))⁻¹) ≤
          ∑ j ∈ Finset.range m, ν ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2)) := by
        apply Finset.sum_le_sum; intro j hj
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ν := by
          have : j + 1 ≤ m := Finset.mem_range.mp hj
          exact (Nat.cast_le.mpr this).trans hm_le
        have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by positivity) hj1 2
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity]
      have hharm : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ))⁻¹) =
          (harmonic m : ℝ) / 2 := by
        rw [← Finset.mul_sum, harmonic_eq_sum_range]; ring
      have hlog : Real.log ν ≤ (harmonic m : ℝ) :=
        (Real.log_le_log (by linarith) hν_lt.le).trans (by
          simpa [Nat.cast_add, Nat.cast_one] using harmonic_ge_log_succ m)
      have h2 := hsum.sum_le_tsum (Finset.range m) (fun _ _ => by positivity)
      linarith [h1, hharm, hlog, h2]
    linarith
  · -- Upper bound: split at m into range m (≤ harmonic m ≤ 1 + log ν) and tail (≤ ν^2 / (2 m^2) ≤ 1)
    have hsplit := (hsum.sum_add_tsum_nat_add m).symm
    have hhead : (∑ j ∈ Finset.range m, ν ^ 2 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2))) ≤
        1 + Real.log ν := by
      calc _ ≤ ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ))⁻¹ := by
            apply Finset.sum_le_sum; intro j _
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity]
        _ = (harmonic m : ℝ) := (harmonic_eq_sum_range m).symm
        _ ≤ 1 + Real.log (m : ℝ) := harmonic_le_one_add_log (by omega)
        _ ≤ 1 + Real.log ν := by gcongr
    have htail : (∑' k : ℕ, ν ^ 2 / (((k + m + 1 : ℕ) : ℝ) * (((k + m + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2))) ≤ 1 := by
      have ht_sum : Summable (fun k : ℕ => (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
        have h0 := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
        exact (summable_nat_add_iff (m + 1)).mpr h0 |>.congr fun k => by rw [Nat.add_assoc]
      have h1 : (∑' k : ℕ, ν ^ 2 / (((k + m + 1 : ℕ) : ℝ) * (((k + m + 1 : ℕ) : ℝ) ^ 2 + ν ^ 2))) ≤
          ∑' k : ℕ, ν ^ 2 * (((k + m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        apply Summable.tsum_le_tsum _ ((summable_nat_add_iff m).mpr hsum) (ht_sum.mul_left (ν ^ 2))
        intro k
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (by nlinarith [sq_nonneg ν])
      rw [tsum_mul_left] at h1
      have h2 := tsum_inv_cube_tail_le (m := m) (by omega)
      have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm_ge
      have hratio : ν ^ 2 / (2 * (m : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [hν_lt]
      calc _ ≤ ν ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg ν))
        _ = ν ^ 2 / (2 * (m : ℝ) ^ 2) := by ring
        _ ≤ 1 := hratio
    linarith [hsplit, hhead, htail]

/-! ### Pointwise lower bound on `|gWin B (2*ν)|` and extraction of `[K₁, K₂]` -/

lemma gWin_abs_ge_of_sin {B ν : ℝ} (hB : 1 ≤ B) (hν : 10 ≤ ν)
    (hsin : 3 / 4 ≤ |Real.sin (besselPhase B ν)|) :
    (1 / 2 : ℝ) * Real.sqrt (1 / (2 * Real.pi * ν)) * Real.exp (-(Real.pi / 2) * ν) ≤
      |gWin B (2 * ν)| := by
  have hν_pos : 0 < ν := by linarith
  set z : ℝ := Real.exp (-B)
  have hz_pos : 0 < z := Real.exp_pos (-B)
  have hz_le1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hGne : Complex.Gamma (1 - (ν : ℂ) * Complex.I) ≠ 0 := by
    simpa using Gamma_shift_ne_zero (ν := ν) 0
  have hGpos : 0 < ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hGne
  set u : ℂ := Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
    (‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ : ℂ) / Complex.Gamma (1 - (ν : ℂ) * Complex.I)
  have hu_eq : u = Complex.exp (((besselPhase B ν : ℝ) : ℂ) * Complex.I) :=
    Gamma_phase_eq_exp_besselPhase B hν_pos
  have hu_im : u.im = Real.sin (besselPhase B ν) := by
    rw [hu_eq, Complex.exp_ofReal_mul_I_im]
  -- Split IMinus ν z = u / ‖Γ‖ + exp(...) * (SMinus ν z - besselCoeff ν 0)
  have hI_split : IMinus ν z =
      u / (‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ : ℂ) +
      Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) * (SMinus ν z - besselCoeff ν 0) := by
    have hb0 : besselCoeff ν 0 = 1 / Complex.Gamma (1 - (ν : ℂ) * Complex.I) := by
      unfold besselCoeff; simp
    unfold IMinus; dsimp only [u]
    rw [hb0]
    have hGnorm_ne : (‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hGpos.ne'
    field_simp [hGne, hGnorm_ne]; ring
  have htail_norm : ‖Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
      (SMinus ν z - besselCoeff ν 0)‖ ≤
      (1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (1 / 20) := by
    rw [norm_mul, show ‖Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ))‖ = 1 by
      have : -(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ) =
          ((-(ν * Real.log (z / 2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I], one_mul]
    refine (summable_SMinus_tail_bound hν_pos hz_pos.le).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : z ^ 2 / (4 * ν) ≤ 1 / 40 := by
      have hz2 : z ^ 2 ≤ 1 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc Real.exp (z ^ 2 / (4 * ν)) - 1
        ≤ Real.exp (1 / 40 : ℝ) - 1 := by gcongr
      _ ≤ 1 / 20 := by
          -- exp(x) ≤ 1/(1-x) for x < 1 (from 1 - x ≤ exp(-x))
          have h1 : (39 / 40 : ℝ) ≤ (Real.exp (1 / 40 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 40 : ℝ))]
          have h2 : Real.exp (1 / 40 : ℝ) ≤ 40 / 39 := by
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 40 : ℝ)).le
            rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
            linarith
          linarith
  have him_lb : (1 / 2 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ ≤ |(IMinus ν z).im| := by
    rw [hI_split, Complex.add_im, Complex.div_ofReal_im, hu_im]
    have htri := abs_sub_abs_le_abs_add (Real.sin (besselPhase B ν) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)
      ((Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) * (SMinus ν z - besselCoeff ν 0)).im)
    have h1 : |Real.sin (besselPhase B ν) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖| ≥
        (3 / 4 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ := by
      rw [abs_div, abs_of_pos hGpos]; gcongr
    have h2 : |(Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        (SMinus ν z - besselCoeff ν 0)).im| ≤
        (1 / 20 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ := by
      calc _ ≤ ‖Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
              (SMinus ν z - besselCoeff ν 0)‖ := Complex.abs_im_le_norm _
        _ ≤ (1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (1 / 20) := htail_norm
        _ = (1 / 20 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ := by ring
    have h3 : (1 / 2 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ ≤
        (3 / 4 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ -
        (1 / 20 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hGpos.le
    linarith
  have hsh_pos : 0 < Real.sinh (Real.pi * ν) := Real.sinh_pos_iff.mpr (by positivity)
  have hamp : Real.sqrt (2 * Real.pi / ν) * Real.exp (-(Real.pi / 2) * ν) ≤
      Real.pi / (Real.sinh (Real.pi * ν) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) := by
    have hsq_eq : (Real.pi / (Real.sinh (Real.pi * ν) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) ^ 2 =
        Real.pi / (ν * Real.sinh (Real.pi * ν)) := by
      rw [div_pow, mul_pow, norm_Gamma_one_sub_I_sq hν_pos]
      field_simp [hsh_pos.ne', hν_pos.ne', Real.pi_ne_zero]
    have hsh_le : Real.sinh (Real.pi * ν) ≤ Real.exp (Real.pi * ν) / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(Real.pi * ν))]
    have hsq_le : (Real.sqrt (2 * Real.pi / ν) * Real.exp (-(Real.pi / 2) * ν)) ^ 2 ≤
        (Real.pi / (Real.sinh (Real.pi * ν) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) ^ 2 := by
      rw [hsq_eq, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
        show (2 : ℕ) * (-(Real.pi / 2) * ν) = -(Real.pi * ν) by push_cast; ring, Real.exp_neg]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * Real.pi * (Real.exp (Real.pi * ν))⁻¹ * (ν * Real.sinh (Real.pi * ν))
          ≤ 2 * Real.pi * (Real.exp (Real.pi * ν))⁻¹ * (ν * (Real.exp (Real.pi * ν) / 2)) := by
            gcongr
        _ = Real.pi * ν := by field_simp [(Real.exp_pos _).ne']
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  have hconn := gWin_eq_im_IMinus B hν_pos
  have habs_conn : 2 * Real.pi * |gWin B (2 * ν)| =
      (Real.pi / Real.sinh (Real.pi * ν)) * |(IMinus ν z).im| := by
    have := congrArg abs hconn
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / Real.sinh (Real.pi * ν))] at this
  have h2pi_lb : (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi / ν) * Real.exp (-(Real.pi / 2) * ν)) ≤
      2 * Real.pi * |gWin B (2 * ν)| := by
    rw [habs_conn]
    calc (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi / ν) * Real.exp (-(Real.pi / 2) * ν))
        ≤ (1 / 2 : ℝ) * (Real.pi / (Real.sinh (Real.pi * ν) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) :=
          mul_le_mul_of_nonneg_left hamp (by norm_num)
      _ = (Real.pi / Real.sinh (Real.pi * ν)) *
            ((1 / 2 : ℝ) / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) := by ring
      _ ≤ (Real.pi / Real.sinh (Real.pi * ν)) * |(IMinus ν z).im| :=
          mul_le_mul_of_nonneg_left him_lb (by positivity)
  have hsqrt_id : Real.sqrt (2 * Real.pi / ν) / (2 * Real.pi) = Real.sqrt (1 / (2 * Real.pi * ν)) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    calc Real.sqrt (2 * Real.pi / ν) / (2 * Real.pi)
        = Real.sqrt (2 * Real.pi / ν) / Real.sqrt ((2 * Real.pi) ^ 2) := by
          rw [Real.sqrt_sq h2pi_pos.le]
      _ = Real.sqrt ((2 * Real.pi / ν) / (2 * Real.pi) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (1 / (2 * Real.pi * ν)) := by
          congr 1; field_simp [h2pi_pos.ne', hν_pos.ne']
  calc (1 / 2 : ℝ) * Real.sqrt (1 / (2 * Real.pi * ν)) * Real.exp (-(Real.pi / 2) * ν)
      = ((1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi / ν) * Real.exp (-(Real.pi / 2) * ν))) / (2 * Real.pi) := by
        rw [← hsqrt_id]; ring
    _ ≤ (2 * Real.pi * |gWin B (2 * ν)|) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h2pi_lb (by positivity)
    _ = |gWin B (2 * ν)| := mul_div_cancel_left₀ _ (by positivity)

theorem exists_long_window {B : ℝ} (hB : 1 ≤ B) :
    ∃ c_len c_val K₀ : ℝ, 0 < c_len ∧ 0 < c_val ∧ 100 ≤ K₀ ∧
      ∀ K : ℝ, K₀ ≤ K →
        ∃ K₁ K₂ : ℝ, K ≤ K₁ ∧ K₁ < K₂ ∧ K₂ ≤ 3 * K ∧
          c_len * K / Real.log (Real.log K) ≤ K₂ - K₁ ∧
          ∀ v ∈ Set.Icc K₁ K₂,
            c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K ≤ WWin B (aWin B) v := by
  set a := aWin B
  have ha_pos : 0 < a := aWin_pos B
  have ha_lt : a < 1 / 2 := aWin_lt_half B
  have hM_pos : 0 < MWin B (1 / 2) := MWin_pos B (1 / 2) (by norm_num)
  -- Choose K₀ large enough that ν₀ = (1/2) * log(K/a) ≥ max (exp (16 * π)) (exp (B + 5)) ≥ 100
  set Ymin : ℝ := max (Real.exp (16 * Real.pi)) (Real.exp (B + 5))
  set K₀ : ℝ := max 100 (max (a * Real.exp (2 * Ymin)) (Real.exp (2 * |Real.log a| + 10)))
  set c_len : ℝ := 1 / (8 * (B + 6))
  set c_val : ℝ := (1 / (16 * Real.pi)) * (a ^ (Real.pi / 2 + 1 / 2) / (a * MWin B (1 / 2))) *
      (3 : ℝ) ^ (-(1 / 2 : ℝ) - Real.pi / 2)
  refine ⟨c_len, c_val, K₀, by positivity, by positivity, le_max_left _ _, ?_⟩
  intro K hK
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hK_pos : 0 < K := by linarith
  have hK_Y : a * Real.exp (2 * Ymin) ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_loga : Real.exp (2 * |Real.log a| + 10) ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  set ν₀ : ℝ := Real.log (K / a) / 2
  have hν₀_ge_Y : Ymin ≤ ν₀ := by
    have h1 : Real.exp (2 * Ymin) ≤ K / a := (le_div_iff₀ ha_pos).mpr (by linarith)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    dsimp [ν₀]; linarith
  have hν₀_ge10 : 10 ≤ ν₀ := by
    have : (10 : ℝ) ≤ Real.exp (B + 5) := by
      have : (6 : ℝ) ≤ B + 5 := by linarith
      calc (10 : ℝ) ≤ 1 + (B + 5) + (B + 5) ^ 2 / 2 := by nlinarith
        _ ≤ Real.exp (B + 5) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ B + 5 by linarith) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
    exact (this.trans (le_max_right _ _)).trans hν₀_ge_Y
  have hlogν₀_ge : 16 * Real.pi ≤ Real.log ν₀ := by
    have h1 : Real.exp (16 * Real.pi) ≤ ν₀ := (le_max_left _ _).trans hν₀_ge_Y
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlogν₀_ge_B : B + 5 ≤ Real.log ν₀ := by
    have h1 : Real.exp (B + 5) ≤ ν₀ := (le_max_right _ _).trans hν₀_ge_Y
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  -- Over [ν₀, ν₀ + 1/4], besselPhase B increases by at least (1/4) * (1/2) * log ν₀ ≥ 2*π
  have hPhi_inc : 2 * Real.pi ≤ besselPhase B (ν₀ + 1 / 4) - besselPhase B ν₀ := by
    have hcont : ContinuousOn (besselPhase B) (Set.Icc ν₀ (ν₀ + 1 / 4)) := fun x hx =>
      (hasDerivAt_besselPhase B (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (besselPhase B) (besselPhaseDeriv B)
      (by linarith : ν₀ < ν₀ + 1 / 4) hcont
      (fun x hx => hasDerivAt_besselPhase B (by linarith [hx.1]))
    have hξ10 : 10 ≤ ξ := by linarith [hξ.1]
    have hlb := (besselPhaseDeriv_bounds hB hξ10).1
    have hlogξ : Real.log ν₀ ≤ Real.log ξ := Real.log_le_log (by linarith) hξ.1.le
    rw [show ν₀ + 1 / 4 - ν₀ = (1 / 4 : ℝ) by ring, eq_div_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hmv
    nlinarith
  -- Find ν_* ∈ [ν₀, ν₀ + 1/4] with besselPhase B ν_* = (k + 1/2) * π for some k : ℤ
  set k : ℤ := ⌈besselPhase B ν₀ / Real.pi - 1 / 2⌉
  set target : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have htarget_lo : besselPhase B ν₀ ≤ target := by
    have h1 : besselPhase B ν₀ / Real.pi - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
    rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at h2
    dsimp [target]; linarith
  have htarget_hi : target ≤ besselPhase B (ν₀ + 1 / 4) := by
    have h1 : (k : ℝ) < besselPhase B ν₀ / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 Real.pi_pos
    rw [add_mul, sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at h2
    dsimp [target]; rw [add_mul]; linarith [hPhi_inc, Real.pi_pos]
  have hcont_big : ContinuousOn (besselPhase B) (Set.Icc ν₀ (ν₀ + 1 / 4)) := fun x hx =>
    (hasDerivAt_besselPhase B (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨νs, hνs_mem, hνs_eq⟩ := intermediate_value_Icc (by linarith : ν₀ ≤ ν₀ + 1 / 4)
    hcont_big ⟨htarget_lo, htarget_hi⟩
  -- Choose Δ = 1 / (4 * (Real.log (ν₀ + 1) + B + 4))
  set Δ : ℝ := 1 / (4 * (Real.log (ν₀ + 1) + B + 4))
  have hlogν1_pos : 0 < Real.log (ν₀ + 1) := Real.log_pos (by linarith)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Check that on [νs, νs + Δ] ⊆ [ν₀, ν₀ + 1/2], |sin(besselPhase B ν)| ≥ 3/4
  have hsin_on : ∀ ν ∈ Set.Icc νs (νs + Δ), 3 / 4 ≤ |Real.sin (besselPhase B ν)| := by
    intro ν hν
    have hdiff_le : |besselPhase B ν - besselPhase B νs| ≤ 1 / 4 := by
      rcases eq_or_lt_of_le hν.1 with rfl | hlt
      · simp
      · have hcont' : ContinuousOn (besselPhase B) (Set.Icc νs ν) := fun x hx =>
          (hasDerivAt_besselPhase B (by linarith [hνs_mem.1, hx.1])).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (besselPhase B) (besselPhaseDeriv B)
          hlt hcont' (fun x hx => hasDerivAt_besselPhase B (by linarith [hνs_mem.1, hx.1]))
        have hξ10 : 10 ≤ ξ := by linarith [hνs_mem.1, hξ.1]
        have hub := (besselPhaseDeriv_bounds hB hξ10).2
        have hlb := (besselPhaseDeriv_bounds hB hξ10).1
        have hξ_le : ξ ≤ ν₀ + 1 := by linarith [hξ.2, hν.2, hνs_mem.2, hΔ_le]
        have hlogξ : Real.log ξ ≤ Real.log (ν₀ + 1) := Real.log_le_log (by linarith) hξ_le
        have hpos_d : 0 ≤ besselPhaseDeriv B ξ := by linarith [Real.log_pos (by linarith : (1 : ℝ) < ξ)]
        have hsub_eq : besselPhase B ν - besselPhase B νs = besselPhaseDeriv B ξ * (ν - νs) := by
          rw [eq_div_iff (by linarith : ν - νs ≠ 0)] at hmv; linarith
        rw [hsub_eq, abs_of_nonneg (mul_nonneg hpos_d (by linarith))]
        calc besselPhaseDeriv B ξ * (ν - νs)
            ≤ (Real.log (ν₀ + 1) + B + 4) * Δ :=
              mul_le_mul (by linarith) (by linarith [hν.2]) (by linarith) (by positivity)
          _ = 1 / 4 := by dsimp [Δ]; field_simp [show Real.log (ν₀ + 1) + B + 4 ≠ 0 by positivity]
    have hsin_eq : |Real.sin (besselPhase B ν)| = |Real.cos (besselPhase B ν - besselPhase B νs)| := by
      have h1 : besselPhase B ν = (besselPhase B ν - besselPhase B νs) + ((k : ℝ) * Real.pi + Real.pi / 2) := by
        rw [hνs_eq]; dsimp [target]; ring
      conv_lhs => rw [h1, ← add_assoc, Real.sin_add_pi_div_two, Real.cos_add_int_mul_pi]
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [hsin_eq]
    have hcos_ge : 1 - (besselPhase B ν - besselPhase B νs) ^ 2 / 2 ≤
        Real.cos (besselPhase B ν - besselPhase B νs) := by
      -- Standard bound 1 - x^2 / 2 ≤ cos x
      have h := Real.one_sub_sq_div_two_le_cos (x := besselPhase B ν - besselPhase B νs)
      exact h
    have hsq : (besselPhase B ν - besselPhase B νs) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    have hpos_cos : 3 / 4 ≤ Real.cos (besselPhase B ν - besselPhase B νs) := by linarith
    exact hpos_cos.trans (le_abs_self _)
  -- Set K₁ = a * exp(2 * νs), K₂ = a * exp(2 * (νs + Δ))
  set K₁ : ℝ := a * Real.exp (2 * νs)
  set K₂ : ℝ := a * Real.exp (2 * (νs + Δ))
  have hK_le_K1 : K ≤ K₁ := by
    calc K = a * Real.exp (2 * ν₀) := by
          dsimp [ν₀]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]; field_simp [ha_pos.ne']
      _ ≤ a * Real.exp (2 * νs) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hνs_mem.1])) ha_pos.le
  have hK1_lt_K2 : K₁ < K₂ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha_pos
  have hK2_le_3K : K₂ ≤ 3 * K := by
    have h2 : 2 * (νs + Δ) ≤ 2 * ν₀ + 1 := by linarith [hνs_mem.2, hΔ_le]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc K₂ ≤ a * Real.exp (2 * ν₀ + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) ha_pos.le
      _ = (a * Real.exp (2 * ν₀)) * Real.exp 1 := by rw [Real.exp_add]; ring
      _ = K * Real.exp 1 := by
          congr 1; dsimp [ν₀]
          rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]; field_simp [ha_pos.ne']
      _ ≤ K * 3 := mul_le_mul_of_nonneg_left he3 hK_pos.le
      _ = 3 * K := mul_comm _ _
  -- Compare log(ν₀ + 1) and log(log K)
  have hlogK_ge10 : 10 ≤ Real.log K := by
    have h := Real.log_le_log (Real.exp_pos _) hK_loga
    rw [Real.log_exp] at h
    linarith [abs_nonneg (Real.log a)]
  have hν₀_le_logK : ν₀ + 1 ≤ Real.log K := by
    have h1 : 2 * |Real.log a| + 10 ≤ Real.log K := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hK_loga
    have h2 : Real.log (K / a) = Real.log K - Real.log a := Real.log_div hK_pos.ne' ha_pos.ne'
    dsimp [ν₀]; rw [h2]; linarith [neg_abs_le (Real.log a)]
  have hloglogK_pos : 0 < Real.log (Real.log K) := Real.log_pos (by linarith)
  have hloglogK_ge1 : 1 ≤ Real.log (Real.log K) := by
    have : Real.exp 1 ≤ Real.log K := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hlen : c_len * K / Real.log (Real.log K) ≤ K₂ - K₁ := by
    have hexp_diff : 2 * Δ ≤ Real.exp (2 * Δ) - 1 := by
      linarith [Real.add_one_le_exp (2 * Δ)]
    have hKdiff : 2 * Δ * K ≤ K₂ - K₁ := by
      calc 2 * Δ * K ≤ 2 * Δ * K₁ := mul_le_mul_of_nonneg_left hK_le_K1 (by positivity)
        _ ≤ (Real.exp (2 * Δ) - 1) * K₁ := mul_le_mul_of_nonneg_right hexp_diff (by linarith)
        _ = K₂ - K₁ := by dsimp [K₁, K₂]; rw [mul_add, Real.exp_add]; ring
    have hΔ_lb : c_len / (2 * Real.log (Real.log K)) ≤ Δ := by
      dsimp [c_len, Δ]
      have hlog_le : Real.log (ν₀ + 1) ≤ Real.log (Real.log K) :=
        Real.log_le_log (by linarith) hν₀_le_logK
      have hden_le : 4 * (Real.log (ν₀ + 1) + B + 4) ≤ 16 * (B + 6) * Real.log (Real.log K) := by
        nlinarith [hB, hloglogK_ge1, hlog_le]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc c_len * K / Real.log (Real.log K)
        = 2 * (c_len / (2 * Real.log (Real.log K))) * K := by ring
      _ ≤ 2 * Δ * K := by gcongr
      _ ≤ K₂ - K₁ := hKdiff
  refine ⟨K₁, K₂, hK_le_K1, hK1_lt_K2, hK2_le_3K, hlen, ?_⟩
  intro v hv
  have hv_pos : 0 < v := by linarith [hv.1]
  set ν : ℝ := Real.log (v / a) / 2
  have hν_mem : ν ∈ Set.Icc νs (νs + Δ) := by
    have hlo : Real.exp (2 * νs) ≤ v / a := (le_div_iff₀ ha_pos).mpr (by linarith [hv.1])
    have hhi : v / a ≤ Real.exp (2 * (νs + Δ)) := (div_le_iff₀ ha_pos).mpr (by linarith [hv.2])
    have hl1 := Real.log_le_log (Real.exp_pos _) hlo
    have hl2 := Real.log_le_log (by positivity) hhi
    rw [Real.log_exp] at hl1 hl2
    dsimp [ν]; constructor <;> linarith
  have hν10 : 10 ≤ ν := by linarith [hν_mem.1, hνs_mem.1]
  have hν_le_logK : ν ≤ Real.log K := by
    have h1 : ν ≤ ν₀ + 1 := by linarith [hν_mem.2, hνs_mem.2, hΔ_le]
    linarith [hν₀_le_logK]
  have hg_lb := gWin_abs_ge_of_sin hB hν10 (hsin_on ν hν_mem)
  have hg2_lb : (1 / (8 * Real.pi * ν)) * Real.exp (-Real.pi * ν) ≤ (gWin B (Real.log (v / a))) ^ 2 := by
    rw [show Real.log (v / a) = 2 * ν by dsimp [ν]; ring, ← sq_abs (gWin B (2 * ν))]
    calc (1 / (8 * Real.pi * ν)) * Real.exp (-Real.pi * ν)
        = ((1 / 2 : ℝ) * Real.sqrt (1 / (2 * Real.pi * ν)) * Real.exp (-(Real.pi / 2) * ν)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          congr 1; ring
          congr 1; push_cast; ring
      _ ≤ |gWin B (2 * ν)| ^ 2 := pow_le_pow_left₀ (by positivity) hg_lb 2
  have hexp_eq : Real.exp (-Real.pi * ν) = (v / a) ^ (-(Real.pi / 2)) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < v / a)]
    congr 1; dsimp [ν]; ring
  have hν_inv : 1 / (16 * Real.pi * Real.log K) ≤ 1 / (8 * Real.pi * ν) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, hν_le_logK]
  have hrpow_v : (3 * K) ^ (-(1 / 2 : ℝ) - Real.pi / 2) ≤ v ^ (-(1 / 2 : ℝ) - Real.pi / 2) :=
    Real.rpow_le_rpow_of_nonpos hv_pos (hv.2.trans hK2_le_3K) (by linarith [Real.pi_pos])
  have hv_rpow_comb : (v / a) ^ (-(1 / 2 : ℝ)) * (v / a) ^ (-(Real.pi / 2)) =
      a ^ (Real.pi / 2 + 1 / 2) * v ^ (-(1 / 2 : ℝ) - Real.pi / 2) := by
    rw [← Real.rpow_add (by positivity : 0 < v / a),
      show -(1 / 2 : ℝ) + -(Real.pi / 2) = -(1 / 2 : ℝ) - Real.pi / 2 by ring,
      Real.div_rpow hv_pos.le ha_pos.le, div_eq_mul_inv, ← Real.rpow_neg ha_pos.le,
      show -(-(1 / 2 : ℝ) - Real.pi / 2) = Real.pi / 2 + 1 / 2 by ring, mul_comm]
  unfold WWin
  rw [ite_eq_left hv_pos]
  calc c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K
      = (1 / (16 * Real.pi * Real.log K)) *
          (a ^ (Real.pi / 2 + 1 / 2) * (3 * K) ^ (-(1 / 2 : ℝ) - Real.pi / 2)) / (a * MWin B (1 / 2)) := by
        dsimp [c_val]
        rw [Real.mul_rpow (by norm_num) hK_pos.le]
        ring
    _ ≤ (1 / (8 * Real.pi * ν)) *
          (a ^ (Real.pi / 2 + 1 / 2) * v ^ (-(1 / 2 : ℝ) - Real.pi / 2)) / (a * MWin B (1 / 2)) := by
        apply div_le_div_of_nonneg_right _ (mul_pos ha_pos hM_pos).le
        exact mul_le_mul hν_inv (mul_le_mul_of_nonneg_left hrpow_v (Real.rpow_nonneg ha_pos.le _))
          (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg (by positivity) _))
          (by positivity)
    _ = (v / a) ^ (-(1 / 2 : ℝ)) * ((1 / (8 * Real.pi * ν)) * Real.exp (-Real.pi * ν)) /
          (a * MWin B (1 / 2)) := by
        rw [hexp_eq, ← hv_rpow_comb]; ring
    _ ≤ (v / a) ^ (-(1 / 2 : ℝ)) * (gWin B (Real.log (v / a))) ^ 2 / (a * MWin B (1 / 2)) := by
        apply div_le_div_of_nonneg_right _ (mul_pos ha_pos hM_pos).le
        exact mul_le_mul_of_nonneg_left hg2_lb (Real.rpow_nonneg (div_pos hv_pos ha_pos).le _)

end FixedEvenBesselMargin
