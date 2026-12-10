import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/AlpogeRouteRatiosAnchoredInverseLEnvelope/Euler.lean, git blob a6a4bcdd60f5cf87476e1178622b35a6fdc7890b.
Original declarations: norm_zeta_eq_tsum_rpow, rpowSum, rpowSum_eq, zeta_tail_upper, norm_LFunction_le_zeta, inverse_zeta, anchor. -/

/- Euler product and tail comparisons adapted from GmDirichletZeroCount.lean, e8e5b889 at e0987a60, CenterNumerics.norm_zeta_eq_tsum_rpow, zeta_tail_upper and DirichletBasics.norm_LFunction_le_zeta. -/
open Complex MeasureTheory Set Filter Finset
namespace RegularizedModelCoarseSource.AnchoredInverse
theorem norm_zeta_eq_tsum_rpow {σ : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta (σ : ℂ)‖ = ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
  have hc : riemannZeta (σ : ℂ) =
      Complex.ofReal (∑' n : ℕ, (n : ℝ) ^ (-σ)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), Complex.ofReal_tsum]
    congr 1
    funext n
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
      Complex.ofReal_natCast, Complex.cpow_neg, one_div]
  rw [hc, Complex.norm_of_nonneg (tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _))]

noncomputable def rpowSum (σ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (n : ℝ) ^ (-σ) + rpowSum σ (n + 1) m

theorem rpowSum_eq (σ : ℝ) (n m : ℕ) :
    rpowSum σ n m = ∑ j ∈ Finset.range m, ((j + n : ℕ) : ℝ) ^ (-σ) := by
  induction m generalizing n with
  | zero => simp [rpowSum]
  | succ m ih =>
    simp [rpowSum, Finset.sum_range_succ', ih, Nat.add_assoc, add_comm, add_left_comm]

theorem zeta_tail_upper {σ : ℝ} (hσ : 1 < σ) {N : ℕ} (hN : 0 < N) :
    ‖riemannZeta (σ : ℂ)‖ ≤
      rpowSum σ 1 N + (N : ℝ) ^ (1 - σ) / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have anti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith)
  have ht := anti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) hN')
    (fun t ht => Real.rpow_nonneg (le_of_lt (hN'.trans ht)) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hN'] at ht
  have htail : (∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-σ)) ≤
      (N : ℝ) ^ (1 - σ) / (σ - 1) := by
    convert ht using 1
    rw [show -σ + 1 = 1 - σ by ring, show σ - 1 = -(1 - σ) by ring,
      div_neg, neg_div]
  rw [norm_zeta_eq_tsum_rpow hσ, hsum.tsum_eq_zero_add]
  rw [Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add]
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := hsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 1))
  rw [← hs1.sum_add_tsum_nat_add N, rpowSum_eq]
  exact add_le_add le_rfl htail

theorem norm_LFunction_le_zeta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hprod1 := (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).norm
  have hprod2 := (riemannZeta_eulerProduct_hasProd hσ).norm
  apply le_of_tendsto_of_tendsto' hprod1 hprod2
  intro S
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  let a : ℝ := (p : ℝ) ^ (-s.re)
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hpow_re : (p : ℂ) ^ (-(s.re : ℂ)) = (a : ℂ) := by
    simpa only [a, Complex.ofReal_neg, Complex.ofReal_natCast] using
      (Complex.ofReal_cpow hp0.le (-s.re)).symm
  have hnorm_sub : ‖(p : ℂ) ^ (-s)‖ = a := by
    simpa only [a, Complex.neg_re, Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
  have hχp : ‖χ p‖ ≤ 1 := χ.norm_le_one (p : ZMod q)
  have hterm : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ a := by
    rw [norm_mul, hnorm_sub]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) hχp
  have hden1 : 1 - a ≤ ‖1 - χ p * (p : ℂ) ^ (-s)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
    rw [norm_one] at h1
    linarith
  have hden2 : ‖1 - (p : ℂ) ^ (-(s.re : ℂ))‖ = 1 - a := by
    rw [hpow_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
  rw [norm_inv, norm_inv, hden2]
  exact inv_anti₀ (sub_pos.mpr ha1) hden1

theorem inverse_zeta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖(χ.LFunction s)⁻¹‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := hs
  have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by intro he; rw [he] at hs; norm_num at hs)) hs.le
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs] at hne ⊢
  have hprod := (riemannZeta_eulerProduct_hasProd hσ).norm.mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).norm
  rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr hne)]
  apply le_of_tendsto_of_tendsto' (f := fun _ => (1:ℝ)) tendsto_const_nhds hprod
  intro S
  apply Finset.one_le_prod₀
  intro p hpS
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  let a : ℝ := (p : ℝ) ^ (-s.re)
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hpow_re : (p : ℂ) ^ (-(s.re : ℂ)) = (a : ℂ) := by
    simpa only [a, Complex.ofReal_neg, Complex.ofReal_natCast] using
      (Complex.ofReal_cpow hp0.le (-s.re)).symm
  have hnorm_sub : ‖(p : ℂ) ^ (-s)‖ = a := by
    simpa only [a, Complex.neg_re, Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
  have hχp : ‖χ p‖ ≤ 1 := χ.norm_le_one (p : ZMod q)
  have hterm : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ a := by
    rw [norm_mul, hnorm_sub]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) hχp
  have hden2 : ‖1 - (p : ℂ) ^ (-(s.re : ℂ))‖ = 1 - a := by
    rw [hpow_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
  have hdpos : 0 < ‖1 - χ p * (p : ℂ)^(-s)‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (χ p * (p:ℂ)^(-s))
    rw [norm_one] at hh
    linarith
  have hdle : ‖1 - χ p * (p : ℂ)^(-s)‖ ≤ 1+a := by
    have hh := norm_sub_le (1:ℂ) (χ p * (p:ℂ)^(-s))
    rw [norm_one] at hh
    linarith
  simp only [Pi.mul_apply,norm_inv,hden2]
  rw [← mul_inv,← one_div,le_div_iff₀ (mul_pos (sub_pos.mpr ha1) hdpos), one_mul]
  have hh := mul_le_mul_of_nonneg_left hdle (sub_nonneg.mpr ha1.le)
  nlinarith [sq_nonneg a]

theorem anchor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    max ‖χ.LFunction s‖ ‖(χ.LFunction s)⁻¹‖ ≤ 1+1/(s.re-1) := by
  have h := zeta_tail_upper hs (N:=1) (by norm_num)
  simp only [rpowSum, Nat.cast_one, Real.one_rpow, add_zero] at h
  exact max_le ((norm_LFunction_le_zeta χ hs).trans h) ((inverse_zeta χ hs).trans h)
end RegularizedModelCoarseSource.AnchoredInverse
