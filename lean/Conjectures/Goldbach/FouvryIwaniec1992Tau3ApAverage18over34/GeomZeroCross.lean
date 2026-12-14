import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomGrid
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomKernel
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra

/-!
At a modulus larger than one the zero residue is not a unit. Removing its
unit mass before summing over moduli eliminates the harmonic loss.
-/
noncomputable section
open Finset MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom

private theorem grid_no_zero {M : ℝ} (hM : 16 ≤ M) {q : ℕ} (hq : 0 < q) :
    ∑ d ∈ units q, g M ((d : ℝ) / q) ≤ 10 * q / M + (if q = 1 then 1 else 0) := by
  have ht := Trapezoid.sum_g_grid hM hq 0
  simp only [add_zero] at ht
  by_cases hq1 : q = 1
  · rw [ite_eq_left hq1]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => g_nonneg _ _)).trans ht
  rw [ite_eq_right hq1, add_zero]
  have hsub : units q ⊆ (range q).erase 0 := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨by
      rintro rfl
      exact hq1 (by simpa using h2), h1⟩
  have h0 : g M ((0 : ℕ) / (q : ℝ)) = 1 := by
    apply g_one hM
    simp
    have hp : 0 < M := by linarith
    positivity
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => g_nonneg _ _)).trans ?_
  have he := sum_erase_add (range q) (fun d : ℕ => g M ((d : ℝ) / q)) (mem_range.mpr hq)
  rw [h0] at he
  linarith only [ht, he]

private theorem zero_grid {M : ℝ} (hM : 16 ≤ M) {c : ℤ} (hc : c ≠ 0) :
    ∑ d ∈ units c.natAbs, g M ((d : ℝ) / c) ≤
      10 * |(c : ℝ)| / M + (if c = 1 then 1 else 0) + (if c = -1 then 1 else 0) := by
  have h := grid_no_zero hM (Int.natAbs_pos.mpr hc)
  rw [Trapezoid.cast_abs] at h
  have he (d : ℕ) : g M ((d : ℝ) / c) = g M ((d : ℝ) / |(c : ℝ)|) := by
    rcases le_total 0 (c : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, div_neg_eq_neg_div, g, g, f_even]
  simp_rw [he]
  refine h.trans ?_
  simp only [Int.natAbs_eq_iff, Nat.cast_one]
  split_ifs <;> first | omega | linarith

private theorem zero_line {M : ℝ} (hM : 16 ≤ M) {c : ℤ} (hc : c ≠ 0)
    {Q : ℝ} (hQ : 0 < Q) (r : ℕ) :
    ‖∑ d ∈ units c.natAbs,
      ((Q / |(c:ℝ)|:ℝ):ℂ) * mixed β₀ β₀ (fun _ => 1) (fun _ => (g M ((d:ℝ)/c) : ℂ))
        ((c:ℝ)/Q) (crossX r Q c d) (crossY Q c d)‖ ≤
        (200000 * (Q * 10 / M) + (if c = 1 then 200000*Q else 0)) +
          (if c = -1 then 200000*Q else 0) := by
  have hc' : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  refine (norm_sum_le _ _).trans ?_
  have hJ := norm_J_le β₀_good β₀_good ((c:ℝ)/Q)
  refine (sum_le_sum (g := fun d : ℕ => (200000 * (Q / |(c:ℝ)|)) * g M ((d:ℝ)/c)) ?_).trans ?_
  · intro d hd
    have h : 0 ≤ g M ((d:ℝ)/c) := g_nonneg _ _
    simp only [mixed, Complex.conj_ofReal, one_mul, integral_mul_const, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h, abs_of_pos (div_pos hQ hc')]
    rw [← mul_assoc, mul_comm (200000 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) h
  · rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (zero_grid hM hc) (by positivity :
      0 ≤ 200000 * (Q / |(c:ℝ)|))).trans
    rw [mul_add, mul_add]
    have ht : 200000 * (Q / |(c:ℝ)|) * (10 * |(c:ℝ)| / M) = 200000 * (Q * 10 / M) := by
      field_simp
    rw [ht]
    split_ifs <;> first | subst c; norm_num | simp

theorem zero_cross_strong {Q V : ℕ} (r : ℕ) (hV : 1 ≤ V) (hQV : 256*V ≤ Q) :
    ‖mainCross r Q ((Q:ℝ)/(4*V)) (fun _ => 1)‖ ≤ (10:ℝ)^13 * Q * V := by
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hV' : (1:ℝ) ≤ V := by exact_mod_cast hV
  have hp : 0 < (Q : ℝ) := by linarith
  have hv : 0 < (V : ℝ) := by linarith
  have hm : 16 ≤ (Q:ℝ)/(4*V) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV]
  have hcard : ((crossMods r Q).card : ℝ) ≤ 400001 * Q := by
    apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    rw [Int.card_Icc]
    norm_cast
    rw [Nat.floor_natCast]
    omega
  unfold mainCross
  refine (norm_sum_le _ _).trans ((sum_le_sum fun c hc =>
    zero_line hm (mem_filter.mp hc).2.1 hp r).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_const, nsmul_eq_mul]
  have he : (Q:ℝ) * 10 / (Q/(4*V)) = 40*V := by
    field_simp
    ring
  rw [he]
  have he' : (crossMods r Q).card * ((V:ℝ)) ≤ 400001 * Q * V :=
    mul_le_mul_of_nonneg_right hcard hv.le
  split_ifs <;> nlinarith only [he', mul_le_mul_of_nonneg_left hV' hp.le, hp, hv]

theorem zero_cross_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r Q V : ℕ), 1 ≤ V → 256*V ≤ Q →
      ‖mainCross r Q ((Q:ℝ)/(4*V)) (fun _ => 1)‖ ≤ K * (Q:ℝ)^(1+ε) * V := by
  refine ⟨10^13, by norm_num, fun r Q V hV hQV =>
    (zero_cross_strong r hV hQV).trans ?_⟩
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hs : (Q:ℝ) ≤ (Q:ℝ)^(1+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ (by linarith : (1:ℝ) ≤ 1+ε)
  gcongr

end Dwork.Tau.Mean.Geom
