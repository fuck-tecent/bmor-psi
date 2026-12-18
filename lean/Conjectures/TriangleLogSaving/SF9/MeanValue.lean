import Conjectures.TriangleLogSaving.SF9.Dirichlet
import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials

/- Apply the verified weighted Montgomery-Vaughan mean value theorem
   to the whole interval of large square factors at once. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SquareWindow

lemma A_le (D n : ℕ) : ‖A D n‖ ≤ 1 / (n:ℝ) := by
  unfold A
  split_ifs
  · rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (muAbs n) (by positivity)
  rw [norm_zero]
  positivity

lemma A_sq (D n : ℕ) : ‖A D n‖^2 ≤ 1 / (n:ℝ)^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (A_le D n) 2).trans_eq
  rw [div_pow,one_pow]

lemma A_diag (D N : ℕ) :
    ∑ d ∈ Icc 1 N, ‖A D d‖^2 ≤ 2 / ((D:ℝ)+1) := by
  have heq : ∑ d ∈ Ioc D N, ‖A D d‖^2 = ∑ d ∈ Icc 1 N, ‖A D d‖^2 := by
    apply sum_subset
    · intro d hd
      obtain ⟨hd,he⟩ := mem_Ioc.mp hd
      exact mem_Icc.mpr ⟨by omega,he⟩
    · intro d hd hn
      have h : ¬D < d := fun hh => hn (mem_Ioc.mpr ⟨hh,(mem_Icc.mp hd).2⟩)
      simp [A,h]
  rw [← heq]
  exact (sum_le_sum (fun d _ => A_sq D d)).trans (recip_sq_tail D N)

lemma A_weight (D N : ℕ) :
    ∑ d ∈ Icc 1 N, (d:ℝ) * ‖A D d‖^2 ≤ 1 + Real.log N := by
  apply le_trans _ (recip_sum N)
  apply sum_le_sum
  intro d hd
  have hd0 := (mem_Icc.mp hd).1
  apply (mul_le_mul_of_nonneg_left (A_sq D d) (Nat.cast_nonneg d)).trans_eq
  field_simp

lemma poly_cont (D N : ℕ) : Continuous (poly D N) := by
  unfold poly
  apply continuous_finsetSum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop)
    (Or.inl (by exact_mod_cast hd0.ne' : (d:ℂ) ≠ 0)))

lemma poly_neg (D N : ℕ) (u : ℝ) : poly D N (-u) = conj (poly D N u) := by
  unfold poly
  rw [map_sum]
  apply sum_congr rfl
  intro d _
  have hd : (d:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  have ha : conj (A D d) = A D d := by unfold A; split_ifs <;> simp
  have he : -((-u:ℝ):ℂ)*Complex.I = conj (-(u:ℂ)*Complex.I) := by simp
  rw [he,Complex.cpow_conj _ _ hd,map_mul,ha,map_natCast]

lemma poly_symmetric (D N : ℕ) {R : ℝ} (hr : 0 < R) :
    (∫ t in Set.Icc (-(2*R)) (2*R), ‖poly D N (2*t)‖^2) =
    ∫ u in Set.Icc (0:ℝ) (4*R), ‖poly D N u‖^2 := by
  let f (u : ℝ) := ‖poly D N u‖^2
  have hf : Continuous f := (poly_cont D N).norm.pow 2
  have hneg : (∫ u in -(4*R)..0, f u) = ∫ u in (0:ℝ)..4*R, f u := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=4*R) f
    have heq : (fun x => f (-x)) = f := by
      funext u
      unfold f
      rw [poly_neg,Complex.norm_conj]
    rw [neg_zero, heq] at h
    exact h.symm
  change (∫ t in Set.Icc (-(2*R)) (2*R), f (2*t)) = ∫ u in Set.Icc (0:ℝ) (4*R), f u
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(2*R) ≤ 2*R),
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 4*R),
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    show 2 * -(2*R) = -(4*R) by ring,show 2*(2*R) = 4*R by ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-(4*R)) 0) (hf.intervalIntegrable 0 (4*R)),hneg,smul_eq_mul]
  ring

def mvScale (D N : ℕ) (R : ℝ) := R/((D:ℝ)+1) + (1+Real.log N)

def MvBound (B : ℝ) := ∀ (D N : ℕ), 1 ≤ N → ∀ R : ℝ, 0 < R →
    (∫ t in Set.Icc (-(2*R)) (2*R), ‖poly D N (2*t)‖^2) ≤ B * mvScale D N R

lemma mv_input : ∃ B : ℝ, 0 < B ∧ MvBound B := by
  obtain ⟨C,hc,hb⟩ :=
    Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
  refine ⟨8+C, by positivity, ?_⟩
  intro D N hn R hr
  rw [poly_symmetric D N hr]
  have he := (abs_le.mp (hb (4*R) (by positivity) N hn (A D))).2
  have ha := mul_le_mul_of_nonneg_left (A_diag D N) (by positivity : 0 ≤ 4*R)
  have hw := mul_le_mul_of_nonneg_left (A_weight D N) hc.le
  have hm : 0 ≤ C * (R / ((D:ℝ)+1)) := by positivity
  unfold mvScale poly
  rw [show 4*R * (2/((D:ℝ)+1)) = 8*(R/((D:ℝ)+1)) by ring] at ha
  linarith [Real.log_natCast_nonneg N]

end SquareWindow
end
