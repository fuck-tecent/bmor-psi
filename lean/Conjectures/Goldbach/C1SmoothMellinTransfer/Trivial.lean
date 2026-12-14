import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Stage

open Finset Filter Topology MeasureTheory Real GoldbachR581
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {q N m : ℕ} {w : ℝ → ℝ} {H T : ℝ}

lemma trivial_sum (χ : DirichletCharacter ℂ q) {b C : ℝ}
    (hb : 1/8 ≤ b) (hC : 0 < C) {f : ℝ → ℝ}
    (hc : Continuous f) (hf : tsupport f ⊆ Set.Icc (1/8:ℝ) b) (hu : ∀ x, |f x| ≤ C) :
    ‖∑' n, laplaceTransform f (dirichletTrivialZero χ n)‖ ≤ 5*(b-1/8)*C := by
  let h (x : ℝ) := f x / C
  have h1 : tsupport h ⊆ Set.Icc (1/8:ℝ) b := by
    refine Set.Subset.trans (closure_mono ?_) hf
    intro x hx hx0
    apply hx
    change f x / C = 0
    rw [hx0,zero_div]
  have h2 : ∀ x, ‖h x‖ ≤ 1 := by
    intro x
    unfold h
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hC,div_le_one hC]
    exact hu x
  have ht (n : ℕ) : (dirichletTrivialZero χ n).re ≤ -(2*(n:ℝ)) := by
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re]
  have he := Triangular.norm_laplace_tsum_of_negative_real_parts (h:=h) hb (hc.div_const C)
    h1 h2 (dirichletTrivialZero χ) ht
  have hi (z : ℂ) : Triangular.laplace h z = laplaceTransform f z / (C:ℂ) := by
    simp only [Triangular.laplace,h,laplaceTransform,Complex.ofReal_div,div_mul_eq_mul_div,
      integral_div]
  simp_rw [hi] at he
  rw [tsum_div_const,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,
    div_le_iff₀ hC] at he
  exact he

set_option maxRecDepth 4096 in
lemma Stage.trivial_estimate (s : Stage w N m H T) (χ : DirichletCharacter ℂ q) :
    ‖(∑' n, laplaceTransform (tri m w (H^200)) (dirichletTrivialZero χ n)) /
      (rt (H^200):ℂ)‖ ≤ 1/H^9780 := by
  have hp := s.pos
  have hL := s.logP
  have hL' : 0 < H^200 := by linarith
  have hs : tsupport (tri m w (H^200)) ⊆ Set.Icc (1/8:ℝ) (1025*H^200) :=
    (tri_supp m w hL').trans (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hh := trivial_sum χ (by linarith : 1/8 ≤ 1025*H^200)
    (by positivity : 0 < H^19) (s.valid.tri_smooth m _).continuous hs (s.tri_bd _)
  have h1 : 5*(1025*H^200-1/8)*H^19 ≤ H^220 := by
    calc
      _ ≤ 5125*H^200*H^19 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ H*H^200*H^19 := by gcongr;exact le_trans (by norm_num) s.huge
      _ = _ := by ring
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rt_pos _)]
  refine LE.le.trans (div_le_div₀ (by positivity) (hh.trans h1) (by positivity) s.rt_large) ?_
  exact le_of_eq (by field_simp)

end SmoothCOne
