import Conjectures.Goldbach.Ogp05Divisor.DvBase
import Conjectures.Goldbach.Ogp05Divisor.AdEst

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

open Dv05Aux.Sieve

def rep {q : G} (r : GMod q) : G := Quotient.out r

lemma mk_rep {q : G} (r : GMod q) : gModMk q (rep r) = r :=
  Ideal.Quotient.mk_out r

lemma in_fiber {q z : G} (r : GMod q) : gModMk q z = r ↔ q ∣ z - rep r := by
  rw [← gModMk_eq_zero_iff, map_sub, mk_rep, sub_eq_zero]

lemma by_residue (X : ℝ) (q : G) [Fintype (GMod q)] (g : G → ℝ)
    (hg : ∀ {z w}, q ∣ z - w → g z = g w) (f : G → ℂ) :
    (∑ z ∈ disk X, (g z : ℂ) * f z) =
      ∑ r : GMod q, (g (rep r) : ℂ) * ∑ z ∈ coset X q (rep r), f z := by
  rw [← sum_fiberwise (disk X) (gModMk q) (fun z => (g z : ℂ) * f z)]
  refine sum_congr rfl fun r _ => ?_
  have e : ((disk X).filter (fun z => gModMk q z = r)) = coset X q (rep r) := by
    ext z
    simp [in_fiber]
  rw [e, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [hg (mem_coset.mp hz).2]

def meanRes (q : G) (hq : q ≠ 0) (g : G → ℝ) : ℝ :=
  letI := fintypeGMod hq
  (∑ r : GMod q, g (rep r)) / N q

lemma card_res {q : G} (hq : q ≠ 0) [Fintype (GMod q)] :
    ((univ : Finset (GMod q)).card : ℝ) = N q := by rw [card_univ,card_gMod hq,N_nat]

lemma norm_mean {q : G} (hq : q ≠ 0) {g : G → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    ‖(meanRes q hq g:ℂ)‖ ≤ 1 := by
  let := fintypeGMod hq
  rw [Complex.norm_real,meanRes,norm_div,Real.norm_eq_abs (N q),abs_of_pos (N_pos hq),
    div_le_iff₀ (N_pos hq),one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r : GMod q, (1:ℝ) :=
      sum_le_sum fun r _ => by rw [Real.norm_eq_abs];exact hg _
    _ = N q := by rw [sum_const,nsmul_eq_mul,mul_one,card_res hq]

set_option maxHeartbeats 600000 in
lemma combine {X : ℝ} {q : G} (hq : q ≠ 0) {g : G → ℝ} (hg : ∀ z, |g z| ≤ 1)
    (hper : ∀ {z w}, q ∣ z - w → g z = g w) (f : G → ℂ) (m : ℂ) {E : ℝ}
    (h : ∀ a : G, ‖(∑ z ∈ coset X q a, f z) - (↑(π * X / N q):ℂ) * m‖ ≤ E) :
    ‖(∑ z ∈ disk X, (g z:ℂ) * f z) - (↑(π * X):ℂ) * ((meanRes q hq g:ℂ) * m)‖ ≤
      N q * E := by
  let := fintypeGMod hq
  have he : (↑(π * X):ℂ) * ((meanRes q hq g:ℂ) * m) =
      ∑ r : GMod q, (g (rep r) : ℂ) * ((↑(π * X / N q):ℂ) * m) := by
    rw [← sum_mul,meanRes,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_div]
    ring
  rw [by_residue X q g hper f,he,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _r : GMod q, E := by
      apply sum_le_sum
      intro r _
      rw [← mul_sub]
      have ha : ‖(g (rep r) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact hg _
      exact (norm_mul_le_of_le ha (h _)).trans_eq (one_mul _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_res hq]

end Dv05
