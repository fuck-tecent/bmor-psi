import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.IntegralPair
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
namespace WindowPropagation
open MeasureTheory Set Finset
noncomputable section

def coeff (j : ℕ) : ℝ := Nat.choose 64 j
def total {ι : Type*} (s : Finset ι) (z : ι → ℝ) (F : ι → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in window, tent t * ∑ i ∈ s, z i * ∑ j ∈ range 65,
    coeff j * polar (F i j t) (F i (64-j) (-t))

set_option maxRecDepth 4096 in
lemma total_sum {ι : Type*} (s : Finset ι) (z : ι → ℝ) (F : ι → ℕ → ℝ → ℂ)
    (h : ∀ i j, Continuous (F i j)) :
    total s z F = ∑ i ∈ s, z i * ∑ j ∈ range 65, coeff j * energy (F i j) (F i (64-j)) := by
  let G := fun i j t => coeff j * (tent t * polar (F i j t) (F i (64-j) (-t)))
  have hg (i j) : IntegrableOn (G i j) window := ((energy_cont (h i j) (h i (64-j))).integrableOn_Icc).const_mul _
  have hs (i) : IntegrableOn (fun t => z i * ∑ j ∈ range 65, G i j t) window :=
    (integrable_finsetSum _ (fun j _ => hg i j)).const_mul _
  unfold total
  calc
    _ = ∫ t in window, ∑ i ∈ s, z i * ∑ j ∈ range 65, G i j t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [mul_left_comm (tent t) (z i),Finset.mul_sum]; congr 1
      apply Finset.sum_congr rfl; intro j _; dsimp [G]; ring
    _ = _ := by
      rw [integral_finsetSum s (fun i _ => hs i)]
      apply Finset.sum_congr rfl; intro i _
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => hg i j)]
      congr 1; apply Finset.sum_congr rfl; intro j _
      dsimp only [G, energy]
      rw [integral_const_mul]

lemma symmetric_linear (a b : ℕ → ℝ) :
    (∑ j ∈ range 65, coeff j * (a j * b (64-j))) =
      ∑ j ∈ range 65, coeff j * (a (64-j) * b j) := by
  rw [← sum_range_reflect (fun j => coeff j*(a j*b (64-j))) 65]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ 64 := by have := mem_range.mp hj; omega
  change coeff (64-j)*(a (64-j)*b (64-(64-j))) = _
  rw [show 64-(64-j) = j by omega]; simp [coeff,Nat.choose_symm hj']

lemma total_bound {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i ∈ s, |z i| ≤ 1)
    (F G : ι → ℕ → ℝ → ℂ) (hF : ∀ i j, Continuous (F i j)) (hG : ∀ i j, Continuous (G i j))
    (d : ℕ → ℝ) (h : ∀ i ∈ s, ∀ j ≤ 64, ∀ t ∈ window, ‖G i j t-F i j t‖ ≤ d j) :
    |total s z G-total s z F| ≤ 4*∑ i ∈ s, ∑ j ∈ range 65,
      coeff j*(2*d (64-j)*mass (F i j)+d j*d (64-j)) := by
  rw [total_sum _ _ _ hG,total_sum _ _ _ hF,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum; intro i hi
  simp only [←mul_sub,←sum_sub_distrib,abs_mul]
  refine (mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg _)).trans ?_
  rw [one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range 65, coeff j*(4*(d (64-j)*mass (F i j)+d j*mass (F i (64-j))+d j*d (64-j))) := by
      apply sum_le_sum; intro j hj
      have hj' : j ≤ 64 := by have := mem_range.mp hj; omega
      have hc : 0 ≤ coeff j := Nat.cast_nonneg _
      rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (energy_error (hF i j) (hF i _) (hG i j) (hG i _)
        _ _ (h i hi j hj') (h i hi _ (Nat.sub_le _ _))) hc
    _ = _ := by
      simp only [mul_sum,mul_add,mul_assoc]
      simp_rw [show ∀ j, coeff j*(4*(d (64-j)*mass (F i j))) =
        4*(coeff j*(d (64-j)*mass (F i j))) by intro; ring]
      simp_rw [show ∀ j, coeff j*(4*(d j*mass (F i (64-j)))) =
        4*(coeff j*(d j*mass (F i (64-j)))) by intro; ring]
      simp only [sum_add_distrib,←mul_sum]
      rw [symmetric_linear d (fun j => mass (F i j))]
      ring_nf
      simp only [← Finset.sum_mul]
      ring
end
end WindowPropagation


