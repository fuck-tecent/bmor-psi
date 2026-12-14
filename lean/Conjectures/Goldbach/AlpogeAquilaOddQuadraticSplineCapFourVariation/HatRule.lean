import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MeshCells

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

def hatSum (n : ℕ) (V : ℕ → ℝ) :=
  V 1+∑ i ∈ Finset.range n, (hatLeft (i+1) * V (i+1) + hatRight (i+1) * V (i+2))

def hatLoss (n : ℕ) :=
  (1/4+(∑ i ∈ Finset.range n, 1/((i:ℝ)+1))/12)/((n:ℝ)+1)^2

theorem hatLeft_nonneg {j : ℝ} (hj : 0 < j) : 0 ≤ hatLeft j :=
  (intervalIntegral.integral_nonneg zero_le_one (fun v hv ↦ div_nonneg (sub_nonneg.mpr hv.2)
    (add_nonneg hj.le hv.1))).trans (left_unit hj)

theorem hatRight_nonneg {j : ℝ} (hj : 0 < j) : 0 ≤ hatRight j :=
  (intervalIntegral.integral_nonneg zero_le_one (fun v hv ↦ div_nonneg hv.1 (add_nonneg hj.le hv.1))).trans
    (right_unit hj)

theorem hatSum_nonneg (n : ℕ) {V : ℕ → ℝ} (hV : ∀ i, 0 ≤ V i) : 0 ≤ hatSum n V := by
  exact add_nonneg (hV _) (Finset.sum_nonneg (fun i _ ↦ add_nonneg (mul_nonneg (hatLeft_nonneg (by positivity : (0:ℝ) < i+1)) (hV _))
    (mul_nonneg (hatRight_nonneg (by positivity : (0:ℝ) < i+1)) (hV _))))

theorem hatLoss_nonneg (n : ℕ) : 0 ≤ hatLoss n := by
  unfold hatLoss
  positivity

theorem hat_rule (n : ℕ) {F : ℝ → ℝ} {V : ℕ → ℝ} {K : ℝ} (hF : ∀ x, 0 ≤ F x) (hV : ∀ i, 0 ≤ V i)
    (h0 : V 0 = 0) (hK : 0 ≤ K)
    (hchord : ∀ i : ℕ, i ≤ n → ∀ v ∈ Icc (0:ℝ) 1,
      F ((i+v)/(n+1)) ≤ (1-v)*V i+v*V (i+1)+K/((n:ℝ)+1)^2*v*(1-v)/2) :
    (∫ x in Ioo (0:ℝ) 1, F x/x) ≤ hatSum n V + K*hatLoss n := by
  let d := 1/((n:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  let a := fun k : ℕ ↦ d*(k:ℝ)
  have a0 : a 0 = 0 := by simp [a]
  have aN : a (n+1) = 1 := by dsimp [a,d]; push_cast; field_simp
  have ha : Monotone a := fun i j h ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hd.le
  let W := fun x ↦ F x/x
  have he (k : ℕ) (hk : k ≤ n) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      F (d*(k+v)) ≤ (1-v)*V k+v*V (k+1)+K*d^2*v*(1-v)/2 := by
    rw [show d*(k+v) = (k+v)/(n+1) by dsimp only [d]; ring,show K*d^2 = K/((n:ℝ)+1)^2 by dsimp only [d]; rw [div_pow]; ring]
    exact hchord k hk v hv
  have h₀ : (∫ x in a 0..a 1, W x) ≤ V 1+K*d^2/4 := by
    have h := cell_first (F := F) hd hF (B := V 1) (K := K) (by
      intro v hv
      simpa only [Nat.cast_zero, zero_add, h0, mul_zero, Nat.zero_add] using he 0 (Nat.zero_le n) v hv)
    simpa only [a,Nat.cast_zero,mul_zero,Nat.cast_one,mul_one,W] using h
  have hpos (i : ℕ) (hi : i < n) :
      (∫ x in a (i+1)..a ((i+1)+1), W x) ≤
        hatLeft (i+1)*V (i+1)+hatRight (i+1)*V (i+2)+K*d^2/(12*((i:ℝ)+1)) := by
    have h := cell_positive (j := (i:ℝ)+1) hd (by positivity) hK (hV (i+1)) (hV (i+2)) hF (by
      intro v hv
      simpa only [Nat.cast_add,Nat.cast_one] using he (i+1) hi v hv)
    simpa only [a,W,Nat.cast_add,Nat.cast_one] using h
  by_cases hI : IntegrableOn W (Ioo 0 1)
  · have hJ : IntervalIntegrable W volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hI
    have hJ' (k : ℕ) (hk : k < n+1) : IntervalIntegrable W volume (a k) (a (k+1)) := by
      apply hJ.mono_set
      rw [uIcc_of_le zero_le_one,uIcc_of_le (ha (Nat.le_succ k))]
      exact Icc_subset_Icc (a0 ▸ ha (Nat.zero_le k)) (aN ▸ ha hk)
    have hc := intervalIntegral.sum_integral_adjacent_intervals hJ'
    rw [a0,aN,Finset.sum_range_succ'] at hc
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    change (∫ x in (0:ℝ)..1, W x) ≤ _
    rw [← hc]
    have hs := Finset.sum_le_sum (s := Finset.range n) (fun i hi ↦ hpos i (Finset.mem_range.mp hi))
    apply (add_le_add hs h₀).trans_eq
    unfold hatSum hatLoss
    rw [Finset.sum_add_distrib]
    have hr : (∑ i ∈ Finset.range n, K*d^2/(12*((i:ℝ)+1))) =
        K*d^2/12 * ∑ i ∈ Finset.range n, 1/((i:ℝ)+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_mul_eq_div_div]
      ring
    rw [hr]
    dsimp only [d]
    rw [div_pow]
    ring
  · change (∫ x in Ioo (0:ℝ) 1, W x) ≤ _
    rw [integral_undef hI]
    exact add_nonneg (hatSum_nonneg n hV) (mul_nonneg hK (hatLoss_nonneg n))

end Mesh
end AquilaSpline
